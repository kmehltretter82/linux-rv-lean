# Evidence Bundle: Non-RT `opid` False Positive on `schedule_timeout()` + Inline `TIMER_SOFTIRQ`

## Summary

On non-RT kernels (`!force_irqthreads()`, `!CONFIG_PREEMPT_RT`), the `sched:opid`
RV monitor (`kernel/trace/rv/monitors/opid/opid.c`) spuriously reports a
violation on valid `schedule_timeout()` self-wakeups:

```text
rv: monitor opid does not allow event sched_waking on state any with env irq_off=0,preempt_off=1
```

Unlike the previously reported ARM32 raw-`CPSR` bug (where `irqs_disabled()`
returns `0x80` instead of `1`), this false positive occurs on **`x86_64`** (where
`irqs_disabled()` is already boolean `0`/`1`) and affects **every architecture**
even with `!!irqs_disabled()` normalization.

### Mechanism

1. A task enters `schedule_timeout()` (here via `AF_UNIX` `SOCK_STREAM`
   `read()` with `SO_RCVTIMEO` → `unix_stream_data_wait()` →
   `schedule_timeout(1)`), with `current->__state == TASK_INTERRUPTIBLE`.
2. `schedule_timeout()` (`kernel/time/sleep_timeout.c:93–99`) initializes an
   on-stack `timer_list` with `flags = 0` (`!TIMER_IRQSAFE`) and callback
   `process_timeout()`, sets `timer.task = current`, calls
   `add_timer(&timer.timer)` (`bucket_expiry = jiffies + 2`), and proceeds to
   `schedule()`.
3. Before `schedule()` runs, a timer tick arrives on the same CPU. Because
   `!force_irqthreads()`, `__irq_exit_rcu()` (`kernel/softirq.c:780–786`) runs
   `TIMER_SOFTIRQ` **inline on `current`**, calling `local_irq_enable()` in
   `handle_softirqs()` (`softirq.c:653`).
4. While `__run_timers()` (`kernel/time/timer.c:2355–2376`) expires timers at
   the current `base->clk` (each non-`TIMER_IRQSAFE` callback runs after
   `raw_spin_unlock_irq(&base->lock)` at `timer.c:1799`), `jiffies` advances to
   `current`'s own `bucket_expiry`. `__run_timers()` loops
   `while (time_after_eq(jiffies, base->clk) && time_after_eq(jiffies, base->next_expiry))`
   and invokes `process_timeout()` for `current` itself with IRQs enabled
   (`irqs_disabled() == 0`).
5. `process_timeout()` calls `wake_up_process(current)` → `try_to_wake_up()`
   (`kernel/sched/core.c:4332–4363`). `try_to_wake_up()` takes
   `guard(preempt)()` (`preempt_off=1`), enters the lockless `if (p == current)`
   fast path (deliberately skipping `raw_spinlock_irqsave(&p->pi_lock)`),
   matches `current->__state == TASK_INTERRUPTIBLE`, and emits
   `trace_sched_waking(current)` (`core.c:4360`) with `irqs_disabled() == 0`.
6. `opid`'s guard (`opid.c:40–42`) requires `irq_off == 1 && preempt_off == 1`,
   so it rejects the valid self-wakeup with `error_env_opid` (`irq_off=0,preempt_off=1`).

When `threadirqs` (or `CONFIG_PREEMPT_RT`) is active, `TIMER_SOFTIRQ` is
deferred to `ktimers/0` (`p != current`), so `try_to_wake_up()` takes
`raw_spinlock_irqsave(&p->pi_lock)` (`core.c:4371`) before
`trace_sched_waking(p)` and `opid` reports zero errors.

## Unmodified-kernel QEMU reproduction (`x86_64`)

- **Kernel source:** unmodified Linux `v7.4-rc3` (`aebb7274476`, built out-of-tree
  from local tree `9ac2e4abdf9` which has **0 diff** against `v7.4-rc3` across
  `kernel/trace/rv/`, `kernel/time/sleep_timeout.c`, `kernel/time/timer.c`,
  `kernel/softirq.c`, `kernel/sched/core.c`, and `net/unix/af_unix.c`; also
  identical to `v7.4-rc2` `7475ea8b5861` on `opid.c`, `sleep_timeout.c`,
  `softirq.c`, and `try_to_wake_up()`).
- **Zero kernel modifications or test hooks:** pure userspace reproducer
  ([init.c](init.c)) using only standard `socketpair(AF_UNIX, SOCK_STREAM)`,
  `setsockopt(SO_RCVTIMEO)`, `read()`, and `sched_setaffinity()`.
- **Config:** [x86_64.config](x86_64.config) (`CONFIG_64BIT=y`, `CONFIG_SMP=y`,
  `CONFIG_HZ_1000=y`, `CONFIG_PREEMPT_LAZY=y`, `CONFIG_UNIX=y`,
  `CONFIG_RV=y`, `CONFIG_RV_PER_TASK_MONITORS=3`, `CONFIG_RV_MON_SCHED=y`,
  `CONFIG_RV_MON_OPID=y`, `CONFIG_RV_REACT_PRINTK=y`).
- **Workload:** 320 `opid-packer` processes calling `read()` with
  `SO_RCVTIMEO = 520 ms` (timer-wheel level-2 bucket, 64-jiffy granularity,
  coalescing into one multi-jiffy `TIMER_SOFTIRQ` burst) plus 60 `opid-victim`
  processes looping on `read()` with `SO_RCVTIMEO = 1 µs` (1 jiffy, level-0
  `bucket_expiry = jiffies + 2`), pinned to CPU 0 so packers and victims share
  one per-CPU timer base.
- **QEMU command:**
  ```sh
  qemu-system-x86_64 -machine pc -cpu qemu64 -smp 4 -m 512M \
    -kernel bzImage -initrd opid-initramfs.cpio.gz \
    -append "console=ttyS0,115200 nokaslr panic=-1" \
    -display none -serial stdio -monitor none -no-reboot
  ```
  (Control adds `threadirqs` to `-append` on the **exact same** `bzImage` and
  initramfs.)

### Observed runs (2026-11-29)

| Configuration | Kernel cmdline | Triggered (`error_env_opid`) | Notes |
|---|---|---|---|
| `-smp 1`, default non-RT | `nokaslr` | **3 / 3** | Fired at `2.69 s` (`opid-victim-401`), `5.64 s` (`opid-victim-353`), `4.14 s` (`opid-victim-359`) |
| `-smp 1`, `threadirqs` control | `nokaslr threadirqs` | **0 / 1** | Full 10 s run; `TIMER_SOFTIRQ` ran in `ktimers/0-14` |
| `-smp 4`, default non-RT (CPU 0 affinity) | `nokaslr` | **1 / 3** (within 10 s window) | Fired at `2.17 s` (`opid-victim-411`, full unbroken trace below) |
| `-smp 4`, `threadirqs` control (CPU 0 affinity) | `nokaslr threadirqs` | **0 / 2** | Full 10 s runs; zero reactions |

### Representative unbroken live trace (`-smp 4`, unmodified `v7.4-rc3` `x86_64`)

Console reactor output:
```text
rv: monitor opid does not allow event sched_waking on state any with env irq_off=0,preempt_off=1
```

Trace excerpt from the same run (`opid-victim-411` on CPU 0):
```text
opid-victim-411 [000] d..1.   2.170600: timer_start: timer=(____ptrval____) function=process_timeout expires=4294669120 [timeout=1] bucket_expiry=4294669121 cpu=0 idx=1 flags=
opid-victim-411 [000] ..s1.   2.170623: softirq_entry: vec=1 [action=TIMER]
opid-victim-411 [000] ..s1.   2.170628: timer_expire_entry: timer=(____ptrval____) function=process_timeout now=4294669120 baseclk=4294669120
opid-victim-411 [000] d.s3.   2.170631: sched_waking: comm=opid-packer pid=66 prio=120 target_cpu=000
opid-victim-411 [000] d.s31   2.170635: event_opid: any x sched_waking -> any (final)
opid-victim-411 [000] dls41   2.170647: event_opid: any x sched_need_resched -> any (final)
opid-victim-411 [000] dls4.   2.170651: sched_wakeup: comm=opid-packer pid=66 prio=120 target_cpu=000
opid-victim-411 [000] .ls1.   2.170654: timer_expire_exit: timer=(____ptrval____)
... (expiring coalesced opid-packer and earlier opid-victim timers at baseclk=4294669120 while now advances 4294669120 -> 4294669122) ...
opid-victim-411 [000] .Bs1.   2.173202: timer_expire_entry: timer=(____ptrval____) function=process_timeout now=4294669122 baseclk=4294669120
opid-victim-411 [000] dBs3.   2.173203: sched_waking: comm=opid-victim pid=395 prio=120 target_cpu=000
opid-victim-411 [000] dBs31   2.173205: event_opid: any x sched_waking -> any (final)
opid-victim-411 [000] .Bs1.   2.173211: timer_expire_exit: timer=(____ptrval____)
opid-victim-411 [000] .Bs1.   2.173216: timer_expire_entry: timer=(____ptrval____) function=process_timeout now=4294669122 baseclk=4294669121
opid-victim-411 [000] .Bs2.   2.173235: sched_waking: comm=opid-victim pid=411 prio=120 target_cpu=000
opid-victim-411 [000] .Bs21   2.173520: error_env_opid: event sched_waking not expected in the state any with env irq_off=0,preempt_off=1
```

Notice the contrast between the non-self wakeup at `2.173203` (`dBs3.`, IRQs
disabled via `p->pi_lock`, accepted by `event_opid`) and the self-wakeup of
`pid=411` at `2.173235` (`.Bs2.`, IRQs enabled in `try_to_wake_up()`'s
lockless `p == current` path, rejected by `error_env_opid`).

## Design note for upstream discussion

`try_to_wake_up()`'s `if (p == current)` fast path (`core.c:4337–4363`) is
deliberately lockless and relies only on preemption being disabled (plus
`set_special_state()` disabling IRQs). On `PREEMPT_RT` (the kernel for which
JSA 2020's `S02` specification was originally derived), softirqs and timers run
in kernel threads, so `process_timeout()` never wakes `current` with IRQs
enabled. On non-RT kernels, inline softirqs borrow `current` with IRQs enabled,
violating `opid`'s `irq_off == 1` guard for `sched_waking`. Potential upstream
resolutions to weigh with the RV / scheduler maintainers:

1. **Relax `opid`'s `sched_waking` guard for self-wakeup (`p == current`)** (e.g.,
   skip or exempt `irq_off` when `p == current` in `handle_sched_waking()`),
   matching `try_to_wake_up()`'s actual lockless contract while keeping the
   `irq_off == 1` check for all non-self wakeups and all `sched_need_resched`
   events.
2. **Disable IRQs around `trace_sched_waking(p)` / `ttwu_do_wakeup(p)` in the
   `p == current` path** — avoids changing the `opid` model, but adds
   interrupt-masking overhead to a deliberately lockless scheduler fast path
   solely for a monitor assumption.
3. **Restrict `opid` to `PREEMPT_RT` / `force_irqthreads()`** — narrower scope
   than option 1.
