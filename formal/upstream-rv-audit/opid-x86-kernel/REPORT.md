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

## Prior upstream status

Non-RT softirq wakeups were a documented limitation before `2b406fdb33387`
("rv: Convert the opid monitor to a hybrid automaton", 2026-03-30). The old
documentation said that on non-`PREEMPT_RT` kernels interrupts might invoke a
softirq that sets `need_resched` and wakes a task, a case "currently not
supported by the monitor". Kconfig used `default y if PREEMPT_RT` and its help
text said the monitor "is unstable on !PREEMPT_RT". The conversion removed
both warnings and changed the default to `default y`. This builds `opid` by
default when the sched monitors are enabled. It must still be turned on at run
time. The commit is in v7.1 but not v7.0.

The area was therefore already known. This bundle adds the exact path
(`p == current`) and a live reproducer. `2b406fdb33387` is the likely `Fixes:`
target from source history; no older kernel was built to confirm it.

No fix was found in the local `torvalds/master` (2026-11-24) or
`trace/rv-for-next` (2026-10-01, stale), or in one web search. The
linux-trace-kernel archive was not searched. Refresh both before posting.

## Candidate patch

[candidate-self-wakeup.diff](candidate-self-wakeup.diff) implements option 1
from the design note below. It adds a `sched_waking_current` event, used when
`p == current`, whose guard is only `preempt_off == 1`. The `sched_waking` and
`sched_need_resched` guards are unchanged. The probe runs synchronously in the
waker, so `p == current` selects exactly the lockless path in
`try_to_wake_up()`. The patch also updates the model, header, documentation
and KUnit test.

**Trade-off:** `opid` no longer checks the IRQ state of any self-wakeup,
including on `PREEMPT_RT`. Preemption must still be disabled, but `opid` can
only check that with `CONFIG_PREEMPTION`: otherwise `preempt_off` is always
true.

### Static checks

- `rvgen` reproduces the original header and guards exactly (control), and the
  candidate header and guards exactly.
- `checkpatch.pl --strict --no-signoff`: 0 errors, 0 warnings, 0 checks. This
  is a bare diff without a commit message.
- The diff applies to `v7.4-rc3`, and together with the posted ARM32
  normalization patch in either order. The combination was built and tested
  on x86_64 only (see the saved-diff results below).

### Live results (2026-11-30)

Both kernels used the same `v7.4-rc3` source, apart from the patch, and the
same resolved config. The candidate was built from an APFS copy without `.git`
metadata. The unpatched kernel was the existing `bzImage` (SHA-256
`34aeb4b3…`). Runs were sequential with the same QEMU options as above.

| Configuration | Unpatched: runs with a reaction | Candidate: runs with a reaction |
|---|---|---|
| `-smp 1`, default | 3 / 3 | 0 / 3 |
| `-smp 4`, default | 3 / 3 | 0 / 3 |
| `-smp 1`, `threadirqs` | 0 / 1 | 0 / 1 |

Unpatched runs stop at the first error. These candidate runs last the full
10 s window. Their retained trace tails contain no `sched_waking_current`
event, so their zero reaction count alone does not show that the race occurred.

To show that it did, build `init.c` with `-DOPID_STOP_ON_ACCEPT`. This stops
tracing when the candidate accepts `sched_waking_current` with IRQs enabled
(`!(common_flags & 1)`). It needs the candidate kernel.

- **`-smp 1`:** the accepted event is in the log in 3 / 3 runs.
- **`-smp 4`:** it is in the log in 2 / 3 runs. Run 1 stopped without a
  reaction, but its serial log was truncated before the event line, so it is
  not counted. In run 3, a console message split the event line.

No reaction occurred in any of these six runs. The captured candidate logs
contain no kernel WARNING, BUG, Oops or panic. Excerpt from `-smp 1`, run 1:

```text
opid-victim-351 [000] dBs3.   4.860726: sched_waking: comm=opid-victim pid=408 prio=120 target_cpu=000
opid-victim-351 [000] dBs31   4.860728: event_opid: any x sched_waking -> any (final)
opid-victim-351 [000] dBs4.   4.860731: sched_wakeup: comm=opid-victim pid=408 prio=120 target_cpu=000
opid-victim-351 [000] .Bs1.   4.860732: timer_expire_exit: timer=(____ptrval____)
opid-victim-351 [000] .Bs1.   4.860737: timer_expire_entry: timer=(____ptrval____) function=process_timeout now=4294671234 baseclk=4294671233
opid-victim-351 [000] .Bs2.   4.860768: sched_waking: comm=opid-victim pid=351 prio=120 target_cpu=000
opid-victim-351 [000] .Bs21   4.860778: event_opid: any x sched_waking_current -> any (final)
```

### KUnit results

**These results are for the first version of the test, not the saved diff.** Its
case for waking `current` with preemption enabled expected a reaction without
checking `CONFIG_PREEMPTION`. By source, it would fail with `PREEMPT_COUNT`
but without `PREEMPTION`. The saved diff limits that case to
`CONFIG_PREEMPTION` and covers 7 of the 8 wakeup combinations. The other one,
waking another task with both disabled, needs the ARM32 fix on ARM32.

The results for the saved version are in the next section. Only
`opid_kunit.c` changed, so the live results still apply. The tested version is
saved as `opid-self-wakeup.diff` with the logs.

The KUnit config adds `CONFIG_KUNIT=y` and `CONFIG_RV_MONITORS_KUNIT_TEST=y`,
plus their defaults. Both kernels use the same KUnit config and the new tests,
and boot with `-smp 1` and `kunit_shutdown=poweroff`.

| Monitor code | `rv_test_opid` | Suite |
|---|---|---|
| Candidate | pass | 2 pass, 0 fail, 6 skip |
| Original `opid.c` and `opid.h` | **fail** | 1 pass, 1 fail, 6 skip |

The skipped tests are for monitors not enabled in this config. With the
original monitor, the only failed expectation is `opid_kunit.c:37`: waking
`current` with only preemption disabled must not react. Both monitors react,
as expected, when another task is woken with IRQs enabled and when `current`
is woken with preemption enabled.

### Results for the saved diff (2026-11-30)

These x86_64 kernels use mainline `4dce97c6c26` (7.4-rc4) and GCC 14.2. They
were cross-built on a Raspberry Pi 500+ and run there in 512 MB QEMU guests.

| Kernel | Result |
|---|---|
| New test, original `opid.c` and `opid.h` | **fails** only at `opid_kunit.c:52`: waking `current` with only preemption disabled must not react |
| New test with the fix | passes |
| New test with the fix and the posted ARM32 fix | passes (on x86_64) |
| New test with the fix on `PREEMPT_RT` | passes |
| Reproducer with the fix on `PREEMPT_RT`, `-smp 1` and `-smp 4` | no reactions, one run each |

The `PREEMPT_RT` runs are smoke tests. There was no unpatched RT run, and they
do not show that this race can happen on RT. Logs, configs, inputs and hashes
are in `linux-work/logs/rv-fixes-pi-20261130/`, outside this repository.

### Not tested

- Other architectures, including the ARM32 fix on ARM32, and real hardware.
  The non-RT live before/after runs used only Clang 22.1.8.
- The other inline-softirq wakeup paths listed in `RESULTS.md`. They reach the
  same branch in the source but were not triggered.

Full logs, configs, scripts and hashes are kept outside this repository in
`linux-work/logs/opid-self-wakeup-20261130/`.

## Design note for upstream discussion

`try_to_wake_up()`'s `if (p == current)` fast path (`core.c:4337–4363`) is
deliberately lockless and relies only on preemption being disabled (plus
`set_special_state()` disabling IRQs). On `PREEMPT_RT` (the kernel for which
JSA 2020's `S02` specification was originally derived), softirqs and timers run
in kernel threads, so `process_timeout()` never wakes `current` with IRQs
enabled. On non-RT kernels, inline softirqs borrow `current` with IRQs enabled,
violating `opid`'s `irq_off == 1` guard for `sched_waking`. Potential upstream
resolutions to weigh with the RV / scheduler maintainers:

1. **(Candidate above)** **Relax `opid`'s `sched_waking` guard for self-wakeup (`p == current`)** (e.g.,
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
