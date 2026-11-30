# Upstream RV monitor audit (v7.4-rc2, 2026-11-28)

This audit checks the JSA-derived scheduler monitors merged in Linux against their own sources and against our Lean models. The tagged `opid` implementation still has the known ARM32 IRQ guard bug.

**Source.** Linus Torvalds' signed tag `v7.4-rc2` (`7475ea8b5861`), read from the local `peterz/rv-irqentry-linux` tree without checking it out. The monitors are `wip`, `wwnr`, `sco`, `snroc`, `scpd`, `snep`, `sts`, `nrp`, `sssw` and `opid`. Upstream later replaced `tss` and `sncid` with `sts`, so neither exists at this tag.

**Reproduce.**

```sh
# A partial export of v7.4-rc2 is enough
git -C <linux> archive v7.4-rc2 tools/verification kernel/trace/rv include/rv | tar -x -C <dir>
python3 -I check_tables.py <dir> --json tables.json   # .dot vs header, every cell
python3 -I gen_lean.py tables.json v7.4-rc2 > ../../Definitions/Def_UpstreamRV_v7_4.lean
python3 -I explore_jsa.py tables.json                 # exploration that found the witnesses
lake build                                            # UpstreamAudit and UpstreamTaskAudit
```

The Lean proofs use only `propext` and `Quot.sound`.

## Results

| Check | Monitors | Result |
|---|---|---|
| `.dot` vs generated header: state sets, event sets, initial state, rvgen state order and every transition cell | all 10 | **Agree.** 136 cells, 76 of them defined. |
| Start synchronization of every `da_handle_start_event` in the C handlers | all 10 | **11 of 13 exact.** `nrp` on `sched_need_resched` and `sssw` on `sched_wakeup` are inexact but sound. |
| Every JSA-legal trace accepted (18-state canonical model) | `wip` | **Holds.** `wip` is also the SEFM 2019 Figure 4 automaton, cell for cell. |
| `opid` guards vs JSA `S02` | `opid` | With a normalized IRQ value, `sched_waking` agrees and `sched_need_resched` is weaker, as documented. On ARM32 with CPSR IRQ flags, both guards reject the raw masked value. |
| Every JSA-legal trace accepted | `sts`, `scpd`, `snep`, `sco` | **Fails, with witnesses.** The `sts` witnesses expose IRQ and switch ordering constraints. The other three expose constraints outside the selected JSA subsystem. |
| IRQ entry observation on x86 | `sts` | A valid switch is rejected in the model when the incoming vector lacks an entry probe. The tagged source has vectors with this probe gap. |
| Task routing, migration, and restart | `wwnr`, `snroc`, `nrp`, `sssw` | Remote wakeup and reschedule events reach the target slot. A task retains its slot after migration. The modeled `nrp` candidate was confirmed live; the modeled `sssw` candidate was falsified live. |
| Detection of a switch with thread preemption disabled | `wip`, `scpd`, `snep`, `sco`, `sts` together | All five tables accept the trace after projection to their event labels. |

The ARM32 false positive was previously reported. The shared x86 `sts`/`nrp`
probe gap was confirmed on matched QEMU kernels, and the separate UP build fix
was posted. The `sssw` candidate was falsified by the tracepoint condition.
The follow-up source audit at `v7.4-rc2` closed both open `opid` caller
questions: all in-tree `sched_set_need_resched_tp` callers hold IRQs disabled,
whereas on non-RT kernels (`!force_irqthreads()`), inline softirqs (most
directly `schedule_timeout()` + `process_timeout()` via `TIMER_SOFTIRQ`)
reach `try_to_wake_up()`'s lockless `p == current` fast path with IRQs enabled
and a matching sleeping state, causing an architecture-independent `opid`
false positive even after the ARM32 `!!irqs_disabled()` normalization fix.
**Confirmed live on unmodified `x86_64` QEMU (`v7.4-rc3`, pure userspace
`AF_UNIX` `SO_RCVTIMEO` workload, zero kernel patches):** fires
`error_env_opid` (`irq_off=0,preempt_off=1`) on default non-RT inline softirqs
(3/3 `-smp 1` runs, 1/3 `-smp 4` runs within 10 s), while the matched
`threadirqs` control on the exact same kernel binary reports 0 errors (0/3).
A candidate patch that exempts only self-wakeups from the IRQ check was tested
on 2026-11-30. Default runs reacted 6/6 times unpatched and 0/6 times patched.
Separate patched runs logged an accepted IRQs-on self-wakeup in 5/6 cases; the
sixth log was truncated. The first version of the new KUnit test passes with
the patch and fails with the original monitor. It was then corrected for
kernels without `CONFIG_PREEMPTION`. In x86_64 GCC 14.2 builds, the corrected
test fails only its new self-wakeup check with the original monitor. With the
patch, it passes on non-RT, on `PREEMPT_RT`, and with the ARM32 fix added.
Non-RT softirq wakeups were a documented limitation until `2b406fdb33387`
removed that text and made `opid` built by default on non-RT. It must still be
turned on at run time.
[Live x86_64 evidence bundle](opid-x86-kernel/REPORT.md)

## Findings

**1. Tables are faithful.** `check_tables.py` parses each `.dot` and the committed header separately. For all ten monitors, the state sets, event sets, initial state and every cell match, including the 60 undefined cells, and the header uses rvgen's state order (initial first, the rest sorted). A manual comparison found that the `opid` guard expressions in the `.dot` match the comparisons in `ha_verify_guards()`. Evaluating the guards also requires checking the values returned by `ha_get_env()`, as in finding 3. `snep` uses the spelling `scheduling_contex` consistently.

**2. Start synchronization** (`da_monitor.h:734–760`). When a stopped monitor sees a start event, it enters the initial state and skips the event. A reaction resets the monitor, so this also happens after every error.

- Eleven start events are exact: every defined transition on the event ends in the initial state (`upstream_start_events_exact`). They are `wip` `preempt_enable`, `wwnr` `switch_out`, `sco` `sched_set_state` and `schedule_exit`, `snroc` `sched_switch_out`, `scpd` `preempt_enable`, `snep` `preempt_disable`, `preempt_enable` and `schedule_exit`, `sts` `schedule_exit`, and `sssw` `sched_set_state_runnable`.
- `nrp` starts in `preempt_irq` on `sched_need_resched`, although the true successor can be `rescheduling`. The handler comment says so. Lean shows `preempt_irq` simulates `rescheduling` (with `nested_preempt` simulating `any_thread_running`), so this never causes a false alarm (`nrp_start_sound`). It can miss one: from `rescheduling`, `schedule_entry` followed by `schedule_entry_preempt` is an error, but it is accepted from `preempt_irq` (`nrp_start_misses`).
- `sssw` starts in `runnable` on `sched_wakeup`, although the true successor can be `signal_wakeup`. This is also sound (`sssw_wakeup_start_sound`). It misses a `sched_switch_blocking` that would be an error from `signal_wakeup` (`sssw_start_misses`).

**3. The `opid` guards** (`opid.c:20–44`).

- `irq_off` returns `irqs_disabled()` directly as a `u64` (`opid.c:20–23`). On ARM32 with CPSR IRQ flags, it yields `PSR_I_BIT` (`0x80`) when IRQs are masked (`include/linux/irqflags.h:253–260`, `arch/arm/include/asm/irqflags.h:12–20,178–182`, `arch/arm/include/uapi/asm/ptrace.h:79`). Both guards compare `irq_off` with exactly `1`, so a valid wakeup or need-resched event can trigger a spurious reaction. Lean checks both decisions for the raw and normalized values (`opid_arm32_irq_mask_mismatch`). The posted fix normalizes with `!!irqs_disabled()` and includes a KUnit regression case. [Posted ARM32 fix](https://lists.openwall.net/linux-kernel/2026/10/20/385)
- `preempt_off` reads `(preempt_count() & PREEMPT_MASK) > 0` under `CONFIG_PREEMPTION`, and is otherwise always true.
- The hybrid conversion `2b406fdb3338` used `> 1`, with the comment that "the tracepoint itself disables preemption". At `v7.4-rc2` the threshold is `> 0`. Probes now run under `guard(srcu_fast_notrace)` (`tracepoint.h:315`), and `__srcu_read_lock_fast()` (`srcutree.h:302`) does not touch the preempt count, so `> 0` reads the caller's state and the two files are consistent. The local clone is shallow, so the commit that made the change is not visible here.
- With a normalized IRQ value, `sched_waking`'s guard equals `S02` in all 18 core states (`opid_waking_agrees`). `sched_need_resched`'s guard drops the preemption condition (`opid_need_resched_weaker`). Its witness has preemption enabled and IRQs masked. `monitor_sched.rst:350` documents this for RCU.
- At the call sites, the `preempt_off` half of the waking guard cannot fail. Both `trace_sched_waking()` sites (`core.c:4360`, `:4377`) are inside `try_to_wake_up()` after `guard(preempt)()` (`:4332`). That property is enforced by the source, not by the monitor.
- `__resched_curr()` emits two direct `sched_set_need_resched_tp` calls (`core.c:1220`, `:1225`) under `lockdep_assert_rq_held(rq)` (`:1202`). Auditing every `rq_lock`/`raw_spin_rq_lock` acquisition across `kernel/sched/` (including `core.c`, `fair.c`, `rt.c`, `deadline.c`, and `ext/ext.c`) shows all non-`_irq` acquisitions run under `local_irq_disable`/`local_irq_save`, a hardirq handler (`hrtick`, `scheduler_tick`, `inactive_task_timer`, `sched_rt_period_timer`), an SMP call-function IPI (`__hrtick_start`, `__cfsb_csd_unthrottle`), or an `IRQ_WORK_INIT_HARD` callback (`rto_push_work`, `deferred_irq_work`, `resched_irq_work`, `kick_cpus_irq_work`). The third emission path goes through `set_tsk_need_resched()` (`include/linux/sched.h:2113–2118`) and `__trace_set_need_resched()` (`core.c:1238–1242`): all 11 callers of `set_need_resched_current()` (`sched.h:2131–2136`, which asserts `lockdep_assert_irqs_disabled()`) run with IRQs disabled (`arch/s390/mm/pfault.c:202` in hardirq `pfault_interrupt`, `kernel/rcu/{tiny.c:170,tree.c:2745,2883,tree_exp.h:742,tree_plugin.h:783,843,tree_stall.h:796}`, and `kernel/rseq.c:595,615,673`), and all 3 direct callers of `set_tsk_need_resched()` run with IRQs disabled (`kernel/sched/idle.c:406` in `HRTIMER_MODE_REL_PINNED_HARD` callback `idle_inject_timer_fn`, `kernel/sched/core.c:6858` in `proxy_resched_idle()` under `__schedule()`'s `rq_lock`, and `kernel/sched/ext/ext.c:3839` in `put_prev_task_scx()` under `rq_lock`). With normalized `!!irqs_disabled()`, no in-tree caller violates `opid`'s `sched_need_resched` guard.

**4. IRQ-enabled self-wakeup confirmed on non-RT (`schedule_timeout()` + inline `TIMER_SOFTIRQ`).** The `p == current` fast path of `try_to_wake_up()` (`core.c:4337–4363`) takes `guard(preempt)()` (`:4332`) but intentionally skips `scoped_guard(raw_spinlock_irqsave, &p->pi_lock)` (`:4371`), preserving the caller's IRQ state when emitting `trace_sched_waking(p)` (`:4360`). The source-derived Lean model (`opid_waking_rejection_normalized`) showed that, after normalizing `irq_off`, `opid` rejects `sched_waking` iff this fast path fires with a matching task state and IRQs enabled. Although a tree-wide search found no direct `wake_up_process(current)` / `wake_up_state(current, …)` calls, valid **inline softirq** paths on non-RT kernels (`!force_irqthreads()`) reach `core.c:4360` with IRQs enabled:

- **`schedule_timeout()` + `process_timeout()` (`kernel/time/sleep_timeout.c:23–28, 93–99`):** a task calling `schedule_timeout_{interruptible,uninterruptible,killable,idle}()` (or `msleep()` / `wait_event_timeout()`) sets `current->__state` to a sleeping state, sets `timer.task = current`, initializes `&timer.timer` with `flags = 0` (`!TIMER_IRQSAFE`), and calls `add_timer(&timer.timer)` (`:95–98`). If a timer tick arrives before `schedule()` (`:99`), `__irq_exit_rcu()` (`kernel/softirq.c:780–786`) runs `invoke_softirq()` (`:533–550`) → `handle_softirqs(false)` inline on `current`'s context, calling `local_irq_enable()` (`softirq.c:653`). `expire_timers()` (`kernel/time/timer.c:1793–1800`) sees `!(timer->flags & TIMER_IRQSAFE)`, executes `raw_spin_unlock_irq(&base->lock)` (`:1799`), and invokes `call_timer_fn()` (`:1749`) → `process_timeout()` (`sleep_timeout.c:27`) → `wake_up_process(timeout->task)` with `timeout->task == current` and `irqs_disabled() == 0`. `try_to_wake_up()` enters `if (p == current)` (`core.c:4337`), matches `current->__state` (`:4357`), and emits `trace_sched_waking(current)` (`:4360`) with IRQs enabled — triggering a spurious `error_opid` reaction on every architecture even with `!!irqs_disabled()`.
- **Other lockless inline-softirq wakeups:** the same mechanism applies whenever an inline softirq on non-RT calls `rcuwait_wake_up()` (`kernel/exit.c:317–342`, calling `wake_up_process(task)` under `rcu_read_lock()` without disabling IRQs) while preempting the waiting task between `set_current_state()` (`include/linux/rcuwait.h:50`) and `schedule()` — e.g. `call_rcu_tasks_generic_timer()` (`kernel/rcu/tasks.h:315–329`, after `raw_spin_unlock_irqrestore_rcu_node()` at `:326`) or `__percpu_down_read_trylock()` (`kernel/locking/percpu-rwsem.c:79`) — as well as any soft-mode `hrtimer_sleeper` (`kernel/time/hrtimer.c:2075, 2143–2160, 2335`).
- **`PREEMPT_RT` / `force_irqthreads()` contrast & live QEMU confirmation:** when `CONFIG_PREEMPT_RT` or `force_irqthreads()` is active, `invoke_softirq()` (`softirq.c:361–365, 552`) and `wake_timersd()` (`softirq.c:793–796`) defer softirq/timer execution to `ksoftirqd`/`ktimersd`, so `p != current` and `try_to_wake_up()` takes `raw_spinlock_irqsave(&p->pi_lock)` (`core.c:4371`) before `trace_sched_waking(p)`. Thus the non-RT false positive arises because `opid` enforces JSA 2020's `PREEMPT_RT`-derived `S02` constraint (`irq_off == 1`) on non-RT kernels where inline softirqs borrow `current` with IRQs enabled. **Confirmed live on unmodified `x86_64` QEMU (`v7.4-rc3`, `opid-x86-kernel/`):** a pure userspace `AF_UNIX` `SOCK_STREAM` `SO_RCVTIMEO` workload (320 level-2 520 ms packers + 60 level-0 1-jiffy victims, zero kernel patches) reproduces `rv: monitor opid does not allow event sched_waking on state any with env irq_off=0,preempt_off=1` and `error_env_opid` with the full unbroken `timer_start` → inline `TIMER_SOFTIRQ` → `process_timeout(current)` → `sched_waking` (`.Bs2.`, IRQs enabled) → `error_env_opid` trace (3/3 `-smp 1`, 1/3 `-smp 4` in 10 s), whereas booting the exact same kernel binary and initramfs with `threadirqs` moves `TIMER_SOFTIRQ` to `ktimers/0` and produces 0 errors (0/1 `-smp 1`, 0/2 `-smp 4`). [Evidence and reproducer](opid-x86-kernel/REPORT.md)

**5. `sts` is stricter than our subsystem.** Lean checks five witnesses that the JSA canonical model allows and `sts` rejects (`sts_stricter_than_jsa`). The event map sends `local_irq_*` to `irq_disable` or `irq_enable`. It sends hardware IRQ entry to `irq_disable` followed by `irq_entry`, and return to `irq_enable`.

| JSA-legal, `sts` rejects | `sts` assumes | Kernel at `v7.4-rc2` |
|---|---|---|
| `schedule_entry` with IRQs masked | Scheduler entry is observed with IRQs on | `preempt_schedule_irq()` calls `local_irq_enable()` before `__schedule()` (`core.c:7668–7669`). |
| `schedule_entry`, `schedule_exit` with no IRQ-off section | `__schedule()` always disables IRQs | `local_irq_disable()` at `core.c:7240`, before `rq_lock()` at `:7261` |
| Two switch labels in one scheduler section | At most one `sched_switch` | One `trace_sched_switch()` (`:7386`) |
| `schedule_exit` while masked from `enable_to_exit`, followed by `local_irq_enable` | The exit can return the monitor to `can_sched`, where a subsequent `irq_enable` is rejected. | Both `trace_sched_exit_tp()` sites (`core.c:7396`, `:5512`) follow IRQ-enabling runqueue unlock paths. |
| A single switch after a software IRQ disable, enable, and second disable in one scheduler section | The first `irq_enable` after software masking advances the monitor to `enable_to_exit`. A later `irq_disable` leaves it there, and the switch is rejected. | `__schedule()` disables IRQs before taking the runqueue lock and emitting the switch (`core.c:7240`, `:7261`, `:7386`). Reachability of the witness through intervening helpers remains unchecked. |

The masked-exit witness reaches `can_sched` before the error. In that state sequence, the diagnostic occurs at the subsequent `irq_enable`.

The hardware IRQ map assumes that `sts` receives an `irq_entry` event. On the x86 IDT path, a system vector such as the spurious APIC vector can arrive after `trace_sched_entry_tp()` and before the scheduler's `local_irq_disable()` (`kernel/sched/core.c:7229–7240`). The IDT wrapper calls `irqentry_enter()` and `irqentry_exit()` (`arch/x86/include/asm/idtentry.h:248–265`). Entry from kernel mode and return to the IRQ-enabled scheduler emit the IRQ disable and enable observations (`include/linux/irq-entry-common.h:403–424,488–512`). The spurious vector has its own `spurious_apic_entry` tracepoint and bypasses generic IRQ action dispatch (`arch/x86/kernel/apic/apic.c:2113–2128,2157–2165`). The `sts` probes subscribe to generic `irq_handler_entry` and five named x86 vector entries, omitting `spurious_apic_entry` (`kernel/trace/rv/monitors/sts/sts.c:22–39,101–107`).

After synchronization, Lean shows that the IRQ return advances the table to `enable_to_exit` when the entry event is missing. The scheduler's later IRQ disable leaves the state unchanged, and a valid switch is rejected. With the entry event present, the same trace reaches `switching` (`sts_rejects_switch_without_irq_entry`). **Confirmed live on x86_64 QEMU (`v7.4-rc2`, `sts-x86-kernel/`):** firing a real LAPIC self-IPI between `trace_sched_entry_tp()` and `local_irq_disable()` in `__schedule()` reproduces `error_sts: event sched_switch not expected in the state enable_to_exit` 3/3 times on tagged `v7.4-rc2` for both `X86_PLATFORM_IPI_VECTOR` (`0xf7`) and `ERROR_APIC_VECTOR` (`0xfe`), while the subscribed `RESCHEDULE_VECTOR` (`0xfd`) control produces 0/3 errors. On a matched candidate kernel subscribing to `spurious_apic_entry`, `error_apic_entry`, and `x86_platform_ipi_entry` in `sts.c`, all three vectors (`0xfd`, `0xf7`, `0xfe`) produce 0/3 errors and transition cleanly through `disable_to_switch -> in_irq -> scheduling -> disable_to_switch -> switching -> enable_to_exit -> can_sched`. [Live x86_64 harness](sts-x86-kernel/prepare.py)

The `sts` Kconfig help also says the scheduler is called and returns with interrupts disabled (`kernel/trace/rv/monitors/sts/Kconfig:10–15`). The diagram and documented entry condition use enabled IRQs. [Upstream scheduler monitor documentation](https://docs.kernel.org/trace/rv/monitor_sched.html#monitor-sts)

**6. `scpd`, `snep` and `sco` encode JSA specifications we did not select** (`scpd_snep_sco_outside_subsystem`). `scpd` requires preemption disabled at `schedule_entry`, which is the omitted `S03`, so JSA-legal `[schedule_entry]` is rejected. `snep` rejects a preemption toggle inside the scheduler. `sco` rejects `sched_set_state` inside the scheduler. These are gaps in our subsystem, not in upstream.

**7. Blind spot in the modeled event labels** (`switch_under_thread_preempt_disable_blind_spot`). Disable preemption in thread context, enter the scheduler, mask IRQs, and switch. JSA rejects the switch because `S07`/`G06` require preemption disabled *for scheduling*. The tables for `wip`, `scpd`, `snep`, `sco` and `sts` accept the projected trace. The maps that observe preemption give both disables the same event label (`thread_and_sched_disable_same_image`). The raw `preempt_disable` tracepoint carries caller and parent IPs (`include/trace/events/preemptirq.h:14–32,48–51`), which the existing handlers discard. The kernel independently checks for extra preemption nesting in `schedule_debug()` (`core.c:6169–6172,7236`).

## Per-task and configuration model

The model tracks current tasks on each CPU, task placement and runqueue membership, wait states, pending signals, and pending preemption. It executes selected scheduler paths, projects their attributed tracepoints through the four C handlers, and runs the generated tables in slots keyed by task identity. A rejection stops only the affected slot. An explicit monitor reset clears that monitor's slots, and a start event can synchronize each slot again. The CPU that emits a wakeup or reschedule request can differ from the CPU that runs the target. [Lean model and checked replays](../../LinuxRV/UpstreamTaskAudit.lean)

| Configuration or event | Effect in the checks |
|---|---|
| Generic IRQ action | Both `nrp` and `sts` subscribe to `irq_handler_entry`. |
| x86 local APIC | Both subscribe to the local timer entry. IRQ-work entry additionally requires `CONFIG_IRQ_WORK`. Reschedule, call-function, and call-function-single entries additionally require `CONFIG_SMP`. The spurious APIC entry has no subscription. |
| Lazy or immediate reschedule | `nrp` ignores lazy requests and starts or advances the target on `TIF_NEED_RESCHED`. The model selects effective lazy and kernel preemption modes, including when the build supports dynamic selection. |
| `PREEMPT_RT` | Enables the modeled `TASK_RTLOCK_WAIT` path and its `sssw` blocking event. |

The two-CPU wakeup and migration replay checks that a task can sleep on CPU 0, receive a wakeup emitted on CPU 1, and then run on CPU 1 with the same slots. It reports no violation. The `snroc` replay shows that after a reset it skips state changes until a switch-out, then resumes checking on switch-in. The `wwnr` replay reproduces its documented, intentional false positive on a remote wakeup of a task that is still current, and verifies that another interruptible switch-out restarts the slot. `wwnr` is a sample for testing reactors. [Upstream wwnr documentation](https://docs.kernel.org/trace/rv/monitor_wwnr.html)

**`sssw`: explicit runnable update after a signal-cancelled wait (falsified on live `v7.4-rc2`).** Inotify tests for a pending signal before entering `wait_woken()` (`fs/notify/inotify/inotify_user.c:282–292`). A signal can become pending after that check and while the task is still runnable. `wait_woken()` sets `TASK_INTERRUPTIBLE`, calls `schedule_timeout()`, and writes `TASK_RUNNING` explicitly on return (`kernel/sched/wait.c:420–431`, `kernel/time/sleep_timeout.c:67–75`). If the scheduler switches to another task, `try_to_block_task()` rewrites `p->__state = TASK_RUNNING` and the switch is reported as a yield (`kernel/sched/core.c:6807–6812,7273–7296,7386`), moving `sssw` to `signal_wakeup`. The abstract Lean model assumed `__set_current_state(TASK_RUNNING)` then emits `sched_set_state_tp`, which `sssw` rejects from `signal_wakeup`. However, live QEMU ARM64 runs on `v7.4-rc2` falsified this candidate: `sched_set_state_tp` is defined with `TP_CONDITION(!!(tsk->__state) != !!state)` (`include/trace/events/sched.h:890–893`). Because `try_to_block_task()` already wrote `TASK_RUNNING` (`0`), the subsequent `__set_current_state(TASK_RUNNING)` in `wait_woken()` evaluates `!!0 != !!0` to false and suppresses the tracepoint. All 3/3 controlled voluntary-yield trials on the tagged kernel entered `signal_wakeup`, switched back in, suppressed the runnable update, and transitioned cleanly on `signal_deliver` with zero `error_sssw` reactions. [Lean witness and candidate repair](../../LinuxRV/UpstreamTaskAudit.lean) · [Live QEMU harness](sssw-kernel/live.c)

**`nrp`: missing IRQ entry during nested preemption (confirmed live).** The documentation describes a normal kernel preemption interrupted before its scheduler call. The interrupt-return scheduler consumes the request, and the original preemption runs after the task resumes. A subscribed IRQ entry advances the synchronized slot from `rescheduling` to `preempt_irq` so both entries are accepted. With an unsubscribed vector, the first entry instead advances to `any_thread_running` and the second is rejected. The replay checks both outcomes, including migration between the two preemptions. The same x86 probe gap as `sts` is present in `nrp.c:21–39,92–95`. The interrupt-exit check and preemption sites are in `kernel/entry/common.c:137–145` and `kernel/sched/core.c:7550–7576,7657–7672`.

Matched `v7.4-rc2` x86_64 QEMU runs injected real LAPIC self-IPIs at the top
of `preempt_schedule_common()`. The subscribed reschedule vector produced no
errors. The unsubscribed platform and error vectors each produced `error_nrp`
on every synchronized shot (2/3 trials; the remaining shot restarted a cold
slot). With the candidate subscriptions, all three vectors produced 0/3
errors and followed `rescheduling -> preempt_irq -> nested_preempt ->
any_thread_running`. [Evidence and harness](sts-x86-kernel/REPORT.md) ·
[Documented nested preemption](https://docs.kernel.org/trace/rv/monitor_sched.html#monitor-nrp)

### Validation of the proposed `sssw` self-loop

- The full task-indexed replay starts the monitor, switches the task out and back in, and sends the runnable update and signal delivery through the candidate table. It reports zero errors, retains `signal_wakeup` after the update, and reaches `runnable` after delivery (`sssw_keep_signal_full_replay`).
- The tagged DOT-to-C generator reproduces the original header byte for byte. Append `\nsched_set_state_runnable` to the label on the existing `signal_wakeup` self-loop. A separate declaration with the same source and destination silently removes the four existing labels for switch-in, preemption, yielding, and wakeup. The grouped declaration changes exactly one of the 36 generated cells. A standalone C test with each generated header checks that the candidate accepts the wait, and that both tables reject suspension without a sleep request and switch-in after suspension without wakeup.
- Lean proves that the candidate changes exactly one cell and that from every active state, every trace previously accepted reaches the same final state. In `signal_wakeup`, inserting the runnable update is transparent to the outcome of every following event sequence. These are statements about the active automaton. The runtime can now continue monitoring past an update at which the tagged table would have reacted and stopped (`sssw_keep_signal_changed_cell`, `sssw_keep_signal_preserves_trace`, `sssw_keep_signal_update_is_redundant`).
- A stopped slot still starts in `runnable`. The candidate adds a legal active successor of `signal_wakeup` on that same event. Both starts remain sound for accepted continuations, but they can lose detection precision. On the abstract sequence runnable update → RT-lock blocking, a cold slot accepts while an active slot that already expected a signal rejects the blocking event. The cold slot accepts this sequence with the tagged table too. The new ambiguity is that the candidate permits the runnable update as a legitimate event while a signal is expected (`sssw_keep_signal_starts_sound`, `sssw_keep_signal_runnable_start_misses`).

Kernel validation falsified the live `wait_woken()` candidate on matched `v7.4-rc2` ARM64 QEMU builds (`sssw-kernel/`). The synthetic KUnit case `rv_test_sssw_wait_completion` fails on tagged (`not ok 2`) and passes on candidate (`ok 2`) only because it invokes `rv_sssw_ops.handle_sched_set_state(NULL, target, TASK_RUNNING)` directly, bypassing `DECLARE_TRACE_CONDITION(sched_set_state, ..., TP_CONDITION(!!(tsk->__state) != !!state))`. In the running kernel, all 3/3 controlled trials on both tagged and candidate kernels reached `sleepable -> signal_wakeup` via voluntary `sched_switch` (`prev_state=R`), switched back in, suppressed `sched_set_state_tp` on `__set_current_state(TASK_RUNNING)`, and returned to `runnable` on `signal_deliver` with zero `error_sssw` events (5/5 ungated control trials also reported zero errors). No upstream patch should be sent for this candidate.

## Limits

- The canonical JSA comparison covers the per-CPU monitors. The task-indexed checks use a separate source-derived scheduler model. It assumes consistent initial runqueues, successfully attached probes, and serialized transitions. The replays cover representative configurations and paths. Concurrent probe updates, PID reuse, nested IRQs, and full PREEMPT_RT saved-state behavior remain outside this model.
- The event maps assume complete, ordered delivery on one CPU, no NMIs, and the stated tracepoint placement. For example, nested `local_irq_disable` emits no additional `irq_disable` tracepoint. The witnesses are checked in the abstract models, and kernel reachability requires checking the source paths.
- Kernel facts outside the two targeted experiments come from source inspection. Matched-kernel QEMU runs validate the x86 `sts`/`nrp` probe gap and falsify the proposed live `sssw` path. Other witnesses remain model- and source-level results; concurrent probe updates and broad workload behavior were not tested.
- `explore_jsa.py` re-implements the JSA step function to find candidate witnesses. The cited Lean theorems check the model comparisons against `JSA2020.canonicalSyncModel`. The C-to-model correspondence rests on source inspection.
