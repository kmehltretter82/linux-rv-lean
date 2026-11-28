# Upstream RV monitor audit (v7.4-rc2, 2026-11-28)

This audit checks the JSA-derived scheduler monitors merged in Linux against their own sources and against our Lean models. It applies the table and guard check that found the ARM32 guard bug in the IRQ v2 series.

**Source.** Linus Torvalds' signed tag `v7.4-rc2` (`7475ea8b5861`), read from the local `peterz/rv-irqentry-linux` tree without checking it out. The monitors are `wip`, `wwnr`, `sco`, `snroc`, `scpd`, `snep`, `sts`, `nrp`, `sssw` and `opid`. Upstream later replaced `tss` and `sncid` with `sts`, so neither exists at this tag.

**Reproduce.**

```sh
# A partial export of v7.4-rc2 is enough
git -C <linux> archive v7.4-rc2 tools/verification kernel/trace/rv include/rv | tar -x -C <dir>
python3 -I check_tables.py <dir> --json tables.json   # .dot vs header, every cell
python3 -I gen_lean.py tables.json v7.4-rc2 > ../../Definitions/Def_UpstreamRV_v7_4.lean
python3 -I explore_jsa.py tables.json                 # exploration that found the witnesses
lake build                                            # LinuxRV/UpstreamAudit.lean
```

The Lean proofs use only `propext` and `Quot.sound`.

## Results

| Check | Monitors | Result |
|---|---|---|
| `.dot` vs generated header: state sets, event sets, initial state, rvgen state order, every transition cell including undefined ones, `opid` guards | all 10 | **Agree.** 136 cells, 76 of them defined. |
| Start synchronization of every `da_handle_start_event` in the C handlers | all 10 | **11 of 13 exact.** `nrp` on `sched_need_resched` and `sssw` on `sched_wakeup` are inexact but sound. |
| Every JSA-legal trace accepted (18-state canonical model) | `wip` | **Holds.** `wip` is also the SEFM 2019 Figure 4 automaton, cell for cell. |
| `opid` guards vs JSA `S02` | `opid` | `sched_waking` agrees exactly. `sched_need_resched` is weaker, which the upstream docs state. |
| Every JSA-legal trace accepted | `sts`, `scpd`, `snep`, `sco` | **Fails, with witnesses.** Each failure is upstream being stricter (sts) or a JSA spec outside our seven automata (`scpd`, `snep`, `sco`). |
| JSA laws that no per-CPU monitor checks | `wip`, `scpd`, `snep`, `sco`, `sts` together | A switch with *thread* preemption disabled goes unreported. The tracepoints cannot show the difference. |

No upstream bug was found. One open question remains (finding 4).

## Findings

**1. Tables are faithful.** `check_tables.py` parses each `.dot` and the committed header separately. For all ten monitors, the state sets, event sets, initial state and every cell match, including the 60 undefined cells, and the header uses rvgen's state order (initial first, the rest sorted). The `opid` guards in the `.dot` (`irq_off == 1`, `irq_off == 1 && preempt_off == 1`) match `ha_verify_guards()`. `snep`'s state name `scheduling_contex` is a typo, but it is used consistently.

**2. Start synchronization** (`da_monitor.h:734–760`). When a stopped monitor sees a start event, it enters the initial state and skips the event. A reaction resets the monitor, so this also happens after every error.

- Eleven start events are exact: every defined transition on the event ends in the initial state (`upstream_start_events_exact`). They are `wip` `preempt_enable`, `wwnr` `switch_out`, `sco` `sched_set_state` and `schedule_exit`, `snroc` `sched_switch_out`, `scpd` `preempt_enable`, `snep` `preempt_disable`, `preempt_enable` and `schedule_exit`, `sts` `schedule_exit`, and `sssw` `sched_set_state_runnable`.
- `nrp` starts in `preempt_irq` on `sched_need_resched`, although the true successor can be `rescheduling`. The handler comment says so. Lean shows `preempt_irq` simulates `rescheduling` (with `nested_preempt` simulating `any_thread_running`), so this never causes a false alarm (`nrp_start_sound`). It can miss one: from `rescheduling`, `schedule_entry` followed by `schedule_entry_preempt` is an error, but it is accepted from `preempt_irq` (`nrp_start_misses`).
- `sssw` starts in `runnable` on `sched_wakeup`, although the true successor can be `signal_wakeup`. This is also sound (`sssw_wakeup_start_sound`). It misses a `sched_switch_blocking` that would be an error from `signal_wakeup` (`sssw_start_misses`).

**3. The `opid` guards** (`opid.c:20–44`).

- `irq_off` reads `irqs_disabled()`. `preempt_off` reads `(preempt_count() & PREEMPT_MASK) > 0` under `CONFIG_PREEMPTION`, and is otherwise always true.
- The hybrid conversion `2b406fdb3338` used `> 1`, with the comment that "the tracepoint itself disables preemption". At `v7.4-rc2` the threshold is `> 0`. Probes now run under `guard(srcu_fast_notrace)` (`tracepoint.h:315`), and `__srcu_read_lock_fast()` (`srcutree.h:302`) does not touch the preempt count, so `> 0` reads the caller's state and the two files are consistent. The local clone is shallow, so the commit that made the change is not visible here.
- Against JSA, `sched_waking`'s guard equals `S02` in all 18 core states (`opid_waking_agrees`). `sched_need_resched`'s guard drops the preemption condition (`opid_need_resched_weaker`, witness: preemption enabled, IRQs masked). `monitor_sched.rst:350` documents this for RCU.
- At the call sites, the `preempt_off` half of the waking guard cannot fail. Both `trace_sched_waking()` sites (`core.c:4360`, `:4377`) are inside `try_to_wake_up()` after `guard(preempt)()` (`:4332`). That property is enforced by the source, not by the monitor.
- `trace_sched_set_need_resched_tp()` fires only in `__resched_curr()` (`core.c:1220`, `:1225`), under `lockdep_assert_rq_held()`, so `irq_off` holds there.

**4. Open question: self-wakeup with IRQs enabled.** The `p == current` fast path of `try_to_wake_up()` (`core.c:4337–4362`) emits `sched_waking` without taking `pi_lock`, and therefore without `irqsave`. If a task wakes itself from task context with IRQs enabled, `opid`'s `irq_off == 1` guard fails and the monitor reacts. JSA's `S02`, from 2020, predates this fast path and assumes IRQs are disabled. The tree has no direct `wake_up_process(current)` or `wake_up_state(current, …)` call. Wait-queue and signal wakeups take `irqsave` locks. No such trace has been observed. Settling it needs a targeted test: `set_current_state(TASK_INTERRUPTIBLE); wake_up_process(current);` with IRQs on and `opid` enabled. A real caller would make this an `opid` false positive.

**5. `sts` is stricter than our subsystem, and the kernel source satisfies each stronger property.** Each trace below is legal in the JSA canonical model and rejected by `sts` (`sts_stricter_than_jsa`). Event map: `local_irq_*` becomes `irq_disable`/`irq_enable`. A hardware IRQ becomes `irq_disable` followed by `irq_entry`, then `irq_enable` on return.

| JSA-legal, `sts` rejects | `sts` assumes | Kernel at `v7.4-rc2` |
|---|---|---|
| `schedule_entry` with IRQs masked | `schedule()` is entered with IRQs on | Expected invariant: calling `schedule()` with IRQs off is a bug. The one entry from an IRQ-off context, `preempt_schedule_irq()`, calls `local_irq_enable()` before `__schedule()` (`core.c:7668–7669`). |
| `schedule_entry`, `schedule_exit` with no IRQ-off section | `__schedule()` always disables IRQs | `local_irq_disable()` at `core.c:7240`, before `rq_lock()` at `:7261` |
| Two switch labels in one scheduler section | At most one `sched_switch` | One `trace_sched_switch()` (`:7386`) |
| `schedule_exit` while masked, then `local_irq_enable` | `schedule_exit` arrives with IRQs on. Its `enable_to_exit` state resets to `can_sched`. | Both `trace_sched_exit_tp()` sites (`:7396`, `:5512`) follow `raw_spin_rq_unlock_irq()`. |

The last row is the one place where `sts` relies on an unchecked assumption. If a future change exited `__schedule()` with IRQs off, `sts` would give no diagnostic at exit and would instead reject the next `local_irq_enable`.

**6. `scpd`, `snep` and `sco` encode JSA specifications we did not select** (`scpd_snep_sco_outside_subsystem`). `scpd` requires preemption disabled at `schedule_entry`, which is the omitted `S03`, so JSA-legal `[schedule_entry]` is rejected. `snep` rejects a preemption toggle inside the scheduler. `sco` rejects `sched_set_state` inside the scheduler. These are gaps in our subsystem, not in upstream.

**7. Blind spot: switching with thread preemption disabled** (`switch_under_thread_preempt_disable_blind_spot`). Take `preempt_disable` in thread context, `schedule_entry`, `local_irq_disable`, then `sched_switch`. JSA rejects the switch, because `S07`/`G06` require preemption disabled *for scheduling*. `wip`, `scpd`, `snep`, `sco` and `sts` all accept the trace. The thread and scheduler disables fire the same `preempt_disable` tracepoint (`thread_and_sched_disable_same_image`), so this is an observation limit, not an automaton defect. The kernel catches the case itself in `schedule_debug()` (`core.c:7236`), whose `in_atomic_preempt_off()` check (`:6169`) prints "scheduling while atomic". This is the same shape as the `irqstate` result: an existing in-kernel check covers it, and RV cannot see it.

## Limits

- The JSA comparison covers the per-CPU monitors only. The per-task monitors (`wwnr`, `snroc`, `nrp`, `sssw`) were checked for tables and start synchronization. Our JSA model is per-CPU with abstract switch labels, so comparing per-task monitors would need a task-indexed model.
- The event maps are stated assumptions about tracepoint placement, not proofs about the kernel. They assume complete, ordered delivery on one CPU and no NMIs. Nested `local_irq_disable` emits no `irq_disable` tracepoint, so some JSA traces have no kernel counterpart; the witnesses above do not depend on such traces.
- Facts about kernel C come from reading the source at the cited lines. No kernel was built or run for this audit.
- `explore_jsa.py` re-implements the JSA step function for exploration. Every result reported here is proved in Lean against `JSA2020.canonicalSyncModel` itself.
