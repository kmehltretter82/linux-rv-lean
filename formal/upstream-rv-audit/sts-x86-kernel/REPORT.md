# Evidence Bundle: x86 `sts` / `nrp` Missing System-Vector IRQ-Entry Probes

## Summary

On x86 with `CONFIG_X86_LOCAL_APIC`, `kernel/trace/rv/monitors/sts/sts.c` and
`kernel/trace/rv/monitors/nrp/nrp.c` subscribe to `irq_handler_entry` plus five
named `x86_irq_vector` entry tracepoints (`local_timer_entry`, `irq_work_entry`,
`reschedule_entry`, `call_function_entry`, `call_function_single_entry`).

Other `DEFINE_IDTENTRY_SYSVEC` handlers still invoke `irqentry_enter()` and
`irqentry_exit()` (`arch/x86/include/asm/idtentry.h:248–265`), emitting
`irq_disable` (`trace_hardirqs_off_finish()`) and `irq_enable`
(`trace_hardirqs_on()`) when interrupting an IRQ-enabled kernel section, without
emitting `irq_handler_entry` or any of the five subscribed vector tracepoints.

In `__schedule()` (`kernel/sched/core.c:7230–7240`), `trace_sched_entry_tp()`
runs with IRQs enabled before `local_irq_disable()`. An unsubscribed system
vector arriving in that window drives `sts` to `enable_to_exit` on IRQ return,
causing a spurious `error_sts: event sched_switch not expected in the state enable_to_exit`
on the subsequent valid context switch.

## Upstream status checked (2026-11-28)

Unchanged across:
- `v7.4-rc2` (`7475ea8b5861`)
- `upstream/master` (`v7.4-rc3`, `b3dfbde62cf19`)
- `trace/rv-fixes` (`ab0304fd69b07`)
- `trace/rv-for-next` (`5e9bdf2924c90`)

## Matched-kernel QEMU reproduction (`v7.4-rc2`, `x86_64`)

Config: `x86_64.config` (`CONFIG_64BIT`, `CONFIG_SMP`, `CONFIG_X86_LOCAL_APIC`,
`CONFIG_PREEMPT_LAZY`, `CONFIG_RV_MON_STS`, `CONFIG_TRACE_IRQFLAGS`,
`CONFIG_PREEMPTIRQ_TRACEPOINTS`).

Test-only harness (`prepare.py`, `init.c`): delivers 3 real LAPIC self-IPIs
(`__apic_send_IPI_self(vec)`) between `trace_sched_entry_tp()` and
`local_irq_disable()` in `__schedule()`.

| Vector | Subscribed in `v7.4-rc2`? | Tagged `v7.4-rc2` (`error_sts`) | Candidate patch (`error_sts`) |
|---|---|---|---|
| `RESCHEDULE_VECTOR` (`0xfd`, control) | Yes | 0 / 3 | 0 / 3 |
| `X86_PLATFORM_IPI_VECTOR` (`0xf7`) | No | **3 / 3** | **0 / 3** |
| `ERROR_APIC_VECTOR` (`0xfe`) | No | **3 / 3** | **0 / 3** |

### Representative live trace (`X86_PLATFORM_IPI_VECTOR = 247`)

Tagged `v7.4-rc2`:
```text
event_sts: can_sched x schedule_entry -> scheduling
__schedule: STS_LAB FIRE cpu=1 vec=0xf7 irqs_off=0
event_sts: scheduling x irq_disable -> disable_to_switch
x86_platform_ipi_entry: vector=247
event_sts: disable_to_switch x irq_enable -> enable_to_exit
__schedule: STS_LAB AFTER cpu=1 vec=0xf7 irqs_off=0
event_sts: enable_to_exit x irq_disable -> enable_to_exit
sched_switch: prev_comm=sts-lab-run prev_pid=1 ... ==> next_comm=swapper/1 next_pid=0
error_sts: event sched_switch not expected in the state enable_to_exit
```

Candidate patch:
```text
event_sts: can_sched x schedule_entry -> scheduling
__schedule: STS_LAB FIRE cpu=0 vec=0xf7 irqs_off=0
event_sts: scheduling x irq_disable -> disable_to_switch
x86_platform_ipi_entry: vector=247
event_sts: disable_to_switch x irq_entry -> in_irq
event_sts: in_irq x irq_enable -> scheduling
__schedule: STS_LAB AFTER cpu=0 vec=0xf7 irqs_off=0
event_sts: scheduling x irq_disable -> disable_to_switch
sched_switch: prev_comm=sts-lab-run prev_pid=1 ... ==> next_comm=swapper/0 next_pid=0
event_sts: disable_to_switch x sched_switch -> switching
event_sts: switching x irq_enable -> enable_to_exit
event_sts: enable_to_exit x schedule_exit -> can_sched (final)
```

## Patch & compile verification

- Patch: `0001-rv-sts-nrp-Fix-missing-x86-IRQ-vector-entry-events.patch`
  (generated via `git format-patch -1` with `Fixes:`, `Cc: stable`, and
  `Signed-off-by:` trailers). It is based on the exact UP-build fix posted as
  `<20261128200157.6496-1-kmehltretter@gmail.com>`, so the new vector probes
  coexist with the `CONFIG_IRQ_WORK` and `CONFIG_SMP` preprocessor guards.
- Live `nrp` QEMU reproduction (`v7.4-rc2`, `x86_64`, identical test-only LAPIC self-IPI hook at the top of `preempt_schedule_common()` before `preempt_disable_notrace()`):
  - Without fix: `RESCHEDULE_VECTOR` (`0xfd`) 0/3 errors; `X86_PLATFORM_IPI_VECTOR` (`0xf7`) 2/3 `error_nrp` (every synchronized shot from `any_thread_running`; shot 2 restarted the cold slot in `preempt_irq`); `ERROR_APIC_VECTOR` (`0xfe`) 2/3 `error_nrp`.
  - With fix: 0/3 `error_nrp` across all three vectors (`rescheduling -> preempt_irq -> nested_preempt -> any_thread_running`).

The rebased patch was revalidated on 2026-11-29:

- Both monitor objects compile with the x86 cross-compiler in four
  configurations: x86_64 SMP, x86_64 UP with `CONFIG_X86_LOCAL_APIC=y`,
  x86_32 UP without a local APIC, and x86_64 SMP with
  `CONFIG_X86_MCE_AMD=y`, `CONFIG_X86_MCE_THRESHOLD=y`, and
  `CONFIG_X86_THERMAL_VECTOR=y`.
- The matched-kernel QEMU tests were rebuilt with the exact rebased monitor
  sources. For both `sts` and `nrp`, all three synchronized deliveries of
  `RESCHEDULE_VECTOR`, `X86_PLATFORM_IPI_VECTOR`, and `ERROR_APIC_VECTOR`
  reached the intended window and produced 0/3 monitor errors. The traces
  show the added event restoring the expected `irq_entry` transition.
- `git diff --check` passes. `scripts/checkpatch.pl` reports no errors and no
  style warnings; its only two warnings are the expected unresolved `Fixes:`
  hashes because the small patch-construction repository does not contain
  the full upstream history.

## Scope boundary

The patch subscribes to every entry event currently provided by the
`x86_irq_vector` event class (11/11), matching the event set already consumed
by `arch/x86/kernel/trace.c` for osnoise IRQ accounting. Registration and
unregistration are symmetric, and each optional probe uses the same Kconfig
guard as its tracepoint definition.

Some `DEFINE_IDTENTRY_SYSVEC` handlers have no `x86_irq_vector` tracepoint at
all, including KVM posted-interrupt IPIs, Hyper-V/Xen callbacks, and the
guest-mediated PMI. They can still emit `irq_disable`/`irq_enable` without an
entry event. Covering them requires an x86-wide tracepoint/API change rather
than another local subscription in the RV monitors, so it should be handled
as a separate architectural follow-up.
