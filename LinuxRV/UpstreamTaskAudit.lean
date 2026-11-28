import LinuxRV.UpstreamAudit

/-! A tracepoint and task-lifecycle model for the four per-task RV scheduler monitors
at v7.4-rc2. The kernel transitions represent selected source paths, and the separate
probe projection applies the handlers to the recorded arguments. -/
namespace LinuxRV.UpstreamTaskAudit

open UpstreamRV

abbrev CpuId := Nat
abbrev TaskId := Nat

inductive IrqSource where
  | genericAction
  | localTimer | irqWork | reschedule | callFunction | callFunctionSingle
  | spuriousApic | otherVector
  deriving DecidableEq, Repr

structure KernelConfig where
  smp : Bool
  x86LocalApic : Bool
  irqWork : Bool
  kernelPreemption : Bool
  preemptRt : Bool
  lazyResched : Bool
  deriving DecidableEq, Repr

/-- The entry hooks of both sts and nrp (sts.c:22–39,101–107 and nrp.c:21–39,92–95).
A generic action is an observed irq_handler_entry, not merely an IRQ reaching the CPU. -/
def receivesIrqEntry (cfg : KernelConfig) : IrqSource → Bool
  | .genericAction => true
  | .localTimer => cfg.x86LocalApic
  | .irqWork => cfg.x86LocalApic && cfg.irqWork
  | .reschedule | .callFunction | .callFunctionSingle => cfg.x86LocalApic && cfg.smp
  | .spuriousApic | .otherVector => false

private def irqSourceAvailable (cfg : KernelConfig) (source : IrqSource) : Bool :=
  match source with
  | .spuriousApic => cfg.x86LocalApic
  | .otherVector => true
  | _ => receivesIrqEntry cfg source

/-- IRQ observations for sts when tracing was initially IRQ-enabled. -/
def stsIrqEvents (cfg : KernelConfig) (source : IrqSource) : List Sts.Event :=
  [.irq_disable] ++ (if receivesIrqEntry cfg source then [.irq_entry] else []) ++ [.irq_enable]

inductive WaitState where
  | runnable | interruptible | uninterruptible | rtlock
  deriving DecidableEq, Repr

inductive Resched where
  | clear | lazy | immediate
  deriving DecidableEq, Repr

inductive Monitor where
  | wwnr | snroc | nrp | sssw
  deriving DecidableEq, Repr

/-- Fields needed by the source paths below. A task can be queued and even current while
its requested wait state is non-runnable. A suspended preemption call belongs to the task. -/
structure Task where
  cpu : CpuId
  wait : WaitState := .runnable
  queued : Bool := true
  resched : Resched := .clear
  signalPending : Bool := false
  preemptCall : Bool := false
  deriving DecidableEq, Repr

structure Scheduler where
  current : CpuId → Option TaskId
  tasks : TaskId → Option Task

private def setSlot {S : Type} (slots : Nat → Option S) (key : Nat) (s : Option S) :
    Nat → Option S :=
  fun id => if id == key then s else slots id

private def Scheduler.putTask (s : Scheduler) (id : TaskId) (task : Task) : Scheduler :=
  { s with tasks := setSlot s.tasks id (some task) }

inductive Tracepoint where
  | schedSetState (cpu : CpuId) (target : TaskId) (state : WaitState)
  | schedSwitch (cpu : CpuId) (prev next : TaskId) (preempt : Bool) (prevState : WaitState)
  | schedWakeup (emitter : CpuId) (target : TaskId)
  | schedNeedResched (emitter dest : CpuId) (target : TaskId) (kind : Resched)
  | schedEntry (cpu : CpuId) (current : TaskId) (preempt : Bool)
  | irqEntry (cpu : CpuId) (current : TaskId) (source : IrqSource)
  | signalDeliver (cpu : CpuId) (current : TaskId)
  deriving DecidableEq, Repr

inductive Action where
  | setState (cpu : CpuId) (state : WaitState)
  | schedule (cpu : CpuId) (next : TaskId)
  | wake (emitter : CpuId) (target : TaskId)
  | migrate (target : TaskId) (dest : CpuId)
  | requestResched (emitter dest : CpuId) (kind : Resched)
  | beginPreempt (cpu : CpuId)
  | resumePreempt (cpu : CpuId) (next : TaskId)
  | irq (cpu : CpuId) (source : IrqSource) (preemptTo : Option TaskId := none)
  | pendSignal (emitter : CpuId) (target : TaskId)
  | deliverSignal (cpu : CpuId)
  | reset (monitor : Monitor)
  deriving DecidableEq, Repr

private def Scheduler.schedule (s : Scheduler) (cpu : CpuId) (next : TaskId)
    (preempt resume : Bool) : Option (Scheduler × List Tracepoint) := do
  let prev ← s.current cpu
  let task ← s.tasks prev
  let incoming ← s.tasks next
  let state := if !preempt && task.signalPending && task.wait == .interruptible
    then WaitState.runnable else task.wait
  let queued := preempt || state == .runnable
  if !task.queued || task.cpu != cpu || !incoming.queued || incoming.cpu != cpu then
    none
  else if prev == next && !queued then
    none
  else
    let task := { task with
      wait := state
      queued := queued
      resched := .clear
      preemptCall := !resume && task.preemptCall }
    let s := s.putTask prev task
    let entry := Tracepoint.schedEntry cpu prev preempt
    if prev == next then
      some (s, [entry])
    else
      let s := { s with current := setSlot s.current cpu (some next) }
      some (s, [entry, .schedSwitch cpu prev next preempt state])

/-- Selected serialized source paths. Wake completion can occur with the target still
current. An IRQ can interrupt an armed preemption, consume the request when it schedules,
and leave that preemption call to resume when the original task runs again. -/
def kernelStep (cfg : KernelConfig) (s : Scheduler) :
    Action → Option (Scheduler × List Tracepoint)
  | .setState cpu state => do
    let id ← s.current cpu
    let task ← s.tasks id
    if state == .rtlock && !cfg.preemptRt then none
    else
      -- include/trace/events/sched.h:890-893:
      -- DECLARE_TRACE_CONDITION(sched_set_state, ..., TP_CONDITION(!!(tsk->__state) != !!state))
      let emits := (task.wait != .runnable) != (state != .runnable)
      some (s.putTask id { task with wait := state },
        if emits then [.schedSetState cpu id state] else [])
  | .schedule cpu next => s.schedule cpu next false false
  | .wake emitter target => do
    let _ ← s.current emitter
    let task ← s.tasks target
    if task.wait == .runnable then none
    else some (s.putTask target { task with wait := .runnable, queued := true },
      [.schedWakeup emitter target])
  | .migrate target dest => do
    let task ← s.tasks target
    let _ ← s.current dest
    if !cfg.smp || !task.queued || task.cpu == dest || s.current task.cpu == some target then
      none
    else some (s.putTask target { task with cpu := dest }, [])
  | .requestResched emitter dest kind => do
    let _ ← s.current emitter
    let id ← s.current dest
    let task ← s.tasks id
    if kind == .clear || task.resched == .immediate || task.resched == kind ||
        (kind == .lazy && !cfg.lazyResched) then
      none
    else some (s.putTask id { task with resched := kind }, [.schedNeedResched emitter dest id kind])
  | .beginPreempt cpu => do
    let id ← s.current cpu
    let task ← s.tasks id
    if cfg.kernelPreemption && task.resched == .immediate && !task.preemptCall then
      some (s.putTask id { task with preemptCall := true }, [])
    else none
  | .resumePreempt cpu next => do
    let id ← s.current cpu
    let task ← s.tasks id
    if cfg.kernelPreemption && task.preemptCall then s.schedule cpu next true true
    else none
  | .irq cpu source preemptTo => do
    guard (irqSourceAvailable cfg source)
    let id ← s.current cpu
    let entry := Tracepoint.irqEntry cpu id source
    match preemptTo with
    | none => some (s, [entry])
    | some next =>
      let task ← s.tasks id
      if cfg.kernelPreemption && task.resched == .immediate then
        let (s, events) ← s.schedule cpu next true false
        some (s, entry :: events)
      else none
  | .pendSignal emitter target => do
    let _ ← s.current emitter
    let task ← s.tasks target
    if task.wait == .runnable then
      some (s.putTask target { task with signalPending := true }, [])
    else none
  | .deliverSignal cpu => do
    let id ← s.current cpu
    let task ← s.tasks id
    if task.signalPending then
      some (s.putTask id { task with signalPending := false }, [.signalDeliver cpu id])
    else none
  | .reset _ => some (s, [])

/-- These are the arguments to da_handle_event or da_handle_start_event. The tag records
which handler variant was used. -/
inductive Delivery where
  | wwnr (target : TaskId) (start : Bool) (event : Wwnr.Event)
  | snroc (target : TaskId) (start : Bool) (event : Snroc.Event)
  | nrp (target : TaskId) (start : Bool) (event : Nrp.Event)
  | sssw (target : TaskId) (start : Bool) (event : Sssw.Event)
  deriving DecidableEq, Repr

private def switchOutEvent (preempt : Bool) (state : WaitState) : Sssw.Event :=
  if preempt then .sched_switch_preempt else
  match state with
  | .runnable => .sched_switch_yield
  | .rtlock => .sched_switch_blocking
  | _ => .sched_switch_suspend

/-- The four C handlers route attributed events to task_struct slots. IRQ and signal
handlers use current on the emitting CPU. Wakeup and need-resched use the target argument. -/
def project (cfg : KernelConfig) : Tracepoint → List Delivery
  | .schedSetState _ target .runnable =>
    [.snroc target false .sched_set_state, .sssw target true .sched_set_state_runnable]
  | .schedSetState _ target _ =>
    [.snroc target false .sched_set_state, .sssw target false .sched_set_state_sleepable]
  | .schedSwitch _ prev next preempt state =>
    [.wwnr prev (state == .interruptible) .switch_out, .wwnr next false .switch_in,
     .snroc prev true .sched_switch_out, .snroc next false .sched_switch_in,
     .sssw prev false (switchOutEvent preempt state), .sssw next false .sched_switch_in]
  | .schedWakeup _ target => [.wwnr target false .wakeup, .sssw target true .sched_wakeup]
  | .schedNeedResched _ _ target .immediate => [.nrp target true .sched_need_resched]
  | .schedNeedResched .. => []
  | .schedEntry _ current preempt =>
    [.nrp current false (if preempt then .schedule_entry_preempt else .schedule_entry)]
  | .irqEntry _ current source =>
    if receivesIrqEntry cfg source then [.nrp current false .irq_entry] else []
  | .signalDeliver _ current => [.sssw current false .signal_deliver]

/-- Effective enablement after successful slot allocation and global RV enablement. -/
structure Enabled where
  wwnr : Bool := true
  snroc : Bool := true
  nrp : Bool := true
  sssw : Bool := true

structure Slots where
  wwnr : TaskId → Option Wwnr.State := fun _ => none
  snroc : TaskId → Option Snroc.State := fun _ => none
  nrp : TaskId → Option Nrp.State := fun _ => none
  sssw : TaskId → Option Sssw.State := fun _ => none

structure Runtime where
  slots : Slots := {}
  errors : List Delivery := []

/-- A stopped instance ignores ordinary events. A start event initializes it and skips
the event. A table rejection reports once and stops this task's instance. -/
private def advance {S E : Type} (step : S → E → Option S) (init : S)
    (enabled : Bool) (slots : TaskId → Option S) (target : TaskId) (start : Bool) (e : E) :
    (TaskId → Option S) × Bool :=
  if !enabled then (slots, false) else
  match slots target with
  | none => (if start then setSlot slots target (some init) else slots, false)
  | some state =>
    let next := step state e
    (setSlot slots target next, next.isNone)

def Runtime.deliver (enabled : Enabled) (r : Runtime) (d : Delivery)
    (ssswStep : Sssw.State → Sssw.Event → Option Sssw.State := Sssw.step) : Runtime :=
  let (slots, error) := match d with
    | .wwnr target start e =>
      let (slot, error) := advance Wwnr.step Wwnr.init enabled.wwnr r.slots.wwnr target start e
      ({ r.slots with wwnr := slot }, error)
    | .snroc target start e =>
      let (slot, error) := advance Snroc.step Snroc.init enabled.snroc r.slots.snroc target start e
      ({ r.slots with snroc := slot }, error)
    | .nrp target start e =>
      let (slot, error) := advance Nrp.step Nrp.init enabled.nrp r.slots.nrp target start e
      ({ r.slots with nrp := slot }, error)
    | .sssw target start e =>
      let (slot, error) := advance ssswStep Sssw.init enabled.sssw r.slots.sssw target start e
      ({ r.slots with sssw := slot }, error)
  ⟨slots, if error then r.errors ++ [d] else r.errors⟩

def Runtime.reset (r : Runtime) (m : Monitor) : Runtime :=
  let slots := match m with
    | .wwnr => { r.slots with wwnr := fun _ => none }
    | .snroc => { r.slots with snroc := fun _ => none }
    | .nrp => { r.slots with nrp := fun _ => none }
    | .sssw => { r.slots with sssw := fun _ => none }
  { r with slots }

def run (cfg : KernelConfig) (enabled : Enabled) (initial : Scheduler) (actions : List Action)
    (ssswStep : Sssw.State → Sssw.Event → Option Sssw.State := Sssw.step) :
    Option (Scheduler × Runtime) :=
  actions.foldl (fun result action => do
    let (s, r) ← result
    let (s, points) ← kernelStep cfg s action
    let r := points.foldl (fun r point =>
      (project cfg point).foldl (fun r d => r.deliver enabled d ssswStep) r) r
    pure (s, match action with
      | .reset m => r.reset m
      | _ => r)) (some (initial, {}))

/-! Checked paths with task 0 current on CPU 0, task 1 current on CPU 1, and task 2
ready on CPU 0. The witnesses start with all monitor slots stopped. -/

private def x86Smp : KernelConfig := ⟨true, true, true, true, false, true⟩

private def twoCpus : Scheduler where
  current
    | 0 => some 0
    | 1 => some 1
    | _ => none
  tasks
    | 0 | 2 => some { cpu := 0 }
    | 1 => some { cpu := 1 }
    | _ => none

/-- A remote wakeup advances task 0's sleeping slot while task 1's slot is still
stopped. Resuming task 0 on the destination CPU uses the same monitor slots. -/
theorem remote_wakeup_and_migration :
    let wake : List Action := [.setState 0 .runnable, .setState 0 .interruptible,
      .schedule 0 2, .wake 1 0]
    let migrate := wake ++ [.migrate 0 1, .schedule 1 0]
    (run x86Smp {} twoCpus wake).map (fun (_, r) =>
      (r.slots.sssw 0, r.slots.sssw 1, r.slots.wwnr 0, r.slots.wwnr 1, r.errors)) =
        some (some .runnable, none, some .not_running, none, []) ∧
    (run x86Smp {} twoCpus migrate).map (fun (s, r) =>
      (s.current 0, s.current 1, r.slots.wwnr 0, r.slots.snroc 0, r.slots.sssw 0, r.errors)) =
        some (some 2, some 0, some .running, some .own_context, some .runnable, []) := by
  constructor
  · decide
  · rfl

/-- A remote wakeup of a still-current task is the documented wwnr sample violation.
Its reaction stops that task's wwnr slot. A later interruptible switch-out restarts it. -/
theorem wwnr_running_wakeup_and_restart :
    let wake : List Action := [.setState 0 .interruptible, .schedule 0 2, .wake 1 0,
      .schedule 0 0, .setState 0 .interruptible, .wake 1 0]
    let restart := wake ++ [.setState 0 .interruptible, .schedule 0 2]
    (run x86Smp {} twoCpus wake).map (fun (_, r) =>
      (r.slots.wwnr 0, r.slots.snroc 0, r.slots.sssw 0, r.errors)) =
        some (none, some .own_context, some .runnable, [.wwnr 0 false .wakeup]) ∧
    (run x86Smp {} twoCpus restart).map (fun (_, r) => (r.slots.wwnr 0, r.errors)) =
        some (some .not_running, [.wwnr 0 false .wakeup]) := by
  decide

/-- An explicit per-monitor reset clears only that monitor's slots. For snroc a
switch-out synchronizes again, and a subsequent switch-in resumes checking. -/
theorem snroc_reset_and_resynchronize :
    let beforeReset : List Action := [.setState 0 .runnable, .setState 0 .interruptible,
      .schedule 0 2, .wake 1 0, .schedule 0 0]
    let reset := beforeReset ++ [.reset .snroc, .setState 0 .runnable]
    let restart := reset ++ [.schedule 0 2, .schedule 0 0]
    (run x86Smp {} twoCpus reset).map (fun (_, r) =>
      (r.slots.snroc 0, r.slots.wwnr 0, r.slots.sssw 0, r.errors)) =
        some (none, some .running, some .runnable, []) ∧
    (run x86Smp {} twoCpus restart).map (fun (_, r) => (r.slots.snroc 0, r.errors)) =
        some (some .own_context, []) := by
  decide

/-- The lazy flag produces the tracepoint but does not start nrp. An immediate remote
request starts it for the target task. The emitting CPU's current task is untouched. -/
theorem nrp_lazy_and_remote_target :
    let lazy : List Action := [.requestResched 1 0 .lazy]
    let immediate := lazy ++ [.requestResched 1 0 .immediate]
    (run x86Smp {} twoCpus lazy).map (fun (s, r) =>
      ((s.tasks 0).map Task.resched, r.slots.nrp 0)) = some (some .lazy, none) ∧
    (run x86Smp {} twoCpus immediate).map (fun (_, r) => (r.slots.nrp 0, r.slots.nrp 1)) =
      some (some .preempt_irq, none) := by
  decide

private def nestedPreempt (source : IrqSource) : List Action :=
  [.requestResched 1 0 .immediate, .schedule 0 0, .schedule 0 0,
   .requestResched 1 0 .immediate, .beginPreempt 0, .irq 0 source (some 2),
   .migrate 0 1, .schedule 1 0, .resumePreempt 1 0]

/-- Losing the IRQ entry can make nrp reject the second preemption in the documented
nested-preemption sequence. The active task slot is already synchronized when the
interrupt arrives. The suspended preemption call survives migration to CPU 1. -/
theorem nrp_unobserved_irq_after_migration :
    let covered := run x86Smp {} twoCpus (nestedPreempt .localTimer)
    let uncovered := run x86Smp {} twoCpus (nestedPreempt .spuriousApic)
    let restarted := run x86Smp {} twoCpus
      (nestedPreempt .spuriousApic ++ [.requestResched 0 1 .immediate])
    covered.map (fun (s, r) => (s.current 1, r.slots.nrp 0, r.errors)) =
      some (some 0, some .any_thread_running, []) ∧
    uncovered.map (fun (s, r) => (s.current 1, r.slots.nrp 0, r.errors)) =
      some (some 0, none, [.nrp 0 false .schedule_entry_preempt]) ∧
    restarted.map (fun (_, r) => (r.slots.nrp 0, r.errors)) =
      some (some .preempt_irq, [.nrp 0 false .schedule_entry_preempt]) := by
  decide

private def signalWaitBeforeUpdate : List Action :=
  [.setState 0 .interruptible, .setState 0 .runnable, .pendSignal 1 0,
   .setState 0 .interruptible, .schedule 0 2, .schedule 0 0]

/-- With a pending signal, a voluntary switch cancels an interruptible sleep, rewrites
`p->__state` to `TASK_RUNNING`, and reports a yield (`signal_wakeup`). When `wait_woken()`
later executes `__set_current_state(TASK_RUNNING)`, `TP_CONDITION(!!(tsk->__state) != !!state)`
suppresses `sched_set_state_tp`, so the tagged `sssw` table stays in `signal_wakeup` with
zero errors and returns to `runnable` on `signal_deliver`. -/
theorem sssw_wait_woken_suppressed_by_tp_condition :
    let beforeUpdate := signalWaitBeforeUpdate
    let update := beforeUpdate ++ [.setState 0 .runnable]
    let delivered := update ++ [.deliverSignal 0]
    (run x86Smp {} twoCpus beforeUpdate).map (fun (s, r) =>
      ((s.tasks 0).map Task.wait, r.slots.sssw 0, r.errors)) =
        some (some .runnable, some .signal_wakeup, []) ∧
    (run x86Smp {} twoCpus update).map (fun (_, r) => (r.slots.sssw 0, r.errors)) =
        some (some .signal_wakeup, []) ∧
    (run x86Smp {} twoCpus delivered).map (fun (_, r) => (r.slots.sssw 0, r.errors)) =
        some (some .runnable, []) := by
  decide

/-- Redundant `TASK_RUNNING -> TASK_RUNNING` writes emit no tracepoint in `kernelStep`. -/
theorem setState_runnable_suppressed_when_already_runnable
    (cfg : KernelConfig) (s : Scheduler) (cpu : CpuId) (id : TaskId) (task : Task)
    (hCurr : s.current cpu = some id) (hTask : s.tasks id = some task)
    (hWait : task.wait = .runnable) :
    kernelStep cfg s (.setState cpu .runnable) =
      some (s.putTask id { task with wait := .runnable }, []) := by
  simp [kernelStep, hCurr, hTask, hWait]

/-- A direct RT-lock block is reported via the blocking branch. A non-RT replay
cannot enter that wait state. -/
theorem sssw_rtlock_configuration :
    let trace : List Action := [.setState 0 .interruptible, .setState 0 .runnable,
      .setState 0 .rtlock, .schedule 0 2]
    (run { x86Smp with preemptRt := true } {} twoCpus trace).map (fun (_, r) =>
      (r.slots.sssw 0, r.errors)) = some (some .sleeping, []) ∧
    (run x86Smp {} twoCpus trace).isNone = true := by
  decide

/-- Both sts and nrp use the same subscription matrix. Generic actions remain visible
with APIC support disabled. IRQ-work and SMP vector hooks are conditional. -/
theorem irq_subscription_examples :
    let up := { x86Smp with smp := false, irqWork := false }
    let nonApic := { x86Smp with x86LocalApic := false }
    project up (.irqEntry 0 0 .localTimer) = [.nrp 0 false .irq_entry] ∧
    project up (.irqEntry 0 0 .irqWork) = [] ∧
    project up (.irqEntry 0 0 .callFunctionSingle) = [] ∧
    project x86Smp (.irqEntry 0 0 .irqWork) = [.nrp 0 false .irq_entry] ∧
    project x86Smp (.irqEntry 0 0 .callFunctionSingle) = [.nrp 0 false .irq_entry] ∧
    project nonApic (.irqEntry 0 0 .genericAction) = [.nrp 0 false .irq_entry] ∧
    project nonApic (.irqEntry 0 0 .localTimer) = [] ∧
    stsIrqEvents x86Smp .localTimer = [.irq_disable, .irq_entry, .irq_enable] ∧
    stsIrqEvents x86Smp .spuriousApic = [.irq_disable, .irq_enable] := by
  decide

end LinuxRV.UpstreamTaskAudit
