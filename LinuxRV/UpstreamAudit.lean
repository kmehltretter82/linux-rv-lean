import Definitions.Def_UpstreamRV_v7_4
import Definitions.Def_JSA2020_SyncModel
import LinuxRV.Monitor

/-! Audit of the upstream JSA-derived Linux RV monitors at `v7.4-rc2` against the Lean models.

The tables come from `Definitions.Def_UpstreamRV_v7_4`. They were generated from the committed
headers, and `formal/upstream-rv-audit/check_tables.py` checked them cell by cell against the
`.dot` files. Handler behavior (`da_handle_event`, `da_handle_start_event`,
`da_handle_start_run_event`) is transcribed from `kernel/trace/rv/monitors/*/*.c` and
`include/rv/da_monitor.h`.

1. **Start synchronization (`upstream_start_events_exact`, `nrp_start_sound`,
   `sssw_wakeup_start_sound`).** When a stopped monitor sees a start event, it enters the
   initial state and skips the event (`__da_handle_start_event`). This also happens after
   every reaction, because a reaction resets the monitor. For 11 of the 13 start events in
   the handlers, every defined transition on the event ends in the initial state, so
   synchronization is exact. Two are deliberately inexact: `nrp` on `sched_need_resched`
   and `sssw` on `sched_wakeup`. For both, the initial state simulates every possible true
   successor, so the shortcut cannot cause a false alarm. It can miss a detection
   (`nrp_start_misses`, `sssw_start_misses`).
2. **`wip` matches SEFM 2019 and is implied by JSA (`wip_eq_sefm`,
   `jsa_legal_accepted_by_wip`).** The upstream table is the SEFM Figure 4 automaton. Every
   trace legal in the 18-state JSA canonical model maps to a trace `wip` accepts, and `wip`
   is in `preemptive` exactly when JSA has preemption enabled.
3. **`opid` guards against JSA (`opid_waking_agrees`, `opid_need_resched_weaker`).**
   With a normalized IRQ value, `sched_waking` agrees with JSA `S02`, and
   `sched_need_resched` drops the preemption condition, as documented for RCU.
   On ARM32 with CPSR IRQ flags, the tagged implementation supplies the raw mask
   `0x80`. Both equality checks reject it (`opid_arm32_irq_mask_mismatch`).
4. **Stricter than our seven-automaton subsystem (`sts_stricter_than_jsa`,
   `scpd_snep_sco_outside_subsystem`).** The `sts` witnesses expose constraints on IRQ and
   switch ordering. The other witnesses expose the `scpd`, `snep` and `sco` constraints
   absent from the selected subsystem. Losing just the `irq_entry` observation can also
   make `sts` reject a switch it accepts with the full IRQ observation
   (`sts_rejects_switch_without_irq_entry`).
5. **Blind spot (`switch_under_thread_preempt_disable_blind_spot`).** A context switch inside
   `schedule()` entered with *thread* preemption disabled breaks JSA's switch law
   (`S07`/`G06`), yet `wip`, `scpd`, `snep`, `sco` and `sts` all accept it.
   Their event labels identify both kinds of disable as `preempt_disable`.

Event maps: one JSA event becomes the tracepoint events it fires. `preempt_disable` and
`preempt_enable` (preemptirq) fire on both the thread and the scheduler preemption toggles.
`irq_disable` and `irq_enable` fire on software masking and, through the entry code's
`trace_hardirqs_off`/`_on`, on hardware IRQ entry and return. A subscribed IRQ handler
or x86 vector entry tracepoint supplies `irq_entry`. The maps assume ordered delivery
on one CPU and state which IRQ observations are present. -/
namespace LinuxRV.UpstreamAudit

open UpstreamRV JSA2020 RamadgeWonham.Shared

/-! ### Part 1: Generic machinery -/

def runW {S E : Type} (step : S → E → Option S) : S → List E → Option S
  | s, [] => some s
  | s, e :: w =>
    match step s e with
    | some t => runW step t w
    | none => none

theorem runW_append {S E : Type} (step : S → E → Option S) (s : S) (a b : List E) :
    runW step s (a ++ b) = (runW step s a).bind fun t => runW step t b := by
  induction a generalizing s with
  | nil => rfl
  | cons e a ih =>
    simp only [List.cons_append, runW]
    cases step s e with
    | none => rfl
    | some t => exact ih t

/-- Decidable simulation check: whenever `R a b` holds and `a` steps on `e`, `b` also steps
on `e` and the successors are related. -/
def simCheck {S E : Type} (step : S → E → Option S) (states : List S) (events : List E)
    (R : S → S → Bool) : Bool :=
  states.all fun a => states.all fun b => !R a b || events.all fun e =>
    match step a e with
    | none => true
    | some a' =>
      match step b e with
      | some b' => R a' b'
      | none => false

theorem simCheck_step {S E : Type} {step : S → E → Option S} {states : List S}
    {events : List E} {R : S → S → Bool} (hS : ∀ s, s ∈ states) (hE : ∀ e, e ∈ events)
    (h : simCheck step states events R = true) {a b a' : S} {e : E} (hR : R a b = true)
    (ha : step a e = some a') : ∃ b', step b e = some b' ∧ R a' b' = true := by
  unfold simCheck at h
  rw [List.all_eq_true] at h
  have h1 := h a (hS a)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (hS b)
  simp only [hR, Bool.not_true, Bool.false_or, List.all_eq_true] at h2
  have h3 := h2 e (hE e)
  rw [ha] at h3
  cases hb : step b e with
  | none => rw [hb] at h3; cases h3
  | some b' => rw [hb] at h3; exact ⟨b', rfl, h3⟩

/-- A verified simulation transfers acceptance: every word accepted from `a` is accepted
from any `b` with `R a b`. -/
theorem simCheck_sound {S E : Type} {step : S → E → Option S} {states : List S}
    {events : List E} {R : S → S → Bool} (hS : ∀ s, s ∈ states) (hE : ∀ e, e ∈ events)
    (h : simCheck step states events R = true) :
    ∀ w a b, R a b = true → runW step a w ≠ none → runW step b w ≠ none := by
  intro w
  induction w with
  | nil => intro a b _ _; simp [runW]
  | cons e w ih =>
    intro a b hR ha
    cases hae : step a e with
    | none => simp [runW, hae] at ha
    | some a' =>
      obtain ⟨b', hb, hR'⟩ := simCheck_step hS hE h hR hae
      simp only [runW, hae] at ha
      simp only [runW, hb]
      exact ih a' b' hR' ha

/-- Starting on `e` is exact: every defined transition on `e` ends in `init`. -/
def exactStart {S E : Type} [DecidableEq S] (step : S → E → Option S) (states : List S)
    (init : S) (e : E) : Bool :=
  states.all fun s => match step s e with
    | some t => t == init
    | none => true

theorem exactStart_spec {S E : Type} [DecidableEq S] {step : S → E → Option S}
    {states : List S} {init : S} {e : E} (hS : ∀ s, s ∈ states)
    (h : exactStart step states init e = true) : ∀ s t, step s e = some t → t = init := by
  intro s t hst
  unfold exactStart at h
  rw [List.all_eq_true] at h
  have := h s (hS s)
  rw [hst] at this
  simpa using this

/-- Starting on `e` is a sound over-approximation: `R` is a simulation and relates every
`e`-successor to `init`. -/
def soundStart {S E : Type} (step : S → E → Option S) (states : List S) (events : List E)
    (init : S) (e : E) (R : S → S → Bool) : Bool :=
  simCheck step states events R &&
    states.all fun s => match step s e with
      | some t => R t init
      | none => true

/-- After a sound start on `e`, the monitor never reacts where the true state would not. -/
theorem soundStart_spec {S E : Type} {step : S → E → Option S} {states : List S}
    {events : List E} {init : S} {e : E} {R : S → S → Bool} (hS : ∀ s, s ∈ states)
    (hE : ∀ e, e ∈ events) (h : soundStart step states events init e R = true) :
    ∀ s t, step s e = some t → ∀ w, runW step t w ≠ none → runW step init w ≠ none := by
  intro s t hst w hw
  unfold soundStart at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have hR := h.2 s (hS s)
  rw [hst] at hR
  exact simCheck_sound hS hE h.1 w t init hR hw

/-! ### Part 2: Start synchronization of every handler start event -/

/-- **Exact start events.** `da_handle_start_event` is called on these events:
`wip` (`preempt_enable`), `wwnr` (`switch_out`, only for `TASK_INTERRUPTIBLE`), `sco`
(`sched_set_state`, `schedule_exit`), `snroc` (`sched_switch_out`), `scpd`
(`preempt_enable`), `snep` (`preempt_disable`, `preempt_enable`, `schedule_exit`), `sts`
(`schedule_exit`) and `sssw` (`sched_set_state_runnable`). Every defined transition on each
ends in the initial state. `opid`'s `da_handle_start_run_event` is trivially exact because
it has one state. -/
theorem upstream_start_events_exact :
    (∀ s t, Wip.step s .preempt_enable = some t → t = Wip.init) ∧
    (∀ s t, Wwnr.step s .switch_out = some t → t = Wwnr.init) ∧
    (∀ s t, Sco.step s .sched_set_state = some t → t = Sco.init) ∧
    (∀ s t, Sco.step s .schedule_exit = some t → t = Sco.init) ∧
    (∀ s t, Snroc.step s .sched_switch_out = some t → t = Snroc.init) ∧
    (∀ s t, Scpd.step s .preempt_enable = some t → t = Scpd.init) ∧
    (∀ s t, Snep.step s .preempt_disable = some t → t = Snep.init) ∧
    (∀ s t, Snep.step s .preempt_enable = some t → t = Snep.init) ∧
    (∀ s t, Snep.step s .schedule_exit = some t → t = Snep.init) ∧
    (∀ s t, Sts.step s .schedule_exit = some t → t = Sts.init) ∧
    (∀ s t, Sssw.step s .sched_set_state_runnable = some t → t = Sssw.init) :=
  ⟨exactStart_spec Wip.mem_states (by decide), exactStart_spec Wwnr.mem_states (by decide),
   exactStart_spec Sco.mem_states (by decide), exactStart_spec Sco.mem_states (by decide),
   exactStart_spec Snroc.mem_states (by decide), exactStart_spec Scpd.mem_states (by decide),
   exactStart_spec Snep.mem_states (by decide), exactStart_spec Snep.mem_states (by decide),
   exactStart_spec Snep.mem_states (by decide), exactStart_spec Sts.mem_states (by decide),
   exactStart_spec Sssw.mem_states (by decide)⟩

/-- The two start events where synchronization is not exact. -/
theorem inexact_start_events :
    Nrp.step .any_thread_running .sched_need_resched = some .rescheduling ∧
    Nrp.init = .preempt_irq ∧
    Sssw.step .signal_wakeup .sched_wakeup = some .signal_wakeup ∧
    Sssw.init = .runnable := by decide

/-- Simulation for `nrp`: `preempt_irq` simulates `rescheduling`, and `nested_preempt`
simulates `any_thread_running`. -/
def nrpSim (a b : Nrp.State) : Bool :=
  a == b || (a == .rescheduling && b == .preempt_irq) ||
    (a == .any_thread_running && b == .nested_preempt)

/-- **`nrp`'s start in `preempt_irq` is sound.** The handler comment says "it is safer to
start the monitor always in preempt_irq, which may not mirror the system state". Whatever
the true successor of `sched_need_resched`, every continuation it allows is also accepted
from `preempt_irq`, so the shortcut never causes a false alarm. -/
theorem nrp_start_sound :
    ∀ s t, Nrp.step s .sched_need_resched = some t →
      ∀ w, runW Nrp.step t w ≠ none → runW Nrp.step Nrp.init w ≠ none :=
  soundStart_spec (R := nrpSim) Nrp.mem_states Nrp.mem_events (by decide)

/-- It can miss a detection. If the true state is `rescheduling`, then `schedule_entry`
followed by `schedule_entry_preempt` is an error, but the monitor started in `preempt_irq`
accepts it. -/
theorem nrp_start_misses :
    runW Nrp.step .rescheduling [.schedule_entry, .schedule_entry_preempt] = none ∧
    runW Nrp.step Nrp.init [.schedule_entry, .schedule_entry_preempt] ≠ none := by decide

/-- Simulation for `sssw`: `runnable` simulates `signal_wakeup`. -/
def ssswSim (a b : Sssw.State) : Bool :=
  a == b || (a == .signal_wakeup && b == .runnable)

/-- **`sssw`'s start on `sched_wakeup` is sound.** The handler comment says "Wakeup can also
lead to signal_wakeup although the system is actually runnable. The monitor can safely
start with this event." -/
theorem sssw_wakeup_start_sound :
    ∀ s t, Sssw.step s .sched_wakeup = some t →
      ∀ w, runW Sssw.step t w ≠ none → runW Sssw.step Sssw.init w ≠ none :=
  soundStart_spec (R := ssswSim) Sssw.mem_states Sssw.mem_events (by decide)

/-- A blocking switch right after a wakeup that kept a pending signal is an error from
`signal_wakeup`. It goes unreported if monitoring starts on that wakeup. -/
theorem sssw_start_misses :
    runW Sssw.step .signal_wakeup [.sched_switch_blocking] = none ∧
    runW Sssw.step Sssw.init [.sched_switch_blocking] ≠ none := by decide

/-! ### Part 3: JSA 2020 canonical model -/

def coreStates : List CoreState :=
  [(.enabled, .noIRQ, .thread), (.enabled, .noIRQ, .scheduler),
   (.enabled, .masked, .thread), (.enabled, .masked, .scheduler),
   (.enabled, .handling, .thread), (.enabled, .handling, .scheduler),
   (.disabled, .noIRQ, .thread), (.disabled, .noIRQ, .scheduler),
   (.disabled, .masked, .thread), (.disabled, .masked, .scheduler),
   (.disabled, .handling, .thread), (.disabled, .handling, .scheduler),
   (.scheduling, .noIRQ, .thread), (.scheduling, .noIRQ, .scheduler),
   (.scheduling, .masked, .thread), (.scheduling, .masked, .scheduler),
   (.scheduling, .handling, .thread), (.scheduling, .handling, .scheduler)]

theorem mem_coreStates (q : CoreState) : q ∈ coreStates := by
  rcases q with ⟨p, i, c⟩
  cases p <;> cases i <;> cases c <;> decide

def syncEvents : List SyncEvent :=
  [.preempt .disable, .preempt .enable, .preempt .disableSched, .preempt .enableSched,
   .irq .localDisable, .irq .localEnable, .irq .hwDisable, .irq .hwEnable,
   .notify .waking, .notify .needResched,
   .scheduler .scheduleEntry, .scheduler .scheduleExit,
   .switch .switchIn, .switch .switchInOther, .switch .switchSuspend,
   .switch .switchPreempt, .switch .switchOutOther, .switch .switchBlocking,
   .taskState .setRunnable, .taskState .setSleepable] ++
  ([LockKind.mutex, .read, .write].flatMap fun k =>
    [LockAction.lock, .blocked, .acquired, .abandon].map fun a => SyncEvent.lock k a)

theorem mem_syncEvents (e : SyncEvent) : e ∈ syncEvents := by
  cases e with
  | preempt e => cases e <;> decide
  | irq e => cases e <;> decide
  | notify e => cases e <;> decide
  | scheduler e => cases e <;> decide
  | switch e => cases e <;> decide
  | taskState e => cases e <;> decide
  | lock k a => cases k <;> cases a <;> decide

def jstep (q : CoreState) (e : SyncEvent) : Option CoreState := canonicalSyncModel.δ e q

def q0 : CoreState := (.enabled, .noIRQ, .thread)

private theorem fold_none (w : List SyncEvent) :
    w.foldl (fun o e => o.bind (canonicalSyncModel.δ e)) none = none := by
  induction w with
  | nil => rfl
  | cons _ w ih => exact ih

theorem runFrom_eq_runW (q : CoreState) (w : List SyncEvent) :
    canonicalSyncModel.runFrom q w = runW jstep q w := by
  induction w generalizing q with
  | nil => rfl
  | cons e w ih =>
    unfold Generator.runFrom at ih ⊢
    simp only [List.foldl_cons, runW]
    show List.foldl _ (jstep q e) w = _
    cases jstep q e with
    | none => exact fold_none w
    | some q' => exact ih q'

/-- The canonical model's language, as `runW` over `jstep`. -/
theorem canonical_run_eq (w : List SyncEvent) :
    canonicalSyncModel.run w = runW jstep q0 w :=
  runFrom_eq_runW q0 w

/-- Simulation of the JSA canonical model by an upstream monitor under an event map `φ`. -/
def jsaSimCheck {S E : Type} (ustep : S → E → Option S) (ustates : List S)
    (φ : SyncEvent → List E) (R : CoreState → S → Bool) : Bool :=
  coreStates.all fun q => ustates.all fun u => !R q u || syncEvents.all fun e =>
    match jstep q e with
    | none => true
    | some q' =>
      match runW ustep u (φ e) with
      | some u' => R q' u'
      | none => false

theorem jsaSim_sound {S E : Type} {ustep : S → E → Option S} {ustates : List S}
    {φ : SyncEvent → List E} {R : CoreState → S → Bool} (hU : ∀ u, u ∈ ustates)
    (h : jsaSimCheck ustep ustates φ R = true) :
    ∀ w q q' u, R q u = true → runW jstep q w = some q' →
      ∃ u', runW ustep u (w.flatMap φ) = some u' ∧ R q' u' = true := by
  intro w
  induction w with
  | nil =>
    intro q q' u hR hq
    simp only [runW, Option.some.injEq] at hq
    subst hq
    exact ⟨u, rfl, hR⟩
  | cons e w ih =>
    intro q q' u hR hq
    cases hqe : jstep q e with
    | none => simp [runW, hqe] at hq
    | some q1 =>
      simp only [runW, hqe] at hq
      unfold jsaSimCheck at h
      rw [List.all_eq_true] at h
      have h1 := h q (mem_coreStates q)
      rw [List.all_eq_true] at h1
      have h2 := h1 u (hU u)
      simp only [hR, Bool.not_true, Bool.false_or, List.all_eq_true] at h2
      have h3 := h2 e (mem_syncEvents e)
      rw [hqe] at h3
      cases hu : runW ustep u (φ e) with
      | none => rw [hu] at h3; cases h3
      | some u1 =>
        rw [hu] at h3
        obtain ⟨u', hu', hR'⟩ := ih q1 q' u1 h3 hq
        refine ⟨u', ?_, hR'⟩
        rw [List.flatMap_cons, runW_append, hu]
        exact hu'

/-! ### Part 4: `wip` -/

/-- JSA events → `wip` tracepoint events. -/
def wipMap : SyncEvent → List Wip.Event
  | .preempt .disable | .preempt .disableSched => [.preempt_disable]
  | .preempt .enable | .preempt .enableSched => [.preempt_enable]
  | .notify .waking => [.sched_waking]
  | _ => []

def toSEFMState : Wip.State → WIP.State
  | .preemptive => .preemptive
  | .non_preemptive => .nonPreemptive

def toSEFMEvent : Wip.Event → WIP.Event
  | .preempt_disable => .preemptDisable
  | .preempt_enable => .preemptEnable
  | .sched_waking => .schedWaking

/-- **Upstream `wip` is the SEFM 2019 Figure 4 automaton** (`LinuxRV.WIP.model`), cell by
cell, with the same initial state. -/
theorem wip_eq_sefm :
    (∀ s e, WIP.model.δ (toSEFMEvent e) (toSEFMState s) = (Wip.step s e).map toSEFMState) ∧
    toSEFMState Wip.init = WIP.model.q0 := by
  refine ⟨?_, rfl⟩
  intro s e
  cases s <;> cases e <;> rfl

def wipRel (q : CoreState) (u : Wip.State) : Bool :=
  (q.1 == .enabled) == (u == .preemptive)

/-- **JSA-legal behavior is `wip`-legal.** Every trace of the 18-state canonical model maps
to a trace that `wip` accepts. `wip` ends in `preemptive` exactly when JSA has preemption
enabled. -/
theorem jsa_legal_accepted_by_wip (w : List SyncEvent) (q : CoreState)
    (h : canonicalSyncModel.run w = some q) :
    ∃ u, runW Wip.step Wip.init (w.flatMap wipMap) = some u ∧
      (u = .preemptive ↔ q.1 = .enabled) := by
  rw [canonical_run_eq] at h
  obtain ⟨u, hu, hR⟩ := jsaSim_sound (ustep := Wip.step) (φ := wipMap) (R := wipRel)
    Wip.mem_states (by decide) w q0 q
    Wip.init (by decide) h
  refine ⟨u, hu, ?_⟩
  rcases q with ⟨p, i, c⟩
  cases p <;> cases u <;> simp_all [wipRel]

/-! ### Part 5: `opid` guards -/

/-- The raw IRQ value and Boolean preemption value returned by `ha_get_env` in `opid.c`. -/
structure OpidEnv where
  irqOff : UInt64
  preemptOff : Bool
  deriving DecidableEq, Repr

/-- `ha_verify_guards` in `opid.c`, matching `opid.dot`. -/
def opidGuard : Opid.Event → OpidEnv → Bool
  | .sched_need_resched, v => v.irqOff == 1
  | .sched_waking, v => (v.irqOff == 1) && v.preemptOff

/-- The normalized guard inputs for a JSA state under `CONFIG_PREEMPTION`. The IRQ value
is 1 while IRQs are software-masked or a hardirq is being handled.
`(preempt_count() & PREEMPT_MASK) > 0` is true while a thread or the scheduler has
preemption disabled. At `v7.4-rc2` the probe runs under `guard(srcu_fast_notrace)`
(`tracepoint.h:315`), and `__srcu_read_lock_fast()` does not touch the preempt count, so the
`> 0` threshold reads the caller's state. -/
def opidEnv (q : CoreState) : OpidEnv :=
  ⟨if q.2.1 == .noIRQ then 0 else 1, q.1 != .enabled⟩

/-- With a normalized IRQ value, `opid`'s waking guard agrees with JSA `S02` in every core
state. -/
theorem opid_waking_agrees (q : CoreState) :
    (jstep q (.notify .waking)).isSome = opidGuard .sched_waking (opidEnv q) := by
  rcases q with ⟨p, i, c⟩
  cases p <;> cases i <;> cases c <;> decide

/-- With a normalized IRQ value, `opid`'s need-resched guard accepts wherever JSA `S02`
does. It also accepts need-resched with preemption enabled and IRQs off, as documented
for RCU. -/
theorem opid_need_resched_weaker :
    (∀ q, (jstep q (.notify .needResched)).isSome = true →
      opidGuard .sched_need_resched (opidEnv q) = true) ∧
    opidGuard .sched_need_resched (opidEnv (.enabled, .masked, .thread)) = true ∧
    jstep (.enabled, .masked, .thread) (.notify .needResched) = none := by
  refine ⟨?_, by decide, by decide⟩
  intro q
  rcases q with ⟨p, i, c⟩
  cases p <;> cases i <;> cases c <;> decide

theorem opid_table_trivial (e : Opid.Event) : Opid.step .any e = some .any := by
  cases e <;> rfl

/-- With preemption disabled and the CPSR IRQ mask set, both operations satisfy JSA.
The tagged guards reject the raw ARM32 mask. Both accept the normalized value. -/
theorem opid_arm32_irq_mask_mismatch :
    let q : CoreState := (.disabled, .masked, .thread)
    let normalized := opidEnv q
    let raw := { normalized with irqOff := 0x80 }
    (jstep q (.notify .waking)).isSome = true ∧
    (jstep q (.notify .needResched)).isSome = true ∧
    opidGuard .sched_waking raw = false ∧
    opidGuard .sched_need_resched raw = false ∧
    opidGuard .sched_waking normalized = true ∧
    opidGuard .sched_need_resched normalized = true := by
  decide

/-- Guard input at the two `sched_waking` emissions in `try_to_wake_up()`
(`kernel/sched/core.c:4332–4377`). The self-wakeup branch preserves the caller's IRQ
state. The other branch masks IRQs. Both disable preemption and emit only when the state
check passes. `maskedIrqValue` is the architecture's value for masked IRQs. -/
def opidWakingInput (maskedIrqValue : UInt64) (selfWakeup stateMatches callerIrqsOff : Bool) :
    Option OpidEnv :=
  if stateMatches then
    some ⟨if !selfWakeup || callerIrqsOff then maskedIrqValue else 0, true⟩
  else none

/-- After normalization, the waking guard rejects exactly the emitted self-wakeups
whose callers leave IRQs enabled. The model takes caller reachability as an input. -/
theorem opid_waking_rejection_normalized (selfWakeup stateMatches callerIrqsOff : Bool) :
    ((opidWakingInput 1 selfWakeup stateMatches callerIrqsOff).map
      (opidGuard .sched_waking) == some false) =
      (stateMatches && selfWakeup && !callerIrqsOff) := by
  cases selfWakeup <;> cases stateMatches <;> cases callerIrqsOff <;> decide

/-! ### Part 6: Where upstream is stricter than the seven-automaton subsystem -/

/-- JSA events → `sts` tracepoint events when the IRQ entry probe is attached. -/
def stsMap : SyncEvent → List Sts.Event
  | .irq .localDisable => [.irq_disable]
  | .irq .localEnable => [.irq_enable]
  | .irq .hwDisable => [.irq_disable, .irq_entry]
  | .irq .hwEnable => [.irq_enable]
  | .switch _ => [.sched_switch]
  | .scheduler .scheduleEntry => [.schedule_entry]
  | .scheduler .scheduleExit => [.schedule_exit]
  | _ => []

/-- Five JSA-legal traces whose images `sts` rejects. They involve entry with IRQs masked,
exit without any IRQ transition, two switches, an IRQ enable after an accepted masked
exit, and a single switch after IRQs were enabled and then disabled again. The fourth and
fifth witnesses also identify the monitor state just before rejection. -/
theorem sts_stricter_than_jsa :
    let jsaOk := fun w => runW jstep q0 w ≠ none
    let stsRejects := fun w => runW Sts.step Sts.init (w.flatMap stsMap) = none
    let w1 : List SyncEvent := [.irq .localDisable, .scheduler .scheduleEntry]
    let w2 : List SyncEvent := [.scheduler .scheduleEntry, .scheduler .scheduleExit]
    let w3 : List SyncEvent := [.preempt .disableSched, .scheduler .scheduleEntry,
      .irq .localDisable, .switch .switchIn, .switch .switchIn]
    let w4 : List SyncEvent := [.scheduler .scheduleEntry, .irq .localDisable,
      .irq .localEnable, .irq .localDisable, .scheduler .scheduleExit, .irq .localEnable]
    let beforeSwitch : List SyncEvent := [.preempt .disableSched, .scheduler .scheduleEntry,
      .irq .localDisable, .irq .localEnable, .irq .localDisable]
    let w5 := beforeSwitch ++ [.switch .switchIn]
    (jsaOk w1 ∧ stsRejects w1) ∧ (jsaOk w2 ∧ stsRejects w2) ∧
    (jsaOk w3 ∧ stsRejects w3) ∧
    (jsaOk w4 ∧ runW Sts.step Sts.init (w4.dropLast.flatMap stsMap) = some .can_sched ∧
      stsRejects w4) ∧
    (jsaOk w5 ∧ runW Sts.step Sts.init (beforeSwitch.flatMap stsMap) = some .enable_to_exit ∧
      stsRejects w5) := by
  decide

/-- An IRQ between scheduler entry and the scheduler's own IRQ disable is legal in JSA.
If the vector has no entry probe attached to `sts`, the IRQ return moves `sts` to
`enable_to_exit`. The scheduler's IRQ disable leaves it there, and the switch is rejected.
With the entry probe, the same switch reaches `switching`. -/
theorem sts_rejects_switch_without_irq_entry :
    let beforeSwitch : List SyncEvent := [.preempt .disableSched, .scheduler .scheduleEntry,
      .irq .hwDisable, .irq .hwEnable, .irq .localDisable]
    let w := beforeSwitch ++ [.switch .switchIn]
    let withoutIrqEntry : SyncEvent → List Sts.Event
      | .irq .hwDisable => [.irq_disable]
      | e => stsMap e
    runW jstep q0 w ≠ none ∧
    runW Sts.step Sts.init (w.flatMap stsMap) = some .switching ∧
    runW Sts.step Sts.init (beforeSwitch.flatMap withoutIrqEntry) = some .enable_to_exit ∧
    runW Sts.step Sts.init (w.flatMap withoutIrqEntry) = none := by
  decide

/-- JSA events → `scpd`/`snep` tracepoint events. -/
def preemptSchedMap {E : Type} (pd pe se sx : E) : SyncEvent → List E
  | .preempt .disable | .preempt .disableSched => [pd]
  | .preempt .enable | .preempt .enableSched => [pe]
  | .scheduler .scheduleEntry => [se]
  | .scheduler .scheduleExit => [sx]
  | _ => []

def scpdMap : SyncEvent → List Scpd.Event :=
  preemptSchedMap .preempt_disable .preempt_enable .schedule_entry .schedule_exit

def snepMap : SyncEvent → List Snep.Event :=
  preemptSchedMap .preempt_disable .preempt_enable .schedule_entry .schedule_exit

def scoMap : SyncEvent → List Sco.Event
  | .taskState _ => [.sched_set_state]
  | .scheduler .scheduleEntry => [.schedule_entry]
  | .scheduler .scheduleExit => [.schedule_exit]
  | _ => []

/-- **`scpd`, `snep` and `sco` encode JSA specifications outside our selected seven.**
Each witness is JSA-legal in the subsystem and rejected upstream. `scpd` requires
preemption disabled at `schedule_entry` (the omitted `S03`). `snep` forbids preemption
toggles inside the scheduler. `sco` forbids `sched_set_state` inside the scheduler. -/
theorem scpd_snep_sco_outside_subsystem :
    (runW jstep q0 [.scheduler .scheduleEntry] ≠ none ∧
      runW Scpd.step Scpd.init ([SyncEvent.scheduler .scheduleEntry].flatMap scpdMap) = none) ∧
    (runW jstep q0 [.scheduler .scheduleEntry, .preempt .disable] ≠ none ∧
      runW Snep.step Snep.init
        ([SyncEvent.scheduler .scheduleEntry, .preempt .disable].flatMap snepMap) = none) ∧
    (runW jstep q0 [.scheduler .scheduleEntry, .taskState .setRunnable] ≠ none ∧
      runW Sco.step Sco.init
        ([SyncEvent.scheduler .scheduleEntry, .taskState .setRunnable].flatMap scoMap) = none) := by
  decide

/-! ### Part 7: A JSA switch law missed by the five modeled monitors -/

/-- **Blind spot.** Disable preemption in thread context, enter `schedule()`, mask IRQs, and
switch. JSA rejects the switch, because `S07`/`G06` require preemption disabled *for
scheduling*. The five modeled per-CPU tables accept the projected trace. The comparison
uses event labels. The raw tracepoint also carries caller and parent IPs. The kernel's
`schedule_debug()` (`core.c:7236`) checks for extra preemption nesting via
`in_atomic_preempt_off()` (`:6169`) and can report "scheduling while atomic". -/
theorem switch_under_thread_preempt_disable_blind_spot :
    let w : List SyncEvent :=
      [.preempt .disable, .scheduler .scheduleEntry, .irq .localDisable, .switch .switchIn]
    runW jstep q0 (w.take 3) ≠ none ∧ runW jstep q0 w = none ∧
    runW Wip.step Wip.init (w.flatMap wipMap) ≠ none ∧
    runW Scpd.step Scpd.init (w.flatMap scpdMap) ≠ none ∧
    runW Snep.step Snep.init (w.flatMap snepMap) ≠ none ∧
    runW Sco.step Sco.init (w.flatMap scoMap) ≠ none ∧
    runW Sts.step Sts.init (w.flatMap stsMap) ≠ none := by
  decide

/-- The modeled maps that observe preemption toggles give both JSA disables the same
event label. -/
theorem thread_and_sched_disable_same_image :
    wipMap (.preempt .disable) = wipMap (.preempt .disableSched) ∧
    scpdMap (.preempt .disable) = scpdMap (.preempt .disableSched) ∧
    snepMap (.preempt .disable) = snepMap (.preempt .disableSched) := by
  decide

end LinuxRV.UpstreamAudit
