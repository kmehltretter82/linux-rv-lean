import LinuxRV.UpstreamAudit
import LinuxRV.ThreadSync

/-! Extended JSA 2020 scheduling and locking specifications beyond the seven-automaton subsystem
(`G06`, `S02`, `S17`, `S07`, `S08`, `S12`, `S22`) of `Definitions.Def_JSA2020_SyncModel`.

In `LinuxRV.UpstreamAudit.scpd_snep_sco_outside_subsystem`, three upstream Linux RV monitors
(`scpd`, `snep`, `sco`) rejected traces accepted by the seven-automaton subsystem because
they encode additional JSA 2020 specifications omitted from that subsystem:
1. **`S03` (scheduler calls require preemption disabled for scheduling, refining `scpd`):**
   `schedule_entry` and `schedule_exit` are permitted only in `PreemptState.scheduling`.
2. **`S04` (no preemption toggles inside `__schedule()`, encoding `snep`):**
   `preempt_disable`, `preempt_enable`, `preempt_disable_sched`, and `preempt_enable_sched`
   are permitted only in `SchedContext.thread`.
3. **`S05` (no `sched_set_state` inside `__schedule()`, encoding `sco`):**
   `setRunnable` and `setSleepable` are permitted only in `SchedContext.thread`.
4. **`S21` (sleeping-lock preemption and scheduler exclusion, extending `S12 ‖ S22`):**
   all twelve sleeping-lock operations (`mutex`, `read`, `write` × `lock`, `blocked`,
   `acquired`, `abandon`) are permitted only when preemption is enabled (`PreemptState.enabled`),
   IRQs are unmasked (`IRQState.noIRQ`), and execution is in thread context (`SchedContext.thread`).
5. **Sleeping-lock lifecycle (`G08` / `S11`):**
   tracks `unlocked → attempting(kind) → blocked(kind) → unlocked` per sleeping lock, ensuring
   `acquired`, `blocked`, and `abandon` match an active `lock` of the same `LockKind` and
   cannot be interleaved across lock kinds.

### Main results proved in this file

- **Exact product collapse (`extendedProduct_run_agrees`, `extended_reachable_iff`):**
  composing the 18-state canonical JSA model with `S03`, `S04`, `S05`, and `S21` collapses
  exactly to the 12-state trim `extendedSyncModel` (eliminating the 6 unreachable states where
  `c = .scheduler` and `p ≠ .scheduling`).
- **Nonblocking (`extendedSyncModel_nonblocking`, `extendedWithLock_nonblocking`):**
  both the 12-state extended model and its composition with the sleeping-lock lifecycle `G08`
  are Ramadge–Wonham nonblocking (`Generator.CoAccessible`).
- **Strict refinement & blind-spot closure (`extended_strict_refinement`,
  `extended_closes_blind_spot`):**
  every trace of `extendedSyncModel` is legal in `canonicalSyncModel`, and `extendedSyncModel`
  rejects all three `scpd`/`snep`/`sco` witnesses from `UpstreamAudit` as well as the
  `switch_under_thread_preempt_disable_blind_spot` trace already at `schedule_entry`.
- **Full upstream soundness (`extended_jsa_accepted_by_wip_scpd_snep_sco`):**
  every trace legal in `extendedSyncModel` is accepted by all four upstream per-CPU Linux RV
  monitors `wip`, `scpd`, `snep`, and `sco`, with exact state-correspondence invariants. -/

namespace JSA2020.Extended

open RamadgeWonham.Shared JSA2020 UpstreamRV LinuxRV.UpstreamAudit

/-! ### Part 1: Component specifications `S03`, `S04`, `S05`, `S21`, and lock lifecycle `G08` -/

/-- `S03` (JSA 2020): scheduler calls (`schedule_entry`, `schedule_exit`) require preemption
disabled *for scheduling* (`G06` state `.scheduling`), refining upstream `scpd`. -/
def s03 : Generator SyncEvent where
  Q := PreemptState
  q0 := .enabled
  Qm := {.enabled}
  δ e p := match e with
    | .preempt a => g06.δ a p
    | .scheduler _ => if p = .scheduling then some p else none
    | _ => some p

/-- `S04` (JSA 2020 / upstream `snep`): preemption cannot be disabled or enabled inside
`__schedule()`. -/
def s04 : Generator SyncEvent where
  Q := SchedContext
  q0 := .thread
  Qm := {.thread}
  δ e c := match e with
    | .scheduler .scheduleEntry => if c = .thread then some .scheduler else none
    | .scheduler .scheduleExit => if c = .scheduler then some .thread else none
    | .preempt _ => if c = .thread then some .thread else none
    | _ => some c

/-- `S05` (JSA 2020 / upstream `sco`): `sched_set_state` cannot occur inside `__schedule()`. -/
def s05 : Generator SyncEvent where
  Q := SchedContext
  q0 := .thread
  Qm := {.thread}
  δ e c := match e with
    | .scheduler .scheduleEntry => if c = .thread then some .scheduler else none
    | .scheduler .scheduleExit => if c = .scheduler then some .thread else none
    | .taskState _ => if c = .thread then some .thread else none
    | _ => some c

/-- `S21` (JSA 2020 sleeping-lock exclusion): sleeping-lock operations require preemption
enabled and thread context (combined with `S12 ‖ S22`'s `i = .noIRQ`). -/
def s21 : Generator SyncEvent where
  Q := PreemptState × SchedContext
  q0 := (.enabled, .thread)
  Qm := {(.enabled, .thread)}
  δ e s :=
    let (p, c) := s
    match e with
    | .preempt a => (g06.δ a p).map fun p' => (p', c)
    | .scheduler .scheduleEntry => if c = .thread then some (p, .scheduler) else none
    | .scheduler .scheduleExit => if c = .scheduler then some (p, .thread) else none
    | .lock _ _ => if p = .enabled ∧ c = .thread then some (p, c) else none
    | _ => some (p, c)

/-- Direct synchronous product `canonicalSyncModel ‖ s03 ‖ s04 ‖ s05 ‖ s21`. -/
abbrev ExtProductState := CoreState × PreemptState × SchedContext × SchedContext × (PreemptState × SchedContext)

def extendedProduct : Generator SyncEvent where
  Q := ExtProductState
  q0 := (canonicalSyncModel.q0, s03.q0, s04.q0, s05.q0, s21.q0)
  Qm := {q | q.1 ∈ canonicalSyncModel.Qm ∧ q.2.1 ∈ s03.Qm ∧ q.2.2.1 ∈ s04.Qm ∧
    q.2.2.2.1 ∈ s05.Qm ∧ q.2.2.2.2 ∈ s21.Qm}
  δ e q := do
    let c0 ← canonicalSyncModel.δ e q.1
    let c3 ← s03.δ e q.2.1
    let c4 ← s04.δ e q.2.2.1
    let c5 ← s05.δ e q.2.2.2.1
    let c21 ← s21.δ e q.2.2.2.2
    pure (c0, c3, c4, c5, c21)

/-- Direct extended canonical model over `CoreState` enforcing the 7-automaton subsystem plus
`S03`, `S04`, `S05`, and `S21`. -/
def extendedSyncModel : Generator SyncEvent where
  Q := CoreState
  q0 := (.enabled, .noIRQ, .thread)
  Qm := {(.enabled, .noIRQ, .thread)}
  δ e s :=
    let (p, i, c) := s
    match e with
    | .preempt .disable =>
        if p = .enabled ∧ c = .thread then some (.disabled, i, .thread) else none
    | .preempt .enable =>
        if p = .disabled ∧ c = .thread then some (.enabled, i, .thread) else none
    | .preempt .disableSched =>
        if p = .enabled ∧ c = .thread then some (.scheduling, i, .thread) else none
    | .preempt .enableSched =>
        if p = .scheduling ∧ i ≠ .handling ∧ c = .thread then some (.enabled, i, .thread) else none
    | .irq .localDisable =>
        if i = .noIRQ then some (p, .masked, c) else none
    | .irq .localEnable =>
        if i = .masked then some (p, .noIRQ, c) else none
    | .irq .hwDisable =>
        if i = .noIRQ then some (p, .handling, c) else none
    | .irq .hwEnable =>
        if i = .handling then some (p, .noIRQ, c) else none
    | .notify _ =>
        if p ≠ .enabled ∧ i ≠ .noIRQ then some (p, i, c) else none
    | .scheduler .scheduleEntry =>
        if p = .scheduling ∧ c = .thread ∧ i ≠ .handling then some (.scheduling, i, .scheduler) else none
    | .scheduler .scheduleExit =>
        if p = .scheduling ∧ c = .scheduler ∧ i ≠ .handling then some (.scheduling, i, .thread) else none
    | .switch _ =>
        if p = .scheduling ∧ i = .masked ∧ c = .scheduler then some (.scheduling, .masked, .scheduler) else none
    | .taskState _ =>
        if i ≠ .handling ∧ c = .thread then some (p, i, .thread) else none
    | .lock _ _ =>
        if p = .enabled ∧ i = .noIRQ ∧ c = .thread then some (.enabled, .noIRQ, .thread) else none

def embedExt (s : CoreState) : ExtProductState :=
  (s, s.1, s.2.2, s.2.2, (s.1, s.2.2))

private lemma runFrom_cons {α : Type} (G : Generator α) (q : G.Q) (a : α) (w : List α) :
    G.runFrom q (a :: w) = (G.δ a q).bind fun r => G.runFrom r w := by
  unfold Generator.runFrom
  simp only [List.foldl_cons, Option.bind_some]
  cases G.δ a q with
  | none =>
    induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  | some _ => rfl

/-- Exact one-step bisimulation between `extendedProduct` and `extendedSyncModel`. -/
theorem extendedProduct_step_agrees (s : CoreState) (e : SyncEvent) :
    extendedProduct.δ e (embedExt s) = (extendedSyncModel.δ e s).map embedExt := by
  rcases s with ⟨p, i, c⟩
  cases p <;> cases i <;> cases c <;> cases e with
  | preempt a => cases a <;> rfl
  | irq a => cases a <;> rfl
  | notify n => cases n <;> rfl
  | scheduler a => cases a <;> rfl
  | switch a => cases a <;> rfl
  | taskState a => cases a <;> rfl
  | lock k a => cases k <;> cases a <;> rfl

/-- Exact run-level equivalence between `canonicalSyncModel ‖ s03 ‖ s04 ‖ s05 ‖ s21` and
`extendedSyncModel` on every finite trace. -/
theorem extendedProduct_run_agrees (w : List SyncEvent) :
    extendedProduct.run w = (extendedSyncModel.run w).map embedExt := by
  suffices h : ∀ s : CoreState,
      extendedProduct.runFrom (embedExt s) w = (extendedSyncModel.runFrom s w).map embedExt from
    h (.enabled, .noIRQ, .thread)
  induction w with
  | nil => intro s; rfl
  | cons e rest ih =>
    intro s
    erw [runFrom_cons extendedProduct, runFrom_cons extendedSyncModel, extendedProduct_step_agrees]
    cases extendedSyncModel.δ e s with
    | none => rfl
    | some s' => exact ih s'

/-! ### Part 2: Exact 12-state reachability, nonblocking, and strict refinement -/

/-- The exact invariant characterizing the 12 reachable states of `extendedSyncModel`:
inside `__schedule()`, preemption is always disabled for scheduling. -/
def extValidState (s : CoreState) : Bool :=
  s.2.2 == .thread || s.1 == .scheduling

def extReachableStates : List CoreState :=
  [ (.enabled, .noIRQ, .thread), (.enabled, .masked, .thread), (.enabled, .handling, .thread)
  , (.disabled, .noIRQ, .thread), (.disabled, .masked, .thread), (.disabled, .handling, .thread)
  , (.scheduling, .noIRQ, .thread), (.scheduling, .masked, .thread), (.scheduling, .handling, .thread)
  , (.scheduling, .noIRQ, .scheduler), (.scheduling, .masked, .scheduler), (.scheduling, .handling, .scheduler) ]

theorem extReachableStates_length : extReachableStates.length = 12 := rfl

private lemma extendedSyncModel_preserves_valid {s t : CoreState} {e : SyncEvent}
    (hs : extValidState s = true) (hδ : extendedSyncModel.δ e s = some t) :
    extValidState t = true := by
  rcases s with ⟨p, i, c⟩
  cases p <;> cases i <;> cases c <;> simp [extValidState] at hs <;>
    cases e with
    | preempt a => cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
    | irq a => cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
    | notify n => cases n <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
    | scheduler a => cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
    | switch a => cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
    | taskState a => cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
    | lock k a => cases k <;> cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl

/-- Witness prefix reaching each of the 12 valid states from `q0`. -/
def reachWitness : CoreState → List SyncEvent
  | (.enabled, .noIRQ, .thread) => []
  | (.enabled, .masked, .thread) => [.irq .localDisable]
  | (.enabled, .handling, .thread) => [.irq .hwDisable]
  | (.disabled, .noIRQ, .thread) => [.preempt .disable]
  | (.disabled, .masked, .thread) => [.preempt .disable, .irq .localDisable]
  | (.disabled, .handling, .thread) => [.preempt .disable, .irq .hwDisable]
  | (.scheduling, .noIRQ, .thread) => [.preempt .disableSched]
  | (.scheduling, .masked, .thread) => [.preempt .disableSched, .irq .localDisable]
  | (.scheduling, .handling, .thread) => [.preempt .disableSched, .irq .hwDisable]
  | (.scheduling, .noIRQ, .scheduler) => [.preempt .disableSched, .scheduler .scheduleEntry]
  | (.scheduling, .masked, .scheduler) =>
      [.preempt .disableSched, .scheduler .scheduleEntry, .irq .localDisable]
  | (.scheduling, .handling, .scheduler) =>
      [.preempt .disableSched, .scheduler .scheduleEntry, .irq .hwDisable]
  | _ => []

/-- **Exact 12-state reachability:** a `CoreState` is reachable in `extendedSyncModel` iff
`extValidState s = true` (equivalently `s ∈ extReachableStates`). -/
theorem extended_reachable_iff (s : CoreState) :
    (∃ w, extendedSyncModel.run w = some s) ↔ extValidState s = true := by
  constructor
  · rintro ⟨w, hw⟩
    suffices h : ∀ q, extValidState q = true →
        ∀ t, extendedSyncModel.runFrom q w = some t → extValidState t = true from
      h (.enabled, .noIRQ, .thread) rfl s hw
    clear hw
    induction w with
    | nil =>
      intro q hq t ht
      simp [Generator.runFrom] at ht
      cases ht
      exact hq
    | cons e rest ih =>
      intro q hq t ht
      erw [runFrom_cons extendedSyncModel] at ht
      cases hδ : extendedSyncModel.δ e q with
      | none => simp [hδ] at ht
      | some q' =>
        rw [hδ] at ht
        exact ih q' (extendedSyncModel_preserves_valid hq hδ) t ht
  · intro hs
    refine ⟨reachWitness s, ?_⟩
    rcases s with ⟨p, i, c⟩
    cases p <;> cases i <;> cases c <;> simp [extValidState] at hs <;> rfl

/-- Witness suffix returning any of the 12 valid states back to `q0 = (.enabled, .noIRQ, .thread)`. -/
def returnWitness : CoreState → List SyncEvent
  | (.enabled, .noIRQ, .thread) => []
  | (.enabled, .masked, .thread) => [.irq .localEnable]
  | (.enabled, .handling, .thread) => [.irq .hwEnable]
  | (.disabled, .noIRQ, .thread) => [.preempt .enable]
  | (.disabled, .masked, .thread) => [.irq .localEnable, .preempt .enable]
  | (.disabled, .handling, .thread) => [.irq .hwEnable, .preempt .enable]
  | (.scheduling, .noIRQ, .thread) => [.preempt .enableSched]
  | (.scheduling, .masked, .thread) => [.irq .localEnable, .preempt .enableSched]
  | (.scheduling, .handling, .thread) => [.irq .hwEnable, .preempt .enableSched]
  | (.scheduling, .noIRQ, .scheduler) => [.scheduler .scheduleExit, .preempt .enableSched]
  | (.scheduling, .masked, .scheduler) =>
      [.irq .localEnable, .scheduler .scheduleExit, .preempt .enableSched]
  | (.scheduling, .handling, .scheduler) =>
      [.irq .hwEnable, .scheduler .scheduleExit, .preempt .enableSched]
  | _ => []

private lemma run_append_of_run {α : Type} (G : Generator α) {w t : List α} {q : G.Q}
    (hw : G.run w = some q) :
    G.run (w ++ t) = G.runFrom q t := by
  simp only [Generator.run, Generator.runFrom, List.foldl_append]
  rw [show w.foldl (fun o σ => o.bind (G.δ σ)) (some G.q0) = some q from hw]

/-- **`extendedSyncModel` is Ramadge–Wonham nonblocking (`CoAccessible`).** -/
theorem extendedSyncModel_nonblocking : extendedSyncModel.CoAccessible := by
  intro w hw
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hw
  have hvalid : extValidState q = true := (extended_reachable_iff q).1 ⟨w, hq⟩
  refine ⟨returnWitness q, (.enabled, .noIRQ, .thread), ?_, rfl⟩
  rw [run_append_of_run extendedSyncModel hq]
  rcases q with ⟨p, i, c⟩
  cases p <;> cases i <;> cases c <;> simp [extValidState] at hvalid <;> rfl

/-- Every legal trace of `extendedSyncModel` is legal in `canonicalSyncModel` and reaches the
same `CoreState`. -/
theorem extended_refines_canonical (w : List SyncEvent) {q : CoreState}
    (h : extendedSyncModel.run w = some q) :
    canonicalSyncModel.run w = some q := by
  suffices hs : ∀ s, extendedSyncModel.runFrom s w = some q →
      canonicalSyncModel.runFrom s w = some q from hs _ h
  clear h
  induction w with
  | nil => intro s hs; exact hs
  | cons e rest ih =>
    intro s hs
    erw [runFrom_cons extendedSyncModel] at hs
    erw [runFrom_cons canonicalSyncModel]
    cases hδ : extendedSyncModel.δ e s with
    | none => simp [hδ] at hs
    | some s' =>
      have hc : canonicalSyncModel.δ e s = some s' := by
        rcases s with ⟨p, i, c⟩
        cases p <;> cases i <;> cases c <;> cases e with
        | preempt a => cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
        | irq a => cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
        | notify n => cases n <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
        | scheduler a => cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
        | switch a => cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
        | taskState a => cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
        | lock k a => cases k <;> cases a <;> simp [extendedSyncModel] at hδ <;> cases hδ <;> rfl
      rw [hδ] at hs
      rw [hc]
      exact ih s' hs

/-- **`extendedSyncModel` closes all three `scpd`/`snep`/`sco` gaps, the sleeping-lock
preemption gap, AND the `switch_under_thread_preempt_disable_blind_spot` witness (at
`schedule_entry`).** -/
theorem extended_closes_gaps_and_blind_spot :
    -- S03 (`scpd` witness) rejected
    (canonicalSyncModel.run [.scheduler .scheduleEntry] ≠ none ∧
      extendedSyncModel.run [.scheduler .scheduleEntry] = none) ∧
    -- S04 (`snep` witness) rejected
    (canonicalSyncModel.run [.preempt .disableSched, .scheduler .scheduleEntry, .preempt .enableSched] ≠ none ∧
      extendedSyncModel.run [.preempt .disableSched, .scheduler .scheduleEntry, .preempt .enableSched] = none) ∧
    -- S05 (`sco` witness) rejected
    (canonicalSyncModel.run [.preempt .disableSched, .scheduler .scheduleEntry, .taskState .setRunnable] ≠ none ∧
      extendedSyncModel.run [.preempt .disableSched, .scheduler .scheduleEntry, .taskState .setRunnable] = none) ∧
    -- S21 (sleeping lock with preemption disabled) rejected
    (canonicalSyncModel.run [.preempt .disable, .lock .mutex .lock] ≠ none ∧
      extendedSyncModel.run [.preempt .disable, .lock .mutex .lock] = none) ∧
    -- Thread-preempt-disable switch blind spot rejected already at `schedule_entry`
    (canonicalSyncModel.run [.preempt .disable, .scheduler .scheduleEntry] ≠ none ∧
      extendedSyncModel.run [.preempt .disable, .scheduler .scheduleEntry] = none) := by
  decide

/-! ### Part 3: Full upstream soundness for `wip`, `scpd`, `snep`, and `sco` -/

private def extStep (s : CoreState) (e : SyncEvent) : Option CoreState :=
  extendedSyncModel.δ e s

private def extSim {U E : Type} (ustep : U → E → Option U) (φ : SyncEvent → List E)
    (R : CoreState → U → Bool) (ustates : List U) : Bool :=
  extReachableStates.all fun s =>
    ustates.all fun u =>
      !R s u || syncEvents.all fun e =>
        match extStep s e with
        | none => true
        | some s' =>
          match runW ustep u (φ e) with
          | some u' => R s' u'
          | none => false

private lemma mem_extReachableStates {s : CoreState} (h : extValidState s = true) :
    s ∈ extReachableStates := by
  rcases s with ⟨p, i, c⟩
  cases p <;> cases i <;> cases c <;> simp [extValidState] at h <;> decide

private theorem extSim_sound {U E : Type} {ustep : U → E → Option U} {φ : SyncEvent → List E}
    {R : CoreState → U → Bool} {ustates : List U}
    (hU : ∀ u, u ∈ ustates) (hsim : extSim ustep φ R ustates = true) :
    ∀ w s u, extValidState s = true → R s u = true →
      ∀ s', extendedSyncModel.runFrom s w = some s' →
        ∃ u', runW ustep u (w.flatMap φ) = some u' ∧ R s' u' = true := by
  intro w
  induction w with
  | nil =>
    intro s u _ hR s' hrun
    simp [Generator.runFrom] at hrun
    cases hrun
    exact ⟨u, rfl, hR⟩
  | cons e rest ih =>
    intro s u hval hR s' hrun
    erw [runFrom_cons extendedSyncModel] at hrun
    cases hδ : extendedSyncModel.δ e s with
    | none => simp [hδ] at hrun
    | some t =>
      rw [hδ] at hrun
      unfold extSim at hsim
      rw [List.all_eq_true] at hsim
      have h1 := hsim s (mem_extReachableStates hval)
      rw [List.all_eq_true] at h1
      have h2 := h1 u (hU u)
      simp only [hR, Bool.not_true, Bool.false_or, List.all_eq_true] at h2
      have h3 := h2 e (mem_syncEvents e)
      have hδ' : extStep s e = some t := hδ
      rw [hδ'] at h3
      cases hu : runW ustep u (φ e) with
      | none => rw [hu] at h3; cases h3
      | some u₁ =>
        rw [hu] at h3
        obtain ⟨u', hu', hR'⟩ :=
          ih t u₁ (extendedSyncModel_preserves_valid hval hδ) h3 s' hrun
        refine ⟨u', ?_, hR'⟩
        simp only [List.flatMap_cons, runW_append, hu]
        exact hu'

private def scpdRel (s : CoreState) (u : Scpd.State) : Bool :=
  match s.1, u with
  | .enabled, .cant_sched => true
  | .disabled, .can_sched => true
  | .scheduling, .can_sched => true
  | _, _ => false

private def snepRel (s : CoreState) (u : Snep.State) : Bool :=
  match s.2.2, u with
  | .thread, .non_scheduling_context => true
  | .scheduler, .scheduling_contex => true
  | _, _ => false

private def scoRel (s : CoreState) (u : Sco.State) : Bool :=
  match s.2.2, u with
  | .thread, .thread_context => true
  | .scheduler, .scheduling_context => true
  | _, _ => false

private def wipExtRel (s : CoreState) (u : Wip.State) : Bool :=
  match s.1, u with
  | .enabled, .preemptive => true
  | .disabled, .non_preemptive => true
  | .scheduling, .non_preemptive => true
  | _, _ => false

/-- **Full upstream soundness for all four non-IRQ-order per-CPU monitors:**
every trace legal in `extendedSyncModel` is accepted by upstream `wip`, `scpd`, `snep`, AND `sco`,
with exact state correspondence at the endpoint. -/
theorem extended_jsa_accepted_by_wip_scpd_snep_sco (w : List SyncEvent) {q : CoreState}
    (h : extendedSyncModel.run w = some q) :
    (∃ u, runW Wip.step Wip.init (w.flatMap wipMap) = some u ∧
      (u = .preemptive ↔ q.1 = .enabled)) ∧
    (∃ u, runW Scpd.step Scpd.init (w.flatMap scpdMap) = some u ∧
      (u = .cant_sched ↔ q.1 = .enabled)) ∧
    (∃ u, runW Snep.step Snep.init (w.flatMap snepMap) = some u ∧
      (u = .scheduling_contex ↔ q.2.2 = .scheduler)) ∧
    (∃ u, runW Sco.step Sco.init (w.flatMap scoMap) = some u ∧
      (u = .scheduling_context ↔ q.2.2 = .scheduler)) := by
  have hWip := extSim_sound (ustep := Wip.step) (φ := wipMap) (R := wipExtRel)
    Wip.mem_states (by decide) w (.enabled, .noIRQ, .thread) Wip.init rfl rfl q h
  have hScpd := extSim_sound (ustep := Scpd.step) (φ := scpdMap) (R := scpdRel)
    Scpd.mem_states (by decide) w (.enabled, .noIRQ, .thread) Scpd.init rfl rfl q h
  have hSnep := extSim_sound (ustep := Snep.step) (φ := snepMap) (R := snepRel)
    Snep.mem_states (by decide) w (.enabled, .noIRQ, .thread) Snep.init rfl rfl q h
  have hSco := extSim_sound (ustep := Sco.step) (φ := scoMap) (R := scoRel)
    Sco.mem_states (by decide) w (.enabled, .noIRQ, .thread) Sco.init rfl rfl q h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hWip with ⟨u, hu, hR⟩
    refine ⟨u, hu, ?_⟩
    rcases q with ⟨p, i, c⟩; cases p <;> cases u <;> simp_all [wipExtRel]
  · rcases hScpd with ⟨u, hu, hR⟩
    refine ⟨u, hu, ?_⟩
    rcases q with ⟨p, i, c⟩; cases p <;> cases u <;> simp_all [scpdRel]
  · rcases hSnep with ⟨u, hu, hR⟩
    refine ⟨u, hu, ?_⟩
    rcases q with ⟨p, i, c⟩; cases c <;> cases u <;> simp_all [snepRel]
  · rcases hSco with ⟨u, hu, hR⟩
    refine ⟨u, hu, ?_⟩
    rcases q with ⟨p, i, c⟩; cases c <;> cases u <;> simp_all [scoRel]

/-! ### Part 4: Sleeping-lock lifecycle (`G08` / `S11`) composed with `extendedSyncModel` -/

/-- Sleeping-lock acquisition lifecycle state for a thread:
`unlocked` → `attempting k` (after `lock k`) → `blocked k` (after `blocked k`) → `unlocked`
(after `acquired k` or `abandon k`). -/
inductive LockLifeState where
  | unlocked
  | attempting (kind : LockKind)
  | blocked (kind : LockKind)
  deriving DecidableEq

/-- Sleeping-lock lifecycle generator `G08` / `S11` over `SyncEvent`. -/
def lockLifecycle : Generator SyncEvent where
  Q := LockLifeState
  q0 := .unlocked
  Qm := {.unlocked}
  δ e l := match l, e with
    | .unlocked, .lock k .lock => some (.attempting k)
    | .attempting k, .lock k' .acquired => if k = k' then some .unlocked else none
    | .attempting k, .lock k' .blocked => if k = k' then some (.blocked k) else none
    | .blocked k, .lock k' .acquired => if k = k' then some .unlocked else none
    | .blocked k, .lock k' .abandon => if k = k' then some .unlocked else none
    | _, .lock _ _ => none
    | l, _ => some l

/-- Composed extended JSA model with sleeping-lock lifecycle (`extendedSyncModel ‖ lockLifecycle`). -/
def extendedWithLock : Generator SyncEvent where
  Q := CoreState × LockLifeState
  q0 := (extendedSyncModel.q0, lockLifecycle.q0)
  Qm := {q | q.1 ∈ extendedSyncModel.Qm ∧ q.2 ∈ lockLifecycle.Qm}
  δ e q := do
    let s' ← extendedSyncModel.δ e q.1
    let l' ← lockLifecycle.δ e q.2
    pure (s', l')

private def lockReturn : LockLifeState → List SyncEvent
  | .unlocked => []
  | .attempting k => [.lock k .acquired]
  | .blocked k => [.lock k .abandon]

private lemma extendedWithLock_runFrom_proj {s s' : CoreState} {l l' : LockLifeState}
    {w : List SyncEvent} (h : extendedWithLock.runFrom (s, l) w = some (s', l')) :
    extendedSyncModel.runFrom s w = some s' := by
  induction w generalizing s l with
  | nil =>
    simp [Generator.runFrom] at h ⊢
    cases h
    rfl
  | cons e rest ih =>
    erw [runFrom_cons extendedWithLock] at h
    erw [runFrom_cons extendedSyncModel]
    cases h1 : extendedSyncModel.δ e s with
    | none => simp [extendedWithLock, h1] at h
    | some s₁ =>
      cases h2 : lockLifecycle.δ e l with
      | none => simp [extendedWithLock, h1, h2] at h
      | some l₁ =>
        have h' : extendedWithLock.runFrom (s₁, l₁) rest = some (s', l') := by
          simpa [extendedWithLock, h1, h2] using h
        exact ih h'

private lemma extendedWithLock_runFrom_return (s : CoreState) (hs : extValidState s = true)
    (l : LockLifeState) :
    extendedWithLock.runFrom (s, l) (returnWitness s ++ lockReturn l) =
      some ((.enabled, .noIRQ, .thread), .unlocked) := by
  have h1 : extendedWithLock.runFrom (s, l) (returnWitness s) =
      some ((.enabled, .noIRQ, .thread), l) := by
    rcases s with ⟨p, i, c⟩
    cases p <;> cases i <;> cases c <;> simp [extValidState] at hs <;>
      cases l with
      | unlocked => rfl
      | attempting k => cases k <;> rfl
      | blocked k => cases k <;> rfl
  have h2 : extendedWithLock.runFrom ((.enabled, .noIRQ, .thread), l) (lockReturn l) =
      some ((.enabled, .noIRQ, .thread), .unlocked) := by
    cases l with
    | unlocked => rfl
    | attempting k => cases k <;> rfl
    | blocked k => cases k <;> rfl
  simp only [Generator.runFrom, List.foldl_append] at h1 h2 ⊢
  rw [h1]
  exact h2

/-- **`extendedWithLock` (`extendedSyncModel ‖ lockLifecycle`) is Ramadge–Wonham nonblocking.** -/
theorem extendedWithLock_nonblocking : extendedWithLock.CoAccessible := by
  intro w hw
  obtain ⟨⟨s, l⟩, hq⟩ := Option.isSome_iff_exists.1 hw
  have hs_run : extendedSyncModel.run w = some s := extendedWithLock_runFrom_proj hq
  have hvalid : extValidState s = true := (extended_reachable_iff s).1 ⟨w, hs_run⟩
  refine ⟨returnWitness s ++ lockReturn l, ((.enabled, .noIRQ, .thread), .unlocked), ?_, ⟨rfl, rfl⟩⟩
  rw [run_append_of_run extendedWithLock hq]
  exact extendedWithLock_runFrom_return s hvalid l

/-- Lock lifecycle witnesses: valid mutex block-and-abandon is accepted, whereas acquiring
without locking or abandoning a mismatched lock kind is rejected. -/
theorem lockLifecycle_witnesses :
    extendedWithLock.run [.lock .mutex .lock, .lock .mutex .blocked, .lock .mutex .abandon] =
      some ((.enabled, .noIRQ, .thread), .unlocked) ∧
    extendedWithLock.run [.lock .mutex .acquired] = none ∧
    extendedWithLock.run [.lock .mutex .lock, .lock .read .acquired] = none :=
  ⟨rfl, rfl, rfl⟩

end JSA2020.Extended
