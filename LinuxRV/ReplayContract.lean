import LinuxRV.Monitor
import LinuxRV.IRQVectors

/-! Replay contract for guarded table-driven Linux RV monitors with the three DA handler modes
(`ordinary`, `start`, `startRun`), per-CPU trace projection, PREEMPT_RT `sched_switch`
suspend-then-resume ordering, and dropped-record handling via legal completions and exact
resynchronization points.

This module extends `LinuxRV.Monitor` (the SEFM 2019 unguarded table-monitor theorem) to the
contract required by `IRQ-REVISION-MODEL-PLAN.md` (item 3):
1. **Guarded table monitor with 3 handler modes (`guardedTable_agrees`, `guardedReplay_correct`):**
   combines the compiled integer state-by-event matrix (`-1` for missing edges) with sampled
   per-transition guards, distinguishing missing table edges from failed guards, tracking
   synchronization skips, and identifying the exact zero-based first rejection.
2. **Per-CPU projection equivalence (`perCPU_replay_eq_projection`):** under complete, ordered
   multi-CPU capture, replaying the interleaved stream with per-CPU monitor slots produces the
   exact same final state, outcome stream, synchronization skip count, and first rejection on
   every CPU `c` as projecting the stream to CPU `c` first.
3. **PREEMPT_RT paired `sched_switch` ordering (`irqstate_rtSwitch_order`):** instantiates the
   guarded monitor on `IRQRevision.IRQState` and proves that suspend-then-resume order is sound
   for all four `(prevServing, nextServing)` pairs while resume-then-suspend spurs a false
   rejection on `(true, true)`.
4. **Dropped records, legal completions, and justified resynchronization
   (`dropped_record_inconclusive`, `resync_at_exact_start_sound`, `irqstate_exact_resync_points`):**
   adapts the ETFA observation idea (legal completions) to distinguish compatibility from a
   safety guarantee across a gap, and proves that resetting to unsynchronized after a gap
   recovers exact state and rejection agreement from the next justified resynchronization point. -/

namespace LinuxRV.ReplayContract

open RamadgeWonham.Shared
open LinuxRV.IRQRevision

/-! ### Part 1: Guarded table monitor and the three handler modes -/

/-- A finite guarded automaton whose partial transition function factors into an underlying
table transition `tableStep` (compilable to an integer matrix with `-1` sentinels) and a
sampled Boolean guard `guard`. -/
structure GuardedAutomaton (Q E V : Type) where
  q0 : Q
  tableStep : Q → E → Option Q
  guard : Q → E → V → Bool

/-- Underlying unguarded `Generator` of a `GuardedAutomaton`. -/
def GuardedAutomaton.toGenerator {Q E V : Type} (M : GuardedAutomaton Q E V) : Generator E where
  Q := Q
  q0 := M.q0
  Qm := {M.q0}
  δ e q := M.tableStep q e

/-- Guarded single-step transition: requires both a defined table edge and a satisfied guard. -/
def GuardedAutomaton.step {Q E V : Type} (M : GuardedAutomaton Q E V) (q : Q) (e : E) (v : V) :
    Option Q :=
  match M.tableStep q e with
  | some q' => if M.guard q e v then some q' else none
  | none => none

/-- Compiled table lookup combined with sampled guard evaluation. -/
def guardedTableStep {Q E V : Type} {n m : Nat} (M : GuardedAutomaton Q E V)
    (states : Q ≃ Fin n) (events : E ≃ Fin m) (q : Q) (e : E) (v : V) : Option (Fin n) :=
  let tbl := compileTable M.toGenerator states events
  match decodeCell tbl[states q][events e] with
  | some q' => if M.guard q e v then some q' else none
  | none => none

/-- The compiled SEFM transition matrix + guard check matches `GuardedAutomaton.step` on every
state, event, and sampled environment. -/
theorem guardedTable_agrees {Q E V : Type} {n m : Nat} (M : GuardedAutomaton Q E V)
    (states : Q ≃ Fin n) (events : E ≃ Fin m) (q : Q) (e : E) (v : V) :
    guardedTableStep M states events q e v = (M.step q e v).map states := by
  dsimp only [guardedTableStep, GuardedAutomaton.step]
  erw [compileTable_cell M.toGenerator states events q e]
  dsimp only [GuardedAutomaton.toGenerator]
  cases h : M.tableStep q e with
  | none => simp [encodeNext, decodeCell]
  | some q' =>
    simp [encodeNext, decodeCell, (states q').isLt]

/-- Exact failure cause for a rejected guarded transition. -/
inductive RejectReason where
  | missingEdge
  | failedGuard
  deriving DecidableEq, Repr

/-- The three Linux RV DA handler dispatch modes (`da_handle_event`, `da_handle_start_event`,
`da_handle_start_run_event`). -/
inductive HandlerMode where
  | ordinary
  | start
  | startRun
  deriving DecidableEq, Repr

/-- One captured handler invocation with its dispatch mode, event, and sampled guard environment. -/
structure Sample (E V : Type) where
  mode : HandlerMode
  event : E
  env : V
  deriving DecidableEq, Repr

/-- Diagnostic outcome of a single handler call during replay. -/
inductive StepOutcome (Q : Type) where
  /-- Unsynchronized `ordinary` event ignored while waiting for a start event. -/
  | ignored
  /-- Unsynchronized `start` event synchronized the monitor to `q0` and skipped evaluation. -/
  | synced (init : Q)
  /-- Valid transition from `pre` to `dst`. -/
  | accepted (pre dst : Q)
  /-- Rejection from `pre` with exact cause (`missingEdge` or `failedGuard`); monitor resets. -/
  | rejected (pre : Q) (reason : RejectReason)
  deriving DecidableEq, Repr

def StepOutcome.isRejection {Q : Type} : StepOutcome Q → Bool
  | .rejected _ _ => true
  | _ => false

def StepOutcome.isSyncSkip {Q : Type} : StepOutcome Q → Bool
  | .ignored => true
  | .synced _ => true
  | _ => false

/-- Classify a single active guarded transition from `pre` on `(e, v)`. -/
def evalActive {Q E V : Type} (M : GuardedAutomaton Q E V) (pre : Q) (e : E) (v : V) :
    Option Q × StepOutcome Q :=
  match M.tableStep pre e with
  | none => (none, .rejected pre .missingEdge)
  | some dst =>
    if M.guard pre e v then (some dst, .accepted pre dst)
    else (none, .rejected pre .failedGuard)

/-- Single-step DA handler dispatch for all three modes (`ordinary`, `start`, `startRun`). -/
def dispatchOne {Q E V : Type} (M : GuardedAutomaton Q E V) (m : Option Q) (s : Sample E V) :
    Option Q × StepOutcome Q :=
  match m, s.mode with
  | none, .ordinary => (none, .ignored)
  | none, .start => (some M.q0, .synced M.q0)
  | none, .startRun => evalActive M M.q0 s.event s.env
  | some pre, _ => evalActive M pre s.event s.env

/-- Full replay log over a trace: per-step outcomes and final monitor state. -/
def replayLog {Q E V : Type} (M : GuardedAutomaton Q E V) (m : Option Q) :
    List (Sample E V) → List (StepOutcome Q) × Option Q
  | [] => ([], m)
  | s :: rest =>
    let (m', out) := dispatchOne M m s
    let (outs, final) := replayLog M m' rest
    (out :: outs, final)

theorem replayLog_append {Q E V : Type} (M : GuardedAutomaton Q E V) (m : Option Q)
    (a b : List (Sample E V)) :
    replayLog M m (a ++ b) =
      ((replayLog M m a).1 ++ (replayLog M (replayLog M m a).2 b).1,
       (replayLog M (replayLog M m a).2 b).2) := by
  induction a generalizing m with
  | nil => simp [replayLog]
  | cons s rest ih =>
    simp only [List.cons_append, replayLog]
    rw [ih]

/-- Pure active guarded execution without reset (analogous to `Generator.runFrom`). -/
def runGuarded {Q E V : Type} (M : GuardedAutomaton Q E V) (q : Q) :
    List (Sample E V) → Option Q
  | [] => some q
  | s :: rest =>
    match M.step q s.event s.env with
    | some q' => runGuarded M q' rest
    | none => none

/-- First-rejection diagnostic record `(index, preState, sample, reason)`. -/
structure FirstRejection (Q E V : Type) where
  index : Nat
  preState : Q
  sample : Sample E V
  reason : RejectReason
  deriving DecidableEq, Repr

/-- Summary returned by `replay`: number of synchronization skips, final state, and first
rejection (if any). -/
structure ReplayReport (Q E V : Type) where
  syncSkips : Nat
  finalState : Option Q
  firstRejection : Option (FirstRejection Q E V)
  deriving DecidableEq, Repr

def replayAux {Q E V : Type} (M : GuardedAutomaton Q E V) (m : Option Q) (idx skips : Nat)
    (firstRej : Option (FirstRejection Q E V)) : List (Sample E V) → ReplayReport Q E V
  | [] => ⟨skips, m, firstRej⟩
  | s :: rest =>
    let (m', out) := dispatchOne M m s
    let skips' := if out.isSyncSkip then skips + 1 else skips
    let firstRej' :=
      match firstRej, out with
      | none, .rejected pre rsn => some ⟨idx, pre, s, rsn⟩
      | _, _ => firstRej
    replayAux M m' (idx + 1) skips' firstRej' rest

def replay {Q E V : Type} (M : GuardedAutomaton Q E V) (m : Option Q) (tr : List (Sample E V)) :
    ReplayReport Q E V :=
  replayAux M m 0 0 none tr

private lemma evalActive_eq_step {Q E V : Type} (M : GuardedAutomaton Q E V)
    (pre : Q) (e : E) (v : V) :
    ((evalActive M pre e v).1 = M.step pre e v) ∧
    (∀ dst, M.step pre e v = some dst → evalActive M pre e v = (some dst, .accepted pre dst)) ∧
    (M.tableStep pre e = none → evalActive M pre e v = (none, .rejected pre .missingEdge)) ∧
    (∀ dst, M.tableStep pre e = some dst → M.guard pre e v = false →
      evalActive M pre e v = (none, .rejected pre .failedGuard)) := by
  unfold evalActive GuardedAutomaton.step
  cases ht : M.tableStep pre e with
  | none => simp
  | some dst =>
    cases hg : M.guard pre e v with
    | false => simp
    | true => simp

private lemma replayAux_already_rejected {Q E V : Type} (M : GuardedAutomaton Q E V)
    (m : Option Q) (idx skips : Nat) (rej : FirstRejection Q E V) (tr : List (Sample E V)) :
    (replayAux M m idx skips (some rej) tr).firstRejection = some rej := by
  induction tr generalizing m idx skips with
  | nil => rfl
  | cons s rest ih =>
    simp only [replayAux]
    exact ih _ _ _

private lemma replayAux_active_ok_iff {Q E V : Type} (M : GuardedAutomaton Q E V)
    (p q : Q) (idx skips : Nat) (tr : List (Sample E V)) :
    (replayAux M (some p) idx skips none tr).firstRejection = none ∧
    (replayAux M (some p) idx skips none tr).finalState = some q ↔
      runGuarded M p tr = some q := by
  induction tr generalizing p idx skips with
  | nil => simp [replayAux, runGuarded]
  | cons s rest ih =>
    simp only [replayAux, dispatchOne, runGuarded]
    cases ht : M.tableStep p s.event with
    | none =>
      simp only [evalActive, ht, GuardedAutomaton.step, StepOutcome.isSyncSkip]
      constructor
      · rintro ⟨hrej, _⟩
        rw [replayAux_already_rejected] at hrej
        cases hrej
      · intro h; cases h
    | some p' =>
      cases hg : M.guard p s.event s.env with
      | false =>
        simp only [evalActive, ht, hg, GuardedAutomaton.step, Bool.false_eq_true, ↓reduceIte,
          StepOutcome.isSyncSkip]
        constructor
        · rintro ⟨hrej, _⟩
          rw [replayAux_already_rejected] at hrej
          cases hrej
        · intro h; cases h
      | true =>
        simp only [evalActive, ht, hg, GuardedAutomaton.step, ↓reduceIte, StepOutcome.isSyncSkip]
        exact ih p' (idx + 1) skips

private lemma replayAux_active_firstRej_iff {Q E V : Type} (M : GuardedAutomaton Q E V)
    (p pre : Q) (s : Sample E V) (rsn : RejectReason) (idx skips i : Nat)
    (tr : List (Sample E V)) :
    (replayAux M (some p) idx skips none tr).firstRejection = some ⟨i, pre, s, rsn⟩ ↔
      ∃ preW postW, tr = preW ++ s :: postW ∧ idx + preW.length = i ∧
        runGuarded M p preW = some pre ∧
        ((rsn = .missingEdge ∧ M.tableStep pre s.event = none) ∨
         (rsn = .failedGuard ∧ (M.tableStep pre s.event).isSome = true ∧
           M.guard pre s.event s.env = false)) := by
  induction tr generalizing p idx skips with
  | nil =>
    simp [replayAux]
  | cons a rest ih =>
    simp only [replayAux, dispatchOne]
    cases ht : M.tableStep p a.event with
    | none =>
      simp only [evalActive, ht, StepOutcome.isSyncSkip, replayAux_already_rejected,
        Option.some.injEq, FirstRejection.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨[], rest, rfl, Nat.add_zero idx, rfl, Or.inl ⟨rfl, ht⟩⟩
      · rintro ⟨_ | ⟨b, preW⟩, postW, htr, hlen, hrun, hcause⟩
        · simp only [List.nil_append, List.cons.injEq] at htr
          obtain ⟨rfl, rfl⟩ := htr
          simp only [runGuarded, Option.some.injEq] at hrun
          subst hrun
          simp only [List.length_nil, Nat.add_zero] at hlen
          rcases hcause with ⟨rfl, _⟩ | ⟨_, hsome, _⟩
          · exact ⟨hlen, rfl, rfl, rfl⟩
          · rw [ht] at hsome; cases hsome
        · simp only [List.cons_append, List.cons.injEq] at htr
          obtain ⟨rfl, _⟩ := htr
          simp [runGuarded, GuardedAutomaton.step, ht] at hrun
    | some p' =>
      cases hg : M.guard p a.event a.env with
      | false =>
        simp only [evalActive, ht, hg, Bool.false_eq_true, ↓reduceIte, StepOutcome.isSyncSkip,
          replayAux_already_rejected, Option.some.injEq, FirstRejection.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨[], rest, rfl, Nat.add_zero idx, rfl, Or.inr ⟨rfl, by simp [ht], hg⟩⟩
        · rintro ⟨_ | ⟨b, preW⟩, postW, htr, hlen, hrun, hcause⟩
          · simp only [List.nil_append, List.cons.injEq] at htr
            obtain ⟨rfl, rfl⟩ := htr
            simp only [runGuarded, Option.some.injEq] at hrun
            subst hrun
            simp only [List.length_nil, Nat.add_zero] at hlen
            rcases hcause with ⟨_, hnone⟩ | ⟨rfl, _, _⟩
            · rw [ht] at hnone; cases hnone
            · exact ⟨hlen, rfl, rfl, rfl⟩
          · simp only [List.cons_append, List.cons.injEq] at htr
            obtain ⟨rfl, _⟩ := htr
            simp [runGuarded, GuardedAutomaton.step, ht, hg] at hrun
      | true =>
        simp only [evalActive, ht, hg, ↓reduceIte, StepOutcome.isSyncSkip, Bool.false_eq_true]
        rw [ih p' (idx + 1) skips]
        constructor
        · rintro ⟨preW, postW, rfl, hlen, hrun, hcause⟩
          refine ⟨a :: preW, postW, rfl, ?_, ?_, hcause⟩
          · simp only [List.length_cons]; omega
          · simp [runGuarded, GuardedAutomaton.step, ht, hg, hrun]
        · rintro ⟨_ | ⟨b, preW⟩, postW, htr, hlen, hrun, hcause⟩
          · simp only [List.nil_append, List.cons.injEq] at htr
            obtain ⟨rfl, rfl⟩ := htr
            simp only [runGuarded, Option.some.injEq] at hrun
            subst hrun
            rcases hcause with ⟨_, hnone⟩ | ⟨_, _, hfalse⟩
            · rw [ht] at hnone; cases hnone
            · rw [hg] at hfalse; cases hfalse
          · simp only [List.cons_append, List.cons.injEq] at htr
            obtain ⟨rfl, rfl⟩ := htr
            refine ⟨preW, postW, rfl, ?_, ?_, hcause⟩
            · simp only [List.length_cons] at hlen; omega
            · simp [runGuarded, GuardedAutomaton.step, ht, hg] at hrun
              exact hrun

/-- **Guarded table-monitor replay correctness (extending `LinuxRV.monitor_correct`):**
From an active state `some p`, `replay M (some p) tr`:
1. Reports no rejection and reaches `some q` iff `runGuarded M p tr = some q`;
2. Reports `firstRejection = some ⟨i, pre, s, rsn⟩` iff `s` at zero-based index `i` is the first
   transition whose table edge is missing (`rsn = .missingEdge`) or whose sampled guard fails
   (`rsn = .failedGuard`). -/
theorem guardedReplay_correct {Q E V : Type} (M : GuardedAutomaton Q E V)
    (p : Q) (tr : List (Sample E V)) :
    (∀ q, (replay M (some p) tr).firstRejection = none ∧
          (replay M (some p) tr).finalState = some q ↔ runGuarded M p tr = some q) ∧
    (∀ i pre s rsn,
      (replay M (some p) tr).firstRejection = some ⟨i, pre, s, rsn⟩ ↔
        ∃ preW postW, tr = preW ++ s :: postW ∧ preW.length = i ∧
          runGuarded M p preW = some pre ∧
          ((rsn = .missingEdge ∧ M.tableStep pre s.event = none) ∨
           (rsn = .failedGuard ∧ (M.tableStep pre s.event).isSome = true ∧
             M.guard pre s.event s.env = false))) := by
  refine ⟨fun q => replayAux_active_ok_iff M p q 0 0 tr, fun i pre s rsn => ?_⟩
  simpa [replay, Nat.zero_add] using replayAux_active_firstRej_iff M p pre s rsn 0 0 i tr

/-- Unsynchronized startup characterization for the three handler modes:
`ordinary` events are ignored (`syncSkips + 1`, state stays `none`), `start` events synchronize
to `some M.q0` (`syncSkips + 1`, no transition evaluated), and `startRun` events synchronize and
immediately evaluate from `M.q0`. -/
theorem unsync_startup_modes {Q E V : Type} (M : GuardedAutomaton Q E V) (e : E) (v : V) :
    dispatchOne M none ⟨.ordinary, e, v⟩ = (none, .ignored) ∧
    dispatchOne M none ⟨.start, e, v⟩ = (some M.q0, .synced M.q0) ∧
    dispatchOne M none ⟨.startRun, e, v⟩ = evalActive M M.q0 e v :=
  ⟨rfl, rfl, rfl⟩

/-! ### Part 2: Per-CPU projection equivalence -/

/-- Project a multi-CPU captured stream to CPU `c`. -/
def projectCPU {CPU E V : Type} [DecidableEq CPU] (c : CPU)
    (tr : List (CPU × Sample E V)) : List (Sample E V) :=
  (tr.filter (fun r => r.1 == c)).map Prod.snd

/-- Execute a multi-CPU interleaved stream with independent per-CPU monitor states, recording
the `(cpu, outcome)` log and final per-CPU state map. -/
def multiCPUReplayLog {CPU Q E V : Type} [DecidableEq CPU] (M : GuardedAutomaton Q E V)
    (st : CPU → Option Q) : List (CPU × Sample E V) → List (CPU × StepOutcome Q) × (CPU → Option Q)
  | [] => ([], st)
  | (c, s) :: rest =>
    let (m', out) := dispatchOne M (st c) s
    let st' : CPU → Option Q := fun x => if x = c then m' else st x
    let (outs, final) := multiCPUReplayLog M st' rest
    ((c, out) :: outs, final)

/-- **Per-CPU projection equivalence:** under complete, ordered multi-CPU capture, replaying
the interleaved trace produces on every CPU `c` the exact same outcome stream and final state
as projecting the trace to CPU `c` and running single-CPU `replayLog`. -/
theorem perCPU_replayLog_eq_projection {CPU Q E V : Type} [DecidableEq CPU]
    (M : GuardedAutomaton Q E V) (st : CPU → Option Q) (tr : List (CPU × Sample E V)) (c : CPU) :
    ((multiCPUReplayLog M st tr).1.filter (fun r => r.1 == c)).map Prod.snd =
      (replayLog M (st c) (projectCPU c tr)).1 ∧
    (multiCPUReplayLog M st tr).2 c = (replayLog M (st c) (projectCPU c tr)).2 := by
  induction tr generalizing st with
  | nil =>
    simp [multiCPUReplayLog, projectCPU, replayLog]
  | cons r rest ih =>
    rcases r with ⟨c', s⟩
    by_cases hEq : c' = c
    · subst hEq
      have ih' := ih (fun x => if x = c' then (dispatchOne M (st c') s).1 else st x)
      simp only [↓reduceIte] at ih'
      simp only [multiCPUReplayLog, projectCPU, List.filter_cons, beq_self_eq_true, ↓reduceIte,
        List.map_cons, replayLog]
      exact ⟨congrArg ((dispatchOne M (st c') s).2 :: ·) ih'.1, ih'.2⟩
    · have hne : (c' == c) = false := beq_false_of_ne hEq
      have ih' := ih (fun x => if x = c' then (dispatchOne M (st c') s).1 else st x)
      simp only [Ne.symm hEq, ↓reduceIte] at ih'
      simp only [multiCPUReplayLog, projectCPU, List.filter_cons, hne, Bool.false_eq_true,
        ↓reduceIte]
      exact ih'

/-- Extract `(syncSkips, firstRejectionIdx)` purely from an outcome list. -/
def firstRejIndex {Q : Type} (idx : Nat) : List (StepOutcome Q) → Option (Nat × Q × RejectReason)
  | [] => none
  | .rejected pre rsn :: _ => some (idx, pre, rsn)
  | _ :: rest => firstRejIndex (idx + 1) rest

/-- Corollary: for every CPU `c`, the first rejection index, pre-state, failure reason,
synchronization skip count, and final state on CPU `c` agree between interleaved multi-CPU
replay and per-CPU projected replay. -/
theorem perCPU_replay_eq_projection {CPU Q E V : Type} [DecidableEq CPU]
    (M : GuardedAutomaton Q E V) (st : CPU → Option Q) (tr : List (CPU × Sample E V)) (c : CPU) :
    let cpuOuts := ((multiCPUReplayLog M st tr).1.filter (fun r => r.1 == c)).map Prod.snd
    let projLog := replayLog M (st c) (projectCPU c tr)
    (multiCPUReplayLog M st tr).2 c = projLog.2 ∧
    (cpuOuts.filter StepOutcome.isSyncSkip).length = (projLog.1.filter StepOutcome.isSyncSkip).length ∧
    firstRejIndex 0 cpuOuts = firstRejIndex 0 projLog.1 := by
  have ⟨h1, h2⟩ := perCPU_replayLog_eq_projection M st tr c
  exact ⟨h2, by rw [h1], by rw [h1]⟩

/-! ### Part 3: Instantiation on `IRQState` and paired RT `sched_switch` ordering -/

/-- Unguarded transition table of `IRQRevision.IRQState`. -/
def irqStateTableStep (s : IRQState.State) (e : IRQState.Event) : Option IRQState.State :=
  match s, e with
  | .idle, .hardEntry => some .hardirq
  | .idle, .softEntry => some .softirq
  | .idle, .softResume => some .softirq
  | .hardirq, .hardExit => some .idle
  | .hardirq, .softEntryFromHard => some .softFromHard
  | .softirq, .softExit => some .idle
  | .softirq, .softSuspend => some .idle
  | .softirq, .hardEntry => some .hardFromSoft
  | .hardFromSoft, .hardExit => some .softirq
  | .softFromHard, .softExitToHard => some .hardirq
  | .softFromHard, .hardEntry => some .hardFromSoftFromHard
  | .hardFromSoftFromHard, .hardExit => some .softFromHard
  | _, _ => none

/-- Sampled guard predicate of `IRQRevision.IRQState`. -/
def irqStateGuard (s : IRQState.State) (e : IRQState.Event) (v : IRQState.Env) : Bool :=
  match s, e with
  | .idle, .hardEntry => v.hard && !v.serving
  | .idle, .softEntry => !v.hard && v.serving
  | .idle, .softResume => !v.hard
  | .hardirq, .hardExit => v.hard && !v.serving
  | .hardirq, .softEntryFromHard => !v.hard && v.serving
  | .softirq, .softExit => !v.hard && v.serving
  | .softirq, .softSuspend => !v.hard
  | .softirq, .hardEntry => v.hard && v.serving
  | .hardFromSoft, .hardExit => v.hard && v.serving
  | .softFromHard, .softExitToHard => !v.hard && v.serving
  | .softFromHard, .hardEntry => v.hard && v.serving
  | .hardFromSoftFromHard, .hardExit => v.hard && v.serving
  | _, _ => false

/-- `IRQRevision.IRQState` packaged as a `GuardedAutomaton`. -/
def irqStateGuarded : GuardedAutomaton IRQState.State IRQState.Event IRQState.Env where
  q0 := .idle
  tableStep := irqStateTableStep
  guard := irqStateGuard

/-- Exact equivalence between `irqStateGuarded.step` and `IRQState.step`. -/
theorem irqStateGuarded_step_eq (s : IRQState.State) (e : IRQState.Event) (v : IRQState.Env) :
    irqStateGuarded.step s e v = IRQState.step s e v := by
  cases s <;> cases e <;> cases v.hard <;> cases v.serving <;> rfl

/-- Convert `IRQState.Mode` to `HandlerMode`. -/
def toHandlerMode : IRQState.Mode → HandlerMode
  | .ordinary => .ordinary
  | .start => .start
  | .startRun => .startRun

/-- Expand an RT `sched_switch(prevServing, nextServing)` record into suspend-then-resume samples. -/
def rtSwitchSamples (prevServing nextServing : Bool) (v : IRQState.Env) :
    List (Sample IRQState.Event IRQState.Env) :=
  (IRQState.rtSwitch prevServing nextServing).map fun (m, e) => ⟨toHandlerMode m, e, v⟩

/-- Reversed (buggy) resume-then-suspend expansion for comparison. -/
def rtSwitchSamplesReversed (prevServing nextServing : Bool) (v : IRQState.Env) :
    List (Sample IRQState.Event IRQState.Env) :=
  (if nextServing then [⟨.startRun, .softResume, v⟩] else []) ++
  (if prevServing then [⟨.start, .softSuspend, v⟩] else [])

def rtExpectedState (serving : Bool) : IRQState.State :=
  if serving then .softirq else .idle

/-- **Paired RT `sched_switch` ordering contract:**
1. Suspend-then-resume order (`rtSwitchSamples`) accepts all four `(prevServing, nextServing)`
   combinations whenever `!v.hard`, transitioning cleanly from `rtExpectedState prevServing`
   to `rtExpectedState nextServing` with zero rejections.
2. Reversing the order to resume-then-suspend rejects on `(true, true)` with `missingEdge`
   from `softirq` on `softResume`. -/
theorem irqstate_rtSwitch_order (prevServing nextServing : Bool) (v : IRQState.Env)
    (hh : v.hard = false) :
    (replay irqStateGuarded (some (rtExpectedState prevServing))
        (rtSwitchSamples prevServing nextServing v)).firstRejection = none ∧
    (replay irqStateGuarded (some (rtExpectedState prevServing))
        (rtSwitchSamples prevServing nextServing v)).finalState =
      some (rtExpectedState nextServing) ∧
    (replay irqStateGuarded (some .softirq)
        (rtSwitchSamplesReversed true true v)).firstRejection =
      some ⟨0, .softirq, ⟨.startRun, .softResume, v⟩, .missingEdge⟩ := by
  rcases v with ⟨h, sv⟩
  subst hh
  cases prevServing <;> cases nextServing <;> cases sv <;> decide

/-! ### Part 4: Dropped records, legal completions, and justified resynchronization -/

/-- A captured stream item: either a recorded handler sample or a known drop/loss gap. -/
inductive CaptureItem (E V : Type) where
  | obs (s : Sample E V)
  | lost
  deriving DecidableEq, Repr

/-- `Realizes items full` holds when `full` is obtained from `items` by replacing each `lost`
marker with some finite list of missing samples (ETFA legal-completion relation). -/
inductive Realizes {E V : Type} : List (CaptureItem E V) → List (Sample E V) → Prop where
  | nil : Realizes [] []
  | obs (s : Sample E V) {items : List (CaptureItem E V)} {full : List (Sample E V)} :
      Realizes items full → Realizes (.obs s :: items) (s :: full)
  | lost (dropped : List (Sample E V)) {items : List (CaptureItem E V)} {full : List (Sample E V)} :
      Realizes items full → Realizes (.lost :: items) (dropped ++ full)

theorem realizes_append {E V : Type} {i₁ i₂ : List (CaptureItem E V)}
    {f₁ f₂ : List (Sample E V)} (h₁ : Realizes i₁ f₁) (h₂ : Realizes i₂ f₂) :
    Realizes (i₁ ++ i₂) (f₁ ++ f₂) := by
  induction h₁ with
  | nil => exact h₂
  | obs s _ ih => exact .obs s ih
  | lost dropped _ ih =>
    rw [List.append_assoc]
    exact .lost dropped ih

theorem realizes_obs_list {E V : Type} (ws : List (Sample E V)) :
    Realizes (ws.map CaptureItem.obs) ws := by
  induction ws with
  | nil => exact .nil
  | cons s rest ih => exact .obs s ih

/-- A capture is *compatible* with `M` (from `m`) if some realization causes no rejection. -/
def Compatible {Q E V : Type} (M : GuardedAutomaton Q E V) (m : Option Q)
    (items : List (CaptureItem E V)) : Prop :=
  ∃ full, Realizes items full ∧ (replayLog M m full).1.any StepOutcome.isRejection = false

/-- A capture is *guaranteed safe* if every realization filling its gaps causes no rejection. -/
def GuaranteedSafe {Q E V : Type} (M : GuardedAutomaton Q E V) (m : Option Q)
    (items : List (CaptureItem E V)) : Prop :=
  ∀ full, Realizes items full → (replayLog M m full).1.any StepOutcome.isRejection = false

/-- **Dropped records are inconclusive:** the capture `[hardEntry, lost, hardExit]` is
legally compatible with `irqStateGuarded` (empty gap completion succeeds), yet NOT guaranteed
safe (a lost nested `hardEntry` inside the gap causes a rejection). -/
theorem dropped_record_inconclusive :
    let he : Sample IRQState.Event IRQState.Env := ⟨.startRun, .hardEntry, ⟨true, false⟩⟩
    let hx : Sample IRQState.Event IRQState.Env := ⟨.start, .hardExit, ⟨true, false⟩⟩
    let cap : List (CaptureItem IRQState.Event IRQState.Env) := [.obs he, .lost, .obs hx]
    Compatible irqStateGuarded (some .idle) cap ∧
    ¬ GuaranteedSafe irqStateGuarded (some .idle) cap := by
  intro he hx cap
  constructor
  · refine ⟨[he, hx], ?_, by decide⟩
    exact .obs he (.lost [] (.obs hx .nil))
  · intro hsafe
    have hreal : Realizes cap [he, he, hx] := .obs he (.lost [he] (.obs hx .nil))
    have hno := hsafe [he, he, hx] hreal
    have hrej : (replayLog irqStateGuarded (some .idle) [he, he, hx]).1.any
        StepOutcome.isRejection = true := by decide
    rw [hrej] at hno
    cases hno

/-- A `start` sample `s` is an *exact resynchronization point* if `s.mode = .start` and every
defined guarded transition on `(s.event, s.env)` lands in `M.q0`. -/
def ExactResyncSample {Q E V : Type} (M : GuardedAutomaton Q E V) (s : Sample E V) : Prop :=
  s.mode = .start ∧ ∀ q dst, M.step q s.event s.env = some dst → dst = M.q0

/-- **Justified resynchronization after a gap:**
Suppose a trace splits at an exact resynchronization sample `s` into `droppedPrefix ++ [s] ++ suffix`.
If the true (complete) execution did not reject at or before `s`, then resetting the replay
monitor to `none` immediately before `s` (discarding the lost prefix) synchronizes on `s` to
`some M.q0`, matching the true state after `s` and producing the **exact same outcomes and
final state on `suffix`** as the complete execution. -/
theorem resync_at_exact_start_sound {Q E V : Type} (M : GuardedAutomaton Q E V)
    (m0 : Option Q) (prefixFull suffix : List (Sample E V)) (s : Sample E V)
    (hresync : ExactResyncSample M s)
    (hnoRejAtS : (dispatchOne M (replayLog M m0 prefixFull).2 s).2.isRejection = false) :
    (dispatchOne M (replayLog M m0 prefixFull).2 s).1 = (dispatchOne M none s).1 ∧
    replayLog M (dispatchOne M none s).1 suffix =
      replayLog M (replayLog M m0 (prefixFull ++ [s])).2 suffix := by
  have hmode : s.mode = .start := hresync.1
  have hreset : dispatchOne M none s = (some M.q0, .synced M.q0) := by
    simp [dispatchOne, hmode]
  have htrue : (dispatchOne M (replayLog M m0 prefixFull).2 s).1 = some M.q0 := by
    cases hm : (replayLog M m0 prefixFull).2 with
    | none => simp [dispatchOne, hmode]
    | some pre =>
      rw [hm] at hnoRejAtS
      simp only [dispatchOne] at hnoRejAtS ⊢
      cases ht : M.tableStep pre s.event with
      | none => simp [evalActive, ht, StepOutcome.isRejection] at hnoRejAtS
      | some dst =>
        cases hg : M.guard pre s.event s.env with
        | false => simp [evalActive, ht, hg, StepOutcome.isRejection] at hnoRejAtS
        | true =>
          have hstep : M.step pre s.event s.env = some dst := by
            simp [GuardedAutomaton.step, ht, hg]
          have hdst : dst = M.q0 := hresync.2 pre dst hstep
          simp [evalActive, ht, hg, hdst]
  have hlog : (replayLog M m0 (prefixFull ++ [s])).2 = some M.q0 := by
    rw [replayLog_append]
    simpa [replayLog] using htrue
  rw [hreset, htrue, hlog]
  exact ⟨rfl, rfl⟩

/-- **`IRQState` exact resynchronization points:**
`hardExit` (with `hard = true, serving = false`), `softExit` (with `hard = false, serving = true`),
and `softSuspend` (with `hard = false`) are all justified exact resynchronization points to `idle`. -/
theorem irqstate_exact_resync_points (v : IRQState.Env) :
    ExactResyncSample irqStateGuarded ⟨.start, .hardExit, ⟨true, false⟩⟩ ∧
    ExactResyncSample irqStateGuarded ⟨.start, .softExit, ⟨false, true⟩⟩ ∧
    (v.hard = false → ExactResyncSample irqStateGuarded ⟨.start, .softSuspend, v⟩) := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, fun hh => ⟨rfl, ?_⟩⟩
  · intro q dst h; cases q <;> simp [irqStateGuarded, GuardedAutomaton.step, irqStateTableStep, irqStateGuard] at h; exact h.symm
  · intro q dst h; cases q <;> simp [irqStateGuarded, GuardedAutomaton.step, irqStateTableStep, irqStateGuard] at h; exact h.symm
  · intro q dst h
    rcases v with ⟨hrd, sv⟩; subst hh
    cases q <;> simp [irqStateGuarded, GuardedAutomaton.step, irqStateTableStep, irqStateGuard] at h
    exact h.symm

end LinuxRV.ReplayContract
