import LinuxRV.Monitor

/-! Per-object monitor storage lifetime and the SIGKILL / `TASK_DEAD` race.

A per-object monitor (nomiss) keeps one storage per target in a hash table. The
storage is keyed by the target address and holds an armed per-object timer. The
only destroy path for a task-keyed storage is the `sched_process_exit` probe
(`handle_exit`), which looks the storage up by the task address.

A task killed by SIGKILL is freed at its last context switch:
`finish_task_switch()` observes `prev_state == TASK_DEAD` and calls
`put_task_struct_rcu_user()`, while the task's `do_exit()` is still unwinding.
The `sched_process_exit` tracepoint fires later, from `do_exit()`, when the
task_struct is already gone. The exit probe then computes its key from freed
memory, misses the storage, and leaves it linked with an armed timer. The next
timer callback dereferences the dangling target: a KASAN slab-use-after-free in
`ha_monitor_timer_callback()`.

This module models that lifecycle as an executable microstep transition system
and proves both sides of the verdict:

1. `noFix_uaf_possible`: without a switch-time destroy there is a finite trace
   on which the timer reads a freed target.
2. `fix_sound`: destroying the storage from the scheduler switch when the
   outgoing task is `TASK_DEAD` (while the task is still valid) preserves the
   invariant that every linked storage's target is live, so no timer read is a
   use-after-free.

The model abstracts the hash table to a list, the set of live task addresses to
a list, and treats server storages (negative key, no task target) as target-less.
It does not model allocation, RCU grace periods, or concurrency; those are
discharged by the kernel patch and its KUnit/QEMU evidence, not here. -/

namespace LinuxRV.StorageLifetime

abbrev Addr := Nat
abbrev Key := Nat

/-- One per-object monitor storage entry (a hash-table node). -/
structure Storage where
  key : Key
  target : Option Addr
  linked : Bool
  timer : Bool
  deriving DecidableEq, Repr

/-- Abstract kernel state: the storage hash table, the live task addresses, and
whether the monitor is enabled. -/
structure KState where
  table : List Storage
  live : List Addr
  enabled : Bool
  deriving DecidableEq, Repr

/-- Events of the modeled lifecycle. `switchDead` is the outgoing task's final
context switch with `prev_state == TASK_DEAD`; `exitProbe` is the later
`sched_process_exit` probe; `timer` is a per-object timer callback. A task
storage is created armed, which is when the race window opens. -/
inductive Ev where
  | create (t : Addr)
  | createServer (id : Key)
  | switchDead (t : Addr)
  | exitProbe (t : Addr)
  | timer (k : Key)
  deriving DecidableEq, Repr

/-! ### State operations -/

def find (k : Key) (s : KState) : Option Storage :=
  s.table.find? (fun st => st.key == k)

/-- The timer callback reads a freed target: the storage is linked and armed,
its target is some task, and that task is no longer live. -/
def readsFreed (k : Key) (s : KState) : Prop :=
  ∃ st, find k s = some st ∧ st.linked = true ∧ st.timer = true ∧
    ∃ t, st.target = some t ∧ t ∉ s.live

/-! ### The two transition systems -/

/-- Without the fix: the `TASK_DEAD` switch only removes the task from the live
set; the storage is left for the (later, too-late) exit probe. -/
def stepNoFix : KState → Ev → KState
  | s, .create t =>
      if s.enabled && t ∈ s.live then { s with table := ⟨t, some t, true, true⟩ :: s.table } else s
  | s, .createServer id =>
      if s.enabled then { s with table := ⟨id, none, true, false⟩ :: s.table } else s
  | s, .switchDead t => { s with live := s.live.filter (fun a => a != t) }
  | s, .exitProbe t =>
      if t ∈ s.live then { s with table := s.table.filter (fun st => st.key != t) } else s
  | s, .timer _ => s

/-- With the fix: the `TASK_DEAD` switch destroys the storage by key while the
task is still live, before removing it from the live set. -/
def stepFix : KState → Ev → KState
  | s, .create t =>
      if s.enabled && t ∈ s.live then { s with table := ⟨t, some t, true, true⟩ :: s.table } else s
  | s, .createServer id =>
      if s.enabled then { s with table := ⟨id, none, true, false⟩ :: s.table } else s
  | s, .switchDead t =>
      { s with table := s.table.filter (fun st => st.key != t), live := s.live.filter (fun a => a != t) }
  | s, .exitProbe t =>
      if t ∈ s.live then { s with table := s.table.filter (fun st => st.key != t) } else s
  | s, .timer _ => s

def execNoFix : List Ev → KState → KState
  | [], s => s
  | e :: es, s => execNoFix es (stepNoFix s e)

def execFix : List Ev → KState → KState
  | [], s => s
  | e :: es, s => execFix es (stepFix s e)

/-! ### The bug is reachable without the fix -/

/-- A task storage is created armed for a live task, the task is SIGKILLed and
freed at its last switch, and the timer then fires on the freed target. -/
def bugTrace : List Ev :=
  [.create 101, .switchDead 101, .timer 101]

def bugStart : KState := ⟨[], [101], true⟩

theorem noFix_uaf_possible : readsFreed 101 (execNoFix bugTrace bugStart) := by
  refine ⟨⟨101, some 101, true, true⟩, by native_decide, rfl, rfl, 101, rfl, by native_decide⟩

/-! ### Soundness of the fix -/

/-- Every storage with a target is keyed by that target (task storages); server
storages have no target. -/
def Keyed (s : KState) : Prop :=
  ∀ st ∈ s.table, ∀ t, st.target = some t → st.key = t

/-- Every linked storage's target is a live task. -/
def Inv (s : KState) : Prop :=
  ∀ st ∈ s.table, st.linked → ∀ t, st.target = some t → t ∈ s.live

theorem keyed_preserved (s : KState) (e : Ev) : Keyed s → Keyed (stepFix s e) := by
  intro hk
  cases e with
  | create t =>
      by_cases h : s.enabled && decide (t ∈ s.live)
      · rw [stepFix]
        simp only [h, if_true]
        intro st hst t' ht
        rw [List.mem_cons] at hst
        rcases hst with hst | hst
        · subst st
          simp only at ht ⊢
          exact Option.some.inj ht
        · exact hk st hst t' ht
      · rw [stepFix]; simp only [h]; exact hk
  | createServer id =>
      by_cases h : s.enabled
      · rw [stepFix]
        simp only [h, if_true]
        intro st hst t' ht
        rw [List.mem_cons] at hst
        rcases hst with hst | hst
        · subst st
          cases ht
        · exact hk st hst t' ht
      · rw [stepFix]; simp only [h]; exact hk
  | switchDead t =>
      intro st hst t' ht
      rw [stepFix] at hst
      simp only [List.mem_filter] at hst
      exact hk st hst.1 t' ht
  | exitProbe t =>
      by_cases h : t ∈ s.live
      · intro st hst t' ht
        simp only [stepFix, h, if_true, List.mem_filter] at hst
        exact hk st hst.1 t' ht
      · rw [stepFix]; simp only [h]; exact hk
  | timer k => exact hk

theorem inv_preserved (s : KState) (e : Ev) : Keyed s → Inv s → Inv (stepFix s e) := by
  intro hk hi
  cases e with
  | create t =>
      by_cases h : s.enabled && decide (t ∈ s.live)
      · rw [stepFix]
        simp only [h, if_true]
        intro st hst hlink t' ht
        rw [List.mem_cons] at hst
        rcases hst with hst | hst
        · subst st
          simp only at ht ⊢
          have hteq : t = t' := Option.some.inj ht
          subst t'
          have hc : s.enabled = true ∧ decide (t ∈ s.live) = true := by simpa using h
          exact of_decide_eq_true hc.2
        · exact hi st hst hlink t' ht
      · rw [stepFix]; simp only [h]; exact hi
  | createServer id =>
      by_cases h : s.enabled
      · rw [stepFix]
        simp only [h, if_true]
        intro st hst hlink t' ht
        rw [List.mem_cons] at hst
        rcases hst with hst | hst
        · subst st
          cases ht
        · exact hi st hst hlink t' ht
      · rw [stepFix]; simp only [h]; exact hi
  | switchDead t =>
      intro st hst hlink t' ht
      rw [stepFix] at hst ⊢
      simp only [List.mem_filter] at hst ⊢
      have hst' : st ∈ s.table ∧ st.key != t := hst
      have hlive : t' ∈ s.live := hi st hst'.1 hlink t' ht
      refine ⟨hlive, ?_⟩
      rw [bne_iff_ne]
      intro heq
      have hkey : st.key = t := by
        have := hk st hst'.1 t' ht
        rwa [heq] at this
      have hne := hst'.2
      simp [hkey] at hne
  | exitProbe t =>
      by_cases h : t ∈ s.live
      · intro st hst hlink t' ht
        simp only [stepFix, h, if_true, List.mem_filter] at hst ⊢
        exact hi st hst.1 hlink t' ht
      · rw [stepFix]; simp only [h]; exact hi
  | timer k => exact hi

theorem fix_sound (s : KState) (tr : List Ev) :
    Keyed s → Inv s → Inv (execFix tr s) := by
  intro hk hi
  induction tr generalizing s with
  | nil => exact hi
  | cons e es ih =>
      exact ih (stepFix s e) (keyed_preserved s e hk) (inv_preserved s e hk hi)

theorem fix_no_uaf (s : KState) (tr : List Ev) (k : Key) :
    Keyed s → Inv s → ¬ readsFreed k (execFix tr s) := by
  intro hk hi
  have hinv := fix_sound s tr hk hi
  rintro ⟨st, hfind, hlink, htimer, t, htgt, hnot⟩
  have hmem : st ∈ (execFix tr s).table := List.mem_of_find?_eq_some hfind
  exact hnot (hinv st hmem hlink t htgt)

/-! ### Part 2: the `PF_EXITING` creation guard

`da_target_exiting()` (nomiss: `PF_EXITING`) is consulted when a storage is
published. A task that has set `PF_EXITING` is inside `do_exit()`: its storage
must not be (re-)published, or a create racing with the exit probe can leave a
storage behind after the destroy. This part models the create/destroy/exiting
interleaving and proves the guard refuses the publication while the unguarded
path resurrects the storage. -/

/-- State for the creation-guard model: the table, live tasks, tasks with
`PF_EXITING` set, and the enabled flag. -/
structure KState2 where
  table : List Storage
  live : List Addr
  exiting : List Addr
  enabled : Bool

inductive Ev2 where
  | create (t : Addr)
  | setExiting (t : Addr)
  | destroy (t : Addr)
  | free (t : Addr)
  | timer (k : Key)
  deriving DecidableEq, Repr

/-- Without the guard: `create` publishes a storage for any live task,
including one that is already exiting. -/
def stepNoGuard : KState2 → Ev2 → KState2
  | s, .create t =>
      if s.enabled && t ∈ s.live then { s with table := ⟨t, some t, true, true⟩ :: s.table } else s
  | s, .setExiting t => { s with exiting := t :: s.exiting }
  | s, .destroy t => { s with table := s.table.filter (fun st => st.key != t) }
  | s, .free t => { s with live := s.live.filter (fun a => a != t), exiting := s.exiting.filter (fun a => a != t) }
  | s, .timer _ => s

/-- With the guard: `create` refuses a task that is already exiting. -/
def stepGuard : KState2 → Ev2 → KState2
  | s, .create t =>
      if s.enabled && t ∈ s.live && t ∉ s.exiting then
        { s with table := ⟨t, some t, true, true⟩ :: s.table }
      else s
  | s, .setExiting t => { s with exiting := t :: s.exiting }
  | s, .destroy t => { s with table := s.table.filter (fun st => st.key != t) }
  | s, .free t => { s with live := s.live.filter (fun a => a != t), exiting := s.exiting.filter (fun a => a != t) }
  | s, .timer _ => s

def execNoGuard : List Ev2 → KState2 → KState2
  | [], s => s
  | e :: es, s => execNoGuard es (stepNoGuard s e)

def execGuard : List Ev2 → KState2 → KState2
  | [], s => s
  | e :: es, s => execGuard es (stepGuard s e)

/-- The guard refuses to publish a storage for an exiting task: the table is
unchanged. -/
theorem guard_create_refuses_exiting (s : KState2) (t : Addr) :
    t ∈ s.exiting → (stepGuard s (.create t)).table = s.table := by
  intro ht
  have hnot : ¬ ((s.enabled = true ∧ t ∈ s.live) ∧ ¬ t ∈ s.exiting) := by
    intro h
    rcases h with ⟨hAB, hne⟩
    exact hne ht
  simp [stepGuard, hnot]

/-- Without the guard the same create publishes a storage for the exiting task. -/
theorem noGuard_create_publishes_exiting (s : KState2) (t : Addr) :
    t ∈ s.exiting → t ∈ s.live → s.enabled = true →
    (stepNoGuard s (.create t)).table ≠ s.table := by
  intro ht hl he
  have htrue : (s.enabled = true ∧ t ∈ s.live) := by simp [he, hl]
  simp [stepNoGuard, htrue]

/-- A task storage is created, the task sets `PF_EXITING`, the exit probe
destroys the storage, and a racing create runs. Without the guard the storage
is resurrected; with the guard it stays destroyed. -/
def raceTrace : List Ev2 :=
  [.create 101, .setExiting 101, .destroy 101, .create 101]

def raceStart : KState2 := ⟨[], [101], [], true⟩

theorem noGuard_resurrects :
    (execNoGuard raceTrace raceStart).table ≠ [] := by
  native_decide

theorem guard_no_resurrection :
    (execGuard raceTrace raceStart).table = [] := by
  native_decide

end LinuxRV.StorageLifetime