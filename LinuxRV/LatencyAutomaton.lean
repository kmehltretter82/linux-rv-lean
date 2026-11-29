import Definitions.Def_ECRTS2020_LatencyAutomaton
import Mathlib.Tactic.Linarith

/-! Formal verification of the automata-based interference-free scheduling-latency bounds from:
- D. B. de Oliveira, D. Casini, R. S. de Oliveira, and T. Cucinotta,
  *Demystifying the Real-Time Linux Scheduling Latency*, ECRTS 2020
  (LIPIcs Vol. 165, Art. 9, pp. 9:1–9:23), §§3–4, Figures 19–22, Table 1, Lemmas 2–7.
- D. B. de Oliveira, *Automata-based Formal Analysis and Verification of the
  Real-Time Linux Kernel* (PhD thesis, 2020), Chapter 6 (§§6.1–6.2,
  Figures 75–78, Table 9, Lemmas 1–6).

### Main results proved in this file

1. **Sufficiency automata (`R12`, `R13`, `R14`)**:
   - `r12_nonblocking`, `r13_nonblocking`, `r14_nonblocking`: all three specifications are
     Ramadge–Wonham nonblocking (`CoAccessible`).
   - `r14_phaseRank_mono`: every non-`thread` transition of `R14` is monotone non-decreasing in
     `phaseRank`.
2. **Five-case classification (`ia`, `ib`, `ic`, `iia`, `iib`)**:
   - `latencyCase_isSome`: every valid `R14` cycle from `pd_id` to `thread` is classified by
     `classifyPath .pdId` into one of the five cases.
3. **Per-case interference-free latency bounds (ECRTS Lemmas 2–6 / Thesis Lemmas 1–5)**:
   - `latency_case_ia_ib`: in cases `(i-a)` and `(i-b)`, `r.totalIF ≤ p.D_PSD`.
   - `latency_case_ic`: in case `(i-c)`, `r.totalIF ≤ p.D_ST + p.D_PAIE + p.D_PSD`.
   - `latency_case_iia`: in case `(ii-a)`, `r.totalIF ≤ p.D_POID + p.D_PSD`.
   - `latency_case_iib`: in case `(ii-b)`, `r.totalIF ≤ p.D_POID + p.D_PAIE + p.D_PSD`.
4. **Unified interference-free scheduling-latency bound (ECRTS Lemma 7 / Thesis Lemma 6)**:
   - `interferenceFree_latency_bound`: for every `TimedLatencyRun` respecting `p`,
     `r.totalIF ≤ interferenceFreeBound p` (`= max p.D_ST p.D_POID + p.D_PAIE + p.D_PSD`). -/

namespace ECRTS2020

open RamadgeWonham.Shared

/-! ### 1. Nonblocking properties of `R12`, `R13`, and `R14` -/

private lemma run_append_of_run {α : Type} (G : Generator α) {w t : List α} {q : G.Q}
    (hw : G.run w = some q) :
    G.run (w ++ t) = G.runFrom q t := by
  simp only [Generator.run, Generator.runFrom, List.foldl_append]
  rw [show w.foldl (fun o σ => o.bind (G.δ σ)) (some G.q0) = some q from hw]

theorem r12_nonblocking : r12.CoAccessible := by
  intro w hw
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hw
  cases q with
  | thread =>
    exact ⟨[], .thread, by rw [run_append_of_run r12 hq]; rfl, rfl⟩
  | pd =>
    exact ⟨[.scheduleEntry, .preemptEnableSched], .thread,
      by rw [run_append_of_run r12 hq]; rfl, rfl⟩
  | sched =>
    exact ⟨[.preemptEnableSched], .thread,
      by rw [run_append_of_run r12 hq]; rfl, rfl⟩

theorem r13_nonblocking : r13.CoAccessible := by
  intro w hw
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hw
  cases q with
  | thread =>
    exact ⟨[], .thread, by rw [run_append_of_run r13 hq]; rfl, rfl⟩
  | bSwitch =>
    exact ⟨[.switchPreempt, .scheduleExit], .thread,
      by rw [run_append_of_run r13 hq]; rfl, rfl⟩
  | aSwitch =>
    exact ⟨[.scheduleExit], .thread,
      by rw [run_append_of_run r13 hq]; rfl, rfl⟩

theorem r14_nonblocking : r14.CoAccessible := by
  intro w hw
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hw
  cases q with
  | thread =>
    exact ⟨[], .thread, by rw [run_append_of_run r14 hq]; rfl, rfl⟩
  | pdId =>
    exact ⟨[.switchIn], .thread, by rw [run_append_of_run r14 hq]; rfl, rfl⟩
  | pdIe =>
    exact ⟨[.scheduleEntry, .switchIn], .thread,
      by rw [run_append_of_run r14 hq]; rfl, rfl⟩
  | peId =>
    exact ⟨[.preemptDisableSched, .switchIn], .thread,
      by rw [run_append_of_run r14 hq]; rfl, rfl⟩
  | ieResched =>
    exact ⟨[.scheduleEntry, .switchIn], .thread,
      by rw [run_append_of_run r14 hq]; rfl, rfl⟩
  | peIe =>
    exact ⟨[.preemptDisableSched, .switchIn], .thread,
      by rw [run_append_of_run r14 hq]; rfl, rfl⟩
  | sched =>
    exact ⟨[.switchIn], .thread, by rw [run_append_of_run r14 hq]; rfl, rfl⟩

/-! ### 2. Monotonicity of `phaseRank` and structural decomposition of `visitedStatesAux` -/

theorem r14_phaseRank_mono {s s' : R14State} {e : R14Event}
    (hs : s ≠ .thread) (hδ : r14.δ e s = some s') :
    s.phaseRank ≤ s'.phaseRank := by
  cases s <;> cases e <;> simp [r14] at hs hδ <;> cases hδ <;> decide

lemma visitedStatesAux_sum_eq (s : R14State) :
    ∀ steps : List (ℝ × R14Event),
      validUntilThread s (steps.map Prod.snd) →
      ((visitedStatesAux s steps).map Prod.snd).sum = (steps.map Prod.fst).sum
  | [], h => by simp [validUntilThread] at h
  | [(dt, e)], h => by
    simp only [List.map_cons, List.map_nil, validUntilThread] at h
    rcases h with ⟨_, hδ⟩
    simp [visitedStatesAux, hδ]
  | (dt, e) :: (dt', e') :: rest, h => by
    simp only [List.map_cons, validUntilThread] at h
    rcases h with ⟨_, hrest⟩
    cases hδ : r14.δ e s with
    | none => simp [hδ] at hrest
    | some s' =>
      simp only [hδ] at hrest
      rcases hrest with ⟨_, hv⟩
      have ih := visitedStatesAux_sum_eq s' ((dt', e') :: rest) hv
      rw [visitedStatesAux, hδ]
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      linarith

/-- Decomposition of `visitedStatesAux` starting from `.sched`: every visited state is `.sched`. -/
private lemma visited_from_sched :
    ∀ steps : List (ℝ × R14Event),
      validUntilThread .sched (steps.map Prod.snd) →
      ∀ x ∈ visitedStatesAux .sched steps, x.1 = .sched
  | [], h => by simp [validUntilThread] at h
  | [(dt, e)], h => by
    simp only [List.map_cons, List.map_nil, validUntilThread] at h
    rcases h with ⟨_, hδ⟩
    intro x hx
    simp [visitedStatesAux, hδ] at hx
    rcases hx with rfl
    rfl
  | (dt, e) :: (dt', e') :: rest, h => by
    simp only [List.map_cons, validUntilThread] at h
    rcases h with ⟨_, hrest⟩
    cases hδ : r14.δ e .sched with
    | none => simp [hδ] at hrest
    | some s' =>
      simp only [hδ] at hrest
      rcases hrest with ⟨hs'ne, hv⟩
      have hs' : s' = .sched := by
        cases e <;> simp [r14] at hδ <;> cases hδ <;> first | rfl | contradiction
      subst hs'
      intro x hx
      rw [visitedStatesAux, hδ] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rfl
      · exact visited_from_sched ((dt', e') :: rest) hv x hx'

/-- Decomposition of `visitedStatesAux` starting from `.peIe`: splits into a `.peIe` block
followed by a `.sched` block. -/
private lemma visited_from_peIe :
    ∀ steps : List (ℝ × R14Event),
      validUntilThread .peIe (steps.map Prod.snd) →
      ∃ pe sc, visitedStatesAux .peIe steps = pe ++ sc ∧
        (∀ x ∈ pe, x.1 = .peIe) ∧ (∀ x ∈ sc, x.1 = .sched)
  | [], h => by simp [validUntilThread] at h
  | [(dt, e)], h => by
    simp only [List.map_cons, List.map_nil, validUntilThread] at h
    rcases h with ⟨_, hδ⟩
    cases e <;> simp [r14] at hδ
  | (dt, e) :: (dt', e') :: rest, h => by
    simp only [List.map_cons, validUntilThread] at h
    rcases h with ⟨_, hrest⟩
    cases hδ : r14.δ e .peIe with
    | none => simp [hδ] at hrest
    | some s' =>
      simp only [hδ] at hrest
      rcases hrest with ⟨_, hv⟩
      have hcases : s' = .peIe ∨ s' = .sched := by
        cases e <;> simp [r14] at hδ <;> cases hδ <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases hcases with rfl | rfl
      · obtain ⟨pe, sc, heq, hpe, hsc⟩ := visited_from_peIe ((dt', e') :: rest) hv
        refine ⟨(.peIe, dt) :: pe, sc, ?_, ?_, hsc⟩
        · rw [visitedStatesAux, hδ]; dsimp; rw [heq]
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · rfl
          · exact hpe x hx'
      · refine ⟨[(.peIe, dt)], visitedStatesAux .sched ((dt', e') :: rest), ?_, ?_, ?_⟩
        · rw [visitedStatesAux, hδ]; rfl
        · intro x hx; simp at hx; rcases hx with rfl; rfl
        · exact visited_from_sched ((dt', e') :: rest) hv

/-- Decomposition of `visitedStatesAux` starting from `.ieResched`: splits into an
`.ieResched` block, a `.peIe` block, and a `.sched` block. -/
private lemma visited_from_ieResched :
    ∀ steps : List (ℝ × R14Event),
      validUntilThread .ieResched (steps.map Prod.snd) →
      ∃ pre pe sc, visitedStatesAux .ieResched steps = pre ++ pe ++ sc ∧
        (∀ x ∈ pre, x.1.isPrePeIe = true) ∧
        (∀ x ∈ pe, x.1 = .peIe) ∧
        (∀ x ∈ sc, x.1 = .sched)
  | [], h => by simp [validUntilThread] at h
  | [(dt, e)], h => by
    simp only [List.map_cons, List.map_nil, validUntilThread] at h
    rcases h with ⟨_, hδ⟩
    cases e <;> simp [r14] at hδ
  | (dt, e) :: (dt', e') :: rest, h => by
    simp only [List.map_cons, validUntilThread] at h
    rcases h with ⟨_, hrest⟩
    cases hδ : r14.δ e .ieResched with
    | none => simp [hδ] at hrest
    | some s' =>
      simp only [hδ] at hrest
      rcases hrest with ⟨_, hv⟩
      have hcases : s' = .ieResched ∨ s' = .peIe ∨ s' = .sched := by
        cases e <;> simp [r14] at hδ <;> cases hδ <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
      rcases hcases with rfl | rfl | rfl
      · obtain ⟨pre, pe, sc, heq, hpre, hpe, hsc⟩ := visited_from_ieResched ((dt', e') :: rest) hv
        refine ⟨(.ieResched, dt) :: pre, pe, sc, ?_, ?_, hpe, hsc⟩
        · rw [visitedStatesAux, hδ]; dsimp; rw [heq]
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · rfl
          · exact hpre x hx'
      · obtain ⟨pe, sc, heq, hpe, hsc⟩ := visited_from_peIe ((dt', e') :: rest) hv
        refine ⟨[(.ieResched, dt)], pe, sc, ?_, ?_, hpe, hsc⟩
        · rw [visitedStatesAux, hδ]; dsimp; rw [heq]
        · intro x hx; simp at hx; rcases hx with rfl; rfl
      · refine ⟨[(.ieResched, dt)], [], visitedStatesAux .sched ((dt', e') :: rest), ?_, ?_, ?_, ?_⟩
        · rw [visitedStatesAux, hδ]; rfl
        · intro x hx; simp at hx; rcases hx with rfl; rfl
        · intro x hx; simp at hx
        · exact visited_from_sched ((dt', e') :: rest) hv

/-! ### 3. Exhaustive classification and decomposition from the disabled cluster -/

/-- Structural classification and block decomposition of any valid `R14` cycle starting from a
state in the disabled cluster `{pd_id, pd_ie, pe_id}`. -/
private lemma visited_from_disabled :
    ∀ (steps : List (ℝ × R14Event)) (s : R14State),
      s.isDisabled = true →
      validUntilThread s (steps.map Prod.snd) →
      (classifyPath s (steps.map Prod.snd) = some .ia ∧
        ∀ x ∈ visitedStatesAux s steps, x.1.isNoPeIe = true) ∨
      (classifyPath s (steps.map Prod.snd) = some .ib ∧
        ∀ x ∈ visitedStatesAux s steps, x.1.isNoPeIe = true) ∨
      (classifyPath s (steps.map Prod.snd) = some .ic ∧
        ∃ pre pe sc, visitedStatesAux s steps = pre ++ pe ++ sc ∧
          (∀ x ∈ pre, x.1.isPrePeIe = true) ∧
          (∀ x ∈ pe, x.1 = .peIe) ∧
          (∀ x ∈ sc, x.1 = .sched)) ∨
      (classifyPath s (steps.map Prod.snd) = some .iia ∧
        ∃ dis sc, visitedStatesAux s steps = dis ++ sc ∧
          (∀ x ∈ dis, x.1.isDisabled = true) ∧
          (∀ x ∈ sc, x.1 = .sched)) ∨
      (classifyPath s (steps.map Prod.snd) = some .iib ∧
        ∃ dis pe sc, visitedStatesAux s steps = dis ++ pe ++ sc ∧
          (∀ x ∈ dis, x.1.isDisabled = true) ∧
          (∀ x ∈ pe, x.1 = .peIe) ∧
          (∀ x ∈ sc, x.1 = .sched))
  | [], s, _, h => by simp [validUntilThread] at h
  | [(dt, e)], s, hs, h => by
    simp only [List.map_cons, List.map_nil, validUntilThread] at h
    rcases h with ⟨_, hδ⟩
    cases s <;> simp [R14State.isDisabled] at hs
    · -- pdId
      cases e <;> simp [r14] at hδ
      · right; left
        refine ⟨by simp [classifyPath, classifyPortal], ?_⟩
        intro x hx; simp [visitedStatesAux, r14] at hx; rcases hx with rfl; rfl
      · right; left
        refine ⟨by simp [classifyPath, classifyPortal], ?_⟩
        intro x hx; simp [visitedStatesAux, r14] at hx; rcases hx with rfl; rfl
    · -- pdIe
      cases e <;> simp [r14] at hδ
    · -- peId
      cases e <;> simp [r14] at hδ
  | (dt, e) :: (dt', e') :: rest, s, hs, h => by
    simp only [List.map_cons, validUntilThread] at h
    rcases h with ⟨_, hrest⟩
    cases hδ : r14.δ e s with
    | none => simp [hδ] at hrest
    | some s' =>
      simp only [hδ] at hrest
      rcases hrest with ⟨hs'ne, hv⟩
      have liftDisabled : ∀ (s₀ : R14State), s₀.isDisabled = true →
          s'.isDisabled = true → classifyPortal s₀ e = none → r14.δ e s₀ = some s' →
          (classifyPath s₀ (e :: e' :: rest.map Prod.snd) = some .ia ∧
            ∀ x ∈ visitedStatesAux s₀ ((dt, e) :: (dt', e') :: rest), x.1.isNoPeIe = true) ∨
          (classifyPath s₀ (e :: e' :: rest.map Prod.snd) = some .ib ∧
            ∀ x ∈ visitedStatesAux s₀ ((dt, e) :: (dt', e') :: rest), x.1.isNoPeIe = true) ∨
          (classifyPath s₀ (e :: e' :: rest.map Prod.snd) = some .ic ∧
            ∃ pre pe sc, visitedStatesAux s₀ ((dt, e) :: (dt', e') :: rest) = pre ++ pe ++ sc ∧
              (∀ x ∈ pre, x.1.isPrePeIe = true) ∧
              (∀ x ∈ pe, x.1 = .peIe) ∧
              (∀ x ∈ sc, x.1 = .sched)) ∨
          (classifyPath s₀ (e :: e' :: rest.map Prod.snd) = some .iia ∧
            ∃ dis sc, visitedStatesAux s₀ ((dt, e) :: (dt', e') :: rest) = dis ++ sc ∧
              (∀ x ∈ dis, x.1.isDisabled = true) ∧
              (∀ x ∈ sc, x.1 = .sched)) ∨
          (classifyPath s₀ (e :: e' :: rest.map Prod.snd) = some .iib ∧
            ∃ dis pe sc, visitedStatesAux s₀ ((dt, e) :: (dt', e') :: rest) = dis ++ pe ++ sc ∧
              (∀ x ∈ dis, x.1.isDisabled = true) ∧
              (∀ x ∈ pe, x.1 = .peIe) ∧
              (∀ x ∈ sc, x.1 = .sched)) := by
        intro s₀ hs₀ hs'dis hportal hδ₀
        have hs₀_nope : s₀.isNoPeIe = true := by cases s₀ <;> simp [R14State.isDisabled] at hs₀ ⊢ <;> rfl
        have hs₀_pre : s₀.isPrePeIe = true := by cases s₀ <;> simp [R14State.isDisabled] at hs₀ ⊢ <;> rfl
        have hsub := visited_from_disabled ((dt', e') :: rest) s' hs'dis hv
        have hcls : classifyPath s₀ (e :: e' :: rest.map Prod.snd) =
            classifyPath s' (e' :: rest.map Prod.snd) := by
          rw [classifyPath, hportal, hδ₀]
        have hvis : visitedStatesAux s₀ ((dt, e) :: (dt', e') :: rest) =
            (s₀, dt) :: visitedStatesAux s' ((dt', e') :: rest) := by
          rw [visitedStatesAux, hδ₀]
        rcases hsub with ⟨hc, hall⟩ | ⟨hc, hall⟩ | ⟨hc, pre, pe, sc, heq, hpre, hpe, hsc⟩ |
          ⟨hc, dis, sc, heq, hdis, hsc⟩ | ⟨hc, dis, pe, sc, heq, hdis, hpe, hsc⟩
        · left; refine ⟨by rw [hcls]; exact hc, ?_⟩
          intro x hx; rw [hvis] at hx; simp at hx; rcases hx with rfl | hx' <;> [exact hs₀_nope; exact hall x hx']
        · right; left; refine ⟨by rw [hcls]; exact hc, ?_⟩
          intro x hx; rw [hvis] at hx; simp at hx; rcases hx with rfl | hx' <;> [exact hs₀_nope; exact hall x hx']
        · right; right; left; refine ⟨by rw [hcls]; exact hc, (s₀, dt) :: pre, pe, sc, ?_, ?_, hpe, hsc⟩
          · rw [hvis, heq]; rfl
          · intro x hx; simp at hx; rcases hx with rfl | hx' <;> [exact hs₀_pre; exact hpre x hx']
        · right; right; right; left; refine ⟨by rw [hcls]; exact hc, (s₀, dt) :: dis, sc, ?_, ?_, hsc⟩
          · rw [hvis, heq]; rfl
          · intro x hx; simp at hx; rcases hx with rfl | hx' <;> [exact hs₀; exact hdis x hx']
        · right; right; right; right; refine ⟨by rw [hcls]; exact hc, (s₀, dt) :: dis, pe, sc, ?_, ?_, hpe, hsc⟩
          · rw [hvis, heq]; rfl
          · intro x hx; simp at hx; rcases hx with rfl | hx' <;> [exact hs₀; exact hdis x hx']
      cases s <;> simp [R14State.isDisabled] at hs
      · -- s = pdId
        cases e <;> simp [r14] at hδ <;> cases hδ
        · exact liftDisabled .pdId rfl rfl rfl rfl
        · exact liftDisabled .pdId rfl rfl rfl rfl
        · exact liftDisabled .pdId rfl rfl rfl rfl
        · exact absurd rfl hs'ne
        · exact absurd rfl hs'ne
      · -- s = pdIe
        cases e <;> simp [r14] at hδ <;> cases hδ
        · -- preemptEnable -> peIe (portal iib)
          obtain ⟨pe, sc, heq, hpe, hsc⟩ := visited_from_peIe ((dt', e') :: rest) hv
          right; right; right; right
          refine ⟨by simp [classifyPath, classifyPortal], [(.pdIe, dt)], pe, sc, ?_, ?_, hpe, hsc⟩
          · rw [visitedStatesAux]; simp [r14, heq]
          · intro x hx; simp at hx; rcases hx with rfl; rfl
        · -- preemptEnableSched -> peIe (portal ic)
          obtain ⟨pe, sc, heq, hpe, hsc⟩ := visited_from_peIe ((dt', e') :: rest) hv
          right; right; left
          refine ⟨by simp [classifyPath, classifyPortal], [(.pdIe, dt)], pe, sc, ?_, ?_, hpe, hsc⟩
          · rw [visitedStatesAux]; simp [r14, heq]
          · intro x hx; simp at hx; rcases hx with rfl; rfl
        · exact liftDisabled .pdIe rfl rfl rfl rfl
        · exact liftDisabled .pdIe rfl rfl rfl rfl
        · -- scheduleEntry -> sched (portal ia)
          have hsc := visited_from_sched ((dt', e') :: rest) hv
          left
          refine ⟨by simp [classifyPath, classifyPortal], ?_⟩
          intro x hx
          rw [visitedStatesAux] at hx
          simp only [r14, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · rfl
          · rw [hsc x hx']; rfl
        · -- scheduleExit -> ieResched (portal ic)
          obtain ⟨pre, pe, sc, heq, hpre, hpe, hsc⟩ := visited_from_ieResched ((dt', e') :: rest) hv
          right; right; left
          refine ⟨by simp [classifyPath, classifyPortal], (.pdIe, dt) :: pre, pe, sc, ?_, ?_, hpe, hsc⟩
          · rw [visitedStatesAux]; simp [r14, heq]
          · intro x hx; simp at hx; rcases hx with rfl | hx' <;> [rfl; exact hpre x hx']
      · -- s = peId
        cases e <;> simp [r14] at hδ <;> cases hδ
        · exact liftDisabled .peId rfl rfl rfl rfl
        · -- preemptDisableSched -> sched (portal iia)
          have hsc := visited_from_sched ((dt', e') :: rest) hv
          right; right; right; left
          refine ⟨by simp [classifyPath, classifyPortal], [(.peId, dt)],
            visitedStatesAux .sched ((dt', e') :: rest), ?_, ?_, hsc⟩
          · rw [visitedStatesAux]; rfl
          · intro x hx; simp at hx; rcases hx with rfl; rfl
        · -- localIrqEnable -> peIe (portal iib)
          obtain ⟨pe, sc, heq, hpe, hsc⟩ := visited_from_peIe ((dt', e') :: rest) hv
          right; right; right; right
          refine ⟨by simp [classifyPath, classifyPortal], [(.peId, dt)], pe, sc, ?_, ?_, hpe, hsc⟩
          · rw [visitedStatesAux]; simp [r14, heq]
          · intro x hx; simp at hx; rcases hx with rfl; rfl
        · -- hwIrqEnable -> peIe (portal iib)
          obtain ⟨pe, sc, heq, hpe, hsc⟩ := visited_from_peIe ((dt', e') :: rest) hv
          right; right; right; right
          refine ⟨by simp [classifyPath, classifyPortal], [(.peId, dt)], pe, sc, ?_, ?_, hpe, hsc⟩
          · rw [visitedStatesAux]; simp [r14, heq]
          · intro x hx; simp at hx; rcases hx with rfl; rfl

/-- Every `TimedLatencyRun` is classified into one of the five Figure 21 cases. -/
theorem latencyCase_isSome (r : TimedLatencyRun) : ∃ c : LatencyCase, r.latencyCase = some c := by
  rcases visited_from_disabled r.steps .pdId rfl r.valid_cycle with
    ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  · exact ⟨.ia, hc⟩
  · exact ⟨.ib, hc⟩
  · exact ⟨.ic, hc⟩
  · exact ⟨.iia, hc⟩
  · exact ⟨.iib, hc⟩

/-! ### 4. Per-case bounds (ECRTS Lemmas 2–6 / Thesis Lemmas 1–5) and Lemma 7 / Lemma 6 -/

/-- **ECRTS 2020 Lemmas 2 & 3 / Thesis Lemmas 1 & 2 (Cases `i-a` and `i-b`):**
When `RHP_i` occurs between EV1 and EV3, `r.totalIF ≤ p.D_PSD`. -/
theorem latency_case_ia_ib (p : LatencyParams) (r : TimedLatencyRun)
    (hresp : RespectsParams p r) (hcase : r.latencyCase = some .ia ∨ r.latencyCase = some .ib) :
    r.totalIF ≤ p.D_PSD := by
  have hsum := visitedStatesAux_sum_eq .pdId r.steps r.valid_cycle
  rcases visited_from_disabled r.steps .pdId rfl r.valid_cycle with
    ⟨hc, hall⟩ | ⟨hc, hall⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  · have hbound : ContiguousDwellBound R14State.isNoPeIe r.visited r.preDelay r.postSwitch p.D_PSD := by
      have := hresp.2.2; rw [TimedLatencyRun.latencyCase, hc] at this; exact this
    have h := hbound [] r.visited [] (by simp) hall
    simp only [↓reduceIte, TimedLatencyRun.totalIF, TimedLatencyRun.visited] at h ⊢
    linarith
  · have hbound : ContiguousDwellBound R14State.isNoPeIe r.visited r.preDelay r.postSwitch p.D_PSD := by
      have := hresp.2.2; rw [TimedLatencyRun.latencyCase, hc] at this; exact this
    have h := hbound [] r.visited [] (by simp) hall
    simp only [↓reduceIte, TimedLatencyRun.totalIF, TimedLatencyRun.visited] at h ⊢
    linarith
  · rcases hcase with h | h <;> rw [TimedLatencyRun.latencyCase, hc] at h <;> cases h
  · rcases hcase with h | h <;> rw [TimedLatencyRun.latencyCase, hc] at h <;> cases h
  · rcases hcase with h | h <;> rw [TimedLatencyRun.latencyCase, hc] at h <;> cases h

/-- **ECRTS 2020 Lemma 4 / Thesis Lemma 3 (Case `i-c`):**
When `RHP_i` occurs between EV3 and EV7, `r.totalIF ≤ p.D_ST + p.D_PAIE + p.D_PSD`. -/
theorem latency_case_ic (p : LatencyParams) (r : TimedLatencyRun)
    (hresp : RespectsParams p r) (hcase : r.latencyCase = some .ic) :
    r.totalIF ≤ p.D_ST + p.D_PAIE + p.D_PSD := by
  have hsum := visitedStatesAux_sum_eq .pdId r.steps r.valid_cycle
  rcases visited_from_disabled r.steps .pdId rfl r.valid_cycle with
    ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, pre, pe, sc, heq, hpre, hpe, hsc⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase
  · have hbound_st : ContiguousDwellBound R14State.isPrePeIe r.visited r.preDelay 0 p.D_ST := by
      have := hresp.2.2; rw [TimedLatencyRun.latencyCase, hc] at this; exact this
    have h1 := hbound_st [] pre (pe ++ sc) (by simpa [TimedLatencyRun.visited, List.append_assoc] using heq) hpre
    have h2 := hresp.1 pre pe sc (by simpa [TimedLatencyRun.visited] using heq) (fun x hx => by simp [hpe x hx])
    have h3 := hresp.2.1 (pre ++ pe) sc [] (by simpa [TimedLatencyRun.visited] using heq) (fun x hx => by simp [hsc x hx])
    have hsplit : (r.visited.map Prod.snd).sum =
        (pre.map Prod.snd).sum + (pe.map Prod.snd).sum + (sc.map Prod.snd).sum := by
      simp [TimedLatencyRun.visited, heq, List.map_append, List.sum_append]
      rw [add_assoc]
    simp only [↓reduceIte, ite_self, add_zero, zero_add] at h1 h2 h3
    simp only [TimedLatencyRun.totalIF, TimedLatencyRun.visited] at hsplit ⊢
    linarith
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase

/-- **ECRTS 2020 Lemma 5 / Thesis Lemma 4 (Case `ii-a`):**
When `RHP_i` occurs outside the scheduler and wakes via an IRQ directly into `sched`,
`r.totalIF ≤ p.D_POID + p.D_PSD`. -/
theorem latency_case_iia (p : LatencyParams) (r : TimedLatencyRun)
    (hresp : RespectsParams p r) (hcase : r.latencyCase = some .iia) :
    r.totalIF ≤ p.D_POID + p.D_PSD := by
  have hsum := visitedStatesAux_sum_eq .pdId r.steps r.valid_cycle
  rcases visited_from_disabled r.steps .pdId rfl r.valid_cycle with
    ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, dis, sc, heq, hdis, hsc⟩ | ⟨hc, _⟩
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase
  · have hbound_poid : ContiguousDwellBound R14State.isDisabled r.visited r.preDelay 0 p.D_POID := by
      have := hresp.2.2; rw [TimedLatencyRun.latencyCase, hc] at this; exact this
    have h1 := hbound_poid [] dis sc (by simpa [TimedLatencyRun.visited] using heq) hdis
    have h2 := hresp.2.1 dis sc [] (by simpa [TimedLatencyRun.visited] using heq) (fun x hx => by simp [hsc x hx])
    have hsplit : (r.visited.map Prod.snd).sum = (dis.map Prod.snd).sum + (sc.map Prod.snd).sum := by
      simp [TimedLatencyRun.visited, heq, List.map_append, List.sum_append]
    simp only [↓reduceIte, ite_self, add_zero, zero_add] at h1 h2
    simp only [TimedLatencyRun.totalIF, TimedLatencyRun.visited] at hsplit ⊢
    linarith
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase

/-- **ECRTS 2020 Lemma 6 / Thesis Lemma 5 (Case `ii-b`):**
When `RHP_i` occurs outside the scheduler and is postponed until `pe_ie`,
`r.totalIF ≤ p.D_POID + p.D_PAIE + p.D_PSD`. -/
theorem latency_case_iib (p : LatencyParams) (r : TimedLatencyRun)
    (hresp : RespectsParams p r) (hcase : r.latencyCase = some .iib) :
    r.totalIF ≤ p.D_POID + p.D_PAIE + p.D_PSD := by
  have hsum := visitedStatesAux_sum_eq .pdId r.steps r.valid_cycle
  rcases visited_from_disabled r.steps .pdId rfl r.valid_cycle with
    ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, dis, pe, sc, heq, hdis, hpe, hsc⟩
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase
  · rw [TimedLatencyRun.latencyCase, hc] at hcase; cases hcase
  · have hbound_poid : ContiguousDwellBound R14State.isDisabled r.visited r.preDelay 0 p.D_POID := by
      have := hresp.2.2; rw [TimedLatencyRun.latencyCase, hc] at this; exact this
    have h1 := hbound_poid [] dis (pe ++ sc) (by simpa [TimedLatencyRun.visited, List.append_assoc] using heq) hdis
    have h2 := hresp.1 dis pe sc (by simpa [TimedLatencyRun.visited] using heq) (fun x hx => by simp [hpe x hx])
    have h3 := hresp.2.1 (dis ++ pe) sc [] (by simpa [TimedLatencyRun.visited] using heq) (fun x hx => by simp [hsc x hx])
    have hsplit : (r.visited.map Prod.snd).sum =
        (dis.map Prod.snd).sum + (pe.map Prod.snd).sum + (sc.map Prod.snd).sum := by
      simp [TimedLatencyRun.visited, heq, List.map_append, List.sum_append]
      rw [add_assoc]
    simp only [↓reduceIte, ite_self, add_zero, zero_add] at h1 h2 h3
    simp only [TimedLatencyRun.totalIF, TimedLatencyRun.visited] at hsplit ⊢
    linarith

/-- **ECRTS 2020 Lemma 7 (Eq. 6) / Thesis Lemma 6 (Eq. 23):**
Every timed interference-free scheduling-latency run respecting the Table 1 / Table 9
parameters `p` satisfies `r.totalIF ≤ max p.D_ST p.D_POID + p.D_PAIE + p.D_PSD`. -/
theorem interferenceFree_latency_bound (p : LatencyParams) (r : TimedLatencyRun)
    (hresp : RespectsParams p r) :
    r.totalIF ≤ interferenceFreeBound p := by
  unfold interferenceFreeBound
  have hst : p.D_ST ≤ max p.D_ST p.D_POID := le_max_left _ _
  have hpoid : p.D_POID ≤ max p.D_ST p.D_POID := le_max_right _ _
  have hmax_nn : 0 ≤ max p.D_ST p.D_POID := le_trans p.D_ST_nonneg hst
  obtain ⟨c, hc⟩ := latencyCase_isSome r
  cases c with
  | ia =>
    have h := latency_case_ia_ib p r hresp (Or.inl hc)
    linarith [p.D_PAIE_nonneg]
  | ib =>
    have h := latency_case_ia_ib p r hresp (Or.inr hc)
    linarith [p.D_PAIE_nonneg]
  | ic =>
    have h := latency_case_ic p r hresp hc
    linarith
  | iia =>
    have h := latency_case_iia p r hresp hc
    linarith [p.D_PAIE_nonneg]
  | iib =>
    have h := latency_case_iib p r hresp hc
    linarith

end ECRTS2020
