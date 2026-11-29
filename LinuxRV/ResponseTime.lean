import Definitions.Def_ECRTS2020_ResponseTime
import LinuxRV.LatencyAutomaton
import Mathlib.Tactic.Linarith

/-! Formal verification of the response-time fixed-point analysis, execution-window soundness
theorem, sporadic interrupt convergence/divergence criteria, and Figure 24 workload from:
- D. B. de Oliveira, D. Casini, R. S. de Oliveira, and T. Cucinotta,
  *Demystifying the Real-Time Linux Scheduling Latency*, ECRTS 2020
  (LIPIcs Vol. 165, Art. 9, pp. 9:1–9:23), §§4–5, Equations (1) and (7), Theorem 8, Figure 24.
- D. B. de Oliveira, *Automata-based Formal Analysis and Verification of the
  Real-Time Linux Kernel* (PhD thesis, 2020), Chapter 6 (§§6.2–6.3, Equations (18) and (24),
  Theorem 1).

### Main results proved in this file

1. **Kleene fixed-point iteration (`§4.3`, Eqs. 1 & 7):**
   - `rtaIter_mono`, `rtaIter_ge_base`, `rtaIter_le_postFixed`: monotonicity and post-fixed-point
     upper bounds for `rtaIter B I_NMI I_IRQ`.
   - `rtaIter_converges_to_leastPosFixedPoint`: if `0 < B`, `I_NMI` and `I_IRQ` satisfy
     `ValidInterferenceBound`, and there exists a post-fixed point `M > 0` (`rtaStep M ≤ M`),
     then `L = ⨆ n, rtaIter B I_NMI I_IRQ n` is the least positive fixed point of `rtaStep`.
2. **Execution-window soundness (ECRTS Theorem 8 / Thesis Theorem 1):**
   - `executionWindow_le_of_postFixed` and `ecrts2020_theorem8`: every `ExecutionWindow` with
     `w.L_IF ≤ B` has `w.L_actual ≤ L` for any positive (post-)fixed point `L` of `rtaStep`,
     and in particular for `B = interferenceFreeBound p` whenever `w.L_IF = r.totalIF` for a
     `TimedLatencyRun` respecting `p` (`ecrts2020_end_to_end_latency_bound`).
3. **Sporadic interrupt model (`§5` / Thesis `§6.3`):**
   - `validInterferenceBound_sporadicDemand` and `validInterferenceBound_totalSporadic`:
     sporadic ceiling demand functions are nonnegative, monotone, and left-continuous on `(0, ∞)`.
   - `sporadic_converges_of_utilization_lt_one`: if `totalUtilization nmiSrcs + totalUtilization irqSrcs < 1`
     and `0 < B`, the response-time recursion converges to its least positive fixed point `L`.
   - `sporadic_diverges_of_utilization_ge_one`: if `1 ≤ totalUtilization nmiSrcs + totalUtilization irqSrcs`
     and `0 < B`, no positive fixed point exists and `rtaIter` grows unboundedly (`(n + 1) * B ≤ rtaIter n`).
4. **Figure 24 worked example (`p. 9:18`):**
   - `fig24_interferenceFreeBound`: `interferenceFreeBound fig24Params = 42212`.
   - `fig24_utilization_gt_one` and `fig24_no_pos_fixed_point`: total utilization exceeds `1` and
     no positive fixed point exists, matching `"Did not converge."` in Figure 24. -/

namespace ECRTS2020

/-! ### 1. Kleene iteration and least positive fixed point -/

lemma rtaStep_mono {B : ℝ} {I_NMI I_IRQ : ℝ → ℝ}
    (hNMI : ValidInterferenceBound I_NMI) (hIRQ : ValidInterferenceBound I_IRQ)
    {t₁ t₂ : ℝ} (h₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    rtaStep B I_NMI I_IRQ t₁ ≤ rtaStep B I_NMI I_IRQ t₂ := by
  unfold rtaStep
  linarith [hNMI.mono t₁ t₂ h₁ hle, hIRQ.mono t₁ t₂ h₁ hle]

lemma rtaIter_ge_base {B : ℝ} {I_NMI I_IRQ : ℝ → ℝ} (hB : 0 ≤ B)
    (hNMI : ValidInterferenceBound I_NMI) (hIRQ : ValidInterferenceBound I_IRQ) :
    ∀ n : ℕ, B ≤ rtaIter B I_NMI I_IRQ n
  | 0 => le_rfl
  | n + 1 => by
    have ih := rtaIter_ge_base hB hNMI hIRQ n
    have hnn : 0 ≤ rtaIter B I_NMI I_IRQ n := le_trans hB ih
    simp only [rtaIter, rtaStep]
    linarith [hNMI.nonneg _ hnn, hIRQ.nonneg _ hnn]

lemma rtaIter_nonneg {B : ℝ} {I_NMI I_IRQ : ℝ → ℝ} (hB : 0 ≤ B)
    (hNMI : ValidInterferenceBound I_NMI) (hIRQ : ValidInterferenceBound I_IRQ) (n : ℕ) :
    0 ≤ rtaIter B I_NMI I_IRQ n :=
  le_trans hB (rtaIter_ge_base hB hNMI hIRQ n)

lemma rtaIter_mono {B : ℝ} {I_NMI I_IRQ : ℝ → ℝ} (hB : 0 ≤ B)
    (hNMI : ValidInterferenceBound I_NMI) (hIRQ : ValidInterferenceBound I_IRQ) :
    Monotone (rtaIter B I_NMI I_IRQ) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero =>
    simp only [rtaIter, rtaStep]
    linarith [hNMI.nonneg B hB, hIRQ.nonneg B hB]
  | succ k ih =>
    exact rtaStep_mono hNMI hIRQ (rtaIter_nonneg hB hNMI hIRQ k) ih

lemma rtaIter_le_postFixed {B M : ℝ} {I_NMI I_IRQ : ℝ → ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hNMI : ValidInterferenceBound I_NMI) (hIRQ : ValidInterferenceBound I_IRQ)
    (hpost : rtaStep B I_NMI I_IRQ M ≤ M) :
    ∀ n : ℕ, rtaIter B I_NMI I_IRQ n ≤ M
  | 0 => by
    simp only [rtaIter]
    have hstep : B ≤ rtaStep B I_NMI I_IRQ M := by
      simp only [rtaStep]
      linarith [hNMI.nonneg M hM, hIRQ.nonneg M hM]
    linarith
  | n + 1 => by
    have ih := rtaIter_le_postFixed hB hM hNMI hIRQ hpost n
    have hnn := rtaIter_nonneg hB hNMI hIRQ n
    exact le_trans (rtaStep_mono hNMI hIRQ hnn ih) hpost

/-- **Kleene convergence to the least positive fixed point:**
If `0 < B`, `I_NMI` and `I_IRQ` are valid (nonnegative, monotone, left-continuous on `(0, ∞)`),
and there exists a positive post-fixed point `M` (`rtaStep B I_NMI I_IRQ M ≤ M`), then
`L = ⨆ n, rtaIter B I_NMI I_IRQ n` is the least positive fixed point of `rtaStep B I_NMI I_IRQ`
and satisfies `L ≤ M`. -/
theorem rtaIter_converges_to_leastPosFixedPoint {B M : ℝ} {I_NMI I_IRQ : ℝ → ℝ}
    (hB : 0 < B) (hM : 0 ≤ M)
    (hNMI : ValidInterferenceBound I_NMI) (hIRQ : ValidInterferenceBound I_IRQ)
    (hpost : rtaStep B I_NMI I_IRQ M ≤ M) :
    IsLeastPosFixedPoint (rtaStep B I_NMI I_IRQ) (⨆ n, rtaIter B I_NMI I_IRQ n) ∧
      (⨆ n, rtaIter B I_NMI I_IRQ n) ≤ M := by
  set f := rtaStep B I_NMI I_IRQ
  set seq := rtaIter B I_NMI I_IRQ
  set L := ⨆ n, seq n
  have hB0 : 0 ≤ B := le_of_lt hB
  have hbdd : BddAbove (Set.range seq) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact rtaIter_le_postFixed hB0 hM hNMI hIRQ hpost n
  have hle_L : ∀ n, seq n ≤ L := fun n => le_ciSup hbdd n
  have hL_ge_B : B ≤ L := by simpa [seq, rtaIter] using hle_L 0
  have hL_pos : 0 < L := lt_of_lt_of_le hB hL_ge_B
  have hL_le_M : L ≤ M := ciSup_le fun n => rtaIter_le_postFixed hB0 hM hNMI hIRQ hpost n
  have hfL_ge : L ≤ f L := by
    refine ciSup_le fun n => ?_
    have h0 : seq n ≤ seq (n + 1) := rtaIter_mono hB0 hNMI hIRQ (Nat.le_succ n)
    have h1 : seq (n + 1) ≤ f L :=
      rtaStep_mono hNMI hIRQ (rtaIter_nonneg hB0 hNMI hIRQ n) (hle_L n)
    linarith
  have hfL_le : f L ≤ L := by
    by_contra hgt
    push Not at hgt
    set ε := f L - L
    have hε : 0 < ε := sub_pos.mpr hgt
    obtain ⟨δ₁, hδ₁, hcont₁⟩ := hNMI.leftCont L hL_pos (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, hcont₂⟩ := hIRQ.leftCont L hL_pos (ε / 2) (by linarith)
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hlt_sup : L - δ < L := by linarith
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hlt_sup
    have hn_le : seq n ≤ L := hle_L n
    have h1 := hcont₁ (seq n) (by linarith [min_le_left δ₁ δ₂]) hn_le
    have h2 := hcont₂ (seq n) (by linarith [min_le_right δ₁ δ₂]) hn_le
    have hstep_le : f (seq n) ≤ L := hle_L (n + 1)
    have hstep_gt : f L - ε < f (seq n) := by
      simp only [f, rtaStep] at *
      linarith
    have hL_eq : f L - ε = L := by dsimp [ε]; ring
    linarith
  have hfixed : f L = L := le_antisymm hfL_le hfL_ge
  refine ⟨⟨hL_pos, hfixed, ?_⟩, hL_le_M⟩
  intro x hx hfx
  exact ciSup_le fun n => rtaIter_le_postFixed hB0 (le_of_lt hx) hNMI hIRQ (le_of_eq hfx) n

/-! ### 2. Execution-window soundness (ECRTS Theorem 8 / Thesis Theorem 1) -/

/-- Any positive post-fixed point `L` of `rtaStep B I_NMI I_IRQ` upper-bounds `w.L_actual`
whenever `w.L_IF ≤ B`. -/
theorem executionWindow_le_of_postFixed {B L : ℝ} {I_NMI I_IRQ : ℝ → ℝ}
    (w : ExecutionWindow I_NMI I_IRQ) (hLIF : w.L_IF ≤ B)
    (hL_pos : 0 < L) (hpost : rtaStep B I_NMI I_IRQ L ≤ L) :
    w.L_actual ≤ L := by
  by_contra hgt
  push Not at hgt
  have hL0 : 0 ≤ L := le_of_lt hL_pos
  have hcov := w.cover L hL0 hgt
  have hstr := w.strict_before_finish L hL0 hgt
  have hnmi := w.nmi_bounded L hL0 hgt
  have hirq := w.irq_bounded L hL0 hgt
  simp only [rtaStep] at hpost
  linarith

/-- **ECRTS 2020 Theorem 8 / Thesis Theorem 1:**
If `L` is the least positive fixed point of `t ↦ B + I_NMI(t) + I_IRQ(t)` and `w.L_IF ≤ B`,
then the actual scheduling latency `w.L_actual` satisfies `w.L_actual ≤ L`. -/
theorem ecrts2020_theorem8 {B L : ℝ} {I_NMI I_IRQ : ℝ → ℝ}
    (w : ExecutionWindow I_NMI I_IRQ) (hLIF : w.L_IF ≤ B)
    (hL : IsLeastPosFixedPoint (rtaStep B I_NMI I_IRQ) L) :
    w.L_actual ≤ L :=
  executionWindow_le_of_postFixed w hLIF hL.1 (le_of_eq hL.2.1)

/-- **End-to-end scheduling-latency bound (ECRTS 2020 Lemma 7 + Theorem 8):**
Combining the Figure 21 interference-free bound (`interferenceFree_latency_bound`) with
Theorem 8 (`ecrts2020_theorem8`): for any `TimedLatencyRun` `r` respecting `p` and any
`ExecutionWindow` `w` with `w.L_IF = r.totalIF`, the least positive fixed point `L` of
`t ↦ interferenceFreeBound p + I_NMI(t) + I_IRQ(t)` satisfies `w.L_actual ≤ L`. -/
theorem ecrts2020_end_to_end_latency_bound {p : LatencyParams} {r : TimedLatencyRun}
    {I_NMI I_IRQ : ℝ → ℝ} {L : ℝ}
    (hresp : RespectsParams p r) (w : ExecutionWindow I_NMI I_IRQ) (hLIF : w.L_IF = r.totalIF)
    (hL : IsLeastPosFixedPoint (rtaStep (interferenceFreeBound p) I_NMI I_IRQ) L) :
    w.L_actual ≤ L :=
  ecrts2020_theorem8 w (hLIF ▸ interferenceFree_latency_bound p r hresp) hL

/-! ### 3. Sporadic interrupt model: regularity, convergence, and divergence -/

lemma sporadicDemand_nonneg (src : SporadicSource) (t : ℝ) :
    0 ≤ sporadicDemand src t :=
  mul_nonneg (Nat.cast_nonneg _) src.wcet_nonneg

lemma sporadicDemand_mono (src : SporadicSource) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    sporadicDemand src t₁ ≤ sporadicDemand src t₂ := by
  unfold sporadicDemand
  have hdiv : t₁ / src.miat ≤ t₂ / src.miat :=
    div_le_div_of_nonneg_right hle (le_of_lt src.miat_pos)
  have hceil : Nat.ceil (t₁ / src.miat) ≤ Nat.ceil (t₂ / src.miat) := Nat.ceil_mono hdiv
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hceil) src.wcet_nonneg

lemma sporadicDemand_leftCont (src : SporadicSource) :
    LeftContinuousOnPos (sporadicDemand src) := by
  intro t ht ε hε
  set x := t / src.miat
  have hx : 0 < x := div_pos ht src.miat_pos
  set m := Nat.ceil x
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hx
  have hm_sub_lt : ((m - 1 : ℕ) : ℝ) < x := by
    by_contra hge
    push Not at hge
    have hle : m ≤ m - 1 := Nat.ceil_le.mpr hge
    omega
  set δ := t - ((m - 1 : ℕ) : ℝ) * src.miat
  have hδ : 0 < δ := by
    dsimp [δ]
    have hmul : ((m - 1 : ℕ) : ℝ) * src.miat < t := by
      have := (lt_div_iff₀ src.miat_pos).1 hm_sub_lt
      linarith
    linarith
  refine ⟨δ, hδ, fun s hs_lo hs_hi => ?_⟩
  have hs_div_gt : ((m - 1 : ℕ) : ℝ) < s / src.miat := by
    rw [lt_div_iff₀ src.miat_pos]
    dsimp [δ] at hs_lo
    linarith
  have hs_div_le : s / src.miat ≤ (m : ℝ) :=
    le_trans (div_le_div_of_nonneg_right hs_hi (le_of_lt src.miat_pos)) (Nat.le_ceil x)
  have hceil_le : Nat.ceil (s / src.miat) ≤ m := Nat.ceil_le.mpr hs_div_le
  have hceil_ge : m ≤ Nat.ceil (s / src.miat) := by
    by_contra hlt
    push Not at hlt
    have hle_pred : Nat.ceil (s / src.miat) ≤ m - 1 := by omega
    have h1 : s / src.miat ≤ ((m - 1 : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hle_pred)
    linarith
  have hceil_eq : Nat.ceil (s / src.miat) = m := le_antisymm hceil_le hceil_ge
  have hval_eq : sporadicDemand src s = sporadicDemand src t := by
    simp only [sporadicDemand, hceil_eq, m, x]
  linarith

theorem validInterferenceBound_sporadicDemand (src : SporadicSource) :
    ValidInterferenceBound (sporadicDemand src) where
  nonneg t _ := sporadicDemand_nonneg src t
  mono _ _ _ hle := sporadicDemand_mono src hle
  leftCont := sporadicDemand_leftCont src

lemma validInterferenceBound_zero : ValidInterferenceBound (fun _ => (0 : ℝ)) where
  nonneg _ _ := le_rfl
  mono _ _ _ _ := le_rfl
  leftCont _ _ ε hε := ⟨1, zero_lt_one, fun _ _ _ => by linarith⟩

lemma validInterferenceBound_add {I₁ I₂ : ℝ → ℝ}
    (h₁ : ValidInterferenceBound I₁) (h₂ : ValidInterferenceBound I₂) :
    ValidInterferenceBound (fun t => I₁ t + I₂ t) where
  nonneg t ht := add_nonneg (h₁.nonneg t ht) (h₂.nonneg t ht)
  mono t₁ t₂ ht₁ hle := add_le_add (h₁.mono t₁ t₂ ht₁ hle) (h₂.mono t₁ t₂ ht₁ hle)
  leftCont t ht ε hε := by
    obtain ⟨δ₁, hδ₁, hc₁⟩ := h₁.leftCont t ht (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, hc₂⟩ := h₂.leftCont t ht (ε / 2) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs_lo hs_hi => ?_⟩
    have h1 := hc₁ s (by linarith [min_le_left δ₁ δ₂]) hs_hi
    have h2 := hc₂ s (by linarith [min_le_right δ₁ δ₂]) hs_hi
    linarith

theorem validInterferenceBound_totalSporadic :
    ∀ srcs : List SporadicSource, ValidInterferenceBound (totalSporadicInterference srcs)
  | [] => by
    have heq : totalSporadicInterference [] = fun _ => (0 : ℝ) := by
      funext t; simp [totalSporadicInterference]
    rw [heq]
    exact validInterferenceBound_zero
  | s :: rest => by
    have heq : totalSporadicInterference (s :: rest) =
        fun t => sporadicDemand s t + totalSporadicInterference rest t := by
      funext t; simp [totalSporadicInterference]
    rw [heq]
    exact validInterferenceBound_add
      (validInterferenceBound_sporadicDemand s)
      (validInterferenceBound_totalSporadic rest)

lemma sporadicDemand_le_linear (src : SporadicSource) {t : ℝ} (ht : 0 ≤ t) :
    sporadicDemand src t ≤ (src.wcet / src.miat) * t + src.wcet := by
  unfold sporadicDemand
  have hx : 0 ≤ t / src.miat := div_nonneg ht (le_of_lt src.miat_pos)
  have hceil : (Nat.ceil (t / src.miat) : ℝ) < t / src.miat + 1 := Nat.ceil_lt_add_one hx
  have hmul : (Nat.ceil (t / src.miat) : ℝ) * src.wcet ≤ (t / src.miat + 1) * src.wcet :=
    mul_le_mul_of_nonneg_right (le_of_lt hceil) src.wcet_nonneg
  have hrew : (t / src.miat + 1) * src.wcet = (src.wcet / src.miat) * t + src.wcet := by ring
  linarith

lemma sporadicDemand_ge_linear (src : SporadicSource) (t : ℝ) :
    (src.wcet / src.miat) * t ≤ sporadicDemand src t := by
  unfold sporadicDemand
  have hceil : t / src.miat ≤ (Nat.ceil (t / src.miat) : ℝ) := Nat.le_ceil _
  have hmul : (t / src.miat) * src.wcet ≤ (Nat.ceil (t / src.miat) : ℝ) * src.wcet :=
    mul_le_mul_of_nonneg_right hceil src.wcet_nonneg
  have hrew : (t / src.miat) * src.wcet = (src.wcet / src.miat) * t := by ring
  linarith

lemma totalSporadicInterference_le_linear (srcs : List SporadicSource) {t : ℝ} (ht : 0 ≤ t) :
    totalSporadicInterference srcs t ≤ totalUtilization srcs * t + totalWcet srcs := by
  induction srcs with
  | nil => simp [totalSporadicInterference, totalUtilization, totalWcet]
  | cons s rest ih =>
    simp only [totalSporadicInterference, totalUtilization, totalWcet, List.map_cons, List.sum_cons] at *
    have hs := sporadicDemand_le_linear s ht
    linarith

lemma totalSporadicInterference_ge_linear (srcs : List SporadicSource) (t : ℝ) :
    totalUtilization srcs * t ≤ totalSporadicInterference srcs t := by
  induction srcs with
  | nil => simp [totalSporadicInterference, totalUtilization]
  | cons s rest ih =>
    simp only [totalSporadicInterference, totalUtilization, List.map_cons, List.sum_cons] at *
    have hs := sporadicDemand_ge_linear s t
    linarith

lemma totalWcet_nonneg : ∀ srcs : List SporadicSource, 0 ≤ totalWcet srcs
  | [] => by simp [totalWcet]
  | s :: rest => by
    simp only [totalWcet, List.map_cons, List.sum_cons]
    exact add_nonneg s.wcet_nonneg (totalWcet_nonneg rest)

/-- **Sporadic convergence criterion (ECRTS 2020 §5):**
If `0 < B` and the combined NMI + IRQ utilization is strictly less than `1`, then the Kleene
iteration converges to the least positive fixed point `L`, bounded above by
`(B + totalWcet nmiSrcs + totalWcet irqSrcs) / (1 - (totalUtilization nmiSrcs + totalUtilization irqSrcs))`. -/
theorem sporadic_converges_of_utilization_lt_one {B : ℝ}
    (nmiSrcs irqSrcs : List SporadicSource) (hB : 0 < B)
    (hU : totalUtilization nmiSrcs + totalUtilization irqSrcs < 1) :
    let I_NMI := totalSporadicInterference nmiSrcs
    let I_IRQ := totalSporadicInterference irqSrcs
    let M := (B + totalWcet nmiSrcs + totalWcet irqSrcs) /
      (1 - (totalUtilization nmiSrcs + totalUtilization irqSrcs))
    IsLeastPosFixedPoint (rtaStep B I_NMI I_IRQ) (⨆ n, rtaIter B I_NMI I_IRQ n) ∧
      (⨆ n, rtaIter B I_NMI I_IRQ n) ≤ M := by
  intro I_NMI I_IRQ M
  have hden : 0 < 1 - (totalUtilization nmiSrcs + totalUtilization irqSrcs) := by linarith
  have hnum : 0 ≤ B + totalWcet nmiSrcs + totalWcet irqSrcs := by
    linarith [totalWcet_nonneg nmiSrcs, totalWcet_nonneg irqSrcs]
  have hM0 : 0 ≤ M := div_nonneg hnum (le_of_lt hden)
  have hpost : rtaStep B I_NMI I_IRQ M ≤ M := by
    have h1 := totalSporadicInterference_le_linear nmiSrcs hM0
    have h2 := totalSporadicInterference_le_linear irqSrcs hM0
    have hlin : B + (totalUtilization nmiSrcs * M + totalWcet nmiSrcs) +
        (totalUtilization irqSrcs * M + totalWcet irqSrcs) = M := by
      dsimp [M]
      have hne : 1 - (totalUtilization nmiSrcs + totalUtilization irqSrcs) ≠ 0 := ne_of_gt hden
      field_simp [hne]
      ring
    simp only [rtaStep, I_NMI, I_IRQ]
    linarith
  exact rtaIter_converges_to_leastPosFixedPoint hB hM0
    (validInterferenceBound_totalSporadic nmiSrcs)
    (validInterferenceBound_totalSporadic irqSrcs) hpost

/-- **Sporadic divergence criterion (ECRTS 2020 §5):**
If `0 < B` and `1 ≤ totalUtilization nmiSrcs + totalUtilization irqSrcs`, then:
1. No positive fixed point (or even post-fixed point) of `rtaStep` exists;
2. The Kleene iteration grows at least linearly: `(n + 1) * B ≤ rtaIter n` for all `n`. -/
theorem sporadic_diverges_of_utilization_ge_one {B : ℝ}
    (nmiSrcs irqSrcs : List SporadicSource) (hB : 0 < B)
    (hU : 1 ≤ totalUtilization nmiSrcs + totalUtilization irqSrcs) :
    let I_NMI := totalSporadicInterference nmiSrcs
    let I_IRQ := totalSporadicInterference irqSrcs
    (∀ L : ℝ, 0 < L → rtaStep B I_NMI I_IRQ L ≠ L) ∧
    (∀ n : ℕ, ((n : ℝ) + 1) * B ≤ rtaIter B I_NMI I_IRQ n) := by
  intro I_NMI I_IRQ
  constructor
  · intro L hL hfix
    have h1 := totalSporadicInterference_ge_linear nmiSrcs L
    have h2 := totalSporadicInterference_ge_linear irqSrcs L
    have hmul : L ≤ (totalUtilization nmiSrcs + totalUtilization irqSrcs) * L := by nlinarith
    simp only [rtaStep, I_NMI, I_IRQ] at hfix
    linarith
  · intro n
    induction n with
    | zero => simp [rtaIter]
    | succ k ih =>
      have hk0 : 0 ≤ rtaIter B I_NMI I_IRQ k := by
        have hpos : (0 : ℝ) ≤ ((k : ℝ) + 1) * B := by positivity
        linarith
      have h1 := totalSporadicInterference_ge_linear nmiSrcs (rtaIter B I_NMI I_IRQ k)
      have h2 := totalSporadicInterference_ge_linear irqSrcs (rtaIter B I_NMI I_IRQ k)
      have hmul : rtaIter B I_NMI I_IRQ k ≤
          (totalUtilization nmiSrcs + totalUtilization irqSrcs) * rtaIter B I_NMI I_IRQ k := by
        nlinarith
      simp only [rtaIter, rtaStep, I_NMI, I_IRQ] at *
      push_cast
      linarith

/-! ### 4. ECRTS 2020 Figure 24 (p. 9:18) numerical workload -/

theorem fig24_interferenceFreeBound :
    interferenceFreeBound fig24Params = 42212 := by
  norm_num [interferenceFreeBound, fig24Params]

theorem fig24_utilization_gt_one :
    1 < totalUtilization fig24IrqSources := by
  norm_num [totalUtilization, fig24IrqSources]

/-- In Figure 24, `totalUtilization fig24IrqSources > 1` (driven by IRQs 35 and 236 with
`oWCET > oMIAT`), so the sporadic response-time recursion has no positive fixed point and
diverges unboundedly (matching `"Did not converge."` in Figure 24). -/
theorem fig24_diverges :
    let B := interferenceFreeBound fig24Params
    let I_NMI := totalSporadicInterference []
    let I_IRQ := totalSporadicInterference fig24IrqSources
    (∀ L : ℝ, 0 < L → rtaStep B I_NMI I_IRQ L ≠ L) ∧
    (∀ n : ℕ, ((n : ℝ) + 1) * 42212 ≤ rtaIter B I_NMI I_IRQ n) := by
  have hB : 0 < interferenceFreeBound fig24Params := by
    rw [fig24_interferenceFreeBound]; norm_num
  have hU : 1 ≤ totalUtilization [] + totalUtilization fig24IrqSources := by
    simp only [totalUtilization, List.map_nil, List.sum_nil, zero_add]
    exact le_of_lt fig24_utilization_gt_one
  have h := sporadic_diverges_of_utilization_ge_one [] fig24IrqSources hB hU
  simpa [fig24_interferenceFreeBound] using h

end ECRTS2020
