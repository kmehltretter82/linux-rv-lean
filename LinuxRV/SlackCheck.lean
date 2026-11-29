import Definitions.Def_ECRTS2024_SlackCheck

/-! Formal verification of M. Castrovilli and E. Bini, *SlackCheck: A Linux Kernel Module to
Verify Temporal Properties of a Task Schedule*, ECRTS 2024 (LIPIcs Vol. 298, Art. 2, pp. 2:1–2:24),
§§2–3, Equations (1)–(15), Definition 1, Theorem 2, and Figures 1–2.

### Main results proved in this file

1. **Schedule structure and cumulative service (`§2`, Eqs. 1–2):**
   - Strict monotonicity of `outTime` and `inTime`, characterization of `slotOf`, and exact
     evaluation of `cumService` and `sched` at `out_k`, `in_k`, and arbitrary intervals.
   - Nonnegativity and 1-Lipschitz monotonicity of `cumService` / `sched`.
2. **Continuous-to-discrete reduction (`§3.1`, Eq. 6 ↔ Eq. 11):**
   - `compliesWithSLBF_iff_compliesOnOutIn`: for `0 < α ≤ 1`, continuous-time SLBF compliance
     `∀ 0 ≤ t₀ ≤ t₁, slbf α Δ (t₁ - t₀) ≤ sched(t₀, t₁)` holds iff the discrete condition
     `∀ k ≤ h, slbf α Δ (in_h - out_k) ≤ sched(out_k, in_h)` holds.
3. **Closed-form slack characterization and Theorem 2 (`§3.1`, Def. 1, Eqs. 7–15):**
   - `alpha_mul_slackOut_le` / `exists_alpha_mul_slackOut_eq` and
     `alpha_mul_slackIn_le` / `exists_alpha_mul_slackIn_eq`: exact minimum characterization of the
     `O(1)` recurrence `slackOut` / `slackIn` over all earlier `out_k` instants.
   - `slackIn_nonneg_iff`: at each `sched-in` instant `h`, `0 ≤ slackIn sch α Δ h` iff every
     interval `[out_k, in_h]` (`k ≤ h`) satisfies the SLBF bound.
   - `slackCheck_theorem2`: for `0 < α ≤ 1`, `CompliesWithSLBF sch α Δ ↔ AllSlackNonneg sch α Δ`.
   - `first_violation_iff`: exact correspondence between the earliest negative `slackIn` and the
     earliest violating `(out_k, in_h)` interval.
4. **Periodic-server linear lower bound (`§2`, Eqs. 4–5, Fig. 1):**
   - `slbf_le_periodicSbf`: for `0 < Q ≤ P`, `slbf (Q / P) (2 * (P - Q)) t ≤ periodicSbf Q P t`
     for all `t : ℝ`, and hence periodic-server compliance implies `AllSlackNonneg`.
5. **Figure 2 worked example (`p. 2:7`, `α = 2/3`, `Δ = 4`):**
   - Exact slack values at `out₀..out₃` and `in₀..in₃`, showing `slackIn 0 = 3`, `slackIn 1 = 1`,
     `slackIn 2 = 1/2`, and the first violation `slackIn 3 = -1 < 0` at `in₃ = 15` witnessed by
     `[out₁, in₃] = [7, 15]`, proving `¬ CompliesWithSLBF fig2Schedule (2 / 3) 4`. -/

namespace ECRTS2024.SlackCheck

/-! ### 1. Schedule monotonicity, `slotOf`, and cumulative service -/

lemma TaskSchedule.out_le_in (sch : TaskSchedule) : ∀ k : ℕ, sch.outTime k ≤ sch.inTime k
  | 0 => sch.in_zero_ge
  | k + 1 => le_of_lt (sch.alternating k).2

lemma TaskSchedule.in_lt_out_succ (sch : TaskSchedule) (k : ℕ) :
    sch.inTime k < sch.outTime (k + 1) :=
  (sch.alternating k).1

lemma TaskSchedule.out_lt_out_succ (sch : TaskSchedule) (k : ℕ) :
    sch.outTime k < sch.outTime (k + 1) :=
  lt_of_le_of_lt (sch.out_le_in k) (sch.in_lt_out_succ k)

lemma TaskSchedule.in_lt_in_succ (sch : TaskSchedule) (k : ℕ) :
    sch.inTime k < sch.inTime (k + 1) :=
  lt_trans (sch.alternating k).1 (sch.alternating k).2

lemma TaskSchedule.out_strictMono (sch : TaskSchedule) : StrictMono sch.outTime :=
  strictMono_nat_of_lt_succ sch.out_lt_out_succ

lemma TaskSchedule.in_strictMono (sch : TaskSchedule) : StrictMono sch.inTime :=
  strictMono_nat_of_lt_succ sch.in_lt_in_succ

lemma TaskSchedule.out_nonneg (sch : TaskSchedule) (k : ℕ) : 0 ≤ sch.outTime k := by
  rw [← sch.out_zero]
  exact sch.out_strictMono.monotone (Nat.zero_le k)

lemma TaskSchedule.in_nonneg (sch : TaskSchedule) (k : ℕ) : 0 ≤ sch.inTime k :=
  le_trans (sch.out_nonneg k) (sch.out_le_in k)

lemma TaskSchedule.lt_out_succ_slotOf (sch : TaskSchedule) (t : ℝ) :
    t < sch.outTime (sch.slotOf t + 1) := by
  classical
  exact Nat.find_spec (sch.exists_lt_out_succ t)

lemma TaskSchedule.out_slotOf_le (sch : TaskSchedule) {t : ℝ} (ht : 0 ≤ t) :
    sch.outTime (sch.slotOf t) ≤ t := by
  classical
  cases h : sch.slotOf t with
  | zero =>
    rw [sch.out_zero]
    exact ht
  | succ m =>
    have hmin : ¬ (t < sch.outTime (m + 1)) := by
      have hlt : m < sch.slotOf t := by omega
      exact Nat.find_min (sch.exists_lt_out_succ t) hlt
    exact le_of_not_gt hmin

lemma TaskSchedule.slotOf_eq_of_mem (sch : TaskSchedule) {t : ℝ} {k : ℕ}
    (hlo : sch.outTime k ≤ t) (hhi : t < sch.outTime (k + 1)) :
    sch.slotOf t = k := by
  have h1 := sch.out_slotOf_le (le_trans (sch.out_nonneg k) hlo)
  have h2 := sch.lt_out_succ_slotOf t
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : sch.slotOf t + 1 ≤ k := hlt
    have : sch.outTime (sch.slotOf t + 1) ≤ sch.outTime k := sch.out_strictMono.monotone hle
    linarith
  · have hle : k + 1 ≤ sch.slotOf t := hgt
    have : sch.outTime (k + 1) ≤ sch.outTime (sch.slotOf t) := sch.out_strictMono.monotone hle
    linarith

lemma TaskSchedule.slotOf_mono (sch : TaskSchedule) {t₀ t₁ : ℝ} (h₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) :
    sch.slotOf t₀ ≤ sch.slotOf t₁ := by
  by_contra hgt
  push Not at hgt
  have hsucc : sch.slotOf t₁ + 1 ≤ sch.slotOf t₀ := hgt
  have h1 : sch.outTime (sch.slotOf t₁ + 1) ≤ sch.outTime (sch.slotOf t₀) :=
    sch.out_strictMono.monotone hsucc
  have h2 : sch.outTime (sch.slotOf t₀) ≤ t₀ := sch.out_slotOf_le h₀
  have h3 : t₁ < sch.outTime (sch.slotOf t₁ + 1) := sch.lt_out_succ_slotOf t₁
  linarith

lemma TaskSchedule.slotOf_out (sch : TaskSchedule) (k : ℕ) :
    sch.slotOf (sch.outTime k) = k :=
  sch.slotOf_eq_of_mem le_rfl (sch.out_lt_out_succ k)

lemma TaskSchedule.slotOf_in (sch : TaskSchedule) (k : ℕ) :
    sch.slotOf (sch.inTime k) = k :=
  sch.slotOf_eq_of_mem (sch.out_le_in k) (sch.in_lt_out_succ k)

lemma activeSum_zero (sch : TaskSchedule) : activeSum sch 0 = 0 := by
  simp [activeSum]

lemma activeSum_succ (sch : TaskSchedule) (k : ℕ) :
    activeSum sch (k + 1) = activeSum sch k + (sch.outTime (k + 1) - sch.inTime k) := by
  unfold activeSum
  rw [Finset.sum_range_succ]

lemma activeSum_mono (sch : TaskSchedule) : Monotone (activeSum sch) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [activeSum_succ]
  linarith [sch.in_lt_out_succ k]

lemma cumService_out (sch : TaskSchedule) (k : ℕ) :
    cumService sch (sch.outTime k) = activeSum sch k := by
  simp only [cumService, sch.out_nonneg k, ↓reduceIte, sch.slotOf_out]
  have hle : sch.outTime k - sch.inTime k ≤ 0 := by linarith [sch.out_le_in k]
  rw [max_eq_left hle, add_zero]

lemma cumService_in (sch : TaskSchedule) (k : ℕ) :
    cumService sch (sch.inTime k) = activeSum sch k := by
  simp only [cumService, sch.in_nonneg k, ↓reduceIte, sch.slotOf_in, sub_self, max_self, add_zero]

lemma cumService_eq_of_out_le_le_in (sch : TaskSchedule) {t : ℝ} {k : ℕ}
    (hlo : sch.outTime k ≤ t) (hhi : t ≤ sch.inTime k) :
    cumService sch t = activeSum sch k := by
  have hlt : t < sch.outTime (k + 1) := lt_of_le_of_lt hhi (sch.in_lt_out_succ k)
  have h0 : 0 ≤ t := le_trans (sch.out_nonneg k) hlo
  simp only [cumService, h0, ↓reduceIte, sch.slotOf_eq_of_mem hlo hlt]
  have hsub : t - sch.inTime k ≤ 0 := by linarith
  rw [max_eq_left hsub, add_zero]

lemma cumService_eq_of_in_le_lt_out (sch : TaskSchedule) {t : ℝ} {k : ℕ}
    (hlo : sch.inTime k ≤ t) (hhi : t < sch.outTime (k + 1)) :
    cumService sch t = activeSum sch k + (t - sch.inTime k) := by
  have h0 : 0 ≤ t := le_trans (sch.in_nonneg k) hlo
  have hout : sch.outTime k ≤ t := le_trans (sch.out_le_in k) hlo
  simp only [cumService, h0, ↓reduceIte, sch.slotOf_eq_of_mem hout hhi]
  have hsub : 0 ≤ t - sch.inTime k := by linarith
  rw [max_eq_right hsub]

lemma cumService_mono_nonneg (sch : TaskSchedule) {t₀ t₁ : ℝ} (h₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) :
    cumService sch t₀ ≤ cumService sch t₁ := by
  have h₁ : 0 ≤ t₁ := le_trans h₀ hle
  set k₀ := sch.slotOf t₀
  set k₁ := sch.slotOf t₁
  have hk : k₀ ≤ k₁ := sch.slotOf_mono h₀ hle
  simp only [cumService, h₀, h₁, ↓reduceIte]
  rcases eq_or_lt_of_le hk with heq | hlt
  · change activeSum sch k₀ + max 0 (t₀ - sch.inTime k₀) ≤
      activeSum sch k₁ + max 0 (t₁ - sch.inTime k₁)
    rw [heq]
    gcongr
  · have hsucc : k₀ + 1 ≤ k₁ := hlt
    have hact : activeSum sch (k₀ + 1) ≤ activeSum sch k₁ := activeSum_mono sch hsucc
    have h0lt : t₀ < sch.outTime (k₀ + 1) := sch.lt_out_succ_slotOf t₀
    have hstep : activeSum sch k₀ + max 0 (t₀ - sch.inTime k₀) ≤ activeSum sch (k₀ + 1) := by
      rw [activeSum_succ]
      rcases le_total 0 (t₀ - sch.inTime k₀) with hpos | hneg
      · rw [max_eq_right hpos]; linarith
      · rw [max_eq_left hneg]; linarith [sch.in_lt_out_succ k₀]
    have hmax1 : 0 ≤ max 0 (t₁ - sch.inTime k₁) := le_max_left _ _
    linarith

lemma sched_nonneg (sch : TaskSchedule) {t₀ t₁ : ℝ} (h₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) :
    0 ≤ sched sch t₀ t₁ := by
  unfold sched
  linarith [cumService_mono_nonneg sch h₀ hle]

lemma sched_out_in (sch : TaskSchedule) (k h : ℕ) :
    sched sch (sch.outTime k) (sch.inTime h) = activeSum sch h - activeSum sch k := by
  simp [sched, cumService_out, cumService_in]

lemma sched_out_in_self (sch : TaskSchedule) (k : ℕ) :
    sched sch (sch.outTime k) (sch.inTime k) = 0 := by
  simp [sched_out_in]

lemma scheduleFn_eq_one_of_in_le_lt_out (sch : TaskSchedule) {t : ℝ} {k : ℕ}
    (hlo : sch.inTime k ≤ t) (hhi : t < sch.outTime (k + 1)) :
    scheduleFn sch t = 1 := by
  classical
  simp only [scheduleFn]
  exact if_pos ⟨k, hlo, hhi⟩

lemma scheduleFn_eq_zero_of_out_le_lt_in (sch : TaskSchedule) {t : ℝ} {k : ℕ}
    (hlo : sch.outTime k ≤ t) (hhi : t < sch.inTime k) :
    scheduleFn sch t = 0 := by
  classical
  simp only [scheduleFn]
  refine if_neg ?_
  rintro ⟨j, hjlo, hjhi⟩
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hle : j + 1 ≤ k := hlt
    have : sch.outTime (j + 1) ≤ sch.outTime k := sch.out_strictMono.monotone hle
    linarith
  · linarith
  · have : sch.inTime k < sch.inTime j := sch.in_strictMono hgt
    linarith

lemma scheduleFn_eq_zero_of_lt_zero (sch : TaskSchedule) {t : ℝ} (ht : t < 0) :
    scheduleFn sch t = 0 := by
  classical
  simp only [scheduleFn]
  refine if_neg ?_
  rintro ⟨j, hjlo, _⟩
  linarith [sch.in_nonneg j]

/-! ### 2. Potential function `g(t) = cumService sch t - α * t` and continuous-to-discrete reduction -/

/-- Excess cumulative service relative to a linear rate `α`:
`excess sch α t = cumService sch t - α * t`. -/
private noncomputable def excess (sch : TaskSchedule) (α t : ℝ) : ℝ :=
  cumService sch t - α * t

private lemma slbf_le_sched_iff (sch : TaskSchedule) (α Δ : ℝ) {t₀ t₁ : ℝ}
    (h₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) :
    slbf α Δ (t₁ - t₀) ≤ sched sch t₀ t₁ ↔
      excess sch α t₀ - excess sch α t₁ ≤ α * Δ := by
  have hnn : 0 ≤ sched sch t₀ t₁ := sched_nonneg sch h₀ hle
  rw [slbf, max_le_iff, and_iff_right hnn]
  simp only [sched, excess]
  constructor <;> intro h <;> linarith

private lemma excess_ge_in (sch : TaskSchedule) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    excess sch α (sch.inTime (sch.slotOf t)) ≤ excess sch α t := by
  set k := sch.slotOf t
  have hlo : sch.outTime k ≤ t := sch.out_slotOf_le ht
  have hhi : t < sch.outTime (k + 1) := sch.lt_out_succ_slotOf t
  rcases le_total t (sch.inTime k) with hle | hge
  · rw [excess, excess, cumService_in sch, cumService_eq_of_out_le_le_in sch hlo hle]
    nlinarith
  · rw [excess, excess, cumService_in sch, cumService_eq_of_in_le_lt_out sch hge hhi]
    nlinarith

private lemma excess_le_out_of_le_in (sch : TaskSchedule) {α : ℝ} (hα0 : 0 ≤ α)
    {t : ℝ} {k : ℕ} (hlo : sch.outTime k ≤ t) (hhi : t ≤ sch.inTime k) :
    excess sch α t ≤ excess sch α (sch.outTime k) := by
  rw [excess, excess, cumService_out sch, cumService_eq_of_out_le_le_in sch hlo hhi]
  nlinarith

private lemma excess_le_out_succ_of_in_le (sch : TaskSchedule) {α : ℝ} (hα1 : α ≤ 1)
    {t : ℝ} {k : ℕ} (hlo : sch.inTime k ≤ t) (hhi : t < sch.outTime (k + 1)) :
    excess sch α t ≤ excess sch α (sch.outTime (k + 1)) := by
  rw [excess, excess, cumService_out sch, activeSum_succ,
      cumService_eq_of_in_le_lt_out sch hlo hhi]
  nlinarith

private lemma excess_mono_on_active (sch : TaskSchedule) {α : ℝ} (hα1 : α ≤ 1)
    {t₀ t₁ : ℝ} {k : ℕ} (hlo : sch.inTime k ≤ t₀) (hle : t₀ ≤ t₁)
    (hhi : t₁ < sch.outTime (k + 1)) :
    excess sch α t₀ ≤ excess sch α t₁ := by
  have hhi0 : t₀ < sch.outTime (k + 1) := lt_of_le_of_lt hle hhi
  have hlo1 : sch.inTime k ≤ t₁ := le_trans hlo hle
  rw [excess, excess, cumService_eq_of_in_le_lt_out sch hlo hhi0,
      cumService_eq_of_in_le_lt_out sch hlo1 hhi]
  nlinarith

/-- **Continuous-to-discrete reduction (ECRTS 2024, Eq. 6 ↔ Eq. 11):**
For any bandwidth `0 < α ≤ 1` and delay `Δ`, checking the continuous-time SLBF bound on all
intervals `[t₀, t₁]` (`0 ≤ t₀ ≤ t₁`) is equivalent to checking it only on `[out_k, in_h]`
intervals (`k ≤ h`). -/
theorem compliesWithSLBF_iff_compliesOnOutIn (sch : TaskSchedule) {α Δ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    CompliesWithSLBF sch α Δ ↔ CompliesOnOutIn sch α Δ := by
  constructor
  · intro hC k h hkh
    have h0 : 0 ≤ sch.outTime k := sch.out_nonneg k
    have hle : sch.outTime k ≤ sch.inTime h :=
      le_trans (sch.out_strictMono.monotone hkh) (sch.out_le_in h)
    exact hC (sch.outTime k) (sch.inTime h) h0 hle
  · intro hD t₀ t₁ h₀ hle
    have h₁ : 0 ≤ t₁ := le_trans h₀ hle
    rw [slbf_le_sched_iff sch α Δ h₀ hle]
    set k₀ := sch.slotOf t₀
    set k₁ := sch.slotOf t₁
    have hk : k₀ ≤ k₁ := sch.slotOf_mono h₀ hle
    have hlo0 : sch.outTime k₀ ≤ t₀ := sch.out_slotOf_le h₀
    have hhi0 : t₀ < sch.outTime (k₀ + 1) := sch.lt_out_succ_slotOf t₀
    have hhi1 : t₁ < sch.outTime (k₁ + 1) := sch.lt_out_succ_slotOf t₁
    have hD_ex : ∀ k h : ℕ, k ≤ h →
        excess sch α (sch.outTime k) - excess sch α (sch.inTime h) ≤ α * Δ := by
      intro k h hkh
      have h0k : 0 ≤ sch.outTime k := sch.out_nonneg k
      have hlek : sch.outTime k ≤ sch.inTime h :=
        le_trans (sch.out_strictMono.monotone hkh) (sch.out_le_in h)
      exact (slbf_le_sched_iff sch α Δ h0k hlek).1 (hD k h hkh)
    rcases le_total t₀ (sch.inTime k₀) with h_idle | h_active
    · have h_top : excess sch α t₀ ≤ excess sch α (sch.outTime k₀) :=
        excess_le_out_of_le_in sch (le_of_lt hα0) hlo0 h_idle
      have h_bot : excess sch α (sch.inTime k₁) ≤ excess sch α t₁ :=
        excess_ge_in sch (le_of_lt hα0) hα1 h₁
      have h_pair := hD_ex k₀ k₁ hk
      linarith
    · rcases eq_or_lt_of_le hk with heq | hlt
      · have hhi1' : t₁ < sch.outTime (k₀ + 1) := by rwa [heq]
        have h_mono : excess sch α t₀ ≤ excess sch α t₁ :=
          excess_mono_on_active sch hα1 h_active hle hhi1'
        -- From `k = h = 0` in `CompliesOnOutIn`, `α * (in_0 - out_0 - Δ) ≤ 0`, hence `0 ≤ α * Δ`.
        have h00 := hD_ex 0 0 le_rfl
        have h_alpha_delta : 0 ≤ α * Δ := by
          have : excess sch α (sch.outTime 0) - excess sch α (sch.inTime 0) =
              α * (sch.inTime 0 - sch.outTime 0) := by
            simp [excess, cumService_out, cumService_in]; ring
          have hin0 : 0 ≤ sch.inTime 0 - sch.outTime 0 := by linarith [sch.out_le_in 0]
          nlinarith
        linarith
      · have hsucc : k₀ + 1 ≤ k₁ := hlt
        have h_top : excess sch α t₀ ≤ excess sch α (sch.outTime (k₀ + 1)) :=
          excess_le_out_succ_of_in_le sch hα1 h_active hhi0
        have h_bot : excess sch α (sch.inTime k₁) ≤ excess sch α t₁ :=
          excess_ge_in sch (le_of_lt hα0) hα1 h₁
        have h_pair := hD_ex (k₀ + 1) k₁ hsucc
        linarith

/-! ### 3. Closed-form characterization of `slackOut` / `slackIn` and Theorem 2 -/

private lemma alpha_mul_slackIn_eq (sch : TaskSchedule) (α Δ : ℝ) (h : ℕ) :
    α * slackIn sch α Δ h =
      α * slackOut sch α Δ h + (excess sch α (sch.inTime h) - excess sch α (sch.outTime h)) := by
  simp only [slackIn, excess, cumService_in, cumService_out]
  ring

private lemma alpha_mul_slackOut_succ (sch : TaskSchedule) {α Δ : ℝ} (hα0 : 0 < α) (h : ℕ) :
    α * slackOut sch α Δ (h + 1) =
      min (α * Δ)
        (α * slackIn sch α Δ h +
          (excess sch α (sch.outTime (h + 1)) - excess sch α (sch.inTime h))) := by
  have hαne : α ≠ 0 := ne_of_gt hα0
  have hmul : α * min Δ (slackIn sch α Δ h + ((1 - α) / α) * (sch.outTime (h + 1) - sch.inTime h)) =
      min (α * Δ) (α * (slackIn sch α Δ h + ((1 - α) / α) * (sch.outTime (h + 1) - sch.inTime h))) :=
    mul_min_of_nonneg _ _ (le_of_lt hα0)
  calc
    α * slackOut sch α Δ (h + 1)
        = α * min Δ (slackIn sch α Δ h + ((1 - α) / α) * (sch.outTime (h + 1) - sch.inTime h)) := by
          simp [slackOut, slackIn]
    _ = min (α * Δ) (α * (slackIn sch α Δ h + ((1 - α) / α) * (sch.outTime (h + 1) - sch.inTime h))) := hmul
    _ = min (α * Δ)
          (α * slackIn sch α Δ h +
            (excess sch α (sch.outTime (h + 1)) - excess sch α (sch.inTime h))) := by
          congr 1
          simp only [excess, cumService_out, cumService_in, activeSum_succ]
          field_simp [hαne]
          ring

private lemma alpha_mul_slackOut_bounds (sch : TaskSchedule) {α Δ : ℝ} (hα0 : 0 < α) :
    ∀ h : ℕ,
      (∀ k : ℕ, k ≤ h →
        α * slackOut sch α Δ h ≤ α * Δ + excess sch α (sch.outTime h) - excess sch α (sch.outTime k)) ∧
      (∃ k : ℕ, k ≤ h ∧
        α * slackOut sch α Δ h = α * Δ + excess sch α (sch.outTime h) - excess sch α (sch.outTime k)) := by
  intro h
  induction h with
  | zero =>
    refine ⟨?_, ⟨0, le_rfl, by simp [slackOut]⟩⟩
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp [slackOut]
  | succ h ih =>
    rcases ih with ⟨ih_le, k₀, hk₀_le, hk₀_eq⟩
    rw [alpha_mul_slackOut_succ sch hα0 h, alpha_mul_slackIn_eq]
    have hshift : ∀ k : ℕ,
        α * Δ + excess sch α (sch.outTime h) - excess sch α (sch.outTime k) +
            (excess sch α (sch.inTime h) - excess sch α (sch.outTime h)) +
          (excess sch α (sch.outTime (h + 1)) - excess sch α (sch.inTime h)) =
        α * Δ + excess sch α (sch.outTime (h + 1)) - excess sch α (sch.outTime k) := by
      intro k; ring
    constructor
    · intro k hkh
      rcases Nat.eq_or_lt_of_le hkh with rfl | hlt
      · exact le_trans (min_le_left _ _) (by ring_nf; exact le_rfl)
      · have hle : k ≤ h := Nat.lt_succ_iff.mp hlt
        calc
          min (α * Δ)
              (α * slackOut sch α Δ h + (excess sch α (sch.inTime h) - excess sch α (sch.outTime h)) +
                (excess sch α (sch.outTime (h + 1)) - excess sch α (sch.inTime h)))
              ≤ α * slackOut sch α Δ h + (excess sch α (sch.inTime h) - excess sch α (sch.outTime h)) +
                  (excess sch α (sch.outTime (h + 1)) - excess sch α (sch.inTime h)) :=
            min_le_right _ _
          _ ≤ α * Δ + excess sch α (sch.outTime h) - excess sch α (sch.outTime k) +
                (excess sch α (sch.inTime h) - excess sch α (sch.outTime h)) +
                (excess sch α (sch.outTime (h + 1)) - excess sch α (sch.inTime h)) := by
            linarith [ih_le k hle]
          _ = α * Δ + excess sch α (sch.outTime (h + 1)) - excess sch α (sch.outTime k) := hshift k
    · rcases le_total (α * Δ)
          (α * slackOut sch α Δ h + (excess sch α (sch.inTime h) - excess sch α (sch.outTime h)) +
            (excess sch α (sch.outTime (h + 1)) - excess sch α (sch.inTime h))) with hmin | hmin
      · refine ⟨h + 1, le_rfl, ?_⟩
        rw [min_eq_left hmin]
        ring
      · refine ⟨k₀, Nat.le_succ_of_le hk₀_le, ?_⟩
        rw [min_eq_right hmin, hk₀_eq, hshift k₀]

/-- Upper bound for `α * slackIn h` against every earlier `out_k` (`k ≤ h`):
`α * slackIn sch α Δ h ≤ sched(out_k, in_h) - α * (in_h - out_k - Δ)`. -/
theorem alpha_mul_slackIn_le (sch : TaskSchedule) {α Δ : ℝ} (hα0 : 0 < α)
    {k h : ℕ} (hkh : k ≤ h) :
    α * slackIn sch α Δ h ≤
      sched sch (sch.outTime k) (sch.inTime h) - α * (sch.inTime h - sch.outTime k - Δ) := by
  have h1 := (alpha_mul_slackOut_bounds sch (Δ := Δ) hα0 h).1 k hkh
  rw [alpha_mul_slackIn_eq]
  have hrew :
      α * Δ + excess sch α (sch.outTime h) - excess sch α (sch.outTime k) +
          (excess sch α (sch.inTime h) - excess sch α (sch.outTime h)) =
      sched sch (sch.outTime k) (sch.inTime h) - α * (sch.inTime h - sch.outTime k - Δ) := by
    simp only [excess, sched]
    ring
  linarith

/-- Attainment of the minimum in `slackIn h`: there exists `k ≤ h` achieving
`α * slackIn sch α Δ h = sched(out_k, in_h) - α * (in_h - out_k - Δ)`. -/
theorem exists_alpha_mul_slackIn_eq (sch : TaskSchedule) {α Δ : ℝ} (hα0 : 0 < α) (h : ℕ) :
    ∃ k : ℕ, k ≤ h ∧
      α * slackIn sch α Δ h =
        sched sch (sch.outTime k) (sch.inTime h) - α * (sch.inTime h - sch.outTime k - Δ) := by
  obtain ⟨k, hkh, hk_eq⟩ := (alpha_mul_slackOut_bounds sch (Δ := Δ) hα0 h).2
  refine ⟨k, hkh, ?_⟩
  rw [alpha_mul_slackIn_eq, hk_eq]
  simp only [excess, sched]
  ring

/-- Pointwise equivalence at each `sched-in` instant `h`:
`slack(in_h) ≥ 0` iff every `[out_k, in_h]` (`k ≤ h`) satisfies the SLBF bound. -/
theorem slackIn_nonneg_iff (sch : TaskSchedule) {α Δ : ℝ} (hα0 : 0 < α) (h : ℕ) :
    0 ≤ slackIn sch α Δ h ↔
      ∀ k : ℕ, k ≤ h →
        slbf α Δ (sch.inTime h - sch.outTime k) ≤ sched sch (sch.outTime k) (sch.inTime h) := by
  constructor
  · intro hnn k hkh
    have h0 : 0 ≤ sch.outTime k := sch.out_nonneg k
    have hle : sch.outTime k ≤ sch.inTime h :=
      le_trans (sch.out_strictMono.monotone hkh) (sch.out_le_in h)
    have hmul : 0 ≤ α * slackIn sch α Δ h := mul_nonneg (le_of_lt hα0) hnn
    have hbound := alpha_mul_slackIn_le sch (Δ := Δ) hα0 hkh
    rw [slbf_le_sched_iff sch α Δ h0 hle]
    simp only [excess, sched] at *
    linarith
  · intro hall
    obtain ⟨k, hkh, hk_eq⟩ := exists_alpha_mul_slackIn_eq sch (Δ := Δ) hα0 h
    have h0 : 0 ≤ sch.outTime k := sch.out_nonneg k
    have hle : sch.outTime k ≤ sch.inTime h :=
      le_trans (sch.out_strictMono.monotone hkh) (sch.out_le_in h)
    have hcomp := (slbf_le_sched_iff sch α Δ h0 hle).1 (hall k hkh)
    have hmul : 0 ≤ α * slackIn sch α Δ h := by
      rw [hk_eq]
      simp only [excess, sched] at *
      linarith
    exact nonneg_of_mul_nonneg_right hmul hα0

/-- Discrete-time equivalence (ECRTS 2024, Eqs. 10–11):
for `0 < α`, `CompliesOnOutIn sch α Δ ↔ AllSlackNonneg sch α Δ`. -/
theorem compliesOnOutIn_iff_allSlackNonneg (sch : TaskSchedule) {α Δ : ℝ} (hα0 : 0 < α) :
    CompliesOnOutIn sch α Δ ↔ AllSlackNonneg sch α Δ := by
  constructor
  · intro hD h
    exact (slackIn_nonneg_iff sch (Δ := Δ) hα0 h).2 fun k hkh => hD k h hkh
  · intro hS k h hkh
    exact (slackIn_nonneg_iff sch (Δ := Δ) hα0 h).1 (hS h) k hkh

/-- **Theorem 2 of Castrovilli & Bini (ECRTS 2024, p. 2:6):**
For every non-Zeno alternating schedule `sch`, bandwidth `0 < α ≤ 1`, and delay `Δ`,
continuous-time compliance with `slbf(α, Δ)` holds if and only if the `O(1)` online slack
recurrence satisfies `slack(in_h) ≥ 0` at every `sched-in` instant `h`. -/
theorem slackCheck_theorem2 (sch : TaskSchedule) {α Δ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    CompliesWithSLBF sch α Δ ↔ AllSlackNonneg sch α Δ :=
  (compliesWithSLBF_iff_compliesOnOutIn sch hα0 hα1).trans
    (compliesOnOutIn_iff_allSlackNonneg sch hα0)

/-- **Exact violation detection at `in_h`:**
`slack(in_h) < 0` iff there exists an earlier `out_k` (`k ≤ h`) whose interval `[out_k, in_h]`
violates `slbf(α, Δ)`. -/
theorem slackIn_neg_iff (sch : TaskSchedule) {α Δ : ℝ} (hα0 : 0 < α) (h : ℕ) :
    slackIn sch α Δ h < 0 ↔
      ∃ k : ℕ, k ≤ h ∧
        sched sch (sch.outTime k) (sch.inTime h) < slbf α Δ (sch.inTime h - sch.outTime k) := by
  have hiff := slackIn_nonneg_iff sch (Δ := Δ) hα0 h
  constructor
  · intro hneg
    by_contra hall
    push Not at hall
    have := hiff.2 hall
    linarith
  · rintro ⟨k, hkh, hlt⟩
    by_contra hnn
    push Not at hnn
    have := hiff.1 hnn k hkh
    linarith

/-- **Exact first-violation detection:** `h` is the earliest `sched-in` instant with negative
slack iff every earlier `(out_k, in_j)` pair (`k ≤ j < h`) complies with `slbf(α, Δ)` and some
`[out_k, in_h]` (`k ≤ h`) violates it. -/
theorem first_violation_iff (sch : TaskSchedule) {α Δ : ℝ} (hα0 : 0 < α) (h : ℕ) :
    ((∀ j < h, 0 ≤ slackIn sch α Δ j) ∧ slackIn sch α Δ h < 0) ↔
      ((∀ k j : ℕ, k ≤ j → j < h →
          slbf α Δ (sch.inTime j - sch.outTime k) ≤ sched sch (sch.outTime k) (sch.inTime j)) ∧
       (∃ k : ℕ, k ≤ h ∧
          sched sch (sch.outTime k) (sch.inTime h) < slbf α Δ (sch.inTime h - sch.outTime k))) := by
  rw [slackIn_neg_iff sch (Δ := Δ) hα0 h]
  refine and_congr_left' ?_
  constructor
  · intro hall k j hkj hjh
    exact (slackIn_nonneg_iff sch (Δ := Δ) hα0 j).1 (hall j hjh) k hkj
  · intro hall j hjh
    exact (slackIn_nonneg_iff sch (Δ := Δ) hα0 j).2 fun k hkj => hall k j hkj hjh

/-! ### 4. Periodic-server supply bound linear lower bound (§2, Eqs. 4–5, Fig. 1) -/

/-- The supply linear bound function with bandwidth `α = Q / P` and delay `Δ = 2 (P - Q)` is a
global lower bound on the periodic-server supply bound function `periodicSbf Q P` (Eqs. 4–5, Fig. 1). -/
theorem slbf_le_periodicSbf {Q P : ℝ} (hQ : 0 < Q) (hQP : Q ≤ P) (t : ℝ) :
    slbf (Q / P) (2 * (P - Q)) t ≤ periodicSbf Q P t := by
  have hP : 0 < P := lt_of_lt_of_le hQ hQP
  have hPne : P ≠ 0 := ne_of_gt hP
  have hQP_le1 : Q / P ≤ 1 := (div_le_one hP).2 hQP
  unfold slbf periodicSbf
  set k : ℤ := Int.floor ((t - P + Q) / P)
  refine max_le (le_max_left _ _) ?_
  have hk_le : (k : ℝ) ≤ (t - P + Q) / P := Int.floor_le _
  have hkP : (k : ℝ) * P ≤ t - P + Q := (le_div_iff₀ hP).1 hk_le
  rcases le_total (t - P + Q) ((k : ℝ) * P + (P - Q)) with hflat | hramp
  · -- Flat plateau: `periodicSbf ≥ k * Q`
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    have ht_le : t - 2 * (P - Q) ≤ (k : ℝ) * P := by linarith
    have hmul : (Q / P) * (t - 2 * (P - Q)) ≤ (Q / P) * ((k : ℝ) * P) :=
      mul_le_mul_of_nonneg_left ht_le (div_nonneg (le_of_lt hQ) (le_of_lt hP))
    have hsimp : (Q / P) * ((k : ℝ) * P) = (k : ℝ) * Q := by field_simp [hPne]
    linarith
  · -- Slope-1 ramp: `periodicSbf ≥ t - P + Q - (k + 1) * (P - Q)`
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    set u : ℝ := t - P + Q - (k : ℝ) * P - (P - Q)
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hu_mul : (Q / P) * u ≤ u := by nlinarith
    have hlhs : (Q / P) * (t - 2 * (P - Q)) = (k : ℝ) * Q + (Q / P) * u := by
      dsimp [u]
      field_simp [hPne]
      ring
    have hrhs : t - P + Q - ((k : ℝ) + 1) * (P - Q) = (k : ℝ) * Q + u := by
      dsimp [u]
      ring
    linarith

/-- Any schedule whose cumulative service is lower-bounded by `periodicSbf Q P` passes
SlackCheck with `α = Q / P` and `Δ = 2 (P - Q)`. -/
theorem allSlackNonneg_of_periodicSbf (sch : TaskSchedule) {Q P : ℝ}
    (hQ : 0 < Q) (hQP : Q ≤ P)
    (hper : ∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t₁ → periodicSbf Q P (t₁ - t₀) ≤ sched sch t₀ t₁) :
    AllSlackNonneg sch (Q / P) (2 * (P - Q)) := by
  have hP : 0 < P := lt_of_lt_of_le hQ hQP
  have hα0 : 0 < Q / P := div_pos hQ hP
  have hα1 : Q / P ≤ 1 := (div_le_one hP).2 hQP
  rw [← slackCheck_theorem2 sch hα0 hα1]
  intro t₀ t₁ h₀ hle
  exact le_trans (slbf_le_periodicSbf hQ hQP (t₁ - t₀)) (hper t₀ t₁ h₀ hle)

/-! ### 5. Worked example of Figure 2 (p. 2:7, `α = 2/3`, `Δ = 4`) -/

theorem fig2_slackOut_0 : slackOut fig2Schedule (2 / 3) 4 0 = 4 := rfl

theorem fig2_slackIn_0 : slackIn fig2Schedule (2 / 3) 4 0 = 3 := by
  norm_num [slackIn, slackOut, fig2Schedule, fig2In, fig2Out]

theorem fig2_slackOut_1 : slackOut fig2Schedule (2 / 3) 4 1 = 4 := by
  norm_num [slackOut, fig2Schedule, fig2In, fig2Out]

theorem fig2_slackIn_1 : slackIn fig2Schedule (2 / 3) 4 1 = 1 := by
  norm_num [slackIn, slackOut, fig2Schedule, fig2In, fig2Out]

theorem fig2_slackOut_2 : slackOut fig2Schedule (2 / 3) 4 2 = 3 / 2 := by
  norm_num [slackOut, fig2Schedule, fig2In, fig2Out]

theorem fig2_slackIn_2 : slackIn fig2Schedule (2 / 3) 4 2 = 1 / 2 := by
  norm_num [slackIn, slackOut, fig2Schedule, fig2In, fig2Out]

theorem fig2_slackOut_3 : slackOut fig2Schedule (2 / 3) 4 3 = 1 := by
  norm_num [slackOut, fig2Schedule, fig2In, fig2Out]

theorem fig2_slackIn_3 : slackIn fig2Schedule (2 / 3) 4 3 = -1 := by
  norm_num [slackIn, slackOut, fig2Schedule, fig2In, fig2Out]

/-- In Figure 2, the first three `sched-in` instants (`in₀ = 1`, `in₁ = 10`, `in₂ = 12`) have
strictly positive slack, and the first violation occurs at `in₃ = 15` with `slack(in₃) = -1`. -/
theorem fig2_first_violation :
    (∀ h < 3, 0 ≤ slackIn fig2Schedule (2 / 3) 4 h) ∧
    slackIn fig2Schedule (2 / 3) 4 3 = -1 ∧
    sched fig2Schedule (fig2Schedule.outTime 1) (fig2Schedule.inTime 3) = 2 ∧
    slbf (2 / 3) 4 (fig2Schedule.inTime 3 - fig2Schedule.outTime 1) = 8 / 3 := by
  refine ⟨?_, fig2_slackIn_3, ?_, ?_⟩
  · intro h hh
    match h with
    | 0 => rw [fig2_slackIn_0]; norm_num
    | 1 => rw [fig2_slackIn_1]; norm_num
    | 2 => rw [fig2_slackIn_2]; norm_num
  · rw [sched_out_in]
    simp [activeSum, Finset.sum_range_succ, fig2Schedule, fig2Out, fig2In]
    norm_num
  · simp [slbf, fig2Schedule, fig2Out, fig2In]
    norm_num

/-- Figure 2 does not comply with `slbf(2/3, 4)` (by Theorem 2 and `slack(in₃) = -1 < 0`). -/
theorem fig2_not_complies : ¬ CompliesWithSLBF fig2Schedule (2 / 3) 4 := by
  rw [slackCheck_theorem2 fig2Schedule (by norm_num) (by norm_num)]
  intro hall
  have h3 := hall 3
  rw [fig2_slackIn_3] at h3
  linarith

end ECRTS2024.SlackCheck
