module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawei Ge, Debarghya Mukherjee, Jianqing
   Fan, "Optimal Aggregation of Prediction Intervals under Unsupervised Domain Shift",
   arXiv:2405.10302 (v1), https://arxiv.org/abs/2405.10302. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10302.Defs
public import Papers.arxiv_2405_10302.RademacherAntitone

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Section 2 (Part I): Step 1 Remarks and Width Bound (`thm:width_known_mean`)

Formalization of the Step 1 optimization remarks and width theorem (`Density_ratio_3.tex:69,
100-118, 148-150`, `Appendix.tex:8-69`) from Ge, Mukherjee, and Fan (`arXiv:2405.10302v1`),
*Optimal Aggregation of Prediction Intervals under Unsupervised Domain Shift*:

## Main declarations

- **Shared covariate-shift & classification helpers**:
  `measureReal_abs_densityRatio_diff_gt_le_hoeffding`, `emp_abs_mul_hingeLoss_le`,
  `measurable_hingeEmpRisk_fixed`, `probabilisticClassification_densityRatio_eq`.
- **Step 1 remarks** (`Density_ratio_3.tex:69, 148-150`): `hingeEmpRisk_eq_zero_iff_of_pos`,
  `hingeEmpRisk_le_zero_implies_unpenalized_feasible`,
  `unpenalized_feasible_iff_forall_pos_shift_hingeEmpRisk_zero`,
  `tendsto_hingeEmpRisk_zero_iff_strict`, `alg1UnpenalizedMinimizer_of_pos_densityRatio`, and
  `empiricalExpectation_le_of_all_source_feasible`.
- **Theorem `thm:width_known_mean`** (`Density_ratio_3.tex:100-118`, `Appendix.tex:8-69`):
  `band_prob_le_of_density_le`, `alg1_oracle_feasible_prob`, `paperRademacher_neg_image`,
  `thm_width_known_mean_nonneg` (exact constant `2 B_ℱ`), and `thm_width_known_mean_abs` (`4 B_ℱ`).

## Source correspondence

- `Density_ratio_3.tex:69, 100-118, 148-150`, `Appendix.tex:8-69`: Step 1 hinge recovery,
  unpenalized positive-ratio remarks, and Theorem `\label{thm:width_known_mean,eq:eps_lb}`.
- `Appendix.tex:583-595`: Section B.1 probabilistic-classification Bayes-odds identity for `w₀`.

Under the standing squared-width convention `0 ≤ f ≤ B_ℱ` (`Preliminary.tex:36-42`),
`thm_width_known_mean_nonneg` proves Theorem 1 with constant `2 B_ℱ`, while
`thm_width_known_mean_abs` extends to signed classes `|f| ≤ B_ℱ` with optimal oscillation
factor `4 B_ℱ` (`Counterexamples.lean`). See `README.md ## Formalization Notes`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_10302

public section

/-! ### 0. Shared Density-Ratio Concentration Helpers -/

section SharedHelpers

private lemma measurable_abs_densityRatio_sub {α : Type*} [MeasurableSpace α]
    {w₀ wHat : α → ℝ} (hw₀ : Measurable w₀) (hwHat : Measurable wHat) :
    Measurable (fun z : α × ℝ ↦ |wHat z.1 - w₀ z.1|) :=
  continuous_abs.measurable.comp ((hwHat.comp measurable_fst).sub (hw₀.comp measurable_fst))

/-- One-sided Hoeffding tail bound for the empirical L¹ density-ratio estimation error
`empiricalExpectation d |wHat - w₀|` under `P_S^m`. -/
lemma measureReal_abs_densityRatio_diff_gt_le_hoeffding {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ wHat : α → ℝ} {W W' t : ℝ} {m : ℕ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hwHat_meas : Measurable wHat)
    (hwHat_bdd : ∀ x, |wHat x| ≤ W') (hm : 0 < m) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ P_S).real
        {d : Fin m → α × ℝ | (W + W') * √(t / (2 * (m : ℝ))) <
          empiricalExpectation d (fun z ↦ |wHat z.1 - w₀ z.1|) -
            ∫ z, |wHat z.1 - w₀ z.1| ∂P_S} ≤ Real.exp (-t) := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure P_S
  have hW_nn : 0 ≤ W := hshift.bound_nonneg
  have hW'_nn : 0 ≤ W' := (abs_nonneg _).trans (hwHat_bdd z₀.1)
  have hmeas := measurable_abs_densityRatio_sub hshift.measurable_densityRatio hwHat_meas
  have hbdd : ∀ᵐ z ∂P_S, |wHat z.1 - w₀ z.1| ∈ Icc (0 : ℝ) (W + W') := ae_of_all P_S fun z ↦ by
    have h2 : |w₀ z.1| ≤ W := by
      rw [abs_of_nonneg (hshift.densityRatio_nonneg z.1)]; exact hshift.densityRatio_le z.1
    exact ⟨abs_nonneg _, by linarith [abs_sub (wHat z.1) (w₀ z.1), hwHat_bdd z.1]⟩
  simpa only [sub_zero] using measureReal_empiricalExpectation_sub_integral_gt_le_hoeffding hm hmeas
    (add_nonneg hW_nn hW'_nn) hbdd ht

/-- Bounds the empirical discrepancy of `(u - v) * hingeLoss` on sample `dS1` whenever the residual
margins satisfy `resSq m₀ (dS1 i) - f (dS1 i).1 ≤ B` at every sample point `i`. -/
lemma emp_abs_mul_hingeLoss_le {α κ : Type*} [Fintype κ] {m₀ f u v : α → ℝ} {B δ : ℝ}
    (hδ : 0 < δ) (hB_nn : 0 ≤ B + δ) (dS1 : κ → α × ℝ)
    (hB_sample : ∀ i, resSq m₀ (dS1 i) - f (dS1 i).1 ≤ B) :
    empiricalExpectation dS1 (fun z ↦ (u z.1 - v z.1) * hingeLoss δ (resSq m₀ z - f z.1)) ≤
      ((B + δ) / δ) * empiricalExpectation dS1 (fun z ↦ |u z.1 - v z.1|) := by
  rw [← empiricalExpectation_const_mul]; refine empiricalExpectation_mono fun i ↦ ?_
  calc (u (dS1 i).1 - v (dS1 i).1) * hingeLoss δ (resSq m₀ (dS1 i) - f (dS1 i).1)
      ≤ |u (dS1 i).1 - v (dS1 i).1| * ((B + δ) / δ) :=
        mul_le_mul (le_abs_self _) (hingeLoss_le_div_of_le hδ hB_nn (hB_sample i))
          (hingeLoss_nonneg _ _) (abs_nonneg _)
    _ = (B + δ) / δ * |u (dS1 i).1 - v (dS1 i).1| := mul_comm _ _

/-- Borel measurability of `dS ↦ hingeEmpRisk m₀ wHat δ dS f` for a fixed measurable `f`. -/
lemma measurable_hingeEmpRisk_fixed {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    {m₀ wHat f : α → ℝ} (hm₀ : Measurable m₀) (hwHat : Measurable wHat)
    (hf : Measurable f) (δ : ℝ) :
    Measurable (fun dS : κ → α × ℝ ↦ hingeEmpRisk m₀ wHat δ dS f) := by
  rw [show (fun dS : κ → α × ℝ ↦ hingeEmpRisk m₀ wHat δ dS f) =
      fun dS ↦ empiricalExpectation dS (fun z ↦ wHat z.1 * hingeLoss δ (resSq m₀ z - f z.1)) from
    funext fun dS ↦ hingeEmpRisk_def m₀ wHat δ dS f]
  exact measurable_empiricalExpectation ((hwHat.comp measurable_fst).mul
    ((measurable_hingeLoss δ).comp ((measurable_resSq hm₀).sub (hf.comp measurable_fst))))

private lemma measurable_empiricalSupExcess_of_sep {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] {𝒢 : Set (α → ℝ)} (hsep : HasCountablePointwiseDense 𝒢)
    (hmeas : ∀ g ∈ 𝒢, Measurable g) {C : ℝ} (hbdd : ∀ g ∈ 𝒢, ∀ x, |g x| ≤ C) :
    Measurable (empiricalSupExcess (κ := κ) P 𝒢) := by
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
  rw [show empiricalSupExcess (κ := κ) P 𝒢 = empiricalSupExcess P 𝒢₀ from
    funext fun d ↦ empiricalSupExcess_eq_of_pointwiseDense P hsub hmeas hbdd hlim d]
  exact measurable_empiricalSupExcess P hcnt fun g hg ↦ hmeas g (hsub hg)

end SharedHelpers

/-! ### 1. Step 1 Unpenalized Recovery and Positivity Remarks -/

section Step1Remarks

private lemma hingeLoss_eq_zero_iff_of_pos {δ t : ℝ} (hδ : 0 < δ) :
    hingeLoss δ t = 0 ↔ t ≤ -δ := by
  rw [hingeLoss_def, max_eq_left_iff]
  exact ⟨fun h ↦ by linarith [(div_le_iff₀ hδ).mp (by linarith : t / δ ≤ -1)],
    fun ht ↦ by linarith [(div_le_iff₀ hδ).mpr (by linarith : t ≤ -1 * δ)]⟩

/-- For `δ > 0`, `w₀ ≥ 0`, and `m > 0`, nonpositive empirical hinge risk is equivalent to shifted
coverage `resSq m₀ (dS1 i) ≤ f (dS1 i).1 - δ` on every source point with `w₀ (dS1 i).1 > 0`. -/
theorem hingeEmpRisk_eq_zero_iff_of_pos {α : Type*} {m : ℕ} (hm : 0 < m)
    {m₀ w₀ f : α → ℝ} {δ : ℝ} (hδ : 0 < δ) (hw_nn : ∀ x, 0 ≤ w₀ x) (dS1 : Fin m → α × ℝ) :
    hingeEmpRisk m₀ w₀ δ dS1 f ≤ 0 ↔
      ∀ i : Fin m, 0 < w₀ (dS1 i).1 → resSq m₀ (dS1 i) ≤ f (dS1 i).1 - δ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hterm_nn : ∀ i : Fin m, 0 ≤ w₀ (dS1 i).1 * hingeLoss δ (resSq m₀ (dS1 i) - f (dS1 i).1) :=
    fun i ↦ mul_nonneg (hw_nn _) (hingeLoss_nonneg _ _)
  rw [hingeEmpRisk_def, empiricalExpectation_def, Fintype.card_fin]
  constructor
  · intro hle i hw_pos
    have hsum_le : ∑ j : Fin m,
        w₀ (dS1 j).1 * hingeLoss δ (resSq m₀ (dS1 j) - f (dS1 j).1) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hle hm_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, mul_zero] at this
    have hi_eq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp
      (le_antisymm hsum_le (Finset.sum_nonneg fun j _ ↦ hterm_nn j)) i (Finset.mem_univ i)
    linarith [(hingeLoss_eq_zero_iff_of_pos hδ).mp ((mul_eq_zero.mp hi_eq).resolve_left hw_pos.ne')]
  · intro hcov
    have hsum0 : ∑ i : Fin m,
        w₀ (dS1 i).1 * hingeLoss δ (resSq m₀ (dS1 i) - f (dS1 i).1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rcases eq_or_lt_of_le (hw_nn (dS1 i).1) with hw0 | hw_pos
        · simp [← hw0]
        · rw [hingeLoss_eq_zero_of_le hδ (by linarith [hcov i hw_pos]), mul_zero]
    rw [hsum0, mul_zero]

/-- Any `f` with `hingeEmpRisk m₀ w₀ δ dS1 f ≤ 0` (`δ > 0`, `w₀ ≥ 0`, `m > 0`) satisfies the
unpenalized Step 1 coverage constraint on all source observations with `w₀ > 0`. -/
theorem hingeEmpRisk_le_zero_implies_unpenalized_feasible {α : Type*} {m : ℕ} (hm : 0 < m)
    {m₀ w₀ f : α → ℝ} {δ : ℝ} (hδ : 0 < δ) (hw_nn : ∀ x, 0 ≤ w₀ x) (dS1 : Fin m → α × ℝ)
    (hfe : hingeEmpRisk m₀ w₀ δ dS1 f ≤ 0) :
    ∀ i : Fin m, 0 < w₀ (dS1 i).1 → resSq m₀ (dS1 i) ≤ f (dS1 i).1 := fun i hw_pos ↦ by
  linarith [(hingeEmpRisk_eq_zero_iff_of_pos hm hδ hw_nn dS1).mp hfe i hw_pos]

/-- Exact recovery of unpenalized Step 1 feasibility via `δ → 0+`: `f` satisfies the unpenalized
coverage constraint iff every positive shift `f + δ` (`δ > 0`) has zero hinge risk. -/
theorem unpenalized_feasible_iff_forall_pos_shift_hingeEmpRisk_zero {α : Type*} {m : ℕ}
    (hm : 0 < m) {m₀ w₀ f : α → ℝ} (hw_nn : ∀ x, 0 ≤ w₀ x) (dS1 : Fin m → α × ℝ) :
    (∀ i : Fin m, 0 < w₀ (dS1 i).1 → resSq m₀ (dS1 i) ≤ f (dS1 i).1) ↔
      ∀ δ : ℝ, 0 < δ → hingeEmpRisk m₀ w₀ δ dS1 (fun x ↦ f x + δ) ≤ 0 :=
  ⟨fun hcov δ hδ ↦ (hingeEmpRisk_eq_zero_iff_of_pos hm hδ hw_nn dS1).mpr
      fun i hw ↦ by linarith [hcov i hw],
   fun hall i hw ↦ le_of_forall_pos_le_add fun δ hδ ↦ by
      linarith [(hingeEmpRisk_eq_zero_iff_of_pos hm hδ hw_nn dS1).mp (hall δ hδ) i hw]⟩

/-- Strict-margin limit characterization as `δ → 0+`: `hingeEmpRisk m₀ w₀ δ dS1 f → 0` along
`𝓝[>] 0` if and only if `resSq m₀ (dS1 i) < f (dS1 i).1` whenever `0 < w₀ (dS1 i).1`. -/
theorem tendsto_hingeEmpRisk_zero_iff_strict {α : Type*} {m : ℕ} (hm : 0 < m)
    {m₀ w₀ f : α → ℝ} (hw_nn : ∀ x, 0 ≤ w₀ x) (dS1 : Fin m → α × ℝ) :
    Tendsto (fun δ : ℝ ↦ hingeEmpRisk m₀ w₀ δ dS1 f) (𝓝[>] 0) (𝓝 0) ↔
      ∀ i : Fin m, 0 < w₀ (dS1 i).1 → resSq m₀ (dS1 i) < f (dS1 i).1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  constructor
  · intro htend i hw_pos; by_contra hnot
    have hlb : ∀ δ : ℝ, 0 < δ → (m : ℝ)⁻¹ * w₀ (dS1 i).1 ≤ hingeEmpRisk m₀ w₀ δ dS1 f :=
      fun δ hδ ↦ by
        rw [hingeEmpRisk_def, empiricalExpectation_def, Fintype.card_fin]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le)
        have h1 : (1 : ℝ) ≤ hingeLoss δ (resSq m₀ (dS1 i) - f (dS1 i).1) := by
          rw [hingeLoss_def]
          exact le_trans (by linarith [div_nonneg (sub_nonneg.mpr (not_lt.mp hnot)) hδ.le])
            (le_max_right 0 _)
        have hw1 : w₀ (dS1 i).1 ≤ w₀ (dS1 i).1 * hingeLoss δ (resSq m₀ (dS1 i) - f (dS1 i).1) := by
          simpa using mul_le_mul_of_nonneg_left h1 hw_pos.le
        exact hw1.trans (Finset.single_le_sum
          (f := fun j ↦ w₀ (dS1 j).1 * hingeLoss δ (resSq m₀ (dS1 j) - f (dS1 j).1))
          (fun j _ ↦ mul_nonneg (hw_nn _) (hingeLoss_nonneg _ _)) (Finset.mem_univ i))
    have hle0 := ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ hlb δ hδ)
    linarith [mul_pos (inv_pos.mpr hm_pos) hw_pos]
  · intro hstrict
    let S_pos : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < w₀ (dS1 i).1
    have hnn_risk : ∀ δ, 0 ≤ hingeEmpRisk m₀ w₀ δ dS1 f := fun δ ↦ by
      rw [hingeEmpRisk_def, empiricalExpectation_def, Fintype.card_fin]
      exact mul_nonneg (inv_nonneg.mpr hm_pos.le)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn _) (hingeLoss_nonneg _ _))
    have hsmall : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        hingeEmpRisk m₀ w₀ δ dS1 f = 0 := by
      rcases S_pos.eq_empty_or_nonempty with hemp | hne
      · refine ⟨1, zero_lt_one, fun δ hδ _ ↦ le_antisymm ?_ (hnn_risk δ)⟩
        exact (hingeEmpRisk_eq_zero_iff_of_pos hm hδ hw_nn dS1).mpr fun i hw ↦ by
          have : i ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw⟩; simp [hemp] at this
      · let gap : ℝ := S_pos.inf' hne fun i ↦ f (dS1 i).1 - resSq m₀ (dS1 i)
        have hgap_pos : 0 < gap := (Finset.lt_inf'_iff hne).mpr fun i hi ↦
          sub_pos.mpr (hstrict i (Finset.mem_filter.mp hi).2)
        refine ⟨gap, hgap_pos, fun δ hδ hδ_le ↦ le_antisymm ?_ (hnn_risk δ)⟩
        exact (hingeEmpRisk_eq_zero_iff_of_pos hm hδ hw_nn dS1).mpr fun i hw ↦ by
          have hi_mem : i ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw⟩
          linarith [Finset.inf'_le (fun j ↦ f (dS1 j).1 - resSq m₀ (dS1 j)) hi_mem]
    obtain ⟨δ₀, hδ₀, hzero⟩ := hsmall
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    exact (hzero δ hδ.1 hδ.2.le).symm

/-- When `w₀ > 0` everywhere, `IsAlg1UnpenalizedMinimizer` reduces to enforcing coverage on all
source observations. -/
theorem alg1UnpenalizedMinimizer_of_pos_densityRatio {α κ₁ κ₂ : Type*} [Fintype κ₂]
    {m₀ w₀ : α → ℝ} (hw_pos : ∀ x, 0 < w₀ x) (ℱ : Set (α → ℝ))
    (dS1 : κ₁ → α × ℝ) (dT : κ₂ → α) (f : α → ℝ) :
    IsAlg1UnpenalizedMinimizer m₀ w₀ ℱ dS1 dT f ↔
      f ∈ ℱ ∧ (∀ i, resSq m₀ (dS1 i) ≤ f (dS1 i).1) ∧
        ∀ g ∈ ℱ, (∀ i, resSq m₀ (dS1 i) ≤ g (dS1 i).1) →
          empiricalExpectation dT f ≤ empiricalExpectation dT g := by
  simp only [isAlg1UnpenalizedMinimizer_def, hw_pos, forall_const]

/-- Enforcing Step 1 coverage on all source points yields empirical target width at least that of
any `IsAlg1UnpenalizedMinimizer` restricting to `w₀(X_i) > 0`. -/
theorem empiricalExpectation_le_of_all_source_feasible {α κ₁ κ₂ : Type*} [Fintype κ₂]
    {m₀ w₀ : α → ℝ} {ℱ : Set (α → ℝ)} {dS1 : κ₁ → α × ℝ} {dT : κ₂ → α} {f g : α → ℝ}
    (hf : IsAlg1UnpenalizedMinimizer m₀ w₀ ℱ dS1 dT f)
    (hg_mem : g ∈ ℱ) (hg_all : ∀ i, resSq m₀ (dS1 i) ≤ g (dS1 i).1) :
    empiricalExpectation dT f ≤ empiricalExpectation dT g := by
  rw [isAlg1UnpenalizedMinimizer_def] at hf; exact hf.2.2 g hg_mem fun i _ ↦ hg_all i

end Step1Remarks

/-! ### 2. Oracle Feasibility and Theorem `thm:width_known_mean` -/

section WidthKnownMean

/-- If the law of `resSq m₀ - fStar ∘ Prod.fst` under `P_T` admits a Lebesgue density bounded above
by `L`, then the `δ`-band `[f*(X) - δ, f*(X)]` has `P_T`-probability at most `L * δ`. -/
theorem band_prob_le_of_density_le {α : Type*} [MeasurableSpace α]
    {P_T : Measure (α × ℝ)} {m₀ fStar : α → ℝ}
    (hm₀ : Measurable m₀) (hfStar : Measurable fStar)
    {ρ : ℝ → ℝ} (hρ_meas : AEMeasurable ρ volume) (hρ_nn : ∀ r, 0 ≤ ρ r)
    (hlaw : P_T.map (fun z : α × ℝ ↦ resSq m₀ z - fStar z.1) =
      volume.withDensity fun r ↦ ENNReal.ofReal (ρ r))
    {L δ : ℝ} (hρ_le : ∀ r, ρ r ≤ L) (hδ : 0 ≤ δ) :
    P_T.real {z : α × ℝ | fStar z.1 - δ ≤ resSq m₀ z ∧ resSq m₀ z ≤ fStar z.1} ≤ L * δ := by
  let _ := hρ_meas
  let X : α × ℝ → ℝ := fun z ↦ resSq m₀ z - fStar z.1
  have hX_meas : Measurable X := (measurable_resSq hm₀).sub (hfStar.comp measurable_fst)
  have hpre : {z : α × ℝ | fStar z.1 - δ ≤ resSq m₀ z ∧ resSq m₀ z ≤ fStar z.1} =
      X ⁻¹' Icc (-δ) 0 := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, X]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmap_real : P_T.real (X ⁻¹' Icc (-δ) 0) = (P_T.map X).real (Icc (-δ) 0) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hX_meas measurableSet_Icc]
  have hL_nn : 0 ≤ L := (hρ_nn 0).trans (hρ_le 0)
  rw [hpre, hmap_real, hlaw, measureReal_def, withDensity_apply _ measurableSet_Icc]
  have hle : ∫⁻ r in Icc (-δ) 0, ENNReal.ofReal (ρ r) ∂volume ≤ ENNReal.ofReal (L * δ) := by
    calc ∫⁻ r in Icc (-δ) 0, ENNReal.ofReal (ρ r) ∂volume
        ≤ ∫⁻ _r in Icc (-δ) 0, ENNReal.ofReal L ∂volume :=
          lintegral_mono fun r ↦ ENNReal.ofReal_le_ofReal (hρ_le r)
      _ = ENNReal.ofReal L * volume (Icc (-δ) 0) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal L * ENNReal.ofReal δ := by
          rw [Real.volume_Icc, zero_sub, neg_neg]
      _ = ENNReal.ofReal (L * δ) := (ENNReal.ofReal_mul hL_nn).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hL_nn hδ))

/-- Oracle feasibility lemma (`Appendix.tex:9-46`): when `fStar` covers `resSq m₀` `P_T`-a.s.,
`resSq m₀ - fStar ∘ fst ≤ B` `P_S`-a.s., and the tolerance `eps` satisfies `hingeToleranceLB`,
`fStar` is feasible for Step 1 with probability at least `1 - 2 exp(-t)` over `dS1`
(`n_S = 2 m`). -/
theorem alg1_oracle_feasible_prob {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ wHat m₀ fStar : α → ℝ} {W W' B L δ t eps : ℝ} {m : ℕ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀)
    (hfStar_meas : Measurable fStar) (hfStar_cov : ∀ᵐ z ∂P_T, resSq m₀ z ≤ fStar z.1)
    (hB_bound : ∀ᵐ z ∂P_S, resSq m₀ z - fStar z.1 ≤ B) (hB_nn : 0 ≤ B + δ) (hδ : 0 < δ)
    (hL_band : P_T.real {z : α × ℝ | fStar z.1 - δ ≤ resSq m₀ z ∧ resSq m₀ z ≤ fStar z.1} ≤
      L * δ)
    (hwHat_meas : Measurable wHat) (hwHat_bdd : ∀ x, |wHat x| ≤ W')
    (hm : 0 < m) (ht : 0 ≤ t)
    (heps : hingeToleranceLB L δ W W' B t (2 * m) (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) ≤ eps) :
    1 - 2 * Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS1 : Fin m → α × ℝ | hingeEmpRisk m₀ wHat δ dS1 fStar ≤ eps} := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  have hW_nn : 0 ≤ W := hshift.bound_nonneg
  let Pn : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ P_S
  let E_gt : Set (α × ℝ) := {z : α × ℝ | fStar z.1 < resSq m₀ z}
  have hE_gt_meas : MeasurableSet E_gt :=
    measurableSet_lt (hfStar_meas.comp measurable_fst) (measurable_resSq hm₀)
  have hPT_gt0 : P_T.real E_gt = 0 := by
    have hae : ∀ᵐ z ∂P_T, z ∉ E_gt := hfStar_cov.mono fun _ hz ↦ not_lt.mpr hz
    rw [ae_iff, show {z | ¬ z ∉ E_gt} = E_gt by ext; simp] at hae
    rw [measureReal_def, hae, ENNReal.toReal_zero]
  have hae_w0_gt := (hshift.measureReal_target_eq_zero_iff_ae_mul_indicator_eq_zero hE_gt_meas).mp
    hPT_gt0
  let E_band : Set (α × ℝ) := {z : α × ℝ | fStar z.1 - δ ≤ resSq m₀ z ∧ resSq m₀ z ≤ fStar z.1}
  have hE_band_meas : MeasurableSet E_band :=
    (measurableSet_le ((hfStar_meas.comp measurable_fst).sub measurable_const)
      (measurable_resSq hm₀)).inter
      (measurableSet_le (measurable_resSq hm₀) (hfStar_meas.comp measurable_fst))
  let g₁ : α × ℝ → ℝ := fun z ↦ w₀ z.1 * E_band.indicator (fun _ ↦ (1 : ℝ)) z
  have hg₁_meas : Measurable g₁ :=
    (hshift.measurable_densityRatio.comp measurable_fst).mul
      (measurable_const.indicator hE_band_meas)
  have hg₁_bdd : ∀ᵐ z ∂P_S, g₁ z ∈ Icc (0 : ℝ) W := ae_of_all P_S fun z ↦ by
    dsimp only [g₁]
    by_cases hz : z ∈ E_band
    · simp [hz, hshift.densityRatio_nonneg z.1, hshift.densityRatio_le z.1]
    · simp [hz, hW_nn]
  have hg₁_int : ∫ z, g₁ z ∂P_S = P_T.real E_band :=
    (hshift.measureReal_target_eq_integral_source hE_band_meas).symm
  have hhoeff1 := measureReal_empiricalExpectation_sub_integral_gt_le_hoeffding hm hg₁_meas hW_nn
    hg₁_bdd ht
  have hhoeff2 := measureReal_abs_densityRatio_diff_gt_le_hoeffding hshift hwHat_meas hwHat_bdd
    hm ht
  let Bad₁ : Set (Fin m → α × ℝ) :=
    {dS1 | (W - 0) * √(t / (2 * (m : ℝ))) < empiricalExpectation dS1 g₁ - ∫ z, g₁ z ∂P_S}
  let Bad₂ : Set (Fin m → α × ℝ) :=
    {dS1 | (W + W') * √(t / (2 * (m : ℝ))) <
      empiricalExpectation dS1 (fun z ↦ |wHat z.1 - w₀ z.1|) - ∫ z, |wHat z.1 - w₀ z.1| ∂P_S}
  let Bad₀ : Set (Fin m → α × ℝ) :=
    {dS1 | ¬ ∀ i : Fin m,
      w₀ (dS1 i).1 * E_gt.indicator (fun _ ↦ (1 : ℝ)) (dS1 i) = 0 ∧
      resSq m₀ (dS1 i) - fStar (dS1 i).1 ≤ B}
  have hBad₀_real : Pn.real Bad₀ = 0 := by
    have hae_pi : ∀ᵐ dS1 ∂Pn, ∀ i : Fin m,
        w₀ (dS1 i).1 * E_gt.indicator (fun _ ↦ (1 : ℝ)) (dS1 i) = 0 ∧
        resSq m₀ (dS1 i) - fStar (dS1 i).1 ≤ B :=
      ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin m ↦ P_S) i).map_eq.symm ▸
          (hae_w0_gt.and hB_bound))
    rw [measureReal_def, ae_iff.mp hae_pi, ENNReal.toReal_zero]
  let Good : Set (Fin m → α × ℝ) := {dS1 | hingeEmpRisk m₀ wHat δ dS1 fStar ≤ eps}
  have hGood_meas : MeasurableSet Good :=
    (measurable_hingeEmpRisk_fixed hm₀ hwHat_meas hfStar_meas δ) measurableSet_Iic
  have hcompl_sub : Goodᶜ ⊆ Bad₀ ∪ (Bad₁ ∪ Bad₂) := by
    intro dS1 hdS1; by_contra hnot; simp only [mem_union, not_or] at hnot
    obtain ⟨h0, h1, h2⟩ := hnot
    have hforall0 : ∀ i : Fin m,
        w₀ (dS1 i).1 * E_gt.indicator (fun _ ↦ (1 : ℝ)) (dS1 i) = 0 ∧
        resSq m₀ (dS1 i) - fStar (dS1 i).1 ≤ B := by
      simpa only [Bad₀, mem_ofPred_eq, not_not] using h0
    have hle1 : empiricalExpectation dS1 g₁ ≤ P_T.real E_band + W * √(t / (2 * (m : ℝ))) := by
      simp only [Bad₁, mem_ofPred_eq, sub_zero, not_lt] at h1; linarith [hg₁_int]
    have hle2 : empiricalExpectation dS1 (fun z ↦ |wHat z.1 - w₀ z.1|) ≤
        (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (W + W') * √(t / (2 * (m : ℝ))) := by
      simp only [Bad₂, mem_ofPred_eq, not_lt] at h2; linarith
    have hw0_step : empiricalExpectation dS1
        (fun z ↦ w₀ z.1 * hingeLoss δ (resSq m₀ z - fStar z.1)) ≤ empiricalExpectation dS1 g₁ := by
      refine empiricalExpectation_mono fun i ↦ ?_; dsimp only [g₁]
      by_cases hgt : fStar (dS1 i).1 < resSq m₀ (dS1 i)
      · have hw0_zero : w₀ (dS1 i).1 = 0 := by
          have := (hforall0 i).1; simpa [show dS1 i ∈ E_gt from hgt] using this
        simp [hw0_zero]
      · have hle_f : resSq m₀ (dS1 i) ≤ fStar (dS1 i).1 := not_lt.mp hgt
        by_cases hlow : fStar (dS1 i).1 - δ ≤ resSq m₀ (dS1 i)
        · rw [Set.indicator_of_mem (⟨hlow, hle_f⟩ : dS1 i ∈ E_band), mul_one]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (hingeLoss_le_one_of_nonpos hδ (sub_nonpos.mpr hle_f))
            (hshift.densityRatio_nonneg (dS1 i).1)
        · rw [hingeLoss_eq_zero_of_le hδ (by linarith), mul_zero,
            Set.indicator_of_notMem (fun h : dS1 i ∈ E_band ↦ hlow h.1), mul_zero]
    have hdiff_step := emp_abs_mul_hingeLoss_le (u := wHat) (v := w₀) hδ hB_nn dS1
      fun i ↦ (hforall0 i).2
    have hsplit : hingeEmpRisk m₀ wHat δ dS1 fStar =
        empiricalExpectation dS1 (fun z ↦ w₀ z.1 * hingeLoss δ (resSq m₀ z - fStar z.1)) +
          empiricalExpectation dS1
            (fun z ↦ (wHat z.1 - w₀ z.1) * hingeLoss δ (resSq m₀ z - fStar z.1)) := by
      rw [hingeEmpRisk_def, ← empiricalExpectation_add]; exact congrArg _ (funext fun _ ↦ by ring)
    have h1 : hingeEmpRisk m₀ wHat δ dS1 fStar ≤
        hingeToleranceLB L δ W W' B t (2 * m) (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) := by
      rw [hsplit, hingeToleranceLB_def, show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring]
      linarith [hw0_step, hle1, hdiff_step,
        mul_le_mul_of_nonneg_left hle2 (div_nonneg hB_nn hδ.le), hL_band]
    exact hdS1 (h1.trans heps)
  have hbad_le : Pn.real Goodᶜ ≤ 2 * Real.exp (-t) := by
    linarith [measureReal_mono (μ := Pn) hcompl_sub,
      measureReal_union_le (μ := Pn) Bad₀ (Bad₁ ∪ Bad₂),
      measureReal_union_le (μ := Pn) Bad₁ Bad₂, hBad₀_real, hhoeff1, hhoeff2]
  rw [measureReal_compl hGood_meas, probReal_univ] at hbad_le; linarith

/-- Negation-shift symmetry of `paperRademacher`: reversing the sign of `f - f*` leaves the
population Rademacher complexity unchanged. -/
theorem paperRademacher_neg_image {α : Type*} [MeasurableSpace α] (n : ℕ) (P : Measure α)
    (ℱ : Set (α → ℝ)) (fStar : α → ℝ) :
    paperRademacher n P ((fun f x ↦ fStar x - f x) '' ℱ) =
      paperRademacher n P ((fun f x ↦ f x - fStar x) '' ℱ) := by
  have heq_set : (fun f x ↦ fStar x - f x) '' ℱ = (-·) '' ((fun f x ↦ f x - fStar x) '' ℱ) := by
    ext g
    simp only [mem_image]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨fun x ↦ f x - fStar x, ⟨f, hf, rfl⟩, funext fun x ↦ by simp [Pi.neg_apply]⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, funext fun x ↦ by simp [Pi.neg_apply]⟩
  rw [heq_set, paperRademacher_def, paperRademacher_def, populationRademacherComplexity_def,
    populationRademacherComplexity_def]
  exact congrArg _ (funext fun x ↦ empiricalRademacherComplexity_neg _ x)

private lemma hasCountablePointwiseDense_sub_left {α : Type*} {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (fStar : α → ℝ) :
    HasCountablePointwiseDense ((fun f x ↦ fStar x - f x) '' ℱ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  refine ⟨(fun f x ↦ fStar x - f x) '' ℱ₀, image_mono hsub, hcnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu, huf⟩ := hlim f hf
  exact ⟨fun k x ↦ fStar x - u k x, fun k ↦ mem_image_of_mem _ (hu k),
    fun x ↦ tendsto_const_nhds.sub (huf x)⟩

private lemma thm_width_known_mean_core {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ wHat m₀ fStar : α → ℝ} {W W' B L δ t eps C_rad B_osc : ℝ}
    {m n_T : ℕ} {ℱ : Set (α → ℝ)}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas_ℱ : ∀ f ∈ ℱ, Measurable f)
    (hfStar_mem : fStar ∈ ℱ) (hfStar_cov : ∀ᵐ z ∂P_T, resSq m₀ z ≤ fStar z.1)
    (hB_bound : ∀ᵐ z ∂P_S, resSq m₀ z - fStar z.1 ≤ B) (hB_nn : 0 ≤ B + δ) (hδ : 0 < δ)
    (hL_band : P_T.real {z : α × ℝ | fStar z.1 - δ ≤ resSq m₀ z ∧ resSq m₀ z ≤ fStar z.1} ≤
      L * δ)
    (hwHat_meas : Measurable wHat) (hwHat_bdd : ∀ x, |wHat x| ≤ W')
    (hm : 0 < m) (hn_T : 0 < n_T) (ht : 0 ≤ t)
    (heps : hingeToleranceLB L δ W W' B t (2 * m) (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) ≤ eps)
    (hC_bdd : ∀ f ∈ ℱ, ∀ x, |fStar x - f x| ≤ C_rad)
    (hB_osc_nn : 0 ≤ B_osc) (hosc : ∀ f ∈ ℱ, ∀ a b : α, |(fStar a - f a) - (fStar b - f b)| ≤ B_osc)
    (hℱ_int : ∀ f ∈ ℱ, Integrable f (P_T.map Prod.fst)) :
    1 - 3 * Real.exp (-t) ≤
      ((Measure.pi fun _ : Fin m ↦ P_S).prod (Measure.pi fun _ : Fin n_T ↦ P_T.map Prod.fst)).real
        {p : (Fin m → α × ℝ) × (Fin n_T → α) |
          ∀ fHat : α → ℝ, IsAlg1Step1Minimizer m₀ wHat δ eps ℱ p.1 p.2 fHat →
            ∫ z, fHat z.1 ∂P_T ≤ ∫ z, fStar z.1 ∂P_T +
              2 * paperRademacher n_T (P_T.map Prod.fst) ((fun f x ↦ f x - fStar x) '' ℱ) +
              B_osc * √(t / (2 * (n_T : ℝ)))} := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  have : IsProbabilityMeasure (P_T.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have : Nonempty (Fin n_T) := Fin.pos_iff_nonempty.mp hn_T
  let PS_m : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ P_S
  let PT_n : Measure (Fin n_T → α) := Measure.pi fun _ : Fin n_T ↦ P_T.map Prod.fst
  have hfStar_meas : Measurable fStar := hmeas_ℱ fStar hfStar_mem
  let Ω₁₂ : Set (Fin m → α × ℝ) := {dS1 | hingeEmpRisk m₀ wHat δ dS1 fStar ≤ eps}
  have hΩ₁₂_prob : 1 - 2 * Real.exp (-t) ≤ PS_m.real Ω₁₂ :=
    alg1_oracle_feasible_prob hshift hm₀ hfStar_meas hfStar_cov hB_bound hB_nn hδ hL_band
      hwHat_meas hwHat_bdd hm ht heps
  let 𝒢 : Set (α → ℝ) := (fun f x ↦ fStar x - f x) '' ℱ
  have h𝒢_sep : HasCountablePointwiseDense 𝒢 := hasCountablePointwiseDense_sub_left hsep fStar
  have h𝒢_meas : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩; exact hfStar_meas.sub (hmeas_ℱ f hf)
  have h𝒢_bdd : ∀ g ∈ 𝒢, ∀ x, |g x| ≤ C_rad := by
    rintro _ ⟨f, hf, rfl⟩ x; exact hC_bdd f hf x
  have h𝒢_osc : ∀ g ∈ 𝒢, ∀ a b : α, |g a - g b| ≤ B_osc := by
    rintro _ ⟨f, hf, rfl⟩ a b; exact hosc f hf a b
  have hpac := measureReal_empiricalSupExcess_gt_two_mul_rad_add_le (P_T.map Prod.fst) hn_T
    h𝒢_sep h𝒢_meas h𝒢_bdd hB_osc_nn h𝒢_osc ht
  let Bad₃ : Set (Fin n_T → α) := {dT |
    2 * populationRademacherComplexity (Fin n_T) (P_T.map Prod.fst) 𝒢 +
        B_osc * √(t / (2 * (n_T : ℝ))) <
      empiricalSupExcess (P_T.map Prod.fst) 𝒢 dT}
  have hBad₃_meas : MeasurableSet Bad₃ :=
    measurableSet_lt measurable_const
      (measurable_empiricalSupExcess_of_sep (P_T.map Prod.fst) h𝒢_sep h𝒢_meas h𝒢_bdd)
  have hΩ₃_prob : 1 - Real.exp (-t) ≤ PT_n.real Bad₃ᶜ := by
    rw [measureReal_compl hBad₃_meas, probReal_univ]; linarith [hpac]
  have hprod_sub : Ω₁₂ ×ˢ Bad₃ᶜ ⊆ {p : (Fin m → α × ℝ) × (Fin n_T → α) |
      ∀ fHat : α → ℝ, IsAlg1Step1Minimizer m₀ wHat δ eps ℱ p.1 p.2 fHat →
        ∫ z, fHat z.1 ∂P_T ≤ ∫ z, fStar z.1 ∂P_T +
          2 * paperRademacher n_T (P_T.map Prod.fst) ((fun f x ↦ f x - fStar x) '' ℱ) +
          B_osc * √(t / (2 * (n_T : ℝ)))} := by
    rintro ⟨dS1, dT⟩ ⟨h12, h3⟩ fHat hfHat
    rw [isAlg1Step1Minimizer_def] at hfHat
    have hemp_le : empiricalExpectation dT fHat ≤ empiricalExpectation dT fStar :=
      hfHat.2.2 fStar hfStar_mem h12
    have hrad_eq : populationRademacherComplexity (Fin n_T) (P_T.map Prod.fst) 𝒢 =
        paperRademacher n_T (P_T.map Prod.fst) ((fun f x ↦ f x - fStar x) '' ℱ) := by
      rw [← paperRademacher_def]; exact paperRademacher_neg_image n_T (P_T.map Prod.fst) ℱ fStar
    have hexcess_le : empiricalSupExcess (P_T.map Prod.fst) 𝒢 dT ≤
        2 * paperRademacher n_T (P_T.map Prod.fst) ((fun f x ↦ f x - fStar x) '' ℱ) +
          B_osc * √(t / (2 * (n_T : ℝ))) := by rw [← hrad_eq]; exact not_lt.mp h3
    have hint_g : ∀ g ∈ 𝒢, Integrable g (P_T.map Prod.fst) := by
      rintro _ ⟨f, hf, rfl⟩; exact (hℱ_int fStar hfStar_mem).sub (hℱ_int f hf)
    have hg_le := (le_empiricalSupExcess
      (bddAbove_empiricalSupExcess_of_osc (P_T.map Prod.fst) hint_g h𝒢_osc dT)
      (⟨fHat, hfHat.1, rfl⟩ : (fun x ↦ fStar x - fHat x) ∈ 𝒢)).trans hexcess_le
    have hint_fHat : ∫ z, fHat z.1 ∂P_T = ∫ x, fHat x ∂P_T.map Prod.fst :=
      (integral_map measurable_fst.aemeasurable (hmeas_ℱ fHat hfHat.1).aestronglyMeasurable).symm
    have hint_fStar : ∫ z, fStar z.1 ∂P_T = ∫ x, fStar x ∂P_T.map Prod.fst :=
      (integral_map measurable_fst.aemeasurable hfStar_meas.aestronglyMeasurable).symm
    have hint_sub := integral_sub (hℱ_int fStar hfStar_mem) (hℱ_int fHat hfHat.1)
    rw [empiricalExpectation_sub, hint_sub] at hg_le
    rw [hint_fHat, hint_fStar]; linarith
  have hprod_prob : 1 - 3 * Real.exp (-t) ≤ (PS_m.prod PT_n).real (Ω₁₂ ×ˢ Bad₃ᶜ) := by
    rw [measureReal_prod_prod]
    nlinarith [measureReal_nonneg (μ := PS_m) (s := Ω₁₂),
      measureReal_nonneg (μ := PT_n) (s := Bad₃ᶜ),
      measureReal_le_one (μ := PS_m) (s := Ω₁₂), measureReal_le_one (μ := PT_n) (s := Bad₃ᶜ)]
  exact hprod_prob.trans (measureReal_mono hprod_sub)

/-- Theorem `thm:width_known_mean` (`Density_ratio_3.tex:100-118`, `Appendix.tex:8-69`) for
nonnegative squared-width classes `0 ≤ f ≤ B_ℱ`, matching the exact paper constant
`2 * B_ℱ * √(t / (2 * n_T))` with probability at least `1 - 3 exp(-t)`. -/
theorem thm_width_known_mean_nonneg {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ wHat m₀ fStar : α → ℝ} {W W' B B_ℱ L δ t eps : ℝ}
    {m n_T : ℕ} {ℱ : Set (α → ℝ)}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas_ℱ : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ x, 0 ≤ f x ∧ f x ≤ B_ℱ)
    (hfStar_mem : fStar ∈ ℱ) (hfStar_cov : ∀ᵐ z ∂P_T, resSq m₀ z ≤ fStar z.1)
    (hB_bound : ∀ᵐ z ∂P_S, resSq m₀ z - fStar z.1 ≤ B) (hB_nn : 0 ≤ B + δ) (hδ : 0 < δ)
    (hL_band : P_T.real {z : α × ℝ | fStar z.1 - δ ≤ resSq m₀ z ∧ resSq m₀ z ≤ fStar z.1} ≤
      L * δ)
    (hwHat_meas : Measurable wHat) (hwHat_bdd : ∀ x, |wHat x| ≤ W')
    (hm : 0 < m) (hn_T : 0 < n_T) (ht : 0 ≤ t)
    (heps : hingeToleranceLB L δ W W' B t (2 * m) (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) ≤ eps) :
    1 - 3 * Real.exp (-t) ≤
      ((Measure.pi fun _ : Fin m ↦ P_S).prod (Measure.pi fun _ : Fin n_T ↦ P_T.map Prod.fst)).real
        {p : (Fin m → α × ℝ) × (Fin n_T → α) |
          ∀ fHat : α → ℝ, IsAlg1Step1Minimizer m₀ wHat δ eps ℱ p.1 p.2 fHat →
            ∫ z, fHat z.1 ∂P_T ≤ ∫ z, fStar z.1 ∂P_T +
              2 * paperRademacher n_T (P_T.map Prod.fst) ((fun f x ↦ f x - fStar x) '' ℱ) +
              2 * B_ℱ * √(t / (2 * (n_T : ℝ)))} := by
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  have : IsProbabilityMeasure (P_T.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure P_T
  have hBℱ_nn : 0 ≤ B_ℱ := (hℱ_bdd fStar hfStar_mem z₀.1).1.trans (hℱ_bdd fStar hfStar_mem z₀.1).2
  refine thm_width_known_mean_core hshift hm₀ hsep hmeas_ℱ hfStar_mem hfStar_cov hB_bound hB_nn
    hδ hL_band hwHat_meas hwHat_bdd hm hn_T ht heps
    (C_rad := B_ℱ) (B_osc := 2 * B_ℱ) ?_ (by positivity) ?_ ?_
  · intro f hf x
    exact abs_le.mpr ⟨by linarith [(hℱ_bdd fStar hfStar_mem x).1, (hℱ_bdd f hf x).2],
      by linarith [(hℱ_bdd fStar hfStar_mem x).2, (hℱ_bdd f hf x).1]⟩
  · intro f hf a b
    exact abs_le.mpr
      ⟨by linarith [(hℱ_bdd fStar hfStar_mem a).1, (hℱ_bdd f hf a).2,
          (hℱ_bdd fStar hfStar_mem b).2, (hℱ_bdd f hf b).1],
       by linarith [(hℱ_bdd fStar hfStar_mem a).2, (hℱ_bdd f hf a).1,
          (hℱ_bdd fStar hfStar_mem b).1, (hℱ_bdd f hf b).2]⟩
  · intro f hf
    exact Integrable.of_bound (hmeas_ℱ f hf).aestronglyMeasurable B_ℱ
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hℱ_bdd f hf x).1]; exact (hℱ_bdd f hf x).2)

/-- Theorem `thm:width_known_mean` (`Density_ratio_3.tex:100-118`, `Appendix.tex:8-69`) for general
signed classes `|f| ≤ B_ℱ`, where the oscillation of `f* - f` is bounded by `4 * B_ℱ`. -/
theorem thm_width_known_mean_abs {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ wHat m₀ fStar : α → ℝ} {W W' B B_ℱ L δ t eps : ℝ}
    {m n_T : ℕ} {ℱ : Set (α → ℝ)}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas_ℱ : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ)
    (hfStar_mem : fStar ∈ ℱ) (hfStar_cov : ∀ᵐ z ∂P_T, resSq m₀ z ≤ fStar z.1)
    (hB_bound : ∀ᵐ z ∂P_S, resSq m₀ z - fStar z.1 ≤ B) (hB_nn : 0 ≤ B + δ) (hδ : 0 < δ)
    (hL_band : P_T.real {z : α × ℝ | fStar z.1 - δ ≤ resSq m₀ z ∧ resSq m₀ z ≤ fStar z.1} ≤
      L * δ)
    (hwHat_meas : Measurable wHat) (hwHat_bdd : ∀ x, |wHat x| ≤ W')
    (hm : 0 < m) (hn_T : 0 < n_T) (ht : 0 ≤ t)
    (heps : hingeToleranceLB L δ W W' B t (2 * m) (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) ≤ eps) :
    1 - 3 * Real.exp (-t) ≤
      ((Measure.pi fun _ : Fin m ↦ P_S).prod (Measure.pi fun _ : Fin n_T ↦ P_T.map Prod.fst)).real
        {p : (Fin m → α × ℝ) × (Fin n_T → α) |
          ∀ fHat : α → ℝ, IsAlg1Step1Minimizer m₀ wHat δ eps ℱ p.1 p.2 fHat →
            ∫ z, fHat z.1 ∂P_T ≤ ∫ z, fStar z.1 ∂P_T +
              2 * paperRademacher n_T (P_T.map Prod.fst) ((fun f x ↦ f x - fStar x) '' ℱ) +
              4 * B_ℱ * √(t / (2 * (n_T : ℝ)))} := by
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  have : IsProbabilityMeasure (P_T.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure P_T
  have hBℱ_nn : 0 ≤ B_ℱ := (abs_nonneg _).trans (hℱ_bdd fStar hfStar_mem z₀.1)
  refine thm_width_known_mean_core hshift hm₀ hsep hmeas_ℱ hfStar_mem hfStar_cov hB_bound hB_nn
    hδ hL_band hwHat_meas hwHat_bdd hm hn_T ht heps
    (C_rad := 2 * B_ℱ) (B_osc := 4 * B_ℱ) ?_ (by positivity) ?_ ?_
  · intro f hf x
    linarith [abs_sub (fStar x) (f x), hℱ_bdd fStar hfStar_mem x, hℱ_bdd f hf x]
  · intro f hf a b
    have ha : |fStar a - f a| ≤ 2 * B_ℱ := by
      linarith [abs_sub (fStar a) (f a), hℱ_bdd fStar hfStar_mem a, hℱ_bdd f hf a]
    have hb : |fStar b - f b| ≤ 2 * B_ℱ := by
      linarith [abs_sub (fStar b) (f b), hℱ_bdd fStar hfStar_mem b, hℱ_bdd f hf b]
    linarith [abs_sub (fStar a - f a) (fStar b - f b)]
  · intro f hf
    exact Integrable.of_bound (hmeas_ℱ f hf).aestronglyMeasurable B_ℱ
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (hℱ_bdd f hf x))

end WidthKnownMean

/-! ### 3. Probabilistic-Classification Density-Ratio Identity -/

section ProbabilisticClassification

/-- Under covariate shift with density ratio `w₀` and mixture weight `0 < ρ < 1`, the posterior
probability `η(x) = ρ * w₀(x) / (ρ * w₀(x) + (1 - ρ))` is the Radon–Nikodym density of the
`ρ`-weighted target covariate marginal with respect to the mixture covariate marginal
`(1 - ρ) • P_{X_S} + ρ • P_{X_T}`, takes values in `[0, 1)`, and recovers `w₀` via the Bayes-odds
identity `w₀(x) = ((1 - ρ) / ρ) * (η(x) / (1 - η(x)))`. -/
theorem probabilisticClassification_densityRatio_eq {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ : α → ℝ} {W ρ : ℝ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let μ_S : Measure α := P_S.map Prod.fst
    let μ_T : Measure α := P_T.map Prod.fst
    let μ_mix : Measure α := ENNReal.ofReal (1 - ρ) • μ_S + ENNReal.ofReal ρ • μ_T
    let η : α → ℝ := fun x ↦ ρ * w₀ x / (ρ * w₀ x + (1 - ρ))
    ENNReal.ofReal ρ • μ_T = μ_mix.withDensity (fun x ↦ ENNReal.ofReal (η x)) ∧
      (∀ x, 0 ≤ η x ∧ η x < 1) ∧
      (∀ x, w₀ x = (1 - ρ) / ρ * (η x / (1 - η x))) := by
  intro μ_S μ_T μ_mix η
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hw_meas : Measurable w₀ := hshift.measurable_densityRatio
  have hden_pos : ∀ x, 0 < ρ * w₀ x + (1 - ρ) := fun x ↦
    add_pos_of_nonneg_of_pos (mul_nonneg hρ0.le (hshift.densityRatio_nonneg x)) h1ρ
  have hη_bounds : ∀ x, 0 ≤ η x ∧ η x < 1 := fun x ↦
    ⟨div_nonneg (mul_nonneg hρ0.le (hshift.densityRatio_nonneg x)) (hden_pos x).le,
      (div_lt_one (hden_pos x)).mpr (by linarith)⟩
  have hodds : ∀ x, w₀ x = (1 - ρ) / ρ * (η x / (1 - η x)) := fun x ↦ by
    have hd : ρ * w₀ x + (1 - ρ) ≠ 0 := (hden_pos x).ne'
    have hρ_ne : ρ ≠ 0 := hρ0.ne'
    have h1ρ_ne : 1 - ρ ≠ 0 := h1ρ.ne'
    have h1η : 1 - η x = (1 - ρ) / (ρ * w₀ x + (1 - ρ)) := by
      dsimp only [η]; rw [one_sub_div hd]; ring
    have hd' : w₀ x * ρ + (1 - ρ) ≠ 0 := mul_comm ρ (w₀ x) ▸ hd
    rw [h1η]; dsimp only [η]; field_simp
  refine ⟨?_, hη_bounds, hodds⟩
  let g : α → ℝ := fun x ↦ (1 - ρ) + ρ * w₀ x
  have hg_meas : Measurable g := measurable_const.add (hw_meas.const_mul ρ)
  have hη_meas : Measurable η :=
    (hw_meas.const_mul ρ).div ((hw_meas.const_mul ρ).add measurable_const)
  have hρT : ENNReal.ofReal ρ • μ_T = μ_S.withDensity (fun x ↦ ENNReal.ofReal (ρ * w₀ x)) := by
    dsimp only [μ_T, μ_S]
    rw [hshift.map_fst_target_eq, ← withDensity_smul (ENNReal.ofReal ρ) hw_meas.ennreal_ofReal]
    congr 1; funext x
    exact (ENNReal.ofReal_mul hρ0.le).symm
  have hmix : μ_mix = μ_S.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    dsimp only [μ_mix]
    rw [hρT, ← withDensity_const (μ := μ_S) (ENNReal.ofReal (1 - ρ)),
      ← withDensity_add_left measurable_const]
    congr 1; funext x
    exact (ENNReal.ofReal_add h1ρ.le (mul_nonneg hρ0.le (hshift.densityRatio_nonneg x))).symm
  rw [hρT, hmix, ← withDensity_mul μ_S hg_meas.ennreal_ofReal hη_meas.ennreal_ofReal]
  congr 1; funext x
  have hg_nn : 0 ≤ g x := by
    dsimp only [g]; linarith [mul_nonneg hρ0.le (hshift.densityRatio_nonneg x)]
  have hmul_eq : g x * η x = ρ * w₀ x := by
    dsimp only [g, η]
    have hd : ρ * w₀ x + (1 - ρ) ≠ 0 := (hden_pos x).ne'
    rw [add_comm (1 - ρ) (ρ * w₀ x), mul_div_cancel₀ _ hd]
  change ENNReal.ofReal (ρ * w₀ x) = ENNReal.ofReal (g x) * ENNReal.ofReal (η x)
  rw [← ENNReal.ofReal_mul hg_nn, hmul_eq]

end ProbabilisticClassification

end

end Papers.arxiv_2405_10302
