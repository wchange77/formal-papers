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

public import Papers.arxiv_2405_10302.DensityRatioWidth

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2405_10302.ShrinkageAndChernoff

/-!
# Section 2 (Part II): Shrinkage Level (`lem:shrinkage`) and Target Coverage (`thm:PI_coverage`)

Formalization of the Step 2 shrinkage lemma and coverage theorem (`Density_ratio_3.tex:124-142`,
`Appendix.tex:76-318`) from Ge, Mukherjee, and Fan (`arXiv:2405.10302v1`), *Optimal Aggregation of
Prediction Intervals under Unsupervised Domain Shift*:

- **Lemma `lem:shrinkage`** (`Density_ratio_3.tex:124-131`, `Appendix.tex:76-205`):
  `alg1ShrinkageLevel_le_one_of_empRisk_le`, `alg1_step1_hinge_target_bound` (via coordinatewise
  contraction with constant `W / δ` on clamped hinge loss and `P_S`-a.s. residual margins),
  `target_miscov_le_integral_hingeLoss`, `lem_shrinkage_finite_sample`,
  `lem_shrinkage_joint_of_ae_feasible` (`1 - 4 exp(-t)`), `lem_shrinkage_joint` (`1 - 6 exp(-t)`
  from oracle `fStar` feasibility and conditional Step 1 selector feasibility), and
  `lem_shrinkage_tendsto_one`.
- **Theorem `thm:PI_coverage`** (`Density_ratio_3.tex:134-142`, `Appendix.tex:265-317`):
  `thm_PI_coverage_cond`, `thm_PI_coverage_joint`, and `thm_PI_coverage_predInterval`.

## Main declarations

- `Papers.«arxiv-2405.10302».alg1ShrinkageLevel_le_one_of_empRisk_le`,
  `Papers.«arxiv-2405.10302».alg1_step1_hinge_target_bound`,
  `Papers.«arxiv-2405.10302».target_miscov_le_integral_hingeLoss`,
  `Papers.«arxiv-2405.10302».lem_shrinkage_finite_sample`,
  `Papers.«arxiv-2405.10302».lem_shrinkage_joint_of_ae_feasible`,
  `Papers.«arxiv-2405.10302».lem_shrinkage_joint`,
  `Papers.«arxiv-2405.10302».lem_shrinkage_tendsto_one`.
- `Papers.«arxiv-2405.10302».thm_PI_coverage_cond`,
  `Papers.«arxiv-2405.10302».thm_PI_coverage_joint`,
  `Papers.«arxiv-2405.10302».thm_PI_coverage_predInterval`.

## Source correspondence

- `Density_ratio_3.tex:124-131`, `Appendix.tex:76-205`: Lemma `\label{lem:shrinkage}` (proved via
  scalar coordinatewise contraction with constant `W / δ` without requiring a fourth-moment bound).
- `Density_ratio_3.tex:134-142`, `Appendix.tex:265-318`: Theorem `\label{thm:PI_coverage}`.

Theorem 2 (`thm_PI_coverage_cond`, `thm_PI_coverage_joint`, `thm_PI_coverage_predInterval`)
incorporates conditional atomlessness of `(Y - m₀(X))^2 | X`, the `W' / (n_S / 2)` empirical
step size, and the half-sample Hoeffding exponent `√(t / n_S)`; see
`README.md ## Formalization Notes`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_10302

public section

/-! ### 0. Coverage-Side Helpers -/

section CoverageHelpers

private lemma measurable_abs_densityRatio_sub {α : Type*} [MeasurableSpace α]
    {w₀ wHat : α → ℝ} (hw₀ : Measurable w₀) (hwHat : Measurable wHat) :
    Measurable (fun z : α × ℝ ↦ |wHat z.1 - w₀ z.1|) :=
  continuous_abs.measurable.comp ((hwHat.comp measurable_fst).sub (hw₀.comp measurable_fst))

private lemma prob_compl_union_two_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {p : ℝ} (hAp : μ.real A ≤ p) (hBp : μ.real B ≤ p) :
    1 - 2 * p ≤ μ.real (A ∪ B)ᶜ := by
  rw [measureReal_compl (hA.union hB), probReal_univ]
  linarith [measureReal_union_le (μ := μ) A B]

private lemma prob_compl_union_null_two_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N A B : Set Ω} (hN : MeasurableSet N) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hN0 : μ.real N = 0) {p : ℝ} (hAp : μ.real A ≤ p) (hBp : μ.real B ≤ p) :
    1 - 2 * p ≤ μ.real (N ∪ (A ∪ B))ᶜ := by
  rw [measureReal_compl (hN.union (hA.union hB)), probReal_univ]
  linarith [measureReal_union_le (μ := μ) N (A ∪ B), measureReal_union_le (μ := μ) A B]

private lemma measurable_empiricalSupDiscrepancy_of_sep {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] (P : Measure α) [IsProbabilityMeasure P] {𝒢 : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {C : ℝ} (hbdd : ∀ g ∈ 𝒢, ∀ x, |g x| ≤ C) :
    Measurable (empiricalSupDiscrepancy (κ := κ) P 𝒢) := by
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
  rw [show empiricalSupDiscrepancy (κ := κ) P 𝒢 = empiricalSupDiscrepancy P 𝒢₀ from
    funext fun d ↦ empiricalSupDiscrepancy_eq_of_pointwiseDense P hsub hmeas hbdd hlim d]
  exact measurable_empiricalSupDiscrepancy P hcnt fun g hg ↦ hmeas g (hsub hg)

private lemma integral_ite_lt_resSq_eq_target {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ m₀ c : α → ℝ} {W : ℝ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀) (hc : Measurable c) :
    ∫ z, (if c z.1 < resSq m₀ z then w₀ z.1 else 0) ∂P_S =
      P_T.real {z : α × ℝ | c z.1 < resSq m₀ z} := by
  let E : Set (α × ℝ) := {z : α × ℝ | c z.1 < resSq m₀ z}
  have hE_meas : MeasurableSet E := measurableSet_lt (hc.comp measurable_fst) (measurable_resSq hm₀)
  have heq : (fun z : α × ℝ ↦ if c z.1 < resSq m₀ z then w₀ z.1 else 0) =
      fun z ↦ w₀ z.1 * E.indicator (fun _ ↦ (1 : ℝ)) z := funext fun z ↦ by
    by_cases hz : z ∈ E
    · have hz' : c z.1 < resSq m₀ z := hz; simp [hz, hz']
    · have hz' : ¬ c z.1 < resSq m₀ z := hz; simp [hz, hz']
  rw [heq, ← hshift.measureReal_target_eq_integral_source hE_meas]

end CoverageHelpers

/-! ### 1. Lemma `lem:shrinkage`: Step 1 Hinge Target Bound and `λ̂(α) ≤ 1` -/

section ShrinkageLemma

/-- If the Step 2 empirical weighted miscoverage at `λ = 1` is at most `α_cov`, then
`alg1ShrinkageLevel ≤ 1`. -/
theorem alg1ShrinkageLevel_le_one_of_empRisk_le {α κ : Type*} [Fintype κ]
    {m₀ wHat fInit : α → ℝ} {α_cov : ℝ} {dS2 : κ → α × ℝ}
    (hle : empiricalExpectation dS2
      (fun z ↦ if fInit z.1 < resSq m₀ z then wHat z.1 else 0) ≤ α_cov) :
    alg1ShrinkageLevel m₀ wHat α_cov fInit dS2 ≤ 1 := by
  rw [alg1ShrinkageLevel_def]
  exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨zero_le_one, by simpa only [one_mul] using hle⟩

private lemma hasCountablePointwiseDense_clampedHinge_neg {α : Type*} {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (m₀ w₀ : α → ℝ) (B δ : ℝ) :
    HasCountablePointwiseDense
      ((fun f (z : α × ℝ) ↦
        -(w₀ z.1 * min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - f z.1)))) '' ℱ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  let Φ : (α → ℝ) → (α × ℝ → ℝ) := fun f z ↦
    -(w₀ z.1 * min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - f z.1)))
  refine ⟨Φ '' ℱ₀, image_mono hsub, hcnt.image Φ, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu, huf⟩ := hlim f hf
  refine ⟨fun k ↦ Φ (u k), fun k ↦ mem_image_of_mem Φ (hu k), fun z ↦ ?_⟩
  have hcont_h : Continuous (hingeLoss δ) := by
    have heq : hingeLoss δ = fun t : ℝ ↦ max 0 (t / δ + 1) := funext fun t ↦ hingeLoss_def δ t
    rw [heq]; exact continuous_const.max ((continuous_id.div_const δ).add continuous_const)
  have hcont_z : Continuous (fun r : ℝ ↦
      -(w₀ z.1 * min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - r)))) :=
    (continuous_const.mul (continuous_const.min
      (hcont_h.comp (continuous_const.sub continuous_id)))).neg
  exact hcont_z.continuousAt.tendsto.comp (huf z.1)

private lemma alg1_step1_hinge_target_exists_bad {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ wHat m₀ : α → ℝ} {W W' B B_ℱ δ t eps : ℝ} {m : ℕ}
    {ℱ : Set (α → ℝ)}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas_ℱ : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ)
    (hB_bound : ∀ᵐ z ∂P_S, ∀ f ∈ ℱ, resSq m₀ z - f z.1 ≤ B) (hB_nn : 0 ≤ B + δ) (hδ : 0 < δ)
    (hwHat_meas : Measurable wHat) (hwHat_bdd : ∀ x, |wHat x| ≤ W')
    (hm : 0 < m) (ht : 0 ≤ t) :
    ∃ Bad : Set (Fin m → α × ℝ),
      (Measure.pi fun _ : Fin m ↦ P_S).real Bad ≤ 2 * Real.exp (-t) ∧
      ∀ dS1 ∉ Bad, ∀ f ∈ ℱ, hingeEmpRisk m₀ wHat δ dS1 f ≤ eps →
        ∫ z, hingeLoss δ (resSq m₀ z - f z.1) ∂P_T ≤
          eps + ((B + δ) / δ) * ((∫ z, |wHat z.1 - w₀ z.1| ∂P_S) +
            (2 * W + W') * √(t / (2 * (m : ℝ)))) +
            2 * (W / δ) * paperRademacher m (P_S.map Prod.fst) ℱ := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hW_nn : 0 ≤ W := hshift.bound_nonneg
  have hcoeff_nn : 0 ≤ (B + δ) / δ := div_nonneg hB_nn hδ.le
  let Pn : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ P_S
  let ψ : (α × ℝ) → ℝ → ℝ := fun z u ↦
    -(w₀ z.1 * min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - u)))
  let 𝒢 : Set (α × ℝ → ℝ) := (fun f z ↦ ψ z (f z.1)) '' ℱ
  have h𝒢_sep : HasCountablePointwiseDense 𝒢 :=
    hasCountablePointwiseDense_clampedHinge_neg hsep m₀ w₀ B δ
  have h𝒢_meas : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨f, hf, rfl⟩
    exact ((hshift.measurable_densityRatio.comp measurable_fst).mul
      (measurable_const.min ((measurable_hingeLoss δ).comp
        ((measurable_resSq hm₀).sub ((hmeas_ℱ f hf).comp measurable_fst))))).neg
  let M_g : ℝ := W * ((B + δ) / δ)
  have hM_nn : 0 ≤ M_g := mul_nonneg hW_nn hcoeff_nn
  have hψ_range : ∀ f : α → ℝ, ∀ z : α × ℝ, ψ z (f z.1) ∈ Icc (-M_g) 0 := fun f z ↦ by
    have hmin_nn : 0 ≤ min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - f z.1)) :=
      le_min hcoeff_nn (hingeLoss_nonneg _ _)
    have hnn : 0 ≤ w₀ z.1 * min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - f z.1)) :=
      mul_nonneg (hshift.densityRatio_nonneg _) hmin_nn
    have hle : w₀ z.1 * min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - f z.1)) ≤ M_g :=
      mul_le_mul (hshift.densityRatio_le _) (min_le_left _ _) hmin_nn hW_nn
    exact ⟨by linarith, by linarith⟩
  have h𝒢_bdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ M_g := by
    rintro _ ⟨f, _, rfl⟩ z; exact abs_le.mpr ⟨(hψ_range f z).1, (hψ_range f z).2.trans hM_nn⟩
  have h𝒢_osc : ∀ g ∈ 𝒢, ∀ a b : α × ℝ, |g a - g b| ≤ M_g := by
    rintro _ ⟨f, _, rfl⟩ a b
    exact abs_le.mpr ⟨by linarith [(hψ_range f a).1, (hψ_range f b).2],
      by linarith [(hψ_range f a).2, (hψ_range f b).1]⟩
  have hψ_lip : ∀ z u v, |ψ z u - ψ z v| ≤ (W / δ) * |u - v| := fun z u v ↦ by
    dsimp only [ψ]
    rw [show -(w₀ z.1 * min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - u))) -
        -(w₀ z.1 * min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - v))) =
      w₀ z.1 * (min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - v)) -
        min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - u))) by ring,
      abs_mul, abs_of_nonneg (hshift.densityRatio_nonneg _)]
    have hmin :
        |min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - v)) -
          min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - u))| ≤
          |hingeLoss δ (resSq m₀ z - v) - hingeLoss δ (resSq m₀ z - u)| :=
      (abs_min_sub_min_le_max _ _ _ _).trans_eq (by simp)
    have h1 := abs_hingeLoss_sub_le hδ (resSq m₀ z - v) (resSq m₀ z - u)
    rw [show (resSq m₀ z - v) - (resSq m₀ z - u) = u - v by ring] at h1
    calc w₀ z.1 * |min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - v)) -
            min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - u))|
        ≤ w₀ z.1 * |hingeLoss δ (resSq m₀ z - v) - hingeLoss δ (resSq m₀ z - u)| :=
          mul_le_mul_of_nonneg_left hmin (hshift.densityRatio_nonneg _)
      _ ≤ W * (δ⁻¹ * |u - v|) := mul_le_mul (hshift.densityRatio_le _) h1 (abs_nonneg _) hW_nn
      _ = (W / δ) * |u - v| := by ring
  have hrad_le : populationRademacherComplexity (Fin m) P_S 𝒢 ≤
      (W / δ) * paperRademacher m (P_S.map Prod.fst) ℱ := by
    rw [paperRademacher_def]
    exact populationRademacherComplexity_comp_coord_lipschitz_le P_S m hsep hmeas_ℱ hℱ_bdd
      measurable_fst (fun f hf ↦ h𝒢_meas _ ⟨f, hf, rfl⟩) (fun f hf z ↦ h𝒢_bdd _ ⟨f, hf, rfl⟩ z)
      (div_nonneg hW_nn hδ.le) hψ_lip
  have hpac := measureReal_empiricalSupExcess_gt_two_mul_rad_add_le P_S hm h𝒢_sep h𝒢_meas h𝒢_bdd
    hM_nn h𝒢_osc ht
  have hhoeff := measureReal_abs_densityRatio_diff_gt_le_hoeffding hshift hwHat_meas hwHat_bdd
    hm ht
  have hae_B : ∀ᵐ dS1 ∂Pn, ∀ i : Fin m, ∀ f ∈ ℱ, resSq m₀ (dS1 i) - f (dS1 i).1 ≤ B :=
    ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin m ↦ P_S) i).map_eq.symm ▸ hB_bound)
  let Bad₀ : Set (Fin m → α × ℝ) :=
    {dS1 | ¬ ∀ i : Fin m, ∀ f ∈ ℱ, resSq m₀ (dS1 i) - f (dS1 i).1 ≤ B}
  have hBad₀_real : Pn.real Bad₀ = 0 := by
    rw [measureReal_def, ae_iff.mp hae_B, ENNReal.toReal_zero]
  let Bad₁ : Set (Fin m → α × ℝ) :=
    {dS1 | 2 * populationRademacherComplexity (Fin m) P_S 𝒢 + M_g * √(t / (2 * (m : ℝ))) <
      empiricalSupExcess P_S 𝒢 dS1}
  let Bad₂ : Set (Fin m → α × ℝ) :=
    {dS1 | (W + W') * √(t / (2 * (m : ℝ))) <
      empiricalExpectation dS1 (fun z ↦ |wHat z.1 - w₀ z.1|) - ∫ z, |wHat z.1 - w₀ z.1| ∂P_S}
  refine ⟨Bad₀ ∪ (Bad₁ ∪ Bad₂), ?_, ?_⟩
  · have h12 : Pn.real (Bad₁ ∪ Bad₂) ≤ 2 * Real.exp (-t) :=
      (measureReal_union_le (μ := Pn) Bad₁ Bad₂).trans (by linarith [hpac, hhoeff])
    exact ((measureReal_union_le (μ := Pn) Bad₀ (Bad₁ ∪ Bad₂)).trans_eq
      (by simp [hBad₀_real])).trans h12
  · intro dS1 hdS1 f hf hfe
    simp only [mem_union, not_or] at hdS1
    obtain ⟨h0, h1, h2⟩ := hdS1
    have h0' : ∀ i : Fin m, ∀ g ∈ ℱ, resSq m₀ (dS1 i) - g (dS1 i).1 ≤ B := by
      simpa only [Bad₀, mem_ofPred_eq, not_not] using h0
    have h1' : empiricalSupExcess P_S 𝒢 dS1 ≤
        2 * populationRademacherComplexity (Fin m) P_S 𝒢 + M_g * √(t / (2 * (m : ℝ))) :=
      not_lt.mp h1
    have h2' : empiricalExpectation dS1 (fun z ↦ |wHat z.1 - w₀ z.1|) ≤
        (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (W + W') * √(t / (2 * (m : ℝ))) := by
      simp only [Bad₂, mem_ofPred_eq, not_lt] at h2; linarith
    have hint_g : ∀ g ∈ 𝒢, Integrable g P_S := fun g hg ↦
      Integrable.of_bound (h𝒢_meas g hg).aestronglyMeasurable M_g
        (ae_of_all P_S fun z ↦ (Real.norm_eq_abs _).trans_le (h𝒢_bdd g hg z))
    have hg_le := (le_empiricalSupExcess
      (bddAbove_empiricalSupExcess_of_osc P_S hint_g h𝒢_osc dS1)
      (⟨f, hf, rfl⟩ : (fun z ↦ ψ z (f z.1)) ∈ 𝒢)).trans h1'
    have hemp_eq : empiricalExpectation dS1 (fun z ↦ ψ z (f z.1)) =
        -empiricalExpectation dS1 (fun z ↦ w₀ z.1 * hingeLoss δ (resSq m₀ z - f z.1)) := by
      rw [show (fun z ↦ ψ z (f z.1)) =
          fun z ↦ -(w₀ z.1 * min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - f z.1))) from rfl,
        empiricalExpectation_neg, empiricalExpectation_def, empiricalExpectation_def]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [min_eq_right (hingeLoss_le_div_of_le hδ hB_nn (h0' i f hf))]
    have hint_eq : ∫ z, ψ z (f z.1) ∂P_S =
        -∫ z, w₀ z.1 * hingeLoss δ (resSq m₀ z - f z.1) ∂P_S := by
      rw [show (fun z ↦ ψ z (f z.1)) =
          fun z ↦ -(w₀ z.1 * min ((B + δ) / δ) (hingeLoss δ (resSq m₀ z - f z.1))) from rfl,
        integral_neg]
      congr 1
      refine integral_congr_ae (hB_bound.mono fun z hz ↦ ?_)
      dsimp only
      rw [min_eq_right (hingeLoss_le_div_of_le hδ hB_nn (hz f hf))]
    rw [hemp_eq, hint_eq] at hg_le
    have hdiff_step : empiricalExpectation dS1
        (fun z ↦ (w₀ z.1 - wHat z.1) * hingeLoss δ (resSq m₀ z - f z.1)) ≤
          ((B + δ) / δ) * empiricalExpectation dS1 (fun z ↦ |wHat z.1 - w₀ z.1|) := by
      simpa only [abs_sub_comm] using
        emp_abs_mul_hingeLoss_le (u := w₀) (v := wHat) hδ hB_nn dS1 fun i ↦ h0' i f hf
    have hdecomp : empiricalExpectation dS1 (fun z ↦ w₀ z.1 * hingeLoss δ (resSq m₀ z - f z.1)) =
        hingeEmpRisk m₀ wHat δ dS1 f +
          empiricalExpectation dS1
            (fun z ↦ (w₀ z.1 - wHat z.1) * hingeLoss δ (resSq m₀ z - f z.1)) := by
      rw [hingeEmpRisk_def, ← empiricalExpectation_add]; exact congrArg _ (funext fun _ ↦ by ring)
    rw [hshift.integral_target_eq_integral_source_mul]
    have hmul2 := mul_le_mul_of_nonneg_left h2' hcoeff_nn
    have hrad2 := mul_le_mul_of_nonneg_left hrad_le zero_le_two
    have halg : M_g * √(t / (2 * (m : ℝ))) +
        ((B + δ) / δ) * ((∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (W + W') * √(t / (2 * (m : ℝ)))) =
        ((B + δ) / δ) * ((∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ)))) :=
      by dsimp only [M_g]; ring
    have hrad2' : 2 * ((W / δ) * paperRademacher m (P_S.map Prod.fst) ℱ) =
        2 * (W / δ) * paperRademacher m (P_S.map Prod.fst) ℱ := by ring
    linarith [hfe, hdecomp, hdiff_step, hmul2, hg_le, hrad2, hrad2', halg]

/-- Step 1 of Lemma `lem:shrinkage` (`Appendix.tex:84-173`): with probability at least
`1 - 2 exp(-t)` over `dS1 : Fin m → α × ℝ`, every Step 1 feasible `f ∈ ℱ` satisfies a uniform
upper bound on `∫ hingeLoss δ (resSq m₀ z - f z.1) ∂P_T`, proved cleanly via coordinatewise
Ledoux–Talagrand contraction with Lipschitz constant `W / δ`. -/
theorem alg1_step1_hinge_target_bound {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ wHat m₀ : α → ℝ} {W W' B B_ℱ δ t eps : ℝ} {m : ℕ}
    {ℱ : Set (α → ℝ)}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas_ℱ : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ)
    (hB_bound : ∀ᵐ z ∂P_S, ∀ f ∈ ℱ, resSq m₀ z - f z.1 ≤ B) (hB_nn : 0 ≤ B + δ) (hδ : 0 < δ)
    (hwHat_meas : Measurable wHat) (hwHat_bdd : ∀ x, |wHat x| ≤ W')
    (hm : 0 < m) (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS1 : Fin m → α × ℝ | ∀ f ∈ ℱ, hingeEmpRisk m₀ wHat δ dS1 f ≤ eps →
          ∫ z, hingeLoss δ (resSq m₀ z - f z.1) ∂P_T ≤
            eps + ((B + δ) / δ) * ((∫ z, |wHat z.1 - w₀ z.1| ∂P_S) +
              (2 * W + W') * √(t / (2 * (m : ℝ)))) +
              2 * (W / δ) * paperRademacher m (P_S.map Prod.fst) ℱ} := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  let Pn : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ P_S
  obtain ⟨Bad, hBad_le, hBad_good⟩ := alg1_step1_hinge_target_exists_bad (eps := eps) hshift hm₀
    hsep hmeas_ℱ hℱ_bdd hB_bound hB_nn hδ hwHat_meas hwHat_bdd hm ht
  let Good : Set (Fin m → α × ℝ) :=
    {dS1 | ∀ f ∈ ℱ, hingeEmpRisk m₀ wHat δ dS1 f ≤ eps →
      ∫ z, hingeLoss δ (resSq m₀ z - f z.1) ∂P_T ≤
        eps + ((B + δ) / δ) * ((∫ z, |wHat z.1 - w₀ z.1| ∂P_S) +
          (2 * W + W') * √(t / (2 * (m : ℝ)))) +
          2 * (W / δ) * paperRademacher m (P_S.map Prod.fst) ℱ}
  have huniv : univ ⊆ Good ∪ Bad := fun dS1 _ ↦ by
    by_cases hbad : dS1 ∈ Bad
    · exact Or.inr hbad
    · exact Or.inl (hBad_good dS1 hbad)
  have h1 : 1 ≤ Pn.real Good + Pn.real Bad :=
    (probReal_univ (μ := Pn)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le (μ := Pn) _ _))
  linarith

/-- Target miscoverage is bounded by the target expected hinge loss for any `δ > 0`. -/
theorem target_miscov_le_integral_hingeLoss {α : Type*} [MeasurableSpace α]
    {P_T : Measure (α × ℝ)} [IsProbabilityMeasure P_T] {m₀ f : α → ℝ} {B δ : ℝ}
    (hm₀ : Measurable m₀) (hf : Measurable f)
    (hB_bound : ∀ᵐ z ∂P_T, resSq m₀ z - f z.1 ≤ B) (hB_nn : 0 ≤ B + δ) (hδ : 0 < δ) :
    P_T.real {z : α × ℝ | f z.1 < resSq m₀ z} ≤ ∫ z, hingeLoss δ (resSq m₀ z - f z.1) ∂P_T := by
  let E : Set (α × ℝ) := {z : α × ℝ | f z.1 < resSq m₀ z}
  have hE_meas : MeasurableSet E := measurableSet_lt (hf.comp measurable_fst) (measurable_resSq hm₀)
  rw [← integral_indicator_one hE_meas]
  have hmeas_h : Measurable (fun z : α × ℝ ↦ hingeLoss δ (resSq m₀ z - f z.1)) :=
    (measurable_hingeLoss δ).comp ((measurable_resSq hm₀).sub (hf.comp measurable_fst))
  have hint_h : Integrable (fun z ↦ hingeLoss δ (resSq m₀ z - f z.1)) P_T :=
    Integrable.of_bound hmeas_h.aestronglyMeasurable ((B + δ) / δ)
      (hB_bound.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (hingeLoss_nonneg _ _)]
        exact hingeLoss_le_div_of_le hδ hB_nn hz)
  refine integral_mono_ae ((integrable_const (1 : ℝ)).indicator hE_meas) hint_h
    (ae_of_all P_T fun z ↦ ?_)
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz]
    simpa [sub_pos.mpr hz] using indicator_pos_le_hingeLoss hδ (resSq m₀ z - f z.1)
  · rw [Set.indicator_of_notMem hz]; exact hingeLoss_nonneg _ _

/-- Step 2 of Lemma `lem:shrinkage` (`Appendix.tex:175-198`): for any fixed measurable `fInit` with
expected target hinge loss at most `τ` (and `resSq m₀ - fInit ∘ fst ≤ B` `P_S`-a.s.), with
probability at least `1 - 2 exp(-t)` over `dS2 : Fin m → α × ℝ`, the Step 2 weighted empirical
miscoverage at `λ = 1` is at most `τ + E_S[|wHat - w₀|] + (2 W + W') √(t / (2 m))`. -/
theorem lem_shrinkage_finite_sample {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ wHat m₀ fInit : α → ℝ} {W W' B δ t τ : ℝ} {m : ℕ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀) (hfInit : Measurable fInit)
    (hB_bound : ∀ᵐ z ∂P_S, resSq m₀ z - fInit z.1 ≤ B) (hB_nn : 0 ≤ B + δ) (hδ : 0 < δ)
    (hτ : ∫ z, hingeLoss δ (resSq m₀ z - fInit z.1) ∂P_T ≤ τ)
    (hwHat_meas : Measurable wHat) (hwHat_bdd : ∀ x, |wHat x| ≤ W')
    (hm : 0 < m) (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS2 : Fin m → α × ℝ |
          empiricalExpectation dS2 (fun z ↦ if fInit z.1 < resSq m₀ z then wHat z.1 else 0) ≤
            τ + (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ)))} := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  have hW_nn : 0 ≤ W := hshift.bound_nonneg
  have hB_T : ∀ᵐ z ∂P_T, resSq m₀ z - fInit z.1 ≤ B := by
    rw [hshift.target_eq_withDensity, ae_iff]
    exact withDensity_absolutelyContinuous _ _ (ae_iff.mp hB_bound)
  let g₁ : α × ℝ → ℝ := fun z ↦ if fInit z.1 < resSq m₀ z then w₀ z.1 else 0
  have hg₁_meas : Measurable g₁ := Measurable.ite
    (measurableSet_lt (hfInit.comp measurable_fst) (measurable_resSq hm₀))
    (hshift.measurable_densityRatio.comp measurable_fst) measurable_const
  have hg₁_bdd : ∀ᵐ z ∂P_S, g₁ z ∈ Icc (0 : ℝ) W := ae_of_all P_S fun z ↦ by
    dsimp only [g₁]
    split_ifs
    · exact ⟨hshift.densityRatio_nonneg _, hshift.densityRatio_le _⟩
    · exact ⟨le_rfl, hW_nn⟩
  have hg₁_int : ∫ z, g₁ z ∂P_S = P_T.real {z : α × ℝ | fInit z.1 < resSq m₀ z} :=
    integral_ite_lt_resSq_eq_target hshift hm₀ hfInit
  have hmiscov_le : P_T.real {z : α × ℝ | fInit z.1 < resSq m₀ z} ≤ τ :=
    (target_miscov_le_integral_hingeLoss hm₀ hfInit hB_T hB_nn hδ).trans hτ
  have hhoeff1 := measureReal_empiricalExpectation_sub_integral_gt_le_hoeffding hm hg₁_meas hW_nn
    hg₁_bdd ht
  have hhoeff2 := measureReal_abs_densityRatio_diff_gt_le_hoeffding hshift hwHat_meas hwHat_bdd
    hm ht
  let Bad₁ : Set (Fin m → α × ℝ) :=
    {dS2 | (W - 0) * √(t / (2 * (m : ℝ))) < empiricalExpectation dS2 g₁ - ∫ z, g₁ z ∂P_S}
  let Bad₂ : Set (Fin m → α × ℝ) :=
    {dS2 | (W + W') * √(t / (2 * (m : ℝ))) <
      empiricalExpectation dS2 (fun z ↦ |wHat z.1 - w₀ z.1|) - ∫ z, |wHat z.1 - w₀ z.1| ∂P_S}
  have hBad₁_meas : MeasurableSet Bad₁ :=
    measurableSet_lt measurable_const
      ((measurable_empiricalExpectation hg₁_meas).sub measurable_const)
  have hBad₂_meas : MeasurableSet Bad₂ := measurableSet_lt measurable_const
    ((measurable_empiricalExpectation
      (measurable_abs_densityRatio_sub hshift.measurable_densityRatio hwHat_meas)).sub
      measurable_const)
  have hsub : (Bad₁ ∪ Bad₂)ᶜ ⊆
      {dS2 : Fin m → α × ℝ |
        empiricalExpectation dS2 (fun z ↦ if fInit z.1 < resSq m₀ z then wHat z.1 else 0) ≤
          τ + (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ)))} := by
    intro dS2 hdS2
    simp only [mem_compl_iff, mem_union, not_or] at hdS2
    obtain ⟨h1, h2⟩ := hdS2
    have h1' : empiricalExpectation dS2 g₁ ≤
        P_T.real {z : α × ℝ | fInit z.1 < resSq m₀ z} + W * √(t / (2 * (m : ℝ))) := by
      simp only [Bad₁, mem_ofPred_eq, sub_zero, not_lt] at h1; linarith [hg₁_int]
    have h2' : empiricalExpectation dS2 (fun z ↦ |wHat z.1 - w₀ z.1|) ≤
        (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (W + W') * √(t / (2 * (m : ℝ))) := by
      simp only [Bad₂, mem_ofPred_eq, not_lt] at h2; linarith
    have hpt : empiricalExpectation dS2 (fun z ↦ if fInit z.1 < resSq m₀ z then wHat z.1 else 0) ≤
        empiricalExpectation dS2 g₁ + empiricalExpectation dS2 (fun z ↦ |wHat z.1 - w₀ z.1|) := by
      rw [← empiricalExpectation_add]; refine empiricalExpectation_mono fun i ↦ ?_; dsimp only [g₁]
      split_ifs
      · linarith [le_abs_self (wHat (dS2 i).1 - w₀ (dS2 i).1)]
      · linarith [abs_nonneg (wHat (dS2 i).1 - w₀ (dS2 i).1)]
    have halg : W * √(t / (2 * (m : ℝ))) + (W + W') * √(t / (2 * (m : ℝ))) =
        (2 * W + W') * √(t / (2 * (m : ℝ))) := by ring
    change empiricalExpectation dS2 (fun z ↦ if fInit z.1 < resSq m₀ z then wHat z.1 else 0) ≤ _
    linarith [hpt, h1', h2', hmiscov_le, halg]
  exact (prob_compl_union_two_ge hBad₁_meas hBad₂_meas hhoeff1 hhoeff2).trans
    (measureReal_mono hsub)

private lemma lem_shrinkage_joint_of_prob_E1 {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ wHat m₀ : α → ℝ} {W W' B δ t τ α_cov c₁ : ℝ} {m : ℕ}
    {ℱ : Set (α → ℝ)} {fInit : (Fin m → α × ℝ) → α → ℝ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀)
    (hmeas_ℱ : ∀ f ∈ ℱ, Measurable f)
    (hB_bound : ∀ᵐ z ∂P_S, ∀ f ∈ ℱ, resSq m₀ z - f z.1 ≤ B) (hB_nn : 0 ≤ B + δ) (hδ : 0 < δ)
    (hwHat_meas : Measurable wHat) (hwHat_bdd : ∀ x, |wHat x| ≤ W')
    (hfInit_meas : Measurable (Function.uncurry fInit))
    (hfInit_mem : ∀ dS1, fInit dS1 ∈ ℱ)
    (hm : 0 < m) (ht : 0 ≤ t)
    (hE₁_compl : (Measure.pi fun _ : Fin m ↦ P_S).real
      {dS1 : Fin m → α × ℝ | ∫ z, hingeLoss δ (resSq m₀ z - fInit dS1 z.1) ∂P_T ≤ τ}ᶜ ≤
        c₁ * Real.exp (-t))
    (hα_ge : τ + (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ))) ≤ α_cov) :
    let P_split : Measure ((Fin m → α × ℝ) × (Fin m → α × ℝ)) :=
      (Measure.pi fun _ : Fin m ↦ P_S).prod (Measure.pi fun _ : Fin m ↦ P_S)
    1 - (c₁ + 2) * Real.exp (-t) ≤
      P_split.real {p : (Fin m → α × ℝ) × (Fin m → α × ℝ) |
        empiricalExpectation p.2
          (fun z ↦ if fInit p.1 z.1 < resSq m₀ z then wHat z.1 else 0) ≤ α_cov ∧
          alg1ShrinkageLevel m₀ wHat α_cov (fInit p.1) p.2 ≤ 1} := by
  intro P_split
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  let PS_m : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ P_S
  let τ_tilde : ℝ := τ + (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ)))
  let E₁ : Set (Fin m → α × ℝ) := {dS1 | ∫ z, hingeLoss δ (resSq m₀ z - fInit dS1 z.1) ∂P_T ≤ τ}
  have hE₁_meas : MeasurableSet E₁ := by
    let Φ : (Fin m → α × ℝ) → (α × ℝ) → ℝ :=
      fun dS1 z ↦ hingeLoss δ (resSq m₀ z - fInit dS1 z.1)
    have hjoint : Measurable (Function.uncurry Φ) :=
      (measurable_hingeLoss δ).comp
        (((measurable_resSq hm₀).comp measurable_snd).sub
          (hfInit_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
    exact (StronglyMeasurable.integral_prod_right (f := Φ) hjoint.stronglyMeasurable).measurable
      measurableSet_Iic
  let E₂ : Set ((Fin m → α × ℝ) × (Fin m → α × ℝ)) :=
    {p | empiricalExpectation p.2
      (fun z ↦ if fInit p.1 z.1 < resSq m₀ z then wHat z.1 else 0) ≤ τ_tilde}
  have hE₂_meas : MeasurableSet E₂ := by
    have hmeas_emp : Measurable (fun p : (Fin m → α × ℝ) × (Fin m → α × ℝ) ↦
        empiricalExpectation p.2
          (fun z ↦ if fInit p.1 z.1 < resSq m₀ z then wHat z.1 else 0)) := by
      simp_rw [empiricalExpectation_def]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      exact Measurable.ite
        (measurableSet_lt
          (hfInit_meas.comp (measurable_fst.prodMk
            (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd))))
          ((measurable_resSq hm₀).comp ((measurable_pi_apply i).comp measurable_snd)))
        (hwHat_meas.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))
        measurable_const
    exact hmeas_emp measurableSet_Iic
  let E_good : Set ((Fin m → α × ℝ) × (Fin m → α × ℝ)) := (E₁ ×ˢ univ) ∩ E₂
  have hE_good_meas : MeasurableSet E_good := (hE₁_meas.prod MeasurableSet.univ).inter hE₂_meas
  have hsub_target : E_good ⊆ {p : (Fin m → α × ℝ) × (Fin m → α × ℝ) |
      empiricalExpectation p.2
        (fun z ↦ if fInit p.1 z.1 < resSq m₀ z then wHat z.1 else 0) ≤ α_cov ∧
        alg1ShrinkageLevel m₀ wHat α_cov (fInit p.1) p.2 ≤ 1} := by
    rintro ⟨dS1, dS2⟩ ⟨_, h2⟩
    have hle : empiricalExpectation dS2
        (fun z ↦ if fInit dS1 z.1 < resSq m₀ z then wHat z.1 else 0) ≤ α_cov := h2.trans hα_ge
    exact ⟨hle, alg1ShrinkageLevel_le_one_of_empRisk_le hle⟩
  have hcompl_le : P_split.real E_goodᶜ ≤ (c₁ + 2) * Real.exp (-t) := by
    have hE_good_compl : E_goodᶜ = (E₁ᶜ ×ˢ univ) ∪ ((E₁ ×ˢ univ) ∩ E₂ᶜ) := by
      ext ⟨dS1, dS2⟩
      simp only [E_good, mem_compl_iff, mem_inter_iff, mem_prod, mem_univ, and_true, mem_union]
      tauto
    have h1_le : P_split.real (E₁ᶜ ×ˢ univ) ≤ c₁ * Real.exp (-t) := by
      rw [show P_split = PS_m.prod PS_m from rfl, measureReal_prod_prod, probReal_univ, mul_one]
      exact hE₁_compl
    have h2_le : P_split.real ((E₁ ×ˢ univ) ∩ E₂ᶜ) ≤ 2 * Real.exp (-t) := by
      refine measureReal_prod_le_of_ae_slice_le
        ((hE₁_meas.prod MeasurableSet.univ).inter hE₂_meas.compl)
        (by positivity) (ae_of_all PS_m fun dS1 ↦ ?_)
      by_cases hdS1 : dS1 ∈ E₁
      · have hstep2 := lem_shrinkage_finite_sample hshift hm₀ (hmeas_ℱ (fInit dS1) (hfInit_mem dS1))
          (hB_bound.mono fun z hz ↦ hz (fInit dS1) (hfInit_mem dS1))
          hB_nn hδ hdS1 hwHat_meas hwHat_bdd hm ht
        have hsec_eq : {dS2 : Fin m → α × ℝ | (dS1, dS2) ∈ (E₁ ×ˢ univ) ∩ E₂ᶜ} =
            {dS2 : Fin m → α × ℝ | (dS1, dS2) ∈ E₂}ᶜ := by ext dS2; simp [hdS1]
        have hsec_meas : MeasurableSet {dS2 : Fin m → α × ℝ | (dS1, dS2) ∈ E₂} :=
          hE₂_meas.preimage measurable_prodMk_left
        have hsec_id : {dS2 : Fin m → α × ℝ | (dS1, dS2) ∈ E₂} =
            {dS2 : Fin m → α × ℝ |
              empiricalExpectation dS2
                (fun z ↦ if fInit dS1 z.1 < resSq m₀ z then wHat z.1 else 0) ≤
              τ + (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ)))} := rfl
        rw [hsec_eq, measureReal_compl hsec_meas, probReal_univ, hsec_id]
        linarith
      · have hemp : {dS2 : Fin m → α × ℝ | (dS1, dS2) ∈ (E₁ ×ˢ univ) ∩ E₂ᶜ} = ∅ := by
          ext dS2; simp [hdS1]
        rw [hemp, measureReal_empty]; positivity
    rw [hE_good_compl]
    linarith [measureReal_union_le (μ := P_split) (E₁ᶜ ×ˢ univ) ((E₁ ×ˢ univ) ∩ E₂ᶜ)]
  have hprob : 1 - (c₁ + 2) * Real.exp (-t) ≤ P_split.real E_good := by
    rw [measureReal_compl hE_good_meas, probReal_univ] at hcompl_le; linarith
  exact hprob.trans (measureReal_mono hsub_target)

/-- Joint finite-sample Lemma `lem:shrinkage` (`Appendix.tex:76-205`) under `P_S^m`-almost-sure
Step 1 feasibility of `fInit`: achieves probability at least `1 - 4 exp(-t)`. -/
theorem lem_shrinkage_joint_of_ae_feasible {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ wHat m₀ : α → ℝ} {W W' B B_ℱ δ t eps α_cov : ℝ} {m : ℕ}
    {ℱ : Set (α → ℝ)} {fInit : (Fin m → α × ℝ) → α → ℝ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas_ℱ : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ)
    (hB_bound : ∀ᵐ z ∂P_S, ∀ f ∈ ℱ, resSq m₀ z - f z.1 ≤ B) (hB_nn : 0 ≤ B + δ) (hδ : 0 < δ)
    (hwHat_meas : Measurable wHat) (hwHat_bdd : ∀ x, |wHat x| ≤ W')
    (hfInit_meas : Measurable (Function.uncurry fInit))
    (hfInit_mem : ∀ dS1, fInit dS1 ∈ ℱ)
    (hfInit_feas : ∀ᵐ dS1 ∂(Measure.pi fun _ : Fin m ↦ P_S),
      hingeEmpRisk m₀ wHat δ dS1 (fInit dS1) ≤ eps)
    (hm : 0 < m) (ht : 0 ≤ t)
    (hα_ge :
      let τ : ℝ := eps + ((B + δ) / δ) * ((∫ z, |wHat z.1 - w₀ z.1| ∂P_S) +
        (2 * W + W') * √(t / (2 * (m : ℝ)))) +
        2 * (W / δ) * paperRademacher m (P_S.map Prod.fst) ℱ
      τ + (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ))) ≤ α_cov) :
    let P_split : Measure ((Fin m → α × ℝ) × (Fin m → α × ℝ)) :=
      (Measure.pi fun _ : Fin m ↦ P_S).prod (Measure.pi fun _ : Fin m ↦ P_S)
    1 - 4 * Real.exp (-t) ≤
      P_split.real {p : (Fin m → α × ℝ) × (Fin m → α × ℝ) |
        empiricalExpectation p.2
          (fun z ↦ if fInit p.1 z.1 < resSq m₀ z then wHat z.1 else 0) ≤ α_cov ∧
          alg1ShrinkageLevel m₀ wHat α_cov (fInit p.1) p.2 ≤ 1} := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  let PS_m : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ P_S
  let τ : ℝ := eps + ((B + δ) / δ) * ((∫ z, |wHat z.1 - w₀ z.1| ∂P_S) +
    (2 * W + W') * √(t / (2 * (m : ℝ)))) +
    2 * (W / δ) * paperRademacher m (P_S.map Prod.fst) ℱ
  obtain ⟨Bad, hBad_le, hBad_good⟩ := alg1_step1_hinge_target_exists_bad (eps := eps) hshift hm₀
    hsep hmeas_ℱ hℱ_bdd hB_bound hB_nn hδ hwHat_meas hwHat_bdd hm ht
  let N_feas : Set (Fin m → α × ℝ) := {dS1 | ¬ hingeEmpRisk m₀ wHat δ dS1 (fInit dS1) ≤ eps}
  have hN_real : PS_m.real N_feas = 0 := by
    rw [measureReal_def, ae_iff.mp hfInit_feas, ENNReal.toReal_zero]
  let E₁ : Set (Fin m → α × ℝ) := {dS1 | ∫ z, hingeLoss δ (resSq m₀ z - fInit dS1 z.1) ∂P_T ≤ τ}
  have hE₁_compl_sub : E₁ᶜ ⊆ Bad ∪ N_feas := fun dS1 hdS1 ↦ by
    by_contra hnot; simp only [mem_union, not_or] at hnot
    exact hdS1 (hBad_good dS1 hnot.1 (fInit dS1) (hfInit_mem dS1) (not_not.mp hnot.2))
  have hE₁_compl : PS_m.real E₁ᶜ ≤ 2 * Real.exp (-t) :=
    (measureReal_mono hE₁_compl_sub).trans
      ((measureReal_union_le (μ := PS_m) Bad N_feas).trans (by linarith [hBad_le, hN_real]))
  simpa only [show (2 + 2 : ℝ) = 4 by norm_num] using
    lem_shrinkage_joint_of_prob_E1 hshift hm₀ hmeas_ℱ hB_bound hB_nn hδ hwHat_meas hwHat_bdd
      hfInit_meas hfInit_mem hm ht hE₁_compl hα_ge

/-- Joint finite-sample Lemma `lem:shrinkage` (`Appendix.tex:76-205`): assuming an oracle
`fStar ∈ ℱ` covering `resSq m₀` `P_T`-a.s. with `δ`-band mass `≤ L δ`, tolerance `eps` above
`hingeToleranceLB`, and conditional Step 1 selector feasibility whenever the Step 1 constraint set
is nonempty (satisfied by every Step 1 minimizer selector), both the Step 2 empirical miscoverage
is `≤ α_cov` and `alg1ShrinkageLevel ≤ 1` hold with probability at least `1 - 6 exp(-t)`. -/
theorem lem_shrinkage_joint {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ wHat m₀ fStar : α → ℝ} {W W' B B_ℱ L δ t eps α_cov : ℝ}
    {m : ℕ} {ℱ : Set (α → ℝ)} {fInit : (Fin m → α × ℝ) → α → ℝ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas_ℱ : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ)
    (hB_bound : ∀ᵐ z ∂P_S, ∀ f ∈ ℱ, resSq m₀ z - f z.1 ≤ B) (hB_nn : 0 ≤ B + δ) (hδ : 0 < δ)
    (hfStar_mem : fStar ∈ ℱ) (hfStar_cov : ∀ᵐ z ∂P_T, resSq m₀ z ≤ fStar z.1)
    (hL_band : P_T.real {z : α × ℝ | fStar z.1 - δ ≤ resSq m₀ z ∧ resSq m₀ z ≤ fStar z.1} ≤
      L * δ)
    (hwHat_meas : Measurable wHat) (hwHat_bdd : ∀ x, |wHat x| ≤ W')
    (hfInit_meas : Measurable (Function.uncurry fInit))
    (hfInit_mem : ∀ dS1, fInit dS1 ∈ ℱ)
    (hfInit_feas : ∀ dS1, (∃ g ∈ ℱ, hingeEmpRisk m₀ wHat δ dS1 g ≤ eps) →
      hingeEmpRisk m₀ wHat δ dS1 (fInit dS1) ≤ eps)
    (hm : 0 < m) (ht : 0 ≤ t)
    (heps : hingeToleranceLB L δ W W' B t (2 * m) (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) ≤ eps)
    (hα_ge :
      let τ : ℝ := eps + ((B + δ) / δ) * ((∫ z, |wHat z.1 - w₀ z.1| ∂P_S) +
        (2 * W + W') * √(t / (2 * (m : ℝ)))) +
        2 * (W / δ) * paperRademacher m (P_S.map Prod.fst) ℱ
      τ + (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ))) ≤ α_cov) :
    let P_split : Measure ((Fin m → α × ℝ) × (Fin m → α × ℝ)) :=
      (Measure.pi fun _ : Fin m ↦ P_S).prod (Measure.pi fun _ : Fin m ↦ P_S)
    1 - 6 * Real.exp (-t) ≤
      P_split.real {p : (Fin m → α × ℝ) × (Fin m → α × ℝ) |
        empiricalExpectation p.2
          (fun z ↦ if fInit p.1 z.1 < resSq m₀ z then wHat z.1 else 0) ≤ α_cov ∧
          alg1ShrinkageLevel m₀ wHat α_cov (fInit p.1) p.2 ≤ 1} := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  let PS_m : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ P_S
  let τ : ℝ := eps + ((B + δ) / δ) * ((∫ z, |wHat z.1 - w₀ z.1| ∂P_S) +
    (2 * W + W') * √(t / (2 * (m : ℝ)))) +
    2 * (W / δ) * paperRademacher m (P_S.map Prod.fst) ℱ
  obtain ⟨Bad, hBad_le, hBad_good⟩ := alg1_step1_hinge_target_exists_bad (eps := eps) hshift hm₀
    hsep hmeas_ℱ hℱ_bdd hB_bound hB_nn hδ hwHat_meas hwHat_bdd hm ht
  let Ω_feas : Set (Fin m → α × ℝ) := {dS1 | hingeEmpRisk m₀ wHat δ dS1 fStar ≤ eps}
  have hΩ_meas : MeasurableSet Ω_feas :=
    (measurable_hingeEmpRisk_fixed hm₀ hwHat_meas (hmeas_ℱ fStar hfStar_mem) δ) measurableSet_Iic
  have hΩ_prob := alg1_oracle_feasible_prob hshift hm₀ (hmeas_ℱ fStar hfStar_mem) hfStar_cov
    (hB_bound.mono fun z hz ↦ hz fStar hfStar_mem) hB_nn hδ hL_band hwHat_meas hwHat_bdd hm ht heps
  have hΩ_compl : PS_m.real Ω_feasᶜ ≤ 2 * Real.exp (-t) := by
    rw [measureReal_compl hΩ_meas, probReal_univ]; linarith
  let E₁ : Set (Fin m → α × ℝ) := {dS1 | ∫ z, hingeLoss δ (resSq m₀ z - fInit dS1 z.1) ∂P_T ≤ τ}
  have hE₁_compl_sub : E₁ᶜ ⊆ Ω_feasᶜ ∪ Bad := fun dS1 hdS1 ↦ by
    by_contra hnot; simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
    have hfeas : hingeEmpRisk m₀ wHat δ dS1 (fInit dS1) ≤ eps :=
      hfInit_feas dS1 ⟨fStar, hfStar_mem, hnot.1⟩
    exact hdS1 (hBad_good dS1 hnot.2 (fInit dS1) (hfInit_mem dS1) hfeas)
  have hE₁_compl : PS_m.real E₁ᶜ ≤ 4 * Real.exp (-t) :=
    (measureReal_mono hE₁_compl_sub).trans
      ((measureReal_union_le (μ := PS_m) Ω_feasᶜ Bad).trans (by linarith [hΩ_compl, hBad_le]))
  simpa only [show (4 + 2 : ℝ) = 6 by norm_num] using
    lem_shrinkage_joint_of_prob_E1 hshift hm₀ hmeas_ℱ hB_bound hB_nn hδ hwHat_meas hwHat_bdd
      hfInit_meas hfInit_mem hm ht hE₁_compl hα_ge

/-- Asymptotic Lemma `lem:shrinkage` (`Density_ratio_3.tex:124-131`, `Appendix.tex:156-205`):
for any fixed `α_cov > 0`, as `m_n → ∞` with consistent uniformly bounded density-ratio estimators
`wHat_n`, vanishing Rademacher complexity, oracle `fStar ∈ ℱ`, balanced tuning parameters
`(δ_n, eps_n)` above `hingeToleranceLB`, and conditional Step 1 selector feasibility, the
probability that Step 2 empirical miscoverage is `≤ α_cov` and `alg1ShrinkageLevel ≤ 1` tends to
`1`. -/
theorem lem_shrinkage_tendsto_one {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ m₀ fStar : α → ℝ} {W W' B B_ℱ L α_cov : ℝ}
    {ℱ : Set (α → ℝ)} {m : ℕ → ℕ} {wHat : ℕ → α → ℝ} {δ eps : ℕ → ℝ}
    {fInit : ∀ n, (Fin (m n) → α × ℝ) → α → ℝ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀)
    (hsep : HasCountablePointwiseDense ℱ) (hmeas_ℱ : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ B_ℱ)
    (hB_bound : ∀ᵐ z ∂P_S, ∀ f ∈ ℱ, resSq m₀ z - f z.1 ≤ B) (hB_nn : 0 ≤ B)
    (hfStar_mem : fStar ∈ ℱ) (hfStar_cov : ∀ᵐ z ∂P_T, resSq m₀ z ≤ fStar z.1)
    (hL_band : ∀ n, P_T.real
      {z : α × ℝ | fStar z.1 - δ n ≤ resSq m₀ z ∧ resSq m₀ z ≤ fStar z.1} ≤ L * δ n)
    (hα_pos : 0 < α_cov)
    (hm_pos : ∀ n, 0 < m n) (hm_top : Tendsto m atTop atTop)
    (hwHat_meas : ∀ n, Measurable (wHat n)) (hwHat_bdd : ∀ n x, |wHat n x| ≤ W')
    (hwHat_cons : Tendsto (fun n ↦ ∫ z, |wHat n z.1 - w₀ z.1| ∂P_S) atTop (𝓝 0))
    (hδ_pos : ∀ n, 0 < δ n)
    (heps_lb : ∀ n, hingeToleranceLB L (δ n) W W' B (10 * Real.log (2 * (m n : ℝ))) (2 * m n)
      (∫ z, |wHat n z.1 - w₀ z.1| ∂P_S) ≤ eps n)
    (heps_zero : Tendsto eps atTop (𝓝 0))
    (hbal_w : Tendsto (fun n ↦ (∫ z, |wHat n z.1 - w₀ z.1| ∂P_S) / δ n) atTop (𝓝 0))
    (hbal_log : Tendsto
      (fun n ↦ √(10 * Real.log (2 * (m n : ℝ)) / (2 * (m n : ℝ))) / δ n) atTop (𝓝 0))
    (hbal_rad : Tendsto
      (fun n ↦ paperRademacher (m n) (P_S.map Prod.fst) ℱ / δ n) atTop (𝓝 0))
    (hfInit_meas : ∀ n, Measurable (Function.uncurry (fInit n)))
    (hfInit_mem : ∀ n dS1, fInit n dS1 ∈ ℱ)
    (hfInit_feas : ∀ n dS1, (∃ g ∈ ℱ, hingeEmpRisk m₀ (wHat n) (δ n) dS1 g ≤ eps n) →
      hingeEmpRisk m₀ (wHat n) (δ n) dS1 (fInit n dS1) ≤ eps n) :
    Tendsto (fun n ↦
      ((Measure.pi fun _ : Fin (m n) ↦ P_S).prod (Measure.pi fun _ : Fin (m n) ↦ P_S)).real
        {p : (Fin (m n) → α × ℝ) × (Fin (m n) → α × ℝ) |
          empiricalExpectation p.2
            (fun z ↦ if fInit n p.1 z.1 < resSq m₀ z then wHat n z.1 else 0) ≤ α_cov ∧
            alg1ShrinkageLevel m₀ (wHat n) α_cov (fInit n p.1) p.2 ≤ 1})
      atTop (𝓝 1) := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  let t : ℕ → ℝ := fun n ↦ 10 * Real.log (2 * (m n : ℝ))
  let sq : ℕ → ℝ := fun n ↦ √(t n / (2 * (m n : ℝ)))
  let wDiff : ℕ → ℝ := fun n ↦ ∫ z, |wHat n z.1 - w₀ z.1| ∂P_S
  let rad : ℕ → ℝ := fun n ↦ paperRademacher (m n) (P_S.map Prod.fst) ℱ
  have h2m_top : Tendsto (fun n ↦ 2 * (m n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop zero_lt_two (tendsto_natCast_atTop_atTop.comp hm_top)
  have ht_top : Tendsto t atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 10)
      (Real.tendsto_log_atTop.comp h2m_top)
  have ht_nn : ∀ n, 0 ≤ t n := fun n ↦ by
    have hm1 : (1 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hm_pos n
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hsq_zero : Tendsto sq atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hinner : Tendsto (fun n ↦ t n / (2 * (m n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ 10 * (Real.log (2 * (m n : ℝ)) / (2 * (m n : ℝ)))) atTop (𝓝 0) :=
        by simpa using (hlog_div.comp h2m_top).const_mul 10
      exact h1.congr fun n ↦ by dsimp only [t]; ring
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hinner
    rw [Real.sqrt_zero] at hcomp; exact hcomp
  let bound : ℕ → ℝ := fun n ↦
    (eps n + ((B + δ n) / δ n) * (wDiff n + (2 * W + W') * sq n) + 2 * (W / δ n) * rad n) +
      wDiff n + (2 * W + W') * sq n
  have hbound_zero : Tendsto bound atTop (𝓝 0) := by
    have hbal_sq : Tendsto (fun n ↦ sq n / δ n) atTop (𝓝 0) := hbal_log
    have hterm1 : Tendsto (fun n ↦ B * (wDiff n / δ n) + wDiff n) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hbal_w.const_mul B).add hwHat_cons
    have hterm2 : Tendsto (fun n ↦ (2 * W + W') * (B * (sq n / δ n) + sq n)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((hbal_sq.const_mul B).add hsq_zero).const_mul (2 * W + W')
    have hterm3 : Tendsto (fun n ↦ 2 * W * (rad n / δ n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hbal_rad.const_mul (2 * W)
    have hsum : Tendsto (fun n ↦ eps n + (B * (wDiff n / δ n) + wDiff n) +
        (2 * W + W') * (B * (sq n / δ n) + sq n) + 2 * W * (rad n / δ n) +
        wDiff n + (2 * W + W') * sq n) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((((heps_zero.add hterm1).add hterm2).add hterm3).add hwHat_cons).add
          (hsq_zero.const_mul (2 * W + W'))
    exact hsum.congr fun n ↦ by
      have hδn : δ n ≠ 0 := (hδ_pos n).ne'
      dsimp only [bound, sq, t, wDiff, rad]; field_simp [hδn]; ring
  have hev_le : ∀ᶠ n in atTop, bound n ≤ α_cov :=
    (hbound_zero.eventually (gt_mem_nhds hα_pos)).mono fun _ h ↦ h.le
  have hlb_tend : Tendsto (fun n ↦ 1 - 6 * Real.exp (-t n)) atTop (𝓝 1) := by
    have hexp0 : Tendsto (fun n ↦ Real.exp (-t n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht_top)
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hexp0.const_mul 6)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hev_le] with n hn
  exact lem_shrinkage_joint hshift hm₀ hsep hmeas_ℱ hℱ_bdd hB_bound
    (add_nonneg hB_nn (hδ_pos n).le) (hδ_pos n) hfStar_mem hfStar_cov (hL_band n)
    (hwHat_meas n) (hwHat_bdd n) (hfInit_meas n) (hfInit_mem n) (hfInit_feas n)
    (hm_pos n) (ht_nn n) (heps_lb n) hn

end ShrinkageLemma

/-! ### 2. Theorem `thm:PI_coverage`: Finite-Sample Target Coverage Guarantee -/

section CoverageTheorem

private lemma thresholdClass_props {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {w₀ m₀ fInit : α → ℝ} {W : ℝ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hm₀ : Measurable m₀)
    (hfInit : Measurable fInit) (hfInit_pos : ∀ x, 0 < fInit x) :
    let 𝒢 : Set (α × ℝ → ℝ) := {g | ∃ lam : ℝ, 0 ≤ lam ∧
      g = fun z ↦ if lam * fInit z.1 < resSq m₀ z then w₀ z.1 else 0}
    (∀ g ∈ 𝒢, Measurable g) ∧ (∀ g ∈ 𝒢, ∀ z, g z ∈ Icc (0 : ℝ) W) ∧
      (∀ g ∈ 𝒢, ∀ z, |g z| ≤ W) ∧ (∀ g ∈ 𝒢, ∀ a b, |g a - g b| ≤ W) ∧
      (∀ g₁ ∈ 𝒢, ∀ g₂ ∈ 𝒢, (∀ z, g₁ z ≤ g₂ z) ∨ (∀ z, g₂ z ≤ g₁ z)) := by
  have hW_nn : 0 ≤ W := hshift.bound_nonneg
  let 𝒢 : Set (α × ℝ → ℝ) := {g | ∃ lam : ℝ, 0 ≤ lam ∧
    g = fun z ↦ if lam * fInit z.1 < resSq m₀ z then w₀ z.1 else 0}
  have hmeas : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨lam, _, rfl⟩
    exact Measurable.ite
      (measurableSet_lt (measurable_const.mul (hfInit.comp measurable_fst)) (measurable_resSq hm₀))
      (hshift.measurable_densityRatio.comp measurable_fst) measurable_const
  have hIcc : ∀ g ∈ 𝒢, ∀ z, g z ∈ Icc (0 : ℝ) W := by
    rintro _ ⟨lam, _, rfl⟩ z; dsimp only; split_ifs
    · exact ⟨hshift.densityRatio_nonneg _, hshift.densityRatio_le _⟩
    · exact ⟨le_rfl, hW_nn⟩
  refine ⟨hmeas, hIcc, fun g hg z ↦ abs_le.mpr ⟨by linarith [(hIcc g hg z).1], (hIcc g hg z).2⟩,
    fun g hg a b ↦ abs_le.mpr ⟨by linarith [(hIcc g hg a).1, (hIcc g hg b).2],
      by linarith [(hIcc g hg a).2, (hIcc g hg b).1]⟩, ?_⟩
  rintro _ ⟨l₁, _, rfl⟩ _ ⟨l₂, _, rfl⟩
  rcases le_total l₁ l₂ with h12 | h21
  · refine Or.inr fun z ↦ ?_; dsimp only; split_ifs with h2 h1 h1
    · exact le_rfl
    · exact False.elim (h1 ((mul_le_mul_of_nonneg_right h12 (hfInit_pos z.1).le).trans_lt h2))
    · exact hshift.densityRatio_nonneg _
    · exact le_rfl
  · refine Or.inl fun z ↦ ?_; dsimp only; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact False.elim (h2 ((mul_le_mul_of_nonneg_right h21 (hfInit_pos z.1).le).trans_lt h1))
    · exact hshift.densityRatio_nonneg _
    · exact le_rfl

private lemma abs_target_miscov_sub_alpha_le_of_good {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {κ : Kernel α ℝ} [IsMarkovKernel κ]
    {w₀ wHat m₀ fInit : α → ℝ} {W W' α_cov t : ℝ} {m : ℕ} {dS2 : Fin m → α × ℝ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hcomp : P_S = (P_S.map Prod.fst) ⊗ₘ κ)
    (hm₀ : Measurable m₀) (hfInit : Measurable fInit) (hfInit_pos : ∀ x, 0 < fInit x)
    (hatom : ∀ᵐ x ∂(P_S.map Prod.fst), ∀ c : ℝ, 0 ≤ c →
      (κ x).real {y : ℝ | (y - m₀ x) ^ 2 = c} = 0)
    (hw_nn : ∀ x, 0 ≤ wHat x) (hw_le : ∀ x, wHat x ≤ W')
    (hα_0 : 0 ≤ α_cov) (hα_1 : α_cov ≤ 1) (hm : 0 < m)
    (hties : ∀ i j : Fin m, i ≠ j →
      resSq m₀ (dS2 i) / fInit (dS2 i).1 ≠ resSq m₀ (dS2 j) / fInit (dS2 j).1)
    (hdiff : empiricalExpectation dS2 (fun z ↦ |wHat z.1 - w₀ z.1|) ≤
      (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (W + W') * √(t / (2 * (m : ℝ))))
    (hdisc : empiricalSupDiscrepancy P_S
        {g : α × ℝ → ℝ | ∃ lam : ℝ, 0 ≤ lam ∧
          g = fun z ↦ if lam * fInit z.1 < resSq m₀ z then w₀ z.1 else 0} dS2 ≤
      96 * W / √(m : ℝ) + W * √(t / (2 * (m : ℝ)))) :
    let lamStar := alg1ShrinkageLevel m₀ wHat α_cov fInit dS2
    |P_T.real {z : α × ℝ | lamStar * fInit z.1 < resSq m₀ z} - α_cov| ≤
      (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ))) +
        W' / (m : ℝ) + √(2 * (96 * W) ^ 2 / (2 * (m : ℝ))) := by
  intro lamStar
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hW_nn : 0 ≤ W := hshift.bound_nonneg
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure P_S
  have hW'_nn : 0 ≤ W' := (hw_nn z₀.1).trans (hw_le z₀.1)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [show √(2 * (96 * W) ^ 2 / (2 * (m : ℝ))) = 96 * W / √(m : ℝ) by
    rw [show 2 * (96 * W) ^ 2 / (2 * (m : ℝ)) = (96 * W) ^ 2 / (m : ℝ) by ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  obtain ⟨h𝒢_meas, _, h𝒢_bdd, h𝒢_osc, _⟩ := thresholdClass_props hshift hm₀ hfInit hfInit_pos
  let gStar : α × ℝ → ℝ := fun z ↦ if lamStar * fInit z.1 < resSq m₀ z then w₀ z.1 else 0
  have h𝒢_int : ∀ g ∈ {g : α × ℝ → ℝ | ∃ lam : ℝ, 0 ≤ lam ∧
      g = fun z ↦ if lam * fInit z.1 < resSq m₀ z then w₀ z.1 else 0}, Integrable g P_S :=
    fun g hg ↦ Integrable.of_bound (h𝒢_meas g hg).aestronglyMeasurable W
      (ae_of_all P_S fun z ↦ (Real.norm_eq_abs _).trans_le (h𝒢_bdd g hg z))
  have hgStar_disc : |empiricalExpectation dS2 gStar - ∫ z, gStar z ∂P_S| ≤
      96 * W / √(m : ℝ) + W * √(t / (2 * (m : ℝ))) :=
    (abs_sub_le_empiricalSupDiscrepancy
      (bddAbove_empiricalSupDiscrepancy_of_osc P_S h𝒢_int h𝒢_osc dS2)
      ⟨lamStar, alg1ShrinkageLevel_nonneg _ _ _ _ _, rfl⟩).trans hdisc
  let E : Set (α × ℝ) := {z : α × ℝ | lamStar * fInit z.1 < resSq m₀ z}
  have hgStar_int : ∫ z, gStar z ∂P_S = P_T.real E :=
    integral_ite_lt_resSq_eq_target hshift hm₀ (measurable_const.mul hfInit)
  let F : ℝ := empiricalExpectation dS2
    (fun z ↦ if lamStar * fInit z.1 < resSq m₀ z then wHat z.1 else 0)
  have hFG_abs : |F - empiricalExpectation dS2 gStar| ≤
      empiricalExpectation dS2 (fun z ↦ |wHat z.1 - w₀ z.1|) := by
    rw [show F - empiricalExpectation dS2 gStar =
        empiricalExpectation dS2 (fun z ↦
          (if lamStar * fInit z.1 < resSq m₀ z then wHat z.1 else 0) - gStar z) by
        rw [empiricalExpectation_sub],
      empiricalExpectation_def, empiricalExpectation_def, Fintype.card_fin, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr hm_pos.le)
    dsimp only [gStar]; split_ifs <;> simp
  have hsnd := alg1Shrinkage_empirical_sandwich hm hw_nn hw_le (fun i ↦ hfInit_pos (dS2 i).1) hα_0
    hties
  have hPT_F : |P_T.real E - F| ≤
      (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ))) +
        96 * W / √(m : ℝ) := by
    have htri := abs_sub_le (P_T.real E) (empiricalExpectation dS2 gStar) F
    have hc1 : |P_T.real E - empiricalExpectation dS2 gStar| =
        |empiricalExpectation dS2 gStar - ∫ z, gStar z ∂P_S| := by rw [← hgStar_int, abs_sub_comm]
    have halg : (W + W') * √(t / (2 * (m : ℝ))) + W * √(t / (2 * (m : ℝ))) =
        (2 * W + W') * √(t / (2 * (m : ℝ))) := by ring
    linarith [htri, hc1, abs_sub_comm (empiricalExpectation dS2 gStar) F, hgStar_disc, hFG_abs,
      hdiff, halg]
  have hW'_div_nn : 0 ≤ W' / (m : ℝ) := div_nonneg hW'_nn hm_pos.le
  rw [abs_le]; constructor
  · rcases hsnd.2 with hlam0 | hF_ge
    · have hT0 : P_T {z : α × ℝ | resSq m₀ z = 0} = 0 := by
        rw [hshift.target_eq_withDensity]
        exact withDensity_absolutelyContinuous _ _
          (measure_resSq_eq_const_eq_zero hcomp hm₀ hatom 0 le_rfl)
      have hE_eq : E = {z : α × ℝ | resSq m₀ z = 0}ᶜ := by
        ext z; dsimp only [E, lamStar]; rw [hlam0]
        simp only [mem_ofPred_eq, mem_compl_iff, zero_mul]
        exact ⟨fun h h0 ↦ by linarith, fun h ↦ lt_of_le_of_ne (resSq_nonneg m₀ z) (Ne.symm h)⟩
      have hE_one : P_T.real E = 1 := by
        rw [hE_eq, measureReal_compl (measurableSet_eq_fun (measurable_resSq hm₀) measurable_const),
          probReal_univ, measureReal_def, hT0, ENNReal.toReal_zero, sub_zero]
      have hint_nn : 0 ≤ ∫ z, |wHat z.1 - w₀ z.1| ∂P_S := integral_nonneg fun _ ↦ abs_nonneg _
      have h1 : 0 ≤ (2 * W + W') * √(t / (2 * (m : ℝ))) := by positivity
      have h2 : 0 ≤ 96 * W / √(m : ℝ) := by positivity
      linarith [hE_one, hα_1]
    · linarith [(abs_le.mp hPT_F).1, hF_ge]
  · linarith [(abs_le.mp hPT_F).2, hsnd.1, hW'_div_nn]

/-- Conditional Theorem `thm:PI_coverage` (`Density_ratio_3.tex:134-142`, `Appendix.tex:265-317`):
for any fixed measurable `fInit > 0` under covariate shift and conditionally atomless
`(Y - m₀(X))^2 | X`, with probability at least `1 - 2 exp(-t)` over `dS2 : Fin m → α × ℝ`
(where `n_S = 2 m`), the target miscoverage of the Algorithm 1 interval deviates from `α_cov` by
at most `E_S[|wHat - w₀|] + (2 W + W') √(t / (2 m)) + W' / m + √(C / (2 m))` with explicit
constant `C = 2 * (96 * W)^2`. -/
theorem thm_PI_coverage_cond {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {κ : Kernel α ℝ} [IsMarkovKernel κ]
    {w₀ wHat m₀ fInit : α → ℝ} {W W' α_cov t : ℝ} {m : ℕ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hcomp : P_S = (P_S.map Prod.fst) ⊗ₘ κ)
    (hm₀ : Measurable m₀) (hfInit : Measurable fInit) (hfInit_pos : ∀ x, 0 < fInit x)
    (hatom : ∀ᵐ x ∂(P_S.map Prod.fst), ∀ c : ℝ, 0 ≤ c →
      (κ x).real {y : ℝ | (y - m₀ x) ^ 2 = c} = 0)
    (hwHat_meas : Measurable wHat) (hwHat_nn : ∀ x, 0 ≤ wHat x) (hwHat_le : ∀ x, wHat x ≤ W')
    (hα_0 : 0 ≤ α_cov) (hα_1 : α_cov ≤ 1) (hm : 0 < m) (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS2 : Fin m → α × ℝ |
          |P_T.real {z : α × ℝ |
              alg1ShrinkageLevel m₀ wHat α_cov fInit dS2 * fInit z.1 < resSq m₀ z} - α_cov| ≤
            (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ))) +
              W' / (m : ℝ) + √(2 * (96 * W) ^ 2 / (2 * (m : ℝ)))} := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  have hW_nn : 0 ≤ W := hshift.bound_nonneg
  let Pn : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ P_S
  have hhoeff := measureReal_abs_densityRatio_diff_gt_le_hoeffding hshift hwHat_meas
    (fun x ↦ by rw [abs_of_nonneg (hwHat_nn x)]; exact hwHat_le x) hm ht
  let 𝒢 : Set (α × ℝ → ℝ) := {g | ∃ lam : ℝ, 0 ≤ lam ∧
    g = fun z ↦ if lam * fInit z.1 < resSq m₀ z then w₀ z.1 else 0}
  have h𝒢_sep : HasCountablePointwiseDense 𝒢 :=
    hasCountablePointwiseDense_antitone_gt_mul fInit w₀ (resSq m₀) fun x ↦ (hfInit_pos x).le
  obtain ⟨h𝒢_meas, h𝒢_Icc, h𝒢_bdd, h𝒢_osc, h𝒢_chain⟩ :=
    thresholdClass_props hshift hm₀ hfInit hfInit_pos
  have hrad_le := absPopulationRademacherComplexity_antitone_le P_S hm h𝒢_sep h𝒢_meas hW_nn
    h𝒢_Icc h𝒢_chain
  have hpac := measureReal_empiricalSupDiscrepancy_gt_two_mul_absRad_add_le_of_osc P_S hm
    h𝒢_sep h𝒢_meas h𝒢_bdd hW_nn h𝒢_osc ht
  let Bad₁ : Set (Fin m → α × ℝ) :=
    {dS2 | (W + W') * √(t / (2 * (m : ℝ))) <
      empiricalExpectation dS2 (fun z ↦ |wHat z.1 - w₀ z.1|) - ∫ z, |wHat z.1 - w₀ z.1| ∂P_S}
  let Bad₂ : Set (Fin m → α × ℝ) :=
    {dS2 | 2 * absPopulationRademacherComplexity (Fin m) P_S 𝒢 + W * √(t / (2 * (m : ℝ))) <
      empiricalSupDiscrepancy P_S 𝒢 dS2}
  let Bad₀ : Set (Fin m → α × ℝ) :=
    {dS2 | ¬ ∀ i j : Fin m, i ≠ j →
      resSq m₀ (dS2 i) / fInit (dS2 i).1 ≠ resSq m₀ (dS2 j) / fInit (dS2 j).1}
  have hBad₀_real : Pn.real Bad₀ = 0 := by
    rw [measureReal_def, ae_iff.mp (ae_no_ties_div hcomp hm₀ hfInit hfInit_pos hatom m),
      ENNReal.toReal_zero]
  have hBad₁_meas : MeasurableSet Bad₁ := measurableSet_lt measurable_const
    ((measurable_empiricalExpectation
      (measurable_abs_densityRatio_sub hshift.measurable_densityRatio hwHat_meas)).sub
      measurable_const)
  have hBad₂_meas : MeasurableSet Bad₂ := measurableSet_lt measurable_const
    (measurable_empiricalSupDiscrepancy_of_sep P_S h𝒢_sep h𝒢_meas h𝒢_bdd)
  have hBad₀_meas : MeasurableSet Bad₀ := by
    rw [← compl_compl Bad₀, show Bad₀ᶜ = ⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i ≠ j),
        {dS2 : Fin m → α × ℝ |
          resSq m₀ (dS2 i) / fInit (dS2 i).1 ≠ resSq m₀ (dS2 j) / fInit (dS2 j).1} by
      ext dS2; simp [Bad₀]]
    refine MeasurableSet.compl (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ ?_)
    have hm_r : ∀ k : Fin m, Measurable (fun dS2 : Fin m → α × ℝ ↦
        resSq m₀ (dS2 k) / fInit (dS2 k).1) := fun k ↦
      ((measurable_resSq hm₀).comp (measurable_pi_apply k)).div
        ((hfInit.comp measurable_fst).comp (measurable_pi_apply k))
    exact (measurableSet_eq_fun (hm_r i) (hm_r j)).compl
  have hgood_sub : (Bad₀ ∪ (Bad₁ ∪ Bad₂))ᶜ ⊆
      {dS2 : Fin m → α × ℝ |
        |P_T.real {z : α × ℝ |
            alg1ShrinkageLevel m₀ wHat α_cov fInit dS2 * fInit z.1 < resSq m₀ z} - α_cov| ≤
          (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ))) +
            W' / (m : ℝ) + √(2 * (96 * W) ^ 2 / (2 * (m : ℝ)))} := by
    intro dS2 hdS2
    simp only [mem_compl_iff, mem_union, not_or] at hdS2
    obtain ⟨h0, h1, h2⟩ := hdS2
    have hties : ∀ i j : Fin m, i ≠ j →
        resSq m₀ (dS2 i) / fInit (dS2 i).1 ≠ resSq m₀ (dS2 j) / fInit (dS2 j).1 := by
      simpa only [Bad₀, mem_ofPred_eq, not_not] using h0
    have hdiff : empiricalExpectation dS2 (fun z ↦ |wHat z.1 - w₀ z.1|) ≤
        (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (W + W') * √(t / (2 * (m : ℝ))) := by
      simp only [Bad₁, mem_ofPred_eq, not_lt] at h1; linarith
    have hdisc : empiricalSupDiscrepancy P_S 𝒢 dS2 ≤
        96 * W / √(m : ℝ) + W * √(t / (2 * (m : ℝ))) := by
      simp only [Bad₂, mem_ofPred_eq, not_lt] at h2
      have hrad2 : 2 * absPopulationRademacherComplexity (Fin m) P_S 𝒢 ≤ 96 * W / √(m : ℝ) :=
        (mul_le_mul_of_nonneg_left hrad_le zero_le_two).trans_eq (by ring)
      linarith
    exact abs_target_miscov_sub_alpha_le_of_good hshift hcomp hm₀ hfInit hfInit_pos hatom
      hwHat_nn hwHat_le hα_0 hα_1 hm hties hdiff hdisc
  exact (prob_compl_union_null_two_ge hBad₀_meas hBad₁_meas hBad₂_meas hBad₀_real hhoeff hpac).trans
    (measureReal_mono hgood_sub)

private lemma measurable_alg1ShrinkageLevel_prod {Ω₁ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace α] {m : ℕ} {m₀ wHat : α → ℝ} {fInit : Ω₁ → α → ℝ}
    (hm₀ : Measurable m₀) (hw : Measurable wHat)
    (hf_joint : Measurable (Function.uncurry fInit))
    (hw_nn : ∀ x, 0 ≤ wHat x) (hf_nn : ∀ ω x, 0 ≤ fInit ω x) (α_cov : ℝ) :
    Measurable (fun p : Ω₁ × (Fin m → α × ℝ) ↦
      alg1ShrinkageLevel m₀ wHat α_cov (fInit p.1) p.2) := by
  refine measurable_of_Iic fun t ↦ ?_
  by_cases ht : 0 ≤ t
  · let F : (Ω₁ × (Fin m → α × ℝ)) → ℝ → ℝ := fun p lam ↦
      empiricalExpectation p.2 (fun z ↦ if lam * fInit p.1 z.1 < resSq m₀ z then wHat z.1 else 0)
    have hF_meas : ∀ lam : ℝ, Measurable (fun p ↦ F p lam) := fun lam ↦ by
      dsimp only [F]; simp_rw [empiricalExpectation_def]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      exact Measurable.ite
        (measurableSet_lt
          (measurable_const.mul (hf_joint.comp (measurable_fst.prodMk
            (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))))
          ((measurable_resSq hm₀).comp ((measurable_pi_apply i).comp measurable_snd)))
        (hw.comp (measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)))
        measurable_const
    have hF_anti : ∀ p, Antitone (F p) := fun p a b hab ↦ empiricalExpectation_mono fun i ↦ by
      split_ifs with hb ha ha
      · exact le_rfl
      · exact False.elim (ha ((mul_le_mul_of_nonneg_right hab (hf_nn p.1 _)).trans_lt hb))
      · exact hw_nn _
      · exact le_rfl
    have hpre :
        (fun p : Ω₁ × (Fin m → α × ℝ) ↦
            alg1ShrinkageLevel m₀ wHat α_cov (fInit p.1) p.2) ⁻¹' Iic t =
          (⋃ n : ℕ, {p | F p (n : ℝ) ≤ α_cov})ᶜ ∪
            ⋂ k : ℕ, {p | F p (t + 1 / ((k : ℝ) + 1)) ≤ α_cov} := by
      ext p
      simp only [mem_preimage, mem_Iic, alg1ShrinkageLevel_def, mem_union, mem_compl_iff,
        mem_iUnion, mem_iInter, mem_ofPred_eq]
      let S : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ F p lam ≤ α_cov}
      have hS_ne : S.Nonempty ↔ ∃ n : ℕ, F p (n : ℝ) ≤ α_cov :=
        ⟨fun ⟨lam, _, hlam⟩ ↦ let ⟨n, hn⟩ := exists_nat_ge lam; ⟨n, (hF_anti p hn).trans hlam⟩,
         fun ⟨n, hn⟩ ↦ ⟨n, Nat.cast_nonneg n, hn⟩⟩
      constructor
      · intro hs; by_cases hne : S.Nonempty
        · refine Or.inr fun k ↦ ?_
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (by positivity)
          obtain ⟨lam, hlam_mem, hlam_lt⟩ := exists_lt_of_csInf_lt hne
            (lt_of_le_of_lt hs (lt_add_of_pos_right t hpos))
          exact (hF_anti p hlam_lt.le).trans hlam_mem.2
        · exact Or.inl (hS_ne.not.mp hne)
      · rintro (hne | hforall)
        · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp (hS_ne.not.mpr hne)
          change sInf S ≤ t; rw [hS_empty, Real.sInf_empty]; exact ht
        · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          exact (csInf_le (⟨0, fun _ hx ↦ hx.1⟩ : BddBelow S) ⟨by positivity, hforall k⟩).trans
            (by linarith)
    rw [hpre]
    exact ((MeasurableSet.iUnion fun n : ℕ ↦ (hF_meas (n : ℝ)) measurableSet_Iic).compl).union
      (MeasurableSet.iInter fun k : ℕ ↦ (hF_meas _) measurableSet_Iic)
  · rw [show (fun p : Ω₁ × (Fin m → α × ℝ) ↦
        alg1ShrinkageLevel m₀ wHat α_cov (fInit p.1) p.2) ⁻¹' Iic t = ∅ by
      ext p; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp ht) (alg1ShrinkageLevel_nonneg _ _ _ _ _)]
    exact MeasurableSet.empty

/-- Unconditional joint Theorem `thm:PI_coverage` (`Density_ratio_3.tex:134-142`): integrating out
the independent Step 1 sample `ω₁ ~ P₁` (representing `(dS1, dT)`) via Tonelli conditioning yields
the unconditional `≥ 1 - 2 exp(-t)` coverage probability bound over `P₁.prod (P_S^m)`. -/
theorem thm_PI_coverage_joint {Ω₁ α : Type*} [MeasurableSpace Ω₁] [MeasurableSpace α]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P_S P_T : Measure (α × ℝ)} {κ : Kernel α ℝ} [IsMarkovKernel κ]
    {w₀ wHat m₀ : α → ℝ} {fInit : Ω₁ → α → ℝ} {W W' α_cov t : ℝ} {m : ℕ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hcomp : P_S = (P_S.map Prod.fst) ⊗ₘ κ)
    (hm₀ : Measurable m₀) (hfInit_joint : Measurable (Function.uncurry fInit))
    (hfInit_pos : ∀ ω x, 0 < fInit ω x)
    (hatom : ∀ᵐ x ∂(P_S.map Prod.fst), ∀ c : ℝ, 0 ≤ c →
      (κ x).real {y : ℝ | (y - m₀ x) ^ 2 = c} = 0)
    (hwHat_meas : Measurable wHat) (hwHat_nn : ∀ x, 0 ≤ wHat x) (hwHat_le : ∀ x, wHat x ≤ W')
    (hα_0 : 0 ≤ α_cov) (hα_1 : α_cov ≤ 1) (hm : 0 < m) (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t) ≤
      (P₁.prod (Measure.pi fun _ : Fin m ↦ P_S)).real
        {p : Ω₁ × (Fin m → α × ℝ) |
          |P_T.real {z : α × ℝ |
              alg1ShrinkageLevel m₀ wHat α_cov (fInit p.1) p.2 * fInit p.1 z.1 < resSq m₀ z} -
            α_cov| ≤
            (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ))) +
              W' / (m : ℝ) + √(2 * (96 * W) ^ 2 / (2 * (m : ℝ)))} := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  have hlam_meas : Measurable (fun p : Ω₁ × (Fin m → α × ℝ) ↦
      alg1ShrinkageLevel m₀ wHat α_cov (fInit p.1) p.2) :=
    measurable_alg1ShrinkageLevel_prod hm₀ hwHat_meas hfInit_joint hwHat_nn
      (fun ω x ↦ (hfInit_pos ω x).le) α_cov
  let S_ev : Set ((Ω₁ × (Fin m → α × ℝ)) × (α × ℝ)) :=
    {q | alg1ShrinkageLevel m₀ wHat α_cov (fInit q.1.1) q.1.2 * fInit q.1.1 q.2.1 <
      resSq m₀ q.2}
  have hS_ev_meas : MeasurableSet S_ev :=
    measurableSet_lt
      ((hlam_meas.comp measurable_fst).mul
        (hfInit_joint.comp
          ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))))
      ((measurable_resSq hm₀).comp measurable_snd)
  let B_rhs : ℝ := (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ))) +
    W' / (m : ℝ) + √(2 * (96 * W) ^ 2 / (2 * (m : ℝ)))
  let Φ : Ω₁ × (Fin m → α × ℝ) → ℝ := fun p ↦
    P_T.real {z : α × ℝ |
      alg1ShrinkageLevel m₀ wHat α_cov (fInit p.1) p.2 * fInit p.1 z.1 < resSq m₀ z}
  have hprob_meas : Measurable Φ := by
    have h1 : Measurable (fun p : Ω₁ × (Fin m → α × ℝ) ↦ (P_T (Prod.mk p ⁻¹' S_ev)).toReal) :=
      ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hS_ev_meas)
    have hEq : Φ = fun p ↦ (P_T (Prod.mk p ⁻¹' S_ev)).toReal :=
      funext fun p ↦ measureReal_def P_T (Prod.mk p ⁻¹' S_ev)
    rwa [hEq]
  have hE_cov_meas : MeasurableSet {p : Ω₁ × (Fin m → α × ℝ) | |Φ p - α_cov| ≤ B_rhs} :=
    (continuous_abs.measurable.comp (hprob_meas.sub measurable_const)) measurableSet_Iic
  refine measureReal_prod_ge_of_ae_slice_ge hE_cov_meas (ae_of_all P₁ fun ω₁ ↦ ?_)
  have hf_meas_ω : Measurable (fInit ω₁) :=
    hfInit_joint.comp (measurable_const.prodMk measurable_id)
  exact (thm_PI_coverage_cond hshift hcomp hm₀ hf_meas_ω (hfInit_pos ω₁) hatom hwHat_meas
    hwHat_nn hwHat_le hα_0 hα_1 hm ht).trans (measureReal_mono fun _ h ↦ h)

/-- Symmetric prediction-interval formulation of Theorem `thm:PI_coverage`: connects the coverage
error of `alg1PredInterval m₀ wHat α_cov fInit dS2` directly to `thm_PI_coverage_cond`. -/
theorem thm_PI_coverage_predInterval {α : Type*} [MeasurableSpace α]
    {P_S P_T : Measure (α × ℝ)} {κ : Kernel α ℝ} [IsMarkovKernel κ]
    {w₀ wHat m₀ fInit : α → ℝ} {W W' α_cov t : ℝ} {m : ℕ}
    (hshift : IsCovariateShift P_S P_T w₀ W) (hcomp : P_S = (P_S.map Prod.fst) ⊗ₘ κ)
    (hm₀ : Measurable m₀) (hfInit : Measurable fInit) (hfInit_pos : ∀ x, 0 < fInit x)
    (hatom : ∀ᵐ x ∂(P_S.map Prod.fst), ∀ c : ℝ, 0 ≤ c →
      (κ x).real {y : ℝ | (y - m₀ x) ^ 2 = c} = 0)
    (hwHat_meas : Measurable wHat) (hwHat_nn : ∀ x, 0 ≤ wHat x) (hwHat_le : ∀ x, wHat x ≤ W')
    (hα_0 : 0 ≤ α_cov) (hα_1 : α_cov ≤ 1) (hm : 0 < m) (ht : 0 ≤ t) :
    1 - 2 * Real.exp (-t) ≤
      (Measure.pi fun _ : Fin m ↦ P_S).real
        {dS2 : Fin m → α × ℝ |
          |P_T.real {z : α × ℝ | z.2 ∈ alg1PredInterval m₀ wHat α_cov fInit dS2 z.1} -
            (1 - α_cov)| ≤
            (∫ z, |wHat z.1 - w₀ z.1| ∂P_S) + (2 * W + W') * √(t / (2 * (m : ℝ))) +
              W' / (m : ℝ) + √(2 * (96 * W) ^ 2 / (2 * (m : ℝ)))} := by
  have : IsProbabilityMeasure P_S := hshift.isProbabilityMeasure_source
  have : IsProbabilityMeasure P_T := hshift.isProbabilityMeasure_target
  refine (thm_PI_coverage_cond hshift hcomp hm₀ hfInit hfInit_pos hatom hwHat_meas hwHat_nn
    hwHat_le hα_0 hα_1 hm ht).trans (measureReal_mono fun dS2 hdS2 ↦ ?_)
  let lam := alg1ShrinkageLevel m₀ wHat α_cov fInit dS2
  have hrad_nn : ∀ x, 0 ≤ lam * fInit x := fun x ↦
    mul_nonneg (alg1ShrinkageLevel_nonneg _ _ _ _ _) (hfInit_pos x).le
  have hset_eq : {z : α × ℝ | z.2 ∈ alg1PredInterval m₀ wHat α_cov fInit dS2 z.1} =
      {z : α × ℝ | lam * fInit z.1 < resSq m₀ z}ᶜ := by
    ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_compl_iff, alg1PredInterval_def, not_lt]
    exact mem_symmetricPredInterval_iff (m := m₀) (r := fun x' ↦ lam * fInit x') (hrad_nn x)
  have hmisc_meas : MeasurableSet {z : α × ℝ | lam * fInit z.1 < resSq m₀ z} :=
    measurableSet_lt (measurable_const.mul (hfInit.comp measurable_fst)) (measurable_resSq hm₀)
  have hcov_eq : P_T.real {z : α × ℝ | z.2 ∈ alg1PredInterval m₀ wHat α_cov fInit dS2 z.1} =
      1 - P_T.real {z : α × ℝ | lam * fInit z.1 < resSq m₀ z} := by
    rw [hset_eq, measureReal_compl hmisc_meas, probReal_univ]
  rw [Set.mem_ofPred_eq, hcov_eq,
    show (1 - P_T.real {z : α × ℝ | lam * fInit z.1 < resSq m₀ z}) - (1 - α_cov) =
      -(P_T.real {z : α × ℝ | lam * fInit z.1 < resSq m₀ z} - α_cov) by ring, abs_neg]
  exact hdS2

end CoverageTheorem

end

end Papers.arxiv_2405_10302
