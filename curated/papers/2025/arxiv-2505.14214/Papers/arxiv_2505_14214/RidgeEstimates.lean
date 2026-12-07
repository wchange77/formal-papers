module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattes Mollenhauer, Nicole Mücke, Dimitri
   Meunier, Arthur Gretton, "Regularized least squares learning with heavy-tailed noise is
   minimax optimal", arXiv:2505.14214 (v1), https://arxiv.org/abs/2505.14214. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14214.Defs

import Papers.arxiv_2505_14214.MiscInequalities
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Deterministic Spectral, Variance, and Conditional-Moment Estimates for Ridge Regression

Shared deterministic spectral bias and weighted-residual bounds, exact algebraic variance
decompositions, conditional-moment noise bounds, and product-measure pullback/union-bound helpers
for `arXiv:2505.14214v1`.

## Main Declarations

- `qualFactor`, `qualFactor_def`, `one_le_qualFactor`, `qualFactor_pos`,
  `qualFactor_eq_one_of_le_one`, `qualFactor_eq_one_of_kappa_le_one`, `qualFactor_le_max`,
  `qualFactor_le_max_rpow`, `tikhonov_qualification_le_qualFactor`:
  sharp Tikhonov qualification factor separating the sub-saturation (`ν ≤ 1`) and super-saturation
  (`ν > 1`) regimes.
- `inclusionOp_comp_regInv_eq_regInv_comp_inclusionOp`, `inclusionOp_popRidgeSol_eq`,
  `norm_inclusionOp_popRidgeSol_sub_le`,
  `norm_inclusionOp_popRidgeSol_sub_le_of_nu_le_one_or_kappa_le_one`, `norm_popRidgeSol_le`,
  `abs_popRidgeSol_apply_le`, `ae_abs_popRidgeSol_apply_le`,
  `norm_regCovOp_inv_sqrt_smul_popRidgeSol_le`:
  spectral bias, RKHS norm, pointwise evaluation, and weighted residual bounds under
  `SourceCondition`.
- `empRidgeSol_sub_popRidgeSol_eq`, `empRidgeSol_sub_popRidgeSol_eq_split`,
  `empInclusionAdj_sub_empCovOp_eq`, `integral_sub_smul_featureMap_eq`:
  exact algebraic variance decompositions and feature-map expectation identity.
- `aestronglyMeasurable_noise_smul`, `memLp_noise_smul`, `integral_noise_smul_eq_zero`,
  `integral_norm_noise_smul_sq_le`, `integral_norm_noise_smul_pow_le`:
  conditional-moment noise bounds under `MomentCondition`.
- `measurePreserving_sampleCovars`, `one_sub_le_measureReal_inter_two`,
  `one_sub_le_measureReal_inter_three`, `one_sub_le_measureReal_inter_of_compl`:
  sample-measure pushforward and union-bound helpers.

## Source Correspondence (`arXiv:2505.14214v1`)

- Qualification repair (`appendix.tex:345–349`, `595–629`, `671–681`, `704–708`,
  `\label{lem:qualification}`): `qualFactor`, `tikhonov_qualification_le_qualFactor`,
  `norm_inclusionOp_popRidgeSol_sub_le`, `norm_regCovOp_inv_sqrt_smul_popRidgeSol_le`.
- RKHS norm and pointwise bounds on `f_α` (`appendix.tex:208–228`, `517–525`):
  `norm_popRidgeSol_le`, `abs_popRidgeSol_apply_le`, `ae_abs_popRidgeSol_apply_le`.
- Algebraic variance decompositions (`appendix.tex:95–122`, `439–496`):
  `empRidgeSol_sub_popRidgeSol_eq`, `empRidgeSol_sub_popRidgeSol_eq_split`,
  `empInclusionAdj_sub_empCovOp_eq`, `integral_sub_smul_featureMap_eq`.
- Conditional-moment noise bounds (`appendix.tex:276–285`, `557–574`):
  `integral_noise_smul_eq_zero`, `integral_norm_noise_smul_sq_le`,
  `integral_norm_noise_smul_pow_le`.

All results in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_14214

open TopologicalSpace MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### 1. Sharp Tikhonov Qualification Factor -/

section QualificationFactor

/-- Sharp Tikhonov qualification factor: `1` for `ν ≤ 1`, and `max 1 (κ ^ (2 * (ν - 1)))`
for `ν > 1`. -/
noncomputable def qualFactor (κ ν : ℝ) : ℝ :=
  if ν ≤ 1 then 1 else max 1 (κ ^ (2 * (ν - 1)))

/-- Definitional formula for `qualFactor`. -/
theorem qualFactor_def (κ ν : ℝ) :
    qualFactor κ ν = if ν ≤ 1 then 1 else max 1 (κ ^ (2 * (ν - 1))) := by rfl

theorem one_le_qualFactor (κ ν : ℝ) : 1 ≤ qualFactor κ ν := by
  rw [qualFactor_def]
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem qualFactor_pos (κ ν : ℝ) : 0 < qualFactor κ ν :=
  zero_lt_one.trans_le (one_le_qualFactor κ ν)

theorem qualFactor_eq_one_of_le_one {κ ν : ℝ} (hν : ν ≤ 1) : qualFactor κ ν = 1 := by
  rw [qualFactor_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hν).elim

theorem qualFactor_eq_one_of_kappa_le_one {κ ν : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    qualFactor κ ν = 1 := by
  rw [qualFactor_def]
  split_ifs with hν
  · rfl
  · exact max_eq_left (Real.rpow_le_one hκ0 hκ1 (by linarith))

theorem qualFactor_eq_one_of_nu_le_one_or_kappa_le_one {κ ν : ℝ} (hκ : 0 ≤ κ)
    (h : ν ≤ 1 ∨ κ ≤ 1) : qualFactor κ ν = 1 := by
  rcases h with hν | hκ1
  · exact qualFactor_eq_one_of_le_one hν
  · exact qualFactor_eq_one_of_kappa_le_one hκ hκ1

theorem qualFactor_le_max {κ ν : ℝ} (_hκ : 0 ≤ κ) :
    qualFactor κ ν ≤ max 1 (κ ^ (2 * (ν - 1))) := by
  rw [qualFactor_def]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem qualFactor_le_max_rpow {κ ν : ℝ} (hκ : 0 ≤ κ) (_hν : (1 / 2 : ℝ) ≤ ν) :
    qualFactor κ ν ≤ max (κ ^ (2 * ν)) 1 := by
  rcases le_or_gt ν 1 with hν1 | hν1
  · rw [qualFactor_eq_one_of_le_one hν1]
    exact le_max_right _ _
  · rcases le_or_gt κ 1 with hκ1 | hκ1
    · rw [qualFactor_eq_one_of_kappa_le_one hκ hκ1]
      exact le_max_right _ _
    · rw [qualFactor_def, ite_eq_right_iff.mpr fun h ↦ (hν1.not_ge h).elim]
      refine max_le (le_max_right _ _) ?_
      exact (Real.rpow_le_rpow_of_exponent_le hκ1.le (by linarith)).trans (le_max_left _ _)

/-- Sharp pointwise Tikhonov regularization qualification bound with `qualFactor κ ν`. -/
theorem tikhonov_qualification_le_qualFactor {α ν κ t : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hκ : 0 ≤ κ) (ht : t ∈ Set.Icc (0 : ℝ) (κ ^ 2)) :
    α * t ^ ν / (t + α) ≤ qualFactor κ ν * α ^ min ν 1 := by
  rcases le_or_gt ν 1 with hν1 | hν1
  · rw [qualFactor_eq_one_of_le_one hν1, one_mul]
    exact tikhonov_qualification_le_of_nu_le_one_or_kappa_le_one hα hν hκ (Or.inl hν1) ht
  · rw [qualFactor_def, ite_eq_right_iff.mpr fun h ↦ (hν1.not_ge h).elim]
    exact tikhonov_qualification_le hα hν hκ ht

end QualificationFactor

/-! ### 2. Spectral Bias, RKHS Norm, and Weighted Residual Bounds -/

section SpectralBounds

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] [MeasurableSpace X] {π : Measure X} {κ : ℝ}

/-- Intertwining identity `I_π (C_π + α I)^{-1} = (T_π + α I)^{-1} I_π` for `α > 0`. -/
theorem inclusionOp_comp_regInv_eq_regInv_comp_inclusionOp [IsFiniteMeasure π]
    (hK : KernelAssumption H π κ) {α : ℝ} (hα : 0 < α) :
    inclusionOp H π hK ∘L ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) =
      ((integralOp H π hK + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) ∘L
        inclusionOp H π hK := by
  let I := inclusionOp H π hK
  let A := covOp H π hK + α • ContinuousLinearMap.id ℝ H
  let B := integralOp H π hK + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)
  have hinter : I ∘L A = B ∘L I := by
    ext f
    simp [I, A, B, covOp_def, integralOp_def]
  calc
    I ∘L (A ^ (-1 : ℝ))
        = (ContinuousLinearMap.id ℝ (Lp ℝ 2 π) ∘L I) ∘L (A ^ (-1 : ℝ)) := by
          rw [ContinuousLinearMap.id_comp]
    _ = (((B ^ (-1 : ℝ)) ∘L B) ∘L I) ∘L (A ^ (-1 : ℝ)) := by
          rw [rpow_neg_one_comp_add_smul_id (integralOp_nonneg hK) hα]
    _ = (B ^ (-1 : ℝ)) ∘L ((B ∘L I) ∘L (A ^ (-1 : ℝ))) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (B ^ (-1 : ℝ)) ∘L ((I ∘L A) ∘L (A ^ (-1 : ℝ))) := by rw [← hinter]
    _ = (B ^ (-1 : ℝ)) ∘L (I ∘L (A ∘L (A ^ (-1 : ℝ)))) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (B ^ (-1 : ℝ)) ∘L I := by
          rw [comp_rpow_neg_one_add_smul_id (covOp_nonneg hK) hα, ContinuousLinearMap.comp_id]

/-- Adjoint intertwining `(C_π + α I)^s I_π* = I_π* (T_π + α I)^s` for any real power `s`. -/
private theorem regCovOp_rpow_comp_inclusionOp_adjoint_eq [IsFiniteMeasure π]
    (hK : KernelAssumption H π κ) {α : ℝ} (hα : 0 < α) (s : ℝ) :
    ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ s) ∘L ((inclusionOp H π hK)†) =
      ((inclusionOp H π hK)†) ∘L
        ((integralOp H π hK + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ s) := by
  let A := covOp H π hK + α • ContinuousLinearMap.id ℝ H
  let B := integralOp H π hK + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)
  have hA_sp := isStrictlyPositive_add_smul_id (covOp_nonneg hK) hα
  have hB_sp := isStrictlyPositive_add_smul_id (integralOp_nonneg hK) hα
  have hA_sa : IsSelfAdjoint A :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA_sp.nonneg).isSelfAdjoint
  have hB_sa : IsSelfAdjoint B :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hB_sp.nonneg).isSelfAdjoint
  have hinter : (inclusionOp H π hK)† ∘L B = A ∘L (inclusionOp H π hK)† := by
    ext g
    simp [A, B, covOp_def, integralOp_def]
  have hinter_star : (inclusionOp H π hK)† ∘L star B = star A ∘L (inclusionOp H π hK)† := by
    simpa [hA_sa.star_eq, hB_sa.star_eq] using hinter
  have hcontB : ContinuousOn (fun r : ℝ ↦ r ^ s) (spectrum ℝ B) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (IsStrictlyPositive.spectrum_pos hB_sp hr).ne'
  have hcontA : ContinuousOn (fun r : ℝ ↦ r ^ s) (spectrum ℝ A) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (IsStrictlyPositive.spectrum_pos hA_sp hr).ne'
  rw [CFC.rpow_eq_cfc_real hA_sp.nonneg, CFC.rpow_eq_cfc_real hB_sp.nonneg]
  exact ((inclusionOp H π hK)†).comp_cfc_eq_cfc_comp hinter hinter_star (fun r : ℝ ↦ r ^ s)
    hcontB hcontA hB_sa hA_sa |>.symm

/-- Spectral representation `I_π f_α = T_π (T_π + α I)^{-1} f_*`. -/
theorem inclusionOp_popRidgeSol_eq [IsFiniteMeasure π] (hK : KernelAssumption H π κ)
    (fStarLp : Lp ℝ 2 π) {α : ℝ} (hα : 0 < α) :
    inclusionOp H π hK (popRidgeSol H π hK fStarLp α) =
      (integralOp H π hK ∘L
        ((integralOp H π hK + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ))) fStarLp := by
  let T := integralOp H π hK
  let B := T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)
  have hB_sp := isStrictlyPositive_add_smul_id (integralOp_nonneg hK) hα
  have hB_sa : IsSelfAdjoint B :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hB_sp.nonneg).isSelfAdjoint
  have hcomm : T ∘L B = B ∘L T := by
    ext g
    simp [B, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  have hcomm_star : T ∘L star B = star B ∘L T := by
    simpa [hB_sa.star_eq] using hcomm
  have hcontB : ContinuousOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (spectrum ℝ B) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl (IsStrictlyPositive.spectrum_pos hB_sp hr).ne'
  have hcfc : T ∘L (B ^ (-1 : ℝ)) = (B ^ (-1 : ℝ)) ∘L T := by
    rw [CFC.rpow_eq_cfc_real hB_sp.nonneg]
    exact T.comp_cfc_eq_cfc_comp hcomm hcomm_star (fun r : ℝ ↦ r ^ (-1 : ℝ))
      hcontB hcontB hB_sa hB_sa
  rw [popRidgeSol_def, ← ContinuousLinearMap.comp_apply (inclusionOp H π hK),
    inclusionOp_comp_regInv_eq_regInv_comp_inclusionOp hK hα, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← integralOp_apply]
  change (B ^ (-1 : ℝ)) (T fStarLp) = (T ∘L (B ^ (-1 : ℝ))) fStarLp
  rw [← ContinuousLinearMap.comp_apply, ← hcfc]

private theorem spectrum_integralOp_subset_Icc [IsProbabilityMeasure π]
    (hK : KernelAssumption H π κ) :
    spectrum ℝ (integralOp H π hK) ⊆ Set.Icc (0 : ℝ) (κ ^ 2) := by
  intro t ht
  refine ⟨spectrum_nonneg_of_nonneg (integralOp_nonneg hK) ht, ?_⟩
  have hle : t ≤ ‖t‖ := Real.le_norm_self t
  have hspec : ‖t‖ ≤ ‖integralOp H π hK‖ * ‖(1 : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π)‖ :=
    spectrum.norm_le_norm_mul_of_mem ht
  have hid : ‖(1 : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact hle.trans (hspec.trans (mul_le_of_le_one_right (norm_nonneg _) hid |>.trans
    (norm_integralOp_le hK)))

private theorem integralOp_add_smul_id_rpow_eq_cfc [IsFiniteMeasure π]
    (hK : KernelAssumption H π κ) {α : ℝ} (hα : 0 < α) (s : ℝ) :
    (integralOp H π hK + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ s =
      cfc (fun t : ℝ ↦ (t + α) ^ s) (integralOp H π hK) := by
  let T := integralOp H π hK
  have hT := integralOp_nonneg hK
  have hT_sa := isSelfAdjoint_integralOp hK
  have hB_eq : T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π) = cfc (fun t : ℝ ↦ t + α) T := by
    change T + α • (1 : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π) = cfc (fun t : ℝ ↦ t + α) T
    symm
    calc
      cfc (fun t : ℝ ↦ t + α) T
          = cfc (fun t : ℝ ↦ id t + α) T := rfl
      _ = cfc id T + algebraMap ℝ _ α := cfc_add_const α id T continuousOn_id hT_sa
      _ = T + α • 1 := by rw [cfc_id ℝ T, Algebra.algebraMap_eq_smul_one]
  have hB_sp := isStrictlyPositive_add_smul_id hT hα
  have hcont_add : ContinuousOn (fun t : ℝ ↦ t + α) (spectrum ℝ T) :=
    continuousOn_id.add continuousOn_const
  have hcont_rpow :
      ContinuousOn (fun u : ℝ ↦ u ^ s) ((fun t : ℝ ↦ t + α) '' spectrum ℝ T) := by
    refine continuousOn_id.rpow_const ?_
    rintro u ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hT ht
    exact Or.inl (ne_of_gt (show (0 : ℝ) < id (t + α) from add_pos_of_nonneg_of_pos ht0 hα))
  rw [CFC.rpow_eq_cfc_real hB_sp.nonneg, hB_eq, cfc_comp' _ _ T hcont_rpow hcont_add hT_sa]

/-- Spectral bias bound under `SourceCondition H π hK fStar ν R`:
`‖I_π f_α - f_*‖_{L²(π)} ≤ R * qualFactor κ ν * α ^ min ν 1`. -/
theorem norm_inclusionOp_popRidgeSol_sub_le [IsProbabilityMeasure π]
    {hK : KernelAssumption H π κ} {fStar : X → ℝ} {ν R : ℝ}
    (hS : SourceCondition H π hK fStar ν R) {α : ℝ} (hα : 0 < α) :
    ‖inclusionOp H π hK (popRidgeSol H π hK (hS.memLp_two.toLp fStar) α) -
        hS.memLp_two.toLp fStar‖ ≤
      R * qualFactor κ ν * α ^ min ν 1 := by
  obtain ⟨hf2, hsrc⟩ := ((sourceCondition_iff hK fStar ν R).mp hS).2.2
  obtain ⟨g, hg_norm, hg_eq⟩ := (mem_sourceSet_iff hK).mp hsrc
  have hν_pos : 0 < ν := by linarith [hS.nu_ge_half]
  let T := integralOp H π hK
  have hT := integralOp_nonneg hK
  have hT_sa := isSelfAdjoint_integralOp hK
  have hT_rpow : T ^ ν = cfc (fun t : ℝ ↦ t ^ ν) T := CFC.rpow_eq_cfc_real hT
  have hB_rpow := integralOp_add_smul_id_rpow_eq_cfc hK hα (-1 : ℝ)
  have hcont_id : ContinuousOn (fun t : ℝ ↦ t) (spectrum ℝ T) := continuousOn_id
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (t + α) ^ (-1 : ℝ)) (spectrum ℝ T) :=
    (continuousOn_id.add continuousOn_const).rpow_const fun t ht ↦
      Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hT ht) hα))
  have hcont_rpow : ContinuousOn (fun t : ℝ ↦ t ^ ν) (spectrum ℝ T) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν_pos.le
  have hop_eq :
      (T ∘L ((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) - 1) ∘L (T ^ ν) =
        cfc (fun t : ℝ ↦ (t * (t + α) ^ (-1 : ℝ) - 1) * t ^ ν) T := by
    change (T * ((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) - 1) *
      (T ^ ν) = _
    symm
    rw [cfc_mul (fun t ↦ t * (t + α) ^ (-1 : ℝ) - 1) (fun t ↦ t ^ ν) T
      ((hcont_id.mul hcont_inv).sub continuousOn_const) hcont_rpow,
      cfc_sub (fun t ↦ t * (t + α) ^ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)) T
        (hcont_id.mul hcont_inv) continuousOn_const,
      cfc_mul (fun t ↦ t) (fun t ↦ (t + α) ^ (-1 : ℝ)) T hcont_id hcont_inv,
      cfc_id' ℝ (a := T) (ha := hT_sa), cfc_const (1 : ℝ) T hT_sa, map_one,
      ← hB_rpow, ← hT_rpow]
  have hop_norm :
      ‖(T ∘L ((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) - 1) ∘L (T ^ ν)‖ ≤
        qualFactor κ ν * α ^ min ν 1 := by
    rw [hop_eq]
    refine norm_cfc_le
      (mul_nonneg (qualFactor_pos κ ν).le (Real.rpow_nonneg hα.le _)) fun t ht ↦ ?_
    have ht_icc := spectrum_integralOp_subset_Icc hK ht
    have hden_pos : 0 < t + α := by linarith [ht_icc.1]
    have hrew : (t * (t + α) ^ (-1 : ℝ) - 1) * t ^ ν = -(α * t ^ ν / (t + α)) := by
      rw [Real.rpow_neg_one]
      field_simp [hden_pos.ne']
      ring
    rw [hrew, norm_neg, Real.norm_of_nonneg
      (div_nonneg (mul_nonneg hα.le (Real.rpow_nonneg ht_icc.1 ν)) hden_pos.le)]
    exact tikhonov_qualification_le_qualFactor hα hν_pos hK.kappa_nonneg ht_icc
  have hvec_eq :
      inclusionOp H π hK (popRidgeSol H π hK (hS.memLp_two.toLp fStar) α) -
          hS.memLp_two.toLp fStar =
        ((T ∘L ((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) - 1) ∘L
          (T ^ ν)) g := by
    have hf_eq : hS.memLp_two.toLp fStar = (T ^ ν) g := hg_eq
    rw [inclusionOp_popRidgeSol_eq hK _ hα, hf_eq]
    rfl
  rw [hvec_eq]
  calc
    ‖((T ∘L ((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) - 1) ∘L (T ^ ν)) g‖
        ≤ ‖(T ∘L ((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) - 1) ∘L
            (T ^ ν)‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (qualFactor κ ν * α ^ min ν 1) * R :=
        mul_le_mul hop_norm hg_norm (norm_nonneg _)
          (mul_nonneg (qualFactor_pos κ ν).le (Real.rpow_nonneg hα.le _))
    _ = R * qualFactor κ ν * α ^ min ν 1 := by ring

/-- Constant-`1` specialization of `norm_inclusionOp_popRidgeSol_sub_le` when `ν ≤ 1 ∨ κ ≤ 1`. -/
theorem norm_inclusionOp_popRidgeSol_sub_le_of_nu_le_one_or_kappa_le_one [IsProbabilityMeasure π]
    {hK : KernelAssumption H π κ} {fStar : X → ℝ} {ν R : ℝ}
    (hS : SourceCondition H π hK fStar ν R) {α : ℝ} (hα : 0 < α)
    (h : ν ≤ 1 ∨ κ ≤ 1) :
    ‖inclusionOp H π hK (popRidgeSol H π hK (hS.memLp_two.toLp fStar) α) -
        hS.memLp_two.toLp fStar‖ ≤
      R * α ^ min ν 1 := by
  simpa only [qualFactor_eq_one_of_nu_le_one_or_kappa_le_one hK.kappa_nonneg h, mul_one] using
    norm_inclusionOp_popRidgeSol_sub_le hS hα

/-- RKHS norm bound on the population ridge solution: `‖f_α‖_H ≤ R * κ ^ (2 * ν - 1)`. -/
theorem norm_popRidgeSol_le [IsProbabilityMeasure π]
    {hK : KernelAssumption H π κ} {fStar : X → ℝ} {ν R : ℝ}
    (hS : SourceCondition H π hK fStar ν R) {α : ℝ} (hα : 0 < α) :
    ‖popRidgeSol H π hK (hS.memLp_two.toLp fStar) α‖ ≤ R * κ ^ (2 * ν - 1) := by
  obtain ⟨hf2, hsrc⟩ := ((sourceCondition_iff hK fStar ν R).mp hS).2.2
  obtain ⟨g, hg_norm, hg_eq⟩ := (mem_sourceSet_iff hK).mp hsrc
  have hν_half : (1 / 2 : ℝ) ≤ ν := hS.nu_ge_half
  have hν_pos : 0 < ν := by linarith
  let T := integralOp H π hK
  have hT := integralOp_nonneg hK
  have hT_half : T ^ (1 / 2 : ℝ) = cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) T := CFC.rpow_eq_cfc_real hT
  have hT_nu : T ^ ν = cfc (fun t : ℝ ↦ t ^ ν) T := CFC.rpow_eq_cfc_real hT
  have hB_rpow := integralOp_add_smul_id_rpow_eq_cfc hK hα (-1 : ℝ)
  have hcont_half : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (spectrum ℝ T) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (t + α) ^ (-1 : ℝ)) (spectrum ℝ T) :=
    (continuousOn_id.add continuousOn_const).rpow_const fun t ht ↦
      Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hT ht) hα))
  have hcont_nu : ContinuousOn (fun t : ℝ ↦ t ^ ν) (spectrum ℝ T) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν_pos.le
  have hop_eq :
      (T ^ (1 / 2 : ℝ)) ∘L ((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) ∘L
          (T ^ ν) =
        cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * (t + α) ^ (-1 : ℝ) * t ^ ν) T := by
    change (T ^ (1 / 2 : ℝ)) * (((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) *
      (T ^ ν)) = _
    symm
    rw [cfc_mul (fun t ↦ t ^ (1 / 2 : ℝ) * (t + α) ^ (-1 : ℝ)) (fun t ↦ t ^ ν) T
      (hcont_half.mul hcont_inv) hcont_nu,
      cfc_mul (fun t ↦ t ^ (1 / 2 : ℝ)) (fun t ↦ (t + α) ^ (-1 : ℝ)) T hcont_half hcont_inv,
      ← hT_half, ← hB_rpow, ← hT_nu, mul_assoc]
  have hop_norm :
      ‖(T ^ (1 / 2 : ℝ)) ∘L ((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) ∘L
          (T ^ ν)‖ ≤ κ ^ (2 * ν - 1) := by
    rw [hop_eq]
    refine norm_cfc_le (Real.rpow_nonneg hK.kappa_nonneg _) fun t ht ↦ ?_
    have ht_icc := spectrum_integralOp_subset_Icc hK ht
    have hden_pos : 0 < t + α := by linarith [ht_icc.1]
    have hpow_eq : t ^ (1 / 2 : ℝ) * t ^ ν = t ^ (ν + 1 / 2) := by
      rcases ht_icc.1.eq_or_lt with rfl | ht0
      · have hpos : (0 : ℝ) < ν + 1 / 2 := by linarith
        rw [Real.zero_rpow (by norm_num), zero_mul, Real.zero_rpow hpos.ne']
      · rw [← Real.rpow_add ht0, add_comm]
    have hrew : t ^ (1 / 2 : ℝ) * (t + α) ^ (-1 : ℝ) * t ^ ν = t ^ (ν + 1 / 2) / (t + α) := by
      rw [Real.rpow_neg_one, mul_right_comm, hpow_eq, ← div_eq_mul_inv]
    rw [hrew, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht_icc.1 _) hden_pos.le)]
    exact rpow_add_half_div_add_le hα hν_half hK.kappa_nonneg ht_icc
  have hvec_eq :
      popRidgeSol H π hK (hS.memLp_two.toLp fStar) α =
        inclusionAdjointPolarU H π hK
          (((T ^ (1 / 2 : ℝ)) ∘L
            ((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) ∘L (T ^ ν)) g) := by
    have hf_eq : hS.memLp_two.toLp fStar = (T ^ ν) g := hg_eq
    rw [popRidgeSol_def, hf_eq, ← ContinuousLinearMap.comp_apply
      ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)),
      regCovOp_rpow_comp_inclusionOp_adjoint_eq hK hα (-1 : ℝ),
      ContinuousLinearMap.comp_apply, inclusionOp_adjoint_eq_polar hK]
    rfl
  rw [hvec_eq]
  calc
    ‖inclusionAdjointPolarU H π hK
        (((T ^ (1 / 2 : ℝ)) ∘L
          ((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) ∘L (T ^ ν)) g)‖
        ≤ ‖inclusionAdjointPolarU H π hK‖ *
            ‖((T ^ (1 / 2 : ℝ)) ∘L
              ((T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)) ^ (-1 : ℝ)) ∘L (T ^ ν)) g‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * (κ ^ (2 * ν - 1) * R) :=
        mul_le_mul (norm_inclusionAdjointPolarU_le hK)
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hop_norm hg_norm (norm_nonneg _) (Real.rpow_nonneg hK.kappa_nonneg _)))
          (norm_nonneg _) zero_le_one
    _ = R * κ ^ (2 * ν - 1) := by ring

/-- Pointwise evaluation bound on `f_α`: if `‖featureMap H x‖ ≤ κ`, then
`|f_α(x)| ≤ R * κ ^ (2 * ν)`. -/
theorem abs_popRidgeSol_apply_le [IsProbabilityMeasure π]
    {hK : KernelAssumption H π κ} {fStar : X → ℝ} {ν R : ℝ}
    (hS : SourceCondition H π hK fStar ν R) {α : ℝ} (hα : 0 < α)
    {x : X} (hx : ‖featureMap H x‖ ≤ κ) :
    |popRidgeSol H π hK (hS.memLp_two.toLp fStar) α x| ≤ R * κ ^ (2 * ν) := by
  have h_inner : |popRidgeSol H π hK (hS.memLp_two.toLp fStar) α x| ≤
      ‖popRidgeSol H π hK (hS.memLp_two.toLp fStar) α‖ * ‖featureMap H x‖ := by
    rw [← inner_featureMap _ x]
    exact abs_real_inner_le_norm _ _
  have hmul :
      ‖popRidgeSol H π hK (hS.memLp_two.toLp fStar) α‖ * ‖featureMap H x‖ ≤
        (R * κ ^ (2 * ν - 1)) * κ :=
    mul_le_mul (norm_popRidgeSol_le hS hα) hx (norm_nonneg _)
      (mul_nonneg hS.R_pos.le (Real.rpow_nonneg hK.kappa_nonneg _))
  refine h_inner.trans (hmul.trans_eq ?_)
  rcases hK.kappa_nonneg.eq_or_lt with rfl | hκ_pos
  · have h2ν : (0 : ℝ) < 2 * ν := by linarith [hS.nu_ge_half]
    simp [Real.zero_rpow h2ν.ne']
  · conv_lhs => rhs; rw [← Real.rpow_one κ]
    rw [mul_assoc, ← Real.rpow_add hκ_pos]
    congr 2
    ring

/-- Almost-everywhere pointwise bound `|f_α(x)| ≤ R * κ ^ (2 * ν)` under `π`. -/
theorem ae_abs_popRidgeSol_apply_le [IsProbabilityMeasure π]
    {hK : KernelAssumption H π κ} {fStar : X → ℝ} {ν R : ℝ}
    (hS : SourceCondition H π hK fStar ν R) {α : ℝ} (hα : 0 < α) :
    ∀ᵐ x ∂π, |popRidgeSol H π hK (hS.memLp_two.toLp fStar) α x| ≤ R * κ ^ (2 * ν) := by
  filter_upwards [hK.ae_norm_featureMap_le] with x hx
  exact abs_popRidgeSol_apply_le hS hα hx

/-- Weighted residual identity `I_π* f_* - C_π f_α = α f_α`. -/
theorem adjoint_inclusionOp_sub_covOp_popRidgeSol_eq [IsFiniteMeasure π]
    (hK : KernelAssumption H π κ) (fStarLp : Lp ℝ 2 π) {α : ℝ} (hα : 0 < α) :
    ((inclusionOp H π hK)†) fStarLp - covOp H π hK (popRidgeSol H π hK fStarLp α) =
      α • popRidgeSol H π hK fStarLp α := by
  rw [smul_popRidgeSol_eq hK fStarLp hα, map_sub, covOp_apply_eq_adjoint_inclusionOp]

/-- Weighted residual bound
`‖α • (C_π + α I)^{-1/2} f_α‖_H ≤ R * qualFactor κ ν * α ^ min ν 1`. -/
theorem norm_regCovOp_inv_sqrt_smul_popRidgeSol_le [IsProbabilityMeasure π]
    {hK : KernelAssumption H π κ} {fStar : X → ℝ} {ν R : ℝ}
    (hS : SourceCondition H π hK fStar ν R) {α : ℝ} (hα : 0 < α) :
    ‖α • ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ)))
        (popRidgeSol H π hK (hS.memLp_two.toLp fStar) α)‖ ≤
      R * qualFactor κ ν * α ^ min ν 1 := by
  obtain ⟨hf2, hsrc⟩ := ((sourceCondition_iff hK fStar ν R).mp hS).2.2
  obtain ⟨g, hg_norm, hg_eq⟩ := (mem_sourceSet_iff hK).mp hsrc
  have hν_pos : 0 < ν := by linarith [hS.nu_ge_half]
  let T := integralOp H π hK
  let B := T + α • ContinuousLinearMap.id ℝ (Lp ℝ 2 π)
  have hT := integralOp_nonneg hK
  have hT_half : T ^ (1 / 2 : ℝ) = cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) T := CFC.rpow_eq_cfc_real hT
  have hT_nu : T ^ ν = cfc (fun t : ℝ ↦ t ^ ν) T := CFC.rpow_eq_cfc_real hT
  have hB_half := integralOp_add_smul_id_rpow_eq_cfc hK hα (-(1 / 2 : ℝ))
  have hB_inv := integralOp_add_smul_id_rpow_eq_cfc hK hα (-1 : ℝ)
  have hcont_half : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (spectrum ℝ T) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hcont_nhalf : ContinuousOn (fun t : ℝ ↦ (t + α) ^ (-(1 / 2 : ℝ))) (spectrum ℝ T) :=
    (continuousOn_id.add continuousOn_const).rpow_const fun t ht ↦
      Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hT ht) hα))
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (t + α) ^ (-1 : ℝ)) (spectrum ℝ T) :=
    (continuousOn_id.add continuousOn_const).rpow_const fun t ht ↦
      Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (spectrum_nonneg_of_nonneg hT ht) hα))
  have hcont_nu : ContinuousOn (fun t : ℝ ↦ t ^ ν) (spectrum ℝ T) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hν_pos.le
  have hop_eq :
      α • ((T ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ))) ∘L (B ^ (-1 : ℝ)) ∘L (T ^ ν)) =
        cfc (fun t : ℝ ↦
          α * (t ^ (1 / 2 : ℝ) * (t + α) ^ (-(1 / 2 : ℝ)) * (t + α) ^ (-1 : ℝ) * t ^ ν))
          T := by
    change α • ((T ^ (1 / 2 : ℝ)) * ((B ^ (-(1 / 2 : ℝ))) * ((B ^ (-1 : ℝ)) * (T ^ ν)))) = _
    symm
    rw [cfc_const_mul α
      (fun t ↦ t ^ (1 / 2 : ℝ) * (t + α) ^ (-(1 / 2 : ℝ)) * (t + α) ^ (-1 : ℝ) * t ^ ν) T
      (((hcont_half.mul hcont_nhalf).mul hcont_inv).mul hcont_nu),
      cfc_mul (fun t ↦ t ^ (1 / 2 : ℝ) * (t + α) ^ (-(1 / 2 : ℝ)) * (t + α) ^ (-1 : ℝ))
        (fun t ↦ t ^ ν) T ((hcont_half.mul hcont_nhalf).mul hcont_inv) hcont_nu,
      cfc_mul (fun t ↦ t ^ (1 / 2 : ℝ) * (t + α) ^ (-(1 / 2 : ℝ)))
        (fun t ↦ (t + α) ^ (-1 : ℝ)) T (hcont_half.mul hcont_nhalf) hcont_inv,
      cfc_mul (fun t ↦ t ^ (1 / 2 : ℝ)) (fun t ↦ (t + α) ^ (-(1 / 2 : ℝ))) T
        hcont_half hcont_nhalf,
      ← hT_half, ← hB_half, ← hB_inv, ← hT_nu, mul_assoc, mul_assoc]
  have hop_norm :
      ‖α • ((T ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ))) ∘L (B ^ (-1 : ℝ)) ∘L (T ^ ν))‖ ≤
        qualFactor κ ν * α ^ min ν 1 := by
    rw [hop_eq]
    refine norm_cfc_le
      (mul_nonneg (qualFactor_pos κ ν).le (Real.rpow_nonneg hα.le _)) fun t ht ↦ ?_
    have ht_icc := spectrum_integralOp_subset_Icc hK ht
    have hden_pos : 0 < t + α := by linarith [ht_icc.1]
    have hrew :
        α * (t ^ (1 / 2 : ℝ) * (t + α) ^ (-(1 / 2 : ℝ)) * (t + α) ^ (-1 : ℝ) * t ^ ν) =
          (α * t ^ ν / (t + α)) * (t ^ (1 / 2 : ℝ) / (t + α) ^ (1 / 2 : ℝ)) := by
      rw [Real.rpow_neg_one, Real.rpow_neg hden_pos.le, ← div_eq_mul_inv]
      ring
    have h1_nn : 0 ≤ α * t ^ ν / (t + α) :=
      div_nonneg (mul_nonneg hα.le (Real.rpow_nonneg ht_icc.1 ν)) hden_pos.le
    have h2_nn : 0 ≤ t ^ (1 / 2 : ℝ) / (t + α) ^ (1 / 2 : ℝ) :=
      div_nonneg (Real.rpow_nonneg ht_icc.1 _) (Real.rpow_nonneg hden_pos.le _)
    have h2_le : t ^ (1 / 2 : ℝ) / (t + α) ^ (1 / 2 : ℝ) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hden_pos _)).mpr
        (Real.rpow_le_rpow ht_icc.1 (by linarith) (by norm_num))
    rw [hrew, Real.norm_of_nonneg (mul_nonneg h1_nn h2_nn)]
    exact (mul_le_of_le_one_right h1_nn h2_le).trans
      (tikhonov_qualification_le_qualFactor hα hν_pos hK.kappa_nonneg ht_icc)
  have hvec_eq :
      α • ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ)))
          (popRidgeSol H π hK (hS.memLp_two.toLp fStar) α) =
        inclusionAdjointPolarU H π hK
          ((α • ((T ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ))) ∘L (B ^ (-1 : ℝ)) ∘L (T ^ ν)))
            g) := by
    have hf_eq : hS.memLp_two.toLp fStar = (T ^ ν) g := hg_eq
    rw [popRidgeSol_def, hf_eq,
      ← ContinuousLinearMap.comp_apply
        ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)),
      regCovOp_rpow_comp_inclusionOp_adjoint_eq hK hα (-1 : ℝ),
      ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply
        ((covOp H π hK + α • ContinuousLinearMap.id ℝ H) ^ (-(1 / 2 : ℝ))),
      regCovOp_rpow_comp_inclusionOp_adjoint_eq hK hα (-(1 / 2 : ℝ)),
      ContinuousLinearMap.comp_apply, inclusionOp_adjoint_eq_polar hK,
      ContinuousLinearMap.comp_apply, ← map_smul (inclusionAdjointPolarU H π hK)]
    rfl
  rw [hvec_eq]
  calc
    ‖inclusionAdjointPolarU H π hK
        ((α • ((T ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ))) ∘L (B ^ (-1 : ℝ)) ∘L (T ^ ν))) g)‖
        ≤ ‖inclusionAdjointPolarU H π hK‖ *
            ‖(α • ((T ^ (1 / 2 : ℝ)) ∘L (B ^ (-(1 / 2 : ℝ))) ∘L (B ^ (-1 : ℝ)) ∘L (T ^ ν)))
              g‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ((qualFactor κ ν * α ^ min ν 1) * R) :=
        mul_le_mul (norm_inclusionAdjointPolarU_le hK)
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hop_norm hg_norm (norm_nonneg _)
              (mul_nonneg (qualFactor_pos κ ν).le (Real.rpow_nonneg hα.le _))))
          (norm_nonneg _) zero_le_one
    _ = R * qualFactor κ ν * α ^ min ν 1 := by ring

end SpectralBounds

/-! ### 3. Exact Algebraic Variance Decompositions -/

section VarianceDecompositions

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- General empirical-minus-reference split for ridge regression. -/
theorem empRidgeSol_sub_eq_split {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ)
    {α : ℝ} (hα : 0 < α) (f : H) :
    empRidgeSol H xs ys α - f =
      ((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))
          (empRhs H xs ys - empCovOp H xs f) -
        α • ((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) f := by
  let B := empCovOp H xs + α • ContinuousLinearMap.id ℝ H
  have hBf : (B ^ (-1 : ℝ)) (B f) = f := by
    simpa [B, ContinuousLinearMap.comp_apply] using
      congr_fun (congr_arg DFunLike.coe
        (rpow_neg_one_comp_add_smul_id (empCovOp_nonneg H xs) hα)) f
  have hB_apply : B f = empCovOp H xs f + α • f := by
    simp [B]
  rw [empRidgeSol_def]
  conv_lhs => rhs; rw [← hBf, hB_apply]
  rw [← map_sub, show empRhs H xs ys - (empCovOp H xs f + α • f) =
    (empRhs H xs ys - empCovOp H xs f) - α • f by abel, map_sub, map_smul]

/-- Exact split of `f̂_α - f_α` into empirical residual and regularized bias terms. -/
theorem empRidgeSol_sub_popRidgeSol_eq_split [MeasurableSpace X] {π : Measure X}
    [IsFiniteMeasure π] {κ : ℝ} (hK : KernelAssumption H π κ) (fStarLp : Lp ℝ 2 π)
    {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ) {α : ℝ} (hα : 0 < α) :
    empRidgeSol H xs ys α - popRidgeSol H π hK fStarLp α =
      ((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))
          (empRhs H xs ys - empCovOp H xs (popRidgeSol H π hK fStarLp α)) -
        α • ((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))
          (popRidgeSol H π hK fStarLp α) :=
  empRidgeSol_sub_eq_split xs ys hα (popRidgeSol H π hK fStarLp α)

/-- Exact variance decomposition `f̂_α - f_α = (Ĉ_π + α I)^{-1} (Δ₁ + Δ₂)`. -/
theorem empRidgeSol_sub_popRidgeSol_eq [MeasurableSpace X] {π : Measure X}
    [IsFiniteMeasure π] {κ : ℝ} (hK : KernelAssumption H π κ) {fStar : X → ℝ}
    (hf : MemLp fStar 2 π) {n : ℕ} (xs : Fin n → X) (ys εs : Fin n → ℝ) {α : ℝ} (hα : 0 < α)
    (hys : ∀ i, ys i = fStar (xs i) + εs i) :
    let fα := popRidgeSol H π hK (hf.toLp fStar) α
    empRidgeSol H xs ys α - fα =
      ((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ))
        ((empInclusionAdj H xs fStar - empCovOp H xs fα -
            (((inclusionOp H π hK)†) (hf.toLp fStar) - covOp H π hK fα)) +
          (n : ℝ)⁻¹ • ∑ i : Fin n, (εs i) • featureMap H (xs i)) := by
  intro fα
  rw [empRidgeSol_sub_popRidgeSol_eq_split hK (hf.toLp fStar) xs ys hα,
    ← map_smul, ← map_sub, empRhs_decomp H xs ys εs fStar hys,
    ← adjoint_inclusionOp_sub_covOp_popRidgeSol_eq hK (hf.toLp fStar) hα]
  congr 1
  abel

/-- Pointwise sample-average representation of `empInclusionAdj H xs fStar - empCovOp H xs f`. -/
theorem empInclusionAdj_sub_empCovOp_eq {n : ℕ} (xs : Fin n → X) (fStar : X → ℝ) (f : H) :
    empInclusionAdj H xs fStar - empCovOp H xs f =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (fStar (xs i) - f (xs i)) • featureMap H (xs i) := by
  simp_rw [empCovOp_apply, empInclusionAdj_apply, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_smul]

/-- Expectation identity `∫ (f_* - f) φ(x) dπ = I_π* f_* - C_π f`. -/
theorem integral_sub_smul_featureMap_eq [SeparableSpace H] [MeasurableSpace X] {π : Measure X}
    [IsFiniteMeasure π] {κ : ℝ} (hK : KernelAssumption H π κ) {fStar : X → ℝ}
    (hf : MemLp fStar 2 π) (f : H) :
    ∫ x, (fStar x - f x) • featureMap H x ∂π =
      ((inclusionOp H π hK)†) (hf.toLp fStar) - covOp H π hK f := by
  rw [covOp_apply_eq_adjoint_inclusionOp, ← map_sub, inclusionOp_adjoint_apply hK]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp fStar) (inclusionOp H π hK f), hf.coeFn_toLp,
    inclusionOp_ae_eq hK f] with x hsub hf_eq hinc_eq
  rw [hsub, Pi.sub_apply, hf_eq, hinc_eq]

end VarianceDecompositions

/-! ### 4. Conditional-Moment Noise Bounds -/

section ConditionalMomentBounds

variable {Ω X H : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {P : Measure Ω} {π : Measure X} {covar : Ω → X} {ε : Ω → ℝ} {σ Q : ℝ} {q : ℕ}

private theorem aestronglyMeasurable_comap_comp {F : Type*} [TopologicalSpace F]
    (hcov : Measurable covar) (hmap : Measure.map covar P = π)
    {u : X → F} (hu_meas : AEStronglyMeasurable u π) :
    AEStronglyMeasurable[MeasurableSpace.comap covar inferInstance] (fun ω ↦ u (covar ω)) P := by
  refine ⟨hu_meas.mk u ∘ covar,
    hu_meas.stronglyMeasurable_mk.comp_measurable (Measurable.of_comap_le le_rfl), ?_⟩
  have hu_ae : u =ᵐ[P.map covar] hu_meas.mk u := by
    rw [hmap]
    exact hu_meas.ae_eq_mk
  exact ae_of_ae_map hcov.aemeasurable hu_ae

theorem aestronglyMeasurable_noise_smul
    (hMom : MomentCondition P covar ε σ Q q) (hmap : Measure.map covar P = π)
    {v : X → H} (hv_meas : AEStronglyMeasurable v π) :
    AEStronglyMeasurable (fun ω ↦ ε ω • v (covar ω)) P := by
  rw [← hmap] at hv_meas
  exact hMom.memLp.aestronglyMeasurable.smul
    (hv_meas.comp_aemeasurable hMom.measurable_covar.aemeasurable)

theorem memLp_noise_smul
    (hMom : MomentCondition P covar ε σ Q q) (hmap : Measure.map covar P = π)
    {v : X → H} (hv_meas : AEStronglyMeasurable v π) {M : ℝ} (hv_bdd : ∀ᵐ x ∂π, ‖v x‖ ≤ M) :
    MemLp (fun ω ↦ ε ω • v (covar ω)) q P := by
  refine (hMom.memLp.norm.const_mul M).mono'
    (aestronglyMeasurable_noise_smul hMom hmap hv_meas) ?_
  have hv_bdd' : ∀ᵐ x ∂P.map covar, ‖v x‖ ≤ M := by rwa [hmap]
  filter_upwards [ae_of_ae_map hMom.measurable_covar.aemeasurable hv_bdd'] with ω hω
  rw [norm_smul, mul_comm M]
  exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)

theorem integral_noise_smul_eq_zero [CompleteSpace H] [IsProbabilityMeasure P]
    (hMom : MomentCondition P covar ε σ Q q) (hmap : Measure.map covar P = π)
    {v : X → H} (hv_meas : AEStronglyMeasurable v π) {M : ℝ} (hv_bdd : ∀ᵐ x ∂π, ‖v x‖ ≤ M) :
    ∫ ω, ε ω • v (covar ω) ∂P = 0 := by
  have hq3 : 3 ≤ q := hMom.three_le_q
  have h_int : Integrable (fun ω ↦ ε ω • v (covar ω)) P :=
    (memLp_noise_smul hMom hmap hv_meas hv_bdd).integrable
      (by exact_mod_cast (by omega : 1 ≤ q))
  have h_asm := aestronglyMeasurable_comap_comp hMom.measurable_covar hmap hv_meas
  have hpull :
      P[fun ω ↦ ε ω • v (covar ω) | MeasurableSpace.comap covar inferInstance] =ᵐ[P]
        fun ω ↦ P[ε | MeasurableSpace.comap covar inferInstance] ω • v (covar ω) :=
    condExp_smul_of_aestronglyMeasurable_right hMom.integrable h_int h_asm
  have hzero :
      P[fun ω ↦ ε ω • v (covar ω) | MeasurableSpace.comap covar inferInstance] =ᵐ[P]
        fun _ ↦ (0 : H) := by
    filter_upwards [hpull, hMom.condExp_eq_zero] with ω hp0 hc0
    rw [hp0, hc0, Pi.zero_apply, zero_smul]
  rw [← integral_condExp hMom.measurable_covar.comap_le, integral_congr_ae hzero, integral_zero]

theorem integral_norm_noise_smul_sq_le [IsProbabilityMeasure P]
    (hMom : MomentCondition P covar ε σ Q q) (hmap : Measure.map covar P = π)
    {v : X → H} (hv_meas : AEStronglyMeasurable v π) {M : ℝ} (hv_bdd : ∀ᵐ x ∂π, ‖v x‖ ≤ M) :
    ∫ ω, ‖ε ω • v (covar ω)‖ ^ 2 ∂P ≤ σ ^ 2 * ∫ x, ‖v x‖ ^ 2 ∂π := by
  have hq3 : 3 ≤ q := hMom.three_le_q
  have hZ_asm :
      AEStronglyMeasurable[MeasurableSpace.comap covar inferInstance]
        (fun ω ↦ ‖v (covar ω)‖ ^ 2) P :=
    aestronglyMeasurable_comap_comp hMom.measurable_covar hmap (hv_meas.norm.pow 2)
  have hZ_int : Integrable (fun ω ↦ ‖v (covar ω)‖ ^ 2) P := by
    refine Integrable.of_bound (hZ_asm.mono hMom.measurable_covar.comap_le) (M ^ 2) ?_
    have hv_bdd' : ∀ᵐ x ∂P.map covar, ‖v x‖ ≤ M := by rwa [hmap]
    filter_upwards [ae_of_ae_map hMom.measurable_covar.aemeasurable hv_bdd'] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have h_mem2 : MemLp (fun ω ↦ ε ω • v (covar ω)) 2 P :=
    (memLp_noise_smul hMom hmap hv_meas hv_bdd).mono_exponent
      (by exact_mod_cast (by omega : 2 ≤ q))
  have hZW_int : Integrable (fun ω ↦ ‖v (covar ω)‖ ^ 2 * (ε ω) ^ 2) P := by
    refine h_mem2.norm.integrable_sq.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have hprod : ∫ ω, ‖ε ω • v (covar ω)‖ ^ 2 ∂P = ∫ ω, ‖v (covar ω)‖ ^ 2 * (ε ω) ^ 2 ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have hcond_le :
      P[fun ω ↦ (ε ω) ^ 2 | MeasurableSpace.comap covar inferInstance] ≤ᵐ[P] fun _ ↦ σ ^ 2 :=
    hMom.condExp_sq_lt.mono fun _ h ↦ h.le
  have hmul_le := TauCeti.MeasureTheory.integral_mul_le_of_condExp_le
    hMom.measurable_covar.comap_le hZ_asm (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    hZ_int hMom.integrable_sq hZW_int hcond_le
  have hmap_int : ∫ ω, ‖v (covar ω)‖ ^ 2 ∂P = ∫ x, ‖v x‖ ^ 2 ∂π := by
    have hv2 : AEStronglyMeasurable (fun x ↦ ‖v x‖ ^ 2) (P.map covar) := by
      rw [hmap]; exact hv_meas.norm.pow 2
    rw [← hmap]
    exact (integral_map hMom.measurable_covar.aemeasurable hv2).symm
  rw [hprod, ← hmap_int]
  exact hmul_le

theorem integral_norm_noise_smul_pow_le [IsProbabilityMeasure P]
    (hMom : MomentCondition P covar ε σ Q q) (hmap : Measure.map covar P = π)
    {v : X → H} (hv_meas : AEStronglyMeasurable v π) {M : ℝ} (hv_bdd : ∀ᵐ x ∂π, ‖v x‖ ≤ M) :
    ∫ ω, ‖ε ω • v (covar ω)‖ ^ q ∂P ≤ Q * ∫ x, ‖v x‖ ^ q ∂π := by
  have hq3 : 3 ≤ q := hMom.three_le_q
  have hZ_asm :
      AEStronglyMeasurable[MeasurableSpace.comap covar inferInstance]
        (fun ω ↦ ‖v (covar ω)‖ ^ q) P :=
    aestronglyMeasurable_comap_comp hMom.measurable_covar hmap (hv_meas.norm.pow q)
  have hZ_int : Integrable (fun ω ↦ ‖v (covar ω)‖ ^ q) P := by
    refine Integrable.of_bound (hZ_asm.mono hMom.measurable_covar.comap_le) (M ^ q) ?_
    have hv_bdd' : ∀ᵐ x ∂P.map covar, ‖v x‖ ≤ M := by rwa [hmap]
    filter_upwards [ae_of_ae_map hMom.measurable_covar.aemeasurable hv_bdd'] with ω hω
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) q)]
    exact pow_le_pow_left₀ (norm_nonneg _) hω q
  have hZW_int : Integrable (fun ω ↦ ‖v (covar ω)‖ ^ q * |ε ω| ^ q) P := by
    have hq_int : Integrable (fun ω ↦ ‖ε ω • v (covar ω)‖ ^ q) P := by
      simpa only [norm_norm] using
        (memLp_noise_smul hMom hmap hv_meas hv_bdd).integrable_norm_pow (by omega)
    refine hq_int.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_comm]
  have hprod : ∫ ω, ‖ε ω • v (covar ω)‖ ^ q ∂P = ∫ ω, ‖v (covar ω)‖ ^ q * |ε ω| ^ q ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_comm]
  have hcond_le :
      P[fun ω ↦ |ε ω| ^ q | MeasurableSpace.comap covar inferInstance] ≤ᵐ[P] fun _ ↦ Q :=
    hMom.condExp_abs_pow_lt.mono fun _ h ↦ h.le
  have hmul_le := TauCeti.MeasureTheory.integral_mul_le_of_condExp_le
    hMom.measurable_covar.comap_le hZ_asm
    (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (norm_nonneg _) q) hZ_int
    hMom.integrable_abs_pow hZW_int hcond_le
  have hmap_int : ∫ ω, ‖v (covar ω)‖ ^ q ∂P = ∫ x, ‖v x‖ ^ q ∂π := by
    have hvq : AEStronglyMeasurable (fun x ↦ ‖v x‖ ^ q) (P.map covar) := by
      rw [hmap]; exact hv_meas.norm.pow q
    rw [← hmap]
    exact (integral_map hMom.measurable_covar.aemeasurable hvq).symm
  rw [hprod, ← hmap_int]
  exact hmul_le

end ConditionalMomentBounds

/-! ### 5. Sample-Measure Pullback, Null Measurability, and Union Bounds -/

section PullbackAndUnionBounds

theorem measurePreserving_sampleCovars {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {π : Measure X} [SigmaFinite π] {covar : Ω → X}
    (hcovar : Measurable covar) (hmap : Measure.map covar P = π) (n : ℕ) :
    MeasurePreserving (sampleCovars covar (n := n)) (sampleMeasure P n) (sampleMeasure π n) := by
  rw [sampleMeasure_def, sampleMeasure_def, sampleCovars_def]
  exact measurePreserving_pi (fun _ ↦ P) (fun _ ↦ π) fun _ ↦ ⟨hcovar, hmap⟩

theorem le_measureReal_preimage_sampleCovars {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {π : Measure X} [SigmaFinite π] {covar : Ω → X}
    (hcovar : Measurable covar) (hmap : Measure.map covar P = π) {n : ℕ}
    {S : Set (Fin n → X)} (hS : NullMeasurableSet S (sampleMeasure π n))
    {r : ℝ} (hr : r ≤ (sampleMeasure π n).real S) :
    r ≤ (sampleMeasure P n).real (sampleCovars covar ⁻¹' S) := by
  refine hr.trans_eq ?_
  rw [Measure.real, Measure.real,
    (measurePreserving_sampleCovars hcovar hmap n).measure_preimage hS]

theorem one_sub_le_measureReal_inter_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hB : NullMeasurableSet B P)
    {a b : ℝ} (hA : 1 - a ≤ P.real A) (hBm : 1 - b ≤ P.real B) :
    1 - (a + b) ≤ P.real (A ∩ B) := by
  have hsplit := measureReal_inter_add_sdiff₀ (μ := P) (s := A) hB
  have hdiff : P.real (A \ B) ≤ P.real Bᶜ := measureReal_mono fun _ h ↦ h.2
  have hcompl : P.real Bᶜ = 1 - P.real B := probReal_compl_eq_one_sub₀ hB
  linarith

theorem one_sub_le_measureReal_inter_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Set Ω}
    (hB : NullMeasurableSet B P) (hC : NullMeasurableSet C P)
    {a b c : ℝ} (hA : 1 - a ≤ P.real A) (hBm : 1 - b ≤ P.real B)
    (hCm : 1 - c ≤ P.real C) :
    1 - (a + b + c) ≤ P.real (A ∩ B ∩ C) := by
  have hAB := one_sub_le_measureReal_inter_two hB hA hBm
  have hABC := one_sub_le_measureReal_inter_two hC hAB hCm
  linarith

theorem one_sub_le_measureReal_inter_of_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hAB : NullMeasurableSet (A ∩ B) P)
    {a b : ℝ} (hA : P.real Aᶜ ≤ a) (hB : P.real Bᶜ ≤ b) :
    1 - (a + b) ≤ P.real (A ∩ B) := by
  have hcompl : P.real (A ∩ B)ᶜ = 1 - P.real (A ∩ B) := probReal_compl_eq_one_sub₀ hAB
  have hunion : P.real (A ∩ B)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := by
    rw [Set.compl_inter]
    exact measureReal_union_le Aᶜ Bᶜ
  linarith

theorem nullMeasurableSet_norm_le {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : AEStronglyMeasurable f μ) (c : ℝ) :
    NullMeasurableSet {ω | ‖f ω‖ ≤ c} μ :=
  hf.norm.aemeasurable.nullMeasurable measurableSet_Iic

private theorem aestronglyMeasurable_comp_continuousOn_of_isClosed {Ω E F : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {S : Set E} (hS : IsClosed S) (h0 : (0 : E) ∈ S) {f : E → F} (hf : ContinuousOn f S)
    {g : Ω → E} (hg : AEStronglyMeasurable g μ) (hgS : ∀ᵐ ω ∂μ, g ω ∈ S) :
    AEStronglyMeasurable (fun ω ↦ f (g ω)) μ := by
  classical
  borelize E
  let g₀ := hg.mk g
  have hg₀_sm : StronglyMeasurable g₀ := hg.stronglyMeasurable_mk
  have hg₀_meas : Measurable g₀ := hg₀_sm.measurable
  have hU_meas : MeasurableSet (g₀ ⁻¹' S) := hg₀_meas hS.measurableSet
  let M₀ : Set E := (Set.range g₀ ∩ S) ∪ {0}
  have hM₀_sub : M₀ ⊆ S := by
    rintro x (⟨_, hxS⟩ | rfl)
    · exact hxS
    · exact h0
  have hM₀_sep : IsSeparable M₀ :=
    (hg₀_sm.isSeparable_range.mono Set.inter_subset_left).union
      (Set.finite_singleton 0).isSeparable
  have : SecondCountableTopology M₀ := hM₀_sep.secondCountableTopology
  let g₁ : Ω → M₀ := fun ω ↦
    ⟨if ω ∈ g₀ ⁻¹' S then g₀ ω else 0, by
      split_ifs with h
      · exact Or.inl ⟨⟨ω, rfl⟩, h⟩
      · exact Or.inr rfl⟩
  have hg₁_meas : Measurable g₁ :=
    (hg₀_meas.ite hU_meas measurable_const).subtype_mk
  have hcomp_cont : Continuous (fun x : M₀ ↦ f x.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp (continuous_inclusion hM₀_sub)
  have h_sm : StronglyMeasurable (fun ω ↦ f (g₁ ω).1) :=
    hcomp_cont.stronglyMeasurable.comp_measurable hg₁_meas
  refine ⟨fun ω ↦ f (g₁ ω).1, h_sm, ?_⟩
  filter_upwards [hg.ae_eq_mk, hgS] with ω hω_eq hω_S
  have hmem : ω ∈ g₀ ⁻¹' S := by simpa [g₀, ← hω_eq] using hω_S
  have hg₁_eq : (g₁ ω).1 = g ω :=
    (ite_eq_left_iff.mpr fun h ↦ (h hmem).elim).trans hω_eq.symm
  rw [hg₁_eq]

theorem aestronglyMeasurable_empCovOp {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {κ : ℝ}
    (hK : KernelAssumption H π κ) (n : ℕ) :
    AEStronglyMeasurable (empCovOp H (n := n)) (sampleMeasure π n) := by
  have heval (i : Fin n) : MeasurePreserving (Function.eval i) (sampleMeasure π n) π := by
    rw [sampleMeasure_def]
    exact measurePreserving_eval (fun _ : Fin n ↦ π) i
  have hrank : AEStronglyMeasurable
      (fun x ↦ InnerProductSpace.rankOne ℝ (featureMap H x) (featureMap H x)) π := by
    have hcont : Continuous fun u : H ↦ InnerProductSpace.rankOne ℝ u u :=
      Continuous.clm_apply (InnerProductSpace.rankOne ℝ).continuous continuous_id
    exact hcont.comp_aestronglyMeasurable hK.aestronglyMeasurable_featureMap
  have hterm (i : Fin n) : AEStronglyMeasurable
      (fun xs : Fin n → X ↦
        InnerProductSpace.rankOne ℝ (featureMap H (xs i)) (featureMap H (xs i)))
      (sampleMeasure π n) :=
    hrank.comp_quasiMeasurePreserving (heval i).quasiMeasurePreserving
  have hsum : AEStronglyMeasurable
      (fun xs : Fin n → X ↦
        ∑ i : Fin n, InnerProductSpace.rankOne ℝ (featureMap H (xs i)) (featureMap H (xs i)))
      (sampleMeasure π n) :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ hterm i).congr
      (Filter.Eventually.of_forall fun xs ↦ Finset.sum_apply xs Finset.univ _)
  refine (hsum.const_smul (n : ℝ)⁻¹).congr (Filter.Eventually.of_forall fun xs ↦ ?_)
  exact (empCovOp_def H xs).symm

theorem aestronglyMeasurable_empCovOp_add_smul_id_rpow {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {κ : ℝ}
    (hK : KernelAssumption H π κ) (n : ℕ) {α : ℝ} (hα : 0 < α) (r : ℝ) :
    AEStronglyMeasurable
      (fun xs : Fin n → X ↦ (empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ r)
      (sampleMeasure π n) := by
  let S : Set (H →L[ℝ] H) := {A | 0 ≤ A}
  have hS_closed : IsClosed S := by
    have heq :
        S = {A : H →L[ℝ] H | A† = A} ∩ ⋂ v : H, {A : H →L[ℝ] H | 0 ≤ ⟪A v, v⟫_ℝ} := by
      ext A
      simp [S, ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff',
        ContinuousLinearMap.isSelfAdjoint_iff']
    rw [heq]
    refine IsClosed.inter (isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_id) ?_
    exact isClosed_iInter fun v ↦
      isClosed_le continuous_const (continuous_inner.comp
        ((ContinuousLinearMap.apply ℝ H v).continuous.prodMk continuous_const))
  have h0 : (0 : H →L[ℝ] H) ∈ S := show (0 : H →L[ℝ] H) ≤ 0 from le_rfl
  have hcont : ContinuousOn (fun A : H →L[ℝ] H ↦ (A + α • ContinuousLinearMap.id ℝ H) ^ r) S :=
    (CFC.continuousOn_rpow r).comp (continuous_id.add continuous_const).continuousOn
      fun A hA ↦ isStrictlyPositive_add_smul_id hA hα
  exact aestronglyMeasurable_comp_continuousOn_of_isClosed hS_closed h0 hcont
    (aestronglyMeasurable_empCovOp hK n) (Filter.Eventually.of_forall (empCovOp_nonneg H))

theorem nullMeasurableSet_empCovOp_inv_prod_le {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] [RKHS ℝ H X ℝ]
    [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {κ : ℝ}
    (hK : KernelAssumption H π κ) {n : ℕ} {α : ℝ} (hα : 0 < α) (C : H →L[ℝ] H) (M : ℝ) :
    NullMeasurableSet
      {xs : Fin n → X | ‖((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L C‖ ≤
        M}
      (sampleMeasure π n) := by
  have h_asm : AEStronglyMeasurable
      (fun xs : Fin n → X ↦
        ((empCovOp H xs + α • ContinuousLinearMap.id ℝ H) ^ (-1 : ℝ)) ∘L C)
      (sampleMeasure π n) :=
    (ContinuousLinearMap.compL ℝ H H H).flip C |>.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_empCovOp_add_smul_id_rpow hK n hα (-1 : ℝ))
  exact nullMeasurableSet_norm_le h_asm M

end PullbackAndUnionBounds

end Papers.arxiv_2505_14214
end
