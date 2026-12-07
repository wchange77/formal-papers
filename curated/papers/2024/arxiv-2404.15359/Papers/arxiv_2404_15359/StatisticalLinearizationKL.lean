module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Kullberg, Martin A. Skoglund,
   Isaac Skog, and Gustaf Hendeby, "Dynamically Iterated Filters: A unified framework for
   improved iterated filtering via smoothing", arXiv:2404.15359 (2024-04-17),
   https://arxiv.org/abs/2404.15359v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2404_15359.StatisticalLinearization

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Kullback–Leibler Optimality of Statistical Linearization and Nonlinear Witness

Formalization of the expected Kullback–Leibler (KL) divergence optimality of statistical
linearization (`Papers.arxiv_2404_15359.sl_kl_optimality`), needed for the iterative surrogate
step in Section III-B of Kullberg, Skoglund, Skog, and Hendeby, *Dynamically Iterated Filters: A
unified framework for improved iterated filtering via smoothing* (`arXiv:2404.15359`), together with
a concrete nonlinear witness on `EuclideanSpace ℝ (Fin 2)` showing nonzero error covariance and
strict MSE improvement over analytical linearization
(`Papers.arxiv_2404_15359.exists_nonlinear_sl_fin_two`).

## Main declarations

* `Papers.arxiv_2404_15359.integral_klDiv_affine_toReal_eq`
* `Papers.arxiv_2404_15359.sl_kl_optimality`
* `Papers.arxiv_2404_15359.exists_nonlinear_sl_fin_two`

## Source correspondence

* `sections/dyniter.tex` (lines 75–92):
  `Papers.arxiv_2404_15359.integral_klDiv_affine_toReal_eq`,
  `Papers.arxiv_2404_15359.sl_kl_optimality`.
* `sections/linearization.tex`,
  :
  `Papers.arxiv_2404_15359.exists_nonlinear_sl_fin_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15359

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped Matrix MatrixOrder RealInnerProductSpace

section KLDivergenceOptimality

variable {nx nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype nz] [DecidableEq nz]

omit [DecidableEq nz] in
private lemma memLp_affine_kl {μ : Measure (EuclideanSpace ℝ nx)} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) (A : Matrix nz nx ℝ) (b : EuclideanSpace ℝ nz) :
    MemLp (fun x : EuclideanSpace ℝ nx ↦ A.toEuclideanLin x + b) 2 μ :=
  (hμ.continuousLinearMap_comp (𝕜 := ℝ)
    (LinearMap.toContinuousLinearMap A.toEuclideanLin)).add (memLp_const b)

/-- Closed-form decomposition of the expected conditional KL divergence between the auxiliary
Gaussian kernel `N(g x, α I)` and an arbitrary affine Gaussian approximation
`N(A' x + b', Ω' + α I)` under `multivariateGaussian xhat P`. -/
theorem integral_klDiv_affine_toReal_eq
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P))
    {α : ℝ} (hα : 0 < α) (A' : Matrix nz nx ℝ) (b' : EuclideanSpace ℝ nz)
    {Ω' : Matrix nz nz ℝ} (hΩ' : Ω'.PosSemidef) :
    ∫ x, (klDiv (multivariateGaussian (g x) (α • 1))
        (multivariateGaussian (A'.toEuclideanLin x + b') (Ω' + α • 1))).toReal
      ∂(multivariateGaussian xhat P) =
      2⁻¹ * (Real.log ((Ω' + α • (1 : Matrix nz nz ℝ)).det /
          (α • (1 : Matrix nz nz ℝ)).det) - (Fintype.card nz : ℝ) +
        ((Ω' + α • 1)⁻¹ * (Ω' + α • 1 - Ω' + slErrorCov g xhat P)).trace +
        ⟪slMean g xhat P - (A'.toEuclideanLin xhat + b'),
          (Ω' + α • 1)⁻¹.toEuclideanLin (slMean g xhat P - (A'.toEuclideanLin xhat + b'))⟫ +
        ((Ω' + α • 1)⁻¹ * ((A' - slMatrix g xhat P) * P * (A' - slMatrix g xhat P)ᵀ)).trace) := by
  set p := multivariateGaussian xhat P
  set αI : Matrix nz nz ℝ := α • 1
  have hαI : αI.PosDef := Matrix.PosDef.one.smul hα
  have hΩα : (Ω' + αI).PosDef := hαI.posSemidef_add hΩ'
  have hpt : (fun x ↦ (klDiv (multivariateGaussian (g x) αI)
        (multivariateGaussian (A'.toEuclideanLin x + b') (Ω' + αI))).toReal) =
      fun x ↦ 2⁻¹ * (Real.log ((Ω' + αI).det / αI.det) - (Fintype.card nz : ℝ) +
        ((Ω' + αI)⁻¹ * αI).trace) +
        2⁻¹ * ⟪g x - (A'.toEuclideanLin x + b'),
          (Ω' + αI)⁻¹.toEuclideanLin (g x - (A'.toEuclideanLin x + b'))⟫ := by
    ext x
    rw [toReal_klDiv_multivariateGaussian (g x) (A'.toEuclideanLin x + b') hαI hΩα]
    have hflip : (A'.toEuclideanLin x + b') - g x = -(g x - (A'.toEuclideanLin x + b')) := by abel
    rw [hflip, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    ring
  have herr_mem : MemLp (fun x ↦ g x - (A'.toEuclideanLin x + b')) 2 p :=
    hg.sub (memLp_affine_kl IsGaussian.memLp_two_id A' b')
  have hquad : Integrable (fun x ↦ ⟪g x - (A'.toEuclideanLin x + b'),
      (Ω' + αI)⁻¹.toEuclideanLin (g x - (A'.toEuclideanLin x + b'))⟫) p := by
    simpa only [real_inner_comm] using herr_mem.integrable_inner_toEuclideanLin (Ω' + αI)⁻¹
  rw [hpt, integral_add (integrable_const _) (hquad.const_mul 2⁻¹), integral_const,
    probReal_univ, one_smul, integral_const_mul,
    sl_weighted_mse_decomposition hP hg hΩα.inv.isHermitian A' b']
  change _ = 2⁻¹ * (Real.log ((Ω' + αI).det / αI.det) - (Fintype.card nz : ℝ) +
    ((Ω' + αI)⁻¹ * (Ω' + αI - Ω' + slErrorCov g xhat P)).trace +
    ⟪slMean g xhat P - (A'.toEuclideanLin xhat + b'),
      (Ω' + αI)⁻¹.toEuclideanLin (slMean g xhat P - (A'.toEuclideanLin xhat + b'))⟫ +
    ((Ω' + αI)⁻¹ * ((A' - slMatrix g xhat P) * P * (A' - slMatrix g xhat P)ᵀ)).trace)
  have hsub : Ω' + αI - Ω' = αI := add_sub_cancel_left Ω' αI
  rw [hsub, Matrix.mul_add, Matrix.trace_add]
  ring

/-- **KL-divergence optimality of statistical linearization**: for any `0 < α`, `P.PosDef`, and
`MemLp g 2 (multivariateGaussian xhat P)`, the statistical linearization parameters
`(slMatrix, slOffset, slErrorCov)` minimize the expected conditional KL divergence
`∫ x, (klDiv (multivariateGaussian (g x) (α • 1)) (multivariateGaussian (A' x + b') ...)).toReal ∂p`
over all affine Gaussian approximations `(A', b', Ω')` with `Ω'.PosSemidef`. -/
theorem sl_kl_optimality
    {g : EuclideanSpace ℝ nx → EuclideanSpace ℝ nz} {xhat : EuclideanSpace ℝ nx}
    {P : Matrix nx nx ℝ} (hP : P.PosDef) (hg : MemLp g 2 (multivariateGaussian xhat P))
    {α : ℝ} (hα : 0 < α) (A' : Matrix nz nx ℝ) (b' : EuclideanSpace ℝ nz)
    {Ω' : Matrix nz nz ℝ} (hΩ' : Ω'.PosSemidef) :
    ∫ x, (klDiv (multivariateGaussian (g x) (α • 1))
        (multivariateGaussian ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)
          (slErrorCov g xhat P + α • 1))).toReal
      ∂(multivariateGaussian xhat P) ≤
      ∫ x, (klDiv (multivariateGaussian (g x) (α • 1))
        (multivariateGaussian (A'.toEuclideanLin x + b') (Ω' + α • 1))).toReal
      ∂(multivariateGaussian xhat P) := by
  set p := multivariateGaussian xhat P
  set A := slMatrix g xhat P
  set b := slOffset g xhat P
  set Ω := slErrorCov g xhat P
  set αI : Matrix nz nz ℝ := α • 1
  have hΩ : Ω.PosSemidef := posSemidef_slErrorCov hP hg
  have hαI : αI.PosDef := Matrix.PosDef.one.smul hα
  have hΩα : (Ω + αI).PosDef := hαI.posSemidef_add hΩ
  have hΩ'α : (Ω' + αI).PosDef := hαI.posSemidef_add hΩ'
  have hΩ_unit : IsUnit (Ω + αI).det := isUnit_iff_ne_zero.mpr hΩα.det_pos.ne'
  have hlhs_eq : ∫ x, (klDiv (multivariateGaussian (g x) αI)
        (multivariateGaussian (A.toEuclideanLin x + b) (Ω + αI))).toReal ∂p =
      2⁻¹ * Real.log ((Ω + αI).det / αI.det) := by
    rw [integral_klDiv_affine_toReal_eq hP hg hα A b hΩ]
    have hb0 : slMean g xhat P - (A.toEuclideanLin xhat + b) = 0 := by
      rw [show b = slOffset g xhat P from rfl, slOffset_def]; abel
    have hinv_self : (Ω + αI)⁻¹ * (Ω + αI) = 1 :=
      Matrix.nonsing_inv_mul (Ω + αI) hΩ_unit
    rw [hb0, sub_self, map_zero, inner_zero_right, add_zero, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, add_zero,
      add_sub_cancel_left, add_comm αI Ω, hinv_self, Matrix.trace_one]
    ring
  have hkl_nonneg : 0 ≤ (klDiv (multivariateGaussian 0 (Ω + αI))
      (multivariateGaussian 0 (Ω' + αI))).toReal :=
    ENNReal.toReal_nonneg
  have hkl_eq : (klDiv (multivariateGaussian 0 (Ω + αI))
        (multivariateGaussian 0 (Ω' + αI))).toReal =
      2⁻¹ * (Real.log ((Ω' + αI).det / (Ω + αI).det) - (Fintype.card nz : ℝ) +
        ((Ω' + αI)⁻¹ * (Ω + αI)).trace) :=
    toReal_klDiv_multivariateGaussian_same_mean 0 hΩα hΩ'α
  have hlog_split : Real.log ((Ω' + αI).det / αI.det) =
      Real.log ((Ω + αI).det / αI.det) +
        Real.log ((Ω' + αI).det / (Ω + αI).det) := by
    have h1 : 0 < αI.det := hαI.det_pos
    have h2 : 0 < (Ω + αI).det := hΩα.det_pos
    have h3 : 0 < (Ω' + αI).det := hΩ'α.det_pos
    rw [Real.log_div h3.ne' h1.ne', Real.log_div h2.ne' h1.ne', Real.log_div h3.ne' h2.ne']
    ring
  have hmean_nonneg : 0 ≤ ⟪slMean g xhat P - (A'.toEuclideanLin xhat + b'),
      (Ω' + αI)⁻¹.toEuclideanLin (slMean g xhat P - (A'.toEuclideanLin xhat + b'))⟫ := by
    have hpos := Matrix.isPositive_toEuclideanLin_iff.mpr hΩ'α.inv.posSemidef
    simpa only [RCLike.re_to_real, real_inner_comm] using
      hpos.2 (slMean g xhat P - (A'.toEuclideanLin xhat + b'))
  have htr_nonneg : 0 ≤ ((Ω' + αI)⁻¹ * ((A' - A) * P * (A' - A)ᵀ)).trace := by
    set D := A' - A
    have hB_pos := Matrix.isPositive_toEuclideanLin_iff.mpr hΩ'α.inv.posSemidef
    have hint_eq : ∫ x, ⟪D.toEuclideanLin (x - xhat),
          (Ω' + αI)⁻¹.toEuclideanLin (D.toEuclideanLin (x - xhat))⟫ ∂p =
        ((Ω' + αI)⁻¹ * (D * P * Dᵀ)).trace := by
      have hpt : (fun x ↦ ⟪D.toEuclideanLin (x - xhat),
            (Ω' + αI)⁻¹.toEuclideanLin (D.toEuclideanLin (x - xhat))⟫) =
          fun x ↦ ⟪(Dᵀ * (Ω' + αI)⁻¹ * D).toEuclideanLin (x - xhat), x - xhat⟫ := by
        ext x
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_comm]
        simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      rw [hpt]
      have hint_cov := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
        p IsGaussian.memLp_two_id (Dᵀ * (Ω' + αI)⁻¹ * D)
      rw [integral_id_multivariateGaussian,
        TauCeti.Probability.covMatrix_multivariateGaussian xhat hP.posSemidef] at hint_cov
      rw [hint_cov, Matrix.mul_assoc Dᵀ (Ω' + αI)⁻¹ D,
        Matrix.mul_assoc Dᵀ ((Ω' + αI)⁻¹ * D) P,
        Matrix.trace_mul_comm Dᵀ ((Ω' + αI)⁻¹ * D * P)]
      simp only [Matrix.mul_assoc]
    rw [← hint_eq]
    refine integral_nonneg fun x ↦ ?_
    change (0 : ℝ) ≤ _
    simpa only [RCLike.re_to_real, real_inner_comm] using hB_pos.2 (D.toEuclideanLin (x - xhat))
  change ∫ x, (klDiv (multivariateGaussian (g x) αI)
        (multivariateGaussian (A.toEuclideanLin x + b) (Ω + αI))).toReal ∂p ≤
      ∫ x, (klDiv (multivariateGaussian (g x) αI)
        (multivariateGaussian (A'.toEuclideanLin x + b') (Ω' + αI))).toReal ∂p
  rw [hlhs_eq, integral_klDiv_affine_toReal_eq hP hg hα A' b' hΩ']
  change _ ≤ 2⁻¹ * (Real.log ((Ω' + αI).det / αI.det) - (Fintype.card nz : ℝ) +
    ((Ω' + αI)⁻¹ * (Ω' + αI - Ω' + Ω)).trace +
    ⟪slMean g xhat P - (A'.toEuclideanLin xhat + b'),
      (Ω' + αI)⁻¹.toEuclideanLin (slMean g xhat P - (A'.toEuclideanLin xhat + b'))⟫ +
    ((Ω' + αI)⁻¹ * ((A' - A) * P * (A' - A)ᵀ)).trace)
  rw [add_sub_cancel_left Ω' αI, add_comm αI Ω, hlog_split]
  have hrhs_split : 2⁻¹ * (Real.log ((Ω + αI).det / αI.det) +
        Real.log ((Ω' + αI).det / (Ω + αI).det) - (Fintype.card nz : ℝ) +
        ((Ω' + αI)⁻¹ * (Ω + αI)).trace +
        ⟪slMean g xhat P - (A'.toEuclideanLin xhat + b'),
          (Ω' + αI)⁻¹.toEuclideanLin (slMean g xhat P - (A'.toEuclideanLin xhat + b'))⟫ +
        ((Ω' + αI)⁻¹ * ((A' - A) * P * (A' - A)ᵀ)).trace) =
      2⁻¹ * Real.log ((Ω + αI).det / αI.det) +
        (klDiv (multivariateGaussian 0 (Ω + αI))
          (multivariateGaussian 0 (Ω' + αI))).toReal +
        2⁻¹ * ⟪slMean g xhat P - (A'.toEuclideanLin xhat + b'),
          (Ω' + αI)⁻¹.toEuclideanLin (slMean g xhat P - (A'.toEuclideanLin xhat + b'))⟫ +
        2⁻¹ * ((Ω' + αI)⁻¹ * ((A' - A) * P * (A' - A)ᵀ)).trace := by
    rw [hkl_eq]
    ring
  rw [hrhs_split]
  linarith

end KLDivergenceOptimality

section NonlinearWitness

private def witnessQuadMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 ^ 2 else x 1)

private lemma memLp_witnessQuadMap :
    MemLp witnessQuadMap 2 (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [memLp_piLp_iff]
  intro i
  fin_cases i
  · have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) (S := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      Matrix.PosSemidef.one (i := 0)
    have hpoly : MemLp (fun t : ℝ ↦ (Polynomial.X ^ 2 : Polynomial ℝ).eval t) 2
        (gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) 0)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0).toNNReal) :=
      TauCeti.memLp_two_eval_gaussianReal _ _ _
    rw [← hmp.map_eq] at hpoly
    have hcomp := (memLp_map_measure_iff (by fun_prop) (by fun_prop)).mp hpoly
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (witnessQuadMap x) 0) =
        (fun t : ℝ ↦ (Polynomial.X ^ 2 : Polynomial ℝ).eval t) ∘ (fun x ↦ x 0) := by
      ext x
      simp [witnessQuadMap]
    change MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (witnessQuadMap x) 0) 2 _
    rw [heq]
    exact hcomp
  · have h1 := (IsGaussian.memLp_two_id
      (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1)).eval_piLp 1
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (witnessQuadMap x) 1) =
        fun x ↦ (id x) 1 := by
      ext x
      simp [witnessQuadMap]
    change MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (witnessQuadMap x) 1) 2 _
    rw [heq]
    exact h1

private lemma integral_witness_eval_zero_sq :
    ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ 2
      ∂(multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 2))) (S := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    Matrix.PosSemidef.one (i := 0)
  have hcomp : ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ 2
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 := by
    have hmap : gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) 0)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0).toNNReal =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map (fun x ↦ x 0) :=
      hmp.map_eq.symm
    simp only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one] at hmap
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  rw [hcomp, TauCeti.Probability.integral_sq_gaussianReal]
  norm_num

private lemma integral_witness_eval_zero_pow_four :
    ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ 4
      ∂(multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 3 := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 2))) (S := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    Matrix.PosSemidef.one (i := 0)
  have hcomp : ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ 4
        ∂(multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      ∫ t : ℝ, (t - 0) ^ 4 ∂gaussianReal 0 1 := by
    have hmap : gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) 0)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0).toNNReal =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map (fun x ↦ x 0) :=
      hmp.map_eq.symm
    simp only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one] at hmap
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    simp
  rw [hcomp, TauCeti.Probability.integral_sub_pow_four_gaussianReal]
  norm_num

private lemma integral_witness_odd (n : Fin 2 → ℕ) (hn : Odd (∑ i : Fin 2, n i)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ∏ i : Fin 2, x i ^ n i
      ∂(multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  let p := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hneg : p.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) = p := by
    have haff : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x + 0) = fun x ↦ -x := by
      ext x
      rw [map_neg, Matrix.toLpLin_one, LinearMap.neg_apply, LinearMap.id_apply, add_zero]
    have hm := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0
    rw [haff, map_zero, add_zero] at hm
    simpa [p] using hm
  have hI : ∫ x : EuclideanSpace ℝ (Fin 2), ∏ i : Fin 2, x i ^ n i ∂p =
      - ∫ x : EuclideanSpace ℝ (Fin 2), ∏ i : Fin 2, x i ^ n i ∂p := by
    calc ∫ x : EuclideanSpace ℝ (Fin 2), ∏ i : Fin 2, x i ^ n i ∂p
        = ∫ x : EuclideanSpace ℝ (Fin 2), ∏ i : Fin 2, x i ^ n i ∂(p.map fun x ↦ -x) := by
            rw [hneg]
      _ = ∫ x : EuclideanSpace ℝ (Fin 2), ∏ i : Fin 2, (-x) i ^ n i ∂p :=
            integral_map (by fun_prop) (by fun_prop)
      _ = ∫ x : EuclideanSpace ℝ (Fin 2), -(∏ i : Fin 2, x i ^ n i) ∂p := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            have hprod : (∏ i : Fin 2, (-x) i ^ n i) =
                (∏ i : Fin 2, (-1 : ℝ) ^ n i) * (∏ i : Fin 2, x i ^ n i) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [PiLp.neg_apply, neg_eq_neg_one_mul, mul_pow]
            dsimp only
            rw [hprod, Fin.prod_univ_two, ← pow_add, ← Fin.sum_univ_two,
              hn.neg_one_pow, neg_one_mul]
      _ = - ∫ x : EuclideanSpace ℝ (Fin 2), ∏ i : Fin 2, x i ^ n i ∂p :=
            integral_neg _
  linarith

/-- Non-trivial two-dimensional witness on `EuclideanSpace ℝ (Fin 2)` for `g x = (x₀², x₁)`
under `multivariateGaussian 0 1`: checks `posSemidef_slErrorCov` and `sl_mse_optimality`,
computes the nonzero error covariance `diag(2, 0)`, and exhibits strict MSE improvement over
analytical linearization at the mean (`2 < 3`). -/
theorem exists_nonlinear_sl_fin_two :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xhat : EuclideanSpace ℝ (Fin 2)) (P : Matrix (Fin 2) (Fin 2) ℝ),
      P.PosDef ∧ MemLp g 2 (multivariateGaussian xhat P) ∧
      (slErrorCov g xhat P).PosSemidef ∧ slErrorCov g xhat P ≠ 0 ∧
      slMatrix g xhat P = Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0) ∧
      slOffset g xhat P = EuclideanSpace.single 0 1 ∧
      slErrorCov g xhat P = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 2 else 0) ∧
      (∀ (A' : Matrix (Fin 2) (Fin 2) ℝ) (b' : EuclideanSpace ℝ (Fin 2)),
        ∫ x, ‖g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)‖ ^ 2
            ∂(multivariateGaussian xhat P) ≤
          ∫ x, ‖g x - (A'.toEuclideanLin x + b')‖ ^ 2 ∂(multivariateGaussian xhat P)) ∧
      ∫ x, ‖g x - ((slMatrix g xhat P).toEuclideanLin x + slOffset g xhat P)‖ ^ 2
          ∂(multivariateGaussian xhat P) <
        ∫ x, ‖g x - ((analyticalLinearizationMatrix g xhat).toEuclideanLin x +
            analyticalLinearizationOffset g xhat)‖ ^ 2
          ∂(multivariateGaussian xhat P) := by
  refine ⟨witnessQuadMap, 0, 1, Matrix.PosDef.one, memLp_witnessQuadMap,
    posSemidef_slErrorCov Matrix.PosDef.one memLp_witnessQuadMap, ?_⟩
  let p := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hw0 : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2) 2 p := by
    have h := memLp_witnessQuadMap.eval_piLp 0
    simpa [witnessQuadMap, -multivariateGaussian_zero_one] using h
  have hx0 : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) 2 p :=
    (IsGaussian.memLp_two_id (μ := p)).eval_piLp 0
  have hx1 : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) 2 p :=
    (IsGaussian.memLp_two_id (μ := p)).eval_piLp 1
  have hcov_mul (a b : Fin 2) :
      ∫ x : EuclideanSpace ℝ (Fin 2), x a * x b ∂p = if a = b then 1 else 0 := by
    have hc := covariance_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one a b
    rw [covariance] at hc
    simp_rw [TauCeti.Probability.integral_eval_multivariateGaussian, PiLp.zero_apply,
      sub_zero] at hc
    simpa only [Matrix.one_apply] using hc
  have hint_prod : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 * x 1) p :=
    hw0.integrable_mul hx1
  have hodd_21 :
      ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ 2 * x 1 ∂p = 0 := by
    have h := integral_witness_odd (fun k ↦ if k = 0 then 2 else 1) (by decide)
    simpa only [Fin.prod_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, pow_one] using h
  have hodd_3 :
      ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ 3 ∂p = 0 := by
    have h := integral_witness_odd (fun k ↦ if k = 0 then 3 else 0) (by decide)
    simpa only [Fin.prod_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, pow_zero, mul_one] using h
  have hmean_1 : ∫ x : EuclideanSpace ℝ (Fin 2), x 1 ∂p = 0 := by
    simpa only [PiLp.zero_apply] using TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
  have hmean_0 : ∫ x : EuclideanSpace ℝ (Fin 2), x 0 ∂p = 0 := by
    simpa only [PiLp.zero_apply] using TauCeti.Probability.integral_eval_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
  have hmean : slMean witnessQuadMap 0 1 = EuclideanSpace.single 0 1 := by
    ext j
    rw [slMean_apply (memLp_witnessQuadMap.integrable one_le_two) j]
    fin_cases j
    · simpa [witnessQuadMap, -multivariateGaussian_zero_one] using integral_witness_eval_zero_sq
    · simp [witnessQuadMap, -multivariateGaussian_zero_one]
  have hcross : slCrossCov witnessQuadMap 0 1 =
      Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0) := by
    ext i j
    rw [slCrossCov_eq_integral memLp_witnessQuadMap, hmean]
    fin_cases i <;> fin_cases j
    · simp only [witnessQuadMap, WithLp.ofLp_toLp, Fin.zero_eta, Fin.isValue, ↓reduceIte,
        PiLp.zero_apply, sub_zero, PiLp.single_eq_same, Matrix.of_apply, zero_ne_one, and_self]
      have hexp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * (x 0 ^ 2 - 1)) =
          fun x ↦ x 0 ^ 3 - x 0 := by ext x; ring
      have hmp := measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 2))) (S := (1 : Matrix (Fin 2) (Fin 2) ℝ))
        Matrix.PosSemidef.one (i := 0)
      have h3 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 3) p := by
        have hpoly : Integrable (fun t : ℝ ↦ (Polynomial.X ^ 3 : Polynomial ℝ).eval t)
            (gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) 0)
              ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0).toNNReal) :=
          (TauCeti.memLp_two_eval_gaussianReal _ _ _).integrable one_le_two
        rw [← hmp.map_eq] at hpoly
        have hcomp := (integrable_map_measure (by fun_prop) (by fun_prop)).mp hpoly
        have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 3) =
            (fun t : ℝ ↦ (Polynomial.X ^ 3 : Polynomial ℝ).eval t) ∘ (fun x ↦ x 0) := by
          ext x; simp
        change Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 3) p
        rw [heq]
        exact hcomp
      rw [hexp, integral_sub h3 (hx0.integrable one_le_two), hodd_3, hmean_0, sub_zero]
    · simp only [witnessQuadMap, WithLp.ofLp_toLp, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        one_ne_zero, ↓reduceIte, PiLp.zero_apply, sub_zero, ne_eq, not_false_eq_true,
        PiLp.single_eq_of_ne, Matrix.of_apply, zero_ne_one, false_and]
      simpa only [zero_ne_one, ↓reduceIte] using hcov_mul 0 1
    · simp only [witnessQuadMap, WithLp.ofLp_toLp, Fin.mk_one, Fin.zero_eta, Fin.isValue,
        ↓reduceIte, PiLp.zero_apply, sub_zero, PiLp.single_eq_same, Matrix.of_apply, zero_ne_one,
        and_false]
      have hexp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 * (x 0 ^ 2 - 1)) =
          fun x ↦ x 0 ^ 2 * x 1 - x 1 := by ext x; ring
      rw [hexp, integral_sub hint_prod (hx1.integrable one_le_two), hodd_21, hmean_1, sub_zero]
    · simp only [witnessQuadMap, WithLp.ofLp_toLp, Fin.mk_one, Fin.isValue, one_ne_zero,
        ↓reduceIte, PiLp.zero_apply, sub_zero, ne_eq, not_false_eq_true, PiLp.single_eq_of_ne,
        Matrix.of_apply, and_self]
      simpa only [↓reduceIte] using hcov_mul 1 1
  have hout : slOutputCov witnessQuadMap 0 1 =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 2 else 1) := by
    ext i j
    rw [slOutputCov_eq_integral memLp_witnessQuadMap, hmean]
    fin_cases i <;> fin_cases j
    · simp only [witnessQuadMap, WithLp.ofLp_toLp, Fin.zero_eta, Fin.isValue, ↓reduceIte,
        PiLp.single_eq_same, Matrix.diagonal_apply_eq]
      have hexp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 ^ 2 - 1) * (x 0 ^ 2 - 1)) =
          fun x ↦ x 0 ^ 4 - 2 * x 0 ^ 2 + 1 := by ext x; ring
      have h4 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 4) p :=
        hw0.integrable_sq.congr (ae_of_all _ fun x ↦ by ring)
      have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * x 0 ^ 2) p :=
        (hw0.integrable one_le_two).const_mul 2
      have h42 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 4 - 2 * x 0 ^ 2) p :=
        h4.sub h2
      rw [hexp, integral_add h42 (integrable_const (1 : ℝ)), integral_sub h4 h2,
        integral_const_mul, integral_witness_eval_zero_pow_four, integral_witness_eval_zero_sq,
        integral_const, probReal_univ, one_smul]
      norm_num
    · simp only [witnessQuadMap, WithLp.ofLp_toLp, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        ↓reduceIte, one_ne_zero, PiLp.single_eq_same, ne_eq, not_false_eq_true,
        PiLp.single_eq_of_ne, sub_zero, zero_ne_one, Matrix.diagonal_apply_ne]
      have hexp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 ^ 2 - 1) * x 1) =
          fun x ↦ x 0 ^ 2 * x 1 - x 1 := by ext x; ring
      rw [hexp, integral_sub hint_prod (hx1.integrable one_le_two), hodd_21, hmean_1, sub_zero]
    · simp only [witnessQuadMap, WithLp.ofLp_toLp, Fin.mk_one, Fin.zero_eta, Fin.isValue,
        one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true, PiLp.single_eq_of_ne, sub_zero,
        PiLp.single_eq_same, Matrix.diagonal_apply_ne]
      have hexp : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 * (x 0 ^ 2 - 1)) =
          fun x ↦ x 0 ^ 2 * x 1 - x 1 := by ext x; ring
      rw [hexp, integral_sub hint_prod (hx1.integrable one_le_two), hodd_21, hmean_1, sub_zero]
    · simp only [witnessQuadMap, WithLp.ofLp_toLp, Fin.mk_one, Fin.isValue, one_ne_zero,
        ↓reduceIte, ne_eq, not_false_eq_true, PiLp.single_eq_of_ne, sub_zero,
        Matrix.diagonal_apply_eq]
      simpa only [one_ne_zero, ↓reduceIte] using hcov_mul 1 1
  have hmat : slMatrix witnessQuadMap 0 1 =
      Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0) := by
    rw [slMatrix_def, inv_one, Matrix.mul_one, hcross]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hoff : slOffset witnessQuadMap 0 1 = EuclideanSpace.single 0 1 := by
    rw [slOffset_def, hmean, map_zero, sub_zero]
  have herr : slErrorCov witnessQuadMap 0 1 =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 2 else 0) := by
    rw [slErrorCov_def, hout, hmat, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have herr_ne : slErrorCov witnessQuadMap 0 1 ≠ 0 := by
    rw [herr]
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    norm_num at h00
  have hfderiv : HasFDerivAt witnessQuadMap
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 := by
    have hfun : witnessQuadMap = fun x : EuclideanSpace ℝ (Fin 2) ↦
        x 0 ^ 2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext x i
      fin_cases i <;> simp [witnessQuadMap]
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      have hp := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
          (x := (0 : EuclideanSpace ℝ (Fin 2)))).pow 2
      simpa using hp
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hadd := (h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fun_add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hsum := hadd.congr_fderiv
      (g' := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (ContinuousLinearMap.ext fun x ↦ by simp)
    rw [← hfun] at hsum
    convert hsum using 2
  have hanal_mat : analyticalLinearizationMatrix witnessQuadMap 0 =
      Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0) := by
    ext i j
    rw [analyticalLinearizationMatrix_apply, hfderiv.fderiv]
    fin_cases i <;> fin_cases j <;> simp
  have hanal_off : analyticalLinearizationOffset witnessQuadMap 0 = 0 := by
    rw [analyticalLinearizationOffset_def, map_zero, sub_zero]
    ext i
    fin_cases i <;> simp [witnessQuadMap]
  have hsl_mse : ∫ x, ‖witnessQuadMap x -
        ((slMatrix witnessQuadMap 0 1).toEuclideanLin x + slOffset witnessQuadMap 0 1)‖ ^ 2 ∂p =
      2 := by
    rw [integral_norm_sq_sl_residual Matrix.PosDef.one memLp_witnessQuadMap, herr]
    simp [Matrix.trace]
  have hanal_mse : ∫ x, ‖witnessQuadMap x -
        ((analyticalLinearizationMatrix witnessQuadMap 0).toEuclideanLin x +
          analyticalLinearizationOffset witnessQuadMap 0)‖ ^ 2 ∂p = 3 := by
    have hpt : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖witnessQuadMap x -
          ((analyticalLinearizationMatrix witnessQuadMap 0).toEuclideanLin x +
            analyticalLinearizationOffset witnessQuadMap 0)‖ ^ 2) =
        fun x ↦ x 0 ^ 4 := by
      ext x
      rw [hanal_mat, hanal_off, add_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : (Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0)).toEuclideanLin
          x 0 = 0 := by
        rw [toEuclideanLin_eval_eq_sum]; simp
      have h1 : (Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 : ℝ) else 0)).toEuclideanLin
          x 1 = x 1 := by
        rw [toEuclideanLin_eval_eq_sum]; simp
      simp only [witnessQuadMap, PiLp.sub_apply, ↓reduceIte, one_ne_zero, h0, h1, sub_zero,
        sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      ring
    rw [hpt, integral_witness_eval_zero_pow_four]
  refine ⟨herr_ne, hmat, hoff, herr,
    fun A' b' ↦ sl_mse_optimality Matrix.PosDef.one memLp_witnessQuadMap A' b', ?_⟩
  rw [hsl_mse, hanal_mse]
  norm_num

end NonlinearWitness

end Papers.arxiv_2404_15359
