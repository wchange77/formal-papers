module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Varun Srivastava, Mert
   Pilanci, "Matrix Compression via Randomized Low Rank and Low Precision Factorization",
   arXiv:2310.11028 (v1), https://arxiv.org/abs/2310.11028. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Probability.RandomMatrix.WishartInverseTrace
public import Papers.arxiv_2310_11028.Defs

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Linear Algebra Inequalities and Random Matrix Preliminaries (`arXiv:2310.11028v1`)

Loewner-order Gram sandwiches, entrywise max-norm versus spectral-norm bounds, spectral-norm
submultiplicativity and minimum-singular-value supermultiplicativity, minimum-singular-value
perturbation bounds, full-column-rank Moore–Penrose pseudoinverse spectral-norm identities,
centered Gaussian Chernoff tails, expected inverse-Wishart trace under scaled Gaussian sketching,
and exponential moment characterization of the $\psi_2$ Orlicz sub-Gaussian norm under standard
Lean axioms.

Mixed Frobenius–spectral norm submultiplicativity, isometric/orthogonal spectrum and Frobenius
invariance, scaled Gaussian singular-value concentration, and Vershynin's $\psi_2$ operator-norm
tail bounds are imported directly from `PaperLib` and `TauCeti`
(`Matrix.frobenius_norm_mul_le_mul_opNorm`, `Matrix.frobenius_norm_mul_le_opNorm_mul`,
`Matrix.IsUnitaryCols.singularValues_mul`, `Matrix.IsUnitaryCols.frobenius_norm_mul_left`,
`ProbabilityTheory.le_measureReal_singularValues_scaledGaussianMatrix_Icc`, and
`ProbabilityTheory.iIndepFun.measureReal_opNorm_toEuclideanCLM_gt_le_of_memOrliczPsi_two`).

## Main declarations

- `loewner_transpose_mul_self_sandwich`, `entryMaxNorm_le_opNorm`, `opNorm_mul_le`,
  `minSingularValue_mul_ge`, `minSingularValue_add_ge_sub_opNorm`,
  `opNorm_pinv_eq_inv_minSingularValue`.
- `measureReal_abs_ge_gaussianReal_le`, `integral_trace_inv_transpose_mul_scaledSketch`.
- `integral_exp_sq_div_le_two_of_memOrliczPsi_two`,
  `psiOrliczNorm_two_le_of_integral_exp_sq_div_le_two`.

## Source correspondence

- `\label{app:preliminaries}`, `\label{subapp:linear-algebra-inequalities}`
  (`arXiv:2310.11028v1`):
  - `\label{lemma:loewner_order-matrix-product}`: `loewner_transpose_mul_self_sandwich`.
  - `\label{lem:max-norm-spectral-norm-inequality}`: `entryMaxNorm_le_opNorm`.
  - `\label{lem:spectral-norm-submultiplicative}`: `opNorm_mul_le`, `minSingularValue_mul_ge`.
  - `\label{lem:lower-bound-minimum-singular-value-matrix-sum}`:
    `minSingularValue_add_ge_sub_opNorm`.
- `\label{subapp:probability-and-random-matrix-theory}` (`arXiv:2310.11028v1`):
  - `\label{lemma:tail-bound-centered-Gaussian}`: `measureReal_abs_ge_gaussianReal_le`.
  - `\label{lemma:wishart-distribution}`: `integral_trace_inv_transpose_mul_scaledSketch`.
  - `\label{eq:subgaussian-random-variable-definition}`:
    `integral_exp_sq_div_le_two_of_memOrliczPsi_two`,
    `psiOrliczNorm_two_le_of_integral_exp_sq_div_le_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_11028

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Matrix MatrixOrder RealInnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Linear algebra inequalities -/

private lemma toEuclideanLin_mul_apply_real {m d p : Type*} [Fintype d] [Fintype p]
    [DecidableEq d] [DecidableEq p] (A : Matrix m d ℝ) (B : Matrix d p ℝ)
    (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

/-- Loewner-order sandwich for `Bᵀ * Aᵀ * A * B` between `σ_min(A)^2 • (Bᵀ * B)` and
`‖A‖_{2 → 2}^2 • (Bᵀ * B)`. -/
theorem loewner_transpose_mul_self_sandwich {n d m : Type*} [Fintype n] [Fintype d] [Finite m]
    [DecidableEq d] (A : Matrix n d ℝ) (B : Matrix d m ℝ) :
    (A.minSingularValue ^ 2) • (Bᵀ * B) ≤ Bᵀ * Aᵀ * A * B ∧
      Bᵀ * Aᵀ * A * B ≤ (‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2) • (Bᵀ * B) := by
  cases nonempty_fintype m
  have hBB_herm : (Bᵀ * B).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B |>.isHermitian
  have hAB_eq : Bᵀ * Aᵀ * A * B = (A * B)ᵀ * (A * B) := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hAB_herm : (Bᵀ * Aᵀ * A * B).IsHermitian := by
    rw [hAB_eq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (A * B) |>.isHermitian
  have hquad_B (x : m → ℝ) :
      star x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = ‖(WithLp.toLp 2 (B *ᵥ x) : EuclideanSpace ℝ d)‖ ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, star_trivial,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
  have hquad_AB (x : m → ℝ) :
      star x ⬝ᵥ ((Bᵀ * Aᵀ * A * B) *ᵥ x) =
        ‖A.toEuclideanLin (WithLp.toLp 2 (B *ᵥ x))‖ ^ 2 := by
    rw [hAB_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      star_trivial, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Real.norm_eq_abs, sq]
  constructor
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hAB_herm.sub (hBB_herm.smul (IsSelfAdjoint.all _))) fun x ↦ ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hquad_AB, hquad_B, sub_nonneg]
    exact A.sq_minSingularValue_mul_norm_sq_le (WithLp.toLp 2 (B *ᵥ x))
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hBB_herm.smul (IsSelfAdjoint.all _)).sub hAB_herm) fun x ↦ ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hquad_AB, hquad_B, sub_nonneg, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (A.toEuclideanLin.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 (B *ᵥ x))) 2

/-- Entrywise maximum-magnitude norm `Matrix.entryMaxNorm` is bounded above by the Euclidean
spectral operator norm. -/
theorem entryMaxNorm_le_opNorm {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix n d ℝ) :
    A.entryMaxNorm ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  refine (Matrix.entryMaxNorm_le_iff A).mpr ⟨norm_nonneg _, fun i j ↦ ?_⟩
  open scoped Matrix.Norms.L2Operator in
  simpa only [Real.norm_eq_abs, Matrix.l2_opNorm_def, LinearEquiv.trans_apply] using
    Matrix.norm_apply_le_l2_opNorm A i j

/-- Submultiplicativity of the Euclidean spectral operator norm on matrix products. -/
theorem opNorm_mul_le {n d m : Type*} [Fintype n] [Fintype d] [Fintype m]
    [DecidableEq d] [DecidableEq m] (A : Matrix n d ℝ) (B : Matrix d m ℝ) :
    ‖(A * B).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  have hcomp : (A * B).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap.comp B.toEuclideanLin.toContinuousLinearMap := by
    ext x i
    exact congrFun (congrArg WithLp.ofLp (toEuclideanLin_mul_apply_real A B x)) i
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Supermultiplicativity of the domain-minimum singular value on matrix products:
`σ_min(A) * σ_min(B) ≤ σ_min(A * B)`. -/
theorem minSingularValue_mul_ge {n d m : Type*} [Fintype n] [Fintype d] [Fintype m]
    [DecidableEq d] [DecidableEq m] (A : Matrix n d ℝ) (B : Matrix d m ℝ) :
    A.minSingularValue * B.minSingularValue ≤ (A * B).minSingularValue := by
  by_cases hm : Nonempty m
  · let k₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ m)) :=
      ⟨Fintype.card m - 1, by
        rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
    let v : EuclideanSpace ℝ m := (A * B).toEuclideanLin.rightSingularBasis k₀
    have hv_norm : ‖v‖ = 1 := (A * B).toEuclideanLin.rightSingularBasis.norm_eq_one k₀
    have hv_app : ‖(A * B).toEuclideanLin v‖ = (A * B).minSingularValue := by
      rw [Matrix.minSingularValue_def]
      exact (A * B).toEuclideanLin.norm_apply_rightSingularBasis k₀
    calc A.minSingularValue * B.minSingularValue
        = A.minSingularValue * (B.minSingularValue * ‖v‖) := by rw [hv_norm, mul_one]
      _ ≤ A.minSingularValue * ‖B.toEuclideanLin v‖ :=
          mul_le_mul_of_nonneg_left (B.minSingularValue_mul_norm_le v) A.minSingularValue_nonneg
      _ ≤ ‖A.toEuclideanLin (B.toEuclideanLin v)‖ :=
          A.minSingularValue_mul_norm_le (B.toEuclideanLin v)
      _ = (A * B).minSingularValue := by rw [← toEuclideanLin_mul_apply_real, hv_app]
  · have : IsEmpty m := not_nonempty_iff.mp hm
    simp

/-- Weyl-type lower bound on the minimum singular value of a matrix sum:
`σ_min(A) - ‖B‖_{2 → 2} ≤ σ_min(A + B)`. -/
theorem minSingularValue_add_ge_sub_opNorm {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (A B : Matrix n d ℝ) :
    A.minSingularValue - ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ (A + B).minSingularValue := by
  by_cases hd : Nonempty d
  · let k₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ d)) :=
      ⟨Fintype.card d - 1, by
        rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
    let v : EuclideanSpace ℝ d := (A + B).toEuclideanLin.rightSingularBasis k₀
    have hv_norm : ‖v‖ = 1 := (A + B).toEuclideanLin.rightSingularBasis.norm_eq_one k₀
    have hv_app : ‖(A + B).toEuclideanLin v‖ = (A + B).minSingularValue := by
      rw [Matrix.minSingularValue_def]
      exact (A + B).toEuclideanLin.norm_apply_rightSingularBasis k₀
    have hA : A.minSingularValue ≤ ‖A.toEuclideanLin v‖ := by
      simpa [hv_norm] using A.minSingularValue_mul_norm_le v
    have hB : ‖B.toEuclideanLin v‖ ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
      simpa [hv_norm] using B.toEuclideanLin.toContinuousLinearMap.le_opNorm v
    have htri : ‖A.toEuclideanLin v‖ ≤ ‖(A + B).toEuclideanLin v‖ + ‖B.toEuclideanLin v‖ := by
      have heq : A.toEuclideanLin v = (A + B).toEuclideanLin v - B.toEuclideanLin v := by
        rw [map_add, LinearMap.add_apply, add_sub_cancel_right]
      rw [heq]
      exact norm_sub_le _ _
    linarith
  · have : IsEmpty d := not_nonempty_iff.mp hd
    simp

/-- For any real matrix `M` with strictly positive domain-minimum singular value
`0 < M.minSingularValue`, the Euclidean operator norm of its Moore–Penrose pseudoinverse `M.pinv`
equals `(M.minSingularValue)⁻¹`. -/
theorem opNorm_pinv_eq_inv_minSingularValue {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] [DecidableEq k] {M : Matrix n k ℝ} (hσ : 0 < M.minSingularValue) :
    ‖M.pinv.toEuclideanLin.toContinuousLinearMap‖ = (M.minSingularValue)⁻¹ := by
  obtain ⟨hk_ne, hinj_lin⟩ := (M.minSingularValue_pos_iff).mp hσ
  have hinj_mv : Function.Injective M.mulVec := fun x y hxy ↦
    congrArg WithLp.ofLp (hinj_lin (WithLp.ofLp_injective 2 (by simpa using hxy)))
  have hpinv_mul : M.pinv * M = 1 := by
    have hdet : IsUnit (Mᴴ * M).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hinj_mv)
    rw [Matrix.pinv_eq_of_mulVec_injective hinj_mv, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet]
  have hproj_norm (y : EuclideanSpace ℝ n) : ‖(M * M.pinv).toEuclideanLin y‖ ≤ ‖y‖ := by
    set P : Matrix n n ℝ := M * M.pinv
    by_cases hPy : ‖P.toEuclideanLin y‖ = 0
    · rw [hPy]; exact norm_nonneg y
    · have hPy_pos : 0 < ‖P.toEuclideanLin y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hPy)
      have hPP : Pᴴ * P = P := by
        rw [(Matrix.isHermitian_mul_pinv M).eq]
        simpa only [P, Matrix.mul_assoc] using
          congrArg (· * M.pinv) (Matrix.mul_pinv_mul_self M)
      have hsq : ‖P.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ * ‖P.toEuclideanLin y‖ := by
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left (𝕜 := ℝ),
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply_real, hPP]
        exact (real_inner_le_norm (P.toEuclideanLin y) y).trans_eq (mul_comm _ _)
      exact le_of_mul_le_mul_right (by linarith [sq ‖P.toEuclideanLin y‖]) hPy_pos
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ.le) fun y ↦ ?_
    have hcoerc := M.minSingularValue_mul_norm_le (M.pinv.toEuclideanLin y)
    rw [← toEuclideanLin_mul_apply_real] at hcoerc
    have hle : M.minSingularValue * ‖M.pinv.toEuclideanLin y‖ ≤ ‖y‖ :=
      hcoerc.trans (hproj_norm y)
    change ‖M.pinv.toEuclideanLin y‖ ≤ (M.minSingularValue)⁻¹ * ‖y‖
    rw [inv_mul_eq_div, le_div_iff₀' hσ]
    exact hle
  · let k₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ k)) :=
      ⟨Fintype.card k - 1, by
        rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos one_pos⟩
    let v : EuclideanSpace ℝ k := M.toEuclideanLin.rightSingularBasis k₀
    have hv_norm : ‖v‖ = 1 := M.toEuclideanLin.rightSingularBasis.norm_eq_one k₀
    have hMv_norm : ‖M.toEuclideanLin v‖ = M.minSingularValue := by
      rw [Matrix.minSingularValue_def]
      exact M.toEuclideanLin.norm_apply_rightSingularBasis k₀
    have hrec : M.pinv.toEuclideanLin.toContinuousLinearMap (M.toEuclideanLin v) = v := by
      change M.pinv.toEuclideanLin (M.toEuclideanLin v) = v
      rw [← toEuclideanLin_mul_apply_real, hpinv_mul]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hbound := M.pinv.toEuclideanLin.toContinuousLinearMap.le_opNorm (M.toEuclideanLin v)
    rw [hrec, hv_norm, hMv_norm] at hbound
    exact (inv_le_iff_one_le_mul₀ hσ).mpr hbound

/-! ### 2. Probability and random matrix theory -/

/-- Two-sided Chernoff tail bound for a centered real Gaussian measure `gaussianReal 0 v` with
positive variance `0 < v`: for `0 ≤ t`, `P(|X| ≥ t) ≤ 2 * exp (-t^2 / (2 v))`. -/
theorem measureReal_abs_ge_gaussianReal_le {v : ℝ≥0} (hv : 0 < v) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 v).real {x : ℝ | t ≤ |x|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : 0 < (v : ℝ) := hv
  have hs_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hmp : MeasurePreserving (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z)
      (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; exact Real.sq_sqrt hv_pos.le
  have hpre : (fun z : ℝ ↦ Real.sqrt (v : ℝ) * z) ⁻¹' {x : ℝ | t ≤ |x|} =
      {z : ℝ | t / Real.sqrt (v : ℝ) ≤ z} ∪ {z : ℝ | t / Real.sqrt (v : ℝ) ≤ -z} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union]
    rw [abs_mul, abs_of_pos hs_pos, ← div_le_iff₀' hs_pos, le_abs]
  have hsub : HasSubgaussianMGF (fun z : ℝ ↦ z) 1 (gaussianReal 0 1) :=
    ⟨fun u ↦ integrable_exp_mul_gaussianReal u, fun u ↦ by simp [mgf_fun_id_gaussianReal]⟩
  have h1 := hsub.measure_ge_le (div_nonneg ht hs_pos.le)
  have h2 := hsub.neg.measure_ge_le (div_nonneg ht hs_pos.le)
  simp only [Pi.neg_apply] at h2
  rw [← hmp.measureReal_preimage (measurableSet_le measurable_const
    continuous_abs.measurable).nullMeasurableSet, hpre]
  refine (measureReal_union_le _ _).trans ?_
  have hexp : -(t / Real.sqrt (v : ℝ)) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) =
      -t ^ 2 / (2 * (v : ℝ)) := by
    rw [NNReal.coe_one, div_pow, Real.sq_sqrt hv_pos.le]
    field_simp [hv_pos.ne']
  rw [hexp] at h1 h2
  linarith

private lemma inv_smul_matrix_fin {m : ℕ} {c : ℝ} (hc : c ≠ 0)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hdet : M.det = 0
  · have hc_det : (c • M).det = 0 := by
      rw [Matrix.det_smul, Fintype.card_fin, hdet, mul_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hc_det]),
      Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet]), smul_zero]
  · have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    exact Matrix.inv_eq_left_inv (by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, Matrix.nonsing_inv_mul _ hM_unit, one_smul])

/-- Expected inverse-Wishart trace of `(Sᵀ * S)⁻¹` under `scaledSketchMeasure d m`: for `1 ≤ m`
and `m + 2 ≤ d`, `𝔼[tr((Sᵀ * S)⁻¹)] = m^2 / (d - m - 1)`. -/
theorem integral_trace_inv_transpose_mul_scaledSketch {d m : ℕ} (hm : 1 ≤ m) (hdm : m + 2 ≤ d) :
    ∫ S : Matrix (Fin d) (Fin m) ℝ, (Sᵀ * S)⁻¹.trace ∂scaledSketchMeasure d m =
      (m : ℝ) ^ 2 / ((d : ℝ) - (m : ℝ) - 1) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ d)
  have hp : 2 ≤ p := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have htr_meas : Measurable (fun S : Matrix (Fin (m + p)) (Fin m) ℝ ↦ (Sᵀ * S)⁻¹.trace) := by
    have hmul : Measurable (fun S : Matrix (Fin (m + p)) (Fin m) ℝ ↦ Sᵀ * S) := by
      rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
      fun_prop
    have hinv : Measurable (fun S : Matrix (Fin (m + p)) (Fin m) ℝ ↦ (Sᵀ * S)⁻¹) :=
      TauCeti.measurable_matrix_inv.comp hmul
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.measurable_sum _ fun i _ ↦
      (Matrix.measurable_apply (i := i) (j := i)).comp hinv
  have hscale_pt (G : Matrix (Fin (m + p)) (Fin m) ℝ) :
      ((((Real.sqrt (m : ℝ))⁻¹ • G)ᵀ * ((Real.sqrt (m : ℝ))⁻¹ • G))⁻¹).trace =
        (m : ℝ) * (Gᵀ * G)⁻¹.trace := by
    have hsq : ((Real.sqrt (m : ℝ))⁻¹ • G)ᵀ * ((Real.sqrt (m : ℝ))⁻¹ • G) =
        (m : ℝ)⁻¹ • (Gᵀ * G) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← sq, inv_pow, Real.sq_sqrt hm_pos.le]
    rw [hsq, inv_smul_matrix_fin (inv_ne_zero hm_pos.ne'), inv_inv, Matrix.trace_smul,
      smul_eq_mul]
  rw [scaledSketchMeasure_def, integral_map (by fun_prop) htr_meas.aestronglyMeasurable]
  simp_rw [hscale_pt, integral_const_mul]
  have htr_G : Measurable (fun Z : Matrix (Fin m) (Fin (m + p)) ℝ ↦ (Z * Zᵀ)⁻¹.trace) := by
    have h1 : Measurable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        (W : Matrix (Fin m) (Fin m) ℝ)⁻¹.trace) := by
      have h2 : Measurable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
          (B : Matrix (Fin m) (Fin m) ℝ).trace) :=
        Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
      simpa [Function.comp_def, TauCeti.coe_symmetricInv] using
        h2.comp TauCeti.measurable_symmetricInv
    simpa [Function.comp_def, TauCeti.Probability.coe_gramSym] using
      h1.comp (TauCeti.Probability.measurable_gramSym m (m + p))
  have hmp_tr : MeasurePreserving
      (Matrix.transpose : Matrix (Fin (m + p)) (Fin m) ℝ → Matrix (Fin m) (Fin (m + p)) ℝ)
      (TauCeti.Probability.stdGaussianMatrix (m + p) m)
      (TauCeti.Probability.stdGaussianMatrix m (m + p)) :=
    ⟨by rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply,
      TauCeti.Probability.map_transpose_stdGaussianMatrix (m + p) m⟩
  have h1 : ∫ G : Matrix (Fin (m + p)) (Fin m) ℝ, (Gᵀ * G)⁻¹.trace
        ∂TauCeti.Probability.stdGaussianMatrix (m + p) m =
      ∫ Z : Matrix (Fin m) (Fin (m + p)) ℝ, (Z * Zᵀ)⁻¹.trace
        ∂TauCeti.Probability.stdGaussianMatrix m (m + p) := by
    simpa [Function.comp_def] using (integral_map hmp_tr.measurable.aemeasurable
      htr_G.aestronglyMeasurable).symm.trans (by rw [hmp_tr.map_eq])
  have hmap_W := TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
    (k := m) (n := m + p) (Nat.le_add_right m p)
  rw [show ((m + p : ℕ) : ℝ) = (m : ℝ) + p by push_cast; ring] at hmap_W
  have htr_sym : Measurable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      (W : Matrix (Fin m) (Fin m) ℝ)⁻¹.trace) := by
    have h2 : Measurable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        (B : Matrix (Fin m) (Fin m) ℝ).trace) :=
      Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
    simpa [Function.comp_def, TauCeti.coe_symmetricInv] using
      h2.comp TauCeti.measurable_symmetricInv
  have h2 : ∫ Z : Matrix (Fin m) (Fin (m + p)) ℝ, (Z * Zᵀ)⁻¹.trace
        ∂TauCeti.Probability.stdGaussianMatrix m (m + p) =
      ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ),
        (W : Matrix (Fin m) (Fin m) ℝ)⁻¹.trace
        ∂TauCeti.Probability.nonsingularWishartMeasure ((m : ℝ) + p) 1 := by
    rw [← hmap_W, integral_map (TauCeti.Probability.measurable_gramSym m (m + p)).aemeasurable
      htr_sym.aestronglyMeasurable]
    simp only [TauCeti.Probability.coe_gramSym]
  rw [h1, h2, TauCeti.Probability.integral_trace_inv_nonsingularWishartMeasure_one m hp]
  push_cast
  ring_nf

/-- Exponential moment characterization (`𝔼[exp (X^2 / K^2)] ≤ 2`) of the $\psi_2$ Orlicz
sub-Gaussian norm: if `X ∈ L^{\psi_2}(μ)` on a probability space and `K ≥ psiOrliczNorm 2 X μ`
with `0 < K`, then `exp (X^2 / K^2)` is integrable and `∫ ω, exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2`. -/
theorem integral_exp_sq_div_le_two_of_memOrliczPsi_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi 2 X μ) {K : ℝ} (hK : 0 < K) (hle : psiOrliczNorm 2 X μ ≤ K) :
    Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) μ ∧
      ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2 := by
  set c : ℝ≥0 := ⟨K, hK.le⟩
  have hc_pos : 0 < c := NNReal.coe_pos.mp hK
  have he_le : eOrliczPsiNorm 2 X μ ≤ (c : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hmem]
    exact ENNReal.ofReal_le_ofReal hle
  have hmod := (eOrliczPsiNorm_le_coe_iff zero_lt_two hX hc_pos).mp he_le
  have hY_eq (ω : Ω) : ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) =
      ENNReal.ofReal (psiOrlicz 2 (|X ω| / (c : ℝ))) + 1 := by
    have hsq : (|X ω| / (c : ℝ)) ^ (2 : ℝ) = X ω ^ 2 / K ^ 2 := by
      change (|X ω| / K) ^ (2 : ℝ) = X ω ^ 2 / K ^ 2
      rw [Real.rpow_two, div_pow, sq_abs]
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (psiOrlicz_nonneg 2 (by positivity)) zero_le_one,
      psiOrlicz_def, hsq, sub_add_cancel]
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂μ ≤ 2 := by
    simp_rw [hY_eq]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact (add_le_add_left hmod 1).trans_eq one_add_one_eq_two
  have hm : AEStronglyMeasurable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) μ :=
    (((hX.aemeasurable.pow_const 2).div_const (K ^ 2)).exp).aestronglyMeasurable
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
      Real.exp_nonneg _)).mpr (hlint.trans_lt ENNReal.ofNat_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hm]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hlint)

/-- Converse infimum bound for the $\psi_2$ Orlicz sub-Gaussian norm: if `0 < K` and
`∫ ω, exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2` for an integrable exponential quadratic moment on a
probability space, then `MemOrliczPsi 2 X μ` and `psiOrliczNorm 2 X μ ≤ K`. -/
theorem psiOrliczNorm_two_le_of_integral_exp_sq_div_le_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    {K : ℝ} (hK : 0 < K) (hint : Integrable (fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2)) μ)
    (hle : ∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ ≤ 2) :
    MemOrliczPsi 2 X μ ∧ psiOrliczNorm 2 X μ ≤ K := by
  set c : ℝ≥0 := ⟨K, hK.le⟩
  have hc_pos : 0 < c := NNReal.coe_pos.mp hK
  have hsub_int : Integrable (fun ω ↦ psiOrlicz 2 (|X ω| / K)) μ := by
    have heq : (fun ω ↦ psiOrlicz 2 (|X ω| / K)) =
        fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2) - 1 := by
      ext ω; rw [psiOrlicz_def, Real.rpow_two, div_pow, sq_abs]
    rw [heq]
    exact hint.sub (integrable_const 1)
  have hint_le : ∫ ω, psiOrlicz 2 (|X ω| / K) ∂μ ≤ 1 := by
    have heq : (fun ω ↦ psiOrlicz 2 (|X ω| / K)) =
        fun ω ↦ Real.exp (X ω ^ 2 / K ^ 2) - 1 := by
      ext ω; rw [psiOrlicz_def, Real.rpow_two, div_pow, sq_abs]
    rw [heq, integral_sub hint (integrable_const 1), integral_const, probReal_univ, one_smul]
    linarith
  have hmod : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / (c : ℝ))) ∂μ ≤ 1 := by
    change ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / K)) ∂μ ≤ 1
    rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
      (Filter.Eventually.of_forall fun _ ↦ psiOrlicz_nonneg 2 (by positivity))]
    exact (ENNReal.ofReal_le_ofReal hint_le).trans_eq ENNReal.ofReal_one
  have he_le : eOrliczPsiNorm 2 X μ ≤ (c : ℝ≥0∞) :=
    (eOrliczPsiNorm_le_coe_iff zero_lt_two hX hc_pos).mpr hmod
  exact ⟨ne_top_of_le_ne_top ENNReal.coe_ne_top he_le,
    (ENNReal.toReal_mono ENNReal.coe_ne_top he_le).trans_eq rfl⟩

end Papers.arxiv_2310_11028
