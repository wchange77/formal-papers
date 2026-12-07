module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jindi Zhong, Ziyuan Guo, Hongxia Wang,
   Huanshui Zhang, "An Efficient Algorithm for Learning-Based Visual Localization",
   arXiv:2511.04232, https://arxiv.org/abs/2511.04232v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.CantelliStopping
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2511_04232.AlgorithmEquivalence
public import Papers.arxiv_2511_04232.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Smooth Pseudo-Huber Objectives and Countable Rademacher Noise

Formalizes the smooth pseudo-Huber benchmark objectives (`pseudoHuber`, `scaledPseudoHuber3`),
exact diagonal Hessian (`pseudoHuberDiagHessian`) with lower clipping at `\mu = 1`, countable
fair-coin product probability space (`FairCoinSeq`, `fairCoinSeqMeasure`), independent Rademacher
coordinates (`rademacherCoord`), past-coin filtration (`pastCoinsSigma`), conditional
unbiasedness (`condExp_rademacherCoord_smul_eq_zero`), and decaying Rademacher gradient noise
(`scaledRademacherNoise`) for Section 4 of
`arXiv:2511.04232v1` inside `Papers.arxiv_2511_04232`.
-/

@[expose] public section

namespace Papers.arxiv_2511_04232

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### Smooth pseudo-Huber benchmark objectives and exact clipped Hessian diagonal -/

section PseudoHuber

variable {d : ℕ}

/-- Smooth pseudo-Huber objective `f(x) = \sqrt{\|x\|^2 + 1}` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def pseudoHuber (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.sqrt (‖x‖ ^ 2 + 1)

/-- Definitional expansion of `pseudoHuber`. -/
theorem pseudoHuber_def (x : EuclideanSpace ℝ (Fin d)) :
    pseudoHuber x = Real.sqrt (‖x‖ ^ 2 + 1) := rfl

@[simp, grind =]
theorem pseudoHuber_zero : pseudoHuber (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [pseudoHuber_def]

@[simp, grind =]
theorem pseudoHuber_neg (x : EuclideanSpace ℝ (Fin d)) : pseudoHuber (-x) = pseudoHuber x := by
  simp [pseudoHuber_def]

/-- Global lower bound `1 ≤ pseudoHuber x` (`f^* = 1`), attained at `x = 0`. -/
theorem one_le_pseudoHuber (x : EuclideanSpace ℝ (Fin d)) : 1 ≤ pseudoHuber x := by
  rw [pseudoHuber_def]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x‖])

/-- Strict positivity `0 < pseudoHuber x` on `EuclideanSpace ℝ (Fin d)`. -/
theorem pseudoHuber_pos (x : EuclideanSpace ℝ (Fin d)) : 0 < pseudoHuber x :=
  lt_of_lt_of_le zero_lt_one (one_le_pseudoHuber x)

/-- Square identity `(pseudoHuber x) ^ 2 = ‖x‖ ^ 2 + 1`. -/
theorem sq_pseudoHuber (x : EuclideanSpace ℝ (Fin d)) : (pseudoHuber x) ^ 2 = ‖x‖ ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

/-- Fréchet derivative of `pseudoHuber` at `x`. -/
theorem hasFDerivAt_pseudoHuber (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt pseudoHuber (innerSL ℝ ((Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x)) x := by
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have h1 := ((hasFDerivAt_id x).norm_sq).add_const (1 : ℝ)
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x h1).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real,
    nsmul_eq_mul, smul_eq_mul]
  ring

/-- Global differentiability of `pseudoHuber`. -/
theorem differentiable_pseudoHuber : Differentiable ℝ (pseudoHuber (d := d)) :=
  fun x ↦ (hasFDerivAt_pseudoHuber x).differentiableAt

/-- Gradient characterization `HasGradientAt` for `pseudoHuber`. -/
theorem hasGradientAt_pseudoHuber (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt pseudoHuber ((Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x) x := by
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (innerSL ℝ x) = x :=
    ext_inner_right ℝ fun v ↦ by simp
  simpa [hdual] using (hasFDerivAt_pseudoHuber x).hasGradientAt

/-- Closed-form gradient `\nabla f(x) = (\|x\|^2 + 1)^{-1/2} x` of `pseudoHuber`. -/
theorem gradient_pseudoHuber (x : EuclideanSpace ℝ (Fin d)) :
    gradient pseudoHuber x = (Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x :=
  (hasGradientAt_pseudoHuber x).gradient

@[simp, grind =]
theorem gradient_pseudoHuber_zero : gradient pseudoHuber (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [gradient_pseudoHuber]

@[simp, grind =]
theorem gradient_pseudoHuber_neg (x : EuclideanSpace ℝ (Fin d)) :
    gradient pseudoHuber (-x) = -gradient pseudoHuber x := by simp [gradient_pseudoHuber]

/-- Squared Euclidean norm identity `‖gradient pseudoHuber x‖ ^ 2 = ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1)`. -/
theorem norm_gradient_pseudoHuber_sq (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient pseudoHuber x‖ ^ 2 = ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1) := by
  rw [gradient_pseudoHuber, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]

/-- Strict global gradient norm bound `‖gradient pseudoHuber x‖ < 1`. -/
theorem norm_gradient_pseudoHuber_lt_one (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient pseudoHuber x‖ < 1 := by
  have hsq : ‖gradient pseudoHuber x‖ ^ 2 < 1 := by
    rw [norm_gradient_pseudoHuber_sq]; exact (div_lt_one (by positivity)).mpr (by linarith)
  nlinarith [norm_nonneg (gradient pseudoHuber x)]

/-- Non-strict global gradient norm bound `‖gradient pseudoHuber x‖ ≤ 1`. -/
theorem norm_gradient_pseudoHuber_le_one (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient pseudoHuber x‖ ≤ 1 := (norm_gradient_pseudoHuber_lt_one x).le

private noncomputable def pseudoHuberHessianCLM (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (pseudoHuber x)⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
    ((‖x‖ ^ 2 + 1)⁻¹ • innerSL ℝ x).smulRight x)

private lemma pseudoHuberHessianCLM_apply (x v : EuclideanSpace ℝ (Fin d)) :
    pseudoHuberHessianCLM x v = (pseudoHuber x)⁻¹ • (v - (⟪x, v⟫ / (‖x‖ ^ 2 + 1)) • x) := by
  simp [pseudoHuberHessianCLM, div_eq_inv_mul]

private lemma hasFDerivAt_gradient_pseudoHuber (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gradient (pseudoHuber (d := d))) (pseudoHuberHessianCLM x) x := by
  rw [show (gradient (pseudoHuber (d := d))) = fun y ↦ (pseudoHuber y)⁻¹ • y from
    funext gradient_pseudoHuber]
  have hinv := (hasDerivAt_inv (pseudoHuber_pos x).ne').comp_hasFDerivAt x
    (hasFDerivAt_pseudoHuber x)
  refine (hinv.smul (hasFDerivAt_id x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [pseudoHuberHessianCLM_apply]
  have hs_nn : 0 ≤ ‖x‖ ^ 2 + 1 := by positivity
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
    innerSL_apply_apply, id_eq, pseudoHuber_def, Real.sq_sqrt hs_nn, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]; congr 2; ring

private lemma norm_pseudoHuberHessianCLM_le_one (x : EuclideanSpace ℝ (Fin d)) :
    ‖pseudoHuberHessianCLM x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [pseudoHuberHessianCLM_apply, one_mul]
  set s : ℝ := ‖x‖ ^ 2 + 1
  have hs_pos : 0 < s := by positivity
  set c : ℝ := ⟪x, v⟫ / s
  have hnorm_sub : ‖v - c • x‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm x v]
    have hident : 2 * (c * ⟪x, v⟫) - c ^ 2 * ‖x‖ ^ 2 = ⟪x, v⟫ ^ 2 * (‖x‖ ^ 2 + 2) / s ^ 2 := by
      dsimp only [c, s]; field_simp [hs_pos.ne']; ring
    linarith [show 0 ≤ ⟪x, v⟫ ^ 2 * (‖x‖ ^ 2 + 2) / s ^ 2 by positivity]
  have hw_le : ‖v - c • x‖ ≤ ‖v‖ := by nlinarith [norm_nonneg (v - c • x), norm_nonneg v]
  have hinv_le : (pseudoHuber x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pseudoHuber x)
  have hinv_nn : 0 ≤ (pseudoHuber x)⁻¹ := inv_nonneg.mpr (pseudoHuber_pos x).le
  rw [norm_smul, Real.norm_of_nonneg hinv_nn]
  simpa using mul_le_mul hinv_le hw_le (norm_nonneg _) zero_le_one

/-- Global `1`-Lipschitz continuity of `gradient pseudoHuber` on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitz_gradient_pseudoHuber (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient pseudoHuber x - gradient pseudoHuber y‖ ≤ 1 * ‖x - y‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hasFDerivAt_gradient_pseudoHuber z).differentiableAt)
    (fun z _ ↦ ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rw [(hasFDerivAt_gradient_pseudoHuber z).fderiv]; exact norm_pseudoHuberHessianCLM_le_one z

/-- Continuity of `gradient pseudoHuber` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_gradient_pseudoHuber : Continuous (gradient (pseudoHuber (d := d))) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa only [NNReal.coe_one, dist_eq_norm] using lipschitz_gradient_pseudoHuber x y).continuous

/-- Bundled `TauCeti.HasLipschitzGrad 1` smoothness of `pseudoHuber`. -/
theorem hasLipschitzGrad_pseudoHuber :
    TauCeti.HasLipschitzGrad 1 (pseudoHuber (d := d)) (gradient pseudoHuber) :=
  TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one,
    fun x ↦ by rw [gradient_pseudoHuber]; exact hasFDerivAt_pseudoHuber x,
    lipschitz_gradient_pseudoHuber⟩

/-- Exact diagonal Hessian matrix of `pseudoHuber` at `x`, with diagonal entries
`(\|x\|^2 + 1 - x_i^2) / ((\|x\|^2 + 1) \sqrt{\|x\|^2 + 1})`. -/
noncomputable def pseudoHuberDiagHessian (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦
    (‖x‖ ^ 2 + 1 - (x.ofLp i) ^ 2) / ((‖x‖ ^ 2 + 1) * Real.sqrt (‖x‖ ^ 2 + 1))

/-- Definitional expansion of `pseudoHuberDiagHessian`. -/
theorem pseudoHuberDiagHessian_def (x : EuclideanSpace ℝ (Fin d)) :
    pseudoHuberDiagHessian x = Matrix.diagonal fun i ↦
      (‖x‖ ^ 2 + 1 - (x.ofLp i) ^ 2) / ((‖x‖ ^ 2 + 1) * Real.sqrt (‖x‖ ^ 2 + 1)) := rfl

@[simp, grind =]
theorem pseudoHuberDiagHessian_apply_diag (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pseudoHuberDiagHessian x i i =
      (‖x‖ ^ 2 + 1 - (x.ofLp i) ^ 2) / ((‖x‖ ^ 2 + 1) * Real.sqrt (‖x‖ ^ 2 + 1)) := by
  simp [pseudoHuberDiagHessian_def]

/-- The `(i, i)` entry of `pseudoHuberDiagHessian x` equals the exact directional second derivative
`\langle e_i, D(\nabla f)(x) e_i \rangle` along the `i`-th standard basis vector. -/
theorem inner_fderiv_gradient_pseudoHuber_single (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ⟪EuclideanSpace.single i (1 : ℝ),
        fderiv ℝ (gradient (pseudoHuber (d := d))) x (EuclideanSpace.single i (1 : ℝ))⟫ =
      pseudoHuberDiagHessian x i i := by
  rw [(hasFDerivAt_gradient_pseudoHuber x).fderiv, pseudoHuberHessianCLM_apply,
    pseudoHuberDiagHessian_apply_diag, pseudoHuber_def]
  have hs_pos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (‖x‖ ^ 2 + 1) := Real.sqrt_pos_of_pos hs_pos
  have hinner_ee : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ = 1 := by
    simp
  have hinner_xe : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x.ofLp i := by
    simp [EuclideanSpace.inner_single_right]
  have hinner_ex : ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x.ofLp i := by
    simp [EuclideanSpace.inner_single_left]
  rw [inner_smul_right, inner_sub_right, inner_smul_right, hinner_ee, hinner_xe, hinner_ex]
  field_simp [hs_pos.ne', hsqrt_pos.ne']

/-- Every diagonal second derivative of `pseudoHuber` lies in `(0, 1]`. -/
theorem pseudoHuberDiagHessian_diag_mem_Ioc (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 < pseudoHuberDiagHessian x i i ∧ pseudoHuberDiagHessian x i i ≤ 1 := by
  rw [pseudoHuberDiagHessian_apply_diag]
  have hcoord : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin d ↦ ‖x.ofLp j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hs_pos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hsqrt_ge : 1 ≤ Real.sqrt (‖x‖ ^ 2 + 1) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x‖])
  have hden_pos : 0 < (‖x‖ ^ 2 + 1) * Real.sqrt (‖x‖ ^ 2 + 1) := by positivity
  have hprod : ‖x‖ ^ 2 + 1 ≤ (‖x‖ ^ 2 + 1) * Real.sqrt (‖x‖ ^ 2 + 1) :=
    le_mul_of_one_le_right hs_pos.le hsqrt_ge
  exact ⟨div_pos (by linarith) hden_pos,
    (div_le_one hden_pos).mpr (by linarith [sq_nonneg (x.ofLp i)])⟩

/-- Lower diagonal clipping at threshold `\mu = 1` maps `pseudoHuberDiagHessian x` identically to
the identity matrix `1` for every `x : EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
theorem clipDiagLower_one_pseudoHuberDiagHessian (x : EuclideanSpace ℝ (Fin d)) :
    clipDiagLower 1 (pseudoHuberDiagHessian x) = 1 := by
  rw [clipDiagLower_def]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      max_eq_right (pseudoHuberDiagHessian_diag_mem_Ioc x i).2]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Scaled smooth pseudo-Huber objective `3 * pseudoHuber x` on `EuclideanSpace ℝ (Fin 2)` with
smoothness constant `L = 3` and global minimum `3`. -/
noncomputable def scaledPseudoHuber3 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 3 * pseudoHuber x

/-- Definitional expansion of `scaledPseudoHuber3`. -/
theorem scaledPseudoHuber3_def (x : EuclideanSpace ℝ (Fin 2)) :
    scaledPseudoHuber3 x = 3 * pseudoHuber x := rfl

/-- Global lower bound `3 ≤ scaledPseudoHuber3 x` (`f^* = 3`). -/
theorem three_le_scaledPseudoHuber3 (x : EuclideanSpace ℝ (Fin 2)) :
    3 ≤ scaledPseudoHuber3 x := by rw [scaledPseudoHuber3_def]; linarith [one_le_pseudoHuber x]

private lemma hasFDerivAt_scaledPseudoHuber3 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt scaledPseudoHuber3
      (innerSL ℝ ((3 : ℝ) • ((Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x))) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (3 : ℝ) * pseudoHuber y)
      ((3 : ℝ) • innerSL ℝ ((Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x)) x :=
    (hasFDerivAt_pseudoHuber x).const_mul (3 : ℝ)
  exact (show HasFDerivAt scaledPseudoHuber3 _ x from h1).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp)

/-- Gradient characterization `HasGradientAt` for `scaledPseudoHuber3`. -/
theorem hasGradientAt_scaledPseudoHuber3 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt scaledPseudoHuber3 ((3 : ℝ) • ((Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x)) x := by
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (innerSL ℝ x) = x :=
    ext_inner_right ℝ fun v ↦ by simp
  simpa [hdual] using (hasFDerivAt_scaledPseudoHuber3 x).hasGradientAt

/-- Global differentiability of `scaledPseudoHuber3`. -/
theorem differentiable_scaledPseudoHuber3 : Differentiable ℝ scaledPseudoHuber3 :=
  fun x ↦ (hasFDerivAt_scaledPseudoHuber3 x).differentiableAt

/-- Closed-form gradient `gradient scaledPseudoHuber3 x = 3 • gradient pseudoHuber x`. -/
theorem gradient_scaledPseudoHuber3 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient scaledPseudoHuber3 x = (3 : ℝ) • ((Real.sqrt (‖x‖ ^ 2 + 1))⁻¹ • x) :=
  (hasGradientAt_scaledPseudoHuber3 x).gradient

/-- Global gradient norm bound `‖gradient scaledPseudoHuber3 x‖ ≤ 3`. -/
theorem norm_gradient_scaledPseudoHuber3_le_three (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient scaledPseudoHuber3 x‖ ≤ 3 := by
  rw [gradient_scaledPseudoHuber3, ← gradient_pseudoHuber, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  linarith [norm_gradient_pseudoHuber_le_one x]

/-- Global `3`-Lipschitz continuity of `gradient scaledPseudoHuber3`. -/
theorem lipschitz_gradient_scaledPseudoHuber3 (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient scaledPseudoHuber3 x - gradient scaledPseudoHuber3 y‖ ≤ 3 * ‖x - y‖ := by
  rw [gradient_scaledPseudoHuber3, gradient_scaledPseudoHuber3, ← gradient_pseudoHuber,
    ← gradient_pseudoHuber, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [lipschitz_gradient_pseudoHuber x y]

/-- Bundled `TauCeti.HasLipschitzGrad 3` smoothness of `scaledPseudoHuber3`. -/
theorem hasLipschitzGrad_scaledPseudoHuber3 :
    TauCeti.HasLipschitzGrad 3 scaledPseudoHuber3 (gradient scaledPseudoHuber3) :=
  TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num,
    fun x ↦ by rw [gradient_scaledPseudoHuber3]; exact hasFDerivAt_scaledPseudoHuber3 x,
    lipschitz_gradient_scaledPseudoHuber3⟩

end PseudoHuber

/-! ### Countable fair-coin product space and independent Rademacher noise -/

section FairCoinNoise

/-- Sample space `ℕ → Bool` of countable fair-coin sequences. -/
abbrev FairCoinSeq : Type := ℕ → Bool

/-- Countable product probability measure `\bigotimes_{k \in \mathbb{N}} (\frac{1}{2}\delta_{\top}
+ \frac{1}{2}\delta_{\bot})` on `FairCoinSeq`. -/
noncomputable def fairCoinSeqMeasure : Measure FairCoinSeq :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.cantelliFairCoinMeasure)

/-- Definitional expansion of `fairCoinSeqMeasure`. -/
theorem fairCoinSeqMeasure_def :
    fairCoinSeqMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.cantelliFairCoinMeasure) := rfl

/-- `fairCoinSeqMeasure` is a probability measure on `FairCoinSeq`. -/
instance instIsProbabilityMeasureFairCoinSeqMeasure :
    IsProbabilityMeasure fairCoinSeqMeasure := by
  let : IsProbabilityMeasure ProbabilityTheory.cantelliFairCoinMeasure :=
    ProbabilityTheory.isProbabilityMeasure_cantelliFairCoinMeasure
  rw [fairCoinSeqMeasure_def]; infer_instance

/-- Rademacher sign map sending `true` to `1` and `false` to `-1`. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional expansion of `rademacherSign`. -/
theorem rademacherSign_def (b : Bool) : rademacherSign b = if b then 1 else -1 := rfl

@[simp, grind =] theorem rademacherSign_true : rademacherSign true = 1 := rfl
@[simp, grind =] theorem rademacherSign_false : rademacherSign false = -1 := rfl

@[simp, grind =]
theorem rademacherSign_sq (b : Bool) : (rademacherSign b) ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign_def]

@[simp, grind =]
theorem abs_rademacherSign (b : Bool) : |rademacherSign b| = 1 := by
  cases b <;> norm_num [rademacherSign_def]

/-- Measurability of `rademacherSign`. -/
theorem measurable_rademacherSign : Measurable rademacherSign := Measurable.of_discrete

/-- `k`-th independent Rademacher coordinate `\pm 1` on `FairCoinSeq`. -/
def rademacherCoord (k : ℕ) (ω : FairCoinSeq) : ℝ := rademacherSign (ω k)

/-- Definitional expansion of `rademacherCoord`. -/
theorem rademacherCoord_def (k : ℕ) (ω : FairCoinSeq) :
    rademacherCoord k ω = rademacherSign (ω k) := rfl

/-- Measurability of `rademacherCoord k`. -/
theorem measurable_rademacherCoord (k : ℕ) : Measurable (rademacherCoord k) :=
  measurable_rademacherSign.comp (measurable_pi_apply k)

@[simp, grind =]
theorem rademacherCoord_sq (k : ℕ) (ω : FairCoinSeq) : (rademacherCoord k ω) ^ 2 = 1 :=
  rademacherSign_sq (ω k)

@[simp, grind =]
theorem abs_rademacherCoord (k : ℕ) (ω : FairCoinSeq) : |rademacherCoord k ω| = 1 :=
  abs_rademacherSign (ω k)

/-- Pushforward distribution of the `k`-th coin `ω ↦ ω k` under `fairCoinSeqMeasure`. -/
theorem map_coord_fairCoinSeqMeasure (k : ℕ) :
    fairCoinSeqMeasure.map (fun ω : FairCoinSeq ↦ ω k) =
      ProbabilityTheory.cantelliFairCoinMeasure := by
  let : IsProbabilityMeasure ProbabilityTheory.cantelliFairCoinMeasure :=
    ProbabilityTheory.isProbabilityMeasure_cantelliFairCoinMeasure
  rw [fairCoinSeqMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ProbabilityTheory.cantelliFairCoinMeasure) k

/-- Closed-form integral of any real observable `g : Bool → ℝ` against
`ProbabilityTheory.cantelliFairCoinMeasure`. -/
theorem integral_cantelliFairCoinMeasure (g : Bool → ℝ) :
    ∫ b, g b ∂ProbabilityTheory.cantelliFairCoinMeasure =
      (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := ⟨by simp [smul_apply]⟩
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := ⟨by simp [smul_apply]⟩
  have htrue : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
  have hfalse : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
  rw [ProbabilityTheory.cantelliFairCoinMeasure_def, integral_add_measure htrue hfalse,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

/-- Closed-form expectation of `ω ↦ g (ω k)` under `fairCoinSeqMeasure`. -/
theorem integral_comp_coord_fairCoinSeqMeasure (k : ℕ) (g : Bool → ℝ) :
    ∫ ω, g (ω k) ∂fairCoinSeqMeasure = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  have haesm : AEStronglyMeasurable g (fairCoinSeqMeasure.map (fun ω : FairCoinSeq ↦ ω k)) :=
    (Measurable.of_discrete (f := g)).aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply k).aemeasurable haesm, map_coord_fairCoinSeqMeasure,
    integral_cantelliFairCoinMeasure]

/-- Mutual independence of the Rademacher coordinate sequence `rademacherCoord` under
`fairCoinSeqMeasure`. -/
theorem iIndepFun_rademacherCoord :
    ProbabilityTheory.iIndepFun rademacherCoord fairCoinSeqMeasure := by
  let : IsProbabilityMeasure ProbabilityTheory.cantelliFairCoinMeasure :=
    ProbabilityTheory.isProbabilityMeasure_cantelliFairCoinMeasure
  rw [fairCoinSeqMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ ProbabilityTheory.cantelliFairCoinMeasure)
    (X := fun _ : ℕ ↦ rademacherSign) (fun _ ↦ measurable_rademacherSign)

/-- Zero-mean property `\mathbb{E}[\mathrm{rademacherCoord}_k] = 0` for every `k : ℕ`. -/
theorem integral_rademacherCoord (k : ℕ) :
    ∫ ω, rademacherCoord k ω ∂fairCoinSeqMeasure = 0 := by
  change ∫ ω, rademacherSign (ω k) ∂fairCoinSeqMeasure = 0
  rw [integral_comp_coord_fairCoinSeqMeasure]; norm_num

/-- Zero-mean property for vector-scaled Rademacher noise `rademacherCoord k ω • v`. -/
theorem integral_rademacherCoord_smul {d : ℕ} (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, rademacherCoord k ω • v ∂fairCoinSeqMeasure = 0 := by
  rw [integral_smul_const, integral_rademacherCoord, zero_smul]

/-- Past-coordinate `\sigma`-algebra generated by the first `k` fair coins `\omega_0, \dots,
\omega_{k-1}`. -/
@[implicit_reducible]
def pastCoinsSigma (k : ℕ) : MeasurableSpace FairCoinSeq :=
  ⨆ j ∈ Finset.range k, MeasurableSpace.comap (fun ω : FairCoinSeq ↦ ω j) inferInstance

/-- Definitional expansion of `pastCoinsSigma`. -/
theorem pastCoinsSigma_def (k : ℕ) :
    pastCoinsSigma k =
      ⨆ j ∈ Finset.range k, MeasurableSpace.comap (fun ω : FairCoinSeq ↦ ω j) inferInstance := rfl

@[simp, grind =]
theorem pastCoinsSigma_zero : pastCoinsSigma 0 = ⊥ := by simp [pastCoinsSigma_def]

private lemma pastCoinsSigma_eq_blockSigma (k : ℕ) :
    pastCoinsSigma k =
      TauCeti.Probability.blockSigma (fun j (ω : FairCoinSeq) ↦ ω j) (Set.Iio k) := by
  rw [pastCoinsSigma_def, TauCeti.Probability.blockSigma_def]
  refine iSup_congr fun j ↦ ?_
  by_cases hj : j < k
  · simp [Finset.mem_range.mpr hj, show j ∈ Set.Iio k from hj]
  · simp [hj, show j ∉ Set.Iio k from hj]

/-- Monotonicity of `pastCoinsSigma` in the horizon index `k`. -/
theorem pastCoinsSigma_mono : Monotone pastCoinsSigma := fun _ _ hjk ↦ by
  rw [pastCoinsSigma_eq_blockSigma, pastCoinsSigma_eq_blockSigma]
  exact TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hjk)

/-- `pastCoinsSigma k` is a sub-`\sigma`-algebra of `MeasurableSpace.pi`. -/
theorem pastCoinsSigma_le (k : ℕ) : pastCoinsSigma k ≤ MeasurableSpace.pi := by
  rw [pastCoinsSigma_eq_blockSigma]
  exact TauCeti.Probability.blockSigma_le (Set.Iio k) fun i _ ↦ measurable_pi_apply i

/-- Every coin coordinate `\omega_j` with `j < k` is `pastCoinsSigma k`-measurable. -/
theorem measurable_coord_pastCoinsSigma {j k : ℕ} (hjk : j < k) :
    Measurable[pastCoinsSigma k] (fun ω : FairCoinSeq ↦ ω j) := by
  rw [pastCoinsSigma_eq_blockSigma]
  exact TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun i (ω : FairCoinSeq) ↦ ω i) (S := Set.Iio k) hjk

/-- Every Rademacher coordinate `rademacherCoord j` with `j < k` is `pastCoinsSigma k`-measurable.
-/
theorem measurable_rademacherCoord_pastCoinsSigma {j k : ℕ} (hjk : j < k) :
    Measurable[pastCoinsSigma k] (rademacherCoord j) :=
  measurable_rademacherSign.comp (measurable_coord_pastCoinsSigma hjk)

/-- Independence of `ω ↦ ω k` from the past-coordinate `\sigma`-algebra `pastCoinsSigma k`. -/
theorem indep_coord_pastCoinsSigma (k : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (fun ω : FairCoinSeq ↦ ω k) inferInstance)
      (pastCoinsSigma k) fairCoinSeqMeasure := by
  let : IsProbabilityMeasure ProbabilityTheory.cantelliFairCoinMeasure :=
    ProbabilityTheory.isProbabilityMeasure_cantelliFairCoinMeasure
  have hi : ProbabilityTheory.iIndepFun (fun j (ω : FairCoinSeq) ↦ ω j) fairCoinSeqMeasure := by
    rw [fairCoinSeqMeasure_def]
    exact ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ ProbabilityTheory.cantelliFairCoinMeasure)
      (X := fun _ : ℕ ↦ id) (fun _ ↦ measurable_id)
  have hdisj : Disjoint ({k} : Set ℕ) (Set.Iio k) :=
    Set.disjoint_singleton_left.mpr Set.self_notMem_Iio
  have hblocks := TauCeti.Probability.indep_blockSigma_of_disjoint hi
    (fun j ↦ measurable_pi_apply j) hdisj
  rw [← pastCoinsSigma_eq_blockSigma] at hblocks
  have hle_coord : MeasurableSpace.comap (fun ω : FairCoinSeq ↦ ω k) inferInstance ≤
      TauCeti.Probability.blockSigma (fun j (ω : FairCoinSeq) ↦ ω j) ({k} : Set ℕ) :=
    (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun j (ω : FairCoinSeq) ↦ ω j) (S := ({k} : Set ℕ)) (Set.mem_singleton k)).comap_le
  exact ProbabilityTheory.indep_of_indep_of_le_left hblocks hle_coord

/-- Independence of `rademacherCoord k` from the past-coordinate `\sigma`-algebra
`pastCoinsSigma k`. -/
theorem indep_rademacherCoord_pastCoinsSigma (k : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (rademacherCoord k) inferInstance)
      (pastCoinsSigma k) fairCoinSeqMeasure := by
  have hle_rad : MeasurableSpace.comap (rademacherCoord k) inferInstance ≤
      MeasurableSpace.comap (fun ω : FairCoinSeq ↦ ω k) inferInstance := by
    change MeasurableSpace.comap (rademacherSign ∘ fun ω : FairCoinSeq ↦ ω k) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_rademacherSign.comap_le
  exact ProbabilityTheory.indep_of_indep_of_le_left (indep_coord_pastCoinsSigma k) hle_rad

/-- Conditional unbiasedness: for any sub-`\sigma`-algebra `m ≤ pastCoinsSigma k` and any vector
`v : EuclideanSpace ℝ (Fin d)`, the conditional expectation of `rademacherCoord k ω • v` given `m`
vanishes almost everywhere. -/
theorem condExp_rademacherCoord_smul_eq_zero {d : ℕ} {k : ℕ} {m : MeasurableSpace FairCoinSeq}
    (hm : m ≤ pastCoinsSigma k) (v : EuclideanSpace ℝ (Fin d)) :
    fairCoinSeqMeasure[fun ω ↦ rademacherCoord k ω • v | m] =ᵐ[fairCoinSeqMeasure] 0 := by
  let f : FairCoinSeq → EuclideanSpace ℝ (Fin d) := fun ω ↦ rademacherCoord k ω • v
  have hlin : Measurable (fun s : ℝ ↦ s • v) := measurable_id.smul_const v
  have hf_meas : @Measurable FairCoinSeq (EuclideanSpace ℝ (Fin d)) MeasurableSpace.pi
      inferInstance f := hlin.comp (measurable_rademacherCoord k)
  have hle_f : MeasurableSpace.comap f inferInstance ≤
      MeasurableSpace.comap (rademacherCoord k) inferInstance := by
    change MeasurableSpace.comap ((fun s : ℝ ↦ s • v) ∘ rademacherCoord k) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hlin.comap_le
  have hind : @ProbabilityTheory.Indep FairCoinSeq (MeasurableSpace.comap f inferInstance) m
      MeasurableSpace.pi fairCoinSeqMeasure :=
    ProbabilityTheory.indep_of_indep_of_le (indep_rademacherCoord_pastCoinsSigma k) hle_f hm
  have hm_amb : m ≤ MeasurableSpace.pi := hm.trans (pastCoinsSigma_le k)
  have hcond := @MeasureTheory.condExp_indep_eq FairCoinSeq (EuclideanSpace ℝ (Fin d)) _ _ _
    (MeasurableSpace.comap f inferInstance) m MeasurableSpace.pi fairCoinSeqMeasure f
    hf_meas.comap_le hm_amb inferInstance
    (Measurable.stronglyMeasurable (comap_measurable f)) hind
  filter_upwards [hcond] with ω hω
  rw [hω]; exact integral_rademacherCoord_smul k v

/-- Decaying Rademacher gradient-noise process `(\mathrm{rademacherCoord}_k(\omega) / (k + 1)) e_0`
in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with summable variance
`\sum_{k=1}^T \mathbb{E}[\|\zeta_k\|^2] \le 1`. -/
noncomputable def scaledRademacherNoise {d : ℕ} [NeZero d] (k : ℕ) (ω : FairCoinSeq) :
    EuclideanSpace ℝ (Fin d) :=
  (rademacherCoord k ω / ((k : ℝ) + 1)) •
    WithLp.toLp 2 (Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1)

/-- Definitional expansion of `scaledRademacherNoise`. -/
theorem scaledRademacherNoise_def {d : ℕ} [NeZero d] (k : ℕ) (ω : FairCoinSeq) :
    scaledRademacherNoise (d := d) k ω =
      (rademacherCoord k ω / ((k : ℝ) + 1)) •
        WithLp.toLp 2 (Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1) := rfl

/-- Measurability of `scaledRademacherNoise k`. -/
theorem measurable_scaledRademacherNoise {d : ℕ} [NeZero d] (k : ℕ) :
    Measurable (scaledRademacherNoise (d := d) k) :=
  ((measurable_rademacherCoord k).div_const ((k : ℝ) + 1)).smul_const _

/-- Deterministic Euclidean norm `‖scaledRademacherNoise k ω‖ = ((k : ℝ) + 1)⁻¹`. -/
theorem norm_scaledRademacherNoise {d : ℕ} [NeZero d] (k : ℕ) (ω : FairCoinSeq) :
    ‖scaledRademacherNoise (d := d) k ω‖ = ((k : ℝ) + 1)⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have he0 : ‖(WithLp.toLp 2 (Pi.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ (1 : ℝ)) :
      EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  rw [scaledRademacherNoise_def, norm_smul, he0, mul_one, Real.norm_eq_abs, abs_div,
    abs_rademacherCoord, abs_of_pos hk_pos, one_div]

/-- Exact second moment `\mathbb{E}[\|scaledRademacherNoise_k\|^2] = ((k + 1)^2)^{-1}`. -/
theorem integral_norm_scaledRademacherNoise_sq {d : ℕ} [NeZero d] (k : ℕ) :
    ∫ ω, ‖scaledRademacherNoise (d := d) k ω‖ ^ 2 ∂fairCoinSeqMeasure =
      (((k : ℝ) + 1) ^ 2)⁻¹ := by
  simp_rw [norm_scaledRademacherNoise, inv_pow]; simp

private lemma sum_telescoping_inv_le_one :
    ∀ T : ℕ, ∑ k ∈ Finset.Icc 1 T, ((k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹) ≤ 1
  | 0 => by simp
  | T + 1 => by
    suffices h_eq : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 (m + 1), ((k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹) =
        1 - ((m + 1 : ℕ) + (1 : ℝ))⁻¹ by
      rw [h_eq T]; linarith [show (0 : ℝ) ≤ ((T + 1 : ℕ) + (1 : ℝ))⁻¹ by positivity]
    intro m; induction m with
    | zero => norm_num
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, ih]; push_cast; ring

/-- Cumulative variance bound `\sum_{k=1}^T \mathbb{E}[\|scaledRademacherNoise_k\|^2] \le 1` for
every horizon `T : ℕ`. -/
theorem sum_integral_norm_scaledRademacherNoise_sq_le_one {d : ℕ} [NeZero d] (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T,
        ∫ ω, ‖scaledRademacherNoise (d := d) k ω‖ ^ 2 ∂fairCoinSeqMeasure ≤ 1 := by
  simp_rw [integral_norm_scaledRademacherNoise_sq]
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_telescoping_inv_le_one T)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle : (((k : ℝ) + 1) ^ 2)⁻¹ ≤ ((k : ℝ) * ((k : ℝ) + 1))⁻¹ :=
    inv_anti₀ (mul_pos hk_pos hk1_pos) (by nlinarith)
  have htel : ((k : ℝ) * ((k : ℝ) + 1))⁻¹ = (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ := by
    field_simp [hk_pos.ne', hk1_pos.ne']; ring
  linarith

end FairCoinNoise

end Papers.arxiv_2511_04232
