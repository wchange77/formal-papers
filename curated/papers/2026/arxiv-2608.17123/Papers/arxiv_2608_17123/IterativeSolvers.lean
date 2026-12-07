module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danyh Tolah, Malena I. Español, Misha E.
   Kilmer, "Wavelet-based multilevel framework for $\ell_1$-regularized image deblurring",
   arXiv:2608.17123, https://arxiv.org/abs/2608.17123. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Solvers for $\ell_1$-Regularized Image Deblurring

Formalization under standard Lean axioms of the variational $\ell_1$-regularized image
deblurring problem and the three outer iterative methods studied by Tolah, Español, and Kilmer:
Iteratively Reweighted Least Squares (IRLS), Majorization-Minimization (MM), and Split Bregman.

## Main declarations

- **Vector norms and problem formulation**: `l2NormSq`, `l2Norm` (`l2Norm_eq_euclideanSpace_norm`,
  `l2Norm_add_le`), `l1Norm`, `DeblurringProblem`, `l1Objective`, `genericSubObjective`, and
  guarded relative change `relChange` (`relChange_nonneg`, `relChange_self`,
  `relChange_lt_iff_of_ne_zero`).
- **Iteratively Reweighted Least Squares (IRLS)**: `irlsWeight` (`irlsWeight_eq_inv_sqrt`,
  `irlsWeight_pos`, `irlsWeight_le`, `irlsWeight_sq`), `irlsObjective`, `irls_weighted_norm_sq_eq`,
  `irls_weighted_norm_sq_self_eq_l1`, `irls_weighted_norm_sq_self_bounds`, `irlsStep`,
  `irlsStopCond`, and `irlsRun`.
- **Majorization-Minimization (MM)**: `mmShift` (`mmShift_eq`, `mmShift_mul_nonneg`,
  `abs_mmShift_le`, `abs_sub_mmShift_le`), `mmObjective`, `smoothedL1`, `mmSmoothedObjective`,
  `mmSurrogate` (`mmSurrogate_self`, `mmSurrogate_ge`, `mmSurrogate_eq_iff`), `mmStep_descent`,
  `mmStep_strict_descent`, `mmStep`, `mmParamAt`, `mmRunSchedule`, and `mmRun`.
- **Split Bregman (SB)**: `shrinkScalar`, `shrinkVec` (`shrinkScalar_eq_of_gt`,
  `shrinkScalar_eq_zero_of_abs_le`, `shrinkScalar_eq_of_lt_neg`, `shrinkScalar_neg`,
  `abs_shrinkScalar_sub_le`), `shrinkScalar_prox_identity`, `sbDUpdate_isUniqueMin`,
  `sbXObjective`, `sbDUpdate`, `sbGUpdate`, `sbParamAt`, `sbStep`, `sbRunSchedule`, `sbRunState`,
  `sbRun`, `sbFixedPoint_kkt`, `sbFixedPoint_isMin_constrained`, and `sbFixedPoint_witness`.

## Source correspondence

Formalizes Sections 1 and 2 (`sec:solvers`, `sub:IRLS`, `sub:MM`, `sub:SB`) of
`main.tex` (`arXiv:2608.17123`):

- Section 1 (`eq:l1b`): `DeblurringProblem`, `l1Objective`.
- Section 2 (`eq:generic_sub`): `genericSubObjective`.
- Section 2.1 (`eq:IRLS1`, `eq:stop`, `alg:IRLS`): `irlsWeight`, `irlsObjective`,
  `irls_weighted_norm_sq_eq`, `irls_weighted_norm_sq_self_eq_l1`,
  `irls_weighted_norm_sq_self_bounds`, `relChange`, `irlsStep`, `irlsStopCond`, `irlsRun`.
- Section 2.2 (`eq:MMsolve`, `eq:wreg`, `alg:MML2`): `mmShift`, `mmObjective`, `smoothedL1`,
  `mmSmoothedObjective`, `mmSurrogate`, `mmSurrogate_self`, `mmSurrogate_ge`, `mmSurrogate_eq_iff`,
  `mmStep_descent`, `mmStep`, `mmParamAt`, `mmRun`.
- Section 2.3 (`eq:Breg3`, `alg:SB2`): `shrinkScalar`, `shrinkVec`, `shrinkScalar_prox_identity`,
  `sbDUpdate_isUniqueMin`, `sbXObjective`, `sbDUpdate`, `sbGUpdate`, `sbParamAt`, `sbStep`,
  `sbRunState`, `sbRun`, `sbFixedPoint_isMin_constrained`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17123

open Matrix

/-! ### Vector Norms and Deblurring Problem Formulation -/

section NormsAndProblem

/-- Squared Euclidean norm `‖v‖₂² = v ⬝ᵥ v` on `N → ℝ`. -/
def l2NormSq {N : Type*} [Fintype N] (v : N → ℝ) : ℝ := dotProduct v v

/-- Definitional unfolding of `l2NormSq`. -/
theorem l2NormSq_def {N : Type*} [Fintype N] (v : N → ℝ) : l2NormSq v = dotProduct v v := rfl

/-- Component sum formula `l2NormSq v = ∑ i, v i * v i`. -/
@[grind =]
theorem l2NormSq_apply {N : Type*} [Fintype N] (v : N → ℝ) : l2NormSq v = ∑ i, v i * v i := rfl

/-- Squared Euclidean norm expressed as a sum of squares. -/
theorem l2NormSq_eq_sum_sq {N : Type*} [Fintype N] (v : N → ℝ) :
    l2NormSq v = ∑ i, (v i) ^ 2 := Finset.sum_congr rfl fun i _ => (sq (v i)).symm

/-- Nonnegativity of `l2NormSq`. -/
theorem l2NormSq_nonneg {N : Type*} [Fintype N] (v : N → ℝ) : 0 ≤ l2NormSq v := by
  rw [l2NormSq_eq_sum_sq]; exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)

/-- Definiteness `l2NormSq v = 0 ↔ v = 0`. -/
@[simp, grind =]
theorem l2NormSq_eq_zero_iff {N : Type*} [Fintype N] (v : N → ℝ) : l2NormSq v = 0 ↔ v = 0 := by
  rw [l2NormSq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)]
  simp [funext_iff]

/-- Positivity of `l2NormSq v` for nonzero vectors. -/
theorem l2NormSq_pos_of_ne_zero {N : Type*} [Fintype N] {v : N → ℝ} (hv : v ≠ 0) :
    0 < l2NormSq v :=
  lt_of_le_of_ne (l2NormSq_nonneg v) (Ne.symm ((l2NormSq_eq_zero_iff v).not.mpr hv))

/-- Sign invariance of `l2NormSq`. -/
@[simp, grind =]
theorem l2NormSq_neg {N : Type*} [Fintype N] (v : N → ℝ) : l2NormSq (-v) = l2NormSq v := by
  simp [l2NormSq_apply]

/-- Quadratic scaling of `l2NormSq`. -/
theorem l2NormSq_smul {N : Type*} [Fintype N] (c : ℝ) (v : N → ℝ) :
    l2NormSq (c • v) = c ^ 2 * l2NormSq v := by
  rw [l2NormSq_eq_sum_sq, l2NormSq_eq_sum_sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Polarization expansion of `l2NormSq (u + v)`. -/
theorem l2NormSq_add {N : Type*} [Fintype N] (u v : N → ℝ) :
    l2NormSq (u + v) = l2NormSq u + 2 * dotProduct u v + l2NormSq v := by
  simp only [l2NormSq_apply, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Polarization expansion of `l2NormSq (u - v)`. -/
theorem l2NormSq_sub {N : Type*} [Fintype N] (u v : N → ℝ) :
    l2NormSq (u - v) = l2NormSq u - 2 * dotProduct u v + l2NormSq v := by
  simp only [l2NormSq_apply, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Euclidean norm `‖v‖₂ = √(l2NormSq v)` on `N → ℝ`. -/
noncomputable def l2Norm {N : Type*} [Fintype N] (v : N → ℝ) : ℝ := Real.sqrt (l2NormSq v)

/-- Definitional unfolding of `l2Norm`. -/
theorem l2Norm_def {N : Type*} [Fintype N] (v : N → ℝ) :
    l2Norm v = Real.sqrt (l2NormSq v) := rfl

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg {N : Type*} [Fintype N] (v : N → ℝ) : 0 ≤ l2Norm v := Real.sqrt_nonneg _

/-- Squaring `l2Norm` recovers `l2NormSq`. -/
@[simp, grind =]
theorem l2Norm_sq {N : Type*} [Fintype N] (v : N → ℝ) :
    (l2Norm v) ^ 2 = l2NormSq v := Real.sq_sqrt (l2NormSq_nonneg v)

/-- Definiteness `l2Norm v = 0 ↔ v = 0`. -/
@[simp, grind =]
theorem l2Norm_eq_zero_iff {N : Type*} [Fintype N] (v : N → ℝ) : l2Norm v = 0 ↔ v = 0 := by
  rw [l2Norm_def, Real.sqrt_eq_zero (l2NormSq_nonneg v), l2NormSq_eq_zero_iff]

/-- Positivity of `l2Norm v` for nonzero vectors. -/
theorem l2Norm_pos_of_ne_zero {N : Type*} [Fintype N] {v : N → ℝ} (hv : v ≠ 0) :
    0 < l2Norm v := Real.sqrt_pos.mpr (l2NormSq_pos_of_ne_zero hv)

/-- Sign invariance of `l2Norm`. -/
@[simp, grind =]
theorem l2Norm_neg {N : Type*} [Fintype N] (v : N → ℝ) : l2Norm (-v) = l2Norm v := by
  rw [l2Norm_def, l2NormSq_neg, l2Norm_def]

/-- Symmetry `l2Norm (u - v) = l2Norm (v - u)`. -/
theorem l2Norm_sub_comm {N : Type*} [Fintype N] (u v : N → ℝ) :
    l2Norm (u - v) = l2Norm (v - u) := by rw [← neg_sub v u, l2Norm_neg]

/-- Isometric bridge between `l2Norm` on `N → ℝ` and the Mathlib `EuclideanSpace ℝ N` norm. -/
theorem l2Norm_eq_euclideanSpace_norm {N : Type*} [Fintype N] (v : N → ℝ) :
    l2Norm v = ‖WithLp.toLp 2 v‖ := by
  rw [l2Norm_def, l2NormSq_eq_sum_sq, EuclideanSpace.norm_eq]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  change (v i) ^ 2 = ‖v i‖ ^ 2; rw [Real.norm_eq_abs, sq_abs]

/-- Norm of `x : EuclideanSpace ℝ N` expressed via `l2Norm`. -/
theorem euclideanSpace_norm_eq_l2Norm {N : Type*} [Fintype N] (x : EuclideanSpace ℝ N) :
    ‖x‖ = l2Norm (WithLp.ofLp x) := (l2Norm_eq_euclideanSpace_norm (WithLp.ofLp x)).symm

/-- Triangle inequality for `l2Norm`. -/
theorem l2Norm_add_le {N : Type*} [Fintype N] (u v : N → ℝ) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  rw [l2Norm_eq_euclideanSpace_norm, l2Norm_eq_euclideanSpace_norm, l2Norm_eq_euclideanSpace_norm]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Component-wise $\ell_1$ norm `‖v‖₁ = ∑ i, |v i|` on `N → ℝ`. -/
def l1Norm {N : Type*} [Fintype N] (v : N → ℝ) : ℝ := ∑ i, |v i|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {N : Type*} [Fintype N] (v : N → ℝ) : l1Norm v = ∑ i, |v i| := rfl

/-- Component sum formula for `l1Norm`. -/
@[grind =]
theorem l1Norm_apply {N : Type*} [Fintype N] (v : N → ℝ) : l1Norm v = ∑ i, |v i| := rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {N : Type*} [Fintype N] (v : N → ℝ) : 0 ≤ l1Norm v :=
  Finset.sum_nonneg fun i _ => abs_nonneg (v i)

/-- Definiteness `l1Norm v = 0 ↔ v = 0`. -/
@[simp, grind =]
theorem l1Norm_eq_zero_iff {N : Type*} [Fintype N] (v : N → ℝ) : l1Norm v = 0 ↔ v = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (v i)]
  simp [funext_iff]

/-- Sign invariance of `l1Norm`. -/
@[simp, grind =]
theorem l1Norm_neg {N : Type*} [Fintype N] (v : N → ℝ) : l1Norm (-v) = l1Norm v := by
  simp [l1Norm_apply]

/-- Absolute homogeneity of `l1Norm`. -/
theorem l1Norm_smul {N : Type*} [Fintype N] (c : ℝ) (v : N → ℝ) :
    l1Norm (c • v) = |c| * l1Norm v := by
  rw [l1Norm_apply, l1Norm_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, abs_mul]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {N : Type*} [Fintype N] (u v : N → ℝ) :
    l1Norm (u + v) ≤ l1Norm u + l1Norm v := by
  rw [l1Norm_apply, l1Norm_apply, l1Norm_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le (u i) (v i)

/-- Discrete $\ell_1$-regularized image deblurring problem `min_x ‖A x - b‖₂² + μ ‖L x‖₁`. -/
@[ext]
structure DeblurringProblem (M N K : Type*) where
  /-- Forward blurring matrix `A`. -/
  A : Matrix M N ℝ
  /-- Observed blurred and noisy data vector `b`. -/
  b : M → ℝ
  /-- Regularization operator `L`. -/
  L : Matrix K N ℝ
  /-- Regularization parameter `μ`. -/
  μ : ℝ

/-- Variational $\ell_1$-regularized objective `‖A x - b‖₂² + μ ‖L x‖₁`. -/
def l1Objective {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (prob : DeblurringProblem M N K) (x : N → ℝ) : ℝ :=
  l2NormSq (prob.A *ᵥ x - prob.b) + prob.μ * l1Norm (prob.L *ᵥ x)

/-- Definitional unfolding of `l1Objective`. -/
theorem l1Objective_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (prob : DeblurringProblem M N K) (x : N → ℝ) :
    l1Objective prob x = l2NormSq (prob.A *ᵥ x - prob.b) + prob.μ * l1Norm (prob.L *ᵥ x) := rfl

/-- Evaluation formula for `l1Objective`. -/
@[simp, grind =]
theorem l1Objective_apply {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (prob : DeblurringProblem M N K) (x : N → ℝ) :
    l1Objective prob x = l2NormSq (prob.A *ᵥ x - prob.b) + prob.μ * l1Norm (prob.L *ᵥ x) := rfl

/-- Generic $\ell_2$-regularized least-squares subproblem objective
`‖A x - b‖₂² + γ ‖D x - c‖₂²` shared by IRLS, MM, and SB. -/
def genericSubObjective {M N P : Type*} [Fintype M] [Fintype N] [Fintype P]
    (A : Matrix M N ℝ) (b : M → ℝ) (γ : ℝ) (D : Matrix P N ℝ) (c : P → ℝ) (x : N → ℝ) : ℝ :=
  l2NormSq (A *ᵥ x - b) + γ * l2NormSq (D *ᵥ x - c)

/-- Definitional unfolding of `genericSubObjective`. -/
theorem genericSubObjective_def {M N P : Type*} [Fintype M] [Fintype N] [Fintype P]
    (A : Matrix M N ℝ) (b : M → ℝ) (γ : ℝ) (D : Matrix P N ℝ) (c : P → ℝ) (x : N → ℝ) :
    genericSubObjective A b γ D c x = l2NormSq (A *ᵥ x - b) + γ * l2NormSq (D *ᵥ x - c) := rfl

/-- Evaluation formula for `genericSubObjective`. -/
@[simp, grind =]
theorem genericSubObjective_apply {M N P : Type*} [Fintype M] [Fintype N] [Fintype P]
    (A : Matrix M N ℝ) (b : M → ℝ) (γ : ℝ) (D : Matrix P N ℝ) (c : P → ℝ) (x : N → ℝ) :
    genericSubObjective A b γ D c x = l2NormSq (A *ᵥ x - b) + γ * l2NormSq (D *ᵥ x - c) := rfl

/-- Relative change `RC(xNew) = ‖xNew - xOld‖₂ / ‖xOld‖₂` between consecutive iterates. -/
noncomputable def relChange {N : Type*} [Fintype N] (xNew xOld : N → ℝ) : ℝ :=
  l2Norm (xNew - xOld) / l2Norm xOld

/-- Definitional unfolding of `relChange`. -/
theorem relChange_def {N : Type*} [Fintype N] (xNew xOld : N → ℝ) :
    relChange xNew xOld = l2Norm (xNew - xOld) / l2Norm xOld := rfl

/-- Evaluation formula for `relChange`. -/
@[grind =]
theorem relChange_apply {N : Type*} [Fintype N] (xNew xOld : N → ℝ) :
    relChange xNew xOld = l2Norm (xNew - xOld) / l2Norm xOld := rfl

/-- Nonnegativity of `relChange`. -/
theorem relChange_nonneg {N : Type*} [Fintype N] (xNew xOld : N → ℝ) :
    0 ≤ relChange xNew xOld := div_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)

/-- Relative change of an iterate with itself is zero. -/
@[simp, grind =]
theorem relChange_self {N : Type*} [Fintype N] (x : N → ℝ) : relChange x x = 0 := by
  rw [relChange_apply, sub_self, (l2Norm_eq_zero_iff (0 : N → ℝ)).mpr rfl, zero_div]

/-- Guarded stopping-threshold equivalence for `relChange` when `xOld ≠ 0`. -/
theorem relChange_lt_iff_of_ne_zero {N : Type*} [Fintype N] {xNew xOld : N → ℝ}
    (hx : xOld ≠ 0) (tol : ℝ) :
    relChange xNew xOld < tol ↔ l2Norm (xNew - xOld) < tol * l2Norm xOld :=
  div_lt_iff₀ (l2Norm_pos_of_ne_zero hx)

/-- Guarded zero-change equivalence `relChange xNew xOld = 0 ↔ xNew = xOld` when `xOld ≠ 0`. -/
theorem relChange_eq_zero_iff_of_ne_zero {N : Type*} [Fintype N] {xNew xOld : N → ℝ}
    (hx : xOld ≠ 0) : relChange xNew xOld = 0 ↔ xNew = xOld := by
  rw [relChange_apply, div_eq_zero_iff, l2Norm_eq_zero_iff, sub_eq_zero,
    or_iff_left (l2Norm_pos_of_ne_zero hx).ne']

end NormsAndProblem

/-! ### Section 2.1: Iteratively Reweighted Least Squares (IRLS) -/

section IRLS

/-- Component-wise IRLS weight `w_i = (max |u_i| ε) ^ (-1/2)` with stabilization `ε > 0`. -/
noncomputable def irlsWeight {K : Type*} (ε : ℝ) (u : K → ℝ) (i : K) : ℝ :=
  (max |u i| ε) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `irlsWeight`. -/
theorem irlsWeight_def {K : Type*} (ε : ℝ) (u : K → ℝ) (i : K) :
    irlsWeight ε u i = (max |u i| ε) ^ (-(1 / 2 : ℝ)) := rfl

/-- Inverse-square-root expression for `irlsWeight` when `0 < ε`. -/
theorem irlsWeight_eq_inv_sqrt {K : Type*} {ε : ℝ} (hε : 0 < ε) (u : K → ℝ) (i : K) :
    irlsWeight ε u i = (Real.sqrt (max |u i| ε))⁻¹ := by
  have hm : 0 ≤ max |u i| ε := le_trans hε.le (le_max_right _ _)
  rw [irlsWeight_def, Real.rpow_neg hm, ← Real.sqrt_eq_rpow]

/-- Strict positivity of `irlsWeight` when `0 < ε`. -/
theorem irlsWeight_pos {K : Type*} {ε : ℝ} (hε : 0 < ε) (u : K → ℝ) (i : K) :
    0 < irlsWeight ε u i := by
  rw [irlsWeight_eq_inv_sqrt hε]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le hε (le_max_right _ _)))

/-- Upper bound `irlsWeight ε u i ≤ ε ^ (-1/2)` when `0 < ε`. -/
theorem irlsWeight_le {K : Type*} {ε : ℝ} (hε : 0 < ε) (u : K → ℝ) (i : K) :
    irlsWeight ε u i ≤ ε ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_le_rpow_of_nonpos hε (le_max_right _ _) (by norm_num)

/-- Squared IRLS weight `(w_i)^2 = (max |u_i| ε)⁻¹` when `0 < ε`. -/
theorem irlsWeight_sq {K : Type*} {ε : ℝ} (hε : 0 < ε) (u : K → ℝ) (i : K) :
    (irlsWeight ε u i) ^ 2 = (max |u i| ε)⁻¹ := by
  rw [irlsWeight_eq_inv_sqrt hε, inv_pow, Real.sq_sqrt (le_trans hε.le (le_max_right _ _))]

/-- IRLS weighted least-squares subproblem objective `‖A x - b‖₂² + μ ‖diag(w(xCurr)) L x‖₂²`. -/
noncomputable def irlsObjective {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq K] (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ)
    (μ ε : ℝ) (xCurr x : N → ℝ) : ℝ :=
  l2NormSq (A *ᵥ x - b) + μ * l2NormSq ((Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) *ᵥ x)

/-- Definitional unfolding of `irlsObjective`. -/
theorem irlsObjective_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr x : N → ℝ) :
    irlsObjective A b L μ ε xCurr x = l2NormSq (A *ᵥ x - b) +
      μ * l2NormSq ((Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) *ᵥ x) := rfl

/-- Evaluation formula for `irlsObjective`. -/
@[simp, grind =]
theorem irlsObjective_apply {M N K : Type*} [Fintype M] [Fintype N] [Fintype K] [DecidableEq K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr x : N → ℝ) :
    irlsObjective A b L μ ε xCurr x = l2NormSq (A *ᵥ x - b) +
      μ * l2NormSq ((Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) *ᵥ x) := rfl

/-- Identification of `irlsObjective` with `genericSubObjective`. -/
theorem irlsObjective_eq_genericSubObjective {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq K] (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ)
    (μ ε : ℝ) (xCurr x : N → ℝ) :
    irlsObjective A b L μ ε xCurr x =
      genericSubObjective A b μ (Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) 0 x := by
  simp [irlsObjective_apply, genericSubObjective_apply]

/-- Weighted regularization norm identity
`‖diag(w(xCurr)) L x‖₂² = ∑ i, |(L x)_i|² / max{|(L xCurr)_i|, ε}` for `0 < ε`. -/
theorem irls_weighted_norm_sq_eq {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (L : Matrix K N ℝ) {ε : ℝ} (hε : 0 < ε) (xCurr x : N → ℝ) :
    l2NormSq ((Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) *ᵥ x) =
      ∑ i, |(L *ᵥ x) i| ^ 2 / max |(L *ᵥ xCurr) i| ε := by
  rw [l2NormSq_eq_sum_sq]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, mul_pow, irlsWeight_sq hε, sq_abs,
    inv_mul_eq_div]

/-- Exact equality `‖diag(w(x)) L x‖₂² = ‖L x‖₁` when `ε ≤ |(L x)_i|` for all `i`. -/
theorem irls_weighted_norm_sq_self_eq_l1 {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (L : Matrix K N ℝ) {ε : ℝ} (hε : 0 < ε) (x : N → ℝ) (hdom : ∀ i, ε ≤ |(L *ᵥ x) i|) :
    l2NormSq ((Matrix.diagonal (irlsWeight ε (L *ᵥ x)) * L) *ᵥ x) = l1Norm (L *ᵥ x) := by
  rw [irls_weighted_norm_sq_eq L hε x x, l1Norm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 0 < |(L *ᵥ x) i| := lt_of_lt_of_le hε (hdom i)
  rw [max_eq_left (hdom i), sq, mul_div_cancel_right₀ _ hi.ne']

/-- Global sandwich bounds `‖L x‖₁ - |K| ε ≤ ‖diag(w(x)) L x‖₂² ≤ ‖L x‖₁` for `0 < ε`. -/
theorem irls_weighted_norm_sq_self_bounds {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (L : Matrix K N ℝ) {ε : ℝ} (hε : 0 < ε) (x : N → ℝ) :
    l1Norm (L *ᵥ x) - (Fintype.card K : ℝ) * ε ≤
      l2NormSq ((Matrix.diagonal (irlsWeight ε (L *ᵥ x)) * L) *ᵥ x) ∧
    l2NormSq ((Matrix.diagonal (irlsWeight ε (L *ᵥ x)) * L) *ᵥ x) ≤ l1Norm (L *ᵥ x) := by
  rw [irls_weighted_norm_sq_eq L hε x x, l1Norm_apply]
  constructor
  · have hsum : ∑ i : K, (|(L *ᵥ x) i| - ε) ≤ ∑ i : K, |(L *ᵥ x) i| ^ 2 / max |(L *ᵥ x) i| ε := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hle : ε ≤ |(L *ᵥ x) i|
      · have hi : 0 < |(L *ᵥ x) i| := lt_of_lt_of_le hε hle
        rw [max_eq_left hle, sq, mul_div_cancel_right₀ _ hi.ne']; linarith
      · have hlt : |(L *ᵥ x) i| < ε := lt_of_not_ge hle
        rw [max_eq_right hlt.le]
        have h1 : |(L *ᵥ x) i| - ε ≤ 0 := by linarith
        have h2 : 0 ≤ |(L *ᵥ x) i| ^ 2 / ε := by positivity
        linarith
    have hcard : ∑ _i : K, ε = (Fintype.card K : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, hcard] at hsum; exact hsum
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases hle : ε ≤ |(L *ᵥ x) i|
    · have hi : 0 < |(L *ᵥ x) i| := lt_of_lt_of_le hε hle
      rw [max_eq_left hle, sq, mul_div_cancel_right₀ _ hi.ne']
    · have hlt : |(L *ᵥ x) i| < ε := lt_of_not_ge hle
      rw [max_eq_right hlt.le]
      have hnum : |(L *ᵥ x) i| ^ 2 ≤ ε * |(L *ᵥ x) i| := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
      calc |(L *ᵥ x) i| ^ 2 / ε ≤ (ε * |(L *ᵥ x) i|) / ε := div_le_div_of_nonneg_right hnum hε.le
        _ = |(L *ᵥ x) i| := mul_div_cancel_left₀ _ hε.ne'

/-- Objective sandwich bounds comparing `irlsObjective A b L μ ε x x` and
`l1Objective ⟨A, b, L, μ⟩ x` for `0 ≤ μ` and `0 < ε`. -/
theorem irlsObjective_self_bounds {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq K] (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ)
    {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε) (x : N → ℝ) :
    l1Objective ⟨A, b, L, μ⟩ x - μ * (Fintype.card K : ℝ) * ε ≤ irlsObjective A b L μ ε x x ∧
      irlsObjective A b L μ ε x x ≤ l1Objective ⟨A, b, L, μ⟩ x := by
  obtain ⟨hlo, hhi⟩ := irls_weighted_norm_sq_self_bounds L hε x
  simp only [irlsObjective_apply, l1Objective_apply]; constructor <;> nlinarith

/-- Single outer IRLS step solving the weighted subproblem with regularization parameter `μk`. -/
noncomputable def irlsStep {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (L : Matrix K N ℝ) (ε μk : ℝ) (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ))
    (xCurr : N → ℝ) : N → ℝ :=
  subSolver μk (Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) 0

/-- Definitional unfolding of `irlsStep`. -/
theorem irlsStep_def {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (L : Matrix K N ℝ) (ε μk : ℝ) (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ))
    (xCurr : N → ℝ) :
    irlsStep L ε μk subSolver xCurr =
      subSolver μk (Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) 0 := rfl

/-- Evaluation formula for `irlsStep`. -/
@[simp, grind =]
theorem irlsStep_apply {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (L : Matrix K N ℝ) (ε μk : ℝ) (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ))
    (xCurr : N → ℝ) :
    irlsStep L ε μk subSolver xCurr =
      subSolver μk (Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) 0 := rfl

/-- Optimality transfer from `subSolver` to `irlsObjective`. -/
theorem irlsStep_isMin_of_subSolver_isMin {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    [DecidableEq K] (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (ε μk : ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ))
    (hMin : ∀ (γ : ℝ) (D : Matrix K N ℝ) (c : K → ℝ) (y : N → ℝ),
      genericSubObjective A b γ D c (subSolver γ D c) ≤ genericSubObjective A b γ D c y)
    (xCurr y : N → ℝ) :
    irlsObjective A b L μk ε xCurr (irlsStep L ε μk subSolver xCurr) ≤
      irlsObjective A b L μk ε xCurr y := by
  rw [irlsObjective_eq_genericSubObjective, irlsObjective_eq_genericSubObjective, irlsStep_apply]
  exact hMin μk (Matrix.diagonal (irlsWeight ε (L *ᵥ xCurr)) * L) 0 y

/-- Stopping condition `RC(xNext) < tol ∨ k = kMax` for the iterative solvers. -/
noncomputable def irlsStopCond {N : Type*} [Fintype N]
    (xNext xCurr : N → ℝ) (tol : ℝ) (k kMax : ℕ) : Prop :=
  relChange xNext xCurr < tol ∨ k = kMax

/-- Definitional unfolding of `irlsStopCond`. -/
theorem irlsStopCond_def {N : Type*} [Fintype N]
    (xNext xCurr : N → ℝ) (tol : ℝ) (k kMax : ℕ) :
    irlsStopCond xNext xCurr tol k kMax = (relChange xNext xCurr < tol ∨ k = kMax) := rfl

/-- Logical characterization of `irlsStopCond`. -/
@[simp, grind =]
theorem irlsStopCond_iff {N : Type*} [Fintype N]
    (xNext xCurr : N → ℝ) (tol : ℝ) (k kMax : ℕ) :
    irlsStopCond xNext xCurr tol k kMax ↔ relChange xNext xCurr < tol ∨ k = kMax := Iff.rfl

/-- Finite-horizon IRLS execution starting from `x0` up to outer iteration `kMax`. -/
noncomputable def irlsRun {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (L : Matrix K N ℝ) (ε tol : ℝ) (μSelector : ℕ → (N → ℝ) → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) : ℕ → (N → ℝ)
  | 0 => irlsStep L ε (μSelector 0 x0) subSolver x0
  | kMax + 1 =>
    let x1 := irlsStep L ε (μSelector 0 x0) subSolver x0
    if relChange x1 x0 < tol then x1
    else irlsRun L ε tol (fun k => μSelector (k + 1)) subSolver x1 kMax

/-- Value of `irlsRun` at `kMax = 0`. -/
@[grind =]
theorem irlsRun_zero {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (L : Matrix K N ℝ) (ε tol : ℝ) (μSelector : ℕ → (N → ℝ) → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) :
    irlsRun L ε tol μSelector subSolver x0 0 = irlsStep L ε (μSelector 0 x0) subSolver x0 := rfl

/-- Early termination of `irlsRun` after step `0` when `RC(x^(1)) < tol`. -/
theorem irlsRun_eq_step_zero_of_lt {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (L : Matrix K N ℝ) (ε tol : ℝ) (μSelector : ℕ → (N → ℝ) → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) (kMax : ℕ)
    (hlt : relChange (irlsStep L ε (μSelector 0 x0) subSolver x0) x0 < tol) :
    irlsRun L ε tol μSelector subSolver x0 kMax = irlsStep L ε (μSelector 0 x0) subSolver x0 := by
  cases kMax with
  | zero => rfl
  | succ rem => simp only [irlsRun]; exact ite_eq_left hlt

/-- Fixed-point invariance of `irlsRun`. -/
theorem irlsRun_fixedPoint {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (L : Matrix K N ℝ) (ε tol : ℝ) (μSelector : ℕ → (N → ℝ) → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (xStar : N → ℝ) (kMax : ℕ)
    (hfix : ∀ k, irlsStep L ε (μSelector k xStar) subSolver xStar = xStar) :
    irlsRun L ε tol μSelector subSolver xStar kMax = xStar := by
  induction kMax generalizing μSelector with
  | zero => exact hfix 0
  | succ k ih =>
    simp only [irlsRun, hfix 0]; split_ifs
    · rfl
    · exact ih (fun j => μSelector (j + 1)) (fun j => hfix (j + 1))

end IRLS

/-! ### Section 2.2: Majorization-Minimization (MM) -/

section MajorizationMinimization

/-- Component-wise MM shift `w_i = u_i (1 - (ε² / (u_i² + ε²)) ^ (1/2))`. -/
noncomputable def mmShift {K : Type*} (ε : ℝ) (u : K → ℝ) (i : K) : ℝ :=
  u i * (1 - (ε ^ 2 / ((u i) ^ 2 + ε ^ 2)) ^ (1 / 2 : ℝ))

/-- Definitional unfolding of `mmShift`. -/
theorem mmShift_def {K : Type*} (ε : ℝ) (u : K → ℝ) (i : K) :
    mmShift ε u i = u i * (1 - (ε ^ 2 / ((u i) ^ 2 + ε ^ 2)) ^ (1 / 2 : ℝ)) := rfl

/-- Square-root formula for `mmShift` when `0 < ε`. -/
theorem mmShift_eq {K : Type*} {ε : ℝ} (hε : 0 < ε) (u : K → ℝ) (i : K) :
    mmShift ε u i = u i * (1 - ε / Real.sqrt ((u i) ^ 2 + ε ^ 2)) := by
  rw [mmShift_def, ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg ε), Real.sqrt_sq hε.le]

/-- Difference formula `mmShift ε u i = u i - ε * u i / √((u i)² + ε²)` when `0 < ε`. -/
theorem mmShift_eq_sub {K : Type*} {ε : ℝ} (hε : 0 < ε) (u : K → ℝ) (i : K) :
    mmShift ε u i = u i - ε * u i / Real.sqrt ((u i) ^ 2 + ε ^ 2) := by
  rw [mmShift_eq hε]; ring

/-- Sign consistency `0 ≤ u_i * mmShift ε u_i` when `0 < ε`. -/
theorem mmShift_mul_nonneg {K : Type*} {ε : ℝ} (hε : 0 < ε) (u : K → ℝ) (i : K) :
    0 ≤ u i * mmShift ε u i := by
  rw [mmShift_eq hε]
  have hs_pos : 0 < Real.sqrt ((u i) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_ge : ε ≤ Real.sqrt ((u i) ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (u i)])
  have h1 : 0 ≤ 1 - ε / Real.sqrt ((u i) ^ 2 + ε ^ 2) :=
    sub_nonneg.mpr ((div_le_one hs_pos).mpr hs_ge)
  calc 0 ≤ (u i) ^ 2 * (1 - ε / Real.sqrt ((u i) ^ 2 + ε ^ 2)) := mul_nonneg (sq_nonneg _) h1
    _ = u i * (u i * (1 - ε / Real.sqrt ((u i) ^ 2 + ε ^ 2))) := by ring

/-- Shrinkage bound `|mmShift ε u_i| ≤ |u_i|` when `0 < ε`. -/
theorem abs_mmShift_le {K : Type*} {ε : ℝ} (hε : 0 < ε) (u : K → ℝ) (i : K) :
    |mmShift ε u i| ≤ |u i| := by
  rw [mmShift_eq hε, abs_mul]
  have hs_pos : 0 < Real.sqrt ((u i) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_ge : ε ≤ Real.sqrt ((u i) ^ 2 + ε ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (u i)])
  have hratio_pos : 0 < ε / Real.sqrt ((u i) ^ 2 + ε ^ 2) := div_pos hε hs_pos
  have hratio_le : ε / Real.sqrt ((u i) ^ 2 + ε ^ 2) ≤ 1 := (div_le_one hs_pos).mpr hs_ge
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Proximity bound `|u_i - mmShift ε u_i| ≤ ε` when `0 < ε`. -/
theorem abs_sub_mmShift_le {K : Type*} {ε : ℝ} (hε : 0 < ε) (u : K → ℝ) (i : K) :
    |u i - mmShift ε u i| ≤ ε := by
  rw [mmShift_eq_sub hε, sub_sub_cancel, abs_div, abs_mul, abs_of_pos hε]
  have hs_pos : 0 < Real.sqrt ((u i) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hu_le : |u i| ≤ Real.sqrt ((u i) ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  rw [abs_of_pos hs_pos, mul_div_assoc]
  exact mul_le_of_le_one_right hε.le ((div_le_one hs_pos).mpr hu_le)

/-- MM quadratic subproblem objective `‖A x - b‖₂² + μ ‖L x - w(xCurr)‖₂²`. -/
noncomputable def mmObjective {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr x : N → ℝ) : ℝ :=
  l2NormSq (A *ᵥ x - b) + μ * l2NormSq (L *ᵥ x - mmShift ε (L *ᵥ xCurr))

/-- Definitional unfolding of `mmObjective`. -/
theorem mmObjective_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr x : N → ℝ) :
    mmObjective A b L μ ε xCurr x =
      l2NormSq (A *ᵥ x - b) + μ * l2NormSq (L *ᵥ x - mmShift ε (L *ᵥ xCurr)) := rfl

/-- Evaluation formula for `mmObjective`. -/
@[simp, grind =]
theorem mmObjective_apply {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr x : N → ℝ) :
    mmObjective A b L μ ε xCurr x =
      l2NormSq (A *ᵥ x - b) + μ * l2NormSq (L *ᵥ x - mmShift ε (L *ᵥ xCurr)) := rfl

/-- Identification of `mmObjective` with `genericSubObjective`. -/
theorem mmObjective_eq_genericSubObjective {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr x : N → ℝ) :
    mmObjective A b L μ ε xCurr x = genericSubObjective A b μ L (mmShift ε (L *ᵥ xCurr)) x := rfl

/-- Smoothed $\ell_1$ penalty `∑ i, ε * √(u_i² + ε²)`. -/
noncomputable def smoothedL1 {K : Type*} [Fintype K] (ε : ℝ) (u : K → ℝ) : ℝ :=
  ∑ i, ε * Real.sqrt ((u i) ^ 2 + ε ^ 2)

/-- Definitional unfolding of `smoothedL1`. -/
theorem smoothedL1_def {K : Type*} [Fintype K] (ε : ℝ) (u : K → ℝ) :
    smoothedL1 ε u = ∑ i, ε * Real.sqrt ((u i) ^ 2 + ε ^ 2) := rfl

/-- Component sum formula for `smoothedL1`. -/
@[simp, grind =]
theorem smoothedL1_apply {K : Type*} [Fintype K] (ε : ℝ) (u : K → ℝ) :
    smoothedL1 ε u = ∑ i, ε * Real.sqrt ((u i) ^ 2 + ε ^ 2) := rfl

/-- Nonnegativity of `smoothedL1` when `0 ≤ ε`. -/
theorem smoothedL1_nonneg {K : Type*} [Fintype K] {ε : ℝ} (hε : 0 ≤ ε) (u : K → ℝ) :
    0 ≤ smoothedL1 ε u := Finset.sum_nonneg fun _i _ => mul_nonneg hε (Real.sqrt_nonneg _)

/-- Smoothed $\ell_1$ objective `‖A x - b‖₂² + 2 μ · smoothedL1 ε (L x)` majorized by MM. -/
noncomputable def mmSmoothedObjective {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (x : N → ℝ) : ℝ :=
  l2NormSq (A *ᵥ x - b) + 2 * μ * smoothedL1 ε (L *ᵥ x)

/-- Definitional unfolding of `mmSmoothedObjective`. -/
theorem mmSmoothedObjective_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (x : N → ℝ) :
    mmSmoothedObjective A b L μ ε x = l2NormSq (A *ᵥ x - b) + 2 * μ * smoothedL1 ε (L *ᵥ x) := rfl

/-- Evaluation formula for `mmSmoothedObjective`. -/
@[simp, grind =]
theorem mmSmoothedObjective_apply {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (x : N → ℝ) :
    mmSmoothedObjective A b L μ ε x = l2NormSq (A *ᵥ x - b) + 2 * μ * smoothedL1 ε (L *ᵥ x) := rfl

/-- Fixed-Hessian quadratic surrogate majorizing `mmSmoothedObjective` at `xCurr`. -/
noncomputable def mmSurrogate {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr x : N → ℝ) : ℝ :=
  mmObjective A b L μ ε xCurr x + 2 * μ * smoothedL1 ε (L *ᵥ xCurr) -
    μ * l2NormSq (L *ᵥ xCurr - mmShift ε (L *ᵥ xCurr))

/-- Definitional unfolding of `mmSurrogate`. -/
theorem mmSurrogate_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr x : N → ℝ) :
    mmSurrogate A b L μ ε xCurr x = mmObjective A b L μ ε xCurr x +
      2 * μ * smoothedL1 ε (L *ᵥ xCurr) - μ * l2NormSq (L *ᵥ xCurr - mmShift ε (L *ᵥ xCurr)) := rfl

/-- Evaluation formula for `mmSurrogate`. -/
@[grind =]
theorem mmSurrogate_apply {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr x : N → ℝ) :
    mmSurrogate A b L μ ε xCurr x = mmObjective A b L μ ε xCurr x +
      2 * μ * smoothedL1 ε (L *ᵥ xCurr) - μ * l2NormSq (L *ᵥ xCurr - mmShift ε (L *ᵥ xCurr)) := rfl

/-- Exact tangency of `mmSurrogate` at `x = xCurr`. -/
@[simp, grind =]
theorem mmSurrogate_self {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr : N → ℝ) :
    mmSurrogate A b L μ ε xCurr xCurr = mmSmoothedObjective A b L μ ε xCurr := by
  simp only [mmSurrogate_apply, mmObjective_apply, mmSmoothedObjective_apply]; ring

private lemma mm_scalar_majorant {ε : ℝ} (hε : 0 < ε) (u u0 : ℝ) :
    let w0 := u0 * (1 - ε / Real.sqrt (u0 ^ 2 + ε ^ 2))
    let s := Real.sqrt (u ^ 2 + ε ^ 2); let s0 := Real.sqrt (u0 ^ 2 + ε ^ 2)
    (u - w0) ^ 2 - (u0 - w0) ^ 2 - 2 * ε * (s - s0) =
      (s - s0) ^ 2 + 2 * (s0 - ε) / s0 * (s * s0 - (u * u0 + ε ^ 2)) := by
  intro w0 s s0
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = u ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hs0_sq : s0 ^ 2 = u0 ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hw0 : w0 = u0 * (s0 - ε) / s0 := by dsimp [w0, s0]; field_simp [hs0_pos.ne']
  rw [hw0]; field_simp [hs0_pos.ne']
  linear_combination -s0 ^ 2 * hs_sq - (s0 ^ 2 - 2 * ε * s0) * hs0_sq

private lemma mm_cs_bound (ε u u0 : ℝ) :
    u * u0 + ε ^ 2 ≤ Real.sqrt (u ^ 2 + ε ^ 2) * Real.sqrt (u0 ^ 2 + ε ^ 2) := by
  have hcs_sq : (u * u0 + ε ^ 2) ^ 2 ≤
      (Real.sqrt (u ^ 2 + ε ^ 2) * Real.sqrt (u0 ^ 2 + ε ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (u - u0), sq_nonneg ε]
  exact (abs_le_of_sq_le_sq' hcs_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2

private lemma mm_scalar_majorant_nonneg {ε : ℝ} (hε : 0 < ε) (u u0 : ℝ) :
    let w0 := u0 * (1 - ε / Real.sqrt (u0 ^ 2 + ε ^ 2))
    0 ≤ (u - w0) ^ 2 - (u0 - w0) ^ 2 -
      2 * ε * (Real.sqrt (u ^ 2 + ε ^ 2) - Real.sqrt (u0 ^ 2 + ε ^ 2)) := by
  intro w0; set s := Real.sqrt (u ^ 2 + ε ^ 2); set s0 := Real.sqrt (u0 ^ 2 + ε ^ 2)
  rw [mm_scalar_majorant hε u u0]
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
  have hs0_ge : ε ≤ s0 := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg u0])
  have hcs : u * u0 + ε ^ 2 ≤ s * s0 := mm_cs_bound ε u u0
  have hterm1 : 0 ≤ (s - s0) ^ 2 := sq_nonneg _
  have hterm2 : 0 ≤ 2 * (s0 - ε) / s0 * (s * s0 - (u * u0 + ε ^ 2)) :=
    mul_nonneg (div_nonneg (by linarith) hs0_pos.le) (by linarith)
  linarith

private lemma mm_scalar_majorant_eq_zero_iff {ε : ℝ} (hε : 0 < ε) (u u0 : ℝ) :
    let w0 := u0 * (1 - ε / Real.sqrt (u0 ^ 2 + ε ^ 2))
    (u - w0) ^ 2 - (u0 - w0) ^ 2 -
      2 * ε * (Real.sqrt (u ^ 2 + ε ^ 2) - Real.sqrt (u0 ^ 2 + ε ^ 2)) = 0 ↔ u = u0 := by
  intro w0; refine ⟨fun h => ?_, fun h => by subst h; ring⟩
  set s := Real.sqrt (u ^ 2 + ε ^ 2); set s0 := Real.sqrt (u0 ^ 2 + ε ^ 2)
  rw [mm_scalar_majorant hε u u0] at h
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = u ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hs0_sq : s0 ^ 2 = u0 ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hs0_ge : ε ≤ s0 := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg u0])
  have hcs : u * u0 + ε ^ 2 ≤ s * s0 := mm_cs_bound ε u u0
  have hterm2 : 0 ≤ 2 * (s0 - ε) / s0 * (s * s0 - (u * u0 + ε ^ 2)) :=
    mul_nonneg (div_nonneg (by linarith) hs0_pos.le) (by linarith)
  have hsq0 : (s - s0) ^ 2 = 0 := by nlinarith [sq_nonneg (s - s0)]
  have hss0 : s = s0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hu_sq : u ^ 2 = u0 ^ 2 := by linarith [hs_sq, hs0_sq, congrArg (· ^ 2) hss0]
  rcases eq_or_ne u0 0 with rfl | hu0
  · simpa using hu_sq
  · have hs0_gt : ε < s0 := by
      rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg ε) (by nlinarith [sq_pos_of_ne_zero hu0])
    have hcoeff_pos : 0 < 2 * (s0 - ε) / s0 := div_pos (by linarith) hs0_pos
    have hterm2_zero : 2 * (s0 - ε) / s0 * (s * s0 - (u * u0 + ε ^ 2)) = 0 := by
      nlinarith [sq_nonneg (s - s0)]
    have hcs_eq : s * s0 = u * u0 + ε ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hterm2_zero).resolve_left hcoeff_pos.ne')
    rw [hss0, ← sq, hs0_sq] at hcs_eq
    exact mul_right_cancel₀ hu0 (by linarith [sq u0])

private lemma mmSurrogate_sub_mmSmoothedObjective {M N K : Type*}
    [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (μ ε : ℝ) (xCurr x : N → ℝ) :
    mmSurrogate A b L μ ε xCurr x - mmSmoothedObjective A b L μ ε x =
      μ * ∑ i, (((L *ᵥ x) i - mmShift ε (L *ᵥ xCurr) i) ^ 2 -
        ((L *ᵥ xCurr) i - mmShift ε (L *ᵥ xCurr) i) ^ 2 -
        2 * ε * (Real.sqrt (((L *ᵥ x) i) ^ 2 + ε ^ 2) -
          Real.sqrt (((L *ᵥ xCurr) i) ^ 2 + ε ^ 2))) := by
  simp only [mmSurrogate_apply, mmObjective_apply, mmSmoothedObjective_apply,
    l2NormSq_eq_sum_sq, smoothedL1_apply, Pi.sub_apply]
  have h2 : ∑ i : K, 2 * ε * (Real.sqrt (((L *ᵥ x) i) ^ 2 + ε ^ 2) -
      Real.sqrt (((L *ᵥ xCurr) i) ^ 2 + ε ^ 2)) =
      2 * ((∑ i : K, ε * Real.sqrt (((L *ᵥ x) i) ^ 2 + ε ^ 2)) -
        (∑ i : K, ε * Real.sqrt (((L *ᵥ xCurr) i) ^ 2 + ε ^ 2))) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h2]; ring

/-- Global quadratic majorization `mmSmoothedObjective x ≤ mmSurrogate xCurr x`
for `0 ≤ μ` and `0 < ε`. -/
theorem mmSurrogate_ge {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ)
    {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε) (xCurr x : N → ℝ) :
    mmSmoothedObjective A b L μ ε x ≤ mmSurrogate A b L μ ε xCurr x := by
  have hdiff : 0 ≤ mmSurrogate A b L μ ε xCurr x - mmSmoothedObjective A b L μ ε x := by
    rw [mmSurrogate_sub_mmSmoothedObjective]
    refine mul_nonneg hμ (Finset.sum_nonneg fun i _ => ?_)
    simpa only [mmShift_eq hε] using mm_scalar_majorant_nonneg hε ((L *ᵥ x) i) ((L *ᵥ xCurr) i)
  linarith

/-- Strict tightness: `mmSurrogate xCurr x = mmSmoothedObjective x ↔ L *ᵥ x = L *ᵥ xCurr`
for `0 < μ` and `0 < ε`. -/
theorem mmSurrogate_eq_iff {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (xCurr x : N → ℝ) :
    mmSurrogate A b L μ ε xCurr x = mmSmoothedObjective A b L μ ε x ↔ L *ᵥ x = L *ᵥ xCurr := by
  rw [← sub_eq_zero, mmSurrogate_sub_mmSmoothedObjective, mul_eq_zero, or_iff_right hμ.ne']
  have hnonneg : ∀ i ∈ (Finset.univ : Finset K),
      0 ≤ ((L *ᵥ x) i - mmShift ε (L *ᵥ xCurr) i) ^ 2 -
        ((L *ᵥ xCurr) i - mmShift ε (L *ᵥ xCurr) i) ^ 2 -
        2 * ε * (Real.sqrt (((L *ᵥ x) i) ^ 2 + ε ^ 2) -
          Real.sqrt (((L *ᵥ xCurr) i) ^ 2 + ε ^ 2)) := fun i _ => by
    simpa only [mmShift_eq hε] using mm_scalar_majorant_nonneg hε ((L *ᵥ x) i) ((L *ᵥ xCurr) i)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg, funext_iff]
  refine forall_congr' fun i => ?_
  simp only [Finset.mem_univ, forall_true_left]
  simpa only [mmShift_eq hε] using
    mm_scalar_majorant_eq_zero_iff hε ((L *ᵥ x) i) ((L *ᵥ xCurr) i)

/-- Monotone descent of `mmSmoothedObjective` at any exact minimizer of `mmObjective`. -/
theorem mmStep_descent {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ)
    {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε) (xCurr xNext : N → ℝ)
    (hmin : ∀ y : N → ℝ, mmObjective A b L μ ε xCurr xNext ≤ mmObjective A b L μ ε xCurr y) :
    mmSmoothedObjective A b L μ ε xNext ≤ mmSmoothedObjective A b L μ ε xCurr := by
  have hobj := hmin xCurr
  have hsur : mmSurrogate A b L μ ε xCurr xNext ≤ mmSurrogate A b L μ ε xCurr xCurr := by
    simp only [mmSurrogate_apply]; linarith
  calc mmSmoothedObjective A b L μ ε xNext
      ≤ mmSurrogate A b L μ ε xCurr xNext := mmSurrogate_ge A b L hμ hε xCurr xNext
    _ ≤ mmSurrogate A b L μ ε xCurr xCurr := hsur
    _ = mmSmoothedObjective A b L μ ε xCurr := mmSurrogate_self A b L μ ε xCurr

/-- Strict descent of `mmSmoothedObjective` when `L *ᵥ xNext ≠ L *ᵥ xCurr` and `0 < μ, 0 < ε`. -/
theorem mmStep_strict_descent {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ)
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (xCurr xNext : N → ℝ)
    (hmin : ∀ y : N → ℝ, mmObjective A b L μ ε xCurr xNext ≤ mmObjective A b L μ ε xCurr y)
    (hne : L *ᵥ xNext ≠ L *ᵥ xCurr) :
    mmSmoothedObjective A b L μ ε xNext < mmSmoothedObjective A b L μ ε xCurr := by
  have hlt := lt_of_le_of_ne (mmSurrogate_ge A b L hμ.le hε xCurr xNext)
    (Ne.symm ((mmSurrogate_eq_iff A b L hμ hε xCurr xNext).not.mpr hne))
  have hobj := hmin xCurr
  have hsur : mmSurrogate A b L μ ε xCurr xNext ≤ mmSurrogate A b L μ ε xCurr xCurr := by
    simp only [mmSurrogate_apply]; linarith
  calc mmSmoothedObjective A b L μ ε xNext
      < mmSurrogate A b L μ ε xCurr xNext := hlt
    _ ≤ mmSurrogate A b L μ ε xCurr xCurr := hsur
    _ = mmSmoothedObjective A b L μ ε xCurr := mmSurrogate_self A b L μ ε xCurr

/-- Single outer MM step solving the shifted quadratic subproblem with parameter `μk`. -/
noncomputable def mmStep {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (ε μk : ℝ) (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ))
    (xCurr : N → ℝ) : N → ℝ :=
  subSolver μk L (mmShift ε (L *ᵥ xCurr))

/-- Definitional unfolding of `mmStep`. -/
theorem mmStep_def {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (ε μk : ℝ) (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ))
    (xCurr : N → ℝ) :
    mmStep L ε μk subSolver xCurr = subSolver μk L (mmShift ε (L *ᵥ xCurr)) := rfl

/-- Evaluation formula for `mmStep`. -/
@[simp, grind =]
theorem mmStep_apply {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (ε μk : ℝ) (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ))
    (xCurr : N → ℝ) :
    mmStep L ε μk subSolver xCurr = subSolver μk L (mmShift ε (L *ᵥ xCurr)) := rfl

/-- MM parameter schedule: `gcvEstimate k` for `k ≤ 3`, fixed at `gcvEstimate 3` for `k > 3`. -/
def mmParamAt (gcvEstimate : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ 3 then gcvEstimate k else gcvEstimate 3

/-- Definitional unfolding of `mmParamAt`. -/
theorem mmParamAt_def (gcvEstimate : ℕ → ℝ) (k : ℕ) :
    mmParamAt gcvEstimate k = if k ≤ 3 then gcvEstimate k else gcvEstimate 3 := rfl

/-- Evaluation formula for `mmParamAt`. -/
@[simp, grind =]
theorem mmParamAt_apply (gcvEstimate : ℕ → ℝ) (k : ℕ) :
    mmParamAt gcvEstimate k = if k ≤ 3 then gcvEstimate k else gcvEstimate 3 := rfl

/-- Parameter selection formula for `k ≤ 3` in MM. -/
theorem mmParamAt_of_le (gcvEstimate : ℕ → ℝ) {k : ℕ} (hk : k ≤ 3) :
    mmParamAt gcvEstimate k = gcvEstimate k := ite_eq_left hk

/-- Parameter freeze formula for `3 < k` in MM. -/
theorem mmParamAt_of_gt (gcvEstimate : ℕ → ℝ) {k : ℕ} (hk : 3 < k) :
    mmParamAt gcvEstimate k = gcvEstimate 3 := ite_eq_right (Nat.not_le_of_gt hk)

/-- Schedule-parameterized finite-horizon MM recursion. -/
noncomputable def mmRunSchedule {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (ε tol : ℝ) (paramSeq : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) : ℕ → (N → ℝ)
  | 0 => mmStep L ε (paramSeq 0) subSolver x0
  | kMax + 1 =>
    let x1 := mmStep L ε (paramSeq 0) subSolver x0
    if relChange x1 x0 < tol then x1
    else mmRunSchedule L ε tol (fun k => paramSeq (k + 1)) subSolver x1 kMax

/-- Finite-horizon MM execution starting from `x0` up to outer iteration `kMax`. -/
noncomputable def mmRun {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (ε tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) (kMax : ℕ) : N → ℝ :=
  mmRunSchedule L ε tol (mmParamAt gcvEstimate) subSolver x0 kMax

/-- Definitional unfolding of `mmRun`. -/
theorem mmRun_def {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (ε tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) (kMax : ℕ) :
    mmRun L ε tol gcvEstimate subSolver x0 kMax =
      mmRunSchedule L ε tol (mmParamAt gcvEstimate) subSolver x0 kMax := rfl

/-- Value of `mmRun` at `kMax = 0`. -/
@[grind =]
theorem mmRun_zero {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (ε tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) :
    mmRun L ε tol gcvEstimate subSolver x0 0 =
      mmStep L ε (mmParamAt gcvEstimate 0) subSolver x0 := rfl

/-- Early termination of `mmRun` after step `0` when `RC(x^(1)) < tol`. -/
theorem mmRun_eq_step_zero_of_lt {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (ε tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) (kMax : ℕ)
    (hlt : relChange (mmStep L ε (mmParamAt gcvEstimate 0) subSolver x0) x0 < tol) :
    mmRun L ε tol gcvEstimate subSolver x0 kMax =
      mmStep L ε (mmParamAt gcvEstimate 0) subSolver x0 := by
  cases kMax with
  | zero => rfl
  | succ rem => simp only [mmRun, mmRunSchedule]; exact ite_eq_left hlt

/-- Fixed-point invariance of `mmRunSchedule`. -/
theorem mmRunSchedule_fixedPoint {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (ε tol : ℝ) (paramSeq : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (xStar : N → ℝ) (kMax : ℕ)
    (hfix : ∀ k, mmStep L ε (paramSeq k) subSolver xStar = xStar) :
    mmRunSchedule L ε tol paramSeq subSolver xStar kMax = xStar := by
  induction kMax generalizing paramSeq with
  | zero => exact hfix 0
  | succ k ih =>
    simp only [mmRunSchedule, hfix 0]; split_ifs
    · rfl
    · exact ih (fun j => paramSeq (j + 1)) (fun j => hfix (j + 1))

/-- Fixed-point invariance of `mmRun`. -/
theorem mmRun_fixedPoint {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (ε tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (xStar : N → ℝ) (kMax : ℕ)
    (hfix : ∀ k, mmStep L ε (mmParamAt gcvEstimate k) subSolver xStar = xStar) :
    mmRun L ε tol gcvEstimate subSolver xStar kMax = xStar :=
  mmRunSchedule_fixedPoint L ε tol (mmParamAt gcvEstimate) subSolver xStar kMax hfix

/-- Monotone descent of `mmSmoothedObjective A b L μ ε` along `mmRun` for fixed parameter `μ ≥ 0`
when `subSolver` minimizes `genericSubObjective A b`. -/
theorem mmRun_smoothedObjective_le {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ)
    {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 < ε) (tol : ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ))
    (hMin : ∀ (γ : ℝ) (D : Matrix K N ℝ) (c : K → ℝ) (y : N → ℝ),
      genericSubObjective A b γ D c (subSolver γ D c) ≤ genericSubObjective A b γ D c y)
    (x0 : N → ℝ) (kMax : ℕ) :
    mmSmoothedObjective A b L μ ε (mmRun L ε tol (fun _ => μ) subSolver x0 kMax) ≤
      mmSmoothedObjective A b L μ ε x0 := by
  suffices h : ∀ (seq : ℕ → ℝ), (∀ k, seq k = μ) → ∀ x,
      mmSmoothedObjective A b L μ ε (mmRunSchedule L ε tol seq subSolver x kMax) ≤
        mmSmoothedObjective A b L μ ε x from
    h (mmParamAt (fun _ => μ)) (fun k => by simp) x0
  induction kMax with
  | zero =>
    intro seq hseq x; simp only [mmRunSchedule, hseq 0]
    refine mmStep_descent A b L hμ hε x _ fun y => ?_
    rw [mmObjective_eq_genericSubObjective, mmObjective_eq_genericSubObjective, mmStep_apply]
    exact hMin μ L (mmShift ε (L *ᵥ x)) y
  | succ k ih =>
    intro seq hseq x; simp only [mmRunSchedule, hseq 0]
    set x1 := mmStep L ε μ subSolver x
    have hstep : mmSmoothedObjective A b L μ ε x1 ≤ mmSmoothedObjective A b L μ ε x := by
      refine mmStep_descent A b L hμ hε x x1 fun y => ?_
      rw [mmObjective_eq_genericSubObjective, mmObjective_eq_genericSubObjective]
      exact hMin μ L (mmShift ε (L *ᵥ x)) y
    split_ifs
    · exact hstep
    · exact (ih (fun j => seq (j + 1)) (fun j => hseq (j + 1)) x1).trans hstep

end MajorizationMinimization

/-! ### Section 2.3: Split Bregman (SB) -/

section SplitBregman

/-- Scalar soft-thresholding operator `shrink(x, τ) = sign(x) * max(|x| - τ, 0)`. -/
noncomputable def shrinkScalar (x τ : ℝ) : ℝ := Real.sign x * max (|x| - τ) 0

/-- Definitional unfolding of `shrinkScalar`. -/
theorem shrinkScalar_def (x τ : ℝ) :
    shrinkScalar x τ = Real.sign x * max (|x| - τ) 0 := rfl

/-- Evaluation formula for `shrinkScalar`. -/
@[grind =]
theorem shrinkScalar_apply (x τ : ℝ) :
    shrinkScalar x τ = Real.sign x * max (|x| - τ) 0 := rfl

/-- Component-wise soft-thresholding operator on `K → ℝ`. -/
noncomputable def shrinkVec {K : Type*} (v : K → ℝ) (τ : ℝ) (i : K) : ℝ :=
  shrinkScalar (v i) τ

/-- Definitional unfolding of `shrinkVec`. -/
theorem shrinkVec_def {K : Type*} (v : K → ℝ) (τ : ℝ) (i : K) :
    shrinkVec v τ i = shrinkScalar (v i) τ := rfl

/-- Evaluation formula for `shrinkVec`. -/
@[simp, grind =]
theorem shrinkVec_apply {K : Type*} (v : K → ℝ) (τ : ℝ) (i : K) :
    shrinkVec v τ i = shrinkScalar (v i) τ := rfl

/-- Piecewise formula `shrinkScalar x τ = x - τ` for `τ < x` and `0 ≤ τ`. -/
theorem shrinkScalar_eq_of_gt {x τ : ℝ} (hx : τ < x) (hτ : 0 ≤ τ) :
    shrinkScalar x τ = x - τ := by
  have hxpos : 0 < x := lt_of_le_of_lt hτ hx
  rw [shrinkScalar_apply, Real.sign_of_pos hxpos, one_mul, abs_of_pos hxpos,
    max_eq_left (sub_nonneg.mpr hx.le)]

/-- Piecewise formula `shrinkScalar x τ = 0` when `|x| ≤ τ`. -/
theorem shrinkScalar_eq_zero_of_abs_le {x τ : ℝ} (hx : |x| ≤ τ) : shrinkScalar x τ = 0 := by
  rw [shrinkScalar_apply, max_eq_right (sub_nonpos.mpr hx), mul_zero]

/-- Piecewise formula `shrinkScalar x τ = x + τ` for `x < -τ` and `0 ≤ τ`. -/
theorem shrinkScalar_eq_of_lt_neg {x τ : ℝ} (hx : x < -τ) (hτ : 0 ≤ τ) :
    shrinkScalar x τ = x + τ := by
  have hxneg : x < 0 := lt_of_lt_of_le hx (neg_nonpos.mpr hτ)
  rw [shrinkScalar_apply, Real.sign_of_neg hxneg, abs_of_neg hxneg, max_eq_left (by linarith)]
  ring

/-- Odd symmetry `shrinkScalar (-x) τ = -shrinkScalar x τ`. -/
@[simp, grind =]
theorem shrinkScalar_neg (x τ : ℝ) : shrinkScalar (-x) τ = -shrinkScalar x τ := by
  rw [shrinkScalar_apply, shrinkScalar_apply, Real.sign_neg, abs_neg]; ring

/-- Soft-thresholding at zero vanishes: `shrinkScalar 0 τ = 0`. -/
@[simp, grind =]
theorem shrinkScalar_zero (τ : ℝ) : shrinkScalar 0 τ = 0 := by simp [shrinkScalar_apply]

/-- Soft-thresholding with threshold zero is the identity: `shrinkScalar x 0 = x`. -/
@[simp, grind =]
theorem shrinkScalar_zero_thresh (x : ℝ) : shrinkScalar x 0 = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [shrinkScalar_eq_of_lt_neg (by simpa using hx) le_rfl, add_zero]
  · simp
  · rw [shrinkScalar_eq_of_gt (by simpa using hx) le_rfl, sub_zero]

private lemma shrinkScalar_eq_cases (x : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (τ < x ∧ shrinkScalar x τ = x - τ) ∨ (|x| ≤ τ ∧ shrinkScalar x τ = 0) ∨
      (x < -τ ∧ shrinkScalar x τ = x + τ) := by
  rcases lt_trichotomy τ x with h1 | rfl | h1
  · exact Or.inl ⟨h1, shrinkScalar_eq_of_gt h1 hτ⟩
  · have habs : |τ| ≤ τ := by rw [abs_of_nonneg hτ]
    exact Or.inr (Or.inl ⟨habs, shrinkScalar_eq_zero_of_abs_le habs⟩)
  · rcases lt_or_ge x (-τ) with h2 | h2
    · exact Or.inr (Or.inr ⟨h2, shrinkScalar_eq_of_lt_neg h2 hτ⟩)
    · have habs : |x| ≤ τ := abs_le.mpr ⟨h2, h1.le⟩
      exact Or.inr (Or.inl ⟨habs, shrinkScalar_eq_zero_of_abs_le habs⟩)

/-- Non-expansiveness `|shrinkScalar x τ - shrinkScalar y τ| ≤ |x - y|` for `0 ≤ τ`. -/
theorem abs_shrinkScalar_sub_le {x y τ : ℝ} (hτ : 0 ≤ τ) :
    |shrinkScalar x τ - shrinkScalar y τ| ≤ |x - y| := by
  have hxy1 : x - y ≤ |x - y| := le_abs_self _
  have hxy2 : y - x ≤ |x - y| := neg_sub x y ▸ neg_le_abs (x - y)
  rcases shrinkScalar_eq_cases x hτ with ⟨hx, hxs⟩ | ⟨hx, hxs⟩ | ⟨hx, hxs⟩ <;>
    rcases shrinkScalar_eq_cases y hτ with ⟨hy, hys⟩ | ⟨hy, hys⟩ | ⟨hy, hys⟩ <;>
    rw [hxs, hys, abs_le]
  · constructor <;> linarith
  · obtain ⟨hy1, hy2⟩ := abs_le.mp hy; constructor <;> linarith
  · constructor <;> linarith
  · obtain ⟨hx1, hx2⟩ := abs_le.mp hx; constructor <;> linarith
  · simp [abs_nonneg]
  · obtain ⟨hx1, hx2⟩ := abs_le.mp hx; constructor <;> linarith
  · constructor <;> linarith
  · obtain ⟨hy1, hy2⟩ := abs_le.mp hy; constructor <;> linarith
  · constructor <;> linarith

/-- Dual feasibility bound `|z - shrinkScalar z τ| ≤ τ` for `0 ≤ τ`. -/
theorem abs_sub_shrinkScalar_le (z : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : |z - shrinkScalar z τ| ≤ τ := by
  rcases shrinkScalar_eq_cases z hτ with ⟨hz, hzs⟩ | ⟨hz, hzs⟩ | ⟨hz, hzs⟩
  · rw [hzs, sub_sub_cancel, abs_of_nonneg hτ]
  · rw [hzs, sub_zero]; exact hz
  · rw [hzs, show z - (z + τ) = -τ by ring, abs_neg, abs_of_nonneg hτ]

/-- Complementary slackness `(z - shrinkScalar z τ) * shrinkScalar z τ = τ * |shrinkScalar z τ|`
for `0 ≤ τ`. -/
theorem shrinkScalar_mul_eq (z : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (z - shrinkScalar z τ) * shrinkScalar z τ = τ * |shrinkScalar z τ| := by
  rcases shrinkScalar_eq_cases z hτ with ⟨hz, hzs⟩ | ⟨hz, hzs⟩ | ⟨hz, hzs⟩
  · rw [hzs, abs_of_pos (sub_pos.mpr hz)]; ring
  · rw [hzs]; simp
  · rw [hzs, abs_of_neg (by linarith)]; ring

/-- Exact scalar proximal identity for soft-thresholding when `0 ≤ τ`. -/
theorem shrinkScalar_prox_identity (z d : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    2 * τ * |d| + (d - z) ^ 2 =
      2 * τ * |shrinkScalar z τ| + (shrinkScalar z τ - z) ^ 2 +
        (d - shrinkScalar z τ) ^ 2 + 2 * (τ * |d| - (z - shrinkScalar z τ) * d) := by
  have hmul := shrinkScalar_mul_eq z hτ
  linear_combination 2 * hmul

/-- Scalar proximal strong-convexity bound for soft-thresholding when `0 ≤ lam` and `0 ≤ τ`. -/
theorem shrinkScalar_prox_le (z d : ℝ) {lam τ μ : ℝ}
    (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (hμ : μ = 2 * lam * τ) :
    μ * |shrinkScalar z τ| + lam * (z - shrinkScalar z τ) ^ 2 + lam * (d - shrinkScalar z τ) ^ 2 ≤
      μ * |d| + lam * (z - d) ^ 2 := by
  set dStar := shrinkScalar z τ
  have hdual : (z - dStar) * d ≤ τ * |d| := calc
    (z - dStar) * d ≤ |(z - dStar) * d| := le_abs_self _
    _ = |z - dStar| * |d| := abs_mul _ _
    _ ≤ τ * |d| := mul_le_mul_of_nonneg_right (abs_sub_shrinkScalar_le z hτ) (abs_nonneg d)
  have hid := shrinkScalar_prox_identity z d hτ
  have hmul := mul_le_mul_of_nonneg_left
    (show 2 * τ * |dStar| + (dStar - z) ^ 2 + (d - dStar) ^ 2 ≤ 2 * τ * |d| + (d - z) ^ 2 by
      linarith) hlam
  rw [hμ]; linarith

/-- Unique global optimality of `dStar = shrinkVec (u + g) τ` for the Split Bregman
`d`-subproblem `d ↦ μ ‖d‖₁ + lam ‖u - (d - g)‖₂²` when `0 < lam`, `0 ≤ τ`, `μ = 2 * lam * τ`. -/
theorem sbDUpdate_isUniqueMin {K : Type*} [Fintype K]
    (u g : K → ℝ) {lam τ μ : ℝ} (hlam : 0 < lam) (hτ : 0 ≤ τ) (hμ : μ = 2 * lam * τ) :
    let dStar := shrinkVec (u + g) τ
    (∀ d : K → ℝ,
      μ * l1Norm dStar + lam * l2NormSq (u - (dStar - g)) ≤
        μ * l1Norm d + lam * l2NormSq (u - (d - g))) ∧
    (∀ d : K → ℝ,
      μ * l1Norm d + lam * l2NormSq (u - (d - g)) ≤
        μ * l1Norm dStar + lam * l2NormSq (u - (dStar - g)) → d = dStar) := by
  intro dStar
  have hstrong : ∀ d : K → ℝ,
      μ * l1Norm dStar + lam * l2NormSq (u - (dStar - g)) + lam * l2NormSq (d - dStar) ≤
        μ * l1Norm d + lam * l2NormSq (u - (d - g)) := by
    intro d
    simp only [l1Norm_apply, l2NormSq_eq_sum_sq, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := shrinkScalar_prox_le (u i + g i) (d i) hlam.le hτ hμ
    dsimp only [dStar, shrinkVec_apply, Pi.add_apply]
    have hsq1 : (u i - (shrinkScalar (u i + g i) τ - g i)) ^ 2 =
        (u i + g i - shrinkScalar (u i + g i) τ) ^ 2 := by ring
    have hsq2 : (u i - (d i - g i)) ^ 2 = (u i + g i - d i) ^ 2 := by ring
    rw [hsq1, hsq2]; linarith [h1]
  have hnonneg : ∀ d, 0 ≤ lam * l2NormSq (d - dStar) := fun d =>
    mul_nonneg hlam.le (l2NormSq_nonneg _)
  refine ⟨fun d => by linarith [hstrong d, hnonneg d], fun d hle => ?_⟩
  have hzero : lam * l2NormSq (d - dStar) = 0 :=
    le_antisymm (by linarith [hstrong d]) (hnonneg d)
  exact sub_eq_zero.mp ((l2NormSq_eq_zero_iff (d - dStar)).mp
    ((mul_eq_zero.mp hzero).resolve_left hlam.ne'))

/-- Split Bregman `x`-subproblem objective `‖A x - b‖₂² + lam ‖L x - (d - g)‖₂²`. -/
def sbXObjective {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (lam : ℝ) (d g : K → ℝ) (x : N → ℝ) : ℝ :=
  l2NormSq (A *ᵥ x - b) + lam * l2NormSq (L *ᵥ x - (d - g))

/-- Definitional unfolding of `sbXObjective`. -/
theorem sbXObjective_def {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (lam : ℝ) (d g : K → ℝ) (x : N → ℝ) :
    sbXObjective A b L lam d g x = l2NormSq (A *ᵥ x - b) + lam * l2NormSq (L *ᵥ x - (d - g)) := rfl

/-- Evaluation formula for `sbXObjective`. -/
@[simp, grind =]
theorem sbXObjective_apply {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (lam : ℝ) (d g : K → ℝ) (x : N → ℝ) :
    sbXObjective A b L lam d g x = l2NormSq (A *ᵥ x - b) + lam * l2NormSq (L *ᵥ x - (d - g)) := rfl

/-- Identification of `sbXObjective` with `genericSubObjective`. -/
theorem sbXObjective_eq_genericSubObjective {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ) (lam : ℝ) (d g : K → ℝ) (x : N → ℝ) :
    sbXObjective A b L lam d g x = genericSubObjective A b lam L (d - g) x := rfl

/-- Split Bregman `d`-update `dNext = shrink(L xNext + gCurr, τ)`. -/
noncomputable def sbDUpdate {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ : ℝ) (xNext : N → ℝ) (gCurr : K → ℝ) : K → ℝ :=
  shrinkVec (L *ᵥ xNext + gCurr) τ

/-- Definitional unfolding of `sbDUpdate`. -/
theorem sbDUpdate_def {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ : ℝ) (xNext : N → ℝ) (gCurr : K → ℝ) :
    sbDUpdate L τ xNext gCurr = shrinkVec (L *ᵥ xNext + gCurr) τ := rfl

/-- Component-wise evaluation formula for `sbDUpdate`. -/
@[simp, grind =]
theorem sbDUpdate_apply {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ : ℝ) (xNext : N → ℝ) (gCurr : K → ℝ) (i : K) :
    sbDUpdate L τ xNext gCurr i = shrinkScalar ((L *ᵥ xNext) i + gCurr i) τ := rfl

/-- Split Bregman multiplier update `gNext = gCurr + (L xNext - dNext)`. -/
def sbGUpdate {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (xNext : N → ℝ) (dNext gCurr : K → ℝ) : K → ℝ :=
  gCurr + (L *ᵥ xNext - dNext)

/-- Definitional unfolding of `sbGUpdate`. -/
theorem sbGUpdate_def {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (xNext : N → ℝ) (dNext gCurr : K → ℝ) :
    sbGUpdate L xNext dNext gCurr = gCurr + (L *ᵥ xNext - dNext) := rfl

/-- Component-wise evaluation formula for `sbGUpdate`. -/
@[simp, grind =]
theorem sbGUpdate_apply {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (xNext : N → ℝ) (dNext gCurr : K → ℝ) (i : K) :
    sbGUpdate L xNext dNext gCurr i = gCurr i + ((L *ᵥ xNext) i - dNext i) := rfl

/-- Split Bregman parameter schedule: `gcvEstimate k` for `k ≤ 3`, fixed at `gcvEstimate 3`
for `k > 3`. -/
def sbParamAt (gcvEstimate : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ 3 then gcvEstimate k else gcvEstimate 3

/-- Definitional unfolding of `sbParamAt`. -/
theorem sbParamAt_def (gcvEstimate : ℕ → ℝ) (k : ℕ) :
    sbParamAt gcvEstimate k = if k ≤ 3 then gcvEstimate k else gcvEstimate 3 := rfl

/-- Evaluation formula for `sbParamAt`. -/
@[simp, grind =]
theorem sbParamAt_apply (gcvEstimate : ℕ → ℝ) (k : ℕ) :
    sbParamAt gcvEstimate k = if k ≤ 3 then gcvEstimate k else gcvEstimate 3 := rfl

/-- Parameter selection formula for `k ≤ 3` in Split Bregman. -/
theorem sbParamAt_of_le (gcvEstimate : ℕ → ℝ) {k : ℕ} (hk : k ≤ 3) :
    sbParamAt gcvEstimate k = gcvEstimate k := ite_eq_left hk

/-- Parameter freeze formula for `3 < k` in Split Bregman. -/
theorem sbParamAt_of_gt (gcvEstimate : ℕ → ℝ) {k : ℕ} (hk : 3 < k) :
    sbParamAt gcvEstimate k = gcvEstimate 3 := ite_eq_right (Nat.not_le_of_gt hk)

/-- Single outer Split Bregman step producing `(xNext, dNext, gNext)` from `(dCurr, gCurr)`. -/
noncomputable def sbStep {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ lamk : ℝ) (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ))
    (dCurr gCurr : K → ℝ) : (N → ℝ) × (K → ℝ) × (K → ℝ) :=
  let xNext := subSolver lamk L (dCurr - gCurr)
  let dNext := sbDUpdate L τ xNext gCurr
  (xNext, dNext, sbGUpdate L xNext dNext gCurr)

/-- Definitional unfolding of `sbStep`. -/
theorem sbStep_def {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ lamk : ℝ) (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ))
    (dCurr gCurr : K → ℝ) :
    sbStep L τ lamk subSolver dCurr gCurr =
      let xNext := subSolver lamk L (dCurr - gCurr)
      let dNext := sbDUpdate L τ xNext gCurr
      (xNext, dNext, sbGUpdate L xNext dNext gCurr) := rfl

/-- Schedule-parameterized finite-horizon Split Bregman recursion. -/
noncomputable def sbRunSchedule {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ tol : ℝ) (paramSeq : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ))
    (x0 : N → ℝ) (d0 g0 : K → ℝ) : ℕ → (N → ℝ) × (K → ℝ) × (K → ℝ)
  | 0 => sbStep L τ (paramSeq 0) subSolver d0 g0
  | kMax + 1 =>
    let s1 := sbStep L τ (paramSeq 0) subSolver d0 g0
    if relChange s1.1 x0 < tol then s1
    else sbRunSchedule L τ tol (fun k => paramSeq (k + 1)) subSolver s1.1 s1.2.1 s1.2.2 kMax

/-- Full state `(x, d, g)` produced by Split Bregman starting from `(x0, 0, 0)` up to `kMax`. -/
noncomputable def sbRunState {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) (kMax : ℕ) :
    (N → ℝ) × (K → ℝ) × (K → ℝ) :=
  sbRunSchedule L τ tol (sbParamAt gcvEstimate) subSolver x0 0 0 kMax

/-- Finite-horizon Split Bregman execution starting from `d^(0) = 0, g^(0) = 0` up to `kMax`. -/
noncomputable def sbRun {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) (kMax : ℕ) : N → ℝ :=
  (sbRunState L τ tol gcvEstimate subSolver x0 kMax).1

/-- Definitional unfolding of `sbRunState`. -/
theorem sbRunState_def {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) (kMax : ℕ) :
    sbRunState L τ tol gcvEstimate subSolver x0 kMax =
      sbRunSchedule L τ tol (sbParamAt gcvEstimate) subSolver x0 0 0 kMax := rfl

/-- Definitional unfolding of `sbRun`. -/
theorem sbRun_def {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) (kMax : ℕ) :
    sbRun L τ tol gcvEstimate subSolver x0 kMax =
      (sbRunState L τ tol gcvEstimate subSolver x0 kMax).1 := rfl

/-- Value of `sbRunState` at `kMax = 0`. -/
@[grind =]
theorem sbRunState_zero {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) :
    sbRunState L τ tol gcvEstimate subSolver x0 0 =
      sbStep L τ (sbParamAt gcvEstimate 0) subSolver 0 0 := rfl

/-- Value of `sbRun` at `kMax = 0`. -/
@[grind =]
theorem sbRun_zero {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) :
    sbRun L τ tol gcvEstimate subSolver x0 0 =
      (sbStep L τ (sbParamAt gcvEstimate 0) subSolver 0 0).1 := rfl

/-- Early termination of `sbRun` after step `0` when `RC(x^(1)) < tol`. -/
theorem sbRun_eq_step_zero_of_lt {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) (τ tol : ℝ) (gcvEstimate : ℕ → ℝ)
    (subSolver : ℝ → Matrix K N ℝ → (K → ℝ) → (N → ℝ)) (x0 : N → ℝ) (kMax : ℕ)
    (hlt : relChange (sbStep L τ (sbParamAt gcvEstimate 0) subSolver 0 0).1 x0 < tol) :
    sbRun L τ tol gcvEstimate subSolver x0 kMax =
      (sbStep L τ (sbParamAt gcvEstimate 0) subSolver 0 0).1 := by
  cases kMax with
  | zero => rfl
  | succ rem => simp only [sbRun, sbRunState, sbRunSchedule]; rw [ite_eq_left hlt]

private lemma quad_nonneg_imp_linear_zero {B C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ t : ℝ, 0 ≤ 2 * t * B + t ^ 2 * C) : B = 0 := by
  have hspec := hquad (-B / (C + 1))
  have h1 : 0 < C + 1 := by linarith
  have h2 : 0 < C + 2 := by linarith
  have hid : 2 * (-B / (C + 1)) * B + (-B / (C + 1)) ^ 2 * C =
      -(B ^ 2 * (C + 2)) / (C + 1) ^ 2 := by field_simp [h1.ne']; ring
  rw [hid] at hspec
  have hnum : 0 ≤ -(B ^ 2 * (C + 2)) := by
    have hmul := mul_nonneg hspec (sq_nonneg (C + 1))
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 h1.ne')] at hmul
  exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg B])

/-- Dual KKT feasibility `|gStar_i| ≤ τ` and complementary slackness
`gStar_i * dStar_i = τ * |dStar_i|` at any fixed point `(xStar, dStar, gStar)` of Split Bregman. -/
theorem sbFixedPoint_kkt {N K : Type*} [Fintype N]
    (L : Matrix K N ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (xStar : N → ℝ) (dStar gStar : K → ℝ)
    (hdFix : dStar = sbDUpdate L τ xStar gStar)
    (hgFix : gStar = sbGUpdate L xStar dStar gStar) :
    L *ᵥ xStar = dStar ∧ (∀ i, |gStar i| ≤ τ) ∧ (∀ i, gStar i * dStar i = τ * |dStar i|) := by
  have hfeas : L *ᵥ xStar = dStar := by
    ext i; have hi := congrFun hgFix i; simp only [sbGUpdate_apply] at hi; linarith
  refine ⟨hfeas, fun i => ?_, fun i => ?_⟩
  · have hdi : dStar i = shrinkScalar (dStar i + gStar i) τ := by
      have hi := congrFun hdFix i; rw [sbDUpdate_apply, hfeas] at hi; exact hi
    have habs := abs_sub_shrinkScalar_le (dStar i + gStar i) hτ
    rw [← hdi, add_sub_cancel_left] at habs; exact habs
  · have hdi : dStar i = shrinkScalar (dStar i + gStar i) τ := by
      have hi := congrFun hdFix i; rw [sbDUpdate_apply, hfeas] at hi; exact hi
    have hmul := shrinkScalar_mul_eq (dStar i + gStar i) hτ
    rw [← hdi, add_sub_cancel_left] at hmul; exact hmul

/-- Fixed-point KKT and constrained global optimality for Split Bregman: at any fixed point
`(xStar, dStar, gStar)` with `0 < lam`, `0 ≤ τ`, and `μ = 2 * lam * τ`, `L *ᵥ xStar = dStar`,
`(xStar, dStar)` globally minimizes `‖A x - b‖₂² + μ ‖d‖₁` subject to `L x = d`, and `xStar`
globally minimizes `l1Objective ⟨A, b, L, μ⟩`. -/
theorem sbFixedPoint_isMin_constrained {M N K : Type*} [Fintype M] [Fintype N] [Fintype K]
    (A : Matrix M N ℝ) (b : M → ℝ) (L : Matrix K N ℝ)
    {lam τ μ : ℝ} (hlam : 0 < lam) (hτ : 0 ≤ τ) (hμ : μ = 2 * lam * τ)
    (xStar : N → ℝ) (dStar gStar : K → ℝ)
    (hxMin : ∀ x : N → ℝ,
      sbXObjective A b L lam dStar gStar xStar ≤ sbXObjective A b L lam dStar gStar x)
    (hdFix : dStar = sbDUpdate L τ xStar gStar)
    (hgFix : gStar = sbGUpdate L xStar dStar gStar) :
    L *ᵥ xStar = dStar ∧
      (∀ (x : N → ℝ) (d : K → ℝ), L *ᵥ x = d →
        l2NormSq (A *ᵥ xStar - b) + μ * l1Norm dStar ≤
          l2NormSq (A *ᵥ x - b) + μ * l1Norm d) ∧
      (∀ x : N → ℝ, l1Objective ⟨A, b, L, μ⟩ xStar ≤ l1Objective ⟨A, b, L, μ⟩ x) := by
  obtain ⟨hfeas, hdual_abs, hcomp⟩ := sbFixedPoint_kkt L hτ xStar dStar gStar hdFix hgFix
  have hopt_eq : ∀ x : N → ℝ,
      dotProduct (A *ᵥ xStar - b) (A *ᵥ (x - xStar)) +
        lam * dotProduct gStar (L *ᵥ (x - xStar)) = 0 := by
    intro x
    set B := dotProduct (A *ᵥ xStar - b) (A *ᵥ (x - xStar)) +
      lam * dotProduct gStar (L *ᵥ (x - xStar))
    set C := l2NormSq (A *ᵥ (x - xStar)) + lam * l2NormSq (L *ᵥ (x - xStar))
    refine quad_nonneg_imp_linear_zero
      (add_nonneg (l2NormSq_nonneg (A *ᵥ (x - xStar)))
        (mul_nonneg hlam.le (l2NormSq_nonneg (L *ᵥ (x - xStar))))) fun t => ?_
    have hxt := hxMin (xStar + t • (x - xStar))
    have hA : A *ᵥ (xStar + t • (x - xStar)) - b =
        (A *ᵥ xStar - b) + t • (A *ᵥ (x - xStar)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]; ext i; simp; ring
    have hL : L *ᵥ (xStar + t • (x - xStar)) - (dStar - gStar) =
        gStar + t • (L *ᵥ (x - xStar)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hfeas]; ext i; simp; ring
    have hLxStar : L *ᵥ xStar - (dStar - gStar) = gStar := by rw [hfeas]; ext i; simp
    simp only [sbXObjective_apply] at hxt
    rw [hA, hL, hLxStar, l2NormSq_add, l2NormSq_add, l2NormSq_smul, l2NormSq_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hxt
    have hpoly :
        l2NormSq (A *ᵥ xStar - b) + 2 * (t * dotProduct (A *ᵥ xStar - b) (A *ᵥ (x - xStar))) +
          t ^ 2 * l2NormSq (A *ᵥ (x - xStar)) +
          lam * (l2NormSq gStar + 2 * (t * dotProduct gStar (L *ᵥ (x - xStar))) +
            t ^ 2 * l2NormSq (L *ᵥ (x - xStar))) =
        l2NormSq (A *ᵥ xStar - b) + lam * l2NormSq gStar + (2 * t * B + t ^ 2 * C) := by
      dsimp [B, C]; ring
    linarith
  have hconstrained : ∀ (x : N → ℝ) (d : K → ℝ), L *ᵥ x = d →
      l2NormSq (A *ᵥ xStar - b) + μ * l1Norm dStar ≤ l2NormSq (A *ᵥ x - b) + μ * l1Norm d := by
    intro x d hLxd
    have hdata : 2 * dotProduct (A *ᵥ xStar - b) (A *ᵥ (x - xStar)) ≤
        l2NormSq (A *ᵥ x - b) - l2NormSq (A *ᵥ xStar - b) := by
      have hdiff : A *ᵥ x - b = (A *ᵥ xStar - b) + A *ᵥ (x - xStar) := by
        rw [Matrix.mulVec_sub]; ext i; simp
      rw [hdiff, l2NormSq_add]; linarith [l2NormSq_nonneg (A *ᵥ (x - xStar))]
    have hpen : 2 * lam * dotProduct gStar (d - dStar) ≤ μ * l1Norm d - μ * l1Norm dStar := by
      rw [hμ]
      simp only [dotProduct, l1Norm_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hgd : gStar i * d i ≤ τ * |d i| := calc
        gStar i * d i ≤ |gStar i * d i| := le_abs_self _
        _ = |gStar i| * |d i| := abs_mul _ _
        _ ≤ τ * |d i| := mul_le_mul_of_nonneg_right (hdual_abs i) (abs_nonneg _)
      have hcompi := hcomp i
      have hmul := mul_le_mul_of_nonneg_left
        (show gStar i * (d i - dStar i) ≤ τ * |d i| - τ * |dStar i| by linarith)
        (show 0 ≤ 2 * lam by linarith)
      linarith
    have hdd : d - dStar = L *ᵥ (x - xStar) := by rw [Matrix.mulVec_sub, hLxd, hfeas]
    have hopt := hopt_eq x
    rw [← hdd] at hopt; linarith
  refine ⟨hfeas, hconstrained, fun x => ?_⟩
  simpa only [l1Objective_apply, hfeas] using hconstrained x (L *ᵥ x) rfl

/-- Non-vacuity witness on `Fin 2`: a nonzero Split Bregman fixed point attaining global
$\ell_1$ optimality with `A ≠ 0`, `L ≠ 0`, `b ≠ 0`, `0 < lam`, and `0 < τ`. -/
theorem sbFixedPoint_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![2, 0]
    let xStar : Fin 2 → ℝ := ![3 / 2, 0]
    let dStar : Fin 2 → ℝ := ![3 / 2, 0]
    let gStar : Fin 2 → ℝ := ![1 / 2, 0]
    A ≠ 0 ∧ L ≠ 0 ∧ b ≠ 0 ∧
      (∀ x : Fin 2 → ℝ,
        sbXObjective A b L 1 dStar gStar xStar ≤ sbXObjective A b L 1 dStar gStar x) ∧
      dStar = sbDUpdate L (1 / 2) xStar gStar ∧
      gStar = sbGUpdate L xStar dStar gStar ∧
      (∀ x : Fin 2 → ℝ, l1Objective ⟨A, b, L, 1⟩ xStar ≤ l1Objective ⟨A, b, L, 1⟩ x) := by
  intro A L b xStar dStar gStar
  have hA : A ≠ 0 := one_ne_zero
  have hb : b ≠ 0 := fun h => by have := congrFun h 0; norm_num [b] at this
  have hxMin : ∀ x : Fin 2 → ℝ,
      sbXObjective A b L 1 dStar gStar xStar ≤ sbXObjective A b L 1 dStar gStar x := by
    intro x
    simp only [sbXObjective_apply, l2NormSq_eq_sum_sq, Fin.sum_univ_two, one_mulVec,
      Pi.sub_apply, A, L, b, xStar, dStar, gStar, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - 3 / 2), sq_nonneg (x 1)]
  have hdFix : dStar = sbDUpdate L (1 / 2) xStar gStar := by
    ext i; fin_cases i
    · simp only [sbDUpdate_apply, one_mulVec, L, xStar, gStar, dStar]
      rw [shrinkScalar_eq_of_gt (by norm_num) (by norm_num)]; norm_num
    · simp [sbDUpdate_apply, L, xStar, gStar, dStar]
  have hgFix : gStar = sbGUpdate L xStar dStar gStar := by
    ext i; fin_cases i <;> simp [sbGUpdate_apply, L, xStar, dStar, gStar]
  have hopt := (sbFixedPoint_isMin_constrained A b L (μ := 1) zero_lt_one (by norm_num)
    (by norm_num) xStar dStar gStar hxMin hdFix hgFix).2.2
  exact ⟨hA, hA, hb, hxMin, hdFix, hgFix, hopt⟩

end SplitBregman

end Papers.arxiv_2608_17123
