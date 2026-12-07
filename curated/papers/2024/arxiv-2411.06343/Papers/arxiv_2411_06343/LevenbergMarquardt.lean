module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailin Xu, Hongxia Wang, Renmin Han,
   and Huanshui Zhang, "A novel algorithm for optimizing bundle adjustment in image sequence
   alignment", arXiv:2411.06343 (v2, 2025-04-01), https://arxiv.org/abs/2411.06343v2.
   Original paper copyright (c) 2024-2025 Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui
   Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical models, algorithms, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nonlinear Least Squares and the Levenberg–Marquardt Algorithm

This module formalizes Section 2.1 ("Levenberg-Marquardt algorithm", Equations (1)–(5) and
Algorithm 1) of Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui Zhang, *"A novel algorithm for
optimizing bundle adjustment in image sequence alignment"*, `arXiv:2411.06343v2`, in Lean with
standard axioms.

For a residual map `φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` and Jacobian matrix
`J : Matrix (Fin m) (Fin n) ℝ`, we formalize:

1. **Nonlinear least-squares objective**: `Papers.arxiv_2411_06343.nlsObjective`, its
   nonnegativity and
   zero-residual characterization, the coordinate sum-of-squares representation, and the Euclidean
   gradient formula `∇ Φ(x) = Jᵀ φ(x)` under Fréchet differentiability of `φ`.
2. **Damped normal equations, step uniqueness, and asymptotic regimes**: the damped Gram matrix
   `Papers.arxiv_2411_06343.lmNormalMatrix`, its symmetry, positive definiteness, and
   invertibility for
   `0 < μ`, the unique normal-equation solution `Papers.arxiv_2411_06343.lmStep`, the
   gradient-descent
   asymptotic limit `μ • d(μ) → -Jᵀ r` as `μ → +∞`, and the Gauss–Newton zero-damping limit
   `d(μ) → -J⁺ r` as `μ → 0⁺` (reducing to `-(Jᵀ J)⁻¹ Jᵀ r` when `J.mulVec` is injective).
3. **Quadratic predicted model and trust-region gain ratio**:
   `Papers.arxiv_2411_06343.lmPredModel`, its
   linearized residual norm identity `P(d) = (1 / 2) ‖φ(x) + J d‖²`, unique global optimality of
   `lmStep` for the regularized subproblem `P(d) + (1 / 2) μ ‖d‖²`, the exact predicted decrease
   identity `P(d) - Φ(x) = -(1 / 2) ‖J d‖² - μ ‖d‖² < 0`, and
   `Papers.arxiv_2411_06343.lmGainRatio` with
   `lmGainRatio = 1` on every non-stationary affine residual problem.
4. **Trust-region damping update, iterative trajectories, and Algorithm 1 discrepancy analysis**:
   `Papers.arxiv_2411_06343.lmDampingUpdate`, the adaptive state
   `Papers.arxiv_2411_06343.LMState` and trajectory
   `Papers.arxiv_2411_06343.lmTrajectory` (preserving `0 < μ_k`), the constant-damping trajectory
   `Papers.arxiv_2411_06343.lmConstTrajectory` with its exact linear error recurrence, and the
   reversed
   numerator ratio `Papers.arxiv_2411_06343.alg1ReversedGainRatio` analyzing the sign and symbol
   discrepancies in Algorithm 1 line 127.

## Main declarations

- `Papers.arxiv_2411_06343.nlsObjective`, `Papers.arxiv_2411_06343.nlsObjective_eq_half_sum_sq`,
  `Papers.arxiv_2411_06343.hasGradientAt_nlsObjective`: nonlinear least-squares objective,
  coordinate
  sum-of-squares formula, and Euclidean gradient identity.
- `Papers.arxiv_2411_06343.lmNormalMatrix`, `Papers.arxiv_2411_06343.posDef_lmNormalMatrix`,
  `Papers.arxiv_2411_06343.lmStep`, `Papers.arxiv_2411_06343.lmNormalMatrix_mulVec_lmStep`,
  `Papers.arxiv_2411_06343.eq_lmStep_iff`: damped normal matrix and unique Levenberg–Marquardt
  step.
- `Papers.arxiv_2411_06343.tendsto_smul_lmStep_atTop`,
  `Papers.arxiv_2411_06343.tendsto_lmStep_nhdsWithin_zero`,
  `Papers.arxiv_2411_06343.pinv_mulVec_eq_of_mulVec_injective`,
  `Papers.arxiv_2411_06343.tendsto_lmStep_nhdsWithin_zero_of_mulVec_injective`: gradient-descent
  (`μ → +∞`) and Gauss–Newton (`μ → 0⁺`) asymptotic regimes.
- `Papers.arxiv_2411_06343.lmPredModel`, `Papers.arxiv_2411_06343.lmPredModel_eq_half_norm_sq`,
  `Papers.arxiv_2411_06343.lmPredModel_add_reg_eq_add_norm_sub_sq`,
  `Papers.arxiv_2411_06343.isLeast_lmPredModel_add_reg`,
  `Papers.arxiv_2411_06343.lmPredModel_lmStep_sub`,
  `Papers.arxiv_2411_06343.lmPredModel_lmStep_sub_lt_zero`,
  `Papers.arxiv_2411_06343.lmGainRatio`,
  `Papers.arxiv_2411_06343.lmGainRatio_affine_eq_one`: quadratic predicted model, regularized
  global
  optimality, strict predicted decrease, and exact affine gain ratio.
- `Papers.arxiv_2411_06343.lmDampingUpdate`, `Papers.arxiv_2411_06343.LMState`,
  `Papers.arxiv_2411_06343.lmIterStep`,
  `Papers.arxiv_2411_06343.lmTrajectory`, `Papers.arxiv_2411_06343.lmTrajectory_mu_pos`,
  `Papers.arxiv_2411_06343.lmConstStep`, `Papers.arxiv_2411_06343.lmConstTrajectory`:
  trust-region damping
  update and adaptive/constant-damping Levenberg–Marquardt trajectories.
- `Papers.arxiv_2411_06343.alg1ReversedGainRatio`,
  `Papers.arxiv_2411_06343.alg1ReversedGainRatio_eq_neg_lmGainRatio`,
  `Papers.arxiv_2411_06343.lmDampingUpdate_affine_discrepancy`,
  `Papers.arxiv_2411_06343.exists_fin_two_gainRatio_discrepancy`,
  `Papers.arxiv_2411_06343.fin_one_literal_phi_gainRatio_discrepancy`: formal analysis and
  concrete
  witnesses for the Algorithm 1 line 127 gain-ratio discrepancy.

## Source correspondence

- Section 2.1, Equation (1) (`arXiv:2411.06343v2`, lines 60–63):
  `Papers.arxiv_2411_06343.nlsObjective`,
  `Papers.arxiv_2411_06343.nlsObjective_def`, `Papers.arxiv_2411_06343.nlsObjective_nonneg`,
  `Papers.arxiv_2411_06343.nlsObjective_eq_zero_iff`,
  `Papers.arxiv_2411_06343.nlsObjective_eq_half_sum_sq`,
  `Papers.arxiv_2411_06343.hasGradientAt_nlsObjective`,
  `Papers.arxiv_2411_06343.gradient_nlsObjective`.
- Section 2.1, Equation (2) and asymptotic regimes (`arXiv:2411.06343v2`, lines 66–76):
  `Papers.arxiv_2411_06343.lmNormalMatrix`, `Papers.arxiv_2411_06343.lmNormalMatrix_def`,
  `Papers.arxiv_2411_06343.isSymm_lmNormalMatrix`,
  `Papers.arxiv_2411_06343.posDef_lmNormalMatrix`,
  `Papers.arxiv_2411_06343.isUnit_lmNormalMatrix`, `Papers.arxiv_2411_06343.lmStep`,
  `Papers.arxiv_2411_06343.lmStep_def`, `Papers.arxiv_2411_06343.lmStep_zero_residual`,
  `Papers.arxiv_2411_06343.lmNormalMatrix_mulVec_lmStep`,
  `Papers.arxiv_2411_06343.eq_lmStep_iff`,
  `Papers.arxiv_2411_06343.tendsto_smul_lmStep_atTop`,
  `Papers.arxiv_2411_06343.tendsto_lmStep_nhdsWithin_zero`,
  `Papers.arxiv_2411_06343.pinv_mulVec_eq_of_mulVec_injective`,
  `Papers.arxiv_2411_06343.tendsto_lmStep_nhdsWithin_zero_of_mulVec_injective`.
- Section 2.1, Equations (3)–(4), `\label{etak}` (`arXiv:2411.06343v2`, lines 79–97):
  `Papers.arxiv_2411_06343.lmPredModel`, `Papers.arxiv_2411_06343.lmPredModel_def`,
  `Papers.arxiv_2411_06343.lmPredModel_zero`,
  `Papers.arxiv_2411_06343.lmPredModel_eq_half_norm_sq`,
  `Papers.arxiv_2411_06343.lmPredModel_add_reg_eq_add_norm_sub_sq`,
  `Papers.arxiv_2411_06343.isLeast_lmPredModel_add_reg`,
  `Papers.arxiv_2411_06343.lmPredModel_add_reg_eq_min_iff`,
  `Papers.arxiv_2411_06343.lmPredModel_lmStep_sub`,
  `Papers.arxiv_2411_06343.lmPredModel_lmStep_sub_lt_zero`,
  `Papers.arxiv_2411_06343.lmGainRatio`,
  `Papers.arxiv_2411_06343.lmGainRatio_def`,
  `Papers.arxiv_2411_06343.lmGainRatio_affine_eq_one`.
- Section 2.1, Equation (5) and Algorithm 1 (`arXiv:2411.06343v2`, lines 99–139):
  `Papers.arxiv_2411_06343.lmDampingUpdate`, `Papers.arxiv_2411_06343.lmDampingUpdate_def`,
  `Papers.arxiv_2411_06343.lmDampingUpdate_pos`, `Papers.arxiv_2411_06343.LMState`,
  `Papers.arxiv_2411_06343.lmIterStep`, `Papers.arxiv_2411_06343.lmTrajectory`,
  `Papers.arxiv_2411_06343.lmTrajectory_mu_pos`, `Papers.arxiv_2411_06343.lmConstStep`,
  `Papers.arxiv_2411_06343.lmConstTrajectory`,
  `Papers.arxiv_2411_06343.lmConstTrajectory_linear_sub`.

## Formalization Notes

- **Algorithm 1, line 127 (`arXiv:2411.06343v2`) vs. Equation (4) (`\label{etak}`, line 87)**:
  Equation (4) defines the trust-region gain ratio as
  `ξ_k = (Φ(x_{k+1}) - Φ(x_k)) / (P(d_k) - Φ(x_k))`, where both numerator and denominator are
  negative on a descent step (`P(d_k) - Φ(x_k) < 0`). Algorithm 1 line 127 instead prints
  `ξ_k = (φ(x_k) - φ(x_{k+1})) / (P(d_k) - φ(x_k))`, replacing the scalar objective `Φ` with the
  residual symbol `φ` (which is vector-valued for `m ≥ 2`) and reversing the numerator difference
  to `x_k - x_{k+1}`. Even after reading `φ` as `Φ`
  (`Papers.arxiv_2411_06343.alg1ReversedGainRatio`),
  reversing the numerator negates `ξ_k`: on every non-stationary affine residual problem
  `φ(x) = A x + b` with `0 < μ` and `Aᵀ φ(x) ≠ 0`, Equation (4) gives `lmGainRatio = 1 > 3 / 4`
  and shrinks damping to `(1 / 10) * μ`, whereas the reversed numerator gives `-1 < 1 / 4` and
  inflates damping to `10 * μ` (`Papers.arxiv_2411_06343.lmDampingUpdate_affine_discrepancy`,
  concrete
  `2 × 2` witness `Papers.arxiv_2411_06343.exists_fin_two_gainRatio_discrepancy`). In the scalar
  case
  `m = 1, n = 1` where `φ(x)_0 ∈ ℝ` makes the literal formula well-typed, evaluating
  `(φ(x_0)_0 - φ(x_1)_0) / (P(d_0) - φ(x_0)_0)` at `φ(x) = x`, `x_0 = 2`, `μ_0 = 1` similarly
  yields `-2 / 3 < 1 / 4` instead of `1 > 3 / 4`
  (`Papers.arxiv_2411_06343.fin_one_literal_phi_gainRatio_discrepancy`).
  `Papers.arxiv_2411_06343.lmIterStep`
  uses the Equation (4) gain ratio `Papers.arxiv_2411_06343.lmGainRatio`.
-/

@[expose] public section

open Filter Matrix
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2411_06343

/-! ### 1. Nonlinear least-squares objective -/

section Objective

/-- The nonlinear least-squares objective `Φ(x) = (1 / 2) * ‖φ(x)‖ ^ 2` associated with a residual
map `φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`. -/
noncomputable def nlsObjective {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖φ x‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2411_06343.nlsObjective`. -/
theorem nlsObjective_def {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    nlsObjective φ x = (1 / 2 : ℝ) * ‖φ x‖ ^ 2 := rfl

/-- The nonlinear least-squares objective `nlsObjective φ x` is nonnegative everywhere. -/
theorem nlsObjective_nonneg {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ nlsObjective φ x := by
  rw [nlsObjective_def]
  positivity

@[simp, grind =]
theorem nlsObjective_eq_zero_iff {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    nlsObjective φ x = 0 ↔ φ x = 0 := by
  rw [nlsObjective_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun h ↦ h.resolve_left (by norm_num), fun h ↦ Or.inr h⟩

/-- Strict positivity characterization `0 < nlsObjective φ x ↔ φ x ≠ 0`. -/
theorem nlsObjective_pos_iff {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    0 < nlsObjective φ x ↔ φ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, nlsObjective_eq_zero_iff]
  exact and_iff_right (nlsObjective_nonneg φ x)

/-- Coordinate sum-of-squares representation `nlsObjective φ x = (1 / 2) * ∑ i, (φ x i) ^ 2`. -/
theorem nlsObjective_eq_half_sum_sq {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    nlsObjective φ x = (1 / 2 : ℝ) * ∑ i : Fin m, (φ x i) ^ 2 := by
  rw [nlsObjective_def, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma ofLp_toEuclideanLin {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin M v).ofLp = M *ᵥ v.ofLp := rfl

private lemma real_euclidean_inner_eq_dotProduct {k : ℕ}
    (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma real_dotProduct_self_eq_norm_sq {k : ℕ}
    (u : EuclideanSpace ℝ (Fin k)) :
    u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  rw [← real_euclidean_inner_eq_dotProduct, real_inner_self_eq_norm_sq]

/-- **Euclidean gradient of the nonlinear least-squares objective.** If `φ` has Fréchet derivative
`(Matrix.toEuclideanLin J).toContinuousLinearMap` at `x`, then `nlsObjective φ` has Euclidean
gradient `WithLp.toLp 2 (Jᵀ *ᵥ (φ x).ofLp)` at `x`. -/
theorem hasGradientAt_nlsObjective {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : Matrix (Fin m) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : HasFDerivAt φ (Matrix.toEuclideanLin J).toContinuousLinearMap x) :
    HasGradientAt (nlsObjective φ) (WithLp.toLp 2 (Jᵀ *ᵥ (φ x).ofLp)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (nlsObjective φ)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (φ x)).comp
        (Matrix.toEuclideanLin J).toContinuousLinearMap)) x :=
    hφ.norm_sq.const_mul (1 / 2 : ℝ)
  refine hsq.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, InnerProductSpace.toDual_apply_apply]
  have hadj : ⟪WithLp.toLp 2 (Jᵀ *ᵥ (φ x).ofLp), v⟫_ℝ = ⟪φ x, Matrix.toEuclideanLin J v⟫_ℝ := by
    rw [real_euclidean_inner_eq_dotProduct, real_euclidean_inner_eq_dotProduct, WithLp.ofLp_toLp,
      ofLp_toEuclideanLin, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  linarith

/-- Pointwise gradient evaluation `gradient (nlsObjective φ) x = WithLp.toLp 2 (Jᵀ *ᵥ (φ x).ofLp)`
when `φ` has Fréchet derivative `(Matrix.toEuclideanLin J).toContinuousLinearMap` at `x`. -/
theorem gradient_nlsObjective {n m : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {J : Matrix (Fin m) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : HasFDerivAt φ (Matrix.toEuclideanLin J).toContinuousLinearMap x) :
    gradient (nlsObjective φ) x = WithLp.toLp 2 (Jᵀ *ᵥ (φ x).ofLp) :=
  (hasGradientAt_nlsObjective hφ).gradient

end Objective

/-! ### 2. Damped normal equations, step uniqueness, and asymptotic regimes -/

section NormalEquations

/-- The Levenberg–Marquardt damped normal matrix `Jᵀ * J + μ • 1`. -/
def lmNormalMatrix {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Jᵀ * J + μ • 1

/-- Definitional formula for `Papers.arxiv_2411_06343.lmNormalMatrix`. -/
theorem lmNormalMatrix_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    lmNormalMatrix J μ = Jᵀ * J + μ • 1 := rfl

/-- The damped normal matrix `lmNormalMatrix J μ` is symmetric for every `J` and `μ`. -/
theorem isSymm_lmNormalMatrix {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    (lmNormalMatrix J μ).IsSymm := by
  simp [lmNormalMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_smul]

/-- For every `0 < μ`, the damped normal matrix `lmNormalMatrix J μ` is positive definite. -/
theorem posDef_lmNormalMatrix {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (lmNormalMatrix J μ).PosDef := by
  rw [lmNormalMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posDef_conjTranspose_mul_self_add_smul_one J hμ

/-- For every `0 < μ`, the damped normal matrix `lmNormalMatrix J μ` is invertible (`IsUnit`). -/
theorem isUnit_lmNormalMatrix {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (lmNormalMatrix J μ) :=
  (posDef_lmNormalMatrix J hμ).isUnit

/-- The Levenberg–Marquardt search step `d = -(Jᵀ * J + μ • 1)⁻¹ *ᵥ (Jᵀ *ᵥ r)` in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lmStep {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (μ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (-((lmNormalMatrix J μ)⁻¹ *ᵥ (Jᵀ *ᵥ r.ofLp)))

/-- Definitional formula for `Papers.arxiv_2411_06343.lmStep`. -/
theorem lmStep_def {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    lmStep J r μ = WithLp.toLp 2 (-((lmNormalMatrix J μ)⁻¹ *ᵥ (Jᵀ *ᵥ r.ofLp))) := rfl

@[simp, grind =]
theorem lmStep_zero_residual {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    lmStep J 0 μ = 0 := by
  simp [lmStep_def]

@[simp, grind =]
theorem lmStep_zero_jacobian {m n : ℕ} (r : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    lmStep (0 : Matrix (Fin m) (Fin n) ℝ) r μ = 0 := by
  simp [lmStep_def]

private lemma lmStep_eq_neg_tikhonovMatrix {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (μ : ℝ) :
    lmStep J r μ = -((J.tikhonovMatrix μ).toEuclideanLin r) := by
  apply (WithLp.ofLp_injective 2)
  rw [lmStep_def, WithLp.ofLp_toLp, WithLp.ofLp_neg, ofLp_toEuclideanLin,
    Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mulVec_mulVec, lmNormalMatrix_def]
  rfl

/-- For `0 < μ`, `lmStep J r μ` solves the damped normal equation
`(Jᵀ * J + μ • 1) *ᵥ d = -(Jᵀ *ᵥ r)`. -/
theorem lmNormalMatrix_mulVec_lmStep {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 < μ) :
    lmNormalMatrix J μ *ᵥ (lmStep J r μ).ofLp = -(Jᵀ *ᵥ r.ofLp) := by
  have hdet : IsUnit (lmNormalMatrix J μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lmNormalMatrix J hμ)
  rw [lmStep_def, WithLp.ofLp_toLp, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- **Unique solvability of the Levenberg–Marquardt normal equations.** For `0 < μ`, a vector
`d : EuclideanSpace ℝ (Fin n)` satisfies `lmNormalMatrix J μ *ᵥ d.ofLp = -(Jᵀ *ᵥ r.ofLp)` if and
only if `d = lmStep J r μ`. -/
theorem eq_lmStep_iff {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin m)} {μ : ℝ} (hμ : 0 < μ)
    {d : EuclideanSpace ℝ (Fin n)} :
    lmNormalMatrix J μ *ᵥ d.ofLp = -(Jᵀ *ᵥ r.ofLp) ↔ d = lmStep J r μ := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ hd ▸ lmNormalMatrix_mulVec_lmStep J r hμ⟩
  have hdet : IsUnit (lmNormalMatrix J μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lmNormalMatrix J hμ)
  apply (WithLp.ofLp_injective 2)
  calc d.ofLp
      = ((lmNormalMatrix J μ)⁻¹ * lmNormalMatrix J μ) *ᵥ d.ofLp := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (lmNormalMatrix J μ)⁻¹ *ᵥ (lmNormalMatrix J μ *ᵥ d.ofLp) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = (lmStep J r μ).ofLp := by
          rw [hd, Matrix.mulVec_neg, lmStep_def, WithLp.ofLp_toLp]

/-- For `0 < μ`, `lmStep J r μ = 0` if and only if `Jᵀ *ᵥ r.ofLp = 0`. -/
theorem lmStep_eq_zero_iff {m n : ℕ} {J : Matrix (Fin m) (Fin n) ℝ}
    {r : EuclideanSpace ℝ (Fin m)} {μ : ℝ} (hμ : 0 < μ) :
    lmStep J r μ = 0 ↔ Jᵀ *ᵥ r.ofLp = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hg ↦ by simp [lmStep_def, hg]⟩
  have hmul := lmNormalMatrix_mulVec_lmStep J r hμ
  rw [h0, WithLp.ofLp_zero, Matrix.mulVec_zero, eq_comm, neg_eq_zero] at hmul
  exact hmul

private lemma dotProduct_transpose_mul_self_eq_norm_sq {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    d.ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ d.ofLp) = ‖Matrix.toEuclideanLin J d‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    ← ofLp_toEuclideanLin, real_dotProduct_self_eq_norm_sq]

/-- Euclidean norm bound `‖lmStep J r μ‖ ≤ ‖WithLp.toLp 2 (Jᵀ *ᵥ r.ofLp)‖ / μ` for `0 < μ`. -/
theorem norm_lmStep_le {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) {μ : ℝ} (hμ : 0 < μ) :
    ‖lmStep J r μ‖ ≤ ‖WithLp.toLp 2 (Jᵀ *ᵥ r.ofLp)‖ / μ := by
  set d := lmStep J r μ
  set g : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (-(Jᵀ *ᵥ r.ofLp))
  have hg_norm : ‖g‖ = ‖WithLp.toLp 2 (Jᵀ *ᵥ r.ofLp)‖ := norm_neg (WithLp.toLp 2 (Jᵀ *ᵥ r.ofLp))
  rw [← hg_norm]
  rcases eq_or_lt_of_le (norm_nonneg d) with hd0 | hd_pos
  · rw [← hd0]; positivity
  · have hdot : d.ofLp ⬝ᵥ (lmNormalMatrix J μ *ᵥ d.ofLp) = d.ofLp ⬝ᵥ g.ofLp := by
      rw [lmNormalMatrix_mulVec_lmStep J r hμ, WithLp.ofLp_toLp]
    have hJd : 0 ≤ d.ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ d.ofLp) := by
      rw [dotProduct_transpose_mul_self_eq_norm_sq]; exact sq_nonneg _
    have hexp : d.ofLp ⬝ᵥ (lmNormalMatrix J μ *ᵥ d.ofLp) =
        d.ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ d.ofLp) + μ * ‖d‖ ^ 2 := by
      rw [lmNormalMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, real_dotProduct_self_eq_norm_sq]
    have hcs : d.ofLp ⬝ᵥ g.ofLp ≤ ‖d‖ * ‖g‖ := by
      rw [← real_euclidean_inner_eq_dotProduct]; exact real_inner_le_norm d g
    rw [le_div_iff₀' hμ]
    nlinarith

/-- **Gradient-descent asymptotic regime (`μ → +∞`).** As `μ → +∞`, the rescaled Levenberg–Marquardt
step `μ • lmStep J r μ` converges to the negative gradient direction
`WithLp.toLp 2 (-(Jᵀ *ᵥ r.ofLp))`. -/
theorem tendsto_smul_lmStep_atTop {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun μ : ℝ ↦ μ • lmStep J r μ) atTop (𝓝 (WithLp.toLp 2 (-(Jᵀ *ᵥ r.ofLp)))) := by
  set g : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (-(Jᵀ *ᵥ r.ofLp))
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin (Jᵀ * J)).toContinuousLinearMap
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun μ : ℝ ↦ (‖L‖ * ‖WithLp.toLp 2 (Jᵀ *ᵥ r.ofLp)‖) * μ⁻¹)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ ?_) ?_
  · have hdiff : μ • lmStep J r μ - g = -L (lmStep J r μ) := by
      apply (WithLp.ofLp_injective 2)
      have hmul := lmNormalMatrix_mulVec_lmStep J r hμ
      rw [lmNormalMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
      ext i
      have hi := congrFun hmul i
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.sub_apply, Pi.smul_apply,
        Pi.neg_apply, Pi.add_apply, smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap',
        ofLp_toEuclideanLin, g] at hi ⊢
      linarith
    rw [hdiff, norm_neg]
    calc ‖L (lmStep J r μ)‖
        ≤ ‖L‖ * ‖lmStep J r μ‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (‖WithLp.toLp 2 (Jᵀ *ᵥ r.ofLp)‖ / μ) :=
          mul_le_mul_of_nonneg_left (norm_lmStep_le J r hμ) (norm_nonneg L)
      _ = (‖L‖ * ‖WithLp.toLp 2 (Jᵀ *ᵥ r.ofLp)‖) * μ⁻¹ := by ring
  · simpa using tendsto_inv_atTop_zero.const_mul (‖L‖ * ‖WithLp.toLp 2 (Jᵀ *ᵥ r.ofLp)‖)

/-- **Gauss–Newton asymptotic regime (`μ → 0⁺`).** As `μ → 0⁺`, `lmStep J r μ` converges to the
minimum-norm Gauss–Newton step `WithLp.toLp 2 (-(J.pinv *ᵥ r.ofLp))`. -/
theorem tendsto_lmStep_nhdsWithin_zero {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun μ : ℝ ↦ lmStep J r μ) (𝓝[>] 0) (𝓝 (WithLp.toLp 2 (-(J.pinv *ᵥ r.ofLp)))) := by
  let evalLin : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun M ↦ -(Matrix.toEuclideanLin M r)
      map_add' := fun M₁ M₂ ↦ by simp [add_comm]
      map_smul' := fun c M ↦ by simp }
  have hlim := (evalLin.continuous_of_finiteDimensional.tendsto J.pinv).comp
    (Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero J)
  have hgoal : evalLin J.pinv = WithLp.toLp 2 (-(J.pinv *ᵥ r.ofLp)) := by
    apply (WithLp.ofLp_injective 2)
    rw [WithLp.ofLp_toLp]
    rfl
  rw [← hgoal]
  exact hlim.congr fun μ ↦ (lmStep_eq_neg_tikhonovMatrix J r μ).symm

/-- When `J.mulVec` is injective (full column rank), `J.pinv *ᵥ r.ofLp` coincides with the
classical Gauss–Newton formula `(Jᵀ * J)⁻¹ *ᵥ (Jᵀ *ᵥ r.ofLp)`. -/
theorem pinv_mulVec_eq_of_mulVec_injective {m n : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hJ : Function.Injective J.mulVec)
    (r : EuclideanSpace ℝ (Fin m)) :
    J.pinv *ᵥ r.ofLp = (Jᵀ * J)⁻¹ *ᵥ (Jᵀ *ᵥ r.ofLp) := by
  rw [Matrix.pinv_eq_of_mulVec_injective hJ, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mulVec_mulVec]

/-- **Full-column-rank Gauss–Newton limit (`μ → 0⁺`).** When `J.mulVec` is injective, `lmStep J r μ`
converges as `μ → 0⁺` to the classical Gauss–Newton step
`WithLp.toLp 2 (-((Jᵀ * J)⁻¹ *ᵥ (Jᵀ *ᵥ r.ofLp)))`. -/
theorem tendsto_lmStep_nhdsWithin_zero_of_mulVec_injective {m n : ℕ}
    {J : Matrix (Fin m) (Fin n) ℝ} (hJ : Function.Injective J.mulVec)
    (r : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun μ : ℝ ↦ lmStep J r μ) (𝓝[>] 0)
      (𝓝 (WithLp.toLp 2 (-((Jᵀ * J)⁻¹ *ᵥ (Jᵀ *ᵥ r.ofLp))))) := by
  rw [← pinv_mulVec_eq_of_mulVec_injective hJ r]
  exact tendsto_lmStep_nhdsWithin_zero J r

end NormalEquations

/-! ### 3. Quadratic predicted model, regularized optimality, and gain ratio -/

section TrustRegionModel

/-- Quadratic predicted model `P(d) = Φ(x) + (Jᵀ φ(x))ᵀ d + (1 / 2) dᵀ (Jᵀ J) d` of the nonlinear
least-squares objective around `x` with Jacobian matrix `J`. -/
noncomputable def lmPredModel {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  nlsObjective φ x + (Jᵀ *ᵥ (φ x).ofLp) ⬝ᵥ d.ofLp +
    (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ d.ofLp))

/-- Definitional formula for `Papers.arxiv_2411_06343.lmPredModel`. -/
theorem lmPredModel_def {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    lmPredModel φ x J d =
      nlsObjective φ x + (Jᵀ *ᵥ (φ x).ofLp) ⬝ᵥ d.ofLp +
        (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ ((Jᵀ * J) *ᵥ d.ofLp)) := rfl

@[simp, grind =]
theorem lmPredModel_zero {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ) :
    lmPredModel φ x J 0 = nlsObjective φ x := by
  simp [lmPredModel_def]

/-- **Linearized residual norm representation.** For every step `d`,
`lmPredModel φ x J d = (1 / 2) * ‖φ x + Matrix.toEuclideanLin J d‖ ^ 2`. -/
theorem lmPredModel_eq_half_norm_sq {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    lmPredModel φ x J d = (1 / 2 : ℝ) * ‖φ x + Matrix.toEuclideanLin J d‖ ^ 2 := by
  rw [lmPredModel_def, nlsObjective_def, norm_add_sq_real,
    dotProduct_transpose_mul_self_eq_norm_sq, real_euclidean_inner_eq_dotProduct,
    ofLp_toEuclideanLin, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  ring

/-- **Exact quadratic excess identity for the regularized Levenberg–Marquardt subproblem.** For
`0 < μ` and `d_* = lmStep J (φ x) μ`, every `d : EuclideanSpace ℝ (Fin n)` satisfies
`P(d) + (1 / 2) μ ‖d‖² = (P(d_*) + (1 / 2) μ ‖d_*‖²) + (1 / 2) ‖J (d - d_*)‖²`
`+ (1 / 2) μ ‖d - d_*‖²`. -/
theorem lmPredModel_add_reg_eq_add_norm_sub_sq {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ)
    {μ : ℝ} (hμ : 0 < μ) (d : EuclideanSpace ℝ (Fin n)) :
    lmPredModel φ x J d + (1 / 2 : ℝ) * μ * ‖d‖ ^ 2 =
      (lmPredModel φ x J (lmStep J (φ x) μ) +
        (1 / 2 : ℝ) * μ * ‖lmStep J (φ x) μ‖ ^ 2) +
        (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin J (d - lmStep J (φ x) μ)‖ ^ 2 +
        (1 / 2 : ℝ) * μ * ‖d - lmStep J (φ x) μ‖ ^ 2 := by
  set d₀ := lmStep J (φ x) μ
  set h := d - d₀
  have hd : d = d₀ + h := (add_sub_cancel d₀ d).symm
  have hlin : ⟪φ x + Matrix.toEuclideanLin J d₀, Matrix.toEuclideanLin J h⟫_ℝ +
      μ * ⟪d₀, h⟫_ℝ = 0 := by
    have hmul := lmNormalMatrix_mulVec_lmStep J (φ x) hμ
    rw [lmNormalMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    have h1 : ⟪φ x + Matrix.toEuclideanLin J d₀, Matrix.toEuclideanLin J h⟫_ℝ =
        (Jᵀ *ᵥ (φ x).ofLp + (Jᵀ * J) *ᵥ d₀.ofLp) ⬝ᵥ h.ofLp := by
      rw [real_euclidean_inner_eq_dotProduct, WithLp.ofLp_add, ofLp_toEuclideanLin,
        ofLp_toEuclideanLin, Matrix.dotProduct_mulVec, Matrix.add_vecMul,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    have h2 : μ * ⟪d₀, h⟫_ℝ = (μ • d₀.ofLp) ⬝ᵥ h.ofLp := by
      rw [real_euclidean_inner_eq_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [h1, h2, ← add_dotProduct]
    have hzero : Jᵀ *ᵥ (φ x).ofLp + (Jᵀ * J) *ᵥ d₀.ofLp + μ • d₀.ofLp = 0 := by
      rw [add_assoc, hmul, add_neg_cancel]
    rw [hzero, zero_dotProduct]
  have hsq1 : ‖φ x + Matrix.toEuclideanLin J d‖ ^ 2 =
      ‖φ x + Matrix.toEuclideanLin J d₀‖ ^ 2 +
        2 * ⟪φ x + Matrix.toEuclideanLin J d₀, Matrix.toEuclideanLin J h⟫_ℝ +
        ‖Matrix.toEuclideanLin J h‖ ^ 2 := by
    have hsplit : φ x + Matrix.toEuclideanLin J d =
        (φ x + Matrix.toEuclideanLin J d₀) + Matrix.toEuclideanLin J h := by
      rw [hd, map_add, add_assoc]
    rw [hsplit, norm_add_sq_real]
  have hsq2 : ‖d‖ ^ 2 = ‖d₀‖ ^ 2 + 2 * ⟪d₀, h⟫_ℝ + ‖h‖ ^ 2 := by
    conv_lhs => rw [hd]
    exact norm_add_sq_real d₀ h
  rw [lmPredModel_eq_half_norm_sq φ x J d, lmPredModel_eq_half_norm_sq φ x J d₀, hsq1, hsq2]
  linarith

/-- For `0 < μ`, `lmStep J (φ x) μ` is a global minimizer of the regularized quadratic model
`d ↦ lmPredModel φ x J d + (1 / 2) * μ * ‖d‖ ^ 2`. -/
theorem isLeast_lmPredModel_add_reg {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    IsLeast (Set.range fun d ↦ lmPredModel φ x J d + (1 / 2 : ℝ) * μ * ‖d‖ ^ 2)
      (lmPredModel φ x J (lmStep J (φ x) μ) +
        (1 / 2 : ℝ) * μ * ‖lmStep J (φ x) μ‖ ^ 2) := by
  refine ⟨⟨lmStep J (φ x) μ, rfl⟩, ?_⟩
  rintro _ ⟨d, rfl⟩
  dsimp only
  rw [lmPredModel_add_reg_eq_add_norm_sub_sq φ x J hμ d]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin J (d - lmStep J (φ x) μ)‖ ^ 2 +
      (1 / 2 : ℝ) * μ * ‖d - lmStep J (φ x) μ‖ ^ 2 := by positivity
  linarith

/-- **Unique global minimization of the regularized Levenberg–Marquardt subproblem.** For `0 < μ`,
`d` attains the minimum value of `d' ↦ lmPredModel φ x J d' + (1 / 2) * μ * ‖d'‖ ^ 2` if and only
if `d = lmStep J (φ x) μ`. -/
theorem lmPredModel_add_reg_eq_min_iff {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ)
    {μ : ℝ} (hμ : 0 < μ) (d : EuclideanSpace ℝ (Fin n)) :
    lmPredModel φ x J d + (1 / 2 : ℝ) * μ * ‖d‖ ^ 2 =
      lmPredModel φ x J (lmStep J (φ x) μ) +
        (1 / 2 : ℝ) * μ * ‖lmStep J (φ x) μ‖ ^ 2 ↔
      d = lmStep J (φ x) μ := by
  refine ⟨fun heq ↦ ?_, fun hd ↦ by rw [hd]⟩
  have hid := lmPredModel_add_reg_eq_add_norm_sub_sq φ x J hμ d
  rw [heq] at hid
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin J (d - lmStep J (φ x) μ)‖ ^ 2 := by
    positivity
  have h2 : 0 ≤ ‖d - lmStep J (φ x) μ‖ ^ 2 := sq_nonneg _
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

/-- **Exact predicted decrease identity.** For `0 < μ` and `d = lmStep J (φ x) μ`,
`lmPredModel φ x J d - nlsObjective φ x = -(1 / 2) * ‖Matrix.toEuclideanLin J d‖ ^ 2 - μ * ‖d‖ ^ 2`.
-/
theorem lmPredModel_lmStep_sub {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    let d := lmStep J (φ x) μ
    lmPredModel φ x J d - nlsObjective φ x =
      -(1 / 2 : ℝ) * ‖Matrix.toEuclideanLin J d‖ ^ 2 - μ * ‖d‖ ^ 2 := by
  intro d
  have hmul := lmNormalMatrix_mulVec_lmStep J (φ x) hμ
  have hg : Jᵀ *ᵥ (φ x).ofLp = -(lmNormalMatrix J μ *ᵥ d.ofLp) := by
    rw [hmul, neg_neg]
  have hdot : (Jᵀ *ᵥ (φ x).ofLp) ⬝ᵥ d.ofLp =
      -‖Matrix.toEuclideanLin J d‖ ^ 2 - μ * ‖d‖ ^ 2 := by
    rw [hg, neg_dotProduct, lmNormalMatrix_def, Matrix.add_mulVec, add_dotProduct,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm,
      dotProduct_transpose_mul_self_eq_norm_sq, dotProduct_comm d.ofLp,
      ← real_euclidean_inner_eq_dotProduct, real_inner_self_eq_norm_sq]
    ring
  rw [lmPredModel_def, hdot, dotProduct_transpose_mul_self_eq_norm_sq]
  ring

/-- **Strict predicted decrease at non-stationary points.** Whenever `0 < μ` and
`Jᵀ *ᵥ (φ x).ofLp ≠ 0`, the predicted model strictly decreases:
`lmPredModel φ x J (lmStep J (φ x) μ) - nlsObjective φ x < 0`. -/
theorem lmPredModel_lmStep_sub_lt_zero {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ)
    {μ : ℝ} (hμ : 0 < μ) (hg : Jᵀ *ᵥ (φ x).ofLp ≠ 0) :
    lmPredModel φ x J (lmStep J (φ x) μ) - nlsObjective φ x < 0 := by
  have hd_ne : lmStep J (φ x) μ ≠ 0 := mt (lmStep_eq_zero_iff hμ).mp hg
  have hd_pos : 0 < ‖lmStep J (φ x) μ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hJ_nn : 0 ≤ (1 / 2 : ℝ) * ‖Matrix.toEuclideanLin J (lmStep J (φ x) μ)‖ ^ 2 := by
    positivity
  have hsub := lmPredModel_lmStep_sub φ x J hμ
  dsimp only at hsub
  rw [hsub]
  nlinarith

/-- Trust-region gain ratio `ξ = (Φ(x + d) - Φ(x)) / (P(d) - Φ(x))` for `d = lmStep J (φ x) μ`. -/
noncomputable def lmGainRatio {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) : ℝ :=
  let d := lmStep J (φ x) μ
  (nlsObjective φ (x + d) - nlsObjective φ x) /
    (lmPredModel φ x J d - nlsObjective φ x)

/-- Definitional formula for `Papers.arxiv_2411_06343.lmGainRatio`. -/
theorem lmGainRatio_def {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    lmGainRatio φ x J μ =
      (nlsObjective φ (x + lmStep J (φ x) μ) - nlsObjective φ x) /
        (lmPredModel φ x J (lmStep J (φ x) μ) - nlsObjective φ x) := rfl

/-- On an affine residual `φ(y) = A y + b`, the quadratic predicted model `lmPredModel φ x A d`
equals the exact nonlinear least-squares objective `nlsObjective φ (x + d)` for every `x` and `d`.
-/
theorem lmPredModel_affine_eq_nlsObjective {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) :
    lmPredModel (fun y ↦ Matrix.toEuclideanLin A y + b) x A d =
      nlsObjective (fun y ↦ Matrix.toEuclideanLin A y + b) (x + d) := by
  rw [lmPredModel_eq_half_norm_sq, nlsObjective_def, map_add]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) (by abel)

/-- **Unit gain ratio on affine least-squares problems.** For every affine residual
`φ(y) = Matrix.toEuclideanLin A y + b`, `0 < μ`, and non-stationary point
`Aᵀ *ᵥ (Matrix.toEuclideanLin A x + b).ofLp ≠ 0`, the gain ratio equals `1`. -/
theorem lmGainRatio_affine_eq_one {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ)
    (hg : Aᵀ *ᵥ (Matrix.toEuclideanLin A x + b).ofLp ≠ 0) :
    lmGainRatio (fun y ↦ Matrix.toEuclideanLin A y + b) x A μ = 1 := by
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun y ↦ Matrix.toEuclideanLin A y + b
  have hne : (lmPredModel φ x A (lmStep A (φ x) μ) - nlsObjective φ x) ≠ 0 :=
    (lmPredModel_lmStep_sub_lt_zero φ x A hμ hg).ne
  rw [lmGainRatio_def, lmPredModel_affine_eq_nlsObjective A b x]
  exact div_self (by rwa [lmPredModel_affine_eq_nlsObjective A b x] at hne)

end TrustRegionModel

/-! ### 4. Trust-region damping update, trajectories, and Algorithm 1 discrepancy analysis -/

section AlgorithmFlow

/-- Trust-region damping update rule: `10 * μ` when `ξ < 1 / 4`, `μ` when `1 / 4 ≤ ξ ≤ 3 / 4`, and
`(1 / 10) * μ` when `3 / 4 < ξ`. -/
noncomputable def lmDampingUpdate (μ ξ : ℝ) : ℝ :=
  if ξ < (1 / 4 : ℝ) then 10 * μ else if ξ ≤ (3 / 4 : ℝ) then μ else (1 / 10 : ℝ) * μ

/-- Definitional formula for `Papers.arxiv_2411_06343.lmDampingUpdate`. -/
theorem lmDampingUpdate_def (μ ξ : ℝ) :
    lmDampingUpdate μ ξ =
      if ξ < (1 / 4 : ℝ) then 10 * μ else if ξ ≤ (3 / 4 : ℝ) then μ else (1 / 10 : ℝ) * μ := rfl

/-- When `ξ < 1 / 4`, `lmDampingUpdate μ ξ` increases the damping parameter to `10 * μ`. -/
theorem lmDampingUpdate_of_lt (μ : ℝ) {ξ : ℝ} (hξ : ξ < (1 / 4 : ℝ)) :
    lmDampingUpdate μ ξ = 10 * μ := by
  rw [lmDampingUpdate_def]
  split_ifs
  exact rfl

/-- When `1 / 4 ≤ ξ ≤ 3 / 4`, `lmDampingUpdate μ ξ` leaves the damping parameter `μ` unchanged. -/
theorem lmDampingUpdate_of_mem_Icc (μ : ℝ) {ξ : ℝ} (h₁ : (1 / 4 : ℝ) ≤ ξ)
    (h₂ : ξ ≤ (3 / 4 : ℝ)) :
    lmDampingUpdate μ ξ = μ := by
  rw [lmDampingUpdate_def]
  split_ifs with hlt
  · linarith
  · rfl

/-- When `3 / 4 < ξ`, `lmDampingUpdate μ ξ` reduces the damping parameter to `(1 / 10) * μ`. -/
theorem lmDampingUpdate_of_gt (μ : ℝ) {ξ : ℝ} (hξ : (3 / 4 : ℝ) < ξ) :
    lmDampingUpdate μ ξ = (1 / 10 : ℝ) * μ := by
  rw [lmDampingUpdate_def]
  split_ifs with hlt hle
  · linarith
  · linarith
  · rfl

/-- `lmDampingUpdate` strictly preserves positivity of the damping parameter `0 < μ`. -/
theorem lmDampingUpdate_pos {μ : ℝ} (hμ : 0 < μ) (ξ : ℝ) :
    0 < lmDampingUpdate μ ξ := by
  rw [lmDampingUpdate_def]
  split_ifs <;> positivity

/-- State `(x, μ)` of the adaptive Levenberg–Marquardt iteration on `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure LMState (n : ℕ) where
  /-- Current parameter vector `x ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current positive damping parameter `μ ∈ ℝ`. -/
  μ : ℝ

/-- Single step of the adaptive Levenberg–Marquardt algorithm: computes `d = lmStep (J s.x) (φ s.x)
s.μ`, updates `x ↦ s.x + d`, and updates `μ` via `lmDampingUpdate` and `lmGainRatio`. -/
noncomputable def lmIterStep {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (s : LMState n) : LMState n :=
  { x := s.x + lmStep (J s.x) (φ s.x) s.μ
    μ := lmDampingUpdate s.μ (lmGainRatio φ s.x (J s.x) s.μ) }

/-- Definitional formula for `Papers.arxiv_2411_06343.lmIterStep`. -/
theorem lmIterStep_def {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (s : LMState n) :
    lmIterStep φ J s =
      { x := s.x + lmStep (J s.x) (φ s.x) s.μ
        μ := lmDampingUpdate s.μ (lmGainRatio φ s.x (J s.x) s.μ) } := rfl

@[simp, grind =]
theorem lmIterStep_x {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (s : LMState n) :
    (lmIterStep φ J s).x = s.x + lmStep (J s.x) (φ s.x) s.μ := rfl

@[simp, grind =]
theorem lmIterStep_mu {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (s : LMState n) :
    (lmIterStep φ J s).μ = lmDampingUpdate s.μ (lmGainRatio φ s.x (J s.x) s.μ) := rfl

/-- Trajectory `k ↦ (x_k, μ_k)` of the adaptive Levenberg–Marquardt algorithm initialized at
`(x₀, μ₀)`. -/
noncomputable def lmTrajectory {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) : ℕ → LMState n
  | 0 => ⟨x₀, μ₀⟩
  | k + 1 => lmIterStep φ J (lmTrajectory φ J x₀ μ₀ k)

@[simp, grind =]
theorem lmTrajectory_zero {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) :
    lmTrajectory φ J x₀ μ₀ 0 = ⟨x₀, μ₀⟩ := rfl

@[simp, grind =]
theorem lmTrajectory_succ {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (μ₀ : ℝ) (k : ℕ) :
    lmTrajectory φ J x₀ μ₀ (k + 1) = lmIterStep φ J (lmTrajectory φ J x₀ μ₀ k) := rfl

/-- Every iterate of `lmTrajectory` maintains a strictly positive damping parameter whenever
`0 < μ₀` (guaranteeing positive definiteness and nonsingularity of `lmNormalMatrix` at every step).
-/
theorem lmTrajectory_mu_pos {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (k : ℕ) :
    0 < (lmTrajectory φ J x₀ μ₀ k).μ := by
  induction k with
  | zero => exact hμ₀
  | succ k ih => exact lmDampingUpdate_pos ih _

/-- Single step `x ↦ x + lmStep (J x) (φ x) μ` of the constant-damping Levenberg–Marquardt
iteration with Jacobian map `J`. -/
noncomputable def lmConstStep {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + lmStep (J x) (φ x) μ

/-- Definitional formula for `Papers.arxiv_2411_06343.lmConstStep`. -/
theorem lmConstStep_def {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lmConstStep φ J μ x = x + lmStep (J x) (φ x) μ := rfl

/-- Constant-damping Levenberg–Marquardt trajectory `x_{k+1} = x_k + lmStep (J x_k) (φ x_k) μ`
initialized at `x₀`. -/
noncomputable def lmConstTrajectory {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => lmConstStep φ J μ (lmConstTrajectory φ J x₀ μ k)

@[simp, grind =]
theorem lmConstTrajectory_zero {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    lmConstTrajectory φ J x₀ μ 0 = x₀ := rfl

@[simp, grind =]
theorem lmConstTrajectory_succ {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (μ : ℝ) (k : ℕ) :
    lmConstTrajectory φ J x₀ μ (k + 1) =
      lmConstStep φ J μ (lmConstTrajectory φ J x₀ μ k) := rfl

/-- **Exact one-step linear error contraction for constant-damping Levenberg–Marquardt.** On a
consistent linear residual `φ(y) = A (y - x_star)` with `0 < μ`, one step updates the error via
`lmConstStep φ (fun _ ↦ A) μ x - x_star = (μ • (lmNormalMatrix A μ)⁻¹).toEuclideanLin (x - x_star)`.
-/
theorem lmConstStep_linear_sub {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x_star x : EuclideanSpace ℝ (Fin n))
    {μ : ℝ} (hμ : 0 < μ) :
    lmConstStep (fun y ↦ Matrix.toEuclideanLin A (y - x_star)) (fun _ ↦ A) μ x - x_star =
      Matrix.toEuclideanLin (μ • (lmNormalMatrix A μ)⁻¹) (x - x_star) := by
  have hdet : IsUnit (lmNormalMatrix A μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lmNormalMatrix A hμ)
  have hmat : (1 : Matrix (Fin n) (Fin n) ℝ) - (lmNormalMatrix A μ)⁻¹ * (Aᵀ * A) =
      μ • (lmNormalMatrix A μ)⁻¹ := by
    calc (1 : Matrix (Fin n) (Fin n) ℝ) - (lmNormalMatrix A μ)⁻¹ * (Aᵀ * A)
        = (lmNormalMatrix A μ)⁻¹ * lmNormalMatrix A μ - (lmNormalMatrix A μ)⁻¹ * (Aᵀ * A) := by
            rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (lmNormalMatrix A μ)⁻¹ * (lmNormalMatrix A μ - Aᵀ * A) := (Matrix.mul_sub _ _ _).symm
      _ = μ • (lmNormalMatrix A μ)⁻¹ := by
            rw [lmNormalMatrix_def, add_sub_cancel_left, Matrix.mul_smul, Matrix.mul_one]
  apply (WithLp.ofLp_injective 2)
  rw [lmConstStep_def, add_sub_right_comm, WithLp.ofLp_add, lmStep_def, WithLp.ofLp_toLp,
    ofLp_toEuclideanLin, ofLp_toEuclideanLin]
  calc (x - x_star).ofLp + -((lmNormalMatrix A μ)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ (x - x_star).ofLp)))
      = 1 *ᵥ (x - x_star).ofLp -
          ((lmNormalMatrix A μ)⁻¹ * (Aᵀ * A)) *ᵥ (x - x_star).ofLp := by
          rw [Matrix.one_mulVec, ← sub_eq_add_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
    _ = (1 - (lmNormalMatrix A μ)⁻¹ * (Aᵀ * A)) *ᵥ (x - x_star).ofLp :=
          (Matrix.sub_mulVec _ _ _).symm
    _ = (μ • (lmNormalMatrix A μ)⁻¹) *ᵥ (x - x_star).ofLp := by rw [hmat]

/-- **Closed-form linear error trajectory for constant-damping Levenberg–Marquardt.** On
`φ(y) = A (y - x_star)` with `0 < μ`, the error at iteration `k` is
`((μ • (lmNormalMatrix A μ)⁻¹) ^ k).toEuclideanLin (x₀ - x_star)`. -/
theorem lmConstTrajectory_linear_sub {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x_star x₀ : EuclideanSpace ℝ (Fin n))
    {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    lmConstTrajectory (fun y ↦ Matrix.toEuclideanLin A (y - x_star)) (fun _ ↦ A) x₀ μ k - x_star =
      Matrix.toEuclideanLin ((μ • (lmNormalMatrix A μ)⁻¹) ^ k) (x₀ - x_star) := by
  induction k with
  | zero =>
      simp [Matrix.toEuclideanLin]
  | succ k ih =>
      rw [lmConstTrajectory_succ, lmConstStep_linear_sub A x_star _ hμ, ih, pow_succ',
        Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

/-! ### 5. Algorithm 1 line 127 sign and symbol discrepancy counterexamples -/

/-- Reversed-numerator gain ratio `(Φ(x) - Φ(x + d)) / (P(d) - Φ(x))` corresponding to the
reversed difference `x_k - x_{k+1}` printed in Algorithm 1 line 127. -/
noncomputable def alg1ReversedGainRatio {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) : ℝ :=
  let d := lmStep J (φ x) μ
  (nlsObjective φ x - nlsObjective φ (x + d)) /
    (lmPredModel φ x J d - nlsObjective φ x)

/-- Definitional formula for `Papers.arxiv_2411_06343.alg1ReversedGainRatio`. -/
theorem alg1ReversedGainRatio_def {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    alg1ReversedGainRatio φ x J μ =
      (nlsObjective φ x - nlsObjective φ (x + lmStep J (φ x) μ)) /
        (lmPredModel φ x J (lmStep J (φ x) μ) - nlsObjective φ x) := rfl

/-- `alg1ReversedGainRatio` is the exact negation of `lmGainRatio` everywhere. -/
theorem alg1ReversedGainRatio_eq_neg_lmGainRatio {n m : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    alg1ReversedGainRatio φ x J μ = -lmGainRatio φ x J μ := by
  rw [alg1ReversedGainRatio_def, lmGainRatio_def]
  ring

/-- **Universal affine discrepancy between Equation (4) and Algorithm 1 line 127.** On every
affine least-squares problem `φ(y) = Matrix.toEuclideanLin A y + b` with `0 < μ` and
`Aᵀ *ᵥ (φ x).ofLp ≠ 0`, Equation (4) gives `lmGainRatio = 1 > 3 / 4` and shrinks damping to
`(1 / 10) * μ`, whereas Algorithm 1 line 127's reversed numerator gives
`alg1ReversedGainRatio = -1 < 1 / 4` and inflates damping to `10 * μ`. -/
theorem lmDampingUpdate_affine_discrepancy {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ)
    (hg : Aᵀ *ᵥ (Matrix.toEuclideanLin A x + b).ofLp ≠ 0) :
    let φ := fun y ↦ Matrix.toEuclideanLin A y + b
    lmGainRatio φ x A μ = 1 ∧
      (3 / 4 : ℝ) < lmGainRatio φ x A μ ∧
      lmDampingUpdate μ (lmGainRatio φ x A μ) = (1 / 10 : ℝ) * μ ∧
      alg1ReversedGainRatio φ x A μ = -1 ∧
      alg1ReversedGainRatio φ x A μ < (1 / 4 : ℝ) ∧
      lmDampingUpdate μ (alg1ReversedGainRatio φ x A μ) = 10 * μ ∧
      lmDampingUpdate μ (lmGainRatio φ x A μ) ≠
        lmDampingUpdate μ (alg1ReversedGainRatio φ x A μ) := by
  intro φ
  have hgain : lmGainRatio φ x A μ = 1 := lmGainRatio_affine_eq_one A b x hμ hg
  have hrev : alg1ReversedGainRatio φ x A μ = -1 := by
    rw [alg1ReversedGainRatio_eq_neg_lmGainRatio, hgain]
  have hgt : (3 / 4 : ℝ) < lmGainRatio φ x A μ := by linarith
  have hlt : alg1ReversedGainRatio φ x A μ < (1 / 4 : ℝ) := by linarith
  have hupd1 : lmDampingUpdate μ (lmGainRatio φ x A μ) = (1 / 10 : ℝ) * μ :=
    lmDampingUpdate_of_gt μ hgt
  have hupd2 : lmDampingUpdate μ (alg1ReversedGainRatio φ x A μ) = 10 * μ :=
    lmDampingUpdate_of_lt μ hlt
  refine ⟨hgain, hgt, hupd1, hrev, hlt, hupd2, ?_⟩
  rw [hupd1, hupd2]
  linarith

/-- **Concrete `2 × 2` full-rank witness for the Algorithm 1 line 127 sign discrepancy.** There
exist an invertible non-diagonal `2 × 2` matrix `A`, shift `b`, initial point `x₀`, and damping
`μ₀ = 1 > 0` with `Aᵀ *ᵥ (A x₀ + b).ofLp ≠ 0` such that `lmGainRatio = 1` reduces `μ` to `1 / 10`
while `alg1ReversedGainRatio = -1` inflates `μ` to `10`. -/
theorem exists_fin_two_gainRatio_discrepancy :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b x₀ : EuclideanSpace ℝ (Fin 2)) (μ₀ : ℝ),
      0 < μ₀ ∧
        IsUnit A ∧
        Aᵀ *ᵥ (Matrix.toEuclideanLin A x₀ + b).ofLp ≠ 0 ∧
        lmGainRatio (fun y ↦ Matrix.toEuclideanLin A y + b) x₀ A μ₀ = 1 ∧
        lmDampingUpdate μ₀ (lmGainRatio (fun y ↦ Matrix.toEuclideanLin A y + b) x₀ A μ₀) =
          1 / 10 ∧
        alg1ReversedGainRatio (fun y ↦ Matrix.toEuclideanLin A y + b) x₀ A μ₀ = -1 ∧
        lmDampingUpdate μ₀
          (alg1ReversedGainRatio (fun y ↦ Matrix.toEuclideanLin A y + b) x₀ A μ₀) = 10 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![0, 1]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : A.det = 2 := by
      simp [A, Matrix.det_fin_two]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hg : Aᵀ *ᵥ (Matrix.toEuclideanLin A x₀ + b).ofLp ≠ 0 := by
    intro h0
    have h00 : (Aᵀ *ᵥ (Matrix.toEuclideanLin A x₀ + b).ofLp) 0 = 0 := congrFun h0 0
    simp [A, b, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h00
    norm_num at h00
  obtain ⟨hgain, _, hupd1, hrev, _, hupd2, _⟩ :=
    lmDampingUpdate_affine_discrepancy A b x₀ zero_lt_one hg
  refine ⟨A, b, x₀, 1, zero_lt_one, hA_unit, hg, hgain, ?_, hrev, ?_⟩
  · simpa using hupd1
  · simpa using hupd2

/-- **Concrete `m = 1, n = 1` witness for the literal `φ` vs `Φ` formula in Algorithm 1 line 127.**
For the scalar linear residual `φ = id` on `EuclideanSpace ℝ (Fin 1)` (`J = 1`), initial iterate
`x₀ = (2)`, and `μ₀ = 1`, the step is `d₀ = (-1)` (`x₁ = (1)`) with `P(d₀) = 1 / 2`: Equation (4)
yields `lmGainRatio = 1 > 3 / 4` (updating `μ₁ = 1 / 10`), whereas evaluating the literal scalar
expression `(φ(x₀)_0 - φ(x₁)_0) / (P(d₀) - φ(x₀)_0)` from Algorithm 1 line 127 yields
`-2 / 3 < 1 / 4` (updating `μ₁ = 10`). -/
theorem fin_one_literal_phi_gainRatio_discrepancy :
    let φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let J : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(2 : ℝ)]
    let μ₀ : ℝ := 1
    let d₀ := lmStep J (φ x₀) μ₀
    let ξ_literal := (φ x₀ 0 - φ (x₀ + d₀) 0) / (lmPredModel φ x₀ J d₀ - φ x₀ 0)
    d₀ = WithLp.toLp 2 ![(-1 : ℝ)] ∧
      lmPredModel φ x₀ J d₀ = 1 / 2 ∧
      lmGainRatio φ x₀ J μ₀ = 1 ∧
      lmDampingUpdate μ₀ (lmGainRatio φ x₀ J μ₀) = 1 / 10 ∧
      ξ_literal = -2 / 3 ∧
      ξ_literal < 1 / 4 ∧
      lmDampingUpdate μ₀ ξ_literal = 10 := by
  intro φ J x₀ μ₀ d₀ ξ_literal
  have hd₀ : d₀ = WithLp.toLp 2 ![(-1 : ℝ)] := by
    symm
    rw [← eq_lmStep_iff (J := J) (r := φ x₀) (μ := μ₀) zero_lt_one]
    ext i; fin_cases i
    simp [lmNormalMatrix_def, J, φ, x₀, μ₀, Matrix.mulVec, dotProduct]
    norm_num
  have hP : lmPredModel φ x₀ J d₀ = 1 / 2 := by
    rw [lmPredModel_eq_half_norm_sq, hd₀, EuclideanSpace.norm_sq_eq]
    simp [φ, J, x₀, Matrix.toEuclideanLin]; norm_num
  have hg : Jᵀ *ᵥ (Matrix.toEuclideanLin J x₀ + 0).ofLp ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 0
    simp [J, x₀, Matrix.toEuclideanLin] at h00
  have hgain : lmGainRatio φ x₀ J μ₀ = 1 := by
    have haff := lmGainRatio_affine_eq_one J 0 x₀ (μ := μ₀) zero_lt_one hg
    have hφ : (fun y ↦ Matrix.toEuclideanLin J y + 0) = φ := by
      ext y i; simp [J, φ, Matrix.toEuclideanLin]
    rwa [hφ] at haff
  have hupd_gain : lmDampingUpdate μ₀ (lmGainRatio φ x₀ J μ₀) = 1 / 10 := by
    rw [hgain, lmDampingUpdate_of_gt μ₀ (by norm_num)]; simp [μ₀]
  have hξ : ξ_literal = -2 / 3 := by
    dsimp [ξ_literal]; rw [hP, hd₀]; simp [φ, x₀]; norm_num
  have hξ_lt : ξ_literal < 1 / 4 := by rw [hξ]; norm_num
  have hupd_ξ : lmDampingUpdate μ₀ ξ_literal = 10 := by
    rw [lmDampingUpdate_of_lt μ₀ hξ_lt]; simp [μ₀]
  exact ⟨hd₀, hP, hgain, hupd_gain, hξ, hξ_lt, hupd_ξ⟩

end AlgorithmFlow

end Papers.arxiv_2411_06343
