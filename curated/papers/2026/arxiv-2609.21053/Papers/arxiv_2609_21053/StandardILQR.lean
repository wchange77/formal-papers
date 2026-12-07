module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Haas-Heger and Jur van den Berg,
   "Square Root Gauss-Newton iLQR", arXiv:2609.21053 (v1), https://arxiv.org/abs/2609.21053v1.
   Original paper copyright (c) 2026 Maximilian Haas-Heger and Jur van den Berg, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2609_21053.ProblemAndBellman
public import Papers.arxiv_2609_21053.GaussNewtonApproximation
public import Papers.arxiv_2609_21053.BlockCholeskyQR

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Standard Gauss-Newton iLQR Backward Pass, Forward Pass, and Line-Search Properties

Formalization of the standard Gauss-Newton iterative Linear Quadratic Regulator (iLQR) backward
pass, closed-form optimal feedback policy, Riccati cost-to-go recursion, inductive positive
semidefiniteness, and forward-pass line-search properties from Maximilian Haas-Heger and Jur van den
Berg, *Square Root Gauss-Newton iLQR* (`arXiv:2609.21053v1`):

1. **Action-value matrix and Bellman quadratic identity**: `actionValueMatrix`, symmetry,
   positive semidefiniteness, strict positive definiteness of the control Hessian block
   `finBlock₀₀ Q_t`, and the exact Bellman quadratic decomposition along linearized dynamics.
2. **Closed-form optimal feedback gain and Riccati update**: `standardFeedbackGain` and
   `standardRiccatiStep`, Schur-complement equivalence, exact completion of squares
   `actionValue_quadratic_completion`, global `IsLeast` optimality and uniqueness of
   `δu* = -L_t [δx_t; 1]`, and positive semidefiniteness of `S_t` via `block_cholesky_schur`.
3. **Full Gauss-Newton iLQR backward pass and inductive PSD**: downward recursion
   `standardBackwardS`, `standardBackwardQ`, and `standardBackwardL` from `S_ℓ = CTerm` to `t = 0`,
   inductive positive semidefiniteness of `S_t` and `Q_t`, and specialization to Gauss-Newton
   residual matrices with full-column-rank control Jacobians.
4. **Forward pass, quadratic-model line search, and Armijo sufficient decrease**: nonlinear
   forward rollout `ilqrForwardState` and `ilqrForwardControl` recovering the nominal trajectory
   at `α = 0`, linearized forward rollout `linForwardState` and `linForwardControl`, directional
   derivative `ilqrDirectionalDeriv`, the exact quadratic cost-change identity in `α` with
   global minimum at `α = 1`, accumulation of `d` in `(S_0)_{last, last}` under zero constant cost
   terms, and existence of an Armijo backtracking interval `(0, α₀)`.

## Main declarations

- `actionValueMatrix`, `actionValueMatrix_def`, `actionValueMatrix_apply`,
  `isSymm_actionValueMatrix`, `posSemidef_actionValueMatrix`,
  `posDef_finBlock₀₀_actionValueMatrix`, `bellman_actionValue_quadratic`,
  `bellman_actionValue_quadratic_gaussNewton`.
- `standardFeedbackGain`, `standardFeedbackGain_def`, `standardFeedbackGain_apply`,
  `standardRiccatiStep`, `standardRiccatiStep_def`, `standardRiccatiStep_apply`,
  `standardRiccatiStep_eq_schurComplement`, `isSymm_standardRiccatiStep`,
  `posSemidef_standardRiccatiStep`, `actionValue_quadratic_completion`,
  `actionValue_quadratic_at_optimal`, `isLeast_actionValue_quadratic`,
  `unique_minimizer_actionValue_quadratic`.
- `standardBackwardS`, `standardBackwardS_def`, `standardBackwardS_self`,
  `standardBackwardS_of_ge`, `standardBackwardS_of_lt`,
  `standardBackwardQ`, `standardBackwardQ_def`, `standardBackwardQ_apply`,
  `standardBackwardL`, `standardBackwardL_def`, `standardBackwardL_apply`,
  `standardBackwardS_posSemidef`, `gaussNewtonBackwardS_posSemidef`.
- `ilqrForwardState`, `ilqrForwardControl`, `ilqrForwardState_zero_of_feasible`,
  `ilqrForwardControl_zero_of_feasible`, `trajectoryCost_ilqrForwardControl_zero`,
  `linForwardState`, `linForwardControl`, `quadModelTrajectoryCost`, `ilqrDirectionalDeriv`,
  `ilqrDirectionalDeriv_nonpos`, `quadModelTrajectoryCost_sub_nominal`,
  `quadModelTrajectoryCost_one_le`, `hasDerivAt_quadModelTrajectoryCost_zero`,
  `deriv_quadModelTrajectoryCost_zero`, `standardBackwardS_last_last_of_zero_const`,
  `exists_armijo_step_of_hasDerivAt`, `exists_pow_half_armijo_step`.

## Source correspondence

In `source.tex` (`arXiv:2609.21053v1`):
- Backward pass action-value matrix and Bellman quadratic expansion: `actionValueMatrix`,
  `isSymm_actionValueMatrix`, `posSemidef_actionValueMatrix`,
  `posDef_finBlock₀₀_actionValueMatrix`, `bellman_actionValue_quadratic`,
  `bellman_actionValue_quadratic_gaussNewton`.
- Optimal feedback gain and Riccati recursion:
  `standardFeedbackGain`, `standardRiccatiStep`, `standardRiccatiStep_eq_schurComplement`,
  `isSymm_standardRiccatiStep`, `posSemidef_standardRiccatiStep`,
  `actionValue_quadratic_completion`, `actionValue_quadratic_at_optimal`,
  `isLeast_actionValue_quadratic`, `unique_minimizer_actionValue_quadratic`.
- Inductive positive semidefiniteness of `S_t` and `Q_t`:
  `standardBackwardS`, `standardBackwardQ`, `standardBackwardL`,
  `standardBackwardS_posSemidef`, `gaussNewtonBackwardS_posSemidef`.
- Forward pass, quadratic cost model in `α`, directional derivative `d`, and Armijo line search
  (`\label{sec:forwardpass}`, and footnotes on the quadratic model and
  zero-constant accumulation in `S_0`): `ilqrForwardState`, `ilqrForwardControl`,
  `ilqrForwardState_zero_of_feasible`, `ilqrForwardControl_zero_of_feasible`,
  `trajectoryCost_ilqrForwardControl_zero`, `linForwardState`, `linForwardControl`,
  `quadModelTrajectoryCost`, `ilqrDirectionalDeriv`, `ilqrDirectionalDeriv_nonpos`,
  `quadModelTrajectoryCost_sub_nominal`, `quadModelTrajectoryCost_one_le`,
  `hasDerivAt_quadModelTrajectoryCost_zero`, `deriv_quadModelTrajectoryCost_zero`,
  `standardBackwardS_last_last_eq`, `standardBackwardS_last_last_of_zero_const`,
  `exists_armijo_step_of_hasDerivAt`, `exists_pow_half_armijo_step`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix PaperLib Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2609_21053

/-! ### 1. Action-Value Matrix and Bellman Quadratic Identity -/

section ActionValueMatrix

variable {m n : ℕ}
  (C : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ)
  (F : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
  (SNext : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

/-- Augmented action-value matrix
`Q_t = C_t + F_tᵀ * S_{t + 1} * F_t ∈ ℝ^{(m + (n + 1)) × (m + (n + 1))}` combining the stage
augmented cost matrix `C_t` with the backward-propagated cost-to-go matrix `S_{t + 1}` along the
linearized augmented dynamics `F_t`. -/
@[expose] def actionValueMatrix : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ :=
  C + Fᵀ * SNext * F

/-- Definitional expansion of `actionValueMatrix`. -/
theorem actionValueMatrix_def : actionValueMatrix C F SNext = C + Fᵀ * SNext * F := rfl

/-- Entrywise evaluation of `actionValueMatrix`. -/
@[simp, grind =]
theorem actionValueMatrix_apply (i j : Fin (m + (n + 1))) :
    actionValueMatrix C F SNext i j = (C + Fᵀ * SNext * F) i j := rfl

/-- Symmetry of `actionValueMatrix C F SNext` whenever `C` and `SNext` are symmetric. -/
theorem isSymm_actionValueMatrix {C} {SNext} (hC : C.IsSymm) (hS : SNext.IsSymm) :
    (actionValueMatrix C F SNext).IsSymm := by
  rw [Matrix.IsSymm, actionValueMatrix_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hC.eq, hS.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `actionValueMatrix C F SNext` whenever `C` and `SNext` are
positive semidefinite. -/
theorem posSemidef_actionValueMatrix {C} {SNext} (hC : C.PosSemidef) (hS : SNext.PosSemidef) :
    (actionValueMatrix C F SNext).PosSemidef := by
  rw [actionValueMatrix_def]
  exact hC.add (by simpa using hS.conjTranspose_mul_mul_same F)

/-- Block decomposition of the top-left `m × m` control Hessian block `finBlock₀₀` of
`actionValueMatrix C F SNext`. -/
theorem finBlock₀₀_actionValueMatrix :
    finBlock₀₀ (actionValueMatrix C F SNext) =
      finBlock₀₀ C +
        (F.submatrix id (Fin.castAdd (n + 1)))ᵀ * SNext *
          (F.submatrix id (Fin.castAdd (n + 1))) := by
  ext i j
  simp [actionValueMatrix_def, finBlock₀₀_def, Matrix.mul_apply, Matrix.mul_assoc]

/-- If `finBlock₀₀ C` is positive definite and `SNext` is positive semidefinite, then
`finBlock₀₀ (actionValueMatrix C F SNext)` is positive definite. -/
theorem posDef_finBlock₀₀_actionValueMatrix {C} {SNext}
    (hC₀₀ : (finBlock₀₀ C).PosDef) (hS : SNext.PosSemidef) :
    (finBlock₀₀ (actionValueMatrix C F SNext)).PosDef := by
  rw [finBlock₀₀_actionValueMatrix]
  exact hC₀₀.add_posSemidef
    (by simpa using hS.conjTranspose_mul_mul_same (F.submatrix id (Fin.castAdd (n + 1))))

/-- Quadratic-form expansion of `actionValueMatrix C F SNext` on any augmented vector `w`. -/
theorem dotProduct_actionValueMatrix_mulVec (w : Fin (m + (n + 1)) → ℝ) :
    w ⬝ᵥ (actionValueMatrix C F SNext *ᵥ w) =
      w ⬝ᵥ (C *ᵥ w) + (F *ᵥ w) ⬝ᵥ (SNext *ᵥ (F *ᵥ w)) := by
  rw [actionValueMatrix_def, Matrix.add_mulVec, dotProduct_add]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]

/-- **Bellman action-value quadratic identity**: evaluating `(1 / 2) * [δu; δx; 1]ᵀ Q_t [δu; δx; 1]`
splits into the stage quadratic cost plus the propagated quadratic cost-to-go along `F_t`. -/
theorem bellman_actionValue_quadratic
    (δu : EuclideanSpace ℝ (Fin m)) (δx : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) *
        (augControlStateVec δu δx 1 ⬝ᵥ
          (actionValueMatrix C F SNext *ᵥ augControlStateVec δu δx 1)) =
      (1 / 2 : ℝ) * (augControlStateVec δu δx 1 ⬝ᵥ (C *ᵥ augControlStateVec δu δx 1)) +
        (1 / 2 : ℝ) *
          ((F *ᵥ augControlStateVec δu δx 1) ⬝ᵥ
            (SNext *ᵥ (F *ᵥ augControlStateVec δu δx 1))) := by
  rw [dotProduct_actionValueMatrix_mulVec, mul_add]

/-- Gauss-Newton specialization of `bellman_actionValue_quadratic` for `C = Rᵀ W R` and
`F = augDynamicsMatrix A B`. -/
theorem bellman_actionValue_quadratic_gaussNewton {k : ℕ}
    (R : Matrix (Fin k) (Fin (m + (n + 1))) ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (δu : EuclideanSpace ℝ (Fin m)) (δx : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) *
        (augControlStateVec δu δx 1 ⬝ᵥ
          (actionValueMatrix (gaussNewtonCostMatrix R W) (augDynamicsMatrix A B) SNext *ᵥ
            augControlStateVec δu δx 1)) =
      (1 / 2 : ℝ) *
          ((R *ᵥ augControlStateVec δu δx 1) ⬝ᵥ (W *ᵥ (R *ᵥ augControlStateVec δu δx 1))) +
        (1 / 2 : ℝ) *
          (augStateVec (B.toEuclideanLin δu + A.toEuclideanLin δx) 1 ⬝ᵥ
            (SNext *ᵥ augStateVec (B.toEuclideanLin δu + A.toEuclideanLin δx) 1)) := by
  rw [bellman_actionValue_quadratic, dotProduct_gaussNewtonCostMatrix_mulVec,
    augDynamicsMatrix_mulVec_augControlStateVec]

end ActionValueMatrix

/-! ### 2. Optimal Feedback Gain, Completion of Squares, and Riccati Update -/

section OptimalGainAndRiccati

/-- Linear feedback gain `L = Q_{uu}⁻¹ * [Q_{ux}, q_u] ∈ ℝ^{m × p}` extracted from the top blocks
`finBlock₀₀ Q` and `finBlock₀₁ Q` of an augmented action-value matrix `Q`. -/
@[expose] def standardFeedbackGain {m p : ℕ} (Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  (finBlock₀₀ Q)⁻¹ * finBlock₀₁ Q

/-- Definitional expansion of `standardFeedbackGain`. -/
theorem standardFeedbackGain_def {m p : ℕ} (Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) :
    standardFeedbackGain Q = (finBlock₀₀ Q)⁻¹ * finBlock₀₁ Q := rfl

/-- Entrywise evaluation of `standardFeedbackGain`. -/
@[simp, grind =]
theorem standardFeedbackGain_apply {m p : ℕ} (Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ)
    (i : Fin m) (j : Fin p) :
    standardFeedbackGain Q i j = ((finBlock₀₀ Q)⁻¹ * finBlock₀₁ Q) i j := rfl

/-- Riccati cost-to-go update `S = Q_{xx,aug} - Lᵀ * Q_{uu} * L ∈ ℝ^{p × p}` eliminating the
optimal control perturbation from an augmented action-value matrix `Q`. -/
@[expose] def standardRiccatiStep {m p : ℕ} (Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  finBlock₁₁ Q - (standardFeedbackGain Q)ᵀ * finBlock₀₀ Q * standardFeedbackGain Q

/-- Definitional expansion of `standardRiccatiStep`. -/
theorem standardRiccatiStep_def {m p : ℕ} (Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) :
    standardRiccatiStep Q =
      finBlock₁₁ Q - (standardFeedbackGain Q)ᵀ * finBlock₀₀ Q * standardFeedbackGain Q := rfl

/-- Entrywise evaluation of `standardRiccatiStep`. -/
@[simp, grind =]
theorem standardRiccatiStep_apply {m p : ℕ} (Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ)
    (i j : Fin p) :
    standardRiccatiStep Q i j =
      (finBlock₁₁ Q - (standardFeedbackGain Q)ᵀ * finBlock₀₀ Q * standardFeedbackGain Q) i j := rfl

private lemma isSymm_finBlock₀₀ {m p : ℕ} {Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ}
    (hQ : Q.IsSymm) : (finBlock₀₀ Q).IsSymm := by
  ext i j; exact hQ.apply (Fin.castAdd p i) (Fin.castAdd p j)

private lemma isSymm_finBlock₁₁ {m p : ℕ} {Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ}
    (hQ : Q.IsSymm) : (finBlock₁₁ Q).IsSymm := by
  ext i j; exact hQ.apply (Fin.natAdd m i) (Fin.natAdd m j)

private lemma finBlock₁₀_eq_transpose_finBlock₀₁ {m p : ℕ}
    {Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ} (hQ : Q.IsSymm) :
    finBlock₁₀ Q = (finBlock₀₁ Q)ᵀ := by
  ext i j; exact (hQ.apply (Fin.natAdd m i) (Fin.castAdd p j)).symm

private lemma finBlock₀₀_mul_standardFeedbackGain {m p : ℕ}
    {Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ} (hQ₀₀ : (finBlock₀₀ Q).PosDef) :
    finBlock₀₀ Q * standardFeedbackGain Q = finBlock₀₁ Q := by
  have hdet : IsUnit (finBlock₀₀ Q).det := (finBlock₀₀ Q).isUnit_iff_isUnit_det.mp hQ₀₀.isUnit
  rw [standardFeedbackGain_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- When `finBlock₀₀ Q` is positive definite, `standardRiccatiStep Q` equals the Schur complement
`finBlock₁₁ Q - (finBlock₀₁ Q)ᵀ * (finBlock₀₀ Q)⁻¹ * finBlock₀₁ Q`. -/
theorem standardRiccatiStep_eq_schurComplement {m p : ℕ}
    {Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ} (hQ₀₀ : (finBlock₀₀ Q).PosDef) :
    standardRiccatiStep Q =
      finBlock₁₁ Q - (finBlock₀₁ Q)ᵀ * (finBlock₀₀ Q)⁻¹ * finBlock₀₁ Q := by
  have hQ₀₀_symm : (finBlock₀₀ Q)ᵀ = finBlock₀₀ Q :=
    by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ₀₀.isHermitian.eq
  have hdet : IsUnit (finBlock₀₀ Q).det := (finBlock₀₀ Q).isUnit_iff_isUnit_det.mp hQ₀₀.isUnit
  rw [standardRiccatiStep_def, standardFeedbackGain_def, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hQ₀₀_symm]
  congr 1
  calc (finBlock₀₁ Q)ᵀ * (finBlock₀₀ Q)⁻¹ * finBlock₀₀ Q * ((finBlock₀₀ Q)⁻¹ * finBlock₀₁ Q)
      = (finBlock₀₁ Q)ᵀ * ((finBlock₀₀ Q)⁻¹ * finBlock₀₀ Q) *
          ((finBlock₀₀ Q)⁻¹ * finBlock₀₁ Q) := by
        simp only [Matrix.mul_assoc]
    _ = (finBlock₀₁ Q)ᵀ * (finBlock₀₀ Q)⁻¹ * finBlock₀₁ Q := by
        rw [nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.mul_assoc]

/-- Symmetry of `standardRiccatiStep Q` whenever `Q` is symmetric. -/
theorem isSymm_standardRiccatiStep {m p : ℕ}
    {Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ} (hQ : Q.IsSymm) :
    (standardRiccatiStep Q).IsSymm := by
  rw [Matrix.IsSymm, standardRiccatiStep_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_finBlock₁₁ hQ).eq,
    (isSymm_finBlock₀₀ hQ).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `standardRiccatiStep Q` when `Q` is positive semidefinite and its
control Hessian block `finBlock₀₀ Q` is positive definite, proved via `block_cholesky_schur`. -/
theorem posSemidef_standardRiccatiStep {m p : ℕ}
    {Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ} (hQ : Q.PosSemidef)
    (hQ₀₀ : (finBlock₀₀ Q).PosDef) :
    (standardRiccatiStep Q).PosSemidef := by
  have hQsymm : Q.IsSymm := by
    simpa only [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  obtain ⟨U, hUtri, -, hUgram⟩ := hQ.exists_isUpperTriangular_transpose_mul_self
  have hblocks :
      Q = fromFinBlocks (finBlock₀₀ Q) (finBlock₀₁ Q) (finBlock₀₁ Q)ᵀ (finBlock₁₁ Q) := by
    rw [← finBlock₁₀_eq_transpose_finBlock₀₁ hQsymm, fromFinBlocks_finBlocks]
  have hUgram' : Uᵀ * U =
      fromFinBlocks (finBlock₀₀ Q) (finBlock₀₁ Q) (finBlock₀₁ Q)ᵀ (finBlock₁₁ Q) :=
    hUgram.symm.trans hblocks
  obtain ⟨-, -, -, -, -, -, -, -, -, hschur⟩ := block_cholesky_schur hQ₀₀ hUtri hUgram'
  rwa [standardRiccatiStep_eq_schurComplement hQ₀₀]

/-- **Exact completion of squares for the quadratic action-value form**: for any symmetric `Q`
with positive-definite control Hessian `finBlock₀₀ Q` and any homogeneous parameter `α : ℝ`,
`(1 / 2) * [δu; δx; α]ᵀ Q [δu; δx; α]` decomposes into `(1 / 2) * [δx; α]ᵀ S [δx; α]` plus the
nonnegative control residual `(1 / 2) * (δu + L [δx; α])ᵀ Q_{uu} (δu + L [δx; α])`. -/
theorem actionValue_quadratic_completion {m n : ℕ}
    {Q : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    (hQ : Q.IsSymm) (hQ₀₀ : (finBlock₀₀ Q).PosDef)
    (δx : EuclideanSpace ℝ (Fin n)) (δu : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    (1 / 2 : ℝ) *
        (augControlStateVec δu δx α ⬝ᵥ (Q *ᵥ augControlStateVec δu δx α)) =
      (1 / 2 : ℝ) * (augStateVec δx α ⬝ᵥ (standardRiccatiStep Q *ᵥ augStateVec δx α)) +
        (1 / 2 : ℝ) *
          ((δu.ofLp + standardFeedbackGain Q *ᵥ augStateVec δx α) ⬝ᵥ
            (finBlock₀₀ Q *ᵥ (δu.ofLp + standardFeedbackGain Q *ᵥ augStateVec δx α))) := by
  set Q₀₀ := finBlock₀₀ Q
  set Q₀₁ := finBlock₀₁ Q
  set Q₁₁ := finBlock₁₁ Q
  set L := standardFeedbackGain Q
  set v := augStateVec δx α
  set u := δu.ofLp
  have hQ_blocks : Q = fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁ := by
    rw [← finBlock₁₀_eq_transpose_finBlock₀₁ hQ, fromFinBlocks_finBlocks]
  have hQ₀₀_symm : Q₀₀ᵀ = Q₀₀ :=
    by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ₀₀.isHermitian.eq
  have hQ₀₀L : Q₀₀ * L = Q₀₁ := finBlock₀₀_mul_standardFeedbackGain hQ₀₀
  have hmul : Q *ᵥ augControlStateVec δu δx α =
      Fin.append (Q₀₀ *ᵥ u + Q₀₁ *ᵥ v) (Q₀₁ᵀ *ᵥ u + Q₁₁ *ᵥ v) := by
    rw [hQ_blocks, augControlStateVec_def, fromFinBlocks_mulVec_append]
  have hdot_append : ∀ (a₁ b₁ : Fin m → ℝ) (a₂ b₂ : Fin (n + 1) → ℝ),
      Fin.append a₁ a₂ ⬝ᵥ Fin.append b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := fun a₁ b₁ a₂ b₂ ↦ by
    simp [dotProduct, Fin.sum_univ_add]
  have hcross : v ⬝ᵥ (Q₀₁ᵀ *ᵥ u) = u ⬝ᵥ (Q₀₁ *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hLcross : (L *ᵥ v) ⬝ᵥ (Q₀₀ *ᵥ u) = u ⬝ᵥ (Q₀₁ *ᵥ v) := by
    calc (L *ᵥ v) ⬝ᵥ (Q₀₀ *ᵥ u)
        = (Q₀₀ *ᵥ (L *ᵥ v)) ⬝ᵥ u := by
            rw [Matrix.dotProduct_mulVec, ← hQ₀₀_symm, Matrix.vecMul_transpose, hQ₀₀_symm]
      _ = ((Q₀₀ * L) *ᵥ v) ⬝ᵥ u := by rw [Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ (Q₀₁ *ᵥ v) := by rw [hQ₀₀L, dotProduct_comm]
  have hLquad : (L *ᵥ v) ⬝ᵥ (Q₀₀ *ᵥ (L *ᵥ v)) = v ⬝ᵥ ((Lᵀ * Q₀₀ * L) *ᵥ v) := by
    calc (L *ᵥ v) ⬝ᵥ (Q₀₀ *ᵥ (L *ᵥ v))
        = (v ᵥ* Lᵀ) ⬝ᵥ (Q₀₀ *ᵥ (L *ᵥ v)) := by rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ (Lᵀ *ᵥ (Q₀₀ *ᵥ (L *ᵥ v))) := (Matrix.dotProduct_mulVec v Lᵀ _).symm
      _ = v ⬝ᵥ ((Lᵀ * Q₀₀ * L) *ᵥ v) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hquad_u :
      (u + L *ᵥ v) ⬝ᵥ (Q₀₀ *ᵥ (u + L *ᵥ v)) =
        u ⬝ᵥ (Q₀₀ *ᵥ u) + 2 * (u ⬝ᵥ (Q₀₁ *ᵥ v)) + v ⬝ᵥ ((Lᵀ * Q₀₀ * L) *ᵥ v) := by
    have h1 : u ⬝ᵥ (Q₀₀ *ᵥ (L *ᵥ v)) = u ⬝ᵥ (Q₀₁ *ᵥ v) := by
      rw [← hQ₀₀L, Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h1, hLcross, hLquad]
    ring
  have hquad_S :
      v ⬝ᵥ (standardRiccatiStep Q *ᵥ v) =
        v ⬝ᵥ (Q₁₁ *ᵥ v) - v ⬝ᵥ ((Lᵀ * Q₀₀ * L) *ᵥ v) := by
    rw [standardRiccatiStep_def, Matrix.sub_mulVec, dotProduct_sub]
  rw [hmul, augControlStateVec_def, hdot_append, dotProduct_add, dotProduct_add, hcross,
    hquad_u, hquad_S]
  ring

/-- Evaluating the quadratic action-value form at `δu* = -L [δx; α]` yields
`(1 / 2) * [δx; α]ᵀ S [δx; α]`. -/
theorem actionValue_quadratic_at_optimal {m n : ℕ}
    {Q : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    (hQ : Q.IsSymm) (hQ₀₀ : (finBlock₀₀ Q).PosDef)
    (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    (1 / 2 : ℝ) *
        (augControlStateVec
          (WithLp.toLp 2 (-(standardFeedbackGain Q *ᵥ augStateVec δx α))) δx α ⬝ᵥ
          (Q *ᵥ augControlStateVec
            (WithLp.toLp 2 (-(standardFeedbackGain Q *ᵥ augStateVec δx α))) δx α)) =
      (1 / 2 : ℝ) * (augStateVec δx α ⬝ᵥ (standardRiccatiStep Q *ᵥ augStateVec δx α)) := by
  rw [actionValue_quadratic_completion hQ hQ₀₀]
  simp

/-- **Global `IsLeast` optimality of the iLQR feedback law**: for fixed state perturbation `δx`,
`δu* = -L [δx; 1]` minimizes `δu ↦ (1 / 2) * [δu; δx; 1]ᵀ Q [δu; δx; 1]` over all
`δu : EuclideanSpace ℝ (Fin m)` with minimum value `(1 / 2) * [δx; 1]ᵀ S [δx; 1]`. -/
theorem isLeast_actionValue_quadratic {m n : ℕ}
    {Q : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    (hQ : Q.IsSymm) (hQ₀₀ : (finBlock₀₀ Q).PosDef)
    (δx : EuclideanSpace ℝ (Fin n)) :
    IsLeast
      (Set.range fun δu : EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) * (augControlStateVec δu δx 1 ⬝ᵥ (Q *ᵥ augControlStateVec δu δx 1)))
      ((1 / 2 : ℝ) * (augStateVec δx 1 ⬝ᵥ (standardRiccatiStep Q *ᵥ augStateVec δx 1))) := by
  refine ⟨⟨WithLp.toLp 2 (-(standardFeedbackGain Q *ᵥ augStateVec δx 1)),
    actionValue_quadratic_at_optimal hQ hQ₀₀ δx 1⟩, ?_⟩
  rintro _ ⟨δu, rfl⟩
  dsimp only
  rw [actionValue_quadratic_completion hQ hQ₀₀]
  have hnonneg : 0 ≤
      (δu.ofLp + standardFeedbackGain Q *ᵥ augStateVec δx 1) ⬝ᵥ
        (finBlock₀₀ Q *ᵥ (δu.ofLp + standardFeedbackGain Q *ᵥ augStateVec δx 1)) := by
    simpa only [star_trivial] using hQ₀₀.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- **Uniqueness of the optimal control perturbation**: if `δu` attains at most the optimal
action-value `(1 / 2) * [δx; 1]ᵀ S [δx; 1]` when `Q_{uu} ≻ 0`, then `δu = -L [δx; 1]`. -/
theorem unique_minimizer_actionValue_quadratic {m n : ℕ}
    {Q : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    (hQ : Q.IsSymm) (hQ₀₀ : (finBlock₀₀ Q).PosDef)
    (δx : EuclideanSpace ℝ (Fin n)) {δu : EuclideanSpace ℝ (Fin m)}
    (hle :
      (1 / 2 : ℝ) * (augControlStateVec δu δx 1 ⬝ᵥ (Q *ᵥ augControlStateVec δu δx 1)) ≤
        (1 / 2 : ℝ) * (augStateVec δx 1 ⬝ᵥ (standardRiccatiStep Q *ᵥ augStateVec δx 1))) :
    δu = WithLp.toLp 2 (-(standardFeedbackGain Q *ᵥ augStateVec δx 1)) := by
  rw [actionValue_quadratic_completion hQ hQ₀₀] at hle
  set r := δu.ofLp + standardFeedbackGain Q *ᵥ augStateVec δx 1
  have hr_nonneg : 0 ≤ r ⬝ᵥ (finBlock₀₀ Q *ᵥ r) := by
    simpa only [star_trivial] using hQ₀₀.posSemidef.dotProduct_mulVec_nonneg r
  have hr_zero : star r ⬝ᵥ (finBlock₀₀ Q *ᵥ r) = 0 := by
    simpa only [star_trivial] using le_antisymm (by linarith) hr_nonneg
  have hQr : finBlock₀₀ Q *ᵥ r = 0 := hQ₀₀.posSemidef.dotProduct_mulVec_zero_iff.mp hr_zero
  have hr₀ : r = 0 := hQ₀₀.mulVec_injective (by simpa using hQr)
  ext i
  have hi : δu.ofLp i + (standardFeedbackGain Q *ᵥ augStateVec δx 1) i = 0 := congr_fun hr₀ i
  simp [eq_neg_of_add_eq_zero_left hi]

end OptimalGainAndRiccati

/-! ### 3. Full Gauss-Newton iLQR Backward Pass and Inductive PSD -/

section BackwardPass

variable {m n : ℕ} (ℓ : ℕ)
  (C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ)
  (F : ℕ → Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
  (CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)

/-- Auxiliary `k`-step downward Riccati iterator starting at stage `t`. -/
@[expose] def standardBackwardSAux : ℕ → ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  | 0, _ => CTerm
  | k + 1, t =>
      standardRiccatiStep
        (actionValueMatrix (C t) (F t) (standardBackwardSAux k (t + 1)))

/-- Augmented cost-to-go matrix `S_t ∈ ℝ^{(n + 1) × (n + 1)}` produced by the standard iLQR
backward Riccati recursion from `S_ℓ = CTerm` down to `t = 0`. Returns `CTerm` for `t ≥ ℓ`. -/
@[expose] def standardBackwardS (t : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  standardBackwardSAux C F CTerm (ℓ - t) t

/-- Definitional expansion of `standardBackwardS`. -/
theorem standardBackwardS_def (t : ℕ) :
    standardBackwardS ℓ C F CTerm t = standardBackwardSAux C F CTerm (ℓ - t) t := rfl

/-- Terminal boundary condition `S_ℓ = CTerm` for `standardBackwardS`. -/
@[simp, grind =]
theorem standardBackwardS_self : standardBackwardS ℓ C F CTerm ℓ = CTerm := by
  simp [standardBackwardS_def, standardBackwardSAux]

/-- Boundary evaluation `S_t = CTerm` for `t ≥ ℓ`. -/
theorem standardBackwardS_of_ge {t : ℕ} (ht : ℓ ≤ t) :
    standardBackwardS ℓ C F CTerm t = CTerm := by
  simp [standardBackwardS_def, Nat.sub_eq_zero_of_le ht, standardBackwardSAux]

/-- Augmented action-value matrix `Q_t = C_t + F_tᵀ * S_{t + 1} * F_t` along the standard iLQR
backward pass. -/
@[expose] def standardBackwardQ (t : ℕ) : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ :=
  actionValueMatrix (C t) (F t) (standardBackwardS ℓ C F CTerm (t + 1))

/-- Definitional expansion of `standardBackwardQ`. -/
theorem standardBackwardQ_def (t : ℕ) :
    standardBackwardQ ℓ C F CTerm t =
      actionValueMatrix (C t) (F t) (standardBackwardS ℓ C F CTerm (t + 1)) := rfl

/-- Entrywise evaluation of `standardBackwardQ`. -/
@[simp, grind =]
theorem standardBackwardQ_apply (t : ℕ) (i j : Fin (m + (n + 1))) :
    standardBackwardQ ℓ C F CTerm t i j =
      actionValueMatrix (C t) (F t) (standardBackwardS ℓ C F CTerm (t + 1)) i j := rfl

/-- Backward recursion step `S_t = standardRiccatiStep (Q_t)` for `t < ℓ`. -/
theorem standardBackwardS_of_lt {t : ℕ} (ht : t < ℓ) :
    standardBackwardS ℓ C F CTerm t =
      standardRiccatiStep (standardBackwardQ ℓ C F CTerm t) := by
  have hsub : ℓ - t = (ℓ - (t + 1)) + 1 := by omega
  rw [standardBackwardS_def, hsub, standardBackwardSAux, standardBackwardQ_def,
    standardBackwardS_def]

/-- Linear feedback gain `L_t = Q_{uu,t}⁻¹ * [Q_{ux,t}, q_{u,t}]` along the standard iLQR
backward pass. -/
@[expose] def standardBackwardL (t : ℕ) : Matrix (Fin m) (Fin (n + 1)) ℝ :=
  standardFeedbackGain (standardBackwardQ ℓ C F CTerm t)

/-- Definitional expansion of `standardBackwardL`. -/
theorem standardBackwardL_def (t : ℕ) :
    standardBackwardL ℓ C F CTerm t =
      standardFeedbackGain (standardBackwardQ ℓ C F CTerm t) := rfl

/-- Entrywise evaluation of `standardBackwardL`. -/
@[simp, grind =]
theorem standardBackwardL_apply (t : ℕ) (i : Fin m) (j : Fin (n + 1)) :
    standardBackwardL ℓ C F CTerm t i j =
      standardFeedbackGain (standardBackwardQ ℓ C F CTerm t) i j := rfl

/-- **Inductive positive semidefiniteness of the full augmented cost-to-go and action-value
matrices**: if `C_t ⪰ 0` and `C_{uu,t} ≻ 0` for all `t < ℓ` and `CTerm ⪰ 0`, then every full
augmented cost-to-go matrix `S_t` (`t ≤ ℓ`) is positive semidefinite and symmetric, and every
action-value matrix `Q_t` (`t < ℓ`) is positive semidefinite and symmetric with `Q_{uu,t} ≻ 0`. -/
theorem standardBackwardS_posSemidef {ℓ C CTerm}
    (hC : ∀ t < ℓ, (C t).PosSemidef) (hCTerm : CTerm.PosSemidef)
    (hCuu : ∀ t < ℓ, (finBlock₀₀ (C t)).PosDef) :
    (∀ t ≤ ℓ,
      (standardBackwardS ℓ C F CTerm t).PosSemidef ∧
        (standardBackwardS ℓ C F CTerm t).IsSymm) ∧
    (∀ t < ℓ,
      (standardBackwardQ ℓ C F CTerm t).PosSemidef ∧
        (standardBackwardQ ℓ C F CTerm t).IsSymm ∧
        (finBlock₀₀ (standardBackwardQ ℓ C F CTerm t)).PosDef) := by
  have hS_aux : ∀ k t, t + k = ℓ →
      (standardBackwardS ℓ C F CTerm t).PosSemidef ∧
        (standardBackwardS ℓ C F CTerm t).IsSymm := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have htℓ : t = ℓ := by omega
      subst htℓ
      rw [standardBackwardS_self]
      exact ⟨hCTerm,
        by simpa only [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
          hCTerm.isHermitian.eq⟩
    | succ k ih =>
      intro t ht
      have htℓ : t < ℓ := by omega
      obtain ⟨hS_next_psd, hS_next_symm⟩ := ih (t + 1) (by omega)
      have hC_symm : (C t).IsSymm := by
        simpa only [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
          (hC t htℓ).isHermitian.eq
      have hQ_psd : (standardBackwardQ ℓ C F CTerm t).PosSemidef :=
        posSemidef_actionValueMatrix (F t) (hC t htℓ) hS_next_psd
      have hQ_symm : (standardBackwardQ ℓ C F CTerm t).IsSymm :=
        isSymm_actionValueMatrix (F t) hC_symm hS_next_symm
      have hQuu_pd : (finBlock₀₀ (standardBackwardQ ℓ C F CTerm t)).PosDef :=
        posDef_finBlock₀₀_actionValueMatrix (F t) (hCuu t htℓ) hS_next_psd
      rw [standardBackwardS_of_lt ℓ C F CTerm htℓ]
      exact ⟨posSemidef_standardRiccatiStep hQ_psd hQuu_pd, isSymm_standardRiccatiStep hQ_symm⟩
  have hS_all : ∀ t ≤ ℓ,
      (standardBackwardS ℓ C F CTerm t).PosSemidef ∧
        (standardBackwardS ℓ C F CTerm t).IsSymm :=
    fun t ht ↦ hS_aux (ℓ - t) t (by omega)
  refine ⟨hS_all, fun t ht ↦ ?_⟩
  obtain ⟨hS_next_psd, hS_next_symm⟩ := hS_all (t + 1) (by omega)
  have hC_symm : (C t).IsSymm := by
    simpa only [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using
      (hC t ht).isHermitian.eq
  exact ⟨posSemidef_actionValueMatrix (F t) (hC t ht) hS_next_psd,
    isSymm_actionValueMatrix (F t) hC_symm hS_next_symm,
    posDef_finBlock₀₀_actionValueMatrix (F t) (hCuu t ht) hS_next_psd⟩

/-- **Gauss-Newton specialization of inductive backward-pass positive semidefiniteness**:
when `C_t = R_tᵀ W_t R_t` with `W_t ≻ 0` and full column rank `rank(Ju_t) = m` for all `t < ℓ`,
and `CTerm = RTermᵀ WTerm RTerm` with `WTerm ⪰ 0`, all full augmented matrices `S_t` (`t ≤ ℓ`) and
`Q_t` (`t < ℓ`) are automatically positive semidefinite with `Q_{uu,t} ≻ 0`. -/
theorem gaussNewtonBackwardS_posSemidef {kTerm : ℕ} {k : ℕ → ℕ} {ℓ : ℕ}
    (Ju : ∀ t, Matrix (Fin (k t)) (Fin m) ℝ) (Jx : ∀ t, Matrix (Fin (k t)) (Fin n) ℝ)
    (r₀ : ∀ t, Fin (k t) → ℝ) (W : ∀ t, Matrix (Fin (k t)) (Fin (k t)) ℝ)
    (RTerm : Matrix (Fin kTerm) (Fin (n + 1)) ℝ) (WTerm : Matrix (Fin kTerm) (Fin kTerm) ℝ)
    (hW : ∀ t < ℓ, (W t).PosDef) (hWTerm : WTerm.PosSemidef)
    (hJu : ∀ t < ℓ, (Ju t).rank = m) :
    let C := fun t ↦ gaussNewtonCostMatrix (augResidualMatrix (Ju t) (Jx t) (r₀ t)) (W t)
    let CTerm := gaussNewtonCostMatrix RTerm WTerm
    (∀ t ≤ ℓ,
      (standardBackwardS ℓ C F CTerm t).PosSemidef ∧
        (standardBackwardS ℓ C F CTerm t).IsSymm) ∧
    (∀ t < ℓ,
      (standardBackwardQ ℓ C F CTerm t).PosSemidef ∧
        (standardBackwardQ ℓ C F CTerm t).IsSymm ∧
        (finBlock₀₀ (standardBackwardQ ℓ C F CTerm t)).PosDef) := by
  dsimp only
  refine standardBackwardS_posSemidef F
    (fun t ht ↦ posSemidef_gaussNewtonCostMatrix_of_posDef _ (hW t ht))
    (posSemidef_gaussNewtonCostMatrix RTerm hWTerm)
    (fun t ht ↦ ?_)
  rw [finBlock₀₀_def, gaussNewtonCostMatrix_augResidualMatrix_submatrix_castAdd]
  exact (posDef_transpose_mul_mul_iff_rank_eq (hW t ht) (Ju t)).mpr (hJu t ht)

end BackwardPass

/-! ### 4. Forward Pass, Quadratic Line-Search Model, and Armijo Decrease -/

section NonlinearForwardPass

variable {n m : ℕ}
  (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (xStar : ℕ → EuclideanSpace ℝ (Fin n)) (uStar : ℕ → EuclideanSpace ℝ (Fin m))
  (L : ℕ → Matrix (Fin m) (Fin (n + 1)) ℝ)

/-- Nonlinear forward-pass state rollout `x_t(α)` starting at `x_0(α) = xStar 0` under
affine-plus-feedback controls `u_t(α) = uStar t - L_t [x_t(α) - xStar t; α]`. -/
@[expose] def ilqrForwardState (α : ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => xStar 0
  | t + 1 =>
      let xt := ilqrForwardState α t
      let ut := uStar t - WithLp.toLp 2 (L t *ᵥ augStateVec (xt - xStar t) α)
      f t xt ut

/-- Structural `Nat.rec` characterization of `ilqrForwardState`. -/
theorem ilqrForwardState_def (α : ℝ) :
    ilqrForwardState f xStar uStar L α =
      Nat.rec (xStar 0) fun t xt ↦
        f t xt (uStar t - WithLp.toLp 2 (L t *ᵥ augStateVec (xt - xStar t) α)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [ilqrForwardState, ih]

/-- Nonlinear forward-pass control sequence `u_t(α) = uStar t - L_t [x_t(α) - xStar t; α]`. -/
@[expose] def ilqrForwardControl (α : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin m) :=
  uStar t - WithLp.toLp 2 (L t *ᵥ augStateVec (ilqrForwardState f xStar uStar L α t - xStar t) α)

/-- Definitional expansion of `ilqrForwardControl`. -/
theorem ilqrForwardControl_def (α : ℝ) :
    ilqrForwardControl f xStar uStar L α = fun t ↦
      uStar t -
        WithLp.toLp 2 (L t *ᵥ augStateVec (ilqrForwardState f xStar uStar L α t - xStar t) α) := rfl

/-- Pointwise evaluation of `ilqrForwardControl`. -/
@[simp, grind =]
theorem ilqrForwardControl_apply (α : ℝ) (t : ℕ) :
    ilqrForwardControl f xStar uStar L α t =
      uStar t -
        WithLp.toLp 2 (L t *ᵥ augStateVec (ilqrForwardState f xStar uStar L α t - xStar t) α) := rfl

@[simp, grind =]
theorem ilqrForwardState_zero (α : ℝ) : ilqrForwardState f xStar uStar L α 0 = xStar 0 := rfl

@[simp, grind =]
theorem ilqrForwardState_succ (α : ℝ) (t : ℕ) :
    ilqrForwardState f xStar uStar L α (t + 1) =
      f t (ilqrForwardState f xStar uStar L α t) (ilqrForwardControl f xStar uStar L α t) := rfl

/-- `ilqrForwardState` coincides with `Dynamics.stateRollout` under `ilqrForwardControl`. -/
theorem ilqrForwardState_eq_stateRollout (α : ℝ) (t : ℕ) :
    ilqrForwardState f xStar uStar L α t =
      Dynamics.stateRollout f (xStar 0) (ilqrForwardControl f xStar uStar L α) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [ilqrForwardState_succ, Dynamics.stateRollout_succ, ih]

/-- At step size `α = 0`, the forward-pass states reproduce a feasible nominal trajectory
`xStar t` for all `t ≤ ℓ`. -/
theorem ilqrForwardState_zero_of_feasible {f xStar uStar} {ℓ : ℕ}
    (hfeas : IsFeasibleTrajectory f ℓ xStar uStar) {t : ℕ} (ht : t ≤ ℓ) :
    ilqrForwardState f xStar uStar L 0 t = xStar t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have htℓ : t < ℓ := Nat.lt_of_succ_le ht
    rw [ilqrForwardState_succ, ilqrForwardControl_apply, ih htℓ.le, sub_self, augStateVec_zero,
      Matrix.mulVec_zero]
    have hzero : (WithLp.toLp 2 (0 : Fin m → ℝ) : EuclideanSpace ℝ (Fin m)) = 0 := rfl
    rw [hzero, sub_zero, hfeas t htℓ]

/-- At step size `α = 0`, the forward-pass controls reproduce a feasible nominal control sequence
`uStar t` for all `t < ℓ`. -/
theorem ilqrForwardControl_zero_of_feasible {f xStar uStar} {ℓ : ℕ}
    (hfeas : IsFeasibleTrajectory f ℓ xStar uStar) {t : ℕ} (ht : t < ℓ) :
    ilqrForwardControl f xStar uStar L 0 t = uStar t := by
  rw [ilqrForwardControl_apply, ilqrForwardState_zero_of_feasible L hfeas ht.le, sub_self,
    augStateVec_zero, Matrix.mulVec_zero]
  have hzero : (WithLp.toLp 2 (0 : Fin m → ℝ) : EuclideanSpace ℝ (Fin m)) = 0 := rfl
  rw [hzero, sub_zero]

/-- At step size `α = 0`, the nonlinear forward-pass trajectory cost `j(0)` equals the nominal
trajectory cost `j*`. -/
theorem trajectoryCost_ilqrForwardControl_zero {f xStar uStar}
    (c : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (cTerm : EuclideanSpace ℝ (Fin n) → ℝ) {ℓ : ℕ}
    (hfeas : IsFeasibleTrajectory f ℓ xStar uStar) :
    trajectoryCost f c cTerm ℓ (xStar 0) (ilqrForwardControl f xStar uStar L 0) =
      trajectoryCost f c cTerm ℓ (xStar 0) uStar :=
  trajectoryCost_congr_control fun _ ht ↦ ilqrForwardControl_zero_of_feasible L hfeas ht

end NonlinearForwardPass

section LinearizedForwardAndLineSearch

variable {m n : ℕ}
  (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (L : ℕ → Matrix (Fin m) (Fin (n + 1)) ℝ)

/-- Linearized forward-pass state deviation `δx_t(α)` starting at `δx_0(α) = 0` under
`δu_t(α) = -L_t [δx_t(α); α]` and `δx_{t + 1}(α) = B_t δu_t(α) + A_t δx_t(α)`. -/
@[expose] def linForwardState (α : ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | t + 1 =>
      let δxt := linForwardState α t
      let δut := -WithLp.toLp 2 (L t *ᵥ augStateVec δxt α)
      (B t).toEuclideanLin δut + (A t).toEuclideanLin δxt

/-- Structural `Nat.rec` characterization of `linForwardState`. -/
theorem linForwardState_def (α : ℝ) :
    linForwardState A B L α =
      Nat.rec 0 fun t δxt ↦
        (B t).toEuclideanLin (-WithLp.toLp 2 (L t *ᵥ augStateVec δxt α)) +
          (A t).toEuclideanLin δxt := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [linForwardState, ih]

/-- Linearized forward-pass control deviation `δu_t(α) = -L_t [δx_t(α); α]`. -/
@[expose] def linForwardControl (α : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin m) :=
  -WithLp.toLp 2 (L t *ᵥ augStateVec (linForwardState A B L α t) α)

/-- Definitional expansion of `linForwardControl`. -/
theorem linForwardControl_def (α : ℝ) :
    linForwardControl A B L α = fun t ↦
      -WithLp.toLp 2 (L t *ᵥ augStateVec (linForwardState A B L α t) α) := rfl

/-- Pointwise evaluation of `linForwardControl`. -/
@[simp, grind =]
theorem linForwardControl_apply (α : ℝ) (t : ℕ) :
    linForwardControl A B L α t =
      -WithLp.toLp 2 (L t *ᵥ augStateVec (linForwardState A B L α t) α) := rfl

@[simp, grind =]
theorem linForwardState_zero (α : ℝ) : linForwardState A B L α 0 = 0 := rfl

@[simp, grind =]
theorem linForwardState_succ (α : ℝ) (t : ℕ) :
    linForwardState A B L α (t + 1) =
      (B t).toEuclideanLin (linForwardControl A B L α t) +
        (A t).toEuclideanLin (linForwardState A B L α t) := rfl

/-- Linearity of `linForwardState` in the step size `α`: `δx_t(α) = α • δx_t(1)`. -/
theorem linForwardState_eq_smul_one (α : ℝ) (t : ℕ) :
    linForwardState A B L α t = α • linForwardState A B L 1 t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have haug : augStateVec (α • linForwardState A B L 1 t) α =
        α • augStateVec (linForwardState A B L 1 t) 1 := by
      simpa only [mul_one] using augStateVec_smul α (linForwardState A B L 1 t) 1
    have hctrl : linForwardControl A B L α t = α • linForwardControl A B L 1 t := by
      rw [linForwardControl_apply, linForwardControl_apply, ih, haug, Matrix.mulVec_smul]
      ext i; simp
    rw [linForwardState_succ, linForwardState_succ, hctrl, ih, map_smul, map_smul, smul_add]

/-- Linearity of `linForwardControl` in the step size `α`: `δu_t(α) = α • δu_t(1)`. -/
theorem linForwardControl_eq_smul_one (α : ℝ) (t : ℕ) :
    linForwardControl A B L α t = α • linForwardControl A B L 1 t := by
  have haug : augStateVec (α • linForwardState A B L 1 t) α =
      α • augStateVec (linForwardState A B L 1 t) 1 := by
    simpa only [mul_one] using augStateVec_smul α (linForwardState A B L 1 t) 1
  rw [linForwardControl_apply, linForwardControl_apply, linForwardState_eq_smul_one, haug,
    Matrix.mulVec_smul]
  ext i; simp

private lemma linForwardState_zero_step (t : ℕ) : linForwardState A B L 0 t = 0 := by
  rw [linForwardState_eq_smul_one, zero_smul]

private lemma linForwardControl_zero_step (t : ℕ) : linForwardControl A B L 0 t = 0 := by
  rw [linForwardControl_eq_smul_one, zero_smul]

/-- Total trajectory cost `j_LQ(α)` predicted by the linear-quadratic subproblem along the
linearized forward-pass rollout `(δx(α), δu(α))`. -/
@[expose] def quadModelTrajectoryCost (ℓ : ℕ)
    (C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ)
    (CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      (augStateVec (linForwardState A B L α ℓ) 1 ⬝ᵥ
        (CTerm *ᵥ augStateVec (linForwardState A B L α ℓ) 1)) +
    ∑ t ∈ Finset.range ℓ,
      (1 / 2 : ℝ) *
        (augControlStateVec (linForwardControl A B L α t) (linForwardState A B L α t) 1 ⬝ᵥ
          (C t *ᵥ augControlStateVec (linForwardControl A B L α t) (linForwardState A B L α t) 1))

/-- Definitional expansion of `quadModelTrajectoryCost`. -/
theorem quadModelTrajectoryCost_def (ℓ : ℕ)
    (C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ)
    (CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (α : ℝ) :
    quadModelTrajectoryCost A B L ℓ C CTerm α =
      (1 / 2 : ℝ) *
          (augStateVec (linForwardState A B L α ℓ) 1 ⬝ᵥ
            (CTerm *ᵥ augStateVec (linForwardState A B L α ℓ) 1)) +
        ∑ t ∈ Finset.range ℓ,
          (1 / 2 : ℝ) *
            (augControlStateVec (linForwardControl A B L α t) (linForwardState A B L α t) 1 ⬝ᵥ
              (C t *ᵥ
                augControlStateVec (linForwardControl A B L α t) (linForwardState A B L α t) 1)) :=
  rfl

/-- Directional derivative `d = dj/dα|_{α=0} = ∑_{t < ℓ} -(L_tᵀ Q_{uu,t} L_t)_{last, last}`
computed in the backward pass. -/
@[expose] def ilqrDirectionalDeriv (ℓ : ℕ)
    (Q : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ)
    (L : ℕ → Matrix (Fin m) (Fin (n + 1)) ℝ) : ℝ :=
  ∑ t ∈ Finset.range ℓ, -((L t)ᵀ * finBlock₀₀ (Q t) * L t) (Fin.last n) (Fin.last n)

/-- Definitional expansion of `ilqrDirectionalDeriv`. -/
theorem ilqrDirectionalDeriv_def (ℓ : ℕ)
    (Q : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ)
    (L : ℕ → Matrix (Fin m) (Fin (n + 1)) ℝ) :
    ilqrDirectionalDeriv ℓ Q L =
      ∑ t ∈ Finset.range ℓ, -((L t)ᵀ * finBlock₀₀ (Q t) * L t) (Fin.last n) (Fin.last n) := rfl

private lemma transpose_mul_mul_last_last_eq_dotProduct
    (L : Matrix (Fin m) (Fin (n + 1)) ℝ) (Quu : Matrix (Fin m) (Fin m) ℝ) :
    (Lᵀ * Quu * L) (Fin.last n) (Fin.last n) =
      (L *ᵥ Pi.single (Fin.last n) 1) ⬝ᵥ (Quu *ᵥ (L *ᵥ Pi.single (Fin.last n) 1)) := by
  have hcol : L *ᵥ Pi.single (Fin.last n) 1 = fun i ↦ L i (Fin.last n) := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonpositivity `d ≤ 0` of `ilqrDirectionalDeriv ℓ Q L` whenever each `finBlock₀₀ (Q t)` is
positive semidefinite (`t < ℓ`). -/
theorem ilqrDirectionalDeriv_nonpos (ℓ : ℕ)
    {Q : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    (hQuu : ∀ t < ℓ, (finBlock₀₀ (Q t)).PosSemidef) :
    ilqrDirectionalDeriv ℓ Q L ≤ 0 := by
  rw [ilqrDirectionalDeriv_def]
  refine Finset.sum_nonpos fun t ht ↦ ?_
  rw [transpose_mul_mul_last_last_eq_dotProduct, neg_nonpos]
  simpa only [star_trivial] using
    (hQuu t (Finset.mem_range.mp ht)).dotProduct_mulVec_nonneg _

/-- Strict negativity `d < 0` of `ilqrDirectionalDeriv ℓ Q L` whenever each `finBlock₀₀ (Q t)` is
positive definite (`t < ℓ`) and at least one stage `t < ℓ` has a nonzero feedforward vector
`L t *ᵥ Pi.single (Fin.last n) 1 ≠ 0`. -/
theorem ilqrDirectionalDeriv_neg_of_exists_feedforward_ne_zero (ℓ : ℕ)
    {Q : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    (hQuu : ∀ t < ℓ, (finBlock₀₀ (Q t)).PosDef)
    (hne : ∃ t < ℓ, L t *ᵥ Pi.single (Fin.last n) 1 ≠ 0) :
    ilqrDirectionalDeriv ℓ Q L < 0 := by
  rw [ilqrDirectionalDeriv_def, Finset.sum_neg_distrib, neg_lt_zero]
  obtain ⟨t₀, ht₀, hv₀⟩ := hne
  refine Finset.sum_pos' (fun t ht ↦ ?_) ⟨t₀, Finset.mem_range.mpr ht₀, ?_⟩
  · rw [transpose_mul_mul_last_last_eq_dotProduct]
    simpa only [star_trivial] using
      (hQuu t (Finset.mem_range.mp ht)).posSemidef.dotProduct_mulVec_nonneg _
  · rw [transpose_mul_mul_last_last_eq_dotProduct]
    have hpos : 0 < star (L t₀ *ᵥ Pi.single (Fin.last n) 1) ⬝ᵥ
        (finBlock₀₀ (Q t₀) *ᵥ (L t₀ *ᵥ Pi.single (Fin.last n) 1)) :=
      (hQuu t₀ ht₀).dotProduct_mulVec_pos hv₀
    simpa only [star_trivial] using hpos

private lemma isSymm_standardBackwardQ (ℓ : ℕ)
    {C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    {CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (F : ℕ → Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
    (hC : ∀ t < ℓ, (C t).IsSymm) (hCTerm : CTerm.IsSymm) {t : ℕ} (ht : t < ℓ) :
    (standardBackwardQ ℓ C F CTerm t).IsSymm := by
  induction h : (ℓ - t) generalizing t with
  | zero => omega
  | succ k ih =>
    have hSnext : (standardBackwardS ℓ C F CTerm (t + 1)).IsSymm := by
      by_cases ht1 : t + 1 = ℓ
      · subst ht1; simpa using hCTerm
      · have ht1_lt : t + 1 < ℓ := by omega
        rw [standardBackwardS_of_lt ℓ C F CTerm ht1_lt]
        exact isSymm_standardRiccatiStep (ih ht1_lt (by omega))
    exact isSymm_actionValueMatrix (F t) (hC t ht) hSnext

/-- **Exact accumulation identity for the bottom-right entry of `S_0`**: along the backward pass
with augmented linearized dynamics `F_t = augDynamicsMatrix (A t) (B t)`,
`(S_0)_{last, last}` equals the sum of the constant cost terms plus `ilqrDirectionalDeriv ℓ Q L`. -/
theorem standardBackwardS_last_last_eq (ℓ : ℕ)
    (C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ)
    (CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    let F := fun t ↦ augDynamicsMatrix (A t) (B t)
    let Q := standardBackwardQ ℓ C F CTerm
    let L := standardBackwardL ℓ C F CTerm
    standardBackwardS ℓ C F CTerm 0 (Fin.last n) (Fin.last n) =
      CTerm (Fin.last n) (Fin.last n) +
        (∑ t ∈ Finset.range ℓ, C t (Fin.last (m + n)) (Fin.last (m + n))) +
        ilqrDirectionalDeriv ℓ Q L := by
  dsimp only
  set F := fun t ↦ augDynamicsMatrix (A t) (B t)
  set Q := standardBackwardQ ℓ C F CTerm
  set L := standardBackwardL ℓ C F CTerm
  set S := standardBackwardS ℓ C F CTerm
  have hQ_last : ∀ t : ℕ,
      Q t (Fin.last (m + n)) (Fin.last (m + n)) =
        C t (Fin.last (m + n)) (Fin.last (m + n)) + S (t + 1) (Fin.last n) (Fin.last n) := by
    intro t
    have hF_col : ∀ r : Fin (n + 1),
        F t r (Fin.last (m + n)) = if r = Fin.last n then 1 else 0 := by
      intro r
      refine Fin.lastCases ?_ (fun i ↦ ?_) r
      · simp [F]
      · simp [F, Fin.castSucc_ne_last]
    change (C t + (F t)ᵀ * S (t + 1) * F t) (Fin.last (m + n)) (Fin.last (m + n)) = _
    rw [Matrix.add_apply]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hF_col, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ (Fin.last n)]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_ite_eq' Finset.univ (Fin.last n)]
    simp
  have hS_step : ∀ t < ℓ,
      S t (Fin.last n) (Fin.last n) - S (t + 1) (Fin.last n) (Fin.last n) =
        C t (Fin.last (m + n)) (Fin.last (m + n)) -
          ((L t)ᵀ * finBlock₀₀ (Q t) * L t) (Fin.last n) (Fin.last n) := by
    intro t ht
    have hlt : S t = standardRiccatiStep (Q t) := standardBackwardS_of_lt ℓ C F CTerm ht
    have h11 : finBlock₁₁ (Q t) (Fin.last n) (Fin.last n) =
        Q t (Fin.last (m + n)) (Fin.last (m + n)) := by
      rw [finBlock₁₁_apply, Fin.natAdd_last]
    rw [hlt, standardRiccatiStep_apply, Matrix.sub_apply, h11, hQ_last t]
    change C t (Fin.last (m + n)) (Fin.last (m + n)) + S (t + 1) (Fin.last n) (Fin.last n) -
        ((L t)ᵀ * finBlock₀₀ (Q t) * L t) (Fin.last n) (Fin.last n) -
      S (t + 1) (Fin.last n) (Fin.last n) = _
    ring
  have htel :
      (∑ t ∈ Finset.range ℓ,
          (S t (Fin.last n) (Fin.last n) - S (t + 1) (Fin.last n) (Fin.last n))) =
        S 0 (Fin.last n) (Fin.last n) - S ℓ (Fin.last n) (Fin.last n) :=
    Finset.sum_range_sub' (fun t ↦ S t (Fin.last n) (Fin.last n)) ℓ
  rw [Finset.sum_congr rfl fun t ht ↦ hS_step t (Finset.mem_range.mp ht),
    Finset.sum_sub_distrib] at htel
  have hSℓ : S ℓ = CTerm := standardBackwardS_self ℓ C F CTerm
  rw [hSℓ] at htel
  have hsum_neg :
      ilqrDirectionalDeriv ℓ Q L =
        -(∑ t ∈ Finset.range ℓ,
          ((L t)ᵀ * finBlock₀₀ (Q t) * L t) (Fin.last n) (Fin.last n)) := by
    rw [ilqrDirectionalDeriv_def, Finset.sum_neg_distrib]
  linarith

/-- **Zero-constant accumulation property**: when the constant cost entries of `CTerm` and every
`C_t` (`t < ℓ`) are zero, `(S_0)_{last, last}` equals `ilqrDirectionalDeriv ℓ Q L`. -/
theorem standardBackwardS_last_last_of_zero_const (ℓ : ℕ)
    {C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    {CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hCTerm0 : CTerm (Fin.last n) (Fin.last n) = 0)
    (hC0 : ∀ t < ℓ, C t (Fin.last (m + n)) (Fin.last (m + n)) = 0) :
    let F := fun t ↦ augDynamicsMatrix (A t) (B t)
    let Q := standardBackwardQ ℓ C F CTerm
    let L := standardBackwardL ℓ C F CTerm
    standardBackwardS ℓ C F CTerm 0 (Fin.last n) (Fin.last n) =
      ilqrDirectionalDeriv ℓ Q L := by
  dsimp only
  rw [standardBackwardS_last_last_eq, hCTerm0,
    Finset.sum_eq_zero fun t ht ↦ hC0 t (Finset.mem_range.mp ht), zero_add, zero_add]

private lemma quad_form_augState_one_expand
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.IsSymm)
    (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    augStateVec (α • δx) 1 ⬝ᵥ (M *ᵥ augStateVec (α • δx) 1) =
      augStateVec (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
          (M *ᵥ augStateVec (0 : EuclideanSpace ℝ (Fin n)) 1) +
        2 * α *
          (augStateVec (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
            (M *ᵥ augStateVec δx 0)) +
        α ^ 2 * (augStateVec δx 0 ⬝ᵥ (M *ᵥ augStateVec δx 0)) := by
  have hsplit : augStateVec (α • δx) 1 =
      augStateVec (0 : EuclideanSpace ℝ (Fin n)) 1 + α • augStateVec δx 0 := by
    have h1 := augStateVec_add (0 : EuclideanSpace ℝ (Fin n)) (α • δx) 1 0
    have h2 : augStateVec (α • δx) 0 = α • augStateVec δx 0 := by
      simpa only [mul_zero] using augStateVec_smul α δx 0
    simpa [h2] using h1
  set e₀ := augStateVec (0 : EuclideanSpace ℝ (Fin n)) 1
  set w := augStateVec δx 0
  have hsym : w ⬝ᵥ (M *ᵥ e₀) = e₀ ⬝ᵥ (M *ᵥ w) := by
    calc w ⬝ᵥ (M *ᵥ e₀) = (w ᵥ* M) ⬝ᵥ e₀ := Matrix.dotProduct_mulVec w M e₀
      _ = (w ᵥ* Mᵀ) ⬝ᵥ e₀ := by rw [hM.eq]
      _ = (M *ᵥ w) ⬝ᵥ e₀ := by rw [Matrix.vecMul_transpose]
      _ = e₀ ⬝ᵥ (M *ᵥ w) := dotProduct_comm _ _
  rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hsym]
  ring

private lemma quad_form_augControlState_one_expand
    {M : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ} (hM : M.IsSymm)
    (δu : EuclideanSpace ℝ (Fin m)) (δx : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    augControlStateVec (α • δu) (α • δx) 1 ⬝ᵥ
        (M *ᵥ augControlStateVec (α • δu) (α • δx) 1) =
      augControlStateVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
          (M *ᵥ
            augControlStateVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) 1) +
        2 * α *
          (augControlStateVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
            (M *ᵥ augControlStateVec δu δx 0)) +
        α ^ 2 *
          (augControlStateVec δu δx 0 ⬝ᵥ (M *ᵥ augControlStateVec δu δx 0)) := by
  have hsplit : augControlStateVec (α • δu) (α • δx) 1 =
      augControlStateVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) 1 +
        α • augControlStateVec δu δx 0 := by
    have h1 := augControlStateVec_add
      (0 : EuclideanSpace ℝ (Fin m)) (α • δu) (0 : EuclideanSpace ℝ (Fin n)) (α • δx) 1 0
    have h2 : augControlStateVec (α • δu) (α • δx) 0 = α • augControlStateVec δu δx 0 := by
      simpa only [mul_zero] using augControlStateVec_smul α δu δx 0
    simpa [h2] using h1
  set e₀ := augControlStateVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) 1
  set w := augControlStateVec δu δx 0
  have hsym : w ⬝ᵥ (M *ᵥ e₀) = e₀ ⬝ᵥ (M *ᵥ w) := by
    calc w ⬝ᵥ (M *ᵥ e₀) = (w ᵥ* M) ⬝ᵥ e₀ := Matrix.dotProduct_mulVec w M e₀
      _ = (w ᵥ* Mᵀ) ⬝ᵥ e₀ := by rw [hM.eq]
      _ = (M *ᵥ w) ⬝ᵥ e₀ := by rw [Matrix.vecMul_transpose]
      _ = e₀ ⬝ᵥ (M *ᵥ w) := dotProduct_comm _ _
  rw [hsplit, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hsym]
  ring

private lemma quadModelTrajectoryCost_sub_nominal_eq_quad (ℓ : ℕ)
    {C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    {CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : ∀ t < ℓ, (C t).IsSymm) (hCTerm : CTerm.IsSymm) (α : ℝ) :
    quadModelTrajectoryCost A B L ℓ C CTerm α -
        quadModelTrajectoryCost A B L ℓ C CTerm 0 =
      α *
          (augStateVec (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
              (CTerm *ᵥ augStateVec (linForwardState A B L 1 ℓ) 0) +
            ∑ t ∈ Finset.range ℓ,
              augControlStateVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
                (C t *ᵥ
                  augControlStateVec (linForwardControl A B L 1 t)
                    (linForwardState A B L 1 t) 0)) +
        α ^ 2 *
          ((1 / 2 : ℝ) *
              (augStateVec (linForwardState A B L 1 ℓ) 0 ⬝ᵥ
                (CTerm *ᵥ augStateVec (linForwardState A B L 1 ℓ) 0)) +
            ∑ t ∈ Finset.range ℓ,
              (1 / 2 : ℝ) *
                (augControlStateVec (linForwardControl A B L 1 t)
                    (linForwardState A B L 1 t) 0 ⬝ᵥ
                  (C t *ᵥ
                    augControlStateVec (linForwardControl A B L 1 t)
                      (linForwardState A B L 1 t) 0))) := by
  have hzero_term :
      quadModelTrajectoryCost A B L ℓ C CTerm 0 =
        (1 / 2 : ℝ) *
            (augStateVec (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
              (CTerm *ᵥ augStateVec (0 : EuclideanSpace ℝ (Fin n)) 1)) +
          ∑ t ∈ Finset.range ℓ,
            (1 / 2 : ℝ) *
              (augControlStateVec (0 : EuclideanSpace ℝ (Fin m))
                  (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
                (C t *ᵥ
                  augControlStateVec (0 : EuclideanSpace ℝ (Fin m))
                    (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    simp only [quadModelTrajectoryCost_def, linForwardState_zero_step, linForwardControl_zero_step]
  rw [quadModelTrajectoryCost_def, hzero_term, linForwardState_eq_smul_one A B L α ℓ,
    quad_form_augState_one_expand hCTerm]
  have hsum :
      (∑ t ∈ Finset.range ℓ,
          (1 / 2 : ℝ) *
            (augControlStateVec (linForwardControl A B L α t)
                (linForwardState A B L α t) 1 ⬝ᵥ
              (C t *ᵥ
                augControlStateVec (linForwardControl A B L α t)
                  (linForwardState A B L α t) 1))) =
        (∑ t ∈ Finset.range ℓ,
            (1 / 2 : ℝ) *
              (augControlStateVec (0 : EuclideanSpace ℝ (Fin m))
                  (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
                (C t *ᵥ
                  augControlStateVec (0 : EuclideanSpace ℝ (Fin m))
                    (0 : EuclideanSpace ℝ (Fin n)) 1))) +
          α *
            (∑ t ∈ Finset.range ℓ,
              augControlStateVec (0 : EuclideanSpace ℝ (Fin m))
                  (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
                (C t *ᵥ
                  augControlStateVec (linForwardControl A B L 1 t)
                    (linForwardState A B L 1 t) 0)) +
          α ^ 2 *
            (∑ t ∈ Finset.range ℓ,
              (1 / 2 : ℝ) *
                (augControlStateVec (linForwardControl A B L 1 t)
                    (linForwardState A B L 1 t) 0 ⬝ᵥ
                  (C t *ᵥ
                    augControlStateVec (linForwardControl A B L 1 t)
                      (linForwardState A B L 1 t) 0))) := by
    have hterm : ∀ t ∈ Finset.range ℓ,
        (1 / 2 : ℝ) *
            (augControlStateVec (linForwardControl A B L α t)
                (linForwardState A B L α t) 1 ⬝ᵥ
              (C t *ᵥ
                augControlStateVec (linForwardControl A B L α t)
                  (linForwardState A B L α t) 1)) =
          (1 / 2 : ℝ) *
              (augControlStateVec (0 : EuclideanSpace ℝ (Fin m))
                  (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
                (C t *ᵥ
                  augControlStateVec (0 : EuclideanSpace ℝ (Fin m))
                    (0 : EuclideanSpace ℝ (Fin n)) 1)) +
            α *
              (augControlStateVec (0 : EuclideanSpace ℝ (Fin m))
                  (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
                (C t *ᵥ
                  augControlStateVec (linForwardControl A B L 1 t)
                    (linForwardState A B L 1 t) 0)) +
            α ^ 2 *
              ((1 / 2 : ℝ) *
                (augControlStateVec (linForwardControl A B L 1 t)
                    (linForwardState A B L 1 t) 0 ⬝ᵥ
                  (C t *ᵥ
                    augControlStateVec (linForwardControl A B L 1 t)
                      (linForwardState A B L 1 t) 0))) := by
      intro t ht
      rw [linForwardControl_eq_smul_one A B L α t, linForwardState_eq_smul_one A B L α t,
        quad_form_augControlState_one_expand (hC t (Finset.mem_range.mp ht))]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  ring

private lemma quadModelTrajectoryCost_one_telescope (ℓ : ℕ)
    {C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    {CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : ∀ t < ℓ, (C t).IsSymm) (hCTerm : CTerm.IsSymm)
    (hCuu : ∀ t < ℓ,
      (finBlock₀₀ (standardBackwardQ ℓ C (fun t ↦ augDynamicsMatrix (A t) (B t)) CTerm t)).PosDef) :
    let F := fun t ↦ augDynamicsMatrix (A t) (B t)
    let L := standardBackwardL ℓ C F CTerm
    let S := standardBackwardS ℓ C F CTerm
    quadModelTrajectoryCost A B L ℓ C CTerm 1 =
      (1 / 2 : ℝ) * (S 0 (Fin.last n) (Fin.last n)) := by
  dsimp only
  set F := fun t ↦ augDynamicsMatrix (A t) (B t)
  set Q := standardBackwardQ ℓ C F CTerm
  set L := standardBackwardL ℓ C F CTerm
  set S := standardBackwardS ℓ C F CTerm
  have hstep : ∀ t < ℓ,
      (1 / 2 : ℝ) *
          (augControlStateVec (linForwardControl A B L 1 t) (linForwardState A B L 1 t) 1 ⬝ᵥ
            (C t *ᵥ
              augControlStateVec (linForwardControl A B L 1 t) (linForwardState A B L 1 t) 1)) =
        (1 / 2 : ℝ) *
            (augStateVec (linForwardState A B L 1 t) 1 ⬝ᵥ
              (S t *ᵥ augStateVec (linForwardState A B L 1 t) 1)) -
          (1 / 2 : ℝ) *
            (augStateVec (linForwardState A B L 1 (t + 1)) 1 ⬝ᵥ
              (S (t + 1) *ᵥ augStateVec (linForwardState A B L 1 (t + 1)) 1)) := by
    intro t ht
    have hbell := bellman_actionValue_quadratic (C t) (F t) (S (t + 1))
      (linForwardControl A B L 1 t) (linForwardState A B L 1 t)
    have hopt := actionValue_quadratic_at_optimal
      (isSymm_standardBackwardQ ℓ F hC hCTerm ht) (hCuu t ht) (linForwardState A B L 1 t) 1
    have hF : F t *ᵥ augControlStateVec (linForwardControl A B L 1 t)
        (linForwardState A B L 1 t) 1 = augStateVec (linForwardState A B L 1 (t + 1)) 1 := by
      simp [F, linForwardState_succ]
    have hctrl : WithLp.toLp 2
        (-(standardFeedbackGain (Q t) *ᵥ augStateVec (linForwardState A B L 1 t) 1)) =
        linForwardControl A B L 1 t := rfl
    have hS : standardRiccatiStep (Q t) = S t := (standardBackwardS_of_lt ℓ C F CTerm ht).symm
    have hQ_eq : actionValueMatrix (C t) (F t) (S (t + 1)) = Q t := rfl
    rw [hQ_eq, hF] at hbell
    rw [hctrl, hS] at hopt
    linarith
  have hsum :
      (∑ t ∈ Finset.range ℓ,
          (1 / 2 : ℝ) *
            (augControlStateVec (linForwardControl A B L 1 t) (linForwardState A B L 1 t) 1 ⬝ᵥ
              (C t *ᵥ
                augControlStateVec (linForwardControl A B L 1 t)
                  (linForwardState A B L 1 t) 1))) =
        (1 / 2 : ℝ) *
            (augStateVec (linForwardState A B L 1 0) 1 ⬝ᵥ
              (S 0 *ᵥ augStateVec (linForwardState A B L 1 0) 1)) -
          (1 / 2 : ℝ) *
            (augStateVec (linForwardState A B L 1 ℓ) 1 ⬝ᵥ
              (S ℓ *ᵥ augStateVec (linForwardState A B L 1 ℓ) 1)) := by
    rw [Finset.sum_congr rfl fun t ht ↦ hstep t (Finset.mem_range.mp ht), Finset.sum_range_sub']
  rw [quadModelTrajectoryCost_def, hsum]
  have hSℓ : S ℓ = CTerm := standardBackwardS_self ℓ C F CTerm
  have hS0 : augStateVec (linForwardState A B L 1 0) 1 ⬝ᵥ
      (S 0 *ᵥ augStateVec (linForwardState A B L 1 0) 1) = S 0 (Fin.last n) (Fin.last n) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc]
  rw [hSℓ, hS0]
  ring

private lemma quadModelTrajectoryCost_quadCoeff_eq (ℓ : ℕ)
    {C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    {CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : ∀ t < ℓ, (C t).IsSymm) (hCTerm : CTerm.IsSymm)
    (hCuu : ∀ t < ℓ,
      (finBlock₀₀ (standardBackwardQ ℓ C (fun t ↦ augDynamicsMatrix (A t) (B t)) CTerm t)).PosDef) :
    let F := fun t ↦ augDynamicsMatrix (A t) (B t)
    let Q := standardBackwardQ ℓ C F CTerm
    let L := standardBackwardL ℓ C F CTerm
    (1 / 2 : ℝ) *
        (augStateVec (linForwardState A B L 1 ℓ) 0 ⬝ᵥ
          (CTerm *ᵥ augStateVec (linForwardState A B L 1 ℓ) 0)) +
      ∑ t ∈ Finset.range ℓ,
        (1 / 2 : ℝ) *
          (augControlStateVec (linForwardControl A B L 1 t) (linForwardState A B L 1 t) 0 ⬝ᵥ
            (C t *ᵥ
              augControlStateVec (linForwardControl A B L 1 t)
                (linForwardState A B L 1 t) 0)) =
      (1 / 2 : ℝ) * (-ilqrDirectionalDeriv ℓ Q L) := by
  dsimp only
  set F := fun t ↦ augDynamicsMatrix (A t) (B t)
  set Q := standardBackwardQ ℓ C F CTerm
  set L := standardBackwardL ℓ C F CTerm
  set S := standardBackwardS ℓ C F CTerm
  have hstep : ∀ t < ℓ,
      (1 / 2 : ℝ) *
          (augControlStateVec (linForwardControl A B L 1 t) (linForwardState A B L 1 t) 0 ⬝ᵥ
            (C t *ᵥ
              augControlStateVec (linForwardControl A B L 1 t) (linForwardState A B L 1 t) 0)) =
        (1 / 2 : ℝ) *
            (augStateVec (linForwardState A B L 1 t) 0 ⬝ᵥ
              (S t *ᵥ augStateVec (linForwardState A B L 1 t) 0)) -
          (1 / 2 : ℝ) *
            (augStateVec (linForwardState A B L 1 (t + 1)) 0 ⬝ᵥ
              (S (t + 1) *ᵥ augStateVec (linForwardState A B L 1 (t + 1)) 0)) +
          (1 / 2 : ℝ) * ((L t)ᵀ * finBlock₀₀ (Q t) * L t) (Fin.last n) (Fin.last n) := by
    intro t ht
    have hQ_bell :
        (1 / 2 : ℝ) *
            (augControlStateVec (linForwardControl A B L 1 t) (linForwardState A B L 1 t) 0 ⬝ᵥ
              (Q t *ᵥ
                augControlStateVec (linForwardControl A B L 1 t)
                  (linForwardState A B L 1 t) 0)) =
          (1 / 2 : ℝ) *
              (augControlStateVec (linForwardControl A B L 1 t)
                  (linForwardState A B L 1 t) 0 ⬝ᵥ
                (C t *ᵥ
                  augControlStateVec (linForwardControl A B L 1 t)
                    (linForwardState A B L 1 t) 0)) +
            (1 / 2 : ℝ) *
              (augStateVec (linForwardState A B L 1 (t + 1)) 0 ⬝ᵥ
                (S (t + 1) *ᵥ augStateVec (linForwardState A B L 1 (t + 1)) 0)) := by
      have hF : F t *ᵥ augControlStateVec (linForwardControl A B L 1 t)
          (linForwardState A B L 1 t) 0 = augStateVec (linForwardState A B L 1 (t + 1)) 0 := by
        simp [F, linForwardState_succ]
      rw [← hF, ← mul_add, ← dotProduct_actionValueMatrix_mulVec]
      rfl
    have hcomp := actionValue_quadratic_completion
      (isSymm_standardBackwardQ ℓ F hC hCTerm ht) (hCuu t ht)
      (linForwardState A B L 1 t) (linForwardControl A B L 1 t) 0
    have hres :
        (linForwardControl A B L 1 t).ofLp +
            standardFeedbackGain (Q t) *ᵥ augStateVec (linForwardState A B L 1 t) 0 =
          -(L t *ᵥ Pi.single (Fin.last n) 1) := by
      have hsplit : augStateVec (linForwardState A B L 1 t) 1 =
          augStateVec (linForwardState A B L 1 t) 0 +
            augStateVec (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simpa using augStateVec_add (linForwardState A B L 1 t) 0 0 1
      have he0 : augStateVec (0 : EuclideanSpace ℝ (Fin n)) 1 = Pi.single (Fin.last n) 1 := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      rw [linForwardControl_apply, hsplit, he0, Matrix.mulVec_add]
      change -(L t *ᵥ augStateVec (linForwardState A B L 1 t) 0 +
          L t *ᵥ Pi.single (Fin.last n) 1) +
        L t *ᵥ augStateVec (linForwardState A B L 1 t) 0 = _
      ext i; simp [add_comm]
    have hres_quad :
        ((linForwardControl A B L 1 t).ofLp +
            standardFeedbackGain (Q t) *ᵥ augStateVec (linForwardState A B L 1 t) 0) ⬝ᵥ
          (finBlock₀₀ (Q t) *ᵥ
            ((linForwardControl A B L 1 t).ofLp +
              standardFeedbackGain (Q t) *ᵥ augStateVec (linForwardState A B L 1 t) 0)) =
          ((L t)ᵀ * finBlock₀₀ (Q t) * L t) (Fin.last n) (Fin.last n) := by
      rw [hres, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
        transpose_mul_mul_last_last_eq_dotProduct]
    have hS : standardRiccatiStep (Q t) = S t := (standardBackwardS_of_lt ℓ C F CTerm ht).symm
    rw [hres_quad, hS] at hcomp
    linarith
  have hsum :
      (∑ t ∈ Finset.range ℓ,
          (1 / 2 : ℝ) *
            (augControlStateVec (linForwardControl A B L 1 t) (linForwardState A B L 1 t) 0 ⬝ᵥ
              (C t *ᵥ
                augControlStateVec (linForwardControl A B L 1 t)
                  (linForwardState A B L 1 t) 0))) =
        (1 / 2 : ℝ) *
            (augStateVec (linForwardState A B L 1 0) 0 ⬝ᵥ
              (S 0 *ᵥ augStateVec (linForwardState A B L 1 0) 0)) -
          (1 / 2 : ℝ) *
            (augStateVec (linForwardState A B L 1 ℓ) 0 ⬝ᵥ
              (S ℓ *ᵥ augStateVec (linForwardState A B L 1 ℓ) 0)) +
          ∑ t ∈ Finset.range ℓ,
            (1 / 2 : ℝ) * ((L t)ᵀ * finBlock₀₀ (Q t) * L t) (Fin.last n) (Fin.last n) := by
    rw [Finset.sum_congr rfl fun t ht ↦ hstep t (Finset.mem_range.mp ht)]
    simp_rw [Finset.sum_add_distrib, Finset.sum_range_sub']
  rw [hsum]
  have hSℓ : S ℓ = CTerm := standardBackwardS_self ℓ C F CTerm
  have hS0 : augStateVec (linForwardState A B L 1 0) 0 = 0 := by simp
  rw [hSℓ, hS0, ilqrDirectionalDeriv_def, ← Finset.sum_neg_distrib, Finset.mul_sum]
  simp only [zero_dotProduct, mul_zero, zero_sub, neg_neg]
  ring

/-- **Quadratic step-size cost-change identity**: under the linear-quadratic subproblem with
backward gains `L_t`, the predicted cost change `j_LQ(α) - j_LQ(0)` is an exact quadratic
function of `α`: `(-α + (1 / 2) * α ^ 2) * (-d)` where `d = ilqrDirectionalDeriv ℓ Q L`. -/
theorem quadModelTrajectoryCost_sub_nominal (ℓ : ℕ)
    {C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    {CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : ∀ t < ℓ, (C t).IsSymm) (hCTerm : CTerm.IsSymm)
    (hCuu : ∀ t < ℓ,
      (finBlock₀₀ (standardBackwardQ ℓ C (fun t ↦ augDynamicsMatrix (A t) (B t)) CTerm t)).PosDef)
    (α : ℝ) :
    let F := fun t ↦ augDynamicsMatrix (A t) (B t)
    let Q := standardBackwardQ ℓ C F CTerm
    let L := standardBackwardL ℓ C F CTerm
    quadModelTrajectoryCost A B L ℓ C CTerm α -
        quadModelTrajectoryCost A B L ℓ C CTerm 0 =
      (-α + (1 / 2 : ℝ) * α ^ 2) * (-ilqrDirectionalDeriv ℓ Q L) := by
  dsimp only
  set F := fun t ↦ augDynamicsMatrix (A t) (B t)
  set Q := standardBackwardQ ℓ C F CTerm
  set L := standardBackwardL ℓ C F CTerm
  set S := standardBackwardS ℓ C F CTerm
  have hq₂ := quadModelTrajectoryCost_quadCoeff_eq A B ℓ hC hCTerm hCuu
  have hα := quadModelTrajectoryCost_sub_nominal_eq_quad A B L ℓ hC hCTerm α
  have h1 := quadModelTrajectoryCost_sub_nominal_eq_quad A B L ℓ hC hCTerm 1
  have htel : quadModelTrajectoryCost A B L ℓ C CTerm 1 =
      (1 / 2 : ℝ) * (S 0 (Fin.last n) (Fin.last n)) :=
    quadModelTrajectoryCost_one_telescope A B ℓ hC hCTerm hCuu
  have h0_const :
      2 * quadModelTrajectoryCost A B L ℓ C CTerm 0 =
        CTerm (Fin.last n) (Fin.last n) +
          ∑ t ∈ Finset.range ℓ, C t (Fin.last (m + n)) (Fin.last (m + n)) := by
    rw [quadModelTrajectoryCost_def]
    have hterm :
        augStateVec (linForwardState A B L 0 ℓ) 1 ⬝ᵥ
            (CTerm *ᵥ augStateVec (linForwardState A B L 0 ℓ) 1) =
          CTerm (Fin.last n) (Fin.last n) := by
      simp [linForwardState_zero_step, dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc]
    have hstage : ∀ t ∈ Finset.range ℓ,
        augControlStateVec (linForwardControl A B L 0 t) (linForwardState A B L 0 t) 1 ⬝ᵥ
            (C t *ᵥ
              augControlStateVec (linForwardControl A B L 0 t) (linForwardState A B L 0 t) 1) =
          C t (Fin.last (m + n)) (Fin.last (m + n)) := by
      intro t _
      simp [linForwardState_zero_step, dotProduct, Matrix.mulVec, Fin.sum_univ_add,
        Fin.sum_univ_castSucc]
    rw [hterm, Finset.sum_congr rfl fun t ht ↦ by rw [hstage t ht], ← Finset.mul_sum]
    ring
  have hS0 : S 0 (Fin.last n) (Fin.last n) =
      2 * quadModelTrajectoryCost A B L ℓ C CTerm 0 + ilqrDirectionalDeriv ℓ Q L := by
    have hacc : S 0 (Fin.last n) (Fin.last n) =
        CTerm (Fin.last n) (Fin.last n) +
          (∑ t ∈ Finset.range ℓ, C t (Fin.last (m + n)) (Fin.last (m + n))) +
          ilqrDirectionalDeriv ℓ Q L :=
      standardBackwardS_last_last_eq A B ℓ C CTerm
    linarith
  dsimp only at hq₂
  rw [hq₂] at hα h1
  have hq₁ :
      augStateVec (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
          (CTerm *ᵥ augStateVec (linForwardState A B L 1 ℓ) 0) +
        ∑ t ∈ Finset.range ℓ,
          augControlStateVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
            (C t *ᵥ
              augControlStateVec (linForwardControl A B L 1 t) (linForwardState A B L 1 t) 0) =
        ilqrDirectionalDeriv ℓ Q L := by
    linarith
  rw [hq₁] at hα
  linarith

/-- **Global minimum at `α = 1`**: when `Q_{uu,t} ≻ 0` for all `t < ℓ`, the quadratic model cost
`j_LQ(α)` attains its global minimum over `ℝ` at `α = 1` with cost change `(1 / 2) * d`. -/
theorem quadModelTrajectoryCost_one_le (ℓ : ℕ)
    {C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    {CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : ∀ t < ℓ, (C t).IsSymm) (hCTerm : CTerm.IsSymm)
    (hCuu : ∀ t < ℓ,
      (finBlock₀₀ (standardBackwardQ ℓ C (fun t ↦ augDynamicsMatrix (A t) (B t)) CTerm t)).PosDef)
    (α : ℝ) :
    let F := fun t ↦ augDynamicsMatrix (A t) (B t)
    let L := standardBackwardL ℓ C F CTerm
    quadModelTrajectoryCost A B L ℓ C CTerm 1 ≤
      quadModelTrajectoryCost A B L ℓ C CTerm α := by
  dsimp only
  set F := fun t ↦ augDynamicsMatrix (A t) (B t)
  set Q := standardBackwardQ ℓ C F CTerm
  set L := standardBackwardL ℓ C F CTerm
  have hα := quadModelTrajectoryCost_sub_nominal A B ℓ hC hCTerm hCuu α
  have h1 := quadModelTrajectoryCost_sub_nominal A B ℓ hC hCTerm hCuu 1
  have hd : 0 ≤ -ilqrDirectionalDeriv ℓ Q L :=
    neg_nonneg.mpr (ilqrDirectionalDeriv_nonpos L ℓ fun t ht ↦ (hCuu t ht).posSemidef)
  have hmul : 0 ≤ ((1 / 2 : ℝ) * (α - 1) ^ 2) * (-ilqrDirectionalDeriv ℓ Q L) :=
    mul_nonneg (by positivity) hd
  linarith [show (-α + (1 / 2 : ℝ) * α ^ 2) * (-ilqrDirectionalDeriv ℓ Q L) -
      (-(1 : ℝ) + (1 / 2 : ℝ) * (1 : ℝ) ^ 2) * (-ilqrDirectionalDeriv ℓ Q L) =
      ((1 / 2 : ℝ) * (α - 1) ^ 2) * (-ilqrDirectionalDeriv ℓ Q L) by ring]

/-- Scalar derivative of `α ↦ quadModelTrajectoryCost ... α` at `α = 0` equals
`ilqrDirectionalDeriv ℓ Q L`. -/
theorem hasDerivAt_quadModelTrajectoryCost_zero (ℓ : ℕ)
    {C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    {CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : ∀ t < ℓ, (C t).IsSymm) (hCTerm : CTerm.IsSymm)
    (hCuu : ∀ t < ℓ,
      (finBlock₀₀ (standardBackwardQ ℓ C (fun t ↦ augDynamicsMatrix (A t) (B t)) CTerm t)).PosDef) :
    let F := fun t ↦ augDynamicsMatrix (A t) (B t)
    let Q := standardBackwardQ ℓ C F CTerm
    let L := standardBackwardL ℓ C F CTerm
    HasDerivAt (quadModelTrajectoryCost A B L ℓ C CTerm) (ilqrDirectionalDeriv ℓ Q L) 0 := by
  dsimp only
  set F := fun t ↦ augDynamicsMatrix (A t) (B t)
  set Q := standardBackwardQ ℓ C F CTerm
  set L := standardBackwardL ℓ C F CTerm
  have heq : quadModelTrajectoryCost A B L ℓ C CTerm =
      fun α : ℝ ↦ quadModelTrajectoryCost A B L ℓ C CTerm 0 +
        (-α + (1 / 2 : ℝ) * α ^ 2) * (-ilqrDirectionalDeriv ℓ Q L) := by
    ext α
    linarith [quadModelTrajectoryCost_sub_nominal A B ℓ hC hCTerm hCuu α]
  rw [heq]
  have hid : HasDerivAt (fun α : ℝ ↦ α) 1 0 := hasDerivAt_id 0
  have h1 : HasDerivAt (fun α : ℝ ↦ -α + (1 / 2 : ℝ) * α ^ 2) (-1) 0 := by
    have hsum := hid.neg.add ((hid.pow 2).const_mul (1 / 2 : ℝ))
    have hder :
        (-ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) +
          ContinuousLinearMap.toSpanSingleton ℝ
            ((1 / 2 : ℝ) * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1))) =
          ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) := by
      ext
      simp
    rw [hder] at hsum
    exact hsum
  have h2 : HasDerivAt
      (fun α : ℝ ↦ quadModelTrajectoryCost A B L ℓ C CTerm 0 +
        (-α + (1 / 2 : ℝ) * α ^ 2) * (-ilqrDirectionalDeriv ℓ Q L))
      (-1 * (-ilqrDirectionalDeriv ℓ Q L)) 0 :=
    (h1.mul_const (-ilqrDirectionalDeriv ℓ Q L)).const_add
      (quadModelTrajectoryCost A B L ℓ C CTerm 0)
  convert h2 using 1
  ring

/-- `deriv (quadModelTrajectoryCost ... ) 0 = ilqrDirectionalDeriv ℓ Q L`. -/
theorem deriv_quadModelTrajectoryCost_zero (ℓ : ℕ)
    {C : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ}
    {CTerm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hC : ∀ t < ℓ, (C t).IsSymm) (hCTerm : CTerm.IsSymm)
    (hCuu : ∀ t < ℓ,
      (finBlock₀₀ (standardBackwardQ ℓ C (fun t ↦ augDynamicsMatrix (A t) (B t)) CTerm t)).PosDef) :
    let F := fun t ↦ augDynamicsMatrix (A t) (B t)
    let Q := standardBackwardQ ℓ C F CTerm
    let L := standardBackwardL ℓ C F CTerm
    deriv (quadModelTrajectoryCost A B L ℓ C CTerm) 0 = ilqrDirectionalDeriv ℓ Q L :=
  (hasDerivAt_quadModelTrajectoryCost_zero A B ℓ hC hCTerm hCuu).deriv

/-- **Existence of an Armijo sufficient-decrease interval**: whenever `j : ℝ → ℝ` has derivative
`d < 0` at `0` and `0 < β < 1` (in particular `β ∈ (0, 1 / 2]`), there exists `α₀ > 0` such that
`j α - j 0 ≤ β * α * d < 0` for all `α ∈ (0, α₀)`. -/
theorem exists_armijo_step_of_hasDerivAt {j : ℝ → ℝ} {d β : ℝ}
    (hj : HasDerivAt j d 0) (hd : d < 0) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀, j α - j 0 ≤ β * α * d ∧ β * α * d < 0 := by
  have hε : 0 < (1 - β) * (-d) := mul_pos (sub_pos.mpr hβ₁) (neg_pos.mpr hd)
  have hev := Asymptotics.isLittleO_iff.mp hj.isLittleO hε
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨α₀, hα₀, hball⟩ := hev
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  have hdist : dist α 0 < α₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα.1]
    exact hα.2
  have hbound := hball hdist
  rw [sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hα.1, abs_le] at hbound
  refine ⟨?_, mul_neg_of_pos_of_neg (mul_pos hβ₀ hα.1) hd⟩
  linarith [hbound.2, show (1 - β) * (-d) * α + α * d = β * α * d by ring]

/-- **Finite termination of backtracking line search**: under the hypotheses of
`exists_armijo_step_of_hasDerivAt`, halving from `α = 1` (`α_k = (1 / 2) ^ k`) finds a valid
Armijo step `α_k ∈ (0, 1]` satisfying `j α_k - j 0 ≤ β * α_k * d < 0`. -/
theorem exists_pow_half_armijo_step {j : ℝ → ℝ} {d β : ℝ}
    (hj : HasDerivAt j d 0) (hd : d < 0) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ k : ℕ, j ((1 / 2 : ℝ) ^ k) - j 0 ≤ β * ((1 / 2 : ℝ) ^ k) * d ∧
      β * ((1 / 2 : ℝ) ^ k) * d < 0 := by
  obtain ⟨α₀, hα₀, harm⟩ := exists_armijo_step_of_hasDerivAt hj hd hβ₀ hβ₁
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hα₀ (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨k, harm ((1 / 2 : ℝ) ^ k) ⟨pow_pos (by norm_num) k, hk⟩⟩

end LinearizedForwardAndLineSearch

end Papers.arxiv_2609_21053
