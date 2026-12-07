module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Haas-Heger and Jur van den Berg,
   "Square Root Gauss-Newton iLQR", arXiv:2609.21053 (v1), https://arxiv.org/abs/2609.21053v1.
   Original paper copyright (c) 2026 Maximilian Haas-Heger and Jur van den Berg, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2609_21053.StandardILQR

import Mathlib.Algebra.Order.Star.Real

/-!
# Square-Root Gauss-Newton iLQR Backward Pass, Equivalence, and Complexity Analysis

Formalization of Section 4 of Maximilian Haas-Heger and Jur van den Berg,
*Square Root Gauss-Newton iLQR* (`arXiv:2609.21053v1`), proving exact mathematical equivalence
between the single-QR-per-stage square-root backward pass and the standard Gauss-Newton iLQR
Riccati backward pass, exact recovery of the line-search directional derivative from the
rightmost column of `U₀₁`, and the leading-order flop and crossover analysis:

1. **Stacked square-root matrices `M_t` and `M_ℓ` and Gram identities**:
   `sqrtTerminalStackMatrix` (`M_ℓ = UTerm * RTerm`) and `sqrtStageStackMatrix`
   (`M_t = [Ut * Rt; UNext * Ft]`), together with their Gram-reconstruction identities
   `M_ℓᵀ * M_ℓ = RTermᵀ * WTerm * RTerm` and `M_tᵀ * M_t = Q_t`.
2. **Single-step and full-trajectory square-root backward pass**: `sqrtBackwardStep`,
   single-step equivalence `sqrtBackwardStep_eq_standard` via `qlessUpperFactor_block_schur`,
   the full backward pass recursion `sqrtBackwardS`, `sqrtBackwardM`, and `sqrtBackwardL`,
   condition-number square-root scaling `l2CondNumber_sqrtBackwardS_eq_sqrt`, and the main
   trajectory equivalence `sqrtBackward_eq_standardBackward` establishing identical Cholesky
   Gram products `(√S_t)ᵀ * √S_t = S_t`, identical feedback gains `L_t`, and identical nonlinear
   forward-pass state and control rollouts `ilqrForwardState` and `ilqrForwardControl` for every
   step size `α : ℝ`.
3. **Line-search directional derivative from `U₀₁`**: `sqrtStepDirectionalTerm`, the single-stage
   identity `sqrtStepDirectionalTerm_eq`, and the trajectory sum
   `neg_ilqrDirectionalDeriv_eq_sum_sqrtStep` showing `-d = ∑_{t < ℓ} ‖(U_{01,t})_{:, last}‖₂²`.
4. **Computational complexity and crossover analysis**:
   `sqrtILQRFlops`, `stdILQRFlops`, `crossoverResidualDim`, the difference formula
   `sqrtILQRFlops_sub_stdILQRFlops`, the break-even equivalence `sqrtILQRFlops_eq_stdILQRFlops_iff`,
   the factor-of-two overhead upper bound `sqrtILQRFlops_le_two_mul_stdILQRFlops`, and the equal-
   dimension specialization `crossoverResidualDim_self` (`k = (7 / 6) * n` when `m = n`).

## Main declarations

- `sqrtTerminalStackMatrix`, `sqrtTerminalStackMatrix_def`, `sqrtTerminalStackMatrix_apply`,
  `sqrtStageStackMatrix`, `sqrtStageStackMatrix_def`, `sqrtStageStackMatrix_apply`,
  `transpose_sqrtTerminalStackMatrix_mul_self`, `transpose_sqrtStageStackMatrix_mul_self`.
- `sqrtBackwardStep`, `sqrtBackwardStep_def`, `sqrtBackwardStep_fst`, `sqrtBackwardStep_snd`,
  `sqrtBackwardStep_eq_standard`.
- `sqrtBackwardS`, `sqrtBackwardS_def`, `sqrtBackwardS_apply`, `sqrtBackwardS_self`,
  `sqrtBackwardS_of_ge`, `sqrtBackwardS_of_lt`, `sqrtBackwardM`, `sqrtBackwardM_def`,
  `sqrtBackwardM_apply`, `sqrtBackwardL`, `sqrtBackwardL_def`, `sqrtBackwardL_apply`,
  `sqrtBackward_eq_standardBackward_of_posDef`, `sqrtBackward_eq_standardBackward`,
  `l2CondNumber_sqrtBackwardS_eq_sqrt`.
- `sqrtStepDirectionalTerm`, `sqrtStepDirectionalTerm_def`, `sqrtStepDirectionalTerm_apply`,
  `sqrtStepDirectionalTerm_nonneg`, `sqrtStepDirectionalTerm_eq`,
  `neg_ilqrDirectionalDeriv_eq_sum_sqrtStep`, `neg_ilqrDirectionalDeriv_sqrtBackward_eq_sum`.
- `sqrtILQRFlops`, `sqrtILQRFlops_def`, `sqrtILQRFlops_apply`,
  `stdILQRFlops`, `stdILQRFlops_def`, `stdILQRFlops_apply`,
  `crossoverResidualDim`, `crossoverResidualDim_def`, `crossoverResidualDim_apply`,
  `sqrtILQRFlops_sub_stdILQRFlops`, `sqrtILQRFlops_eq_stdILQRFlops_iff`,
  `sqrtILQRFlops_lt_stdILQRFlops_iff`, `sqrtILQRFlops_le_two_mul_stdILQRFlops`,
  `crossoverResidualDim_self`.

## Source correspondence

In `source.tex` (`arXiv:2609.21053v1`):
- Section 4.1–4.2 (`\label{sec:sqrt}`,
  Eqs. `\eqref{eq:cholesky}`–`\eqref{eq:matrixm}`, line 375): `sqrtTerminalStackMatrix`,
  `sqrtStageStackMatrix`, `transpose_sqrtTerminalStackMatrix_mul_self`,
  `transpose_sqrtStageStackMatrix_mul_self`, `l2CondNumber_sqrtBackwardS_eq_sqrt`.
- Section 4.3 (Summary and forward-pass directional derivative, lines 361–378):
  `sqrtBackwardStep`, `sqrtBackwardStep_eq_standard`, `sqrtBackwardS`, `sqrtBackwardM`,
  `sqrtBackwardL`, `sqrtBackward_eq_standardBackward_of_posDef`,
  `sqrtBackward_eq_standardBackward`, `sqrtStepDirectionalTerm`, `sqrtStepDirectionalTerm_eq`,
  `neg_ilqrDirectionalDeriv_eq_sum_sqrtStep`, `neg_ilqrDirectionalDeriv_sqrtBackward_eq_sum`.
- Section 4.4 (Computational complexity and Eq. `\eqref{eq:crossover}`, lines 379–390):
  `sqrtILQRFlops`, `stdILQRFlops`, `crossoverResidualDim`, `sqrtILQRFlops_sub_stdILQRFlops`,
  `sqrtILQRFlops_eq_stdILQRFlops_iff`, `sqrtILQRFlops_lt_stdILQRFlops_iff`,
  `sqrtILQRFlops_le_two_mul_stdILQRFlops`, `crossoverResidualDim_self`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_21053

/-! ### 1. Stacked Square-Root Matrices `M_t` and `M_ℓ` and Gram Identities -/

section StackedMatrices

/-- Terminal stacked square-root residual matrix `M_ℓ = UTerm * RTerm ∈ ℝ^{pTerm × (n + 1)}`
initializing the square-root backward pass at stage `ℓ` (Section 4.3). -/
@[expose] def sqrtTerminalStackMatrix {pTerm kTerm n : ℕ}
    (UTerm : Matrix (Fin pTerm) (Fin kTerm) ℝ)
    (RTerm : Matrix (Fin kTerm) (Fin (n + 1)) ℝ) :
    Matrix (Fin pTerm) (Fin (n + 1)) ℝ :=
  UTerm * RTerm

/-- Definitional expansion of `sqrtTerminalStackMatrix`. -/
theorem sqrtTerminalStackMatrix_def {pTerm kTerm n : ℕ}
    (UTerm : Matrix (Fin pTerm) (Fin kTerm) ℝ)
    (RTerm : Matrix (Fin kTerm) (Fin (n + 1)) ℝ) :
    sqrtTerminalStackMatrix UTerm RTerm = UTerm * RTerm := rfl

/-- Entrywise evaluation of `sqrtTerminalStackMatrix`. -/
@[simp, grind =]
theorem sqrtTerminalStackMatrix_apply {pTerm kTerm n : ℕ}
    (UTerm : Matrix (Fin pTerm) (Fin kTerm) ℝ)
    (RTerm : Matrix (Fin kTerm) (Fin (n + 1)) ℝ)
    (i : Fin pTerm) (j : Fin (n + 1)) :
    sqrtTerminalStackMatrix UTerm RTerm i j = (UTerm * RTerm) i j := rfl

/-- Stage stacked square-root matrix
`M_t = [Ut * Rt; UNext * Ft] ∈ ℝ^{(pt + s) × (m + (n + 1))}` combining the stage residual
square-root factor `Ut * Rt` with the propagated cost-to-go factor `UNext * Ft`
(Eq. `\eqref{eq:matrixm}`). -/
@[expose] def sqrtStageStackMatrix {pt kt s m n : ℕ}
    (Ut : Matrix (Fin pt) (Fin kt) ℝ)
    (Rt : Matrix (Fin kt) (Fin (m + (n + 1))) ℝ)
    (UNext : Matrix (Fin s) (Fin (n + 1)) ℝ)
    (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ) :
    Matrix (Fin (pt + s)) (Fin (m + (n + 1))) ℝ :=
  stackFinRows (Ut * Rt) (UNext * Ft)

/-- Definitional expansion of `sqrtStageStackMatrix`. -/
theorem sqrtStageStackMatrix_def {pt kt s m n : ℕ}
    (Ut : Matrix (Fin pt) (Fin kt) ℝ)
    (Rt : Matrix (Fin kt) (Fin (m + (n + 1))) ℝ)
    (UNext : Matrix (Fin s) (Fin (n + 1)) ℝ)
    (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ) :
    sqrtStageStackMatrix Ut Rt UNext Ft = stackFinRows (Ut * Rt) (UNext * Ft) := rfl

/-- Entrywise evaluation of `sqrtStageStackMatrix`. -/
@[simp, grind =]
theorem sqrtStageStackMatrix_apply {pt kt s m n : ℕ}
    (Ut : Matrix (Fin pt) (Fin kt) ℝ)
    (Rt : Matrix (Fin kt) (Fin (m + (n + 1))) ℝ)
    (UNext : Matrix (Fin s) (Fin (n + 1)) ℝ)
    (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
    (i : Fin (pt + s)) (j : Fin (m + (n + 1))) :
    sqrtStageStackMatrix Ut Rt UNext Ft i j = stackFinRows (Ut * Rt) (UNext * Ft) i j := rfl

/-- Top row-block slice of `sqrtStageStackMatrix Ut Rt UNext Ft` equals `Ut * Rt`. -/
@[simp, grind =]
theorem submatrix_sqrtStageStackMatrix_castAdd {pt kt s m n : ℕ}
    (Ut : Matrix (Fin pt) (Fin kt) ℝ) (Rt : Matrix (Fin kt) (Fin (m + (n + 1))) ℝ)
    (UNext : Matrix (Fin s) (Fin (n + 1)) ℝ) (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ) :
    (sqrtStageStackMatrix Ut Rt UNext Ft).submatrix (Fin.castAdd s) id = Ut * Rt :=
  submatrix_stackFinRows_castAdd (Ut * Rt) (UNext * Ft)

/-- Bottom row-block slice of `sqrtStageStackMatrix Ut Rt UNext Ft` equals `UNext * Ft`. -/
@[simp, grind =]
theorem submatrix_sqrtStageStackMatrix_natAdd {pt kt s m n : ℕ}
    (Ut : Matrix (Fin pt) (Fin kt) ℝ) (Rt : Matrix (Fin kt) (Fin (m + (n + 1))) ℝ)
    (UNext : Matrix (Fin s) (Fin (n + 1)) ℝ) (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ) :
    (sqrtStageStackMatrix Ut Rt UNext Ft).submatrix (Fin.natAdd pt) id = UNext * Ft :=
  submatrix_stackFinRows_natAdd (Ut * Rt) (UNext * Ft)

/-- **Terminal Gram identity (`M_ℓᵀ M_ℓ = S_ℓ`)**: when `UTermᵀ * UTerm = WTerm`, the Gram matrix
of `sqrtTerminalStackMatrix UTerm RTerm` equals `gaussNewtonCostMatrix RTerm WTerm`. -/
theorem transpose_sqrtTerminalStackMatrix_mul_self {pTerm kTerm n : ℕ}
    {UTerm : Matrix (Fin pTerm) (Fin kTerm) ℝ} {WTerm : Matrix (Fin kTerm) (Fin kTerm) ℝ}
    (hWTerm : UTermᵀ * UTerm = WTerm) (RTerm : Matrix (Fin kTerm) (Fin (n + 1)) ℝ) :
    (sqrtTerminalStackMatrix UTerm RTerm)ᵀ * sqrtTerminalStackMatrix UTerm RTerm =
      gaussNewtonCostMatrix RTerm WTerm := by
  calc (sqrtTerminalStackMatrix UTerm RTerm)ᵀ * sqrtTerminalStackMatrix UTerm RTerm
      = RTermᵀ * (UTermᵀ * UTerm) * RTerm := by
        rw [sqrtTerminalStackMatrix_def]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = gaussNewtonCostMatrix RTerm WTerm := by
        rw [hWTerm, gaussNewtonCostMatrix_def]

/-- **Stage Gram identity (`M_tᵀ M_t = Q_t`, Eq. `\eqref{eq:matrixm}`)**: when `Utᵀ * Ut = Wt`
and `UNextᵀ * UNext = SNext`, the Gram matrix of `sqrtStageStackMatrix Ut Rt UNext Ft` equals
`actionValueMatrix (gaussNewtonCostMatrix Rt Wt) Ft SNext`. -/
theorem transpose_sqrtStageStackMatrix_mul_self {pt kt s m n : ℕ}
    {Ut : Matrix (Fin pt) (Fin kt) ℝ} {Wt : Matrix (Fin kt) (Fin kt) ℝ}
    {UNext : Matrix (Fin s) (Fin (n + 1)) ℝ} {SNext : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hWt : Utᵀ * Ut = Wt) (hSNext : UNextᵀ * UNext = SNext)
    (Rt : Matrix (Fin kt) (Fin (m + (n + 1))) ℝ)
    (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ) :
    (sqrtStageStackMatrix Ut Rt UNext Ft)ᵀ * sqrtStageStackMatrix Ut Rt UNext Ft =
      actionValueMatrix (gaussNewtonCostMatrix Rt Wt) Ft SNext := by
  rw [sqrtStageStackMatrix_def, transpose_stackFinRows_mul_self, actionValueMatrix_def,
    gaussNewtonCostMatrix_def]
  have h1 : (Ut * Rt)ᵀ * (Ut * Rt) = Rtᵀ * Wt * Rt := by
    calc (Ut * Rt)ᵀ * (Ut * Rt) = Rtᵀ * (Utᵀ * Ut) * Rt := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rtᵀ * Wt * Rt := by rw [hWt]
  have h2 : (UNext * Ft)ᵀ * (UNext * Ft) = Ftᵀ * SNext * Ft := by
    calc (UNext * Ft)ᵀ * (UNext * Ft) = Ftᵀ * (UNextᵀ * UNext) * Ft := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Ftᵀ * SNext * Ft := by rw [hSNext]
  rw [h1, h2]

end StackedMatrices

/-! ### 2. Square-Root Backward Pass Step and Full Trajectory Equivalence -/

section SquareRootBackwardPass

private lemma isSymm_transpose_mul_self {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (Mᵀ * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma finBlock₁₀_eq_transpose_finBlock₀₁_of_isSymm {m p : ℕ}
    {Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ} (hQ : Q.IsSymm) :
    finBlock₁₀ Q = (finBlock₀₁ Q)ᵀ := by
  ext i j
  exact (hQ.apply (Fin.natAdd m i) (Fin.castAdd p j)).symm

private lemma eq_fromFinBlocks_of_isSymm {m p : ℕ}
    {Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ} (hQ : Q.IsSymm) :
    Q = fromFinBlocks (finBlock₀₀ Q) (finBlock₀₁ Q) (finBlock₀₁ Q)ᵀ (finBlock₁₁ Q) := by
  rw [← finBlock₁₀_eq_transpose_finBlock₀₁_of_isSymm hQ, fromFinBlocks_finBlocks]

/-- Single backward-pass step of square-root Gauss-Newton iLQR (Section 4.3): forms the stacked
matrix `M_t = sqrtStageStackMatrix Ut Rt UNext Ft`, computes its Q-less upper-triangular QR
factor `U = qlessUpperFactor M_t`, and extracts `(L_t, √S_t) = (U₀₀⁻¹ U₀₁, U₁₁)`. -/
@[expose] def sqrtBackwardStep {pt kt s m n : ℕ}
    (Ut : Matrix (Fin pt) (Fin kt) ℝ)
    (Rt : Matrix (Fin kt) (Fin (m + (n + 1))) ℝ)
    (UNext : Matrix (Fin s) (Fin (n + 1)) ℝ)
    (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let U := qlessUpperFactor (sqrtStageStackMatrix Ut Rt UNext Ft)
  ((finBlock₀₀ U)⁻¹ * finBlock₀₁ U, finBlock₁₁ U)

/-- Definitional expansion of `sqrtBackwardStep`. -/
theorem sqrtBackwardStep_def {pt kt s m n : ℕ}
    (Ut : Matrix (Fin pt) (Fin kt) ℝ) (Rt : Matrix (Fin kt) (Fin (m + (n + 1))) ℝ)
    (UNext : Matrix (Fin s) (Fin (n + 1)) ℝ) (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ) :
    sqrtBackwardStep Ut Rt UNext Ft =
      let U := qlessUpperFactor (sqrtStageStackMatrix Ut Rt UNext Ft)
      ((finBlock₀₀ U)⁻¹ * finBlock₀₁ U, finBlock₁₁ U) := rfl

/-- First projection (feedback gain `L_t`) of `sqrtBackwardStep`. -/
@[simp, grind =]
theorem sqrtBackwardStep_fst {pt kt s m n : ℕ}
    (Ut : Matrix (Fin pt) (Fin kt) ℝ) (Rt : Matrix (Fin kt) (Fin (m + (n + 1))) ℝ)
    (UNext : Matrix (Fin s) (Fin (n + 1)) ℝ) (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ) :
    (sqrtBackwardStep Ut Rt UNext Ft).1 =
      (finBlock₀₀ (qlessUpperFactor (sqrtStageStackMatrix Ut Rt UNext Ft)))⁻¹ *
        finBlock₀₁ (qlessUpperFactor (sqrtStageStackMatrix Ut Rt UNext Ft)) := rfl

/-- Second projection (propagated Cholesky factor `√S_t`) of `sqrtBackwardStep`. -/
@[simp, grind =]
theorem sqrtBackwardStep_snd {pt kt s m n : ℕ}
    (Ut : Matrix (Fin pt) (Fin kt) ℝ) (Rt : Matrix (Fin kt) (Fin (m + (n + 1))) ℝ)
    (UNext : Matrix (Fin s) (Fin (n + 1)) ℝ) (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ) :
    (sqrtBackwardStep Ut Rt UNext Ft).2 =
      finBlock₁₁ (qlessUpperFactor (sqrtStageStackMatrix Ut Rt UNext Ft)) := rfl

/-- **Single-step equivalence between square-root and standard iLQR backward updates**: when
`Utᵀ * Ut = Wt`, `UNextᵀ * UNext = SNext`, `Q = actionValueMatrix (gaussNewtonCostMatrix Rt Wt) Ft
SNext`, and `finBlock₀₀ Q` is positive definite, `sqrtBackwardStep` produces the exact same
feedback gain `standardFeedbackGain Q` and a nonnegative-diagonal upper-triangular Cholesky
factor of `standardRiccatiStep Q`. -/
theorem sqrtBackwardStep_eq_standard {pt kt s m n : ℕ}
    {Ut : Matrix (Fin pt) (Fin kt) ℝ} {Wt : Matrix (Fin kt) (Fin kt) ℝ}
    {UNext : Matrix (Fin s) (Fin (n + 1)) ℝ} {SNext : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hWt : Utᵀ * Ut = Wt) (hSNext : UNextᵀ * UNext = SNext)
    (Rt : Matrix (Fin kt) (Fin (m + (n + 1))) ℝ)
    (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
    (hQ₀₀ :
      (finBlock₀₀ (actionValueMatrix (gaussNewtonCostMatrix Rt Wt) Ft SNext)).PosDef) :
    let Q := actionValueMatrix (gaussNewtonCostMatrix Rt Wt) Ft SNext
    (sqrtBackwardStep Ut Rt UNext Ft).1 = standardFeedbackGain Q ∧
      IsNonnegDiagUpperTriangular (sqrtBackwardStep Ut Rt UNext Ft).2 ∧
      (sqrtBackwardStep Ut Rt UNext Ft).2ᵀ * (sqrtBackwardStep Ut Rt UNext Ft).2 =
        standardRiccatiStep Q := by
  dsimp only
  set Q := actionValueMatrix (gaussNewtonCostMatrix Rt Wt) Ft SNext
  have hQsymm : Q.IsSymm :=
    isSymm_actionValueMatrix Ft
      (isSymm_gaussNewtonCostMatrix Rt (hWt ▸ isSymm_transpose_mul_self Ut))
      (hSNext ▸ isSymm_transpose_mul_self UNext)
  have hM :
      (sqrtStageStackMatrix Ut Rt UNext Ft)ᵀ * sqrtStageStackMatrix Ut Rt UNext Ft =
        fromFinBlocks (finBlock₀₀ Q) (finBlock₀₁ Q) (finBlock₀₁ Q)ᵀ (finBlock₁₁ Q) :=
    (transpose_sqrtStageStackMatrix_mul_self hWt hSNext Rt Ft).trans
      (eq_fromFinBlocks_of_isSymm hQsymm)
  obtain ⟨-, -, -, -, -, hgain, h11_nn, hschur⟩ := qlessUpperFactor_block_schur hQ₀₀ hM
  refine ⟨?_, h11_nn, ?_⟩
  · rw [sqrtBackwardStep_fst, hgain, standardFeedbackGain_def]
  · rw [sqrtBackwardStep_snd, hschur, ← standardRiccatiStep_eq_schurComplement hQ₀₀]

section TrajectoryRecursion

variable {m n pTerm kTerm : ℕ} {p k : ℕ → ℕ} (ℓ : ℕ)
  (U : ∀ t, Matrix (Fin (p t)) (Fin (k t)) ℝ)
  (R : ∀ t, Matrix (Fin (k t)) (Fin (m + (n + 1))) ℝ)
  (F : ℕ → Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
  (UTerm : Matrix (Fin pTerm) (Fin kTerm) ℝ)
  (RTerm : Matrix (Fin kTerm) (Fin (n + 1)) ℝ)

/-- Augmented cost-to-go Cholesky factor `√S_t ∈ ℝ^{(n + 1) × (n + 1)}` propagated by the
square-root Gauss-Newton iLQR backward pass from `√S_ℓ = qlessUpperFactor (UTerm * RTerm)` down to
`t = 0`. Returns `qlessUpperFactor (UTerm * RTerm)` for `t ≥ ℓ`. -/
@[expose] def sqrtBackwardS (t : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Nat.rec (motive := fun _ ↦ ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (fun _ ↦ qlessUpperFactor (sqrtTerminalStackMatrix UTerm RTerm))
    (fun _ ih s ↦ (sqrtBackwardStep (U s) (R s) (ih (s + 1)) (F s)).2)
    (ℓ - t) t

/-- Definitional expansion of `sqrtBackwardS`. -/
theorem sqrtBackwardS_def (t : ℕ) :
    sqrtBackwardS ℓ U R F UTerm RTerm t =
      Nat.rec (motive := fun _ ↦ ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (fun _ ↦ qlessUpperFactor (sqrtTerminalStackMatrix UTerm RTerm))
        (fun _ ih s ↦ (sqrtBackwardStep (U s) (R s) (ih (s + 1)) (F s)).2)
        (ℓ - t) t := rfl

/-- Entrywise evaluation of `sqrtBackwardS`. -/
@[simp, grind =]
theorem sqrtBackwardS_apply (t : ℕ) (i j : Fin (n + 1)) :
    sqrtBackwardS ℓ U R F UTerm RTerm t i j =
      (Nat.rec (motive := fun _ ↦ ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (fun _ ↦ qlessUpperFactor (sqrtTerminalStackMatrix UTerm RTerm))
        (fun _ ih s ↦ (sqrtBackwardStep (U s) (R s) (ih (s + 1)) (F s)).2)
        (ℓ - t) t) i j := rfl

/-- Terminal initialization `√S_ℓ = qlessUpperFactor (UTerm * RTerm)` for `sqrtBackwardS`. -/
@[simp, grind =]
theorem sqrtBackwardS_self :
    sqrtBackwardS ℓ U R F UTerm RTerm ℓ =
      qlessUpperFactor (sqrtTerminalStackMatrix UTerm RTerm) := by
  simp [sqrtBackwardS_def]

/-- Boundary evaluation `√S_t = qlessUpperFactor (UTerm * RTerm)` for `t ≥ ℓ`. -/
theorem sqrtBackwardS_of_ge {t : ℕ} (ht : ℓ ≤ t) :
    sqrtBackwardS ℓ U R F UTerm RTerm t =
      qlessUpperFactor (sqrtTerminalStackMatrix UTerm RTerm) := by
  simp [sqrtBackwardS_def, Nat.sub_eq_zero_of_le ht]

/-- Backward recursion step `√S_t = (sqrtBackwardStep (U t) (R t) (√S_{t + 1}) (F t)).2` for
`t < ℓ`. -/
theorem sqrtBackwardS_of_lt {t : ℕ} (ht : t < ℓ) :
    sqrtBackwardS ℓ U R F UTerm RTerm t =
      (sqrtBackwardStep (U t) (R t) (sqrtBackwardS ℓ U R F UTerm RTerm (t + 1)) (F t)).2 := by
  have hsub : ℓ - t = (ℓ - (t + 1)) + 1 := by omega
  rw [sqrtBackwardS_def, hsub]
  rfl

/-- Stacked matrix `M_t = [U_t * R_t; √S_{t + 1} * F_t]` constructed at stage `t` of the
square-root Gauss-Newton iLQR backward pass. -/
@[expose] def sqrtBackwardM (t : ℕ) : Matrix (Fin (p t + (n + 1))) (Fin (m + (n + 1))) ℝ :=
  sqrtStageStackMatrix (U t) (R t) (sqrtBackwardS ℓ U R F UTerm RTerm (t + 1)) (F t)

/-- Definitional expansion of `sqrtBackwardM`. -/
theorem sqrtBackwardM_def (t : ℕ) :
    sqrtBackwardM ℓ U R F UTerm RTerm t =
      sqrtStageStackMatrix (U t) (R t) (sqrtBackwardS ℓ U R F UTerm RTerm (t + 1)) (F t) := rfl

/-- Entrywise evaluation of `sqrtBackwardM`. -/
@[simp, grind =]
theorem sqrtBackwardM_apply (t : ℕ) (i : Fin (p t + (n + 1))) (j : Fin (m + (n + 1))) :
    sqrtBackwardM ℓ U R F UTerm RTerm t i j =
      sqrtStageStackMatrix (U t) (R t) (sqrtBackwardS ℓ U R F UTerm RTerm (t + 1)) (F t) i j :=
  rfl

/-- Linear feedback gain `L_t = U_{00,t}⁻¹ * U_{01,t}` extracted at stage `t` of the square-root
Gauss-Newton iLQR backward pass. -/
@[expose] def sqrtBackwardL (t : ℕ) : Matrix (Fin m) (Fin (n + 1)) ℝ :=
  (sqrtBackwardStep (U t) (R t) (sqrtBackwardS ℓ U R F UTerm RTerm (t + 1)) (F t)).1

/-- Definitional expansion of `sqrtBackwardL`. -/
theorem sqrtBackwardL_def (t : ℕ) :
    sqrtBackwardL ℓ U R F UTerm RTerm t =
      (sqrtBackwardStep (U t) (R t) (sqrtBackwardS ℓ U R F UTerm RTerm (t + 1)) (F t)).1 := rfl

/-- Entrywise evaluation of `sqrtBackwardL`. -/
@[simp, grind =]
theorem sqrtBackwardL_apply (t : ℕ) (i : Fin m) (j : Fin (n + 1)) :
    sqrtBackwardL ℓ U R F UTerm RTerm t i j =
      (sqrtBackwardStep (U t) (R t) (sqrtBackwardS ℓ U R F UTerm RTerm (t + 1)) (F t)).1 i j :=
  rfl

end TrajectoryRecursion

private lemma ilqrForwardState_congr_gain {n m : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xStar : ℕ → EuclideanSpace ℝ (Fin n)) (uStar : ℕ → EuclideanSpace ℝ (Fin m))
    {L₁ L₂ : ℕ → Matrix (Fin m) (Fin (n + 1)) ℝ} {ℓ : ℕ}
    (hL : ∀ s < ℓ, L₁ s = L₂ s) (α : ℝ) {t : ℕ} (ht : t ≤ ℓ) :
    ilqrForwardState f xStar uStar L₁ α t = ilqrForwardState f xStar uStar L₂ α t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have htℓ : t < ℓ := Nat.lt_of_succ_le ht
    rw [ilqrForwardState_succ, ilqrForwardState_succ, ilqrForwardControl_apply,
      ilqrForwardControl_apply, ih htℓ.le, hL t htℓ]

private lemma ilqrForwardControl_congr_gain {n m : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (xStar : ℕ → EuclideanSpace ℝ (Fin n)) (uStar : ℕ → EuclideanSpace ℝ (Fin m))
    {L₁ L₂ : ℕ → Matrix (Fin m) (Fin (n + 1)) ℝ} {ℓ : ℕ}
    (hL : ∀ s < ℓ, L₁ s = L₂ s) (α : ℝ) {t : ℕ} (ht : t < ℓ) :
    ilqrForwardControl f xStar uStar L₁ α t = ilqrForwardControl f xStar uStar L₂ α t := by
  rw [ilqrForwardControl_apply, ilqrForwardControl_apply,
    ilqrForwardState_congr_gain f xStar uStar hL α ht.le, hL t ht]

/-- **Trajectory backward-pass equivalence (general Gauss-Newton cost-matrix form)**: whenever
`(U t)ᵀ * U t = W t`, `UTermᵀ * UTerm = WTerm`, and each control cost block
`finBlock₀₀ (gaussNewtonCostMatrix (R t) (W t))` is positive definite for `t < ℓ`, the square-root
backward pass propagates nonnegative-diagonal upper-triangular Cholesky factors `√S_t` of
`standardBackwardS` and extracts identical feedback gains `L_t` and forward-pass rollouts. -/
theorem sqrtBackward_eq_standardBackward_of_posDef {m n pTerm kTerm : ℕ} {p k : ℕ → ℕ} (ℓ : ℕ)
    (U : ∀ t, Matrix (Fin (p t)) (Fin (k t)) ℝ)
    (R : ∀ t, Matrix (Fin (k t)) (Fin (m + (n + 1))) ℝ)
    (W : ∀ t, Matrix (Fin (k t)) (Fin (k t)) ℝ)
    (F : ℕ → Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
    (UTerm : Matrix (Fin pTerm) (Fin kTerm) ℝ) (RTerm : Matrix (Fin kTerm) (Fin (n + 1)) ℝ)
    (WTerm : Matrix (Fin kTerm) (Fin kTerm) ℝ)
    (hU : ∀ t < ℓ, (U t)ᵀ * U t = W t) (hUTerm : UTermᵀ * UTerm = WTerm)
    (hCuu : ∀ t < ℓ, (finBlock₀₀ (gaussNewtonCostMatrix (R t) (W t))).PosDef) :
    let C := fun t ↦ gaussNewtonCostMatrix (R t) (W t)
    let CTerm := gaussNewtonCostMatrix RTerm WTerm
    (∀ t ≤ ℓ,
      IsNonnegDiagUpperTriangular (sqrtBackwardS ℓ U R F UTerm RTerm t) ∧
        (sqrtBackwardS ℓ U R F UTerm RTerm t)ᵀ * sqrtBackwardS ℓ U R F UTerm RTerm t =
          standardBackwardS ℓ C F CTerm t) ∧
    (∀ t < ℓ,
      sqrtBackwardL ℓ U R F UTerm RTerm t = standardBackwardL ℓ C F CTerm t) ∧
    (∀ (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (xStar : ℕ → EuclideanSpace ℝ (Fin n)) (uStar : ℕ → EuclideanSpace ℝ (Fin m))
      (α : ℝ),
      (∀ t ≤ ℓ,
        ilqrForwardState f xStar uStar (sqrtBackwardL ℓ U R F UTerm RTerm) α t =
          ilqrForwardState f xStar uStar (standardBackwardL ℓ C F CTerm) α t) ∧
      (∀ t < ℓ,
        ilqrForwardControl f xStar uStar (sqrtBackwardL ℓ U R F UTerm RTerm) α t =
          ilqrForwardControl f xStar uStar (standardBackwardL ℓ C F CTerm) α t)) := by
  dsimp only
  set C := fun t ↦ gaussNewtonCostMatrix (R t) (W t)
  set CTerm := gaussNewtonCostMatrix RTerm WTerm
  have hS_aux : ∀ d t, t + d = ℓ →
      IsNonnegDiagUpperTriangular (sqrtBackwardS ℓ U R F UTerm RTerm t) ∧
        (sqrtBackwardS ℓ U R F UTerm RTerm t)ᵀ * sqrtBackwardS ℓ U R F UTerm RTerm t =
          standardBackwardS ℓ C F CTerm t := by
    intro d
    induction d with
    | zero =>
      intro t ht
      have htℓ : t = ℓ := by omega
      subst htℓ
      rw [sqrtBackwardS_self, standardBackwardS_self]
      refine ⟨isNonnegDiagUpperTriangular_qlessUpperFactor _, ?_⟩
      rw [transpose_qlessUpperFactor_mul_self,
        transpose_sqrtTerminalStackMatrix_mul_self hUTerm RTerm]
    | succ d ih =>
      intro t ht
      have htℓ : t < ℓ := by omega
      obtain ⟨_, hSnext_gram⟩ := ih (t + 1) (by omega)
      have hSnext_psd : (standardBackwardS ℓ C F CTerm (t + 1)).PosSemidef := by
        rw [← hSnext_gram, ← conjTranspose_eq_transpose_of_trivial]
        exact posSemidef_conjTranspose_mul_self _
      have hQuu_pd :
          (finBlock₀₀
            (actionValueMatrix (C t) (F t) (standardBackwardS ℓ C F CTerm (t + 1)))).PosDef :=
        posDef_finBlock₀₀_actionValueMatrix (F t) (hCuu t htℓ) hSnext_psd
      obtain ⟨_, hstep_nn, hstep_gram⟩ :=
        sqrtBackwardStep_eq_standard (hU t htℓ) hSnext_gram (R t) (F t) hQuu_pd
      rw [sqrtBackwardS_of_lt ℓ U R F UTerm RTerm htℓ,
        standardBackwardS_of_lt ℓ C F CTerm htℓ, standardBackwardQ_def]
      exact ⟨hstep_nn, hstep_gram⟩
  have hS_all : ∀ t ≤ ℓ,
      IsNonnegDiagUpperTriangular (sqrtBackwardS ℓ U R F UTerm RTerm t) ∧
        (sqrtBackwardS ℓ U R F UTerm RTerm t)ᵀ * sqrtBackwardS ℓ U R F UTerm RTerm t =
          standardBackwardS ℓ C F CTerm t :=
    fun t ht ↦ hS_aux (ℓ - t) t (by omega)
  have hL_all : ∀ t < ℓ,
      sqrtBackwardL ℓ U R F UTerm RTerm t = standardBackwardL ℓ C F CTerm t := by
    intro t ht
    obtain ⟨_, hSnext_gram⟩ := hS_all (t + 1) (by omega)
    have hSnext_psd : (standardBackwardS ℓ C F CTerm (t + 1)).PosSemidef := by
      rw [← hSnext_gram, ← conjTranspose_eq_transpose_of_trivial]
      exact posSemidef_conjTranspose_mul_self _
    have hQuu_pd :
        (finBlock₀₀
          (actionValueMatrix (C t) (F t) (standardBackwardS ℓ C F CTerm (t + 1)))).PosDef :=
      posDef_finBlock₀₀_actionValueMatrix (F t) (hCuu t ht) hSnext_psd
    obtain ⟨hstep_L, _, _⟩ :=
      sqrtBackwardStep_eq_standard (hU t ht) hSnext_gram (R t) (F t) hQuu_pd
    rw [sqrtBackwardL_def, standardBackwardL_def, standardBackwardQ_def]
    exact hstep_L
  refine ⟨hS_all, hL_all, fun f xStar uStar α ↦
    ⟨fun _ ht ↦ ilqrForwardState_congr_gain f xStar uStar hL_all α ht,
     fun _ ht ↦ ilqrForwardControl_congr_gain f xStar uStar hL_all α ht⟩⟩

/-- **Main Square-Root / Standard Gauss-Newton iLQR Equivalence Theorem (Section 4.3)**: under
weight square-root factorizations `(U t)ᵀ * U t = W t`, `UTermᵀ * UTerm = WTerm`, positive-definite
stage weights `(W t).PosDef`, positive-semidefinite terminal weight `WTerm.PosSemidef`, and full
column rank `(Ju t).rank = m` for `t < ℓ`:
1. Every propagated factor `√S_t` (`t ≤ ℓ`) is upper triangular with nonnegative diagonal and
   satisfies `(√S_t)ᵀ * √S_t = S_t`.
2. Every extracted feedback gain `L_t` (`t < ℓ`) equals `standardBackwardL`.
3. For every step size `α : ℝ`, the nonlinear forward-pass state and control trajectories
   generated by `sqrtBackwardL` and `standardBackwardL` coincide identically. -/
theorem sqrtBackward_eq_standardBackward {m n pTerm kTerm : ℕ} {p k : ℕ → ℕ} (ℓ : ℕ)
    (Ju : ∀ t, Matrix (Fin (k t)) (Fin m) ℝ)
    (Jx : ∀ t, Matrix (Fin (k t)) (Fin n) ℝ)
    (r₀ : ∀ t, Fin (k t) → ℝ)
    (U : ∀ t, Matrix (Fin (p t)) (Fin (k t)) ℝ)
    (W : ∀ t, Matrix (Fin (k t)) (Fin (k t)) ℝ)
    (F : ℕ → Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
    (UTerm : Matrix (Fin pTerm) (Fin kTerm) ℝ) (RTerm : Matrix (Fin kTerm) (Fin (n + 1)) ℝ)
    (WTerm : Matrix (Fin kTerm) (Fin kTerm) ℝ)
    (hU : ∀ t < ℓ, (U t)ᵀ * U t = W t) (hUTerm : UTermᵀ * UTerm = WTerm)
    (hW : ∀ t < ℓ, (W t).PosDef) (_hWTerm : WTerm.PosSemidef)
    (hJu : ∀ t < ℓ, (Ju t).rank = m) :
    let R := fun t ↦ augResidualMatrix (Ju t) (Jx t) (r₀ t)
    let C := fun t ↦ gaussNewtonCostMatrix (R t) (W t)
    let CTerm := gaussNewtonCostMatrix RTerm WTerm
    (∀ t ≤ ℓ,
      IsNonnegDiagUpperTriangular (sqrtBackwardS ℓ U R F UTerm RTerm t) ∧
        (sqrtBackwardS ℓ U R F UTerm RTerm t)ᵀ * sqrtBackwardS ℓ U R F UTerm RTerm t =
          standardBackwardS ℓ C F CTerm t) ∧
    (∀ t < ℓ,
      sqrtBackwardL ℓ U R F UTerm RTerm t = standardBackwardL ℓ C F CTerm t) ∧
    (∀ (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (xStar : ℕ → EuclideanSpace ℝ (Fin n)) (uStar : ℕ → EuclideanSpace ℝ (Fin m))
      (α : ℝ),
      (∀ t ≤ ℓ,
        ilqrForwardState f xStar uStar (sqrtBackwardL ℓ U R F UTerm RTerm) α t =
          ilqrForwardState f xStar uStar (standardBackwardL ℓ C F CTerm) α t) ∧
      (∀ t < ℓ,
        ilqrForwardControl f xStar uStar (sqrtBackwardL ℓ U R F UTerm RTerm) α t =
          ilqrForwardControl f xStar uStar (standardBackwardL ℓ C F CTerm) α t)) := by
  dsimp only
  refine sqrtBackward_eq_standardBackward_of_posDef ℓ U
    (fun t ↦ augResidualMatrix (Ju t) (Jx t) (r₀ t)) W F UTerm RTerm WTerm hU hUTerm
    (fun t ht ↦ ?_)
  rw [finBlock₀₀_def, gaussNewtonCostMatrix_augResidualMatrix_submatrix_castAdd]
  exact (posDef_transpose_mul_mul_iff_rank_eq (hW t ht) (Ju t)).mpr (hJu t ht)

/-- **Condition-number square-root property along the backward pass (`\label{sec:sqrt}`, line
307)**: whenever `standardBackwardS ℓ C F CTerm t` is positive definite, the Euclidean condition
number of `sqrtBackwardS ... t` equals `√(standardBackwardS ℓ C F CTerm t).l2CondNumber`. -/
theorem l2CondNumber_sqrtBackwardS_eq_sqrt {m n pTerm kTerm : ℕ} {p k : ℕ → ℕ} (ℓ : ℕ)
    (U : ∀ t, Matrix (Fin (p t)) (Fin (k t)) ℝ)
    (R : ∀ t, Matrix (Fin (k t)) (Fin (m + (n + 1))) ℝ)
    (W : ∀ t, Matrix (Fin (k t)) (Fin (k t)) ℝ)
    (F : ℕ → Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
    (UTerm : Matrix (Fin pTerm) (Fin kTerm) ℝ) (RTerm : Matrix (Fin kTerm) (Fin (n + 1)) ℝ)
    (WTerm : Matrix (Fin kTerm) (Fin kTerm) ℝ)
    (hU : ∀ t < ℓ, (U t)ᵀ * U t = W t) (hUTerm : UTermᵀ * UTerm = WTerm)
    (hCuu : ∀ t < ℓ, (finBlock₀₀ (gaussNewtonCostMatrix (R t) (W t))).PosDef)
    {t : ℕ} (ht : t ≤ ℓ)
    (hS :
      (standardBackwardS ℓ (fun s ↦ gaussNewtonCostMatrix (R s) (W s)) F
        (gaussNewtonCostMatrix RTerm WTerm) t).PosDef) :
    (sqrtBackwardS ℓ U R F UTerm RTerm t).l2CondNumber =
      Real.sqrt
        (standardBackwardS ℓ (fun s ↦ gaussNewtonCostMatrix (R s) (W s)) F
          (gaussNewtonCostMatrix RTerm WTerm) t).l2CondNumber := by
  obtain ⟨hS_all, _, _⟩ :=
    sqrtBackward_eq_standardBackward_of_posDef ℓ U R W F UTerm RTerm WTerm hU hUTerm hCuu
  exact l2CondNumber_eq_sqrt_of_transpose_mul_self_eq hS (hS_all t ht).2

end SquareRootBackwardPass

/-! ### 3. Line-Search Directional Derivative `-d` from Rightmost Column of `U₀₁` -/

section DirectionalDerivative

/-- Squared Euclidean norm `∑ i, (U₀₁ i (Fin.last n)) ^ 2` of the rightmost column of the
top-right QR block `U₀₁ ∈ ℝ^{m × (n + 1)}` (Section 4.3, line 377). -/
@[expose] def sqrtStepDirectionalTerm {m n : ℕ} (U₀₁ : Matrix (Fin m) (Fin (n + 1)) ℝ) : ℝ :=
  ∑ i : Fin m, (U₀₁ i (Fin.last n)) ^ 2

/-- Definitional expansion of `sqrtStepDirectionalTerm`. -/
theorem sqrtStepDirectionalTerm_def {m n : ℕ} (U₀₁ : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    sqrtStepDirectionalTerm U₀₁ = ∑ i : Fin m, (U₀₁ i (Fin.last n)) ^ 2 := rfl

/-- Evaluation of `sqrtStepDirectionalTerm`. -/
@[simp, grind =]
theorem sqrtStepDirectionalTerm_apply {m n : ℕ} (U₀₁ : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    sqrtStepDirectionalTerm U₀₁ = ∑ i : Fin m, (U₀₁ i (Fin.last n)) ^ 2 := rfl

/-- Nonnegativity of `sqrtStepDirectionalTerm U₀₁`. -/
theorem sqrtStepDirectionalTerm_nonneg {m n : ℕ} (U₀₁ : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    0 ≤ sqrtStepDirectionalTerm U₀₁ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Single-stage directional-derivative identity (Section 4.3, line 377)**: when
`U₀₀ᵀ * U₀₀ = Q₀₀`, `IsUnit U₀₀`, and `L = U₀₀⁻¹ * U₀₁`, the squared Euclidean length of the
rightmost column of `U₀₁` equals `(Lᵀ * Q₀₀ * L)_{last, last}`. -/
theorem sqrtStepDirectionalTerm_eq {m n : ℕ}
    {U₀₀ Q₀₀ : Matrix (Fin m) (Fin m) ℝ}
    {U₀₁ L : Matrix (Fin m) (Fin (n + 1)) ℝ}
    (hgram : U₀₀ᵀ * U₀₀ = Q₀₀) (hunit : IsUnit U₀₀) (hL : L = U₀₀⁻¹ * U₀₁) :
    sqrtStepDirectionalTerm U₀₁ = (Lᵀ * Q₀₀ * L) (Fin.last n) (Fin.last n) := by
  have hdet : IsUnit U₀₀.det := U₀₀.isUnit_iff_isUnit_det.mp hunit
  have hU₀₁ : U₀₀ * L = U₀₁ := by
    rw [hL, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hprod : Lᵀ * Q₀₀ * L = U₀₁ᵀ * U₀₁ := by
    calc Lᵀ * Q₀₀ * L = Lᵀ * (U₀₀ᵀ * U₀₀) * L := by rw [hgram]
      _ = (U₀₀ * L)ᵀ * (U₀₀ * L) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U₀₁ᵀ * U₀₁ := by rw [hU₀₁]
  rw [hprod, sqrtStepDirectionalTerm_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, sq]

/-- **Trajectory directional derivative `-d` from QR factors (Section 4.3, line 377)**: if each
stage stacked matrix `M t` satisfies `(M t)ᵀ * M t = Q t` with `Q t` symmetric,
`(finBlock₀₀ (Q t)).PosDef`, and `L t = (finBlock₀₀ (qlessUpperFactor (M t)))⁻¹ *
finBlock₀₁ (qlessUpperFactor (M t))`, then `-ilqrDirectionalDeriv ℓ Q L` equals the sum of
`sqrtStepDirectionalTerm (finBlock₀₁ (qlessUpperFactor (M t)))` over `t ∈ Finset.range ℓ`. -/
theorem neg_ilqrDirectionalDeriv_eq_sum_sqrtStep {m n : ℕ} {a : ℕ → ℕ} (ℓ : ℕ)
    (M : ∀ t, Matrix (Fin (a t)) (Fin (m + (n + 1))) ℝ)
    (Q : ℕ → Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ)
    (L : ℕ → Matrix (Fin m) (Fin (n + 1)) ℝ)
    (hQsymm : ∀ t < ℓ, (Q t).IsSymm)
    (hQuu : ∀ t < ℓ, (finBlock₀₀ (Q t)).PosDef)
    (hM : ∀ t < ℓ, (M t)ᵀ * M t = Q t)
    (hL : ∀ t < ℓ,
      L t = (finBlock₀₀ (qlessUpperFactor (M t)))⁻¹ * finBlock₀₁ (qlessUpperFactor (M t))) :
    -ilqrDirectionalDeriv ℓ Q L =
      ∑ t ∈ Finset.range ℓ, sqrtStepDirectionalTerm (finBlock₀₁ (qlessUpperFactor (M t))) := by
  rw [ilqrDirectionalDeriv_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htℓ : t < ℓ := Finset.mem_range.mp ht
  have hM_blocks :
      (M t)ᵀ * M t =
        fromFinBlocks (finBlock₀₀ (Q t)) (finBlock₀₁ (Q t)) (finBlock₀₁ (Q t))ᵀ
          (finBlock₁₁ (Q t)) :=
    (hM t htℓ).trans (eq_fromFinBlocks_of_isSymm (hQsymm t htℓ))
  obtain ⟨-, h00_eq, _, h00_unit, _, _, _, _⟩ :=
    qlessUpperFactor_block_schur (hQuu t htℓ) hM_blocks
  have h00_gram :
      (finBlock₀₀ (qlessUpperFactor (M t)))ᵀ * finBlock₀₀ (qlessUpperFactor (M t)) =
        finBlock₀₀ (Q t) := by
    rw [h00_eq, PosDef.transpose_upperCholesky_mul_self]
  rw [neg_neg, ← sqrtStepDirectionalTerm_eq h00_gram h00_unit (hL t htℓ)]

/-- Specialization of `neg_ilqrDirectionalDeriv_eq_sum_sqrtStep` to the full square-root
Gauss-Newton iLQR backward pass `sqrtBackwardM` and `sqrtBackwardL`. -/
theorem neg_ilqrDirectionalDeriv_sqrtBackward_eq_sum {m n pTerm kTerm : ℕ} {p k : ℕ → ℕ} (ℓ : ℕ)
    (U : ∀ t, Matrix (Fin (p t)) (Fin (k t)) ℝ)
    (R : ∀ t, Matrix (Fin (k t)) (Fin (m + (n + 1))) ℝ)
    (W : ∀ t, Matrix (Fin (k t)) (Fin (k t)) ℝ)
    (F : ℕ → Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
    (UTerm : Matrix (Fin pTerm) (Fin kTerm) ℝ) (RTerm : Matrix (Fin kTerm) (Fin (n + 1)) ℝ)
    (WTerm : Matrix (Fin kTerm) (Fin kTerm) ℝ)
    (hU : ∀ t < ℓ, (U t)ᵀ * U t = W t) (hUTerm : UTermᵀ * UTerm = WTerm)
    (hCuu : ∀ t < ℓ, (finBlock₀₀ (gaussNewtonCostMatrix (R t) (W t))).PosDef) :
    let C := fun t ↦ gaussNewtonCostMatrix (R t) (W t)
    let CTerm := gaussNewtonCostMatrix RTerm WTerm
    let Q := standardBackwardQ ℓ C F CTerm
    let L := sqrtBackwardL ℓ U R F UTerm RTerm
    let M := sqrtBackwardM ℓ U R F UTerm RTerm
    (-ilqrDirectionalDeriv ℓ Q L) =
      ∑ t ∈ Finset.range ℓ, sqrtStepDirectionalTerm (finBlock₀₁ (qlessUpperFactor (M t))) := by
  dsimp only
  set C := fun t ↦ gaussNewtonCostMatrix (R t) (W t)
  set CTerm := gaussNewtonCostMatrix RTerm WTerm
  obtain ⟨hS_all, _, _⟩ :=
    sqrtBackward_eq_standardBackward_of_posDef ℓ U R W F UTerm RTerm WTerm hU hUTerm hCuu
  refine neg_ilqrDirectionalDeriv_eq_sum_sqrtStep ℓ
    (sqrtBackwardM ℓ U R F UTerm RTerm)
    (standardBackwardQ ℓ C F CTerm)
    (sqrtBackwardL ℓ U R F UTerm RTerm)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨_, hSnext_gram⟩ := hS_all (t + 1) (by omega)
    have hSnext_symm : (standardBackwardS ℓ C F CTerm (t + 1)).IsSymm :=
      hSnext_gram ▸ isSymm_transpose_mul_self _
    have hCt_symm : (C t).IsSymm :=
      isSymm_gaussNewtonCostMatrix (R t) (hU t ht ▸ isSymm_transpose_mul_self (U t))
    exact isSymm_actionValueMatrix (F t) hCt_symm hSnext_symm
  · obtain ⟨_, hSnext_gram⟩ := hS_all (t + 1) (by omega)
    have hSnext_psd : (standardBackwardS ℓ C F CTerm (t + 1)).PosSemidef := by
      rw [← hSnext_gram, ← conjTranspose_eq_transpose_of_trivial]
      exact posSemidef_conjTranspose_mul_self _
    exact posDef_finBlock₀₀_actionValueMatrix (F t) (hCuu t ht) hSnext_psd
  · obtain ⟨_, hSnext_gram⟩ := hS_all (t + 1) (by omega)
    exact transpose_sqrtStageStackMatrix_mul_self (hU t ht) hSnext_gram (R t) (F t)

end DirectionalDerivative

/-! ### 4. Section 4.4 Computational Complexity and Crossover Analysis -/

section ComputationalComplexity

/-- Leading cubic floating-point operation count per backward-pass step of square-root iLQR
as a function of residual dimension `k`, control dimension `m`, and state dimension `n`
(Section 4.4, line 382). -/
@[expose] def sqrtILQRFlops (k m n : ℝ) : ℝ :=
  2 * k * (m + n) ^ 2 + (7 / 3 : ℝ) * n ^ 3 + 3 * m * n ^ 2 + m ^ 2 * n - (2 / 3 : ℝ) * m ^ 3

/-- Definitional expansion of `sqrtILQRFlops`. -/
theorem sqrtILQRFlops_def (k m n : ℝ) :
    sqrtILQRFlops k m n =
      2 * k * (m + n) ^ 2 + (7 / 3 : ℝ) * n ^ 3 + 3 * m * n ^ 2 + m ^ 2 * n -
        (2 / 3 : ℝ) * m ^ 3 := rfl

/-- Evaluation of `sqrtILQRFlops`. -/
@[simp, grind =]
theorem sqrtILQRFlops_apply (k m n : ℝ) :
    sqrtILQRFlops k m n =
      2 * k * (m + n) ^ 2 + (7 / 3 : ℝ) * n ^ 3 + 3 * m * n ^ 2 + m ^ 2 * n -
        (2 / 3 : ℝ) * m ^ 3 := rfl

/-- Leading cubic floating-point operation count per backward-pass step of standard iLQR
as a function of residual dimension `k`, control dimension `m`, and state dimension `n`
(Section 4.4, line 383). -/
@[expose] def stdILQRFlops (k m n : ℝ) : ℝ :=
  k * (m + n) ^ 2 + 3 * n ^ 3 + 5 * m * n ^ 2 + 2 * m ^ 2 * n + (1 / 3 : ℝ) * m ^ 3

/-- Definitional expansion of `stdILQRFlops`. -/
theorem stdILQRFlops_def (k m n : ℝ) :
    stdILQRFlops k m n =
      k * (m + n) ^ 2 + 3 * n ^ 3 + 5 * m * n ^ 2 + 2 * m ^ 2 * n + (1 / 3 : ℝ) * m ^ 3 := rfl

/-- Evaluation of `stdILQRFlops`. -/
@[simp, grind =]
theorem stdILQRFlops_apply (k m n : ℝ) :
    stdILQRFlops k m n =
      k * (m + n) ^ 2 + 3 * n ^ 3 + 5 * m * n ^ 2 + 2 * m ^ 2 * n + (1 / 3 : ℝ) * m ^ 3 := rfl

/-- Break-even residual dimension
`k = (m ^ 3 + m ^ 2 * n + 2 * m * n ^ 2 + (2 / 3) * n ^ 3) / (m + n) ^ 2`
at which square-root iLQR and standard iLQR have equal leading-order per-step flop counts
(Eq. `\eqref{eq:crossover}`). -/
@[expose] def crossoverResidualDim (m n : ℝ) : ℝ :=
  (m ^ 3 + m ^ 2 * n + 2 * m * n ^ 2 + (2 / 3 : ℝ) * n ^ 3) / (m + n) ^ 2

/-- Definitional expansion of `crossoverResidualDim`. -/
theorem crossoverResidualDim_def (m n : ℝ) :
    crossoverResidualDim m n =
      (m ^ 3 + m ^ 2 * n + 2 * m * n ^ 2 + (2 / 3 : ℝ) * n ^ 3) / (m + n) ^ 2 := rfl

/-- Evaluation of `crossoverResidualDim`. -/
@[simp, grind =]
theorem crossoverResidualDim_apply (m n : ℝ) :
    crossoverResidualDim m n =
      (m ^ 3 + m ^ 2 * n + 2 * m * n ^ 2 + (2 / 3 : ℝ) * n ^ 3) / (m + n) ^ 2 := rfl

/-- Exact polynomial difference between square-root and standard iLQR per-step flop counts. -/
theorem sqrtILQRFlops_sub_stdILQRFlops (k m n : ℝ) :
    sqrtILQRFlops k m n - stdILQRFlops k m n =
      k * (m + n) ^ 2 - (m ^ 3 + m ^ 2 * n + 2 * m * n ^ 2 + (2 / 3 : ℝ) * n ^ 3) := by
  rw [sqrtILQRFlops_def, stdILQRFlops_def]
  ring

/-- **Complexity break-even characterization (Eq. `\eqref{eq:crossover}`)**: for `m + n ≠ 0`,
square-root and standard iLQR have equal leading-order flop counts if and only if
`k = crossoverResidualDim m n`. -/
theorem sqrtILQRFlops_eq_stdILQRFlops_iff {k m n : ℝ} (hmn : m + n ≠ 0) :
    sqrtILQRFlops k m n = stdILQRFlops k m n ↔ k = crossoverResidualDim m n := by
  have hsq : (m + n) ^ 2 ≠ 0 := pow_ne_zero 2 hmn
  rw [← sub_eq_zero, sqrtILQRFlops_sub_stdILQRFlops, crossoverResidualDim_def, sub_eq_zero,
    eq_div_iff hsq]

/-- Below the crossover residual dimension `crossoverResidualDim m n` (when `m + n ≠ 0`),
square-root iLQR requires strictly fewer leading-order flops than standard iLQR. -/
theorem sqrtILQRFlops_lt_stdILQRFlops_iff {k m n : ℝ} (hmn : m + n ≠ 0) :
    sqrtILQRFlops k m n < stdILQRFlops k m n ↔ k < crossoverResidualDim m n := by
  have hpos : 0 < (m + n) ^ 2 := sq_pos_of_ne_zero hmn
  rw [← sub_lt_zero, sqrtILQRFlops_sub_stdILQRFlops, sub_lt_zero, crossoverResidualDim_def,
    lt_div_iff₀ hpos]

/-- **Factor-of-two overhead upper bound (Section 4.4, line 385)**: for all nonnegative dimensions
`k, m, n ≥ 0`, `sqrtILQRFlops k m n ≤ 2 * stdILQRFlops k m n`. -/
theorem sqrtILQRFlops_le_two_mul_stdILQRFlops (k m n : ℝ)
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    sqrtILQRFlops k m n ≤ 2 * stdILQRFlops k m n := by
  have hk_nonneg : 0 ≤ k * (m + n) ^ 2 := mul_nonneg hk (sq_nonneg (m + n))
  have hrem :
      0 ≤ (11 / 3 : ℝ) * n ^ 3 + 7 * m * n ^ 2 + 3 * m ^ 2 * n + (4 / 3 : ℝ) * m ^ 3 := by
    positivity
  have hid :
      sqrtILQRFlops k m n +
          ((11 / 3 : ℝ) * n ^ 3 + 7 * m * n ^ 2 + 3 * m ^ 2 * n + (4 / 3 : ℝ) * m ^ 3) +
          k * (m + n) ^ 2 =
        2 * stdILQRFlops k m n + k * (m + n) ^ 2 := by
    rw [sqrtILQRFlops_def, stdILQRFlops_def]
    ring
  linarith

/-- **Equal-dimension crossover specialization (Section 4.4, line 389)**: when `m = n` with
`n ≠ 0`, the break-even residual dimension is `crossoverResidualDim n n = (7 / 6) * n`. -/
theorem crossoverResidualDim_self {n : ℝ} (hn : n ≠ 0) :
    crossoverResidualDim n n = (7 / 6 : ℝ) * n := by
  have h2n : (n + n) ^ 2 ≠ 0 := by
    have : n + n ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero hn
    exact pow_ne_zero 2 this
  rw [crossoverResidualDim_def, div_eq_iff h2n]
  ring

end ComputationalComplexity

end Papers.arxiv_2609_21053
