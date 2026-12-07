module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Fang, Keyi Shen, Anutam Srinivasan,
   Glen Chou, "GPU-Parallel Linearization Error Bounds for Real-Time Robust Optimal Control of
   Nonlinear and Neural Network Dynamics", arXiv:2607.01203 (v1),
   https://arxiv.org/abs/2607.01203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2607_01203.RightInvertibleSLS
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Varying Finite-Horizon Riccati Solver, Dual Consistency, and Equivalent SLS Optimizers

Formalization of Proposition 1, Appendix C (Riccati recursion and matrix product unraveling), and
Appendix E (dual consistency weights and positive-definite cost Gram matrices) of
`arXiv:2607.01203v1`:
- Time-varying finite-horizon Riccati recursion with state-input cross-terms `Q^{ux}_{k,j}`,
  dynamic programming completion of squares, global optimality, uniqueness, and closed-loop matrix
  product unraveling (`\eqref{eq:backward_prop}`–`\eqref{eq:unravel_phi_t}`).
- Appendix E dual consistency weights `\beta_{k,j}`, `\tau_{k,j}`, and stacked cost matrices
  `\mathcal{Q}_{k,j}`, `\mathcal{Q}_{N,j}` with positive-definite Gram matrices under
  `\tilde{Q}, \tilde{Q}_N, \tilde{R} \succ 0` (`\eqref{eq:sls_cost_matrices_tau}`).
- Equivalent optimizers for the zonotope-scaled SLS QP `\eqref{eq:fastsls_qp}` and its
  LQR-structured reformulation `\eqref{eq:fastsls_qp_reform}`, including
  unconditional optimizer-set equivalence for general weights and unique optimizer coincidence under
  `\tilde{Q}, \tilde{Q}_N, \tilde{R} \succ 0`.

## Main declarations

- `Papers.arxiv_2607_01203.tvCrossGrad`, `tvRiccatiGain`, `tvRiccatiStep`, `tvRiccatiP`,
  `tvRiccatiK`, `tvTrajectory`, `tvLqrCost`, `tvOptTraj`, `tvOptControl`, `orderedMatProd`.
- `Papers.arxiv_2607_01203.tvRiccatiStep_completion_of_squares`,
  `tvRiccatiStep_isSymm_and_posSemidef`, `tvRiccatiP_isSymm_and_posSemidef`,
  `tvLqrCost_eq_completion_of_squares`, `tvLqrCost_eq_opt_iff`, `tvOptMatTraj_eq_orderedProd`.
- `Papers.arxiv_2607_01203.stackStateInputMat`, `stateInputBlockDiag`, `slsBetaStage`,
  `slsBetaTerm`, `slsDualTauStage`, `slsDualTauTerm`, `slsStageCostMat`, `slsTermCostMat`,
  `posDef_slsStageCostMat_transpose_mul_self`, `posDef_slsTermCostMat_transpose_mul_self`.
- `Papers.arxiv_2607_01203.IsCausalSLSFeasible`, `slsOrigObj`, `slsReformObj`,
  `slsOrigObj_isMin_iff_slsReformObj_isMin`, `prop_sls`, `prop_sls_dual_consistency`,
  `prop_sls_degenerate_nonunique_example`.

## Source correspondence

From `arxiv.tex` (`arXiv:2607.01203v1`, Section 5.1, Appendix C,
and Appendix E):
- `\label{prop:sls}`, `\eqref{eq:fastsls_qp}`, `\eqref{eq:fastsls_qp_reform}`,
  `\eqref{eq:fastsls_qp_var}` (`IsCausalSLSFeasible`, `slsOrigObj`, `slsReformObj`,
  `slsOrigObj_isMin_iff_slsReformObj_isMin`, `prop_sls`, `prop_sls_dual_consistency`).
- `\eqref{eq:backward_prop}`–`\eqref{eq:unravel_phi_t}` (`tvCrossGrad`, `tvRiccatiGain`,
  `tvRiccatiStep`, `tvRiccatiP`, `tvRiccatiK`, `tvLqrCost_eq_opt_iff`,
  `tvOptMatTraj_eq_orderedProd`).
- `\eqref{app:sls_consistency}`, `\eqref{eq:sls_cost_matrices_tau}` (`slsBetaStage`, `slsBetaTerm`,
  `slsDualTauStage`, `slsDualTauTerm`, `slsStageCostMat`, `slsTermCostMat`,
  `posDef_slsStageCostMat_transpose_mul_self`, `posDef_slsTermCostMat_transpose_mul_self`).

## Formalization Notes

1. In `\eqref{eq:backward_prop}` (App. C), `G_{N,j} = Q^x_{N,j}` is a typo for
   `P_{N,j} = Q^x_{N,j}`. In `\label{prop:sls}`, uniqueness of minimizers relies on the standing
   positive-definiteness assumption `\tilde{Q}, \tilde{Q}_N, \tilde{R} \succ 0` from Sec. 5.1 /
   App. E (for general positive semidefinite weights the sets of minimizers still coincide; see
   `prop_sls_degenerate_nonunique_example`).
-/

public section

namespace Papers.arxiv_2607_01203

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Time-varying finite-horizon Riccati solver
(`\eqref{eq:backward_prop}`–`\eqref{eq:unravel_phi_t}`) -/

section TimeVaryingRiccati

/-- Cross-term gradient `B_{k,j} = Q^{ux}_{k,j} + B_kᵀ P_{k+1,j} A_k` of `\eqref{eq:backward_prop}`.
-/
def tvCrossGrad {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Qux : Matrix (Fin nu) (Fin nx) ℝ) (Pnext : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nu) (Fin nx) ℝ :=
  Qux + Bᵀ * Pnext * A

/-- Time-varying Riccati feedback gain `K_{k,j} = -(Q^u_{k,j} + B_kᵀ P_{k+1,j} B_k)⁻¹ B_{k,j}` of
`\eqref{eq:backward_prop}`. -/
noncomputable def tvRiccatiGain {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (Qu : Matrix (Fin nu) (Fin nu) ℝ)
    (Qux : Matrix (Fin nu) (Fin nx) ℝ) (Pnext : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin nu) (Fin nx) ℝ :=
  -(Matrix.lqrControlHessian B Qu Pnext)⁻¹ * tvCrossGrad A B Qux Pnext

/-- Time-varying Riccati value recursion step
`P_{k,j} = Q^x_{k,j} + A_kᵀ P_{k+1,j} A_k + K_{k,j}ᵀ B_{k,j}` of `\eqref{eq:backward_prop}`. -/
noncomputable def tvRiccatiStep {nx nu : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (Qx : Matrix (Fin nx) (Fin nx) ℝ)
    (Qu : Matrix (Fin nu) (Fin nu) ℝ) (Qux : Matrix (Fin nu) (Fin nx) ℝ)
    (Pnext : Matrix (Fin nx) (Fin nx) ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  Qx + Aᵀ * Pnext * A + (tvRiccatiGain A B Qu Qux Pnext)ᵀ * tvCrossGrad A B Qux Pnext

/-- Backward time-varying Riccati matrix `P_{k,j}` initialized at `P_{N,j} = Q^x_{N,j}` (correcting
the typo `G_{N,j} = Q^x_{N,j}` in `\eqref{eq:backward_prop}`). -/
noncomputable def tvRiccatiP {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (Qx : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (Qu : ℕ → Matrix (Fin nu) (Fin nu) ℝ) (Qux : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (QN : Matrix (Fin nx) (Fin nx) ℝ) (N k : ℕ) : Matrix (Fin nx) (Fin nx) ℝ :=
  if k < N then
    tvRiccatiStep (A k) (B k) (Qx k) (Qu k) (Qux k) (tvRiccatiP A B Qx Qu Qux QN N (k + 1))
  else QN
termination_by N - k
decreasing_by omega

/-- Time-varying Riccati feedback gain `K_{k,j}` at step `k`. -/
noncomputable def tvRiccatiK {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (Qx : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (Qu : ℕ → Matrix (Fin nu) (Fin nu) ℝ) (Qux : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (QN : Matrix (Fin nx) (Fin nx) ℝ) (N k : ℕ) : Matrix (Fin nu) (Fin nx) ℝ :=
  tvRiccatiGain (A k) (B k) (Qu k) (Qux k) (tvRiccatiP A B Qx Qu Qux QN N (k + 1))

/-- Forward state trajectory `x_k` starting at `x_{k₀} = xInit` under time-varying `(A_k, B_k)`.
-/
def tvTrajectory {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (k₀ : ℕ) (xInit : Fin nx → ℝ)
    (u : ℕ → Fin nu → ℝ) : ℕ → Fin nx → ℝ
  | 0 => xInit
  | d + 1 =>
    let xk := tvTrajectory A B k₀ xInit u d
    A (k₀ + d) *ᵥ xk + B (k₀ + d) *ᵥ u (k₀ + d)

/-- Finite-horizon time-varying LQR cost with cross-terms over `k ∈ [k₀, N - 1]` plus terminal
cost at `N`. -/
def tvLqrCost {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (Qx : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (Qu : ℕ → Matrix (Fin nu) (Fin nu) ℝ) (Qux : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (QN : Matrix (Fin nx) (Fin nx) ℝ) (k₀ N : ℕ) (xInit : Fin nx → ℝ)
    (u : ℕ → Fin nu → ℝ) : ℝ :=
  (∑ k ∈ Finset.Ico k₀ N,
    let xk := tvTrajectory A B k₀ xInit u (k - k₀)
    xk ⬝ᵥ (Qx k *ᵥ xk) + 2 * (u k ⬝ᵥ (Qux k *ᵥ xk)) + u k ⬝ᵥ (Qu k *ᵥ u k)) +
    tvTrajectory A B k₀ xInit u (N - k₀) ⬝ᵥ (QN *ᵥ tvTrajectory A B k₀ xInit u (N - k₀))

/-- Optimal closed-loop state trajectory starting at `k₀` with initial state `xInit`. -/
noncomputable def tvOptTraj {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (Qx : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (Qu : ℕ → Matrix (Fin nu) (Fin nu) ℝ) (Qux : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (QN : Matrix (Fin nx) (Fin nx) ℝ) (k₀ N : ℕ) (xInit : Fin nx → ℝ) : ℕ → Fin nx → ℝ
  | 0 => xInit
  | d + 1 =>
    let xk := tvOptTraj A B Qx Qu Qux QN k₀ N xInit d
    (A (k₀ + d) + B (k₀ + d) * tvRiccatiK A B Qx Qu Qux QN N (k₀ + d)) *ᵥ xk

/-- Optimal time-varying Riccati feedback control sequence `u^*_k = K_k x^*_k` for `k₀ ≤ k < N`.
-/
noncomputable def tvOptControl {nx nu : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ) (Qx : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (Qu : ℕ → Matrix (Fin nu) (Fin nu) ℝ) (Qux : ℕ → Matrix (Fin nu) (Fin nx) ℝ)
    (QN : Matrix (Fin nx) (Fin nx) ℝ) (k₀ N : ℕ) (xInit : Fin nx → ℝ) (k : ℕ) : Fin nu → ℝ :=
  if k₀ ≤ k ∧ k < N then
    tvRiccatiK A B Qx Qu Qux QN N k *ᵥ tvOptTraj A B Qx Qu Qux QN k₀ N xInit (k - k₀)
  else 0

/-- Reverse-ordered matrix product `∏_{m=a}^{b-1} F m = F(b-1) ⋯ F(a)` (`1` when `b ≤ a`),
matching `\prod_{m=j+1}^{k-1} (A_m + B_m K_{m,j})` in `\eqref{eq:unravel_psi_t}`. -/
def orderedMatProd {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (a b : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if _h : a < b then F (b - 1) * orderedMatProd F a (b - 1) else 1
termination_by b
decreasing_by omega

/-- Single-step algebraic identity for `tvRiccatiStep` with cross-term `Qux`. -/
theorem tvRiccatiStep_completion_of_squares {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {Qx : Matrix (Fin nx) (Fin nx) ℝ} {Qu : Matrix (Fin nu) (Fin nu) ℝ}
    (Qux : Matrix (Fin nu) (Fin nx) ℝ) {Pnext : Matrix (Fin nx) (Fin nx) ℝ}
    (hQu : Qu.PosDef) (hPnext : Pnext.PosSemidef) (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    x ⬝ᵥ (Qx *ᵥ x) + 2 * (u ⬝ᵥ (Qux *ᵥ x)) + u ⬝ᵥ (Qu *ᵥ u) +
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (Pnext *ᵥ (A *ᵥ x + B *ᵥ u)) =
      x ⬝ᵥ (tvRiccatiStep A B Qx Qu Qux Pnext *ᵥ x) +
        (u - tvRiccatiGain A B Qu Qux Pnext *ᵥ x) ⬝ᵥ
          (Matrix.lqrControlHessian B Qu Pnext *ᵥ
            (u - tvRiccatiGain A B Qu Qux Pnext *ᵥ x)) := by
  let S := Matrix.lqrControlHessian B Qu Pnext
  let Bmat := tvCrossGrad A B Qux Pnext
  let K := tvRiccatiGain A B Qu Qux Pnext
  have hPsymm : Pnext.IsSymm := hPnext.isHermitian.isSymm
  have hSsymm : S.IsSymm := hQu.isHermitian.isSymm.add (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hPsymm.eq, Matrix.mul_assoc])
  have hSdet : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (Matrix.posDef_lqrControlHessian B hQu hPnext).isUnit
  have hSK : S * K = -Bmat := by
    simp [K, S, Bmat, tvRiccatiGain, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSdet]
  have hBmat_x : u ⬝ᵥ (Bmat *ᵥ x) = u ⬝ᵥ (Qux *ᵥ x) + (A *ᵥ x) ⬝ᵥ (Pnext *ᵥ (B *ᵥ u)) := by
    dsimp only [Bmat]; rw [tvCrossGrad, Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec u Bᵀ (Pnext *ᵥ (A *ᵥ x)), Matrix.vecMul_transpose,
      Matrix.IsSymm.dotProduct_mulVec_comm hPsymm]
  have hKx_term : (K *ᵥ x) ⬝ᵥ (S *ᵥ (K *ᵥ x)) = -(x ⬝ᵥ ((Kᵀ * Bmat) *ᵥ x)) := by
    rw [Matrix.mulVec_mulVec, hSK, Matrix.neg_mulVec, dotProduct_neg,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Kᵀ (Bmat *ᵥ x), Matrix.vecMul_transpose]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    Matrix.IsSymm.dotProduct_mulVec_comm hPsymm (x := B *ᵥ u) (y := A *ᵥ x),
    Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    Matrix.IsSymm.dotProduct_mulVec_comm hSsymm (x := u) (y := K *ᵥ x), hKx_term]
  have hAP : (A *ᵥ x) ⬝ᵥ (Pnext *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * Pnext * A) *ᵥ x) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec x Aᵀ (Pnext *ᵥ (A *ᵥ x)), Matrix.vecMul_transpose]
  have hBP : (B *ᵥ u) ⬝ᵥ (Pnext *ᵥ (B *ᵥ u)) = u ⬝ᵥ ((Bᵀ * Pnext * B) *ᵥ u) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec u Bᵀ (Pnext *ᵥ (B *ᵥ u)), Matrix.vecMul_transpose]
  dsimp only [K, S]
  rw [hAP, hBP, show u ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (Qu *ᵥ u) + u ⬝ᵥ ((Bᵀ * Pnext * B) *ᵥ u) by
      dsimp only [S]; rw [Matrix.lqrControlHessian_def, Matrix.add_mulVec, dotProduct_add],
    show x ⬝ᵥ (tvRiccatiStep A B Qx Qu Qux Pnext *ᵥ x) =
      x ⬝ᵥ (Qx *ᵥ x) + x ⬝ᵥ ((Aᵀ * Pnext * A) *ᵥ x) + x ⬝ᵥ ((Kᵀ * Bmat) *ᵥ x) by
      rw [tvRiccatiStep, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add],
    Matrix.IsSymm.dotProduct_mulVec_comm hSsymm (x := K *ᵥ x) (y := u),
    Matrix.mulVec_mulVec x S K, hSK, Matrix.neg_mulVec, dotProduct_neg, hBmat_x]
  dsimp only [K]; ring

/-- `tvRiccatiStep` preserves symmetry and positive semidefiniteness when the joint stage cost
matrix `[[Qx, Quxᵀ], [Qux, Qu]]` is positive semidefinite and `Qu` is positive definite. -/
theorem tvRiccatiStep_isSymm_and_posSemidef {nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {Qx : Matrix (Fin nx) (Fin nx) ℝ} {Qu : Matrix (Fin nu) (Fin nu) ℝ}
    {Qux : Matrix (Fin nu) (Fin nx) ℝ} {Pnext : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : (Matrix.fromBlocks Qx Quxᵀ Qux Qu).PosSemidef)
    (hQu : Qu.PosDef) (hPnext : Pnext.PosSemidef) :
    (tvRiccatiStep A B Qx Qu Qux Pnext).IsSymm ∧
      (tvRiccatiStep A B Qx Qu Qux Pnext).PosSemidef := by
  have hQxsymm : Qx.IsSymm := by
    ext a b
    simpa [Matrix.IsSymm] using congrFun (congrFun hS.isHermitian.eq (Sum.inl a)) (Sum.inl b)
  have hPsymm : Pnext.IsSymm := hPnext.isHermitian.isSymm
  have hS_hess_symm : (Matrix.lqrControlHessian B Qu Pnext).IsSymm :=
    hQu.isHermitian.isSymm.add (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hPsymm.eq, Matrix.mul_assoc])
  have hKB : (tvRiccatiGain A B Qu Qux Pnext)ᵀ * tvCrossGrad A B Qux Pnext =
      -(tvCrossGrad A B Qux Pnext)ᵀ * (Matrix.lqrControlHessian B Qu Pnext)⁻¹ *
        tvCrossGrad A B Qux Pnext := by
    rw [tvRiccatiGain, Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_nonsing_inv,
      hS_hess_symm.eq, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hsymm : (tvRiccatiStep A B Qx Qu Qux Pnext).IsSymm := by
    rw [tvRiccatiStep, hKB]
    refine (hQxsymm.add ?_).add ?_
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hPsymm.eq, Matrix.mul_assoc]
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
        Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hS_hess_symm.eq,
        Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]
  refine ⟨hsymm, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_⟩
  let u := tvRiccatiGain A B Qu Qux Pnext *ᵥ x
  have hcomp := tvRiccatiStep_completion_of_squares A B (Qx := Qx) Qux hQu hPnext x u
  rw [sub_self, Matrix.mulVec_zero, dotProduct_zero, add_zero] at hcomp
  have hjoint : 0 ≤ x ⬝ᵥ (Qx *ᵥ x) + 2 * (u ⬝ᵥ (Qux *ᵥ x)) + u ⬝ᵥ (Qu *ᵥ u) := by
    have hnn := hS.dotProduct_mulVec_nonneg (Sum.elim x u)
    have hQux_comm : x ⬝ᵥ (Quxᵀ *ᵥ u) = u ⬝ᵥ (Qux *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec x Quxᵀ u, Matrix.vecMul_transpose, dotProduct_comm]
    simp only [star_trivial, Matrix.fromBlocks_mulVec, dotProduct] at hnn
    rw [Fintype.sum_sum_type] at hnn
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Function.comp_def] at hnn
    change 0 ≤ (x ⬝ᵥ (Qx *ᵥ x) + x ⬝ᵥ (Quxᵀ *ᵥ u)) + (u ⬝ᵥ (Qux *ᵥ x) + u ⬝ᵥ (Qu *ᵥ u)) at hnn
    linarith
  have hnext_nn : 0 ≤ (A *ᵥ x + B *ᵥ u) ⬝ᵥ (Pnext *ᵥ (A *ᵥ x + B *ᵥ u)) := by
    simpa only [star_trivial] using hPnext.dotProduct_mulVec_nonneg (A *ᵥ x + B *ᵥ u)
  simp only [star_trivial] at ⊢; rw [← hcomp]; linarith

/-- Backward `tvRiccatiP` is symmetric and positive semidefinite at every step `k ≤ N`. -/
theorem tvRiccatiP_isSymm_and_posSemidef {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    {Qx : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {Qu : ℕ → Matrix (Fin nu) (Fin nu) ℝ}
    {Qux : ℕ → Matrix (Fin nu) (Fin nx) ℝ} {QN : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : ∀ k, (Matrix.fromBlocks (Qx k) (Qux k)ᵀ (Qux k) (Qu k)).PosSemidef)
    (hQu : ∀ k, (Qu k).PosDef) (hQN : QN.PosSemidef) (N k : ℕ) :
    (tvRiccatiP A B Qx Qu Qux QN N k).IsSymm ∧
      (tvRiccatiP A B Qx Qu Qux QN N k).PosSemidef := by
  by_cases hk : k < N
  · rw [tvRiccatiP, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    exact tvRiccatiStep_isSymm_and_posSemidef (A k) (B k) (hS k) (hQu k)
      (tvRiccatiP_isSymm_and_posSemidef A B hS hQu hQN N (k + 1)).2
  · rw [tvRiccatiP, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    exact ⟨hQN.isHermitian.isSymm, hQN⟩
termination_by N - k
decreasing_by omega

/-- Time-varying finite-horizon LQR completion of squares over `[k₀, N]`. -/
theorem tvLqrCost_eq_completion_of_squares {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    {Qx : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {Qu : ℕ → Matrix (Fin nu) (Fin nu) ℝ}
    {Qux : ℕ → Matrix (Fin nu) (Fin nx) ℝ} {QN : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : ∀ k, (Matrix.fromBlocks (Qx k) (Qux k)ᵀ (Qux k) (Qu k)).PosSemidef)
    (hQu : ∀ k, (Qu k).PosDef) (hQN : QN.PosSemidef)
    {k₀ N : ℕ} (hkN : k₀ ≤ N) (xInit : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    tvLqrCost A B Qx Qu Qux QN k₀ N xInit u =
      xInit ⬝ᵥ (tvRiccatiP A B Qx Qu Qux QN N k₀ *ᵥ xInit) +
        ∑ k ∈ Finset.Ico k₀ N,
          let xk := tvTrajectory A B k₀ xInit u (k - k₀)
          let Kk := tvRiccatiK A B Qx Qu Qux QN N k
          let Sk := Matrix.lqrControlHessian (B k) (Qu k)
            (tvRiccatiP A B Qx Qu Qux QN N (k + 1))
          (u k - Kk *ᵥ xk) ⬝ᵥ (Sk *ᵥ (u k - Kk *ᵥ xk)) := by
  let x := tvTrajectory A B k₀ xInit u
  let P := tvRiccatiP A B Qx Qu Qux QN N
  have htele : ∀ m, k₀ + m ≤ N →
      (∑ k ∈ Finset.Ico k₀ (k₀ + m),
        (x (k - k₀) ⬝ᵥ (Qx k *ᵥ x (k - k₀)) + 2 * (u k ⬝ᵥ (Qux k *ᵥ x (k - k₀))) +
          u k ⬝ᵥ (Qu k *ᵥ u k))) =
      x 0 ⬝ᵥ (P k₀ *ᵥ x 0) - x m ⬝ᵥ (P (k₀ + m) *ᵥ x m) +
        ∑ k ∈ Finset.Ico k₀ (k₀ + m),
          (u k - tvRiccatiK A B Qx Qu Qux QN N k *ᵥ x (k - k₀)) ⬝ᵥ
            (Matrix.lqrControlHessian (B k) (Qu k) (P (k + 1)) *ᵥ
              (u k - tvRiccatiK A B Qx Qu Qux QN N k *ᵥ x (k - k₀))) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega),
        Finset.sum_Ico_succ_top (by omega), ih (by omega), Nat.add_sub_cancel_left]
      have hkm : k₀ + m < N := by omega
      have hcomp := tvRiccatiStep_completion_of_squares (A (k₀ + m)) (B (k₀ + m))
        (Qx := Qx (k₀ + m)) (Qux (k₀ + m)) (hQu (k₀ + m))
        (tvRiccatiP_isSymm_and_posSemidef A B hS hQu hQN N (k₀ + m + 1)).2 (x m) (u (k₀ + m))
      have hP_step : P (k₀ + m) = tvRiccatiStep (A (k₀ + m)) (B (k₀ + m)) (Qx (k₀ + m))
          (Qu (k₀ + m)) (Qux (k₀ + m)) (P (k₀ + m + 1)) := by
        dsimp only [P]; rw [tvRiccatiP, ite_eq_left_iff.mpr (fun h ↦ absurd hkm h)]
      have hx_succ : x (m + 1) = A (k₀ + m) *ᵥ x m + B (k₀ + m) *ᵥ u (k₀ + m) := rfl
      rw [hx_succ, hP_step]; dsimp only [tvRiccatiK, P] at hcomp ⊢; linarith
  have hN_eq : k₀ + (N - k₀) = N := Nat.add_sub_cancel' hkN
  have hPN : P N = QN := by dsimp only [P]; rw [tvRiccatiP, ite_eq_right_iff.mpr (by omega)]
  have hmain := htele (N - k₀) (by omega)
  rw [hN_eq, hPN] at hmain; rw [tvLqrCost]; dsimp only [x, P, tvTrajectory] at hmain ⊢; linarith

private lemma tvTrajectory_eq_tvOptTraj_of_feedback {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (Qx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (Qu : ℕ → Matrix (Fin nu) (Fin nu) ℝ)
    (Qux : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (QN : Matrix (Fin nx) (Fin nx) ℝ)
    {k₀ N : ℕ} (xInit : Fin nx → ℝ) {u : ℕ → Fin nu → ℝ}
    (hu : ∀ k ∈ Finset.Ico k₀ N,
      u k = tvRiccatiK A B Qx Qu Qux QN N k *ᵥ tvTrajectory A B k₀ xInit u (k - k₀))
    (d : ℕ) (hd : k₀ + d ≤ N) :
    tvTrajectory A B k₀ xInit u d = tvOptTraj A B Qx Qu Qux QN k₀ N xInit d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hud := hu (k₀ + d) (Finset.mem_Ico.mpr ⟨Nat.le_add_right k₀ d, by omega⟩)
    rw [Nat.add_sub_cancel_left] at hud
    change A (k₀ + d) *ᵥ tvTrajectory A B k₀ xInit u d + B (k₀ + d) *ᵥ u (k₀ + d) =
      (A (k₀ + d) + B (k₀ + d) * tvRiccatiK A B Qx Qu Qux QN N (k₀ + d)) *ᵥ
        tvOptTraj A B Qx Qu Qux QN k₀ N xInit d
    rw [hud, ih (by omega), Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Global optimality and uniqueness of `tvOptControl` for time-varying finite-horizon LQR. -/
theorem tvLqrCost_eq_opt_iff {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    {Qx : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {Qu : ℕ → Matrix (Fin nu) (Fin nu) ℝ}
    {Qux : ℕ → Matrix (Fin nu) (Fin nx) ℝ} {QN : Matrix (Fin nx) (Fin nx) ℝ}
    (hS : ∀ k, (Matrix.fromBlocks (Qx k) (Qux k)ᵀ (Qux k) (Qu k)).PosSemidef)
    (hQu : ∀ k, (Qu k).PosDef) (hQN : QN.PosSemidef)
    {k₀ N : ℕ} (hkN : k₀ ≤ N) (xInit : Fin nx → ℝ) (u : ℕ → Fin nu → ℝ) :
    (tvLqrCost A B Qx Qu Qux QN k₀ N xInit (tvOptControl A B Qx Qu Qux QN k₀ N xInit) ≤
      tvLqrCost A B Qx Qu Qux QN k₀ N xInit u) ∧
    (tvLqrCost A B Qx Qu Qux QN k₀ N xInit u =
      tvLqrCost A B Qx Qu Qux QN k₀ N xInit (tvOptControl A B Qx Qu Qux QN k₀ N xInit) ↔
      ∀ k ∈ Finset.Ico k₀ N, u k = tvOptControl A B Qx Qu Qux QN k₀ N xInit k) := by
  let uStar := tvOptControl A B Qx Qu Qux QN k₀ N xInit
  let xStar := tvOptTraj A B Qx Qu Qux QN k₀ N xInit
  have htraj_star : ∀ d, k₀ + d ≤ N → tvTrajectory A B k₀ xInit uStar d = xStar d := by
    intro d _hd; induction d with
    | zero => rfl
    | succ d ih =>
      have hu_d : uStar (k₀ + d) = tvRiccatiK A B Qx Qu Qux QN N (k₀ + d) *ᵥ xStar d := by
        dsimp only [uStar, tvOptControl]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Nat.le_add_right k₀ d, by omega⟩ h),
          Nat.add_sub_cancel_left]
      change A (k₀ + d) *ᵥ tvTrajectory A B k₀ xInit uStar d + B (k₀ + d) *ᵥ uStar (k₀ + d) =
        (A (k₀ + d) + B (k₀ + d) * tvRiccatiK A B Qx Qu Qux QN N (k₀ + d)) *ᵥ xStar d
      rw [ih (by omega), hu_d, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have hopt_val : tvLqrCost A B Qx Qu Qux QN k₀ N xInit uStar =
      xInit ⬝ᵥ (tvRiccatiP A B Qx Qu Qux QN N k₀ *ᵥ xInit) := by
    rw [tvLqrCost_eq_completion_of_squares A B hS hQu hQN hkN xInit uStar,
      Finset.sum_eq_zero fun k hk ↦ ?_, add_zero]
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    dsimp only [uStar, tvOptControl]
    rw [htraj_star (k - k₀) (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk1, hk2⟩ h),
      sub_self, Matrix.mulVec_zero, dotProduct_zero]
  have hS_pos : ∀ k, (Matrix.lqrControlHessian (B k) (Qu k)
      (tvRiccatiP A B Qx Qu Qux QN N (k + 1))).PosDef := fun k ↦
    Matrix.posDef_lqrControlHessian (B k) (hQu k)
      (tvRiccatiP_isSymm_and_posSemidef A B hS hQu hQN N (k + 1)).2
  rw [hopt_val, tvLqrCost_eq_completion_of_squares A B hS hQu hQN hkN xInit u]
  have hnn : ∀ k ∈ Finset.Ico k₀ N,
      0 ≤ (u k - tvRiccatiK A B Qx Qu Qux QN N k *ᵥ tvTrajectory A B k₀ xInit u (k - k₀)) ⬝ᵥ
        (Matrix.lqrControlHessian (B k) (Qu k) (tvRiccatiP A B Qx Qu Qux QN N (k + 1)) *ᵥ
          (u k - tvRiccatiK A B Qx Qu Qux QN N k *ᵥ tvTrajectory A B k₀ xInit u (k - k₀))) :=
    fun k _ ↦ by simpa only [star_trivial] using (hS_pos k).posSemidef.dotProduct_mulVec_nonneg _
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg hnn), ?_⟩
  rw [add_eq_left, Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
  · have hv0 : ∀ k ∈ Finset.Ico k₀ N,
        u k = tvRiccatiK A B Qx Qu Qux QN N k *ᵥ tvTrajectory A B k₀ xInit u (k - k₀) := fun k hk ↦
      sub_eq_zero.mp ((hS_pos k).mulVec_injective (by
        simpa using (hS_pos k).posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h k hk)))
    intro k hk; rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    rw [hv0 k hk, tvTrajectory_eq_tvOptTraj_of_feedback A B Qx Qu Qux QN xInit hv0 (k - k₀)
      (by omega)]
    dsimp only [uStar, tvOptControl]; rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hk1, hk2⟩ h')]
  · rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    have htraj_eq : ∀ d, k₀ + d ≤ N →
        tvTrajectory A B k₀ xInit u d = tvTrajectory A B k₀ xInit uStar d := by
      intro d hd; induction d with
      | zero => rfl
      | succ d ih =>
        have hud := h (k₀ + d) (Finset.mem_Ico.mpr ⟨Nat.le_add_right k₀ d, by omega⟩)
        change A (k₀ + d) *ᵥ tvTrajectory A B k₀ xInit u d + B (k₀ + d) *ᵥ u (k₀ + d) =
          A (k₀ + d) *ᵥ tvTrajectory A B k₀ xInit uStar d + B (k₀ + d) *ᵥ uStar (k₀ + d)
        rw [ih (by omega), hud]
    rw [h k hk, htraj_eq (k - k₀) (by omega)]
    dsimp only [uStar, tvOptControl]
    dsimp only [xStar] at htraj_star
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hk1, hk2⟩ h'), ← htraj_star (k - k₀) (by omega),
      sub_self, Matrix.mulVec_zero, dotProduct_zero]

/-- Unraveling of closed-loop Riccati state and control matrices into the ordered matrix product
`\prod_{m=j+1}^{k-1} (A_m + B_m K_{m,j})` of `\eqref{eq:unravel_psi_t}` and
`\eqref{eq:unravel_phi_t}`. -/
theorem tvOptMatTraj_eq_orderedProd {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (Qx : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (Qu : ℕ → Matrix (Fin nu) (Fin nu) ℝ)
    (Qux : ℕ → Matrix (Fin nu) (Fin nx) ℝ) (QN : Matrix (Fin nx) (Fin nx) ℝ)
    {j k N : ℕ} (hjk : j < k) (_hkN : k ≤ N) :
    let K := tvRiccatiK A B Qx Qu Qux QN N
    let F := fun m ↦ A m + B m * K m
    (Matrix.of fun (r c : Fin nx) ↦
        tvOptTraj A B Qx Qu Qux QN (j + 1) N
          (fun a ↦ (1 : Matrix (Fin nx) (Fin nx) ℝ) a c) (k - (j + 1)) r) =
      orderedMatProd F (j + 1) k ∧
    (k < N →
      (Matrix.of fun (r : Fin nu) (c : Fin nx) ↦
          tvOptControl A B Qx Qu Qux QN (j + 1) N
            (fun a ↦ (1 : Matrix (Fin nx) (Fin nx) ℝ) a c) k r) =
        K k * orderedMatProd F (j + 1) k) := by
  intro K F
  have hcol : ∀ d,
      (Matrix.of fun (r c : Fin nx) ↦
        tvOptTraj A B Qx Qu Qux QN (j + 1) N
          (fun a ↦ (1 : Matrix (Fin nx) (Fin nx) ℝ) a c) d r) =
      orderedMatProd F (j + 1) (j + 1 + d) := by
    intro d; induction d with
    | zero =>
      simp only [Nat.add_zero, orderedMatProd, lt_irrefl, ↓reduceDIte, tvOptTraj]
      ext i c; simp [Matrix.one_apply]
    | succ d ih =>
      have hlt : j + 1 < j + 1 + (d + 1) := by omega
      have hsub : j + 1 + (d + 1) - 1 = j + 1 + d := by omega
      rw [orderedMatProd, dite_eq_left_iff.mpr (fun h ↦ absurd hlt h), hsub, ← ih]
      ext r c; dsimp only [F, K]
      simp [tvOptTraj, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hkd : j + 1 + (k - (j + 1)) = k := by omega
  have hx : (Matrix.of fun (r c : Fin nx) ↦
      tvOptTraj A B Qx Qu Qux QN (j + 1) N
        (fun a ↦ (1 : Matrix (Fin nx) (Fin nx) ℝ) a c) (k - (j + 1)) r) =
      orderedMatProd F (j + 1) k := by
    have h0 := hcol (k - (j + 1)); rwa [hkd] at h0
  refine ⟨hx, fun hkN_lt ↦ ?_⟩
  rw [← hx]; ext r c; dsimp only [K, tvOptControl]
  rw [Matrix.of_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨show j + 1 ≤ k by omega, hkN_lt⟩ h)]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

end TimeVaryingRiccati

/-! ### 2. Dual consistency weights and equivalent SLS optimizers -/

section PropositionSLS

/-- Vertically stacked state-input matrix `[Xᵀ, Uᵀ]ᵀ : Matrix (Fin (nx + nu)) (Fin p) ℝ`. -/
def stackStateInputMat {nx nu p : ℕ} (X : Matrix (Fin nx) (Fin p) ℝ)
    (U : Matrix (Fin nu) (Fin p) ℝ) : Matrix (Fin (nx + nu)) (Fin p) ℝ :=
  Matrix.of fun i c ↦ Sum.elim (fun a ↦ X a c) (fun b ↦ U b c) (finSumFinEquiv.symm i)

/-- Block-diagonal state-input weight matrix
`blk_diag(Q, R) : Matrix (Fin (nx + nu)) (Fin (nx + nu)) ℝ`. -/
def stateInputBlockDiag {nx nu : ℕ} (Q : Matrix (Fin nx) (Fin nx) ℝ)
    (R : Matrix (Fin nu) (Fin nu) ℝ) : Matrix (Fin (nx + nu)) (Fin (nx + nu)) ℝ :=
  Matrix.of fun i j ↦
    match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl a, Sum.inl a' => Q a a'
    | Sum.inr b, Sum.inr b' => R b b'
    | _, _ => 0

/-- Stagewise dual consistency auxiliary vector `\beta_{k,j} = [G_k \Phi_{k,j} \bar{c}_j +
\|G_k \Phi_{k,j} \bar{E}_j\|_{1,r}]^{\circ 2}` of `\eqref{app:sls_consistency}`. -/
noncomputable def slsBetaStage {nc nx nu nw : ℕ} (G : Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (Phi : Matrix (Fin (nx + nu)) (Fin nx) ℝ) (cbar : Fin nx → ℝ)
    (Ebar : Matrix (Fin nx) (Fin nw) ℝ) (i : Fin nc) : ℝ :=
  (((G * Phi) *ᵥ cbar) i + (G * Phi * Ebar).rowL1Norm i) ^ 2

/-- Terminal dual consistency auxiliary vector `\beta_{N,j} = [G_N \Phi^x_{N,j} \bar{c}_j +
\|G_N \Phi^x_{N,j} \bar{E}_j\|_{1,r}]^{\circ 2}` of `\eqref{app:sls_consistency}`. -/
noncomputable def slsBetaTerm {nf nx nw : ℕ} (G : Matrix (Fin nf) (Fin nx) ℝ)
    (PhiX : Matrix (Fin nx) (Fin nx) ℝ) (cbar : Fin nx → ℝ)
    (Ebar : Matrix (Fin nx) (Fin nw) ℝ) (i : Fin nf) : ℝ :=
  (((G * PhiX) *ᵥ cbar) i + (G * PhiX * Ebar).rowL1Norm i) ^ 2

/-- Stagewise dual consistency multiplier
`\tau_{k,j} = \bar{\lambda}_k / \sqrt{\beta_{k,j} + \epsilon}` of `\eqref{app:sls_consistency}`. -/
noncomputable def slsDualTauStage {nc : ℕ} (lambdaBar beta : Fin nc → ℝ) (eps : ℝ)
    (i : Fin nc) : ℝ :=
  lambdaBar i / Real.sqrt (beta i + eps)

/-- Terminal dual consistency multiplier
`\tau_{N,j} = \bar{\lambda}_N / \sqrt{\beta_{N,j} + \epsilon}` of `\eqref{app:sls_consistency}`. -/
noncomputable def slsDualTauTerm {nf : ℕ} (lambdaBar beta : Fin nf → ℝ) (eps : ℝ)
    (i : Fin nf) : ℝ :=
  lambdaBar i / Real.sqrt (beta i + eps)

/-- Stacked stagewise cost matrix `\mathcal{Q}_{k,j}` of `\eqref{eq:sls_cost_matrices_tau}`:
vertical concatenation of `\mathrm{diag}(\sqrt{\tau_{k,j}}) G_k` and
`\mathrm{blk\_diag}(\tilde{Q}^{1/2}, \tilde{R}^{1/2})`. -/
noncomputable def slsStageCostMat {nc nx nu : ℕ} (tau : Fin nc → ℝ)
    (G : Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (QtildeSqrt : Matrix (Fin nx) (Fin nx) ℝ)
    (RtildeSqrt : Matrix (Fin nu) (Fin nu) ℝ) :
    Matrix (Fin (nc + (nx + nu))) (Fin (nx + nu)) ℝ :=
  Matrix.of fun r c ↦
    Sum.elim
      (fun i ↦ (Matrix.diagonal (fun l ↦ Real.sqrt (tau l)) * G) i c)
      (fun j ↦ stateInputBlockDiag QtildeSqrt RtildeSqrt j c)
      (finSumFinEquiv.symm r)

/-- Stacked terminal cost matrix `\mathcal{Q}_{N,j}` of `\eqref{eq:sls_cost_matrices_tau}`:
vertical concatenation of `\mathrm{diag}(\sqrt{\tau_{N,j}}) G_N` and `\tilde{Q}_N^{1/2}`. -/
noncomputable def slsTermCostMat {nf nx : ℕ} (tau : Fin nf → ℝ)
    (G : Matrix (Fin nf) (Fin nx) ℝ) (QNtildeSqrt : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin (nf + nx)) (Fin nx) ℝ :=
  Matrix.of fun r c ↦
    Sum.elim
      (fun i ↦ (Matrix.diagonal (fun l ↦ Real.sqrt (tau l)) * G) i c)
      (fun j ↦ QNtildeSqrt j c)
      (finSumFinEquiv.symm r)

private lemma transpose_mul_quad_eq_sum_split {p q n : ℕ}
    (A : Matrix (Fin p) (Fin n) ℝ) (B : Matrix (Fin q) (Fin n) ℝ) (v : Fin n → ℝ) :
    let M : Matrix (Fin (p + q)) (Fin n) ℝ :=
      Matrix.of fun r c ↦ Sum.elim (fun i ↦ A i c) (fun j ↦ B j c) (finSumFinEquiv.symm r)
    v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) + (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
  intro M
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v Mᵀ (M *ᵥ v), Matrix.vecMul_transpose]
  simp only [dotProduct]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    simp [M, Matrix.mulVec, dotProduct]

/-- Under `\tilde{Q} \succ 0` and `\tilde{R} \succ 0`, the stagewise cost Gram matrix
`\mathcal{Q}_{k,j}^\top \mathcal{Q}_{k,j}` is strictly positive definite for any `\tau_{k,j}`. -/
theorem posDef_slsStageCostMat_transpose_mul_self {nc nx nu : ℕ} (tau : Fin nc → ℝ)
    (G : Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    {Qtilde QtildeSqrt : Matrix (Fin nx) (Fin nx) ℝ}
    {Rtilde RtildeSqrt : Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : Qtilde.PosDef) (hR : Rtilde.PosDef)
    (hQfac : QtildeSqrtᵀ * QtildeSqrt = Qtilde)
    (hRfac : RtildeSqrtᵀ * RtildeSqrt = Rtilde) :
    ((slsStageCostMat tau G QtildeSqrt RtildeSqrt)ᵀ *
      slsStageCostMat tau G QtildeSqrt RtildeSqrt).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])) fun v hv ↦ ?_
  simp only [star_trivial]
  rw [show v ⬝ᵥ (((slsStageCostMat tau G QtildeSqrt RtildeSqrt)ᵀ *
      slsStageCostMat tau G QtildeSqrt RtildeSqrt) *ᵥ v) = _ from
      transpose_mul_quad_eq_sum_split _ _ v]
  have h1 : 0 ≤ ((Matrix.diagonal (fun l ↦ Real.sqrt (tau l)) * G) *ᵥ v) ⬝ᵥ
      ((Matrix.diagonal (fun l ↦ Real.sqrt (tau l)) * G) *ᵥ v) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  let vx : Fin nx → ℝ := fun a ↦ v (finSumFinEquiv (Sum.inl a))
  let vu : Fin nu → ℝ := fun b ↦ v (finSumFinEquiv (Sum.inr b))
  have h2 : (stateInputBlockDiag QtildeSqrt RtildeSqrt *ᵥ v) ⬝ᵥ
      (stateInputBlockDiag QtildeSqrt RtildeSqrt *ᵥ v) =
      vx ⬝ᵥ (Qtilde *ᵥ vx) + vu ⬝ᵥ (Rtilde *ᵥ vu) := by
    have hblk_x : ∀ a, (stateInputBlockDiag QtildeSqrt RtildeSqrt *ᵥ v)
        (finSumFinEquiv (Sum.inl a)) = (QtildeSqrt *ᵥ vx) a := fun a ↦ by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [stateInputBlockDiag, vx]
    have hblk_u : ∀ b, (stateInputBlockDiag QtildeSqrt RtildeSqrt *ᵥ v)
        (finSumFinEquiv (Sum.inr b)) = (RtildeSqrt *ᵥ vu) b := fun b ↦ by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [stateInputBlockDiag, vu]
    simp only [dotProduct]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [hblk_x, hblk_u]
    rw [show (∑ a, (QtildeSqrt *ᵥ vx) a * (QtildeSqrt *ᵥ vx) a) = vx ⬝ᵥ (Qtilde *ᵥ vx) by
          rw [← hQfac, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec vx QtildeSqrtᵀ
            (QtildeSqrt *ᵥ vx), Matrix.vecMul_transpose]; rfl,
        show (∑ b, (RtildeSqrt *ᵥ vu) b * (RtildeSqrt *ᵥ vu) b) = vu ⬝ᵥ (Rtilde *ᵥ vu) by
          rw [← hRfac, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec vu RtildeSqrtᵀ
            (RtildeSqrt *ᵥ vu), Matrix.vecMul_transpose]; rfl]
    rfl
  rw [h2]
  have hne : vx ≠ 0 ∨ vu ≠ 0 := by
    by_contra! hzero; apply hv; ext i
    rcases h : finSumFinEquiv.symm i with a | b
    · rw [show i = finSumFinEquiv (Sum.inl a) by
        simpa [h] using (finSumFinEquiv.apply_symm_apply i).symm]; exact congrFun hzero.1 a
    · rw [show i = finSumFinEquiv (Sum.inr b) by
        simpa [h] using (finSumFinEquiv.apply_symm_apply i).symm]; exact congrFun hzero.2 b
  rcases hne with hvx | hvu
  · have := hQ.dotProduct_mulVec_pos hvx
    have := hR.posSemidef.dotProduct_mulVec_nonneg vu; simp at *; linarith
  · have := hQ.posSemidef.dotProduct_mulVec_nonneg vx
    have := hR.dotProduct_mulVec_pos hvu; simp at *; linarith

/-- Under `\tilde{Q}_N \succ 0`, the terminal cost Gram matrix
`\mathcal{Q}_{N,j}^\top \mathcal{Q}_{N,j}` is strictly positive definite for any `\tau_{N,j}`. -/
theorem posDef_slsTermCostMat_transpose_mul_self {nf nx : ℕ} (tau : Fin nf → ℝ)
    (G : Matrix (Fin nf) (Fin nx) ℝ) {QNtilde QNtildeSqrt : Matrix (Fin nx) (Fin nx) ℝ}
    (hQN : QNtilde.PosDef) (hQNfac : QNtildeSqrtᵀ * QNtildeSqrt = QNtilde) :
    ((slsTermCostMat tau G QNtildeSqrt)ᵀ * slsTermCostMat tau G QNtildeSqrt).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])) fun v hv ↦ ?_
  simp only [star_trivial]
  rw [show v ⬝ᵥ (((slsTermCostMat tau G QNtildeSqrt)ᵀ *
      slsTermCostMat tau G QNtildeSqrt) *ᵥ v) = _ from transpose_mul_quad_eq_sum_split _ _ v]
  have h1 : 0 ≤ ((Matrix.diagonal (fun l ↦ Real.sqrt (tau l)) * G) *ᵥ v) ⬝ᵥ
      ((Matrix.diagonal (fun l ↦ Real.sqrt (tau l)) * G) *ᵥ v) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have h2 : (QNtildeSqrt *ᵥ v) ⬝ᵥ (QNtildeSqrt *ᵥ v) = v ⬝ᵥ (QNtilde *ᵥ v) := by
    rw [← hQNfac, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec v QNtildeSqrtᵀ (QNtildeSqrt *ᵥ v), Matrix.vecMul_transpose]
  have hpos := hQN.dotProduct_mulVec_pos hv; simp at hpos; rw [h2]; linarith

/-- Causal feasibility predicate for the SLS response matrices `(\Phi^x, \Phi^u)` in
`\eqref{eq:fastsls_qp}` and `\eqref{eq:fastsls_qp_reform}`: `\Phi^x_{j+1,j} = I_{n_x}`,
`\Phi^x_{k+1,j} = A_k \Phi^x_{k,j} + B_k \Phi^u_{k,j}` for `j < k < N`, and
`\Phi^x_{k,j} = 0, \Phi^u_{k,j} = 0` for `k ≤ j`. -/
def IsCausalSLSFeasible (N : ℕ) {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  (∀ j < N, PhiX (j + 1) j = 1) ∧
    (∀ j < N, ∀ k, j + 1 ≤ k → k < N → PhiX (k + 1) j = A k * PhiX k j + B k * PhiU k j) ∧
    (∀ j < N, ∀ k ≤ j, PhiX k j = 0 ∧ PhiU k j = 0)

/-- Objective of the zonotope-scaled SLS QP `\eqref{eq:fastsls_qp_cost}`:
`\sum_{j=0}^{N-1} (\sum_{k=j}^{N-1} \|\mathcal{Q}_{k,j} \Phi_{k,j} \bar{E}_j\|_F^2 +
\|\mathcal{Q}_{N,j} \Phi^x_{N,j} \bar{E}_j\|_F^2)`. -/
noncomputable def slsOrigObj (N : ℕ) {nx nu nc nf : ℕ} {nwStage : ℕ → ℕ}
    (QStage : ℕ → ℕ → Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (QTerm : ℕ → Matrix (Fin nf) (Fin nx) ℝ)
    (Ebar : ∀ j, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  ∑ j ∈ Finset.range N,
    ((∑ k ∈ Finset.Ico j N,
        ‖QStage k j * stackStateInputMat (PhiX k j) (PhiU k j) * Ebar j‖ ^ 2) +
      ‖QTerm j * PhiX N j * Ebar j‖ ^ 2)

/-- Objective of the reformulated LQR-structured SLS QP `\eqref{eq:fastsls_qp_cost_reform}`
(setting `\bar{E}_j = I_{n_x}`). -/
noncomputable def slsReformObj (N : ℕ) {nx nu nc nf : ℕ}
    (QStage : ℕ → ℕ → Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (QTerm : ℕ → Matrix (Fin nf) (Fin nx) ℝ)
    (PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  slsOrigObj N QStage QTerm (fun _ ↦ (1 : Matrix (Fin nx) (Fin nx) ℝ)) PhiX PhiU

private def IsHomSLS (N : ℕ) {nx nu : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (DX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (DU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ) : Prop :=
  (∀ j < N, DX (j + 1) j = 0) ∧
    (∀ j < N, ∀ k, j + 1 ≤ k → k < N → DX (k + 1) j = A k * DX k j + B k * DU k j) ∧
    (∀ j < N, ∀ k ≤ j, DX k j = 0 ∧ DU k j = 0)

private lemma isCausalSLSFeasible_add_hom_iff {N nx nu : ℕ}
    {A : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {B : ℕ → Matrix (Fin nx) (Fin nu) ℝ}
    {PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    (hfeas : IsCausalSLSFeasible N A B PhiX PhiU)
    (DX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (DU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ) :
    IsCausalSLSFeasible N A B (fun k j ↦ PhiX k j + DX k j) (fun k j ↦ PhiU k j + DU k j) ↔
      IsHomSLS N A B DX DU := by
  rcases hfeas with ⟨h1, h2, h3⟩
  refine ⟨fun ⟨g1, g2, g3⟩ ↦ ⟨fun j hj ↦ ?_, fun j hj k hk1 hk2 ↦ ?_, fun j hj k hkj ↦ ?_⟩,
    fun ⟨d1, d2, d3⟩ ↦ ⟨fun j hj ↦ ?_, fun j hj k hk1 hk2 ↦ ?_, fun j hj k hkj ↦ ?_⟩⟩
  · have := g1 j hj; dsimp only at this; rw [h1 j hj] at this; exact add_eq_left.mp this
  · have := g2 j hj k hk1 hk2
    dsimp only at this
    rw [h2 j hj k hk1 hk2, Matrix.mul_add, Matrix.mul_add] at this
    calc DX (k + 1) j = (PhiX (k + 1) j + DX (k + 1) j) - PhiX (k + 1) j :=
            (add_sub_cancel_left _ _).symm
      _ = A k * DX k j + B k * DU k j := by rw [h2 j hj k hk1 hk2, this]; abel
  · exact ⟨add_eq_left.mp ((h3 j hj k hkj).1 ▸ (g3 j hj k hkj).1),
      add_eq_left.mp ((h3 j hj k hkj).2 ▸ (g3 j hj k hkj).2)⟩
  · dsimp only; rw [h1 j hj, d1 j hj, add_zero]
  · dsimp only; rw [h2 j hj k hk1 hk2, d2 j hj k hk1 hk2, Matrix.mul_add, Matrix.mul_add]; abel
  · dsimp only
    rw [(h3 j hj k hkj).1, (d3 j hj k hkj).1, (h3 j hj k hkj).2, (d3 j hj k hkj).2]
    simp only [add_zero, and_self]

private lemma isHomSLS_smul_mulRight {N nx nu : ℕ}
    {A : ℕ → Matrix (Fin nx) (Fin nx) ℝ} {B : ℕ → Matrix (Fin nx) (Fin nu) ℝ}
    {DX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {DU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    (hD : IsHomSLS N A B DX DU) (t : ℝ) (M : ℕ → Matrix (Fin nx) (Fin nx) ℝ) :
    IsHomSLS N A B (fun k j ↦ t • (DX k j * M j)) (fun k j ↦ t • (DU k j * M j)) :=
  ⟨fun j hj ↦ by simp [hD.1 j hj],
   fun j hj k hk1 hk2 ↦ by
     simp [hD.2.1 j hj k hk1 hk2, Matrix.add_mul, Matrix.mul_assoc, smul_add, Matrix.mul_smul],
   fun j hj k hkj ↦ by simp [(hD.2.2 j hj k hkj).1, (hD.2.2 j hj k hkj).2]⟩

private lemma frob_norm_sq_eq_trace {m p : ℕ} (M : Matrix (Fin m) (Fin p) ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, norm_sq_eq_re_inner] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul M M

private lemma frob_norm_sq_add_trace_shift {m n p : ℕ}
    (Q : Matrix (Fin m) (Fin n) ℝ) (Y δY : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin p) ℝ) :
    ‖Q * (Y + δY) * C‖ ^ 2 - ‖Q * Y * C‖ ^ 2 =
      2 * ((Q * Y)ᵀ * (Q * (δY * (C * Cᵀ)))).trace + ‖Q * (δY * C)‖ ^ 2 := by
  have hrew : Q * (Y + δY) * C = Q * Y * C + Q * δY * C := by rw [Matrix.mul_add, Matrix.add_mul]
  rw [hrew, frob_norm_sq_eq_trace, frob_norm_sq_eq_trace, frob_norm_sq_eq_trace,
    Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  have hsym : ((Q * δY * C)ᵀ * (Q * Y * C)).trace = ((Q * Y * C)ᵀ * (Q * δY * C)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcyc : ((Q * Y * C)ᵀ * (Q * δY * C)).trace =
      ((Q * Y)ᵀ * (Q * (δY * (C * Cᵀ)))).trace := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc Cᵀ, Matrix.trace_mul_comm Cᵀ]
    simp only [Matrix.mul_assoc]
  rw [hsym, hcyc, show Q * (δY * C) = Q * δY * C by rw [Matrix.mul_assoc]]; ring

private lemma stackStateInputMat_add {nx nu p : ℕ}
    (X₁ X₂ : Matrix (Fin nx) (Fin p) ℝ) (U₁ U₂ : Matrix (Fin nu) (Fin p) ℝ) :
    stackStateInputMat (X₁ + X₂) (U₁ + U₂) =
      stackStateInputMat X₁ U₁ + stackStateInputMat X₂ U₂ := by
  ext r c; simp only [stackStateInputMat, Matrix.of_apply, Matrix.add_apply]
  rcases finSumFinEquiv.symm r with a | b <;> rfl

private lemma stackStateInputMat_mul {nx nu p q : ℕ}
    (X : Matrix (Fin nx) (Fin p) ℝ) (U : Matrix (Fin nu) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    stackStateInputMat (X * M) (U * M) = stackStateInputMat X U * M := by
  ext r c; simp only [stackStateInputMat, Matrix.of_apply, Matrix.mul_apply]
  rcases finSumFinEquiv.symm r with a | b <;> rfl

private lemma stackStateInputMat_smul {nx nu p : ℕ} (t : ℝ)
    (X : Matrix (Fin nx) (Fin p) ℝ) (U : Matrix (Fin nu) (Fin p) ℝ) :
    stackStateInputMat (t • X) (t • U) = t • stackStateInputMat X U := by
  ext r c; simp only [stackStateInputMat, Matrix.of_apply, Matrix.smul_apply]
  rcases finSumFinEquiv.symm r with a | b <;> rfl

private noncomputable def slsLinTerm (N : ℕ) {nx nu nc nf : ℕ}
    (QStage : ℕ → ℕ → Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (QTerm : ℕ → Matrix (Fin nf) (Fin nx) ℝ)
    (PhiX DX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU DU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ) : ℝ :=
  ∑ j ∈ Finset.range N,
    ((∑ k ∈ Finset.Ico j N,
        ((QStage k j * stackStateInputMat (PhiX k j) (PhiU k j))ᵀ *
          (QStage k j * stackStateInputMat (DX k j) (DU k j))).trace) +
      ((QTerm j * PhiX N j)ᵀ * (QTerm j * DX N j)).trace)

private lemma slsLinTerm_smul {N nx nu nc nf : ℕ}
    (QStage : ℕ → ℕ → Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (QTerm : ℕ → Matrix (Fin nf) (Fin nx) ℝ)
    (PhiX DX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU DU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ) (t : ℝ) :
    slsLinTerm N QStage QTerm PhiX (fun k j ↦ t • DX k j) PhiU (fun k j ↦ t • DU k j) =
      t * slsLinTerm N QStage QTerm PhiX DX PhiU DU := by
  simp only [slsLinTerm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_add, Finset.mul_sum]; refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
  · rw [stackStateInputMat_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  · rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma slsReformObj_smul {N nx nu nc nf : ℕ}
    (QStage : ℕ → ℕ → Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (QTerm : ℕ → Matrix (Fin nf) (Fin nx) ℝ)
    (DX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (DU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ) (t : ℝ) :
    slsReformObj N QStage QTerm (fun k j ↦ t • DX k j) (fun k j ↦ t • DU k j) =
      t ^ 2 * slsReformObj N QStage QTerm DX DU := by
  simp only [slsReformObj, slsOrigObj, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_add, Finset.mul_sum]; refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
  · rw [stackStateInputMat_smul, Matrix.mul_smul, Matrix.smul_mul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  · rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma slsObj_diff_expansion {N nx nu nc nf : ℕ}
    (QStage : ℕ → ℕ → Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (QTerm : ℕ → Matrix (Fin nf) (Fin nx) ℝ)
    (C : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiX DX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (PhiU DU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ) :
    slsOrigObj N QStage QTerm C (fun k j ↦ PhiX k j + DX k j) (fun k j ↦ PhiU k j + DU k j) -
      slsOrigObj N QStage QTerm C PhiX PhiU =
    2 * slsLinTerm N QStage QTerm PhiX (fun k j ↦ DX k j * (C j * (C j)ᵀ))
          PhiU (fun k j ↦ DU k j * (C j * (C j)ᵀ)) +
      slsReformObj N QStage QTerm (fun k j ↦ DX k j * C j) (fun k j ↦ DU k j * C j) := by
  simp only [slsOrigObj, slsReformObj, slsLinTerm, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (∑ k ∈ Finset.Ico j N,
      ‖QStage k j * stackStateInputMat (PhiX k j + DX k j) (PhiU k j + DU k j) * C j‖ ^ 2) -
      (∑ k ∈ Finset.Ico j N,
        ‖QStage k j * stackStateInputMat (PhiX k j) (PhiU k j) * C j‖ ^ 2) =
      2 * (∑ k ∈ Finset.Ico j N,
        ((QStage k j * stackStateInputMat (PhiX k j) (PhiU k j))ᵀ *
          (QStage k j * stackStateInputMat (DX k j * (C j * (C j)ᵀ))
            (DU k j * (C j * (C j)ᵀ)))).trace) +
      (∑ k ∈ Finset.Ico j N,
        ‖QStage k j * stackStateInputMat (DX k j * C j) (DU k j * C j) *
          (1 : Matrix (Fin nx) (Fin nx) ℝ)‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [stackStateInputMat_add, frob_norm_sq_add_trace_shift, stackStateInputMat_mul,
      stackStateInputMat_mul, Matrix.mul_one]
  have h2 := frob_norm_sq_add_trace_shift (QTerm j) (PhiX N j) (DX N j) (C j)
  simp only [Matrix.mul_one] at h1 h2 ⊢; linarith

private lemma linear_eq_zero_of_quad_nonneg {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b) :
    a = 0 := by
  by_contra ha
  have hpos : 0 < 2 * (|b| + 1) - b := by
    have := le_abs_self b; have := abs_nonneg b; linarith
  have hden : 0 < (|b| + 1) ^ 2 := sq_pos_of_pos (by have := abs_nonneg b; linarith)
  have ht := h (-a / (|b| + 1))
  have hid : 2 * (-a / (|b| + 1)) * a + (-a / (|b| + 1)) ^ 2 * b =
      -(a ^ 2 * (2 * (|b| + 1) - b) / (|b| + 1) ^ 2) := by field_simp; ring
  rw [hid] at ht
  have hneg : 0 < a ^ 2 * (2 * (|b| + 1) - b) / (|b| + 1) ^ 2 :=
    div_pos (mul_pos (sq_pos_of_ne_zero ha) hpos) hden
  linarith

/-- Unconditional equivalence of optimizer sets between `\eqref{eq:fastsls_qp}` and
`\eqref{eq:fastsls_qp_reform}` for arbitrary cost matrices `(\mathcal{Q}_{k,j}, \mathcal{Q}_{N,j})`
when `\bar{E}_j` is right-invertible for all `j < N`. -/
theorem slsOrigObj_isMin_iff_slsReformObj_isMin {N nx nu nc nf : ℕ} {nwStage : ℕ → ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (QStage : ℕ → ℕ → Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (QTerm : ℕ → Matrix (Fin nf) (Fin nx) ℝ)
    (Ebar : ∀ j, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (hE : ∀ j < N, ∃ R : Matrix (Fin (nwStage j)) (Fin nx) ℝ, Ebar j * R = 1)
    {PhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {PhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    (hfeas : IsCausalSLSFeasible N A B PhiX PhiU) :
    (∀ PsiX PsiU, IsCausalSLSFeasible N A B PsiX PsiU →
      slsOrigObj N QStage QTerm Ebar PhiX PhiU ≤ slsOrigObj N QStage QTerm Ebar PsiX PsiU) ↔
    (∀ PsiX PsiU, IsCausalSLSFeasible N A B PsiX PsiU →
      slsReformObj N QStage QTerm PhiX PhiU ≤ slsReformObj N QStage QTerm PsiX PsiU) := by
  have hC_ex : ∀ j, ∃ C : Matrix.GeneralLinearGroup (Fin nx) ℝ,
      ∀ hj : j < N, (C : Matrix (Fin nx) (Fin nx) ℝ) * (C : Matrix (Fin nx) (Fin nx) ℝ)ᵀ =
        Ebar j * (Ebar j)ᵀ := fun j ↦ by
    by_cases hj : j < N
    · obtain ⟨C, hC⟩ := Matrix.PosDef.exists_generalLinearGroup_mul_transpose_eq
        (posDef_mul_transpose_of_exists_rightInv (hE j hj))
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨1, fun h ↦ absurd h hj⟩
  choose C hC_eq using hC_ex
  let Cmat : ℕ → Matrix (Fin nx) (Fin nx) ℝ := fun j ↦ (C j : Matrix (Fin nx) (Fin nx) ℝ)
  have horig_eq : ∀ X U,
      slsOrigObj N QStage QTerm Ebar X U = slsOrigObj N QStage QTerm Cmat X U := by
    intro X U; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Cmat]
      simp only [frob_norm_sq_eq_trace, Matrix.transpose_mul]
      rw [Matrix.mul_assoc (Ebar j)ᵀ, Matrix.trace_mul_comm (Ebar j)ᵀ,
        Matrix.mul_assoc (C j : Matrix (Fin nx) (Fin nx) ℝ)ᵀ,
        Matrix.trace_mul_comm (C j : Matrix (Fin nx) (Fin nx) ℝ)ᵀ]
      simp only [Matrix.mul_assoc, hC_eq j hjN]
    · dsimp only [Cmat]
      simp only [frob_norm_sq_eq_trace, Matrix.transpose_mul]
      rw [Matrix.mul_assoc (Ebar j)ᵀ, Matrix.trace_mul_comm (Ebar j)ᵀ,
        Matrix.mul_assoc (C j : Matrix (Fin nx) (Fin nx) ℝ)ᵀ,
        Matrix.trace_mul_comm (C j : Matrix (Fin nx) (Fin nx) ℝ)ᵀ]
      simp only [Matrix.mul_assoc, hC_eq j hjN]
  have hquad_nn : ∀ X U, 0 ≤ slsReformObj N QStage QTerm X U := fun X U ↦ by
    simp only [slsReformObj, slsOrigObj]
    exact Finset.sum_nonneg fun _ _ ↦
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  constructor
  · intro horig PsiX PsiU hPsi
    let DX := fun k j ↦ PsiX k j - PhiX k j; let DU := fun k j ↦ PsiU k j - PhiU k j
    have hD : IsHomSLS N A B DX DU := (isCausalSLSFeasible_add_hom_iff hfeas DX DU).mp (by
      simpa [DX, DU] using hPsi)
    let Ginv : ℕ → Matrix (Fin nx) (Fin nx) ℝ :=
      fun j ↦ ((C j)⁻¹).valᵀ * ((C j)⁻¹).val
    have hGG : ∀ j, Ginv j * (Cmat j * (Cmat j)ᵀ) = 1 := fun j ↦ by
      have hinv1 : ((C j)⁻¹).val * (C j).val = 1 :=
        by simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (inv_mul_cancel (C j))
      have hinv2 : (C j).val * ((C j)⁻¹).val = 1 :=
        by simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (mul_inv_cancel (C j))
      dsimp only [Ginv, Cmat]
      calc (((C j)⁻¹).valᵀ * ((C j)⁻¹).val) * ((C j).val * (C j).valᵀ)
          = ((C j)⁻¹).valᵀ * ((((C j)⁻¹).val * (C j).val) * (C j).valᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = ((C j)⁻¹).valᵀ * (C j).valᵀ := by rw [hinv1, Matrix.one_mul]
        _ = ((C j).val * ((C j)⁻¹).val)ᵀ := (Matrix.transpose_mul _ _).symm
        _ = 1 := by rw [hinv2, Matrix.transpose_one]
    have hL0 : slsLinTerm N QStage QTerm PhiX DX PhiU DU = 0 := by
      refine linear_eq_zero_of_quad_nonneg
        (b := slsReformObj N QStage QTerm
          (fun k j ↦ (DX k j * Ginv j) * Cmat j) (fun k j ↦ (DU k j * Ginv j) * Cmat j))
        fun t ↦ ?_
      have hDt := isHomSLS_smul_mulRight hD t Ginv
      have hle := horig _ _ ((isCausalSLSFeasible_add_hom_iff hfeas _ _).mpr hDt)
      rw [horig_eq, horig_eq] at hle
      have hdiff := slsObj_diff_expansion (N := N) QStage QTerm Cmat PhiX
        (fun k j ↦ t • (DX k j * Ginv j)) PhiU (fun k j ↦ t • (DU k j * Ginv j))
      have hsimp : (fun k j ↦ (t • (DX k j * Ginv j)) * (Cmat j * (Cmat j)ᵀ)) =
          (fun k j ↦ t • DX k j) := by
        ext k j a b; simp [Matrix.mul_assoc, hGG j]
      have hsimpU : (fun k j ↦ (t • (DU k j * Ginv j)) * (Cmat j * (Cmat j)ᵀ)) =
          (fun k j ↦ t • DU k j) := by
        ext k j a b; simp [Matrix.mul_assoc, hGG j]
      have hsmulC : (fun k j ↦ (t • (DX k j * Ginv j)) * Cmat j) =
          (fun k j ↦ t • ((DX k j * Ginv j) * Cmat j)) := by
        ext k j a b; simp
      have hsmulCU : (fun k j ↦ (t • (DU k j * Ginv j)) * Cmat j) =
          (fun k j ↦ t • ((DU k j * Ginv j) * Cmat j)) := by
        ext k j a b; simp
      rw [hsimp, hsimpU, hsmulC, hsmulCU, slsLinTerm_smul, slsReformObj_smul] at hdiff
      linarith
    have hdiff1 := slsObj_diff_expansion (N := N) QStage QTerm (fun _ ↦ 1) PhiX DX PhiU DU
    have hPsi_eq : slsReformObj N QStage QTerm PsiX PsiU =
        slsReformObj N QStage QTerm (fun k j ↦ PhiX k j + DX k j)
          (fun k j ↦ PhiU k j + DU k j) := by simp [DX, DU]
    have hnn_d := hquad_nn DX DU
    simp only [slsReformObj, Matrix.mul_one, Matrix.transpose_one] at hdiff1 hPsi_eq hnn_d ⊢
    rw [show (fun k j ↦ DX k j) = DX from rfl, show (fun k j ↦ DU k j) = DU from rfl] at hdiff1
    linarith
  · intro href PsiX PsiU hPsi
    let DX := fun k j ↦ PsiX k j - PhiX k j; let DU := fun k j ↦ PsiU k j - PhiU k j
    have hD : IsHomSLS N A B DX DU := (isCausalSLSFeasible_add_hom_iff hfeas DX DU).mp (by
      simpa [DX, DU] using hPsi)
    let G : ℕ → Matrix (Fin nx) (Fin nx) ℝ := fun j ↦ Cmat j * (Cmat j)ᵀ
    have hL0 : slsLinTerm N QStage QTerm PhiX (fun k j ↦ DX k j * G j)
        PhiU (fun k j ↦ DU k j * G j) = 0 := by
      refine linear_eq_zero_of_quad_nonneg
        (b := slsReformObj N QStage QTerm (fun k j ↦ DX k j * G j) (fun k j ↦ DU k j * G j))
        fun t ↦ ?_
      have hDt := isHomSLS_smul_mulRight hD t G
      have hle := href _ _ ((isCausalSLSFeasible_add_hom_iff hfeas _ _).mpr hDt)
      have hdiff := slsObj_diff_expansion (N := N) QStage QTerm (fun _ ↦ 1) PhiX
        (fun k j ↦ t • (DX k j * G j)) PhiU (fun k j ↦ t • (DU k j * G j))
      simp only [Matrix.mul_one, Matrix.transpose_one] at hdiff
      rw [slsLinTerm_smul, slsReformObj_smul] at hdiff
      simp only [slsReformObj] at hle hdiff ⊢
      linarith
    have hdiffC := slsObj_diff_expansion (N := N) QStage QTerm Cmat PhiX DX PhiU DU
    have hPsi_eq : slsOrigObj N QStage QTerm Ebar PsiX PsiU =
        slsOrigObj N QStage QTerm Cmat (fun k j ↦ PhiX k j + DX k j)
          (fun k j ↦ PhiU k j + DU k j) := by rw [horig_eq]; simp [DX, DU]
    rw [horig_eq, hPsi_eq]
    have := hquad_nn (fun k j ↦ DX k j * Cmat j) (fun k j ↦ DU k j * Cmat j)
    dsimp only [G] at hL0; linarith

private lemma eq_zero_of_transpose_mul_self_posDef_mul_eq_zero {m n p : ℕ}
    {Q : Matrix (Fin m) (Fin n) ℝ} {M : Matrix (Fin n) (Fin p) ℝ}
    (hpd : (Qᵀ * Q).PosDef) (hQM : Q * M = 0) : M = 0 := by
  ext a c
  have hcol : (Qᵀ * Q) *ᵥ (fun i ↦ M i c) = (Qᵀ * Q) *ᵥ 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_zero]
    have hc0 : Q *ᵥ (fun i ↦ M i c) = 0 := funext fun l ↦ congrFun (congrFun hQM l) c
    rw [hc0, Matrix.mulVec_zero]
  exact congrFun (hpd.mulVec_injective hcol) a

/-- Equivalent Optimizers: when `\bar{E}_j` is right-invertible for all
`j \in [N]` and the cost Gram matrices `\mathcal{Q}_{k,j}^\top \mathcal{Q}_{k,j}` and
`\mathcal{Q}_{N,j}^\top \mathcal{Q}_{N,j}` are positive definite, any minimizer
`(\tilde{\Phi}^x, \tilde{\Phi}^u)` of `\eqref{eq:fastsls_qp}` and any minimizer
`(\hat{\Phi}^x, \hat{\Phi}^u)` of `\eqref{eq:fastsls_qp_reform}` coincide on
`j \in [N], k \in [N]`. -/
theorem prop_sls {N nx nu nc nf : ℕ} {nwStage : ℕ → ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (QStage : ℕ → ℕ → Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (QTerm : ℕ → Matrix (Fin nf) (Fin nx) ℝ)
    (Ebar : ∀ j, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (hE : ∀ j < N, ∃ R : Matrix (Fin (nwStage j)) (Fin nx) ℝ, Ebar j * R = 1)
    (hQStage_pd : ∀ j < N, ∀ k ∈ Finset.Ico j N, ((QStage k j)ᵀ * QStage k j).PosDef)
    (hQTerm_pd : ∀ j < N, ((QTerm j)ᵀ * QTerm j).PosDef)
    {TildePhiX HatPhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {TildePhiU HatPhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    (hTilde_feas : IsCausalSLSFeasible N A B TildePhiX TildePhiU)
    (hHat_feas : IsCausalSLSFeasible N A B HatPhiX HatPhiU)
    (hTilde_min : ∀ PsiX PsiU, IsCausalSLSFeasible N A B PsiX PsiU →
      slsOrigObj N QStage QTerm Ebar TildePhiX TildePhiU ≤
        slsOrigObj N QStage QTerm Ebar PsiX PsiU)
    (hHat_min : ∀ PsiX PsiU, IsCausalSLSFeasible N A B PsiX PsiU →
      slsReformObj N QStage QTerm HatPhiX HatPhiU ≤
        slsReformObj N QStage QTerm PsiX PsiU) :
    (∀ j < N, ∀ k ≤ N, TildePhiX k j = HatPhiX k j) ∧
      (∀ j < N, ∀ k < N, TildePhiU k j = HatPhiU k j) := by
  have hTilde_ref := (slsOrigObj_isMin_iff_slsReformObj_isMin A B QStage QTerm Ebar hE
    hTilde_feas).mp hTilde_min
  let DX := fun k j ↦ HatPhiX k j - TildePhiX k j
  let DU := fun k j ↦ HatPhiU k j - TildePhiU k j
  have hD : IsHomSLS N A B DX DU := (isCausalSLSFeasible_add_hom_iff hTilde_feas DX DU).mp (by
    simpa [DX, DU] using hHat_feas)
  have hdiff_eq : slsReformObj N QStage QTerm DX DU = 0 := by
    have hdiff := slsObj_diff_expansion (N := N) QStage QTerm (fun _ ↦ 1) TildePhiX DX TildePhiU DU
    have hlin : slsLinTerm N QStage QTerm TildePhiX DX TildePhiU DU = 0 := by
      refine linear_eq_zero_of_quad_nonneg (b := slsReformObj N QStage QTerm DX DU) fun t ↦ ?_
      have hDt := isHomSLS_smul_mulRight hD t (fun _ ↦ 1)
      simp only [Matrix.mul_one] at hDt
      have hle := hTilde_ref _ _ ((isCausalSLSFeasible_add_hom_iff hTilde_feas _ _).mpr hDt)
      have hdt := slsObj_diff_expansion (N := N) QStage QTerm (fun _ ↦ 1) TildePhiX
        (fun k j ↦ t • DX k j) TildePhiU (fun k j ↦ t • DU k j)
      simp only [Matrix.mul_one, Matrix.transpose_one] at hdt
      rw [slsLinTerm_smul, slsReformObj_smul] at hdt
      simp only [slsReformObj] at hle hdt ⊢
      linarith
    have heq1 : slsReformObj N QStage QTerm (fun k j ↦ TildePhiX k j + DX k j)
        (fun k j ↦ TildePhiU k j + DU k j) = slsReformObj N QStage QTerm HatPhiX HatPhiU := by
      simp [DX, DU]
    have hle1 := hTilde_ref HatPhiX HatPhiU hHat_feas
    have hle2 := hHat_min TildePhiX TildePhiU hTilde_feas
    simp only [slsReformObj, Matrix.mul_one, Matrix.transpose_one] at hdiff heq1 hle1 hle2 ⊢
    rw [show (fun k j ↦ DX k j) = DX from rfl, show (fun k j ↦ DU k j) = DU from rfl] at hdiff
    linarith
  have hterm_zero : ∀ j ∈ Finset.range N,
      (∀ k ∈ Finset.Ico j N, QStage k j * stackStateInputMat (DX k j) (DU k j) = 0) ∧
      QTerm j * DX N j = 0 := by
    intro j hj
    have hdiff_sum : ∑ i ∈ Finset.range N,
        ((∑ k ∈ Finset.Ico i N,
            ‖QStage k i * stackStateInputMat (DX k i) (DU k i)‖ ^ 2) +
          ‖QTerm i * DX N i‖ ^ 2) = 0 := by
      simpa [slsReformObj, slsOrigObj, Matrix.mul_one] using hdiff_eq
    have hj_eq : (∑ k ∈ Finset.Ico j N,
        ‖QStage k j * stackStateInputMat (DX k j) (DU k j)‖ ^ 2) +
        ‖QTerm j * DX N j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).mp hdiff_sum j hj
    have h1 : 0 ≤ ∑ k ∈ Finset.Ico j N,
        ‖QStage k j * stackStateInputMat (DX k j) (DU k j)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ‖QTerm j * DX N j‖ ^ 2 := sq_nonneg _
    have hsum0 : (∑ k ∈ Finset.Ico j N,
        ‖QStage k j * stackStateInputMat (DX k j) (DU k j)‖ ^ 2) = 0 := by linarith
    refine ⟨fun k hk ↦ ?_, norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 k hk
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
  have hDX_zero : ∀ j < N, ∀ k < N, DX k j = 0 ∧ DU k j = 0 := by
    intro j hj k hk
    by_cases hkj : k ≤ j
    · exact hD.2.2 j hj k hkj
    · have hk_mem : k ∈ Finset.Ico j N := Finset.mem_Ico.mpr ⟨by omega, hk⟩
      have hst0 := eq_zero_of_transpose_mul_self_posDef_mul_eq_zero
        (hQStage_pd j hj k hk_mem) ((hterm_zero j (Finset.mem_range.mpr hj)).1 k hk_mem)
      exact ⟨by ext a c; simpa [stackStateInputMat] using
          congrFun (congrFun hst0 (finSumFinEquiv (Sum.inl a))) c,
        by ext b c; simpa [stackStateInputMat] using
          congrFun (congrFun hst0 (finSumFinEquiv (Sum.inr b))) c⟩
  refine ⟨fun j hj k hk ↦ ?_, fun j hj k hk ↦ (sub_eq_zero.mp (hDX_zero j hj k hk).2).symm⟩
  by_cases hkN : k < N
  · exact (sub_eq_zero.mp (hDX_zero j hj k hkN).1).symm
  · have hk_eq : k = N := by omega
    subst hk_eq
    exact (sub_eq_zero.mp (eq_zero_of_transpose_mul_self_posDef_mul_eq_zero
      (hQTerm_pd j hj) (hterm_zero j (Finset.mem_range.mpr hj)).2)).symm

/-- Appendix E dual-consistency instantiation of Proposition 1 (`\label{prop:sls}` and
`\eqref{eq:sls_cost_matrices_tau}`): under `\tilde{Q}, \tilde{Q}_N, \tilde{R} \succ 0` and
right-invertible `\bar{E}_j`, minimizers of `\eqref{eq:fastsls_qp}` and
`\eqref{eq:fastsls_qp_reform}` with the dual-consistency weights `\tau_{k,j}, \tau_{N,j}`
coincide. -/
theorem prop_sls_dual_consistency {N nx nu nc nf : ℕ} {nwStage : ℕ → ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nu) ℝ)
    (GStage : ℕ → Matrix (Fin nc) (Fin (nx + nu)) ℝ)
    (GTerm : Matrix (Fin nf) (Fin nx) ℝ)
    (tauStage : ℕ → ℕ → Fin nc → ℝ) (tauTerm : ℕ → Fin nf → ℝ)
    {Qtilde QtildeSqrt : Matrix (Fin nx) (Fin nx) ℝ}
    {QNtilde QNtildeSqrt : Matrix (Fin nx) (Fin nx) ℝ}
    {Rtilde RtildeSqrt : Matrix (Fin nu) (Fin nu) ℝ}
    (hQ : Qtilde.PosDef) (hQN : QNtilde.PosDef) (hR : Rtilde.PosDef)
    (hQfac : QtildeSqrtᵀ * QtildeSqrt = Qtilde)
    (hQNfac : QNtildeSqrtᵀ * QNtildeSqrt = QNtilde)
    (hRfac : RtildeSqrtᵀ * RtildeSqrt = Rtilde)
    (Ebar : ∀ j, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (hE : ∀ j < N, ∃ R : Matrix (Fin (nwStage j)) (Fin nx) ℝ, Ebar j * R = 1)
    {TildePhiX HatPhiX : ℕ → ℕ → Matrix (Fin nx) (Fin nx) ℝ}
    {TildePhiU HatPhiU : ℕ → ℕ → Matrix (Fin nu) (Fin nx) ℝ}
    (hTilde_feas : IsCausalSLSFeasible N A B TildePhiX TildePhiU)
    (hHat_feas : IsCausalSLSFeasible N A B HatPhiX HatPhiU)
    (hTilde_min : ∀ PsiX PsiU, IsCausalSLSFeasible N A B PsiX PsiU →
      slsOrigObj N (fun k j ↦ slsStageCostMat (tauStage k j) (GStage k) QtildeSqrt RtildeSqrt)
        (fun j ↦ slsTermCostMat (tauTerm j) GTerm QNtildeSqrt) Ebar TildePhiX TildePhiU ≤
      slsOrigObj N (fun k j ↦ slsStageCostMat (tauStage k j) (GStage k) QtildeSqrt RtildeSqrt)
        (fun j ↦ slsTermCostMat (tauTerm j) GTerm QNtildeSqrt) Ebar PsiX PsiU)
    (hHat_min : ∀ PsiX PsiU, IsCausalSLSFeasible N A B PsiX PsiU →
      slsReformObj N (fun k j ↦ slsStageCostMat (tauStage k j) (GStage k) QtildeSqrt RtildeSqrt)
        (fun j ↦ slsTermCostMat (tauTerm j) GTerm QNtildeSqrt) HatPhiX HatPhiU ≤
      slsReformObj N (fun k j ↦ slsStageCostMat (tauStage k j) (GStage k) QtildeSqrt RtildeSqrt)
        (fun j ↦ slsTermCostMat (tauTerm j) GTerm QNtildeSqrt) PsiX PsiU) :
    (∀ j < N, ∀ k ≤ N, TildePhiX k j = HatPhiX k j) ∧
      (∀ j < N, ∀ k < N, TildePhiU k j = HatPhiU k j) :=
  prop_sls A B _ _ Ebar hE
    (fun j _ k _ ↦ posDef_slsStageCostMat_transpose_mul_self (tauStage k j) (GStage k) hQ hR
      hQfac hRfac)
    (fun j _ ↦ posDef_slsTermCostMat_transpose_mul_self (tauTerm j) GTerm hQN hQNfac)
    hTilde_feas hHat_feas hTilde_min hHat_min

/-- Counterexample showing necessity of positive-definiteness (`\tilde{Q}, \tilde{Q}_N, \tilde{R}
\succ 0`) for unique optimizer coincidence in `\label{prop:sls}`: when `\mathcal{Q}_{k,j} = 0` and
`\mathcal{Q}_{N,j} = 0` (`N = 2, nx = nu = 1, A_k = 0, B_k = 1, \bar{E}_j = 1`), two distinct
causally feasible controllers both minimize `\eqref{eq:fastsls_qp}` and
`\eqref{eq:fastsls_qp_reform}`. -/
theorem prop_sls_degenerate_nonunique_example :
    let A : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let QStage : ℕ → ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 0
    let QTerm : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let Ebar : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Phi1X : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun k j ↦ if j < 2 ∧ k = j + 1 then 1 else 0
    let Phi1U : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    let Phi2X : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun k j ↦ if j < 2 ∧ k = j + 1 then 1 else if j = 0 ∧ k = 2 then 1 else 0
    let Phi2U : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun k j ↦ if j = 0 ∧ k = 1 then 1 else 0
    IsCausalSLSFeasible 2 A B Phi1X Phi1U ∧
      IsCausalSLSFeasible 2 A B Phi2X Phi2U ∧
      (∀ PsiX PsiU, IsCausalSLSFeasible 2 A B PsiX PsiU →
        slsOrigObj 2 QStage QTerm Ebar Phi1X Phi1U ≤
          slsOrigObj 2 QStage QTerm Ebar PsiX PsiU) ∧
      (∀ PsiX PsiU, IsCausalSLSFeasible 2 A B PsiX PsiU →
        slsReformObj 2 QStage QTerm Phi2X Phi2U ≤
          slsReformObj 2 QStage QTerm PsiX PsiU) ∧
      Phi1U 1 0 ≠ Phi2U 1 0 := by
  intro A B QStage QTerm Ebar Phi1X Phi1U Phi2X Phi2U
  have hzero : ∀ X U : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ,
      slsOrigObj 2 QStage QTerm Ebar X U = 0 := fun X U ↦ by
    simp [slsOrigObj, QStage, QTerm]
  have hzero_ref : ∀ X U : ℕ → ℕ → Matrix (Fin 1) (Fin 1) ℝ,
      slsReformObj 2 QStage QTerm X U = 0 := fun X U ↦ by
    simp [slsReformObj, slsOrigObj, QStage, QTerm]
  refine ⟨⟨fun j hj ↦ by dsimp only [Phi1X]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj, rfl⟩ h,
      fun j hj k hk1 hk2 ↦ by
        have : j = 0 ∧ k = 1 := by omega
        rcases this with ⟨rfl, rfl⟩; simp [Phi1X, Phi1U, A, B],
      fun j hj k hkj ↦ ⟨by dsimp only [Phi1X]; exact ite_eq_right_iff.mpr fun h ↦ by omega, rfl⟩⟩,
    ⟨fun j hj ↦ by dsimp only [Phi2X]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj, rfl⟩ h,
      fun j hj k hk1 hk2 ↦ by
        have : j = 0 ∧ k = 1 := by omega
        rcases this with ⟨rfl, rfl⟩; simp [Phi2X, Phi2U, A, B],
      fun j hj k hkj ↦
        ⟨by dsimp only [Phi2X]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ by omega)],
         by dsimp only [Phi2U]; exact ite_eq_right_iff.mpr fun h ↦ by omega⟩⟩,
    fun PsiX PsiU _ ↦ by rw [hzero, hzero],
    fun PsiX PsiU _ ↦ by rw [hzero_ref, hzero_ref],
    by simp [Phi1U, Phi2U]⟩

end PropositionSLS

end Papers.arxiv_2607_01203
