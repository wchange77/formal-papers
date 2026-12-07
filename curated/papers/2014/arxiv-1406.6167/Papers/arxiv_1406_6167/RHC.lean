module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiping Li, Weisheng Yan, "Receding Horizon
   Control Based Consensus Scheme in General Linear Multi-agent Systems", arXiv:1406.6167v1,
   https://arxiv.org/abs/1406.6167. Original paper copyright (c) 2014 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Optimization.Control.Riccati.FiniteHorizon

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Distributed Receding Horizon Control Consensus Protocol

This module formalizes Section 3 of Huiping Li and Weisheng Yan, *Receding Horizon Control Based
Consensus Scheme in General Linear Multi-agent Systems* (`arXiv:1406.6167v1`), constructing the
local finite-horizon receding horizon control (RHC) optimization problem, the neighbor-average
consensus decomposition, the coupled and decoupled backward Riccati/auxiliary matrix recurrences,
the explicit optimal control sequence, and the closed-loop consensus feedback law under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-1406.6167».rhcCost`, `rhcCost_def`, `rhcCost_zero`, `rhcCost_succ`,
  `rhcCost_succ_shift`, `rhcCost_congr`: local finite-horizon RHC objective functional.
- `Papers.«arxiv-1406.6167».neighborAvg`, `neighborAvg_def`, `neighborAvg_apply`,
  `sum_adj_one_eq_outDegree`, `sum_adj_quad_sub_eq_neighborAvg`: neighbor state average and exact
  quadratic-form identity.
- `Papers.«arxiv-1406.6167».rhcP`, `rhcDelta`, `rhcGainK`, `rhcGainG`: backward Riccati and
  auxiliary difference equations and optimal feedback gains, together with positive
  semidefiniteness (`posSemidef_rhcP`), invertibility (`isUnit_one_add_smul_rhcP_mul`),
  equivalence with `Matrix.riccatiIter` (`smul_rhcP_eq_riccatiIter`), and decoupled identities
  under uniform input-weight scaling (`rhcP_smul_eq_riccatiIter`, `rhcDelta_smul_eq`,
  `rhcGainK_smul_eq`, `rhcGainG_smul_eq`).
- `Papers.«arxiv-1406.6167».rhcOptTraj`, `rhcOptControl`, `rhcCost_eq_completion_of_squares`,
  `rhcCost_rhcOptControl_le`, `rhcCost_eq_opt_iff`: optimal RHC trajectory and control sequence,
  dynamic programming completion of squares, global optimality, and uniqueness.
- `Papers.«arxiv-1406.6167».rhcFeedbackLaw`, `rhcFeedbackLaw_smul_eq`,
  `rhcFeedbackLaw_smul_eq_neighborAvg`: closed-loop RHC feedback law and its decoupled form.

## Source correspondence

Corresponds to `Consensus_RHC_one_column.tex`, Section 3 (`Consensus_RHC_one_column.tex:220-324`):
- Problem 1: `rhcCost`, `rhcCost_def`, `rhcCost_zero`, `rhcCost_succ`.
- Remark 1: `neighborAvg`, `sum_adj_quad_sub_eq_neighborAvg`. Note that Remark 1 states that the
  consensus stage sum can be rewritten as `|\mathcal{N}_i| \| \hat{x}_i - ave(x_{-i}) \|_{Q_i}^2`,
  omitting the constant neighbor-dispersion sum `\sum_j a_{ij} \| x_j - ave(x_{-i}) \|_{Q_i}^2`;
  since that dispersion term does not depend on the control sequence, the optimization problems have
  the same minimizers, and `sum_adj_quad_sub_eq_neighborAvg` states the exact identity.
- Theorem 1 (eqs. (3)–(5), `Consensus_RHC_one_column.tex:250-267`):
  `rhcP`, `rhcDelta`, `rhcGainK`, `rhcGainG`, `rhcOptTraj`, `rhcOptControl`,
  `rhcCost_rhcOptControl_le`, `rhcCost_eq_opt_iff`, `rhcFeedbackLaw`.
- Decoupled RDE eqs. (12)–(14):
  `rhcP_smul_eq_riccatiIter`, `rhcDelta_smul_eq`, `rhcGainK_smul_eq`, `rhcGainG_smul_eq`,
  `rhcFeedbackLaw_smul_eq`, `rhcFeedbackLaw_smul_eq_neighborAvg`.

## Formalization notes

Remark 1 omits the control-independent neighbor-dispersion constant when rewriting the objective up
to additive constants; `sum_adj_quad_sub_eq_neighborAvg` formalizes the exact quadratic identity.
See `Papers/arxiv-1406.6167/README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_1406_6167

/-! ### Private matrix and quadratic-form helpers -/

section PrivateHelpers

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma isSymm_smul {n : Type*} {c : ℝ} {S : Matrix n n ℝ} (hS : S.IsSymm) :
    (c • S).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_smul, hS.eq]

private lemma posSemidef_smul {n : Type*} {c : ℝ} (hc : 0 ≤ c)
    {S : Matrix n n ℝ} (hS : S.PosSemidef) : (c • S).PosSemidef := by
  simpa using hS.smul hc

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_mul_mul_transpose {n m : Type*} [Fintype m]
    (M : Matrix n m ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.mul_mul_conjTranspose_same M

private lemma dotProduct_transpose_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    x ⬝ᵥ (Mᵀ *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) :
    (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm]

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_transpose_mulVec]

private lemma isUnit_smul_iff_of_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : c ≠ 0) (A : Matrix m m ℝ) : IsUnit (c • A) ↔ IsUnit A := by
  have hsmul : c • A = (c • (1 : Matrix m m ℝ)) * A := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hcU : IsUnit (c • (1 : Matrix m m ℝ)) :=
    ⟨⟨c • 1, c⁻¹ • 1, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩, rfl⟩
  rw [hsmul, IsUnit.mul_iff]; exact and_iff_right hcU

private lemma inv_smul_of_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : c ≠ 0) (A : Matrix m m ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  · have hcA : ¬ IsUnit (c • A).det := by
      rwa [← Matrix.isUnit_iff_isUnit_det, isUnit_smul_iff_of_ne_zero hc]
    rw [Matrix.nonsing_inv_apply_not_isUnit (c • A) hcA,
      Matrix.nonsing_inv_apply_not_isUnit A (by rwa [← Matrix.isUnit_iff_isUnit_det]), smul_zero]

private lemma isUnit_one_add_smul_mul_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (B : Matrix n m ℝ) {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    {d : ℝ} (hd : 0 ≤ d) (hP : P.PosSemidef) (hR : R.PosDef) :
    IsUnit (1 + d • P * B * R⁻¹ * Bᵀ) := by
  have hS : IsUnit (Matrix.lqrControlHessian B R (d • P)) :=
    (Matrix.posDef_lqrControlHessian B hR (posSemidef_smul hd hP)).isUnit
  have hfac : R * (1 + (R⁻¹ * Bᵀ) * (d • P * B)) = Matrix.lqrControlHessian B R (d • P) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.lqrControlHessian_def]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit), Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hU1 : IsUnit (1 + (R⁻¹ * Bᵀ) * (d • P * B)) :=
    (IsUnit.mul_iff.mp (hfac ▸ hS)).2
  have hU2 : IsUnit (1 + (d • P * B) * (R⁻¹ * Bᵀ)) :=
    (Matrix.isUnit_one_add_mul_iff (R⁻¹ * Bᵀ) (d • P * B)).mp hU1
  simpa only [Matrix.mul_assoc, Matrix.smul_mul] using hU2

private lemma inv_mul_transpose_mul_one_add_inv {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (B : Matrix n m ℝ) {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    {d : ℝ} (hd : 0 ≤ d) (hP : P.PosSemidef) (hR : R.PosDef) :
    R⁻¹ * Bᵀ * (1 + d • P * B * R⁻¹ * Bᵀ)⁻¹ =
      (Matrix.lqrControlHessian B R (d • P))⁻¹ * Bᵀ := by
  set S := Matrix.lqrControlHessian B R (d • P)
  set M := 1 + d • P * B * R⁻¹ * Bᵀ
  have hS : IsUnit S := (Matrix.posDef_lqrControlHessian B hR (posSemidef_smul hd hP)).isUnit
  have hM : IsUnit M := isUnit_one_add_smul_mul_mul_transpose B hd hP hR
  have hmul : S * (R⁻¹ * Bᵀ * M⁻¹) = Bᵀ := by
    calc S * (R⁻¹ * Bᵀ * M⁻¹)
        = (R * R⁻¹ * Bᵀ + Bᵀ * (d • P) * B * R⁻¹ * Bᵀ) * M⁻¹ := by
          simp only [S, Matrix.lqrControlHessian_def, Matrix.add_mul, Matrix.mul_assoc]
      _ = (Bᵀ + Bᵀ * (d • P * B * R⁻¹ * Bᵀ)) * M⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit),
            Matrix.one_mul]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = Bᵀ * M * M⁻¹ := by
          dsimp only [M]; rw [Matrix.mul_add, Matrix.mul_one]
      _ = Bᵀ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _
            ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.mul_one]
  calc R⁻¹ * Bᵀ * M⁻¹
      = S⁻¹ * S * (R⁻¹ * Bᵀ * M⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det S).mp hS), Matrix.one_mul]
    _ = S⁻¹ * (S * (R⁻¹ * Bᵀ * M⁻¹)) := by rw [Matrix.mul_assoc]
    _ = S⁻¹ * Bᵀ := by rw [hmul]

private lemma one_add_inv_mul_eq_sub_hessian {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (B : Matrix n m ℝ) {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    {d : ℝ} (hd : 0 ≤ d) (hP : P.PosSemidef) (hR : R.PosDef) (X : Matrix n n ℝ) :
    (1 + d • P * B * R⁻¹ * Bᵀ)⁻¹ * X =
      X - d • P * B * (Matrix.lqrControlHessian B R (d • P))⁻¹ * Bᵀ * X := by
  set M := 1 + d • P * B * R⁻¹ * Bᵀ
  have hM : IsUnit M := isUnit_one_add_smul_mul_mul_transpose B hd hP hR
  have hadd : M⁻¹ * X + d • P * B * (R⁻¹ * Bᵀ * M⁻¹) * X = X := by
    calc M⁻¹ * X + d • P * B * (R⁻¹ * Bᵀ * M⁻¹) * X
        = (1 + d • P * B * R⁻¹ * Bᵀ) * (M⁻¹ * X) := by
          rw [Matrix.add_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = (M * M⁻¹) * X := by rw [← Matrix.mul_assoc]
      _ = X := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.one_mul]
  rw [inv_mul_transpose_mul_one_add_inv B hd hP hR] at hadd
  exact eq_sub_of_add_eq (by simpa only [Matrix.mul_assoc] using hadd)

private lemma posSemidef_one_add_inv_mul {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (B : Matrix n m ℝ) {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    {d : ℝ} (hd : 0 ≤ d) (hP : P.PosSemidef) (hR : R.PosDef) :
    ((1 + d • P * B * R⁻¹ * Bᵀ)⁻¹ * P).PosSemidef := by
  set M := 1 + d • P * B * R⁻¹ * Bᵀ
  have hM : IsUnit M := isUnit_one_add_smul_mul_mul_transpose B hd hP hR
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hRinvSymm : R⁻¹.IsSymm := hR.inv.isHermitian.isSymm
  have hMT : Mᵀ = 1 + d • B * R⁻¹ * Bᵀ * P := by
    dsimp only [M]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_transpose, hRinvSymm.eq,
      hPsymm.eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hPM : P * Mᵀ = P + d • ((P * B) * R⁻¹ * (P * B)ᵀ) := by
    rw [hMT, Matrix.mul_add, Matrix.mul_one, Matrix.transpose_mul, hPsymm.eq]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hMTX : Mᵀ * (M⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.transpose_one]
  have heq : M⁻¹ * (P + d • ((P * B) * R⁻¹ * (P * B)ᵀ)) * (M⁻¹)ᵀ = M⁻¹ * P := by
    calc M⁻¹ * (P + d • ((P * B) * R⁻¹ * (P * B)ᵀ)) * (M⁻¹)ᵀ
        = M⁻¹ * (P * Mᵀ) * (M⁻¹)ᵀ := by rw [hPM]
      _ = M⁻¹ * P * (Mᵀ * (M⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * P := by rw [hMTX, Matrix.mul_one]
  rw [← heq]
  refine posSemidef_mul_mul_transpose M⁻¹ (hP.add (posSemidef_smul hd ?_))
  simpa only [Matrix.mul_assoc] using posSemidef_mul_mul_transpose (P * B) hR.inv.posSemidef

end PrivateHelpers

/-! ### 1. Problem 1: Distributed RHC Cost Functional -/

section CostFunctional

/-- Problem 1 (eq. (2), `Consensus_RHC_one_column.tex:224-240`):
local finite-horizon receding horizon control (RHC) cost functional for agent `i` in digraph
`G`, with system dynamics `(A, B)`, consensus state weights `(Q, QN)`, input weight `Ri`,
prediction horizon `N`, initial state `xi`, neighbor states `x`, and control sequence `u`. -/
@[expose] def rhcCost {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ t ∈ Finset.range N,
    (u t ⬝ᵥ (Ri *ᵥ u t) +
      ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) *
        ((Matrix.controlTrajectory A B xi u t - x j) ⬝ᵥ
          (Q *ᵥ (Matrix.controlTrajectory A B xi u t - x j))))) +
    ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) *
      ((Matrix.controlTrajectory A B xi u N - x j) ⬝ᵥ
        (QN *ᵥ (Matrix.controlTrajectory A B xi u N - x j)))

/-- Definitional sum formula for `rhcCost`. -/
theorem rhcCost_def {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) (u : ℕ → m → ℝ) :
    rhcCost G A B Q QN Ri N i xi x u =
      (∑ t ∈ Finset.range N,
        (u t ⬝ᵥ (Ri *ᵥ u t) +
          ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) *
            ((Matrix.controlTrajectory A B xi u t - x j) ⬝ᵥ
              (Q *ᵥ (Matrix.controlTrajectory A B xi u t - x j))))) +
        ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) *
          ((Matrix.controlTrajectory A B xi u N - x j) ⬝ᵥ
            (QN *ᵥ (Matrix.controlTrajectory A B xi u N - x j))) := rfl

/-- At horizon `0`, `rhcCost` reduces to the terminal consensus cost at `xi`. -/
@[simp, grind =]
lemma rhcCost_zero {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) (u : ℕ → m → ℝ) :
    rhcCost G A B Q QN Ri 0 i xi x u =
      ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) *
        ((xi - x j) ⬝ᵥ (QN *ᵥ (xi - x j))) := by
  simp [rhcCost]

/-- One-step terminal horizon extension formula for `rhcCost` at `N + 1`. -/
theorem rhcCost_succ {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) (u : ℕ → m → ℝ) :
    rhcCost G A B Q QN Ri (N + 1) i xi x u =
      (∑ t ∈ Finset.range N,
        (u t ⬝ᵥ (Ri *ᵥ u t) +
          ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) *
            ((Matrix.controlTrajectory A B xi u t - x j) ⬝ᵥ
              (Q *ᵥ (Matrix.controlTrajectory A B xi u t - x j))))) +
        (u N ⬝ᵥ (Ri *ᵥ u N) +
          ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) *
            ((Matrix.controlTrajectory A B xi u N - x j) ⬝ᵥ
              (Q *ᵥ (Matrix.controlTrajectory A B xi u N - x j))) +
          ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) *
            ((Matrix.controlTrajectory A B xi u (N + 1) - x j) ⬝ᵥ
              (QN *ᵥ (Matrix.controlTrajectory A B xi u (N + 1) - x j)))) := by
  rw [rhcCost_def, Finset.sum_range_succ, add_assoc]

/-- Dynamic programming one-step shift formula for `rhcCost` at `N + 1`, splitting off the
initial stage `t = 0` and shifting the remaining horizon `N` to `A *ᵥ xi + B *ᵥ u 0`. -/
theorem rhcCost_succ_shift {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) (u : ℕ → m → ℝ) :
    rhcCost G A B Q QN Ri (N + 1) i xi x u =
      u 0 ⬝ᵥ (Ri *ᵥ u 0) +
        ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ((xi - x j) ⬝ᵥ (Q *ᵥ (xi - x j))) +
        rhcCost G A B Q QN Ri N i (A *ᵥ xi + B *ᵥ u 0) x (fun t ↦ u (t + 1)) := by
  have hshift : ∀ t : ℕ,
      Matrix.controlTrajectory A B xi u (t + 1) =
        Matrix.controlTrajectory A B (A *ᵥ xi + B *ᵥ u 0) (fun s ↦ u (s + 1)) t := by
    intro t
    have ht := Matrix.controlTrajectory_add_time A B xi u 1 t
    rw [Nat.add_comm 1 t] at ht
    simpa [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
      Nat.add_comm 1] using ht
  rw [rhcCost_def, Finset.sum_range_succ', rhcCost_def]
  simp only [Matrix.controlTrajectory_zero, hshift]
  ring

/-- Causality of `rhcCost`: the `N`-step RHC cost depends only on `u t` for `t < N`. -/
theorem rhcCost_congr {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) {u v : ℕ → m → ℝ}
    (huv : ∀ t < N, u t = v t) :
    rhcCost G A B Q QN Ri N i xi x u = rhcCost G A B Q QN Ri N i xi x v := by
  have htraj : ∀ t ≤ N,
      Matrix.controlTrajectory A B xi u t = Matrix.controlTrajectory A B xi v t :=
    fun t ht ↦ Matrix.controlTrajectory_congr fun k hk ↦ huv k (lt_of_lt_of_le hk ht)
  rw [rhcCost_def, rhcCost_def, htraj N le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htN : t < N := Finset.mem_range.mp ht
  rw [huv t htN, htraj t (Nat.le_of_lt htN)]

end CostFunctional

/-! ### 2. Remark 1: Neighbor Average and Exact Quadratic-Form Identity -/

section NeighborAverage

/-- The uniform average of out-neighbor states of agent `i` in digraph `G`. -/
@[expose]
noncomputable def neighborAvg {V n : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (x : V → n → ℝ) (i : V) : n → ℝ :=
  (G.outDegree i : ℝ)⁻¹ • ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • x j

/-- Definitional formula for `neighborAvg`. -/
theorem neighborAvg_def {V n : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (x : V → n → ℝ) (i : V) :
    neighborAvg G x i =
      (G.outDegree i : ℝ)⁻¹ • ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • x j := rfl

/-- Coordinatewise evaluation of `neighborAvg`. -/
@[simp, grind =]
lemma neighborAvg_apply {V n : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (x : V → n → ℝ) (i : V) (k : n) :
    neighborAvg G x i k =
      (G.outDegree i : ℝ)⁻¹ * ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * x j k := by
  rw [neighborAvg_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  congr 1

/-- Summing the `{0, 1}` adjacency indicators over out-neighbors of `i` equals `G.outDegree i`. -/
theorem sum_adj_one_eq_outDegree {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (i : V) :
    ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) = (G.outDegree i : ℝ) := by
  rw [Digraph.outDegree_eq_card_filter, Finset.sum_boole, Finset.card_filter]

/-- Weighted neighbor-deviation vectors around `neighborAvg G x i` sum to zero whenever
`0 < G.outDegree i`. -/
theorem sum_adj_sub_neighborAvg {V n : Type*} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] {i : V} (hdeg : 0 < G.outDegree i) (x : V → n → ℝ) :
    ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • (x j - neighborAvg G x i) = 0 := by
  have hd : (G.outDegree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_adj_one_eq_outDegree]
  rw [neighborAvg_def, smul_smul, mul_inv_cancel₀ hd, one_smul, sub_self]

/-- Algebraic expansion of the consensus quadratic sum for any symmetric weight matrix `Q`. -/
theorem sum_adj_quad_sub_expand {V n : Type*} [Fintype V] [Fintype n]
    (G : Digraph V) [DecidableRel G.Adj] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    (i : V) (z : n → ℝ) (x : V → n → ℝ) :
    ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ((z - x j) ⬝ᵥ (Q *ᵥ (z - x j))) =
      (G.outDegree i : ℝ) * (z ⬝ᵥ (Q *ᵥ z)) -
        2 * (z ⬝ᵥ (Q *ᵥ ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • x j)) +
        ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (x j ⬝ᵥ (Q *ᵥ x j)) := by
  have h1 : ∀ j : V,
      (if G.Adj i j then (1 : ℝ) else 0) * ((z - x j) ⬝ᵥ (Q *ᵥ (z - x j))) =
        (if G.Adj i j then (1 : ℝ) else 0) * (z ⬝ᵥ (Q *ᵥ z)) -
          2 * (z ⬝ᵥ (Q *ᵥ ((if G.Adj i j then (1 : ℝ) else 0) • x j))) +
          (if G.Adj i j then (1 : ℝ) else 0) * (x j ⬝ᵥ (Q *ᵥ x j)) := fun j ↦ by
    rw [hQ.sub_dotProduct_mulVec_sub, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_adj_one_eq_outDegree, ← Finset.mul_sum, ← dotProduct_sum, ← Matrix.mulVec_sum]

/-- Remark 1 (`Consensus_RHC_one_column.tex:243-245`):
exact quadratic-form decomposition around `neighborAvg G x i`, showing that the consensus stage
term decomposes into `G.outDegree i` times the quadratic deviation from the neighbor average plus
the control-independent neighbor dispersion term. -/
theorem sum_adj_quad_sub_eq_neighborAvg {V n : Type*} [Fintype V] [Fintype n]
    (G : Digraph V) [DecidableRel G.Adj] {Q : Matrix n n ℝ} (hQ : Q.IsSymm)
    {i : V} (hdeg : 0 < G.outDegree i) (z : n → ℝ) (x : V → n → ℝ) :
    ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ((z - x j) ⬝ᵥ (Q *ᵥ (z - x j))) =
      (G.outDegree i : ℝ) *
          ((z - neighborAvg G x i) ⬝ᵥ (Q *ᵥ (z - neighborAvg G x i))) +
        ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) *
          ((x j - neighborAvg G x i) ⬝ᵥ (Q *ᵥ (x j - neighborAvg G x i))) := by
  let xbar := neighborAvg G x i
  have hsplit : ∀ j : V, z - x j = (z - xbar) - (x j - xbar) := fun j ↦ by abel
  have hstep : ∀ j : V,
      (if G.Adj i j then (1 : ℝ) else 0) * ((z - x j) ⬝ᵥ (Q *ᵥ (z - x j))) =
        (if G.Adj i j then (1 : ℝ) else 0) * ((z - xbar) ⬝ᵥ (Q *ᵥ (z - xbar))) -
          2 * ((z - xbar) ⬝ᵥ
            (Q *ᵥ ((if G.Adj i j then (1 : ℝ) else 0) • (x j - xbar)))) +
          (if G.Adj i j then (1 : ℝ) else 0) * ((x j - xbar) ⬝ᵥ (Q *ᵥ (x j - xbar))) := by
    intro j
    rw [hsplit j, hQ.sub_dotProduct_mulVec_sub, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_adj_one_eq_outDegree, ← Finset.mul_sum, ← dotProduct_sum, ← Matrix.mulVec_sum]
  rw [sum_adj_sub_neighborAvg G hdeg x]
  simp
  dsimp only [xbar]

end NeighborAverage

/-! ### 3. Backward Riccati and Auxiliary Matrix Recurrences -/

section RiccatiRecurrences

/-- Coupled backward Riccati matrix sequence `rhcP`, indexed backward from terminal time `s = 0`
where `rhcP ... 0 = QN`. -/
@[expose]
noncomputable def rhcP {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) : ℕ → Matrix n n ℝ
  | 0 => QN
  | s + 1 =>
      let Ps := rhcP A B Q QN R d s
      Aᵀ * (1 + d • Ps * B * R⁻¹ * Bᵀ)⁻¹ * Ps * A + Q

/-- Structural recursion characterization of `rhcP`. -/
theorem rhcP_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) :
    rhcP A B Q QN R d =
      Nat.rec QN (fun _ Ps ↦ Aᵀ * (1 + d • Ps * B * R⁻¹ * Bᵀ)⁻¹ * Ps * A + Q) := by
  funext s
  induction s with
  | zero => rfl
  | succ s ih =>
    change Aᵀ * (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ)⁻¹ *
      rhcP A B Q QN R d s * A + Q = _
    rw [ih]

/-- At terminal step `0`, `rhcP` equals `QN`. -/
@[simp, grind =]
lemma rhcP_zero {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ) (d : ℝ) :
    rhcP A B Q QN R d 0 = QN := rfl

/-- Backward one-step update for `rhcP`. -/
@[simp, grind =]
lemma rhcP_succ {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) (s : ℕ) :
    rhcP A B Q QN R d (s + 1) =
      Aᵀ * (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ)⁻¹ * rhcP A B Q QN R d s * A + Q :=
  rfl

/-- Coupled backward auxiliary matrix sequence `rhcDelta`, indexed backward from terminal time
`s = 0` where `rhcDelta ... 0 = -QN`. -/
@[expose]
noncomputable def rhcDelta {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) : ℕ → Matrix n n ℝ
  | 0 => -QN
  | s + 1 =>
      let Ps := rhcP A B Q QN R d s
      let Ds := rhcDelta A B Q QN R d s
      Aᵀ * (1 + d • Ps * B * R⁻¹ * Bᵀ)⁻¹ * Ds - Q

/-- Structural recursion characterization of `rhcDelta`. -/
theorem rhcDelta_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) :
    rhcDelta A B Q QN R d =
      Nat.rec (-QN) (fun s Ds ↦
        Aᵀ * (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ)⁻¹ * Ds - Q) := by
  funext s
  induction s with
  | zero => rfl
  | succ s ih =>
    change Aᵀ * (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ)⁻¹ *
      rhcDelta A B Q QN R d s - Q = _
    rw [ih]

/-- At terminal step `0`, `rhcDelta` equals `-QN`. -/
@[simp, grind =]
lemma rhcDelta_zero {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ) (d : ℝ) :
    rhcDelta A B Q QN R d 0 = -QN := rfl

/-- Backward one-step update for `rhcDelta`. -/
@[simp, grind =]
lemma rhcDelta_succ {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) (s : ℕ) :
    rhcDelta A B Q QN R d (s + 1) =
      Aᵀ * (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ)⁻¹ *
        rhcDelta A B Q QN R d s - Q := rfl

/-- State feedback gain matrix `rhcGainK` at remaining horizon `s`. -/
@[expose]
noncomputable def rhcGainK {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) (s : ℕ) : Matrix m n ℝ :=
  -(R⁻¹ * Bᵀ * (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ)⁻¹ * rhcP A B Q QN R d s * A)

/-- Definitional formula for `rhcGainK`. -/
theorem rhcGainK_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) (s : ℕ) :
    rhcGainK A B Q QN R d s =
      -(R⁻¹ * Bᵀ * (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ)⁻¹ *
        rhcP A B Q QN R d s * A) := rfl

/-- Entrywise evaluation of `rhcGainK`. -/
@[simp, grind =]
lemma rhcGainK_apply {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) (s : ℕ) (a : m) (b : n) :
    rhcGainK A B Q QN R d s a b =
      ((-(R⁻¹ * Bᵀ * (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ)⁻¹ *
        rhcP A B Q QN R d s * A) : Matrix m n ℝ)) a b := rfl

/-- Neighbor-tracking feedback gain matrix `rhcGainG` at remaining horizon `s`. -/
@[expose]
noncomputable def rhcGainG {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) (s : ℕ) : Matrix m n ℝ :=
  -(R⁻¹ * Bᵀ * (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ)⁻¹ * rhcDelta A B Q QN R d s)

/-- Definitional formula for `rhcGainG`. -/
theorem rhcGainG_def {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) (s : ℕ) :
    rhcGainG A B Q QN R d s =
      -(R⁻¹ * Bᵀ * (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ)⁻¹ *
        rhcDelta A B Q QN R d s) := rfl

/-- Entrywise evaluation of `rhcGainG`. -/
@[simp, grind =]
lemma rhcGainG_apply {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q QN : Matrix n n ℝ) (R : Matrix m m ℝ)
    (d : ℝ) (s : ℕ) (a : m) (b : n) :
    rhcGainG A B Q QN R d s a b =
      ((-(R⁻¹ * Bᵀ * (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ)⁻¹ *
        rhcDelta A B Q QN R d s) : Matrix m n ℝ)) a b := rfl

section RiccatiProperties

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- For `0 ≤ d`, `Q.PosSemidef`, `QN.PosSemidef`, and `R.PosDef`, every iterate `rhcP ... s` is
positive semidefinite. -/
theorem posSemidef_rhcP (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (s : ℕ) :
    (rhcP A B Q QN R d s).PosSemidef := by
  induction s with
  | zero => exact hQN
  | succ s ih =>
    rw [rhcP_succ, Matrix.mul_assoc Aᵀ _ (rhcP A B Q QN R d s)]
    exact (posSemidef_transpose_mul_mul A (posSemidef_one_add_inv_mul B hd ih hR)).add hQ

/-- For `0 ≤ d`, `Q.PosSemidef`, `QN.PosSemidef`, and `R.PosDef`, the matrix
`1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ` is invertible (`IsUnit`). -/
theorem isUnit_one_add_smul_rhcP_mul (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (s : ℕ) :
    IsUnit (1 + d • rhcP A B Q QN R d s * B * R⁻¹ * Bᵀ) :=
  isUnit_one_add_smul_mul_mul_transpose B hd (posSemidef_rhcP A B hd hQ hQN hR s) hR

/-- Scaling `rhcP` by `d ≥ 0` agrees with standard backward Riccati iteration
`Matrix.riccatiIter A B (d • Q) R (d • QN)`. -/
theorem smul_rhcP_eq_riccatiIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (s : ℕ) :
    d • rhcP A B Q QN R d s = Matrix.riccatiIter A B (d • Q) R (d • QN) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hPs := posSemidef_rhcP A B hd hQ hQN hR s
    have hsub := one_add_inv_mul_eq_sub_hessian B hd hPs hR (rhcP A B Q QN R d s)
    rw [rhcP_succ, Matrix.mul_assoc Aᵀ _ (rhcP A B Q QN R d s), hsub]
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_add, smul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.riccatiIter_succ, Matrix.riccatiStep_def, ← ih, Matrix.mul_assoc]
    abel

/-- Push-through formula expressing `rhcGainK` via `Matrix.lqrControlHessian`. -/
theorem rhcGainK_eq_neg_inv_lqrControlHessian (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (s : ℕ) :
    rhcGainK A B Q QN R d s =
      -((Matrix.lqrControlHessian B R (d • rhcP A B Q QN R d s))⁻¹ *
        (Bᵀ * rhcP A B Q QN R d s * A)) := by
  have hPs := posSemidef_rhcP A B hd hQ hQN hR s
  rw [rhcGainK_def, inv_mul_transpose_mul_one_add_inv B hd hPs hR]
  simp only [Matrix.mul_assoc]

/-- Push-through formula expressing `rhcGainG` via `Matrix.lqrControlHessian`. -/
theorem rhcGainG_eq_neg_inv_lqrControlHessian (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (s : ℕ) :
    rhcGainG A B Q QN R d s =
      -((Matrix.lqrControlHessian B R (d • rhcP A B Q QN R d s))⁻¹ *
        (Bᵀ * rhcDelta A B Q QN R d s)) := by
  have hPs := posSemidef_rhcP A B hd hQ hQN hR s
  rw [rhcGainG_def, inv_mul_transpose_mul_one_add_inv B hd hPs hR]
  simp only [Matrix.mul_assoc]

/-- Scaling `rhcGainK` by `d ≥ 0` yields `-Matrix.lqrGain A B R (d • rhcP ...)`. -/
theorem smul_rhcGainK_eq_neg_lqrGain (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (s : ℕ) :
    d • rhcGainK A B Q QN R d s =
      -(Matrix.lqrGain A B R (d • rhcP A B Q QN R d s)) := by
  rw [rhcGainK_eq_neg_inv_lqrControlHessian A B hd hQ hQN hR s, Matrix.lqrGain_def, smul_neg]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Decoupling of `rhcP` under `Ri = d • R` for `0 < d`: `rhcP A B Q QN (d • R) d s` reduces to
the topology-independent `Matrix.riccatiIter A B Q R QN s`. -/
theorem rhcP_smul_eq_riccatiIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ} {d : ℝ}
    (hd : 0 < d) (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (s : ℕ) :
    rhcP A B Q QN (d • R) d s = Matrix.riccatiIter A B Q R QN s := by
  have heq1 : ∀ k : ℕ, rhcP A B Q QN (d • R) d k = rhcP A B Q QN R 1 k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [rhcP_succ, rhcP_succ, ih, inv_smul_of_ne_zero hd.ne' R]
      have hfac : d • rhcP A B Q QN R 1 k * B * (d⁻¹ • R⁻¹) * Bᵀ =
          (1 : ℝ) • rhcP A B Q QN R 1 k * B * R⁻¹ * Bᵀ := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      rw [hfac]
  rw [heq1 s]
  simpa only [one_smul] using smul_rhcP_eq_riccatiIter A B (zero_le_one : (0 : ℝ) ≤ 1) hQ hQN hR s

/-- Decoupling of `rhcDelta` under `Ri = d • R` for `0 < d`: `rhcDelta A B Q QN (d • R) d s`
equals `rhcDelta A B Q QN R 1 s`. -/
theorem rhcDelta_smul_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ} {d : ℝ}
    (hd : 0 < d) (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (s : ℕ) :
    rhcDelta A B Q QN (d • R) d s = rhcDelta A B Q QN R 1 s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [rhcDelta_succ, rhcDelta_succ, ih, rhcP_smul_eq_riccatiIter A B hd hQ hQN hR s,
      inv_smul_of_ne_zero hd.ne' R]
    have h1 : rhcP A B Q QN R 1 s = Matrix.riccatiIter A B Q R QN s := by
      simpa only [one_smul] using
        smul_rhcP_eq_riccatiIter A B (zero_le_one : (0 : ℝ) ≤ 1) hQ hQN hR s
    rw [h1]
    have hfac : d • Matrix.riccatiIter A B Q R QN s * B * (d⁻¹ • R⁻¹) * Bᵀ =
        (1 : ℝ) • Matrix.riccatiIter A B Q R QN s * B * R⁻¹ * Bᵀ := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    rw [hfac]

/-- Decoupling of `rhcGainK` under `Ri = d • R` for `0 < d`. -/
theorem rhcGainK_smul_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ} {d : ℝ}
    (hd : 0 < d) (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (s : ℕ) :
    rhcGainK A B Q QN (d • R) d s =
      d⁻¹ • (-Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN s)) := by
  have hdR : (d • R).PosDef := hR.smul hd
  have h1 := smul_rhcGainK_eq_neg_lqrGain A B (le_of_lt hd) hQ hQN hdR s
  have hP := rhcP_smul_eq_riccatiIter A B hd hQ hQN hR s
  have hgain : Matrix.lqrGain A B (d • R) (d • Matrix.riccatiIter A B Q R QN s) =
      Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN s) := by
    rw [Matrix.lqrGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def,
      Matrix.lqrControlHessian_def]
    have hH : d • R + Bᵀ * (d • Matrix.riccatiIter A B Q R QN s) * B =
        d • (R + Bᵀ * Matrix.riccatiIter A B Q R QN s * B) := by
      simp only [smul_add, Matrix.mul_smul, Matrix.smul_mul]
    rw [hH, inv_smul_of_ne_zero hd.ne']
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  rw [hP] at h1
  calc rhcGainK A B Q QN (d • R) d s
      = d⁻¹ • (d • rhcGainK A B Q QN (d • R) d s) := by
        rw [smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    _ = d⁻¹ • (-Matrix.lqrGain A B (d • R) (d • Matrix.riccatiIter A B Q R QN s)) := by rw [h1]
    _ = d⁻¹ • (-Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R QN s)) := by rw [hgain]

/-- Decoupling of `rhcGainG` under `Ri = d • R` for `0 < d`. -/
theorem rhcGainG_smul_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ} {d : ℝ}
    (hd : 0 < d) (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef) (s : ℕ) :
    rhcGainG A B Q QN (d • R) d s =
      d⁻¹ • (-((Matrix.lqrControlHessian B R (Matrix.riccatiIter A B Q R QN s))⁻¹ *
        Bᵀ * rhcDelta A B Q QN R 1 s)) := by
  have hdR : (d • R).PosDef := hR.smul hd
  rw [rhcGainG_eq_neg_inv_lqrControlHessian A B (le_of_lt hd) hQ hQN hdR s,
    rhcP_smul_eq_riccatiIter A B hd hQ hQN hR s,
    rhcDelta_smul_eq A B hd hQ hQN hR s, Matrix.lqrControlHessian_def,
    Matrix.lqrControlHessian_def]
  have hH : d • R + Bᵀ * (d • Matrix.riccatiIter A B Q R QN s) * B =
      d • (R + Bᵀ * Matrix.riccatiIter A B Q R QN s * B) := by
    simp only [smul_add, Matrix.mul_smul, Matrix.smul_mul]
  rw [hH, inv_smul_of_ne_zero hd.ne', Matrix.smul_mul, smul_neg, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

end RiccatiProperties

end RiccatiRecurrences

/-! ### 4. Optimal RHC Control, Dynamic Programming Completion of Squares, and Theorem 1 -/

section OptimalControl

/-- Optimal finite-horizon RHC closed-loop state trajectory `rhcOptTraj` for agent `i` under
initial state `xi` and neighbor states `x`. -/
@[expose] noncomputable def rhcOptTraj {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) : ℕ → n → ℝ
  | 0 => xi
  | t + 1 =>
      let xt := rhcOptTraj G A B Q QN Ri N i xi x t
      if t < N then
        let d : ℝ := (G.outDegree i : ℝ)
        let s := N - 1 - t
        let ut := ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
          (rhcGainK A B Q QN Ri d s *ᵥ xt + rhcGainG A B Q QN Ri d s *ᵥ x j)
        A *ᵥ xt + B *ᵥ ut
      else A *ᵥ xt

/-- Structural recursion characterization of `rhcOptTraj`. -/
theorem rhcOptTraj_def {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) :
    rhcOptTraj G A B Q QN Ri N i xi x =
      Nat.rec xi (fun t xt ↦
        if t < N then
          let d : ℝ := (G.outDegree i : ℝ)
          let s := N - 1 - t
          let ut := ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
            (rhcGainK A B Q QN Ri d s *ᵥ xt + rhcGainG A B Q QN Ri d s *ᵥ x j)
          A *ᵥ xt + B *ᵥ ut
        else A *ᵥ xt) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    change (if t < N then
        let d : ℝ := (G.outDegree i : ℝ)
        let s := N - 1 - t
        let ut := ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
          (rhcGainK A B Q QN Ri d s *ᵥ rhcOptTraj G A B Q QN Ri N i xi x t +
            rhcGainG A B Q QN Ri d s *ᵥ x j)
        A *ᵥ rhcOptTraj G A B Q QN Ri N i xi x t + B *ᵥ ut
      else A *ᵥ rhcOptTraj G A B Q QN Ri N i xi x t) = _
    rw [ih]

/-- At time `0`, `rhcOptTraj` equals the initial state `xi`. -/
@[simp, grind =]
lemma rhcOptTraj_zero {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) :
    rhcOptTraj G A B Q QN Ri N i xi x 0 = xi := rfl

/-- One-step recursion for `rhcOptTraj` at `t + 1`. -/
@[simp, grind =]
lemma rhcOptTraj_succ {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) (t : ℕ) :
    rhcOptTraj G A B Q QN Ri N i xi x (t + 1) =
      if t < N then
        let d : ℝ := (G.outDegree i : ℝ)
        let s := N - 1 - t
        let ut := ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
          (rhcGainK A B Q QN Ri d s *ᵥ rhcOptTraj G A B Q QN Ri N i xi x t +
            rhcGainG A B Q QN Ri d s *ᵥ x j)
        A *ᵥ rhcOptTraj G A B Q QN Ri N i xi x t + B *ᵥ ut
      else A *ᵥ rhcOptTraj G A B Q QN Ri N i xi x t := rfl

/-- Optimal finite-horizon open-loop RHC control sequence `rhcOptControl` for agent `i`, given by
`∑ j, a_{ij} • (rhcGainK ... (N - 1 - t) *ᵥ x*(t) + rhcGainG ... (N - 1 - t) *ᵥ x j)` for `t < N`
and `0` for `t ≥ N`. -/
@[expose] noncomputable def rhcOptControl {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) (t : ℕ) : m → ℝ :=
  if t < N then
    let d : ℝ := (G.outDegree i : ℝ)
    let s := N - 1 - t
    ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
      (rhcGainK A B Q QN Ri d s *ᵥ rhcOptTraj G A B Q QN Ri N i xi x t +
        rhcGainG A B Q QN Ri d s *ᵥ x j)
  else 0

/-- Definitional piecewise formula for `rhcOptControl`. -/
theorem rhcOptControl_def {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) (t : ℕ) :
    rhcOptControl G A B Q QN Ri N i xi x t =
      if t < N then
        let d : ℝ := (G.outDegree i : ℝ)
        let s := N - 1 - t
        ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
          (rhcGainK A B Q QN Ri d s *ᵥ rhcOptTraj G A B Q QN Ri N i xi x t +
            rhcGainG A B Q QN Ri d s *ᵥ x j)
      else 0 := rfl

/-- Evaluation of `rhcOptControl` for `t < N`. -/
@[simp, grind =]
lemma rhcOptControl_of_lt {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) {t : ℕ} (ht : t < N) :
    rhcOptControl G A B Q QN Ri N i xi x t =
      ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
        (rhcGainK A B Q QN Ri (G.outDegree i : ℝ) (N - 1 - t) *ᵥ
            rhcOptTraj G A B Q QN Ri N i xi x t +
          rhcGainG A B Q QN Ri (G.outDegree i : ℝ) (N - 1 - t) *ᵥ x j) := by
  simp [rhcOptControl, ht]

/-- For `t ≥ N`, `rhcOptControl` vanishes. -/
@[simp, grind =]
lemma rhcOptControl_of_le {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) {t : ℕ} (ht : N ≤ t) :
    rhcOptControl G A B Q QN Ri N i xi x t = 0 := by
  simp [rhcOptControl, not_lt_of_ge ht]

/-- The open-loop state trajectory under `rhcOptControl` agrees with `rhcOptTraj` at all steps. -/
theorem controlTrajectory_rhcOptControl {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (xi : n → ℝ) (x : V → n → ℝ) (t : ℕ) :
    Matrix.controlTrajectory A B xi (rhcOptControl G A B Q QN Ri N i xi x) t =
      rhcOptTraj G A B Q QN Ri N i xi x t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Matrix.controlTrajectory_succ, ih, rhcOptTraj_succ]
    by_cases ht : t < N <;> simp [ht, not_lt.mp]

section DynamicProgrammingProofs

private noncomputable def rhcStepFeedback {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (s : ℕ) (i : V) (z : n → ℝ)
    (x : V → n → ℝ) : m → ℝ :=
  ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
    (rhcGainK A B Q QN Ri (G.outDegree i : ℝ) s *ᵥ z +
      rhcGainG A B Q QN Ri (G.outDegree i : ℝ) s *ᵥ x j)

private noncomputable def rhcValueConst {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) : ℕ → V → (V → n → ℝ) → ℝ
  | 0, i, x => ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (x j ⬝ᵥ (QN *ᵥ x j))
  | s + 1, i, x =>
      let d : ℝ := (G.outDegree i : ℝ)
      let sbar := ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • x j
      let Hs := Matrix.lqrControlHessian B Ri (d • rhcP A B Q QN Ri d s)
      let w := Bᵀ *ᵥ (rhcDelta A B Q QN Ri d s *ᵥ sbar)
      rhcValueConst G A B Q QN Ri s i x +
        (∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * (x j ⬝ᵥ (Q *ᵥ x j))) -
        w ⬝ᵥ (Hs⁻¹ *ᵥ w)

private noncomputable def rhcValue {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (s : ℕ) (i : V) (z : n → ℝ)
    (x : V → n → ℝ) : ℝ :=
  let d : ℝ := (G.outDegree i : ℝ)
  let sbar := ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • x j
  d * (z ⬝ᵥ (rhcP A B Q QN Ri d s *ᵥ z)) +
    2 * (z ⬝ᵥ (rhcDelta A B Q QN Ri d s *ᵥ sbar)) +
    rhcValueConst G A B Q QN Ri s i x

private lemma rhcValue_zero {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} (hQN : QN.PosSemidef) (Ri : Matrix m m ℝ)
    (i : V) (z : n → ℝ) (x : V → n → ℝ) :
    rhcValue G A B Q QN Ri 0 i z x =
      ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ((z - x j) ⬝ᵥ (QN *ᵥ (z - x j))) := by
  have hQNsymm : QN.IsSymm := hQN.isHermitian.isSymm
  rw [sum_adj_quad_sub_expand G hQNsymm i z x, rhcValue, rhcValueConst, rhcP_zero, rhcDelta_zero]
  rw [Matrix.neg_mulVec, dotProduct_neg]
  ring

private lemma rhcStepFeedback_eq_split {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (s : ℕ) (i : V) (z : n → ℝ)
    (x : V → n → ℝ) :
    rhcStepFeedback G A B Q QN Ri s i z x =
      (G.outDegree i : ℝ) • (rhcGainK A B Q QN Ri (G.outDegree i : ℝ) s *ᵥ z) +
        rhcGainG A B Q QN Ri (G.outDegree i : ℝ) s *ᵥ
          ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • x j := by
  rw [rhcStepFeedback]
  simp_rw [smul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_adj_one_eq_outDegree]
  congr 1
  simp_rw [← Matrix.mulVec_smul]
  rw [← Matrix.mulVec_sum]

private lemma rhcStep_completion_of_squares {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {Ri : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hRi : Ri.PosDef)
    (s : ℕ) (i : V) (z : n → ℝ) (x : V → n → ℝ) (u : m → ℝ) :
    u ⬝ᵥ (Ri *ᵥ u) +
        ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * ((z - x j) ⬝ᵥ (Q *ᵥ (z - x j))) +
        rhcValue G A B Q QN Ri s i (A *ᵥ z + B *ᵥ u) x =
      rhcValue G A B Q QN Ri (s + 1) i z x +
        (u - rhcStepFeedback G A B Q QN Ri s i z x) ⬝ᵥ
          (Matrix.lqrControlHessian B Ri
              ((G.outDegree i : ℝ) • rhcP A B Q QN Ri (G.outDegree i : ℝ) s) *ᵥ
            (u - rhcStepFeedback G A B Q QN Ri s i z x)) := by
  let d : ℝ := (G.outDegree i : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let Ps := rhcP A B Q QN Ri d s
  let Ds := rhcDelta A B Q QN Ri d s
  let H := Matrix.lqrControlHessian B Ri (d • Ps)
  let sbar := ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • x j
  let uopt := rhcStepFeedback G A B Q QN Ri s i z x
  have hPs : Ps.PosSemidef := posSemidef_rhcP A B hd hQ hQN hRi s
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hPsymm : Ps.IsSymm := hPs.isHermitian.isSymm
  have hHpos : H.PosDef := Matrix.posDef_lqrControlHessian B hRi (posSemidef_smul hd hPs)
  have hHsymm : H.IsSymm := hHpos.isHermitian.isSymm
  have hHinvSymm : H⁻¹.IsSymm := hHpos.inv.isHermitian.isSymm
  have hHunit : IsUnit H := hHpos.isUnit
  let v1 := A *ᵥ z
  let v2 := Ds *ᵥ sbar
  let w1 := Bᵀ *ᵥ (Ps *ᵥ v1)
  let w2 := Bᵀ *ᵥ v2
  have hHK : H * rhcGainK A B Q QN Ri d s = -(Bᵀ * Ps * A) := by
    rw [rhcGainK_eq_neg_inv_lqrControlHessian A B hd hQ hQN hRi s, Matrix.mul_neg,
      ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det H).mp hHunit), Matrix.one_mul]
  have hHG : H * rhcGainG A B Q QN Ri d s = -(Bᵀ * Ds) := by
    rw [rhcGainG_eq_neg_inv_lqrControlHessian A B hd hQ hQN hRi s, Matrix.mul_neg,
      ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det H).mp hHunit), Matrix.one_mul]
  have hHuopt : H *ᵥ uopt = -(d • w1 + w2) := by
    dsimp only [uopt]
    rw [rhcStepFeedback_eq_split, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hHK, Matrix.mulVec_mulVec, hHG]
    simp only [Matrix.neg_mulVec, Matrix.mulVec_mulVec, smul_neg, w1, w2, v1, v2]
    abel
  have huopt_eq : uopt = -(d • (H⁻¹ *ᵥ w1) + H⁻¹ *ᵥ w2) := by
    calc uopt = (H⁻¹ * H) *ᵥ uopt := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det H).mp hHunit),
            Matrix.one_mulVec]
      _ = H⁻¹ *ᵥ (H *ᵥ uopt) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = -(d • (H⁻¹ *ᵥ w1) + H⁻¹ *ᵥ w2) := by
          rw [hHuopt, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_smul]
  have huopt_quad : uopt ⬝ᵥ (H *ᵥ uopt) =
      d * d * (w1 ⬝ᵥ (H⁻¹ *ᵥ w1)) + 2 * d * (w1 ⬝ᵥ (H⁻¹ *ᵥ w2)) + w2 ⬝ᵥ (H⁻¹ *ᵥ w2) := by
    rw [hHuopt]
    conv_lhs => rw [huopt_eq]
    rw [neg_dotProduct, dotProduct_neg, neg_neg, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    have hcomm1 : (H⁻¹ *ᵥ w1) ⬝ᵥ w1 = w1 ⬝ᵥ (H⁻¹ *ᵥ w1) := dotProduct_comm _ _
    have hcomm2 : (H⁻¹ *ᵥ w2) ⬝ᵥ w1 = w1 ⬝ᵥ (H⁻¹ *ᵥ w2) := dotProduct_comm _ _
    have hcomm3 : (H⁻¹ *ᵥ w1) ⬝ᵥ w2 = w1 ⬝ᵥ (H⁻¹ *ᵥ w2) := by
      rw [dotProduct_comm, hHinvSymm.dotProduct_mulVec_comm]
    have hcomm4 : (H⁻¹ *ᵥ w2) ⬝ᵥ w2 = w2 ⬝ᵥ (H⁻¹ *ᵥ w2) := dotProduct_comm _ _
    rw [hcomm1, hcomm2, hcomm3, hcomm4]
    ring
  have hP_dot : ∀ a b : n → ℝ, (Ps *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Ps *ᵥ b) := fun a b ↦ by
    rw [dotProduct_comm, hPsymm.dotProduct_mulVec_comm]
  have hw11 : w1 ⬝ᵥ (H⁻¹ *ᵥ w1) = v1 ⬝ᵥ ((Ps * B * H⁻¹ * Bᵀ * Ps) *ᵥ v1) := by
    dsimp only [w1]
    rw [transpose_mulVec_dotProduct, hP_dot]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hw12 : w1 ⬝ᵥ (H⁻¹ *ᵥ w2) = v1 ⬝ᵥ ((Ps * B * H⁻¹ * Bᵀ * Ds) *ᵥ sbar) := by
    dsimp only [w1, w2, v2]
    rw [transpose_mulVec_dotProduct, hP_dot]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hPsucc_quad : z ⬝ᵥ (rhcP A B Q QN Ri d (s + 1) *ᵥ z) =
      z ⬝ᵥ (Q *ᵥ z) + v1 ⬝ᵥ (Ps *ᵥ v1) -
        d * (v1 ⬝ᵥ ((Ps * B * H⁻¹ * Bᵀ * Ps) *ᵥ v1)) := by
    have hsub := one_add_inv_mul_eq_sub_hessian B hd hPs hRi Ps
    rw [rhcP_succ, Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc Aᵀ _ Ps, hsub,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub,
      dotProduct_transpose_mul_mul_mulVec]
    have hterm : (Aᵀ * (d • Ps * B * H⁻¹ * Bᵀ * Ps) * A) *ᵥ z =
        Aᵀ *ᵥ (d • ((Ps * B * H⁻¹ * Bᵀ * Ps) *ᵥ v1)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, v1]
    rw [hterm, dotProduct_transpose_mulVec, dotProduct_smul, smul_eq_mul]
    dsimp only [v1]
    ring
  have hDsucc_cross : z ⬝ᵥ (rhcDelta A B Q QN Ri d (s + 1) *ᵥ sbar) =
      -(z ⬝ᵥ (Q *ᵥ sbar)) + v1 ⬝ᵥ v2 -
        d * (v1 ⬝ᵥ ((Ps * B * H⁻¹ * Bᵀ * Ds) *ᵥ sbar)) := by
    have hsub := one_add_inv_mul_eq_sub_hessian B hd hPs hRi Ds
    rw [rhcDelta_succ, Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc Aᵀ,
      hsub, Matrix.mul_sub, Matrix.sub_mulVec, dotProduct_sub]
    have hterm1 : (Aᵀ * Ds) *ᵥ sbar = Aᵀ *ᵥ v2 := by rw [← Matrix.mulVec_mulVec]
    have hterm2 : (Aᵀ * (d • Ps * B * H⁻¹ * Bᵀ * Ds)) *ᵥ sbar =
        Aᵀ *ᵥ (d • ((Ps * B * H⁻¹ * Bᵀ * Ds) *ᵥ sbar)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    rw [hterm1, hterm2, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec,
      dotProduct_smul, smul_eq_mul]
    dsimp only [v1]
    ring
  have hHu : u ⬝ᵥ (H *ᵥ u) = u ⬝ᵥ (Ri *ᵥ u) + d * ((B *ᵥ u) ⬝ᵥ (Ps *ᵥ (B *ᵥ u))) := by
    dsimp only [H]
    rw [Matrix.lqrControlHessian_def, Matrix.add_mulVec, dotProduct_add,
      dotProduct_transpose_mul_mul_mulVec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hHcross : u ⬝ᵥ (H *ᵥ uopt) =
      -(d * ((B *ᵥ u) ⬝ᵥ (Ps *ᵥ v1)) + (B *ᵥ u) ⬝ᵥ v2) := by
    rw [hHuopt, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul]
    dsimp only [w1, w2]
    rw [dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
  have hV_next : rhcValue G A B Q QN Ri s i (A *ᵥ z + B *ᵥ u) x =
      d * (v1 ⬝ᵥ (Ps *ᵥ v1)) + d * ((B *ᵥ u) ⬝ᵥ (Ps *ᵥ (B *ᵥ u))) +
        2 * d * ((B *ᵥ u) ⬝ᵥ (Ps *ᵥ v1)) + 2 * (v1 ⬝ᵥ v2) + 2 * ((B *ᵥ u) ⬝ᵥ v2) +
        rhcValueConst G A B Q QN Ri s i x := by
    dsimp only [rhcValue]
    rw [hPsymm.add_dotProduct_mulVec_add, add_dotProduct,
      hPsymm.dotProduct_mulVec_comm (x := A *ᵥ z) (y := B *ᵥ u)]
    dsimp only [Ps, Ds, d, sbar, v1, v2]
    ring
  rw [sum_adj_quad_sub_expand G hQsymm i z x, hV_next, hHsymm.sub_dotProduct_mulVec_sub,
    hHu, hHcross, huopt_quad, hw11, hw12]
  dsimp only [rhcValue, rhcValueConst]
  rw [hPsucc_quad, hDsucc_cross]
  dsimp only [d, Ps, Ds, H, sbar, v1, v2, w2]
  ring

private lemma rhcCost_eq_value_add_sum {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {Ri : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hRi : Ri.PosDef)
    (N : ℕ) (i : V) (xi : n → ℝ) (x : V → n → ℝ) (u : ℕ → m → ℝ) :
    rhcCost G A B Q QN Ri N i xi x u =
      rhcValue G A B Q QN Ri N i xi x +
        ∑ t ∈ Finset.range N,
          (u t - rhcStepFeedback G A B Q QN Ri (N - 1 - t) i
              (Matrix.controlTrajectory A B xi u t) x) ⬝ᵥ
            (Matrix.lqrControlHessian B Ri
                ((G.outDegree i : ℝ) • rhcP A B Q QN Ri (G.outDegree i : ℝ) (N - 1 - t)) *ᵥ
              (u t - rhcStepFeedback G A B Q QN Ri (N - 1 - t) i
                (Matrix.controlTrajectory A B xi u t) x)) := by
  induction N generalizing xi u with
  | zero =>
    rw [rhcCost_zero, rhcValue_zero G A B hQN Ri i xi x, Finset.range_zero, Finset.sum_empty,
      add_zero]
  | succ N ih =>
    rw [rhcCost_succ_shift, ih (A *ᵥ xi + B *ᵥ u 0) (fun t ↦ u (t + 1))]
    have hstep := rhcStep_completion_of_squares G A B hQ hQN hRi N i xi x (u 0)
    have htraj : ∀ t : ℕ,
        Matrix.controlTrajectory A B (A *ᵥ xi + B *ᵥ u 0) (fun s ↦ u (s + 1)) t =
          Matrix.controlTrajectory A B xi u (t + 1) := fun t ↦ by
      have ht := Matrix.controlTrajectory_add_time A B xi u 1 t
      rw [Nat.add_comm 1 t] at ht
      simpa [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
        Nat.add_comm 1] using ht.symm
    have hidx : ∀ t ∈ Finset.range N, N - 1 - t = (N + 1) - 1 - (t + 1) := fun t _ ↦ by omega
    rw [Finset.sum_range_succ']
    have hsum_eq :
        (∑ t ∈ Finset.range N,
          (u (t + 1) - rhcStepFeedback G A B Q QN Ri (N - 1 - t) i
              (Matrix.controlTrajectory A B (A *ᵥ xi + B *ᵥ u 0) (fun s ↦ u (s + 1)) t) x) ⬝ᵥ
            (Matrix.lqrControlHessian B Ri
                ((G.outDegree i : ℝ) • rhcP A B Q QN Ri (G.outDegree i : ℝ) (N - 1 - t)) *ᵥ
              (u (t + 1) - rhcStepFeedback G A B Q QN Ri (N - 1 - t) i
                (Matrix.controlTrajectory A B (A *ᵥ xi + B *ᵥ u 0) (fun s ↦ u (s + 1)) t) x))) =
          ∑ t ∈ Finset.range N,
            (u (t + 1) - rhcStepFeedback G A B Q QN Ri ((N + 1) - 1 - (t + 1)) i
                (Matrix.controlTrajectory A B xi u (t + 1)) x) ⬝ᵥ
              (Matrix.lqrControlHessian B Ri
                  ((G.outDegree i : ℝ) •
                    rhcP A B Q QN Ri (G.outDegree i : ℝ) ((N + 1) - 1 - (t + 1))) *ᵥ
                (u (t + 1) - rhcStepFeedback G A B Q QN Ri ((N + 1) - 1 - (t + 1)) i
                  (Matrix.controlTrajectory A B xi u (t + 1)) x)) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [htraj t, hidx t ht]
    rw [hsum_eq]
    have hN0 : N = (N + 1) - 1 - 0 := by omega
    rw [← hN0]
    simp only [Matrix.controlTrajectory_zero]
    linarith

private lemma rhcCost_rhcOptControl_eq_rhcValue {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {Ri : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hRi : Ri.PosDef)
    (N : ℕ) (i : V) (xi : n → ℝ) (x : V → n → ℝ) :
    rhcCost G A B Q QN Ri N i xi x (rhcOptControl G A B Q QN Ri N i xi x) =
      rhcValue G A B Q QN Ri N i xi x := by
  rw [rhcCost_eq_value_add_sum G A B hQ hQN hRi N i xi x, Finset.sum_eq_zero, add_zero]
  intro t ht
  have htN : t < N := Finset.mem_range.mp ht
  rw [rhcOptControl_of_lt G A B Q QN Ri N i xi x htN, controlTrajectory_rhcOptControl]
  have hfb :
      (∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
        (rhcGainK A B Q QN Ri (G.outDegree i : ℝ) (N - 1 - t) *ᵥ
            rhcOptTraj G A B Q QN Ri N i xi x t +
          rhcGainG A B Q QN Ri (G.outDegree i : ℝ) (N - 1 - t) *ᵥ x j)) =
      rhcStepFeedback G A B Q QN Ri (N - 1 - t) i (rhcOptTraj G A B Q QN Ri N i xi x t) x := rfl
  rw [hfb, sub_self, zero_dotProduct]

end DynamicProgrammingProofs

/-- Theorem 1 (`Consensus_RHC_one_column.tex:250-267`)
completion-of-squares identity: for any horizon `N`, initial state `xi`, neighbor states `x`, and
control sequence `u`, `rhcCost ... u` equals `rhcCost ... (rhcOptControl ...)` plus the sum of
positive-definite control-deviation penalties over `0 ≤ t < N`. -/
theorem rhcCost_eq_completion_of_squares {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {Ri : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hRi : Ri.PosDef)
    (N : ℕ) (i : V) (xi : n → ℝ) (x : V → n → ℝ) (u : ℕ → m → ℝ) :
    rhcCost G A B Q QN Ri N i xi x u =
      rhcCost G A B Q QN Ri N i xi x (rhcOptControl G A B Q QN Ri N i xi x) +
        ∑ t ∈ Finset.range N,
          let d : ℝ := (G.outDegree i : ℝ)
          let xt := Matrix.controlTrajectory A B xi u t
          let ufb := ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
            (rhcGainK A B Q QN Ri d (N - 1 - t) *ᵥ xt +
              rhcGainG A B Q QN Ri d (N - 1 - t) *ᵥ x j)
          (u t - ufb) ⬝ᵥ
            (Matrix.lqrControlHessian B Ri (d • rhcP A B Q QN Ri d (N - 1 - t)) *ᵥ
              (u t - ufb)) := by
  rw [rhcCost_rhcOptControl_eq_rhcValue G A B hQ hQN hRi N i xi x]
  exact rhcCost_eq_value_add_sum G A B hQ hQN hRi N i xi x u

/-- Theorem 1 (`Consensus_RHC_one_column.tex:250-267`)
global optimality of the RHC feedback control sequence: for every control sequence `u`,
`rhcCost ... (rhcOptControl ...) ≤ rhcCost ... u`. -/
theorem rhcCost_rhcOptControl_le {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {Ri : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hRi : Ri.PosDef)
    (N : ℕ) (i : V) (xi : n → ℝ) (x : V → n → ℝ) (u : ℕ → m → ℝ) :
    rhcCost G A B Q QN Ri N i xi x (rhcOptControl G A B Q QN Ri N i xi x) ≤
      rhcCost G A B Q QN Ri N i xi x u := by
  rw [rhcCost_eq_completion_of_squares G A B hQ hQN hRi N i xi x u]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun t _ ↦ ?_)
  exact posSemidef_quad_nonneg
    (Matrix.posDef_lqrControlHessian B hRi
      (posSemidef_smul (Nat.cast_nonneg _)
        (posSemidef_rhcP A B (Nat.cast_nonneg _) hQ hQN hRi (N - 1 - t)))).posSemidef _

/-- Theorem 1 (`Consensus_RHC_one_column.tex:250-267`)
uniqueness of the optimal RHC control sequence: `rhcCost ... u = rhcCost ... uOpt` if and only
if `u t = uOpt t` for all `t < N`. -/
theorem rhcCost_eq_opt_iff {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {Ri : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hRi : Ri.PosDef)
    (N : ℕ) (i : V) (xi : n → ℝ) (x : V → n → ℝ) (u : ℕ → m → ℝ) :
    rhcCost G A B Q QN Ri N i xi x u =
        rhcCost G A B Q QN Ri N i xi x (rhcOptControl G A B Q QN Ri N i xi x) ↔
      ∀ t < N, u t = rhcOptControl G A B Q QN Ri N i xi x t := by
  let d : ℝ := (G.outDegree i : ℝ)
  let v : ℕ → m → ℝ := fun t ↦
    u t - rhcStepFeedback G A B Q QN Ri (N - 1 - t) i (Matrix.controlTrajectory A B xi u t) x
  let S : ℕ → Matrix m m ℝ := fun t ↦
    Matrix.lqrControlHessian B Ri (d • rhcP A B Q QN Ri d (N - 1 - t))
  have hS_pos : ∀ t : ℕ, (S t).PosDef := fun t ↦
    Matrix.posDef_lqrControlHessian B hRi
      (posSemidef_smul (Nat.cast_nonneg _) (posSemidef_rhcP A B (Nat.cast_nonneg _) hQ hQN hRi _))
  have hnn : ∀ t ∈ Finset.range N, 0 ≤ v t ⬝ᵥ (S t *ᵥ v t) := fun t _ ↦
    posSemidef_quad_nonneg (hS_pos t).posSemidef (v t)
  rw [rhcCost_eq_completion_of_squares G A B hQ hQN hRi N i xi x u, add_eq_left]
  change (∑ t ∈ Finset.range N, v t ⬝ᵥ (S t *ᵥ v t)) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · have hv0 : ∀ t < N, v t = 0 := fun t ht ↦
      (posDef_quad_eq_zero_iff (hS_pos t) (v t)).mp (h t (Finset.mem_range.mpr ht))
    have htraj : ∀ t ≤ N,
        Matrix.controlTrajectory A B xi u t = rhcOptTraj G A B Q QN Ri N i xi x t := by
      intro t htN
      induction t with
      | zero => simp
      | succ t ih =>
        have ht_lt : t < N := Nat.lt_of_succ_le htN
        have iht := ih (Nat.le_of_lt ht_lt)
        have hut : u t =
            rhcStepFeedback G A B Q QN Ri (N - 1 - t) i
              (rhcOptTraj G A B Q QN Ri N i xi x t) x := by
          have := sub_eq_zero.mp (hv0 t ht_lt)
          rwa [iht] at this
        rw [Matrix.controlTrajectory_succ, iht, hut, rhcOptTraj_succ]
        simp [ht_lt, rhcStepFeedback]
    intro t ht
    have hut := sub_eq_zero.mp (hv0 t ht)
    rw [htraj t (Nat.le_of_lt ht)] at hut
    rwa [rhcOptControl_of_lt G A B Q QN Ri N i xi x ht]
  · have ht' : t < N := Finset.mem_range.mp ht
    have htraj : Matrix.controlTrajectory A B xi u t =
        Matrix.controlTrajectory A B xi (rhcOptControl G A B Q QN Ri N i xi x) t :=
      Matrix.controlTrajectory_congr fun j hj ↦ h j (lt_trans hj ht')
    rw [posDef_quad_eq_zero_iff (hS_pos t)]
    dsimp only [v]
    rw [h t ht', htraj, controlTrajectory_rhcOptControl,
      rhcOptControl_of_lt G A B Q QN Ri N i xi x ht']
    exact sub_self _

/-- Theorem 1 (eq. (5), `Consensus_RHC_one_column.tex:250-267`)
closed-loop distributed RHC feedback law `u_i(k) = u_i^*(k | k)` for agent `i` at global state
`x : V → n → ℝ`. -/
@[expose] noncomputable def rhcFeedbackLaw {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (x : V → n → ℝ) : m → ℝ :=
  rhcOptControl G A B Q QN Ri N i (x i) x 0

/-- Definitional formula for `rhcFeedbackLaw`. -/
theorem rhcFeedbackLaw_def {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (x : V → n → ℝ) :
    rhcFeedbackLaw G A B Q QN Ri N i x = rhcOptControl G A B Q QN Ri N i (x i) x 0 := rfl

/-- Coordinatewise evaluation of `rhcFeedbackLaw`. -/
@[simp, grind =]
lemma rhcFeedbackLaw_apply {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) (N : ℕ)
    (i : V) (x : V → n → ℝ) (k : m) :
    rhcFeedbackLaw G A B Q QN Ri N i x k = rhcOptControl G A B Q QN Ri N i (x i) x 0 k := rfl

/-- Explicit expansion of `rhcFeedbackLaw` for `0 < N`. -/
theorem rhcFeedbackLaw_eq_of_pos {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q QN : Matrix n n ℝ) (Ri : Matrix m m ℝ) {N : ℕ} (hN : 0 < N)
    (i : V) (x : V → n → ℝ) :
    rhcFeedbackLaw G A B Q QN Ri N i x =
      ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
        (rhcGainK A B Q QN Ri (G.outDegree i : ℝ) (N - 1) *ᵥ x i +
          rhcGainG A B Q QN Ri (G.outDegree i : ℝ) (N - 1) *ᵥ x j) := by
  rw [rhcFeedbackLaw_def, rhcOptControl_of_lt G A B Q QN Ri N i (x i) x hN,
    rhcOptTraj_zero, Nat.sub_zero]

/-- Decoupled closed-loop RHC feedback law under `Ri = d • R` where `d = (G.outDegree i : ℝ)` and
`0 < G.outDegree i`, `0 < N`. -/
theorem rhcFeedbackLaw_smul_eq {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) {i : V} (hdeg : 0 < G.outDegree i) (x : V → n → ℝ) :
    let d : ℝ := (G.outDegree i : ℝ)
    let P := Matrix.riccatiIter A B Q R QN (N - 1)
    rhcFeedbackLaw G A B Q QN (d • R) N i x =
      -(Matrix.lqrGain A B R P *ᵥ x i) -
        d⁻¹ • (((Matrix.lqrControlHessian B R P)⁻¹ * Bᵀ * rhcDelta A B Q QN R 1 (N - 1)) *ᵥ
          ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • x j) := by
  dsimp only
  have hd : (0 : ℝ) < (G.outDegree i : ℝ) := Nat.cast_pos.mpr hdeg
  rw [rhcFeedbackLaw_eq_of_pos G A B Q QN ((G.outDegree i : ℝ) • R) hN i x]
  simp_rw [smul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_adj_one_eq_outDegree]
  have hsplit2 :
      (∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) •
          (rhcGainG A B Q QN ((G.outDegree i : ℝ) • R) (G.outDegree i : ℝ) (N - 1) *ᵥ x j)) =
        rhcGainG A B Q QN ((G.outDegree i : ℝ) • R) (G.outDegree i : ℝ) (N - 1) *ᵥ
          ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) • x j := by
    simp_rw [← Matrix.mulVec_smul]
    rw [← Matrix.mulVec_sum]
  rw [hsplit2, rhcGainK_smul_eq A B hd hQ hQN hR (N - 1),
    rhcGainG_smul_eq A B hd hQ hQN hR (N - 1)]
  simp only [Matrix.smul_mulVec, Matrix.neg_mulVec, smul_neg, smul_smul, mul_inv_cancel₀ hd.ne',
    one_smul, sub_eq_add_neg]

/-- Decoupled closed-loop RHC feedback law expressed in terms of `neighborAvg G x i`. -/
theorem rhcFeedbackLaw_smul_eq_neighborAvg {V n m : Type*} [Fintype V] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (G : Digraph V) [DecidableRel G.Adj] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QN : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : R.PosDef)
    {N : ℕ} (hN : 0 < N) {i : V} (hdeg : 0 < G.outDegree i) (x : V → n → ℝ) :
    let P := Matrix.riccatiIter A B Q R QN (N - 1)
    rhcFeedbackLaw G A B Q QN ((G.outDegree i : ℝ) • R) N i x =
      -(Matrix.lqrGain A B R P *ᵥ x i) -
        ((Matrix.lqrControlHessian B R P)⁻¹ * Bᵀ * rhcDelta A B Q QN R 1 (N - 1)) *ᵥ
          neighborAvg G x i := by
  dsimp only
  rw [rhcFeedbackLaw_smul_eq G A B hQ hQN hR hN hdeg x, neighborAvg_def, Matrix.mulVec_smul]

end OptimalControl

/-! ### 5. Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

/-- Concrete `N = 1`, `d = 2` scalar benchmark witness on a 3-agent directed graph (`Fin 3`),
verifying joint satisfiability of `rhcCost_rhcOptControl_le`, `sum_adj_quad_sub_eq_neighborAvg`,
and `rhcFeedbackLaw_smul_eq`. -/
theorem exists_rhc_benchmark_witness :
    let G : Digraph (Fin 3) := ⟨fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2)⟩
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let QN : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : Fin 3 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then 0 else 1
    0 < G.outDegree 0 ∧
      G.outDegree 0 = 2 ∧
      neighborAvg G x 0 0 = 1 ∧
      rhcFeedbackLaw G A B Q QN ((G.outDegree 0 : ℝ) • R) 1 0 x 0 = 1 / 2 ∧
      rhcCost G A B Q QN ((G.outDegree 0 : ℝ) • R) 1 0 (x 0) x
          (rhcOptControl G A B Q QN ((G.outDegree 0 : ℝ) • R) 1 0 (x 0) x) ≤
        rhcCost G A B Q QN ((G.outDegree 0 : ℝ) • R) 1 0 (x 0) x (fun _ _ ↦ 0) := by
  let G : Digraph (Fin 3) := ⟨fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2)⟩
  let _ : DecidableRel G.Adj := inferInstance
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let QN : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x : Fin 3 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then 0 else 1
  have hdeg2 : G.outDegree 0 = 2 := by
    rw [Digraph.outDegree_eq_card_filter]
    decide
  have hdeg_pos : 0 < G.outDegree 0 := by omega
  have havg : neighborAvg G x 0 0 = 1 := by
    rw [neighborAvg_apply, hdeg2]
    norm_num [Fin.sum_univ_three, G, x]
  have hfb : rhcFeedbackLaw G A B Q QN ((G.outDegree 0 : ℝ) • R) 1 0 x 0 = 1 / 2 := by
    rw [rhcFeedbackLaw_smul_eq_neighborAvg G A B Matrix.PosDef.one.posSemidef
      Matrix.PosDef.one.posSemidef Matrix.PosDef.one (by omega) hdeg_pos x]
    have hP : Matrix.riccatiIter A B Q R QN (1 - 1) = 1 := rfl
    have hD : rhcDelta A B Q QN R 1 (1 - 1) = -1 := rfl
    have hHinv : (Matrix.lqrControlHessian B R (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        (2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.lqrControlHessian_def]
      ext a b
      fin_cases a; fin_cases b
      simp [B, R]
      norm_num
    have hG : Matrix.lqrGain A B R (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Matrix.lqrGain_def, hHinv]
      ext a b
      fin_cases a; fin_cases b
      simp [A, B]
    have hx0 : x 0 = 0 := by ext k; simp [x]
    rw [hP, hD, hHinv, hG, hx0]
    dsimp only [B]
    simp only [Pi.sub_apply, Pi.neg_apply, Matrix.mulVec_zero, neg_zero, Matrix.mul_neg,
      Matrix.neg_mulVec, Matrix.mul_one, Matrix.transpose_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, sub_neg_eq_add]
    rw [havg]
    norm_num
  have hle := rhcCost_rhcOptControl_le G A B Matrix.PosDef.one.posSemidef
    Matrix.PosDef.one.posSemidef (Matrix.PosDef.one.smul (by positivity : (0 : ℝ) < G.outDegree 0))
    1 0 (x 0) x (fun _ _ ↦ 0)
  exact ⟨hdeg_pos, hdeg2, havg, hfb, hle⟩

end BenchmarkWitness

end Papers.arxiv_1406_6167
