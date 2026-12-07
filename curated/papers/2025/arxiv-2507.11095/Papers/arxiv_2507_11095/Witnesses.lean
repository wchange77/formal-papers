module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Stotsky, "Performance Enhancement of the Recursive Least Squares Algorithms with Rank
Two Updates", arXiv:2507.11095 (v1), https://arxiv.org/abs/2507.11095. Original paper
copyright (c) 2025 Alexander Stotsky, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2507_11095.Defs
public import Papers.arxiv_2507_11095.ErrorModelAndLyapunov
public import Papers.arxiv_2507_11095.RankTwoUpdate
public import Papers.arxiv_2507_11095.RefinementAndDecomp

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Harmonic-Regressor Witnesses and Statement-Discrepancy Counterexamples

Provides explicit non-degenerate witnesses on the canonical `harmonicRegressor` carrier
(`q 0 = π / 2` on `Fin 1 × Fin 2`) for Sections 2–4 of Alexander Stotsky, *Performance Enhancement
of the Recursive Least Squares Algorithms with Rank Two Updates* (`arXiv:2507.11095v1`,
`Lambda_2_Arxiv1.tex`), together with compiling counterexamples
to two statement discrepancies in `arXiv:2507.11095v1`.

## Main declarations

- **Source-errata counterexamples (Section 2, `arXiv:2507.11095v1`)**:
  - `Papers.arxiv_2507_11095.erratum_eq5_middle_expression_counterexample`: counterexample on
    `harmonicRegressor` (`w = 2`, `λ = 1 / 2`, `k = 3`, `Γ₂ = diag(1, 2) ≠ I`) disproving the
    literal middle expression of Eq. (5) (line 261) where `Γ_{k-1}` is omitted before `d_k`.
  - `Papers.arxiv_2507_11095.erratum_eq7_rankOne_counterexample`: counterexample on
    `harmonicRegressor` (`w = 2`, `λ = 1 / 2`, `k = 3`, `Γ_prev = diag(1, 2)`) disproving both
    explicit evaluation and fixed-point interpretation of the literal Eq. (7) RHS (lines 294–296)
    with `[y_k - φ_kᵀ θ_k]` in place of `[y_k - φ_kᵀ θ_{k-1}]`.
- **Non-degenerate joint witnesses and sharpness examples (Sections 2–4)**:
  - `Papers.arxiv_2507_11095.lyapunov_trajectory_witness`: non-degenerate `harmonicRegressor`
    trajectory witnessing Eq. (14), `V_{k₀ + 1} < λ * V_{k₀}`, `‖θ̃₁‖_2 < √(λ V₀ / λ_min(A₃))`,
    and indefiniteness of `S⁻¹`.
  - `Papers.arxiv_2507_11095.lyapunov_indefinite_capacitance_sharpness`: sharpness witness
    showing `V_next > λ * V_prev` when `θ̃ᵀ Q S⁻¹ Qᵀ θ̃ < 0`.
  - `Papers.arxiv_2507_11095.approx_inv_rlsr2_convergence_witness`: infinite-horizon
    `harmonicRegressor` witness showing `invError → 0`, `Γ_m - A_m⁻¹ → 0`, and `θ_m → θ_*` from an
    inexact symmetric initialization `E₀ = diag(1 / 6, 1 / 6) ≠ 0`.
  - `Papers.arxiv_2507_11095.sdd_capacitance_witness`: concrete `w = 6`, `λ = 1 / 2`
    `harmonicRegressor` witness where `capacitanceMatrix` is strictly row and column diagonally
    dominant and invertible.
  - `Papers.arxiv_2507_11095.newtonSchulz_richardson_witness`: concrete `harmonicRegressor`
    witness at `‖invError G₀ A₂‖_∞ = 4 / 5` illustrating quadratic Newton–Schulz contraction to
    `16 / 25` and geometric Richardson convergence `(4 / 5) ^ (i_star + 1)` to `θ_*`.

## Source correspondence

- Eq. (5) middle expression (line 261) & `README.md#formalization-notes`:
  `erratum_eq5_middle_expression_counterexample`.
- Eq. (7) (`\label{t1}`, lines 294–296) & `README.md#formalization-notes`:
  `erratum_eq7_rankOne_counterexample`.
- Section 4.2, Eq. (14): `lyapunov_trajectory_witness`,
  `lyapunov_indefinite_capacitance_sharpness`.
- Section 1 (lines 175–180) & Section 4.2: `approx_inv_rlsr2_convergence_witness`.
- Section 3, Figure 1 & Eq. (8)–(9): `sdd_capacitance_witness`,
  `newtonSchulz_richardson_witness`.

## Formalization Notes

Disproves the two statement discrepancies in `arXiv:2507.11095v1` documented in
`README.md#formalization-notes`:
Eq. (5) middle expression (line 261) and Eq. (7) (`\label{t1}`, lines 294–296).
-/

public section

namespace Papers.arxiv_2507_11095

open scoped Matrix

section HarmonicSetup

/-- Canonical unit-frequency harmonic regressor `k ↦ [cos (π k / 2), sin (π k / 2)]`
on `Fin 1 × Fin 2`. -/
noncomputable def unitHarmonic : ℤ → Fin 1 × Fin 2 → ℝ :=
  harmonicRegressor (fun _ : Fin 1 ↦ Real.pi / 2)

/-- Definitional formula for `unitHarmonic`. -/
theorem unitHarmonic_def :
    unitHarmonic = harmonicRegressor (fun _ : Fin 1 ↦ Real.pi / 2) :=
  by rfl

private lemma unitHarmonic_apply_zero (k : ℤ) :
    unitHarmonic k ((0 : Fin 1), (0 : Fin 2)) = Real.cos (Real.pi / 2 * (k : ℝ)) :=
  harmonicRegressor_apply_zero _ k 0

private lemma unitHarmonic_apply_one (k : ℤ) :
    unitHarmonic k ((0 : Fin 1), (1 : Fin 2)) = Real.sin (Real.pi / 2 * (k : ℝ)) :=
  harmonicRegressor_apply_one _ k 0

private lemma unitHarmonic_add_two (k : ℤ) : unitHarmonic (k + 2) = -unitHarmonic k := by
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j
  · change unitHarmonic (k + 2) (0, 0) = -unitHarmonic k (0, 0)
    rw [unitHarmonic_apply_zero, unitHarmonic_apply_zero]
    have harg : Real.pi / 2 * ((k + 2 : ℤ) : ℝ) = Real.pi / 2 * (k : ℝ) + Real.pi := by
      push_cast; ring
    rw [harg, Real.cos_add_pi]
  · change unitHarmonic (k + 2) (0, 1) = -unitHarmonic k (0, 1)
    rw [unitHarmonic_apply_one, unitHarmonic_apply_one]
    have harg : Real.pi / 2 * ((k + 2 : ℤ) : ℝ) = Real.pi / 2 * (k : ℝ) + Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_add_pi]

private lemma unitHarmonic_zero :
    unitHarmonic 0 = fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 0 := by
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j
  · change unitHarmonic 0 (0, 0) = 1
    simp [unitHarmonic_apply_zero]
  · change unitHarmonic 0 (0, 1) = 0
    simp [unitHarmonic_apply_one]

private lemma unitHarmonic_one :
    unitHarmonic 1 = fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (0 : ℝ) else 1 := by
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j
  · change unitHarmonic 1 (0, 0) = 0
    simp [unitHarmonic_apply_zero]
  · change unitHarmonic 1 (0, 1) = 1
    simp [unitHarmonic_apply_one]

private lemma unitHarmonic_two :
    unitHarmonic 2 = fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (-1 : ℝ) else 0 := by
  have h := unitHarmonic_add_two 0
  rw [zero_add, unitHarmonic_zero] at h
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j <;> simp [h]

private lemma unitHarmonic_three :
    unitHarmonic 3 = fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (0 : ℝ) else -1 := by
  have h := unitHarmonic_add_two 1
  rw [show (1 + 2 : ℤ) = 3 by decide, unitHarmonic_one] at h
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j <;> simp [h]

private lemma unitHarmonic_neg_one :
    unitHarmonic (-1) = fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (0 : ℝ) else -1 := by
  have h := unitHarmonic_add_two (-1)
  rw [show (-1 + 2 : ℤ) = 1 by decide, unitHarmonic_one] at h
  have hneg := congrArg Neg.neg h
  rw [neg_neg] at hneg
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j <;> simp [← hneg]

private lemma unitHarmonic_neg_two :
    unitHarmonic (-2) = fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (-1 : ℝ) else 0 := by
  have h := unitHarmonic_add_two (-2)
  rw [show (-2 + 2 : ℤ) = 0 by decide, unitHarmonic_zero] at h
  have hneg := congrArg Neg.neg h
  rw [neg_neg] at hneg
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j <;> simp [← hneg]

private lemma unitHarmonic_neg_three :
    unitHarmonic (-3) = fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (0 : ℝ) else 1 := by
  have h := unitHarmonic_add_two (-3)
  rw [show (-3 + 2 : ℤ) = -1 by decide, unitHarmonic_neg_one] at h
  have hneg := congrArg Neg.neg h
  rw [neg_neg] at hneg
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j <;> simp [← hneg]

private lemma vecMulVec_unitHarmonic_of_even (t : ℤ) :
    Matrix.vecMulVec (unitHarmonic (2 * t)) (unitHarmonic (2 * t)) =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 0) := by
  have hc : unitHarmonic (2 * t) ((0 : Fin 1), (0 : Fin 2)) = (-1) ^ t := by
    rw [unitHarmonic_apply_zero]
    have harg : Real.pi / 2 * ((2 * t : ℤ) : ℝ) = (t : ℝ) * Real.pi := by push_cast; ring
    rw [harg, Real.cos_int_mul_pi]
  have hs : unitHarmonic (2 * t) ((0 : Fin 1), (1 : Fin 2)) = 0 := by
    rw [unitHarmonic_apply_one]
    have harg : Real.pi / 2 * ((2 * t : ℤ) : ℝ) = (t : ℝ) * Real.pi := by push_cast; ring
    rw [harg, Real.sin_int_mul_pi]
  have hsq : ((-1 : ℝ) ^ t) * ((-1 : ℝ) ^ t) = 1 := by
    rw [← mul_zpow]
    norm_num
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂
  · simp [Matrix.vecMulVec_apply, hc, hsq]
  · simp [Matrix.vecMulVec_apply, hs]
  · simp [Matrix.vecMulVec_apply, hs]
  · simp [Matrix.vecMulVec_apply, hs]

private lemma vecMulVec_unitHarmonic_of_odd (t : ℤ) :
    Matrix.vecMulVec (unitHarmonic (2 * t + 1)) (unitHarmonic (2 * t + 1)) =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (0 : ℝ) else 1) := by
  have hc : unitHarmonic (2 * t + 1) ((0 : Fin 1), (0 : Fin 2)) = 0 := by
    rw [unitHarmonic_apply_zero]
    have harg : Real.pi / 2 * ((2 * t + 1 : ℤ) : ℝ) = Real.pi / 2 + (t : ℝ) * Real.pi := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
  have hs : unitHarmonic (2 * t + 1) ((0 : Fin 1), (1 : Fin 2)) = (-1) ^ t := by
    rw [unitHarmonic_apply_one]
    have harg : Real.pi / 2 * ((2 * t + 1 : ℤ) : ℝ) = Real.pi / 2 + (t : ℝ) * Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
  have hsq : ((-1 : ℝ) ^ t) * ((-1 : ℝ) ^ t) = 1 := by
    rw [← mul_zpow]
    norm_num
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂
  · simp [Matrix.vecMulVec_apply, hc]
  · simp [Matrix.vecMulVec_apply, hc]
  · simp [Matrix.vecMulVec_apply, hc]
  · simp [Matrix.vecMulVec_apply, hs, hsq]

private lemma diag_mul_diag (a b c d : ℝ) :
    Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then a else b) *
        Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then c else d) =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then a * c else b * d) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext ⟨i, j⟩
  fin_cases i
  fin_cases j <;> simp

private lemma isUnit_diag_pair {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then a else b)) ∧
      (Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then a else b))⁻¹ =
        Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then a⁻¹ else b⁻¹) := by
  have hinv : Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then a else b) *
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then a⁻¹ else b⁻¹) = 1 := by
    rw [diag_mul_diag, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> simp
  have hinvL : Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then a⁻¹ else b⁻¹) *
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then a else b) = 1 := by
    rw [diag_mul_diag, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> simp
  exact ⟨⟨⟨_, _, hinv, hinvL⟩, rfl⟩, Matrix.inv_eq_right_inv hinv⟩

private lemma infoMatrix_w2_even (lam : ℝ) (t : ℤ) :
    infoMatrix unitHarmonic 2 lam (2 * t) =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else lam) := by
  rw [infoMatrix_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    one_smul]
  have h0 : 2 * t - (0 : ℕ) = 2 * t := by ring
  have h1 : 2 * t - (1 : ℕ) = 2 * (t - 1) + 1 := by push_cast; ring
  rw [h0, h1, vecMulVec_unitHarmonic_of_even, vecMulVec_unitHarmonic_of_odd]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> simp

private lemma infoMatrix_w2_odd (lam : ℝ) (t : ℤ) :
    infoMatrix unitHarmonic 2 lam (2 * t + 1) =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then lam else (1 : ℝ)) := by
  rw [infoMatrix_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    one_smul]
  have h0 : 2 * t + 1 - (0 : ℕ) = 2 * t + 1 := by ring
  have h1 : 2 * t + 1 - (1 : ℕ) = 2 * t := by push_cast; ring
  rw [h0, h1, vecMulVec_unitHarmonic_of_odd, vecMulVec_unitHarmonic_of_even]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> simp

private lemma infoMatrix_w2_two :
    infoMatrix unitHarmonic 2 (1 / 2) 2 =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 1 / 2) := by
  simpa using infoMatrix_w2_even (1 / 2) 1

private lemma infoMatrix_w2_three :
    infoMatrix unitHarmonic 2 (1 / 2) 3 =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 / 2 : ℝ) else 1) := by
  simpa using infoMatrix_w2_odd (1 / 2) 1

private lemma posDef_diag_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then a else b)).PosDef := by
  refine Matrix.PosDef.diagonal ?_
  rintro ⟨i, j⟩
  fin_cases i
  fin_cases j <;> simpa using ‹_›

private lemma rankTwoRegMatrix_w2_three :
    rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3 =
      Matrix.of fun (p : Fin 1 × Fin 2) (j : Fin 2) ↦
        if p.2 = 0 then 0 else if j = 0 then -1 else 1 / 2 := by
  ext ⟨i, r⟩ j
  fin_cases i
  fin_cases r <;> fin_cases j
  · simp [rankTwoRegMatrix_apply_zero, unitHarmonic_three]
  · simp [rankTwoRegMatrix_apply_one, scaledDowndateRegressor_apply, unitHarmonic_one]
  · simp [rankTwoRegMatrix_apply_zero, unitHarmonic_three]
  · simp [rankTwoRegMatrix_apply_one, scaledDowndateRegressor_apply, unitHarmonic_one]

private lemma capacitanceMatrix_w2_three :
    capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
        (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (5 / 2 : ℝ) else -1)
        else (if j = 0 then -1 else 0) := by
  have hΓ2 := (isUnit_diag_pair (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 / 2 : ℝ) ≠ 0)).2
  rw [infoMatrix_w2_two, hΓ2, rankTwoRegMatrix_w2_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.col_apply, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  norm_num

private lemma inv_capacitanceMatrix_w2_three :
    IsUnit (capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
        (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2)) ∧
      (capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
          (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2))⁻¹ =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then (0 : ℝ) else -1)
          else (if j = 0 then -1 else -5 / 2) := by
  rw [capacitanceMatrix_w2_three]
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (5 / 2 : ℝ) else -1) else (if j = 0 then -1 else 0)
  set N : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (0 : ℝ) else -1) else (if j = 0 then -1 else -5 / 2)
  have hR : M * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hL : N * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  exact ⟨⟨⟨M, N, hR, hL⟩, rfl⟩, Matrix.inv_eq_right_inv hR⟩

private lemma gain_proj_w2_three :
    rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3 *
        (capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
            (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2))⁻¹ *
          (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3)ᵀ =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (0 : ℝ) else 3 / 8) := by
  rw [inv_capacitanceMatrix_w2_three.2, rankTwoRegMatrix_w2_three]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num

private lemma one_sub_gain_w2_three :
    1 - (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹ *
        rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3 *
        (capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
            (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2))⁻¹ *
          (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3)ᵀ =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 1 / 4) := by
  have hΓ2 := (isUnit_diag_pair (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 / 2 : ℝ) ≠ 0)).2
  have hmul :
      (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹ *
          rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3 *
          (capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
              (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2))⁻¹ *
            (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3)ᵀ =
        (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹ *
          (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3 *
            (capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
                (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2))⁻¹ *
              (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3)ᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [hmul, gain_proj_w2_three, infoMatrix_w2_two, hΓ2, diag_mul_diag]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> simp; norm_num

end HarmonicSetup

/-! ### Source-errata counterexamples on the harmonic regressor -/

section ErrataCounterexamples

/-- **Counterexample to the literal middle expression of Eq. (5)** (`arXiv:2507.11095v1`,
line 261): on the genuine harmonic regressor `φ k = [cos (π k / 2), sin (π k / 2)]` with
`w = 2`, `λ = 1 / 2`, `k = 3`, `θ_* = (1, 1)`, and `y_j = φ_j ⬝ᵥ θ_*`, all standing assumptions
hold (`A₂.PosDef`, `A₃.PosDef`, `Γ₂ = A₂⁻¹ ≠ I`, `θ₂ = Γ₂ b₂ = θ_*`), the repaired update
`rlsr2ParamStep` recovers `A₃⁻¹ b₃ = θ_*`, whereas the literal middle expression omitting `Γ₂`
before `d₃` evaluates to `(1, 5 / 8) ≠ θ_*`. -/
theorem erratum_eq5_middle_expression_counterexample :
    let φ : ℤ → Fin 1 × Fin 2 → ℝ := unitHarmonic
    let θ_star : Fin 1 × Fin 2 → ℝ := fun _ ↦ 1
    let y : ℤ → ℝ := fun j ↦ φ j ⬝ᵥ θ_star
    let A₂ := infoMatrix φ 2 (1 / 2) 2
    let A₃ := infoMatrix φ 2 (1 / 2) 3
    let Γ₂ := A₂⁻¹
    let θ₂ := Γ₂ *ᵥ rhsVec φ y 2 (1 / 2) 2
    let Q₃ := rankTwoRegMatrix φ 2 (1 / 2) 3
    let S₃ := capacitanceMatrix Γ₂ Q₃ (1 / 2)
    let d₃ := rankTwoRhsUpdate φ y 2 (1 / 2) 3
    let θ₃_literal :=
      (1 / 2 : ℝ)⁻¹ • (1 - Γ₂ * Q₃ * S₃⁻¹ * Q₃ᵀ) *ᵥ ((1 / 2 : ℝ) • θ₂ + d₃)
    A₂.PosDef ∧ A₃.PosDef ∧ Γ₂ ≠ 1 ∧ IsUnit S₃ ∧ θ₂ = θ_star ∧
      rlsr2ParamStep θ₂ Γ₂ Q₃ d₃ (1 / 2) = A₃⁻¹ *ᵥ rhsVec φ y 2 (1 / 2) 3 ∧
      θ₃_literal ((0 : Fin 1), (1 : Fin 2)) = 5 / 8 ∧
      θ₃_literal ≠ rlsr2ParamStep θ₂ Γ₂ Q₃ d₃ (1 / 2) := by
  intro φ θ_star y A₂ A₃ Γ₂ θ₂ Q₃ S₃ d₃ θ₃_literal
  have hA₂_pd : A₂.PosDef := by
    rw [show A₂ = infoMatrix unitHarmonic 2 (1 / 2) 2 from rfl, infoMatrix_w2_two]
    exact posDef_diag_pair (by norm_num) (by norm_num)
  have hA₃_pd : A₃.PosDef := by
    rw [show A₃ = infoMatrix unitHarmonic 2 (1 / 2) 3 from rfl, infoMatrix_w2_three]
    exact posDef_diag_pair (by norm_num) (by norm_num)
  have hΓ₂_eq : Γ₂ = Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 2) := by
    have h2 := (isUnit_diag_pair (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 / 2 : ℝ) ≠ 0)).2
    rw [show Γ₂ = A₂⁻¹ from rfl, show A₂ = infoMatrix unitHarmonic 2 (1 / 2) 2 from rfl,
      infoMatrix_w2_two, h2]
    norm_num
  have hΓ₂_ne : Γ₂ ≠ 1 := by
    intro heq
    have h11 := congrArg (fun M : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ ↦ M (0, 1) (0, 1)) heq
    rw [hΓ₂_eq] at h11
    norm_num at h11
  have hb₂ : rhsVec φ y 2 (1 / 2) 2 = A₂ *ᵥ θ_star :=
    rhsVec_eq_infoMatrix_mulVec φ y 2 (1 / 2) 2 θ_star fun _ _ ↦ rfl
  have hθ₂ : θ₂ = θ_star := by
    dsimp only [θ₂]
    rw [hb₂, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A₂ ((Matrix.isUnit_iff_isUnit_det A₂).mp hA₂_pd.isUnit),
      Matrix.one_mulVec]
  have hrep : rlsr2ParamStep θ₂ Γ₂ Q₃ d₃ (1 / 2) = A₃⁻¹ *ᵥ rhsVec φ y 2 (1 / 2) 3 := by
    rw [show θ₂ = A₂⁻¹ *ᵥ rhsVec φ y 2 (1 / 2) 2 from rfl]
    exact rlsr2ParamStep_eq_inv_infoMatrix_mulVec φ y (by decide : 1 ≤ 2) (by norm_num) 3
      hA₂_pd.isUnit hA₃_pd.isUnit
  have hb₃ : rhsVec φ y 2 (1 / 2) 3 = A₃ *ᵥ θ_star :=
    rhsVec_eq_infoMatrix_mulVec φ y 2 (1 / 2) 3 θ_star fun _ _ ↦ rfl
  have hrep_val : rlsr2ParamStep θ₂ Γ₂ Q₃ d₃ (1 / 2) = θ_star := by
    rw [hrep, hb₃, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A₃ ((Matrix.isUnit_iff_isUnit_det A₃).mp hA₃_pd.isUnit),
      Matrix.one_mulVec]
  have hd₃ : d₃ = fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (0 : ℝ) else 3 / 4 := by
    ext ⟨i, j⟩
    fin_cases i
    fin_cases j
    · simp [d₃, rankTwoRhsUpdate_apply, y, φ, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        unitHarmonic_three, unitHarmonic_one]
    · simp [d₃, rankTwoRhsUpdate_apply, y, φ, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        unitHarmonic_three, unitHarmonic_one, θ_star]
      norm_num
  have hlit_val : θ₃_literal (0, 1) = 5 / 8 := by
    dsimp only [θ₃_literal]
    rw [show 1 - Γ₂ * Q₃ * S₃⁻¹ * Q₃ᵀ =
        1 - (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹ * rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3 *
          (capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
              (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2))⁻¹ *
            (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3)ᵀ from rfl,
      one_sub_gain_w2_three, hθ₂, hd₃]
    simp [Matrix.mulVec_diagonal, θ_star]
    norm_num
  have hne : θ₃_literal ≠ rlsr2ParamStep θ₂ Γ₂ Q₃ d₃ (1 / 2) := by
    intro heq
    have h01 := congrFun heq (0, 1)
    rw [hlit_val, hrep_val] at h01
    norm_num at h01
  exact ⟨hA₂_pd, hA₃_pd, hΓ₂_ne, inv_capacitanceMatrix_w2_three.1, hθ₂, hrep, hlit_val, hne⟩

/-- **Counterexample to the literal Eq. (7) RHS** (`\label{t1}`, `arXiv:2507.11095v1`,
lines 294–296): on `φ = unitHarmonic`, `λ = 1 / 2`, `Γ_prev = A₂⁻¹ = diag(1, 2)`, `φ₃ = φ 3`,
`y₃ = -1`, `θ_prev = 0`, the repaired rank-one RLS step `θ_rep = rlsr1ParamStep` equals `(0, 4 / 5)`
(solving the rank-one normal equation), whereas evaluating the literal Eq. (7) RHS at `θ_rep`
yields `(0, 4 / 25) ≠ (0, 4 / 5)`, and any fixed point `θ_cand` of the literal Eq. (7) equation
must equal `(0, 4 / 9) ≠ θ_rep`. -/
theorem erratum_eq7_rankOne_counterexample :
    let φ : ℤ → Fin 1 × Fin 2 → ℝ := unitHarmonic
    let A₂ := infoMatrix φ 2 (1 / 2) 2
    let Γ_prev := A₂⁻¹
    let φ₃ := φ 3
    let y₃ : ℝ := -1
    let θ_prev : Fin 1 × Fin 2 → ℝ := 0
    let θ_rep := rlsr1ParamStep θ_prev Γ_prev φ₃ y₃ (1 / 2)
    let θ_lit_eval :=
      θ_prev + (((1 / 2 : ℝ) + φ₃ ⬝ᵥ (Γ_prev *ᵥ φ₃))⁻¹ * (y₃ - φ₃ ⬝ᵥ θ_rep)) • (Γ_prev *ᵥ φ₃)
    Γ_prev.PosDef ∧ 0 < (1 / 2 : ℝ) + φ₃ ⬝ᵥ (Γ_prev *ᵥ φ₃) ∧
      θ_rep (0, 0) = 0 ∧ θ_rep (0, 1) = 4 / 5 ∧
      ((1 / 2 : ℝ) • A₂ + Matrix.vecMulVec φ₃ φ₃) *ᵥ θ_rep =
        (1 / 2 : ℝ) • (A₂ *ᵥ θ_prev) + y₃ • φ₃ ∧
      θ_lit_eval (0, 1) = 4 / 25 ∧ θ_lit_eval ≠ θ_rep ∧
      ∀ θ_cand : Fin 1 × Fin 2 → ℝ,
        θ_cand = θ_prev +
            (((1 / 2 : ℝ) + φ₃ ⬝ᵥ (Γ_prev *ᵥ φ₃))⁻¹ * (y₃ - φ₃ ⬝ᵥ θ_cand)) • (Γ_prev *ᵥ φ₃) →
          θ_cand (0, 1) = 4 / 9 ∧ θ_cand ≠ θ_rep := by
  intro φ A₂ Γ_prev φ₃ y₃ θ_prev θ_rep θ_lit_eval
  have hA₂_pd : A₂.PosDef := by
    rw [show A₂ = infoMatrix unitHarmonic 2 (1 / 2) 2 from rfl, infoMatrix_w2_two]
    exact posDef_diag_pair (by norm_num) (by norm_num)
  have hΓ_pd : Γ_prev.PosDef := hA₂_pd.inv
  have hΓ_eq : Γ_prev =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 2) := by
    have h2 := (isUnit_diag_pair (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (1 / 2 : ℝ) ≠ 0)).2
    rw [show Γ_prev = A₂⁻¹ from rfl, show A₂ = infoMatrix unitHarmonic 2 (1 / 2) 2 from rfl,
      infoMatrix_w2_two, h2]
    norm_num
  have hΓφ₃ : Γ_prev *ᵥ φ₃ = fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (0 : ℝ) else -2 := by
    ext ⟨i, j⟩
    fin_cases i
    fin_cases j <;> simp [hΓ_eq, Matrix.mulVec_diagonal, φ₃, φ, unitHarmonic_three]
  have hden : (1 / 2 : ℝ) + φ₃ ⬝ᵥ (Γ_prev *ᵥ φ₃) = 5 / 2 := by
    rw [hΓφ₃]
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, φ₃, φ, unitHarmonic_three]
    norm_num
  have hθ_rep0 : θ_rep (0, 0) = 0 := by
    dsimp only [θ_rep]
    rw [rlsr1ParamStep_def, hden, hΓφ₃]
    simp [θ_prev]
  have hθ_rep1 : θ_rep (0, 1) = 4 / 5 := by
    dsimp only [θ_rep]
    rw [rlsr1ParamStep_def, hden, hΓφ₃]
    simp [θ_prev, y₃, φ₃, φ, unitHarmonic_three]
    norm_num
  have hnorm_eq : ((1 / 2 : ℝ) • A₂ + Matrix.vecMulVec φ₃ φ₃) *ᵥ θ_rep =
      (1 / 2 : ℝ) • (A₂ *ᵥ θ_prev) + y₃ • φ₃ := by
    rw [show A₂ = infoMatrix unitHarmonic 2 (1 / 2) 2 from rfl, infoMatrix_w2_two,
      Matrix.add_mulVec, Matrix.smul_mulVec]
    ext ⟨i, j⟩
    fin_cases i
    fin_cases j
    · simp [Matrix.vecMulVec_apply, Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type,
        Fin.sum_univ_two, φ₃, φ, unitHarmonic_three, θ_prev, y₃, hθ_rep0]
    · simp [Matrix.vecMulVec_apply, Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type,
        Fin.sum_univ_two, φ₃, φ, unitHarmonic_three, θ_prev, y₃, hθ_rep1]
      norm_num
  have hlit_val : θ_lit_eval (0, 1) = 4 / 25 := by
    dsimp only [θ_lit_eval]
    rw [hden, hΓφ₃]
    simp [θ_prev, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, φ₃, φ, unitHarmonic_three,
      hθ_rep1, y₃]
    norm_num
  have hne : θ_lit_eval ≠ θ_rep := by
    intro heq
    have h01 := congrFun heq (0, 1)
    rw [hlit_val, hθ_rep1] at h01
    norm_num at h01
  refine ⟨hΓ_pd, by rw [hden]; norm_num, hθ_rep0, hθ_rep1, hnorm_eq, hlit_val, hne, ?_⟩
  intro θ_cand hcand
  have h01 := congrFun hcand (0, 1)
  rw [hden, hΓφ₃] at h01
  simp [θ_prev, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, φ₃, φ, unitHarmonic_three,
    y₃] at h01
  have hcand_val : θ_cand (0, 1) = 4 / 9 := by linarith
  refine ⟨hcand_val, fun heq ↦ ?_⟩
  have heq01 := congrFun heq (0, 1)
  rw [hcand_val, hθ_rep1] at heq01
  norm_num at heq01

end ErrataCounterexamples

/-! ### Non-degenerate joint witnesses across Sections 2–4 -/

section JointWitnesses

open scoped Matrix.Norms.L2Operator in
/-- **Joint non-degenerate Lyapunov witness (Section 4, Eqs. (11)–(14))**:
on `φ = unitHarmonic` with `k₀ = 2`, `w = 2`, `λ = 1 / 2`, `θ_* = (3, -2)`, `θ₀ = (0, 0)`, and
`Γ₀ = A₂⁻¹`, `θ̃₀ = (-3, 2) ≠ 0`, `V₀ = 11 > 0`, `θ̃₀ᵀ Q₃ S₀⁻¹ Q₃ᵀ θ̃₀ = 3 / 2 > 0`,
`V₁ = 19 / 4 < λ * V₀ = 11 / 2`, `λ_min(A₃) = 1 / 2`,
`‖θ̃₁‖₂ = √(37 / 4) < √(λ * V₀ / λ_min(A₃))`, and `S₀⁻¹` is indefinite. -/
theorem lyapunov_trajectory_witness :
    let φ : ℤ → Fin 1 × Fin 2 → ℝ := unitHarmonic
    let θ_star : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then (3 : ℝ) else -2
    let y : ℤ → ℝ := fun j ↦ φ j ⬝ᵥ θ_star
    let A₂ := infoMatrix φ 2 (1 / 2) 2
    let A₃ := infoMatrix φ 2 (1 / 2) 3
    let Γ₀ := A₂⁻¹
    let θ₀ : Fin 1 × Fin 2 → ℝ := 0
    let Q₃ := rankTwoRegMatrix φ 2 (1 / 2) 3
    let S₀ := capacitanceMatrix Γ₀ Q₃ (1 / 2)
    let θ₁ := rlsr2ParamStep θ₀ Γ₀ Q₃ (rankTwoRhsUpdate φ y 2 (1 / 2) 3) (1 / 2)
    A₂.PosDef ∧ A₃.PosDef ∧ IsUnit S₀ ∧ invError Γ₀ A₂ = 0 ∧
      paramError θ₀ θ_star ≠ 0 ∧ lyapunovFn A₂ (paramError θ₀ θ_star) = 11 ∧
      0 < paramError θ₀ θ_star ⬝ᵥ ((Q₃ * S₀⁻¹ * Q₃ᵀ) *ᵥ paramError θ₀ θ_star) ∧
      lyapunovFn A₃ (paramError θ₁ θ_star) = 19 / 4 ∧
      lyapunovFn A₃ (paramError θ₁ θ_star) < (1 / 2 : ℝ) * lyapunovFn A₂ (paramError θ₀ θ_star) ∧
      (isHermitian_infoMatrix φ 2 (1 / 2) 3).minEigenvalue = 1 / 2 ∧
      ‖WithLp.toLp 2 (paramError θ₁ θ_star)‖ = Real.sqrt (37 / 4) ∧
      ‖WithLp.toLp 2 (paramError θ₁ θ_star)‖ <
        Real.sqrt (((1 / 2 : ℝ) * lyapunovFn A₂ (paramError θ₀ θ_star)) /
          (isHermitian_infoMatrix φ 2 (1 / 2) 3).minEigenvalue) ∧
      ∃ u v : Fin 2 → ℝ, 0 < u ⬝ᵥ (S₀⁻¹ *ᵥ u) ∧ v ⬝ᵥ (S₀⁻¹ *ᵥ v) < 0 := by
  intro φ θ_star y A₂ A₃ Γ₀ θ₀ Q₃ S₀ θ₁
  have hA₂_pd : A₂.PosDef := by
    rw [show A₂ = infoMatrix unitHarmonic 2 (1 / 2) 2 from rfl, infoMatrix_w2_two]
    exact posDef_diag_pair (by norm_num) (by norm_num)
  have hA₃_pd : A₃.PosDef := by
    rw [show A₃ = infoMatrix unitHarmonic 2 (1 / 2) 3 from rfl, infoMatrix_w2_three]
    exact posDef_diag_pair (by norm_num) (by norm_num)
  have hE₀ : invError Γ₀ A₂ = 0 := invError_inv_self hA₂_pd.isUnit
  have herr₀_ne : paramError θ₀ θ_star ≠ 0 := by
    intro h0
    have h00 := congrFun h0 (0, 0)
    simp [paramError_def, θ₀, θ_star] at h00
  have hV₀ : lyapunovFn A₂ (paramError θ₀ θ_star) = 11 := by
    rw [lyapunovFn_def, paramError_def, show A₂ = infoMatrix unitHarmonic 2 (1 / 2) 2 from rfl,
      infoMatrix_w2_two]
    simp [θ₀, θ_star, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hq₀ : paramError θ₀ θ_star ⬝ᵥ ((Q₃ * S₀⁻¹ * Q₃ᵀ) *ᵥ paramError θ₀ θ_star) = 3 / 2 := by
    rw [show Q₃ * S₀⁻¹ * Q₃ᵀ = rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3 *
        (capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
            (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2))⁻¹ *
          (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3)ᵀ from rfl,
      gain_proj_w2_three, paramError_def]
    simp [θ₀, θ_star, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hθ₁_err : paramError θ₁ θ_star =
      fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (-3 : ℝ) else 1 / 2 := by
    have hrec := paramError_rlsr2ParamStep_rankTwo φ y 2 (by norm_num : (0 : ℝ) < 1 / 2) 3
      θ₀ θ_star Γ₀ inv_capacitanceMatrix_w2_three.1 rfl rfl
    rw [show θ₁ = rlsr2ParamStep θ₀ Γ₀ Q₃ (rankTwoRhsUpdate φ y 2 (1 / 2) 3) (1 / 2) from rfl]
    rw [hrec]
    rw [show 1 - Γ₀ * Q₃ * S₀⁻¹ * Q₃ᵀ =
        1 - (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹ * rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3 *
          (capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
              (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2))⁻¹ *
            (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3)ᵀ from rfl,
      one_sub_gain_w2_three, paramError_def]
    ext ⟨i, j⟩
    fin_cases i
    fin_cases j <;> simp [θ₀, θ_star, Matrix.mulVec_diagonal]; norm_num
  have hV₁ : lyapunovFn A₃ (paramError θ₁ θ_star) = 19 / 4 := by
    rw [lyapunovFn_def, hθ₁_err, show A₃ = infoMatrix unitHarmonic 2 (1 / 2) 3 from rfl,
      infoMatrix_w2_three]
    simp [Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hmin : (isHermitian_infoMatrix φ 2 (1 / 2) 3).minEigenvalue = 1 / 2 := by
    set hH := isHermitian_infoMatrix φ 2 (1 / 2) 3
    have hlow : 1 / 2 ≤ hH.minEigenvalue := by
      have hv := hH.mulVec_eigenvectorBasis
      obtain ⟨idx, heig⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
      set x := (hH.eigenvectorBasis idx).ofLp
      have hx_norm : x ⬝ᵥ x = 1 := by
        have h1 := hH.eigenvectorBasis.norm_eq_one idx
        have hsq : ‖hH.eigenvectorBasis idx‖ ^ 2 = x ⬝ᵥ x := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, x, Real.norm_eq_abs, sq]
        rw [h1, one_pow] at hsq
        exact hsq.symm
      have hx_eig : A₃ *ᵥ x = hH.minEigenvalue • x := by
        rw [← heig]
        simpa [x, A₃] using hv idx
      have hquad : (1 / 2 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A₃ *ᵥ x) := by
        rw [show A₃ = infoMatrix unitHarmonic 2 (1 / 2) 3 from rfl, infoMatrix_w2_three]
        simp [Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
        nlinarith [mul_self_nonneg (x (0, 0)), mul_self_nonneg (x (0, 1))]
      rw [hx_eig, dotProduct_smul, hx_norm, smul_eq_mul, mul_one, mul_one] at hquad
      exact hquad
    have hup : hH.minEigenvalue ≤ 1 / 2 := by
      set e0 : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then 1 else 0
      have hray := hH.minEigenvalue_mul_dotProduct_le e0
      have hA3_e0 : e0 ⬝ᵥ (infoMatrix φ 2 (1 / 2) 3 *ᵥ e0) = 1 / 2 := by
        rw [show infoMatrix φ 2 (1 / 2) 3 = infoMatrix unitHarmonic 2 (1 / 2) 3 from rfl,
          infoMatrix_w2_three]
        simp [e0, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type]
      have he0_norm : e0 ⬝ᵥ e0 = 1 := by
        simp [e0, dotProduct, Fintype.sum_prod_type]
      rw [hA3_e0, he0_norm, mul_one] at hray
      exact hray
    exact le_antisymm hup hlow
  have hnorm1 : ‖WithLp.toLp 2 (paramError θ₁ θ_star)‖ = Real.sqrt (37 / 4) := by
    rw [PiLp.norm_eq_of_L2, hθ₁_err]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hnorm_lt : ‖WithLp.toLp 2 (paramError θ₁ θ_star)‖ <
      Real.sqrt (((1 / 2 : ℝ) * lyapunovFn A₂ (paramError θ₀ θ_star)) /
        (isHermitian_infoMatrix φ 2 (1 / 2) 3).minEigenvalue) := by
    rw [hnorm1, hV₀, hmin]
    apply Real.sqrt_lt_sqrt (by norm_num)
    norm_num
  have hindef : ∃ u v : Fin 2 → ℝ, 0 < u ⬝ᵥ (S₀⁻¹ *ᵥ u) ∧ v ⬝ᵥ (S₀⁻¹ *ᵥ v) < 0 := by
    refine ⟨(fun i ↦ if i = 0 then 1 else -1 / 2), (fun i ↦ if i = 0 then 0 else 1), ?_, ?_⟩
    · rw [show S₀⁻¹ = (capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
          (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2))⁻¹ from rfl,
        inv_capacitanceMatrix_w2_three.2]
      simp [Matrix.mulVec_apply_eq_sum, dotProduct, Fin.sum_univ_two]
      norm_num
    · rw [show S₀⁻¹ = (capacitanceMatrix (infoMatrix unitHarmonic 2 (1 / 2) 2)⁻¹
          (rankTwoRegMatrix unitHarmonic 2 (1 / 2) 3) (1 / 2))⁻¹ from rfl,
        inv_capacitanceMatrix_w2_three.2]
      simp [Matrix.mulVec_apply_eq_sum, dotProduct, Fin.sum_univ_two]
      norm_num
  exact ⟨hA₂_pd, hA₃_pd, inv_capacitanceMatrix_w2_three.1, hE₀, herr₀_ne, hV₀,
    by rw [hq₀]; norm_num, hV₁, by rw [hV₁, hV₀]; norm_num, hmin, hnorm1, hnorm_lt, hindef⟩

/-- **Sharpness of the nonnegative capacitance proviso in Eq. (14)** (`\label{vk1}`, line 386):
with `Γ = diag(1 / 2, 1 / 2)`, `A_prev = diag(2, 2)`, `Q = 1`, `λ = 1`, and `θ_err = (0, 1)`,
`invError Γ A_prev = 0` and `S = diag(3 / 2, -1 / 2)` is invertible, yet
`θ_err ⬝ᵥ (Q * S⁻¹ * Qᵀ *ᵥ θ_err) = -2 < 0` and `V_next = 4 > 2 = λ * V_prev`. -/
theorem lyapunov_indefinite_capacitance_sharpness :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ 1 / 2)
    let A_prev : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun _ ↦ 2)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A_next : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • A_prev + Q * rankTwoSignMatrix * Qᵀ
    let S := capacitanceMatrix Γ Q 1
    let θ_err : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let θ_next := (1 - Γ * Q * S⁻¹ * Qᵀ) *ᵥ θ_err
    invError Γ A_prev = 0 ∧ IsUnit S ∧
      θ_err ⬝ᵥ ((Q * S⁻¹ * Qᵀ) *ᵥ θ_err) = -2 ∧
      lyapunovFn A_prev θ_err = 2 ∧ lyapunovFn A_next θ_next = 4 ∧
      (1 : ℝ) * lyapunovFn A_prev θ_err < lyapunovFn A_next θ_next := by
  intro Γ A_prev Q A_next S θ_err θ_next
  have hE : invError Γ A_prev = 0 := by
    rw [invError_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Γ, A_prev, Matrix.diagonal_mul_diagonal]
  have hS_eq : S = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (3 / 2 : ℝ) else -1 / 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, capacitanceMatrix_def, Γ, Q, rankTwoSignMatrix_apply] <;> norm_num
  have hS_inv : IsUnit S ∧
      S⁻¹ = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℝ) else -2) := by
    rw [hS_eq]
    set D : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (3 / 2 : ℝ) else -1 / 2)
    set E : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℝ) else -2)
    have hDE : D * E = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, E, Matrix.mul_apply]
    have hED : E * D = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, E, Matrix.mul_apply]; norm_num
    exact ⟨⟨⟨D, E, hDE, hED⟩, rfl⟩, Matrix.inv_eq_right_inv hDE⟩
  have hq : θ_err ⬝ᵥ ((Q * S⁻¹ * Qᵀ) *ᵥ θ_err) = -2 := by
    rw [hS_inv.2]
    simp [Q, θ_err, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  have hVprev : lyapunovFn A_prev θ_err = 2 := by
    rw [lyapunovFn_def]
    simp [A_prev, θ_err, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  have hAp_symm : A_prev.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [A_prev]
  have hdiff := lyapunovFn_step_sub Γ A_prev A_next Q θ_err 1 hAp_symm hE hS_inv.1 rfl
  rw [hq, hVprev] at hdiff
  have hVnext : lyapunovFn A_next θ_next = 4 := by
    dsimp only [θ_next]
    linarith
  exact ⟨hE, hS_inv.1, hq, hVprev, hVnext, by linarith⟩

open scoped Matrix.Norms.L2Operator in
/-- **Infinite-horizon approximate-inverse RLSR2 convergence witness** (lines 175–180, Section 4.2):
on `φ = unitHarmonic` (`k₀ = 2`, `w = 2`, `λ = 1 / 2`, `c = 1 / 2`, `θ_* = (3, -2)`), starting
from the inexact symmetric inverse `Γ₀ = diag(5 / 6, 5 / 3)`
(`invError Γ₀ A₂ = diag(1 / 6, 1 / 6) ≠ 0`, `‖Γ₀⁻¹ - A₂‖₂ = 1 / 5 < 1 / 2`), the standard RLSR2
trajectory satisfies `invError (Γ m) A_{2+m} → 0`, `Γ m - A_{2+m}⁻¹ → 0`, and `θ m → θ_*` as
`m → ∞`. -/
theorem approx_inv_rlsr2_convergence_witness :
    let φ : ℤ → Fin 1 × Fin 2 → ℝ := unitHarmonic
    let θ_star : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then (3 : ℝ) else -2
    let y : ℤ → ℝ := fun j ↦ φ j ⬝ᵥ θ_star
    let Γ₀ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
      Matrix.diagonal (fun p ↦ if p.2 = 0 then (5 / 6 : ℝ) else 5 / 3)
    let Γ : ℕ → Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
      Nat.rec Γ₀ fun j G ↦ rlsr2GainStep G (rankTwoRegMatrix φ 2 (1 / 2) (2 + (j + 1 : ℕ))) (1 / 2)
    let θ : ℕ → Fin 1 × Fin 2 → ℝ :=
      Nat.rec 0 fun j th ↦
        rlsr2ParamStep th (Γ j) (rankTwoRegMatrix φ 2 (1 / 2) (2 + (j + 1 : ℕ)))
          (rankTwoRhsUpdate φ y 2 (1 / 2) (2 + (j + 1 : ℕ))) (1 / 2)
    Γ₀.IsHermitian ∧ IsUnit Γ₀ ∧ invError Γ₀ (infoMatrix φ 2 (1 / 2) 2) ≠ 0 ∧
      ‖Γ₀⁻¹ - infoMatrix φ 2 (1 / 2) 2‖ = 1 / 5 ∧
      Filter.Tendsto (fun m : ℕ ↦ invError (Γ m) (infoMatrix φ 2 (1 / 2) (2 + (m : ℤ))))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun m : ℕ ↦ Γ m - (infoMatrix φ 2 (1 / 2) (2 + (m : ℤ)))⁻¹)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto θ Filter.atTop (nhds θ_star) := by
  intro φ θ_star y Γ₀ Γ θ
  have hΓ₀_symm : Γ₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Γ₀]
  have hΓ₀_unit :=
    isUnit_diag_pair (by norm_num : (5 / 6 : ℝ) ≠ 0) (by norm_num : (5 / 3 : ℝ) ≠ 0)
  have hE₀_ne : invError Γ₀ (infoMatrix φ 2 (1 / 2) 2) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 (0, 0)) (0, 0)
    rw [invError_def, show infoMatrix φ 2 (1 / 2) 2 = infoMatrix unitHarmonic 2 (1 / 2) 2 from rfl,
      infoMatrix_w2_two] at h00
    simp [Γ₀, Matrix.diagonal_mul_diagonal] at h00
    norm_num at h00
  have hdiff_eq : Γ₀⁻¹ - infoMatrix φ 2 (1 / 2) 2 =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 / 5 : ℝ) else 1 / 10) := by
    rw [hΓ₀_unit.2, show infoMatrix φ 2 (1 / 2) 2 = infoMatrix unitHarmonic 2 (1 / 2) 2 from rfl,
      infoMatrix_w2_two]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> simp <;> norm_num
  have hnorm_diff : ‖Γ₀⁻¹ - infoMatrix φ 2 (1 / 2) 2‖ = 1 / 5 := by
    rw [hdiff_eq, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun p ↦ ?_) ?_
    · rcases p with ⟨i, j⟩
      fin_cases i
      fin_cases j <;> simp
      norm_num
    · have h0 := norm_le_pi_norm
        (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (1 / 5 : ℝ) else 1 / 10) (0, 0)
      simpa using h0
  have hcoercive : ∀ m : ℕ, ∀ x : Fin 1 × Fin 2 → ℝ,
      (1 / 2 : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (infoMatrix φ 2 (1 / 2) (2 + (m : ℤ)) *ᵥ x) := by
    intro m x
    rcases Int.even_or_odd (2 + (m : ℤ)) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h2t : 2 + (m : ℤ) = 2 * t := by omega
      rw [show infoMatrix φ 2 (1 / 2) (2 + (m : ℤ)) =
          infoMatrix unitHarmonic 2 (1 / 2) (2 * t) by rw [h2t],
        infoMatrix_w2_even]
      simp [Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      nlinarith [mul_self_nonneg (x (0, 0)), mul_self_nonneg (x (0, 1))]
    · rw [show infoMatrix φ 2 (1 / 2) (2 + (m : ℤ)) =
          infoMatrix unitHarmonic 2 (1 / 2) (2 * t + 1) by rw [ht],
        infoMatrix_w2_odd]
      simp [Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      nlinarith [mul_self_nonneg (x (0, 0)), mul_self_nonneg (x (0, 1))]
  have hconv := tendsto_rlsr2_infoMatrix_of_approx_inv φ y (by decide : 1 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    2 θ_star Γ θ hcoercive (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
    hΓ₀_symm hΓ₀_unit.1 (by
      change ‖Γ₀⁻¹ - infoMatrix φ 2 (1 / 2) 2‖ < 1 / 2
      rw [hnorm_diff]
      norm_num)
  exact ⟨hΓ₀_symm, hΓ₀_unit.1, hE₀_ne, hnorm_diff, hconv.1, hconv.2.1, hconv.2.2⟩

/-- **Strict diagonal dominance of the `2 × 2` capacitance matrix** (Section 3, line 330):
on `φ = unitHarmonic` with `w = 6`, `λ = 1 / 2`, and `k = 3`, `A₂ = diag(21 / 16, 21 / 32)` and
the capacitance matrix `S = ![![85 / 42, -4 / 21], ![-4 / 21, -10 / 21]]` is strictly row and
column diagonally dominant (and invertible). -/
theorem sdd_capacitance_witness :
    let φ : ℤ → Fin 1 × Fin 2 → ℝ := unitHarmonic
    let Γ := (infoMatrix φ 6 (1 / 2) 2)⁻¹
    let Q := rankTwoRegMatrix φ 6 (1 / 2) 3
    let S := capacitanceMatrix Γ Q (1 / 2)
    S.IsStrictlyRowDiagDominant ∧ S.IsStrictlyColDiagDominant ∧ IsUnit S := by
  intro φ Γ Q S
  have hA : infoMatrix φ 6 (1 / 2) 2 =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (21 / 16 : ℝ) else 21 / 32) := by
    rw [show infoMatrix φ 6 (1 / 2) 2 = infoMatrix unitHarmonic 6 (1 / 2) 2 from rfl,
      infoMatrix_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hm0 : (2 - (0 : ℕ) : ℤ) = 2 * 1 := by norm_num
    have hm1 : (2 - (1 : ℕ) : ℤ) = 2 * 0 + 1 := by norm_num
    have hm2 : (2 - (2 : ℕ) : ℤ) = 2 * 0 := by norm_num
    have hm3 : (2 - (3 : ℕ) : ℤ) = 2 * (-1) + 1 := by norm_num
    have hm4 : (2 - (4 : ℕ) : ℤ) = 2 * (-1) := by norm_num
    have hm5 : (2 - (5 : ℕ) : ℤ) = 2 * (-2) + 1 := by norm_num
    rw [hm0, hm1, hm2, hm3, hm4, hm5, vecMulVec_unitHarmonic_of_even, vecMulVec_unitHarmonic_of_odd,
      vecMulVec_unitHarmonic_of_even, vecMulVec_unitHarmonic_of_odd,
      vecMulVec_unitHarmonic_of_even, vecMulVec_unitHarmonic_of_odd]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> simp <;> norm_num
  have hΓ_eq : Γ =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (16 / 21 : ℝ) else 32 / 21) := by
    have h2 :=
      (isUnit_diag_pair (by norm_num : (21 / 16 : ℝ) ≠ 0) (by norm_num : (21 / 32 : ℝ) ≠ 0)).2
    rw [show Γ = (infoMatrix φ 6 (1 / 2) 2)⁻¹ from rfl, hA, h2]
    norm_num
  have hQ_eq : Q = Matrix.of fun (p : Fin 1 × Fin 2) (j : Fin 2) ↦
      if p.2 = 0 then 0 else if j = 0 then -1 else 1 / 8 := by
    have hsqrt : Real.sqrt ((2 : ℝ) ^ 6) = 8 := by
      rw [show (2 : ℝ) ^ 6 = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ext ⟨i, r⟩ j
    fin_cases i
    fin_cases r <;> fin_cases j
    · simp [Q, rankTwoRegMatrix_apply_zero, φ, unitHarmonic_three]
    · simp [Q, rankTwoRegMatrix_apply_one, scaledDowndateRegressor_apply, φ,
        unitHarmonic_neg_three, hsqrt]
    · simp [Q, rankTwoRegMatrix_apply_zero, φ, unitHarmonic_three]
    · simp [Q, rankTwoRegMatrix_apply_one, scaledDowndateRegressor_apply, φ,
        unitHarmonic_neg_three, hsqrt]
  have h01 : |Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 1)| < |(1 / 2 : ℝ) + Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 0)| := by
    rw [hΓ_eq, hQ_eq]
    simp [Matrix.col_apply, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    norm_num
  have h10 : |Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 0)| < |-(1 / 2 : ℝ) + Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 1)| := by
    rw [hΓ_eq, hQ_eq]
    simp [Matrix.col_apply, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    norm_num
  have h02 : |Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 0)| < |(1 / 2 : ℝ) + Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 0)| := by
    rw [hΓ_eq, hQ_eq]
    simp [Matrix.col_apply, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    norm_num
  have h12 : |Q.col 0 ⬝ᵥ (Γ *ᵥ Q.col 1)| < |-(1 / 2 : ℝ) + Q.col 1 ⬝ᵥ (Γ *ᵥ Q.col 1)| := by
    rw [hΓ_eq, hQ_eq]
    simp [Matrix.col_apply, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    norm_num
  exact isStrictlyDiagDominant_capacitanceMatrix_of_lt Γ Q (1 / 2) h01 h02 h10 h12

open scoped Matrix.Norms.Operator in
/-- **Newton–Schulz & Richardson `0.8` threshold witness** (Section 3, Figure 1, lines 339–340):
on `φ = unitHarmonic` with `A₂ = diag(1, 1 / 2)`, `θ_* = (3, -2)`, `b₂ = A₂ *ᵥ θ_*`, and
`G₀ = diag(1 / 5, 18 / 5)`, `invError G₀ A₂ = diag(4 / 5, -4 / 5)` has `ℓ_∞` operator norm `4 / 5`,
one Newton–Schulz step squares the inversion error norm to `16 / 25`, and `richardsonPartialSum`
converges to `θ_*` at rate `(4 / 5) ^ (i_star + 1)`. -/
theorem newtonSchulz_richardson_witness :
    let φ : ℤ → Fin 1 × Fin 2 → ℝ := unitHarmonic
    let θ_star : Fin 1 × Fin 2 → ℝ := fun p ↦ if p.2 = 0 then (3 : ℝ) else -2
    let y : ℤ → ℝ := fun j ↦ φ j ⬝ᵥ θ_star
    let A₂ := infoMatrix φ 2 (1 / 2) 2
    let b₂ := rhsVec φ y 2 (1 / 2) 2
    let G₀ : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
      Matrix.diagonal (fun p ↦ if p.2 = 0 then (1 / 5 : ℝ) else 18 / 5)
    let θ₀ : Fin 1 × Fin 2 → ℝ := 0
    ‖invError G₀ A₂‖ = 4 / 5 ∧
      ‖invError (newtonSchulzStep G₀ A₂) A₂‖ = 16 / 25 ∧
      (∀ i_star : ℕ, ‖richardsonPartialSum G₀ A₂ b₂ θ₀ i_star - θ_star‖ ≤
        (4 / 5 : ℝ) ^ (i_star + 1) * ‖θ₀ - θ_star‖) ∧
      Filter.Tendsto (richardsonPartialSum G₀ A₂ b₂ θ₀) Filter.atTop (nhds θ_star) := by
  intro φ θ_star y A₂ b₂ G₀ θ₀
  have hE₀ : invError G₀ A₂ =
      Matrix.diagonal (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (4 / 5 : ℝ) else -4 / 5) := by
    rw [invError_def, show A₂ = infoMatrix unitHarmonic 2 (1 / 2) 2 from rfl, infoMatrix_w2_two]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁; fin_cases i₂; fin_cases j₁ <;> fin_cases j₂ <;> simp [G₀] <;> norm_num
  have hnorm₀ : ‖invError G₀ A₂‖ = 4 / 5 := by
    rw [hE₀, Matrix.linfty_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun p ↦ ?_) ?_
    · rcases p with ⟨i, j⟩
      fin_cases i
      fin_cases j <;> simp
    · have h0 := norm_le_pi_norm
        (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then (4 / 5 : ℝ) else -4 / 5) (0, 0)
      simpa using h0
  have hE₁ : invError (newtonSchulzStep G₀ A₂) A₂ =
      Matrix.diagonal (fun _ : Fin 1 × Fin 2 ↦ (16 / 25 : ℝ)) := by
    rw [invError_newtonSchulzStep, hE₀, sq, diag_mul_diag]
    congr 1
    ext ⟨i, j⟩
    fin_cases i
    fin_cases j <;> simp <;> norm_num
  have hnorm₁ : ‖invError (newtonSchulzStep G₀ A₂) A₂‖ = 16 / 25 := by
    rw [hE₁, Matrix.linfty_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun _ ↦ by norm_num) ?_
    simp
  have hrich := linfty_opNorm_richardsonPartialSum_sub_le_four_fifths G₀ A₂ b₂ θ₀
    (by rw [hnorm₀])
  have hb₂ : b₂ = A₂ *ᵥ θ_star := rhsVec_eq_infoMatrix_mulVec φ y 2 (1 / 2) 2 θ_star fun _ _ ↦ rfl
  have hsol : A₂⁻¹ *ᵥ b₂ = θ_star := by
    rw [hb₂, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A₂ ((Matrix.isUnit_iff_isUnit_det A₂).mp hrich.1), Matrix.one_mulVec]
  rw [hsol] at hrich
  exact ⟨hnorm₀, hnorm₁, hrich.2.1, hrich.2.2⟩

end JointWitnesses

end Papers.arxiv_2507_11095
