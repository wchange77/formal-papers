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
public import Papers.arxiv_2507_11095.Defs
public import Papers.arxiv_2507_11095.RankTwoUpdate

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Error Models, Approximate-Inverse Convergence, and Lyapunov Stability for RLSR2

Formalizes Section 4 and the approximate-inverse convergence properties from
Section 1 (lines 175–180) of Alexander Stotsky, *Performance Enhancement of the Recursive Least
Squares Algorithms with Rank Two Updates* (`arXiv:2507.11095v1`,
`Lambda_2_Arxiv1.tex`).

## Main declarations

- **Augmented-output RLSR2 form (Eq. (11))**:
  - `Papers.arxiv_2507_11095.rlsr2ParamStep_eq_rlsr2AugmentedParamStep`,
    `Papers.arxiv_2507_11095.rlsr2ParamStep_eq_rlsr2AugmentedParamStep_rankTwo`,
    `Papers.arxiv_2507_11095.rlsr2AugmentedParamStep_eq_inv_infoMatrix_mulVec`.
- **Exact matrix-inversion and parameter error models (Eqs. (12)–(13))**:
  - `Papers.arxiv_2507_11095.invError_rlsr2GainStep`,
    `Papers.arxiv_2507_11095.invError_rlsr2GainStep_infoMatrix`,
    `Papers.arxiv_2507_11095.paramError_rlsr2AugmentedParamStep`,
    `Papers.arxiv_2507_11095.paramError_rlsr2AugmentedParamStep_exact`,
    `Papers.arxiv_2507_11095.paramError_rlsr2ParamStep_rankTwo`.
- **Explicit error evaluation and convergence from approximate inverses (lines 175–180, 377)**:
  - `Papers.arxiv_2507_11095.one_sub_mul_capacitance_inv_eq_smul_rlsr2GainStep_mul_inv`,
    `Papers.arxiv_2507_11095.isUnit_rlsr2GainStep`,
    `Papers.arxiv_2507_11095.invError_rlsr2_trajectory_eq`,
    `Papers.arxiv_2507_11095.invError_rlsr2_trajectory_eq_mul_invError`,
    `Papers.arxiv_2507_11095.paramError_rlsr2Augmented_trajectory_eq`,
    `Papers.arxiv_2507_11095.paramError_rlsr2_trajectory_eq`,
    `Papers.arxiv_2507_11095.tendsto_rlsr2GainStep_invError_zero`,
    `Papers.arxiv_2507_11095.tendsto_rlsr2_param_of_approx_inv`,
    `Papers.arxiv_2507_11095.tendsto_rlsr2_infoMatrix_of_approx_inv`,
    `Papers.arxiv_2507_11095.invError_rlsr1_trajectory_eq`,
    `Papers.arxiv_2507_11095.tendsto_rlsr1_invError_and_paramError`.
- **Lyapunov stability and error bounds (Eq. (14))**:
  - `Papers.arxiv_2507_11095.mat_mul_one_sub_gain_eq`,
    `Papers.arxiv_2507_11095.lyapunovFn_step_sub`,
    `Papers.arxiv_2507_11095.lyapunovFn_rlsr2_step_sub_infoMatrix`,
    `Papers.arxiv_2507_11095.rlsr2Gain_trajectory_eq_inv_infoMatrix`,
    `Papers.arxiv_2507_11095.lyapunovFn_rlsr2_le`,
    `Papers.arxiv_2507_11095.l2_norm_paramError_le_sqrt_lyapunov`,
    `Papers.arxiv_2507_11095.tendsto_rlsr2_param_of_lyapunov`.

## Source correspondence

- Section 4.1, Eq. (11):
  `rlsr2ParamStep_eq_rlsr2AugmentedParamStep`,
  `rlsr2ParamStep_eq_rlsr2AugmentedParamStep_rankTwo`,
  `rlsr2AugmentedParamStep_eq_inv_infoMatrix_mulVec`.
- Section 4.1, Eqs. (12)–(13):
  `invError_rlsr2GainStep`, `invError_rlsr2GainStep_infoMatrix`,
  `paramError_rlsr2AugmentedParamStep`, `paramError_rlsr2AugmentedParamStep_exact`,
  `paramError_rlsr2ParamStep_rankTwo`.
- Section 1 (lines 175–180) & Section 4.2 (`\label{glam2}`, line 377):
  `one_sub_mul_capacitance_inv_eq_smul_rlsr2GainStep_mul_inv`, `isUnit_rlsr2GainStep`,
  `invError_rlsr2_trajectory_eq`, `invError_rlsr2_trajectory_eq_mul_invError`,
  `paramError_rlsr2Augmented_trajectory_eq`, `paramError_rlsr2_trajectory_eq`,
  `tendsto_rlsr2GainStep_invError_zero`, `tendsto_rlsr2_param_of_approx_inv`,
  `tendsto_rlsr2_infoMatrix_of_approx_inv`, `invError_rlsr1_trajectory_eq`,
  `tendsto_rlsr1_invError_and_paramError`.
- Section 4.2, Eq. (14):
  `mat_mul_one_sub_gain_eq`, `lyapunovFn_step_sub`, `lyapunovFn_rlsr2_step_sub_infoMatrix`,
  `rlsr2Gain_trajectory_eq_inv_infoMatrix`, `lyapunovFn_rlsr2_le`,
  `l2_norm_paramError_le_sqrt_lyapunov`, `tendsto_rlsr2_param_of_lyapunov`.

## Formalization Notes

None in Section 4 identities themselves; Section 4.1 (lines 364–365) remarks that `Qᵀ Γ Q` is
invertible, which is not required for the equivalence between Eqs. (5) and (11) (invertibility of
`capacitanceMatrix Γ Q lam` and `lam ≠ 0` suffices).
-/

public section

namespace Papers.arxiv_2507_11095

open scoped Matrix

/-! ### Augmented-output RLSR2 parameter update and exact error models (Eqs. (11)–(13)) -/

section AugmentedAndErrorModels

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_smul_eq {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix m m ℝ) : IsUnit (c • A) ↔ IsUnit A := by
  have hsmul : c • A = (c • (1 : Matrix m m ℝ)) * A := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hcU : IsUnit (c • (1 : Matrix m m ℝ)) :=
    isUnit_iff_exists_inv.mpr ⟨c⁻¹ • 1, by simp [smul_smul, hc]⟩
  rw [hsmul, IsUnit.mul_iff]
  exact and_iff_right hcU

private lemma inv_smul_eq {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix m m ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A
  · exact Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)])
  · have hnotA : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hA
    have hcA : ¬ IsUnit (c • A).det := by
      rwa [← Matrix.isUnit_iff_isUnit_det, isUnit_smul_eq hc]
    rw [Matrix.nonsing_inv_apply_not_isUnit (c • A) hcA,
      Matrix.nonsing_inv_apply_not_isUnit A hnotA, smul_zero]

omit [DecidableEq n] in
private lemma gain_update_mul_reg (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ) {lam : ℝ}
    (hS : IsUnit (capacitanceMatrix Γ Q lam)) :
    (Γ - Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ * Γ) * Q =
      lam • (Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * rankTwoSignMatrix) := by
  set S := capacitanceMatrix Γ Q lam
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hQGQ : Qᵀ * Γ * Q = S - lam • rankTwoSignMatrix := by
    rw [show S = capacitanceMatrix Γ Q lam from rfl, capacitanceMatrix_def]
    abel
  calc
    (Γ - Γ * Q * S⁻¹ * Qᵀ * Γ) * Q
        = Γ * Q - Γ * Q * (S⁻¹ * (Qᵀ * Γ * Q)) := by
          rw [Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
    _ = Γ * Q - Γ * Q * (S⁻¹ * (S - lam • rankTwoSignMatrix)) := by rw [hQGQ]
    _ = Γ * Q - Γ * Q * (1 - lam • (S⁻¹ * rankTwoSignMatrix)) := by
          rw [Matrix.mul_sub, Matrix.nonsing_inv_mul S hSdet, Matrix.mul_smul]
    _ = Γ * Q - (Γ * Q - lam • (Γ * Q * S⁻¹ * rankTwoSignMatrix)) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
          simp only [Matrix.mul_assoc]
    _ = lam • (Γ * Q * S⁻¹ * rankTwoSignMatrix) := by abel

/-- **Equivalence between Eqs. (5) and (11)**:
when `λ ≠ 0` and the capacitance matrix `S = capacitanceMatrix Γ Q lam` is invertible,
evaluating `rlsr2ParamStep` on `d = Q * D *ᵥ ỹ` equals `rlsr2AugmentedParamStep` for every
`θ` (without assuming `θ = Γ *ᵥ b` or invertibility of `Qᵀ Γ Q`). -/
theorem rlsr2ParamStep_eq_rlsr2AugmentedParamStep (θ : n → ℝ) (Γ : Matrix n n ℝ)
    (Q : Matrix n (Fin 2) ℝ) (yTilde : Fin 2 → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hS : IsUnit (capacitanceMatrix Γ Q lam)) :
    rlsr2ParamStep θ Γ Q ((Q * rankTwoSignMatrix) *ᵥ yTilde) lam =
      rlsr2AugmentedParamStep θ Γ Q yTilde lam := by
  set S := capacitanceMatrix Γ Q lam
  have hmat :
      (1 - Γ * Q * S⁻¹ * Qᵀ) * (Γ * Q * rankTwoSignMatrix) =
        lam • (Γ * Q * S⁻¹) := by
    calc
      (1 - Γ * Q * S⁻¹ * Qᵀ) * (Γ * Q * rankTwoSignMatrix)
          = ((Γ - Γ * Q * S⁻¹ * Qᵀ * Γ) * Q) * rankTwoSignMatrix := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
      _ = (lam • (Γ * Q * S⁻¹ * rankTwoSignMatrix)) * rankTwoSignMatrix := by
            rw [gain_update_mul_reg Γ Q hS]
      _ = lam • (Γ * Q * S⁻¹ * (rankTwoSignMatrix * rankTwoSignMatrix)) := by
            rw [Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
      _ = lam • (Γ * Q * S⁻¹) := by rw [rankTwoSignMatrix_mul_self, Matrix.mul_one]
  dsimp only [S] at hmat
  rw [rlsr2ParamStep_def, rlsr2AugmentedParamStep_def, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc] at hmat ⊢
  rw [hmat, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hlam, one_smul,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
  simp only [← Matrix.mulVec_mulVec]
  abel

/-- **Moving-window specialization of Eq. (11)**: for `0 < λ` and invertible
`capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam`, `rlsr2ParamStep` on
`rankTwoRhsUpdate` agrees with `rlsr2AugmentedParamStep` on `augmentedOutput`. -/
theorem rlsr2ParamStep_eq_rlsr2AugmentedParamStep_rankTwo (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ)
    (k : ℤ) (θ : n → ℝ) (Γ : Matrix n n ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hS : IsUnit (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam)) :
    rlsr2ParamStep θ Γ (rankTwoRegMatrix φ w lam k) (rankTwoRhsUpdate φ y w lam k) lam =
      rlsr2AugmentedParamStep θ Γ (rankTwoRegMatrix φ w lam k) (augmentedOutput y w lam k) lam := by
  rw [rankTwoRhsUpdate_eq_mulVec φ y w hlam.le k]
  exact rlsr2ParamStep_eq_rlsr2AugmentedParamStep θ Γ (rankTwoRegMatrix φ w lam k)
    (augmentedOutput y w lam k) hlam.ne' hS

/-- **Exact least-squares agreement of Eq. (11)**: when `0 < λ`, `1 ≤ w`, and
both `A_{k-1}` and `A_k` are invertible, one step of `rlsr2AugmentedParamStep` from
`A_{k-1}⁻¹ *ᵥ b_{k-1}` equals `A_k⁻¹ *ᵥ b_k`. -/
theorem rlsr2AugmentedParamStep_eq_inv_infoMatrix_mulVec (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w : ℕ}
    (hw : 1 ≤ w) {lam : ℝ} (hlam : 0 < lam) (k : ℤ)
    (hAprev : IsUnit (infoMatrix φ w lam (k - 1))) (hAk : IsUnit (infoMatrix φ w lam k)) :
    rlsr2AugmentedParamStep ((infoMatrix φ w lam (k - 1))⁻¹ *ᵥ rhsVec φ y w lam (k - 1))
        (infoMatrix φ w lam (k - 1))⁻¹ (rankTwoRegMatrix φ w lam k)
        (augmentedOutput y w lam k) lam =
      (infoMatrix φ w lam k)⁻¹ *ᵥ rhsVec φ y w lam k := by
  have hS : IsUnit (capacitanceMatrix (infoMatrix φ w lam (k - 1))⁻¹
      (rankTwoRegMatrix φ w lam k) lam) :=
    (isUnit_infoMatrix_iff_isUnit_capacitance φ hw hlam k hAprev).mp hAk
  rw [← rlsr2ParamStep_eq_rlsr2AugmentedParamStep_rankTwo φ y w k _ _ hlam hS]
  exact rlsr2ParamStep_eq_inv_infoMatrix_mulVec φ y hw hlam k hAprev hAk

/-- **Matrix inversion error recursion** (Eq. (12)):
whenever `λ ≠ 0`, `IsUnit (capacitanceMatrix Γ Q lam)`, and `A = λ • A_prev + Q * D * Qᵀ`,
`invError (rlsr2GainStep Γ Q lam) A = (1 - Γ * Q * S⁻¹ * Qᵀ) * invError Γ A_prev`. -/
theorem invError_rlsr2GainStep (Γ A_prev A : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hS : IsUnit (capacitanceMatrix Γ Q lam))
    (hA : A = lam • A_prev + Q * rankTwoSignMatrix * Qᵀ) :
    invError (rlsr2GainStep Γ Q lam) A =
      (1 - Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ) * invError Γ A_prev := by
  set S := capacitanceMatrix Γ Q lam
  set M := Γ * Q * S⁻¹ * Qᵀ
  have hQ :
      lam⁻¹ • ((Γ - M * Γ) * (Q * rankTwoSignMatrix * Qᵀ)) = M := by
    calc
      lam⁻¹ • ((Γ - M * Γ) * (Q * rankTwoSignMatrix * Qᵀ))
          = lam⁻¹ • (((Γ - Γ * Q * S⁻¹ * Qᵀ * Γ) * Q) * rankTwoSignMatrix * Qᵀ) := by
            simp only [M, Matrix.mul_assoc]
      _ = lam⁻¹ • ((lam • (Γ * Q * S⁻¹ * rankTwoSignMatrix)) * rankTwoSignMatrix * Qᵀ) := by
            rw [gain_update_mul_reg Γ Q hS]
      _ = (lam⁻¹ * lam) • (Γ * Q * S⁻¹ * (rankTwoSignMatrix * rankTwoSignMatrix) * Qᵀ) := by
            simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      _ = M := by
            rw [inv_mul_cancel₀ hlam, one_smul, rankTwoSignMatrix_mul_self, Matrix.mul_one]
  have hGA : rlsr2GainStep Γ Q lam * A = (1 - M) * (Γ * A_prev) + M := by
    rw [rlsr2GainStep_def, hA, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, smul_add,
      smul_smul, inv_mul_cancel₀ hlam, one_smul, hQ, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.one_mul]
    simp only [M, S, Matrix.mul_assoc]
  rw [invError_def, invError_def, hGA, Matrix.mul_sub, Matrix.mul_one]
  abel

/-- **Moving-window specialization of Eq. (12)**:
for `1 ≤ w`, `0 < λ`, and invertible `capacitanceMatrix Γ Q_k lam`,
`invError (rlsr2GainStep Γ Q_k lam) A_k = (1 - Γ * Q_k * S⁻¹ * Q_kᵀ) * invError Γ A_{k-1}`. -/
theorem invError_rlsr2GainStep_infoMatrix (φ : ℤ → n → ℝ) {w : ℕ} (hw : 1 ≤ w) {lam : ℝ}
    (hlam : 0 < lam) (k : ℤ) (Γ : Matrix n n ℝ)
    (hS : IsUnit (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam)) :
    invError (rlsr2GainStep Γ (rankTwoRegMatrix φ w lam k) lam) (infoMatrix φ w lam k) =
      (1 - Γ * rankTwoRegMatrix φ w lam k *
        (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam)⁻¹ *
          (rankTwoRegMatrix φ w lam k)ᵀ) *
        invError Γ (infoMatrix φ w lam (k - 1)) :=
  invError_rlsr2GainStep Γ (infoMatrix φ w lam (k - 1)) (infoMatrix φ w lam k)
    (rankTwoRegMatrix φ w lam k) hlam.ne' hS (infoMatrix_eq_rankTwoUpdate φ hw hlam.le k)

/-- **Parameter estimation error recursion** (Eq. (13)):
when `ỹ = Qᵀ *ᵥ θ_star`,
`paramError (rlsr2AugmentedParamStep θ Γ Q ỹ lam) θ_star =`
`(1 - Γ * Q * S⁻¹ * Qᵀ) *ᵥ paramError θ θ_star`. -/
theorem paramError_rlsr2AugmentedParamStep (θ θ_star : n → ℝ) (Γ : Matrix n n ℝ)
    (Q : Matrix n (Fin 2) ℝ) (lam : ℝ) :
    paramError (rlsr2AugmentedParamStep θ Γ Q (Qᵀ *ᵥ θ_star) lam) θ_star =
      (1 - Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ) *ᵥ paramError θ θ_star := by
  rw [paramError_def, paramError_def, rlsr2AugmentedParamStep_def, ← Matrix.mulVec_sub,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  abel

/-- **Moving-window specialization of Eq. (13)** for exact linear
measurements `y k = φ k ⬝ᵥ θ_star` and `y (k - w) = φ (k - w) ⬝ᵥ θ_star`. -/
theorem paramError_rlsr2AugmentedParamStep_exact (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) (lam : ℝ)
    (k : ℤ) (θ θ_star : n → ℝ) (Γ : Matrix n n ℝ)
    (hyk : y k = φ k ⬝ᵥ θ_star) (hykw : y (k - (w : ℤ)) = φ (k - (w : ℤ)) ⬝ᵥ θ_star) :
    paramError (rlsr2AugmentedParamStep θ Γ (rankTwoRegMatrix φ w lam k)
        (augmentedOutput y w lam k) lam) θ_star =
      (1 - Γ * rankTwoRegMatrix φ w lam k *
        (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam)⁻¹ *
          (rankTwoRegMatrix φ w lam k)ᵀ) *ᵥ
        paramError θ θ_star := by
  rw [augmentedOutput_eq_rankTwoRegMatrix_transpose_mulVec φ y w lam k θ_star hyk hykw]
  exact paramError_rlsr2AugmentedParamStep θ θ_star Γ (rankTwoRegMatrix φ w lam k) lam

/-- **Eq. (13) for `rlsr2ParamStep`** (Eq. (5)): under exact measurements at
`k` and `k - w`, `0 < λ`, and invertible `capacitanceMatrix`, `rlsr2ParamStep` obeys the exact
parameter error recursion `(1 - Γ * Q_k * S⁻¹ * Q_kᵀ) *ᵥ paramError θ θ_star`. -/
theorem paramError_rlsr2ParamStep_rankTwo (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (k : ℤ) (θ θ_star : n → ℝ) (Γ : Matrix n n ℝ)
    (hS : IsUnit (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam))
    (hyk : y k = φ k ⬝ᵥ θ_star) (hykw : y (k - (w : ℤ)) = φ (k - (w : ℤ)) ⬝ᵥ θ_star) :
    paramError (rlsr2ParamStep θ Γ (rankTwoRegMatrix φ w lam k)
        (rankTwoRhsUpdate φ y w lam k) lam) θ_star =
      (1 - Γ * rankTwoRegMatrix φ w lam k *
        (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam)⁻¹ *
          (rankTwoRegMatrix φ w lam k)ᵀ) *ᵥ
        paramError θ θ_star := by
  rw [rlsr2ParamStep_eq_rlsr2AugmentedParamStep_rankTwo φ y w k θ Γ hlam hS]
  exact paramError_rlsr2AugmentedParamStep_exact φ y w lam k θ θ_star Γ hyk hykw

end AugmentedAndErrorModels

/-! ### Explicit error evaluation and approximate-inverse convergence (lines 175–180, 377) -/

section ExplicitErrorAndConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Telescoping contraction identity**: when `λ ≠ 0` and `IsUnit Γ`,
`1 - Γ * Q * S⁻¹ * Qᵀ = lam • (rlsr2GainStep Γ Q lam * Γ⁻¹)`. -/
theorem one_sub_mul_capacitance_inv_eq_smul_rlsr2GainStep_mul_inv (Γ : Matrix n n ℝ)
    (Q : Matrix n (Fin 2) ℝ) {lam : ℝ} (hlam : lam ≠ 0) (hΓ : IsUnit Γ) :
    1 - Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ = lam • (rlsr2GainStep Γ Q lam * Γ⁻¹) := by
  have hΓdet := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ
  rw [rlsr2GainStep_def, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hlam, one_smul,
    Matrix.sub_mul, Matrix.mul_nonsing_inv Γ hΓdet]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv Γ hΓdet, Matrix.mul_one]

/-- **Propagated invertibility and precision identity for `rlsr2GainStep`**:
when `λ ≠ 0`, `IsUnit Γ`, and `IsUnit (capacitanceMatrix Γ Q lam)`, `rlsr2GainStep Γ Q lam` is
invertible and `(rlsr2GainStep Γ Q lam)⁻¹ = lam • Γ⁻¹ + Q * rankTwoSignMatrix * Qᵀ`. -/
theorem isUnit_rlsr2GainStep (Γ : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hΓ : IsUnit Γ) (hS : IsUnit (capacitanceMatrix Γ Q lam)) :
    IsUnit (rlsr2GainStep Γ Q lam) ∧
      (rlsr2GainStep Γ Q lam)⁻¹ = lam • Γ⁻¹ + Q * rankTwoSignMatrix * Qᵀ := by
  set B : Matrix n n ℝ := lam • Γ⁻¹ + Q * rankTwoSignMatrix * Qᵀ
  have hΓinv : IsUnit Γ⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hΓ
  have hX : IsUnit (lam • Γ⁻¹) := (isUnit_smul_eq hlam Γ⁻¹).mpr hΓinv
  have hXinv : (lam • Γ⁻¹)⁻¹ = lam⁻¹ • Γ := by
    rw [inv_smul_eq hlam,
      Matrix.nonsing_inv_nonsing_inv Γ ((Matrix.isUnit_iff_isUnit_det Γ).mp hΓ)]
  have hcap : rankTwoSignMatrix⁻¹ + Qᵀ * (lam • Γ⁻¹)⁻¹ * Q =
      lam⁻¹ • capacitanceMatrix Γ Q lam := by
    rw [inv_rankTwoSignMatrix, hXinv, Matrix.mul_smul, Matrix.smul_mul, capacitanceMatrix_def,
      smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  have hC : IsUnit (rankTwoSignMatrix⁻¹ + Qᵀ * (lam • Γ⁻¹)⁻¹ * Q) := by
    rw [hcap]
    exact (isUnit_smul_eq (inv_ne_zero hlam) _).mpr hS
  have hB : IsUnit B :=
    (Matrix.isUnit_add_mul_mul_iff Q Qᵀ hX isUnit_rankTwoSignMatrix).mpr (by simpa using hC)
  have hBinv : B⁻¹ = rlsr2GainStep Γ Q lam := by
    rw [show B = lam • Γ⁻¹ + Q * rankTwoSignMatrix * Qᵀ from rfl,
      Matrix.add_mul_mul_inv_eq_sub _ Q rankTwoSignMatrix Qᵀ hX isUnit_rankTwoSignMatrix hC,
      hcap, hXinv, inv_smul_eq (inv_ne_zero hlam), inv_inv, rlsr2GainStep_def]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul,
      smul_sub]
  refine ⟨hBinv ▸ Matrix.isUnit_nonsing_inv_iff.mpr hB, ?_⟩
  rw [← hBinv, Matrix.nonsing_inv_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)]

/-- **Explicit closed-form matrix-inversion error along any invertible RLSR2 trajectory**
(Section 4.2, line 377): if `Γ₀` is invertible and `capacitanceMatrix (Γ j) (Q (j + 1)) lam` is
invertible at each step `j < m`, then `Γ m` is invertible and
- `(Γ m)⁻¹ - A m = lam ^ m • ((Γ 0)⁻¹ - A 0)`,
- `invError (Γ m) (A m) = lam ^ m • (Γ m * ((Γ 0)⁻¹ - A 0))`, and
- `Γ m - (A m)⁻¹ = lam ^ m • (Γ m * (A 0 - (Γ 0)⁻¹) * (A m)⁻¹)` when `IsUnit (A m)`. -/
theorem invError_rlsr2_trajectory_eq (Q : ℕ → Matrix n (Fin 2) ℝ)
    (A Γ : ℕ → Matrix n n ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hA_step : ∀ j : ℕ, A (j + 1) = lam • A j + Q (j + 1) * rankTwoSignMatrix * (Q (j + 1))ᵀ)
    (hΓ_step : ∀ j : ℕ, Γ (j + 1) = rlsr2GainStep (Γ j) (Q (j + 1)) lam)
    (hΓ0 : IsUnit (Γ 0))
    (m : ℕ) (hS : ∀ j : ℕ, j < m → IsUnit (capacitanceMatrix (Γ j) (Q (j + 1)) lam)) :
    IsUnit (Γ m) ∧
      (Γ m)⁻¹ - A m = lam ^ m • ((Γ 0)⁻¹ - A 0) ∧
      invError (Γ m) (A m) = lam ^ m • (Γ m * ((Γ 0)⁻¹ - A 0)) ∧
      (IsUnit (A m) → Γ m - (A m)⁻¹ = lam ^ m • (Γ m * (A 0 - (Γ 0)⁻¹) * (A m)⁻¹)) := by
  have hcore :
      IsUnit (Γ m) ∧ (Γ m)⁻¹ - A m = lam ^ m • ((Γ 0)⁻¹ - A 0) := by
    induction m with
    | zero => exact ⟨hΓ0, by simp⟩
    | succ m ih =>
      obtain ⟨ihUnit, ihSub⟩ := ih fun j hj ↦ hS j (Nat.lt_succ_of_lt hj)
      have hSm := hS m (Nat.lt_succ_self m)
      have hstep := isUnit_rlsr2GainStep (Γ m) (Q (m + 1)) hlam ihUnit hSm
      rw [← hΓ_step m] at hstep
      refine ⟨hstep.1, ?_⟩
      rw [hstep.2, hA_step m]
      calc
        lam • (Γ m)⁻¹ + Q (m + 1) * rankTwoSignMatrix * (Q (m + 1))ᵀ -
            (lam • A m + Q (m + 1) * rankTwoSignMatrix * (Q (m + 1))ᵀ)
            = lam • ((Γ m)⁻¹ - A m) := by rw [smul_sub]; abel
        _ = lam ^ (m + 1) • ((Γ 0)⁻¹ - A 0) := by rw [ihSub, smul_smul, pow_succ']
  obtain ⟨hΓm, hsub⟩ := hcore
  have hΓm_det := (Matrix.isUnit_iff_isUnit_det (Γ m)).mp hΓm
  have hEm : invError (Γ m) (A m) = lam ^ m • (Γ m * ((Γ 0)⁻¹ - A 0)) := by
    calc
      invError (Γ m) (A m) = 1 - Γ m * A m := invError_def _ _
      _ = Γ m * (Γ m)⁻¹ - Γ m * A m := by rw [Matrix.mul_nonsing_inv (Γ m) hΓm_det]
      _ = Γ m * ((Γ m)⁻¹ - A m) := (Matrix.mul_sub _ _ _).symm
      _ = lam ^ m • (Γ m * ((Γ 0)⁻¹ - A 0)) := by rw [hsub, Matrix.mul_smul]
  refine ⟨hΓm, hsub, hEm, fun hAm ↦ ?_⟩
  have hAm_det := (Matrix.isUnit_iff_isUnit_det (A m)).mp hAm
  calc
    Γ m - (A m)⁻¹ = -((1 - Γ m * A m) * (A m)⁻¹) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (A m) hAm_det, Matrix.mul_one]
      abel
    _ = -(invError (Γ m) (A m) * (A m)⁻¹) := by rw [invError_def]
    _ = -((lam ^ m • (Γ m * ((Γ 0)⁻¹ - A 0))) * (A m)⁻¹) := by rw [hEm]
    _ = lam ^ m • (Γ m * (A 0 - (Γ 0)⁻¹) * (A m)⁻¹) := by
      rw [Matrix.smul_mul, ← smul_neg, ← Matrix.neg_mul, ← Matrix.mul_neg, neg_sub]

/-- **Explicit telescoping solution of Eq. (12)** (Section 4.2, line 377):
under the hypotheses of `invError_rlsr2_trajectory_eq`,
`invError (Γ m) (A m) = (lam ^ m • (Γ m * (Γ 0)⁻¹)) * invError (Γ 0) (A 0)`. -/
theorem invError_rlsr2_trajectory_eq_mul_invError (Q : ℕ → Matrix n (Fin 2) ℝ)
    (A Γ : ℕ → Matrix n n ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hA_step : ∀ j : ℕ, A (j + 1) = lam • A j + Q (j + 1) * rankTwoSignMatrix * (Q (j + 1))ᵀ)
    (hΓ_step : ∀ j : ℕ, Γ (j + 1) = rlsr2GainStep (Γ j) (Q (j + 1)) lam)
    (hΓ0 : IsUnit (Γ 0))
    (m : ℕ) (hS : ∀ j : ℕ, j < m → IsUnit (capacitanceMatrix (Γ j) (Q (j + 1)) lam)) :
    invError (Γ m) (A m) = (lam ^ m • (Γ m * (Γ 0)⁻¹)) * invError (Γ 0) (A 0) := by
  have htraj := invError_rlsr2_trajectory_eq Q A Γ hlam hA_step hΓ_step hΓ0 m hS
  have hΓ0_det := (Matrix.isUnit_iff_isUnit_det (Γ 0)).mp hΓ0
  rw [htraj.2.2.1, invError_def, Matrix.smul_mul, Matrix.mul_assoc (Γ m) (Γ 0)⁻¹,
    Matrix.mul_sub (Γ 0)⁻¹, Matrix.mul_one, ← Matrix.mul_assoc (Γ 0)⁻¹,
    Matrix.nonsing_inv_mul (Γ 0) hΓ0_det, Matrix.one_mul]

/-- **Explicit closed-form parameter error along an invertible augmented RLSR2 trajectory**:
under exact augmented outputs `yTilde (j + 1) = (Q (j + 1))ᵀ *ᵥ θ_star`,
`paramError (θ m) θ_star = (lam ^ m • (Γ m * (Γ 0)⁻¹)) *ᵥ paramError (θ 0) θ_star`. -/
theorem paramError_rlsr2Augmented_trajectory_eq (Q : ℕ → Matrix n (Fin 2) ℝ)
    (yTilde : ℕ → Fin 2 → ℝ) (θ_star : n → ℝ) (Γ : ℕ → Matrix n n ℝ) (θ : ℕ → n → ℝ)
    {lam : ℝ} (hlam : lam ≠ 0)
    (hy : ∀ j : ℕ, yTilde (j + 1) = (Q (j + 1))ᵀ *ᵥ θ_star)
    (hΓ_step : ∀ j : ℕ, Γ (j + 1) = rlsr2GainStep (Γ j) (Q (j + 1)) lam)
    (hθ_step : ∀ j : ℕ,
      θ (j + 1) = rlsr2AugmentedParamStep (θ j) (Γ j) (Q (j + 1)) (yTilde (j + 1)) lam)
    (hΓ0 : IsUnit (Γ 0))
    (m : ℕ) (hS : ∀ j : ℕ, j < m → IsUnit (capacitanceMatrix (Γ j) (Q (j + 1)) lam)) :
    paramError (θ m) θ_star = (lam ^ m • (Γ m * (Γ 0)⁻¹)) *ᵥ paramError (θ 0) θ_star := by
  have hΓunit : ∀ j : ℕ, j ≤ m → IsUnit (Γ j) := by
    intro j hj
    induction j with
    | zero => exact hΓ0
    | succ j ih =>
      have hstep := isUnit_rlsr2GainStep (Γ j) (Q (j + 1)) hlam
        (ih (Nat.le_of_succ_le hj)) (hS j (Nat.lt_of_succ_le hj))
      simpa [hΓ_step j] using hstep.1
  induction m with
  | zero =>
    rw [pow_zero, one_smul, Matrix.mul_nonsing_inv (Γ 0) ((Matrix.isUnit_iff_isUnit_det _).mp hΓ0),
      Matrix.one_mulVec]
  | succ m ih =>
    have hm := ih (fun j hj ↦ hS j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hΓunit j (Nat.le_succ_of_le hj))
    have hΓm := hΓunit m (Nat.le_succ m)
    have hΓm_det := (Matrix.isUnit_iff_isUnit_det (Γ m)).mp hΓm
    rw [hθ_step m, hy m, paramError_rlsr2AugmentedParamStep, hm,
      one_sub_mul_capacitance_inv_eq_smul_rlsr2GainStep_mul_inv (Γ m) (Q (m + 1)) hlam hΓm,
      ← hΓ_step m, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Γ m)⁻¹ (Γ m), Matrix.nonsing_inv_mul (Γ m) hΓm_det, Matrix.one_mul]

/-- **Explicit closed-form parameter error along an invertible moving-window RLSR2 trajectory**
using `rlsr2ParamStep` (Eq. (5)): under exact linear measurements at `k₀ + (j + 1)` and
`k₀ + (j + 1) - w`, `paramError (θ m) θ_star` equals
`(lam ^ m • (Γ m * (Γ 0)⁻¹)) *ᵥ paramError (θ 0) θ_star`. -/
theorem paramError_rlsr2_trajectory_eq (φ : ℤ → n → ℝ) (y : ℤ → ℝ) (w : ℕ) {lam : ℝ}
    (hlam : 0 < lam) (k₀ : ℤ) (θ_star : n → ℝ) (Γ : ℕ → Matrix n n ℝ) (θ : ℕ → n → ℝ)
    (hΓ_step : ∀ j : ℕ,
      Γ (j + 1) = rlsr2GainStep (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ))) lam)
    (hθ_step : ∀ j : ℕ,
      θ (j + 1) = rlsr2ParamStep (θ j) (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ)))
        (rankTwoRhsUpdate φ y w lam (k₀ + (j + 1 : ℕ))) lam)
    (hΓ0 : IsUnit (Γ 0)) (m : ℕ)
    (hS : ∀ j : ℕ, j < m →
      IsUnit (capacitanceMatrix (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ))) lam))
    (hy : ∀ j : ℕ, j < m →
      y (k₀ + ((j + 1 : ℕ) : ℤ)) = φ (k₀ + ((j + 1 : ℕ) : ℤ)) ⬝ᵥ θ_star ∧
        y (k₀ + ((j + 1 : ℕ) : ℤ) - (w : ℤ)) = φ (k₀ + ((j + 1 : ℕ) : ℤ) - (w : ℤ)) ⬝ᵥ θ_star) :
    paramError (θ m) θ_star = (lam ^ m • (Γ m * (Γ 0)⁻¹)) *ᵥ paramError (θ 0) θ_star := by
  have hΓunit : ∀ j : ℕ, j ≤ m → IsUnit (Γ j) := by
    intro j hj
    induction j with
    | zero => exact hΓ0
    | succ j ih =>
      have hstep := isUnit_rlsr2GainStep (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ)))
        hlam.ne' (ih (Nat.le_of_succ_le hj)) (hS j (Nat.lt_of_succ_le hj))
      simpa [hΓ_step j] using hstep.1
  induction m with
  | zero =>
    rw [pow_zero, one_smul, Matrix.mul_nonsing_inv (Γ 0) ((Matrix.isUnit_iff_isUnit_det _).mp hΓ0),
      Matrix.one_mulVec]
  | succ m ih =>
    have hm := ih (fun j hj ↦ hS j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hy j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hΓunit j (Nat.le_succ_of_le hj))
    have hΓm := hΓunit m (Nat.le_succ m)
    have hΓm_det := (Matrix.isUnit_iff_isUnit_det (Γ m)).mp hΓm
    have hSm := hS m (Nat.lt_succ_self m)
    have hym := hy m (Nat.lt_succ_self m)
    rw [hθ_step m,
      paramError_rlsr2ParamStep_rankTwo φ y w hlam _ (θ m) θ_star (Γ m) hSm hym.1 hym.2,
      hm, one_sub_mul_capacitance_inv_eq_smul_rlsr2GainStep_mul_inv (Γ m)
        (rankTwoRegMatrix φ w lam (k₀ + (m + 1 : ℕ))) hlam.ne' hΓm,
      ← hΓ_step m, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Γ m)⁻¹ (Γ m), Matrix.nonsing_inv_mul (Γ m) hΓm_det, Matrix.one_mul]

section SpectralConvergence

open scoped InnerProductSpace Matrix.Norms.L2Operator

private lemma dotProduct_mulVec_abs_le_l2_opNorm (M : Matrix n n ℝ) (x : n → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ ‖M‖ * (x ⬝ᵥ x) := by
  set x₂ : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hinner : x ⬝ᵥ (M *ᵥ x) = ⟪x₂, Matrix.toEuclideanCLM (𝕜 := ℝ) M x₂⟫_ℝ :=
    (Matrix.inner_toEuclideanCLM M x₂ x₂).symm
  have hnormsq : ‖x₂‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, x₂, Real.norm_eq_abs, sq]
  rw [hinner]
  calc
    |⟪x₂, Matrix.toEuclideanCLM (𝕜 := ℝ) M x₂⟫_ℝ|
        ≤ ‖x₂‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x₂‖ :=
          (Real.norm_eq_abs _).symm.trans_le (norm_inner_le_norm x₂ _)
    _ ≤ ‖x₂‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖x₂‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x₂)
          (norm_nonneg _)
    _ = ‖M‖ * (x ⬝ᵥ x) := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, ← hnormsq]
        ring

private lemma abs_apply_le_l2_opNorm (M : Matrix n n ℝ) (i j : n) : |M i j| ≤ ‖M‖ := by
  set ej : n → ℝ := Pi.single j 1
  have hej_norm : ‖WithLp.toLp 2 ej‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [ej, Real.norm_eq_abs, Pi.single_apply]
  have hmul : (M *ᵥ ej) i = M i j := by simp [ej, Matrix.mulVec_single]
  have hi_le : |M i j| ≤ ‖WithLp.toLp 2 (M *ᵥ ej)‖ := by
    rw [← hmul]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (M *ᵥ ej)) i
  have hop : ‖WithLp.toLp 2 (M *ᵥ ej)‖ ≤ ‖M‖ := by
    have hlin : WithLp.toLp 2 (M *ᵥ ej) = Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 ej) :=
      rfl
    rw [hlin]
    simpa [hej_norm, Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 ej)
  exact hi_le.trans hop

private lemma tendsto_matrix_zero_of_l2_opNorm {F : ℕ → Matrix n n ℝ}
    (hF : Filter.Tendsto (fun m ↦ ‖F m‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto F Filter.atTop (nhds 0) := by
  change Filter.Tendsto (fun m i j ↦ F m i j) Filter.atTop (nhds fun _ _ ↦ 0)
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hF
  simpa [Real.norm_eq_abs] using abs_apply_le_l2_opNorm (F m) i j

omit [DecidableEq n] in
private lemma tendsto_pi_of_l2_paramError {θ : ℕ → n → ℝ} {θ_star : n → ℝ}
    (h2 : Filter.Tendsto (fun m : ℕ ↦ ‖WithLp.toLp 2 (paramError (θ m) θ_star)‖)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto θ Filter.atTop (nhds θ_star) := by
  have hzero : Filter.Tendsto (fun m : ℕ ↦ WithLp.toLp 2 (paramError (θ m) θ_star))
      Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr h2
  rw [tendsto_pi_nhds]
  intro i
  have hcoord : Filter.Tendsto (fun m : ℕ ↦ θ m i - θ_star i) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hzero)
    simpa [paramError_def] using PiLp.norm_apply_le (WithLp.toLp 2 (paramError (θ m) θ_star)) i
  simpa using hcoord.add_const (θ_star i)

private lemma posDef_and_l2_opNorm_inv_le_of_coercive {B : Matrix n n ℝ}
    (hB_symm : B.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    B.PosDef ∧ ‖B⁻¹‖ ≤ c⁻¹ := by
  have hpd : B.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hB_symm fun {x} hx ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hxx : 0 < x ⬝ᵥ x := by
      rw [dotProduct]
      exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    exact (mul_pos hc hxx).trans_le (hlow x)
  refine ⟨hpd, ?_⟩
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · have h0 : B⁻¹ = 0 := by ext i; exact hEmpty.elim i
    rw [h0, norm_zero]
    exact inv_nonneg.mpr hc.le
  · have hmin_ge : c ≤ hB_symm.minEigenvalue := by
      have hv := hB_symm.mulVec_eigenvectorBasis
      obtain ⟨idx, heig⟩ := hB_symm.isLeast_range_eigenvalues_minEigenvalue.1
      set x := (hB_symm.eigenvectorBasis idx).ofLp
      have hx_norm : x ⬝ᵥ x = 1 := by
        have h1 := hB_symm.eigenvectorBasis.norm_eq_one idx
        have hsq : ‖hB_symm.eigenvectorBasis idx‖ ^ 2 = x ⬝ᵥ x := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [dotProduct, x, Real.norm_eq_abs, sq]
        rw [h1, one_pow] at hsq
        exact hsq.symm
      have hx_eig : B *ᵥ x = hB_symm.minEigenvalue • x := by
        rw [← heig]
        simpa [x] using hv idx
      have hq := hlow x
      rw [hx_eig, dotProduct_smul, hx_norm, smul_eq_mul, mul_one, mul_one] at hq
      exact hq
    rw [hpd.l2_opNorm_inv_eq_inv_minEigenvalue]
    exact inv_anti₀ hc hmin_ge

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_rankTwoReg_mul_sign_mul_transpose (Q : Matrix n (Fin 2) ℝ) :
    (Q * rankTwoSignMatrix * Qᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, rankTwoSignMatrix_transpose,
    Matrix.mul_assoc]

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_rankTwo_step {A : ℕ → Matrix n n ℝ} (Q : ℕ → Matrix n (Fin 2) ℝ)
    (lam : ℝ) (hA0 : (A 0).IsHermitian)
    (hA_step : ∀ j : ℕ, A (j + 1) = lam • A j + Q (j + 1) * rankTwoSignMatrix * (Q (j + 1))ᵀ)
    (m : ℕ) : (A m).IsHermitian := by
  induction m with
  | zero => exact hA0
  | succ m ih =>
    rw [hA_step m]
    exact (ih.smul (star_trivial lam)).add
      (isHermitian_rankTwoReg_mul_sign_mul_transpose (Q (m + 1)))

private lemma shadow_coercive_posDef {A₀ A : Matrix n n ℝ} {Γ₀ : Matrix n n ℝ} {lam c : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc_sub : 0 < c - ‖Γ₀⁻¹ - A₀‖)
    (hA_symm : A.IsHermitian) (hA0_symm : A₀.IsHermitian) (hΓ0_symm : Γ₀.IsHermitian)
    (hA_coercive : ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) (m : ℕ) :
    (A + lam ^ m • (Γ₀⁻¹ - A₀)).PosDef ∧
      ‖(A + lam ^ m • (Γ₀⁻¹ - A₀))⁻¹‖ ≤ (c - ‖Γ₀⁻¹ - A₀‖)⁻¹ := by
  have hsymm : (A + lam ^ m • (Γ₀⁻¹ - A₀)).IsHermitian :=
    hA_symm.add ((hΓ0_symm.inv.sub hA0_symm).smul (star_trivial (lam ^ m)))
  refine posDef_and_l2_opNorm_inv_le_of_coercive hsymm hc_sub fun x ↦ ?_
  have h1 := hA_coercive x
  have h2 := dotProduct_mulVec_abs_le_l2_opNorm (Γ₀⁻¹ - A₀) x
  have hpow_le : lam ^ m ≤ 1 := pow_le_one₀ hlam0.le hlam1.le
  have hpow_nn : 0 ≤ lam ^ m := pow_nonneg hlam0.le m
  have hxx : 0 ≤ x ⬝ᵥ x := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hneg : -(‖Γ₀⁻¹ - A₀‖ * (x ⬝ᵥ x)) ≤ x ⬝ᵥ ((Γ₀⁻¹ - A₀) *ᵥ x) := (abs_le.mp h2).1
  have hmul : -(‖Γ₀⁻¹ - A₀‖ * (x ⬝ᵥ x)) ≤ lam ^ m * (x ⬝ᵥ ((Γ₀⁻¹ - A₀) *ᵥ x)) := by
    have hstep : -(lam ^ m * (‖Γ₀⁻¹ - A₀‖ * (x ⬝ᵥ x))) ≤
        lam ^ m * (x ⬝ᵥ ((Γ₀⁻¹ - A₀) *ᵥ x)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (norm_nonneg (Γ₀⁻¹ - A₀)) hxx)]
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  nlinarith

private lemma rlsr2_shadow_inv_eq_and_unit (Q : ℕ → Matrix n (Fin 2) ℝ)
    (A Γ : ℕ → Matrix n n ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hA_step : ∀ j : ℕ, A (j + 1) = lam • A j + Q (j + 1) * rankTwoSignMatrix * (Q (j + 1))ᵀ)
    (hΓ_step : ∀ j : ℕ, Γ (j + 1) = rlsr2GainStep (Γ j) (Q (j + 1)) lam)
    (hΓ0 : IsUnit (Γ 0))
    (hAhat_unit : ∀ m : ℕ, IsUnit (A m + lam ^ m • ((Γ 0)⁻¹ - A 0))) :
    ∀ m : ℕ,
      Γ m = (A m + lam ^ m • ((Γ 0)⁻¹ - A 0))⁻¹ ∧
        IsUnit (Γ m) ∧
        IsUnit (capacitanceMatrix (Γ m) (Q (m + 1)) lam) := by
  set Ahat : ℕ → Matrix n n ℝ := fun m ↦ A m + lam ^ m • ((Γ 0)⁻¹ - A 0)
  have hAhat_step : ∀ j : ℕ,
      Ahat (j + 1) = lam • Ahat j + Q (j + 1) * rankTwoSignMatrix * (Q (j + 1))ᵀ := by
    intro j
    dsimp [Ahat]
    rw [hA_step j, smul_add, smul_smul, ← pow_succ']
    abel
  have hΓeq : ∀ m : ℕ, Γ m = (Ahat m)⁻¹ := by
    intro m
    induction m with
    | zero =>
      dsimp [Ahat]
      rw [pow_zero, one_smul, add_sub_cancel,
        Matrix.nonsing_inv_nonsing_inv (Γ 0) ((Matrix.isUnit_iff_isUnit_det _).mp hΓ0)]
    | succ m ih =>
      have hXj : IsUnit (lam • Ahat m) := (isUnit_smul_eq hlam _).mpr (hAhat_unit m)
      have hXinv : (lam • Ahat m)⁻¹ = lam⁻¹ • Γ m := by
        rw [inv_smul_eq hlam, ih]
      have hC : IsUnit (rankTwoSignMatrix⁻¹ + (Q (m + 1))ᵀ * (lam • Ahat m)⁻¹ * Q (m + 1)) := by
        have hM : IsUnit (Ahat (m + 1)) := hAhat_unit (m + 1)
        rw [hAhat_step m] at hM
        exact (Matrix.isUnit_add_mul_mul_iff (Q (m + 1)) (Q (m + 1))ᵀ hXj
          isUnit_rankTwoSignMatrix).mp hM
      rw [hΓ_step m, hAhat_step m,
        Matrix.add_mul_mul_inv_eq_sub _ (Q (m + 1)) rankTwoSignMatrix (Q (m + 1))ᵀ hXj
          isUnit_rankTwoSignMatrix hC,
        hXinv, inv_rankTwoSignMatrix]
      have hcap : rankTwoSignMatrix + (Q (m + 1))ᵀ * (lam⁻¹ • Γ m) * Q (m + 1) =
          lam⁻¹ • capacitanceMatrix (Γ m) (Q (m + 1)) lam := by
        rw [Matrix.mul_smul, Matrix.smul_mul, capacitanceMatrix_def, smul_add, smul_smul,
          inv_mul_cancel₀ hlam, one_smul]
      rw [hcap, inv_smul_eq (inv_ne_zero hlam), inv_inv, rlsr2GainStep_def]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam, one_smul,
        smul_sub]
  intro m
  have hΓm : IsUnit (Γ m) := by
    rw [hΓeq m]
    exact Matrix.isUnit_nonsing_inv_iff.mpr (hAhat_unit m)
  have hXj : IsUnit (lam • Ahat m) := (isUnit_smul_eq hlam _).mpr (hAhat_unit m)
  have hXinv : (lam • Ahat m)⁻¹ = lam⁻¹ • Γ m := by
    rw [inv_smul_eq hlam, hΓeq m]
  have hC : IsUnit (rankTwoSignMatrix⁻¹ + (Q (m + 1))ᵀ * (lam • Ahat m)⁻¹ * Q (m + 1)) := by
    have hM : IsUnit (Ahat (m + 1)) := hAhat_unit (m + 1)
    rw [hAhat_step m] at hM
    exact (Matrix.isUnit_add_mul_mul_iff (Q (m + 1)) (Q (m + 1))ᵀ hXj
      isUnit_rankTwoSignMatrix).mp hM
  have hcap : rankTwoSignMatrix⁻¹ + (Q (m + 1))ᵀ * (lam • Ahat m)⁻¹ * Q (m + 1) =
      lam⁻¹ • capacitanceMatrix (Γ m) (Q (m + 1)) lam := by
    rw [inv_rankTwoSignMatrix, hXinv, Matrix.mul_smul, Matrix.smul_mul, capacitanceMatrix_def,
      smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  rw [hcap, isUnit_smul_eq (inv_ne_zero hlam)] at hC
  exact ⟨hΓeq m, hΓm, hC⟩

/-- **Convergence of RLSR2 gain matrix to `A_m⁻¹` from approximate initialization**
(Section 1, lines 175–180; Section 4.2, line 377):
when `0 < λ < 1`, `A₀` is Hermitian, `A m` satisfies uniform coercivity
`∀ m x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A m *ᵥ x)` with `c > 0`, and symmetric invertible `Γ₀` satisfies
`‖(Γ₀)⁻¹ - A₀‖ < c`, then at every step `m` `A m` is positive definite, `Γ m` and
`capacitanceMatrix (Γ m) (Q (m + 1)) lam` are automatically invertible, and
`invError (Γ m) (A m) → 0` and `Γ m - (A m)⁻¹ → 0` exponentially as `m → ∞`. -/
theorem tendsto_rlsr2GainStep_invError_zero (Q : ℕ → Matrix n (Fin 2) ℝ)
    (A Γ : ℕ → Matrix n n ℝ) {lam c : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc : 0 < c)
    (hA0 : (A 0).IsHermitian) (hA_coercive : ∀ m : ℕ, ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A m *ᵥ x))
    (hA_step : ∀ j : ℕ, A (j + 1) = lam • A j + Q (j + 1) * rankTwoSignMatrix * (Q (j + 1))ᵀ)
    (hΓ_step : ∀ j : ℕ, Γ (j + 1) = rlsr2GainStep (Γ j) (Q (j + 1)) lam)
    (hΓ0_symm : (Γ 0).IsHermitian) (hΓ0_unit : IsUnit (Γ 0))
    (hinit : ‖(Γ 0)⁻¹ - A 0‖ < c) :
    (∀ m : ℕ, (A m).PosDef ∧ IsUnit (Γ m) ∧ IsUnit (capacitanceMatrix (Γ m) (Q (m + 1)) lam)) ∧
      (∀ m : ℕ,
        ‖invError (Γ m) (A m)‖ ≤ (c - ‖(Γ 0)⁻¹ - A 0‖)⁻¹ * ‖(Γ 0)⁻¹ - A 0‖ * lam ^ m) ∧
      (∀ m : ℕ,
        ‖Γ m - (A m)⁻¹‖ ≤ (c - ‖(Γ 0)⁻¹ - A 0‖)⁻¹ * c⁻¹ * ‖(Γ 0)⁻¹ - A 0‖ * lam ^ m) ∧
      Filter.Tendsto (fun m : ℕ ↦ invError (Γ m) (A m)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun m : ℕ ↦ Γ m - (A m)⁻¹) Filter.atTop (nhds 0) := by
  set δ : ℝ := ‖(Γ 0)⁻¹ - A 0‖
  have hc_sub : 0 < c - δ := sub_pos.mpr hinit
  have hA_symm : ∀ m : ℕ, (A m).IsHermitian := isHermitian_rankTwo_step Q lam hA0 hA_step
  have hlow : ∀ m : ℕ,
      (A m + lam ^ m • ((Γ 0)⁻¹ - A 0)).PosDef ∧
        ‖(A m + lam ^ m • ((Γ 0)⁻¹ - A 0))⁻¹‖ ≤ (c - δ)⁻¹ := fun m ↦
    shadow_coercive_posDef hlam0 hlam1 hc_sub (hA_symm m) hA0 hΓ0_symm (hA_coercive m) m
  have hshad := rlsr2_shadow_inv_eq_and_unit Q A Γ hlam0.ne' hA_step hΓ_step hΓ0_unit
    (fun m ↦ (hlow m).1.isUnit)
  have hΓ_norm : ∀ m : ℕ, ‖Γ m‖ ≤ (c - δ)⁻¹ := fun m ↦ by
    rw [(hshad m).1]
    exact (hlow m).2
  have hAm_props : ∀ m : ℕ, (A m).PosDef ∧ ‖(A m)⁻¹‖ ≤ c⁻¹ := fun m ↦
    posDef_and_l2_opNorm_inv_le_of_coercive (hA_symm m) hc (hA_coercive m)
  have hE_bound : ∀ m : ℕ, ‖invError (Γ m) (A m)‖ ≤ (c - δ)⁻¹ * δ * lam ^ m := by
    intro m
    have htraj := invError_rlsr2_trajectory_eq Q A Γ hlam0.ne' hA_step hΓ_step hΓ0_unit m
      (fun j _ ↦ (hshad j).2.2)
    rw [htraj.2.2.1, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0.le m)]
    calc
      lam ^ m * ‖Γ m * ((Γ 0)⁻¹ - A 0)‖
          ≤ lam ^ m * (‖Γ m‖ * δ) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (pow_nonneg hlam0.le m)
      _ ≤ lam ^ m * ((c - δ)⁻¹ * δ) := by gcongr; exact hΓ_norm m
      _ = (c - δ)⁻¹ * δ * lam ^ m := by ring
  have hG_bound : ∀ m : ℕ, ‖Γ m - (A m)⁻¹‖ ≤ (c - δ)⁻¹ * c⁻¹ * δ * lam ^ m := by
    intro m
    have htraj := invError_rlsr2_trajectory_eq Q A Γ hlam0.ne' hA_step hΓ_step hΓ0_unit m
      (fun j _ ↦ (hshad j).2.2)
    rw [htraj.2.2.2 (hAm_props m).1.isUnit, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0.le m)]
    have hdiff : ‖A 0 - (Γ 0)⁻¹‖ = δ := by rw [← neg_sub, norm_neg]
    calc
      lam ^ m * ‖Γ m * (A 0 - (Γ 0)⁻¹) * (A m)⁻¹‖
          ≤ lam ^ m * (‖Γ m * (A 0 - (Γ 0)⁻¹)‖ * ‖(A m)⁻¹‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (pow_nonneg hlam0.le m)
      _ ≤ lam ^ m * ((‖Γ m‖ * δ) * c⁻¹) := by
            gcongr
            · rw [← hdiff]
              exact norm_mul_le _ _
            · exact (hAm_props m).2
      _ ≤ lam ^ m * (((c - δ)⁻¹ * δ) * c⁻¹) := by gcongr; exact hΓ_norm m
      _ = (c - δ)⁻¹ * c⁻¹ * δ * lam ^ m := by ring
  have hpow : Filter.Tendsto (fun m : ℕ ↦ lam ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1
  refine ⟨fun m ↦ ⟨(hAm_props m).1, (hshad m).2.1, (hshad m).2.2⟩, hE_bound, hG_bound, ?_, ?_⟩
  · refine tendsto_matrix_zero_of_l2_opNorm (squeeze_zero (fun _ ↦ norm_nonneg _) hE_bound ?_)
    simpa using hpow.const_mul ((c - δ)⁻¹ * δ)
  · refine tendsto_matrix_zero_of_l2_opNorm (squeeze_zero (fun _ ↦ norm_nonneg _) hG_bound ?_)
    simpa using hpow.const_mul ((c - δ)⁻¹ * c⁻¹ * δ)

/-- **Exponential convergence of RLSR2 parameters `θ m → θ_star` from approximate inverse `Γ₀`**
(Section 1, lines 175–180; Section 4.2):
under the hypotheses of `tendsto_rlsr2GainStep_invError_zero` and exact augmented outputs
`yTilde (j + 1) = (Q (j + 1))ᵀ *ᵥ θ_star`,
`‖WithLp.toLp 2 (paramError (θ m) θ_star)‖` is bounded by
`(c - ‖(Γ₀)⁻¹ - A₀‖)⁻¹ * ‖(Γ₀)⁻¹‖ * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖ * λ ^ m`
and `θ m → θ_star` as `m → ∞`. -/
theorem tendsto_rlsr2_param_of_approx_inv (Q : ℕ → Matrix n (Fin 2) ℝ)
    (yTilde : ℕ → Fin 2 → ℝ) (θ_star : n → ℝ) (A Γ : ℕ → Matrix n n ℝ) (θ : ℕ → n → ℝ)
    {lam c : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hA0 : (A 0).IsHermitian)
    (hA_coercive : ∀ m : ℕ, ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A m *ᵥ x))
    (hA_step : ∀ j : ℕ, A (j + 1) = lam • A j + Q (j + 1) * rankTwoSignMatrix * (Q (j + 1))ᵀ)
    (hΓ_step : ∀ j : ℕ, Γ (j + 1) = rlsr2GainStep (Γ j) (Q (j + 1)) lam)
    (hy : ∀ j : ℕ, yTilde (j + 1) = (Q (j + 1))ᵀ *ᵥ θ_star)
    (hθ_step : ∀ j : ℕ,
      θ (j + 1) = rlsr2AugmentedParamStep (θ j) (Γ j) (Q (j + 1)) (yTilde (j + 1)) lam)
    (hΓ0_symm : (Γ 0).IsHermitian) (hΓ0_unit : IsUnit (Γ 0))
    (hinit : ‖(Γ 0)⁻¹ - A 0‖ < c) :
    (∀ m : ℕ,
      ‖WithLp.toLp 2 (paramError (θ m) θ_star)‖ ≤
        (c - ‖(Γ 0)⁻¹ - A 0‖)⁻¹ * ‖(Γ 0)⁻¹‖ * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖ *
          lam ^ m) ∧
      Filter.Tendsto θ Filter.atTop (nhds θ_star) := by
  set δ : ℝ := ‖(Γ 0)⁻¹ - A 0‖
  have hc_sub : 0 < c - δ := sub_pos.mpr hinit
  have hA_symm : ∀ m : ℕ, (A m).IsHermitian := isHermitian_rankTwo_step Q lam hA0 hA_step
  have hlow : ∀ m : ℕ,
      (A m + lam ^ m • ((Γ 0)⁻¹ - A 0)).PosDef ∧
        ‖(A m + lam ^ m • ((Γ 0)⁻¹ - A 0))⁻¹‖ ≤ (c - δ)⁻¹ := fun m ↦
    shadow_coercive_posDef hlam0 hlam1 hc_sub (hA_symm m) hA0 hΓ0_symm (hA_coercive m) m
  have hshad := rlsr2_shadow_inv_eq_and_unit Q A Γ hlam0.ne' hA_step hΓ_step hΓ0_unit
    (fun m ↦ (hlow m).1.isUnit)
  have hbound : ∀ m : ℕ,
      ‖WithLp.toLp 2 (paramError (θ m) θ_star)‖ ≤
        (c - δ)⁻¹ * ‖(Γ 0)⁻¹‖ * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖ * lam ^ m := by
    intro m
    have hθeq := paramError_rlsr2Augmented_trajectory_eq Q yTilde θ_star Γ θ hlam0.ne' hy hΓ_step
      hθ_step hΓ0_unit m (fun j _ ↦ (hshad j).2.2)
    have hlp : WithLp.toLp 2 (paramError (θ m) θ_star) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (lam ^ m • (Γ m * (Γ 0)⁻¹))
          (WithLp.toLp 2 (paramError (θ 0) θ_star)) :=
      WithLp.ofLp_injective 2 hθeq
    rw [hlp]
    have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (lam ^ m • (Γ m * (Γ 0)⁻¹))).le_opNorm
      (WithLp.toLp 2 (paramError (θ 0) θ_star))
    rw [Matrix.l2_opNorm_toEuclideanCLM, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hlam0.le m)] at hop
    have hΓm_le : ‖Γ m‖ ≤ (c - δ)⁻¹ := by
      rw [(hshad m).1]
      exact (hlow m).2
    refine hop.trans ?_
    have hmul_le : lam ^ m * ‖Γ m * (Γ 0)⁻¹‖ ≤ (c - δ)⁻¹ * ‖(Γ 0)⁻¹‖ * lam ^ m := by
      calc
        lam ^ m * ‖Γ m * (Γ 0)⁻¹‖ ≤ lam ^ m * (‖Γ m‖ * ‖(Γ 0)⁻¹‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (pow_nonneg hlam0.le m)
        _ ≤ lam ^ m * ((c - δ)⁻¹ * ‖(Γ 0)⁻¹‖) := by gcongr
        _ = (c - δ)⁻¹ * ‖(Γ 0)⁻¹‖ * lam ^ m := by ring
    calc
      lam ^ m * ‖Γ m * (Γ 0)⁻¹‖ * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖
          ≤ ((c - δ)⁻¹ * ‖(Γ 0)⁻¹‖ * lam ^ m) * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖ :=
            mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)
      _ = (c - δ)⁻¹ * ‖(Γ 0)⁻¹‖ * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖ * lam ^ m := by ring
  refine ⟨hbound, tendsto_pi_of_l2_paramError (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)⟩
  have hpow : Filter.Tendsto (fun m : ℕ ↦ lam ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1
  simpa using hpow.const_mul
    ((c - δ)⁻¹ * ‖(Γ 0)⁻¹‖ * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖)

/-- **Moving-window specialization of approximate-inverse RLSR2 convergence**:
when `1 ≤ w`, `0 < λ < 1`, `infoMatrix φ w lam (k₀ + m)` is uniformly coercive with constant
`c > 0`, `y` follows exact linear measurements `φ t ⬝ᵥ θ_star` at `k₀ + j + 1` and `k₀ + j + 1 - w`,
and symmetric invertible `Γ₀` satisfies `‖(Γ₀)⁻¹ - infoMatrix φ w lam k₀‖ < c`, then the standard
`rlsr2GainStep`/`rlsr2ParamStep` trajectory satisfies `invError → 0`, `Γ m - A_{k₀+m}⁻¹ → 0`,
and `θ m → θ_star` exponentially as `m → ∞`. -/
theorem tendsto_rlsr2_infoMatrix_of_approx_inv (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w : ℕ}
    (hw : 1 ≤ w) {lam c : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc : 0 < c) (k₀ : ℤ)
    (θ_star : n → ℝ) (Γ : ℕ → Matrix n n ℝ) (θ : ℕ → n → ℝ)
    (hA_coercive : ∀ m : ℕ, ∀ x : n → ℝ,
      c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (infoMatrix φ w lam (k₀ + (m : ℤ)) *ᵥ x))
    (hΓ_step : ∀ j : ℕ,
      Γ (j + 1) = rlsr2GainStep (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ))) lam)
    (hθ_step : ∀ j : ℕ,
      θ (j + 1) = rlsr2ParamStep (θ j) (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ)))
        (rankTwoRhsUpdate φ y w lam (k₀ + (j + 1 : ℕ))) lam)
    (hy : ∀ j : ℕ,
      y (k₀ + ((j + 1 : ℕ) : ℤ)) = φ (k₀ + ((j + 1 : ℕ) : ℤ)) ⬝ᵥ θ_star ∧
        y (k₀ + ((j + 1 : ℕ) : ℤ) - (w : ℤ)) = φ (k₀ + ((j + 1 : ℕ) : ℤ) - (w : ℤ)) ⬝ᵥ θ_star)
    (hΓ0_symm : (Γ 0).IsHermitian) (hΓ0_unit : IsUnit (Γ 0))
    (hinit : ‖(Γ 0)⁻¹ - infoMatrix φ w lam k₀‖ < c) :
    Filter.Tendsto (fun m : ℕ ↦ invError (Γ m) (infoMatrix φ w lam (k₀ + (m : ℤ))))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun m : ℕ ↦ Γ m - (infoMatrix φ w lam (k₀ + (m : ℤ)))⁻¹)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto θ Filter.atTop (nhds θ_star) := by
  let Q : ℕ → Matrix n (Fin 2) ℝ := fun m ↦ rankTwoRegMatrix φ w lam (k₀ + (m : ℤ))
  let A : ℕ → Matrix n n ℝ := fun m ↦ infoMatrix φ w lam (k₀ + (m : ℤ))
  let yTilde : ℕ → Fin 2 → ℝ := fun m ↦ augmentedOutput y w lam (k₀ + (m : ℤ))
  have hA0 : (A 0).IsHermitian := isHermitian_infoMatrix φ w lam (k₀ + (0 : ℕ))
  have hA_step : ∀ j : ℕ,
      A (j + 1) = lam • A j + Q (j + 1) * rankTwoSignMatrix * (Q (j + 1))ᵀ := fun j ↦ by
    have hk : k₀ + ((j + 1 : ℕ) : ℤ) - 1 = k₀ + (j : ℤ) := by push_cast; ring
    have heq := infoMatrix_eq_rankTwoUpdate φ hw hlam0.le (k₀ + ((j + 1 : ℕ) : ℤ))
    rw [hk] at heq
    exact heq
  have hG := tendsto_rlsr2GainStep_invError_zero Q A Γ hlam0 hlam1 hc hA0 hA_coercive hA_step
    hΓ_step hΓ0_symm hΓ0_unit (by simpa [A] using hinit)
  have hy' : ∀ j : ℕ, yTilde (j + 1) = (Q (j + 1))ᵀ *ᵥ θ_star := fun j ↦
    augmentedOutput_eq_rankTwoRegMatrix_transpose_mulVec φ y w lam (k₀ + ((j + 1 : ℕ) : ℤ))
      θ_star (hy j).1 (hy j).2
  have hθ_step' : ∀ j : ℕ,
      θ (j + 1) = rlsr2AugmentedParamStep (θ j) (Γ j) (Q (j + 1)) (yTilde (j + 1)) lam := by
    intro j
    have hSj : IsUnit (capacitanceMatrix (Γ j) (Q (j + 1)) lam) := (hG.1 j).2.2
    rw [hθ_step j]
    exact rlsr2ParamStep_eq_rlsr2AugmentedParamStep_rankTwo φ y w (k₀ + ((j + 1 : ℕ) : ℤ))
      (θ j) (Γ j) hlam0 hSj
  have hP := tendsto_rlsr2_param_of_approx_inv Q yTilde θ_star A Γ θ hlam0 hlam1 hA0
    hA_coercive hA_step hΓ_step hy' hθ_step' hΓ0_symm hΓ0_unit (by simpa [A] using hinit)
  exact ⟨hG.2.2.2.1, hG.2.2.2.2, hP.2⟩

omit [Fintype n] [DecidableEq n] in
private lemma rankOneTruncRegMatrix_mul_sign_mul_transpose (v : n → ℝ) :
    rankOneTruncRegMatrix v * rankTwoSignMatrix * (rankOneTruncRegMatrix v)ᵀ =
      Matrix.vecMulVec v v := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rankTwoSignMatrix_apply,
    Fin.sum_univ_two, Matrix.vecMulVec_apply, rankOneTruncRegMatrix_apply_zero,
    rankOneTruncRegMatrix_apply_one]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [h01, h10]

omit [DecidableEq n] in
private lemma rlsr1ParamStep_eq_rlsr2Augmented (θ θ_star : n → ℝ) (Γ : Matrix n n ℝ)
    (v : n → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (hden : lam + v ⬝ᵥ (Γ *ᵥ v) ≠ 0) :
    rlsr1ParamStep θ Γ v (v ⬝ᵥ θ_star) lam =
      rlsr2AugmentedParamStep θ Γ (rankOneTruncRegMatrix v)
        ((rankOneTruncRegMatrix v)ᵀ *ᵥ θ_star) lam := by
  classical
  have hS : IsUnit (capacitanceMatrix Γ (rankOneTruncRegMatrix v) lam) :=
    (isUnit_capacitanceMatrix_trunc_iff Γ v hlam).mpr hden
  have hrhs : ((rankOneTruncRegMatrix v * rankTwoSignMatrix) *ᵥ
      ((rankOneTruncRegMatrix v)ᵀ *ᵥ θ_star)) = (v ⬝ᵥ θ_star) • v := by
    rw [Matrix.mulVec_mulVec, rankOneTruncRegMatrix_mul_sign_mul_transpose]
    ext i
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, mul_comm (v i)]
  rw [← rlsr2ParamStep_trunc_eq_rlsr1ParamStep θ Γ v (v ⬝ᵥ θ_star) hlam hden, ← hrhs]
  exact rlsr2ParamStep_eq_rlsr2AugmentedParamStep θ Γ (rankOneTruncRegMatrix v) _ hlam hS

/-- **Explicit closed-form error evaluation for rank-one RLS** (Eqs. (6)–(7), line 377):
for **any** positive-definite `Γ₀` and `0 < λ`, positive definiteness of `Γ m` and positivity of
the capacitance denominator `λ + φ_{m+1}ᵀ Γ m φ_{m+1}` persist automatically at every step, and
- `(Γ m)⁻¹ - A m = lam ^ m • ((Γ 0)⁻¹ - A 0)`,
- `invError (Γ m) (A m) = lam ^ m • (Γ m * ((Γ 0)⁻¹ - A 0))`, and
- `paramError (θ m) θ_star = (lam ^ m • (Γ m * (Γ 0)⁻¹)) *ᵥ paramError (θ 0) θ_star`. -/
theorem invError_rlsr1_trajectory_eq (φ : ℕ → n → ℝ) (A Γ : ℕ → Matrix n n ℝ)
    (θ : ℕ → n → ℝ) (θ_star : n → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hA_step : ∀ j : ℕ, A (j + 1) = lam • A j + Matrix.vecMulVec (φ (j + 1)) (φ (j + 1)))
    (hΓ_step : ∀ j : ℕ, Γ (j + 1) = rlsr1GainStep (Γ j) (φ (j + 1)) lam)
    (hθ_step : ∀ j : ℕ,
      θ (j + 1) = rlsr1ParamStep (θ j) (Γ j) (φ (j + 1)) (φ (j + 1) ⬝ᵥ θ_star) lam)
    (hΓ0 : (Γ 0).PosDef) (m : ℕ) :
    (Γ m).PosDef ∧
      lam + φ (m + 1) ⬝ᵥ (Γ m *ᵥ φ (m + 1)) ≠ 0 ∧
      (Γ m)⁻¹ - A m = lam ^ m • ((Γ 0)⁻¹ - A 0) ∧
      invError (Γ m) (A m) = lam ^ m • (Γ m * ((Γ 0)⁻¹ - A 0)) ∧
      paramError (θ m) θ_star = (lam ^ m • (Γ m * (Γ 0)⁻¹)) *ᵥ paramError (θ 0) θ_star := by
  set Q : ℕ → Matrix n (Fin 2) ℝ := fun j ↦ rankOneTruncRegMatrix (φ j)
  have hQ_step : ∀ j : ℕ, A (j + 1) = lam • A j + Q (j + 1) * rankTwoSignMatrix * (Q (j + 1))ᵀ :=
    fun j ↦ by simpa [Q, rankOneTruncRegMatrix_mul_sign_mul_transpose] using hA_step j
  have hΓ_r2 : ∀ j : ℕ, Γ (j + 1) = rlsr2GainStep (Γ j) (Q (j + 1)) lam := fun j ↦ by
    rw [hΓ_step j, rlsr2GainStep_trunc_eq_rlsr1GainStep _ _ hlam.ne']
  have hpd : ∀ j : ℕ,
      (Γ j).PosDef ∧ lam + φ (j + 1) ⬝ᵥ (Γ j *ᵥ φ (j + 1)) ≠ 0 ∧
        IsUnit (capacitanceMatrix (Γ j) (Q (j + 1)) lam) := by
    intro j
    induction j with
    | zero =>
      have hnn : 0 ≤ φ 1 ⬝ᵥ (Γ 0 *ᵥ φ 1) := hΓ0.posSemidef.dotProduct_mulVec_nonneg (φ 1)
      have hne : lam + φ 1 ⬝ᵥ (Γ 0 *ᵥ φ 1) ≠ 0 := by linarith
      exact ⟨hΓ0, hne, (isUnit_capacitanceMatrix_trunc_iff (Γ 0) (φ 1) hlam.ne').mpr hne⟩
    | succ j ih =>
      have hstep := isUnit_rlsr2GainStep (Γ j) (Q (j + 1)) hlam.ne' ih.1.isUnit ih.2.2
      rw [← hΓ_r2 j] at hstep
      have hpsd : (Matrix.vecMulVec (φ (j + 1)) (φ (j + 1))).PosSemidef := by
        simpa using Matrix.posSemidef_vecMulVec_self_star (φ (j + 1))
      have hinv_pd : (Γ (j + 1))⁻¹.PosDef := by
        rw [hstep.2, rankOneTruncRegMatrix_mul_sign_mul_transpose]
        exact (ih.1.inv.smul hlam).add_posSemidef hpsd
      have hΓsucc_pd : (Γ (j + 1)).PosDef := by
        have hinv2 := hinv_pd.inv
        rwa [Matrix.nonsing_inv_nonsing_inv (Γ (j + 1))
          ((Matrix.isUnit_iff_isUnit_det _).mp hstep.1)] at hinv2
      have hnn : 0 ≤ φ (j + 2) ⬝ᵥ (Γ (j + 1) *ᵥ φ (j + 2)) :=
        hΓsucc_pd.posSemidef.dotProduct_mulVec_nonneg (φ (j + 2))
      have hne : lam + φ (j + 2) ⬝ᵥ (Γ (j + 1) *ᵥ φ (j + 2)) ≠ 0 := by linarith
      exact ⟨hΓsucc_pd, hne,
        (isUnit_capacitanceMatrix_trunc_iff (Γ (j + 1)) (φ (j + 2)) hlam.ne').mpr hne⟩
  have htraj := invError_rlsr2_trajectory_eq Q A Γ hlam.ne' hQ_step hΓ_r2 hΓ0.isUnit m
    (fun j _ ↦ (hpd j).2.2)
  have hθ_r2 : ∀ j : ℕ,
      θ (j + 1) = rlsr2AugmentedParamStep (θ j) (Γ j) (Q (j + 1)) ((Q (j + 1))ᵀ *ᵥ θ_star) lam :=
    fun j ↦ by
      rw [hθ_step j]
      exact rlsr1ParamStep_eq_rlsr2Augmented (θ j) θ_star (Γ j) (φ (j + 1)) hlam.ne' (hpd j).2.1
  have hptraj := paramError_rlsr2Augmented_trajectory_eq Q (fun j ↦ (Q j)ᵀ *ᵥ θ_star) θ_star Γ θ
    hlam.ne' (fun _ ↦ rfl) hΓ_r2 hθ_r2 hΓ0.isUnit m (fun j _ ↦ (hpd j).2.2)
  exact ⟨(hpd m).1, (hpd m).2.1, htraj.2.1, htraj.2.2.1, hptraj⟩

/-- **Unconditional approximate-inverse convergence of rank-one RLS** (Section 4.2, line 377):
for **any** positive-definite `Γ₀` (with no initial closeness assumption), if `0 < λ < 1`, `A₀`
is Hermitian, and `A m` satisfies uniform coercivity `c (x ⬝ᵥ x) ≤ x ⬝ᵥ (A m *ᵥ x)` (`c > 0`),
then `invError (Γ m) (A m) → 0`, `Γ m - (A m)⁻¹ → 0`, and `θ m → θ_star` exponentially as
`m → ∞`. -/
theorem tendsto_rlsr1_invError_and_paramError (φ : ℕ → n → ℝ) (A Γ : ℕ → Matrix n n ℝ)
    (θ : ℕ → n → ℝ) (θ_star : n → ℝ) {lam c : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hc : 0 < c) (hA0 : (A 0).IsHermitian)
    (hA_coercive : ∀ m : ℕ, ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A m *ᵥ x))
    (hA_step : ∀ j : ℕ, A (j + 1) = lam • A j + Matrix.vecMulVec (φ (j + 1)) (φ (j + 1)))
    (hΓ_step : ∀ j : ℕ, Γ (j + 1) = rlsr1GainStep (Γ j) (φ (j + 1)) lam)
    (hθ_step : ∀ j : ℕ,
      θ (j + 1) = rlsr1ParamStep (θ j) (Γ j) (φ (j + 1)) (φ (j + 1) ⬝ᵥ θ_star) lam)
    (hΓ0 : (Γ 0).PosDef) :
    Filter.Tendsto (fun m : ℕ ↦ invError (Γ m) (A m)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun m : ℕ ↦ Γ m - (A m)⁻¹) Filter.atTop (nhds 0) ∧
      Filter.Tendsto θ Filter.atTop (nhds θ_star) := by
  set Q : ℕ → Matrix n (Fin 2) ℝ := fun j ↦ rankOneTruncRegMatrix (φ j)
  have hQ_step : ∀ j : ℕ, A (j + 1) = lam • A j + Q (j + 1) * rankTwoSignMatrix * (Q (j + 1))ᵀ :=
    fun j ↦ by simpa [Q, rankOneTruncRegMatrix_mul_sign_mul_transpose] using hA_step j
  have hA_symm : ∀ m : ℕ, (A m).IsHermitian := isHermitian_rankTwo_step Q lam hA0 hQ_step
  have hAm_props : ∀ m : ℕ, (A m).PosDef ∧ ‖(A m)⁻¹‖ ≤ c⁻¹ := fun m ↦
    posDef_and_l2_opNorm_inv_le_of_coercive (hA_symm m) hc (hA_coercive m)
  set δ : ℝ := ‖(Γ 0)⁻¹ - A 0‖
  have hpow : Filter.Tendsto (fun m : ℕ ↦ lam ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → lam ^ m * δ ≤ c / 2 := by
    have hpowδ : Filter.Tendsto (fun m : ℕ ↦ lam ^ m * δ) Filter.atTop (nhds 0) := by
      simpa using hpow.mul_const δ
    have hev : ∀ᶠ m : ℕ in Filter.atTop, lam ^ m * δ < c / 2 :=
      hpowδ.eventually (gt_mem_nhds (half_pos hc))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
    exact ⟨M, fun m hm ↦ (hM m hm).le⟩
  have hΓ_bound : ∀ m : ℕ, M ≤ m → ‖Γ m‖ ≤ (c / 2)⁻¹ := by
    intro m hm
    have htraj := invError_rlsr1_trajectory_eq φ A Γ θ θ_star hlam0 hA_step hΓ_step hθ_step hΓ0 m
    have hΓm_pd := htraj.1
    have hinv_eq : (Γ m)⁻¹ = A m + lam ^ m • ((Γ 0)⁻¹ - A 0) := by
      rw [add_comm]
      exact eq_add_of_sub_eq htraj.2.2.1
    have hinv_symm : ((Γ m)⁻¹).IsHermitian := hΓm_pd.inv.isHermitian
    have hlow : ∀ x : n → ℝ, (c / 2) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((Γ m)⁻¹ *ᵥ x) := by
      intro x
      have h1 := hA_coercive m x
      have h2 := dotProduct_mulVec_abs_le_l2_opNorm ((Γ 0)⁻¹ - A 0) x
      have hneg : -(δ * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (((Γ 0)⁻¹ - A 0) *ᵥ x) := (abs_le.mp h2).1
      have hpow_nn : 0 ≤ lam ^ m := pow_nonneg hlam0.le m
      have hxx : 0 ≤ x ⬝ᵥ x := by
        rw [dotProduct]
        exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      have hstep : -(lam ^ m * δ * (x ⬝ᵥ x)) ≤ lam ^ m * (x ⬝ᵥ (((Γ 0)⁻¹ - A 0) *ᵥ x)) := by
        nlinarith
      have hM_le : lam ^ m * δ * (x ⬝ᵥ x) ≤ (c / 2) * (x ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_right (hM m hm) hxx
      rw [hinv_eq, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      linarith
    have hcoer := posDef_and_l2_opNorm_inv_le_of_coercive hinv_symm (half_pos hc) hlow
    have hinv2 : (Γ m)⁻¹⁻¹ = Γ m :=
      Matrix.nonsing_inv_nonsing_inv (Γ m) ((Matrix.isUnit_iff_isUnit_det _).mp hΓm_pd.isUnit)
    simpa only [hinv2] using hcoer.2
  have hE_ev : ∀ m : ℕ, M ≤ m → ‖invError (Γ m) (A m)‖ ≤ (c / 2)⁻¹ * δ * lam ^ m := by
    intro m hm
    have htraj := invError_rlsr1_trajectory_eq φ A Γ θ θ_star hlam0 hA_step hΓ_step hθ_step hΓ0 m
    rw [htraj.2.2.2.1, norm_smul, Real.norm_of_nonneg (pow_nonneg hlam0.le m)]
    calc
      lam ^ m * ‖Γ m * ((Γ 0)⁻¹ - A 0)‖ ≤ lam ^ m * (‖Γ m‖ * δ) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (pow_nonneg hlam0.le m)
      _ ≤ lam ^ m * ((c / 2)⁻¹ * δ) := by gcongr; exact hΓ_bound m hm
      _ = (c / 2)⁻¹ * δ * lam ^ m := by ring
  have hG_ev : ∀ m : ℕ, M ≤ m → ‖Γ m - (A m)⁻¹‖ ≤ (c / 2)⁻¹ * c⁻¹ * δ * lam ^ m := by
    intro m hm
    have hAm_unit := (hAm_props m).1.isUnit
    have hAm_det := (Matrix.isUnit_iff_isUnit_det (A m)).mp hAm_unit
    have hdiff_eq : Γ m - (A m)⁻¹ = -(invError (Γ m) (A m) * (A m)⁻¹) := by
      rw [invError_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (A m) hAm_det, Matrix.mul_one]
      abel
    rw [hdiff_eq, norm_neg]
    calc
      ‖invError (Γ m) (A m) * (A m)⁻¹‖ ≤ ‖invError (Γ m) (A m)‖ * ‖(A m)⁻¹‖ := norm_mul_le _ _
      _ ≤ ((c / 2)⁻¹ * δ * lam ^ m) * c⁻¹ := mul_le_mul (hE_ev m hm) (hAm_props m).2
            (norm_nonneg _) (mul_nonneg (mul_nonneg (inv_nonneg.mpr (half_pos hc).le)
              (norm_nonneg _)) (pow_nonneg hlam0.le m))
      _ = (c / 2)⁻¹ * c⁻¹ * δ * lam ^ m := by ring
  have hP_ev : ∀ m : ℕ, M ≤ m →
      ‖WithLp.toLp 2 (paramError (θ m) θ_star)‖ ≤
        (c / 2)⁻¹ * ‖(Γ 0)⁻¹‖ * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖ * lam ^ m := by
    intro m hm
    have htraj := invError_rlsr1_trajectory_eq φ A Γ θ θ_star hlam0 hA_step hΓ_step hθ_step hΓ0 m
    have hlp : WithLp.toLp 2 (paramError (θ m) θ_star) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (lam ^ m • (Γ m * (Γ 0)⁻¹))
          (WithLp.toLp 2 (paramError (θ 0) θ_star)) :=
      WithLp.ofLp_injective 2 htraj.2.2.2.2
    rw [hlp]
    have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) (lam ^ m • (Γ m * (Γ 0)⁻¹))).le_opNorm
      (WithLp.toLp 2 (paramError (θ 0) θ_star))
    rw [Matrix.l2_opNorm_toEuclideanCLM, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hlam0.le m)] at hop
    refine hop.trans ?_
    have hmul_le : lam ^ m * ‖Γ m * (Γ 0)⁻¹‖ ≤ (c / 2)⁻¹ * ‖(Γ 0)⁻¹‖ * lam ^ m := by
      calc
        lam ^ m * ‖Γ m * (Γ 0)⁻¹‖ ≤ lam ^ m * (‖Γ m‖ * ‖(Γ 0)⁻¹‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (pow_nonneg hlam0.le m)
        _ ≤ lam ^ m * ((c / 2)⁻¹ * ‖(Γ 0)⁻¹‖) := by gcongr; exact hΓ_bound m hm
        _ = (c / 2)⁻¹ * ‖(Γ 0)⁻¹‖ * lam ^ m := by ring
    calc
      lam ^ m * ‖Γ m * (Γ 0)⁻¹‖ * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖
          ≤ ((c / 2)⁻¹ * ‖(Γ 0)⁻¹‖ * lam ^ m) * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖ :=
            mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)
      _ = (c / 2)⁻¹ * ‖(Γ 0)⁻¹‖ * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖ * lam ^ m := by ring
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_matrix_zero_of_l2_opNorm
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨M, hE_ev⟩))
    simpa using hpow.const_mul ((c / 2)⁻¹ * δ)
  · refine tendsto_matrix_zero_of_l2_opNorm
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨M, hG_ev⟩))
    simpa using hpow.const_mul ((c / 2)⁻¹ * c⁻¹ * δ)
  · refine tendsto_pi_of_l2_paramError
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨M, hP_ev⟩))
    simpa using hpow.const_mul
      ((c / 2)⁻¹ * ‖(Γ 0)⁻¹‖ * ‖WithLp.toLp 2 (paramError (θ 0) θ_star)‖)

end SpectralConvergence

end ExplicitErrorAndConvergence

/-! ### Lyapunov stability and error bounds (Eq. (14)) -/

section LyapunovStability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Key algebraic identity behind Eq. (14)**:
when `invError Γ A_prev = 0`, `IsUnit (capacitanceMatrix Γ Q lam)`, and
`A = lam • A_prev + Q * D * Qᵀ`, `A * (1 - Γ * Q * S⁻¹ * Qᵀ) = lam • A_prev`. -/
theorem mat_mul_one_sub_gain_eq (Γ A_prev A : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ) (lam : ℝ)
    (hE : invError Γ A_prev = 0) (hS : IsUnit (capacitanceMatrix Γ Q lam))
    (hA : A = lam • A_prev + Q * rankTwoSignMatrix * Qᵀ) :
    A * (1 - Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ) = lam • A_prev := by
  set S := capacitanceMatrix Γ Q lam
  have hGA : Γ * A_prev = 1 := (sub_eq_zero.mp (invError_def Γ A_prev ▸ hE)).symm
  have hAG : A_prev * Γ = 1 := mul_eq_one_comm.mp hGA
  have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hQGQ : Qᵀ * Γ * Q = S - lam • rankTwoSignMatrix := by
    rw [show S = capacitanceMatrix Γ Q lam from rfl, capacitanceMatrix_def]
    abel
  have hQterm : (Q * rankTwoSignMatrix * Qᵀ) * (Γ * Q * S⁻¹ * Qᵀ) =
      Q * rankTwoSignMatrix * Qᵀ - lam • (Q * S⁻¹ * Qᵀ) := by
    calc
      (Q * rankTwoSignMatrix * Qᵀ) * (Γ * Q * S⁻¹ * Qᵀ)
          = Q * rankTwoSignMatrix * ((Qᵀ * Γ * Q) * S⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * rankTwoSignMatrix * ((S - lam • rankTwoSignMatrix) * S⁻¹) * Qᵀ := by rw [hQGQ]
      _ = Q * rankTwoSignMatrix * (1 - lam • (rankTwoSignMatrix * S⁻¹)) * Qᵀ := by
            rw [Matrix.sub_mul, Matrix.mul_nonsing_inv S hSdet, Matrix.smul_mul]
      _ = Q * rankTwoSignMatrix * Qᵀ -
            lam • (Q * (rankTwoSignMatrix * rankTwoSignMatrix) * S⁻¹ * Qᵀ) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
      _ = Q * rankTwoSignMatrix * Qᵀ - lam • (Q * S⁻¹ * Qᵀ) := by
            rw [rankTwoSignMatrix_mul_self, Matrix.mul_one]
  calc
    A * (1 - Γ * Q * S⁻¹ * Qᵀ)
        = (lam • A_prev + Q * rankTwoSignMatrix * Qᵀ) -
            (lam • ((A_prev * Γ) * Q * S⁻¹ * Qᵀ) +
              (Q * rankTwoSignMatrix * Qᵀ) * (Γ * Q * S⁻¹ * Qᵀ)) := by
          rw [hA, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
    _ = (lam • A_prev + Q * rankTwoSignMatrix * Qᵀ) -
          (lam • (Q * S⁻¹ * Qᵀ) + (Q * rankTwoSignMatrix * Qᵀ - lam • (Q * S⁻¹ * Qᵀ))) := by
          rw [hAG, Matrix.one_mul, hQterm]
    _ = lam • A_prev := by abel

/-- **Lyapunov first difference identity** (Eq. (14)):
when `A_prev` is symmetric, `invError Γ A_prev = 0`, `IsUnit (capacitanceMatrix Γ Q lam)`, and
`A = lam • A_prev + Q * D * Qᵀ`,
`V_next - V_prev = -lam * (θ_err ⬝ᵥ ((Q * S⁻¹ * Qᵀ) *ᵥ θ_err)) - (1 - lam) * V_prev`. -/
theorem lyapunovFn_step_sub (Γ A_prev A : Matrix n n ℝ) (Q : Matrix n (Fin 2) ℝ)
    (θ_err : n → ℝ) (lam : ℝ) (hAp_symm : A_prev.IsHermitian)
    (hE : invError Γ A_prev = 0) (hS : IsUnit (capacitanceMatrix Γ Q lam))
    (hA : A = lam • A_prev + Q * rankTwoSignMatrix * Qᵀ) :
    lyapunovFn A ((1 - Γ * Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ) *ᵥ θ_err) -
        lyapunovFn A_prev θ_err =
      -lam * (θ_err ⬝ᵥ ((Q * (capacitanceMatrix Γ Q lam)⁻¹ * Qᵀ) *ᵥ θ_err)) -
        (1 - lam) * lyapunovFn A_prev θ_err := by
  set S := capacitanceMatrix Γ Q lam
  have hGA : Γ * A_prev = 1 := (sub_eq_zero.mp (invError_def Γ A_prev ▸ hE)).symm
  have hAt : A_prevᵀ = A_prev := by simpa [Matrix.IsHermitian] using hAp_symm
  have hΓ_symm : Γᵀ = Γ := by
    have hAinv : Γ = A_prev⁻¹ := Matrix.inv_eq_left_inv hGA |>.symm
    rw [hAinv, Matrix.transpose_nonsing_inv, hAt]
  have hΓtA : Γᵀ * A_prev = 1 := by rw [hΓ_symm, hGA]
  have hmul : A *ᵥ ((1 - Γ * Q * S⁻¹ * Qᵀ) *ᵥ θ_err) = lam • (A_prev *ᵥ θ_err) := by
    rw [Matrix.mulVec_mulVec, mat_mul_one_sub_gain_eq Γ A_prev A Q lam hE hS hA, Matrix.smul_mulVec]
  have hcross :
      ((Γ * Q * S⁻¹ * Qᵀ) *ᵥ θ_err) ⬝ᵥ (A_prev *ᵥ θ_err) =
        θ_err ⬝ᵥ ((Q * S⁻¹ * Qᵀ) *ᵥ θ_err) := by
    calc
      ((Γ * Q * S⁻¹ * Qᵀ) *ᵥ θ_err) ⬝ᵥ (A_prev *ᵥ θ_err)
          = (A_prev *ᵥ θ_err) ⬝ᵥ (Γ *ᵥ ((Q * S⁻¹ * Qᵀ) *ᵥ θ_err)) := by
            rw [dotProduct_comm]
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = ((Q * S⁻¹ * Qᵀ) *ᵥ θ_err) ⬝ᵥ (Γᵀ *ᵥ (A_prev *ᵥ θ_err)) :=
            (Matrix.dotProduct_transpose_mulVec Γ ((Q * S⁻¹ * Qᵀ) *ᵥ θ_err)
              (A_prev *ᵥ θ_err)).symm
      _ = ((Q * S⁻¹ * Qᵀ) *ᵥ θ_err) ⬝ᵥ θ_err := by
            rw [Matrix.mulVec_mulVec, hΓtA, Matrix.one_mulVec]
      _ = θ_err ⬝ᵥ ((Q * S⁻¹ * Qᵀ) *ᵥ θ_err) := dotProduct_comm _ _
  rw [lyapunovFn_def, lyapunovFn_def, hmul, Matrix.sub_mulVec, Matrix.one_mulVec, sub_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hcross]
  ring

/-- **Moving-window Lyapunov first difference identity** (Eq. (14)):
for `1 ≤ w`, `0 < λ`, `invError Γ A_{k-1} = 0`, invertible `capacitanceMatrix Γ Q_k lam`, and
exact measurements at `k` and `k - w`,
`V_k - V_{k-1} = -lam * (θ̃_{k-1} ⬝ᵥ (Q_k * S⁻¹ * Q_kᵀ *ᵥ θ̃_{k-1})) - (1 - lam) * V_{k-1}`. -/
theorem lyapunovFn_rlsr2_step_sub_infoMatrix (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w : ℕ}
    (hw : 1 ≤ w) {lam : ℝ} (hlam : 0 < lam) (k : ℤ) (θ θ_star : n → ℝ) (Γ : Matrix n n ℝ)
    (hE : invError Γ (infoMatrix φ w lam (k - 1)) = 0)
    (hS : IsUnit (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam))
    (hyk : y k = φ k ⬝ᵥ θ_star) (hykw : y (k - (w : ℤ)) = φ (k - (w : ℤ)) ⬝ᵥ θ_star) :
    lyapunovFn (infoMatrix φ w lam k)
          (paramError (rlsr2ParamStep θ Γ (rankTwoRegMatrix φ w lam k)
            (rankTwoRhsUpdate φ y w lam k) lam) θ_star) -
        lyapunovFn (infoMatrix φ w lam (k - 1)) (paramError θ θ_star) =
      -lam * (paramError θ θ_star ⬝ᵥ
          ((rankTwoRegMatrix φ w lam k *
              (capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam)⁻¹ *
                (rankTwoRegMatrix φ w lam k)ᵀ) *ᵥ paramError θ θ_star)) -
        (1 - lam) * lyapunovFn (infoMatrix φ w lam (k - 1)) (paramError θ θ_star) := by
  rw [paramError_rlsr2ParamStep_rankTwo φ y w hlam k θ θ_star Γ hS hyk hykw]
  exact lyapunovFn_step_sub Γ (infoMatrix φ w lam (k - 1)) (infoMatrix φ w lam k)
    (rankTwoRegMatrix φ w lam k) (paramError θ θ_star) lam
    (isHermitian_infoMatrix φ w lam (k - 1)) hE hS (infoMatrix_eq_rankTwoUpdate φ hw hlam.le k)

/-- **Exact-inverse gain trajectory without parameter constraints**:
starting from `Γ 0 = (infoMatrix φ w lam k₀)⁻¹`, if every `infoMatrix φ w lam (k₀ + j)` for
`j ≤ m` is invertible, then `Γ j = (infoMatrix φ w lam (k₀ + j))⁻¹` and `invError = 0` along the
entire trajectory (for arbitrary `θ 0`). -/
theorem rlsr2Gain_trajectory_eq_inv_infoMatrix (φ : ℤ → n → ℝ) {w : ℕ} (hw : 1 ≤ w)
    {lam : ℝ} (hlam : 0 < lam) (k₀ : ℤ) (Γ : ℕ → Matrix n n ℝ)
    (hΓ0 : Γ 0 = (infoMatrix φ w lam k₀)⁻¹)
    (hΓ_step : ∀ j : ℕ,
      Γ (j + 1) = rlsr2GainStep (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ))) lam)
    (m : ℕ) (hunit : ∀ j : ℕ, j ≤ m → IsUnit (infoMatrix φ w lam (k₀ + (j : ℤ)))) :
    Γ m = (infoMatrix φ w lam (k₀ + (m : ℤ)))⁻¹ ∧
      invError (Γ m) (infoMatrix φ w lam (k₀ + (m : ℤ))) = 0 := by
  have hΓeq : ∀ j : ℕ, j ≤ m → Γ j = (infoMatrix φ w lam (k₀ + (j : ℤ)))⁻¹ := by
    intro j hj
    induction j with
    | zero => simpa using hΓ0
    | succ j ih =>
      have hkprev : k₀ + (j : ℤ) = k₀ + ((j + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      have hAprev : IsUnit (infoMatrix φ w lam (k₀ + ((j + 1 : ℕ) : ℤ) - 1)) := by
        rw [← hkprev]
        exact hunit j (Nat.le_of_succ_le hj)
      have hAk : IsUnit (infoMatrix φ w lam (k₀ + ((j + 1 : ℕ) : ℤ))) := hunit (j + 1) hj
      rw [hΓ_step j, ih (Nat.le_of_succ_le hj), hkprev]
      exact (inv_infoMatrix_eq_rlsr2GainStep_of_isUnit φ hw hlam _ hAprev hAk).symm
  refine ⟨hΓeq m le_rfl, ?_⟩
  rw [hΓeq m le_rfl]
  exact invError_inv_self (hunit m le_rfl)

/-- **Multi-step exponential Lyapunov bound** (Section 4.2, line 386):
when `0 < λ`, `1 ≤ w`, `Γ 0 = A_{k₀}⁻¹`, `infoMatrix φ w lam (k₀ + j)` is invertible for `j ≤ m`,
`y` follows exact linear measurements on the steps, and `θ̃_jᵀ Q_{j+1} S_j⁻¹ Q_{j+1}ᵀ θ̃_j ≥ 0`
at each step `j < m`, the Lyapunov function satisfies `V_{k₀ + m} ≤ lam ^ m * V_{k₀}`. -/
theorem lyapunovFn_rlsr2_le (φ : ℤ → n → ℝ) (y : ℤ → ℝ) {w : ℕ} (hw : 1 ≤ w)
    {lam : ℝ} (hlam : 0 < lam) (k₀ : ℤ) (θ_star : n → ℝ) (Γ : ℕ → Matrix n n ℝ)
    (θ : ℕ → n → ℝ)
    (hΓ0 : Γ 0 = (infoMatrix φ w lam k₀)⁻¹)
    (hΓ_step : ∀ j : ℕ,
      Γ (j + 1) = rlsr2GainStep (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ))) lam)
    (hθ_step : ∀ j : ℕ,
      θ (j + 1) = rlsr2ParamStep (θ j) (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ)))
        (rankTwoRhsUpdate φ y w lam (k₀ + (j + 1 : ℕ))) lam)
    (m : ℕ) (hunit : ∀ j : ℕ, j ≤ m → IsUnit (infoMatrix φ w lam (k₀ + (j : ℤ))))
    (hy : ∀ j : ℕ, j < m →
      y (k₀ + ((j + 1 : ℕ) : ℤ)) = φ (k₀ + ((j + 1 : ℕ) : ℤ)) ⬝ᵥ θ_star ∧
        y (k₀ + ((j + 1 : ℕ) : ℤ) - (w : ℤ)) = φ (k₀ + ((j + 1 : ℕ) : ℤ) - (w : ℤ)) ⬝ᵥ θ_star)
    (hq : ∀ j : ℕ, j < m →
      0 ≤ paramError (θ j) θ_star ⬝ᵥ
        ((rankTwoRegMatrix φ w lam (k₀ + ((j + 1 : ℕ) : ℤ)) *
          (capacitanceMatrix (Γ j) (rankTwoRegMatrix φ w lam (k₀ + ((j + 1 : ℕ) : ℤ))) lam)⁻¹ *
            (rankTwoRegMatrix φ w lam (k₀ + ((j + 1 : ℕ) : ℤ)))ᵀ) *ᵥ
          paramError (θ j) θ_star)) :
    lyapunovFn (infoMatrix φ w lam (k₀ + (m : ℤ))) (paramError (θ m) θ_star) ≤
      lam ^ m * lyapunovFn (infoMatrix φ w lam k₀) (paramError (θ 0) θ_star) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun j hj ↦ hunit j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hy j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hq j (Nat.lt_succ_of_lt hj))
    have htraj_m := rlsr2Gain_trajectory_eq_inv_infoMatrix φ hw hlam k₀ Γ hΓ0 hΓ_step m
      (fun j hj ↦ hunit j (Nat.le_succ_of_le hj))
    have hkprev : k₀ + ((m + 1 : ℕ) : ℤ) - 1 = k₀ + (m : ℤ) := by push_cast; ring
    have hEm : invError (Γ m) (infoMatrix φ w lam (k₀ + ((m + 1 : ℕ) : ℤ) - 1)) = 0 := by
      rw [hkprev]
      exact htraj_m.2
    have hAprev : IsUnit (infoMatrix φ w lam (k₀ + ((m + 1 : ℕ) : ℤ) - 1)) := by
      rw [hkprev]
      exact hunit m (Nat.le_succ m)
    have hSm : IsUnit (capacitanceMatrix (Γ m)
        (rankTwoRegMatrix φ w lam (k₀ + ((m + 1 : ℕ) : ℤ))) lam) := by
      rw [htraj_m.1, ← hkprev]
      exact (isUnit_infoMatrix_iff_isUnit_capacitance φ hw hlam _ hAprev).mp (hunit (m + 1) le_rfl)
    have hdiff := lyapunovFn_rlsr2_step_sub_infoMatrix φ y hw hlam (k₀ + ((m + 1 : ℕ) : ℤ))
      (θ m) θ_star (Γ m) hEm hSm (hy m (Nat.lt_succ_self m)).1 (hy m (Nat.lt_succ_self m)).2
    rw [hkprev, ← hθ_step m] at hdiff
    have hqm := hq m (Nat.lt_succ_self m)
    have hstep_le :
        lyapunovFn (infoMatrix φ w lam (k₀ + ((m + 1 : ℕ) : ℤ))) (paramError (θ (m + 1)) θ_star) ≤
          lam * lyapunovFn (infoMatrix φ w lam (k₀ + (m : ℤ))) (paramError (θ m) θ_star) := by
      nlinarith
    calc
      lyapunovFn (infoMatrix φ w lam (k₀ + ((m + 1 : ℕ) : ℤ))) (paramError (θ (m + 1)) θ_star)
          ≤ lam * lyapunovFn (infoMatrix φ w lam (k₀ + (m : ℤ))) (paramError (θ m) θ_star) :=
            hstep_le
      _ ≤ lam * (lam ^ m * lyapunovFn (infoMatrix φ w lam k₀) (paramError (θ 0) θ_star)) :=
            mul_le_mul_of_nonneg_left hm hlam.le
      _ = lam ^ (m + 1) * lyapunovFn (infoMatrix φ w lam k₀) (paramError (θ 0) θ_star) := by
            rw [pow_succ']; ring

/-- **Euclidean parameter-error bound via `λ_min(A_k)`** (Section 4.2, line 386):
on a nonempty finite index type `n`, under the hypotheses of `lyapunovFn_rlsr2_le`,
`‖WithLp.toLp 2 (paramError (θ m) θ_star)‖ ≤ Real.sqrt (lam ^ m * V_{k₀} / λ_min(A_{k₀ + m}))`. -/
theorem l2_norm_paramError_le_sqrt_lyapunov [Nonempty n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ)
    {w : ℕ} (hw : 1 ≤ w) {lam : ℝ} (hlam : 0 < lam) (k₀ : ℤ) (θ_star : n → ℝ)
    (Γ : ℕ → Matrix n n ℝ) (θ : ℕ → n → ℝ)
    (hΓ0 : Γ 0 = (infoMatrix φ w lam k₀)⁻¹)
    (hΓ_step : ∀ j : ℕ,
      Γ (j + 1) = rlsr2GainStep (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ))) lam)
    (hθ_step : ∀ j : ℕ,
      θ (j + 1) = rlsr2ParamStep (θ j) (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ)))
        (rankTwoRhsUpdate φ y w lam (k₀ + (j + 1 : ℕ))) lam)
    (m : ℕ) (hunit : ∀ j : ℕ, j ≤ m → IsUnit (infoMatrix φ w lam (k₀ + (j : ℤ))))
    (hy : ∀ j : ℕ, j < m →
      y (k₀ + ((j + 1 : ℕ) : ℤ)) = φ (k₀ + ((j + 1 : ℕ) : ℤ)) ⬝ᵥ θ_star ∧
        y (k₀ + ((j + 1 : ℕ) : ℤ) - (w : ℤ)) = φ (k₀ + ((j + 1 : ℕ) : ℤ) - (w : ℤ)) ⬝ᵥ θ_star)
    (hq : ∀ j : ℕ, j < m →
      0 ≤ paramError (θ j) θ_star ⬝ᵥ
        ((rankTwoRegMatrix φ w lam (k₀ + ((j + 1 : ℕ) : ℤ)) *
          (capacitanceMatrix (Γ j) (rankTwoRegMatrix φ w lam (k₀ + ((j + 1 : ℕ) : ℤ))) lam)⁻¹ *
            (rankTwoRegMatrix φ w lam (k₀ + ((j + 1 : ℕ) : ℤ)))ᵀ) *ᵥ
          paramError (θ j) θ_star)) :
    ‖WithLp.toLp 2 (paramError (θ m) θ_star)‖ ≤
      Real.sqrt
        ((lam ^ m * lyapunovFn (infoMatrix φ w lam k₀) (paramError (θ 0) θ_star)) /
          (isHermitian_infoMatrix φ w lam (k₀ + (m : ℤ))).minEigenvalue) := by
  have hpd : (infoMatrix φ w lam (k₀ + (m : ℤ))).PosDef :=
    (posSemidef_infoMatrix φ w hlam.le (k₀ + (m : ℤ))).posDef_iff_isUnit.mpr (hunit m le_rfl)
  have hmin_pos : 0 < (isHermitian_infoMatrix φ w lam (k₀ + (m : ℤ))).minEigenvalue :=
    hpd.minEigenvalue_pos
  have hnorm_sq : ‖WithLp.toLp 2 (paramError (θ m) θ_star)‖ ^ 2 =
      paramError (θ m) θ_star ⬝ᵥ paramError (θ m) θ_star := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  have hray := (isHermitian_infoMatrix φ w lam (k₀ + (m : ℤ))).minEigenvalue_mul_dotProduct_le
    (paramError (θ m) θ_star)
  have hV := lyapunovFn_rlsr2_le φ y hw hlam k₀ θ_star Γ θ hΓ0 hΓ_step hθ_step m hunit hy hq
  rw [lyapunovFn_def] at hV
  have hsq :
      ‖WithLp.toLp 2 (paramError (θ m) θ_star)‖ ^ 2 ≤
        (lam ^ m * lyapunovFn (infoMatrix φ w lam k₀) (paramError (θ 0) θ_star)) /
          (isHermitian_infoMatrix φ w lam (k₀ + (m : ℤ))).minEigenvalue := by
    rw [hnorm_sq, le_div_iff₀ hmin_pos]
    linarith [hray, hV]
  exact Real.le_sqrt_of_sq_le hsq

/-- **Exponential Lyapunov convergence of `θ m → θ_star`** (Section 4.2):
when `[Nonempty n]`, `0 < λ < 1`, `1 ≤ w`, `infoMatrix φ w lam (k₀ + m)` has a uniform positive
eigenvalue floor `c ≤ λ_min(A_{k₀ + m})`, and the exact-inverse trajectory satisfies the
nonnegative capacitance condition `hq`, `θ m → θ_star` as `m → ∞`. -/
theorem tendsto_rlsr2_param_of_lyapunov [Nonempty n] (φ : ℤ → n → ℝ) (y : ℤ → ℝ)
    {w : ℕ} (hw : 1 ≤ w) {lam c : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc : 0 < c)
    (k₀ : ℤ) (θ_star : n → ℝ) (Γ : ℕ → Matrix n n ℝ) (θ : ℕ → n → ℝ)
    (hΓ0 : Γ 0 = (infoMatrix φ w lam k₀)⁻¹)
    (hΓ_step : ∀ j : ℕ,
      Γ (j + 1) = rlsr2GainStep (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ))) lam)
    (hθ_step : ∀ j : ℕ,
      θ (j + 1) = rlsr2ParamStep (θ j) (Γ j) (rankTwoRegMatrix φ w lam (k₀ + (j + 1 : ℕ)))
        (rankTwoRhsUpdate φ y w lam (k₀ + (j + 1 : ℕ))) lam)
    (hmin_ge : ∀ m : ℕ,
      c ≤ (isHermitian_infoMatrix φ w lam (k₀ + (m : ℤ))).minEigenvalue)
    (hy : ∀ j : ℕ,
      y (k₀ + ((j + 1 : ℕ) : ℤ)) = φ (k₀ + ((j + 1 : ℕ) : ℤ)) ⬝ᵥ θ_star ∧
        y (k₀ + ((j + 1 : ℕ) : ℤ) - (w : ℤ)) = φ (k₀ + ((j + 1 : ℕ) : ℤ) - (w : ℤ)) ⬝ᵥ θ_star)
    (hq : ∀ j : ℕ,
      0 ≤ paramError (θ j) θ_star ⬝ᵥ
        ((rankTwoRegMatrix φ w lam (k₀ + ((j + 1 : ℕ) : ℤ)) *
          (capacitanceMatrix (Γ j) (rankTwoRegMatrix φ w lam (k₀ + ((j + 1 : ℕ) : ℤ))) lam)⁻¹ *
            (rankTwoRegMatrix φ w lam (k₀ + ((j + 1 : ℕ) : ℤ)))ᵀ) *ᵥ
          paramError (θ j) θ_star)) :
    Filter.Tendsto θ Filter.atTop (nhds θ_star) := by
  have hunit : ∀ j : ℕ, IsUnit (infoMatrix φ w lam (k₀ + (j : ℤ))) := fun j ↦
    ((isHermitian_infoMatrix φ w lam (k₀ + (j : ℤ))).posDef_iff_minEigenvalue_pos.mpr
      (hc.trans_le (hmin_ge j))).isUnit
  have hV0_nn : 0 ≤ lyapunovFn (infoMatrix φ w lam k₀) (paramError (θ 0) θ_star) :=
    lyapunovFn_nonneg (posSemidef_infoMatrix φ w hlam0.le k₀) _
  have hbound : ∀ m : ℕ,
      ‖WithLp.toLp 2 (paramError (θ m) θ_star)‖ ≤
        Real.sqrt ((lam ^ m * lyapunovFn (infoMatrix φ w lam k₀) (paramError (θ 0) θ_star)) / c) :=
    fun m ↦ (l2_norm_paramError_le_sqrt_lyapunov φ y hw hlam0 k₀ θ_star Γ θ hΓ0 hΓ_step hθ_step m
      (fun j _ ↦ hunit j) (fun j _ ↦ hy j) (fun j _ ↦ hq j)).trans
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
          (mul_nonneg (pow_nonneg hlam0.le m) hV0_nn) hc (hmin_ge m)))
  have hpow : Filter.Tendsto (fun m : ℕ ↦ lam ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1
  have hrad : Filter.Tendsto
      (fun m : ℕ ↦ (lam ^ m * lyapunovFn (infoMatrix φ w lam k₀) (paramError (θ 0) θ_star)) / c)
      Filter.atTop (nhds 0) := by
    simpa using (hpow.mul_const _).div_const c
  have hsqrt : Filter.Tendsto
      (fun m : ℕ ↦ Real.sqrt
        ((lam ^ m * lyapunovFn (infoMatrix φ w lam k₀) (paramError (θ 0) θ_star)) / c))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hrad
  exact tendsto_pi_of_l2_paramError (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hsqrt)

end LyapunovStability

end Papers.arxiv_2507_11095
