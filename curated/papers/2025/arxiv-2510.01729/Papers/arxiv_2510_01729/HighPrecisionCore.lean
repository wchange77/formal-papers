module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Ta Duy Nguyen, Adrian Vladu,
   "Improved $\ell_{p}$ Regression via Iteratively Reweighted Least Squares", arXiv:2510.01729
   (v1), https://arxiv.org/abs/2510.01729. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.IterativeRefinement
public import Papers.arxiv_2510_01729.ResidualSolver

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# High-Precision $\ell_p$ IRLS Core: Algorithm 3, Subsolver Bounds, and Case Contractions

This module formalizes the core definitions, residual bridges, outer loop, rank-1 Schur-complement
equivalence, subsolver linear-solve bounds, and Case 1 / Case 2 contraction bounds for Algorithm 3
of Ene–Nguyen–Vladu (`arXiv:2510.01729v1`). The full inductive invariant (`high_prec_invariant`),
Theorem 1.2 (`thm_high_precision`, `thm_high_precision_of_two_le`), and the `Fin 3` witness live
in `Papers.arxiv_2510_01729.HighPrecision`.

## Main declarations

- **Algorithm 3 parameters and residual bridges**: `highPrecKappa`, `highPrecGrad`,
  `highPrecWeights`, `highPrecAugMatrix`, `highPrecAugRhs`, `highPrecTheta`,
  `highPrecResTarget`, `highPrecRes`, `highPrecRes_le_sub`, `sub_le_mul_highPrecRes`,
  `lpNormVec_pow_convex_orth`, `lpNormVec_eq_lpMinVal_of_schur_zero`.
- **Algorithm 3 loop, Schur reduction, and subsolver bounds**: `highPrecStop`, `highPrecStep`,
  `highPrecLoop`, `highPrecConst`, `highPrecBudget`, `runHighPrec`, `highPrec_schur_solve_eq`,
  `highPrec_residualMaxSteps_le_fixed_p`, `highPrec_residualMaxSteps_le_uniform`.
- **Base invariant and case contractions**: `lpNormVec_pow_sub_lpMinVal_nonneg`,
  `highPrec_init_invariant`, `highPrec_case1_bound`, `highPrec_case2_bound`.

## Source correspondence

- `high-precision.tex:14-58, 146-151` and `omitted-proofs.tex:429-438, 738-807`
  (`arXiv:2510.01729v1`):
  - `high-precision.tex:27-30`: `highPrecKappa`, `highPrecKappa_eq_of_three_le`.
  - `high-precision.tex:34-51`: `highPrecGrad`, `highPrecWeights`, `highPrecAugMatrix`,
    `highPrecAugRhs`, `highPrecTheta`, `highPrecResTarget`, `highPrecStep`, `highPrecLoop`,
    `runHighPrec`.
  - `high-precision.tex:146-151`: `highPrec_schur_solve_eq`.
  - `omitted-proofs.tex:738-807` (parts of Lemma E.2):
    `highPrec_init_invariant`, `highPrec_case1_bound`, `highPrec_case2_bound`.
- Note on `omitted-proofs.tex:773-779`: implicitly assumes `a > 0` when raising `a^p`;
  `highPrec_case1_bound` splits on `a ≤ 0`, `0 < a ≤ 1`, and `1 < a`.
- Note on `omitted-proofs.tex:444` (missing factor `16p`): handled in
  `Papers.arxiv_2510_01729.HighPrecision`.
-/

public section

namespace Papers.arxiv_2510_01729

open Finset Real
open scoped BigOperators Matrix

/-! ### 1. Algorithm 3 Parameters and Residual Bridges -/

section AlgorithmDefsAndBridges

variable {d n : ℕ}

/-- Outer condition number `κ` in Algorithm 3 (`high-precision.tex:27-30`):
`residualKappa n (p / 2)`. -/
noncomputable def highPrecKappa (n : ℕ) (p : ℝ) : ℝ :=
  residualKappa n (p / 2)

/-- Definitional formula for `highPrecKappa`. -/
theorem highPrecKappa_def (n : ℕ) (p : ℝ) :
    highPrecKappa n p = residualKappa n (p / 2) := by rfl

/-- For `3 ≤ n`, `highPrecKappa n p` equals the piecewise formula of `high-precision.tex:27-30`. -/
theorem highPrecKappa_eq_of_three_le {n : ℕ} (hn : 3 ≤ n) (p : ℝ) :
    highPrecKappa n p =
      if p ≤ 2 * log₂ (n : ℝ) / (log₂ (n : ℝ) - 1) then 1 else p / (p - 2) := by
  have hlog : 1 < log₂ (n : ℝ) := by
    rw [log₂_def, one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < n))
  have hlog1 : 0 < log₂ (n : ℝ) - 1 := sub_pos.mpr hlog
  rw [highPrecKappa_def, residualKappa_def]
  by_cases hp : p ≤ 2 * log₂ (n : ℝ) / (log₂ (n : ℝ) - 1)
  · have hp' : p * (log₂ (n : ℝ) - 1) ≤ 2 * log₂ (n : ℝ) := (le_div_iff₀ hlog1).mp hp
    have hsm : smallPRegime n (p / 2) := by
      rw [smallPRegime_def]
      exact Or.inr ((le_div_iff₀ hlog1).mpr (by linarith))
    simp only [hsm, hp, ↓reduceIte]
  · have hlt : 2 * log₂ (n : ℝ) < p * (log₂ (n : ℝ) - 1) :=
      (div_lt_iff₀ hlog1).mp (lt_of_not_ge hp)
    have hnot_sm : ¬ smallPRegime n (p / 2) := by
      rw [smallPRegime_def, not_or, not_le, not_le]
      exact ⟨by omega, (div_lt_iff₀ hlog1).mpr (by linarith)⟩
    have hgt2 : 2 < p := by
      have hdiv : 2 < 2 * log₂ (n : ℝ) / (log₂ (n : ℝ) - 1) := by
        rw [lt_div_iff₀ hlog1]; linarith
      exact hdiv.trans (lt_of_not_ge hp)
    simp only [hnot_sm, hp, ↓reduceIte]
    field_simp [(by linarith : p - 2 ≠ 0)]

/-- Lower bound `1 ≤ highPrecKappa n p` for `2 ≤ p`. -/
theorem one_le_highPrecKappa (n : ℕ) {p : ℝ} (hp : 2 ≤ p) : 1 ≤ highPrecKappa n p :=
  one_le_residualKappa n (by linarith)

/-- Logarithmic upper bound `highPrecKappa n p ≤ log₂ n` for `2 ≤ n` and `2 ≤ p`. -/
theorem highPrecKappa_le_log₂ {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 2 ≤ p) :
    highPrecKappa n p ≤ log₂ (n : ℝ) := by
  rw [highPrecKappa_def, residualKappa_def]
  by_cases hsm : smallPRegime n (p / 2)
  · simp only [hsm, ↓reduceIte]; exact one_le_log₂ hn
  · have hprops := not_smallPRegime_props (by linarith : 1 ≤ p / 2) hsm
    simp only [hsm, ↓reduceIte]; exact hprops.2.2.2.le

/-- Gradient vector `g = |x| ^ (p - 2) * x` in Algorithm 3 (`high-precision.tex:34`). -/
noncomputable def highPrecGrad (p : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  vecSignedPow p x

/-- Definitional formula for `highPrecGrad`. -/
theorem highPrecGrad_def (p : ℝ) (x : Fin n → ℝ) :
    highPrecGrad p x = vecSignedPow p x := by rfl

/-- Coordinate evaluation of `highPrecGrad`. -/
@[simp, grind =]
theorem highPrecGrad_apply (p : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    highPrecGrad p x i = |x i| ^ (p - 2) * x i := by
  rw [highPrecGrad_def, vecSignedPow_apply]

/-- Quadratic weight vector `R = 2 * |x| ^ (p - 2)` in Algorithm 3 (`high-precision.tex:34`). -/
noncomputable def highPrecWeights (p : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ 2 * |x i| ^ (p - 2)

/-- Definitional formula for `highPrecWeights`. -/
theorem highPrecWeights_def (p : ℝ) (x : Fin n → ℝ) :
    highPrecWeights p x = fun i ↦ 2 * |x i| ^ (p - 2) := by rfl

/-- Coordinate evaluation of `highPrecWeights`. -/
@[simp, grind =]
theorem highPrecWeights_apply (p : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    highPrecWeights p x i = 2 * |x i| ^ (p - 2) := by rfl

/-- Nonnegativity of `highPrecWeights`. -/
theorem highPrecWeights_nonneg (p : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    0 ≤ highPrecWeights p x i :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Augmented constraint matrix `[A; gᵀ]` (`high-precision.tex:36-38`). -/
def highPrecAugMatrix (A : Matrix (Fin d) (Fin n) ℝ) (g : Fin n → ℝ) :
    Matrix (Fin (d + 1)) (Fin n) ℝ :=
  Matrix.of (Fin.snoc A g)

/-- Definitional formula for `highPrecAugMatrix`. -/
theorem highPrecAugMatrix_def (A : Matrix (Fin d) (Fin n) ℝ) (g : Fin n → ℝ) :
    highPrecAugMatrix A g = Matrix.of (Fin.snoc A g) := by rfl

/-- Augmented right-hand side `[0, M / 2]` (`high-precision.tex:39`). -/
noncomputable def highPrecAugRhs (d : ℕ) (M : ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc (0 : Fin d → ℝ) (M / 2)

/-- Definitional formula for `highPrecAugRhs`. -/
theorem highPrecAugRhs_def (d : ℕ) (M : ℝ) :
    highPrecAugRhs d M = Fin.snoc (0 : Fin d → ℝ) (M / 2) := by rfl

/-- Feasibility characterization for `highPrecAugMatrix A g *ᵥ Δ = Fin.snoc u τ`. -/
theorem highPrecAugMatrix_mulVec_snoc_iff (A : Matrix (Fin d) (Fin n) ℝ) (g Δ : Fin n → ℝ)
    (u : Fin d → ℝ) (τ : ℝ) :
    highPrecAugMatrix A g *ᵥ Δ = Fin.snoc u τ ↔ A *ᵥ Δ = u ∧ g ⬝ᵥ Δ = τ := by
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, ?_⟩, fun ⟨hA, hg⟩ ↦ funext (Fin.lastCases ?_ fun j ↦ ?_)⟩
  · simpa [highPrecAugMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.snoc_castSucc (α := fun _ ↦ Fin n → ℝ) g A] using congrFun h i.castSucc
  · simpa [highPrecAugMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.snoc_last (α := fun _ ↦ Fin n → ℝ) g A] using congrFun h (Fin.last d)
  · simpa [highPrecAugMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.snoc_last (α := fun _ ↦ Fin n → ℝ) g A] using hg
  · simpa [highPrecAugMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.snoc_castSucc (α := fun _ ↦ Fin n → ℝ) g A] using congrFun hA j

/-- Feasibility characterization for `highPrecAugMatrix A g *ᵥ Δ = highPrecAugRhs d M`. -/
theorem highPrecAugMatrix_mulVec_iff (A : Matrix (Fin d) (Fin n) ℝ) (g Δ : Fin n → ℝ) (M : ℝ) :
    highPrecAugMatrix A g *ᵥ Δ = highPrecAugRhs d M ↔ A *ᵥ Δ = 0 ∧ g ⬝ᵥ Δ = M / 2 :=
  highPrecAugMatrix_mulVec_snoc_iff A g Δ 0 (M / 2)

/-- Feasibility of `highPrecAugMatrix A g *ᵥ Δ = highPrecAugRhs d M` for `M ≠ 0` is equivalent to
strict positivity of `Matrix.schurAugmentedDenom A g (fun _ ↦ 1)`. -/
theorem exists_mulVec_highPrecAugMatrix_iff (A : Matrix (Fin d) (Fin n) ℝ) (g : Fin n → ℝ)
    {M : ℝ} (hM : M ≠ 0) :
    (∃ Δ : Fin n → ℝ, highPrecAugMatrix A g *ᵥ Δ = highPrecAugRhs d M) ↔
      0 < Matrix.schurAugmentedDenom A g (fun _ ↦ 1) := by
  have h1 : ∀ _ : Fin n, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  rw [← Matrix.exists_mulVec_appendRow_iff (A := A) (g := g) h1 (τ := M / 2)
    (div_ne_zero hM (by norm_num))]
  constructor
  · rintro ⟨Δ, hΔ⟩
    exact ⟨Δ, (Matrix.appendRow_mulVec_iff A g Δ 0 (M / 2)).mpr
      ((highPrecAugMatrix_mulVec_iff A g Δ M).mp hΔ)⟩
  · rintro ⟨Δ, hΔ⟩
    exact ⟨Δ, (highPrecAugMatrix_mulVec_iff A g Δ M).mpr
      ((Matrix.appendRow_mulVec_iff A g Δ 0 (M / 2)).mp hΔ)⟩

/-- Regularizer weight vector `θ = M ^ ((2 - p) / p) • R` (`high-precision.tex:39`). -/
noncomputable def highPrecTheta (p M : ℝ) (R : Fin n → ℝ) : Fin n → ℝ :=
  (M ^ ((2 - p) / p)) • R

/-- Definitional formula for `highPrecTheta`. -/
theorem highPrecTheta_def (p M : ℝ) (R : Fin n → ℝ) :
    highPrecTheta p M R = (M ^ ((2 - p) / p)) • R := by rfl

/-- Coordinate evaluation of `highPrecTheta`. -/
@[simp, grind =]
theorem highPrecTheta_apply (p M : ℝ) (R : Fin n → ℝ) (i : Fin n) :
    highPrecTheta p M R i = M ^ ((2 - p) / p) * R i := by rfl

/-- Nonnegativity of `highPrecTheta` when `0 ≤ M` and `0 ≤ R`. -/
theorem highPrecTheta_nonneg {p M : ℝ} (hM : 0 ≤ M) {R : Fin n → ℝ} (hR : ∀ i, 0 ≤ R i)
    (i : Fin n) : 0 ≤ highPrecTheta p M R i :=
  mul_nonneg (Real.rpow_nonneg hM _) (hR i)

/-- Residual solver target `2 * √κ * M ^ (1 / p)` (`high-precision.tex:39`). -/
noncomputable def highPrecResTarget (n : ℕ) (p M : ℝ) : ℝ :=
  2 * Real.sqrt (highPrecKappa n p) * M ^ (1 / p)

/-- Definitional formula for `highPrecResTarget`. -/
theorem highPrecResTarget_def (n : ℕ) (p M : ℝ) :
    highPrecResTarget n p M = 2 * Real.sqrt (highPrecKappa n p) * M ^ (1 / p) := by rfl

/-- Positivity of `highPrecResTarget` for `2 ≤ p` and `0 < M`. -/
theorem highPrecResTarget_pos (n : ℕ) {p M : ℝ} (hp : 2 ≤ p) (hM : 0 < M) :
    0 < highPrecResTarget n p M := by
  have hκ : 0 < highPrecKappa n p := lt_of_lt_of_le zero_lt_one (one_le_highPrecKappa n hp)
  rw [highPrecResTarget_def]
  exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hκ)) (Real.rpow_pos_of_pos hM _)

/-- $\ell_p$ residual function `Optimization.lpResidual p x Δ` (`omitted-proofs.tex:743`). -/
noncomputable def highPrecRes (p : ℝ) (x Δ : Fin n → ℝ) : ℝ :=
  Optimization.lpResidual p x Δ

/-- Definitional formula for `highPrecRes`. -/
theorem highPrecRes_def (p : ℝ) (x Δ : Fin n → ℝ) :
    highPrecRes p x Δ = Optimization.lpResidual p x Δ := by rfl

/-- Expansion of `highPrecRes` in terms of `highPrecGrad`, `highPrecWeights`, and `lpNormVec`
for `0 < p` (`omitted-proofs.tex:743`). -/
theorem highPrecRes_eq {p : ℝ} (hp : 0 < p) (x Δ : Fin n → ℝ) :
    highPrecRes p x Δ =
      highPrecGrad p x ⬝ᵥ Δ - highPrecWeights p x ⬝ᵥ vecSq Δ - lpNormVec p Δ ^ p := by
  rw [highPrecRes_def, Optimization.lpResidual_def, Optimization.lpWeightedQuad_def,
    Optimization.lpPowerSum_def, ← lpNormVec_rpow_eq_sum hp Δ]
  have hgrad : highPrecGrad p x ⬝ᵥ Δ = ∑ i : Fin n, |x i| ^ (p - 2) * x i * Δ i := by
    simp only [dotProduct, highPrecGrad_apply]
  have hwt : highPrecWeights p x ⬝ᵥ vecSq Δ = 2 * ∑ i : Fin n, |x i| ^ (p - 2) * Δ i ^ 2 := by
    simp only [dotProduct, highPrecWeights_apply, vecSq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hgrad, hwt]

/-- Lower decrement bound (`omitted-proofs.tex:749`, Eq. (6)). -/
theorem highPrecRes_le_sub {p : ℝ} (hp : 2 ≤ p) (x Δ : Fin n → ℝ) :
    highPrecRes p x Δ ≤ lpNormVec p x ^ p - lpNormVec p (x - (1 / p) • Δ) ^ p := by
  have hp0 : 0 < p := by linarith
  simpa only [highPrecRes_def, Optimization.lpPowerSum_def, ← lpNormVec_rpow_eq_sum hp0] using
    Optimization.lpResidual_le_sub hp x Δ

/-- Upper decrement bound (`omitted-proofs.tex:750`, Eq. (7)). -/
theorem sub_le_mul_highPrecRes {p : ℝ} (hp : 2 ≤ p) (x Δ : Fin n → ℝ) :
    lpNormVec p x ^ p - lpNormVec p (x - (16 : ℝ) • Δ) ^ p ≤ (16 * p) * highPrecRes p x Δ := by
  have hp0 : 0 < p := by linarith
  simpa only [highPrecRes_def, Optimization.lpPowerSum_def, ← lpNormVec_rpow_eq_sum hp0] using
    Optimization.sub_le_mul_lpResidual hp x Δ

/-- First-order KKT optimality for `‖x‖_p` (`2 ≤ p`): if `A *ᵥ x = b` and `highPrecGrad p x` is
orthogonal to `ker A`, then `x` minimizes `lpNormVec p` over `{y | A *ᵥ y = b}`. -/
theorem lpNormVec_pow_convex_orth {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 2 ≤ p) {x : Fin n → ℝ} (hx : A *ᵥ x = b)
    (horth : ∀ Δ : Fin n → ℝ, A *ᵥ Δ = 0 → highPrecGrad p x ⬝ᵥ Δ = 0) :
    ∀ y : Fin n → ℝ, A *ᵥ y = b → lpNormVec p x ≤ lpNormVec p y := by
  intro y hy
  have hp0 : 0 < p := by linarith
  let δ : Fin n → ℝ := y - x
  have hAδ : A *ᵥ δ = 0 := by rw [Matrix.mulVec_sub, hy, hx, sub_self]
  have hlin : ∑ i : Fin n, Optimization.lpPowerGrad p x i * δ i = 0 := by
    have hdot : highPrecGrad p x ⬝ᵥ δ = 0 := horth δ hAδ
    calc ∑ i : Fin n, Optimization.lpPowerGrad p x i * δ i
        = p * (highPrecGrad p x ⬝ᵥ δ) := by
          simp only [Optimization.lpPowerGrad_apply, dotProduct, highPrecGrad_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = 0 := by rw [hdot, mul_zero]
  have hsand := (Optimization.lpBregmanSandwich hp x δ).1
  rw [hlin, sub_zero, add_sub_cancel] at hsand
  have hlhs_nn : 0 ≤ (p / 8) * Optimization.lpWeightedQuad p x δ +
      (1 / 2 ^ (p + 1)) * Optimization.lpPowerSum p δ :=
    add_nonneg (mul_nonneg (by positivity) (Optimization.lpWeightedQuad_nonneg p x δ))
      (mul_nonneg (by positivity) (Optimization.lpPowerSum_nonneg p δ))
  have hsum_le : Optimization.lpPowerSum p x ≤ Optimization.lpPowerSum p y := by linarith
  rw [Optimization.lpPowerSum_def, Optimization.lpPowerSum_def, ← lpNormVec_rpow_eq_sum hp0 x,
    ← lpNormVec_rpow_eq_sum hp0 y] at hsum_le
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (lpNormVec_nonneg p x) _) hsum_le
    (one_div_pos.mpr hp0).le
  rwa [← Real.rpow_mul (lpNormVec_nonneg p x), ← Real.rpow_mul (lpNormVec_nonneg p y),
    mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hroot

/-- When `Matrix.schurAugmentedDenom A (highPrecGrad p x) (fun _ ↦ 1) = 0` and `A *ᵥ x = b`,
`lpNormVec p x = lpMinVal A b p`. -/
theorem lpNormVec_eq_lpMinVal_of_schur_zero {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 2 ≤ p) {x : Fin n → ℝ} (hx : A *ᵥ x = b)
    (hden : Matrix.schurAugmentedDenom A (highPrecGrad p x) (fun _ ↦ 1) = 0) :
    lpNormVec p x = lpMinVal A b p := by
  have horth := (Matrix.schurAugmentedDenom_eq_zero_iff (fun _ ↦ zero_lt_one)).mp hden
  refine le_antisymm ?_ (lpMinVal_le p hx)
  rw [lpMinVal_def]
  refine le_csInf ⟨_, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact lpNormVec_pow_convex_orth hp hx horth y hy

end AlgorithmDefsAndBridges

/-! ### 2. Algorithm 3 Loop, Schur-Complement Equivalence, and Subsolver Bounds -/

section AlgorithmLoopAndSchur

variable {d n : ℕ}

/-- Stopping condition `M < ε / (16 p (1 + ε)) * ‖x‖_p^p` of Algorithm 3
(`high-precision.tex:32`). -/
noncomputable def highPrecStop (p ε : ℝ) (x : Fin n → ℝ) (M : ℝ) : Prop :=
  M < (ε / (16 * p * (1 + ε))) * lpNormVec p x ^ p

/-- Noncomputable decidability instance for `highPrecStop`. -/
noncomputable instance instDecidableHighPrecStop (p ε : ℝ) (x : Fin n → ℝ) (M : ℝ) :
    Decidable (highPrecStop p ε x M) :=
  inferInstanceAs (Decidable (M < (ε / (16 * p * (1 + ε))) * lpNormVec p x ^ p))

/-- Definitional characterization of `highPrecStop`. -/
theorem highPrecStop_def (p ε : ℝ) (x : Fin n → ℝ) (M : ℝ) :
    highPrecStop p ε x M ↔ M < (ε / (16 * p * (1 + ε))) * lpNormVec p x ^ p := by rfl

/-- Single outer step of Algorithm 3 (`high-precision.tex:34-51`), guarding degenerate Schur
systems where `x` is already optimal. -/
noncomputable def highPrecStep (A : Matrix (Fin d) (Fin n) ℝ) (p : ℝ)
    (x : Fin n → ℝ) (M : ℝ) : (Fin n → ℝ) × ℝ :=
  let g := highPrecGrad p x
  if Matrix.schurAugmentedDenom A g (fun _ ↦ 1) = 0 then (x, M)
  else
    let R := highPrecWeights p x
    let A_aug := highPrecAugMatrix A g
    let b_aug := highPrecAugRhs d M
    let θ := highPrecTheta p M R
    let M_sub := highPrecResTarget n p M
    let κ := highPrecKappa n p
    match runResidualSolver A_aug b_aug (p / 2) θ M_sub (residualMaxSteps n (p / 2)) with
    | .primal ΔSub =>
      if R ⬝ᵥ vecSq ΔSub < 2 * M then (x - (1 / (64 * p * κ)) • ΔSub, M) else (x, M / 2)
    | .dual _ => (x, M / 2)
    | .incomplete => (x, M / 2)

/-- Definitional formula for `highPrecStep`. -/
theorem highPrecStep_def (A : Matrix (Fin d) (Fin n) ℝ) (p : ℝ) (x : Fin n → ℝ) (M : ℝ) :
    highPrecStep A p x M =
      let g := highPrecGrad p x
      if Matrix.schurAugmentedDenom A g (fun _ ↦ 1) = 0 then (x, M)
      else
        let R := highPrecWeights p x
        let A_aug := highPrecAugMatrix A g
        let b_aug := highPrecAugRhs d M
        let θ := highPrecTheta p M R
        let M_sub := highPrecResTarget n p M
        let κ := highPrecKappa n p
        match runResidualSolver A_aug b_aug (p / 2) θ M_sub (residualMaxSteps n (p / 2)) with
        | .primal ΔSub =>
          if R ⬝ᵥ vecSq ΔSub < 2 * M then (x - (1 / (64 * p * κ)) • ΔSub, M) else (x, M / 2)
        | .dual _ => (x, M / 2)
        | .incomplete => (x, M / 2) := by rfl

/-- Bounded-fuel outer loop of Algorithm 3 (`high-precision.tex:32-55`), tracking `(x, M,
subproblemCount)`. -/
noncomputable def highPrecLoop (A : Matrix (Fin d) (Fin n) ℝ) (p ε : ℝ) :
    ℕ → (Fin n → ℝ) → ℝ → ℕ → (Fin n → ℝ) × ℝ × ℕ
  | 0, x, M, subproblems => (x, M, subproblems)
  | k + 1, x, M, subproblems =>
      if highPrecStop p ε x M then (x, M, subproblems)
      else if Matrix.schurAugmentedDenom A (highPrecGrad p x) (fun _ ↦ 1) = 0 then
        (x, M, subproblems)
      else
        let next := highPrecStep A p x M
        highPrecLoop A p ε k next.1 next.2 (subproblems + 1)

/-- Zero-fuel clause of `highPrecLoop`. -/
theorem highPrecLoop_zero (A : Matrix (Fin d) (Fin n) ℝ) (p ε : ℝ)
    (x : Fin n → ℝ) (M : ℝ) (subproblems : ℕ) :
    highPrecLoop A p ε 0 x M subproblems = (x, M, subproblems) := by rfl

/-- Recursive step clause of `highPrecLoop`. -/
theorem highPrecLoop_succ (A : Matrix (Fin d) (Fin n) ℝ) (p ε : ℝ) (k : ℕ)
    (x : Fin n → ℝ) (M : ℝ) (subproblems : ℕ) :
    highPrecLoop A p ε (k + 1) x M subproblems =
      if highPrecStop p ε x M then (x, M, subproblems)
      else if Matrix.schurAugmentedDenom A (highPrecGrad p x) (fun _ ↦ 1) = 0 then
        (x, M, subproblems)
      else
        let next := highPrecStep A p x M
        highPrecLoop A p ε k next.1 next.2 (subproblems + 1) := by rfl

/-- Explicit subproblem complexity constant `2 ^ 18 = 262144` for Theorem 1.2. -/
def highPrecConst : ℝ := 2 ^ 18

/-- Definitional formula for `highPrecConst`. -/
theorem highPrecConst_def : highPrecConst = 2 ^ 18 := by rfl

/-- Explicit outer subproblem budget `⌈highPrecConst * p ^ 2 * log(max 2 n) * log(max 2 (n / ε))⌉`.
-/
noncomputable def highPrecBudget (n : ℕ) (p ε : ℝ) : ℕ :=
  Nat.ceil (highPrecConst * p ^ 2 * Real.log (max 2 (n : ℝ)) * Real.log (max 2 ((n : ℝ) / ε)))

/-- Definitional formula for `highPrecBudget`. -/
theorem highPrecBudget_def (n : ℕ) (p ε : ℝ) :
    highPrecBudget n p ε = Nat.ceil
      (highPrecConst * p ^ 2 * Real.log (max 2 (n : ℝ)) * Real.log (max 2 ((n : ℝ) / ε))) := by
  rfl

/-- Execution of Algorithm 3 (`high-precision.tex:14-58`) returning `(x, subproblemCount)`. -/
noncomputable def runHighPrec (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ)
    (p ε : ℝ) : (Fin n → ℝ) × ℕ :=
  if b = 0 then (0, 0)
  else
    let x₀ := initL2Sol A b
    let M₀ := lpNormVec p x₀ ^ p / (16 * p)
    let res := highPrecLoop A p ε (highPrecBudget n p ε) x₀ M₀ 0
    (res.1, res.2.2)

/-- Definitional formula for `runHighPrec`. -/
theorem runHighPrec_def (A : Matrix (Fin d) (Fin n) ℝ) (b : Fin d → ℝ) (p ε : ℝ) :
    runHighPrec A b p ε =
      if b = 0 then (0, 0)
      else
        let x₀ := initL2Sol A b
        let M₀ := lpNormVec p x₀ ^ p / (16 * p)
        let res := highPrecLoop A p ε (highPrecBudget n p ε) x₀ M₀ 0
        (res.1, res.2.2) := by rfl

/-- Rank-1 Schur-complement equivalence for every weighted least-squares linear system solved inside
Algorithm 3's residual subproblem (`high-precision.tex:146-151`): when `0 < schurAugmentedDenom A g
(fun _ ↦ 1)` and `∀ i, 0 < w i`, we also have `0 < schurAugmentedDenom A g (fun i ↦ (w i)⁻¹)` and
`energyMinimizer` equals the closed-form Schur-complement solve. -/
theorem highPrec_schur_solve_eq (A : Matrix (Fin d) (Fin n) ℝ) (g w : Fin n → ℝ) (M : ℝ)
    (hw : ∀ i, 0 < w i) (hden : 0 < Matrix.schurAugmentedDenom A g (fun _ ↦ 1)) :
    0 < Matrix.schurAugmentedDenom A g (fun i ↦ (w i)⁻¹) ∧
      energyMinimizer (highPrecAugMatrix A g) (highPrecAugRhs d M) w =
        ((M / 2) / Matrix.schurAugmentedDenom A g (fun i ↦ (w i)⁻¹)) •
          Matrix.schurAugmentedDir A g (fun i ↦ (w i)⁻¹) := by
  have hdInv : ∀ i, 0 < (w i)⁻¹ := fun i ↦ inv_pos.mpr (hw i)
  have hden_w : 0 < Matrix.schurAugmentedDenom A g (fun i ↦ (w i)⁻¹) := by
    refine lt_of_le_of_ne (Matrix.schurAugmentedDenom_nonneg hdInv) ?_
    intro hz
    have hker := (Matrix.schurAugmentedDenom_eq_zero_iff hdInv).mp hz.symm
    have h1 := (Matrix.schurAugmentedDenom_eq_zero_iff (fun _ ↦ zero_lt_one)).mpr hker
    linarith
  exact ⟨hden_w, residual_schur_solve_eq A g w hw hden_w (M / 2)⟩

/-- Fixed-`p` linear solve bound `(9 + 24 * highPrecKappa n p) * n ^ ((p - 2) / (3p - 2))` and the
explicit piecewise bound of `thm:high-precision` for `residualMaxSteps n (p / 2)`. -/
theorem highPrec_residualMaxSteps_le_fixed_p (hn : 0 < n) {p : ℝ} (hp : 2 ≤ p) :
    (residualMaxSteps n (p / 2) : ℝ) ≤
        (9 + 24 * highPrecKappa n p) * (n : ℝ) ^ ((p - 2) / (3 * p - 2)) ∧
      (residualMaxSteps n (p / 2) : ℝ) ≤
        if p = 2 then 1 else (9 + 24 * (p / (p - 2))) * (n : ℝ) ^ ((p - 2) / (3 * p - 2)) := by
  have hp_half : 1 ≤ p / 2 := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhexp_nn : 0 ≤ (p - 2) / (3 * p - 2) := div_nonneg (by linarith) (by linarith)
  have hnp_ge : 1 ≤ (n : ℝ) ^ ((p - 2) / (3 * p - 2)) := Real.one_le_rpow hn1 hhexp_nn
  have hfix := residualMaxSteps_le_fixed_p hn hp_half
  by_cases hsm : smallPRegime n (p / 2)
  · have hsteps : residualMaxSteps n (p / 2) = 1 := by
      simp only [residualMaxSteps_def, hsm, ↓reduceIte]
    have hκ1 : highPrecKappa n p = 1 := by
      simp only [highPrecKappa_def, residualKappa_def, hsm, ↓reduceIte]
    rw [hsteps, hκ1, Nat.cast_one]
    refine ⟨by nlinarith, ?_⟩
    split_ifs with hp2
    · exact le_rfl
    · have hp_gt : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
      have hratio : 0 ≤ p / (p - 2) := div_nonneg (by linarith) (by linarith)
      nlinarith
  · obtain ⟨_, hp_half_gt, _, _⟩ := not_smallPRegime_props hp_half hsm
    have hp_gt : 2 < p := by linarith
    have hκ_eq : residualKappa n (p / 2) = p / (p - 2) := by
      simp only [residualKappa_def, hsm, ↓reduceIte]
      field_simp [(by linarith : p - 2 ≠ 0)]
    have hexp_eq : 1 / (2 * residualKappa n (p / 2) + 1) = (p - 2) / (3 * p - 2) := by
      rw [hκ_eq]
      have hne1 : p - 2 ≠ 0 := by linarith
      have h2 : 2 * (p / (p - 2)) + 1 = (3 * p - 2) / (p - 2) := by
        field_simp [hne1]
        ring
      rw [h2, one_div_div]
    rw [hexp_eq, ← highPrecKappa_def] at hfix
    refine ⟨hfix, ?_⟩
    simp only [hp_gt.ne', ↓reduceIte]
    rwa [← hκ_eq, ← highPrecKappa_def]

/-- Uniform linear solve bound `9 * n ^ ((p - 2) / (3p - 2)) + 8 * log₂ (2n) + 2` for
`residualMaxSteps n (p / 2)`. -/
theorem highPrec_residualMaxSteps_le_uniform (hn : 0 < n) {p : ℝ} (hp : 2 ≤ p) :
    (residualMaxSteps n (p / 2) : ℝ) ≤
      9 * (n : ℝ) ^ ((p - 2) / (3 * p - 2)) + 8 * log₂ (2 * (n : ℝ)) + 2 := by
  have hp_half : 1 ≤ p / 2 := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ log₂ (2 * (n : ℝ)) := by
    rw [log₂_def]
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
  by_cases hsm : smallPRegime n (p / 2)
  · have hsteps : residualMaxSteps n (p / 2) = 1 := by
      simp only [residualMaxSteps_def, hsm, ↓reduceIte]
    have hnp_ge : 1 ≤ (n : ℝ) ^ ((p - 2) / (3 * p - 2)) :=
      Real.one_le_rpow hn1 (div_nonneg (by linarith) (by linarith))
    rw [hsteps, Nat.cast_one]
    linarith
  · obtain ⟨_, hp_half_gt, _, _⟩ := not_smallPRegime_props hp_half hsm
    have hunif := residualMaxSteps_le_uniform hn hp_half
    have hκ_eq : residualKappa n (p / 2) = p / (p - 2) := by
      simp only [residualKappa_def, hsm, ↓reduceIte]
      field_simp [(by linarith : p - 2 ≠ 0)]
    have hexp_eq : 1 / (2 * residualKappa n (p / 2) + 1) = (p - 2) / (3 * p - 2) := by
      rw [hκ_eq]
      have hne1 : p - 2 ≠ 0 := by linarith
      have h2 : 2 * (p / (p - 2)) + 1 = (3 * p - 2) / (p - 2) := by
        field_simp [hne1]
        ring
      rw [h2, one_div_div]
    rwa [hexp_eq] at hunif

end AlgorithmLoopAndSchur

/-! ### 3. Base Invariant and Case 1 / Case 2 Contraction Bounds -/

section CoreInvariantCases

variable {d n : ℕ}

/-- Nonnegativity of the power-sum optimality gap `‖x‖_p^p - OPT^p` for feasible `x`. -/
theorem lpNormVec_pow_sub_lpMinVal_nonneg {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 0 < p) {x : Fin n → ℝ} (hx : A *ᵥ x = b) :
    0 ≤ lpNormVec p x ^ p - lpMinVal A b p ^ p :=
  sub_nonneg.mpr (Real.rpow_le_rpow (lpMinVal_nonneg A b p) (lpMinVal_le p hx) hp.le)

/-- Base invariant at `t = 0`: `M₀ = ‖initL2Sol A b‖_p^p / (16 p)` satisfies
`‖initL2Sol A b‖_p^p - OPT^p ≤ 16 p M₀` (`omitted-proofs.tex:755`). -/
theorem highPrec_init_invariant {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p : ℝ} (hp : 2 ≤ p) :
    let x₀ := initL2Sol A b
    let M₀ := lpNormVec p x₀ ^ p / (16 * p)
    lpNormVec p x₀ ^ p - lpMinVal A b p ^ p ≤ 16 * p * M₀ := by
  intro x₀ M₀
  have hp0 : 0 < p := by linarith
  have h16p : (16 * p) * M₀ = lpNormVec p x₀ ^ p := by
    dsimp [M₀]
    field_simp [hp0.ne']
  have hopt_nn : 0 ≤ lpMinVal A b p ^ p := Real.rpow_nonneg (lpMinVal_nonneg A b p) _
  linarith

/-- Case 1 residual bound (`omitted-proofs.tex:760-788`): if `2 * M ^ (2 / p) ≤ regLpMinVal
(highPrecAugMatrix A g) (highPrecAugRhs d M) (p / 2) θ`, then `highPrecRes p x Δ ≤ M / 2` for
every `Δ` in `ker A`, hence `‖x‖_p^p - OPT^p ≤ 16 * p * (M / 2)`. -/
theorem highPrec_case1_bound {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p M : ℝ} (hp : 2 ≤ p) (hM : 0 < M) {x : Fin n → ℝ} (hx : A *ᵥ x = b)
    (hb : ∃ v : Fin n → ℝ, A *ᵥ v = b)
    (hreg : 2 * M ^ (2 / p) ≤
      regLpMinVal (highPrecAugMatrix A (highPrecGrad p x)) (highPrecAugRhs d M)
        (p / 2) (highPrecTheta p M (highPrecWeights p x))) :
    (∀ Δ : Fin n → ℝ, A *ᵥ Δ = 0 → highPrecRes p x Δ ≤ M / 2) ∧
      lpNormVec p x ^ p - lpMinVal A b p ^ p ≤ 16 * p * (M / 2) := by
  have hp0 : 0 < p := by linarith
  have hp_half : 0 < p / 2 := by positivity
  let g := highPrecGrad p x
  let R := highPrecWeights p x
  let θ := highPrecTheta p M R
  let A_aug := highPrecAugMatrix A g
  let b_aug := highPrecAugRhs d M
  have hR_nn : ∀ i, 0 ≤ R i := highPrecWeights_nonneg p x
  have hθ_nn : ∀ i, 0 ≤ θ i := highPrecTheta_nonneg hM.le hR_nn
  have hres_le : ∀ Δ : Fin n → ℝ, A *ᵥ Δ = 0 → highPrecRes p x Δ ≤ M / 2 := by
    intro Δ hAΔ
    have hR_dot_nn : 0 ≤ R ⬝ᵥ vecSq Δ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hR_nn i) (vecSq_nonneg Δ i)
    have hnorm_nn : 0 ≤ lpNormVec p Δ ^ p := Real.rpow_nonneg (lpNormVec_nonneg p Δ) _
    let a : ℝ := 2 * (g ⬝ᵥ Δ) / M
    have hgΔ : g ⬝ᵥ Δ = a * (M / 2) := by
      dsimp [a]
      field_simp [hM.ne']
    rw [highPrecRes_eq hp0 x Δ]
    rcases le_or_gt a 0 with ha0 | ha_pos
    · have hg_le : g ⬝ᵥ Δ ≤ 0 := by
        rw [hgΔ]
        exact mul_nonpos_of_nonpos_of_nonneg ha0 (by linarith)
      linarith
    · rcases le_or_gt a 1 with ha1 | ha_gt1
      · have hg_le : g ⬝ᵥ Δ ≤ M / 2 := by
          rw [hgΔ]
          nlinarith
        linarith
      · let Δ₁ : Fin n → ℝ := a⁻¹ • Δ
        have hΔ₁_feas : A_aug *ᵥ Δ₁ = b_aug := by
          rw [highPrecAugMatrix_mulVec_iff]
          refine ⟨by rw [Matrix.mulVec_smul, hAΔ, smul_zero], ?_⟩
          rw [dotProduct_smul, smul_eq_mul, hgΔ]
          field_simp [ha_pos.ne']
        have hobj := hreg.trans (regLpMinVal_le (p / 2) hθ_nn hΔ₁_feas)
        rw [regLpObj_def, ← lpNormVec_sq_eq hp_half, show 2 * (p / 2) = p by ring] at hobj
        have hsplit : M ^ (2 / p) ≤ lpNormVec p Δ₁ ^ 2 ∨ M ^ (2 / p) ≤ θ ⬝ᵥ vecSq Δ₁ := by
          by_contra hnot
          rw [not_or, not_le, not_le] at hnot
          linarith
        have hlower : a ^ 2 * M ≤ R ⬝ᵥ vecSq Δ + lpNormVec p Δ ^ p := by
          rcases hsplit with hlp | hwt
          · have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hM _).le hlp hp_half.le
            rw [← Real.rpow_mul hM.le, show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'],
              Real.rpow_one, ← Real.rpow_two, ← Real.rpow_mul (lpNormVec_nonneg p Δ₁),
              show (2 : ℝ) * (p / 2) = p by ring] at hpow
            have hnorm_smul : lpNormVec p Δ₁ ^ p = a⁻¹ ^ p * lpNormVec p Δ ^ p := by
              dsimp [Δ₁]
              rw [lpNormVec_smul (by linarith : 1 ≤ p), abs_of_pos (inv_pos.mpr ha_pos),
                Real.mul_rpow (inv_pos.mpr ha_pos).le (lpNormVec_nonneg p Δ)]
            rw [hnorm_smul, Real.inv_rpow ha_pos.le] at hpow
            have hap : a ^ p * M ≤ lpNormVec p Δ ^ p := by
              have hap_pos : 0 < a ^ p := Real.rpow_pos_of_pos ha_pos _
              have hmul := mul_le_mul_of_nonneg_left hpow hap_pos.le
              rwa [← mul_assoc, mul_inv_cancel₀ hap_pos.ne', one_mul] at hmul
            have ha2_le : a ^ 2 ≤ a ^ p := by
              rw [← Real.rpow_two]
              exact Real.rpow_le_rpow_of_exponent_le ha_gt1.le hp
            have ha2_M : a ^ 2 * M ≤ a ^ p * M := mul_le_mul_of_nonneg_right ha2_le hM.le
            linarith
          · have hθ_eq : θ ⬝ᵥ vecSq Δ₁ = M ^ ((2 - p) / p) * (a⁻¹ ^ 2 * (R ⬝ᵥ vecSq Δ)) := by
              simp only [θ, Δ₁, dotProduct, highPrecTheta_apply, vecSq_apply, Pi.smul_apply,
                smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
            rw [hθ_eq] at hwt
            have hM_mul := mul_le_mul_of_nonneg_left hwt (Real.rpow_nonneg hM.le ((p - 2) / p))
            rw [← Real.rpow_add hM, show (p - 2) / p + 2 / p = 1 by field_simp [hp0.ne']; ring,
              Real.rpow_one, ← mul_assoc, ← Real.rpow_add hM,
              show (p - 2) / p + (2 - p) / p = 0 by field_simp [hp0.ne']; ring,
              Real.rpow_zero, one_mul, inv_pow] at hM_mul
            have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
            have ha2_M : a ^ 2 * M ≤ R ⬝ᵥ vecSq Δ := by
              have h := mul_le_mul_of_nonneg_left hM_mul ha2_pos.le
              rwa [← mul_assoc, mul_inv_cancel₀ ha2_pos.ne', one_mul] at h
            linarith
        have ha_quad : a * (M / 2) - a ^ 2 * M ≤ M / 2 := by
          have hsq : 0 ≤ (a - 1) * a * M := mul_nonneg (mul_nonneg (by linarith) ha_pos.le) hM.le
          nlinarith
        linarith
  refine ⟨hres_le, ?_⟩
  obtain ⟨xStar, hxStar_feas, _, hxStar_val⟩ := exists_isMinOn_lpNormVec hp0 hb
  let Δbar : Fin n → ℝ := (16 : ℝ)⁻¹ • (x - xStar)
  have hAΔbar : A *ᵥ Δbar = 0 := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hx, hxStar_feas, sub_self, smul_zero]
  have hx_sub : x - (16 : ℝ) • Δbar = xStar := by
    ext i
    simp [Δbar]
  have hsub := sub_le_mul_highPrecRes hp x Δbar
  rw [hx_sub, hxStar_val] at hsub
  have hres_bar := hres_le Δbar hAΔbar
  have h16p_nn : 0 ≤ 16 * p := by linarith
  exact hsub.trans (mul_le_mul_of_nonneg_left hres_bar h16p_nn)

/-- Case 2 progress and contraction (`omitted-proofs.tex:790-806`): when `runResidualSolver` returns
`.primal ΔSub` with `R ⬝ᵥ vecSq ΔSub < 2 * M`, the updated iterate `x' = x - (1 / (64 * p * κ)) •
ΔSub` is feasible, decreases `‖x‖_p^p` by at least `M / (2^9 * κ)` (hence `M / (2^9 * κ) ≤ gap`),
and contracts the optimality gap by `1 - 1 / (2^13 * p * κ)`. -/
theorem highPrec_case2_bound {A : Matrix (Fin d) (Fin n) ℝ} {b : Fin d → ℝ}
    {p M : ℝ} (hp : 2 ≤ p) (hM : 0 < M) {x ΔSub : Fin n → ℝ} (hx : A *ᵥ x = b)
    (hinv : lpNormVec p x ^ p - lpMinVal A b p ^ p ≤ 16 * p * M)
    (hfeas : highPrecAugMatrix A (highPrecGrad p x) *ᵥ ΔSub = highPrecAugRhs d M)
    (hnorm : lpNormVec p ΔSub ≤ 2 * highPrecResTarget n p M)
    (hquad : highPrecWeights p x ⬝ᵥ vecSq ΔSub < 2 * M) :
    let κ := highPrecKappa n p
    let x' := x - (1 / (64 * p * κ)) • ΔSub
    A *ᵥ x' = b ∧
      M / (2 ^ 9 * κ) ≤ lpNormVec p x ^ p - lpNormVec p x' ^ p ∧
      M / (2 ^ 9 * κ) ≤ lpNormVec p x ^ p - lpMinVal A b p ^ p ∧
      lpNormVec p x' ^ p - lpMinVal A b p ^ p ≤
        (1 - 1 / (2 ^ 13 * p * κ)) * (lpNormVec p x ^ p - lpMinVal A b p ^ p) := by
  intro κ x'
  have hp0 : 0 < p := by linarith
  have hκ1 : 1 ≤ κ := one_le_highPrecKappa n hp
  have hκ0 : 0 < κ := by linarith
  obtain ⟨hAΔ, hgΔ⟩ := (highPrecAugMatrix_mulVec_iff A (highPrecGrad p x) ΔSub M).mp hfeas
  have hx' : A *ᵥ x' = b := by
    dsimp [x']
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx, hAΔ, smul_zero, sub_zero]
  let Δ₁ : Fin n → ℝ := (1 / (64 * κ)) • ΔSub
  have hx'_eq : x' = x - (1 / p) • Δ₁ := by
    ext i
    simp only [x', Δ₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hgrad₁ : highPrecGrad p x ⬝ᵥ Δ₁ = M / (2 ^ 7 * κ) := by
    dsimp [Δ₁]
    rw [dotProduct_smul, smul_eq_mul, hgΔ]
    field_simp [hκ0.ne']
    ring
  have hquad₁ : highPrecWeights p x ⬝ᵥ vecSq Δ₁ ≤ M / (2 ^ 11 * κ) := by
    have hsm : highPrecWeights p x ⬝ᵥ vecSq Δ₁ =
        (1 / (64 * κ)) ^ 2 * (highPrecWeights p x ⬝ᵥ vecSq ΔSub) := by
      simp only [Δ₁, dotProduct, vecSq_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsm]
    have h1 : (1 / (64 * κ)) ^ 2 * (highPrecWeights p x ⬝ᵥ vecSq ΔSub) ≤
        (1 / (64 * κ)) ^ 2 * (2 * M) :=
      mul_le_mul_of_nonneg_left hquad.le (sq_nonneg _)
    have h2 : (1 / (64 * κ)) ^ 2 * (2 * M) = M / (2 ^ 11 * κ ^ 2) := by
      field_simp [hκ0.ne']
      ring
    have hκ2 : κ ≤ κ ^ 2 := by nlinarith
    have h3 : M / (2 ^ 11 * κ ^ 2) ≤ M / (2 ^ 11 * κ) :=
      div_le_div_of_nonneg_left hM.le (by positivity) (by nlinarith)
    exact h1.trans (h2 ▸ h3)
  have hpow₁ : lpNormVec p Δ₁ ^ p ≤ M / (2 ^ 8 * κ) := by
    have h1p : 1 ≤ p := by linarith
    have hΔ₁_norm : lpNormVec p Δ₁ ≤ M ^ (1 / p) / (16 * Real.sqrt κ) := by
      dsimp [Δ₁]
      rw [lpNormVec_smul h1p, abs_of_pos (by positivity : 0 < 1 / (64 * κ))]
      have hmul := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 1 / (64 * κ))
      rw [highPrecResTarget_def] at hmul
      have hident : 1 / (64 * κ) * (2 * (2 * Real.sqrt κ * M ^ (1 / p))) =
          M ^ (1 / p) / (16 * Real.sqrt κ) := by
        have hsqrt_sq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ0.le
        have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
        field_simp [hκ0.ne', hsqrt_pos.ne']
        nlinarith [hsqrt_sq]
      exact hmul.trans_eq hident
    have hpow_le := Real.rpow_le_rpow (lpNormVec_nonneg p Δ₁) hΔ₁_norm hp0.le
    rw [Real.div_rpow (Real.rpow_nonneg hM.le _) (by positivity), ← Real.rpow_mul hM.le,
      one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow_le
    have hden_ge : 2 ^ 8 * κ ≤ (16 * Real.sqrt κ) ^ p := by
      have h16_ge : (1 : ℝ) ≤ 16 * Real.sqrt κ := by
        have : 1 ≤ Real.sqrt κ := (Real.one_le_sqrt).mpr hκ1
        linarith
      have hexp := Real.rpow_le_rpow_of_exponent_le h16_ge hp
      have hsq : (16 * Real.sqrt κ) ^ (2 : ℝ) = 2 ^ 8 * κ := by
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt hκ0.le]
        ring
      exact hsq ▸ hexp
    exact hpow_le.trans (div_le_div_of_nonneg_left hM.le (by positivity) hden_ge)
  have hres_ge : M / (2 ^ 9 * κ) ≤ highPrecRes p x Δ₁ := by
    rw [highPrecRes_eq hp0 x Δ₁]
    have hcomb : M / (2 ^ 9 * κ) ≤ M / (2 ^ 7 * κ) - M / (2 ^ 11 * κ) - M / (2 ^ 8 * κ) := by
      have hfrac : (M / (2 ^ 7 * κ) - M / (2 ^ 11 * κ) - M / (2 ^ 8 * κ)) - M / (2 ^ 9 * κ) =
          3 * M / (2 ^ 11 * κ) := by
        field_simp [hκ0.ne']
        ring
      have hnn : 0 ≤ 3 * M / (2 ^ 11 * κ) := by positivity
      linarith
    linarith
  have hdec : M / (2 ^ 9 * κ) ≤ lpNormVec p x ^ p - lpNormVec p x' ^ p :=
    hres_ge.trans (hx'_eq ▸ highPrecRes_le_sub hp x Δ₁)
  have hopt_le : lpMinVal A b p ^ p ≤ lpNormVec p x' ^ p :=
    Real.rpow_le_rpow (lpMinVal_nonneg A b p) (lpMinVal_le p hx') hp0.le
  have hgap_lb : M / (2 ^ 9 * κ) ≤ lpNormVec p x ^ p - lpMinVal A b p ^ p := by linarith
  have hgap_dec :
      (1 / (2 ^ 13 * p * κ)) * (lpNormVec p x ^ p - lpMinVal A b p ^ p) ≤ M / (2 ^ 9 * κ) := by
    have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 1 / (2 ^ 13 * p * κ))
    have hid : 1 / (2 ^ 13 * p * κ) * (16 * p * M) = M / (2 ^ 9 * κ) := by
      field_simp [hp0.ne', hκ0.ne']
      ring
    exact hmul.trans_eq hid
  refine ⟨hx', hdec, hgap_lb, ?_⟩
  linarith

end CoreInvariantCases

end Papers.arxiv_2510_01729
