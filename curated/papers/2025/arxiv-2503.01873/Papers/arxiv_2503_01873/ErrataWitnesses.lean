module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Cheng, Qichen Liao, Fan Wu, Junlin Mu,
   Tengfei Han, Zhe Qiu, Lianqiang Li, Tianyi Liu, Fangzheng Miao, Keming Gao, Liang Wang, Zhen
   Zhang, Qiande Yin, "Online Pseudo-average Shifting Attention(PASA) for Robust Low-precision
   LLM Inference: Algorithms and Numerical Analysis", arXiv:2503.01873 (v1),
   https://arxiv.org/abs/2503.01873. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Counterexamples and Repaired Statements for Source Discrepancies in `arXiv:2503.01873v1`

This module formalizes concrete counterexamples on genuine matrix and real carriers together with
the exact repaired identities for four algebraic/sign discrepancies in the source preprint:

1. **Invertibility condition for `I - λ J`**: at `s = 2`, `λ = 1` gives an invertible matrix
   (`IsUnit`), whereas `λ = 1 / 2` gives a singular matrix (`¬ IsUnit`), refuting the stated
   condition `λ ≠ 1` in favor of `λ * s ≠ 1`.
2. **Sign in the general inverse of the rounded shifting matrix**: at `a = 1`, `b = 1 / 4`, `s = 2`,
   `(a • I - b • J) * ((1 / a) • I - (b / (a * (a - b * 2))) • J) ≠ I`, while replacing `-` with
   `+` yields the exact inverse `I`.
3. **Scaling denominator in the shifted key transpose identity**: for `α = 2`, `β = 1 / 2`,
   `s₂ = 2`, `d = 1`, `Kᵀ * M = (1 / α) • (Kᵀ - β • K̄ᵀ) ≠ (1 / β) • (Kᵀ - β • K̄ᵀ)`.
4. **Exponent sign in online softmax denominator and output updates**: for two scalar blocks
   `S₁ = 0`, `S₂ = 1`, `exp(m₂ - m₁) * 1 + exp(0) ≠ 1 + exp(-1) = exp(m₁ - m₂) * 1 + exp(0)`.
-/

public section

namespace Papers.arxiv_2503_01873

open scoped Matrix

private def allOnesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun _ _ ↦ (1 : ℝ))

private lemma allOnesMat_mul_allOnesMat (n : ℕ) :
    allOnesMat n * allOnesMat n = (n : ℝ) • allOnesMat n := by
  ext i j
  simp [allOnesMat, Matrix.mul_apply]

/-! ### 1. Invertibility Condition for `I - λ J` -/

/-- Counterexample to the necessity of `λ ≠ 1`: for `s = 2` and `λ = 1 ≥ 0`, the shifting matrix
`I - 1 • J` is invertible (`IsUnit`), being its own inverse. -/
theorem shiftingMatrix_isUnit_at_lambda_one :
    IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
  refine ⟨⟨1 - (1 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)),
    1 - (1 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ)), ?_, ?_⟩, rfl⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Counterexample to the sufficiency of `λ ≠ 1`: for `s = 2` and `λ = 1 / 2 ≥ 0` (`λ ≠ 1`), the
shifting matrix `I - (1 / 2) • J` is singular (`¬ IsUnit`). -/
theorem shiftingMatrix_not_isUnit_at_lambda_half :
    ¬ IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))) := by
  rintro ⟨u, hu⟩
  set M : Matrix (Fin 2) (Fin 2) ℝ := 1 - (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hinv : M * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← hu]; exact u.mul_inv
  have hrow : ∀ j : Fin 2, M 0 j + M 1 j = 0 := by
    intro j; fin_cases j <;> simp [M] <;> norm_num
  have h00 := congr_fun (congr_fun hinv 0) 0
  have h10 := congr_fun (congr_fun hinv 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h10
  have hsum :
      (M 0 0 + M 1 0) * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
        (M 0 1 + M 1 1) * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 := by
    linarith
  rw [hrow 0, hrow 1] at hsum
  norm_num at hsum

/-- Exact invertibility characterization for `I - λ • J` on `Fin s × Fin s`: `IsUnit (1 - λ • J)`
if and only if `λ * s ≠ 1`. -/
theorem shiftingMatrix_isUnit_iff (s : ℕ) (lam : ℝ) :
    IsUnit ((1 : Matrix (Fin s) (Fin s) ℝ) - lam • Matrix.of (fun _ _ ↦ (1 : ℝ))) ↔
      lam * (s : ℝ) ≠ 1 := by
  change IsUnit ((1 : Matrix (Fin s) (Fin s) ℝ) - lam • allOnesMat s) ↔ lam * (s : ℝ) ≠ 1
  constructor
  · rintro ⟨u, hu⟩ hcrit
    cases s with
    | zero => simp at hcrit
    | succ k =>
      have hinv : ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) - lam • allOnesMat (k + 1)) *
          (↑u⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) = 1 := by
        rw [← hu]; exact u.mul_inv
      have hcol : ∀ j : Fin (k + 1),
          ∑ i : Fin (k + 1),
            ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) - lam • allOnesMat (k + 1)) i j = 0 := by
        intro j
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, allOnesMat,
          Matrix.of_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast at hcrit ⊢
        linarith
      have hsum_id :
          ∑ i : Fin (k + 1), (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i 0 = 1 := by
        simp [Matrix.one_apply]
      have hsum_lhs :
          ∑ i : Fin (k + 1),
            (((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) - lam • allOnesMat (k + 1)) *
              (↑u⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)) i 0 =
          ∑ j : Fin (k + 1),
            (∑ i : Fin (k + 1),
              ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) - lam • allOnesMat (k + 1)) i j) *
              (↑u⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) j 0 := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hinv, hsum_id] at hsum_lhs
      simp_rw [hcol, zero_mul, Finset.sum_const_zero] at hsum_lhs
      norm_num at hsum_lhs
  · intro hne
    have h1 : 1 - lam * (s : ℝ) ≠ 0 := sub_ne_zero.mpr hne.symm
    set c := lam / (1 - lam * (s : ℝ))
    have hrl :
        ((1 : Matrix (Fin s) (Fin s) ℝ) - lam • allOnesMat s) * (1 + c • allOnesMat s) = 1 := by
      rw [sub_mul, mul_add, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, one_mul, allOnesMat_mul_allOnesMat, smul_smul, smul_smul]
      have hcoeff : c - lam - lam * c * (s : ℝ) = 0 := by dsimp [c]; field_simp [h1]; ring
      have hreorder :
          (1 : Matrix (Fin s) (Fin s) ℝ) + c • allOnesMat s -
            (lam • allOnesMat s + (lam * c * (s : ℝ)) • allOnesMat s) =
          1 + (c - lam - lam * c * (s : ℝ)) • allOnesMat s := by
        rw [sub_smul, sub_smul]; abel
      rw [hreorder, hcoeff, zero_smul, add_zero]
    have hlr :
        (1 + c • allOnesMat s) * ((1 : Matrix (Fin s) (Fin s) ℝ) - lam • allOnesMat s) = 1 := by
      rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_smul, one_mul, allOnesMat_mul_allOnesMat, smul_smul, smul_smul]
      have hcoeff : c - lam - c * lam * (s : ℝ) = 0 := by dsimp [c]; field_simp [h1]; ring
      have hreorder :
          (1 : Matrix (Fin s) (Fin s) ℝ) - lam • allOnesMat s +
            (c • allOnesMat s - (c * lam * (s : ℝ)) • allOnesMat s) =
          1 + (c - lam - c * lam * (s : ℝ)) • allOnesMat s := by
        rw [sub_smul, sub_smul]; abel
      rw [hreorder, hcoeff, zero_smul, add_zero]
    exact ⟨⟨1 - lam • allOnesMat s, 1 + c • allOnesMat s, hrl, hlr⟩, rfl⟩

/-! ### 2. Sign in the General Inverse of the Rounded Shifting Matrix -/

/-- Counterexample showing that `(1 / a) • I - (b / (a * (a - b * s))) • J` (with a minus sign) is
not the inverse of `a • I - b • J` at `a = 1`, `b = 1 / 4`, `s = 2`. -/
theorem roundedShifting_printed_inv_ne_one :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    let a : ℝ := 1
    let b : ℝ := 1 / 4
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) - b • J) *
      ((1 / a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (b / (a * (a - b * 2))) • J) ≠ 1 := by
  intro J a b h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [J, a, b, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply, smul_eq_mul] at h00
  norm_num at h00

/-- Positive verification that replacing `-` with `+` gives the exact inverse at
`a = 1`, `b = 1 / 4`, `s = 2`. -/
theorem roundedShifting_corrected_inv_eq_one :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    let a : ℝ := 1
    let b : ℝ := 1 / 4
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) - b • J) *
      ((1 / a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (b / (a * (a - b * 2))) • J) = 1 := by
  intro J a b
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, a, b, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-! ### 3. Scaling Denominator in the Shifted Key Transpose Identity -/

/-- Exact shifted key transpose identity `Kᵀ * M = (1 / α) • (Kᵀ - β • K̄ᵀ)` for
`M = (1 / α) • I - (β / (α * s₂)) • J` and sequence-averaged matrix
`K̄_{r, c} = (∑ k, K_{k, c}) / s₂`. -/
theorem keyTranspose_mul_shiftingMatrix (d s₂ : ℕ) (alpha beta : ℝ)
    (K : Matrix (Fin s₂) (Fin d) ℝ) :
    let J : Matrix (Fin s₂) (Fin s₂) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    let M : Matrix (Fin s₂) (Fin s₂) ℝ :=
      (1 / alpha) • 1 - (beta / (alpha * (s₂ : ℝ))) • J
    let K_bar : Matrix (Fin s₂) (Fin d) ℝ :=
      Matrix.of (fun _ c ↦ (∑ k : Fin s₂, K k c) / (s₂ : ℝ))
    Kᵀ * M = (1 / alpha) • (Kᵀ - beta • K_barᵀ) := by
  intro J M K_bar
  ext c j
  simp only [J, M, K_bar, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_sub, mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.sum_mul]
  ring

/-- Counterexample showing `Kᵀ * M ≠ (1 / β) • (Kᵀ - β • K̄ᵀ)` at `α = 2`, `β = 1 / 2`, `s₂ = 2`,
`d = 1` (since the overall prefactor is `1 / α = 1 / 2`, not `1 / β = 2`). -/
theorem keyTranspose_mul_shiftingMatrix_ne_div_beta :
    let alpha : ℝ := 2
    let beta : ℝ := 1 / 2
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / alpha) • 1 - (beta / (alpha * 2)) • J
    let K : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun r _ ↦ if r = 0 then (1 : ℝ) else 0)
    let K_bar : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of (fun _ c ↦ (∑ k : Fin 2, K k c) / 2)
    Kᵀ * M ≠ (1 / beta) • (Kᵀ - beta • K_barᵀ) := by
  intro alpha beta J M K K_bar h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [alpha, beta, J, M, K, K_bar, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply, smul_eq_mul,
    ↓reduceIte, Fin.isValue, one_ne_zero] at h00
  norm_num at h00

/-! ### 4. Exponent Sign in Online Softmax Denominator and Output Updates -/

/-- Two-block scalar witness (`S₁ = 0`, `S₂ = 1`, `m₁ = 0`, `m₂ = 1`, `l₁ = 1`): using
`exp(m₂ - m₁)` instead of `exp(m₁ - m₂)` yields `exp 1 + 1 ≠ 1 + exp (-1)`. -/
theorem online_softmax_denom_sign_mismatch :
    let m₁ : ℝ := 0
    let m₂ : ℝ := max m₁ 1
    Real.exp (m₂ - m₁) * 1 + Real.exp 0 ≠ 1 + Real.exp (-1) ∧
      Real.exp (m₁ - m₂) * 1 + Real.exp 0 = 1 + Real.exp (-1) := by
  intro m₁ m₂
  have hm₂ : m₂ = 1 := by simp [m₁, m₂]
  rw [hm₂]
  simp only [m₁, sub_zero, zero_sub, mul_one, Real.exp_zero, ne_eq]
  refine ⟨?_, add_comm _ _⟩
  intro h
  have hexp : Real.exp 1 = Real.exp (-1) := by linarith
  have h1 : (1 : ℝ) = -1 := Real.exp_injective hexp
  norm_num at h1

/-- Two-block scalar witness (`S₁ = 0`, `S₂ = 1`, `V₁ = V₂ = 1`) for the unnormalized output
update: `exp(m₂ - m₁) * 1 + exp(0) * 1 ≠ 1 + exp(-1) = exp(m₁ - m₂) * 1 + exp(0) * 1`. -/
theorem online_softmax_output_sign_mismatch :
    let m₁ : ℝ := 0
    let m₂ : ℝ := max m₁ 1
    Real.exp (m₂ - m₁) * 1 + Real.exp 0 * 1 ≠ 1 + Real.exp (-1) ∧
      Real.exp (m₁ - m₂) * 1 + Real.exp 0 * 1 = 1 + Real.exp (-1) := by
  simpa only [mul_one] using online_softmax_denom_sign_mismatch

end Papers.arxiv_2503_01873
