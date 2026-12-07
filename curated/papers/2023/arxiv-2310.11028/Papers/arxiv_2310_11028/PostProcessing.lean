module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Varun Srivastava, Mert
   Pilanci, "Matrix Compression via Randomized Low Rank and Low Precision Factorization",
   arXiv:2310.11028 (v1), https://arxiv.org/abs/2310.11028. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Affine Scale-and-Shift Post-Processing (`arXiv:2310.11028v1`)

Closed-form optimal affine scale-and-shift post-processing (`normalize and shift`) minimizing the
Frobenius reconstruction error `‖α • Y + β • J - X‖_F²` over scalar multipliers `(α, β) ∈ ℝ × ℝ`
and the all-ones matrix `J = allOnesMatrix n d`, together with orthogonality of the optimal
residual, uniqueness under non-degeneracy, comparison against unshifted `Y`, and a concrete `2 × 2`
witness under standard Lean axioms.

## Main declarations

- `allOnesMatrix`, `normalizeShiftDenom`, `normalizeShiftAlpha`, `normalizeShiftBeta`.
- `normalizeShiftDenom_eq_norm_sub_mean_sq`, `normalizeShiftDenom_nonneg`,
  `inner_normalizeShift_residual_eq_zero`, `frobenius_affine_sub_eq_add_sq`,
  `frobenius_normalizeShift_le`, `frobenius_normalizeShift_eq_iff`,
  `frobenius_normalizeShift_lt_of_ne`, `frobenius_normalizeShift_le_self`,
  `exists_fin_two_postProcessing_witness`.

## Source correspondence

- `\label{app:additional-numerical-simulations}` (Appendix J.1, *"Normalize and shift"*,
  `arXiv:2310.11028v1`, `main.tex` lines 2924–2945): `allOnesMatrix`, `normalizeShiftDenom`,
  `normalizeShiftAlpha`, `normalizeShiftBeta`, `inner_normalizeShift_residual_eq_zero`,
  `frobenius_normalizeShift_le`, `frobenius_normalizeShift_eq_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_11028

open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. All-ones matrix, variance denominator, and closed-form `(α*, β*)` -/

/-- The `n × d` all-ones matrix `J` used for additive constant shift post-processing. -/
def allOnesMatrix (n d : ℕ) : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def (n d : ℕ) :
    allOnesMatrix n d = Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

@[simp] theorem allOnesMatrix_apply (n d : ℕ) (i : Fin n) (j : Fin d) :
    allOnesMatrix n d i j = 1 := by rfl

/-- Squared Frobenius norm of `allOnesMatrix n d` equals `n * d`. -/
@[simp] theorem norm_sq_allOnesMatrix (n d : ℕ) :
    ‖allOnesMatrix n d‖ ^ 2 = (n : ℝ) * (d : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [allOnesMatrix]

/-- Frobenius inner product with `allOnesMatrix n d` equals the sum of all matrix entries. -/
theorem inner_allOnesMatrix_eq_sum {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    ⟪A, allOnesMatrix n d⟫ = ∑ i : Fin n, ∑ j : Fin d, A i j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp [allOnesMatrix]

/-- Denominator `‖Y‖_F² - ⟪Y, J⟫² / (n * d)` in the closed-form scale factor `α*`. -/
noncomputable def normalizeShiftDenom {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  ‖Y‖ ^ 2 - ⟪Y, allOnesMatrix n d⟫ ^ 2 / ((n : ℝ) * (d : ℝ))

theorem normalizeShiftDenom_def {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) :
    normalizeShiftDenom Y = ‖Y‖ ^ 2 - ⟪Y, allOnesMatrix n d⟫ ^ 2 / ((n : ℝ) * (d : ℝ)) := by
  rfl

private lemma frobenius_real_inner_smul_left {n d : ℕ} (r : ℝ)
    (A B : Matrix (Fin n) (Fin d) ℝ) : ⟪r • A, B⟫ = r * ⟪A, B⟫ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.smul_apply, smul_eq_mul, mul_assoc]

private lemma frobenius_real_inner_smul_right {n d : ℕ} (r : ℝ)
    (A B : Matrix (Fin n) (Fin d) ℝ) : ⟪A, r • B⟫ = r * ⟪A, B⟫ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]

private lemma inner_sub_mean_allOnesMatrix {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) :
    ⟪Y - (⟪Y, allOnesMatrix n d⟫ / ((n : ℝ) * (d : ℝ))) • allOnesMatrix n d,
      allOnesMatrix n d⟫ = 0 := by
  by_cases hnd : n = 0 ∨ d = 0
  · rcases hnd with rfl | rfl <;> simp
  · push Not at hnd
    have hnd_ne : ((n : ℝ) * (d : ℝ)) ≠ 0 := by
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hnd.1) (Nat.cast_ne_zero.mpr hnd.2)
    rw [inner_sub_left, frobenius_real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_sq_allOnesMatrix, div_mul_cancel₀ _ hnd_ne, sub_self]

/-- Identity equating `normalizeShiftDenom Y` to the centered Frobenius energy
`‖Y - (⟪Y, J⟫ / (n * d)) • J‖_F²`. -/
theorem normalizeShiftDenom_eq_norm_sub_mean_sq {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) :
    normalizeShiftDenom Y =
      ‖Y - (⟪Y, allOnesMatrix n d⟫ / ((n : ℝ) * (d : ℝ))) • allOnesMatrix n d‖ ^ 2 := by
  by_cases hnd : n = 0 ∨ d = 0
  · rcases hnd with rfl | rfl <;>
      simp [normalizeShiftDenom_def, Subsingleton.elim Y 0,
        Subsingleton.elim (allOnesMatrix _ _) 0]
  · push Not at hnd
    have hnd_ne : ((n : ℝ) * (d : ℝ)) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hnd.1) (Nat.cast_ne_zero.mpr hnd.2)
    set J := allOnesMatrix n d
    set c : ℝ := ⟪Y, J⟫ / ((n : ℝ) * (d : ℝ))
    have hnorm := norm_sub_sq_real Y (c • J)
    rw [frobenius_real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_sq_allOnesMatrix] at hnorm
    have h1 : 2 * (c * ⟪Y, J⟫) = 2 * (⟪Y, J⟫ ^ 2 / ((n : ℝ) * (d : ℝ))) := by
      dsimp only [c]; ring
    have h2 : c ^ 2 * ((n : ℝ) * (d : ℝ)) = ⟪Y, J⟫ ^ 2 / ((n : ℝ) * (d : ℝ)) := by
      dsimp only [c]; field_simp [hnd_ne]
    rw [hnorm, h1, h2, normalizeShiftDenom_def]
    ring

/-- Nonnegativity of `normalizeShiftDenom Y` for every matrix `Y`. -/
theorem normalizeShiftDenom_nonneg {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) :
    0 ≤ normalizeShiftDenom Y := by
  rw [normalizeShiftDenom_eq_norm_sub_mean_sq]; exact sq_nonneg _

/-- Positivity of `normalizeShiftDenom Y` implies nonemptiness `0 < (n : ℝ) * (d : ℝ)`. -/
theorem pos_mul_of_normalizeShiftDenom_pos {n d : ℕ} {Y : Matrix (Fin n) (Fin d) ℝ}
    (hden : 0 < normalizeShiftDenom Y) : 0 < (n : ℝ) * (d : ℝ) := by
  by_contra! hle
  have hnd : n = 0 ∨ d = 0 := by
    by_contra! hne
    have : 0 < (n : ℝ) * (d : ℝ) := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne.1))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne.2))
    linarith
  rcases hnd with rfl | rfl
  · simp [normalizeShiftDenom_def, Subsingleton.elim Y 0] at hden
  · simp [normalizeShiftDenom_def, Subsingleton.elim Y 0] at hden

/-- Optimal scaling factor `α*` in affine normalize-and-shift post-processing. -/
noncomputable def normalizeShiftAlpha {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  (⟪X, Y⟫ - ⟪X, allOnesMatrix n d⟫ * ⟪Y, allOnesMatrix n d⟫ / ((n : ℝ) * (d : ℝ))) /
    normalizeShiftDenom Y

theorem normalizeShiftAlpha_def {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) :
    normalizeShiftAlpha X Y =
      (⟪X, Y⟫ - ⟪X, allOnesMatrix n d⟫ * ⟪Y, allOnesMatrix n d⟫ / ((n : ℝ) * (d : ℝ))) /
        normalizeShiftDenom Y := by rfl

/-- Optimal bias shift `β*` in affine normalize-and-shift post-processing. -/
noncomputable def normalizeShiftBeta {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  (⟪X, allOnesMatrix n d⟫ - normalizeShiftAlpha X Y * ⟪Y, allOnesMatrix n d⟫) /
    ((n : ℝ) * (d : ℝ))

theorem normalizeShiftBeta_def {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) :
    normalizeShiftBeta X Y =
      (⟪X, allOnesMatrix n d⟫ - normalizeShiftAlpha X Y * ⟪Y, allOnesMatrix n d⟫) /
        ((n : ℝ) * (d : ℝ)) := by rfl

/-- Equivalent mean-difference form `β* = ⟪X, J⟫ / (n d) - (⟪Y, J⟫ / (n d)) * α*`. -/
theorem normalizeShiftBeta_eq_sub_mul {n d : ℕ} (X Y : Matrix (Fin n) (Fin d) ℝ) :
    normalizeShiftBeta X Y =
      ⟪X, allOnesMatrix n d⟫ / ((n : ℝ) * (d : ℝ)) -
        (⟪Y, allOnesMatrix n d⟫ / ((n : ℝ) * (d : ℝ))) * normalizeShiftAlpha X Y := by
  rw [normalizeShiftBeta_def]; ring

/-! ### 2. Normal equations, Pythagorean decomposition, global optimality, and uniqueness -/

/-- Normal equations: when `0 < normalizeShiftDenom Y`, the optimal residual
`α* • Y + β* • J - X` is orthogonal in Frobenius inner product to both `Y` and `J`. -/
theorem inner_normalizeShift_residual_eq_zero {n d : ℕ} {Y : Matrix (Fin n) (Fin d) ℝ}
    (X : Matrix (Fin n) (Fin d) ℝ) (hden : 0 < normalizeShiftDenom Y) :
    ⟪normalizeShiftAlpha X Y • Y + normalizeShiftBeta X Y • allOnesMatrix n d - X, Y⟫ = 0 ∧
      ⟪normalizeShiftAlpha X Y • Y + normalizeShiftBeta X Y • allOnesMatrix n d - X,
        allOnesMatrix n d⟫ = 0 := by
  have hnd_pos : 0 < (n : ℝ) * (d : ℝ) := pos_mul_of_normalizeShiftDenom_pos hden
  set J := allOnesMatrix n d
  set α := normalizeShiftAlpha X Y
  set β := normalizeShiftBeta X Y
  have hJ : ⟪α • Y + β • J - X, J⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, frobenius_real_inner_smul_left,
      frobenius_real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sq_allOnesMatrix]
    dsimp only [β]
    rw [normalizeShiftBeta_def, div_mul_cancel₀ _ hnd_pos.ne']
    ring
  have hY : ⟪α • Y + β • J - X, Y⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, frobenius_real_inner_smul_left,
      frobenius_real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm Y J]
    have hα_mul : α * normalizeShiftDenom Y =
        ⟪X, Y⟫ - ⟪X, J⟫ * ⟪Y, J⟫ / ((n : ℝ) * (d : ℝ)) :=
      div_mul_cancel₀ _ hden.ne'
    have hβ_mul : β * ((n : ℝ) * (d : ℝ)) = ⟪X, J⟫ - α * ⟪Y, J⟫ :=
      div_mul_cancel₀ _ hnd_pos.ne'
    rw [normalizeShiftDenom_def] at hα_mul
    have h1 : α * ‖Y‖ ^ 2 + β * ⟪Y, J⟫ - ⟪X, Y⟫ =
        α * (‖Y‖ ^ 2 - ⟪Y, J⟫ ^ 2 / ((n : ℝ) * (d : ℝ))) +
          (β * ((n : ℝ) * (d : ℝ)) + α * ⟪Y, J⟫) * (⟪Y, J⟫ / ((n : ℝ) * (d : ℝ))) -
          ⟪X, Y⟫ := by
      have hn0 : (n : ℝ) ≠ 0 := left_ne_zero_of_mul hnd_pos.ne'
      have hd0 : (d : ℝ) ≠ 0 := right_ne_zero_of_mul hnd_pos.ne'
      field_simp; ring
    rw [h1, hα_mul, hβ_mul]
    ring
  exact ⟨hY, hJ⟩

/-- Exact Pythagorean identity around the optimal affine approximation `(α*, β*)`:
`‖α • Y + β • J - X‖_F² = ‖α* • Y + β* • J - X‖_F² + ‖(α - α*) • Y + (β - β*) • J‖_F²`. -/
theorem frobenius_affine_sub_eq_add_sq {n d : ℕ} {Y : Matrix (Fin n) (Fin d) ℝ}
    (X : Matrix (Fin n) (Fin d) ℝ) (hden : 0 < normalizeShiftDenom Y) (α β : ℝ) :
    ‖α • Y + β • allOnesMatrix n d - X‖ ^ 2 =
      ‖normalizeShiftAlpha X Y • Y + normalizeShiftBeta X Y • allOnesMatrix n d - X‖ ^ 2 +
        ‖(α - normalizeShiftAlpha X Y) • Y + (β - normalizeShiftBeta X Y) •
          allOnesMatrix n d‖ ^ 2 := by
  set J := allOnesMatrix n d
  set α₀ := normalizeShiftAlpha X Y
  set β₀ := normalizeShiftBeta X Y
  set R₀ := α₀ • Y + β₀ • J - X
  set D := (α - α₀) • Y + (β - β₀) • J
  have hsum : α • Y + β • J - X = R₀ + D := by
    dsimp only [R₀, D]
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨hRY, hRJ⟩ := inner_normalizeShift_residual_eq_zero X hden
  have horth : ⟪R₀, D⟫ = 0 := by
    dsimp only [D]
    rw [inner_add_right, frobenius_real_inner_smul_right, frobenius_real_inner_smul_right, hRY,
      hRJ, mul_zero, mul_zero, add_zero]
  rw [hsum, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Orthogonal energy decomposition of a linear combination `a • Y + b • J` into centered
and constant-all-ones components. -/
private lemma norm_smul_add_smul_allOnesMatrix_sq {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ)
    (a b : ℝ) :
    ‖a • Y + b • allOnesMatrix n d‖ ^ 2 =
      a ^ 2 * normalizeShiftDenom Y +
        (a * (⟪Y, allOnesMatrix n d⟫ / ((n : ℝ) * (d : ℝ))) + b) ^ 2 *
          ((n : ℝ) * (d : ℝ)) := by
  set J := allOnesMatrix n d
  set μ : ℝ := ⟪Y, J⟫ / ((n : ℝ) * (d : ℝ))
  set Y₀ := Y - μ • J
  have hdec : a • Y + b • J = a • Y₀ + (a * μ + b) • J := by
    dsimp only [Y₀]; ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have horth : ⟪a • Y₀, (a * μ + b) • J⟫ = 0 := by
    rw [frobenius_real_inner_smul_left, frobenius_real_inner_smul_right,
      inner_sub_mean_allOnesMatrix Y, mul_zero, mul_zero]
  rw [hdec, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, ← normalizeShiftDenom_eq_norm_sub_mean_sq,
    norm_sq_allOnesMatrix]

/-- Global optimality of `(α*, β*)` for `‖α • Y + β • J - X‖_F²`. -/
theorem frobenius_normalizeShift_le {n d : ℕ} {Y : Matrix (Fin n) (Fin d) ℝ}
    (X : Matrix (Fin n) (Fin d) ℝ) (hden : 0 < normalizeShiftDenom Y) (α β : ℝ) :
    ‖normalizeShiftAlpha X Y • Y + normalizeShiftBeta X Y • allOnesMatrix n d - X‖ ^ 2 ≤
      ‖α • Y + β • allOnesMatrix n d - X‖ ^ 2 := by
  rw [frobenius_affine_sub_eq_add_sq X hden α β]
  linarith [sq_nonneg ‖(α - normalizeShiftAlpha X Y) • Y +
    (β - normalizeShiftBeta X Y) • allOnesMatrix n d‖]

/-- Uniqueness of the optimal pair `(α*, β*)`: equality holds if and only if
`α = α*` and `β = β*`. -/
theorem frobenius_normalizeShift_eq_iff {n d : ℕ} {Y : Matrix (Fin n) (Fin d) ℝ}
    (X : Matrix (Fin n) (Fin d) ℝ) (hden : 0 < normalizeShiftDenom Y) (α β : ℝ) :
    ‖α • Y + β • allOnesMatrix n d - X‖ ^ 2 =
        ‖normalizeShiftAlpha X Y • Y + normalizeShiftBeta X Y • allOnesMatrix n d - X‖ ^ 2 ↔
      α = normalizeShiftAlpha X Y ∧ β = normalizeShiftBeta X Y := by
  have hnd_pos : 0 < (n : ℝ) * (d : ℝ) := pos_mul_of_normalizeShiftDenom_pos hden
  rw [frobenius_affine_sub_eq_add_sq X hden α β, add_eq_left,
    norm_smul_add_smul_allOnesMatrix_sq]
  constructor
  · intro hzero
    have ht1 : 0 ≤ (α - normalizeShiftAlpha X Y) ^ 2 * normalizeShiftDenom Y :=
      mul_nonneg (sq_nonneg _) hden.le
    have ht2 : 0 ≤ ((α - normalizeShiftAlpha X Y) *
        (⟪Y, allOnesMatrix n d⟫ / ((n : ℝ) * (d : ℝ))) + (β - normalizeShiftBeta X Y)) ^ 2 *
          ((n : ℝ) * (d : ℝ)) := mul_nonneg (sq_nonneg _) hnd_pos.le
    have hz1 : (α - normalizeShiftAlpha X Y) ^ 2 * normalizeShiftDenom Y = 0 := by linarith
    have hz2 : ((α - normalizeShiftAlpha X Y) *
        (⟪Y, allOnesMatrix n d⟫ / ((n : ℝ) * (d : ℝ))) + (β - normalizeShiftBeta X Y)) ^ 2 *
          ((n : ℝ) * (d : ℝ)) = 0 := by linarith
    have hα : α = normalizeShiftAlpha X Y := by
      have ha2 : (α - normalizeShiftAlpha X Y) ^ 2 = 0 :=
        (mul_eq_zero.mp hz1).resolve_right hden.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha2)
    have hβ : β = normalizeShiftBeta X Y := by
      rw [hα, sub_self, zero_mul, zero_add] at hz2
      have hb2 : (β - normalizeShiftBeta X Y) ^ 2 = 0 :=
        (mul_eq_zero.mp hz2).resolve_right hnd_pos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb2)
    exact ⟨hα, hβ⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Strict suboptimality whenever `(α, β) ≠ (α*, β*)`. -/
theorem frobenius_normalizeShift_lt_of_ne {n d : ℕ} {Y : Matrix (Fin n) (Fin d) ℝ}
    (X : Matrix (Fin n) (Fin d) ℝ) (hden : 0 < normalizeShiftDenom Y) {α β : ℝ}
    (hne : α ≠ normalizeShiftAlpha X Y ∨ β ≠ normalizeShiftBeta X Y) :
    ‖normalizeShiftAlpha X Y • Y + normalizeShiftBeta X Y • allOnesMatrix n d - X‖ ^ 2 <
      ‖α • Y + β • allOnesMatrix n d - X‖ ^ 2 := by
  refine lt_of_le_of_ne (frobenius_normalizeShift_le X hden α β) ?_
  intro heq
  have hpair := (frobenius_normalizeShift_eq_iff X hden α β).mp heq.symm
  rcases hne with h | h
  · exact h hpair.1
  · exact h hpair.2

/-- Non-strict improvement of normalize-and-shift over the raw factorization `Y` (`α = 1, β = 0`).
-/
theorem frobenius_normalizeShift_le_self {n d : ℕ} {Y : Matrix (Fin n) (Fin d) ℝ}
    (X : Matrix (Fin n) (Fin d) ℝ) (hden : 0 < normalizeShiftDenom Y) :
    ‖normalizeShiftAlpha X Y • Y + normalizeShiftBeta X Y • allOnesMatrix n d - X‖ ^ 2 ≤
      ‖Y - X‖ ^ 2 := by
  simpa using frobenius_normalizeShift_le X hden 1 0

/-- Concrete `2 × 2` witness demonstrating strict normalize-and-shift improvement (`0 < 10`) and
exact closed-form recovery `α* = 2`, `β* = 1` on `X = ![![3, 1], ![1, 3]]` and
`Y = ![![1, 0], ![0, 1]]`. -/
theorem exists_fin_two_postProcessing_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      0 < normalizeShiftDenom Y ∧ normalizeShiftAlpha X Y = 2 ∧ normalizeShiftBeta X Y = 1 ∧
      ‖normalizeShiftAlpha X Y • Y + normalizeShiftBeta X Y • allOnesMatrix 2 2 - X‖ ^ 2 = 0 ∧
      ‖Y - X‖ ^ 2 = 10 ∧
      ‖normalizeShiftAlpha X Y • Y + normalizeShiftBeta X Y • allOnesMatrix 2 2 - X‖ ^ 2 <
        ‖Y - X‖ ^ 2 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := ![![3, 1], ![1, 3]]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 1]]
  have hJ : ⟪Y, allOnesMatrix 2 2⟫ = 2 := by
    rw [inner_allOnesMatrix_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [Y]
  have hXJ : ⟪X, allOnesMatrix 2 2⟫ = 8 := by
    rw [inner_allOnesMatrix_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [X]
  have hXY : ⟪X, Y⟫ = 6 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [X, Y]
  have hY2 : ‖Y‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [Y]
  have hden : normalizeShiftDenom Y = 1 := by
    rw [normalizeShiftDenom_def, hY2, hJ]; norm_num
  have hα : normalizeShiftAlpha X Y = 2 := by
    rw [normalizeShiftAlpha_def, hXY, hXJ, hJ, hden]; norm_num
  have hβ : normalizeShiftBeta X Y = 1 := by
    rw [normalizeShiftBeta_def, hXJ, hJ, hα]; norm_num
  have hopt0 :
      normalizeShiftAlpha X Y • Y + normalizeShiftBeta X Y • allOnesMatrix 2 2 - X = 0 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      allOnesMatrix_apply, hα, hβ]
    dsimp only [X, Y]
    fin_cases i <;> fin_cases j <;> norm_num
  have hopt_sq :
      ‖normalizeShiftAlpha X Y • Y + normalizeShiftBeta X Y • allOnesMatrix 2 2 - X‖ ^ 2 = 0 := by
    rw [hopt0, norm_zero, sq, mul_zero]
  have hYX : ‖Y - X‖ ^ 2 = 10 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.sub_apply]
    dsimp only [X, Y]
    norm_num
  exact ⟨X, Y, by linarith, hα, hβ, hopt_sq, hYX, by linarith⟩

end Papers.arxiv_2310_11028
