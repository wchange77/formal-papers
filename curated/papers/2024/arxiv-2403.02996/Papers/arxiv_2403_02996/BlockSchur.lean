module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Prabhat, Raktim Bhattacharya, "A
   Convex Optimization Framework for Computing Robustness Margins of Kalman Filters",
   arXiv:2403.02996 (v1), https://arxiv.org/abs/2403.02996v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02996.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Shared Block-Diagonal Schur Complements, Nonnegative-Orthant LMI Equivalences, and PSD Bounds

Shared matrix-inequality infrastructure used by the discrete-time (`DiscreteKalmanLMI`),
continuous-time (`ContinuousKalmanBucyLMI`), and aerospace (`AerospaceApplications`) modules for
Himanshu Prabhat and Raktim Bhattacharya, *A Convex Optimization Framework for Computing Robustness
Margins of Kalman Filters* (`arXiv:2403.02996v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Strict block-diagonal Schur complements**: `posDef_fromBlocks_zero`,
   `inv_fromBlocks_zero_of_posDef`, `fromCols_mul_fromBlocks_zero_mul_transpose`,
   `posSemidef_fromBlocks_two_diag_iff`, `posSemidef_fromBlocks_three_diag_iff`, and
   `neg_posSemidef_fromBlocks_two_diag_iff`.
2. **Nonnegative-orthant (boundary-inclusive) diagonal Schur complements**:
   `posSemidef_fromBlocks_diag_nonneg_iff`, `posSemidef_fromBlocks_two_diag_nonneg_iff`,
   `posSemidef_fromBlocks_posDef_two_diag_nonneg_iff`, and
   `neg_posSemidef_fromBlocks_two_diag_nonneg_iff`, characterizing LMIs with
   $\eta \in \mathbb{R}_+^m$ and $\zeta \in \mathbb{R}_+^p$ including zero-precision boundary
   points (sparse sensing).
3. **Null-diagonal column vanishing, block linearity, Gram trace bound, and diagonal dominance**:
   `entry_eq_zero_of_posSemidef_of_diag_eq_zero`, `fromCols_linear_comb`, `fromBlocks_linear_comb`,
   `diagonal_linear_comb`, `neg_diagonal_linear_comb`, `trace_mul_transpose_self_nonneg`,
   `posSemidef_trace_smul_one_sub_mul_transpose`, and `posSemidef_of_diag_dominant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02996

open Matrix
open scoped MatrixOrder

/-! ### 1. Strict block-diagonal Schur complements and block linearity -/

section StrictBlockSchur

/-- Block-diagonal combination of two positive definite matrices is positive definite. -/
theorem posDef_fromBlocks_zero {n₁ n₂ : Type*} [Finite n₁] [Finite n₂]
    {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ} (h₁ : D₁.PosDef) (h₂ : D₂.PosDef) :
    (fromBlocks D₁ 0 0 D₂).PosDef := by
  have := Fintype.ofFinite n₁
  have := Fintype.ofFinite n₂
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_fromBlocks_iff.mpr ⟨h₁.isHermitian, by simp, by simp, h₂.isHermitian⟩)
    fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (fromBlocks D₁ 0 0 D₂ *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (D₁ *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ (D₂ *ᵥ (x ∘ Sum.inr)) := by
    rw [fromBlocks_mulVec, dotProduct_block]
    simp
  rw [hquad]
  by_cases hx₁ : x ∘ Sum.inl = 0
  · have hx₂ : x ∘ Sum.inr ≠ 0 := fun h ↦ hx (by
      ext (i | j)
      · exact congrFun hx₁ i
      · exact congrFun h j)
    exact add_pos_of_nonneg_of_pos (h₁.posSemidef.dotProduct_mulVec_nonneg _)
      (h₂.dotProduct_mulVec_pos hx₂)
  · exact add_pos_of_pos_of_nonneg (h₁.dotProduct_mulVec_pos hx₁)
      (h₂.posSemidef.dotProduct_mulVec_nonneg _)

/-- Inverse of a positive definite $2 \times 2$ block-diagonal matrix. -/
theorem inv_fromBlocks_zero_of_posDef {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ}
    (h₁ : D₁.PosDef) (h₂ : D₂.PosDef) :
    (fromBlocks D₁ 0 0 D₂)⁻¹ = fromBlocks D₁⁻¹ 0 0 D₂⁻¹ := by
  rw [inv_fromBlocks_zero₁₂_of_isUnit_iff D₁ 0 D₂ ⟨fun _ ↦ h₂.isUnit, fun _ ↦ h₁.isUnit⟩]
  simp

/-- Quadratic product of a two-column block matrix against a $2 \times 2$ block-diagonal matrix. -/
theorem fromCols_mul_fromBlocks_zero_mul_transpose {n n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] (L₁ : Matrix n n₁ ℝ) (L₂ : Matrix n n₂ ℝ)
    (S₁ : Matrix n₁ n₁ ℝ) (S₂ : Matrix n₂ n₂ ℝ) :
    fromCols L₁ L₂ * fromBlocks S₁ 0 0 S₂ * (fromCols L₁ L₂)ᵀ =
      L₁ * S₁ * L₁ᵀ + L₂ * S₂ * L₂ᵀ := by
  rw [fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
  simp

/-- Strict Schur complement equivalence for a $3 \times 3$ block LMI with two positive definite
diagonal blocks $D_1, D_2 \succ 0$. -/
theorem posSemidef_fromBlocks_two_diag_iff {n n₁ n₂ : Type*}
    [Finite n] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A₁₁ : Matrix n n ℝ) (L₁ : Matrix n n₁ ℝ) (L₂ : Matrix n n₂ ℝ)
    {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ} (h₁ : D₁.PosDef) (h₂ : D₂.PosDef) :
    (fromBlocks A₁₁ (fromCols L₁ L₂) (fromCols L₁ L₂)ᵀ (fromBlocks D₁ 0 0 D₂)).PosSemidef ↔
      (A₁₁ - L₁ * D₁⁻¹ * L₁ᵀ - L₂ * D₂⁻¹ * L₂ᵀ).PosSemidef := by
  have hD : (fromBlocks D₁ 0 0 D₂).PosDef := posDef_fromBlocks_zero h₁ h₂
  let _ : Invertible (fromBlocks D₁ 0 0 D₂) := hD.isUnit.invertible
  have hschur := hD.fromBlocks₂₂ A₁₁ (fromCols L₁ L₂)
  simp only [conjTranspose_eq_transpose_of_trivial] at hschur
  rw [hschur, inv_fromBlocks_zero_of_posDef h₁ h₂,
    fromCols_mul_fromBlocks_zero_mul_transpose, sub_add_eq_sub_sub]

/-- Strict Schur complement equivalence for a $4 \times 4$ block LMI with three positive definite
diagonal blocks $D_1, D_2, D_3 \succ 0$. -/
theorem posSemidef_fromBlocks_three_diag_iff {n n₁ n₂ n₃ : Type*}
    [Finite n] [Fintype n₁] [Fintype n₂] [Fintype n₃]
    [DecidableEq n₁] [DecidableEq n₂] [DecidableEq n₃]
    (A₁₁ : Matrix n n ℝ) (L₁ : Matrix n n₁ ℝ) (L₂ : Matrix n n₂ ℝ) (L₃ : Matrix n n₃ ℝ)
    {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ} {D₃ : Matrix n₃ n₃ ℝ}
    (h₁ : D₁.PosDef) (h₂ : D₂.PosDef) (h₃ : D₃.PosDef) :
    (fromBlocks A₁₁ (fromCols L₁ (fromCols L₂ L₃)) (fromCols L₁ (fromCols L₂ L₃))ᵀ
      (fromBlocks D₁ 0 0 (fromBlocks D₂ 0 0 D₃))).PosSemidef ↔
      (A₁₁ - L₁ * D₁⁻¹ * L₁ᵀ - L₂ * D₂⁻¹ * L₂ᵀ - L₃ * D₃⁻¹ * L₃ᵀ).PosSemidef := by
  rw [posSemidef_fromBlocks_two_diag_iff A₁₁ L₁ (fromCols L₂ L₃) h₁ (posDef_fromBlocks_zero h₂ h₃),
    inv_fromBlocks_zero_of_posDef h₂ h₃,
    fromCols_mul_fromBlocks_zero_mul_transpose, sub_add_eq_sub_sub]

/-- Strict negated Schur complement equivalence for a $3 \times 3$ block LMI with negative-definite
diagonal blocks $-D_1, -D_2 \prec 0$. -/
theorem neg_posSemidef_fromBlocks_two_diag_iff {n n₁ n₂ : Type*}
    [Finite n] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (A₁₁ : Matrix n n ℝ) (L₁ : Matrix n n₁ ℝ) (L₂ : Matrix n n₂ ℝ)
    {D₁ : Matrix n₁ n₁ ℝ} {D₂ : Matrix n₂ n₂ ℝ} (h₁ : D₁.PosDef) (h₂ : D₂.PosDef) :
    (-(fromBlocks A₁₁ (fromCols L₁ L₂) (fromCols L₁ L₂)ᵀ
      (fromBlocks (-D₁) 0 0 (-D₂)))).PosSemidef ↔
      (-(A₁₁ + L₁ * D₁⁻¹ * L₁ᵀ + L₂ * D₂⁻¹ * L₂ᵀ)).PosSemidef := by
  have hneg : -(fromBlocks A₁₁ (fromCols L₁ L₂) (fromCols L₁ L₂)ᵀ
      (fromBlocks (-D₁) 0 0 (-D₂))) =
      fromBlocks (-A₁₁) (fromCols (-L₁) (-L₂)) (fromCols (-L₁) (-L₂))ᵀ
        (fromBlocks D₁ 0 0 D₂) := by
    ext (i₁ | (i₂ | i₃)) (j₁ | (j₂ | j₃)) <;> simp
  rw [hneg, posSemidef_fromBlocks_two_diag_iff (-A₁₁) (-L₁) (-L₂) h₁ h₂]
  have hsimp : -A₁₁ - (-L₁) * D₁⁻¹ * (-L₁)ᵀ - (-L₂) * D₂⁻¹ * (-L₂)ᵀ =
      -(A₁₁ + L₁ * D₁⁻¹ * L₁ᵀ + L₂ * D₂⁻¹ * L₂ᵀ) := by
    simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  rw [hsimp]

/-- If a real positive semidefinite matrix $M \succeq 0$ has a zero diagonal entry $M_{cc} = 0$,
then the entire $c$-th column of $M$ vanishes. -/
theorem entry_eq_zero_of_posSemidef_of_diag_eq_zero {ι : Type*} [Finite ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (r c : ι) (hc : M c c = 0) :
    M r c = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hquad : star (Pi.single c (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single c (1 : ℝ)) = 0 := by
    simp [hc]
  have hmul : M *ᵥ Pi.single c (1 : ℝ) = 0 := hM.dotProduct_mulVec_zero_iff.mp hquad
  simpa using congrFun hmul r

/-- Linear combination identity for `fromCols`. -/
theorem fromCols_linear_comb {n n₁ n₂ : Type*} (L₁ L₂ : Matrix n n₁ ℝ)
    (R₁ R₂ : Matrix n n₂ ℝ) (a b : ℝ) :
    fromCols (a • L₁ + b • L₂) (a • R₁ + b • R₂) =
      a • fromCols L₁ R₁ + b • fromCols L₂ R₂ := by
  ext i (j₁ | j₂) <;> simp

/-- Linear combination identity for `fromBlocks`. -/
theorem fromBlocks_linear_comb {n₁ n₂ : Type*}
    (A₁ A₂ : Matrix n₁ n₁ ℝ) (B₁ B₂ : Matrix n₁ n₂ ℝ)
    (C₁ C₂ : Matrix n₂ n₁ ℝ) (D₁ D₂ : Matrix n₂ n₂ ℝ) (a b : ℝ) :
    fromBlocks (a • A₁ + b • A₂) (a • B₁ + b • B₂) (a • C₁ + b • C₂) (a • D₁ + b • D₂) =
      a • fromBlocks A₁ B₁ C₁ D₁ + b • fromBlocks A₂ B₂ C₂ D₂ := by
  ext (i₁ | i₂) (j₁ | j₂) <;> simp

/-- Linear combination identity for `diagonal`. -/
theorem diagonal_linear_comb {m : Type*} [DecidableEq m] (η₁ η₂ : m → ℝ) (a b : ℝ) :
    diagonal (a • η₁ + b • η₂) = a • diagonal η₁ + b • diagonal η₂ := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- Linear combination identity for `-diagonal`. -/
theorem neg_diagonal_linear_comb {m : Type*} [DecidableEq m] (η₁ η₂ : m → ℝ) (a b : ℝ) :
    -diagonal (a • η₁ + b • η₂) = a • (-diagonal η₁) + b • (-diagonal η₂) := by
  ext i j
  by_cases h : i = j <;> simp [h]
  ring

end StrictBlockSchur

/-! ### 2. Boundary-inclusive (nonnegative-orthant) diagonal Schur complements -/

section NonnegDiagSchur

private lemma quad_fromBlocks_diag {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (L : Matrix n m ℝ) (η : m → ℝ) (x : n → ℝ) (u : m → ℝ) :
    star (Sum.elim x u) ⬝ᵥ (fromBlocks A L Lᵀ (diagonal η) *ᵥ Sum.elim x u) =
      x ⬝ᵥ (A *ᵥ x) + 2 * (u ⬝ᵥ (Lᵀ *ᵥ x)) + ∑ i : m, η i * (u i) ^ 2 := by
  have hmul : fromBlocks A L Lᵀ (diagonal η) *ᵥ Sum.elim x u =
      Sum.elim (A *ᵥ x + L *ᵥ u) (Lᵀ *ᵥ x + diagonal η *ᵥ u) := by
    rw [fromBlocks_mulVec]
    simp
  have hxLu : x ⬝ᵥ (L *ᵥ u) = u ⬝ᵥ (Lᵀ *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hdiag : u ⬝ᵥ (diagonal η *ᵥ u) = ∑ i : m, η i * (u i) ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hmul, star_trivial, dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, hxLu, hdiag]
  ring

private lemma quad_mul_covFromPrecision_mul_transpose {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (L : Matrix n m ℝ) (η : m → ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((L * covFromPrecision η * Lᵀ) *ᵥ x) =
      ∑ i : m, (η i)⁻¹ * ((Lᵀ *ᵥ x) i) ^ 2 := by
  have h1 : x ⬝ᵥ ((L * covFromPrecision η * Lᵀ) *ᵥ x) =
      (Lᵀ *ᵥ x) ⬝ᵥ (covFromPrecision η *ᵥ (Lᵀ *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_mulVec]
  rw [h1, covFromPrecision_def]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Boundary-inclusive diagonal Schur complement**: for any $A \in \mathbb{R}^{n \times n}$,
$L \in \mathbb{R}^{n \times m}$, and $\eta \in \mathbb{R}^m$ (allowing $\eta_i = 0$),
$$\begin{bmatrix} A & L \\ L^\top & \mathrm{diag}(\eta) \end{bmatrix} \succeq 0 \iff
  (\forall i, 0 \le \eta_i) \land (\forall i, \eta_i = 0 \to \forall r, L_{ri} = 0) \land
  (A - L\,\mathrm{covFromPrecision}(\eta)\,L^\top) \succeq 0.$$ -/
theorem posSemidef_fromBlocks_diag_nonneg_iff {n m : Type*}
    [Finite n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (L : Matrix n m ℝ) (η : m → ℝ) :
    (fromBlocks A L Lᵀ (diagonal η)).PosSemidef ↔
      (∀ i, 0 ≤ η i) ∧ (∀ i, η i = 0 → ∀ r, L r i = 0) ∧
        (A - L * covFromPrecision η * Lᵀ).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  constructor
  · intro hM
    have hη : ∀ i, 0 ≤ η i := fun i ↦ by
      have hq := hM.dotProduct_mulVec_nonneg (Pi.single (Sum.inr i) (1 : ℝ))
      simpa using hq
    have hcol : ∀ i, η i = 0 → ∀ r, L r i = 0 := fun i hi r ↦ by
      have hdiag : (fromBlocks A L Lᵀ (diagonal η)) (Sum.inr i) (Sum.inr i) = 0 := by
        simp [hi]
      simpa using entry_eq_zero_of_posSemidef_of_diag_eq_zero hM (Sum.inl r) (Sum.inr i) hdiag
    have hHermA : A.IsHermitian := (isHermitian_fromBlocks_iff.mp hM.isHermitian).1
    have hHermSchur : (A - L * covFromPrecision η * Lᵀ).IsHermitian := by
      have hL : (L * covFromPrecision η * Lᵀ).IsHermitian := by
        rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
          (isSymm_covFromPrecision η).eq, Matrix.mul_assoc]
      exact hHermA.sub hL
    refine ⟨hη, hcol, PosSemidef.of_dotProduct_mulVec_nonneg hHermSchur fun x ↦ ?_⟩
    let u : m → ℝ := fun i ↦ -((η i)⁻¹ * (Lᵀ *ᵥ x) i)
    have hq := hM.dotProduct_mulVec_nonneg (Sum.elim x u)
    rw [quad_fromBlocks_diag] at hq
    have hterms : 2 * (u ⬝ᵥ (Lᵀ *ᵥ x)) + ∑ i : m, η i * (u i) ^ 2 =
        -∑ i : m, (η i)⁻¹ * ((Lᵀ *ᵥ x) i) ^ 2 := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : η i = 0
      · have hLx : (Lᵀ *ᵥ x) i = 0 := by
          simp only [mulVec, dotProduct, transpose_apply]
          exact Finset.sum_eq_zero fun r _ ↦ by simp [hcol i hi r]
        simp [u, hi, hLx]
      · dsimp only [u]
        field_simp [hi]
        ring
    rw [star_trivial, sub_mulVec, dotProduct_sub, quad_mul_covFromPrecision_mul_transpose]
    linarith
  · rintro ⟨hη, hcol, hSchur⟩
    have hHermL : (L * covFromPrecision η * Lᵀ).IsHermitian := by
      rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
        (isSymm_covFromPrecision η).eq, Matrix.mul_assoc]
    have hHermA : A.IsHermitian := by
      simpa using hSchur.isHermitian.add hHermL
    have hHermM : (fromBlocks A L Lᵀ (diagonal η)).IsHermitian :=
      isHermitian_fromBlocks_iff.mpr
        ⟨hHermA, by simp [conjTranspose_eq_transpose_of_trivial],
         by simp [conjTranspose_eq_transpose_of_trivial], isHermitian_diagonal_of_self_adjoint _
          (by ext i; simp)⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHermM fun z ↦ ?_
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hz, quad_fromBlocks_diag]
    set x := z ∘ Sum.inl
    set u := z ∘ Sum.inr
    have hSx : 0 ≤ x ⬝ᵥ (A *ᵥ x) - ∑ i : m, (η i)⁻¹ * ((Lᵀ *ᵥ x) i) ^ 2 := by
      have h0 := hSchur.dotProduct_mulVec_nonneg x
      rwa [star_trivial, sub_mulVec, dotProduct_sub,
        quad_mul_covFromPrecision_mul_transpose] at h0
    have hsq : 0 ≤ ∑ i : m, (η i * (u i) ^ 2 + 2 * (u i * (Lᵀ *ᵥ x) i) +
        (η i)⁻¹ * ((Lᵀ *ᵥ x) i) ^ 2) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      by_cases hi : η i = 0
      · have hLx : (Lᵀ *ᵥ x) i = 0 := by
          simp only [mulVec, dotProduct, transpose_apply]
          exact Finset.sum_eq_zero fun r _ ↦ by simp [hcol i hi r]
        simp [hi, hLx]
      · have hi_pos : 0 < η i := lt_of_le_of_ne (hη i) (Ne.symm hi)
        have hcomp : η i * (u i) ^ 2 + 2 * (u i * (Lᵀ *ᵥ x) i) +
            (η i)⁻¹ * ((Lᵀ *ᵥ x) i) ^ 2 =
            η i * (u i + (η i)⁻¹ * (Lᵀ *ᵥ x) i) ^ 2 := by
          field_simp [hi]
          ring
        rw [hcomp]
        exact mul_nonneg hi_pos.le (sq_nonneg _)
    have hsum : 2 * (u ⬝ᵥ (Lᵀ *ᵥ x)) + ∑ i : m, η i * (u i) ^ 2 +
        ∑ i : m, (η i)⁻¹ * ((Lᵀ *ᵥ x) i) ^ 2 =
        ∑ i : m, (η i * (u i) ^ 2 + 2 * (u i * (Lᵀ *ᵥ x) i) +
          (η i)⁻¹ * ((Lᵀ *ᵥ x) i) ^ 2) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith

/-- Boundary-inclusive $3 \times 3$ Schur complement with two nonnegative diagonal blocks
$\mathrm{diag}(\eta)$ and $\mathrm{diag}(\zeta)$. -/
theorem posSemidef_fromBlocks_two_diag_nonneg_iff {n m p : Type*}
    [Finite n] [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (L₁ : Matrix n m ℝ) (L₂ : Matrix n p ℝ)
    (η : m → ℝ) (ζ : p → ℝ) :
    (fromBlocks A (fromCols L₁ L₂) (fromCols L₁ L₂)ᵀ
      (fromBlocks (diagonal η) 0 0 (diagonal ζ))).PosSemidef ↔
      (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ ζ j) ∧
        (∀ i, η i = 0 → ∀ r, L₁ r i = 0) ∧ (∀ j, ζ j = 0 → ∀ r, L₂ r j = 0) ∧
        (A - L₁ * covFromPrecision η * L₁ᵀ - L₂ * covFromPrecision ζ * L₂ᵀ).PosSemidef := by
  have hdiag : fromBlocks (diagonal η) (0 : Matrix m p ℝ) 0 (diagonal ζ) =
      diagonal (Sum.elim η ζ) := by
    ext (i₁ | i₂) (j₁ | j₂) <;> simp [diagonal_apply]
  have hcov : covFromPrecision (Sum.elim η ζ) =
      fromBlocks (covFromPrecision η) 0 0 (covFromPrecision ζ) := by
    ext (i₁ | i₂) (j₁ | j₂) <;> simp [covFromPrecision_def, diagonal_apply]
  rw [hdiag, posSemidef_fromBlocks_diag_nonneg_iff A (fromCols L₁ L₂) (Sum.elim η ζ), hcov,
    fromCols_mul_fromBlocks_zero_mul_transpose, sub_add_eq_sub_sub]
  constructor
  · rintro ⟨hnonneg, hcol, hpsd⟩
    exact ⟨fun i ↦ hnonneg (Sum.inl i), fun j ↦ hnonneg (Sum.inr j),
      fun i hi r ↦ by simpa using hcol (Sum.inl i) hi r,
      fun j hj r ↦ by simpa using hcol (Sum.inr j) hj r, hpsd⟩
  · rintro ⟨hη, hζ, hcol₁, hcol₂, hpsd⟩
    refine ⟨?_, ?_, hpsd⟩
    · rintro (i | j)
      · exact hη i
      · exact hζ j
    · rintro (i | j) h r
      · simpa using hcol₁ i h r
      · simpa using hcol₂ j h r

/-- Boundary-inclusive $4 \times 4$ Schur complement with one positive definite block $D_1 \succ 0$
and two nonnegative diagonal blocks $\mathrm{diag}(\eta), \mathrm{diag}(\zeta)$. -/
theorem posSemidef_fromBlocks_posDef_two_diag_nonneg_iff {n n₁ m p : Type*}
    [Finite n] [Fintype n₁] [Fintype m] [Fintype p]
    [DecidableEq n₁] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (L₁ : Matrix n n₁ ℝ) (L₂ : Matrix n m ℝ) (L₃ : Matrix n p ℝ)
    {D₁ : Matrix n₁ n₁ ℝ} (h₁ : D₁.PosDef) (η : m → ℝ) (ζ : p → ℝ) :
    (fromBlocks A (fromCols L₁ (fromCols L₂ L₃)) (fromCols L₁ (fromCols L₂ L₃))ᵀ
      (fromBlocks D₁ 0 0 (fromBlocks (diagonal η) 0 0 (diagonal ζ)))).PosSemidef ↔
      (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ ζ j) ∧
        (∀ i, η i = 0 → ∀ r, L₂ r i = 0) ∧ (∀ j, ζ j = 0 → ∀ r, L₃ r j = 0) ∧
        (A - L₁ * D₁⁻¹ * L₁ᵀ - L₂ * covFromPrecision η * L₂ᵀ -
          L₃ * covFromPrecision ζ * L₃ᵀ).PosSemidef := by
  let e : n ⊕ (n₁ ⊕ (m ⊕ p)) ≃ (n ⊕ (m ⊕ p)) ⊕ n₁ :=
    { toFun := fun x ↦ match x with
        | Sum.inl r => Sum.inl (Sum.inl r)
        | Sum.inr (Sum.inl k) => Sum.inr k
        | Sum.inr (Sum.inr u) => Sum.inl (Sum.inr u)
      invFun := fun y ↦ match y with
        | Sum.inl (Sum.inl r) => Sum.inl r
        | Sum.inl (Sum.inr u) => Sum.inr (Sum.inr u)
        | Sum.inr k => Sum.inr (Sum.inl k)
      left_inv := fun x ↦ by rcases x with r | (k | u) <;> rfl
      right_inv := fun y ↦ by rcases y with (r | u) | k <;> rfl }
  let M := fromBlocks A (fromCols L₁ (fromCols L₂ L₃)) (fromCols L₁ (fromCols L₂ L₃))ᵀ
      (fromBlocks D₁ 0 0 (fromBlocks (diagonal η) 0 0 (diagonal ζ)))
  let A_top := fromBlocks A (fromCols L₂ L₃) (fromCols L₂ L₃)ᵀ
      (fromBlocks (diagonal η) 0 0 (diagonal ζ))
  let B_side : Matrix (n ⊕ (m ⊕ p)) n₁ ℝ := fromRows L₁ (0 : Matrix (m ⊕ p) n₁ ℝ)
  have hsub : M.submatrix e.symm e.symm = fromBlocks A_top B_side B_sideᵀ D₁ := by
    ext ((r | (i | j)) | k) ((r' | (i' | j')) | k') <;>
      simp [M, A_top, B_side, e]
  have hiff1 : M.PosSemidef ↔ (fromBlocks A_top B_side B_sideᵀ D₁).PosSemidef := by
    rw [← hsub]
    exact ⟨fun h ↦ h.submatrix e.symm, fun h ↦ by
      have h' := h.submatrix e
      simpa [Matrix.submatrix_submatrix] using h'⟩
  let _ : Invertible D₁ := h₁.isUnit.invertible
  have hschur := h₁.fromBlocks₂₂ A_top B_side
  simp only [conjTranspose_eq_transpose_of_trivial] at hschur
  have hdiff : A_top - B_side * D₁⁻¹ * B_sideᵀ =
      fromBlocks (A - L₁ * D₁⁻¹ * L₁ᵀ) (fromCols L₂ L₃) (fromCols L₂ L₃)ᵀ
        (fromBlocks (diagonal η) 0 0 (diagonal ζ)) := by
    have hprod : B_side * D₁⁻¹ * B_sideᵀ = fromBlocks (L₁ * D₁⁻¹ * L₁ᵀ) 0 0 0 := by
      dsimp only [B_side]
      rw [fromRows_mul, transpose_fromRows, fromRows_mul_fromCols]
      simp
    rw [hprod]
    dsimp only [A_top]
    ext (r | u) (r' | u') <;> simp
  rw [hiff1, hschur, hdiff, posSemidef_fromBlocks_two_diag_nonneg_iff]

/-- Boundary-inclusive negated $3 \times 3$ Schur complement for continuous-time LMIs with
$-\mathrm{diag}(\eta)$ and $-\mathrm{diag}(\zeta)$. -/
theorem neg_posSemidef_fromBlocks_two_diag_nonneg_iff {n m p : Type*}
    [Finite n] [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (A : Matrix n n ℝ) (L₁ : Matrix n m ℝ) (L₂ : Matrix n p ℝ)
    (η : m → ℝ) (ζ : p → ℝ) :
    (-(fromBlocks A (fromCols L₁ L₂) (fromCols L₁ L₂)ᵀ
      (fromBlocks (-diagonal η) 0 0 (-diagonal ζ)))).PosSemidef ↔
      (∀ i, 0 ≤ η i) ∧ (∀ j, 0 ≤ ζ j) ∧
        (∀ i, η i = 0 → ∀ r, L₁ r i = 0) ∧ (∀ j, ζ j = 0 → ∀ r, L₂ r j = 0) ∧
        (-(A + L₁ * covFromPrecision η * L₁ᵀ + L₂ * covFromPrecision ζ * L₂ᵀ)).PosSemidef := by
  have hneg : -(fromBlocks A (fromCols L₁ L₂) (fromCols L₁ L₂)ᵀ
      (fromBlocks (-diagonal η) 0 0 (-diagonal ζ))) =
      fromBlocks (-A) (fromCols (-L₁) (-L₂)) (fromCols (-L₁) (-L₂))ᵀ
        (fromBlocks (diagonal η) 0 0 (diagonal ζ)) := by
    ext (i₁ | (i₂ | i₃)) (j₁ | (j₂ | j₃)) <;> simp [diagonal_apply]
    · by_cases h : i₂ = j₂ <;> simp [h]
    · by_cases h : i₃ = j₃ <;> simp [h]
  rw [hneg, posSemidef_fromBlocks_two_diag_nonneg_iff (-A) (-L₁) (-L₂) η ζ]
  have hsimp : -A - (-L₁) * covFromPrecision η * (-L₁)ᵀ -
      (-L₂) * covFromPrecision ζ * (-L₂)ᵀ =
      -(A + L₁ * covFromPrecision η * L₁ᵀ + L₂ * covFromPrecision ζ * L₂ᵀ) := by
    simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  simp only [Matrix.neg_apply, neg_eq_zero, hsimp]

end NonnegDiagSchur

/-! ### 3. Gram trace bound and diagonal-dominance PSD criterion -/

section PSDBounds

/-- For any real matrix $M \in \mathbb{R}^{n \times k}$, $\mathrm{tr}(M M^\top) \ge 0$. -/
theorem trace_mul_transpose_self_nonneg {n k : Type*} [Fintype n] [Fintype k] (M : Matrix n k ℝ) :
    0 ≤ (M * Mᵀ).trace := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_self_mul_conjTranspose M).trace_nonneg

/-- Universal Gram matrix trace bound: for every real matrix $M \in \mathbb{R}^{n \times k}$,
$\mathrm{tr}(M M^\top) I - M M^\top \succeq 0$. -/
theorem posSemidef_trace_smul_one_sub_mul_transpose {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq n] (M : Matrix n k ℝ) :
    ((M * Mᵀ).trace • (1 : Matrix n n ℝ) - M * Mᵀ).PosSemidef := by
  have hsymm : ((M * Mᵀ).trace • (1 : Matrix n n ℝ) - M * Mᵀ).IsHermitian := by
    rw [isHermitian_iff_isSymm, IsSymm, transpose_sub, transpose_smul, transpose_one,
      transpose_mul, transpose_transpose]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun x ↦ ?_
  have hquad1 : star x ⬝ᵥ (((M * Mᵀ).trace • (1 : Matrix n n ℝ)) *ᵥ x) =
      ∑ j : k, (∑ i : n, (M i j) ^ 2) * (∑ i : n, (x i) ^ 2) := by
    simp only [star_trivial, smul_mulVec, one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      trace, diag_apply, Matrix.mul_apply, transpose_apply]
    simp_rw [← mul_assoc, mul_comm (x _), mul_assoc]
    rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.sum_mul]
    simp only [sq]
  have hquad2 : star x ⬝ᵥ ((M * Mᵀ) *ᵥ x) =
      ∑ j : k, (∑ i : n, M i j * x i) ^ 2 := by
    have h1 : star x ⬝ᵥ ((M * Mᵀ) *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) := by
      rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    rw [h1]
    simp only [dotProduct, mulVec, transpose_apply, sq]
  rw [sub_mulVec, dotProduct_sub, hquad1, hquad2, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ M i j) x

/-- Every real symmetric diagonally dominant matrix with nonnegative diagonal dominance margin
$M_{ii} \ge \sum_{j \ne i} |M_{ij}|$ is positive semidefinite. -/
theorem posSemidef_of_diag_dominant {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hSymm : M.IsSymm)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| ≤ M i i) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSymm) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (M *ᵥ x) =
      ∑ i : n, M i i * (x i) ^ 2 +
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, M i j * (x i * x j) := by
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hoff_bound :
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, -(M i j * (x i * x j)) ≤
        ∑ i : n, (∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 := by
    have hstep1 : ∑ i : n, ∑ j ∈ Finset.univ.erase i, -(M i j * (x i * x j)) ≤
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| * (((x i) ^ 2 + (x j) ^ 2) / 2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : -(M i j * (x i * x j)) ≤ |M i j| * |x i * x j| := by
        have := neg_le_abs (M i j * (x i * x j))
        rwa [abs_mul] at this
      have h2 : |x i * x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    have hsym_sum :
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j) ^ 2 =
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2 := by
      have h1 : ∀ f : n → n → ℝ,
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, f i j =
            (∑ i : n, ∑ j : n, f i j) - ∑ i : n, f i i := fun f ↦ by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_erase_eq_sub (Finset.mem_univ i)
      rw [h1, h1]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hMji : M j i = M i j := congrFun (congrFun hSymm.eq i) j
      rw [hMji]
    have hhalf : ∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| * (((x i) ^ 2 + (x j) ^ 2) / 2) =
        ∑ i : n, (∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 := by
      have hsplit :
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| * (((x i) ^ 2 + (x j) ^ 2) / 2) =
            (∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2) / 2 +
              (∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j) ^ 2) / 2 := by
        simp only [Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit, hsym_sum, add_halves]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
    exact hstep1.trans_eq hhalf
  have hdiag_ge : ∑ i : n, (∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 ≤
      ∑ i : n, M i i * (x i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _)
  have hneg_off : ∑ i : n, ∑ j ∈ Finset.univ.erase i, -(M i j * (x i * x j)) =
      -(∑ i : n, ∑ j ∈ Finset.univ.erase i, M i j * (x i * x j)) := by
    simp [Finset.sum_neg_distrib]
  rw [hquad]
  linarith [hoff_bound, hdiag_ge, hneg_off]

end PSDBounds

end Papers.arxiv_2403_02996
