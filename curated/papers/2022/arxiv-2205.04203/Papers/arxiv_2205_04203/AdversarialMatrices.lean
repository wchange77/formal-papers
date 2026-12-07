module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine J. Pearce, Ilse C. F. Ipsen,
   Mansoor A. Haider, Arvind K. Saibaba, Ralph C. Smith, "Robust Parameter Identifiability
   Analysis via Column Subset Selection", arXiv:2205.04203v1, https://arxiv.org/abs/2205.04203.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04203.SpectralAndQR
public import PaperLib.NumericalAnalysis.LinearAlgebra.RectangularConditioning
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Relative CSS Criteria and Adversarial Sensitivity Matrices

Section 5 (`sec5.tex:10-25, 89-218`) of `arXiv:2205.04203v1` inside `Papers.«arxiv-2205.04203»`:
relative CSS criteria (`relCritGamma1`, `relCritGamma2`, `rectCond`, `condRatioTau`); Kahan,
Gu–Eisenstat (`4 ≤ n`), Jolliffe, Sorensen–Embree, and repaired SHIPS matrices; the
`sec5.tex:197` discrepancy witness (`erratum_sec5_ships_witness`); and non-vacuity at Section 5.2
dimensions (`n = 100`, `k = 99`/`98` and `n = 200`, `p = 100`, `k = 20`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04203

private theorem isUnit_transpose_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) : IsUnit (Aᵀ * A) := by
  have h := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose]; exact h.mul h

/-! ### 1. Relative Column Subset Selection Criteria (`e_c1rel`, `e_c2rel`, `e_c3c`) -/

/-- Relative singular-value criterion `γ₁ = σ_k(S₁) / σ_k(S)` (`e_c1rel`, `sec5.tex:12`). -/
noncomputable def relCritGamma1 {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) : ℝ :=
  (colBlockLeft k hk (S * Matrix.permMatrixHom (R := ℝ) π)).singularValue (k - 1) /
    S.singularValue (k - 1)
/-- Definitional unfolding of `relCritGamma1`. -/
theorem relCritGamma1_def {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) : relCritGamma1 k hk S π =
      (colBlockLeft k hk (S * Matrix.permMatrixHom (R := ℝ) π)).singularValue (k - 1) /
        S.singularValue (k - 1) := by rfl

/-- Relative residual criterion `γ₂ = ‖(I - S₁ S₁†) S₂‖₂ / σ_{k+1}(S)` (`e_c2rel`). -/
noncomputable def relCritGamma2 {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) : ℝ :=
  let P := Matrix.permMatrixHom (R := ℝ) π
  Matrix.spectralNorm (cssResidual (colBlockLeft k hk (S * P)) (colBlockRight k hk (S * P))) /
    S.singularValue k
/-- Definitional unfolding of `relCritGamma2`. -/
theorem relCritGamma2_def {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) : relCritGamma2 k hk S π =
      Matrix.spectralNorm
          (cssResidual (colBlockLeft k hk (S * Matrix.permMatrixHom (R := ℝ) π))
            (colBlockRight k hk (S * Matrix.permMatrixHom (R := ℝ) π))) /
        S.singularValue k := by rfl

/-- Rectangular 2-norm condition number `cond(A) = ‖A‖₂ / σ_{p-1}(A)` via
`Matrix.l2CondNumberRect`. -/
public noncomputable abbrev rectCond {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  Matrix.l2CondNumberRect A
/-- Definitional unfolding of `rectCond`. -/
theorem rectCond_def {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    rectCond A = Matrix.l2CondNumberRect A := rfl
/-- Singular-value ratio formula `rectCond A = σ₀(A) / σ_{p-1}(A)` (0-indexed). -/
theorem rectCond_eq_div_singularValues {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    rectCond A = A.singularValue 0 / A.singularValue (p - 1) := by
  rw [rectCond_def, Matrix.l2CondNumberRect_eq_div_singularValues, Matrix.singularValue_def,
    Matrix.singularValue_def, Fintype.card_fin]

/-- Condition-number ratio `τ = cond(S₁) / cond(S)` (`e_c3c`, `sec5.tex:23`). -/
noncomputable def condRatioTau {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) : ℝ :=
  rectCond (colBlockLeft k hk (S * Matrix.permMatrixHom (R := ℝ) π)) / rectCond S
/-- Definitional unfolding of `condRatioTau`. -/
theorem condRatioTau_def {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) : condRatioTau k hk S π =
      rectCond (colBlockLeft k hk (S * Matrix.permMatrixHom (R := ℝ) π)) / rectCond S := by rfl

/-- `relCritGamma1` is unconditionally nonnegative. -/
theorem relCritGamma1_nonneg {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) : 0 ≤ relCritGamma1 k hk S π :=
  div_nonneg (Matrix.singularValue_nonneg _ _) (Matrix.singularValue_nonneg _ _)
/-- Upper bound `γ₁ ≤ 1` when `0 < σ_{k-1}(S)` (`sec5.tex:12` with `e_c1`). -/
theorem relCritGamma1_le_one {n p : ℕ} (k : ℕ) (hk : k ≤ p) (S : Matrix (Fin n) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (hσ : 0 < S.singularValue (k - 1)) :
    relCritGamma1 k hk S π ≤ 1 := by
  rw [relCritGamma1_def, div_le_one hσ]; exact singularValue_colBlockLeft_perm_le k hk S π (k - 1)
/-- Strict positivity of `γ₁` when `σ_{k-1}(S₁) > 0` and `σ_{k-1}(S) > 0`. -/
theorem relCritGamma1_pos {n p : ℕ} (k : ℕ) (hk : k ≤ p) (S : Matrix (Fin n) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p))
    (hσ1 : 0 < (colBlockLeft k hk (S * Matrix.permMatrixHom (R := ℝ) π)).singularValue (k - 1))
    (hσ : 0 < S.singularValue (k - 1)) : 0 < relCritGamma1 k hk S π := div_pos hσ1 hσ

/-- `relCritGamma2` is unconditionally nonnegative. -/
theorem relCritGamma2_nonneg {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) : 0 ≤ relCritGamma2 k hk S π :=
  div_nonneg (Matrix.spectralNorm_nonneg _) (Matrix.singularValue_nonneg _ _)
/-- Lower bound `1 ≤ γ₂` when `0 < σ_k(S)` (`sec5.tex:17` with `e_c2`). -/
theorem one_le_relCritGamma2 {n p : ℕ} (k : ℕ) (hk : k ≤ p) (S : Matrix (Fin n) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (hσ : 0 < S.singularValue k) : 1 ≤ relCritGamma2 k hk S π := by
  rw [relCritGamma2_def, one_le_div hσ]
  exact singularValue_le_spectralNorm_cssResidual_colBlockRight k hk S π

/-- `rectCond` is unconditionally nonnegative. -/
theorem rectCond_nonneg {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ rectCond A :=
  Matrix.l2CondNumberRect_nonneg A
/-- `1 ≤ rectCond A` whenever `0 < σ_{p-1}(A)`. -/
theorem one_le_rectCond {n p : ℕ} {A : Matrix (Fin n) (Fin p) ℝ}
    (hσ : 0 < A.singularValue (p - 1)) : 1 ≤ rectCond A := by
  rw [rectCond_eq_div_singularValues, one_le_div hσ]
  exact A.singularValue_antitone (Nat.zero_le (p - 1))
/-- For `1 ≤ p`, sensitivity-identifiable `A` satisfies `1 ≤ rectCond A`. -/
theorem one_le_rectCond_of_sensIdentifiable {n p : ℕ} (hp : 1 ≤ p)
    {A : Matrix (Fin n) (Fin p) ℝ} (hA : SensIdentifiable A) : 1 ≤ rectCond A :=
  one_le_rectCond ((sensIdentifiable_iff_singularValue_last_pos hp A).mp hA)
/-- For square invertible `A` (`1 ≤ p`), `1 ≤ rectCond A`. -/
theorem one_le_rectCond_of_isUnit {p : ℕ} (hp : 1 ≤ p)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) : 1 ≤ rectCond A :=
  one_le_rectCond ((isUnit_iff_singularValue_last_pos hp A).mp hA)

/-- `condRatioTau` is unconditionally nonnegative. -/
theorem condRatioTau_nonneg {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) : 0 ≤ condRatioTau k hk S π :=
  div_nonneg (rectCond_nonneg _) (rectCond_nonneg _)
/-- Strict positivity of `τ` when `σ_{k-1}(S₁) > 0` and `σ_{p-1}(S) > 0`. -/
theorem condRatioTau_pos {n p : ℕ} (k : ℕ) (hk : k ≤ p) (S : Matrix (Fin n) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p))
    (hσ1 : 0 < (colBlockLeft k hk (S * Matrix.permMatrixHom (R := ℝ) π)).singularValue (k - 1))
    (hσ : 0 < S.singularValue (p - 1)) : 0 < condRatioTau k hk S π :=
  div_pos (zero_lt_one.trans_le (one_le_rectCond hσ1)) (zero_lt_one.trans_le (one_le_rectCond hσ))

/-- Under pivoted QR `S * P = Q * R`, `γ₁ = σ_{k-1}(R₁₁) / σ_{k-1}(S)`. -/
theorem relCritGamma1_eq_of_isPivotedQR {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    {S Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ} {π : Equiv.Perm (Fin p)}
    (hQR : IsPivotedQR S Q R π) : relCritGamma1 k hk S π =
      (block11 k hk R).singularValue (k - 1) / S.singularValue (k - 1) := by
  rw [relCritGamma1_def, singularValue_colBlockLeft_eq_block11 k hk hQR]
/-- Under pivoted QR `S * P = Q * R` with `IsUnit R₁₁`, `γ₂ = ‖R₂₂‖₂ / σ_k(S)`. -/
theorem relCritGamma2_eq_of_isPivotedQR {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    {S Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ} {π : Equiv.Perm (Fin p)}
    (hQR : IsPivotedQR S Q R π) (h11 : IsUnit (block11 k hk R)) :
    relCritGamma2 k hk S π = Matrix.spectralNorm (block22 k hk R) / S.singularValue k := by
  rw [relCritGamma2_def, ← Matrix.singularValue_zero_eq_spectralNorm _,
    singularValue_cssResidual_colBlockRight_eq_block22 k hk hQR h11 0,
    Matrix.singularValue_zero_eq_spectralNorm]

/-! ### 2. Kahan Adversarial Matrix (`sec5.tex:101-113`) -/

/-- Diagonal scaling matrix `D_n = diag(1, ζ, ζ^2, ..., ζ^(n-1))` (`sec5.tex:103`). -/
def kahanDiag (n : ℕ) (ζ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ ζ ^ i.1
/-- Definitional unfolding of `kahanDiag`. -/
theorem kahanDiag_def (n : ℕ) (ζ : ℝ) :
    kahanDiag n ζ = Matrix.diagonal fun i : Fin n ↦ ζ ^ i.1 := by rfl
/-- Entrywise evaluation of `kahanDiag`. -/
@[simp, grind =] theorem kahanDiag_apply (n : ℕ) (ζ : ℝ) (i j : Fin n) :
    kahanDiag n ζ i j = if i = j then ζ ^ i.1 else 0 := by
  simp [kahanDiag_def, Matrix.diagonal_apply]

/-- Unit upper-triangular matrix `K_n` with `1` on diagonal and `-φ` above (`sec5.tex:105`). -/
def kahanUpper (n : ℕ) (φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if i = j then 1 else if i < j then -φ else 0
/-- Definitional unfolding of `kahanUpper`. -/
theorem kahanUpper_def (n : ℕ) (φ : ℝ) : kahanUpper n φ =
    Matrix.of fun i j : Fin n ↦ if i = j then 1 else if i < j then -φ else 0 := by rfl
/-- Entrywise evaluation of `kahanUpper`. -/
@[simp, grind =] theorem kahanUpper_apply (n : ℕ) (φ : ℝ) (i j : Fin n) :
    kahanUpper n φ i j = if i = j then 1 else if i < j then -φ else 0 := by rfl

/-- Kahan matrix `D_n * K_n` (`sec5.tex:101-113`). -/
def kahanMatrix (n : ℕ) (ζ φ : ℝ) : Matrix (Fin n) (Fin n) ℝ := kahanDiag n ζ * kahanUpper n φ
/-- Definitional unfolding of `kahanMatrix`. -/
theorem kahanMatrix_def (n : ℕ) (ζ φ : ℝ) :
    kahanMatrix n ζ φ = kahanDiag n ζ * kahanUpper n φ := by rfl
/-- Entrywise evaluation of `kahanMatrix`. -/
@[simp, grind =] theorem kahanMatrix_apply (n : ℕ) (ζ φ : ℝ) (i j : Fin n) :
    kahanMatrix n ζ φ i j = if i = j then ζ ^ i.1 else if i < j then -(ζ ^ i.1 * φ) else 0 := by
  rw [kahanMatrix_def, kahanDiag_def, Matrix.diagonal_mul]
  by_cases h1 : i = j <;> [simp [h1]; by_cases h2 : i < j <;> simp [h1, h2]]
/-- `kahanUpper n φ` is upper triangular. -/
theorem kahanUpper_isUpperTriangular (n : ℕ) (φ : ℝ) : (kahanUpper n φ).IsUpperTriangular :=
  fun _ _ hji ↦ by dsimp at hji; simp [hji.ne', not_lt.mpr hji.le]
/-- `kahanMatrix n ζ φ` is upper triangular. -/
theorem kahanMatrix_isUpperTriangular (n : ℕ) (ζ φ : ℝ) :
    (kahanMatrix n ζ φ).IsUpperTriangular :=
  fun _ _ hji ↦ by dsimp at hji; simp [hji.ne', not_lt.mpr hji.le]
/-- `kahanUpper n φ` has determinant `1` and is always invertible. -/
theorem isUnit_kahanUpper (n : ℕ) (φ : ℝ) : IsUnit (kahanUpper n φ) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isUpperTriangular (kahanUpper_isUpperTriangular n φ)]; simp
/-- Determinant of `kahanMatrix n ζ φ` equals `∏ i : Fin n, ζ ^ i.1`. -/
theorem kahanMatrix_det (n : ℕ) (ζ φ : ℝ) : (kahanMatrix n ζ φ).det = ∏ i : Fin n, ζ ^ i.1 := by
  rw [Matrix.det_of_isUpperTriangular (kahanMatrix_isUpperTriangular n ζ φ)]
  exact Finset.prod_congr rfl fun i _ ↦ by simp
/-- `kahanMatrix n ζ φ` is invertible whenever `ζ ≠ 0`. -/
theorem isUnit_kahanMatrix {n : ℕ} {ζ : ℝ} (hζ : ζ ≠ 0) (φ : ℝ) : IsUnit (kahanMatrix n ζ φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, kahanMatrix_det, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ hζ
/-- `kahanMatrix n ζ φ` has full column rank `n` whenever `ζ ≠ 0`. -/
theorem kahanMatrix_rank {n : ℕ} {ζ : ℝ} (hζ : ζ ≠ 0) (φ : ℝ) : (kahanMatrix n ζ φ).rank = n :=
  (sensIdentifiable_iff_rank_eq _).mp <| by
    rw [sensIdentifiable_iff]; exact isUnit_transpose_mul_self (isUnit_kahanMatrix hζ φ)

private theorem geom_col_sum_sq (ζ : ℝ) (m : ℕ) :
    (∑ t ∈ Finset.range m, (ζ ^ 2) ^ t * (1 - ζ ^ 2)) + (ζ ^ 2) ^ m = 1 := by
  induction m with | zero => simp | succ k ih =>
  rw [Finset.sum_range_succ]
  linarith [show (ζ ^ 2) ^ k * (1 - ζ ^ 2) + (ζ ^ 2) ^ (k + 1) = (ζ ^ 2) ^ k by ring]

/-- Every column of `kahanMatrix n ζ φ` has unit Euclidean norm when `ζ^2 + φ^2 = 1`. -/
theorem kahanMatrix_col_norm_eq_one (n : ℕ) {ζ φ : ℝ} (hunit : ζ ^ 2 + φ ^ 2 = 1) (j : Fin n) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦ kahanMatrix n ζ φ i j)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦ kahanMatrix n ζ φ i j)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; have hphi : φ ^ 2 = 1 - ζ ^ 2 := by linarith
    let f : Fin n → ℝ := fun i ↦
      if i = j then (ζ ^ 2) ^ j.1 else if i < j then (ζ ^ 2) ^ i.1 * (1 - ζ ^ 2) else 0
    have hterm : ∀ i : Fin n, ‖kahanMatrix n ζ φ i j‖ ^ 2 = f i := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs, kahanMatrix_apply]; dsimp [f]
      split_ifs with hij hlt <;> [subst hij; rw [neg_sq, mul_pow, hphi]; simp] <;> ring
    simp_rw [hterm, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (· < j)]
    have h1 : ∑ i ∈ Finset.univ.filter (· < j), f i =
        ∑ t ∈ Finset.range j.1, (ζ ^ 2) ^ t * (1 - ζ ^ 2) :=
      Finset.sum_bij (fun i _ ↦ i.1) (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun t ht ↦ ⟨⟨t, lt_trans (Finset.mem_range.mp ht) j.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
        (fun i hi ↦ by have h : i < j := (Finset.mem_filter.mp hi).2; simp [f, h.ne, h])
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i < j), f i = (ζ ^ 2) ^ j.1 := by
      rw [Finset.sum_eq_single j (fun i hi hij ↦ by simp [f, hij, (Finset.mem_filter.mp hi).2])
        (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_irrefl j⟩) h)]; simp [f]
    rw [h1, h2]; exact geom_col_sum_sq ζ j.1
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n ↦ kahanMatrix n ζ φ i j))]
/-- Column-norm identity in `srrqrColNorm` form for `kahanMatrix`. -/
theorem srrqrColNorm_kahanMatrix_eq_one (n : ℕ) {ζ φ : ℝ} (hunit : ζ ^ 2 + φ ^ 2 = 1)
    (j : Fin n) : srrqrColNorm (kahanMatrix n ζ φ) j = 1 := by
  rw [srrqrColNorm_def]; exact kahanMatrix_col_norm_eq_one n hunit j

/-! ### 3. Gu–Eisenstat Adversarial Matrix (`sec5.tex:119-131`, `n ≥ 4`) -/

/-- Gu–Eisenstat trailing diagonal parameter
`μ = (1 / √(n - 2)) * min_{i < n - 3} ‖e_iᵀ (D_{n-3} K_{n-3})⁻¹‖₂⁻¹` (`sec5.tex:130`). -/
noncomputable def guEisenstatMu (n : ℕ) (ζ φ : ℝ) : ℝ :=
  if h : 4 ≤ n then
    (1 / Real.sqrt ((n - 2 : ℕ) : ℝ)) * (Finset.univ : Finset (Fin (n - 3))).inf'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ srrqrRowNormInv (kahanMatrix (n - 3) ζ φ) i)
  else 0
/-- Definitional unfolding of `guEisenstatMu`. -/
theorem guEisenstatMu_def (n : ℕ) (ζ φ : ℝ) : guEisenstatMu n ζ φ = if h : 4 ≤ n then
    (1 / Real.sqrt ((n - 2 : ℕ) : ℝ)) * (Finset.univ : Finset (Fin (n - 3))).inf'
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ srrqrRowNormInv (kahanMatrix (n - 3) ζ φ) i)
  else 0 := by rfl

/-- Gu–Eisenstat `n × n` upper-triangular adversarial matrix (`sec5.tex:121-126`). -/
noncomputable def guEisenstatMatrix (n : ℕ) (ζ φ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if hi : i.1 < n - 3 then
      if hj : j.1 < n - 3 then kahanMatrix (n - 3) ζ φ ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else if j.1 = n - 1 then -(φ * ζ ^ i.1) else 0
    else if i = j then guEisenstatMu n ζ φ else 0
/-- Definitional unfolding of `guEisenstatMatrix`. -/
theorem guEisenstatMatrix_def (n : ℕ) (ζ φ : ℝ) :
    guEisenstatMatrix n ζ φ = Matrix.of fun i j : Fin n ↦ if hi : i.1 < n - 3 then
        if hj : j.1 < n - 3 then kahanMatrix (n - 3) ζ φ ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else if j.1 = n - 1 then -(φ * ζ ^ i.1) else 0
      else if i = j then guEisenstatMu n ζ φ else 0 := by rfl
/-- Entrywise evaluation of `guEisenstatMatrix`. -/
@[simp, grind =] theorem guEisenstatMatrix_apply (n : ℕ) (ζ φ : ℝ) (i j : Fin n) :
    guEisenstatMatrix n ζ φ i j = if hi : i.1 < n - 3 then
        if hj : j.1 < n - 3 then kahanMatrix (n - 3) ζ φ ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else if j.1 = n - 1 then -(φ * ζ ^ i.1) else 0
      else if i = j then guEisenstatMu n ζ φ else 0 := by rfl

private theorem srrqrRowNormInv_pos_of_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A) (i : Fin m) : 0 < srrqrRowNormInv A i := by
  rw [srrqrRowNormInv_def, inv_pos, srrqrInvRowNorm_def]; refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hrow : ∀ j : Fin m, A⁻¹ i j = 0 := fun j ↦ by
    simpa using congrFun (congrArg (WithLp.ofLp (p := 2)) h0) j
  have hinv := congrFun (congrFun (Matrix.nonsing_inv_mul A
    ((Matrix.isUnit_iff_isUnit_det A).mp hA)) i) i
  simp [Matrix.mul_apply, hrow] at hinv

/-- Positivity of `guEisenstatMu n ζ φ` whenever `4 ≤ n` and `ζ ≠ 0`. -/
theorem guEisenstatMu_pos {n : ℕ} (hn : 4 ≤ n) {ζ : ℝ} (hζ : ζ ≠ 0) (φ : ℝ) :
    0 < guEisenstatMu n ζ φ := by
  simp only [guEisenstatMu_def, hn, ↓reduceDIte]
  exact mul_pos (div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))
    ((Finset.lt_inf'_iff _).mpr fun i _ ↦
      srrqrRowNormInv_pos_of_isUnit (isUnit_kahanMatrix hζ φ) i)
/-- `guEisenstatMu n ζ φ` is bounded above by each scaled inverse row norm. -/
theorem guEisenstatMu_le_div_sqrt {n : ℕ} (hn : 4 ≤ n) (ζ φ : ℝ) (i : Fin (n - 3)) :
    guEisenstatMu n ζ φ ≤
      srrqrRowNormInv (kahanMatrix (n - 3) ζ φ) i / Real.sqrt ((n - 2 : ℕ) : ℝ) := by
  simp only [guEisenstatMu_def, hn, ↓reduceDIte, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (Real.sqrt_nonneg _)

/-- `guEisenstatMatrix n ζ φ` is upper triangular. -/
theorem guEisenstatMatrix_isUpperTriangular (n : ℕ) (ζ φ : ℝ) :
    (guEisenstatMatrix n ζ φ).IsUpperTriangular := fun i j hji ↦ by
  rw [guEisenstatMatrix_apply]; split_ifs with hi hj hjn
  · exact kahanMatrix_isUpperTriangular (n - 3) ζ φ (show (⟨j.1, hj⟩ : Fin _) < _ from hji)
  all_goals first | rfl | exact absurd (Fin.ext (by omega : i.1 = j.1)) hji.ne' |
    (have : j.1 < i.1 := hji; omega)
/-- Leading `(n - 3) × (n - 3)` block of `guEisenstatMatrix` is `kahanMatrix (n - 3) ζ φ`. -/
theorem guEisenstatMatrix_block11 {n : ℕ} (hn : 4 ≤ n) (ζ φ : ℝ) :
    block11 (n - 3) (by omega) (guEisenstatMatrix n ζ φ) = kahanMatrix (n - 3) ζ φ := by
  ext i j; simp [block11_apply, guEisenstatMatrix_apply, i.2, j.2]
/-- Trailing `3 × 3` block of `guEisenstatMatrix n ζ φ` is `guEisenstatMu n ζ φ • 1`. -/
theorem guEisenstatMatrix_block22 {n : ℕ} (hn : 4 ≤ n) (ζ φ : ℝ) :
    block22 (n - 3) (by omega) (guEisenstatMatrix n ζ φ) = guEisenstatMu n ζ φ • 1 := by
  ext i j; simp only [block22_apply, guEisenstatMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]; rw [dite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Fin.ext_iff, Fin.val_ne_of_ne hij]
/-- Last column top `(n - 3)` entries equal `-φ • (kahanDiag (n - 3) ζ *ᵥ fun _ ↦ 1)`. -/
theorem guEisenstatMatrix_lastCol_top {n : ℕ} (hn : 4 ≤ n) (ζ φ : ℝ) (i : Fin (n - 3)) :
    guEisenstatMatrix n ζ φ ⟨i.1, by omega⟩ ⟨n - 1, by omega⟩ =
      (-(φ • (kahanDiag (n - 3) ζ *ᵥ fun _ ↦ (1 : ℝ)))) i := by
  have hj : ¬ (n - 1 < n - 3) := by omega
  simp only [guEisenstatMatrix_apply, i.2, hj, ↓reduceDIte, ↓reduceIte, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul, kahanDiag_def, Matrix.mulVec_diagonal, mul_one]
/-- `guEisenstatMatrix n ζ φ` is invertible whenever `4 ≤ n` and `ζ ≠ 0`. -/
theorem isUnit_guEisenstatMatrix {n : ℕ} (hn : 4 ≤ n) {ζ : ℝ} (hζ : ζ ≠ 0) (φ : ℝ) :
    IsUnit (guEisenstatMatrix n ζ φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular
    (guEisenstatMatrix_isUpperTriangular n ζ φ), isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  by_cases hi : i.1 < n - 3 <;> simp [guEisenstatMatrix_apply, hi, pow_ne_zero _ hζ,
    (guEisenstatMu_pos hn hζ φ).ne']
/-- `guEisenstatMatrix n ζ φ` has full column rank `n` whenever `4 ≤ n` and `ζ ≠ 0`. -/
theorem guEisenstatMatrix_rank {n : ℕ} (hn : 4 ≤ n) {ζ : ℝ} (hζ : ζ ≠ 0) (φ : ℝ) :
    (guEisenstatMatrix n ζ φ).rank = n :=
  (sensIdentifiable_iff_rank_eq _).mp <| by
    rw [sensIdentifiable_iff]; exact isUnit_transpose_mul_self (isUnit_guEisenstatMatrix hn hζ φ)

/-! ### 4. Jolliffe Adversarial Matrix (`sec5.tex:136-153`) -/

/-- Equicorrelated `m × m` block `Λ_i` with `1` on diag, `ρ` off-diag (`sec5.tex:145`). -/
def jolliffeBlock (m : ℕ) (ρ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j : Fin m ↦ if i = j then 1 else ρ
/-- Definitional unfolding of `jolliffeBlock`. -/
theorem jolliffeBlock_def (m : ℕ) (ρ : ℝ) :
    jolliffeBlock m ρ = Matrix.of fun i j : Fin m ↦ if i = j then 1 else ρ := by rfl
/-- Entrywise evaluation of `jolliffeBlock`. -/
@[simp, grind =] theorem jolliffeBlock_apply (m : ℕ) (ρ : ℝ) (i j : Fin m) :
    jolliffeBlock m ρ i j = if i = j then 1 else ρ := by rfl
/-- `jolliffeBlock m ρ` is symmetric. -/
theorem jolliffeBlock_isSymm (m : ℕ) (ρ : ℝ) : (jolliffeBlock m ρ).IsSymm := by
  ext i j; simp [eq_comm]

/-- Quadratic form of `jolliffeBlock m ρ`: `xᵀ Λ_i x = (1 - ρ) ∑ x_j² + ρ (∑ x_j)²`. -/
theorem jolliffeBlock_dotProduct_mulVec (m : ℕ) (ρ : ℝ) (x : Fin m → ℝ) :
    x ⬝ᵥ (jolliffeBlock m ρ *ᵥ x) =
      (1 - ρ) * (∑ i : Fin m, x i ^ 2) + ρ * (∑ i : Fin m, x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, jolliffeBlock_apply]
  have hrow : ∀ i : Fin m, (∑ j : Fin m, (if i = j then 1 else ρ) * x j) =
      (1 - ρ) * x i + ρ * ∑ j : Fin m, x j := fun i ↦ by
    simp only [show ∀ j : Fin m, (if i = j then (1 : ℝ) else ρ) * x j =
        (if i = j then (1 - ρ) * x i else 0) + ρ * x j from fun j ↦ by
      split_ifs with hij <;> [subst hij; skip] <;> ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  simp_rw [hrow, mul_add, Finset.sum_add_distrib]
  rw [show ∑ i : Fin m, x i * ((1 - ρ) * x i) = (1 - ρ) * ∑ i : Fin m, x i ^ 2 from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring,
    show ∑ i : Fin m, x i * (ρ * ∑ j : Fin m, x j) = ρ * (∑ i : Fin m, x i) ^ 2 from by
      rw [← Finset.sum_mul]; ring]

/-- `jolliffeBlock m ρ` is positive definite for `-1 < ((m : ℝ) - 1) * ρ` and `ρ < 1`. -/
theorem jolliffeBlock_posDef {m : ℕ} {ρ : ℝ} (hρ0 : -1 < ((m : ℝ) - 1) * ρ) (hρ1 : ρ < 1) :
    (jolliffeBlock m ρ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact jolliffeBlock_isSymm m ρ) fun x hx ↦ ?_
  rw [star_trivial, jolliffeBlock_dotProduct_mulVec]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hSpos : 0 < ∑ i : Fin m, x i ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  by_cases hρ_nn : 0 ≤ ρ
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hρ1) hSpos)
      (mul_nonneg hρ_nn (sq_nonneg _))
  · have hcs : (∑ i : Fin m, x i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, x i ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ)) x
    have hmul := mul_le_mul_of_nonpos_left hcs (le_of_lt (not_le.mp hρ_nn))
    nlinarith [mul_pos (by linarith : 0 < 1 + ((m : ℝ) - 1) * ρ) hSpos]
/-- `jolliffeBlock m ρ` is positive definite whenever `0 ≤ ρ < 1`. -/
theorem jolliffeBlock_posDef_of_nonneg (m : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (jolliffeBlock m ρ).PosDef := jolliffeBlock_posDef (by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hρ1
  · linarith [mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm : (1 : ℝ) ≤ m)) hρ0]) hρ1

/-- Block-diagonal Jolliffe correlation matrix `Λ = diag(Λ_1, ..., Λ_k)` (`sec5.tex:139`). -/
def jolliffeLambda {k total : ℕ} (p : Fin k → ℕ) (hsum : (∑ i : Fin k, p i) = total)
    (ρ : Fin k → ℝ) : Matrix (Fin total) (Fin total) ℝ :=
  let e : ((i : Fin k) × Fin (p i)) ≃ Fin total := finSigmaFinEquiv.trans (finCongr hsum)
  (Matrix.blockDiagonal' fun i ↦ jolliffeBlock (p i) (ρ i)).submatrix e.symm e.symm
/-- Definitional unfolding of `jolliffeLambda`. -/
theorem jolliffeLambda_def {k total : ℕ} (p : Fin k → ℕ) (hsum : (∑ i : Fin k, p i) = total)
    (ρ : Fin k → ℝ) : jolliffeLambda p hsum ρ =
      let e : ((i : Fin k) × Fin (p i)) ≃ Fin total := finSigmaFinEquiv.trans (finCongr hsum)
      (Matrix.blockDiagonal' fun i ↦ jolliffeBlock (p i) (ρ i)).submatrix e.symm e.symm := by rfl
/-- `jolliffeLambda p hsum ρ` is symmetric. -/
theorem jolliffeLambda_isSymm {k total : ℕ} (p : Fin k → ℕ) (hsum : (∑ i : Fin k, p i) = total)
    (ρ : Fin k → ℝ) : (jolliffeLambda p hsum ρ).IsSymm := by
  rw [jolliffeLambda_def]
  change ((Matrix.blockDiagonal' fun i ↦ jolliffeBlock (p i) (ρ i)).submatrix _ _)ᵀ = _
  rw [Matrix.transpose_submatrix, Matrix.blockDiagonal'_transpose]
  congr 2; funext i; exact jolliffeBlock_isSymm (p i) (ρ i)

private theorem blockDiagonal'_posDef {k : ℕ} {p : Fin k → ℕ}
    {M : ∀ i : Fin k, Matrix (Fin (p i)) (Fin (p i)) ℝ} (hM : ∀ i, (M i).PosDef) :
    (Matrix.blockDiagonal' M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.blockDiagonal'_transpose]; congr 1; funext i
    simpa [Matrix.IsHermitian] using (hM i).isHermitian) fun x hx ↦ ?_
  rw [star_trivial]
  have hsplit : x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
      ∑ i : Fin k, (fun a ↦ x ⟨i, a⟩) ⬝ᵥ (M i *ᵥ fun a ↦ x ⟨i, a⟩) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; rw [Finset.sum_eq_single i (fun j _ hji ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne M a b hji.symm, zero_mul]) (fun h ↦
      absurd (Finset.mem_univ _) h)]; simp [Matrix.blockDiagonal'_apply_eq]
  rw [hsplit]; obtain ⟨⟨i₀, a₀⟩, hi₀⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ ↦ by
    simpa [star_trivial] using (hM i).posSemidef.dotProduct_mulVec_nonneg (fun a ↦ x ⟨i, a⟩))
    ⟨i₀, Finset.mem_univ i₀, by
      simpa [star_trivial] using
        (Matrix.posDef_iff_dotProduct_mulVec.mp (hM i₀)).2 (fun h ↦ hi₀ (congrFun h a₀))⟩

/-- `jolliffeLambda p hsum ρ` is positive definite whenever every block is positive definite. -/
theorem jolliffeLambda_posDef {k total : ℕ} (p : Fin k → ℕ) (hsum : (∑ i : Fin k, p i) = total)
    (ρ : Fin k → ℝ) (hblk : ∀ i, (jolliffeBlock (p i) (ρ i)).PosDef) :
    (jolliffeLambda p hsum ρ).PosDef := by
  rw [jolliffeLambda_def]; exact (blockDiagonal'_posDef hblk).submatrix (Equiv.injective _)
/-- `jolliffeLambda p hsum ρ` is positive definite whenever `0 ≤ ρ i < 1` for all `i`. -/
theorem jolliffeLambda_posDef_of_nonneg {k total : ℕ} (p : Fin k → ℕ)
    (hsum : (∑ i : Fin k, p i) = total) {ρ : Fin k → ℝ} (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i < 1) :
    (jolliffeLambda p hsum ρ).PosDef :=
  jolliffeLambda_posDef p hsum ρ fun i ↦ jolliffeBlock_posDef_of_nonneg (p i) (hρ i).1 (hρ i).2
/-- `jolliffeLambda` is invertible whenever it is positive definite. -/
theorem isUnit_jolliffeLambda {k total : ℕ} (p : Fin k → ℕ) (hsum : (∑ i : Fin k, p i) = total)
    (ρ : Fin k → ℝ) (hpd : (jolliffeLambda p hsum ρ).PosDef) :
    IsUnit (jolliffeLambda p hsum ρ) := hpd.isUnit

/-- Jolliffe adversarial matrix `S = U * diag(σ) * Vᵀ` (`sec5.tex:137`). -/
def jolliffeMatrix {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) (σ : Fin p → ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ := U * Matrix.diagonal σ * Vᵀ
/-- Definitional unfolding of `jolliffeMatrix`. -/
theorem jolliffeMatrix_def {n p : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) (σ : Fin p → ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) : jolliffeMatrix U σ V = U * Matrix.diagonal σ * Vᵀ := by rfl

/-- QR existence and Jolliffe matrix construction (`sec5.tex:137-138`): positive-definite `Λ`
has QR `Λ = V * R` with `V ∈ orthogonalGroup`, positive diag `R`, preserved singular values. -/
theorem exists_jolliffeQR_and_matrix {n p k : ℕ} (pBlock : Fin k → ℕ)
    (hsum : (∑ i : Fin k, pBlock i) = p) {ρ : Fin k → ℝ}
    (hpd : (jolliffeLambda pBlock hsum ρ).PosDef) (U : Matrix (Fin n) (Fin p) ℝ)
    (hU : U.IsOrthonormalCols) (σ : Fin p → ℝ) :
    ∃ (V : Matrix (Fin p) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
      V ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧ IsThinQR (jolliffeLambda pBlock hsum ρ) V R ∧
      (∀ j : Fin p, 0 < R j j) ∧
      ∀ j : ℕ, (jolliffeMatrix U σ V).singularValue j = (Matrix.diagonal σ).singularValue j := by
  obtain ⟨V, R, hQR, -, hpos⟩ := exists_thin_qr_real (le_refl p) (jolliffeLambda pBlock hsum ρ)
  have hrank : (jolliffeLambda pBlock hsum ρ).rank = p := (sensIdentifiable_iff_rank_eq _).mp <|
    by rw [sensIdentifiable_iff]; exact isUnit_transpose_mul_self hpd.isUnit
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
    (isOrthonormalCols_iff_mem_orthogonalGroup V).mp (isThinQR_iff.mp hQR).1
  refine ⟨V, R, hV_orth, hQR, hpos hrank, fun j ↦ ?_⟩
  have hVt : Vᵀ ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV_orth
  rw [jolliffeMatrix_def, singularValue_mul_orthogonal_right _ hVt j, hU.singularValue_mul_left]

/-! ### 5. Orthogonal Column Extension and Sorensen–Embree Matrix (`sec5.tex:164-180`) -/

/-- Concatenate `A : Fin p × Fin k` and `B : Fin p × Fin (p - k)` horizontally (`k ≤ p`), defined
via `Matrix.concatOrthonormalCols`. -/
public abbrev stackCols {p k : ℕ} (hk : k ≤ p) (A : Matrix (Fin p) (Fin k) ℝ)
    (B : Matrix (Fin p) (Fin (p - k)) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.concatOrthonormalCols hk A B
/-- Definitional unfolding of `stackCols`. -/
theorem stackCols_def {p k : ℕ} (hk : k ≤ p) (A : Matrix (Fin p) (Fin k) ℝ)
    (B : Matrix (Fin p) (Fin (p - k)) ℝ) :
    stackCols hk A B = Matrix.concatOrthonormalCols hk A B := rfl
/-- Entrywise evaluation of `stackCols`. -/
@[grind =] theorem stackCols_apply {p k : ℕ} (hk : k ≤ p) (A : Matrix (Fin p) (Fin k) ℝ)
    (B : Matrix (Fin p) (Fin (p - k)) ℝ) (i j : Fin p) : stackCols hk A B i j =
      if hj : j.1 < k then A i ⟨j.1, hj⟩ else B i ⟨j.1 - k, by omega⟩ := by
  rw [stackCols, Matrix.concatOrthonormalCols_apply]
/-- Leading `k` columns of `stackCols hk A B` equal `A`. -/
@[simp] theorem colBlockLeft_stackCols {p k : ℕ} (hk : k ≤ p) (A : Matrix (Fin p) (Fin k) ℝ)
    (B : Matrix (Fin p) (Fin (p - k)) ℝ) : colBlockLeft k hk (stackCols hk A B) = A := by
  ext i j; simp [colBlockLeft_apply, j.2]
/-- Trailing `p - k` columns of `stackCols hk A B` equal `B`. -/
@[simp] theorem colBlockRight_stackCols {p k : ℕ} (hk : k ≤ p) (A : Matrix (Fin p) (Fin k) ℝ)
    (B : Matrix (Fin p) (Fin (p - k)) ℝ) : colBlockRight k hk (stackCols hk A B) = B := by
  ext i j; have hj : ¬ (k + j.1 < k) := by omega
  simp [hj]

/-- Stacking mutually orthogonal orthonormal-column blocks gives an orthogonal matrix. -/
theorem stackCols_mem_orthogonalGroup {p k : ℕ} (hk : k ≤ p) {A : Matrix (Fin p) (Fin k) ℝ}
    {B : Matrix (Fin p) (Fin (p - k)) ℝ} (hA : A.IsOrthonormalCols)
    (hB : B.IsOrthonormalCols) (horth : Aᵀ * B = 0) :
    stackCols hk A B ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
  have hU : stackCols hk A B ∈ Matrix.unitaryGroup (Fin p) ℝ :=
    Matrix.concatOrthonormalCols_mem_unitaryGroup hk
      (Matrix.isUnitaryCols_iff.mpr (Matrix.isOrthonormalCols_iff.mp hA))
      (Matrix.isUnitaryCols_iff.mpr (Matrix.isOrthonormalCols_iff.mp hB)) horth
  exact (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mpr (Matrix.mem_unitaryGroup_iff'.mp hU)

/-- Any orthonormal-column matrix `V_k : Fin p × Fin k` (`k ≤ p`) extends to an orthogonal
matrix `V ∈ orthogonalGroup (Fin p) ℝ` with `colBlockLeft k hk V = V_k`. -/
theorem exists_orthogonal_compl_extension {p k : ℕ} (hk : k ≤ p)
    {Vk : Matrix (Fin p) (Fin k) ℝ} (hVk : Vk.IsOrthonormalCols) :
    ∃ V ∈ Matrix.orthogonalGroup (Fin p) ℝ, colBlockLeft k hk V = Vk := by
  obtain ⟨Vp, hVp, horth, -⟩ := Matrix.exists_isOrthonormalCols_compl hVk
  exact ⟨stackCols hk Vk Vp, stackCols_mem_orthogonalGroup hk hVk hVp horth,
    colBlockLeft_stackCols hk Vk Vp⟩

private theorem exists_isOrthonormalCols_of_le {m r : ℕ} (hrm : r ≤ m) :
    ∃ U : Matrix (Fin m) (Fin r) ℝ, U.IsOrthonormalCols := by
  refine ⟨Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, Matrix.isOrthonormalCols_iff.mpr ?_⟩
  ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨a.1, lt_of_lt_of_le a.2 hrm⟩ (fun i _ hi ↦ by
    simp [show i.1 ≠ a.1 from fun h ↦ hi (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  by_cases hab : a = b <;> simp [hab, Fin.val_ne_of_ne]

/-- Sorensen–Embree `p × k` matrix `L` with `1` on diagonal and `-1` below (`sec5.tex:171`). -/
def sorensenEmbreeL (p k : ℕ) : Matrix (Fin p) (Fin k) ℝ :=
  Matrix.of fun (i : Fin p) (j : Fin k) ↦ if i.1 = j.1 then 1 else if j.1 < i.1 then -1 else 0
/-- Definitional unfolding of `sorensenEmbreeL`. -/
theorem sorensenEmbreeL_def (p k : ℕ) : sorensenEmbreeL p k = Matrix.of fun (i : Fin p)
    (j : Fin k) ↦ if i.1 = j.1 then 1 else if j.1 < i.1 then -1 else 0 := by rfl
/-- Entrywise evaluation of `sorensenEmbreeL`. -/
@[simp, grind =] theorem sorensenEmbreeL_apply (p k : ℕ) (i : Fin p) (j : Fin k) :
    sorensenEmbreeL p k i j = if i.1 = j.1 then 1 else if j.1 < i.1 then -1 else 0 := by rfl

/-- `sorensenEmbreeL p k` has full column rank `k` whenever `k ≤ p`. -/
theorem sorensenEmbreeL_rank {p k : ℕ} (hk : k ≤ p) : (sorensenEmbreeL p k).rank = k := by
  let L11 : Matrix (Fin k) (Fin k) ℝ := rowBlockTop k hk (sorensenEmbreeL p k)
  have htri : L11ᵀ.IsUpperTriangular := fun i j hji ↦ by
    have hlt : j.1 < i.1 := hji; simp [L11, ne_of_lt hlt, not_lt.mpr hlt.le]
  have hdet : IsUnit L11.det := (Matrix.isUnit_iff_isUnit_det L11).mp <| by
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose,
      Matrix.det_of_isUpperTriangular htri, isUnit_iff_ne_zero]; simp [L11]
  have hinj : Function.Injective (sorensenEmbreeL p k).mulVecLin := fun x y hxy ↦ by
    have h0 : (sorensenEmbreeL p k) *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    have hinv := congrArg (L11⁻¹ *ᵥ ·) (show L11 *ᵥ (x - y) = 0 by
      ext i; simpa [L11, rowBlockTop_apply, Matrix.mulVec, dotProduct] using
        congrFun h0 (Fin.castLE hk i))
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L11 hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv; exact sub_eq_zero.mp hinv
  simpa [Matrix.rank] using LinearMap.finrank_range_of_inj hinj

/-- Orthonormal factor `V_k` from the thin QR factorization of `sorensenEmbreeL p k` (`k ≤ p`). -/
noncomputable def sorensenEmbreeVk (p k : ℕ) (hk : k ≤ p) : Matrix (Fin p) (Fin k) ℝ :=
  (exists_thin_qr_real hk (sorensenEmbreeL p k)).choose
/-- Upper-triangular factor `R` from the thin QR factorization of `sorensenEmbreeL p k`. -/
noncomputable def sorensenEmbreeR (p k : ℕ) (hk : k ≤ p) : Matrix (Fin k) (Fin k) ℝ :=
  (exists_thin_qr_real hk (sorensenEmbreeL p k)).choose_spec.choose
/-- `sorensenEmbreeVk` and `sorensenEmbreeR` form a thin QR factorization of `sorensenEmbreeL`
with strictly positive diagonal entries. -/
theorem sorensenEmbreeVk_isThinQR (p k : ℕ) (hk : k ≤ p) :
    IsThinQR (sorensenEmbreeL p k) (sorensenEmbreeVk p k hk) (sorensenEmbreeR p k hk) ∧
      ∀ j : Fin k, 0 < sorensenEmbreeR p k hk j j :=
  let h := (exists_thin_qr_real hk (sorensenEmbreeL p k)).choose_spec.choose_spec
  ⟨h.1, h.2.2 (sorensenEmbreeL_rank hk)⟩
/-- `sorensenEmbreeVk p k hk` has orthonormal columns. -/
theorem sorensenEmbreeVk_isOrthonormalCols (p k : ℕ) (hk : k ≤ p) :
    (sorensenEmbreeVk p k hk).IsOrthonormalCols :=
  (isThinQR_iff.mp (sorensenEmbreeVk_isThinQR p k hk).1).1
/-- Orthogonal `p × p` completion `V = [V_k, V_{p-k}]` for Sorensen–Embree (`sec5.tex:167`). -/
noncomputable def sorensenEmbreeV (p k : ℕ) (hk : k ≤ p) : Matrix (Fin p) (Fin p) ℝ :=
  (exists_orthogonal_compl_extension hk (sorensenEmbreeVk_isOrthonormalCols p k hk)).choose
/-- `sorensenEmbreeV p k hk` is in `orthogonalGroup (Fin p) ℝ` extending `sorensenEmbreeVk`. -/
theorem sorensenEmbreeV_spec (p k : ℕ) (hk : k ≤ p) :
    sorensenEmbreeV p k hk ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      colBlockLeft k hk (sorensenEmbreeV p k hk) = sorensenEmbreeVk p k hk :=
  (exists_orthogonal_compl_extension hk (sorensenEmbreeVk_isOrthonormalCols p k hk)).choose_spec
/-- Sorensen–Embree adversarial matrix `S = U * diag(σ) * Vᵀ` (`sec5.tex:164`). -/
noncomputable def sorensenEmbreeMatrix {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (U : Matrix (Fin n) (Fin p) ℝ) (σ : Fin p → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  U * Matrix.diagonal σ * (sorensenEmbreeV p k hk)ᵀ
/-- Definitional unfolding of `sorensenEmbreeMatrix`. -/
theorem sorensenEmbreeMatrix_def {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (U : Matrix (Fin n) (Fin p) ℝ) (σ : Fin p → ℝ) :
    sorensenEmbreeMatrix k hk U σ = U * Matrix.diagonal σ * (sorensenEmbreeV p k hk)ᵀ := by rfl

/-! ### 6. SHIPS Matrix (`sec5.tex:189-214`) and `sec5.tex:197` Discrepancy Witness -/

/-- Upper-triangular matrix `T` with `1` on diagonal and `-1` strictly above (`sec5.tex:202`). -/
def shipsT (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j : Fin k ↦ if i = j then 1 else if i < j then -1 else 0
/-- Definitional unfolding of `shipsT`. -/
theorem shipsT_def (k : ℕ) :
    shipsT k = Matrix.of fun i j : Fin k ↦ if i = j then 1 else if i < j then -1 else 0 := by rfl
/-- Entrywise evaluation of `shipsT`. -/
@[simp, grind =] theorem shipsT_apply (k : ℕ) (i j : Fin k) :
    shipsT k i j = if i = j then 1 else if i < j then -1 else 0 := by rfl
/-- `shipsT k` equals `kahanUpper k 1`. -/
theorem shipsT_eq_kahanUpper (k : ℕ) : shipsT k = kahanUpper k 1 := by rfl
/-- `shipsT k` is upper triangular. -/
theorem shipsT_isUpperTriangular (k : ℕ) : (shipsT k).IsUpperTriangular :=
  kahanUpper_isUpperTriangular k 1

/-- For `1 ≤ k`, `1 ≤ ‖shipsT k‖₂`. -/
theorem one_le_spectralNorm_shipsT {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ Matrix.spectralNorm (shipsT k) := by
  let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk⟩ 1
  have hTe0 : (shipsT k).toEuclideanLin e0 = e0 := by
    apply WithLp.ofLp_injective 2; ext i; change ((shipsT k) *ᵥ e0.ofLp) i = e0.ofLp i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj ↦ by simp [e0, hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hi : i = ⟨0, hk⟩
    · subst hi; simp [e0]
    · simp [e0, hi, show ¬ i < ⟨0, hk⟩ from Nat.not_lt_zero i.1]
  simpa only [hTe0, show ‖e0‖ = 1 by simp [e0], mul_one] using
    Matrix.norm_toEuclideanLin_le_spectralNorm (shipsT k) e0
/-- For `1 ≤ k`, `0 < ‖shipsT k‖₂`. -/
theorem spectralNorm_shipsT_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Matrix.spectralNorm (shipsT k) :=
  zero_lt_one.trans_le (one_le_spectralNorm_shipsT hk)
/-- Leading `k × k` block `V₁₁ = T / (2 ‖T‖₂)` of the SHIPS right factor (`sec5.tex:201`). -/
noncomputable def shipsV11 (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  (1 / (2 * Matrix.spectralNorm (shipsT k))) • shipsT k
/-- Definitional unfolding of `shipsV11`. -/
theorem shipsV11_def (k : ℕ) :
    shipsV11 k = (1 / (2 * Matrix.spectralNorm (shipsT k))) • shipsT k := by rfl
/-- `‖shipsV11 k‖₂ ≤ 1 / 2` unconditionally. -/
theorem spectralNorm_shipsV11_le (k : ℕ) : Matrix.spectralNorm (shipsV11 k) ≤ 1 / 2 := by
  rw [shipsV11_def, Matrix.spectralNorm_smul]
  rcases eq_or_lt_of_le (Matrix.spectralNorm_nonneg (shipsT k)) with h0 | hpos
  · simp [← h0]
  · rw [abs_of_pos (div_pos one_pos (mul_pos two_pos hpos))]
    exact le_of_eq (by have := hpos.ne'; field_simp)
/-- For `1 ≤ k`, `‖shipsV11 k‖₂ = 1 / 2`. -/
theorem spectralNorm_shipsV11_eq {k : ℕ} (hk : 1 ≤ k) :
    Matrix.spectralNorm (shipsV11 k) = 1 / 2 := by
  have hpos := spectralNorm_shipsT_pos hk
  rw [shipsV11_def, Matrix.spectralNorm_smul, abs_of_pos (div_pos one_pos (mul_pos two_pos hpos))]
  have hne : Matrix.spectralNorm (shipsT k) ≠ 0 := hpos.ne'; field_simp
/-- If `‖A‖₂ < 1`, then `1 - Aᵀ * A` is positive definite. -/
theorem posDef_one_sub_transpose_mul_of_spectralNorm_lt_one {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : Matrix.spectralNorm A < 1) : (1 - Aᵀ * A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by simp [Matrix.IsHermitian]) fun x hx ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
  have hv_sq : x ⬝ᵥ x = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [v, sq]
  have hAv_sq : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ‖A.toEuclideanLin v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by
      change (A *ᵥ x) i * (A *ᵥ x) i = ‖(A *ᵥ x) i‖ ^ 2; simp [Real.norm_eq_abs, sq]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦
    hx (funext fun i ↦ congrFun (congrArg (WithLp.ofLp (p := 2)) h0) i)
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ Matrix.spectralNorm A ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_toEuclideanLin_le_spectralNorm A v) 2
  have h1 : Matrix.spectralNorm A ^ 2 < 1 := by nlinarith [Matrix.spectralNorm_nonneg A]
  rw [hv_sq, hAv_sq]; nlinarith [sq_pos_of_pos hv_pos]
/-- `(1 - V₁₁ᵀ * V₁₁).PosDef` for `V₁₁ = shipsV11 k`. -/
theorem ships_one_sub_transpose_mul_posDef (k : ℕ) : (1 - (shipsV11 k)ᵀ * shipsV11 k).PosDef :=
  posDef_one_sub_transpose_mul_of_spectralNorm_lt_one
    ((spectralNorm_shipsV11_le k).trans_lt (by norm_num))

open scoped MatrixOrder in
/-- Repaired square-root factor `(I - V₁₁ᵀ V₁₁)^{1/2}` (`sec5.tex:197` repaired). -/
noncomputable def shipsComplementFactor (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  CFC.sqrt (1 - (shipsV11 k)ᵀ * shipsV11 k)
open scoped MatrixOrder in
/-- Definitional unfolding of `shipsComplementFactor`. -/
theorem shipsComplementFactor_def (k : ℕ) :
    shipsComplementFactor k = CFC.sqrt (1 - (shipsV11 k)ᵀ * shipsV11 k) := by rfl
open scoped MatrixOrder in
private theorem transpose_cfc_sqrt_mul_cfc_sqrt {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) : (CFC.sqrt S)ᵀ * CFC.sqrt S = S := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self S hS.nonneg
/-- `shipsComplementFactor k` satisfies `Cᵀ * C = 1 - V₁₁ᵀ * V₁₁`. -/
theorem shipsComplementFactor_transpose_mul_self (k : ℕ) :
    (shipsComplementFactor k)ᵀ * shipsComplementFactor k = 1 - (shipsV11 k)ᵀ * shipsV11 k := by
  rw [shipsComplementFactor_def]
  exact transpose_cfc_sqrt_mul_cfc_sqrt (ships_one_sub_transpose_mul_posDef k).posSemidef

/-- Repaired SHIPS block `V_k` stacking `V₁₁` over `Ũ * (I - V₁₁ᵀ V₁₁)^{1/2}` (`sec5.tex:197`). -/
noncomputable def shipsVk (p k : ℕ) (hk : k ≤ p) (Ũ : Matrix (Fin (p - k)) (Fin k) ℝ) :
    Matrix (Fin p) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 < k then shipsV11 k ⟨i.1, hi⟩ j
    else (Ũ * shipsComplementFactor k) ⟨i.1 - k, by omega⟩ j
/-- Definitional unfolding of `shipsVk`. -/
theorem shipsVk_def (p k : ℕ) (hk : k ≤ p) (Ũ : Matrix (Fin (p - k)) (Fin k) ℝ) :
    shipsVk p k hk Ũ = Matrix.of fun i j ↦ if hi : i.1 < k then shipsV11 k ⟨i.1, hi⟩ j
      else (Ũ * shipsComplementFactor k) ⟨i.1 - k, by omega⟩ j := by rfl
/-- Entrywise evaluation of `shipsVk`. -/
@[simp, grind =] theorem shipsVk_apply (p k : ℕ) (hk : k ≤ p)
    (Ũ : Matrix (Fin (p - k)) (Fin k) ℝ) (i : Fin p) (j : Fin k) :
    shipsVk p k hk Ũ i j = if hi : i.1 < k then shipsV11 k ⟨i.1, hi⟩ j
      else (Ũ * shipsComplementFactor k) ⟨i.1 - k, by omega⟩ j := by rfl
/-- Repaired SHIPS `V_k` has orthonormal columns whenever `Ũ` has orthonormal columns. -/
theorem shipsVk_isOrthonormalCols {p k : ℕ} (hk : k ≤ p) {Ũ : Matrix (Fin (p - k)) (Fin k) ℝ}
    (hŨ : Ũ.IsOrthonormalCols) : (shipsVk p k hk Ũ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; let C := shipsComplementFactor k
  have hbot : (Ũ * C)ᵀ * (Ũ * C) = 1 - (shipsV11 k)ᵀ * shipsV11 k := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Ũᵀ Ũ C,
      Matrix.isOrthonormalCols_iff.mp hŨ, Matrix.one_mul,
      shipsComplementFactor_transpose_mul_self]
  ext a b; rw [Matrix.mul_apply, sum_fin_split k hk]
  have h1 : ∑ i : Fin k, (shipsVk p k hk Ũ)ᵀ a (Fin.castLE hk i) *
      shipsVk p k hk Ũ (Fin.castLE hk i) b = ((shipsV11 k)ᵀ * shipsV11 k) a b := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  have h2 : ∑ i : Fin (p - k), (shipsVk p k hk Ũ)ᵀ a ⟨k + i.1, by omega⟩ *
      shipsVk p k hk Ũ ⟨k + i.1, by omega⟩ b = ((Ũ * C)ᵀ * (Ũ * C)) a b := by
    rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
      have hi : ¬ (k + i.1 < k) := by omega
      simp only [Matrix.transpose_apply, shipsVk_apply, hi, ↓reduceDIte,
        show (⟨k + i.1 - k, by omega⟩ : Fin (p - k)) = i from Fin.ext (by dsimp; omega)]; rfl
  rw [h1, h2, hbot, ← Matrix.add_apply, add_sub_cancel]
/-- Orthogonal `p × p` completion `V = [V_k, V_{p-k}]` for SHIPS (`sec5.tex:194`). -/
noncomputable def shipsV (p k : ℕ) (hk : k ≤ p) {Ũ : Matrix (Fin (p - k)) (Fin k) ℝ}
    (hŨ : Ũ.IsOrthonormalCols) : Matrix (Fin p) (Fin p) ℝ :=
  (exists_orthogonal_compl_extension hk (shipsVk_isOrthonormalCols hk hŨ)).choose
/-- `shipsV p k hk hŨ` belongs to `orthogonalGroup (Fin p) ℝ` and extends `shipsVk`. -/
theorem shipsV_spec {p k : ℕ} (hk : k ≤ p) {Ũ : Matrix (Fin (p - k)) (Fin k) ℝ}
    (hŨ : Ũ.IsOrthonormalCols) : shipsV p k hk hŨ ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      colBlockLeft k hk (shipsV p k hk hŨ) = shipsVk p k hk Ũ :=
  (exists_orthogonal_compl_extension hk (shipsVk_isOrthonormalCols hk hŨ)).choose_spec
/-- SHIPS adversarial matrix `S = U * diag(σ) * Vᵀ` (`sec5.tex:192`). -/
noncomputable def shipsMatrix {n p : ℕ} (k : ℕ) (hk : k ≤ p) (U : Matrix (Fin n) (Fin p) ℝ)
    (σ : Fin p → ℝ) {Ũ : Matrix (Fin (p - k)) (Fin k) ℝ}
    (hŨ : Ũ.IsOrthonormalCols) : Matrix (Fin n) (Fin p) ℝ :=
  U * Matrix.diagonal σ * (shipsV p k hk hŨ)ᵀ
/-- Definitional unfolding of `shipsMatrix`. -/
theorem shipsMatrix_def {n p : ℕ} (k : ℕ) (hk : k ≤ p) (U : Matrix (Fin n) (Fin p) ℝ)
    (σ : Fin p → ℝ) {Ũ : Matrix (Fin (p - k)) (Fin k) ℝ} (hŨ : Ũ.IsOrthonormalCols) :
    shipsMatrix k hk U σ hŨ = U * Matrix.diagonal σ * (shipsV p k hk hŨ)ᵀ := by rfl

/-- **Discrepancy witness (`sec5.tex:197`)**: for `k = 2`, the literally printed SHIPS formula uses
`I - V₁₁ V₁₁` instead of `I - V₁₁ᵀ V₁₁`, failing symmetry and `V₁₁ᵀ V₁₁ + (I - V₁₁ V₁₁) = I`. -/
theorem erratum_sec5_ships_witness :
    0 < (1 - shipsV11 2 * shipsV11 2) 0 1 ∧ (1 - shipsV11 2 * shipsV11 2) 1 0 = 0 ∧
      ¬ (1 - shipsV11 2 * shipsV11 2).IsSymm ∧
      (shipsV11 2)ᵀ * shipsV11 2 + (1 - shipsV11 2 * shipsV11 2) ≠ 1 := by
  let c : ℝ := 1 / (2 * Matrix.spectralNorm (shipsT 2))
  have hcV : shipsV11 2 = c • shipsT 2 := rfl
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos
    (div_pos one_pos (mul_pos two_pos (spectralNorm_shipsT_pos (by decide))))
  have hsmul : ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
      ((c • A) * (c • B)) i j = c ^ 2 * (A * B) i j := fun A B i j ↦ by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply]; ring
  have h01 : (1 - shipsV11 2 * shipsV11 2) 0 1 = 2 * c ^ 2 := by
    rw [hcV, Matrix.sub_apply, Matrix.one_apply_ne (by decide), hsmul,
      show (shipsT 2 * shipsT 2) 0 1 = -2 by simp [Matrix.mul_apply]; norm_num]; ring
  have h10 : (1 - shipsV11 2 * shipsV11 2) 1 0 = 0 := by
    rw [hcV, Matrix.sub_apply, Matrix.one_apply_ne (by decide), hsmul,
      show (shipsT 2 * shipsT 2) 1 0 = 0 by simp [Matrix.mul_apply]]; ring
  refine ⟨h01.symm ▸ mul_pos two_pos hc2, h10, fun hsym ↦ ?_, fun heq ↦ ?_⟩
  · have he := congrFun (congrFun hsym 1) 0; rw [Matrix.transpose_apply, h01, h10] at he; linarith
  · have hvt01 : ((shipsV11 2)ᵀ * shipsV11 2) 0 1 = -c ^ 2 := by
      rw [hcV, Matrix.transpose_smul, hsmul,
        show ((shipsT 2)ᵀ * shipsT 2) 0 1 = -1 by simp [Matrix.mul_apply]]; ring
    have h01' := congrFun (congrFun heq 0) 1
    rw [Matrix.add_apply, Matrix.one_apply_ne (by decide), h01, hvt01] at h01'; linarith

/-! ### 7. Concrete Non-Vacuity for Section 5 Dimensions (`sec5.tex:115-213`) -/

private theorem colBlockLeft_rank_of_isUnit {p k : ℕ} (hk : k ≤ p)
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsUnit A) : (colBlockLeft k hk A).rank = k := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hinj : Function.Injective (colBlockLeft k hk A).mulVecLin := fun x y hxy ↦ by
    let z : Fin p → ℝ := fun i ↦ if hi : i.1 < k then x ⟨i.1, hi⟩ - y ⟨i.1, hi⟩ else 0
    have h0 : A *ᵥ z = 0 := by
      ext a; have hrow : (A *ᵥ z) a = (colBlockLeft k hk A *ᵥ (x - y)) a := by
        rw [Matrix.mulVec, dotProduct, sum_fin_split k hk,
          show (∑ j : Fin (p - k), A a ⟨k + j.1, by omega⟩ * z ⟨k + j.1, by omega⟩) = 0 from
            Finset.sum_eq_zero fun j _ ↦ by simp [z], add_zero, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [z, colBlockLeft_apply, j.2]
      rw [hrow, Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]; exact congrFun hxy a
    have hz := congrArg (A⁻¹ *ᵥ ·) h0; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hz
    ext j; exact sub_eq_zero.mp (by simpa [z, j.2] using congrFun hz (Fin.castLE hk j))
  simpa [Matrix.rank] using LinearMap.finrank_range_of_inj hinj

/-- Non-vacuity for Section 5.2 Kahan (`n = 100`, `k = 99`, `ζ ∈ [0.9, 0.99999]`). -/
theorem kahan_100_nonvacuity {ζ : ℝ} (hζ : ζ ∈ Set.Icc (0.9 : ℝ) 0.99999) :
    let φ := Real.sqrt (1 - ζ ^ 2); let S := kahanMatrix 100 ζ φ
    0 < φ ∧ ζ ^ 2 + φ ^ 2 = 1 ∧ S.IsUpperTriangular ∧ IsUnit S ∧ S.rank = 100 ∧
      SensIdentifiable S ∧ 0 < S.singularValue 98 ∧ 0 < S.singularValue 99 ∧
      (∀ j : Fin 100, srrqrColNorm S j = 1) ∧ 0 ≤ relCritGamma1 99 (by decide) S 1 ∧
      relCritGamma1 99 (by decide) S 1 ≤ 1 ∧ 1 ≤ relCritGamma2 99 (by decide) S 1 ∧
      1 ≤ rectCond S ∧ 0 < condRatioTau 99 (by decide) S 1 := by
  intro φ S; have hζ_pos : 0 < ζ := by linarith [hζ.1]
  have h1z : 0 < 1 - ζ ^ 2 := by nlinarith [hζ.1, hζ.2]
  have hunit_sq : ζ ^ 2 + φ ^ 2 = 1 := by dsimp [φ]; rw [Real.sq_sqrt h1z.le]; ring
  have hS_unit : IsUnit S := isUnit_kahanMatrix hζ_pos.ne' φ
  have hS_rank : S.rank = 100 := kahanMatrix_rank hζ_pos.ne' φ
  have hσ98 : 0 < S.singularValue 98 := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hσ99 : 0 < S.singularValue 99 := Matrix.singularValue_pos_of_lt_rank (by omega)
  exact ⟨Real.sqrt_pos.mpr h1z, hunit_sq, kahanMatrix_isUpperTriangular 100 ζ φ, hS_unit,
    hS_rank, (sensIdentifiable_iff_rank_eq S).mpr hS_rank, hσ98, hσ99,
    fun j ↦ srrqrColNorm_kahanMatrix_eq_one 100 hunit_sq j,
    relCritGamma1_nonneg 99 (by decide) S 1, relCritGamma1_le_one 99 (by decide) S 1 hσ98,
    one_le_relCritGamma2 99 (by decide) S 1 hσ99, one_le_rectCond hσ99,
    condRatioTau_pos 99 (by decide) S 1 (by rw [Matrix.singularValue_pos_iff, map_one, mul_one,
      colBlockLeft_rank_of_isUnit (by decide) hS_unit]; decide) hσ99⟩
/-- Non-vacuity for Section 5.2 Gu–Eisenstat (`n = 100`, `k = 98`, `ζ ∈ [0.9, 0.99999]`). -/
theorem guEisenstat_100_nonvacuity {ζ : ℝ} (hζ : ζ ∈ Set.Icc (0.9 : ℝ) 0.99999) :
    let φ := Real.sqrt (1 - ζ ^ 2); let S := guEisenstatMatrix 100 ζ φ
    0 < guEisenstatMu 100 ζ φ ∧ S.IsUpperTriangular ∧ IsUnit S ∧ S.rank = 100 ∧
      SensIdentifiable S ∧ 0 < S.singularValue 97 ∧ 0 < S.singularValue 98 ∧ 1 ≤ rectCond S := by
  intro φ S; have hζ_pos : 0 < ζ := by linarith [hζ.1]
  have hS_rank : S.rank = 100 := guEisenstatMatrix_rank (by decide) hζ_pos.ne' φ
  exact ⟨guEisenstatMu_pos (by decide) hζ_pos.ne' φ, guEisenstatMatrix_isUpperTriangular 100 ζ φ,
    isUnit_guEisenstatMatrix (by decide) hζ_pos.ne' φ, hS_rank,
    (sensIdentifiable_iff_rank_eq S).mpr hS_rank, Matrix.singularValue_pos_of_lt_rank (by omega),
    Matrix.singularValue_pos_of_lt_rank (by omega),
    one_le_rectCond (Matrix.singularValue_pos_of_lt_rank (by omega))⟩

private theorem singularValue_step_pos {n : ℕ} (U : Matrix (Fin n) (Fin 100) ℝ)
    (hU : U.IsOrthonormalCols) (V : Matrix (Fin 100) (Fin 100) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin 100) ℝ) :
    let σ : Fin 100 → ℝ := fun j ↦ if j.1 < 20 then 1000 else 1
    (U * Matrix.diagonal σ * Vᵀ).rank = 100 := by
  intro σ; have hVt : Vᵀ ∈ Matrix.orthogonalGroup (Fin 100) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 100) ℝ).mp hV
  have h99 : 0 < (U * Matrix.diagonal σ * Vᵀ).singularValue 99 := by
    rw [singularValue_mul_orthogonal_right _ hVt 99, hU.singularValue_mul_left,
      singularValue_diagonal_of_antitone (fun i ↦ by dsimp [σ]; split_ifs <;> norm_num)
        (fun a b hab ↦ by have : a.1 ≤ b.1 := hab; dsimp [σ]; split_ifs <;>
          first | exact le_rfl | omega | norm_num) ⟨99, by decide⟩]
    dsimp [σ]; norm_num
  exact le_antisymm (by simpa using (U * Matrix.diagonal σ * Vᵀ).rank_le_width)
    ((Matrix.singularValue_pos_iff _ 99).mp h99)

/-- Non-vacuity for Section 5.2 Jolliffe (`n = 200`, `p = 100`, `p_i = 5`, `k = 20`). -/
theorem jolliffe_200_100_20_nonvacuity {ρ : Fin 20 → ℝ}
    (hρ : ∀ i : Fin 20, ρ i ∈ Set.Icc (0.9 : ℝ) 0.99999) :
    let pBlock : Fin 20 → ℕ := fun _ ↦ 5
    have hsum : (∑ i : Fin 20, pBlock i) = 100 := by decide
    let Λ := jolliffeLambda pBlock hsum ρ
    let σ : Fin 100 → ℝ := fun j ↦ if j.1 < 20 then 1000 else 1
    Λ.PosDef ∧ IsUnit Λ ∧
      ∃ (U : Matrix (Fin 200) (Fin 100) ℝ) (V R : Matrix (Fin 100) (Fin 100) ℝ),
        U.IsOrthonormalCols ∧ V ∈ Matrix.orthogonalGroup (Fin 100) ℝ ∧
        IsThinQR Λ V R ∧ (∀ j : Fin 100, 0 < R j j) ∧
        (jolliffeMatrix U σ V).rank = 100 ∧ SensIdentifiable (jolliffeMatrix U σ V) := by
  intro pBlock hsum Λ σ
  have hpd : Λ.PosDef := jolliffeLambda_posDef_of_nonneg pBlock hsum
    (fun i ↦ ⟨by linarith [(hρ i).1], by linarith [(hρ i).2]⟩)
  obtain ⟨U, hU⟩ := exists_isOrthonormalCols_of_le (by decide : 100 ≤ 200)
  obtain ⟨V, R, hV, hQR, hRpos, _⟩ := exists_jolliffeQR_and_matrix pBlock hsum hpd U hU σ
  have hrank : (jolliffeMatrix U σ V).rank = 100 := singularValue_step_pos U hU V hV
  exact ⟨hpd, hpd.isUnit, U, V, R, hU, hV, hQR, hRpos, hrank,
    (sensIdentifiable_iff_rank_eq _).mpr hrank⟩
/-- Non-vacuity for Section 5.2 Sorensen–Embree (`n = 200`, `p = 100`, `k = 20`). -/
theorem sorensenEmbree_200_100_20_nonvacuity :
    (sorensenEmbreeL 100 20).rank = 20 ∧
      (sorensenEmbreeVk 100 20 (by decide)).IsOrthonormalCols ∧
      sorensenEmbreeV 100 20 (by decide) ∈ Matrix.orthogonalGroup (Fin 100) ℝ ∧
      colBlockLeft 20 (by decide) (sorensenEmbreeV 100 20 (by decide)) =
        sorensenEmbreeVk 100 20 (by decide) ∧
      ∃ (U : Matrix (Fin 200) (Fin 100) ℝ), U.IsOrthonormalCols ∧
        let σ : Fin 100 → ℝ := fun j ↦ if j.1 < 20 then 1000 else 1
        (sorensenEmbreeMatrix 20 (by decide) U σ).rank = 100 := by
  obtain ⟨U, hU⟩ := exists_isOrthonormalCols_of_le (by decide : 100 ≤ 200)
  have hV_spec := sorensenEmbreeV_spec 100 20 (by decide)
  exact ⟨sorensenEmbreeL_rank (by decide), sorensenEmbreeVk_isOrthonormalCols 100 20 (by decide),
    hV_spec.1, hV_spec.2, U, hU, singularValue_step_pos U hU _ hV_spec.1⟩
/-- Non-vacuity for Section 5.2 SHIPS (`n = 200`, `p = 100`, `k = 20`). -/
theorem ships_200_100_20_nonvacuity :
    0 < Matrix.spectralNorm (shipsT 20) ∧ Matrix.spectralNorm (shipsV11 20) = 1 / 2 ∧
      (1 - (shipsV11 20)ᵀ * shipsV11 20).PosDef ∧
      ∃ (Ũ : Matrix (Fin (100 - 20)) (Fin 20) ℝ) (hŨ : Ũ.IsOrthonormalCols)
        (U : Matrix (Fin 200) (Fin 100) ℝ), U.IsOrthonormalCols ∧
        (shipsVk 100 20 (by decide) Ũ).IsOrthonormalCols ∧
        shipsV 100 20 (by decide) hŨ ∈ Matrix.orthogonalGroup (Fin 100) ℝ ∧
        colBlockLeft 20 (by decide) (shipsV 100 20 (by decide) hŨ) =
          shipsVk 100 20 (by decide) Ũ ∧
        let σ : Fin 100 → ℝ := fun j ↦ if j.1 < 20 then 1000 else 1
        (shipsMatrix 20 (by decide) U σ hŨ).rank = 100 := by
  obtain ⟨Ũ, hŨ⟩ := exists_isOrthonormalCols_of_le (by decide : 20 ≤ 100 - 20)
  obtain ⟨U, hU⟩ := exists_isOrthonormalCols_of_le (by decide : 100 ≤ 200)
  have hV := shipsV_spec (by decide : 20 ≤ 100) hŨ
  exact ⟨spectralNorm_shipsT_pos (by decide), spectralNorm_shipsV11_eq (by decide),
    ships_one_sub_transpose_mul_posDef 20, Ũ, hŨ, U, hU,
    shipsVk_isOrthonormalCols (by decide) hŨ, hV.1, hV.2, singularValue_step_pos U hU _ hV.1⟩

end Papers.arxiv_2205_04203
