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

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Harmonic Regressor Shift Invariance of Capacitance Matrices and Denominators

Time-invariance theorems for moving-window recursive least squares under orthogonal regressor
shifts and their specialization to `harmonicRegressor q k`, formalizing the constancy claims in
Alexander Stotsky, *Performance Enhancement of the Recursive Least Squares Algorithms with Rank
Two Updates* (`arXiv:2507.11095v1`, `Lambda_2_Arxiv1.tex`).

## Main declarations

- **Harmonic rotation operator**: `harmonicRotation`, `harmonicRotation_def`,
  `harmonicRotation_transpose_mul_self`, `harmonicRotation_mul_transpose_self`,
  `isUnit_harmonicRotation`, `harmonicRegressor_add_one`.
- **Orthogonal-shift invariance**: `infoMatrix_shift_eq`, `inv_infoMatrix_shift_eq`,
  `isUnit_infoMatrix_const_of_orthogonalShift`, `posDef_infoMatrix_const_of_orthogonalShift`,
  `minEigenvalue_infoMatrix_const_of_orthogonalShift`, `rankTwoRegMatrix_shift_eq`,
  `capacitanceMatrix_infoMatrix_const_of_orthogonalShift`, `rankTwo_proj_shift_eq`.
- **Harmonic specializations**: `infoMatrix_harmonicRegressor_add_one`,
  `isUnit_infoMatrix_harmonicRegressor_iff`, `posDef_infoMatrix_harmonicRegressor_iff`,
  `minEigenvalue_infoMatrix_harmonicRegressor_const`, `capacitanceMatrix_harmonicRegressor_const`,
  `decomposed_denominators_harmonicRegressor_const`, `rankTwo_proj_harmonicRegressor_add_one`.

## Source correspondence

- Section 2 (`\label{r2}`, Eq. (4)): constancy of `S = λ D + Q_kᵀ Γ_{k-1} Q_k`
  (`capacitanceMatrix_harmonicRegressor_const`).
- Section 3 (`\label{si}`, Eq. (9)): constancy of the updating and downdating denominators
  (`decomposed_denominators_harmonicRegressor_const`).

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_11095

open scoped Matrix

/-! ### Block-diagonal harmonic rotation operator -/

section HarmonicRotation

/-- Block-diagonal orthogonal rotation matrix on `Fin m × Fin 2` with `2 × 2` diagonal blocks
`[[cos (q i), -sin (q i)], [sin (q i), cos (q i)]]`. -/
noncomputable def harmonicRotation {m : ℕ} (q : Fin m → ℝ) :
    Matrix (Fin m × Fin 2) (Fin m × Fin 2) ℝ :=
  Matrix.of fun p₁ p₂ ↦
    if p₁.1 = p₂.1 then
      if p₁.2 = 0 then (if p₂.2 = 0 then Real.cos (q p₁.1) else -Real.sin (q p₁.1))
      else (if p₂.2 = 0 then Real.sin (q p₁.1) else Real.cos (q p₁.1))
    else 0

/-- Definitional formula for `harmonicRotation`. -/
theorem harmonicRotation_def {m : ℕ} (q : Fin m → ℝ) :
    harmonicRotation q =
      Matrix.of fun p₁ p₂ ↦
        if p₁.1 = p₂.1 then
          if p₁.2 = 0 then (if p₂.2 = 0 then Real.cos (q p₁.1) else -Real.sin (q p₁.1))
          else (if p₂.2 = 0 then Real.sin (q p₁.1) else Real.cos (q p₁.1))
        else 0 :=
  by rfl

/-- Entrywise formula for `harmonicRotation`. -/
@[simp, grind =]
theorem harmonicRotation_apply {m : ℕ} (q : Fin m → ℝ) (p₁ p₂ : Fin m × Fin 2) :
    harmonicRotation q p₁ p₂ =
      if p₁.1 = p₂.1 then
        if p₁.2 = 0 then (if p₂.2 = 0 then Real.cos (q p₁.1) else -Real.sin (q p₁.1))
        else (if p₂.2 = 0 then Real.sin (q p₁.1) else Real.cos (q p₁.1))
      else 0 :=
  by rfl

private lemma harmonicRotation_transpose {m : ℕ} (q : Fin m → ℝ) :
    (harmonicRotation q)ᵀ = harmonicRotation (-q) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, harmonicRotation_apply, Pi.neg_apply, Real.cos_neg,
    Real.sin_neg, neg_neg]
  by_cases hij : i = j
  · subst hij; fin_cases a <;> fin_cases b <;> simp
  · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]

/-- `harmonicRotation q` satisfies `Rᵀ * R = 1`. -/
theorem harmonicRotation_transpose_mul_self {m : ℕ} (q : Fin m → ℝ) :
    (harmonicRotation q)ᵀ * harmonicRotation q = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, harmonicRotation_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
        one_ne_zero, zero_ne_one, and_self, and_false]
      · simpa [sq] using Real.cos_sq_add_sin_sq (q i)
      · ring
      · ring
      · simpa [sq, add_comm] using Real.cos_sq_add_sin_sq (q i)
    · intro r _ hri; simp [hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]

/-- `harmonicRotation q` satisfies `R * Rᵀ = 1`. -/
theorem harmonicRotation_mul_transpose_self {m : ℕ} (q : Fin m → ℝ) :
    harmonicRotation q * (harmonicRotation q)ᵀ = 1 := by
  have hq : harmonicRotation q = (harmonicRotation (-q))ᵀ := by
    rw [harmonicRotation_transpose, neg_neg]
  rw [harmonicRotation_transpose, hq]
  exact harmonicRotation_transpose_mul_self (-q)

/-- `harmonicRotation q` is invertible. -/
theorem isUnit_harmonicRotation {m : ℕ} (q : Fin m → ℝ) : IsUnit (harmonicRotation q) :=
  isUnit_iff_exists_inv.mpr ⟨(harmonicRotation q)ᵀ, harmonicRotation_mul_transpose_self q⟩

/-- One-step time shift of `harmonicRegressor q` is multiplication by `harmonicRotation q`. -/
theorem harmonicRegressor_add_one {m : ℕ} (q : Fin m → ℝ) (k : ℤ) :
    harmonicRegressor q (k + 1) = harmonicRotation q *ᵥ harmonicRegressor q k := by
  ext ⟨i, a⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [Fin.sum_univ_two, harmonicRotation_apply, ↓reduceIte, harmonicRegressor_apply_zero,
      harmonicRegressor_apply_one]
    have harg : q i * ((k : ℝ) + 1) = q i * (k : ℝ) + q i := by ring
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, one_ne_zero, harmonicRegressor_apply_zero,
        Int.cast_add, Int.cast_one, harg, Real.cos_add]; ring
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, harmonicRegressor_apply_one,
        Int.cast_add, Int.cast_one, harg, Real.sin_add]; ring
  · intro r _ hri; have hir : i ≠ r := hri.symm; simp [harmonicRotation_apply, hir]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end HarmonicRotation

/-! ### General orthogonal-shift invariance -/

section OrthogonalShift

variable {n : Type*} [Fintype n]

private lemma vecMulVec_mulVec (R : Matrix n n ℝ) (v : n → ℝ) :
    Matrix.vecMulVec (R *ᵥ v) (R *ᵥ v) = R * Matrix.vecMulVec v v * Rᵀ := by
  ext r c
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Under an orthogonal shift `φ (k + 1) = R *ᵥ φ k`, the moving-window information matrix
transforms by orthogonal congruence `A_{k+1} = R * A_k * Rᵀ`. -/
theorem infoMatrix_shift_eq (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (R : Matrix n n ℝ)
    (hshift : ∀ k : ℤ, φ (k + 1) = R *ᵥ φ k) (k : ℤ) :
    infoMatrix φ w lam (k + 1) = R * infoMatrix φ w lam k * Rᵀ := by
  rw [infoMatrix_eq_sum_range, infoMatrix_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hidx : k + 1 - (m : ℤ) = (k - (m : ℤ)) + 1 := by ring
  rw [hidx, hshift, vecMulVec_mulVec, Matrix.mul_smul, Matrix.smul_mul]

/-- Under an orthogonal shift `φ (k + 1) = R *ᵥ φ k`, the two-column rank-two regressor matrix
transforms by `Q_{k+1} = R * Q_k`. -/
theorem rankTwoRegMatrix_shift_eq (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (R : Matrix n n ℝ)
    (hshift : ∀ k : ℤ, φ (k + 1) = R *ᵥ φ k) (k : ℤ) :
    rankTwoRegMatrix φ w lam (k + 1) = R * rankTwoRegMatrix φ w lam k := by
  ext i j
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, rankTwoRegMatrix_apply_zero, hshift k, Matrix.mul_apply,
      Matrix.mulVec, dotProduct]
  · have hidx : k + 1 - (w : ℤ) = (k - (w : ℤ)) + 1 := by ring
    simp only [Fin.mk_one, Fin.isValue, rankTwoRegMatrix_apply_one, scaledDowndateRegressor_apply,
      hidx, hshift, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable [DecidableEq n]

private lemma int_const_of_succ {α : Type*} (f : ℤ → α) (h : ∀ k : ℤ, f (k + 1) = f k)
    (k : ℤ) : f k = f 0 := by
  refine Int.induction_on k rfl ?_ ?_
  · intro m hm; simpa [Nat.cast_add, Nat.cast_one] using (h (m : ℤ)).trans hm
  · intro m hm
    have hstep := h (-(m : ℤ) - 1)
    rw [sub_add_cancel] at hstep
    exact hstep.symm.trans hm

private lemma int_iff_of_succ (P : ℤ → Prop) (h : ∀ k : ℤ, P (k + 1) ↔ P k) (k : ℤ) :
    P k ↔ P 0 :=
  eq_iff_iff.mp (int_const_of_succ P (fun j ↦ propext (h j)) k)

private lemma inv_conj_orthogonal {R A : Matrix n n ℝ} (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) :
    (R * A * Rᵀ)⁻¹ = R * A⁻¹ * Rᵀ := by
  have hdetA : (R * A * Rᵀ).det = A.det := by
    have hdetR : R.det * Rᵀ.det = 1 := by rw [← Matrix.det_mul, hR', Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul]
    calc R.det * A.det * Rᵀ.det = (R.det * Rᵀ.det) * A.det := by ring
      _ = A.det := by rw [hdetR, one_mul]
  by_cases hA : IsUnit A
  · refine Matrix.inv_eq_right_inv ?_
    calc (R * A * Rᵀ) * (R * A⁻¹ * Rᵀ)
        = R * (A * ((Rᵀ * R) * A⁻¹)) * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = R * (A * A⁻¹) * Rᵀ := by rw [hR, Matrix.one_mul]
      _ = R * Rᵀ := by
          rw [Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.mul_one]
      _ = 1 := hR'
  · have h0 : ¬ IsUnit A.det := fun h ↦ hA ((Matrix.isUnit_iff_isUnit_det A).mpr h)
    rw [Matrix.nonsing_inv_apply_not_isUnit A h0,
      Matrix.nonsing_inv_apply_not_isUnit (R * A * Rᵀ) (by rwa [hdetA]),
      Matrix.mul_zero, Matrix.zero_mul]

private lemma isUnit_conj_orthogonal {R A : Matrix n n ℝ} (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) :
    IsUnit (R * A * Rᵀ) ↔ IsUnit A := by
  have huR : IsUnit R := isUnit_iff_exists_inv.mpr ⟨Rᵀ, hR'⟩
  have huRt : IsUnit Rᵀ := isUnit_iff_exists_inv.mpr ⟨R, hR⟩
  refine ⟨fun h ↦ ?_, fun h ↦ (huR.mul h).mul huRt⟩
  have heq : Rᵀ * (R * A * Rᵀ) * R = A := by
    calc Rᵀ * (R * A * Rᵀ) * R = (Rᵀ * R) * A * (Rᵀ * R) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hR, Matrix.one_mul, Matrix.mul_one]
  simpa only [heq] using (huRt.mul h).mul huR

private lemma posDef_conj_orthogonal {R A : Matrix n n ℝ} (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) :
    (R * A * Rᵀ).PosDef ↔ A.PosDef := by
  have hinjR : Function.Injective R.vecMul := fun _ _ hxy ↦ by
    simpa only [Matrix.vecMul_vecMul, hR', Matrix.vecMul_one] using congrArg (· ᵥ* Rᵀ) hxy
  have hinjRt : Function.Injective Rᵀ.vecMul := fun _ _ hxy ↦ by
    simpa only [Matrix.vecMul_vecMul, hR, Matrix.vecMul_one] using congrArg (· ᵥ* R) hxy
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h.mul_mul_conjTranspose_same hinjR⟩
  have heq : Rᵀ * (R * A * Rᵀ) * Rᵀᴴ = A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    calc Rᵀ * (R * A * Rᵀ) * R = (Rᵀ * R) * A * (Rᵀ * R) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hR, Matrix.one_mul, Matrix.mul_one]
  simpa only [heq] using h.mul_mul_conjTranspose_same hinjRt

private lemma minEigenvalue_conj_orthogonal [Nonempty n] {R A : Matrix n n ℝ}
    (hR : Rᵀ * R = 1) (hA : A.IsHermitian) (hB : (R * A * Rᵀ).IsHermitian) :
    hB.minEigenvalue = hA.minEigenvalue := by
  have hchar : (R * A * Rᵀ).charpoly = A.charpoly := by
    calc (R * A * Rᵀ).charpoly = (Rᵀ * (R * A)).charpoly := Matrix.charpoly_mul_comm (R * A) Rᵀ
      _ = ((Rᵀ * R) * A).charpoly := by rw [Matrix.mul_assoc]
      _ = A.charpoly := by rw [hR, Matrix.one_mul]
  have heig : hB.eigenvalues₀ = hA.eigenvalues₀ := List.ofFn_injective (by
    rw [← hB.sort_roots_charpoly_eq_eigenvalues₀, ← hA.sort_roots_charpoly_eq_eigenvalues₀, hchar])
  rw [Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last,
    Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last, heig]

/-- Under an orthogonal shift `φ (k + 1) = R *ᵥ φ k` with `Rᵀ * R = 1` and `R * Rᵀ = 1`, the
inverse information matrix transforms by `A_{k+1}⁻¹ = R * A_k⁻¹ * Rᵀ`. -/
theorem inv_infoMatrix_shift_eq (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (R : Matrix n n ℝ)
    (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) (hshift : ∀ k : ℤ, φ (k + 1) = R *ᵥ φ k) (k : ℤ) :
    (infoMatrix φ w lam (k + 1))⁻¹ = R * (infoMatrix φ w lam k)⁻¹ * Rᵀ := by
  rw [infoMatrix_shift_eq φ w lam R hshift k]
  exact inv_conj_orthogonal hR hR'

/-- Invertibility of the moving-window information matrix is independent of the time index `k`
under an orthogonal regressor shift. -/
theorem isUnit_infoMatrix_const_of_orthogonalShift (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ)
    (R : Matrix n n ℝ) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1)
    (hshift : ∀ k : ℤ, φ (k + 1) = R *ᵥ φ k) (k : ℤ) :
    IsUnit (infoMatrix φ w lam k) ↔ IsUnit (infoMatrix φ w lam 0) :=
  int_iff_of_succ (fun j ↦ IsUnit (infoMatrix φ w lam j))
    (fun j ↦ by rw [infoMatrix_shift_eq φ w lam R hshift j]; exact isUnit_conj_orthogonal hR hR') k

/-- Positive definiteness of the moving-window information matrix is independent of the time index
`k` under an orthogonal regressor shift. -/
theorem posDef_infoMatrix_const_of_orthogonalShift (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ)
    (R : Matrix n n ℝ) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1)
    (hshift : ∀ k : ℤ, φ (k + 1) = R *ᵥ φ k) (k : ℤ) :
    (infoMatrix φ w lam k).PosDef ↔ (infoMatrix φ w lam 0).PosDef :=
  int_iff_of_succ (fun j ↦ (infoMatrix φ w lam j).PosDef)
    (fun j ↦ by rw [infoMatrix_shift_eq φ w lam R hshift j]; exact posDef_conj_orthogonal hR hR') k

/-- The smallest eigenvalue of the moving-window information matrix is independent of the time
index `k` under an orthogonal regressor shift. -/
theorem minEigenvalue_infoMatrix_const_of_orthogonalShift [Nonempty n] (φ : ℤ → n → ℝ) (w : ℕ)
    (lam : ℝ) (R : Matrix n n ℝ) (hR : Rᵀ * R = 1)
    (hshift : ∀ k : ℤ, φ (k + 1) = R *ᵥ φ k) (k : ℤ) :
    (isHermitian_infoMatrix φ w lam k).minEigenvalue =
      (isHermitian_infoMatrix φ w lam 0).minEigenvalue :=
  int_const_of_succ (fun j ↦ (isHermitian_infoMatrix φ w lam j).minEigenvalue)
    (fun j ↦ by
      have heq := infoMatrix_shift_eq φ w lam R hshift j
      have hB : (R * infoMatrix φ w lam j * Rᵀ).IsHermitian :=
        heq ▸ isHermitian_infoMatrix φ w lam (j + 1)
      exact ((isHermitian_infoMatrix φ w lam (j + 1)).minEigenvalue_congr heq hB).trans
        (minEigenvalue_conj_orthogonal hR (isHermitian_infoMatrix φ w lam j) hB)) k

private lemma capacitanceMatrix_shift_eq (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (R : Matrix n n ℝ)
    (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) (hshift : ∀ k : ℤ, φ (k + 1) = R *ᵥ φ k) (k : ℤ) :
    capacitanceMatrix (infoMatrix φ w lam k)⁻¹ (rankTwoRegMatrix φ w lam (k + 1)) lam =
      capacitanceMatrix (infoMatrix φ w lam (k - 1))⁻¹ (rankTwoRegMatrix φ w lam k) lam := by
  have hinv : (infoMatrix φ w lam k)⁻¹ = R * (infoMatrix φ w lam (k - 1))⁻¹ * Rᵀ := by
    have hk : k = (k - 1) + 1 := by ring
    conv_lhs => rw [hk]
    exact inv_infoMatrix_shift_eq φ w lam R hR hR' hshift (k - 1)
  rw [capacitanceMatrix_def, capacitanceMatrix_def, hinv,
    rankTwoRegMatrix_shift_eq φ w lam R hshift k, Matrix.transpose_mul]
  congr 1
  calc (rankTwoRegMatrix φ w lam k)ᵀ * Rᵀ * (R * (infoMatrix φ w lam (k - 1))⁻¹ * Rᵀ) *
        (R * rankTwoRegMatrix φ w lam k)
      = (rankTwoRegMatrix φ w lam k)ᵀ * (Rᵀ * R) * (infoMatrix φ w lam (k - 1))⁻¹ *
          (Rᵀ * R) * rankTwoRegMatrix φ w lam k := by simp only [Matrix.mul_assoc]
    _ = (rankTwoRegMatrix φ w lam k)ᵀ * (infoMatrix φ w lam (k - 1))⁻¹ *
          rankTwoRegMatrix φ w lam k := by simp only [hR, Matrix.mul_one]

/-- Under an orthogonal shift `φ (k + 1) = R *ᵥ φ k`, the `2 × 2` capacitance matrix
`S_k = λ • D + Q_kᵀ * A_{k-1}⁻¹ * Q_k` is constant (independent of the time index `k`). -/
theorem capacitanceMatrix_infoMatrix_const_of_orthogonalShift (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ)
    (R : Matrix n n ℝ) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1)
    (hshift : ∀ k : ℤ, φ (k + 1) = R *ᵥ φ k) (k₁ k₂ : ℤ) :
    capacitanceMatrix (infoMatrix φ w lam (k₁ - 1))⁻¹ (rankTwoRegMatrix φ w lam k₁) lam =
      capacitanceMatrix (infoMatrix φ w lam (k₂ - 1))⁻¹ (rankTwoRegMatrix φ w lam k₂) lam := by
  have hconst := int_const_of_succ
    (fun k ↦ capacitanceMatrix (infoMatrix φ w lam (k - 1))⁻¹ (rankTwoRegMatrix φ w lam k) lam)
    (fun k ↦ by simpa [add_sub_cancel_right] using
      capacitanceMatrix_shift_eq φ w lam R hR hR' hshift k)
  exact (hconst k₁).trans (hconst k₂).symm

/-- Under an orthogonal shift `φ (k + 1) = R *ᵥ φ k`, the rank-two projection matrix
`Q_k * S_k⁻¹ * Q_kᵀ` transforms by orthogonal congruence `R * (Q_k * S_k⁻¹ * Q_kᵀ) * Rᵀ`. -/
theorem rankTwo_proj_shift_eq (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (R : Matrix n n ℝ)
    (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1) (hshift : ∀ k : ℤ, φ (k + 1) = R *ᵥ φ k) (k : ℤ) :
    rankTwoRegMatrix φ w lam (k + 1) *
        (capacitanceMatrix (infoMatrix φ w lam k)⁻¹ (rankTwoRegMatrix φ w lam (k + 1)) lam)⁻¹ *
        (rankTwoRegMatrix φ w lam (k + 1))ᵀ =
      R * (rankTwoRegMatrix φ w lam k *
          (capacitanceMatrix (infoMatrix φ w lam (k - 1))⁻¹ (rankTwoRegMatrix φ w lam k) lam)⁻¹ *
          (rankTwoRegMatrix φ w lam k)ᵀ) * Rᵀ := by
  rw [capacitanceMatrix_shift_eq φ w lam R hR hR' hshift k,
    rankTwoRegMatrix_shift_eq φ w lam R hshift k, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

end OrthogonalShift

/-! ### Specializations to the harmonic regressor -/

section HarmonicInvariance

private lemma capacitanceMatrix_diag {n : Type*} [Fintype n] (Γ : Matrix n n ℝ)
    (φ : ℤ → n → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam 0 0 = lam + φ k ⬝ᵥ (Γ *ᵥ φ k) ∧
    capacitanceMatrix Γ (rankTwoRegMatrix φ w lam k) lam 1 1 =
      -lam + scaledDowndateRegressor φ w lam k ⬝ᵥ (Γ *ᵥ scaledDowndateRegressor φ w lam k) := by
  constructor <;>
  · rw [capacitanceMatrix_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, rankTwoSignMatrix_apply, ↓reduceIte,
      one_ne_zero, smul_eq_mul, mul_neg, mul_one, Matrix.mul_apply, Matrix.transpose_apply,
      rankTwoRegMatrix_apply_zero, rankTwoRegMatrix_apply_one, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- One-step orthogonal congruence of the harmonic moving-window information matrix. -/
theorem infoMatrix_harmonicRegressor_add_one {m : ℕ} (q : Fin m → ℝ) (w : ℕ) (lam : ℝ) (k : ℤ) :
    infoMatrix (harmonicRegressor q) w lam (k + 1) =
      harmonicRotation q * infoMatrix (harmonicRegressor q) w lam k * (harmonicRotation q)ᵀ :=
  infoMatrix_shift_eq (harmonicRegressor q) w lam (harmonicRotation q)
    (harmonicRegressor_add_one q) k

/-- Invertibility of the harmonic moving-window information matrix is independent of `k`. -/
theorem isUnit_infoMatrix_harmonicRegressor_iff {m : ℕ} (q : Fin m → ℝ) (w : ℕ) (lam : ℝ)
    (k : ℤ) :
    IsUnit (infoMatrix (harmonicRegressor q) w lam k) ↔
      IsUnit (infoMatrix (harmonicRegressor q) w lam 0) :=
  isUnit_infoMatrix_const_of_orthogonalShift (harmonicRegressor q) w lam (harmonicRotation q)
    (harmonicRotation_transpose_mul_self q) (harmonicRotation_mul_transpose_self q)
    (harmonicRegressor_add_one q) k

/-- Positive definiteness of the harmonic moving-window information matrix is independent of `k`. -/
theorem posDef_infoMatrix_harmonicRegressor_iff {m : ℕ} (q : Fin m → ℝ) (w : ℕ) (lam : ℝ)
    (k : ℤ) :
    (infoMatrix (harmonicRegressor q) w lam k).PosDef ↔
      (infoMatrix (harmonicRegressor q) w lam 0).PosDef :=
  posDef_infoMatrix_const_of_orthogonalShift (harmonicRegressor q) w lam (harmonicRotation q)
    (harmonicRotation_transpose_mul_self q) (harmonicRotation_mul_transpose_self q)
    (harmonicRegressor_add_one q) k

/-- The smallest eigenvalue of the harmonic moving-window information matrix is constant in `k`. -/
theorem minEigenvalue_infoMatrix_harmonicRegressor_const {m : ℕ} [NeZero m] (q : Fin m → ℝ)
    (w : ℕ) (lam : ℝ) (k : ℤ) :
    (isHermitian_infoMatrix (harmonicRegressor q) w lam k).minEigenvalue =
      (isHermitian_infoMatrix (harmonicRegressor q) w lam 0).minEigenvalue :=
  minEigenvalue_infoMatrix_const_of_orthogonalShift (harmonicRegressor q) w lam
    (harmonicRotation q) (harmonicRotation_transpose_mul_self q) (harmonicRegressor_add_one q) k

/-- Constancy of the `2 × 2` capacitance matrix `S = λ • D + Q_kᵀ * A_{k-1}⁻¹ * Q_k` for the
harmonic regressor. -/
theorem capacitanceMatrix_harmonicRegressor_const {m : ℕ} (q : Fin m → ℝ) (w : ℕ) (lam : ℝ)
    (k₁ k₂ : ℤ) :
    capacitanceMatrix (infoMatrix (harmonicRegressor q) w lam (k₁ - 1))⁻¹
        (rankTwoRegMatrix (harmonicRegressor q) w lam k₁) lam =
      capacitanceMatrix (infoMatrix (harmonicRegressor q) w lam (k₂ - 1))⁻¹
        (rankTwoRegMatrix (harmonicRegressor q) w lam k₂) lam :=
  capacitanceMatrix_infoMatrix_const_of_orthogonalShift (harmonicRegressor q) w lam
    (harmonicRotation q) (harmonicRotation_transpose_mul_self q)
    (harmonicRotation_mul_transpose_self q) (harmonicRegressor_add_one q) k₁ k₂

/-- Constancy of both updating and downdating denominators in the decomposed parallel rank-two
gain update for the harmonic regressor. -/
theorem decomposed_denominators_harmonicRegressor_const {m : ℕ} (q : Fin m → ℝ) (w : ℕ)
    (lam : ℝ) (k₁ k₂ : ℤ) :
    (lam + harmonicRegressor q k₁ ⬝ᵥ
        ((infoMatrix (harmonicRegressor q) w lam (k₁ - 1))⁻¹ *ᵥ harmonicRegressor q k₁) =
      lam + harmonicRegressor q k₂ ⬝ᵥ
        ((infoMatrix (harmonicRegressor q) w lam (k₂ - 1))⁻¹ *ᵥ harmonicRegressor q k₂)) ∧
    (-lam + scaledDowndateRegressor (harmonicRegressor q) w lam k₁ ⬝ᵥ
        ((infoMatrix (harmonicRegressor q) w lam (k₁ - 1))⁻¹ *ᵥ
          scaledDowndateRegressor (harmonicRegressor q) w lam k₁) =
      -lam + scaledDowndateRegressor (harmonicRegressor q) w lam k₂ ⬝ᵥ
        ((infoMatrix (harmonicRegressor q) w lam (k₂ - 1))⁻¹ *ᵥ
          scaledDowndateRegressor (harmonicRegressor q) w lam k₂)) := by
  have hS := capacitanceMatrix_harmonicRegressor_const q w lam k₁ k₂
  have h1 := capacitanceMatrix_diag (infoMatrix (harmonicRegressor q) w lam (k₁ - 1))⁻¹
    (harmonicRegressor q) w lam k₁
  have h2 := capacitanceMatrix_diag (infoMatrix (harmonicRegressor q) w lam (k₂ - 1))⁻¹
    (harmonicRegressor q) w lam k₂
  exact ⟨by rw [← h1.1, ← h2.1, hS], by rw [← h1.2, ← h2.2, hS]⟩

/-- One-step orthogonal congruence of the harmonic rank-two projection matrix
`Q_k * S_k⁻¹ * Q_kᵀ`. -/
theorem rankTwo_proj_harmonicRegressor_add_one {m : ℕ} (q : Fin m → ℝ) (w : ℕ) (lam : ℝ)
    (k : ℤ) :
    rankTwoRegMatrix (harmonicRegressor q) w lam (k + 1) *
        (capacitanceMatrix (infoMatrix (harmonicRegressor q) w lam k)⁻¹
          (rankTwoRegMatrix (harmonicRegressor q) w lam (k + 1)) lam)⁻¹ *
        (rankTwoRegMatrix (harmonicRegressor q) w lam (k + 1))ᵀ =
      harmonicRotation q * (rankTwoRegMatrix (harmonicRegressor q) w lam k *
          (capacitanceMatrix (infoMatrix (harmonicRegressor q) w lam (k - 1))⁻¹
            (rankTwoRegMatrix (harmonicRegressor q) w lam k) lam)⁻¹ *
          (rankTwoRegMatrix (harmonicRegressor q) w lam k)ᵀ) * (harmonicRotation q)ᵀ :=
  rankTwo_proj_shift_eq (harmonicRegressor q) w lam (harmonicRotation q)
    (harmonicRotation_transpose_mul_self q) (harmonicRotation_mul_transpose_self q)
    (harmonicRegressor_add_one q) k

end HarmonicInvariance

end Papers.arxiv_2507_11095
