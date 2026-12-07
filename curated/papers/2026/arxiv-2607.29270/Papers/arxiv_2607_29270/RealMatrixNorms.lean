module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, "Iterative Methods for Computing
the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications", arXiv:2607.29270,
https://arxiv.org/abs/2607.29270. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Real Matrix Norms and Thin SVD Bridges for Rectangular Matrices

This module bridges `Matrix.matrixFrobNorm`, `Matrix.l2OpNorm`, and `Matrix.CompactSVD`
(`Matrix.exists_orderedThinSVD`) to arbitrary `[Fintype p] [Fintype q]` index types inside
`namespace Papers.arxiv_2607_29270`, providing orthogonal-column invariance, submultiplicativity,
and the positive-singular-value rectangular thin SVD predicate `IsThinSVD` used throughout
Section 4 and Section 4.5 of Ahmadi-Asl, Leplat, and Alkousa (`arXiv:2607.29270`).

## Main declarations

* `Papers.arxiv_2607_29270.l2OpNorm_eq_l2_opNorm`,
  `Papers.arxiv_2607_29270.l2OpNorm_pos_iff`,
  `Papers.arxiv_2607_29270.matrixFrobNorm_pos_iff`,
  `Papers.arxiv_2607_29270.matrixFrobNorm_sq_eq_trace_transpose_mul`,
  `Papers.arxiv_2607_29270.matrixFrobNorm_transpose`,
  `Papers.arxiv_2607_29270.l2OpNorm_diagonal`,
  `Papers.arxiv_2607_29270.matrixFrobNorm_sq_diagonal`,
  `Papers.arxiv_2607_29270.l2OpNorm_mul_of_transpose_mul_eq_one`,
  `Papers.arxiv_2607_29270.l2OpNorm_mul_transpose_of_transpose_mul_eq_one`,
  `Papers.arxiv_2607_29270.matrixFrobNorm_mul_of_transpose_mul_eq_one`,
  `Papers.arxiv_2607_29270.matrixFrobNorm_mul_transpose_of_transpose_mul_eq_one`,
  `Papers.arxiv_2607_29270.rank_pos_iff_ne_zero`.
* `Papers.arxiv_2607_29270.IsThinSVD`, `Papers.arxiv_2607_29270.exists_isThinSVD`,
  `Papers.arxiv_2607_29270.IsThinSVD.pinv_eq`, `Papers.arxiv_2607_29270.IsThinSVD.mul_pinv_eq`,
  `Papers.arxiv_2607_29270.IsThinSVD.pinv_mul_eq`,
  `Papers.arxiv_2607_29270.IsThinSVD.transpose_mul_self_eq`,
  `Papers.arxiv_2607_29270.IsThinSVD.l2OpNorm_eq`,
  `Papers.arxiv_2607_29270.IsThinSVD.l2OpNorm_pinv_eq`,
  `Papers.arxiv_2607_29270.IsThinSVD.matrixFrobNorm_sq_eq`,
  `Papers.arxiv_2607_29270.IsThinSVD.matrixFrobNorm_pinv_sq_eq`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2607_29270

/-! ### 1. Real Frobenius and Euclidean spectral norm calculus -/

section RealMatrixNorms

variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]

/-- Definitional bridge from `Matrix.l2OpNorm` to the scoped `Matrix.Norms.L2Operator` norm. -/
theorem l2OpNorm_eq_l2_opNorm [DecidableEq q] (M : Matrix p q ℝ) :
    Matrix.l2OpNorm M = (open scoped Matrix.Norms.L2Operator in ‖M‖) := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2OpNorm_def, Matrix.l2_opNorm_def]

/-- Positivity characterization of `Matrix.l2OpNorm`. -/
theorem l2OpNorm_pos_iff [DecidableEq q] {M : Matrix p q ℝ} :
    0 < Matrix.l2OpNorm M ↔ M ≠ 0 := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2OpNorm_eq_l2_opNorm, norm_pos_iff]

/-- Positivity characterization of `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_pos_iff {M : Matrix p q ℝ} :
    0 < Matrix.matrixFrobNorm M ↔ M ≠ 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.matrixFrobNorm_eq_frobenius_norm, norm_pos_iff]

/-- Left spectral--Frobenius submultiplicativity via `Matrix.l2OpNorm` and
`Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_mul_le_l2OpNorm_mul [DecidableEq p] (A : Matrix r p ℝ) (B : Matrix p q ℝ) :
    Matrix.matrixFrobNorm (A * B) ≤ Matrix.l2OpNorm A * Matrix.matrixFrobNorm B := by
  rw [l2OpNorm_eq_l2_opNorm]
  exact Matrix.matrixFrobNorm_mul_le_l2_opNorm_mul A B

/-- Right Frobenius--spectral submultiplicativity via `Matrix.matrixFrobNorm` and
`Matrix.l2OpNorm`. -/
theorem matrixFrobNorm_mul_le_mul_l2OpNorm [DecidableEq q] (A : Matrix r p ℝ) (B : Matrix p q ℝ) :
    Matrix.matrixFrobNorm (A * B) ≤ Matrix.matrixFrobNorm A * Matrix.l2OpNorm B := by
  rw [l2OpNorm_eq_l2_opNorm]
  exact Matrix.matrixFrobNorm_mul_le_mul_l2_opNorm A B

/-- Comparison `Matrix.l2OpNorm A ≤ Matrix.matrixFrobNorm A`. -/
theorem l2OpNorm_le_matrixFrobNorm [DecidableEq q] (A : Matrix p q ℝ) :
    Matrix.l2OpNorm A ≤ Matrix.matrixFrobNorm A := by
  rw [l2OpNorm_eq_l2_opNorm]
  exact Matrix.l2_opNorm_le_matrixFrobNorm A

/-- Squared Frobenius norm of a real matrix as `trace (Mᵀ * M)`. -/
theorem matrixFrobNorm_sq_eq_trace_transpose_mul (M : Matrix p q ℝ) :
    Matrix.matrixFrobNorm M ^ 2 = (Mᵀ * M).trace := by
  rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real]

/-- Transposing a real matrix preserves `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_transpose (M : Matrix p q ℝ) :
    Matrix.matrixFrobNorm Mᵀ = Matrix.matrixFrobNorm M := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.matrixFrobNorm_conjTranspose M

/-- The Euclidean spectral norm of a real diagonal matrix is the sup norm of its diagonal. -/
theorem l2OpNorm_diagonal [DecidableEq p] (d : p → ℝ) :
    Matrix.l2OpNorm (Matrix.diagonal d) = ‖d‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2OpNorm_eq_l2_opNorm]
  exact Matrix.l2_opNorm_diagonal d

/-- Left multiplication by a matrix with orthonormal columns (`Uᵀ * U = 1`) preserves
`Matrix.l2OpNorm`. -/
theorem l2OpNorm_mul_of_transpose_mul_eq_one [DecidableEq q] [DecidableEq r] {U : Matrix p q ℝ}
    (hU : Uᵀ * U = 1) (B : Matrix q r ℝ) :
    Matrix.l2OpNorm (U * B) = Matrix.l2OpNorm B := by
  have hsq : Matrix.l2OpNorm (U * B) ^ 2 = Matrix.l2OpNorm B ^ 2 := by
    open scoped Matrix.Norms.L2Operator in
    rw [l2OpNorm_eq_l2_opNorm, l2OpNorm_eq_l2_opNorm, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  exact (sq_eq_sq₀ (Matrix.l2OpNorm_nonneg _) (Matrix.l2OpNorm_nonneg _)).mp hsq

/-- Right multiplication by a matrix with orthonormal rows (`Vᵀ * V = 1`) preserves
`Matrix.l2OpNorm`. -/
theorem l2OpNorm_mul_transpose_of_transpose_mul_eq_one [DecidableEq q] [DecidableEq r]
    {V : Matrix q r ℝ} (hV : Vᵀ * V = 1) (A : Matrix p r ℝ) :
    Matrix.l2OpNorm (A * Vᵀ) = Matrix.l2OpNorm A := by
  classical
  calc Matrix.l2OpNorm (A * Vᵀ)
      = Matrix.l2OpNorm (A * Vᵀ)ᵀ := (Matrix.l2OpNorm_transpose _).symm
    _ = Matrix.l2OpNorm (V * Aᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = Matrix.l2OpNorm Aᵀ := l2OpNorm_mul_of_transpose_mul_eq_one hV Aᵀ
    _ = Matrix.l2OpNorm A := Matrix.l2OpNorm_transpose A

/-- Left multiplication by a matrix with orthonormal columns (`Uᵀ * U = 1`) preserves
`Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_mul_of_transpose_mul_eq_one [DecidableEq q] {U : Matrix p q ℝ}
    (hU : Uᵀ * U = 1) (B : Matrix q r ℝ) :
    Matrix.matrixFrobNorm (U * B) = Matrix.matrixFrobNorm B := by
  refine (sq_eq_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq_eq_trace_transpose_mul, matrixFrobNorm_sq_eq_trace_transpose_mul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

/-- Right multiplication by a matrix with orthonormal rows (`Vᵀ * V = 1`) preserves
`Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_mul_transpose_of_transpose_mul_eq_one [DecidableEq r] {V : Matrix q r ℝ}
    (hV : Vᵀ * V = 1) (A : Matrix p r ℝ) :
    Matrix.matrixFrobNorm (A * Vᵀ) = Matrix.matrixFrobNorm A := by
  calc Matrix.matrixFrobNorm (A * Vᵀ)
      = Matrix.matrixFrobNorm (A * Vᵀ)ᵀ := (matrixFrobNorm_transpose _).symm
    _ = Matrix.matrixFrobNorm (V * Aᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = Matrix.matrixFrobNorm Aᵀ := matrixFrobNorm_mul_of_transpose_mul_eq_one hV Aᵀ
    _ = Matrix.matrixFrobNorm A := matrixFrobNorm_transpose A

/-- The squared Frobenius norm of a real diagonal matrix is the sum of squares of its entries. -/
theorem matrixFrobNorm_sq_diagonal [DecidableEq p] (d : p → ℝ) :
    Matrix.matrixFrobNorm (Matrix.diagonal d) ^ 2 = ∑ i : p, d i ^ 2 := by
  rw [Matrix.matrixFrobNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A real matrix is nonzero if and only if its rank is strictly positive. -/
theorem rank_pos_iff_ne_zero {p' q' : Type*} [Finite p'] [Fintype q'] {M : Matrix p' q' ℝ} :
    0 < M.rank ↔ M ≠ 0 := by
  classical
  have : Fintype p' := Fintype.ofFinite p'
  rw [Nat.pos_iff_ne_zero, ne_eq, M.rank_eq_finrank_range_toEuclideanLin,
    Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h h0
    exact h (by simp [h0])
  · intro h h0
    exact h (Matrix.toEuclideanLin.injective (by simpa using h0))

/-- Helper identifying the `Pi` sup norm of `d : Fin k → ℝ` with `Finset.univ.sup'` when `0 < k`. -/
theorem pi_norm_eq_sup'_abs {k : ℕ} (hk : 0 < k) (d : Fin k → ℝ) :
    ‖d‖ = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i ↦ |d i|) := by
  let S := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i ↦ |d i|)
  have hS_nn : 0 ≤ S :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |d i|) (Finset.mem_univ ⟨0, hk⟩))
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg hS_nn).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    simpa [Real.norm_eq_abs] using norm_le_pi_norm d i

end RealMatrixNorms

/-! ### 2. Thin SVD predicate and `Matrix.exists_orderedThinSVD` transport -/

section ThinSVD

variable {p q : Type*} [Fintype p] [Fintype q]

/-- Predicate asserting that `(U, V, σ)` is a positive-singular-value thin SVD of
`M : Matrix p q ℝ`: `M = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, and strictly
positive antitone `σ : Fin M.rank → ℝ`. -/
def IsThinSVD (M : Matrix p q ℝ) (U : Matrix p (Fin M.rank) ℝ) (V : Matrix q (Fin M.rank) ℝ)
    (σ : Fin M.rank → ℝ) : Prop :=
  (∀ i, 0 < σ i) ∧ Antitone σ ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ M = U * Matrix.diagonal σ * Vᵀ

/-- Universal existence of a thin SVD for every real rectangular matrix `M : Matrix p q ℝ`,
derived by column truncation of `Matrix.exists_orderedThinSVD`. -/
theorem exists_isThinSVD (M : Matrix p q ℝ) :
    ∃ (U : Matrix p (Fin M.rank) ℝ) (V : Matrix q (Fin M.rank) ℝ) (σ : Fin M.rank → ℝ),
      IsThinSVD M U V σ := by
  classical
  let ep : p ≃ Fin (Fintype.card p) := Fintype.equivFin p
  let eq : q ≃ Fin (Fintype.card q) := Fintype.equivFin q
  let M₀ : Matrix (Fin (Fintype.card p)) (Fin (Fintype.card q)) ℝ :=
    M.submatrix ep.symm eq.symm
  have hrank : M₀.rank = M.rank := by
    change (Matrix.reindex ep eq M).rank = M.rank
    exact Matrix.rank_reindex ep eq M
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD M₀
  have hr_le : M.rank ≤ min (Fintype.card p) (Fintype.card q) :=
    le_min M.rank_le_card_height M.rank_le_card_width
  let e : Fin M.rank → Fin (min (Fintype.card p) (Fintype.card q)) := Fin.castLE hr_le
  let U : Matrix p (Fin M.rank) ℝ := D.U.submatrix ep e
  let V : Matrix q (Fin M.rank) ℝ := D.V.submatrix eq e
  let σ : Fin M.rank → ℝ := D.s ∘ e
  have hσ_pos : ∀ i : Fin M.rank, 0 < σ i := fun i ↦
    (hD.singularValues_pos_iff_lt_rank (e i)).mpr (by rw [hrank]; exact i.isLt)
  have hσ_anti : Antitone σ := fun i j hij ↦ hD.2 hij
  have hU_orth : Uᵀ * U = 1 := by
    have hDU : D.Uᵀ * D.U = 1 := (Matrix.CompactSVD.isCompactSVD_iff D M₀).mp hD.1 |>.1
    ext i j
    have hij := congrFun (congrFun hDU (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, U,
      Matrix.submatrix_apply] at hij ⊢
    rw [Equiv.sum_comp ep (fun a ↦ D.U a (e i) * D.U a (e j)), hij]
    by_cases h : i = j
    · subst h; simp
    · have he : e i ≠ e j := fun h' ↦ h ((Fin.castLE_injective hr_le) h')
      simp [h, he]
  have hV_orth : Vᵀ * V = 1 := by
    have hDV : D.Vᵀ * D.V = 1 := (Matrix.CompactSVD.isCompactSVD_iff D M₀).mp hD.1 |>.2.1
    ext i j
    have hij := congrFun (congrFun hDV (e i)) (e j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, V,
      Matrix.submatrix_apply] at hij ⊢
    rw [Equiv.sum_comp eq (fun b ↦ D.V b (e i) * D.V b (e j)), hij]
    by_cases h : i = j
    · subst h; simp
    · have he : e i ≠ e j := fun h' ↦ h ((Fin.castLE_injective hr_le) h')
      simp [h, he]
  have hfac : M = U * Matrix.diagonal σ * Vᵀ := by
    have hM₀ : M₀ = D.eval := hD.1.2.2.2
    ext a b
    have hab := congrFun (congrFun hM₀ (ep a)) (eq b)
    simp only [M₀, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.CompactSVD.eval_apply] at hab
    rw [hab]
    have hRHS : (U * Matrix.diagonal σ * Vᵀ) a b =
        ∑ k : Fin M.rank, D.U (ep a) (e k) * D.s (e k) * D.V (eq b) (e k) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      rfl
    rw [hRHS]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ ↦ e k) (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective hr_le h) ?_ (fun _ _ _ ↦ rfl)
    intro k _ hk
    have hk_lt : (k : ℕ) < M.rank := by
      by_contra hge
      have h0 : ¬ 0 < D.s k := by
        rw [hD.singularValues_pos_iff_lt_rank k, hrank]
        exact hge
      have hnonneg : 0 ≤ D.s k := hD.1.2.2.1 k
      have hs0 : D.s k = 0 := le_antisymm (not_lt.mp h0) hnonneg
      exact hk (by rw [hs0]; simp)
    have he : e ⟨k, hk_lt⟩ = k := by ext; rfl
    exact ⟨⟨k, hk_lt⟩, Finset.mem_univ _, by simpa only [he] using hk, he⟩
  exact ⟨U, V, σ, hσ_pos, hσ_anti, hU_orth, hV_orth, hfac⟩

namespace IsThinSVD

variable {M : Matrix p q ℝ} {U : Matrix p (Fin M.rank) ℝ} {V : Matrix q (Fin M.rank) ℝ}
  {σ : Fin M.rank → ℝ} (hS : IsThinSVD M U V σ)
include hS

theorem sigma_pos (i : Fin M.rank) : 0 < σ i := hS.1 i
theorem sigma_antitone : Antitone σ := hS.2.1
theorem U_orth : Uᵀ * U = 1 := hS.2.2.1
theorem V_orth : Vᵀ * V = 1 := hS.2.2.2.1
theorem factorization : M = U * Matrix.diagonal σ * Vᵀ := hS.2.2.2.2

/-- Multiplication law `(U * diagonal d * Vᵀ) * (V * diagonal e * Uᵀ)`. -/
theorem mul_diag_mul_transpose_mul (d e : Fin M.rank → ℝ) :
    (U * Matrix.diagonal d * Vᵀ) * (V * Matrix.diagonal e * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ d i * e i) * Uᵀ := by
  calc (U * Matrix.diagonal d * Vᵀ) * (V * Matrix.diagonal e * Uᵀ)
      = U * Matrix.diagonal d * (Vᵀ * V) * Matrix.diagonal e * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal e) * Uᵀ := by
        rw [hS.V_orth, Matrix.mul_one, Matrix.mul_assoc]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ d i * e i) * Uᵀ := by
        rw [Matrix.diagonal_mul_diagonal]

/-- Multiplication law `(V * diagonal d * Uᵀ) * (U * diagonal e * Vᵀ)`. -/
theorem transpose_mul_diag_mul (d e : Fin M.rank → ℝ) :
    (V * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal e * Vᵀ) =
      V * Matrix.diagonal (fun i ↦ d i * e i) * Vᵀ := by
  calc (V * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal e * Vᵀ)
      = V * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal e * Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal d * Matrix.diagonal e) * Vᵀ := by
        rw [hS.U_orth, Matrix.mul_one, Matrix.mul_assoc]; simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i ↦ d i * e i) * Vᵀ := by
        rw [Matrix.diagonal_mul_diagonal]

/-- Left multiplication of `M` by `V * diagonal d * Uᵀ`. -/
theorem mul_V_diag_U_transpose (d : Fin M.rank → ℝ) :
    M * (V * Matrix.diagonal d * Uᵀ) = U * Matrix.diagonal (fun i ↦ σ i * d i) * Uᵀ := by
  calc M * (V * Matrix.diagonal d * Uᵀ)
      = (U * Matrix.diagonal σ * Vᵀ) * (V * Matrix.diagonal d * Uᵀ) :=
        congrArg (· * _) hS.factorization
    _ = U * Matrix.diagonal (fun i ↦ σ i * d i) * Uᵀ := hS.mul_diag_mul_transpose_mul σ d

/-- Right multiplication of `V * diagonal d * Uᵀ` by `M`. -/
theorem V_diag_U_transpose_mul (d : Fin M.rank → ℝ) :
    (V * Matrix.diagonal d * Uᵀ) * M = V * Matrix.diagonal (fun i ↦ d i * σ i) * Vᵀ := by
  calc (V * Matrix.diagonal d * Uᵀ) * M
      = (V * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal σ * Vᵀ) :=
        congrArg (_ * ·) hS.factorization
    _ = V * Matrix.diagonal (fun i ↦ d i * σ i) * Vᵀ := hS.transpose_mul_diag_mul d σ

/-- Explicit thin-SVD formula for `M.pinv = V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ`. -/
theorem pinv_eq : M.pinv = V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ := by
  symm
  rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  set G : Matrix q p ℝ := V * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ
  have hMG : M * G = U * Uᵀ := by
    rw [hS.mul_V_diag_U_transpose]
    have h1 : (fun i ↦ σ i * (σ i)⁻¹) = fun _ ↦ (1 : ℝ) := by
      funext i; exact mul_inv_cancel₀ (hS.sigma_pos i).ne'
    rw [h1, Matrix.diagonal_one, Matrix.mul_one]
  have hGM : G * M = V * Vᵀ := by
    rw [hS.V_diag_U_transpose_mul]
    have h1 : (fun i ↦ (σ i)⁻¹ * σ i) = fun _ ↦ (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hS.sigma_pos i).ne'
    rw [h1, Matrix.diagonal_one, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMG]
    calc U * Uᵀ * M = U * Uᵀ * (U * Matrix.diagonal σ * Vᵀ) := congrArg (_ * ·) hS.factorization
      _ = U * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal σ * Vᵀ := by rw [hS.U_orth, Matrix.mul_one]
      _ = M := hS.factorization.symm
  · rw [hGM]
    calc V * Vᵀ * G = V * (Vᵀ * V) * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ := by
          simp only [G, Matrix.mul_assoc]
      _ = G := by rw [hS.V_orth, Matrix.mul_one]
  · rw [hMG, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [hGM, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Thin-SVD formula for the left orthogonal projector `M * M.pinv = U * Uᵀ`. -/
theorem mul_pinv_eq : M * M.pinv = U * Uᵀ := by
  rw [hS.pinv_eq, hS.mul_V_diag_U_transpose]
  have h1 : (fun i ↦ σ i * (σ i)⁻¹) = fun _ ↦ (1 : ℝ) := by
    funext i; exact mul_inv_cancel₀ (hS.sigma_pos i).ne'
  rw [h1, Matrix.diagonal_one, Matrix.mul_one]

/-- Thin-SVD formula for the right orthogonal projector `M.pinv * M = V * Vᵀ`. -/
theorem pinv_mul_eq : M.pinv * M = V * Vᵀ := by
  rw [hS.pinv_eq, hS.V_diag_U_transpose_mul]
  have h1 : (fun i ↦ (σ i)⁻¹ * σ i) = fun _ ↦ (1 : ℝ) := by
    funext i; exact inv_mul_cancel₀ (hS.sigma_pos i).ne'
  rw [h1, Matrix.diagonal_one, Matrix.mul_one]

/-- Thin-SVD formula for `Mᵀ = V * diagonal σ * Uᵀ`. -/
theorem transpose_eq : Mᵀ = V * Matrix.diagonal σ * Uᵀ := by
  calc Mᵀ = (U * Matrix.diagonal σ * Vᵀ)ᵀ := congrArg Matrix.transpose hS.factorization
    _ = V * Matrix.diagonal σ * Uᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Thin-SVD formula for `Mᵀ * M = V * diagonal (fun i ↦ σ i ^ 2) * Vᵀ`. -/
theorem transpose_mul_self_eq : Mᵀ * M = V * Matrix.diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
  rw [hS.transpose_eq, hS.V_diag_U_transpose_mul]
  simp_rw [sq]

/-- Thin-SVD formula for `M * Mᵀ = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ`. -/
theorem self_mul_transpose_eq : M * Mᵀ = U * Matrix.diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by
  rw [hS.transpose_eq, hS.mul_V_diag_U_transpose]
  simp_rw [sq]

/-- Spectral norm of `U * diagonal d * Vᵀ` equals `‖d‖`. -/
theorem l2OpNorm_mul_diag_mul_transpose [DecidableEq q] (d : Fin M.rank → ℝ) :
    Matrix.l2OpNorm (U * Matrix.diagonal d * Vᵀ) = ‖d‖ := by
  rw [l2OpNorm_mul_transpose_of_transpose_mul_eq_one hS.V_orth,
    l2OpNorm_mul_of_transpose_mul_eq_one hS.U_orth, l2OpNorm_diagonal]

/-- Spectral norm of `U * diagonal d * Uᵀ` equals `‖d‖`. -/
theorem l2OpNorm_U_mul_diag_mul_U_transpose [DecidableEq p] (d : Fin M.rank → ℝ) :
    Matrix.l2OpNorm (U * Matrix.diagonal d * Uᵀ) = ‖d‖ := by
  rw [l2OpNorm_mul_transpose_of_transpose_mul_eq_one hS.U_orth,
    l2OpNorm_mul_of_transpose_mul_eq_one hS.U_orth, l2OpNorm_diagonal]

/-- Spectral norm of `V * diagonal d * Vᵀ` equals `‖d‖`. -/
theorem l2OpNorm_V_mul_diag_mul_V_transpose [DecidableEq q] (d : Fin M.rank → ℝ) :
    Matrix.l2OpNorm (V * Matrix.diagonal d * Vᵀ) = ‖d‖ := by
  rw [l2OpNorm_mul_transpose_of_transpose_mul_eq_one hS.V_orth,
    l2OpNorm_mul_of_transpose_mul_eq_one hS.V_orth, l2OpNorm_diagonal]

/-- For `0 < M.rank`, `Matrix.l2OpNorm M = σ ⟨0, hr⟩`. -/
theorem l2OpNorm_eq [DecidableEq q] (hr : 0 < M.rank) :
    Matrix.l2OpNorm M = σ ⟨0, hr⟩ := by
  have hfac := congrArg Matrix.l2OpNorm hS.factorization
  rw [hfac, hS.l2OpNorm_mul_diag_mul_transpose]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (hS.sigma_pos ⟨0, hr⟩).le).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hS.sigma_pos i).le]
    exact hS.sigma_antitone (Nat.zero_le _)
  · simpa only [Real.norm_of_nonneg (hS.sigma_pos ⟨0, hr⟩).le] using
      norm_le_pi_norm σ ⟨0, hr⟩

/-- For `0 < M.rank`, `Matrix.l2OpNorm M.pinv = (σ ⟨M.rank - 1, _⟩)⁻¹`. -/
theorem l2OpNorm_pinv_eq [DecidableEq p] (hr : 0 < M.rank) :
    Matrix.l2OpNorm M.pinv = (σ ⟨M.rank - 1, Nat.sub_lt hr Nat.one_pos⟩)⁻¹ := by
  rw [hS.pinv_eq, l2OpNorm_mul_transpose_of_transpose_mul_eq_one hS.U_orth,
    l2OpNorm_mul_of_transpose_mul_eq_one hS.V_orth, l2OpNorm_diagonal]
  let last : Fin M.rank := ⟨M.rank - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hlast_pos : 0 < (σ last)⁻¹ := inv_pos.mpr (hS.sigma_pos last)
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg hlast_pos.le).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hS.sigma_pos i).le)]
    exact inv_anti₀ (hS.sigma_pos last) (hS.sigma_antitone (Nat.le_sub_one_of_lt i.isLt))
  · simpa only [Real.norm_of_nonneg hlast_pos.le] using norm_le_pi_norm (fun i ↦ (σ i)⁻¹) last

/-- Squared Frobenius norm of `U * diagonal d * Vᵀ` equals `∑ i, d i ^ 2`. -/
theorem matrixFrobNorm_sq_mul_diag_mul_transpose (d : Fin M.rank → ℝ) :
    Matrix.matrixFrobNorm (U * Matrix.diagonal d * Vᵀ) ^ 2 = ∑ i : Fin M.rank, d i ^ 2 := by
  rw [matrixFrobNorm_mul_transpose_of_transpose_mul_eq_one hS.V_orth,
    matrixFrobNorm_mul_of_transpose_mul_eq_one hS.U_orth, matrixFrobNorm_sq_diagonal]

/-- Squared Frobenius norm of `V * diagonal d * Uᵀ` equals `∑ i, d i ^ 2`. -/
theorem matrixFrobNorm_sq_V_mul_diag_mul_U_transpose (d : Fin M.rank → ℝ) :
    Matrix.matrixFrobNorm (V * Matrix.diagonal d * Uᵀ) ^ 2 = ∑ i : Fin M.rank, d i ^ 2 := by
  rw [matrixFrobNorm_mul_transpose_of_transpose_mul_eq_one hS.U_orth,
    matrixFrobNorm_mul_of_transpose_mul_eq_one hS.V_orth, matrixFrobNorm_sq_diagonal]

/-- Squared Frobenius norm of `M` equals `∑ i, σ i ^ 2`. -/
theorem matrixFrobNorm_sq_eq : Matrix.matrixFrobNorm M ^ 2 = ∑ i : Fin M.rank, σ i ^ 2 :=
  (congrArg (fun X ↦ Matrix.matrixFrobNorm X ^ 2) hS.factorization).trans
    (hS.matrixFrobNorm_sq_mul_diag_mul_transpose σ)

/-- Squared Frobenius norm of `M.pinv` equals `∑ i, (σ i)⁻¹ ^ 2`. -/
theorem matrixFrobNorm_pinv_sq_eq :
    Matrix.matrixFrobNorm M.pinv ^ 2 = ∑ i : Fin M.rank, (σ i)⁻¹ ^ 2 := by
  rw [hS.pinv_eq]
  exact hS.matrixFrobNorm_sq_V_mul_diag_mul_U_transpose (fun i ↦ (σ i)⁻¹)

end IsThinSVD

end ThinSVD

end Papers.arxiv_2607_29270
