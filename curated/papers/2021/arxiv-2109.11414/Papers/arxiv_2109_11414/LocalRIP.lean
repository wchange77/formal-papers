module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengying Zhu, Jinchi Chen, Weiguo Gao,
   "Blind super-resolution of point sources via fast iterative hard thresholding",
   arXiv:2109.11414 (v3), https://arxiv.org/abs/2109.11414. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11414.HankelLift
public import Papers.arxiv_2109_11414.MatrixBernstein

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Realify

/-!
# Tangent-Space Local Restricted Isometry Concentration Bound

This module formalizes the tangent-space local restricted isometry concentration inequality
(`local_rip_prob_bound`) for blind super-resolution via vectorized Hankel lift in
`arXiv:2109.11414v3`, bounding the Frobenius operator norm of
$\mathcal{P}_T \mathcal{G}(\mathcal{I} - \mathcal{A}^*\mathcal{A})\mathcal{G}^*\mathcal{P}_T$
on the rank-`r` tangent space at $\mathcal{H}(\mathbf{X}^\natural)$ via the complex Hermitian
Matrix Bernstein inequality.

## Main declarations

- `Papers.arxiv_2109_11414.local_rip_prob_bound`

## Source correspondence

- `main.tex` (`arXiv:2109.11414v3`):
  - Section 5, Lemma 5.1 (Eq. (5.1)): `local_rip_prob_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_11414

/-! ### 3. Local Restricted Isometry Property on the Low-Rank Tangent Space -/

section LocalRIP

private lemma continuous_matrix_entry {m n R : Type*} [TopologicalSpace R] (i : m) (j : n) :
    Continuous (fun A : Matrix m n R ↦ A i j) :=
  (continuous_apply j).comp (continuous_apply i : Continuous (fun A : m → n → R ↦ A i))

/-- Matrix with `v` in column `j` and zeros elsewhere. -/
@[expose, nolint defsWithUnderscore]
def colMatrix {s n : ℕ} (j : Fin n) (v : Fin s → ℂ) : Matrix (Fin s) (Fin n) ℂ :=
  fun ℓ i ↦ if i = j then v ℓ else 0

/-- Entrywise evaluation of `colMatrix`. -/
@[simp]
lemma colMatrix_apply {s n : ℕ} (j : Fin n) (v : Fin s → ℂ) (ℓ : Fin s) (i : Fin n) :
    colMatrix j v ℓ i = if i = j then v ℓ else 0 := rfl

/-- Additivity of `colMatrix` in its column vector argument. -/
lemma colMatrix_add {s n : ℕ} (j : Fin n) (u v : Fin s → ℂ) :
    colMatrix j (u + v) = colMatrix j u + colMatrix j v := by
  ext ℓ i; simp only [colMatrix_apply, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp

/-- Scalar homogeneity of `colMatrix` in its column vector argument. -/
lemma colMatrix_smul {s n : ℕ} (j : Fin n) (c : ℂ) (v : Fin s → ℂ) :
    colMatrix j (c • v) = c • colMatrix j v := by
  ext ℓ i; simp only [colMatrix_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma sum_colMatrix {s n : ℕ} (X : Matrix (Fin s) (Fin n) ℂ) :
    ∑ j : Fin n, colMatrix j (fun ℓ ↦ X ℓ j) = X := by
  ext ℓ i; simp [Matrix.sum_apply, colMatrix_apply]

/-- Columnwise decomposition `Y - 𝒜^*(𝒜(Y)) = ∑ j, colMatrix j ((1 - b_j b_jᴴ) y_j)`. -/
lemma sub_sensingAdjoint_sensingOp_eq_sum_colMatrix {s n : ℕ}
    (b : Fin n → EuclideanSpace ℂ (Fin s)) (Y : Matrix (Fin s) (Fin n) ℂ) :
    Y - sensingAdjoint b (sensingOp b Y) =
      ∑ j : Fin n, colMatrix j ((1 - Matrix.vecMulVec (b j).ofLp (star (b j).ofLp)) *ᵥ
        (fun ℓ ↦ Y ℓ j)) := by
  conv_lhs => arg 1; rw [← sum_colMatrix Y]
  have hsensing :
      sensingAdjoint b (sensingOp b Y) =
        ∑ j : Fin n, colMatrix j (Matrix.vecMulVec (b j).ofLp (star (b j).ofLp) *ᵥ
          (fun ℓ ↦ Y ℓ j)) := by
    ext ℓ i
    simp only [sensingAdjoint_apply, sensingOp_apply, Matrix.sum_apply, colMatrix_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    ring
  rw [hsensing, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext ℓ i
  simp only [Matrix.sub_apply, colMatrix_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  split_ifs <;> simp

private def tangentColMap (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (j : Fin n)
    (H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) : Fin s → ℂ :=
  fun ℓ ↦ hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H) ℓ j

private def tangentColAdj (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (j : Fin n) (v : Fin s → ℂ) :
    Matrix (Fin (s * n₁)) (Fin n₂) ℂ :=
  Matrix.lowRankTangentProj Z_true (hankelNormLift s n n₁ n₂ hn (colMatrix j v))

private lemma tangentColMap_add {s n n₁ n₂ : ℕ} {hn : n₁ + n₂ = n + 1}
    {Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ} (j : Fin n)
    (A B : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    tangentColMap s n n₁ n₂ hn Z_true j (A + B) =
      tangentColMap s n n₁ n₂ hn Z_true j A + tangentColMap s n n₁ n₂ hn Z_true j B := by
  ext ℓ
  rw [tangentColMap, Matrix.lowRankTangentProj_add, hankelNormAdjoint_add]
  rfl

private lemma tangentColMap_smul {s n n₁ n₂ : ℕ} {hn : n₁ + n₂ = n + 1}
    {Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ} (j : Fin n) (c : ℂ)
    (A : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    tangentColMap s n n₁ n₂ hn Z_true j (c • A) =
      c • tangentColMap s n n₁ n₂ hn Z_true j A := by
  ext ℓ
  rw [tangentColMap, Matrix.lowRankTangentProj_smul, hankelNormAdjoint_smul]
  rfl

private lemma tangentColAdj_add {s n n₁ n₂ : ℕ} {hn : n₁ + n₂ = n + 1}
    {Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ} (j : Fin n) (u v : Fin s → ℂ) :
    tangentColAdj s n n₁ n₂ hn Z_true j (u + v) =
      tangentColAdj s n n₁ n₂ hn Z_true j u + tangentColAdj s n n₁ n₂ hn Z_true j v := by
  simp [tangentColAdj, colMatrix_add, hankelNormLift_add, Matrix.lowRankTangentProj_add]

private lemma tangentColAdj_smul {s n n₁ n₂ : ℕ} {hn : n₁ + n₂ = n + 1}
    {Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ} (j : Fin n) (c : ℂ) (v : Fin s → ℂ) :
    tangentColAdj s n n₁ n₂ hn Z_true j (c • v) =
      c • tangentColAdj s n n₁ n₂ hn Z_true j v := by
  simp [tangentColAdj, colMatrix_smul, hankelNormLift_smul, Matrix.lowRankTangentProj_smul]

private lemma trace_conjTranspose_tangentColAdj_mul {s n n₁ n₂ : ℕ} {hn : n₁ + n₂ = n + 1}
    {Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ} (j : Fin n) (v : Fin s → ℂ)
    (H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    ((tangentColAdj s n n₁ n₂ hn Z_true j v)ᴴ * H).trace =
      ∑ ℓ : Fin s, star (v ℓ) * tangentColMap s n n₁ n₂ hn Z_true j H ℓ := by
  rw [tangentColAdj, Matrix.trace_conjTranspose_lowRankTangentProj_mul,
    trace_conjTranspose_hankelNormLift_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    colMatrix_apply, tangentColMap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma trace_conjTranspose_mul_tangentColAdj {s n n₁ n₂ : ℕ} {hn : n₁ + n₂ = n + 1}
    {Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ} (j : Fin n)
    (H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (v : Fin s → ℂ) :
    (Hᴴ * tangentColAdj s n n₁ n₂ hn Z_true j v).trace =
      ∑ ℓ : Fin s, star (tangentColMap s n n₁ n₂ hn Z_true j H ℓ) * v ℓ := by
  have hstar :
      (Hᴴ * tangentColAdj s n n₁ n₂ hn Z_true j v).trace =
        star (((tangentColAdj s n n₁ n₂ hn Z_true j v)ᴴ * H).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [hstar, trace_conjTranspose_tangentColAdj_mul, star_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ by simp [mul_comm]

private lemma sum_sq_norm_tangentColMap_le {s n n₁ n₂ r : ℕ} {hn : n₁ + n₂ = n + 1}
    {X_true : Matrix (Fin s) (Fin n) ℂ} {μ₁ : ℝ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (j : Fin n) (H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    ∑ ℓ : Fin s,
      ‖tangentColMap s n n₁ n₂ hn (hankelLift s n n₁ n₂ hn X_true) j H ℓ‖ ^ 2 ≤
      (2 * μ₁ * (r : ℝ) / (n : ℝ)) * Matrix.matrixFrobNorm H ^ 2 := by
  set Z_true := hankelLift s n n₁ n₂ hn X_true
  rcases hinc with ⟨hμ₁, U, V, σ, hSVD, hU_inc, hV_inc⟩
  set P := Matrix.lowRankTangentProj Z_true H
  let A : Matrix (Fin r) (Fin n₂) ℂ := Uᴴ * H
  let Bmat : Matrix (Fin (s * n₁)) (Fin r) ℂ := (1 - U * Uᴴ) * H * V
  have hP_eq : P = U * A + Bmat * Vᴴ := by
    dsimp only [P]
    rw [Matrix.lowRankTangentProj_eq_add_one_sub_colProj,
      colProj_eq_mul_conjTranspose_of_isCompactSVD hSVD,
      rowProj_eq_mul_conjTranspose_of_isCompactSVD hSVD]
    simp only [A, Bmat, Matrix.mul_assoc]
  have hUA_frob : Matrix.matrixFrobNorm (U * A) ^ 2 = Matrix.matrixFrobNorm A ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
      Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_mul]
    have hmul : (Aᴴ * Uᴴ) * (U * A) = Aᴴ * A := by
      calc (Aᴴ * Uᴴ) * (U * A) = Aᴴ * ((Uᴴ * U) * A) := by simp only [Matrix.mul_assoc]
        _ = Aᴴ * A := by rw [hSVD.1, Matrix.one_mul]
    rw [hmul]
  have hBV_frob : Matrix.matrixFrobNorm (Bmat * Vᴴ) ^ 2 = Matrix.matrixFrobNorm Bmat ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
      Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have htr : ((V * Bmatᴴ) * (Bmat * Vᴴ)).trace = (Bmatᴴ * Bmat).trace := by
      calc ((V * Bmatᴴ) * (Bmat * Vᴴ)).trace
          = (V * (Bmatᴴ * Bmat * Vᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Bmatᴴ * Bmat * Vᴴ) * V).trace := Matrix.trace_mul_comm _ _
        _ = (Bmatᴴ * Bmat * (Vᴴ * V)).trace := by simp only [Matrix.mul_assoc]
        _ = (Bmatᴴ * Bmat).trace := by rw [hSVD.2.1, Matrix.mul_one]
    rw [htr]
  have horth1 : ((U * A)ᴴ * (Bmat * Vᴴ)).trace = 0 := by
    have hzero : Uᴴ * (1 - U * Uᴴ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hSVD.1, Matrix.one_mul, sub_self]
    have hprod : (U * A)ᴴ * (Bmat * Vᴴ) = 0 := by
      calc (U * A)ᴴ * (Bmat * Vᴴ)
          = Aᴴ * ((Uᴴ * (1 - U * Uᴴ)) * (H * V * Vᴴ)) := by
            simp only [Matrix.conjTranspose_mul, Bmat, Matrix.mul_assoc]
        _ = 0 := by rw [hzero, Matrix.zero_mul, Matrix.mul_zero]
    rw [hprod, Matrix.trace_zero]
  have horth2 : ((Bmat * Vᴴ)ᴴ * (U * A)).trace = 0 := by
    have hstar := congrArg star horth1
    simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, star_zero] using hstar
  have hAB_le_H :
      Matrix.matrixFrobNorm A ^ 2 + Matrix.matrixFrobNorm Bmat ^ 2 ≤
        Matrix.matrixFrobNorm H ^ 2 := by
    have hpyth : Matrix.matrixFrobNorm P ^ 2 =
        Matrix.matrixFrobNorm A ^ 2 + Matrix.matrixFrobNorm Bmat ^ 2 := by
      rw [hP_eq, Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_add,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add, horth1, horth2, add_zero, zero_add]
      simp only [RCLike.re_to_complex, Complex.add_re]
      rw [← RCLike.re_to_complex, ← RCLike.re_to_complex,
        ← Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
        ← Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, hUA_frob, hBV_frob]
    rw [← hpyth]
    exact pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
      (Matrix.matrixFrobNorm_lowRankTangentProj_le Z_true H) 2
  rcases eq_or_ne (hankelWeight n n₁ n₂ j) 0 with hw0 | hwne
  · have hzero : ∀ ℓ : Fin s, tangentColMap s n n₁ n₂ hn Z_true j H ℓ = 0 := fun ℓ ↦ by
      simp [tangentColMap, hankelNormAdjoint_apply, hw0]
    rw [Finset.sum_eq_zero (fun ℓ _ ↦ by simp [hzero ℓ])]
    exact mul_nonneg (by positivity) (sq_nonneg (Matrix.matrixFrobNorm H))
  · let Wj : Finset (Fin n₁ × Fin n₂) :=
      Finset.univ.filter (fun p : Fin n₁ × Fin n₂ ↦ p.1.1 + p.2.1 = j.1)
    have hw_eq : hankelWeight n n₁ n₂ j = Wj.card := rfl
    have hw_pos : (0 : ℝ) < (Wj.card : ℝ) := by
      rw [← hw_eq]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hwne)
    have hcol_bound :
        ∑ ℓ : Fin s, ‖tangentColMap s n n₁ n₂ hn Z_true j H ℓ‖ ^ 2 ≤
          ∑ p ∈ Wj, ∑ ℓ : Fin s, ‖blockRow P p.1 ℓ p.2‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      simp only [tangentColMap, hankelNormAdjoint_apply, hankelAdjoint_apply]
      change ‖((Real.sqrt (hankelWeight n n₁ n₂ j : ℝ))⁻¹ : ℂ) *
        ∑ p ∈ Wj, blockRow P p.1 ℓ p.2‖ ^ 2 ≤ ∑ p ∈ Wj, ‖blockRow P p.1 ℓ p.2‖ ^ 2
      rw [hw_eq]
      simp only [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      have hcs :
          ‖∑ p ∈ Wj, blockRow P p.1 ℓ p.2‖ ^ 2 ≤
            (Wj.card : ℝ) * ∑ p ∈ Wj, ‖blockRow P p.1 ℓ p.2‖ ^ 2 := by
        calc ‖∑ p ∈ Wj, blockRow P p.1 ℓ p.2‖ ^ 2
            ≤ (∑ p ∈ Wj, 1 * ‖blockRow P p.1 ℓ p.2‖) ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              simpa only [one_mul] using norm_sum_le Wj (fun p ↦ blockRow P p.1 ℓ p.2)
          _ ≤ (∑ _p ∈ Wj, (1 : ℝ) ^ 2) * ∑ p ∈ Wj, ‖blockRow P p.1 ℓ p.2‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq Wj _ _
          _ = (Wj.card : ℝ) * ∑ p ∈ Wj, ‖blockRow P p.1 ℓ p.2‖ ^ 2 := by simp
      calc ((Wj.card : ℝ))⁻¹ * ‖∑ p ∈ Wj, blockRow P p.1 ℓ p.2‖ ^ 2
          ≤ ((Wj.card : ℝ))⁻¹ * ((Wj.card : ℝ) * ∑ p ∈ Wj, ‖blockRow P p.1 ℓ p.2‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hw_pos.le)
        _ = ∑ p ∈ Wj, ‖blockRow P p.1 ℓ p.2‖ ^ 2 := inv_mul_cancel_left₀ hw_pos.ne' _
    have hblock_bound : ∀ p ∈ Wj,
        ∑ ℓ : Fin s, ‖blockRow P p.1 ℓ p.2‖ ^ 2 ≤
          2 * (μ₁ * (r : ℝ) / (n : ℝ)) * (∑ k : Fin r, ‖A k p.2‖ ^ 2) +
            2 * Matrix.matrixFrobNorm (blockRow Bmat p.1) ^ 2 * (μ₁ * (r : ℝ) / (n : ℝ)) := by
      intro p _
      have hsplit : ∀ ℓ : Fin s,
          ‖blockRow P p.1 ℓ p.2‖ ^ 2 ≤
            2 * ‖blockRow (U * A) p.1 ℓ p.2‖ ^ 2 +
              2 * ‖blockRow (Bmat * Vᴴ) p.1 ℓ p.2‖ ^ 2 := by
        intro ℓ
        have heq : blockRow P p.1 ℓ p.2 =
            blockRow (U * A) p.1 ℓ p.2 + blockRow (Bmat * Vᴴ) p.1 ℓ p.2 := by
          rw [hP_eq, blockRow_add, Matrix.add_apply]
        rw [heq]
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (blockRow (U * A) p.1 ℓ p.2) (blockRow (Bmat * Vᴴ) p.1 ℓ p.2)) 2
        nlinarith [sq_nonneg (‖blockRow (U * A) p.1 ℓ p.2‖ - ‖blockRow (Bmat * Vᴴ) p.1 ℓ p.2‖)]
      have hUA_sum :
          ∑ ℓ : Fin s, ‖blockRow (U * A) p.1 ℓ p.2‖ ^ 2 ≤
            (μ₁ * (r : ℝ) / (n : ℝ)) * ∑ k : Fin r, ‖A k p.2‖ ^ 2 := by
        have hterm : ∀ ℓ : Fin s,
            ‖blockRow (U * A) p.1 ℓ p.2‖ ^ 2 ≤
              (∑ k : Fin r, ‖blockRow U p.1 ℓ k‖ ^ 2) * (∑ k : Fin r, ‖A k p.2‖ ^ 2) := by
          intro ℓ
          simp only [blockRow_apply, Matrix.mul_apply]
          calc ‖∑ k : Fin r, U (hankelRowEquiv s n₁ (p.1, ℓ)) k * A k p.2‖ ^ 2
              ≤ (∑ k : Fin r, ‖U (hankelRowEquiv s n₁ (p.1, ℓ)) k‖ * ‖A k p.2‖) ^ 2 := by
                refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
                calc ‖∑ k : Fin r, U (hankelRowEquiv s n₁ (p.1, ℓ)) k * A k p.2‖
                    ≤ ∑ k : Fin r, ‖U (hankelRowEquiv s n₁ (p.1, ℓ)) k * A k p.2‖ :=
                      norm_sum_le _ _
                  _ = ∑ k : Fin r, ‖U (hankelRowEquiv s n₁ (p.1, ℓ)) k‖ * ‖A k p.2‖ :=
                      Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
            _ ≤ (∑ k : Fin r, ‖U (hankelRowEquiv s n₁ (p.1, ℓ)) k‖ ^ 2) *
                  (∑ k : Fin r, ‖A k p.2‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        calc ∑ ℓ : Fin s, ‖blockRow (U * A) p.1 ℓ p.2‖ ^ 2
            ≤ ∑ ℓ : Fin s, (∑ k : Fin r, ‖blockRow U p.1 ℓ k‖ ^ 2) *
                (∑ k : Fin r, ‖A k p.2‖ ^ 2) := Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
          _ = Matrix.matrixFrobNorm (blockRow U p.1) ^ 2 * ∑ k : Fin r, ‖A k p.2‖ ^ 2 := by
              rw [← Finset.sum_mul, Matrix.matrixFrobNorm_sq]
          _ ≤ (μ₁ * (r : ℝ) / (n : ℝ)) * ∑ k : Fin r, ‖A k p.2‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hU_inc p.1) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hBV_sum :
          ∑ ℓ : Fin s, ‖blockRow (Bmat * Vᴴ) p.1 ℓ p.2‖ ^ 2 ≤
            Matrix.matrixFrobNorm (blockRow Bmat p.1) ^ 2 * (μ₁ * (r : ℝ) / (n : ℝ)) := by
        have hterm : ∀ ℓ : Fin s,
            ‖blockRow (Bmat * Vᴴ) p.1 ℓ p.2‖ ^ 2 ≤
              (∑ k : Fin r, ‖blockRow Bmat p.1 ℓ k‖ ^ 2) * (∑ k : Fin r, ‖V p.2 k‖ ^ 2) := by
          intro ℓ
          simp only [blockRow_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          calc ‖∑ k : Fin r, Bmat (hankelRowEquiv s n₁ (p.1, ℓ)) k * star (V p.2 k)‖ ^ 2
              ≤ (∑ k : Fin r, ‖Bmat (hankelRowEquiv s n₁ (p.1, ℓ)) k‖ * ‖V p.2 k‖) ^ 2 := by
                refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
                calc ‖∑ k : Fin r, Bmat (hankelRowEquiv s n₁ (p.1, ℓ)) k * star (V p.2 k)‖
                    ≤ ∑ k : Fin r, ‖Bmat (hankelRowEquiv s n₁ (p.1, ℓ)) k * star (V p.2 k)‖ :=
                      norm_sum_le _ _
                  _ = ∑ k : Fin r, ‖Bmat (hankelRowEquiv s n₁ (p.1, ℓ)) k‖ * ‖V p.2 k‖ :=
                      Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_star]
            _ ≤ (∑ k : Fin r, ‖Bmat (hankelRowEquiv s n₁ (p.1, ℓ)) k‖ ^ 2) *
                  (∑ k : Fin r, ‖V p.2 k‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        calc ∑ ℓ : Fin s, ‖blockRow (Bmat * Vᴴ) p.1 ℓ p.2‖ ^ 2
            ≤ ∑ ℓ : Fin s, (∑ k : Fin r, ‖blockRow Bmat p.1 ℓ k‖ ^ 2) *
                (∑ k : Fin r, ‖V p.2 k‖ ^ 2) := Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
          _ = Matrix.matrixFrobNorm (blockRow Bmat p.1) ^ 2 * ∑ k : Fin r, ‖V p.2 k‖ ^ 2 := by
              rw [← Finset.sum_mul, Matrix.matrixFrobNorm_sq]
          _ ≤ Matrix.matrixFrobNorm (blockRow Bmat p.1) ^ 2 * (μ₁ * (r : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (hV_inc p.2) (sq_nonneg _)
      calc ∑ ℓ : Fin s, ‖blockRow P p.1 ℓ p.2‖ ^ 2
          ≤ ∑ ℓ : Fin s, (2 * ‖blockRow (U * A) p.1 ℓ p.2‖ ^ 2 +
              2 * ‖blockRow (Bmat * Vᴴ) p.1 ℓ p.2‖ ^ 2) := Finset.sum_le_sum fun ℓ _ ↦ hsplit ℓ
        _ = 2 * (∑ ℓ : Fin s, ‖blockRow (U * A) p.1 ℓ p.2‖ ^ 2) +
              2 * (∑ ℓ : Fin s, ‖blockRow (Bmat * Vᴴ) p.1 ℓ p.2‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * ((μ₁ * (r : ℝ) / (n : ℝ)) * ∑ k : Fin r, ‖A k p.2‖ ^ 2) +
              2 * (Matrix.matrixFrobNorm (blockRow Bmat p.1) ^ 2 * (μ₁ * (r : ℝ) / (n : ℝ))) :=
            add_le_add (mul_le_mul_of_nonneg_left hUA_sum zero_le_two)
              (mul_le_mul_of_nonneg_left hBV_sum zero_le_two)
        _ = 2 * (μ₁ * (r : ℝ) / (n : ℝ)) * (∑ k : Fin r, ‖A k p.2‖ ^ 2) +
              2 * Matrix.matrixFrobNorm (blockRow Bmat p.1) ^ 2 *
                (μ₁ * (r : ℝ) / (n : ℝ)) := by ring
    have hinj_snd : Set.InjOn Prod.snd (Wj : Set (Fin n₁ × Fin n₂)) := by
      intro p hp q hq h2
      have hp' : p.1.1 + p.2.1 = j.1 := (Finset.mem_filter.mp hp).2
      have hq' : q.1.1 + q.2.1 = j.1 := (Finset.mem_filter.mp hq).2
      have h2' : p.2.1 = q.2.1 := congrArg Fin.val h2
      exact Prod.ext (Fin.ext (by omega)) h2
    have hinj_fst : Set.InjOn Prod.fst (Wj : Set (Fin n₁ × Fin n₂)) := by
      intro p hp q hq h1
      have hp' : p.1.1 + p.2.1 = j.1 := (Finset.mem_filter.mp hp).2
      have hq' : q.1.1 + q.2.1 = j.1 := (Finset.mem_filter.mp hq).2
      have h1' : p.1.1 = q.1.1 := congrArg Fin.val h1
      exact Prod.ext h1 (Fin.ext (by omega))
    have hsum_A : ∑ p ∈ Wj, ∑ k : Fin r, ‖A k p.2‖ ^ 2 ≤ Matrix.matrixFrobNorm A ^ 2 := by
      rw [← Finset.sum_image (f := fun q : Fin n₂ ↦ ∑ k : Fin r, ‖A k q‖ ^ 2) hinj_snd]
      calc ∑ p₂ ∈ Wj.image Prod.snd, ∑ k : Fin r, ‖A k p₂‖ ^ 2
          ≤ ∑ p₂ : Fin n₂, ∑ k : Fin r, ‖A k p₂‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        _ = Matrix.matrixFrobNorm A ^ 2 := by rw [Matrix.matrixFrobNorm_sq, Finset.sum_comm]
    have hsum_B :
        ∑ p ∈ Wj, Matrix.matrixFrobNorm (blockRow Bmat p.1) ^ 2 ≤
          Matrix.matrixFrobNorm Bmat ^ 2 := by
      rw [← Finset.sum_image (f := fun i : Fin n₁ ↦ Matrix.matrixFrobNorm (blockRow Bmat i) ^ 2)
        hinj_fst]
      calc ∑ p₁ ∈ Wj.image Prod.fst, Matrix.matrixFrobNorm (blockRow Bmat p₁) ^ 2
          ≤ ∑ p₁ : Fin n₁, Matrix.matrixFrobNorm (blockRow Bmat p₁) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = Matrix.matrixFrobNorm Bmat ^ 2 := by
            rw [Matrix.matrixFrobNorm_sq,
              ← (hankelRowEquiv s n₁).sum_comp (fun idx ↦ ∑ k : Fin r, ‖Bmat idx k‖ ^ 2),
              Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
            rw [Matrix.matrixFrobNorm_sq]
            simp [blockRow_apply]
    have hc_nonneg : 0 ≤ 2 * (μ₁ * (r : ℝ) / (n : ℝ)) := by positivity
    calc ∑ ℓ : Fin s, ‖tangentColMap s n n₁ n₂ hn Z_true j H ℓ‖ ^ 2
        ≤ ∑ p ∈ Wj, ∑ ℓ : Fin s, ‖blockRow P p.1 ℓ p.2‖ ^ 2 := hcol_bound
      _ ≤ ∑ p ∈ Wj, (2 * (μ₁ * (r : ℝ) / (n : ℝ)) * (∑ k : Fin r, ‖A k p.2‖ ^ 2) +
            2 * Matrix.matrixFrobNorm (blockRow Bmat p.1) ^ 2 * (μ₁ * (r : ℝ) / (n : ℝ))) :=
          Finset.sum_le_sum hblock_bound
      _ = 2 * (μ₁ * (r : ℝ) / (n : ℝ)) * (∑ p ∈ Wj, ∑ k : Fin r, ‖A k p.2‖ ^ 2) +
            2 * (μ₁ * (r : ℝ) / (n : ℝ)) *
              (∑ p ∈ Wj, Matrix.matrixFrobNorm (blockRow Bmat p.1) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ 2 * (μ₁ * (r : ℝ) / (n : ℝ)) * Matrix.matrixFrobNorm A ^ 2 +
            2 * (μ₁ * (r : ℝ) / (n : ℝ)) * Matrix.matrixFrobNorm Bmat ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_A hc_nonneg)
            (mul_le_mul_of_nonneg_left hsum_B hc_nonneg)
      _ = 2 * (μ₁ * (r : ℝ) / (n : ℝ)) *
            (Matrix.matrixFrobNorm A ^ 2 + Matrix.matrixFrobNorm Bmat ^ 2) := by ring
      _ ≤ 2 * (μ₁ * (r : ℝ) / (n : ℝ)) * Matrix.matrixFrobNorm H ^ 2 :=
          mul_le_mul_of_nonneg_left hAB_le_H hc_nonneg
      _ = (2 * μ₁ * (r : ℝ) / (n : ℝ)) * Matrix.matrixFrobNorm H ^ 2 := by ring

private lemma frobNorm_sq_tangentColAdj_le {s n n₁ n₂ r : ℕ} {hn : n₁ + n₂ = n + 1}
    {X_true : Matrix (Fin s) (Fin n) ℂ} {μ₁ : ℝ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (j : Fin n) (v : Fin s → ℂ) :
    Matrix.matrixFrobNorm (tangentColAdj s n n₁ n₂ hn (hankelLift s n n₁ n₂ hn X_true) j v) ^ 2 ≤
      (2 * μ₁ * (r : ℝ) / (n : ℝ)) * ∑ ℓ : Fin s, ‖v ℓ‖ ^ 2 := by
  set Z_true := hankelLift s n n₁ n₂ hn X_true
  set W := tangentColAdj s n n₁ n₂ hn Z_true j v
  by_cases hW : Matrix.matrixFrobNorm W = 0
  · rw [hW, zero_pow two_ne_zero]
    have hμ₁ : 0 < μ₁ := hinc.1
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hW_pos : 0 < Matrix.matrixFrobNorm W :=
      lt_of_le_of_ne (Matrix.matrixFrobNorm_nonneg W) (Ne.symm hW)
    have htr : Matrix.matrixFrobNorm W ^ 2 =
        (∑ ℓ : Fin s, star (v ℓ) * tangentColMap s n n₁ n₂ hn Z_true j W ℓ).re := by
      rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
        trace_conjTranspose_tangentColAdj_mul]
      simp only [RCLike.re_to_complex]
    have hcs :
        Matrix.matrixFrobNorm W ^ 4 ≤
          (∑ ℓ : Fin s, ‖v ℓ‖ ^ 2) *
            ((2 * μ₁ * (r : ℝ) / (n : ℝ)) * Matrix.matrixFrobNorm W ^ 2) := by
      have hre_le :
          (∑ ℓ : Fin s, star (v ℓ) * tangentColMap s n n₁ n₂ hn Z_true j W ℓ).re ≤
            ‖∑ ℓ : Fin s, star (v ℓ) * tangentColMap s n n₁ n₂ hn Z_true j W ℓ‖ :=
        Complex.re_le_norm _
      calc Matrix.matrixFrobNorm W ^ 4
          = (Matrix.matrixFrobNorm W ^ 2) ^ 2 := by ring
        _ ≤ ‖∑ ℓ : Fin s, star (v ℓ) * tangentColMap s n n₁ n₂ hn Z_true j W ℓ‖ ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) (htr.trans_le hre_le) 2
        _ ≤ (∑ ℓ : Fin s, ‖v ℓ‖ ^ 2) *
              (∑ ℓ : Fin s, ‖tangentColMap s n n₁ n₂ hn Z_true j W ℓ‖ ^ 2) :=
            cauchy_schwarz_finset_sum_sq _ _ _
        _ ≤ (∑ ℓ : Fin s, ‖v ℓ‖ ^ 2) *
              ((2 * μ₁ * (r : ℝ) / (n : ℝ)) * Matrix.matrixFrobNorm W ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_sq_norm_tangentColMap_le hinc j W)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h4 :
        Matrix.matrixFrobNorm W ^ 2 * Matrix.matrixFrobNorm W ^ 2 ≤
          ((2 * μ₁ * (r : ℝ) / (n : ℝ)) * ∑ ℓ : Fin s, ‖v ℓ‖ ^ 2) *
            Matrix.matrixFrobNorm W ^ 2 := by
      linarith [show Matrix.matrixFrobNorm W ^ 4 =
        Matrix.matrixFrobNorm W ^ 2 * Matrix.matrixFrobNorm W ^ 2 by ring]
    exact le_of_mul_le_mul_right h4 (sq_pos_of_pos hW_pos)

private lemma sum_j_sum_sq_norm_tangentColMap_le {s n n₁ n₂ : ℕ} {hn : n₁ + n₂ = n + 1}
    (Z_true H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    ∑ j : Fin n, ∑ ℓ : Fin s, ‖tangentColMap s n n₁ n₂ hn Z_true j H ℓ‖ ^ 2 ≤
      Matrix.matrixFrobNorm H ^ 2 := by
  have heq :
      ∑ j : Fin n, ∑ ℓ : Fin s, ‖tangentColMap s n n₁ n₂ hn Z_true j H ℓ‖ ^ 2 =
        Matrix.matrixFrobNorm
          (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H)) ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq, Finset.sum_comm]
    rfl
  rw [heq]
  calc Matrix.matrixFrobNorm
          (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H)) ^ 2
      ≤ Matrix.matrixFrobNorm (Matrix.lowRankTangentProj Z_true H) ^ 2 :=
        pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
          (matrixFrobNorm_hankelNormAdjoint_le s n n₁ n₂ hn _) 2
    _ ≤ Matrix.matrixFrobNorm H ^ 2 :=
        pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _)
          (Matrix.matrixFrobNorm_lowRankTangentProj_le Z_true H) 2

private def opMat {m n : Type*} [DecidableEq m] [DecidableEq n]
    (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) : Matrix (m × n) (m × n) ℂ :=
  fun p q ↦ T (Matrix.single q.1 q.2 1) p.1 p.2

private lemma opMat_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) (H : Matrix m n ℂ) (p : m × n) :
    (opMat T *ᵥ (fun q : m × n ↦ H q.1 q.2)) p = T H p.1 p.2 := by
  have hH : H = ∑ q : m × n, H q.1 q.2 • Matrix.single q.1 q.2 1 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hy; simp [hy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  conv_rhs => rw [hH]
  simp only [opMat, Matrix.mulVec, dotProduct, map_sum, LinearMap.map_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_comm]

private lemma opMat_add {m n : Type*} [DecidableEq m] [DecidableEq n]
    (S T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) :
    opMat (S + T) = opMat S + opMat T := by
  ext p q; simp [opMat]

private lemma opMat_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (S T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) :
    opMat (S ∘ₗ T) = opMat S * opMat T := by
  ext p q
  simp only [opMat, LinearMap.comp_apply, Matrix.mul_apply]
  have h := opMat_mulVec S (T (Matrix.single q.1 q.2 1)) p
  simpa only [opMat, Matrix.mulVec, dotProduct, mul_comm] using h.symm

private lemma opMat_isHermitian {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ)
    (hsymm : ∀ A B : Matrix m n ℂ, ((T A)ᴴ * B).trace = (Aᴴ * T B).trace) :
    (opMat T).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, opMat]
  have hsingle : ∀ a b : m × n,
      T (Matrix.single b.1 b.2 1) a.1 a.2 =
        ((Matrix.single a.1 a.2 (1 : ℂ))ᴴ * T (Matrix.single b.1 b.2 1)).trace := by
    intro a b
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single a.2]
    · rw [Finset.sum_eq_single a.1]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [Ne.symm hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsingle p q, hsingle q p, ← hsymm, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

private lemma star_dotProduct_opMat_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) (z : m × n → ℂ) :
    star z ⬝ᵥ opMat T *ᵥ z =
      ((Matrix.of fun i j ↦ z (i, j))ᴴ * T (Matrix.of fun i j ↦ z (i, j))).trace := by
  let H : Matrix m n ℂ := Matrix.of fun i j ↦ z (i, j)
  have hmul : opMat T *ᵥ z = fun p : m × n ↦ T H p.1 p.2 := by
    ext p; exact opMat_mulVec T H p
  rw [hmul]
  change ∑ p : m × n, star (z p) * T H p.1 p.2 = (Hᴴ * T H).trace
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type (fun p : m × n ↦ star (z p) * T H p.1 p.2), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [H, Matrix.conjTranspose_apply]

private lemma star_dotProduct_opMat_mul_conjTranspose_self {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ)
    (hsymm : ∀ A B : Matrix m n ℂ, ((T A)ᴴ * B).trace = (Aᴴ * T B).trace)
    (z : m × n → ℂ) :
    (star z ⬝ᵥ (opMat T * (opMat T)ᴴ) *ᵥ z).re =
      Matrix.matrixFrobNorm (T (Matrix.of fun i j ↦ z (i, j))) ^ 2 := by
  rw [(opMat_isHermitian T hsymm).eq, ← opMat_mul, star_dotProduct_opMat_mulVec]
  dsimp only [LinearMap.comp_apply]
  rw [← hsymm, ← RCLike.re_to_complex, ← Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]

private lemma l2_opNorm_opMat_le_of_quad_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [Nonempty m] [Nonempty n] (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ)
    (hsymm : ∀ A B : Matrix m n ℂ, ((T A)ᴴ * B).trace = (Aᴴ * T B).trace)
    {M : ℝ}
    (hquad : ∀ H : Matrix m n ℂ,
      |((Hᴴ * T H).trace).re| ≤ M * Matrix.matrixFrobNorm H ^ 2) :
    ‖opMat T‖ ≤ M := by
  have hherm : (opMat T).IsHermitian := opMat_isHermitian T hsymm
  rw [← l2_opNorm_realify]
  have _ : Nonempty ((m × n) ⊕ (m × n)) := Nonempty.intro (Sum.inl (Classical.arbitrary _))
  rw [hherm.isSymm_realify.norm_le_iff_lambdaMax_le]
  have hreal_bound : ∀ x : (m × n) ⊕ (m × n) → ℝ,
      |x ⬝ᵥ (opMat T).realify *ᵥ x| ≤ M * (x ⬝ᵥ x) := by
    intro x
    let z : m × n → ℂ := fun p ↦ (x (Sum.inl p) : ℂ) + (x (Sum.inr p) : ℂ) * Complex.I
    have hx_eq : Sum.elim (fun p ↦ RCLike.re (z p)) (fun p ↦ RCLike.im (z p)) = x := by
      ext (p | p) <;> simp [z]
    have hdot : x ⬝ᵥ (opMat T).realify *ᵥ x = (star z ⬝ᵥ opMat T *ᵥ z).re := by
      have h := Matrix.dotProduct_realify_mulVec (opMat T) z
      rw [hx_eq] at h
      exact h
    let H : Matrix m n ℂ := Matrix.of fun i j ↦ z (i, j)
    have hxx : x ⬝ᵥ x = Matrix.matrixFrobNorm H ^ 2 := by
      rw [Matrix.matrixFrobNorm_sq,
        ← Fintype.sum_prod_type (fun p : m × n ↦ ‖H p.1 p.2‖ ^ 2)]
      simp only [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change x (Sum.inl p) * x (Sum.inl p) + x (Sum.inr p) * x (Sum.inr p) = ‖z p‖ ^ 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [z]
    rw [hdot, star_dotProduct_opMat_mulVec, hxx]
    exact hquad H
  have hM1 : (M • (1 : Matrix ((m × n) ⊕ (m × n)) ((m × n) ⊕ (m × n)) ℝ)).IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      star_trivial]
    by_cases hab : a = b <;> simp [hab, eq_comm]
  constructor
  · rw [hherm.isSymm_realify.lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hM1.sub hherm.isSymm_realify) fun x ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    linarith [(abs_le.mp (hreal_bound x)).2]
  · have hneg_symm : (-(opMat T).realify).IsSymm := hherm.isSymm_realify.neg
    rw [hneg_symm.lambdaMax_le_iff_le_smul_one, Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hM1.sub hneg_symm) fun x ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, Matrix.neg_mulVec, dotProduct_neg]
    linarith [(abs_le.mp (hreal_bound x)).1]

private lemma frobNorm_apply_le_l2_opNorm_opMat {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) (H : Matrix m n ℂ) :
    Matrix.matrixFrobNorm (T H) ≤ ‖opMat T‖ * Matrix.matrixFrobNorm H := by
  let v : EuclideanSpace ℂ (m × n) := WithLp.toLp 2 (fun p : m × n ↦ H p.1 p.2)
  have hv : ‖v‖ = Matrix.matrixFrobNorm H := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.matrixFrobNorm_nonneg H)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Matrix.matrixFrobNorm_sq,
      ← Fintype.sum_prod_type (fun p : m × n ↦ ‖H p.1 p.2‖ ^ 2)]
  have hTv : ‖WithLp.toLp 2 ((opMat T) *ᵥ v.ofLp)‖ = Matrix.matrixFrobNorm (T H) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Matrix.matrixFrobNorm_nonneg (T H))).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Matrix.matrixFrobNorm_sq,
      ← Fintype.sum_prod_type (fun p : m × n ↦ ‖T H p.1 p.2‖ ^ 2)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hm := opMat_mulVec T H p
    change ‖(opMat T *ᵥ (fun q : m × n ↦ H q.1 q.2)) p‖ ^ 2 = ‖T H p.1 p.2‖ ^ 2
    rw [hm]
  rw [← hTv, ← hv]
  exact (opMat T).l2_opNorm_mulVec v

private def localRipTermLin (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (j : Fin n)
    (b : EuclideanSpace ℂ (Fin s)) :
    Matrix (Fin (s * n₁)) (Fin n₂) ℂ →ₗ[ℂ] Matrix (Fin (s * n₁)) (Fin n₂) ℂ where
  toFun H := tangentColAdj s n n₁ n₂ hn Z_true j
    ((1 - Matrix.vecMulVec b.ofLp (star b.ofLp)) *ᵥ tangentColMap s n n₁ n₂ hn Z_true j H)
  map_add' A B := by rw [tangentColMap_add, Matrix.mulVec_add, tangentColAdj_add]
  map_smul' c A := by
    rw [tangentColMap_smul, Matrix.mulVec_smul, tangentColAdj_smul, RingHom.id_apply]

private lemma localRipTermLin_symm {s n n₁ n₂ : ℕ} {hn : n₁ + n₂ = n + 1}
    {Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ} (j : Fin n)
    (b : EuclideanSpace ℂ (Fin s)) (A B : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    ((localRipTermLin s n n₁ n₂ hn Z_true j b A)ᴴ * B).trace =
      (Aᴴ * localRipTermLin s n n₁ n₂ hn Z_true j b B).trace := by
  dsimp only [localRipTermLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [trace_conjTranspose_tangentColAdj_mul, trace_conjTranspose_mul_tangentColAdj]
  let Q : Matrix (Fin s) (Fin s) ℂ := 1 - Matrix.vecMulVec b.ofLp (star b.ofLp)
  have hQ : Qᴴ = Q := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    congr 1
    ext ℓ ℓ'
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  change star (Q *ᵥ tangentColMap s n n₁ n₂ hn Z_true j A) ⬝ᵥ
    tangentColMap s n n₁ n₂ hn Z_true j B =
    star (tangentColMap s n n₁ n₂ hn Z_true j A) ⬝ᵥ
      Q *ᵥ tangentColMap s n n₁ n₂ hn Z_true j B
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hQ]

private lemma tangentColAdj_eq_sum_single {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (j : Fin n) (v : Fin s → ℂ) :
    tangentColAdj s n n₁ n₂ hn Z_true j v =
      ∑ ℓ : Fin s, v ℓ • tangentColAdj s n n₁ n₂ hn Z_true j (Pi.single ℓ 1) := by
  have hv : v = ∑ ℓ : Fin s, v ℓ • Pi.single ℓ 1 := by
    ext ℓ'
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ s' : Finset (Fin s),
      tangentColAdj s n n₁ n₂ hn Z_true j (∑ ℓ ∈ s', v ℓ • Pi.single ℓ 1) =
        ∑ ℓ ∈ s', v ℓ • tangentColAdj s n n₁ n₂ hn Z_true j (Pi.single ℓ 1) := by
    intro s'
    classical
    induction s' using Finset.induction with
    | empty =>
      have h0 : colMatrix j (0 : Fin s → ℂ) = 0 := by ext ℓ i; simp [colMatrix_apply]
      have hnl0 : hankelNormLift s n n₁ n₂ hn 0 = 0 := by
        ext i q; simp [hankelNormLift_apply]
      simp [tangentColAdj, h0, hnl0]
    | @insert a s'' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, tangentColAdj_add, tangentColAdj_smul, ih]
  conv_lhs => rw [hv]
  exact hlin Finset.univ

private lemma continuous_opMat_localRipTermLin (s n n₁ n₂ : ℕ) (hn : n₁ + n₂ = n + 1)
    (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) (j : Fin n) :
    Continuous
      (fun b : EuclideanSpace ℂ (Fin s) ↦ opMat (localRipTermLin s n n₁ n₂ hn Z_true j b)) := by
  refine continuous_pi fun p ↦ continuous_pi fun q ↦ ?_
  let u₀ := tangentColMap s n n₁ n₂ hn Z_true j (Matrix.single q.1 q.2 1)
  have hentry : ∀ b : EuclideanSpace ℂ (Fin s),
      opMat (localRipTermLin s n n₁ n₂ hn Z_true j b) p q =
        ∑ ℓ : Fin s,
          ((1 - Matrix.vecMulVec b.ofLp (star b.ofLp)) *ᵥ u₀) ℓ *
            tangentColAdj s n n₁ n₂ hn Z_true j (Pi.single ℓ 1) p.1 p.2 := by
    intro b
    change tangentColAdj s n n₁ n₂ hn Z_true j
      ((1 - Matrix.vecMulVec b.ofLp (star b.ofLp)) *ᵥ u₀) p.1 p.2 = _
    rw [tangentColAdj_eq_sum_single, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by simp
  simp_rw [hentry]
  exact continuous_finsetSum _ fun ℓ _ ↦
    ((continuous_apply ℓ).comp (continuous_one_sub_vecMulVec_mulVec u₀)).mul continuous_const

private lemma sum_localRipTermLin_eq {s n n₁ n₂ : ℕ} {hn : n₁ + n₂ = n + 1}
    (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ)
    (b : Fin n → EuclideanSpace ℂ (Fin s)) (H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ) :
    (∑ j : Fin n, localRipTermLin s n n₁ n₂ hn Z_true j (b j) H) =
      Matrix.lowRankTangentProj Z_true
        (hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn
          (Matrix.lowRankTangentProj Z_true H)) -
         hankelNormLift s n n₁ n₂ hn (sensingAdjoint b (sensingOp b
          (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H))))) := by
  let Y := hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H)
  rw [← hankelNormLift_sub, sub_sensingAdjoint_sensingOp_eq_sum_colMatrix b Y]
  have hnl0 : hankelNormLift s n n₁ n₂ hn 0 = 0 := by ext i q; simp [hankelNormLift_apply]
  have hpush : ∀ s' : Finset (Fin n), ∀ f : Fin n → Matrix (Fin s) (Fin n) ℂ,
      Matrix.lowRankTangentProj Z_true (hankelNormLift s n n₁ n₂ hn (∑ j ∈ s', f j)) =
        ∑ j ∈ s', Matrix.lowRankTangentProj Z_true (hankelNormLift s n n₁ n₂ hn (f j)) := by
    intro s' f
    classical
    induction s' using Finset.induction with
    | empty => simp [hnl0]
    | @insert a s'' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hankelNormLift_add,
        Matrix.lowRankTangentProj_add, ih]
  rw [hpush]
  rfl

private lemma local_rip_Z_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ : ℕ} {hn : n₁ + n₂ = n + 1}
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)} {μ₀ M : ℝ}
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    (Z_true : Matrix (Fin (s * n₁)) (Fin n₂) ℂ)
    (hZ_meas : ∀ j, AEMeasurable (fun ω ↦ opMat (localRipTermLin s n n₁ n₂ hn Z_true j (B j ω))) μ)
    (hZ_bdd : ∀ j, ∀ᵐ ω ∂μ, ‖opMat (localRipTermLin s n n₁ n₂ hn Z_true j (B j ω))‖ ≤ M)
    (j : Fin n) :
    ∫ ω, opMat (localRipTermLin s n n₁ n₂ hn Z_true j (B j ω)) ∂μ = 0 := by
  have hint_vec := integrable_vecMulVec_of_isIsotropicBoundedSensing hB j
  have hZ_int : Integrable (fun ω ↦ opMat (localRipTermLin s n n₁ n₂ hn Z_true j (B j ω))) μ :=
    Integrable.of_bound (hZ_meas j).aestronglyMeasurable M (hZ_bdd j)
  ext p q
  let u₀ := tangentColMap s n n₁ n₂ hn Z_true j (Matrix.single q.1 q.2 1)
  let entryCLM : Matrix (Fin (s * n₁) × Fin n₂) (Fin (s * n₁) × Fin n₂) ℂ →L[ℝ] ℂ :=
    { toFun := fun A ↦ A p q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_matrix_entry (R := ℂ) p q }
  have h1 := (entryCLM.integral_comp_comm hZ_int).symm
  change (∫ ω, opMat (localRipTermLin s n n₁ n₂ hn Z_true j (B j ω)) ∂μ) p q = _ at h1
  rw [h1]
  let matCLM : Matrix (Fin s) (Fin s) ℂ →L[ℝ] ℂ :=
    { toFun := fun Q ↦ tangentColAdj s n n₁ n₂ hn Z_true j (Q *ᵥ u₀) p.1 p.2
      map_add' := fun Q₁ Q₂ ↦ by rw [Matrix.add_mulVec, tangentColAdj_add, Matrix.add_apply]
      map_smul' := fun r Q ↦ by
        have hsm : (r • Q) *ᵥ u₀ = (r : ℂ) • (Q *ᵥ u₀) := by
          ext ℓ; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
        rw [hsm, tangentColAdj_smul, Matrix.smul_apply, Complex.real_smul]
        rfl
      cont := by
        have hv : ∀ Q : Matrix (Fin s) (Fin s) ℂ,
            tangentColAdj s n n₁ n₂ hn Z_true j (Q *ᵥ u₀) p.1 p.2 =
              ∑ ℓ : Fin s, (Q *ᵥ u₀) ℓ *
                tangentColAdj s n n₁ n₂ hn Z_true j (Pi.single ℓ 1) p.1 p.2 := by
          intro Q
          rw [tangentColAdj_eq_sum_single, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun ℓ _ ↦ by simp
        simp_rw [hv]
        refine continuous_finsetSum _ fun ℓ _ ↦ Continuous.mul ?_ continuous_const
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun ℓ' _ ↦
          (continuous_matrix_entry (R := ℂ) ℓ ℓ').mul continuous_const }
  have hint_sub : Integrable (fun ω ↦
      (1 : Matrix (Fin s) (Fin s) ℂ) - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) μ :=
    (integrable_const _).sub hint_vec
  change ∫ ω, matCLM (1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) ∂μ = (0 : ℂ)
  rw [matCLM.integral_comp_comm hint_sub, integral_sub (integrable_const _) hint_vec,
    integral_const, probReal_univ, one_smul, hB.2.2.2.1 j, sub_self, map_zero]

private lemma local_rip_Z_var {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ r : ℕ} (hs : 0 < s) (hn_pos : 0 < n)
    {hn : n₁ + n₂ = n + 1} {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)} {μ₀ μ₁ : ℝ}
    (hμs : 1 ≤ μ₀ * (s : ℝ))
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    {X_true : Matrix (Fin s) (Fin n) ℂ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (hZ_meas : ∀ j, AEMeasurable
      (fun ω ↦ opMat (localRipTermLin s n n₁ n₂ hn (hankelLift s n n₁ n₂ hn X_true) j (B j ω))) μ)
    (hZ_bdd : ∀ j ∈ Finset.univ, ∀ᵐ ω ∂μ,
      ‖opMat (localRipTermLin s n n₁ n₂ hn (hankelLift s n n₁ n₂ hn X_true) j (B j ω))‖ ≤
        2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) :
    ∑ j ∈ Finset.univ,
      ∫ ω,
        (opMat (localRipTermLin s n n₁ n₂ hn (hankelLift s n n₁ n₂ hn X_true) j (B j ω))) ^ 2
        ∂μ ≤
        ((2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ) : ℝ) : ℂ) •
          (1 : Matrix (Fin (s * n₁) × Fin n₂) (Fin (s * n₁) × Fin n₂) ℂ) := by
  let Z_true := hankelLift s n n₁ n₂ hn X_true
  let M : ℝ := 2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)
  have hμ₁ : 0 < μ₁ := hinc.1
  have hμ₀ : 0 ≤ μ₀ := by
    by_contra! h
    have : μ₀ * (s : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg s)
    linarith
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let Z : Fin n → Ω → Matrix (Fin (s * n₁) × Fin n₂) (Fin (s * n₁) × Fin n₂) ℂ :=
    fun j ω ↦ opMat (localRipTermLin s n n₁ n₂ hn Z_true j (B j ω))
  have hZsq_eq : ∀ j ω, (Z j ω) ^ 2 = Z j ω * (Z j ω)ᴴ := fun j ω ↦ by
    rw [sq, (opMat_isHermitian _ (localRipTermLin_symm j (B j ω))).eq]
  have hsum_eq : ∑ j ∈ Finset.univ, ∫ ω, (Z j ω) ^ 2 ∂μ =
      ∑ j ∈ Finset.univ, ∫ ω, Z j ω * (Z j ω)ᴴ ∂μ :=
    Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (Filter.Eventually.of_forall (hZsq_eq j))
  change ∑ j ∈ Finset.univ, ∫ ω, (Z j ω) ^ 2 ∂μ ≤ (M : ℂ) • 1
  rw [hsum_eq]
  refine sum_gram_le_smul_one_of_quad_le hM hZ_meas hZ_bdd fun z ↦ ?_
  let H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ := Matrix.of fun i q ↦ z (i, q)
  have hzz : ∑ p : Fin (s * n₁) × Fin n₂, ‖z p‖ ^ 2 = Matrix.matrixFrobNorm H ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq,
      ← Fintype.sum_prod_type (fun p : Fin (s * n₁) × Fin n₂ ↦ ‖H p.1 p.2‖ ^ 2)]
    rfl
  have hZsq_int : ∀ j : Fin n, Integrable (fun ω ↦ (Z j ω) ^ 2) μ := fun j ↦
    Integrable.of_bound ((hZ_meas j).pow_const 2).aestronglyMeasurable (M ^ 2) (by
      filter_upwards [hZ_bdd j (Finset.mem_univ j)] with ω hω
      exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2))
  let qfCLM : Matrix (Fin (s * n₁) × Fin n₂) (Fin (s * n₁) × Fin n₂) ℂ →L[ℝ] ℝ :=
    { toFun := fun A ↦ (star z ⬝ᵥ A *ᵥ z).re
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := by
        refine Complex.continuous_re.comp ?_
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finsetSum _ fun p _ ↦ continuous_const.mul
          (continuous_finsetSum _ fun p' _ ↦
            (continuous_matrix_entry (R := ℂ) p p').mul continuous_const) }
  have hterm_le : ∀ j : Fin n,
      ∫ ω, (star z ⬝ᵥ (Z j ω * (Z j ω)ᴴ) *ᵥ z).re ∂μ ≤
        (2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) *
          ∑ ℓ : Fin s, ‖tangentColMap s n n₁ n₂ hn Z_true j H ℓ‖ ^ 2 := by
    intro j
    let u := tangentColMap s n n₁ n₂ hn Z_true j H
    have hpoint : ∀ ω,
        (star z ⬝ᵥ (Z j ω * (Z j ω)ᴴ) *ᵥ z).re ≤
          (2 * μ₁ * (r : ℝ) / (n : ℝ)) *
            ∑ ℓ : Fin s,
              ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ u) ℓ‖ ^ 2 := by
      intro ω
      have hquad :
          (star z ⬝ᵥ (Z j ω * (Z j ω)ᴴ) *ᵥ z).re =
            Matrix.matrixFrobNorm (localRipTermLin s n n₁ n₂ hn Z_true j (B j ω) H) ^ 2 :=
        star_dotProduct_opMat_mul_conjTranspose_self
          (localRipTermLin s n n₁ n₂ hn Z_true j (B j ω))
          (localRipTermLin_symm j (B j ω)) z
      rw [hquad]
      exact frobNorm_sq_tangentColAdj_le hinc j _
    have hint_lhs : Integrable (fun ω ↦ (star z ⬝ᵥ (Z j ω * (Z j ω)ᴴ) *ᵥ z).re) μ := by
      have heq : (fun ω ↦ (star z ⬝ᵥ (Z j ω * (Z j ω)ᴴ) *ᵥ z).re) =
          fun ω ↦ qfCLM ((Z j ω) ^ 2) := by
        ext ω; rw [hZsq_eq]; rfl
      rw [heq]
      exact qfCLM.integrable_comp (hZsq_int j)
    have hcont_rhs : Continuous (fun v : EuclideanSpace ℂ (Fin s) ↦
        (2 * μ₁ * (r : ℝ) / (n : ℝ)) *
          ∑ ℓ : Fin s, ‖((1 - Matrix.vecMulVec v.ofLp (star v.ofLp)) *ᵥ u) ℓ‖ ^ 2) :=
      continuous_const.mul (continuous_finsetSum _ fun ℓ _ ↦
        (continuous_norm.comp ((continuous_apply ℓ).comp
          (continuous_one_sub_vecMulVec_mulVec u))).pow 2)
    have hint_rhs : Integrable (fun ω ↦
        (2 * μ₁ * (r : ℝ) / (n : ℝ)) *
          ∑ ℓ : Fin s,
            ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ u) ℓ‖ ^ 2) μ := by
      refine Integrable.of_bound
        (hcont_rhs.measurable.comp_aemeasurable (hB.2.1 j)).aestronglyMeasurable
        ((2 * μ₁ * (r : ℝ) / (n : ℝ)) * ((μ₀ * (s : ℝ)) ^ 2 * ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2)) ?_
      filter_upwards [hB.2.2.2.2 j] with ω hω
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (sum_sq_norm_one_sub_vecMulVec_mulVec_le hμs hω) (by positivity)
    calc ∫ ω, (star z ⬝ᵥ (Z j ω * (Z j ω)ᴴ) *ᵥ z).re ∂μ
        ≤ ∫ ω, ((2 * μ₁ * (r : ℝ) / (n : ℝ)) *
            ∑ ℓ : Fin s,
              ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ u) ℓ‖ ^ 2) ∂μ :=
          integral_mono hint_lhs hint_rhs hpoint
      _ = (2 * μ₁ * (r : ℝ) / (n : ℝ)) *
            ∫ ω, (∑ ℓ : Fin s,
              ‖((1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ u) ℓ‖ ^ 2) ∂μ :=
          integral_const_mul _ _
      _ ≤ (2 * μ₁ * (r : ℝ) / (n : ℝ)) * ((μ₀ * (s : ℝ)) * ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (integral_sum_sq_norm_one_sub_vecMulVec_le hs hn_pos hB j u) (by positivity)
      _ = (2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * ∑ ℓ : Fin s, ‖u ℓ‖ ^ 2 := by ring
  rw [hzz]
  calc ∑ j ∈ Finset.univ, ∫ ω, (star z ⬝ᵥ (Z j ω * (Z j ω)ᴴ) *ᵥ z).re ∂μ
      ≤ ∑ j ∈ Finset.univ, (2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) *
          ∑ ℓ : Fin s, ‖tangentColMap s n n₁ n₂ hn Z_true j H ℓ‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = (2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) *
          ∑ j ∈ Finset.univ, ∑ ℓ : Fin s, ‖tangentColMap s n n₁ n₂ hn Z_true j H ℓ‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)) * Matrix.matrixFrobNorm H ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_j_sum_sq_norm_tangentColMap_le Z_true H) (by positivity)
    _ = M * Matrix.matrixFrobNorm H ^ 2 := rfl

/-- **Tangent-space local restricted isometry concentration bound**: under isotropic bounded
sensing and Hankel incoherence, when `n ≥ 24 * ε⁻¹ ^ 2 * μ₀ * μ₁ * s * r * Real.log (s * n)`,
the event that the restricted isometry deviation on the rank-`r` tangent space at
`hankelLift s n n₁ n₂ hn X_true` exceeds `ε` in Frobenius operator norm has probability at most
`4 * (n : ℝ) ^ (-2 : ℝ)`. -/
theorem local_rip_prob_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s n n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hn : n₁ + n₂ = n + 1) (hs : 0 < s) (hr : 0 < r) {ε μ₀ μ₁ : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    {B : Fin n → Ω → EuclideanSpace ℂ (Fin s)}
    (hB : IsIsotropicBoundedSensing μ s n B μ₀)
    {X_true : Matrix (Fin s) (Fin n) ℂ}
    (hinc : IsHankelIncoherent s n n₁ n₂ r hn X_true μ₁)
    (hn_bound : (n : ℝ) ≥ 24 * ε⁻¹ ^ 2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) * Real.log (s * n)) :
    μ.real {ω | ∃ H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ,
      ε * Matrix.matrixFrobNorm H <
        Matrix.matrixFrobNorm
          (Matrix.lowRankTangentProj (hankelLift s n n₁ n₂ hn X_true)
            (hankelNormLift s n n₁ n₂ hn
              (hankelNormAdjoint s n n₁ n₂ hn
                (Matrix.lowRankTangentProj (hankelLift s n n₁ n₂ hn X_true) H)) -
             hankelNormLift s n n₁ n₂ hn
               (sensingAdjoint (fun j ↦ B j ω)
                 (sensingOp (fun j ↦ B j ω)
                   (hankelNormAdjoint s n n₁ n₂ hn
                     (Matrix.lowRankTangentProj (hankelLift s n n₁ n₂ hn X_true) H))))))} ≤
      4 * (n : ℝ) ^ (-2 : ℝ) := by
  have hn_pos_nat : 0 < n := by omega
  have hμ₀ : 1 ≤ μ₀ := one_le_mu0_of_isIsotropicBoundedSensing hs hn_pos_nat hB
  have hμ₁ : 1 ≤ μ₁ := one_le_mu1_of_isHankelIncoherent hr (by omega) hinc
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hs
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn_pos_nat
  have hμs : 1 ≤ μ₀ * (s : ℝ) := by nlinarith
  have _ : Nonempty (Fin (s * n₁)) := ⟨⟨0, Nat.mul_pos hs hn₁⟩⟩
  have _ : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  let Z_true := hankelLift s n n₁ n₂ hn X_true
  let M : ℝ := 2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) / (n : ℝ)
  have hM : 0 ≤ M := by positivity
  let Z : Fin n → Ω → Matrix (Fin (s * n₁) × Fin n₂) (Fin (s * n₁) × Fin n₂) ℂ :=
    fun j ω ↦ opMat (localRipTermLin s n n₁ n₂ hn Z_true j (B j ω))
  have hZ_ind : iIndepFun Z μ :=
    hB.1.comp (fun j b ↦ opMat (localRipTermLin s n n₁ n₂ hn Z_true j b))
      (fun j ↦ (continuous_opMat_localRipTermLin s n n₁ n₂ hn Z_true j).measurable)
  have hZ_meas : ∀ j, AEMeasurable (Z j) μ := fun j ↦
    (continuous_opMat_localRipTermLin s n n₁ n₂ hn Z_true j).measurable.comp_aemeasurable
      (hB.2.1 j)
  have hZ_herm : ∀ j ∈ Finset.univ, ∀ᵐ ω ∂μ, (Z j ω).IsHermitian := fun j _ ↦
    Filter.Eventually.of_forall fun ω ↦
      opMat_isHermitian _ (localRipTermLin_symm j (B j ω))
  have hZ_bdd : ∀ j ∈ Finset.univ, ∀ᵐ ω ∂μ, ‖Z j ω‖ ≤ M := fun j _ ↦ by
    filter_upwards [hB.2.2.2.2 j] with ω hω
    refine l2_opNorm_opMat_le_of_quad_le _ (localRipTermLin_symm j (B j ω)) fun H ↦ ?_
    have htr :
        ((Hᴴ * localRipTermLin s n n₁ n₂ hn Z_true j (B j ω) H).trace).re =
          (star (tangentColMap s n n₁ n₂ hn Z_true j H) ⬝ᵥ
            (1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ
              tangentColMap s n n₁ n₂ hn Z_true j H).re := by
      dsimp only [localRipTermLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [trace_conjTranspose_mul_tangentColAdj]
      rfl
    rw [htr]
    calc |(star (tangentColMap s n n₁ n₂ hn Z_true j H) ⬝ᵥ
            (1 - Matrix.vecMulVec (B j ω).ofLp (star (B j ω).ofLp)) *ᵥ
              tangentColMap s n n₁ n₂ hn Z_true j H).re|
        ≤ (μ₀ * (s : ℝ)) *
            ∑ ℓ : Fin s, ‖tangentColMap s n n₁ n₂ hn Z_true j H ℓ‖ ^ 2 :=
          abs_re_dotProduct_one_sub_vecMulVec_le hμs hω
      _ ≤ (μ₀ * (s : ℝ)) *
            ((2 * μ₁ * (r : ℝ) / (n : ℝ)) * Matrix.matrixFrobNorm H ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_sq_norm_tangentColMap_le hinc j H) (by positivity)
      _ = M * Matrix.matrixFrobNorm H ^ 2 := by dsimp only [M]; ring
  have hZ_mean : ∀ j ∈ Finset.univ, ∫ ω, Z j ω ∂μ = 0 := fun j _ ↦
    local_rip_Z_mean hB Z_true hZ_meas (fun j' ↦ hZ_bdd j' (Finset.mem_univ j')) j
  let V : Matrix (Fin (s * n₁) × Fin n₂) (Fin (s * n₁) × Fin n₂) ℂ :=
    (M : ℂ) • (1 : Matrix (Fin (s * n₁) × Fin n₂) (Fin (s * n₁) × Fin n₂) ℂ)
  have hZ_var : ∑ j ∈ Finset.univ, ∫ ω, (Z j ω) ^ 2 ∂μ ≤ V :=
    local_rip_Z_var hs hn_pos_nat hμs hB hinc hZ_meas hZ_bdd
  have hbern := complex_hermitian_matrix_bernstein_norm hZ_ind hZ_meas hM hZ_herm hZ_mean
    hZ_bdd hZ_var hε_pos
  have hevent_sub :
      {ω | ∃ H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ,
        ε * Matrix.matrixFrobNorm H <
          Matrix.matrixFrobNorm
            (Matrix.lowRankTangentProj Z_true
              (hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn
                (Matrix.lowRankTangentProj Z_true H)) -
               hankelNormLift s n n₁ n₂ hn (sensingAdjoint (fun j ↦ B j ω)
                 (sensingOp (fun j ↦ B j ω)
                   (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H))))))} ⊆
      {ω | ε ≤ ‖∑ j ∈ Finset.univ, Z j ω‖} := by
    intro ω ⟨H, hH⟩
    rw [Set.mem_ofPred_eq]
    rw [← sum_localRipTermLin_eq Z_true (fun j ↦ B j ω) H] at hH
    have hsum_op :
        ∑ j ∈ Finset.univ, Z j ω =
          opMat (∑ j ∈ Finset.univ, localRipTermLin s n n₁ n₂ hn Z_true j (B j ω)) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => ext p q; simp [opMat]
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, opMat_add, ih]
    have hsum_apply :
        (∑ j ∈ Finset.univ, localRipTermLin s n n₁ n₂ hn Z_true j (B j ω)) H =
          ∑ j ∈ Finset.univ, localRipTermLin s n n₁ n₂ hn Z_true j (B j ω) H := by
      simp [LinearMap.sum_apply]
    have hle := frobNorm_apply_le_l2_opNorm_opMat
      (∑ j ∈ Finset.univ, localRipTermLin s n n₁ n₂ hn Z_true j (B j ω)) H
    rw [hsum_apply, ← hsum_op] at hle
    have hH_pos : 0 < Matrix.matrixFrobNorm H := by
      by_contra h0
      have h0' : Matrix.matrixFrobNorm H = 0 :=
        le_antisymm (not_lt.mp h0) (Matrix.matrixFrobNorm_nonneg H)
      rw [h0', mul_zero] at hH hle
      linarith
    exact (lt_of_mul_lt_mul_right (hH.trans_le hle) hH_pos.le).le
  have hV_norm : ‖V‖ = M := l2_opNorm_real_smul_one_eq_of_nonempty hM
  have hcard_le :
      (Fintype.card (Fin (s * n₁) × Fin n₂) : ℝ) ≤ (s : ℝ) * (n : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hn₁_le : n₁ ≤ n := by omega
    have hn₂_le : n₂ ≤ n := by omega
    have hnat : s * n₁ * n₂ ≤ s * n ^ 2 := by
      calc s * n₁ * n₂ ≤ s * n * n := Nat.mul_le_mul (Nat.mul_le_mul_left s hn₁_le) hn₂_le
        _ = s * n ^ 2 := by ring
    exact_mod_cast hnat
  have hsn1 : (1 : ℝ) ≤ (s : ℝ) * (n : ℝ) := by nlinarith
  have hM_pos : 0 < M := by positivity
  have hexp_bound : Real.exp (-(ε ^ 2 / 2) / (‖V‖ + M * ε / 3)) ≤ ((s : ℝ) * (n : ℝ))⁻¹ ^ 4 := by
    rw [hV_norm]
    refine exp_bernstein_le_inv_pow_four hε_pos hM hM_pos hsn1
      (mul_le_of_le_one_right hM hε_le) ?_
    have hid : (ε ^ 2 / 2) / (4 / 3 * M) =
        3 * (n : ℝ) * ε ^ 2 / (16 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ)) := by
      dsimp only [M]; field_simp; ring
    rw [hid, le_div_iff₀ (by positivity)]
    have hnb' :
        24 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) * Real.log ((s : ℝ) * (n : ℝ)) ≤ (n : ℝ) * ε ^ 2 := by
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have h1 : (n : ℝ) * ε ^ 2 ≥
          (24 * ε⁻¹ ^ 2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) * Real.log (s * n)) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hn_bound (sq_nonneg ε)
      have hcancel : ε⁻¹ ^ 2 * ε ^ 2 = 1 := by field_simp
      calc 24 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) * Real.log ((s : ℝ) * (n : ℝ))
          = 24 * (ε⁻¹ ^ 2 * ε ^ 2) * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) * Real.log (s * n) := by
            rw [hcancel, mul_one]
        _ = (24 * ε⁻¹ ^ 2 * μ₀ * μ₁ * (s : ℝ) * (r : ℝ) * Real.log (s * n)) * ε ^ 2 := by ring
        _ ≤ (n : ℝ) * ε ^ 2 := h1
    nlinarith
      [mul_nonneg (show 0 ≤ μ₀ * μ₁ * (s : ℝ) * (r : ℝ) by positivity) (Real.log_nonneg hsn1)]
  calc μ.real {ω | ∃ H : Matrix (Fin (s * n₁)) (Fin n₂) ℂ,
          ε * Matrix.matrixFrobNorm H <
            Matrix.matrixFrobNorm
              (Matrix.lowRankTangentProj Z_true
                (hankelNormLift s n n₁ n₂ hn (hankelNormAdjoint s n n₁ n₂ hn
                  (Matrix.lowRankTangentProj Z_true H)) -
                 hankelNormLift s n n₁ n₂ hn (sensingAdjoint (fun j ↦ B j ω)
                   (sensingOp (fun j ↦ B j ω)
                     (hankelNormAdjoint s n n₁ n₂ hn (Matrix.lowRankTangentProj Z_true H))))))}
      ≤ μ.real {ω | ε ≤ ‖∑ j ∈ Finset.univ, Z j ω‖} := measureReal_mono hevent_sub
    _ ≤ 4 * (Fintype.card (Fin (s * n₁) × Fin n₂) : ℝ) *
          Real.exp (-(ε ^ 2 / 2) / (‖V‖ + M * ε / 3)) := hbern
    _ ≤ 4 * ((s : ℝ) * (n : ℝ) ^ 2) * (((s : ℝ) * (n : ℝ))⁻¹ ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcard_le zero_le_four) hexp_bound
          (Real.exp_nonneg _) (by positivity)
    _ ≤ 4 * (n : ℝ) ^ (-2 : ℝ) := by
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
          Real.rpow_natCast]
        have hs3 : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hs1
        have hsimp :
            4 * ((s : ℝ) * (n : ℝ) ^ 2) * (((s : ℝ) * (n : ℝ))⁻¹ ^ 4) =
              4 * ((n : ℝ) ^ 2)⁻¹ * ((s : ℝ) ^ 3)⁻¹ := by field_simp
        rw [hsimp]
        have hsinv : ((s : ℝ) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs3
        nlinarith [inv_nonneg.mpr (sq_nonneg (n : ℝ))]

end LocalRIP

end Papers.arxiv_2109_11414

end
