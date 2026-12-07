module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Yalda Shabanzadeh, Elvir
   Crnčević, Torsten Hoefler, Dan Alistarh, "The Geometry of LLM Quantization: GPTQ as Babai's
   Nearest Plane Algorithm", arXiv:2507.18553 (v4), https://arxiv.org/abs/2507.18553. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18553.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# L2 Quantization as CVP, Hessian Factorization Invariance, and Babai Nearest-Plane Bounds

This module formalizes the geometric equivalence between linear-layer L2 weight quantization and
the Closest Vector Problem (CVP), invariance under Hessian factorization, and Babai's nearest plane
absolute and relative error guarantees from `arXiv:2507.18553v4` (*"The Geometry of LLM
Quantization: GPTQ as Babai's Nearest Plane Algorithm"*). All results are proved under standard
Lean axioms.

## Main declarations

- `layer_frobenius_eq_sum_l2QuantErrorSq`, `layer_frobenius_entries_eq_sum_l2QuantErrorSq`,
  `l2QuantErrorSq_eq_cvpErrorSq`, `l2QuantOptimalSq_eq_cvpOptimalSq`,
  `isMinOn_l2QuantErrorSq_iff_cvpErrorSq`: Frobenius decomposition and Quantization-CVP
  equivalence.
- `inner_matCol_eq_of_transpose_mul_self_eq`, `norm_matCol_eq_of_transpose_mul_self_eq`,
  `angle_matCol_eq_of_transpose_mul_self_eq`, `l2QuantErrorSq_eq_of_transpose_mul_self_eq`,
  `l2QuantOptimalSq_eq_of_transpose_mul_self_eq`, `cvpErrorSq_eq_of_transpose_mul_self_eq`,
  `exists_span_linearIsometryEquiv_of_transpose_mul_self_eq`,
  `exists_orthogonal_mul_eq_of_transpose_mul_self_eq`,
  `norm_gramSchmidtUnnormCol_eq_of_transpose_mul_self_eq`,
  `babaiNearestPlane_eq_of_transpose_mul_self_eq`: Hessian factorization invariance for CVP
  objectives, orthogonal transformations, and Babai's nearest plane algorithm.
- `gramSchmidtUnnormCol_eq_inner_smul_normed`, `babaiNearestPlaneDown_residual`,
  `babaiNearestPlane_abs_error_bound`, `babaiNearestPlane_abs_error_bound_general`,
  `babaiNearestPlane_abs_error_bound_sq`, `babaiNearestPlane_abs_error_counterexample_rect`,
  `babaiNearestPlane_abs_error_tight`, `babaiRelFactor`, `one_le_babaiRelFactor`,
  `babaiNearestPlane_rel_error_bound`, `babaiNearestPlane_rel_error_optimalSq`,
  `babai_rel_factor_le`, `quantizationCVP_witness_fin_three_two`: Babai's nearest plane residual
  decomposition, in-span and unconditional orthogonal absolute error bounds, rectangular
  out-of-span counterexample, tightness, relative error approximation factor, and witness.

## Source correspondence

- `main.tex` (`arXiv:2507.18553v4`): Sections 3.1, 3.2, and 4.1
  (`tab:lattice_dictionary`, `thm:hessian_decompose`, `alg:babai`).

## Formalization notes

- In Section 3.2 (`main.tex:272-273, 360-361` of
  `arXiv:2507.18553v4`), CVP is formulated for rectangular `B ∈ ℝ^{n × c}` with `n ≥ c = rank(B)`
  and arbitrary `y ∈ ℝ^n`, and line 361 states `‖y'‖^2 ≤ (1 / 4) * ∑_{j=1}^c ‖ã_j‖^2`. When `c < n`
  and `y ∉ span(B)`, the residual retains the orthogonal projection `Proj_{span(A)ᗮ}(y)`, as
  verified by `babaiNearestPlane_abs_error_counterexample_rect`; the unconditional general-`y`
  Pythagorean bound and square `n = c` corollary are proved in
  `babaiNearestPlane_abs_error_bound_general` and `babaiNearestPlane_abs_error_bound_sq`.
-/

public section

namespace Papers.arxiv_2507_18553

open Matrix InnerProductSpace

/-! ### Private Linear-Algebra and Gram-Schmidt Utilities -/

private lemma toEuclideanLin_toLp_eq {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) (v : Fin c → ℝ) :
    X.toEuclideanLin (WithLp.toLp 2 v) = WithLp.toLp 2 (X *ᵥ v) :=
  Matrix.toLpLin_apply 2 2 X (WithLp.toLp 2 v)

private lemma toEuclideanLin_eq_sum_matCol {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (v : Fin c → ℝ) :
    X.toEuclideanLin (WithLp.toLp 2 v) = ∑ j : Fin c, v j • matCol X j := by
  rw [toEuclideanLin_toLp_eq, mulVec_eq_sum_matCol]

private lemma toEuclideanLin_mul_diagonal {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (s v : Fin c → ℝ) :
    (X * Matrix.diagonal s).toEuclideanLin (WithLp.toLp 2 v) =
      X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ s j * v j)) := by
  rw [toEuclideanLin_toLp_eq, toEuclideanLin_toLp_eq, ← Matrix.mulVec_mulVec]
  congr 2
  ext j
  exact Matrix.mulVec_diagonal s v j

private lemma toEuclideanLin_mul_intCast_mulVec {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (T : Matrix (Fin c) (Fin c) ℤ) (u : Fin c → ℤ) :
    B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ ((T *ᵥ u) j : ℝ))) =
      (B * T.map Int.cast).toEuclideanLin (WithLp.toLp 2 (fun j ↦ (u j : ℝ))) := by
  have hmul : (fun j ↦ ((T *ᵥ u) j : ℝ)) = (T.map Int.cast) *ᵥ (fun j ↦ (u j : ℝ)) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [hmul, toEuclideanLin_toLp_eq, toEuclideanLin_toLp_eq, Matrix.mulVec_mulVec]

private lemma matCol_mul {m n c : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin c) ℝ)
    (j : Fin c) :
    matCol (A * B) j = A.toEuclideanLin (matCol B j) := by
  rw [matCol_def, toEuclideanLin_toLp_eq]
  ext i
  simp [matCol_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma matCol_mul_eq_sum {m n c : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin c) ℝ) (j : Fin c) :
    matCol (A * B) j = ∑ k : Fin n, B k j • matCol A k := by
  rw [matCol_mul, matCol_def, toEuclideanLin_eq_sum_matCol]

private lemma matCol_mul_diagonal {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ)
    (s : Fin c → ℝ) (j : Fin c) :
    matCol (A * Matrix.diagonal s) j = s j • matCol A j := by
  ext i; simp [matCol_apply, Matrix.mul_diagonal, mul_comm]

private lemma gramSchmidt_map_linearIsometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {c : ℕ} (f : E →ₗᵢ[ℝ] F) (v : Fin c → E) :
    ∀ j : Fin c, f (InnerProductSpace.gramSchmidt ℝ v j) =
      InnerProductSpace.gramSchmidt ℝ (f ∘ v) j := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hv1 : InnerProductSpace.gramSchmidt ℝ v j =
        v j - ∑ i ∈ Finset.Iio j,
          (⟪InnerProductSpace.gramSchmidt ℝ v i, v j⟫_ℝ /
            ‖InnerProductSpace.gramSchmidt ℝ v i‖ ^ 2) •
          InnerProductSpace.gramSchmidt ℝ v i :=
      eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' (𝕜 := ℝ) v j).symm
    have hv2 : InnerProductSpace.gramSchmidt ℝ (f ∘ v) j =
        f (v j) - ∑ i ∈ Finset.Iio j,
          (⟪InnerProductSpace.gramSchmidt ℝ (f ∘ v) i, f (v j)⟫_ℝ /
            ‖InnerProductSpace.gramSchmidt ℝ (f ∘ v) i‖ ^ 2) •
          InnerProductSpace.gramSchmidt ℝ (f ∘ v) i :=
      eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' (𝕜 := ℝ) (f ∘ v) j).symm
    rw [hv1, hv2, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i < j := Finset.mem_Iio.mp hi
    rw [map_smul, ih i hij, ← ih i hij, f.inner_map_map, f.norm_map]

private lemma gramSchmidtNormed_map_linearIsometry {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {c : ℕ} (f : E →ₗᵢ[ℝ] F) (v : Fin c → E) (j : Fin c) :
    f (InnerProductSpace.gramSchmidtNormed ℝ v j) =
      InnerProductSpace.gramSchmidtNormed ℝ (f ∘ v) j := by
  simp only [InnerProductSpace.gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq]
  rw [map_smul, gramSchmidt_map_linearIsometry f v j, ← gramSchmidt_map_linearIsometry f v j,
    f.norm_map]

private lemma map_intCast_one {c : ℕ} :
    (1 : Matrix (Fin c) (Fin c) ℤ).map Int.cast = (1 : Matrix (Fin c) (Fin c) ℝ) := by
  ext i j; simp [Matrix.one_apply]

private lemma half_le_abs_sub_of_ne_round (x : ℝ) {m : ℤ} (hm : m ≠ round x) :
    (1 / 2 : ℝ) ≤ |x - (m : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(round x : ℝ) - (m : ℝ)| := by
    have hcast : ((round x - m : ℤ) : ℝ) = (round x : ℝ) - (m : ℝ) := by push_cast; rfl
    rw [← hcast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hm.symm)
  have htri : |(round x : ℝ) - (m : ℝ)| ≤ |(round x : ℝ) - x| + |x - (m : ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le ((round x : ℝ) - x) (x - (m : ℝ))
  have hr : |(round x : ℝ) - x| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round x
  linarith

private lemma sq_le_quarter_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : x ^ 2 ≤ 1 / 4 := by
  nlinarith [sq_abs x, abs_nonneg x]

private lemma quarter_le_sq_of_half_le_abs {x : ℝ} (hx : 1 / 2 ≤ |x|) : 1 / 4 ≤ x ^ 2 := by
  nlinarith [sq_abs x, abs_nonneg x]

private lemma orthonormal_gramSchmidtNormedCol {n c : ℕ} {A : Matrix (Fin n) (Fin c) ℝ}
    (hA : LinearIndependent ℝ (matCol A)) : Orthonormal ℝ (gramSchmidtNormedCol A) := by
  have h : gramSchmidtNormedCol A = InnerProductSpace.gramSchmidtNormed ℝ (matCol A) :=
    funext (gramSchmidtNormedCol_def A)
  rw [h]; exact InnerProductSpace.gramSchmidtNormed_orthonormal hA

private lemma inner_orthonormal_self {n c : ℕ} {e : Fin c → EuclideanSpace ℝ (Fin n)}
    (he : Orthonormal ℝ e) (j : Fin c) : ⟪e j, e j⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, he.1 j, one_pow]

/-! ### Part 1: Equivalence Between L2 Quantization and CVP -/

section QuantizationCVPEquivalence

/-- Layer-wise Frobenius norm squared of the output error decomposes into the sum of column-wise
L2 quantization squared errors. -/
theorem layer_frobenius_eq_sum_l2QuantErrorSq {n c r : ℕ}
    (X : Matrix (Fin n) (Fin c) ℝ) (W S : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin c) (Fin r) ℤ) :
    let Q : Matrix (Fin c) (Fin r) ℝ := Matrix.of fun j i ↦ S j i * (Z j i : ℝ)
    ∑ i : Fin r, ‖matCol (X * Q - X * W) i‖ ^ 2 =
      ∑ i : Fin r, l2QuantErrorSq X (fun j ↦ S j i) (fun j ↦ W j i) (fun j ↦ Z j i) := by
  intro Q
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [l2QuantErrorSq_def, ← Matrix.mul_sub, matCol_mul]
  have hcol : matCol (Q - W) i = WithLp.toLp 2 (fun j ↦ S j i * (Z j i : ℝ) - W j i) := by
    ext j; simp [Q]
  rw [hcol]

/-- Entrywise Frobenius squared error equals the sum of column-wise L2 quantization squared
errors. -/
theorem layer_frobenius_entries_eq_sum_l2QuantErrorSq {n c r : ℕ}
    (X : Matrix (Fin n) (Fin c) ℝ) (W S : Matrix (Fin c) (Fin r) ℝ)
    (Z : Matrix (Fin c) (Fin r) ℤ) :
    let Q : Matrix (Fin c) (Fin r) ℝ := Matrix.of fun j i ↦ S j i * (Z j i : ℝ)
    ∑ k : Fin n, ∑ i : Fin r, ((X * Q - X * W) k i) ^ 2 =
      ∑ i : Fin r, l2QuantErrorSq X (fun j ↦ S j i) (fun j ↦ W j i) (fun j ↦ Z j i) := by
  intro Q
  rw [Finset.sum_comm, ← layer_frobenius_eq_sum_l2QuantErrorSq X W S Z]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Q, matCol_apply]

/-- Pointwise Quantization-CVP equivalence: the L2 quantization squared error with scales `s` and
weights `w` equals the CVP squared error for lattice basis `X * diagonal s` and target `X w`. -/
theorem l2QuantErrorSq_eq_cvpErrorSq {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (s w : Fin c → ℝ) (z : Fin c → ℤ) :
    l2QuantErrorSq X s w z =
      cvpErrorSq (X * Matrix.diagonal s) (X.toEuclideanLin (WithLp.toLp 2 w)) z := by
  rw [l2QuantErrorSq_def, cvpErrorSq_def, toEuclideanLin_mul_diagonal, ← map_sub]
  congr 2

/-- Optimal L2 quantization value over any integer grid `grid : Set ℤ` (clipped or unclipped)
equals the optimal CVP squared distance on the same grid. -/
theorem l2QuantOptimalSq_eq_cvpOptimalSq {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (s w : Fin c → ℝ) (grid : Set ℤ) :
    l2QuantOptimalSq X s w grid =
      cvpOptimalSq (X * Matrix.diagonal s) (X.toEuclideanLin (WithLp.toLp 2 w)) grid := by
  simp_rw [l2QuantOptimalSq_def, cvpOptimalSq_def, l2QuantErrorSq_eq_cvpErrorSq]

/-- Exact equivalence of minimizers between L2 quantization and CVP over any grid `grid`. -/
theorem isMinOn_l2QuantErrorSq_iff_cvpErrorSq {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (s w : Fin c → ℝ) (grid : Set ℤ) (z : Fin c → ℤ) :
    IsMinOn (l2QuantErrorSq X s w) {z' | ∀ j, z' j ∈ grid} z ↔
      IsMinOn (cvpErrorSq (X * Matrix.diagonal s) (X.toEuclideanLin (WithLp.toLp 2 w)))
        {z' | ∀ j, z' j ∈ grid} z := by
  have hfun : l2QuantErrorSq X s w =
      cvpErrorSq (X * Matrix.diagonal s) (X.toEuclideanLin (WithLp.toLp 2 w)) :=
    funext fun z' ↦ l2QuantErrorSq_eq_cvpErrorSq X s w z'
  rw [hfun]

end QuantizationCVPEquivalence

/-! ### Part 2: Quantization and CVP under Hessian Factorization -/

section HessianFactorizationInvariance

/-- Two Hessian factors with `Xᵀ * X = X'ᵀ * X'` have identical column inner products. -/
theorem inner_matCol_eq_of_transpose_mul_self_eq {m₁ m₂ c : ℕ}
    {X : Matrix (Fin m₁) (Fin c) ℝ} {X' : Matrix (Fin m₂) (Fin c) ℝ}
    (hH : Xᵀ * X = X'ᵀ * X') (j₁ j₂ : Fin c) :
    ⟪matCol X j₁, matCol X j₂⟫_ℝ = ⟪matCol X' j₁, matCol X' j₂⟫_ℝ := by
  have hgram : Matrix.gram ℝ (matCol X) = Matrix.gram ℝ (matCol X') := by
    rw [gram_matCol, gram_matCol, hH]
  simpa [Matrix.gram_apply] using congr_fun (congr_fun hgram j₁) j₂

/-- Two Hessian factors with `Xᵀ * X = X'ᵀ * X'` have identical column lengths. -/
theorem norm_matCol_eq_of_transpose_mul_self_eq {m₁ m₂ c : ℕ}
    {X : Matrix (Fin m₁) (Fin c) ℝ} {X' : Matrix (Fin m₂) (Fin c) ℝ}
    (hH : Xᵀ * X = X'ᵀ * X') (j : Fin c) :
    ‖matCol X j‖ = ‖matCol X' j‖ := by
  have hsq : ‖matCol X j‖ ^ 2 = ‖matCol X' j‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact inner_matCol_eq_of_transpose_mul_self_eq hH j j
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Two Hessian factors with `Xᵀ * X = X'ᵀ * X'` have identical pairwise column angles. -/
theorem angle_matCol_eq_of_transpose_mul_self_eq {m₁ m₂ c : ℕ}
    {X : Matrix (Fin m₁) (Fin c) ℝ} {X' : Matrix (Fin m₂) (Fin c) ℝ}
    (hH : Xᵀ * X = X'ᵀ * X') (j₁ j₂ : Fin c) :
    InnerProductGeometry.angle (matCol X j₁) (matCol X j₂) =
      InnerProductGeometry.angle (matCol X' j₁) (matCol X' j₂) := by
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle,
    inner_matCol_eq_of_transpose_mul_self_eq hH j₁ j₂,
    norm_matCol_eq_of_transpose_mul_self_eq hH j₁,
    norm_matCol_eq_of_transpose_mul_self_eq hH j₂]

/-- Pointwise L2 quantization squared error is invariant under replacing `X` by any Hessian factor
`X'` with `Xᵀ * X = X'ᵀ * X'`. -/
theorem l2QuantErrorSq_eq_of_transpose_mul_self_eq {m₁ m₂ c : ℕ}
    {X : Matrix (Fin m₁) (Fin c) ℝ} {X' : Matrix (Fin m₂) (Fin c) ℝ}
    (hH : Xᵀ * X = X'ᵀ * X') (s w : Fin c → ℝ) (z : Fin c → ℤ) :
    l2QuantErrorSq X s w z = l2QuantErrorSq X' s w z := by
  rw [l2QuantErrorSq_def, l2QuantErrorSq_def,
    Matrix.norm_toEuclideanLin_eq_of_transpose_mul_self_eq hH]

/-- Optimal L2 quantization value over any integer grid is invariant under Hessian
factorization. -/
theorem l2QuantOptimalSq_eq_of_transpose_mul_self_eq {m₁ m₂ c : ℕ}
    {X : Matrix (Fin m₁) (Fin c) ℝ} {X' : Matrix (Fin m₂) (Fin c) ℝ}
    (hH : Xᵀ * X = X'ᵀ * X') (s w : Fin c → ℝ) (grid : Set ℤ) :
    l2QuantOptimalSq X s w grid = l2QuantOptimalSq X' s w grid := by
  simp_rw [l2QuantOptimalSq_def, l2QuantErrorSq_eq_of_transpose_mul_self_eq hH]

/-- Pointwise CVP squared error for the scaled lattice basis and target vector is invariant under
Hessian factorization. -/
theorem cvpErrorSq_eq_of_transpose_mul_self_eq {m₁ m₂ c : ℕ}
    {X : Matrix (Fin m₁) (Fin c) ℝ} {X' : Matrix (Fin m₂) (Fin c) ℝ}
    (hH : Xᵀ * X = X'ᵀ * X') (s w : Fin c → ℝ) (z : Fin c → ℤ) :
    cvpErrorSq (X * Matrix.diagonal s) (X.toEuclideanLin (WithLp.toLp 2 w)) z =
      cvpErrorSq (X' * Matrix.diagonal s) (X'.toEuclideanLin (WithLp.toLp 2 w)) z := by
  rw [← l2QuantErrorSq_eq_cvpErrorSq, ← l2QuantErrorSq_eq_cvpErrorSq]
  exact l2QuantErrorSq_eq_of_transpose_mul_self_eq hH s w z

/-- Linear isometry equivalence between column spans of two Hessian factors `X` and `X'` with
arbitrary row counts `m₁, m₂`, mapping every lattice basis column and target vector
correspondingly. -/
theorem exists_span_linearIsometryEquiv_of_transpose_mul_self_eq {m₁ m₂ c : ℕ}
    {X : Matrix (Fin m₁) (Fin c) ℝ} {X' : Matrix (Fin m₂) (Fin c) ℝ}
    (hH : Xᵀ * X = X'ᵀ * X') :
    ∃ e : Submodule.span ℝ (Set.range (matCol X)) ≃ₗᵢ[ℝ]
        Submodule.span ℝ (Set.range (matCol X')),
      (∀ (s : Fin c → ℝ) (j : Fin c),
        (e ⟨matCol (X * Matrix.diagonal s) j, by
          rw [matCol_mul_diagonal]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))⟩ :
          EuclideanSpace ℝ (Fin m₂)) = matCol (X' * Matrix.diagonal s) j) ∧
      (∀ w : Fin c → ℝ,
        (e ⟨X.toEuclideanLin (WithLp.toLp 2 w), by
          rw [toEuclideanLin_eq_sum_matCol]
          exact Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))⟩ :
          EuclideanSpace ℝ (Fin m₂)) = X'.toEuclideanLin (WithLp.toLp 2 w)) := by
  let hinner := inner_matCol_eq_of_transpose_mul_self_eq hH
  refine ⟨TauCeti.spanEquivOfInnerEq hinner, ?_, ?_⟩
  · intro s j
    have heq : (⟨matCol (X * Matrix.diagonal s) j, by
        rw [matCol_mul_diagonal]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))⟩ :
        Submodule.span ℝ (Set.range (matCol X))) =
        s j • ⟨matCol X j, Submodule.subset_span (Set.mem_range_self j)⟩ := by
      ext i; simp [matCol_mul_diagonal]
    rw [heq, map_smul, TauCeti.spanEquivOfInnerEq_apply]
    simp [matCol_mul_diagonal]
  · intro w
    have heq : (⟨X.toEuclideanLin (WithLp.toLp 2 w), by
        rw [toEuclideanLin_eq_sum_matCol]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))⟩ :
        Submodule.span ℝ (Set.range (matCol X))) =
        ∑ j : Fin c, w j • ⟨matCol X j, Submodule.subset_span (Set.mem_range_self j)⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      exact toEuclideanLin_eq_sum_matCol X w
    rw [heq, map_sum, toEuclideanLin_eq_sum_matCol]
    simp only [map_smul, TauCeti.spanEquivOfInnerEq_apply, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]

/-- Ambient orthogonal transformation (rotation and reflection) relating two equal-height Hessian
factors `X, X' : Matrix (Fin n) (Fin c) ℝ` with `Xᵀ * X = X'ᵀ * X'`, mapping both the lattice
basis and the target vector while preserving all CVP distances. -/
theorem exists_orthogonal_mul_eq_of_transpose_mul_self_eq {n c : ℕ}
    {X X' : Matrix (Fin n) (Fin c) ℝ} (hH : Xᵀ * X = X'ᵀ * X') :
    ∃ Q : Matrix.orthogonalGroup (Fin n) ℝ,
      (Q : Matrix (Fin n) (Fin n) ℝ) * X = X' ∧
      (∀ s : Fin c → ℝ,
        (Q : Matrix (Fin n) (Fin n) ℝ) * (X * Matrix.diagonal s) = X' * Matrix.diagonal s) ∧
      (∀ w : Fin c → ℝ,
        (Q : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (X.toEuclideanLin (WithLp.toLp 2 w)) =
          X'.toEuclideanLin (WithLp.toLp 2 w)) := by
  have hgram : Matrix.gram ℝ (matCol X) = Matrix.gram ℝ (matCol X') := by
    rw [gram_matCol, gram_matCol, hH]
  obtain ⟨e, he⟩ := TauCeti.gram_eq_iff_exists_linearIsometryEquiv.mp hgram
  obtain ⟨Q, hQ⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective e
  have hQX : (Q : Matrix (Fin n) (Fin n) ℝ) * X = X' := by
    ext i j
    have hcol : Matrix.UnitaryGroup.toLinearIsometryEquiv Q (matCol X j) = matCol X' j := by
      rw [hQ]; exact he j
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hcol
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] at hi
    simpa [matCol_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  refine ⟨Q, hQX, fun s ↦ by rw [← Matrix.mul_assoc, hQX], fun w ↦ by
    rw [toEuclideanLin_toLp_eq, toEuclideanLin_toLp_eq, toEuclideanLin_toLp_eq,
      Matrix.mulVec_mulVec, hQX]⟩

private lemma babaiNearestPlaneDown_map_linearIsometry {m₁ m₂ c : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin m₁))}
    (f : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m₂))
    {A : Matrix (Fin m₁) (Fin c) ℝ} {A' : Matrix (Fin m₂) (Fin c) ℝ}
    (a : Fin c → S) (ha₁ : ∀ j, (a j : EuclideanSpace ℝ (Fin m₁)) = matCol A j)
    (ha₂ : ∀ j, f (a j) = matCol A' j)
    (rnd : RoundingFn) :
    ∀ (k : ℕ) (hk : k ≤ c) (u : S) (z : Fin c → ℤ),
      (babaiNearestPlaneDown A (matrixOfCols (gramSchmidtNormedCol A)) rnd k hk
        ((u : EuclideanSpace ℝ (Fin m₁)), z)).2 =
      (babaiNearestPlaneDown A' (matrixOfCols (gramSchmidtNormedCol A')) rnd k hk
        (f u, z)).2 := by
  let ι : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m₁) := S.subtypeₗᵢ
  have hφ₁ : ∀ j, gramSchmidtNormedCol A j = ι (InnerProductSpace.gramSchmidtNormed ℝ a j) := by
    intro j
    rw [gramSchmidtNormedCol_def, gramSchmidtNormed_map_linearIsometry ι a j]
    congr 1; funext k; exact (ha₁ k).symm
  have hφ₂ : ∀ j, gramSchmidtNormedCol A' j = f (InnerProductSpace.gramSchmidtNormed ℝ a j) := by
    intro j
    rw [gramSchmidtNormedCol_def, gramSchmidtNormed_map_linearIsometry f a j]
    congr 1; funext k; exact (ha₂ k).symm
  intro k
  induction k with
  | zero => intro hk u z; simp
  | succ k ih =>
    intro hk u z
    simp only [babaiNearestPlaneDown_succ, babaiStep_def, matCol_matrixOfCols]
    let j : Fin c := ⟨k, hk⟩
    have hnum : ⟪gramSchmidtNormedCol A j, (u : EuclideanSpace ℝ (Fin m₁))⟫_ℝ =
        ⟪gramSchmidtNormedCol A' j, f u⟫_ℝ := by
      rw [hφ₁ j, hφ₂ j, f.inner_map_map]; exact ι.inner_map_map _ _
    have hden : ⟪gramSchmidtNormedCol A j, matCol A j⟫_ℝ =
        ⟪gramSchmidtNormedCol A' j, matCol A' j⟫_ℝ := by
      rw [hφ₁ j, hφ₂ j, ← ha₁ j, ← ha₂ j, f.inner_map_map]; exact ι.inner_map_map _ _
    set zj : ℤ := rnd (⟪gramSchmidtNormedCol A j, (u : EuclideanSpace ℝ (Fin m₁))⟫_ℝ /
      ⟪gramSchmidtNormedCol A j, matCol A j⟫_ℝ)
    have hzj : rnd (⟪gramSchmidtNormedCol A' j, f u⟫_ℝ /
        ⟪gramSchmidtNormedCol A' j, matCol A' j⟫_ℝ) = zj := by rw [← hnum, ← hden]
    rw [hzj]
    have hsub₁ : (u : EuclideanSpace ℝ (Fin m₁)) - (zj : ℝ) • matCol A j =
        ((u - (zj : ℝ) • a j : S) : EuclideanSpace ℝ (Fin m₁)) := by simp [ha₁ j]
    have hsub₂ : f u - (zj : ℝ) • matCol A' j = f (u - (zj : ℝ) • a j) := by
      rw [map_sub, map_smul, ha₂ j]
    rw [hsub₁, hsub₂]
    exact ih (Nat.le_of_lt hk) (u - (zj : ℝ) • a j) (Function.update z j zj)

/-- Gram-Schmidt column norms coincide for any two Hessian factors with `Xᵀ * X = X'ᵀ * X'`. -/
theorem norm_gramSchmidtUnnormCol_eq_of_transpose_mul_self_eq {m₁ m₂ c : ℕ}
    {X : Matrix (Fin m₁) (Fin c) ℝ} {X' : Matrix (Fin m₂) (Fin c) ℝ}
    (hH : Xᵀ * X = X'ᵀ * X') (j : Fin c) :
    ‖gramSchmidtUnnormCol X j‖ = ‖gramSchmidtUnnormCol X' j‖ := by
  let S := Submodule.span ℝ (Set.range (matCol X))
  let e := TauCeti.spanEquivOfInnerEq (inner_matCol_eq_of_transpose_mul_self_eq hH)
  let ι₁ : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m₁) := S.subtypeₗᵢ
  let f : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m₂) :=
    (Submodule.span ℝ (Set.range (matCol X'))).subtypeₗᵢ.comp e.toLinearIsometry
  let v : Fin c → S := fun k ↦ ⟨matCol X k, Submodule.subset_span (Set.mem_range_self k)⟩
  have hv₂ : f ∘ v = matCol X' := by
    funext k
    change (e (v k) : EuclideanSpace ℝ (Fin m₂)) = matCol X' k
    rw [TauCeti.spanEquivOfInnerEq_apply]
  rw [gramSchmidtUnnormCol_def, gramSchmidtUnnormCol_def, show matCol X = ι₁ ∘ v from rfl,
    ← hv₂, ← gramSchmidt_map_linearIsometry ι₁ v j, ← gramSchmidt_map_linearIsometry f v j,
    ι₁.norm_map, f.norm_map]

/-- Algorithmic invariance of Babai's nearest plane under Hessian factorization: for any two
factors `X, X'` with `Xᵀ * X = X'ᵀ * X'`, arbitrary scales `s`, weights `w`, integer matrix `T`,
and rounding function `rnd`, `babaiNearestPlane` produces the exact same integer vector. -/
theorem babaiNearestPlane_eq_of_transpose_mul_self_eq {m₁ m₂ c : ℕ}
    {X : Matrix (Fin m₁) (Fin c) ℝ} {X' : Matrix (Fin m₂) (Fin c) ℝ}
    (hH : Xᵀ * X = X'ᵀ * X') (s w : Fin c → ℝ) (T : Matrix (Fin c) (Fin c) ℤ)
    (rnd : RoundingFn) :
    babaiNearestPlane (X * Matrix.diagonal s) T rnd (X.toEuclideanLin (WithLp.toLp 2 w)) =
      babaiNearestPlane (X' * Matrix.diagonal s) T rnd (X'.toEuclideanLin (WithLp.toLp 2 w)) := by
  let S := Submodule.span ℝ (Set.range (matCol X))
  let e := TauCeti.spanEquivOfInnerEq (inner_matCol_eq_of_transpose_mul_self_eq hH)
  let f : S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m₂) :=
    (Submodule.span ℝ (Set.range (matCol X'))).subtypeₗᵢ.comp e.toLinearIsometry
  let v : Fin c → S := fun k ↦ ⟨matCol X k, Submodule.subset_span (Set.mem_range_self k)⟩
  have hfv : ∀ k, f (v k) = matCol X' k := fun k ↦ by
    change (e (v k) : EuclideanSpace ℝ (Fin m₂)) = matCol X' k
    rw [TauCeti.spanEquivOfInnerEq_apply]
  let M : Matrix (Fin c) (Fin c) ℝ := Matrix.diagonal s * T.map Int.cast
  let a : Fin c → S := fun j ↦ ∑ k : Fin c, M k j • v k
  let u : S := ∑ k : Fin c, w k • v k
  have ha₁ : ∀ j, (a j : EuclideanSpace ℝ (Fin m₁)) =
      matCol (X * Matrix.diagonal s * T.map Int.cast) j := fun j ↦ by
    rw [Matrix.mul_assoc, matCol_mul_eq_sum]; simp [a, v, M]
  have ha₂ : ∀ j, f (a j) = matCol (X' * Matrix.diagonal s * T.map Int.cast) j := fun j ↦ by
    rw [Matrix.mul_assoc, matCol_mul_eq_sum]; simp [a, M, hfv]
  have hu₁ : (u : EuclideanSpace ℝ (Fin m₁)) = X.toEuclideanLin (WithLp.toLp 2 w) := by
    rw [toEuclideanLin_eq_sum_matCol]; simp [u, v]
  have hu₂ : f u = X'.toEuclideanLin (WithLp.toLp 2 w) := by
    rw [toEuclideanLin_eq_sum_matCol]; simp [u, hfv]
  rw [babaiNearestPlane_def, babaiNearestPlane_def]
  dsimp only
  congr 1
  rw [← hu₁, ← hu₂]
  exact babaiNearestPlaneDown_map_linearIsometry f a ha₁ ha₂ rnd c le_rfl u 0

end HessianFactorizationInvariance

/-! ### Part 3: Babai's Nearest Plane Algorithm — Residual, Absolute, and Relative Error Bounds -/

section BabaiBounds

/-- Unnormalized Gram-Schmidt vector expressed via its normalized direction:
`ã_j = ⟪φ_j, a_j⟫ • φ_j`. -/
theorem gramSchmidtUnnormCol_eq_inner_smul_normed {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ)
    (j : Fin c) :
    gramSchmidtUnnormCol A j =
      ⟪gramSchmidtNormedCol A j, matCol A j⟫_ℝ • gramSchmidtNormedCol A j := by
  rw [gramSchmidtUnnormCol_def, gramSchmidtNormedCol_def,
    InnerProductSpace.inner_gramSchmidtNormed_eq_norm, InnerProductSpace.gramSchmidtNormed]
  simp only [RCLike.ofReal_real_eq_id, id_eq, smul_smul]
  by_cases h0 : ‖InnerProductSpace.gramSchmidt ℝ (matCol A) j‖ = 0
  · rw [norm_eq_zero.mp h0, smul_zero]
  · rw [mul_inv_cancel₀ h0, one_smul]

private lemma inner_gramSchmidtNormedCol_matCol_of_lt {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ)
    {i j : Fin c} (hij : i < j) :
    ⟪gramSchmidtNormedCol A j, matCol A i⟫_ℝ = 0 := by
  rw [gramSchmidtNormedCol_def, InnerProductSpace.gramSchmidtNormed, real_inner_smul_left,
    InnerProductSpace.gramSchmidt_inv_triangular ℝ (matCol A) hij, mul_zero]

private lemma inner_gramSchmidtNormedCol_matCol_self {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ)
    (j : Fin c) :
    ⟪gramSchmidtNormedCol A j, matCol A j⟫_ℝ = ‖gramSchmidtUnnormCol A j‖ := by
  rw [gramSchmidtNormedCol_def, gramSchmidtUnnormCol_def,
    InnerProductSpace.inner_gramSchmidtNormed_eq_norm]
  simp

private lemma norm_gramSchmidtUnnormCol_pos {n c : ℕ} {A : Matrix (Fin n) (Fin c) ℝ}
    (hA : LinearIndependent ℝ (matCol A)) (j : Fin c) :
    0 < ‖gramSchmidtUnnormCol A j‖ := by
  rw [gramSchmidtUnnormCol_def]
  exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero j hA)

private lemma babaiNearestPlaneDown_invariant {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ)
    (hA : LinearIndependent ℝ (matCol A)) (rnd : RoundingFn) :
    let φ := matrixOfCols (gramSchmidtNormedCol A)
    ∀ (k : ℕ) (hk : k ≤ c) (y₀ : EuclideanSpace ℝ (Fin n)) (z₀ : Fin c → ℤ),
      let res := babaiNearestPlaneDown A φ rnd k hk (y₀, z₀)
      (∀ j : Fin c, k ≤ j.val → res.2 j = z₀ j) ∧
      res.1 = y₀ - ∑ j ∈ Finset.univ.filter (fun j : Fin c ↦ j.val < k),
        (res.2 j : ℝ) • matCol A j ∧
      (∀ j : Fin c, j.val < k →
        let zeta := ⟪gramSchmidtNormedCol A j,
          y₀ - ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ j.val < m.val ∧ m.val < k),
            (res.2 m : ℝ) • matCol A m⟫_ℝ / ‖gramSchmidtUnnormCol A j‖
        res.2 j = rnd zeta ∧
        ⟪gramSchmidtNormedCol A j, res.1⟫_ℝ =
          (zeta - (res.2 j : ℝ)) * ‖gramSchmidtUnnormCol A j‖) := by
  intro φ k
  induction k with
  | zero =>
    intro hk y₀ z₀
    refine ⟨fun j _ ↦ by rw [babaiNearestPlaneDown_zero], ?_,
      fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    simp
  | succ k ih =>
    intro hk y₀ z₀
    simp only [babaiNearestPlaneDown_succ]
    let j₀ : Fin c := ⟨k, hk⟩
    let zeta₀ : ℝ := ⟪gramSchmidtNormedCol A j₀, y₀⟫_ℝ / ‖gramSchmidtUnnormCol A j₀‖
    let zj₀ : ℤ := rnd zeta₀
    let y₁ : EuclideanSpace ℝ (Fin n) := y₀ - (zj₀ : ℝ) • matCol A j₀
    let z₁ : Fin c → ℤ := Function.update z₀ j₀ zj₀
    have hstep : babaiStep A φ rnd j₀ (y₀, z₀) = (y₁, z₁) := by
      simp [babaiStep_def, φ, inner_gramSchmidtNormedCol_matCol_self, zeta₀, zj₀, y₁, z₁]
    rw [hstep]
    obtain ⟨hge, hres₁, hinner₁⟩ := ih (Nat.le_of_lt hk) y₁ z₁
    set res := babaiNearestPlaneDown A φ rnd k (Nat.le_of_lt hk) (y₁, z₁)
    have hzj₀ : res.2 j₀ = zj₀ := by rw [hge j₀ le_rfl]; simp [z₁]
    have hfilt_succ : Finset.univ.filter (fun j : Fin c ↦ j.val < k + 1) =
        insert j₀ (Finset.univ.filter (fun j : Fin c ↦ j.val < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, j₀]; omega
    have hj₀_not_mem : j₀ ∉ Finset.univ.filter (fun j : Fin c ↦ j.val < k) := by simp [j₀]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rw [hge j (Nat.le_of_succ_le hj)]
      have hne : j ≠ j₀ := by intro h; subst h; exact Nat.not_succ_le_self k hj
      simp [z₁, hne]
    · rw [hres₁, hfilt_succ, Finset.sum_insert hj₀_not_mem, hzj₀, sub_sub, add_comm]
    · intro j hj
      by_cases hjeq : j = j₀
      · subst hjeq
        have hempty :
            Finset.univ.filter (fun m : Fin c ↦ j₀.val < m.val ∧ m.val < k + 1) = ∅ := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and, j₀]; omega
        have hzeta_eq :
            ⟪gramSchmidtNormedCol A j₀,
              y₀ - ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ j₀.val < m.val ∧ m.val < k + 1),
                (res.2 m : ℝ) • matCol A m⟫_ℝ / ‖gramSchmidtUnnormCol A j₀‖ = zeta₀ := by
          rw [hempty, Finset.sum_empty, sub_zero]
        rw [hzeta_eq]
        refine ⟨hzj₀, ?_⟩
        rw [hres₁, inner_sub_right, inner_sum]
        have hsum0 : ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ m.val < k),
            ⟪gramSchmidtNormedCol A j₀, (res.2 m : ℝ) • matCol A m⟫_ℝ = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [real_inner_smul_right,
            inner_gramSchmidtNormedCol_matCol_of_lt A (Finset.mem_filter.mp hm).2, mul_zero]
        rw [hsum0, sub_zero, inner_sub_right, real_inner_smul_right,
          inner_gramSchmidtNormedCol_matCol_self, hzj₀]
        have hpos : ‖gramSchmidtUnnormCol A j₀‖ ≠ 0 :=
          ne_of_gt (norm_gramSchmidtUnnormCol_pos hA j₀)
        dsimp only [zeta₀]; field_simp [hpos]
      · have hjlt : j.val < k := by have : j.val ≠ k := fun h ↦ hjeq (Fin.ext h); omega
        have hfilt :
            Finset.univ.filter (fun m : Fin c ↦ j.val < m.val ∧ m.val < k + 1) =
              insert j₀ (Finset.univ.filter (fun m : Fin c ↦ j.val < m.val ∧ m.val < k)) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j₀]; omega
        have hj₀_not_mem' :
            j₀ ∉ Finset.univ.filter (fun m : Fin c ↦ j.val < m.val ∧ m.val < k) := by simp [j₀]
        have hvec :
            y₀ - ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ j.val < m.val ∧ m.val < k + 1),
              (res.2 m : ℝ) • matCol A m =
            y₁ - ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ j.val < m.val ∧ m.val < k),
              (res.2 m : ℝ) • matCol A m := by
          rw [hfilt, Finset.sum_insert hj₀_not_mem', hzj₀, sub_sub]
        rw [hvec]
        exact hinner₁ j hjlt

/-- Residual identity of `babaiNearestPlaneDown`: after all `c` steps from `(y, 0)`, the final
residual vector equals `y - A * z`. -/
theorem babaiNearestPlaneDown_residual {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ)
    (hA : LinearIndependent ℝ (matCol A)) (rnd : RoundingFn)
    (y : EuclideanSpace ℝ (Fin n)) :
    let φ := matrixOfCols (gramSchmidtNormedCol A)
    let res := babaiNearestPlaneDown A φ rnd c le_rfl (y, 0)
    res.1 = y - A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (res.2 j : ℝ))) := by
  intro φ res
  obtain ⟨_, hres, _⟩ := babaiNearestPlaneDown_invariant A hA rnd c le_rfl y 0
  have hfilt : Finset.univ.filter (fun j : Fin c ↦ j.val < c) = Finset.univ := by ext j; simp
  rw [toEuclideanLin_eq_sum_matCol]
  simpa [φ, res, hfilt] using hres

private lemma span_mem_eq_sum_gramSchmidtNormed {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Submodule.span ℝ (Set.range (matCol A))) :
    v = ∑ j : Fin c, ⟪gramSchmidtNormedCol A j, v⟫_ℝ • gramSchmidtNormedCol A j := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    simpa [gramSchmidtNormedCol_def] using
      (InnerProductSpace.gramSchmidt_sum_univ_eq (𝕜 := ℝ) (matCol A) k).symm
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_add_right, add_smul]
  | smul a x _ hx =>
    conv_lhs => rw [hx]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, smul_smul]

private lemma norm_sq_sum_orthonormal {n c : ℕ} {e : Fin c → EuclideanSpace ℝ (Fin n)}
    (he : Orthonormal ℝ e) (s : Finset (Fin c)) (a : Fin c → ℝ) :
    ‖∑ j ∈ s, a j • e j‖ ^ 2 = ∑ j ∈ s, a j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_left, real_inner_smul_right, inner_orthonormal_self he j, mul_one, sq]
  · intro k _ hkj
    rw [real_inner_smul_left, real_inner_smul_right, he.2 hkj.symm, mul_zero, mul_zero]
  · intro hnot; exact absurd hj hnot

/-- Babai's absolute error bound (with nearest-integer rounding `round`): for a basis `A` with
linearly independent columns and any target `y ∈ span(A)`, the squared residual is at most
`(1 / 4) * ∑ j, ‖ã_j‖^2 = (1 / 4) * ∑ j, ⟪φ_j, a_j⟫^2`. -/
theorem babaiNearestPlane_abs_error_bound {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (T : Matrix (Fin c) (Fin c) ℤ)
    (hA : LinearIndependent ℝ (matCol (B * T.map Int.cast)))
    {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Submodule.span ℝ (Set.range (matCol (B * T.map Int.cast)))) :
    let A := B * T.map Int.cast
    let z := babaiNearestPlane B T round y
    ‖B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z j : ℝ))) - y‖ ^ 2 ≤
      (1 / 4 : ℝ) * ∑ j : Fin c, ‖gramSchmidtUnnormCol A j‖ ^ 2 ∧
    (1 / 4 : ℝ) * ∑ j : Fin c, ‖gramSchmidtUnnormCol A j‖ ^ 2 =
      (1 / 4 : ℝ) * ∑ j : Fin c, ⟪gramSchmidtNormedCol A j, matCol A j⟫_ℝ ^ 2 := by
  intro A z
  let φ := matrixOfCols (gramSchmidtNormedCol A)
  set res := babaiNearestPlaneDown A φ round c le_rfl (y, 0)
  have hBz : B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z j : ℝ))) =
      A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (res.2 j : ℝ))) := by
    rw [show z = T *ᵥ res.2 from babaiNearestPlane_def B T round y]
    exact toEuclideanLin_mul_intCast_mulVec B T res.2
  have hres := babaiNearestPlaneDown_residual A hA round y
  have hmem : res.1 ∈ Submodule.span ℝ (Set.range (matCol A)) := by
    rw [hres, toEuclideanLin_eq_sum_matCol]
    exact Submodule.sub_mem _ hy (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))
  have hortho := orthonormal_gramSchmidtNormedCol hA
  have hnorm_sq : ‖res.1‖ ^ 2 = ∑ j : Fin c, ⟪gramSchmidtNormedCol A j, res.1⟫_ℝ ^ 2 := by
    conv_lhs => rw [span_mem_eq_sum_gramSchmidtNormed A hmem]
    exact norm_sq_sum_orthonormal hortho Finset.univ _
  obtain ⟨_, _, hinner⟩ := babaiNearestPlaneDown_invariant A hA round c le_rfl y 0
  refine ⟨?_, ?_⟩
  · rw [hBz, norm_sub_rev, ← hres, hnorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨hzj, hcoeff⟩ := hinner j j.isLt
    rw [hcoeff, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_quarter_of_abs_le_half (by rw [hzj]; exact abs_sub_round _)) (sq_nonneg _)
  · congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_gramSchmidtNormedCol_matCol_self]

private lemma gramSchmidtNormedCol_mem_span {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) (j : Fin c) :
    gramSchmidtNormedCol A j ∈ Submodule.span ℝ (Set.range (matCol A)) := by
  rw [gramSchmidtNormedCol_def, InnerProductSpace.gramSchmidtNormed]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact Submodule.smul_mem _ _ (Submodule.span_mono (Set.image_subset_range _ _)
    (InnerProductSpace.gramSchmidt_mem_span (𝕜 := ℝ) (matCol A) (le_refl j)))

private lemma babaiNearestPlaneDown_add_orthogonal {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ)
    (rnd : RoundingFn) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ (Submodule.span ℝ (Set.range (matCol A)))ᗮ) :
    let φ := matrixOfCols (gramSchmidtNormedCol A)
    ∀ (k : ℕ) (hk : k ≤ c) (u : EuclideanSpace ℝ (Fin n)) (z₀ : Fin c → ℤ),
      let res := babaiNearestPlaneDown A φ rnd k hk (u, z₀)
      babaiNearestPlaneDown A φ rnd k hk (u + w, z₀) = (res.1 + w, res.2) := by
  intro φ k
  induction k with
  | zero =>
    intro hk u z₀
    simp
  | succ k ih =>
    intro hk u z₀
    simp only [babaiNearestPlaneDown_succ]
    let j : Fin c := ⟨k, hk⟩
    have horth : ⟪gramSchmidtNormedCol A j, w⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ w).mp hw _ (gramSchmidtNormedCol_mem_span A j)
    have hstep : babaiStep A φ rnd j (u + w, z₀) =
        ((babaiStep A φ rnd j (u, z₀)).1 + w, (babaiStep A φ rnd j (u, z₀)).2) := by
      simp only [babaiStep_def, φ, matCol_matrixOfCols, inner_add_right, horth, add_zero]
      exact Prod.ext (add_sub_right_comm u w _) rfl
    rw [hstep]
    exact ih (Nat.le_of_lt hk) _ _

/-- Unconditional Babai nearest-plane error bound for an arbitrary target `y`: the output integer
vector depends on `y` only through its orthogonal projection onto `span(A)`, and the squared
residual decomposes orthogonally into the in-span rounding error (bounded by
`(1 / 4) * ∑ j, ‖ã_j‖^2`) plus `‖Proj_{span(A)ᗮ}(y)‖^2`. -/
theorem babaiNearestPlane_abs_error_bound_general {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (T : Matrix (Fin c) (Fin c) ℤ)
    (hA : LinearIndependent ℝ (matCol (B * T.map Int.cast)))
    (y : EuclideanSpace ℝ (Fin n)) :
    let A := B * T.map Int.cast
    let S := Submodule.span ℝ (Set.range (matCol A))
    let z := babaiNearestPlane B T round y
    babaiNearestPlane B T round y = babaiNearestPlane B T round (S.starProjection y) ∧
    ‖B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z j : ℝ))) - y‖ ^ 2 ≤
      (1 / 4 : ℝ) * ∑ j : Fin c, ‖gramSchmidtUnnormCol A j‖ ^ 2 +
        ‖Sᗮ.starProjection y‖ ^ 2 := by
  intro A S z
  let φ := matrixOfCols (gramSchmidtNormedCol A)
  have hy_decomp : S.starProjection y + Sᗮ.starProjection y = y :=
    Submodule.starProjection_add_starProjection_orthogonal y
  have hw_orth : Sᗮ.starProjection y ∈ Sᗮ := Submodule.starProjection_apply_mem Sᗮ y
  have hproj_eq : babaiNearestPlane B T round y =
      babaiNearestPlane B T round (S.starProjection y) := by
    rw [babaiNearestPlane_def, babaiNearestPlane_def]
    dsimp only
    congr 1
    conv_lhs => rw [← hy_decomp]
    rw [babaiNearestPlaneDown_add_orthogonal A round hw_orth c le_rfl (S.starProjection y) 0]
  refine ⟨hproj_eq, ?_⟩
  let zProj := babaiNearestPlane B T round (S.starProjection y)
  have hz_eq : z = zProj := hproj_eq
  let bz := B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (zProj j : ℝ)))
  have hbz_mem : bz ∈ S := by
    let resProj := babaiNearestPlaneDown A φ round c le_rfl (S.starProjection y, 0)
    have hBzA : bz = A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (resProj.2 j : ℝ))) := by
      dsimp only [bz]
      rw [show zProj = T *ᵥ resProj.2 from babaiNearestPlane_def B T round (S.starProjection y)]
      exact toEuclideanLin_mul_intCast_mulVec B T _
    rw [hBzA, toEuclideanLin_eq_sum_matCol]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hsub_mem : bz - S.starProjection y ∈ S :=
    Submodule.sub_mem _ hbz_mem (Submodule.starProjection_apply_mem S y)
  have horth_inner : ⟪bz - S.starProjection y, Sᗮ.starProjection y⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal S _).mp hw_orth _ hsub_mem
  have hsplit : bz - y = (bz - S.starProjection y) - Sᗮ.starProjection y := by
    conv_lhs => rw [← hy_decomp]
    abel
  have hpyth : ‖bz - y‖ ^ 2 = ‖bz - S.starProjection y‖ ^ 2 + ‖Sᗮ.starProjection y‖ ^ 2 := by
    rw [hsplit, norm_sub_sq_real, horth_inner, mul_zero, sub_zero]
  have hin_span :=
    (babaiNearestPlane_abs_error_bound B T hA (Submodule.starProjection_apply_mem S y)).1
  rw [hz_eq]
  change ‖bz - y‖ ^ 2 ≤ _
  linarith [hpyth, hin_span]

/-- Unconditional Babai nearest-plane absolute error bound in the square full-rank case (`n = c`):
every target `y : EuclideanSpace ℝ (Fin c)` satisfies the `(1 / 4) * ∑ j, ‖ã_j‖^2` bound. -/
theorem babaiNearestPlane_abs_error_bound_sq {c : ℕ} (B : Matrix (Fin c) (Fin c) ℝ)
    (T : Matrix (Fin c) (Fin c) ℤ)
    (hA : LinearIndependent ℝ (matCol (B * T.map Int.cast)))
    (y : EuclideanSpace ℝ (Fin c)) :
    ‖B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (babaiNearestPlane B T round y j : ℝ))) - y‖ ^ 2 ≤
      (1 / 4 : ℝ) * ∑ j : Fin c, ‖gramSchmidtUnnormCol (B * T.map Int.cast) j‖ ^ 2 := by
  have htop : Submodule.span ℝ (Set.range (matCol (B * T.map Int.cast))) = ⊤ :=
    hA.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  exact (babaiNearestPlane_abs_error_bound B T hA (htop.symm ▸ Submodule.mem_top)).1

/-- Rectangular counterexample (`n = 2, c = 1`) showing that when `c < n` and `y ∉ span(B)`, the
squared residual of Babai's nearest plane algorithm strictly exceeds
`(1 / 4) * ∑ j, ‖ã_j‖^2` due to the nonzero orthogonal component `Proj_{span(A)ᗮ}(y)`. -/
theorem babaiNearestPlane_abs_error_counterexample_rect :
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let T : Matrix (Fin 1) (Fin 1) ℤ := 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    1 ≤ 2 ∧
    IsUnit T.det ∧
    LinearIndependent ℝ (matCol B) ∧
    LinearIndependent ℝ (matCol (B * T.map Int.cast)) ∧
    (1 / 4 : ℝ) * ∑ j : Fin 1, ‖gramSchmidtUnnormCol (B * T.map Int.cast) j‖ ^ 2 <
      ‖B.toEuclideanLin (WithLp.toLp 2
          (fun j ↦ (babaiNearestPlane B T round y j : ℝ))) - y‖ ^ 2 := by
  intro B T y
  have hBT : B * T.map Int.cast = B := by rw [map_intCast_one, Matrix.mul_one]
  have hB_li : LinearIndependent ℝ (matCol B) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 = 0 := by
      simpa [Fin.sum_univ_one, B, matCol_apply] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    intro j; fin_cases j; exact h0
  have hlhs : (1 / 4 : ℝ) * ∑ j : Fin 1, ‖gramSchmidtUnnormCol (B * T.map Int.cast) j‖ ^ 2 =
      1 / 4 := by
    have hgs0 : InnerProductSpace.gramSchmidt ℝ (matCol B) 0 = matCol B 0 :=
      InnerProductSpace.gramSchmidt_eq_self_of_inner_eq_zero
        (fun j hj ↦ absurd hj (Fin.not_lt_zero j))
    rw [hBT, Fin.sum_univ_one, gramSchmidtUnnormCol_def, hgs0, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [B, matCol_apply]
  let z := babaiNearestPlane B T round y
  have hrhs : (1 : ℝ) ≤
      ‖B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z j : ℝ))) - y‖ ^ 2 := by
    rw [toEuclideanLin_toLp_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h1 : (WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ)) - y) 1 = -1 := by
      simp [B, y, dotProduct]
    have h0 : 0 ≤ ‖(WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ)) - y) 0‖ ^ 2 := sq_nonneg _
    rw [h1]
    norm_num at h0 ⊢
    linarith
  refine ⟨by decide, by simp [T], hB_li, by rw [hBT]; exact hB_li, ?_⟩
  linarith [hlhs, hrhs]

/-- Tightness of Babai's absolute error bound: equality is attained at the hyper-cuboid corner
`y = ∑ j, (-1/2) • ã_j ∈ span(A)`. -/
theorem babaiNearestPlane_abs_error_tight {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (T : Matrix (Fin c) (Fin c) ℤ)
    (hA : LinearIndependent ℝ (matCol (B * T.map Int.cast))) :
    let A := B * T.map Int.cast
    let y : EuclideanSpace ℝ (Fin n) :=
      ∑ j : Fin c, (-(1 / 2 : ℝ)) • gramSchmidtUnnormCol A j
    y ∈ Submodule.span ℝ (Set.range (matCol A)) ∧
      babaiNearestPlane B T round y = 0 ∧
      ‖B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (babaiNearestPlane B T round y j : ℝ))) - y‖ ^ 2 =
        (1 / 4 : ℝ) * ∑ j : Fin c, ‖gramSchmidtUnnormCol A j‖ ^ 2 := by
  intro A y
  let φ := matrixOfCols (gramSchmidtNormedCol A)
  have hortho := orthonormal_gramSchmidtNormedCol hA
  have hy_eq : y = ∑ j : Fin c,
      (-(1 / 2 : ℝ) * ‖gramSchmidtUnnormCol A j‖) • gramSchmidtNormedCol A j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs =>
      rw [gramSchmidtUnnormCol_eq_inner_smul_normed, inner_gramSchmidtNormedCol_matCol_self]
    rw [smul_smul]
  have hy_mem : y ∈ Submodule.span ℝ (Set.range (matCol A)) := by
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    rw [gramSchmidtUnnormCol_def]
    exact Submodule.span_mono (Set.image_subset_range _ _)
      (InnerProductSpace.gramSchmidt_mem_span (𝕜 := ℝ) (matCol A) (le_refl j))
  have hinner_y : ∀ j : Fin c,
      ⟪gramSchmidtNormedCol A j, y⟫_ℝ = -(1 / 2 : ℝ) * ‖gramSchmidtUnnormCol A j‖ := by
    intro j
    rw [hy_eq, inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_right, inner_orthonormal_self hortho j, mul_one]
    · intro k _ hkj; rw [real_inner_smul_right, hortho.2 hkj.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hdown : ∀ (k : ℕ) (hk : k ≤ c),
      babaiNearestPlaneDown A φ round k hk (y, 0) = (y, 0) := by
    intro k
    induction k with
    | zero => intro hk; exact babaiNearestPlaneDown_zero A φ round hk (y, 0)
    | succ k ih =>
      intro hk
      rw [babaiNearestPlaneDown_succ]
      have hstep : babaiStep A φ round ⟨k, hk⟩ (y, 0) = (y, 0) := by
        rw [babaiStep_def]
        have hpos : ‖gramSchmidtUnnormCol A ⟨k, hk⟩‖ ≠ 0 :=
          ne_of_gt (norm_gramSchmidtUnnormCol_pos hA ⟨k, hk⟩)
        have hzeta : ⟪matCol φ ⟨k, hk⟩, y⟫_ℝ / ⟪matCol φ ⟨k, hk⟩, matCol A ⟨k, hk⟩⟫_ℝ =
            -(1 / 2 : ℝ) := by
          simp only [φ, matCol_matrixOfCols, hinner_y, inner_gramSchmidtNormedCol_matCol_self]
          field_simp [hpos]
        have hround : round (-(1 / 2 : ℝ)) = 0 := by rw [round_eq]; norm_num
        simp only [hzeta, hround, Int.cast_zero, zero_smul, sub_zero]
        ext i <;> simp [Function.update]
      rw [hstep]
      exact ih (Nat.le_of_lt hk)
  have hbabai0 : babaiNearestPlane B T round y = 0 := by
    rw [babaiNearestPlane_def]
    dsimp only
    change T *ᵥ (babaiNearestPlaneDown A φ round c le_rfl (y, 0)).2 = 0
    rw [hdown c le_rfl]
    simp
  refine ⟨hy_mem, hbabai0, ?_⟩
  rw [hbabai0]
  have hzero : (WithLp.toLp 2 (fun j : Fin c ↦ ((0 : Fin c → ℤ) j : ℝ))) = 0 := by ext j; simp
  rw [hzero, map_zero, zero_sub, norm_neg, hy_eq, norm_sq_sum_orthonormal hortho Finset.univ,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Babai's relative error approximation factor `γ` associated with a reduced basis `A`. -/
noncomputable def babaiRelFactor {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) : ℝ :=
  Real.sqrt (1 + ⨆ j : Fin c,
    (∑ i ∈ Finset.Iic j, ‖gramSchmidtUnnormCol A i‖ ^ 2) / ‖gramSchmidtUnnormCol A j‖ ^ 2)

/-- Definitional expansion of `babaiRelFactor`. -/
theorem babaiRelFactor_def {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) :
    babaiRelFactor A =
      Real.sqrt (1 + ⨆ j : Fin c,
        (∑ i ∈ Finset.Iic j, ‖gramSchmidtUnnormCol A i‖ ^ 2) /
          ‖gramSchmidtUnnormCol A j‖ ^ 2) := by
  rfl

/-- Lower bound `1 ≤ babaiRelFactor A`. -/
theorem one_le_babaiRelFactor {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) :
    1 ≤ babaiRelFactor A := by
  rw [babaiRelFactor_def]
  have hnonneg : 0 ≤ ⨆ j : Fin c,
      (∑ i ∈ Finset.Iic j, ‖gramSchmidtUnnormCol A i‖ ^ 2) / ‖gramSchmidtUnnormCol A j‖ ^ 2 := by
    by_cases hc : c = 0
    · subst hc; simp
    · have : Nonempty (Fin c) := ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
      exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, Nat.pos_of_ne_zero hc⟩
        (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt (by linarith)

/-- Babai's relative error bound (with nearest-integer rounding `round` and unimodular `T`): for
any target vector `y : EuclideanSpace ℝ (Fin n)` and any integer vector `z' : Fin c → ℤ`,
`‖B * z - y‖ ≤ babaiRelFactor (B * T) * ‖B * z' - y‖`. -/
theorem babaiNearestPlane_rel_error_bound {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (T : Matrix (Fin c) (Fin c) ℤ) (hT : IsUnit T.det)
    (hA : LinearIndependent ℝ (matCol (B * T.map Int.cast)))
    (y : EuclideanSpace ℝ (Fin n)) (z' : Fin c → ℤ) :
    let A := B * T.map Int.cast
    let z := babaiNearestPlane B T round y
    ‖B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z j : ℝ))) - y‖ ≤
      babaiRelFactor A * ‖B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z' j : ℝ))) - y‖ := by
  intro A z
  let φ := matrixOfCols (gramSchmidtNormedCol A)
  set res := babaiNearestPlaneDown A φ round c le_rfl (y, 0)
  have hBz : B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z j : ℝ))) =
      A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (res.2 j : ℝ))) := by
    rw [show z = T *ᵥ res.2 from babaiNearestPlane_def B T round y]
    exact toEuclideanLin_mul_intCast_mulVec B T res.2
  let zA' : Fin c → ℤ := T⁻¹ *ᵥ z'
  have hTzA' : T *ᵥ zA' = z' := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T hT, Matrix.one_mulVec]
  have hBz' : B.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (z' j : ℝ))) =
      A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (zA' j : ℝ))) := by
    rw [← hTzA']; exact toEuclideanLin_mul_intCast_mulVec B T zA'
  rw [hBz, hBz']
  by_cases heq : zA' = res.2
  · rw [heq]; exact le_mul_of_one_le_left (norm_nonneg _) (one_le_babaiRelFactor A)
  · have hne : (Finset.univ.filter (fun i : Fin c ↦ zA' i ≠ res.2 i)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply heq; funext i; by_contra hi
      have hm : i ∈ Finset.univ.filter (fun j : Fin c ↦ zA' j ≠ res.2 j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hempty] at hm; exact Finset.notMem_empty i hm
    let k : Fin c := (Finset.univ.filter (fun i : Fin c ↦ zA' i ≠ res.2 i)).max' hne
    have hk_ne : zA' k ≠ res.2 k := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hgt_eq : ∀ m : Fin c, k < m → zA' m = res.2 m := fun m hm ↦ by
      by_contra hne_m
      have hle : m ≤ k := Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne_m⟩)
      exact not_lt_of_ge hle hm
    have hres := babaiNearestPlaneDown_residual A hA round y
    have hortho := orthonormal_gramSchmidtNormedCol hA
    let v : EuclideanSpace ℝ (Fin n) :=
      ∑ i ∈ Finset.Iic k, ⟪gramSchmidtNormedCol A i, res.1⟫_ℝ • gramSchmidtNormedCol A i
    let u_perp : EuclideanSpace ℝ (Fin n) := res.1 - v
    have hu_orth_φ : ∀ i ∈ Finset.Iic k, ⟪gramSchmidtNormedCol A i, u_perp⟫_ℝ = 0 := by
      intro i hi
      simp only [u_perp, v, inner_sub_right, inner_sum]
      rw [Finset.sum_eq_single i]
      · rw [real_inner_smul_right, inner_orthonormal_self hortho i, mul_one, sub_self]
      · intro m _ hmi; rw [real_inner_smul_right, hortho.2 hmi.symm, mul_zero]
      · intro hnot; exact absurd hi hnot
    have hu_orth_v : ⟪u_perp, v⟫_ℝ = 0 := by
      simp only [v, inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [real_inner_smul_right, real_inner_comm _ u_perp, hu_orth_φ i hi, mul_zero]
    have hnorm_res_sq : ‖res.1‖ ^ 2 = ‖u_perp‖ ^ 2 + ‖v‖ ^ 2 := by
      have hdecomp : res.1 = u_perp + v := by simp [u_perp]
      rw [hdecomp, norm_add_sq_real, hu_orth_v, mul_zero, add_zero]
    obtain ⟨_, _, hinner⟩ := babaiNearestPlaneDown_invariant A hA round c le_rfl y 0
    have hnorm_v_le :
        ‖v‖ ^ 2 ≤ (1 / 4 : ℝ) * ∑ i ∈ Finset.Iic k, ‖gramSchmidtUnnormCol A i‖ ^ 2 := by
      rw [norm_sq_sum_orthonormal hortho (Finset.Iic k), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      obtain ⟨hzi, hcoeff⟩ := hinner i i.isLt
      rw [hcoeff, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_quarter_of_abs_le_half (by rw [hzi]; exact abs_sub_round _)) (sq_nonneg _)
    let diff : EuclideanSpace ℝ (Fin n) :=
      ∑ i ∈ Finset.Iic k, ((res.2 i : ℝ) - (zA' i : ℝ)) • matCol A i
    have hyz'_eq :
        y - A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (zA' j : ℝ))) = u_perp + (v + diff) := by
      have hdiff_all :
          A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (res.2 j : ℝ))) -
            A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (zA' j : ℝ))) = diff := by
        rw [toEuclideanLin_eq_sum_matCol, toEuclideanLin_eq_sum_matCol, ← Finset.sum_sub_distrib]
        simp_rw [← sub_smul]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        rw [hgt_eq i (not_le.mp (by simpa [Finset.mem_Iic] using hi)), sub_self, zero_smul]
      have hsum : y - A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (zA' j : ℝ))) = res.1 + diff := by
        rw [hres, ← hdiff_all]; abel
      rw [hsum]; simp only [u_perp]; abel
    have hu_orth_col : ∀ i ∈ Finset.Iic k, ⟪u_perp, matCol A i⟫_ℝ = 0 := by
      intro i hi
      rw [← InnerProductSpace.gramSchmidt_sum_Iic_eq (𝕜 := ℝ) (matCol A) i, inner_sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmk : m ∈ Finset.Iic k :=
        Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hm).trans (Finset.mem_Iic.mp hi))
      rw [real_inner_smul_right, ← gramSchmidtNormedCol_def, real_inner_comm _ u_perp,
        hu_orth_φ m hmk, mul_zero]
    have hu_orth_diff : ⟪u_perp, diff⟫_ℝ = 0 := by
      simp only [diff, inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [real_inner_smul_right, hu_orth_col i hi, mul_zero]
    have hnorm_z'_sq :
        ‖y - A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (zA' j : ℝ)))‖ ^ 2 =
          ‖u_perp‖ ^ 2 + ‖v + diff‖ ^ 2 := by
      rw [hyz'_eq, norm_add_sq_real, inner_add_right, hu_orth_v, hu_orth_diff, add_zero,
        mul_zero, add_zero]
    obtain ⟨hzk, hcoeff_k⟩ := hinner k k.isLt
    set zeta_k := ⟪gramSchmidtNormedCol A k,
      y - ∑ m ∈ Finset.univ.filter (fun m : Fin c ↦ k.val < m.val ∧ m.val < c),
        (res.2 m : ℝ) • matCol A m⟫_ℝ / ‖gramSchmidtUnnormCol A k‖
    have hproj_k : ⟪gramSchmidtNormedCol A k, v + diff⟫_ℝ =
        (zeta_k - (zA' k : ℝ)) * ‖gramSchmidtUnnormCol A k‖ := by
      have hv_k : ⟪gramSchmidtNormedCol A k, v⟫_ℝ = ⟪gramSchmidtNormedCol A k, res.1⟫_ℝ := by
        simp only [v, inner_sum]
        rw [Finset.sum_eq_single k]
        · rw [real_inner_smul_right, inner_orthonormal_self hortho k, mul_one]
        · intro m _ hmk; rw [real_inner_smul_right, hortho.2 hmk.symm, mul_zero]
        · intro hnot; exact absurd (Finset.mem_Iic.mpr le_rfl) hnot
      have hdiff_k : ⟪gramSchmidtNormedCol A k, diff⟫_ℝ =
          ((res.2 k : ℝ) - (zA' k : ℝ)) * ‖gramSchmidtUnnormCol A k‖ := by
        simp only [diff, inner_sum]
        rw [Finset.sum_eq_single k]
        · rw [real_inner_smul_right, inner_gramSchmidtNormedCol_matCol_self]
        · intro i hi hik
          rw [real_inner_smul_right,
            inner_gramSchmidtNormedCol_matCol_of_lt A (lt_of_le_of_ne (Finset.mem_Iic.mp hi) hik),
            mul_zero]
        · intro hnot; exact absurd (Finset.mem_Iic.mpr le_rfl) hnot
      rw [inner_add_right, hv_k, hcoeff_k, hdiff_k]; ring
    have hvdiff_ge : (1 / 4 : ℝ) * ‖gramSchmidtUnnormCol A k‖ ^ 2 ≤ ‖v + diff‖ ^ 2 := by
      have hcs : ⟪gramSchmidtNormedCol A k, v + diff⟫_ℝ ^ 2 ≤ ‖v + diff‖ ^ 2 := by
        have h := abs_real_inner_le_norm (gramSchmidtNormedCol A k) (v + diff)
        rw [hortho.1 k, one_mul] at h
        nlinarith [sq_abs ⟪gramSchmidtNormedCol A k, v + diff⟫_ℝ,
          abs_nonneg ⟪gramSchmidtNormedCol A k, v + diff⟫_ℝ, norm_nonneg (v + diff)]
      have hsq_half := quarter_le_sq_of_half_le_abs
        (half_le_abs_sub_of_ne_round zeta_k (by rw [← hzk]; exact hk_ne))
      calc (1 / 4 : ℝ) * ‖gramSchmidtUnnormCol A k‖ ^ 2
          ≤ (zeta_k - (zA' k : ℝ)) ^ 2 * ‖gramSchmidtUnnormCol A k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsq_half (sq_nonneg _)
        _ = ⟪gramSchmidtNormedCol A k, v + diff⟫_ℝ ^ 2 := by rw [hproj_k, mul_pow]
        _ ≤ ‖v + diff‖ ^ 2 := hcs
    let R : ℝ := ⨆ j : Fin c,
      (∑ i ∈ Finset.Iic j, ‖gramSchmidtUnnormCol A i‖ ^ 2) / ‖gramSchmidtUnnormCol A j‖ ^ 2
    have hRk : (∑ i ∈ Finset.Iic k, ‖gramSchmidtUnnormCol A i‖ ^ 2) /
        ‖gramSchmidtUnnormCol A k‖ ^ 2 ≤ R :=
      le_ciSup (f := fun j : Fin c ↦
        (∑ i ∈ Finset.Iic j, ‖gramSchmidtUnnormCol A i‖ ^ 2) / ‖gramSchmidtUnnormCol A j‖ ^ 2)
        (Set.finite_range _).bddAbove k
    have hR_nonneg : 0 ≤ R :=
      le_trans (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)) hRk
    have hsum_le :
        (1 / 4 : ℝ) * ∑ i ∈ Finset.Iic k, ‖gramSchmidtUnnormCol A i‖ ^ 2 ≤
          R * ((1 / 4 : ℝ) * ‖gramSchmidtUnnormCol A k‖ ^ 2) := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos (norm_gramSchmidtUnnormCol_pos hA k))).mp hRk
      linarith
    have hsq_bound :
        ‖A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (res.2 j : ℝ))) - y‖ ^ 2 ≤
          (1 + R) * ‖A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (zA' j : ℝ))) - y‖ ^ 2 := by
      rw [norm_sub_rev, norm_sub_rev (A.toEuclideanLin _), ← hres, hnorm_res_sq, hnorm_z'_sq]
      nlinarith [sq_nonneg ‖u_perp‖, hnorm_v_le, hsum_le, hvdiff_ge, hR_nonneg]
    have hfactor_sq : babaiRelFactor A ^ 2 = 1 + R := Real.sq_sqrt (by linarith)
    rw [← hfactor_sq, ← mul_pow] at hsq_bound
    exact le_of_sq_le_sq hsq_bound
      (mul_nonneg (le_trans zero_le_one (one_le_babaiRelFactor A)) (norm_nonneg _))

/-- Optimal CVP form of Babai's relative error bound: the squared CVP error of Babai's output is
at most `(babaiRelFactor (B * T)) ^ 2` times the optimal CVP squared distance over `ℤ^c`. -/
theorem babaiNearestPlane_rel_error_optimalSq {n c : ℕ} (B : Matrix (Fin n) (Fin c) ℝ)
    (T : Matrix (Fin c) (Fin c) ℤ) (hT : IsUnit T.det)
    (hA : LinearIndependent ℝ (matCol (B * T.map Int.cast)))
    (y : EuclideanSpace ℝ (Fin n)) :
    cvpErrorSq B y (babaiNearestPlane B T round y) ≤
      babaiRelFactor (B * T.map Int.cast) ^ 2 * cvpOptimalSq B y Set.univ := by
  let γ := babaiRelFactor (B * T.map Int.cast)
  have hγ_pos : 0 < γ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_babaiRelFactor _))
  rw [← div_le_iff₀' hγ_pos, cvpOptimalSq_def]
  refine le_csInf ⟨cvpErrorSq B y 0, 0, fun _ ↦ Set.mem_univ _, rfl⟩ ?_
  rintro val ⟨z', _, rfl⟩
  rw [div_le_iff₀' hγ_pos, cvpErrorSq_def, cvpErrorSq_def, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (babaiNearestPlane_rel_error_bound B T hT hA y z') 2

/-- Upper bound on Babai's relative error factor in terms of pairwise Gram-Schmidt norm ratios:
`babaiRelFactor A ≤ √(c + 1) * max_{j' ≤ j} (‖ã_{j'}‖ / ‖ã_j‖)` for `0 < c`. -/
theorem babai_rel_factor_le {n c : ℕ} (hc : 0 < c) {A : Matrix (Fin n) (Fin c) ℝ}
    (hA : LinearIndependent ℝ (matCol A)) :
    babaiRelFactor A ≤
      Real.sqrt ((c : ℝ) + 1) *
        ⨆ p : {p : Fin c × Fin c // p.1 ≤ p.2},
          ‖gramSchmidtUnnormCol A p.1.1‖ / ‖gramSchmidtUnnormCol A p.1.2‖ := by
  let ratio : {p : Fin c × Fin c // p.1 ≤ p.2} → ℝ :=
    fun p ↦ ‖gramSchmidtUnnormCol A p.1.1‖ / ‖gramSchmidtUnnormCol A p.1.2‖
  let M : ℝ := ⨆ p : {p : Fin c × Fin c // p.1 ≤ p.2}, ratio p
  have hM_ge_one : 1 ≤ M := by
    let p₀ : {p : Fin c × Fin c // p.1 ≤ p.2} := ⟨(⟨0, hc⟩, ⟨0, hc⟩), le_rfl⟩
    have hpos0 : ‖gramSchmidtUnnormCol A ⟨0, hc⟩‖ ≠ 0 :=
      ne_of_gt (norm_gramSchmidtUnnormCol_pos hA ⟨0, hc⟩)
    calc (1 : ℝ) = ratio p₀ := (div_self hpos0).symm
      _ ≤ M := le_ciSup (f := ratio) (Set.finite_range ratio).bddAbove p₀
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM_ge_one
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  have hsup_le :
      ⨆ j : Fin c,
        (∑ i ∈ Finset.Iic j, ‖gramSchmidtUnnormCol A i‖ ^ 2) /
          ‖gramSchmidtUnnormCol A j‖ ^ 2 ≤ (c : ℝ) * M ^ 2 := by
    refine ciSup_le fun j ↦ ?_
    rw [Finset.sum_div]
    have hterm : ∀ i ∈ Finset.Iic j,
        ‖gramSchmidtUnnormCol A i‖ ^ 2 / ‖gramSchmidtUnnormCol A j‖ ^ 2 ≤ M ^ 2 := by
      intro i hi
      rw [← div_pow]
      let pij : {p : Fin c × Fin c // p.1 ≤ p.2} := ⟨(i, j), Finset.mem_Iic.mp hi⟩
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _))
        (le_ciSup (f := ratio) (Set.finite_range ratio).bddAbove pij) 2
    calc ∑ i ∈ Finset.Iic j, ‖gramSchmidtUnnormCol A i‖ ^ 2 / ‖gramSchmidtUnnormCol A j‖ ^ 2
        ≤ ∑ _i ∈ Finset.Iic j, M ^ 2 := Finset.sum_le_sum hterm
      _ = ((Finset.Iic j).card : ℝ) * M ^ 2 := by simp
      _ ≤ (c : ℝ) * M ^ 2 := by
          have hcard : (Finset.Iic j).card ≤ c :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin c)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg M)
  rw [babaiRelFactor_def]
  calc Real.sqrt (1 + ⨆ j : Fin c,
          (∑ i ∈ Finset.Iic j, ‖gramSchmidtUnnormCol A i‖ ^ 2) /
            ‖gramSchmidtUnnormCol A j‖ ^ 2)
      ≤ Real.sqrt (((c : ℝ) + 1) * M ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hM_ge_one, hsup_le])
    _ = Real.sqrt ((c : ℝ) + 1) * M := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM_nonneg]

end BabaiBounds

/-! ### Part 4: Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-degenerate `3 × 2` vs `2 × 2` non-orthogonal witness verifying Hessian
factorization invariance, unconditional square Babai error bound, and hyper-cuboid tightness. -/
theorem quantizationCVP_witness_fin_three_two :
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3, 6], ![4, 8], ![0, 5]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 10], ![0, 5]]
    let s : Fin 2 → ℝ := ![2, 3]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    let z : Fin 2 → ℤ := ![1, 0]
    Xᵀ * X = Rᵀ * R ∧
    l2QuantErrorSq X s w z = l2QuantErrorSq R s w z ∧
    babaiNearestPlane (X * Matrix.diagonal s) 1 round (X.toEuclideanLin (WithLp.toLp 2 w)) =
      babaiNearestPlane (R * Matrix.diagonal s) 1 round (R.toEuclideanLin (WithLp.toLp 2 w)) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2),
      ‖R.toEuclideanLin (WithLp.toLp 2
          (fun j ↦ (babaiNearestPlane R 1 round y j : ℝ))) - y‖ ^ 2 ≤
        (1 / 4 : ℝ) * ∑ j : Fin 2, ‖gramSchmidtUnnormCol R j‖ ^ 2) ∧
    (∃ y : EuclideanSpace ℝ (Fin 2),
      y ∈ Submodule.span ℝ (Set.range (matCol R)) ∧
      ‖R.toEuclideanLin (WithLp.toLp 2
          (fun j ↦ (babaiNearestPlane R 1 round y j : ℝ))) - y‖ ^ 2 =
        (1 / 4 : ℝ) * ∑ j : Fin 2, ‖gramSchmidtUnnormCol R j‖ ^ 2) := by
  intro X R s w z
  have hH : Xᵀ * X = Rᵀ * R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, R, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_two] <;> norm_num
  have hRli : LinearIndependent ℝ (matCol (R * (1 : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)) := by
    rw [map_intCast_one, Matrix.mul_one, Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 * 5 + g 1 * 10 = 0 := by
      simpa [Fin.sum_univ_two, R, matCol_apply] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have h1 : g 1 = 0 := by
      simpa [Fin.sum_univ_two, R, matCol_apply] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    intro j
    fin_cases j
    · change g 0 = 0; linarith
    · change g 1 = 0; exact h1
  refine ⟨hH, l2QuantErrorSq_eq_of_transpose_mul_self_eq hH s w z,
    babaiNearestPlane_eq_of_transpose_mul_self_eq hH s w 1 round, ?_, ?_⟩
  · intro y
    have hsq := babaiNearestPlane_abs_error_bound_sq R 1 hRli y
    simpa [map_intCast_one, Matrix.mul_one] using hsq
  · obtain ⟨hy_mem, _, htight⟩ := babaiNearestPlane_abs_error_tight R 1 hRli
    rw [map_intCast_one, Matrix.mul_one] at hy_mem htight
    exact ⟨_, hy_mem, htight⟩

end NonVacuityWitness

end Papers.arxiv_2507_18553
