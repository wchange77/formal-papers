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
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Geometric Interpretation of OBQ Error Propagation and Dimension Selection

This module formalizes the Euclidean geometry underlying Optimal Brain Quantization (OBQ) and its
exact equivalence to Babai's nearest-plane projection on the unreduced scaled basis
`B = X * diag(s)` from `arXiv:2507.18553v4` (*"The Geometry of LLM Quantization: GPTQ as Babai's
Nearest Plane Algorithm"*), proved entirely under standard Lean axioms.

## Main declarations

- `obqDualVec`, `obqDualVec_matCol_eq_inv_transpose`, `obqDualVec_matCol_univ_eq_inv_transpose`,
  `obqDualVec_inner_basis`, `obqDualVec_inner_obqDualVec`, `gram_obqDualVec`: dual (inverse) basis
  vectors in the span of a linearly independent family, biorthogonality, and dual Gram identity
  `Nᵀ N = (Bᵀ B)⁻¹`.
- `nhpDir`, `nhpAffine`, `projNHP`, `hlDir`, `hlAffine`, `hlAffine_le_nhpAffine`,
  `hlAffine_direction`, `oppSubmodule`, `oppSubmodule_isOrtho_hlAffine_direction`: nearest
  hyperplane, nearest-hyperplane orthogonal projection, hyperline containment inside the nearest
  hyperplane, and 2D orthogonal projection plane orthogonal to the hyperline.
- `nhpDir_orthogonal_inf_span_eq`, `sub_starProjection_nhpDir_eq_smul_obqDualVec`,
  `gramSchmidt_last_eq_smul_obqDualVec`: orthogonality and Gram-Schmidt collinearity of the dual
  basis vector.
- `projNHP_sub_eq_smul_obqDualVec`, `oppSubmodule_starProjection_projNHP_sub`,
  `oppSubmodule_norm_mul_obqDualVec_eq`: projection error vector and 2D plane identities.
- `projNHP_eq_sum_obqCoordUpdate`, `projNHP_coord_unique`, `obqCoordUpdate_scaled_eq`,
  `obq_error_propagation_eq_babai_projection`: equivalence between OBQ error propagation and
  Babai's nearest-plane projection (Theorem 2).
- `infDist_nhpAffine_eq_norm_projNHP_sub`, `norm_projNHP_sub_sq_eq_obqSelectionScore`,
  `obq_selection_iff_nearest_hyperplane`, `obq_selection_iff_infDist_nhpAffine`: equivalence
  between OBQ dimension selection and minimum Euclidean distance to candidate nearest hyperplanes
  (Corollary 3).
- `obqGeometry_3d_witness`: concrete non-degenerate 3D witness verifying joint hypotheses,
  error propagation, and dimension selection.

## Source correspondence

- `main.tex` (`arXiv:2507.18553v4`): Section 3.1 (`eq:obq_argmin`,
  `eq:obq_update`) and Section 4.2 (`sec:obq_babai`, `fig:obq_3d`, `thm:obq_babai`,
  `fig:obq_2d`, `thm:obq_babai_argmin`).
-/

public section

namespace Papers.arxiv_2507_18553

open Matrix InnerProductSpace

private theorem eq_zero_of_mem_of_mem_orthogonal {n : ℕ}
    {K : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)}
    (h1 : v ∈ K) (h2 : v ∈ Kᗮ) : v = 0 :=
  inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp h2 v h1)

private theorem mem_orthogonal_span_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ (Submodule.span ℝ S)ᗮ ↔ ∀ u ∈ S, ⟪v, u⟫_ℝ = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    rw [real_inner_comm]
    exact h u (Submodule.subset_span hu)
  · intro h u hu
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    rw [real_inner_comm]
    exact h x hx

section DualBasisAndGramInverse

private theorem gram_transpose {n : ℕ} {ι : Type*} (b : ι → EuclideanSpace ℝ (Fin n)) :
    (Matrix.gram ℝ b)ᵀ = Matrix.gram ℝ b := by
  ext i j
  simp [Matrix.gram_apply, real_inner_comm]

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dual (inverse) basis vector `n_j` in `span(b)`, defined by
`n_j = ∑ k, (gram ℝ b)⁻¹ k j • b k`. When `b` consists of the columns of an invertible square
matrix `B`, this coincides with column `j` of `B⁻ᵀ`. -/
noncomputable def obqDualVec (b : ι → EuclideanSpace ℝ (Fin n)) (j : ι) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ k : ι, (Matrix.gram ℝ b)⁻¹ k j • b k

/-- Definitional expansion of `obqDualVec`. -/
theorem obqDualVec_def (b : ι → EuclideanSpace ℝ (Fin n)) (j : ι) :
    obqDualVec b j = ∑ k : ι, (Matrix.gram ℝ b)⁻¹ k j • b k := by rfl

private theorem gram_inv_transpose (b : ι → EuclideanSpace ℝ (Fin n)) :
    ((Matrix.gram ℝ b)⁻¹)ᵀ = (Matrix.gram ℝ b)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, gram_transpose]

private theorem isUnit_det_of_isUnit {A : Matrix ι ι ℝ} (hA : IsUnit A) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hA

private theorem gram_inv_mul_gram {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) :
    (Matrix.gram ℝ b)⁻¹ * Matrix.gram ℝ b = 1 :=
  Matrix.nonsing_inv_mul _
    (isUnit_det_of_isUnit (Matrix.posDef_gram_of_linearIndependent hb).isUnit)

/-- Every dual basis vector lies in the linear span of the basis family. -/
theorem obqDualVec_mem_span (b : ι → EuclideanSpace ℝ (Fin n)) (j : ι) :
    obqDualVec b j ∈ Submodule.span ℝ (Set.range b) := by
  rw [obqDualVec_def]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- Biorthogonality of the dual basis: `⟪n_j, b_{j'}⟫ = 1` if `j = j'` and `0` otherwise. -/
theorem obqDualVec_inner_basis {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j j' : ι) :
    ⟪obqDualVec b j, b j'⟫_ℝ = if j = j' then 1 else 0 := by
  rw [obqDualVec_def, sum_inner]
  have hterm : ∀ k : ι, ⟪(Matrix.gram ℝ b)⁻¹ k j • b k, b j'⟫_ℝ =
      (Matrix.gram ℝ b)⁻¹ j k * (Matrix.gram ℝ b) k j' := by
    intro k
    rw [real_inner_smul_left, ← Matrix.gram_apply (𝕜 := ℝ)]
    have hsym : (Matrix.gram ℝ b)⁻¹ k j = (Matrix.gram ℝ b)⁻¹ j k := by
      simpa using congr_fun (congr_fun (gram_inv_transpose b) j) k
    rw [hsym]
  simp_rw [hterm]
  have hmul := congr_fun (congr_fun (gram_inv_mul_gram hb) j) j'
  simpa [Matrix.mul_apply, Matrix.one_apply] using hmul

/-- Unit self-pairing of a dual basis vector with its primal basis vector: `⟪n_j, b_j⟫ = 1`. -/
theorem obqDualVec_inner_self_basis {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j : ι) :
    ⟪obqDualVec b j, b j⟫_ℝ = 1 := by
  simp [obqDualVec_inner_basis hb]

/-- Orthogonality of a dual basis vector to other primal basis vectors: `⟪n_j, b_{j'}⟫ = 0`. -/
theorem obqDualVec_inner_ne_basis {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) {j j' : ι} (h : j ≠ j') :
    ⟪obqDualVec b j, b j'⟫_ℝ = 0 := by
  simp [obqDualVec_inner_basis hb, h]

/-- Dual Gram identity: `⟪n_j, n_{j'}⟫ = (gram ℝ b)⁻¹ j j'`. -/
theorem obqDualVec_inner_obqDualVec {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j j' : ι) :
    ⟪obqDualVec b j, obqDualVec b j'⟫_ℝ = (Matrix.gram ℝ b)⁻¹ j j' := by
  conv_lhs => rw [obqDualVec_def b j']
  rw [inner_sum]
  simp_rw [real_inner_smul_right, obqDualVec_inner_basis hb]
  simp

/-- The Gram matrix of the dual basis equals the inverse of the primal Gram matrix. -/
theorem gram_obqDualVec {b : ι → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b) :
    Matrix.gram ℝ (obqDualVec b) = (Matrix.gram ℝ b)⁻¹ := by
  ext j j'
  rw [Matrix.gram_apply, obqDualVec_inner_obqDualVec hb]

/-- Squared Euclidean norm of a dual basis vector equals the diagonal entry of the inverse Gram
matrix. -/
theorem obqDualVec_norm_sq {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j : ι) :
    ‖obqDualVec b j‖ ^ 2 = (Matrix.gram ℝ b)⁻¹ j j := by
  rw [← real_inner_self_eq_norm_sq, obqDualVec_inner_obqDualVec hb]

/-- Strict positivity of the diagonal entry of the inverse Gram matrix and squared dual norm. -/
theorem obqDualVec_norm_sq_pos {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j : ι) :
    0 < ‖obqDualVec b j‖ ^ 2 := by
  rw [obqDualVec_norm_sq hb]
  exact (Matrix.posDef_gram_of_linearIndependent hb).inv.diag_pos

/-- Strict positivity of the norm of every dual basis vector. -/
theorem obqDualVec_norm_pos {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j : ι) :
    0 < ‖obqDualVec b j‖ := by
  nlinarith [obqDualVec_norm_sq_pos hb j, norm_nonneg (obqDualVec b j)]

/-- Every dual basis vector of a linearly independent family is nonzero. -/
theorem obqDualVec_ne_zero {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j : ι) :
    obqDualVec b j ≠ 0 :=
  norm_pos_iff.mp (obqDualVec_norm_pos hb j)

/-- The dual basis of a linearly independent family is linearly independent. -/
theorem obqDualVec_linearIndependent {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (obqDualVec b) := by
  rw [← Matrix.posDef_gram_iff_linearIndependent, gram_obqDualVec hb]
  exact (Matrix.posDef_gram_of_linearIndependent hb).inv

/-- For a square invertible matrix `B`, the dual basis vector `obqDualVec (matCol B) j` coincides
with column `j` of `B⁻ᵀ`. -/
theorem obqDualVec_matCol_eq_inv_transpose {c : ℕ} (B : Matrix (Fin c) (Fin c) ℝ)
    (hB : IsUnit B) (j : Fin c) :
    obqDualVec (matCol B) j = matCol B⁻¹ᵀ j := by
  have hdetB : IsUnit B.det := isUnit_det_of_isUnit hB
  have hdetBTB : IsUnit (Bᵀ * B).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact hdetB.mul hdetB
  have hmul : B * (Bᵀ * B)⁻¹ = B⁻¹ᵀ := by
    have h1 : B⁻¹ᵀ * (Bᵀ * B) = B := by
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv B hdetB,
        Matrix.transpose_one, Matrix.one_mul]
    calc
      B * (Bᵀ * B)⁻¹ = (B⁻¹ᵀ * (Bᵀ * B)) * (Bᵀ * B)⁻¹ := by rw [h1]
      _ = B⁻¹ᵀ * ((Bᵀ * B) * (Bᵀ * B)⁻¹) := Matrix.mul_assoc _ _ _
      _ = B⁻¹ᵀ := by rw [Matrix.mul_nonsing_inv _ hdetBTB, Matrix.mul_one]
  ext i
  rw [obqDualVec_def, gram_matCol, matCol_apply]
  have hEntry := congr_fun (congr_fun hmul i) j
  simp only [Matrix.mul_apply] at hEntry
  rw [← hEntry]
  simp [Finset.sum_apply, mul_comm]

/-- Specialization of `obqDualVec_matCol_eq_inv_transpose` to `Finset.univ`. -/
theorem obqDualVec_matCol_univ_eq_inv_transpose {c : ℕ} (B : Matrix (Fin c) (Fin c) ℝ)
    (hB : IsUnit B) (j : ↥(Finset.univ : Finset (Fin c))) :
    obqDualVec (fun k : ↥(Finset.univ : Finset (Fin c)) ↦ matCol B k.1) j = matCol B⁻¹ᵀ j.1 := by
  let bU : ↥(Finset.univ : Finset (Fin c)) → EuclideanSpace ℝ (Fin c) := fun k ↦ matCol B k.1
  have hdetB : IsUnit B.det := isUnit_det_of_isUnit hB
  have hli : LinearIndependent ℝ (matCol B) := by
    rw [← Matrix.posDef_gram_iff_linearIndependent, gram_matCol]
    refine Matrix.PosDef.conjTranspose_mul_self B fun x y hxy ↦ ?_
    have h1 := congr_arg (B⁻¹ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdetB] using h1
  have hliU : LinearIndependent ℝ bU := hli.comp Subtype.val Subtype.val_injective
  have hmem : obqDualVec bU j - obqDualVec (matCol B) j.1 ∈
      Submodule.span ℝ (Set.range (matCol B)) := by
    refine Submodule.sub_mem _ ?_ (obqDualVec_mem_span (matCol B) j.1)
    exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k.1, rfl⟩) (obqDualVec_mem_span bU j)
  have horth : obqDualVec bU j - obqDualVec (matCol B) j.1 ∈
      (Submodule.span ℝ (Set.range (matCol B)))ᗮ := by
    rw [mem_orthogonal_span_iff]
    rintro _ ⟨k, rfl⟩
    rw [inner_sub_left, obqDualVec_inner_basis hliU j ⟨k, Finset.mem_univ k⟩,
      obqDualVec_inner_basis hli j.1 k]
    have hiff : (j = ⟨k, Finset.mem_univ k⟩) ↔ (j.1 = k) := by cases j; simp
    simp [hiff]
  rw [sub_eq_zero.mp (eq_zero_of_mem_of_mem_orthogonal hmem horth),
    obqDualVec_matCol_eq_inv_transpose B hB j.1]

end DualBasisAndGramInverse

section HyperplaneHyperlineAndOPP

variable {n : ℕ} {ι : Type*}

/-- Direction submodule `Span {b_j | j ≠ j₂}` of the nearest hyperplane for coordinate `j₂`. -/
noncomputable def nhpDir (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (b '' {j : ι | j ≠ j₂})

/-- Definitional expansion of `nhpDir`. -/
theorem nhpDir_def (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) :
    nhpDir b j₂ = Submodule.span ℝ (b '' {j : ι | j ≠ j₂}) := by rfl

/-- Every basis vector `b j` with `j ≠ j₂` lies in `nhpDir b j₂`. -/
theorem basis_mem_nhpDir (b : ι → EuclideanSpace ℝ (Fin n)) {j j₂ : ι} (h : j ≠ j₂) :
    b j ∈ nhpDir b j₂ := by
  rw [nhpDir_def]
  exact Submodule.subset_span ⟨j, h, rfl⟩

/-- `nhpDir b j₂` is a submodule of `span(b)`. -/
theorem nhpDir_le_span (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) :
    nhpDir b j₂ ≤ Submodule.span ℝ (Set.range b) := by
  rw [nhpDir_def]
  exact Submodule.span_mono (by rintro _ ⟨j, _, rfl⟩; exact Set.mem_range_self j)

/-- Affine nearest hyperplane `z₂ • b_{j₂} + Span {b_j | j ≠ j₂}`. -/
noncomputable def nhpAffine (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
  AffineSubspace.mk' (z₂ • b j₂) (nhpDir b j₂)

/-- Definitional expansion of `nhpAffine`. -/
theorem nhpAffine_def (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ) :
    nhpAffine b j₂ z₂ = AffineSubspace.mk' (z₂ • b j₂) (nhpDir b j₂) := by rfl

/-- Membership characterization for `nhpAffine`. -/
theorem mem_nhpAffine_iff (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ nhpAffine b j₂ z₂ ↔ p - z₂ • b j₂ ∈ nhpDir b j₂ := by
  rw [nhpAffine_def, AffineSubspace.mem_mk']
  rfl

/-- The anchor point `z₂ • b_{j₂}` lies in `nhpAffine b j₂ z₂`. -/
theorem smul_basis_mem_nhpAffine (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ) :
    z₂ • b j₂ ∈ nhpAffine b j₂ z₂ := by
  rw [mem_nhpAffine_iff, sub_self]
  exact Submodule.zero_mem _

/-- Orthogonal projection of a target vector `y` onto the affine nearest hyperplane
`nhpAffine b j₂ z₂`. -/
noncomputable def projNHP (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  z₂ • b j₂ + (nhpDir b j₂).starProjection (y - z₂ • b j₂)

/-- Definitional expansion of `projNHP`. -/
theorem projNHP_def (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    projNHP b j₂ z₂ y = z₂ • b j₂ + (nhpDir b j₂).starProjection (y - z₂ • b j₂) := by rfl

/-- `projNHP b j₂ z₂ y` lies in the affine nearest hyperplane `nhpAffine b j₂ z₂`. -/
theorem projNHP_mem_nhpAffine (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    projNHP b j₂ z₂ y ∈ nhpAffine b j₂ z₂ := by
  rw [mem_nhpAffine_iff, projNHP_def, add_sub_cancel_left]
  exact Submodule.starProjection_apply_mem _ _

/-- The projection error `projNHP b j₂ z₂ y - y` is orthogonal to the hyperplane direction
`nhpDir b j₂`. -/
theorem projNHP_sub_mem_orthogonal (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    projNHP b j₂ z₂ y - y ∈ (nhpDir b j₂)ᗮ := by
  have hEq : projNHP b j₂ z₂ y - y =
      -((y - z₂ • b j₂) - (nhpDir b j₂).starProjection (y - z₂ • b j₂)) := by
    rw [projNHP_def]; abel
  rw [hEq]
  exact Submodule.neg_mem _ (Submodule.sub_starProjection_mem_orthogonal _)

/-- Uniqueness of orthogonal projection onto `nhpAffine b j₂ z₂`: any point `p` in the hyperplane
whose error `p - y` is orthogonal to `nhpDir b j₂` equals `projNHP b j₂ z₂ y`. -/
theorem projNHP_unique_of_mem_of_orthogonal (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ)
    (y p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ nhpAffine b j₂ z₂)
    (horth : p - y ∈ (nhpDir b j₂)ᗮ) :
    p = projNHP b j₂ z₂ y := by
  have hmem : p - projNHP b j₂ z₂ y ∈ nhpDir b j₂ := by
    rw [show p - projNHP b j₂ z₂ y = (p - z₂ • b j₂) - (projNHP b j₂ z₂ y - z₂ • b j₂) by abel]
    exact Submodule.sub_mem _ ((mem_nhpAffine_iff b j₂ z₂ p).mp hp)
      ((mem_nhpAffine_iff b j₂ z₂ _).mp (projNHP_mem_nhpAffine b j₂ z₂ y))
  have horth' : p - projNHP b j₂ z₂ y ∈ (nhpDir b j₂)ᗮ := by
    rw [show p - projNHP b j₂ z₂ y = (p - y) - (projNHP b j₂ z₂ y - y) by abel]
    exact Submodule.sub_mem _ horth (projNHP_sub_mem_orthogonal b j₂ z₂ y)
  exact sub_eq_zero.mp (eq_zero_of_mem_of_mem_orthogonal hmem horth')

/-- Pythagorean decomposition of squared distance from any `p ∈ nhpAffine b j₂ z₂` to `y`. -/
theorem norm_sq_sub_eq_add_projNHP (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ)
    (y p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ nhpAffine b j₂ z₂) :
    ‖p - y‖ ^ 2 = ‖p - projNHP b j₂ z₂ y‖ ^ 2 + ‖projNHP b j₂ z₂ y - y‖ ^ 2 := by
  have hmem : p - projNHP b j₂ z₂ y ∈ nhpDir b j₂ := by
    rw [show p - projNHP b j₂ z₂ y = (p - z₂ • b j₂) - (projNHP b j₂ z₂ y - z₂ • b j₂) by abel]
    exact Submodule.sub_mem _ ((mem_nhpAffine_iff b j₂ z₂ p).mp hp)
      ((mem_nhpAffine_iff b j₂ z₂ _).mp (projNHP_mem_nhpAffine b j₂ z₂ y))
  have hinner : ⟪p - projNHP b j₂ z₂ y, projNHP b j₂ z₂ y - y⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (projNHP_sub_mem_orthogonal b j₂ z₂ y) _ hmem
  rw [show p - y = (p - projNHP b j₂ z₂ y) + (projNHP b j₂ z₂ y - y) by abel,
    norm_add_sq_real, hinner]
  ring

/-- `projNHP b j₂ z₂ y` minimizes the Euclidean distance `‖p - y‖` over all
`p ∈ nhpAffine b j₂ z₂`. -/
theorem projNHP_minimizes (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ)
    (y p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ nhpAffine b j₂ z₂) :
    ‖projNHP b j₂ z₂ y - y‖ ≤ ‖p - y‖ := by
  have hsq : ‖projNHP b j₂ z₂ y - y‖ ^ 2 ≤ ‖p - y‖ ^ 2 := by
    nlinarith [norm_sq_sub_eq_add_projNHP b j₂ z₂ y p hp, sq_nonneg ‖p - projNHP b j₂ z₂ y‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Hyperline direction submodule `Span {b_j | j ≠ j₁ ∧ j ≠ j₂}`. -/
noncomputable def hlDir (b : ι → EuclideanSpace ℝ (Fin n)) (j₁ j₂ : ι) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (b '' {j : ι | j ≠ j₁ ∧ j ≠ j₂})

/-- Definitional expansion of `hlDir`. -/
theorem hlDir_def (b : ι → EuclideanSpace ℝ (Fin n)) (j₁ j₂ : ι) :
    hlDir b j₁ j₂ = Submodule.span ℝ (b '' {j : ι | j ≠ j₁ ∧ j ≠ j₂}) := by rfl

/-- Affine hyperline `z₂ • b_{j₂} + Span {b_j | j ≠ j₁ ∧ j ≠ j₂}`. -/
noncomputable def hlAffine (b : ι → EuclideanSpace ℝ (Fin n)) (j₁ j₂ : ι) (z₂ : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
  AffineSubspace.mk' (z₂ • b j₂) (hlDir b j₁ j₂)

/-- Definitional expansion of `hlAffine`. -/
theorem hlAffine_def (b : ι → EuclideanSpace ℝ (Fin n)) (j₁ j₂ : ι) (z₂ : ℝ) :
    hlAffine b j₁ j₂ z₂ = AffineSubspace.mk' (z₂ • b j₂) (hlDir b j₁ j₂) := by rfl

/-- The hyperline direction `hlDir b j₁ j₂` is contained in the hyperplane direction
`nhpDir b j₂`. -/
theorem hlDir_le_nhpDir (b : ι → EuclideanSpace ℝ (Fin n)) (j₁ j₂ : ι) :
    hlDir b j₁ j₂ ≤ nhpDir b j₂ := by
  rw [hlDir_def, nhpDir_def]
  exact Submodule.span_mono (Set.image_mono fun _ h ↦ h.2)

/-- Membership characterization for `hlAffine`. -/
theorem mem_hlAffine_iff (b : ι → EuclideanSpace ℝ (Fin n)) (j₁ j₂ : ι) (z₂ : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ hlAffine b j₁ j₂ z₂ ↔ p - z₂ • b j₂ ∈ hlDir b j₁ j₂ := by
  rw [hlAffine_def, AffineSubspace.mem_mk']
  rfl

/-- Direction submodule of the affine hyperline `hlAffine b j₁ j₂ z₂`. -/
@[simp]
theorem hlAffine_direction (b : ι → EuclideanSpace ℝ (Fin n)) (j₁ j₂ : ι) (z₂ : ℝ) :
    (hlAffine b j₁ j₂ z₂).direction = hlDir b j₁ j₂ := by
  rw [hlAffine_def, AffineSubspace.direction_mk']

/-- The affine hyperline `hlAffine b j₁ j₂ z₂` lies inside the nearest hyperplane
`nhpAffine b j₂ z₂`. -/
theorem hlAffine_le_nhpAffine (b : ι → EuclideanSpace ℝ (Fin n)) (j₁ j₂ : ι) (z₂ : ℝ) :
    hlAffine b j₁ j₂ z₂ ≤ nhpAffine b j₂ z₂ := by
  intro p hp
  rw [mem_nhpAffine_iff]
  exact hlDir_le_nhpDir b j₁ j₂ ((mem_hlAffine_iff b j₁ j₂ z₂ p).mp hp)

section WithFintype

variable [Fintype ι] [DecidableEq ι]

/-- The dual basis vector `obqDualVec b j₂` is orthogonal to the hyperplane direction
`nhpDir b j₂`. -/
theorem obqDualVec_mem_nhpDir_orthogonal {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j₂ : ι) :
    obqDualVec b j₂ ∈ (nhpDir b j₂)ᗮ := by
  rw [nhpDir_def, mem_orthogonal_span_iff]
  rintro _ ⟨j, hj, rfl⟩
  exact obqDualVec_inner_ne_basis hb (Ne.symm hj)

/-- Within `span(b)`, the orthogonal complement of `nhpDir b j₂` is spanned by
`obqDualVec b j₂`. -/
theorem nhpDir_orthogonal_inf_span_eq {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j₂ : ι) :
    (nhpDir b j₂)ᗮ ⊓ Submodule.span ℝ (Set.range b) = ℝ ∙ obqDualVec b j₂ := by
  apply le_antisymm
  · intro v ⟨hvOrth, hvSpan⟩
    set α : ℝ := ⟪v, b j₂⟫_ℝ
    set w : EuclideanSpace ℝ (Fin n) := v - α • obqDualVec b j₂
    have hwSpan : w ∈ Submodule.span ℝ (Set.range b) :=
      Submodule.sub_mem _ hvSpan (Submodule.smul_mem _ _ (obqDualVec_mem_span b j₂))
    have hwOrth : w ∈ (Submodule.span ℝ (Set.range b))ᗮ := by
      rw [mem_orthogonal_span_iff]
      rintro _ ⟨j, rfl⟩
      rw [show w = v - α • obqDualVec b j₂ from rfl, inner_sub_left, real_inner_smul_left,
        obqDualVec_inner_basis hb]
      by_cases hj : j₂ = j
      · subst hj; simp [α]
      · have hvb : ⟪v, b j⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal _ _).mp hvOrth _ (basis_mem_nhpDir b (Ne.symm hj))
        simp [hj, hvb]
    have hvEq : v = α • obqDualVec b j₂ :=
      sub_eq_zero.mp (eq_zero_of_mem_of_mem_orthogonal hwSpan hwOrth)
    rw [hvEq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨obqDualVec_mem_nhpDir_orthogonal hb j₂, obqDualVec_mem_span b j₂⟩

/-- The Gram-Schmidt orthogonalization of `b j₂` against `{b j | j ≠ j₂}` (namely
`b j₂ - (nhpDir b j₂).starProjection (b j₂)`) is a positive scalar multiple of
`obqDualVec b j₂`. -/
theorem sub_starProjection_nhpDir_eq_smul_obqDualVec {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j₂ : ι) :
    b j₂ - (nhpDir b j₂).starProjection (b j₂) =
      (1 / ‖obqDualVec b j₂‖ ^ 2) • obqDualVec b j₂ := by
  have hmem : b j₂ - (nhpDir b j₂).starProjection (b j₂) ∈
      (nhpDir b j₂)ᗮ ⊓ Submodule.span ℝ (Set.range b) :=
    ⟨Submodule.sub_starProjection_mem_orthogonal _,
      Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self j₂))
        (nhpDir_le_span b j₂ (Submodule.starProjection_apply_mem _ _))⟩
  rw [nhpDir_orthogonal_inf_span_eq hb j₂, Submodule.mem_span_singleton] at hmem
  obtain ⟨α, hα⟩ := hmem
  have hinner : ⟪b j₂ - (nhpDir b j₂).starProjection (b j₂), obqDualVec b j₂⟫_ℝ = 1 := by
    rw [inner_sub_left, real_inner_comm (obqDualVec b j₂) (b j₂),
      obqDualVec_inner_self_basis hb j₂]
    have h0 : ⟪(nhpDir b j₂).starProjection (b j₂), obqDualVec b j₂⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (obqDualVec_mem_nhpDir_orthogonal hb j₂) _
        (Submodule.starProjection_apply_mem _ _)
    rw [h0, sub_zero]
  rw [← hα, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  have hαeq : α = 1 / ‖obqDualVec b j₂‖ ^ 2 :=
    (eq_div_iff (ne_of_gt (obqDualVec_norm_sq_pos hb j₂))).mpr hinner
  rw [← hα, hαeq]

/-- For an ordered basis `b : Fin (k + 1) → EuclideanSpace ℝ (Fin n)`, the last unnormalized
Gram-Schmidt vector equals `(1 / ‖obqDualVec b (Fin.last k)‖ ^ 2) • obqDualVec b (Fin.last k)`. -/
theorem gramSchmidt_last_eq_smul_obqDualVec {k : ℕ}
    {b : Fin (k + 1) → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b) :
    InnerProductSpace.gramSchmidt ℝ b (Fin.last k) =
      (1 / ‖obqDualVec b (Fin.last k)‖ ^ 2) • obqDualVec b (Fin.last k) := by
  have hlt : Set.Iio (Fin.last k) = {j : Fin (k + 1) | j ≠ Fin.last k} := by
    ext j
    simp [lt_iff_le_and_ne, Fin.le_last]
  have hmem : InnerProductSpace.gramSchmidt ℝ b (Fin.last k) ∈ (nhpDir b (Fin.last k))ᗮ := by
    rw [nhpDir_def, ← hlt, mem_orthogonal_span_iff]
    rintro _ ⟨j, hj, rfl⟩
    exact InnerProductSpace.gramSchmidt_inv_triangular ℝ b hj
  have hdiff : b (Fin.last k) - InnerProductSpace.gramSchmidt ℝ b (Fin.last k) ∈
      nhpDir b (Fin.last k) := by
    rw [nhpDir_def, ← hlt, ← InnerProductSpace.span_gramSchmidt_Iio ℝ b (Fin.last k)]
    rw [InnerProductSpace.gramSchmidt_def, sub_sub_cancel]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [Submodule.starProjection_singleton]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  have hproj : (nhpDir b (Fin.last k)).starProjection (b (Fin.last k)) =
      b (Fin.last k) - InnerProductSpace.gramSchmidt ℝ b (Fin.last k) := by
    refine sub_eq_zero.mp (eq_zero_of_mem_of_mem_orthogonal
      (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hdiff) ?_)
    rw [show (nhpDir b (Fin.last k)).starProjection (b (Fin.last k)) -
        (b (Fin.last k) - InnerProductSpace.gramSchmidt ℝ b (Fin.last k)) =
        InnerProductSpace.gramSchmidt ℝ b (Fin.last k) -
          (b (Fin.last k) - (nhpDir b (Fin.last k)).starProjection (b (Fin.last k))) by abel]
    exact Submodule.sub_mem _ hmem (Submodule.sub_starProjection_mem_orthogonal _)
  have hgs : InnerProductSpace.gramSchmidt ℝ b (Fin.last k) =
      b (Fin.last k) - (nhpDir b (Fin.last k)).starProjection (b (Fin.last k)) := by
    rw [hproj, sub_sub_cancel]
  rw [hgs, sub_starProjection_nhpDir_eq_smul_obqDualVec hb]

/-- Exact orthogonal projection error vector: projecting `y = ∑ j, ζ j • b j` onto
`nhpAffine b j₂ z₂` produces `projNHP b j₂ z₂ y - y = ((z₂ - ζ j₂) / ‖n_{j₂}‖ ^ 2) • n_{j₂}`. -/
theorem projNHP_sub_eq_smul_obqDualVec {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (ζ : ι → ℝ) (j₂ : ι) (z₂ : ℝ) :
    projNHP b j₂ z₂ (∑ j : ι, ζ j • b j) - (∑ j : ι, ζ j • b j) =
      ((z₂ - ζ j₂) / ‖obqDualVec b j₂‖ ^ 2) • obqDualVec b j₂ := by
  set y : EuclideanSpace ℝ (Fin n) := ∑ j : ι, ζ j • b j
  set dz₂ : ℝ := z₂ - ζ j₂
  set p : EuclideanSpace ℝ (Fin n) := y + (dz₂ / ‖obqDualVec b j₂‖ ^ 2) • obqDualVec b j₂
  have hpOrth : p - y ∈ (nhpDir b j₂)ᗮ := by
    rw [show p - y = (dz₂ / ‖obqDualVec b j₂‖ ^ 2) • obqDualVec b j₂ from add_sub_cancel_left _ _]
    exact Submodule.smul_mem _ _ (obqDualVec_mem_nhpDir_orthogonal hb j₂)
  have hnorm : ‖obqDualVec b j₂‖ ^ 2 = (Matrix.gram ℝ b)⁻¹ j₂ j₂ := obqDualVec_norm_sq hb j₂
  have hdiag : (Matrix.gram ℝ b)⁻¹ j₂ j₂ ≠ 0 := by
    rw [← hnorm]; exact ne_of_gt (obqDualVec_norm_sq_pos hb j₂)
  have hpExpand : p = ∑ j : ι,
      (ζ j + ((Matrix.gram ℝ b)⁻¹ j j₂ / (Matrix.gram ℝ b)⁻¹ j₂ j₂) * dz₂) • b j := by
    dsimp only [p, y]
    rw [hnorm, obqDualVec_def, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  have hpMem : p ∈ nhpAffine b j₂ z₂ := by
    rw [mem_nhpAffine_iff, hpExpand, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₂)]
    have hcoeff : ζ j₂ + ((Matrix.gram ℝ b)⁻¹ j₂ j₂ / (Matrix.gram ℝ b)⁻¹ j₂ j₂) * dz₂ = z₂ := by
      rw [div_self hdiag, one_mul]; simp [dz₂]
    rw [hcoeff, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (basis_mem_nhpDir b (Finset.ne_of_mem_erase hj))
  rw [← projNHP_unique_of_mem_of_orthogonal b j₂ z₂ y p hpMem hpOrth]
  exact add_sub_cancel_left _ _

/-- Two-dimensional Orthogonal Projection Plane `OPP = Span {n_{j₁}, n_{j₂}}`. -/
noncomputable def oppSubmodule (b : ι → EuclideanSpace ℝ (Fin n)) (j₁ j₂ : ι) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ ({obqDualVec b j₁, obqDualVec b j₂} : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional expansion of `oppSubmodule`. -/
theorem oppSubmodule_def (b : ι → EuclideanSpace ℝ (Fin n)) (j₁ j₂ : ι) :
    oppSubmodule b j₁ j₂ =
      Submodule.span ℝ ({obqDualVec b j₁, obqDualVec b j₂} : Set (EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- Both defining dual basis vectors lie in `oppSubmodule b j₁ j₂`. -/
theorem obqDualVec_mem_oppSubmodule (b : ι → EuclideanSpace ℝ (Fin n)) (j₁ j₂ : ι)
    {j : ι} (hj : j = j₁ ∨ j = j₂) :
    obqDualVec b j ∈ oppSubmodule b j₁ j₂ := by
  rw [oppSubmodule_def]
  exact Submodule.subset_span (by rcases hj with rfl | rfl <;> simp)

/-- The orthogonal projection plane `oppSubmodule b j₁ j₂` is orthogonal to the hyperline
direction `hlDir b j₁ j₂`. -/
theorem oppSubmodule_isOrtho_hlDir {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j₁ j₂ : ι) :
    (oppSubmodule b j₁ j₂).IsOrtho (hlDir b j₁ j₂) := by
  rw [Submodule.isOrtho_iff_le, oppSubmodule_def, Submodule.span_le]
  intro u hu
  rw [SetLike.mem_coe, hlDir_def, mem_orthogonal_span_iff]
  rintro _ ⟨j, ⟨hj1, hj2⟩, rfl⟩
  rcases Set.mem_insert_iff.mp hu with rfl | hu2
  · exact obqDualVec_inner_ne_basis hb (Ne.symm hj1)
  · rw [Set.mem_singleton_iff.mp hu2]
    exact obqDualVec_inner_ne_basis hb (Ne.symm hj2)

/-- The orthogonal projection plane `oppSubmodule b j₁ j₂` is orthogonal to the direction
submodule of the affine hyperline `hlAffine b j₁ j₂ z₂`. -/
theorem oppSubmodule_isOrtho_hlAffine_direction {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (j₁ j₂ : ι) (z₂ : ℝ) :
    (oppSubmodule b j₁ j₂).IsOrtho (hlAffine b j₁ j₂ z₂).direction := by
  rw [hlAffine_direction]
  exact oppSubmodule_isOrtho_hlDir hb j₁ j₂

/-- Projecting `b j` (`j ∈ {j₁, j₂}`) onto `oppSubmodule b j₁ j₂` preserves its inner product with
`obqDualVec b j`, equal to `1`. -/
theorem oppSubmodule_starProjection_inner_obqDualVec {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) {j₁ j₂ j : ι} (hj : j = j₁ ∨ j = j₂) :
    ⟪(oppSubmodule b j₁ j₂).starProjection (b j), obqDualVec b j⟫_ℝ = ⟪b j, obqDualVec b j⟫_ℝ ∧
      ⟪b j, obqDualVec b j⟫_ℝ = 1 := by
  have horth : ⟪obqDualVec b j, b j - (oppSubmodule b j₁ j₂).starProjection (b j)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal (b j)) _
      (obqDualVec_mem_oppSubmodule b j₁ j₂ hj)
  rw [inner_sub_right, sub_eq_zero] at horth
  exact ⟨by rw [real_inner_comm, ← horth, real_inner_comm],
    by rw [real_inner_comm, obqDualVec_inner_self_basis hb j]⟩

/-- Projecting `b j₁` onto `oppSubmodule b j₁ j₂` is orthogonal to `obqDualVec b j₂` when
`j₁ ≠ j₂`. -/
theorem oppSubmodule_starProjection_inner_other_obqDualVec {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) {j₁ j₂ : ι} (hne : j₁ ≠ j₂) :
    ⟪(oppSubmodule b j₁ j₂).starProjection (b j₁), obqDualVec b j₂⟫_ℝ = 0 := by
  have horth : ⟪obqDualVec b j₂, b j₁ - (oppSubmodule b j₁ j₂).starProjection (b j₁)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal (b j₁)) _
      (obqDualVec_mem_oppSubmodule b j₁ j₂ (Or.inr rfl))
  rw [inner_sub_right, sub_eq_zero] at horth
  rw [real_inner_comm, ← horth, obqDualVec_inner_ne_basis hb (Ne.symm hne)]

/-- On the 2D orthogonal projection plane `oppSubmodule b j₁ j₂` (`j₁ ≠ j₂`), the products
`‖Proj_OPP(b_{j₁})‖ * ‖n_{j₁}‖` and `‖Proj_OPP(b_{j₂})‖ * ‖n_{j₂}‖` are equal (both equal to
`1 / sin θ`, where `θ = ∠(n_{j₁}, n_{j₂})`). -/
theorem oppSubmodule_norm_mul_obqDualVec_eq {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) {j₁ j₂ : ι} (hne : j₁ ≠ j₂) :
    ‖(oppSubmodule b j₁ j₂).starProjection (b j₁)‖ * ‖obqDualVec b j₁‖ =
      ‖(oppSubmodule b j₁ j₂).starProjection (b j₂)‖ * ‖obqDualVec b j₂‖ := by
  set n1 := obqDualVec b j₁
  set n2 := obqDualVec b j₂
  set P := oppSubmodule b j₁ j₂
  have hformula : ∀ (a c : ι), a ≠ c →
      (‖(oppSubmodule b a c).starProjection (b a)‖ * ‖obqDualVec b a‖) ^ 2 *
        (‖obqDualVec b a‖ ^ 2 * ‖obqDualVec b c‖ ^ 2 -
          ⟪obqDualVec b a, obqDualVec b c⟫_ℝ ^ 2) =
        ‖obqDualVec b a‖ ^ 2 * ‖obqDualVec b c‖ ^ 2 := by
    intro a c hac
    set na := obqDualVec b a
    set nc := obqDualVec b c
    set pa := (oppSubmodule b a c).starProjection (b a)
    have hpaMem : pa ∈ oppSubmodule b a c := Submodule.starProjection_apply_mem _ _
    rw [oppSubmodule_def, Submodule.mem_span_pair] at hpaMem
    obtain ⟨α, β, hαβ⟩ := hpaMem
    have h1 : ⟪pa, na⟫_ℝ = 1 :=
      (oppSubmodule_starProjection_inner_obqDualVec hb (j₁ := a) (j₂ := c) (Or.inl rfl)).1.trans
        (oppSubmodule_starProjection_inner_obqDualVec hb (j₁ := a) (j₂ := c) (Or.inl rfl)).2
    have h2 : ⟪pa, nc⟫_ℝ = 0 := oppSubmodule_starProjection_inner_other_obqDualVec hb hac
    have hnormPa : ‖pa‖ ^ 2 = α := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [← hαβ]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
      ring
    have h1' : α * ‖na‖ ^ 2 + β * ⟪na, nc⟫_ℝ = 1 := by
      rw [← hαβ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm na nc] at h1
      exact h1
    have h2' : α * ⟪na, nc⟫_ℝ + β * ‖nc‖ ^ 2 = 0 := by
      rw [← hαβ, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at h2
      exact h2
    have hmul : α * (‖na‖ ^ 2 * ‖nc‖ ^ 2 - ⟪na, nc⟫_ℝ ^ 2) = ‖nc‖ ^ 2 := by
      calc
        α * (‖na‖ ^ 2 * ‖nc‖ ^ 2 - ⟪na, nc⟫_ℝ ^ 2)
            = (α * ‖na‖ ^ 2 + β * ⟪na, nc⟫_ℝ) * ‖nc‖ ^ 2 -
                (α * ⟪na, nc⟫_ℝ + β * ‖nc‖ ^ 2) * ⟪na, nc⟫_ℝ := by ring
        _ = 1 * ‖nc‖ ^ 2 - 0 * ⟪na, nc⟫_ℝ := by rw [h1', h2']
        _ = ‖nc‖ ^ 2 := by ring
    calc
      (‖pa‖ * ‖na‖) ^ 2 * (‖na‖ ^ 2 * ‖nc‖ ^ 2 - ⟪na, nc⟫_ℝ ^ 2)
          = ‖na‖ ^ 2 * (α * (‖na‖ ^ 2 * ‖nc‖ ^ 2 - ⟪na, nc⟫_ℝ ^ 2)) := by
            rw [mul_pow, hnormPa]; ring
      _ = ‖na‖ ^ 2 * ‖nc‖ ^ 2 := by rw [hmul]
  have hswap : oppSubmodule b j₂ j₁ = P := by simp only [P, oppSubmodule_def, Set.pair_comm]
  have hf1 := hformula j₁ j₂ hne
  have hf2 := hformula j₂ j₁ (Ne.symm hne)
  rw [hswap] at hf2
  have hdetPos : 0 < ‖n1‖ ^ 2 * ‖n2‖ ^ 2 - ⟪n1, n2⟫_ℝ ^ 2 := by
    have hGram2 : (Matrix.gram ℝ (fun i : Fin 2 ↦ if i = 0 then n1 else n2)).PosDef := by
      refine Matrix.posDef_gram_of_linearIndependent ?_
      have hinj : Function.Injective (fun i : Fin 2 ↦ if i = 0 then j₁ else j₂) := by
        intro a c h; fin_cases a <;> fin_cases c <;> simp_all
      simpa [Function.comp_def, apply_ite (obqDualVec b), n1, n2] using
        (obqDualVec_linearIndependent hb).comp _ hinj
    have hdet := hGram2.det_pos
    rw [Matrix.det_fin_two] at hdet
    simpa [Matrix.gram_apply, real_inner_self_eq_norm_sq, real_inner_comm, sq] using hdet
  have hsqEq : (‖P.starProjection (b j₁)‖ * ‖n1‖) ^ 2 =
      (‖P.starProjection (b j₂)‖ * ‖n2‖) ^ 2 := by
    have hcomm : ⟪n2, n1⟫_ℝ = ⟪n1, n2⟫_ℝ := real_inner_comm _ _
    have h1 : (‖P.starProjection (b j₁)‖ * ‖n1‖) ^ 2 *
        (‖n1‖ ^ 2 * ‖n2‖ ^ 2 - ⟪n1, n2⟫_ℝ ^ 2) =
        (‖P.starProjection (b j₂)‖ * ‖n2‖) ^ 2 *
        (‖n1‖ ^ 2 * ‖n2‖ ^ 2 - ⟪n1, n2⟫_ℝ ^ 2) := by
      calc
        _ = ‖n1‖ ^ 2 * ‖n2‖ ^ 2 := hf1
        _ = ‖n2‖ ^ 2 * ‖n1‖ ^ 2 := mul_comm _ _
        _ = (‖P.starProjection (b j₂)‖ * ‖n2‖) ^ 2 *
            (‖n2‖ ^ 2 * ‖n1‖ ^ 2 - ⟪n2, n1⟫_ℝ ^ 2) := hf2.symm
        _ = _ := by rw [hcomm]; ring
    exact mul_right_cancel₀ (ne_of_gt hdetPos) h1
  nlinarith [mul_nonneg (norm_nonneg (P.starProjection (b j₁))) (norm_nonneg n1),
    mul_nonneg (norm_nonneg (P.starProjection (b j₂))) (norm_nonneg n2)]

/-- The nearest-hyperplane projection error vector `Δy` lies in `oppSubmodule b j₁ j₂`, and its
projection onto `oppSubmodule b j₁ j₂` splits into the two projected basis components along `j₁`
and `j₂` when `j₁ ≠ j₂`. -/
theorem oppSubmodule_starProjection_projNHP_sub {b : ι → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (ζ : ι → ℝ) {j₁ j₂ : ι} (hne : j₁ ≠ j₂) (z₂ : ℝ) :
    let y := ∑ j : ι, ζ j • b j
    let dy := projNHP b j₂ z₂ y - y
    let Δζ : ι → ℝ := fun j ↦
      (⟪obqDualVec b j, obqDualVec b j₂⟫_ℝ / ⟪obqDualVec b j₂, obqDualVec b j₂⟫_ℝ) * (z₂ - ζ j₂)
    (oppSubmodule b j₁ j₂).starProjection dy = dy ∧
      dy = Δζ j₁ • (oppSubmodule b j₁ j₂).starProjection (b j₁) +
        Δζ j₂ • (oppSubmodule b j₁ j₂).starProjection (b j₂) := by
  intro y dy Δζ
  have hdy : dy = ((z₂ - ζ j₂) / ‖obqDualVec b j₂‖ ^ 2) • obqDualVec b j₂ :=
    projNHP_sub_eq_smul_obqDualVec hb ζ j₂ z₂
  have hfix : (oppSubmodule b j₁ j₂).starProjection dy = dy :=
    (Submodule.starProjection_eq_self_iff).mpr (by
      rw [hdy]; exact Submodule.smul_mem _ _ (obqDualVec_mem_oppSubmodule b j₁ j₂ (Or.inr rfl)))
  refine ⟨hfix, ?_⟩
  have hdySum : dy = ∑ j : ι, Δζ j • b j := by
    rw [hdy, obqDualVec_norm_sq hb, obqDualVec_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
    congr 1
    simp only [Δζ, obqDualVec_inner_obqDualVec hb]
    ring
  rw [← hfix, hdySum, map_sum]
  have hzero : ∀ j : ι, j ≠ j₁ ∧ j ≠ j₂ →
      (oppSubmodule b j₁ j₂).starProjection (Δζ j • b j) = 0 := by
    intro j ⟨hj1, hj2⟩
    rw [map_smul]
    have hbjHL : b j ∈ hlDir b j₁ j₂ := by
      rw [hlDir_def]; exact Submodule.subset_span ⟨j, ⟨hj1, hj2⟩, rfl⟩
    have hbj : b j ∈ (oppSubmodule b j₁ j₂)ᗮ :=
      Submodule.isOrtho_iff_le.mp (oppSubmodule_isOrtho_hlDir hb j₁ j₂).symm hbjHL
    rw [← Submodule.ker_starProjection] at hbj
    have h0 : (oppSubmodule b j₁ j₂).starProjection (b j) = 0 := LinearMap.mem_ker.mp hbj
    rw [h0, smul_zero]
  rw [Finset.sum_eq_add_of_mem j₁ j₂ (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne
    (fun j _ hj ↦ hzero j hj)]
  simp [map_smul]

end WithFintype

end HyperplaneHyperlineAndOPP

section TheoremOBQBabai

/-- General-basis coordinate expansion of `projNHP`: expanding the nearest-hyperplane projection
in the basis `b` yields the OBQ coordinate update `obqCoordUpdate (gram ℝ b)⁻¹ j j₂ (z₂ - ζ j₂)`.
-/
theorem projNHP_eq_sum_obqCoordUpdate {n c : ℕ} {J : Finset (Fin c)}
    {b : J → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (ζ : J → ℝ) (j₂ : J) (z₂ : ℝ) :
    projNHP b j₂ z₂ (∑ j : J, ζ j • b j) =
      ∑ j : J, (ζ j + obqCoordUpdate (Matrix.gram ℝ b)⁻¹ j j₂ (z₂ - ζ j₂)) • b j := by
  have hEq : projNHP b j₂ z₂ (∑ j : J, ζ j • b j) =
      (∑ j : J, ζ j • b j) + ((z₂ - ζ j₂) / ‖obqDualVec b j₂‖ ^ 2) • obqDualVec b j₂ :=
    eq_add_of_sub_eq' (projNHP_sub_eq_smul_obqDualVec hb ζ j₂ z₂)
  rw [hEq, obqDualVec_norm_sq hb, obqDualVec_def, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, ← add_smul, obqCoordUpdate_def]
  congr 1
  ring

/-- Uniqueness of the OBQ coordinate update in the basis expansion of `projNHP`, together with
the dual-inner-product representation `⟪n_j, n_{j₂}⟫ / ⟪n_{j₂}, n_{j₂}⟫ * (z₂ - ζ j₂)`. -/
theorem projNHP_coord_unique {n c : ℕ} {J : Finset (Fin c)}
    {b : J → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (ζ Δζ : J → ℝ) (j₂ : J) (z₂ : ℝ)
    (hproj : projNHP b j₂ z₂ (∑ j : J, ζ j • b j) = ∑ j : J, (ζ j + Δζ j) • b j) :
    ∀ j : J,
      Δζ j = obqCoordUpdate (Matrix.gram ℝ b)⁻¹ j j₂ (z₂ - ζ j₂) ∧
        Δζ j = (⟪obqDualVec b j, obqDualVec b j₂⟫_ℝ / ⟪obqDualVec b j₂, obqDualVec b j₂⟫_ℝ) *
          (z₂ - ζ j₂) := by
  have hdiff : ∑ j : J,
      (Δζ j - obqCoordUpdate (Matrix.gram ℝ b)⁻¹ j j₂ (z₂ - ζ j₂)) • b j = 0 := by
    have h0 : ∑ j : J, (ζ j + Δζ j) • b j -
        ∑ j : J, (ζ j + obqCoordUpdate (Matrix.gram ℝ b)⁻¹ j j₂ (z₂ - ζ j₂)) • b j = 0 :=
      sub_eq_zero.mpr (hproj.symm.trans (projNHP_eq_sum_obqCoordUpdate hb ζ j₂ z₂))
    rw [← Finset.sum_sub_distrib] at h0
    convert h0 using 2 with j
    rw [← sub_smul]
    congr 1
    ring
  intro j
  have hj : Δζ j = obqCoordUpdate (Matrix.gram ℝ b)⁻¹ j j₂ (z₂ - ζ j₂) :=
    sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hb) _ hdiff j)
  exact ⟨hj, by rw [hj, obqCoordUpdate_def, obqDualVec_inner_obqDualVec hb,
    obqDualVec_inner_obqDualVec hb]⟩

/-- At the quantized coordinate `j₂`, the OBQ update equals `dz₂` itself. -/
theorem obqCoordUpdate_self {n c : ℕ} {J : Finset (Fin c)}
    {b : J → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (j₂ : J) (dz₂ : ℝ) :
    obqCoordUpdate (Matrix.gram ℝ b)⁻¹ j₂ j₂ dz₂ = dz₂ := by
  have hdiag : (Matrix.gram ℝ b)⁻¹ j₂ j₂ ≠ 0 :=
    ne_of_gt (Matrix.posDef_gram_of_linearIndependent hb).inv.diag_pos
  rw [obqCoordUpdate_def, div_self hdiag, one_mul]

private theorem matCol_mul_diagonal {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (s : Fin c → ℝ) (j : Fin c) :
    matCol (X * Matrix.diagonal s) j = s j • matCol X j := by
  ext i
  simp [matCol_apply, Matrix.mul_diagonal, mul_comm]

private theorem linearIndependent_scaled_matCol {n c : ℕ} {J : Finset (Fin c)}
    {X : Matrix (Fin n) (Fin c) ℝ} {s : Fin c → ℝ}
    (hX : LinearIndependent ℝ (fun k : J ↦ matCol X k.1))
    (hs : ∀ k : J, s k.1 ≠ 0) :
    LinearIndependent ℝ (fun k : J ↦ matCol (X * Matrix.diagonal s) k.1) := by
  rw [Fintype.linearIndependent_iff] at hX ⊢
  intro g hg j
  have hg' : ∑ k : J, (g k * s k.1) • matCol X k.1 = 0 := by
    convert hg using 2 with k
    rw [matCol_mul_diagonal, mul_smul]
  exact (mul_eq_zero.mp (hX (fun k ↦ g k * s k.1) hg' j)).resolve_right (hs j)

private theorem gram_submatrix_eq_transpose_mul {n c : ℕ} {J : Finset (Fin c)}
    (A : Matrix (Fin n) (Fin c) ℝ) :
    Matrix.gram ℝ (fun k : J ↦ matCol A k.1) =
      (A.submatrix id (fun k : J ↦ (k : Fin c)))ᵀ *
        (A.submatrix id (fun k : J ↦ (k : Fin c))) := by
  ext j k
  simp [Matrix.gram_apply, Matrix.mul_apply, matCol_def, EuclideanSpace.inner_toLp_toLp,
    dotProduct, mul_comm]

/-- Inverse-Gram scaling law: for `B_J = (X * diag(s))[:, J]` and `H_J = X[:, J]ᵀ * X[:, J]`,
`(B_Jᵀ * B_J)⁻¹ j₁ j₂ = H_J⁻¹ j₁ j₂ / (s j₁ * s j₂)`. -/
theorem scaled_gram_inv_apply {n c : ℕ} {J : Finset (Fin c)}
    (X : Matrix (Fin n) (Fin c) ℝ) (s : Fin c → ℝ)
    (hX : LinearIndependent ℝ (fun k : J ↦ matCol X k.1))
    (hs : ∀ k : J, s k.1 ≠ 0) (j₁ j₂ : J) :
    let XJ := X.submatrix id (fun k : J ↦ (k : Fin c))
    let BJ := (X * Matrix.diagonal s).submatrix id (fun k : J ↦ (k : Fin c))
    (BJᵀ * BJ)⁻¹ j₁ j₂ = (XJᵀ * XJ)⁻¹ j₁ j₂ / (s j₁.1 * s j₂.1) := by
  intro XJ BJ
  set HJ : Matrix J J ℝ := XJᵀ * XJ
  set D : Matrix J J ℝ := Matrix.diagonal (fun k : J ↦ s k.1)
  set Dinv : Matrix J J ℝ := Matrix.diagonal (fun k : J ↦ (s k.1)⁻¹)
  have hBJ : BJ = XJ * D := by
    ext i k
    simp [BJ, XJ, D, Matrix.mul_diagonal]
  have hGram : BJᵀ * BJ = D * HJ * D := by
    rw [hBJ, Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [D, HJ, Matrix.mul_assoc]
  have hDDinv : D * Dinv = 1 := by
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp [D, Dinv, hs j]
    · simp [D, Dinv, hjk]
  have hHpos : HJ.PosDef := by
    rw [show HJ = Matrix.gram ℝ (fun k : J ↦ matCol X k.1) from
      (gram_submatrix_eq_transpose_mul X).symm]
    exact Matrix.posDef_gram_of_linearIndependent hX
  have hHdet : IsUnit HJ.det := isUnit_det_of_isUnit hHpos.isUnit
  have hInv : (BJᵀ * BJ)⁻¹ = Dinv * HJ⁻¹ * Dinv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hGram]
    calc
      (D * HJ * D) * (Dinv * HJ⁻¹ * Dinv)
          = D * HJ * (D * Dinv) * HJ⁻¹ * Dinv := by simp only [Matrix.mul_assoc]
      _ = D * (HJ * HJ⁻¹) * Dinv := by
            rw [hDDinv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = D * Dinv := by rw [Matrix.mul_nonsing_inv HJ hHdet, Matrix.mul_one]
      _ = 1 := hDDinv
  rw [hInv]
  dsimp only [Dinv]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  field_simp [hs j₁, hs j₂]

/-- Scaling cancellation in the OBQ coordinate update: the per-coordinate scales `s` cancel
between `(B_Jᵀ * B_J)⁻¹` and `Δζ_{j₂} = (q_{j₂} - w_{j₂}) / s_{j₂}`, recovering the unscaled
Hessian update `(H_J⁻¹ j₁ j₂ / H_J⁻¹ j₂ j₂) * (q_{j₂} - w_{j₂})`. -/
theorem obqCoordUpdate_scaled_eq {n c : ℕ} {J : Finset (Fin c)}
    (X : Matrix (Fin n) (Fin c) ℝ) (s q w : Fin c → ℝ)
    (hX : LinearIndependent ℝ (fun k : J ↦ matCol X k.1))
    (hs : ∀ k : J, s k.1 ≠ 0) (j₁ j₂ : J) :
    let XJ := X.submatrix id (fun k : J ↦ (k : Fin c))
    let BJ := (X * Matrix.diagonal s).submatrix id (fun k : J ↦ (k : Fin c))
    let HJ := XJᵀ * XJ
    s j₁.1 * obqCoordUpdate (BJᵀ * BJ)⁻¹ j₁ j₂ ((q j₂.1 - w j₂.1) / s j₂.1) =
      (HJ⁻¹ j₁ j₂ / HJ⁻¹ j₂ j₂) * (q j₂.1 - w j₂.1) := by
  intro XJ BJ HJ
  rw [obqCoordUpdate_def, scaled_gram_inv_apply X s hX hs j₁ j₂,
    scaled_gram_inv_apply X s hX hs j₂ j₂]
  have hHpos : HJ.PosDef := by
    rw [show HJ = Matrix.gram ℝ (fun k : J ↦ matCol X k.1) from
      (gram_submatrix_eq_transpose_mul X).symm]
    exact Matrix.posDef_gram_of_linearIndependent hX
  have hHdiag : ((X.submatrix id (fun k : J ↦ (k : Fin c)))ᵀ *
      (X.submatrix id (fun k : J ↦ (k : Fin c))))⁻¹ j₂ j₂ ≠ 0 :=
    ne_of_gt hHpos.inv.diag_pos
  have hs1 : s j₁.1 ≠ 0 := hs j₁
  have hs2 : s j₂.1 ≠ 0 := hs j₂
  dsimp only [HJ, XJ]
  field_simp [hs1, hs2, hHdiag]

/-- Equivalence of OBQ error propagation and Babai's nearest-plane projection on the unreduced
scaled basis `B = X * diag(s)`.

Updating `w' j' = w j' + (H_J⁻¹ j' j₂ / H_J⁻¹ j₂ j₂) * (q j₂ - w j₂)` for `j' ∈ J` satisfies:
1. `w' j₂ = q j₂`;
2. `X[:, J] *ᵥ w'_J` equals the exact orthogonal projection `projNHP` of `y = X[:, J] *ᵥ w_J`
   onto the nearest hyperplane `nhpAffine b j₂ (z₂ : ℝ)`;
3. removing `j₂` from `J` leaves the exact Babai projected residual
   `∑ j ∈ J.erase j₂, w' j • X[:, j] = projNHP - q j₂ • X[:, j₂]`. -/
theorem obq_error_propagation_eq_babai_projection {n c : ℕ} {J : Finset (Fin c)}
    (X : Matrix (Fin n) (Fin c) ℝ) (s w q : Fin c → ℝ)
    (hX : LinearIndependent ℝ (fun k : J ↦ matCol X k.1))
    (hs : ∀ k : J, s k.1 ≠ 0) (j₂ : J) (z₂ : ℤ) (hq : q j₂.1 = s j₂.1 * (z₂ : ℝ)) :
    let XJ := X.submatrix id (fun k : J ↦ (k : Fin c))
    let HJ := XJᵀ * XJ
    let b : J → EuclideanSpace ℝ (Fin n) := fun k ↦ matCol (X * Matrix.diagonal s) k.1
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (XJ *ᵥ fun k : J ↦ w k.1)
    let w' : Fin c → ℝ := fun j' ↦
      if h : j' ∈ J then w j' + (HJ⁻¹ ⟨j', h⟩ j₂ / HJ⁻¹ j₂ j₂) * (q j₂.1 - w j₂.1) else w j'
    w' j₂.1 = q j₂.1 ∧
      WithLp.toLp 2 (XJ *ᵥ fun k : J ↦ w' k.1) = projNHP b j₂ (z₂ : ℝ) y ∧
      ∑ j ∈ J.erase j₂.1, w' j • matCol X j =
        projNHP b j₂ (z₂ : ℝ) y - q j₂.1 • matCol X j₂.1 := by
  intro XJ HJ b y w'
  have hb : LinearIndependent ℝ b := linearIndependent_scaled_matCol hX hs
  have hHpos : HJ.PosDef := by
    rw [show HJ = Matrix.gram ℝ (fun k : J ↦ matCol X k.1) from
      (gram_submatrix_eq_transpose_mul X).symm]
    exact Matrix.posDef_gram_of_linearIndependent hX
  have hHdiag : HJ⁻¹ j₂ j₂ ≠ 0 := ne_of_gt hHpos.inv.diag_pos
  have hw'j2 : w' j₂.1 = q j₂.1 := by
    simp only [w', j₂.2, ↓reduceDIte, div_self hHdiag, one_mul]
    ring
  have hMulVecSum : ∀ v : J → ℝ,
      WithLp.toLp 2 (XJ *ᵥ v) = ∑ k : J, v k • matCol X k.1 := by
    intro v
    ext i
    simp [XJ, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hyEq : y = ∑ k : J, (w k.1 / s k.1) • b k := by
    rw [show y = ∑ k : J, w k.1 • matCol X k.1 from hMulVecSum (fun k ↦ w k.1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show b k = s k.1 • matCol X k.1 from matCol_mul_diagonal X s k.1, smul_smul,
      div_mul_cancel₀ _ (hs k)]
  have hProj : WithLp.toLp 2 (XJ *ᵥ fun k : J ↦ w' k.1) = projNHP b j₂ (z₂ : ℝ) y := by
    rw [hyEq, projNHP_eq_sum_obqCoordUpdate hb (fun k ↦ w k.1 / s k.1) j₂ (z₂ : ℝ),
      hMulVecSum (fun k ↦ w' k.1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show b k = s k.1 • matCol X k.1 from matCol_mul_diagonal X s k.1, smul_smul]
    congr 1
    have hGramB : Matrix.gram ℝ b =
        ((X * Matrix.diagonal s).submatrix id (fun m : J ↦ (m : Fin c)))ᵀ *
          ((X * Matrix.diagonal s).submatrix id (fun m : J ↦ (m : Fin c))) :=
      gram_submatrix_eq_transpose_mul (X * Matrix.diagonal s)
    have hdz : (z₂ : ℝ) - w j₂.1 / s j₂.1 = (q j₂.1 - w j₂.1) / s j₂.1 := by
      rw [hq]
      field_simp [hs j₂]
    have hcancel := obqCoordUpdate_scaled_eq X s q w hX hs k j₂
    simp only [w', k.2, ↓reduceDIte]
    rw [add_mul, div_mul_cancel₀ _ (hs k), hGramB, hdz, mul_comm _ (s k.1), hcancel]
  have hRes : ∑ j ∈ J.erase j₂.1, w' j • matCol X j =
      projNHP b j₂ (z₂ : ℝ) y - q j₂.1 • matCol X j₂.1 := by
    have hAttach : ∑ k : J, w' k.1 • matCol X k.1 = ∑ j ∈ J, w' j • matCol X j := by
      rw [← Finset.sum_coe_sort J (fun j ↦ w' j • matCol X j)]
    have hSplit : ∑ j ∈ J, w' j • matCol X j =
        w' j₂.1 • matCol X j₂.1 + ∑ j ∈ J.erase j₂.1, w' j • matCol X j :=
      (Finset.add_sum_erase J (fun j ↦ w' j • matCol X j) j₂.2).symm
    rw [← hProj, hMulVecSum, hAttach, hSplit, hw'j2, add_sub_cancel_left]
  exact ⟨hw'j2, hProj, hRes⟩

end TheoremOBQBabai

section CorollaryOBQSelection

/-- Point-to-hyperplane Euclidean distance `Metric.infDist` equals `‖projNHP b j₂ z₂ y - y‖`. -/
theorem infDist_nhpAffine_eq_norm_projNHP_sub {n : ℕ} {ι : Type*}
    (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist y (nhpAffine b j₂ z₂ : Set (EuclideanSpace ℝ (Fin n))) =
      ‖projNHP b j₂ z₂ y - y‖ := by
  rw [Metric.infDist_eq_iInf]
  have : Nonempty (nhpAffine b j₂ z₂ : Set (EuclideanSpace ℝ (Fin n))) :=
    ⟨⟨z₂ • b j₂, smul_basis_mem_nhpAffine b j₂ z₂⟩⟩
  apply le_antisymm
  · refine (ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact dist_nonneg⟩
      ⟨projNHP b j₂ z₂ y, projNHP_mem_nhpAffine b j₂ z₂ y⟩).trans ?_
    rw [dist_comm, dist_eq_norm]
  · refine le_ciInf fun p ↦ ?_
    rw [dist_comm, dist_eq_norm]
    exact projNHP_minimizes b j₂ z₂ y p.1 p.2

/-- Set-infimum formulation of the point-to-hyperplane Euclidean distance. -/
theorem sInf_dist_nhpAffine_eq_norm_projNHP_sub {n : ℕ} {ι : Type*}
    (b : ι → EuclideanSpace ℝ (Fin n)) (j₂ : ι) (z₂ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    sInf {d : ℝ | ∃ p ∈ nhpAffine b j₂ z₂, d = ‖p - y‖} = ‖projNHP b j₂ z₂ y - y‖ := by
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro d ⟨p, _, rfl⟩; exact norm_nonneg _⟩
      ⟨projNHP b j₂ z₂ y, projNHP_mem_nhpAffine b j₂ z₂ y, rfl⟩
  · refine le_csInf ⟨‖projNHP b j₂ z₂ y - y‖,
        ⟨projNHP b j₂ z₂ y, projNHP_mem_nhpAffine b j₂ z₂ y, rfl⟩⟩ ?_
    rintro d ⟨p, hp, rfl⟩
    exact projNHP_minimizes b j₂ z₂ y p hp

/-- Norm of the 1D projection of `b j₂` onto the dual direction `ℝ ∙ obqDualVec b j₂` equals
`1 / ‖obqDualVec b j₂‖`. -/
theorem norm_starProjection_obqDualVec_basis {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b) (j₂ : ι) :
    ‖(ℝ ∙ obqDualVec b j₂).starProjection (b j₂)‖ = 1 / ‖obqDualVec b j₂‖ := by
  rw [Submodule.starProjection_singleton, obqDualVec_inner_self_basis hb j₂, norm_smul,
    Real.norm_eq_abs]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [abs_of_pos (div_pos one_pos (obqDualVec_norm_sq_pos hb j₂))]
  have hpos : 0 < ‖obqDualVec b j₂‖ := obqDualVec_norm_pos hb j₂
  field_simp [ne_of_gt hpos]

/-- Exact Euclidean distance from `y = ∑ j, ζ j • b j` to the nearest hyperplane
`nhpAffine b j₂ z₂`: `‖projNHP b j₂ z₂ y - y‖ = |z₂ - ζ j₂| / ‖obqDualVec b j₂‖`. -/
theorem norm_projNHP_sub_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (ζ : ι → ℝ) (j₂ : ι) (z₂ : ℝ) :
    ‖projNHP b j₂ z₂ (∑ j : ι, ζ j • b j) - (∑ j : ι, ζ j • b j)‖ =
      |z₂ - ζ j₂| / ‖obqDualVec b j₂‖ := by
  rw [projNHP_sub_eq_smul_obqDualVec hb ζ j₂ z₂, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (obqDualVec_norm_sq_pos hb j₂)]
  have hpos : 0 < ‖obqDualVec b j₂‖ := obqDualVec_norm_pos hb j₂
  field_simp [ne_of_gt hpos]

/-- Squared Euclidean distance from `y = ∑ j, ζ j • b j` to `nhpAffine b j₂ z₂` equals
`(z₂ - ζ j₂) ^ 2 / (gram ℝ b)⁻¹ j₂ j₂`. -/
theorem norm_projNHP_sub_sq_eq {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → EuclideanSpace ℝ (Fin n)} (hb : LinearIndependent ℝ b)
    (ζ : ι → ℝ) (j₂ : ι) (z₂ : ℝ) :
    ‖projNHP b j₂ z₂ (∑ j : ι, ζ j • b j) - (∑ j : ι, ζ j • b j)‖ ^ 2 =
      (z₂ - ζ j₂) ^ 2 / (Matrix.gram ℝ b)⁻¹ j₂ j₂ := by
  rw [norm_projNHP_sub_eq hb ζ j₂ z₂, div_pow, sq_abs, obqDualVec_norm_sq hb]

/-- For the scaled basis `b k = matCol (X * diag(s)) k`, the squared Euclidean distance from the
target residual `y = ∑ k : J, w k • X[:, k]` to candidate hyperplane `nhpAffine b j (z j)` equals
the OBQ selection score `obqSelectionScore X q w j`. -/
theorem norm_projNHP_sub_sq_eq_obqSelectionScore {n c : ℕ} {J : Finset (Fin c)}
    (X : Matrix (Fin n) (Fin c) ℝ) (s w q : Fin c → ℝ) (z : Fin c → ℤ)
    (hX : LinearIndependent ℝ (fun k : J ↦ matCol X k.1))
    (hs : ∀ k : J, s k.1 ≠ 0) (hq : ∀ k : J, q k.1 = s k.1 * (z k.1 : ℝ)) (j : J) :
    let b : J → EuclideanSpace ℝ (Fin n) := fun k ↦ matCol (X * Matrix.diagonal s) k.1
    let y : EuclideanSpace ℝ (Fin n) := ∑ k : J, w k.1 • matCol X k.1
    ‖projNHP b j (z j.1 : ℝ) y - y‖ ^ 2 = obqSelectionScore X q w j := by
  intro b y
  have hb : LinearIndependent ℝ b := linearIndependent_scaled_matCol hX hs
  have hyEq : y = ∑ k : J, (w k.1 / s k.1) • b k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show b k = s k.1 • matCol X k.1 from matCol_mul_diagonal X s k.1, smul_smul,
      div_mul_cancel₀ _ (hs k)]
  rw [hyEq, norm_projNHP_sub_sq_eq hb (fun k ↦ w k.1 / s k.1) j (z j.1 : ℝ)]
  have hGramB : Matrix.gram ℝ b =
      ((X * Matrix.diagonal s).submatrix id (fun m : J ↦ (m : Fin c)))ᵀ *
        ((X * Matrix.diagonal s).submatrix id (fun m : J ↦ (m : Fin c))) :=
    gram_submatrix_eq_transpose_mul (X * Matrix.diagonal s)
  rw [hGramB, scaled_gram_inv_apply X s hX hs j j, obqSelectionScore_def]
  have hdz : (z j.1 : ℝ) - w j.1 / s j.1 = (q j.1 - w j.1) / s j.1 := by
    rw [hq j]
    field_simp [hs j]
  rw [hdz]
  have hHpos : ((X.submatrix id (fun k : J ↦ (k : Fin c)))ᵀ *
      (X.submatrix id (fun k : J ↦ (k : Fin c)))).PosDef := by
    rw [← gram_submatrix_eq_transpose_mul X]
    exact Matrix.posDef_gram_of_linearIndependent hX
  have hHdiag : ((X.submatrix id (fun k : J ↦ (k : Fin c)))ᵀ *
      (X.submatrix id (fun k : J ↦ (k : Fin c))))⁻¹ j j ≠ 0 :=
    ne_of_gt hHpos.inv.diag_pos
  have hsj : s j.1 ≠ 0 := hs j
  field_simp [hsj, hHdiag]

/-- OBQ dimension selection characterization: a coordinate `jStar : J` minimizes
`obqSelectionScore X q w` over `J` if and only if `jStar` minimizes the Euclidean distance from
the target residual `y` to the candidate nearest hyperplane `nhpAffine b j (z j)`. -/
theorem obq_selection_iff_nearest_hyperplane {n c : ℕ} {J : Finset (Fin c)}
    (X : Matrix (Fin n) (Fin c) ℝ) (s w q : Fin c → ℝ) (z : Fin c → ℤ)
    (hX : LinearIndependent ℝ (fun k : J ↦ matCol X k.1))
    (hs : ∀ k : J, s k.1 ≠ 0) (hq : ∀ k : J, q k.1 = s k.1 * (z k.1 : ℝ)) (jStar : J) :
    let b : J → EuclideanSpace ℝ (Fin n) := fun k ↦ matCol (X * Matrix.diagonal s) k.1
    let y : EuclideanSpace ℝ (Fin n) := ∑ k : J, w k.1 • matCol X k.1
    (∀ j : J, obqSelectionScore X q w jStar ≤ obqSelectionScore X q w j) ↔
      (∀ j : J, ‖projNHP b jStar (z jStar.1 : ℝ) y - y‖ ≤ ‖projNHP b j (z j.1 : ℝ) y - y‖) := by
  intro b y
  constructor <;> intro h j
  · have hsq : ‖projNHP b jStar (z jStar.1 : ℝ) y - y‖ ^ 2 ≤
        ‖projNHP b j (z j.1 : ℝ) y - y‖ ^ 2 := by
      rw [norm_projNHP_sub_sq_eq_obqSelectionScore X s w q z hX hs hq jStar,
        norm_projNHP_sub_sq_eq_obqSelectionScore X s w q z hX hs hq j]
      exact h j
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rw [← norm_projNHP_sub_sq_eq_obqSelectionScore X s w q z hX hs hq jStar,
      ← norm_projNHP_sub_sq_eq_obqSelectionScore X s w q z hX hs hq j]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h j)

/-- `Metric.infDist` form of the OBQ dimension selection characterization. -/
theorem obq_selection_iff_infDist_nhpAffine {n c : ℕ} {J : Finset (Fin c)}
    (X : Matrix (Fin n) (Fin c) ℝ) (s w q : Fin c → ℝ) (z : Fin c → ℤ)
    (hX : LinearIndependent ℝ (fun k : J ↦ matCol X k.1))
    (hs : ∀ k : J, s k.1 ≠ 0) (hq : ∀ k : J, q k.1 = s k.1 * (z k.1 : ℝ)) (jStar : J) :
    let b : J → EuclideanSpace ℝ (Fin n) := fun k ↦ matCol (X * Matrix.diagonal s) k.1
    let y : EuclideanSpace ℝ (Fin n) := ∑ k : J, w k.1 • matCol X k.1
    (∀ j : J, obqSelectionScore X q w jStar ≤ obqSelectionScore X q w j) ↔
      (∀ j : J,
        Metric.infDist y (nhpAffine b jStar (z jStar.1 : ℝ) : Set (EuclideanSpace ℝ (Fin n))) ≤
          Metric.infDist y (nhpAffine b j (z j.1 : ℝ) : Set (EuclideanSpace ℝ (Fin n)))) := by
  intro b y
  simp_rw [infDist_nhpAffine_eq_norm_projNHP_sub]
  exact obq_selection_iff_nearest_hyperplane X s w q z hX hs hq jStar

end CorollaryOBQSelection

section NonVacuityWitness

/-- Concrete non-degenerate 3D witness (`n = 3, c = 3`) with a non-orthogonal basis, non-uniform
nonzero scales, nonzero error propagation between distinct coordinates, and a strict unique
nearest-hyperplane minimizer verifying the joint hypotheses and conclusions of both OBQ geometry
theorems. -/
theorem obqGeometry_3d_witness :
    ∃ (X : Matrix (Fin 3) (Fin 3) ℝ) (s w q : Fin 3 → ℝ) (z : Fin 3 → ℤ)
      (j₁ j₂ : ↥(Finset.univ : Finset (Fin 3))),
      let J : Finset (Fin 3) := Finset.univ
      let XJ := X.submatrix id (fun k : J ↦ (k : Fin 3))
      let HJ := XJᵀ * XJ
      let b : J → EuclideanSpace ℝ (Fin 3) := fun k ↦ matCol (X * Matrix.diagonal s) k.1
      let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (XJ *ᵥ fun k : J ↦ w k.1)
      let w' : Fin 3 → ℝ := fun j' ↦
        if h : j' ∈ J then w j' + (HJ⁻¹ ⟨j', h⟩ j₂ / HJ⁻¹ j₂ j₂) * (q j₂.1 - w j₂.1) else w j'
      j₁ ≠ j₂ ∧
      ⟪matCol X j₁.1, matCol X j₂.1⟫_ℝ ≠ 0 ∧
      LinearIndependent ℝ (fun k : J ↦ matCol X k.1) ∧
      (∀ k : J, s k.1 ≠ 0) ∧
      (∀ k : J, q k.1 = s k.1 * (z k.1 : ℝ)) ∧
      w' j₁.1 ≠ w j₁.1 ∧
      WithLp.toLp 2 (XJ *ᵥ fun k : J ↦ w' k.1) = projNHP b j₂ (z j₂.1 : ℝ) y ∧
      (∀ j : J, obqSelectionScore X q w j₂ ≤ obqSelectionScore X q w j) ∧
      (∀ j : J,
        Metric.infDist (∑ k : J, w k.1 • matCol X k.1)
          (nhpAffine b j₂ (z j₂.1 : ℝ) : Set (EuclideanSpace ℝ (Fin 3))) ≤
        Metric.infDist (∑ k : J, w k.1 • matCol X k.1)
          (nhpAffine b j (z j.1 : ℝ) : Set (EuclideanSpace ℝ (Fin 3)))) := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
  let s : Fin 3 → ℝ := ![2, 1, 2]
  let w : Fin 3 → ℝ := ![1, (1 : ℝ) / 2, 1]
  let z : Fin 3 → ℤ := ![0, 0, 0]
  let q : Fin 3 → ℝ := ![0, 0, 0]
  let J : Finset (Fin 3) := Finset.univ
  let j₁ : J := ⟨0, Finset.mem_univ 0⟩
  let j₂ : J := ⟨1, Finset.mem_univ 1⟩
  have hsumJ : ∀ f : J → ℝ,
      ∑ x : J, f x =
        f ⟨0, Finset.mem_univ 0⟩ + f ⟨1, Finset.mem_univ 1⟩ + f ⟨2, Finset.mem_univ 2⟩ := by
    intro f
    rw [Finset.univ_eq_attach]
    simp [J, Fin.sum_univ_three]
  have hne : j₁ ≠ j₂ := by decide
  have hnonorth : ⟪matCol X j₁.1, matCol X j₂.1⟫_ℝ ≠ 0 := by
    have hval : ⟪matCol X j₁.1, matCol X j₂.1⟫_ℝ = 1 := by
      simp [j₁, j₂, X, matCol_def, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_three]
    rw [hval]
    norm_num
  have hX : LinearIndependent ℝ (fun k : J ↦ matCol X k.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hcoord : ∀ i : Fin 3, ∑ m : J, g m * X i m.1 = 0 := by
      intro i
      have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hg
      simpa [Finset.sum_apply, matCol_apply] using hi
    have h0 := hcoord 0
    have h1 := hcoord 1
    have h2 := hcoord 2
    rw [hsumJ] at h0 h1 h2
    simp [X] at h0 h1 h2
    rcases k with ⟨⟨k, hklt⟩, hk⟩
    match k, hklt with
    | 0, _ => change g ⟨0, Finset.mem_univ 0⟩ = 0; linarith
    | 1, _ => change g ⟨1, Finset.mem_univ 1⟩ = 0; linarith
    | 2, _ => change g ⟨2, Finset.mem_univ 2⟩ = 0; linarith
  have hs : ∀ k : J, s k.1 ≠ 0 := by
    rintro ⟨k, _⟩; fin_cases k <;> simp [s]
  have hq : ∀ k : J, q k.1 = s k.1 * (z k.1 : ℝ) := by
    rintro ⟨k, _⟩; fin_cases k <;> simp [q, s, z]
  have hHinv :
      ((X.submatrix id (fun k : J ↦ (k : Fin 3)))ᵀ *
        (X.submatrix id (fun k : J ↦ (k : Fin 3))))⁻¹ =
      (Matrix.of ![![(3 : ℝ), -2, 1], ![-2, 2, -1], ![1, -1, 1]]).submatrix
        Subtype.val Subtype.val := by
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Subtype.mk.injEq]
    rw [hsumJ]
    fin_cases a <;> fin_cases b <;> simp [X, Fin.sum_univ_three] <;> norm_num
  have hbabai := obq_error_propagation_eq_babai_projection X s w q hX hs j₂ (z j₂.1) (hq j₂)
  have hw'ne :
      (if h : j₁.1 ∈ J then
        w j₁.1 + (((X.submatrix id (fun k : J ↦ (k : Fin 3)))ᵀ *
          (X.submatrix id (fun k : J ↦ (k : Fin 3))))⁻¹ ⟨j₁.1, h⟩ j₂ /
          ((X.submatrix id (fun k : J ↦ (k : Fin 3)))ᵀ *
          (X.submatrix id (fun k : J ↦ (k : Fin 3))))⁻¹ j₂ j₂) * (q j₂.1 - w j₂.1)
      else w j₁.1) ≠ w j₁.1 := by
    simp only [j₁.2, ↓reduceDIte]
    rw [hHinv]
    simp [j₁, j₂, q, w]
  have hmin : ∀ j : J, obqSelectionScore X q w j₂ ≤ obqSelectionScore X q w j := by
    rintro ⟨k, hk⟩
    simp only [obqSelectionScore_def, hHinv, Matrix.submatrix_apply]
    fin_cases k <;> simp [j₂, q, w] <;> norm_num
  have hinf := (obq_selection_iff_infDist_nhpAffine X s w q z hX hs hq j₂).mp hmin
  exact ⟨X, s, w, q, z, j₁, j₂, hne, hnonorth, hX, hs, hq, hw'ne, hbabai.2.1, hmin, hinf⟩

end NonVacuityWitness

end Papers.arxiv_2507_18553
