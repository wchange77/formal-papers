module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Square Block Partitions of Discrete 2D Images

Discrete 2D pixel-grid geometry and square `m × m` block partitions of `n × n` Euclidean images
`EuclideanSpace ℝ (Fin n × Fin n)` for blocked Gibbs and MALA-within-Gibbs sampling. Pixels
`p = (col, row) : Fin n × Fin n` follow column-major indexing so `p.1` indexes columns
(horizontal axis) and `p.2` indexes rows (vertical axis).

## Main declarations

* `Papers.«arxiv-2409.09810».blockPixelEquiv`: equivalence
  `(Fin (n / m) × Fin (n / m)) × (Fin m × Fin m) ≃ Fin n × Fin n` when `m ∣ n`.
* `Papers.«arxiv-2409.09810».imageBlock`, `Papers.«arxiv-2409.09810».embedImageBlock`,
  `Papers.«arxiv-2409.09810».updateImageBlock`: continuous linear block extraction, isometric
  zero-padded block embedding, and single-block Gibbs replacement, together with orthogonal
  inner-product and Parseval norm decompositions.
* `Papers.«arxiv-2409.09810».matrixBlock`: submatrix block extraction of size `m² × m²` from an
  `n² × n²` matrix, with transpose, block-multiplication, and Euclidean action decompositions.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 1 (Notation, lines 231–242) and Section 2.2
  (`\label{sec:MLwG_not_alg}`, lines 329–355): column-major image stacking, `m × m` square block
  partition with `m ∣ n`, block extraction `x_i`, single-block Gibbs state updates, and submatrix
  blocks `C_{ij}` (`\label{def:local}`, line 429).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_09810

/-- Equivalence between block-local coordinates in `(Fin (n / m) × Fin (n / m)) × (Fin m × Fin m)`
and global column-major pixel coordinates in `Fin n × Fin n` when `m ∣ n`. -/
@[expose] def blockPixelEquiv {n m : ℕ} (hm : m ∣ n) :
    (Fin (n / m) × Fin (n / m)) × (Fin m × Fin m) ≃ Fin n × Fin n where
  toFun iu :=
    have hlt : ∀ (b : Fin (n / m)) (p : Fin m), b.1 * m + p.1 < n := fun b p ↦ by
      calc b.1 * m + p.1 < (b.1 + 1) * m := by have := p.2; linarith
        _ ≤ n / m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt b.2)
        _ = n := Nat.div_mul_cancel hm
    (⟨iu.1.1.1 * m + iu.2.1.1, hlt iu.1.1 iu.2.1⟩, ⟨iu.1.2.1 * m + iu.2.2.1, hlt iu.1.2 iu.2.2⟩)
  invFun p :=
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rcases zero_dvd_iff.mp hm with rfl; exact p.1.elim0
      · exact hpos
    ((⟨p.1.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr ((Nat.div_mul_cancel hm).symm ▸ p.1.2)⟩,
      ⟨p.2.1 / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr ((Nat.div_mul_cancel hm).symm ▸ p.2.2)⟩),
     (⟨p.1.1 % m, Nat.mod_lt _ hm_pos⟩, ⟨p.2.1 % m, Nat.mod_lt _ hm_pos⟩))
  left_inv := by
    rintro ⟨⟨bx, by_⟩, ⟨px, py⟩⟩
    have hm_pos : 0 < m := Nat.zero_lt_of_lt px.2
    ext <;> dsimp
    · rw [Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt px.2, add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt py.2, add_zero]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt px.2]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt py.2]
  right_inv := by rintro ⟨x, y⟩; ext <;> dsimp <;> exact Nat.div_add_mod' _ _

/-- Coordinate formulas for `blockPixelEquiv`. -/
theorem blockPixelEquiv_def {n m : ℕ} (hm : m ∣ n)
    (iu : (Fin (n / m) × Fin (n / m)) × (Fin m × Fin m)) :
    (blockPixelEquiv hm iu).1.1 = iu.1.1.1 * m + iu.2.1.1 ∧
      (blockPixelEquiv hm iu).2.1 = iu.1.2.1 * m + iu.2.2.1 := by
  exact ⟨rfl, rfl⟩

@[simp, grind =] theorem blockPixelEquiv_apply {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (u : Fin m × Fin m) :
    blockPixelEquiv hm (i, u) =
      (⟨i.1.1 * m + u.1.1, (blockPixelEquiv hm (i, u)).1.2⟩,
       ⟨i.2.1 * m + u.2.1, (blockPixelEquiv hm (i, u)).2.2⟩) := by rfl

@[simp, grind =] theorem blockPixelEquiv_symm_apply {n m : ℕ} (hm : m ∣ n) (p : Fin n × Fin n) :
    (blockPixelEquiv hm).symm p =
      ((⟨p.1.1 / m, ((blockPixelEquiv hm).symm p).1.1.2⟩,
        ⟨p.2.1 / m, ((blockPixelEquiv hm).symm p).1.2.2⟩),
       (⟨p.1.1 % m, ((blockPixelEquiv hm).symm p).2.1.2⟩,
        ⟨p.2.1 % m, ((blockPixelEquiv hm).symm p).2.2.2⟩)) := by rfl

/-- Continuous linear extraction of the `i`-th `m × m` block from an `n × n` Euclidean image. -/
noncomputable def imageBlock {n m : ℕ} (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m)) :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun u ↦ x.ofLp (blockPixelEquiv hm (i, u))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Unapplied defining formula for `imageBlock`. -/
theorem imageBlock_def {n m : ℕ} (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m))
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    imageBlock hm i x = WithLp.toLp 2 fun u ↦ x.ofLp (blockPixelEquiv hm (i, u)) := by rfl

@[simp, grind =] theorem imageBlock_apply {n m : ℕ} (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m))
    (x : EuclideanSpace ℝ (Fin n × Fin n)) (u : Fin m × Fin m) :
    (imageBlock hm i x).ofLp u = x.ofLp (blockPixelEquiv hm (i, u)) := by rfl

/-- Continuous linear zero-padded embedding of an `m × m` block into block position `i`. -/
noncomputable def embedImageBlock {n m : ℕ} (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m)) :
    EuclideanSpace ℝ (Fin m × Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun p ↦
        if ((blockPixelEquiv hm).symm p).1 = i then z.ofLp ((blockPixelEquiv hm).symm p).2 else 0
      map_add' := fun _ _ ↦ by ext; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

/-- Unapplied defining formula for `embedImageBlock`. -/
theorem embedImageBlock_def {n m : ℕ} (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m))
    (z : EuclideanSpace ℝ (Fin m × Fin m)) :
    embedImageBlock hm i z = WithLp.toLp 2 fun p ↦
      if ((blockPixelEquiv hm).symm p).1 = i then z.ofLp ((blockPixelEquiv hm).symm p).2
      else 0 := by rfl

@[simp, grind =] theorem embedImageBlock_apply {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (z : EuclideanSpace ℝ (Fin m × Fin m)) (p : Fin n × Fin n) :
    (embedImageBlock hm i z).ofLp p =
      if ((blockPixelEquiv hm).symm p).1 = i then z.ofLp ((blockPixelEquiv hm).symm p).2
      else 0 := by rfl

@[simp, grind =] theorem imageBlock_embedImageBlock_same {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (z : EuclideanSpace ℝ (Fin m × Fin m)) :
    imageBlock hm i (embedImageBlock hm i z) = z := by
  ext u; simp only [imageBlock_apply, embedImageBlock_apply, Equiv.symm_apply_apply, ↓reduceIte]

/-- Extracting block `i` from a zero-padded embedding at a distinct block `j ≠ i` yields zero. -/
theorem imageBlock_embedImageBlock_of_ne {n m : ℕ} (hm : m ∣ n)
    {i j : Fin (n / m) × Fin (n / m)} (hij : i ≠ j) (z : EuclideanSpace ℝ (Fin m × Fin m)) :
    imageBlock hm i (embedImageBlock hm j z) = 0 := by
  ext u; simp only [imageBlock_apply, embedImageBlock_apply, Equiv.symm_apply_apply, hij,
    ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]

/-- Inner-product decomposition of `n × n` Euclidean images across `(n / m) × (n / m)` blocks. -/
theorem inner_eq_sum_inner_imageBlock {n m : ℕ} (hm : m ∣ n)
    (x y : EuclideanSpace ℝ (Fin n × Fin n)) :
    ⟪x, y⟫_ℝ = ∑ i, ⟪imageBlock hm i x, imageBlock hm i y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, imageBlock_apply]
  rw [← (blockPixelEquiv hm).sum_comp, Fintype.sum_prod_type]

/-- Squared Euclidean norm decomposition `∑ i, ‖imageBlock hm i x‖ ^ 2 = ‖x‖ ^ 2`. -/
theorem sum_norm_imageBlock_sq {n m : ℕ} (hm : m ∣ n) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∑ i, ‖imageBlock hm i x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, inner_eq_sum_inner_imageBlock hm]

/-- Embedding a single block preserves the Euclidean norm isometrically. -/
@[simp, grind =] theorem norm_embedImageBlock {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (z : EuclideanSpace ℝ (Fin m × Fin m)) :
    ‖embedImageBlock hm i z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← sum_norm_imageBlock_sq hm (embedImageBlock hm i z),
    Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [imageBlock_embedImageBlock_of_ne hm hji, norm_zero]; norm_num)
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    imageBlock_embedImageBlock_same]

/-- Every block projection `imageBlock hm i` has norm bounded by `‖x‖` (operator norm `≤ 1`). -/
theorem norm_imageBlock_le {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    ‖imageBlock hm i x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← sum_norm_imageBlock_sq hm x]
  exact Finset.single_le_sum (f := fun j ↦ ‖imageBlock hm j x‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Operator norm bound `‖imageBlock hm i‖ ≤ 1`. -/
theorem opNorm_imageBlock_le_one {n m : ℕ} (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m)) :
    ‖imageBlock hm i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa only [one_mul] using norm_imageBlock_le hm i x

/-- Partition of unity `∑ i, embedImageBlock hm i (imageBlock hm i x) = x`. -/
@[simp] theorem sum_embedImageBlock_imageBlock {n m : ℕ} (hm : m ∣ n)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∑ i, embedImageBlock hm i (imageBlock hm i x) = x := by
  ext p; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp only [embedImageBlock_apply, imageBlock_apply]
  rw [Finset.sum_ite_eq Finset.univ ((blockPixelEquiv hm).symm p).1]
  simp only [Finset.mem_univ, ↓reduceIte, Prod.mk.eta, Equiv.apply_symm_apply]

@[simp, grind =] theorem inner_embedImageBlock_right {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (x : EuclideanSpace ℝ (Fin n × Fin n))
    (z : EuclideanSpace ℝ (Fin m × Fin m)) :
    ⟪x, embedImageBlock hm i z⟫_ℝ = ⟪imageBlock hm i x, z⟫_ℝ := by
  rw [inner_eq_sum_inner_imageBlock hm x (embedImageBlock hm i z),
    Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [imageBlock_embedImageBlock_of_ne hm hji, inner_zero_right])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    imageBlock_embedImageBlock_same]

@[simp, grind =] theorem inner_embedImageBlock_left {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (z : EuclideanSpace ℝ (Fin m × Fin m))
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    ⟪embedImageBlock hm i z, x⟫_ℝ = ⟪z, imageBlock hm i x⟫_ℝ := by
  rw [real_inner_comm, inner_embedImageBlock_right, real_inner_comm]

/-- Embedding a single pixel basis vector in block `i` produces the global basis vector at
`blockPixelEquiv hm (i, u)`. -/
theorem embedImageBlock_single {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (u : Fin m × Fin m) (a : ℝ) :
    embedImageBlock hm i (EuclideanSpace.single u a) =
      EuclideanSpace.single (blockPixelEquiv hm (i, u)) a := by
  ext p; simp only [embedImageBlock_apply, PiLp.ofLp_single, Pi.single_apply]
  by_cases hp : p = blockPixelEquiv hm (i, u)
  · subst hp; simp only [Equiv.symm_apply_apply, ↓reduceIte]
  · simp only [hp, ↓reduceIte]; split_ifs with hi hmod
    · exact absurd ((blockPixelEquiv hm).symm_apply_eq.mp (Prod.ext hi hmod)) hp
    · rfl
    · rfl

/-- Single-block Gibbs update replacing the `i`-th `m × m` block of `x` by `z`. -/
noncomputable def updateImageBlock {n m : ℕ} (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m))
    (x : EuclideanSpace ℝ (Fin n × Fin n)) (z : EuclideanSpace ℝ (Fin m × Fin m)) :
    EuclideanSpace ℝ (Fin n × Fin n) :=
  x + embedImageBlock hm i (z - imageBlock hm i x)

/-- Defining formula for `updateImageBlock`. -/
theorem updateImageBlock_def {n m : ℕ} (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m))
    (x : EuclideanSpace ℝ (Fin n × Fin n)) (z : EuclideanSpace ℝ (Fin m × Fin m)) :
    updateImageBlock hm i x z = x + embedImageBlock hm i (z - imageBlock hm i x) := by rfl

@[simp, grind =] theorem updateImageBlock_apply {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (x : EuclideanSpace ℝ (Fin n × Fin n))
    (z : EuclideanSpace ℝ (Fin m × Fin m)) (p : Fin n × Fin n) :
    (updateImageBlock hm i x z).ofLp p =
      if ((blockPixelEquiv hm).symm p).1 = i then z.ofLp ((blockPixelEquiv hm).symm p).2
      else x.ofLp p := by
  simp only [updateImageBlock_def, WithLp.ofLp_add, Pi.add_apply, embedImageBlock_apply,
    WithLp.ofLp_sub, Pi.sub_apply, imageBlock_apply]
  split_ifs with h
  · rw [← h, Prod.mk.eta, Equiv.apply_symm_apply, add_sub_cancel]
  · simp

@[simp, grind =] theorem updateImageBlock_imageBlock_self {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    updateImageBlock hm i x (imageBlock hm i x) = x := by
  simp [updateImageBlock_def]

@[simp, grind =] theorem imageBlock_updateImageBlock_same {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (x : EuclideanSpace ℝ (Fin n × Fin n))
    (z : EuclideanSpace ℝ (Fin m × Fin m)) :
    imageBlock hm i (updateImageBlock hm i x z) = z := by
  rw [updateImageBlock_def, map_add, imageBlock_embedImageBlock_same, add_sub_cancel]

/-- Updating block `j ≠ i` leaves block `i` unchanged. -/
theorem imageBlock_updateImageBlock_of_ne {n m : ℕ} (hm : m ∣ n)
    {i j : Fin (n / m) × Fin (n / m)} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) (z : EuclideanSpace ℝ (Fin m × Fin m)) :
    imageBlock hm i (updateImageBlock hm j x z) = imageBlock hm i x := by
  rw [updateImageBlock_def, map_add, imageBlock_embedImageBlock_of_ne hm hij, add_zero]

/-- Updating the same block twice keeps only the second replacement. -/
@[simp] theorem updateImageBlock_updateImageBlock_same {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (x : EuclideanSpace ℝ (Fin n × Fin n))
    (z₁ z₂ : EuclideanSpace ℝ (Fin m × Fin m)) :
    updateImageBlock hm i (updateImageBlock hm i x z₁) z₂ = updateImageBlock hm i x z₂ := by
  ext p; simp only [updateImageBlock_apply]; split_ifs <;> rfl

/-- Updates at distinct blocks `i ≠ j` commute. -/
theorem updateImageBlock_comm {n m : ℕ} (hm : m ∣ n)
    {i j : Fin (n / m) × Fin (n / m)} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin n × Fin n))
    (zᵢ zⱼ : EuclideanSpace ℝ (Fin m × Fin m)) :
    updateImageBlock hm i (updateImageBlock hm j x zⱼ) zᵢ =
      updateImageBlock hm j (updateImageBlock hm i x zᵢ) zⱼ := by
  ext p
  rw [updateImageBlock_apply, updateImageBlock_apply, updateImageBlock_apply,
    updateImageBlock_apply]
  split_ifs with h₁ h₂ h₂
  · exact absurd (h₁.symm.trans h₂) hij
  · rfl
  · rfl
  · rfl

/-- Difference between two updates of the same state `x` on block `i`. -/
theorem updateImageBlock_sub_updateImageBlock {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (x : EuclideanSpace ℝ (Fin n × Fin n))
    (z₁ z₂ : EuclideanSpace ℝ (Fin m × Fin m)) :
    updateImageBlock hm i x z₁ - updateImageBlock hm i x z₂ = embedImageBlock hm i (z₁ - z₂) := by
  simp only [updateImageBlock_def, map_sub]; abel

/-- The `(i, j)` submatrix block of size `m² × m²` extracted from an `n² × n²` matrix `C`. -/
def matrixBlock {n m : ℕ} (hm : m ∣ n) (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (i j : Fin (n / m) × Fin (n / m)) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun u v ↦ C (blockPixelEquiv hm (i, u)) (blockPixelEquiv hm (j, v))

/-- Defining formula for `matrixBlock`. -/
theorem matrixBlock_def {n m : ℕ} (hm : m ∣ n)
    (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (i j : Fin (n / m) × Fin (n / m)) :
    matrixBlock hm C i j =
      Matrix.of fun u v ↦ C (blockPixelEquiv hm (i, u)) (blockPixelEquiv hm (j, v)) := by rfl

@[simp, grind =]
theorem matrixBlock_apply {n m : ℕ} (hm : m ∣ n) (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (i j : Fin (n / m) × Fin (n / m)) (u v : Fin m × Fin m) :
    matrixBlock hm C i j u v = C (blockPixelEquiv hm (i, u)) (blockPixelEquiv hm (j, v)) := by rfl

@[simp] theorem matrixBlock_zero {n m : ℕ} (hm : m ∣ n) (i j : Fin (n / m) × Fin (n / m)) :
    matrixBlock hm 0 i j = 0 := by rfl

@[simp] theorem matrixBlock_add {n m : ℕ} (hm : m ∣ n)
    (A B : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (i j : Fin (n / m) × Fin (n / m)) :
    matrixBlock hm (A + B) i j = matrixBlock hm A i j + matrixBlock hm B i j := by rfl

@[simp] theorem matrixBlock_sub {n m : ℕ} (hm : m ∣ n)
    (A B : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (i j : Fin (n / m) × Fin (n / m)) :
    matrixBlock hm (A - B) i j = matrixBlock hm A i j - matrixBlock hm B i j := by rfl

@[simp] theorem matrixBlock_smul {n m : ℕ} (hm : m ∣ n) (r : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (i j : Fin (n / m) × Fin (n / m)) :
    matrixBlock hm (r • A) i j = r • matrixBlock hm A i j := by rfl

@[simp] theorem matrixBlock_one_same {n m : ℕ} (hm : m ∣ n) (i : Fin (n / m) × Fin (n / m)) :
    matrixBlock hm 1 i i = 1 := by
  ext u v; simp only [matrixBlock_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
    true_and]

/-- Off-diagonal blocks of the identity matrix vanish. -/
theorem matrixBlock_one_of_ne {n m : ℕ} (hm : m ∣ n)
    {i j : Fin (n / m) × Fin (n / m)} (hij : i ≠ j) : matrixBlock hm 1 i j = 0 := by
  ext u v; simp only [matrixBlock_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq,
    hij, false_and, ↓reduceIte, Matrix.zero_apply]

@[simp, grind =] theorem matrixBlock_transpose {n m : ℕ} (hm : m ∣ n)
    (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (i j : Fin (n / m) × Fin (n / m)) :
    matrixBlock hm Cᵀ i j = (matrixBlock hm C j i)ᵀ := by rfl

/-- Transpose of `matrixBlock hm C i j` equals `matrixBlock hm Cᵀ j i`. -/
theorem transpose_matrixBlock {n m : ℕ} (hm : m ∣ n)
    (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (i j : Fin (n / m) × Fin (n / m)) :
    (matrixBlock hm C i j)ᵀ = matrixBlock hm Cᵀ j i := by rfl

/-- Block-matrix multiplication rule for `matrixBlock`. -/
theorem matrixBlock_mul {n m : ℕ} (hm : m ∣ n)
    (A B : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (i j : Fin (n / m) × Fin (n / m)) :
    matrixBlock hm (A * B) i j = ∑ k, matrixBlock hm A i k * matrixBlock hm B k j := by
  ext u v
  simp only [matrixBlock_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [← (blockPixelEquiv hm).sum_comp, Fintype.sum_prod_type]

/-- Block decomposition of the Euclidean action of an `n² × n²` matrix `C`. -/
theorem imageBlock_toEuclideanCLM_eq_sum {n m : ℕ} (hm : m ∣ n)
    (C : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (i : Fin (n / m) × Fin (n / m)) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    imageBlock hm i (Matrix.toEuclideanCLM (𝕜 := ℝ) C x) =
      ∑ j, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm C i j) (imageBlock hm j x) := by
  ext u
  rw [imageBlock_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    ← (blockPixelEquiv hm).sum_comp, Fintype.sum_prod_type, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, matrixBlock_apply,
    imageBlock_apply]

end Papers.arxiv_2409_09810
