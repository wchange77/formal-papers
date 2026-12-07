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
# Zero-Boundary Finite-Difference Operators and Shear Coordinates

Discrete 1D and 2D forward finite-difference matrices with zero boundary conditions on `n × n`
pixel grids, row/operator norm bounds, coercivity, and unimodular pixelwise shear coordinate
transformations away from the bottom-right corner `(n - 1, n - 1)`.

## Main declarations

* `Papers.«arxiv-2409.09810».finDiff1D`, `Papers.«arxiv-2409.09810».vertDiff`,
  `Papers.«arxiv-2409.09810».horizDiff`, `Papers.«arxiv-2409.09810».pixelDiffCLM`,
  `Papers.«arxiv-2409.09810».pixelDiffVec`: zero-boundary 1D and 2D forward finite differences,
  row `ℓ₂` norm bounds `≤ √2`, Euclidean operator norm bounds `≤ 2`, and coercivity
  `‖x‖ ≤ n * ‖toEuclideanCLM (vertDiff n) x‖`.
* `Papers.«arxiv-2409.09810».IsBottomRightCorner`,
  `Papers.«arxiv-2409.09810».nonCornerShearMatrix`: rank-1 collapse of `pixelDiffCLM α` at the
  bottom-right corner `(n - 1, n - 1)` versus unimodular (`|det| = 1`) shear coordinate changes,
  explicit two-pixel inverse-perturbation decomposition, and surjectivity of `pixelDiffCLM α`
  at all other pixels.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 2.1 (`\label{eq:TV}`, `\label{eq:D_def}`, lines
  270–294): zero-boundary finite-difference matrices `D_n`, `D^{(v)} = I_n ⊗ D_n`, and
  `D^{(h)} = D_n ⊗ I_n`.
* Appendix A.1 (`\label{eq:phi_Hess_bound}`, lines 1079–1091): row norm bounds `≤ √2` and operator
  bounds.
* Appendix A.1 (`\label{lem:Inv_Ctrl}`, lines 1135–1154): pixelwise unimodular shear coordinate
  transformation `z = T x`.

## Formalization notes

* In `\label{lem:Inv_Ctrl}` (lines 1142–1154) of `arXiv:2409.09810`, under the zero-boundary
  finite-difference matrix `\label{eq:D_def}`, at the bottom-right corner pixel
  `IsBottomRightCorner α` both forward differences equal `-x_α`
  (`pixelDiffVec_of_isBottomRightCorner`), so `pixelDiffCLM α` has rank `1`
  (`not_surjective_pixelDiffCLM_of_isBottomRightCorner`). For every non-corner pixel
  `¬ IsBottomRightCorner α`, `nonCornerShearMatrix` gives an explicit unimodular (`|det| = 1`)
  change of variables (`abs_det_nonCornerShearMatrix`) and establishes surjectivity onto `ℝ²`
  (`surjective_pixelDiffCLM`).
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_09810

/-- One-dimensional zero-boundary forward finite-difference matrix on `Fin n`. -/
def finDiff1D (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then -1 else if i.1 + 1 = j.1 then 1 else 0

/-- Defining formula for `finDiff1D`. -/
theorem finDiff1D_def (n : ℕ) :
    finDiff1D n = Matrix.of fun i j ↦ if i = j then -1 else if i.1 + 1 = j.1 then 1 else 0 := by
  rfl

@[simp, grind =] theorem finDiff1D_apply (n : ℕ) (i j : Fin n) :
    finDiff1D n i j = if i = j then -1 else if i.1 + 1 = j.1 then 1 else 0 := by rfl

/-- Two-dimensional vertical forward finite-difference matrix `1 ⊗ₖ finDiff1D n`. -/
def vertDiff (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (finDiff1D n)

/-- Defining formula for `vertDiff`. -/
theorem vertDiff_def (n : ℕ) :
    vertDiff n = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (finDiff1D n) := by
  rfl

@[simp, grind =] theorem vertDiff_apply (n : ℕ) (α β : Fin n × Fin n) :
    vertDiff n α β = if α.1 = β.1 then finDiff1D n α.2 β.2 else 0 := by
  simp only [vertDiff, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

/-- Two-dimensional horizontal forward finite-difference matrix `finDiff1D n ⊗ₖ 1`. -/
def horizDiff (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.kroneckerMap (· * ·) (finDiff1D n) (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Defining formula for `horizDiff`. -/
theorem horizDiff_def (n : ℕ) :
    horizDiff n = Matrix.kroneckerMap (· * ·) (finDiff1D n) (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

@[simp, grind =] theorem horizDiff_apply (n : ℕ) (α β : Fin n × Fin n) :
    horizDiff n α β = if α.2 = β.2 then finDiff1D n α.1 β.1 else 0 := by
  simp only [horizDiff, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- Coordinate swap relates `horizDiff` to `vertDiff`. -/
theorem horizDiff_eq_vertDiff_swap (n : ℕ) (α β : Fin n × Fin n) :
    horizDiff n α β = vertDiff n α.swap β.swap := by
  simp only [horizDiff_apply, vertDiff_apply, Prod.fst_swap, Prod.snd_swap]

/-- Continuous linear map extracting the local `(vertical, horizontal)` finite-difference pair at
pixel `α` as a vector in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pixelDiffCLM {n : ℕ} (α : Fin n × Fin n) :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[(vertDiff n *ᵥ x.ofLp) α, (horizDiff n *ᵥ x.ofLp) α]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp [Matrix.mulVec_smul] }

/-- Defining formula for `pixelDiffCLM`. -/
theorem pixelDiffCLM_def {n : ℕ} (α : Fin n × Fin n) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    pixelDiffCLM α x = !₂[(vertDiff n *ᵥ x.ofLp) α, (horizDiff n *ᵥ x.ofLp) α] := by rfl

/-- Local `(vertical, horizontal)` finite-difference vector at pixel `α`. -/
noncomputable def pixelDiffVec {n : ℕ} (α : Fin n × Fin n)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) : EuclideanSpace ℝ (Fin 2) := pixelDiffCLM α x

/-- Defining formula for `pixelDiffVec`. -/
theorem pixelDiffVec_def {n : ℕ} (α : Fin n × Fin n) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    pixelDiffVec α x = pixelDiffCLM α x := by rfl

@[simp, grind =] theorem pixelDiffCLM_apply_zero {n : ℕ} (α : Fin n × Fin n)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    (pixelDiffCLM α x).ofLp 0 = (vertDiff n *ᵥ x.ofLp) α := by rfl

@[simp, grind =] theorem pixelDiffCLM_apply_one {n : ℕ} (α : Fin n × Fin n)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    (pixelDiffCLM α x).ofLp 1 = (horizDiff n *ᵥ x.ofLp) α := by rfl

@[simp, grind =] theorem pixelDiffVec_apply_zero {n : ℕ} (α : Fin n × Fin n)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    (pixelDiffVec α x).ofLp 0 = (vertDiff n *ᵥ x.ofLp) α := by rfl

@[simp, grind =] theorem pixelDiffVec_apply_one {n : ℕ} (α : Fin n × Fin n)
    (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    (pixelDiffVec α x).ofLp 1 = (horizDiff n *ᵥ x.ofLp) α := by rfl

/-- Squared Euclidean norm of `pixelDiffVec α x` as the sum of vertical and horizontal squares. -/
theorem norm_pixelDiffVec_sq {n : ℕ} (α : Fin n × Fin n) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    ‖pixelDiffVec α x‖ ^ 2 = ((vertDiff n *ᵥ x.ofLp) α) ^ 2 + ((horizDiff n *ᵥ x.ofLp) α) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

/-- Interior evaluation formula `(finDiff1D n *ᵥ v) i = v (i + 1) - v i` when `i + 1 < n`. -/
theorem finDiff1D_mulVec_of_lt {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (hi : i.1 + 1 < n) :
    (finDiff1D n *ᵥ v) i = v ⟨i.1 + 1, hi⟩ - v i := by
  let j₁ : Fin n := ⟨i.1 + 1, hi⟩
  have hij₁ : i ≠ j₁ := fun h ↦ by simp [j₁, Fin.ext_iff] at h
  have hrow : ∀ j : Fin n, finDiff1D n i j * v j =
      (if j = i then -v i else 0) + (if j = j₁ then v j₁ else 0) := fun j ↦ by
    rw [finDiff1D_apply]; by_cases hji : j = i
    · subst hji; simp [hij₁]
    · have hneq : i ≠ j := Ne.symm hji
      by_cases hjj₁ : j = j₁
      · subst hjj₁; simp [hji, hneq, j₁]
      · simp [hji, hneq, hjj₁, show i.1 + 1 ≠ j.1 from fun hv ↦ hjj₁ (Fin.ext hv.symm)]
  simp only [Matrix.mulVec, dotProduct, hrow, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, j₁]; ring

/-- Boundary evaluation formula `(finDiff1D n *ᵥ v) i = -v i` when `i + 1 = n`. -/
theorem finDiff1D_mulVec_of_eq {n : ℕ} (v : Fin n → ℝ) (i : Fin n) (hi : i.1 + 1 = n) :
    (finDiff1D n *ᵥ v) i = -v i := by
  have hrow : ∀ j : Fin n, finDiff1D n i j * v j = if j = i then -v i else 0 := fun j ↦ by
    rw [finDiff1D_apply]; by_cases hji : j = i
    · subst hji; simp
    · have hval : i.1 + 1 ≠ j.1 := by omega
      simp [hji, Ne.symm hji, hval]
  simp only [Matrix.mulVec, dotProduct, hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Columnwise reduction of `vertDiff n *ᵥ x` to `finDiff1D n`. -/
theorem vertDiff_mulVec_eq {n : ℕ} (x : Fin n × Fin n → ℝ) (α : Fin n × Fin n) :
    (vertDiff n *ᵥ x) α = (finDiff1D n *ᵥ fun r ↦ x (α.1, r)) α.2 := by
  simp only [Matrix.mulVec, dotProduct, vertDiff_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single α.1]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ α.1) h

/-- Rowwise reduction of `horizDiff n *ᵥ x` to `finDiff1D n`. -/
theorem horizDiff_mulVec_eq {n : ℕ} (x : Fin n × Fin n → ℝ) (α : Fin n × Fin n) :
    (horizDiff n *ᵥ x) α = (finDiff1D n *ᵥ fun c ↦ x (c, α.2)) α.1 := by
  simp only [Matrix.mulVec, dotProduct, horizDiff_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single α.2]
  · simp
  · intro r _ hr; simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ α.2) h

/-- Vertical forward difference at a non-bottom pixel `α.2 + 1 < n`. -/
theorem vertDiff_mulVec_of_lt {n : ℕ} (x : Fin n × Fin n → ℝ)
    (α : Fin n × Fin n) (h : α.2.1 + 1 < n) :
    (vertDiff n *ᵥ x) α = x (α.1, ⟨α.2.1 + 1, h⟩) - x α := by
  rw [vertDiff_mulVec_eq, finDiff1D_mulVec_of_lt _ _ h]

/-- Zero-boundary vertical difference `-x α` at a bottom-edge pixel `α.2 + 1 = n`. -/
theorem vertDiff_mulVec_of_eq {n : ℕ} (x : Fin n × Fin n → ℝ)
    (α : Fin n × Fin n) (h : α.2.1 + 1 = n) : (vertDiff n *ᵥ x) α = -x α := by
  rw [vertDiff_mulVec_eq, finDiff1D_mulVec_of_eq _ _ h]

/-- Horizontal forward difference at a non-right pixel `α.1 + 1 < n`. -/
theorem horizDiff_mulVec_of_lt {n : ℕ} (x : Fin n × Fin n → ℝ)
    (α : Fin n × Fin n) (h : α.1.1 + 1 < n) :
    (horizDiff n *ᵥ x) α = x (⟨α.1.1 + 1, h⟩, α.2) - x α := by
  rw [horizDiff_mulVec_eq, finDiff1D_mulVec_of_lt _ _ h]

/-- Zero-boundary horizontal difference `-x α` at a right-edge pixel `α.1 + 1 = n`. -/
theorem horizDiff_mulVec_of_eq {n : ℕ} (x : Fin n × Fin n → ℝ)
    (α : Fin n × Fin n) (h : α.1.1 + 1 = n) : (horizDiff n *ᵥ x) α = -x α := by
  rw [horizDiff_mulVec_eq, finDiff1D_mulVec_of_eq _ _ h]

private lemma abs_apply_le_sum_abs_finDiff1D {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    |v i| ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), |(finDiff1D n *ᵥ v) j| := by
  obtain ⟨k, hk⟩ : ∃ k, n - 1 - i.1 = k := ⟨_, rfl⟩
  induction k generalizing i with
  | zero =>
    have hi : i.1 + 1 = n := by have := i.2; omega
    have hmem : i ∈ Finset.univ.filter (i ≤ ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
    calc |v i| = |(finDiff1D n *ᵥ v) i| := by rw [finDiff1D_mulVec_of_eq v i hi, abs_neg]
      _ ≤ ∑ j ∈ Finset.univ.filter (i ≤ ·), |(finDiff1D n *ᵥ v) j| :=
        Finset.single_le_sum (f := fun j ↦ |(finDiff1D n *ᵥ v) j|) (fun _ _ ↦ abs_nonneg _) hmem
  | succ k ih =>
    have hi : i.1 + 1 < n := by have := i.2; omega
    let i' : Fin n := ⟨i.1 + 1, hi⟩
    have hsub : v i = v i' - (finDiff1D n *ᵥ v) i := by
      have := finDiff1D_mulVec_of_lt v i hi; linarith
    have hi_mem : i ∈ Finset.univ.filter (i ≤ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
    have herase : Finset.univ.filter (i' ≤ ·) ⊆ (Finset.univ.filter (i ≤ ·)).erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.le_def, Fin.ext_iff, i'] at hj ⊢
      omega
    calc |v i| = |v i' - (finDiff1D n *ᵥ v) i| := by rw [hsub]
      _ ≤ |(finDiff1D n *ᵥ v) i| + |v i'| := by
        rw [sub_eq_add_neg, add_comm]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ |(finDiff1D n *ᵥ v) i| + ∑ j ∈ Finset.univ.filter (i' ≤ ·), |(finDiff1D n *ᵥ v) j| :=
        add_le_add_right (ih i' (by dsimp [i']; omega)) _
      _ ≤ |(finDiff1D n *ᵥ v) i| +
          ∑ j ∈ (Finset.univ.filter (i ≤ ·)).erase i, |(finDiff1D n *ᵥ v) j| :=
        add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg herase fun _ _ _ ↦ abs_nonneg _) _
      _ = ∑ j ∈ Finset.univ.filter (i ≤ ·), |(finDiff1D n *ᵥ v) j| :=
        Finset.add_sum_erase (Finset.univ.filter (i ≤ ·)) (fun j ↦ |(finDiff1D n *ᵥ v) j|) hi_mem

/-- Zero-boundary discrete Poincaré inequality `‖x‖ ≤ n * ∑ α, |(vertDiff n *ᵥ x) α|`, providing
global linear coercivity of total variation on `EuclideanSpace ℝ (Fin n × Fin n)`. -/
theorem norm_le_mul_sum_abs_vertDiff {n : ℕ} (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    ‖x‖ ≤ n * ∑ α : Fin n × Fin n, |(vertDiff n *ᵥ x.ofLp) α| := by
  have hsum_nn : 0 ≤ ∑ α : Fin n × Fin n, |(vertDiff n *ᵥ x.ofLp) α| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg n) hsum_nn)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  have hcol : ∀ (c r : Fin n), (x.ofLp (c, r)) ^ 2 ≤
      (∑ r' : Fin n, |(vertDiff n *ᵥ x.ofLp) (c, r')|) ^ 2 := fun c r ↦ by
    rw [← sq_abs]
    refine sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) |>.mpr ?_
    calc |x.ofLp (c, r)|
        ≤ ∑ r' ∈ Finset.univ.filter (r ≤ ·), |(finDiff1D n *ᵥ fun s ↦ x.ofLp (c, s)) r'| :=
          abs_apply_le_sum_abs_finDiff1D (fun s ↦ x.ofLp (c, s)) r
      _ ≤ ∑ r' : Fin n, |(finDiff1D n *ᵥ fun s ↦ x.ofLp (c, s)) r'| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
      _ = ∑ r' : Fin n, |(vertDiff n *ᵥ x.ofLp) (c, r')| := by
          simp_rw [vertDiff_mulVec_eq]
  calc ∑ c : Fin n, ∑ r : Fin n, (x.ofLp (c, r)) ^ 2
      ≤ ∑ c : Fin n, ∑ _r : Fin n, (∑ r' : Fin n, |(vertDiff n *ᵥ x.ofLp) (c, r')|) ^ 2 :=
        Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun r _ ↦ hcol c r
    _ = (n : ℝ) * ∑ c : Fin n, (∑ r' : Fin n, |(vertDiff n *ᵥ x.ofLp) (c, r')|) ^ 2 := by
        simp [Finset.mul_sum]
    _ ≤ (n : ℝ) * (∑ c : Fin n, ∑ r' : Fin n, |(vertDiff n *ᵥ x.ofLp) (c, r')|) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun c _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    _ = (n : ℝ) * (∑ α : Fin n × Fin n, |(vertDiff n *ᵥ x.ofLp) α|) ^ 2 := by
        rw [Fintype.sum_prod_type]
    _ ≤ (n : ℝ) ^ 2 * (∑ α : Fin n × Fin n, |(vertDiff n *ᵥ x.ofLp) α|) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = ((n : ℝ) * ∑ α : Fin n × Fin n, |(vertDiff n *ᵥ x.ofLp) α|) ^ 2 := by ring

/-- Predicate characterizing the bottom-right corner pixel `(n - 1, n - 1)` of an `n × n` grid. -/
def IsBottomRightCorner {n : ℕ} (α : Fin n × Fin n) : Prop := α.1.1 + 1 = n ∧ α.2.1 + 1 = n

/-- Defining formula for `IsBottomRightCorner`. -/
theorem isBottomRightCorner_def {n : ℕ} (α : Fin n × Fin n) :
    IsBottomRightCorner α = (α.1.1 + 1 = n ∧ α.2.1 + 1 = n) := by rfl

@[simp, grind =] theorem isBottomRightCorner_iff {n : ℕ} (α : Fin n × Fin n) :
    IsBottomRightCorner α ↔ α.1.1 + 1 = n ∧ α.2.1 + 1 = n := by rfl

/-- Negation of `IsBottomRightCorner` as strict inequality in at least one grid coordinate. -/
theorem not_isBottomRightCorner_iff {n : ℕ} (α : Fin n × Fin n) :
    ¬ IsBottomRightCorner α ↔ α.1.1 + 1 < n ∨ α.2.1 + 1 < n := by
  have := α.1.2; have := α.2.2; rw [isBottomRightCorner_iff]; omega

/-- Positive witness for `IsBottomRightCorner` on the nontrivial `2 × 2` pixel grid. -/
theorem exists_isBottomRightCorner_fin_two : ∃ α : Fin 2 × Fin 2, IsBottomRightCorner α :=
  ⟨(1, 1), by simp⟩

/-- Negative witness for `IsBottomRightCorner` on the nontrivial `2 × 2` pixel grid. -/
theorem exists_not_isBottomRightCorner_fin_two : ∃ α : Fin 2 × Fin 2, ¬ IsBottomRightCorner α :=
  ⟨(0, 0), by simp⟩

/-- At the bottom-right corner pixel `α`, both coordinates of `pixelDiffVec α x` equal `-x α` and
its Euclidean norm equals `√2 * |x α|`. -/
theorem pixelDiffVec_of_isBottomRightCorner {n : ℕ} {α : Fin n × Fin n}
    (hα : IsBottomRightCorner α) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    (pixelDiffVec α x).ofLp 0 = -x.ofLp α ∧ (pixelDiffVec α x).ofLp 1 = -x.ofLp α ∧
      ‖pixelDiffVec α x‖ = Real.sqrt 2 * |x.ofLp α| := by
  rw [isBottomRightCorner_iff] at hα
  rcases hα with ⟨hc, hr⟩
  have h0 : (pixelDiffVec α x).ofLp 0 = -x.ofLp α := by
    rw [pixelDiffVec_apply_zero, vertDiff_mulVec_of_eq _ _ hr]
  have h1 : (pixelDiffVec α x).ofLp 1 = -x.ofLp α := by
    rw [pixelDiffVec_apply_one, horizDiff_mulVec_of_eq _ _ hc]
  refine ⟨h0, h1, (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  rw [norm_pixelDiffVec_sq, ← pixelDiffVec_apply_zero, ← pixelDiffVec_apply_one, h0, h1,
    mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; ring

/-- At the bottom-right corner pixel `α`, `pixelDiffCLM α` is not surjective onto `ℝ²`. -/
theorem not_surjective_pixelDiffCLM_of_isBottomRightCorner {n : ℕ} {α : Fin n × Fin n}
    (hα : IsBottomRightCorner α) : ¬ Function.Surjective (pixelDiffCLM α) := by
  intro hsurj; obtain ⟨x, hx⟩ := hsurj !₂[(1 : ℝ), 0]
  obtain ⟨h0, h1, _⟩ := pixelDiffVec_of_isBottomRightCorner hα x
  rw [pixelDiffVec_def, hx] at h0 h1
  have ha : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 1 := rfl
  have hb : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)).ofLp 1 = 0 := rfl
  linarith

/-- First target pixel coordinate used by `nonCornerShearMatrix`. -/
def vertShearCoord {n : ℕ} (α : Fin n × Fin n) : Fin n × Fin n :=
  if hr : α.2.1 + 1 < n then (α.1, ⟨α.2.1 + 1, hr⟩) else α

/-- Second target pixel coordinate used by `nonCornerShearMatrix`. -/
def horizShearCoord {n : ℕ} (α : Fin n × Fin n) : Fin n × Fin n :=
  if hc : α.1.1 + 1 < n then (⟨α.1.1 + 1, hc⟩, α.2) else α

/-- For any non-bottom-right-corner pixel `α`, `vertShearCoord α` and `horizShearCoord α` are
distinct pixels. -/
theorem vertShearCoord_ne_horizShearCoord {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) : vertShearCoord α ≠ horizShearCoord α := by
  rw [not_isBottomRightCorner_iff] at hα
  unfold vertShearCoord horizShearCoord
  split_ifs with hr hc
  · intro h; have := congr_arg (fun p : Fin n × Fin n ↦ p.1.1) h; dsimp at this; omega
  · intro h; have := congr_arg (fun p : Fin n × Fin n ↦ p.2.1) h; dsimp at this; omega
  · intro h; have := congr_arg (fun p : Fin n × Fin n ↦ p.1.1) h; dsimp at this; omega
  · omega

/-- Unimodular (`|det| = 1`) linear change-of-variables matrix for a non-bottom-right-corner pixel
`α`, sending `x` to `(vertDiff n *ᵥ x) α` at `vertShearCoord α`, `(horizDiff n *ᵥ x) α` at
`horizShearCoord α`, and preserving all remaining `n² - 2` pixel coordinates. -/
def nonCornerShearMatrix {n : ℕ} {α : Fin n × Fin n} (hα : ¬ IsBottomRightCorner α) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  if hr : α.2.1 + 1 < n then
    if hc : α.1.1 + 1 < n then
      Matrix.updateRow (Matrix.updateRow 1 (α.1, ⟨α.2.1 + 1, hr⟩) (vertDiff n α))
        (⟨α.1.1 + 1, hc⟩, α.2) (horizDiff n α)
    else
      Matrix.updateRow (Matrix.updateRow 1 (α.1, ⟨α.2.1 + 1, hr⟩) (vertDiff n α)) α (horizDiff n α)
  else if hc : α.1.1 + 1 < n then
    Matrix.updateRow (Matrix.updateRow 1 (⟨α.1.1 + 1, hc⟩, α.2) (horizDiff n α)) α (vertDiff n α)
  else False.elim (hα (by rw [isBottomRightCorner_iff]; exact ⟨by have := α.1.2; omega,
    by have := α.2.2; omega⟩))

/-- Entrywise characterization of `nonCornerShearMatrix`. -/
theorem nonCornerShearMatrix_apply {n : ℕ} {α : Fin n × Fin n} (hα : ¬ IsBottomRightCorner α)
    (γ δ : Fin n × Fin n) :
    nonCornerShearMatrix hα γ δ =
      if γ = vertShearCoord α then vertDiff n α δ
      else if γ = horizShearCoord α then horizDiff n α δ
      else (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) γ δ := by
  have hne : vertShearCoord α ≠ horizShearCoord α := vertShearCoord_ne_horizShearCoord hα
  by_cases hr : α.2.1 + 1 < n
  · have hvh : vertShearCoord α = (α.1, ⟨α.2.1 + 1, hr⟩) := by simp [vertShearCoord, hr]
    have hdef : nonCornerShearMatrix hα =
        Matrix.updateRow (Matrix.updateRow 1 (vertShearCoord α) (vertDiff n α))
          (horizShearCoord α) (horizDiff n α) := by
      by_cases hc : α.1.1 + 1 < n <;> simp [nonCornerShearMatrix, horizShearCoord, hr, hc, hvh]
    rw [hdef]; simp only [Matrix.updateRow_apply]
    by_cases h1 : γ = vertShearCoord α
    · subst h1; simp [hne]
    · by_cases h2 : γ = horizShearCoord α <;> simp [h1, h2, hne.symm]
  · have hc : α.1.1 + 1 < n := by rw [not_isBottomRightCorner_iff] at hα; omega
    have hvh : vertShearCoord α = α := by simp [vertShearCoord, hr]
    have hhh : horizShearCoord α = (⟨α.1.1 + 1, hc⟩, α.2) := by simp [horizShearCoord, hc]
    have hdef : nonCornerShearMatrix hα =
        Matrix.updateRow (Matrix.updateRow 1 (horizShearCoord α) (horizDiff n α))
          (vertShearCoord α) (vertDiff n α) := by simp [nonCornerShearMatrix, hr, hc, hvh, hhh]
    rw [hdef]; simp only [Matrix.updateRow_apply]

@[simp, grind =] theorem nonCornerShearMatrix_mulVec_vertShearCoord {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    (nonCornerShearMatrix hα *ᵥ x.ofLp) (vertShearCoord α) = (pixelDiffVec α x).ofLp 0 := by
  simp [Matrix.mulVec, dotProduct, nonCornerShearMatrix_apply hα]

@[simp, grind =] theorem nonCornerShearMatrix_mulVec_horizShearCoord {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) (x : EuclideanSpace ℝ (Fin n × Fin n)) :
    (nonCornerShearMatrix hα *ᵥ x.ofLp) (horizShearCoord α) = (pixelDiffVec α x).ofLp 1 := by
  simp [Matrix.mulVec, dotProduct, nonCornerShearMatrix_apply hα,
    (vertShearCoord_ne_horizShearCoord hα).symm]

/-- Away from `vertShearCoord α` and `horizShearCoord α`, `nonCornerShearMatrix` acts as the
identity. -/
theorem nonCornerShearMatrix_mulVec_of_ne {n : ℕ} {α γ : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) (hγv : γ ≠ vertShearCoord α) (hγh : γ ≠ horizShearCoord α)
    (x : Fin n × Fin n → ℝ) : (nonCornerShearMatrix hα *ᵥ x) γ = x γ := by
  have hrow : nonCornerShearMatrix hα γ = (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) γ := by
    ext δ; simp [nonCornerShearMatrix_apply hα, hγv, hγh]
  simpa [Matrix.mulVec, hrow] using congr_fun (Matrix.one_mulVec x) γ

/-- Absolute determinant `|(nonCornerShearMatrix hα).det| = 1` for every non-bottom-right-corner
pixel `α`. -/
theorem abs_det_nonCornerShearMatrix {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) : |(nonCornerShearMatrix hα).det| = 1 := by
  let I : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := 1
  have hv_lt : ∀ hr : α.2.1 + 1 < n, vertDiff n α = I (α.1, ⟨α.2.1 + 1, hr⟩) + (-1 : ℝ) • I α :=
    fun hr ↦ by
      ext δ; have : vertDiff n α δ = (vertDiff n *ᵥ Pi.single δ 1) α := by simp [Matrix.mulVec]
      rw [this, vertDiff_mulVec_of_lt _ _ hr]
      simp [I, Matrix.one_apply, Pi.single_apply, eq_comm, sub_eq_add_neg]
  have hh_lt : ∀ hc : α.1.1 + 1 < n, horizDiff n α = I (⟨α.1.1 + 1, hc⟩, α.2) + (-1 : ℝ) • I α :=
    fun hc ↦ by
      ext δ; have : horizDiff n α δ = (horizDiff n *ᵥ Pi.single δ 1) α := by simp [Matrix.mulVec]
      rw [this, horizDiff_mulVec_of_lt _ _ hc]
      simp [I, Matrix.one_apply, Pi.single_apply, eq_comm, sub_eq_add_neg]
  unfold nonCornerShearMatrix
  split_ifs with hr hc hc2
  · let αv : Fin n × Fin n := (α.1, ⟨α.2.1 + 1, hr⟩)
    let αh : Fin n × Fin n := (⟨α.1.1 + 1, hc⟩, α.2)
    have hv_ne : αv ≠ α := fun h ↦ by
      have := congr_arg (fun p : Fin n × Fin n ↦ p.2.1) h; dsimp [αv] at this; omega
    have hh_ne : αh ≠ α := fun h ↦ by
      have := congr_arg (fun p : Fin n × Fin n ↦ p.1.1) h; dsimp [αh] at this; omega
    have hvh_ne : αh ≠ αv := fun h ↦ by
      have := congr_arg (fun p : Fin n × Fin n ↦ p.1.1) h; dsimp [αv, αh] at this; omega
    let M₁ := Matrix.updateRow I αv (I αv + (-1 : ℝ) • I α)
    have hh_row : horizDiff n α = M₁ αh + (-1 : ℝ) • M₁ α := by
      rw [hh_lt hc]; simp [M₁, Matrix.updateRow_ne hvh_ne, Matrix.updateRow_ne hv_ne.symm, αh]
    change |(Matrix.updateRow (Matrix.updateRow I αv (vertDiff n α)) αh (horizDiff n α)).det| = 1
    rw [hv_lt hr, hh_row, Matrix.det_updateRow_add_smul_self M₁ hh_ne (-1),
      Matrix.det_updateRow_add_smul_self I hv_ne (-1), Matrix.det_one, abs_one]
  · let αv : Fin n × Fin n := (α.1, ⟨α.2.1 + 1, hr⟩)
    have hc_eq : α.1.1 + 1 = n := by have := α.1.2; omega
    have hv_ne : αv ≠ α := fun h ↦ by
      have := congr_arg (fun p : Fin n × Fin n ↦ p.2.1) h; dsimp [αv] at this; omega
    let M₁ := Matrix.updateRow I αv (I αv + (-1 : ℝ) • I α)
    have hh_row : horizDiff n α = (-1 : ℝ) • M₁ α := by
      ext δ; have : horizDiff n α δ = (horizDiff n *ᵥ Pi.single δ 1) α := by simp [Matrix.mulVec]
      rw [this, horizDiff_mulVec_of_eq _ _ hc_eq]
      simp only [M₁, Matrix.updateRow_ne hv_ne.symm, I, Matrix.one_apply, Pi.single_apply,
        Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    change |(Matrix.updateRow (Matrix.updateRow I αv (vertDiff n α)) α (horizDiff n α)).det| = 1
    rw [hv_lt hr, hh_row, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
      Matrix.det_updateRow_add_smul_self I hv_ne (-1), Matrix.det_one]; norm_num
  · let αh : Fin n × Fin n := (⟨α.1.1 + 1, hc2⟩, α.2)
    have hr_eq : α.2.1 + 1 = n := by have := α.2.2; omega
    have hh_ne : αh ≠ α := fun h ↦ by
      have := congr_arg (fun p : Fin n × Fin n ↦ p.1.1) h; dsimp [αh] at this; omega
    let M₁ := Matrix.updateRow I αh (I αh + (-1 : ℝ) • I α)
    have hv_row : vertDiff n α = (-1 : ℝ) • M₁ α := by
      ext δ; have : vertDiff n α δ = (vertDiff n *ᵥ Pi.single δ 1) α := by simp [Matrix.mulVec]
      rw [this, vertDiff_mulVec_of_eq _ _ hr_eq]
      simp only [M₁, Matrix.updateRow_ne hh_ne.symm, I, Matrix.one_apply, Pi.single_apply,
        Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    change |(Matrix.updateRow (Matrix.updateRow I αh (horizDiff n α)) α (vertDiff n α)).det| = 1
    rw [hh_lt hc2, hv_row, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
      Matrix.det_updateRow_add_smul_self I hh_ne (-1), Matrix.det_one]; norm_num
  · exact False.elim (hα (by rw [isBottomRightCorner_iff]; exact ⟨by have := α.1.2; omega,
      by have := α.2.2; omega⟩))

/-- `(nonCornerShearMatrix hα).det` is a unit in `ℝ`. -/
theorem isUnit_det_nonCornerShearMatrix {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) : IsUnit (nonCornerShearMatrix hα).det := by
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
  have habs := abs_det_nonCornerShearMatrix hα; rw [h0, abs_zero] at habs; norm_num at habs

@[simp] theorem nonCornerShearMatrix_mul_inv {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) :
    nonCornerShearMatrix hα * (nonCornerShearMatrix hα)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_nonCornerShearMatrix hα)

@[simp] theorem inv_mul_nonCornerShearMatrix {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) :
    (nonCornerShearMatrix hα)⁻¹ * nonCornerShearMatrix hα = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_nonCornerShearMatrix hα)

/-- Explicit two-pixel sparse perturbation decomposition of `(nonCornerShearMatrix hα)⁻¹ *ᵥ w` when
`w` is supported on `{vertShearCoord α, horizShearCoord α}`: the preimage is a sum of at most two
standard basis vectors with `ℓ₁`-coefficient sum at most `3 * ‖!₂[a, b]‖`. -/
theorem exists_two_single_inv_nonCornerShearMatrix_mulVec {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) (a b : ℝ) :
    ∃ (γ₁ γ₂ : Fin n × Fin n) (c₁ c₂ : ℝ),
      |c₁| + |c₂| ≤ 3 * ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ∧
      WithLp.toLp 2 ((nonCornerShearMatrix hα)⁻¹ *ᵥ fun γ ↦
        if γ = vertShearCoord α then a else if γ = horizShearCoord α then b else 0) =
        c₁ • EuclideanSpace.single γ₁ 1 + c₂ • EuclideanSpace.single γ₂ 1 := by
  let w : EuclideanSpace ℝ (Fin 2) := !₂[a, b]
  have hw_sq : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
  have ha_le : |a| ≤ ‖w‖ :=
    (sq_le_sq₀ (abs_nonneg a) (norm_nonneg w)).mp (by rw [sq_abs, hw_sq]; linarith [sq_nonneg b])
  have hb_le : |b| ≤ ‖w‖ :=
    (sq_le_sq₀ (abs_nonneg b) (norm_nonneg w)).mp (by rw [sq_abs, hw_sq]; linarith [sq_nonneg a])
  let rhs : Fin n × Fin n → ℝ := fun γ ↦
    if γ = vertShearCoord α then a else if γ = horizShearCoord α then b else 0
  have hne : vertShearCoord α ≠ horizShearCoord α := vertShearCoord_ne_horizShearCoord hα
  have hsol : ∀ x : EuclideanSpace ℝ (Fin n × Fin n),
      nonCornerShearMatrix hα *ᵥ x.ofLp = rhs →
      WithLp.toLp 2 ((nonCornerShearMatrix hα)⁻¹ *ᵥ rhs) = x := fun x hx ↦ by
    ext γ
    have hmul : (nonCornerShearMatrix hα)⁻¹ *ᵥ rhs = x.ofLp := by
      rw [← hx, Matrix.mulVec_mulVec, inv_mul_nonCornerShearMatrix hα, Matrix.one_mulVec]
    exact congr_fun hmul γ
  by_cases hr : α.2.1 + 1 < n
  · let αv : Fin n × Fin n := (α.1, ⟨α.2.1 + 1, hr⟩)
    have hvh : vertShearCoord α = αv := by simp [vertShearCoord, hr, αv]
    have hv_ne : αv ≠ α := fun h ↦ by
      have := congr_arg (fun p : Fin n × Fin n ↦ p.2.1) h; dsimp [αv] at this; omega
    by_cases hc : α.1.1 + 1 < n
    · let αh : Fin n × Fin n := (⟨α.1.1 + 1, hc⟩, α.2)
      have hhh : horizShearCoord α = αh := by simp [horizShearCoord, hc, αh]
      have hh_ne : αh ≠ α := fun h ↦ by
        have := congr_arg (fun p : Fin n × Fin n ↦ p.1.1) h; dsimp [αh] at this; omega
      have hvh_ne : αv ≠ αh := hvh ▸ hhh ▸ hne
      let x := a • EuclideanSpace.single αv (1 : ℝ) + b • EuclideanSpace.single αh (1 : ℝ)
      refine ⟨αv, αh, a, b, by linarith [norm_nonneg w], hsol x ?_⟩
      ext γ
      by_cases h1 : γ = vertShearCoord α
      · subst h1
        rw [nonCornerShearMatrix_mulVec_vertShearCoord hα, pixelDiffVec_apply_zero,
          vertDiff_mulVec_of_lt _ _ hr]
        have hrhs : rhs (vertShearCoord α) = a := by simp [rhs]
        rw [hrhs]
        simp [x, αv, hv_ne.symm, hvh_ne, hh_ne.symm]
      · by_cases h2 : γ = horizShearCoord α
        · subst h2
          rw [nonCornerShearMatrix_mulVec_horizShearCoord hα, pixelDiffVec_apply_one,
            horizDiff_mulVec_of_lt _ _ hc]
          have hrhs : rhs (horizShearCoord α) = b := by simp [rhs, hne.symm]
          rw [hrhs]
          simp [x, αh, hh_ne.symm, hvh_ne, hv_ne.symm]
        · rw [nonCornerShearMatrix_mulVec_of_ne hα h1 h2]
          have h1' : γ ≠ αv := hvh ▸ h1
          have h2' : γ ≠ αh := hhh ▸ h2
          simp [x, rhs, h1, h2, h1', h2']
    · have hc_eq : α.1.1 + 1 = n := by have := α.1.2; omega
      have hhh : horizShearCoord α = α := by simp [horizShearCoord, hc]
      let x := (a - b) • EuclideanSpace.single αv (1 : ℝ) + (-b) • EuclideanSpace.single α (1 : ℝ)
      refine ⟨αv, α, a - b, -b, ?_, hsol x ?_⟩
      · have htri := abs_sub_le a 0 b
        simp only [sub_zero, zero_sub, abs_neg] at htri ⊢
        linarith
      · ext γ
        by_cases h1 : γ = vertShearCoord α
        · subst h1
          rw [nonCornerShearMatrix_mulVec_vertShearCoord hα, pixelDiffVec_apply_zero,
            vertDiff_mulVec_of_lt _ _ hr]
          have hrhs : rhs (vertShearCoord α) = a := by simp [rhs]
          rw [hrhs]
          simp [x, αv, hv_ne, hv_ne.symm]
        · by_cases h2 : γ = horizShearCoord α
          · subst h2
            rw [nonCornerShearMatrix_mulVec_horizShearCoord hα, pixelDiffVec_apply_one,
              horizDiff_mulVec_of_eq _ _ hc_eq]
            have hrhs : rhs (horizShearCoord α) = b := by simp [rhs, hne.symm]
            rw [hrhs]
            simp [x, hv_ne.symm]
          · rw [nonCornerShearMatrix_mulVec_of_ne hα h1 h2]
            have h1' : γ ≠ αv := hvh ▸ h1
            have h2' : γ ≠ α := hhh ▸ h2
            simp [x, rhs, h1, h2, h1', h2']
  · have hc : α.1.1 + 1 < n := by rw [not_isBottomRightCorner_iff] at hα; omega
    have hr_eq : α.2.1 + 1 = n := by have := α.2.2; omega
    let αh : Fin n × Fin n := (⟨α.1.1 + 1, hc⟩, α.2)
    have hvh : vertShearCoord α = α := by simp [vertShearCoord, hr]
    have hhh : horizShearCoord α = αh := by simp [horizShearCoord, hc, αh]
    have hh_ne : αh ≠ α := fun h ↦ by
      have := congr_arg (fun p : Fin n × Fin n ↦ p.1.1) h; dsimp [αh] at this; omega
    let x := (-a) • EuclideanSpace.single α (1 : ℝ) + (b - a) • EuclideanSpace.single αh (1 : ℝ)
    refine ⟨α, αh, -a, b - a, ?_, hsol x ?_⟩
    · have htri := abs_sub_le b 0 a
      simp only [sub_zero, zero_sub, abs_neg] at htri ⊢
      linarith
    · ext γ
      by_cases h1 : γ = vertShearCoord α
      · subst h1
        rw [nonCornerShearMatrix_mulVec_vertShearCoord hα, pixelDiffVec_apply_zero,
          vertDiff_mulVec_of_eq _ _ hr_eq]
        have hrhs : rhs (vertShearCoord α) = a := by simp [rhs]
        rw [hrhs]
        simp [x, hh_ne.symm]
      · by_cases h2 : γ = horizShearCoord α
        · subst h2
          rw [nonCornerShearMatrix_mulVec_horizShearCoord hα, pixelDiffVec_apply_one,
            horizDiff_mulVec_of_lt _ _ hc]
          have hrhs : rhs (horizShearCoord α) = b := by simp [rhs, hne.symm]
          rw [hrhs]
          simp [x, αh, hh_ne, hh_ne.symm]
        · rw [nonCornerShearMatrix_mulVec_of_ne hα h1 h2]
          have h1' : γ ≠ α := hvh ▸ h1
          have h2' : γ ≠ αh := hhh ▸ h2
          simp [x, rhs, h1, h2, h1', h2']

/-- At every non-bottom-right-corner pixel `α`, `pixelDiffCLM α` is surjective onto `ℝ²`. -/
theorem surjective_pixelDiffCLM {n : ℕ} {α : Fin n × Fin n}
    (hα : ¬ IsBottomRightCorner α) : Function.Surjective (pixelDiffCLM α) := by
  intro w
  let z : Fin n × Fin n → ℝ := fun γ ↦
    if γ = vertShearCoord α then w.ofLp 0 else if γ = horizShearCoord α then w.ofLp 1 else 0
  let x : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 ((nonCornerShearMatrix hα)⁻¹ *ᵥ z)
  have hx : nonCornerShearMatrix hα *ᵥ x.ofLp = z := by
    change nonCornerShearMatrix hα *ᵥ ((nonCornerShearMatrix hα)⁻¹ *ᵥ z) = z
    rw [Matrix.mulVec_mulVec, nonCornerShearMatrix_mul_inv hα, Matrix.one_mulVec]
  refine ⟨x, ?_⟩
  ext k
  have hne := (vertShearCoord_ne_horizShearCoord hα).symm
  fin_cases k
  · change (pixelDiffCLM α x).ofLp 0 = w.ofLp 0
    rw [pixelDiffCLM_apply_zero, ← pixelDiffVec_apply_zero,
      ← nonCornerShearMatrix_mulVec_vertShearCoord hα, hx]; simp [z]
  · change (pixelDiffCLM α x).ofLp 1 = w.ofLp 1
    rw [pixelDiffCLM_apply_one, ← pixelDiffVec_apply_one,
      ← nonCornerShearMatrix_mulVec_horizShearCoord hα, hx]; simp [z, hne]

/-- Every row of `finDiff1D n` has squared `ℓ₂` norm at most `2`. -/
theorem sum_finDiff1D_sq_le_two (n : ℕ) (i : Fin n) : ∑ j : Fin n, (finDiff1D n i j) ^ 2 ≤ 2 := by
  by_cases hi : i.1 + 1 < n
  · let j₁ : Fin n := ⟨i.1 + 1, hi⟩
    have hij₁ : i ≠ j₁ := fun h ↦ by simp [j₁, Fin.ext_iff] at h
    have hsq : ∀ j : Fin n, (finDiff1D n i j) ^ 2 =
        (if j = i then 1 else 0) + (if j = j₁ then 1 else 0) := fun j ↦ by
      rw [finDiff1D_apply]
      by_cases hji : j = i
      · subst hji; simp [hij₁]
      · have hneq : i ≠ j := Ne.symm hji
        by_cases hjj₁ : j = j₁
        · subst hjj₁; simp [hji, hneq, j₁]
        · have hval : i.1 + 1 ≠ j.1 := fun hv ↦ hjj₁ (Fin.ext hv.symm)
          simp [hji, hneq, hjj₁, hval]
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  · have hsq : ∀ j : Fin n, (finDiff1D n i j) ^ 2 = if j = i then 1 else 0 := fun j ↦ by
      rw [finDiff1D_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have hneq : i ≠ j := Ne.symm hji
        have hval : i.1 + 1 ≠ j.1 := by have := j.2; omega
        simp [hji, hneq, hval]
    simp only [hsq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num

/-- Every row of `vertDiff n` has Euclidean `ℓ₂` norm at most `√2`. -/
theorem norm_row_vertDiff_le_sqrt_two (n : ℕ) (α : Fin n × Fin n) :
    ‖WithLp.toLp 2 (vertDiff n α)‖ ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (vertDiff n α)))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]; simp only [vertDiff_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single α.1]
  · simpa using sum_finDiff1D_sq_le_two n α.2
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ α.1) h

/-- Every row of `horizDiff n` has Euclidean `ℓ₂` norm at most `√2`. -/
theorem norm_row_horizDiff_le_sqrt_two (n : ℕ) (α : Fin n × Fin n) :
    ‖WithLp.toLp 2 (horizDiff n α)‖ ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (horizDiff n α)))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]; simp only [horizDiff_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single α.2]
  · simpa using sum_finDiff1D_sq_le_two n α.1
  · intro r _ hr; simp [Ne.symm hr]
  · intro h; exact absurd (Finset.mem_univ α.2) h

private lemma sum_finDiff1D_mulVec_sq_le :
    ∀ (n : ℕ) (v : Fin n → ℝ), ∑ i : Fin n, ((finDiff1D n *ᵥ v) i) ^ 2 ≤ 4 * ∑ i : Fin n, (v i) ^ 2
  | 0, _ => by simp
  | 1, v => by
    rw [Fin.sum_univ_one, Fin.sum_univ_one, finDiff1D_mulVec_of_eq v 0 rfl]
    nlinarith [sq_nonneg (v 0)]
  | k + 2, v => by
    let s : Fin (k + 2) → ℝ := fun i ↦ if hi : i.1 + 1 < k + 2 then v ⟨i.1 + 1, hi⟩ else 0
    have hpw : ∀ i : Fin (k + 2),
        ((finDiff1D (k + 2) *ᵥ v) i) ^ 2 ≤ 2 * (s i) ^ 2 + 2 * (v i) ^ 2 := fun i ↦ by
      have hdiff : (finDiff1D (k + 2) *ᵥ v) i = s i - v i := by
        by_cases hi : i.1 + 1 < k + 2
        · rw [finDiff1D_mulVec_of_lt v i hi]; simp only [s, hi, ↓reduceDIte]
        · rw [finDiff1D_mulVec_of_eq v i (by have := i.2; omega)]
          simp only [s, hi, ↓reduceDIte, zero_sub]
      rw [hdiff]; nlinarith [sq_nonneg (s i + v i)]
    have hs_le : ∑ i : Fin (k + 2), (s i) ^ 2 ≤ ∑ j : Fin (k + 2), (v j) ^ 2 := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (k + 2))) (fun j ↦ (v j) ^ 2)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i.1 + 1 < k + 2
      · have hil : i < Fin.last (k + 1) := Fin.lt_def.mpr (by dsimp [Fin.last]; omega)
        have hrot : i + (1 : Fin (k + 2)) = ⟨i.1 + 1, hi⟩ := Fin.ext (Fin.val_add_one_of_lt hil)
        simp only [s, hi, ↓reduceDIte, Equiv.coe_addRight, hrot, le_refl]
      · simp only [s, hi, ↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sq_nonneg]
    calc
      ∑ i : Fin (k + 2), ((finDiff1D (k + 2) *ᵥ v) i) ^ 2
        ≤ ∑ i : Fin (k + 2), (2 * (s i) ^ 2 + 2 * (v i) ^ 2) := Finset.sum_le_sum fun i _ ↦ hpw i
      _ = 2 * ∑ i : Fin (k + 2), (s i) ^ 2 + 2 * ∑ i : Fin (k + 2), (v i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 4 * ∑ i : Fin (k + 2), (v i) ^ 2 := by linarith

/-- Euclidean operator norm bound `‖toEuclideanCLM (vertDiff n)‖ ≤ 2`. -/
theorem norm_toEuclideanCLM_vertDiff_le_two (n : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (vertDiff n)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type, vertDiff_mulVec_eq]
  calc
    ∑ c : Fin n, ∑ r : Fin n, ((finDiff1D n *ᵥ fun r' ↦ x.ofLp (c, r')) r) ^ 2
      ≤ ∑ c : Fin n, 4 * ∑ r : Fin n, (x.ofLp (c, r)) ^ 2 :=
      Finset.sum_le_sum fun c _ ↦ sum_finDiff1D_mulVec_sq_le n (fun r ↦ x.ofLp (c, r))
    _ = 2 ^ 2 * ∑ c : Fin n, ∑ r : Fin n, (x.ofLp (c, r)) ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Euclidean operator norm bound `‖toEuclideanCLM (horizDiff n)‖ ≤ 2`. -/
theorem norm_toEuclideanCLM_horizDiff_le_two (n : ℕ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (horizDiff n)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type, horizDiff_mulVec_eq]
  rw [Finset.sum_comm]
  calc
    ∑ r : Fin n, ∑ c : Fin n, ((finDiff1D n *ᵥ fun c' ↦ x.ofLp (c', r)) c) ^ 2
      ≤ ∑ r : Fin n, 4 * ∑ c : Fin n, (x.ofLp (c, r)) ^ 2 :=
      Finset.sum_le_sum fun r _ ↦ sum_finDiff1D_mulVec_sq_le n (fun c ↦ x.ofLp (c, r))
    _ = 2 ^ 2 * ∑ c : Fin n, ∑ r : Fin n, (x.ofLp (c, r)) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]; ring

/-- Single-pixel variation bound `∑ α, ‖pixelDiffVec α (EuclideanSpace.single γ t)‖ ≤ 4 * |t|`. -/
theorem sum_norm_pixelDiffVec_single_le {n : ℕ} (γ : Fin n × Fin n) (t : ℝ) :
    ∑ α : Fin n × Fin n, ‖pixelDiffVec α (EuclideanSpace.single γ t)‖ ≤ 4 * |t| := by
  have hcol_1D : ∀ (k : ℕ) (j : Fin k), ∑ i : Fin k, |finDiff1D k i j| ≤ 2 := fun k j ↦ by
    by_cases hj : 0 < j.1
    · let i₀ : Fin k := ⟨j.1 - 1, by have := j.2; omega⟩
      have hij : i₀ ≠ j := fun h ↦ by simp [i₀, Fin.ext_iff] at h; omega
      have hterm : ∀ i : Fin k, |finDiff1D k i j| =
          (if i = j then 1 else 0) + (if i = i₀ then 1 else 0) := fun i ↦ by
        rw [finDiff1D_apply]
        by_cases h1 : i = j
        · subst h1; simp [hij.symm]
        · by_cases h2 : i = i₀
          · subst h2; simp [hij, show i₀.1 + 1 = j.1 by dsimp [i₀]; omega]
          · have hneq : i.1 + 1 ≠ j.1 := fun hv ↦ h2 (Fin.ext (by dsimp [i₀]; omega))
            simp [h1, h2, hneq]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    · have hterm : ∀ i : Fin k, |finDiff1D k i j| = if i = j then 1 else 0 := fun i ↦ by
        rw [finDiff1D_apply]
        by_cases h1 : i = j
        · subst h1; simp
        · simp [h1, show i.1 + 1 ≠ j.1 by omega]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
  have hpw : ∀ α : Fin n × Fin n,
      ‖pixelDiffVec α (EuclideanSpace.single γ t)‖ ≤
        |t| * |vertDiff n α γ| + |t| * |horizDiff n α γ| := fun α ↦ by
    have hv : (vertDiff n *ᵥ (EuclideanSpace.single γ t).ofLp) α = vertDiff n α γ * t := by
      simp [Matrix.mulVec, dotProduct]
    have hh : (horizDiff n *ᵥ (EuclideanSpace.single γ t).ofLp) α = horizDiff n α γ * t := by
      simp [Matrix.mulVec, dotProduct]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_pixelDiffVec_sq, hv, hh]
    have h1 : (vertDiff n α γ * t) ^ 2 = (|t| * |vertDiff n α γ|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
    have h2 : (horizDiff n α γ * t) ^ 2 = (|t| * |horizDiff n α γ|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg t) (abs_nonneg (vertDiff n α γ)))
      (mul_nonneg (abs_nonneg t) (abs_nonneg (horizDiff n α γ)))]
  have hv_sum : ∑ α : Fin n × Fin n, |vertDiff n α γ| ≤ 2 := by
    simp only [vertDiff_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single γ.1]
    · simpa using hcol_1D n γ.2
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ γ.1) h
  have hh_sum : ∑ α : Fin n × Fin n, |horizDiff n α γ| ≤ 2 := by
    simp only [horizDiff_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single γ.2]
    · simpa using hcol_1D n γ.1
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ γ.2) h
  calc ∑ α : Fin n × Fin n, ‖pixelDiffVec α (EuclideanSpace.single γ t)‖
      ≤ ∑ α : Fin n × Fin n, (|t| * |vertDiff n α γ| + |t| * |horizDiff n α γ|) :=
        Finset.sum_le_sum fun α _ ↦ hpw α
    _ = |t| * (∑ α, |vertDiff n α γ|) + |t| * (∑ α, |horizDiff n α γ|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ |t| * 2 + |t| * 2 := add_le_add
        (mul_le_mul_of_nonneg_left hv_sum (abs_nonneg t))
        (mul_le_mul_of_nonneg_left hh_sum (abs_nonneg t))
    _ = 4 * |t| := by ring

end Papers.arxiv_2409_09810
