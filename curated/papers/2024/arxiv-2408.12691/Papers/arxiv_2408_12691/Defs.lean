module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pooya Ashtari, Pourya Behmandpoor, Fateme
   Nateghi Haredasht, Jonathan H. Chen, Panagiotis Patrinos, Sabine Van Huffel,
   "Quantization-aware Matrix Factorization for Low Bit Rate Image Compression",
   arXiv:2408.12691 (v2), https://arxiv.org/abs/2408.12691, DOI:
   https://doi.org/10.1016/j.ins.2025.122646. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic

/-!
# Definitions for Quantization-Aware Matrix Factorization (QMF)

Core operators, Frobenius inner product and norm, feasible quantized factor spaces,
residual matrices, closed-form column updates, Gram-matrix updates, block coordinate
descent (BCD) sweeps, SVD-based initialization, and factor/patch reshaping equivalences for
*Quantization-aware Matrix Factorization for Low Bit Rate Image Compression* (`arXiv:2408.12691v2`).

## Main declarations

- `quantizedInterval`, `quantizedFinset`: bounded integer interval `\mathbb{Z}_{[\alpha,\beta]}`.
- `clampInt`, `clampReal`, `quantize`, `quantizeVec`, `quantizeMat`: clamping and rounding
  operators `\mathrm{clamp}_{[\alpha,\beta]}`, `\mathrm{round}`, and their composition.
- `frobeniusInner`, `frobeniusNormSq`, `frobeniusNorm`: matrix inner product and Frobenius norm.
- `intMatToReal`, `IsFeasibleFactor`, `qmfObj`: quantized factor embedding and QMF objective.
- `rankOneOuter`, `residualMat`: rank-1 outer products and column-wise residual matrices.
- `updateUCol`, `updateVCol`, `gramUpdateUCol`, `gramUpdateVCol`: closed-form BCD column updates
  and their Gram-matrix implementation.
- `bcdUSweep`, `bcdVSweep`, `bcdStep`, `bcdIter`: full cyclic column updates and `K`-iteration BCD.
- `svdInitU`, `svdInitV`: truncated SVD initialization projected onto `\mathbb{Z}_{[\alpha,\beta]}`.
- `factorMapEquiv`, `patchifyEquiv`: reshaping equivalences between factor matrices, 2D spatial
  factor maps, and non-overlapping image patch matrices.

## Source correspondence

- `sections/method.tex` (`sec:overall_framework`, `eq:lra`, `eq:reshaped_factors`,
  `sec:qmf`, `eq:qmf_problem`, `alg:bcd_for_qmf`, `sec:bcd`, `eq:bcd_subproblem_u`,
  `eq:bcd_subproblem_v`, `eq:bcd_closed_form_subproblem_u`, `eq:bcd_closed_form_subproblem_v`,
  `eq:initialization_u`, `eq:initialization_v`).
- `sections/appendix.tex` (`eq:bcd_subproblem_u_reformed`, `eq:bcd_subproblem_u_decoupled`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_12691

open scoped BigOperators Matrix

section QuantizationOperators

/-- The bounded integer interval `[\alpha, \beta] \cap \mathbb{Z}` represented as a subset of
`\mathbb{Z}`. -/
def quantizedInterval (α β : ℤ) : Set ℤ :=
  Set.Icc α β

/-- Defining formula of `quantizedInterval`. -/
theorem quantizedInterval_def (α β : ℤ) :
    quantizedInterval α β = Set.Icc α β := rfl

/-- Membership characterization for `quantizedInterval`. -/
@[simp, grind =] theorem mem_quantizedInterval {α β z : ℤ} :
    z ∈ quantizedInterval α β ↔ α ≤ z ∧ z ≤ β := Iff.rfl

/-- Finite set of integers in `[\alpha, \beta]`. -/
def quantizedFinset (α β : ℤ) : Finset ℤ :=
  Finset.Icc α β

/-- Defining formula of `quantizedFinset`. -/
theorem quantizedFinset_def (α β : ℤ) :
    quantizedFinset α β = Finset.Icc α β := rfl

/-- Membership characterization for `quantizedFinset`. -/
@[simp, grind =] theorem mem_quantizedFinset {α β z : ℤ} :
    z ∈ quantizedFinset α β ↔ α ≤ z ∧ z ≤ β :=
  Finset.mem_Icc

/-- Nonemptiness of `quantizedFinset α β` when `α ≤ β`. -/
theorem quantizedFinset_nonempty {α β : ℤ} (hαβ : α ≤ β) :
    (quantizedFinset α β).Nonempty :=
  ⟨α, Finset.mem_Icc.2 ⟨le_rfl, hαβ⟩⟩

/-- Integer clamping operator `\mathrm{clamp}_{[\alpha,\beta]}(x) = \max(\alpha, \min(x, \beta))`.
-/
def clampInt (α β x : ℤ) : ℤ :=
  max α (min x β)

/-- Defining formula of `clampInt`. -/
theorem clampInt_def (α β x : ℤ) :
    clampInt α β x = max α (min x β) := rfl

/-- Lower bound for `clampInt α β x` when `α ≤ β`. -/
theorem le_clampInt {α β : ℤ} (_hαβ : α ≤ β) (x : ℤ) :
    α ≤ clampInt α β x :=
  le_max_left α _

/-- Upper bound for `clampInt α β x` when `α ≤ β`. -/
theorem clampInt_le {α β : ℤ} (hαβ : α ≤ β) (x : ℤ) :
    clampInt α β x ≤ β :=
  max_le hαβ (min_le_right x β)

/-- Membership of `clampInt α β x` in `quantizedInterval α β` when `α ≤ β`. -/
theorem clampInt_mem_quantizedInterval {α β : ℤ} (hαβ : α ≤ β) (x : ℤ) :
    clampInt α β x ∈ quantizedInterval α β :=
  ⟨le_clampInt hαβ x, clampInt_le hαβ x⟩

/-- `clampInt α β` fixes elements already in `[\alpha, \beta]`. -/
@[simp, grind =] theorem clampInt_of_mem {α β x : ℤ} (hx : x ∈ Set.Icc α β) :
    clampInt α β x = x := by
  rw [clampInt_def, min_eq_left hx.2, max_eq_right hx.1]

/-- Monotonicity of `clampInt α β`. -/
theorem clampInt_monotone (α β : ℤ) : Monotone (clampInt α β) := by
  intro x y hxy
  exact max_le_max_left α (min_le_min_right β hxy)

/-- Real clamping operator `\mathrm{clamp}_{[\alpha,\beta]}(x) = \max(\alpha, \min(x, \beta))`. -/
def clampReal (α β x : ℝ) : ℝ :=
  max α (min x β)

/-- Defining formula of `clampReal`. -/
theorem clampReal_def (α β x : ℝ) :
    clampReal α β x = max α (min x β) := rfl

/-- Lower bound for `clampReal α β x`. -/
theorem le_clampReal (α β x : ℝ) :
    α ≤ clampReal α β x :=
  le_max_left α _

/-- Upper bound for `clampReal α β x` when `α ≤ β`. -/
theorem clampReal_le {α β : ℝ} (hαβ : α ≤ β) (x : ℝ) :
    clampReal α β x ≤ β :=
  max_le hαβ (min_le_right x β)

/-- `clampReal α β` fixes elements already in `[\alpha, \beta]`. -/
@[simp, grind =] theorem clampReal_of_mem {α β x : ℝ} (hx : x ∈ Set.Icc α β) :
    clampReal α β x = x := by
  rw [clampReal_def, min_eq_left hx.2, max_eq_right hx.1]

/-- Integer quantization operator `\mathrm{clamp}_{[\alpha,\beta]}(\mathrm{round}(x))`. -/
def quantize (α β : ℤ) (x : ℝ) : ℤ :=
  clampInt α β (round x)

/-- Defining formula of `quantize`. -/
theorem quantize_def (α β : ℤ) (x : ℝ) :
    quantize α β x = clampInt α β (round x) := rfl

/-- Membership of `quantize α β x` in `quantizedInterval α β` when `α ≤ β`. -/
theorem quantize_mem_quantizedInterval {α β : ℤ} (hαβ : α ≤ β) (x : ℝ) :
    quantize α β x ∈ quantizedInterval α β :=
  clampInt_mem_quantizedInterval hαβ (round x)

/-- Elementwise quantization of a real vector onto `[\alpha, \beta] \cap \mathbb{Z}`. -/
def quantizeVec {m : Type*} (α β : ℤ) (v : m → ℝ) : m → ℤ :=
  fun i ↦ quantize α β (v i)

/-- Entrywise evaluation of `quantizeVec`. -/
@[simp, grind =] theorem quantizeVec_apply {m : Type*} (α β : ℤ) (v : m → ℝ) (i : m) :
    quantizeVec α β v i = quantize α β (v i) := rfl

/-- Elementwise quantization of a real matrix onto `[\alpha, \beta] \cap \mathbb{Z}`. -/
def quantizeMat {m n : Type*} (α β : ℤ) (W : Matrix m n ℝ) : Matrix m n ℤ :=
  W.map (quantize α β)

/-- Entrywise evaluation of `quantizeMat`. -/
@[simp, grind =] theorem quantizeMat_apply {m n : Type*} (α β : ℤ) (W : Matrix m n ℝ)
    (i : m) (j : n) :
    quantizeMat α β W i j = quantize α β (W i j) := rfl

end QuantizationOperators

section MatrixFrobenius

/-- Frobenius inner product `\langle A, B \rangle_{\mathrm{F}} = \sum_{i,j} A_{ij} B_{ij}`. -/
def frobeniusInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- Defining formula of `frobeniusInner`. -/
theorem frobeniusInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusInner A B = ∑ i, ∑ j, A i j * B i j := rfl

/-- Squared Frobenius norm `\|A\|_{\mathrm{F}}^2 = \sum_{i,j} A_{ij}^2`. -/
def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

/-- Defining formula of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNormSq A = ∑ i, ∑ j, (A i j) ^ 2 := rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `frobeniusNormSq A = 0` if and only if `A = 0`. -/
@[simp, grind =] theorem frobeniusNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_def]
  constructor
  · intro h
    ext i j
    have hi : ∑ j', (A i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).1 h
        i (Finset.mem_univ i)
    have hij : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.1 hij
  · rintro rfl
    simp

/-- Transpose invariance of `frobeniusNormSq`. -/
@[simp, grind =] theorem frobeniusNormSq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    frobeniusNormSq Aᵀ = frobeniusNormSq A := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, Finset.sum_comm]
  rfl

/-- Frobenius norm `\|A\|_{\mathrm{F}} = \sqrt{\sum_{i,j} A_{ij}^2}`. -/
def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobeniusNormSq A)

/-- Defining formula of `frobeniusNorm`. -/
theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = Real.sqrt (frobeniusNormSq A) := rfl

/-- Nonnegativity of `frobeniusNorm`. -/
theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

/-- Square of `frobeniusNorm` equals `frobeniusNormSq`. -/
@[simp, grind =] theorem sq_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    (frobeniusNorm A) ^ 2 = frobeniusNormSq A :=
  Real.sq_sqrt (frobeniusNormSq_nonneg A)

/-- Transpose invariance of `frobeniusNorm`. -/
@[simp, grind =] theorem frobeniusNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    frobeniusNorm Aᵀ = frobeniusNorm A := by
  rw [frobeniusNorm_def, frobeniusNormSq_transpose, ← frobeniusNorm_def]

/-- Squared Euclidean norm `\sum_i v_i^2` of a real vector. -/
def vecNormSq {m : Type*} [Fintype m] (v : m → ℝ) : ℝ :=
  ∑ i, (v i) ^ 2

/-- Defining formula of `vecNormSq`. -/
theorem vecNormSq_def {m : Type*} [Fintype m] (v : m → ℝ) :
    vecNormSq v = ∑ i, (v i) ^ 2 := rfl

/-- Nonnegativity of `vecNormSq`. -/
theorem vecNormSq_nonneg {m : Type*} [Fintype m] (v : m → ℝ) :
    0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `vecNormSq v = 0` if and only if `v = 0`. -/
@[simp, grind =] theorem vecNormSq_eq_zero_iff {m : Type*} [Fintype m] (v : m → ℝ) :
    vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    ext i
    exact sq_eq_zero_iff.1 (h i (Finset.mem_univ i))
  · rintro rfl
    simp

/-- Rank-1 outer product `(u v^{\mathsf{T}})_{ij} = u_i v_j`. -/
def rankOneOuter {m n : Type*} (u : m → ℝ) (v : n → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ u i * v j

/-- Entrywise evaluation of `rankOneOuter`. -/
@[simp, grind =] theorem rankOneOuter_apply {m n : Type*} (u : m → ℝ) (v : n → ℝ)
    (i : m) (j : n) :
    rankOneOuter u v i j = u i * v j := rfl

/-- Transpose of a rank-1 outer product. -/
@[simp, grind =] theorem rankOneOuter_transpose {m n : Type*} (u : m → ℝ) (v : n → ℝ) :
    (rankOneOuter u v)ᵀ = rankOneOuter v u := by
  ext j i
  simp [mul_comm]

end MatrixFrobenius

section QMFModelAndBCD

/-- Entrywise coercion of an integer factor matrix to a real matrix. -/
def intMatToReal {m n : Type*} (U : Matrix m n ℤ) : Matrix m n ℝ :=
  U.map Int.cast

/-- Entrywise evaluation of `intMatToReal`. -/
@[simp, grind =] theorem intMatToReal_apply {m n : Type*} (U : Matrix m n ℤ) (i : m) (j : n) :
    intMatToReal U i j = (U i j : ℝ) := rfl

/-- Entrywise coercion of an integer vector to a real vector. -/
def intVecToReal {m : Type*} (u : m → ℤ) : m → ℝ :=
  fun i ↦ (u i : ℝ)

/-- Entrywise evaluation of `intVecToReal`. -/
@[simp, grind =] theorem intVecToReal_apply {m : Type*} (u : m → ℤ) (i : m) :
    intVecToReal u i = (u i : ℝ) := rfl

/-- Column extraction of `intMatToReal U` equals `intVecToReal (fun i ↦ U i r)`. -/
@[simp, grind =] theorem intMatToReal_col {m r : Type*} (U : Matrix m r ℤ) (k : r) (i : m) :
    intMatToReal U i k = intVecToReal (fun i' ↦ U i' k) i := rfl

/-- Feasibility predicate `U \in \mathbb{Z}_{[\alpha,\beta]}^{M \times R}`. -/
def IsFeasibleFactor {m r : Type*} (α β : ℤ) (U : Matrix m r ℤ) : Prop :=
  ∀ i k, U i k ∈ quantizedInterval α β

/-- Defining formula of `IsFeasibleFactor`. -/
theorem isFeasibleFactor_def {m r : Type*} (α β : ℤ) (U : Matrix m r ℤ) :
    IsFeasibleFactor α β U = ∀ i k, U i k ∈ quantizedInterval α β := rfl

/-- Simplification equivalence for `IsFeasibleFactor`. -/
@[simp, grind =] theorem isFeasibleFactor_iff {m r : Type*} {α β : ℤ} {U : Matrix m r ℤ} :
    IsFeasibleFactor α β U ↔ ∀ i k, α ≤ U i k ∧ U i k ≤ β := Iff.rfl

/-- `quantizeMat α β W` is feasible when `α ≤ β`. -/
theorem quantizeMat_isFeasibleFactor {m r : Type*} {α β : ℤ} (hαβ : α ≤ β)
    (W : Matrix m r ℝ) :
    IsFeasibleFactor α β (quantizeMat α β W) :=
  fun i k ↦ quantize_mem_quantizedInterval hαβ (W i k)

/-- QMF reconstruction objective `\|X - U V^{\mathsf{T}}\|_{\mathrm{F}}^2`. -/
def qmfObj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) : ℝ :=
  frobeniusNormSq (X - intMatToReal U * (intMatToReal V)ᵀ)

/-- Defining formula of `qmfObj`. -/
theorem qmfObj_def {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) :
    qmfObj X U V = frobeniusNormSq (X - intMatToReal U * (intMatToReal V)ᵀ) := rfl

/-- Low-rank outer-product sum `U V^{\mathsf{T}} = \sum_{k} U_{:k} V_{:k}^{\mathsf{T}}`. -/
theorem intMatToReal_mul_transpose_eq_sum {m n r : Type*} [Fintype r]
    (U : Matrix m r ℤ) (V : Matrix n r ℤ) :
    intMatToReal U * (intMatToReal V)ᵀ =
      ∑ k, rankOneOuter (fun i ↦ (U i k : ℝ)) (fun j ↦ (V j k : ℝ)) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply]

/-- Column-`r` residual matrix `E_r = X - \sum_{s \neq r} U_{:s} V_{:s}^{\mathsf{T}}`. -/
def residualMat {m n r : Type*} [Fintype r] [DecidableEq r]
    (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) : Matrix m n ℝ :=
  X - ∑ s ∈ Finset.univ.erase k, rankOneOuter (fun i ↦ (U i s : ℝ)) (fun j ↦ (V j s : ℝ))

/-- Defining formula of `residualMat`. -/
theorem residualMat_def {m n r : Type*} [Fintype r] [DecidableEq r]
    (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) :
    residualMat X U V k =
      X - ∑ s ∈ Finset.univ.erase k,
        rankOneOuter (fun i ↦ (U i s : ℝ)) (fun j ↦ (V j s : ℝ)) := rfl

/-- Decomposition of full reconstruction error into column-`k` residual minus rank-1 term. -/
theorem sub_mul_transpose_eq_residualMat_sub {m n r : Type*} [Fintype r] [DecidableEq r]
    (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) :
    X - intMatToReal U * (intMatToReal V)ᵀ =
      residualMat X U V k - rankOneOuter (fun i ↦ (U i k : ℝ)) (fun j ↦ (V j k : ℝ)) := by
  rw [intMatToReal_mul_transpose_eq_sum, residualMat_def]
  have hsum :
      ∑ s : r, rankOneOuter (fun i ↦ (U i s : ℝ)) (fun j ↦ (V j s : ℝ)) =
        rankOneOuter (fun i ↦ (U i k : ℝ)) (fun j ↦ (V j k : ℝ)) +
          ∑ s ∈ Finset.univ.erase k,
            rankOneOuter (fun i ↦ (U i s : ℝ)) (fun j ↦ (V j s : ℝ)) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
  rw [hsum]
  abel

/-- Replacing column `k` of `U` with `u` yields `U_updated`. -/
def updateCol {m r : Type*} [DecidableEq r] (U : Matrix m r ℤ) (k : r) (u : m → ℤ) :
    Matrix m r ℤ :=
  Matrix.of fun i s ↦ if s = k then u i else U i s

/-- Entrywise evaluation of `updateCol` at the updated column. -/
@[simp, grind =] theorem updateCol_self {m r : Type*} [DecidableEq r]
    (U : Matrix m r ℤ) (k : r) (u : m → ℤ) (i : m) :
    updateCol U k u i k = u i := by
  simp [updateCol]

/-- Entrywise evaluation of `updateCol` at other columns. -/
@[simp, grind =] theorem updateCol_of_ne {m r : Type*} [DecidableEq r]
    (U : Matrix m r ℤ) {k s : r} (hsk : s ≠ k) (u : m → ℤ) (i : m) :
    updateCol U k u i s = U i s := by
  simp [updateCol, hsk]

/-- `residualMat` is invariant under changing column `k` of `U`. -/
theorem residualMat_updateCol_left {m n r : Type*} [Fintype r] [DecidableEq r]
    (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) (u : m → ℤ) :
    residualMat X (updateCol U k u) V k = residualMat X U V k := by
  rw [residualMat_def, residualMat_def]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsk : s ≠ k := (Finset.mem_erase.1 hs).1
  ext i j
  simp [updateCol_of_ne U hsk]

/-- `residualMat` is invariant under changing column `k` of `V`. -/
theorem residualMat_updateCol_right {m n r : Type*} [Fintype r] [DecidableEq r]
    (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) (v : n → ℤ) :
    residualMat X U (updateCol V k v) k = residualMat X U V k := by
  rw [residualMat_def, residualMat_def]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsk : s ≠ k := (Finset.mem_erase.1 hs).1
  ext i j
  simp [updateCol_of_ne V hsk]

/-- Closed-form column update for `U_{:k}`:
`\mathrm{clamp}_{[\alpha,\beta]}(\mathrm{round}(E_k v_k / \|v_k\|^2))`. -/
def updateUCol {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (α β : ℤ) (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) : m → ℤ :=
  let E := residualMat X U V k
  let v : n → ℝ := fun j ↦ (V j k : ℝ)
  let denom := vecNormSq v
  quantizeVec α β fun i ↦ (∑ j, E i j * v j) / denom

/-- Defining formula of `updateUCol`. -/
theorem updateUCol_def {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (α β : ℤ) (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) :
    updateUCol α β X U V k =
      quantizeVec α β fun i ↦
        (∑ j, residualMat X U V k i j * (V j k : ℝ)) / vecNormSq (fun j ↦ (V j k : ℝ)) := rfl

/-- Closed-form column update for `V_{:k}`:
`\mathrm{clamp}_{[\alpha,\beta]}(\mathrm{round}(E_k^{\mathsf{T}} u_k / \|u_k\|^2))`. -/
def updateVCol {m n r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (α β : ℤ) (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) : n → ℤ :=
  let E := residualMat X U V k
  let u : m → ℝ := fun i ↦ (U i k : ℝ)
  let denom := vecNormSq u
  quantizeVec α β fun j ↦ (∑ i, E i j * u i) / denom

/-- Defining formula of `updateVCol`. -/
theorem updateVCol_def {m n r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (α β : ℤ) (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) :
    updateVCol α β X U V k =
      quantizeVec α β fun j ↦
        (∑ i, residualMat X U V k i j * (U i k : ℝ)) / vecNormSq (fun i ↦ (U i k : ℝ)) := rfl

/-- Gram-matrix column update for `U_{:k}` as written in Algorithm 1 (with corrected sum over all
`s \neq k` in `1, \ldots, R`), using `A = X V` and `B = V^{\mathsf{T}} V`. -/
def gramUpdateUCol {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (α β : ℤ) (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) : m → ℤ :=
  let Vr := intMatToReal V
  let A := X * Vr
  let B := Vrᵀ * Vr
  let denom := vecNormSq (fun j ↦ (V j k : ℝ))
  quantizeVec α β fun i ↦ (A i k - ∑ s ∈ Finset.univ.erase k, B s k * (U i s : ℝ)) / denom

/-- Gram-matrix column update for `V_{:k}` using `A = X^{\mathsf{T}} U` and
`B = U^{\mathsf{T}} U`. -/
def gramUpdateVCol {m n r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (α β : ℤ) (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) : n → ℤ :=
  let Ur := intMatToReal U
  let A := Xᵀ * Ur
  let B := Urᵀ * Ur
  let denom := vecNormSq (fun i ↦ (U i k : ℝ))
  quantizeVec α β fun j ↦ (A j k - ∑ s ∈ Finset.univ.erase k, B s k * (V j s : ℝ)) / denom

/-- Exact algebraic equivalence between Gram-matrix update `gramUpdateUCol` and residual update
`updateUCol`. -/
theorem gramUpdateUCol_eq_updateUCol {m n r : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    (α β : ℤ) (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) :
    gramUpdateUCol α β X U V k = updateUCol α β X U V k := by
  ext i
  simp only [gramUpdateUCol, updateUCol_def, quantizeVec_apply]
  congr 2
  rw [residualMat_def]
  simp only [Matrix.sub_apply, Matrix.sum_apply, rankOneOuter_apply, Matrix.mul_apply,
    Matrix.transpose_apply, intMatToReal_apply]
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact algebraic equivalence between Gram-matrix update `gramUpdateVCol` and residual update
`updateVCol`. -/
theorem gramUpdateVCol_eq_updateVCol {m n r : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    (α β : ℤ) (X : Matrix m n ℝ) (U : Matrix m r ℤ) (V : Matrix n r ℤ) (k : r) :
    gramUpdateVCol α β X U V k = updateVCol α β X U V k := by
  ext j
  simp only [gramUpdateVCol, updateVCol_def, quantizeVec_apply]
  congr 2
  rw [residualMat_def]
  simp only [Matrix.sub_apply, Matrix.sum_apply, rankOneOuter_apply, Matrix.mul_apply,
    Matrix.transpose_apply, intMatToReal_apply]
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Sequential cyclic sweep updating all columns `0, \ldots, R - 1` of `U` in Gauss--Seidel order.
-/
def bcdUSweep {m n R : ℕ} (α β : ℤ) (X : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin R) ℤ) (V : Matrix (Fin n) (Fin R) ℤ) :
    Matrix (Fin m) (Fin R) ℤ :=
  (List.finRange R).foldl (fun Ucur r ↦ updateCol Ucur r (updateUCol α β X Ucur V r)) U

/-- Sequential cyclic sweep updating all columns `0, \ldots, R - 1` of `V` in Gauss--Seidel order.
-/
def bcdVSweep {m n R : ℕ} (α β : ℤ) (X : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin R) ℤ) (V : Matrix (Fin n) (Fin R) ℤ) :
    Matrix (Fin n) (Fin R) ℤ :=
  (List.finRange R).foldl (fun Vcur r ↦ updateCol Vcur r (updateVCol α β X U Vcur r)) V

/-- One complete BCD iteration `(U^k, V^k) \mapsto (U^{k+1}, V^{k+1})` in Algorithm 1. -/
def bcdStep {m n R : ℕ} (α β : ℤ) (X : Matrix (Fin m) (Fin n) ℝ)
    (UV : Matrix (Fin m) (Fin R) ℤ × Matrix (Fin n) (Fin R) ℤ) :
    Matrix (Fin m) (Fin R) ℤ × Matrix (Fin n) (Fin R) ℤ :=
  let U1 := bcdUSweep α β X UV.1 UV.2
  let V1 := bcdVSweep α β X U1 UV.2
  (U1, V1)

/-- `K`-iteration output `(U^K, V^K)` of Algorithm 1 starting from `(U_0, V_0)`. -/
def bcdIter {m n R : ℕ} (α β : ℤ) (X : Matrix (Fin m) (Fin n) ℝ)
    (U0 : Matrix (Fin m) (Fin R) ℤ) (V0 : Matrix (Fin n) (Fin R) ℤ) (K : ℕ) :
    Matrix (Fin m) (Fin R) ℤ × Matrix (Fin n) (Fin R) ℤ :=
  (bcdStep α β X)^[K] (U0, V0)

/-- Zero-iteration base case of `bcdIter`. -/
@[simp, grind =] theorem bcdIter_zero {m n R : ℕ} (α β : ℤ) (X : Matrix (Fin m) (Fin n) ℝ)
    (U0 : Matrix (Fin m) (Fin R) ℤ) (V0 : Matrix (Fin n) (Fin R) ℤ) :
    bcdIter α β X U0 V0 0 = (U0, V0) := rfl

/-- Successor step of `bcdIter`. -/
@[simp, grind =] theorem bcdIter_succ {m n R : ℕ} (α β : ℤ) (X : Matrix (Fin m) (Fin n) ℝ)
    (U0 : Matrix (Fin m) (Fin R) ℤ) (V0 : Matrix (Fin n) (Fin R) ℤ) (K : ℕ) :
    bcdIter α β X U0 V0 (K + 1) = bcdStep α β X (bcdIter α β X U0 V0 K) :=
  Function.iterate_succ_apply' (bcdStep α β X) K (U0, V0)

/-- Truncated SVD initialization for `U`:
`\mathrm{clamp}_{[\alpha,\beta]}(\mathrm{round}(\tilde{U} \Sigma^{1/2}))`. -/
def svdInitU {m r : Type*} (α β : ℤ) (Utilde : Matrix m r ℝ) (sigma : r → ℝ) :
    Matrix m r ℤ :=
  quantizeMat α β (Matrix.of fun i k ↦ Utilde i k * Real.sqrt (sigma k))

/-- Truncated SVD initialization for `V`:
`\mathrm{clamp}_{[\alpha,\beta]}(\mathrm{round}(\tilde{V} \Sigma^{1/2}))`. -/
def svdInitV {n r : Type*} (α β : ℤ) (Vtilde : Matrix n r ℝ) (sigma : r → ℝ) :
    Matrix n r ℤ :=
  quantizeMat α β (Matrix.of fun j k ↦ Vtilde j k * Real.sqrt (sigma k))

/-- Feasibility of `svdInitU` when `α ≤ β`. -/
theorem svdInitU_isFeasibleFactor {m r : Type*} {α β : ℤ} (hαβ : α ≤ β)
    (Utilde : Matrix m r ℝ) (sigma : r → ℝ) :
    IsFeasibleFactor α β (svdInitU α β Utilde sigma) :=
  quantizeMat_isFeasibleFactor hαβ _

/-- Feasibility of `svdInitV` when `α ≤ β`. -/
theorem svdInitV_isFeasibleFactor {n r : Type*} {α β : ℤ} (hαβ : α ≤ β)
    (Vtilde : Matrix n r ℝ) (sigma : r → ℝ) :
    IsFeasibleFactor α β (svdInitV α β Vtilde sigma) :=
  quantizeMat_isFeasibleFactor hαβ _

/-- Bijective reshaping equivalence between factor matrices `Matrix (h × w) r α` and 3D spatial
factor maps `r → Matrix h w α`. -/
def factorMapEquiv (h w r α : Type*) : Matrix (h × w) r α ≃ (r → Matrix h w α) where
  toFun U k := Matrix.of fun i j ↦ U (i, j) k
  invFun 𝒰 := Matrix.of fun p k ↦ 𝒰 k p.1 p.2
  left_inv U := by
    ext ⟨i, j⟩ k
    rfl
  right_inv 𝒰 := by
    ext k i j
    rfl

/-- Bijective reshaping equivalence between padded 2D component images
`Matrix (bh × ph) (bw × pw) α` and stacked patch matrices `Matrix (bh × bw) (ph × pw) α`. -/
def patchifyEquiv (bh bw ph pw α : Type*) :
    Matrix (bh × ph) (bw × pw) α ≃ Matrix (bh × bw) (ph × pw) α where
  toFun Y := Matrix.of fun b p ↦ Y (b.1, p.1) (b.2, p.2)
  invFun X := Matrix.of fun r c ↦ X (r.1, c.1) (r.2, c.2)
  left_inv Y := by
    ext ⟨bi, pi⟩ ⟨bj, pj⟩
    rfl
  right_inv X := by
    ext ⟨bi, bj⟩ ⟨pi, pj⟩
    rfl

end QMFModelAndBCD

end Papers.arxiv_2408_12691
