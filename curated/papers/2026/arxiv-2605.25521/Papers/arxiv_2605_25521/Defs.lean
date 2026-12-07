module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. T. Ma, K. C. Huang, X. K. Jiang, M. L.
   Wang, X. Yao, R. H. Chen, G. Zhang, Z. L. Shao, "CS-PQ: Cache-Friendly SIMD Product
   Quantization for Large-Scale ANNS Index Construction", arXiv:2605.25521,
   https://arxiv.org/abs/2605.25521. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.List.MinMax
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Bounds.Defs

import CslibFrontier.Foundations.Data.List.ArgMin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange

/-!
# Core Definitions for CS-PQ Product Quantization

This module defines the foundational mathematical objects for Product Quantization (PQ) and the
CS-PQ framework from Ma et al., *CS-PQ: Cache-Friendly SIMD Product Quantization for Large-Scale
ANNS Index Construction* (`arXiv:2605.25521`, Sections 2.1, 4.2, and 4.4).

## Main definitions

* `Papers.arxiv_2605_25521.argMinSet`: the set of all global minimizers of a score function on
  `Fin K`.
* `Papers.arxiv_2605_25521.detArgMin`: deterministic minimizer on `Fin K` breaking ties by
  smallest centroid index (Section 4.2, Algorithm 1 lines 23–26).
* `Papers.arxiv_2605_25521.subvector`, `Papers.arxiv_2605_25521.concatSubvectors`: partition
  of a vector `v ∈ ℝ^(M * d_s)` into `M` disjoint subvectors in `ℝ^d_s` (Section 2.1, Eq. (1)).
* `Papers.arxiv_2605_25521.SubspaceCodebook`, `Papers.arxiv_2605_25521.PQCodebook`,
  `Papers.arxiv_2605_25521.codebookMatrix`, `Papers.arxiv_2605_25521.transposedCodebook`:
  per-subspace codebooks and their transposed structure-of-arrays (SoA) layout (Section 2.1 Eq. (2)
  and Section 4.2).
* `Papers.arxiv_2605_25521.centroidBias`, `Papers.arxiv_2605_25521.rankingScore`: offline
  bias terms `b_k = (1/2) ‖c_k‖²` and ranking-oriented score `s(v, c_k) = (1/2) ‖c_k‖² - ⟨v, c_k⟩`
  (Section 4.4, Eq. `eq:score-reform`).
* `Papers.arxiv_2605_25521.subspaceEncode`,
  `Papers.arxiv_2605_25521.subspaceEncodeReformulated`,
  `Papers.arxiv_2605_25521.pqEncode`, `Papers.arxiv_2605_25521.pqEncodeReformulated`,
  `Papers.arxiv_2605_25521.pqReconstruct`: baseline and reformulated PQ encoders and centroid
  reconstruction (Section 2.1 Eqs. (3)–(4), Section 4.4 Eq. `eq:pq-argmin`).
-/

public section

namespace Papers.arxiv_2605_25521

open scoped Matrix

/-! ### Deterministic ArgMin with Smallest-Index Tie-Breaking -/

section ArgMin

variable {K : ℕ} {α : Type*}

/-- The set of all global minimizers of `f : Fin K → α`. -/
def argMinSet [LE α] (f : Fin K → α) : Set (Fin K) :=
  {k : Fin K | ∀ l : Fin K, f k ≤ f l}

/-- Characterization of membership in `argMinSet`. -/
theorem mem_argMinSet_iff [LE α] (f : Fin K → α) (k : Fin K) :
    k ∈ argMinSet f ↔ ∀ l : Fin K, f k ≤ f l :=
  Iff.rfl

/-- Deterministic argmin over `Fin K` (`K > 0`), selecting the smallest index among all
minimizers. Matches the deterministic tie-breaking rule of Section 4.2 (Algorithm 1,
lines 23–26). -/
def detArgMin [NeZero K] [LinearOrder α] (f : Fin K → α) : Fin K :=
  ((List.finRange K).argmin f).getD 0

/-- `List.argmin` on `List.finRange K` evaluates to `some (detArgMin f)`. -/
theorem finRange_argmin_eq_some [NeZero K] [LinearOrder α] (f : Fin K → α) :
    (List.finRange K).argmin f = some (detArgMin f) := by
  have hne : List.finRange K ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at hlen
    exact NeZero.ne K hlen
  obtain ⟨m, hm⟩ := List.exists_argmin_eq_some (f := f) hne
  have hd : detArgMin f = m := by simp only [detArgMin, hm, Option.getD_some]
  rwa [hd]

/-- `detArgMin f` achieves the global minimum of `f` over `Fin K`. -/
theorem detArgMin_le [NeZero K] [LinearOrder α] (f : Fin K → α) (l : Fin K) :
    f (detArgMin f) ≤ f l :=
  List.getD_argmin_le (List.mem_finRange l) 0

/-- `detArgMin f` belongs to `argMinSet f`. -/
theorem detArgMin_mem_argMinSet [NeZero K] [LinearOrder α] (f : Fin K → α) :
    detArgMin f ∈ argMinSet f :=
  detArgMin_le f

/-- Any index attaining a value at most `f (detArgMin f)` is at least `detArgMin f`. -/
theorem detArgMin_le_of_le [NeZero K] [LinearOrder α] (f : Fin K → α) {l : Fin K}
    (h : f l ≤ f (detArgMin f)) : detArgMin f ≤ l := by
  have hsome := finRange_argmin_eq_some f
  have hidx := (List.argmin_eq_some_iff.mp hsome).2.2 l (List.mem_finRange l) h
  rw [List.idxOf_finRange, List.idxOf_finRange] at hidx
  exact Fin.le_iff_val_le_val.mpr hidx

/-- Among all minimizers tied with `detArgMin f`, `detArgMin f` has the smallest index. -/
theorem detArgMin_le_of_eq [NeZero K] [LinearOrder α] (f : Fin K → α) {l : Fin K}
    (h : f l = f (detArgMin f)) : detArgMin f ≤ l :=
  detArgMin_le_of_le f h.le

/-- Every index strictly smaller than `detArgMin f` has strictly larger value. -/
theorem detArgMin_lt_of_lt [NeZero K] [LinearOrder α] (f : Fin K → α) {l : Fin K}
    (h : l < detArgMin f) : f (detArgMin f) < f l := by
  by_contra hle
  push Not at hle
  exact absurd (detArgMin_le_of_le f hle) (not_le_of_gt h)

/-- `detArgMin f` is the least element (in `Fin K`) of the set of minimizers `argMinSet f`. -/
theorem detArgMin_isLeast_argMinSet [NeZero K] [LinearOrder α] (f : Fin K → α) :
    IsLeast (argMinSet f) (detArgMin f) :=
  ⟨detArgMin_mem_argMinSet f, fun _ hl ↦ detArgMin_le_of_le f (hl (detArgMin f))⟩

/-- Exact specification of `detArgMin f = k` by global minimality and smallest-index
tie-breaking. -/
theorem detArgMin_eq_iff [NeZero K] [LinearOrder α] (f : Fin K → α) (k : Fin K) :
    detArgMin f = k ↔ (∀ l : Fin K, f k ≤ f l) ∧ (∀ l : Fin K, f l ≤ f k → k ≤ l) := by
  constructor
  · rintro rfl
    exact ⟨detArgMin_le f, fun _ h ↦ detArgMin_le_of_le f h⟩
  · rintro ⟨hmin, htie⟩
    exact le_antisymm (detArgMin_le_of_le f (hmin (detArgMin f)))
      (htie (detArgMin f) (detArgMin_le f k))

/-- Alternative specification of `detArgMin f = k`: `k` is a global minimizer and every strictly
smaller index has strictly larger value. -/
theorem detArgMin_eq_iff_lt [NeZero K] [LinearOrder α] (f : Fin K → α) (k : Fin K) :
    detArgMin f = k ↔ (∀ l : Fin K, f k ≤ f l) ∧ (∀ l : Fin K, l < k → f k < f l) := by
  rw [detArgMin_eq_iff]
  refine ⟨fun ⟨hmin, htie⟩ ↦ ⟨hmin, fun l hlt ↦ ?_⟩, fun ⟨hmin, hlt⟩ ↦ ⟨hmin, fun l hle ↦ ?_⟩⟩
  · by_contra hle
    push Not at hle
    exact not_le_of_gt hlt (htie l hle)
  · by_contra hgt
    push Not at hgt
    exact not_lt_of_ge hle (hlt l hgt)

/-- Extensionality for `detArgMin`. -/
theorem detArgMin_congr [NeZero K] [LinearOrder α] {f g : Fin K → α} (h : ∀ l, f l = g l) :
    detArgMin f = detArgMin g := by
  have hfg : f = g := funext h
  rw [hfg]

/-- Any two score functions inducing the same strict ranking have the same set of minimizers. -/
theorem argMinSet_congr_order [LinearOrder α] {β : Type*} [LinearOrder β]
    {f : Fin K → α} {g : Fin K → β} (h : ∀ i j : Fin K, f i < f j ↔ g i < g j) :
    argMinSet f = argMinSet g := by
  ext k
  simp only [mem_argMinSet_iff]
  have hle : ∀ i j : Fin K, f i ≤ f j ↔ g i ≤ g j := fun i j ↦ by
    rw [← not_lt, ← not_lt, h j i]
  exact forall_congr' fun l ↦ hle k l

/-- Any two score functions inducing the same strict ranking produce the exact same
deterministic tie-broken argmin. -/
theorem detArgMin_congr_order [NeZero K] [LinearOrder α] {β : Type*} [LinearOrder β]
    {f : Fin K → α} {g : Fin K → β} (h : ∀ i j : Fin K, f i < f j ↔ g i < g j) :
    detArgMin f = detArgMin g := by
  have hle : ∀ i j : Fin K, f i ≤ f j ↔ g i ≤ g j := fun i j ↦ by
    rw [← not_lt, ← not_lt, h j i]
  rw [detArgMin_eq_iff]
  refine ⟨fun l ↦ (hle _ _).mpr (detArgMin_le g l), fun l hfl ↦ ?_⟩
  exact detArgMin_le_of_le g ((hle _ _).mp hfl)

/-- Subtracting an index-independent constant preserves `argMinSet` over `ℝ`. -/
theorem argMinSet_sub_const (f : Fin K → ℝ) (c : ℝ) :
    argMinSet (fun l ↦ f l - c) = argMinSet f :=
  argMinSet_congr_order fun _ _ ↦ sub_lt_sub_iff_right c

/-- Subtracting an index-independent constant preserves `detArgMin` over `ℝ`. -/
theorem detArgMin_sub_const [NeZero K] (f : Fin K → ℝ) (c : ℝ) :
    detArgMin (fun l ↦ f l - c) = detArgMin f :=
  detArgMin_congr_order fun _ _ ↦ sub_lt_sub_iff_right c

/-- A strictly positive affine transformation preserves `argMinSet` over `ℝ`. -/
theorem argMinSet_mul_pos_add (f : Fin K → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    argMinSet (fun l ↦ a * f l + b) = argMinSet f :=
  argMinSet_congr_order fun _ _ ↦ by
    rw [add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha]

/-- A strictly positive affine transformation preserves `detArgMin` over `ℝ`. -/
theorem detArgMin_mul_pos_add [NeZero K] (f : Fin K → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    detArgMin (fun l ↦ a * f l + b) = detArgMin f :=
  detArgMin_congr_order fun _ _ ↦ by
    rw [add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha]

end ArgMin

/-! ### Vector Partitioning into Disjoint PQ Subspaces -/

section Subvectors

variable {M d_s : ℕ}

/-- Extracts the `j`-th contiguous subvector `v^(j) ∈ ℝ^d_s` from a vector
`v ∈ ℝ^(M * d_s)` (Section 2.1, Eq. (1); Section 4.4). -/
def subvector (v : EuclideanSpace ℝ (Fin (M * d_s))) (j : Fin M) :
    EuclideanSpace ℝ (Fin d_s) :=
  WithLp.toLp 2 (fun t : Fin d_s ↦ v (finProdFinEquiv (j, t)))

/-- Concatenates `M` subvectors `vs j ∈ ℝ^d_s` into a vector in `ℝ^(M * d_s)`
(inverse to `subvector`; Section 2.1, Eq. (1)). -/
def concatSubvectors (vs : Fin M → EuclideanSpace ℝ (Fin d_s)) :
    EuclideanSpace ℝ (Fin (M * d_s)) :=
  WithLp.toLp 2 (fun p : Fin (M * d_s) ↦
    let jt := finProdFinEquiv.symm p
    vs jt.1 jt.2)

/-- Coordinate access for `subvector`. -/
@[simp]
theorem subvector_apply (v : EuclideanSpace ℝ (Fin (M * d_s))) (j : Fin M) (t : Fin d_s) :
    subvector v j t = v (finProdFinEquiv (j, t)) := by
  rfl

/-- Coordinate access for `concatSubvectors` at a `(chunk, offset)` pair. -/
@[simp]
theorem concatSubvectors_apply (vs : Fin M → EuclideanSpace ℝ (Fin d_s)) (j : Fin M)
    (t : Fin d_s) :
    concatSubvectors vs (finProdFinEquiv (j, t)) = vs j t := by
  simp only [concatSubvectors, WithLp.ofLp_toLp, Equiv.symm_apply_apply]

/-- Extracting the `j`-th subvector from a concatenation recovers `vs j`. -/
@[simp]
theorem subvector_concatSubvectors (vs : Fin M → EuclideanSpace ℝ (Fin d_s)) (j : Fin M) :
    subvector (concatSubvectors vs) j = vs j := by
  ext t
  simp only [subvector_apply, concatSubvectors_apply]

/-- Concatenating all `M` subvectors of `v` recovers `v` identically. -/
@[simp]
theorem concatSubvectors_subvector (v : EuclideanSpace ℝ (Fin (M * d_s))) :
    concatSubvectors (subvector v) = v := by
  ext p
  have hp : p = finProdFinEquiv (finProdFinEquiv.symm p) :=
    (finProdFinEquiv.apply_symm_apply p).symm
  conv_lhs => rw [hp]
  rw [concatSubvectors_apply, subvector_apply, ← hp]

/-- Subvector extraction commutes with vector subtraction. -/
@[simp]
theorem subvector_sub (u v : EuclideanSpace ℝ (Fin (M * d_s))) (j : Fin M) :
    subvector (u - v) j = subvector u j - subvector v j := by
  ext t
  rfl

/-- The squared Euclidean norm decomposes as the sum of squared subvector norms across the
`M` disjoint subspaces. -/
theorem norm_sq_eq_sum_subvector (v : EuclideanSpace ℝ (Fin (M * d_s))) :
    ‖v‖ ^ 2 = ∑ j : Fin M, ‖subvector v j‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [EuclideanSpace.real_norm_sq_eq, subvector_apply]
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv (fun p : Fin (M * d_s) ↦ (v p) ^ 2)).symm

/-- Squared Euclidean distance decomposes additively across the `M` disjoint subspaces. -/
theorem norm_sub_sq_eq_sum_subvector (u v : EuclideanSpace ℝ (Fin (M * d_s))) :
    ‖u - v‖ ^ 2 = ∑ j : Fin M, ‖subvector u j - subvector v j‖ ^ 2 := by
  rw [norm_sq_eq_sum_subvector]
  simp only [subvector_sub]

end Subvectors

/-! ### Codebooks, Transposed SoA Layout, Offline Bias, and PQ Encoding -/

section Codebooks

/-- A single-subspace codebook of `K` centroids in `ℝ^d_s` (Section 2.1, Eq. (2)). -/
abbrev SubspaceCodebook (d_s K : ℕ) : Type :=
  Fin K → EuclideanSpace ℝ (Fin d_s)

/-- A full Product Quantization codebook family assigning a `K`-centroid codebook to each of the
`M` subspaces (Section 2.1, Eq. (2)). -/
abbrev PQCodebook (M d_s K : ℕ) : Type :=
  Fin M → SubspaceCodebook d_s K

/-- Conventional array-of-structures (AoS) codebook matrix `C ∈ ℝ^(K × d_s)` whose `l`-th row
stores centroid `c_l`. -/
def codebookMatrix {d_s K : ℕ} (C : SubspaceCodebook d_s K) : Matrix (Fin K) (Fin d_s) ℝ :=
  Matrix.of fun l t ↦ C l t

/-- Transposed structure-of-arrays (SoA) codebook matrix `Cᵀ ∈ ℝ^(d_s × K)` storing all `K`
centroid coordinates contiguously per dimension `t` (Section 4.2, Algorithm 1 input). -/
def transposedCodebook {d_s K : ℕ} (C : SubspaceCodebook d_s K) : Matrix (Fin d_s) (Fin K) ℝ :=
  (codebookMatrix C)ᵀ

/-- Entry lookup in the AoS codebook matrix. -/
@[simp]
theorem codebookMatrix_apply {d_s K : ℕ} (C : SubspaceCodebook d_s K) (l : Fin K) (t : Fin d_s) :
    codebookMatrix C l t = C l t := by
  rfl

/-- Entry lookup in the transposed SoA codebook matrix: `Cᵀ[t, l] = c_l[t]`. -/
@[simp]
theorem transposedCodebook_apply {d_s K : ℕ} (C : SubspaceCodebook d_s K) (t : Fin d_s)
    (l : Fin K) :
    transposedCodebook C t l = C l t := by
  rfl

/-- Offline precomputed centroid bias term `b_l = (1/2) ‖c_l‖²` (Algorithm 1 input; Section 4.4,
Offline and online computation). -/
noncomputable def centroidBias {E : Type*} [Norm E] {K : ℕ} (C : Fin K → E) (l : Fin K) : ℝ :=
  (1 / 2 : ℝ) * ‖C l‖ ^ 2

/-- Definitional formula for `centroidBias`. -/
theorem centroidBias_eq {E : Type*} [Norm E] {K : ℕ} (C : Fin K → E) (l : Fin K) :
    centroidBias C l = (1 / 2 : ℝ) * ‖C l‖ ^ 2 := by
  rfl

/-- Ranking-oriented transformed score `s(v, c) = (1/2) ‖c‖² - ⟨v, c⟩`
(Section 4.4, Eq. `eq:score-reform`). -/
noncomputable def rankingScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v c : E) : ℝ :=
  (1 / 2 : ℝ) * ‖c‖ ^ 2 - inner ℝ v c

/-- Expressing `rankingScore` via the offline centroid bias and online inner product
(Section 4.4, Offline and online computation). -/
theorem rankingScore_eq_bias_sub_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (C : Fin K → E) (v : E) (l : Fin K) :
    rankingScore v (C l) = centroidBias C l - inner ℝ v (C l) := by
  rfl

/-- Baseline subspace PQ encoder assigning subvector `v` to the nearest centroid in `C` under
squared Euclidean distance, with smallest-index tie-breaking (Section 2.1 Eq. (3) `eq:pq-assign`;
Section 4.4 Eq. `eq:pq-argmin`). -/
noncomputable def subspaceEncode {E : Type*} [NormedAddCommGroup E] {K : ℕ} [NeZero K]
    (C : Fin K → E) (v : E) : Fin K :=
  detArgMin fun l ↦ ‖v - C l‖ ^ 2

/-- Reformulated subspace PQ encoder minimizing `rankingScore v (C l)` with smallest-index
tie-breaking (Section 4.4, Eq. `eq:score-reform`). -/
noncomputable def subspaceEncodeReformulated {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} [NeZero K] (C : Fin K → E) (v : E) : Fin K :=
  detArgMin fun l ↦ rankingScore v (C l)

/-- Characterization of `subspaceEncode` via `detArgMin`. -/
theorem subspaceEncode_eq_detArgMin {E : Type*} [NormedAddCommGroup E] {K : ℕ} [NeZero K]
    (C : Fin K → E) (v : E) :
    subspaceEncode C v = detArgMin fun l ↦ ‖v - C l‖ ^ 2 := by
  rfl

/-- Characterization of `subspaceEncodeReformulated` via `detArgMin`. -/
theorem subspaceEncodeReformulated_eq_detArgMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} [NeZero K] (C : Fin K → E) (v : E) :
    subspaceEncodeReformulated C v = detArgMin fun l ↦ rankingScore v (C l) := by
  rfl

/-- `subspaceEncode` achieves minimum squared Euclidean distance over the codebook. -/
theorem subspaceEncode_le {E : Type*} [NormedAddCommGroup E] {K : ℕ} [NeZero K]
    (C : Fin K → E) (v : E) (l : Fin K) :
    ‖v - C (subspaceEncode C v)‖ ^ 2 ≤ ‖v - C l‖ ^ 2 :=
  detArgMin_le (fun k ↦ ‖v - C k‖ ^ 2) l

/-- Full Product Quantization encoding `PQ(v) = (z^(1), ..., z^(M))` under baseline squared
Euclidean distance (Section 2.1, Eq. (4)). -/
noncomputable def pqEncode {M d_s K : ℕ} [NeZero K] (C : PQCodebook M d_s K)
    (v : EuclideanSpace ℝ (Fin (M * d_s))) : Fin M → Fin K :=
  fun j ↦ subspaceEncode (C j) (subvector v j)

/-- Full Product Quantization encoding using the ranking-oriented transformed score in every
subspace (Section 4.4). -/
noncomputable def pqEncodeReformulated {M d_s K : ℕ} [NeZero K] (C : PQCodebook M d_s K)
    (v : EuclideanSpace ℝ (Fin (M * d_s))) : Fin M → Fin K :=
  fun j ↦ subspaceEncodeReformulated (C j) (subvector v j)

/-- Entrywise evaluation of `pqEncode`. -/
theorem pqEncode_apply {M d_s K : ℕ} [NeZero K] (C : PQCodebook M d_s K)
    (v : EuclideanSpace ℝ (Fin (M * d_s))) (j : Fin M) :
    pqEncode C v j = subspaceEncode (C j) (subvector v j) := by
  rfl

/-- Entrywise evaluation of `pqEncodeReformulated`. -/
theorem pqEncodeReformulated_apply {M d_s K : ℕ} [NeZero K] (C : PQCodebook M d_s K)
    (v : EuclideanSpace ℝ (Fin (M * d_s))) (j : Fin M) :
    pqEncodeReformulated C v j = subspaceEncodeReformulated (C j) (subvector v j) := by
  rfl

/-- Reconstructs a full vector in `ℝ^(M * d_s)` from a PQ code `z : Fin M → Fin K` by
concatenating the selected subspace centroids `c_{z(j)}^(j)`. -/
def pqReconstruct {M d_s K : ℕ} (C : PQCodebook M d_s K) (z : Fin M → Fin K) :
    EuclideanSpace ℝ (Fin (M * d_s)) :=
  concatSubvectors fun j ↦ C j (z j)

/-- The `j`-th subvector of a PQ reconstruction is the selected centroid `C j (z j)`. -/
@[simp]
theorem subvector_pqReconstruct {M d_s K : ℕ} (C : PQCodebook M d_s K) (z : Fin M → Fin K)
    (j : Fin M) :
    subvector (pqReconstruct C z) j = C j (z j) :=
  subvector_concatSubvectors (fun j ↦ C j (z j)) j

end Codebooks

end Papers.arxiv_2605_25521
