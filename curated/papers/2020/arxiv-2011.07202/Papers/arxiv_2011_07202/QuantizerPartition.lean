module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Cao, Hongfei Zhu, Yuping Zhao, Dou
   Li, "Nonuniform Quantized Decoder for Polar Codes with Minimum Distortion Quantizer",
   arXiv:2011.07202 (v1), https://arxiv.org/abs/2011.07202v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Minimum-Distortion Quantizers, Optimal Centroids, and Contiguous Partitions

Formalization of Section IV-B (minimum-distortion discrete quantizer formulation, Section IV-B1
optimal reconstruction value, and Section IV-B2 optimal partition and duplicate-symbol merging) of
Zhiwei Cao, Hongfei Zhu, Yuping Zhao, and Dou Li, *Nonuniform Quantized Decoder for Polar Codes
with Minimum Distortion Quantizer* (`arXiv:2011.07202v1`), proved under standard Lean axioms.

## Main declarations

- `quantizerCell`, `cellDistortion`, `quantizerDistortion`, `quantizerDistortion_eq_sum_univ`,
  `quantizerDistortion_nonneg`.
- `optReconstruction`, `hasDerivAt_cellDistortion`, `deriv_cellDistortion_eq_zero_iff`,
  `cellDistortion_eq_centroid_add`, `cellDistortion_optReconstruction_le`,
  `cellDistortion_eq_optReconstruction_iff`, `quantizerDistortion_optReconstruction_le`.
- `mergedValues`, `mergedWeights`, `quantizerDistortion_merged_lift`,
  `quantizerDistortion_merged_eq`, `exists_merged_quantizerDistortion_le`.
- `IsContiguousBoundaries`, `contiguousAssign`, `quantizerCell_contiguousAssign`,
  `contiguousOptLevels`, `contiguousDistortion`,
  `lemma1_exists_contiguous_optimal_quantizer`.
- Concrete `M = 4`, `K = 2` intended-domain witnesses (`exampleLevels`, `exampleWeights`,
  `exampleContigBoundaries`, `exampleNonContigAssign`, `exampleContig_lt_exampleNonContig`).

## Source correspondence

Anchored to `CL.tex` (`arXiv:2011.07202v1`, lines 149–195):

- Section IV-B, Eqs. (12)–(13): `quantizerCell`, `cellDistortion`, `quantizerDistortion`,
  `quantizerDistortion_eq_sum_univ`, `quantizerDistortion_nonneg`.
- Section IV-B1, Eq. (14): `optReconstruction`, `hasDerivAt_cellDistortion`,
  `deriv_cellDistortion_eq_zero_iff`, `cellDistortion_eq_centroid_add`,
  `cellDistortion_optReconstruction_le`, `cellDistortion_eq_optReconstruction_iff`,
  `quantizerDistortion_optReconstruction_le`.
- Section IV-B2, duplicate-merging remark: `mergedValues`, `mergedWeights`,
  `quantizerDistortion_merged_lift`, `quantizerDistortion_merged_eq`,
  `exists_merged_quantizerDistortion_le`.
- Section IV-B2, Lemma 1 and Eq. (15): `IsContiguousBoundaries`, `contiguousAssign`,
  `quantizerCell_contiguousAssign`, `contiguousOptLevels`, `contiguousDistortion`,
  `lemma1_exists_contiguous_optimal_quantizer`.

## Formalization Notes

None (routine positivity and cardinality hypotheses `1 ≤ K ≤ M` and `0 ≤ p i` are explicit).
-/

@[expose] public section

namespace Papers.arxiv_2011_07202

/-! ### Section 1: Discrete Quantizer Distortion -/

section Distortion

/-- Preimage cell of quantization output `k : Fin K` under assignment `q : Fin M → Fin K`. -/
def quantizerCell {M K : ℕ} (q : Fin M → Fin K) (k : Fin K) : Finset (Fin M) :=
  Finset.univ.filter (fun i ↦ q i = k)

/-- Definitional unfolding of `quantizerCell`. -/
theorem quantizerCell_def {M K : ℕ} (q : Fin M → Fin K) (k : Fin K) :
    quantizerCell q k = Finset.univ.filter (fun i ↦ q i = k) := rfl

/-- Membership characterization for `quantizerCell`. -/
@[simp, grind =]
theorem mem_quantizerCell_iff {M K : ℕ} {q : Fin M → Fin K} {k : Fin K} {i : Fin M} :
    i ∈ quantizerCell q k ↔ q i = k := by
  simp [quantizerCell_def]

/-- Distinct quantization outputs induce pairwise disjoint preimage cells. -/
theorem pairwiseDisjoint_quantizerCell {M K : ℕ} (q : Fin M → Fin K) :
    (Set.univ : Set (Fin K)).PairwiseDisjoint (quantizerCell q) := by
  intro k₁ _ k₂ _ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_quantizerCell_iff] at hi₁ hi₂
  exact hne (hi₁.symm.trans hi₂)

/-- Squared-error distortion contributed by a subset `S ⊆ Fin M` mapped to `val : ℝ`. -/
def cellDistortion {M : ℕ} (l p : Fin M → ℝ) (S : Finset (Fin M)) (val : ℝ) : ℝ :=
  ∑ i ∈ S, (l i - val) ^ 2 * p i

/-- Definitional unfolding of `cellDistortion`. -/
theorem cellDistortion_def {M : ℕ} (l p : Fin M → ℝ) (S : Finset (Fin M)) (val : ℝ) :
    cellDistortion l p S val = ∑ i ∈ S, (l i - val) ^ 2 * p i := rfl

/-- Distortion of an empty cell is zero. -/
@[simp, grind =]
theorem cellDistortion_empty {M : ℕ} (l p : Fin M → ℝ) (val : ℝ) :
    cellDistortion l p ∅ val = 0 := by
  simp [cellDistortion_def]

/-- Distortion of a singleton cell `{i}` equals `(l i - val) ^ 2 * p i`. -/
@[simp, grind =]
theorem cellDistortion_singleton {M : ℕ} (l p : Fin M → ℝ) (i : Fin M) (val : ℝ) :
    cellDistortion l p {i} val = (l i - val) ^ 2 * p i := by
  simp [cellDistortion_def]

/-- Cell distortion is nonnegative when all symbol weights in `S` are nonnegative. -/
theorem cellDistortion_nonneg {M : ℕ} {l p : Fin M → ℝ} {S : Finset (Fin M)}
    (hp : ∀ i ∈ S, 0 ≤ p i) (val : ℝ) : 0 ≤ cellDistortion l p S val := by
  rw [cellDistortion_def]
  exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (sq_nonneg _) (hp i hi)

/-- Total squared-error distortion of a `K`-level quantizer `(q, t)` on `(l, p)`. -/
def quantizerDistortion {M K : ℕ} (l p : Fin M → ℝ) (q : Fin M → Fin K)
    (t : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, cellDistortion l p (quantizerCell q k) (t k)

/-- Definitional unfolding of `quantizerDistortion`. -/
theorem quantizerDistortion_def {M K : ℕ} (l p : Fin M → ℝ) (q : Fin M → Fin K)
    (t : Fin K → ℝ) :
    quantizerDistortion l p q t =
      ∑ k : Fin K, cellDistortion l p (quantizerCell q k) (t k) := rfl

/-- Total quantizer distortion written as a single sum over all source symbols `Fin M`. -/
theorem quantizerDistortion_eq_sum_univ {M K : ℕ} (l p : Fin M → ℝ)
    (q : Fin M → Fin K) (t : Fin K → ℝ) :
    quantizerDistortion l p q t = ∑ i : Fin M, (l i - t (q i)) ^ 2 * p i := by
  rw [quantizerDistortion_def]
  have hcell : ∀ k : Fin K,
      cellDistortion l p (quantizerCell q k) (t k) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ q i = k), (l i - t (q i)) ^ 2 * p i := by
    intro k
    rw [cellDistortion_def, quantizerCell_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    rw [hi.2]
  simp_rw [hcell]
  simpa using Finset.sum_fiberwise_eq_sum_filter
    (Finset.univ : Finset (Fin M)) (Finset.univ : Finset (Fin K))
    q (fun i ↦ (l i - t (q i)) ^ 2 * p i)

/-- Total quantizer distortion is nonnegative when all symbol weights are nonnegative. -/
theorem quantizerDistortion_nonneg {M K : ℕ} {l p : Fin M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (q : Fin M → Fin K) (t : Fin K → ℝ) : 0 ≤ quantizerDistortion l p q t := by
  rw [quantizerDistortion_eq_sum_univ]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (hp i)

end Distortion

/-! ### Section 2: Optimal Reconstruction Value (Centroid) -/

section Centroid

/-- Weighted centroid `(∑ i ∈ S, l i * p i) / (∑ i ∈ S, p i)` of a cell `S`. -/
noncomputable def optReconstruction {M : ℕ} (l p : Fin M → ℝ)
    (S : Finset (Fin M)) : ℝ :=
  (∑ i ∈ S, l i * p i) / (∑ i ∈ S, p i)

/-- Definitional unfolding of `optReconstruction`. -/
theorem optReconstruction_def {M : ℕ} (l p : Fin M → ℝ) (S : Finset (Fin M)) :
    optReconstruction l p S = (∑ i ∈ S, l i * p i) / (∑ i ∈ S, p i) := rfl

/-- Centroid of a positively weighted singleton cell `{i}` equals `l i`. -/
theorem optReconstruction_singleton {M : ℕ} (l p : Fin M → ℝ) {i : Fin M}
    (hp : p i ≠ 0) : optReconstruction l p {i} = l i := by
  simp [optReconstruction_def, mul_div_cancel_right₀ _ hp]

/-- Derivative of `val ↦ cellDistortion l p S val` at `val`. -/
theorem hasDerivAt_cellDistortion {M : ℕ} (l p : Fin M → ℝ) (S : Finset (Fin M))
    (val : ℝ) :
    HasDerivAt (fun x ↦ cellDistortion l p S x)
      (2 * ((∑ i ∈ S, p i) * val - ∑ i ∈ S, l i * p i)) val := by
  have hterm : ∀ i ∈ S,
      HasDerivAt (fun x ↦ (l i - x) ^ 2 * p i) (2 * (val - l i) * p i) val := by
    intro i _
    have hsub : HasDerivAt (fun x ↦ l i - x) (-1) val := (hasDerivAt_id val).const_sub (l i)
    have hsq : HasDerivAt (fun x ↦ (l i - x) ^ 2) (2 * (l i - val) ^ (2 - 1) * (-1)) val :=
      hsub.pow 2
    have hmul : HasDerivAt (fun x ↦ (l i - x) ^ 2 * p i)
        ((2 * (l i - val) ^ (2 - 1) * (-1)) * p i) val := hsq.mul_const (p i)
    convert hmul using 1
    ring
  have hsum : HasDerivAt (fun x ↦ ∑ i ∈ S, (l i - x) ^ 2 * p i)
      (∑ i ∈ S, 2 * (val - l i) * p i) val :=
    HasDerivAt.fun_sum fun i hi ↦ hterm i hi
  have hderiv :
      (∑ i ∈ S, 2 * (val - l i) * p i) =
        2 * ((∑ i ∈ S, p i) * val - ∑ i ∈ S, l i * p i) := by
    calc
      ∑ i ∈ S, 2 * (val - l i) * p i
          = ∑ i ∈ S, 2 * (p i * val - l i * p i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = 2 * ∑ i ∈ S, (p i * val - l i * p i) := (Finset.mul_sum _ _ _).symm
      _ = 2 * (∑ i ∈ S, p i * val - ∑ i ∈ S, l i * p i) := by
            rw [Finset.sum_sub_distrib]
      _ = 2 * ((∑ i ∈ S, p i) * val - ∑ i ∈ S, l i * p i) := by
            rw [Finset.sum_mul]
  rw [hderiv] at hsum
  simpa [cellDistortion_def] using hsum

/-- Explicit formula for `deriv (cellDistortion l p S) val`. -/
theorem deriv_cellDistortion_eq {M : ℕ} (l p : Fin M → ℝ) (S : Finset (Fin M))
    (val : ℝ) :
    deriv (cellDistortion l p S) val =
      2 * ((∑ i ∈ S, p i) * val - ∑ i ∈ S, l i * p i) :=
  (hasDerivAt_cellDistortion l p S val).deriv

/-- When the cell mass `∑ i ∈ S, p i` is strictly positive, the derivative of cell distortion
vanishes at `val` if and only if `val` equals the centroid `optReconstruction l p S`. -/
theorem deriv_cellDistortion_eq_zero_iff {M : ℕ} {l p : Fin M → ℝ}
    {S : Finset (Fin M)} (hpos : 0 < ∑ i ∈ S, p i) (val : ℝ) :
    deriv (cellDistortion l p S) val = 0 ↔ val = optReconstruction l p S := by
  rw [deriv_cellDistortion_eq, mul_eq_zero]
  have hne : ∑ i ∈ S, p i ≠ 0 := hpos.ne'
  constructor
  · intro h
    rcases h with h2 | h0
    · norm_num at h2
    · rw [optReconstruction_def, eq_div_iff hne]
      linarith
  · intro hval
    right
    rw [hval, optReconstruction_def, mul_div_cancel₀ _ hne, sub_self]

private lemma cellDistortion_eq_centroid_add_of_sum_ne_zero {M : ℕ} (l p : Fin M → ℝ)
    (S : Finset (Fin M)) (hsum : ∑ i ∈ S, p i ≠ 0) (val : ℝ) :
    cellDistortion l p S val =
      cellDistortion l p S (optReconstruction l p S) +
        (∑ i ∈ S, p i) * (optReconstruction l p S - val) ^ 2 := by
  set tStar := optReconstruction l p S
  have hcross : ∑ i ∈ S, (l i - tStar) * p i = 0 := by
    have htStar : tStar = optReconstruction l p S := rfl
    calc
      ∑ i ∈ S, (l i - tStar) * p i
          = ∑ i ∈ S, (l i * p i - tStar * p i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = ∑ i ∈ S, l i * p i - ∑ i ∈ S, tStar * p i := by rw [Finset.sum_sub_distrib]
      _ = ∑ i ∈ S, l i * p i - tStar * ∑ i ∈ S, p i := by rw [Finset.mul_sum]
      _ = 0 := by
            rw [htStar, optReconstruction_def, div_mul_cancel₀ _ hsum, sub_self]
  calc
    cellDistortion l p S val
        = ∑ i ∈ S, ((l i - tStar) ^ 2 * p i +
            2 * (tStar - val) * ((l i - tStar) * p i) +
            (tStar - val) ^ 2 * p i) := by
          rw [cellDistortion_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = (∑ i ∈ S, (l i - tStar) ^ 2 * p i +
          ∑ i ∈ S, 2 * (tStar - val) * ((l i - tStar) * p i)) +
          ∑ i ∈ S, (tStar - val) ^ 2 * p i := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = cellDistortion l p S tStar +
          2 * (tStar - val) * ∑ i ∈ S, (l i - tStar) * p i +
          (tStar - val) ^ 2 * ∑ i ∈ S, p i := by
          rw [cellDistortion_def, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = cellDistortion l p S tStar + (∑ i ∈ S, p i) * (tStar - val) ^ 2 := by
          rw [hcross, mul_zero, add_zero, mul_comm (∑ i ∈ S, p i)]

/-- Exact weighted Pythagorean decomposition of cell distortion around the centroid when all
weights in `S` are nonnegative. -/
theorem cellDistortion_eq_centroid_add {M : ℕ} {l p : Fin M → ℝ} {S : Finset (Fin M)}
    (hp : ∀ i ∈ S, 0 ≤ p i) (val : ℝ) :
    cellDistortion l p S val =
      cellDistortion l p S (optReconstruction l p S) +
        (∑ i ∈ S, p i) * (optReconstruction l p S - val) ^ 2 := by
  by_cases hsum : ∑ i ∈ S, p i = 0
  · have hp0 : ∀ i ∈ S, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hsum
    have hzero : ∀ v : ℝ, cellDistortion l p S v = 0 := by
      intro v
      rw [cellDistortion_def]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [hp0 i hi, mul_zero]
    rw [hzero val, hzero (optReconstruction l p S), hsum, zero_mul, add_zero]
  · exact cellDistortion_eq_centroid_add_of_sum_ne_zero l p S hsum val

/-- The centroid `optReconstruction l p S` minimizes `cellDistortion l p S` over all `val : ℝ`
whenever all weights in `S` are nonnegative. -/
theorem cellDistortion_optReconstruction_le {M : ℕ} {l p : Fin M → ℝ}
    {S : Finset (Fin M)} (hp : ∀ i ∈ S, 0 ≤ p i) (val : ℝ) :
    cellDistortion l p S (optReconstruction l p S) ≤ cellDistortion l p S val := by
  rw [cellDistortion_eq_centroid_add hp val]
  exact le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg hp) (sq_nonneg _))

/-- When the cell mass `∑ i ∈ S, p i` is strictly positive, the centroid is the unique global
minimizer of `cellDistortion l p S`. -/
theorem cellDistortion_eq_optReconstruction_iff {M : ℕ} {l p : Fin M → ℝ}
    {S : Finset (Fin M)} (hpos : 0 < ∑ i ∈ S, p i) (val : ℝ) :
    cellDistortion l p S val = cellDistortion l p S (optReconstruction l p S) ↔
      val = optReconstruction l p S := by
  rw [cellDistortion_eq_centroid_add_of_sum_ne_zero l p S hpos.ne' val]
  simp only [add_eq_left, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h
    rcases h with h0 | h0
    · exact absurd h0 hpos.ne'
    · exact h0.symm
  · intro h
    exact Or.inr h.symm

/-- Replacing arbitrary reconstruction levels `t` by cell centroids does not increase total
quantizer distortion whenever all symbol weights are nonnegative. -/
theorem quantizerDistortion_optReconstruction_le {M K : ℕ} {l p : Fin M → ℝ}
    (hp : ∀ i, 0 ≤ p i) (q : Fin M → Fin K) (t : Fin K → ℝ) :
    quantizerDistortion l p q (fun k ↦ optReconstruction l p (quantizerCell q k)) ≤
      quantizerDistortion l p q t := by
  rw [quantizerDistortion_def, quantizerDistortion_def]
  exact Finset.sum_le_sum fun k _ ↦
    cellDistortion_optReconstruction_le (fun i _ ↦ hp i) (t k)

end Centroid

/-! ### Section 3: Duplicate-Symbol Merging -/

section MergeDuplicates

/-- Representative values on `Fin M` obtained by merging symbols `idx.castSucc` and `idx.succ`
in `Fin (M + 1)` into index `idx`. -/
def mergedValues {M : ℕ} (l : Fin (M + 1) → ℝ) (idx : Fin M) : Fin M → ℝ :=
  fun j ↦ l (idx.succ.succAbove j)

/-- Definitional unfolding of `mergedValues`. -/
theorem mergedValues_def {M : ℕ} (l : Fin (M + 1) → ℝ) (idx : Fin M) :
    mergedValues l idx = fun j ↦ l (idx.succ.succAbove j) := rfl

/-- Pointwise evaluation of `mergedValues`. -/
@[simp, grind =]
theorem mergedValues_apply {M : ℕ} (l : Fin (M + 1) → ℝ) (idx j : Fin M) :
    mergedValues l idx j = l (idx.succ.succAbove j) := rfl

/-- At the merged index `idx`, `mergedValues` takes the value `l idx.castSucc`. -/
theorem mergedValues_self {M : ℕ} (l : Fin (M + 1) → ℝ) (idx : Fin M) :
    mergedValues l idx idx = l idx.castSucc := by
  simp [mergedValues_apply]

/-- Merging duplicates preserves monotonicity of representative values. -/
theorem mergedValues_mono {M : ℕ} {l : Fin (M + 1) → ℝ} (hl : Monotone l) (idx : Fin M) :
    Monotone (mergedValues l idx) :=
  fun _ _ hjk ↦ hl (idx.succ.succAboveOrderEmb.monotone hjk)

/-- Symbol weights on `Fin M` obtained by summing the weights of `idx.castSucc` and
`idx.succ` at index `idx`. -/
def mergedWeights {M : ℕ} (p : Fin (M + 1) → ℝ) (idx : Fin M) : Fin M → ℝ :=
  fun j ↦ if j = idx then p idx.castSucc + p idx.succ else p (idx.succ.succAbove j)

/-- Definitional unfolding of `mergedWeights`. -/
theorem mergedWeights_def {M : ℕ} (p : Fin (M + 1) → ℝ) (idx : Fin M) :
    mergedWeights p idx =
      fun j ↦ if j = idx then p idx.castSucc + p idx.succ else p (idx.succ.succAbove j) := rfl

/-- Pointwise evaluation of `mergedWeights`. -/
@[simp, grind =]
theorem mergedWeights_apply {M : ℕ} (p : Fin (M + 1) → ℝ) (idx j : Fin M) :
    mergedWeights p idx j =
      if j = idx then p idx.castSucc + p idx.succ else p (idx.succ.succAbove j) := rfl

/-- Merging preserves nonnegativity of symbol weights. -/
theorem mergedWeights_nonneg {M : ℕ} {p : Fin (M + 1) → ℝ} (hp : ∀ i, 0 ≤ p i)
    (idx : Fin M) (j : Fin M) : 0 ≤ mergedWeights p idx j := by
  rw [mergedWeights_apply]
  split_ifs
  · exact add_nonneg (hp _) (hp _)
  · exact hp _

/-- Merging preserves the total weight sum. -/
theorem sum_mergedWeights {M : ℕ} (p : Fin (M + 1) → ℝ) (idx : Fin M) :
    ∑ j : Fin M, mergedWeights p idx j = ∑ i : Fin (M + 1), p i := by
  have hsplit : ∀ j : Fin M,
      mergedWeights p idx j = p (idx.succ.succAbove j) + if j = idx then p idx.succ else 0 := by
    intro j
    rw [mergedWeights_apply]
    split_ifs with h
    · rw [h, Fin.succAbove_succ_self]
    · rw [add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [add_comm, ← Fin.sum_univ_succAbove p idx.succ]

private lemma predAbove_succAbove_succ {M : ℕ} (idx j : Fin M) :
    idx.predAbove (idx.succ.succAbove j) = j := by
  rcases le_or_gt j idx with hj | hj
  · rw [Fin.succAbove_succ_of_le _ _ hj, Fin.predAbove_castSucc_of_le _ _ hj]
  · rw [Fin.succAbove_succ_of_lt _ _ hj, Fin.predAbove_succ_of_le _ _ hj.le]

/-- Lifting any `K`-level quantizer on the merged alphabet via `idx.predAbove` preserves total
quantizer distortion whenever `l idx.castSucc = l idx.succ`. -/
theorem quantizerDistortion_merged_lift {M K : ℕ} {l p : Fin (M + 1) → ℝ} {idx : Fin M}
    (hl : l idx.castSucc = l idx.succ) (q : Fin M → Fin K) (t : Fin K → ℝ) :
    quantizerDistortion l p (fun i ↦ q (idx.predAbove i)) t =
      quantizerDistortion (mergedValues l idx) (mergedWeights p idx) q t := by
  rw [quantizerDistortion_eq_sum_univ, quantizerDistortion_eq_sum_univ]
  have hterm : ∀ j : Fin M,
      (mergedValues l idx j - t (q j)) ^ 2 * mergedWeights p idx j =
        (l (idx.succ.succAbove j) - t (q (idx.predAbove (idx.succ.succAbove j)))) ^ 2 *
            p (idx.succ.succAbove j) +
          if j = idx then (l idx.succ - t (q (idx.predAbove idx.succ))) ^ 2 * p idx.succ
          else 0 := by
    intro j
    rw [mergedValues_apply, mergedWeights_apply, predAbove_succAbove_succ]
    split_ifs with hj
    · subst hj
      rw [Fin.succAbove_succ_self, Fin.predAbove_succ_self, hl]
      ring
    · rw [add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succAbove (fun i ↦ (l i - t (q (idx.predAbove i))) ^ 2 * p i) idx.succ,
    add_comm]

/-- Restricting a quantizer that agrees on duplicate symbols `idx.castSucc` and `idx.succ`
to the merged alphabet preserves total quantizer distortion exactly. -/
theorem quantizerDistortion_merged_eq {M K : ℕ} {l p : Fin (M + 1) → ℝ} {idx : Fin M}
    (hl : l idx.castSucc = l idx.succ) {q : Fin (M + 1) → Fin K}
    (hq : q idx.castSucc = q idx.succ) (t : Fin K → ℝ) :
    quantizerDistortion (mergedValues l idx) (mergedWeights p idx)
        (fun j ↦ q (idx.succ.succAbove j)) t =
      quantizerDistortion l p q t := by
  rw [← quantizerDistortion_merged_lift (p := p) hl (fun j ↦ q (idx.succ.succAbove j)) t]
  have hqeq : (fun i ↦ q (idx.succ.succAbove (idx.predAbove i))) = q := by
    funext i
    by_cases hi : i = idx.succ
    · rw [hi, Fin.predAbove_succ_self, Fin.succAbove_succ_self, hq]
    · rw [Fin.succ_succAbove_predAbove hi]
  rw [hqeq]

/-- Any quantizer on an alphabet with duplicate symbols `l idx.castSucc = l idx.succ` can be
projected to a merged quantizer of no greater distortion when weights are nonnegative. -/
theorem exists_merged_quantizerDistortion_le {M K : ℕ} {l p : Fin (M + 1) → ℝ}
    {idx : Fin M} (hl : l idx.castSucc = l idx.succ) (hp : ∀ i, 0 ≤ p i)
    (q : Fin (M + 1) → Fin K) (t : Fin K → ℝ) :
    ∃ q' : Fin M → Fin K,
      quantizerDistortion (mergedValues l idx) (mergedWeights p idx) q' t ≤
        quantizerDistortion l p q t := by
  by_cases hle : (l idx.castSucc - t (q idx.castSucc)) ^ 2 ≤
      (l idx.succ - t (q idx.succ)) ^ 2
  · let q₀ : Fin (M + 1) → Fin K := fun i ↦ if i = idx.succ then q idx.castSucc else q i
    have hq₀ : q₀ idx.castSucc = q₀ idx.succ := by
      simp [q₀]
    refine ⟨fun j ↦ q₀ (idx.succ.succAbove j), ?_⟩
    rw [quantizerDistortion_merged_eq hl hq₀ t,
      quantizerDistortion_eq_sum_univ, quantizerDistortion_eq_sum_univ]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = idx.succ
    · subst hi
      simp only [q₀, ite_true]
      rw [hl] at hle
      exact mul_le_mul_of_nonneg_right hle (hp _)
    · simp [q₀, hi]
  · have hlt : (l idx.succ - t (q idx.succ)) ^ 2 ≤
        (l idx.castSucc - t (q idx.castSucc)) ^ 2 := le_of_not_ge hle
    let q₀ : Fin (M + 1) → Fin K := fun i ↦ if i = idx.castSucc then q idx.succ else q i
    have hq₀ : q₀ idx.castSucc = q₀ idx.succ := by
      simp [q₀]
    refine ⟨fun j ↦ q₀ (idx.succ.succAbove j), ?_⟩
    rw [quantizerDistortion_merged_eq hl hq₀ t,
      quantizerDistortion_eq_sum_univ, quantizerDistortion_eq_sum_univ]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = idx.castSucc
    · subst hi
      simp only [q₀, ite_true]
      rw [← hl] at hlt
      exact mul_le_mul_of_nonneg_right hlt (hp _)
    · simp [q₀, hi]

end MergeDuplicates

/-! ### Section 4: Contiguous Partitions and Optimal Partition Lemma -/

section ContiguousPartition

/-- Strictly increasing boundary sequence `0 = a 0 < a 1 < ⋯ < a K = M` defining a
contiguous `K`-cell partition of `Fin M`. -/
def IsContiguousBoundaries (M K : ℕ) (a : Fin (K + 1) → ℕ) : Prop :=
  a 0 = 0 ∧ a (Fin.last K) = M ∧ StrictMono a

/-- Definitional unfolding of `IsContiguousBoundaries`. -/
theorem isContiguousBoundaries_def (M K : ℕ) (a : Fin (K + 1) → ℕ) :
    IsContiguousBoundaries M K a = (a 0 = 0 ∧ a (Fin.last K) = M ∧ StrictMono a) := rfl

/-- Equivalence characterization of `IsContiguousBoundaries`. -/
@[simp, grind =]
theorem isContiguousBoundaries_iff (M K : ℕ) (a : Fin (K + 1) → ℕ) :
    IsContiguousBoundaries M K a ↔ a 0 = 0 ∧ a (Fin.last K) = M ∧ StrictMono a := Iff.rfl

/-- Contiguous `K`-cell boundaries for `M` symbols imply `K ≤ M`. -/
theorem IsContiguousBoundaries.le_card {M K : ℕ} {a : Fin (K + 1) → ℕ}
    (ha : IsContiguousBoundaries M K a) : K ≤ M := by
  have hle : ∀ j : Fin (K + 1), j.val ≤ a j := by
    intro j
    induction j using Fin.induction with
    | zero => simp [ha.1]
    | succ j ih =>
      change j.val ≤ a j.castSucc at ih
      have hlt : a j.castSucc < a j.succ := ha.2.2 Fin.castSucc_lt_succ
      rw [Fin.val_succ]
      omega
  simpa [ha.2.1] using hle (Fin.last K)

/-- Assignment of source index `i : Fin M` to the first cell `k : Fin K` with
`a k.castSucc ≤ i.val < a k.succ`, defaulting to `0` if `a` is not a valid boundary tuple. -/
def contiguousAssign (M K : ℕ) [NeZero K] (a : Fin (K + 1) → ℕ) (i : Fin M) : Fin K :=
  if h : ∃ k : Fin K, a k.castSucc ≤ i.val ∧ i.val < a k.succ then
    Fin.find (fun k : Fin K ↦ a k.castSucc ≤ i.val ∧ i.val < a k.succ) h
  else 0

/-- Definitional unfolding of `contiguousAssign`. -/
theorem contiguousAssign_def (M K : ℕ) [NeZero K] (a : Fin (K + 1) → ℕ) (i : Fin M) :
    contiguousAssign M K a i =
      if h : ∃ k : Fin K, a k.castSucc ≤ i.val ∧ i.val < a k.succ then
        Fin.find (fun k : Fin K ↦ a k.castSucc ≤ i.val ∧ i.val < a k.succ) h
      else 0 := rfl

private lemma exists_interval_of_monotone_boundaries {M K : ℕ} [NeZero K]
    {a : Fin (K + 1) → ℕ} (ha0 : a 0 = 0) (haLast : a (Fin.last K) = M)
    (i : Fin M) : ∃ k : Fin K, a k.castSucc ≤ i.val ∧ i.val < a k.succ := by
  have hKpos : 0 < K := NeZero.pos K
  let kLast : Fin K := ⟨K - 1, Nat.sub_lt hKpos Nat.zero_lt_one⟩
  have hkLast_succ : kLast.succ = Fin.last K := by
    ext
    simp [kLast, Nat.sub_add_cancel hKpos]
  have hex : ∃ k : Fin K, i.val < a k.succ :=
    ⟨kLast, by rw [hkLast_succ, haLast]; exact i.isLt⟩
  let k₀ : Fin K := Fin.find (fun k : Fin K ↦ i.val < a k.succ) hex
  refine ⟨k₀, ?_, Fin.find_spec hex⟩
  cases hk0_val : k₀.val with
  | zero =>
    have hk0_eq : k₀.castSucc = 0 := Fin.ext hk0_val
    rw [hk0_eq, ha0]
    exact Nat.zero_le _
  | succ m =>
    let j : Fin K := ⟨m, by omega⟩
    have hj_lt : j < k₀ := by
      change m < k₀.val
      omega
    have hnot : ¬ i.val < a j.succ := Fin.find_min hex hj_lt
    have hcast : j.succ = k₀.castSucc := by
      ext
      change m + 1 = k₀.val
      omega
    rw [← hcast]
    exact Nat.le_of_not_lt hnot

/-- Under contiguous boundaries `a`, `contiguousAssign M K a i = k` holds if and only if
`a k.castSucc ≤ i.val < a k.succ`. -/
theorem contiguousAssign_eq_iff {M K : ℕ} [NeZero K] {a : Fin (K + 1) → ℕ}
    (ha : IsContiguousBoundaries M K a) (i : Fin M) (k : Fin K) :
    contiguousAssign M K a i = k ↔ a k.castSucc ≤ i.val ∧ i.val < a k.succ := by
  have hex := exists_interval_of_monotone_boundaries ha.1 ha.2.1 i
  have hspec : a (contiguousAssign M K a i).castSucc ≤ i.val ∧
      i.val < a (contiguousAssign M K a i).succ := by
    rw [contiguousAssign_def, dite_eq_left hex]
    exact Fin.find_spec hex
  constructor
  · intro heq
    rwa [← heq]
  · intro hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (contiguousAssign M K a i).succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      have hmono : a (contiguousAssign M K a i).succ ≤ a k.castSucc := ha.2.2.monotone hle
      omega
    · have hle : k.succ ≤ (contiguousAssign M K a i).castSucc := Fin.succ_le_castSucc_iff.mpr hgt
      have hmono : a k.succ ≤ a (contiguousAssign M K a i).castSucc := ha.2.2.monotone hle
      omega

/-- Under contiguous boundaries `a`, the `k`-th quantizer cell of `contiguousAssign M K a`
consists precisely of indices `i : Fin M` with `a k.castSucc ≤ i.val < a k.succ`. -/
theorem quantizerCell_contiguousAssign {M K : ℕ} [NeZero K] {a : Fin (K + 1) → ℕ}
    (ha : IsContiguousBoundaries M K a) (k : Fin K) :
    quantizerCell (contiguousAssign M K a) k =
      Finset.univ.filter (fun i : Fin M ↦ a k.castSucc ≤ i.val ∧ i.val < a k.succ) := by
  ext i
  simp [mem_quantizerCell_iff, contiguousAssign_eq_iff ha]

/-- Optimal reconstruction levels associated with boundary sequence `a`. -/
noncomputable def contiguousOptLevels {M K : ℕ} (l p : Fin M → ℝ)
    (a : Fin (K + 1) → ℕ) (k : Fin K) : ℝ :=
  optReconstruction l p (quantizerCell (@contiguousAssign M K ⟨Nat.ne_zero_of_lt k.pos⟩ a) k)

/-- Definitional unfolding of `contiguousOptLevels` when `[NeZero K]` is in scope. -/
theorem contiguousOptLevels_def {M K : ℕ} [NeZero K] (l p : Fin M → ℝ)
    (a : Fin (K + 1) → ℕ) (k : Fin K) :
    contiguousOptLevels l p a k =
      optReconstruction l p (quantizerCell (contiguousAssign M K a) k) := rfl

/-- Total distortion of a contiguous partition `a` paired with its optimal centroid levels. -/
noncomputable def contiguousDistortion {M K : ℕ} (l p : Fin M → ℝ)
    (a : Fin (K + 1) → ℕ) : ℝ :=
  if hK : K = 0 then 0 else
    quantizerDistortion l p (@contiguousAssign M K ⟨hK⟩ a) (contiguousOptLevels l p a)

/-- Definitional unfolding of `contiguousDistortion`. -/
theorem contiguousDistortion_def {M K : ℕ} (l p : Fin M → ℝ) (a : Fin (K + 1) → ℕ) :
    contiguousDistortion l p a =
      if hK : K = 0 then 0 else
        quantizerDistortion l p (@contiguousAssign M K ⟨hK⟩ a) (contiguousOptLevels l p a) := rfl

/-- Characterization of `contiguousDistortion` when `[NeZero K]` is in scope. -/
theorem contiguousDistortion_eq {M K : ℕ} [NeZero K] (l p : Fin M → ℝ)
    (a : Fin (K + 1) → ℕ) :
    contiguousDistortion l p a =
      quantizerDistortion l p (contiguousAssign M K a) (contiguousOptLevels l p a) :=
  dite_eq_right (NeZero.ne K)

private lemma exists_superset_card_eq_of_subset {α : Type*} {n : ℕ}
    {U S : Finset α} (hUS : U ⊆ S) (hU : U.card ≤ n) (hn : n ≤ S.card) :
    ∃ A : Finset α, U ⊆ A ∧ A ⊆ S ∧ A.card = n := by
  classical
  suffices h : ∀ d : ℕ, ∀ T : Finset α, T ⊆ S → T.card + d = n →
      ∃ A : Finset α, T ⊆ A ∧ A ⊆ S ∧ A.card = n from
    h (n - U.card) U hUS (Nat.add_sub_of_le hU)
  intro d
  induction d with
  | zero =>
    intro T hTS hcard
    exact ⟨T, Finset.Subset.rfl, hTS, by omega⟩
  | succ d ih =>
    intro T hTS hcard
    have hlt : T.card < S.card := by omega
    have hne : (S \ T).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hTS]
      omega
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_sdiff] at hx
    have hxS : x ∈ S := hx.1
    have hxT : x ∉ T := hx.2
    have hsub : insert x T ⊆ S := Finset.insert_subset_iff.mpr ⟨hxS, hTS⟩
    have hcard' : (insert x T).card + d = n := by
      rw [Finset.card_insert_of_notMem hxT]
      omega
    obtain ⟨A, hTA, hAS, hAcard⟩ := ih (insert x T) hsub hcard'
    exact ⟨A, (Finset.subset_insert x T).trans hTA, hAS, hAcard⟩

private lemma exists_contiguous_refinement {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {b : Fin (K + 1) → ℕ} (hb0 : b 0 = 0) (hbLast : b (Fin.last K) = M)
    (hbMono : Monotone b) :
    ∃ a : Fin (K + 1) → ℕ, IsContiguousBoundaries M K a ∧
      ∀ k : Fin K, ∃ k' : Fin K,
        ∀ i : Fin M, a k.castSucc ≤ i.val → i.val < a k.succ →
          b k'.castSucc ≤ i.val ∧ i.val < b k'.succ := by
  let S : Finset ℕ := Finset.Ioo 0 M
  let U : Finset ℕ := (Finset.univ.image b) \ {0, M}
  have hUS : U ⊆ S := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨⟨m, _, rfl⟩, hne⟩
    rw [Finset.mem_Ioo]
    have h0le : 0 ≤ b m := hb0 ▸ hbMono (Fin.zero_le m)
    have hleM : b m ≤ M := hbLast ▸ hbMono (Fin.le_last m)
    push Not at hne
    exact ⟨lt_of_le_of_ne h0le hne.1.symm, lt_of_le_of_ne hleM hne.2⟩
  have hpair_sub : ({0, M} : Finset ℕ) ⊆ Finset.univ.image b := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hb0⟩
    · exact Finset.mem_image.mpr ⟨Fin.last K, Finset.mem_univ _, hbLast⟩
  have hMpos : 0 < M := lt_of_lt_of_le hK hKM
  have hpair_card : ({0, M} : Finset ℕ).card = 2 := Finset.card_pair hMpos.ne
  have hUcard : U.card ≤ K - 1 := by
    rw [Finset.card_sdiff_of_subset hpair_sub, hpair_card]
    have himg : (Finset.univ.image b).card ≤ K + 1 :=
      (Finset.card_image_le).trans (by simp)
    omega
  have hScard : K - 1 ≤ S.card := by
    rw [Nat.card_Ioo]
    omega
  obtain ⟨A, hUA, hAS, hAcard⟩ := exists_superset_card_eq_of_subset hUS hUcard hScard
  let B : Finset ℕ := insert 0 (insert M A)
  have h0_not_mem : (0 : ℕ) ∉ insert M A := by
    rw [Finset.mem_insert]
    rintro (rfl | hA)
    · exact hMpos.ne rfl
    · have := Finset.mem_Ioo.mp (hAS hA)
      omega
  have hM_not_mem : M ∉ A := by
    intro hA
    have := Finset.mem_Ioo.mp (hAS hA)
    omega
  have hBcard : B.card = K + 1 := by
    dsimp [B]
    rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_insert_of_notMem hM_not_mem, hAcard]
    omega
  let emb := B.orderEmbOfFin hBcard
  let a : Fin (K + 1) → ℕ := fun j ↦ emb j
  have ha_mem : ∀ j : Fin (K + 1), a j ∈ B := fun j ↦ B.orderEmbOfFin_mem hBcard j
  have ha_bounds : ∀ x ∈ B, 0 ≤ x ∧ x ≤ M := by
    intro x hx
    dsimp [B] at hx
    rw [Finset.mem_insert, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxA
    · exact ⟨le_rfl, hMpos.le⟩
    · exact ⟨hMpos.le, le_rfl⟩
    · have hIoo := Finset.mem_Ioo.mp (hAS hxA)
      exact ⟨hIoo.1.le, hIoo.2.le⟩
  have ha0 : a 0 = 0 := by
    have h0B : (0 : ℕ) ∈ B := Finset.mem_insert_self 0 _
    have h0rng : (0 : ℕ) ∈ Set.range emb := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, hj⟩ := h0rng
    exact Nat.eq_zero_of_le_zero ((emb.monotone (Fin.zero_le j)).trans hj.le)
  have haLast : a (Fin.last K) = M := by
    have hMB : M ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self M _)
    have hMrng : M ∈ Set.range emb := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, hj⟩ := hMrng
    have hle1 : M ≤ a (Fin.last K) := hj.symm.trans_le (emb.monotone (Fin.le_last j))
    have hle2 : a (Fin.last K) ≤ M := (ha_bounds _ (ha_mem (Fin.last K))).2
    exact le_antisymm hle2 hle1
  have haContig : IsContiguousBoundaries M K a := ⟨ha0, haLast, emb.strictMono⟩
  refine ⟨a, haContig, fun k ↦ ?_⟩
  have ha_lt_M : a k.castSucc < M := by
    rw [← haLast]
    exact emb.strictMono ((Fin.castSucc_lt_succ (i := k)).trans_le (Fin.le_last k.succ))
  let i₀ : Fin M := ⟨a k.castSucc, ha_lt_M⟩
  obtain ⟨k', hk'⟩ :=
    @exists_interval_of_monotone_boundaries M K ⟨Nat.ne_zero_of_lt hK⟩ b hb0 hbLast i₀
  have hbk'_mem : b k'.succ ∈ B := by
    by_cases h0 : b k'.succ = 0
    · exact h0 ▸ Finset.mem_insert_self 0 _
    · by_cases hM : b k'.succ = M
      · exact hM ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self M _)
      · have hU : b k'.succ ∈ U := by
          rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨⟨k'.succ, Finset.mem_univ _, rfl⟩, by push Not; exact ⟨h0, hM⟩⟩
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hUA hU))
  have hbk'_rng : b k'.succ ∈ Set.range emb := by
    rwa [Finset.range_orderEmbOfFin]
  obtain ⟨j, hj⟩ := hbk'_rng
  have hak_le : a k.succ ≤ b k'.succ := by
    have hjk : k.castSucc < j := by
      by_contra hle
      have hle' : j ≤ k.castSucc := le_of_not_gt hle
      have hcmp : b k'.succ ≤ a k.castSucc := hj.symm.trans_le (emb.monotone hle')
      have hlt : a k.castSucc < b k'.succ := hk'.2
      omega
    have hj_ge : k.succ ≤ j := hjk
    exact (emb.monotone hj_ge).trans hj.le
  refine ⟨k', fun i hi1 hi2 ↦ ?_⟩
  exact ⟨hk'.1.trans hi1, hi2.trans_le hak_le⟩

private lemma lemma1_aux {M K : ℕ} [NeZero K] (hKM : K ≤ M)
    {l p : Fin M → ℝ} (hl : StrictMono l) (hp : ∀ i, 0 ≤ p i) :
    ∃ a : Fin (K + 1) → ℕ, IsContiguousBoundaries M K a ∧
      ∀ (q : Fin M → Fin K) (t : Fin K → ℝ),
        contiguousDistortion l p a ≤ quantizerDistortion l p q t := by
  classical
  let distOfPart : (Fin M → Fin K) → ℝ :=
    fun q ↦ quantizerDistortion l p q (fun k ↦ optReconstruction l p (quantizerCell q k))
  let qInit : Fin M → Fin K := fun _ ↦ 0
  obtain ⟨q₀, _, hq₀min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin M → Fin K)) distOfPart ⟨qInit, by simp⟩
  let t₀ : Fin K → ℝ := fun k ↦ optReconstruction l p (quantizerCell q₀ k)
  let σ : Equiv.Perm (Fin K) := Tuple.sort t₀
  let t₁ : Fin K → ℝ := t₀ ∘ σ
  let q₁ : Fin M → Fin K := fun i ↦ σ.symm (q₀ i)
  have ht₁Mono : Monotone t₁ := Tuple.monotone_sort t₀
  have hsort_eq : quantizerDistortion l p q₁ t₁ = distOfPart q₀ := by
    dsimp [distOfPart]
    rw [quantizerDistortion_eq_sum_univ, quantizerDistortion_eq_sum_univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [t₁, q₁, t₀]
  let voronoiPred (i : Fin M) (k : Fin K) : Prop :=
    ∀ k' : Fin K, (l i - t₁ k) ^ 2 ≤ (l i - t₁ k') ^ 2
  have hvoronoiEx : ∀ i : Fin M, ∃ k : Fin K, voronoiPred i k := by
    intro i
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin K))
      (fun k ↦ (l i - t₁ k) ^ 2) ⟨0, Finset.mem_univ _⟩
    exact ⟨k, fun k' ↦ hk k' (Finset.mem_univ _)⟩
  let q₂ : Fin M → Fin K := fun i ↦ Fin.find (voronoiPred i) (hvoronoiEx i)
  have hq₂_le : quantizerDistortion l p q₂ t₁ ≤ quantizerDistortion l p q₁ t₁ := by
    rw [quantizerDistortion_eq_sum_univ, quantizerDistortion_eq_sum_univ]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Fin.find_spec (hvoronoiEx i) (q₁ i)) (hp i)
  have hq₂Mono : Monotone q₂ := by
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij_lt
    · exact le_rfl
    · by_contra hnot
      have hkj : q₂ j < q₂ i := lt_of_not_ge hnot
      have hnot_min : ¬ voronoiPred i (q₂ j) := Fin.find_min (hvoronoiEx i) hkj
      have hlt_i : (l i - t₁ (q₂ i)) ^ 2 < (l i - t₁ (q₂ j)) ^ 2 := by
        by_contra hle_i
        have hle_i' : (l i - t₁ (q₂ j)) ^ 2 ≤ (l i - t₁ (q₂ i)) ^ 2 := le_of_not_gt hle_i
        exact hnot_min fun k' ↦ hle_i'.trans (Fin.find_spec (hvoronoiEx i) k')
      have hle_j : (l j - t₁ (q₂ j)) ^ 2 ≤ (l j - t₁ (q₂ i)) ^ 2 :=
        Fin.find_spec (hvoronoiEx j) (q₂ i)
      have hdiff_neg : 2 * (l j - l i) * (t₁ (q₂ i) - t₁ (q₂ j)) < 0 := by
        linarith
      have hdiff_nonneg : 0 ≤ 2 * (l j - l i) * (t₁ (q₂ i) - t₁ (q₂ j)) := by
        have hlpos : 0 ≤ l j - l i := sub_nonneg.mpr (hl hij_lt).le
        have htpos : 0 ≤ t₁ (q₂ i) - t₁ (q₂ j) := sub_nonneg.mpr (ht₁Mono hkj.le)
        positivity
      linarith
  let b : Fin (K + 1) → ℕ := fun k ↦ (Finset.univ.filter fun i : Fin M ↦ (q₂ i).val < k.val).card
  have hb0 : b 0 = 0 := by
    simp [b]
  have hbLast : b (Fin.last K) = M := by
    have hfilt : (Finset.univ.filter fun i : Fin M ↦ (q₂ i).val < K) = Finset.univ := by
      ext i
      simp
    change (Finset.univ.filter fun i : Fin M ↦ (q₂ i).val < K).card = M
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hbMono : Monotone b := by
    intro k₁ k₂ hkk
    refine Finset.card_le_card fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, lt_of_lt_of_le hi.2 hkk⟩
  have hq₂_val_mono : Monotone (fun i : Fin M ↦ (q₂ i).val) :=
    fun _ _ hij ↦ hq₂Mono hij
  have hq₂_bounds : ∀ i : Fin M, ∀ k : Fin K,
      b k.castSucc ≤ i.val ∧ i.val < b k.succ ↔ q₂ i = k := by
    intro i k
    have h1 : i.val < b k.succ ↔ (q₂ i).val < k.val + 1 := by
      simpa [b] using Tuple.lt_card_lt_iff_apply_lt_of_monotone hq₂_val_mono
        (j := i) (a := k.val + 1)
    have h2 : i.val < b k.castSucc ↔ (q₂ i).val < k.val := by
      simpa [b] using Tuple.lt_card_lt_iff_apply_lt_of_monotone hq₂_val_mono
        (j := i) (a := k.val)
    constructor
    · rintro ⟨hle, hlt⟩
      have hle_val : k.val ≤ (q₂ i).val :=
        Nat.le_of_not_lt (fun h ↦ absurd (h2.mpr h) (not_lt.mpr hle))
      have hlt_val : (q₂ i).val < k.val + 1 := h1.mp hlt
      exact Fin.ext (by omega)
    · intro heq
      refine ⟨?_, h1.mpr (by rw [heq]; omega)⟩
      by_contra hlt
      have hlt' : i.val < b k.castSucc := lt_of_not_ge hlt
      have hlt'' := h2.mp hlt'
      rw [heq] at hlt''
      omega
  obtain ⟨a, haContig, hrefine⟩ :=
    exists_contiguous_refinement (NeZero.one_le) hKM hb0 hbLast hbMono
  let t₂ : Fin K → ℝ := fun k ↦
    let hk_lt : a k.castSucc < M :=
      (haContig.2.2 ((Fin.castSucc_lt_succ (i := k)).trans_le (Fin.le_last k.succ))).trans_eq
        haContig.2.1
    t₁ (q₂ ⟨a k.castSucc, hk_lt⟩)
  have hassign_eq : ∀ i : Fin M, t₂ (contiguousAssign M K a i) = t₁ (q₂ i) := by
    intro i
    let k := contiguousAssign M K a i
    have hik : a k.castSucc ≤ i.val ∧ i.val < a k.succ :=
      (contiguousAssign_eq_iff haContig i k).mp rfl
    obtain ⟨k', hk'⟩ := hrefine k
    have hk_lt : a k.castSucc < M :=
      (haContig.2.2 ((Fin.castSucc_lt_succ (i := k)).trans_le (Fin.le_last k.succ))).trans_eq
        haContig.2.1
    have hi_cell : q₂ i = k' := (hq₂_bounds i k').mp (hk' i hik.1 hik.2)
    have hi₀_cell : q₂ ⟨a k.castSucc, hk_lt⟩ = k' :=
      (hq₂_bounds ⟨a k.castSucc, hk_lt⟩ k').mp
        (hk' ⟨a k.castSucc, hk_lt⟩ le_rfl (haContig.2.2 Fin.castSucc_lt_succ))
    dsimp [t₂]
    rw [hi₀_cell, hi_cell]
  have ha_le_q₂ : contiguousDistortion l p a ≤ quantizerDistortion l p q₂ t₁ := by
    rw [contiguousDistortion_eq]
    have hopt : quantizerDistortion l p (contiguousAssign M K a) (contiguousOptLevels l p a) ≤
        quantizerDistortion l p (contiguousAssign M K a) t₂ :=
      quantizerDistortion_optReconstruction_le hp (contiguousAssign M K a) t₂
    have heq_t₂ : quantizerDistortion l p (contiguousAssign M K a) t₂ =
        quantizerDistortion l p q₂ t₁ := by
      rw [quantizerDistortion_eq_sum_univ, quantizerDistortion_eq_sum_univ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hassign_eq i]
    exact hopt.trans_eq heq_t₂
  refine ⟨a, haContig, fun q t ↦ ?_⟩
  have hq_cent : distOfPart q ≤ quantizerDistortion l p q t :=
    quantizerDistortion_optReconstruction_le hp q t
  exact ha_le_q₂.trans
    (hq₂_le.trans (hsort_eq.le.trans ((hq₀min q (Finset.mem_univ _)).trans hq_cent)))

/-- **Optimal partition lemma**: when the source representative values `l` are strictly increasing
and symbol weights `p` are nonnegative (`1 ≤ K ≤ M`), there exists a strictly increasing contiguous
boundary partition `a` whose centroid-level quantizer minimizes distortion over all `K`-level
quantizers `(q, t)`. -/
theorem lemma1_exists_contiguous_optimal_quantizer {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {l p : Fin M → ℝ} (hl : StrictMono l) (hp : ∀ i, 0 ≤ p i) :
    ∃ a : Fin (K + 1) → ℕ, IsContiguousBoundaries M K a ∧
      ∀ (q : Fin M → Fin K) (t : Fin K → ℝ),
        contiguousDistortion l p a ≤ quantizerDistortion l p q t :=
  @lemma1_aux M K ⟨Nat.ne_zero_of_lt hK⟩ hKM l p hl hp

end ContiguousPartition

/-! ### Section 5: Concrete Intended-Domain Witness -/

section Witness

/-- Concrete strictly increasing 4-symbol LLR representative values `![-3, -1, 1, 5]`. -/
noncomputable def exampleLevels : Fin 4 → ℝ := ![-3, -1, 1, 5]

/-- Definitional unfolding of `exampleLevels`. -/
theorem exampleLevels_def : exampleLevels = ![-3, -1, 1, 5] := rfl

/-- Pointwise evaluation of `exampleLevels`. -/
@[simp, grind =]
theorem exampleLevels_apply (i : Fin 4) : exampleLevels i = (![-3, -1, 1, 5] : Fin 4 → ℝ) i := rfl

/-- Uniform 4-symbol probability weights `![1 / 4, 1 / 4, 1 / 4, 1 / 4]`. -/
noncomputable def exampleWeights : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]

/-- Definitional unfolding of `exampleWeights`. -/
theorem exampleWeights_def : exampleWeights = ![1 / 4, 1 / 4, 1 / 4, 1 / 4] := rfl

/-- Pointwise evaluation of `exampleWeights`. -/
@[simp, grind =]
theorem exampleWeights_apply (i : Fin 4) :
    exampleWeights i = (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) i := rfl

/-- Contiguous boundary sequence `![0, 2, 4]` partitioning `{0, 1, 2, 3}` into `{0, 1} ∪ {2, 3}`. -/
def exampleContigBoundaries : Fin 3 → ℕ := ![0, 2, 4]

/-- Definitional unfolding of `exampleContigBoundaries`. -/
theorem exampleContigBoundaries_def : exampleContigBoundaries = ![0, 2, 4] := rfl

/-- Pointwise evaluation of `exampleContigBoundaries`. -/
@[simp, grind =]
theorem exampleContigBoundaries_apply (j : Fin 3) :
    exampleContigBoundaries j = (![0, 2, 4] : Fin 3 → ℕ) j := rfl

/-- Non-contiguous quantizer assignment `![0, 1, 0, 1]` corresponding to `{0, 2} ∪ {1, 3}`. -/
def exampleNonContigAssign : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- Definitional unfolding of `exampleNonContigAssign`. -/
theorem exampleNonContigAssign_def : exampleNonContigAssign = ![0, 1, 0, 1] := rfl

/-- Pointwise evaluation of `exampleNonContigAssign`. -/
@[simp, grind =]
theorem exampleNonContigAssign_apply (i : Fin 4) :
    exampleNonContigAssign i = (![0, 1, 0, 1] : Fin 4 → Fin 2) i := rfl

/-- The representative values `exampleLevels` are strictly increasing. -/
theorem strictMono_exampleLevels : StrictMono exampleLevels := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- All weights in `exampleWeights` are nonnegative. -/
theorem exampleWeights_nonneg (i : Fin 4) : 0 ≤ exampleWeights i := by
  fin_cases i <;> norm_num [exampleWeights]

/-- The weights in `exampleWeights` form a probability distribution summing to `1`. -/
theorem sum_exampleWeights : ∑ i : Fin 4, exampleWeights i = 1 := by
  simp [Fin.sum_univ_four]
  norm_num

/-- `exampleContigBoundaries` is a valid contiguous 2-level boundary tuple for 4 symbols. -/
theorem isContiguousBoundaries_exampleContigBoundaries :
    IsContiguousBoundaries 4 2 exampleContigBoundaries := by
  refine ⟨rfl, rfl, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- Optimal centroid levels for `{0, 1} ∪ {2, 3}` on `(exampleLevels, exampleWeights)`
equal `![-2, 3]`. -/
theorem contiguousOptLevels_exampleContigBoundaries :
    contiguousOptLevels exampleLevels exampleWeights exampleContigBoundaries = ![-2, 3] := by
  have ha := isContiguousBoundaries_exampleContigBoundaries
  funext k
  fin_cases k <;> dsimp
  · have hcell : quantizerCell (contiguousAssign 4 2 exampleContigBoundaries) 0 = {0, 1} := by
      ext i
      rw [mem_quantizerCell_iff, contiguousAssign_eq_iff ha]
      fin_cases i <;> simp [exampleContigBoundaries]
    rw [contiguousOptLevels_def, hcell, optReconstruction_def]
    norm_num [exampleLevels, exampleWeights]
  · have hcell : quantizerCell (contiguousAssign 4 2 exampleContigBoundaries) 1 = {2, 3} := by
      ext i
      rw [mem_quantizerCell_iff, contiguousAssign_eq_iff ha]
      fin_cases i <;> simp [exampleContigBoundaries]
    rw [contiguousOptLevels_def, hcell, optReconstruction_def]
    norm_num [exampleLevels, exampleWeights]

/-- Exact distortion `5 / 2` achieved by `{0, 1} ∪ {2, 3}` with centroids `![-2, 3]`. -/
theorem contiguousDistortion_exampleContigBoundaries :
    contiguousDistortion exampleLevels exampleWeights exampleContigBoundaries = 5 / 2 := by
  have ha := isContiguousBoundaries_exampleContigBoundaries
  rw [contiguousDistortion_eq, contiguousOptLevels_exampleContigBoundaries,
    quantizerDistortion_eq_sum_univ, Fin.sum_univ_four]
  have h0 : contiguousAssign 4 2 exampleContigBoundaries 0 = 0 :=
    (contiguousAssign_eq_iff ha 0 0).mpr (by simp [exampleContigBoundaries])
  have h1 : contiguousAssign 4 2 exampleContigBoundaries 1 = 0 :=
    (contiguousAssign_eq_iff ha 1 0).mpr (by simp [exampleContigBoundaries])
  have h2 : contiguousAssign 4 2 exampleContigBoundaries 2 = 1 :=
    (contiguousAssign_eq_iff ha 2 1).mpr (by simp [exampleContigBoundaries])
  have h3 : contiguousAssign 4 2 exampleContigBoundaries 3 = 1 :=
    (contiguousAssign_eq_iff ha 3 1).mpr (by simp [exampleContigBoundaries])
  rw [h0, h1, h2, h3]
  norm_num [exampleLevels, exampleWeights]

/-- Exact distortion `13 / 2` of the non-contiguous partition `{0, 2} ∪ {1, 3}` at its centroid
levels `![-1, 2]`. -/
theorem quantizerDistortion_exampleNonContigAssign :
    quantizerDistortion exampleLevels exampleWeights exampleNonContigAssign ![-1, 2] = 13 / 2 := by
  rw [quantizerDistortion_eq_sum_univ, Fin.sum_univ_four]
  norm_num [exampleLevels, exampleWeights, exampleNonContigAssign]

/-- The contiguous partition `{0, 1} ∪ {2, 3}` achieves strictly smaller distortion than the
non-contiguous partition `{0, 2} ∪ {1, 3}` for every choice of reconstruction levels `t`. -/
theorem exampleContig_lt_exampleNonContig (t : Fin 2 → ℝ) :
    contiguousDistortion exampleLevels exampleWeights exampleContigBoundaries <
      quantizerDistortion exampleLevels exampleWeights exampleNonContigAssign t := by
  have hopt : (fun k : Fin 2 ↦
      optReconstruction exampleLevels exampleWeights (quantizerCell exampleNonContigAssign k)) =
      ![-1, 2] := by
    funext k
    fin_cases k <;> dsimp
    · have hcell : quantizerCell exampleNonContigAssign 0 = {0, 2} := by
        ext i; fin_cases i <;> simp [exampleNonContigAssign]
      rw [hcell, optReconstruction_def]
      norm_num [exampleLevels, exampleWeights]
    · have hcell : quantizerCell exampleNonContigAssign 1 = {1, 3} := by
        ext i; fin_cases i <;> simp [exampleNonContigAssign]
      rw [hcell, optReconstruction_def]
      norm_num [exampleLevels, exampleWeights]
  have hle : quantizerDistortion exampleLevels exampleWeights exampleNonContigAssign ![-1, 2] ≤
      quantizerDistortion exampleLevels exampleWeights exampleNonContigAssign t := by
    rw [← hopt]
    exact quantizerDistortion_optReconstruction_le exampleWeights_nonneg exampleNonContigAssign t
  rw [contiguousDistortion_exampleContigBoundaries]
  rw [quantizerDistortion_exampleNonContigAssign] at hle
  linarith

end Witness

end Papers.arxiv_2011_07202
