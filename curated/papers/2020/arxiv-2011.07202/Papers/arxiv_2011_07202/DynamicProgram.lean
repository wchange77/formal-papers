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

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2011_07202.ChannelDensity
public import Papers.arxiv_2011_07202.PolarCodes
public import Papers.arxiv_2011_07202.QuantizerPartition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Minimum-Distortion Quantizer Design and Integer-LUT Decoding

Formalization of Sections IV-B3, IV-B4 (Eqs. (16)–(17), Algorithm 1, Theorem 1, and the
$M = 5, K = 3$ trellis example), and Section IV-C (unsigned-integer lookup-table quantized SC
and SCL decoding equivalence) of Zhiwei Cao, Hongfei Zhu, Yuping Zhao, and Dou Li, *Nonuniform
Quantized Decoder for Polar Codes with Minimum Distortion Quantizer* (`arXiv:2011.07202v1`),
proved under standard Lean axioms.

## Main declarations

- `intervalCell`, `partialDistortion`, `partialDistortion_nonneg`,
  `partialDistortion_singleton`, `partialDistortion_split_le`,
  `contiguousDistortion_eq_sum_partialDistortion`: contiguous interval partial distortion.
- `IsPrefixBoundaries`, `validPrefixTuples`, `minPrefixDistortion`, `bellman_optimality_eq`:
  minimum $z$-cluster prefix distortion and Bellman optimality recursion.
- `dpPartialCost`, `dpPredSet`, `dpTableValue`, `dpBackptr`, `dpBacktraceBoundaries`,
  `dpBacktraceLevels`, `theorem1_dpDesignQuantizer_optimal`: Algorithm 1 precomputation,
  forward dynamic programming table, backtracing, and global optimality theorem.
- `trellisLevels`, `trellisWeights`, `dpBacktraceBoundaries_trellis`,
  `dpBacktraceLevels_trellis`, `contiguousDistortion_trellis`: $M = 5, K = 3$ trellis witness.
- `IntegerLUTDecoder`, `lutSCDecode`, `lutSCDecode_eq_quantizedSCDecode`,
  `lutSCLPathMetricStep`, `lutSCLPathMetric`, `lutSCLPathMetric_eq_sclPathMetric`,
  `exampleLUTDecoder`, `exampleLUTDecoder_hF`, `exampleLUTDecoder_hG`,
  `exampleLUTDecoder_scDecode_4_2`: unsigned-integer LUT quantized SC/SCL decoders, exact
  equivalence with real-valued quantized decoding, and a concrete 2-level decoder instance.

## Source correspondence

Anchored to `CL.tex` (`arXiv:2011.07202v1`, lines 196–264):

- Section IV-B3, Eq. (16): `intervalCell`, `partialDistortion`, `partialDistortion_nonneg`,
  `partialDistortion_singleton`, `partialDistortion_split_le`,
  `contiguousDistortion_eq_sum_partialDistortion`.
- Section IV-B4, Eq. (17), Algorithm 1, Theorem 1, Fig. 2: `minPrefixDistortion`,
  `bellman_optimality_eq`, `dpPartialCost`, `dpTableValue`, `dpBackptr`,
  `dpBacktraceBoundaries`, `dpBacktraceLevels`, `theorem1_dpDesignQuantizer_optimal`,
  `dpBacktraceBoundaries_trellis`.
- Section IV-C: `IntegerLUTDecoder`, `lutSCDecode`, `lutSCDecode_eq_quantizedSCDecode`,
  `lutSCLPathMetric`, `lutSCLPathMetric_eq_sclPathMetric`.

## Formalization Notes

In `CL.tex` (`arXiv:2011.07202v1`), Eq. (17) and Algorithm 1 write $c(a' \to a)$ where Eq. (16)
defines $c(a' + 1 \to a)$ (0-indexed `[a', a - 1]`), line 12 omits the candidate range
$a' \in \{z - 1, \dots, a - 1\}$, and the `Ensure` line writes $a^*_K = K$ where line 15 sets
$a^*_K = M$; these routine indexing conventions are stated explicitly below.
-/

@[expose] public section

namespace Papers.arxiv_2011_07202

/-! ### Section 1: Interval Cells and Partial Distortion (Section IV-B3, Eq. (16)) -/

section PartialDistortion

/-- Contiguous 0-indexed interval cell `{i : Fin M | u ≤ i.val ∧ i.val ≤ v}`. -/
def intervalCell (M u v : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun i : Fin M ↦ u ≤ i.val ∧ i.val ≤ v

/-- Definitional unfolding of `intervalCell`. -/
theorem intervalCell_def (M u v : ℕ) :
    intervalCell M u v = Finset.univ.filter fun i : Fin M ↦ u ≤ i.val ∧ i.val ≤ v := rfl

/-- Membership characterization for `intervalCell`. -/
@[simp, grind =]
theorem mem_intervalCell_iff (M u v : ℕ) (i : Fin M) :
    i ∈ intervalCell M u v ↔ u ≤ i.val ∧ i.val ≤ v := by
  simp [intervalCell_def]

/-- A single-point interval cell `{u, ..., u}` with `u < M` equals `{⟨u, hu⟩}`. -/
theorem intervalCell_self (M u : ℕ) (hu : u < M) :
    intervalCell M u u = ({⟨u, hu⟩} : Finset (Fin M)) := by
  ext i
  simp only [mem_intervalCell_iff, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- Splitting a contiguous interval `[u, v]` at `u ≤ m ≤ v` into `[u, m] ∪ [m + 1, v]`. -/
theorem intervalCell_union_split {M u m v : ℕ} (hum : u ≤ m) (hmv : m ≤ v) :
    intervalCell M u m ∪ intervalCell M (m + 1) v = intervalCell M u v := by
  ext i
  simp only [Finset.mem_union, mem_intervalCell_iff]
  omega

/-- Left and right subintervals `[u, m]` and `[m + 1, v]` are disjoint. -/
theorem disjoint_intervalCell_split (M u m v : ℕ) :
    Disjoint (intervalCell M u m) (intervalCell M (m + 1) v) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_intervalCell_iff] at hi₁ hi₂
  omega

/-- Under contiguous boundaries `a`, the `k`-th cell equals `intervalCell M (a k.castSucc)
(a k.succ - 1)`. -/
theorem quantizerCell_contiguousAssign_eq_intervalCell {M K : ℕ} [NeZero K]
    {a : Fin (K + 1) → ℕ} (ha : IsContiguousBoundaries M K a) (k : Fin K) :
    quantizerCell (contiguousAssign M K a) k =
      intervalCell M (a k.castSucc) (a k.succ - 1) := by
  have hpos : 0 < a k.succ :=
    lt_of_le_of_lt (ha.1 ▸ ha.2.2.monotone (Fin.zero_le _)) (ha.2.2 Fin.castSucc_lt_succ)
  ext i
  rw [quantizerCell_contiguousAssign ha, Finset.mem_filter, mem_intervalCell_iff]
  simp only [Finset.mem_univ, true_and]
  omega

/-- Minimum squared-error distortion of merging 0-indexed symbols `{u, ..., v}` into a single
quantizer output level (Eq. (16) of `arXiv:2011.07202v1`). -/
noncomputable def partialDistortion {M : ℕ} (l p : Fin M → ℝ) (u v : ℕ) : ℝ :=
  cellDistortion l p (intervalCell M u v) (optReconstruction l p (intervalCell M u v))

/-- Definitional unfolding of `partialDistortion`. -/
theorem partialDistortion_def {M : ℕ} (l p : Fin M → ℝ) (u v : ℕ) :
    partialDistortion l p u v =
      cellDistortion l p (intervalCell M u v) (optReconstruction l p (intervalCell M u v)) := rfl

/-- Partial distortion is nonnegative when all symbol weights are nonnegative. -/
theorem partialDistortion_nonneg {M : ℕ} {l p : Fin M → ℝ} (hp : ∀ i, 0 ≤ p i) (u v : ℕ) :
    0 ≤ partialDistortion l p u v :=
  cellDistortion_nonneg (fun i _ ↦ hp i) _

/-- Partial distortion of a singleton interval `[u, u]` (`u < M`) is zero. -/
theorem partialDistortion_singleton {M : ℕ} (l p : Fin M → ℝ) {u : ℕ} (hu : u < M) :
    partialDistortion l p u u = 0 := by
  rw [partialDistortion_def, intervalCell_self M u hu, cellDistortion_singleton]
  by_cases hp : p ⟨u, hu⟩ = 0
  · simp [hp]
  · rw [optReconstruction_singleton l p hp, sub_self, sq, zero_mul, zero_mul]

/-- Superadditivity of partial distortion under interval splitting (`u ≤ m < v`). -/
theorem partialDistortion_split_le {M : ℕ} {l p : Fin M → ℝ} (hp : ∀ i, 0 ≤ p i)
    {u m v : ℕ} (hum : u ≤ m) (hmv : m < v) :
    partialDistortion l p u m + partialDistortion l p (m + 1) v ≤ partialDistortion l p u v := by
  set t := optReconstruction l p (intervalCell M u v)
  have hunion := intervalCell_union_split (M := M) hum hmv.le
  have hdisj := disjoint_intervalCell_split M u m v
  have hsplit : cellDistortion l p (intervalCell M u v) t =
      cellDistortion l p (intervalCell M u m) t +
        cellDistortion l p (intervalCell M (m + 1) v) t := by
    rw [← hunion, cellDistortion_def, cellDistortion_def, cellDistortion_def,
      Finset.sum_union hdisj]
  rw [partialDistortion_def (u := u) (v := v), hsplit]
  exact add_le_add
    (cellDistortion_optReconstruction_le (fun i _ ↦ hp i) t)
    (cellDistortion_optReconstruction_le (fun i _ ↦ hp i) t)

/-- Total distortion of a contiguous boundary tuple `a` decomposes as the sum of partial
distortions over its `K` cells. -/
theorem contiguousDistortion_eq_sum_partialDistortion {M K : ℕ} [NeZero K]
    (l p : Fin M → ℝ) {a : Fin (K + 1) → ℕ} (ha : IsContiguousBoundaries M K a) :
    contiguousDistortion l p a =
      ∑ k : Fin K, partialDistortion l p (a k.castSucc) (a k.succ - 1) := by
  rw [contiguousDistortion_eq, quantizerDistortion_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [contiguousOptLevels_def, quantizerCell_contiguousAssign_eq_intervalCell ha k,
    partialDistortion_def]

end PartialDistortion

/-! ### Section 2: Prefix Partitions and Bellman Optimality Equation (Eq. (17)) -/

section BellmanOptimality

/-- Strictly increasing boundary sequence `0 = b 0 < b 1 < ⋯ < b z = a` partitioning
`{0, ..., a - 1}` into `z` contiguous clusters. -/
def IsPrefixBoundaries (z a : ℕ) (b : Fin (z + 1) → ℕ) : Prop :=
  b 0 = 0 ∧ b (Fin.last z) = a ∧ StrictMono b

/-- Definitional unfolding of `IsPrefixBoundaries`. -/
theorem isPrefixBoundaries_def (z a : ℕ) (b : Fin (z + 1) → ℕ) :
    IsPrefixBoundaries z a b = (b 0 = 0 ∧ b (Fin.last z) = a ∧ StrictMono b) := rfl

/-- A prefix boundary sequence of `z` clusters ending at `a` implies `z ≤ a`. -/
theorem IsPrefixBoundaries.le_end {z a : ℕ} {b : Fin (z + 1) → ℕ}
    (hb : IsPrefixBoundaries z a b) : z ≤ a := by
  have hle : ∀ j : Fin (z + 1), j.val ≤ b j := by
    intro j
    induction j using Fin.induction with
    | zero => simp [hb.1]
    | succ j ih =>
      change j.val ≤ b j.castSucc at ih
      have hlt : b j.castSucc < b j.succ := hb.2.2 Fin.castSucc_lt_succ
      rw [Fin.val_succ]
      omega
  simpa [hb.2.1] using hle (Fin.last z)

/-- Finite set of bounded representations of valid `z`-cluster prefix boundary tuples ending at
`a`. -/
def validPrefixTuples (z a : ℕ) : Finset (Fin (z + 1) → Fin (a + 1)) :=
  Finset.univ.filter fun b ↦
    (b 0).val = 0 ∧ (b (Fin.last z)).val = a ∧ StrictMono (fun j ↦ (b j).val)

/-- `validPrefixTuples z a` is nonempty whenever `(z = 0 ∧ a = 0)` or `1 ≤ z ≤ a`. -/
theorem validPrefixTuples_nonempty {z a : ℕ} (hza : (z = 0 ∧ a = 0) ∨ (1 ≤ z ∧ z ≤ a)) :
    (validPrefixTuples z a).Nonempty := by
  rcases hza with ⟨rfl, rfl⟩ | ⟨hz1, hza⟩
  · refine ⟨fun _ ↦ 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, ?_⟩⟩
    intro i j hij
    exact absurd (Fin.ext (by omega) : i = j) (ne_of_lt hij)
  · let b : Fin (z + 1) → Fin (a + 1) :=
      fun j ↦ if j = Fin.last z then Fin.last a else ⟨j.val, by omega⟩
    refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
    · dsimp [b]
      have h0 : (0 : Fin (z + 1)) ≠ Fin.last z := by
        intro h
        have hz0 : (0 : ℕ) = z := congrArg Fin.val h
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      rfl
    · simp [b]
    · intro i j hij
      dsimp [b]
      have hi_ne : i ≠ Fin.last z := ne_of_lt (lt_of_lt_of_le hij (Fin.le_last j))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi_ne]
      split_ifs with hj
      · subst hj
        have hi_lt : i.val < z := hij
        simp only [Fin.val_last]
        omega
      · exact hij

/-- Minimum total distortion of partitioning the first `a` symbols into `z` contiguous clusters,
defaulting to `0` when no valid partition exists. -/
noncomputable def minPrefixDistortion {M : ℕ} (l p : Fin M → ℝ) (z a : ℕ) : ℝ :=
  if h : (validPrefixTuples z a).Nonempty then
    (validPrefixTuples z a).inf' h fun b ↦
      ∑ k : Fin z, partialDistortion l p (b k.castSucc).val ((b k.succ).val - 1)
  else 0

/-- Definitional unfolding of `minPrefixDistortion`. -/
theorem minPrefixDistortion_def {M : ℕ} (l p : Fin M → ℝ) (z a : ℕ) :
    minPrefixDistortion l p z a =
      if h : (validPrefixTuples z a).Nonempty then
        (validPrefixTuples z a).inf' h fun b ↦
          ∑ k : Fin z, partialDistortion l p (b k.castSucc).val ((b k.succ).val - 1)
      else 0 := rfl

/-- Base case `minPrefixDistortion l p 0 0 = 0`. -/
@[simp, grind =]
theorem minPrefixDistortion_zero_zero {M : ℕ} (l p : Fin M → ℝ) :
    minPrefixDistortion l p 0 0 = 0 := by
  have hne := validPrefixTuples_nonempty (Or.inl ⟨rfl, rfl⟩)
  rw [minPrefixDistortion_def, dite_eq_left hne]
  apply le_antisymm
  · obtain ⟨b, hb⟩ := hne
    exact (Finset.inf'_le _ hb).trans_eq (by simp)
  · apply Finset.le_inf'
    intro _ _
    simp

/-- Every valid prefix boundary tuple `b` has total partial distortion at least
`minPrefixDistortion l p z a`. -/
theorem minPrefixDistortion_le_of_isPrefixBoundaries {M z a : ℕ} (l p : Fin M → ℝ)
    {b : Fin (z + 1) → ℕ} (hb : IsPrefixBoundaries z a b) :
    minPrefixDistortion l p z a ≤
      ∑ k : Fin z, partialDistortion l p (b k.castSucc) (b k.succ - 1) := by
  let bFin : Fin (z + 1) → Fin (a + 1) := fun j ↦
    ⟨b j, Nat.lt_succ_of_le ((hb.2.2.monotone (Fin.le_last j)).trans_eq hb.2.1)⟩
  have hbFin : bFin ∈ validPrefixTuples z a :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1, hb.2.1, hb.2.2⟩
  have hne : (validPrefixTuples z a).Nonempty := ⟨bFin, hbFin⟩
  rw [minPrefixDistortion_def, dite_eq_left hne]
  exact Finset.inf'_le _ hbFin

/-- Whenever `(z = 0 ∧ a = 0)` or `1 ≤ z ≤ a`, there exists a valid prefix boundary tuple `b`
attaining `minPrefixDistortion l p z a`. -/
theorem exists_isPrefixBoundaries_eq_minPrefixDistortion {M z a : ℕ} (l p : Fin M → ℝ)
    (hza : (z = 0 ∧ a = 0) ∨ (1 ≤ z ∧ z ≤ a)) :
    ∃ b : Fin (z + 1) → ℕ, IsPrefixBoundaries z a b ∧
      (∑ k : Fin z, partialDistortion l p (b k.castSucc) (b k.succ - 1)) =
        minPrefixDistortion l p z a := by
  have hne : (validPrefixTuples z a).Nonempty := validPrefixTuples_nonempty hza
  obtain ⟨bFin, hbFin, hmin⟩ := Finset.exists_mem_eq_inf' hne
    (fun b ↦ ∑ k : Fin z, partialDistortion l p (b k.castSucc).val ((b k.succ).val - 1))
  rw [validPrefixTuples, Finset.mem_filter] at hbFin
  refine ⟨fun j ↦ (bFin j).val, ⟨hbFin.2.1, hbFin.2.2.1, hbFin.2.2.2⟩, ?_⟩
  rw [minPrefixDistortion_def, dite_eq_left hne, hmin]

/-- Candidate predecessor states `a'` for stage `z` and boundary `a` in Algorithm 1:
`{0}` when `z = 1`, and `Finset.Ico (z - 1) a` when `z ≥ 2`. -/
def dpPredSet (z a : ℕ) : Finset ℕ :=
  if z = 1 then {0} else Finset.Ico (z - 1) a

/-- Whenever `1 ≤ z ≤ a`, `dpPredSet z a` is nonempty. -/
theorem dpPredSet_nonempty {z a : ℕ} (hz : 1 ≤ z) (hza : z ≤ a) :
    (dpPredSet z a).Nonempty := by
  dsimp [dpPredSet]
  split_ifs with h1
  · exact Finset.singleton_nonempty 0
  · exact ⟨z - 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

/-- For `2 ≤ z`, `dpPredSet z a` coincides with `Finset.Ico (z - 1) a`. -/
theorem dpPredSet_eq_Ico {z a : ℕ} (hz : 2 ≤ z) :
    dpPredSet z a = Finset.Ico (z - 1) a := by
  dsimp [dpPredSet]
  exact ite_eq_right (by omega)

/-- **Bellman optimality equation** (Eq. (17) of `arXiv:2011.07202v1`): for `1 ≤ z ≤ a ≤ M`,
`minPrefixDistortion l p z a` equals the minimum over valid predecessor states `a' ∈ dpPredSet z a`
(`{0}` when `z = 1`, and `Finset.Ico (z - 1) a` when `z ≥ 2`) of
`minPrefixDistortion l p (z - 1) a' + partialDistortion l p a' (a - 1)`. -/
theorem bellman_optimality_eq {M z a : ℕ} (l p : Fin M → ℝ)
    (hz : 1 ≤ z) (hza : z ≤ a) (_haM : a ≤ M) :
    minPrefixDistortion l p z a =
      (dpPredSet z a).inf' (dpPredSet_nonempty hz hza)
        fun a' ↦ minPrefixDistortion l p (z - 1) a' + partialDistortion l p a' (a - 1) := by
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro a' ha'
    have hvalid : (z' = 0 ∧ a' = 0) ∨ (1 ≤ z' ∧ z' ≤ a') := by
      dsimp [dpPredSet] at ha'
      split_ifs at ha' with hz1
      · rw [Finset.mem_singleton] at ha'
        exact Or.inl ⟨by omega, ha'⟩
      · rw [Finset.mem_Ico] at ha'
        exact Or.inr ⟨by omega, ha'.1⟩
    have ha'_lt : a' < a := by
      dsimp [dpPredSet] at ha'
      split_ifs at ha' with hz1
      · rw [Finset.mem_singleton] at ha'
        omega
      · rw [Finset.mem_Ico] at ha'
        exact ha'.2
    obtain ⟨b', hb', hsum'⟩ := exists_isPrefixBoundaries_eq_minPrefixDistortion l p hvalid
    let b : Fin (z' + 2) → ℕ :=
      fun j ↦ if h : j.val ≤ z' then b' ⟨j.val, Nat.lt_succ_of_le h⟩ else a
    have hb : IsPrefixBoundaries (z' + 1) a b := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp [b]
        exact hb'.1
      · dsimp [b]
        rw [dite_eq_right (by simp)]
      · intro i j hij
        dsimp [b]
        split_ifs with hi hj hj
        · exact hb'.2.2 hij
        · have hle : b' ⟨i.val, Nat.lt_succ_of_le hi⟩ ≤ b' (Fin.last z') :=
            hb'.2.2.monotone (Fin.le_last _)
          rw [hb'.2.1] at hle
          exact lt_of_le_of_lt hle ha'_lt
        · omega
        · omega
    have hsplit :
        (∑ k : Fin (z' + 1), partialDistortion l p (b k.castSucc) (b k.succ - 1)) =
          minPrefixDistortion l p z' a' + partialDistortion l p a' (a - 1) := by
      rw [Fin.sum_univ_castSucc, ← hsum']
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [b]
        rw [dite_eq_left (by simp), dite_eq_left (by simp)]
        rfl
      · dsimp [b]
        rw [dite_eq_left (by simp), dite_eq_right (by simp)]
        change partialDistortion l p (b' (Fin.last z')) (a - 1) =
          partialDistortion l p a' (a - 1)
        rw [hb'.2.1]
    exact (minPrefixDistortion_le_of_isPrefixBoundaries l p hb).trans_eq hsplit
  · obtain ⟨b, hb, hsum⟩ :=
      exists_isPrefixBoundaries_eq_minPrefixDistortion l p (Or.inr ⟨by omega, hza⟩)
    let b' : Fin (z' + 1) → ℕ := fun j ↦ b j.castSucc
    let a' : ℕ := b (Fin.last z').castSucc
    have hb' : IsPrefixBoundaries z' a' b' :=
      ⟨hb.1, rfl, fun _ _ hij ↦ hb.2.2 (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
    have ha'_lt : a' < a :=
      (hb.2.2 (Fin.castSucc_lt_succ (i := Fin.last z'))).trans_eq hb.2.1
    have ha'Mem : a' ∈ dpPredSet (z' + 1) a := by
      dsimp [dpPredSet]
      split_ifs with hz1
      · have hz0 : z' = 0 := by omega
        subst hz0
        rw [Finset.mem_singleton]
        exact hb.1
      · exact Finset.mem_Ico.mpr ⟨hb'.le_end, ha'_lt⟩
    rw [← hsum, Fin.sum_univ_castSucc]
    have hlast : partialDistortion l p (b (Fin.last z').castSucc) (b (Fin.last z').succ - 1) =
        partialDistortion l p a' (a - 1) := by
      rw [Fin.succ_last, hb.2.1]
    rw [hlast]
    calc
      (∑ k : Fin z', partialDistortion l p (b' k.castSucc) (b' k.succ - 1)) +
          partialDistortion l p a' (a - 1)
        ≥ minPrefixDistortion l p z' a' + partialDistortion l p a' (a - 1) :=
          add_le_add_left (minPrefixDistortion_le_of_isPrefixBoundaries l p hb') _
      _ ≥ (dpPredSet (z' + 1) a).inf' (dpPredSet_nonempty hz hza)
            (fun x ↦ minPrefixDistortion l p z' x + partialDistortion l p x (a - 1)) :=
          Finset.inf'_le
            (fun x ↦ minPrefixDistortion l p z' x + partialDistortion l p x (a - 1)) ha'Mem

end BellmanOptimality

/-! ### Section 3: Algorithm 1 and Theorem 1 (Section IV-B4) -/

section Algorithm1

/-- Precomputed valid partial distortion `c(u + 1 → v + 1)` for `0 ≤ u ≤ v ≤ min (u + M - K)
(M - 1)` (Algorithm 1, lines 3–8). -/
noncomputable def dpPartialCost {M : ℕ} (l p : Fin M → ℝ) (K u v : ℕ) : ℝ :=
  if u ≤ v ∧ v ≤ min (u + M - K) (M - 1) then partialDistortion l p u v else 0

/-- Definitional unfolding of `dpPartialCost`. -/
theorem dpPartialCost_def {M : ℕ} (l p : Fin M → ℝ) (K u v : ℕ) :
    dpPartialCost l p K u v =
      if u ≤ v ∧ v ≤ min (u + M - K) (M - 1) then partialDistortion l p u v else 0 := rfl

/-- Forward DP state table `S_z(a)` (Algorithm 1, lines 1 and 9–14). -/
noncomputable def dpTableValue {M : ℕ} (l p : Fin M → ℝ) (K : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | z + 1, a =>
    if h : z + 1 ≤ K ∧ z + 1 ≤ a ∧ a ≤ z + 1 + M - K then
      (dpPredSet (z + 1) a).inf' (dpPredSet_nonempty (by omega) h.2.1) fun a' ↦
        dpTableValue l p K z a' + dpPartialCost l p K a' (a - 1)
    else 0

/-- Base case of `dpTableValue` at `z = 0`. -/
@[simp, grind =]
theorem dpTableValue_zero {M : ℕ} (l p : Fin M → ℝ) (K a : ℕ) :
    dpTableValue l p K 0 a = 0 := rfl

/-- Forward step of `dpTableValue` at `z + 1`. -/
theorem dpTableValue_succ {M : ℕ} (l p : Fin M → ℝ) (K z a : ℕ) :
    dpTableValue l p K (z + 1) a =
      if h : z + 1 ≤ K ∧ z + 1 ≤ a ∧ a ≤ z + 1 + M - K then
        (dpPredSet (z + 1) a).inf' (dpPredSet_nonempty (by omega) h.2.1) fun a' ↦
          dpTableValue l p K z a' + dpPartialCost l p K a' (a - 1)
      else 0 := rfl

/-- Optimal backpointer `d_z(a) = argmin_{a'} (S_{z-1}(a') + c(a' → a))` (Algorithm 1, line 13). -/
noncomputable def dpBackptr {M : ℕ} (l p : Fin M → ℝ) (K z a : ℕ) : ℕ :=
  if 1 ≤ z ∧ z ≤ K ∧ z ≤ a ∧ a ≤ z + M - K then
    let S := (dpPredSet z a).filter fun a' ↦
      dpTableValue l p K (z - 1) a' + dpPartialCost l p K a' (a - 1) = dpTableValue l p K z a
    if hS : S.Nonempty then S.min' hS else z - 1
  else 0

/-- Every valid backpointer `dpBackptr l p K z a` lies in `dpPredSet z a` and attains
`dpTableValue l p K z a`. -/
theorem dpBackptr_spec {M : ℕ} (l p : Fin M → ℝ) {K z a : ℕ}
    (hz1 : 1 ≤ z) (hzK : z ≤ K) (hza : z ≤ a) (ha : a ≤ z + M - K) :
    dpBackptr l p K z a ∈ dpPredSet z a ∧
      dpTableValue l p K (z - 1) (dpBackptr l p K z a) +
          dpPartialCost l p K (dpBackptr l p K z a) (a - 1) =
        dpTableValue l p K z a := by
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hcond : z' + 1 ≤ K ∧ z' + 1 ≤ a ∧ a ≤ z' + 1 + M - K := ⟨hzK, hza, ha⟩
  have hne : (dpPredSet (z' + 1) a).Nonempty := dpPredSet_nonempty (by omega) hza
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' hne
    (fun a' ↦ dpTableValue l p K z' a' + dpPartialCost l p K a' (a - 1))
  let S := (dpPredSet (z' + 1) a).filter fun a' ↦
    dpTableValue l p K z' a' + dpPartialCost l p K a' (a - 1) = dpTableValue l p K (z' + 1) a
  have hS : S.Nonempty := by
    refine ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, ?_⟩⟩
    rw [dpTableValue_succ, dite_eq_left hcond, hmin]
  have hmem : dpBackptr l p K (z' + 1) a ∈ S := by
    dsimp [dpBackptr]
    rw [ite_eq_left ⟨hz1, hzK, hza, ha⟩, dite_eq_left hS]
    exact Finset.min'_mem S hS
  rw [Finset.mem_filter] at hmem
  exact hmem

/-- Recursive backtracing helper computing `a^*_{K - r}` from `a^*_K = M` (Algorithm 1,
lines 15–19). -/
noncomputable def dpBacktraceAux {M : ℕ} (l p : Fin M → ℝ) (K : ℕ) : ℕ → ℕ
  | 0 => M
  | r + 1 => dpBackptr l p K (K - r) (dpBacktraceAux l p K r)

/-- Optimal contiguous partition boundaries `a^*_0 < a^*_1 < ⋯ < a^*_K` produced by Algorithm 1. -/
noncomputable def dpBacktraceBoundaries {M : ℕ} (l p : Fin M → ℝ) (K : ℕ)
    (j : Fin (K + 1)) : ℕ :=
  dpBacktraceAux l p K (K - j.val)

/-- Optimal reconstruction levels `t^*_1, ..., t^*_K` associated with `dpBacktraceBoundaries`
(Algorithm 1, lines 5 and 15–19). -/
noncomputable def dpBacktraceLevels {M : ℕ} (l p : Fin M → ℝ) (K : ℕ) (k : Fin K) : ℝ :=
  optReconstruction l p
    (intervalCell M (dpBacktraceBoundaries l p K k.castSucc)
      (dpBacktraceBoundaries l p K k.succ - 1))

/-- Forward DP values `dpTableValue l p K z a` equal `minPrefixDistortion l p z a` on all valid
trellis states (`0 ≤ z ≤ K`, `z ≤ a ≤ if z = 0 then 0 else z + M - K`). -/
theorem dpTableValue_eq_minPrefixDistortion {M K : ℕ} (l p : Fin M → ℝ) (hKM : K ≤ M) :
    ∀ {z a : ℕ}, z ≤ K → z ≤ a → a ≤ (if z = 0 then 0 else z + M - K) →
      dpTableValue l p K z a = minPrefixDistortion l p z a
  | 0, a, _, _, ha0 => by
    simp only [↓reduceIte, nonpos_iff_eq_zero] at ha0
    subst ha0
    rw [dpTableValue_zero, minPrefixDistortion_zero_zero]
  | z + 1, a, hzK, hza, ha => by
    simp only [Nat.succ_ne_zero, ↓reduceIte] at ha
    have hcond : z + 1 ≤ K ∧ z + 1 ≤ a ∧ a ≤ z + 1 + M - K := ⟨hzK, hza, ha⟩
    have haM : a ≤ M := by omega
    rw [dpTableValue_succ, dite_eq_left hcond,
      bellman_optimality_eq l p (by omega) hza haM]
    simp only [Nat.add_sub_cancel]
    refine Finset.inf'_congr (dpPredSet_nonempty (by omega) hza) rfl fun a' ha' ↦ ?_
    dsimp [dpPredSet] at ha'
    split_ifs at ha' with hz0
    · rw [Finset.mem_singleton] at ha'
      have hz_eq : z = 0 := by omega
      subst hz_eq ha'
      rw [dpTableValue_zero, minPrefixDistortion_zero_zero, dpPartialCost_def,
        ite_eq_left (by omega)]
    · rw [Finset.mem_Ico] at ha'
      have ha'_hi : a' ≤ (if z = 0 then 0 else z + M - K) := by
        rw [ite_eq_right (by omega)]
        omega
      rw [dpTableValue_eq_minPrefixDistortion l p hKM (by omega) ha'.1 ha'_hi,
        dpPartialCost_def, ite_eq_left (by omega)]

private lemma dpBacktraceAux_bounds {M K : ℕ} (l p : Fin M → ℝ) (hK : 1 ≤ K) (hKM : K ≤ M) :
    ∀ r : ℕ, r ≤ K →
      (K - r) ≤ dpBacktraceAux l p K r ∧
        dpBacktraceAux l p K r ≤ (if K - r = 0 then 0 else (K - r) + M - K)
  | 0, _ => by
    have hK0 : K ≠ 0 := by omega
    simp only [Nat.sub_zero, dpBacktraceAux, ite_eq_right hK0]
    omega
  | r + 1, hrK => by
    obtain ⟨hlo, hhi⟩ := dpBacktraceAux_bounds l p hK hKM r (by omega)
    have hzr : 1 ≤ K - r := by omega
    rw [ite_eq_right (by omega)] at hhi
    have hspec := (dpBackptr_spec l p hzr (by omega) hlo hhi).1
    dsimp [dpBacktraceAux]
    dsimp [dpPredSet] at hspec
    split_ifs at hspec with hz1
    · rw [Finset.mem_singleton] at hspec
      have hKr1 : K - (r + 1) = 0 := by omega
      simp [hKr1, hspec]
    · rw [Finset.mem_Ico] at hspec
      have hKr1 : K - (r + 1) ≠ 0 := by omega
      rw [ite_eq_right hKr1]
      omega

private lemma dpBacktraceAux_strictAnti {M K : ℕ} (l p : Fin M → ℝ) (hK : 1 ≤ K) (hKM : K ≤ M)
    {r : ℕ} (hrK : r + 1 ≤ K) :
    dpBacktraceAux l p K (r + 1) < dpBacktraceAux l p K r := by
  obtain ⟨hlo, hhi⟩ := dpBacktraceAux_bounds l p hK hKM r (by omega)
  have hzr : 1 ≤ K - r := by omega
  rw [ite_eq_right (by omega)] at hhi
  have hspec := (dpBackptr_spec l p hzr (by omega) hlo hhi).1
  dsimp [dpBacktraceAux]
  dsimp [dpPredSet] at hspec
  split_ifs at hspec with hz1
  · rw [Finset.mem_singleton] at hspec
    omega
  · rw [Finset.mem_Ico] at hspec
    exact hspec.2

/-- When `1 ≤ K ≤ M`, the backtraced boundary tuple `dpBacktraceBoundaries l p K` satisfies
`IsContiguousBoundaries M K`. -/
theorem dpBacktraceBoundaries_isContiguous {M K : ℕ} (l p : Fin M → ℝ)
    (hK : 1 ≤ K) (hKM : K ≤ M) :
    IsContiguousBoundaries M K (dpBacktraceBoundaries l p K) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := (dpBacktraceAux_bounds l p hK hKM K le_rfl).2
    simp only [Nat.sub_self, ↓reduceIte, nonpos_iff_eq_zero] at h0
    simpa [dpBacktraceBoundaries] using h0
  · simp [dpBacktraceBoundaries, dpBacktraceAux]
  · intro i j hij
    have hstep : ∀ d : ℕ, ∀ r : ℕ, r + d + 1 ≤ K →
        dpBacktraceAux l p K (r + d + 1) < dpBacktraceAux l p K r := by
      intro d
      induction d with
      | zero =>
        intro r hr
        exact dpBacktraceAux_strictAnti l p hK hKM hr
      | succ d ih =>
        intro r hr
        exact (dpBacktraceAux_strictAnti l p hK hKM hr).trans (ih r (by omega))
    have hdiff : ∃ d : ℕ, K - i.val = (K - j.val) + d + 1 := ⟨j.val - i.val - 1, by omega⟩
    obtain ⟨d, hd⟩ := hdiff
    dsimp [dpBacktraceBoundaries]
    rw [hd]
    exact hstep d (K - j.val) (by omega)

/-- The backtraced boundary tuple achieves total distortion equal to `dpTableValue l p K K M`
(and hence `minPrefixDistortion l p K M`). -/
theorem contiguousDistortion_dpBacktraceBoundaries_eq {M K : ℕ} (l p : Fin M → ℝ)
    (hK : 1 ≤ K) (hKM : K ≤ M) :
    contiguousDistortion l p (dpBacktraceBoundaries l p K) = minPrefixDistortion l p K M := by
  have : NeZero K := ⟨Nat.ne_zero_of_lt hK⟩
  have ha := dpBacktraceBoundaries_isContiguous l p hK hKM
  rw [contiguousDistortion_eq_sum_partialDistortion l p ha]
  have hstep : ∀ z : ℕ, (hz : z ≤ K) →
      (∑ k : Fin z,
        partialDistortion l p
          (dpBacktraceAux l p K (K - k.val))
          (dpBacktraceAux l p K (K - (k.val + 1)) - 1)) =
        dpTableValue l p K z (dpBacktraceAux l p K (K - z)) := by
    intro z
    induction z with
    | zero =>
      intro _
      simp
    | succ z ih =>
      intro hz
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hsub : K - z = (K - (z + 1)) + 1 := by omega
      have hrel : dpBacktraceAux l p K (K - z) =
          dpBackptr l p K (z + 1) (dpBacktraceAux l p K (K - (z + 1))) := by
        rw [hsub]
        dsimp [dpBacktraceAux]
        have hidx : K - (K - (z + 1)) = z + 1 := by omega
        rw [hidx]
      obtain ⟨hlo, hhi⟩ := dpBacktraceAux_bounds l p hK hKM (K - (z + 1)) (by omega)
      have hlo_z := (dpBacktraceAux_bounds l p hK hKM (K - z) (by omega)).1
      have hidx : K - (K - (z + 1)) = z + 1 := by omega
      rw [hidx] at hlo hhi
      rw [ite_eq_right (by omega)] at hhi
      have hzr : 1 ≤ z + 1 := by omega
      have hptr := (dpBackptr_spec l p hzr hz hlo hhi).2
      simp only [Nat.add_sub_cancel] at hptr
      have hcost : partialDistortion l p (dpBacktraceAux l p K (K - z))
          (dpBacktraceAux l p K (K - (z + 1)) - 1) =
          dpPartialCost l p K (dpBacktraceAux l p K (K - z))
            (dpBacktraceAux l p K (K - (z + 1)) - 1) := by
        rw [dpPartialCost_def, ite_eq_left]
        have hlt := dpBacktraceAux_strictAnti l p hK hKM (r := K - (z + 1)) (by omega)
        rw [← hsub] at hlt
        omega
      rw [hcost, hrel, hptr]
  have hKeq := hstep K le_rfl
  simp only [Nat.sub_self, dpBacktraceAux] at hKeq
  change (∑ k : Fin K,
      partialDistortion l p
        (dpBacktraceAux l p K (K - k.val))
        (dpBacktraceAux l p K (K - (k.val + 1)) - 1)) =
    minPrefixDistortion l p K M
  rw [hKeq, dpTableValue_eq_minPrefixDistortion l p hKM le_rfl hKM
    (by rw [ite_eq_right (by omega)]; omega)]

/-- **Theorem 1** (`arXiv:2011.07202v1`): when `1 ≤ K ≤ M`, source representative values `l` are
strictly increasing, and symbol weights `p` are nonnegative, Algorithm 1 produces valid contiguous
boundaries `a* = dpBacktraceBoundaries l p K` and centroid levels `t* = dpBacktraceLevels l p K`
that achieve global minimum squared-error distortion over all deterministic `K`-level quantizers
`(q, t)`. -/
theorem theorem1_dpDesignQuantizer_optimal {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {l p : Fin M → ℝ} (hl : StrictMono l) (hp : ∀ i, 0 ≤ p i) :
    IsContiguousBoundaries M K (dpBacktraceBoundaries l p K) ∧
      ∀ (q : Fin M → Fin K) (t : Fin K → ℝ),
        quantizerDistortion l p
            (@contiguousAssign M K ⟨Nat.ne_zero_of_lt hK⟩ (dpBacktraceBoundaries l p K))
            (dpBacktraceLevels l p K) ≤
          quantizerDistortion l p q t := by
  have : NeZero K := ⟨Nat.ne_zero_of_lt hK⟩
  have ha := dpBacktraceBoundaries_isContiguous l p hK hKM
  refine ⟨ha, fun q t ↦ ?_⟩
  have hlevels :
      dpBacktraceLevels l p K = contiguousOptLevels l p (dpBacktraceBoundaries l p K) := by
    funext k
    rw [dpBacktraceLevels, contiguousOptLevels_def,
      quantizerCell_contiguousAssign_eq_intervalCell ha k]
  rw [hlevels, ← contiguousDistortion_eq, contiguousDistortion_dpBacktraceBoundaries_eq l p hK hKM]
  obtain ⟨aOpt, haOpt, hminOpt⟩ := lemma1_exists_contiguous_optimal_quantizer hK hKM hl hp
  have haOptPref : IsPrefixBoundaries K M aOpt := haOpt
  have hleOpt : minPrefixDistortion l p K M ≤ contiguousDistortion l p aOpt := by
    rw [contiguousDistortion_eq_sum_partialDistortion l p haOpt]
    exact minPrefixDistortion_le_of_isPrefixBoundaries l p haOptPref
  exact hleOpt.trans (hminOpt q t)

end Algorithm1

/-! ### Section 4: Concrete $M = 5, K = 3$ Trellis Witness (Fig. 2, `Trellis.pdf`) -/

section TrellisWitness

/-- Concrete strictly increasing 5-symbol LLR values `![-10, -9, 0, 1, 10]` for `M = 5, K = 3`. -/
noncomputable def trellisLevels : Fin 5 → ℝ := ![-10, -9, 0, 1, 10]

/-- Uniform 5-symbol probability weights `![1 / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5]`. -/
noncomputable def trellisWeights : Fin 5 → ℝ := ![1 / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5]

/-- Trellis backtraced optimal boundaries `0 < 2 < 4 < 5` from Fig. 2 (`Trellis.pdf`). -/
def trellisExpectedBoundaries : Fin 4 → ℕ := ![0, 2, 4, 5]

/-- `trellisLevels` is strictly increasing. -/
theorem strictMono_trellisLevels : StrictMono trellisLevels := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [trellisLevels] <;> norm_num

/-- All weights in `trellisWeights` are nonnegative. -/
theorem trellisWeights_nonneg (i : Fin 5) : 0 ≤ trellisWeights i := by
  fin_cases i <;> norm_num [trellisWeights]

/-- `trellisExpectedBoundaries` satisfies `IsContiguousBoundaries 5 3`. -/
theorem isContiguousBoundaries_trellisExpectedBoundaries :
    IsContiguousBoundaries 5 3 trellisExpectedBoundaries := by
  refine ⟨rfl, rfl, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [trellisExpectedBoundaries]

private lemma partialDistortion_trellis_0_1 :
    partialDistortion trellisLevels trellisWeights 0 1 = 1 / 10 := by
  have hcell : intervalCell 5 0 1 = {0, 1} := by
    ext i; fin_cases i <;> simp
  rw [partialDistortion_def, hcell, cellDistortion_def, optReconstruction_def]
  norm_num [trellisLevels, trellisWeights]

private lemma partialDistortion_trellis_2_3 :
    partialDistortion trellisLevels trellisWeights 2 3 = 1 / 10 := by
  have hcell : intervalCell 5 2 3 = {2, 3} := by
    ext i; fin_cases i <;> simp
  rw [partialDistortion_def, hcell, cellDistortion_def, optReconstruction_def]
  norm_num [trellisLevels, trellisWeights]

private lemma partialDistortion_trellis_1_2 :
    partialDistortion trellisLevels trellisWeights 1 2 = 81 / 10 := by
  have hcell : intervalCell 5 1 2 = {1, 2} := by
    ext i; fin_cases i <;> simp
  rw [partialDistortion_def, hcell, cellDistortion_def, optReconstruction_def]
  norm_num [trellisLevels, trellisWeights]

private lemma partialDistortion_trellis_3_4 :
    partialDistortion trellisLevels trellisWeights 3 4 = 81 / 10 := by
  have hcell : intervalCell 5 3 4 = {3, 4} := by
    ext i; fin_cases i <;> simp
  rw [partialDistortion_def, hcell, cellDistortion_def, optReconstruction_def]
  norm_num [trellisLevels, trellisWeights]

/-- Total distortion of `trellisExpectedBoundaries = ![0, 2, 4, 5]` equals `1 / 5`. -/
theorem contiguousDistortion_trellisExpected :
    contiguousDistortion trellisLevels trellisWeights trellisExpectedBoundaries = 1 / 5 := by
  rw [contiguousDistortion_eq_sum_partialDistortion _ _
    isContiguousBoundaries_trellisExpectedBoundaries, Fin.sum_univ_three]
  dsimp [trellisExpectedBoundaries]
  rw [partialDistortion_trellis_0_1, partialDistortion_trellis_2_3,
    partialDistortion_singleton _ _ (by omega : 4 < 5)]
  norm_num

/-- On `(trellisLevels, trellisWeights)` (`M = 5, K = 3`), Algorithm 1 produces the exact trellis
backtracing path `![0, 2, 4, 5]` (`0 < 2 < 4 < 5`) shown in Fig. 2 (`Trellis.pdf`). -/
theorem dpBacktraceBoundaries_trellis :
    dpBacktraceBoundaries trellisLevels trellisWeights 3 = trellisExpectedBoundaries := by
  obtain ⟨ha, hopt⟩ := theorem1_dpDesignQuantizer_optimal (by omega : 1 ≤ 3) (by omega : 3 ≤ 5)
    strictMono_trellisLevels trellisWeights_nonneg
  set a := dpBacktraceBoundaries trellisLevels trellisWeights 3
  have hle : contiguousDistortion trellisLevels trellisWeights a ≤ 1 / 5 := by
    rw [contiguousDistortion_eq,
      show contiguousOptLevels trellisLevels trellisWeights a =
        dpBacktraceLevels trellisLevels trellisWeights 3 by
          funext k
          rw [dpBacktraceLevels, contiguousOptLevels_def,
            quantizerCell_contiguousAssign_eq_intervalCell ha k],
      ← contiguousDistortion_trellisExpected, contiguousDistortion_eq]
    exact hopt _ _
  have ha0 : a 0 = 0 := ha.1
  have ha3 : a 3 = 5 := ha.2.1
  have ha01 : a 0 < a 1 := ha.2.2 (by decide : (0 : Fin 4) < 1)
  have ha12 : a 1 < a 2 := ha.2.2 (by decide : (1 : Fin 4) < 2)
  have ha23 : a 2 < a 3 := ha.2.2 (by decide : (2 : Fin 4) < 3)
  have hsum := contiguousDistortion_eq_sum_partialDistortion trellisLevels trellisWeights ha
  rw [Fin.sum_univ_three] at hsum
  have hc2 : (Fin.castSucc 2 : Fin 4) = 2 := rfl
  have hs2 : (Fin.succ 2 : Fin 4) = 3 := rfl
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
    hc2, hs2] at hsum
  have hp_nonneg : ∀ u v, 0 ≤ partialDistortion trellisLevels trellisWeights u v :=
    partialDistortion_nonneg trellisWeights_nonneg
  have ha1_eq : a 1 = 2 := by
    by_contra hne1
    have hcases : a 1 = 1 ∨ a 1 = 3 := by omega
    rcases hcases with h1 | h1
    · have ha2_cases : a 2 = 2 ∨ a 2 = 3 ∨ a 2 = 4 := by omega
      rcases ha2_cases with h2 | h2 | h2
      · have hsplit := partialDistortion_split_le trellisWeights_nonneg
          (l := trellisLevels) (u := 2) (m := 2) (v := 4) (by omega) (by omega)
        rw [ha0, h1, h2, ha3] at hsum
        norm_num [partialDistortion_trellis_3_4] at hsum hsplit
        have h0 := hp_nonneg 0 0
        have h1' := hp_nonneg 1 1
        have h2' := hp_nonneg 2 2
        linarith
      · rw [ha0, h1, h2, ha3] at hsum
        norm_num [partialDistortion_trellis_1_2] at hsum
        have h0 := hp_nonneg 0 0
        have h2' := hp_nonneg 3 4
        linarith
      · have hsplit := partialDistortion_split_le trellisWeights_nonneg
          (l := trellisLevels) (u := 1) (m := 2) (v := 3) (by omega) (by omega)
        rw [ha0, h1, h2, ha3] at hsum
        norm_num [partialDistortion_trellis_1_2] at hsum hsplit
        have h0 := hp_nonneg 0 0
        have h1' := hp_nonneg 3 3
        have h2' := hp_nonneg 4 4
        linarith
    · have hsplit := partialDistortion_split_le trellisWeights_nonneg
        (l := trellisLevels) (u := 0) (m := 0) (v := 2) (by omega) (by omega)
      rw [ha0, h1, ha3] at hsum
      norm_num [partialDistortion_trellis_1_2] at hsum hsplit
      have h0 := hp_nonneg 0 0
      have h1' := hp_nonneg 3 (a 2 - 1)
      have h2' := hp_nonneg (a 2) 4
      linarith
  have ha2_eq : a 2 = 4 := by
    by_contra hne2
    have h2 : a 2 = 3 := by omega
    rw [ha0, ha1_eq, h2, ha3] at hsum
    norm_num [partialDistortion_trellis_3_4] at hsum
    have h0 := hp_nonneg 0 1
    have h1' := hp_nonneg 2 2
    linarith
  ext j
  fin_cases j <;> simp [trellisExpectedBoundaries, ha0, ha1_eq, ha2_eq, ha3]

/-- Optimal reconstruction levels for the `M = 5, K = 3` trellis example equal
`![-19 / 2, 1 / 2, 10]`. -/
theorem dpBacktraceLevels_trellis :
    dpBacktraceLevels trellisLevels trellisWeights 3 = ![-19 / 2, 1 / 2, 10] := by
  funext k
  rw [dpBacktraceLevels, dpBacktraceBoundaries_trellis]
  fin_cases k <;> dsimp [trellisExpectedBoundaries]
  · have hcell : intervalCell 5 0 1 = {0, 1} := by ext i; fin_cases i <;> simp
    rw [hcell, optReconstruction_def]; norm_num [trellisLevels, trellisWeights]
  · have hcell : intervalCell 5 2 3 = {2, 3} := by ext i; fin_cases i <;> simp
    rw [hcell, optReconstruction_def]; norm_num [trellisLevels, trellisWeights]
  · have hcell : intervalCell 5 4 4 = {4} := by ext i; fin_cases i <;> simp
    rw [hcell, optReconstruction_def]; norm_num [trellisLevels, trellisWeights]

/-- Global minimum distortion achieved by Algorithm 1 on the `M = 5, K = 3` trellis witness is
`1 / 5`. -/
theorem contiguousDistortion_trellis :
    contiguousDistortion trellisLevels trellisWeights
      (dpBacktraceBoundaries trellisLevels trellisWeights 3) = 1 / 5 := by
  rw [dpBacktraceBoundaries_trellis, contiguousDistortion_trellisExpected]

end TrellisWitness

/-! ### Section 5: Integer-LUT Quantized SC and SCL Decoding (Section IV-C) -/

section IntegerLUTDecoding

/-- Hardware lookup-table decoder operating entirely on `K`-level unsigned integer indices
`Fin K` during internal message passing and fetching `leafLevels` at leaf nodes
(Section IV-C of `arXiv:2011.07202v1`). -/
structure IntegerLUTDecoder (K : ℕ) [NeZero K] where
  /-- Channel LLR quantizer mapping received real LLRs to unsigned indices `Fin K`. -/
  qCh : ℝ → Fin K
  /-- Check-node unsigned-integer lookup table `Fin K × Fin K → Fin K`. -/
  lutF : Fin K → Fin K → Fin K
  /-- Variable-node unsigned-integer lookup table `Fin K × Fin K × ZMod 2 → Fin K`. -/
  lutG : Fin K → Fin K → ZMod 2 → Fin K
  /-- Leaf reconstruction table `Fin K → ℝ` fetched for hard decisions and PM updates. -/
  leafLevels : Fin K → ℝ

/-- Recursive successive cancellation (SC) decoder implemented over unsigned-integer indices
`Fin K`, fetching `dec.leafLevels` at leaf nodes (`n = 0`). -/
noncomputable def lutSCDecode {K : ℕ} [NeZero K] (dec : IntegerLUTDecoder K) :
    (n : ℕ) → Finset (Fin (2 ^ n)) → (Fin (2 ^ n) → ZMod 2) → (Fin (2 ^ n) → Fin K) →
      (Fin (2 ^ n) → ZMod 2)
  | 0, infoSet, frozenVal, msg =>
    fun i ↦ scHardDecision (decide (i ∉ infoSet)) (frozenVal i) (dec.leafLevels (msg i))
  | n + 1, infoSet, frozenVal, msg =>
    let leftInfo : Finset (Fin (2 ^ n)) := Finset.univ.filter fun i ↦ leftHalfIdx n i ∈ infoSet
    let rightInfo : Finset (Fin (2 ^ n)) := Finset.univ.filter fun i ↦ rightHalfIdx n i ∈ infoSet
    let uHatL := lutSCDecode dec n leftInfo (fun i ↦ frozenVal (leftHalfIdx n i))
      (fun j ↦ dec.lutF (msg (leftHalfIdx n j)) (msg (rightHalfIdx n j)))
    let uHatR := lutSCDecode dec n rightInfo (fun i ↦ frozenVal (rightHalfIdx n i))
      (fun j ↦ dec.lutG (msg (leftHalfIdx n j)) (msg (rightHalfIdx n j)) (polarEncode n uHatL j))
    fun k ↦ if ((finTwoPowSuccEquiv n).symm k).1 = 0
      then uHatL ((finTwoPowSuccEquiv n).symm k).2
      else uHatR ((finTwoPowSuccEquiv n).symm k).2

/-- Base case of `lutSCDecode` at `n = 0`. -/
@[simp, grind =]
theorem lutSCDecode_zero {K : ℕ} [NeZero K] (dec : IntegerLUTDecoder K)
    (infoSet : Finset (Fin (2 ^ 0))) (frozenVal : Fin (2 ^ 0) → ZMod 2)
    (msg : Fin (2 ^ 0) → Fin K) (i : Fin (2 ^ 0)) :
    lutSCDecode dec 0 infoSet frozenVal msg i =
      scHardDecision (decide (i ∉ infoSet)) (frozenVal i) (dec.leafLevels (msg i)) := rfl

private theorem lutSCDecode_eq_quantizedSCDecode_aux {K : ℕ} [NeZero K]
    (dec : IntegerLUTDecoder K) (qF qG : ℝ → ℝ)
    (hF : ∀ a b : Fin K,
      dec.leafLevels (dec.lutF a b) = qF (polarF (dec.leafLevels a) (dec.leafLevels b)))
    (hG : ∀ (a b : Fin K) (u : ZMod 2),
      dec.leafLevels (dec.lutG a b u) = qG (polarG (dec.leafLevels a) (dec.leafLevels b) u)) :
    ∀ (n : ℕ) (infoSet : Finset (Fin (2 ^ n))) (frozenVal : Fin (2 ^ n) → ZMod 2)
      (msg : Fin (2 ^ n) → Fin K),
      lutSCDecode dec n infoSet frozenVal msg =
        quantizedSCDecode (fun _ ↦ qF) (fun _ ↦ qG) n infoSet frozenVal
          (fun j ↦ dec.leafLevels (msg j))
  | 0, _, _, _ => rfl
  | n + 1, infoSet, frozenVal, msg => by
    dsimp only [lutSCDecode, quantizedSCDecode]
    set leftInfo : Finset (Fin (2 ^ n)) := Finset.univ.filter fun i ↦ leftHalfIdx n i ∈ infoSet
    set rightInfo : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun i ↦ rightHalfIdx n i ∈ infoSet
    have hL := lutSCDecode_eq_quantizedSCDecode_aux dec qF qG hF hG n leftInfo
      (fun i ↦ frozenVal (leftHalfIdx n i))
      (fun j ↦ dec.lutF (msg (leftHalfIdx n j)) (msg (rightHalfIdx n j)))
    simp only [hF] at hL
    have hR := lutSCDecode_eq_quantizedSCDecode_aux dec qF qG hF hG n rightInfo
      (fun i ↦ frozenVal (rightHalfIdx n i))
      (fun j ↦ dec.lutG (msg (leftHalfIdx n j)) (msg (rightHalfIdx n j))
        (polarEncode n (lutSCDecode dec n leftInfo (fun i ↦ frozenVal (leftHalfIdx n i))
          (fun j ↦ dec.lutF (msg (leftHalfIdx n j)) (msg (rightHalfIdx n j)))) j))
    simp only [hG, hL] at hR
    rw [hL, hR]

/-- **Integer-LUT SC decoding equivalence** (Section IV-C of `arXiv:2011.07202v1`): when
`dec.lutF` and `dec.lutG` implement `qF ∘ polarF` and `qG ∘ polarG` on the reconstruction
table `dec.leafLevels`, unsigned-integer LUT SC decoding produces the exact same codeword bit
decisions as real-valued `quantizedSCDecode`. -/
theorem lutSCDecode_eq_quantizedSCDecode {K : ℕ} [NeZero K] (dec : IntegerLUTDecoder K)
    (qF qG : ℝ → ℝ)
    (hF : ∀ a b : Fin K,
      dec.leafLevels (dec.lutF a b) = qF (polarF (dec.leafLevels a) (dec.leafLevels b)))
    (hG : ∀ (a b : Fin K) (u : ZMod 2),
      dec.leafLevels (dec.lutG a b u) = qG (polarG (dec.leafLevels a) (dec.leafLevels b) u))
    (n : ℕ) (infoSet : Finset (Fin (2 ^ n))) (frozenVal : Fin (2 ^ n) → ZMod 2)
    (y : Fin (2 ^ n) → ℝ) :
    lutSCDecode dec n infoSet frozenVal (fun j ↦ dec.qCh (y j)) =
      quantizedSCDecode (fun _ ↦ qF) (fun _ ↦ qG) n infoSet frozenVal
        (fun j ↦ dec.leafLevels (dec.qCh (y j))) :=
  lutSCDecode_eq_quantizedSCDecode_aux dec qF qG hF hG n infoSet frozenVal
    (fun j ↦ dec.qCh (y j))

/-- One-step SCL path metric update using the fetched reconstruction level `dec.leafLevels idx`
(Section IV-C of `arXiv:2011.07202v1`). -/
noncomputable def lutSCLPathMetricStep {K : ℕ} [NeZero K] (dec : IntegerLUTDecoder K)
    (pm : ℝ) (idx : Fin K) (uHat : ZMod 2) : ℝ :=
  sclPathMetricStep pm (dec.leafLevels idx) uHat

/-- Cumulative SCL path metric along a sequence of `m` unsigned-integer leaf indices. -/
noncomputable def lutSCLPathMetric {K : ℕ} [NeZero K] (dec : IntegerLUTDecoder K) :
    {m : ℕ} → (Fin m → Fin K) → (Fin m → ZMod 2) → ℝ
  | 0, _, _ => 0
  | _ + 1, leafIdx, uHat =>
    lutSCLPathMetricStep dec
      (lutSCLPathMetric dec (fun i ↦ leafIdx i.castSucc) (fun i ↦ uHat i.castSucc))
      (leafIdx (Fin.last _)) (uHat (Fin.last _))

/-- Base case of `lutSCLPathMetric` at length `0`. -/
@[simp, grind =]
theorem lutSCLPathMetric_zero {K : ℕ} [NeZero K] (dec : IntegerLUTDecoder K)
    (leafIdx : Fin 0 → Fin K) (uHat : Fin 0 → ZMod 2) :
    lutSCLPathMetric dec leafIdx uHat = 0 := rfl

/-- Recursive step of `lutSCLPathMetric`. -/
@[simp, grind =]
theorem lutSCLPathMetric_succ {K : ℕ} [NeZero K] (dec : IntegerLUTDecoder K)
    {m : ℕ} (leafIdx : Fin (m + 1) → Fin K) (uHat : Fin (m + 1) → ZMod 2) :
    lutSCLPathMetric dec leafIdx uHat =
      lutSCLPathMetricStep dec
        (lutSCLPathMetric dec (fun i ↦ leafIdx i.castSucc) (fun i ↦ uHat i.castSucc))
        (leafIdx (Fin.last m)) (uHat (Fin.last m)) := rfl

/-- **Integer-LUT SCL path metric equivalence** (Section IV-C of `arXiv:2011.07202v1`):
computing the SCL path metric from unsigned-integer leaf indices and fetched reconstruction
levels `dec.leafLevels` agrees identically with `sclPathMetric` on the reconstructed LLRs. -/
theorem lutSCLPathMetric_eq_sclPathMetric {K : ℕ} [NeZero K] (dec : IntegerLUTDecoder K) :
    ∀ {m : ℕ} (leafIdx : Fin m → Fin K) (uHat : Fin m → ZMod 2),
      lutSCLPathMetric dec leafIdx uHat =
        sclPathMetric (fun i ↦ dec.leafLevels (leafIdx i)) uHat
  | 0, _, _ => rfl
  | m + 1, leafIdx, uHat => by
    rw [lutSCLPathMetric_succ, lutSCLPathMetricStep,
      lutSCLPathMetric_eq_sclPathMetric dec (fun i ↦ leafIdx i.castSucc) (fun i ↦ uHat i.castSucc),
      sclPathMetric_succ]

/-- Concrete 2-level unsigned-integer LUT decoder with symmetric reconstruction levels `![-1, 1]`
and 1-bit sign quantization. -/
noncomputable def exampleLUTDecoder : IntegerLUTDecoder 2 where
  qCh r := if r < 0 then 0 else 1
  lutF a b := if a = b then 1 else 0
  lutG a b u := if u = 0 then (if a = 0 ∧ b = 0 then 0 else 1)
    else (if a = 1 ∧ b = 0 then 0 else 1)
  leafLevels := ![-1, 1]

/-- `exampleLUTDecoder.lutF` implements 1-bit sign quantization of `polarF` on `![-1, 1]`. -/
theorem exampleLUTDecoder_hF (a b : Fin 2) :
    exampleLUTDecoder.leafLevels (exampleLUTDecoder.lutF a b) =
      (fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else 1)
        (polarF (exampleLUTDecoder.leafLevels a) (exampleLUTDecoder.leafLevels b)) := by
  fin_cases a <;> fin_cases b <;>
    simp only [exampleLUTDecoder, polarF_apply] <;>
    norm_num [Real.sign_of_neg, Real.sign_of_pos]

/-- `exampleLUTDecoder.lutG` implements 1-bit sign quantization of `polarG` on `![-1, 1]`. -/
theorem exampleLUTDecoder_hG (a b : Fin 2) (u : ZMod 2) :
    exampleLUTDecoder.leafLevels (exampleLUTDecoder.lutG a b u) =
      (fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else 1)
        (polarG (exampleLUTDecoder.leafLevels a) (exampleLUTDecoder.leafLevels b) u) := by
  have hu : u = 0 ∨ u = 1 := by
    fin_cases u <;> (dsimp only; first | exact Or.inl rfl | exact Or.inr rfl)
  rcases hu with rfl | rfl <;> fin_cases a <;> fin_cases b <;>
    simp only [exampleLUTDecoder, polarG_apply] <;>
    norm_num

/-- Concrete `P(4, 2)` equivalence between `lutSCDecode exampleLUTDecoder` and
`quantizedSCDecode` on received channel LLRs `![2, 2, -2, -2]`. -/
theorem exampleLUTDecoder_scDecode_4_2 :
    lutSCDecode exampleLUTDecoder 2 ({1, 3} : Finset (Fin 4)) 0
        (fun j ↦ exampleLUTDecoder.qCh ((![2, 2, -2, -2] : Fin 4 → ℝ) j)) =
      quantizedSCDecode (fun _ r ↦ if r < 0 then (-1 : ℝ) else 1)
        (fun _ r ↦ if r < 0 then (-1 : ℝ) else 1) 2 ({1, 3} : Finset (Fin 4)) 0
        (fun j ↦ exampleLUTDecoder.leafLevels
          (exampleLUTDecoder.qCh ((![2, 2, -2, -2] : Fin 4 → ℝ) j))) :=
  lutSCDecode_eq_quantizedSCDecode exampleLUTDecoder
    (fun r ↦ if r < 0 then (-1 : ℝ) else 1)
    (fun r ↦ if r < 0 then (-1 : ℝ) else 1)
    exampleLUTDecoder_hF exampleLUTDecoder_hG 2 ({1, 3} : Finset (Fin 4)) 0 ![2, 2, -2, -2]

end IntegerLUTDecoding

end Papers.arxiv_2011_07202
