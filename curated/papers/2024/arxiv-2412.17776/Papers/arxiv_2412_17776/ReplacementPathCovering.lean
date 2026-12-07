module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Martin Schirneck, "Efficient Fault-Tolerant Search by Fast Indexing of
   Subnetworks", arXiv:2412.17776, https://arxiv.org/abs/2412.17776. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.ShortestPaths.Walk
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_17776.SamplingTree

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacement Path Coverings (`arXiv:2412.17776`, Section 2 & Theorem 1)

This module formalizes the weighted network model on `Matrix V V (MinTropical (WithTop ℝ))`,
the parameter optimization for sampling trees (`h`, `p`, `α`, `K`), Lemma 3
(`lem:correctness`), Lemma 4 (`lem:tree-property_node_failure`), and Theorem 1
(`thm:stand-alone-trees`) from Bilò, Choudhary, Cohen, Friedrich, and Schirneck
(`arXiv:2412.17776`).

## Main definitions

* `Papers.arxiv_2412_17776.walkVertices`, `walkEdges`, `walkElements`: vertex, edge, and
  mixed element supports of a walk in a weighted directed network.
* `Papers.arxiv_2412_17776.deleteEdges`, `deleteNodes`, `deleteMixed`: subnetworks obtained
  by removing failing links, nodes, or mixed failure sets `F ⊆ V ∪ E`.
* `Papers.arxiv_2412_17776.IsLHopShortestPath`: `L`-hop shortest `s`-`t` path in `G - F`.
* `Papers.arxiv_2412_17776.rpcHeight`, `rpcProb`, `rpcAlpha`, `rpcNumTrees`: optimized
  sampling tree parameters (`h = ⌈√(f ln L)⌉`, `p = L ^ (-1 / h)`, `α = max 2 ⌈L ^ (f / h)⌉`,
  `K = ⌈c (e / (e - 1)) ^ h f ln n⌉`).
* `Papers.arxiv_2412_17776.rpcTotalSubnetworks`, `rpcQueryTimeBound`: total stored
  subnetworks and worst-case query time of Algorithm 1.

## Main results

* `Papers.arxiv_2412_17776.lem_tree_property_node_failure`: Lemma 4
  (`lem:tree-property_node_failure`).
* `Papers.arxiv_2412_17776.lem_correctness`, `lem_correctness_nodes`,
  `lem_correctness_mixed`: Lemma 3 (`lem:correctness`) for edge failures, node failures, and
  combined node/edge failures `F ⊆ V ∪ E`.
* `Papers.arxiv_2412_17776.thm_stand_alone_trees`: Theorem 1 (`thm:stand-alone-trees`)
  under `f = o(log L)`.
-/

public section

namespace Papers.arxiv_2412_17776

open scoped ENNReal unitInterval Asymptotics
open Cslib.Algorithms.ShortestPaths Cslib.Probability.PMF Filter

/-! ### Elementary analytic and combinatorial inequalities -/

/-- `(1 - 1 / m) ^ m` is monotone increasing for `m ≥ 1`. -/
theorem one_sub_inv_pow_mono {m : ℕ} (hm : 1 ≤ m) :
    (1 - 1 / (m : ℝ)) ^ m ≤ (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
  by_cases hm1 : m = 1
  · subst hm1
    norm_num
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have hm_pos : (0 : ℝ) < m := by linarith
    have hm1_pos : (0 : ℝ) < m - 1 := by linarith
    have hmp1_pos : (0 : ℝ) < m + 1 := by linarith
    have hsq_pos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
    have h1 : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / m := by field_simp
    have h2 : 1 - 1 / ((m + 1 : ℕ) : ℝ) = (m : ℝ) / ((m : ℝ) + 1) := by
      push_cast
      field_simp
      ring
    rw [h1, h2]
    have hbase : 0 < ((m : ℝ) - 1) / m := div_pos hm1_pos hm_pos
    rw [← one_le_div (pow_pos hbase m)]
    have hratio :
        ((m : ℝ) / (m + 1)) ^ (m + 1) / (((m : ℝ) - 1) / m) ^ m =
          ((m : ℝ) / (m + 1)) * (1 + 1 / ((m : ℝ) ^ 2 - 1)) ^ m := by
      rw [pow_succ', mul_div_assoc, ← div_pow]
      congr 1
      have hdiv : ((m : ℝ) / (m + 1)) / (((m : ℝ) - 1) / m) = 1 + 1 / ((m : ℝ) ^ 2 - 1) := by
        field_simp
        ring
      rw [hdiv]
    rw [hratio]
    have hbern : 1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2 - 1)) ≤
        (1 + 1 / ((m : ℝ) ^ 2 - 1)) ^ m :=
      one_add_mul_le_pow (by linarith [div_pos one_pos hsq_pos]) m
    have hmul : 1 ≤ ((m : ℝ) / (m + 1)) * (1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2 - 1))) := by
      have hsimpl :
          ((m : ℝ) / (m + 1)) * (1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2 - 1))) - 1 =
            1 / (((m : ℝ) + 1) * ((m : ℝ) ^ 2 - 1)) := by
        field_simp
        ring
      have hpos : (0 : ℝ) < 1 / (((m : ℝ) + 1) * ((m : ℝ) ^ 2 - 1)) :=
        div_pos one_pos (mul_pos hmp1_pos hsq_pos)
      linarith
    exact le_trans hmul (mul_le_mul_of_nonneg_left hbern (div_nonneg (by linarith) (by linarith)))

/-- For every `L ≥ 2`, `(1 - 1 / L) ^ L ≥ 1 / 4` (`main.tex:661`). -/
theorem one_sub_inv_pow_ge_quarter {L : ℕ} (hL : 2 ≤ L) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (L : ℝ)) ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    exact le_trans ih (one_sub_inv_pow_mono (by omega))

/-- For every `L ≥ 2`, `(1 - 1 / L) ^ (L + 1) ≥ 1 / 8` (`main.tex:721`). -/
theorem one_sub_inv_pow_succ_ge_eighth {L : ℕ} (hL : 2 ≤ L) :
    (1 / 8 : ℝ) ≤ (1 - 1 / (L : ℝ)) ^ (L + 1) := by
  rw [pow_succ']
  have h1 : (1 / 2 : ℝ) ≤ 1 - 1 / (L : ℝ) := by
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have : 1 / (L : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL'
    linarith
  have h2 := one_sub_inv_pow_ge_quarter hL
  nlinarith

/-- For every `L ≥ 2`, `(1 - 1 / L) ^ (2 * L + 1) ≥ 1 / 32`. -/
theorem one_sub_inv_pow_two_mul_succ_ge {L : ℕ} (hL : 2 ≤ L) :
    (1 / 32 : ℝ) ≤ (1 - 1 / (L : ℝ)) ^ (2 * L + 1) := by
  have hsplit : (1 - 1 / (L : ℝ)) ^ (2 * L + 1) =
      (1 - 1 / (L : ℝ)) ^ L * (1 - 1 / (L : ℝ)) ^ (L + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit]
  have h1 := one_sub_inv_pow_ge_quarter hL
  have h2 := one_sub_inv_pow_succ_ge_eighth hL
  nlinarith

/-- If `α * p ^ f ≥ 1` with `0 ≤ p ≤ 1`, then `1 - (1 - p ^ f) ^ α ≥ 1 - exp (-1)`
(`main.tex:663-664`). -/
theorem one_sub_pow_ge_one_sub_exp_neg_one {p : ℝ} {f α : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα : (1 : ℝ) ≤ (α : ℝ) * p ^ f) :
    1 - Real.exp (-1) ≤ 1 - (1 - p ^ f) ^ α := by
  have hpf1 : p ^ f ≤ 1 := pow_le_one₀ hp0 hp1
  have hle : (1 - p ^ f) ^ α ≤ Real.exp (-1) := Real.one_sub_pow_le_exp hpf1 hα
  linarith

/-- Elementary upper bound on the number of subsets of size at most `f`:
`#{F ⊆ U | #F ≤ f} ≤ (#U + 1) ^ f`. -/
theorem card_subsets_le_pow {U : Type*} [Fintype U] (f : ℕ) :
    (Finset.univ.filter fun F : Finset U ↦ F.card ≤ f).card ≤ (Fintype.card U + 1) ^ f := by
  rw [Finset.card_filter_card_le_eq_sum_choose]
  have hbin : (Fintype.card U + 1) ^ f =
      ∑ j ∈ Finset.range (f + 1), (f.choose j) * (Fintype.card U) ^ j := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  rw [hbin]
  apply Finset.sum_le_sum
  intro j hj
  have hjf : j ≤ f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch_pos : 1 ≤ f.choose j := Nat.choose_pos hjf
  have hch_le : (Fintype.card U).choose j ≤ (Fintype.card U) ^ j := by
    calc (Fintype.card U).choose j
        = (Fintype.card U).descFactorial j / j.factorial :=
          Nat.choose_eq_descFactorial_div_factorial _ _
      _ ≤ (Fintype.card U).descFactorial j := Nat.div_le_self _ _
      _ ≤ (Fintype.card U) ^ j := Nat.descFactorial_le_pow _ _
  calc (Fintype.card U).choose j
      = 1 * (Fintype.card U).choose j := (one_mul _).symm
    _ ≤ f.choose j * (Fintype.card U) ^ j := Nat.mul_le_mul hch_pos hch_le

/-- Finite union bound over a `Finset` of bad events for a `PMF`. -/
theorem toOuterMeasure_biUnion_toReal_le {α ι : Type*} (μ : PMF α) (s : Finset ι)
    (bad : ι → Set α) :
    (μ.toOuterMeasure (⋃ i ∈ s, bad i)).toReal ≤ ∑ i ∈ s, (μ.toOuterMeasure (bad i)).toReal := by
  have henn : μ.toOuterMeasure (⋃ i ∈ s, bad i) ≤ ∑ i ∈ s, μ.toOuterMeasure (bad i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (MeasureTheory.measure_union_le (bad a) _).trans (add_le_add_right ih _)
  have hfin : ∑ i ∈ s, μ.toOuterMeasure (bad i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ toOuterMeasure_ne_top μ (bad i)
  calc (μ.toOuterMeasure (⋃ i ∈ s, bad i)).toReal
      ≤ (∑ i ∈ s, μ.toOuterMeasure (bad i)).toReal := ENNReal.toReal_mono hfin henn
    _ = ∑ i ∈ s, (μ.toOuterMeasure (bad i)).toReal :=
        ENNReal.toReal_sum fun i _ ↦ toOuterMeasure_ne_top μ (bad i)

/-! ### Weighted directed networks, walk supports, and failure deletions -/

/-- Set of vertices visited by the walk starting at `s` and following vertex list `l`. -/
@[expose] def walkVertices {V : Type*} [DecidableEq V] (s : V) (l : List V) : Finset V :=
  (s :: l).toFinset

/-- Set of directed edges traversed by the walk starting at `s` and following `l`. -/
@[expose] def walkEdges {V : Type*} [DecidableEq V] : V → List V → Finset (V × V)
  | _, [] => ∅
  | s, v :: l => insert (s, v) (walkEdges v l)

/-- Combined set of vertices and directed edges (`V ∪ E`) used by a walk. -/
@[expose] def walkElements {V : Type*} [DecidableEq V] (s : V) (l : List V) :
    Finset (V ⊕ (V × V)) :=
  (walkVertices s l).image Sum.inl ∪ (walkEdges s l).image Sum.inr

theorem walkVertices_card_le {V : Type*} [DecidableEq V] (s : V) (l : List V) :
    (walkVertices s l).card ≤ l.length + 1 := by
  simpa [walkVertices] using List.toFinset_card_le (s :: l)

theorem walkEdges_card_le {V : Type*} [DecidableEq V] (s : V) (l : List V) :
    (walkEdges s l).card ≤ l.length := by
  induction l generalizing s with
  | nil => simp [walkEdges]
  | cons v l ih =>
    simp only [walkEdges, List.length_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih v) 1)

/-- Every vertex appearing in `s :: l` belongs to `walkElements s l` via `Sum.inl`. -/
theorem mem_walkElements_of_mem_cons {V : Type*} [DecidableEq V] {s u : V} {l : List V}
    (hu : u ∈ s :: l) :
    Sum.inl u ∈ walkElements s l := by
  simp only [walkElements, walkVertices, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
  exact Or.inl ⟨u, hu, rfl⟩

/-- The starting vertex `s` belongs to `walkElements s l` via `Sum.inl`. -/
theorem mem_walkElements_start {V : Type*} [DecidableEq V] (s : V) (l : List V) :
    Sum.inl s ∈ walkElements s l :=
  mem_walkElements_of_mem_cons List.mem_cons_self

theorem walkElements_card_le {V : Type*} [DecidableEq V] (s : V) (l : List V) :
    (walkElements s l).card ≤ 2 * l.length + 1 := by
  unfold walkElements
  have h1 := Finset.card_union_le ((walkVertices s l).image Sum.inl)
    ((walkEdges s l).image Sum.inr)
  have h2 := Finset.card_image_le (s := walkVertices s l) (f := (Sum.inl : V → V ⊕ (V × V)))
  have h3 := Finset.card_image_le (s := walkEdges s l) (f := (Sum.inr : V × V → V ⊕ (V × V)))
  have h4 := walkVertices_card_le s l
  have h5 := walkEdges_card_le s l
  omega

/-- Subnetwork obtained by removing edge failures `A ⊆ V × V`. -/
@[expose] def deleteEdges {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) (A : Finset (V × V)) :
    Matrix V V (MinTropical (WithTop ℝ)) :=
  fun u v ↦ if (u, v) ∈ A then 0 else W u v

/-- Subnetwork obtained by removing node failures `A ⊆ V`. -/
@[expose] def deleteNodes {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) (A : Finset V) :
    Matrix V V (MinTropical (WithTop ℝ)) :=
  fun u v ↦ if u ∈ A ∨ v ∈ A then 0 else W u v

/-- Subnetwork obtained by removing a mixed set `A ⊆ V ∪ E` of nodes and edges. -/
@[expose] def deleteMixed {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) (A : Finset (V ⊕ (V × V))) :
    Matrix V V (MinTropical (WithTop ℝ)) :=
  fun u v ↦ if Sum.inl u ∈ A ∨ Sum.inl v ∈ A ∨ Sum.inr (u, v) ∈ A then 0 else W u v

/-- Any walk in `deleteMixed W F` of finite (nonzero tropical) weight avoids every element of `F`,
provided `Sum.inl s ∉ F`. -/
theorem disjoint_walkElements_of_walkWeight_deleteMixed_ne_zero {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) (F : Finset (V ⊕ (V × V)))
    (s : V) (l : List V) (hs : Sum.inl s ∉ F)
    (hwt : walkWeight (deleteMixed W F) s l ≠ 0) :
    Disjoint (walkElements s l) F := by
  induction l generalizing s with
  | nil =>
    rw [Finset.disjoint_left]
    intro x hx
    simp only [walkElements, walkVertices, walkEdges, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.image_singleton, Finset.image_empty, Finset.union_empty,
      Finset.mem_singleton] at hx
    subst hx
    exact hs
  | cons v l ih =>
    simp only [walkWeight_cons] at hwt
    have he_ne : deleteMixed W F s v ≠ 0 := left_ne_zero_of_mul hwt
    have hrest_ne : walkWeight (deleteMixed W F) v l ≠ 0 := right_ne_zero_of_mul hwt
    have hcond : ¬ (Sum.inl s ∈ F ∨ Sum.inl v ∈ F ∨ Sum.inr (s, v) ∈ F) := by
      intro hc
      simp only [deleteMixed, hc, ↓reduceIte] at he_ne
      exact he_ne rfl
    push Not at hcond
    have hrest := ih v hcond.2.1 hrest_ne
    rw [Finset.disjoint_left]
    intro x hx
    simp only [walkElements, walkVertices, walkEdges, Finset.mem_union, Finset.mem_image,
      List.mem_toFinset, List.mem_cons, Finset.mem_insert] at hx
    rcases hx with ⟨u, rfl | hu, rfl⟩ | ⟨e, rfl | he, rfl⟩
    · exact hcond.1
    · exact Finset.disjoint_left.mp hrest (by simp [walkElements, walkVertices, hu])
    · exact hcond.2.2
    · exact Finset.disjoint_left.mp hrest (by simp [walkElements, he])

/-- Tropical weight monotonicity: raising entry weights (e.g. deleting edges) increases walk
weights. -/
theorem walkWeight_mono {V : Type*}
    {W₁ W₂ : Matrix V V (MinTropical (WithTop ℝ))} (hW : ∀ u v, W₁ u v ≤ W₂ u v)
    (s : V) (l : List V) :
    walkWeight W₁ s l ≤ walkWeight W₂ s l := by
  induction l generalizing s with
  | nil => simp
  | cons v l ih =>
    simp only [walkWeight_cons]
    exact mul_le_mul' (hW s v) (ih v)

private theorem le_zero_minTropical (x : MinTropical (WithTop ℝ)) : x ≤ 0 := by
  rw [← MinTropical.untrop_le_iff]
  exact le_top

theorem deleteEdges_mono {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) {A₁ A₂ : Finset (V × V)} (hA : A₁ ⊆ A₂)
    (u v : V) :
    deleteEdges W A₁ u v ≤ deleteEdges W A₂ u v := by
  simp only [deleteEdges]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hA h1) h2
  · exact le_zero_minTropical _
  · exact le_rfl

theorem deleteNodes_mono {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) {A₁ A₂ : Finset V} (hA : A₁ ⊆ A₂)
    (u v : V) :
    deleteNodes W A₁ u v ≤ deleteNodes W A₂ u v := by
  simp only [deleteNodes]
  split_ifs with h1 h2
  · exact le_rfl
  · rcases h1 with hu | hv
    · exact absurd (Or.inl (hA hu)) h2
    · exact absurd (Or.inr (hA hv)) h2
  · exact le_zero_minTropical _
  · exact le_rfl

theorem deleteMixed_mono {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) {A₁ A₂ : Finset (V ⊕ (V × V))} (hA : A₁ ⊆ A₂)
    (u v : V) :
    deleteMixed W A₁ u v ≤ deleteMixed W A₂ u v := by
  simp only [deleteMixed]
  split_ifs with h1 h2
  · exact le_rfl
  · rcases h1 with hu | hv | he
    · exact absurd (Or.inl (hA hu)) h2
    · exact absurd (Or.inr (Or.inl (hA hv))) h2
    · exact absurd (Or.inr (Or.inr (hA he))) h2
  · exact le_zero_minTropical _
  · exact le_rfl

/-- Deleting edges/nodes preserves the `NoNegCycle` property. -/
theorem noNegCycle_deleteMixed {V : Type*} [DecidableEq V]
    {W : Matrix V V (MinTropical (WithTop ℝ))} (hW : NoNegCycle W)
    (A : Finset (V ⊕ (V × V))) :
    NoNegCycle (deleteMixed W A) := by
  intro i l hl
  have hle : ∀ u v, W u v ≤ deleteMixed W A u v := by
    intro u v
    simp only [deleteMixed]
    split_ifs
    · exact le_zero_minTropical _
    · exact le_rfl
  exact (hW i l hl).trans (walkWeight_mono hle i l)

theorem noNegCycle_deleteEdges {V : Type*} [DecidableEq V]
    {W : Matrix V V (MinTropical (WithTop ℝ))} (hW : NoNegCycle W)
    (A : Finset (V × V)) :
    NoNegCycle (deleteEdges W A) := by
  intro i l hl
  have hle : ∀ u v, W u v ≤ deleteEdges W A u v := by
    intro u v
    simp only [deleteEdges]
    split_ifs
    · exact le_zero_minTropical _
    · exact le_rfl
  exact (hW i l hl).trans (walkWeight_mono hle i l)

/-- If a walk's edges are disjoint from `A`, its weight is unchanged in `deleteEdges W A`. -/
theorem walkWeight_deleteEdges_eq {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) (A : Finset (V × V)) (s : V) (l : List V)
    (hdisj : Disjoint (walkEdges s l) A) :
    walkWeight (deleteEdges W A) s l = walkWeight W s l := by
  induction l generalizing s with
  | nil => rfl
  | cons v l ih =>
    simp only [walkEdges, Finset.disjoint_insert_left] at hdisj
    simp only [walkWeight_cons, deleteEdges, hdisj.1, ↓reduceIte]
    rw [ih v hdisj.2]

/-- If a walk's vertices are disjoint from `A`, its weight is unchanged in `deleteNodes W A`. -/
theorem walkWeight_deleteNodes_eq {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) (A : Finset V) (s : V) (l : List V)
    (hdisj : Disjoint (walkVertices s l) A) :
    walkWeight (deleteNodes W A) s l = walkWeight W s l := by
  induction l generalizing s with
  | nil => rfl
  | cons v l ih =>
    have hs : s ∉ A := Finset.disjoint_left.mp hdisj (by simp [walkVertices])
    have hv : v ∉ A := Finset.disjoint_left.mp hdisj (by simp [walkVertices])
    have hrest : Disjoint (walkVertices v l) A := by
      rw [Finset.disjoint_left]
      intro u hu
      exact Finset.disjoint_left.mp hdisj (by
        simp only [walkVertices, List.mem_toFinset, List.mem_cons] at hu ⊢
        exact Or.inr hu)
    simp only [walkWeight_cons, deleteNodes, hs, hv, or_self, ↓reduceIte]
    rw [ih v hrest]

/-- If a walk's vertices and edges are disjoint from `A`, its weight is unchanged in
`deleteMixed W A`. -/
theorem walkWeight_deleteMixed_eq {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) (A : Finset (V ⊕ (V × V))) (s : V) (l : List V)
    (hdisj : Disjoint (walkElements s l) A) :
    walkWeight (deleteMixed W A) s l = walkWeight W s l := by
  induction l generalizing s with
  | nil => rfl
  | cons v l ih =>
    have hs : Sum.inl s ∉ A := Finset.disjoint_left.mp hdisj (by
      simp [walkElements, walkVertices])
    have hv : Sum.inl v ∉ A := Finset.disjoint_left.mp hdisj (by
      simp [walkElements, walkVertices])
    have he : Sum.inr (s, v) ∉ A := Finset.disjoint_left.mp hdisj (by
      simp [walkElements, walkEdges])
    have hrest : Disjoint (walkElements v l) A := by
      rw [Finset.disjoint_left]
      intro x hx
      apply Finset.disjoint_left.mp hdisj
      simp only [walkElements, Finset.mem_union, Finset.mem_image, walkVertices, walkEdges,
        List.mem_toFinset, List.mem_cons, Finset.mem_insert] at hx ⊢
      rcases hx with ⟨u, hu, rfl⟩ | ⟨e, he', rfl⟩
      · exact Or.inl ⟨u, Or.inr hu, rfl⟩
      · exact Or.inr ⟨e, Or.inr he', rfl⟩
    simp only [walkWeight_cons, deleteMixed, hs, hv, he, or_self, ↓reduceIte]
    rw [ih v hrest]

/-- An `L`-hop shortest `s`-`t` path in `G - F` under edge failures `F ⊆ V × V`. -/
@[expose] def IsLHopShortestEdgePath {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) (F : Finset (V × V)) (L : ℕ)
    (s t : V) (l : List V) : Prop :=
  l.getLastD s = t ∧
  l.length ≤ L ∧
  Disjoint (walkEdges s l) F ∧
  walkWeight W s l ≠ 0 ∧
  ∀ l' : List V, l'.getLastD s = t → Disjoint (walkEdges s l') F →
    walkWeight W s l ≤ walkWeight W s l'

/-- An `L`-hop shortest `s`-`t` path in `G - F` under node failures `F ⊆ V`. -/
@[expose] def IsLHopShortestNodePath {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) (F : Finset V) (L : ℕ)
    (s t : V) (l : List V) : Prop :=
  l.getLastD s = t ∧
  l.length ≤ L ∧
  Disjoint (walkVertices s l) F ∧
  walkWeight W s l ≠ 0 ∧
  ∀ l' : List V, l'.getLastD s = t → Disjoint (walkVertices s l') F →
    walkWeight W s l ≤ walkWeight W s l'

/-- An `L`-hop shortest `s`-`t` path in `G - F` under mixed failures `F ⊆ V ∪ E`. -/
@[expose] def IsLHopShortestMixedPath {V : Type*} [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) (F : Finset (V ⊕ (V × V))) (L : ℕ)
    (s t : V) (l : List V) : Prop :=
  l.getLastD s = t ∧
  l.length ≤ L ∧
  Disjoint (walkElements s l) F ∧
  walkWeight W s l ≠ 0 ∧
  ∀ l' : List V, l'.getLastD s = t → Disjoint (walkElements s l') F →
    walkWeight W s l ≤ walkWeight W s l'

/-! ### Optimized sampling tree parameters (`main.tex:637-640`) -/

/-- Tree height `h = max 1 ⌈√(f ln L)⌉` (`main.tex:639`). -/
noncomputable def rpcHeight (L f : ℕ) : ℕ :=
  max 1 ⌈Real.sqrt ((f : ℝ) * Real.log (L : ℝ))⌉₊

/-- Survival probability `p = L ^ (-1 / h)` in `[0, 1]` (`main.tex:639`), satisfying `p ^ h = 1 / L`
for `L ≥ 1`. -/
noncomputable def rpcProb (L f : ℕ) : I :=
  if hL : 1 ≤ L then
    ⟨(L : ℝ) ^ (-(1 : ℝ) / (rpcHeight L f : ℝ)), by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hpos : (0 : ℝ) < (L : ℝ) := by linarith
      have hh : (0 : ℝ) < (rpcHeight L f : ℝ) := by
        have : 1 ≤ rpcHeight L f := le_max_left 1 _
        exact_mod_cast (by omega : 0 < rpcHeight L f)
      constructor
      · exact Real.rpow_nonneg (le_of_lt hpos) _
      · exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by
          rw [neg_div]
          exact neg_nonpos.mpr (div_nonneg zero_le_one (le_of_lt hh)))⟩
  else ⟨0, by norm_num⟩

/-- Branching factor `α = max 2 ⌈L ^ (f / h)⌉` (`main.tex:639`). -/
noncomputable def rpcAlpha (L f : ℕ) : ℕ :=
  max 2 ⌈(L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ))⌉₊

/-- Number of independent sampling trees `K = ⌈c * (e / (e - 1)) ^ h * f * ln n⌉`
(`main.tex:639`). -/
noncomputable def rpcNumTrees (c : ℝ) (n L f : ℕ) : ℕ :=
  ⌈c * (Real.exp 1 / (Real.exp 1 - 1)) ^ rpcHeight L f * (f : ℝ) * Real.log (n : ℝ)⌉₊

/-- Total number of subnetworks stored across all `K` sampling trees (every node in every
tree). -/
noncomputable def rpcTotalSubnetworks (c : ℝ) (n L f : ℕ) : ℕ :=
  rpcNumTrees c n L f * SamplingTree.nodeCount (rpcAlpha L f) (rpcHeight L f)

/-- Total number of leaf subnetworks stored across all `K` sampling trees. -/
noncomputable def rpcLeafCount (c : ℝ) (n L f : ℕ) : ℕ :=
  rpcNumTrees c n L f * SamplingTree.leafCount (rpcAlpha L f) (rpcHeight L f)

/-- Every leaf is a tree node, so `rpcLeafCount ≤ rpcTotalSubnetworks`. -/
theorem rpcLeafCount_le_rpcTotalSubnetworks (c : ℝ) (n L f : ℕ) :
    rpcLeafCount c n L f ≤ rpcTotalSubnetworks c n L f :=
  Nat.mul_le_mul_left _ (SamplingTree.leafCount_le_nodeCount _ _)

/-- Worst-case query time bound `f * K * α * h` of Algorithm 1 (`main.tex:573`). -/
noncomputable def rpcQueryTimeBound (c : ℝ) (n L f : ℕ) : ℕ :=
  rpcNumTrees c n L f * rpcHeight L f * rpcAlpha L f * f

/-- Exact identity `(rpcProb L f : ℝ) ^ (rpcHeight L f) = 1 / L` for `L ≥ 1`. -/
theorem rpcProb_pow_height {L f : ℕ} (hL : 1 ≤ L) :
    ((rpcProb L f : I) : ℝ) ^ rpcHeight L f = 1 / (L : ℝ) := by
  simp only [rpcProb, hL, ↓reduceDIte]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hh_pos : (rpcHeight L f : ℝ) ≠ 0 := by
    have : 1 ≤ rpcHeight L f := le_max_left 1 _
    exact_mod_cast (by omega : rpcHeight L f ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
  have hexp : -(1 : ℝ) / (rpcHeight L f : ℝ) * (rpcHeight L f : ℝ) = -1 := by
    field_simp
  rw [hexp, Real.rpow_neg_one, one_div]

/-- Lower bound `1 ≤ α * p ^ f` for the optimized parameters (`main.tex:663`). -/
theorem one_le_rpcAlpha_mul_rpcProb_pow {L f : ℕ} (hL : 1 ≤ L) :
    (1 : ℝ) ≤ (rpcAlpha L f : ℝ) * ((rpcProb L f : I) : ℝ) ^ f := by
  simp only [rpcProb, hL, ↓reduceDIte]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hα_ge : (L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ)) ≤ (rpcAlpha L f : ℝ) := by
    calc (L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ))
        ≤ (⌈(L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (rpcAlpha L f : ℝ) := by exact_mod_cast le_max_right 2 _
  have hpow_eq :
      ((L : ℝ) ^ (-(1 : ℝ) / (rpcHeight L f : ℝ))) ^ f =
        (L : ℝ) ^ (-((f : ℝ) / (rpcHeight L f : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
    congr 1
    ring
  rw [hpow_eq]
  have hprod :
      (L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ)) *
        (L : ℝ) ^ (-((f : ℝ) / (rpcHeight L f : ℝ))) = 1 := by
    rw [← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero]
  rw [← hprod]
  exact mul_le_mul_of_nonneg_right hα_ge (Real.rpow_nonneg (le_of_lt hL_pos) _)

/-- Single-tree success probability lower bound: with `rpcHeight`, `rpcProb`, `rpcAlpha`,
`(1 - (1 - p^f)^α)^h ≥ ((e - 1) / e)^h`. -/
theorem rpc_reach_lower_bound {L f : ℕ} (hL : 1 ≤ L) :
    ((Real.exp 1 - 1) / Real.exp 1) ^ rpcHeight L f ≤
      (1 - (1 - ((rpcProb L f : I) : ℝ) ^ f) ^ rpcAlpha L f) ^ rpcHeight L f := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have heq : (Real.exp 1 - 1) / Real.exp 1 = 1 - Real.exp (-1) := by
    rw [Real.exp_neg]
    field_simp
  rw [heq]
  have hbase := one_sub_pow_ge_one_sub_exp_neg_one (rpcProb L f).2.1 (rpcProb L f).2.2
    (one_le_rpcAlpha_mul_rpcProb_pow hL)
  have hnn : 0 ≤ 1 - Real.exp (-1) := by
    rw [← heq]
    exact div_nonneg (by linarith) (le_of_lt he_pos)
  exact pow_le_pow_left₀ hnn hbase (rpcHeight L f)

/-- Core single-query miss-probability bound across `K = rpcNumTrees c n L f` trees:
if single-tree survival factor is at least `β > 0`, the failure probability is at most
`n ^ (-(c * β * f))`. -/
theorem rpc_single_miss_le_rpow {c β : ℝ} {n L f : ℕ}
    (hc : 0 ≤ c) (hβ : 0 < β) (hn : 2 ≤ n) :
    ∀ {q : ℝ},
      β * ((Real.exp 1 - 1) / Real.exp 1) ^ rpcHeight L f ≤ q →
      q ≤ 1 →
      (1 - q) ^ rpcNumTrees c n L f ≤ (n : ℝ) ^ (-(c * β * (f : ℝ))) := by
  intro q hq hq1
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hK_ge :
      c * (Real.exp 1 / (Real.exp 1 - 1)) ^ rpcHeight L f * (f : ℝ) * Real.log (n : ℝ) ≤
        (rpcNumTrees c n L f : ℝ) := Nat.le_ceil _
  have hC_inv :
      (Real.exp 1 / (Real.exp 1 - 1)) ^ rpcHeight L f *
        ((Real.exp 1 - 1) / Real.exp 1) ^ rpcHeight L f = 1 := by
    rw [← mul_pow]
    have : Real.exp 1 / (Real.exp 1 - 1) * ((Real.exp 1 - 1) / Real.exp 1) = 1 := by
      have hne : Real.exp 1 - 1 ≠ 0 := by linarith
      field_simp
    rw [this, one_pow]
  have hq_pos : 0 < q := lt_of_lt_of_le
    (mul_pos hβ (pow_pos (div_pos (by linarith) he_pos) _)) hq
  have hKq : c * β * (f : ℝ) * Real.log (n : ℝ) ≤ (rpcNumTrees c n L f : ℝ) * q := by
    calc c * β * (f : ℝ) * Real.log (n : ℝ)
        = (c * (Real.exp 1 / (Real.exp 1 - 1)) ^ rpcHeight L f * (f : ℝ) * Real.log (n : ℝ)) *
            (β * ((Real.exp 1 - 1) / Real.exp 1) ^ rpcHeight L f) := by
          have h1 :
              (c * (Real.exp 1 / (Real.exp 1 - 1)) ^ rpcHeight L f * (f : ℝ) * Real.log (n : ℝ)) *
                (β * ((Real.exp 1 - 1) / Real.exp 1) ^ rpcHeight L f) =
              c * β * (f : ℝ) * Real.log (n : ℝ) *
                ((Real.exp 1 / (Real.exp 1 - 1)) ^ rpcHeight L f *
                  ((Real.exp 1 - 1) / Real.exp 1) ^ rpcHeight L f) := by ring
          rw [h1, hC_inv, mul_one]
      _ ≤ (rpcNumTrees c n L f : ℝ) * q := by
          have h1_nn : 0 ≤ c * (Real.exp 1 / (Real.exp 1 - 1)) ^ rpcHeight L f *
              (f : ℝ) * Real.log (n : ℝ) := by
            have hC_pos : 0 < Real.exp 1 / (Real.exp 1 - 1) := div_pos he_pos (by linarith)
            positivity
          exact mul_le_mul hK_ge hq (le_of_lt (mul_pos hβ
            (pow_pos (div_pos (by linarith) he_pos) _)))
            (le_trans h1_nn hK_ge)
  have hexp := Real.one_sub_pow_le_exp hq1 hKq
  have hrpow : Real.exp (-(c * β * (f : ℝ) * Real.log (n : ℝ))) =
      (n : ℝ) ^ (-(c * β * (f : ℝ))) := by
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1
    ring
  rw [← hrpow]
  exact hexp

/-! ### Lemma 4 (`lem:tree-property_node_failure`) -/

/-- Lemma 4 (`lem:tree-property_node_failure`, `main.tex:707-713`): in the node-failure
sampling forest over vertex set `V`, for any tree `i : Fin K` and any node `addr` at depth
`r ≤ h`, each vertex `v ∈ V` lies in `A_x` with probability `p ^ r`, and for distinct
`v ≠ v'`, the events `v ∈ A_x` and `v' ∈ A_x` are independent. -/
theorem lem_tree_property_node_failure {V : Type*} [Fintype V] [DecidableEq V]
    (K α : ℕ) (p : I) (i : Fin K) {h r : ℕ} (hr : r ≤ h) (addr : Fin r → Fin α) :
    (∀ v : V,
      ((sampleForest K α p (Finset.univ : Finset V) h).toOuterMeasure
        {F | v ∈ (F i).labelAt hr addr}).toReal = (p : ℝ) ^ r) ∧
    (∀ v₁ v₂ : V, v₁ ≠ v₂ →
      (sampleForest K α p (Finset.univ : Finset V) h).toOuterMeasure
          ({F | v₁ ∈ (F i).labelAt hr addr} ∩ {F | v₂ ∈ (F i).labelAt hr addr}) =
        (sampleForest K α p (Finset.univ : Finset V) h).toOuterMeasure
            {F | v₁ ∈ (F i).labelAt hr addr} *
          (sampleForest K α p (Finset.univ : Finset V) h).toOuterMeasure
            {F | v₂ ∈ (F i).labelAt hr addr}) := by
  have hmain := lem_tree_property_forest K α p (Finset.univ : Finset V) i hr addr
  exact ⟨fun v ↦ hmain.1 v (Finset.mem_univ v), hmain.2⟩

/-! ### Lemma 3 (`lem:correctness`) for edge, node, and mixed failures -/

/-- Generic union-bound lemma for replacement-path covering: given a family of triples
`(s, t, F)` indexed by `F` with `|F| ≤ f`, if every triple with an `L`-hop shortest path has
a canonical witness path `π(s, t, F)` of element-count at most `M` surviving with factor `β`,
then with probability at least `1 - n ^ (-c')`, Algorithm 1 covers all triples simultaneously. -/
private theorem rpc_union_bound_core {V U : Type*} [Fintype V] [Fintype U] [DecidableEq U]
    {L f : ℕ} {c c' β : ℝ} (hL : 2 ≤ L)
    (hn : 2 ≤ Fintype.card V) (hc : 0 ≤ c) (hβ : 0 < β)
    (M : ℕ) (hβ_surv : β ≤ (1 - 1 / (L : ℝ)) ^ M)
    (hU_bound : (Fintype.card U + 1 : ℝ) ^ f ≤ (Fintype.card V : ℝ) ^ (3 * f))
    (hc_large : (2 : ℝ) + 3 * (f : ℝ) + c' ≤ c * β * (f : ℝ))
    (hasPath : V → V → Finset U → Prop)
    (witness : V → V → Finset U → Finset U)
    (hwit_card : ∀ s t F, F.card ≤ f → hasPath s t F → (witness s t F).card ≤ M)
    (hwit_disj : ∀ s t F, F.card ≤ f → hasPath s t F → Disjoint F (witness s t F)) :
    1 - (Fintype.card V : ℝ) ^ (-c') ≤
      ((sampleForest (rpcNumTrees c (Fintype.card V) L f) (rpcAlpha L f) (rpcProb L f)
          (Finset.univ : Finset U) (rpcHeight L f)).toOuterMeasure
        {forest | ∀ F : Finset U, F.card ≤ f → ∀ s t : V, hasPath s t F →
          ∃ A' ∈ queryForest F forest, Disjoint (witness s t F) A'}).toReal := by
  classical
  let n := Fintype.card V
  let K := rpcNumTrees c n L f
  let α := rpcAlpha L f
  let h := rpcHeight L f
  let p := rpcProb L f
  let μ := sampleForest K α p (Finset.univ : Finset U) h
  let goodEvent : Set (Fin K → SamplingTree α (Finset U) h) :=
    {forest | ∀ F : Finset U, F.card ≤ f → ∀ s t : V, hasPath s t F →
      ∃ A' ∈ queryForest F forest, Disjoint (witness s t F) A'}
  suffices hbad : (μ.toOuterMeasure goodEventᶜ).toReal ≤ (n : ℝ) ^ (-c') by
    have hadd := toOuterMeasure_toReal_add_compl μ goodEvent
    linarith
  let failures : Finset (Finset U) := Finset.univ.filter fun F : Finset U ↦ F.card ≤ f
  let triples : Finset ((V × V) × Finset U) :=
    ((Finset.univ : Finset (V × V)) ×ˢ failures).filter
      fun q ↦ hasPath q.1.1 q.1.2 q.2
  have hsub :
      goodEventᶜ ⊆ ⋃ q ∈ triples,
        {forest | ∀ A' ∈ queryForest q.2 forest, ¬ Disjoint (witness q.1.1 q.1.2 q.2) A'} := by
    intro forest hnot
    simp only [goodEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists,
      not_and] at hnot
    rcases hnot with ⟨F, hFf, s, t, hpath, hmiss⟩
    refine Set.mem_iUnion₂.mpr ⟨((s, t), F), ?_, hmiss⟩
    simp only [triples, failures, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and]
    exact ⟨hFf, hpath⟩
  have hmono :
      (μ.toOuterMeasure goodEventᶜ).toReal ≤
        ∑ q ∈ triples, (μ.toOuterMeasure
          {forest | ∀ A' ∈ queryForest q.2 forest,
            ¬ Disjoint (witness q.1.1 q.1.2 q.2) A'}).toReal :=
    (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)).trans
      (toOuterMeasure_biUnion_toReal_le μ triples _)
  have hsingle : ∀ q ∈ triples,
      (μ.toOuterMeasure
          {forest | ∀ A' ∈ queryForest q.2 forest,
            ¬ Disjoint (witness q.1.1 q.1.2 q.2) A'}).toReal ≤
        (n : ℝ) ^ (-(c * β * (f : ℝ))) := by
    intro q hq
    simp only [triples, failures, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hq
    rcases hq with ⟨hFf, hpath⟩
    have hmiss := queryForest_miss_single_le K α f h M p (Finset.subset_univ q.2)
      (Finset.subset_univ _) (hwit_disj q.1.1 q.1.2 q.2 hFf hpath) hFf
      (hwit_card q.1.1 q.1.2 q.2 hFf hpath)
    let prob1 : ℝ :=
      (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ M
    have hprob1_ge :
        β * ((Real.exp 1 - 1) / Real.exp 1) ^ h ≤ prob1 := by
      have hr := rpc_reach_lower_bound (L := L) (f := f) (by omega)
      have hph : (p : ℝ) ^ h = 1 / (L : ℝ) := rpcProb_pow_height (by omega)
      have hsurv_ge : β ≤ (1 - (p : ℝ) ^ h) ^ M := by rw [hph]; exact hβ_surv
      have hreach_nn : 0 ≤ ((Real.exp 1 - 1) / Real.exp 1) ^ h :=
        pow_nonneg (div_nonneg (by linarith [Real.one_lt_exp_iff.mpr one_pos])
          (le_of_lt (Real.exp_pos 1))) h
      calc β * ((Real.exp 1 - 1) / Real.exp 1) ^ h
          = ((Real.exp 1 - 1) / Real.exp 1) ^ h * β := mul_comm _ _
        _ ≤ (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ M :=
            mul_le_mul hr hsurv_ge (le_of_lt hβ) (le_trans hreach_nn hr)
    have hprob1_le1 : prob1 ≤ 1 := by
      have hp0 := p.2.1
      have hp1 := p.2.2
      have h1 : (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h ≤ 1 := by
        apply pow_le_one₀
        · have : (1 - (p : ℝ) ^ f) ^ α ≤ 1 :=
            pow_le_one₀ (by linarith [pow_le_one₀ hp0 hp1 (n := f)])
              (by linarith [pow_nonneg hp0 f])
          linarith
        · have : 0 ≤ (1 - (p : ℝ) ^ f) ^ α :=
            pow_nonneg (by linarith [pow_le_one₀ hp0 hp1 (n := f)]) α
          linarith
      have h2 : (1 - (p : ℝ) ^ h) ^ M ≤ 1 :=
        pow_le_one₀ (by linarith [pow_le_one₀ hp0 hp1 (n := h)])
          (by linarith [pow_nonneg hp0 h])
      have h2_nn : 0 ≤ (1 - (p : ℝ) ^ h) ^ M :=
        pow_nonneg (by linarith [pow_le_one₀ hp0 hp1 (n := h)]) M
      calc prob1 = (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ M := rfl
        _ ≤ 1 * 1 := mul_le_mul h1 h2 h2_nn zero_le_one
        _ = 1 := one_mul 1
    exact hmiss.trans (rpc_single_miss_le_rpow hc hβ hn hprob1_ge hprob1_le1)
  have hcard_triples : (triples.card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) + 3 * (f : ℝ)) := by
    have h1 : triples.card ≤ n ^ 2 * (Fintype.card U + 1) ^ f := by
      calc triples.card
          ≤ ((Finset.univ : Finset (V × V)) ×ˢ failures).card := Finset.card_filter_le _ _
        _ = (Finset.univ : Finset (V × V)).card * failures.card := Finset.card_product _ _
        _ = n ^ 2 * failures.card := by simp [n, sq]
        _ ≤ n ^ 2 * (Fintype.card U + 1) ^ f := Nat.mul_le_mul_left _ (card_subsets_le_pow f)
    have h1r : (triples.card : ℝ) ≤ (n : ℝ) ^ 2 * (Fintype.card U + 1 : ℝ) ^ f := by
      exact_mod_cast h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    calc (triples.card : ℝ)
        ≤ (n : ℝ) ^ 2 * (Fintype.card U + 1 : ℝ) ^ f := h1r
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ (3 * f) :=
          mul_le_mul_of_nonneg_left hU_bound (pow_nonneg (le_of_lt hn_pos) 2)
      _ = (n : ℝ) ^ (2 + 3 * f) := by rw [← pow_add]
      _ = (n : ℝ) ^ ((2 : ℝ) + 3 * (f : ℝ)) := by
          rw [← Real.rpow_natCast]
          congr 1
          push_cast
          ring
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsum_le :
      ∑ q ∈ triples, (μ.toOuterMeasure
          {forest | ∀ A' ∈ queryForest q.2 forest,
            ¬ Disjoint (witness q.1.1 q.1.2 q.2) A'}).toReal ≤
        (triples.card : ℝ) * (n : ℝ) ^ (-(c * β * (f : ℝ))) := by
    calc ∑ q ∈ triples, _
        ≤ ∑ _q ∈ triples, (n : ℝ) ^ (-(c * β * (f : ℝ))) :=
          Finset.sum_le_sum hsingle
      _ = (triples.card : ℝ) * (n : ℝ) ^ (-(c * β * (f : ℝ))) := by
          simp [Finset.sum_const]
  refine hmono.trans (hsum_le.trans ?_)
  calc (triples.card : ℝ) * (n : ℝ) ^ (-(c * β * (f : ℝ)))
      ≤ (n : ℝ) ^ ((2 : ℝ) + 3 * (f : ℝ)) * (n : ℝ) ^ (-(c * β * (f : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_triples (Real.rpow_nonneg (le_of_lt hn_pos) _)
    _ = (n : ℝ) ^ (((2 : ℝ) + 3 * (f : ℝ)) + -(c * β * (f : ℝ))) :=
        (Real.rpow_add hn_pos _ _).symm
    _ ≤ (n : ℝ) ^ (-c') :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)

/-- Shared wrapper turning an existential path-predicate family `(P, supp)` into a
high-probability replacement-path covering guarantee via `rpc_union_bound_core`. -/
private theorem rpc_correctness_of_witness {V U : Type*} [Fintype V]
    [Fintype U] [DecidableEq U] {L f M : ℕ} {c c' β : ℝ}
    (hL : 2 ≤ L) (hn : 2 ≤ Fintype.card V) (hc : 0 ≤ c) (hβ : 0 < β)
    (hsurv : β ≤ (1 - 1 / (L : ℝ)) ^ M)
    (hU_bound : (Fintype.card U + 1 : ℝ) ^ f ≤ (Fintype.card V : ℝ) ^ (3 * f))
    (hc_ge : 2 + 3 * (f : ℝ) + c' ≤ c * β * (f : ℝ))
    (P : V → V → Finset U → List V → Prop) (supp : V → List V → Finset U)
    (hcard : ∀ s t F l, F.card ≤ f → P s t F l → (supp s l).card ≤ M)
    (hdisj : ∀ s t F l, F.card ≤ f → P s t F l → Disjoint (supp s l) F) :
    1 - (Fintype.card V : ℝ) ^ (-c') ≤
      ((sampleForest (rpcNumTrees c (Fintype.card V) L f) (rpcAlpha L f) (rpcProb L f)
          (Finset.univ : Finset U) (rpcHeight L f)).toOuterMeasure
        {forest | ∀ F : Finset U, F.card ≤ f → ∀ s t : V,
          (∃ l, P s t F l) →
          ∃ A' ∈ queryForest F forest, ∃ l, P s t F l ∧ Disjoint (supp s l) A'}).toReal := by
  classical
  let hasPath : V → V → Finset U → Prop := fun s t F ↦ ∃ l, P s t F l
  let chosen : V → V → Finset U → List V :=
    fun s t F ↦ if h : hasPath s t F then h.choose else []
  have hchosen_spec : ∀ {s t F}, (hp : hasPath s t F) → P s t F (chosen s t F) := by
    intro s t F hp
    dsimp only [chosen]
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact hp.choose_spec
  let wit : V → V → Finset U → Finset U := fun s t F ↦ supp s (chosen s t F)
  have hcore := rpc_union_bound_core (V := V) (U := U)
    (L := L) (f := f) (c := c) (c' := c') (β := β)
    hL hn hc hβ M hsurv hU_bound hc_ge hasPath wit
    (fun s t F hFf hp ↦ hcard s t F _ hFf (hchosen_spec hp))
    (fun s t F hFf hp ↦ (hdisj s t F _ hFf (hchosen_spec hp)).symm)
  refine hcore.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
    ((sampleForest _ _ _ _ _).toOuterMeasure.mono ?_))
  intro forest hfor F hFf s t hp
  rcases hfor F hFf s t hp with ⟨A', hA', hdisj'⟩
  exact ⟨A', hA', chosen s t F, hchosen_spec hp, hdisj'⟩

/-- Lemma 3 (`lem:correctness`, `main.tex:648-654`): for edge failures `F ⊆ E` (`|F| ≤ f`),
with `c = 4 * (c' + 5)` and `n ≥ 2, L ≥ 2, f ≥ 1`, with probability at least `1 - n ^ (-c')`
simultaneously over all `F` with `|F| ≤ f` and all `s, t ∈ V` admitting an `L`-hop shortest
path in `G - F`, Algorithm 1 returns a subnetwork retaining an `L`-hop shortest `s`-`t` path. -/
theorem lem_correctness {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) {L f : ℕ} {c' : ℝ}
    (hn : 2 ≤ Fintype.card V) (hL : 2 ≤ L) (hf : 1 ≤ f) (hc' : 0 ≤ c') :
    let c := 4 * (c' + 5)
    1 - (Fintype.card V : ℝ) ^ (-c') ≤
      ((sampleForest (rpcNumTrees c (Fintype.card V) L f) (rpcAlpha L f) (rpcProb L f)
          (Finset.univ : Finset (V × V)) (rpcHeight L f)).toOuterMeasure
        {forest | ∀ F : Finset (V × V), F.card ≤ f → ∀ s t : V,
          (∃ l, IsLHopShortestEdgePath W F L s t l) →
          ∃ A' ∈ queryForest F forest, ∃ l,
            IsLHopShortestEdgePath W F L s t l ∧ Disjoint (walkEdges s l) A'}).toReal := by
  intro c
  have hU_bound : (Fintype.card (V × V) + 1 : ℝ) ^ f ≤ (Fintype.card V : ℝ) ^ (3 * f) := by
    have hn_ge2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hbase : (Fintype.card (V × V) + 1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
      simp only [Fintype.card_prod]
      push_cast
      nlinarith
    calc (Fintype.card (V × V) + 1 : ℝ) ^ f
        ≤ ((Fintype.card V : ℝ) ^ 3) ^ f := pow_le_pow_left₀ (by positivity) hbase f
      _ = (Fintype.card V : ℝ) ^ (3 * f) := by rw [← pow_mul]
  exact rpc_correctness_of_witness (V := V) (U := V × V)
    (L := L) (f := f) (M := L) (c := c) (c' := c') (β := 1 / 4)
    hL hn (by positivity) (by norm_num) (one_sub_inv_pow_ge_quarter hL) hU_bound
    (by
      have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
      dsimp only [c]
      nlinarith)
    (fun s t F l ↦ IsLHopShortestEdgePath W F L s t l) walkEdges
    (fun s _ _ l _ hspec ↦ (walkEdges_card_le s l).trans hspec.2.1)
    (fun _ _ _ _ _ hspec ↦ hspec.2.2.1)

/-- Node-failure counterpart of Lemma 3 (`main.tex:715-725`): for node failures `F ⊆ V`
(`|F| ≤ f`), using `(1 - L⁻¹)^(L + 1) ≥ 1/8` and `c = 8 * (c' + 5)`. -/
theorem lem_correctness_nodes {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) {L f : ℕ} {c' : ℝ}
    (hn : 2 ≤ Fintype.card V) (hL : 2 ≤ L) (hf : 1 ≤ f) (hc' : 0 ≤ c') :
    let c := 8 * (c' + 5)
    1 - (Fintype.card V : ℝ) ^ (-c') ≤
      ((sampleForest (rpcNumTrees c (Fintype.card V) L f) (rpcAlpha L f) (rpcProb L f)
          (Finset.univ : Finset V) (rpcHeight L f)).toOuterMeasure
        {forest | ∀ F : Finset V, F.card ≤ f → ∀ s t : V,
          (∃ l, IsLHopShortestNodePath W F L s t l) →
          ∃ A' ∈ queryForest F forest, ∃ l,
            IsLHopShortestNodePath W F L s t l ∧ Disjoint (walkVertices s l) A'}).toReal := by
  intro c
  have hU_bound : (Fintype.card V + 1 : ℝ) ^ f ≤ (Fintype.card V : ℝ) ^ (3 * f) := by
    have hn_ge2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hsq : (4 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by nlinarith
    have hbase : (Fintype.card V + 1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
      have hcube : (Fintype.card V : ℝ) ^ 3 = (Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
        ring
      nlinarith
    calc (Fintype.card V + 1 : ℝ) ^ f
        ≤ ((Fintype.card V : ℝ) ^ 3) ^ f := pow_le_pow_left₀ (by positivity) hbase f
      _ = (Fintype.card V : ℝ) ^ (3 * f) := by rw [← pow_mul]
  exact rpc_correctness_of_witness (V := V) (U := V)
    (L := L) (f := f) (M := L + 1) (c := c) (c' := c') (β := 1 / 8)
    hL hn (by positivity) (by norm_num) (one_sub_inv_pow_succ_ge_eighth hL) hU_bound
    (by
      have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
      dsimp only [c]
      nlinarith)
    (fun s t F l ↦ IsLHopShortestNodePath W F L s t l) walkVertices
    (fun s _ _ l _ hspec ↦ (walkVertices_card_le s l).trans (Nat.add_le_add_right hspec.2.1 1))
    (fun _ _ _ _ _ hspec ↦ hspec.2.2.1)

/-- Combined node-and-edge failure correctness (`F ⊆ V ∪ E`, `|F| ≤ f`, as in Theorem 1
`main.tex:338`), using `(1 - L⁻¹)^(2L + 1) ≥ 1/32` and `c = 32 * (c' + 5)`. -/
theorem lem_correctness_mixed {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V (MinTropical (WithTop ℝ))) {L f : ℕ} {c' : ℝ}
    (hn : 2 ≤ Fintype.card V) (hL : 2 ≤ L) (hf : 1 ≤ f) (hc' : 0 ≤ c') :
    let c := 32 * (c' + 5)
    1 - (Fintype.card V : ℝ) ^ (-c') ≤
      ((sampleForest (rpcNumTrees c (Fintype.card V) L f) (rpcAlpha L f) (rpcProb L f)
          (Finset.univ : Finset (V ⊕ (V × V))) (rpcHeight L f)).toOuterMeasure
        {forest | ∀ F : Finset (V ⊕ (V × V)), F.card ≤ f → ∀ s t : V,
          (∃ l, IsLHopShortestMixedPath W F L s t l) →
          ∃ A' ∈ queryForest F forest, ∃ l,
            IsLHopShortestMixedPath W F L s t l ∧ Disjoint (walkElements s l) A'}).toReal := by
  intro c
  have hU_bound :
      (Fintype.card (V ⊕ (V × V)) + 1 : ℝ) ^ f ≤ (Fintype.card V : ℝ) ^ (3 * f) := by
    have hn_ge2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hsq : (4 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by nlinarith
    have hbase : (Fintype.card (V ⊕ (V × V)) + 1 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
      simp only [Fintype.card_sum, Fintype.card_prod]
      push_cast
      have hcube : (Fintype.card V : ℝ) ^ 3 = (Fintype.card V : ℝ) ^ 2 * (Fintype.card V : ℝ) := by
        ring
      nlinarith
    calc (Fintype.card (V ⊕ (V × V)) + 1 : ℝ) ^ f
        ≤ ((Fintype.card V : ℝ) ^ 3) ^ f := pow_le_pow_left₀ (by positivity) hbase f
      _ = (Fintype.card V : ℝ) ^ (3 * f) := by rw [← pow_mul]
  exact rpc_correctness_of_witness (V := V) (U := V ⊕ (V × V))
    (L := L) (f := f) (M := 2 * L + 1) (c := c) (c' := c') (β := 1 / 32)
    hL hn (by positivity) (by norm_num) (one_sub_inv_pow_two_mul_succ_ge hL) hU_bound
    (by
      have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
      dsimp only [c]
      nlinarith)
    (fun s t F l ↦ IsLHopShortestMixedPath W F L s t l) walkElements
    (fun s _ _ l _ hspec ↦ by
      have hlen := hspec.2.1
      have hcard := walkElements_card_le s l
      omega)
    (fun _ _ _ _ _ hspec ↦ hspec.2.2.1)

/-! ### Asymptotic bounds under `f = o(log L)` and Theorem 1 (`thm:stand-alone-trees`) -/

/-- Explicit `o(1)` exponent witnessing the `L ^ o(1)` factors in Theorem 1 (`main.tex:678-689`). -/
noncomputable def rpcSubExp (L f : ℕ) : ℝ :=
  let C := Real.exp 1 / (Real.exp 1 - 1)
  (Real.log C + Real.log 2 + 1) * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
    Real.log (Real.sqrt (Real.log (L : ℝ)) + 1) / Real.log (L : ℝ)

/-- Nonnegativity of `rpcSubExp L f` whenever `L ≥ 3`. -/
theorem rpcSubExp_nonneg {L f : ℕ} (hL : 3 ≤ L) : 0 ≤ rpcSubExp L f := by
  unfold rpcSubExp
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have he3 : Real.exp 1 ≤ (L : ℝ) :=
    le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
  have hlogL : 1 ≤ Real.log (L : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (L : ℝ) := Real.log_le_log (Real.exp_pos 1) he3
  have hlogC : 0 < Real.log (Real.exp 1 / (Real.exp 1 - 1)) := by
    apply Real.log_pos
    rw [one_lt_div (by linarith [Real.one_lt_exp_iff.mpr one_pos])]
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : 0 ≤ Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) := Real.sqrt_nonneg _
  have hls : 0 ≤ Real.log (Real.sqrt (Real.log (L : ℝ)) + 1) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg (Real.log (L : ℝ))])
  have hdiv : 0 ≤ Real.log (Real.sqrt (Real.log (L : ℝ)) + 1) / Real.log (L : ℝ) :=
    div_nonneg hls (by linarith)
  nlinarith

/-- Under `L → ∞` and `f = o(log L)`, the exponent `rpcSubExp (L t) (f t)` tends to `0`. -/
theorem tendsto_rpcSubExp {L f : ℕ → ℕ}
    (hL_top : Tendsto (fun t ↦ (L t : ℝ)) atTop atTop)
    (hf_o : (fun t ↦ (f t : ℝ)) =o[atTop] (fun t ↦ Real.log (L t : ℝ))) :
    Tendsto (fun t ↦ rpcSubExp (L t) (f t)) atTop (nhds 0) := by
  have hlog_top : Tendsto (fun t ↦ Real.log (L t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hdiv0 : Tendsto (fun t ↦ (f t : ℝ) / Real.log (L t : ℝ)) atTop (nhds 0) :=
    hf_o.tendsto_div_nhds_zero
  have hsqrt0 : Tendsto (fun t ↦ Real.sqrt ((f t : ℝ) / Real.log (L t : ℝ))) atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hdiv0
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  have hterm1 :
      Tendsto (fun t ↦
        (Real.log (Real.exp 1 / (Real.exp 1 - 1)) + Real.log 2 + 1) *
          Real.sqrt ((f t : ℝ) / Real.log (L t : ℝ))) atTop (nhds 0) := by
    simpa [mul_zero] using hsqrt0.const_mul _
  -- Show log(√(log L) + 1) / log L → 0 using log(x) / x → 0 along x = log L → ∞.
  have hlog_over : Tendsto (fun x : ℝ ↦ Real.log (Real.sqrt x + 1) / x) atTop (nhds 0) := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    refine squeeze_zero' ?_ ?_ hlog_div
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      apply div_nonneg
      · exact Real.log_nonneg (by linarith [Real.sqrt_nonneg x])
      · linarith
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      apply div_le_div_of_nonneg_right _ (by linarith)
      apply Real.log_le_log (by linarith [Real.sqrt_nonneg x])
      have hsq : Real.sqrt x + 1 ≤ x := by
        have h1 : Real.sqrt x ≤ x / 2 := by
          rw [Real.sqrt_le_iff]
          constructor
          · linarith
          · nlinarith
        linarith
      exact hsq
  have hterm2 :
      Tendsto (fun t ↦ Real.log (Real.sqrt (Real.log (L t : ℝ)) + 1) / Real.log (L t : ℝ))
        atTop (nhds 0) :=
    hlog_over.comp hlog_top
  have hsum := hterm1.add hterm2
  simpa [rpcSubExp, add_zero] using hsum

/-- Pointwise bounds on `K`, total subnetworks, and query time in terms of `rpcSubExp L f`,
valid for all `n ≥ 2`, `L ≥ 3`, `f ≥ 1`, and `c > 0`. -/
theorem rpc_pointwise_bounds {c : ℝ} {n L f : ℕ}
    (hc : 0 < c) (hn : 2 ≤ n) (hL : 3 ≤ L) (hf : 1 ≤ f) :
    let C := Real.exp 1 / (Real.exp 1 - 1)
    let ε := rpcSubExp L f
    ((rpcNumTrees c n L f : ℝ) ≤ (c * C + 2) * (f : ℝ) * (L : ℝ) ^ ε * Real.log (n : ℝ)) ∧
    ((rpcTotalSubnetworks c n L f : ℝ) ≤
      4 * (c * C + 2) * (f : ℝ) * (L : ℝ) ^ ((f : ℝ) + ε) * Real.log (n : ℝ)) ∧
    ((rpcQueryTimeBound c n L f : ℝ) ≤
      2 * (c * C + 2) * (f : ℝ) ^ ((5 : ℝ) / 2) * (L : ℝ) ^ ε * Real.log (n : ℝ)) := by
  intro C ε
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hC_gt1 : 1 < C := by
    dsimp only [C]
    rw [one_lt_div (by linarith)]
    linarith
  have hC_pos : 0 < C := by linarith
  have hlogC_pos : 0 < Real.log C := Real.log_pos hC_gt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < L := by linarith
  have hlogL_ge1 : (1 : ℝ) ≤ Real.log (L : ℝ) := by
    have he3 : Real.exp 1 ≤ (L : ℝ) := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (L : ℝ) := Real.log_le_log he_pos he3
  have hlogL_pos : 0 < Real.log (L : ℝ) := by linarith
  have hlogn_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
    have h1 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hf_pos : (0 : ℝ) < f := by linarith
  -- Height bounds: √(f ln L) ≤ h ≤ √(f ln L) + 1.
  have hsqrt_pos : 0 < Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hf_pos hlogL_pos)
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith
  have hh_ge : Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) ≤ (rpcHeight L f : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hh_le : (rpcHeight L f : ℝ) ≤ Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) + 1 := by
    have hceil_ge1 : 1 ≤ ⌈Real.sqrt ((f : ℝ) * Real.log (L : ℝ))⌉₊ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hsqrt_pos).ne'
    have hmax : rpcHeight L f = ⌈Real.sqrt ((f : ℝ) * Real.log (L : ℝ))⌉₊ :=
      max_eq_right hceil_ge1
    rw [hmax]
    exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt hsqrt_pos))
  -- Identity: X ^ √(f ln L) = L ^ (ln X * √(f / ln L)).
  have hpow_convert : ∀ X : ℝ, 0 < X →
      X ^ Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) =
        (L : ℝ) ^ (Real.log X * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) := by
    intro X hX
    rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos hL_pos]
    congr 1
    have hmul : Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) * Real.log (L : ℝ) =
        Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) := by
      rw [Real.sqrt_div (le_of_lt hf_pos), div_mul_eq_mul_div, Real.sqrt_mul (le_of_lt hf_pos)]
      have hsq : Real.sqrt (Real.log (L : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hlogL_pos).ne'
      rw [div_eq_iff hsq, mul_assoc, Real.mul_self_sqrt (le_of_lt hlogL_pos)]
    calc Real.log X * Real.sqrt ((f : ℝ) * Real.log (L : ℝ))
        = Real.log X * (Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) * Real.log (L : ℝ)) := by
          rw [hmul]
      _ = Real.log (L : ℝ) * (Real.log X * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) := by ring
  -- C^h ≤ C * L ^ (log C * √(f / log L)).
  have hCh_le :
      C ^ rpcHeight L f ≤
        C * (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) := by
    rw [← Real.rpow_natCast, ← hpow_convert C hC_pos]
    calc C ^ (rpcHeight L f : ℝ)
        ≤ C ^ (Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hC_gt1) hh_le
      _ = C ^ Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) * C ^ (1 : ℝ) :=
          Real.rpow_add hC_pos _ _
      _ = C * C ^ Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) := by rw [Real.rpow_one, mul_comm]
  -- 2^h ≤ 2 * L ^ (log 2 * √(f / log L)).
  have h2h_le :
      (2 : ℝ) ^ rpcHeight L f ≤
        2 * (L : ℝ) ^ (Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) := by
    rw [← Real.rpow_natCast, ← hpow_convert 2 (by norm_num)]
    calc (2 : ℝ) ^ (rpcHeight L f : ℝ)
        ≤ (2 : ℝ) ^ (Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hh_le
      _ = (2 : ℝ) ^ Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = 2 * (2 : ℝ) ^ Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) := by rw [Real.rpow_one, mul_comm]
  -- α ≤ 2 * L ^ (f / h) and L ^ (f / h) ≤ L ^ √(f / log L).
  have hLfh_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ)) :=
    Real.one_le_rpow (by linarith) (div_nonneg (le_of_lt hf_pos) (by positivity))
  have hα_le : (rpcAlpha L f : ℝ) ≤ 2 * (L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ)) := by
    have h2_le : (2 : ℝ) ≤ 2 * (L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ)) := by linarith
    have hceil_le :
        (⌈(L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ))⌉₊ : ℝ) ≤
          2 * (L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ)) := by
      have := Nat.ceil_lt_add_one (le_trans zero_le_one hLfh_ge1)
      linarith
    unfold rpcAlpha
    rw [Nat.cast_max]
    exact max_le (by simpa using h2_le) hceil_le
  have hfh_le : (f : ℝ) / (rpcHeight L f : ℝ) ≤ Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) := by
    calc (f : ℝ) / (rpcHeight L f : ℝ)
        ≤ (f : ℝ) / Real.sqrt ((f : ℝ) * Real.log (L : ℝ)) :=
          div_le_div_of_nonneg_left (le_of_lt hf_pos) hsqrt_pos hh_ge
      _ = Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) := by
          rw [Real.sqrt_div (le_of_lt hf_pos), Real.sqrt_mul (le_of_lt hf_pos),
            div_eq_div_iff (mul_ne_zero (Real.sqrt_pos.mpr hf_pos).ne'
              (Real.sqrt_pos.mpr hlogL_pos).ne') (Real.sqrt_pos.mpr hlogL_pos).ne']
          have hsqf : Real.sqrt (f : ℝ) * Real.sqrt (f : ℝ) = (f : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hf_pos)
          calc (f : ℝ) * Real.sqrt (Real.log (L : ℝ))
              = (Real.sqrt (f : ℝ) * Real.sqrt (f : ℝ)) * Real.sqrt (Real.log (L : ℝ)) := by
                rw [hsqf]
            _ = Real.sqrt (f : ℝ) * (Real.sqrt (f : ℝ) * Real.sqrt (Real.log (L : ℝ))) := by ring
  have hLfh_le : (L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ)) ≤
      (L : ℝ) ^ Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hfh_le
  -- K ≤ (c * C + 2) * f * L ^ (log C * √(f / log L)) * log n.
  have hK_tight :
      (rpcNumTrees c n L f : ℝ) ≤
        (c * C + 2) * (f : ℝ) *
          (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) *
          Real.log (n : ℝ) := by
    have hbase_nn :
        0 ≤ c * C ^ rpcHeight L f * (f : ℝ) * Real.log (n : ℝ) := by positivity
    have hceil : (rpcNumTrees c n L f : ℝ) ≤
        c * C ^ rpcHeight L f * (f : ℝ) * Real.log (n : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one hbase_nn)
    have hLpow_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h1_le : (1 : ℝ) ≤ 2 * (f : ℝ) *
        (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) * Real.log (n : ℝ) := by
      have hfn : 1 ≤ 2 * (f : ℝ) * Real.log (n : ℝ) := by nlinarith
      nlinarith
    have hterm :
        c * C ^ rpcHeight L f * (f : ℝ) * Real.log (n : ℝ) ≤
          c * C * (f : ℝ) *
            (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) *
            Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hCh_le (le_of_lt hc)
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt hf_pos) (le_of_lt hlogn_pos))
      linarith only [h2]
    linarith only [hceil, h1_le, hterm]
  -- Exponent inequalities vs ε = rpcSubExp L f.
  have hlog_sqrt_nn : 0 ≤ Real.log (Real.sqrt (Real.log (L : ℝ)) + 1) :=
    Real.log_nonneg (by linarith only [Real.sqrt_nonneg (Real.log (L : ℝ))])
  have hsqrt_div_nn : 0 ≤ Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) := Real.sqrt_nonneg _
  have hlog_div_nn : 0 ≤ Real.log (Real.sqrt (Real.log (L : ℝ)) + 1) / Real.log (L : ℝ) :=
    div_nonneg hlog_sqrt_nn (le_of_lt hlogL_pos)
  have hexp_C : Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) ≤ ε := by
    dsimp only [ε, rpcSubExp]
    have h1 : Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) ≤
        (Real.log C + Real.log 2 + 1) * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlog2_pos]) hsqrt_div_nn
    linarith only [h1, hlog_div_nn]
  have hexp_C2 :
      Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
        Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) ≤ ε := by
    dsimp only [ε, rpcSubExp]
    have h1 : (Real.log C + Real.log 2) * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) ≤
        (Real.log C + Real.log 2 + 1) * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) hsqrt_div_nn
    linarith only [h1, hlog_div_nn]
  have hexp_query :
      Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
        Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
        Real.log (Real.sqrt (Real.log (L : ℝ)) + 1) / Real.log (L : ℝ) ≤ ε := by
    dsimp only [ε, rpcSubExp]
    have h1 : (Real.log C + 1) * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) ≤
        (Real.log C + Real.log 2 + 1) * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hlog2_pos]) hsqrt_div_nn
    linarith only [h1]
  refine ⟨?_, ?_, ?_⟩
  · -- Bound 1: K
    have hLp := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL3] : (1 : ℝ) ≤ L) hexp_C
    have hcoef_nn : 0 ≤ (c * C + 2) * (f : ℝ) := by positivity
    calc (rpcNumTrees c n L f : ℝ)
        ≤ (c * C + 2) * (f : ℝ) *
            (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) * Real.log (n : ℝ) :=
          hK_tight
      _ ≤ (c * C + 2) * (f : ℝ) * (L : ℝ) ^ ε * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLp hcoef_nn) (le_of_lt hlogn_pos)
  · -- Bound 2: total subnetworks ≤ 2 * K * α ^ h ≤ 4 * (c * C + 2) * f * L ^ (f + ε) * log n
    have hnodes : (SamplingTree.nodeCount (rpcAlpha L f) (rpcHeight L f) : ℝ) ≤
        2 * (rpcAlpha L f : ℝ) ^ rpcHeight L f := by
      exact_mod_cast SamplingTree.nodeCount_le_two_mul_pow (le_max_left 2 _) (rpcHeight L f)
    have hαh : (rpcAlpha L f : ℝ) ^ rpcHeight L f ≤
        2 * (L : ℝ) ^ ((f : ℝ) + Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) := by
      calc (rpcAlpha L f : ℝ) ^ rpcHeight L f
          ≤ (2 * (L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ))) ^ rpcHeight L f :=
            pow_le_pow_left₀ (by positivity) hα_le _
        _ = (2 : ℝ) ^ rpcHeight L f *
              ((L : ℝ) ^ ((f : ℝ) / (rpcHeight L f : ℝ))) ^ rpcHeight L f := mul_pow _ _ _
        _ = (2 : ℝ) ^ rpcHeight L f * (L : ℝ) ^ (f : ℝ) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
            have hh_ne : (rpcHeight L f : ℝ) ≠ 0 := (lt_of_lt_of_le hsqrt_pos hh_ge).ne'
            field_simp
        _ ≤ (2 * (L : ℝ) ^ (Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)))) *
              (L : ℝ) ^ (f : ℝ) :=
            mul_le_mul_of_nonneg_right h2h_le (Real.rpow_nonneg (le_of_lt hL_pos) _)
        _ = 2 * (L : ℝ) ^ ((f : ℝ) + Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) := by
            rw [mul_assoc, mul_comm ((L : ℝ) ^ _), ← Real.rpow_add hL_pos]
    have htot : (rpcTotalSubnetworks c n L f : ℝ) =
        (rpcNumTrees c n L f : ℝ) *
          (SamplingTree.nodeCount (rpcAlpha L f) (rpcHeight L f) : ℝ) := by
      simp [rpcTotalSubnetworks]
    rw [htot]
    have h1 : (rpcNumTrees c n L f : ℝ) *
          (SamplingTree.nodeCount (rpcAlpha L f) (rpcHeight L f) : ℝ) ≤
        (rpcNumTrees c n L f : ℝ) * (2 * (rpcAlpha L f : ℝ) ^ rpcHeight L f) :=
      mul_le_mul_of_nonneg_left hnodes (Nat.cast_nonneg _)
    have h2 : (rpcNumTrees c n L f : ℝ) * (2 * (rpcAlpha L f : ℝ) ^ rpcHeight L f) ≤
        ((c * C + 2) * (f : ℝ) *
            (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) * Real.log (n : ℝ)) *
          (2 * (2 * (L : ℝ) ^ ((f : ℝ) +
            Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))))) :=
      mul_le_mul hK_tight (mul_le_mul_of_nonneg_left hαh (by norm_num))
        (by positivity) (by positivity)
    have h3 :
        ((c * C + 2) * (f : ℝ) *
            (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) * Real.log (n : ℝ)) *
          (2 * (2 * (L : ℝ) ^ ((f : ℝ) +
            Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))))) =
        4 * (c * C + 2) * (f : ℝ) *
          (L : ℝ) ^ ((f : ℝ) + (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
            Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)))) * Real.log (n : ℝ) := by
      have hadd :
          (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) *
            (L : ℝ) ^ ((f : ℝ) + Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) =
          (L : ℝ) ^ ((f : ℝ) + (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
            Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)))) := by
        rw [← Real.rpow_add hL_pos]
        congr 1
        ring
      calc _ = 4 * (c * C + 2) * (f : ℝ) *
              ((L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) *
                (L : ℝ) ^ ((f : ℝ) + Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)))) *
              Real.log (n : ℝ) := by ring
        _ = _ := by rw [hadd]
    have hLp := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL3] : (1 : ℝ) ≤ L)
      (add_le_add_right hexp_C2 (f : ℝ))
    have hcoef : 0 ≤ 4 * (c * C + 2) * (f : ℝ) := by positivity
    have h4 :
        4 * (c * C + 2) * (f : ℝ) *
            (L : ℝ) ^ ((f : ℝ) + (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
              Real.log 2 * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)))) * Real.log (n : ℝ) ≤
          4 * (c * C + 2) * (f : ℝ) * (L : ℝ) ^ ((f : ℝ) + ε) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLp hcoef) (le_of_lt hlogn_pos)
    exact (h1.trans h2).trans (h3.le.trans h4)
  · -- Bound 3: query time K * h * α * f ≤ 2 * (c * C + 2) * f^(5/2) * L^ε * log n
    have hh_factor : (rpcHeight L f : ℝ) ≤
        Real.sqrt (f : ℝ) * (Real.sqrt (Real.log (L : ℝ)) + 1) := by
      have hsf : 1 ≤ Real.sqrt (f : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hf_pos)]
        linarith only [hf1]
      have hmul := Real.sqrt_mul (le_of_lt hf_pos) (Real.log (L : ℝ))
      linarith only [hh_le, hsf, hmul]
    have hlog_eq :
        Real.sqrt (Real.log (L : ℝ)) + 1 =
          (L : ℝ) ^ (Real.log (Real.sqrt (Real.log (L : ℝ)) + 1) / Real.log (L : ℝ)) := by
      rw [Real.rpow_def_of_pos hL_pos]
      have hne : Real.log (L : ℝ) ≠ 0 := hlogL_pos.ne'
      rw [mul_div_cancel₀ _ hne,
        Real.exp_log (by linarith only [Real.sqrt_nonneg (Real.log (L : ℝ))])]
    have hf52 : (f : ℝ) * Real.sqrt (f : ℝ) * (f : ℝ) = (f : ℝ) ^ ((5 : ℝ) / 2) := by
      have h1 : (f : ℝ) ^ (1 : ℝ) = (f : ℝ) := Real.rpow_one _
      have hexp : ((1 : ℝ) + 1 / 2) + 1 = (5 : ℝ) / 2 := by norm_num
      rw [← hexp, Real.rpow_add hf_pos, Real.rpow_add hf_pos, h1, Real.sqrt_eq_rpow]
    have hq_eq : (rpcQueryTimeBound c n L f : ℝ) =
        (rpcNumTrees c n L f : ℝ) * (rpcHeight L f : ℝ) * (rpcAlpha L f : ℝ) * (f : ℝ) := by
      simp [rpcQueryTimeBound]
    rw [hq_eq]
    have hα_bound : (rpcAlpha L f : ℝ) ≤ 2 * (L : ℝ) ^ Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) :=
      hα_le.trans (mul_le_mul_of_nonneg_left hLfh_le (by norm_num))
    have h1 :
        (rpcNumTrees c n L f : ℝ) * (rpcHeight L f : ℝ) * (rpcAlpha L f : ℝ) * (f : ℝ) ≤
          ((c * C + 2) * (f : ℝ) *
              (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) * Real.log (n : ℝ)) *
            (Real.sqrt (f : ℝ) * (Real.sqrt (Real.log (L : ℝ)) + 1)) *
            (2 * (L : ℝ) ^ Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) * (f : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hf_pos)
      apply mul_le_mul _ hα_bound (by positivity) (by positivity)
      exact mul_le_mul hK_tight hh_factor (by positivity) (by positivity)
    have h2 :
        ((c * C + 2) * (f : ℝ) *
            (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) * Real.log (n : ℝ)) *
          (Real.sqrt (f : ℝ) * (Real.sqrt (Real.log (L : ℝ)) + 1)) *
          (2 * (L : ℝ) ^ Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) * (f : ℝ) =
        2 * (c * C + 2) * (f : ℝ) ^ ((5 : ℝ) / 2) *
          (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
            Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
            Real.log (Real.sqrt (Real.log (L : ℝ)) + 1) / Real.log (L : ℝ)) *
          Real.log (n : ℝ) := by
      have hLprod :
          (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) *
            (L : ℝ) ^ Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) *
            (Real.sqrt (Real.log (L : ℝ)) + 1) =
          (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
            Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
            Real.log (Real.sqrt (Real.log (L : ℝ)) + 1) / Real.log (L : ℝ)) := by
        rw [Real.rpow_add hL_pos, Real.rpow_add hL_pos, ← hlog_eq]
      calc _ = 2 * (c * C + 2) * ((f : ℝ) * Real.sqrt (f : ℝ) * (f : ℝ)) *
              ((L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ))) *
                (L : ℝ) ^ Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) *
                (Real.sqrt (Real.log (L : ℝ)) + 1)) * Real.log (n : ℝ) := by ring
        _ = _ := by rw [hf52, hLprod]
    have hLp := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL3] : (1 : ℝ) ≤ L) hexp_query
    have hcoef : 0 ≤ 2 * (c * C + 2) * (f : ℝ) ^ ((5 : ℝ) / 2) := by positivity
    have h3 :
        2 * (c * C + 2) * (f : ℝ) ^ ((5 : ℝ) / 2) *
            (L : ℝ) ^ (Real.log C * Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
              Real.sqrt ((f : ℝ) / Real.log (L : ℝ)) +
              Real.log (Real.sqrt (Real.log (L : ℝ)) + 1) / Real.log (L : ℝ)) *
            Real.log (n : ℝ) ≤
          2 * (c * C + 2) * (f : ℝ) ^ ((5 : ℝ) / 2) * (L : ℝ) ^ ε * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLp hcoef) (le_of_lt hlogn_pos)
    exact h1.trans (h2.le.trans h3)

/-- **Theorem 1 (`thm:stand-alone-trees`, `main.tex:334-344`)**:
For any sequence of network sizes `n t ≥ 2`, cut-off parameters `L t → ∞`, and sensitivities
`f t ≥ 1` with `f = o(log L)`, and any high-probability exponent `c' ≥ 0`, setting
`c = 32 * (c' + 5)` yields a randomized `(L, f)`-replacement path covering (valid for directed
or undirected weighted networks and combined node/edge failures `F ⊆ V ∪ E` with `|F| ≤ f`)
and a sub-exponential function `ε = o(1)` such that:
1. Total subnetworks stored: `O(f * L ^ (f + ε) * log n) = Õ(f L ^ (f + o(1)))`.
2. Query time: `O(f ^ (5 / 2) * L ^ ε * log n) = Õ(f ^ (5 / 2) L ^ o(1))`.
3. Relevant subnetwork bound `K = O(f * L ^ ε * log n) = Õ(f L ^ o(1))`.
4. For every concrete network `W` on `n t` vertices (for `L t ≥ 2`):
   - `(i)` `|G_F| ≤ K`;
   - `(ii)` no subnetwork in `G_F` contains any element of `F`;
   - `(iii)` with probability at least `1 - (n t) ^ (-c')`, simultaneously for all
     `F ⊆ V ∪ E` (`|F| ≤ f t`) and all `s, t' ∈ V` admitting an `L t`-hop shortest path in
     `G - F`, at least one subnetwork in `G_F` retains such a path. -/
theorem thm_stand_alone_trees.{u} {n L f : ℕ → ℕ} {c' : ℝ}
    (hn : ∀ t, 2 ≤ n t) (hf : ∀ t, 1 ≤ f t)
    (hL_top : Tendsto (fun t ↦ (L t : ℝ)) atTop atTop)
    (hf_o : (fun t ↦ (f t : ℝ)) =o[atTop] (fun t ↦ Real.log (L t : ℝ)))
    (hc' : 0 ≤ c') :
    let c := 32 * (c' + 5)
    ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (nhds 0) ∧
      ((fun t ↦ (rpcTotalSubnetworks c (n t) (L t) (f t) : ℝ)) =O[atTop]
        fun t ↦ (f t : ℝ) * (L t : ℝ) ^ ((f t : ℝ) + ε t) * Real.log (n t : ℝ)) ∧
      ((fun t ↦ (rpcQueryTimeBound c (n t) (L t) (f t) : ℝ)) =O[atTop]
        fun t ↦ (f t : ℝ) ^ ((5 : ℝ) / 2) * (L t : ℝ) ^ (ε t) * Real.log (n t : ℝ)) ∧
      ((fun t ↦ (rpcNumTrees c (n t) (L t) (f t) : ℝ)) =O[atTop]
        fun t ↦ (f t : ℝ) * (L t : ℝ) ^ (ε t) * Real.log (n t : ℝ)) ∧
      (∀ t, 2 ≤ L t → ∀ {V : Type u} [Fintype V] [DecidableEq V],
        Fintype.card V = n t →
        ∀ (W : Matrix V V (MinTropical (WithTop ℝ))),
          (∀ (forest : Fin (rpcNumTrees c (n t) (L t) (f t)) →
              SamplingTree (rpcAlpha (L t) (f t)) (Finset (V ⊕ (V × V))) (rpcHeight (L t) (f t)))
            (F : Finset (V ⊕ (V × V))),
            (queryForest F forest).card ≤ rpcNumTrees c (n t) (L t) (f t)) ∧
          (∀ (forest : Fin (rpcNumTrees c (n t) (L t) (f t)) →
              SamplingTree (rpcAlpha (L t) (f t)) (Finset (V ⊕ (V × V))) (rpcHeight (L t) (f t)))
            (F : Finset (V ⊕ (V × V))),
            F.card ≤ f t →
            queryForestSteps F forest ≤ rpcQueryTimeBound c (n t) (L t) (f t)) ∧
          (∀ (forest : Fin (rpcNumTrees c (n t) (L t) (f t)) →
              SamplingTree (rpcAlpha (L t) (f t)) (Finset (V ⊕ (V × V))) (rpcHeight (L t) (f t)))
            (F : Finset (V ⊕ (V × V))) (A' : Finset (V ⊕ (V × V))),
            A' ∈ queryForest F forest → F ⊆ A') ∧
          1 - (n t : ℝ) ^ (-c') ≤
            ((sampleForest (rpcNumTrees c (n t) (L t) (f t)) (rpcAlpha (L t) (f t))
                (rpcProb (L t) (f t)) (Finset.univ : Finset (V ⊕ (V × V)))
                (rpcHeight (L t) (f t))).toOuterMeasure
              {forest | ∀ F : Finset (V ⊕ (V × V)), F.card ≤ f t → ∀ s t' : V,
                (∃ l, IsLHopShortestMixedPath W F (L t) s t' l) →
                ∃ A' ∈ queryForest F forest, ∃ l,
                  IsLHopShortestMixedPath W F (L t) s t' l ∧
                  Disjoint (walkElements s l) A'}).toReal) := by
  intro c
  refine ⟨fun t ↦ rpcSubExp (L t) (f t), tendsto_rpcSubExp hL_top hf_o, ?_, ?_, ?_, ?_⟩
  · -- Total subnetworks BigO
    let C := Real.exp 1 / (Real.exp 1 - 1)
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 * (c * C + 2), ?_⟩
    filter_upwards [hL_top.eventually_ge_atTop (3 : ℝ)] with t hLt
    have hL3 : 3 ≤ L t := by exact_mod_cast hLt
    have hpt := (rpc_pointwise_bounds (c := c) (n := n t) (L := L t) (f := f t)
      (by positivity) (hn t) hL3 (hf t)).2.1
    have hrhs_nn : 0 ≤ (f t : ℝ) * (L t : ℝ) ^ ((f t : ℝ) + rpcSubExp (L t) (f t)) *
        Real.log (n t : ℝ) := by
      have hlog : 0 ≤ Real.log (n t : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
      have hLp : 0 ≤ (L t : ℝ) ^ ((f t : ℝ) + rpcSubExp (L t) (f t)) :=
        Real.rpow_nonneg (by positivity) _
      positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
    linarith
  · -- Query time BigO
    let C := Real.exp 1 / (Real.exp 1 - 1)
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * (c * C + 2), ?_⟩
    filter_upwards [hL_top.eventually_ge_atTop (3 : ℝ)] with t hLt
    have hL3 : 3 ≤ L t := by exact_mod_cast hLt
    have hpt := (rpc_pointwise_bounds (c := c) (n := n t) (L := L t) (f := f t)
      (by positivity) (hn t) hL3 (hf t)).2.2
    have hrhs_nn : 0 ≤ (f t : ℝ) ^ ((5 : ℝ) / 2) * (L t : ℝ) ^ rpcSubExp (L t) (f t) *
        Real.log (n t : ℝ) := by
      have hlog : 0 ≤ Real.log (n t : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
      have hfp : 0 ≤ (f t : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
      have hLp : 0 ≤ (L t : ℝ) ^ rpcSubExp (L t) (f t) := Real.rpow_nonneg (by positivity) _
      positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
    linarith
  · -- Relevant subnetworks K BigO
    let C := Real.exp 1 / (Real.exp 1 - 1)
    rw [Asymptotics.isBigO_iff]
    refine ⟨c * C + 2, ?_⟩
    filter_upwards [hL_top.eventually_ge_atTop (3 : ℝ)] with t hLt
    have hL3 : 3 ≤ L t := by exact_mod_cast hLt
    have hpt := (rpc_pointwise_bounds (c := c) (n := n t) (L := L t) (f := f t)
      (by positivity) (hn t) hL3 (hf t)).1
    have hrhs_nn : 0 ≤ (f t : ℝ) * (L t : ℝ) ^ rpcSubExp (L t) (f t) * Real.log (n t : ℝ) := by
      have hlog : 0 ≤ Real.log (n t : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by have := hn t; omega : 1 ≤ n t))
      have hLp : 0 ≤ (L t : ℝ) ^ rpcSubExp (L t) (f t) := Real.rpow_nonneg (by positivity) _
      positivity
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
    linarith
  · -- Concrete graph guarantees (i), (ii), (iii) and query steps
    intro t hLt V _ _ hcard W
    refine ⟨fun forest F ↦ queryForest_card_le F forest, ?_, ?_, ?_⟩
    · intro forest F hFf
      exact (queryForestSteps_le F forest).trans (Nat.mul_le_mul_left _ hFf)
    · intro forest F A' hA'
      exact queryForest_avoids_failures F forest hA'
    · rw [← hcard]
      exact lem_correctness_mixed W (by rw [hcard]; exact hn t) hLt (hf t) hc'

end Papers.arxiv_2412_17776

end
