module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Bammert, Annalisa Cimatti, Orestis
   Alpos, Giuliano Losa, Christian Cachin, "Monotone Erasure Codes", arXiv:2605.22426 (v1),
   https://arxiv.org/abs/2605.22426v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22426.ThresholdConstruction

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Partitioned Access Structures and Uniform Fragment Assignment

This module formalizes the Section 7 introduction and Section 7.1 of Vivien Bammert, Annalisa
Cimatti, Orestis Alpos, Giuliano Losa, and Christian Cachin, *"Monotone Erasure Codes"*,
`arXiv:2605.22426v1`, under standard Lean axioms. Sections 7.2 and 7.3 (Algorithm 2, Lemmas 9 and
10, Example 5, and Theorem 11) are formalized in `Papers.arxiv_2605_22426.FragmentAssignment`.

## Main declarations

* `Papers.arxiv_2605_22426.IsFullPartitionedTree`,
  `Papers.arxiv_2605_22426.AccessTree.IsBalanced`,
  `Papers.arxiv_2605_22426.AccessTree.levelVertexCount`,
  `Papers.arxiv_2605_22426.AccessTree.depth`, `Papers.arxiv_2605_22426.AccessTree.padToDepth`:
  full partitioned access trees, balanced `L`-level trees, level vertex counts, and unary-gate
  depth padding preserving validity, partitionedness, and induced access structures.
* `Papers.arxiv_2605_22426.mem_toAccessStructure_gate_iff_of_isPartitioned`,
  `Papers.arxiv_2605_22426.exists_mem_toAccessStructure_of_mem_leaves`: recursive disjoint-union
  characterization of minimal access sets at partitioned threshold gates, and leaf participation.
* `Papers.arxiv_2605_22426.twoLevelOrgTree`, `Papers.arxiv_2605_22426.stellarOrgTree`:
  two-level organizational partitioned access structures and Stellar-style witness.
* `Papers.arxiv_2605_22426.AccessTree.pathThresholdProd`,
  `Papers.arxiv_2605_22426.uniformRatWeight`,
  `Papers.arxiv_2605_22426.isLppFeasible_uniformRatWeight`,
  `Papers.arxiv_2605_22426.exists_sum_lt_lppDim_of_lt_uniform`: uniform rational and integer
  fragment assignments via ancestor threshold products, exact `k`-fragment coverage, and
  strict-reduction insufficiency.
* `Papers.arxiv_2605_22426.example4Tree`, `Papers.arxiv_2605_22426.example4ReducedTree`,
  `Papers.arxiv_2605_22426.exists_example4_reduced_code_lt_uniform`: five-node two-level
  suboptimality witness comparing uniform overhead `3 / 2` against reduced overhead `1`.

## Source correspondence

* Section 7, Definition 7, balancing
  remark (line 1167), and minimal-set decomposition (line 1502): `IsFullPartitionedTree`,
  `AccessTree.IsBalanced`, `AccessTree.levelVertexCount`, `AccessTree.depth`,
  `AccessTree.padToDepth`, `mem_toAccessStructure_gate_iff_of_isPartitioned`,
  `exists_mem_toAccessStructure_of_mem_leaves`.
* Section 7, Example 3 (lines 1173–1183): `twoLevelOrgTree`, `stellarOrgTree`.
* Section 7.1 (`\label{sec:uniform_assignment}`, lines 1206–1266):
  `AccessTree.pathThresholdProd`, `uniformRatWeight`, `uniformRatWeight_eq_one_div_pathProd`,
  `sum_uniformRatWeight_eq_one_of_mem`, `isLppFeasible_uniformRatWeight`,
  `sum_lppFragCount_uniformRatWeight_eq_lppDim`, `exists_sum_lt_lppDim_of_lt_uniform`.
* Section 7.1, Example 4 (`\label{example: uniform assignment is not necessarily optimal}`,
  Figure 3 `\label{Figure: Reduced access tree 1}`, lines 1185–1203 & 1269–1278): `example4Tree`,
  `example4ReducedTree`, `example4_ssubset_refinement`, `exists_example4_reduced_code_lt_uniform`,
  `not_isLppOptimal_uniformRatWeight_example4Tree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_22426

/-- Scoped classical membership decidability on `List`, enabling leaf-indicator expressions over
general node types `P` without `[DecidableEq P]` binders. -/
noncomputable scoped instance (priority := low) instDecidableMemList {α : Type*} (x : α)
    (l : List α) : Decidable (x ∈ l) :=
  Classical.propDecidable (x ∈ l)

/-! ### Section 7: Partitioned access trees, balancing, and minimal-set decomposition -/

/-- A full partitioned access tree on `P` is a valid partitioned access tree whose leaves exhaust
every node in `P` (so each node in `P` appears as a leaf exactly once). -/
@[expose] def IsFullPartitionedTree {P : Type*} (T : AccessTree P) : Prop :=
  T.IsValid ∧ T.IsPartitioned ∧ ∀ p : P, p ∈ T.leaves

theorem isFullPartitionedTree_def {P : Type*} (T : AccessTree P) :
    IsFullPartitionedTree T = (T.IsValid ∧ T.IsPartitioned ∧ ∀ p : P, p ∈ T.leaves) := rfl

@[simp] theorem isFullPartitionedTree_iff {P : Type*} {T : AccessTree P} :
    IsFullPartitionedTree T ↔ T.IsValid ∧ T.IsPartitioned ∧ ∀ p : P, p ∈ T.leaves := Iff.rfl

/-- Underlying validity of a full partitioned access tree. -/
theorem IsFullPartitionedTree.isValid {P : Type*} {T : AccessTree P}
    (h : IsFullPartitionedTree T) : T.IsValid := h.1

/-- Underlying leaf-nonduplication property of a full partitioned access tree. -/
theorem IsFullPartitionedTree.isPartitioned {P : Type*} {T : AccessTree P}
    (h : IsFullPartitionedTree T) : T.IsPartitioned := h.2.1

/-- Every node of `P` occurs among the leaves of a full partitioned access tree. -/
theorem IsFullPartitionedTree.mem_leaves {P : Type*} {T : AccessTree P}
    (h : IsFullPartitionedTree T) (p : P) : p ∈ T.leaves := h.2.2 p

/-- Over a finite node type `P`, a full partitioned access tree has `Fintype.card P` leaves. -/
theorem IsFullPartitionedTree.length_leaves_eq_card {P : Type*} [Fintype P]
    {T : AccessTree P} (h : IsFullPartitionedTree T) :
    T.leaves.length = Fintype.card P := by
  classical
  have hfin : T.leaves.toFinset = Finset.univ := by ext p; simp [h.mem_leaves p]
  rw [← List.toFinset_card_of_nodup h.isPartitioned, hfin, Finset.card_univ]

/-- Predicate asserting that `T` is a balanced `L`-level access tree: every root-to-leaf path has
exact length `L` (containing `L + 1` vertices). -/
@[expose] def AccessTree.IsBalanced {P : Type*} : ℕ → AccessTree P → Prop
  | 0, .leaf _ => True
  | 0, .gate _ _ => False
  | _ + 1, .leaf _ => False
  | L + 1, .gate _ ts => isBalancedList L ts
where
  /-- Pointwise balance predicate at depth `L` across a list of child subtrees. -/
  isBalancedList (L : ℕ) : List (AccessTree P) → Prop
    | [] => True
    | T :: ts => T.IsBalanced L ∧ isBalancedList L ts

@[simp] theorem AccessTree.isBalanced_zero_leaf {P : Type*} (p : P) :
    (AccessTree.leaf p).IsBalanced 0 := trivial

@[simp] theorem AccessTree.isBalanced_zero_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    ¬ (AccessTree.gate t ts).IsBalanced 0 := id

@[simp] theorem AccessTree.isBalanced_succ_leaf {P : Type*} (L : ℕ) (p : P) :
    ¬ (AccessTree.leaf p).IsBalanced (L + 1) := id

@[simp] theorem AccessTree.isBalanced_succ_gate {P : Type*} (L t : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).IsBalanced (L + 1) ↔ ∀ T ∈ ts, T.IsBalanced L := by
  suffices AccessTree.IsBalanced.isBalancedList L ts ↔ ∀ T ∈ ts, T.IsBalanced L by
    simp [IsBalanced, this]
  induction ts with
  | nil => simp [IsBalanced.isBalancedList]
  | cons T ts ih => simp [IsBalanced.isBalancedList, ih]

/-- Number of vertices at 0-indexed depth `j` in `T` (`levelVertexCount T 0 = 1` counts the root,
and `levelVertexCount T L` counts the level-`L` leaves of a balanced `L`-level tree). -/
@[expose] def AccessTree.levelVertexCount {P : Type*} : AccessTree P → ℕ → ℕ
  | _, 0 => 1
  | .leaf _, _ + 1 => 0
  | .gate _ ts, j + 1 => levelVertexCountList ts j
where
  /-- Sums `levelVertexCount · j` across a list of child subtrees. -/
  levelVertexCountList : List (AccessTree P) → ℕ → ℕ
    | [], _ => 0
    | T :: ts, j => T.levelVertexCount j + levelVertexCountList ts j

@[simp] theorem AccessTree.levelVertexCount_zero {P : Type*} (T : AccessTree P) :
    T.levelVertexCount 0 = 1 := by cases T <;> rfl

@[simp] theorem AccessTree.levelVertexCount_leaf_succ {P : Type*} (p : P) (j : ℕ) :
    (AccessTree.leaf p).levelVertexCount (j + 1) = 0 := rfl

@[simp] theorem AccessTree.levelVertexCount_gate_succ {P : Type*} (t : ℕ)
    (ts : List (AccessTree P)) (j : ℕ) :
    (AccessTree.gate t ts).levelVertexCount (j + 1) =
      (ts.map fun T ↦ T.levelVertexCount j).sum := by
  change AccessTree.levelVertexCount.levelVertexCountList ts j = _
  induction ts with
  | nil => rfl
  | cons T ts ih => simp [AccessTree.levelVertexCount.levelVertexCountList, ih]

/-- At the leaf level `L` of a balanced `L`-level access tree `T`, the vertex count equals the
total number of leaves `T.leaves.length`. -/
theorem AccessTree.IsBalanced.levelVertexCount_eq_length_leaves {P : Type*} {L : ℕ}
    {T : AccessTree P} (hB : T.IsBalanced L) :
    T.levelVertexCount L = T.leaves.length := by
  induction L generalizing T with
  | zero => cases T with | leaf _ => rfl | gate _ _ => cases hB
  | succ L ih =>
    cases T with
    | leaf _ => cases hB
    | gate t ts =>
      rw [isBalanced_succ_gate] at hB
      rw [levelVertexCount_gate_succ, leaves_gate, List.length_flatMap]
      exact congrArg List.sum (List.map_congr_left fun T' hT' ↦ ih (hB T' hT'))

/-- Maximum root-to-leaf path length of an access tree `T` (`0` on a leaf). -/
@[expose] def AccessTree.depth {P : Type*} : AccessTree P → ℕ
  | .leaf _ => 0
  | .gate _ ts => 1 + depthList ts
where
  /-- Maximum `depth` across a list of child subtrees. -/
  depthList : List (AccessTree P) → ℕ
    | [] => 0
    | T :: ts => max T.depth (depthList ts)

@[simp] theorem AccessTree.depth_leaf {P : Type*} (p : P) : (AccessTree.leaf p).depth = 0 := rfl

@[simp] theorem AccessTree.depth_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).depth = 1 + ts.foldr (fun T acc ↦ max T.depth acc) 0 := by
  suffices AccessTree.depth.depthList ts = ts.foldr (fun T acc ↦ max T.depth acc) 0 by
    rw [depth, this]
  induction ts with | nil => rfl | cons T ts ih => simp [depth.depthList, ih]

private lemma depth_le_foldr_max {P : Type*} {T : AccessTree P} {ts : List (AccessTree P)}
    (hT : T ∈ ts) : T.depth ≤ ts.foldr (fun T' acc ↦ max T'.depth acc) 0 := by
  induction ts with
  | nil => cases hT
  | cons T₀ ts ih =>
    exact (List.mem_cons.mp hT).elim (fun h ↦ h ▸ le_max_left _ _)
      (fun h ↦ (ih h).trans (le_max_right _ _))

/-- Iterated unary `1`-out-of-`1` gate wrapper inserting `k` unary gates above `T`. -/
@[expose] def AccessTree.unaryChain {P : Type*} : ℕ → AccessTree P → AccessTree P
  | 0, T => T
  | k + 1, T => .gate 1 [AccessTree.unaryChain k T]

private lemma unaryChain_isValid {P : Type*} (k : ℕ) {T : AccessTree P} (hT : T.IsValid) :
    (T.unaryChain k).IsValid := by
  induction k with | zero => exact hT | succ k ih => simp [AccessTree.unaryChain, ih]

private lemma unaryChain_leaves {P : Type*} (k : ℕ) (T : AccessTree P) :
    (T.unaryChain k).leaves = T.leaves := by
  induction k with | zero => rfl | succ k ih => simp [AccessTree.unaryChain, ih]

private lemma unaryChain_satisfies {P : Type*} (k : ℕ) (T : AccessTree P) :
    (T.unaryChain k).Satisfies = T.Satisfies := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext S; apply propext
    rw [AccessTree.unaryChain, AccessTree.satisfies_gate_one]; simp [ih]

private lemma unaryChain_leaf_isBalanced {P : Type*} (k : ℕ) (p : P) :
    ((AccessTree.leaf p).unaryChain k).IsBalanced k := by
  induction k with | zero => trivial | succ k ih => simp [AccessTree.unaryChain, ih]

/-- Canonical tree-balancing operator inserting unary `1`-out-of-`1` gates along root-to-leaf
paths shorter than `L`. -/
@[expose] def AccessTree.padToDepth {P : Type*} : ℕ → AccessTree P → AccessTree P
  | L, .leaf p => (AccessTree.leaf p).unaryChain L
  | 0, .gate t ts => .gate t ts
  | L + 1, .gate t ts => .gate t (padToDepthList L ts)
where
  /-- Pointwise `padToDepth L` across a list of child subtrees. -/
  padToDepthList (L : ℕ) : List (AccessTree P) → List (AccessTree P)
    | [] => []
    | T :: ts => T.padToDepth L :: padToDepthList L ts

@[simp] theorem AccessTree.padToDepth_leaf {P : Type*} (L : ℕ) (p : P) :
    (AccessTree.leaf p).padToDepth L = (AccessTree.leaf p).unaryChain L := rfl

@[simp] theorem AccessTree.padToDepth_zero_gate {P : Type*} (t : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).padToDepth 0 = .gate t ts := rfl

@[simp] theorem AccessTree.padToDepth_succ_gate {P : Type*} (L t : ℕ) (ts : List (AccessTree P)) :
    (AccessTree.gate t ts).padToDepth (L + 1) = .gate t (ts.map (AccessTree.padToDepth L)) := by
  suffices AccessTree.padToDepth.padToDepthList L ts = ts.map (AccessTree.padToDepth L) by
    rw [padToDepth, this]
  induction ts with | nil => rfl | cons T ts ih => simp [padToDepth.padToDepthList, ih]

/-- Padding `T` with unary `1`-out-of-`1` gates preserves the ordered list of leaves. -/
@[simp] theorem AccessTree.leaves_padToDepth {P : Type*} (L : ℕ) (T : AccessTree P) :
    (T.padToDepth L).leaves = T.leaves := by
  induction T using AccessTree.induct generalizing L with
  | leaf p => exact unaryChain_leaves L (.leaf p)
  | gate t ts ih =>
    cases L with
    | zero => rfl
    | succ L =>
      rw [padToDepth_succ_gate, leaves_gate, leaves_gate, List.flatMap_map]
      exact List.flatMap_congr fun T' hT' ↦ ih T' hT' L

/-- Padding `T` to any target depth preserves validity. -/
theorem AccessTree.IsValid.padToDepth {P : Type*} {T : AccessTree P} (hV : T.IsValid) (L : ℕ) :
    (T.padToDepth L).IsValid := by
  induction T using AccessTree.induct generalizing L with
  | leaf p => exact unaryChain_isValid L trivial
  | gate t ts ih =>
    cases L with
    | zero => exact hV
    | succ L =>
      rw [isValid_gate] at hV; rcases hV with ⟨ht1, htle, hch⟩
      rw [padToDepth_succ_gate, isValid_gate, List.length_map]
      refine ⟨ht1, htle, fun U hU ↦ ?_⟩
      rcases List.mem_map.mp hU with ⟨T', hT', rfl⟩
      exact ih T' hT' (hch T' hT') L

/-- Padding `T` to any target depth preserves leaf nonduplication (`IsPartitioned`). -/
theorem AccessTree.IsPartitioned.padToDepth {P : Type*} {T : AccessTree P}
    (hP : T.IsPartitioned) (L : ℕ) : (T.padToDepth L).IsPartitioned := by
  rw [isPartitioned_iff, leaves_padToDepth]; exact hP

/-- Padding a full partitioned tree to any target depth preserves `IsFullPartitionedTree`. -/
theorem IsFullPartitionedTree.padToDepth {P : Type*} {T : AccessTree P}
    (h : IsFullPartitionedTree T) (L : ℕ) : IsFullPartitionedTree (T.padToDepth L) :=
  ⟨h.isValid.padToDepth L, h.isPartitioned.padToDepth L, fun p ↦ by
    rw [AccessTree.leaves_padToDepth]; exact h.mem_leaves p⟩

/-- Padding `T` with unary `1`-out-of-`1` gates preserves node-set satisfaction identically. -/
@[simp] theorem AccessTree.satisfies_padToDepth {P : Type*} (L : ℕ) (T : AccessTree P) :
    (T.padToDepth L).Satisfies = T.Satisfies := by
  induction T using AccessTree.induct generalizing L with
  | leaf p => exact unaryChain_satisfies L (.leaf p)
  | gate t ts ih =>
    cases L with
    | zero => rfl
    | succ L =>
      funext S; apply propext
      rw [padToDepth_succ_gate, satisfies_gate, satisfies_gate]
      have hlen : (ts.map (AccessTree.padToDepth L)).length = ts.length := List.length_map _
      refine ⟨fun ⟨J, hJc, hJ⟩ ↦ ?_, fun ⟨J, hJc, hJ⟩ ↦ ?_⟩
      · refine ⟨J.map (finCongr hlen).toEmbedding, by simpa using hJc, fun i hi ↦ ?_⟩
        rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
        have h1 : ((ts.map (AccessTree.padToDepth L))[j.1]).Satisfies S := hJ j hj
        rwa [List.getElem_map, ih ts[j.1] (List.getElem_mem _) L] at h1
      · refine ⟨J.map (finCongr hlen.symm).toEmbedding, by simpa using hJc, fun j hj ↦ ?_⟩
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        change ((ts.map (AccessTree.padToDepth L))[i.1]).Satisfies S
        rw [List.getElem_map, ih ts[i.1] (List.getElem_mem _) L]
        exact hJ i hi

/-- Padding `T` with unary `1`-out-of-`1` gates preserves the induced minimal access structure. -/
@[simp] theorem AccessTree.toAccessStructure_padToDepth {P : Type*} (L : ℕ) (T : AccessTree P) :
    (T.padToDepth L).toAccessStructure = T.toAccessStructure := by
  ext A; simp only [mem_toAccessStructure, satisfies_padToDepth]

/-- Whenever `T.depth ≤ L`, `T.padToDepth L` is a balanced `L`-level access tree. -/
theorem AccessTree.isBalanced_padToDepth {P : Type*} {T : AccessTree P} {L : ℕ}
    (hL : T.depth ≤ L) : (T.padToDepth L).IsBalanced L := by
  induction T using AccessTree.induct generalizing L with
  | leaf p => exact unaryChain_leaf_isBalanced L p
  | gate t ts ih =>
    cases L with
    | zero => rw [depth_gate] at hL; omega
    | succ L =>
      rw [depth_gate] at hL; rw [padToDepth_succ_gate, isBalanced_succ_gate]
      intro U hU; rcases List.mem_map.mp hU with ⟨T', hT', rfl⟩
      exact ih T' hT' ((depth_le_foldr_max hT').trans (by omega))

/-- Recursive disjoint-union characterization of minimal access sets at a valid partitioned
threshold gate: `A` belongs to `(AccessTree.gate t ts).toAccessStructure` iff `A` is the union of
minimal access sets `S i ∈ ts[i].toAccessStructure` across a `t`-element child subset `J`. -/
theorem mem_toAccessStructure_gate_iff_of_isPartitioned {P : Type*} {t : ℕ}
    {ts : List (AccessTree P)} (hV : (AccessTree.gate t ts).IsValid)
    (hP : (AccessTree.gate t ts).IsPartitioned) {A : Set P} :
    A ∈ (AccessTree.gate t ts).toAccessStructure ↔
      ∃ (J : Finset (Fin ts.length)) (S : Fin ts.length → Set P),
        J.card = t ∧ (∀ i ∈ J, S i ∈ ts[i].toAccessStructure) ∧ A = ⋃ i ∈ J, S i := by
  rw [AccessTree.isValid_gate] at hV; rcases hV with ⟨_, _, hVch⟩
  refine ⟨fun hA ↦ ?_, fun ⟨J, S, hJc, hSJ, hAeq⟩ ↦ ?_⟩
  · obtain ⟨J, hJc, hJsat⟩ := (AccessTree.satisfies_gate t ts A).mp hA.prop
    let S : Fin ts.length → Set P := fun i ↦ A ∩ {p | p ∈ ts[i].leaves}
    have hSi_sat : ∀ i ∈ J, ts[i].Satisfies (S i) := fun i hi ↦
      (ts[i].satisfies_inter_leaves A).mpr (hJsat i hi)
    have hUnion_sub : (⋃ i ∈ J, S i) ⊆ A := Set.iUnion₂_subset fun i _ ↦ Set.inter_subset_left
    have hUnion_sat : (AccessTree.gate t ts).Satisfies (⋃ i ∈ J, S i) :=
      (AccessTree.satisfies_gate t ts _).mpr ⟨J, hJc, fun i hi ↦
        AccessTree.Satisfies.mono (Set.subset_biUnion_of_mem hi) (hSi_sat i hi)⟩
    have hA_eq : A = ⋃ i ∈ J, S i := (hA.eq_of_le hUnion_sat hUnion_sub).symm
    refine ⟨J, S, hJc, fun i₀ hi₀ ↦ ⟨hSi_sat i₀ hi₀, fun B hBsat hBsub ↦ ?_⟩, hA_eq⟩
    let A' : Set P := B ∪ ⋃ i ∈ J.erase i₀, S i
    have hA'_sub : A' ⊆ A := Set.union_subset (hBsub.trans Set.inter_subset_left)
      (Set.iUnion₂_subset fun i _ ↦ Set.inter_subset_left)
    have hA'_sat : (AccessTree.gate t ts).Satisfies A' := by
      rw [AccessTree.satisfies_gate]
      refine ⟨J, hJc, fun i hi ↦ ?_⟩
      by_cases hii₀ : i = i₀
      · subst hii₀; exact AccessTree.Satisfies.mono Set.subset_union_left hBsat
      · exact AccessTree.Satisfies.mono
          ((Set.subset_biUnion_of_mem (Finset.mem_erase.mpr ⟨hii₀, hi⟩)).trans
            Set.subset_union_right) (hSi_sat i hi)
    have hA'_eq : A' = A := hA.eq_of_le hA'_sat hA'_sub
    intro p hp
    rcases (hA'_eq ▸ hp.1 : p ∈ A') with hpB | hpRest
    · exact hpB
    · rcases Set.mem_iUnion₂.mp hpRest with ⟨i, hiE, hpi⟩
      exact False.elim (Set.disjoint_left.mp
        (hP.disjoint_leaves_of_ne (Finset.mem_erase.mp hiE).1) hpi.2 hp.2)
  · subst hAeq
    have hSatU : (AccessTree.gate t ts).Satisfies (⋃ i ∈ J, S i) :=
      (AccessTree.satisfies_gate t ts _).mpr ⟨J, hJc, fun i hi ↦
        AccessTree.Satisfies.mono (Set.subset_biUnion_of_mem hi) (hSJ i hi).prop⟩
    refine ⟨hSatU, fun B hBsat hBsub ↦ ?_⟩
    obtain ⟨J', hJ'c, hJ'sat⟩ := (AccessTree.satisfies_gate t ts B).mp hBsat
    have hJ'sub : J' ⊆ J := fun k hk ↦ by
      by_contra hkJ
      have hEmp : B ∩ {p | p ∈ ts[k].leaves} = ∅ := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hpB, hpk⟩
        rcases Set.mem_iUnion₂.mp (hBsub hpB) with ⟨i, hiJ, hpi⟩
        have hki : k ≠ i := fun hEq ↦ hkJ (hEq ▸ hiJ)
        exact Set.disjoint_left.mp (hP.disjoint_leaves_of_ne hki) hpk
          (AccessTree.subset_leaves_of_mem_toAccessStructure (hSJ i hiJ) hpi)
      exact AccessTree.not_satisfies_empty_of_isValid (hVch ts[k] (List.getElem_mem _))
        (hEmp ▸ (ts[k].satisfies_inter_leaves B).mpr (hJ'sat k hk))
    have hJ'eq : J' = J := Finset.eq_of_subset_of_card_le hJ'sub (by omega)
    refine Set.iUnion₂_subset fun i hi ↦ ?_
    have hBi_sub : B ∩ {p | p ∈ ts[i].leaves} ⊆ S i := by
      rintro p ⟨hpB, hpi⟩
      rcases Set.mem_iUnion₂.mp (hBsub hpB) with ⟨j, hjJ, hpj⟩
      by_cases hji : j = i
      · exact hji ▸ hpj
      · exact False.elim (Set.disjoint_left.mp (hP.disjoint_leaves_of_ne hji)
          (AccessTree.subset_leaves_of_mem_toAccessStructure (hSJ j hjJ) hpj) hpi)
    exact ((hSJ i hi).2 ((ts[i].satisfies_inter_leaves B).mpr (hJ'sat i (hJ'eq ▸ hi)))
      hBi_sub).trans Set.inter_subset_left

/-- Every valid access tree has at least one leaf node. -/
theorem AccessTree.leaves_ne_nil_of_isValid {P : Type*} {T : AccessTree P} (hV : T.IsValid) :
    T.leaves ≠ [] := by
  induction T using AccessTree.induct with
  | leaf _ => simp
  | gate t ts ih =>
    have hne := AccessTree.ne_nil_of_isValid_gate hV; rw [isValid_gate] at hV
    cases ts with
    | nil => exact absurd rfl hne
    | cons T₀ _ =>
      rw [leaves_gate, List.flatMap_cons]; intro h0
      exact ih T₀ List.mem_cons_self (hV.2.2 T₀ List.mem_cons_self)
        (List.append_eq_nil_iff.mp h0).1

/-- In any valid partitioned access tree `T`, every leaf `p ∈ T.leaves` belongs to at least one
minimal access set `A ∈ T.toAccessStructure`. -/
theorem exists_mem_toAccessStructure_of_mem_leaves {P : Type*} {T : AccessTree P}
    (hV : T.IsValid) (hP : T.IsPartitioned) {p : P} (hp : p ∈ T.leaves) :
    ∃ A ∈ T.toAccessStructure, p ∈ A := by
  induction T using AccessTree.induct generalizing p with
  | leaf q =>
    rw [AccessTree.leaves_leaf, List.mem_singleton] at hp; subst hp
    exact ⟨{p}, by simp, Set.mem_singleton p⟩
  | gate t ts ih =>
    have hVg := hV; rw [AccessTree.isValid_gate] at hVg; rcases hVg with ⟨ht1, htle, hVch⟩
    rw [AccessTree.leaves_gate, List.mem_flatMap] at hp
    rcases hp with ⟨T₀, hT₀, hp₀⟩
    rcases List.mem_iff_getElem.mp hT₀ with ⟨n₀, hn₀, rfl⟩
    let i₀ : Fin ts.length := ⟨n₀, hn₀⟩
    obtain ⟨S₀, hS₀, hpS₀⟩ := ih ts[i₀] (List.getElem_mem _) (hVch ts[i₀] (List.getElem_mem _))
      (hP.of_mem_children (List.getElem_mem _)) hp₀
    have hNonempty : ∀ i : Fin ts.length, (ts[i].toAccessStructure).Nonempty := fun i ↦ by
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _
        (AccessTree.leaves_ne_nil_of_isValid (hVch ts[i] (List.getElem_mem _)))
      obtain ⟨Sq, hSq, _⟩ := ih ts[i] (List.getElem_mem _) (hVch ts[i] (List.getElem_mem _))
        (hP.of_mem_children (List.getElem_mem _)) hq
      exact ⟨Sq, hSq⟩
    have hcard_erase : t - 1 ≤ (Finset.univ.erase i₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; omega
    obtain ⟨J', hJ'sub, hJ'c⟩ := Finset.exists_subset_card_eq hcard_erase
    have hi₀_not : i₀ ∉ J' := fun h ↦ (Finset.mem_erase.mp (hJ'sub h)).1 rfl
    let J : Finset (Fin ts.length) := insert i₀ J'
    have hJc : J.card = t := by rw [Finset.card_insert_of_notMem hi₀_not, hJ'c]; omega
    classical
    let S : Fin ts.length → Set P := fun i ↦ if i = i₀ then S₀ else (hNonempty i).some
    have hSJ : ∀ i ∈ J, S i ∈ ts[i].toAccessStructure := fun i _ ↦ by
      by_cases hi : i = i₀
      · subst hi; simp only [S, ↓reduceIte]; exact hS₀
      · simp only [S, hi, ↓reduceIte]; exact (hNonempty i).some_mem
    exact ⟨⋃ i ∈ J, S i,
      (mem_toAccessStructure_gate_iff_of_isPartitioned hV hP).mpr ⟨J, S, hJc, hSJ, rfl⟩,
      Set.mem_biUnion (Finset.mem_insert_self i₀ J') (by simpa [S] using hpS₀)⟩

/-- Every valid partitioned access tree induces a nontrivial access structure. -/
theorem AccessTree.isNontrivialAccessStructure_of_isPartitioned {P : Type*} {T : AccessTree P}
    (hV : T.IsValid) (hP : T.IsPartitioned) :
    IsNontrivialAccessStructure T.toAccessStructure := by
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (AccessTree.leaves_ne_nil_of_isValid hV)
  obtain ⟨A, hA, _⟩ := exists_mem_toAccessStructure_of_mem_leaves hV hP hp
  exact ⟨T.isAccessStructure_toAccessStructure, ⟨A, hA⟩,
    fun hE ↦ T.not_satisfies_empty_of_isValid hV hE.prop⟩

/-- For every access tree `T`, `T.toAccessStructure` is a finite set of subsets of `P`. -/
theorem AccessTree.finite_toAccessStructure {P : Type*} (T : AccessTree P) :
    T.toAccessStructure.Finite :=
  (T.leaves.finite_toSet.powerset).subset fun _ hA ↦
    AccessTree.subset_leaves_of_mem_toAccessStructure hA

/-! ### Example 3: Two-level organizational access trees and Stellar-style quorum model -/

/-- Two-level organizational access tree over partitioned organization-member nodes
`Σ i : Fin r, Fin (b i)` with top threshold `t` and organization thresholds `z`. -/
@[expose] def twoLevelOrgTree {r : ℕ} (t : ℕ) (b z : Fin r → ℕ) :
    AccessTree (Σ i : Fin r, Fin (b i)) :=
  .gate t ((List.finRange r).map fun i ↦
    .gate (z i) ((List.finRange (b i)).map fun j ↦ .leaf ⟨i, j⟩))

/-- Every `twoLevelOrgTree` is balanced of depth `2`. -/
theorem twoLevelOrgTree_isBalanced {r : ℕ} (t : ℕ) (b z : Fin r → ℕ) :
    (twoLevelOrgTree t b z).IsBalanced 2 := by simp [twoLevelOrgTree]

/-- Whenever `1 ≤ t ≤ r` and `1 ≤ z i ≤ b i` for each organization `i`, `twoLevelOrgTree t b z` is
a full partitioned access tree on `Σ i : Fin r, Fin (b i)`. -/
theorem isFullPartitionedTree_twoLevelOrgTree {r : ℕ} {t : ℕ} {b z : Fin r → ℕ}
    (ht1 : 1 ≤ t) (htr : t ≤ r) (hz : ∀ i : Fin r, 1 ≤ z i ∧ z i ≤ b i) :
    IsFullPartitionedTree (twoLevelOrgTree t b z) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [twoLevelOrgTree, AccessTree.isValid_gate, List.length_map, List.length_finRange,
      List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨ht1, htr, fun i ↦ ⟨(hz i).1, (hz i).2, fun _ ↦ trivial⟩⟩
  · rw [AccessTree.isPartitioned_iff, twoLevelOrgTree, AccessTree.leaves_gate, List.flatMap_map]
    have hinner : ∀ i : Fin r,
        (AccessTree.gate (z i) ((List.finRange (b i)).map fun j ↦ .leaf ⟨i, j⟩)).leaves =
          (List.finRange (b i)).map fun j ↦ (⟨i, j⟩ : Σ k : Fin r, Fin (b k)) := fun i ↦ by
      rw [AccessTree.leaves_gate]
      induction List.finRange (b i) with
      | nil => rfl
      | cons j js ih =>
        rw [List.map_cons, List.flatMap_cons, AccessTree.leaves_leaf, List.singleton_append,
          ih, List.map_cons]
    simp_rw [hinner, List.nodup_flatMap]
    refine ⟨fun i _ ↦ (List.nodup_finRange (b i)).map fun j₁ j₂ hEq ↦
      eq_of_heq (Sigma.mk.inj_iff.mp hEq).2, ?_⟩
    refine (List.nodup_finRange r).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
    dsimp [Function.onFun]; rw [List.disjoint_left]; rintro ⟨k, _⟩ hk₁ hk₂
    rcases List.mem_map.mp hk₁ with ⟨_, _, hEq₁⟩
    rcases List.mem_map.mp hk₂ with ⟨_, _, hEq₂⟩
    exact hne ((Sigma.mk.inj_iff.mp hEq₁).1.trans (Sigma.mk.inj_iff.mp hEq₂).1.symm)
  · rintro ⟨i, j⟩
    simp only [twoLevelOrgTree, AccessTree.leaves_gate, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and, exists_exists_eq_and]
    exact ⟨i, ⟨j, by simp⟩⟩

/-- Concrete Stellar-style two-level organizational access tree with `4` organizations of sizes
`![3, 3, 5, 5]`, top threshold `3` (`> 2 / 3` of `4`), and inner strict-majority thresholds
`![2, 2, 3, 3]`. -/
@[expose] def stellarOrgTree : AccessTree (Σ i : Fin 4, Fin (![3, 3, 5, 5] i)) :=
  twoLevelOrgTree 3 ![3, 3, 5, 5] ![2, 2, 3, 3]

/-- Non-vacuity and structural properties of `stellarOrgTree`: balanced of depth `2`, full
partitioned over `16` total nodes, with strict two-thirds organizational quorum and strict
majority within every organization. -/
theorem stellarOrgTree_properties :
    IsFullPartitionedTree stellarOrgTree ∧ stellarOrgTree.IsBalanced 2 ∧
      stellarOrgTree.leaves.length = 16 ∧ 2 * 4 < 3 * 3 ∧
      ∀ i : Fin 4, (![3, 3, 5, 5] i) < 2 * (![2, 2, 3, 3] i) := by
  have hFP : IsFullPartitionedTree stellarOrgTree :=
    isFullPartitionedTree_twoLevelOrgTree (by omega) (by omega) (by decide)
  refine ⟨hFP, twoLevelOrgTree_isBalanced _ _ _, ?_, by omega, by decide⟩
  rw [hFP.length_leaves_eq_card]; decide

/-! ### Section 7.1: Uniform rational and integer fragment assignments -/

/-- Product of internal gate thresholds along the root-to-leaf path to the first occurrence of `p`
in `T` (`1` at a leaf). -/
@[expose] noncomputable def AccessTree.pathThresholdProd {P : Type*} : AccessTree P → P → ℕ
  | .leaf _, _ => 1
  | .gate t ts, p => t * pathThresholdProdList ts p
where
  /-- Selects `pathThresholdProd` on the first child subtree whose leaves contain `p`. -/
  pathThresholdProdList : List (AccessTree P) → P → ℕ
    | [], _ => 1
    | T :: ts, p => if p ∈ T.leaves then T.pathThresholdProd p else pathThresholdProdList ts p

/-- Every valid access tree has strictly positive `pathThresholdProd` at every node `p`. -/
theorem AccessTree.pathThresholdProd_pos {P : Type*} {T : AccessTree P}
    (hV : T.IsValid) (p : P) : 0 < T.pathThresholdProd p := by
  induction T using AccessTree.induct with
  | leaf _ => exact Nat.one_pos
  | gate t ts ih =>
    rw [isValid_gate] at hV; rcases hV with ⟨ht1, _, hVch⟩
    have hpos : ∀ us : List (AccessTree P), (∀ T' ∈ us, 0 < T'.pathThresholdProd p) →
        0 < pathThresholdProd.pathThresholdProdList us p := by
      intro us hus; induction us with
      | nil => exact Nat.one_pos
      | cons T₀ us' ihu =>
        simp only [pathThresholdProd.pathThresholdProdList]; split_ifs
        · exact hus T₀ List.mem_cons_self
        · exact ihu fun T' hT' ↦ hus T' (List.mem_cons_of_mem _ hT')
    exact Nat.mul_pos (by omega) (hpos ts fun T' hT' ↦ ih T' hT' (hVch T' hT'))

/-- Uniform rational fragment weight assigned to `p : P` by dividing `1` equally across `t` shares
at every threshold-`t` gate along `T`. -/
@[expose] noncomputable def uniformRatWeight {P : Type*} : AccessTree P → P → ℚ
  | .leaf q, p => @ite _ (p = q) (Classical.propDecidable _) 1 0
  | .gate t ts, p => (1 / (t : ℚ)) * uniformRatWeightList ts p
where
  /-- Sums `uniformRatWeight · p` across a list of child subtrees. -/
  uniformRatWeightList : List (AccessTree P) → P → ℚ
    | [], _ => 0
    | T :: ts, p => uniformRatWeight T p + uniformRatWeightList ts p

@[simp] theorem uniformRatWeight_leaf {P : Type*} (q p : P) :
    uniformRatWeight (.leaf q) p = @ite _ (p = q) (Classical.propDecidable _) 1 0 := rfl

@[simp] theorem uniformRatWeight_gate {P : Type*} (t : ℕ)
    (ts : List (AccessTree P)) (p : P) :
    uniformRatWeight (.gate t ts) p =
      (1 / (t : ℚ)) * ∑ i : Fin ts.length, uniformRatWeight ts[i] p := by
  suffices uniformRatWeight.uniformRatWeightList ts p =
      ∑ i : Fin ts.length, uniformRatWeight ts[i] p by rw [uniformRatWeight, this]
  induction ts with
  | nil => simp [uniformRatWeight.uniformRatWeightList]
  | cons T ts ih =>
    rw [uniformRatWeight.uniformRatWeightList, ih]
    exact (Fin.sum_univ_succ fun i : Fin (ts.length + 1) ↦ uniformRatWeight (T :: ts)[i] p).symm

/-- Uniform rational weights are nonnegative at every node. -/
theorem uniformRatWeight_nonneg {P : Type*} (T : AccessTree P) (p : P) :
    0 ≤ uniformRatWeight T p := by
  induction T using AccessTree.induct with
  | leaf _ => simp only [uniformRatWeight_leaf]; split_ifs <;> norm_num
  | gate t ts ih =>
    rw [uniformRatWeight_gate]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ih ts[i] (List.getElem_mem _))

/-- Nodes absent from `T.leaves` receive zero uniform rational weight. -/
theorem uniformRatWeight_eq_zero_of_not_mem_leaves {P : Type*} {T : AccessTree P}
    {p : P} (hp : p ∉ T.leaves) : uniformRatWeight T p = 0 := by
  induction T using AccessTree.induct with
  | leaf q => rw [AccessTree.leaves_leaf, List.mem_singleton] at hp; simp [hp]
  | gate t ts ih =>
    rw [AccessTree.leaves_gate, List.mem_flatMap] at hp; push Not at hp
    have h0 : (∑ i : Fin ts.length, uniformRatWeight ts[i] p) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ih ts[i] (List.getElem_mem _) (hp ts[i] (List.getElem_mem _))
    rw [uniformRatWeight_gate, h0, mul_zero]

private lemma pathThresholdProdList_eq_getElem {P : Type*}
    {ts : List (AccessTree P)} (hnd : (ts.flatMap AccessTree.leaves).Nodup)
    {i : Fin ts.length} {p : P} (hp : p ∈ ts[i].leaves) :
    AccessTree.pathThresholdProd.pathThresholdProdList ts p = ts[i].pathThresholdProd p := by
  induction ts with
  | nil => exact Fin.elim0 i
  | cons T₀ ts' ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    revert hp; refine Fin.cases ?_ ?_ i
    · intro hp₀
      have hp₀' : p ∈ T₀.leaves := hp₀
      simp [AccessTree.pathThresholdProd.pathThresholdProdList, hp₀']
    · intro j hpj
      have hpj' : p ∈ ts'[j].leaves := hpj
      have hnot₀ : p ∉ T₀.leaves := fun hp₀ ↦
        hnd.2.2 p hp₀ p (List.mem_flatMap.mpr ⟨ts'[j], List.getElem_mem _, hpj'⟩) rfl
      simp only [AccessTree.pathThresholdProd.pathThresholdProdList, hnot₀, ↓reduceIte]
      exact ih hnd.2.1 hpj'

/-- On any partitioned access tree `T`, the uniform weight of each leaf `p ∈ T.leaves` equals the
unit fraction `1 / (T.pathThresholdProd p : ℚ)`. -/
theorem uniformRatWeight_eq_one_div_pathProd {P : Type*} {T : AccessTree P}
    (hP : T.IsPartitioned) {p : P} (hp : p ∈ T.leaves) :
    uniformRatWeight T p = 1 / (T.pathThresholdProd p : ℚ) := by
  induction T using AccessTree.induct with
  | leaf q =>
    rw [AccessTree.leaves_leaf, List.mem_singleton] at hp; subst hp
    simp [AccessTree.pathThresholdProd]
  | gate t ts ih =>
    rw [AccessTree.leaves_gate, List.mem_flatMap] at hp
    rcases hp with ⟨T₀, hT₀, hp₀⟩
    rcases List.mem_iff_getElem.mp hT₀ with ⟨n₀, hn₀, rfl⟩
    let i₀ : Fin ts.length := ⟨n₀, hn₀⟩
    have hsum : (∑ i : Fin ts.length, uniformRatWeight ts[i] p) = uniformRatWeight ts[i₀] p := by
      refine Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      exact uniformRatWeight_eq_zero_of_not_mem_leaves fun hpi ↦
        Set.disjoint_left.mp (hP.disjoint_leaves_of_ne hne) hpi hp₀
    have hnd : (ts.flatMap AccessTree.leaves).Nodup := by
      rwa [AccessTree.isPartitioned_iff, AccessTree.leaves_gate] at hP
    have hpath : (AccessTree.gate t ts).pathThresholdProd p =
        t * ts[i₀].pathThresholdProd p := by
      rw [AccessTree.pathThresholdProd, pathThresholdProdList_eq_getElem hnd (i := i₀) hp₀]
    rw [uniformRatWeight_gate, hsum,
      ih ts[i₀] (List.getElem_mem _) (hP.of_mem_children (List.getElem_mem _)) hp₀,
      hpath, Nat.cast_mul, one_div_mul_one_div]

/-- For a valid partitioned access tree `T`, the reduced denominator `(uniformRatWeight T p).den`
at every leaf `p ∈ T.leaves` equals `T.pathThresholdProd p`. -/
theorem den_uniformRatWeight_eq_pathProd {P : Type*} {T : AccessTree P}
    (hV : T.IsValid) (hP : T.IsPartitioned) {p : P} (hp : p ∈ T.leaves) :
    (uniformRatWeight T p).den = T.pathThresholdProd p := by
  let d := T.pathThresholdProd p
  have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (T.pathThresholdProd_pos hV p).ne'
  have hEq : uniformRatWeight T p = Rat.divInt 1 d := by
    rw [uniformRatWeight_eq_one_div_pathProd hP hp, Rat.divInt_eq_div, Int.cast_one,
      Int.cast_natCast]
  rw [hEq, Rat.den_divInt]; simp only [hd0, ↓reduceIte, Int.natAbs_natCast]
  change d / Nat.gcd d 1 = d; rw [Nat.gcd_one_right, Nat.div_one]

/-- Exact unit-sum identity: on a valid partitioned access tree `T`, every minimal access set
`A ∈ T.toAccessStructure` has total uniform rational weight equal to `1`. -/
theorem sum_uniformRatWeight_eq_one_of_mem {P : Type*} [Fintype P]
    {T : AccessTree P} (hV : T.IsValid) (hP : T.IsPartitioned) {A : Set P}
    (hA : A ∈ T.toAccessStructure) :
    (∑ p : P, if p ∈ A then uniformRatWeight T p else 0) = 1 := by
  induction T using AccessTree.induct generalizing A with
  | leaf q =>
    classical
    rw [AccessTree.toAccessStructure_leaf, Set.mem_singleton_iff] at hA; subst hA
    have hq : (∑ p : P, if p = q then (1 : ℚ) else 0) = 1 := by simp
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hq
    by_cases hp : p = q <;> simp [hp]
  | gate t ts ih =>
    obtain ⟨J, S, hJc, hSJ, rfl⟩ :=
      (mem_toAccessStructure_gate_iff_of_isPartitioned hV hP).mp hA
    rw [AccessTree.isValid_gate] at hV; rcases hV with ⟨ht1, _, hVch⟩
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ p : P,
        (if p ∈ ⋃ i ∈ J, S i then uniformRatWeight (.gate t ts) p else 0) =
          (1 / (t : ℚ)) * ∑ k : Fin ts.length,
            if p ∈ ⋃ i ∈ J, S i then uniformRatWeight ts[k] p else 0 := fun p ↦ by
      by_cases hp : p ∈ ⋃ i ∈ J, S i <;> simp [hp, uniformRatWeight_gate]
    simp_rw [hterm]; rw [← Finset.mul_sum, Finset.sum_comm]
    have hchild : ∀ k : Fin ts.length,
        (∑ p : P, if p ∈ ⋃ i ∈ J, S i then uniformRatWeight ts[k] p else 0) =
          if k ∈ J then 1 else 0 := fun k ↦ by
      by_cases hk : k ∈ J
      · simp only [hk, ↓reduceIte]
        have hcongr : (∑ p : P, if p ∈ ⋃ i ∈ J, S i then uniformRatWeight ts[k] p else 0) =
            ∑ p : P, if p ∈ S k then uniformRatWeight ts[k] p else 0 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hpk : p ∈ ts[k].leaves
          · have hiff : (p ∈ ⋃ i ∈ J, S i) ↔ p ∈ S k := by
              refine ⟨fun hpU ↦ ?_, fun hpS ↦ Set.mem_biUnion hk hpS⟩
              rcases Set.mem_iUnion₂.mp hpU with ⟨i, hiJ, hpi⟩
              by_cases hik : i = k
              · exact hik ▸ hpi
              · exact False.elim (Set.disjoint_left.mp (hP.disjoint_leaves_of_ne hik)
                  (AccessTree.subset_leaves_of_mem_toAccessStructure (hSJ i hiJ) hpi) hpk)
            by_cases hpS : p ∈ S k
            · have hpU : p ∈ ⋃ i ∈ J, S i := hiff.mpr hpS; simp [hpU, hpS]
            · have hpU : p ∉ ⋃ i ∈ J, S i := mt hiff.mp hpS; simp [hpU, hpS]
          · rw [uniformRatWeight_eq_zero_of_not_mem_leaves hpk]; split_ifs <;> rfl
        rw [hcongr]
        exact ih ts[k] (List.getElem_mem _) (hVch ts[k] (List.getElem_mem _))
          (hP.of_mem_children (List.getElem_mem _)) (hSJ k hk)
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hpk : p ∈ ts[k].leaves
        · have hpnot : p ∉ ⋃ i ∈ J, S i := fun hpU ↦ by
            rcases Set.mem_iUnion₂.mp hpU with ⟨i, hiJ, hpi⟩
            have hik : i ≠ k := by rintro rfl; exact hk hiJ
            exact Set.disjoint_left.mp (hP.disjoint_leaves_of_ne hik)
              (AccessTree.subset_leaves_of_mem_toAccessStructure (hSJ i hiJ) hpi) hpk
          simp [hpnot]
        · rw [uniformRatWeight_eq_zero_of_not_mem_leaves hpk]; split_ifs <;> rfl
    simp_rw [hchild]; simp [hJc, ht0]

/-- Uniform rational weights satisfy `IsLppFeasible T.toAccessStructure` on any valid partitioned
access tree `T`. -/
theorem isLppFeasible_uniformRatWeight {P : Type*} [Fintype P] {T : AccessTree P}
    (hV : T.IsValid) (hP : T.IsPartitioned) :
    IsLppFeasible T.toAccessStructure (uniformRatWeight T) :=
  isLppFeasible_iff.mpr ⟨fun _ hA ↦ (sum_uniformRatWeight_eq_one_of_mem hV hP hA).symm.le,
    uniformRatWeight_nonneg T⟩

/-- Explicit ancestor-product formula for the integer fragment count assigned to leaf `p`:
`lppFragCount (uniformRatWeight T) p = lppDim (uniformRatWeight T) / T.pathThresholdProd p`. -/
theorem lppFragCount_uniformRatWeight_eq_div_pathProd {P : Type*} [Fintype P]
    {T : AccessTree P} (hV : T.IsValid) (hP : T.IsPartitioned) {p : P} (hp : p ∈ T.leaves) :
    lppFragCount (uniformRatWeight T) p =
      lppDim (uniformRatWeight T) / T.pathThresholdProd p := by
  have hdvd : T.pathThresholdProd p ∣ lppDim (uniformRatWeight T) :=
    den_uniformRatWeight_eq_pathProd hV hP hp ▸ den_dvd_lppDim (uniformRatWeight T) p
  have hd0 : (T.pathThresholdProd p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (T.pathThresholdProd_pos hV p).ne'
  have hQ : (lppFragCount (uniformRatWeight T) p : ℚ) =
      ((lppDim (uniformRatWeight T) / T.pathThresholdProd p : ℕ) : ℚ) := by
    rw [cast_lppFragCount_rat (uniformRatWeight_nonneg T p),
      uniformRatWeight_eq_one_div_pathProd hP hp, Nat.cast_div hdvd hd0, one_div_mul_eq_div]
  exact_mod_cast hQ

/-- Under the uniform integer assignment, every minimal access set `A ∈ T.toAccessStructure` holds
the exact reconstruction threshold `lppDim (uniformRatWeight T)` of base fragments. -/
theorem sum_lppFragCount_uniformRatWeight_eq_lppDim {P : Type*} [Fintype P]
    {T : AccessTree P} (hV : T.IsValid) (hP : T.IsPartitioned) {A : Set P}
    (hA : A ∈ T.toAccessStructure) :
    (∑ p : P, if p ∈ A then lppFragCount (uniformRatWeight T) p else 0) =
      lppDim (uniformRatWeight T) := by
  have hQ : ((∑ p : P, if p ∈ A then lppFragCount (uniformRatWeight T) p else 0 : ℕ) : ℚ) =
      (lppDim (uniformRatWeight T) : ℚ) := by
    rw [Nat.cast_sum]
    have hcongr : (∑ p : P, ((if p ∈ A then lppFragCount (uniformRatWeight T) p
        else 0 : ℕ) : ℚ)) =
        (∑ p : P, if p ∈ A then uniformRatWeight T p else 0) *
          (lppDim (uniformRatWeight T) : ℚ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p ∈ A <;> simp [hp, cast_lppFragCount_rat (uniformRatWeight_nonneg T p)]
    rw [hcongr, sum_uniformRatWeight_eq_one_of_mem hV hP hA, one_mul]
  exact_mod_cast hQ

/-- Strict-reduction insufficiency: reducing any active leaf's fragment count strictly below
`lppFragCount (uniformRatWeight T) p₀` while not increasing any other node's count leaves some
minimal access set with strictly fewer than `lppDim (uniformRatWeight T)` fragments, violating
completeness for every `[m, lppDim (uniformRatWeight T)]`-linear monotone erasure code. -/
theorem exists_sum_lt_lppDim_of_lt_uniform {P : Type*} [Fintype P]
    {T : AccessTree P} (hV : T.IsValid) (hP : T.IsPartitioned) {h : P → ℕ}
    (hle : ∀ p : P, h p ≤ lppFragCount (uniformRatWeight T) p)
    {p₀ : P} (hp₀ : p₀ ∈ T.leaves) (hlt : h p₀ < lppFragCount (uniformRatWeight T) p₀) :
    (∃ A ∈ T.toAccessStructure,
      (∑ p : P, if p ∈ A then h p else 0) < lppDim (uniformRatWeight T)) ∧
      ∀ {F : Type*} [Field F] {m : ℕ}
        (C : LinearMonotoneErasureCode F P (lppDim (uniformRatWeight T)) m),
        (∀ p : P, C.fragSize p = h p) → ¬ C.IsComplete T.toAccessStructure := by
  obtain ⟨A, hA, hp₀A⟩ := exists_mem_toAccessStructure_of_mem_leaves hV hP hp₀
  have hsum_lt : (∑ p : P, if p ∈ A then h p else 0) < lppDim (uniformRatWeight T) := by
    rw [← sum_lppFragCount_uniformRatWeight_eq_lppDim hV hP hA]
    refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, by simp [hp₀A, hlt]⟩
    by_cases hp : p ∈ A <;> simp [hp, hle p]
  refine ⟨⟨A, hA, hsum_lt⟩, fun C hfrag hcomp ↦ ?_⟩
  have hge := C.k_le_sum_fragSize_of_isSufficient
    ((C.isComplete_iff_forall_isSufficient _).mp hcomp A hA)
  simp_rw [hfrag] at hge; omega

/-! ### Example 4: Suboptimality of uniform assignment on a two-level partitioned tree -/

/-- Two-level partitioned access tree `Θ_2^3(Θ_1^1(a), Θ_1^1(b), Θ_1^3(c, d, e))` on
`Example1Node` demonstrating that uniform fragment assignment need not minimize overhead. -/
@[expose] def example4Tree : AccessTree Example1Node :=
  .gate 2 [.gate 1 [.leaf .a], .gate 1 [.leaf .b], .gate 1 [.leaf .c, .leaf .d, .leaf .e]]

/-- Reduced access tree `Θ_1^2(Θ_1^1(a), Θ_1^1(b))` obtained by disregarding `{c, d, e}`. -/
@[expose] def example4ReducedTree : AccessTree Example1Node :=
  .gate 1 [.gate 1 [.leaf .a], .gate 1 [.leaf .b]]

/-- `example4Tree` is a balanced depth-`2` full partitioned access tree on `Example1Node`. -/
theorem example4Tree_structural :
    IsFullPartitionedTree example4Tree ∧ example4Tree.IsBalanced 2 :=
  ⟨⟨by simp [example4Tree], by rw [AccessTree.isPartitioned_iff]; decide,
    fun p ↦ by cases p <;> decide⟩, by simp [example4Tree]⟩

/-- `example4ReducedTree` is valid, partitioned, and balanced of depth `2`. -/
theorem example4ReducedTree_structural :
    example4ReducedTree.IsValid ∧ example4ReducedTree.IsPartitioned ∧
      example4ReducedTree.IsBalanced 2 :=
  ⟨by simp [example4ReducedTree], by rw [AccessTree.isPartitioned_iff]; decide,
    by simp [example4ReducedTree]⟩

/-- Under uniform assignment on `example4Tree`, every node receives weight `1 / 2`, yielding
`lppDim = 2`, `lppTotalFrags = 5`, and uniform code overhead `3 / 2`. -/
theorem example4Tree_uniform_parameters :
    (∀ p : Example1Node, uniformRatWeight example4Tree p = 1 / 2) ∧
      lppDim (uniformRatWeight example4Tree) = 2 ∧
      (∀ p : Example1Node, lppFragCount (uniformRatWeight example4Tree) p = 1) ∧
      lppTotalFrags (uniformRatWeight example4Tree) = 5 ∧
      (lppOptimalCode
        (isLppFeasible_uniformRatWeight example4Tree_structural.1.isValid
          example4Tree_structural.1.isPartitioned)
        (example4Tree.isNontrivialAccessStructure_of_isPartitioned
          example4Tree_structural.1.isValid
          example4Tree_structural.1.isPartitioned).nonempty).overhead = (3 : ℝ) / 2 := by
  have hw : ∀ p : Example1Node, uniformRatWeight example4Tree p = 1 / 2 := fun p ↦ by
    dsimp only [example4Tree, uniformRatWeight, uniformRatWeight.uniformRatWeightList]
    cases p <;> norm_num
  have hdim : lppDim (uniformRatWeight example4Tree) = 2 := by
    refine Nat.dvd_antisymm (Finset.lcm_dvd fun p _ ↦ by rw [hw p]; norm_num) ?_
    have h2 : (uniformRatWeight example4Tree .a).den = 2 := by rw [hw .a]; norm_num
    exact h2 ▸ den_dvd_lppDim (uniformRatWeight example4Tree) .a
  have hfrag :
      ∀ p : Example1Node, lppFragCount (uniformRatWeight example4Tree) p = 1 := fun p ↦ by
    have hQ : (lppFragCount (uniformRatWeight example4Tree) p : ℚ) = 1 := by
      rw [cast_lppFragCount_rat (uniformRatWeight_nonneg example4Tree p), hw p, hdim]; norm_num
    exact_mod_cast hQ
  have htot : lppTotalFrags (uniformRatWeight example4Tree) = 5 := by
    have hQ : (lppTotalFrags (uniformRatWeight example4Tree) : ℚ) = 5 := by
      rw [cast_lppTotalFrags_rat (uniformRatWeight_nonneg example4Tree), sum_example1Node]
      simp [hw, hdim]; norm_num
    exact_mod_cast hQ
  refine ⟨hw, hdim, hfrag, htot, ?_⟩
  rw [lppOptimalCode_overhead, sum_example1Node]; simp [hw]; norm_num

/-- Explicit minimal access structure `{{a}, {b}}` of `example4ReducedTree`. -/
@[simp] theorem example4ReducedTree_toAccessStructure :
    example4ReducedTree.toAccessStructure = {{Example1Node.a}, {Example1Node.b}} := by
  have hA :
      IsAccessStructure ({{Example1Node.a}, {Example1Node.b}} : Set (Set Example1Node)) := by
    intro A₁ h₁ A₂ h₂ hne hsub
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact absurd rfl hne
    · cases hsub (Set.mem_singleton Example1Node.a)
    · cases hsub (Set.mem_singleton Example1Node.b)
    · exact absurd rfl hne
  have hSat : example4ReducedTree.Satisfies = SatisfiesAccessStructure
      ({{Example1Node.a}, {Example1Node.b}} : Set (Set Example1Node)) := by
    funext S; apply propext
    rw [satisfiesAccessStructure_iff]
    simp only [example4ReducedTree, AccessTree.satisfies_gate_one, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_or_imp, AccessTree.satisfies_leaf,
      Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_left, Set.singleton_subset_iff]
  ext A
  rw [AccessTree.mem_toAccessStructure, hSat]
  exact hA.minimal_satisfiesAccessStructure_iff

/-- Strict-subset refinement: for every minimal access set `A ∈ example4Tree.toAccessStructure`,
there exists `A₀ ∈ example4ReducedTree.toAccessStructure` (`= {{a}, {b}}`) with `A₀ ⊂ A`. -/
theorem example4_ssubset_refinement {A : Set Example1Node}
    (hA : A ∈ example4Tree.toAccessStructure) :
    ∃ A₀ ∈ example4ReducedTree.toAccessStructure, A₀ ⊂ A := by
  have hP := example4Tree_structural.1.isPartitioned
  obtain ⟨J, S, hJc, hSJ, rfl⟩ :=
    (mem_toAccessStructure_gate_iff_of_isPartitioned example4Tree_structural.1.isValid hP).mp hA
  let ts : List (AccessTree Example1Node) :=
    [.gate 1 [.leaf .a], .gate 1 [.leaf .b], .gate 1 [.leaf .c, .leaf .d, .leaf .e]]
  have hts0 : ts[0].toAccessStructure = {{Example1Node.a}} := by
    change ((AccessTree.leaf Example1Node.a).padToDepth 1).toAccessStructure = _
    rw [AccessTree.toAccessStructure_padToDepth, AccessTree.toAccessStructure_leaf]
  have hts1 : ts[1].toAccessStructure = {{Example1Node.b}} := by
    change ((AccessTree.leaf Example1Node.b).padToDepth 1).toAccessStructure = _
    rw [AccessTree.toAccessStructure_padToDepth, AccessTree.toAccessStructure_leaf]
  have h01 : (0 : Fin 3) ∈ J ∨ (1 : Fin 3) ∈ J := by
    by_contra hnot; push Not at hnot
    have hle := Finset.card_le_card (s := J) (t := ({2} : Finset (Fin 3))) fun i hi ↦ by
      fin_cases i
      · exact absurd hi hnot.1
      · exact absurd hi hnot.2
      · simp
    simp [hJc] at hle
  have hssub : ∀ (i₀ : Fin 3) (p₀ : Example1Node), i₀ ∈ J → S i₀ = {p₀} →
      ({p₀} : Set Example1Node) ⊂ ⋃ i ∈ J, S i := fun i₀ p₀ hi₀ hSi₀ ↦ by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨hSi₀ ▸ Set.subset_biUnion_of_mem hi₀, fun hEq ↦ ?_⟩
    have hpos : 0 < (J.erase i₀).card := by rw [Finset.card_erase_of_mem hi₀, hJc]; omega
    obtain ⟨j, hjE⟩ := Finset.card_pos.mp hpos
    obtain ⟨hjne, hjJ⟩ := Finset.mem_erase.mp hjE
    have hVj : ts[j].IsValid := by fin_cases j <;> simp [ts]
    obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr fun h0 ↦
      AccessTree.not_satisfies_empty_of_isValid hVj (h0 ▸ (hSJ j hjJ).prop)
    have hqp₀ : q = p₀ := Set.mem_singleton_iff.mp (hEq ▸ Set.mem_biUnion hjJ hq)
    exact Set.disjoint_left.mp (hP.disjoint_leaves_of_ne hjne)
      (AccessTree.subset_leaves_of_mem_toAccessStructure (hSJ j hjJ) hq)
      (hqp₀ ▸ AccessTree.subset_leaves_of_mem_toAccessStructure (hSJ i₀ hi₀)
        (hSi₀ ▸ Set.mem_singleton p₀))
  rw [example4ReducedTree_toAccessStructure]
  rcases h01 with h0 | h1
  · have hS0 : S 0 ∈ ts[0].toAccessStructure := hSJ 0 h0
    rw [hts0, Set.mem_singleton_iff] at hS0
    exact ⟨{Example1Node.a}, Or.inl rfl, hssub 0 .a h0 hS0⟩
  · have hS1 : S 1 ∈ ts[1].toAccessStructure := hSJ 1 h1
    rw [hts1, Set.mem_singleton_iff] at hS1
    exact ⟨{Example1Node.b}, Or.inr (Set.mem_singleton _), hssub 1 .b h1 hS1⟩

/-- Applying uniform assignment to `example4ReducedTree` assigns `(1, 1, 0, 0, 0)` (`k = 1`,
`m = 2`) and produces a `[2, 1]`-linear monotone erasure code complete for
`example4Tree.toAccessStructure` with overhead `1 < 3 / 2`. -/
theorem exists_example4_reduced_code_lt_uniform :
    let y₀ := uniformRatWeight example4ReducedTree
    y₀ .a = 1 ∧ y₀ .b = 1 ∧ y₀ .c = 0 ∧ y₀ .d = 0 ∧ y₀ .e = 0 ∧
      lppDim y₀ = 1 ∧ lppTotalFrags y₀ = 2 ∧
      ∃ C₀ : LinearMonotoneErasureCode (ZMod 2) Example1Node 1 2,
        C₀.fragSize .a = 1 ∧ C₀.fragSize .b = 1 ∧
        C₀.fragSize .c = 0 ∧ C₀.fragSize .d = 0 ∧ C₀.fragSize .e = 0 ∧
        C₀.IsComplete example4ReducedTree.toAccessStructure ∧
        C₀.IsComplete example4Tree.toAccessStructure ∧
        C₀.overhead = 1 ∧ C₀.overhead < (3 : ℝ) / 2 := by
  intro y₀
  have hy_val : y₀ .a = 1 ∧ y₀ .b = 1 ∧ y₀ .c = 0 ∧ y₀ .d = 0 ∧ y₀ .e = 0 := by
    dsimp only [y₀, example4ReducedTree, uniformRatWeight, uniformRatWeight.uniformRatWeightList]
    norm_num
  have hdim : lppDim y₀ = 1 := Nat.dvd_antisymm (Finset.lcm_dvd fun p _ ↦ by
    cases p <;> simp [hy_val.1, hy_val.2.1, hy_val.2.2.1, hy_val.2.2.2.1, hy_val.2.2.2.2])
    (Nat.one_dvd _)
  have hnonneg : ∀ p : Example1Node, 0 ≤ y₀ p := uniformRatWeight_nonneg _
  have hfrag : lppFragCount y₀ .a = 1 ∧ lppFragCount y₀ .b = 1 ∧ lppFragCount y₀ .c = 0 ∧
      lppFragCount y₀ .d = 0 ∧ lppFragCount y₀ .e = 0 := by
    have h_eq : ∀ p : Example1Node, (lppFragCount y₀ p : ℚ) = y₀ p := fun p ↦ by
      rw [cast_lppFragCount_rat (hnonneg p), hdim]; simp
    exact ⟨by exact_mod_cast (h_eq .a).trans hy_val.1,
      by exact_mod_cast (h_eq .b).trans hy_val.2.1,
      by exact_mod_cast (h_eq .c).trans hy_val.2.2.1,
      by exact_mod_cast (h_eq .d).trans hy_val.2.2.2.1,
      by exact_mod_cast (h_eq .e).trans hy_val.2.2.2.2⟩
  have htot : lppTotalFrags y₀ = 2 := by
    have hQ : (lppTotalFrags y₀ : ℚ) = 2 := by
      rw [cast_lppTotalFrags_rat hnonneg, sum_example1Node, hdim, hy_val.1, hy_val.2.1,
        hy_val.2.2.1, hy_val.2.2.2.1, hy_val.2.2.2.2]; norm_num
    exact_mod_cast hQ
  refine ⟨hy_val.1, hy_val.2.1, hy_val.2.2.1, hy_val.2.2.2.1, hy_val.2.2.2.2, hdim, htot, ?_⟩
  let h : Example1Node → ℕ := lppFragCount y₀
  let e2 : Fin 2 ≃ Fin (∑ p : Example1Node, h p) := finCongr htot.symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let α : Fin 2 ↪ ZMod 2 := ⟨fun i ↦ (i.1 : ZMod 2), fun i j hij ↦ Fin.ext <| by
    have hv := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at hv⟩
  let φ : Fin 2 → Example1Node := fun j ↦ blockColAssign h (e2 j)
  let C : LinearMonotoneErasureCode (ZMod 2) Example1Node 1 2 :=
    reedSolomonLinearCode (by omega) α φ
  have hCfrag : ∀ p : Example1Node, C.fragSize p = h p := fun p ↦ by
    rw [LinearMonotoneErasureCode.fragSize_def]
    refine (Nat.card_congr ⟨fun j ↦ ⟨e2 j.1, j.2⟩,
      fun j ↦ ⟨e2.symm j.1, by
        change blockColAssign h (e2 (e2.symm j.1)) = p
        rw [e2.apply_symm_apply]; exact j.2⟩,
      fun j ↦ Subtype.ext (e2.symm_apply_apply j.1),
      fun j ↦ Subtype.ext (e2.apply_symm_apply j.1)⟩).trans (card_blockColAssign_eq h p)
  have hRedComp : C.IsComplete example4ReducedTree.toAccessStructure := by
    rw [C.isComplete_iff_forall_isSufficient]; intro A hA
    rw [isSufficient_reedSolomonLinearCode_iff (by omega) (by omega) α φ A, ← Nat.card_coe_set_eq]
    change 1 ≤ Nat.card {j : Fin 2 // C.colAssign j ∈ A}
    rw [C.card_cols_eq_sum_fragSize A]; simp_rw [hCfrag]
    have h1 := lppDim_le_sum_lppFragCount (isLppFeasible_uniformRatWeight
      example4ReducedTree_structural.1 example4ReducedTree_structural.2.1) hA
    rwa [hdim] at h1
  have hFullComp : C.IsComplete example4Tree.toAccessStructure := by
    rw [C.isComplete_iff_forall_isSufficient]; intro A hA
    obtain ⟨A₀, hA₀, hssub⟩ := example4_ssubset_refinement hA
    exact LinearMonotoneErasureCode.IsSufficient.mono hssub.subset
      ((C.isComplete_iff_forall_isSufficient _).mp hRedComp A₀ hA₀)
  have hov : C.overhead = 1 := by rw [LinearMonotoneErasureCode.overhead_def]; norm_num
  exact ⟨C, (hCfrag .a).trans hfrag.1, (hCfrag .b).trans hfrag.2.1,
    (hCfrag .c).trans hfrag.2.2.1, (hCfrag .d).trans hfrag.2.2.2.1,
    (hCfrag .e).trans hfrag.2.2.2.2, hRedComp, hFullComp, hov, by linarith⟩

/-- Uniform rational weights do not satisfy `IsLppOptimal` on `example4Tree.toAccessStructure`. -/
theorem not_isLppOptimal_uniformRatWeight_example4Tree :
    ¬ IsLppOptimal example4Tree.toAccessStructure (uniformRatWeight example4Tree) := by
  intro hy
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, -, -, -, -, -, C₀, -, -, -, -, -, -, hComp, hov, _⟩ :=
    exists_example4_reduced_code_lt_uniform
  have hle := sum_sub_one_le_overhead_of_isLppOptimal hy C₀ (by omega) hComp
  have hw := example4Tree_uniform_parameters.1
  have hsum : (∑ p : Example1Node, (uniformRatWeight example4Tree p : ℝ)) - 1 = (3 : ℝ) / 2 := by
    rw [sum_example1Node]; simp [hw]; norm_num
  linarith

end Papers.arxiv_2605_22426

end
