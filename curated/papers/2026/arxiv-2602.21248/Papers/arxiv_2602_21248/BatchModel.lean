module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linus Baumgärtner, Adil Chhabra, Marcelo
   Fonseca Faraj, Christian Schulz, "BuffCut: Prioritized Buffered Streaming Graph
   Partitioning", arXiv:2602.21248, https://arxiv.org/abs/2602.21248. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21248.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Ring

/-!
# Section 3.4: Batch Model Graph and Cut-Equivalence Theorem (arXiv:2602.21248)

This module formalizes the compact batch model graph `G_B` constructed in Section 3.4
(`sec:multilevel`, `main.tex:401-405`) of *BuffCut: Prioritized Buffered Streaming Graph
Partitioning* (`arXiv:2602.21248`) and proves that partitioning `G_B` with auxiliary block anchors
pinned to their respective blocks is mathematically equivalent to minimizing the exact increase
in global edge cut.

## Main definitions

* `Papers.arxiv_2602_21248.BatchVertex`: vertex set `B ⊕ Fin k` consisting of the active batch
  nodes together with `k` auxiliary block anchor nodes `a_1, …, a_k` (`main.tex:403`).
* `Papers.arxiv_2602_21248.batchModelWeight`: symmetric edge weight matrix on `G_B` combining
  internal batch edges with auxiliary edges `(v, a_i)` of weight `∑_{u ∈ V_i} ω(v, u)`
  (`main.tex:404`).
* `Papers.arxiv_2602_21248.extendAssign`, `pinAnchors`: extending a partial global assignment
  by a batch assignment `π : {v // v ∈ B} → Fin k` and pinning anchors `a_i ↦ i`.
* `Papers.arxiv_2602_21248.partialEdgeCutWeight`, `modelEdgeCutWeight`: global edge cut of a
  partial assignment and edge cut of the batch model graph via `Cslib.WeightedCut.cutWeight`.

## Main results

* `Papers.arxiv_2602_21248.card_batchVertex`: `|V(G_B)| = |B| + k`.
* `Papers.arxiv_2602_21248.batchModelWeight_aux_pos_iff`,
  `batchModelWeight_unit_aux_eq_card`: an auxiliary edge `(v, a_i)` exists iff `v` has a neighbor
  in block `i`, with unit-weighted weight equal to `|N(v) ∩ V_i|` (`main.tex:404`).
* `Papers.arxiv_2602_21248.partialEdgeCutWeight_total`: agrees with `edgeCutWeight` on total
  assignments.
* `Papers.arxiv_2602_21248.batch_cut_increment_eq_model_cut`: exact cut-increment equivalence
  `cut(assign') - cut(assign) = modelCut(G_B, pinAnchors π)`.
* `Papers.arxiv_2602_21248.batch_optimal_partition_iff`: optimality equivalence for batch-wise
  partitioning.
* `Papers.arxiv_2602_21248.setNodeWeight_partialBlock_extendAssign`: exact additive update of
  block weights for balance preservation.
-/

public section

namespace Papers.arxiv_2602_21248

section BatchVertexDefs

variable {V : Type*}

/-- Vertex set `B ⊕ Fin k` of the batch model graph `G_B`: the active batch vertices together
with `k` auxiliary anchor nodes `a_0, …, a_{k-1}` representing the blocks (Section 3.4,
`main.tex:403`). -/
abbrev BatchVertex (B : Finset V) (k : ℕ) :=
  {v : V // v ∈ B} ⊕ Fin k

/-- The batch model graph has `|B| + k` vertices (`main.tex:403`). -/
theorem card_batchVertex (B : Finset V) (k : ℕ) :
    Fintype.card (BatchVertex B k) = B.card + k := by
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]

/-- Pin each auxiliary anchor `a_i` to block `i` while assigning batch nodes by `π`
(`main.tex:403`). -/
def pinAnchors {B : Finset V} {k : ℕ} (π : {v : V // v ∈ B} → Fin k) :
    BatchVertex B k → Fin k :=
  Sum.elim π id

end BatchVertexDefs

section BatchModelWeightDefs

variable {V : Type*} [Fintype V]

/-- Edge weight matrix of the batch model graph `G_B` (Section 3.4, `main.tex:403-404`):
internal edges on `B` retain their weights `ω(u, v)`, each auxiliary edge `(v, a_i)` carries weight
`∑_{u ∈ V_i} ω(v, u)` (equal to `|N(v) ∩ V_i|` in unit-weighted graphs), and no edges join
auxiliary anchors. -/
def batchModelWeight (WG : WeightedGraph V) {k : ℕ} (assign : V → Option (Fin k))
    (B : Finset V) : BatchVertex B k → BatchVertex B k → ℝ
  | .inl u, .inl v => WG.edgeWeight u.1 v.1
  | .inl v, .inr i => ∑ u ∈ partialBlock assign i, WG.edgeWeight v.1 u
  | .inr i, .inl v => ∑ u ∈ partialBlock assign i, WG.edgeWeight v.1 u
  | .inr _, .inr _ => 0

/-- `batchModelWeight` is symmetric. -/
theorem batchModelWeight_symm (WG : WeightedGraph V) {k : ℕ} (assign : V → Option (Fin k))
    (B : Finset V) (x y : BatchVertex B k) :
    batchModelWeight WG assign B x y = batchModelWeight WG assign B y x := by
  cases x <;> cases y
  · exact WG.edgeWeight_symm _ _
  · rfl
  · rfl
  · rfl

/-- `batchModelWeight` has zero diagonal (loopless). -/
@[simp]
theorem batchModelWeight_self (WG : WeightedGraph V) {k : ℕ} (assign : V → Option (Fin k))
    (B : Finset V) (x : BatchVertex B k) : batchModelWeight WG assign B x x = 0 := by
  cases x
  · exact WG.edgeWeight_self _
  · rfl

/-- `batchModelWeight` is nonnegative everywhere. -/
theorem batchModelWeight_nonneg (WG : WeightedGraph V) {k : ℕ} (assign : V → Option (Fin k))
    (B : Finset V) (x y : BatchVertex B k) : 0 ≤ batchModelWeight WG assign B x y := by
  cases x <;> cases y
  · exact WG.edgeWeight_nonneg _ _
  · exact Finset.sum_nonneg fun u _ ↦ WG.edgeWeight_nonneg _ u
  · exact Finset.sum_nonneg fun u _ ↦ WG.edgeWeight_nonneg _ u
  · exact le_refl 0

/-- Node weights of the batch model graph `G_B` (Section 3.4, `main.tex:403-405`): each batch
vertex `v ∈ B` carries weight `c(v)` and each auxiliary block anchor `a_i` carries the current
weight `c(V_i)` of block `i`. -/
def batchModelNodeWeight (WG : WeightedGraph V) {k : ℕ} (assign : V → Option (Fin k))
    (B : Finset V) : BatchVertex B k → ℝ
  | .inl v => WG.nodeWeight v.1
  | .inr i => setNodeWeight WG (partialBlock assign i)

/-- Every node weight in the batch model graph `G_B` is nonnegative. -/
theorem batchModelNodeWeight_nonneg (WG : WeightedGraph V) {k : ℕ}
    (assign : V → Option (Fin k)) (B : Finset V) (x : BatchVertex B k) :
    0 ≤ batchModelNodeWeight WG assign B x := by
  cases x with
  | inl v => exact WG.nodeWeight_nonneg v.1
  | inr i => exact setNodeWeight_nonneg WG _

/-- An auxiliary edge `(v, a_i)` has strictly positive weight iff `v` has at least one neighbor
assigned to block `i` (Section 3.4, `main.tex:404`). -/
theorem batchModelWeight_aux_pos_iff (WG : WeightedGraph V) {k : ℕ}
    (assign : V → Option (Fin k)) (B : Finset V) (v : {v : V // v ∈ B}) (i : Fin k) :
    0 < batchModelWeight WG assign B (.inl v) (.inr i) ↔
      ∃ u ∈ partialBlock assign i, WG.graph.Adj v.1 u := by
  change 0 < ∑ u ∈ partialBlock assign i, WG.edgeWeight v.1 u ↔ _
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have h0 : ∑ u ∈ partialBlock assign i, WG.edgeWeight v.1 u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ WG.edgeWeight_eq_zero_of_not_adj (hnone u hu)
    linarith
  · rintro ⟨u, hu, hadj⟩
    have hle : WG.edgeWeight v.1 u ≤ ∑ w ∈ partialBlock assign i, WG.edgeWeight v.1 w :=
      Finset.single_le_sum (fun w _ ↦ WG.edgeWeight_nonneg v.1 w) hu
    exact lt_of_lt_of_le (WG.edgeWeight_pos_of_adj hadj) hle

/-- Undirected edge cut weight among currently assigned vertices under a partial assignment. -/
noncomputable def partialEdgeCutWeight (WG : WeightedGraph V) {k : ℕ}
    (assign : V → Option (Fin k)) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
    match assign u, assign v with
    | some i, some j => if i ≠ j then WG.edgeWeight u v else 0
    | _, _ => 0

/-- For a total assignment `fun v ↦ some (block v)`, `partialEdgeCutWeight` coincides with the
global `edgeCutWeight` of Section 2.1. -/
theorem partialEdgeCutWeight_total (WG : WeightedGraph V) [DecidableRel WG.graph.Adj] {k : ℕ}
    (block : V → Fin k) :
    partialEdgeCutWeight WG (fun v ↦ some (block v)) = edgeCutWeight WG block := by
  classical
  have h2 := two_mul_edgeCutWeight_eq_sum_cutWeight WG block
  have hsum :
      ∑ i : Fin k, Cslib.WeightedCut.cutWeight WG.edgeWeight (blockSet block i) =
        ∑ u : V, ∑ v : V, if block u ≠ block v then WG.edgeWeight u v else 0 := by
    have houter :
        ∑ u : V, ∑ v : V, (if block u ≠ block v then WG.edgeWeight u v else 0) =
          ∑ i : Fin k, ∑ u ∈ blockSet block i, ∑ v : V,
            if block u ≠ block v then WG.edgeWeight u v else 0 := by
      rw [← Finset.sum_biUnion (fun i _ j _ hij ↦
        pairwiseDisjoint_blockSet block trivial trivial hij), biUnion_blockSet]
    rw [houter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold Cslib.WeightedCut.cutWeight
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hbu : block u = i := mem_blockSet.mp hu
    have hfilt :
        Finset.univ \ blockSet block i = Finset.univ.filter (fun v : V ↦ block u ≠ block v) := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_univ, mem_blockSet, true_and, Finset.mem_filter,
        hbu, ne_comm]
    rw [hfilt, Finset.sum_filter]
  unfold partialEdgeCutWeight
  dsimp only
  linarith

end BatchModelWeightDefs

section BatchModel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In unit-weighted graphs, the auxiliary edge weight `(v, a_i)` equals `|N(v) ∩ V_i|`
(Section 3.4, `main.tex:404`). -/
theorem batchModelWeight_unit_aux_eq_card (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (assign : V → Option (Fin k)) (B : Finset V) (v : {v : V // v ∈ B}) (i : Fin k) :
    batchModelWeight (WeightedGraph.unitWeighted G) assign B (.inl v) (.inr i) =
      ((G.neighborFinset v.1 ∩ partialBlock assign i).card : ℝ) := by
  change ∑ u ∈ partialBlock assign i, (WeightedGraph.unitWeighted G).edgeWeight v.1 u = _
  simp only [WeightedGraph.unitWeighted_edgeWeight, Finset.sum_boole]
  rw [Nat.cast_inj]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]

/-- Extend a partial assignment `assign` on `A` by assigning every batch node `v ∈ B` to `π v`. -/
def extendAssign {k : ℕ} (assign : V → Option (Fin k)) {B : Finset V}
    (π : {v : V // v ∈ B} → Fin k) (v : V) : Option (Fin k) :=
  if hv : v ∈ B then some (π ⟨v, hv⟩) else assign v

omit [Fintype V] in
/-- On any batch vertex `v ∈ B`, `extendAssign` returns `some (π ⟨v, hv⟩)`. -/
@[simp]
theorem extendAssign_of_mem {k : ℕ} (assign : V → Option (Fin k)) {B : Finset V}
    (π : {v : V // v ∈ B} → Fin k) {v : V} (hv : v ∈ B) :
    extendAssign assign π v = some (π ⟨v, hv⟩) := by
  simp only [extendAssign, hv, ↓reduceDIte]

omit [Fintype V] in
/-- Outside the batch (`v ∉ B`), `extendAssign` leaves `assign v` unchanged. -/
@[simp]
theorem extendAssign_of_notMem {k : ℕ} (assign : V → Option (Fin k)) {B : Finset V}
    (π : {v : V // v ∈ B} → Fin k) {v : V} (hv : v ∉ B) :
    extendAssign assign π v = assign v := by
  simp only [extendAssign, hv, ↓reduceDIte]

/-- Edge cut weight of a `k`-partition `π` of the batch model graph `G_B`, defined via
`Cslib.WeightedCut.cutWeight`. -/
noncomputable def modelEdgeCutWeight (WG : WeightedGraph V) {k : ℕ}
    (assign : V → Option (Fin k)) (B : Finset V) (π : BatchVertex B k → Fin k) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ i : Fin k, Cslib.WeightedCut.cutWeight (batchModelWeight WG assign B) (blockSet π i)

/-- Ordered-pair expansion of `2 * modelEdgeCutWeight`. -/
private theorem two_mul_modelEdgeCutWeight (WG : WeightedGraph V) {k : ℕ}
    (assign : V → Option (Fin k)) (B : Finset V) (π : BatchVertex B k → Fin k) :
    2 * modelEdgeCutWeight WG assign B π =
      ∑ x : BatchVertex B k, ∑ y : BatchVertex B k,
        if π x ≠ π y then batchModelWeight WG assign B x y else 0 := by
  unfold modelEdgeCutWeight
  have hhalf :
      2 * ((1 / 2 : ℝ) * ∑ i : Fin k,
        Cslib.WeightedCut.cutWeight (batchModelWeight WG assign B) (blockSet π i)) =
      ∑ i : Fin k, Cslib.WeightedCut.cutWeight (batchModelWeight WG assign B) (blockSet π i) := by
    ring
  rw [hhalf]
  have houter :
      ∑ x : BatchVertex B k, ∑ y : BatchVertex B k,
        (if π x ≠ π y then batchModelWeight WG assign B x y else 0) =
      ∑ i : Fin k, ∑ x ∈ blockSet π i, ∑ y : BatchVertex B k,
        if π x ≠ π y then batchModelWeight WG assign B x y else 0 := by
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦
      pairwiseDisjoint_blockSet π trivial trivial hij), biUnion_blockSet]
  rw [houter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold Cslib.WeightedCut.cutWeight
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hbx : π x = i := mem_blockSet.mp hx
  have hfilt :
      Finset.univ \ blockSet π i =
        Finset.univ.filter (fun y : BatchVertex B k ↦ π x ≠ π y) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_univ, mem_blockSet, true_and, Finset.mem_filter,
      hbx, ne_comm]
  rw [hfilt, Finset.sum_filter]

/-- Exact Cut-Increment Equivalence Theorem (Section 3.4, `main.tex:401-405`):
for any active batch `B` disjoint from the already-assigned set `A` and any batch assignment
`π : {v // v ∈ B} → Fin k`, extending `assign` by `π` increases the global edge cut by exactly
the edge cut of `pinAnchors π` on the compact batch model graph `G_B`. -/
theorem batch_cut_increment_eq_model_cut (WG : WeightedGraph V) {k : ℕ}
    (assign : V → Option (Fin k)) {B : Finset V} (hdisj : Disjoint (assignedSet assign) B)
    (π : {v : V // v ∈ B} → Fin k) :
    partialEdgeCutWeight WG (extendAssign assign π) - partialEdgeCutWeight WG assign =
      modelEdgeCutWeight WG assign B (pinAnchors π) := by
  let term : (V → Option (Fin k)) → V → V → ℝ := fun a u v ↦
    match a u, a v with
    | some i, some j => if i ≠ j then WG.edgeWeight u v else 0
    | _, _ => 0
  let a' := extendAssign assign π
  have h2a : 2 * partialEdgeCutWeight WG assign = ∑ u : V, ∑ v : V, term assign u v := by
    unfold partialEdgeCutWeight
    ring
  have h2a' : 2 * partialEdgeCutWeight WG a' = ∑ u : V, ∑ v : V, term a' u v := by
    unfold partialEdgeCutWeight
    ring
  let A := assignedSet assign
  have hdiff_zero_outside : ∀ u v : V,
      (u ∉ A ∪ B ∨ v ∉ A ∪ B) → term a' u v - term assign u v = 0 := by
    intro u v huv
    have hnone : ∀ w, w ∉ A ∪ B → assign w = none ∧ a' w = none := fun w hw ↦ by
      rw [Finset.mem_union, not_or] at hw
      have hwa : assign w = none := by
        rw [← Option.not_isSome_iff_eq_none]
        intro hsome
        exact hw.1 (mem_assignedSet.mpr hsome)
      have hwa' : a' w = none := by
        simp only [a', extendAssign, hw.2, ↓reduceDIte, hwa]
      exact ⟨hwa, hwa'⟩
    rcases huv with hu | hv
    · obtain ⟨h1, h2⟩ := hnone u hu
      simp only [term, h1, h2, sub_self]
    · obtain ⟨h1, h2⟩ := hnone v hv
      simp only [term, h1, h2]
      cases assign u <;> cases a' u <;> simp only [sub_self]
  have hdiff_AA : ∀ u ∈ A, ∀ v ∈ A, term a' u v - term assign u v = 0 := by
    intro u hu v hv
    have huB : u ∉ B := Finset.disjoint_left.mp hdisj hu
    have hvB : v ∉ B := Finset.disjoint_left.mp hdisj hv
    have hau : a' u = assign u := by simp only [a', extendAssign, huB, ↓reduceDIte]
    have hav : a' v = assign v := by simp only [a', extendAssign, hvB, ↓reduceDIte]
    simp only [term, hau, hav, sub_self]
  have hterm_orig_B : ∀ u v : V, (u ∈ B ∨ v ∈ B) → term assign u v = 0 := by
    intro u v huv
    rcases huv with hu | hv
    · have hua : assign u = none := by
        rw [← Option.not_isSome_iff_eq_none]
        intro hsome
        exact Finset.disjoint_right.mp hdisj hu (mem_assignedSet.mpr hsome)
      simp only [term, hua]
    · have hva : assign v = none := by
        rw [← Option.not_isSome_iff_eq_none]
        intro hsome
        exact Finset.disjoint_right.mp hdisj hv (mem_assignedSet.mpr hsome)
      simp only [term, hva]
      cases assign u <;> rfl
  have hsum_diff :
      ∑ u : V, ∑ v : V, (term a' u v - term assign u v) =
        (∑ u ∈ B, ∑ v ∈ B, term a' u v) +
        (∑ u ∈ B, ∑ v ∈ A, term a' u v) +
        (∑ u ∈ A, ∑ v ∈ B, term a' u v) := by
    have hrestrict :
        ∑ u : V, ∑ v : V, (term a' u v - term assign u v) =
          ∑ u ∈ A ∪ B, ∑ v ∈ A ∪ B, (term a' u v - term assign u v) := by
      have h1 : ∀ u : V,
          ∑ v : V, (term a' u v - term assign u v) =
            ∑ v ∈ A ∪ B, (term a' u v - term assign u v) := fun u ↦ by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
        exact hdiff_zero_outside u v (Or.inr hv)
      simp_rw [h1]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
      exact Finset.sum_eq_zero fun v _ ↦ hdiff_zero_outside u v (Or.inl hu)
    rw [hrestrict]
    have hdisjAB : Disjoint A B := hdisj
    rw [Finset.sum_union hdisjAB]
    simp_rw [Finset.sum_union hdisjAB]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hAA : ∑ u ∈ A, ∑ v ∈ A, (term a' u v - term assign u v) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ hdiff_AA u hu v hv
    have hAB : ∑ u ∈ A, ∑ v ∈ B, (term a' u v - term assign u v) =
        ∑ u ∈ A, ∑ v ∈ B, term a' u v :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ by
        rw [hterm_orig_B u v (Or.inr hv), sub_zero]
    have hBA : ∑ u ∈ B, ∑ v ∈ A, (term a' u v - term assign u v) =
        ∑ u ∈ B, ∑ v ∈ A, term a' u v :=
      Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v _ ↦ by
        rw [hterm_orig_B u v (Or.inl hu), sub_zero]
    have hBB : ∑ u ∈ B, ∑ v ∈ B, (term a' u v - term assign u v) =
        ∑ u ∈ B, ∑ v ∈ B, term a' u v :=
      Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v _ ↦ by
        rw [hterm_orig_B u v (Or.inl hu), sub_zero]
    rw [hAA, hAB, hBA, hBB]
    ring
  have hBB_eq :
      ∑ u ∈ B, ∑ v ∈ B, term a' u v =
        ∑ u : {x : V // x ∈ B}, ∑ v : {x : V // x ∈ B},
          if π u ≠ π v then batchModelWeight WG assign B (.inl u) (.inl v) else 0 := by
    rw [← Finset.sum_coe_sort B (fun u ↦ ∑ v ∈ B, term a' u v)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_coe_sort B (fun v ↦ term a' u.1 v)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [term, a', extendAssign, u.2, v.2, ↓reduceDIte, batchModelWeight]
  have hBA_eq :
      ∑ u ∈ B, ∑ v ∈ A, term a' u v =
        ∑ u : {x : V // x ∈ B}, ∑ i : Fin k,
          if π u ≠ i then batchModelWeight WG assign B (.inl u) (.inr i) else 0 := by
    rw [← Finset.sum_coe_sort B (fun u ↦ ∑ v ∈ A, term a' u v)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show A = Finset.univ.biUnion (partialBlock assign) from (biUnion_partialBlock assign).symm]
    rw [Finset.sum_biUnion (fun i _ j _ hij ↦
      pairwiseDisjoint_partialBlock assign trivial trivial hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm_i : ∀ v ∈ partialBlock assign i,
        term a' u.1 v = if π u ≠ i then WG.edgeWeight u.1 v else 0 := fun v hv ↦ by
      have hvA : v ∈ A := by
        rw [mem_assignedSet, Option.isSome_iff_exists]
        exact ⟨i, mem_partialBlock.mp hv⟩
      have hvB : v ∉ B := Finset.disjoint_left.mp hdisj hvA
      have hav : a' v = some i := by
        simp only [a', extendAssign, hvB, ↓reduceDIte, mem_partialBlock.mp hv]
      have hau : a' u.1 = some (π u) := by
        simp only [a', extendAssign, u.2, ↓reduceDIte]
      dsimp only [term]
      rw [hau, hav]
    rw [Finset.sum_congr rfl hterm_i]
    by_cases hne : π u ≠ i
    · rw [ite_eq_left hne]
      simp only [ite_eq_left hne]
      rfl
    · rw [ite_eq_right hne]
      simp only [ite_eq_right hne, Finset.sum_const_zero]
  have hAB_eq :
      ∑ u ∈ A, ∑ v ∈ B, term a' u v =
        ∑ i : Fin k, ∑ v : {x : V // x ∈ B},
          if i ≠ π v then batchModelWeight WG assign B (.inr i) (.inl v) else 0 := by
    rw [show A = Finset.univ.biUnion (partialBlock assign) from (biUnion_partialBlock assign).symm]
    rw [Finset.sum_biUnion (fun i _ j _ hij ↦
      pairwiseDisjoint_partialBlock assign trivial trivial hij)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_coe_sort B (fun v ↦ ∑ u ∈ partialBlock assign i, term a' u v)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hterm_i : ∀ u ∈ partialBlock assign i,
        term a' u v.1 = if i ≠ π v then WG.edgeWeight v.1 u else 0 := fun u hu ↦ by
      have huA : u ∈ A := by
        rw [mem_assignedSet, Option.isSome_iff_exists]
        exact ⟨i, mem_partialBlock.mp hu⟩
      have huB : u ∉ B := Finset.disjoint_left.mp hdisj huA
      have hau : a' u = some i := by
        simp only [a', extendAssign, huB, ↓reduceDIte, mem_partialBlock.mp hu]
      have hav : a' v.1 = some (π v) := by
        simp only [a', extendAssign, v.2, ↓reduceDIte]
      dsimp only [term]
      rw [hau, hav, WG.edgeWeight_symm u v.1]
    rw [Finset.sum_congr rfl hterm_i]
    by_cases hne : i ≠ π v
    · rw [ite_eq_left hne]
      simp only [ite_eq_left hne]
      rfl
    · rw [ite_eq_right hne]
      simp only [ite_eq_right hne, Finset.sum_const_zero]
  have hmodel := two_mul_modelEdgeCutWeight WG assign B (pinAnchors π)
  rw [Fintype.sum_sum_type] at hmodel
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib] at hmodel
  have haux0 :
      ∑ i : Fin k, ∑ j : Fin k,
        (if pinAnchors π (.inr i) ≠ pinAnchors π (.inr j) then
          batchModelWeight WG assign B (.inr i) (.inr j) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp only [batchModelWeight, ite_self]
  rw [haux0, add_zero] at hmodel
  simp only [pinAnchors, Sum.elim_inl, Sum.elim_inr, id_eq] at hmodel
  change 2 * modelEdgeCutWeight WG assign B (pinAnchors π) = _ at hmodel
  have hsub :
      2 * (partialEdgeCutWeight WG a' - partialEdgeCutWeight WG assign) =
        ∑ u : V, ∑ v : V, (term a' u v - term assign u v) := by
    have hlin :
        2 * (partialEdgeCutWeight WG a' - partialEdgeCutWeight WG assign) =
          2 * partialEdgeCutWeight WG a' - 2 * partialEdgeCutWeight WG assign := by ring
    rw [hlin, h2a', h2a]
    simp_rw [Finset.sum_sub_distrib]
  rw [hsum_diff, hBB_eq, hBA_eq, hAB_eq] at hsub
  have heq :
      2 * (partialEdgeCutWeight WG (extendAssign assign π) - partialEdgeCutWeight WG assign) =
        2 * modelEdgeCutWeight WG assign B (pinAnchors π) := hsub.trans hmodel.symm
  linarith

/-- Optimality Equivalence Corollary: a batch assignment `π` minimizes the cut of the compact
batch model graph `G_B` (with anchors pinned) if and only if `extendAssign assign π` minimizes
the global edge cut on `A ∪ B` among all extensions of `assign`. -/
theorem batch_optimal_partition_iff (WG : WeightedGraph V) {k : ℕ}
    (assign : V → Option (Fin k)) {B : Finset V} (hdisj : Disjoint (assignedSet assign) B)
    (π : {v : V // v ∈ B} → Fin k) :
    (∀ π' : {v : V // v ∈ B} → Fin k,
      modelEdgeCutWeight WG assign B (pinAnchors π) ≤
        modelEdgeCutWeight WG assign B (pinAnchors π')) ↔
    (∀ π' : {v : V // v ∈ B} → Fin k,
      partialEdgeCutWeight WG (extendAssign assign π) ≤
        partialEdgeCutWeight WG (extendAssign assign π')) := by
  constructor
  · intro h π'
    have h1 := batch_cut_increment_eq_model_cut WG assign hdisj π
    have h2 := batch_cut_increment_eq_model_cut WG assign hdisj π'
    have hle := h π'
    linarith
  · intro h π'
    have h1 := batch_cut_increment_eq_model_cut WG assign hdisj π
    have h2 := batch_cut_increment_eq_model_cut WG assign hdisj π'
    have hle := h π'
    linarith

/-- The subset of batch vertices placed in block `i` by `π`. -/
def batchBlock {B : Finset V} {k : ℕ} (π : {v : V // v ∈ B} → Fin k) (i : Fin k) : Finset V :=
  B.filter fun v ↦ ∃ hv : v ∈ B, π ⟨v, hv⟩ = i

/-- Extending `assign` by `π` on a disjoint batch `B` updates block `i` by disjoint union with
`batchBlock π i`. -/
theorem partialBlock_extendAssign {k : ℕ} (assign : V → Option (Fin k)) {B : Finset V}
    (hdisj : Disjoint (assignedSet assign) B) (π : {v : V // v ∈ B} → Fin k) (i : Fin k) :
    partialBlock (extendAssign assign π) i = partialBlock assign i ∪ batchBlock π i := by
  ext v
  simp only [mem_partialBlock, Finset.mem_union, batchBlock, Finset.mem_filter, extendAssign]
  by_cases hv : v ∈ B
  · have hva : assign v ≠ some i := by
      intro h
      exact Finset.disjoint_right.mp hdisj hv
        (mem_assignedSet.mpr (Option.isSome_iff_exists.mpr ⟨i, h⟩))
    simp only [hv, ↓reduceDIte, Option.some.injEq, hva, false_or, true_and]
    exact ⟨fun h ↦ ⟨trivial, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp only [hv, ↓reduceDIte, false_and, or_false]

/-- Exact additive block-weight update when committing a batch partition:
`c(V'_i) = c(V_i) + c({v ∈ B | π v = i})`. -/
theorem setNodeWeight_partialBlock_extendAssign (WG : WeightedGraph V) {k : ℕ}
    (assign : V → Option (Fin k)) {B : Finset V} (hdisj : Disjoint (assignedSet assign) B)
    (π : {v : V // v ∈ B} → Fin k) (i : Fin k) :
    setNodeWeight WG (partialBlock (extendAssign assign π) i) =
      setNodeWeight WG (partialBlock assign i) + setNodeWeight WG (batchBlock π i) := by
  rw [partialBlock_extendAssign assign hdisj π i]
  refine setNodeWeight_union_of_disjoint WG ?_
  refine hdisj.mono ?_ (Finset.filter_subset _ _)
  intro u hu
  rw [mem_assignedSet, Option.isSome_iff_exists]
  exact ⟨i, mem_partialBlock.mp hu⟩

omit [Fintype V] in
/-- Remove assignments of vertices in `B` from `assign` before building `G_B` during restreaming
refinement, ensuring `Disjoint (assignedSet (unassignBatch assign B)) B`. -/
def unassignBatch {k : ℕ} (assign : V → Option (Fin k)) (B : Finset V) (v : V) :
    Option (Fin k) :=
  if v ∈ B then none else assign v

/-- `unassignBatch assign B` has no assigned vertices inside `B`. -/
theorem disjoint_assignedSet_unassignBatch {k : ℕ} (assign : V → Option (Fin k))
    (B : Finset V) : Disjoint (assignedSet (unassignBatch assign B)) B := by
  rw [Finset.disjoint_left]
  intro v hv hvB
  rw [mem_assignedSet] at hv
  simp only [unassignBatch, hvB, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hv

omit [Fintype V] in
/-- Extending `unassignBatch assign B` by `π` agrees everywhere with extending `assign` by `π`. -/
@[simp]
theorem extendAssign_unassignBatch {k : ℕ} (assign : V → Option (Fin k)) {B : Finset V}
    (π : {v : V // v ∈ B} → Fin k) :
    extendAssign (unassignBatch assign B) π = extendAssign assign π := by
  ext v
  by_cases hv : v ∈ B
  · simp only [extendAssign_of_mem _ _ hv]
  · simp only [extendAssign_of_notMem _ _ hv, unassignBatch, hv, ↓reduceIte]

/-- Concrete cut-minimizing partitioner on a batch model graph `(B, w, c)`: selects a batch
assignment `π : {v : V // v ∈ B} → Fin k` minimizing the anchored model-graph cut
`(1 / 2) * ∑ i, cutWeight w (blockSet (pinAnchors π) i)`. -/
noncomputable def batchModelCutMin {k : ℕ} (hk : 0 < k) (B : Finset V)
    (w : BatchVertex B k → BatchVertex B k → ℝ) (_c : BatchVertex B k → ℝ) :
    {v : V // v ∈ B} → Fin k :=
  Classical.choose (Finset.exists_min_image
    (Finset.univ : Finset ({v : V // v ∈ B} → Fin k))
    (fun π ↦ (1 / 2 : ℝ) *
      ∑ i : Fin k, Cslib.WeightedCut.cutWeight w (blockSet (pinAnchors π) i))
    (Finset.univ_nonempty_iff.mpr ⟨fun _ ↦ ⟨0, hk⟩⟩))

/-- `batchModelCutMin` applied to `batchModelWeight WG assign B` minimizes the global cut
increment among all extensions of `assign` on a disjoint batch `B`. -/
theorem batchModelCutMin_optimal (WG : WeightedGraph V) {k : ℕ} (hk : 0 < k)
    (assign : V → Option (Fin k)) {B : Finset V} (hdisj : Disjoint (assignedSet assign) B)
    (π' : {v : V // v ∈ B} → Fin k) :
    partialEdgeCutWeight WG
      (extendAssign assign
        (batchModelCutMin hk B (batchModelWeight WG assign B)
          (batchModelNodeWeight WG assign B))) ≤
      partialEdgeCutWeight WG (extendAssign assign π') := by
  refine (batch_optimal_partition_iff WG assign hdisj _).mp (fun π ↦ ?_) π'
  exact (Classical.choose_spec (Finset.exists_min_image
    (Finset.univ : Finset ({v : V // v ∈ B} → Fin k))
    (fun π₀ ↦ (1 / 2 : ℝ) *
      ∑ i : Fin k, Cslib.WeightedCut.cutWeight (batchModelWeight WG assign B)
        (blockSet (pinAnchors π₀) i))
    (Finset.univ_nonempty_iff.mpr ⟨fun _ ↦ ⟨0, hk⟩⟩))).2 π (Finset.mem_univ π)

end BatchModel

attribute [nolint defsWithUnderscore] BatchVertex batchBlock batchModelWeight
  batchModelNodeWeight extendAssign pinAnchors modelEdgeCutWeight partialEdgeCutWeight
  batchModelCutMin unassignBatch

end Papers.arxiv_2602_21248
