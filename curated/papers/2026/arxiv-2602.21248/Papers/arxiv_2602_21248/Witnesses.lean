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

public import Papers.arxiv_2602_21248.Restreaming
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses (arXiv:2602.21248)

This module constructs a concrete 6-vertex undirected graph `witnessGraph : SimpleGraph (Fin 6)`
containing a degree-4 hub (`0`) and five lower-degree vertices (`1, …, 5` of degrees `1–3`), and
proves unconditionally under standard Lean axioms that all main structures and theorem hypotheses
across `Defs`, `BufferScores`, `BucketPQ`, `BatchModel`, `BuffCut`, and `Restreaming` are jointly
inhabited on non-degenerate intended-domain objects (using the paper's default HAA parameters
`β = 2, θ = 0.75` from Figure 3 and Section 4, `main.tex:345, 625`).

## Main definitions

* `Papers.arxiv_2602_21248.witnessGraph`: 6-vertex graph with hub `0` (`d(0) = 4 > D_max = 3`)
  and buffered vertices `1, …, 5` (`d ≤ 3`).
* `Papers.arxiv_2602_21248.witnessConfigHAA`: `BuffCutConfig.ofHAA` on `witnessGraph` with
  `k = 2`, `Q_max = 2`, `δ = 2`, `D_max = 3`, `B = 10`, `discFactor = 5`, `β = 2`, `θ = 3 / 4`.

## Main results

* `Papers.arxiv_2602_21248.nonvacuity_weightedGraph_and_locality`: inhabits `WeightedGraph`,
  `IsBalanced`, `edgeCutRatio`, `internalEdgeRatio`, and `aidVertex` on `witnessGraph`.
* `Papers.arxiv_2602_21248.nonvacuity_haa_and_hub_sharpness`: verifies `haa` monotonicity on a
  buffered vertex (`d(1) = 2 ≤ 3`) and strict anti-monotonicity on hub `0` (`d(0) = 4 > 3`).
* `Papers.arxiv_2602_21248.nonvacuity_bucketPQ_and_sharpness`: inhabits `BucketPQ.Valid`,
  `insert`, `increaseKey`, `extractMax`, `IndexedMinPQ` bridge, and decrease-key sharpness.
* `Papers.arxiv_2602_21248.nonvacuity_batchModel_cut`: inhabits `batch_cut_increment_eq_model_cut`
  and `batch_optimal_partition_iff` on disjoint `assigned` and `batch`.
* `Papers.arxiv_2602_21248.nonvacuity_buffCut_end_to_end`: jointly inhabits `complete_partition`,
  `updateEvents_le_edgeFinset_card`, `pq_operation_bounds`, and
  `restreaming_complete_and_no_buffer` on `witnessConfigHAA`.
-/

public section

namespace Papers.arxiv_2602_21248

/-- Adjacency predicate for our 6-vertex witness graph: hub `0` connects to `{1, 2, 3, 4}`, plus
edges `{1, 2}`, `{3, 4}`, and `{4, 5}`. Degrees are `d(0) = 4`, `d(1) = 2`, `d(2) = 2`, `d(3) = 2`,
`d(4) = 3`, `d(5) = 1`. -/
def witnessAdj (u v : Fin 6) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3 || v == 4)) ||
  (v == 0 && (u == 1 || u == 2 || u == 3 || u == 4)) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 4 && v == 5) || (u == 5 && v == 4)

/-- Concrete non-degenerate 6-vertex graph with a degree-4 hub (`0`) and five lower-degree
vertices (`1, …, 5`). -/
def witnessGraph : SimpleGraph (Fin 6) where
  Adj u v := witnessAdj u v = true
  symm := ⟨fun u v ↦ by
    revert u v
    decide⟩
  loopless := ⟨fun v ↦ by
    revert v
    decide⟩

instance instDecidableRelWitnessGraphAdj : DecidableRel witnessGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (witnessAdj u v = true))

/-- Vertex `0` has degree `4` (a hub for `D_max = 3`). -/
theorem witnessGraph_degree_zero : witnessGraph.degree 0 = 4 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have hfilt : Finset.univ.filter (fun w : Fin 6 ↦ witnessGraph.Adj 0 w) =
      Finset.univ.filter (fun w : Fin 6 ↦ witnessAdj 0 w = true) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hfilt]
  decide

/-- Vertex `1` has degree `2` (buffered for `D_max = 3`). -/
theorem witnessGraph_degree_one : witnessGraph.degree 1 = 2 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have hfilt : Finset.univ.filter (fun w : Fin 6 ↦ witnessGraph.Adj 1 w) =
      Finset.univ.filter (fun w : Fin 6 ↦ witnessAdj 1 w = true) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hfilt]
  decide

/-- Concrete 2-partition sending `{0, 1, 2}` to block `0` and `{3, 4, 5}` to block `1`. -/
def witnessBlock : Fin 6 → Fin 2 := fun v ↦ if v.val < 3 then 0 else 1

/-- Unconditional witness jointly inhabiting `WeightedGraph`, `IsBalanced`, `edgeCutRatio`,
`internalEdgeRatio`, and `aidVertex` on `witnessGraph`. -/
theorem nonvacuity_weightedGraph_and_locality :
    let WG := WeightedGraph.unitWeighted witnessGraph
    let S : Fin 6 ≃ Fin (Fintype.card (Fin 6)) := Fin.castOrderIso (by simp) |>.toEquiv
    IsBalanced WG 0 witnessBlock ∧
      0 ≤ edgeCutRatio WG witnessBlock ∧ edgeCutRatio WG witnessBlock ≤ 1 ∧
      0 ≤ internalEdgeRatio WG ({0, 1, 2} : Finset (Fin 6)) ∧
      internalEdgeRatio WG ({0, 1, 2} : Finset (Fin 6)) ≤ 1 ∧
      ((witnessGraph.degree 0 - 1 : ℕ) : ℝ) / (witnessGraph.degree 0 : ℝ) ≤
        aidVertex witnessGraph S 0 := by
  set WG := WeightedGraph.unitWeighted witnessGraph
  set S : Fin 6 ≃ Fin (Fintype.card (Fin 6)) := (Fin.castOrderIso (by simp)).toEquiv
  have hbal : IsBalanced WG 0 witnessBlock := by
    rw [isBalanced_iff]
    intro i
    rw [blockWeight_unitWeighted, maxBlockWeight_unitWeighted]
    have hcard : (blockSet witnessBlock i).card = 3 := by
      have hfilt : blockSet witnessBlock i = Finset.univ.filter (fun v : Fin 6 ↦
          (if v.val < 3 then (0 : Fin 2) else 1) = i) := by
        ext v
        simp only [mem_blockSet, Finset.mem_filter, Finset.mem_univ, true_and, witnessBlock]
      rw [hfilt]
      fin_cases i <;> decide
    rw [hcard, Fintype.card_fin]
    norm_num
  have hd0 : 0 < witnessGraph.degree 0 := by rw [witnessGraph_degree_zero]; omega
  exact ⟨hbal, edgeCutRatio_nonneg WG witnessBlock, edgeCutRatio_le_one WG witnessBlock,
    internalEdgeRatio_nonneg WG _, internalEdgeRatio_le_one WG _,
    aidVertex_ge_of_degree_pos witnessGraph S hd0⟩

/-- Unconditional witness demonstrating both `HAA` monotonicity on buffered node `1`
(`d(1) = 2 ≤ 3`) and strict anti-monotonicity on hub `0` (`d(0) = 4 > 3`) with the paper's
default `β = 2, θ = 3/4` (`main.tex:345, 625`). -/
theorem nonvacuity_haa_and_hub_sharpness :
    haa witnessGraph 3 2 (3 / 4) ∅ 1 ≤ haa witnessGraph 3 2 (3 / 4) ({0} : Finset (Fin 6)) 1 ∧
      haa witnessGraph 3 2 (3 / 4) ({0} : Finset (Fin 6)) 1 ≤ max 1 (3 / 4) ∧
      haa witnessGraph 3 2 (3 / 4) (insert (1 : Fin 6) ∅) 0 <
        haa witnessGraph 3 2 (3 / 4) ∅ 0 := by
  have hdeg1 : witnessGraph.degree 1 ≤ 3 := by rw [witnessGraph_degree_one]; omega
  have hdeg0 : 3 < witnessGraph.degree 0 := by rw [witnessGraph_degree_zero]; omega
  have h10 : (1 : Fin 6) ∈ witnessGraph.neighborFinset 0 := by
    rw [SimpleGraph.mem_neighborFinset]
    rfl
  refine ⟨haa_mono witnessGraph (by norm_num) (Finset.empty_subset _) hdeg1,
    haa_le_max_one_theta witnessGraph (by norm_num) (by norm_num) _ hdeg1,
    haa_strictAnti_of_hub witnessGraph (by omega) (by norm_num) hdeg0 h10
      (Finset.notMem_empty _)⟩

/-- Unconditional witness exercising Algorithm 2 `BucketPQ` (`empty`, `insert`, `increaseKey`,
`extractMax`, `O(B)` scan bound, `IndexedMinPQ` bridge) AND negative sharpness when a key is
decreased. -/
theorem nonvacuity_bucketPQ_and_sharpness :
    let q0 : BucketPQ (Fin 6) 10 := BucketPQ.empty 10 (by omega)
    let q1 := q0.insert 1 ⟨2, by omega⟩
    let q2 := q1.insert 2 ⟨5, by omega⟩
    let q3 := q2.increaseKey 1 ⟨8, by omega⟩
    q3.Valid ∧
      q3.size = 2 ∧
      (∃ v q' steps h,
        q3.extractMax = some (v, q', steps) ∧
        q'.Valid ∧
        steps < 10 ∧
        q3.toIndexedMinPQ v = some ((10 - 1) - q3.top.val) ∧
        Cslib.DataStructure.PriorityQueue.IndexedMinPQ.findMin q3.toIndexedMinPQ =
          some (h, (10 - 1) - q3.top.val)) ∧
      ¬ ((q0.insert 1 ⟨7, by omega⟩).increaseKey 1 ⟨3, by omega⟩).Valid := by
  set q0 : BucketPQ (Fin 6) 10 := BucketPQ.empty 10 (by omega)
  have hv0 : q0.Valid := BucketPQ.valid_empty 10 (by omega)
  have hnm1 : ¬ q0.mem 1 := BucketPQ.not_mem_empty 10 (by omega) 1
  set q1 := q0.insert 1 ⟨2, by omega⟩
  have hv1 : q1.Valid := BucketPQ.valid_insert hv0 hnm1 ⟨2, by omega⟩
  have hk1 : q1.keyOf = Function.update q0.keyOf 1 (some ⟨2, by omega⟩) :=
    BucketPQ.keyOf_insert q0 1 ⟨2, by omega⟩
  have hnm2 : ¬ q1.mem 2 := by
    rw [BucketPQ.mem_iff_keyOf_isSome, hk1, Function.update_of_ne (by decide)]
    simp only [q0, BucketPQ.keyOf_empty, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]
  set q2 := q1.insert 2 ⟨5, by omega⟩
  have hv2 : q2.Valid := BucketPQ.valid_insert hv1 hnm2 ⟨5, by omega⟩
  have hk2_1 : q2.keyOf 1 = some ⟨2, by omega⟩ := by
    rw [BucketPQ.keyOf_insert, Function.update_of_ne (by decide), hk1, Function.update_self]
  set q3 := q2.increaseKey 1 ⟨8, by omega⟩
  obtain ⟨hv3, _, hsz3⟩ := BucketPQ.valid_increaseKey hv2 hk2_1 (show (⟨2, by omega⟩ : Fin 10) ≤
    ⟨8, by omega⟩ by decide)
  have hsz_eq : q3.size = 2 := by
    rw [hsz3, BucketPQ.size_insert, BucketPQ.size_insert, BucketPQ.size_empty]
  have hpos3 : 0 < q3.size := by omega
  obtain ⟨v, q', steps, hext, hv', _, _, _, _, _, hsteps⟩ := BucketPQ.extractMax_spec hv3 hpos3
  obtain ⟨v', q'', steps', h, hext', hrev, hfm⟩ :=
    BucketPQ.extractMax_achieves_indexedMinPQ_minKey hv3 hpos3
  have huniq : v' = v ∧ q'' = q' ∧ steps' = steps := by
    have h1 := Option.some.inj (hext'.symm.trans hext)
    exact ⟨(Prod.mk.inj h1).1, (Prod.mk.inj (Prod.mk.inj h1).2).1,
      (Prod.mk.inj (Prod.mk.inj h1).2).2⟩
  rcases huniq with ⟨rfl, rfl, rfl⟩
  have hsharp : ¬ ((q0.insert 1 ⟨7, by omega⟩).increaseKey 1 ⟨3, by omega⟩).Valid :=
    BucketPQ.not_valid_increaseKey_of_decrease (by omega) 1
      (Fin.lt_def.mpr (show 3 < 7 by omega))
  exact ⟨hv3, hsz_eq, ⟨v', q'', steps', h, hext', hv', hsteps, hrev, hfm⟩, hsharp⟩

/-- Unconditional witness inhabiting `BatchModel` cut-increment equivalence on `witnessGraph` with
`assigned = {0}` and active batch `B = {1, 2}`. -/
theorem nonvacuity_batchModel_cut :
    let WG := WeightedGraph.unitWeighted witnessGraph
    let assign : Fin 6 → Option (Fin 2) := fun v ↦ if v = 0 then some 0 else none
    let B : Finset (Fin 6) := {1, 2}
    let π : {v : Fin 6 // v ∈ B} → Fin 2 := fun v ↦ if v.1 = 1 then 0 else 1
    partialEdgeCutWeight WG (extendAssign assign π) - partialEdgeCutWeight WG assign =
      modelEdgeCutWeight WG assign B (pinAnchors π) ∧
      partialEdgeCutWeight WG (extendAssign assign (batchModelCutMin (by omega) B
        (batchModelWeight WG assign B) (batchModelNodeWeight WG assign B))) ≤
        partialEdgeCutWeight WG (extendAssign assign π) ∧
      Fintype.card (BatchVertex B 2) = 4 := by
  set WG := WeightedGraph.unitWeighted witnessGraph
  set assign : Fin 6 → Option (Fin 2) := fun v ↦ if v = 0 then some 0 else none
  set B : Finset (Fin 6) := {1, 2}
  set π : {v : Fin 6 // v ∈ B} → Fin 2 := fun v ↦ if v.1 = 1 then 0 else 1
  have hdisj : Disjoint (assignedSet assign) B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have h0 : v = 0 := by
      rw [mem_assignedSet] at hvA
      by_contra hne
      simp only [assign, hne, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hvA
    subst h0
    exact absurd hvB (by decide)
  refine ⟨batch_cut_increment_eq_model_cut WG assign hdisj π,
    batchModelCutMin_optimal WG (by omega) assign hdisj π, ?_⟩
  rw [card_batchVertex]
  decide

/-- Concrete `BuffCutConfig` using the paper's default **HAA** score (`β = 2`, `θ = 3 / 4`,
`D_max = 3`, `Q_max = 2`, `δ = 2`, `B = 10`, `discFactor = 5`, `k = 2`), Fennel hub parameters
(`α = 1`, `γ = 3 / 2`), and `batchModelCutMin` on `witnessGraph`. -/
noncomputable def witnessConfigHAA : BuffCutConfig (Fin 6) :=
  BuffCutConfig.ofHAA witnessGraph 2 (by omega) 2 (by omega) 2 (by omega) 3 10 (by omega)
    5 2 (3 / 4) (by norm_num) (by norm_num) 1 (3 / 2) (batchModelCutMin (by omega))

attribute [local instance] BuffCutConfig.decAdj

/-- End-to-end unconditional witness jointly inhabiting Algorithm 1 (`complete_partition`,
`updateEvents_le_edgeFinset_card`, `pq_operation_bounds`, `hubAssign_maximizes_fennelScore`) and
Section 3.5 multi-pass restreaming (`restreaming_complete_and_no_buffer`) on `witnessConfigHAA`
over `[0, 1, 2, 3, 4, 5]`. -/
theorem nonvacuity_buffCut_end_to_end :
    let s : List (Fin 6) := List.finRange 6
    (∃ block : Fin 6 → Fin witnessConfigHAA.k,
      (∀ v : Fin 6, witnessConfigHAA.streamingAlg.run s v = some (block v)) ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin witnessConfigHAA.k)) (blockSet block) ∧
      Finset.univ.biUnion (blockSet block) = Finset.univ) ∧
    (witnessConfigHAA.streamingAlg.state s).updateEvents.length ≤
      witnessConfigHAA.graph.edgeFinset.card ∧
    (witnessConfigHAA.flush (witnessConfigHAA.streamingAlg.state s)).insertCount ≤ 6 ∧
    (witnessConfigHAA.flush (witnessConfigHAA.streamingAlg.state s)).extractScanSteps ≤ 54 ∧
    (∀ j : Fin witnessConfigHAA.k,
      fennelScore witnessConfigHAA.graph (fun _ ↦ none) 1 (3 / 2) 0 j ≤
        fennelScore witnessConfigHAA.graph (fun _ ↦ none) 1 (3 / 2) 0
          (witnessConfigHAA.hubAssign (fun _ ↦ none) 0)) ∧
    (∃ block : Fin 6 → Fin witnessConfigHAA.k,
      (∀ v : Fin 6, witnessConfigHAA.restreamingAlg.run 3 s v = some (block v)) ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin witnessConfigHAA.k)) (blockSet block) ∧
      Finset.univ.biUnion (blockSet block) = Finset.univ) ∧
    (witnessConfigHAA.restreamingAlg.passes s 3).pass1 =
      witnessConfigHAA.flush (witnessConfigHAA.streamingAlg.state s) ∧
    (witnessConfigHAA.restreamingAlg.passes s 3).pass1.pq.size = 0 := by
  set s : List (Fin 6) := List.finRange 6
  have hnd : s.Nodup := List.nodup_finRange 6
  have hfull : ∀ v : Fin 6, v ∈ s := List.mem_finRange
  have hcomp := witnessConfigHAA.complete_partition hnd hfull
  have hupd := witnessConfigHAA.updateEvents_le_edgeFinset_card hnd
  have hpq := witnessConfigHAA.pq_operation_bounds hnd hfull
  have hrest := witnessConfigHAA.restreaming_complete_and_no_buffer hnd hfull (p := 3) (by omega)
  have hB : witnessConfigHAA.buckets = 10 := by
    simp only [witnessConfigHAA, BuffCutConfig.ofHAA_buckets]
  dsimp only at hupd hpq hrest ⊢
  refine ⟨hcomp, hupd.2.2, ?_, ?_, fun j ↦ ?_, hrest.1, hrest.2.2.1, hrest.2.2.2.1⟩
  · simpa only [Fintype.card_fin] using hpq.2.1
  · have hscan := hpq.2.2.2.1
    rw [Fintype.card_fin] at hscan
    omega
  · have hfa : witnessConfigHAA.fennelAlpha = 1 := by
      simp only [witnessConfigHAA, BuffCutConfig.ofHAA_fennelAlpha]
    have hfg : witnessConfigHAA.fennelGamma = 3 / 2 := by
      simp only [witnessConfigHAA, BuffCutConfig.ofHAA_fennelGamma]
    rw [← hfa, ← hfg]
    exact witnessConfigHAA.hubAssign_maximizes_fennelScore (fun _ ↦ none) 0 j

attribute [nolint defsWithUnderscore] witnessAdj witnessGraph
  instDecidableRelWitnessGraphAdj witnessBlock witnessConfigHAA

end Papers.arxiv_2602_21248
