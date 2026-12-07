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

public import CslibFrontier.Computability.Streaming.Basic
public import Papers.arxiv_2602_21248.BatchModel
public import Papers.arxiv_2602_21248.BucketPQ
public import Papers.arxiv_2602_21248.BufferScores
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Algorithm 1: BuffCut Streaming Graph Partitioner and `O(m)` Update Bound (arXiv:2602.21248)

This module formalizes the sequential one-pass BuffCut algorithm (`alg:buffcut`,
`main.tex:190-243`), its integration with the verified Bucket Priority Queue (`BucketPQ`,
Algorithm 2) and upstream `Cslib.Streaming.Algorithm` (`CslibFrontier.Computability.Streaming`),
and proves all streaming invariants, partition completeness, and complexity bounds stated in
Sections 3.1 and 3.2.

## Main definitions

* `Papers.arxiv_2602_21248.BuffCutConfig`: algorithm parameters (`G`, `k`, `qMax`, `delta`,
  `dMax`, `B`, monotone local discretized score `scoreIdx`, Fennel parameters
  `fennelAlpha`/`fennelGamma` driving `hubAssign`, and model-graph multilevel partitioner
  `mlPartition` driving `batchAssign`), with canonical constructors `BuffCutConfig.ofHAA`,
  `ofANR`, `ofCBS`.
* `Papers.arxiv_2602_21248.BuffCutState`: streaming state tracking the Bucket PQ `Q`, active
  batch `B`, committed partial assignment `assigned`, seen vertices `seen`, logged `IncreaseKey`
  events `updateEvents`, and PQ operation counters (`insertCount`, `extractCount`,
  `extractScanSteps`).
* `Papers.arxiv_2602_21248.BuffCutConfig.stepNode`, `flush`, `streamingAlg`: exact Algorithm 1
  transition semantics packaged as a `Cslib.Streaming.Algorithm`.

## Main results

* `Papers.arxiv_2602_21248.BuffCutConfig.inv_state`: across any `Nodup` vertex stream,
  BuffCut preserves `BucketPQ.Valid`, exact key synchronization, disjointness of `assigned`,
  `batch`, and `pq`, strict working-set bounds `|Q| < Q_max` and `|B| < δ`, hub bypass
  `∀ v ∈ Q, d(v) ≤ D_max`, and per-edge update uniqueness.
* `Papers.arxiv_2602_21248.BuffCutConfig.updateEvents_le_edgeFinset_card`: each undirected edge
  `e ∈ E(G)` triggers at most one `IncreaseKey` update across the entire streaming pass, yielding
  at most `m = |E(G)|` total priority updates (§3.2, `main.tex:314-316`).
* `Papers.arxiv_2602_21248.BuffCutConfig.complete_partition`: on any full permutation stream
  of `V`, `streamingAlg.run s` assigns every vertex to a block in `Fin k`, inducing a valid
  `k`-partition of `V`.
* `Papers.arxiv_2602_21248.BuffCutConfig.pq_operation_bounds`: across a full pass,
  `insertCount = extractCount ≤ |V|` and `extractScanSteps ≤ |V| · (B - 1)`.
-/

public section

namespace Papers.arxiv_2602_21248

/-- Configuration and subroutines of sequential one-pass BuffCut (Algorithm 1, `main.tex:199`):
graph `G = (V, E)`, number of blocks `k > 0`, buffer capacity `qMax > 0`, batch size `delta > 0`,
hub degree threshold `dMax`, bucket count `B > 0`, a monotone neighborhood-local discretized
buffer score `scoreIdx`, Fennel parameters `(fennelAlpha, fennelGamma)` for immediate hub
assignment (`Fennel`, `main.tex:178, 206`), and a multilevel model-graph partitioner `mlPartition`
(`MLPartition(G_B, k)`, `main.tex:238-239, 404`). -/
structure BuffCutConfig (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Input undirected graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Decidable adjacency relation on `G`. -/
  [decAdj : DecidableRel graph.Adj]
  /-- Number of partition blocks `k`. -/
  k : ℕ
  /-- At least one block (`k > 0`). -/
  k_pos : 0 < k
  /-- Maximum buffer capacity `Q_max`. -/
  qMax : ℕ
  /-- Positive buffer capacity (`Q_max > 0`). -/
  qMax_pos : 0 < qMax
  /-- Target batch size `δ`. -/
  delta : ℕ
  /-- Positive batch size (`δ > 0`). -/
  delta_pos : 0 < delta
  /-- Hub degree threshold `D_max` (`d(v) > D_max` assigned immediately). -/
  dMax : ℕ
  /-- Number of priority-queue buckets `B`. -/
  buckets : ℕ
  /-- Positive bucket count (`B > 0`). -/
  buckets_pos : 0 < buckets
  /-- Discretized buffer score `idx(v) ∈ Fin B` as a function of the scored-assigned set
  `A ∪ B` and vertex `v`. -/
  scoreIdx : Finset V → V → Fin buckets
  /-- Score monotonicity on buffered nodes (`d(v) ≤ D_max`, `main.tex:323`). -/
  scoreIdx_mono : ∀ {S₁ S₂ : Finset V} {v : V},
    graph.degree v ≤ dMax → S₁ ⊆ S₂ → scoreIdx S₁ v ≤ scoreIdx S₂ v
  /-- Locality: `scoreIdx S v` depends only on `N(v) ∩ S`. -/
  scoreIdx_local : ∀ {S₁ S₂ : Finset V} {v : V},
    graph.neighborFinset v ∩ S₁ = graph.neighborFinset v ∩ S₂ → scoreIdx S₁ v = scoreIdx S₂ v
  /-- Fennel balance scaling parameter `α` for immediate hub assignment (`main.tex:178, 206`). -/
  fennelAlpha : ℝ
  /-- Fennel balance exponent parameter `γ` for immediate hub assignment (`main.tex:178, 206`). -/
  fennelGamma : ℝ
  /-- Batch multilevel partitioner `MLPartition(G_B, k)` (`main.tex:239, 404`) acting on the
  constructed batch model graph `G_B` (`batchModelWeight` and `batchModelNodeWeight`). -/
  mlPartition : (B : Finset V) →
    (BatchVertex B k → BatchVertex B k → ℝ) →
    (BatchVertex B k → ℝ) →
    ({v : V // v ∈ B} → Fin k)

attribute [local instance] BuffCutConfig.decAdj

section BuffCut

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace BuffCutConfig

/-- Immediate hub assignment rule `Fennel(v, k)` (`main.tex:178, 206`): assigns `v` to a block
maximizing `fennelScore cfg.graph assign cfg.fennelAlpha cfg.fennelGamma v i`. -/
noncomputable def hubAssign (cfg : BuffCutConfig V) (assign : V → Option (Fin cfg.k))
    (v : V) : Fin cfg.k :=
  fennelAssign cfg.graph cfg.k_pos cfg.fennelAlpha cfg.fennelGamma assign v

/-- `cfg.hubAssign` maximizes `fennelScore` over all `k` blocks (`main.tex:178, 206`). -/
theorem hubAssign_maximizes_fennelScore (cfg : BuffCutConfig V)
    (assign : V → Option (Fin cfg.k)) (v : V) (j : Fin cfg.k) :
    fennelScore cfg.graph assign cfg.fennelAlpha cfg.fennelGamma v j ≤
      fennelScore cfg.graph assign cfg.fennelAlpha cfg.fennelGamma v
        (cfg.hubAssign assign v) :=
  fennelScore_le_fennelAssign cfg.graph cfg.k_pos cfg.fennelAlpha cfg.fennelGamma assign v j

/-- `BuildBatchModel(B, assign, k)` followed by `MLPartition(G_B, k)` (Algorithm 1,
`main.tex:238-239`, Section 3.4 `main.tex:403-405`). -/
def batchAssign (cfg : BuffCutConfig V) (assign : V → Option (Fin cfg.k))
    (B : Finset V) : {v : V // v ∈ B} → Fin cfg.k :=
  let WG := WeightedGraph.unitWeighted cfg.graph
  cfg.mlPartition B (batchModelWeight WG assign B) (batchModelNodeWeight WG assign B)

/-- Canonical `BuffCutConfig` instantiated with the default **HAA** buffer score
(Eq. `score:haa`, `main.tex:369-374`, `628`). -/
noncomputable def ofHAA (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 0 < k) (qMax : ℕ) (hqMax : 0 < qMax) (delta : ℕ) (hdelta : 0 < delta)
    (dMax : ℕ) (B : ℕ) (hB : 0 < B) (discFactor β θ : ℝ)
    (hdisc : 0 ≤ discFactor) (hθ : 0 ≤ θ)
    (fennelAlpha fennelGamma : ℝ)
    (mlPartition : (S : Finset V) →
      (BatchVertex S k → BatchVertex S k → ℝ) →
      (BatchVertex S k → ℝ) →
      ({v : V // v ∈ S} → Fin k)) :
    BuffCutConfig V where
  graph := G
  k := k
  k_pos := hk
  qMax := qMax
  qMax_pos := hqMax
  delta := delta
  delta_pos := hdelta
  dMax := dMax
  buckets := B
  buckets_pos := hB
  scoreIdx := fun S v ↦ discretizeScore B hB discFactor (haa G dMax β θ S v)
  scoreIdx_mono := fun hd hsub ↦
    discretizeScore_mono hB hdisc (haa_mono G hθ hsub hd)
  scoreIdx_local := fun hloc ↦ by
    rw [haa_eq_of_inter_eq G dMax β θ hloc]
  fennelAlpha := fennelAlpha
  fennelGamma := fennelGamma
  mlPartition := mlPartition

@[simp]
theorem ofHAA_graph (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 0 < k) (qMax : ℕ) (hqMax : 0 < qMax) (delta : ℕ) (hdelta : 0 < delta)
    (dMax : ℕ) (B : ℕ) (hB : 0 < B) (discFactor β θ : ℝ)
    (hdisc : 0 ≤ discFactor) (hθ : 0 ≤ θ)
    (fennelAlpha fennelGamma : ℝ)
    (mlPartition : (S : Finset V) →
      (BatchVertex S k → BatchVertex S k → ℝ) →
      (BatchVertex S k → ℝ) →
      ({v : V // v ∈ S} → Fin k)) :
    (ofHAA G k hk qMax hqMax delta hdelta dMax B hB discFactor β θ hdisc hθ
      fennelAlpha fennelGamma mlPartition).graph = G := by
  simp only [ofHAA]

@[simp]
theorem ofHAA_k (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 0 < k) (qMax : ℕ) (hqMax : 0 < qMax) (delta : ℕ) (hdelta : 0 < delta)
    (dMax : ℕ) (B : ℕ) (hB : 0 < B) (discFactor β θ : ℝ)
    (hdisc : 0 ≤ discFactor) (hθ : 0 ≤ θ)
    (fennelAlpha fennelGamma : ℝ)
    (mlPartition : (S : Finset V) →
      (BatchVertex S k → BatchVertex S k → ℝ) →
      (BatchVertex S k → ℝ) →
      ({v : V // v ∈ S} → Fin k)) :
    (ofHAA G k hk qMax hqMax delta hdelta dMax B hB discFactor β θ hdisc hθ
      fennelAlpha fennelGamma mlPartition).k = k := by
  simp only [ofHAA]

@[simp]
theorem ofHAA_buckets (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 0 < k) (qMax : ℕ) (hqMax : 0 < qMax) (delta : ℕ) (hdelta : 0 < delta)
    (dMax : ℕ) (B : ℕ) (hB : 0 < B) (discFactor β θ : ℝ)
    (hdisc : 0 ≤ discFactor) (hθ : 0 ≤ θ)
    (fennelAlpha fennelGamma : ℝ)
    (mlPartition : (S : Finset V) →
      (BatchVertex S k → BatchVertex S k → ℝ) →
      (BatchVertex S k → ℝ) →
      ({v : V // v ∈ S} → Fin k)) :
    (ofHAA G k hk qMax hqMax delta hdelta dMax B hB discFactor β θ hdisc hθ
      fennelAlpha fennelGamma mlPartition).buckets = B := by
  simp only [ofHAA]

@[simp]
theorem ofHAA_fennelAlpha (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 0 < k) (qMax : ℕ) (hqMax : 0 < qMax) (delta : ℕ) (hdelta : 0 < delta)
    (dMax : ℕ) (B : ℕ) (hB : 0 < B) (discFactor β θ : ℝ)
    (hdisc : 0 ≤ discFactor) (hθ : 0 ≤ θ)
    (fennelAlpha fennelGamma : ℝ)
    (mlPartition : (S : Finset V) →
      (BatchVertex S k → BatchVertex S k → ℝ) →
      (BatchVertex S k → ℝ) →
      ({v : V // v ∈ S} → Fin k)) :
    (ofHAA G k hk qMax hqMax delta hdelta dMax B hB discFactor β θ hdisc hθ
      fennelAlpha fennelGamma mlPartition).fennelAlpha = fennelAlpha := by
  simp only [ofHAA]

@[simp]
theorem ofHAA_fennelGamma (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 0 < k) (qMax : ℕ) (hqMax : 0 < qMax) (delta : ℕ) (hdelta : 0 < delta)
    (dMax : ℕ) (B : ℕ) (hB : 0 < B) (discFactor β θ : ℝ)
    (hdisc : 0 ≤ discFactor) (hθ : 0 ≤ θ)
    (fennelAlpha fennelGamma : ℝ)
    (mlPartition : (S : Finset V) →
      (BatchVertex S k → BatchVertex S k → ℝ) →
      (BatchVertex S k → ℝ) →
      ({v : V // v ∈ S} → Fin k)) :
    (ofHAA G k hk qMax hqMax delta hdelta dMax B hB discFactor β θ hdisc hθ
      fennelAlpha fennelGamma mlPartition).fennelGamma = fennelGamma := by
  simp only [ofHAA]

/-- Canonical `BuffCutConfig` instantiated with **ANR** (Eq. `score:anr`, `main.tex:361-365`). -/
noncomputable def ofANR (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 0 < k) (qMax : ℕ) (hqMax : 0 < qMax) (delta : ℕ) (hdelta : 0 < delta)
    (dMax : ℕ) (B : ℕ) (hB : 0 < B) (discFactor : ℝ) (hdisc : 0 ≤ discFactor)
    (fennelAlpha fennelGamma : ℝ)
    (mlPartition : (S : Finset V) →
      (BatchVertex S k → BatchVertex S k → ℝ) →
      (BatchVertex S k → ℝ) →
      ({v : V // v ∈ S} → Fin k)) :
    BuffCutConfig V where
  graph := G
  k := k
  k_pos := hk
  qMax := qMax
  qMax_pos := hqMax
  delta := delta
  delta_pos := hdelta
  dMax := dMax
  buckets := B
  buckets_pos := hB
  scoreIdx := fun S v ↦ discretizeScore B hB discFactor (anr G S v)
  scoreIdx_mono := fun _ hsub ↦
    discretizeScore_mono hB hdisc (anr_mono G hsub _)
  scoreIdx_local := fun hloc ↦ by
    rw [anr_eq_of_inter_eq G hloc]
  fennelAlpha := fennelAlpha
  fennelGamma := fennelGamma
  mlPartition := mlPartition

/-- Canonical `BuffCutConfig` instantiated with **CBS** (Eq. `score:cbs`, `main.tex:182-185`). -/
noncomputable def ofCBS (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 0 < k) (qMax : ℕ) (hqMax : 0 < qMax) (delta : ℕ) (hdelta : 0 < delta)
    (dMax : ℕ) (B : ℕ) (hB : 0 < B) (discFactor θ : ℝ) (hdisc : 0 ≤ discFactor) (hθ : 0 ≤ θ)
    (fennelAlpha fennelGamma : ℝ)
    (mlPartition : (S : Finset V) →
      (BatchVertex S k → BatchVertex S k → ℝ) →
      (BatchVertex S k → ℝ) →
      ({v : V // v ∈ S} → Fin k)) :
    BuffCutConfig V where
  graph := G
  k := k
  k_pos := hk
  qMax := qMax
  qMax_pos := hqMax
  delta := delta
  delta_pos := hdelta
  dMax := dMax
  buckets := B
  buckets_pos := hB
  scoreIdx := fun S v ↦ discretizeScore B hB discFactor (cbs G dMax θ S v)
  scoreIdx_mono := fun _ hsub ↦
    discretizeScore_mono hB hdisc (cbs_mono G dMax hθ hsub _)
  scoreIdx_local := fun hloc ↦ by
    rw [cbs_eq_of_inter_eq G dMax θ hloc]
  fennelAlpha := fennelAlpha
  fennelGamma := fennelGamma
  mlPartition := mlPartition

end BuffCutConfig

/-! ### BuffCut Streaming State and Algorithm 1 Transitions (`main.tex:190-243`) -/

/-- State of sequential one-pass BuffCut (Algorithm 1, `main.tex:202`) together with exact
instrumented counters for priority-queue operations and per-edge `IncreaseKey` events. -/
structure BuffCutState (V : Type*) (k B : ℕ) where
  /-- Bounded priority buffer `Q` implemented by Algorithm 2 (`BucketPQ`). -/
  pq : BucketPQ V B
  /-- Active batch `B` of evicted nodes awaiting multilevel partitioning. -/
  batch : Finset V
  /-- Committed block assignment `block(·)` (`none` for unassigned vertices). -/
  assigned : V → Option (Fin k)
  /-- Set of vertices observed so far in the node stream. -/
  seen : Finset V
  /-- Logged `(trigger, updatedNeighbor)` pairs for every `Q.IncreaseKey` call. -/
  updateEvents : List (V × V)
  /-- Total `Q.Insert` calls performed. -/
  insertCount : ℕ
  /-- Total `Q.ExtractMax` calls performed. -/
  extractCount : ℕ
  /-- Cumulative `scanTop` loop iterations across all `Q.ExtractMax` calls. -/
  extractScanSteps : ℕ

namespace BuffCutConfig

variable (cfg : BuffCutConfig V)

/-- The set of vertices currently treated as assigned for buffer score computation:
committed vertices together with vertices admitted to the active batch `B`
(`main.tex:273`). -/
def scoredSet (st : BuffCutState V cfg.k cfg.buckets) : Finset V :=
  assignedSet st.assigned ∪ st.batch

/-- Initial state before reading the stream (`Q ← ∅`, `B ← ∅`, `block(v) ← ⊥`,
Algorithm 1 `main.tex:202`). -/
def initState : BuffCutState V cfg.k cfg.buckets where
  pq := BucketPQ.empty cfg.buckets cfg.buckets_pos
  batch := ∅
  assigned := fun _ ↦ none
  seen := ∅
  updateEvents := []
  insertCount := 0
  extractCount := 0
  extractScanSteps := 0

/-- `PartitionBatch(B, block(·), k)` (Algorithm 1, `main.tex:237-241`): commits block
assignments for all vertices in `st.batch` via `cfg.batchAssign` and clears `st.batch ← ∅`. -/
def partitionBatch (st : BuffCutState V cfg.k cfg.buckets) :
    BuffCutState V cfg.k cfg.buckets :=
  { st with
    assigned := extendAssign st.assigned (cfg.batchAssign st.assigned st.batch)
    batch := ∅ }

/-- Helper executing the `forEach w ∈ nbrs do Q.IncreaseKey(w, s(w))` loop (`main.tex:207-209`,
`217-219`) and recording each `(trigger, w)` update event. -/
def updateNeighborsLoop (score : V → Fin cfg.buckets) (trigger : V) :
    List V → BucketPQ V cfg.buckets × List (V × V) → BucketPQ V cfg.buckets × List (V × V)
  | [], acc => acc
  | w :: rest, (pq, evs) =>
    updateNeighborsLoop score trigger rest (pq.increaseKey w (score w), (trigger, w) :: evs)

/-- Exact loop invariant for `updateNeighborsLoop`: given a `Nodup` list `nbrs` of currently
buffered vertices whose scores monotonically increase from `scoreOld` to `scoreNew`, updating
all of `nbrs` preserves `BucketPQ.Valid`, queue size, membership set, updates `keyOf` on `nbrs`
to `scoreNew` while keeping all other keys at `scoreOld`, and prepends `(trigger, w)` for each
`w ∈ nbrs`. -/
private theorem updateNeighborsLoop_spec
    (scoreOld scoreNew : V → Fin cfg.buckets) (trigger : V)
    (nbrs : List V) (hnd : nbrs.Nodup)
    (pq : BucketPQ V cfg.buckets) (evs : List (V × V))
    (hval : pq.Valid)
    (hmem : ∀ w ∈ nbrs, pq.mem w)
    (hkey_in : ∀ w ∈ nbrs, pq.keyOf w = some (scoreOld w))
    (hkey_out : ∀ w, pq.mem w → w ∉ nbrs → pq.keyOf w = some (scoreNew w))
    (hmono : ∀ w ∈ nbrs, scoreOld w ≤ scoreNew w) :
    let res := cfg.updateNeighborsLoop scoreNew trigger nbrs (pq, evs)
    res.1.Valid ∧
      res.1.size = pq.size ∧
      res.1.memSet = pq.memSet ∧
      (∀ w, res.1.mem w → res.1.keyOf w = some (scoreNew w)) ∧
      res.2 = (nbrs.map (fun w ↦ (trigger, w))).reverse ++ evs := by
  induction nbrs generalizing pq evs with
  | nil =>
    refine ⟨hval, rfl, rfl, fun w hw ↦ hkey_out w hw (by simp only [List.not_mem_nil,
      not_false_eq_true]), by simp only [updateNeighborsLoop, List.map_nil, List.reverse_nil,
      List.nil_append]⟩
  | cons w rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hw_not_rest, hnd_rest⟩
    have hw_key : pq.keyOf w = some (scoreOld w) := hkey_in w (List.mem_cons_self ..)
    have hw_mono : scoreOld w ≤ scoreNew w := hmono w (List.mem_cons_self ..)
    obtain ⟨hval1, hkey1, hsz1⟩ := BucketPQ.valid_increaseKey hval hw_key hw_mono
    have hmem1_iff : ∀ u, (pq.increaseKey w (scoreNew w)).mem u ↔ pq.mem u := fun u ↦ by
      rw [BucketPQ.mem_iff_keyOf_isSome, BucketPQ.mem_iff_keyOf_isSome, hkey1]
      by_cases huw : u = w
      · subst huw
        simp only [Function.update_self, Option.isSome_some, hw_key]
      · simp only [Function.update_of_ne huw]
    have hmemSet1 : (pq.increaseKey w (scoreNew w)).memSet = pq.memSet := by
      ext u
      simp only [BucketPQ.mem_memSet, hmem1_iff]
    have hmem_rest : ∀ u ∈ rest, (pq.increaseKey w (scoreNew w)).mem u := fun u hu ↦
      (hmem1_iff u).mpr (hmem u (List.mem_cons_of_mem w hu))
    have hkey_in_rest : ∀ u ∈ rest, (pq.increaseKey w (scoreNew w)).keyOf u = some (scoreOld u) :=
      fun u hu ↦ by
        have huw : u ≠ w := fun h ↦ hw_not_rest (h ▸ hu)
        rw [hkey1, Function.update_of_ne huw]
        exact hkey_in u (List.mem_cons_of_mem w hu)
    have hkey_out_rest : ∀ u, (pq.increaseKey w (scoreNew w)).mem u → u ∉ rest →
        (pq.increaseKey w (scoreNew w)).keyOf u = some (scoreNew u) := fun u hu hu_not ↦ by
      rw [hkey1]
      by_cases huw : u = w
      · subst huw
        simp only [Function.update_self]
      · rw [Function.update_of_ne huw]
        exact hkey_out u ((hmem1_iff u).mp hu) (by
          simp only [List.mem_cons, not_or]
          exact ⟨huw, hu_not⟩)
    have hmono_rest : ∀ u ∈ rest, scoreOld u ≤ scoreNew u := fun u hu ↦
      hmono u (List.mem_cons_of_mem w hu)
    have hih := ih hnd_rest (pq.increaseKey w (scoreNew w)) ((trigger, w) :: evs)
      hval1 hmem_rest hkey_in_rest hkey_out_rest hmono_rest
    dsimp only [updateNeighborsLoop] at hih ⊢
    rcases hih with ⟨hv, hs, hms, hk, hev⟩
    refine ⟨hv, hs.trans hsz1, hms.trans hmemSet1, hk, ?_⟩
    rw [hev]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Single streaming arrival step for vertex `v` (Algorithm 1, `main.tex:204-225`):
1. If `d(v) > D_max`: assign `v` immediately via `hubAssign` and update buffered neighbors
   `u ∈ N(v) ∩ Q`.
2. Else: insert `v` into `Q` with score `scoreIdx (scoredSet st) v`.
3. If `|Q| = Q_max` and `|B| < δ`: evict `u ← Q.ExtractMax()`, admit `u` to `B`, and update
   buffered neighbors `w ∈ N(u) ∩ Q`.
4. If `|B| = δ`: run `PartitionBatch`. -/
noncomputable def stepNode (st : BuffCutState V cfg.k cfg.buckets) (v : V) :
    BuffCutState V cfg.k cfg.buckets :=
  let st1 : BuffCutState V cfg.k cfg.buckets :=
    if cfg.dMax < cfg.graph.degree v then
      let blk := cfg.hubAssign st.assigned v
      let assign1 := Function.update st.assigned v (some blk)
      let scored1 := assignedSet assign1 ∪ st.batch
      let nbrs := (cfg.graph.neighborFinset v ∩ st.pq.memSet).toList
      let res := cfg.updateNeighborsLoop (cfg.scoreIdx scored1) v nbrs (st.pq, st.updateEvents)
      { st with
        pq := res.1
        assigned := assign1
        seen := insert v st.seen
        updateEvents := res.2 }
    else
      let scoreV := cfg.scoreIdx (cfg.scoredSet st) v
      { st with
        pq := st.pq.insert v scoreV
        seen := insert v st.seen
        insertCount := st.insertCount + 1 }
  let st2 : BuffCutState V cfg.k cfg.buckets :=
    if st1.pq.size = cfg.qMax ∧ st1.batch.card < cfg.delta then
      match st1.pq.extractMax with
      | none => st1
      | some (u, pq', steps) =>
        let batch2 := insert u st1.batch
        let scored2 := assignedSet st1.assigned ∪ batch2
        let nbrs := (cfg.graph.neighborFinset u ∩ pq'.memSet).toList
        let res := cfg.updateNeighborsLoop (cfg.scoreIdx scored2) u nbrs (pq', st1.updateEvents)
        { st1 with
          pq := res.1
          batch := batch2
          updateEvents := res.2
          extractCount := st1.extractCount + 1
          extractScanSteps := st1.extractScanSteps + steps }
    else
      st1
  if st2.batch.card = cfg.delta then
    cfg.partitionBatch st2
  else
    st2

/-- Buffer flush loop `while Q ≠ ∅ do add Q.ExtractMax() to B; if |B| = δ then PartitionBatch`
(Algorithm 1, `main.tex:227-232`), structurally recursive on remaining buffer size `fuel`. -/
def flushPQ : ℕ → BuffCutState V cfg.k cfg.buckets → BuffCutState V cfg.k cfg.buckets
  | 0, st => st
  | fuel + 1, st =>
    match st.pq.extractMax with
    | none => st
    | some (u, pq', steps) =>
      let st1 : BuffCutState V cfg.k cfg.buckets :=
        { st with
          pq := pq'
          batch := insert u st.batch
          extractCount := st.extractCount + 1
          extractScanSteps := st.extractScanSteps + steps }
      let st2 := if st1.batch.card = cfg.delta then cfg.partitionBatch st1 else st1
      flushPQ fuel st2

/-- Complete end-of-stream flush (Algorithm 1, `main.tex:227-235`): drains `Q` in batches of
size `δ` and partitions any remaining partial batch `|B| > 0`. -/
def flush (st : BuffCutState V cfg.k cfg.buckets) : BuffCutState V cfg.k cfg.buckets :=
  let st1 := cfg.flushPQ st.pq.size st
  if 0 < st1.batch.card then cfg.partitionBatch st1 else st1

/-- Sequential one-pass BuffCut packaged as an upstream `Cslib.Streaming.Algorithm`
(`CslibFrontier.Computability.Streaming.Basic`). -/
noncomputable def streamingAlg :
    Cslib.Streaming.Algorithm (BuffCutState V cfg.k cfg.buckets) V (V → Option (Fin cfg.k)) where
  init := cfg.initState
  update := cfg.stepNode
  output := fun st ↦ (cfg.flush st).assigned

/-! ### Core Streaming Invariant and Preservation Theorems -/

/-- Comprehensive streaming invariant maintained across Algorithm 1 (`main.tex:190-243`):
1. `pq.Valid` (Bucket Priority Queue invariant, Algorithm 2).
2. Exact key synchronization: every buffered node `w ∈ Q` holds `scoreIdx (assigned ∪ batch) w`.
3. Disjointness of `assigned`, `batch`, and `pq.memSet`, covering `seen`.
4. Strict working-set bounds `|Q| < Q_max` and `|B| < δ` between arrivals (peak `≤ Q_max, δ`).
5. Hub bypass: every buffered node satisfies `d(v) ≤ D_max` (`main.tex:271`).
6. Per-edge update uniqueness: every logged event `(x, y)` is a graph edge with `x ∈ assigned ∪ B`,
   and the undirected edges `s(x, y)` of `updateEvents` are `Nodup` (`main.tex:314-316`).
7. Exact PQ operation counters (`insertCount = |{v ∈ seen | d(v) ≤ D_max}|`,
   `extractCount + |Q| = insertCount`, `extractScanSteps ≤ extractCount * (B - 1)`). -/
structure Inv (st : BuffCutState V cfg.k cfg.buckets) : Prop where
  /-- Bucket Priority Queue representation invariant (Algorithm 2). -/
  pq_valid : st.pq.Valid
  /-- Every buffered vertex carries its exact discretized buffer score. -/
  key_sync : ∀ w, st.pq.mem w → st.pq.keyOf w = some (cfg.scoreIdx (cfg.scoredSet st) w)
  /-- Committed vertices and active batch are disjoint. -/
  disj_assigned_batch : Disjoint (assignedSet st.assigned) st.batch
  /-- Committed vertices and buffered vertices are disjoint. -/
  disj_assigned_pq : Disjoint (assignedSet st.assigned) st.pq.memSet
  /-- Active batch and buffered vertices are disjoint. -/
  disj_batch_pq : Disjoint st.batch st.pq.memSet
  /-- Committed, batched, and buffered vertices partition `seen`. -/
  cover_seen : assignedSet st.assigned ∪ st.batch ∪ st.pq.memSet = st.seen
  /-- Buffer size is strictly below `Q_max` between arrivals (so peak size is `≤ Q_max`). -/
  pq_size_lt : st.pq.size < cfg.qMax
  /-- Batch size is strictly below `δ` between arrivals (so peak size is `≤ δ`). -/
  batch_card_lt : st.batch.card < cfg.delta
  /-- Hub bypass: no hub (`d(v) > D_max`) ever resides in `Q`. -/
  hub_bypass : ∀ v, st.pq.mem v → cfg.graph.degree v ≤ cfg.dMax
  /-- Every logged `IncreaseKey` event `(x, y)` corresponds to a graph edge `{x, y} ∈ E(G)`. -/
  events_adj : ∀ p ∈ st.updateEvents, cfg.graph.Adj p.1 p.2
  /-- Every logged `IncreaseKey` event has its trigger already in `assigned ∪ batch`. -/
  events_trigger_scored : ∀ p ∈ st.updateEvents, p.1 ∈ cfg.scoredSet st
  /-- Each undirected edge appears at most once in `updateEvents`. -/
  events_edges_nodup : (st.updateEvents.map fun p ↦ s(p.1, p.2)).Nodup
  /-- `insertCount` equals the number of non-hub vertices seen so far. -/
  insertCount_eq : st.insertCount = (st.seen.filter fun v ↦ cfg.graph.degree v ≤ cfg.dMax).card
  /-- Balance of PQ insertions and extractions: `extractCount + |Q| = insertCount`. -/
  extractCount_add_size : st.extractCount + st.pq.size = st.insertCount
  /-- Cumulative `scanTop` iterations are bounded by `extractCount * (B - 1)`. -/
  scanSteps_le : st.extractScanSteps ≤ st.extractCount * (cfg.buckets - 1)

/-- The initial state `initState` satisfies `Inv`. -/
theorem inv_initState : cfg.Inv cfg.initState where
  pq_valid := BucketPQ.valid_empty cfg.buckets cfg.buckets_pos
  key_sync := fun w hw ↦ absurd hw (BucketPQ.not_mem_empty _ _ w)
  disj_assigned_batch := Finset.disjoint_empty_right _
  disj_assigned_pq := by
    have hempty : (BucketPQ.empty (V := V) cfg.buckets cfg.buckets_pos).memSet = ∅ := by
      ext v
      simp only [BucketPQ.mem_memSet, BucketPQ.not_mem_empty, Finset.notMem_empty]
    simp only [initState, hempty, Finset.disjoint_empty_right]
  disj_batch_pq := Finset.disjoint_empty_left _
  cover_seen := by
    ext v
    simp only [initState, Finset.mem_union, mem_assignedSet, Option.isSome_none,
      Bool.false_eq_true, Finset.notMem_empty, BucketPQ.mem_memSet, BucketPQ.not_mem_empty,
      or_self]
  pq_size_lt := by
    simp only [initState, BucketPQ.size_empty]
    exact cfg.qMax_pos
  batch_card_lt := by
    simp only [initState, Finset.card_empty]
    exact cfg.delta_pos
  hub_bypass := fun v hv ↦ absurd hv (BucketPQ.not_mem_empty _ _ v)
  events_adj := fun _ hp ↦ by simp only [initState, List.not_mem_nil] at hp
  events_trigger_scored := fun _ hp ↦ by simp only [initState, List.not_mem_nil] at hp
  events_edges_nodup := List.nodup_nil
  insertCount_eq := by
    simp only [initState, Finset.filter_empty, Finset.card_empty]
  extractCount_add_size := by
    simp only [initState, BucketPQ.size_empty, add_zero]
  scanSteps_le := by
    simp only [initState, zero_mul, le_refl]

/-- Helper: `partitionBatch` preserves `scoredSet`, `pq`, `seen`, `updateEvents`, and all PQ
counters while emptying `batch` into `assigned`. -/
private theorem partitionBatch_scoredSet {st : BuffCutState V cfg.k cfg.buckets} :
    assignedSet (cfg.partitionBatch st).assigned = cfg.scoredSet st := by
  ext v
  simp only [partitionBatch, scoredSet, Finset.mem_union, mem_assignedSet]
  by_cases hv : v ∈ st.batch
  · rw [extendAssign_of_mem _ _ hv]
    simp only [Option.isSome_some, hv, or_true]
  · rw [extendAssign_of_notMem _ _ hv]
    simp only [hv, or_false]

omit [Fintype V] [DecidableEq V] in
/-- Helper: prepending `(trigger, w)` for a `Nodup` list `nbrs` of neighbors not in `S` preserves
undirected-edge `Nodup` when all prior events have their first coordinate in `S`. -/
private theorem nodup_prepend_edges {S : Finset V} {trigger : V} {nbrs : List V}
    {evs : List (V × V)}
    (hnd_nbrs : nbrs.Nodup)
    (hnd_evs : (evs.map fun p ↦ s(p.1, p.2)).Nodup)
    (htrig_notS : trigger ∉ S)
    (hnbrs_notS : ∀ w ∈ nbrs, w ∉ S)
    (hevs_inS : ∀ p ∈ evs, p.1 ∈ S) :
    (((nbrs.map fun w ↦ (trigger, w)).reverse ++ evs).map fun p ↦ s(p.1, p.2)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, hnd_evs, ?_⟩
  · rw [List.map_reverse, List.nodup_reverse, List.map_map]
    refine hnd_nbrs.map ?_
    intro w₁ w₂ heq
    have heq' : s(trigger, w₁) = s(trigger, w₂) := heq
    have hmem : w₁ ∈ s(trigger, w₂) := heq' ▸ Sym2.mem_mk_right trigger w₁
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · have hmem2 : w₂ ∈ s(w₁, w₁) := heq'.symm ▸ Sym2.mem_mk_right w₁ w₂
      rcases Sym2.mem_iff.mp hmem2 with rfl | rfl <;> rfl
    · rfl
  · intro e₁ he1 e₂ he2 hEq
    subst hEq
    rw [List.mem_map] at he1
    rw [List.mem_map] at he2
    rcases he1 with ⟨⟨x, y⟩, hxy1, rfl⟩
    rcases he2 with ⟨⟨a, b⟩, hab2, heq⟩
    rw [List.mem_reverse, List.mem_map] at hxy1
    rcases hxy1 with ⟨w, hw, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    have haS : a ∈ S := hevs_inS (a, b) hab2
    have ha_mem : a ∈ s(trigger, w) := by
      rw [← heq]
      exact Sym2.mem_mk_left a b
    rcases Sym2.mem_iff.mp ha_mem with rfl | rfl
    · exact htrig_notS haS
    · exact hnbrs_notS a hw haS

/-- Helper: adding a vertex `x` to `S` changes `N(w) ∩ S` only for neighbors `w ∈ N(x)`. -/
private theorem neighborFinset_inter_insert_eq_of_not_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {x w : V} (hna : ¬ G.Adj x w) :
    G.neighborFinset w ∩ insert x S = G.neighborFinset w ∩ S := by
  ext u
  simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hwu, rfl | huS⟩
    · exact absurd hwu.symm hna
    · exact ⟨hwu, huS⟩
  · rintro ⟨hwu, huS⟩
    exact ⟨hwu, Or.inr huS⟩

/-- Helper: `stepNode` preserves the full streaming invariant `Inv` on any unseen vertex `v ∉ seen`.
-/
theorem inv_stepNode {st : BuffCutState V cfg.k cfg.buckets} (hinv : cfg.Inv st)
    {v : V} (hv_unseen : v ∉ st.seen) :
    cfg.Inv (cfg.stepNode st v) ∧ (cfg.stepNode st v).seen = insert v st.seen := by
  have hv_not_ass : v ∉ assignedSet st.assigned := fun h ↦
    hv_unseen (hinv.cover_seen ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hv_not_batch : v ∉ st.batch := fun h ↦
    hv_unseen (hinv.cover_seen ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hv_not_pq : ¬ st.pq.mem v := fun h ↦
    hv_unseen (hinv.cover_seen ▸ Finset.mem_union_right _ (BucketPQ.mem_memSet.mpr h))
  have hv_not_scored : v ∉ cfg.scoredSet st := fun h ↦ by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hv_not_ass h1
    · exact hv_not_batch h2
  -- Phase 1: Hub immediate assignment or Buffer insertion (`st1`)
  by_cases hhub : cfg.dMax < cfg.graph.degree v
  · -- Branch 1a: Hub (`d(v) > D_max`): assign immediately, update buffered neighbors, no eviction
    set blk := cfg.hubAssign st.assigned v
    set assign1 := Function.update st.assigned v (some blk)
    set scored1 := assignedSet assign1 ∪ st.batch
    set nbrs := (cfg.graph.neighborFinset v ∩ st.pq.memSet).toList
    set res := cfg.updateNeighborsLoop (cfg.scoreIdx scored1) v nbrs (st.pq, st.updateEvents)
    have hass1 : assignedSet assign1 = insert v (assignedSet st.assigned) := by
      ext u
      simp only [mem_assignedSet, Finset.mem_insert, assign1]
      by_cases huv : u = v
      · subst huv
        simp only [Function.update_self, Option.isSome_some, true_or]
      · simp only [Function.update_of_ne huv, huv, false_or]
    have hscored1 : scored1 = insert v (cfg.scoredSet st) := by
      simp only [scored1, hass1, scoredSet, Finset.insert_union]
    have hsub1 : cfg.scoredSet st ⊆ scored1 := hscored1 ▸ Finset.subset_insert v _
    have hupd := cfg.updateNeighborsLoop_spec (cfg.scoreIdx (cfg.scoredSet st))
      (cfg.scoreIdx scored1) v nbrs (Finset.nodup_toList _) st.pq st.updateEvents hinv.pq_valid
      (fun w hw ↦ BucketPQ.mem_memSet.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hw)).2)
      (fun w hw ↦ hinv.key_sync w
        (BucketPQ.mem_memSet.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hw)).2))
      (fun w hw hwnot ↦ by
        rw [hinv.key_sync w hw]
        congr 1
        refine cfg.scoreIdx_local ?_
        have hna : ¬ cfg.graph.Adj v w := fun hadj ↦
          hwnot (Finset.mem_toList.mpr
            (Finset.mem_inter.mpr ⟨(cfg.graph.mem_neighborFinset v w).mpr hadj,
              BucketPQ.mem_memSet.mpr hw⟩))
        rw [hscored1, neighborFinset_inter_insert_eq_of_not_adj hna])
      (fun w hw ↦ cfg.scoreIdx_mono
        (hinv.hub_bypass w (BucketPQ.mem_memSet.mp
          (Finset.mem_inter.mp (Finset.mem_toList.mp hw)).2))
        hsub1)
    rcases hupd with ⟨hval1, hsz1, hms1, hkey1, hev1⟩
    have hstep_eq : cfg.stepNode st v =
        { st with
          pq := res.1
          assigned := assign1
          seen := insert v st.seen
          updateEvents := res.2 } := by
      unfold stepNode
      dsimp only
      rw [ite_eq_left hhub]
      have hnot_evict : ¬ (res.1.size = cfg.qMax ∧ st.batch.card < cfg.delta) := by
        intro ⟨hEq, _⟩
        have hlt := hinv.pq_size_lt
        rw [hsz1] at hEq
        omega
      have hnot_part : ¬ (st.batch.card = cfg.delta) := Nat.ne_of_lt hinv.batch_card_lt
      change (let st2 : BuffCutState V cfg.k cfg.buckets :=
          if res.1.size = cfg.qMax ∧ st.batch.card < cfg.delta then _ else _
        if st2.batch.card = cfg.delta then _ else st2) = _
      dsimp only
      rw [ite_eq_right hnot_evict, ite_eq_right hnot_part]
    rw [hstep_eq]
    refine ⟨?_, rfl⟩
    refine
      { pq_valid := hval1
        key_sync := hkey1
        disj_assigned_batch := by
          rw [hass1]
          exact Finset.disjoint_insert_left.mpr ⟨hv_not_batch, hinv.disj_assigned_batch⟩
        disj_assigned_pq := by
          rw [hass1, hms1]
          exact Finset.disjoint_insert_left.mpr
            ⟨fun h ↦ hv_not_pq (BucketPQ.mem_memSet.mp h), hinv.disj_assigned_pq⟩
        disj_batch_pq := hms1 ▸ hinv.disj_batch_pq
        cover_seen := by
          rw [hass1, hms1]
          ext u
          have := hinv.cover_seen
          simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (((rfl | hu1) | hu2) | hu3)
            · exact Or.inl rfl
            · exact Or.inr (this ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hu1))
            · exact Or.inr (this ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hu2))
            · exact Or.inr (this ▸ Finset.mem_union_right _ hu3)
          · rintro (rfl | hu)
            · exact Or.inl (Or.inl (Or.inl rfl))
            · rw [← this] at hu
              rcases Finset.mem_union.mp hu with h12 | h3
              · rcases Finset.mem_union.mp h12 with h1 | h2
                · exact Or.inl (Or.inl (Or.inr h1))
                · exact Or.inl (Or.inr h2)
              · exact Or.inr h3
        pq_size_lt := hsz1 ▸ hinv.pq_size_lt
        batch_card_lt := hinv.batch_card_lt
        hub_bypass := fun u hu ↦
          hinv.hub_bypass u (BucketPQ.mem_memSet.mp (hms1 ▸ BucketPQ.mem_memSet.mpr hu))
        events_adj := fun p hp ↦ by
          rw [hev1, List.mem_append] at hp
          rcases hp with hp1 | hp2
          · rw [List.mem_reverse, List.mem_map] at hp1
            rcases hp1 with ⟨w, hw, rfl⟩
            exact (cfg.graph.mem_neighborFinset v w).mp
              (Finset.mem_inter.mp (Finset.mem_toList.mp hw)).1
          · exact hinv.events_adj p hp2
        events_trigger_scored := fun p hp ↦ by
          change p.1 ∈ scored1
          rw [hev1, List.mem_append] at hp
          rcases hp with hp1 | hp2
          · rw [List.mem_reverse, List.mem_map] at hp1
            rcases hp1 with ⟨w, _, rfl⟩
            exact hscored1 ▸ Finset.mem_insert_self v _
          · exact hsub1 (hinv.events_trigger_scored p hp2)
        events_edges_nodup := by
          rw [hev1]
          refine nodup_prepend_edges (Finset.nodup_toList _) hinv.events_edges_nodup hv_not_scored
            (fun w hw hws ↦ ?_) hinv.events_trigger_scored
          have hw_pq : w ∈ st.pq.memSet := (Finset.mem_inter.mp (Finset.mem_toList.mp hw)).2
          rcases Finset.mem_union.mp hws with h1 | h2
          · exact Finset.disjoint_left.mp hinv.disj_assigned_pq h1 hw_pq
          · exact Finset.disjoint_left.mp hinv.disj_batch_pq h2 hw_pq
        insertCount_eq := by
          have hnotle : ¬ cfg.graph.degree v ≤ cfg.dMax := Nat.not_le.mpr hhub
          rw [Finset.filter_insert, ite_eq_right hnotle]
          exact hinv.insertCount_eq
        extractCount_add_size := by
          rw [hsz1]
          exact hinv.extractCount_add_size
        scanSteps_le := hinv.scanSteps_le }
  · -- Branch 1b: Non-hub (`d(v) ≤ D_max`): insert into `Q`, optionally evict and partition batch
    have hv_le : cfg.graph.degree v ≤ cfg.dMax := Nat.le_of_not_lt hhub
    set scoreV := cfg.scoreIdx (cfg.scoredSet st) v
    set pq1 := st.pq.insert v scoreV
    have hval1 : pq1.Valid := BucketPQ.valid_insert hinv.pq_valid hv_not_pq scoreV
    have hsz1 : pq1.size = st.pq.size + 1 := BucketPQ.size_insert st.pq v scoreV
    have hkey1_eq : pq1.keyOf = Function.update st.pq.keyOf v (some scoreV) :=
      BucketPQ.keyOf_insert st.pq v scoreV
    have hms1 : pq1.memSet = insert v st.pq.memSet := by
      ext u
      simp only [BucketPQ.mem_memSet, BucketPQ.mem_iff_keyOf_isSome, hkey1_eq, Finset.mem_insert]
      by_cases huv : u = v
      · subst huv
        simp only [Function.update_self, Option.isSome_some, true_or]
      · simp only [Function.update_of_ne huv, huv, false_or]
    have hkey1 : ∀ w, pq1.mem w → pq1.keyOf w = some (cfg.scoreIdx (cfg.scoredSet st) w) :=
      fun w hw ↦ by
        rw [hkey1_eq]
        by_cases hwv : w = v
        · subst hwv
          simp only [Function.update_self, scoreV]
        · rw [Function.update_of_ne hwv]
          have hmem_old : st.pq.mem w := by
            have := BucketPQ.mem_memSet.mpr hw
            rw [hms1, Finset.mem_insert] at this
            exact BucketPQ.mem_memSet.mp (this.resolve_left hwv)
          exact hinv.key_sync w hmem_old
    have hhub1 : ∀ u, pq1.mem u → cfg.graph.degree u ≤ cfg.dMax := fun u hu ↦ by
      have hu' := BucketPQ.mem_memSet.mpr hu
      rw [hms1, Finset.mem_insert] at hu'
      rcases hu' with rfl | hu_old
      · exact hv_le
      · exact hinv.hub_bypass u (BucketPQ.mem_memSet.mp hu_old)
    have hfilter_ins :
        (insert v st.seen |>.filter fun u ↦ cfg.graph.degree u ≤ cfg.dMax).card =
          st.insertCount + 1 := by
      rw [Finset.filter_insert, ite_eq_left hv_le,
        Finset.card_insert_of_notMem (fun h ↦ hv_unseen (Finset.mem_filter.mp h).1),
        hinv.insertCount_eq]
    by_cases hfull : pq1.size = cfg.qMax
    · -- Subbranch 1b-i: Buffer reached `Q_max` → evict top `u`, update `N(u) ∩ Q`, maybe partition
      have hpos1 : 0 < pq1.size := hfull.symm ▸ cfg.qMax_pos
      obtain ⟨u, pq', steps, hext, hval', hu_key, _, hkey'_eq, hsz', hsteps_top, _⟩ :=
        BucketPQ.extractMax_spec hval1 hpos1
      have hsteps_le : steps ≤ cfg.buckets - 1 := by
        have := pq1.top.isLt
        omega
      have hu_mem1 : pq1.mem u :=
        (BucketPQ.mem_iff_keyOf_isSome pq1 u).mpr (by rw [hu_key]; rfl)
      have hms' : pq'.memSet = pq1.memSet.erase u := by
        ext w
        simp only [BucketPQ.mem_memSet, BucketPQ.mem_iff_keyOf_isSome, hkey'_eq, Finset.mem_erase]
        by_cases hwu : w = u
        · subst hwu
          rw [Function.update_self]
          simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, not_true_eq_false, false_and]
        · rw [Function.update_of_ne hwu]
          simp only [ne_eq, hwu, not_false_eq_true, true_and]
      have hu_not_ass : u ∉ assignedSet st.assigned := by
        have hu_in : u ∈ insert v st.pq.memSet := hms1 ▸ BucketPQ.mem_memSet.mpr hu_mem1
        rcases Finset.mem_insert.mp hu_in with rfl | hu_pq
        · exact hv_not_ass
        · exact Finset.disjoint_right.mp hinv.disj_assigned_pq hu_pq
      have hu_not_batch : u ∉ st.batch := by
        have hu_in : u ∈ insert v st.pq.memSet := hms1 ▸ BucketPQ.mem_memSet.mpr hu_mem1
        rcases Finset.mem_insert.mp hu_in with rfl | hu_pq
        · exact hv_not_batch
        · exact Finset.disjoint_right.mp hinv.disj_batch_pq hu_pq
      have hu_not_scored : u ∉ cfg.scoredSet st := fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hu_not_ass h1
        · exact hu_not_batch h2
      set batch2 := insert u st.batch
      set scored2 := assignedSet st.assigned ∪ batch2
      have hscored2 : scored2 = insert u (cfg.scoredSet st) := by
        simp only [scored2, batch2, scoredSet, Finset.union_insert]
      have hsub2 : cfg.scoredSet st ⊆ scored2 := hscored2 ▸ Finset.subset_insert u _
      set nbrs := (cfg.graph.neighborFinset u ∩ pq'.memSet).toList
      set res := cfg.updateNeighborsLoop (cfg.scoreIdx scored2) u nbrs (pq', st.updateEvents)
      have hmem'_imp : ∀ w, pq'.mem w → pq1.mem w ∧ w ≠ u := fun w hw ↦ by
        have h := BucketPQ.mem_memSet.mpr hw
        rw [hms', Finset.mem_erase] at h
        exact ⟨BucketPQ.mem_memSet.mp h.2, h.1⟩
      have hkey'_old : ∀ w, pq'.mem w → pq'.keyOf w = some (cfg.scoreIdx (cfg.scoredSet st) w) :=
        fun w hw ↦ by
          obtain ⟨hw1, hne⟩ := hmem'_imp w hw
          rw [hkey'_eq, Function.update_of_ne hne]
          exact hkey1 w hw1
      have hupd := cfg.updateNeighborsLoop_spec (cfg.scoreIdx (cfg.scoredSet st))
        (cfg.scoreIdx scored2) u nbrs (Finset.nodup_toList _) pq' st.updateEvents hval'
        (fun w hw ↦ BucketPQ.mem_memSet.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hw)).2)
        (fun w hw ↦ hkey'_old w
          (BucketPQ.mem_memSet.mp (Finset.mem_inter.mp (Finset.mem_toList.mp hw)).2))
        (fun w hw hwnot ↦ by
          rw [hkey'_old w hw]
          congr 1
          refine cfg.scoreIdx_local ?_
          have hna : ¬ cfg.graph.Adj u w := fun hadj ↦
            hwnot (Finset.mem_toList.mpr
              (Finset.mem_inter.mpr ⟨(cfg.graph.mem_neighborFinset u w).mpr hadj,
                BucketPQ.mem_memSet.mpr hw⟩))
          rw [hscored2, neighborFinset_inter_insert_eq_of_not_adj hna])
        (fun w hw ↦ cfg.scoreIdx_mono
          (hhub1 w (hmem'_imp w (BucketPQ.mem_memSet.mp
            (Finset.mem_inter.mp (Finset.mem_toList.mp hw)).2)).1)
          hsub2)
      rcases hupd with ⟨hval2, hsz2, hms2, hkey2, hev2⟩
      let st2 : BuffCutState V cfg.k cfg.buckets :=
        { pq := res.1
          batch := batch2
          assigned := st.assigned
          seen := insert v st.seen
          updateEvents := res.2
          insertCount := st.insertCount + 1
          extractCount := st.extractCount + 1
          extractScanSteps := st.extractScanSteps + steps }
      have hst2_eq :
          cfg.stepNode st v = if st2.batch.card = cfg.delta then cfg.partitionBatch st2 else st2 :=
        by
        unfold stepNode
        dsimp only
        rw [ite_eq_right hhub]
        have hcond : pq1.size = cfg.qMax ∧ st.batch.card < cfg.delta :=
          ⟨hfull, hinv.batch_card_lt⟩
        rw [ite_eq_left hcond]
        dsimp only [pq1, scoreV] at hext
        rw [hext]
      have hbatch2_card : batch2.card = st.batch.card + 1 :=
        Finset.card_insert_of_notMem hu_not_batch
      have hdisj_ab2 : Disjoint (assignedSet st.assigned) batch2 :=
        Finset.disjoint_insert_right.mpr ⟨hu_not_ass, hinv.disj_assigned_batch⟩
      have hdisj_ap2 : Disjoint (assignedSet st.assigned) res.1.memSet := by
        rw [hms2, hms']
        refine Finset.disjoint_left.mpr fun w hwA hwP ↦ ?_
        have hw1 := (Finset.mem_erase.mp hwP).2
        rw [hms1, Finset.mem_insert] at hw1
        rcases hw1 with rfl | hw_old
        · exact hv_not_ass hwA
        · exact Finset.disjoint_left.mp hinv.disj_assigned_pq hwA hw_old
      have hdisj_bp2 : Disjoint batch2 res.1.memSet := by
        rw [hms2, hms']
        refine Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase u _, ?_⟩
        refine Finset.disjoint_left.mpr fun w hwB hwP ↦ ?_
        have hw1 := (Finset.mem_erase.mp hwP).2
        rw [hms1, Finset.mem_insert] at hw1
        rcases hw1 with rfl | hw_old
        · exact hv_not_batch hwB
        · exact Finset.disjoint_left.mp hinv.disj_batch_pq hwB hw_old
      have hcover2 : assignedSet st.assigned ∪ batch2 ∪ res.1.memSet = insert v st.seen := by
        rw [hms2, hms']
        ext w
        have hcov := hinv.cover_seen
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, batch2]
        constructor
        · rintro ((hwA | (rfl | hwB)) | ⟨_, hw1⟩)
          · exact Or.inr (hcov ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hwA))
          · have hu1 := hms1 ▸ BucketPQ.mem_memSet.mpr hu_mem1
            rcases Finset.mem_insert.mp hu1 with rfl | hu_old
            · exact Or.inl rfl
            · exact Or.inr (hcov ▸ Finset.mem_union_right _ hu_old)
          · exact Or.inr (hcov ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hwB))
          · rw [hms1, Finset.mem_insert] at hw1
            rcases hw1 with rfl | hw_old
            · exact Or.inl rfl
            · exact Or.inr (hcov ▸ Finset.mem_union_right _ hw_old)
        · rintro (rfl | hwS)
          · by_cases hwu : w = u
            · exact Or.inl (Or.inr (Or.inl hwu))
            · exact Or.inr ⟨hwu, hms1 ▸ Finset.mem_insert_self w _⟩
          · rw [← hcov] at hwS
            rcases Finset.mem_union.mp hwS with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr (Or.inr h2))
            · by_cases hwu : w = u
              · exact Or.inl (Or.inr (Or.inl hwu))
              · exact Or.inr ⟨hwu, hms1 ▸ Finset.mem_insert_of_mem h3⟩
      have hhub2 : ∀ w, res.1.mem w → cfg.graph.degree w ≤ cfg.dMax := fun w hw ↦ by
        have hw' : pq'.mem w := BucketPQ.mem_memSet.mp (hms2 ▸ BucketPQ.mem_memSet.mpr hw)
        exact hhub1 w (hmem'_imp w hw').1
      have hev_adj2 : ∀ p ∈ res.2, cfg.graph.Adj p.1 p.2 := fun p hp ↦ by
        rw [hev2, List.mem_append] at hp
        rcases hp with hp1 | hp2
        · rw [List.mem_reverse, List.mem_map] at hp1
          rcases hp1 with ⟨w, hw, rfl⟩
          exact (cfg.graph.mem_neighborFinset u w).mp
            (Finset.mem_inter.mp (Finset.mem_toList.mp hw)).1
        · exact hinv.events_adj p hp2
      have hev_trig2 : ∀ p ∈ res.2, p.1 ∈ scored2 := fun p hp ↦ by
        rw [hev2, List.mem_append] at hp
        rcases hp with hp1 | hp2
        · rw [List.mem_reverse, List.mem_map] at hp1
          rcases hp1 with ⟨w, _, rfl⟩
          exact hscored2 ▸ Finset.mem_insert_self u _
        · exact hsub2 (hinv.events_trigger_scored p hp2)
      have hev_nd2 : (res.2.map fun p ↦ s(p.1, p.2)).Nodup := by
        rw [hev2]
        refine nodup_prepend_edges (Finset.nodup_toList _) hinv.events_edges_nodup hu_not_scored
          (fun w hw hws ↦ ?_) hinv.events_trigger_scored
        have hw_pq' : w ∈ pq'.memSet := (Finset.mem_inter.mp (Finset.mem_toList.mp hw)).2
        have hw_res : w ∈ res.1.memSet := hms2.symm ▸ hw_pq'
        rcases Finset.mem_union.mp hws with h1 | h2
        · exact Finset.disjoint_left.mp hdisj_ap2 h1 hw_res
        · exact Finset.disjoint_left.mp hdisj_bp2 (Finset.mem_insert_of_mem h2) hw_res
      have hscan2 : st.extractScanSteps + steps ≤ (st.extractCount + 1) * (cfg.buckets - 1) := by
        have := hinv.scanSteps_le
        calc st.extractScanSteps + steps
            ≤ st.extractCount * (cfg.buckets - 1) + (cfg.buckets - 1) :=
              Nat.add_le_add this hsteps_le
          _ = (st.extractCount + 1) * (cfg.buckets - 1) := by ring
      rw [hst2_eq]
      by_cases hbfull : batch2.card = cfg.delta
      · have hbfull2 : st2.batch.card = cfg.delta := hbfull
        rw [ite_eq_left hbfull2]
        have hpart_sc : assignedSet (cfg.partitionBatch st2).assigned = scored2 :=
          cfg.partitionBatch_scoredSet
        have hpart_sc2 : cfg.scoredSet (cfg.partitionBatch st2) = scored2 := by
          change assignedSet (cfg.partitionBatch st2).assigned ∪ ∅ = scored2
          rw [Finset.union_empty, hpart_sc]
        refine ⟨?_, rfl⟩
        exact
          { pq_valid := hval2
            key_sync := fun w hw ↦ by rw [hpart_sc2]; exact hkey2 w hw
            disj_assigned_batch := Finset.disjoint_empty_right _
            disj_assigned_pq := by
              rw [hpart_sc]
              exact Finset.disjoint_union_left.mpr ⟨hdisj_ap2, hdisj_bp2⟩
            disj_batch_pq := Finset.disjoint_empty_left _
            cover_seen := by
              change assignedSet (cfg.partitionBatch st2).assigned ∪ ∅ ∪ res.1.memSet =
                insert v st.seen
              rw [Finset.union_empty, hpart_sc]
              exact hcover2
            pq_size_lt := by
              change res.1.size < cfg.qMax
              rw [hsz2]
              omega
            batch_card_lt := by
              simp only [partitionBatch, Finset.card_empty]
              exact cfg.delta_pos
            hub_bypass := hhub2
            events_adj := hev_adj2
            events_trigger_scored := fun p hp ↦ hpart_sc2.symm ▸ hev_trig2 p hp
            events_edges_nodup := hev_nd2
            insertCount_eq := hfilter_ins.symm
            extractCount_add_size := by
              change st.extractCount + 1 + res.1.size = st.insertCount + 1
              have := hinv.extractCount_add_size
              rw [hsz2]
              omega
            scanSteps_le := hscan2 }
      · have hbfull2 : st2.batch.card ≠ cfg.delta := hbfull
        rw [ite_eq_right hbfull2]
        refine ⟨?_, rfl⟩
        exact
          { pq_valid := hval2
            key_sync := hkey2
            disj_assigned_batch := hdisj_ab2
            disj_assigned_pq := hdisj_ap2
            disj_batch_pq := hdisj_bp2
            cover_seen := hcover2
            pq_size_lt := by
              change res.1.size < cfg.qMax
              rw [hsz2]
              omega
            batch_card_lt := by
              have := hinv.batch_card_lt
              change batch2.card < cfg.delta
              omega
            hub_bypass := hhub2
            events_adj := hev_adj2
            events_trigger_scored := hev_trig2
            events_edges_nodup := hev_nd2
            insertCount_eq := hfilter_ins.symm
            extractCount_add_size := by
              change st.extractCount + 1 + res.1.size = st.insertCount + 1
              have := hinv.extractCount_add_size
              rw [hsz2]
              omega
            scanSteps_le := hscan2 }
    · -- Subbranch 1b-ii: Buffer strictly below `Q_max` after insertion → no eviction
      have hstep_eq : cfg.stepNode st v =
          { st with pq := pq1, seen := insert v st.seen, insertCount := st.insertCount + 1 } := by
        unfold stepNode
        dsimp only
        rw [ite_eq_right hhub]
        have hnot_evict : ¬ (pq1.size = cfg.qMax ∧ st.batch.card < cfg.delta) := fun h ↦ hfull h.1
        have hnot_part : ¬ (st.batch.card = cfg.delta) := Nat.ne_of_lt hinv.batch_card_lt
        simp only [pq1, scoreV, hnot_evict, ↓reduceIte, hnot_part]
      rw [hstep_eq]
      refine ⟨?_, rfl⟩
      exact
        { pq_valid := hval1
          key_sync := hkey1
          disj_assigned_batch := hinv.disj_assigned_batch
          disj_assigned_pq := by
            rw [hms1]
            exact Finset.disjoint_insert_right.mpr ⟨hv_not_ass, hinv.disj_assigned_pq⟩
          disj_batch_pq := by
            rw [hms1]
            exact Finset.disjoint_insert_right.mpr ⟨hv_not_batch, hinv.disj_batch_pq⟩
          cover_seen := by
            rw [hms1, Finset.union_insert, hinv.cover_seen]
          pq_size_lt := by
            change pq1.size < cfg.qMax
            have := hinv.pq_size_lt
            omega
          batch_card_lt := hinv.batch_card_lt
          hub_bypass := hhub1
          events_adj := hinv.events_adj
          events_trigger_scored := hinv.events_trigger_scored
          events_edges_nodup := hinv.events_edges_nodup
          insertCount_eq := hfilter_ins.symm
          extractCount_add_size := by
            change st.extractCount + pq1.size = st.insertCount + 1
            have := hinv.extractCount_add_size
            omega
          scanSteps_le := hinv.scanSteps_le }

/-- Multi-step invariant preservation over any `Nodup` vertex stream `s` (`Cslib.Streaming`). -/
theorem inv_stateFrom {st : BuffCutState V cfg.k cfg.buckets} (hinv : cfg.Inv st)
    {s : List V} (hnd : s.Nodup) (hdisj : ∀ v ∈ s, v ∉ st.seen) :
    let st' := cfg.streamingAlg.stateFrom st s
    cfg.Inv st' ∧ st'.seen = st.seen ∪ s.toFinset := by
  induction s generalizing st with
  | nil =>
    exact ⟨hinv, by simp only [Cslib.Streaming.Algorithm.stateFrom_nil, List.toFinset_nil,
      Finset.union_empty]⟩
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd
    have hv : v ∉ st.seen := hdisj v (List.mem_cons_self ..)
    obtain ⟨hinv1, hseen1⟩ := cfg.inv_stepNode hinv hv
    have hdisj_rest : ∀ u ∈ rest, u ∉ (cfg.stepNode st v).seen := fun u hu ↦ by
      rw [hseen1, Finset.mem_insert, not_or]
      exact ⟨fun h ↦ hnd.1 (h ▸ hu), hdisj u (List.mem_cons_of_mem v hu)⟩
    have hih := ih hinv1 hnd.2 hdisj_rest
    dsimp only at hih ⊢
    rw [Cslib.Streaming.Algorithm.stateFrom_cons]
    change cfg.Inv (cfg.streamingAlg.stateFrom (cfg.stepNode st v) rest) ∧
      (cfg.streamingAlg.stateFrom (cfg.stepNode st v) rest).seen = st.seen ∪ (v :: rest).toFinset
    rcases hih with ⟨hinv', hseen'⟩
    refine ⟨hinv', ?_⟩
    rw [hseen', hseen1, List.toFinset_cons]
    ext u
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-- Invariant preservation from `initState` for any `Nodup` vertex stream `s`. -/
theorem inv_state {s : List V} (hnd : s.Nodup) :
    let st := cfg.streamingAlg.state s
    cfg.Inv st ∧ st.seen = s.toFinset := by
  have h := cfg.inv_stateFrom cfg.inv_initState hnd (fun _ _ ↦ Finset.notMem_empty _)
  simpa only [Cslib.Streaming.Algorithm.state, streamingAlg, initState, Finset.empty_union] using h

/-! ### Flush Correctness, `O(m)` Update Bound, Completeness, and Restreaming -/

/-- Lighter invariant preserved during the end-of-stream flush (`main.tex:227-235`), where
`Q.IncreaseKey` is no longer called and elements are simply drained from `Q` into `B`. -/
private structure FlushInv (st : BuffCutState V cfg.k cfg.buckets) : Prop where
  pq_valid : st.pq.Valid
  disj_assigned_batch : Disjoint (assignedSet st.assigned) st.batch
  disj_assigned_pq : Disjoint (assignedSet st.assigned) st.pq.memSet
  disj_batch_pq : Disjoint st.batch st.pq.memSet
  cover_seen : assignedSet st.assigned ∪ st.batch ∪ st.pq.memSet = st.seen
  batch_card_lt : st.batch.card < cfg.delta
  extractCount_add_size : st.extractCount + st.pq.size = st.insertCount
  scanSteps_le : st.extractScanSteps ≤ st.extractCount * (cfg.buckets - 1)

private theorem Inv.toFlushInv {st : BuffCutState V cfg.k cfg.buckets} (h : cfg.Inv st) :
    cfg.FlushInv st where
  pq_valid := h.pq_valid
  disj_assigned_batch := h.disj_assigned_batch
  disj_assigned_pq := h.disj_assigned_pq
  disj_batch_pq := h.disj_batch_pq
  cover_seen := h.cover_seen
  batch_card_lt := h.batch_card_lt
  extractCount_add_size := h.extractCount_add_size
  scanSteps_le := h.scanSteps_le

/-- `flushPQ` drains all `fuel = st.pq.size` buffered elements into `assigned ∪ batch` while
preserving `FlushInv`, `seen`, `updateEvents`, and `insertCount`. -/
private theorem flushPQ_spec (fuel : ℕ) (st : BuffCutState V cfg.k cfg.buckets)
    (hinv : cfg.FlushInv st) (hfuel : st.pq.size = fuel) :
    let st' := cfg.flushPQ fuel st
    cfg.FlushInv st' ∧
      st'.pq.size = 0 ∧
      st'.seen = st.seen ∧
      st'.updateEvents = st.updateEvents ∧
      st'.insertCount = st.insertCount := by
  induction fuel generalizing st with
  | zero =>
    exact ⟨hinv, hfuel, rfl, rfl, rfl⟩
  | succ n ih =>
    have hpos : 0 < st.pq.size := by omega
    obtain ⟨u, pq', steps, hext, hval', hu_key, _, hkey'_eq, hsz', hsteps_top, _⟩ :=
      BucketPQ.extractMax_spec hinv.pq_valid hpos
    have hsteps_le : steps ≤ cfg.buckets - 1 := by
      have := st.pq.top.isLt
      omega
    have hu_mem : st.pq.mem u :=
      (BucketPQ.mem_iff_keyOf_isSome st.pq u).mpr (by rw [hu_key]; rfl)
    have hms' : pq'.memSet = st.pq.memSet.erase u := by
      ext w
      simp only [BucketPQ.mem_memSet, BucketPQ.mem_iff_keyOf_isSome, hkey'_eq, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu
        rw [Function.update_self]
        simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, not_true_eq_false, false_and]
      · rw [Function.update_of_ne hwu]
        simp only [ne_eq, hwu, not_false_eq_true, true_and]
    have hu_not_ass : u ∉ assignedSet st.assigned :=
      Finset.disjoint_right.mp hinv.disj_assigned_pq (BucketPQ.mem_memSet.mpr hu_mem)
    have hu_not_batch : u ∉ st.batch :=
      Finset.disjoint_right.mp hinv.disj_batch_pq (BucketPQ.mem_memSet.mpr hu_mem)
    let st1 : BuffCutState V cfg.k cfg.buckets :=
      { st with
        pq := pq'
        batch := insert u st.batch
        extractCount := st.extractCount + 1
        extractScanSteps := st.extractScanSteps + steps }
    have hdisj_ab1 : Disjoint (assignedSet st.assigned) (insert u st.batch) :=
      Finset.disjoint_insert_right.mpr ⟨hu_not_ass, hinv.disj_assigned_batch⟩
    have hdisj_ap1 : Disjoint (assignedSet st.assigned) pq'.memSet := by
      rw [hms']
      exact hinv.disj_assigned_pq.mono_right (Finset.erase_subset u _)
    have hdisj_bp1 : Disjoint (insert u st.batch) pq'.memSet := by
      rw [hms']
      exact Finset.disjoint_insert_left.mpr
        ⟨Finset.notMem_erase u _, hinv.disj_batch_pq.mono_right (Finset.erase_subset u _)⟩
    have hcover1 : assignedSet st.assigned ∪ insert u st.batch ∪ pq'.memSet = st.seen := by
      rw [hms']
      ext w
      have hcov := hinv.cover_seen
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((hwA | (rfl | hwB)) | ⟨_, hwP⟩)
        · exact hcov ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hwA)
        · exact hcov ▸ Finset.mem_union_right _ (BucketPQ.mem_memSet.mpr hu_mem)
        · exact hcov ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hwB)
        · exact hcov ▸ Finset.mem_union_right _ hwP
      · intro hwS
        rw [← hcov] at hwS
        rcases Finset.mem_union.mp hwS with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr (Or.inr h2))
        · by_cases hwu : w = u
          · exact Or.inl (Or.inr (Or.inl hwu))
          · exact Or.inr ⟨hwu, h3⟩
    have hscan1 : st.extractScanSteps + steps ≤ (st.extractCount + 1) * (cfg.buckets - 1) := by
      have := hinv.scanSteps_le
      calc st.extractScanSteps + steps
          ≤ st.extractCount * (cfg.buckets - 1) + (cfg.buckets - 1) :=
            Nat.add_le_add this hsteps_le
        _ = (st.extractCount + 1) * (cfg.buckets - 1) := by ring
    have hbatch1_card : (insert u st.batch).card = st.batch.card + 1 :=
      Finset.card_insert_of_notMem hu_not_batch
    let st2 := if st1.batch.card = cfg.delta then cfg.partitionBatch st1 else st1
    have hflush_step : cfg.flushPQ (n + 1) st = cfg.flushPQ n st2 := by
      conv_lhs => unfold flushPQ
      rw [hext]
    have hinv2 : cfg.FlushInv st2 ∧ st2.pq.size = n ∧ st2.seen = st.seen ∧
        st2.updateEvents = st.updateEvents ∧ st2.insertCount = st.insertCount := by
      by_cases hbfull : st1.batch.card = cfg.delta
      · have hst2 : st2 = cfg.partitionBatch st1 := ite_eq_left hbfull
        rw [hst2]
        have hpart_sc : assignedSet (cfg.partitionBatch st1).assigned = cfg.scoredSet st1 :=
          cfg.partitionBatch_scoredSet
        refine ⟨?_, by change pq'.size = n; omega, rfl, rfl, rfl⟩
        exact
          { pq_valid := hval'
            disj_assigned_batch := Finset.disjoint_empty_right _
            disj_assigned_pq := by
              rw [hpart_sc]
              exact Finset.disjoint_union_left.mpr ⟨hdisj_ap1, hdisj_bp1⟩
            disj_batch_pq := Finset.disjoint_empty_left _
            cover_seen := by
              change assignedSet (cfg.partitionBatch st1).assigned ∪ ∅ ∪ pq'.memSet = st.seen
              rw [hpart_sc, Finset.union_empty]
              exact hcover1
            batch_card_lt := by
              simp only [partitionBatch, Finset.card_empty]
              exact cfg.delta_pos
            extractCount_add_size := by
              change st.extractCount + 1 + pq'.size = st.insertCount
              have := hinv.extractCount_add_size
              omega
            scanSteps_le := hscan1 }
      · have hst2 : st2 = st1 := ite_eq_right hbfull
        rw [hst2]
        refine ⟨?_, by change pq'.size = n; omega, rfl, rfl, rfl⟩
        exact
          { pq_valid := hval'
            disj_assigned_batch := hdisj_ab1
            disj_assigned_pq := hdisj_ap1
            disj_batch_pq := hdisj_bp1
            cover_seen := hcover1
            batch_card_lt := by
              have := hinv.batch_card_lt
              dsimp only [st1] at hbfull
              change (insert u st.batch).card < cfg.delta
              omega
            extractCount_add_size := by
              change st.extractCount + 1 + pq'.size = st.insertCount
              have := hinv.extractCount_add_size
              omega
            scanSteps_le := hscan1 }
    rw [hflush_step]
    rcases hinv2 with ⟨hf2, hsz2, hseen2, hev2, hins2⟩
    have hih := ih st2 hf2 hsz2
    dsimp only at hih ⊢
    rcases hih with ⟨hf', hsz', hseen', hev', hins'⟩
    exact ⟨hf', hsz', hseen'.trans hseen2, hev'.trans hev2, hins'.trans hins2⟩

/-- Specification of `flush` (Algorithm 1, `main.tex:227-235`): leaves `Q` and `B` completely
empty, assigns every seen vertex to a block, and preserves `extractCount = insertCount` and
`extractScanSteps ≤ insertCount * (B - 1)`. -/
theorem flush_spec {st : BuffCutState V cfg.k cfg.buckets} (hinv : cfg.Inv st) :
    let stf := cfg.flush st
    stf.pq.size = 0 ∧
      stf.batch = ∅ ∧
      assignedSet stf.assigned = st.seen ∧
      stf.updateEvents = st.updateEvents ∧
      stf.insertCount = st.insertCount ∧
      stf.extractCount = st.insertCount ∧
      stf.extractScanSteps ≤ st.insertCount * (cfg.buckets - 1) := by
  have hfpq := cfg.flushPQ_spec st.pq.size st hinv.toFlushInv rfl
  dsimp only at hfpq
  rcases hfpq with ⟨hf1, hsz1, hseen1, hev1, hins1⟩
  set st1 := cfg.flushPQ st.pq.size st
  have hmem_empty : st1.pq.memSet = ∅ := by
    rw [← Finset.card_eq_zero, hf1.pq_valid.card_memSet_eq_size, hsz1]
  have hcov1 : assignedSet st1.assigned ∪ st1.batch = st.seen := by
    have := hf1.cover_seen
    rw [hmem_empty, Finset.union_empty, hseen1] at this
    exact this
  have hext_eq : st1.extractCount = st.insertCount := by
    have := hf1.extractCount_add_size
    omega
  have hscan1 : st1.extractScanSteps ≤ st.insertCount * (cfg.buckets - 1) := by
    rw [← hext_eq]
    exact hf1.scanSteps_le
  unfold flush
  dsimp only
  by_cases hpos : 0 < st1.batch.card
  · rw [ite_eq_left hpos]
    have hpart_sc : assignedSet (cfg.partitionBatch st1).assigned = cfg.scoredSet st1 :=
      cfg.partitionBatch_scoredSet
    refine ⟨hsz1, rfl, ?_, hev1, hins1, hext_eq, hscan1⟩
    rw [hpart_sc]
    exact hcov1
  · rw [ite_eq_right hpos]
    have hb_empty : st1.batch = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hpos)
    refine ⟨hsz1, hb_empty, ?_, hev1, hins1, hext_eq, hscan1⟩
    rw [hb_empty, Finset.union_empty] at hcov1
    exact hcov1

/-- **Main Complexity Theorem (`O(m)` Priority Updates, Section 3.2, `main.tex:314-316`)**:
Over any `Nodup` streaming pass `s`, every logged `IncreaseKey` update corresponds to a distinct
undirected edge `e ∈ E(G)` (at most one update event per edge), so the total number of
`IncreaseKey` updates is at most `m = |E(G)|`. -/
theorem updateEvents_le_edgeFinset_card {s : List V} (hnd : s.Nodup) :
    let st := cfg.streamingAlg.state s
    (st.updateEvents.map fun p ↦ s(p.1, p.2)).Nodup ∧
      (∀ e ∈ st.updateEvents.map fun p ↦ s(p.1, p.2), e ∈ cfg.graph.edgeFinset) ∧
      st.updateEvents.length ≤ cfg.graph.edgeFinset.card := by
  obtain ⟨hinv, _⟩ := cfg.inv_state hnd
  set st := cfg.streamingAlg.state s
  have hmem_edge : ∀ e ∈ st.updateEvents.map fun p ↦ s(p.1, p.2), e ∈ cfg.graph.edgeFinset := by
    intro e he
    rw [List.mem_map] at he
    rcases he with ⟨⟨x, y⟩, hxy, rfl⟩
    exact cfg.graph.mem_edgeFinset.mpr (hinv.events_adj (x, y) hxy)
  have hlen : st.updateEvents.length ≤ cfg.graph.edgeFinset.card := by
    have hsub : (st.updateEvents.map fun p ↦ s(p.1, p.2)).toFinset ⊆ cfg.graph.edgeFinset := by
      intro e he
      exact hmem_edge e (List.mem_toFinset.mp he)
    calc st.updateEvents.length
        = (st.updateEvents.map fun p ↦ s(p.1, p.2)).length := (List.length_map _).symm
      _ = (st.updateEvents.map fun p ↦ s(p.1, p.2)).toFinset.card :=
          (List.toFinset_card_of_nodup hinv.events_edges_nodup).symm
      _ ≤ cfg.graph.edgeFinset.card := Finset.card_le_card hsub
  exact ⟨hinv.events_edges_nodup, hmem_edge, hlen⟩

/-- **Main Completeness Theorem (Algorithm 1, `main.tex:190-243, 253`)**:
On any full vertex stream permutation `s` (`s.Nodup` and `∀ v, v ∈ s`), `BuffCut` assigns every
vertex `v ∈ V` to a block in `Fin k`, inducing a valid `k`-partition (`block : V → Fin k` whose
blocks are pairwise disjoint and cover `V`). -/
theorem complete_partition {s : List V} (hnd : s.Nodup) (hfull : ∀ v : V, v ∈ s) :
    ∃ block : V → Fin cfg.k,
      (∀ v : V, cfg.streamingAlg.run s v = some (block v)) ∧
      Set.PairwiseDisjoint (Set.univ : Set (Fin cfg.k)) (blockSet block) ∧
      Finset.univ.biUnion (blockSet block) = Finset.univ := by
  obtain ⟨hinv, hseen⟩ := cfg.inv_state hnd
  have hflush := cfg.flush_spec hinv
  dsimp only at hflush
  have hseen_univ : (cfg.streamingAlg.state s).seen = Finset.univ := by
    rw [hseen]
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hfull v
  have hass_univ : assignedSet (cfg.streamingAlg.run s) = Finset.univ := by
    change assignedSet (cfg.flush (cfg.streamingAlg.state s)).assigned = Finset.univ
    rw [hflush.2.2.1, hseen_univ]
  have hsome : ∀ v : V, (cfg.streamingAlg.run s v).isSome := fun v ↦
    mem_assignedSet.mp (hass_univ ▸ Finset.mem_univ v)
  let block : V → Fin cfg.k := fun v ↦ (cfg.streamingAlg.run s v).get (hsome v)
  refine ⟨block, fun v ↦ ?_, pairwiseDisjoint_blockSet block, biUnion_blockSet block⟩
  exact (Option.some_get (hsome v)).symm

/-- **Main PQ Operation Count Bounds (Sections 3.1–3.2, `main.tex:271, 314-328`)**:
Over a full pass on `s` (`s.Nodup`, `∀ v, v ∈ s`), the flushed state satisfies:
1. `insertCount = |{v ∈ V | d(v) ≤ D_max}| ≤ |V|` (only non-hubs enter `Q`),
2. `extractCount = insertCount ≤ |V|`,
3. `extractScanSteps ≤ insertCount * (B - 1) ≤ |V| * (B - 1)` (`O(B)` worst-case per extraction),
4. `updateEvents.length ≤ |E(G)|` (`O(m)` total `IncreaseKey` calls). -/
theorem pq_operation_bounds {s : List V} (hnd : s.Nodup) (hfull : ∀ v : V, v ∈ s) :
    let stf := cfg.flush (cfg.streamingAlg.state s)
    stf.insertCount = (Finset.univ.filter fun v : V ↦ cfg.graph.degree v ≤ cfg.dMax).card ∧
      stf.insertCount ≤ Fintype.card V ∧
      stf.extractCount = stf.insertCount ∧
      stf.extractScanSteps ≤ Fintype.card V * (cfg.buckets - 1) ∧
      stf.updateEvents.length ≤ cfg.graph.edgeFinset.card := by
  obtain ⟨hinv, hseen⟩ := cfg.inv_state hnd
  have hflush := cfg.flush_spec hinv
  have hupd := cfg.updateEvents_le_edgeFinset_card hnd
  dsimp only at hflush hupd ⊢
  have hseen_univ : (cfg.streamingAlg.state s).seen = Finset.univ := by
    rw [hseen]
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hfull v
  have hins_eq : (cfg.flush (cfg.streamingAlg.state s)).insertCount =
      (Finset.univ.filter fun v : V ↦ cfg.graph.degree v ≤ cfg.dMax).card := by
    rw [hflush.2.2.2.2.1, hinv.insertCount_eq, hseen_univ]
  have hins_le : (cfg.flush (cfg.streamingAlg.state s)).insertCount ≤ Fintype.card V := by
    rw [hins_eq]
    exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have hext_eq : (cfg.flush (cfg.streamingAlg.state s)).extractCount =
      (cfg.flush (cfg.streamingAlg.state s)).insertCount := by
    rw [hflush.2.2.2.2.2.1, hflush.2.2.2.2.1]
  have hscan_le : (cfg.flush (cfg.streamingAlg.state s)).extractScanSteps ≤
      Fintype.card V * (cfg.buckets - 1) := by
    calc (cfg.flush (cfg.streamingAlg.state s)).extractScanSteps
        ≤ (cfg.streamingAlg.state s).insertCount * (cfg.buckets - 1) := hflush.2.2.2.2.2.2
      _ = (cfg.flush (cfg.streamingAlg.state s)).insertCount * (cfg.buckets - 1) := by
          rw [hflush.2.2.2.2.1]
      _ ≤ Fintype.card V * (cfg.buckets - 1) := Nat.mul_le_mul_right _ hins_le
  have hupd_le : (cfg.flush (cfg.streamingAlg.state s)).updateEvents.length ≤
      cfg.graph.edgeFinset.card := by
    rw [hflush.2.2.2.1]
    exact hupd.2.2
  exact ⟨hins_eq, hins_le, hext_eq, hscan_le, hupd_le⟩

/-- Semantic equation for `streamingAlg.init`. -/
@[simp]
theorem streamingAlg_init : cfg.streamingAlg.init = cfg.initState := by
  simp only [streamingAlg]

/-- Semantic equation for `streamingAlg.update`. -/
@[simp]
theorem streamingAlg_update (st : BuffCutState V cfg.k cfg.buckets) (v : V) :
    cfg.streamingAlg.update st v = cfg.stepNode st v := by
  unfold streamingAlg
  exact Eq.refl (cfg.stepNode st v)

/-- Semantic equation for `streamingAlg.output`. -/
@[simp]
theorem streamingAlg_output (st : BuffCutState V cfg.k cfg.buckets) :
    cfg.streamingAlg.output st = (cfg.flush st).assigned := by
  unfold streamingAlg
  exact Eq.refl (cfg.flush st).assigned

end BuffCutConfig

end BuffCut

attribute [nolint defsWithUnderscore] BuffCutConfig BuffCutConfig.graph BuffCutConfig.k
  BuffCutConfig.qMax BuffCutConfig.delta BuffCutConfig.dMax BuffCutConfig.buckets
  BuffCutConfig.scoreIdx BuffCutConfig.fennelAlpha BuffCutConfig.fennelGamma
  BuffCutConfig.mlPartition BuffCutConfig.decAdj BuffCutConfig.hubAssign
  BuffCutConfig.batchAssign BuffCutConfig.ofHAA BuffCutConfig.ofANR BuffCutConfig.ofCBS
  BuffCutState BuffCutState.pq BuffCutState.batch BuffCutState.assigned BuffCutState.seen
  BuffCutState.updateEvents BuffCutState.insertCount BuffCutState.extractCount
  BuffCutState.extractScanSteps BuffCutConfig.initState BuffCutConfig.scoredSet
  BuffCutConfig.updateNeighborsLoop BuffCutConfig.partitionBatch BuffCutConfig.stepNode
  BuffCutConfig.flushPQ BuffCutConfig.flush BuffCutConfig.streamingAlg

end Papers.arxiv_2602_21248

