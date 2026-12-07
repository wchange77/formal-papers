module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Budgeted
   Dynamic Trace Structures for Token-Efficient Sequential Computation", arXiv:2605.22879,
   https://arxiv.org/abs/2605.22879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2605_22879.AuxStructures
public import Papers.arxiv_2605_22879.BalancedTraceGraph
public import Papers.arxiv_2605_22879.HistoryCompaction
public import Papers.arxiv_2605_22879.TraceGraph

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combined BDTS, Space & Batch Bounds, and Concrete Witnesses

This module completes the formalization of `arXiv:2605.22879` (*Budgeted Dynamic Trace Structures
for Token-Efficient Sequential Computation*):

- Section 5.1 & Table 1 (`main.tex:776-810`): doubling-array growable history (`GrowableHistory`)
  with amortized `O(1)` append (`GrowableHistory.Valid.appendManyTimed`), combined `BDTS` structure,
  and **Proposition 5.3** (`space_bound`) proving `O(n + m + L + C)` space usage.
- Appendix C (`main.tex:1287-1307`): concrete composed batch execution across graph upserts, state
  updates, history appends, observation registrations, and cached compaction, proving
  **Proposition C.1** (`composed_batch_cost`, `O((a + s) log d_max + h + o log o + q)`).
- Figure 1 & Appendix C (`main.tex:272-298`, `1235-1285`): concrete non-degenerate intended-domain
  witnesses (`fig_trace_graph_witness`, `extended_example_witness`, `soft_capped_log_witness`).
-/

public section

namespace Papers.arxiv_2605_22879

open Asymptotics Cslib Cslib.Algorithms.Lean

/-! ### Growable history buffer (`O(1)` amortized append, Table 1 & Prop C.1) -/

/-- Doubling-array growable history storing `items` in a backing buffer of capacity `capacity`. -/
@[ext]
structure GrowableHistory (α : Type*) where
  /-- Ordered sequence of stored history items. -/
  items : List α
  /-- Allocated backing capacity. -/
  capacity : ℕ
  deriving DecidableEq, Repr

namespace GrowableHistory

/-- Empty growable history with initial capacity `1`. -/
def empty {α : Type*} : GrowableHistory α where
  items := []
  capacity := 1

/-- Capacity invariant: `1 ≤ capacity`, `items.length ≤ capacity`, and `capacity` is within a
factor of `2` of `max 1 items.length`. -/
def Valid {α : Type*} (H : GrowableHistory α) : Prop :=
  1 ≤ H.capacity ∧ H.items.length ≤ H.capacity ∧ H.capacity ≤ max 1 (2 * H.items.length)

/-- Potential function `Φ(H) = 2 * |H| - capacity` for amortized `O(1)` doubling analysis. -/
def potential {α : Type*} (H : GrowableHistory α) : ℕ :=
  2 * H.items.length - H.capacity

/-- `empty` satisfies `Valid` and has zero potential. -/
theorem valid_empty {α : Type*} : (empty (α := α)).Valid := by
  refine ⟨le_rfl, Nat.zero_le 1, le_rfl⟩

/-- `empty` has zero potential. -/
theorem potential_empty {α : Type*} : (empty (α := α)).potential = 0 := by rfl

/-- `empty` has empty item list. -/
theorem items_empty {α : Type*} : (empty (α := α)).items = [] := by rfl

/-- Timed append into a doubling-array growable history: costs `1` tick when space remains, or
`items.length + 1` ticks (copying all existing items plus writing the new one) on capacity
doubling. -/
def appendTimed {α : Type*} (H : GrowableHistory α) (x : α) : TimeM ℕ (GrowableHistory α) :=
  if H.items.length < H.capacity then
    ⟨⟨H.items ++ [x], H.capacity⟩, 1⟩
  else
    ⟨⟨H.items ++ [x], 2 * H.capacity⟩, H.items.length + 1⟩

/-- Append a sequence of items into a growable history, summing per-step actual costs. -/
def appendManyTimed {α : Type*} (H : GrowableHistory α) :
    List α → TimeM ℕ (GrowableHistory α)
  | [] => pure H
  | x :: xs => do
    let H₁ ← H.appendTimed x
    H₁.appendManyTimed xs

/-- Single-step correctness and amortized `≤ 3` potential bound for `appendTimed`. -/
theorem Valid.appendTimed {α : Type*} {H : GrowableHistory α} (hv : H.Valid) (x : α) :
    (H.appendTimed x).ret.Valid ∧
    (H.appendTimed x).ret.items = H.items ++ [x] ∧
    (H.appendTimed x).time + (H.appendTimed x).ret.potential ≤ 3 + H.potential := by
  obtain ⟨hcap1, hle, hupper⟩ := hv
  unfold GrowableHistory.appendTimed GrowableHistory.Valid GrowableHistory.potential
  by_cases hlt : H.items.length < H.capacity
  · rw [ite_eq_left hlt]
    dsimp only
    simp only [List.length_append, List.length_singleton]
    refine ⟨⟨hcap1, by omega, by omega⟩, trivial, by omega⟩
  · rw [ite_eq_right hlt]
    dsimp only
    simp only [List.length_append, List.length_singleton]
    have heq : H.items.length = H.capacity := by omega
    refine ⟨⟨by omega, by omega, by omega⟩, trivial, by omega⟩

/-- Multi-step correctness and exact amortized `≤ 3 * xs.length` bound for `appendManyTimed`. -/
theorem Valid.appendManyTimed {α : Type*} {H : GrowableHistory α} (hv : H.Valid) (xs : List α) :
    (H.appendManyTimed xs).ret.Valid ∧
    (H.appendManyTimed xs).ret.items = H.items ++ xs ∧
    (H.appendManyTimed xs).time + (H.appendManyTimed xs).ret.potential ≤
      3 * xs.length + H.potential := by
  induction xs generalizing H with
  | nil =>
    refine ⟨hv, by simp [GrowableHistory.appendManyTimed],
      by simp [GrowableHistory.appendManyTimed]⟩
  | cons x rest ih =>
    unfold GrowableHistory.appendManyTimed
    simp only [TimeM.ret_bind, TimeM.time_bind]
    obtain ⟨hv₁, hitems₁, hpot₁⟩ := hv.appendTimed x
    obtain ⟨hv₂, hitems₂, hpot₂⟩ := ih hv₁
    refine ⟨hv₂, ?_, ?_⟩
    · rw [hitems₂, hitems₁, List.append_assoc, List.singleton_append]
    · simp only [List.length_cons]
      omega

/-- Starting from `empty`, appending `xs` takes at most `3 * xs.length` total time. -/
theorem appendManyTimed_empty_time_le {α : Type*} (xs : List α) :
    ((empty (α := α)).appendManyTimed xs).time ≤ 3 * xs.length := by
  have h := (valid_empty (α := α)).appendManyTimed xs
  rw [potential_empty] at h
  omega

end GrowableHistory

/-! ### Combined BDTS structure and space bound (Proposition 5.3) -/

/-- Combined Budgeted Dynamic Trace Structure (`BDTS`, §3 & Proposition 5.3, `main.tex:776-786`):
pairs a balanced-bucket trace graph, a growable ordered history, a constant-size compaction window,
and a capacity-bounded cost cache. -/
@[ext]
structure BDTS (V S K : Type*) where
  /-- Balanced-bucket trace graph representation. -/
  graph : BalancedTraceGraph V S
  /-- Growable ordered sequence of trace history items. -/
  history : GrowableHistory (TraceItem V)
  /-- Constant-size compaction window metadata `(epoch, prefillEstimate)`. -/
  window : CompactionWindow
  /-- Explicitly capacity-bounded recomputable cost cache. -/
  costCache : BoundedCostCache K

namespace BDTS

/-- Combined validity invariant coupling `B` to an abstract trace graph `G`, external vertex set,
item-reference map, and payload cost function. -/
structure Valid {V S K : Type*} [LinearOrder V] [DecidableEq S] [DecidableEq K]
    (B : BDTS V S K) (G : TraceGraph V S) (external : Set V) (refs : TraceItem V → Finset V)
    (cost : K → ℕ) : Prop where
  /-- The abstract trace graph is well-formed (`root ∈ vertices`, endpoints in `vertices`). -/
  graph_wellFormed : G.WellFormed
  /-- The balanced graph represents `G` faithfully. -/
  graph_valid : B.graph.ValidRep G
  /-- The growable history buffer satisfies its doubling capacity invariant. -/
  history_valid : B.history.Valid
  /-- Non-summary history items reference only vertices of `G` or external anchors. -/
  refs_consistent : TraceReferenceConsistent G B.history.items external refs
  /-- Every entry in the cost cache matches `cost`. -/
  cache_recomputable : B.costCache.Recomputable cost

/-- Structural space usage of a `BDTS` instance (`main.tex:781-786`):
vertex directory (`|V|`), balanced adjacency bucket nodes (`∑ u, ∑ σ, numNodes`), populated
child-to-parent map entries, growable history buffer capacity, constant compaction window (`2`),
and active cost-cache entries. -/
def spaceUsage {V S K : Type*} [Fintype S]
    (B : BDTS V S K) (G : TraceGraph V S) : ℕ :=
  G.vertices.card +
  (∑ u ∈ G.vertices, ∑ σ : S, (B.graph.buckets u σ).numNodes) +
  (G.vertices.filter fun v => (B.graph.parentMap v).isSome).card +
  B.history.capacity +
  2 +
  B.costCache.size

/-- Exact structural space bound (`main.tex:781-786`):
`spaceUsage ≤ n + 2 m + 2 L + C + 3`, and since `1 ≤ n`, `spaceUsage ≤ 4 (n + m + L + C)`. -/
theorem spaceUsage_le {V S K : Type*} [LinearOrder V] [Fintype S] [DecidableEq S] [DecidableEq K]
    {B : BDTS V S K} {G : TraceGraph V S} {external : Set V} {refs : TraceItem V → Finset V}
    {cost : K → ℕ} (hv : B.Valid G external refs cost) :
    B.spaceUsage G ≤
      G.vertices.card + 2 * G.edges.card + 2 * B.history.items.length +
        B.costCache.capacity + 3 ∧
    B.spaceUsage G ≤
      4 * (G.vertices.card + G.edges.card + B.history.items.length + B.costCache.capacity) := by
  unfold spaceUsage
  rw [hv.graph_valid.total_adj_nodes_eq_card_edges hv.graph_wellFormed,
    hv.graph_valid.parentMap_entries_eq_card_edges hv.graph_wellFormed]
  have hcap : B.history.capacity ≤ 2 * B.history.items.length + 1 := by
    have := hv.history_valid.2.2
    omega
  have hcache : B.costCache.size ≤ B.costCache.capacity := B.costCache.size_le_capacity
  have hn1 : 1 ≤ G.vertices.card := Finset.card_pos.mpr ⟨G.root, hv.graph_wellFormed.root_mem⟩
  exact ⟨by omega, by omega⟩

end BDTS

/-- Valid `BDTS` state bundle for Proposition 5.3 asymptotic space bound. -/
structure SpaceState (V S K : Type*) [LinearOrder V] [Fintype S] [DecidableEq S]
    [DecidableEq K] where
  /-- Combined BDTS instance. -/
  bdts : BDTS V S K
  /-- Abstract trace graph represented by `bdts.graph`. -/
  graph : TraceGraph V S
  /-- External vertex anchors. -/
  external : Set V
  /-- Vertex-reference extractor on trace items. -/
  refs : TraceItem V → Finset V
  /-- Payload cost function. -/
  cost : K → ℕ
  /-- Combined validity invariant. -/
  valid : bdts.Valid graph external refs cost

/-- **Proposition 5.3 (Space bound, `main.tex:776-786`)**:
the combined BDTS structure uses `O(n + m + L + C)` space, where `n = |V|`, `m = |E|`, `L = |H|`,
and `C` is the capacity of the auxiliary cost cache. -/
theorem space_bound (V S K : Type*) [LinearOrder V] [Fintype S] [DecidableEq S] [DecidableEq K] :
    CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ × ℕ × ℕ => (p.1 : ℝ) + (p.2.1 : ℝ) + (p.2.2.1 : ℝ) + (p.2.2.2 : ℝ))
      (fun st : SpaceState V S K =>
        (st.graph.vertices.card, st.graph.edges.card,
          st.bdts.history.items.length, st.bdts.costCache.capacity))
      (fun st : SpaceState V S K => st.bdts.spaceUsage st.graph) := by
  refine CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕ × ℕ × ℕ => 4 * (p.1 + p.2.1 + p.2.2.1 + p.2.2.2))
    (fun p₁ p₂ hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hp
      dsimp only
      omega)
    ?_
    (fun st => (st.bdts.spaceUsage_le st.valid).2)
  refine IsBigO.of_bound 4 ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

/-! ### Composed batch execution and cost (Proposition C.1, `main.tex:1287-1307`) -/

/-- Execute a sequence of edge upserts `(u, v, σ)` on an abstract `TraceGraph`. -/
def execUpsertsGraph {V S : Type*} [DecidableEq V] [DecidableEq S]
    (G : TraceGraph V S) : List (V × V × S) → TraceGraph V S
  | [] => G
  | (u, v, σ) :: rest => execUpsertsGraph (G.upsert u v σ) rest

/-- Execute a sequence of edge upserts on a `BalancedTraceGraph` in `TimeM ℕ`. -/
def execUpsertsTimed {V S : Type*} [LinearOrder V] [DecidableEq S]
    (bt : BalancedTraceGraph V S) : List (V × V × S) → TimeM ℕ (BalancedTraceGraph V S)
  | [] => pure bt
  | (u, v, σ) :: rest => do
    let bt₁ ← bt.upsertTimed u v σ
    execUpsertsTimed bt₁ rest

/-- Maximum affected parent degree encountered across a sequence of edge upserts. -/
def maxUpsertDegree {V S : Type*} [LinearOrder V] [DecidableEq S]
    (bt : BalancedTraceGraph V S) (G : TraceGraph V S) : List (V × V × S) → ℕ
  | [] => 0
  | (u, v, σ) :: rest =>
    max (bt.affectedUpsertDegree G u v)
      (maxUpsertDegree (bt.upsertTimed u v σ).ret (G.upsert u v σ) rest)

/-- `execUpsertsTimed` preserves `ValidRep` and takes at most
`ops.length * (2 + 4 * Nat.log 2 (maxUpsertDegree bt G ops + 1))` time. -/
theorem BalancedTraceGraph.ValidRep.execUpsertsTimed {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    (ops : List (V × V × S)) :
    (execUpsertsTimed bt ops).ret.ValidRep (execUpsertsGraph G ops) ∧
    (execUpsertsTimed bt ops).time ≤
      ops.length * (2 + 4 * Nat.log 2 (maxUpsertDegree bt G ops + 1)) := by
  induction ops generalizing bt G with
  | nil =>
    exact ⟨hr, by simp [Papers.arxiv_2605_22879.execUpsertsTimed]⟩
  | cons op rest ih =>
    rcases op with ⟨u, v, σ⟩
    unfold Papers.arxiv_2605_22879.execUpsertsTimed execUpsertsGraph maxUpsertDegree
    simp only [TimeM.ret_bind, TimeM.time_bind, List.length_cons]
    have hr₁ := hr.upsertTimed u v σ
    have ht₁ := hr.upsertTimed_time_le u v σ
    obtain ⟨hr₂, ht₂⟩ := ih hr₁
    refine ⟨hr₂, ?_⟩
    set d₁ := bt.affectedUpsertDegree G u v
    set d₂ := maxUpsertDegree (bt.upsertTimed u v σ).ret (G.upsert u v σ) rest
    have hlog₁ : Nat.log 2 (d₁ + 1) ≤ Nat.log 2 (max d₁ d₂ + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right (le_max_left d₁ d₂) 1)
    have hlog₂ : Nat.log 2 (d₂ + 1) ≤ Nat.log 2 (max d₁ d₂ + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right (le_max_right d₁ d₂) 1)
    have hmul : rest.length * (2 + 4 * Nat.log 2 (d₂ + 1)) ≤
        rest.length * (2 + 4 * Nat.log 2 (max d₁ d₂ + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul, one_mul]
    omega

/-- `execUpsertsGraph` preserves `WellFormed`. -/
theorem TraceGraph.WellFormed.execUpsertsGraph {V S : Type*} [DecidableEq V] [DecidableEq S]
    {G : TraceGraph V S} (hwf : G.WellFormed) (ops : List (V × V × S)) :
    (Papers.arxiv_2605_22879.execUpsertsGraph G ops).WellFormed := by
  induction ops generalizing G with
  | nil => exact hwf
  | cons op rest ih =>
    rcases op with ⟨u, v, σ⟩
    exact ih (hwf.upsert u v σ)

/-- Execute a sequence of edge-state updates `(v, σ)` on an abstract `TraceGraph`. -/
def execSetStatesGraph {V S : Type*} [DecidableEq V] [DecidableEq S]
    (G : TraceGraph V S) : List (V × S) → TraceGraph V S
  | [] => G
  | (v, σ) :: rest => execSetStatesGraph (G.setState v σ) rest

/-- Execute a sequence of edge-state updates on a `BalancedTraceGraph` in `TimeM ℕ`. -/
def execSetStatesTimed {V S : Type*} [LinearOrder V] [DecidableEq S]
    (bt : BalancedTraceGraph V S) : List (V × S) → TimeM ℕ (BalancedTraceGraph V S)
  | [] => pure bt
  | (v, σ) :: rest => do
    let bt₁ ← bt.setStateTimed v σ
    execSetStatesTimed bt₁ rest

/-- Maximum affected parent degree encountered across a sequence of edge-state updates. -/
def maxSetStateDegree {V S : Type*} [LinearOrder V] [DecidableEq S]
    (bt : BalancedTraceGraph V S) (G : TraceGraph V S) : List (V × S) → ℕ
  | [] => 0
  | (v, σ) :: rest =>
    max (bt.affectedStateDegree G v)
      (maxSetStateDegree (bt.setStateTimed v σ).ret (G.setState v σ) rest)

/-- `execSetStatesTimed` preserves `ValidRep` and takes at most
`ops.length * (2 + 4 * Nat.log 2 (maxSetStateDegree bt G ops + 1))` time. -/
theorem BalancedTraceGraph.ValidRep.execSetStatesTimed {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    (ops : List (V × S)) :
    (execSetStatesTimed bt ops).ret.ValidRep (execSetStatesGraph G ops) ∧
    (execSetStatesTimed bt ops).time ≤
      ops.length * (2 + 4 * Nat.log 2 (maxSetStateDegree bt G ops + 1)) := by
  induction ops generalizing bt G with
  | nil =>
    exact ⟨hr, by simp [Papers.arxiv_2605_22879.execSetStatesTimed]⟩
  | cons op rest ih =>
    rcases op with ⟨v, σ⟩
    unfold Papers.arxiv_2605_22879.execSetStatesTimed execSetStatesGraph maxSetStateDegree
    simp only [TimeM.ret_bind, TimeM.time_bind, List.length_cons]
    have hr₁ := hr.setStateTimed v σ
    have ht₁ := hr.setStateTimed_time_le v σ
    obtain ⟨hr₂, ht₂⟩ := ih hr₁
    refine ⟨hr₂, ?_⟩
    set d₁ := bt.affectedStateDegree G v
    set d₂ := maxSetStateDegree (bt.setStateTimed v σ).ret (G.setState v σ) rest
    have hlog₁ : Nat.log 2 (d₁ + 1) ≤ Nat.log 2 (max d₁ d₂ + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right (le_max_left d₁ d₂) 1)
    have hlog₂ : Nat.log 2 (d₂ + 1) ≤ Nat.log 2 (max d₁ d₂ + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right (le_max_right d₁ d₂) 1)
    have hmul : rest.length * (2 + 4 * Nat.log 2 (d₂ + 1)) ≤
        rest.length * (2 + 4 * Nat.log 2 (max d₁ d₂ + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul, one_mul]
    omega

/-- Composed BDTS batch workload (Proposition C.1, `main.tex:1287-1307`):
`a` graph upserts, `s` state updates, `h` history appends, `o` observation registrations, and one
cached compaction retaining `q` suffix items. -/
structure BatchQuery (V S Sub K : Type*) [LinearOrder V] [DecidableEq S]
    [DecidableEq Sub] [LinearOrder K] where
  /-- Initial balanced trace graph. -/
  bt : BalancedTraceGraph V S
  /-- Abstract graph represented by `bt`. -/
  graph : TraceGraph V S
  /-- Representation invariant on initial graph. -/
  validGraph : bt.ValidRep graph
  /-- Initial valid growable history. -/
  initHistory : GrowableHistory (TraceItem V)
  /-- Doubling invariant on initial history. -/
  validHistory : initHistory.Valid
  /-- Batch of `a` graph edge upserts. -/
  upserts : List (V × V × S)
  /-- Batch of `s` edge-state updates. -/
  stateUpdates : List (V × S)
  /-- Batch of `h` history items to append. -/
  appends : List (TraceItem V)
  /-- Initial observation registry. -/
  registry : ObservationRegistry Sub K
  /-- Subscriber performing the registration batch. -/
  subscriber : Sub
  /-- Batch of `o` observation registrations. -/
  obsRegs : List (K × ObsMode)
  /-- Cached payload cost function. -/
  cost : String → ℕ
  /-- Boundary truncation function. -/
  trunc : String → ℕ → String
  /-- Summary identifier for compaction. -/
  summaryId : V
  /-- Summary payload for compaction. -/
  summaryPayload : String
  /-- Compaction budget `B`. -/
  budget : ℕ

namespace BatchQuery

/-- Maximum affected parent degree `d_max` across the batch's upserts and state updates. -/
def dMax {V S Sub K : Type*} [LinearOrder V] [DecidableEq S] [DecidableEq Sub] [LinearOrder K]
    (q : BatchQuery V S Sub K) : ℕ :=
  max (maxUpsertDegree q.bt q.graph q.upserts)
    (maxSetStateDegree (execUpsertsTimed q.bt q.upserts).ret
      (execUpsertsGraph q.graph q.upserts) q.stateUpdates)

/-- Post-append history item list fed to compaction. -/
def postAppendItems {V S Sub K : Type*} [LinearOrder V] [DecidableEq S]
    [DecidableEq Sub] [LinearOrder K] (q : BatchQuery V S Sub K) : List (TraceItem V) :=
  (q.initHistory.appendManyTimed q.appends).ret.items

/-- Number `q` of retained suffix items produced by the batch's compaction step. -/
def retainedCount {V S Sub K : Type*} [LinearOrder V] [DecidableEq S]
    [DecidableEq Sub] [LinearOrder K] (q : BatchQuery V S Sub K) : ℕ :=
  (compactSuffix q.cost q.trunc q.postAppendItems q.budget).length

/-- Amortized total batch time: exact sum of upsert time, state-update time, potential-adjusted
growable-history append time, observation-registration time, and cached compaction time. -/
def amortizedTime {V S Sub K : Type*} [LinearOrder V] [DecidableEq S]
    [DecidableEq Sub] [LinearOrder K] (q : BatchQuery V S Sub K) : ℕ :=
  let up := execUpsertsTimed q.bt q.upserts
  let st := execSetStatesTimed up.ret q.stateUpdates
  let app := q.initHistory.appendManyTimed q.appends
  let reg := q.registry.registerTimed q.subscriber q.obsRegs
  let cmp := compactCachedTimed q.cost q.trunc q.summaryId q.summaryPayload app.ret.items q.budget
  up.time + st.time + (app.time + app.ret.potential - q.initHistory.potential) + reg.time + cmp.time

/-- Raw unadjusted batch time (equal to or bounded by `amortizedTime` whenever initial history
potential is zero, e.g., starting from `GrowableHistory.empty`). -/
def rawTime {V S Sub K : Type*} [LinearOrder V] [DecidableEq S]
    [DecidableEq Sub] [LinearOrder K] (q : BatchQuery V S Sub K) : ℕ :=
  let up := execUpsertsTimed q.bt q.upserts
  let st := execSetStatesTimed up.ret q.stateUpdates
  let app := q.initHistory.appendManyTimed q.appends
  let reg := q.registry.registerTimed q.subscriber q.obsRegs
  let cmp := compactCachedTimed q.cost q.trunc q.summaryId q.summaryPayload app.ret.items q.budget
  up.time + st.time + app.time + reg.time + cmp.time

/-- When the initial history has zero potential (e.g., `GrowableHistory.empty`), `rawTime` is at
most `amortizedTime`. -/
theorem rawTime_le_amortizedTime {V S Sub K : Type*} [LinearOrder V] [DecidableEq S]
    [DecidableEq Sub] [LinearOrder K] (q : BatchQuery V S Sub K)
    (hpot : q.initHistory.potential = 0) :
    q.rawTime ≤ q.amortizedTime := by
  unfold rawTime amortizedTime
  dsimp only
  rw [hpot]
  omega

/-- Exact deterministic upper bound on `q.amortizedTime` in terms of `a + s`, `d_max`, `h`, `o`,
and `q`. -/
theorem amortizedTime_le {V S Sub K : Type*} [LinearOrder V] [DecidableEq S]
    [DecidableEq Sub] [LinearOrder K] (q : BatchQuery V S Sub K) :
    q.amortizedTime ≤
      (q.upserts.length + q.stateUpdates.length) * (2 + 4 * Nat.log 2 (q.dMax + 1)) +
      3 * q.appends.length +
      (q.obsRegs.length * Nat.clog 2 q.obsRegs.length + 2 * q.obsRegs.length) +
      (q.retainedCount + 2) := by
  unfold amortizedTime dMax retainedCount postAppendItems
  dsimp only
  obtain ⟨hup_valid, hup_time⟩ := q.validGraph.execUpsertsTimed q.upserts
  obtain ⟨_, hst_time⟩ := hup_valid.execSetStatesTimed q.stateUpdates
  obtain ⟨_, _, happ_pot⟩ := q.validHistory.appendManyTimed q.appends
  obtain ⟨_, _, _, hreg_time⟩ := q.registry.registerTimed_spec q.subscriber q.obsRegs
  obtain ⟨_, _, hcmp_time⟩ := compactCachedTimed_spec q.cost q.trunc q.summaryId q.summaryPayload
    (q.initHistory.appendManyTimed q.appends).ret.items q.budget
  set d₁ := maxUpsertDegree q.bt q.graph q.upserts
  set d₂ := maxSetStateDegree (execUpsertsTimed q.bt q.upserts).ret
    (execUpsertsGraph q.graph q.upserts) q.stateUpdates
  have hlog₁ : Nat.log 2 (d₁ + 1) ≤ Nat.log 2 (max d₁ d₂ + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right (le_max_left d₁ d₂) 1)
  have hlog₂ : Nat.log 2 (d₂ + 1) ≤ Nat.log 2 (max d₁ d₂ + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right (le_max_right d₁ d₂) 1)
  have hup' : (execUpsertsTimed q.bt q.upserts).time ≤
      q.upserts.length * (2 + 4 * Nat.log 2 (max d₁ d₂ + 1)) :=
    hup_time.trans (Nat.mul_le_mul_left _ (by omega))
  have hst' : (execSetStatesTimed (execUpsertsTimed q.bt q.upserts).ret q.stateUpdates).time ≤
      q.stateUpdates.length * (2 + 4 * Nat.log 2 (max d₁ d₂ + 1)) :=
    hst_time.trans (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.add_mul]
  omega

end BatchQuery

private theorem nat_log2_succ_le_two_div_log2 {d : ℕ} (hd : 2 ≤ d) :
    (Nat.log 2 (d + 1) : ℝ) ≤ (2 / Real.log 2) * Real.log (d : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℕ) ^ Nat.log 2 (d + 1) ≤ d + 1 := Nat.pow_log_le_self 2 (by omega)
  have hsq : d + 1 ≤ d ^ 2 := by
    have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
    rw [sq]; omega
  have hreal : ((2 : ℝ) ^ Nat.log 2 (d + 1)) ≤ (d : ℝ) ^ 2 := by
    exact_mod_cast hpow.trans hsq
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith

private theorem nat_clog2_le_two_div_log2 {o : ℕ} (ho : 2 ≤ o) :
    (Nat.clog 2 o : ℝ) ≤ (2 / Real.log 2) * Real.log (o : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set k := Nat.clog 2 o
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hle : o ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mp (by omega)
    omega
  have hlt : 2 ^ (k - 1) < o := by
    by_contra hge
    have hle : o ≤ 2 ^ (k - 1) := by omega
    have hcl : k ≤ k - 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hle
    omega
  have hreal : ((2 : ℝ) ^ (k - 1)) ≤ (o : ℝ) := by exact_mod_cast le_of_lt hlt
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow] at hlog
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk_pos, Nat.cast_one]
  rw [hcast] at hlog
  have hlog2_le : Real.log 2 ≤ Real.log (o : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast ho)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith

/-- **Proposition C.1 (Composed batch cost, `main.tex:1287-1307`)**:
a batch of `a` graph upserts, `s` state updates, `h` history appends, `o` observation
registrations, and one cached compaction retaining `q` items runs in
`O((a + s) log d_max + h + o log o + q)` amortized time, where `d_max` is the maximum affected
parent degree in the batch. -/
theorem composed_batch_cost (V S Sub K : Type*) [LinearOrder V] [DecidableEq S]
    [DecidableEq Sub] [LinearOrder K] :
    CostIsBigO Filter.atTop
      (fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
        (p.1 : ℝ) * Real.log (p.2.1 : ℝ) +
        (p.2.2.1 : ℝ) +
        (p.2.2.2.1 : ℝ) * Real.log (p.2.2.2.1 : ℝ) +
        (p.2.2.2.2 : ℝ))
      (fun q : BatchQuery V S Sub K =>
        (q.upserts.length + q.stateUpdates.length, q.dMax, q.appends.length,
          q.obsRegs.length, q.retainedCount))
      (fun q : BatchQuery V S Sub K => q.amortizedTime) := by
  refine CostIsBigO.of_le_nat
    (F := fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      p.1 * (2 + 4 * Nat.log 2 (p.2.1 + 1)) +
      3 * p.2.2.1 +
      (p.2.2.2.1 * Nat.clog 2 p.2.2.2.1 + 2 * p.2.2.2.1) +
      (p.2.2.2.2 + 2))
    (fun p₁ p₂ hp => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hp
      dsimp only
      have hl := Nat.log_mono_right (b := 2) (Nat.add_le_add_right h2 1)
      have hc := Nat.clog_mono_right 2 h4
      have hm1 : p₁.1 * (2 + 4 * Nat.log 2 (p₁.2.1 + 1)) ≤
          p₂.1 * (2 + 4 * Nat.log 2 (p₂.2.1 + 1)) :=
        Nat.mul_le_mul h1 (by omega)
      have hm4 : p₁.2.2.2.1 * Nat.clog 2 p₁.2.2.2.1 ≤ p₂.2.2.2.1 * Nat.clog 2 p₂.2.2.2.1 :=
        Nat.mul_le_mul h4 hc
      omega)
    ?_
    (fun q => q.amortizedTime_le)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := max (10 / Real.log 2) 3
  have hC10 : 10 / Real.log 2 ≤ C := le_max_left _ _
  have hC3 : 3 ≤ C := le_max_right _ _
  have hC4 : 4 / Real.log 2 ≤ C := by
    have : 4 / Real.log 2 ≤ 10 / Real.log 2 :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlog2)
    exact this.trans hC10
  refine IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (0, 2, 0, 2, 1)] with p hp
  rcases p with ⟨as_, d, h, o, q⟩
  obtain ⟨_, hd, _, ho, hq⟩ := hp
  dsimp only at hd ho hq
  have hlog_d_ge : Real.log 2 ≤ Real.log (d : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hd)
  have hlog_o_ge : Real.log 2 ≤ Real.log (o : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast ho)
  have hlog_d_pos : 0 < Real.log (d : ℝ) := hlog2.trans_le hlog_d_ge
  have hlog_o_pos : 0 < Real.log (o : ℝ) := hlog2.trans_le hlog_o_ge
  have hterm1 : (2 : ℝ) + 4 * (Nat.log 2 (d + 1) : ℝ) ≤ (10 / Real.log 2) * Real.log (d : ℝ) := by
    have h1 := nat_log2_succ_le_two_div_log2 hd
    have h2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (d : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
    calc (2 : ℝ) + 4 * (Nat.log 2 (d + 1) : ℝ)
        ≤ (2 / Real.log 2) * Real.log (d : ℝ) + 4 * ((2 / Real.log 2) * Real.log (d : ℝ)) := by
          linarith
      _ = (10 / Real.log 2) * Real.log (d : ℝ) := by ring
  have hterm1' : (as_ : ℝ) * ((2 : ℝ) + 4 * (Nat.log 2 (d + 1) : ℝ)) ≤
      C * ((as_ : ℝ) * Real.log (d : ℝ)) := by
    calc (as_ : ℝ) * ((2 : ℝ) + 4 * (Nat.log 2 (d + 1) : ℝ))
        ≤ (as_ : ℝ) * ((10 / Real.log 2) * Real.log (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hterm1 (Nat.cast_nonneg as_)
      _ = (10 / Real.log 2) * ((as_ : ℝ) * Real.log (d : ℝ)) := by ring
      _ ≤ C * ((as_ : ℝ) * Real.log (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hC10 (by positivity)
  have hterm2 : 3 * (h : ℝ) ≤ C * (h : ℝ) := mul_le_mul_of_nonneg_right hC3 (Nat.cast_nonneg h)
  have hterm3 : (o : ℝ) * (Nat.clog 2 o : ℝ) + 2 * (o : ℝ) ≤
      C * ((o : ℝ) * Real.log (o : ℝ)) := by
    have hcl := nat_clog2_le_two_div_log2 ho
    have h2 : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log (o : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
    have hsum : (Nat.clog 2 o : ℝ) + 2 ≤ (4 / Real.log 2) * Real.log (o : ℝ) := by
      calc (Nat.clog 2 o : ℝ) + 2
          ≤ (2 / Real.log 2) * Real.log (o : ℝ) + (2 / Real.log 2) * Real.log (o : ℝ) := by
            linarith
        _ = (4 / Real.log 2) * Real.log (o : ℝ) := by ring
    calc (o : ℝ) * (Nat.clog 2 o : ℝ) + 2 * (o : ℝ)
        = (o : ℝ) * ((Nat.clog 2 o : ℝ) + 2) := by ring
      _ ≤ (o : ℝ) * ((4 / Real.log 2) * Real.log (o : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg o)
      _ = (4 / Real.log 2) * ((o : ℝ) * Real.log (o : ℝ)) := by ring
      _ ≤ C * ((o : ℝ) * Real.log (o : ℝ)) :=
          mul_le_mul_of_nonneg_right hC4 (by positivity)
  have hterm4 : (q : ℝ) + 2 ≤ C * (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    calc (q : ℝ) + 2 ≤ 3 * (q : ℝ) := by linarith
      _ ≤ C * (q : ℝ) := mul_le_mul_of_nonneg_right hC3 (by positivity)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  linarith

/-! ### Concrete non-degenerate intended-domain witnesses (Figure 1 & Appendix C) -/

/-- Edge list of Figure 1 (`\label{fig:trace-graph}`, `main.tex:272-298`):
`(0, 1, active)`, `(0, 2, closed)`, `(1, 3, active)`, `(2, 4, active)`, `(2, 5, closed)`. -/
def fig1Edges : List (ℕ × ℕ × EdgeState) :=
  [(0, 1, .active), (0, 2, .closed), (1, 3, .active), (2, 4, .active), (2, 5, .closed)]

/-- Abstract `TraceGraph` of Figure 1 (`main.tex:272-298`). -/
def fig1Graph : TraceGraph ℕ EdgeState :=
  execUpsertsGraph ⟨{0}, 0, ∅⟩ fig1Edges

/-- Balanced-bucket `BalancedTraceGraph` of Figure 1 (`main.tex:272-298`). -/
def fig1Balanced : BalancedTraceGraph ℕ EdgeState :=
  (execUpsertsTimed (BalancedTraceGraph.empty 0) fig1Edges).ret

/-- **Figure 1 Witness (`\label{fig:trace-graph}`, `main.tex:272-298`)**:
non-degenerate 6-vertex graph with root `0`, proving `ValidRep`, `WellFormed`,
`CurrentParentInvariant`, and the exact active-descendant lists `[1, 3]` from root `0` and `[4]`
from vertex `2`. -/
theorem fig_trace_graph_witness :
    fig1Balanced.ValidRep fig1Graph ∧
    fig1Graph.WellFormed ∧
    fig1Graph.CurrentParentInvariant ∧
    (fig1Balanced.bfsDescendantsTimed [.active, .closed] (· == .active) 0
      fig1Graph.vertices.card).ret = [1, 3] ∧
    (fig1Balanced.bfsDescendantsTimed [.active, .closed] (· == .active) 2
      fig1Graph.vertices.card).ret = [4] := by
  have hwf0 : (⟨{0}, 0, ∅⟩ : TraceGraph ℕ EdgeState).WellFormed :=
    TraceGraph.wellFormed_singleton 0
  have hvalid : fig1Balanced.ValidRep fig1Graph :=
    ((BalancedTraceGraph.validRep_empty 0).execUpsertsTimed fig1Edges).1
  have hwf : fig1Graph.WellFormed := hwf0.execUpsertsGraph fig1Edges
  have hinv : fig1Graph.CurrentParentInvariant := hvalid.currentParentInvariant
  have hst_nd : ([EdgeState.active, EdgeState.closed] : List EdgeState).Nodup := by decide
  have hst_all : ∀ σ : EdgeState, σ ∈ [EdgeState.active, EdgeState.closed] := by
    intro σ; cases σ <;> simp
  have hedge : ∀ e : TraceEdge ℕ EdgeState, e ∈ fig1Graph.edges ↔
      e = ⟨0, 1, .active⟩ ∨ e = ⟨0, 2, .closed⟩ ∨ e = ⟨1, 3, .active⟩ ∨
      e = ⟨2, 4, .active⟩ ∨ e = ⟨2, 5, .closed⟩ := by
    intro e
    simp only [fig1Graph, fig1Edges, execUpsertsGraph, TraceGraph.mem_upsert_edges_iff,
      Finset.notMem_empty, false_and, or_false]
    constructor
    · rintro (rfl | ⟨rfl | ⟨rfl | ⟨rfl | ⟨rfl, _⟩, _⟩, _⟩, _⟩) <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
  have hchild : ∀ u v : ℕ, v ∈ fig1Graph.children (· == .active) u ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4) := by
    intro u v
    rw [TraceGraph.mem_children_iff]
    constructor
    · rintro ⟨σ, he, hact⟩
      rcases (hedge _).mp he with h | h | h | h | h <;>
        cases h <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨.active, (hedge _).mpr (by simp), rfl⟩
      · exact ⟨.active, (hedge _).mpr (by simp), rfl⟩
      · exact ⟨.active, (hedge _).mpr (by simp), rfl⟩
  have hdesc0 : ∀ w : ℕ, w ∈ fig1Graph.desc (· == .active) 0 ↔ w = 1 ∨ w = 3 := by
    intro w
    constructor
    · intro hw
      have hsub : fig1Graph.desc (· == .active) 0 ⊆ ({1, 3} : Set ℕ) := by
        refine fig1Graph.desc_subset_of_closed _ _ ?_ ?_
        · intro x hx
          rcases (hchild 0 x).mp hx with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
        · intro x hx y hy
          rcases hx with rfl | rfl <;>
            rcases (hchild _ y).mp hy with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ <;> simp_all
      simpa using hsub hw
    · rintro (rfl | rfl)
      · exact fig1Graph.mem_desc_of_mem_children ((hchild 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
      · exact fig1Graph.mem_desc_tail
          (fig1Graph.mem_desc_of_mem_children ((hchild 0 1).mpr (Or.inl ⟨rfl, rfl⟩)))
          ((hchild 1 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hdesc2 : ∀ w : ℕ, w ∈ fig1Graph.desc (· == .active) 2 ↔ w = 4 := by
    intro w
    constructor
    · intro hw
      have hsub : fig1Graph.desc (· == .active) 2 ⊆ ({4} : Set ℕ) := by
        refine fig1Graph.desc_subset_of_closed _ _ ?_ ?_
        · intro x hx
          rcases (hchild 2 x).mp hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;> simp_all
        · intro x hx y hy
          rcases hx with rfl
          rcases (hchild 4 y).mp hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
      simpa using hsub hw
    · rintro rfl
      exact fig1Graph.mem_desc_of_mem_children ((hchild 2 4).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hspec0 := hvalid.bfsDescendantsTimed_spec hwf hst_nd hst_all (· == .active) 0 le_rfl
  have hspec2 := hvalid.bfsDescendantsTimed_spec hwf hst_nd hst_all (· == .active) 2 le_rfl
  refine ⟨hvalid, hwf, hinv, ?_, ?_⟩
  · obtain ⟨hnd0, hmem0, hpw0⟩ := hspec0
    set L := (fig1Balanced.bfsDescendantsTimed [.active, .closed] (· == .active) 0
      fig1Graph.vertices.card).ret
    have h1in : 1 ∈ L := (hmem0 1).mpr ((hdesc0 1).mpr (Or.inl rfl))
    have h3in : 3 ∈ L := (hmem0 3).mpr ((hdesc0 3).mpr (Or.inr rfl))
    have hall : ∀ x ∈ L, x = 1 ∨ x = 3 := fun x hx => (hdesc0 x).mp ((hmem0 x).mp hx)
    have hd1 : fig1Graph.filteredDist (· == .active) 0 1 = 1 :=
      (fig1Graph.filteredDist_eq_one_iff ((hdesc0 1).mpr (Or.inl rfl))).mpr
        ((hchild 0 1).mpr (Or.inl ⟨rfl, rfl⟩))
    have hd3 : fig1Graph.filteredDist (· == .active) 0 3 = 2 := by
      have hge1 := (fig1Graph.filteredDist_spec ((hdesc0 3).mpr (Or.inr rfl))).1
      have hne1 : fig1Graph.filteredDist (· == .active) 0 3 ≠ 1 := by
        intro h1
        have hc := (fig1Graph.filteredDist_eq_one_iff ((hdesc0 3).mpr (Or.inr rfl))).mp h1
        have := (hchild 0 3).mp hc
        omega
      have hle2 : fig1Graph.filteredDist (· == .active) 0 3 ≤ 2 :=
        fig1Graph.filteredDist_le_of_hasFilteredPath (by omega)
          (.tail (.single ((hchild 0 1).mpr (Or.inl ⟨rfl, rfl⟩)))
            ((hchild 1 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      omega
    cases hL : L with
    | nil => simp [hL] at h1in
    | cons a rest =>
      cases rest with
      | nil =>
        have ha1 : 1 = a := by simpa [hL] using h1in
        have ha3 : 3 = a := by simpa [hL] using h3in
        omega
      | cons b rest' =>
        cases rest' with
        | nil =>
          rw [hL] at hnd0 hpw0 hall
          have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd0).1 (List.mem_singleton.mpr h)
          have ha := hall a List.mem_cons_self
          have hb := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hle := (List.pairwise_cons.mp hpw0).1 b List.mem_cons_self
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · rw [hd3, hd1] at hle; omega
          · exact absurd rfl hab
        | cons c rest'' =>
          rw [hL] at hnd0 hall
          have ha := hall a List.mem_cons_self
          have hb := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hc := hall c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          obtain ⟨hna, hnd1⟩ := List.nodup_cons.mp hnd0
          obtain ⟨hnb, _⟩ := List.nodup_cons.mp hnd1
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
            simp_all
  · obtain ⟨hnd2, hmem2, _⟩ := hspec2
    set L := (fig1Balanced.bfsDescendantsTimed [.active, .closed] (· == .active) 2
      fig1Graph.vertices.card).ret
    have h4in : 4 ∈ L := (hmem2 4).mpr ((hdesc2 4).mpr rfl)
    have hall : ∀ x ∈ L, x = 4 := fun x hx => (hdesc2 x).mp ((hmem2 x).mp hx)
    cases hL : L with
    | nil => simp [hL] at h4in
    | cons a rest =>
      cases rest with
      | nil =>
        have ha : a = 4 := hall a (by simp [hL])
        subst ha; rfl
      | cons b rest' =>
        rw [hL] at hnd2 hall
        have ha : a = 4 := hall a List.mem_cons_self
        have hb : b = 4 := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
        subst ha; subst hb
        exact absurd List.mem_cons_self (List.nodup_cons.mp hnd2).1

/-- **Extended Example Witness (Appendix C, `main.tex:1235-1285`)**:
end-to-end non-degenerate witness combining:
1. the 6-vertex trace graph after closing vertex `2` (active descendants `{1, 3, 4, 5}`, all
   descendants `{1, 2, 3, 4, 5}`),
2. Algorithm 1 pagination of 5 items with page size `2`,
3. Algorithm 5 observation registry on `["root"]` (recursive) and `["root", "branch", "4"]` (exact)
   with notification projection on `["root", "branch", "4", "value"]` vs `["root", "branch", "4"]`,
4. Lemma 4.3 delta overlay across `update "a" "x" "y"` and `moveUpdate "a" "b" "y" none "z"`,
5. combined `BDTS.Valid` state with non-empty history and bounded cost cache. -/
theorem extended_example_witness :
    (∃ (G : TraceGraph ℕ EdgeState) (bt : BalancedTraceGraph ℕ EdgeState),
      bt.ValidRep G ∧ G.WellFormed ∧
      (∀ w, w ∈ (bt.bfsDescendantsTimed [.active, .closed] (· == .active) 0
        G.vertices.card).ret ↔ w ∈ ({1, 3, 4, 5} : Finset ℕ)) ∧
      (∀ w, w ∈ (bt.bfsDescendantsTimed [.active, .closed] (fun _ => true) 0
        G.vertices.card).ret ↔ w ∈ ({1, 2, 3, 4, 5} : Finset ℕ))) ∧
    (let H : List ℕ := [1, 2, 3, 4, 5];
      (pageHistory H 0 2).items = [1, 2] ∧ (pageHistory H 0 2).nextCursor = some 2 ∧
      (pageHistory H 2 2).items = [3, 4] ∧ (pageHistory H 2 2).nextCursor = some 4 ∧
      (pageHistory H 4 2).items = [5] ∧ (pageHistory H 4 2).nextCursor = none) ∧
    (∃ reg : ObservationRegistry ℕ (List String),
      reg.CountConsistent ∧
      reg.projectNotifications ["root", "branch", "4", "value"] = {1} ∧
      reg.projectNotifications ["root", "branch", "4"] = {1, 2}) ∧
    (let ops : List (OverlayOp String String) :=
        [.update "a" "x" "y", .moveUpdate "a" "b" "y" none "z"];
      let ov := (DeltaOverlay.empty (K := String) (V := String)).applyOps ops;
      ov.valid = true ∧
      ov.changedKeys = ({"a", "b"} : Set String) ∧
      ("a", "b") ∈ ov.reportedRenames) ∧
    (∃ (B : BDTS ℕ EdgeState String) (G : TraceGraph ℕ EdgeState),
      B.Valid G ∅ (fun h => {h.id}) String.utf8ByteSize ∧
      B.history.items.length = 3 ∧
      B.costCache.capacity = 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: 6-vertex Appendix C graph after closing vertex 2
    let ops : List (ℕ × ℕ × EdgeState) :=
      [(0, 1, .active), (0, 2, .active), (0, 3, .active), (1, 4, .active), (4, 5, .active)]
    let G₀ : TraceGraph ℕ EdgeState := execUpsertsGraph ⟨{0}, 0, ∅⟩ ops
    let bt₀ : BalancedTraceGraph ℕ EdgeState :=
      (execUpsertsTimed (BalancedTraceGraph.empty 0) ops).ret
    let G : TraceGraph ℕ EdgeState := G₀.setState 2 .closed
    let bt : BalancedTraceGraph ℕ EdgeState := (bt₀.setStateTimed 2 .closed).ret
    have hwf_init : (⟨{0}, 0, ∅⟩ : TraceGraph ℕ EdgeState).WellFormed :=
      TraceGraph.wellFormed_singleton 0
    have hwf : G.WellFormed := (hwf_init.execUpsertsGraph ops).setState 2 .closed
    have hvalid : bt.ValidRep G :=
      (((BalancedTraceGraph.validRep_empty 0).execUpsertsTimed ops).1).setStateTimed 2 .closed
    have hst_nd : ([EdgeState.active, EdgeState.closed] : List EdgeState).Nodup := by decide
    have hst_all : ∀ σ : EdgeState, σ ∈ [EdgeState.active, EdgeState.closed] := by
      intro σ; cases σ <;> simp
    have hedge0 : ∀ e : TraceEdge ℕ EdgeState, e ∈ G₀.edges ↔
        e = ⟨0, 1, .active⟩ ∨ e = ⟨0, 2, .active⟩ ∨ e = ⟨0, 3, .active⟩ ∨
        e = ⟨1, 4, .active⟩ ∨ e = ⟨4, 5, .active⟩ := by
      intro e
      simp only [G₀, ops, execUpsertsGraph, TraceGraph.mem_upsert_edges_iff,
        Finset.notMem_empty, false_and, or_false]
      constructor
      · rintro (rfl | ⟨rfl | ⟨rfl | ⟨rfl | ⟨rfl, _⟩, _⟩, _⟩, _⟩) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp
    have hedge : ∀ e : TraceEdge ℕ EdgeState, e ∈ G.edges ↔
        e = ⟨0, 1, .active⟩ ∨ e = ⟨0, 2, .closed⟩ ∨ e = ⟨0, 3, .active⟩ ∨
        e = ⟨1, 4, .active⟩ ∨ e = ⟨4, 5, .active⟩ := by
      intro e
      simp only [G, TraceGraph.mem_setState_edges_iff]
      constructor
      · rintro ⟨e₀, he₀, rfl⟩
        rcases (hedge0 e₀).mp he₀ with rfl | rfl | rfl | rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨⟨0, 1, .active⟩, (hedge0 _).mpr (by simp), by simp⟩
        · exact ⟨⟨0, 2, .active⟩, (hedge0 _).mpr (by simp), by simp⟩
        · exact ⟨⟨0, 3, .active⟩, (hedge0 _).mpr (by simp), by simp⟩
        · exact ⟨⟨1, 4, .active⟩, (hedge0 _).mpr (by simp), by simp⟩
        · exact ⟨⟨4, 5, .active⟩, (hedge0 _).mpr (by simp), by simp⟩
    have hch_act : ∀ u v : ℕ, v ∈ G.children (· == .active) u ↔
        (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 5) := by
      intro u v
      rw [TraceGraph.mem_children_iff]
      constructor
      · rintro ⟨σ, he, hact⟩
        rcases (hedge _).mp he with h | h | h | h | h <;> cases h <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨.active, (hedge _).mpr (by simp), rfl⟩
        · exact ⟨.active, (hedge _).mpr (by simp), rfl⟩
        · exact ⟨.active, (hedge _).mpr (by simp), rfl⟩
        · exact ⟨.active, (hedge _).mpr (by simp), rfl⟩
    have hch_all : ∀ u v : ℕ, v ∈ G.children (fun _ => true) u ↔
        (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
        (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 5) := by
      intro u v
      rw [TraceGraph.mem_children_iff]
      constructor
      · rintro ⟨σ, he, _⟩
        rcases (hedge _).mp he with h | h | h | h | h <;> cases h <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨.active, (hedge _).mpr (by simp), rfl⟩
        · exact ⟨.closed, (hedge _).mpr (by simp), rfl⟩
        · exact ⟨.active, (hedge _).mpr (by simp), rfl⟩
        · exact ⟨.active, (hedge _).mpr (by simp), rfl⟩
        · exact ⟨.active, (hedge _).mpr (by simp), rfl⟩
    refine ⟨G, bt, hvalid, hwf, ?_, ?_⟩
    · intro w
      rw [(hvalid.bfsDescendantsTimed_spec hwf hst_nd hst_all (· == .active) 0 le_rfl).2.1]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        have hsub : G.desc (· == .active) 0 ⊆ ({1, 3, 4, 5} : Set ℕ) := by
          refine G.desc_subset_of_closed _ _ ?_ ?_
          · intro x hx
            rcases (hch_act 0 x).mp hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
          · intro x hx y hy
            rcases hx with rfl | rfl | rfl | rfl <;>
              rcases (hch_act _ y).mp hy with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp_all
        simpa using hsub hw
      · rintro (rfl | rfl | rfl | rfl)
        · exact G.mem_desc_of_mem_children ((hch_act 0 1).mpr (by simp))
        · exact G.mem_desc_of_mem_children ((hch_act 0 3).mpr (by simp))
        · exact G.mem_desc_tail (G.mem_desc_of_mem_children ((hch_act 0 1).mpr (by simp)))
            ((hch_act 1 4).mpr (by simp))
        · exact G.mem_desc_tail
            (G.mem_desc_tail (G.mem_desc_of_mem_children ((hch_act 0 1).mpr (by simp)))
              ((hch_act 1 4).mpr (by simp)))
            ((hch_act 4 5).mpr (by simp))
    · intro w
      rw [(hvalid.bfsDescendantsTimed_spec hwf hst_nd hst_all (fun _ => true) 0 le_rfl).2.1]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        have hsub : G.desc (fun _ => true) 0 ⊆ ({1, 2, 3, 4, 5} : Set ℕ) := by
          refine G.desc_subset_of_closed _ _ ?_ ?_
          · intro x hx
            rcases (hch_all 0 x).mp hx with
              ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
          · intro x hx y hy
            rcases hx with rfl | rfl | rfl | rfl | rfl <;>
              rcases (hch_all _ y).mp hy with
                ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp_all
        simpa using hsub hw
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact G.mem_desc_of_mem_children ((hch_all 0 1).mpr (by simp))
        · exact G.mem_desc_of_mem_children ((hch_all 0 2).mpr (by simp))
        · exact G.mem_desc_of_mem_children ((hch_all 0 3).mpr (by simp))
        · exact G.mem_desc_tail (G.mem_desc_of_mem_children ((hch_all 0 1).mpr (by simp)))
            ((hch_all 1 4).mpr (by simp))
        · exact G.mem_desc_tail
            (G.mem_desc_tail (G.mem_desc_of_mem_children ((hch_all 0 1).mpr (by simp)))
              ((hch_all 1 4).mpr (by simp)))
            ((hch_all 4 5).mpr (by simp))
  · -- Part 2: Pagination of 5 items with page size 2
    simp only [pageHistory_items, pageHistory_nextCursor]
    decide
  · -- Part 3: Observation registry with recursive ["root"] and exact ["root", "branch", "4"]
    let r₀ : ObservationRegistry ℕ (List String) := ObservationRegistry.empty
    let r₁ := (r₀.registerTimed 1 [(["root"], .recursive)]).ret
    let r₂ := (r₁.registerTimed 2 [(["root", "branch", "4"], .exact)]).ret
    have hs1 := r₀.registerTimed_spec 1 [(["root"], .recursive)]
    have hs2 := r₁.registerTimed_spec 2 [(["root", "branch", "4"], .exact)]
    have hc1 := hs1.1 (by convert ObservationRegistry.countConsistent_empty)
    have hc2' := hs2.1 hc1
    have hc2 : r₂.CountConsistent := by convert hc2'
    have hsubs1 : r₂.subs 1 = {(["root"], .recursive)} := by
      rw [hs2.2.2.1 1 (by decide), hs1.2.1, ObservationRegistry.empty_subs]
      simp
    have hsubs2 : r₂.subs 2 = {(["root", "branch", "4"], .exact)} := by
      rw [hs2.2.1, hs1.2.2.1 2 (by decide), ObservationRegistry.empty_subs]
      simp
    have hsubs_other : ∀ s, s ≠ 1 → s ≠ 2 → r₂.subs s = ∅ := by
      intro s h1 h2
      rw [hs2.2.2.1 s h2, hs1.2.2.1 s h1, ObservationRegistry.empty_subs]
    refine ⟨r₂, hc2, ?_, ?_⟩
    · ext s
      rw [hc2.mem_projectNotifications_iff]
      simp only [Finset.mem_singleton]
      by_cases h1 : s = 1
      · subst h1
        rw [hsubs1]
        simp [ObservationRegistry.matchesPathKey_recursive]
      · by_cases h2 : s = 2
        · subst h2
          rw [hsubs2]
          simp [ObservationRegistry.matchesPathKey_exact]
        · rw [hsubs_other s h1 h2]
          simp [h1]
    · ext s
      rw [hc2.mem_projectNotifications_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : s = 1
      · subst h1
        rw [hsubs1]
        simp [ObservationRegistry.matchesPathKey_recursive]
      · by_cases h2 : s = 2
        · subst h2
          rw [hsubs2]
          simp [ObservationRegistry.matchesPathKey_exact]
        · rw [hsubs_other s h1 h2]
          simp [h1, h2]
  · -- Part 4: Delta overlay update "a" x->y followed by moveUpdate "a" -> "b" (z)
    let M₀ : String → Option String := fun k => if k = "a" then some "x" else none
    let M₁ : String → Option String := Function.update M₀ "a" (some "y")
    let M₂ : String → Option String :=
      Function.update (Function.update M₁ "a" none) "b" (some "z")
    have hstep1 : DeltaOverlay.ExactStoreStep (.update "a" "x" "y") M₀ M₁ :=
      DeltaOverlay.exactStoreStep_update.mpr ⟨by simp [M₀], rfl⟩
    have hstep2 : DeltaOverlay.ExactStoreStep (.moveUpdate "a" "b" "y" none "z") M₁ M₂ :=
      DeltaOverlay.exactStoreStep_moveUpdate.mpr
        ⟨by simp [M₁], by simp [M₁, M₀], rfl⟩
    have hrun : DeltaOverlay.ExactStoreRun
        [.update "a" "x" "y", .moveUpdate "a" "b" "y" none "z"] M₀ M₂ :=
      .cons hstep1 (.cons hstep2 (.nil M₂))
    obtain ⟨hval, hchg, _⟩ := DeltaOverlay.overlay_exactness M₀ M₂ _ hrun
    refine ⟨hval, ?_, ?_⟩
    · rw [hchg]
      ext k
      rw [← DeltaOverlay.ne_iff_mem_mapDiffKeys]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases ha : k = "a"
      · subst ha; simp [M₀, M₁, M₂]
      · by_cases hb : k = "b"
        · subst hb; simp [M₀, M₁, M₂]
        · simp [M₀, M₁, M₂, ha, hb]
    · rw [DeltaOverlay.mem_reportedRenames_iff]
      dsimp only
      set ov₀ := DeltaOverlay.empty (K := String) (V := String)
      set ov₁ := ov₀.applyOp (.update "a" "x" "y")
      set ov₂ := ov₁.applyOp (.moveUpdate "a" "b" "y" none "z")
      have hov_eq :
          ov₀.applyOps [.update "a" "x" "y", .moveUpdate "a" "b" "y" none "z"] = ov₂ := by
        rw [DeltaOverlay.applyOps_cons, DeltaOverlay.applyOps_cons, DeltaOverlay.applyOps_nil]
      rw [hov_eq]
      have horig1 : ov₁.origin "a" = none := by
        rw [DeltaOverlay.applyOp_update_origin, DeltaOverlay.empty_origin]
      have hcur1 : ov₁.current "a" = some "y" :=
        DeltaOverlay.applyOp_update_current_self ov₀ "a" "x" "y"
      have hbase1 : ov₁.baseline "a" = some "x" :=
        DeltaOverlay.applyOp_update_baseline_of_none
          (DeltaOverlay.empty_baseline "a") (DeltaOverlay.empty_current "a") "x" "y"
      have hab : ("a" : String) ≠ "b" := by decide
      refine ⟨by rwa [← hov_eq], ?_, ?_, ?_, ?_⟩
      · rw [DeltaOverlay.applyOp_moveUpdate_origin_self ov₁ hab, horig1]; rfl
      · rw [DeltaOverlay.applyOp_moveUpdate_baseline_src_of_isSome hab (by simp [hcur1]), hbase1]
        rfl
      · rw [DeltaOverlay.applyOp_moveUpdate_current_dst ov₁ hab]; rfl
      · rw [DeltaOverlay.applyOp_moveUpdate_current_src ov₁ hab]; rfl
  · -- Part 5: Combined BDTS.Valid witness with 3 history items and cache capacity 16
    let items : List (TraceItem ℕ) :=
      [⟨0, "init", false⟩, ⟨1, "step-one", false⟩, ⟨3, "step-two", false⟩]
    let H := ((GrowableHistory.empty (α := TraceItem ℕ)).appendManyTimed items).ret
    let B : BDTS ℕ EdgeState String :=
      ⟨fig1Balanced, H, ⟨0, some 128⟩, BoundedCostCache.empty 16⟩
    have hH := (GrowableHistory.valid_empty (α := TraceItem ℕ)).appendManyTimed items
    have hH_items : H.items = items := by
      have := hH.2.1
      rwa [GrowableHistory.items_empty, List.nil_append] at this
    have hfig := fig_trace_graph_witness
    have hcons : TraceReferenceConsistent fig1Graph H.items ∅ (fun h => {h.id}) := by
      refine traceReferenceConsistent_of_forall fun x hx _ v hv => ?_
      rw [hH_items] at hx
      have hvx : v = x.id := Finset.mem_singleton.mp hv
      subst hvx
      left
      simp only [items, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        simp [fig1Graph, fig1Edges, execUpsertsGraph]
    refine ⟨B, fig1Graph, ⟨hfig.2.1, hfig.1, hH.1, hcons,
      BoundedCostCache.recomputable_empty _ 16⟩, ?_, ?_⟩
    · simp [B, hH_items, items]
    · exact BoundedCostCache.capacity_empty 16

/-- **Soft-Capped Log Witness (Definition 3.3, Lemma 3.4, Proposition 4.2)**:
non-degenerate witness with `M = 100`, `ρ = 1/2`, `Δ = 10`: any post-trim sequence of `10`-byte
entries requires at least `k ≥ 5` appends before exceeding the hard cap `100`. -/
theorem soft_capped_log_witness :
    ∀ (L : List ℕ) (xs : List ℕ),
      logBytes id L ≤ 50 →
      (∀ x ∈ xs, id x ≤ 10) →
      100 < logBytes id (L ++ xs) →
      5 ≤ xs.length := by
  intro L xs hL hxs hgt
  have hρ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hL_real : (logBytes id L : ℝ) ≤ (1 / 2 : ℝ) * (100 : ℕ) := by
    have : (logBytes id L : ℝ) ≤ 50 := by exact_mod_cast hL
    linarith
  have ham := (amortized_trimming (bytes := id) (M := 100) (Δ := 10) (ρ := 1 / 2)
    (by omega) hρ1 hL_real hxs).2 hgt
  have hfloor : ⌊(1 - (1 / 2 : ℝ)) * (100 : ℕ) / (10 : ℕ)⌋₊ = 5 := by
    have hval : (1 - (1 / 2 : ℝ)) * (100 : ℕ) / (10 : ℕ) = (5 : ℕ) := by norm_num
    rw [hval, Nat.floor_natCast]
  omega

end Papers.arxiv_2605_22879
