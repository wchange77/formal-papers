module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Függer, Thomas Nowak, "Asymptotic
   Subspace Consensus in Dynamic Networks", arXiv:2602.19121, https://arxiv.org/abs/2602.19121.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Relation
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Computational Model, Subspace Consensus, and Averaging Algorithms

Core definitions for the formalization of Függer and Nowak,
"Asymptotic Subspace Consensus in Dynamic Networks" (`arXiv:2602.19121`, Sections 2–4).

## Main definitions

* `Papers.arxiv_2602_19121.CommGraph`: reflexive directed communication graphs on `Fin n`,
  graph composition `CommGraph.comp`, finite products `CommGraph.listProd`, `k`-rootedness
  (`CommGraph.IsKRooted`), and `k`-broadcastability (`CommGraph.IsKBroadcastable`).
* `Papers.arxiv_2602_19121.ObliviousAdversary`: non-empty sets of communication graphs,
  `IsKRooted`, and `IsKBroadcastable`.
* `Papers.arxiv_2602_19121.Algorithm`: deterministic synchronous round-based message-passing
  algorithms with outputs in `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2602_19121.SolvesSubspaceConsensus`: `d`-to-`s`-dimensional asymptotic
  subspace consensus (`SubspaceAgreement` and `Validity`).
* `Papers.arxiv_2602_19121.AveragingAlgorithm`, `Papers.arxiv_2602_19121.AveragingExec`,
  `Papers.arxiv_2602_19121.AveragingExec.IsAlphaSafe`,
  `Papers.arxiv_2602_19121.AveragingExec.HasMinBroadcastWeight`,
  `Papers.arxiv_2602_19121.equalNeighborAlgorithm`, and
  `Papers.arxiv_2602_19121.AveragingExec.relayAlgorithm`.

## Main results

* `Papers.arxiv_2602_19121.CommGraph.isKRooted_of_isKBroadcastable`: every `k`-broadcastable
  communication graph is `k`-rooted.
* `Papers.arxiv_2602_19121.equalNeighborAlgorithm_isAlphaSafe`: the equal neighbor algorithm
  is `(1 / n)`-safe.
* `Papers.arxiv_2602_19121.AveragingExec.hasMinBroadcastWeight_of_isAlphaSafe`: an
  `α`-safe averaging execution in a `k`-broadcastable adversary has minimum broadcasting
  weight `α`.
* `Papers.arxiv_2602_19121.AveragingExec.poly_antitone`: the convex hull `P(t)` of process
  values is non-increasing in `t`.
-/

namespace Papers.arxiv_2602_19121

public section

/-- Euclidean space `ℝ^d` equipped with the standard Euclidean norm. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 2: Reflexive Directed Communication Graphs -/

/-- A round communication graph on `n` processes with mandatory self-loops (`(i, i) ∈ E`). -/
@[ext]
structure CommGraph (n : ℕ) where
  /-- Directed edge relation: `edge i j` means process `j` receives process `i`'s message. -/
  edge : Fin n → Fin n → Prop
  /-- Every process receives its own message (`(i, i) ∈ E`). -/
  refl : ∀ i : Fin n, edge i i

namespace CommGraph

/-- Identity communication graph having only self-loops. -/
@[expose] def id (n : ℕ) : CommGraph n where
  edge i j := i = j
  refl _ := rfl

/-- Graph product `G₁ ∘ G₂`: `(i, j) ∈ E(G₁ ∘ G₂)` iff `∃ u, (i, u) ∈ E₁ ∧ (u, j) ∈ E₂`. -/
@[expose] def comp {n : ℕ} (G₁ G₂ : CommGraph n) : CommGraph n where
  edge i j := ∃ u : Fin n, G₁.edge i u ∧ G₂.edge u j
  refl i := ⟨i, G₁.refl i, G₂.refl i⟩

/-- Left-to-right product `G₁ ∘ G₂ ∘ ⋯ ∘ G_m` of a list of communication graphs. -/
@[expose] def listProd {n : ℕ} : List (CommGraph n) → CommGraph n
  | [] => CommGraph.id n
  | G :: Gs => CommGraph.comp G (listProd Gs)

/-- Product `G(a) ∘ G(a + 1) ∘ ⋯ ∘ G(a + len - 1)` of a contiguous slice of graphs. -/
@[expose] def rangeProd {n : ℕ} (G : ℕ → CommGraph n) (start : ℕ) : ℕ → CommGraph n
  | 0 => CommGraph.id n
  | len + 1 => CommGraph.comp (G start) (rangeProd G (start + 1) len)

/-- Reachability in a communication graph (`Relation.ReflTransGen G.edge`). -/
@[expose] def Reachable {n : ℕ} (G : CommGraph n) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen G.edge

/-- `M` is a `k`-root set of `G` if `|M| ≤ k` and every process is reachable from `M`. -/
@[expose] def IsRootSet {n : ℕ} (G : CommGraph n) (k : ℕ) (M : Finset (Fin n)) : Prop :=
  M.card ≤ k ∧ ∀ j : Fin n, ∃ i ∈ M, G.Reachable i j

/-- `G` is `k`-rooted if it admits a root set of cardinality at most `k`. -/
@[expose] def IsKRooted {n : ℕ} (k : ℕ) (G : CommGraph n) : Prop :=
  ∃ M : Finset (Fin n), G.IsRootSet k M

/-- `M` is a `k`-broadcasting set of `G` if `|M| ≤ k` and every process has an incoming edge
from at least one process in `M`. -/
@[expose] def IsBroadcastSet {n : ℕ} (G : CommGraph n) (k : ℕ) (M : Finset (Fin n)) : Prop :=
  M.card ≤ k ∧ ∀ j : Fin n, ∃ i ∈ M, G.edge i j

/-- `G` is `k`-broadcastable if it admits a broadcasting set of cardinality at most `k`. -/
@[expose] def IsKBroadcastable {n : ℕ} (k : ℕ) (G : CommGraph n) : Prop :=
  ∃ M : Finset (Fin n), G.IsBroadcastSet k M

/-- Associativity of communication graph composition. -/
theorem comp_assoc {n : ℕ} (G₁ G₂ G₃ : CommGraph n) :
    (G₁.comp G₂).comp G₃ = G₁.comp (G₂.comp G₃) := by
  ext i j
  simp only [comp]
  constructor
  · rintro ⟨v, ⟨u, h₁, h₂⟩, h₃⟩
    exact ⟨u, h₁, v, h₂, h₃⟩
  · rintro ⟨u, h₁, v, h₂, h₃⟩
    exact ⟨v, ⟨u, h₁, h₂⟩, h₃⟩

/-- Left identity for communication graph composition. -/
@[simp] theorem id_comp {n : ℕ} (G : CommGraph n) : (CommGraph.id n).comp G = G := by
  ext i j
  simp [comp, id]

/-- Right identity for communication graph composition. -/
@[simp] theorem comp_id {n : ℕ} (G : CommGraph n) : G.comp (CommGraph.id n) = G := by
  ext i j
  simp [comp, id]

/-- Edges of the identity communication graph are precisely self-loops. -/
@[simp] theorem edge_id {n : ℕ} (i j : Fin n) : (CommGraph.id n).edge i j ↔ i = j :=
  Iff.rfl

/-- Product of the empty list of communication graphs is the identity graph. -/
@[simp] theorem listProd_nil {n : ℕ} : listProd ([] : List (CommGraph n)) = CommGraph.id n := by
  rfl

/-- Product of a cons list of communication graphs. -/
theorem listProd_cons {n : ℕ} (G : CommGraph n) (Gs : List (CommGraph n)) :
    listProd (G :: Gs) = G.comp (listProd Gs) := by
  rfl

/-- Empty contiguous graph product is the identity graph. -/
@[simp] theorem rangeProd_zero {n : ℕ} (G : ℕ → CommGraph n) (start : ℕ) :
    rangeProd G start 0 = CommGraph.id n := by
  rfl

/-- Step equation for contiguous graph products. -/
theorem rangeProd_succ {n : ℕ} (G : ℕ → CommGraph n) (start len : ℕ) :
    rangeProd G start (len + 1) = (G start).comp (rangeProd G (start + 1) len) := by
  rfl

/-- Length-1 contiguous graph product is the single graph at `start`. -/
@[simp] theorem rangeProd_one {n : ℕ} (G : ℕ → CommGraph n) (start : ℕ) :
    rangeProd G start 1 = G start := by
  rw [rangeProd_succ, rangeProd_zero, comp_id]

/-- Every edge of `G₁` survives in `G₁ ∘ G₂` by reflexivity of `G₂`. -/
theorem edge_comp_of_left {n : ℕ} {G₁ G₂ : CommGraph n} {i j : Fin n} (h : G₁.edge i j) :
    (G₁.comp G₂).edge i j :=
  ⟨j, h, G₂.refl j⟩

/-- Every edge of `G₂` survives in `G₁ ∘ G₂` by reflexivity of `G₁`. -/
theorem edge_comp_of_right {n : ℕ} {G₁ G₂ : CommGraph n} {i j : Fin n} (h : G₂.edge i j) :
    (G₁.comp G₂).edge i j :=
  ⟨i, G₁.refl i, h⟩

/-- Composition of `listProd` over appended lists. -/
theorem listProd_append {n : ℕ} (L₁ L₂ : List (CommGraph n)) :
    listProd (L₁ ++ L₂) = (listProd L₁).comp (listProd L₂) := by
  induction L₁ with
  | nil => simp
  | cons G Gs ih => simp [listProd_cons, ih, comp_assoc]

/-- `listProd` on a singleton list. -/
@[simp] theorem listProd_singleton {n : ℕ} (G : CommGraph n) : listProd [G] = G := by
  simp [listProd_cons]

/-- Splitting `rangeProd` at an intermediate offset. -/
theorem rangeProd_add {n : ℕ} (G : ℕ → CommGraph n) (start len₁ len₂ : ℕ) :
    rangeProd G start (len₁ + len₂) =
      (rangeProd G start len₁).comp (rangeProd G (start + len₁) len₂) := by
  induction len₁ generalizing start with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, rangeProd_succ, rangeProd_succ, ih (start + 1), comp_assoc]
    have hidx : start + 1 + m = start + (m + 1) := by omega
    rw [hidx]

/-- `rangeProd` agrees with `listProd` of `List.ofFn`. -/
theorem rangeProd_eq_listProd {n : ℕ} (G : ℕ → CommGraph n) (start len : ℕ) :
    rangeProd G start len = listProd (List.ofFn (fun i : Fin len ↦ G (start + i.1))) := by
  induction len generalizing start with
  | zero => simp
  | succ m ih =>
    rw [rangeProd_succ, List.ofFn_succ, listProd_cons, ih (start + 1)]
    have hfn : (fun i : Fin m ↦ G (start + 1 + i.1)) =
        (fun i : Fin m ↦ G (start + i.succ.1)) := by
      funext i
      congr 1
      simp only [Fin.val_succ]
      omega
    simp only [Fin.val_zero, Nat.add_zero]
    rw [hfn]

/-- Appending one more graph at the right end of `rangeProd`. -/
theorem rangeProd_succ_right {n : ℕ} (G : ℕ → CommGraph n) (start len : ℕ) :
    rangeProd G start (len + 1) = (rangeProd G start len).comp (G (start + len)) := by
  rw [rangeProd_add]
  simp

/-- Every `k`-broadcasting set is a `k`-root set. -/
theorem IsBroadcastSet.isRootSet {n k : ℕ} {G : CommGraph n} {M : Finset (Fin n)}
    (h : G.IsBroadcastSet k M) : G.IsRootSet k M :=
  ⟨h.1, fun j ↦ let ⟨i, hi, hij⟩ := h.2 j; ⟨i, hi, Relation.ReflTransGen.single hij⟩⟩

/-- Every `k`-broadcastable communication graph is `k`-rooted. -/
theorem isKRooted_of_isKBroadcastable {n k : ℕ} {G : CommGraph n} (h : G.IsKBroadcastable k) :
    G.IsKRooted k :=
  let ⟨M, hM⟩ := h; ⟨M, hM.isRootSet⟩

/-- Right composition preserves `k`-broadcastability. -/
theorem IsKBroadcastable.comp_right {n k : ℕ} {G₁ G₂ : CommGraph n}
    (h : G₁.IsKBroadcastable k) : (G₁.comp G₂).IsKBroadcastable k := by
  rcases h with ⟨M, hcard, hcov⟩
  refine ⟨M, hcard, fun j ↦ ?_⟩
  rcases hcov j with ⟨i, hi, hij⟩
  exact ⟨i, hi, edge_comp_of_left hij⟩

/-- Left composition preserves `k`-broadcastability. -/
theorem IsKBroadcastable.comp_left {n k : ℕ} {G₁ G₂ : CommGraph n}
    (h : G₂.IsKBroadcastable k) : (G₁.comp G₂).IsKBroadcastable k := by
  rcases h with ⟨M, hcard, hcov⟩
  refine ⟨M, hcard, fun j ↦ ?_⟩
  rcases hcov j with ⟨i, hi, hij⟩
  exact ⟨i, hi, edge_comp_of_right hij⟩

/-- A broadcasting set is non-empty whenever `0 < n`. -/
theorem IsBroadcastSet.nonempty {n k : ℕ} (hn : 0 < n) {G : CommGraph n} {M : Finset (Fin n)}
    (h : G.IsBroadcastSet k M) : M.Nonempty := by
  obtain ⟨i, hi, _⟩ := h.2 ⟨0, hn⟩
  exact ⟨i, hi⟩

end CommGraph

/-! ### Oblivious Message Adversaries and Deterministic Algorithms -/

/-- An oblivious message adversary is a non-empty set of communication graphs. -/
structure ObliviousAdversary (n : ℕ) where
  /-- Allowed communication graphs in each round. -/
  graphs : Set (CommGraph n)
  /-- Non-emptiness of the adversary. -/
  nonempty : graphs.Nonempty

/-- An oblivious message adversary is `k`-rooted if all of its graphs are `k`-rooted. -/
@[expose] def ObliviousAdversary.IsKRooted {n : ℕ} (k : ℕ) (𝒩 : ObliviousAdversary n) : Prop :=
  ∀ G ∈ 𝒩.graphs, G.IsKRooted k

/-- Characterization of an adversary failing to be `k`-rooted. -/
theorem ObliviousAdversary.not_isKRooted_iff {n : ℕ} {k : ℕ} {𝒩 : ObliviousAdversary n} :
    ¬ 𝒩.IsKRooted k ↔ ∃ G ∈ 𝒩.graphs, ¬ G.IsKRooted k := by
  unfold ObliviousAdversary.IsKRooted
  push Not
  rfl

/-- An oblivious message adversary is `k`-broadcastable if all of its graphs are
`k`-broadcastable. -/
@[expose] def ObliviousAdversary.IsKBroadcastable {n : ℕ} (k : ℕ)
    (𝒩 : ObliviousAdversary n) : Prop :=
  ∀ G ∈ 𝒩.graphs, G.IsKBroadcastable k

/-- A deterministic synchronous round-based message-passing algorithm on `n` processes with
outputs in `ℝ^d`. -/
structure Algorithm (n d : ℕ) (State Msg : Type*) where
  /-- Initial local state of process `i` given its initial vector `x_i(0) ∈ ℝ^d`. -/
  init : Fin n → Vec d → State
  /-- Message broadcast by process `i` in a round from its previous local state. -/
  send : Fin n → State → Msg
  /-- Deterministic state transition from previous state and received sender-tagged messages. -/
  update : Fin n → State → (Fin n → Option Msg) → State
  /-- Output vector extracted from a local state. -/
  output : State → Vec d
  /-- The round-0 output equals the initial vector. -/
  output_init : ∀ (i : Fin n) (x : Vec d), output (init i x) = x

namespace Algorithm

/-- Message reception vector for process `i` under graph `G` and sent messages `msgs`. -/
noncomputable def deliver {n : ℕ} {Msg : Type*} (G : CommGraph n) (msgs : Fin n → Msg)
    (i : Fin n) : Fin n → Option Msg := by
  classical
  exact fun j ↦ if G.edge j i then some (msgs j) else none

/-- Delivered message from an incoming neighbor `j`. -/
theorem deliver_of_edge {n : ℕ} {Msg : Type*} {G : CommGraph n} {msgs : Fin n → Msg}
    {i j : Fin n} (h : G.edge j i) : deliver G msgs i j = some (msgs j) := by
  classical
  simp [deliver, h]

/-- No message delivered from a non-neighbor `j`. -/
theorem deliver_of_not_edge {n : ℕ} {Msg : Type*} {G : CommGraph n} {msgs : Fin n → Msg}
    {i j : Fin n} (h : ¬ G.edge j i) : deliver G msgs i j = none := by
  classical
  simp [deliver, h]

/-- Local states of all processes at round `t` under initial vectors `x₀` and communication
graph sequence `G` (where round `t + 1` uses `G t`). -/
noncomputable def execState {n d : ℕ} {State Msg : Type*} (A : Algorithm n d State Msg)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) : ℕ → Fin n → State
  | 0, i => A.init i (x₀ i)
  | t + 1, i =>
    A.update i (A.execState x₀ G t i)
      (deliver (G t) (fun j ↦ A.send j (A.execState x₀ G t j)) i)

/-- Output vector `x_i(t)` of process `i` at round `t`. -/
noncomputable def execOutput {n d : ℕ} {State Msg : Type*} (A : Algorithm n d State Msg)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) (t : ℕ) (i : Fin n) : Vec d :=
  A.output (A.execState x₀ G t i)

/-- At round `0`, `execOutput` equals the initial vector `x₀`. -/
@[simp] theorem execOutput_zero {n d : ℕ} {State Msg : Type*} (A : Algorithm n d State Msg)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) (i : Fin n) :
    A.execOutput x₀ G 0 i = x₀ i := by
  simp [execOutput, execState, A.output_init]

/-- Round-0 equation for `execState`. -/
@[simp] theorem execState_zero {n d : ℕ} {State Msg : Type*} (A : Algorithm n d State Msg)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) (i : Fin n) :
    A.execState x₀ G 0 i = A.init i (x₀ i) := by
  rfl

/-- Step equation for `execState`. -/
theorem execState_succ {n d : ℕ} {State Msg : Type*} (A : Algorithm n d State Msg)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) (t : ℕ) (i : Fin n) :
    A.execState x₀ G (t + 1) i =
      A.update i (A.execState x₀ G t i)
        (deliver (G t) (fun j ↦ A.send j (A.execState x₀ G t j)) i) := by
  rfl

/-- Extracting the output vector from `execState`. -/
theorem execOutput_eq_output {n d : ℕ} {State Msg : Type*} (A : Algorithm n d State Msg)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) (t : ℕ) (i : Fin n) :
    A.execOutput x₀ G t i = A.output (A.execState x₀ G t i) := by
  rfl

end Algorithm

/-! ### Section 3: Asymptotic Subspace Consensus -/

/-- Euclidean distance between two sets `A, B ⊆ ℝ^d`: `inf_{a ∈ A, b ∈ B} ‖a - b‖`. -/
noncomputable def setDist {d : ℕ} (A B : Set (Vec d)) : ℝ :=
  sInf (Set.image2 dist A B)

/-- `setDist {z} B` coincides with `Metric.infDist z B` for non-empty `B`. -/
theorem setDist_singleton_left {d : ℕ} (z : Vec d) {B : Set (Vec d)} (hB : B.Nonempty) :
    setDist {z} B = Metric.infDist z B := by
  have hImg : Set.image2 dist {z} B = Set.range (fun b : B ↦ dist z b.1) := by
    ext r
    simp [Set.image2]
  rw [setDist, hImg, Metric.infDist_eq_iInf]
  have : Nonempty B := hB.to_subtype
  rfl

/-- `setDist` is symmetric. -/
theorem setDist_comm {d : ℕ} (A B : Set (Vec d)) : setDist A B = setDist B A := by
  unfold setDist
  congr 1
  ext r
  simp only [Set.mem_image2]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, (dist_comm a b).symm⟩
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨a, ha, b, hb, (dist_comm b a).symm⟩

/-- `setDist A B` is non-negative. -/
theorem setDist_nonneg {d : ℕ} (A B : Set (Vec d)) : 0 ≤ setDist A B := by
  apply Real.sInf_nonneg
  rintro r ⟨a, _, b, _, rfl⟩
  exact dist_nonneg

/-- For non-empty `A, B`, `setDist A B ≤ dist a b` for all `a ∈ A, b ∈ B`. -/
theorem setDist_le_dist {d : ℕ} {A B : Set (Vec d)} {a b : Vec d} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ dist a b := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨x, _, y, _, rfl⟩
    exact dist_nonneg
  · exact ⟨a, ha, b, hb, rfl⟩

/-- Lower bound on `setDist A B` from a uniform lower bound on `dist a b`. -/
theorem le_setDist {d : ℕ} {A B : Set (Vec d)} (hA : A.Nonempty) (hB : B.Nonempty) {c : ℝ}
    (hc : ∀ a ∈ A, ∀ b ∈ B, c ≤ dist a b) : c ≤ setDist A B := by
  apply le_csInf
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    exact ⟨dist a b, a, ha, b, hb, rfl⟩
  · rintro r ⟨a, ha, b, hb, rfl⟩
    exact hc a ha b hb

/-- A sequence of vectors `x : ℕ → ℝ^d` converges onto a set `X ⊆ ℝ^d` if
`lim_{t → ∞} dist(x(t), X) = 0`. -/
@[expose] def ConvergesOnto {d : ℕ} (x : ℕ → Vec d) (X : Set (Vec d)) : Prop :=
  Filter.Tendsto (fun t ↦ Metric.infDist (x t) X) Filter.atTop (nhds 0)

/-- Tendsto characterization of `ConvergesOnto`. -/
theorem convergesOnto_iff_tendsto {d : ℕ} {x : ℕ → Vec d} {X : Set (Vec d)} :
    ConvergesOnto x X ↔ Filter.Tendsto (fun t ↦ Metric.infDist (x t) X) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- `ConvergesOnto` is preserved under precomposition with any function diverging to `atTop`. -/
theorem ConvergesOnto.comp_tendsto {d : ℕ} {x : ℕ → Vec d} {X : Set (Vec d)} {f : ℕ → ℕ}
    (hx : ConvergesOnto x X) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ConvergesOnto (fun t ↦ x (f t)) X :=
  hx.comp hf

/-- An affine subspace `E ⊆ ℝ^d` has dimension `s` if it is non-empty and its direction
submodule has `Module.finrank ℝ E.direction = s`. -/
@[expose] def IsAffineSubspaceDim {d : ℕ} (s : ℕ) (E : AffineSubspace ℝ (Vec d)) : Prop :=
  (E : Set (Vec d)).Nonempty ∧ Module.finrank ℝ E.direction = s

/-- Subspace Agreement for outputs `x : ℕ → Fin n → ℝ^d`: there exists an `s`-dimensional
affine subspace `E ⊆ ℝ^d` onto which all `x_i(t)` converge. -/
@[expose] def SubspaceAgreement {n d : ℕ} (s : ℕ) (x : ℕ → Fin n → Vec d) : Prop :=
  ∃ E : AffineSubspace ℝ (Vec d), IsAffineSubspaceDim s E ∧
    ∀ i : Fin n, ConvergesOnto (fun t ↦ x t i) (E : Set (Vec d))

/-- Validity for outputs `x : ℕ → Fin n → ℝ^d`: every process output converges onto the
convex hull of the initial vectors `{x_i(0) | i ∈ [n]}`. -/
@[expose] def Validity {n d : ℕ} (x : ℕ → Fin n → Vec d) : Prop :=
  ∀ i : Fin n, ConvergesOnto (fun t ↦ x t i) (convexHull ℝ (Set.range (x 0)))

/-- An algorithm `A` solves `d`-to-`s`-dimensional asymptotic subspace consensus in an
oblivious message adversary `𝒩` if every execution with graphs in `𝒩` satisfies
Subspace Agreement and Validity. -/
@[expose] def SolvesSubspaceConsensus {n d : ℕ} {State Msg : Type*} (s : ℕ)
    (𝒩 : ObliviousAdversary n) (A : Algorithm n d State Msg) : Prop :=
  ∀ (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n),
    (∀ t, G t ∈ 𝒩.graphs) →
      SubspaceAgreement s (A.execOutput x₀ G) ∧ Validity (A.execOutput x₀ G)

/-! ### Section 4: Averaging Algorithms and Executions -/

/-- A deterministic averaging algorithm (Algorithm 1): each process keeps only its current
vector in `ℝ^d` and updates it to a weighted average of received vectors. -/
structure AveragingAlgorithm (n d : ℕ) where
  /-- Weight `weight i recv j` assigned by process `i` to sender `j` given received messages. -/
  weight : Fin n → (Fin n → Option (Vec d)) → Fin n → ℝ
  /-- Weights are non-negative. -/
  weight_nonneg : ∀ i recv j, 0 ≤ weight i recv j
  /-- Weights assigned to messages not received are zero. -/
  weight_eq_zero_of_none : ∀ i recv j, recv j = none → weight i recv j = 0
  /-- Whenever process `i` receives at least its own message, its weights sum to `1`. -/
  weight_sum_eq_one : ∀ i recv, (recv i).isSome → ∑ j : Fin n, weight i recv j = 1

namespace AveragingAlgorithm

/-- Convert an averaging algorithm into a general deterministic synchronous algorithm. -/
@[expose] def toAlgorithm {n d : ℕ} (A : AveragingAlgorithm n d) :
    Algorithm n d (Vec d) (Vec d) where
  init _ x := x
  send _ x := x
  update i _ recv := ∑ j : Fin n, A.weight i recv j • (recv j).getD 0
  output x := x
  output_init _ _ := rfl

/-- An averaging algorithm is `α`-safe if `α > 0` and every received message receives weight
at least `α`. -/
@[expose] def IsAlphaSafe {n d : ℕ} (A : AveragingAlgorithm n d) (α : ℝ) : Prop :=
  0 < α ∧ ∀ i recv j, (recv j).isSome → α ≤ A.weight i recv j

end AveragingAlgorithm

private def recvFinset {n d : ℕ} (recv : Fin n → Option (Vec d)) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ (recv u).isSome = true

/-- The equal neighbor averaging algorithm assigns weight `1 / |In_i|` to every received
vector and `0` otherwise. -/
noncomputable def equalNeighborAlgorithm (n d : ℕ) : AveragingAlgorithm n d where
  weight _ recv j :=
    if (recv j).isSome then (1 : ℝ) / ((recvFinset recv).card : ℝ) else 0
  weight_nonneg _ recv j := by
    split_ifs
    · positivity
    · exact le_rfl
  weight_eq_zero_of_none _ recv j hnone := by
    simp [hnone]
  weight_sum_eq_one i recv hi := by
    have hSpos : (0 : ℝ) < ((recvFinset recv).card : ℝ) := by
      exact Nat.cast_pos.mpr
        (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    calc
      ∑ j : Fin n, (if (recv j).isSome then (1 : ℝ) / ((recvFinset recv).card : ℝ) else 0)
          = ∑ _j ∈ recvFinset recv, ((1 : ℝ) / ((recvFinset recv).card : ℝ)) := by
            rw [recvFinset, Finset.sum_filter]
      _ = ((recvFinset recv).card : ℝ) * (1 / ((recvFinset recv).card : ℝ)) := by
            simp
      _ = 1 := by
            field_simp [hSpos.ne']

/-- The equal neighbor averaging algorithm on `n ≥ 1` processes is `(1 / n)`-safe. -/
theorem equalNeighborAlgorithm_isAlphaSafe {n d : ℕ} (hn : 0 < n) :
    (equalNeighborAlgorithm n d).IsAlphaSafe (1 / (n : ℝ)) := by
  refine ⟨by positivity, fun i recv j hj ↦ ?_⟩
  simp only [equalNeighborAlgorithm, hj, ↓reduceIte]
  have hSpos : (0 : ℝ) < ((recvFinset recv).card : ℝ) := by
    exact Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
  have hSle : ((recvFinset recv).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  exact one_div_le_one_div_of_le hSpos hSle

/-- An execution of an averaging algorithm, recording initial vectors `x₀`, communication
graphs `G`, and round-by-round stochastic weights `w` compatible with `G`. -/
structure AveragingExec (n d : ℕ) where
  /-- Initial vectors `x_i(0) ∈ ℝ^d`. -/
  init : Fin n → Vec d
  /-- Communication graph `G t` used in round `t + 1` (so round `t ≥ 1` uses `G (t - 1)`). -/
  graph : ℕ → CommGraph n
  /-- Weight `weight t i j` used in round `t + 1` by process `i` for process `j`. -/
  weight : ℕ → Fin n → Fin n → ℝ
  /-- Non-negativity of weights. -/
  weight_nonneg : ∀ t i j, 0 ≤ weight t i j
  /-- Missing edges receive weight zero. -/
  weight_eq_zero : ∀ t i j, ¬ (graph t).edge j i → weight t i j = 0
  /-- Row sums equal `1`. -/
  weight_sum_one : ∀ t i, ∑ j : Fin n, weight t i j = 1

namespace AveragingExec

/-- Process values `x_i(t)` in round `t` of an averaging execution. -/
@[expose] def val {n d : ℕ} (E : AveragingExec n d) : ℕ → Fin n → Vec d
  | 0, i => E.init i
  | t + 1, i => ∑ j : Fin n, E.weight t i j • E.val t j

/-- Set `X(t) = {x_i(t) | i ∈ [n]}` of process values at round `t`. -/
@[expose] def valSet {n d : ℕ} (E : AveragingExec n d) (t : ℕ) : Set (Vec d) :=
  Set.range (E.val t)

/-- Polyhedron `P(t) = convexHull ℝ (X(t))` of process values at round `t`. -/
@[expose] def poly {n d : ℕ} (E : AveragingExec n d) (t : ℕ) : Set (Vec d) :=
  convexHull ℝ (E.valSet t)

/-- Subset values `X_A(t) = {x_i(t) | i ∈ A}`. -/
@[expose] def subsetValSet {n d : ℕ} (E : AveragingExec n d) (A : Finset (Fin n)) (t : ℕ) :
    Set (Vec d) :=
  (E.val t) '' (A : Set (Fin n))

/-- Subset polyhedron `P_A(t) = convexHull ℝ (X_A(t))`. -/
@[expose] def subsetPoly {n d : ℕ} (E : AveragingExec n d) (A : Finset (Fin n)) (t : ℕ) :
    Set (Vec d) :=
  convexHull ℝ (E.subsetValSet A t)

/-- Round-0 value of an averaging execution equals `E.init`. -/
@[simp] theorem val_zero {n d : ℕ} (E : AveragingExec n d) (i : Fin n) :
    E.val 0 i = E.init i := by
  rfl

/-- Update equation for an averaging execution at round `t + 1`. -/
theorem val_succ {n d : ℕ} (E : AveragingExec n d) (t : ℕ) (i : Fin n) :
    E.val (t + 1) i = ∑ j : Fin n, E.weight t i j • E.val t j := by
  rfl

/-- Value set `X(t)` equals the range of `E.val t`. -/
theorem valSet_eq_range {n d : ℕ} (E : AveragingExec n d) (t : ℕ) :
    E.valSet t = Set.range (E.val t) := by
  rfl

/-- Polyhedron `P(t)` equals the convex hull of `X(t)`. -/
theorem poly_eq_convexHull_valSet {n d : ℕ} (E : AveragingExec n d) (t : ℕ) :
    E.poly t = convexHull ℝ (E.valSet t) := by
  rfl

/-- Initial polyhedron `P(0)` equals the convex hull of `Set.range E.init`. -/
theorem poly_zero_eq_convexHull_range_init {n d : ℕ} (E : AveragingExec n d) :
    E.poly 0 = convexHull ℝ (Set.range E.init) := by
  simp only [poly, valSet, val]

/-- Subset value set of the empty finset is empty. -/
@[simp] theorem subsetValSet_empty {n d : ℕ} (E : AveragingExec n d) (t : ℕ) :
    E.subsetValSet ∅ t = ∅ := by
  simp [subsetValSet]

/-- Subset polyhedron `P_A(t)` equals the convex hull of `X_A(t)`. -/
theorem subsetPoly_eq_convexHull {n d : ℕ} (E : AveragingExec n d) (A : Finset (Fin n)) (t : ℕ) :
    E.subsetPoly A t = convexHull ℝ (E.subsetValSet A t) := by
  rfl

/-- Every averaging algorithm on `(x₀, G)` induces a canonical `AveragingExec`. -/
noncomputable def ofAlgorithm {n d : ℕ} (A : AveragingAlgorithm n d)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) : AveragingExec n d where
  init := x₀
  graph := G
  weight t i :=
    A.weight i (Algorithm.deliver (G t) (fun j ↦ A.toAlgorithm.execOutput x₀ G t j) i)
  weight_nonneg t i j := A.weight_nonneg _ _ _
  weight_eq_zero t i j hnot :=
    A.weight_eq_zero_of_none _ _ _ (Algorithm.deliver_of_not_edge hnot)
  weight_sum_one t i := by
    apply A.weight_sum_eq_one
    rw [Algorithm.deliver_of_edge ((G t).refl i)]
    rfl

/-- The graph sequence of `AveragingExec.ofAlgorithm` is `G`. -/
@[simp] theorem ofAlgorithm_graph {n d : ℕ} (A : AveragingAlgorithm n d)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) :
    (ofAlgorithm A x₀ G).graph = G := by
  rfl

/-- The initial configuration of `AveragingExec.ofAlgorithm` is `x₀`. -/
@[simp] theorem ofAlgorithm_init {n d : ℕ} (A : AveragingAlgorithm n d)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) :
    (ofAlgorithm A x₀ G).init = x₀ := by
  rfl

/-- The values of `AveragingExec.ofAlgorithm` coincide with `A.toAlgorithm.execOutput`. -/
theorem val_ofAlgorithm {n d : ℕ} (A : AveragingAlgorithm n d)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) (t : ℕ) (i : Fin n) :
    (ofAlgorithm A x₀ G).val t i = A.toAlgorithm.execOutput x₀ G t i := by
  induction t generalizing i with
  | zero => simp [ofAlgorithm]
  | succ t ih =>
    rw [val]
    have hstep : A.toAlgorithm.execOutput x₀ G (t + 1) i =
        ∑ j : Fin n,
          A.weight i (Algorithm.deliver (G t) (fun u ↦ A.toAlgorithm.execOutput x₀ G t u) i) j •
          (Algorithm.deliver (G t) (fun u ↦ A.toAlgorithm.execOutput x₀ G t u) i j).getD 0 := rfl
    rw [hstep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change A.weight i (Algorithm.deliver (G t) (fun u ↦ A.toAlgorithm.execOutput x₀ G t u) i) j •
        (ofAlgorithm A x₀ G).val t j = _
    by_cases h : (G t).edge j i
    · rw [Algorithm.deliver_of_edge h, Option.getD_some, ih j]
    · have hw : A.weight i
          (Algorithm.deliver (G t) (fun u ↦ A.toAlgorithm.execOutput x₀ G t u) i) j = 0 :=
        A.weight_eq_zero_of_none _ _ _ (Algorithm.deliver_of_not_edge h)
      rw [hw, zero_smul, zero_smul]

/-- Definition 3 (Minimum broadcasting weight, `main.tex:539-543`): for a choice `M : ℕ → Finset`
of `k`-broadcasting sets of `G t`, every update step puts total weight at least `α` on `M t`. -/
@[expose] def HasMinBroadcastWeight {n d : ℕ} (E : AveragingExec n d) (k : ℕ)
    (M : ℕ → Finset (Fin n)) (α : ℝ) : Prop :=
  0 < α ∧
  (∀ t, (E.graph t).IsBroadcastSet k (M t)) ∧
  (∀ t i, α ≤ ∑ j ∈ M t, E.weight t i j)

/-- An averaging execution is `α`-safe if every existing edge receives weight at least `α > 0`. -/
@[expose] def IsAlphaSafe {n d : ℕ} (E : AveragingExec n d) (α : ℝ) : Prop :=
  0 < α ∧ ∀ t i j, (E.graph t).edge j i → α ≤ E.weight t i j

/-- `ofAlgorithm` inherits `α`-safety from `A`. -/
theorem isAlphaSafe_ofAlgorithm {n d : ℕ} {A : AveragingAlgorithm n d} {α : ℝ}
    (hA : A.IsAlphaSafe α) (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) :
    (ofAlgorithm A x₀ G).IsAlphaSafe α := by
  refine ⟨hA.1, fun t i j hji ↦ ?_⟩
  have hji' : (G t).edge j i := hji
  apply hA.2
  rw [Algorithm.deliver_of_edge hji']
  rfl

/-- Executed in a `k`-broadcastable sequence of graphs, an `α`-safe averaging execution has
minimum broadcasting weight `α` (`main.tex:545`). -/
theorem hasMinBroadcastWeight_of_isAlphaSafe {n d k : ℕ} {E : AveragingExec n d} {α : ℝ}
    (hα : E.IsAlphaSafe α) {M : ℕ → Finset (Fin n)}
    (hM : ∀ t, (E.graph t).IsBroadcastSet k (M t)) :
    E.HasMinBroadcastWeight k M α := by
  refine ⟨hα.1, hM, fun t i ↦ ?_⟩
  obtain ⟨j₀, hj₀, hji⟩ := (hM t).2 i
  calc
    α ≤ E.weight t i j₀ := hα.2 t i j₀ hji
    _ ≤ ∑ j ∈ M t, E.weight t i j :=
      Finset.single_le_sum (fun j _ ↦ E.weight_nonneg t i j) hj₀

/-- Minimum broadcasting weight `α` is automatically at most `1` whenever `0 < n`. -/
theorem HasMinBroadcastWeight.le_one {n d k : ℕ} (hn : 0 < n) {E : AveragingExec n d}
    {M : ℕ → Finset (Fin n)} {α : ℝ} (h : E.HasMinBroadcastWeight k M α) : α ≤ 1 := by
  calc
    α ≤ ∑ j ∈ M 0, E.weight 0 ⟨0, hn⟩ j := h.2.2 0 ⟨0, hn⟩
    _ ≤ ∑ j : Fin n, E.weight 0 ⟨0, hn⟩ j :=
      Finset.sum_le_univ_sum_of_nonneg (fun j ↦ E.weight_nonneg 0 ⟨0, hn⟩ j)
    _ = 1 := E.weight_sum_one 0 ⟨0, hn⟩

/-- Every round value `x_i(t)` lies in `X(t)`. -/
theorem val_mem_valSet {n d : ℕ} (E : AveragingExec n d) (t : ℕ) (i : Fin n) :
    E.val t i ∈ E.valSet t :=
  ⟨i, rfl⟩

/-- Every round value `x_i(t)` lies in `P(t)`. -/
theorem val_mem_poly {n d : ℕ} (E : AveragingExec n d) (t : ℕ) (i : Fin n) :
    E.val t i ∈ E.poly t :=
  subset_convexHull ℝ (E.valSet t) (E.val_mem_valSet t i)

/-- Every value `x_i(t+1)` belongs to the previous polyhedron `P(t)`. -/
theorem val_succ_mem_poly {n d : ℕ} (E : AveragingExec n d) (t : ℕ) (i : Fin n) :
    E.val (t + 1) i ∈ E.poly t := by
  rw [val]
  have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (s := E.valSet t) Finset.univ
    (w := E.weight t i) (z := E.val t)
    (fun j _ ↦ E.weight_nonneg t i j)
    (by rw [E.weight_sum_one t i]; norm_num)
    (fun j _ ↦ E.val_mem_valSet t j)
  simpa [poly, Finset.centerMass, E.weight_sum_one t i] using hcm

/-- One-step inclusion `P(t + 1) ⊆ P(t)`. -/
theorem poly_succ_subset {n d : ℕ} (E : AveragingExec n d) (t : ℕ) :
    E.poly (t + 1) ⊆ E.poly t := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨i, rfl⟩
  exact E.val_succ_mem_poly t i

/-- Monotonicity of polyhedra: `P(t₂) ⊆ P(t₁)` whenever `t₁ ≤ t₂`. -/
theorem poly_antitone {n d : ℕ} (E : AveragingExec n d) : Antitone E.poly :=
  antitone_nat_of_succ_le E.poly_succ_subset

/-- Every round value `x_i(t)` stays inside the initial convex hull `P(0)`. -/
theorem val_mem_poly_zero {n d : ℕ} (E : AveragingExec n d) (t : ℕ) (i : Fin n) :
    E.val t i ∈ E.poly 0 :=
  E.poly_antitone (Nat.zero_le t) (E.val_mem_poly t i)

/-- Every averaging execution satisfies Validity. -/
theorem validity {n d : ℕ} (E : AveragingExec n d) : Validity E.val := by
  intro i
  unfold ConvergesOnto
  have hzero : (fun t ↦ Metric.infDist (E.val t i) (convexHull ℝ (Set.range (E.val 0)))) =
      fun _ ↦ 0 := by
    funext t
    exact Metric.infDist_zero_of_mem (E.val_mem_poly_zero t i)
  rw [hzero]
  exact tendsto_const_nhds

/-- `P(t)` is compact. -/
theorem poly_isCompact {n d : ℕ} (E : AveragingExec n d) (t : ℕ) : IsCompact (E.poly t) :=
  (Set.finite_range (E.val t)).isCompact_convexHull (𝕜 := ℝ)

/-- `P(t)` is convex. -/
theorem poly_convex {n d : ℕ} (E : AveragingExec n d) (t : ℕ) : Convex ℝ (E.poly t) :=
  convex_convexHull ℝ _

/-- `P(t)` is non-empty when `0 < n`. -/
theorem poly_nonempty {n d : ℕ} (hn : 0 < n) (E : AveragingExec n d) (t : ℕ) :
    (E.poly t).Nonempty :=
  ⟨E.val t ⟨0, hn⟩, E.val_mem_poly t ⟨0, hn⟩⟩

/-- `X(t)` is non-empty when `0 < n`. -/
theorem valSet_nonempty {n d : ℕ} (hn : 0 < n) (E : AveragingExec n d) (t : ℕ) :
    (E.valSet t).Nonempty :=
  ⟨E.val t ⟨0, hn⟩, E.val_mem_valSet t ⟨0, hn⟩⟩

/-- `P_A(t) ⊆ P(t)` for any subset `A`. -/
theorem subsetPoly_subset_poly {n d : ℕ} (E : AveragingExec n d) (A : Finset (Fin n)) (t : ℕ) :
    E.subsetPoly A t ⊆ E.poly t := by
  apply convexHull_mono
  rintro _ ⟨i, _, rfl⟩
  exact E.val_mem_valSet t i

/-- `P_A(t)` is non-empty whenever `A` is non-empty. -/
theorem subsetPoly_nonempty {n d : ℕ} (E : AveragingExec n d) {A : Finset (Fin n)}
    (hA : A.Nonempty) (t : ℕ) : (E.subsetPoly A t).Nonempty := by
  obtain ⟨i, hi⟩ := hA
  exact ⟨E.val t i, subset_convexHull ℝ _ ⟨i, hi, rfl⟩⟩

/-! ### Block Products of Averaging Executions and Relayed Averaging -/

/-- Matrix product of stochastic weight matrices over rounds `start, ..., start + len - 1`,
representing the linear map from `x(start)` to `x(start + len)`. -/
def blockWeight {n d : ℕ} (E : AveragingExec n d) (start : ℕ) : ℕ → Fin n → Fin n → ℝ
  | 0, i, j => if i = j then 1 else 0
  | len + 1, i, j =>
    ∑ u : Fin n, E.weight (start + len) i u * E.blockWeight start len u j

/-- Non-negativity of `blockWeight`. -/
theorem blockWeight_nonneg {n d : ℕ} (E : AveragingExec n d) (start len : ℕ) (i j : Fin n) :
    0 ≤ E.blockWeight start len i j := by
  induction len generalizing i with
  | zero =>
    simp only [blockWeight]
    split_ifs <;> norm_num
  | succ m ih =>
    simp only [blockWeight]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (E.weight_nonneg _ _ _) (ih u)

/-- Row sums of `blockWeight` equal `1`. -/
theorem blockWeight_sum_one {n d : ℕ} (E : AveragingExec n d) (start len : ℕ) (i : Fin n) :
    ∑ j : Fin n, E.blockWeight start len i j = 1 := by
  induction len generalizing i with
  | zero => simp [blockWeight]
  | succ m ih =>
    simp only [blockWeight]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact E.weight_sum_one _ i

/-- `blockWeight` expresses `E.val (start + len)` in terms of `E.val start`. -/
theorem val_add_eq_blockWeight {n d : ℕ} (E : AveragingExec n d) (start len : ℕ) (i : Fin n) :
    E.val (start + len) i = ∑ j : Fin n, E.blockWeight start len i j • E.val start j := by
  induction len generalizing i with
  | zero => simp [blockWeight]
  | succ m ih =>
    rw [← Nat.add_assoc, val]
    simp_rw [ih, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockWeight, Finset.sum_smul]

/-- `blockWeight` vanishes off the product graph `rangeProd E.graph start len`. -/
theorem blockWeight_eq_zero_of_not_edge {n d : ℕ} (E : AveragingExec n d) (start len : ℕ)
    (i j : Fin n) (hnot : ¬ (CommGraph.rangeProd E.graph start len).edge j i) :
    E.blockWeight start len i j = 0 := by
  induction len generalizing i with
  | zero =>
    simp only [CommGraph.rangeProd, CommGraph.id] at hnot
    simp only [blockWeight]
    split_ifs with h
    · exact absurd h.symm hnot
    · rfl
  | succ m ih =>
    rw [CommGraph.rangeProd_succ_right] at hnot
    simp only [blockWeight]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : (E.graph (start + m)).edge u i
    · have hprev : ¬ (CommGraph.rangeProd E.graph start m).edge j u := fun hju ↦
        hnot ⟨u, hju, hu⟩
      rw [ih u hprev, mul_zero]
    · rw [E.weight_eq_zero _ _ _ hu, zero_mul]

/-- Lower bound on `blockWeight` for `α`-safe executions along edges of the product graph. -/
theorem alpha_pow_le_blockWeight {n d : ℕ} {E : AveragingExec n d} {α : ℝ}
    (hα : E.IsAlphaSafe α) (start len : ℕ) (i j : Fin n)
    (hedge : (CommGraph.rangeProd E.graph start len).edge j i) :
    α ^ len ≤ E.blockWeight start len i j := by
  induction len generalizing i with
  | zero =>
    simp only [CommGraph.rangeProd, CommGraph.id] at hedge
    simp [blockWeight, hedge]
  | succ m ih =>
    rw [CommGraph.rangeProd_succ_right] at hedge
    rcases hedge with ⟨u, hju, hui⟩
    simp only [blockWeight]
    calc
      α ^ (m + 1) = α * α ^ m := by rw [pow_succ']
      _ ≤ E.weight (start + m) i u * E.blockWeight start m u j := by
        exact mul_le_mul (hα.2 _ _ _ hui) (ih u hju) (pow_nonneg hα.1.le m)
          (E.weight_nonneg _ _ _)
      _ ≤ ∑ v : Fin n, E.weight (start + m) i v * E.blockWeight start m v j := by
        exact Finset.single_le_sum
          (f := fun v : Fin n ↦ E.weight (start + m) i v * E.blockWeight start m v j)
          (fun v _ ↦ mul_nonneg (E.weight_nonneg _ _ _) (E.blockWeight_nonneg _ _ _ _))
          (Finset.mem_univ u)

/-- Grouping an averaging execution into consecutive blocks of length `B` produces an
averaging execution on the block product graphs. -/
def blockExec {n d : ℕ} (E : AveragingExec n d) (B : ℕ) : AveragingExec n d where
  init := E.init
  graph m := CommGraph.rangeProd E.graph (m * B) B
  weight m := E.blockWeight (m * B) B
  weight_nonneg m := E.blockWeight_nonneg (m * B) B
  weight_eq_zero m := E.blockWeight_eq_zero_of_not_edge (m * B) B
  weight_sum_one m := E.blockWeight_sum_one (m * B) B

/-- Round-`m` graph of `blockExec E B` is the `B`-round block product
`rangeProd E.graph (m * B) B`. -/
@[simp] theorem blockExec_graph {n d : ℕ} (E : AveragingExec n d) (B m : ℕ) :
    (E.blockExec B).graph m = CommGraph.rangeProd E.graph (m * B) B := by
  rfl

/-- Round `m` of `blockExec E B` equals round `m * B` of `E`. -/
theorem blockExec_val {n d : ℕ} (E : AveragingExec n d) (B m : ℕ) (i : Fin n) :
    (E.blockExec B).val m i = E.val (m * B) i := by
  induction m generalizing i with
  | zero => simp [blockExec]
  | succ m ih =>
    rw [Nat.succ_mul, val_add_eq_blockWeight E (m * B) B i]
    change ∑ j : Fin n, E.blockWeight (m * B) B i j • (E.blockExec B).val m j = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j]

/-- Round-`m` polyhedron of `blockExec E B` equals round-`(m * B)` polyhedron of `E`. -/
theorem blockExec_poly {n d : ℕ} (E : AveragingExec n d) (B m : ℕ) :
    (E.blockExec B).poly m = E.poly (m * B) := by
  simp only [poly, valSet]
  congr 1
  ext x
  simp only [Set.mem_range, blockExec_val]

/-- `blockExec E B` of an `α`-safe execution is `α^B`-safe. -/
theorem blockExec_isAlphaSafe {n d : ℕ} {E : AveragingExec n d} {α : ℝ}
    (hα : E.IsAlphaSafe α) (B : ℕ) : (E.blockExec B).IsAlphaSafe (α ^ B) :=
  ⟨pow_pos hα.1 B, fun m i j h ↦ E.alpha_pow_le_blockWeight hα (m * B) B i j h⟩

/-- Relayed averaging state (`main.tex:403-404, 1096, 1385`): keeps current output vector,
round counter, and relayed buffer from the start of the current macro-round. -/
structure RelayState (n d : ℕ) where
  /-- Current process output vector. -/
  out : Vec d
  /-- Total communication rounds elapsed. -/
  round : ℕ
  /-- Relayed vectors from the start of the current macro-round (`some v` if received). -/
  buf : Fin n → Option (Vec d)

private def mergeBuf {n d : ℕ} (recv : Fin n → Option (Fin n → Option (Vec d))) :
    Fin n → Option (Vec d) :=
  fun j ↦
    match (List.finRange n).find? (fun u : Fin n ↦ ((recv u).bind (fun b ↦ b j)).isSome) with
    | some u => (recv u).bind (fun b ↦ b j)
    | none => none

private theorem mergeBuf_of_deliver {n d : ℕ} (G₁ G₂ : CommGraph n) (v : Fin n → Vec d)
    (i : Fin n) :
    mergeBuf (Algorithm.deliver G₂ (fun u ↦ Algorithm.deliver G₁ v u) i) =
      Algorithm.deliver (G₁.comp G₂) v i := by
  funext j
  unfold mergeBuf
  set p : Fin n → Bool := fun u ↦
    ((Algorithm.deliver G₂ (fun u' ↦ Algorithm.deliver G₁ v u') i u).bind (fun b ↦ b j)).isSome
  have hp_true : ∀ u, p u = true ↔ G₁.edge j u ∧ G₂.edge u i := by
    intro u
    simp only [p]
    by_cases hui : G₂.edge u i
    · rw [Algorithm.deliver_of_edge hui, Option.bind_some]
      by_cases hju : G₁.edge j u
      · rw [Algorithm.deliver_of_edge hju]; simp [hju, hui]
      · rw [Algorithm.deliver_of_not_edge hju]; simp [hju]
    · rw [Algorithm.deliver_of_not_edge hui]; simp [hui]
  by_cases hji : (G₁.comp G₂).edge j i
  · rw [Algorithm.deliver_of_edge hji]
    rcases hji with ⟨u₀, hju₀, hu₀i⟩
    cases hfind : (List.finRange n).find? p with
    | none =>
      exfalso
      have hne := List.find?_eq_none.mp hfind u₀ (List.mem_finRange u₀)
      exact hne ((hp_true u₀).mpr ⟨hju₀, hu₀i⟩)
    | some u =>
      have hpu : p u = true := List.find?_some hfind
      obtain ⟨hju, hui⟩ := (hp_true u).mp hpu
      dsimp only
      rw [Algorithm.deliver_of_edge hui, Option.bind_some, Algorithm.deliver_of_edge hju]
  · rw [Algorithm.deliver_of_not_edge hji]
    have hnone : (List.finRange n).find? p = none := by
      rw [List.find?_eq_none]
      intro u _ hpu
      obtain ⟨hju, hui⟩ := (hp_true u).mp hpu
      exact hji ⟨u, hju, hui⟩
    rw [hnone]

/-- Deterministic synchronous algorithm implementing `R`-round message relaying followed by
one averaging update by `A` at the end of every `R`-round block (`R ≥ 1`). -/
def relayAlgorithm {n d : ℕ} (R : ℕ) (A : AveragingAlgorithm n d) :
    Algorithm n d (RelayState n d) (Fin n → Option (Vec d)) where
  init i x :=
    { out := x
      round := 0
      buf := fun j ↦ if j = i then some x else none }
  send _ st := st.buf
  update i st recv :=
    let merged := mergeBuf recv
    if (st.round + 1) % R = 0 then
      let newOut : Vec d := ∑ j : Fin n, A.weight i merged j • (merged j).getD 0
      { out := newOut
        round := st.round + 1
        buf := fun j ↦ if j = i then some newOut else none }
    else
      { out := st.out
        round := st.round + 1
        buf := merged }
  output st := st.out
  output_init _ _ := rfl

private theorem relayAlgorithm_update_round {n d : ℕ} (R : ℕ) (A : AveragingAlgorithm n d)
    (i : Fin n) (st : RelayState n d) (recv : Fin n → Option (Fin n → Option (Vec d))) :
    ((relayAlgorithm R A).update i st recv).round = st.round + 1 := by
  unfold relayAlgorithm
  dsimp only
  split_ifs <;> rfl

private theorem relayAlgorithm_update_of_mod_ne {n d : ℕ} (R : ℕ) (A : AveragingAlgorithm n d)
    (i : Fin n) (st : RelayState n d) (recv : Fin n → Option (Fin n → Option (Vec d)))
    (hmod : (st.round + 1) % R ≠ 0) :
    ((relayAlgorithm R A).update i st recv).out = st.out ∧
    ((relayAlgorithm R A).update i st recv).buf = mergeBuf recv := by
  unfold relayAlgorithm
  dsimp only
  simp only [hmod, ↓reduceIte, and_self]

private theorem relayAlgorithm_update_of_mod_eq {n d : ℕ} (R : ℕ) (A : AveragingAlgorithm n d)
    (i : Fin n) (st : RelayState n d) (recv : Fin n → Option (Fin n → Option (Vec d)))
    (hmod : (st.round + 1) % R = 0) :
    ((relayAlgorithm R A).update i st recv).out =
      ∑ j : Fin n, A.weight i (mergeBuf recv) j • (mergeBuf recv j).getD 0 ∧
    ((relayAlgorithm R A).update i st recv).buf =
      fun j ↦ if j = i then some ((relayAlgorithm R A).update i st recv).out else none := by
  unfold relayAlgorithm
  dsimp only
  simp only [hmod, ↓reduceIte, and_self]

/-- Helper: `round` field in `relayAlgorithm` equals the elapsed round number `t`. -/
theorem relayAlgorithm_round {n d : ℕ} (R : ℕ) (A : AveragingAlgorithm n d)
    (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) (t : ℕ) (i : Fin n) :
    ((relayAlgorithm R A).execState x₀ G t i).round = t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [Algorithm.execState_succ, relayAlgorithm_update_round, ih i]

private theorem deliver_id_eq {n d : ℕ} (v : Fin n → Vec d) (i : Fin n) :
    Algorithm.deliver (CommGraph.id n) v i = fun j ↦ if j = i then some (v i) else none := by
  funext j
  by_cases hji : j = i
  · subst hji
    rw [Algorithm.deliver_of_edge rfl]
    simp
  · rw [Algorithm.deliver_of_not_edge hji]
    simp [hji]

/-- Macro-round execution of `relayAlgorithm R A` corresponds to running `A` directly on
the `R`-round product graphs `Gblk m = rangeProd G (m * R) R`. -/
theorem relayAlgorithm_execState_macro {n d : ℕ} {R : ℕ} (hR : 0 < R)
    (A : AveragingAlgorithm n d) (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n) :
    let Gblk : ℕ → CommGraph n := fun m ↦ CommGraph.rangeProd G (m * R) R
    ∀ m : ℕ, ∀ r : ℕ, r < R → ∀ i : Fin n,
      let st := (relayAlgorithm R A).execState x₀ G (m * R + r) i
      st.out = A.toAlgorithm.execOutput x₀ Gblk m i ∧
      st.buf = Algorithm.deliver (CommGraph.rangeProd G (m * R) r)
        (fun j ↦ A.toAlgorithm.execOutput x₀ Gblk m j) i := by
  intro Gblk m
  have hstep_inner : ∀ (m : ℕ),
      (∀ i : Fin n,
        let st := (relayAlgorithm R A).execState x₀ G (m * R) i
        st.out = A.toAlgorithm.execOutput x₀ Gblk m i ∧
        st.buf = Algorithm.deliver (CommGraph.id n)
          (fun j ↦ A.toAlgorithm.execOutput x₀ Gblk m j) i) →
      ∀ r : ℕ, r < R → ∀ i : Fin n,
        let st := (relayAlgorithm R A).execState x₀ G (m * R + r) i
        st.out = A.toAlgorithm.execOutput x₀ Gblk m i ∧
        st.buf = Algorithm.deliver (CommGraph.rangeProd G (m * R) r)
          (fun j ↦ A.toAlgorithm.execOutput x₀ Gblk m j) i := by
    intro m₀ hbase r hr
    induction r with
    | zero =>
      intro i
      simpa [Nat.add_zero] using hbase i
    | succ r ihr =>
      intro i
      have hprev := ihr (Nat.lt_of_succ_lt hr)
      have hround := relayAlgorithm_round R A x₀ G (m₀ * R + r) i
      have hmod : (((relayAlgorithm R A).execState x₀ G (m₀ * R + r) i).round + 1) % R ≠ 0 := by
        rw [hround]
        have h1 : m₀ * R + r + 1 = m₀ * R + (r + 1) := by omega
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
        omega
      have hsucc : m₀ * R + (r + 1) = (m₀ * R + r) + 1 := by omega
      rw [hsucc, Algorithm.execState_succ]
      set recv := Algorithm.deliver (G (m₀ * R + r))
        (fun u ↦ (relayAlgorithm R A).send u
          ((relayAlgorithm R A).execState x₀ G (m₀ * R + r) u)) i
      obtain ⟨hout, hbuf⟩ := relayAlgorithm_update_of_mod_ne R A i
        ((relayAlgorithm R A).execState x₀ G (m₀ * R + r) i) recv hmod
      have hsend : (fun u ↦ (relayAlgorithm R A).send u
          ((relayAlgorithm R A).execState x₀ G (m₀ * R + r) u)) =
          (fun u ↦ Algorithm.deliver (CommGraph.rangeProd G (m₀ * R) r)
            (fun j ↦ A.toAlgorithm.execOutput x₀ Gblk m₀ j) u) := by
        funext u
        exact (hprev u).2
      refine ⟨hout.trans (hprev i).1, ?_⟩
      rw [hbuf]
      simp only [recv, hsend, mergeBuf_of_deliver, CommGraph.rangeProd_succ_right]
  induction m with
  | zero =>
    apply hstep_inner 0
    intro i
    simp only [Nat.zero_mul, Algorithm.execOutput_zero]
    exact ⟨rfl, (deliver_id_eq x₀ i).symm⟩
  | succ m ihm =>
    apply hstep_inner (m + 1)
    intro i
    have hprev := ihm (R - 1) (Nat.sub_lt hR Nat.one_pos)
    have hstep : (m + 1) * R = (m * R + (R - 1)) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hstep, Algorithm.execState_succ]
    have hround := relayAlgorithm_round R A x₀ G (m * R + (R - 1)) i
    have hmod : (((relayAlgorithm R A).execState x₀ G (m * R + (R - 1)) i).round + 1) % R = 0 := by
      rw [hround, ← hstep]
      exact Nat.mul_mod_left (m + 1) R
    set recv := Algorithm.deliver (G (m * R + (R - 1)))
      (fun u ↦ (relayAlgorithm R A).send u
        ((relayAlgorithm R A).execState x₀ G (m * R + (R - 1)) u)) i
    obtain ⟨hout, hbuf⟩ := relayAlgorithm_update_of_mod_eq R A i
      ((relayAlgorithm R A).execState x₀ G (m * R + (R - 1)) i) recv hmod
    have hsend : (fun u ↦ (relayAlgorithm R A).send u
        ((relayAlgorithm R A).execState x₀ G (m * R + (R - 1)) u)) =
        (fun u ↦ Algorithm.deliver (CommGraph.rangeProd G (m * R) (R - 1))
          (fun j ↦ A.toAlgorithm.execOutput x₀ Gblk m j) u) := by
      funext u
      exact (hprev u).2
    have hGblk : (CommGraph.rangeProd G (m * R) (R - 1)).comp (G (m * R + (R - 1))) = Gblk m := by
      have hR_eq : (R - 1) + 1 = R := by omega
      calc
        (CommGraph.rangeProd G (m * R) (R - 1)).comp (G (m * R + (R - 1)))
            = CommGraph.rangeProd G (m * R) ((R - 1) + 1) :=
              (CommGraph.rangeProd_succ_right G (m * R) (R - 1)).symm
        _ = Gblk m := by
              dsimp only [Gblk]
              rw [hR_eq]
    have hmerge : mergeBuf recv =
        Algorithm.deliver (Gblk m) (fun j ↦ A.toAlgorithm.execOutput x₀ Gblk m j) i := by
      simp only [recv, hsend, mergeBuf_of_deliver, hGblk]
    have hout' : ((relayAlgorithm R A).update i
        ((relayAlgorithm R A).execState x₀ G (m * R + (R - 1)) i) recv).out =
        A.toAlgorithm.execOutput x₀ Gblk (m + 1) i := by
      rw [hout, hmerge]
      rfl
    refine ⟨hout', ?_⟩
    rw [hbuf, hout', deliver_id_eq]

/-- At any round `t`, the output of `relayAlgorithm R A` equals round `t / R` of running
`A` on the `R`-round product graphs `m ↦ rangeProd G (m * R) R`. -/
theorem relayAlgorithm_execOutput {n d : ℕ} {R : ℕ} (hR : 0 < R)
    (A : AveragingAlgorithm n d) (x₀ : Fin n → Vec d) (G : ℕ → CommGraph n)
    (t : ℕ) (i : Fin n) :
    (relayAlgorithm R A).execOutput x₀ G t i =
      A.toAlgorithm.execOutput x₀ (fun m ↦ CommGraph.rangeProd G (m * R) R) (t / R) i := by
  have hdiv : t = (t / R) * R + t % R := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod t R).symm
  have hlt : t % R < R := Nat.mod_lt t hR
  conv_lhs => rw [hdiv]
  exact (relayAlgorithm_execState_macro hR A x₀ G (t / R) (t % R) hlt i).1

end AveragingExec

end

end Papers.arxiv_2602_19121
