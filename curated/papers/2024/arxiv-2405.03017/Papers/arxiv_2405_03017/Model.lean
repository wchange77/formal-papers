module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Lewis Tseng, "Fault-tolerant
   Consensus in Anonymous Dynamic Network", arXiv:2405.03017, https://arxiv.org/abs/2405.03017.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ApproxAgreement.TrimmedMidpoint
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anonymous Dynamic Network Model and Consensus Specifications

This module formalizes Section 2 (`s:preliminaries`) and the multiset range/interval definitions
of Section 4 of Qinzi Zhang and Lewis Tseng, *Fault-tolerant Consensus in Anonymous Dynamic
Network* (`arXiv:2405.03017`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2405_03017.DynamicGraph`: time-varying irreflexive directed communication graph
  `E : ℕ → Fin n → Fin n → Prop` (modeling `ℰ(t)` in `main.tex:189`).
* `Papers.arxiv_2405_03017.SatisfiesDynaDegree`: literal `(T, D)`-dynaDegree stability
  (`def:ddegree`, `main.tex:236-245`), where incoming neighbors need not be fault-free.
* `Papers.arxiv_2405_03017.SatisfiesFaultFreeDynaDegree`: fault-free `(T, D)`-dynaDegree
  stability, requiring at least `D` distinct fault-free incoming neighbors over every `T`-round
  window (matching the termination proof at `main.tex:632`).
* `Papers.arxiv_2405_03017.PortNumbering`: per-node static bijection `Fin n ≃ Fin n`
  (`main.tex:227`).
* `Papers.arxiv_2405_03017.SyncProtocol` and `Papers.arxiv_2405_03017.AnonProtocol`:
  deterministic synchronous protocols and strictly anonymous broadcast protocols with static
  local ports (`main.tex:198-229`).
* `Papers.arxiv_2405_03017.SolvesBinaryExactConsensus`,
  `Papers.arxiv_2405_03017.SolvesCrashApproxConsensus`,
  `Papers.arxiv_2405_03017.SolvesByzApproxConsensus` (and fault-free dynaDegree variants):
  consensus specifications (`main.tex:273-298`).
* `Papers.arxiv_2405_03017.mInterval`, `Papers.arxiv_2405_03017.mRange`,
  `Papers.arxiv_2405_03017.HasConvergenceRate`: multiset interval, range, and convergence rate
  (`main.tex:440-469`).

## Main results

* `Papers.arxiv_2405_03017.exampleGraph_satisfies_dynaDegree_2_1` and
  `Papers.arxiv_2405_03017.exampleGraph_not_satisfies_dynaDegree_1_1`: verification of the
  3-node example (`main.tex:204-224, 248-249`).
* Order-statistic bounds on `Cslib.Distributed.ApproxAgreement.sortLE` used by DAC and DBAC.
-/

public section

namespace Papers.arxiv_2405_03017

open Cslib.Distributed.ApproxAgreement

/-! ### Dynamic Graphs and `(T, D)`-dynaDegree -/

/-- A dynamic directed graph on `n` nodes without self-loops: `G.adj t u v` holds when the
directed link `(u, v)` delivers messages reliably in round `t` (`main.tex:189-193`).
Stored as `edgeSet : ℕ → Set (Fin n × Fin n)` to satisfy `linter.structurePropField`. -/
@[ext]
structure DynamicGraph (n : ℕ) where
  /-- `edgeSet t` is the set of directed links `(u, v) ∈ ℰ(t)` reliable in round `t`. -/
  edgeSet : ℕ → Set (Fin n × Fin n)
  /-- The base graph contains no self-loops (`main.tex:193`). -/
  irrefl' : ∀ t u, (u, u) ∉ edgeSet t

namespace DynamicGraph

/-- `G.adj t u v` holds when directed link `(u, v) ∈ ℰ(t)` is reliable in round `t`. -/
def adj {n : ℕ} (G : DynamicGraph n) (t : ℕ) (u v : Fin n) : Prop :=
  (u, v) ∈ G.edgeSet t

/-- The base graph contains no self-loops (`main.tex:193`). -/
theorem irrefl {n : ℕ} (G : DynamicGraph n) (t : ℕ) (u : Fin n) : ¬ G.adj t u u :=
  G.irrefl' t u

/-- Construct a `DynamicGraph` from an irreflexive time-indexed adjacency relation. -/
def ofAdj {n : ℕ} (rel : ℕ → Fin n → Fin n → Prop) (hirr : ∀ t u, ¬ rel t u u) :
    DynamicGraph n where
  edgeSet t := {p : Fin n × Fin n | rel t p.1 p.2}
  irrefl' := hirr

@[simp]
theorem adj_ofAdj {n : ℕ} (rel : ℕ → Fin n → Fin n → Prop) (hirr : ∀ t u, ¬ rel t u u)
    (t : ℕ) (u v : Fin n) : (ofAdj rel hirr).adj t u v ↔ rel t u v :=
  Iff.rfl

/-- The complete dynamic graph delivering all non-self links in every round. -/
def complete (n : ℕ) : DynamicGraph n :=
  ofAdj (fun _ u v => u ≠ v) (fun _ _ h => h rfl)

@[simp]
theorem complete_adj {n : ℕ} (t : ℕ) (u v : Fin n) :
    (complete n).adj t u v ↔ u ≠ v :=
  Iff.rfl

/-- The static dynamic graph repeating a fixed irreflexive directed graph every round. -/
def const {n : ℕ} (rel : Fin n → Fin n → Prop) (hirr : ∀ u, ¬ rel u u) : DynamicGraph n :=
  ofAdj (fun _ u v => rel u v) (fun _ => hirr)

@[simp]
theorem const_adj {n : ℕ} (rel : Fin n → Fin n → Prop) (hirr : ∀ u, ¬ rel u u)
    (t : ℕ) (u v : Fin n) : (const rel hirr).adj t u v ↔ rel u v :=
  Iff.rfl

/-- Aggregated distinct incoming neighbors of node `v` over the `T`-round window
`[t, t + T - 1]` (`G_t` in `def:ddegree`, `main.tex:238`). -/
noncomputable def aggInNeighbors {n : ℕ} (G : DynamicGraph n) (T t : ℕ) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => ∃ r, t ≤ r ∧ r < t + T ∧ G.adj r u v

theorem mem_aggInNeighbors {n : ℕ} (G : DynamicGraph n) (T t : ℕ) (v u : Fin n) :
    u ∈ G.aggInNeighbors T t v ↔ ∃ r, t ≤ r ∧ r < t + T ∧ G.adj r u v := by
  classical
  change u ∈ Finset.univ.filter (fun w => ∃ r, t ≤ r ∧ r < t + T ∧ G.adj r w v) ↔ _
  simp

theorem self_not_mem_aggInNeighbors {n : ℕ} (G : DynamicGraph n) (T t : ℕ) (v : Fin n) :
    v ∉ G.aggInNeighbors T t v := by
  rw [mem_aggInNeighbors]
  rintro ⟨r, _, _, h⟩
  exact G.irrefl r v h

/-- Aggregated distinct fault-free incoming neighbors of `v` over `[t, t + T - 1]`. -/
noncomputable def aggHonestInNeighbors {n : ℕ} (G : DynamicGraph n) (B : Finset (Fin n))
    (T t : ℕ) (v : Fin n) : Finset (Fin n) :=
  G.aggInNeighbors T t v \ B

theorem mem_aggHonestInNeighbors {n : ℕ} (G : DynamicGraph n) (B : Finset (Fin n))
    (T t : ℕ) (v u : Fin n) :
    u ∈ G.aggHonestInNeighbors B T t v ↔
      u ∉ B ∧ ∃ r, t ≤ r ∧ r < t + T ∧ G.adj r u v := by
  rw [aggHonestInNeighbors, Finset.mem_sdiff, G.mem_aggInNeighbors, and_comm]

theorem aggInNeighbors_complete {n : ℕ} {T : ℕ} (hT : 1 ≤ T) (t : ℕ) (v : Fin n) :
    (complete n).aggInNeighbors T t v = Finset.univ.erase v := by
  ext u
  rw [mem_aggInNeighbors, Finset.mem_erase]
  constructor
  · rintro ⟨r, _, _, huv⟩
    exact ⟨huv, Finset.mem_univ u⟩
  · rintro ⟨huv, _⟩
    exact ⟨t, le_rfl, by omega, huv⟩

end DynamicGraph

/-- **Definition 1 (`def:ddegree`, `main.tex:236-245`)**: literal `(T, D)`-dynaDegree.
For finite `T ≥ 1` and `D ≤ n - 1` (see `SatisfiesDynaDegreeStrict` when `1 ≤ D` is explicitly
required), every fault-free node `v ∉ B` has at least `D` distinct incoming neighbors (fault-free
or faulty) aggregated over every `T`-round window `[t, t + T - 1]`. -/
structure SatisfiesDynaDegree {n : ℕ} (G : DynamicGraph n) (B : Finset (Fin n))
    (T D : ℕ) : Prop where
  /-- Window length `T ≥ 1`. -/
  T_pos : 1 ≤ T
  /-- Degree bound `D ≤ n - 1`. -/
  deg_le : D ≤ n - 1
  /-- Every fault-free node has at least `D` aggregated incoming neighbors in every `T`-window. -/
  deg_ge : ∀ t : ℕ, ∀ v : Fin n, v ∉ B → D ≤ (G.aggInNeighbors T t v).card

/-- Strict form of Definition 1 (`def:ddegree`) additionally requiring `1 ≤ D`. -/
structure SatisfiesDynaDegreeStrict {n : ℕ} (G : DynamicGraph n) (B : Finset (Fin n))
    (T D : ℕ) : Prop where
  /-- Positive degree requirement `1 ≤ D`. -/
  D_pos : 1 ≤ D
  /-- Underlying `(T, D)`-dynaDegree condition. -/
  dynaDegree : SatisfiesDynaDegree G B T D

/-- Fault-free `(T, D)`-dynaDegree: every fault-free node `v ∉ B` has at least `D` distinct
*fault-free* incoming neighbors aggregated over every `T`-round window `[t, t + T - 1]`.
This matches the assumption used in the termination proof of DBAC (`main.tex:632`) and coincides
with `SatisfiesDynaDegree` when `B = ∅`. -/
structure SatisfiesFaultFreeDynaDegree {n : ℕ} (G : DynamicGraph n) (B : Finset (Fin n))
    (T D : ℕ) : Prop where
  /-- Window length `T ≥ 1`. -/
  T_pos : 1 ≤ T
  /-- Degree bound `D ≤ n - 1`. -/
  deg_le : D ≤ n - 1
  /-- Every fault-free node has at least `D` aggregated fault-free incoming neighbors. -/
  deg_ge : ∀ t : ℕ, ∀ v : Fin n, v ∉ B → D ≤ (G.aggHonestInNeighbors B T t v).card

theorem satisfiesDynaDegree_of_faultFree {n : ℕ} {G : DynamicGraph n} {B : Finset (Fin n)}
    {T D : ℕ} (h : SatisfiesFaultFreeDynaDegree G B T D) : SatisfiesDynaDegree G B T D :=
  ⟨h.T_pos, h.deg_le, fun t v hv =>
    (h.deg_ge t v hv).trans (Finset.card_le_card Finset.sdiff_subset)⟩

theorem satisfiesFaultFreeDynaDegree_iff_of_empty {n : ℕ} {G : DynamicGraph n} {T D : ℕ} :
    SatisfiesFaultFreeDynaDegree G ∅ T D ↔ SatisfiesDynaDegree G ∅ T D := by
  constructor
  · exact satisfiesDynaDegree_of_faultFree
  · intro h
    refine ⟨h.T_pos, h.deg_le, fun t v hv => ?_⟩
    simpa [DynamicGraph.aggHonestInNeighbors] using h.deg_ge t v hv

theorem satisfiesDynaDegree_mono_D {n : ℕ} {G : DynamicGraph n} {B : Finset (Fin n)}
    {T D₁ D₂ : ℕ} (h : SatisfiesDynaDegree G B T D₂) (hD : D₁ ≤ D₂) :
    SatisfiesDynaDegree G B T D₁ :=
  ⟨h.T_pos, hD.trans h.deg_le, fun t v hv => hD.trans (h.deg_ge t v hv)⟩

theorem satisfiesDynaDegree_complete {n : ℕ} (B : Finset (Fin n)) {T D : ℕ}
    (hT : 1 ≤ T) (hD : D ≤ n - 1) : SatisfiesDynaDegree (DynamicGraph.complete n) B T D := by
  refine ⟨hT, hD, fun t v _ => ?_⟩
  rw [DynamicGraph.aggInNeighbors_complete hT t v, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]
  exact hD

theorem satisfiesFaultFreeDynaDegree_complete {n : ℕ} (B : Finset (Fin n)) {T D : ℕ}
    (hT : 1 ≤ T) (hD : D ≤ n - B.card - 1) :
    SatisfiesFaultFreeDynaDegree (DynamicGraph.complete n) B T D := by
  refine ⟨hT, by omega, fun t v hv => ?_⟩
  rw [DynamicGraph.aggHonestInNeighbors, DynamicGraph.aggInNeighbors_complete hT t v]
  have hsub : (Finset.univ.erase v \ B).card = n - 1 - B.card := by
    have hdisj : Disjoint (Finset.univ.erase v \ B) B := disjoint_sdiff_self_left
    have hunion : (Finset.univ.erase v \ B) ∪ B = Finset.univ.erase v := by
      refine Finset.sdiff_union_of_subset ?_
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hu), Finset.mem_univ u⟩
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin] at hcard
    omega
  omega

/-- Under `(T, n - 1)`-dynaDegree, every directed non-self edge `(u, v)` to a fault-free node `v`
is active at least once in every `T`-round window `[t, t + T - 1]`. -/
theorem exists_round_adj_of_dynaDegree_pred {n : ℕ} {G : DynamicGraph n} {B : Finset (Fin n)}
    {T : ℕ} (hG : SatisfiesDynaDegree G B T (n - 1)) (t : ℕ) {v u : Fin n}
    (hv : v ∉ B) (huv : u ≠ v) :
    ∃ r, t ≤ r ∧ r < t + T ∧ G.adj r u v := by
  have hsub : G.aggInNeighbors T t v ⊆ Finset.univ.erase v := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨fun h => G.self_not_mem_aggInNeighbors T t v (h ▸ hw),
      Finset.mem_univ w⟩
  have hcard_le : (Finset.univ.erase v).card ≤ (G.aggInNeighbors T t v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    exact hG.deg_ge t v hv
  have heq : G.aggInNeighbors T t v = Finset.univ.erase v :=
    Finset.eq_of_subset_of_card_le hsub hcard_le
  have hu : u ∈ G.aggInNeighbors T t v := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
  exact (G.mem_aggInNeighbors T t v u).mp hu

/-! ### 3-Node Example (`main.tex:204-224, 248-249`) -/

/-- The 3-node example dynamic graph from Figure 1 (`main.tex:204-224, 248-249`):
empty on odd rounds, undirected path `0 — 1 — 2` (i.e. `{(0,1), (1,0), (1,2), (2,1)}`) on even
rounds. -/
def exampleGraph : DynamicGraph 3 :=
  DynamicGraph.ofAdj
    (fun t u v =>
      Even t ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))
    (fun _ _ h => by
      rcases h.2 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> simp at h1)

/-- The 3-node example graph satisfies `(2, 1)`-dynaDegree (`main.tex:249`). -/
theorem exampleGraph_satisfies_dynaDegree_2_1 :
    SatisfiesDynaDegreeStrict exampleGraph ∅ 2 1 := by
  refine ⟨le_rfl, ⟨by omega, by omega, fun t v _ => ?_⟩⟩
  have heven : ∃ r, t ≤ r ∧ r < t + 2 ∧ Even r := by
    rcases Nat.even_or_odd t with ht | ht
    · exact ⟨t, le_rfl, by omega, ht⟩
    · exact ⟨t + 1, by omega, by omega, ht.add_one⟩
  obtain ⟨r, htr, hrt, hr⟩ := heven
  have hne : (exampleGraph.aggInNeighbors 2 t v).Nonempty := by
    fin_cases v
    · exact ⟨1, (exampleGraph.mem_aggInNeighbors 2 t 0 1).mpr
        ⟨r, htr, hrt, by simp [exampleGraph, hr]⟩⟩
    · exact ⟨0, (exampleGraph.mem_aggInNeighbors 2 t 1 0).mpr
        ⟨r, htr, hrt, by simp [exampleGraph, hr]⟩⟩
    · exact ⟨1, (exampleGraph.mem_aggInNeighbors 2 t 2 1).mpr
        ⟨r, htr, hrt, by simp [exampleGraph, hr]⟩⟩
  exact Finset.one_le_card.mpr hne

/-- The 3-node example graph does not satisfy `(1, 1)`-dynaDegree (`main.tex:249`). -/
theorem exampleGraph_not_satisfies_dynaDegree_1_1 :
    ¬ SatisfiesDynaDegree exampleGraph ∅ 1 1 := by
  rintro ⟨_, _, hdeg⟩
  have h1 := hdeg 1 0 (by simp)
  have hempty : exampleGraph.aggInNeighbors 1 1 0 = ∅ := by
    ext u
    simp only [DynamicGraph.mem_aggInNeighbors, Finset.notMem_empty, iff_false, not_exists,
      not_and]
    intro r hr1 hr2 hadj
    have hr : r = 1 := by omega
    subst hr
    simp only [exampleGraph, DynamicGraph.adj_ofAdj] at hadj
    have : ¬ Even (1 : ℕ) := by decide
    exact this hadj.1
  rw [hempty] at h1
  simp at h1

/-! ### Port Numberings, Anonymous Protocols, and Executions -/

/-- A static port numbering assigning each node `i : Fin n` a bijection `P i : Fin n ≃ Fin n`
mapping global sender indices to local port indices (`main.tex:227`). -/
abbrev PortNumbering (n : ℕ) := Fin n → Equiv.Perm (Fin n)

/-- The canonical identity port numbering. -/
def PortNumbering.id (n : ℕ) : PortNumbering n := fun _ => Equiv.refl (Fin n)

@[simp]
theorem PortNumbering.id_apply (n : ℕ) (i : Fin n) :
    PortNumbering.id n i = Equiv.refl (Fin n) := by rfl

/-- A deterministic synchronous dynamic-network protocol on `n` nodes with input/output domain `V`,
local state `State`, and message type `Msg`. Nodes may depend on their identity and round number
(strictly more general than anonymous protocols, strengthening all impossibility results).
Output is irrevocable: once `output s = some v`, subsequent states preserve `some v`. -/
structure SyncProtocol (n : ℕ) (V State Msg : Type*) where
  /-- Initial state of node `i` on input `x`. -/
  init : Fin n → V → State
  /-- Broadcast message sent by node `i` in round `t` from state `s`. -/
  send : ℕ → Fin n → State → Msg
  /-- Next state of node `i` after round `t`, given its state and the messages received on each
  local port (mapped through `P i`). -/
  update : ℕ → Fin n → State → (Fin n → Option Msg) → State
  /-- Irrevocable output value read off from local state `s` (`none` if not yet decided). -/
  output : State → Option V
  /-- Irrevocability: once a node has output `v`, it keeps output `v` after any transition. -/
  output_irrevocable : ∀ t i s inbox v, output s = some v → output (update t i s inbox) = some v

/-- A strictly **anonymous** deterministic broadcast protocol (`main.tex:198-229`): every node
executes identical code with no access to global identities, distinguishing incoming senders only
through local port numbers (knowing its own self-port `selfPort : Fin n` so it can mark
`R_i[selfPort] = 1` as in DAC and DBAC). -/
structure AnonProtocol (n : ℕ) (V State Msg : Type*) where
  /-- Initial state on input `x` and local self-port index `selfPort`. -/
  init : Fin n → V → State
  /-- Broadcast message generated from local state. -/
  send : State → Msg
  /-- Next state from current state and per-port incoming messages. -/
  update : State → (Fin n → Option Msg) → State
  /-- Irrevocable output value (`none` if not yet decided). -/
  output : State → Option V
  /-- Irrevocability of output. -/
  output_irrevocable : ∀ s inbox v, output s = some v → output (update s inbox) = some v

/-- Every anonymous protocol induces a synchronous protocol for any static port numbering `P`. -/
def AnonProtocol.toSyncProtocol {n : ℕ} {V State Msg : Type*}
    (A : AnonProtocol n V State Msg) (P : PortNumbering n) : SyncProtocol n V State Msg where
  init i x := A.init (P i i) x
  send _ _ s := A.send s
  update _ _ s inbox := A.update s inbox
  output := A.output
  output_irrevocable _ _ s inbox v h := A.output_irrevocable s inbox v h

@[simp]
theorem AnonProtocol.toSyncProtocol_init {n : ℕ} {V State Msg : Type*}
    (A : AnonProtocol n V State Msg) (P : PortNumbering n) (i : Fin n) (x : V) :
    (A.toSyncProtocol P).init i x = A.init (P i i) x := by rfl

@[simp]
theorem AnonProtocol.toSyncProtocol_send {n : ℕ} {V State Msg : Type*}
    (A : AnonProtocol n V State Msg) (P : PortNumbering n) (t : ℕ) (i : Fin n) (s : State) :
    (A.toSyncProtocol P).send t i s = A.send s := by rfl

@[simp]
theorem AnonProtocol.toSyncProtocol_update {n : ℕ} {V State Msg : Type*}
    (A : AnonProtocol n V State Msg) (P : PortNumbering n) (t : ℕ) (i : Fin n) (s : State)
    (inbox : Fin n → Option Msg) :
    (A.toSyncProtocol P).update t i s inbox = A.update s inbox := by rfl

@[simp]
theorem AnonProtocol.toSyncProtocol_output {n : ℕ} {V State Msg : Type*}
    (A : AnonProtocol n V State Msg) (P : PortNumbering n) (s : State) :
    (A.toSyncProtocol P).output s = A.output s := by rfl

/-- A crash pattern for faulty nodes `B`: each node `u` may crash at some round `crashRound u`
(`none` means never crashes), and may crash mid-broadcast during its crash round (delivering to an
arbitrary subset of recipients `deliverSet` in that round, and nothing in later rounds).
Fault-free nodes `u ∉ B` never crash. -/
structure CrashPattern (n : ℕ) (B : Finset (Fin n)) where
  /-- Optional round in which node `u` crashes (`none` if `u` never crashes). -/
  crashRound : Fin n → Option ℕ
  /-- Pairs `(u, v)` such that in `u`'s crash round, `u`'s broadcast reaches `v` before crashing.
  Stored as `Set (Fin n × Fin n)` to satisfy `linter.structurePropField`. -/
  deliverSet : Set (Fin n × Fin n)
  /-- Fault-free nodes never crash. -/
  honest_no_crash : ∀ u, u ∉ B → crashRound u = none

/-- Predicate asserting that in `u`'s crash round, `u`'s broadcast reaches `v` before crashing. -/
def CrashPattern.crashDeliver {n : ℕ} {B : Finset (Fin n)} (C : CrashPattern n B)
    (u v : Fin n) : Prop :=
  (u, v) ∈ C.deliverSet

/-- Predicate asserting that node `u` is alive and transmits to `v` in round `t` under crash
pattern `C`. -/
def CrashPattern.transmits {n : ℕ} {B : Finset (Fin n)} (C : CrashPattern n B)
    (t : ℕ) (u v : Fin n) : Prop :=
  match C.crashRound u with
  | none => True
  | some tc => t < tc ∨ (t = tc ∧ C.crashDeliver u v)

/-- Predicate asserting that node `u` has not yet crashed by the start of round `t`. -/
def CrashPattern.aliveAt {n : ℕ} {B : Finset (Fin n)} (C : CrashPattern n B)
    (t : ℕ) (u : Fin n) : Prop :=
  match C.crashRound u with
  | none => True
  | some tc => t < tc

theorem CrashPattern.honest_transmits {n : ℕ} {B : Finset (Fin n)} (C : CrashPattern n B)
    (t : ℕ) {u : Fin n} (hu : u ∉ B) (v : Fin n) : C.transmits t u v := by
  simp [CrashPattern.transmits, C.honest_no_crash u hu]

theorem CrashPattern.honest_aliveAt {n : ℕ} {B : Finset (Fin n)} (C : CrashPattern n B)
    (t : ℕ) {u : Fin n} (hu : u ∉ B) : C.aliveAt t u := by
  simp [CrashPattern.aliveAt, C.honest_no_crash u hu]

theorem CrashPattern.not_aliveAt_of_crashRound {n : ℕ} {B : Finset (Fin n)} (C : CrashPattern n B)
    {t tc : ℕ} {u : Fin n} (hcrash : C.crashRound u = some tc) (ht : tc ≤ t) :
    ¬ C.aliveAt t u := by
  change ¬ (match C.crashRound u with | none => True | some tc' => t < tc')
  rw [hcrash]
  omega

/-- Crash pattern where no node ever crashes. -/
def CrashPattern.none (n : ℕ) (B : Finset (Fin n)) : CrashPattern n B where
  crashRound _ := Option.none
  deliverSet := Set.univ
  honest_no_crash _ _ := rfl

theorem CrashPattern.none_transmits (n : ℕ) (B : Finset (Fin n)) (t : ℕ) (u v : Fin n) :
    (CrashPattern.none n B).transmits t u v := trivial

theorem CrashPattern.none_aliveAt (n : ℕ) (B : Finset (Fin n)) (t : ℕ) (u : Fin n) :
    (CrashPattern.none n B).aliveAt t u := trivial

/-- Crash pattern where every node in `B` crashes at round `0` before sending any message. -/
def CrashPattern.immediate {n : ℕ} (B : Finset (Fin n)) : CrashPattern n B where
  crashRound u := by classical exact if u ∈ B then some 0 else Option.none
  deliverSet := ∅
  honest_no_crash u hu := by classical simp [hu]

theorem CrashPattern.immediate_not_transmits {n : ℕ} {B : Finset (Fin n)} (t : ℕ) {u : Fin n}
    (hu : u ∈ B) (v : Fin n) : ¬ (CrashPattern.immediate B).transmits t u v := by
  classical
  simp [CrashPattern.transmits, CrashPattern.crashDeliver, CrashPattern.immediate, hu]

theorem CrashPattern.immediate_not_aliveAt {n : ℕ} {B : Finset (Fin n)} (t : ℕ) {u : Fin n}
    (hu : u ∈ B) : ¬ (CrashPattern.immediate B).aliveAt t u := by
  classical
  simp [CrashPattern.aliveAt, CrashPattern.immediate, hu]

/-- A Byzantine message strategy: in round `t`, faulty sender `u ∈ B` chooses an optional message
`msg t u v` sent to recipient `v` (modeling both equivocation and silence). Because the channel is
authenticated per port (`main.tex:229`), `u` can only send on `v`'s port `P v u`. -/
abbrev ByzantineStrategy (n : ℕ) (Msg : Type*) := ℕ → Fin n → Fin n → Option Msg

namespace SyncProtocol

variable {n : ℕ} {V State Msg : Type*} (π : SyncProtocol n V State Msg)

/-- Inbox received by node `i` in round `t` under crash pattern `C`, dynamic graph `G`, and
port numbering `P`, given round-`t` global states `σ`. Self-messages are always delivered
reliably (`main.tex:193`). -/
noncomputable def crashInbox (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) (i : Fin n) : Fin n → Option Msg := by
  classical
  exact fun port =>
    let j := (P i).symm port
    if j = i then some (π.send t i (σ i))
    else if G.adj t j i ∧ C.transmits t j i then some (π.send t j (σ j))
    else none

/-- Global state sequence of a crash execution at round `t`. Once a node crashes
(`¬ C.aliveAt t i`), it stops executing and its local state remains frozen
(`main.tex:185, 446-448`). -/
noncomputable def crashState (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (x : Fin n → V) : ℕ → Fin n → State
  | 0, i => π.init i (x i)
  | t + 1, i => by
      classical
      exact if C.aliveAt t i then
        π.update t i (crashState B C G P x t i)
          (π.crashInbox B C G P t (crashState B C G P x t) i)
      else crashState B C G P x t i

/-- Inbox received by fault-free node `i` in round `t` under Byzantine set `B`, strategy `byz`,
dynamic graph `G`, and port numbering `P`. -/
noncomputable def byzInbox (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n) (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) (i : Fin n) :
    Fin n → Option Msg := by
  classical
  exact fun port =>
    let j := (P i).symm port
    if j = i then some (π.send t i (σ i))
    else if G.adj t j i then
      if j ∈ B then byz t j i else some (π.send t j (σ j))
    else none

/-- Global state sequence of a Byzantine execution at round `t`. -/
noncomputable def byzState (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n) (P : PortNumbering n) (x : Fin n → V) : ℕ → Fin n → State
  | 0, i => π.init i (x i)
  | t + 1, i =>
      π.update t i (byzState B byz G P x t i)
        (π.byzInbox B byz G P t (byzState B byz G P x t) i)

/-- Fault-free execution (no crashes and no Byzantine nodes). -/
noncomputable def faultFreeState (G : DynamicGraph n) (P : PortNumbering n) (x : Fin n → V) :
    ℕ → Fin n → State :=
  π.crashState ∅ (CrashPattern.none n ∅) G P x

@[simp]
theorem crashState_zero (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (x : Fin n → V) (i : Fin n) :
    π.crashState B C G P x 0 i = π.init i (x i) := by rfl

theorem crashState_succ (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (x : Fin n → V) (t : ℕ) (i : Fin n) :
    π.crashState B C G P x (t + 1) i = by
      classical
      exact if C.aliveAt t i then
        π.update t i (π.crashState B C G P x t i)
          (π.crashInbox B C G P t (π.crashState B C G P x t) i)
      else π.crashState B C G P x t i := by rfl

theorem crashState_succ_of_alive (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (x : Fin n → V) (t : ℕ) {i : Fin n} (hi : C.aliveAt t i) :
    π.crashState B C G P x (t + 1) i =
      π.update t i (π.crashState B C G P x t i)
        (π.crashInbox B C G P t (π.crashState B C G P x t) i) := by
  classical
  rw [π.crashState_succ B C G P x t i]
  simp [hi]

theorem crashState_succ_of_not_alive (B : Finset (Fin n)) (C : CrashPattern n B)
    (G : DynamicGraph n) (P : PortNumbering n) (x : Fin n → V) (t : ℕ) {i : Fin n}
    (hi : ¬ C.aliveAt t i) :
    π.crashState B C G P x (t + 1) i = π.crashState B C G P x t i := by
  classical
  rw [π.crashState_succ B C G P x t i]
  simp [hi]

@[simp]
theorem byzState_zero (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg) (G : DynamicGraph n)
    (P : PortNumbering n) (x : Fin n → V) (i : Fin n) :
    π.byzState B byz G P x 0 i = π.init i (x i) := by rfl

@[simp]
theorem byzState_succ (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg) (G : DynamicGraph n)
    (P : PortNumbering n) (x : Fin n → V) (t : ℕ) (i : Fin n) :
    π.byzState B byz G P x (t + 1) i =
      π.update t i (π.byzState B byz G P x t i)
        (π.byzInbox B byz G P t (π.byzState B byz G P x t) i) := by rfl

theorem faultFreeState_eq_crashState (G : DynamicGraph n) (P : PortNumbering n) (x : Fin n → V) :
    π.faultFreeState G P x = π.crashState ∅ (CrashPattern.none n ∅) G P x := by rfl

private lemma crashInbox_eq (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) (i port : Fin n) :
    π.crashInbox B C G P t σ i port = by
      classical
      exact
        if (P i).symm port = i then some (π.send t i (σ i))
        else if G.adj t ((P i).symm port) i ∧ C.transmits t ((P i).symm port) i then
          some (π.send t ((P i).symm port) (σ ((P i).symm port)))
        else none := by rfl

private lemma byzInbox_eq (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n) (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) (i port : Fin n) :
    π.byzInbox B byz G P t σ i port = by
      classical
      exact
        if (P i).symm port = i then some (π.send t i (σ i))
        else if G.adj t ((P i).symm port) i then
          if (P i).symm port ∈ B then byz t ((P i).symm port) i
          else some (π.send t ((P i).symm port) (σ ((P i).symm port)))
        else none := by rfl

theorem crashInbox_self (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) (i : Fin n) :
    π.crashInbox B C G P t σ i (P i i) = some (π.send t i (σ i)) := by
  classical
  rw [π.crashInbox_eq B C G P t σ i (P i i)]
  simp

theorem crashInbox_of_adj (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) {i j : Fin n}
    (hadj : G.adj t j i) (htr : C.transmits t j i) :
    π.crashInbox B C G P t σ i (P i j) = some (π.send t j (σ j)) := by
  classical
  have hne : j ≠ i := fun h => G.irrefl t i (h ▸ hadj)
  rw [π.crashInbox_eq B C G P t σ i (P i j)]
  simp [hne, hadj, htr]

theorem crashInbox_of_not_deliver (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) {i port : Fin n}
    (hne : (P i).symm port ≠ i)
    (hnd : ¬ (G.adj t ((P i).symm port) i ∧ C.transmits t ((P i).symm port) i)) :
    π.crashInbox B C G P t σ i port = none := by
  classical
  rw [π.crashInbox_eq B C G P t σ i port]
  simp [hne, hnd]

theorem crashInbox_eq_some_sender (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) (i port : Fin n) {m : Msg}
    (hm : π.crashInbox B C G P t σ i port = some m) :
    m = π.send t ((P i).symm port) (σ ((P i).symm port)) := by
  classical
  rw [π.crashInbox_eq B C G P t σ i port] at hm
  by_cases h1 : (P i).symm port = i
  · simp only [h1, ↓reduceIte] at hm
    rw [h1]
    exact (Option.some.inj hm).symm
  · simp only [h1, ↓reduceIte] at hm
    split_ifs at hm
    exact (Option.some.inj hm).symm

theorem byzInbox_self (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg) (G : DynamicGraph n)
    (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) (i : Fin n) :
    π.byzInbox B byz G P t σ i (P i i) = some (π.send t i (σ i)) := by
  classical
  rw [π.byzInbox_eq B byz G P t σ i (P i i)]
  simp

theorem byzInbox_of_honest_adj (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n) (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) {i j : Fin n}
    (hj : j ∉ B) (hadj : G.adj t j i) :
    π.byzInbox B byz G P t σ i (P i j) = some (π.send t j (σ j)) := by
  classical
  have hne : j ≠ i := fun h => G.irrefl t i (h ▸ hadj)
  simp [byzInbox, hne, hadj, hj]

theorem byzInbox_of_byz_adj (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n) (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) {i j : Fin n}
    (hj : j ∈ B) (hadj : G.adj t j i) :
    π.byzInbox B byz G P t σ i (P i j) = byz t j i := by
  classical
  have hne : j ≠ i := fun h => G.irrefl t i (h ▸ hadj)
  simp [byzInbox, hne, hadj, hj]

theorem byzInbox_of_not_adj (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n) (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) {i port : Fin n}
    (hne : (P i).symm port ≠ i) (hnd : ¬ G.adj t ((P i).symm port) i) :
    π.byzInbox B byz G P t σ i port = none := by
  classical
  rw [π.byzInbox_eq B byz G P t σ i port]
  simp [hne, hnd]

theorem byzInbox_eq_some_of_honest (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n) (P : PortNumbering n) (t : ℕ) (σ : Fin n → State) (i port : Fin n)
    {m : Msg} (hm : π.byzInbox B byz G P t σ i port = some m)
    (hhon : (P i).symm port ∉ B) :
    m = π.send t ((P i).symm port) (σ ((P i).symm port)) := by
  classical
  rw [π.byzInbox_eq B byz G P t σ i port] at hm
  by_cases h1 : (P i).symm port = i
  · simp only [h1, ↓reduceIte] at hm
    rw [h1]
    exact (Option.some.inj hm).symm
  · simp only [h1, hhon, ↓reduceIte] at hm
    split_ifs at hm
    exact (Option.some.inj hm).symm

theorem crashState_output_mono (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (x : Fin n → V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (i : Fin n) (v : V)
    (h : π.output (π.crashState B C G P x t₁ i) = some v) :
    π.output (π.crashState B C G P x t₂ i) = some v := by
  classical
  induction ht with
  | refl => exact h
  | @step k _ ih =>
    by_cases hk : C.aliveAt k i
    · rw [π.crashState_succ_of_alive B C G P x k hk]
      exact π.output_irrevocable _ _ _ _ v ih
    · rwa [π.crashState_succ_of_not_alive B C G P x k hk]

theorem byzState_output_mono (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n) (P : PortNumbering n) (x : Fin n → V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (i : Fin n) (v : V) (h : π.output (π.byzState B byz G P x t₁ i) = some v) :
    π.output (π.byzState B byz G P x t₂ i) = some v := by
  induction ht with
  | refl => exact h
  | @step k _ ih =>
    rw [π.byzState_succ B byz G P x k i]
    exact π.output_irrevocable _ _ _ _ v ih

theorem crashState_output_unique (B : Finset (Fin n)) (C : CrashPattern n B) (G : DynamicGraph n)
    (P : PortNumbering n) (x : Fin n → V) {t₁ t₂ : ℕ} {i : Fin n} {v₁ v₂ : V}
    (h₁ : π.output (π.crashState B C G P x t₁ i) = some v₁)
    (h₂ : π.output (π.crashState B C G P x t₂ i) = some v₂) : v₁ = v₂ := by
  rcases le_total t₁ t₂ with hle | hle
  · have := π.crashState_output_mono B C G P x hle i v₁ h₁
    rw [h₂] at this
    exact (Option.some.inj this).symm
  · have := π.crashState_output_mono B C G P x hle i v₂ h₂
    rw [h₁] at this
    exact Option.some.inj this

theorem byzState_output_unique (B : Finset (Fin n)) (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n) (P : PortNumbering n) (x : Fin n → V) {t₁ t₂ : ℕ} {i : Fin n}
    {v₁ v₂ : V} (h₁ : π.output (π.byzState B byz G P x t₁ i) = some v₁)
    (h₂ : π.output (π.byzState B byz G P x t₂ i) = some v₂) : v₁ = v₂ := by
  rcases le_total t₁ t₂ with hle | hle
  · have := π.byzState_output_mono B byz G P x hle i v₁ h₁
    rw [h₂] at this
    exact (Option.some.inj this).symm
  · have := π.byzState_output_mono B byz G P x hle i v₂ h₂
    rw [h₁] at this
    exact Option.some.inj this

/-- **Definition 2 (`main.tex:273-282`)**: fault-free binary exact consensus for a fixed
port numbering `P` and dynamic degree `(T, D)`. -/
structure SolvesBinaryExactConsensus (π : SyncProtocol n Bool State Msg)
    (P : PortNumbering n) (T D : ℕ) : Prop where
  /-- Termination: every node eventually outputs a Boolean value. -/
  termination : ∀ G : DynamicGraph n, SatisfiesDynaDegree G ∅ T D →
    ∀ x : Fin n → Bool, ∀ i : Fin n, ∃ t v, π.output (π.faultFreeState G P x t i) = some v
  /-- Validity: every output equals some node's input. -/
  validity : ∀ G : DynamicGraph n, SatisfiesDynaDegree G ∅ T D →
    ∀ x : Fin n → Bool, ∀ i t v, π.output (π.faultFreeState G P x t i) = some v →
    ∃ j : Fin n, x j = v
  /-- Agreement: all outputs are identical. -/
  agreement : ∀ G : DynamicGraph n, SatisfiesDynaDegree G ∅ T D →
    ∀ x : Fin n → Bool, ∀ i j t₁ t₂ v₁ v₂,
    π.output (π.faultFreeState G P x t₁ i) = some v₁ →
    π.output (π.faultFreeState G P x t₂ j) = some v₂ → v₁ = v₂

/-- **Definition 3 (`main.tex:285-298`)** for crash faults under literal `(T, D)`-dynaDegree
(at most `f` crash faults, inputs in `[0, 1]`). -/
structure SolvesCrashApproxConsensus (π : SyncProtocol n ℝ State Msg)
    (P : PortNumbering n) (f T D : ℕ) (ε : ℝ) : Prop where
  /-- Termination: every fault-free node eventually outputs a value. -/
  termination : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (C : CrashPattern n B)
    (G : DynamicGraph n), SatisfiesDynaDegree G B T D →
    ∀ x : Fin n → ℝ, (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) →
    ∀ i ∉ B, ∃ t v, π.output (π.crashState B C G P x t i) = some v
  /-- Validity: every fault-free output lies in every closed interval containing all inputs
  (in the crash model all nodes are non-Byzantine, `main.tex:291`). -/
  validity : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (C : CrashPattern n B)
    (G : DynamicGraph n), SatisfiesDynaDegree G B T D →
    ∀ (x : Fin n → ℝ) (lo hi : ℝ), (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) →
    (∀ k, x k ∈ Set.Icc lo hi) →
    ∀ i ∉ B, ∀ t v, π.output (π.crashState B C G P x t i) = some v → v ∈ Set.Icc lo hi
  /-- `ε`-agreement: any two fault-free outputs lie within `ε` of each other. -/
  agreement : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (C : CrashPattern n B)
    (G : DynamicGraph n), SatisfiesDynaDegree G B T D →
    ∀ x : Fin n → ℝ, (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) →
    ∀ i ∉ B, ∀ j ∉ B, ∀ t₁ t₂ v₁ v₂,
    π.output (π.crashState B C G P x t₁ i) = some v₁ →
    π.output (π.crashState B C G P x t₂ j) = some v₂ → |v₁ - v₂| ≤ ε

/-- Crash-tolerant approximate consensus under fault-free `(T, D)`-dynaDegree. -/
structure SolvesCrashApproxConsensusFF (π : SyncProtocol n ℝ State Msg)
    (P : PortNumbering n) (f T D : ℕ) (ε : ℝ) : Prop where
  /-- Termination under fault-free `(T, D)`-dynaDegree. -/
  termination : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (C : CrashPattern n B)
    (G : DynamicGraph n), SatisfiesFaultFreeDynaDegree G B T D →
    ∀ x : Fin n → ℝ, (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) →
    ∀ i ∉ B, ∃ t v, π.output (π.crashState B C G P x t i) = some v
  /-- Convex-hull validity under fault-free `(T, D)`-dynaDegree. -/
  validity : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (C : CrashPattern n B)
    (G : DynamicGraph n), SatisfiesFaultFreeDynaDegree G B T D →
    ∀ (x : Fin n → ℝ) (lo hi : ℝ), (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) →
    (∀ k, x k ∈ Set.Icc lo hi) →
    ∀ i ∉ B, ∀ t v, π.output (π.crashState B C G P x t i) = some v → v ∈ Set.Icc lo hi
  /-- `ε`-agreement under fault-free `(T, D)`-dynaDegree. -/
  agreement : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (C : CrashPattern n B)
    (G : DynamicGraph n), SatisfiesFaultFreeDynaDegree G B T D →
    ∀ x : Fin n → ℝ, (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) →
    ∀ i ∉ B, ∀ j ∉ B, ∀ t₁ t₂ v₁ v₂,
    π.output (π.crashState B C G P x t₁ i) = some v₁ →
    π.output (π.crashState B C G P x t₂ j) = some v₂ → |v₁ - v₂| ≤ ε

/-- **Definition 3 (`main.tex:285-298`)** for Byzantine faults under literal `(T, D)`-dynaDegree
(at most `f` Byzantine faults, non-Byzantine inputs in `[0, 1]`). -/
structure SolvesByzApproxConsensus (π : SyncProtocol n ℝ State Msg)
    (P : PortNumbering n) (f T D : ℕ) (ε : ℝ) : Prop where
  /-- Termination: every fault-free node eventually outputs a value. -/
  termination : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n), SatisfiesDynaDegree G B T D →
    ∀ x : Fin n → ℝ, (∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1) →
    ∀ i ∉ B, ∃ t v, π.output (π.byzState B byz G P x t i) = some v
  /-- Validity: every fault-free output lies in the convex hull of non-Byzantine inputs. -/
  validity : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n), SatisfiesDynaDegree G B T D →
    ∀ (x : Fin n → ℝ) (lo hi : ℝ), (∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1) →
    (∀ k ∉ B, x k ∈ Set.Icc lo hi) →
    ∀ i ∉ B, ∀ t v, π.output (π.byzState B byz G P x t i) = some v → v ∈ Set.Icc lo hi
  /-- `ε`-agreement: any two fault-free outputs lie within `ε` of each other. -/
  agreement : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n), SatisfiesDynaDegree G B T D →
    ∀ x : Fin n → ℝ, (∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1) →
    ∀ i ∉ B, ∀ j ∉ B, ∀ t₁ t₂ v₁ v₂,
    π.output (π.byzState B byz G P x t₁ i) = some v₁ →
    π.output (π.byzState B byz G P x t₂ j) = some v₂ → |v₁ - v₂| ≤ ε

/-- Byzantine approximate consensus under fault-free `(T, D)`-dynaDegree. -/
structure SolvesByzApproxConsensusFF (π : SyncProtocol n ℝ State Msg)
    (P : PortNumbering n) (f T D : ℕ) (ε : ℝ) : Prop where
  /-- Termination under fault-free `(T, D)`-dynaDegree. -/
  termination : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n), SatisfiesFaultFreeDynaDegree G B T D →
    ∀ x : Fin n → ℝ, (∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1) →
    ∀ i ∉ B, ∃ t v, π.output (π.byzState B byz G P x t i) = some v
  /-- Convex-hull validity under fault-free `(T, D)`-dynaDegree. -/
  validity : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n), SatisfiesFaultFreeDynaDegree G B T D →
    ∀ (x : Fin n → ℝ) (lo hi : ℝ), (∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1) →
    (∀ k ∉ B, x k ∈ Set.Icc lo hi) →
    ∀ i ∉ B, ∀ t v, π.output (π.byzState B byz G P x t i) = some v → v ∈ Set.Icc lo hi
  /-- `ε`-agreement under fault-free `(T, D)`-dynaDegree. -/
  agreement : ∀ (B : Finset (Fin n)), B.card ≤ f → ∀ (byz : ByzantineStrategy n Msg)
    (G : DynamicGraph n), SatisfiesFaultFreeDynaDegree G B T D →
    ∀ x : Fin n → ℝ, (∀ k ∉ B, x k ∈ Set.Icc (0 : ℝ) 1) →
    ∀ i ∉ B, ∀ j ∉ B, ∀ t₁ t₂ v₁ v₂,
    π.output (π.byzState B byz G P x t₁ i) = some v₁ →
    π.output (π.byzState B byz G P x t₂ j) = some v₂ → |v₁ - v₂| ≤ ε

end SyncProtocol

/-! ### Multiset Interval, Range, Convergence Rate, and Order Statistics -/

/-- The closed interval spanned by a finite multiset `S` of real numbers (`main.tex:440-442`):
`[min(S), max(S)]` when `S` is nonempty and `∅` when `S = 0`. -/
def mInterval (S : Multiset ℝ) : Set ℝ :=
  {x : ℝ | (∃ a ∈ S, a ≤ x) ∧ (∃ b ∈ S, x ≤ b)}

/-- Minimum of a nonempty multiset of reals (defined as `0` on the empty multiset). -/
noncomputable def mMin (S : Multiset ℝ) : ℝ :=
  if h : S.toFinset.Nonempty then S.toFinset.min' h else 0

/-- Maximum of a nonempty multiset of reals (defined as `0` on the empty multiset). -/
noncomputable def mMax (S : Multiset ℝ) : ℝ :=
  if h : S.toFinset.Nonempty then S.toFinset.max' h else 0

/-- The range `max(S) - min(S)` of a finite multiset `S` of real numbers (`main.tex:440-442`),
defined as `0` when `S = 0`. -/
noncomputable def mRange (S : Multiset ℝ) : ℝ :=
  mMax S - mMin S

theorem mRange_eq_sub (S : Multiset ℝ) : mRange S = mMax S - mMin S := by rfl

theorem mInterval_zero : mInterval 0 = ∅ := by
  ext x
  simp [mInterval]

theorem mem_mInterval_of_mem {S : Multiset ℝ} {x : ℝ} (hx : x ∈ S) : x ∈ mInterval S :=
  ⟨⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩⟩

theorem mInterval_mono {S T : Multiset ℝ} (h : ∀ x ∈ S, x ∈ T) :
    mInterval S ⊆ mInterval T := by
  rintro x ⟨⟨a, ha, hax⟩, ⟨b, hb, hxb⟩⟩
  exact ⟨⟨a, h a ha, hax⟩, ⟨b, h b hb, hxb⟩⟩

theorem mInterval_subset_of_forall_mem {S T : Multiset ℝ} (h : ∀ x ∈ S, x ∈ mInterval T) :
    mInterval S ⊆ mInterval T := by
  rintro x ⟨⟨a, ha, hax⟩, ⟨b, hb, hxb⟩⟩
  obtain ⟨⟨a', ha', ha'a⟩, _⟩ := h a ha
  obtain ⟨_, ⟨b', hb', hbb'⟩⟩ := h b hb
  exact ⟨⟨a', ha', ha'a.trans hax⟩, ⟨b', hb', hxb.trans hbb'⟩⟩

theorem mInterval_eq_Icc {S : Multiset ℝ} (hS : S ≠ 0) :
    mInterval S = Set.Icc (mMin S) (mMax S) := by
  have hne : S.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hS
    exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
  ext x
  simp only [mInterval, mMin, mMax, hne, ↓reduceDIte, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hxb⟩⟩
    exact ⟨(Finset.min'_le _ a (Multiset.mem_toFinset.mpr ha)).trans hax,
      hxb.trans (Finset.le_max' _ b (Multiset.mem_toFinset.mpr hb))⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨⟨S.toFinset.min' hne, Multiset.mem_toFinset.mp (Finset.min'_mem _ hne), hlo⟩,
      ⟨S.toFinset.max' hne, Multiset.mem_toFinset.mp (Finset.max'_mem _ hne), hhi⟩⟩

theorem mMin_le_of_mem {S : Multiset ℝ} {x : ℝ} (hx : x ∈ S) : mMin S ≤ x := by
  have hS : S ≠ 0 := fun h => by simp [h] at hx
  have h := mem_mInterval_of_mem hx
  rw [mInterval_eq_Icc hS] at h
  exact h.1

theorem le_mMax_of_mem {S : Multiset ℝ} {x : ℝ} (hx : x ∈ S) : x ≤ mMax S := by
  have hS : S ≠ 0 := fun h => by simp [h] at hx
  have h := mem_mInterval_of_mem hx
  rw [mInterval_eq_Icc hS] at h
  exact h.2

theorem mMin_mem {S : Multiset ℝ} (hS : S ≠ 0) : mMin S ∈ S := by
  have hne : S.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hS
    exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
  simp only [mMin, hne, ↓reduceDIte]
  exact Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)

theorem mMax_mem {S : Multiset ℝ} (hS : S ≠ 0) : mMax S ∈ S := by
  have hne : S.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hS
    exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
  simp only [mMax, hne, ↓reduceDIte]
  exact Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)

theorem mRange_nonneg (S : Multiset ℝ) : 0 ≤ mRange S := by
  by_cases hS : S = 0
  · subst hS
    simp [mRange, mMin, mMax]
  · exact sub_nonneg.mpr (mMin_le_of_mem (mMax_mem hS))

theorem mRange_le_of_subset_Icc {S : Multiset ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ S, x ∈ Set.Icc a b) : mRange S ≤ b - a := by
  by_cases hS : S = 0
  · subst hS
    simp [mRange, mMin, mMax]
    linarith
  · have hmin := h (mMin S) (mMin_mem hS)
    have hmax := h (mMax S) (mMax_mem hS)
    simp only [mRange]
    linarith [hmin.1, hmax.2]

theorem abs_sub_le_mRange {S : Multiset ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    |x - y| ≤ mRange S := by
  have hx1 := mMin_le_of_mem hx
  have hx2 := le_mMax_of_mem hx
  have hy1 := mMin_le_of_mem hy
  have hy2 := le_mMax_of_mem hy
  simp only [mRange, abs_le]
  constructor <;> linarith

/-- **Definition 7 (`def:convergence-rate`, `main.tex:460-469`)**: convergence rate `ρ ∈ [0, 1]`
for a sequence of phase state multisets `V : ℕ → Multiset ℝ`. -/
structure HasConvergenceRate (V : ℕ → Multiset ℝ) (ρ : ℝ) : Prop where
  /-- Rate lies in `[0, 1]`. -/
  rate_mem : ρ ∈ Set.Icc (0 : ℝ) 1
  /-- Per-phase range contraction. -/
  step_le : ∀ p : ℕ, mRange (V (p + 1)) ≤ ρ * mRange (V p)

theorem mRange_le_pow_mul_of_hasConvergenceRate {V : ℕ → Multiset ℝ} {ρ : ℝ}
    (h : HasConvergenceRate V ρ) (p : ℕ) :
    mRange (V p) ≤ ρ ^ p * mRange (V 0) := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc mRange (V (p + 1)) ≤ ρ * mRange (V p) := h.step_le p
      _ ≤ ρ * (ρ ^ p * mRange (V 0)) := mul_le_mul_of_nonneg_left ih h.rate_mem.1
      _ = ρ ^ (p + 1) * mRange (V 0) := by rw [pow_succ']; ring

/-! ### Sorted Lists and Order Statistics on Multisets -/

/-- Canonical ascending sorted list of a multiset `S : Multiset ℝ`, built via
`Cslib.Distributed.ApproxAgreement.sortLE`. -/
noncomputable def mSort (S : Multiset ℝ) : List ℝ :=
  Quot.liftOn S sortLE fun xs ys h => by
    have h1 := sortLE_eq_mergeSort xs
    have h2 := sortLE_eq_mergeSort ys
    rw [h1, h2]
    have hperm := (List.mergeSort_perm xs (fun a b => decide (a ≤ b))).trans
      (h.trans (List.mergeSort_perm ys (fun a b => decide (a ≤ b))).symm)
    exact hperm.eq_of_sortedLE List.sortedLE_mergeSort List.sortedLE_mergeSort

theorem mSort_coe (xs : List ℝ) : mSort (Multiset.ofList xs) = sortLE xs := by
  simp [mSort]

theorem length_mSort (S : Multiset ℝ) : (mSort S).length = S.card := by
  induction S using Quot.inductionOn with
  | h xs =>
    change (sortLE xs).length = xs.length
    exact length_sortLE xs

theorem sortedLE_mSort (S : Multiset ℝ) : (mSort S).SortedLE := by
  induction S using Quot.inductionOn with
  | h xs =>
    change (sortLE xs).SortedLE
    rw [sortLE_eq_mergeSort]
    exact List.sortedLE_mergeSort

theorem ofList_mSort (S : Multiset ℝ) : Multiset.ofList (mSort S) = S := by
  induction S using Quot.inductionOn with
  | h xs =>
    change Multiset.ofList (sortLE xs) = Multiset.ofList xs
    rw [sortLE_eq_mergeSort]
    exact Quot.sound (List.mergeSort_perm xs _)

theorem mem_mSort {S : Multiset ℝ} {x : ℝ} : x ∈ mSort S ↔ x ∈ S := by
  rw [← Multiset.mem_coe, ofList_mSort]

theorem mSort_getElem_mono (S : Multiset ℝ) {i j : ℕ} (hi : i < (mSort S).length)
    (hj : j < (mSort S).length) (hij : i ≤ j) :
    (mSort S)[i] ≤ (mSort S)[j] :=
  (sortedLE_mSort S).getElem_le_getElem_of_le hij

theorem mSort_zero_eq_mMin {S : Multiset ℝ} (hS : 0 < (mSort S).length) :
    (mSort S)[0] = mMin S := by
  have hne : S ≠ 0 := by
    intro h
    rw [h, length_mSort] at hS
    simp at hS
  apply le_antisymm
  · have hm : mMin S ∈ mSort S := mem_mSort.mpr (mMin_mem hne)
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    rw [← heq]
    exact mSort_getElem_mono S hS hi (Nat.zero_le i)
  · exact mMin_le_of_mem (mem_mSort.mp (List.getElem_mem hS))

theorem mSort_last_eq_mMax {S : Multiset ℝ} (hS : 0 < (mSort S).length) :
    (mSort S)[(mSort S).length - 1] = mMax S := by
  have hne : S ≠ 0 := by
    intro h
    rw [h, length_mSort] at hS
    simp at hS
  apply le_antisymm
  · exact le_mMax_of_mem (mem_mSort.mp (List.getElem_mem (by omega)))
  · have hm : mMax S ∈ mSort S := mem_mSort.mpr (mMax_mem hne)
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
    rw [← heq]
    exact mSort_getElem_mono S hi (by omega) (by omega)

/-- Order-statistic lower bound: if at most `k` elements of `S` are strictly less than `v`,
then `(mSort S)[k] ≥ v` (for `k < S.card`). -/
theorem le_mSort_getElem_of_countP_lt {S : Multiset ℝ} {k : ℕ} {v : ℝ}
    (hk : k < (mSort S).length)
    (hlt : S.countP (fun x => x < v) ≤ k) :
    v ≤ (mSort S)[k] := by
  by_contra! hgt
  have hcount : k + 1 ≤ (mSort S).countP (fun x => decide (x < v)) := by
    have htake : ((mSort S).take (k + 1)).countP (fun x => decide (x < v)) = k + 1 := by
      rw [List.countP_eq_length.mpr, List.length_take]
      · omega
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [List.length_take] at hi
        simp only [List.getElem_take, decide_eq_true_eq]
        exact (mSort_getElem_mono S (by omega) hk (by omega)).trans_lt hgt
    have hsplit : (mSort S).countP (fun x => decide (x < v)) =
        ((mSort S).take (k + 1)).countP (fun x => decide (x < v)) +
        ((mSort S).drop (k + 1)).countP (fun x => decide (x < v)) := by
      rw [← List.countP_append, List.take_append_drop]
    omega
  have hEq : S.countP (fun x => x < v) = (mSort S).countP (fun x => decide (x < v)) := by
    conv_lhs => rw [← ofList_mSort S]
    simp [Multiset.coe_countP]
  omega

/-- Order-statistic upper bound: if at most `S.card - 1 - k` elements of `S` are strictly greater
than `v`, then `(mSort S)[k] ≤ v` (for `k < S.card`). -/
theorem mSort_getElem_le_of_countP_gt {S : Multiset ℝ} {k : ℕ} {v : ℝ}
    (hk : k < (mSort S).length)
    (hgt_cnt : S.countP (fun x => v < x) ≤ S.card - 1 - k) :
    (mSort S)[k] ≤ v := by
  by_contra! hlt
  have hlen : (mSort S).length = S.card := length_mSort S
  have hcount : S.card - k ≤ (mSort S).countP (fun x => decide (v < x)) := by
    have hdrop : ((mSort S).drop k).countP (fun x => decide (v < x)) = S.card - k := by
      rw [List.countP_eq_length.mpr, List.length_drop, hlen]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_drop] at hj
      simp only [List.getElem_drop, decide_eq_true_eq]
      exact hlt.trans_le (mSort_getElem_mono S hk (by omega) (Nat.le_add_right k j))
    have hsplit : (mSort S).countP (fun x => decide (v < x)) =
        ((mSort S).take k).countP (fun x => decide (v < x)) +
        ((mSort S).drop k).countP (fun x => decide (v < x)) := by
      rw [← List.countP_append, List.take_append_drop]
    omega
  have hEq : S.countP (fun x => v < x) = (mSort S).countP (fun x => decide (v < x)) := by
    conv_lhs => rw [← ofList_mSort S]
    simp [Multiset.coe_countP]
  omega

/-- At most `k` elements of `S` are strictly less than `(mSort S)[k]`. -/
theorem countP_lt_mSort_getElem_le (S : Multiset ℝ) {k : ℕ} (hk : k < (mSort S).length) :
    S.countP (fun x => x < (mSort S)[k]) ≤ k := by
  set w := (mSort S)[k]
  have hEq : S.countP (fun x => x < w) = (mSort S).countP (fun x => decide (x < w)) := by
    conv_lhs => rw [← ofList_mSort S]
    simp [Multiset.coe_countP]
  rw [hEq]
  have hsplit : (mSort S).countP (fun x => decide (x < w)) =
      ((mSort S).take k).countP (fun x => decide (x < w)) +
      ((mSort S).drop k).countP (fun x => decide (x < w)) := by
    rw [← List.countP_append, List.take_append_drop]
  have hdrop : ((mSort S).drop k).countP (fun x => decide (x < w)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_drop] at hj
    simp only [List.getElem_drop, decide_eq_true_eq, not_lt]
    exact mSort_getElem_mono S hk (by omega) (Nat.le_add_right k j)
  have htake : ((mSort S).take k).countP (fun x => decide (x < w)) ≤ k :=
    (List.countP_le_length).trans (List.length_take_le k (mSort S))
  omega

/-- At most `S.card - 1 - k` elements of `S` are strictly greater than `(mSort S)[k]`. -/
theorem countP_gt_mSort_getElem_le (S : Multiset ℝ) {k : ℕ} (hk : k < (mSort S).length) :
    S.countP (fun x => (mSort S)[k] < x) ≤ S.card - 1 - k := by
  have hlen : (mSort S).length = S.card := length_mSort S
  set w := (mSort S)[k]
  have hEq : S.countP (fun x => w < x) = (mSort S).countP (fun x => decide (w < x)) := by
    conv_lhs => rw [← ofList_mSort S]
    simp [Multiset.coe_countP]
  rw [hEq]
  have hsplit : (mSort S).countP (fun x => decide (w < x)) =
      ((mSort S).take (k + 1)).countP (fun x => decide (w < x)) +
      ((mSort S).drop (k + 1)).countP (fun x => decide (w < x)) := by
    rw [← List.countP_append, List.take_append_drop]
  have htake : ((mSort S).take (k + 1)).countP (fun x => decide (w < x)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hi
    simp only [List.getElem_take, decide_eq_true_eq, not_lt]
    exact mSort_getElem_mono S (by omega) hk (by omega)
  have hdrop : ((mSort S).drop (k + 1)).countP (fun x => decide (w < x)) ≤ S.card - 1 - k := by
    have := List.countP_le_length (l := (mSort S).drop (k + 1)) (p := fun x => decide (w < x))
    rw [List.length_drop, hlen] at this
    omega
  omega

/-- Submultiset order-statistic bounds: if `T ≤ S` has `m` elements (`1 ≤ m ≤ S.card`), then
`mMax T ≥ (mSort S)[m - 1]` and `mMin T ≤ (mSort S)[S.card - m]`. -/
theorem submultiset_mMin_mMax_bounds {S T : Multiset ℝ} (hTS : T ≤ S) (hm : 1 ≤ T.card) :
    (mSort S)[0]'(by rw [length_mSort]; have := Multiset.card_le_card hTS; omega) ≤ mMin T ∧
    (mSort S)[T.card - 1]'(by rw [length_mSort]; have := Multiset.card_le_card hTS; omega) ≤
      mMax T ∧
    mMin T ≤ (mSort S)[S.card - T.card]'(by
      rw [length_mSort]; have := Multiset.card_le_card hTS; omega) ∧
    mMax T ≤ (mSort S)[S.card - 1]'(by
      rw [length_mSort]; have := Multiset.card_le_card hTS; omega) := by
  have hcard : T.card ≤ S.card := Multiset.card_le_card hTS
  have hlenS : (mSort S).length = S.card := length_mSort S
  have hTne : T ≠ 0 := by
    intro h
    rw [h] at hm
    simp at hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mSort_zero_eq_mMin (by omega)]
    exact mMin_le_of_mem (Multiset.mem_of_le hTS (mMin_mem hTne))
  · by_contra! hlt
    have hcntT : T.countP (fun x => x < (mSort S)[T.card - 1]'(by omega)) = T.card := by
      rw [Multiset.countP_eq_card_filter, Multiset.filter_eq_self.mpr]
      intro x hx
      exact (le_mMax_of_mem hx).trans_lt hlt
    have hle := Multiset.countP_le_of_le (fun x => x < (mSort S)[T.card - 1]'(by omega)) hTS
    have hbound := countP_lt_mSort_getElem_le S (k := T.card - 1) (by omega)
    omega
  · by_contra! hgt
    have hcntT : T.countP (fun x => (mSort S)[S.card - T.card]'(by omega) < x) = T.card := by
      rw [Multiset.countP_eq_card_filter, Multiset.filter_eq_self.mpr]
      intro x hx
      exact hgt.trans_le (mMin_le_of_mem hx)
    have hle := Multiset.countP_le_of_le
      (fun x => (mSort S)[S.card - T.card]'(by omega) < x) hTS
    have hbound := countP_gt_mSort_getElem_le S (k := S.card - T.card) (by omega)
    omega
  · have hlast : (mSort S)[S.card - 1]'(by omega) = mMax S := by
      simpa [hlenS] using mSort_last_eq_mMax (S := S) (by omega)
    rw [hlast]
    exact le_mMax_of_mem (Multiset.mem_of_le hTS (mMax_mem hTne))

end Papers.arxiv_2405_03017
