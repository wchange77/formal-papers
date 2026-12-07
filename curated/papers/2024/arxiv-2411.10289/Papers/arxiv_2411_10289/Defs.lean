module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernadette Charron-Bost, Louis Penet de
   Monterno, "Clock Synchronization Is Almost Impossible with Bounded Memory", arXiv:2411.10289,
   https://arxiv.org/abs/2411.10289. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computing Model and Clock Synchronization Problem

This module formalizes Section 2 (Preliminaries) and the dynamic-diameter definitions of Section 4
of Bernadette Charron-Bost and Louis Penet de Monterno, *Clock Synchronization Is Almost Impossible
with Bounded Memory* (`arXiv:2411.10289`).

## Main definitions

* `NonemptyMultiset`: finite non-empty multisets over a message alphabet $\mathcal{M}^\oplus$.
* `Algorithm`: deterministic round-based distributed algorithms
  $(\mathcal{Q}, \mathcal{Q}_0, \mathcal{M}, \sigma, \tau, C)$ with local integer clocks.
* `Algorithm.IsSelfStabilizing`: self-stabilizing algorithms ($\mathcal{Q}_0 = \mathcal{Q}$).
* `DynamicGraph`, `digraphComp`, `intervalProd`, `HasDynamicDiameterBound`,
  `HasFiniteDynamicDiameter`: dynamic directed graphs, graph products $\mathbb{G}(t:t')$, and
  finite dynamic diameter.
* `StartSchedule`, `StartSchedule.synchronous`, `IsDiffusiveStart`, `effectiveGraph`: activation
  schedules, diffusive starts, and passive-node-isolated communication graphs.
* `exec`, `SynchronizedFrom`, `AchievesSync`: deterministic executions and mod-$P$ clock
  synchronization.
* `SolvesStaticSync`, `SolvesStaticSymSync`, `SolvesStaticSyncLe`, `SolvesDynamicDiffusiveSync`,
  `SolvesDynamicSync`, `SolvesDynamicDiffusiveSyncLe`, `SolvesDynamicSyncLe`: network-class
  solvability predicates.

## Main results

* `not_synchronizedFrom_of_shifted`, `not_achievesSync_of_frequently_shifted`: fundamental
  synchronization impossibility lemmas from shifted state equalities $s_i(t+1) = s_j(t)$.
* `hasFiniteDynamicDiameter_ofStatic_iff`: equivalence between strong connectivity of a static
  reflexive directed graph and finite dynamic diameter.
-/

public section

namespace Papers.arxiv_2411_10289

/-! ### Non-empty finite multisets and distributed algorithms -/

/-- The type $\mathcal{M}^\oplus$ of non-empty finite multisets over a message type `M`. -/
@[ext]
structure NonemptyMultiset (M : Type*) where
  /-- The underlying finite multiset. -/
  val : Multiset M
  /-- Non-emptiness witness. -/
  ne_zero : val ≠ 0

/-- Construct a singleton non-empty multiset. -/
def NonemptyMultiset.singleton {M : Type*} (m : M) : NonemptyMultiset M :=
  ⟨{m}, Multiset.singleton_ne_zero m⟩

@[simp]
theorem NonemptyMultiset.singleton_val {M : Type*} (m : M) :
    (NonemptyMultiset.singleton m).val = {m} := by rfl

/-- Construct a two-element non-empty multiset. -/
def NonemptyMultiset.pair {M : Type*} (m₁ m₂ : M) : NonemptyMultiset M :=
  ⟨{m₁, m₂}, by simp⟩

@[simp]
theorem NonemptyMultiset.pair_val {M : Type*} (m₁ m₂ : M) :
    (NonemptyMultiset.pair m₁ m₂).val = {m₁, m₂} := by rfl

/-- Construct a three-element non-empty multiset. -/
def NonemptyMultiset.triple {M : Type*} (m₁ m₂ m₃ : M) : NonemptyMultiset M :=
  ⟨{m₁, m₂, m₃}, by simp⟩

@[simp]
theorem NonemptyMultiset.triple_val {M : Type*} (m₁ m₂ m₃ : M) :
    (NonemptyMultiset.triple m₁ m₂ m₃).val = {m₁, m₂, m₃} := by rfl

/-- A deterministic round-based distributed clock synchronization algorithm
$(\mathcal{Q}, \mathcal{Q}_0, \mathcal{M}, \sigma, \tau)$ equipped with a local integer clock
$C : \mathcal{Q} \to \mathbb{Z}$. -/
structure Algorithm (Q M : Type*) where
  /-- Non-empty set $\mathcal{Q}_0 \subseteq \mathcal{Q}$ of initial states. -/
  initStates : Set Q
  /-- Witness that $\mathcal{Q}_0$ is non-empty. -/
  initStates_nonempty : initStates.Nonempty
  /-- Sending function $\sigma : \mathcal{Q} \to \mathcal{M}$. -/
  send : Q → M
  /-- Transition function $\tau : \mathcal{Q} \times \mathcal{M}^\oplus \to \mathcal{Q}$. -/
  trans : Q → NonemptyMultiset M → Q
  /-- Local integer clock readout $C : \mathcal{Q} \to \mathbb{Z}$. -/
  clock : Q → ℤ

/-- Every algorithm has a non-empty state space $\mathcal{Q}$. -/
theorem Algorithm.nonempty_state {Q M : Type*} (alg : Algorithm Q M) : Nonempty Q :=
  let ⟨q, _⟩ := alg.initStates_nonempty
  ⟨q⟩

/-- Every algorithm has a non-empty message alphabet $\mathcal{M}$. -/
theorem Algorithm.nonempty_msg {Q M : Type*} (alg : Algorithm Q M) : Nonempty M :=
  let ⟨q, _⟩ := alg.initStates_nonempty
  ⟨alg.send q⟩

/-- An algorithm is *self-stabilizing* if every state is a valid initial state
($\mathcal{Q}_0 = \mathcal{Q}$). -/
@[expose]
def Algorithm.IsSelfStabilizing {Q M : Type*} (alg : Algorithm Q M) : Prop :=
  alg.initStates = Set.univ

theorem Algorithm.mem_initStates_of_isSelfStabilizing {Q M : Type*} {alg : Algorithm Q M}
    (hss : alg.IsSelfStabilizing) (q : Q) : q ∈ alg.initStates := by
  rw [hss]
  trivial

/-! ### Directed graphs, graph products, and dynamic graphs -/

/-- A directed graph is strongly connected if every vertex can reach every other vertex via a
directed walk. -/
@[expose]
def IsStronglyConnected {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen G.Adj u v

/-- A directed graph is symmetric (bidirectional) if $(i, j) \in E \implies (j, i) \in E$. -/
@[expose]
def IsSymmetric {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v : V, G.Adj u v → G.Adj v u

/-- A directed graph is reflexive if every node has a self-loop. -/
@[expose]
def IsReflexive {V : Type*} (G : Digraph V) : Prop :=
  ∀ u : V, G.Adj u u

/-- The product $G_1 \circ G_2$ of two directed graphs on the same vertex set:
$(i, j)$ is an arc iff $\exists k, (i, k) \in E_1 \land (k, j) \in E_2$. -/
def digraphComp {V : Type*} (G₁ G₂ : Digraph V) : Digraph V where
  Adj i j := ∃ k, G₁.Adj i k ∧ G₂.Adj k j

theorem digraphComp_adj {V : Type*} (G₁ G₂ : Digraph V) (i j : V) :
    (digraphComp G₁ G₂).Adj i j ↔ ∃ k, G₁.Adj i k ∧ G₂.Adj k j := by rfl

/-- The identity (diagonal) directed graph on `V`. -/
def idDigraph (V : Type*) : Digraph V where
  Adj i j := i = j

@[simp]
theorem idDigraph_adj {V : Type*} (i j : V) : (idDigraph V).Adj i j ↔ i = j := by rfl

/-- Product of `d` consecutive graphs `G start ∘ G (start + 1) ∘ ⋯ ∘ G (start + d - 1)`.
For `d ≥ 1` and `start = t + 1`, this equals $\mathbb{G}(t+1 : t+d)$. -/
def intervalProd {V : Type*} (G : ℕ → Digraph V) (start : ℕ) : ℕ → Digraph V
  | 0 => idDigraph V
  | d + 1 => digraphComp (intervalProd G start d) (G (start + d))

@[simp]
theorem intervalProd_zero {V : Type*} (G : ℕ → Digraph V) (start : ℕ) :
    intervalProd G start 0 = idDigraph V := by rfl

@[simp]
theorem intervalProd_succ {V : Type*} (G : ℕ → Digraph V) (start d : ℕ) :
    intervalProd G start (d + 1) = digraphComp (intervalProd G start d) (G (start + d)) := by rfl

theorem intervalProd_one_adj {V : Type*} (G : ℕ → Digraph V) (start : ℕ) (i j : V) :
    (intervalProd G start 1).Adj i j ↔ (G start).Adj i j := by
  simp [intervalProd, digraphComp]

theorem intervalProd_add_adj {V : Type*} (G : ℕ → Digraph V) (start a b : ℕ) (i j : V) :
    (intervalProd G start (a + b)).Adj i j ↔
      (digraphComp (intervalProd G start a) (intervalProd G (start + a) b)).Adj i j := by
  induction b generalizing j with
  | zero =>
    simp [intervalProd, digraphComp_adj]
  | succ b ih =>
    rw [← Nat.add_assoc, intervalProd_succ, digraphComp_adj]
    constructor
    · rintro ⟨k, hk, hkj⟩
      rw [ih] at hk
      rcases hk with ⟨m, him, hmk⟩
      refine ⟨m, him, ?_⟩
      rw [intervalProd_succ, digraphComp_adj]
      exact ⟨k, hmk, by simpa [Nat.add_assoc] using hkj⟩
    · rintro ⟨m, him, hmj⟩
      rw [intervalProd_succ, digraphComp_adj] at hmj
      rcases hmj with ⟨k, hmk, hkj⟩
      refine ⟨k, ?_, by simpa [Nat.add_assoc] using hkj⟩
      rw [ih]
      exact ⟨m, him, hmk⟩

theorem intervalProd_selfLoop {V : Type*} (G : ℕ → Digraph V)
    (hrefl : ∀ t, 1 ≤ t → ∀ i, (G t).Adj i i) {start : ℕ} (hs : 1 ≤ start) (d : ℕ) (i : V) :
    (intervalProd G start d).Adj i i := by
  induction d with
  | zero => simp
  | succ d ih =>
    exact ⟨i, ih, hrefl (start + d) (by omega) i⟩

theorem intervalProd_step {V : Type*} (G : ℕ → Digraph V)
    (hrefl : ∀ t, 1 ≤ t → ∀ i, (G t).Adj i i) {start d r : ℕ} (hs : 1 ≤ start) (hr : r < d)
    {i j : V} (hadj : (G (start + r)).Adj i j) :
    (intervalProd G start d).Adj i j := by
  have hsplit : d = r + (1 + (d - r - 1)) := by omega
  rw [hsplit, intervalProd_add_adj, digraphComp_adj]
  refine ⟨i, intervalProd_selfLoop G hrefl hs r i, ?_⟩
  rw [intervalProd_add_adj, digraphComp_adj]
  refine ⟨j, ?_, intervalProd_selfLoop G hrefl (by omega) (d - r - 1) j⟩
  exact ⟨i, rfl, by simpa using hadj⟩

/-- A dynamic network on `[n]` is an infinite sequence of reflexive directed graphs
$\mathbb{G} = (\mathbb{G}(t))_{t \ge 1}$ representing active-node communication links. -/
structure DynamicGraph (n : ℕ) where
  /-- Communication graph at round `t` (for `t ≥ 1`). -/
  graph : ℕ → Digraph (Fin n)
  /-- Every active node has a self-loop in every round `t ≥ 1`. -/
  selfLoop : ∀ t : ℕ, 1 ≤ t → ∀ i : Fin n, (graph t).Adj i i

/-- View a static reflexive directed graph as a constant dynamic graph. -/
def DynamicGraph.ofStatic {n : ℕ} (G : Digraph (Fin n)) (hrefl : IsReflexive G) :
    DynamicGraph n where
  graph _ := G
  selfLoop _ _ i := hrefl i

@[simp]
theorem DynamicGraph.ofStatic_graph {n : ℕ} (G : Digraph (Fin n)) (hrefl : IsReflexive G)
    (t : ℕ) : (DynamicGraph.ofStatic G hrefl).graph t = G := by rfl

/-- `d > 0` is an upper bound on the dynamic diameter of `G` if every pair `(i, j)` is an arc of
$\mathbb{G}(t+1 : t+d)$ for every $t \in \mathbb{N}$. -/
@[expose]
def HasDynamicDiameterBound {n : ℕ} (G : DynamicGraph n) (d : ℕ) : Prop :=
  0 < d ∧ ∀ t : ℕ, ∀ i j : Fin n, (intervalProd G.graph (t + 1) d).Adj i j

/-- `G` has finite dynamic diameter if the set in the definition of $D(\mathbb{G})$ is
non-empty. -/
@[expose]
def HasFiniteDynamicDiameter {n : ℕ} (G : DynamicGraph n) : Prop :=
  ∃ d : ℕ, HasDynamicDiameterBound G d

private theorem reflTransGen_of_intervalProd_static {n : ℕ} (G : Digraph (Fin n))
    (hrefl : IsReflexive G) (s d : ℕ) {i j : Fin n}
    (h : (intervalProd (DynamicGraph.ofStatic G hrefl).graph s d).Adj i j) :
    Relation.ReflTransGen G.Adj i j := by
  induction d generalizing j with
  | zero =>
    simp only [intervalProd_zero, idDigraph_adj] at h
    subst h
    exact .refl
  | succ d ih =>
    rcases h with ⟨k, hk, hkj⟩
    exact (ih hk).tail hkj

private theorem intervalProd_static_of_reflTransGen {n : ℕ} (G : Digraph (Fin n))
    (hrefl : IsReflexive G) (s : ℕ) {i j : Fin n} (h : Relation.ReflTransGen G.Adj i j) :
    ∃ d : ℕ, (intervalProd (DynamicGraph.ofStatic G hrefl).graph s d).Adj i j := by
  induction h with
  | refl =>
    exact ⟨0, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨d + 1, ⟨b, hd, hbc⟩⟩

private theorem intervalProd_static_mono {n : ℕ} (G : Digraph (Fin n)) (hrefl : IsReflexive G)
    (s : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {i j : Fin n}
    (h : (intervalProd (DynamicGraph.ofStatic G hrefl).graph s d₁).Adj i j) :
    (intervalProd (DynamicGraph.ofStatic G hrefl).graph s d₂).Adj i j := by
  have hsub : d₂ = d₁ + (d₂ - d₁) := by omega
  rw [hsub, intervalProd_add_adj, digraphComp_adj]
  refine ⟨j, h, ?_⟩
  clear h hsub hd
  induction (d₂ - d₁) with
  | zero => rfl
  | succ k ih => exact ⟨j, ih, hrefl j⟩

/-- A static reflexive directed graph on `[n]` is strongly connected iff its constant dynamic graph
has finite dynamic diameter. -/
theorem hasFiniteDynamicDiameter_ofStatic_iff {n : ℕ} (G : Digraph (Fin n))
    (hrefl : IsReflexive G) :
    HasFiniteDynamicDiameter (DynamicGraph.ofStatic G hrefl) ↔ IsStronglyConnected G := by
  constructor
  · rintro ⟨d, _, hd⟩ u v
    exact reflTransGen_of_intervalProd_static G hrefl 1 d (hd 0 u v)
  · intro hsc
    classical
    have hex : ∀ p : Fin n × Fin n,
        ∃ d, (intervalProd (DynamicGraph.ofStatic G hrefl).graph 1 d).Adj p.1 p.2 :=
      fun p => intervalProd_static_of_reflTransGen G hrefl 1 (hsc p.1 p.2)
    choose f hf using hex
    let D : ℕ := max 1 (Finset.univ.sup f)
    refine ⟨D, by positivity, fun t u v => ?_⟩
    have hD : f (u, v) ≤ D := le_trans (Finset.le_sup (Finset.mem_univ (u, v))) (le_max_right _ _)
    have h1 := intervalProd_static_mono G hrefl 1 hD (hf (u, v))
    have heq : ∀ s d, intervalProd (DynamicGraph.ofStatic G hrefl).graph s d =
        intervalProd (DynamicGraph.ofStatic G hrefl).graph 1 d := by
      intro s d
      induction d with
      | zero => rfl
      | succ d ih =>
        ext a b
        simp [intervalProd_succ, ih]
    rw [heq (t + 1) D]
    exact h1

/-! ### Start schedules, diffusive starts, and executions -/

/-- An activation schedule specifying the round $t_i \ge 1$ in which each node $i \in [n]$
becomes active. -/
structure StartSchedule (n : ℕ) where
  /-- The activation round $t_i$ of node $i$. -/
  activationTime : Fin n → ℕ
  /-- Every node becomes active at some round $t_i \ge 1$. -/
  pos : ∀ i : Fin n, 1 ≤ activationTime i

/-- The synchronous start schedule where all nodes become active in round 1. -/
def StartSchedule.synchronous (n : ℕ) : StartSchedule n where
  activationTime _ := 1
  pos _ := le_rfl

@[simp]
theorem StartSchedule.synchronous_activationTime (n : ℕ) (i : Fin n) :
    (StartSchedule.synchronous n).activationTime i = 1 := by rfl

/-- A start schedule is *diffusive* on a dynamic graph `G` if whenever an active node `i` has an
outgoing arc `(i, j)` in round `t ≥ 1`, node `j` is active by round `t + 1`. -/
@[expose]
def IsDiffusiveStart {n : ℕ} (G : DynamicGraph n) (sched : StartSchedule n) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ i j : Fin n,
    (G.graph t).Adj i j → sched.activationTime i ≤ t → sched.activationTime j ≤ t + 1

theorem isDiffusiveStart_synchronous {n : ℕ} (G : DynamicGraph n) :
    IsDiffusiveStart G (StartSchedule.synchronous n) := by
  intro t _ _ _ _ _
  simp

/-- The effective communication graph at round `t`, where passive nodes ($t < t_i$) are isolated
and edges only occur between active nodes. -/
def effectiveGraph {n : ℕ} (G : DynamicGraph n) (sched : StartSchedule n) (t : ℕ) :
    Digraph (Fin n) where
  Adj i j := sched.activationTime i ≤ t ∧ sched.activationTime j ≤ t ∧ (G.graph t).Adj i j

theorem effectiveGraph_adj {n : ℕ} (G : DynamicGraph n) (sched : StartSchedule n) (t : ℕ)
    (i j : Fin n) :
    (effectiveGraph G sched t).Adj i j ↔
      sched.activationTime i ≤ t ∧ sched.activationTime j ≤ t ∧ (G.graph t).Adj i j := by rfl

theorem effectiveGraph_synchronous {n : ℕ} (G : DynamicGraph n) {t : ℕ} (ht : 1 ≤ t) :
    effectiveGraph G (StartSchedule.synchronous n) t = G.graph t := by
  ext i j
  simp [effectiveGraph_adj, ht]

/-- Incoming neighbors of node `i` in the effective communication graph at round `t`. -/
noncomputable def inNeighbors {n : ℕ} (G : DynamicGraph n) (sched : StartSchedule n) (t : ℕ)
    (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => (effectiveGraph G sched t).Adj j i)

theorem mem_inNeighbors {n : ℕ} (G : DynamicGraph n) (sched : StartSchedule n) (t : ℕ)
    (i j : Fin n) :
    j ∈ inNeighbors G sched t i ↔ (effectiveGraph G sched t).Adj j i := by
  classical
  simp [inNeighbors]

theorem self_mem_inNeighbors {n : ℕ} (G : DynamicGraph n) (sched : StartSchedule n) {t : ℕ}
    {i : Fin n} (hact : sched.activationTime i ≤ t) :
    i ∈ inNeighbors G sched t i := by
  rw [mem_inNeighbors, effectiveGraph_adj]
  exact ⟨hact, hact, G.selfLoop t (le_trans (sched.pos i) hact) i⟩

/-- The non-empty multiset of messages received by an active node `i` at round `t`. -/
noncomputable def receivedMsgs {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : DynamicGraph n)
    (sched : StartSchedule n) (t : ℕ) (state : Fin n → Q) (i : Fin n)
    (hact : sched.activationTime i ≤ t) : NonemptyMultiset M where
  val := (inNeighbors G sched t i).val.map (fun j => alg.send (state j))
  ne_zero := by
    have hi : i ∈ (inNeighbors G sched t i).val := self_mem_inNeighbors G sched hact
    intro hzero
    have hmem : alg.send (state i) ∈
        (inNeighbors G sched t i).val.map (fun j => alg.send (state j)) :=
      Multiset.mem_map_of_mem _ hi
    rw [hzero] at hmem
    exact Multiset.notMem_zero _ hmem

theorem receivedMsgs_val {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : DynamicGraph n)
    (sched : StartSchedule n) (t : ℕ) (state : Fin n → Q) (i : Fin n)
    (hact : sched.activationTime i ≤ t) :
    (receivedMsgs alg G sched t state i hact).val =
      (inNeighbors G sched t i).val.map (fun j => alg.send (state j)) := by rfl

/-- Deterministic execution `s_i(t)` of `alg` in dynamic graph `G` with start schedule `sched`
and initial configuration `init`. `exec ... 0 i = init i`, and `exec ... t i` is the state of node
`i` at the end of round `t`. -/
noncomputable def exec {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : DynamicGraph n)
    (sched : StartSchedule n) (init : Fin n → Q) : ℕ → Fin n → Q
  | 0, i => init i
  | t + 1, i =>
      if h : sched.activationTime i ≤ t + 1 then
        alg.trans (exec alg G sched init t i)
          (receivedMsgs alg G sched (t + 1) (exec alg G sched init t) i h)
      else
        exec alg G sched init t i

@[simp]
theorem exec_zero {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : DynamicGraph n)
    (sched : StartSchedule n) (init : Fin n → Q) (i : Fin n) :
    exec alg G sched init 0 i = init i := by rfl

theorem exec_succ_active {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : DynamicGraph n)
    (sched : StartSchedule n) (init : Fin n → Q) (t : ℕ) (i : Fin n)
    (hact : sched.activationTime i ≤ t + 1) :
    exec alg G sched init (t + 1) i =
      alg.trans (exec alg G sched init t i)
        (receivedMsgs alg G sched (t + 1) (exec alg G sched init t) i hact) := by
  simp [exec, hact]

theorem exec_succ_passive {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : DynamicGraph n)
    (sched : StartSchedule n) (init : Fin n → Q) (t : ℕ) (i : Fin n)
    (hpass : t + 1 < sched.activationTime i) :
    exec alg G sched init (t + 1) i = exec alg G sched init t i := by
  have hnot : ¬ sched.activationTime i ≤ t + 1 := by omega
  simp [exec, hnot]

theorem exec_eq_init_of_lt_activationTime {Q M : Type*} {n : ℕ} (alg : Algorithm Q M)
    (G : DynamicGraph n) (sched : StartSchedule n) (init : Fin n → Q) {t : ℕ} {i : Fin n}
    (ht : t < sched.activationTime i) :
    exec alg G sched init t i = init i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [exec_succ_passive alg G sched init t i ht, ih (by omega)]

/-- Execution of `alg` in a static reflexive directed graph `G` with synchronous starts. -/
noncomputable abbrev staticExec {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : Digraph (Fin n))
    (hrefl : IsReflexive G) (init : Fin n → Q) : ℕ → Fin n → Q :=
  exec alg (DynamicGraph.ofStatic G hrefl) (StartSchedule.synchronous n) init

theorem staticExec_zero {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : Digraph (Fin n))
    (hrefl : IsReflexive G) (init : Fin n → Q) (i : Fin n) :
    staticExec alg G hrefl init 0 i = init i :=
  exec_zero alg (DynamicGraph.ofStatic G hrefl) (StartSchedule.synchronous n) init i

theorem staticExec_succ {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : Digraph (Fin n))
    (hrefl : IsReflexive G) (init : Fin n → Q) (t : ℕ) (i : Fin n) :
    staticExec alg G hrefl init (t + 1) i =
      alg.trans (staticExec alg G hrefl init t i)
        (receivedMsgs alg (DynamicGraph.ofStatic G hrefl) (StartSchedule.synchronous n)
          (t + 1) (staticExec alg G hrefl init t) i (by simp)) :=
  exec_succ_active alg (DynamicGraph.ofStatic G hrefl) (StartSchedule.synchronous n) init t i
    (by simp)

theorem receivedMsgs_eq_of_inNeighbors_eq {Q M : Type*} {n : ℕ} (alg : Algorithm Q M)
    (G : DynamicGraph n) (sched : StartSchedule n) (t : ℕ) (state : Fin n → Q) (i : Fin n)
    (hact : sched.activationTime i ≤ t) {S : Finset (Fin n)}
    (hS : inNeighbors G sched t i = S) :
    (receivedMsgs alg G sched t state i hact).val =
      S.val.map (fun j => alg.send (state j)) := by
  rw [receivedMsgs_val, hS]

theorem receivedMsgs_singleton {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : DynamicGraph n)
    (sched : StartSchedule n) (t : ℕ) (state : Fin n → Q) (i : Fin n)
    (hact : sched.activationTime i ≤ t) (hS : inNeighbors G sched t i = {i}) :
    receivedMsgs alg G sched t state i hact = NonemptyMultiset.singleton (alg.send (state i)) := by
  ext
  rw [receivedMsgs_eq_of_inNeighbors_eq alg G sched t state i hact hS]
  simp

theorem receivedMsgs_pair {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : DynamicGraph n)
    (sched : StartSchedule n) (t : ℕ) (state : Fin n → Q) (i j : Fin n)
    (hact : sched.activationTime i ≤ t) (hne : i ≠ j)
    (hS : inNeighbors G sched t i = {i, j}) :
    receivedMsgs alg G sched t state i hact =
      NonemptyMultiset.pair (alg.send (state i)) (alg.send (state j)) := by
  ext
  rw [receivedMsgs_eq_of_inNeighbors_eq alg G sched t state i hact hS]
  have h1 : i ∉ ({j} : Finset (Fin n)) := by simp [hne]
  have hval : ({i, j} : Finset (Fin n)).val = {i, j} := by
    rw [Finset.insert_val_of_notMem h1]
    rfl
  rw [hval]
  simp

theorem receivedMsgs_triple {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (G : DynamicGraph n)
    (sched : StartSchedule n) (t : ℕ) (state : Fin n → Q) (i j k : Fin n)
    (hact : sched.activationTime i ≤ t) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hS : inNeighbors G sched t i = {i, j, k}) :
    receivedMsgs alg G sched t state i hact =
      NonemptyMultiset.triple (alg.send (state i)) (alg.send (state j)) (alg.send (state k)) := by
  ext
  rw [receivedMsgs_eq_of_inNeighbors_eq alg G sched t state i hact hS]
  have h1 : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
  have h2 : j ∉ ({k} : Finset (Fin n)) := by simp [hjk]
  have hval : ({i, j, k} : Finset (Fin n)).val = {i, j, k} := by
    rw [Finset.insert_val_of_notMem h1, Finset.insert_val_of_notMem h2]
    rfl
  rw [hval]
  simp

/-! ### Mod-P clock synchronization and network classes -/

/-- An execution `s` is mod-`P` synchronized from round `t₀` onward if there exists `c : ℤ` such
that `C_i(t) ≡ t + c (mod P)` for all `t ≥ t₀` and all `i ∈ [n]`. -/
@[expose]
def SynchronizedFrom {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (P : ℕ)
    (s : ℕ → Fin n → Q) (t₀ : ℕ) : Prop :=
  ∃ c : ℤ, ∀ t ≥ t₀, ∀ i : Fin n, alg.clock (s t i) ≡ (t : ℤ) + c [ZMOD (P : ℤ)]

/-- An execution achieves mod-`P` synchronization if it is synchronized from some round `t₀`. -/
@[expose]
def AchievesSync {Q M : Type*} {n : ℕ} (alg : Algorithm Q M) (P : ℕ)
    (s : ℕ → Fin n → Q) : Prop :=
  ∃ t₀ : ℕ, SynchronizedFrom alg P s t₀

/-- Fundamental contradiction lemma: if `1 < P` and at some round `t ≥ t₀` we have
`s (t + 1) i = s t j`, then `s` cannot be mod-`P` synchronized from `t₀`. -/
theorem not_synchronizedFrom_of_shifted {Q M : Type*} {n : ℕ} {alg : Algorithm Q M} {P : ℕ}
    (hP : 1 < P) {s : ℕ → Fin n → Q} {t₀ t : ℕ} (ht : t₀ ≤ t) {i j : Fin n}
    (heq : s (t + 1) i = s t j) :
    ¬ SynchronizedFrom alg P s t₀ := by
  rintro ⟨c, hc⟩
  have h1 : alg.clock (s (t + 1) i) ≡ ((t + 1 : ℕ) : ℤ) + c [ZMOD (P : ℤ)] :=
    hc (t + 1) (by omega) i
  have h2 : alg.clock (s t j) ≡ (t : ℤ) + c [ZMOD (P : ℤ)] :=
    hc t ht j
  rw [heq] at h1
  have h3 : ((t + 1 : ℕ) : ℤ) + c ≡ (t : ℤ) + c [ZMOD (P : ℤ)] := h1.symm.trans h2
  have hdvd : (P : ℤ) ∣ (((t : ℤ) + c) - (((t + 1 : ℕ) : ℤ) + c)) :=
    Int.modEq_iff_dvd.mp h3
  have hsub : ((t : ℤ) + c) - (((t + 1 : ℕ) : ℤ) + c) = -1 := by
    push_cast
    ring
  rw [hsub, dvd_neg] at hdvd
  have hle : (P : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
  omega

/-- If `s (t + 1) i = s t j` occurs at arbitrarily large rounds `t`, then `s` never achieves
mod-`P` synchronization for `1 < P`. -/
theorem not_achievesSync_of_frequently_shifted {Q M : Type*} {n : ℕ} {alg : Algorithm Q M} {P : ℕ}
    (hP : 1 < P) {s : ℕ → Fin n → Q} {i j : Fin n}
    (hfreq : ∀ t₀ : ℕ, ∃ t ≥ t₀, s (t + 1) i = s t j) :
    ¬ AchievesSync alg P s := by
  rintro ⟨t₀, ht₀⟩
  obtain ⟨t, ht, heq⟩ := hfreq t₀
  exact not_synchronizedFrom_of_shifted hP ht heq ht₀

/-- A constant node state prevents mod-`P` synchronization for `1 < P`. -/
theorem not_achievesSync_of_const {Q M : Type*} {n : ℕ} {alg : Algorithm Q M} {P : ℕ}
    (hP : 1 < P) {s : ℕ → Fin n → Q} {i : Fin n} {q : Q}
    (hconst : ∀ t : ℕ, s t i = q) :
    ¬ AchievesSync alg P s := by
  refine not_achievesSync_of_frequently_shifted hP (i := i) (j := i) (fun t₀ => ⟨t₀, le_rfl, ?_⟩)
  rw [hconst, hconst]

/-- `alg` solves mod-`P` synchronization in $\mathcal{C}^*$ (all static strongly connected
networks of arbitrary positive size, with synchronous starts). -/
@[expose]
def SolvesStaticSync {Q M : Type*} (alg : Algorithm Q M) (P : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : Digraph (Fin n)) (hrefl : IsReflexive G),
    IsStronglyConnected G →
    ∀ (init : Fin n → Q), (∀ i, init i ∈ alg.initStates) →
      AchievesSync alg P (staticExec alg G hrefl init)

/-- `alg` solves mod-`P` synchronization in $\mathcal{C}^*_{\mathrm{sym}}$ (all static strongly
connected networks with symmetric/bidirectional links, with synchronous starts). -/
@[expose]
def SolvesStaticSymSync {Q M : Type*} (alg : Algorithm Q M) (P : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : Digraph (Fin n)) (hrefl : IsReflexive G),
    IsStronglyConnected G → IsSymmetric G →
    ∀ (init : Fin n → Q), (∀ i, init i ∈ alg.initStates) →
      AchievesSync alg P (staticExec alg G hrefl init)

/-- `alg` solves mod-`P` synchronization in $\mathcal{C}^*_{\le n}$ (all static strongly connected
networks with at most `n` nodes, with synchronous starts). -/
@[expose]
def SolvesStaticSyncLe {Q M : Type*} (alg : Algorithm Q M) (P n : ℕ) : Prop :=
  ∀ (m : ℕ), 0 < m → m ≤ n → ∀ (G : Digraph (Fin m)) (hrefl : IsReflexive G),
    IsStronglyConnected G →
    ∀ (init : Fin m → Q), (∀ i, init i ∈ alg.initStates) →
      AchievesSync alg P (staticExec alg G hrefl init)

/-- `alg` solves mod-`P` synchronization in the class of dynamic networks with finite dynamic
diameter under diffusive starts. -/
@[expose]
def SolvesDynamicDiffusiveSync {Q M : Type*} (alg : Algorithm Q M) (P : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : DynamicGraph n) (sched : StartSchedule n),
    HasFiniteDynamicDiameter G → IsDiffusiveStart G sched →
    ∀ (init : Fin n → Q), (∀ i, init i ∈ alg.initStates) →
      AchievesSync alg P (exec alg G sched init)

/-- `alg` solves mod-`P` synchronization in the class $\mathcal{C}$ of dynamic networks with
finite dynamic diameter under arbitrary asynchronous starts. -/
@[expose]
def SolvesDynamicSync {Q M : Type*} (alg : Algorithm Q M) (P : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (G : DynamicGraph n) (sched : StartSchedule n),
    HasFiniteDynamicDiameter G →
    ∀ (init : Fin n → Q), (∀ i, init i ∈ alg.initStates) →
      AchievesSync alg P (exec alg G sched init)

/-- `alg` solves mod-`P` synchronization in $\mathcal{C}_{\le n}$ under diffusive starts. -/
@[expose]
def SolvesDynamicDiffusiveSyncLe {Q M : Type*} (alg : Algorithm Q M) (P n : ℕ) : Prop :=
  ∀ (m : ℕ), 0 < m → m ≤ n → ∀ (G : DynamicGraph m) (sched : StartSchedule m),
    HasFiniteDynamicDiameter G → IsDiffusiveStart G sched →
    ∀ (init : Fin m → Q), (∀ i, init i ∈ alg.initStates) →
      AchievesSync alg P (exec alg G sched init)

/-- `alg` solves mod-`P` synchronization in $\mathcal{C}_{\le n}$ under arbitrary asynchronous
starts. -/
@[expose]
def SolvesDynamicSyncLe {Q M : Type*} (alg : Algorithm Q M) (P n : ℕ) : Prop :=
  ∀ (m : ℕ), 0 < m → m ≤ n → ∀ (G : DynamicGraph m) (sched : StartSchedule m),
    HasFiniteDynamicDiameter G →
    ∀ (init : Fin m → Q), (∀ i, init i ∈ alg.initStates) →
      AchievesSync alg P (exec alg G sched init)

theorem solvesStaticSymSync_of_solvesStaticSync {Q M : Type*} {alg : Algorithm Q M} {P : ℕ}
    (h : SolvesStaticSync alg P) : SolvesStaticSymSync alg P :=
  fun n hn G hrefl hsc _ init hinit => h n hn G hrefl hsc init hinit

theorem solvesDynamicDiffusiveSync_of_solvesDynamicSync {Q M : Type*} {alg : Algorithm Q M}
    {P : ℕ} (h : SolvesDynamicSync alg P) : SolvesDynamicDiffusiveSync alg P :=
  fun n hn G sched hdiam _ init hinit => h n hn G sched hdiam init hinit

theorem solvesDynamicDiffusiveSyncLe_of_solvesDynamicSyncLe {Q M : Type*} {alg : Algorithm Q M}
    {P n : ℕ} (h : SolvesDynamicSyncLe alg P n) : SolvesDynamicDiffusiveSyncLe alg P n :=
  fun m hm hmn G sched hdiam _ init hinit => h m hm hmn G sched hdiam init hinit

end Papers.arxiv_2411_10289
