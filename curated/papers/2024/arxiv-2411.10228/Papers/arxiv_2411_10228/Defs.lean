module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Kumar, Mohammad Hossein
   Moghaddam, Andreas Wolfgang, Tommy Svensson, "Path Assignment in Mesh Networks at the Edge of
   Wireless Networks", arXiv:2411.10228 (v1), https://arxiv.org/abs/2411.10228v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Core Definitions for Wireless Mesh Path Assignment

This module defines the core mathematical objects of Kumar, Moghaddam, Wolfgang, and Svensson,
*Path Assignment in Mesh Networks at the Edge of Wireless Networks* (`arXiv:2411.10228v1`):

- Section I: integer interval notations $[b]$ and $[a, b]$.
- Section II: base-station and user node embeddings (`bsNode`,
  `userNode`), fixed wireless access mesh topologies (`MeshTopology`), adjacency matrix and
  row-support neighborhoods (`MeshTopology.adjMatrix`, `MeshTopology.nodeNeighbors`), bounded-hop
  core-reaching paths (`MeshTopology.IsCoreReachingPath`, `MeshTopology.IsValidCorePath`), directed
  link sets (`walkLinks`), and sub-paths (`IsSubPath`).
- Section II-A: millimeter-wave propagation environment (`RadioChannel`)
  with Euclidean node positions in `EuclideanSpace ℝ (Fin 2)`, derived Euclidean distances and
  incidence angles $\alpha, \beta$ (Figure 2), received power $P^{\mathrm{rx}}_{ij}$, pairwise
  interference power $P^{\mathrm{in}}_{i_1 i_0 j_0 j_1}$, and total co-channel interference
  $P^{\mathrm{tot},\mathrm{in}}_{i_1}$.
- Section III: rooted depth-first search (DFS) exploration trees
  (`SearchTree`) together with vertex counts, edge counts, leaf labels, and root-to-leaf branches.

## Main declarations

- `Papers.arxiv_2411_10228.intIntervalZero` / `Papers.arxiv_2411_10228.intInterval`
- `Papers.arxiv_2411_10228.bsNode` / `Papers.arxiv_2411_10228.userNode`
- `Papers.arxiv_2411_10228.MeshTopology`
- `Papers.arxiv_2411_10228.MeshTopology.IsCoreReachingPath` /
  `Papers.arxiv_2411_10228.MeshTopology.IsValidCorePath`
- `Papers.arxiv_2411_10228.walkLinks` / `Papers.arxiv_2411_10228.IsSubPath`
- `Papers.arxiv_2411_10228.RadioChannel`
- `Papers.arxiv_2411_10228.SearchTree`
-/

@[expose] public section

namespace Papers.arxiv_2411_10228

open Finset Matrix SimpleGraph

/-! ### Section I: Integer Interval Notation -/

/-- The finite integer interval $[b] = \{0, \dots, b - 1\}$ from the paper's notation section. -/
def intIntervalZero (b : ℤ) : Finset ℤ :=
  Finset.Ico 0 b

theorem intIntervalZero_def (b : ℤ) : intIntervalZero b = Finset.Ico 0 b :=
  rfl

@[simp]
theorem mem_intIntervalZero_iff {b x : ℤ} :
    x ∈ intIntervalZero b ↔ 0 ≤ x ∧ x < b :=
  Finset.mem_Ico

/-- The finite integer interval $[a, b] = \{a, \dots, b - 1\}$ for $a, b \in \mathbb{Z}$. -/
def intInterval (a b : ℤ) : Finset ℤ :=
  Finset.Ico a b

theorem intInterval_def (a b : ℤ) : intInterval a b = Finset.Ico a b :=
  rfl

@[simp]
theorem mem_intInterval_iff {a b x : ℤ} :
    x ∈ intInterval a b ↔ a ≤ x ∧ x < b :=
  Finset.mem_Ico

@[simp]
theorem intInterval_zero (b : ℤ) : intInterval 0 b = intIntervalZero b :=
  rfl

/-- Splitting $[B + U]$ into the base-station index interval $[B] = \{0, \dots, B - 1\}$ and the
user index interval $[B, B + U] = \{B, \dots, B + U - 1\}$. -/
theorem intIntervalZero_add_eq_union (B U : ℕ) :
    intIntervalZero (B + U : ℤ) =
      intIntervalZero (B : ℤ) ∪ intInterval (B : ℤ) (B + U : ℤ) := by
  ext x
  simp only [mem_intIntervalZero_iff, mem_union, mem_intInterval_iff]
  omega

/-- The base-station index interval $[B]$ and user index interval $[B, B + U]$ are disjoint. -/
theorem disjoint_intIntervalZero_intInterval (B U : ℕ) :
    Disjoint (intIntervalZero (B : ℤ)) (intInterval (B : ℤ) (B + U : ℤ)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_intIntervalZero_iff, mem_intInterval_iff] at hx₁ hx₂
  omega

/-! ### Section II: Mesh Network Nodes, Topology, and Bounded-Hop Paths -/

/-- Embedding of the $i$-th base station ($i \in [B]$) as node $n_i$ in `Fin (B + U)`. -/
def bsNode {B U : ℕ} (i : Fin B) : Fin (B + U) :=
  Fin.castAdd U i

theorem bsNode_def {B U : ℕ} (i : Fin B) : bsNode (U := U) i = Fin.castAdd U i :=
  rfl

@[simp]
theorem val_bsNode {B U : ℕ} (i : Fin B) : (bsNode (U := U) i).val = i.val :=
  rfl

theorem bsNode_injective (B U : ℕ) : Function.Injective (bsNode (B := B) (U := U)) :=
  Fin.castAdd_injective B U

/-- Embedding of the $u$-th user ($u \in [U]$) as node $n_{B + u}$ in `Fin (B + U)`. -/
def userNode {B U : ℕ} (u : Fin U) : Fin (B + U) :=
  Fin.natAdd B u

theorem userNode_def {B U : ℕ} (u : Fin U) : userNode (B := B) u = Fin.natAdd B u :=
  rfl

@[simp]
theorem val_userNode {B U : ℕ} (u : Fin U) : (userNode (B := B) u).val = B + u.val :=
  rfl

theorem userNode_injective (B U : ℕ) : Function.Injective (userNode (B := B) (U := U)) :=
  Fin.natAdd_injective U B

/-- A base station node $n_i$ ($i \in [B]$) is never equal to a user node $n_{B + u}$
($B + u \in [B, B + U]$). -/
@[simp]
theorem bsNode_ne_userNode {B U : ℕ} (i : Fin B) (u : Fin U) :
    bsNode (U := U) i ≠ userNode (B := B) u := by
  intro h
  have hval := congrArg Fin.val h
  simp only [val_bsNode, val_userNode] at hval
  omega

/-- Predicate identifying whether a mesh node $n \in \mathrm{Fin}\;(B + U)$ is a base station
($n \in [B]$). -/
def isBSNode {B U : ℕ} (n : Fin (B + U)) : Prop :=
  n.val < B

theorem isBSNode_iff {B U : ℕ} (n : Fin (B + U)) : isBSNode n ↔ n.val < B :=
  Iff.rfl

@[simp]
theorem isBSNode_bsNode {B U : ℕ} (c : Fin B) : isBSNode (bsNode (U := U) c) :=
  c.isLt

@[simp]
theorem not_isBSNode_userNode {B U : ℕ} (u : Fin U) : ¬ isBSNode (userNode (B := B) u) := by
  simp [isBSNode]

/-- A fixed wireless access mesh network topology with $B$ base stations, $U$ users, established
communication links modeled by a canonical `SimpleGraph (Fin (B + U))`, and a designated finite
set of core base stations connected to the core network. -/
@[ext]
structure MeshTopology (B U : ℕ) where
  /-- Undirected graph of established wireless links among the $B + U$ mesh nodes. -/
  graph : SimpleGraph (Fin (B + U))
  /-- The subset of base stations $[B]$ that are directly connected to the core network. -/
  coreBS : Finset (Fin B)

namespace MeshTopology

variable {B U : ℕ} (M : MeshTopology B U)

/-- The number $C = |\mathrm{coreBS}|$ of core base stations connected to the core network. -/
def numCoreBS : ℕ :=
  M.coreBS.card

theorem numCoreBS_def : M.numCoreBS = M.coreBS.card :=
  rfl

theorem numCoreBS_le : M.numCoreBS ≤ B := by
  simpa [numCoreBS] using M.coreBS.card_le_univ

/-- Predicate identifying whether a mesh node $n \in \mathrm{Fin}\;(B + U)$ is a core base
station. -/
def IsCoreNode (n : Fin (B + U)) : Prop :=
  ∃ c ∈ M.coreBS, bsNode (U := U) c = n

/-- Boolean decision procedure for `IsCoreNode`. -/
def isCoreNodeBool (n : Fin (B + U)) : Bool :=
  if h : n.val < B then decide (⟨n.val, h⟩ ∈ M.coreBS) else false

theorem isCoreNodeBool_eq_true_iff (n : Fin (B + U)) :
    M.isCoreNodeBool n = true ↔ M.IsCoreNode n := by
  unfold isCoreNodeBool IsCoreNode
  by_cases h : n.val < B
  · simp only [h, ↓reduceDIte, decide_eq_true_eq]
    constructor
    · intro hc
      refine ⟨⟨n.val, h⟩, hc, ?_⟩
      ext
      rfl
    · rintro ⟨c, hc, hEq⟩
      have hval : c.val = n.val := congrArg Fin.val hEq
      convert hc using 1
      ext
      exact hval.symm
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff]
    rintro ⟨c, _, rfl⟩
    exact h c.isLt

@[simp]
theorem isCoreNode_bsNode_iff (c : Fin B) :
    M.IsCoreNode (bsNode (U := U) c) ↔ c ∈ M.coreBS := by
  constructor
  · rintro ⟨c', hc', hEq⟩
    have hc : c' = c := bsNode_injective B U hEq
    exact hc ▸ hc'
  · intro hc
    exact ⟨c, hc, rfl⟩

@[simp]
theorem not_isCoreNode_userNode (u : Fin U) :
    ¬ M.IsCoreNode (userNode (B := B) u) := by
  rintro ⟨c, _, hEq⟩
  exact bsNode_ne_userNode c u hEq

/-- The $(B + U) \times (B + U)$ real adjacency matrix $\mathbf{A} = [a_{ij}]$ of the mesh
network. -/
def adjMatrix [DecidableRel M.graph.Adj] : Matrix (Fin (B + U)) (Fin (B + U)) ℝ :=
  M.graph.adjMatrix ℝ

theorem adjMatrix_def [DecidableRel M.graph.Adj] :
    M.adjMatrix = M.graph.adjMatrix ℝ :=
  rfl

@[simp]
theorem adjMatrix_apply [DecidableRel M.graph.Adj] (i j : Fin (B + U)) :
    M.adjMatrix i j = if M.graph.Adj i j then (1 : ℝ) else 0 := by
  rw [adjMatrix_def, SimpleGraph.adjMatrix_apply]

/-- The support $\mathrm{supp}\{\mathbf{a}_i\} = \{j \in [B + U] \mid a_{ij} \neq 0\}$ of the
$i$-th row $\mathbf{a}_i$ of the adjacency matrix $\mathbf{A}$. -/
noncomputable def rowSupport [DecidableRel M.graph.Adj] (i : Fin (B + U)) :
    Finset (Fin (B + U)) := by
  classical
  exact Finset.univ.filter fun j ↦ M.adjMatrix i j ≠ 0

@[simp]
theorem mem_rowSupport_iff [DecidableRel M.graph.Adj] {i j : Fin (B + U)} :
    j ∈ M.rowSupport i ↔ M.graph.Adj i j := by
  classical
  simp [rowSupport]

/-- The neighbor set $\mathcal{N}_i = \mathrm{supp}\{\mathbf{a}_i\} \setminus \{i\}$ of the $i$-th
node defined in Section II-A. -/
noncomputable def nodeNeighbors [DecidableRel M.graph.Adj] (i : Fin (B + U)) :
    Finset (Fin (B + U)) :=
  (M.rowSupport i).erase i

theorem nodeNeighbors_def [DecidableRel M.graph.Adj] (i : Fin (B + U)) :
    M.nodeNeighbors i = (M.rowSupport i).erase i :=
  rfl

/-- Access-topology condition from Section II (lines 173 & 219–221): each user is connected to
exactly two base stations (and never directly to another user). -/
def UsersConnectedToTwoBS [DecidableRel M.graph.Adj] : Prop :=
  ∀ u : Fin U,
    (M.nodeNeighbors (userNode u)).card = 2 ∧
      ∀ v ∈ M.nodeNeighbors (userNode u), isBSNode v

/-- A walk $p$ from user $u$ to base station $c$ is a bounded-hop core-reaching path of maximum
hop count $h_{\mathrm{max}}$ if $c$ is a core base station, $p$ visits no repeated vertices
(`p.IsPath`), and $p$ hops at least $1$ and at most $h_{\mathrm{max}}$ unique nodes. -/
def IsCoreReachingPath (hmax : ℕ) {u : Fin U} {c : Fin B}
    (p : M.graph.Walk (userNode u) (bsNode c)) : Prop :=
  c ∈ M.coreBS ∧ p.IsPath ∧ 1 ≤ p.length ∧ p.length ≤ hmax

theorem isCoreReachingPath_iff (hmax : ℕ) {u : Fin U} {c : Fin B}
    (p : M.graph.Walk (userNode u) (bsNode c)) :
    M.IsCoreReachingPath hmax p ↔
      c ∈ M.coreBS ∧ p.IsPath ∧ 1 ≤ p.length ∧ p.length ≤ hmax :=
  Iff.rfl

/-- A valid backhaul path produced by the DFS exploration procedure (Sections II–III, lines
178–187 & 367–381): a bounded-hop simple core-reaching path whose hopped nodes are all base
stations (users do not forward traffic) and which terminates upon reaching its first core base
station (no strictly intermediate node is a core BS). -/
def IsValidCorePath (hmax : ℕ) {u : Fin U} {c : Fin B}
    (p : M.graph.Walk (userNode u) (bsNode c)) : Prop :=
  M.IsCoreReachingPath hmax p ∧
    (∀ v ∈ p.support.tail, isBSNode v) ∧
    (∀ v ∈ p.support.dropLast, ¬ M.IsCoreNode v)

theorem isValidCorePath_iff (hmax : ℕ) {u : Fin U} {c : Fin B}
    (p : M.graph.Walk (userNode u) (bsNode c)) :
    M.IsValidCorePath hmax p ↔
      M.IsCoreReachingPath hmax p ∧
        (∀ v ∈ p.support.tail, isBSNode v) ∧
        (∀ v ∈ p.support.dropLast, ¬ M.IsCoreNode v) :=
  Iff.rfl

end MeshTopology

/-- The ordered list of directed link tuples $(i_1, i_2)$ traversed by a walk $p$ in a simple
graph $G$. -/
def walkLinkList {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    List (V × V) :=
  p.darts.map fun d ↦ d.toProd

theorem walkLinkList_def {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkLinkList p = p.darts.map fun d ↦ d.toProd :=
  rfl

@[simp]
theorem length_walkLinkList {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (walkLinkList p).length = p.length := by
  simp [walkLinkList]

@[simp]
theorem walkLinkList_nil {V : Type*} {G : SimpleGraph V} (u : V) :
    walkLinkList (SimpleGraph.Walk.nil : G.Walk u u) = [] :=
  rfl

@[simp]
theorem walkLinkList_cons {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkLinkList (SimpleGraph.Walk.cons h p) = (u, v) :: walkLinkList p :=
  rfl

/-- The finite set $\rho$ of directed link tuples $(i_1, i_2)$ traversed by a walk $p$
(Section II, lines 181–187). -/
def walkLinks {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : Finset (V × V) :=
  (walkLinkList p).toFinset

theorem walkLinks_def {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    walkLinks p = (walkLinkList p).toFinset :=
  rfl

/-- A sub-path $\sigma$ of a path $\rho$ is a subset of its link tuples, $\sigma \subseteq \rho$
(Section II, lines 185–187). -/
def IsSubPath {V : Type*} (σ ρ : Finset (V × V)) : Prop :=
  σ ⊆ ρ

@[simp]
theorem isSubPath_iff {V : Type*} (σ ρ : Finset (V × V)) :
    IsSubPath σ ρ ↔ σ ⊆ ρ :=
  Iff.rfl

/-! ### Section II-A: Physical Millimeter-Wave Propagation Channel on $\mathbb{R}^2$ -/

/-- Physical millimeter-wave propagation environment on a planar FWA mesh network with $B$ base
stations and $U$ users located in `EuclideanSpace ℝ (Fin 2)` (Section II-A, lines 225–290, and
Figure 2). Euclidean distances $d_{ij}$ and incidence angles $\alpha, \beta$ are derived directly
from the node positions `pos`. -/
@[ext]
structure RadioChannel (B U : ℕ) where
  /-- Planar Euclidean positions of the $B + U$ mesh nodes (in meters). -/
  pos : Fin (B + U) → EuclideanSpace ℝ (Fin 2)
  /-- Transmit power $P^{\mathrm{tx}}_j$ (in dBm) of the $j$-th node. -/
  txPower : Fin (B + U) → ℝ
  /-- Directional antenna gain $G_i(\theta)$ (in dBm/dBi) of node $i$ at incidence angle
  $\theta$. -/
  antennaGain : Fin (B + U) → ℝ → ℝ
  /-- Carrier frequency $f$ (in Hz). -/
  carrierFreq : ℝ
  /-- Speed of light $c$ (in m/s). -/
  lightSpeed : ℝ
  /-- Rain fade margin $\mathrm{FM}_{\mathrm{rain}}$ (in dB/m). -/
  rainFadeMargin : ℝ
  /-- Oxygen atmospheric attenuation factor $\mathrm{Att}_{\mathrm{O}_2}$ (in dB/m). -/
  oxygenAttenuation : ℝ
  /-- Receiver thermal noise power $P^{\mathrm{n}}_i$ at node $i$. -/
  noisePower : Fin (B + U) → ℝ

namespace RadioChannel

variable {B U : ℕ} (ch : RadioChannel B U)

/-- Euclidean distance $d_{ij} = \Vert \mathrm{pos}(i) - \mathrm{pos}(j) \Vert_2$ (in meters)
between nodes $n_i$ and $n_j$. -/
noncomputable def distance (i j : Fin (B + U)) : ℝ :=
  dist (ch.pos i) (ch.pos j)

theorem distance_def (i j : Fin (B + U)) :
    ch.distance i j = dist (ch.pos i) (ch.pos j) :=
  rfl

/-- Receiver incidence angle $\alpha$ at receiver $b_{i_1}$ between the intended transmitter
$b_{i_0}$ and the interfering transmitter $b_{j_0}$ (Section II-A, lines 280–281, and Figure 2). -/
noncomputable def rxIncidenceAngle (i₁ i₀ j₀ : Fin (B + U)) : ℝ :=
  InnerProductGeometry.angle (ch.pos i₀ - ch.pos i₁) (ch.pos j₀ - ch.pos i₁)

theorem rxIncidenceAngle_def (i₁ i₀ j₀ : Fin (B + U)) :
    ch.rxIncidenceAngle i₁ i₀ j₀ =
      InnerProductGeometry.angle (ch.pos i₀ - ch.pos i₁) (ch.pos j₀ - ch.pos i₁) :=
  rfl

/-- Transmitter incidence angle $\beta$ at interfering transmitter $b_{j_0}$ between the victim
receiver $b_{i_1}$ and $b_{j_0}$'s intended receiver $b_{j_1}$ (Section II-A, lines 281–283, and
Figure 2). -/
noncomputable def txIncidenceAngle (i₁ j₀ j₁ : Fin (B + U)) : ℝ :=
  InnerProductGeometry.angle (ch.pos i₁ - ch.pos j₀) (ch.pos j₁ - ch.pos j₀)

theorem txIncidenceAngle_def (i₁ j₀ j₁ : Fin (B + U)) :
    ch.txIncidenceAngle i₁ j₀ j₁ =
      InnerProductGeometry.angle (ch.pos i₁ - ch.pos j₀) (ch.pos j₁ - ch.pos j₀) :=
  rfl

/-- Free-space path loss term $20 \log_{10}\left(\frac{4\pi f d_{ij}}{c}\right)$ between nodes $i$
and $j$. -/
noncomputable def freeSpacePathLoss (i j : Fin (B + U)) : ℝ :=
  20 * Real.logb 10 (4 * Real.pi * ch.carrierFreq * ch.distance i j / ch.lightSpeed)

theorem freeSpacePathLoss_def (i j : Fin (B + U)) :
    ch.freeSpacePathLoss i j =
      20 * Real.logb 10 (4 * Real.pi * ch.carrierFreq * ch.distance i j / ch.lightSpeed) :=
  rfl

/-- Received power $P^{\mathrm{rx}}_{ij}$ (in dBm) at node $n_i$ from transmitter node $n_j$ along
an established bore-sight link ($\theta = 0$), from Section II-A (lines 242–257):
$$P^{\mathrm{rx}}_{ij} = P^{\mathrm{tx}}_j + G_i(0) - 20\log_{10}\frac{4\pi f d_{ij}}{c}
  - d_{ij}\mathrm{FM}_{\mathrm{rain}} - d_{ij}\mathrm{Att}_{\mathrm{O}_2} + G_j(0).$$ -/
noncomputable def receivedPower (i j : Fin (B + U)) : ℝ :=
  ch.txPower j + ch.antennaGain i 0 - ch.freeSpacePathLoss i j -
    ch.distance i j * ch.rainFadeMargin - ch.distance i j * ch.oxygenAttenuation +
    ch.antennaGain j 0

theorem receivedPower_def (i j : Fin (B + U)) :
    ch.receivedPower i j =
      ch.txPower j + ch.antennaGain i 0 -
        20 * Real.logb 10 (4 * Real.pi * ch.carrierFreq * ch.distance i j / ch.lightSpeed) -
        ch.distance i j * ch.rainFadeMargin - ch.distance i j * ch.oxygenAttenuation +
        ch.antennaGain j 0 :=
  rfl

/-- Pairwise interference power $P^{\mathrm{in}}_{i_1 i_0 j_0 j_1}$ at receiver $b_{i_1}$
(communicating with $b_{i_0}$) caused by transmitter $b_{j_0}$ (communicating with $b_{j_1}$),
with geometric incidence angles $\alpha = \mathrm{rxIncidenceAngle}(i_1, i_0, j_0)$ and
$\beta = \mathrm{txIncidenceAngle}(i_1, j_0, j_1)$ from Section II-A and Figure 2 (lines 270–283):
$$P^{\mathrm{in}}_{i_1 i_0 j_0 j_1} = P^{\mathrm{tx}}_{j_0} + G_{i_1}(\alpha)
  - 20\log_{10}\frac{4\pi f d_{i_1 j_0}}{c} - d_{i_1 j_0}\mathrm{FM}_{\mathrm{rain}}
  - d_{i_1 j_0}\mathrm{Att}_{\mathrm{O}_2} + G_{j_0}(\beta).$$ -/
noncomputable def interferencePower (i₁ i₀ j₀ j₁ : Fin (B + U)) : ℝ :=
  ch.txPower j₀ + ch.antennaGain i₁ (ch.rxIncidenceAngle i₁ i₀ j₀) - ch.freeSpacePathLoss i₁ j₀ -
    ch.distance i₁ j₀ * ch.rainFadeMargin - ch.distance i₁ j₀ * ch.oxygenAttenuation +
    ch.antennaGain j₀ (ch.txIncidenceAngle i₁ j₀ j₁)

theorem interferencePower_def (i₁ i₀ j₀ j₁ : Fin (B + U)) :
    ch.interferencePower i₁ i₀ j₀ j₁ =
      ch.txPower j₀ + ch.antennaGain i₁ (ch.rxIncidenceAngle i₁ i₀ j₀) -
        20 * Real.logb 10 (4 * Real.pi * ch.carrierFreq * ch.distance i₁ j₀ / ch.lightSpeed) -
        ch.distance i₁ j₀ * ch.rainFadeMargin - ch.distance i₁ j₀ * ch.oxygenAttenuation +
        ch.antennaGain j₀ (ch.txIncidenceAngle i₁ j₀ j₁) :=
  rfl

/-- Total interference power $P^{\mathrm{tot},\mathrm{in}}_{i_1} = \sum_{(j_0, j_1) \in
\mathcal{I}} P^{\mathrm{in}}_{i_1 i_0 j_0 j_1}$ encountered by receiver $b_{i_1}$ when
communicating with $b_{i_0}$ across a set $\mathcal{I}$ of co-channel active link pairs
$(j_0, j_1)$ (Section II-A, lines 284–289). -/
noncomputable def totalInterferencePower
    (i₁ i₀ : Fin (B + U))
    (activePairs : Finset (Fin (B + U) × Fin (B + U))) : ℝ :=
  ∑ p ∈ activePairs, ch.interferencePower i₁ i₀ p.1 p.2

theorem totalInterferencePower_def
    (i₁ i₀ : Fin (B + U))
    (activePairs : Finset (Fin (B + U) × Fin (B + U))) :
    ch.totalInterferencePower i₁ i₀ activePairs =
      ∑ p ∈ activePairs, ch.interferencePower i₁ i₀ p.1 p.2 :=
  rfl

end RadioChannel

/-! ### Section III: Rooted DFS Exploration Tree -/

/-- A rooted exploration tree $T_i$ constructed by depth-first traversal of a mesh network from a
root user node (Section III, lines 367–381). -/
inductive SearchTree (α : Type*) where
  /-- A tree node labeled by a mesh node `label : α` together with its ordered list of explored
  child subtrees. -/
  | node (label : α) (children : List (SearchTree α)) : SearchTree α
  deriving Repr

namespace SearchTree

variable {α : Type*}

/-- Strong structural recursion principle on `SearchTree α`. -/
def recOn' {motive : SearchTree α → Sort*}
    (t : SearchTree α)
    (node : ∀ (a : α) (cs : List (SearchTree α)), (∀ c ∈ cs, motive c) → motive (.node a cs)) :
    motive t :=
  match t with
  | .node a cs =>
    node a cs fun c hc ↦
      have : sizeOf c < sizeOf (SearchTree.node a cs) := by
        have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
        simp only [SearchTree.node.sizeOf_spec]
        omega
      recOn' c node
termination_by sizeOf t

/-- Decision procedure for equality on `SearchTree α`. -/
def decidableEqAux [DecidableEq α] : (t₁ t₂ : SearchTree α) → Decidable (t₁ = t₂)
  | .node a₁ cs₁, .node a₂ cs₂ =>
    if ha : a₁ = a₂ then
      have : Decidable (cs₁ = cs₂) := decidableEqList cs₁ cs₂
      if hcs : cs₁ = cs₂ then
        isTrue (by subst ha hcs; rfl)
      else
        isFalse (by intro h; injection h; exact hcs ‹_›)
    else
      isFalse (by intro h; injection h; exact ha ‹_›)
where
  /-- Helper decision procedure for lists of `SearchTree α`. -/
  decidableEqList : (l₁ l₂ : List (SearchTree α)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      match decidableEqAux x y with
      | isFalse hxy => isFalse (by intro h; injection h; exact hxy ‹_›)
      | isTrue hxy =>
        match decidableEqList xs ys with
        | isFalse hxs => isFalse (by intro h; injection h; exact hxs ‹_›)
        | isTrue hxs => isTrue (by subst hxy hxs; rfl)

instance instDecidableEq [DecidableEq α] : DecidableEq (SearchTree α) :=
  decidableEqAux

/-- The mesh node label at the root of an exploration tree $T$. -/
def rootLabel : SearchTree α → α
  | node a _ => a

@[simp]
theorem rootLabel_node (a : α) (cs : List (SearchTree α)) :
    (node a cs).rootLabel = a :=
  rfl

/-- The list of immediate child subtrees of the root of $T$. -/
def children : SearchTree α → List (SearchTree α)
  | node _ cs => cs

@[simp]
theorem children_node (a : α) (cs : List (SearchTree α)) :
    (node a cs).children = cs :=
  rfl

/-- Total number of vertices $v$ in an exploration tree $T$ (Appendix A, line 950). -/
def vertexCount : SearchTree α → ℕ
  | node _ cs => 1 + (cs.map vertexCount).sum

@[simp]
theorem vertexCount_node (a : α) (cs : List (SearchTree α)) :
    (node a cs).vertexCount = 1 + (cs.map vertexCount).sum := by
  rw [vertexCount]

theorem vertexCount_leaf (a : α) :
    (node a []).vertexCount = 1 := by
  rw [vertexCount]
  simp

/-- Every exploration tree $T$ contains at least one vertex ($v \ge 1$). -/
theorem one_le_vertexCount (T : SearchTree α) : 1 ≤ T.vertexCount := by
  cases T with
  | node a cs => simp

/-- Total number of directed parent-child edges $e$ in an exploration tree $T$
(Appendix A, line 950). -/
def edgeCount : SearchTree α → ℕ
  | node _ cs => cs.length + (cs.map edgeCount).sum

@[simp]
theorem edgeCount_node (a : α) (cs : List (SearchTree α)) :
    (node a cs).edgeCount = cs.length + (cs.map edgeCount).sum := by
  rw [edgeCount]

theorem edgeCount_leaf (a : α) :
    (node a []).edgeCount = 0 := by
  rw [edgeCount]
  simp

/-- Fundamental tree identity $v = e + 1$ for any rooted exploration tree $T$. -/
theorem vertexCount_eq_edgeCount_add_one (T : SearchTree α) :
    T.vertexCount = T.edgeCount + 1 := by
  induction T using SearchTree.recOn' with
  | node a cs ih =>
    simp only [vertexCount_node, edgeCount_node]
    have hsum : (cs.map vertexCount).sum = cs.length + (cs.map edgeCount).sum := by
      induction cs with
      | nil => simp
      | cons t ts ihts =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ht := ih t (List.mem_cons_self ..)
        have hts := ihts (fun t' ht' ↦ ih t' (List.mem_cons_of_mem t ht'))
        omega
    omega

/-- In any rooted exploration tree $T$ with $v$ vertices and $e$ edges, $e = v - 1$
(Appendix A, line 950: "Let the number of nodes in the tree be equal to $v$, then the tree has
$e = v - 1$ edges"). -/
theorem edgeCount_eq_vertexCount_sub_one (T : SearchTree α) :
    T.edgeCount = T.vertexCount - 1 := by
  have h := T.vertexCount_eq_edgeCount_add_one
  omega

/-- Auxiliary list traversal for `SearchTree.leafLabels`. -/
def leafLabelsList : List (SearchTree α) → List α
  | [] => []
  | t :: ts => leafLabels t ++ leafLabelsList ts
where
  /-- The list of all mesh node labels appearing at the leaves of $T$. -/
  leafLabels : SearchTree α → List α
    | node a [] => [a]
    | node _ (c :: cs) => leafLabelsList (c :: cs)

export leafLabelsList (leafLabels)

private lemma leafLabelsList_eq_flatMap (ts : List (SearchTree α)) :
    leafLabelsList ts = ts.flatMap leafLabels := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [leafLabelsList, ih]

@[simp]
theorem leafLabels_leaf (a : α) :
    (node a []).leafLabels = [a] :=
  rfl

@[simp]
theorem leafLabels_cons (a : α) (c : SearchTree α) (cs : List (SearchTree α)) :
    (node a (c :: cs)).leafLabels = c.leafLabels ++ cs.flatMap leafLabels := by
  change leafLabels c ++ leafLabelsList cs = _
  rw [leafLabelsList_eq_flatMap]

/-- Auxiliary list traversal for `SearchTree.subtreeBranches`. -/
def subtreeBranchesList (parent : α) : List (SearchTree α) → List (List (α × α))
  | [] => []
  | t :: ts => subtreeBranches parent t ++ subtreeBranchesList parent ts
where
  /-- All root-to-leaf branches of a subtree $T$ given its parent node `parent`, represented as
  nonempty lists of directed `(receiver, transmitter) = (child, parent)` link tuples $(i', j')$
  matching the link-cost indexing $C_{i'j'}$ of Section II-B and Section III-A. -/
  subtreeBranches (parent : α) : SearchTree α → List (List (α × α))
    | node a [] => [[(a, parent)]]
    | node a (c :: cs) =>
      (subtreeBranchesList a (c :: cs)).map fun br ↦ (a, parent) :: br

export subtreeBranchesList (subtreeBranches)

private lemma subtreeBranchesList_eq_flatMap (parent : α) (ts : List (SearchTree α)) :
    subtreeBranchesList parent ts = ts.flatMap (subtreeBranches parent) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [subtreeBranchesList, ih]

@[simp]
theorem subtreeBranches_leaf (parent a : α) :
    (node a []).subtreeBranches parent = [[(a, parent)]] :=
  rfl

@[simp]
theorem subtreeBranches_cons (parent a : α) (c : SearchTree α) (cs : List (SearchTree α)) :
    (node a (c :: cs)).subtreeBranches parent =
      ((c :: cs).flatMap (subtreeBranches a)).map fun br ↦ (a, parent) :: br := by
  change (subtreeBranchesList a (c :: cs)).map (fun br ↦ (a, parent) :: br) = _
  rw [subtreeBranchesList_eq_flatMap]

/-- Every subtree has at least one root-to-leaf branch. -/
theorem subtreeBranches_ne_nil (parent : α) (T : SearchTree α) :
    T.subtreeBranches parent ≠ [] := by
  induction T using SearchTree.recOn' generalizing parent with
  | node a cs ih =>
    cases cs with
    | nil => simp
    | cons c cs' =>
      simp only [subtreeBranches_cons, ne_eq, List.map_eq_nil_iff, List.flatMap_cons,
        List.append_eq_nil_iff]
      intro h
      exact ih c (List.mem_cons_self ..) a h.1

/-- Every branch produced by `subtreeBranches` is nonempty. -/
theorem ne_nil_of_mem_subtreeBranches {parent : α} {T : SearchTree α} {br : List (α × α)}
    (hbr : br ∈ T.subtreeBranches parent) :
    br ≠ [] := by
  cases T with
  | node a cs =>
    cases cs with
    | nil =>
      simp only [subtreeBranches_leaf, List.mem_singleton] at hbr
      subst hbr
      simp
    | cons c cs' =>
      simp only [subtreeBranches_cons, List.mem_map] at hbr
      rcases hbr with ⟨br', _, rfl⟩
      simp

/-- All root-to-leaf branches of a complete rooted exploration tree $T$ (without a spurious
parent link at the root user node), represented as nonempty lists of directed `(child, parent)`
link tuples matching the SNIR indexing $C_{ij}$ of Section III-A. -/
def rootBranches : SearchTree α → List (List (α × α))
  | node r cs => cs.flatMap (subtreeBranches r)

@[simp]
theorem rootBranches_node (r : α) (cs : List (SearchTree α)) :
    (node r cs).rootBranches = cs.flatMap (subtreeBranches r) :=
  rfl

/-- Every branch in `T.rootBranches` is nonempty. -/
theorem ne_nil_of_mem_rootBranches {T : SearchTree α} {br : List (α × α)}
    (hbr : br ∈ T.rootBranches) :
    br ≠ [] := by
  cases T with
  | node r cs =>
    simp only [rootBranches_node, List.mem_flatMap] at hbr
    rcases hbr with ⟨c, _, hcbr⟩
    exact ne_nil_of_mem_subtreeBranches hcbr

/-- If the root has at least one child subtree, then `T.rootBranches` is nonempty. -/
theorem rootBranches_ne_nil_of_children_ne_nil {T : SearchTree α} (h : T.children ≠ []) :
    T.rootBranches ≠ [] := by
  cases T with
  | node r cs =>
    cases cs with
    | nil => exact absurd rfl h
    | cons c cs' =>
      simp only [rootBranches_node, List.flatMap_cons, ne_eq, List.append_eq_nil_iff]
      intro hnil
      exact subtreeBranches_ne_nil r c hnil.1

/-- Number of root-to-leaf valid branches $N_i$ in an exploration tree $T_i$. -/
def branchCount (T : SearchTree α) : ℕ :=
  T.rootBranches.length

theorem branchCount_def (T : SearchTree α) :
    T.branchCount = T.rootBranches.length :=
  rfl

end SearchTree

end Papers.arxiv_2411_10228
