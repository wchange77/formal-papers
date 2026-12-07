module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Rosenkrantz, Madhav V. Marathe,
   Zirou Qiu, S. S. Ravi, Richard E. Stearns, "On Some Fundamental Problems for Multi-Agent
   Systems Over Multilayer Networks", arXiv:2503.12684, https://arxiv.org/abs/2503.12684.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12684.Defs
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

/-!
# Finite Input Encodings and Polynomial-Time Evaluators for MSyDSs

Defines concrete finite input representations for pairs of multilayer synchronous dynamical systems
(MSyDSs), canonical binary encodings into `List Bool` using `CslibFrontier`'s multi-tape Turing
machine framework, semantic bridges to `MSyDS (Fin n) k`, and polynomial-time evaluation primitives
used in Sections 4 and 5 (`complexity.tex` and `special.tex`) of `arXiv:2503.12684`.

* `ThresholdLayerSpec`, `ThresholdPairInstance`, `encThresholdLayer`, `encThresholdPair`: finite
  specifications and binary encodings for pairs of threshold MSyDSs (with unary node count and
  vertex indices, and binary thresholds).
* `SymmetricLayerSpec`, `SymmetricPairInstance`, `encSymmetricLayer`, `encSymmetricPair`: finite
  specifications and binary encodings for pairs of symmetric MSyDSs (specified by explicit truth
  tables indexed by closed-neighborhood and active-layer counts).
* `evalThresholdOrNode`, `evalThresholdAndNode`: executable single-step node evaluators, proved
  equivalent to `MSyDS.step` and computable in polynomial time.
* `mem_P_subtype_of_decider`: generic helper certifying membership in `Cslib.Complexity.P` on a
  restricted subtype of instances.
-/

public section

namespace Papers.arxiv_2503_12684

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Finite specifications and binary encodings -/

/-- Finite specification of one layer of a threshold MSyDS: an undirected edge list on vertex
indices `0, ..., n - 1` and a list of nonnegative integer thresholds (one per node). -/
@[ext]
structure ThresholdLayerSpec where
  /-- Undirected edges `(u, v)` on vertex indices. -/
  edges : List (ℕ × ℕ)
  /-- Threshold `t_v` for each node `v` (defaulting to `0` if omitted). -/
  thresholds : List ℕ

/-- Finite specification of a pair of threshold MSyDSs over the same node set `Fin numNodes`. -/
@[ext]
structure ThresholdPairInstance where
  /-- Number of nodes `n`. -/
  numNodes : ℕ
  /-- Layers of the first MSyDS `S₀`. -/
  layers₀ : List ThresholdLayerSpec
  /-- Layers of the second MSyDS `S₁`. -/
  layers₁ : List ThresholdLayerSpec

/-- Finite specification of one layer of a symmetric MSyDS: an undirected edge list and a list of
Boolean lookup tables (table `v` entry `c` gives the local function output on `c` active closed
neighbors). -/
@[ext]
structure SymmetricLayerSpec where
  /-- Undirected edges `(u, v)` on vertex indices. -/
  edges : List (ℕ × ℕ)
  /-- Lookup tables `v ↦ (c ↦ f_v(c))`. -/
  tables : List (List Bool)

/-- Finite specification of a pair of MSyDSs over `Fin numNodes`, with explicit symmetric local
tables and arbitrary master truth tables (indexed by `layerBitmask`, matching Theorem 5.1). -/
@[ext]
structure SymmetricPairInstance where
  /-- Number of nodes `n`. -/
  numNodes : ℕ
  /-- Layers of the first MSyDS `S₀`. -/
  layers₀ : List SymmetricLayerSpec
  /-- Layers of the second MSyDS `S₁`. -/
  layers₁ : List SymmetricLayerSpec
  /-- Master truth tables for `S₀` (entry `v` entry `m` gives master value on layer output bitmask
  `m = layerBitmask w`). -/
  masterTables₀ : List (List Bool)
  /-- Master truth tables for `S₁` (entry `v` entry `m` gives master value on layer output bitmask
  `m = layerBitmask w`). -/
  masterTables₁ : List (List Bool)

/-- Binary encoding of a `ThresholdLayerSpec` (unary vertex indices for edges, binary
thresholds). -/
enc_structure encThresholdLayer : ThresholdLayerSpec where
  edges : (encList (encPair encUnary encUnary)),
  thresholds : (encList encNat)

/-- Binary encoding of a `ThresholdPairInstance` (unary node count, lists of threshold layers). -/
enc_structure encThresholdPair : ThresholdPairInstance where
  numNodes : encUnary,
  layers₀ : (encList encThresholdLayer),
  layers₁ : (encList encThresholdLayer)

/-- Binary encoding of a `SymmetricLayerSpec` (unary vertex indices for edges, Boolean tables). -/
enc_structure encSymmetricLayer : SymmetricLayerSpec where
  edges : (encList (encPair encUnary encUnary)),
  tables : (encList encBits)

/-- Binary encoding of a `SymmetricPairInstance` (unary node count, symmetric layers, and master
truth tables). -/
enc_structure encSymmetricPair : SymmetricPairInstance where
  numNodes : encUnary,
  layers₀ : (encList encSymmetricLayer),
  layers₁ : (encList encSymmetricLayer),
  masterTables₀ : (encList encBits),
  masterTables₁ : (encList encBits)

/-- The number of nodes of a `ThresholdPairInstance` is at most the bit length of its encoding. -/
theorem numNodes_le_length_encThresholdPair (x : ThresholdPairInstance) :
    x.numNodes ≤ (encThresholdPair x).length := by
  have h := encThresholdPair_numNodes_length_le x
  simpa [encUnary_apply] using h

/-- The number of nodes of a `SymmetricPairInstance` is at most the bit length of its encoding. -/
theorem numNodes_le_length_encSymmetricPair (x : SymmetricPairInstance) :
    x.numNodes ≤ (encSymmetricPair x).length := by
  have h := encSymmetricPair_numNodes_length_le x
  simpa [encUnary_apply] using h

/-! ### Graph and configuration semantic bridges -/

/-- Simple undirected graph on `Fin n` induced by a list of index pairs (ignoring self-loops and
symmetrizing edge orientation). -/
def edgeListToGraph (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `edgeListToGraph`. -/
theorem edgeListToGraph_adj (n : ℕ) (edges : List (ℕ × ℕ)) (u v : Fin n) :
    (edgeListToGraph n edges).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ edges ∨ (v.val, u.val) ∈ edges) := by
  rfl

/-- Decidability of adjacency in `edgeListToGraph`. -/
instance instDecidableRelEdgeListToGraph (n : ℕ) (edges : List (ℕ × ℕ)) :
    DecidableRel (edgeListToGraph n edges).Adj := fun u v ↦
  decidable_of_iff' _ (edgeListToGraph_adj n edges u v)

/-- Executable test for membership `u ∈ N[v]` in the graph defined by `edges`. -/
def inClosedNbrBool (edges : List (ℕ × ℕ)) (v u : ℕ) : Bool :=
  decide (u = v) || decide ((v, u) ∈ edges) || decide ((u, v) ∈ edges)

/-- `inClosedNbrBool` matches closed-neighborhood membership in `edgeListToGraph`. -/
theorem inClosedNbrBool_eq_true_iff (n : ℕ) (edges : List (ℕ × ℕ)) (v u : Fin n) :
    inClosedNbrBool edges v.val u.val = true ↔ u ∈ closedNbr (edgeListToGraph n edges) v := by
  rw [mem_closedNbr, edgeListToGraph_adj]
  unfold inClosedNbrBool
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((heq | hvu) | huv)
    · exact Or.inl (Fin.ext heq)
    · by_cases h : u = v
      · exact Or.inl h
      · exact Or.inr ⟨Ne.symm h, Or.inl hvu⟩
    · by_cases h : u = v
      · exact Or.inl h
      · exact Or.inr ⟨Ne.symm h, Or.inr huv⟩
  · rintro (rfl | ⟨_, hvu | huv⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr hvu)
    · exact Or.inr huv

/-- Interpret a bit list `w` as a configuration on `Fin n` (padding missing entries with
`false`). -/
def maskToConfig (n : ℕ) (w : List Bool) : Config (Fin n) :=
  fun u ↦ w.getD u.val false

/-- Evaluation of `maskToConfig` at a node `u`. -/
theorem maskToConfig_apply (n : ℕ) (w : List Bool) (u : Fin n) :
    maskToConfig n w u = w.getD u.val false := by
  rfl

/-- Encode a configuration `C : Config (Fin n)` as a bit list of length `n`. -/
def configToMask (n : ℕ) (C : Config (Fin n)) : List Bool :=
  (List.range n).map fun i ↦ if h : i < n then C ⟨i, h⟩ else false

/-- `configToMask n C` has length `n`. -/
theorem configToMask_length (n : ℕ) (C : Config (Fin n)) :
    (configToMask n C).length = n := by
  simp [configToMask]

/-- Reading back `configToMask n C ++ pad` via `maskToConfig n` recovers `C` for any padding. -/
theorem maskToConfig_configToMask_append (n : ℕ) (C : Config (Fin n)) (pad : List Bool) :
    maskToConfig n (configToMask n C ++ pad) = C := by
  funext u
  rw [maskToConfig_apply, List.getD_eq_getElem?_getD]
  have hlt : u.val < (configToMask n C).length := by rw [configToMask_length]; exact u.isLt
  rw [List.getElem?_append_left hlt]
  simp [configToMask, u.isLt]

/-- Executable count of `true` nodes in the closed neighborhood of `v` under bitmask `w`. -/
def closedNbrCountBool (n : ℕ) (edges : List (ℕ × ℕ)) (w : List Bool) (v : ℕ) : ℕ :=
  (List.range n).countP fun u ↦ inClosedNbrBool edges v u && w.getD u false

/-- Helper relating `(List.range n).countP p` to a `Finset.filter` cardinality over `Fin n`. -/
theorem countP_range_eq_card_filter_fin (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = (Finset.univ.filter fun u : Fin n ↦ p u.val = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ih]
    have hbij : (Finset.univ.filter fun u : Fin (n + 1) ↦ p u.val = true).card =
        (Finset.univ.filter fun u : Fin n ↦ p u.val = true).card +
          (if p n = true then 1 else 0) := by
      let S := (Finset.univ : Finset (Fin (n + 1))).filter fun u ↦ p u.val = true
      let Sl := (Finset.univ : Finset (Fin n)).filter fun u ↦ p u.val = true
      let f : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
      have hdisj : Disjoint (Sl.map f) (if p n = true then {Fin.last n} else ∅) := by
        split
        · rw [Finset.disjoint_singleton_right]
          intro hm
          rcases Finset.mem_map.mp hm with ⟨u, _, hu⟩
          have := congrArg Fin.val hu
          simp [f] at this
          omega
        · simp
      have hset : S = Sl.map f ∪ (if p n = true then {Fin.last n} else ∅) := by
        ext u
        simp only [S, Sl, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map]
        by_cases hlast : u = Fin.last n
        · subst hlast
          cases hp : p n
          · simp only [Fin.val_last, Fin.coe_castSuccEmb, Fin.castSucc_ne_last, and_false,
              exists_false, Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty, or_self, hp]
          · simp only [Fin.val_last, Fin.coe_castSuccEmb, Fin.castSucc_ne_last, and_false,
              exists_false, ↓reduceIte, Finset.mem_singleton, or_true, hp]
        · have hlt : u.val < n := by
            have := u.isLt
            have hne : u.val ≠ n := fun h ↦ hlast (Fin.ext h)
            omega
          have hmem_last :
              u ∉ (if p n = true then ({Fin.last n} : Finset (Fin (n + 1))) else ∅) := by
            split <;> simp [hlast]
          simp only [hmem_last, or_false]
          constructor
          · intro hp
            exact ⟨⟨u.val, hlt⟩, hp, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ha
      rw [show (Finset.univ.filter fun u : Fin (n + 1) ↦ p u.val = true) = S from rfl, hset,
        Finset.card_union_of_disjoint hdisj, Finset.card_map]
      split <;> simp [Sl]
    rw [hbij]
    cases p n <;> simp

/-- `closedNbrCountBool` equals the semantic `closedNbrCount` of `edgeListToGraph`. -/
theorem closedNbrCountBool_eq (n : ℕ) (edges : List (ℕ × ℕ)) (w : List Bool) (v : Fin n) :
    closedNbrCountBool n edges w v.val =
      closedNbrCount (edgeListToGraph n edges) (maskToConfig n w) v := by
  rw [closedNbrCountBool, countP_range_eq_card_filter_fin, closedNbrCount_eq_card_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
    inClosedNbrBool_eq_true_iff, maskToConfig_apply]

/-- Executable vertex degree in `edgeListToGraph n edges`. -/
def nodeDegreeBool (n : ℕ) (edges : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (List.range n).countP fun u ↦
    (!decide (u = v)) && (decide ((v, u) ∈ edges) || decide ((u, v) ∈ edges))

/-- `nodeDegreeBool` equals `SimpleGraph.degree` of `edgeListToGraph`. -/
theorem nodeDegreeBool_eq_degree (n : ℕ) (edges : List (ℕ × ℕ)) (v : Fin n) :
    nodeDegreeBool n edges v.val = (edgeListToGraph n edges).degree v := by
  rw [nodeDegreeBool, countP_range_eq_card_filter_fin]
  have hdeg : (edgeListToGraph n edges).degree v =
      (Finset.univ.filter fun u : Fin n ↦ (edgeListToGraph n edges).Adj v u).card := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
    congr 1
    ext u
    simp
  rw [hdeg]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, edgeListToGraph_adj, Fin.ext_iff,
    ne_eq]
  rw [eq_comm (a := u.val)]

/-! ### Semantic MSyDS interpretation of threshold and symmetric specs -/

/-- Undirected layer graph of a `ThresholdLayerSpec` on `Fin n`. -/
def ThresholdLayerSpec.toGraph (n : ℕ) (L : ThresholdLayerSpec) : SimpleGraph (Fin n) :=
  edgeListToGraph n L.edges

/-- Unfolding lemma for `ThresholdLayerSpec.toGraph`. -/
theorem ThresholdLayerSpec.toGraph_eq (n : ℕ) (L : ThresholdLayerSpec) :
    L.toGraph n = edgeListToGraph n L.edges := by
  rfl

/-- Decidability of adjacency in `ThresholdLayerSpec.toGraph`. -/
instance instDecidableRelThresholdLayerToGraph (n : ℕ) (L : ThresholdLayerSpec) :
    DecidableRel (L.toGraph n).Adj := by
  rw [ThresholdLayerSpec.toGraph_eq]
  infer_instance

/-- Threshold assigned to node `v` in a `ThresholdLayerSpec` (defaulting to `0`). -/
def ThresholdLayerSpec.thresholdOf (L : ThresholdLayerSpec) (v : ℕ) : ℕ :=
  L.thresholds.getD v 0

/-- Unfolding lemma for `ThresholdLayerSpec.thresholdOf`. -/
theorem ThresholdLayerSpec.thresholdOf_eq (L : ThresholdLayerSpec) (v : ℕ) :
    L.thresholdOf v = L.thresholds.getD v 0 := by
  rfl

/-- Build a threshold `MSyDS` on `Fin n` from a list of `ThresholdLayerSpec`s and master
functions. -/
noncomputable def toThresholdMSyDS (n : ℕ) (layers : List ThresholdLayerSpec)
    (master : Fin n → MasterFn layers.length) : MSyDS (Fin n) layers.length :=
  MSyDS.ofThreshold
    (fun l ↦ (layers[l.val]).toGraph n)
    (fun l v ↦ (layers[l.val]).thresholdOf v.val)
    master

/-- Left MSyDS `S₀` of a `ThresholdPairInstance` with `OR` master functions. -/
noncomputable def ThresholdPairInstance.toOrMSyDS₀ (x : ThresholdPairInstance) :
    MSyDS (Fin x.numNodes) x.layers₀.length :=
  toThresholdMSyDS x.numNodes x.layers₀ (fun _ ↦ orMaster _)

/-- Unfolding lemma for `ThresholdPairInstance.toOrMSyDS₀`. -/
theorem ThresholdPairInstance.toOrMSyDS₀_eq (x : ThresholdPairInstance) :
    x.toOrMSyDS₀ = toThresholdMSyDS x.numNodes x.layers₀ (fun _ ↦ orMaster _) := by
  rfl

/-- Right MSyDS `S₁` of a `ThresholdPairInstance` with `OR` master functions. -/
noncomputable def ThresholdPairInstance.toOrMSyDS₁ (x : ThresholdPairInstance) :
    MSyDS (Fin x.numNodes) x.layers₁.length :=
  toThresholdMSyDS x.numNodes x.layers₁ (fun _ ↦ orMaster _)

/-- Unfolding lemma for `ThresholdPairInstance.toOrMSyDS₁`. -/
theorem ThresholdPairInstance.toOrMSyDS₁_eq (x : ThresholdPairInstance) :
    x.toOrMSyDS₁ = toThresholdMSyDS x.numNodes x.layers₁ (fun _ ↦ orMaster _) := by
  rfl

/-- Left MSyDS `S₀` of a `ThresholdPairInstance` with `AND` master functions. -/
noncomputable def ThresholdPairInstance.toAndMSyDS₀ (x : ThresholdPairInstance) :
    MSyDS (Fin x.numNodes) x.layers₀.length :=
  toThresholdMSyDS x.numNodes x.layers₀ (fun _ ↦ andMaster _)

/-- Unfolding lemma for `ThresholdPairInstance.toAndMSyDS₀`. -/
theorem ThresholdPairInstance.toAndMSyDS₀_eq (x : ThresholdPairInstance) :
    x.toAndMSyDS₀ = toThresholdMSyDS x.numNodes x.layers₀ (fun _ ↦ andMaster _) := by
  rfl

/-- Right MSyDS `S₁` of a `ThresholdPairInstance` with `AND` master functions. -/
noncomputable def ThresholdPairInstance.toAndMSyDS₁ (x : ThresholdPairInstance) :
    MSyDS (Fin x.numNodes) x.layers₁.length :=
  toThresholdMSyDS x.numNodes x.layers₁ (fun _ ↦ andMaster _)

/-- Unfolding lemma for `ThresholdPairInstance.toAndMSyDS₁`. -/
theorem ThresholdPairInstance.toAndMSyDS₁_eq (x : ThresholdPairInstance) :
    x.toAndMSyDS₁ = toThresholdMSyDS x.numNodes x.layers₁ (fun _ ↦ andMaster _) := by
  rfl

/-- `toThresholdMSyDS` always has threshold local functions. -/
theorem toThresholdMSyDS_allThresholdLocal (n : ℕ) (layers : List ThresholdLayerSpec)
    (master : Fin n → MasterFn layers.length) :
    (toThresholdMSyDS n layers master).AllThresholdLocal :=
  MSyDS.ofThreshold_allThresholdLocal _ _ _

/-- Single-step formula for `toThresholdMSyDS`. -/
theorem toThresholdMSyDS_step (n : ℕ) (layers : List ThresholdLayerSpec)
    (master : Fin n → MasterFn layers.length) (C : Config (Fin n)) (v : Fin n) :
    (toThresholdMSyDS n layers master).step C v =
      master v fun l ↦
        thresholdFn ((layers[l.val]).toGraph n) v ((layers[l.val]).thresholdOf v.val) C :=
  MSyDS.ofThreshold_step _ _ _ C v

/-- Layer graph formula for `toThresholdMSyDS`. -/
theorem toThresholdMSyDS_graph (n : ℕ) (layers : List ThresholdLayerSpec)
    (master : Fin n → MasterFn layers.length) (l : Fin layers.length) :
    (toThresholdMSyDS n layers master).graph l = (layers[l.val]).toGraph n :=
  MSyDS.ofThreshold_graph _ _ _ l

/-- Local function formula for `toThresholdMSyDS`. -/
theorem toThresholdMSyDS_localFn (n : ℕ) (layers : List ThresholdLayerSpec)
    (master : Fin n → MasterFn layers.length) (l : Fin layers.length) (v : Fin n) :
    (toThresholdMSyDS n layers master).localFn l v =
      thresholdFn ((layers[l.val]).toGraph n) v ((layers[l.val]).thresholdOf v.val) :=
  MSyDS.ofThreshold_localFn _ _ _ l v

/-- Master function formula for `toThresholdMSyDS`. -/
theorem toThresholdMSyDS_masterFn (n : ℕ) (layers : List ThresholdLayerSpec)
    (master : Fin n → MasterFn layers.length) (v : Fin n) :
    (toThresholdMSyDS n layers master).masterFn v = master v :=
  MSyDS.ofThreshold_masterFn _ _ _ v

/-- Decidability of adjacency in layer graphs of `toThresholdMSyDS`. -/
instance instDecidableRelToThresholdMSyDSGraph (n : ℕ) (layers : List ThresholdLayerSpec)
    (master : Fin n → MasterFn layers.length) (l : Fin layers.length) :
    DecidableRel ((toThresholdMSyDS n layers master).graph l).Adj := by
  rw [toThresholdMSyDS_graph]
  infer_instance

/-- Decidability of adjacency in `toAndMSyDS₀` layer graphs. -/
instance instDecidableRelToAndMSyDS₀Graph (x : ThresholdPairInstance)
    (l : Fin x.layers₀.length) :
    DecidableRel (x.toAndMSyDS₀.graph l).Adj := by
  rw [ThresholdPairInstance.toAndMSyDS₀_eq]
  infer_instance

/-- Decidability of adjacency in `toAndMSyDS₁` layer graphs. -/
instance instDecidableRelToAndMSyDS₁Graph (x : ThresholdPairInstance)
    (l : Fin x.layers₁.length) :
    DecidableRel (x.toAndMSyDS₁.graph l).Adj := by
  rw [ThresholdPairInstance.toAndMSyDS₁_eq]
  infer_instance

/-- Executable local-function evaluation for one threshold layer at node `v`. -/
def evalThresholdLayerNode (n : ℕ) (L : ThresholdLayerSpec) (w : List Bool) (v : ℕ) : Bool :=
  decide (L.thresholds.getD v 0 ≤ closedNbrCountBool n L.edges w v)

/-- Executable single-step evaluation for a threshold/`OR` MSyDS at node `v`. -/
def evalThresholdOrNode (n : ℕ) (layers : List ThresholdLayerSpec) (w : List Bool) (v : ℕ) : Bool :=
  layers.any fun L ↦ evalThresholdLayerNode n L w v

/-- Executable single-step evaluation for a threshold/`AND` MSyDS at node `v`. -/
def evalThresholdAndNode (n : ℕ) (layers : List ThresholdLayerSpec) (w : List Bool) (v : ℕ) :
    Bool :=
  layers.all fun L ↦ evalThresholdLayerNode n L w v

/-- `evalThresholdLayerNode` agrees with `thresholdFn` on `maskToConfig`. -/
theorem evalThresholdLayerNode_eq (n : ℕ) (L : ThresholdLayerSpec) (w : List Bool) (v : Fin n) :
    evalThresholdLayerNode n L w v.val =
      thresholdFn (L.toGraph n) v (L.thresholdOf v.val) (maskToConfig n w) := by
  rw [evalThresholdLayerNode, ThresholdLayerSpec.toGraph, ThresholdLayerSpec.thresholdOf,
    thresholdFn_eq_decide, closedNbrCountBool_eq]

/-- `evalThresholdOrNode` agrees with `MSyDS.step` for threshold/`OR` MSyDSs. -/
theorem evalThresholdOrNode_eq_step (n : ℕ) (layers : List ThresholdLayerSpec) (w : List Bool)
    (v : Fin n) :
    evalThresholdOrNode n layers w v.val =
      (toThresholdMSyDS n layers (fun _ ↦ orMaster _)).step (maskToConfig n w) v := by
  apply Bool.eq_iff_iff.mpr
  rw [evalThresholdOrNode, toThresholdMSyDS_step, orMaster_eq_true_iff, List.any_eq_true]
  constructor
  · rintro ⟨L, hL, heval⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
    refine ⟨⟨i, hi⟩, ?_⟩
    rwa [← evalThresholdLayerNode_eq]
  · rintro ⟨l, hl⟩
    refine ⟨layers[l.val], List.getElem_mem l.isLt, ?_⟩
    rwa [evalThresholdLayerNode_eq]

/-- `evalThresholdAndNode` agrees with `MSyDS.step` for threshold/`AND` MSyDSs. -/
theorem evalThresholdAndNode_eq_step (n : ℕ) (layers : List ThresholdLayerSpec) (w : List Bool)
    (v : Fin n) :
    evalThresholdAndNode n layers w v.val =
      (toThresholdMSyDS n layers (fun _ ↦ andMaster _)).step (maskToConfig n w) v := by
  apply Bool.eq_iff_iff.mpr
  rw [evalThresholdAndNode, toThresholdMSyDS_step, andMaster_eq_true_iff, List.all_eq_true]
  constructor
  · intro hall l
    rw [← evalThresholdLayerNode_eq]
    exact hall layers[l.val] (List.getElem_mem l.isLt)
  · intro hall L hL
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
    rw [evalThresholdLayerNode_eq]
    exact hall ⟨i, hi⟩

/-- Undirected layer graph of a `SymmetricLayerSpec` on `Fin n`. -/
def SymmetricLayerSpec.toGraph (n : ℕ) (L : SymmetricLayerSpec) : SimpleGraph (Fin n) :=
  edgeListToGraph n L.edges

/-- Unfolding lemma for `SymmetricLayerSpec.toGraph`. -/
theorem SymmetricLayerSpec.toGraph_eq (n : ℕ) (L : SymmetricLayerSpec) :
    L.toGraph n = edgeListToGraph n L.edges := by
  rfl

/-- Lookup table entry `f_v(c)` for a `SymmetricLayerSpec`. -/
def SymmetricLayerSpec.evalTable (L : SymmetricLayerSpec) (v c : ℕ) : Bool :=
  (L.tables.getD v []).getD c false

/-- Unfolding lemma for `SymmetricLayerSpec.evalTable`. -/
theorem SymmetricLayerSpec.evalTable_eq (L : SymmetricLayerSpec) (v c : ℕ) :
    L.evalTable v c = (L.tables.getD v []).getD c false := by
  rfl

/-- Bitmask encoding a Boolean vector `w : Fin k → Bool` as a natural number `< 2 ^ k`, with
bit `l` equal to `w l`. Used to index arbitrary master truth tables in Theorem 5.1. -/
def layerBitmask {k : ℕ} (w : Fin k → Bool) : ℕ :=
  (List.finRange k).foldl (fun acc l ↦ if w l = true then acc + 2 ^ l.val else acc) 0

/-- Unfolding lemma for `layerBitmask`. -/
theorem layerBitmask_eq {k : ℕ} (w : Fin k → Bool) :
    layerBitmask w =
      (List.finRange k).foldl (fun acc l ↦ if w l = true then acc + 2 ^ l.val else acc) 0 := by
  rfl

/-- Build an `MSyDS` on `Fin n` with symmetric local functions (from `SymmetricLayerSpec`s) and
arbitrary master functions (specified by full `2 ^ k`-entry Boolean truth tables indexed by
`layerBitmask`, matching Theorem 5.1, `special.tex:60-65`). -/
noncomputable def toSymmetricMSyDS (n : ℕ) (layers : List SymmetricLayerSpec)
    (masterTables : List (List Bool)) : MSyDS (Fin n) layers.length where
  graph l := (layers[l.val]).toGraph n
  localFn l v C :=
    (layers[l.val]).evalTable v.val (closedNbrCount ((layers[l.val]).toGraph n) C v)
  localFn_local l v := isLocalFunction_iff.mpr fun C₁ C₂ h ↦ by
    congr 1
    rw [closedNbrCount_eq_card_filter, closedNbrCount_eq_card_filter]
    congr 1
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hu, h1⟩ ↦ ⟨hu, h u hu ▸ h1⟩, fun ⟨hu, h2⟩ ↦ ⟨hu, (h u hu).symm ▸ h2⟩⟩
  masterFn v w :=
    (masterTables.getD v.val []).getD (layerBitmask w) false

/-- Left MSyDS `S₀` of a `SymmetricPairInstance`. -/
noncomputable def SymmetricPairInstance.toMSyDS₀ (x : SymmetricPairInstance) :
    MSyDS (Fin x.numNodes) x.layers₀.length :=
  toSymmetricMSyDS x.numNodes x.layers₀ x.masterTables₀

/-- Unfolding lemma for `SymmetricPairInstance.toMSyDS₀`. -/
theorem SymmetricPairInstance.toMSyDS₀_eq (x : SymmetricPairInstance) :
    x.toMSyDS₀ = toSymmetricMSyDS x.numNodes x.layers₀ x.masterTables₀ := by
  rfl

/-- Right MSyDS `S₁` of a `SymmetricPairInstance`. -/
noncomputable def SymmetricPairInstance.toMSyDS₁ (x : SymmetricPairInstance) :
    MSyDS (Fin x.numNodes) x.layers₁.length :=
  toSymmetricMSyDS x.numNodes x.layers₁ x.masterTables₁

/-- Unfolding lemma for `SymmetricPairInstance.toMSyDS₁`. -/
theorem SymmetricPairInstance.toMSyDS₁_eq (x : SymmetricPairInstance) :
    x.toMSyDS₁ = toSymmetricMSyDS x.numNodes x.layers₁ x.masterTables₁ := by
  rfl

/-- Every layer of `toSymmetricMSyDS` has symmetric local functions. -/
theorem toSymmetricMSyDS_allSymmetricLocal (n : ℕ) (layers : List SymmetricLayerSpec)
    (masterTables : List (List Bool)) :
    (toSymmetricMSyDS n layers masterTables).AllSymmetricLocal := by
  rw [MSyDS.allSymmetricLocal_iff]
  intro l v
  exact isSymmetricLocal_iff.mpr ⟨fun c ↦ (layers[l.val]).evalTable v.val c, fun _ ↦ rfl⟩

/-- Graph projection of `toSymmetricMSyDS`. -/
theorem toSymmetricMSyDS_graph (n : ℕ) (layers : List SymmetricLayerSpec)
    (masterTables : List (List Bool)) (l : Fin layers.length) :
    (toSymmetricMSyDS n layers masterTables).graph l = (layers[l.val]).toGraph n := by
  rfl

/-- Local function projection of `toSymmetricMSyDS`. -/
theorem toSymmetricMSyDS_localFn (n : ℕ) (layers : List SymmetricLayerSpec)
    (masterTables : List (List Bool)) (l : Fin layers.length) (v : Fin n) (C : Config (Fin n)) :
    (toSymmetricMSyDS n layers masterTables).localFn l v C =
      (layers[l.val]).evalTable v.val (closedNbrCount ((layers[l.val]).toGraph n) C v) := by
  rfl

/-- Master function projection of `toSymmetricMSyDS`. -/
theorem toSymmetricMSyDS_masterFn (n : ℕ) (layers : List SymmetricLayerSpec)
    (masterTables : List (List Bool)) (v : Fin n) (w : Fin layers.length → Bool) :
    (toSymmetricMSyDS n layers masterTables).masterFn v w =
      (masterTables.getD v.val []).getD (layerBitmask w) false := by
  rfl

/-! ### Polynomial-time certificates for evaluation primitives -/

/-- `inClosedNbrBool` is computable in polynomial time. -/
theorem computableInPolyTime_inClosedNbrBool {γ : Type} {encIn : γ ↪ List Bool}
    {edges : γ → List (ℕ × ℕ)} {v u : γ → ℕ}
    (hedges : ComputableInPolyTime edges encIn (encList (encPair encUnary encUnary)))
    (hv : ComputableInPolyTime v encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) :
    ComputableInPolyTime (fun x ↦ inClosedNbrBool (edges x) (v x) (u x)) encIn encBool := by
  unfold inClosedNbrBool
  have h1 : ComputableInPolyTime (fun x ↦ decide (u x = v x)) encIn encBool :=
    unary_eq' hu hv
  have h2 : ComputableInPolyTime (fun x ↦ decide ((v x, u x) ∈ edges x)) encIn encBool :=
    decide_mem hedges (hv.prod hu)
  have h3 : ComputableInPolyTime (fun x ↦ decide ((u x, v x) ∈ edges x)) encIn encBool :=
    decide_mem hedges (hu.prod hv)
  exact bool_or' (bool_or' h1 h2) h3

/-- `closedNbrCountBool` is computable in polynomial time (returning a unary natural). -/
theorem computableInPolyTime_closedNbrCountBool {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {edges : γ → List (ℕ × ℕ)} {w : γ → List Bool} {v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hedges : ComputableInPolyTime edges encIn (encList (encPair encUnary encUnary)))
    (hw : ComputableInPolyTime w encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ closedNbrCountBool (n x) (edges x) (w x) (v x))
      encIn encUnary := by
  unfold closedNbrCountBool
  have hrange : ComputableInPolyTime (fun x ↦ List.range (n x)) encIn (encList encUnary) :=
    range.comp hn
  have htest : ComputableInPolyTime
      (fun p : γ × ℕ ↦ inClosedNbrBool (edges p.1) (v p.1) p.2 && (w p.1).getD p.2 false)
      (encPair encIn encUnary) encBool := by
    have hin := computableInPolyTime_inClosedNbrBool
      (hedges.comp (fst encIn encUnary)) (hv.comp (fst encIn encUnary)) (snd encIn encUnary)
    have hbit := bitsGetDWithInput (hw.comp (fst encIn encUnary)) (snd encIn encUnary) false
    exact bool_and' hin hbit
  exact countPWithInput hrange htest

/-- `nodeDegreeBool` is computable in polynomial time (returning a unary natural). -/
theorem computableInPolyTime_nodeDegreeBool {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {edges : γ → List (ℕ × ℕ)} {v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hedges : ComputableInPolyTime edges encIn (encList (encPair encUnary encUnary)))
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ nodeDegreeBool (n x) (edges x) (v x)) encIn encUnary := by
  unfold nodeDegreeBool
  have hrange : ComputableInPolyTime (fun x ↦ List.range (n x)) encIn (encList encUnary) :=
    range.comp hn
  have htest : ComputableInPolyTime
      (fun p : γ × ℕ ↦
        (!decide (p.2 = v p.1)) &&
          (decide ((v p.1, p.2) ∈ edges p.1) || decide ((p.2, v p.1) ∈ edges p.1)))
      (encPair encIn encUnary) encBool := by
    have hne : ComputableInPolyTime (fun p : γ × ℕ ↦ !decide (p.2 = v p.1))
        (encPair encIn encUnary) encBool :=
      bool_not.comp (unary_eq' (snd encIn encUnary) (hv.comp (fst encIn encUnary)))
    have h1 : ComputableInPolyTime (fun p : γ × ℕ ↦ decide ((v p.1, p.2) ∈ edges p.1))
        (encPair encIn encUnary) encBool :=
      decide_mem (hedges.comp (fst encIn encUnary))
        ((hv.comp (fst encIn encUnary)).prod (snd encIn encUnary))
    have h2 : ComputableInPolyTime (fun p : γ × ℕ ↦ decide ((p.2, v p.1) ∈ edges p.1))
        (encPair encIn encUnary) encBool :=
      decide_mem (hedges.comp (fst encIn encUnary))
        ((snd encIn encUnary).prod (hv.comp (fst encIn encUnary)))
    exact bool_and' hne (bool_or' h1 h2)
  exact countPWithInput hrange htest

/-- `evalThresholdLayerNode` is computable in polynomial time. -/
theorem computableInPolyTime_evalThresholdLayerNode {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {L : γ → ThresholdLayerSpec} {w : γ → List Bool} {v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hL : ComputableInPolyTime L encIn encThresholdLayer)
    (hw : ComputableInPolyTime w encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ evalThresholdLayerNode (n x) (L x) (w x) (v x))
      encIn encBool := by
  unfold evalThresholdLayerNode
  have hthr : ComputableInPolyTime (fun x ↦ (L x).thresholds.getD (v x) 0) encIn encNat :=
    listGetDWithInput (encThresholdLayer_thresholds_polyTime hL) hv 0
  have hcnt : ComputableInPolyTime
      (fun x ↦ closedNbrCountBool (n x) (L x).edges (w x) (v x)) encIn encNat :=
    unary_to_binary.comp
      (computableInPolyTime_closedNbrCountBool hn (encThresholdLayer_edges_polyTime hL) hw hv)
  exact binary_le' hthr hcnt

/-- `evalThresholdOrNode` is computable in polynomial time. -/
theorem computableInPolyTime_evalThresholdOrNode {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {layers : γ → List ThresholdLayerSpec} {w : γ → List Bool} {v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hlayers : ComputableInPolyTime layers encIn (encList encThresholdLayer))
    (hw : ComputableInPolyTime w encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ evalThresholdOrNode (n x) (layers x) (w x) (v x))
      encIn encBool := by
  unfold evalThresholdOrNode
  exact anyWithInput hlayers
    (computableInPolyTime_evalThresholdLayerNode
      (hn.comp (fst encIn encThresholdLayer))
      (snd encIn encThresholdLayer)
      (hw.comp (fst encIn encThresholdLayer))
      (hv.comp (fst encIn encThresholdLayer)))

/-- `evalThresholdAndNode` is computable in polynomial time. -/
theorem computableInPolyTime_evalThresholdAndNode {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {layers : γ → List ThresholdLayerSpec} {w : γ → List Bool} {v : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hlayers : ComputableInPolyTime layers encIn (encList encThresholdLayer))
    (hw : ComputableInPolyTime w encIn encBits)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x ↦ evalThresholdAndNode (n x) (layers x) (w x) (v x))
      encIn encBool := by
  unfold evalThresholdAndNode
  exact allWithInput hlayers
    (computableInPolyTime_evalThresholdLayerNode
      (hn.comp (fst encIn encThresholdLayer))
      (snd encIn encThresholdLayer)
      (hw.comp (fst encIn encThresholdLayer))
      (hv.comp (fst encIn encThresholdLayer)))

/-! ### Subtype encoding helper for promise / restricted-domain `P` theorems -/

/-- Canonical restriction of an encoding `enc` to a subtype `{x : α // R x}`. -/
def encSubtype {α : Type} (enc : α ↪ List Bool) (R : α → Prop) : Subtype R ↪ List Bool :=
  (Function.Embedding.subtype R).trans enc

/-- Unfolding lemma for `encSubtype`. -/
theorem encSubtype_apply {α : Type} (enc : α ↪ List Bool) (R : α → Prop) (x : Subtype R) :
    encSubtype enc R x = enc x.1 := by
  rfl

/-- Lifting a polynomial-time function into a subtype encoded by `encSubtype`. -/
theorem computableInPolyTime_subtype_mk {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {R : β → Prop} {f : α → β} (hf : ComputableInPolyTime f encA encB) (hR : ∀ a, R (f a)) :
    ComputableInPolyTime (fun a ↦ (⟨f a, hR a⟩ : Subtype R)) encA (encSubtype encB R) := by
  rcases hf with ⟨t, s, ht, hs, hf⟩
  exact ⟨t, s, ht, hs, hf⟩

/-- If a polynomial-time Boolean function `f : α → Bool` decides membership in `A` on all instances
satisfying `R`, then the restricted decision problem on `Subtype R` belongs to `Cslib.Complexity.P`
with respect to `encSubtype enc R`. -/
theorem mem_P_subtype_of_decider {α : Type} {enc : α ↪ List Bool} {R : α → Prop} {A : Set α}
    (f : α → Bool) (hf : ComputableInPolyTime f enc encBool)
    (hA : ∀ x : α, R x → (x ∈ A ↔ f x = true)) :
    {x : Subtype R | x.1 ∈ A} ∈ Cslib.Complexity.P (encSubtype enc R) := by
  refine ⟨fun x ↦ f x.1, ?_, fun x ↦ hA x.1 x.2⟩
  exact hf.comp (ComputableInPolyTime.of_eq (f := Subtype.val) fun _ ↦ rfl)

end Papers.arxiv_2503_12684
