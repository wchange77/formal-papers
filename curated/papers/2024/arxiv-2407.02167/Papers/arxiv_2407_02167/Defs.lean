module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathalie Bertrand, Pranav Ghorpade, Sasha
   Rubin, Bernhard Scholz, Pavle Subotic, "Reusable Formal Verification of DAG-based Consensus
   Protocols", arXiv:2407.02167, https://arxiv.org/abs/2407.02167. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems
public import CslibFrontier.Computability.Distributed.PartialSynchrony.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Sublists
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Core Definitions, Causal Histories, Refinement, and BAB Safety Reduction

Core mathematical carriers and theorems for the formalization of Bertrand, Ghorpade, Rubin,
Scholz, and Subotić, *Reusable Formal Verification of DAG-based Consensus Protocols*
(`arXiv:2407.02167`).

## Main definitions

* `Papers.arxiv_2407_02167.LocalDAG`: general local directed graph per process with induced
  causal history (`LocalDAG.causalHistory`, `LocalDAG.inducedSubDAG`).
* `Papers.arxiv_2407_02167.ConsistentCausalHistory`: Property 1 (`main.tex:165-167`).
* `Papers.arxiv_2407_02167.Vertex`: recursive "causal histories as vertices" carrier
  (`main.tex:160`, `main.tex:291-294`, Listing 1 `VertexSet`), with `Vertex.causalHistory`
  and `Vertex.Reaches` / `Vertex.StrictReaches`.
* `Papers.arxiv_2407_02167.AnchorAgreement`: Property 2 (`main.tex:196-198`).
* `Papers.arxiv_2407_02167.deterministicTopoSort`, `Papers.arxiv_2407_02167.deliverUpTo`:
  deterministic topological sorting (via `Cslib.Algorithms.Lean.DFS.topologicalSort`) and
  incremental causal-history delivery across frames (`main.tex:202-208`).
* `Papers.arxiv_2407_02167.BABIntegrity`, `Papers.arxiv_2407_02167.BABTotalOrder`,
  `Papers.arxiv_2407_02167.BABCausalOrder`: Byzantine Atomic Broadcast safety predicates
  (`main.tex:133-138`, `main.tex:207`).
* `Papers.arxiv_2407_02167.StutteringRefinementOn`: invariant-guarded TLA+ interface
  refinement over `Cslib.LTS` (`main.tex:465-494`).

## Main results

* `Papers.arxiv_2407_02167.quorum_inter_honest`,
  `Papers.arxiv_2407_02167.quorum_inter_honest_two_f_add_one`: Byzantine quorum intersection
  under `3 * f < Fintype.card P` (via `Cslib.Distributed.PartialSynchrony.quorum_inter_notMem` and
  `Cslib.Distributed.ByzantineQuorum.thresholdQuorums`).
* `Papers.arxiv_2407_02167.Vertex.not_strictReaches_self`: strict acyclicity of recursive
  vertices (`main.tex:163`).
* `Papers.arxiv_2407_02167.consistentCausalHistory_of_downwardClosed`: downward-closed local
  DAGs of recursive vertices automatically satisfy Property 1 (`main.tex:291-294`).
* `Papers.arxiv_2407_02167.bab_safety_of_consistentCausalHistory_and_anchorAgreement`:
  Property 1 + Property 2 imply BAB Integrity, Total Order, and Causal Order (`main.tex:207`).
* `Papers.arxiv_2407_02167.StutteringRefinementOn.preserves_invariant`: safety invariants pull
  back along interface refinements (`main.tex:465-494`).
-/

public section

namespace Papers.arxiv_2407_02167

open Cslib Cslib.Algorithms.Lean.DFS Cslib.Distributed.ByzantineQuorum
open scoped List

/-! ### Byzantine Threshold and Quorum Intersection -/

/-- Under the Byzantine fault threshold `3 * f < n` (`main.tex:125`, `main.tex:534`) with at most
`f` faulty processes, any two quorums of size at least `n - f` intersect in a correct process. -/
theorem quorum_inter_honest {P : Type*} [Fintype P] [DecidableEq P]
    {F Q₁ Q₂ : Finset P} {f : ℕ}
    (hthresh : 3 * f < Fintype.card P)
    (hF : F.card ≤ f)
    (hQ₁ : Fintype.card P - f ≤ Q₁.card)
    (hQ₂ : Fintype.card P - f ≤ Q₂.card) :
    ∃ p ∈ Q₁ ∩ Q₂, p ∉ F := by
  have hdis := isThresholdDisseminationQuorumSystem_thresholdQuorums_sub (P := P) hthresh
  have hQ₁' : Q₁ ∈ (thresholdQuorums P (Fintype.card P - f)).quorums :=
    mem_thresholdQuorums_iff.2 hQ₁
  have hQ₂' : Q₂ ∈ (thresholdQuorums P (Fintype.card P - f)).quorums :=
    mem_thresholdQuorums_iff.2 hQ₂
  exact Cslib.Distributed.PartialSynchrony.quorum_inter_notMem (by omega)

/-- Two sets of processes whose sizes are at least `n - f` and `f + 1` intersect in at least one
process (used by reliable-broadcast protocols such as ES BullShark). -/
theorem quorum_inter_nonempty {P : Type*} [Fintype P] [DecidableEq P]
    {Q₁ Q₂ : Finset P} {f : ℕ}
    (hQ₁ : Fintype.card P - f ≤ Q₁.card)
    (hQ₂ : f + 1 ≤ Q₂.card) :
    (Q₁ ∩ Q₂).Nonempty := by
  have hiu := Finset.card_union_add_card_inter Q₁ Q₂
  have hu : (Q₁ ∪ Q₂).card ≤ Fintype.card P := Finset.card_le_univ _
  exact Finset.card_pos.1 (by omega)

/-- Under `3 * f < n` and `F.card ≤ f`, any set of size at least `n - f` and any set of size at
least `2 * f + 1` intersect in a correct process. -/
theorem quorum_inter_honest_two_f_add_one {P : Type*} [Fintype P] [DecidableEq P]
    {F Q₁ Q₂ : Finset P} {f : ℕ}
    (hthresh : 3 * f < Fintype.card P)
    (hF : F.card ≤ f)
    (hQ₁ : Fintype.card P - f ≤ Q₁.card)
    (hQ₂ : 2 * f + 1 ≤ Q₂.card) :
    ∃ p ∈ Q₁ ∩ Q₂, p ∉ F :=
  Cslib.Distributed.PartialSynchrony.quorum_inter_notMem (by omega)

/-! ### General Local DAGs and Property 1 (Consistent Causal History) -/

/-- A local directed graph over vertex type `V`, storing its vertex set and directed reference
relation (`edge u v` means `u` references `v`, `main.tex:161`). -/
@[ext]
structure LocalDAG (V : Type*) where
  /-- Vertices currently present in the local DAG. -/
  vertices : Set V
  /-- Directed reference edge `u → v` inside the local DAG. -/
  edge : V → V → Prop

/-- Reachability inside a `LocalDAG` along directed reference edges staying within `G.vertices`. -/
def LocalDAG.Reaches {V : Type*} (G : LocalDAG V) (u v : V) : Prop :=
  u ∈ G.vertices ∧
    Relation.ReflTransGen (fun x y ↦ x ∈ G.vertices ∧ y ∈ G.vertices ∧ G.edge x y) u v

/-- The causal history of a vertex `v` inside a `LocalDAG`: all vertices reachable from `v` via
directed reference paths (`main.tex:166`). -/
def LocalDAG.causalHistory {V : Type*} (G : LocalDAG V) (v : V) : Set V :=
  {u | G.Reaches v u}

/-- Membership characterization for `LocalDAG.causalHistory`. -/
theorem LocalDAG.mem_causalHistory_iff {V : Type*} {G : LocalDAG V} {v u : V} :
    u ∈ G.causalHistory v ↔
      v ∈ G.vertices ∧
        Relation.ReflTransGen (fun x y ↦ x ∈ G.vertices ∧ y ∈ G.vertices ∧ G.edge x y) v u := by
  rfl

/-- The sub-DAG rooted at `v` inside `G`, retaining the vertices in `G.causalHistory v` and the
reference edges between them (`main.tex:166`). -/
def LocalDAG.inducedSubDAG {V : Type*} (G : LocalDAG V) (v : V) : LocalDAG V where
  vertices := G.causalHistory v
  edge := fun x y ↦ x ∈ G.causalHistory v ∧ y ∈ G.causalHistory v ∧ G.edge x y

/-- **Property 1 (Consistent Causal History)** (`main.tex:165-167`):
If a vertex `v` appears in the local DAGs of any two correct processes `p, q ∉ F`, then the
sub-DAG rooted at `v` (the causal history of `v`) is identical in both. -/
def ConsistentCausalHistory {P V : Type*} (F : Finset P) (G : P → LocalDAG V) : Prop :=
  ∀ p q, p ∉ F → q ∉ F → ∀ v,
    v ∈ (G p).vertices → v ∈ (G q).vertices →
      (G p).inducedSubDAG v = (G q).inducedSubDAG v

/-- Under `ConsistentCausalHistory`, any vertex present in both correct local DAGs has the exact
same causal history vertex set. -/
theorem ConsistentCausalHistory.causalHistory_eq {P V : Type*} {F : Finset P}
    {G : P → LocalDAG V} (hCCH : ConsistentCausalHistory F G)
    {p q : P} (hp : p ∉ F) (hq : q ∉ F) {v : V}
    (hvp : v ∈ (G p).vertices) (hvq : v ∈ (G q).vertices) :
    (G p).causalHistory v = (G q).causalHistory v :=
  congrArg LocalDAG.vertices (hCCH p q hp hq v hvp hvq)

/-! ### Causal Histories as Recursive Vertices (Section 3.1, Listing 1) -/

/-- A recursive DAG vertex storing its creation round, creator process ID, proposed block, and list
of direct parent references (`main.tex:160`, `main.tex:178`, `main.tex:291-294`, Listing 1
`VertexSet`). Because references are embedded recursively, each vertex carries its entire causal
history. -/
inductive Vertex (P B : Type*) : Type _
  | mk (round : ℕ) (creator : P) (block : B) (references : List (Vertex P B)) : Vertex P B

namespace Vertex

/-- Creation round of a vertex (`0` for unstructured DAGs or genesis layer). -/
@[expose] def round {P B : Type*} : Vertex P B → ℕ
  | .mk r _ _ _ => r

/-- Creator process ID of a vertex. -/
@[expose] def creator {P B : Type*} : Vertex P B → P
  | .mk _ c _ _ => c

/-- Proposed block payload carried by a vertex. -/
@[expose] def block {P B : Type*} : Vertex P B → B
  | .mk _ _ b _ => b

/-- Direct references (outgoing edges) of a vertex. -/
@[expose] def references {P B : Type*} : Vertex P B → List (Vertex P B)
  | .mk _ _ _ refs => refs

@[simp] theorem round_mk {P B : Type*} (r : ℕ) (c : P) (b : B) (refs : List (Vertex P B)) :
    (Vertex.mk r c b refs).round = r := rfl

@[simp] theorem creator_mk {P B : Type*} (r : ℕ) (c : P) (b : B) (refs : List (Vertex P B)) :
    (Vertex.mk r c b refs).creator = c := rfl

@[simp] theorem block_mk {P B : Type*} (r : ℕ) (c : P) (b : B) (refs : List (Vertex P B)) :
    (Vertex.mk r c b refs).block = b := rfl

@[simp] theorem references_mk {P B : Type*} (r : ℕ) (c : P) (b : B) (refs : List (Vertex P B)) :
    (Vertex.mk r c b refs).references = refs := rfl

/-- Structural size of a vertex (one plus the sum of sizes of its direct references), used to prove
acyclicity and well-founded recursion. -/
def size {P B : Type*} : Vertex P B → ℕ
  | .mk _ _ _ refs => 1 + sizeList refs
where
  /-- Sum of structural sizes of a list of vertices. -/
  sizeList : List (Vertex P B) → ℕ
    | [] => 0
    | v :: vs => size v + sizeList vs

private theorem size_lt_sizeList_of_mem {P B : Type*} {u : Vertex P B}
    {refs : List (Vertex P B)} (hu : u ∈ refs) :
    u.size ≤ size.sizeList refs := by
  induction refs with
  | nil => cases hu
  | cons v vs ih =>
    simp only [size.sizeList]
    rcases List.mem_cons.1 hu with rfl | hmem
    · omega
    · have := ih hmem
      omega

/-- Every vertex has positive structural size (`1 ≤ v.size`). -/
theorem one_le_size {P B : Type*} (v : Vertex P B) : 1 ≤ v.size := by
  cases v with
  | mk _ _ _ _ => simp only [size]; omega

/-- Every direct reference of `v` has strictly smaller structural size than `v`. -/
theorem size_lt_of_mem_references {P B : Type*} {v u : Vertex P B} (hu : u ∈ v.references) :
    u.size < v.size := by
  cases v with
  | mk r c b refs =>
    simp only [references_mk] at hu
    have hle := size_lt_sizeList_of_mem hu
    simp only [size]
    omega

/-- Decidable equality for `Vertex` when `P` and `B` have decidable equality. -/
def decEq {P B : Type*} [DecidableEq P] [DecidableEq B] :
    (v₁ v₂ : Vertex P B) → Decidable (v₁ = v₂)
  | .mk r₁ c₁ b₁ refs₁, .mk r₂ c₂ b₂ refs₂ =>
    if hr : r₁ = r₂ then
      if hc : c₁ = c₂ then
        if hb : b₁ = b₂ then
          match decEqList refs₁ refs₂ with
          | isTrue hrefs => isTrue (by subst hr hc hb hrefs; rfl)
          | isFalse hrefs => isFalse (by intro h; cases h; exact hrefs rfl)
        else isFalse (by intro h; cases h; exact hb rfl)
      else isFalse (by intro h; cases h; exact hc rfl)
    else isFalse (by intro h; cases h; exact hr rfl)
where
  /-- Decidable equality for lists of vertices. -/
  decEqList : (l₁ l₂ : List (Vertex P B)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      match decEq x y, decEqList xs ys with
      | isTrue hxy, isTrue hxs => isTrue (by subst hxy hxs; rfl)
      | isFalse hxy, _ => isFalse (by intro h; cases h; exact hxy rfl)
      | _, isFalse hxs => isFalse (by intro h; cases h; exact hxs rfl)

instance {P B : Type*} [DecidableEq P] [DecidableEq B] : DecidableEq (Vertex P B) :=
  decEq

/-- Dyck-bracketed preorder serialization of a recursive vertex into a list of tokens
`WithBot (ℕ ×ₗ P ×ₗ B)`, where `WithBot.some (r, c, b)` opens a vertex and `⊥` closes it. -/
def encode {P B : Type*} : Vertex P B → List (WithBot (ℕ ×ₗ P ×ₗ B))
  | .mk r c b refs => WithBot.some (toLex (r, toLex (c, b))) :: encodeList refs ++ [⊥]
where
  /-- Concatenated preorder encodings of a list of vertices. -/
  encodeList : List (Vertex P B) → List (WithBot (ℕ ×ₗ P ×ₗ B))
    | [] => []
    | v :: vs => encode v ++ encodeList vs

private theorem encode_append_inj {P B : Type*} :
    ∀ {v₁ v₂ : Vertex P B} {rest₁ rest₂ : List (WithBot (ℕ ×ₗ P ×ₗ B))},
      encode v₁ ++ rest₁ = encode v₂ ++ rest₂ → v₁ = v₂ ∧ rest₁ = rest₂
  | .mk r₁ c₁ b₁ refs₁, .mk r₂ c₂ b₂ refs₂, rest₁, rest₂, h => by
    simp only [encode, List.cons_append, List.append_assoc, List.cons.injEq,
      WithBot.coe_inj] at h
    rcases h with ⟨hhead, htail⟩
    have hr : r₁ = r₂ := congrArg (fun x ↦ (ofLex x).1) hhead
    have hcb := congrArg (fun x ↦ ofLex (ofLex x).2) hhead
    have hc : c₁ = c₂ := congrArg Prod.fst hcb
    have hb : b₁ = b₂ := congrArg Prod.snd hcb
    subst hr hc hb
    have hlist :
        ∀ (l₁ l₂ : List (Vertex P B)) (t₁ t₂ : List (WithBot (ℕ ×ₗ P ×ₗ B))),
          (∀ u ∈ l₁, ∀ w s₁ s₂, encode u ++ s₁ = encode w ++ s₂ → u = w ∧ s₁ = s₂) →
          encode.encodeList l₁ ++ (⊥ : WithBot (ℕ ×ₗ P ×ₗ B)) :: t₁ =
            encode.encodeList l₂ ++ (⊥ : WithBot (ℕ ×ₗ P ×ₗ B)) :: t₂ →
          l₁ = l₂ ∧ t₁ = t₂ := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ t₁ t₂ _ hl
        cases l₂ with
        | nil =>
          simp only [encode.encodeList, List.nil_append, List.cons.injEq, true_and] at hl
          exact ⟨rfl, hl⟩
        | cons w ws =>
          cases w with
          | mk _ _ _ _ =>
            simp [encode.encodeList, encode] at hl
      | cons u us ih =>
        intro l₂ t₁ t₂ hu hl
        cases l₂ with
        | nil =>
          cases u with
          | mk _ _ _ _ =>
            simp [encode.encodeList, encode] at hl
        | cons w ws =>
          simp only [encode.encodeList, List.append_assoc] at hl
          obtain ⟨huw, hrest⟩ := hu u List.mem_cons_self w _ _ hl
          subst huw
          obtain ⟨hus, ht⟩ := ih ws t₁ t₂ (fun x hx ↦ hu x (List.mem_cons_of_mem _ hx)) hrest
          exact ⟨congrArg (u :: ·) hus, ht⟩
    have hrec : ∀ u ∈ refs₁, ∀ w s₁ s₂, encode u ++ s₁ = encode w ++ s₂ → u = w ∧ s₁ = s₂ := by
      intro u hu w s₁ s₂ hsub
      exact encode_append_inj hsub
    obtain ⟨hrefs, hrest⟩ := hlist refs₁ refs₂ rest₁ rest₂ hrec (by simpa using htail)
    subst hrefs hrest
    exact ⟨rfl, rfl⟩
termination_by v₁ _ _ _ _ => v₁.size
decreasing_by exact size_lt_of_mem_references (by simpa [Vertex.references] using hu)

/-- Preorder serialization `Vertex.encode` is injective. -/
theorem encode_injective {P B : Type*} : Function.Injective (encode (P := P) (B := B)) := by
  intro v₁ v₂ h
  have := encode_append_inj (rest₁ := []) (rest₂ := []) (by simpa using h)
  exact this.1

/-- Canonical computable linear order on `Vertex P B` induced by lexicographic preorder
serialization whenever `P` and `B` carry linear orders. -/
@[instance_reducible]
def linearOrder {P B : Type*} [LinearOrder P] [LinearOrder B] : LinearOrder (Vertex P B) :=
  let lo := LinearOrder.lift' (f := encode) encode_injective
  { lo with
    toDecidableEq := decEq
    compare_eq_compareOfLessAndEq := fun a b ↦ by
      rw [lo.compare_eq_compareOfLessAndEq]; congr 1 }

/-- Canonical `LinearOrder` instance on `Vertex P B` whenever `P` and `B` are linearly ordered. -/
instance instLinearOrder {P B : Type*} [LinearOrder P] [LinearOrder B] :
    LinearOrder (Vertex P B) :=
  linearOrder

/-- Direct reference edge relation `DirectRef v u` (`u ∈ v.references`). -/
def DirectRef {P B : Type*} (v u : Vertex P B) : Prop :=
  u ∈ v.references

/-- Reflexive-transitive causal reachability `v ⟶* u` along direct references. -/
def Reaches {P B : Type*} (v u : Vertex P B) : Prop :=
  Relation.ReflTransGen DirectRef v u

/-- Strict (non-empty path) causal reachability `v ⟶+ u` along direct references. -/
def StrictReaches {P B : Type*} (v u : Vertex P B) : Prop :=
  Relation.TransGen DirectRef v u

/-- Reflexivity of `Vertex.Reaches`. -/
theorem Reaches.refl {P B : Type*} (v : Vertex P B) : Reaches v v :=
  Relation.ReflTransGen.refl

/-- Transitivity of `Vertex.Reaches`. -/
theorem Reaches.trans {P B : Type*} {u v w : Vertex P B}
    (h₁ : Reaches u v) (h₂ : Reaches v w) : Reaches u w :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A direct reference is a strict causal reachability edge. -/
theorem StrictReaches.single {P B : Type*} {v u : Vertex P B} (h : u ∈ v.references) :
    StrictReaches v u :=
  Relation.TransGen.single h

/-- Strict reachability implies reflexive-transitive reachability. -/
theorem StrictReaches.toReaches {P B : Type*} {v u : Vertex P B} (h : StrictReaches v u) :
    Reaches v u :=
  Relation.TransGen.to_reflTransGen h

/-- Structural size strictly decreases along every non-empty reference path. -/
theorem size_lt_of_strictReaches {P B : Type*} {v u : Vertex P B} (h : StrictReaches v u) :
    u.size < v.size := by
  induction h with
  | single hstep => exact size_lt_of_mem_references hstep
  | tail _ hstep ih => exact lt_trans (size_lt_of_mem_references hstep) ih

/-- Structural size weakly decreases along every reference path. -/
theorem size_le_of_reaches {P B : Type*} {v u : Vertex P B} (h : Reaches v u) :
    u.size ≤ v.size := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans (le_of_lt (size_lt_of_mem_references hstep)) ih

/-- **Acyclicity of recursive vertices** (`main.tex:163`): no vertex can strictly reach itself via
reference paths. -/
theorem not_strictReaches_self {P B : Type*} (v : Vertex P B) : ¬ StrictReaches v v :=
  fun h ↦ lt_irrefl v.size (size_lt_of_strictReaches h)

/-- Antisymmetry of `Vertex.Reaches`: mutually reachable vertices are identical. -/
theorem Reaches.antisymm {P B : Type*} {u v : Vertex P B}
    (huv : Reaches u v) (hvu : Reaches v u) : u = v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 huv with rfl | hstrict
  · rfl
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 hvu with rfl | hstrict'
    · rfl
    · exact absurd (Relation.TransGen.trans hstrict hstrict') (not_strictReaches_self u)

/-- Finite causal history of a recursive vertex: `v` together with the causal histories of all its
direct references (`main.tex:166`, `main.tex:292`). -/
def causalHistory {P B : Type*} [DecidableEq P] [DecidableEq B] :
    Vertex P B → Finset (Vertex P B)
  | v@(.mk _ _ _ refs) => insert v (causalHistoryList refs)
where
  /-- Union of causal histories of a list of vertices. -/
  causalHistoryList : List (Vertex P B) → Finset (Vertex P B)
    | [] => ∅
    | u :: us => causalHistory u ∪ causalHistoryList us

private theorem mem_causalHistoryList_iff {P B : Type*} [DecidableEq P] [DecidableEq B]
    {refs : List (Vertex P B)} {x : Vertex P B} :
    x ∈ causalHistory.causalHistoryList refs ↔ ∃ u ∈ refs, x ∈ causalHistory u := by
  induction refs with
  | nil => simp [causalHistory.causalHistoryList]
  | cons u us ih =>
    simp only [causalHistory.causalHistoryList, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨w, hw, hx⟩)
      · exact ⟨u, Or.inl rfl, h⟩
      · exact ⟨w, Or.inr hw, hx⟩
    · rintro ⟨w, rfl | hw, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨w, hw, hx⟩

/-- Every vertex belongs to its own causal history. -/
theorem self_mem_causalHistory {P B : Type*} [DecidableEq P] [DecidableEq B] (v : Vertex P B) :
    v ∈ causalHistory v := by
  cases v with
  | mk r c b refs => simp [causalHistory]

/-- Membership in `Vertex.causalHistory v` is equivalent to `Vertex.Reaches v`. -/
theorem mem_causalHistory_iff_reaches {P B : Type*} [DecidableEq P] [DecidableEq B]
    {v x : Vertex P B} : x ∈ causalHistory v ↔ Reaches v x := by
  induction h : v.size using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    cases v with
    | mk r c b refs =>
      simp only [causalHistory, Finset.mem_insert, mem_causalHistoryList_iff]
      constructor
      · rintro (rfl | ⟨u, hu, hxu⟩)
        · exact Reaches.refl _
        · have hlt : u.size < (Vertex.mk r c b refs).size := size_lt_of_mem_references hu
          have hreach : Reaches u x := (ih u.size (h ▸ hlt) rfl).1 hxu
          exact Relation.ReflTransGen.head hu hreach
      · intro hreach
        cases hreach using Relation.ReflTransGen.head_induction_on with
        | refl => exact Or.inl rfl
        | head hstep htail _ =>
          right
          refine ⟨_, hstep, ?_⟩
          have hlt : _ < (Vertex.mk r c b refs).size := size_lt_of_mem_references hstep
          exact (ih _ (h ▸ hlt) rfl).2 htail

/-- Direct references of `v` belong to `causalHistory v`. -/
theorem mem_causalHistory_of_mem_references {P B : Type*} [DecidableEq P] [DecidableEq B]
    {v u : Vertex P B} (hu : u ∈ v.references) : u ∈ causalHistory v :=
  mem_causalHistory_iff_reaches.2 (Relation.ReflTransGen.single hu)

/-- Transitivity of causal history membership. -/
theorem mem_causalHistory_trans {P B : Type*} [DecidableEq P] [DecidableEq B]
    {v u w : Vertex P B} (hu : u ∈ causalHistory v) (hw : w ∈ causalHistory u) :
    w ∈ causalHistory v :=
  mem_causalHistory_iff_reaches.2
    ((mem_causalHistory_iff_reaches.1 hu).trans (mem_causalHistory_iff_reaches.1 hw))

/-- A vertex `u ∈ v.causalHistory` is either `v` itself or lies in the causal history of a direct
reference of `v`. -/
theorem mem_causalHistory_cases {P B : Type*} [DecidableEq P] [DecidableEq B]
    {v u : Vertex P B} (hu : u ∈ causalHistory v) :
    u = v ∨ ∃ w ∈ v.references, u ∈ causalHistory w := by
  cases v with
  | mk r c b refs =>
    simp only [causalHistory, Finset.mem_insert, mem_causalHistoryList_iff] at hu
    exact hu

/-- Every vertex in `causalHistory v` has structural size at most `v.size`. -/
theorem size_le_of_mem_causalHistory {P B : Type*} [DecidableEq P] [DecidableEq B]
    {v u : Vertex P B} (hu : u ∈ causalHistory v) : u.size ≤ v.size :=
  size_le_of_reaches (mem_causalHistory_iff_reaches.1 hu)

/-- A strict member `u ≠ v` of `causalHistory v` has strictly smaller structural size than `v`. -/
theorem size_lt_of_mem_causalHistory_ne {P B : Type*} [DecidableEq P] [DecidableEq B]
    {v u : Vertex P B} (hu : u ∈ causalHistory v) (hne : u ≠ v) : u.size < v.size := by
  have hreach := mem_causalHistory_iff_reaches.1 hu
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with rfl | hstrict
  · exact absurd rfl hne
  · exact size_lt_of_strictReaches hstrict

/-- A set of vertices is downward-closed when every direct reference of a vertex in the set also
lies in the set (`main.tex:162`: buffer/causal-readiness condition). -/
def DownwardClosed {P B : Type*} (S : Set (Vertex P B)) : Prop :=
  ∀ v ∈ S, ∀ u ∈ v.references, u ∈ S

/-- Characterization of `Vertex.DownwardClosed`. -/
theorem downwardClosed_iff {P B : Type*} {S : Set (Vertex P B)} :
    DownwardClosed S ↔ ∀ v ∈ S, ∀ u ∈ v.references, u ∈ S :=
  Iff.rfl

/-- Constructor for `Vertex.DownwardClosed`. -/
theorem DownwardClosed.mk {P B : Type*} {S : Set (Vertex P B)}
    (h : ∀ v ∈ S, ∀ u ∈ v.references, u ∈ S) : DownwardClosed S := h

/-- Elimination for `Vertex.DownwardClosed`. -/
theorem DownwardClosed.mem_of_mem_references {P B : Type*} {S : Set (Vertex P B)}
    (hS : DownwardClosed S) {v u : Vertex P B} (hv : v ∈ S) (hu : u ∈ v.references) : u ∈ S :=
  hS v hv u hu

/-- In a downward-closed set of vertices, every vertex reachable from `v ∈ S` lies in `S`. -/
theorem DownwardClosed.mem_of_reaches {P B : Type*} {S : Set (Vertex P B)}
    (hS : DownwardClosed S) {v u : Vertex P B} (hv : v ∈ S) (hreach : Reaches v u) :
    u ∈ S := by
  induction hreach with
  | refl => exact hv
  | tail _ hstep ih => exact hS _ ih _ hstep

/-- Embedding a set of recursive vertices as a `LocalDAG` whose edges are the intrinsic direct
references. -/
def toLocalDAG {P B : Type*} (S : Set (Vertex P B)) : LocalDAG (Vertex P B) where
  vertices := S
  edge := DirectRef

/-- On a downward-closed set `S`, local reachability in `toLocalDAG S` coincides with intrinsic
`Vertex.Reaches`. -/
theorem toLocalDAG_reaches_iff {P B : Type*} {S : Set (Vertex P B)}
    (hS : DownwardClosed S) {v u : Vertex P B} (hv : v ∈ S) :
    (toLocalDAG S).Reaches v u ↔ Reaches v u := by
  constructor
  · rintro ⟨_, hpath⟩
    induction hpath with
    | refl => exact Reaches.refl _
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih hstep.2.2
  · intro hreach
    refine ⟨hv, ?_⟩
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | tail hprev hstep ih =>
      have hmid : _ ∈ S := hS.mem_of_reaches hv hprev
      have hend : _ ∈ S := hS _ hmid _ hstep
      exact Relation.ReflTransGen.tail ih ⟨hmid, hend, hstep⟩

/-- On a downward-closed set `S`, the induced sub-DAG rooted at `v ∈ S` depends solely on `v`,
not on `S`. -/
theorem toLocalDAG_inducedSubDAG_eq {P B : Type*} {S : Set (Vertex P B)}
    (hS : DownwardClosed S) {v : Vertex P B} (hv : v ∈ S) :
    (toLocalDAG S).inducedSubDAG v =
      ⟨{u | Reaches v u}, fun x y ↦ Reaches v x ∧ Reaches v y ∧ DirectRef x y⟩ := by
  ext u
  · change (toLocalDAG S).Reaches v u ↔ Reaches v u
    exact toLocalDAG_reaches_iff hS hv
  · change ((toLocalDAG S).Reaches v u ∧ (toLocalDAG S).Reaches v _ ∧ DirectRef u _) ↔
      (Reaches v u ∧ Reaches v _ ∧ DirectRef u _)
    simp only [toLocalDAG_reaches_iff hS hv]

/-- **Section 3.1 Causal Histories as Vertices satisfy Property 1** (`main.tex:291-294`):
whenever every correct process maintains a downward-closed set of recursive vertices, the resulting
family of local DAGs satisfies `ConsistentCausalHistory` (Property 1). -/
theorem consistentCausalHistory_of_downwardClosed {P B : Type*} {F : Finset P}
    {S : P → Set (Vertex P B)} (hclosed : ∀ p, p ∉ F → DownwardClosed (S p)) :
    ConsistentCausalHistory F (fun p ↦ toLocalDAG (S p)) := by
  intro p q hp hq v hvp hvq
  rw [toLocalDAG_inducedSubDAG_eq (hclosed p hp) hvp,
    toLocalDAG_inducedSubDAG_eq (hclosed q hq) hvq]

end Vertex

/-! ### Property 2 (Anchor Agreement) and Incremental Causal Delivery -/

/-- **Property 2 (Anchor Agreement)** (`main.tex:196-198`):
For every frame `x` and any two correct processes `p, q ∉ F`, if both have selected anchor sets
(`A p x = some S₁` and `A q x = some S₂`, representing `≠ Nil`), then `S₁ = S₂`. -/
def AnchorAgreement {P V : Type*} (F : Finset P) (A : P → ℕ → Option (Finset V)) : Prop :=
  ∀ p q, p ∉ F → q ∉ F → ∀ x S₁ S₂,
    A p x = some S₁ → A q x = some S₂ → S₁ = S₂

/-- Constructor for `AnchorAgreement`. -/
theorem AnchorAgreement.mk {P V : Type*} {F : Finset P} {A : P → ℕ → Option (Finset V)}
    (h : ∀ p q, p ∉ F → q ∉ F → ∀ x S₁ S₂, A p x = some S₁ → A q x = some S₂ → S₁ = S₂) :
    AnchorAgreement F A := h

/-- Characterization of `AnchorAgreement`. -/
theorem anchorAgreement_iff {P V : Type*} {F : Finset P} {A : P → ℕ → Option (Finset V)} :
    AnchorAgreement F A ↔
      ∀ p q, p ∉ F → q ∉ F → ∀ x S₁ S₂, A p x = some S₁ → A q x = some S₂ → S₁ = S₂ :=
  Iff.rfl

/-- Deterministic topological sort of a finite vertex slice `S` under a dependency relation
`depEdge` (`depEdge u v` means `u` must precede `v`, i.e., `v` references `u`), built directly on
`Cslib.Algorithms.Lean.DFS.topologicalSort` with a canonical `[LinearOrder V]` tie-breaker
(`main.tex:205`). -/
def deterministicTopoSort {V : Type*} [LinearOrder V]
    (S : Finset V) (depEdge : V → V → Prop) [DecidableRel depEdge] : List V :=
  let vs : List {v : V // v ∈ S} := (S.sort (· ≤ ·)).attach.map fun ⟨v, hv⟩ ↦
    ⟨v, (Finset.mem_sort (r := (· ≤ ·))).1 hv⟩
  let adj : {v : V // v ∈ S} → List {v : V // v ∈ S} :=
    fun u ↦ vs.filter fun w ↦ decide (depEdge u.1 w.1)
  (Cslib.Algorithms.Lean.DFS.topologicalSort adj vs).map Subtype.val

private theorem mem_sort_attach_map {V : Type*} [LinearOrder V] (S : Finset V)
    (x : {v : V // v ∈ S}) :
    x ∈ (S.sort (· ≤ ·)).attach.map (fun ⟨v, hv⟩ ↦
      (⟨v, (Finset.mem_sort (r := (· ≤ ·))).1 hv⟩ : {v : V // v ∈ S})) := by
  refine List.mem_map.2 ⟨⟨x.1, (Finset.mem_sort (r := (· ≤ ·))).2 x.2⟩, List.mem_attach _ _, ?_⟩
  cases x
  rfl

/-- Every vertex appears at most once in `deterministicTopoSort S depEdge`. -/
theorem nodup_deterministicTopoSort {V : Type*} [LinearOrder V]
    (S : Finset V) (depEdge : V → V → Prop) [DecidableRel depEdge] :
    (deterministicTopoSort S depEdge).Nodup := by
  unfold deterministicTopoSort
  exact (Cslib.Algorithms.Lean.DFS.nodup_topologicalSort (mem_sort_attach_map S)).map
    Subtype.val_injective

/-- Membership in `deterministicTopoSort S depEdge` is exact membership in `S`. -/
theorem mem_deterministicTopoSort_iff {V : Type*} [LinearOrder V]
    (S : Finset V) (depEdge : V → V → Prop) [DecidableRel depEdge] {v : V} :
    v ∈ deterministicTopoSort S depEdge ↔ v ∈ S := by
  unfold deterministicTopoSort
  constructor
  · intro hv
    rcases List.mem_map.1 hv with ⟨⟨u, hu⟩, _, rfl⟩
    exact hu
  · intro hv
    exact List.mem_map.2 ⟨⟨v, hv⟩,
      Cslib.Algorithms.Lean.DFS.mem_topologicalSort (mem_sort_attach_map S) ⟨v, hv⟩, rfl⟩

/-- When `depEdge` is acyclic on `S`, `deterministicTopoSort S depEdge` orders every dependency
`u` strictly before `v` (`[u, v] <+ l`). -/
theorem sublist_deterministicTopoSort_of_acyclic {V : Type*} [LinearOrder V]
    (S : Finset V) (depEdge : V → V → Prop) [DecidableRel depEdge]
    (hacyc : Relation.Acyclic (fun x y : {v : V // v ∈ S} ↦ depEdge x.1 y.1))
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hdep : depEdge u v) :
    [u, v] <+ deterministicTopoSort S depEdge := by
  unfold deterministicTopoSort
  set vs : List {v : V // v ∈ S} := (S.sort (· ≤ ·)).attach.map fun ⟨v, hv⟩ ↦
    ⟨v, (Finset.mem_sort (r := (· ≤ ·))).1 hv⟩
  set adj : {v : V // v ∈ S} → List {v : V // v ∈ S} :=
    fun x ↦ vs.filter fun w ↦ decide (depEdge x.1 w.1)
  have hedge_iff : ∀ x y : {v : V // v ∈ S}, Edge adj x y ↔ depEdge x.1 y.1 := by
    intro x y
    have hy : y ∈ vs := mem_sort_attach_map S y
    simp only [Edge, adj, List.mem_filter, hy, true_and, decide_eq_true_eq]
  have hacyc' : Relation.Acyclic (Edge adj) := by
    refine ⟨fun x hx ↦ hacyc.irrefl x ?_⟩
    exact Relation.TransGen.mono (fun a b hab ↦ (hedge_iff a b).1 hab) x x hx
  have htopo := (Cslib.Algorithms.Lean.DFS.isTopologicalOrder_topologicalSort_iff
    (adj := adj) (mem_sort_attach_map S)).2 hacyc'
  have hsub := htopo.sublist ⟨u, hu⟩ ⟨v, hv⟩ ((hedge_iff ⟨u, hu⟩ ⟨v, hv⟩).2 hdep)
  simpa using hsub.map Subtype.val

/-- Determinism of `deterministicTopoSort`: if two dependency relations agree on `S`, they yield
the exact same sorted list. -/
theorem deterministicTopoSort_congr {V : Type*} [LinearOrder V]
    {S : Finset V} {dep₁ dep₂ : V → V → Prop}
    [DecidableRel dep₁] [DecidableRel dep₂]
    (hagree : ∀ u ∈ S, ∀ v ∈ S, dep₁ u v ↔ dep₂ u v) :
    deterministicTopoSort S dep₁ = deterministicTopoSort S dep₂ := by
  unfold deterministicTopoSort
  dsimp only
  congr 1
  have hadj :
      (fun u : {v : V // v ∈ S} ↦
        ((S.sort (· ≤ ·)).attach.map fun ⟨v, hv⟩ ↦
          (⟨v, (Finset.mem_sort (r := (· ≤ ·))).1 hv⟩ : {v : V // v ∈ S})).filter
          fun w ↦ decide (dep₁ u.1 w.1)) =
      (fun u : {v : V // v ∈ S} ↦
        ((S.sort (· ≤ ·)).attach.map fun ⟨v, hv⟩ ↦
          (⟨v, (Finset.mem_sort (r := (· ≤ ·))).1 hv⟩ : {v : V // v ∈ S})).filter
          fun w ↦ decide (dep₂ u.1 w.1)) := by
    funext u
    refine List.filter_congr fun w _ ↦ ?_
    simp only [decide_eq_decide]
    exact hagree u.1 u.2 w.1 w.2
  rw [hadj]

/-- Union of causal histories of a finite anchor set `S` inside a local DAG with finite causal
histories `ch : V → Finset V`. -/
def anchorCausalUnion {V : Type*} [DecidableEq V] (ch : V → Finset V) (S : Finset V) : Finset V :=
  S.biUnion ch

/-- Cumulative causal history covered by frames `0, 1, ..., k - 1` for an anchor selection
`A : ℕ → Option (Finset V)`. -/
def cumulativeHistory {V : Type*} [DecidableEq V]
    (ch : V → Finset V) (A : ℕ → Option (Finset V)) : ℕ → Finset V
  | 0 => ∅
  | k + 1 =>
    cumulativeHistory ch A k ∪
      match A k with
      | none => ∅
      | some S => anchorCausalUnion ch S

/-- Newly uncovered vertices for frame `k` (`main.tex:204`: vertices in the causal history of
`A(p, k)` that were not included in any earlier frame `< k`). -/
def frameNewSlice {V : Type*} [DecidableEq V]
    (ch : V → Finset V) (A : ℕ → Option (Finset V)) (k : ℕ) : Finset V :=
  (match A k with
    | none => ∅
    | some S => anchorCausalUnion ch S) \ cumulativeHistory ch A k

/-- Incremental causal-history delivery sequence across frames `0, 1, ..., k - 1`
(`main.tex:202-206`): for each frame `x < k`, append the deterministic topological sort of the
newly uncovered causal history slice `frameNewSlice ch A x`. -/
def deliverUpTo {V : Type*} [LinearOrder V]
    (ch : V → Finset V) (depEdge : V → V → Prop) [DecidableRel depEdge]
    (A : ℕ → Option (Finset V)) : ℕ → List V
  | 0 => []
  | k + 1 =>
    deliverUpTo ch depEdge A k ++ deterministicTopoSort (frameNewSlice ch A k) depEdge

/-- Exact set of vertices delivered in `deliverUpTo ch depEdge A k` equals
`cumulativeHistory ch A k`. -/
theorem mem_deliverUpTo_iff {V : Type*} [LinearOrder V]
    (ch : V → Finset V) (depEdge : V → V → Prop) [DecidableRel depEdge]
    (A : ℕ → Option (Finset V)) (k : ℕ) (v : V) :
    v ∈ deliverUpTo ch depEdge A k ↔ v ∈ cumulativeHistory ch A k := by
  induction k with
  | zero => simp [deliverUpTo, cumulativeHistory]
  | succ k ih =>
    simp only [deliverUpTo, List.mem_append, ih, mem_deterministicTopoSort_iff,
      frameNewSlice, Finset.mem_sdiff, cumulativeHistory, Finset.mem_union]
    tauto

/-- Every vertex in the causal history of an anchor selected at any frame `x < k` is delivered
in `deliverUpTo ch depEdge A k`. -/
theorem mem_deliverUpTo_of_anchor {V : Type*} [LinearOrder V]
    {ch : V → Finset V} {depEdge : V → V → Prop} [DecidableRel depEdge]
    {A : ℕ → Option (Finset V)} {k x : ℕ} {S : Finset V} {a v : V}
    (hx : x < k) (hAx : A x = some S) (ha : a ∈ S) (hv : v ∈ ch a) :
    v ∈ deliverUpTo ch depEdge A k := by
  rw [mem_deliverUpTo_iff]
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [cumulativeHistory, Finset.mem_union]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hlt | rfl
    · exact Or.inl (ih hlt)
    · right
      rw [hAx]
      exact Finset.mem_biUnion.2 ⟨a, ha, hv⟩

/-- **BAB Integrity (no duplicates)** (`main.tex:136`, `main.tex:207`): incremental delivery never
delivers any vertex more than once. -/
theorem nodup_deliverUpTo {V : Type*} [LinearOrder V]
    (ch : V → Finset V) (depEdge : V → V → Prop) [DecidableRel depEdge]
    (A : ℕ → Option (Finset V)) (k : ℕ) :
    (deliverUpTo ch depEdge A k).Nodup := by
  induction k with
  | zero => simp [deliverUpTo]
  | succ k ih =>
    rw [deliverUpTo, List.nodup_append]
    refine ⟨ih, nodup_deterministicTopoSort _ _, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [mem_deliverUpTo_iff] at ha
    rw [mem_deterministicTopoSort_iff, frameNewSlice, Finset.mem_sdiff] at hb
    exact hb.2 ha

/-- Prefix monotonicity of incremental delivery in the number of delivered frames. -/
theorem deliverUpTo_prefix_of_le {V : Type*} [LinearOrder V]
    (ch : V → Finset V) (depEdge : V → V → Prop) [DecidableRel depEdge]
    (A : ℕ → Option (Finset V)) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    deliverUpTo ch depEdge A k₁ <+: deliverUpTo ch depEdge A k₂ := by
  induction hle with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    exact ih.trans (List.prefix_append _ _)

/-- Causal topological ordering of the full incremental delivery list: if every `ch a` is closed
under `depEdge` (`v ∈ ch a → depEdge u v → u ∈ ch a`) and `depEdge` is acyclic on every slice,
then whenever `v` is delivered and `depEdge u v`, `[u, v]` is a sublist of the delivered list. -/
theorem causalOrder_deliverUpTo {V : Type*} [LinearOrder V]
    (ch : V → Finset V) (depEdge : V → V → Prop) [DecidableRel depEdge]
    (A : ℕ → Option (Finset V))
    (hclosed : ∀ a v u, v ∈ ch a → depEdge u v → u ∈ ch a)
    (hacyc : ∀ x, Relation.Acyclic
      (fun a b : {v : V // v ∈ frameNewSlice ch A x} ↦ depEdge a.1 b.1))
    (k : ℕ) {u v : V} (hv : v ∈ deliverUpTo ch depEdge A k) (hdep : depEdge u v) :
    [u, v] <+ deliverUpTo ch depEdge A k := by
  induction k with
  | zero => simp [deliverUpTo] at hv
  | succ k ih =>
    simp only [deliverUpTo, List.mem_append] at hv
    rcases hv with hv_prev | hv_new
    · exact (ih hv_prev).trans (List.sublist_append_left _ _)
    · rw [mem_deterministicTopoSort_iff, frameNewSlice, Finset.mem_sdiff] at hv_new
      have hu_slice : u ∈ match A k with
          | none => ∅
          | some S => anchorCausalUnion ch S := by
        cases hAk : A k with
        | none => simp [hAk] at hv_new
        | some S =>
          simp only [hAk, anchorCausalUnion, Finset.mem_biUnion] at hv_new ⊢
          rcases hv_new.1 with ⟨a, haS, hva⟩
          exact ⟨a, haS, hclosed a v u hva hdep⟩
      by_cases hu_prev : u ∈ cumulativeHistory ch A k
      · have hu_mem : u ∈ deliverUpTo ch depEdge A k :=
          (mem_deliverUpTo_iff ch depEdge A k u).2 hu_prev
        have hv_mem : v ∈ deterministicTopoSort (frameNewSlice ch A k) depEdge :=
          (mem_deterministicTopoSort_iff _ _).2 (Finset.mem_sdiff.2 ⟨hv_new.1, hv_new.2⟩)
        exact List.Sublist.append (List.singleton_sublist.2 hu_mem)
          (List.singleton_sublist.2 hv_mem)
      · have hu_new : u ∈ frameNewSlice ch A k := Finset.mem_sdiff.2 ⟨hu_slice, hu_prev⟩
        have hv_new' : v ∈ frameNewSlice ch A k := Finset.mem_sdiff.2 ⟨hv_new.1, hv_new.2⟩
        have hsub := sublist_deterministicTopoSort_of_acyclic (frameNewSlice ch A k) depEdge
          (hacyc k) hu_new hv_new' hdep
        exact hsub.trans (List.sublist_append_right _ _)

/-- **Byzantine Atomic Broadcast Integrity** (`main.tex:136`, `main.tex:207`): every correct process
delivers each vertex at most once, and every delivered vertex lies in the causal history of a
selected anchor in its local DAG. -/
def BABIntegrity {P V : Type*} [DecidableEq V]
    (F : Finset P) (ch : P → V → Finset V) (A : P → ℕ → Option (Finset V))
    (delivered : P → List V) : Prop :=
  ∀ p, p ∉ F →
    (delivered p).Nodup ∧
      ∀ v ∈ delivered p, ∃ x S, A p x = some S ∧ v ∈ anchorCausalUnion (ch p) S

/-- **Byzantine Atomic Broadcast Total Order** (`main.tex:137`, `main.tex:207`): for any two
correct processes, one's delivered sequence is a prefix of the other's. -/
def BABTotalOrder {P V : Type*} (F : Finset P) (delivered : P → List V) : Prop :=
  ∀ p q, p ∉ F → q ∉ F → delivered p <+: delivered q ∨ delivered q <+: delivered p

/-- **Byzantine Atomic Broadcast Causal Order** (`main.tex:205`): every dependency of a delivered
vertex is delivered strictly before that vertex. -/
def BABCausalOrder {P V : Type*} (F : Finset P) (depEdge : P → V → V → Prop)
    (delivered : P → List V) : Prop :=
  ∀ p, p ∉ F → ∀ u v, v ∈ delivered p → depEdge p u v → [u, v] <+ delivered p

private theorem cumulativeHistory_eq_of_cch_and_anchor {P V : Type*} [DecidableEq V]
    {F : Finset P} {G : P → LocalDAG V} {ch : P → V → Finset V}
    {A : P → ℕ → Option (Finset V)}
    (hCCH : ConsistentCausalHistory F G)
    (hAA : AnchorAgreement F A)
    (hch_spec : ∀ p, p ∉ F → ∀ v ∈ (G p).vertices, ∀ u, u ∈ ch p v ↔ u ∈ (G p).causalHistory v)
    (hanchor_in : ∀ p, p ∉ F → ∀ x S, A p x = some S → ∀ v ∈ S, v ∈ (G p).vertices)
    {p q : P} (hp : p ∉ F) (hq : q ∉ F) {k : ℕ}
    (hp_ready : ∀ x < k, (A p x).isSome)
    (hq_ready : ∀ x < k, (A q x).isSome) :
    cumulativeHistory (ch p) (A p) k = cumulativeHistory (ch q) (A q) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun x hx ↦ hp_ready x (Nat.lt_succ_of_lt hx))
      (fun x hx ↦ hq_ready x (Nat.lt_succ_of_lt hx))
    obtain ⟨Sp, hSp⟩ := Option.isSome_iff_exists.1 (hp_ready k (Nat.lt_succ_self k))
    obtain ⟨Sq, hSq⟩ := Option.isSome_iff_exists.1 (hq_ready k (Nat.lt_succ_self k))
    have hSeq : Sp = Sq := hAA p q hp hq k Sp Sq hSp hSq
    subst hSeq
    simp only [cumulativeHistory, ih', hSp, hSq]
    congr 1
    ext u
    simp only [anchorCausalUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hvS, huv⟩
      have hvp := hanchor_in p hp k Sp hSp v hvS
      have hvq := hanchor_in q hq k Sp hSq v hvS
      have huv' : u ∈ (G p).causalHistory v := (hch_spec p hp v hvp u).1 huv
      rw [hCCH.causalHistory_eq hp hq hvp hvq] at huv'
      exact ⟨v, hvS, (hch_spec q hq v hvq u).2 huv'⟩
    · rintro ⟨v, hvS, huv⟩
      have hvp := hanchor_in p hp k Sp hSp v hvS
      have hvq := hanchor_in q hq k Sp hSq v hvS
      have huv' : u ∈ (G q).causalHistory v := (hch_spec q hq v hvq u).1 huv
      rw [← hCCH.causalHistory_eq hp hq hvp hvq] at huv'
      exact ⟨v, hvS, (hch_spec p hp v hvp u).2 huv'⟩

private theorem deliverUpTo_eq_of_cch_and_anchor {P V : Type*} [LinearOrder V]
    {F : Finset P} {G : P → LocalDAG V} {ch : P → V → Finset V}
    {A : P → ℕ → Option (Finset V)}
    (depEdge : P → V → V → Prop) [∀ p, DecidableRel (depEdge p)]
    (hCCH : ConsistentCausalHistory F G)
    (hAA : AnchorAgreement F A)
    (hch_spec : ∀ p, p ∉ F → ∀ v ∈ (G p).vertices, ∀ u, u ∈ ch p v ↔ u ∈ (G p).causalHistory v)
    (hdep_spec : ∀ p, p ∉ F → ∀ u v, depEdge p u v ↔ (G p).edge v u)
    (hanchor_in : ∀ p, p ∉ F → ∀ x S, A p x = some S → ∀ v ∈ S, v ∈ (G p).vertices)
    {p q : P} (hp : p ∉ F) (hq : q ∉ F) {k : ℕ}
    (hp_ready : ∀ x < k, (A p x).isSome)
    (hq_ready : ∀ x < k, (A q x).isSome) :
    deliverUpTo (ch p) (depEdge p) (A p) k = deliverUpTo (ch q) (depEdge q) (A q) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (fun x hx ↦ hp_ready x (Nat.lt_succ_of_lt hx))
      (fun x hx ↦ hq_ready x (Nat.lt_succ_of_lt hx))
    have hcum := cumulativeHistory_eq_of_cch_and_anchor hCCH hAA hch_spec hanchor_in hp hq
      (fun x hx ↦ hp_ready x (Nat.lt_succ_of_lt hx))
      (fun x hx ↦ hq_ready x (Nat.lt_succ_of_lt hx))
    obtain ⟨Sp, hSp⟩ := Option.isSome_iff_exists.1 (hp_ready k (Nat.lt_succ_self k))
    obtain ⟨Sq, hSq⟩ := Option.isSome_iff_exists.1 (hq_ready k (Nat.lt_succ_self k))
    have hSeq : Sp = Sq := hAA p q hp hq k Sp Sq hSp hSq
    subst hSeq
    have hunion : anchorCausalUnion (ch p) Sp = anchorCausalUnion (ch q) Sp := by
      ext u
      simp only [anchorCausalUnion, Finset.mem_biUnion]
      constructor
      · rintro ⟨v, hvS, huv⟩
        have hvp := hanchor_in p hp k Sp hSp v hvS
        have hvq := hanchor_in q hq k Sp hSq v hvS
        have huv' := (hch_spec p hp v hvp u).1 huv
        rw [hCCH.causalHistory_eq hp hq hvp hvq] at huv'
        exact ⟨v, hvS, (hch_spec q hq v hvq u).2 huv'⟩
      · rintro ⟨v, hvS, huv⟩
        have hvp := hanchor_in p hp k Sp hSp v hvS
        have hvq := hanchor_in q hq k Sp hSq v hvS
        have huv' := (hch_spec q hq v hvq u).1 huv
        rw [← hCCH.causalHistory_eq hp hq hvp hvq] at huv'
        exact ⟨v, hvS, (hch_spec p hp v hvp u).2 huv'⟩
    have hslice : frameNewSlice (ch p) (A p) k = frameNewSlice (ch q) (A q) k := by
      simp only [frameNewSlice, hSp, hSq, hunion, hcum]
    simp only [deliverUpTo, ih', hslice]
    congr 1
    refine deterministicTopoSort_congr fun u hu w hw ↦ ?_
    have huq : u ∈ frameNewSlice (ch q) (A q) k := hu
    rw [← hslice] at hu hw
    rw [frameNewSlice, Finset.mem_sdiff] at hu hw
    simp only [hSp, anchorCausalUnion, Finset.mem_biUnion] at hw
    rcases hw.1 with ⟨a, haS, hwa⟩
    have hap := hanchor_in p hp k Sp hSp a haS
    have haq := hanchor_in q hq k Sp hSq a haS
    have hwa_p : w ∈ (G p).causalHistory a := (hch_spec p hp a hap w).1 hwa
    have hsub := hCCH p q hp hq a hap haq
    have hedge_eq :
        ((G p).inducedSubDAG a).edge w u ↔ ((G q).inducedSubDAG a).edge w u := by
      rw [hsub]
    simp only [LocalDAG.inducedSubDAG] at hedge_eq
    have hwa_q : w ∈ (G q).causalHistory a := by
      rw [← hCCH.causalHistory_eq hp hq hap haq]; exact hwa_p
    rw [hdep_spec p hp, hdep_spec q hq]
    constructor
    · intro hgp
      have hua_p : u ∈ (G p).causalHistory a := by
        obtain ⟨_, hpath⟩ := hwa_p
        have hu_mem : u ∈ (G p).vertices := by
          simp only [hSp, anchorCausalUnion, Finset.mem_biUnion] at hu
          rcases hu.1 with ⟨a', ha'S, hua'⟩
          have ha'p := hanchor_in p hp k Sp hSp a' ha'S
          have hreach := (hch_spec p hp a' ha'p u).1 hua'
          cases hreach.2 with
          | refl => exact ha'p
          | tail _ hstep => exact hstep.2.1
        have hw_mem : w ∈ (G p).vertices := by
          cases hpath with
          | refl => exact hap
          | tail _ hstep => exact hstep.2.1
        exact ⟨hap, Relation.ReflTransGen.tail hpath ⟨hw_mem, hu_mem, hgp⟩⟩
      exact (hedge_eq.1 ⟨hwa_p, hua_p, hgp⟩).2.2
    · intro hgq
      have hua_q : u ∈ (G q).causalHistory a := by
        obtain ⟨_, hpath⟩ := hwa_q
        have hu_mem : u ∈ (G q).vertices := by
          rw [frameNewSlice, Finset.mem_sdiff] at huq
          simp only [hSq, anchorCausalUnion, Finset.mem_biUnion] at huq
          rcases huq.1 with ⟨a', ha'S, hua'⟩
          have ha'q := hanchor_in q hq k Sp hSq a' ha'S
          have hreach := (hch_spec q hq a' ha'q u).1 hua'
          cases hreach.2 with
          | refl => exact ha'q
          | tail _ hstep => exact hstep.2.1
        have hw_mem : w ∈ (G q).vertices := by
          cases hpath with
          | refl => exact haq
          | tail _ hstep => exact hstep.2.1
        exact ⟨haq, Relation.ReflTransGen.tail hpath ⟨hw_mem, hu_mem, hgq⟩⟩
      exact (hedge_eq.2 ⟨hwa_q, hua_q, hgq⟩).2.2

/-- **Main Safety Reduction Theorem** (`main.tex:207`):
Provided `ConsistentCausalHistory` (Property 1) and `AnchorAgreement` (Property 2) hold, the
incremental causal-history delivery procedure guarantees **BAB Integrity** (no duplicate
deliveries, every delivered vertex in an anchor's causal history), **BAB Total Order** (prefix
consistency across all correct processes), and **BAB Causal Order** (topological delivery order). -/
theorem bab_safety_of_consistentCausalHistory_and_anchorAgreement
    {P V : Type*} [LinearOrder V]
    {F : Finset P} {G : P → LocalDAG V} {ch : P → V → Finset V}
    {A : P → ℕ → Option (Finset V)} {k : P → ℕ}
    (depEdge : P → V → V → Prop) [∀ p, DecidableRel (depEdge p)]
    (hCCH : ConsistentCausalHistory F G)
    (hAA : AnchorAgreement F A)
    (hch_spec : ∀ p, p ∉ F → ∀ v ∈ (G p).vertices, ∀ u, u ∈ ch p v ↔ u ∈ (G p).causalHistory v)
    (hdep_spec : ∀ p, p ∉ F → ∀ u v, depEdge p u v ↔ (G p).edge v u)
    (hanchor_in : ∀ p, p ∉ F → ∀ x S, A p x = some S → ∀ v ∈ S, v ∈ (G p).vertices)
    (hready : ∀ p, p ∉ F → ∀ x < k p, (A p x).isSome)
    (hclosed : ∀ p, p ∉ F → ∀ a v u, v ∈ ch p a → depEdge p u v → u ∈ ch p a)
    (hacyc : ∀ p, p ∉ F → ∀ x, Relation.Acyclic
      (fun a b : {v : V // v ∈ frameNewSlice (ch p) (A p) x} ↦ depEdge p a.1 b.1)) :
    BABIntegrity F ch A (fun p ↦ deliverUpTo (ch p) (depEdge p) (A p) (k p)) ∧
      BABTotalOrder F (fun p ↦ deliverUpTo (ch p) (depEdge p) (A p) (k p)) ∧
      BABCausalOrder F depEdge (fun p ↦ deliverUpTo (ch p) (depEdge p) (A p) (k p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨nodup_deliverUpTo (ch p) (depEdge p) (A p) (k p), ?_⟩
    intro v hv
    rw [mem_deliverUpTo_iff] at hv
    generalize k p = n at hv
    induction n with
    | zero => simp [cumulativeHistory] at hv
    | succ m ih =>
      simp only [cumulativeHistory, Finset.mem_union] at hv
      rcases hv with hprev | hcur
      · exact ih hprev
      · cases hAm : A p m with
        | none => simp [hAm] at hcur
        | some S =>
          rw [hAm] at hcur
          exact ⟨m, S, hAm, hcur⟩
  · intro p q hp hq
    rcases le_total (k p) (k q) with hle | hle
    · left
      dsimp only
      have heq := deliverUpTo_eq_of_cch_and_anchor depEdge hCCH hAA hch_spec hdep_spec hanchor_in
        hp hq (hready p hp) (fun x hx ↦ hready q hq x (lt_of_lt_of_le hx hle))
      rw [heq]
      exact deliverUpTo_prefix_of_le (ch q) (depEdge q) (A q) hle
    · right
      dsimp only
      have heq := deliverUpTo_eq_of_cch_and_anchor depEdge hCCH hAA hch_spec hdep_spec hanchor_in
        hq hp (hready q hq) (fun x hx ↦ hready p hp x (lt_of_lt_of_le hx hle))
      rw [heq]
      exact deliverUpTo_prefix_of_le (ch p) (depEdge p) (A p) hle
  · intro p hp u v hv hdep
    exact causalOrder_deliverUpTo (ch p) (depEdge p) (A p)
      (hclosed p hp) (hacyc p hp) (k p) hv hdep

/-- Specialized BAB safety reduction for recursive `Vertex P B` local DAGs: downward closure +
`AnchorAgreement` automatically supplies Property 1 (`ConsistentCausalHistory`), causal closure,
and acyclicity, yielding BAB Integrity, Total Order, and Causal Order. -/
theorem bab_safety_vertex_of_anchorAgreement
    {P B : Type*} [DecidableEq P] [DecidableEq B] [LinearOrder (Vertex P B)]
    {F : Finset P} {S : P → Set (Vertex P B)}
    {A : P → ℕ → Option (Finset (Vertex P B))} {k : P → ℕ}
    (hclosed : ∀ p, p ∉ F → Vertex.DownwardClosed (S p))
    (hAA : AnchorAgreement F A)
    (hanchor_in : ∀ p, p ∉ F → ∀ x T, A p x = some T → ∀ v ∈ T, v ∈ S p)
    (hready : ∀ p, p ∉ F → ∀ x < k p, (A p x).isSome) :
    BABIntegrity F (fun _ ↦ Vertex.causalHistory) A
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references) (A p) (k p)) ∧
      BABTotalOrder F
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references) (A p) (k p)) ∧
      BABCausalOrder F (fun _ u v ↦ u ∈ v.references)
        (fun p ↦ deliverUpTo Vertex.causalHistory (fun u v ↦ u ∈ v.references) (A p) (k p)) := by
  have hCCH := Vertex.consistentCausalHistory_of_downwardClosed hclosed
  have hmain := bab_safety_of_consistentCausalHistory_and_anchorAgreement
    (G := fun p ↦ Vertex.toLocalDAG (S p)) (ch := fun _ ↦ Vertex.causalHistory)
    (A := A) (k := k) (depEdge := fun _ u v ↦ u ∈ v.references)
    hCCH hAA
    (fun p hp v hv u ↦ by
      rw [Vertex.mem_causalHistory_iff_reaches]
      exact (Vertex.toLocalDAG_reaches_iff (hclosed p hp) hv).symm)
    (fun _ _ _ _ ↦ Iff.rfl)
    hanchor_in hready
    (fun _ _ a v u hva huv ↦
      Vertex.mem_causalHistory_trans hva (Vertex.mem_causalHistory_of_mem_references huv))
    (fun p _ x ↦ by
      refine ⟨fun a ha ↦ ?_⟩
      have hrev : ∀ y z : {v : Vertex P B //
            v ∈ @frameNewSlice (Vertex P B) LinearOrder.toDecidableEq Vertex.causalHistory (A p) x},
          Relation.TransGen (fun u w ↦ u.1 ∈ w.1.references) y z →
          Vertex.StrictReaches z.1 y.1 := by
        intro y z hyz
        induction hyz with
        | single h => exact Vertex.StrictReaches.single h
        | tail _ h ih => exact Relation.TransGen.head h ih
      exact Vertex.not_strictReaches_self a.1 (hrev a a ha))
  refine ⟨fun p hp ↦ ?_, hmain.2.1, hmain.2.2⟩
  obtain ⟨hnd, hmem⟩ := hmain.1 p hp
  refine ⟨hnd, fun v hv ↦ ?_⟩
  rcases hmem v hv with ⟨x, T, hT, hvT⟩
  exact ⟨x, T, hT, by simpa only [anchorCausalUnion, Finset.mem_biUnion] using hvT⟩

/-! ### TLA+ Interface Refinement over `Cslib.LTS` (Section 3.3) -/

/-- Reachability of a state `s` in a `Cslib.LTS` from a set of initial states `init`. -/
def ReachableFrom {S L : Type*} (lts : LTS S L) (init : S → Prop) (s : S) : Prop :=
  ∃ s₀, init s₀ ∧ lts.CanReach s₀ s

/-- Any initial state is reachable. -/
theorem ReachableFrom.of_init {S L : Type*} {lts : LTS S L} {init : S → Prop}
    {s₀ : S} (h₀ : init s₀) : ReachableFrom lts init s₀ :=
  ⟨s₀, h₀, LTS.CanReach.refl lts s₀⟩

/-- Reachability is closed under single-step transitions. -/
theorem ReachableFrom.step {S L : Type*} {lts : LTS S L} {init : S → Prop}
    {s s' : S} {μ : L} (hr : ReachableFrom lts init s) (htr : lts.Tr s μ s') :
    ReachableFrom lts init s' := by
  rcases hr with ⟨s₀, h₀, μs, hmtr⟩
  exact ⟨s₀, h₀, μs ++ [μ], hmtr.stepR lts htr⟩

/-- Reachability from an initial state via a multi-step `Cslib.LTS.CanReach` path. -/
theorem ReachableFrom.of_canReach {S L : Type*} {lts : LTS S L} {init : S → Prop}
    {s₀ s : S} (h₀ : init s₀) (hc : lts.CanReach s₀ s) : ReachableFrom lts init s :=
  ⟨s₀, h₀, hc⟩

/-- Invariant induction for `ReachableFrom` using `Cslib.LTS.mtrInv_of_trInv`. -/
theorem ReachableFrom.invariant {S L : Type*} {lts : LTS S L} {init inv : S → Prop}
    (hinit : ∀ s, init s → inv s)
    (hstep : lts.TrInv inv)
    {s : S} (hr : ReachableFrom lts init s) : inv s := by
  rcases hr with ⟨s₀, h₀, μs, hmtr⟩
  exact LTS.mtrInv_of_trInv hstep s₀ μs s hmtr (hinit s₀ h₀)

/-- Invariant-guarded **TLA+ interface refinement** (`main.tex:465-494`) between a lower-level LTS
`low` (with initial states `init₁` and state invariant `inv₁`) and a higher-level specification LTS
`high` (with initial states `init₂`) via a refinement mapping `refMap : S₁ → S₂`:
initial states map to initial states, and every low-level step from an `inv₁`-state either stutters
(`refMap s' = refMap s`) or simulates a single step of `high`. -/
structure StutteringRefinementOn {S₁ L₁ S₂ L₂ : Type*}
    (low : LTS S₁ L₁) (high : LTS S₂ L₂)
    (init₁ : S₁ → Prop) (init₂ : S₂ → Prop)
    (inv₁ : S₁ → Prop) (refMap : S₁ → S₂) : Prop where
  /-- The invariant holds in all initial states of `low`. -/
  inv_init : ∀ s, init₁ s → inv₁ s
  /-- The invariant is preserved by all transitions of `low`. -/
  inv_step : low.TrInv inv₁
  /-- Refinement maps every initial state of `low` to an initial state of `high`. -/
  init_ref : ∀ s, init₁ s → init₂ (refMap s)
  /-- Every low-level transition from an `inv₁`-state either stutters or simulates a high-level
  transition. -/
  step_ref : ∀ s μ s', inv₁ s → low.Tr s μ s' →
    refMap s' = refMap s ∨ ∃ ν, high.Tr (refMap s) ν (refMap s')

/-- Every state reachable in `low` maps under `refMap` to a state reachable in `high`. -/
theorem StutteringRefinementOn.maps_reachable {S₁ L₁ S₂ L₂ : Type*}
    {low : LTS S₁ L₁} {high : LTS S₂ L₂}
    {init₁ : S₁ → Prop} {init₂ : S₂ → Prop} {inv₁ : S₁ → Prop} {refMap : S₁ → S₂}
    (href : StutteringRefinementOn low high init₁ init₂ inv₁ refMap)
    {s : S₁} (hr : ReachableFrom low init₁ s) :
    ReachableFrom high init₂ (refMap s) := by
  rcases hr with ⟨s₀, h₀, μs, hmtr⟩
  have hinv₀ : inv₁ s₀ := href.inv_init s₀ h₀
  have hr₀ : ReachableFrom high init₂ (refMap s₀) := ReachableFrom.of_init (href.init_ref s₀ h₀)
  suffices h : ∀ s₁ μs s₂, low.MTr s₁ μs s₂ → inv₁ s₁ →
      ReachableFrom high init₂ (refMap s₁) → ReachableFrom high init₂ (refMap s₂) from
    h s₀ μs s hmtr hinv₀ hr₀
  intro s₁ μs s₂ hmtr
  induction hmtr with
  | refl => intro _ h; exact h
  | stepL htr _ ih =>
    intro hinv hreach
    have hinv' := href.inv_step _ _ _ htr hinv
    rcases href.step_ref _ _ _ hinv htr with heq | ⟨ν, hhigh⟩
    · exact ih hinv' (heq ▸ hreach)
    · exact ih hinv' (hreach.step hhigh)

/-- **Safety preservation by interface refinement** (`main.tex:465-494`): any safety invariant `P`
holding on all reachable states of `high` pulls back to `fun s ↦ P (refMap s)` on all reachable
states of `low`. -/
theorem StutteringRefinementOn.preserves_invariant {S₁ L₁ S₂ L₂ : Type*}
    {low : LTS S₁ L₁} {high : LTS S₂ L₂}
    {init₁ : S₁ → Prop} {init₂ : S₂ → Prop} {inv₁ : S₁ → Prop} {refMap : S₁ → S₂}
    (href : StutteringRefinementOn low high init₁ init₂ inv₁ refMap)
    {P : S₂ → Prop} (hP : ∀ t, ReachableFrom high init₂ t → P t)
    {s : S₁} (hr : ReachableFrom low init₁ s) :
    P (refMap s) :=
  hP (refMap s) (href.maps_reachable hr)

/-- Composition of two interface refinements. -/
theorem StutteringRefinementOn.comp {S₁ L₁ S₂ L₂ S₃ L₃ : Type*}
    {lts₁ : LTS S₁ L₁} {lts₂ : LTS S₂ L₂} {lts₃ : LTS S₃ L₃}
    {init₁ : S₁ → Prop} {init₂ : S₂ → Prop} {init₃ : S₃ → Prop}
    {inv₁ : S₁ → Prop} {inv₂ : S₂ → Prop}
    {f : S₁ → S₂} {g : S₂ → S₃}
    (h₁ : StutteringRefinementOn lts₁ lts₂ init₁ init₂ inv₁ f)
    (h₂ : StutteringRefinementOn lts₂ lts₃ init₂ init₃ inv₂ g) :
    StutteringRefinementOn lts₁ lts₃ init₁ init₃
      (fun s ↦ inv₁ s ∧ inv₂ (f s)) (g ∘ f) where
  inv_init s hs := ⟨h₁.inv_init s hs, h₂.inv_init (f s) (h₁.init_ref s hs)⟩
  inv_step s μ s' htr hinv := by
    refine ⟨h₁.inv_step s μ s' htr hinv.1, ?_⟩
    rcases h₁.step_ref s μ s' hinv.1 htr with heq | ⟨ν, htr₂⟩
    · rw [heq]; exact hinv.2
    · exact h₂.inv_step _ _ _ htr₂ hinv.2
  init_ref s hs := h₂.init_ref (f s) (h₁.init_ref s hs)
  step_ref s μ s' hinv htr := by
    rcases h₁.step_ref s μ s' hinv.1 htr with heq | ⟨ν, htr₂⟩
    · left; simp only [Function.comp_apply, heq]
    · exact h₂.step_ref (f s) ν (f s') hinv.2 htr₂

end Papers.arxiv_2407_02167
