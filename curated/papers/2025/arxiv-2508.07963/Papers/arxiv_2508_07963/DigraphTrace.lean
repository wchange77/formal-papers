module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Vincent Fischer, "Runtime
   Verification for LTL in Stochastic Systems", arXiv:2508.07963,
   https://arxiv.org/abs/2508.07963. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Directed Graphs, SCC Partial Order, Finite Traces, and Lemma 1

This module formalizes the directed-graph and finite-trace foundations from Sections 2 and 3 of
Esparza and Fischer, *Runtime Verification for LTL in Stochastic Systems* (`arXiv:2508.07963`):

- Directed-graph reachability, SCCs, BSCCs, and the SCC partial order `≼` (`Definition 5`).
- Finite nonempty traces `FinTrace`, open/closed traces (`Definition 2`), trace graphs `G_π`
  (`Remark 1`), transition/leave counts `transCount` and `leaveCount`.
- **Lemma 1 (`lem_onebscc_total`, `lem_onebscc_unique`)**: For every finite trace `π` (open or
  closed), the SCC partial order `≼` on `G_π` is total and `G_π` has a unique BSCC, namely the
  SCC of the last state of `π`.
- Finiteness of open prefixes along any run staying within a finite state set (`main.tex:778`).

## Main definitions

- `Papers.arxiv_2508_07963.DigraphReaches`, `DigraphIsSCC`, `DigraphIsBSCC`, `DigraphSccLE`,
  `digraphMaxSccSize`
- `Papers.arxiv_2508_07963.FinTrace`, `FinTrace.IsClosed`, `FinTrace.traceDigraph`,
  `FinTrace.uniqueBSCC`, `FinTrace.transCount`, `FinTrace.leaveCount`

## Main results

- `Papers.arxiv_2508_07963.FinTrace.lem_onebscc_total` and `FinTrace.lem_onebscc_unique`
  (Lemma 1)
- `Papers.arxiv_2508_07963.FinTrace.eventually_isClosed_prefixOf`

## References

- J. Esparza, V. Fischer, *Runtime Verification for LTL in Stochastic Systems*,
  `arXiv:2508.07963`, Sections 2–3, Lemma 1.
-/

public section

open Filter
open scoped BigOperators

namespace Papers.arxiv_2508_07963

/-! ### Directed Graphs, SCCs, BSCCs, and Partial Order `≼` -/

section DigraphSCC

variable {V : Type*}

/-- Reachability in a directed graph `G`: there is a finite directed path from `u` to `v`. -/
def DigraphReaches (G : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v

/-- Reflexivity of directed-graph reachability. -/
theorem digraphReaches_refl (G : Digraph V) (u : V) : DigraphReaches G u u :=
  Relation.ReflTransGen.refl

/-- One-step reachability along a directed edge. -/
theorem digraphReaches_single {G : Digraph V} {u v : V} (h : G.Adj u v) :
    DigraphReaches G u v :=
  Relation.ReflTransGen.single h

/-- Transitivity of directed-graph reachability. -/
theorem digraphReaches_trans {G : Digraph V} {u v w : V}
    (h1 : DigraphReaches G u v) (h2 : DigraphReaches G v w) : DigraphReaches G u w :=
  Relation.ReflTransGen.trans h1 h2

/-- Reachability in `G` is equivalent to the existence of a finite directed path in `G`. -/
theorem digraphReaches_iff_exists_path {G : Digraph V} {u v : V} :
    DigraphReaches G u v ↔
      ∃ (n : ℕ) (p : Fin (n + 1) → V), p 0 = u ∧ p (Fin.last n) = v ∧
        ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
    | @tail b c _ hadj ih =>
      obtain ⟨n, p, hp0, hplast, hptr⟩ := ih
      refine ⟨n + 1, Fin.snoc p c, by simpa [Fin.snoc_zero] using hp0, by simp, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        rwa [hplast]
      · have h1 : (j.castSucc : Fin (n + 1)).castSucc = j.castSucc.castSucc := rfl
        have h2 : (j.castSucc : Fin (n + 1)).succ = j.succ.castSucc := rfl
        rw [h1, Fin.snoc_castSucc, h2, Fin.snoc_castSucc]
        exact hptr j
  · rintro ⟨n, p, hp0, hplast, hptr⟩
    have hwalk : ∀ (k : ℕ) (hk : k ≤ n),
        DigraphReaches G (p 0) (p ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k hk
      induction k with
      | zero => exact digraphReaches_refl G (p 0)
      | succ k ih =>
        have hk' : k < n := hk
        exact digraphReaches_trans (ih (Nat.le_of_lt hk')) (digraphReaches_single (hptr ⟨k, hk'⟩))
    have := hwalk n (le_refl n)
    rwa [hp0, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hplast] at this

/-- Induction principle for directed-graph reachability. -/
theorem digraphReaches_induction {G : Digraph V} {u : V} {motive : V → Prop}
    (hrefl : motive u)
    (hstep : ∀ {b c}, DigraphReaches G u b → G.Adj b c → motive b → motive c)
    {v : V} (h : DigraphReaches G u v) : motive v := by
  induction h with
  | refl => exact hrefl
  | tail h1 h2 ih => exact hstep h1 h2 ih

/-- Mutual reachability in `G`. -/
def DigraphMutuallyReaches (G : Digraph V) (u v : V) : Prop :=
  DigraphReaches G u v ∧ DigraphReaches G v u

/-- Characterization of `DigraphMutuallyReaches`. -/
theorem digraphMutuallyReaches_iff {G : Digraph V} {u v : V} :
    DigraphMutuallyReaches G u v ↔ DigraphReaches G u v ∧ DigraphReaches G v u := Iff.rfl

/-- The strongly connected component (SCC) of `u` in `G`. -/
def digraphSccOf (G : Digraph V) (u : V) : Set V :=
  { v | DigraphMutuallyReaches G u v }

/-- A set `C` is an SCC of `G` iff it equals `digraphSccOf G u` for some vertex `u`. -/
def DigraphIsSCC (G : Digraph V) (C : Set V) : Prop :=
  ∃ u, C = digraphSccOf G u

/-- A set `B` is a bottom SCC (BSCC) of `G` iff it is an SCC with no outgoing edges. -/
def DigraphIsBSCC (G : Digraph V) (B : Set V) : Prop :=
  DigraphIsSCC G B ∧ ∀ u ∈ B, ∀ v, G.Adj u v → v ∈ B

/-- Characterization of `DigraphIsBSCC`. -/
theorem digraphIsBSCC_iff {G : Digraph V} {B : Set V} :
    DigraphIsBSCC G B ↔ DigraphIsSCC G B ∧ ∀ u ∈ B, ∀ v, G.Adj u v → v ∈ B := Iff.rfl

/-- `digraphSccOf G u` is an SCC of `G`. -/
theorem digraphIsSCC_sccOf (G : Digraph V) (u : V) : DigraphIsSCC G (digraphSccOf G u) :=
  ⟨u, rfl⟩

/-- The SCC partial order `C₁ ≼ C₂` (Definition `def:sccorder`): some path leads from `C₁` to
`C₂`. -/
def DigraphSccLE (G : Digraph V) (C₁ C₂ : Set V) : Prop :=
  ∃ u ∈ C₁, ∃ v ∈ C₂, DigraphReaches G u v

/-- Characterization of `DigraphSccLE`. -/
theorem digraphSccLE_iff {G : Digraph V} {C₁ C₂ : Set V} :
    DigraphSccLE G C₁ C₂ ↔ ∃ u ∈ C₁, ∃ v ∈ C₂, DigraphReaches G u v := Iff.rfl

/-- Every vertex belongs to its own SCC. -/
theorem mem_digraphSccOf_self (G : Digraph V) (u : V) : u ∈ digraphSccOf G u :=
  ⟨digraphReaches_refl G u, digraphReaches_refl G u⟩

/-- Membership in `digraphSccOf G u`. -/
theorem mem_digraphSccOf_iff {G : Digraph V} {u v : V} :
    v ∈ digraphSccOf G u ↔ DigraphReaches G u v ∧ DigraphReaches G v u := Iff.rfl

/-- Two vertices in the same SCC determine the same SCC set. -/
theorem digraphSccOf_eq_of_mem {G : Digraph V} {u v : V} (hv : v ∈ digraphSccOf G u) :
    digraphSccOf G v = digraphSccOf G u := by
  ext w
  exact ⟨fun ⟨h1, h2⟩ => ⟨digraphReaches_trans hv.1 h1, digraphReaches_trans h2 hv.2⟩,
    fun ⟨h1, h2⟩ => ⟨digraphReaches_trans hv.2 h1, digraphReaches_trans h2 hv.1⟩⟩

/-- Every SCC is equal to `digraphSccOf G u` for any of its members `u`. -/
theorem digraphIsSCC_eq_sccOf {G : Digraph V} {C : Set V} (hC : DigraphIsSCC G C)
    {u : V} (hu : u ∈ C) : C = digraphSccOf G u := by
  rcases hC with ⟨w, rfl⟩
  exact (digraphSccOf_eq_of_mem hu).symm

/-- Every SCC is nonempty. -/
theorem digraphIsSCC_nonempty {G : Digraph V} {C : Set V} (hC : DigraphIsSCC G C) :
    C.Nonempty := by
  rcases hC with ⟨u, rfl⟩
  exact ⟨u, mem_digraphSccOf_self G u⟩

/-- Characterization of `DigraphIsSCC` as maximal strongly connected nonempty sets. -/
theorem digraphIsSCC_iff {G : Digraph V} {C : Set V} :
    DigraphIsSCC G C ↔
      C.Nonempty ∧
      (∀ u ∈ C, ∀ v ∈ C, DigraphReaches G u v) ∧
      (∀ u ∈ C, ∀ v, DigraphReaches G u v → DigraphReaches G v u → v ∈ C) := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨w, mem_digraphSccOf_self G w⟩, ?_, ?_⟩
    · intro u hu v hv
      exact digraphReaches_trans hu.2 hv.1
    · intro u hu v h1 h2
      exact ⟨digraphReaches_trans hu.1 h1, digraphReaches_trans h2 hu.2⟩
  · rintro ⟨⟨w, hw⟩, hsc, hmax⟩
    refine ⟨w, Set.ext fun v => ⟨fun hv => ⟨hsc w hw v hv, hsc v hv w hw⟩,
      fun ⟨h1, h2⟩ => hmax w hw v h1 h2⟩⟩

/-- Vertices reachable from a BSCC remain inside that BSCC. -/
theorem mem_of_digraphIsBSCC_reaches {G : Digraph V} {B : Set V} (hB : DigraphIsBSCC G B)
    {u v : V} (hu : u ∈ B) (hr : DigraphReaches G u v) : v ∈ B := by
  induction hr with
  | refl => exact hu
  | tail _ hadj ih => exact hB.2 _ ih _ hadj

/-- `DigraphSccLE` is reflexive on SCCs. -/
theorem digraphSccLE_refl {G : Digraph V} {C : Set V} (hC : DigraphIsSCC G C) :
    DigraphSccLE G C C := by
  obtain ⟨u, hu⟩ := digraphIsSCC_nonempty hC
  exact ⟨u, hu, u, hu, digraphReaches_refl G u⟩

/-- `DigraphSccLE` is transitive on SCCs. -/
theorem digraphSccLE_trans {G : Digraph V} {C₁ C₂ C₃ : Set V}
    (h₂ : DigraphIsSCC G C₂) (h12 : DigraphSccLE G C₁ C₂) (h23 : DigraphSccLE G C₂ C₃) :
    DigraphSccLE G C₁ C₃ := by
  rcases h12 with ⟨u₁, hu₁, v₂, hv₂, hr1⟩
  rcases h23 with ⟨u₂, hu₂, v₃, hv₃, hr2⟩
  have hmid : DigraphReaches G v₂ u₂ := (digraphIsSCC_iff.mp h₂).2.1 v₂ hv₂ u₂ hu₂
  exact ⟨u₁, hu₁, v₃, hv₃, digraphReaches_trans hr1 (digraphReaches_trans hmid hr2)⟩

/-- `DigraphSccLE` is antisymmetric on SCCs. -/
theorem digraphSccLE_antisymm {G : Digraph V} {C₁ C₂ : Set V}
    (h₁ : DigraphIsSCC G C₁) (h₂ : DigraphIsSCC G C₂)
    (h12 : DigraphSccLE G C₁ C₂) (h21 : DigraphSccLE G C₂ C₁) : C₁ = C₂ := by
  rcases h12 with ⟨u₁, hu₁, v₂, hv₂, hr12⟩
  rcases h21 with ⟨u₂, hu₂, v₁, hv₁, hr21⟩
  have h1s := (digraphIsSCC_iff.mp h₁).2.1
  have h2s := (digraphIsSCC_iff.mp h₂).2.1
  have hu1v2 : DigraphReaches G u₁ v₂ := hr12
  have hv2u1 : DigraphReaches G v₂ u₁ :=
    digraphReaches_trans (h2s v₂ hv₂ u₂ hu₂) (digraphReaches_trans hr21 (h1s v₁ hv₁ u₁ hu₁))
  have hv2_in_C1 : v₂ ∈ C₁ := (digraphIsSCC_iff.mp h₁).2.2 u₁ hu₁ v₂ hu1v2 hv2u1
  rw [digraphIsSCC_eq_sccOf h₁ hv2_in_C1, digraphIsSCC_eq_sccOf h₂ hv₂]

/-- A BSCC is maximal in the SCC order: any SCC reachable from it must equal it. -/
theorem digraphIsBSCC_eq_of_sccLE {G : Digraph V} {B C : Set V}
    (hB : DigraphIsBSCC G B) (hC : DigraphIsSCC G C) (hle : DigraphSccLE G B C) :
    B = C := by
  rcases hle with ⟨u, hu, v, hv, hr⟩
  have hvB : v ∈ B := mem_of_digraphIsBSCC_reaches hB hu hr
  rw [digraphIsSCC_eq_sccOf hB.1 hvB, digraphIsSCC_eq_sccOf hC hv]

/-- Monotonicity of directed-graph reachability under subgraph inclusion. -/
theorem digraphReaches_mono {G₁ G₂ : Digraph V} (hle : G₁ ≤ G₂) {u v : V}
    (h : DigraphReaches G₁ u v) : DigraphReaches G₂ u v := by
  induction h with
  | refl => exact digraphReaches_refl G₂ u
  | tail _ hadj ih => exact digraphReaches_trans ih (digraphReaches_single (hle hadj))

/-- The finite set of vertices in `V₀` belonging to the SCC of `u` in `G`. -/
noncomputable def digraphSccFinsetOf (G : Digraph V) (V₀ : Finset V) (u : V) : Finset V := by
  classical
  exact V₀.filter (fun v => DigraphMutuallyReaches G u v)

/-- Membership in `digraphSccFinsetOf`. -/
theorem mem_digraphSccFinsetOf_iff {G : Digraph V} {V₀ : Finset V} {u v : V} :
    v ∈ digraphSccFinsetOf G V₀ u ↔ v ∈ V₀ ∧ DigraphMutuallyReaches G u v := by
  classical
  simp [digraphSccFinsetOf]

/-- Maximum cardinality of an SCC on a finite vertex subset `V₀`. -/
noncomputable def digraphMaxSccSize (G : Digraph V) (V₀ : Finset V) : ℕ :=
  V₀.sup (fun u => (digraphSccFinsetOf G V₀ u).card)

/-- Supremum formula for `digraphMaxSccSize`. -/
theorem digraphMaxSccSize_eq_sup (G : Digraph V) (V₀ : Finset V) :
    digraphMaxSccSize G V₀ = V₀.sup (fun u => (digraphSccFinsetOf G V₀ u).card) := by rfl

/-- Every vertex's SCC size on `V₀` is bounded by `digraphMaxSccSize G V₀`. -/
theorem card_digraphSccFinsetOf_le_maxSccSize {G : Digraph V} {V₀ : Finset V}
    {u : V} (hu : u ∈ V₀) :
    (digraphSccFinsetOf G V₀ u).card ≤ digraphMaxSccSize G V₀ :=
  Finset.le_sup (f := fun x => (digraphSccFinsetOf G V₀ x).card) hu

end DigraphSCC

/-! ### Finite Traces, Trace Graphs, and Lemma 1 (`lem:onebscc`) -/

/-- A finite nonempty trace `π = r₀ r₁ ⋯ rₙ` of length `n = π.len` over state universe `S`. -/
structure FinTrace (S : Type*) where
  /-- Number of transitions `n` in the trace `r₀ r₁ ⋯ rₙ`. -/
  len : ℕ
  /-- State sequence `i ↦ rᵢ` for `0 ≤ i ≤ n`. -/
  seq : Fin (len + 1) → S

namespace FinTrace

variable {S : Type*}

/-- First state `r₀` of `π`. -/
@[expose] def first (π : FinTrace S) : S := π.seq 0

/-- First state of a trace constructed by `⟨len, seq⟩`. -/
theorem first_mk (len : ℕ) (seq : Fin (len + 1) → S) :
    (⟨len, seq⟩ : FinTrace S).first = seq 0 := rfl

/-- Last state `rₙ` of `π`. -/
@[expose] def last (π : FinTrace S) : S := π.seq (Fin.last π.len)

/-- Last state of a trace constructed by `⟨len, seq⟩`. -/
theorem last_mk (len : ℕ) (seq : Fin (len + 1) → S) :
    (⟨len, seq⟩ : FinTrace S).last = seq (Fin.last len) := rfl

/-- The finite set of states occurring in `π`. -/
noncomputable def states (π : FinTrace S) : Finset S := by
  classical
  exact Finset.univ.image π.seq

/-- Membership in `π.states`. -/
theorem mem_states_iff {π : FinTrace S} {r : S} :
    r ∈ π.states ↔ ∃ i : Fin (π.len + 1), π.seq i = r := by
  classical
  simp [states]

/-- The first state belongs to `π.states`. -/
theorem first_mem_states (π : FinTrace S) : π.first ∈ π.states :=
  mem_states_iff.mpr ⟨0, rfl⟩

/-- The last state belongs to `π.states`. -/
theorem last_mem_states (π : FinTrace S) : π.last ∈ π.states :=
  mem_states_iff.mpr ⟨Fin.last π.len, rfl⟩

/-- A finite trace `π = r₀ ⋯ rₙ` is closed iff `rᵢ = rₙ` for some `0 ≤ i < n` (Definition 2). -/
def IsClosed (π : FinTrace S) : Prop :=
  ∃ i : Fin π.len, π.seq i.castSucc = π.last

/-- Characterization of `FinTrace.IsClosed`. -/
theorem isClosed_iff {π : FinTrace S} :
    π.IsClosed ↔ ∃ i : Fin π.len, π.seq i.castSucc = π.last := Iff.rfl

/-- A finite trace is open iff it is not closed. -/
def IsOpen (π : FinTrace S) : Prop := ¬ π.IsClosed

/-- Characterization of `FinTrace.IsOpen`. -/
theorem isOpen_iff {π : FinTrace S} : π.IsOpen ↔ ¬ π.IsClosed := Iff.rfl

/-- Prefix `ρ[0..n]` of an infinite sequence `ρ : ℕ → S`. -/
@[expose] def prefixOf (ρ : ℕ → S) (n : ℕ) : FinTrace S :=
  ⟨n, fun i => ρ i.1⟩

/-- The first state of `prefixOf ρ n` is `ρ 0`. -/
theorem first_prefixOf (ρ : ℕ → S) (n : ℕ) : (prefixOf ρ n).first = ρ 0 := rfl

/-- The last state of `prefixOf ρ n` is `ρ n`. -/
theorem last_prefixOf (ρ : ℕ → S) (n : ℕ) : (prefixOf ρ n).last = ρ n := rfl

/-- The cylinder cone `Cone(π)` of infinite runs starting with `π`. -/
def cone (π : FinTrace S) : Set (ℕ → S) :=
  { ρ | ∀ i : Fin (π.len + 1), ρ i.1 = π.seq i }

/-- Membership in `cone π`. -/
theorem mem_cone_iff {π : FinTrace S} {ρ : ℕ → S} :
    ρ ∈ π.cone ↔ ∀ i : Fin (π.len + 1), ρ i.1 = π.seq i := Iff.rfl

/-- The directed graph `G_π` of transitions occurring in `π` (`Remark 1` / `Lemma 1`). -/
def traceDigraph (π : FinTrace S) : Digraph S where
  Adj u v := ∃ i : Fin π.len, π.seq i.castSucc = u ∧ π.seq i.succ = v

/-- Adjacency in `G_π`. -/
theorem traceDigraph_adj_iff {π : FinTrace S} {u v : S} :
    π.traceDigraph.Adj u v ↔ ∃ i : Fin π.len, π.seq i.castSucc = u ∧ π.seq i.succ = v := Iff.rfl

/-- Along `π`, earlier positions reach later positions in `G_π`. -/
theorem traceDigraph_reaches_of_le (π : FinTrace S) {i j : Fin (π.len + 1)} (hij : i ≤ j) :
    DigraphReaches π.traceDigraph (π.seq i) (π.seq j) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j.1 = i.1 + k := Nat.exists_eq_add_of_le hij
  induction k generalizing j with
  | zero =>
    have heq : j = i := Fin.ext (by omega)
    subst heq
    exact digraphReaches_refl _ _
  | succ k ih =>
    have hj' : i.1 + k < π.len + 1 := by omega
    let j' : Fin (π.len + 1) := ⟨i.1 + k, hj'⟩
    have hreach : DigraphReaches π.traceDigraph (π.seq i) (π.seq j') :=
      ih (show i ≤ j' from Nat.le_add_right i.1 k) rfl
    let idx : Fin π.len := ⟨i.1 + k, by omega⟩
    have hadj : π.traceDigraph.Adj (π.seq j') (π.seq j) := by
      refine ⟨idx, ?_, ?_⟩
      · congr 1
      · congr 1; exact Fin.ext (by simp [idx]; omega)
    exact digraphReaches_trans hreach (digraphReaches_single hadj)

/-- An SCC of `G_π` on the vertex set `S_π` of states visited by `π`. -/
def IsTraceSCC (π : FinTrace S) (C : Set S) : Prop :=
  ∃ i : Fin (π.len + 1), C = digraphSccOf π.traceDigraph (π.seq i)

/-- A BSCC of `G_π` on the vertex set `S_π`. -/
def IsTraceBSCC (π : FinTrace S) (B : Set S) : Prop :=
  π.IsTraceSCC B ∧ ∀ u ∈ B, ∀ v, π.traceDigraph.Adj u v → v ∈ B

/-- Every `IsTraceSCC` is a `DigraphIsSCC` of `π.traceDigraph`. -/
theorem IsTraceSCC.isSCC {π : FinTrace S} {C : Set S} (hC : π.IsTraceSCC C) :
    DigraphIsSCC π.traceDigraph C := by
  rcases hC with ⟨i, rfl⟩
  exact ⟨π.seq i, rfl⟩

/-- Every `IsTraceSCC` is contained in the visited state set `π.states`. -/
theorem IsTraceSCC.subset_states {π : FinTrace S} {C : Set S} (hC : π.IsTraceSCC C)
    {r : S} (hr : r ∈ C) : r ∈ π.states := by
  rcases hC with ⟨i, rfl⟩
  have h1 : DigraphReaches π.traceDigraph (π.seq i) r := hr.1
  cases h1 with
  | refl => exact mem_states_iff.mpr ⟨i, rfl⟩
  | tail _ hadj =>
    rcases hadj with ⟨j, _, rfl⟩
    exact mem_states_iff.mpr ⟨j.succ, rfl⟩

/-- Every `IsTraceBSCC` is a `DigraphIsBSCC` of `π.traceDigraph`. -/
theorem IsTraceBSCC.isBSCC {π : FinTrace S} {B : Set S} (hB : π.IsTraceBSCC B) :
    DigraphIsBSCC π.traceDigraph B :=
  ⟨hB.1.isSCC, hB.2⟩

/-- **Lemma 1 (totality of `≼`, `lem:onebscc`)**: For every finite trace `π` (open or closed),
the SCC partial order `≼` on the SCCs of `G_π` is a total order. -/
theorem lem_onebscc_total (π : FinTrace S) {C₁ C₂ : Set S}
    (h₁ : π.IsTraceSCC C₁) (h₂ : π.IsTraceSCC C₂) :
    DigraphSccLE π.traceDigraph C₁ C₂ ∨ DigraphSccLE π.traceDigraph C₂ C₁ := by
  rcases h₁ with ⟨i₁, rfl⟩
  rcases h₂ with ⟨i₂, rfl⟩
  rcases le_total i₁ i₂ with hle | hle
  · exact Or.inl ⟨π.seq i₁, mem_digraphSccOf_self _ _, π.seq i₂, mem_digraphSccOf_self _ _,
      π.traceDigraph_reaches_of_le hle⟩
  · exact Or.inr ⟨π.seq i₂, mem_digraphSccOf_self _ _, π.seq i₁, mem_digraphSccOf_self _ _,
      π.traceDigraph_reaches_of_le hle⟩

/-- The unique BSCC of `G_π`: the SCC of the final state `π.last`. -/
def uniqueBSCC (π : FinTrace S) : Set S :=
  digraphSccOf π.traceDigraph π.last

/-- Membership in `π.uniqueBSCC`. -/
theorem mem_uniqueBSCC_iff {π : FinTrace S} {r : S} :
    r ∈ π.uniqueBSCC ↔ DigraphReaches π.traceDigraph π.last r ∧
      DigraphReaches π.traceDigraph r π.last := Iff.rfl

/-- The last state of `π` belongs to `π.uniqueBSCC`. -/
theorem last_mem_uniqueBSCC (π : FinTrace S) : π.last ∈ π.uniqueBSCC :=
  mem_digraphSccOf_self _ _

/-- **Lemma 1 (unique BSCC, `lem:onebscc`)**: For every finite trace `π` (open or closed),
`π.uniqueBSCC` is the unique BSCC of `G_π`. -/
theorem lem_onebscc_unique (π : FinTrace S) :
    π.IsTraceBSCC π.uniqueBSCC ∧ ∀ B, π.IsTraceBSCC B → B = π.uniqueBSCC := by
  have hB : π.IsTraceBSCC π.uniqueBSCC := by
    refine ⟨⟨Fin.last π.len, rfl⟩, fun u hu v hadj => ?_⟩
    rcases hadj with ⟨i, hi1, hi2⟩
    have hreach_v_last : DigraphReaches π.traceDigraph v π.last := by
      rw [← hi2]
      exact π.traceDigraph_reaches_of_le (Fin.le_last i.succ)
    exact ⟨digraphReaches_trans hu.1 (digraphReaches_single ⟨i, hi1, hi2⟩), hreach_v_last⟩
  refine ⟨hB, fun B hB' => ?_⟩
  rcases π.lem_onebscc_total hB'.1 hB.1 with hle | hle
  · exact digraphIsBSCC_eq_of_sccLE hB'.isBSCC hB.1.isSCC hle
  · exact (digraphIsBSCC_eq_of_sccLE hB.isBSCC hB'.1.isSCC hle).symm

/-- Every SCC of `G_π` precedes `π.uniqueBSCC` in the SCC order. -/
theorem sccLE_uniqueBSCC (π : FinTrace S) {C : Set S} (hC : π.IsTraceSCC C) :
    DigraphSccLE π.traceDigraph C π.uniqueBSCC := by
  rcases hC with ⟨i, rfl⟩
  exact ⟨π.seq i, mem_digraphSccOf_self _ _, π.last, π.last_mem_uniqueBSCC,
    π.traceDigraph_reaches_of_le (Fin.le_last i)⟩

/-- Every state in `π.uniqueBSCC` belongs to `π.states`. -/
theorem mem_states_of_mem_uniqueBSCC {π : FinTrace S} {r : S} (hr : r ∈ π.uniqueBSCC) :
    r ∈ π.states :=
  (π.lem_onebscc_unique.1.1).subset_states hr

/-- The finite set of states in `π.uniqueBSCC`. -/
noncomputable def uniqueBSCCFinset (π : FinTrace S) : Finset S := by
  classical
  exact π.states.filter (fun r => r ∈ π.uniqueBSCC)

/-- Membership in `π.uniqueBSCCFinset`. -/
theorem mem_uniqueBSCCFinset_iff {π : FinTrace S} {r : S} :
    r ∈ π.uniqueBSCCFinset ↔ r ∈ π.uniqueBSCC := by
  classical
  simp only [uniqueBSCCFinset, Finset.mem_filter, and_iff_right_iff_imp]
  exact π.mem_states_of_mem_uniqueBSCC

/-- `π.uniqueBSCCFinset` is nonempty (it contains `π.last`). -/
theorem uniqueBSCCFinset_nonempty (π : FinTrace S) : π.uniqueBSCCFinset.Nonempty :=
  ⟨π.last, π.mem_uniqueBSCCFinset_iff.mpr π.last_mem_uniqueBSCC⟩

/-- Number of times transition `(r, r')` occurs in `π` (`Tr_π(r, r')`). -/
noncomputable def transCount (π : FinTrace S) (r r' : S) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin π.len =>
    π.seq i.castSucc = r ∧ π.seq i.succ = r').card

/-- Cardinality formula for `FinTrace.transCount`. -/
theorem transCount_eq_card [DecidableEq S] (π : FinTrace S) (r r' : S) :
    π.transCount r r' =
      (Finset.univ.filter fun i : Fin π.len => π.seq i.castSucc = r ∧ π.seq i.succ = r').card := by
  classical
  unfold transCount
  congr 1
  ext i
  simp

/-- Pair-fiber cardinality equals `transCount`. -/
theorem card_filter_pair_eq_transCount [DecidableEq S] (π : FinTrace S) (p : S × S) :
    (Finset.univ.filter fun i : Fin π.len => (π.seq i.castSucc, π.seq i.succ) = p).card =
      π.transCount p.1 p.2 := by
  classical
  unfold transCount
  congr 1
  ext i
  simp [Prod.ext_iff]

/-- Number of times `π` leaves state `r` (`#_π(r)`, appearances in `r₀ ⋯ r_{n-1}`). -/
noncomputable def leaveCount (π : FinTrace S) (r : S) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin π.len => π.seq i.castSucc = r).card

/-- Cardinality formula for `FinTrace.leaveCount`. -/
theorem leaveCount_eq_card [DecidableEq S] (π : FinTrace S) (r : S) :
    π.leaveCount r = (Finset.univ.filter fun i : Fin π.len => π.seq i.castSucc = r).card := by
  classical
  unfold leaveCount
  congr 1
  ext i
  simp

/-- `transCount π r r' > 0` iff `(r, r')` is an edge of `G_π`. -/
theorem transCount_pos_iff {π : FinTrace S} {r r' : S} :
    0 < π.transCount r r' ↔ π.traceDigraph.Adj r r' := by
  classical
  simp [transCount, Finset.card_pos, Finset.Nonempty, traceDigraph_adj_iff]

/-- `transCount π r r' = 0` when `r ∉ π.states` or `r' ∉ π.states`. -/
theorem transCount_eq_zero_of_not_mem {π : FinTrace S} {r r' : S}
    (h : r ∉ π.states ∨ r' ∉ π.states) : π.transCount r r' = 0 := by
  by_contra hne
  obtain ⟨i, h1, h2⟩ := π.transCount_pos_iff.mp (Nat.pos_of_ne_zero hne)
  rcases h with hr | hr'
  · exact hr (mem_states_iff.mpr ⟨i.castSucc, h1⟩)
  · exact hr' (mem_states_iff.mpr ⟨i.succ, h2⟩)

/-- Summing `transCount π r r'` over `r' ∈ π.states` equals `leaveCount π r`. -/
theorem sum_transCount_eq_leaveCount (π : FinTrace S) (r : S) :
    ∑ r' ∈ π.states, π.transCount r r' = π.leaveCount r := by
  classical
  simp only [transCount, leaveCount]
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, h1, _⟩; exact h1
    · intro h1
      exact ⟨π.seq i.succ, mem_states_iff.mpr ⟨i.succ, rfl⟩, h1, rfl⟩
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hab (ha.2.symm.trans hb.2)

/-- For a closed trace `π`, every visited state `r ∈ π.states` has `leaveCount π r > 0`. -/
theorem leaveCount_pos_of_closed {π : FinTrace S} (hclosed : π.IsClosed)
    {r : S} (hr : r ∈ π.states) : 0 < π.leaveCount r := by
  classical
  obtain ⟨j, rfl⟩ := mem_states_iff.mp hr
  by_cases hj : j.1 < π.len
  · rw [leaveCount, Finset.card_pos]
    refine ⟨⟨j.1, hj⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · have hjlast : j = Fin.last π.len := Fin.ext (by simp; omega)
    rw [hjlast]
    obtain ⟨i, hi⟩ := hclosed
    rw [leaveCount, Finset.card_pos]
    exact ⟨i, by simp [hi, last]⟩

/-- For a closed trace `π`, every visited state has an outgoing edge in `G_π`. -/
theorem exists_adj_of_closed {π : FinTrace S} (hclosed : π.IsClosed)
    {r : S} (hr : r ∈ π.states) : ∃ r' ∈ π.states, π.traceDigraph.Adj r r' := by
  have hpos := π.leaveCount_pos_of_closed hclosed hr
  rw [← π.sum_transCount_eq_leaveCount] at hpos
  obtain ⟨r', hr', hpos'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  exact ⟨r', hr', π.transCount_pos_iff.mp (Nat.pos_of_ne_zero hpos')⟩

/-- `leaveCount π r > 0` iff `r` occurs among `r₀, ..., r_{n-1}`. -/
theorem leaveCount_pos_iff {π : FinTrace S} {r : S} :
    0 < π.leaveCount r ↔ ∃ i : Fin π.len, π.seq i.castSucc = r := by
  classical
  simp [leaveCount, Finset.card_pos, Finset.Nonempty]

/-- For an infinite sequence `ρ` and any `n`, `prefixOf ρ n` has length `n`. -/
theorem prefixOf_len (ρ : ℕ → S) (n : ℕ) : (prefixOf ρ n).len = n := rfl

/-- For any finite subset `F` containing the range of `ρ`, only finitely many prefixes of `ρ`
are open (remark after Definition `def:verdict`, `main.tex:778`). -/
theorem eventually_isClosed_prefixOf {ρ : ℕ → S} {F : Finset S} (hF : ∀ n, ρ n ∈ F) :
    ∀ᶠ n in atTop, (prefixOf ρ n).IsClosed := by
  classical
  have hex : ∀ s ∈ F, ∃ N : ℕ, ∀ m ≥ N, ρ m = s → ∃ k < m, ρ k = s := by
    intro s _
    by_cases h : ∃ k, ρ k = s
    · obtain ⟨k, hk⟩ := h
      exact ⟨k + 1, fun m hm _ => ⟨k, by omega, hk⟩⟩
    · exact ⟨0, fun m _ hm => absurd ⟨m, hm⟩ h⟩
  choose N hN using hex
  let M : ℕ := F.sup (fun s => if hs : s ∈ F then N s hs else 0)
  rw [Filter.eventually_atTop]
  refine ⟨M, fun n hn => ?_⟩
  have hmem : ρ n ∈ F := hF n
  have hle : N (ρ n) hmem ≤ M := by
    have h1 := Finset.le_sup (f := fun s => if hs : s ∈ F then N s hs else 0) hmem
    simpa [hmem] using h1
  obtain ⟨k, hkn, hk⟩ := hN (ρ n) hmem n (le_trans hle hn) rfl
  exact ⟨⟨k, hkn⟩, hk⟩

end FinTrace

end Papers.arxiv_2508_07963
