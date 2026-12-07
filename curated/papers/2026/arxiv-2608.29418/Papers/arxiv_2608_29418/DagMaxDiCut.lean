module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Scheduling to Maximize Weighted Throughput with an Active-Time Budget", arXiv:2608.29418,
   https://arxiv.org/abs/2608.29418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29418.UnboundedBuckets
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Cardinality MaxDiCut on Topologically-Ordered DAGs (`NPHard`)

Self-contained polynomial-time reduction from `Cslib.Complexity.IndependentSet` to Cardinality
`MaxDiCut` on simple topologically-ordered directed acyclic graphs (used as the source problem in
the NP-hardness and no-FPTAS proof of Theorem 1 in `arXiv:2608.29418`, Section 2).

## Main definitions

* `DagMaxDiCutInstance`, `encDagMaxDiCut`: topologically-ordered DAG with target cut size `target`.
* `IsSimpleTopoDAG`, `dagCutSize`, `maxDagCut`, `DagMaxDiCut`: validity, cut size, optimum cut,
  and decision language for Cardinality MaxDiCut on DAGs.
* `indepSetToDagMaxDiCut`: polynomial-time Karp reduction from `Cslib.Complexity.IndependentSet`.

## Main results

* `indepSetToDagMaxDiCut_valid`: every image of `indepSetToDagMaxDiCut` is a simple topological DAG.
* `indepSetToDagMaxDiCut_mem_iff`: `x ∈ IndependentSet ↔ indepSetToDagMaxDiCut x ∈ DagMaxDiCut`.
* `computableInPolyTime_indepSetToDagMaxDiCut`: polynomial-time computability of the reduction.
* `dagMaxDiCut_npHard`: `Cslib.Complexity.NPHard encDagMaxDiCut DagMaxDiCut`.
-/

public section

namespace Papers.arxiv_2608_29418

open Finset Turing.MultiTapeTM Cslib.Complexity

/-- An instance of Cardinality `MaxDiCut` on a topologically-ordered directed acyclic graph
with vertices `{0, ..., numVertices - 1}` and directed arcs `u → v` (`u < v`). -/
@[ext]
structure DagMaxDiCutInstance where
  /-- Number of vertices `n = |V|`. -/
  numVertices : ℕ
  /-- Directed arc list `E` (pairs `(u, v)` with `u < v < n`). -/
  arcs : List (ℕ × ℕ)
  /-- Target cut size `B`. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `DagMaxDiCutInstance` with `numVertices` and arc endpoints in unary and `target`
in binary. -/
def encDagMaxDiCut : DagMaxDiCutInstance ↪ List Bool :=
  ⟨fun x ↦ encPair encUnary (encPair (encList (encPair encUnary encUnary)) encNat)
      (x.numVertices, (x.arcs, x.target)),
    fun a b h ↦ by
      have h' := (encPair encUnary (encPair (encList (encPair encUnary encUnary)) encNat)).injective
        h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl, rfl⟩
      rfl⟩

private theorem computableInPolyTime_dag_toTuple :
    ComputableInPolyTime (fun x : DagMaxDiCutInstance ↦ (x.numVertices, (x.arcs, x.target)))
      encDagMaxDiCut (encPair encUnary (encPair (encList (encPair encUnary encUnary)) encNat)) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

private theorem computableInPolyTime_dag_ofTuple :
    ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) × ℕ ↦ (⟨p.1, p.2.1, p.2.2⟩ : DagMaxDiCutInstance))
      (encPair encUnary (encPair (encList (encPair encUnary encUnary)) encNat)) encDagMaxDiCut :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- `DagMaxDiCutInstance.numVertices` is polynomial-time under `encDagMaxDiCut`. -/
@[fun_prop]
theorem computableInPolyTime_dag_numVertices :
    ComputableInPolyTime DagMaxDiCutInstance.numVertices encDagMaxDiCut encUnary :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_dag_toTuple

/-- `DagMaxDiCutInstance.arcs` is polynomial-time under `encDagMaxDiCut`. -/
@[fun_prop]
theorem computableInPolyTime_dag_arcs :
    ComputableInPolyTime DagMaxDiCutInstance.arcs encDagMaxDiCut
      (encList (encPair encUnary encUnary)) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_dag_toTuple

/-- `DagMaxDiCutInstance.target` is polynomial-time under `encDagMaxDiCut`. -/
@[fun_prop]
theorem computableInPolyTime_dag_target :
    ComputableInPolyTime DagMaxDiCutInstance.target encDagMaxDiCut encNat :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
    computableInPolyTime_dag_toTuple

/-- `DagMaxDiCutInstance.mk` is polynomial-time under `encDagMaxDiCut`. -/
theorem computableInPolyTime_dag_mk {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {arcs : α → List (ℕ × ℕ)} {target : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (ha : ComputableInPolyTime arcs encIn (encList (encPair encUnary encUnary)))
    (ht : ComputableInPolyTime target encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨n a, arcs a, target a⟩ : DagMaxDiCutInstance))
      encIn encDagMaxDiCut :=
  computableInPolyTime_dag_ofTuple.comp (hn.prod (ha.prod ht))

/-- A simple topologically-ordered DAG on `{0, ..., n - 1}` has duplicate-free forward arcs
`u < v < n`. -/
def IsSimpleTopoDAG (n : ℕ) (arcs : List (ℕ × ℕ)) : Prop :=
  arcs.Nodup ∧ ∀ e ∈ arcs, e.1 < e.2 ∧ e.2 < n

/-- Characterization of `IsSimpleTopoDAG`. -/
theorem isSimpleTopoDAG_iff (n : ℕ) (arcs : List (ℕ × ℕ)) :
    IsSimpleTopoDAG n arcs ↔ arcs.Nodup ∧ ∀ e ∈ arcs, e.1 < e.2 ∧ e.2 < n :=
  Iff.rfl

/-- A simple topological DAG on `n` vertices has at most `n * n` arcs. -/
theorem length_arcs_le_sq_of_isSimpleTopoDAG {n : ℕ} {arcs : List (ℕ × ℕ)}
    (h : IsSimpleTopoDAG n arcs) : arcs.length ≤ n * n := by
  have hsub : arcs.toFinset ⊆ Finset.range n ×ˢ Finset.range n := by
    intro e he
    have he' := h.2 e (List.mem_toFinset.mp he)
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  calc arcs.length
      = arcs.toFinset.card := (List.toFinset_card_of_nodup h.1).symm
    _ ≤ (Finset.range n ×ˢ Finset.range n).card := Finset.card_le_card hsub
    _ = n * n := by simp

/-- Number of directed arcs in `arcs` crossing from `S` to `V \ S`. -/
def dagCutSize (arcs : List (ℕ × ℕ)) (S : Finset ℕ) : ℕ :=
  (arcs.filter fun e ↦ decide (e.1 ∈ S ∧ e.2 ∉ S)).length

/-- Characterization of `dagCutSize`. -/
theorem dagCutSize_eq (arcs : List (ℕ × ℕ)) (S : Finset ℕ) :
    dagCutSize arcs S = (arcs.filter fun e ↦ decide (e.1 ∈ S ∧ e.2 ∉ S)).length := by
  rfl

/-- `dagCutSize` is always bounded above by `arcs.length`. -/
theorem dagCutSize_le_length (arcs : List (ℕ × ℕ)) (S : Finset ℕ) :
    dagCutSize arcs S ≤ arcs.length :=
  List.length_filter_le _ _

/-- `dagCutSize` splits additively across list concatenation. -/
theorem dagCutSize_append (l₁ l₂ : List (ℕ × ℕ)) (S : Finset ℕ) :
    dagCutSize (l₁ ++ l₂) S = dagCutSize l₁ S + dagCutSize l₂ S := by
  simp [dagCutSize, List.filter_append]

/-- Maximum directed cut value `max_{S ⊆ {0, ..., n-1}} δ⁺(S)` on a DAG. -/
noncomputable def maxDagCut (n : ℕ) (arcs : List (ℕ × ℕ)) : ℕ :=
  sSup { c : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ dagCutSize arcs S = c }

/-- Every DAG admits a cut `S ⊆ {0, ..., n - 1}` achieving `maxDagCut`. -/
theorem exists_optimal_dagCut (n : ℕ) (arcs : List (ℕ × ℕ)) :
    ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ dagCutSize arcs S = maxDagCut n arcs := by
  let vals : Set ℕ := { c : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ dagCutSize arcs S = c }
  have hne : vals.Nonempty := ⟨dagCutSize arcs ∅, ∅, Finset.empty_subset _, rfl⟩
  have hbdd : BddAbove vals :=
    ⟨arcs.length, by rintro c ⟨S, _, rfl⟩; exact dagCutSize_le_length _ _⟩
  exact Nat.sSup_mem hne hbdd

/-- Every cut `S ⊆ {0, ..., n - 1}` has cut size at most `maxDagCut n arcs`. -/
theorem dagCutSize_le_maxDagCut {n : ℕ} {arcs : List (ℕ × ℕ)} {S : Finset ℕ}
    (hS : S ⊆ Finset.range n) : dagCutSize arcs S ≤ maxDagCut n arcs := by
  refine le_csSup ⟨arcs.length, ?_⟩ ⟨S, hS, rfl⟩
  rintro c ⟨T, _, rfl⟩
  exact dagCutSize_le_length _ _

/-- `maxDagCut` is at most `arcs.length`. -/
theorem maxDagCut_le_length (n : ℕ) (arcs : List (ℕ × ℕ)) :
    maxDagCut n arcs ≤ arcs.length := by
  obtain ⟨S, _, hS⟩ := exists_optimal_dagCut n arcs
  rw [← hS]
  exact dagCutSize_le_length _ _

/-- Decision language for Cardinality `MaxDiCut` on simple topologically-ordered DAGs. -/
def DagMaxDiCut : Set DagMaxDiCutInstance :=
  {x | IsSimpleTopoDAG x.numVertices x.arcs ∧
    ∃ S : Finset ℕ, S ⊆ Finset.range x.numVertices ∧ x.target ≤ dagCutSize x.arcs S}

/-- Characterization of `DagMaxDiCut` membership via `maxDagCut`. -/
theorem mem_DagMaxDiCut_iff {x : DagMaxDiCutInstance} :
    x ∈ DagMaxDiCut ↔ IsSimpleTopoDAG x.numVertices x.arcs ∧
      x.target ≤ maxDagCut x.numVertices x.arcs := by
  constructor
  · rintro ⟨hvalid, S, hS, hcut⟩
    exact ⟨hvalid, hcut.trans (dagCutSize_le_maxDagCut hS)⟩
  · rintro ⟨hvalid, hmax⟩
    obtain ⟨S, hS, hEq⟩ := exists_optimal_dagCut x.numVertices x.arcs
    exact ⟨hvalid, S, hS, hEq ▸ hmax⟩

/-! ### Polynomial-time reduction from `Cslib.Complexity.IndependentSet` to `DagMaxDiCut` -/

/-- Oriented undirected edge list of `G` indexed by `G.distinctVertices`: all `(i, j)` with
`i < j < |V|` whose declared vertices are adjacent in `G`. -/
def graphIndexedEdges (G : Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let nv := vs.length
  let pairs := (List.range nv).flatMap fun i ↦
    ((List.range nv).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)
  pairs.filter fun p ↦ G.adjBool (vs.getD p.1 0) (vs.getD p.2 0)

private lemma mem_graphIndexedEdges_iff {G : Graph} {p : ℕ × ℕ} :
    p ∈ graphIndexedEdges G ↔
      p.1 < p.2 ∧ p.2 < G.distinctVertices.length ∧
      G.toSimpleGraph.Adj (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0) := by
  simp only [graphIndexedEdges, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨⟨i, hi, j, ⟨hj, hij⟩, hpair⟩, hadj⟩
    cases hpair
    exact ⟨hij, hj, hadj⟩
  · rintro ⟨h1, h2, hadj⟩
    exact ⟨⟨p.1, h1.trans h2, p.2, ⟨h2, h1⟩, rfl⟩, hadj⟩

private lemma nodup_graphIndexedEdges (G : Graph) : (graphIndexedEdges G).Nodup := by
  unfold graphIndexedEdges
  refine List.Nodup.filter _ ?_
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · refine List.Nodup.map (fun a b h ↦ by cases h; rfl) ?_
    exact (List.nodup_range).filter _
  · refine (List.nodup_range).imp_of_mem fun {i j} _ _ hij p hp1 hp2 ↦ ?_
    simp only [List.mem_map] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h⟩
    exact hij (congrArg Prod.fst h).symm

/-- Reduction from `IndependentSetInstance` to `DagMaxDiCutInstance`:
creates `ne` source vertices `0..ne-1`, `nv` original vertices `ne..ne+nv-1`, and one sink
`ne+nv`, with arcs `(k, ne+i)` and `(ne+i, ne+j)` for each indexed edge `es[k] = (i, j)` plus
`(ne+i, ne+nv)` for every vertex `i < nv`, and target `ne + x.m`. -/
def indepSetToDagMaxDiCut (x : IndependentSetInstance) : DagMaxDiCutInstance :=
  let nv := x.graph.distinctVertices.length
  let es := graphIndexedEdges x.graph
  let ne := es.length
  let arcs1 := es.zipIdx.map fun p ↦ (p.2, ne + p.1.1)
  let arcs2 := es.map fun e ↦ (ne + e.1, ne + e.2)
  let arcs3 := (List.range nv).map fun i ↦ (ne + i, ne + nv)
  ⟨ne + nv + 1, arcs1 ++ arcs2 ++ arcs3, ne + x.m⟩

/-- Every DAG produced by `indepSetToDagMaxDiCut` is a valid simple topological DAG. -/
theorem indepSetToDagMaxDiCut_valid (x : IndependentSetInstance) :
    IsSimpleTopoDAG (indepSetToDagMaxDiCut x).numVertices (indepSetToDagMaxDiCut x).arcs := by
  unfold indepSetToDagMaxDiCut IsSimpleTopoDAG
  dsimp only
  set nv := x.graph.distinctVertices.length
  set es := graphIndexedEdges x.graph
  set ne := es.length
  set arcs1 := es.zipIdx.map fun p ↦ (p.2, ne + p.1.1)
  set arcs2 := es.map fun e ↦ (ne + e.1, ne + e.2)
  set arcs3 := (List.range nv).map fun i ↦ (ne + i, ne + nv)
  have hes_bnd : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < nv := fun e he ↦
    let h := mem_graphIndexedEdges_iff.mp he; ⟨h.1, h.2.1⟩
  have h1_bnd : ∀ a ∈ arcs1, a.1 < ne ∧ ne ≤ a.2 ∧ a.2 < ne + nv := by
    intro a ha
    obtain ⟨⟨e, k⟩, hmem, rfl⟩ := List.mem_map.mp ha
    have hget := List.mem_zipIdx_iff_getElem?.mp hmem
    have hk : k < es.length := by
      by_contra hge
      simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    have he : e ∈ es := List.mem_of_getElem? hget
    have hb := hes_bnd e he
    exact ⟨hk, Nat.le_add_right ne e.1, by dsimp; omega⟩
  have h2_bnd : ∀ a ∈ arcs2, ne ≤ a.1 ∧ a.1 < a.2 ∧ a.2 < ne + nv := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hb := hes_bnd e he
    exact ⟨Nat.le_add_right ne e.1, by omega, by omega⟩
  have h3_bnd : ∀ a ∈ arcs3, ne ≤ a.1 ∧ a.1 < ne + nv ∧ a.2 = ne + nv := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_range] at hi
    exact ⟨Nat.le_add_right ne i, by omega, rfl⟩
  have hnd1 : arcs1.Nodup := by
    have hidx : (arcs1.map Prod.fst) = List.range ne := by
      apply List.ext_getElem
      · simp [arcs1, ne]
      · intro i hi _
        simp [arcs1]
    exact List.Nodup.of_map Prod.fst (hidx ▸ List.nodup_range)
  have hnd2 : arcs2.Nodup :=
    (nodup_graphIndexedEdges x.graph).map fun e₁ e₂ h ↦ by
      cases e₁; cases e₂
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact Prod.ext h.1 h.2
  have hnd3 : arcs3.Nodup :=
    List.nodup_range.map fun i j h ↦ by
      simp only [Prod.mk.injEq, add_right_inj] at h
      exact h.1
  have hdisj12 : ∀ a ∈ arcs1, ∀ b ∈ arcs2, a ≠ b := fun a ha1 b ha2 heq ↦ by
    subst heq; have := h1_bnd a ha1; have := h2_bnd a ha2; omega
  have hdisj123 : ∀ a ∈ arcs1 ++ arcs2, ∀ b ∈ arcs3, a ≠ b := fun a ha12 b ha3 heq ↦ by
    subst heq
    have h3 := h3_bnd a ha3
    rcases List.mem_append.mp ha12 with ha1 | ha2
    · have := h1_bnd a ha1; omega
    · have := h2_bnd a ha2; omega
  refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd1, hnd2, hdisj12⟩, hnd3, hdisj123⟩,
    fun a ha ↦ ?_⟩
  rcases List.mem_append.mp ha with ha12 | ha3
  · rcases List.mem_append.mp ha12 with ha1 | ha2
    · have := h1_bnd a ha1; omega
    · have := h2_bnd a ha2; omega
  · have := h3_bnd a ha3; omega

/-- Helper bounding the combined crossing contribution of `arcs1` and `arcs2` for every edge
`es[k] = (i, j)`. -/
private lemma dagCut_arcs1_add_arcs2_le (es : List (ℕ × ℕ)) (ne : ℕ) (S : Finset ℕ) :
    dagCutSize (es.zipIdx.map fun p ↦ (p.2, ne + p.1.1)) S +
      dagCutSize (es.map fun e ↦ (ne + e.1, ne + e.2)) S +
      (es.filter fun e ↦ decide (ne + e.1 ∈ S ∧ ne + e.2 ∈ S)).length ≤ es.length := by
  have hgen : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
      dagCutSize ((l.zipIdx off).map fun p ↦ (p.2, ne + p.1.1)) S +
        dagCutSize (l.map fun e ↦ (ne + e.1, ne + e.2)) S +
        (l.filter fun e ↦ decide (ne + e.1 ∈ S ∧ ne + e.2 ∈ S)).length ≤ l.length := by
    intro l
    induction l with
    | nil => intro off; simp [dagCutSize]
    | cons e rest ih =>
      intro off
      have ih' := ih (off + 1)
      simp only [List.zipIdx_cons, List.map_cons, dagCutSize, List.filter_cons,
        List.length_cons] at ih' ⊢
      by_cases h1 : ne + e.1 ∈ S <;> by_cases h2 : ne + e.2 ∈ S <;>
        by_cases h0 : off ∈ S <;>
        simp only [h0, h1, h2, not_true_eq_false, not_false_eq_true, and_self, and_false,
          false_and, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega
  exact hgen es 0

/-- Helper showing that if `S` corresponds to an independent set `A`, then for every edge
`es[k] = (i, j)` with `i ∉ A` (source `k ∈ S`) or `i ∈ A ∧ j ∉ A`, at least one of the two
arcs `(k, ne+i)` or `(ne+i, ne+j)` crosses `S`. -/
private lemma dagCut_arcs1_add_arcs2_ge {es : List (ℕ × ℕ)} {ne : ℕ} {A : Finset ℕ}
    (hind : ∀ e ∈ es, ¬ (e.1 ∈ A ∧ e.2 ∈ A))
    {S : Finset ℕ} (hS_src : ∀ k < es.length, k ∈ S ↔ (es.getD k (0, 0)).1 ∉ A)
    (hS_v : ∀ i, ne + i ∈ S ↔ i ∈ A) :
    es.length ≤ dagCutSize (es.zipIdx.map fun p ↦ (p.2, ne + p.1.1)) S +
      dagCutSize (es.map fun e ↦ (ne + e.1, ne + e.2)) S := by
  have hgen : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
      (∀ e ∈ l, ¬ (e.1 ∈ A ∧ e.2 ∈ A)) →
      (∀ k < l.length, off + k ∈ S ↔ (l.getD k (0, 0)).1 ∉ A) →
      l.length ≤ dagCutSize ((l.zipIdx off).map fun p ↦ (p.2, ne + p.1.1)) S +
        dagCutSize (l.map fun e ↦ (ne + e.1, ne + e.2)) S := by
    intro l
    induction l with
    | nil => intro _ _ _; simp [dagCutSize]
    | cons e rest ih =>
      intro off hindl hsrc
      have ih' := ih (off + 1)
        (fun x hx ↦ hindl x (List.mem_cons_of_mem _ hx))
        (fun k hk ↦ by
          have := hsrc (k + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 k, List.getD_cons_succ] using this)
      have he_ind := hindl e List.mem_cons_self
      have hoff : off ∈ S ↔ e.1 ∉ A := by
        simpa [List.getD_cons_zero] using hsrc 0 (by simp)
      simp only [List.zipIdx_cons, List.map_cons, dagCutSize, List.filter_cons,
        List.length_cons] at ih' ⊢
      by_cases h1 : e.1 ∈ A
      · have h2 : e.2 ∉ A := fun h2 ↦ he_ind ⟨h1, h2⟩
        have hv1 : ne + e.1 ∈ S := (hS_v e.1).mpr h1
        have hv2 : ne + e.2 ∉ S := fun h ↦ h2 ((hS_v e.2).mp h)
        simp only [hv1, hv2, not_true_eq_false, not_false_eq_true, and_self, and_false,
          decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · have h0 : off ∈ S := hoff.mpr h1
        have hv1 : ne + e.1 ∉ S := fun h ↦ h1 ((hS_v e.1).mp h)
        simp only [h0, hv1, not_false_eq_true, and_self,
          false_and, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
  exact hgen es 0 hind (by simpa using hS_src)

/-- Exact correctness of the reduction `indepSetToDagMaxDiCut`. -/
theorem indepSetToDagMaxDiCut_mem_iff (x : IndependentSetInstance) :
    x ∈ IndependentSet ↔ indepSetToDagMaxDiCut x ∈ DagMaxDiCut := by
  set vs := x.graph.distinctVertices
  set nv := vs.length
  set es := graphIndexedEdges x.graph
  set ne := es.length
  have hvalid := indepSetToDagMaxDiCut_valid x
  constructor
  · intro hx
    rw [mem_IndependentSet_iff] at hx
    obtain ⟨I, hI_vert, hI_ind, hI_card⟩ := hx
    -- Pull `I` back to index set `A ⊆ Finset.range nv`.
    let A : Finset ℕ := (Finset.range nv).filter fun i ↦ vs.getD i 0 ∈ I
    have hA_card : A.card = x.m := by
      have hbij : Finset.image (fun i ↦ vs.getD i 0) A = I := by
        ext v
        simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨i, ⟨_, hvi⟩, rfl⟩; exact hvi
        · intro hv
          have hv_mem : v ∈ vs := Graph.mem_distinctVertices.mpr (hI_vert v hv)
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv_mem
          exact ⟨i, ⟨hi, by simpa [List.getD_eq_getElem?_getD, hi] using hv⟩,
            by simp [List.getD_eq_getElem?_getD, hi]⟩
      have hinj : Set.InjOn (fun i ↦ vs.getD i 0) (A : Set ℕ) := by
        intro i hi j hj heq
        have hi' : i < nv := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        have hj' : j < nv := (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
          List.getElem?_eq_getElem hj', Option.getD_some] at heq
        exact (List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices x.graph)).mp heq
      rw [← hI_card, ← hbij, Finset.card_image_of_injOn hinj]
    have hA_ind : ∀ e ∈ es, ¬ (e.1 ∈ A ∧ e.2 ∈ A) := by
      rintro e he ⟨h1, h2⟩
      have hmem := mem_graphIndexedEdges_iff.mp he
      have hv1 : vs.getD e.1 0 ∈ I := (Finset.mem_filter.mp h1).2
      have hv2 : vs.getD e.2 0 ∈ I := (Finset.mem_filter.mp h2).2
      have hne : vs.getD e.1 0 ≠ vs.getD e.2 0 := hmem.2.2.ne
      exact hI_ind hv1 hv2 hne hmem.2.2
    let S : Finset ℕ :=
      ((Finset.range ne).filter fun k ↦ (es.getD k (0, 0)).1 ∉ A) ∪
      (A.image fun i ↦ ne + i)
    have hS_sub : S ⊆ Finset.range (ne + nv + 1) := by
      intro u hu
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hu
      rcases hu with ⟨hk, _⟩ | ⟨i, hi, rfl⟩
      · exact Finset.mem_range.mpr (by omega)
      · have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact Finset.mem_range.mpr (by omega)
    have hS_src : ∀ k < ne, k ∈ S ↔ (es.getD k (0, 0)).1 ∉ A := by
      intro k hk
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro (⟨_, h⟩ | ⟨i, _, hi⟩)
        · exact h
        · omega
      · intro h; exact Or.inl ⟨hk, h⟩
    have hS_v : ∀ i, ne + i ∈ S ↔ i ∈ A := by
      intro i
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro (⟨hk, _⟩ | ⟨j, hj, hij⟩)
        · omega
        · have : j = i := by omega
          rwa [← this]
      · intro hi; exact Or.inr ⟨i, hi, rfl⟩
    have ht_not : ne + nv ∉ S := by
      rw [hS_v]
      intro h
      have := Finset.mem_range.mp (Finset.mem_filter.mp h).1
      omega
    have h12 := dagCut_arcs1_add_arcs2_ge hA_ind hS_src hS_v
    have h3 : dagCutSize ((List.range nv).map fun i ↦ (ne + i, ne + nv)) S = A.card := by
      have hfilt :
          (((List.range nv).map fun i ↦ (ne + i, ne + nv)).filter
              fun e ↦ decide (e.1 ∈ S ∧ e.2 ∉ S)).length =
            ((List.range nv).filter fun i ↦ decide (i ∈ A)).length := by
        rw [List.filter_map, List.length_map]
        congr 2; funext i
        have hnvA : nv ∉ A := by simp [A]
        simp [hS_v, hnvA]
      rw [dagCutSize, hfilt]
      have hnd : ((List.range nv).filter fun i ↦ decide (i ∈ A)).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_range.mp (Finset.mem_filter.mp h).1, h⟩⟩
    refine ⟨hvalid, S, hS_sub, ?_⟩
    unfold indepSetToDagMaxDiCut
    dsimp only
    rw [dagCutSize_append, dagCutSize_append]
    dsimp only [nv, es, ne, vs] at h12 h3 hA_card ⊢
    omega
  · rintro ⟨_, S, _, hcut⟩
    unfold indepSetToDagMaxDiCut at hcut
    dsimp only at hcut
    rw [dagCutSize_append, dagCutSize_append] at hcut
    have h12_le := dagCut_arcs1_add_arcs2_le es ne S
    by_cases ht : ne + nv ∈ S
    · have h3_zero : dagCutSize ((List.range nv).map fun i ↦ (ne + i, ne + nv)) S = 0 := by
        rw [dagCutSize, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        simp [ht]
      dsimp only [nv, es, ne, vs] at h12_le h3_zero
      have hm0 : x.m = 0 := by omega
      rw [mem_IndependentSet_iff, hm0]
      exact ⟨∅, by simp, by simp [SimpleGraph.isNIndepSet_iff]⟩
    · let A : Finset ℕ := (Finset.range nv).filter fun i ↦ ne + i ∈ S
      have h3_eq : dagCutSize ((List.range nv).map fun i ↦ (ne + i, ne + nv)) S = A.card := by
        have hfilt :
            (((List.range nv).map fun i ↦ (ne + i, ne + nv)).filter
                fun e ↦ decide (e.1 ∈ S ∧ e.2 ∉ S)).length =
              ((List.range nv).filter fun i ↦ decide (ne + i ∈ S)).length := by
          rw [List.filter_map, List.length_map]
          congr 2; funext i
          simp [ht]
        rw [dagCutSize, hfilt]
        have hnd : ((List.range nv).filter fun i ↦ decide (ne + i ∈ S)).Nodup :=
          List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1
        ext i
        simp [A]
      set bad := es.filter fun e ↦ decide (ne + e.1 ∈ S ∧ ne + e.2 ∈ S)
      have hbad_le : x.m + bad.length ≤ A.card := by
        dsimp only [nv, es, ne, vs, bad] at h12_le h3_eq ⊢
        omega
      let B : Finset ℕ := A \ (bad.map Prod.fst).toFinset
      have hB_card : x.m ≤ B.card := by
        have h1 : (bad.map Prod.fst).toFinset.card ≤ bad.length := by
          simpa using List.toFinset_card_le (bad.map Prod.fst)
        have h2 : A.card - (bad.map Prod.fst).toFinset.card ≤ B.card :=
          Finset.le_card_sdiff _ _
        omega
      obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hB_card
      let I : Finset ℕ := B'.image fun i ↦ vs.getD i 0
      rw [mem_IndependentSet_iff]
      refine ⟨I, ?_, ?_, ?_⟩
      · intro v hv
        obtain ⟨i, hiB', rfl⟩ := Finset.mem_image.mp hv
        have hiA : i ∈ A := (Finset.mem_sdiff.mp (hB'sub hiB')).1
        have hilt : i < nv := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some]
        exact Graph.mem_distinctVertices.mp (List.getElem_mem hilt)
      · intro u hu v hv huv hadj
        obtain ⟨i, hiB', rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, hjB', rfl⟩ := Finset.mem_image.mp hv
        have hiB : i ∈ B := hB'sub hiB'
        have hjB : j ∈ B := hB'sub hjB'
        have hiA : i ∈ A := (Finset.mem_sdiff.mp hiB).1
        have hjA : j ∈ A := (Finset.mem_sdiff.mp hjB).1
        have hilt : i < nv := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
        have hjlt : j < nv := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
        have hiS : ne + i ∈ S := (Finset.mem_filter.mp hiA).2
        have hjS : ne + j ∈ S := (Finset.mem_filter.mp hjA).2
        have hij_ne : i ≠ j := fun h ↦ huv (by rw [h])
        rcases lt_or_gt_of_ne hij_ne with hij | hji
        · have he_es : (i, j) ∈ es := mem_graphIndexedEdges_iff.mpr ⟨hij, hjlt, hadj⟩
          have he_bad : (i, j) ∈ bad := List.mem_filter.mpr ⟨he_es, by simp [hiS, hjS]⟩
          have hi_bad : i ∈ (bad.map Prod.fst).toFinset :=
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i, j), he_bad, rfl⟩)
          exact (Finset.mem_sdiff.mp hiB).2 hi_bad
        · have he_es : (j, i) ∈ es := mem_graphIndexedEdges_iff.mpr ⟨hji, hilt, hadj.symm⟩
          have he_bad : (j, i) ∈ bad := List.mem_filter.mpr ⟨he_es, by simp [hiS, hjS]⟩
          have hj_bad : j ∈ (bad.map Prod.fst).toFinset :=
            List.mem_toFinset.mpr (List.mem_map.mpr ⟨(j, i), he_bad, rfl⟩)
          exact (Finset.mem_sdiff.mp hjB).2 hj_bad
      · rw [Finset.card_image_of_injOn, hB'card]
        intro i hi j hj heq
        have hiA : i ∈ A := (Finset.mem_sdiff.mp (hB'sub hi)).1
        have hjA : j ∈ A := (Finset.mem_sdiff.mp (hB'sub hj)).1
        have hilt : i < nv := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
        have hjlt : j < nv := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt,
          List.getElem?_eq_getElem hjlt, Option.getD_some] at heq
        exact (List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices x.graph)).mp heq

/-- `graphIndexedEdges` is polynomial-time from `encGraph` to unary index pairs. -/
theorem computableInPolyTime_graphIndexedEdges :
    ComputableInPolyTime graphIndexedEdges encGraph (encList (encPair encUnary encUnary)) := by
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hnv : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp' hvs
  have hrange : ComputableInPolyTime (fun G : Graph ↦ List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    computableInPolyTime_listRange.comp' hnv
  have hrow : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        ((List.range p.1.distinctVertices.length).filter fun j ↦ decide (p.2 < j)).map
          fun j ↦ (p.2, j))
      (encPair encGraph encUnary) (encList (encPair encUnary encUnary)) := by
    let encP := encPair encGraph encUnary
    have hG := ComputableInPolyTime.fst encGraph encUnary
    have hi := ComputableInPolyTime.snd encGraph encUnary
    have hr := hrange.comp' hG
    have hfilt : ComputableInPolyTime
        (fun p : Graph × ℕ ↦
          (List.range p.1.distinctVertices.length).filter fun j ↦ decide (p.2 < j))
        encP (encList encUnary) :=
      ComputableInPolyTime.filterWithInput hr
        (ComputableInPolyTime.unary_lt'
          (hi.comp' (ComputableInPolyTime.fst encP encUnary))
          (ComputableInPolyTime.snd encP encUnary))
    exact ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.fst encUnary encUnary).prod
        (ComputableInPolyTime.snd encUnary encUnary))
      hi hfilt
  have hpairs : ComputableInPolyTime
      (fun G : Graph ↦
        (List.range G.distinctVertices.length).flatMap fun i ↦
          ((List.range G.distinctVertices.length).filter fun j ↦ decide (i < j)).map
            fun j ↦ (i, j))
      encGraph (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.flatMapWithInput hrange hrow
  let encGP := encPair encGraph (encPair encUnary encUnary)
  have hG := ComputableInPolyTime.fst encGraph (encPair encUnary encUnary)
  have hp := ComputableInPolyTime.snd encGraph (encPair encUnary encUnary)
  have hp1 : ComputableInPolyTime (fun q : Graph × ℕ × ℕ ↦ q.2.1) encGP encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp' hp
  have hp2 : ComputableInPolyTime (fun q : Graph × ℕ × ℕ ↦ q.2.2) encGP encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp' hp
  have hv1 : ComputableInPolyTime (fun q : Graph × ℕ × ℕ ↦ q.1.distinctVertices.getD q.2.1 0)
      (encPair encGraph (encPair encUnary encUnary)) encNat :=
    ComputableInPolyTime.listGetDWithInput (hvs.comp' hG) hp1 0
  have hv2 : ComputableInPolyTime (fun q : Graph × ℕ × ℕ ↦ q.1.distinctVertices.getD q.2.2 0)
      (encPair encGraph (encPair encUnary encUnary)) encNat :=
    ComputableInPolyTime.listGetDWithInput (hvs.comp' hG) hp2 0
  have hadj : ComputableInPolyTime
      (fun q : Graph × ℕ × ℕ ↦
        q.1.adjBool (q.1.distinctVertices.getD q.2.1 0) (q.1.distinctVertices.getD q.2.2 0))
      (encPair encGraph (encPair encUnary encUnary)) encBool :=
    Graph.computableInPolyTime_adjBool_comp hG hv1 hv2
  have hres := ComputableInPolyTime.filterWithInput
    (test := fun (G : Graph) (p : ℕ × ℕ) ↦
      G.adjBool (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0))
    hpairs hadj
  exact hres.of_enc_eq fun G ↦ congrArg (encList (encPair encUnary encUnary))
    (by unfold graphIndexedEdges; rfl)

/-- `indepSetToDagMaxDiCut` is computable in polynomial time. -/
theorem computableInPolyTime_indepSetToDagMaxDiCut :
    ComputableInPolyTime indepSetToDagMaxDiCut encIndependentSetInstance encDagMaxDiCut := by
  have hG : ComputableInPolyTime IndependentSetInstance.graph encIndependentSetInstance encGraph :=
    encIndependentSetInstance_graph_polyTime ComputableInPolyTime.id'
  have hm : ComputableInPolyTime IndependentSetInstance.m encIndependentSetInstance encNat :=
    encIndependentSetInstance_m_polyTime ComputableInPolyTime.id'
  have hnv : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ x.graph.distinctVertices.length)
      encIndependentSetInstance encUnary :=
    ((ComputableInPolyTime.length_list encNat).comp'
      (Graph.computableInPolyTime_distinctVertices.comp' hG)).of_enc_eq
      fun _ ↦ congrArg encUnary rfl
  have hes : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ graphIndexedEdges x.graph)
      encIndependentSetInstance (encList (encPair encUnary encUnary)) :=
    (computableInPolyTime_graphIndexedEdges.comp' hG).of_enc_eq
      fun _ ↦ congrArg (encList (encPair encUnary encUnary)) rfl
  have hne : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ (graphIndexedEdges x.graph).length)
      encIndependentSetInstance encUnary :=
    ((ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp' hes).of_enc_eq
      fun _ ↦ congrArg encUnary rfl
  have hnumV : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (graphIndexedEdges x.graph).length + x.graph.distinctVertices.length + 1)
      encIndependentSetInstance encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hne hnv)
      (ComputableInPolyTime.const 1)
  have hzip : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ (graphIndexedEdges x.graph).zipIdx)
      encIndependentSetInstance (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    ((ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp' hes).of_enc_eq
      fun _ ↦ congrArg (encList (encPair (encPair encUnary encUnary) encUnary)) rfl
  have harcs1 : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (graphIndexedEdges x.graph).zipIdx.map fun p ↦
          (p.2, (graphIndexedEdges x.graph).length + p.1.1))
      encIndependentSetInstance (encList (encPair encUnary encUnary)) := by
    let encA := encPair (encPair encUnary encUnary) encUnary
    have hpar := ComputableInPolyTime.fst encUnary encA
    have hel := ComputableInPolyTime.snd encUnary encA
    have hf : ComputableInPolyTime
        (fun q : ℕ × ((ℕ × ℕ) × ℕ) ↦ (q.2.2, q.1 + q.2.1.1))
        (encPair encUnary encA) (encPair encUnary encUnary) :=
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp' hel).prod
        (ComputableInPolyTime.unary_add' hpar
          ((ComputableInPolyTime.fst encUnary encUnary).comp'
            ((ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp' hel)))
    exact ComputableInPolyTime.mapWith hf hne hzip
  have harcs2 : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (graphIndexedEdges x.graph).map fun e ↦
          ((graphIndexedEdges x.graph).length + e.1, (graphIndexedEdges x.graph).length + e.2))
      encIndependentSetInstance (encList (encPair encUnary encUnary)) := by
    let encE := encPair encUnary encUnary
    have hpar := ComputableInPolyTime.fst encUnary encE
    have hel := ComputableInPolyTime.snd encUnary encE
    have hf : ComputableInPolyTime
        (fun q : ℕ × (ℕ × ℕ) ↦ (q.1 + q.2.1, q.1 + q.2.2))
        (encPair encUnary encE) encE :=
      (ComputableInPolyTime.unary_add' hpar
        ((ComputableInPolyTime.fst encUnary encUnary).comp' hel)).prod
        (ComputableInPolyTime.unary_add' hpar
          ((ComputableInPolyTime.snd encUnary encUnary).comp' hel))
    exact ComputableInPolyTime.mapWith hf hne hes
  have harcs3 : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        (List.range x.graph.distinctVertices.length).map fun i ↦
          ((graphIndexedEdges x.graph).length + i,
            (graphIndexedEdges x.graph).length + x.graph.distinctVertices.length))
      encIndependentSetInstance (encList (encPair encUnary encUnary)) := by
    let encP := encPair encUnary encUnary
    have hpar := ComputableInPolyTime.fst encP encUnary
    have hi := ComputableInPolyTime.snd encP encUnary
    have hp1 := (ComputableInPolyTime.fst encUnary encUnary).comp' hpar
    have hp2 := (ComputableInPolyTime.snd encUnary encUnary).comp' hpar
    have hf : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ ↦ (q.1.1 + q.2, q.1.1 + q.1.2))
        (encPair encP encUnary) encP :=
      (ComputableInPolyTime.unary_add' hp1 hi).prod (ComputableInPolyTime.unary_add' hp1 hp2)
    exact ComputableInPolyTime.mapWith hf (hne.prod hnv)
      ((computableInPolyTime_listRange.comp' hnv).of_enc_eq fun _ ↦ congrArg (encList encUnary) rfl)
  have harcs12 : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦
        ((graphIndexedEdges x.graph).zipIdx.map fun p ↦
          (p.2, (graphIndexedEdges x.graph).length + p.1.1)) ++
        ((graphIndexedEdges x.graph).map fun e ↦
          ((graphIndexedEdges x.graph).length + e.1, (graphIndexedEdges x.graph).length + e.2)))
      encIndependentSetInstance (encList (encPair encUnary encUnary)) :=
    ((ComputableInPolyTime.listAppend (encPair encUnary encUnary)).comp'
      (harcs1.prod harcs2)).of_enc_eq fun _ ↦ congrArg (encList (encPair encUnary encUnary)) rfl
  have harcs : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ (indepSetToDagMaxDiCut x).arcs)
      encIndependentSetInstance (encList (encPair encUnary encUnary)) :=
    ((ComputableInPolyTime.listAppend (encPair encUnary encUnary)).comp'
      (harcs12.prod harcs3)).of_enc_eq fun _ ↦
        congrArg (encList (encPair encUnary encUnary)) (by unfold indepSetToDagMaxDiCut; rfl)
  have htarget : ComputableInPolyTime
      (fun x : IndependentSetInstance ↦ (graphIndexedEdges x.graph).length + x.m)
      encIndependentSetInstance encNat :=
    ComputableInPolyTime.binary_add'
      ((ComputableInPolyTime.unary_to_binary.comp' hne).of_enc_eq fun _ ↦ congrArg encNat rfl) hm
  exact (computableInPolyTime_dag_mk hnumV harcs htarget).of_enc_eq fun _ ↦
    congrArg encDagMaxDiCut (by unfold indepSetToDagMaxDiCut; rfl)

/-- Cardinality `MaxDiCut` on simple topologically-ordered DAGs is NP-hard. -/
theorem dagMaxDiCut_npHard : NPHard encDagMaxDiCut DagMaxDiCut :=
  IndependentSet_npHard.trans
    ⟨indepSetToDagMaxDiCut, computableInPolyTime_indepSetToDagMaxDiCut,
      indepSetToDagMaxDiCut_mem_iff⟩

end Papers.arxiv_2608_29418
