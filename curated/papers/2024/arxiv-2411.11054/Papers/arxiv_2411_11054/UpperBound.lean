module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merav Parter, Elad Tzalik, "Connectivity
   Certificate against Bounded-Degree Faults: Simpler, Better and Supporting Vertex Faults",
   arXiv:2411.11054, https://arxiv.org/abs/2411.11054. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Graph.Simple
public import Papers.arxiv_2411_11054.BlockingSet
public import TauCeti.Combinatorics.Graph.Orientation.Indegree

import Mathlib.Combinatorics.SimpleGraph.Finite
import Papers.arxiv_2411_11054.Orientation
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound for Mixed Faulty-Degree Certificates (Lemma 2.7 & Theorem 1.3)

Formalizes the simple-graph size analysis of Section 2 (`main.tex:381-406`) and the Main Result
Theorem 1.3 (`thm:size-fMFD`, `main.tex:233-235`) of Parter and Tzalik (`arXiv:2411.11054`),
together with a boundary counterexample and sharp repairs for the regime `f < n < 2 f` (see
`README.md`, `## Formalization Notes`).

## Main results

* `exists_orientation_outdegree_le_of_mfdBlockingSet`: core orientation bound of Lemma 2.7
  (`main.tex:387-405`) — any finite simple graph `G` with an `f`-MFD blocking set (`f ≥ 1`) admits
  an orientation of `Graph.ofSimpleGraph G` with outdegree at most `10 * f * log₂((n + 2 f) / f)`.
* `card_edgeSet_le_of_mfdBlockingSet`: exact edge-count bound
  `|E(G)| ≤ 10 * f * n * log₂((n + 2 f) / f)`.
* `card_edgeSet_le_of_mfdBlockingSet_of_two_mul_le`: Lemma 2.7 (`main.tex:381-383`) — under
  `2 * f ≤ n` (in particular `10 * f < n`), `|E(G)| ≤ 20 * f * n * log₂(n / f)`.
* `card_edgeSet_ftGreedyMFDCertificate_le`: size bound for Algorithm 1 (`main.tex:382`).
* `exists_mfdCertificate_card_le_min_log_shift`, `exists_mfdCertificate_card_le_min_two_mul`, and
  `exists_mfdCertificate_card_le_min_of_two_mul_le`: sharp forms of Theorem 1.3 (`thm:size-fMFD`,
  `main.tex:233-235`).
* `eq_top_of_isEFDCertificate_top` and `exists_no_literal_size_fMFD_bound`: boundary counterexample
  showing that `K_n` with `f = n - 1` requires all `n * (n - 1) / 2` edges while
  `min (f * n * log₂(n / f)) (n ^ 2) = O(n)` as `n → ∞`.
-/

public section

namespace Papers.arxiv_2411_11054

open scoped Graph

universe u

variable {V : Type u}

/-! ### Bridging `SimpleGraph` blocking sets to `Graph.ofSimpleGraph` -/

private theorem ofSimpleGraph_simple (G : SimpleGraph V) : (Graph.ofSimpleGraph G).Simple where
  not_isLoopAt e x hloop := by
    have hlink : (Graph.ofSimpleGraph G).IsLink e x x := hloop
    rw [Graph.ofSimpleGraph_isLink] at hlink
    have hmem : s(x, x) ∈ G.edgeSet := hlink.1 ▸ hlink.2
    have hadj : G.Adj x x := by simpa only [SimpleGraph.mem_edgeSet] using hmem
    exact G.loopless.irrefl x hadj
  eq_of_isLink e₁ e₂ x y h₁ h₂ := by
    rw [Graph.ofSimpleGraph_isLink] at h₁ h₂
    exact h₁.1.trans h₂.1.symm

private theorem ofSimpleGraph_hasBoundedFaultDegree {G : SimpleGraph V} {F : MixedFault V} {f : ℕ}
    (hF : hasBoundedFaultDegree G F f) :
    hasBoundedMultigraphFaultDegree (Graph.ofSimpleGraph G) ⟨F.verts, F.edges⟩ f := by
  rw [hasBoundedMultigraphFaultDegree_iff]
  rw [hasBoundedFaultDegree_iff] at hF
  intro v _ hvF
  let mapEdge : V → Sym2 V := fun u ↦ s(v, u)
  have hsub : multigraphDamagedEdges (Graph.ofSimpleGraph G) v ⟨F.verts, F.edges⟩ ⊆
      mapEdge '' damagedNeighbors G v F := by
    intro e he
    rw [mem_multigraphDamagedEdges_iff] at he
    obtain ⟨⟨u, huv⟩, hdmg⟩ := he
    rw [Graph.ofSimpleGraph_isLink] at huv
    have hmem : s(v, u) ∈ G.edgeSet := huv.1 ▸ huv.2
    have hadj : G.Adj v u := by simpa only [SimpleGraph.mem_edgeSet] using hmem
    have hfault : u ∈ F.verts ∨ s(u, v) ∈ F.edges := by
      by_contra hnot
      push Not at hnot
      have hlink : (Graph.ofSimpleGraph G).IsLink e v u := by
        rw [Graph.ofSimpleGraph_isLink]
        exact huv
      exact (not_multigraphDamagesEdge_of_isLink hlink).mpr
        ⟨hvF, hnot.1, by simpa [huv.1, Sym2.eq_swap] using hnot.2⟩ hdmg
    exact ⟨u, mem_damagedNeighbors_iff.mpr ⟨hadj, hfault⟩, huv.1.symm⟩
  calc
    (multigraphDamagedEdges (Graph.ofSimpleGraph G) v ⟨F.verts, F.edges⟩).encard
      ≤ (mapEdge '' damagedNeighbors G v F).encard := Set.encard_le_encard hsub
    _ ≤ (damagedNeighbors G v F).encard := Set.encard_image_le _ _
    _ ≤ f := hF v hvF

private theorem reachable_deleteFault_of_ofSimpleGraph {G : SimpleGraph V} {F : MixedFault V}
    {x y : V}
    (h : (deleteMultigraphFault (Graph.ofSimpleGraph G) ⟨F.verts, F.edges⟩).Reachable x y) :
    ∃ (hx : x ∉ F.verts) (hy : y ∉ F.verts), (deleteFault G F).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  obtain ⟨hxV, ⟨p⟩⟩ := Graph.reachable_def.mp h
  rw [vertexSet_deleteMultigraphFault, Graph.vertexSet_ofSimpleGraph] at hxV
  clear h
  induction p with
  | nil => exact ⟨hxV.2, hxV.2, SimpleGraph.Reachable.refl _⟩
  | @cons a b c e hab rest ih =>
    rw [deleteMultigraphFault_isLink, Graph.ofSimpleGraph_isLink] at hab
    have hmem : s(a, b) ∈ G.edgeSet := hab.1.1 ▸ hab.1.2
    have hadj : G.Adj a b := by simpa only [SimpleGraph.mem_edgeSet] using hmem
    have hnotE : s(a, b) ∉ F.edges := hab.1.1 ▸ hab.2.2.2
    have hstep : (deleteFault G F).Adj ⟨a, hab.2.1⟩ ⟨b, hab.2.2.1⟩ :=
      deleteFault_adj.mpr ⟨hadj, hnotE⟩
    obtain ⟨_, hc, hrest⟩ := ih ⟨Set.mem_univ b, hab.2.2.1⟩
    exact ⟨hab.2.1, hc, hstep.reachable.trans hrest⟩

private def ConnectivityBlockingSet.toMultigraph {G : SimpleGraph V}
    (B : ConnectivityBlockingSet G) :
    MultigraphBlockingSet (Graph.ofSimpleGraph G) where
  edges := B.edges
  edges_nodup := B.edges_nodup
  edges_eq := fun e ↦ B.edges_eq e
  fault := fun i ↦ ⟨(B.fault i).verts, (B.fault i).edges⟩
  not_damages := fun i ↦ by
    have hnot := not_damagesEdge_iff.mp (B.not_damages i)
    have hmemG : B.edges[i] ∈ G.edgeSet := hnot.1
    rw [not_multigraphDamagesEdge_iff]
    generalize heq : B.edges[i] = e at hnot hmemG ⊢
    induction e using Sym2.ind with
    | _ u v =>
      refine ⟨u, v, by rw [Graph.ofSimpleGraph_isLink]; exact ⟨rfl, hmemG⟩,
        hnot.2.2 u (Sym2.mem_mk_left u v), hnot.2.2 v (Sym2.mem_mk_right u v), hnot.2.1⟩
  disconnected := fun i u v hlink hreach ↦ by
    rw [Graph.ofSimpleGraph_isLink] at hlink
    have hpref_le : multigraphPrefix (Graph.ofSimpleGraph G) B.edges i.1 ≤
        Graph.ofSimpleGraph (prefixGraph B.edges i.1) := by
      refine ⟨by rw [vertexSet_multigraphPrefix, Graph.vertexSet_ofSimpleGraph,
        Graph.vertexSet_ofSimpleGraph], fun e x y hxy ↦ ?_⟩
      rw [multigraphPrefix_isLink, Graph.ofSimpleGraph_isLink] at hxy
      rw [Graph.ofSimpleGraph_isLink]
      have hmemG : s(x, y) ∈ G.edgeSet := hxy.2.1 ▸ hxy.2.2
      have hadjG : G.Adj x y := by simpa only [SimpleGraph.mem_edgeSet] using hmemG
      refine ⟨hxy.2.1, ?_⟩
      rw [hxy.2.1, SimpleGraph.mem_edgeSet, prefixGraph_adj]
      exact ⟨hxy.2.1 ▸ hxy.1, hadjG.ne⟩
    have hdel_le := deleteMultigraphFault_mono_graph hpref_le ⟨(B.fault i).verts, (B.fault i).edges⟩
    obtain ⟨hu, hv, hreachS⟩ :=
      reachable_deleteFault_of_ofSimpleGraph (graph_reachable_mono hdel_le hreach)
    exact B.disconnected i u v hlink.1 hu hv hreachS

/-! ### Lemma 2.7: Orientation and edge-count bounds from `f`-MFD blocking sets -/

/-- Core orientation bound of Lemma 2.7 (`main.tex:387-405`): any finite simple graph `G`
admitting an `f`-MFD blocking set (`f ≥ 1`) admits an orientation of `Graph.ofSimpleGraph G` with
outdegree at most `10 * f * log₂((|V| + 2 f) / f)` at every vertex. -/
theorem exists_orientation_outdegree_le_of_mfdBlockingSet [Fintype V] (G : SimpleGraph V)
    [Fintype E(Graph.ofSimpleGraph G)] {f : ℕ} (hf : 1 ≤ f)
    (B : ConnectivityBlockingSet G) (hB : B.IsMFD f) :
    ∃ o : Graph.Orientation (Graph.ofSimpleGraph G),
      ∀ v : V(Graph.ofSimpleGraph G),
        (o.outdegree v : ℝ) ≤
          10 * (f : ℝ) * Real.logb 2 (((Fintype.card V : ℝ) + 2 * f) / f) := by
  classical
  have _ : (Graph.ofSimpleGraph G).Simple := ofSimpleGraph_simple G
  have hBM_mfd : B.toMultigraph.IsMFD f := by
    rw [MultigraphBlockingSet.isMFD_iff]
    rw [ConnectivityBlockingSet.isMFD_iff] at hB
    intro i
    exact ofSimpleGraph_hasBoundedFaultDegree (hB i)
  have hVcard : Nat.card V(Graph.ofSimpleGraph G) = Fintype.card V := by
    rw [Graph.vertexSet_ofSimpleGraph, Nat.card_coe_set_eq, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  obtain ⟨o, ho⟩ :=
    exists_orientation_outdegree_le_simple (Graph.ofSimpleGraph G) hf B.toMultigraph hBM_mfd
  exact ⟨o, fun v ↦ hVcard ▸ ho v⟩

/-- Exact edge-count bound from an `f`-MFD blocking set (`main.tex:387-405`):
`|E(G)| ≤ 10 * f * n * log₂((n + 2 f) / f)` for all finite simple graphs and all `f ≥ 1`. -/
theorem card_edgeSet_le_of_mfdBlockingSet [Fintype V] {G : SimpleGraph V}
    {f : ℕ} (hf : 1 ≤ f) (B : ConnectivityBlockingSet G) (hB : B.IsMFD f) :
    (Nat.card G.edgeSet : ℝ) ≤
      10 * (f : ℝ) * (Fintype.card V : ℝ) *
        Real.logb 2 (((Fintype.card V : ℝ) + 2 * f) / f) := by
  classical
  let _ : Fintype V(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  obtain ⟨o, ho⟩ := exists_orientation_outdegree_le_of_mfdBlockingSet G hf B hB
  have hcardV : Fintype.card V(Graph.ofSimpleGraph G) = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, Graph.vertexSet_ofSimpleGraph, Nat.card_coe_set_eq,
      Set.ncard_univ, Nat.card_eq_fintype_card]
  have hcardE : Nat.card G.edgeSet = Fintype.card E(Graph.ofSimpleGraph G) := by
    rw [← Nat.card_eq_fintype_card, Graph.edgeSet_ofSimpleGraph]
  rw [hcardE, ← o.sum_outdegree, Nat.cast_sum]
  calc
    ∑ v : V(Graph.ofSimpleGraph G), (o.outdegree v : ℝ)
      ≤ ∑ _v : V(Graph.ofSimpleGraph G),
          (10 * (f : ℝ) * Real.logb 2 (((Fintype.card V : ℝ) + 2 * f) / f)) :=
        Finset.sum_le_sum fun v _ ↦ ho v
    _ = (Fintype.card V(Graph.ofSimpleGraph G) : ℝ) *
          (10 * (f : ℝ) * Real.logb 2 (((Fintype.card V : ℝ) + 2 * f) / f)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 10 * (f : ℝ) * (Fintype.card V : ℝ) *
          Real.logb 2 (((Fintype.card V : ℝ) + 2 * f) / f) := by
        rw [hcardV]
        ring

/-- Helper: `log₂((n + 2 f) / f) ≤ 2 * log₂(n / f)` whenever `2 * f ≤ n` and `1 ≤ f`. -/
private theorem logb_add_two_le_two_mul_logb {n f : ℕ} (hf : 1 ≤ f) (hn : 2 * f ≤ n) :
    Real.logb 2 (((n : ℝ) + 2 * f) / f) ≤ 2 * Real.logb 2 ((n : ℝ) / f) := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr (by omega)
  have h2f_le : 2 * (f : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio_ge2 : (2 : ℝ) ≤ (n : ℝ) / f := by
    rw [le_div_iff₀ hf_pos]
    linarith
  have hsq : ((n : ℝ) + 2 * f) / f ≤ ((n : ℝ) / f) ^ (2 : ℕ) := by
    have h1 : ((n : ℝ) + 2 * f) / f ≤ 2 * ((n : ℝ) / f) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hf_pos]
      linarith
    have h2 : 2 * ((n : ℝ) / f) ≤ ((n : ℝ) / f) * ((n : ℝ) / f) := by
      nlinarith
    simpa only [sq] using h1.trans h2
  calc
    Real.logb 2 (((n : ℝ) + 2 * f) / f)
      ≤ Real.logb 2 (((n : ℝ) / f) ^ (2 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hsq
    _ = (2 : ℕ) * Real.logb 2 ((n : ℝ) / f) := Real.logb_pow 2 _ 2
    _ = 2 * Real.logb 2 ((n : ℝ) / f) := by norm_cast

/-- Lemma 2.7 (`main.tex:381-383`): if a simple `n`-vertex graph `G` admits an `f`-MFD blocking set
with `1 ≤ f` and `2 * f ≤ n` (in particular `10 * f < n`), then `|E(G)| ≤ 20 * f * n * log₂(n / f)`.
-/
theorem card_edgeSet_le_of_mfdBlockingSet_of_two_mul_le [Fintype V] {G : SimpleGraph V}
    {f : ℕ} (hf : 1 ≤ f) (hn : 2 * f ≤ Fintype.card V)
    (B : ConnectivityBlockingSet G) (hB : B.IsMFD f) :
    (Nat.card G.edgeSet : ℝ) ≤
      20 * (f : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 ((Fintype.card V : ℝ) / f) := by
  have hbase := card_edgeSet_le_of_mfdBlockingSet hf B hB
  have hlog := logb_add_two_le_two_mul_logb hf hn
  have hfn : (0 : ℝ) ≤ 10 * (f : ℝ) * (Fintype.card V : ℝ) := by positivity
  calc
    (Nat.card G.edgeSet : ℝ)
      ≤ 10 * (f : ℝ) * (Fintype.card V : ℝ) *
          Real.logb 2 (((Fintype.card V : ℝ) + 2 * f) / f) := hbase
    _ ≤ 10 * (f : ℝ) * (Fintype.card V : ℝ) *
          (2 * Real.logb 2 ((Fintype.card V : ℝ) / f)) :=
        mul_le_mul_of_nonneg_left hlog hfn
    _ = 20 * (f : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 ((Fintype.card V : ℝ) / f) := by ring

/-- Second clause of Lemma 2.7 (`main.tex:382`): the certificate produced by Algorithm 1 has at most
`20 * f * n * log₂(n / f)` edges assuming `n > 10 * f` (and in fact whenever `2 * f ≤ n`). -/
theorem card_edgeSet_ftGreedyMFDCertificate_le [Fintype V] {G : SimpleGraph V} {f : ℕ}
    (hf : 1 ≤ f) (hn : 10 * f < Fintype.card V)
    {edges : List (Sym2 V)} (hnodup : edges.Nodup) (hedges : ∀ e, e ∈ edges ↔ e ∈ G.edgeSet) :
    (Nat.card (ftGreedyMFDCertificate G f edges).edgeSet : ℝ) ≤
      20 * (f : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 ((Fintype.card V : ℝ) / f) := by
  obtain ⟨B, hB, _⟩ := ftGreedyMFDCertificate_has_mfdBlockingSet (f := f) hnodup hedges
  exact card_edgeSet_le_of_mfdBlockingSet_of_two_mul_le hf (by omega) B hB

/-! ### Simple graph trivial `n^2` edge bound and Theorem 1.3 (`thm:size-fMFD`) -/

private theorem card_edgeSet_le_sq [Fintype V] (G : SimpleGraph V) :
    (Nat.card G.edgeSet : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hle : G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := by simpa only [SimpleGraph.mem_edgeSet] using he
        simpa only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] using huv.ne
    have htop := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
    have hchoose : (Fintype.card V).choose 2 ≤ Fintype.card V * Fintype.card V := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    exact (Finset.card_le_card hsub).trans (htop.le.trans hchoose)
  have hnc : Nat.card G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hnc, sq]
  exact_mod_cast hle

/-- Theorem 1.3 (`thm:size-fMFD`, `main.tex:233-235`, exact shifted-log universal form):
for all `1 ≤ f` and every finite simple graph `G` on `n` vertices, `G` admits an `f`-MFD
connectivity certificate `H` with at most `min (10 * f * n * log₂((n + 2 f) / f)) (n ^ 2)` edges.
-/
theorem exists_mfdCertificate_card_le_min_log_shift [Fintype V] (G : SimpleGraph V)
    {f : ℕ} (hf : 1 ≤ f) :
    ∃ H : SimpleGraph V,
      IsMFDCertificate G H f ∧
      (Nat.card H.edgeSet : ℝ) ≤
        min (10 * (f : ℝ) * (Fintype.card V : ℝ) *
              Real.logb 2 (((Fintype.card V : ℝ) + 2 * f) / f))
            ((Fintype.card V : ℝ) ^ 2) := by
  classical
  let edges : List (Sym2 V) := G.edgeFinset.toList
  have hnodup : edges.Nodup := Finset.nodup_toList _
  have hedges : ∀ e, e ∈ edges ↔ e ∈ G.edgeSet := by
    intro e
    simp [edges]
  let H := ftGreedyMFDCertificate G f edges
  have hcert : IsMFDCertificate G H f := isMFDCertificate_ftGreedyMFDCertificate hnodup hedges
  obtain ⟨B, hB, _⟩ := ftGreedyMFDCertificate_has_mfdBlockingSet (f := f) hnodup hedges
  refine ⟨H, hcert, le_min (card_edgeSet_le_of_mfdBlockingSet hf B hB) (card_edgeSet_le_sq H)⟩

/-- Theorem 1.3 (`thm:size-fMFD`, `main.tex:233-235`, universal `log₂(2 n / f)` repair for all
positive integers `n > f ≥ 1`): every simple `n`-vertex graph has an `f`-MFD connectivity
certificate with at most `20 * min (f * n * log₂(2 n / f)) (n ^ 2)` edges. -/
theorem exists_mfdCertificate_card_le_min_two_mul [Fintype V] (G : SimpleGraph V)
    {f : ℕ} (hf : 1 ≤ f) (hn : f < Fintype.card V) :
    ∃ H : SimpleGraph V,
      IsMFDCertificate G H f ∧
      (Nat.card H.edgeSet : ℝ) ≤
        20 * min ((f : ℝ) * (Fintype.card V : ℝ) *
                    Real.logb 2 (2 * (Fintype.card V : ℝ) / f))
                 ((Fintype.card V : ℝ) ^ 2) := by
  obtain ⟨H, hcert, hmin⟩ := exists_mfdCertificate_card_le_min_log_shift G hf
  refine ⟨H, hcert, ?_⟩
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr (by omega)
  have hfn_lt : (f : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hlog_le : Real.logb 2 (((Fintype.card V : ℝ) + 2 * f) / f) ≤
      2 * Real.logb 2 (2 * (Fintype.card V : ℝ) / f) := by
    have hsq : ((Fintype.card V : ℝ) + 2 * f) / f ≤
        (2 * (Fintype.card V : ℝ) / f) ^ (2 : ℕ) := by
      have hratio : (1 : ℝ) < (Fintype.card V : ℝ) / f := by
        rw [one_lt_div hf_pos]
        exact hfn_lt
      have h1 : ((Fintype.card V : ℝ) + 2 * f) / f = (Fintype.card V : ℝ) / f + 2 := by
        field_simp
      have h2 : (2 * (Fintype.card V : ℝ) / f) ^ (2 : ℕ) =
          4 * ((Fintype.card V : ℝ) / f) ^ (2 : ℕ) := by ring
      rw [h1, h2]
      nlinarith
    calc
      Real.logb 2 (((Fintype.card V : ℝ) + 2 * f) / f)
        ≤ Real.logb 2 ((2 * (Fintype.card V : ℝ) / f) ^ (2 : ℕ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hsq
      _ = (2 : ℕ) * Real.logb 2 (2 * (Fintype.card V : ℝ) / f) := Real.logb_pow 2 _ 2
      _ = 2 * Real.logb 2 (2 * (Fintype.card V : ℝ) / f) := by norm_cast
  have hle1 : (Nat.card H.edgeSet : ℝ) ≤
      20 * ((f : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 (2 * (Fintype.card V : ℝ) / f)) := by
    have h1 := le_trans hmin (min_le_left _ _)
    have hfn_nn : (0 : ℝ) ≤ 10 * (f : ℝ) * (Fintype.card V : ℝ) := by positivity
    calc
      (Nat.card H.edgeSet : ℝ)
        ≤ 10 * (f : ℝ) * (Fintype.card V : ℝ) *
            Real.logb 2 (((Fintype.card V : ℝ) + 2 * f) / f) := h1
      _ ≤ 10 * (f : ℝ) * (Fintype.card V : ℝ) *
            (2 * Real.logb 2 (2 * (Fintype.card V : ℝ) / f)) :=
          mul_le_mul_of_nonneg_left hlog_le hfn_nn
      _ = 20 * ((f : ℝ) * (Fintype.card V : ℝ) *
            Real.logb 2 (2 * (Fintype.card V : ℝ) / f)) := by ring
  have hle2 : (Nat.card H.edgeSet : ℝ) ≤ 20 * ((Fintype.card V : ℝ) ^ 2) := by
    have h2 := le_trans hmin (min_le_right _ _)
    have hsq_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by positivity
    linarith
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min hle1 hle2

/-- Theorem 1.3 (`thm:size-fMFD`, `main.tex:233-235`, literal `log₂(n / f)` form under `2 * f ≤ n`):
for all `1 ≤ f` and `2 * f ≤ n`, every simple `n`-vertex graph has an `f`-MFD connectivity
certificate with at most `20 * min (f * n * log₂(n / f)) (n ^ 2)` edges. -/
theorem exists_mfdCertificate_card_le_min_of_two_mul_le [Fintype V] (G : SimpleGraph V)
    {f : ℕ} (hf : 1 ≤ f) (hn : 2 * f ≤ Fintype.card V) :
    ∃ H : SimpleGraph V,
      IsMFDCertificate G H f ∧
      (Nat.card H.edgeSet : ℝ) ≤
        20 * min ((f : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 ((Fintype.card V : ℝ) / f))
                 ((Fintype.card V : ℝ) ^ 2) := by
  classical
  let edges : List (Sym2 V) := G.edgeFinset.toList
  have hnodup : edges.Nodup := Finset.nodup_toList _
  have hedges : ∀ e, e ∈ edges ↔ e ∈ G.edgeSet := fun e ↦ by simp [edges]
  let H := ftGreedyMFDCertificate G f edges
  have hcert : IsMFDCertificate G H f := isMFDCertificate_ftGreedyMFDCertificate hnodup hedges
  obtain ⟨B, hB, _⟩ := ftGreedyMFDCertificate_has_mfdBlockingSet (f := f) hnodup hedges
  have h1 : (Nat.card H.edgeSet : ℝ) ≤
      20 * ((f : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 ((Fintype.card V : ℝ) / f)) := by
    have h := card_edgeSet_le_of_mfdBlockingSet_of_two_mul_le hf hn B hB
    linarith
  have h2 : (Nat.card H.edgeSet : ℝ) ≤ 20 * ((Fintype.card V : ℝ) ^ 2) := by
    have h := card_edgeSet_le_sq H
    have hsq_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by positivity
    linarith
  refine ⟨H, hcert, ?_⟩
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min h1 h2

/-! ### Boundary counterexample for literal `min (f * n * log₂(n / f)) (n ^ 2)` on `f = n - 1` -/

/-- For `n ≥ 2` and `n - 2 ≤ f` (and `1 ≤ f`), the complete graph `K_n` admits no proper `f`-EFD
connectivity certificate: every `f`-EFD certificate of `⊤ : SimpleGraph (Fin n)` equals `⊤`. -/
theorem eq_top_of_isEFDCertificate_top {n f : ℕ} (hf : 1 ≤ f) (hnf : n - 2 ≤ f)
    {H : SimpleGraph (Fin n)} (hH : IsEFDCertificate (⊤ : SimpleGraph (Fin n)) H f) :
    H = ⊤ := by
  classical
  rw [isEFDCertificate_iff] at hH
  refine le_antisymm le_top ?_
  intro u v huv
  have hne : u ≠ v := huv
  let F : Set (Sym2 (Fin n)) := {e : Sym2 (Fin n) | ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ e = s(u, w)}
  have hFG : F ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet := by
    rintro e ⟨w, hwu, _, rfl⟩
    simpa only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] using hwu.symm
  have hFdeg : ∀ x : Fin n, {y : Fin n | s(x, y) ∈ F}.encard ≤ f := by
    intro x
    by_cases hxu : x = u
    · subst hxu
      have hsub : {y : Fin n | s(x, y) ∈ F} ⊆ ((Finset.univ.erase x).erase v : Set (Fin n)) := by
        rintro y ⟨w, hwx, hwv, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hwx, hwv]
        · exact False.elim (hwx rfl)
      have hcard_er : ((Finset.univ.erase x).erase v).card = n - 2 := by
        have hv_mem : v ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fin]
        omega
      calc
        {y : Fin n | s(x, y) ∈ F}.encard
          ≤ (((Finset.univ.erase x).erase v : Finset (Fin n)) : Set (Fin n)).encard :=
            Set.encard_le_encard hsub
        _ = (((Finset.univ.erase x).erase v).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
        _ = ((n - 2 : ℕ) : ℕ∞) := by rw [hcard_er]
        _ ≤ (f : ℕ∞) := Nat.cast_le.mpr hnf
    · have hsub : {y : Fin n | s(x, y) ∈ F} ⊆ {u} := by
        rintro y ⟨w, hwu, _, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨hx_eq, _⟩ | ⟨_, hy_eq⟩
        · exact False.elim (hxu hx_eq)
        · exact Set.mem_singleton_iff.mpr hy_eq
      calc
        {y : Fin n | s(x, y) ∈ F}.encard
          ≤ ({u} : Set (Fin n)).encard := Set.encard_le_encard hsub
        _ = 1 := Set.encard_singleton u
        _ ≤ (f : ℕ∞) := Nat.cast_le.mpr hf
  have hreachG : ((⊤ : SimpleGraph (Fin n)).deleteEdges F).Reachable u v := by
    have hadj : ((⊤ : SimpleGraph (Fin n)).deleteEdges F).Adj u v := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hne, ?_⟩
      rintro ⟨w, hwu, hwv, hEq⟩
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact hwv rfl
      · exact hwu rfl
    exact hadj.reachable
  have hreachH : (H.deleteEdges F).Reachable u v := (hH.2 F hFG hFdeg u v).mpr hreachG
  by_contra hnotH
  obtain ⟨p⟩ := hreachH
  cases p with
  | nil => exact hne rfl
  | @cons _ w _ huw _ =>
    rw [SimpleGraph.deleteEdges_adj] at huw
    have hwu : w ≠ u := huw.1.ne.symm
    by_cases hwv : w = v
    · subst hwv
      exact hnotH huw.1
    · exact huw.2 ⟨w, hwu, hwv, rfl⟩

/-- Counterexample (`## Formalization Notes`): the literal expression
`min (f * n * log₂(n / f)) (n ^ 2)` in Theorem 1.3 (`thm:size-fMFD`, `main.tex:233-235`) cannot
upper-bound the minimum `f`-MFD certificate size over all positive integers `n > f ≥ 1`, even with
arbitrary multiplicative constant `C`, additive constant `D`, and threshold `N`: at `f = n - 1`,
`K_n` requires all `n * (n - 1) / 2` edges while `min (f * n * log₂(n / f)) (n ^ 2) ≤ n / log 2`. -/
theorem exists_no_literal_size_fMFD_bound (C D : ℝ) (N : ℕ) :
    ∃ (n f : ℕ), N ≤ n ∧ 1 ≤ f ∧ f < n ∧
      ∃ G : SimpleGraph (Fin n),
        ∀ H : SimpleGraph (Fin n), IsMFDCertificate G H f →
          C * min ((f : ℝ) * (n : ℝ) * Real.logb 2 ((n : ℝ) / f)) ((n : ℝ) ^ 2) + D <
            (Nat.card H.edgeSet : ℝ) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℕ := max N (Nat.ceil (2 * max C 0 / Real.log 2 + 2 * max D 0) + 3)
  let n : ℕ := max 3 K
  let f : ℕ := n - 1
  have hn3 : 3 ≤ n := le_max_left 3 K
  have hnK : K ≤ n := le_max_right 3 K
  have hnN : N ≤ n := (le_max_left N _).trans hnK
  have hnCeil : Nat.ceil (2 * max C 0 / Real.log 2 + 2 * max D 0) + 3 ≤ n :=
    (le_max_right N _).trans hnK
  have hf1 : 1 ≤ f := by omega
  have hfn : f < n := by omega
  refine ⟨n, f, hnN, hf1, hfn, (⊤ : SimpleGraph (Fin n)), fun H hH ↦ ?_⟩
  have hHtop : H = ⊤ := eq_top_of_isEFDCertificate_top hf1 (by omega) hH.isEFDCertificate
  subst hHtop
  have hcardH : Nat.card (⊤ : SimpleGraph (Fin n)).edgeSet = n * (n - 1) / 2 := by
    rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
  have hcardHR : (Nat.card (⊤ : SimpleGraph (Fin n)).edgeSet : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [hcardH]
    have heven : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven
    have hmulR : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
      have hcast : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast hmul
      rw [hcast, Nat.cast_mul, hsub]
    linarith
  have hfR : (f : ℝ) = (n : ℝ) - 1 := by
    simpa [f] using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
  have hf_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ n := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  -- Bound `f * n * log₂(n / f) ≤ n / log 2`.
  have hlog_ub : (f : ℝ) * (n : ℝ) * Real.logb 2 ((n : ℝ) / f) ≤ (n : ℝ) / Real.log 2 := by
    rw [hfR, Real.logb]
    have hln : Real.log ((n : ℝ) / ((n : ℝ) - 1)) ≤ 1 / ((n : ℝ) - 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hn_pos hf_pos)
      have hsub : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by
        field_simp
        ring
      rwa [hsub] at h
    have hmul_ln : ((n : ℝ) - 1) * (n : ℝ) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) ≤ (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hln (mul_nonneg (le_of_lt hf_pos) (le_of_lt hn_pos))
      have hsimp : ((n : ℝ) - 1) * (n : ℝ) * (1 / ((n : ℝ) - 1)) = (n : ℝ) := by
        field_simp
      rwa [hsimp] at h1
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hlog2_pos).mpr hmul_ln
  have hmin_nonneg :
      0 ≤ min ((f : ℝ) * (n : ℝ) * Real.logb 2 ((n : ℝ) / f)) ((n : ℝ) ^ 2) := by
    refine le_min ?_ (by positivity)
    have hratio : (1 : ℝ) ≤ (n : ℝ) / f := by
      rw [one_le_div (by rw [hfR]; exact hf_pos)]
      have : (f : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt hfn
      exact this
    have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / f) := Real.logb_nonneg (by norm_num) hratio
    positivity
  have hmin_ub :
      min ((f : ℝ) * (n : ℝ) * Real.logb 2 ((n : ℝ) / f)) ((n : ℝ) ^ 2) ≤ (n : ℝ) / Real.log 2 :=
    (min_le_left _ _).trans hlog_ub
  have hC_bound : C * min ((f : ℝ) * (n : ℝ) * Real.logb 2 ((n : ℝ) / f)) ((n : ℝ) ^ 2) + D ≤
      max C 0 * ((n : ℝ) / Real.log 2) + max D 0 := by
    have hC1 : C * min ((f : ℝ) * (n : ℝ) * Real.logb 2 ((n : ℝ) / f)) ((n : ℝ) ^ 2) ≤
        max C 0 * ((n : ℝ) / Real.log 2) :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hmin_nonneg).trans
        (mul_le_mul_of_nonneg_left hmin_ub (le_max_right C 0))
    linarith [le_max_left D 0]
  have hceil : 2 * max C 0 / Real.log 2 + 2 * max D 0 ≤
      (Nat.ceil (2 * max C 0 / Real.log 2 + 2 * max D 0) : ℝ) := Nat.le_ceil _
  have hn_large : 2 * max C 0 / Real.log 2 + 2 * max D 0 < (n : ℝ) - 1 := by
    have hR : ((Nat.ceil (2 * max C 0 / Real.log 2 + 2 * max D 0) + 3 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hnCeil
    push_cast at hR
    linarith
  have hD_le : max D 0 ≤ (n : ℝ) * max D 0 := by
    nlinarith [le_max_right D 0]
  have hstrict : max C 0 * ((n : ℝ) / Real.log 2) + max D 0 < (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h2 : (n : ℝ) * (2 * max C 0 / Real.log 2 + 2 * max D 0) < (n : ℝ) * ((n : ℝ) - 1) :=
      mul_lt_mul_of_pos_left hn_large hn_pos
    have hlin : (n : ℝ) * (2 * max C 0 / Real.log 2 + 2 * max D 0) =
        2 * (max C 0 * ((n : ℝ) / Real.log 2) + (n : ℝ) * max D 0) := by ring
    linarith
  rw [hcardHR]
  exact lt_of_le_of_lt hC_bound hstrict

end Papers.arxiv_2411_11054
