module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alkida Balliu, Janne H. Korhonen, Fabian
   Kuhn, Henrik Lievonen, Dennis Olivetti, Shreyas Pai, Ami Paz, Joel Rybicki, Stefan Schmid,
   Jan Studený, Jukka Suomela, Jara Uitto, "Sinkless Orientation Made Simple", arXiv:2108.02655,
   https://arxiv.org/abs/2108.02655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2108_02655.Defs
public import Papers.arxiv_2108_02655.HighDegree
public import Papers.arxiv_2108_02655.SlocalComposition

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Low-Diameter Clustering and Low-Degree Cluster Structure (Section 3.2, Lemma 4)

This module formalizes the clustering phase and Lemma 4 (`main.tex:299-339`) of Alkida Balliu
et al., *Sinkless Orientation Made Simple* (`arXiv:2108.02655`).

## Formalization notes

1. **Two-step clustering in `G^{2T}`**: In `main.tex:301-311`, the clustering sketch uses a single
   pass over `G^{2T+1}`, which can assign a node `d` to an earlier center before a closer later
   center enters `I` (and leaves maximum distance `2T + 1` rather than `2T`). Splitting Step 1 into
   two `2T`-local `SLOCAL` phases on `G^{2T}` — Step 1a (`misStep`) computing a complete MIS `I` of
   `G^{2T}`, followed by Step 1b (`clusterStep`) assigning each node to the nearest center in `I`
   breaking ties by smallest vertex ID — preserves `O(T) = O(log log n)` locality via Lemma 5 and
   simultaneously guarantees `B_G(c, T) ⊆ C_c`, `∀ u ∈ C_c, d_G(c, u) ≤ 2T`, and geodesic
   connectedness of every induced cluster `G[C_c]`.
2. **Lemma 4 on isolated vertices**: `main.tex:328-330` states that a low-degree cluster contains a
   cycle or a node of degree `1` or `2` (whereas the roadmap `main.tex:263` writes "degree at most
   two"). On graphs with isolated vertices (`degree = 0`), a singleton cluster has no cycle and no
   node of degree `1` or `2` (`isolated_low_degree_cluster_witness`). We prove the sharp form
   (`G.degree w ≤ 2`, `low_degree_cluster_cycle_or_degree_le_two`) needed for Theorem 2 on general
   graphs, together with the `1 ∨ 2` corollary under `∀ w ∈ C, 1 ≤ G.degree w`.

## Main definitions

- `Papers.arxiv_2108_02655.clusterParam`: the clustering radius parameter
  `T(n) = ⌈log₂ (⌊log₂ n⌋ + 1)⌉`.
- `Papers.arxiv_2108_02655.IsValidClustering`: specification of a radius-`2T` clustering with
  radius-`T` ball containment and geodesic closure.
- `Papers.arxiv_2108_02655.misStep`, `clusterStep`, `clusteringAlgorithm`: `SLOCAL` algorithms
  computing a valid clustering with locality `6 * clusterParam n`.
- `Papers.arxiv_2108_02655.interClusterEdgeCount`: number of edges leaving a vertex cluster `C`.

## Main results

- `Papers.arxiv_2108_02655.clusteringAlgorithm_valid`: `clusteringAlgorithm` produces a valid
  clustering under every adversarial processing order.
- `Papers.arxiv_2108_02655.low_degree_cluster_cycle_or_degree_le_two`: **Lemma 4**
  (`main.tex:328-330`, sharp form for general graphs).
- `Papers.arxiv_2108_02655.low_degree_cluster_cycle_or_degree_one_or_two`: Lemma 4 corollary
  assuming minimum degree at least `1` inside the cluster.
- `Papers.arxiv_2108_02655.isolated_low_degree_cluster_witness`: isolated-vertex witness showing
  why `degree ≤ 2` (rather than `1` or `2`) is necessary on general graphs.
-/

public section

namespace Papers.arxiv_2108_02655

open SimpleGraph

/-! ### Clustering parameter `T = ⌈log₂ (⌊log₂ n⌋ + 1)⌉` -/

/-- The clustering parameter `T(n) = ⌈log₂ (⌊log₂ n⌋ + 1)⌉` (`main.tex:268, 299`). -/
@[expose] def clusterParam (n : ℕ) : ℕ :=
  Nat.clog 2 (degreeBound n)

theorem degreeBound_le_two_pow_clusterParam (n : ℕ) :
    degreeBound n ≤ 2 ^ clusterParam n :=
  Nat.le_pow_clog (by omega) (degreeBound n)

theorem clusterParam_ge_two {n : ℕ} (hn : 4 ≤ n) : 2 ≤ clusterParam n := by
  have hlog : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) hn
  have hdb : 2 ^ 1 < degreeBound n := by rw [degreeBound_eq]; omega
  have hlt : 1 < clusterParam n := by
    by_contra hle
    push Not at hle
    have hpow := degreeBound_le_two_pow_clusterParam n
    have : 2 ^ clusterParam n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle
    omega
  omega

theorem clusterParam_ge_three {n : ℕ} (hn : 16 ≤ n) : 3 ≤ clusterParam n := by
  have hlog : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) hn
  have hdb : 5 ≤ degreeBound n := by rw [degreeBound_eq]; omega
  by_contra hlt
  push Not at hlt
  have hpow := degreeBound_le_two_pow_clusterParam n
  have : 2 ^ clusterParam n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem two_pow_clusterParam_sub_one_le_nat_log {n : ℕ} (hn : 16 ≤ n) :
    2 ^ (clusterParam n - 1) ≤ Nat.log 2 n := by
  have h3 : 3 ≤ clusterParam n := clusterParam_ge_three hn
  have hlt : 2 ^ (clusterParam n - 1) < degreeBound n := by
    have h1 : clusterParam n - 1 < Nat.clog 2 (degreeBound n) := by
      dsimp only [clusterParam] at h3 ⊢
      omega
    exact (Nat.lt_clog_iff_pow_lt (by omega)).1 h1
  rw [degreeBound_eq] at hlt
  omega

/-! ### Clustering specification -/

/-- A maximal independent set `I` of `G^{2T}` (`main.tex:301`). -/
structure IsPowerMIS {V : Type*} (G : SimpleGraph V) (T : ℕ) (inI : V → Bool) : Prop where
  /-- Distinct nodes in `I` are at distance strictly greater than `2T`. -/
  indep : ∀ u v : V, inI u = true → inI v = true → u ≠ v → ((2 * T : ℕ) : ℕ∞) < G.edist u v
  /-- Every node is within distance `2T` of some node in `I`. -/
  maximal : ∀ u : V, ∃ c : V, inI c = true ∧ G.edist c u ≤ (2 * T : ℕ)

/-- Specification of a valid clustering `center : V → ℕ` (mapping each vertex to its cluster
center's vertex ID) with parameter `T`. -/
structure IsValidClustering {V : Type*} (G : SimpleGraph V) (id : V → ℕ) (T : ℕ)
    (center : V → ℕ) : Prop where
  /-- Every vertex belongs to a cluster centered at some `c` within distance `2T`. -/
  exists_center : ∀ u : V, ∃ c : V, center u = id c ∧ center c = id c ∧ G.edist c u ≤ (2 * T : ℕ)
  /-- Every node within distance `T` of a cluster center `c` belongs to `C_c`. -/
  ball_subset : ∀ c u : V, center c = id c → G.edist c u ≤ T → center u = id c
  /-- Every vertex lying on a shortest path from `c` to `u ∈ C_c` also lies in `C_c`. -/
  geodesic_closed : ∀ c u w : V, center u = id c →
    G.edist c w + G.edist w u = G.edist c u → center w = id c

theorem IsValidClustering.edist_le_four_mul {V : Type*} {G : SimpleGraph V} {id : V → ℕ}
    (hid : Function.Injective id) {T : ℕ} {center : V → ℕ}
    (hC : IsValidClustering G id T center) {u w : V} (h : center u = center w) :
    G.edist u w ≤ (4 * T : ℕ) := by
  obtain ⟨c₁, hcu, _, hdu⟩ := hC.exists_center u
  obtain ⟨c₂, hcw, _, hdw⟩ := hC.exists_center w
  have hc : c₁ = c₂ := hid (hcu.symm.trans (h.trans hcw))
  subst hc
  calc G.edist u w
      ≤ G.edist u c₁ + G.edist c₁ w := G.edist_triangle
    _ ≤ ((2 * T : ℕ) : ℕ∞) + ((2 * T : ℕ) : ℕ∞) := by
        rw [SimpleGraph.edist_comm (u := u) (v := c₁)]
        exact add_le_add hdu hdw
    _ = ((4 * T : ℕ) : ℕ∞) := by norm_cast; omega

private lemma walk_lift_to_induce {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S) (hall : ∀ z ∈ p.support, z ∈ S) :
    ∃ p' : (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩,
      p'.length = p.length ∧ p'.support.map Subtype.val = p.support := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl, rfl⟩
  | @cons x y b hxy q ih =>
    have hy : y ∈ S := hall y (by simp [Walk.support_cons])
    have hq_all : ∀ z ∈ q.support, z ∈ S := fun z hz => hall z (by simp [Walk.support_cons, hz])
    obtain ⟨q', hlen, hsupp⟩ := ih hy hb hq_all
    exact ⟨Walk.cons (show (G.induce S).Adj ⟨x, ha⟩ ⟨y, hy⟩ from hxy) q',
      by simp [hlen], by simp [Walk.support_cons, hsupp]⟩

/-- Every cluster `C_c` in a valid clustering induces a connected subgraph of `G`. -/
theorem IsValidClustering.cluster_connected {V : Type*} {G : SimpleGraph V} {id : V → ℕ}
    (hid : Function.Injective id) {T : ℕ} {center : V → ℕ}
    (hC : IsValidClustering G id T center) {c : V} (hc : center c = id c) :
    (G.induce {w : V | center w = id c}).Connected := by
  classical
  let S : Set V := {w : V | center w = id c}
  have hne : Nonempty S := ⟨⟨c, hc⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
  have hreach_c : ∀ (u : V) (hu : center u = id c),
      (G.induce S).Reachable ⟨c, hc⟩ ⟨u, hu⟩ := by
    intro u hu
    obtain ⟨c', hcu, _, hdu⟩ := hC.exists_center u
    have hcc' : c = c' := hid (hu.symm.trans hcu)
    subst hcc'
    have hfin : G.edist c u ≠ ⊤ := (hdu.trans_lt (ENat.natCast_lt_top (2 * T))).ne
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hfin
    have hall : ∀ z ∈ p.support, z ∈ S := by
      intro z hz
      have hsplit := p.take_spec hz
      have hlen_sum : (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
        rw [← Walk.length_append, hsplit]
      have hle : G.edist c z + G.edist z u ≤ G.edist c u := by
        calc G.edist c z + G.edist z u
            ≤ ((p.takeUntil z hz).length : ℕ∞) + ((p.dropUntil z hz).length : ℕ∞) :=
              add_le_add (G.edist_le _) (G.edist_le _)
          _ = (((p.takeUntil z hz).length + (p.dropUntil z hz).length : ℕ) : ℕ∞) := by norm_cast
          _ = (p.length : ℕ∞) := by rw [hlen_sum]
          _ = G.edist c u := hp
      exact hC.geodesic_closed c u z hu (le_antisymm hle G.edist_triangle)
    obtain ⟨p', _, _⟩ := walk_lift_to_induce p hc hu hall
    exact ⟨p'⟩
  exact (hreach_c x hx).symm.trans (hreach_c y hy)

/-! ### Step 1a: MIS of `G^{2T}` in `SLOCAL` -/

/-- Step 1a (`SLOCAL` locality `2T`): greedy maximal independent set in `G^{2T}`. -/
noncomputable def misStep : SlocalAlgorithm Unit Bool Bool where
  locality n := 2 * clusterParam n
  step view := by
    classical
    exact decide (¬ ∃ wId ∈ view.ballIds, view.nodeState wId = some true)
  output b := b

theorem misStep_locality (n : ℕ) : misStep.locality n = 2 * clusterParam n := by
  simp [misStep]

theorem misStep_valid {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (hid : Function.Injective id) (π : Fin (Fintype.card V) ≃ V) :
    IsPowerMIS G (clusterParam (Fintype.card V)) (misStep.run G id (fun _ => ()) π) := by
  classical
  set T := clusterParam (Fintype.card V)
  have hrun_eq : ∀ v : V, misStep.run G id (fun _ => ()) π v =
      misStep.finalState G id (fun _ => ()) π v := fun v => by
    rw [misStep.run_eq]; rfl
  have hstep_val : ∀ view : SlocalView Unit Bool,
      misStep.step view = decide (¬ ∃ wId ∈ view.ballIds, view.nodeState wId = some true) :=
    fun _ => rfl
  have hstep_iff : ∀ v : V,
      misStep.finalState G id (fun _ => ()) π v = true ↔
        ∀ w : V, G.edist v w ≤ (2 * T : ℕ) → (π.symm w).val < (π.symm v).val →
          misStep.finalState G id (fun _ => ()) π w ≠ true := by
    intro v
    rw [misStep.finalState_eq, hstep_val, misStep_locality]
    simp only [decide_eq_true_eq, not_exists, not_and]
    constructor
    · intro h w hdw hlt htrue
      have hw_ball : id w ∈ (mkSlocalView G id (fun _ => ())
          (misStep.memAt G id (fun _ => ()) π (π.symm v).val) (2 * T) v).ballIds := by
        rw [mkSlocalView_ballIds]
        exact Finset.mem_image_of_mem id (mem_ballFinset.2 hdw)
      have hw_st : (mkSlocalView G id (fun _ => ())
          (misStep.memAt G id (fun _ => ()) π (π.symm v).val) (2 * T) v).nodeState (id w) =
          some true := by
        rw [mkSlocalView_nodeState_id hid _ _ (2 * T) hdw,
          misStep.memAt_eq_some_finalState G id _ π hlt, htrue]
      exact h (id w) hw_ball hw_st
    · intro h wId hw_ball hw_st
      rw [mkSlocalView_ballIds, Finset.mem_image] at hw_ball
      obtain ⟨w, hw_b, rfl⟩ := hw_ball
      have hdw : G.edist v w ≤ (2 * T : ℕ) := mem_ballFinset.1 hw_b
      rw [mkSlocalView_nodeState_id hid _ _ (2 * T) hdw] at hw_st
      by_cases hlt : (π.symm w).val < (π.symm v).val
      · rw [misStep.memAt_eq_some_finalState G id _ π hlt] at hw_st
        exact h w hdw hlt (Option.some.inj hw_st)
      · rw [misStep.memAt_eq_none_of_le G id _ π (by omega : (π.symm v).val ≤ (π.symm w).val)]
          at hw_st
        cases hw_st
  refine ⟨?_, ?_⟩
  · intro u v hu hv hne
    rw [hrun_eq] at hu hv
    by_contra hle
    push Not at hle
    have hidx_ne : (π.symm u).val ≠ (π.symm v).val := fun h =>
      hne (π.symm.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · exact (hstep_iff v).1 hv u (by rwa [SimpleGraph.edist_comm]) hlt hu
    · exact (hstep_iff u).1 hu v hle hgt hv
  · intro u
    by_cases hu : misStep.finalState G id (fun _ => ()) π u = true
    · exact ⟨u, by rw [hrun_eq]; exact hu, by simp⟩
    · have hnot : ¬ ∀ w : V, G.edist u w ≤ (2 * T : ℕ) → (π.symm w).val < (π.symm u).val →
          misStep.finalState G id (fun _ => ()) π w ≠ true :=
        fun h => hu ((hstep_iff u).2 h)
      push Not at hnot
      obtain ⟨w, hdw, _, hw_true⟩ := hnot
      exact ⟨w, by rw [hrun_eq]; exact hw_true, by rwa [SimpleGraph.edist_comm]⟩

/-! ### Step 1b: Nearest-center cluster assignment in `SLOCAL` -/

/-- Step 1b (`SLOCAL` locality `2T`, pure `LOCAL`): assign each node `u` to the center `c ∈ I` in
`B_G(u, 2T)` minimizing `(d_G(u, c), id c)` lexicographically. -/
noncomputable def clusterStep : SlocalAlgorithm (Unit × Bool) ℕ ℕ where
  locality n := 2 * clusterParam n
  step view := by
    classical
    let centers := view.ballIds.filter fun cId => view.nodeInput cId = some ((), true)
    exact if h : centers.Nonempty then
      let minDist := centers.inf' h fun cId => view.toGraph.edist view.centerId cId
      let closest := centers.filter fun cId => view.toGraph.edist view.centerId cId = minDist
      if hc : closest.Nonempty then closest.min' hc else view.centerId
    else view.centerId
  output cId := cId

theorem clusterStep_locality (n : ℕ) : clusterStep.locality n = 2 * clusterParam n := by
  simp [clusterStep]

theorem clusterStep_valid {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (hid : Function.Injective id) {inI : V → Bool}
    (hI : IsPowerMIS G (clusterParam (Fintype.card V)) inI)
    (π : Fin (Fintype.card V) ≃ V) :
    IsValidClustering G id (clusterParam (Fintype.card V))
      (clusterStep.run G id (fun v => ((), inI v)) π) := by
  classical
  set T := clusterParam (Fintype.card V)
  set inp : V → Unit × Bool := fun v => ((), inI v)
  set center := clusterStep.run G id inp π
  have hchar : ∀ u : V, ∃ c : V,
      center u = id c ∧ inI c = true ∧ G.edist c u ≤ (2 * T : ℕ) ∧
      (∀ c' : V, inI c' = true → G.edist c u ≤ G.edist c' u) ∧
      (∀ c' : V, inI c' = true → G.edist c' u = G.edist c u → id c ≤ id c') := by
    intro u
    set view := mkSlocalView G id inp (clusterStep.memAt G id inp π (π.symm u).val) (2 * T) u
    have hcenter_u : center u = clusterStep.step view := by
      simp only [center, clusterStep.run_eq, clusterStep.finalState_eq, clusterStep_locality,
        T, view]
      rfl
    let centers := view.ballIds.filter fun cId => view.nodeInput cId = some ((), true)
    have hmem_centers : ∀ k : ℕ, k ∈ centers ↔ ∃ c : V, id c = k ∧ inI c = true ∧
        G.edist c u ≤ (2 * T : ℕ) := by
      intro k
      simp only [centers, Finset.mem_filter, view, mkSlocalView_ballIds, Finset.mem_image,
        mem_ballFinset]
      constructor
      · rintro ⟨⟨c, hdc, rfl⟩, hinp⟩
        rw [mkSlocalView_nodeInput_id hid inp _ (2 * T) hdc] at hinp
        simp only [inp, Option.some.injEq, Prod.mk.injEq, true_and] at hinp
        exact ⟨c, rfl, hinp, by rwa [SimpleGraph.edist_comm]⟩
      · rintro ⟨c, rfl, hinc, hdc⟩
        have hdu : G.edist u c ≤ (2 * T : ℕ) := by rwa [SimpleGraph.edist_comm]
        refine ⟨⟨c, hdu, rfl⟩, ?_⟩
        rw [mkSlocalView_nodeInput_id hid inp _ (2 * T) hdu]
        simp [inp, hinc]
    obtain ⟨c0, hc0_I, hc0_d⟩ := hI.maximal u
    have hne : centers.Nonempty := ⟨id c0, (hmem_centers (id c0)).2 ⟨c0, rfl, hc0_I, hc0_d⟩⟩
    let minDist := centers.inf' hne fun cId => view.toGraph.edist view.centerId cId
    let closest := centers.filter fun cId => view.toGraph.edist view.centerId cId = minDist
    have hedist_eq : ∀ c : V, G.edist c u ≤ (2 * T : ℕ) →
        view.toGraph.edist view.centerId (id c) = G.edist c u := by
      intro c hdc
      rw [mkSlocalView_centerId]
      have hdu : G.edist u c ≤ (2 * T : ℕ) := by rwa [SimpleGraph.edist_comm]
      have h0 : G.edist u u ≤ (0 : ℕ) := by simp
      rw [mkSlocalView_toGraph_edist_eq hid inp _ (r₁ := 0) (r₂ := 2 * T) (by omega) h0 hdu,
        SimpleGraph.edist_comm]
    obtain ⟨cId_min, hcId_mem, hmin_att⟩ :=
      Finset.exists_mem_eq_inf' hne fun cId => view.toGraph.edist view.centerId cId
    have hclosest_ne : closest.Nonempty :=
      ⟨cId_min, Finset.mem_filter.2 ⟨hcId_mem, hmin_att.symm⟩⟩
    have hstep_val : clusterStep.step view = closest.min' hclosest_ne := by
      simp only [clusterStep, hne, ↓reduceDIte, hclosest_ne, centers, minDist, closest]
    set bestId := closest.min' hclosest_ne
    have hbest_mem : bestId ∈ closest := Finset.min'_mem closest hclosest_ne
    obtain ⟨hbest_c, hbest_d⟩ := Finset.mem_filter.1 hbest_mem
    obtain ⟨c, hc_id, hc_I, hc_dist⟩ := (hmem_centers bestId).1 hbest_c
    have hmin_eq : minDist = G.edist c u := by
      rw [← hbest_d, ← hc_id, hedist_eq c hc_dist]
    refine ⟨c, by rw [hcenter_u, hstep_val, hc_id], hc_I, hc_dist, ?_, ?_⟩
    · intro c' hc'
      by_cases hle : G.edist c' u ≤ (2 * T : ℕ)
      · have hc'_mem : id c' ∈ centers := (hmem_centers (id c')).2 ⟨c', rfl, hc', hle⟩
        have hinf := Finset.inf'_le (f := fun cId => view.toGraph.edist view.centerId cId) hc'_mem
        rw [hedist_eq c' hle] at hinf
        exact hmin_eq ▸ hinf
      · push Not at hle
        exact hc_dist.trans hle.le
    · intro c' hc' hdeq
      have hc'_le : G.edist c' u ≤ (2 * T : ℕ) := hdeq ▸ hc_dist
      have hc'_mem : id c' ∈ closest := by
        refine Finset.mem_filter.2 ⟨(hmem_centers (id c')).2 ⟨c', rfl, hc', hc'_le⟩, ?_⟩
        rw [hedist_eq c' hc'_le, hdeq, hmin_eq]
      rw [hc_id]
      exact Finset.min'_le closest (id c') hc'_mem
  have hcenter_of_inI : ∀ c : V, inI c = true → center c = id c := by
    intro c hc
    obtain ⟨c', hc'_eq, hc'_I, _, hmin, _⟩ := hchar c
    have hle : G.edist c' c ≤ 0 := (hmin c hc).trans (by simp)
    have heq : c' = c := SimpleGraph.edist_eq_zero_iff.1 (nonpos_iff_eq_zero.1 hle)
    rw [hc'_eq, heq]
  have hinI_of_center : ∀ c : V, center c = id c → inI c = true := by
    intro c hc
    obtain ⟨c', hc'_eq, hc'_I, _, _, _⟩ := hchar c
    have heq : c' = c := hid (hc'_eq.symm.trans hc)
    rwa [← heq]
  refine ⟨?_, ?_, ?_⟩
  · intro u
    obtain ⟨c, hcu, hcI, hdu, _, _⟩ := hchar u
    exact ⟨c, hcu, hcenter_of_inI c hcI, hdu⟩
  · intro c u hc hdu
    have hcI : inI c = true := hinI_of_center c hc
    obtain ⟨c', hcu', hc'I, _, hmin, _⟩ := hchar u
    have hc'u : G.edist c' u ≤ T := (hmin c hcI).trans hdu
    by_cases heq : c' = c
    · rwa [heq] at hcu'
    · exfalso
      have hgt := hI.indep c' c hc'I hcI heq
      have htri : G.edist c' c ≤ (2 * T : ℕ) := by
        calc G.edist c' c
            ≤ G.edist c' u + G.edist u c := G.edist_triangle
          _ ≤ (T : ℕ∞) + (T : ℕ∞) := by
              rw [SimpleGraph.edist_comm (u := u) (v := c)]
              exact add_le_add hc'u hdu
          _ = ((2 * T : ℕ) : ℕ∞) := by norm_cast; omega
      exact not_lt.2 htri hgt
  · intro c u w hcu hgeo
    obtain ⟨c₁, hcu₁, hc₁I, hdu₁, hmin_u, htie_u⟩ := hchar u
    have hcc₁ : c = c₁ := hid (hcu.symm.trans hcu₁)
    subst hcc₁
    obtain ⟨c₂, hcw₂, hc₂I, _, hmin_w, htie_w⟩ := hchar w
    have hdw_le : G.edist c₂ w ≤ G.edist c w := hmin_w c hc₁I
    have htri : G.edist c₂ u ≤ G.edist c u := by
      calc G.edist c₂ u
          ≤ G.edist c₂ w + G.edist w u := G.edist_triangle
        _ ≤ G.edist c w + G.edist w u := add_le_add hdw_le le_rfl
        _ = G.edist c u := hgeo
    have hcu_le : G.edist c u ≤ G.edist c₂ u := hmin_u c₂ hc₂I
    have hcu_eq : G.edist c₂ u = G.edist c u := le_antisymm htri hcu_le
    have hcw_fin : G.edist c w ≠ ⊤ := by
      intro htop
      rw [htop, top_add] at hgeo
      have hle_fin : G.edist c u < ⊤ := hdu₁.trans_lt (ENat.natCast_lt_top (2 * T))
      exact hle_fin.ne hgeo.symm
    have hwu_fin : G.edist w u ≠ ⊤ := by
      intro htop
      rw [htop, add_top] at hgeo
      have hle_fin : G.edist c u < ⊤ := hdu₁.trans_lt (ENat.natCast_lt_top (2 * T))
      exact hle_fin.ne hgeo.symm
    have hdw_eq : G.edist c₂ w = G.edist c w := by
      apply le_antisymm hdw_le
      by_contra hlt
      push Not at hlt
      have hc2w_fin : G.edist c₂ w ≠ ⊤ := (hlt.trans_le (le_of_lt (lt_top_iff_ne_top.2 hcw_fin))).ne
      have hstrict : G.edist c₂ w + G.edist w u < G.edist c w + G.edist w u := by
        rw [← ENat.natCast_toNat hc2w_fin, ← ENat.natCast_toNat hcw_fin] at hlt ⊢
        rw [← ENat.natCast_toNat hwu_fin]
        have hnat : (G.edist c₂ w).toNat < (G.edist c w).toNat := Nat.cast_lt.mp hlt
        exact_mod_cast Nat.add_lt_add_right hnat (G.edist w u).toNat
      have : G.edist c₂ u < G.edist c u :=
        (G.edist_triangle.trans_lt hstrict).trans_eq hgeo
      exact (not_lt.2 hcu_le) this
    have hid1 : id c ≤ id c₂ := htie_u c₂ hc₂I hcu_eq
    have hid2 : id c₂ ≤ id c := htie_w c hc₁I hdw_eq.symm
    have hceq : c₂ = c := hid (le_antisymm hid2 hid1)
    rwa [hceq] at hcw₂

/-- Combined single-step `SLOCAL` clustering algorithm (`slocalCompose misStep clusterStep`),
with locality `6 * clusterParam n`. -/
noncomputable def clusteringAlgorithm :
    SlocalAlgorithm Unit (ℕ × (ℕ → Option Bool)) ℕ :=
  slocalCompose misStep clusterStep

theorem clusteringAlgorithm_locality (n : ℕ) :
    clusteringAlgorithm.locality n = 6 * clusterParam n := by
  rw [clusteringAlgorithm, slocalCompose_locality, misStep_locality, clusterStep_locality]
  omega

theorem clusteringAlgorithm_valid {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (hid : Function.Injective id) (π : Fin (Fintype.card V) ≃ V) :
    IsValidClustering G id (clusterParam (Fintype.card V))
      (clusteringAlgorithm.run G id (fun _ => ()) π) :=
  slocalCompose_solves misStep clusterStep G id hid (fun _ => ())
    (IsPowerMIS G (clusterParam (Fintype.card V)))
    (IsValidClustering G id (clusterParam (Fintype.card V)))
    (fun πA => misStep_valid G id hid πA)
    (fun _ hI πB => clusterStep_valid G id hid hI πB)
    π

/-! ### Lemma 4: Structure of low-degree clusters (`main.tex:328-339`) -/

/-- Number of inter-cluster edges of `G` with exactly one endpoint in `C` (`main.tex:302, 321`). -/
noncomputable def interClusterEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : Finset V) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e => (∃ a ∈ C, a ∈ e) ∧ (∃ b, b ∉ C ∧ b ∈ e)).card

theorem interClusterEdgeCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : Finset V) (s : Finset (Sym2 V))
    (hs : ∀ e : Sym2 V, e ∈ s ↔ e ∈ G.edgeSet ∧ (∃ a ∈ C, a ∈ e) ∧ (∃ b, b ∉ C ∧ b ∈ e)) :
    interClusterEdgeCount G C = s.card := by
  classical
  dsimp only [interClusterEdgeCount]
  congr 1
  ext e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, hs]

/-- The number of inter-cluster edges leaving `C` equals the sum over `u ∈ C` of the number of
neighbors of `u` outside `C`. -/
theorem interClusterEdgeCount_eq_sum_outside {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    interClusterEdgeCount G C = ∑ u ∈ C, ((G.neighborFinset u).filter fun w => w ∉ C).card := by
  classical
  let E_out := G.edgeFinset.filter fun e => (∃ a ∈ C, a ∈ e) ∧ (∃ b, b ∉ C ∧ b ∈ e)
  let P_out := C.sigma fun u => (G.neighborFinset u).filter fun w => w ∉ C
  have hsum : ∑ u ∈ C, ((G.neighborFinset u).filter fun w => w ∉ C).card = P_out.card := by
    rw [Finset.card_sigma]
  rw [hsum]
  dsimp only [interClusterEdgeCount]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro ⟨u, w⟩ hp
    simp only [P_out, Finset.mem_sigma, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hp
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨hp.2.1, ⟨u, hp.1, Sym2.mem_mk_left u w⟩, ⟨w, hp.2.2, Sym2.mem_mk_right u w⟩⟩
  · intro ⟨u₁, w₁⟩ hp₁ ⟨u₂, w₂⟩ hp₂ heq
    simp only [P_out, Finset.mem_sigma, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset] at hp₁ hp₂
    change s(u₁, w₁) = s(u₂, w₂) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp₂.1 hp₁.2.2
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨heE, ⟨a, haC, hae⟩, ⟨b, hbC, hbe⟩⟩ := he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := heE
      rw [Sym2.mem_iff] at hae hbe
      rcases hae with rfl | rfl <;> rcases hbe with rfl | rfl
      · exact absurd haC hbC
      · exact ⟨⟨a, b⟩, by simp [P_out, haC, hbC, SimpleGraph.mem_neighborFinset, hxy], rfl⟩
      · exact ⟨⟨a, b⟩, by simp [P_out, haC, hbC, SimpleGraph.mem_neighborFinset, hxy.symm],
          Sym2.eq_swap⟩
      · exact absurd haC hbC

/-- In an acyclic induced subgraph containing `B_G(v, T)`, any vertex `w` at distance `1 ≤ k ≤ T`
from `v` has a unique neighbor `x` with `G.edist v x ≤ k` (which lies at distance `k - 1`). -/
private lemma unique_parent_in_acyclic_ball {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hacyc : (G.induce C).IsAcyclic) {v : V} {T : ℕ}
    (hball : ∀ z : V, G.edist v z ≤ T → z ∈ C) {k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T)
    {w : V} (hw : G.edist v w = k) :
    ∃! x : V, G.Adj w x ∧ G.edist v x ≤ k := by
  classical
  have hvC : v ∈ C := hball v (by simp)
  have hwC : w ∈ C := hball w (by rw [hw]; exact Nat.cast_le.mpr hkT)
  have hw_fin : G.edist v w ≠ ⊤ := by rw [hw]; exact ENat.natCast_ne_top k
  obtain ⟨p0, hp0⟩ := G.exists_walk_of_edist_ne_top hw_fin
  have hp0_len : p0.length = k := by
    have : (p0.length : ℕ∞) = (k : ℕ∞) := hp0.trans hw
    exact Nat.cast_injective this
  have hp0_in : ∀ z ∈ p0.support, z ∈ C := fun z hz => by
    apply hball z
    calc G.edist v z
        ≤ (p0.takeUntil z hz).length := G.edist_le _
      _ ≤ (p0.length : ℕ∞) := Nat.cast_le.mpr (p0.length_takeUntil_le_length hz)
      _ ≤ (T : ℕ∞) := by rw [hp0_len]; exact Nat.cast_le.mpr hkT
  obtain ⟨pK, hpK_len, _⟩ := walk_lift_to_induce p0 hvC hwC hp0_in
  let pPath := pK.bypass
  have hpPath_isPath : pPath.IsPath := pK.bypass_isPath
  have hget_parent : ∀ (x : V) (hwx : G.Adj w x) (hdx : G.edist v x ≤ k),
      ∃ qK : (G.induce C).Walk ⟨v, hvC⟩ ⟨x, hball x (hdx.trans (Nat.cast_le.mpr hkT))⟩,
        qK.concat (show (G.induce C).Adj ⟨x, _⟩ ⟨w, hwC⟩ from hwx.symm) = pPath := by
    intro x hwx hdx
    have hxC : x ∈ C := hball x (hdx.trans (Nat.cast_le.mpr hkT))
    have hx_fin : G.edist v x ≠ ⊤ := (hdx.trans_lt (ENat.natCast_lt_top k)).ne
    obtain ⟨q, hq⟩ := G.exists_walk_of_edist_ne_top hx_fin
    have hq_len : q.length ≤ k := Nat.cast_le.mp (hq.symm ▸ hdx)
    have hq_in : ∀ z ∈ q.support, z ∈ C := fun z hz => by
      apply hball z
      calc G.edist v z
          ≤ (q.takeUntil z hz).length := G.edist_le _
        _ ≤ (q.length : ℕ∞) := Nat.cast_le.mpr (q.length_takeUntil_le_length hz)
        _ ≤ (T : ℕ∞) := Nat.cast_le.mpr (hq_len.trans hkT)
    obtain ⟨qK0, hqK0_len, _⟩ := walk_lift_to_induce q hvC hxC hq_in
    let qK := qK0.bypass
    have hqK_len : qK.length ≤ k := (qK0.length_bypass_le_length).trans (hqK0_len ▸ hq_len)
    have hw_not_qK : (⟨w, hwC⟩ : C) ∉ qK.support := by
      intro hmem
      let htk := qK.takeUntil ⟨w, hwC⟩ hmem
      have htk_le : htk.length ≤ qK.length := qK.length_takeUntil_le_length hmem
      have hdrop_ne : (qK.dropUntil ⟨w, hwC⟩ hmem).length ≥ 1 := by
        cases hd : qK.dropUntil ⟨w, hwC⟩ hmem with
        | nil => exact absurd rfl hwx.ne
        | cons _ _ => simp
      have hsum : htk.length + (qK.dropUntil ⟨w, hwC⟩ hmem).length = qK.length := by
        rw [← Walk.length_append, qK.take_spec hmem]
      have htk_lt : htk.length < k := by omega
      have hGw_le : G.edist v w ≤ (htk.length : ℕ∞) := by
        let emb : G.induce C →g G :=
          { toFun := Subtype.val
            map_rel' := fun h => h }
        exact (G.edist_le (htk.map emb)).trans (by simp)
      rw [hw] at hGw_le
      have := Nat.cast_le.mp hGw_le
      omega
    have hcat_path : (qK.concat (show (G.induce C).Adj ⟨x, hxC⟩ ⟨w, hwC⟩ from hwx.symm)).IsPath :=
      qK0.bypass_isPath.concat hw_not_qK (by exact hwx.symm)
    have hsub := (SimpleGraph.isAcyclic_iff_subsingleton_path.1 hacyc) ⟨v, hvC⟩ ⟨w, hwC⟩
    exact ⟨qK, congrArg Subtype.val (hsub.elim ⟨_, hcat_path⟩ ⟨pPath, hpPath_isPath⟩)⟩
  -- Existence: take the penultimate vertex of `p0`
  cases hrev : p0.reverse with
  | nil =>
    have hlen0 : p0.length = 0 := by
      have := congrArg Walk.length hrev
      simp only [Walk.length_reverse, Walk.length_nil] at this
      exact this
    omega
  | @cons _ x₀ _ hwx₀ q0 =>
    have hq0_len : q0.length + 1 = k := by
      have := congrArg Walk.length hrev
      simp only [Walk.length_reverse, Walk.length_cons] at this
      omega
    have hdx₀ : G.edist v x₀ ≤ k := by
      have h1 := G.edist_le q0.reverse
      rw [Walk.length_reverse] at h1
      exact h1.trans (Nat.cast_le.mpr (by omega))
    refine ⟨x₀, ⟨hwx₀, hdx₀⟩, fun x ⟨hwx, hdx⟩ => ?_⟩
    obtain ⟨q1, hq1⟩ := hget_parent x₀ hwx₀ hdx₀
    obtain ⟨q2, hq2⟩ := hget_parent x hwx hdx
    have hcat_eq : q2.concat (show (G.induce C).Adj ⟨x, _⟩ ⟨w, hwC⟩ from hwx.symm) =
        q1.concat (show (G.induce C).Adj ⟨x₀, _⟩ ⟨w, hwC⟩ from hwx₀.symm) :=
      hq2.trans hq1.symm
    have hrev_eq := congrArg Walk.reverse hcat_eq
    simp only [Walk.reverse_concat] at hrev_eq
    have hpen := congrArg (fun p : (G.induce C).Walk ⟨w, hwC⟩ ⟨v, hvC⟩ => p.snd) hrev_eq
    simpa using congrArg Subtype.val hpen

/-- **Lemma 4 (`main.tex:328-330`, sharp form for general graphs)**:
If a cluster `C` contains `B_G(v, T)` where `T = clusterParam (Fintype.card V)` and has fewer than
`degreeBound (Fintype.card V)` inter-cluster edges, then either the induced cluster subgraph
`G.induce C` contains a cycle (`¬ IsAcyclic`) or `C` contains a vertex `w` with `G.degree w ≤ 2`. -/
theorem low_degree_cluster_cycle_or_degree_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {C : Finset V}
    (hvC : v ∈ C)
    (hball : ∀ u : V, G.edist v u ≤ clusterParam (Fintype.card V) → u ∈ C)
    (hlow : interClusterEdgeCount G C < degreeBound (Fintype.card V)) :
    ¬ (G.induce (C : Set V)).IsAcyclic ∨ ∃ w ∈ C, G.degree w ≤ 2 := by
  classical
  by_contra hcontra
  push Not at hcontra
  obtain ⟨hacyc, hdeg3⟩ := hcontra
  set n := Fintype.card V
  set T := clusterParam n
  have hv_deg : 3 ≤ G.degree v := hdeg3 v hvC
  have hn4 : 4 ≤ n := by
    have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
    have hnot : v ∉ G.neighborFinset v := by simp [SimpleGraph.mem_neighborFinset]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_univ] at hcard
    omega
  have hT2 : 2 ≤ T := clusterParam_ge_two hn4
  -- Restrict to the connected component `K` of `v` inside `G.induce C`
  let K : Finset V := C.filter fun u =>
    ∃ hu : u ∈ C, (G.induce (C : Set V)).Reachable ⟨v, hvC⟩ ⟨u, hu⟩
  have hK_sub : K ⊆ C := Finset.filter_subset _ C
  have hvK : v ∈ K := Finset.mem_filter.2 ⟨hvC, hvC, Reachable.rfl⟩
  have hball_K : ∀ u : V, G.edist v u ≤ T → u ∈ K := by
    intro u hdu
    have huC : u ∈ C := hball u hdu
    have hfin : G.edist v u ≠ ⊤ := (hdu.trans_lt (ENat.natCast_lt_top T)).ne
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hfin
    have hplen : p.length ≤ T := Nat.cast_le.mp (hp.symm ▸ hdu)
    have hpin : ∀ z ∈ p.support, z ∈ (C : Set V) := fun z hz => by
      apply hball z
      calc G.edist v z
          ≤ (p.takeUntil z hz).length := G.edist_le _
        _ ≤ (p.length : ℕ∞) := Nat.cast_le.mpr (p.length_takeUntil_le_length hz)
        _ ≤ (T : ℕ∞) := Nat.cast_le.mpr hplen
    obtain ⟨pC, _, _⟩ := walk_lift_to_induce p hvC huC hpin
    exact Finset.mem_filter.2 ⟨huC, huC, ⟨pC⟩⟩
  -- `G.induce K` is a tree (connected + acyclic)
  let HK := G.induce (K : Set V)
  have hHK_conn : HK.Connected := by
    have hne : Nonempty (K : Set V) := ⟨⟨v, hvK⟩⟩
    refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
    have hreach_v : ∀ (u : V) (hu : u ∈ K), HK.Reachable ⟨v, hvK⟩ ⟨u, hu⟩ := by
      intro u hu
      obtain ⟨huC, _, ⟨pC⟩⟩ := Finset.mem_filter.1 hu
      have hallK : ∀ z ∈ pC.support, z.val ∈ (K : Set V) := by
        intro z hz
        exact Finset.mem_filter.2 ⟨z.2, z.2, ⟨pC.takeUntil z hz⟩⟩
      let emb : G.induce (C : Set V) →g G := ⟨Subtype.val, fun h => h⟩
      obtain ⟨pK, _, _⟩ := walk_lift_to_induce (pC.map emb) hvK hu (by
        intro z hz
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨z', hz', rfl⟩ := hz
        exact hallK z' hz')
      exact ⟨pK⟩
    exact (hreach_v x hx).symm.trans (hreach_v y hy)
  have hHK_acyc : HK.IsAcyclic := by
    intro ⟨a, ha⟩ p hp
    let emb : HK →g G.induce (C : Set V) :=
      { toFun := fun z => ⟨z.val, hK_sub z.2⟩
        map_rel' := fun h => h }
    have hmap_cyc : (p.map emb).IsCycle :=
      hp.map fun _ _ h => Subtype.ext (congrArg (fun z : (C : Set V) => z.val) h)
    exact hacyc (p.map emb) hmap_cyc
  have hHK_tree : HK.IsTree := ⟨hHK_conn, hHK_acyc⟩
  have htree_edges : HK.edgeFinset.card + 1 = K.card := by
    have h := hHK_tree.card_edgeFinset
    simpa [Fintype.card_coe] using h
  -- Sum of internal degrees in `HK` equals `2 * |E(HK)| = 2 * |K| - 2`
  have hsum_int : ∑ u : K, HK.degree u = 2 * HK.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges HK
  -- Every edge leaving `K` actually leaves `C`
  have hleave : ∀ u ∈ K, ∀ w : V, G.Adj u w → w ∉ K → w ∉ C := by
    intro u hu w huw hwK hwC
    apply hwK
    obtain ⟨huC, _, hreach⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨hwC, hwC, hreach.trans (SimpleGraph.Adj.reachable (show
      (G.induce (C : Set V)).Adj ⟨u, huC⟩ ⟨w, hwC⟩ from huw))⟩
  -- For every `u : K`, `G.degree u = HK.degree u + #{w ∉ C | G.Adj u w}`
  have hdeg_split : ∀ u : K,
      G.degree u.val = HK.degree u + ((G.neighborFinset u.val).filter fun w => w ∉ C).card := by
    intro u
    have hunion : (G.neighborFinset u.val).filter (fun w => w ∈ K) ∪
        (G.neighborFinset u.val).filter (fun w => w ∉ K) = G.neighborFinset u.val := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint ((G.neighborFinset u.val).filter fun w => w ∈ K)
        ((G.neighborFinset u.val).filter fun w => w ∉ K) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    have hcard_in : ((G.neighborFinset u.val).filter fun w => w ∈ K).card = HK.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.1 hw).2⟩) ?_ ?_ ?_
      · intro w hw
        exact (HK.mem_neighborFinset u _).2 ((G.mem_neighborFinset ..).1 (Finset.mem_filter.1 hw).1)
      · intro _ _ _ _ h
        exact congrArg Subtype.val h
      · intro w hw
        exact ⟨w.val, Finset.mem_filter.2 ⟨(G.mem_neighborFinset ..).2
          ((HK.mem_neighborFinset ..).1 hw), w.2⟩, Subtype.ext rfl⟩
    have hcard_out : ((G.neighborFinset u.val).filter fun w => w ∉ K) =
        (G.neighborFinset u.val).filter fun w => w ∉ C := by
      ext w
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨hadj, hwK⟩ => ⟨hadj, hleave u.val u.2 w hadj hwK⟩,
        fun ⟨hadj, hwC⟩ => ⟨hadj, fun hwK => hwC (hK_sub hwK)⟩⟩
    conv_lhs =>
      rw [← G.card_neighborFinset_eq_degree u.val, ← hunion,
        Finset.card_union_of_disjoint hdisj, hcard_in, hcard_out]
  have hK_le_inter : K.card + 2 ≤ interClusterEdgeCount G C := by
    have hsum_deg : 3 * K.card ≤ ∑ u : K, G.degree u.val := by
      calc 3 * K.card
          = ∑ _u : K, 3 := by simp [mul_comm]
        _ ≤ ∑ u : K, G.degree u.val := Finset.sum_le_sum fun u _ => hdeg3 u.val (hK_sub u.2)
    have hsum_split : ∑ u : K, G.degree u.val =
        (∑ u : K, HK.degree u) +
          ∑ u : K, ((G.neighborFinset u.val).filter fun w => w ∉ C).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => hdeg_split u
    have hsum_out_le :
        ∑ u : K, ((G.neighborFinset u.val).filter fun w => w ∉ C).card ≤
          interClusterEdgeCount G C := by
      rw [interClusterEdgeCount_eq_sum_outside,
        Finset.sum_coe_sort K fun u => ((G.neighborFinset u).filter fun w => w ∉ C).card]
      exact Finset.sum_le_sum_of_subset hK_sub
    omega
  -- Sphere growth: `S k := {u : V | G.edist v u = k}` satisfies `3 * 2 ^ (k - 1) ≤ (S k).card`
  let S : ℕ → Finset V := fun k => Finset.univ.filter fun u => G.edist v u = k
  have hS_sub_K : ∀ k ≤ T, S k ⊆ K := fun k hk u hu =>
    hball_K u (by rw [(Finset.mem_filter.1 hu).2]; exact Nat.cast_le.mpr hk)
  have hS1 : 3 ≤ (S 1).card := by
    have hsub : G.neighborFinset v ⊆ S 1 := by
      intro w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ w, ?_⟩
      exact G.edist_eq_one_iff_adj.2 ((G.mem_neighborFinset v w).1 hw)
    calc 3 ≤ G.degree v := hv_deg
      _ = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
      _ ≤ (S 1).card := Finset.card_le_card hsub
  have hS_step : ∀ k : ℕ, 1 ≤ k → k < T → 2 * (S k).card ≤ (S (k + 1)).card := by
    intro k hk1 hkT
    have hdouble :
        ∑ u ∈ S k, ((G.neighborFinset u).filter fun w => w ∈ S (k + 1)).card =
          ∑ w ∈ S (k + 1), ((G.neighborFinset w).filter fun u => u ∈ S k).card := by
      have h1 : ∀ u ∈ S k, ((G.neighborFinset u).filter fun w => w ∈ S (k + 1)).card =
          ∑ w ∈ S (k + 1), if G.Adj u w then 1 else 0 := by
        intro u _
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨hadj, hw⟩ => ⟨hw, hadj⟩, fun ⟨hw, hadj⟩ => ⟨hadj, hw⟩⟩
      have h2 : ∀ w ∈ S (k + 1), ((G.neighborFinset w).filter fun u => u ∈ S k).card =
          ∑ u ∈ S k, if G.Adj u w then 1 else 0 := by
        intro w _
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨hadj, hu⟩ => ⟨hu, hadj.symm⟩, fun ⟨hu, hadj⟩ => ⟨hadj.symm, hu⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
    have hlow_sum : 2 * (S k).card ≤
        ∑ u ∈ S k, ((G.neighborFinset u).filter fun w => w ∈ S (k + 1)).card := by
      calc 2 * (S k).card
          = ∑ _u ∈ S k, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ S k, ((G.neighborFinset u).filter fun w => w ∈ S (k + 1)).card := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hdu : G.edist v u = k := (Finset.mem_filter.1 hu).2
            obtain ⟨p, hp, hp_uniq⟩ := unique_parent_in_acyclic_ball hacyc
              (fun z hz => hball z hz) hk1 (by omega) hdu
            have hsub : (G.neighborFinset u).erase p ⊆
                (G.neighborFinset u).filter fun w => w ∈ S (k + 1) := by
              intro w hw
              obtain ⟨hwp, hwu⟩ := Finset.mem_erase.1 hw
              have huw : G.Adj u w := (G.mem_neighborFinset u w).1 hwu
              refine Finset.mem_filter.2 ⟨hwu, Finset.mem_filter.2 ⟨Finset.mem_univ w, ?_⟩⟩
              have hle : G.edist v w ≤ ((k + 1 : ℕ) : ℕ∞) := by
                calc G.edist v w
                    ≤ G.edist v u + G.edist u w := G.edist_triangle
                  _ = (k : ℕ∞) + 1 := by rw [hdu, G.edist_eq_one_iff_adj.2 huw]
                  _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast
              have hgt : (k : ℕ∞) < G.edist v w := by
                by_contra hnot
                push Not at hnot
                exact hwp (hp_uniq w ⟨huw, hnot⟩)
              have hge : ((k + 1 : ℕ) : ℕ∞) ≤ G.edist v w := by
                have := Order.add_one_le_of_lt hgt
                simpa [Nat.cast_succ] using this
              exact le_antisymm hle hge
            have hdeg_u : 3 ≤ G.degree u := hdeg3 u (hK_sub (hS_sub_K k (by omega) hu))
            have herase : G.degree u - 1 ≤ ((G.neighborFinset u).erase p).card := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.pred_card_le_card_erase
            exact (by omega : 2 ≤ G.degree u - 1).trans (herase.trans (Finset.card_le_card hsub))
    have hhigh_sum :
        ∑ w ∈ S (k + 1), ((G.neighborFinset w).filter fun u => u ∈ S k).card ≤
          (S (k + 1)).card := by
      calc ∑ w ∈ S (k + 1), ((G.neighborFinset w).filter fun u => u ∈ S k).card
          ≤ ∑ _w ∈ S (k + 1), 1 := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hdw : G.edist v w = ((k + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.1 hw).2
            obtain ⟨p, _, hp_uniq⟩ := unique_parent_in_acyclic_ball hacyc
              (fun z hz => hball z hz) (by omega) (by omega) hdw
            have hsub : ((G.neighborFinset w).filter fun u => u ∈ S k) ⊆ {p} := by
              intro u hu
              obtain ⟨hwu, huSk⟩ := Finset.mem_filter.1 hu
              have hdu : G.edist v u = k := (Finset.mem_filter.1 huSk).2
              refine Finset.mem_singleton.2 (hp_uniq u ⟨(G.mem_neighborFinset w u).1 hwu, ?_⟩)
              rw [hdu]
              exact Nat.cast_le.mpr (by omega)
            exact (Finset.card_le_card hsub).trans (by simp)
        _ = (S (k + 1)).card := by simp
    omega
  have hS_grow : ∀ k : ℕ, 1 ≤ k → k ≤ T → 3 * 2 ^ (k - 1) ≤ (S k).card := by
    intro k hk1 hkT
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simpa using hS1
      · have hprev := ih (by omega) (by omega)
        have hstep := hS_step k (by omega) (by omega)
        have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
          cases k with
          | zero => omega
          | succ k' => simp [pow_succ, mul_comm]
        simp only [Nat.add_sub_cancel, hpow]
        omega
  have hST : 3 * 2 ^ (T - 1) ≤ K.card :=
    (hS_grow T (by omega) le_rfl).trans (Finset.card_le_card (hS_sub_K T le_rfl))
  have h2T : 2 ^ T = 2 * 2 ^ (T - 1) := by
    cases hTeq : T with
    | zero => omega
    | succ T' => simp [pow_succ, mul_comm]
  have hdb_le : degreeBound n ≤ 2 ^ T := degreeBound_le_two_pow_clusterParam n
  have hpow_pos : 1 ≤ 2 ^ (T - 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Corollary of Lemma 4 (`main.tex:328-330`) matching the paper's literal wording when every node
in the cluster has degree at least `1`. -/
theorem low_degree_cluster_cycle_or_degree_one_or_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {C : Finset V}
    (hvC : v ∈ C)
    (hball : ∀ u : V, G.edist v u ≤ clusterParam (Fintype.card V) → u ∈ C)
    (hlow : interClusterEdgeCount G C < degreeBound (Fintype.card V))
    (hpos : ∀ w ∈ C, 1 ≤ G.degree w) :
    ¬ (G.induce (C : Set V)).IsAcyclic ∨ ∃ w ∈ C, G.degree w = 1 ∨ G.degree w = 2 := by
  rcases low_degree_cluster_cycle_or_degree_le_two G hvC hball hlow with hcyc | ⟨w, hwC, hle⟩
  · exact Or.inl hcyc
  · have hge := hpos w hwC
    exact Or.inr ⟨w, hwC, by omega⟩

/-- Concrete witness demonstrating why Lemma 4 (`main.tex:328-330`) requires `degree ≤ 2` rather
than `degree = 1 ∨ degree = 2` on general graphs: in the 1-vertex edgeless graph `⊥`, the unique
cluster `C = {0}` is low-degree (`0 < degreeBound 1 = 1`), contains `B(0, T)`, is acyclic, and has
no vertex of degree `1` or `2`. -/
theorem isolated_low_degree_cluster_witness :
    let G : SimpleGraph (Fin 1) := ⊥
    let C : Finset (Fin 1) := {0}
    (0 : Fin 1) ∈ C ∧
    (∀ u : Fin 1, G.edist 0 u ≤ clusterParam (Fintype.card (Fin 1)) → u ∈ C) ∧
    interClusterEdgeCount G C < degreeBound (Fintype.card (Fin 1)) ∧
    (G.induce (C : Set (Fin 1))).IsAcyclic ∧
    (∀ w ∈ C, G.degree w ≠ 1 ∧ G.degree w ≠ 2) := by
  classical
  refine ⟨by simp, fun u _ => by simp [Fin.eq_zero u], ?_, ?_, ?_⟩
  · have h0 : interClusterEdgeCount (⊥ : SimpleGraph (Fin 1)) {0} = 0 := by
      simp [interClusterEdgeCount]
    rw [h0]
    exact degreeBound_pos _
  · intro a p hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons hadj _ => exact hadj
  · intro w _
    have hdeg : (⊥ : SimpleGraph (Fin 1)).degree w = 0 := by simp
    omega

end Papers.arxiv_2108_02655
