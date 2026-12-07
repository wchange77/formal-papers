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

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2108_02655.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.Linarith

/-!
# High-Girth Regular Bipartite Graphs (Erdős–Sachs–Cranston Construction)

This module provides a self-contained proof (under standard Lean axioms) of the existence of
`5`-regular bipartite graphs on `Fin m ⊕ Fin m` of extended girth at least `g` whenever
`3 ≤ g` and `20 * 4 ^ (g - 2) < m` (yielding `5`-regular bipartite graphs of girth `Ω(log n)` as
cited in Section 2.3 of `arXiv:2108.02655`, `main.tex:240-241`).

Starting from the `1`-regular perfect matching on `Fin m ⊕ Fin m` (which is acyclic, hence has
extended girth `⊤`), we iteratively augment from `k`-regular to `(k + 1)`-regular (`k = 1..4`)
by picking degree-`k` vertices `x_l` (left) and `y_l` (right) and either adding the edge
`s(x_l, y_l)` directly or performing a bipartite `2`-for-`1` edge swap with an edge
`s(x_h, y_h)` outside the radius-`(g - 2)` balls of `x_l` and `y_l`.

## Main results

- `Papers.arxiv_2108_02655.exists_fiveRegular_bipartite_le_egirth`: existence of a `5`-regular
  properly `Sum.isLeft`-2-colored graph on `Fin m ⊕ Fin m` with `(g : ℕ∞) ≤ G.egirth`.
-/

public section

namespace Papers.arxiv_2108_02655

open SimpleGraph

/-! ### Metric ball cardinality bound in degree-bounded graphs -/

private lemma card_edist_eq_le_pow {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v₀ : V) {D : ℕ} (hD : 2 ≤ D) (hmax : ∀ v : V, G.degree v ≤ D) :
    ∀ i : ℕ, (Finset.univ.filter fun v : V => G.edist v₀ v = (i : ℕ∞)).card ≤ D * (D - 1) ^ (i - 1)
  | 0 => by
    have hset : (Finset.univ.filter fun v : V => G.edist v₀ v = ((0 : ℕ) : ℕ∞)) = {v₀} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero,
        SimpleGraph.edist_eq_zero_iff, Finset.mem_singleton]
      exact eq_comm
    rw [hset, Finset.card_singleton]
    simp only [Nat.zero_sub, pow_zero, mul_one]
    omega
  | 1 => by
    have hset : (Finset.univ.filter fun v : V => G.edist v₀ v = ((1 : ℕ) : ℕ∞)) =
        G.neighborFinset v₀ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_one,
        SimpleGraph.edist_eq_one_iff_adj, SimpleGraph.mem_neighborFinset]
    rw [hset, SimpleGraph.card_neighborFinset_eq_degree]
    simpa using hmax v₀
  | j + 2 => by
    classical
    let S : ℕ → Finset V := fun i => Finset.univ.filter fun v : V => G.edist v₀ v = (i : ℕ∞)
    have hsub : S (j + 2) ⊆
        (S (j + 1)).biUnion fun u =>
          (G.neighborFinset u).filter fun w => G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞) := by
      intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_eq_coe hw
      have hrev_len : p.reverse.length = j + 2 := by rw [Walk.length_reverse, hp]
      cases hrev : p.reverse with
      | nil =>
        rw [hrev, Walk.length_nil] at hrev_len
        omega
      | @cons _ u _ hadj q =>
        have hq_len : q.length = j + 1 := by
          rw [hrev, Walk.length_cons] at hrev_len
          omega
        have hu_le : G.edist v₀ u ≤ ((j + 1 : ℕ) : ℕ∞) := by
          have := G.edist_le q.reverse
          simpa [Walk.length_reverse, hq_len] using this
        have hu_ge : ((j + 1 : ℕ) : ℕ∞) ≤ G.edist v₀ u := by
          have hadd : ((j + 1 : ℕ) : ℕ∞) + 1 ≤ G.edist v₀ u + 1 := by
            calc ((j + 1 : ℕ) : ℕ∞) + 1
                = ((j + 2 : ℕ) : ℕ∞) := by norm_cast
              _ = G.edist v₀ w := hw.symm
              _ ≤ G.edist v₀ u + G.edist u w := G.edist_triangle
              _ = G.edist v₀ u + 1 := by rw [G.edist_eq_one_iff_adj.2 hadj.symm]
          exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 hadd
        have hu_eq : G.edist v₀ u = ((j + 1 : ℕ) : ℕ∞) := le_antisymm hu_le hu_ge
        refine Finset.mem_biUnion.2 ⟨u, ?_, ?_⟩
        · simp [S, hu_eq]
        · simp [SimpleGraph.mem_neighborFinset, hadj.symm, hw]
    have hfib : ∀ u ∈ S (j + 1),
        ((G.neighborFinset u).filter fun w => G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞)).card ≤ D - 1 := by
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨r, hr⟩ := G.exists_walk_of_edist_eq_coe hu
      have hrev_len : r.reverse.length = j + 1 := by rw [Walk.length_reverse, hr]
      cases hrev : r.reverse with
      | nil =>
        rw [hrev, Walk.length_nil] at hrev_len
        omega
      | @cons _ up _ hadj' r' =>
        have hr'_len : r'.length = j := by
          rw [hrev, Walk.length_cons] at hrev_len
          omega
        have hup_le : G.edist v₀ up ≤ (j : ℕ∞) := by
          have := G.edist_le r'.reverse
          simpa [Walk.length_reverse, hr'_len] using this
        have hup_ne : G.edist v₀ up ≠ ((j + 2 : ℕ) : ℕ∞) := by
          intro heq
          rw [heq] at hup_le
          have := Nat.cast_le.mp hup_le
          omega
        have hsub_er :
            ((G.neighborFinset u).filter fun w => G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞)) ⊆
              (G.neighborFinset u).erase up := by
          intro w hw
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
          refine Finset.mem_erase.2 ⟨?_, (G.mem_neighborFinset u w).2 hw.1⟩
          rintro rfl
          exact hup_ne hw.2
        have hmem_nb : up ∈ G.neighborFinset u := (G.mem_neighborFinset u up).2 hadj'
        calc ((G.neighborFinset u).filter fun w => G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞)).card
            ≤ ((G.neighborFinset u).erase up).card := Finset.card_le_card hsub_er
          _ = G.degree u - 1 := by
              rw [Finset.card_erase_of_mem hmem_nb, SimpleGraph.card_neighborFinset_eq_degree]
          _ ≤ D - 1 := Nat.sub_le_sub_right (hmax u) 1
    have ih := card_edist_eq_le_pow v₀ hD hmax (j + 1)
    have hih_eq : (S (j + 1)).card ≤ D * (D - 1) ^ j := by
      simpa only [S, Nat.add_sub_cancel, Finset.filter_congr_decidable] using ih
    calc (Finset.univ.filter fun v : V => G.edist v₀ v = ((j + 2 : ℕ) : ℕ∞)).card
        = (S (j + 2)).card := rfl
      _ ≤ ((S (j + 1)).biUnion fun u =>
            (G.neighborFinset u).filter fun w => G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u ∈ S (j + 1),
            ((G.neighborFinset u).filter fun w => G.edist v₀ w = ((j + 2 : ℕ) : ℕ∞)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ S (j + 1), (D - 1) := Finset.sum_le_sum hfib
      _ = (S (j + 1)).card * (D - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D * (D - 1) ^ j * (D - 1) := Nat.mul_le_mul_right (D - 1) hih_eq
      _ = D * (D - 1) ^ (j + 1) := by rw [mul_assoc, ← pow_succ]

private lemma card_ball_le_pow_of_deg_le_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ : V} (hmax : ∀ v : V, G.degree v ≤ 5) (r : ℕ) :
    (ballFinset G v₀ r).card ≤ 2 * 4 ^ r := by
  classical
  let S : ℕ → Finset V := fun i => Finset.univ.filter fun v : V => G.edist v₀ v = (i : ℕ∞)
  have hball : ballFinset G v₀ r = (Finset.range (r + 1)).biUnion S := by
    ext v
    simp only [mem_ballFinset, Finset.mem_biUnion, Finset.mem_range, S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hv
      have hne : G.edist v₀ v ≠ ⊤ := (hv.trans_lt (ENat.natCast_lt_top r)).ne
      have hcoe : ((G.edist v₀ v).toNat : ℕ∞) = G.edist v₀ v := ENat.natCast_toNat hne
      have hle : (G.edist v₀ v).toNat ≤ r := Nat.cast_le.mp (hcoe ▸ hv)
      exact ⟨(G.edist v₀ v).toNat, Nat.lt_succ_of_le hle, hcoe.symm⟩
    · rintro ⟨i, hi, heq⟩
      rw [heq]
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.1 hi)
  have hdisj : (Finset.range (r + 1) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (Nat.cast_injective (hvi.symm.trans hvj))
  have hsum_le : ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), (S i).card) ≤ 2 * 4 ^ m := by
    intro m
    induction m with
    | zero =>
      rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
      have h0 : (S 0).card = 1 := by
        have hset : S 0 = {v₀} := by
          ext v
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero,
            SimpleGraph.edist_eq_zero_iff, Finset.mem_singleton]
          exact eq_comm
        rw [hset, Finset.card_singleton]
      omega
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep : (S (m + 1)).card ≤ 5 * 4 ^ m := by
        simpa only [S, Nat.add_sub_cancel, Finset.filter_congr_decidable] using
          card_edist_eq_le_pow v₀ (D := 5) (by omega) hmax (m + 1)
      rw [pow_succ]
      omega
  rw [hball, Finset.card_biUnion hdisj]
  exact hsum_le r

/-! ### Unified trail splitting for edge addition and bipartite 2-for-1 edge swap -/

private lemma edist_le_of_not_mem_edges_sup_edge {V : Type*} {H : SimpleGraph V} {u v a b : V}
    (p : (H ⊔ SimpleGraph.edge u v).Walk a b) (hne : s(u, v) ∉ p.edges) :
    H.edist a b ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a c b hac q ih =>
    have hne_ac : s(a, c) ≠ s(u, v) := fun h => hne (by simp [h])
    have hadjH : H.Adj a c := by
      rw [SimpleGraph.sup_adj, SimpleGraph.adj_edge] at hac
      rcases hac with hH | ⟨h1, _⟩
      · exact hH
      · exact absurd h1.symm hne_ac
    have htail := ih fun h => hne (by simp [h])
    calc H.edist a b
        ≤ H.edist a c + H.edist c b := H.edist_triangle
      _ ≤ 1 + q.length := add_le_add (by rw [H.edist_eq_one_iff_adj.2 hadjH]) htail
      _ = ((q.length + 1 : ℕ) : ℕ∞) := by norm_cast; omega

private lemma trail_split_sup_edge {V : Type*} {H : SimpleGraph V} {u v a b : V}
    (p : (H ⊔ SimpleGraph.edge u v).Walk a b) (htrail : p.IsTrail) (he : s(u, v) ∈ p.edges) :
    (H.edist a u + 1 + H.edist v b ≤ p.length) ∨ (H.edist a v + 1 + H.edist u b ≤ p.length) := by
  induction p with
  | nil => simp at he
  | @cons a c b hac q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    have hnodup := htrail.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    rcases he with hsym | he'
    · have hnot_q : s(u, v) ∉ q.edges := hsym ▸ hnodup.1
      have hq := edist_le_of_not_mem_edges_sup_edge q hnot_q
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        simp only [SimpleGraph.edist_self, zero_add, Walk.length_cons]
        calc (1 : ℕ∞) + H.edist v b
            ≤ 1 + q.length := add_le_add_right hq 1
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by norm_cast; omega
      · right
        simp only [SimpleGraph.edist_self, zero_add, Walk.length_cons]
        calc (1 : ℕ∞) + H.edist u b
            ≤ 1 + q.length := add_le_add_right hq 1
          _ = ((q.length + 1 : ℕ) : ℕ∞) := by norm_cast; omega
    · have hne_ac : s(a, c) ≠ s(u, v) := fun h => hnodup.1 (h ▸ he')
      have hadjH : H.Adj a c := by
        rw [SimpleGraph.sup_adj, SimpleGraph.adj_edge] at hac
        rcases hac with hH | ⟨h1, _⟩
        · exact hH
        · exact absurd h1.symm hne_ac
      have hac1 : H.edist a c = 1 := H.edist_eq_one_iff_adj.2 hadjH
      have hq_trail : q.IsTrail := q.isTrail_def.2 hnodup.2
      rcases ih hq_trail he' with hL | hR
      · left
        calc H.edist a u + 1 + H.edist v b
            ≤ (H.edist a c + H.edist c u) + 1 + H.edist v b := by
              gcongr; exact H.edist_triangle
          _ = 1 + (H.edist c u + 1 + H.edist v b) := by
              rw [hac1, add_assoc, add_assoc, ← add_assoc (H.edist c u) 1]
          _ ≤ 1 + q.length := add_le_add_right hL 1
          _ = (((Walk.cons hac q).length : ℕ) : ℕ∞) := by
              rw [Walk.length_cons]; norm_cast; omega
      · right
        calc H.edist a v + 1 + H.edist u b
            ≤ (H.edist a c + H.edist c v) + 1 + H.edist u b := by
              gcongr; exact H.edist_triangle
          _ = 1 + (H.edist c v + 1 + H.edist u b) := by
              rw [hac1, add_assoc, add_assoc, ← add_assoc (H.edist c v) 1]
          _ ≤ 1 + q.length := add_le_add_right hR 1
          _ = (((Walk.cons hac q).length : ℕ) : ℕ∞) := by
              rw [Walk.length_cons]; norm_cast; omega

private lemma le_egirth_sup_edge {V : Type*} {H : SimpleGraph V} {g : ℕ}
    (hgir : (g : ℕ∞) ≤ H.egirth) {u v : V} (hdist : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist u v) :
    (g : ℕ∞) ≤ (H ⊔ SimpleGraph.edge u v).egirth := by
  rw [SimpleGraph.le_egirth]
  intro a c hc
  by_cases he : s(u, v) ∈ c.edges
  · have htri : H.edist u v + 1 ≤ c.length := by
      rcases trail_split_sup_edge c hc.isTrail he with hL | hR
      · calc H.edist u v + 1
            ≤ (H.edist u a + H.edist a v) + 1 := by gcongr; exact H.edist_triangle
          _ = H.edist a u + 1 + H.edist v a := by
              rw [H.edist_comm (u := u) (v := a), H.edist_comm (u := a) (v := v),
                add_assoc, add_comm (H.edist v a) 1, ← add_assoc]
          _ ≤ c.length := hL
      · calc H.edist u v + 1
            ≤ (H.edist u a + H.edist a v) + 1 := by gcongr; exact H.edist_triangle
          _ = H.edist a v + 1 + H.edist u a := by
              rw [add_comm (H.edist u a) (H.edist a v), add_assoc, add_comm (H.edist u a) 1,
                ← add_assoc]
          _ ≤ c.length := hR
    have hge : ((g - 1 : ℕ) : ℕ∞) + 1 ≤ c.length := (add_le_add_left hdist 1).trans htri
    cases g with
    | zero => exact bot_le
    | succ g' =>
      simpa [Nat.cast_succ] using hge
  · have hlift : ∀ {a' b' : V} (p : (H ⊔ SimpleGraph.edge u v).Walk a' b'),
        s(u, v) ∉ p.edges →
        ∃ p' : H.Walk a' b',
          p'.length = p.length ∧ p'.edges = p.edges ∧ p'.support = p.support := by
      intro a' b' p
      induction p with
      | nil => intro _; exact ⟨Walk.nil, rfl, rfl, rfl⟩
      | @cons a' c' b' hac' p' ihp =>
        intro hne_p
        have hne_ac : s(a', c') ≠ s(u, v) := fun h => hne_p (by simp [h])
        have hadjH : H.Adj a' c' := by
          rw [SimpleGraph.sup_adj, SimpleGraph.adj_edge] at hac'
          rcases hac' with hH | ⟨h1, _⟩
          · exact hH
          · exact absurd h1.symm hne_ac
        obtain ⟨q', hlen, hedges, hsupp⟩ := ihp fun h => hne_p (by simp [h])
        exact ⟨Walk.cons hadjH q', by simp [hlen], by simp [hedges], by simp [hsupp]⟩
    obtain ⟨cH, hlen, hedges, hsupp⟩ := hlift c he
    have hcH_cyc : cH.IsCycle := by
      have htr : cH.IsTrail := cH.isTrail_def.2 (hedges ▸ hc.edges_nodup)
      have hne_nil : cH ≠ Walk.nil := by
        intro hnil
        have := congrArg Walk.length hnil
        rw [hlen, Walk.length_nil] at this
        have := hc.three_le_length
        omega
      exact Walk.IsCycle.mk (Walk.IsCircuit.mk htr hne_nil) (hsupp ▸ hc.support_nodup)
    rw [← hlen]
    exact hgir.trans hcH_cyc.egirth_le_length

/-- Bipartite `2`-for-`1` edge swap: delete `s(x_h, y_h)` and add `s(x_l, y_h)` and
`s(y_l, x_h)`. -/
private def bipSwap {V : Type*} (H : SimpleGraph V) (x_l y_l x_h y_h : V) : SimpleGraph V :=
  (H.deleteEdges {s(x_h, y_h)}) ⊔ SimpleGraph.edge x_l y_h ⊔ SimpleGraph.edge y_l x_h

private lemma le_egirth_bipSwap {V : Type*} {H : SimpleGraph V} {g : ℕ}
    (hgir : (g : ℕ∞) ≤ H.egirth) {x_l y_l x_h y_h : V} (hadj : H.Adj x_h y_h)
    (h1 : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l x_h) (h2 : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l y_h)
    (h3 : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist y_l x_h) :
    (g : ℕ∞) ≤ (bipSwap H x_l y_l x_h y_h).egirth := by
  classical
  let H₀ := H.deleteEdges {s(x_h, y_h)}
  have hH₀_le : H₀ ≤ H := SimpleGraph.deleteEdges_le _
  have hgir₀ : (g : ℕ∞) ≤ H₀.egirth := hgir.trans (SimpleGraph.egirth_anti hH₀_le)
  have hdist_mono : ∀ a b : V, H.edist a b ≤ H₀.edist a b := fun a b => by
    by_cases htop : H₀.edist a b = ⊤
    · simp [htop]
    · obtain ⟨p, hp⟩ := H₀.exists_walk_of_edist_ne_top htop
      exact (H.edist_le (p.mapLe hH₀_le)).trans (by simp [hp])
  let H₁ := H₀ ⊔ SimpleGraph.edge x_l y_h
  have hgir₁ : (g : ℕ∞) ≤ H₁.egirth :=
    le_egirth_sup_edge hgir₀ (h2.trans (hdist_mono x_l y_h))
  have hdist_yh_xh : ((g - 1 : ℕ) : ℕ∞) ≤ H₀.edist y_h x_h := by
    by_contra hlt2
    push Not at hlt2
    have hne2 : H₀.edist y_h x_h ≠ ⊤ := (lt_trans hlt2 (ENat.natCast_lt_top (g - 1))).ne
    obtain ⟨q, hq⟩ := H₀.exists_walk_of_edist_ne_top hne2
    let q' := q.bypass
    have hq'_len : q'.length < g - 1 :=
      q.length_bypass_le_length.trans_lt (Nat.cast_lt.mp (hq.symm ▸ hlt2))
    let q'_H : H.Walk y_h x_h := q'.mapLe hH₀_le
    have hq'_path : q'_H.IsPath := q.bypass_isPath.mapLe hH₀_le
    have hnot_edge : s(x_h, y_h) ∉ q'_H.edges := by
      intro hmem
      have hmem' : s(x_h, y_h) ∈ q'.edges := by
        simpa [q'_H, Walk.mapLe, Walk.edges_map] using hmem
      have hadj0 : H₀.Adj x_h y_h :=
        (SimpleGraph.mem_edgeSet ..).1 (q'.edges_subset_edgeSet hmem')
      rw [SimpleGraph.deleteEdges_adj] at hadj0
      exact hadj0.2 (Set.mem_singleton _)
    let cyc : H.Walk x_h x_h := Walk.cons hadj q'_H
    have hcyc : cyc.IsCycle := by
      have hne_nil : cyc ≠ Walk.nil := by simp [cyc]
      have htrail : cyc.IsTrail := by
        rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
        exact ⟨hnot_edge, hq'_path.isTrail.edges_nodup⟩
      have hnodup_tail : cyc.support.tail.Nodup := by
        simpa [cyc, Walk.support_cons] using hq'_path.support_nodup
      exact Walk.IsCycle.mk (Walk.IsCircuit.mk htrail hne_nil) hnodup_tail
    have hle_g : (g : ℕ∞) ≤ cyc.length := hgir.trans hcyc.egirth_le_length
    have hlen_cyc : cyc.length = q'.length + 1 := by simp [cyc, q'_H]
    rw [hlen_cyc] at hle_g
    have := Nat.cast_le.mp hle_g
    omega
  have hdist₁ : ((g - 1 : ℕ) : ℕ∞) ≤ H₁.edist y_l x_h := by
    by_contra hlt
    push Not at hlt
    have hne : H₁.edist y_l x_h ≠ ⊤ := (lt_trans hlt (ENat.natCast_lt_top (g - 1))).ne
    obtain ⟨p, hp⟩ := H₁.exists_walk_of_edist_ne_top hne
    let p' := p.bypass
    have hp'_len : p'.length < g - 1 :=
      p.length_bypass_le_length.trans_lt (Nat.cast_lt.mp (hp.symm ▸ hlt))
    by_cases he : s(x_l, y_h) ∈ p'.edges
    · rcases trail_split_sup_edge p' p.bypass_isPath.isTrail he with hL | hR
      · have hle_len : ((g - 1 : ℕ) : ℕ∞) ≤ p'.length :=
          hdist_yh_xh.trans (le_add_left le_rfl |>.trans hL)
        have := Nat.cast_le.mp hle_len
        omega
      · have hle_len : ((g - 1 : ℕ) : ℕ∞) ≤ p'.length :=
          (h1.trans (hdist_mono x_l x_h)).trans (le_add_left le_rfl |>.trans hR)
        have := Nat.cast_le.mp hle_len
        omega
    · have hle_len : ((g - 1 : ℕ) : ℕ∞) ≤ p'.length :=
        (h3.trans (hdist_mono y_l x_h)).trans (edist_le_of_not_mem_edges_sup_edge p' he)
      have := Nat.cast_le.mp hle_len
      omega
  exact le_egirth_sup_edge hgir₁ hdist₁

/-! ### Degree accounting and inductive augmentation on `Fin m ⊕ Fin m` -/

private lemma degree_sup_edge_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ H.Adj u v) :
    ∀ x : V,
      @SimpleGraph.degree V (H ⊔ SimpleGraph.edge u v) x
        (@Subtype.fintype V _ (fun _ => Classical.dec _) _) =
      H.degree x + if x = u ∨ x = v then 1 else 0 := by
  classical
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hxu : x = u
  · subst hxu
    have hnot : v ∉ H.neighborFinset x := by simp [SimpleGraph.mem_neighborFinset, hnadj]
    have heq : @SimpleGraph.neighborFinset V (H ⊔ SimpleGraph.edge x v) x
        (@Subtype.fintype V _ (fun _ => Classical.dec _) _) =
        insert v (H.neighborFinset x) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, SimpleGraph.adj_edge,
        Finset.mem_insert, Sym2.eq_iff]
      constructor
      · rintro (hH | ⟨⟨_, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
        · exact Or.inr hH
        · exact Or.inl rfl
        · exact absurd rfl hne
      · rintro (rfl | hH)
        · exact Or.inr ⟨by simp, huv⟩
        · exact Or.inl hH
    rw [heq, Finset.card_insert_of_notMem hnot]
    simp
  · by_cases hxv : x = v
    · subst hxv
      have hnadj' : ¬ H.Adj x u := fun h => hnadj h.symm
      have hnot : u ∉ H.neighborFinset x := by simp [SimpleGraph.mem_neighborFinset, hnadj']
      have heq : @SimpleGraph.neighborFinset V (H ⊔ SimpleGraph.edge u x) x
          (@Subtype.fintype V _ (fun _ => Classical.dec _) _) =
          insert u (H.neighborFinset x) := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, SimpleGraph.adj_edge,
          Finset.mem_insert, Sym2.eq_iff]
        constructor
        · rintro (hH | ⟨⟨h1, _⟩ | ⟨h1, _⟩, hne⟩)
          · exact Or.inr hH
          · exact absurd h1.symm hxu
          · exact Or.inl h1.symm
        · rintro (rfl | hH)
          · exact Or.inr ⟨by simp, huv.symm⟩
          · exact Or.inl hH
      rw [heq, Finset.card_insert_of_notMem hnot]
      simp
    · have heq : @SimpleGraph.neighborFinset V (H ⊔ SimpleGraph.edge u v) x
          (@Subtype.fintype V _ (fun _ => Classical.dec _) _) = H.neighborFinset x := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, SimpleGraph.adj_edge,
          Sym2.eq_iff]
        constructor
        · rintro (hH | ⟨⟨h1, _⟩ | ⟨_, h2⟩, _⟩)
          · exact hH
          · exact absurd h1.symm hxu
          · exact absurd h2.symm hxv
        · exact Or.inl
      rw [heq]
      simp [hxu, hxv]

private lemma degree_bipSwap {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {x_l y_l x_h y_h : V}
    (hxl_ne_yl : x_l ≠ y_l) (hxl_ne_xh : x_l ≠ x_h) (hxl_ne_yh : x_l ≠ y_h)
    (hyl_ne_xh : y_l ≠ x_h) (hyl_ne_yh : y_l ≠ y_h)
    (hadj : H.Adj x_h y_h) (hn1 : ¬ H.Adj x_l y_h) (hn2 : ¬ H.Adj y_l x_h) (x : V) :
    @SimpleGraph.degree V (bipSwap H x_l y_l x_h y_h) x
        (@Subtype.fintype V _ (fun _ => Classical.dec _) _) =
      H.degree x + if x = x_l ∨ x = y_l then 1 else 0 := by
  classical
  have hdel : ∀ z : V,
      @SimpleGraph.degree V (H.deleteEdges {s(x_h, y_h)}) z
        (@Subtype.fintype V _ (fun _ => Classical.dec _) _) +
        (if z = x_h ∨ z = y_h then 1 else 0) = H.degree z := by
    intro z
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hzx : z = x_h
    · subst hzx
      have hmem : y_h ∈ H.neighborFinset z := (H.mem_neighborFinset z y_h).2 hadj
      have heq : @SimpleGraph.neighborFinset V (H.deleteEdges {s(z, y_h)}) z
          (@Subtype.fintype V _ (fun _ => Classical.dec _) _) =
          (H.neighborFinset z).erase y_h := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
          Set.mem_singleton_iff, Finset.mem_erase, Sym2.eq_iff]
        constructor
        · rintro ⟨hH, hne⟩
          exact ⟨fun h => hne (Or.inl ⟨trivial, h⟩), hH⟩
        · rintro ⟨hne, hH⟩
          refine ⟨hH, ?_⟩
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact hne h2
          · exact hadj.ne h1
      rw [heq, ite_eq_left (Or.inl rfl), Finset.card_erase_add_one hmem]
    · by_cases hzy : z = y_h
      · subst hzy
        have hmem : x_h ∈ H.neighborFinset z := (H.mem_neighborFinset z x_h).2 hadj.symm
        have heq : @SimpleGraph.neighborFinset V (H.deleteEdges {s(x_h, z)}) z
            (@Subtype.fintype V _ (fun _ => Classical.dec _) _) =
            (H.neighborFinset z).erase x_h := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
            Set.mem_singleton_iff, Finset.mem_erase, Sym2.eq_iff]
          constructor
          · rintro ⟨hH, hne⟩
            exact ⟨fun h => hne (Or.inr ⟨trivial, h⟩), hH⟩
          · rintro ⟨hne, hH⟩
            refine ⟨hH, ?_⟩
            rintro (⟨h1, _⟩ | ⟨_, h2⟩)
            · exact hadj.ne h1.symm
            · exact hne h2
        rw [heq, ite_eq_left (Or.inr rfl), Finset.card_erase_add_one hmem]
      · have heq : @SimpleGraph.neighborFinset V (H.deleteEdges {s(x_h, y_h)}) z
            (@Subtype.fintype V _ (fun _ => Classical.dec _) _) = H.neighborFinset z := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
            Set.mem_singleton_iff, Sym2.eq_iff]
          constructor
          · exact And.left
          · intro hH
            refine ⟨hH, ?_⟩
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hzx h1
            · exact hzy h1
        rw [heq, ite_eq_right (by tauto), add_zero]
  let H₀ := H.deleteEdges {s(x_h, y_h)}
  let H₁ := H₀ ⊔ SimpleGraph.edge x_l y_h
  have hn1' : ¬ H₀.Adj x_l y_h := fun h => hn1 h.1
  have hn2' : ¬ H₁.Adj y_l x_h := by
    rw [SimpleGraph.sup_adj, SimpleGraph.adj_edge]
    rintro (h0 | ⟨hsym, _⟩)
    · exact hn2 h0.1
    · rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxl_ne_yl h1
      · exact hxl_ne_xh h1
  have hd1 := degree_sup_edge_of_not_adj (H := H₀) hxl_ne_yh hn1' x
  have hd2 := degree_sup_edge_of_not_adj (H := H₁) hyl_ne_xh hn2' x
  have hd0 := hdel x
  have hd2' : @SimpleGraph.degree V (bipSwap H x_l y_l x_h y_h) x
      (@Subtype.fintype V _ (fun _ => Classical.dec _) _) =
      H₁.degree x + if x = y_l ∨ x = x_h then 1 else 0 := by
    convert hd2 using 1
    exact degree_congr_fintype _ _ _ _
  have hd1' : H₁.degree x = @SimpleGraph.degree V H₀ x
      (@Subtype.fintype V _ (fun _ => Classical.dec _) _) +
      if x = x_l ∨ x = y_h then 1 else 0 := by
    convert hd1 using 1
    · exact degree_congr_fintype _ _ _ _
    · congr 1
      exact degree_congr_fintype _ _ _ _
  rw [hd2', hd1']
  by_cases h1 : x = x_l
  · subst h1
    simp [hxl_ne_yl, hxl_ne_xh, hxl_ne_yh] at hd0 ⊢
    omega
  · by_cases h2 : x = y_l
    · subst h2
      simp [hxl_ne_yl.symm, hyl_ne_xh, hyl_ne_yh] at hd0 ⊢
      omega
    · by_cases h3 : x = x_h
      · subst h3
        simp [hxl_ne_xh.symm, hyl_ne_xh.symm, hadj.ne] at hd0 ⊢
        omega
      · by_cases h4 : x = y_h
        · subst h4
          simp [hxl_ne_yh.symm, hyl_ne_yh.symm, hadj.ne.symm] at hd0 ⊢
          omega
        · simp [h1, h2, h3, h4] at hd0 ⊢
          omega

private lemma isLeft_ne_of_left_right {m : ℕ} {x y : Fin m ⊕ Fin m}
    (hx : x.isLeft = true) (hy : (!y.isLeft) = true) : x ≠ y := by
  rintro rfl
  rw [hx] at hy
  simp at hy

private lemma augment_bipartite_regular {m k g : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hg : 3 ≤ g)
    (hm : 20 * 4 ^ (g - 2) < m)
    (H₀ : SimpleGraph (Fin m ⊕ Fin m)) [DecidableRel H₀.Adj]
    (hreg₀ : H₀.IsRegularOfDegree k)
    (hcol₀ : IsProperTwoColoring H₀ Sum.isLeft)
    (hgir₀ : (g : ℕ∞) ≤ H₀.egirth) :
    ∃ (H : SimpleGraph (Fin m ⊕ Fin m)) (_ : DecidableRel H.Adj),
      H.IsRegularOfDegree (k + 1) ∧ IsProperTwoColoring H Sum.isLeft ∧ (g : ℕ∞) ≤ H.egirth := by
  classical
  let Left : Finset (Fin m ⊕ Fin m) := Finset.univ.filter fun v => v.isLeft
  let Right : Finset (Fin m ⊕ Fin m) := Finset.univ.filter fun v => !v.isLeft
  have hdisjLR : Disjoint (Left : Set (Fin m ⊕ Fin m)) (Right : Set (Fin m ⊕ Fin m)) := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    have h1 : v.isLeft = true := (Finset.mem_filter.1 hv1).2
    have h2 : (!v.isLeft) = true := (Finset.mem_filter.1 hv2).2
    exact isLeft_ne_of_left_right h1 h2 rfl
  have hLcard : Left.card = m := by
    have : Left = Finset.univ.image Sum.inl := by ext x; cases x <;> simp [Left]
    rw [this, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have hRcard : Right.card = m := by
    have : Right = Finset.univ.image Sum.inr := by ext x; cases x <;> simp [Right]
    rw [this, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
  have mkBip : ∀ (H : SimpleGraph (Fin m ⊕ Fin m)),
      IsProperTwoColoring H Sum.isLeft → H.IsBipartiteWith (Left : Set _) (Right : Set _) := by
    intro H hcol
    refine ⟨hdisjLR, fun {u v} huv => ?_⟩
    have hne := (isProperTwoColoring_iff H Sum.isLeft).1 hcol huv
    cases u <;> cases v <;> simp [Left, Right] at hne ⊢
  have hloop : ∀ (cnt : ℕ) (H : SimpleGraph (Fin m ⊕ Fin m)) [DecidableRel H.Adj],
      IsProperTwoColoring H Sum.isLeft →
      (∀ v, k ≤ H.degree v ∧ H.degree v ≤ k + 1) →
      (g : ℕ∞) ≤ H.egirth →
      (Left.filter fun v => H.degree v = k).card = cnt →
      ∃ (H' : SimpleGraph (Fin m ⊕ Fin m)) (_ : DecidableRel H'.Adj),
        H'.IsRegularOfDegree (k + 1) ∧
          IsProperTwoColoring H' Sum.isLeft ∧ (g : ℕ∞) ≤ H'.egirth := by
    intro cnt
    induction cnt with
    | zero =>
      intro H hdec hcol hdeg hgir hzero
      have hbip := mkBip H hcol
      have hleft_all : ∀ v ∈ Left, H.degree v = k + 1 := by
        intro v hv
        have hnot : v ∉ Left.filter fun w => H.degree w = k := by
          rw [Finset.card_eq_zero.1 hzero]
          simp
        simp only [Finset.mem_filter, hv, true_and] at hnot
        have := hdeg v
        omega
      have hsum_eq : ∑ v ∈ Left, H.degree v = ∑ w ∈ Right, H.degree w :=
        SimpleGraph.isBipartiteWith_sum_degrees_eq hbip
      have hsum_R : ∑ w ∈ Right, H.degree w = m * (k + 1) := by
        rw [← hsum_eq]
        calc ∑ v ∈ Left, H.degree v
            = ∑ _v ∈ Left, (k + 1) := Finset.sum_congr rfl hleft_all
          _ = Left.card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ = m * (k + 1) := by rw [hLcard]
      have hright_all : ∀ w ∈ Right, H.degree w = k + 1 := by
        intro w hw
        by_contra hne
        have hlt : H.degree w < k + 1 := by have := hdeg w; omega
        have hsum_lt : ∑ z ∈ Right, H.degree z < ∑ _z ∈ Right, (k + 1) :=
          Finset.sum_lt_sum (fun z _ => (hdeg z).2) ⟨w, hw, hlt⟩
        rw [Finset.sum_const, smul_eq_mul, hRcard] at hsum_lt
        omega
      refine ⟨H, hdec, fun v => ?_, hcol, hgir⟩
      cases v with
      | inl i => exact hleft_all (Sum.inl i) (by simp [Left])
      | inr j => exact hright_all (Sum.inr j) (by simp [Right])
    | succ cnt ih =>
      intro H hdec hcol hdeg hgir hcnt
      have hbip := mkBip H hcol
      have hX_ne : (Left.filter fun v => H.degree v = k).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨x_l, hx_l⟩ := hX_ne
      obtain ⟨hxl_L, hxl_deg⟩ := Finset.mem_filter.1 hx_l
      have hY_ne : (Right.filter fun w => H.degree w = k).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hright_all : ∀ w ∈ Right, H.degree w = k + 1 := by
          intro w hw
          have hnot : w ∉ Right.filter fun z => H.degree z = k := by rw [hempty]; simp
          simp only [Finset.mem_filter, hw, true_and] at hnot
          have := hdeg w
          omega
        have hsum_R : ∑ w ∈ Right, H.degree w = m * (k + 1) := by
          calc ∑ w ∈ Right, H.degree w
              = ∑ _w ∈ Right, (k + 1) := Finset.sum_congr rfl hright_all
            _ = Right.card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ = m * (k + 1) := by rw [hRcard]
        have hsum_L : ∑ v ∈ Left, H.degree v < m * (k + 1) := by
          have hlt : ∑ v ∈ Left, H.degree v < ∑ _v ∈ Left, (k + 1) :=
            Finset.sum_lt_sum (fun v _ => (hdeg v).2) ⟨x_l, hxl_L, by omega⟩
          rw [Finset.sum_const, smul_eq_mul, hLcard] at hlt
          exact hlt
        have := SimpleGraph.isBipartiteWith_sum_degrees_eq hbip
        omega
      obtain ⟨y_l, hy_l⟩ := hY_ne
      obtain ⟨hyl_R, hyl_deg⟩ := Finset.mem_filter.1 hy_l
      have hxl_isL : x_l.isLeft = true := (Finset.mem_filter.1 hxl_L).2
      have hyl_isR : (!y_l.isLeft) = true := (Finset.mem_filter.1 hyl_R).2
      have hxl_ne_yl : x_l ≠ y_l := isLeft_ne_of_left_right hxl_isL hyl_isR
      by_cases hfar : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l y_l
      · have hnadj : ¬ H.Adj x_l y_l := fun h => by
          have h1 : H.edist x_l y_l = 1 := H.edist_eq_one_iff_adj.2 h
          rw [h1] at hfar
          have := Nat.cast_le.mp hfar
          omega
        let H' := H ⊔ SimpleGraph.edge x_l y_l
        have hcol' : IsProperTwoColoring H' Sum.isLeft := by
          rw [isProperTwoColoring_iff]
          intro u v huv
          rw [SimpleGraph.sup_adj, SimpleGraph.adj_edge] at huv
          rcases huv with hH | ⟨hsym, _⟩
          · exact (isProperTwoColoring_iff H Sum.isLeft).1 hcol hH
          · rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · intro h; rw [hxl_isL] at h; rw [← h] at hyl_isR; simp at hyl_isR
            · intro h; rw [hxl_isL] at h; rw [h] at hyl_isR; simp at hyl_isR
        have hdeg_eq := degree_sup_edge_of_not_adj hxl_ne_yl hnadj
        have hdeg' : ∀ v, k ≤ H'.degree v ∧ H'.degree v ≤ k + 1 := by
          intro v
          have hv : H'.degree v = H.degree v + if v = x_l ∨ v = y_l then 1 else 0 := by
            convert hdeg_eq v using 1
            exact degree_congr_fintype _ _ _ _
          have hdv := hdeg v
          by_cases h1 : v = x_l
          · subst h1; simp at hv; omega
          · by_cases h2 : v = y_l
            · subst h2; simp at hv; omega
            · simp [h1, h2] at hv; omega
        have hgir' : (g : ℕ∞) ≤ H'.egirth := le_egirth_sup_edge hgir hfar
        have hcnt' : (Left.filter fun v => H'.degree v = k).card = cnt := by
          have heq : (Left.filter fun v => H'.degree v = k) =
              (Left.filter fun v => H.degree v = k).erase x_l := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_erase]
            have hv : H'.degree v = H.degree v + if v = x_l ∨ v = y_l then 1 else 0 := by
              convert hdeg_eq v using 1
              exact degree_congr_fintype _ _ _ _
            constructor
            · rintro ⟨hvL, hvk⟩
              have hv_ne_yl : v ≠ y_l := isLeft_ne_of_left_right (Finset.mem_filter.1 hvL).2 hyl_isR
              by_cases hv_xl : v = x_l
              · subst hv_xl; simp at hv; omega
              · simp [hv_xl, hv_ne_yl] at hv
                exact ⟨hv_xl, hvL, by omega⟩
            · rintro ⟨hv_xl, hvL, hvk⟩
              have hv_ne_yl : v ≠ y_l := isLeft_ne_of_left_right (Finset.mem_filter.1 hvL).2 hyl_isR
              simp [hv_xl, hv_ne_yl] at hv
              exact ⟨hvL, by omega⟩
          rw [heq, Finset.card_erase_of_mem hx_l, hcnt, Nat.add_sub_cancel]
        exact ih H' hcol' hdeg' hgir' hcnt'
      · let B := ballFinset H x_l (g - 2) ∪ ballFinset H y_l (g - 2)
        have hmax5 : ∀ v, H.degree v ≤ 5 := fun v => by have := (hdeg v).2; omega
        have hB_card : B.card ≤ 4 * 4 ^ (g - 2) := by
          have h1 := card_ball_le_pow_of_deg_le_five (v₀ := x_l) hmax5 (g - 2)
          have h2 := card_ball_le_pow_of_deg_le_five (v₀ := y_l) hmax5 (g - 2)
          have hu := Finset.card_union_le (ballFinset H x_l (g - 2)) (ballFinset H y_l (g - 2))
          dsimp only [B]
          omega
        let badEdges := H.edgeFinset.filter fun e => ∃ w ∈ B, w ∈ e
        have hbad_le : badEdges.card ≤ 20 * 4 ^ (g - 2) := by
          have hsub : badEdges ⊆ B.biUnion fun w => H.incidenceFinset w := by
            intro e he
            obtain ⟨heE, w, hwB, hwe⟩ := Finset.mem_filter.1 he
            exact Finset.mem_biUnion.2 ⟨w, hwB,
              H.mem_incidenceFinset.2 ⟨H.mem_edgeFinset.1 heE, hwe⟩⟩
          calc badEdges.card
              ≤ (B.biUnion fun w => H.incidenceFinset w).card := Finset.card_le_card hsub
            _ ≤ ∑ w ∈ B, (H.incidenceFinset w).card := Finset.card_biUnion_le
            _ = ∑ w ∈ B, H.degree w :=
                Finset.sum_congr rfl fun w _ => H.card_incidenceFinset_eq_degree w
            _ ≤ ∑ _w ∈ B, 5 := Finset.sum_le_sum fun w _ => hmax5 w
            _ = B.card * 5 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 20 * 4 ^ (g - 2) := by omega
        have hedge_ge : m ≤ H.edgeFinset.card := by
          have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip
          calc m = m * 1 := (mul_one m).symm
            _ = Left.card * 1 := by rw [hLcard]
            _ = ∑ _v ∈ Left, 1 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ v ∈ Left, H.degree v :=
                Finset.sum_le_sum fun v _ => by have := (hdeg v).1; omega
            _ = H.edgeFinset.card := hsum
        have hgood_ne : (H.edgeFinset \ badEdges).Nonempty := by
          have hlt : badEdges.card < H.edgeFinset.card := by omega
          exact Finset.sdiff_nonempty.2 fun hsub => not_lt.2 (Finset.card_le_card hsub) hlt
        obtain ⟨e, he_sdiff⟩ := hgood_ne
        obtain ⟨heE, he_not_bad⟩ := Finset.mem_sdiff.1 he_sdiff
        have hex_xy : ∃ x_h y_h : Fin m ⊕ Fin m,
            x_h ∈ Left ∧ y_h ∈ Right ∧ e = s(x_h, y_h) ∧ H.Adj x_h y_h := by
          induction e using Sym2.ind with
          | _ a b =>
            have hab : H.Adj a b := H.mem_edgeFinset.1 heE
            rcases hbip.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact ⟨a, b, ha, hb, rfl, hab⟩
            · exact ⟨b, a, hb, ha, Sym2.eq_swap, hab.symm⟩
        obtain ⟨x_h, y_h, hxh_L, hyh_R, rfl, hadj⟩ := hex_xy
        have hxh_isL : x_h.isLeft = true := (Finset.mem_filter.1 hxh_L).2
        have hyh_isR : (!y_h.isLeft) = true := (Finset.mem_filter.1 hyh_R).2
        have hnotB : ∀ w, w ∈ s(x_h, y_h) → w ∉ B := fun w hw hwB =>
          he_not_bad (Finset.mem_filter.2 ⟨heE, w, hwB, hw⟩)
        have hxh_notB : x_h ∉ B := hnotB x_h (Sym2.mem_mk_left x_h y_h)
        have hyh_notB : y_h ∉ B := hnotB y_h (Sym2.mem_mk_right x_h y_h)
        have hdist_ge : ∀ z w, w ∉ ballFinset H z (g - 2) → ((g - 1 : ℕ) : ℕ∞) ≤ H.edist z w := by
          intro z w hw
          rw [mem_ballFinset, not_le] at hw
          have h1 : ((g - 2 : ℕ) : ℕ∞) + 1 ≤ H.edist z w := Order.add_one_le_of_lt hw
          have heq : ((g - 2 : ℕ) : ℕ∞) + 1 = ((g - 1 : ℕ) : ℕ∞) := by norm_cast; omega
          rwa [heq] at h1
        have h1 : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l x_h :=
          hdist_ge x_l x_h fun h => hxh_notB (Finset.mem_union_left _ h)
        have h2 : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist x_l y_h :=
          hdist_ge x_l y_h fun h => hyh_notB (Finset.mem_union_left _ h)
        have h3 : ((g - 1 : ℕ) : ℕ∞) ≤ H.edist y_l x_h :=
          hdist_ge y_l x_h fun h => hxh_notB (Finset.mem_union_right _ h)
        have hxl_ne_xh : x_l ≠ x_h :=
          fun h => hxh_notB (Finset.mem_union_left _ (h ▸ self_mem_ballFinset H x_l _))
        have hyl_ne_yh : y_l ≠ y_h :=
          fun h => hyh_notB (Finset.mem_union_right _ (h ▸ self_mem_ballFinset H y_l _))
        have hxl_ne_yh : x_l ≠ y_h := isLeft_ne_of_left_right hxl_isL hyh_isR
        have hyl_ne_xh : y_l ≠ x_h := (isLeft_ne_of_left_right hxh_isL hyl_isR).symm
        have hn1 : ¬ H.Adj x_l y_h := fun h => by
          have := H.edist_eq_one_iff_adj.2 h; rw [this] at h2; have := Nat.cast_le.mp h2; omega
        have hn2 : ¬ H.Adj y_l x_h := fun h => by
          have := H.edist_eq_one_iff_adj.2 h; rw [this] at h3; have := Nat.cast_le.mp h3; omega
        let H' := bipSwap H x_l y_l x_h y_h
        have hcol' : IsProperTwoColoring H' Sum.isLeft := by
          rw [isProperTwoColoring_iff]
          intro u v huv
          simp only [H', bipSwap, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
            SimpleGraph.adj_edge] at huv
          rcases huv with (⟨hH, _⟩ | ⟨hsym, _⟩) | ⟨hsym, _⟩
          · exact (isProperTwoColoring_iff H Sum.isLeft).1 hcol hH
          · rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · intro h; rw [hxl_isL] at h; rw [← h] at hyh_isR; simp at hyh_isR
            · intro h; rw [hxl_isL] at h; rw [h] at hyh_isR; simp at hyh_isR
          · rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · intro h; rw [hxh_isL] at h; rw [h] at hyl_isR; simp at hyl_isR
            · intro h; rw [hxh_isL] at h; rw [← h] at hyl_isR; simp at hyl_isR
        have hdeg_eq :=
          degree_bipSwap hxl_ne_yl hxl_ne_xh hxl_ne_yh hyl_ne_xh hyl_ne_yh hadj hn1 hn2
        have hdeg' : ∀ v, k ≤ H'.degree v ∧ H'.degree v ≤ k + 1 := by
          intro v
          have hv : H'.degree v = H.degree v + if v = x_l ∨ v = y_l then 1 else 0 := by
            convert hdeg_eq v using 1
            exact degree_congr_fintype _ _ _ _
          have hdv := hdeg v
          by_cases ha : v = x_l
          · subst ha; simp at hv; omega
          · by_cases hb : v = y_l
            · subst hb; simp at hv; omega
            · simp [ha, hb] at hv; omega
        have hgir' : (g : ℕ∞) ≤ H'.egirth := le_egirth_bipSwap hgir hadj h1 h2 h3
        have hcnt' : (Left.filter fun v => H'.degree v = k).card = cnt := by
          have heq : (Left.filter fun v => H'.degree v = k) =
              (Left.filter fun v => H.degree v = k).erase x_l := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_erase]
            have hv : H'.degree v = H.degree v + if v = x_l ∨ v = y_l then 1 else 0 := by
              convert hdeg_eq v using 1
              exact degree_congr_fintype _ _ _ _
            constructor
            · rintro ⟨hvL, hvk⟩
              have hv_ne_yl : v ≠ y_l := isLeft_ne_of_left_right (Finset.mem_filter.1 hvL).2 hyl_isR
              by_cases hv_xl : v = x_l
              · subst hv_xl; simp at hv; omega
              · simp [hv_xl, hv_ne_yl] at hv
                exact ⟨hv_xl, hvL, by omega⟩
            · rintro ⟨hv_xl, hvL, hvk⟩
              have hv_ne_yl : v ≠ y_l := isLeft_ne_of_left_right (Finset.mem_filter.1 hvL).2 hyl_isR
              simp [hv_xl, hv_ne_yl] at hv
              exact ⟨hvL, by omega⟩
          rw [heq, Finset.card_erase_of_mem hx_l, hcnt, Nat.add_sub_cancel]
        exact ih H' hcol' hdeg' hgir' hcnt'
  exact hloop (Left.filter fun v => H₀.degree v = k).card H₀ hcol₀
    (fun v => ⟨(hreg₀ v).ge, Nat.le_succ_of_le (hreg₀ v).le⟩) hgir₀ rfl

/-- The `1`-regular perfect matching on `Fin m ⊕ Fin m`, which is properly `Sum.isLeft`-2-colored
and acyclic (hence has extended girth `⊤`). -/
private def matchingGraph (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr j, Sum.inl i => j = i
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

private lemma matchingGraph_props (m : ℕ) :
    ∃ _ : DecidableRel (matchingGraph m).Adj,
      (matchingGraph m).IsRegularOfDegree 1 ∧
      IsProperTwoColoring (matchingGraph m) Sum.isLeft ∧
      (matchingGraph m).IsAcyclic := by
  classical
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases v with
    | inl i =>
      have heq : (matchingGraph m).neighborFinset (Sum.inl i) = {Sum.inr i} := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        cases w <;> simp [matchingGraph, eq_comm]
      rw [heq, Finset.card_singleton]
    | inr j =>
      have heq : (matchingGraph m).neighborFinset (Sum.inr j) = {Sum.inl j} := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        cases w <;> simp [matchingGraph, eq_comm]
      rw [heq, Finset.card_singleton]
  · rw [isProperTwoColoring_iff]
    rintro (i | j) (i' | j') h <;> simp [matchingGraph] at h ⊢
  · rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro a c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ b _ hab q =>
      cases q with
      | nil => exact hab.ne rfl
      | @cons _ d _ hbd q' =>
        have had : a = d := by
          cases a <;> cases b <;> cases d <;> simp [matchingGraph] at hab hbd <;> simp_all
        subst had
        have hnodup := hc.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, Sym2.eq_swap, true_or,
          not_true_eq_false, false_and] at hnodup

/-- Existence of a `5`-regular properly `Sum.isLeft`-2-colored graph on `Fin m ⊕ Fin m` with
extended girth at least `g`, whenever `3 ≤ g` and `20 * 4 ^ (g - 2) < m`. -/
theorem exists_fiveRegular_bipartite_le_egirth {g m : ℕ} (hg : 3 ≤ g)
    (hm : 20 * 4 ^ (g - 2) < m) :
    ∃ (G : SimpleGraph (Fin m ⊕ Fin m)) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 5 ∧ IsProperTwoColoring G Sum.isLeft ∧ (g : ℕ∞) ≤ G.egirth := by
  obtain ⟨_, hreg1, hcol1, hacyc1⟩ := matchingGraph_props m
  have hgir1 : (g : ℕ∞) ≤ (matchingGraph m).egirth := by
    rw [SimpleGraph.egirth_eq_top.2 hacyc1]
    exact le_top
  obtain ⟨G₂, _, hreg2, hcol2, hgir2⟩ :=
    augment_bipartite_regular (by omega : 1 ≤ 1) (by omega) hg hm (matchingGraph m)
      hreg1 hcol1 hgir1
  obtain ⟨G₃, _, hreg3, hcol3, hgir3⟩ :=
    augment_bipartite_regular (by omega : 1 ≤ 2) (by omega) hg hm G₂ hreg2 hcol2 hgir2
  obtain ⟨G₄, _, hreg4, hcol4, hgir4⟩ :=
    augment_bipartite_regular (by omega : 1 ≤ 3) (by omega) hg hm G₃ hreg3 hcol3 hgir3
  exact augment_bipartite_regular (by omega : 1 ≤ 4) (by omega) hg hm G₄ hreg4 hcol4 hgir4

end Papers.arxiv_2108_02655
