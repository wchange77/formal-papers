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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2108_02655.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2108_02655.GlobalOrient
import Papers.arxiv_2108_02655.HighGirth

/-!
# $\Omega(\log n)$ Lower Bounds for Sinkless Orientation in Supported LOCAL and LOCAL (Section 2)

This module formalizes Section 2 (`main.tex:161-253`) and Theorem 1 (``,
`main.tex:123-125`) of Alkida Balliu et al., *Sinkless Orientation Made Simple*
(`arXiv:2108.02655`).

## Formalization note on Lemma 1 (``, `main.tex:189-192`)

In `main.tex:189-192, 206`, Lemma 1 assumes `0 < T < g / 2` and asserts
`B(v, T) ∩ B(v', T) = B(u, T - 1)`. Because bipartite graphs have even girth `g = 2k`,
`T = g / 2 - 1` satisfies `0 < T < g / 2` yet `2 * T + 2 = g`, allowing opposite vertices of a
`g`-cycle to lie in `B(v, T) ∩ B(v', T) \ B(u, T - 1)`. On `K_{5,5}` (5-regular, bipartite,
`g = 4`, `T = 1 < 4 / 2`), every black vertex's radius-1 neighborhood covers all edges of
`K_{5,5}`, so a locality-1 bipartite supported `LOCAL` algorithm exists
(`exists_bipartite_locality_one_completeBipartite_five`) while no locality-0 algorithm exists
(`lemma_re_literal_bound_counterexample`). Tightening the hypothesis to `2 * T + 2 < g`
(equivalently `T < g / 2 - 1`) repairs Lemma 1 sharply (`round_elimination`) and yields the
unconditional $\Omega(\log n)$ lower bounds in Theorems 1 and 3.

## Main results

- `Papers.arxiv_2108_02655.round_elimination`: repaired round elimination step
  (``, `main.tex:189-192`) for `0 < T` and `(2 * T + 2 : ℕ∞) < G.egirth`.
- `Papers.arxiv_2108_02655.no_zero_locality_bipartite`: no locality-0 bipartite supported
  `LOCAL` algorithm solves sinkless orientation on a nonempty 5-regular bipartite graph
  (``, `main.tex:224-226`).
- `Papers.arxiv_2108_02655.lemma_re_literal_bound_counterexample`: concrete counterexample on
  `K_{5,5}` (`g = 4, T = 1`) to the literal `0 < T < g / 2` bound in Lemma 1.
- `Papers.arxiv_2108_02655.supported_local_lower_bound_explicit`,
  `Papers.arxiv_2108_02655.supported_local_lower_bound`: Theorem 3 (``,
  `main.tex:236-238`), $\Omega(\log n)$ lower bound in deterministic supported `LOCAL`.
- `Papers.arxiv_2108_02655.local_lower_bound_explicit`,
  `Papers.arxiv_2108_02655.local_lower_bound`: Theorem 1 (``,
  `main.tex:123-125`), $\Omega(\log n)$ lower bound in deterministic `LOCAL`.
-/

public section

namespace Papers.arxiv_2108_02655

open SimpleGraph

/-! ### Bipartite walk parity and ball-edge intersection -/

private lemma twoColoring_walk_parity {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProperTwoColoring G c) {u v : V} (p : G.Walk u v) :
    c v = if p.length % 2 = 0 then c u else !c u := by
  induction p with
  | nil => simp
  | @cons a b w hab q ih =>
    have hcb : c b = !c a := by
      have hne := (isProperTwoColoring_iff G c).1 hc hab
      cases ha : c a <;> cases hb : c b <;> simp_all
    rw [ih, hcb, Walk.length_cons]
    by_cases he : q.length % 2 = 0
    · have hodd : (q.length + 1) % 2 ≠ 0 := by omega
      simp [he, hodd]
    · have heven : (q.length + 1) % 2 = 0 := by omega
      simp [he, heven]

private lemma walk_parity_diff_of_same_start_adj_end {V : Type*} {G : SimpleGraph V}
    {c : V → Bool} (hc : IsProperTwoColoring G c) {v₁ v₂ x y : V}
    (hv : c v₁ = c v₂) (hxy : G.Adj x y) (p : G.Walk v₁ x) (q : G.Walk v₂ y) :
    p.length % 2 ≠ q.length % 2 := by
  have hp := twoColoring_walk_parity hc p
  have hq := twoColoring_walk_parity hc q
  have hne : c x ≠ c y := (isProperTwoColoring_iff G c).1 hc hxy
  intro hmod
  apply hne
  rw [hp, hq, hv, hmod]

private lemma cycle_of_path_avoiding {V : Type*} {G : SimpleGraph V} {u v₁ v₂ : V}
    (huv₁ : G.Adj u v₁) (huv₂ : G.Adj u v₂) (hne : v₁ ≠ v₂)
    (r : G.Walk v₁ v₂) (hr : r.IsPath) (hu : u ∉ r.support) :
    ∃ w : G.Walk u u, w.IsCycle ∧ w.length = r.length + 2 := by
  let w : G.Walk u u := Walk.cons huv₁ (r.concat huv₂.symm)
  have hlen : w.length = r.length + 2 := by
    simp only [w, Walk.length_cons, Walk.length_concat]
  have hr_pos : 1 ≤ r.length := by
    cases r with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hsupp_tail : w.support.tail = r.support ++ [u] := by
    simp only [w, Walk.support_cons, List.tail_cons, Walk.support_concat]
  have hnodup_tail : w.support.tail.Nodup := by
    rw [hsupp_tail, List.nodup_append]
    refine ⟨hr.support_nodup, List.nodup_singleton u, fun x hx y hy => ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy
    rintro rfl
    exact hu hx
  have hne_nil : w ≠ Walk.nil := by
    intro h
    have := congrArg Walk.length h
    rw [hlen, Walk.length_nil] at this
    omega
  have htrail : w.IsTrail := by
    rw [Walk.isTrail_def]
    simp only [w, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append]
    have hnot_r : ∀ e ∈ r.edges, u ∉ e := fun e he hu_e => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      rcases Sym2.mem_iff.1 hu_e with rfl | rfl
      · exact hu (Walk.dart_fst_mem_support_of_mem_darts r hd)
      · exact hu (Walk.dart_snd_mem_support_of_mem_darts r hd)
    have hnodup_cat : (r.edges ++ [s(v₂, u)]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hr.isTrail.edges_nodup, List.nodup_singleton _, fun e he e' he' => ?_⟩
      simp only [List.mem_singleton] at he'
      subst he'
      intro heq
      exact hnot_r e he (heq ▸ Sym2.mem_mk_right v₂ u)
    rw [List.nodup_cons]
    refine ⟨?_, hnodup_cat⟩
    intro hmem
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem_r | heq
    · exact hnot_r s(u, v₁) hmem_r (Sym2.mem_mk_left u v₁)
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hu_eq, _⟩ | ⟨_, hv_eq⟩
      · exact huv₂.ne hu_eq
      · exact hne hv_eq
  have hcyc : w.IsCycle := by
    refine Walk.IsCycle.mk ?_ hnodup_tail
    exact Walk.IsCircuit.mk htrail hne_nil
  exact ⟨w, hcyc, hlen⟩

/-- In a bipartite graph with `(2 * T + 2 : ℕ∞) < G.egirth` and `0 < T`, for any node `u` and
distinct neighbors `v₁, v₂` of `u`, any edge of `G` incident to both `B_G(v₁, T)` and
`B_G(v₂, T)` is already incident to `B_G(u, T - 1)`. -/
theorem inter_ballEdges_subset_of_lt_egirth {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProperTwoColoring G c) {T : ℕ} (hT : 0 < T) (hg : ((2 * T + 2 : ℕ) : ℕ∞) < G.egirth)
    {u v₁ v₂ x y : V} (huv₁ : G.Adj u v₁) (huv₂ : G.Adj u v₂) (hne : v₁ ≠ v₂) (hxy : G.Adj x y)
    (h₁ : G.edist v₁ x ≤ T ∨ G.edist v₁ y ≤ T) (h₂ : G.edist v₂ x ≤ T ∨ G.edist v₂ y ≤ T) :
    G.edist u x ≤ (T - 1 : ℕ) ∨ G.edist u y ≤ (T - 1 : ℕ) := by
  classical
  have hcv : c v₁ = c v₂ := by
    have h1 := (isProperTwoColoring_iff G c).1 hc huv₁
    have h2 := (isProperTwoColoring_iff G c).1 hc huv₂
    cases hu : c u <;> cases hv1 : c v₁ <;> cases hv2 : c v₂ <;> simp_all
  have hdrop : ∀ {v z : V} (huv : G.Adj u v) (p : G.Walk v z),
      p.length ≤ T → u ∈ p.support → G.edist u z ≤ (T - 1 : ℕ) := by
    intro v z huv p hplen hu_mem
    have hsplit := p.take_spec hu_mem
    have hlen_sum : (p.takeUntil u hu_mem).length + (p.dropUntil u hu_mem).length = p.length := by
      rw [← Walk.length_append, hsplit]
    have htake_pos : 1 ≤ (p.takeUntil u hu_mem).length := by
      cases htk : p.takeUntil u hu_mem with
      | nil => exact absurd rfl huv.ne
      | cons _ _ => simp
    have hdrop_le : (p.dropUntil u hu_mem).length ≤ T - 1 := by omega
    exact (G.edist_le (p.dropUntil u hu_mem)).trans (Nat.cast_le.mpr hdrop_le)
  have hno_walk : ∀ (r : G.Walk v₁ v₂), r.length ≤ 2 * T → u ∉ r.support → False := by
    intro r hrlen hu_not
    let r' := r.bypass
    have hr'_len : r'.length ≤ 2 * T := (r.length_bypass_le_length).trans hrlen
    have hu_not' : u ∉ r'.support := fun h => hu_not (r.support_bypass_subset_support h)
    obtain ⟨w, hcyc, hwlen⟩ := cycle_of_path_avoiding huv₁ huv₂ hne r' r.bypass_isPath hu_not'
    have hle : G.egirth ≤ ((2 * T + 2 : ℕ) : ℕ∞) :=
      hcyc.egirth_le_length.trans (by rw [hwlen]; exact Nat.cast_le.mpr (by omega))
    exact not_lt.2 hle hg
  have hget : ∀ {v z : V}, G.edist v z ≤ T → ∃ p : G.Walk v z, p.length ≤ T := by
    intro v z hle
    have hne_top : G.edist v z ≠ ⊤ := (hle.trans_lt (ENat.natCast_lt_top T)).ne
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
    exact ⟨p, Nat.cast_le.mp (hp.symm ▸ hle)⟩
  rcases h₁ with hx₁ | hy₁ <;> rcases h₂ with hx₂ | hy₂
  · obtain ⟨p, hp⟩ := hget hx₁
    obtain ⟨q, hq⟩ := hget hx₂
    by_cases hup : u ∈ p.support
    · exact Or.inl (hdrop huv₁ p hp hup)
    · by_cases huq : u ∈ q.support
      · exact Or.inl (hdrop huv₂ q hq huq)
      · exfalso
        refine hno_walk (p.append q.reverse)
          (by simp only [Walk.length_append, Walk.length_reverse]; omega) ?_
        intro hmem
        rcases (Walk.mem_support_append_iff p q.reverse).1 hmem with h1 | h2
        · exact hup h1
        · exact huq (by simpa [Walk.support_reverse] using h2)
  · obtain ⟨p, hp⟩ := hget hx₁
    obtain ⟨q, hq⟩ := hget hy₂
    by_cases hup : u ∈ p.support
    · exact Or.inl (hdrop huv₁ p hp hup)
    · by_cases huq : u ∈ q.support
      · exact Or.inr (hdrop huv₂ q hq huq)
      · exfalso
        have hpar := walk_parity_diff_of_same_start_adj_end hc hcv hxy p q
        have hsum : p.length + 1 + q.length ≤ 2 * T := by omega
        refine hno_walk (p.append (Walk.cons hxy q.reverse))
          (by simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse]; omega) ?_
        intro hmem
        rcases (Walk.mem_support_append_iff p (Walk.cons hxy q.reverse)).1 hmem with h1 | h2
        · exact hup h1
        · simp only [Walk.support_cons, List.mem_cons] at h2
          rcases h2 with rfl | h2'
          · exact hup (Walk.end_mem_support p)
          · exact huq (by simpa [Walk.support_reverse] using h2')
  · obtain ⟨p, hp⟩ := hget hy₁
    obtain ⟨q, hq⟩ := hget hx₂
    by_cases hup : u ∈ p.support
    · exact Or.inr (hdrop huv₁ p hp hup)
    · by_cases huq : u ∈ q.support
      · exact Or.inl (hdrop huv₂ q hq huq)
      · exfalso
        have hpar := walk_parity_diff_of_same_start_adj_end hc hcv hxy.symm p q
        have hsum : p.length + 1 + q.length ≤ 2 * T := by omega
        refine hno_walk (p.append (Walk.cons hxy.symm q.reverse))
          (by simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse]; omega) ?_
        intro hmem
        rcases (Walk.mem_support_append_iff p (Walk.cons hxy.symm q.reverse)).1 hmem with h1 | h2
        · exact hup h1
        · simp only [Walk.support_cons, List.mem_cons] at h2
          rcases h2 with rfl | h2'
          · exact hup (Walk.end_mem_support p)
          · exact huq (by simpa [Walk.support_reverse] using h2')
  · obtain ⟨p, hp⟩ := hget hy₁
    obtain ⟨q, hq⟩ := hget hy₂
    by_cases hup : u ∈ p.support
    · exact Or.inr (hdrop huv₁ p hp hup)
    · by_cases huq : u ∈ q.support
      · exact Or.inr (hdrop huv₂ q hq huq)
      · exfalso
        refine hno_walk (p.append q.reverse)
          (by simp only [Walk.length_append, Walk.length_reverse]; omega) ?_
        intro hmem
        rcases (Walk.mem_support_append_iff p q.reverse).1 hmem with h1 | h2
        · exact hup h1
        · exact huq (by simpa [Walk.support_reverse] using h2)

/-! ### Step One: Round Elimination (``, `main.tex:189-220`) -/

/-- **Lemma 1 (Repaired, ``, `main.tex:189-192`)**:
Let `G` be a bipartite graph with proper 2-coloring `c`, and let `0 < T` with
`(2 * T + 2 : ℕ∞) < G.egirth` (sharpening the literal `T < g / 2` bound of `main.tex:191`, which
is refuted on `K_{5,5}` below). If there is a bipartite supported `LOCAL` algorithm solving
sinkless orientation on `G` with locality `T`, then there is one with locality `T - 1`. -/
theorem round_elimination {V : Type*} [Fintype V] {G : SimpleGraph V} {c : V → Bool}
    (hc : IsProperTwoColoring G c) {T : ℕ} (hT : 0 < T) (hg : ((2 * T + 2 : ℕ) : ℕ∞) < G.egirth)
    (A : BipartiteSupportedAlgorithm G) (hloc : A.locality = T)
    (hsol : SolvesBipartiteSinkless G c A) :
    ∃ A' : BipartiteSupportedAlgorithm G, A'.locality = T - 1 ∧ SolvesBipartiteSinkless G c A' := by
  classical
  let A' : BipartiteSupportedAlgorithm G :=
    { locality := T - 1
      active := !A.active
      run := fun H _ u v =>
        if ∃ H' : SimpleGraph V, ∃ hH' : H' ≤ G,
            AgreeOnBallEdges G u (T - 1) H H' ∧ A.run H' hH' v u = .out
        then .in else .out
      local_dep := fun H₁ H₂ _ _ u hagree => by
        funext v
        have hiff :
            (∃ H' : SimpleGraph V, ∃ hH' : H' ≤ G,
              AgreeOnBallEdges G u (T - 1) H₁ H' ∧ A.run H' hH' v u = .out) ↔
            (∃ H' : SimpleGraph V, ∃ hH' : H' ≤ G,
              AgreeOnBallEdges G u (T - 1) H₂ H' ∧ A.run H' hH' v u = .out) := by
          constructor <;> rintro ⟨H', hH', ha, hout⟩
          · exact ⟨H', hH', (agreeOnBallEdges_iff ..).2 fun x y hxy =>
              ((agreeOnBallEdges_iff ..).1 hagree x y hxy).symm.trans
                ((agreeOnBallEdges_iff ..).1 ha x y hxy), hout⟩
          · exact ⟨H', hH', (agreeOnBallEdges_iff ..).2 fun x y hxy =>
              ((agreeOnBallEdges_iff ..).1 hagree x y hxy).trans
                ((agreeOnBallEdges_iff ..).1 ha x y hxy), hout⟩
        simp only [hiff] }
  refine ⟨A', rfl, (solvesBipartiteSinkless_iff G c A').2 ?_⟩
  intro H _ hH
  constructor
  · -- Active nodes of A' (passive nodes of A)
    intro u hu_act hdeg_u
    by_contra hno_out
    push Not at hno_out
    have hex_out : ∀ v : V, H.Adj u v →
        ∃ H' : SimpleGraph V, ∃ hH' : H' ≤ G,
          AgreeOnBallEdges G u (T - 1) H H' ∧ A.run H' hH' v u = .out := by
      intro v huv
      have hne_out := hno_out v huv
      by_contra hnone
      apply hne_out
      simp only [A', hnone, ↓reduceIte]
    choose Hv hHv_le hHv_agree hHv_out using hex_out
    let Hstar : SimpleGraph V :=
      { Adj := fun x y =>
          if G.edist u x ≤ (T - 1 : ℕ) ∨ G.edist u y ≤ (T - 1 : ℕ) then H.Adj x y
          else if h : ∃ v : V, H.Adj u v ∧ (G.edist v x ≤ T ∨ G.edist v y ≤ T) then
            (Hv h.choose h.choose_spec.1).Adj x y
          else False
        symm := ⟨fun x y hxy => by
          have hor_comm : (G.edist u x ≤ (T - 1 : ℕ) ∨ G.edist u y ≤ (T - 1 : ℕ)) ↔
              (G.edist u y ≤ (T - 1 : ℕ) ∨ G.edist u x ≤ (T - 1 : ℕ)) := or_comm
          by_cases hball : G.edist u x ≤ (T - 1 : ℕ) ∨ G.edist u y ≤ (T - 1 : ℕ)
          · have hball' : G.edist u y ≤ (T - 1 : ℕ) ∨ G.edist u x ≤ (T - 1 : ℕ) :=
              hor_comm.1 hball
            simp only [hball, ↓reduceIte] at hxy
            simp only [hball', ↓reduceIte]
            exact hxy.symm
          · have hball' : ¬ (G.edist u y ≤ (T - 1 : ℕ) ∨ G.edist u x ≤ (T - 1 : ℕ)) :=
              fun h => hball (hor_comm.2 h)
            simp only [hball, ↓reduceIte] at hxy
            simp only [hball', ↓reduceIte]
            split_ifs at hxy with hex
            have hex' : ∃ v : V, H.Adj u v ∧ (G.edist v y ≤ T ∨ G.edist v x ≤ T) := by
              obtain ⟨v, hv, hdv⟩ := hex
              exact ⟨v, hv, hdv.symm⟩
            simp only [hex', ↓reduceDIte]
            have hGxy : G.Adj x y := hHv_le hex.choose hex.choose_spec.1 hxy
            by_cases hveq : hex.choose = hex'.choose
            · have heq_Hv : ∀ {v₁ v₂ : V} (h₁ : H.Adj u v₁) (h₂ : H.Adj u v₂),
                  v₁ = v₂ → Hv v₁ h₁ = Hv v₂ h₂ := by
                rintro v₁ _ h₁ h₂ rfl; rfl
              rw [← heq_Hv hex.choose_spec.1 hex'.choose_spec.1 hveq]
              exact hxy.symm
            · exfalso
              exact hball (inter_ballEdges_subset_of_lt_egirth hc hT hg
                (hH hex.choose_spec.1) (hH hex'.choose_spec.1) hveq hGxy
                hex.choose_spec.2 hex'.choose_spec.2.symm)⟩
        loopless := ⟨fun x hxx => by
          split_ifs at hxx with hball hex
          · exact H.loopless.irrefl x hxx
          · exact (Hv hex.choose hex.choose_spec.1).loopless.irrefl x hxx⟩ }
    have hHstar_le : Hstar ≤ G := by
      intro x y hxy
      dsimp only [Hstar] at hxy
      split_ifs at hxy with hball hex
      · exact hH hxy
      · exact hHv_le hex.choose hex.choose_spec.1 hxy
    have hstar_inc_u : ∀ v : V, Hstar.Adj v u ↔ H.Adj v u := by
      intro v
      simp [Hstar]
    have hdeg_star : 3 ≤ @SimpleGraph.degree V Hstar u
        (@Subtype.fintype V _ (fun _ => Classical.dec _) _) := by
      have hcard :
          (@SimpleGraph.neighborFinset V Hstar u
            (@Subtype.fintype V _ (fun _ => Classical.dec _) _)).card =
            (H.neighborFinset u).card := by
        congr 1
        ext v
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
          Hstar.adj_comm, H.adj_comm, hstar_inc_u]
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
        at hcard
      omega
    have hagree_v : ∀ (v : V) (huv : H.Adj u v),
        AgreeOnBallEdges G v T Hstar (Hv v huv) := by
      intro v huv
      rw [agreeOnBallEdges_iff]
      intro x y hdv
      dsimp only [Hstar]
      by_cases hball : G.edist u x ≤ (T - 1 : ℕ) ∨ G.edist u y ≤ (T - 1 : ℕ)
      · simp only [hball, ↓reduceIte]
        exact (agreeOnBallEdges_iff ..).1 (hHv_agree v huv) x y hball
      · have hex : ∃ v' : V, H.Adj u v' ∧ (G.edist v' x ≤ T ∨ G.edist v' y ≤ T) := ⟨v, huv, hdv⟩
        simp only [hball, ↓reduceIte, hex, ↓reduceDIte]
        by_cases hveq : hex.choose = v
        · subst hveq
          rfl
        · constructor
          · intro hadj
            exfalso
            have hGxy : G.Adj x y := hHv_le hex.choose hex.choose_spec.1 hadj
            exact hball (inter_ballEdges_subset_of_lt_egirth hc hT hg
              (hH hex.choose_spec.1) (hH huv) hveq hGxy hex.choose_spec.2 hdv)
          · intro hadj
            exfalso
            have hGxy : G.Adj x y := hHv_le v huv hadj
            exact hball (inter_ballEdges_subset_of_lt_egirth hc hT hg
              (hH hex.choose_spec.1) (hH huv) hveq hGxy hex.choose_spec.2 hdv)
    have hu_pas : c u ≠ A.active := by
      have : c u = !A.active := hu_act
      rw [this]
      cases A.active <;> decide
    have hA_star := ((solvesBipartiteSinkless_iff G c A).1 hsol Hstar hHstar_le).2 u hu_pas
      (by convert hdeg_star using 1; exact degree_congr_fintype Hstar u _ _)
    obtain ⟨v, hvu_star, hA_in⟩ := hA_star
    have huv : H.Adj u v := ((hstar_inc_u v).1 hvu_star).symm
    have hrun_eq : A.run Hstar hHstar_le v = A.run (Hv v huv) (hHv_le v huv) v :=
      A.local_dep Hstar (Hv v huv) hHstar_le (hHv_le v huv) v (hloc ▸ hagree_v v huv)
    have hcontra : A.run Hstar hHstar_le v u = .out := by
      rw [congrFun hrun_eq u]
      exact hHv_out v huv
    rw [hA_in] at hcontra
    cases hcontra
  · -- Passive nodes of A' (active nodes of A)
    intro v hv_pas hdeg_v
    have hv_act : c v = A.active := by
      have : c v ≠ !A.active := hv_pas
      cases hv : c v <;> cases ha : A.active <;> simp_all
    obtain ⟨u, hvu, hout⟩ := ((solvesBipartiteSinkless_iff G c A).1 hsol H hH).1 v hv_act hdeg_v
    refine ⟨u, hvu.symm, ?_⟩
    have hex : ∃ H' : SimpleGraph V, ∃ hH' : H' ≤ G,
        AgreeOnBallEdges G u (T - 1) H H' ∧ A.run H' hH' v u = .out :=
      ⟨H, hH, AgreeOnBallEdges.refl G u (T - 1) H, hout⟩
    simp only [A', hex, ↓reduceIte]

/-! ### Step Two: No Locality-0 Algorithm (``, `main.tex:224-232`) -/

/-- **Lemma 2 (``, `main.tex:224-226`)**:
On any nonempty 5-regular bipartite graph `G` with proper 2-coloring `c`, no bipartite supported
`LOCAL` algorithm of locality `0` solves sinkless orientation. -/
theorem no_zero_locality_bipartite {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 5) {c : V → Bool}
    (hc : IsProperTwoColoring G c) (A : BipartiteSupportedAlgorithm G) (hloc : A.locality = 0) :
    ¬ SolvesBipartiteSinkless G c A := by
  classical
  intro hsol
  let Act : Finset V := Finset.univ.filter fun v => c v = A.active
  let Pas : Finset V := Finset.univ.filter fun u => c u ≠ A.active
  have hbip : G.IsBipartiteWith (Act : Set V) (Pas : Set V) := by
    refine ⟨?_, fun {x y} hxy => ?_⟩
    · rw [Set.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_coe, Act, Pas, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hv2 hv1
    · have hne := (isProperTwoColoring_iff G c).1 hc hxy
      simp only [Finset.mem_coe, Act, Pas, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hx : c x <;> cases hy : c y <;> cases ha : A.active <;> simp_all
  have hsum_eq : ∑ v ∈ Act, G.degree v = ∑ u ∈ Pas, G.degree u :=
    SimpleGraph.isBipartiteWith_sum_degrees_eq hbip
  have hcard_eq : Act.card = Pas.card := by
    have h1 : ∑ v ∈ Act, G.degree v = Act.card * 5 := by
      rw [Finset.sum_congr rfl fun v _ => hreg v, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ u ∈ Pas, G.degree u = Pas.card * 5 := by
      rw [Finset.sum_congr rfl fun u _ => hreg u, Finset.sum_const, smul_eq_mul]
    omega
  have hPas_pos : 0 < Pas.card := by
    have hunion : Act ∪ Pas = Finset.univ := by
      ext v
      simp [Act, Pas, em]
    have hcard_univ : 0 < (Finset.univ : Finset V).card := Fintype.card_pos
    have hle : (Finset.univ : Finset V).card ≤ Act.card + Pas.card := by
      rw [← hunion]
      exact Finset.card_union_le Act Pas
    omega
  let canOut (v u : V) : Prop :=
    ∃ H : SimpleGraph V, ∃ hH : H ≤ G, H.Adj v u ∧ A.run H hH v u = .out
  have hact_three : ∀ v ∈ Act, 3 ≤ ((G.neighborFinset v).filter fun u => canOut v u).card := by
    intro v hv
    by_contra hlt
    push Not at hlt
    let Bad := (G.neighborFinset v).filter fun u => ¬ canOut v u
    have hsum_nb : ((G.neighborFinset v).filter fun u => canOut v u).card + Bad.card = 5 := by
      rw [Finset.card_filter_add_card_filter_not,
        SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    have hBad_ge : 3 ≤ Bad.card := by omega
    let H : SimpleGraph V :=
      { Adj := fun x y => (x = v ∧ y ∈ Bad) ∨ (y = v ∧ x ∈ Bad)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun x h => by
          rcases h with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ <;>
          · simp only [Bad, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx
            exact G.loopless.irrefl x hx.1⟩ }
    have hH_le : H ≤ G := by
      intro x y hxy
      rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
      · exact (G.mem_neighborFinset x y).1 (Finset.mem_filter.1 hy).1
      · exact ((G.mem_neighborFinset y x).1 (Finset.mem_filter.1 hx).1).symm
    have hdeg_v : H.degree v = Bad.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext u
      simp only [SimpleGraph.mem_neighborFinset, H]
      constructor
      · rintro (⟨_, hu⟩ | ⟨rfl, hv_bad⟩)
        · exact hu
        · exfalso
          simp only [Bad, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv_bad
          exact G.loopless.irrefl _ hv_bad.1
      · intro hu
        exact Or.inl ⟨trivial, hu⟩
    have hv_act : c v = A.active := (Finset.mem_filter.1 hv).2
    obtain ⟨w, hvw, hout⟩ :=
      ((solvesBipartiteSinkless_iff G c A).1 hsol H hH_le).1 v hv_act (by omega)
    have hw_bad : w ∈ Bad := by
      rcases hvw with ⟨_, hw⟩ | ⟨rfl, hv_bad⟩
      · exact hw
      · exfalso
        simp only [Bad, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hv_bad
        exact G.loopless.irrefl _ hv_bad.1
    exact (Finset.mem_filter.1 hw_bad).2 ⟨H, hH_le, hvw, hout⟩
  have hdouble :
      ∑ v ∈ Act, ((G.neighborFinset v).filter fun u => canOut v u).card =
        ∑ u ∈ Pas, ((G.neighborFinset u).filter fun v => canOut v u).card := by
    have hleft :
        ∑ v ∈ Act, ((G.neighborFinset v).filter fun u => canOut v u).card =
          ∑ v ∈ Act, ∑ u ∈ Pas, if G.Adj v u ∧ canOut v u then 1 else 0 := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hvu, hco⟩
        exact ⟨hbip.mem_of_mem_adj hv hvu, hvu, hco⟩
      · rintro ⟨_, hvu, hco⟩
        exact ⟨hvu, hco⟩
    have hright :
        ∑ u ∈ Pas, ((G.neighborFinset u).filter fun v => canOut v u).card =
          ∑ u ∈ Pas, ∑ v ∈ Act, if G.Adj v u ∧ canOut v u then 1 else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨huv, hco⟩
        exact ⟨hbip.mem_of_mem_adj' hu huv.symm, huv.symm, hco⟩
      · rintro ⟨_, hvu, hco⟩
        exact ⟨hvu.symm, hco⟩
    rw [hleft, hright, Finset.sum_comm]
  have hsum_ge :
      3 * Pas.card ≤ ∑ u ∈ Pas, ((G.neighborFinset u).filter fun v => canOut v u).card := by
    rw [← hdouble, ← hcard_eq]
    calc 3 * Act.card
        = ∑ _v ∈ Act, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ Act, ((G.neighborFinset v).filter fun u => canOut v u).card :=
          Finset.sum_le_sum hact_three
  have hex_u : ∃ u ∈ Pas, 3 ≤ ((G.neighborFinset u).filter fun v => canOut v u).card := by
    by_contra hall
    push Not at hall
    have hlt :
        ∑ u ∈ Pas, ((G.neighborFinset u).filter fun v => canOut v u).card ≤ 2 * Pas.card := by
      calc ∑ u ∈ Pas, ((G.neighborFinset u).filter fun v => canOut v u).card
          ≤ ∑ _u ∈ Pas, 2 := Finset.sum_le_sum fun u hu => Nat.lt_succ_iff.1 (hall u hu)
        _ = 2 * Pas.card := by simp [mul_comm]
    omega
  obtain ⟨u, hu_pas, hS_card⟩ := hex_u
  let S := (G.neighborFinset u).filter fun v => canOut v u
  have hS_act : ∀ v ∈ S, c v = A.active := fun v hv =>
    (Finset.mem_filter.1 (hbip.mem_of_mem_adj' hu_pas
      ((G.mem_neighborFinset u v).1 (Finset.mem_filter.1 hv).1).symm)).2
  have hS_indep : ∀ v₁ ∈ S, ∀ v₂ ∈ S, ¬ G.Adj v₁ v₂ := fun v₁ hv₁ v₂ hv₂ hadj =>
    (isProperTwoColoring_iff G c).1 hc hadj ((hS_act v₁ hv₁).trans (hS_act v₂ hv₂).symm)
  have hex_Hv : ∀ v : V, v ∈ S → ∃ H : SimpleGraph V, ∃ hH : H ≤ G,
      H.Adj v u ∧ A.run H hH v u = .out := fun v hv => (Finset.mem_filter.1 hv).2
  choose Hv hHv_le hHv_adj hHv_out using hex_Hv
  let Hstar : SimpleGraph V :=
    { Adj := fun x y => ∃ (v : V) (hv : v ∈ S), (x = v ∨ y = v) ∧ (Hv v hv).Adj x y
      symm := ⟨fun _ _ ⟨v, hv, hxy, hadj⟩ => ⟨v, hv, hxy.symm, hadj.symm⟩⟩
      loopless := ⟨fun x ⟨v, hv, _, hadj⟩ => (Hv v hv).loopless.irrefl x hadj⟩ }
  have hHstar_le : Hstar ≤ G := fun _ _ ⟨v, hv, _, hadj⟩ => hHv_le v hv hadj
  have hstar_inc_u : ∀ v : V, Hstar.Adj v u ↔ v ∈ S := by
    intro v
    constructor
    · rintro ⟨w, hw, rfl | huw, hadj⟩
      · exact hw
      · exfalso
        have : c u = A.active := huw ▸ hS_act w hw
        exact (Finset.mem_filter.1 hu_pas).2 this
    · intro hv
      exact ⟨v, hv, Or.inl rfl, hHv_adj v hv⟩
  have hdeg_u : Hstar.degree u = S.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    rw [SimpleGraph.mem_neighborFinset, Hstar.adj_comm, hstar_inc_u]
  have hagree_v : ∀ (v : V) (hv : v ∈ S), AgreeOnBallEdges G v 0 Hstar (Hv v hv) := by
    intro v hv
    rw [agreeOnBallEdges_iff]
    intro x y hdv
    have hxy_v : x = v ∨ y = v := by
      rcases hdv with hx | hy
      · exact Or.inl (SimpleGraph.edist_eq_zero_iff.1 (nonpos_iff_eq_zero.1 hx)).symm
      · exact Or.inr (SimpleGraph.edist_eq_zero_iff.1 (nonpos_iff_eq_zero.1 hy)).symm
    constructor
    · rintro ⟨w, hw, hxy_w, hadj⟩
      by_cases hvw : w = v
      · subst hvw
        exact hadj
      · exfalso
        have hGxy : G.Adj x y := hHv_le w hw hadj
        rcases hxy_v with rfl | rfl <;> rcases hxy_w with rfl | rfl
        · exact hvw rfl
        · exact hS_indep x hv y hw hGxy
        · exact hS_indep y hv x hw hGxy.symm
        · exact hvw rfl
    · intro hadj
      exact ⟨v, hv, hxy_v, hadj⟩
  have hu_not_act : c u ≠ A.active := (Finset.mem_filter.1 hu_pas).2
  have hS3 : 3 ≤ S.card := hS_card
  obtain ⟨v, hvu, hA_in⟩ :=
    ((solvesBipartiteSinkless_iff G c A).1 hsol Hstar hHstar_le).2 u hu_not_act (by omega)
  have hvS : v ∈ S := (hstar_inc_u v).1 hvu
  have hrun_eq := A.local_dep Hstar (Hv v hvS) hHstar_le (hHv_le v hvS) v (hloc ▸ hagree_v v hvS)
  have hcontra : A.run Hstar hHstar_le v u = .out := by
    rw [congrFun hrun_eq u]
    exact hHv_out v hvS
  rw [hA_in] at hcontra
  cases hcontra

/-! ### Counterexample to the literal `T < g / 2` bound in Lemma 1 (`main.tex:189-192`) -/

/-- `K_{5,5}` as a `SimpleGraph (Fin 5 ⊕ Fin 5)`. -/
@[expose] def completeBipartiteFive : SimpleGraph (Fin 5 ⊕ Fin 5) :=
  completeBipartiteGraph (Fin 5) (Fin 5)

/-- `K_{5,5}` is 5-regular, properly 2-colored by `Sum.isLeft`, non-acyclic, and has girth `4`. -/
theorem completeBipartiteFive_props :
    ∃ _ : DecidableRel completeBipartiteFive.Adj,
      completeBipartiteFive.IsRegularOfDegree 5 ∧
        IsProperTwoColoring completeBipartiteFive Sum.isLeft ∧
        ¬ completeBipartiteFive.IsAcyclic ∧
        completeBipartiteFive.girth = 4 := by
  classical
  have hreg : completeBipartiteFive.IsRegularOfDegree 5 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    cases v with
    | inl i =>
      have heq : completeBipartiteFive.neighborFinset (Sum.inl i) =
          (Finset.univ : Finset (Fin 5)).image Sum.inr := by
        ext x
        rw [SimpleGraph.mem_neighborFinset]
        cases x <;> simp [completeBipartiteFive]
      rw [heq, Finset.card_image_of_injective _ Sum.inr_injective]
      simp
    | inr j =>
      have heq : completeBipartiteFive.neighborFinset (Sum.inr j) =
          (Finset.univ : Finset (Fin 5)).image Sum.inl := by
        ext x
        rw [SimpleGraph.mem_neighborFinset]
        cases x <;> simp [completeBipartiteFive]
      rw [heq, Finset.card_image_of_injective _ Sum.inl_injective]
      simp
  have hcol : IsProperTwoColoring completeBipartiteFive Sum.isLeft := by
    rw [isProperTwoColoring_iff]
    rintro (i | j) (i' | j') h <;> simp [completeBipartiteFive] at h ⊢
  let c4 : completeBipartiteFive.Walk (Sum.inl 0) (Sum.inl 0) :=
    Walk.cons (v := Sum.inr 0) (by simp [completeBipartiteFive])
      (Walk.cons (v := Sum.inl 1) (by simp [completeBipartiteFive])
        (Walk.cons (v := Sum.inr 1) (by simp [completeBipartiteFive])
          (Walk.cons (v := Sum.inl 0) (by simp [completeBipartiteFive]) Walk.nil)))
  have hc4_cyc : c4.IsCycle := by
    have htrail : c4.IsTrail := by
      rw [Walk.isTrail_def]
      dsimp only [c4]
      decide
    have hne : c4 ≠ Walk.nil := by
      intro h
      have hlen : c4.length = 4 := rfl
      rw [h, Walk.length_nil] at hlen
      omega
    have hnodup : c4.support.tail.Nodup := by
      dsimp only [c4]
      decide
    exact Walk.IsCycle.mk (Walk.IsCircuit.mk htrail hne) hnodup
  have hnotAcyc : ¬ completeBipartiteFive.IsAcyclic :=
    SimpleGraph.not_isAcyclic_iff_exists_isCycle.2 ⟨Sum.inl 0, c4, hc4_cyc⟩
  have hgir_le : completeBipartiteFive.girth ≤ 4 := hc4_cyc.girth_le_length
  have hgir_ge : 4 ≤ completeBipartiteFive.girth := by
    obtain ⟨a, w, hw_cyc, hw_len⟩ := SimpleGraph.exists_girth_eq_length.2 hnotAcyc
    have h3 : 3 ≤ w.length := hw_cyc.three_le_length
    have hpar := twoColoring_walk_parity hcol w
    have heven : w.length % 2 = 0 := by
      by_contra hodd
      simp only [hodd, ↓reduceIte] at hpar
      cases h : (Sum.isLeft a) <;> simp [h] at hpar
    omega
  exact ⟨inferInstance, hreg, hcol, hnotAcyc, le_antisymm hgir_le hgir_ge⟩

/-- On `K_{5,5}`, every edge lies within radius `1` of every black vertex (`Sum.inl i`), so there
exists a locality-`1` bipartite supported `LOCAL` algorithm solving sinkless orientation on
`K_{5,5}`. -/
theorem exists_bipartite_locality_one_completeBipartiteFive :
    ∃ A : BipartiteSupportedAlgorithm completeBipartiteFive,
      A.locality = 1 ∧ SolvesBipartiteSinkless completeBipartiteFive Sum.isLeft A := by
  classical
  let id5 : Fin 5 ⊕ Fin 5 → ℕ := fun x => match x with
    | Sum.inl i => i.val + 1
    | Sum.inr j => j.val + 6
  have hid5 : Function.Injective id5 := by
    rintro (i | j) (i' | j') h <;> simp [id5] at h <;>
      first | exact congrArg _ (Fin.ext (by omega)) | omega
  have hblack_sees_all : ∀ (i : Fin 5) (H₁ H₂ : SimpleGraph (Fin 5 ⊕ Fin 5)),
      H₁ ≤ completeBipartiteFive → H₂ ≤ completeBipartiteFive →
      AgreeOnBallEdges completeBipartiteFive (Sum.inl i) 1 H₁ H₂ → H₁ = H₂ := by
    intro i H₁ H₂ h₁ h₂ hagree
    ext x y
    rcases x with a | b <;> rcases y with c | d
    · have h1 : ¬ H₁.Adj (Sum.inl a) (Sum.inl c) := fun h => by
        have := h₁ h; simp [completeBipartiteFive] at this
      have h2 : ¬ H₂.Adj (Sum.inl a) (Sum.inl c) := fun h => by
        have := h₂ h; simp [completeBipartiteFive] at this
      simp [h1, h2]
    · have hadj : completeBipartiteFive.Adj (Sum.inl i) (Sum.inr d) := by
        simp [completeBipartiteFive]
      exact (agreeOnBallEdges_iff ..).1 hagree _ _
        (Or.inr (by rw [completeBipartiteFive.edist_eq_one_iff_adj.2 hadj]; simp))
    · have hadj : completeBipartiteFive.Adj (Sum.inl i) (Sum.inr b) := by
        simp [completeBipartiteFive]
      exact (agreeOnBallEdges_iff ..).1 hagree _ _
        (Or.inl (by rw [completeBipartiteFive.edist_eq_one_iff_adj.2 hadj]; simp))
    · have h1 : ¬ H₁.Adj (Sum.inr b) (Sum.inr d) := fun h => by
        have := h₁ h; simp [completeBipartiteFive] at this
      have h2 : ¬ H₂.Adj (Sum.inr b) (Sum.inr d) := fun h => by
        have := h₂ h; simp [completeBipartiteFive] at this
      simp [h1, h2]
  let A : BipartiteSupportedAlgorithm completeBipartiteFive :=
    { locality := 1
      active := true
      run := fun H _ v w =>
        match v with
        | Sum.inl _ => globalSinklessOrient H hid5 v (id5 w)
        | Sum.inr _ => .in
      local_dep := fun H₁ H₂ h₁ h₂ v hagree => by
        cases v with
        | inl i =>
          have heq := hblack_sees_all i H₁ H₂ h₁ h₂ hagree
          subst heq
          rfl
        | inr j => rfl }
  refine ⟨A, rfl, (solvesBipartiteSinkless_iff _ _ _).2 ?_⟩
  intro H _ hH
  obtain ⟨hor, hsink⟩ :=
    (isLocalSinklessOrientation_iff H id5 _).1 (globalSinklessOrient_valid H hid5)
  refine ⟨fun v hv hdeg => ?_, fun u hu hdeg => ?_⟩
  · cases v with
    | inl i =>
      obtain ⟨w, hvw, hout⟩ := hsink (Sum.inl i) hdeg
      exact ⟨w, hvw, hout⟩
    | inr j => simp [A] at hv
  · cases u with
    | inl i => simp [A] at hu
    | inr j =>
      obtain ⟨v, huv, hout⟩ := hsink (Sum.inr j) hdeg
      cases v with
      | inl i =>
        have hflip := (isLocalOrientation_iff H id5 _).1 hor (Sum.inl i) (Sum.inr j) huv.symm
        rw [hout, EdgeDir.flip_out] at hflip
        exact ⟨Sum.inl i, huv.symm, hflip⟩
      | inr j' =>
        have := hH huv
        simp [completeBipartiteFive] at this

/-- **Counterexample to the literal `0 < T < g / 2` bound in Lemma 1 (`main.tex:189-192`)**:
On the 5-regular bipartite graph `K_{5,5}` (girth `g = 4`), `T = 1` satisfies `0 < T` and
`2 * T < g` (`T < g / 2`), yet a locality-`1` bipartite supported `LOCAL` algorithm exists while
no locality-`0` algorithm exists. -/
theorem lemma_re_literal_bound_counterexample :
    ∃ (G : SimpleGraph (Fin 5 ⊕ Fin 5)) (_ : DecidableRel G.Adj) (c : Fin 5 ⊕ Fin 5 → Bool)
      (T : ℕ),
      G.IsRegularOfDegree 5 ∧ IsProperTwoColoring G c ∧ ¬ G.IsAcyclic ∧
      0 < T ∧ 2 * T < G.girth ∧ T < G.girth / 2 ∧
      (∃ A : BipartiteSupportedAlgorithm G, A.locality = T ∧ SolvesBipartiteSinkless G c A) ∧
      (∀ A₀ : BipartiteSupportedAlgorithm G,
        A₀.locality = T - 1 → ¬ SolvesBipartiteSinkless G c A₀) := by
  obtain ⟨hdec, hreg, hcol, hnotAcyc, hgir⟩ := completeBipartiteFive_props
  refine ⟨completeBipartiteFive, hdec, Sum.isLeft, 1, hreg, hcol, hnotAcyc,
    by omega, by omega, by omega, exists_bipartite_locality_one_completeBipartiteFive,
    fun A₀ hloc => @no_zero_locality_bipartite _ _ _ _ hdec hreg _ hcol A₀ hloc⟩

/-! ### Putting Things Together: Theorems 3 and 1 (`main.tex:234-253`) -/

/-- Iterated round elimination: any bipartite supported `LOCAL` algorithm solving sinkless
orientation on a nonempty 5-regular bipartite graph `G` with girth `g` has `g ≤ 2 * T + 2`. -/
theorem bipartite_locality_lower_bound {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 5) {c : V → Bool}
    (hc : IsProperTwoColoring G c) {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth)
    (A : BipartiteSupportedAlgorithm G) (hsol : SolvesBipartiteSinkless G c A) :
    g ≤ 2 * A.locality + 2 := by
  suffices h : ∀ (T : ℕ) (A : BipartiteSupportedAlgorithm G),
      A.locality = T → SolvesBipartiteSinkless G c A → g ≤ 2 * T + 2 from
    h A.locality A rfl hsol
  intro T
  induction T with
  | zero =>
    intro A hloc hsol
    exact absurd hsol (no_zero_locality_bipartite hreg hc A hloc)
  | succ T ih =>
    intro A hloc hsol
    by_contra hlt
    push Not at hlt
    have heg : ((2 * (T + 1) + 2 : ℕ) : ℕ∞) < G.egirth :=
      (Nat.cast_lt.mpr hlt).trans_le hg
    obtain ⟨A', hloc', hsol'⟩ := round_elimination hc (Nat.succ_pos T) heg A hloc hsol
    have hle := ih A' (by simpa using hloc') hsol'
    omega

private lemma four_pow_gt_nat_log (m : ℕ) : m < 4 ^ (Nat.log 4 m + 1) :=
  Nat.lt_pow_succ_log_self (by omega) m

/-- Existence of a support graph on `Fin n` (for `n ≥ 1024`) containing a 5-regular bipartite
component of girth at least `Nat.log 4 (n / 2 / 21) + 2`. -/
private lemma exists_high_girth_support_graph {n : ℕ} (hn : 1024 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (m : ℕ) (hm : 2 * m ≤ n) (G₀ : SimpleGraph (Fin (2 * m)))
      (_ : DecidableRel G₀.Adj) (c : Fin (2 * m) → Bool),
      0 < m ∧
      G₀.IsRegularOfDegree 5 ∧
      IsProperTwoColoring G₀ c ∧
      ((Nat.log 4 (n / 2 / 21) + 2 : ℕ) : ℕ∞) ≤ G₀.egirth ∧
      (∀ (x y : Fin (2 * m)), G.Adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ ↔ G₀.Adj x y) ∧
      (∀ (x y : Fin n), G.Adj x y → x.val < 2 * m ∧ y.val < 2 * m) := by
  classical
  let m := n / 2
  have hm_ge : 512 ≤ m := by omega
  have hm_le : 2 * m ≤ n := by omega
  let g := Nat.log 4 (m / 21) + 2
  have hq_ge : 16 ≤ m / 21 := by omega
  have hlog_ge : 2 ≤ Nat.log 4 (m / 21) := Nat.le_log_of_pow_le (by omega) hq_ge
  have hg3 : 3 ≤ g := by omega
  have hpow_le : 4 ^ (g - 2) ≤ m / 21 := by
    simpa [g] using Nat.pow_log_le_self 4 (by omega : m / 21 ≠ 0)
  have hm_bound : 20 * 4 ^ (g - 2) < m := by omega
  obtain ⟨Gsum, _, hreg_sum, hcol_sum, heg_sum⟩ :=
    exists_fiveRegular_bipartite_le_egirth hg3 hm_bound
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
    { toFun := fun x =>
        if hx : x.val < m then Sum.inl ⟨x.val, hx⟩ else Sum.inr ⟨x.val - m, by omega⟩
      invFun := fun s => match s with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr j => ⟨j.val + m, by omega⟩
      left_inv := fun x => by
        dsimp only
        split_ifs with hx
        · exact Fin.ext rfl
        · exact Fin.ext (by dsimp only; omega)
      right_inv := fun s => by
        cases s with
        | inl i => simp [i.isLt]
        | inr j =>
          have hnot : ¬ j.val + m < m := by omega
          simp [hnot] }
  let G₀ : SimpleGraph (Fin (2 * m)) := Gsum.comap e
  let iso : G₀ ≃g Gsum :=
    { toEquiv := e
      map_rel_iff' := Iff.rfl }
  have hreg : G₀.IsRegularOfDegree 5 := by
    intro v
    have hcard : (G₀.neighborFinset v).card = (Gsum.neighborFinset (e v)).card := by
      refine Finset.card_bij (fun w _ => e w)
        (fun w hw => (Gsum.mem_neighborFinset ..).2 ((G₀.mem_neighborFinset ..).1 hw))
        (fun w₁ _ w₂ _ h => e.injective h)
        (fun w hw => ⟨e.symm w, (G₀.mem_neighborFinset ..).2 (by
          change Gsum.Adj (e v) (e (e.symm w))
          simpa using (Gsum.mem_neighborFinset ..).1 hw), e.apply_symm_apply w⟩)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hcard,
      SimpleGraph.card_neighborFinset_eq_degree]
    exact hreg_sum (e v)
  have hc : IsProperTwoColoring G₀ (fun v => (e v).isLeft) := by
    rw [isProperTwoColoring_iff]
    intro u v huv
    exact (isProperTwoColoring_iff Gsum Sum.isLeft).1 hcol_sum huv
  have heg : (g : ℕ∞) ≤ G₀.egirth := by
    rw [iso.egirth_eq]
    exact heg_sum
  let G : SimpleGraph (Fin n) :=
    { Adj := fun x y =>
        if hx : x.val < 2 * m then
          if hy : y.val < 2 * m then G₀.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ else False
        else False
      symm := ⟨fun x y hxy => by
        split_ifs at hxy with hx hy
        simp [hx, hy, hxy.symm]⟩
      loopless := ⟨fun x hxx => by
        split_ifs at hxx with hx
        exact G₀.loopless.irrefl _ hxx⟩ }
  refine ⟨G, m, hm_le, G₀, inferInstance, fun v => (e v).isLeft, by omega, hreg, hc, heg, ?_, ?_⟩
  · intro x y
    simp [G, x.isLt, y.isLt]
  · intro x y hxy
    dsimp only [G] at hxy
    split_ifs at hxy with hx hy
    exact ⟨hx, hy⟩

private lemma restrict_supported_to_component {n m : ℕ} (hm : 2 * m ≤ n)
    {G : SimpleGraph (Fin n)} {G₀ : SimpleGraph (Fin (2 * m))}
    (hadj : ∀ (x y : Fin (2 * m)), G.Adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ ↔ G₀.Adj x y)
    (hiso : ∀ (x y : Fin n), G.Adj x y → x.val < 2 * m ∧ y.val < 2 * m)
    (id : Fin n → ℕ)
    (A : SupportedLocalAlgorithm G (ℕ → EdgeDir))
    (hsol : SolvesSinklessSupported G id A) :
    ∃ A₀ : SupportedLocalAlgorithm G₀ (ℕ → EdgeDir),
      A₀.locality = A.locality ∧
      SolvesSinklessSupported G₀ (fun x => id ⟨x.val, by omega⟩) A₀ := by
  let liftGraph : SimpleGraph (Fin (2 * m)) → SimpleGraph (Fin n) := fun H₀ =>
    { Adj := fun x y =>
        if hx : x.val < 2 * m then
          if hy : y.val < 2 * m then H₀.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ else False
        else False
      symm := ⟨fun x y hxy => by
        split_ifs at hxy with hx hy
        simp [hx, hy, hxy.symm]⟩
      loopless := ⟨fun x hxx => by
        split_ifs at hxx with hx
        exact H₀.loopless.irrefl _ hxx⟩ }
  have hlift_le : ∀ {H₀ : SimpleGraph (Fin (2 * m))}, H₀ ≤ G₀ → liftGraph H₀ ≤ G := by
    intro H₀ hH₀ x y hxy
    dsimp only [liftGraph] at hxy
    split_ifs at hxy with hx hy
    exact (hadj ⟨x.val, hx⟩ ⟨y.val, hy⟩).2 (hH₀ hxy)
  have hedist_lift : ∀ (v x : Fin (2 * m)),
      G.edist ⟨v.val, by omega⟩ ⟨x.val, by omega⟩ = G₀.edist v x := by
    intro v x
    apply le_antisymm
    · by_cases htop : G₀.edist v x = ⊤
      · simp [htop]
      · obtain ⟨p, hp⟩ := G₀.exists_walk_of_edist_ne_top htop
        let emb : G₀ →g G :=
          { toFun := fun z => ⟨z.val, by omega⟩
            map_rel' := fun h => (hadj _ _).2 h }
        exact (G.edist_le (p.map emb)).trans (by simp [hp])
    · by_cases htop : G.edist ⟨v.val, by omega⟩ ⟨x.val, by omega⟩ = ⊤
      · simp [htop]
      · obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top htop
        have hlen_le : ∀ {a b : Fin n} (q : G.Walk a b) (ha : a.val < 2 * m) (hb : b.val < 2 * m),
            G₀.edist ⟨a.val, ha⟩ ⟨b.val, hb⟩ ≤ q.length := by
          intro a b q
          induction q with
          | nil =>
            intro ha hb
            simp
          | @cons a c b hac q' ih =>
            intro ha hb
            have hc : c.val < 2 * m := (hiso a c hac).2
            have hadj0 : G₀.Adj ⟨a.val, ha⟩ ⟨c.val, hc⟩ := (hadj _ _).1 hac
            calc G₀.edist ⟨a.val, ha⟩ ⟨b.val, hb⟩
                ≤ G₀.edist ⟨a.val, ha⟩ ⟨c.val, hc⟩ + G₀.edist ⟨c.val, hc⟩ ⟨b.val, hb⟩ :=
                  G₀.edist_triangle
              _ ≤ 1 + q'.length := add_le_add (by rw [G₀.edist_eq_one_iff_adj.2 hadj0]) (ih hc hb)
              _ = ((q'.length + 1 : ℕ) : ℕ∞) := by norm_cast; omega
        exact (hlen_le p v.isLt x.isLt).trans (by simp [hp])
  let A₀ : SupportedLocalAlgorithm G₀ (ℕ → EdgeDir) :=
    { locality := A.locality
      run := fun H₀ hH₀ v => A.run (liftGraph H₀) (hlift_le hH₀) ⟨v.val, by omega⟩
      local_dep := fun H₁ H₂ h₁ h₂ v hagree => by
        apply A.local_dep (liftGraph H₁) (liftGraph H₂) (hlift_le h₁) (hlift_le h₂)
          ⟨v.val, by omega⟩
        rw [agreeOnBallEdges_iff]
        intro x y hdv
        dsimp only [liftGraph]
        by_cases hx : x.val < 2 * m
        · by_cases hy : y.val < 2 * m
          · simp only [hx, hy, ↓reduceDIte]
            apply (agreeOnBallEdges_iff ..).1 hagree ⟨x.val, hx⟩ ⟨y.val, hy⟩
            rw [← hedist_lift v ⟨x.val, hx⟩, ← hedist_lift v ⟨y.val, hy⟩]
            exact hdv
          · simp [hx, hy]
        · simp [hx] }
  refine ⟨A₀, rfl, (solvesSinklessSupported_iff ..).2 ?_⟩
  intro H₀ hH₀
  classical
  obtain ⟨hor, hsink⟩ := (isLocalSinklessOrientation_iff (liftGraph H₀) id _).1
    ((solvesSinklessSupported_iff ..).1 hsol (liftGraph H₀) (hlift_le hH₀))
  refine (isLocalSinklessOrientation_iff H₀ _ _).2 ⟨(isLocalOrientation_iff ..).2 ?_, ?_⟩
  · intro u v huv
    have huv' : (liftGraph H₀).Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ := by
      simp [liftGraph, u.isLt, v.isLt, huv]
    exact (isLocalOrientation_iff ..).1 hor ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ huv'
  · intro v hdeg
    have hcard : ((liftGraph H₀).neighborFinset ⟨v.val, by omega⟩).card =
        (H₀.neighborFinset v).card := by
      refine Finset.card_bij (fun x hx => ⟨x.val, by
          have h := (SimpleGraph.mem_neighborFinset ..).1 hx
          dsimp only [liftGraph] at h
          split_ifs at h with _ hx'
          exact hx'⟩)
        (fun x hx => by
          have h := (SimpleGraph.mem_neighborFinset ..).1 hx
          dsimp only [liftGraph] at h
          split_ifs at h with hv' hx'
          exact (H₀.mem_neighborFinset v _).2 h)
        (fun x₁ _ x₂ _ heq => Fin.ext (congrArg (Fin.val (n := 2 * m)) heq))
        (fun w hw => ⟨⟨w.val, by omega⟩, by
          simp [SimpleGraph.mem_neighborFinset, liftGraph, v.isLt, w.isLt,
            (H₀.mem_neighborFinset v w).1 hw], Fin.ext rfl⟩)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
      at hcard
    obtain ⟨w, hvw, hout⟩ := hsink ⟨v.val, by omega⟩ (by omega)
    have hw_lt : w.val < 2 * m := by
      dsimp only [liftGraph] at hvw
      split_ifs at hvw with _ hw'
      exact hw'
    have hvw₀ : H₀.Adj v ⟨w.val, hw_lt⟩ := by
      dsimp only [liftGraph] at hvw
      simpa [v.isLt, hw_lt] using hvw
    exact ⟨⟨w.val, hw_lt⟩, hvw₀, hout⟩

private lemma real_log_bound_of_nat_log_four {n T : ℕ} (hn : 1024 ≤ n)
    (hT : Nat.log 4 (n / 2 / 21) + 2 ≤ 2 * T + 2) :
    (1 / 14 : ℝ) * Real.log n ≤ T := by
  let g := Nat.log 4 (n / 2 / 21) + 2
  have hq : 16 ≤ n / 2 / 21 := by omega
  have hg4 : 4 ≤ g := by
    have : 2 ≤ Nat.log 4 (n / 2 / 21) := Nat.le_log_of_pow_le (by omega) hq
    omega
  have h4g_gt : n < 4 ^ (g + 3) := by
    have h1 : n / 2 / 21 < 4 ^ (g - 1) := by
      simpa [g] using four_pow_gt_nat_log (n / 2 / 21)
    have h2 : n / 2 < 21 * (n / 2 / 21) + 21 := by omega
    have h3 : n ≤ 2 * (n / 2) + 1 := by omega
    have h4pow : 4 ^ (g + 3) = 256 * 4 ^ (g - 1) := by
      have hexp : g + 3 = (g - 1) + 4 := by omega
      rw [hexp, pow_add]
      ring
    have h4ge : 1 ≤ 4 ^ (g - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hlog_lt : Real.log n < ((g + 3 : ℕ) : ℝ) * Real.log 4 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlt_r : (n : ℝ) < (4 : ℝ) ^ (g + 3) := by exact_mod_cast h4g_gt
    calc Real.log n
        < Real.log ((4 : ℝ) ^ (g + 3)) := Real.log_lt_log hn_pos hlt_r
      _ = ((g + 3 : ℕ) : ℝ) * Real.log 4 := Real.log_pow 4 (g + 3)
  have hlog4_le : Real.log 4 ≤ (2 : ℝ) := by
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hT_r : (g : ℝ) ≤ 2 * (T : ℝ) + 2 := by exact_mod_cast hT
  have hg_r : (4 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg4
  have hcast : ((g + 3 : ℕ) : ℝ) = (g : ℝ) + 3 := by push_cast; rfl
  rw [hcast] at hlog_lt
  have hlog_le : Real.log n ≤ 2 * ((g : ℝ) + 3) := by nlinarith
  linarith

/-- **Theorem 3 (Explicit bound, ``, `main.tex:236-238`)**:
Any family of deterministic supported `LOCAL` algorithms solving sinkless orientation on all
`n`-vertex support graphs (even for IDs restricted to `{1, ..., n}`) has locality
`T(n) ≥ (1 / 14) * log n` for all `n ≥ 1024`. -/
theorem supported_local_lower_bound_explicit {T : ℕ → ℕ} {idBound : ℕ → ℕ}
    (hidBound : ∀ n : ℕ, n ≤ idBound n)
    (hsol : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (id : Fin n → ℕ),
      HasValidIds id (idBound n) →
      ∃ A : SupportedLocalAlgorithm G (ℕ → EdgeDir),
        A.locality ≤ T n ∧ SolvesSinklessSupported G id A)
    {n : ℕ} (hn : 1024 ≤ n) :
    (1 / 14 : ℝ) * Real.log n ≤ T n := by
  obtain ⟨G, m, hm, G₀, hdec, c, hm_pos, hreg, hc, heg, hadj, hiso⟩ :=
    exists_high_girth_support_graph hn
  let id : Fin n → ℕ := fun x => x.val + 1
  have hid : HasValidIds id (idBound n) := by
    rw [hasValidIds_iff]
    refine ⟨fun x y h => Fin.ext (by simp [id] at h; omega), fun x => ⟨by simp [id], ?_⟩⟩
    have := x.isLt
    have := hidBound n
    simp only [id]
    omega
  obtain ⟨A, hlocA, hsolA⟩ := hsol n G id hid
  obtain ⟨A₀, hloc0, hsol0⟩ := restrict_supported_to_component hm hadj hiso id A hsolA
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  let B := A₀.toBipartite (fun x => id ⟨x.val, by omega⟩) true
  have hsolB : SolvesBipartiteSinkless G₀ c B := A₀.toBipartite_solves hsol0
  have hlb := bipartite_locality_lower_bound hreg hc heg B hsolB
  have hT : Nat.log 4 (n / 2 / 21) + 2 ≤ 2 * T n + 2 := by
    have hBl : B.locality = A.locality :=
      (SupportedLocalAlgorithm.toBipartite_locality _ true A₀).trans hloc0
    omega
  exact real_log_bound_of_nat_log_four hn hT

/-- **Theorem 3 (``, `main.tex:236-238`)**:
The locality of sinkless orientation in the deterministic supported `LOCAL` model is
`Ω(log n)` (i.e., `Real.log =O[atTop] (fun n ↦ (T n : ℝ))`). -/
theorem supported_local_lower_bound {T : ℕ → ℕ} {idBound : ℕ → ℕ}
    (hidBound : ∀ n : ℕ, n ≤ idBound n)
    (hsol : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (id : Fin n → ℕ),
      HasValidIds id (idBound n) →
      ∃ A : SupportedLocalAlgorithm G (ℕ → EdgeDir),
        A.locality ≤ T n ∧ SolvesSinklessSupported G id A) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => Real.log n) (fun n : ℕ => (T n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨14, Filter.eventually_atTop.2 ⟨1024, fun n hn => ?_⟩⟩
  have hlb := supported_local_lower_bound_explicit hidBound hsol hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hT_nn : (0 : ℝ) ≤ (T n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hT_nn]
  linarith

/-- **Theorem 1 (Explicit bound, ``, `main.tex:123-125, 250-253`)**:
Every deterministic `LOCAL` algorithm solving sinkless orientation (with IDs in
`{1, ..., idBound n}` where `n ≤ idBound n`) satisfies `A.locality n ≥ (1 / 14) * log n` for all
`n ≥ 1024`. -/
theorem local_lower_bound_explicit {A : LocalAlgorithm (ℕ → EdgeDir)} {idBound : ℕ → ℕ}
    (hidBound : ∀ n : ℕ, n ≤ idBound n) (hsol : SolvesSinklessLocal A idBound)
    {n : ℕ} (hn : 1024 ≤ n) :
    (1 / 14 : ℝ) * Real.log n ≤ A.locality n :=
  supported_local_lower_bound_explicit hidBound
    (fun m G id hid => ⟨A.toSupported G id,
      by rw [A.toSupported_locality, Fintype.card_fin],
      A.toSupported_solves hsol G id hid⟩)
    hn

/-- **Theorem 1 (``, `main.tex:123-125, 250-253`)**:
The locality of the sinkless orientation problem in the deterministic `LOCAL` model is
`Ω(log n)`. -/
theorem local_lower_bound {A : LocalAlgorithm (ℕ → EdgeDir)} {idBound : ℕ → ℕ}
    (hidBound : ∀ n : ℕ, n ≤ idBound n) (hsol : SolvesSinklessLocal A idBound) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => Real.log n)
      (fun n : ℕ => (A.locality n : ℝ)) :=
  supported_local_lower_bound hidBound
    (fun m G id hid => ⟨A.toSupported G id,
      by rw [A.toSupported_locality, Fintype.card_fin],
      A.toSupported_solves hsol G id hid⟩)

end Papers.arxiv_2108_02655
