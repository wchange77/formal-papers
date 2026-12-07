module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arushi Arora, David Eppstein, Randy Le
   Huynh, "Fast Schulze Voting Using Quickselect", arXiv:2411.18790,
   https://arxiv.org/abs/2411.18790, DOI: https://doi.org/10.7155/jgaa.v30i1.3030. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.SocialChoice.Condorcet
public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2411_18790.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Properties of the Schulze Order, Uniqueness, McGarvey Realizability, and Perturbation Tiebreaking

This module formalizes Section 2.2 (`main.tex:85-115`) and the perturbation tiebreaking
construction of Section 4.1 (`main.tex:355`) of Arora, Eppstein, and Le Huynh, *Fast Schulze
Voting Using Quickselect* (`arXiv:2411.18790`).

## Main definitions

* `schulzeOrder`: the Schulze strict partial order on the vertices of a weighted directed graph
  (`main.tex:98`, Lemma at `main.tex:103-105`).
* `perturbGraph`: edge-weight perturbation by `i / m^2` for tiebreaking (`main.tex:355`).

## Main results

* `schulzeOrder_asymm`, `schulzeOrder_trans`, `schulzeOrder`: Lemma (`main.tex:103-105`,
  Schulze 2011 §4.1) that the Schulze order is a strict partial order.
* `schulzeOrder_isTopHeavy_of_distinct_weights`: Lemma (`lem:uniqueness`, `main.tex:107-110`,
  Schulze 2011 §4.2.1) that distinct edge weights on a finite nonempty complete directed graph
  imply top-heaviness (and dually bottom-heaviness, `main.tex:407`).
* `isTop_schulzeOrder_of_isCondorcetWinner`: Condorcet consistency (`main.tex:35, 39`).
* `exists_strictOrderProfile_majorityWeight`, `exists_rankingProfile_majorityWeight_iff`,
  `not_all_antisymm_realizable_by_rankings`, `exists_rankingProfile_schulzeOrder_eq`:
  McGarvey realizability under strict partial order and total-order voter profiles, including
  the exact same-parity characterization and `Fin 3` counterexample for the total-order prose
  claim at `main.tex:93`.
* `perturbGraph_isTopHeavy`, `perturbGraph_refines_schulzeOrder`: edge-weight perturbation
  tiebreaking (`main.tex:355`).
-/

public section

namespace Papers.arxiv_2411_18790

open Cslib.GameTheory.SocialChoice

/-! ### The Schulze order (Lemma 1, `main.tex:103-105`) -/

section SchulzeOrder

variable {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]

/-- The strict comparison `x < y` in the Schulze order: `B(x, y) < B(y, x)` (`main.tex:98`). -/
def schulzeLt (G : WeightedDigraph V W) (x y : V) : Prop :=
  beatpath G x y < beatpath G y x

theorem schulzeLt_asymm (G : WeightedDigraph V W) {x y : V} (h : schulzeLt G x y) :
    ¬ schulzeLt G y x :=
  not_lt.mpr (le_of_lt h)

/-- Transitivity of the Schulze order (Schulze 2011 §4.1, `main.tex:103-105`). -/
theorem schulzeLt_trans (G : WeightedDigraph V W) {x y z : V}
    (hxy : schulzeLt G x y) (hyz : schulzeLt G y z) : schulzeLt G x z := by
  by_contra hzx
  have hle : beatpath G z x ≤ beatpath G x z := not_lt.mp hzx
  have hmin : min (beatpath G z y) (beatpath G y x) ≤ beatpath G x z :=
    (min_beatpath_le G z y x).trans hle
  rcases le_total (beatpath G z y) (beatpath G y x) with h | h
  · have hxz : beatpath G z y ≤ beatpath G x z := by
      rwa [min_eq_left h] at hmin
    have hyz' : beatpath G z y ≤ beatpath G y z :=
      (le_min h hxz).trans (min_beatpath_le G y x z)
    exact not_le_of_gt hyz hyz'
  · have hxz : beatpath G y x ≤ beatpath G x z := by
      rwa [min_eq_right h] at hmin
    have hxy' : beatpath G y x ≤ beatpath G x y :=
      (le_min hxz h).trans (min_beatpath_le G x z y)
    exact not_le_of_gt hxy hxy'

/-- **Lemma 1** (`main.tex:103-105`, Schulze 2011 §4.1): the Schulze order of any finite weighted
directed graph is a strict partial order. -/
def schulzeOrder (G : WeightedDigraph V W) : StrictPartialOrder V where
  lt := schulzeLt G
  asymm _ _ h := schulzeLt_asymm G h
  trans _ _ _ h₁ h₂ := schulzeLt_trans G h₁ h₂

@[simp]
theorem schulzeOrder_lt_iff (G : WeightedDigraph V W) {x y : V} :
    (schulzeOrder G).lt x y ↔ beatpath G x y < beatpath G y x := by
  rfl

theorem schulzeOrder_incomp_iff (G : WeightedDigraph V W) {x y : V} :
    (schulzeOrder G).incomp x y ↔ beatpath G x y = beatpath G y x := by
  simp only [StrictPartialOrder.incomp_iff, schulzeOrder_lt_iff, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ => le_antisymm h₂ h₁, fun h => ⟨h.ge, h.le⟩⟩

/-- Reversing all edges reverses the Schulze order (`main.tex:407`). -/
theorem schulzeOrder_reverse (G : WeightedDigraph V W) :
    schulzeOrder G.reverse = (schulzeOrder G).reverse := by
  ext x y
  simp [schulzeOrder_lt_iff, beatpath_reverse]

/-- Any strictly monotone transformation of edge weights leaves the Schulze order unchanged. -/
theorem schulzeOrder_map_strictMono {W' : Type*} [LinearOrder W'] (G : WeightedDigraph V W)
    {f : W → W'} (hf : StrictMono f) :
    schulzeOrder ⟨fun a b => (G.weight a b).map f⟩ = schulzeOrder G := by
  have hstrict : StrictMono (WithTop.map (WithBot.map f)) := by
    intro a b hab
    cases a with
    | top => exact absurd hab not_top_lt
    | coe a' =>
      cases b with
      | top => simp [WithTop.map_coe, WithTop.coe_lt_top]
      | coe b' =>
        simp only [WithTop.map_coe, WithTop.coe_lt_coe] at hab ⊢
        cases a' with
        | bot =>
          cases b' with
          | bot => exact absurd hab (lt_irrefl _)
          | coe y => simp [WithBot.map_coe, WithBot.bot_lt_coe]
        | coe x =>
          cases b' with
          | bot => exact absurd hab not_lt_bot
          | coe y =>
            simp only [WithBot.map_coe, WithBot.coe_lt_coe] at hab ⊢
            exact hf hab
  ext x y
  simp only [schulzeOrder_lt_iff, beatpath_map_strictMono G hf]
  exact hstrict.lt_iff_lt

/-! ### Uniqueness under distinct edge weights (Lemma 2, `lem:uniqueness`, `main.tex:107-110`) -/

private theorem exists_gt_of_beatpath_eq {G : WeightedDigraph V W} (hdist : G.HasDistinctWeights)
    {x y : V} (hxy : x ≠ y) (heq : beatpath G x y = beatpath G y x)
    (hne : beatpath G x y ≠ ⊥) : ∃ v : V, (schulzeOrder G).lt x v := by
  rw [WeightedDigraph.hasDistinctWeights_iff] at hdist
  rcases exists_isPath_bottleneck_eq_beatpath G x y with ⟨p₁, hp₁_path, hp₁_bot⟩
  rcases exists_isPath_bottleneck_eq_beatpath G y x with ⟨p₂, hp₂_path, hp₂_bot⟩
  have hp₁_len : p₁.length ≠ 0 := by
    cases p₁ with
    | nil => exact absurd rfl hxy
    | cons _ => simp
  have hp₂_len : p₂.length ≠ 0 := by
    cases p₂ with
    | nil => exact absurd rfl hxy.symm
    | cons _ => simp
  rcases p₁.exists_mem_edges_bottleneck_eq G hp₁_len with ⟨⟨u₁, v₁⟩, he₁, hw₁⟩
  rcases p₂.exists_mem_edges_bottleneck_eq G hp₂_len with ⟨⟨u₂, v₂⟩, he₂, hw₂⟩
  have hne₁ : u₁ ≠ v₁ := hp₁_path.edge_ne he₁
  have hne₂ : u₂ ≠ v₂ := hp₂_path.edge_ne he₂
  have hw_eq_top :
      (G.weight u₁ v₁ : WithTop (WithBot W)) = (G.weight u₂ v₂ : WithTop (WithBot W)) := by
    rw [hw₁, hp₁_bot, heq, ← hp₂_bot, hw₂]
  have hw_eq : G.weight u₁ v₁ = G.weight u₂ v₂ := WithTop.coe_injective hw_eq_top
  have hw₁_ne_bot : G.weight u₁ v₁ ≠ ⊥ := by
    intro hbot
    apply hne
    rw [← hp₁_bot, ← hw₁, hbot]
    rfl
  rcases hdist hne₁ hne₂ hw₁_ne_bot hw_eq with ⟨rfl, rfl⟩
  rcases hp₁_path.split_at_edge he₁ with ⟨_, q₁, _, hq₁_path, _, _, _, hnot₁, _, hsub₁⟩
  rcases hp₂_path.split_at_edge he₂ with ⟨_, q₂, _, hq₂_path, _, _, _, hnot₂, _, hsub₂⟩
  have hlt_edge : ∀ {a b : V} (p : DirWalk V a b), p.IsPath →
      (∀ e ∈ p.edges, e ∈ p₁.edges ∨ e ∈ p₂.edges) → (u₁, v₁) ∉ p.edges →
      (G.weight u₁ v₁ : WithTop (WithBot W)) < p.bottleneck G := by
    intro a b p hp hsub hnot
    cases p with
    | nil =>
      rw [DirWalk.bottleneck_nil]
      exact WithTop.coe_lt_top _
    | cons r =>
      rcases (DirWalk.cons r).exists_mem_edges_bottleneck_eq G (by simp) with
        ⟨⟨c, d⟩, hcd, hbotcd⟩
      rw [← hbotcd]
      have hge :
          (G.weight u₁ v₁ : WithTop (WithBot W)) ≤ (G.weight c d : WithTop (WithBot W)) := by
        rcases hsub (c, d) hcd with h1 | h2
        · rw [hw₁]
          exact p₁.bottleneck_le_of_mem_edges G h1
        · rw [hw₂]
          exact p₂.bottleneck_le_of_mem_edges G h2
      have hne_cd :
          (G.weight u₁ v₁ : WithTop (WithBot W)) ≠ (G.weight c d : WithTop (WithBot W)) := by
        intro hweq
        have hcd_ne : c ≠ d := hp.edge_ne hcd
        rcases hdist hne₁ hcd_ne hw₁_ne_bot (WithTop.coe_injective hweq) with ⟨rfl, rfl⟩
        exact hnot hcd
      exact lt_of_le_of_ne hge hne_cd
  have hB_v₁y : (G.weight u₁ v₁ : WithTop (WithBot W)) < beatpath G v₁ y :=
    (hlt_edge q₁ hq₁_path (fun e he => Or.inl (hsub₁ e he)) hnot₁).trans_le
      (bottleneck_le_beatpath G q₁)
  have hB_v₁x : (G.weight u₁ v₁ : WithTop (WithBot W)) < beatpath G v₁ x :=
    (hlt_edge q₂ hq₂_path (fun e he => Or.inr (hsub₂ e he)) hnot₂).trans_le
      (bottleneck_le_beatpath G q₂)
  refine ⟨v₁, ?_⟩
  rw [schulzeOrder_lt_iff]
  by_contra hnot
  have hle : beatpath G v₁ x ≤ beatpath G x v₁ := not_lt.mp hnot
  have hB_xv₁ : (G.weight u₁ v₁ : WithTop (WithBot W)) < beatpath G x v₁ :=
    hB_v₁x.trans_le hle
  have hB_xy : (G.weight u₁ v₁ : WithTop (WithBot W)) < beatpath G x y :=
    (lt_min hB_xv₁ hB_v₁y).trans_le (min_beatpath_le G x v₁ y)
  rw [← hp₁_bot, ← hw₁] at hB_xy
  exact lt_irrefl _ hB_xy

/-- **Lemma 2** (`lem:uniqueness`, `main.tex:107-110`, Schulze 2011 §4.2.1): if a finite nonempty
complete weighted directed graph has all directed edge weights distinct, then its Schulze order
is top-heavy. -/
theorem schulzeOrder_isTopHeavy_of_distinct_weights [Nonempty V] {G : WeightedDigraph V W}
    (hcomp : G.IsComplete) (hdist : G.HasDistinctWeights) :
    (schulzeOrder G).IsTopHeavy := by
  rw [StrictPartialOrder.isTopHeavy_iff_existsUnique_isMaximal]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rcases (schulzeOrder G).exists_isMaximal_ge v₀ with ⟨t, ht_max, _⟩
  refine ⟨t, ht_max, fun m hm_max => ?_⟩
  by_contra hmt
  have heq : beatpath G m t = beatpath G t m := by
    have h₁ : ¬ (schulzeOrder G).lt m t := (StrictPartialOrder.isMaximal_iff _).mp hm_max t
    have h₂ : ¬ (schulzeOrder G).lt t m := (StrictPartialOrder.isMaximal_iff _).mp ht_max m
    exact (schulzeOrder_incomp_iff G).mp ((StrictPartialOrder.incomp_iff _).mpr ⟨h₁, h₂⟩)
  have hne_bot : beatpath G m t ≠ ⊥ := beatpath_ne_bot_of_isComplete hcomp m t
  rcases exists_gt_of_beatpath_eq hdist hmt heq hne_bot with ⟨v, hv⟩
  exact (StrictPartialOrder.isMaximal_iff _).mp hm_max v hv

/-- Dual of Lemma 2 (`main.tex:407`): if a finite nonempty complete weighted directed graph has
distinct edge weights, its Schulze order is also bottom-heavy (has a unique minimal element). -/
theorem schulzeOrder_isBottomHeavy_of_distinct_weights [Nonempty V] {G : WeightedDigraph V W}
    (hcomp : G.IsComplete) (hdist : G.HasDistinctWeights) :
    (schulzeOrder G).IsBottomHeavy := by
  have hrev := schulzeOrder_isTopHeavy_of_distinct_weights
    (WeightedDigraph.reverse_isComplete hcomp)
    (WeightedDigraph.reverse_hasDistinctWeights hdist)
  rwa [schulzeOrder_reverse, StrictPartialOrder.reverse_isTopHeavy_iff] at hrev

end SchulzeOrder

/-! ### Condorcet consistency and single-voter linear orders -/

section CondorcetAndSingleVoter

variable {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]

private theorem exists_last_edge_of_isPath {V : Type*} :
    ∀ {a b : V} (q : DirWalk V a b), a ≠ b → q.IsPath →
      ∃ y : V, y ≠ b ∧ (y, b) ∈ q.edges
  | _, _, .nil, hab, _ => absurd rfl hab
  | u, b, @DirWalk.cons _ _ v _ r, hab, hq => by
      by_cases hvb : v = b
      · subst hvb
        exact ⟨u, hab, by rw [DirWalk.edges_cons]; exact List.mem_cons_self⟩
      · rcases exists_last_edge_of_isPath r hvb ((DirWalk.isPath_cons_iff r).mp hq).2 with
          ⟨y, hyb, hy⟩
        exact ⟨y, hyb, by rw [DirWalk.edges_cons]; exact List.mem_cons_of_mem _ hy⟩

/-- **Condorcet property** (`main.tex:35, 39`): if candidate `c` is a Condorcet winner of a
total-order profile `P`, then `c` is the unique top element of the Schulze order of the
weighted majority graph `G_{M,N,P}`. -/
theorem isTop_schulzeOrder_of_isCondorcetWinner (P : Profile N M) {c : M}
    (hc : IsCondorcetWinner P c) :
    (schulzeOrder (WeightedDigraph.majorityGraph (profileToStrictOrder P))).IsTop c := by
  classical
  let G := WeightedDigraph.majorityGraph (profileToStrictOrder P)
  rw [StrictPartialOrder.isTop_iff]
  intro x hxc
  rw [schulzeOrder_lt_iff]
  have hpos_edge : ∀ y : M, y ≠ c → 0 < majorityWeight (profileToStrictOrder P) c y := by
    intro y hyc
    have hmaj : MajorityPrefers P c y := hc y hyc
    have hgt : support P y c < support P c y := hmaj
    have hvc₁ : voteCount (profileToStrictOrder P) c y = support P c y := by
      rw [voteCount_profileToStrictOrder]
      rfl
    have hvc₂ : voteCount (profileToStrictOrder P) y c = support P y c := by
      rw [voteCount_profileToStrictOrder]
      rfl
    rw [majorityWeight_eq_sub, hvc₁, hvc₂]
    omega
  have hB_cx : (↑((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) < beatpath G c x := by
    have h1 :
        (↑((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) <
          (G.weight c x : WithTop (WithBot ℤ)) := by
      rw [show G.weight c x = ↑(majorityWeight (profileToStrictOrder P) c x) from
        WeightedDigraph.majorityGraph_weight_ne _ hxc.symm]
      exact WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr (hpos_edge x hxc))
    exact h1.trans_le (weight_le_beatpath G c x)
  have hB_xc : beatpath G x c < (↑((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
    rcases exists_isPath_bottleneck_eq_beatpath G x c with ⟨p, hp_path, hp_bot⟩
    rw [← hp_bot]
    rcases exists_last_edge_of_isPath p hxc hp_path with ⟨y, hyc, hy_edge⟩
    have hle := p.bottleneck_le_of_mem_edges G hy_edge
    have hneg :
        (G.weight y c : WithTop (WithBot ℤ)) <
          (↑((0 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
      rw [show G.weight y c = ↑(majorityWeight (profileToStrictOrder P) y c) from
        WeightedDigraph.majorityGraph_weight_ne _ hyc]
      have hlt : majorityWeight (profileToStrictOrder P) y c < 0 := by
        rw [majorityWeight_antisymm]
        linarith [hpos_edge y hyc]
      exact WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr hlt)
    exact hle.trans_lt hneg
  exact hB_xc.trans hB_cx

private theorem exists_upward_edge_of_ranking {V : Type*} (r : Ranking V) :
    ∀ {x y : V} (q : DirWalk V x y), q.IsPath → r.Prefers y x →
      ∃ u v : V, r.Prefers v u ∧ (u, v) ∈ q.edges
  | _, _, .nil, _, hxy => absurd hxy (r.irrefl _)
  | u, _, @DirWalk.cons _ _ v _ s, hq, hxy => by
      have huv_mem : (u, v) ∈ (DirWalk.cons (u := u) s).edges := by
        rw [DirWalk.edges_cons]
        exact List.mem_cons_self
      have huv : u ≠ v := hq.edge_ne huv_mem
      rcases r.total v u huv.symm with hvu | huv'
      · exact ⟨u, v, hvu, huv_mem⟩
      · have hyx' : r.Prefers _ v := r.trans _ _ _ hxy huv'
        rcases exists_upward_edge_of_ranking r s ((DirWalk.isPath_cons_iff s).mp hq).2 hyx' with
          ⟨a', b', hab', hmem⟩
        exact ⟨a', b', hab', by rw [DirWalk.edges_cons]; exact List.mem_cons_of_mem _ hmem⟩

/-- A single voter with strict total order `r` produces a weighted majority graph whose Schulze
order equals `StrictPartialOrder.ofRanking r` (`main.tex:235`). -/
theorem schulzeOrder_singleVoter_ranking (r : Ranking M) :
    schulzeOrder (WeightedDigraph.majorityGraph (profileToStrictOrder (fun _ : Unit => r))) =
      StrictPartialOrder.ofRanking r := by
  classical
  let P : StrictOrderProfile Unit M := profileToStrictOrder (fun _ : Unit => r)
  let G := WeightedDigraph.majorityGraph P
  have hw_pref : ∀ {a b : M}, r.Prefers a b → majorityWeight P a b = 1 := by
    intro a b hab
    have hba : ¬ r.Prefers b a := r.asymm hab
    rw [majorityWeight_eq_sub, voteCount_profileToStrictOrder, voteCount_profileToStrictOrder]
    simp [hab, hba]
  have hw_not : ∀ {a b : M}, r.Prefers a b → majorityWeight P b a = -1 := by
    intro a b hab
    rw [majorityWeight_antisymm, hw_pref hab]
  have hB_pref : ∀ {a b : M}, r.Prefers a b →
      (↑((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G a b := by
    intro a b hab
    have hne : a ≠ b := r.ne_of_prefers hab
    have hw : (G.weight a b : WithTop (WithBot ℤ)) = ↑((1 : ℤ) : WithBot ℤ) := by
      rw [show G.weight a b = ↑(majorityWeight P a b) from
        WeightedDigraph.majorityGraph_weight_ne P hne, hw_pref hab]
    rw [← hw]
    exact weight_le_beatpath G a b
  have hB_rev : ∀ {a b : M}, r.Prefers a b →
      beatpath G b a < (↑((1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
    intro a b hab
    rcases exists_isPath_bottleneck_eq_beatpath G b a with ⟨p, hp_path, hp_bot⟩
    rw [← hp_bot]
    rcases exists_upward_edge_of_ranking r p hp_path hab with ⟨u, v, hvu, huv_mem⟩
    have hle := p.bottleneck_le_of_mem_edges G huv_mem
    have hne : u ≠ v := (r.ne_of_prefers hvu).symm
    have hw : (G.weight u v : WithTop (WithBot ℤ)) = ↑((-1 : ℤ) : WithBot ℤ) := by
      rw [show G.weight u v = ↑(majorityWeight P u v) from
        WeightedDigraph.majorityGraph_weight_ne P hne, hw_not hvu]
    calc p.bottleneck G
        ≤ (G.weight u v : WithTop (WithBot ℤ)) := hle
      _ = ↑((-1 : ℤ) : WithBot ℤ) := hw
      _ < ↑((1 : ℤ) : WithBot ℤ) := WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr (by omega))
  ext x y
  simp only [schulzeOrder_lt_iff, StrictPartialOrder.ofRanking_lt]
  constructor
  · intro hlt
    by_contra hnot
    by_cases hxy : x = y
    · subst hxy
      exact lt_irrefl _ hlt
    · have hxy' : r.Prefers x y := r.prefers_of_not_prefers (Ne.symm hxy) hnot
      exact not_lt_of_ge ((hB_rev hxy').le.trans (hB_pref hxy')) hlt
  · intro hyx
    exact (hB_rev hyx).trans_le (hB_pref hyx)

end CondorcetAndSingleVoter

/-! ### McGarvey realizability and the total-order parity characterization (`main.tex:93`) -/

section McGarvey

private theorem majorityWeight_equiv_voters {N₁ N₂ M : Type*} [Fintype N₁] [Fintype N₂]
    (e : N₁ ≃ N₂) (P : StrictOrderProfile N₂ M) (x y : M) :
    majorityWeight (P ∘ e) x y = majorityWeight P x y := by
  classical
  have hvc : ∀ a b : M, voteCount (P ∘ e) a b = voteCount P a b := by
    intro a b
    rw [voteCount_eq_card_filter, voteCount_eq_card_filter]
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simpa using hv
    · intro v₁ _ v₂ _ h
      exact e.injective h
    · intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simpa using hv
  rw [majorityWeight_eq_sub, majorityWeight_eq_sub, hvc x y, hvc y x]

/-- Every antisymmetric integer weight function on a finite candidate set `M` is realized as
the pairwise margin `majorityWeight P` of a finite strict partial order voter profile
(`main.tex:89-93`). -/
theorem exists_strictOrderProfile_majorityWeight {M : Type*} [Finite M] (w : M → M → ℤ)
    (hanti : ∀ x y, w y x = -w x y) :
    ∃ (K : ℕ) (P : StrictOrderProfile (Fin K) M),
      ∀ x y, majorityWeight P x y = w x y := by
  classical
  let _ := Fintype.ofFinite M
  let PosEdge := { e : M × M // 0 < w e.1 e.2 }
  let N := Σ e : PosEdge, Fin (w e.1.1 e.1.2).toNat
  let e_ne : ∀ e : PosEdge, e.1.1 ≠ e.1.2 := fun e h => by
    have h0 : w e.1.2 e.1.2 = 0 := by have := hanti e.1.2 e.1.2; omega
    have hpos := e.2
    rw [h] at hpos
    omega
  let P₀ : StrictOrderProfile N M := fun v => StrictPartialOrder.singlePair (e_ne v.1)
  have hP₀ : ∀ x y, majorityWeight P₀ x y = w x y := by
    intro x y
    have hcount : ∀ a b : M, voteCount P₀ a b = if 0 < w a b then (w a b).toNat else 0 := by
      intro a b
      rw [voteCount_eq_card_filter]
      split_ifs with hab
      · let e₀ : PosEdge := ⟨(a, b), hab⟩
        have hcard :
            (Finset.univ.filter fun v : N => (P₀ v).lt b a).card =
              (Finset.univ : Finset (Fin (w a b).toNat)).card := by
          refine Finset.card_bij (fun v hv => by
            have hv' : v.1 = e₀ := by
              rcases (StrictPartialOrder.singlePair_lt_iff (e_ne v.1)).mp
                (Finset.mem_filter.mp hv).2 with ⟨h1, h2⟩
              exact Subtype.ext (Prod.ext h2.symm h1.symm)
            exact cast (by rw [hv']) v.2) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro v₁ hv₁ v₂ hv₂ hcast
            have h1 : v₁.1 = e₀ := by
              rcases (StrictPartialOrder.singlePair_lt_iff (e_ne v₁.1)).mp
                (Finset.mem_filter.mp hv₁).2 with ⟨ha, hb⟩
              exact Subtype.ext (Prod.ext hb.symm ha.symm)
            have h2 : v₂.1 = e₀ := by
              rcases (StrictPartialOrder.singlePair_lt_iff (e_ne v₂.1)).mp
                (Finset.mem_filter.mp hv₂).2 with ⟨ha, hb⟩
              exact Subtype.ext (Prod.ext hb.symm ha.symm)
            cases v₁ with | mk e₁ i₁ =>
            cases v₂ with | mk e₂ i₂ =>
            dsimp only at h1 h2 hcast
            subst h1
            subst h2
            simp only [cast_eq] at hcast
            rw [hcast]
          · intro i _
            refine ⟨⟨e₀, i⟩, ?_, by simp⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            exact (StrictPartialOrder.singlePair_lt_iff (e_ne e₀)).mpr ⟨rfl, rfl⟩
        simpa using hcard
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hlt
        rcases (StrictPartialOrder.singlePair_lt_iff (e_ne v.1)).mp hlt with ⟨h1, h2⟩
        have hpos := v.1.2
        rw [← h2, ← h1] at hpos
        exact hab hpos
    rw [majorityWeight_eq_sub, hcount x y, hcount y x]
    have hxy : w y x = -w x y := hanti x y
    by_cases hpos : 0 < w x y
    · have hneg : ¬ 0 < w y x := by omega
      simp only [hpos, ↓reduceIte, hneg, Nat.cast_zero, sub_zero]
      omega
    · by_cases hneg : 0 < w y x
      · simp only [hpos, ↓reduceIte, hneg, Nat.cast_zero, zero_sub]
        omega
      · simp only [hpos, ↓reduceIte, hneg, Nat.cast_zero, sub_self]
        omega
  let eFin : Fin (Fintype.card N) ≃ N := (Fintype.equivFin N).symm
  refine ⟨Fintype.card N, P₀ ∘ eFin, fun x y => ?_⟩
  rw [majorityWeight_equiv_voters eFin P₀ x y, hP₀ x y]

/-- McGarvey's 2-voter ranking gadget for an ordered pair `(a, b)` (`a ≠ b`): voter 1 places `a`
first and `b` second above `r`, while voter 2 places `r.reverse` above `a` second-to-last and
`b` last. Their combined margin is `+2` on `(a, b)`, `-2` on `(b, a)`, and `0` on every other
pair. -/
def mcGarveyPair {M : Type*} (r : Ranking M) (a b : M) : Bool → Ranking M
  | false => (r.toTop b).toTop a
  | true => (r.reverse.toBottom a).toBottom b

theorem majorityWeight_mcGarveyPair {M : Type*} [DecidableEq M] (r : Ranking M) {a b : M}
    (hab : a ≠ b) (x y : M) :
    majorityWeight (profileToStrictOrder (mcGarveyPair r a b)) x y =
      if x = a ∧ y = b then 2 else if x = b ∧ y = a then -2 else 0 := by
  classical
  let r₀ := (r.toTop b).toTop a
  let r₁ := (r.reverse.toBottom a).toBottom b
  have h0_ab : r₀.Prefers a b := (r.toTop b).isTop_toTop a b hab.symm
  have h1_ab : r₁.Prefers a b := (r.reverse.toBottom a).isBottom_toBottom b a hab
  have h0_az : ∀ z, z ≠ a → r₀.Prefers a z := fun z hz => (r.toTop b).isTop_toTop a z hz
  have h1_za : ∀ z, z ≠ a → z ≠ b → r₁.Prefers z a := by
    intro z hza hzb
    rw [show r₁ = (r.reverse.toBottom a).toBottom b from rfl,
      Ranking.toBottom_prefers_of_ne _ hzb hab]
    exact r.reverse.isBottom_toBottom a z hza
  have h0_bz : ∀ z, z ≠ a → z ≠ b → r₀.Prefers b z := by
    intro z hza hzb
    rw [show r₀ = (r.toTop b).toTop a from rfl,
      Ranking.toTop_prefers_of_ne _ hab.symm hza]
    exact r.isTop_toTop b z hzb
  have h1_zb : ∀ z, z ≠ b → r₁.Prefers z b := fun z hz =>
    (r.reverse.toBottom a).isBottom_toBottom b z hz
  have h0_zw : ∀ z w, z ≠ a → w ≠ a → z ≠ b → w ≠ b → (r₀.Prefers z w ↔ r.Prefers z w) := by
    intro z w hza hwa hzb hwb
    rw [show r₀ = (r.toTop b).toTop a from rfl,
      Ranking.toTop_prefers_of_ne _ hza hwa, Ranking.toTop_prefers_of_ne _ hzb hwb]
  have h1_zw : ∀ z w, z ≠ a → w ≠ a → z ≠ b → w ≠ b → (r₁.Prefers z w ↔ r.Prefers w z) := by
    intro z w hza hwa hzb hwb
    rw [show r₁ = (r.reverse.toBottom a).toBottom b from rfl,
      Ranking.toBottom_prefers_of_ne _ hzb hwb, Ranking.toBottom_prefers_of_ne _ hza hwa,
      Ranking.reverse_prefers]
  have hcard_bool : ∀ (q : Bool → Prop) [DecidablePred q],
      ((Finset.univ.filter q).card : ℤ) =
        (if q false then 1 else 0) + (if q true then 1 else 0) := by
    intro q _
    rw [show (Finset.univ : Finset Bool) = insert false {true} by decide]
    rw [Finset.filter_insert, Finset.filter_singleton]
    by_cases hf : q false <;> by_cases ht : q true <;> simp [hf, ht]
  have hmw : majorityWeight (profileToStrictOrder (mcGarveyPair r a b)) x y =
      ((if r₀.Prefers x y then (1 : ℤ) else 0) + (if r₁.Prefers x y then 1 else 0)) -
      ((if r₀.Prefers y x then 1 else 0) + (if r₁.Prefers y x then 1 else 0)) := by
    rw [majorityWeight_eq_sub, voteCount_profileToStrictOrder, voteCount_profileToStrictOrder,
      hcard_bool, hcard_bool]
    rfl
  rw [hmw]
  by_cases hxy : x = y
  · subst hxy
    have hna : ¬ (x = a ∧ x = b) := fun h => hab (h.1.symm.trans h.2)
    have hnb : ¬ (x = b ∧ x = a) := fun h => hab (h.2.symm.trans h.1)
    simp [hna, hnb]
  by_cases hxa : x = a
  · subst hxa
    by_cases hyb : y = b
    · subst hyb
      simp [h0_ab, h1_ab, r₀.asymm h0_ab, r₁.asymm h1_ab]
    · have h0 := h0_az y (Ne.symm hxy)
      have h1 := h1_za y (Ne.symm hxy) hyb
      simp [hyb, hab, h0, h1, r₀.asymm h0, r₁.asymm h1]
  by_cases hya : y = a
  · subst hya
    by_cases hxb : x = b
    · subst hxb
      simp [hab.symm, h0_ab, h1_ab, r₀.asymm h0_ab, r₁.asymm h1_ab]
    · have h0 := h0_az x hxa
      have h1 := h1_za x hxa hxb
      simp [hxa, hxb, h0, h1, r₀.asymm h0, r₁.asymm h1]
  by_cases hxb : x = b
  · subst hxb
    have hyx : y ≠ x := Ne.symm hxy
    have h0 := h0_bz y hya hyx
    have h1 := h1_zb y hyx
    simp [hxa, hya, h0, h1, r₀.asymm h0, r₁.asymm h1]
  by_cases hyb : y = b
  · subst hyb
    have h0 := h0_bz x hxa hxb
    have h1 := h1_zb x hxb
    simp [hxa, hxb, h0, h1, r₀.asymm h0, r₁.asymm h1]
  · simp only [hxa, hxb, false_and, ↓reduceIte]
    have h0xy := h0_zw x y hxa hya hxb hyb
    have h1xy := h1_zw x y hxa hya hxb hyb
    have h0yx := h0_zw y x hya hxa hyb hxb
    have h1yx := h1_zw y x hya hxa hyb hxb
    rcases r.total x y hxy with hrx | hry
    · have hnr : ¬ r.Prefers y x := r.asymm hrx
      simp [h0xy, h1xy, h0yx, h1yx, hrx, hnr]
    · have hnr : ¬ r.Prefers x y := r.asymm hry
      simp [h0xy, h1xy, h0yx, h1yx, hry, hnr]

/-- Every total-order profile produces pairwise margins congruent to the number of voters
modulo 2 (in particular, all off-diagonal margins have the same parity). -/
theorem even_sub_card_majorityWeight_ranking {N M : Type*} [Fintype N] (P : Profile N M)
    {x y : M} (hxy : x ≠ y) :
    Even (majorityWeight (profileToStrictOrder P) x y - (Fintype.card N : ℤ)) := by
  classical
  have hsum : support P x y + support P y x = Fintype.card N := support_add_support P hxy
  have hvc₁ : voteCount (profileToStrictOrder P) x y = support P x y := by
    rw [voteCount_profileToStrictOrder]
    rfl
  have hvc₂ : voteCount (profileToStrictOrder P) y x = support P y x := by
    rw [voteCount_profileToStrictOrder]
    rfl
  refine ⟨-(support P y x : ℤ), ?_⟩
  rw [majorityWeight_eq_sub, hvc₁, hvc₂]
  omega

private theorem majorityWeight_profile_sigma {ι M : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (Q : Profile (Σ i, β i) M) (x y : M) :
    majorityWeight (profileToStrictOrder Q) x y =
      ∑ i : ι, majorityWeight (profileToStrictOrder fun b => Q ⟨i, b⟩) x y := by
  classical
  have hvc : ∀ a b : M,
      (voteCount (profileToStrictOrder Q) a b : ℤ) =
        ∑ i : ι, (voteCount (profileToStrictOrder fun c => Q ⟨i, c⟩) a b : ℤ) := by
    intro a b
    rw [voteCount_profileToStrictOrder]
    simp_rw [voteCount_profileToStrictOrder]
    rw [← Nat.cast_sum]
    congr 1
    have hfilt :
        (Finset.univ.filter fun v : Σ i, β i => (Q v).Prefers a b) =
          Finset.univ.sigma
            (fun i : ι => Finset.univ.filter fun c : β i => (Q ⟨i, c⟩).Prefers a b) := by
      ext ⟨i, c⟩
      simp
    rw [hfilt, Finset.card_sigma]
  rw [majorityWeight_eq_sub, hvc x y, hvc y x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [majorityWeight_eq_sub]

/-- Every even antisymmetric integer weight function on finite `M` is realized by a finite
total-order `Profile (Fin K) M` via McGarvey's construction (`main.tex:93`). -/
theorem exists_rankingProfile_majorityWeight_of_even {M : Type*} [Finite M] (w : M → M → ℤ)
    (hanti : ∀ x y, w y x = -w x y) (heven : ∀ x y, Even (w x y)) :
    ∃ (K : ℕ) (P : Profile (Fin K) M),
      ∀ x y, majorityWeight (profileToStrictOrder P) x y = w x y := by
  classical
  let _ := Fintype.ofFinite M
  obtain ⟨r⟩ := Ranking.nonempty M
  let PosEdge := { e : M × M // 0 < w e.1 e.2 }
  let N := Σ e : PosEdge, Fin (w e.1.1 e.1.2 / 2).toNat × Bool
  let P₀ : Profile N M := fun v => mcGarveyPair r v.1.1.1 v.1.1.2 v.2.2
  have hP₀ : ∀ x y, majorityWeight (profileToStrictOrder P₀) x y = w x y := by
    intro x y
    rw [majorityWeight_profile_sigma (ι := PosEdge)
      (β := fun e => Fin (w e.1.1 e.1.2 / 2).toNat × Bool) P₀ x y]
    have hterm : ∀ e : PosEdge,
        majorityWeight (profileToStrictOrder fun b : Fin (w e.1.1 e.1.2 / 2).toNat × Bool =>
          mcGarveyPair r e.1.1 e.1.2 b.2) x y =
          ((w e.1.1 e.1.2 / 2).toNat : ℤ) *
            (if x = e.1.1 ∧ y = e.1.2 then 2 else if x = e.1.2 ∧ y = e.1.1 then -2 else 0) := by
      intro e
      have hene : e.1.1 ≠ e.1.2 := by
        intro h
        have h0 : w e.1.2 e.1.2 = 0 := by have := hanti e.1.2 e.1.2; omega
        have hpos := e.2
        rw [h] at hpos
        omega
      let eqv : (Fin (w e.1.1 e.1.2 / 2).toNat × Bool) ≃
          (Σ _ : Fin (w e.1.1 e.1.2 / 2).toNat, Bool) := (Equiv.sigmaEquivProd _ _).symm
      have heq :
          majorityWeight (profileToStrictOrder fun b : Fin (w e.1.1 e.1.2 / 2).toNat × Bool =>
            mcGarveyPair r e.1.1 e.1.2 b.2) x y =
            majorityWeight
              (profileToStrictOrder fun v : Σ _ : Fin (w e.1.1 e.1.2 / 2).toNat, Bool =>
                mcGarveyPair r e.1.1 e.1.2 v.2) x y := by
        have hcomp :
            (profileToStrictOrder fun b : Fin (w e.1.1 e.1.2 / 2).toNat × Bool =>
              mcGarveyPair r e.1.1 e.1.2 b.2) =
            (profileToStrictOrder fun v : Σ _ : Fin (w e.1.1 e.1.2 / 2).toNat, Bool =>
              mcGarveyPair r e.1.1 e.1.2 v.2) ∘ eqv := by
          funext b
          simp [profileToStrictOrder_apply, eqv]
        rw [hcomp]
        exact majorityWeight_equiv_voters eqv
          (profileToStrictOrder fun v : Σ _ : Fin (w e.1.1 e.1.2 / 2).toNat, Bool =>
            mcGarveyPair r e.1.1 e.1.2 v.2) x y
      rw [heq, majorityWeight_profile_sigma (ι := Fin (w e.1.1 e.1.2 / 2).toNat)
        (β := fun _ => Bool)]
      simp_rw [majorityWeight_mcGarveyPair r hene x y]
      simp
    refine (Finset.sum_congr rfl fun e _ => hterm e).trans ?_
    by_cases hxy : x = y
    · subst hxy
      have h0 : w x x = 0 := by have := hanti x x; omega
      rw [h0]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hene : e.1.1 ≠ e.1.2 := by
        intro h
        have h0' : w e.1.2 e.1.2 = 0 := by have := hanti e.1.2 e.1.2; omega
        have hpos := e.2
        rw [h] at hpos
        omega
      have h1 : ¬ (x = e.1.1 ∧ x = e.1.2) := fun h => hene (h.1.symm.trans h.2)
      have h2 : ¬ (x = e.1.2 ∧ x = e.1.1) := fun h => hene (h.2.symm.trans h.1)
      simp [h1, h2]
    by_cases hpos : 0 < w x y
    · let e₀ : PosEdge := ⟨(x, y), hpos⟩
      rw [Finset.sum_eq_single e₀]
      · have ⟨k, hk⟩ := heven x y
        simp only [e₀, and_self, ↓reduceIte]
        omega
      · intro e _ hne
        have h1 : ¬ (x = e.1.1 ∧ y = e.1.2) := by
          rintro ⟨rfl, rfl⟩
          exact hne (Subtype.ext rfl)
        have h2 : ¬ (x = e.1.2 ∧ y = e.1.1) := by
          rintro ⟨rfl, rfl⟩
          have hpos' := e.2
          have := hanti e.1.1 e.1.2
          omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ e₀) h
    by_cases hneg : 0 < w y x
    · let e₀ : PosEdge := ⟨(y, x), hneg⟩
      rw [Finset.sum_eq_single e₀]
      · have ⟨k, hk⟩ := heven y x
        have h1 : ¬ (x = y ∧ y = x) := fun h => hxy h.1
        have hanti' := hanti x y
        simp only [e₀, h1, ↓reduceIte, and_self]
        omega
      · intro e _ hne
        have h1 : ¬ (x = e.1.1 ∧ y = e.1.2) := by
          rintro ⟨rfl, rfl⟩
          exact hpos e.2
        have h2 : ¬ (x = e.1.2 ∧ y = e.1.1) := by
          rintro ⟨rfl, rfl⟩
          exact hne (Subtype.ext rfl)
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ e₀) h
    · have hzero : w x y = 0 := by have := hanti x y; omega
      rw [hzero]
      refine Finset.sum_eq_zero fun e _ => ?_
      have h1 : ¬ (x = e.1.1 ∧ y = e.1.2) := by
        rintro ⟨rfl, rfl⟩
        exact hpos e.2
      have h2 : ¬ (x = e.1.2 ∧ y = e.1.1) := by
        rintro ⟨rfl, rfl⟩
        exact hneg e.2
      simp [h1, h2]
  let eFin : Fin (Fintype.card N) ≃ N := (Fintype.equivFin N).symm
  refine ⟨Fintype.card N, P₀ ∘ eFin, fun x y => ?_⟩
  have hcomp : profileToStrictOrder (P₀ ∘ eFin) = profileToStrictOrder P₀ ∘ eFin := by
    funext v
    simp [profileToStrictOrder_apply]
  rw [hcomp, majorityWeight_equiv_voters eFin (profileToStrictOrder P₀) x y, hP₀ x y]

/-- Exact characterization of antisymmetric integer weight functions realizable by a finite
total-order voter profile (`main.tex:93` repair): realizable iff all off-diagonal weights share
the same parity. -/
theorem exists_rankingProfile_majorityWeight_iff {M : Type*} [Finite M] (w : M → M → ℤ)
    (hanti : ∀ x y, w y x = -w x y) :
    (∃ (K : ℕ) (P : Profile (Fin K) M),
        ∀ x y, majorityWeight (profileToStrictOrder P) x y = w x y) ↔
      ∀ x y u v : M, x ≠ y → u ≠ v → Even (w x y - w u v) := by
  classical
  constructor
  · rintro ⟨K, P, hP⟩ x y u v hxy huv
    have h1 := even_sub_card_majorityWeight_ranking P hxy
    have h2 := even_sub_card_majorityWeight_ranking P huv
    rw [hP x y] at h1
    rw [hP u v] at h2
    rcases h1 with ⟨k₁, hk₁⟩
    rcases h2 with ⟨k₂, hk₂⟩
    exact ⟨k₁ - k₂, by omega⟩
  · intro hpar
    by_cases hall : ∀ x y : M, x ≠ y → Even (w x y)
    · refine exists_rankingProfile_majorityWeight_of_even w hanti fun x y => ?_
      by_cases hxy : x = y
      · subst hxy
        have h0 : w x x = 0 := by have := hanti x x; omega
        rw [h0]
        exact Even.zero
      · exact hall x y hxy
    · push Not at hall
      rcases hall with ⟨a, b, hab, hodd⟩
      obtain ⟨r₀⟩ := Ranking.nonempty M
      let w₀ := majorityWeight (profileToStrictOrder (fun _ : Unit => r₀))
      let w' : M → M → ℤ := fun x y => w x y - w₀ x y
      have hanti' : ∀ x y, w' y x = -w' x y := by
        intro x y
        change w y x - majorityWeight (profileToStrictOrder fun _ : Unit => r₀) y x =
          -(w x y - majorityWeight (profileToStrictOrder fun _ : Unit => r₀) x y)
        rw [hanti x y, majorityWeight_antisymm]
        ring
      have heven' : ∀ x y, Even (w' x y) := by
        intro x y
        by_cases hxy : x = y
        · subst hxy
          have h0 : w' x x = 0 := by have := hanti' x x; omega
          rw [h0]
          exact Even.zero
        · have h0_odd : Even (w₀ x y - 1) := by
            simpa [w₀] using even_sub_card_majorityWeight_ranking (fun _ : Unit => r₀) hxy
          have hpar_xy : Even (w x y - w a b) := hpar x y a b hxy hab
          rcases hodd with ⟨k_ab, hk_ab⟩
          rcases h0_odd with ⟨k₀, hk₀⟩
          rcases hpar_xy with ⟨kp, hkp⟩
          refine ⟨k_ab + kp - k₀, ?_⟩
          change w x y - w₀ x y = (k_ab + kp - k₀) + (k_ab + kp - k₀)
          omega
      rcases exists_rankingProfile_majorityWeight_of_even w' hanti' heven' with ⟨K', P', hP'⟩
      let N := Unit ⊕ Fin K'
      let P₀ : Profile N M := Sum.elim (fun _ => r₀) P'
      have hP₀ : ∀ x y, majorityWeight (profileToStrictOrder P₀) x y = w x y := by
        intro x y
        have hvc_sum : ∀ u v : M,
            (voteCount (profileToStrictOrder P₀) u v : ℤ) =
              (voteCount (profileToStrictOrder (fun _ : Unit => r₀)) u v : ℤ) +
              (voteCount (profileToStrictOrder P') u v : ℤ) := by
          intro u v
          rw [voteCount_profileToStrictOrder, voteCount_profileToStrictOrder,
            voteCount_profileToStrictOrder, ← Nat.cast_add]
          congr 1
          have heq :
              Finset.univ.filter (fun z : Unit ⊕ Fin K' => (P₀ z).Prefers u v) =
                (Finset.univ.filter fun _ : Unit => r₀.Prefers u v).disjSum
                  (Finset.univ.filter fun z : Fin K' => (P' z).Prefers u v) := by
            ext z
            cases z with
            | inl u' =>
              by_cases hp : r₀.Prefers u v <;> simp [P₀, Finset.mem_disjSum, hp]
            | inr i => simp [P₀, Finset.mem_disjSum]
          rw [heq, Finset.card_disjSum]
        have hmw_sum : majorityWeight (profileToStrictOrder P₀) x y = w₀ x y + w' x y := by
          rw [majorityWeight_eq_sub, hvc_sum x y, hvc_sum y x, ← hP' x y]
          simp only [w₀, majorityWeight_eq_sub]
          ring
        rw [hmw_sum]
        simp [w']
      let eFin : Fin (Fintype.card N) ≃ N := (Fintype.equivFin N).symm
      refine ⟨Fintype.card N, P₀ ∘ eFin, fun x y => ?_⟩
      have hcomp : profileToStrictOrder (P₀ ∘ eFin) = profileToStrictOrder P₀ ∘ eFin := by
        funext v
        simp [profileToStrictOrder_apply]
      rw [hcomp, majorityWeight_equiv_voters eFin (profileToStrictOrder P₀) x y, hP₀ x y]

/-- **Formalization note counterexample (`main.tex:93`)**: the prose claim that every complete
directed graph with antisymmetric integer weights can be realized as `G_{M,N,P}` even when
voters submit total orders fails whenever two off-diagonal weights have opposite parity (here on
`Fin 3` with `w(0,1) = 1`, `w(1,2) = 2`, `w(0,2) = 0`). -/
theorem not_all_antisymm_realizable_by_rankings :
    ∃ (w : Fin 3 → Fin 3 → ℤ),
      (∀ x y, w y x = -w x y) ∧
      ¬ ∃ (K : ℕ) (P : Profile (Fin K) (Fin 3)),
          ∀ x y, majorityWeight (profileToStrictOrder P) x y = w x y := by
  let w : Fin 3 → Fin 3 → ℤ := fun i j =>
    match i.1, j.1 with
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 2 => 2
    | 2, 1 => -2
    | _, _ => 0
  have hanti : ∀ x y, w y x = -w x y := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide
  refine ⟨w, hanti, ?_⟩
  rw [exists_rankingProfile_majorityWeight_iff w hanti]
  intro h
  have h12 := h 0 1 1 2 (by decide) (by decide)
  have hval : w 0 1 - w 1 2 = -1 := by decide
  rw [hval] at h12
  rcases h12 with ⟨k, hk⟩
  omega

/-- Up to doubling all edge weights (which preserves both edge-weight distinctness and the
Schulze order), every antisymmetric integer weight matrix on finite `M` has its Schulze order
realized by a finite total-order `Profile (Fin K) M`. -/
theorem exists_rankingProfile_schulzeOrder_eq {M : Type*} [Fintype M] [DecidableEq M]
    (w : M → M → ℤ) (hanti : ∀ x y, w y x = -w x y) :
    ∃ (K : ℕ) (P : Profile (Fin K) M),
      (∀ x y, majorityWeight (profileToStrictOrder P) x y = 2 * w x y) ∧
      schulzeOrder (WeightedDigraph.majorityGraph (profileToStrictOrder P)) =
        schulzeOrder (WeightedDigraph.ofComplete w) := by
  let w2 : M → M → ℤ := fun x y => 2 * w x y
  have hanti2 : ∀ x y, w2 y x = -w2 x y := fun x y => by simp [w2, hanti x y]
  have heven2 : ∀ x y, Even (w2 x y) := fun x y => ⟨w x y, by simp [w2]; ring⟩
  rcases exists_rankingProfile_majorityWeight_of_even w2 hanti2 heven2 with ⟨K, P, hP⟩
  refine ⟨K, P, hP, ?_⟩
  have hG : WeightedDigraph.majorityGraph (profileToStrictOrder P) =
      ⟨fun a b => ((WeightedDigraph.ofComplete w).weight a b).map (2 * ·)⟩ := by
    ext a b
    dsimp only
    by_cases hab : a = b
    · subst hab
      simp
    · rw [WeightedDigraph.majorityGraph_weight_ne _ hab,
        WeightedDigraph.ofComplete_weight_ne _ hab, WithBot.map_coe, hP a b]
  rw [hG]
  exact schulzeOrder_map_strictMono (WeightedDigraph.ofComplete w) (fun a b h => by omega)

end McGarvey

/-! ### Edge-weight perturbation tiebreaking (`main.tex:355`) -/

section Perturbation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Perturb each directed edge `(u, v)` (`u ≠ v`) of an integer-weighted graph `G` by adding
`i / m^2`, where `i < m * (m - 1)` is the edge's index in an ordering of all directed edges
(`main.tex:355`). -/
def perturbGraph (G : WeightedDigraph V ℤ)
    (idx : { e : V × V // e.1 ≠ e.2 } → Fin (Fintype.card V * (Fintype.card V - 1))) :
    WeightedDigraph V ℚ where
  weight u v :=
    if h : u = v then ⊥
    else (G.weight u v).map fun w : ℤ =>
      (w : ℚ) + (idx ⟨(u, v), h⟩ : ℚ) / ((Fintype.card V : ℚ) ^ 2)

private theorem perturb_offset_bounds {m : ℕ} (i : Fin (m * (m - 1))) :
    (0 : ℚ) ≤ (i : ℚ) / (m : ℚ) ^ 2 ∧ (i : ℚ) / (m : ℚ) ^ 2 < 1 := by
  have hm0 : 0 < m := by
    by_contra h
    have hm : m = 0 := by omega
    subst hm
    exact Fin.elim0 (by simpa using i)
  have hm_pos : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hm_pos]
  have hi : (i : ℕ) < m * m := by
    have h1 : (i : ℕ) < m * (m - 1) := i.2
    have h2 : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
    omega
  have hi_q : (i : ℚ) < ((m * m : ℕ) : ℚ) := by exact_mod_cast hi
  simpa [sq] using hi_q

/-- If `idx` is injective (an ordering of all directed edges), then `perturbGraph G idx` has
distinct weights on all distinct directed edges (`main.tex:355`). -/
theorem perturbGraph_hasDistinctWeights (G : WeightedDigraph V ℤ)
    {idx : { e : V × V // e.1 ≠ e.2 } → Fin (Fintype.card V * (Fintype.card V - 1))}
    (hinj : Function.Injective idx) :
    (perturbGraph G idx).HasDistinctWeights := by
  rw [WeightedDigraph.hasDistinctWeights_iff]
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne heq
  simp only [perturbGraph, h₁, h₂, ↓reduceDIte] at hne heq
  have hne₁ : G.weight u₁ v₁ ≠ ⊥ := by
    intro hb
    apply hne
    rw [hb]
    rfl
  rcases WithBot.ne_bot_iff_exists.mp hne₁ with ⟨w₁, hw₁⟩
  have hne₂ : G.weight u₂ v₂ ≠ ⊥ := by
    intro hb
    rw [hb] at heq
    exact hne heq
  rcases WithBot.ne_bot_iff_exists.mp hne₂ with ⟨w₂, hw₂⟩
  rw [← hw₁, ← hw₂, WithBot.map_coe, WithBot.map_coe, WithBot.coe_inj] at heq
  have hb₁ := perturb_offset_bounds (idx ⟨(u₁, v₁), h₁⟩)
  have hb₂ := perturb_offset_bounds (idx ⟨(u₂, v₂), h₂⟩)
  have hw_eq : w₁ = w₂ := by
    have hlt1 : (w₁ : ℚ) < (w₂ : ℚ) + 1 := by linarith
    have hlt2 : (w₂ : ℚ) < (w₁ : ℚ) + 1 := by linarith
    have h1' : w₁ < w₂ + 1 := by exact_mod_cast hlt1
    have h2' : w₂ < w₁ + 1 := by exact_mod_cast hlt2
    omega
  subst hw_eq
  have hm_pos : (0 : ℚ) < (Fintype.card V : ℚ) ^ 2 := by
    have hne_fin : Nonempty (Fin (Fintype.card V * (Fintype.card V - 1))) :=
      ⟨idx ⟨(u₁, v₁), h₁⟩⟩
    have hm0 : 0 < Fintype.card V := by
      by_contra h
      have hm : Fintype.card V = 0 := by omega
      rw [hm] at hne_fin
      exact hne_fin.elim fun z => Fin.elim0 (by simpa using z)
    positivity
  have hidx_q : (idx ⟨(u₁, v₁), h₁⟩ : ℚ) = (idx ⟨(u₂, v₂), h₂⟩ : ℚ) := by
    have hdiv : (idx ⟨(u₁, v₁), h₁⟩ : ℚ) / (Fintype.card V : ℚ) ^ 2 =
        (idx ⟨(u₂, v₂), h₂⟩ : ℚ) / (Fintype.card V : ℚ) ^ 2 := by linarith
    exact (div_left_inj₀ (ne_of_gt hm_pos)).mp hdiv
  have hidx_nat : (idx ⟨(u₁, v₁), h₁⟩ : ℕ) = (idx ⟨(u₂, v₂), h₂⟩ : ℕ) := by
    exact_mod_cast hidx_q
  have hsub := hinj (Fin.ext hidx_nat)
  have hpair := congrArg Subtype.val hsub
  exact Prod.mk.inj hpair

/-- Perturbation by `i / m^2` preserves every strict comparison of the unperturbed Schulze
order (`main.tex:355`). -/
theorem perturbGraph_refines_schulzeOrder {G : WeightedDigraph V ℤ}
    (idx : { e : V × V // e.1 ≠ e.2 } → Fin (Fintype.card V * (Fintype.card V - 1)))
    {x y : V} (hlt : (schulzeOrder G).lt x y) :
    (schulzeOrder (perturbGraph G idx)).lt x y := by
  let Gp := perturbGraph G idx
  have hxy : x ≠ y := (schulzeOrder G).ne_of_lt hlt
  have hB_bounds : ∀ {a b : V}, a ≠ b →
      ∀ (w : ℤ), beatpath G a b = ↑(↑w : WithBot ℤ) →
        (↑(↑(w : ℚ) : WithBot ℚ) : WithTop (WithBot ℚ)) ≤ beatpath Gp a b ∧
        beatpath Gp a b < ↑(↑((w : ℚ) + 1) : WithBot ℚ) := by
    intro a b hab w hw
    constructor
    · rcases exists_isPath_bottleneck_eq_beatpath G a b with ⟨p, hp_path, hp_bot⟩
      have hp_ge : ∀ e ∈ p.edges, (↑(↑(w : ℚ) : WithBot ℚ) : WithTop (WithBot ℚ)) ≤
          (Gp.weight e.1 e.2 : WithTop (WithBot ℚ)) := by
        intro ⟨u, v⟩ huv
        have hne : u ≠ v := hp_path.edge_ne huv
        have hle_int : (↑(↑w : WithBot ℤ) : WithTop (WithBot ℤ)) ≤
            (G.weight u v : WithTop (WithBot ℤ)) := by
          rw [← hw, ← hp_bot]
          exact p.bottleneck_le_of_mem_edges G huv
        have hne_bot : G.weight u v ≠ ⊥ := by
          intro hb
          rw [hb] at hle_int
          exact not_le_of_gt (WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe w)) hle_int
        rcases WithBot.ne_bot_iff_exists.mp hne_bot with ⟨wu, hwu⟩
        have hw_le : w ≤ wu := by
          rw [← hwu] at hle_int
          exact WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hle_int)
        simp only [Gp, perturbGraph, hne, ↓reduceDIte, ← hwu, WithBot.map_coe]
        have hb := perturb_offset_bounds (idx ⟨(u, v), hne⟩)
        exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by
          have : (w : ℚ) ≤ (wu : ℚ) := by exact_mod_cast hw_le
          linarith))
      exact ((p.le_bottleneck_iff Gp).mpr hp_ge).trans (bottleneck_le_beatpath Gp p)
    · rcases exists_isPath_bottleneck_eq_beatpath Gp a b with ⟨p, hp_path, hp_bot⟩
      rw [← hp_bot]
      have hplen : p.length ≠ 0 := by
        cases p with
        | nil => exact absurd rfl hab
        | cons _ => simp
      have hp_int_le : p.bottleneck G ≤ ↑(↑w : WithBot ℤ) := by
        rw [← hw]
        exact bottleneck_le_beatpath G p
      rcases p.exists_mem_edges_bottleneck_eq G hplen with ⟨⟨u, v⟩, huv, hbot_uv⟩
      have hne : u ≠ v := hp_path.edge_ne huv
      have hle_bot := p.bottleneck_le_of_mem_edges Gp huv
      by_cases hbotG : G.weight u v = ⊥
      · have hGp_bot : Gp.weight u v = ⊥ := by
          simp [Gp, perturbGraph, hne, hbotG]
        calc p.bottleneck Gp
            ≤ (Gp.weight u v : WithTop (WithBot ℚ)) := hle_bot
          _ = ⊥ := by rw [hGp_bot]; rfl
          _ < ↑(↑((w : ℚ) + 1) : WithBot ℚ) :=
              WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe _)
      · rcases WithBot.ne_bot_iff_exists.mp hbotG with ⟨wu, hwu⟩
        have hwu_le : wu ≤ w := by
          have : (G.weight u v : WithTop (WithBot ℤ)) ≤ ↑(↑w : WithBot ℤ) :=
            hbot_uv.le.trans hp_int_le
          rw [← hwu] at this
          exact WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp this)
        have hb := perturb_offset_bounds (idx ⟨(u, v), hne⟩)
        calc p.bottleneck Gp
            ≤ (Gp.weight u v : WithTop (WithBot ℚ)) := hle_bot
          _ = ↑(↑((wu : ℚ) + (idx ⟨(u, v), hne⟩ : ℚ) / (Fintype.card V : ℚ) ^ 2) : WithBot ℚ) := by
              simp [Gp, perturbGraph, hne, ← hwu]
          _ < ↑(↑((w : ℚ) + 1) : WithBot ℚ) := by
              apply WithTop.coe_lt_coe.mpr
              apply WithBot.coe_lt_coe.mpr
              have : (wu : ℚ) ≤ (w : ℚ) := by exact_mod_cast hwu_le
              linarith
  rw [schulzeOrder_lt_iff] at hlt ⊢
  have hByx_ne_top : beatpath G y x ≠ ⊤ := beatpath_ne_top_of_ne G hxy.symm
  have hByx_ne_bot : beatpath G y x ≠ ⊥ := fun hb => by
    rw [hb] at hlt
    exact not_lt_bot hlt
  rcases WithTop.ne_top_iff_exists.mp hByx_ne_top with ⟨byx_b, hbyx_b⟩
  have hbyx_b_ne : byx_b ≠ ⊥ := by
    intro hb
    apply hByx_ne_bot
    rw [← hbyx_b, hb]; rfl
  rcases WithBot.ne_bot_iff_exists.mp hbyx_b_ne with ⟨wyx, hwyx⟩
  have hByx_eq : beatpath G y x = ↑(↑wyx : WithBot ℤ) := by rw [← hbyx_b, ← hwyx]
  have hByx_ge := (hB_bounds hxy.symm wyx hByx_eq).1
  by_cases hBxy_bot : beatpath G x y = ⊥
  · have hGp_xy_bot : beatpath Gp x y = ⊥ := by
      rw [beatpath_eq_bot_iff]
      intro p
      have hp_bot : p.bottleneck G = ⊥ := (beatpath_eq_bot_iff G).mp hBxy_bot p
      have hplen : p.length ≠ 0 := by
        cases p with
        | nil => exact absurd rfl hxy
        | cons _ => simp
      rcases p.exists_mem_edges_bottleneck_eq G hplen with ⟨⟨u, v⟩, huv, hbot_uv⟩
      have hguv : G.weight u v = ⊥ := WithTop.coe_injective (hbot_uv.trans hp_bot)
      have hGp_uv : Gp.weight u v = ⊥ := by
        by_cases huv_eq : u = v
        · simp [Gp, perturbGraph, huv_eq]
        · simp [Gp, perturbGraph, huv_eq, hguv]
      have hle := p.bottleneck_le_of_mem_edges Gp huv
      rw [hGp_uv] at hle
      exact le_bot_iff.mp hle
    rw [hGp_xy_bot]
    exact (WithTop.coe_lt_coe.mpr (WithBot.bot_lt_coe (wyx : ℚ))).trans_le hByx_ge
  · have hBxy_ne_top : beatpath G x y ≠ ⊤ := beatpath_ne_top_of_ne G hxy
    rcases WithTop.ne_top_iff_exists.mp hBxy_ne_top with ⟨bxy_b, hbxy_b⟩
    have hbxy_b_ne : bxy_b ≠ ⊥ := by
      intro hb
      apply hBxy_bot
      rw [← hbxy_b, hb]; rfl
    rcases WithBot.ne_bot_iff_exists.mp hbxy_b_ne with ⟨wxy, hwxy⟩
    have hBxy_eq : beatpath G x y = ↑(↑wxy : WithBot ℤ) := by rw [← hbxy_b, ← hwxy]
    have hw_lt : wxy < wyx := by
      rw [hBxy_eq, hByx_eq] at hlt
      exact WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp hlt)
    have hBxy_lt := (hB_bounds hxy wxy hBxy_eq).2
    have hstep : (↑(↑((wxy : ℚ) + 1) : WithBot ℚ) : WithTop (WithBot ℚ)) ≤
        ↑(↑(wyx : ℚ) : WithBot ℚ) := by
      apply WithTop.coe_le_coe.mpr
      apply WithBot.coe_le_coe.mpr
      have : (wxy : ℚ) + 1 ≤ (wyx : ℚ) := by exact_mod_cast (show wxy + 1 ≤ wyx by omega)
      exact this
    exact (hBxy_lt.trans_le hstep).trans_le hByx_ge

/-- The perturbed graph of a finite nonempty complete integer-weighted graph has a top-heavy
Schulze order whose unique winner is a maximal element of the original Schulze order
(`main.tex:355`). -/
theorem perturbGraph_isTopHeavy [Nonempty V] {G : WeightedDigraph V ℤ} (hcomp : G.IsComplete)
    {idx : { e : V × V // e.1 ≠ e.2 } → Fin (Fintype.card V * (Fintype.card V - 1))}
    (hinj : Function.Injective idx) :
    (schulzeOrder (perturbGraph G idx)).IsTopHeavy ∧
      ∀ t : V, (schulzeOrder (perturbGraph G idx)).IsTop t → (schulzeOrder G).IsMaximal t := by
  have hcomp' : (perturbGraph G idx).IsComplete := by
    rw [WeightedDigraph.isComplete_iff]
    intro u v huv
    simp only [perturbGraph, huv, ↓reduceDIte]
    have hne := (WeightedDigraph.isComplete_iff).mp hcomp huv
    rcases WithBot.ne_bot_iff_exists.mp hne with ⟨w, hw⟩
    rw [← hw, WithBot.map_coe]
    exact WithBot.coe_ne_bot
  refine ⟨schulzeOrder_isTopHeavy_of_distinct_weights hcomp'
    (perturbGraph_hasDistinctWeights G hinj), ?_⟩
  intro t ht
  rw [StrictPartialOrder.isMaximal_iff]
  intro y hty
  exact (StrictPartialOrder.isMaximal_iff _).mp
    (ht.isMaximal (schulzeOrder (perturbGraph G idx))) y
    (perturbGraph_refines_schulzeOrder idx hty)

end Perturbation

end Papers.arxiv_2411_18790
