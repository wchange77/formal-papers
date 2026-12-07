/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Ghaffari, Bernhard Haeupler, Goran
   Zuzic, "Hop-Constrained Oblivious Routing", arXiv:2011.10446v2,
   https://arxiv.org/abs/2011.10446, DOI: https://doi.org/10.1137/21m1443467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ObliviousRouting.HopConstrained
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Tree-Based Hop-Constrained Oblivious Routing Lower Bound

This module formalizes the tree-based hop-constrained oblivious routing impossibility result from
Section 3.1 of Ghaffari, Haeupler, and Zuzic (*Hop-Constrained Oblivious Routing*).

Specifically, for every `k : ℕ`, we construct the unit-capacity spider-ladder graph
`spiderLadderGraph k` on `(Fin k × Fin k) ⊕ Unit` consisting of `k` horizontal paths
of length `k - 1`, vertical cross-links from row `0` to every other row, and uplink edges from
the apex `Sum.inr ()` to all nodes of row `0`. For `k ≥ 3`, this graph is connected with exact
diameter `4` and `k ^ 2 + 1` vertices. Routing `k` parallel row demands from column `0` to
column `k - 1` shows that for every `h ≥ 1`, any complete-tree-based `h`-hop oblivious routing
scheme with hop stretch `β` and congestion approximation `α` must satisfy
`Real.sqrt (Fintype.card ((Fin k × Fin k) ⊕ Unit)) ≤ 6 * α * β * (h : ℝ)` (and the sharper bound
`Real.sqrt (Fintype.card ((Fin k × Fin k) ⊕ Unit)) ≤ 2 * α * β * (h : ℝ)` whenever `4 ≤ h`).

## Main declarations

* `spiderLadderGraph`, `spiderLadderGraph_adj`,
  `spiderLadderGraph_connected`, `spiderLadderGraph_edist_le_four`,
  `spiderLadderGraph_edist_eq_four_of_three_le`,
  `spiderLadderGraph_ediam_eq_four`, `spiderLadderGraph_diam_eq_four`:
  the spider-ladder family and its connectivity, distance, and exact diameter-`4` properties.
* `spiderLadderRowDemand`, `optHopCongestion_spiderLadderRowDemand_le_one`,
  `spiderLadder_uplink_bottleneck`: the hard parallel row demand with unconstrained
  optimal congestion at most `1`, and the uplink bottleneck for short walks.
* `treeBasedRouting_spiderLadderGraph_walk_length_le_of_four_le`,
  `treeBasedRouting_spiderLadderGraph_walk_length_le`,
  `treeBasedRouting_spiderLadderGraph_width_le_of_four_le`,
  `treeBasedRouting_spiderLadderGraph_lower_bound_of_four_le`,
  `treeBasedRouting_spiderLadderGraph_lower_bound`,
  `exists_unit_capacity_diam_four_family_tree_lower_bound`: the tree-based
  lower bounds across all `h ≥ 1` (and sharper constants for `h ≥ 4`).
* `spiderLadderSpanningTree`, `spiderLadderSpanningTree_isTree`,
  `spiderLadderGraph_three_witness`,
  `not_exists_treeBasedRouting_spiderLadderGraph_seven`: nontrivial positive and
  negative witnesses on `spiderLadderGraph 3` and `spiderLadderGraph 7`.

## Source correspondence

Corresponds to `main2.tex`
(Section 3.1, Lemma 3.5, lines 425–434, using Lemma 3.4).

## Formalization notes

None.
-/

public section

open Finset Function SimpleGraph
open scoped BigOperators ENNReal

namespace Papers.«arxiv_2011_10446»

/-! ### 1. The Spider-Ladder Graph Family and Exact Diameter `4` -/

section SpiderLadderGraph

/-- The spider-ladder graph on `(Fin k × Fin k) ⊕ Unit`, consisting of `k` row paths
`Sum.inl (i, j)` (`j : Fin k`), cross-links between row `0` and every row `i ≠ 0` at each
column `j`, and uplinks between the apex `Sum.inr ()` and every vertex `Sum.inl (0, j)` of row
`0`. -/
@[expose] def spiderLadderGraph (k : ℕ) : SimpleGraph ((Fin k × Fin k) ⊕ Unit) where
  Adj u v := match u, v with
    | Sum.inl p, Sum.inl q =>
        (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
          (p.2 = q.2 ∧ ((p.1.1 = 0 ∧ q.1.1 ≠ 0) ∨ (q.1.1 = 0 ∧ p.1.1 ≠ 0)))
    | Sum.inl p, Sum.inr _ => p.1.1 = 0
    | Sum.inr _, Sum.inl q => q.1.1 = 0
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with p | _ <;> rcases v with q | _
    · rcases h with ⟨hpq, hj | hj⟩ | ⟨hpq, ⟨hi, hi'⟩ | ⟨hi', hi⟩⟩
      · exact Or.inl ⟨hpq.symm, Or.inr hj⟩
      · exact Or.inl ⟨hpq.symm, Or.inl hj⟩
      · exact Or.inr ⟨hpq.symm, Or.inr ⟨hi, hi'⟩⟩
      · exact Or.inr ⟨hpq.symm, Or.inl ⟨hi', hi⟩⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with p | _
    · rcases h with ⟨_, hj | hj⟩ | ⟨_, ⟨h0, hne⟩ | ⟨h0, hne⟩⟩ <;> omega
    · exact h⟩

/-- Definitional characterization of adjacency in `spiderLadderGraph k`. -/
lemma spiderLadderGraph_adj (k : ℕ) (u v : (Fin k × Fin k) ⊕ Unit) :
    (spiderLadderGraph k).Adj u v ↔
      match u, v with
      | Sum.inl p, Sum.inl q =>
          (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
            (p.2 = q.2 ∧ ((p.1.1 = 0 ∧ q.1.1 ≠ 0) ∨ (q.1.1 = 0 ∧ p.1.1 ≠ 0)))
      | Sum.inl p, Sum.inr _ => p.1.1 = 0
      | Sum.inr _, Sum.inl q => q.1.1 = 0
      | Sum.inr _, Sum.inr _ => False :=
  Iff.rfl

@[simp, grind =]
lemma spiderLadderGraph_adj_inl_inl (k : ℕ) (p q : Fin k × Fin k) :
    (spiderLadderGraph k).Adj (Sum.inl p) (Sum.inl q) ↔
      (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
        (p.2 = q.2 ∧ ((p.1.1 = 0 ∧ q.1.1 ≠ 0) ∨ (q.1.1 = 0 ∧ p.1.1 ≠ 0))) :=
  Iff.rfl

@[simp, grind =]
lemma spiderLadderGraph_adj_inl_inr (k : ℕ) (p : Fin k × Fin k) (u : Unit) :
    (spiderLadderGraph k).Adj (Sum.inl p) (Sum.inr u) ↔ p.1.1 = 0 :=
  Iff.rfl

@[simp, grind =]
lemma spiderLadderGraph_adj_inr_inl (k : ℕ) (u : Unit) (p : Fin k × Fin k) :
    (spiderLadderGraph k).Adj (Sum.inr u) (Sum.inl p) ↔ p.1.1 = 0 :=
  Iff.rfl

/-- The apex of `spiderLadderGraph k` has no self-loops. -/
lemma spiderLadderGraph_adj_inr_inr (k : ℕ) (u v : Unit) :
    (spiderLadderGraph k).Adj (Sum.inr u) (Sum.inr v) ↔ False :=
  Iff.rfl

private lemma card_spiderLadderGraph_vertices (k : ℕ) :
    Fintype.card ((Fin k × Fin k) ⊕ Unit) = k ^ 2 + 1 := by
  simp [sq]

private def spiderLadderToApex (k : ℕ) :
    ∀ u : (Fin k × Fin k) ⊕ Unit,
      {w : (spiderLadderGraph k).Walk u (Sum.inr ()) // w.length ≤ 2}
  | Sum.inr () => ⟨Walk.nil, by simp⟩
  | Sum.inl (i, j) =>
      if hi : i.1 = 0 then ⟨Walk.cons (by simp [hi]) Walk.nil, by simp⟩
      else
        let i₀ : Fin k := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
        have hadj₁ : (spiderLadderGraph k).Adj (Sum.inl (i, j)) (Sum.inl (i₀, j)) :=
          Or.inr ⟨rfl, Or.inr ⟨rfl, hi⟩⟩
        have hadj₂ : (spiderLadderGraph k).Adj (Sum.inl (i₀, j)) (Sum.inr ()) := rfl
        ⟨Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil), by simp⟩

/-- Every spider-ladder graph `spiderLadderGraph k` is connected. -/
theorem spiderLadderGraph_connected {k : ℕ} : (spiderLadderGraph k).Connected :=
  ⟨fun u v ↦ ⟨(spiderLadderToApex k u).1.append (spiderLadderToApex k v).1.reverse⟩⟩

/-- Every pair of vertices in `spiderLadderGraph k` has hop distance at most `4`. -/
theorem spiderLadderGraph_edist_le_four {k : ℕ} (u v : (Fin k × Fin k) ⊕ Unit) :
    (spiderLadderGraph k).edist u v ≤ 4 := by
  let p := (spiderLadderToApex k u).1.append (spiderLadderToApex k v).1.reverse
  refine p.edist_le.trans ?_
  have h₁ := (spiderLadderToApex k u).2
  have h₂ := (spiderLadderToApex k v).2
  have hlen : p.length ≤ 4 := by
    simp only [p, Walk.length_append, Walk.length_reverse]
    omega
  exact_mod_cast hlen

/-- The extended diameter of `spiderLadderGraph k` is at most `4`. -/
theorem spiderLadderGraph_ediam_le_four (k : ℕ) : (spiderLadderGraph k).ediam ≤ 4 :=
  ediam_le_of_edist_le fun u v ↦ spiderLadderGraph_edist_le_four u v

private lemma two_le_length_walk_to_apex {k : ℕ} {i j : Fin k} (hi : i.1 ≠ 0)
    (p : (spiderLadderGraph k).Walk (Sum.inl (i, j)) (Sum.inr ())) : 2 ≤ p.length := by
  cases p with
  | @cons _ x _ hadj q =>
    cases q with
    | nil => exact absurd (by simpa using hadj) hi
    | cons _ _ => simp

private lemma length_split_at_apex {k : ℕ} :
    ∀ {u v : (Fin k × Fin k) ⊕ Unit} (q : (spiderLadderGraph k).Walk u v),
      Sum.inr () ∈ q.support →
      ∃ (p₁ : (spiderLadderGraph k).Walk u (Sum.inr ()))
        (p₂ : (spiderLadderGraph k).Walk (Sum.inr ()) v),
        p₁.length + p₂.length = q.length
  | _, _, Walk.nil => fun hmem ↦ by
    simp only [Walk.support_nil, List.mem_singleton] at hmem
    rw [hmem]
    exact ⟨Walk.nil, Walk.nil, rfl⟩
  | u, v, Walk.cons hadj q => fun hmem ↦ by
    by_cases hu : u = Sum.inr ()
    · subst hu; exact ⟨Walk.nil, Walk.cons hadj q, by simp⟩
    · have hq : Sum.inr () ∈ q.support := by
        simp only [Walk.support_cons, List.mem_cons] at hmem
        exact hmem.resolve_left fun h ↦ hu h.symm
      obtain ⟨p₁, p₂, hlen⟩ := length_split_at_apex q hq
      exact ⟨Walk.cons hadj p₁, p₂, by simp only [Walk.length_cons, ← hlen]; omega⟩

private def isSameRowEdge {k : ℕ} (e : Sym2 ((Fin k × Fin k) ⊕ Unit)) : Bool := by
  classical
  exact decide (∃ (i j j' : Fin k), e = s(Sum.inl (i, j), Sum.inl (i, j')))

private lemma isSameRowEdge_eq_true_iff {k : ℕ} (e : Sym2 ((Fin k × Fin k) ⊕ Unit)) :
    isSameRowEdge e = true ↔ ∃ (i j j' : Fin k), e = s(Sum.inl (i, j), Sum.inl (i, j')) := by
  classical
  rw [isSameRowEdge, decide_eq_true_eq]

private lemma col_le_add_countP_sameRow_gen {k : ℕ} {u v : (Fin k × Fin k) ⊕ Unit}
    (p : (spiderLadderGraph k).Walk u v) (hno : Sum.inr () ∉ p.support) :
    ∀ {i₁ j₁ i₂ j₂ : Fin k}, u = Sum.inl (i₁, j₁) → v = Sum.inl (i₂, j₂) →
      j₂.1 ≤ j₁.1 + p.edges.countP isSameRowEdge := by
  induction p with
  | nil =>
    intro i₁ j₁ i₂ j₂ hu hv
    have hj : j₁ = j₂ := congrArg Prod.snd (Sum.inl.inj (hu.symm.trans hv))
    simp [hj]
  | @cons u x v hadj q ih =>
    intro i₁ j₁ i₂ j₂ hu hv
    subst hu
    cases x with
    | inr u' => cases u'; exact absurd (by simp) hno
    | inl p' =>
      rcases p' with ⟨ix, jx⟩
      have ihq := ih (fun h ↦ hno (by simp [h])) rfl hv
      simp only [spiderLadderGraph_adj_inl_inl] at hadj
      simp only [Walk.edges_cons, List.countP_cons]
      rcases hadj with ⟨rfl, hj | hj⟩ | ⟨rfl, _⟩
      · have hs : isSameRowEdge s(Sum.inl (i₁, j₁), Sum.inl (i₁, jx)) = true :=
          (isSameRowEdge_eq_true_iff _).mpr ⟨i₁, j₁, jx, rfl⟩
        simp only [hs, ↓reduceIte]; omega
      · have hs : isSameRowEdge s(Sum.inl (i₁, j₁), Sum.inl (i₁, jx)) = true :=
          (isSameRowEdge_eq_true_iff _).mpr ⟨i₁, j₁, jx, rfl⟩
        simp only [hs, ↓reduceIte]; omega
      · split_ifs <;> omega

private lemma exists_crossEdge_of_row_ne_gen {k : ℕ} (r : ℕ)
    {u v : (Fin k × Fin k) ⊕ Unit} (p : (spiderLadderGraph k).Walk u v)
    (hno : Sum.inr () ∉ p.support) :
    ∀ {i₁ j₁ i₂ j₂ : Fin k}, u = Sum.inl (i₁, j₁) → v = Sum.inl (i₂, j₂) →
      (i₁.1 = r ∧ i₂.1 ≠ r ∨ i₁.1 ≠ r ∧ i₂.1 = r) →
      ∃ e ∈ p.edges, ∃ a b ja jb : Fin k,
        e = s(Sum.inl (a, ja), Sum.inl (b, jb)) ∧ a ≠ b ∧ (a.1 = r ∨ b.1 = r) := by
  induction p with
  | nil =>
    intro i₁ j₁ i₂ j₂ hu hv hne
    have hi : i₁ = i₂ := congrArg Prod.fst (Sum.inl.inj (hu.symm.trans hv))
    rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (hi ▸ h1) h2
    · exact absurd h2 (hi ▸ h1)
  | @cons u x v hadj q ih =>
    intro i₁ j₁ i₂ j₂ hu hv hne
    subst hu
    cases x with
    | inr u' => cases u'; exact absurd (by simp) hno
    | inl p' =>
      rcases p' with ⟨ix, jx⟩
      have hnoq : Sum.inr () ∉ q.support := fun h ↦ hno (by simp [h])
      simp only [spiderLadderGraph_adj_inl_inl] at hadj
      by_cases hix : ix.1 = r
      · rcases hne with ⟨hi₁, hi₂⟩ | ⟨hi₁, hi₂⟩
        · obtain ⟨e, he, a, b, ja, jb, rfl, hab, hor⟩ := ih hnoq rfl hv (Or.inl ⟨hix, hi₂⟩)
          exact ⟨_, List.mem_cons_of_mem _ he, a, b, ja, jb, rfl, hab, hor⟩
        · rcases hadj with ⟨rfl, _⟩ | ⟨hjeq, _⟩
          · exact absurd hix hi₁
          · exact ⟨_, List.mem_cons_self, i₁, ix, j₁, jx, rfl,
              fun heq ↦ hi₁ (heq ▸ hix), Or.inr hix⟩
      · rcases hne with ⟨hi₁, hi₂⟩ | ⟨hi₁, hi₂⟩
        · rcases hadj with ⟨rfl, _⟩ | ⟨hjeq, _⟩
          · exact absurd hi₁ hix
          · exact ⟨_, List.mem_cons_self, i₁, ix, j₁, jx, rfl,
              fun heq ↦ hix (heq ▸ hi₁), Or.inl hi₁⟩
        · obtain ⟨e, he, a, b, ja, jb, rfl, hab, hor⟩ := ih hnoq rfl hv (Or.inr ⟨hix, hi₂⟩)
          exact ⟨_, List.mem_cons_of_mem _ he, a, b, ja, jb, rfl, hab, hor⟩

private lemma countP_disjoint_three_le_length {α : Type*} (l : List α) (P Q R : α → Bool)
    (hPQ : ∀ x ∈ l, ¬ (P x = true ∧ Q x = true))
    (hPR : ∀ x ∈ l, ¬ (P x = true ∧ R x = true))
    (hQR : ∀ x ∈ l, ¬ (Q x = true ∧ R x = true)) :
    l.countP P + l.countP Q + l.countP R ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun x hx ↦ hPQ x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hPR x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hQR x (List.mem_cons_of_mem _ hx))
    have ha1 := hPQ a List.mem_cons_self
    have ha2 := hPR a List.mem_cons_self
    have ha3 := hQR a List.mem_cons_self
    simp only [List.countP_cons, List.length_cons]
    cases hp : P a <;> cases hq : Q a <;> cases hr : R a <;> simp_all <;> omega

private lemma disjoint_sameRow_crossRow {k : ℕ} (r : ℕ) (e : Sym2 ((Fin k × Fin k) ⊕ Unit)) :
    ¬ (isSameRowEdge e = true ∧
      (by classical exact decide (∃ (a b ja jb : Fin k),
        e = s(Sum.inl (a, ja), Sum.inl (b, jb)) ∧ a ≠ b ∧ (a.1 = r ∨ b.1 = r))) = true) := by
  classical
  rintro ⟨hP, hQ⟩
  rw [isSameRowEdge_eq_true_iff] at hP
  simp only [decide_eq_true_eq] at hQ
  obtain ⟨i, j, j', rfl⟩ := hP
  obtain ⟨a, b, ja, jb, heq, hab, _⟩ := hQ
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hab ((congrArg Prod.fst (Sum.inl.inj h1)).symm.trans
      (congrArg Prod.fst (Sum.inl.inj h2)))
  · exact hab ((congrArg Prod.fst (Sum.inl.inj h2)).symm.trans
      (congrArg Prod.fst (Sum.inl.inj h1)))

private lemma four_le_length_walk_corners {k : ℕ} (hk : 3 ≤ k)
    (q : (spiderLadderGraph k).Walk
      (Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩))
      (Sum.inl (⟨2, by omega⟩, ⟨k - 1, by omega⟩))) :
    4 ≤ q.length := by
  classical
  by_cases hmem : Sum.inr () ∈ q.support
  · obtain ⟨p₁, p₂, hlen⟩ := length_split_at_apex q hmem
    have h₁ := two_le_length_walk_to_apex (k := k) (i := ⟨1, by omega⟩) (j := ⟨0, by omega⟩)
      (by simp) p₁
    have h₂ : 2 ≤ p₂.length := by
      simpa using two_le_length_walk_to_apex (k := k) (i := ⟨2, by omega⟩)
        (j := ⟨k - 1, by omega⟩) (by simp) p₂.reverse
    omega
  · let Q : Sym2 ((Fin k × Fin k) ⊕ Unit) → Bool := fun e ↦
      decide (∃ (a b ja jb : Fin k),
        e = s(Sum.inl (a, ja), Sum.inl (b, jb)) ∧ a ≠ b ∧ (a.1 = 1 ∨ b.1 = 1))
    let R : Sym2 ((Fin k × Fin k) ⊕ Unit) → Bool := fun e ↦
      decide (∃ (a b ja jb : Fin k),
        e = s(Sum.inl (a, ja), Sum.inl (b, jb)) ∧ a ≠ b ∧ (a.1 = 2 ∨ b.1 = 2))
    have hcol : k - 1 ≤ q.edges.countP isSameRowEdge := by
      simpa using col_le_add_countP_sameRow_gen q hmem rfl rfl
    have hQpos : 1 ≤ q.edges.countP Q := by
      obtain ⟨e, he, a, b, ja, jb, rfl, hab, hor⟩ :=
        exists_crossEdge_of_row_ne_gen 1 q hmem rfl rfl (Or.inl ⟨by simp, by simp⟩)
      exact List.countP_pos_iff.mpr ⟨_, he, decide_eq_true ⟨a, b, ja, jb, rfl, hab, hor⟩⟩
    have hRpos : 1 ≤ q.edges.countP R := by
      obtain ⟨e, he, a, b, ja, jb, rfl, hab, hor⟩ :=
        exists_crossEdge_of_row_ne_gen 2 q hmem rfl rfl (Or.inr ⟨by simp, by simp⟩)
      exact List.countP_pos_iff.mpr ⟨_, he, decide_eq_true ⟨a, b, ja, jb, rfl, hab, hor⟩⟩
    have hQR : ∀ e ∈ q.edges, ¬ (Q e = true ∧ R e = true) := by
      rintro e he ⟨hQ, hR⟩
      rcases e with ⟨u, v⟩
      have hadj : (spiderLadderGraph k).Adj u v := q.adj_of_mem_edges he
      simp only [Q, R, decide_eq_true_eq] at hQ hR
      obtain ⟨a, b, ja, jb, heqQ, hab, horQ⟩ := hQ
      obtain ⟨c, d, jc, jd, heqR, _, horR⟩ := hR
      have h_adj_ab : (spiderLadderGraph k).Adj (Sum.inl (a, ja)) (Sum.inl (b, jb)) := by
        rw [← mem_edgeSet (G := spiderLadderGraph k), ← heqQ, mem_edgeSet]; exact hadj
      simp only [spiderLadderGraph_adj_inl_inl] at h_adj_ab
      rcases h_adj_ab with ⟨rfl, _⟩ | ⟨_, hor0⟩
      · exact hab rfl
      · rcases Sym2.eq_iff.mp (heqQ.symm.trans heqR) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hac : a = c := congrArg Prod.fst (Sum.inl.inj h1)
          have hbd : b = d := congrArg Prod.fst (Sum.inl.inj h2)
          rw [← hac, ← hbd] at horR; omega
        · have had : a = d := congrArg Prod.fst (Sum.inl.inj h1)
          have hbc : b = c := congrArg Prod.fst (Sum.inl.inj h2)
          rw [← had, ← hbc] at horR; omega
    have hsum := countP_disjoint_three_le_length q.edges isSameRowEdge Q R
      (fun e _ ↦ disjoint_sameRow_crossRow 1 e)
      (fun e _ ↦ disjoint_sameRow_crossRow 2 e) hQR
    rw [Walk.length_edges] at hsum
    omega

/-- For `3 ≤ k`, `spiderLadderGraph k` has two vertices at exact hop distance `4`. -/
theorem spiderLadderGraph_edist_eq_four_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ∃ u v : (Fin k × Fin k) ⊕ Unit, (spiderLadderGraph k).edist u v = 4 := by
  let u : (Fin k × Fin k) ⊕ Unit := Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩)
  let v : (Fin k × Fin k) ⊕ Unit := Sum.inl (⟨2, by omega⟩, ⟨k - 1, by omega⟩)
  refine ⟨u, v, le_antisymm (spiderLadderGraph_edist_le_four u v) ?_⟩
  have hne : (spiderLadderGraph k).edist u v ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (spiderLadderGraph_edist_le_four u v)
  obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne
  rw [← hq]
  exact_mod_cast four_le_length_walk_corners hk q

/-- For `3 ≤ k`, the extended diameter of `spiderLadderGraph k` equals `4`. -/
theorem spiderLadderGraph_ediam_eq_four {k : ℕ} (hk : 3 ≤ k) :
    (spiderLadderGraph k).ediam = 4 := by
  refine le_antisymm (spiderLadderGraph_ediam_le_four k) ?_
  obtain ⟨u, v, huv⟩ := spiderLadderGraph_edist_eq_four_of_three_le hk
  rw [← huv]
  exact edist_le_ediam

/-- For `3 ≤ k`, the diameter of `spiderLadderGraph k` equals `4`. -/
theorem spiderLadderGraph_diam_eq_four {k : ℕ} (hk : 3 ≤ k) :
    (spiderLadderGraph k).diam = 4 := by
  have he : (spiderLadderGraph k).ediam = 4 := spiderLadderGraph_ediam_eq_four hk
  have hne : (spiderLadderGraph k).ediam ≠ ⊤ := by rw [he]; exact ENat.natCast_ne_top 4
  exact Nat.cast_injective (R := ℕ∞) (natCast_diam_eq_ediam_iff.mpr hne |>.trans he)

end SpiderLadderGraph

/-! ### 2. Parallel Row Demand and Uplink Bottleneck -/

section DemandAndBottleneck

/-- The hard multicommodity demand on `spiderLadderGraph k` (`1 ≤ k`), placing unit demand from
`Sum.inl (i, 0)` to `Sum.inl (i, k - 1)` for each row `i : Fin k`. -/
@[expose] noncomputable def spiderLadderRowDemand (k : ℕ) (hk : 1 ≤ k)
    (s t : (Fin k × Fin k) ⊕ Unit) : ℝ := by
  classical
  exact if ∃ i : Fin k, s = Sum.inl (i, ⟨0, hk⟩) ∧
    t = Sum.inl (i, ⟨k - 1, Nat.sub_lt hk one_pos⟩) then 1 else 0

lemma spiderLadderRowDemand_def (k : ℕ) (hk : 1 ≤ k) (s t : (Fin k × Fin k) ⊕ Unit) :
    spiderLadderRowDemand k hk s t = by
      classical
      exact if ∃ i : Fin k, s = Sum.inl (i, ⟨0, hk⟩) ∧
        t = Sum.inl (i, ⟨k - 1, Nat.sub_lt hk one_pos⟩) then 1 else 0 :=
  rfl

@[simp, grind =]
lemma spiderLadderRowDemand_row (k : ℕ) (hk : 1 ≤ k) (i : Fin k) :
    spiderLadderRowDemand k hk (Sum.inl (i, ⟨0, hk⟩))
      (Sum.inl (i, ⟨k - 1, Nat.sub_lt hk one_pos⟩)) = 1 := by
  classical
  rw [spiderLadderRowDemand_def, ite_eq_left_iff]
  exact fun hno ↦ absurd ⟨i, rfl, rfl⟩ hno

/-- Every entry of `spiderLadderRowDemand k hk` is nonnegative. -/
lemma spiderLadderRowDemand_nonneg (k : ℕ) (hk : 1 ≤ k) (s t : (Fin k × Fin k) ⊕ Unit) :
    0 ≤ spiderLadderRowDemand k hk s t := by
  classical
  rw [spiderLadderRowDemand_def]
  split_ifs <;> norm_num

private lemma spiderLadderRowDemand_pos_iff (k : ℕ) (hk : 1 ≤ k)
    (s t : (Fin k × Fin k) ⊕ Unit) :
    0 < spiderLadderRowDemand k hk s t ↔
      ∃ i : Fin k, s = Sum.inl (i, ⟨0, hk⟩) ∧
        t = Sum.inl (i, ⟨k - 1, Nat.sub_lt hk one_pos⟩) := by
  classical
  rw [spiderLadderRowDemand_def]
  split_ifs with h <;> simp [h]

private def rowPrefixWalk (k : ℕ) (i : Fin k) :
    ∀ m (hm : m < k),
      (spiderLadderGraph k).Walk (Sum.inl (i, ⟨0, Nat.zero_lt_of_lt hm⟩)) (Sum.inl (i, ⟨m, hm⟩))
  | 0, _ => Walk.nil
  | m + 1, hm =>
      (rowPrefixWalk k i m (Nat.lt_of_succ_lt hm)).concat (by simp)

private lemma rowPrefixWalk_edgeCount_spec (k : ℕ) (i : Fin k) :
    ∀ m (hm : m < k) (e : Sym2 ((Fin k × Fin k) ⊕ Unit)),
      (rowPrefixWalk k i m hm).edgeCount e ≤ 1 ∧
        ((rowPrefixWalk k i m hm).edgeCount e ≠ 0 →
          ∃ a : ℕ, ∃ ha : a + 1 < k, a < m ∧
            e = s(Sum.inl (i, ⟨a, Nat.lt_of_succ_lt ha⟩), Sum.inl (i, ⟨a + 1, ha⟩)))
  | 0, _, _ => by simp [rowPrefixWalk]
  | m + 1, hm, e => by
    classical
    obtain ⟨ih_le, ih_spec⟩ := rowPrefixWalk_edgeCount_spec k i m (Nat.lt_of_succ_lt hm) e
    have hstep : (rowPrefixWalk k i (m + 1) hm).edgeCount e =
        (rowPrefixWalk k i m (Nat.lt_of_succ_lt hm)).edgeCount e +
          if s(Sum.inl (i, ⟨m, Nat.lt_of_succ_lt hm⟩), Sum.inl (i, ⟨m + 1, hm⟩)) = e then 1
          else 0 := by
      change ((rowPrefixWalk k i m (Nat.lt_of_succ_lt hm)).concat _).edgeCount e = _
      rw [Walk.edgeCount_concat]
    rw [hstep]
    by_cases he : s(Sum.inl (i, ⟨m, Nat.lt_of_succ_lt hm⟩), Sum.inl (i, ⟨m + 1, hm⟩)) = e
    · have hprev0 : (rowPrefixWalk k i m (Nat.lt_of_succ_lt hm)).edgeCount e = 0 := by
        by_contra hne
        obtain ⟨a, _, ham, hae⟩ := ih_spec hne
        rcases Sym2.eq_iff.mp (he.trans hae) with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hm_eq : m = a := by
            simpa using congrArg Fin.val (congrArg Prod.snd (Sum.inl.inj h1))
          omega
        · have hm_eq : m = a + 1 := by
            simpa using congrArg Fin.val (congrArg Prod.snd (Sum.inl.inj h1))
          have hm1_eq : m + 1 = a := by
            simpa using congrArg Fin.val (congrArg Prod.snd (Sum.inl.inj h2))
          omega
      refine ⟨by simp [he, hprev0], fun _ ↦ ⟨m, hm, Nat.lt_succ_self m, he.symm⟩⟩
    · refine ⟨by simp [he, ih_le], fun hnz ↦ ?_⟩
      simp only [he, ↓reduceIte, add_zero] at hnz
      obtain ⟨a, ha, ham, hae⟩ := ih_spec hnz
      exact ⟨a, ha, Nat.lt_succ_of_lt ham, hae⟩

private def rowWalkCast {k : ℕ} (hk : 1 ≤ k) {s t : (Fin k × Fin k) ⊕ Unit} (i : Fin k)
    (hs : s = Sum.inl (i, ⟨0, hk⟩)) (ht : t = Sum.inl (i, ⟨k - 1, Nat.sub_lt hk one_pos⟩)) :
    (spiderLadderGraph k).Walk s t :=
  hs.symm ▸ ht.symm ▸ rowPrefixWalk k i (k - 1) (Nat.sub_lt hk one_pos)

private lemma rowWalkCast_edgeCount {k : ℕ} (hk : 1 ≤ k) {s t : (Fin k × Fin k) ⊕ Unit}
    (i : Fin k) (hs : s = Sum.inl (i, ⟨0, hk⟩))
    (ht : t = Sum.inl (i, ⟨k - 1, Nat.sub_lt hk one_pos⟩))
    (e : Sym2 ((Fin k × Fin k) ⊕ Unit)) :
    (rowWalkCast hk i hs ht).edgeCount e =
      (rowPrefixWalk k i (k - 1) (Nat.sub_lt hk one_pos)).edgeCount e := by
  subst hs ht; rfl

/-- The unconstrained optimal congestion of `spiderLadderRowDemand k hk` under unit edge
capacities is at most `1`. -/
theorem optHopCongestion_spiderLadderRowDemand_le_one {k : ℕ} (hk : 1 ≤ k) :
    optHopCongestion (spiderLadderGraph k) (fun _ ↦ 1) ⊤ (spiderLadderRowDemand k hk) ≤ 1 := by
  classical
  let j0 : Fin k := ⟨0, hk⟩
  let jlast : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  have hrow_ex : ∀ s t, 0 < spiderLadderRowDemand k hk s t →
      {i : Fin k // s = Sum.inl (i, j0) ∧ t = Sum.inl (i, jlast)} := fun s t hst ↦
    ⟨Classical.choose ((spiderLadderRowDemand_pos_iff k hk s t).mp hst),
      Classical.choose_spec ((spiderLadderRowDemand_pos_iff k hk s t).mp hst)⟩
  let p : ∀ s t, 0 < spiderLadderRowDemand k hk s t → (spiderLadderGraph k).Walk s t :=
    fun s t hst ↦ rowWalkCast hk (hrow_ex s t hst).1 (hrow_ex s t hst).2.1 (hrow_ex s t hst).2.2
  refine (optHopCongestion_le_of_walks (fun _ ↦ 1) p (fun _ _ _ ↦ le_top)).trans ?_
  rw [hopCongestionENN_le_iff (fun _ _ ↦ zero_lt_one)]
  intro e _
  rw [ENNReal.ofReal_one, mul_one]
  have hterm : ∀ s t : (Fin k × Fin k) ⊕ Unit,
      (if hst : 0 < spiderLadderRowDemand k hk s t then
        ENNReal.ofReal (spiderLadderRowDemand k hk s t) * ((p s t hst).edgeCount e : ℝ≥0∞)
      else 0) =
      ∑ i : Fin k,
        if s = Sum.inl (i, j0) ∧ t = Sum.inl (i, jlast) then
          ((rowPrefixWalk k i (k - 1) (Nat.sub_lt hk one_pos)).edgeCount e : ℝ≥0∞)
        else 0 := by
    intro s t
    split_ifs with hst
    · let i₀ := (hrow_ex s t hst).1
      have hs : s = Sum.inl (i₀, j0) := (hrow_ex s t hst).2.1
      have ht : t = Sum.inl (i₀, jlast) := (hrow_ex s t hst).2.2
      have hd1 : spiderLadderRowDemand k hk s t = 1 := by
        rw [hs, ht]; exact spiderLadderRowDemand_row k hk i₀
      have hcnt : (p s t hst).edgeCount e =
          (rowPrefixWalk k i₀ (k - 1) (Nat.sub_lt hk one_pos)).edgeCount e :=
        rowWalkCast_edgeCount hk i₀ hs ht e
      rw [hd1, ENNReal.ofReal_one, one_mul, hcnt, Finset.sum_eq_single i₀]
      · simp [hs, ht]
      · intro i _ hi
        exact ite_eq_right_iff.mpr fun ⟨hs2, _⟩ ↦
          absurd (congrArg Prod.fst (Sum.inl.inj (hs.symm.trans hs2))).symm hi
      · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
    · rw [Finset.sum_eq_zero]
      intro i _
      exact ite_eq_right_iff.mpr fun ⟨hs, ht⟩ ↦
        absurd ((spiderLadderRowDemand_pos_iff k hk s t).mpr ⟨i, hs, ht⟩) hst
  simp_rw [hterm]
  have hswap : (∑ s : (Fin k × Fin k) ⊕ Unit, ∑ t : (Fin k × Fin k) ⊕ Unit, ∑ i : Fin k,
        if s = Sum.inl (i, j0) ∧ t = Sum.inl (i, jlast) then
          ((rowPrefixWalk k i (k - 1) (Nat.sub_lt hk one_pos)).edgeCount e : ℝ≥0∞)
        else 0) =
      ∑ i : Fin k,
        ((rowPrefixWalk k i (k - 1) (Nat.sub_lt hk one_pos)).edgeCount e : ℝ≥0∞) := by
    rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (Sum.inl (i, j0))]
    · rw [Finset.sum_eq_single (Sum.inl (i, jlast))]
      · simp only [true_and, ↓reduceIte]
      · intro t _ ht; simp [ht]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro s _ hs; exact Finset.sum_eq_zero fun t _ ↦ by simp [hs]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hswap]
  by_cases hex : ∃ i : Fin k,
      (rowPrefixWalk k i (k - 1) (Nat.sub_lt hk one_pos)).edgeCount e ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · exact_mod_cast (rowPrefixWalk_edgeCount_spec k i₀ (k - 1) (Nat.sub_lt hk one_pos) e).1
    · intro i _ hi
      by_contra hnz
      obtain ⟨_, _, _, he₁⟩ :=
        (rowPrefixWalk_edgeCount_spec k i₀ (k - 1) (Nat.sub_lt hk one_pos) e).2 hi₀
      obtain ⟨_, _, _, he₂⟩ :=
        (rowPrefixWalk_edgeCount_spec k i (k - 1) (Nat.sub_lt hk one_pos) e).2
          (Nat.cast_ne_zero.mp hnz)
      rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨hpair, _⟩ | ⟨hpair, _⟩
      · exact hi (congrArg Prod.fst (Sum.inl.inj hpair)).symm
      · exact hi (congrArg Prod.fst (Sum.inl.inj hpair)).symm
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  · push Not at hex
    rw [Finset.sum_eq_zero (fun i _ ↦ by simp [hex i])]
    exact zero_le_one

private lemma col_le_add_length_of_notMem_apex_gen {k : ℕ} {u v : (Fin k × Fin k) ⊕ Unit}
    (p : (spiderLadderGraph k).Walk u v) (hno : Sum.inr () ∉ p.support) :
    ∀ {i₁ j₁ i₂ j₂ : Fin k}, u = Sum.inl (i₁, j₁) → v = Sum.inl (i₂, j₂) →
      j₂.1 ≤ j₁.1 + p.length := by
  induction p with
  | nil =>
    intro i₁ j₁ i₂ j₂ hu hv
    have hj : j₁ = j₂ := congrArg Prod.snd (Sum.inl.inj (hu.symm.trans hv))
    simp [hj]
  | @cons u x v hadj q ih =>
    intro i₁ j₁ i₂ j₂ hu hv
    subst hu
    cases x with
    | inr u' => cases u'; exact absurd (by simp) hno
    | inl p' =>
      rcases p' with ⟨ix, jx⟩
      have ihq := ih (fun h ↦ hno (by simp [h])) rfl hv
      simp only [spiderLadderGraph_adj_inl_inl] at hadj
      rcases hadj with ⟨_, hj | hj⟩ | ⟨rfl, _⟩ <;> simp only [Walk.length_cons] <;> omega

private lemma first_apex_prefix_gen {k : ℕ} {u v : (Fin k × Fin k) ⊕ Unit}
    (w : (spiderLadderGraph k).Walk u v) (hmem : Sum.inr () ∈ w.support) :
    ∀ {i₀ j₀ : Fin k}, u = Sum.inl (i₀, j₀) →
      ∃ j : Fin k, ∃ hj : 0 < k,
        ∃ p : (spiderLadderGraph k).Walk (Sum.inl (i₀, j₀)) (Sum.inl (⟨0, hj⟩, j)),
          Sum.inr () ∉ p.support ∧ p.length + 1 ≤ w.length ∧
            s(Sum.inr (), Sum.inl (⟨0, hj⟩, j)) ∈ w.edges := by
  induction w with
  | nil =>
    intro i₀ j₀ hu
    rw [hu] at hmem
    simp only [Walk.support_nil, List.mem_singleton] at hmem
    exact absurd hmem (by simp)
  | @cons u x v hadj w' ih =>
    intro i₀ j₀ hu
    subst hu
    cases x with
    | inr u' =>
      cases u'
      simp only [spiderLadderGraph_adj_inl_inr] at hadj
      have hj0 : 0 < k := Nat.zero_lt_of_lt i₀.isLt
      have hi₀_eq : (⟨0, hj0⟩ : Fin k) = i₀ := Fin.ext hadj.symm
      subst hi₀_eq
      refine ⟨j₀, hj0, Walk.nil, by simp, by simp, ?_⟩
      simp only [Walk.edges_cons, List.mem_cons]
      exact Or.inl Sym2.eq_swap
    | inl p' =>
      rcases p' with ⟨i₁, j₁⟩
      have hw' : Sum.inr () ∈ w'.support := by
        simp only [Walk.support_cons, List.mem_cons] at hmem
        exact hmem.resolve_left (by simp)
      obtain ⟨j, hj, p, hno, hlen, hedge⟩ := ih hw' rfl
      refine ⟨j, hj, Walk.cons hadj p, by simp [hno], ?_, List.mem_cons_of_mem _ hedge⟩
      simp only [Walk.length_cons]; omega

/-- **Uplink bottleneck lemma**: any walk in `spiderLadderGraph k` (`1 ≤ k`) from
`Sum.inl (i, 0)` to `Sum.inl (i, k - 1)` of length strictly less than `k - 1` must visit the
apex `Sum.inr ()` and traverse at least one uplink `s(Sum.inr (), Sum.inl (0, j))` with
`j.1 < q.length`. -/
theorem spiderLadder_uplink_bottleneck {k : ℕ} (hk : 1 ≤ k) (i : Fin k)
    (q : (spiderLadderGraph k).Walk (Sum.inl (i, ⟨0, hk⟩))
      (Sum.inl (i, ⟨k - 1, Nat.sub_lt hk one_pos⟩)))
    (hq : q.length < k - 1) :
    ∃ j : Fin k, j.1 < q.length ∧ s(Sum.inr (), Sum.inl (⟨0, hk⟩, j)) ∈ q.edges := by
  have hmem : Sum.inr () ∈ q.support := by
    by_contra hno
    have hle := col_le_add_length_of_notMem_apex_gen q hno rfl rfl
    simp only at hle
    omega
  obtain ⟨j, _, p, hno, hlen, hedge⟩ := first_apex_prefix_gen q hmem rfl
  have hcol := col_le_add_length_of_notMem_apex_gen p hno rfl rfl
  simp only [zero_add] at hcol
  exact ⟨j, by omega, hedge⟩

end DemandAndBottleneck

/-! ### 3. Tree-Based Lower Bounds Across All Hop Budgets `h ≥ 1` -/

section LowerBound

private lemma walk_mem_support_treeBasedRouting {V : Type*} {G : SimpleGraph V}
    (𝒯 : PMF G.PartialTreeEmbedding) (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete)
    {T : G.PartialTreeEmbedding} (hT : T ∈ 𝒯.support) (s t : V)
    (hs : s ∈ T.vertices) (ht : t ∈ T.vertices) :
    T.walk ⟨s, hs⟩ ⟨t, ht⟩ ∈ (treeBasedRouting 𝒯 hcomp s t).support := by
  classical
  change T.walk ⟨s, hs⟩ ⟨t, ht⟩ ∈
    (𝒯.map fun T' ↦
      if h : s ∈ T'.vertices ∧ t ∈ T'.vertices then T'.walk ⟨s, h.1⟩ ⟨t, h.2⟩
      else
        let T₀ := 𝒯.support_nonempty.some
        have h₀ : T₀.vertices = Set.univ := hcomp T₀ 𝒯.support_nonempty.some_mem
        T₀.walk ⟨s, h₀.symm ▸ Set.mem_univ s⟩ ⟨t, h₀.symm ▸ Set.mem_univ t⟩).support
  rw [PMF.support_map]
  exact ⟨T, hT, by simp [hs, ht]⟩

private lemma partialTree_length_walk_triangle {V : Type*} [Finite V] {G : SimpleGraph V}
    (T : G.PartialTreeEmbedding) (u v w : T.vertices) :
    (T.walk u w).length ≤ (T.walk u v).length + (T.walk v w).length := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← Walk.sum_edgeCount_eq_length (G := G), ← Walk.sum_edgeCount_eq_length (G := G),
    ← Walk.sum_edgeCount_eq_length (G := G), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ ↦ T.edgeCount_walk_triangle u v w e

private lemma partialTree_length_walk_le_mul {V : Type*} [Finite V] {G : SimpleGraph V}
    (T : G.PartialTreeEmbedding) (hc : T.IsComplete) {L : ℝ}
    (hadj_le : ∀ a b : V, G.Adj a b → ∀ ha : a ∈ T.vertices, ∀ hb : b ∈ T.vertices,
      ((T.walk ⟨a, ha⟩ ⟨b, hb⟩).length : ℝ) ≤ L) :
    ∀ {s t : V} (q : G.Walk s t) (hs : s ∈ T.vertices) (ht : t ∈ T.vertices),
      ((T.walk ⟨s, hs⟩ ⟨t, ht⟩).length : ℝ) ≤ (q.length : ℝ) * L
  | _, _, Walk.nil, hs, ht => by
    have heq : (⟨_, hs⟩ : T.vertices) = ⟨_, ht⟩ := rfl
    rw [heq, T.walk_self]; simp
  | s, t, Walk.cons (v := x) hadj q', hs, ht => by
    have hv : T.vertices = Set.univ := T.isComplete_iff.mp hc
    have hx : x ∈ T.vertices := hv.symm ▸ Set.mem_univ x
    have htri : ((T.walk ⟨s, hs⟩ ⟨t, ht⟩).length : ℝ) ≤
        ((T.walk ⟨s, hs⟩ ⟨x, hx⟩).length : ℝ) + ((T.walk ⟨x, hx⟩ ⟨t, ht⟩).length : ℝ) := by
      exact_mod_cast partialTree_length_walk_triangle T ⟨s, hs⟩ ⟨x, hx⟩ ⟨t, ht⟩
    have ih := partialTree_length_walk_le_mul T hc hadj_le q' hx ht
    have he := hadj_le s x hadj hs hx
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- When `4 ≤ h`, every tree-based `h`-hop oblivious routing on `spiderLadderGraph k` is supported
on walks of length at most `β * h` for all pairs of vertices. -/
theorem treeBasedRouting_spiderLadderGraph_walk_length_le_of_four_le {k h : ℕ} (hh : 4 ≤ h)
    {β α : ℝ} {𝒯 : PMF (spiderLadderGraph k).PartialTreeEmbedding}
    (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete)
    (hR : IsHopObliviousRouting (spiderLadderGraph k) (fun _ ↦ 1) h β α
      (treeBasedRouting 𝒯 hcomp))
    (s t : (Fin k × Fin k) ⊕ Unit) {p : (spiderLadderGraph k).Walk s t}
    (hp : p ∈ (treeBasedRouting 𝒯 hcomp s t).support) :
    (p.length : ℝ) ≤ β * (h : ℝ) :=
  hR.2.2.1 s t ((spiderLadderGraph_edist_le_four s t).trans (by exact_mod_cast hh)) p hp

/-- For every `h ≥ 1`, every tree-based `h`-hop oblivious routing on `spiderLadderGraph k` is
supported on walks of length at most `4 * β * h` for all pairs of vertices. -/
theorem treeBasedRouting_spiderLadderGraph_walk_length_le {k h : ℕ} (hh : 1 ≤ h)
    {β α : ℝ} {𝒯 : PMF (spiderLadderGraph k).PartialTreeEmbedding}
    (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete)
    (hR : IsHopObliviousRouting (spiderLadderGraph k) (fun _ ↦ 1) h β α
      (treeBasedRouting 𝒯 hcomp))
    (s t : (Fin k × Fin k) ⊕ Unit) {p : (spiderLadderGraph k).Walk s t}
    (hp : p ∈ (treeBasedRouting 𝒯 hcomp s t).support) :
    (p.length : ℝ) ≤ 4 * β * (h : ℝ) := by
  refine treeBasedRouting_length_le 𝒯 hcomp (fun T hT u v ↦ ?_) s t hp
  have hadj_le : ∀ a b : (Fin k × Fin k) ⊕ Unit, (spiderLadderGraph k).Adj a b →
      ∀ ha : a ∈ T.vertices, ∀ hb : b ∈ T.vertices,
      ((T.walk ⟨a, ha⟩ ⟨b, hb⟩).length : ℝ) ≤ β * (h : ℝ) := by
    intro a b hab ha hb
    have hed : (spiderLadderGraph k).edist a b ≤ h := by
      refine hab.toWalk.edist_le.trans ?_
      simp only [Adj.toWalk, Walk.length_cons, Walk.length_nil, zero_add]
      exact_mod_cast hh
    exact hR.2.2.1 a b hed _ (walk_mem_support_treeBasedRouting 𝒯 hcomp hT a b ha hb)
  have hne : (spiderLadderGraph k).edist u.1 v.1 ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (spiderLadderGraph_edist_le_four u.1 v.1)
  obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne
  have hqlen : q.length ≤ 4 := by
    have h4 := spiderLadderGraph_edist_le_four u.1 v.1
    rw [← hq] at h4
    exact_mod_cast h4
  have hbound := partialTree_length_walk_le_mul T (hcomp T hT) hadj_le q u.2 v.2
  have hβh : 0 ≤ β * (h : ℝ) := mul_nonneg (by linarith [hR.1]) (Nat.cast_nonneg h)
  have hq4 : (q.length : ℝ) ≤ 4 := by exact_mod_cast hqlen
  calc
    ((T.walk u v).length : ℝ) ≤ (q.length : ℝ) * (β * (h : ℝ)) := hbound
    _ ≤ 4 * (β * (h : ℝ)) := mul_le_mul_of_nonneg_right hq4 hβh
    _ = 4 * β * (h : ℝ) := by ring

private lemma treeBasedRouting_rowDemand_congestion_le {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    {β α : ℝ} {𝒯 : PMF (spiderLadderGraph k).PartialTreeEmbedding}
    (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete)
    (hR : IsHopObliviousRouting (spiderLadderGraph k) (fun _ ↦ 1) h β α
      (treeBasedRouting 𝒯 hcomp)) :
    hopCongestionENN (spiderLadderGraph k) (fun _ ↦ 1)
      (hopFlowENN (spiderLadderGraph k) (spiderLadderRowDemand k hk)
        (treeBasedRouting 𝒯 hcomp)) ≤ ENNReal.ofReal α := by
  have hc : ∀ e ∈ (spiderLadderGraph k).edgeSet, (0 : ℝ) < 1 := fun _ _ ↦ zero_lt_one
  have hd1_cong : hopCongestionENN (spiderLadderGraph k) (fun _ ↦ 1)
      (hopFlowENN (spiderLadderGraph k) (d1Demand (spiderLadderGraph k) (fun _ ↦ 1))
        (treeBasedRouting 𝒯 hcomp)) ≤ ENNReal.ofReal (2 * α) := by
    have h1 := hR.2.2.2 (d1Demand (spiderLadderGraph k) (fun _ ↦ 1))
      (d1Demand_nonneg fun _ _ ↦ zero_le_one)
    have h2 : optHopCongestion (spiderLadderGraph k) (fun _ ↦ 1) (h : ℕ∞)
        (d1Demand (spiderLadderGraph k) (fun _ ↦ 1)) ≤ 2 :=
      optHopCongestion_d1Demand_le_two (spiderLadderGraph k) hc (by exact_mod_cast hh)
    calc
      hopCongestionENN (spiderLadderGraph k) (fun _ ↦ 1)
          (hopFlowENN (spiderLadderGraph k) (d1Demand (spiderLadderGraph k) (fun _ ↦ 1))
            (treeBasedRouting 𝒯 hcomp))
          ≤ ENNReal.ofReal α * optHopCongestion (spiderLadderGraph k) (fun _ ↦ 1) (h : ℕ∞)
              (d1Demand (spiderLadderGraph k) (fun _ ↦ 1)) := h1
      _ ≤ ENNReal.ofReal α * 2 := by gcongr
      _ = ENNReal.ofReal (2 * α) := by
        rw [mul_comm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  have htrans := hopCongestionENN_treeBasedRouting_le_half_mul_of_d1Demand hc hcomp
    (by linarith [hR.2.1] : 0 ≤ 2 * α) hd1_cong (spiderLadderRowDemand_nonneg k hk)
  have hopt := optHopCongestion_spiderLadderRowDemand_le_one hk
  calc
    hopCongestionENN (spiderLadderGraph k) (fun _ ↦ 1)
        (hopFlowENN (spiderLadderGraph k) (spiderLadderRowDemand k hk)
          (treeBasedRouting 𝒯 hcomp))
        ≤ ENNReal.ofReal (2 * α / 2) *
            optHopCongestion (spiderLadderGraph k) (fun _ ↦ 1) ⊤ (spiderLadderRowDemand k hk) :=
          htrans
    _ ≤ ENNReal.ofReal α * 1 := by
      have heq : 2 * α / 2 = α := by ring
      rw [heq]; gcongr
    _ = ENNReal.ofReal α := mul_one _

private lemma spiderLadderGraph_bound_of_length_le {k : ℕ} (hk1 : 1 ≤ k) {B α : ℝ}
    (hB_nonneg : 0 ≤ B) (hα : 1 ≤ α) {R : (spiderLadderGraph k).HopRoutingScheme}
    (hsupp : ∀ i : Fin k,
      ∀ p : (spiderLadderGraph k).Walk (Sum.inl (i, ⟨0, hk1⟩))
          (Sum.inl (i, ⟨k - 1, Nat.sub_lt hk1 one_pos⟩)),
        p ∈ (R (Sum.inl (i, ⟨0, hk1⟩))
          (Sum.inl (i, ⟨k - 1, Nat.sub_lt hk1 one_pos⟩))).support →
        (p.length : ℝ) ≤ B)
    (hcong : hopCongestionENN (spiderLadderGraph k) (fun _ ↦ 1)
      (hopFlowENN (spiderLadderGraph k) (spiderLadderRowDemand k hk1) R) ≤ ENNReal.ofReal α)
    (hB : B < (k - 1 : ℝ)) :
    (k : ℝ) ≤ α * B := by
  classical
  let j0 : Fin k := ⟨0, hk1⟩
  let jlast : Fin k := ⟨k - 1, Nat.sub_lt hk1 one_pos⟩
  let m : ℕ := Nat.floor B
  let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ j.1 < m
  let uplink : Fin k → Sym2 ((Fin k × Fin k) ⊕ Unit) :=
    fun j ↦ s(Sum.inr (), Sum.inl (⟨0, hk1⟩, j))
  have hrow_ge_one : ∀ i : Fin k,
      (1 : ℝ≥0∞) ≤ ∑ j ∈ S, walkExpectedEdgeCount (R (Sum.inl (i, j0)) (Sum.inl (i, jlast)))
        (uplink j) := by
    intro i
    simp_rw [walkExpectedEdgeCount_def]
    rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    calc
      (1 : ℝ≥0∞) = ∑' p : (spiderLadderGraph k).Walk (Sum.inl (i, j0)) (Sum.inl (i, jlast)),
          R (Sum.inl (i, j0)) (Sum.inl (i, jlast)) p :=
        ((R (Sum.inl (i, j0)) (Sum.inl (i, jlast))).tsum_coe).symm
      _ ≤ ∑' p : (spiderLadderGraph k).Walk (Sum.inl (i, j0)) (Sum.inl (i, jlast)),
            ∑ j ∈ S, R (Sum.inl (i, j0)) (Sum.inl (i, jlast)) p *
              (p.edgeCount (uplink j) : ℝ≥0∞) := by
        refine tsum_le_tsum fun p ↦ ?_
        rw [← Finset.mul_sum]
        by_cases hp : p ∈ (R (Sum.inl (i, j0)) (Sum.inl (i, jlast))).support
        · refine le_mul_of_one_le_right' ?_
          have hplen_real : (p.length : ℝ) ≤ B := hsupp i p hp
          have hplen_lt : p.length < k - 1 := by
            have hlt : (p.length : ℝ) < (k - 1 : ℕ) := by
              rw [Nat.cast_sub hk1, Nat.cast_one]
              exact hplen_real.trans_lt hB
            exact Nat.cast_lt.mp hlt
          obtain ⟨j, hj_lt, hj_edge⟩ := spiderLadder_uplink_bottleneck hk1 i p hplen_lt
          have hjS : j ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hj_lt.trans_le (Nat.le_floor hplen_real)⟩
          have hcnt1 : 1 ≤ p.edgeCount (uplink j) := by
            rw [Walk.edgeCount_def]
            convert Nat.succ_le_of_lt (List.count_pos_iff.mpr hj_edge)
          exact (by exact_mod_cast hcnt1 : (1 : ℝ≥0∞) ≤ (p.edgeCount (uplink j) : ℝ≥0∞)).trans
            (Finset.single_le_sum (f := fun j' ↦ (p.edgeCount (uplink j') : ℝ≥0∞))
              (fun _ _ ↦ bot_le) hjS)
        · have hz : (R (Sum.inl (i, j0)) (Sum.inl (i, jlast))) p = 0 :=
            ((R (Sum.inl (i, j0)) (Sum.inl (i, jlast))).apply_eq_zero_iff p).mpr hp
          simp [hz]
  have hflow_ge_sum : ∀ j : Fin k,
      (∑ i : Fin k, walkExpectedEdgeCount (R (Sum.inl (i, j0)) (Sum.inl (i, jlast)))
        (uplink j)) ≤ hopFlowENN (spiderLadderGraph k) (spiderLadderRowDemand k hk1) R
          (uplink j) := by
    intro j
    rw [hopFlowENN_def]
    let f_inj : Fin k → ((Fin k × Fin k) ⊕ Unit) × ((Fin k × Fin k) ⊕ Unit) :=
      fun i ↦ (Sum.inl (i, j0), Sum.inl (i, jlast))
    have hinj : Function.Injective f_inj := fun i₁ i₂ heq ↦
      congrArg Prod.fst (Sum.inl.inj (Prod.ext_iff.mp heq).1)
    rw [← Fintype.sum_prod_type' (fun s t ↦
      ENNReal.ofReal (spiderLadderRowDemand k hk1 s t) *
        walkExpectedEdgeCount (R s t) (uplink j))]
    calc
      (∑ i : Fin k, walkExpectedEdgeCount (R (Sum.inl (i, j0)) (Sum.inl (i, jlast)))
          (uplink j))
          = ∑ i : Fin k, ENNReal.ofReal (spiderLadderRowDemand k hk1 (f_inj i).1 (f_inj i).2) *
              walkExpectedEdgeCount (R (f_inj i).1 (f_inj i).2) (uplink j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show spiderLadderRowDemand k hk1 (f_inj i).1 (f_inj i).2 = 1 from
              spiderLadderRowDemand_row k hk1 i, ENNReal.ofReal_one, one_mul]
      _ = ∑ st ∈ Finset.univ.image f_inj,
            ENNReal.ofReal (spiderLadderRowDemand k hk1 st.1 st.2) *
              walkExpectedEdgeCount (R st.1 st.2) (uplink j) := by
            rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hinj h)]
      _ ≤ ∑ st : ((Fin k × Fin k) ⊕ Unit) × ((Fin k × Fin k) ⊕ Unit),
            ENNReal.ofReal (spiderLadderRowDemand k hk1 st.1 st.2) *
              walkExpectedEdgeCount (R st.1 st.2) (uplink j) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ bot_le)
  have hflow_le_alpha : ∀ j : Fin k,
      hopFlowENN (spiderLadderGraph k) (spiderLadderRowDemand k hk1) R (uplink j) ≤
        ENNReal.ofReal α := fun j ↦ by
    have he_mem : uplink j ∈ (spiderLadderGraph k).edgeSet := by
      rw [mem_edgeSet]; simp
    simpa using (hopCongestionENN_le_iff (fun _ _ ↦ zero_lt_one)).mp hcong (uplink j) he_mem
  have hcardS : S.card ≤ m := by
    have hsub : S.image Fin.val ⊆ Finset.range m := fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    calc
      S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.range m).card := Finset.card_le_card hsub
      _ = m := Finset.card_range m
  have h_enn : (k : ℝ≥0∞) ≤ ENNReal.ofReal (α * B) := by
    calc
      (k : ℝ≥0∞) = ∑ _i : Fin k, (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ i : Fin k, ∑ j ∈ S,
            walkExpectedEdgeCount (R (Sum.inl (i, j0)) (Sum.inl (i, jlast))) (uplink j) :=
          Finset.sum_le_sum fun i _ ↦ hrow_ge_one i
      _ = ∑ j ∈ S, ∑ i : Fin k,
            walkExpectedEdgeCount (R (Sum.inl (i, j0)) (Sum.inl (i, jlast))) (uplink j) :=
          Finset.sum_comm
      _ ≤ ∑ j ∈ S,
            hopFlowENN (spiderLadderGraph k) (spiderLadderRowDemand k hk1) R (uplink j) :=
          Finset.sum_le_sum fun j _ ↦ hflow_ge_sum j
      _ ≤ ∑ _j ∈ S, ENNReal.ofReal α := Finset.sum_le_sum fun j _ ↦ hflow_le_alpha j
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal α := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ≥0∞) * ENNReal.ofReal α := by gcongr
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal α := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (Nat.floor_le hB_nonneg)
      _ = ENNReal.ofReal (α * B) := by rw [← ENNReal.ofReal_mul hB_nonneg, mul_comm B α]
  rw [← ENNReal.ofReal_natCast] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hB_nonneg)).mp h_enn

/-- **Sharper grid-width lower bound for `h ≥ 4`**: any tree-based `h`-hop oblivious routing on
`spiderLadderGraph k` (`3 ≤ k`, `4 ≤ h`) with hop stretch `β` and congestion approximation `α`
satisfies `(k : ℝ) ≤ 2 * α * β * (h : ℝ)`. -/
theorem treeBasedRouting_spiderLadderGraph_width_le_of_four_le {k h : ℕ} (hk : 3 ≤ k)
    (hh : 4 ≤ h) {β α : ℝ} {𝒯 : PMF (spiderLadderGraph k).PartialTreeEmbedding}
    (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete)
    (hR : IsHopObliviousRouting (spiderLadderGraph k) (fun _ ↦ 1) h β α
      (treeBasedRouting 𝒯 hcomp)) :
    (k : ℝ) ≤ 2 * α * β * (h : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hB_nonneg : 0 ≤ β * (h : ℝ) := mul_nonneg (by linarith [hR.1]) (Nat.cast_nonneg h)
  by_cases hB : β * (h : ℝ) < (k - 1 : ℝ)
  · have hcong := treeBasedRouting_rowDemand_congestion_le hk1 (by omega) hcomp hR
    have hsupp : ∀ i : Fin k, ∀ p,
        p ∈ (treeBasedRouting 𝒯 hcomp (Sum.inl (i, ⟨0, hk1⟩))
          (Sum.inl (i, ⟨k - 1, Nat.sub_lt hk1 one_pos⟩))).support →
        (p.length : ℝ) ≤ β * (h : ℝ) := fun i p hp ↦
      treeBasedRouting_spiderLadderGraph_walk_length_le_of_four_le hh hcomp hR _ _ hp
    have hk_le := spiderLadderGraph_bound_of_length_le hk1 hB_nonneg hR.2.1 hsupp hcong hB
    have hnonneg : 0 ≤ α * (β * (h : ℝ)) := mul_nonneg (by linarith [hR.2.1]) hB_nonneg
    linarith
  · push Not at hB
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h_step : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by linarith
    calc
      (k : ℝ) ≤ 2 * (β * (h : ℝ)) := h_step.trans (by linarith)
      _ ≤ 2 * (α * (β * (h : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB_nonneg hR.2.1) (by norm_num)
      _ = 2 * α * β * (h : ℝ) := by ring

/-- **Sharper `√n` lower bound for `h ≥ 4`**: any tree-based `h`-hop oblivious routing on
`spiderLadderGraph k` (`3 ≤ k`, `4 ≤ h`) satisfies
`Real.sqrt (Fintype.card ((Fin k × Fin k) ⊕ Unit)) ≤ 2 * α * β * (h : ℝ)`. -/
theorem treeBasedRouting_spiderLadderGraph_lower_bound_of_four_le {k h : ℕ} (hk : 3 ≤ k)
    (hh : 4 ≤ h) {β α : ℝ} {𝒯 : PMF (spiderLadderGraph k).PartialTreeEmbedding}
    (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete)
    (hR : IsHopObliviousRouting (spiderLadderGraph k) (fun _ ↦ 1) h β α
      (treeBasedRouting 𝒯 hcomp)) :
    Real.sqrt (Fintype.card ((Fin k × Fin k) ⊕ Unit)) ≤ 2 * α * β * (h : ℝ) := by
  rw [card_spiderLadderGraph_vertices]
  have hk1 : 1 ≤ k := by omega
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hB_nonneg : 0 ≤ β * (h : ℝ) := mul_nonneg (by linarith [hR.1]) (Nat.cast_nonneg h)
  have hsqrt_le : Real.sqrt (((k ^ 2 + 1 : ℕ) : ℝ)) ≤ (k : ℝ) + 1 := by
    rw [Real.sqrt_le_iff]; refine ⟨by linarith, ?_⟩; push_cast; nlinarith
  by_cases hB : β * (h : ℝ) < (k - 1 : ℝ)
  · have hcong := treeBasedRouting_rowDemand_congestion_le hk1 (by omega) hcomp hR
    have hsupp : ∀ i : Fin k, ∀ p,
        p ∈ (treeBasedRouting 𝒯 hcomp (Sum.inl (i, ⟨0, hk1⟩))
          (Sum.inl (i, ⟨k - 1, Nat.sub_lt hk1 one_pos⟩))).support →
        (p.length : ℝ) ≤ β * (h : ℝ) := fun i p hp ↦
      treeBasedRouting_spiderLadderGraph_walk_length_le_of_four_le hh hcomp hR _ _ hp
    have hk_le := spiderLadderGraph_bound_of_length_le hk1 hB_nonneg hR.2.1 hsupp hcong hB
    calc
      Real.sqrt (((k ^ 2 + 1 : ℕ) : ℝ)) ≤ (k : ℝ) + 1 := hsqrt_le
      _ ≤ 2 * (k : ℝ) := by linarith
      _ ≤ 2 * (α * (β * (h : ℝ))) := by linarith
      _ = 2 * α * β * (h : ℝ) := by ring
  · push Not at hB
    have h_step : (k : ℝ) + 1 ≤ 2 * ((k : ℝ) - 1) := by linarith
    calc
      Real.sqrt (((k ^ 2 + 1 : ℕ) : ℝ)) ≤ (k : ℝ) + 1 := hsqrt_le
      _ ≤ 2 * (β * (h : ℝ)) := h_step.trans (by linarith)
      _ ≤ 2 * (α * (β * (h : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB_nonneg hR.2.1) (by norm_num)
      _ = 2 * α * β * (h : ℝ) := by ring

/-- **Tree-based hop-constrained oblivious routing lower bound**: for every `3 ≤ k` and every
`1 ≤ h`, any complete-tree-based `h`-hop oblivious routing `treeBasedRouting 𝒯 hcomp` on
`spiderLadderGraph k` with unit capacities, hop stretch `β`, and congestion approximation `α`
satisfies `Real.sqrt (Fintype.card ((Fin k × Fin k) ⊕ Unit)) ≤ 6 * α * β * (h : ℝ)`. -/
theorem treeBasedRouting_spiderLadderGraph_lower_bound {k h : ℕ} (hk : 3 ≤ k) (hh : 1 ≤ h)
    {β α : ℝ} {𝒯 : PMF (spiderLadderGraph k).PartialTreeEmbedding}
    (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete)
    (hR : IsHopObliviousRouting (spiderLadderGraph k) (fun _ ↦ 1) h β α
      (treeBasedRouting 𝒯 hcomp)) :
    Real.sqrt (Fintype.card ((Fin k × Fin k) ⊕ Unit)) ≤ 6 * α * β * (h : ℝ) := by
  rw [card_spiderLadderGraph_vertices]
  have hk1 : 1 ≤ k := by omega
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hβ_nonneg : 0 ≤ β := by linarith [hR.1]
  have hh_real : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hα : 1 ≤ α := hR.2.1
  have hβh_nonneg : 0 ≤ β * (h : ℝ) := mul_nonneg hβ_nonneg (Nat.cast_nonneg h)
  have hB_nonneg : 0 ≤ 4 * β * (h : ℝ) := by positivity
  have h6_le : 6 * β * (h : ℝ) ≤ 6 * α * β * (h : ℝ) := by
    have hmul : 6 * β * (h : ℝ) = 1 * (6 * (β * (h : ℝ))) := by ring
    have hmul' : 6 * α * β * (h : ℝ) = α * (6 * (β * (h : ℝ))) := by ring
    rw [hmul, hmul']
    exact mul_le_mul_of_nonneg_right hα (mul_nonneg (by norm_num) hβh_nonneg)
  by_cases hB : 4 * β * (h : ℝ) < (k - 1 : ℝ)
  · have hcong := treeBasedRouting_rowDemand_congestion_le hk1 hh hcomp hR
    have hsupp : ∀ i : Fin k, ∀ p,
        p ∈ (treeBasedRouting 𝒯 hcomp (Sum.inl (i, ⟨0, hk1⟩))
          (Sum.inl (i, ⟨k - 1, Nat.sub_lt hk1 one_pos⟩))).support →
        (p.length : ℝ) ≤ 4 * β * (h : ℝ) := fun i p hp ↦
      treeBasedRouting_spiderLadderGraph_walk_length_le hh hcomp hR _ _ hp
    have hk_le := spiderLadderGraph_bound_of_length_le hk1 hB_nonneg hα hsupp hcong hB
    have hsqrt_le : Real.sqrt (((k ^ 2 + 1 : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) * (k : ℝ) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; push_cast; nlinarith
    calc
      Real.sqrt (((k ^ 2 + 1 : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) * (k : ℝ) := hsqrt_le
      _ ≤ (3 / 2 : ℝ) * (α * (4 * β * (h : ℝ))) := by gcongr
      _ = 6 * α * β * (h : ℝ) := by ring
  · push Not at hB
    by_cases hk3 : k = 3
    · subst hk3
      have hsqrt10 : Real.sqrt (((3 ^ 2 + 1 : ℕ) : ℝ)) ≤ 6 := by
        rw [Real.sqrt_le_iff]; norm_num
      have h1 : (1 : ℝ) ≤ α * β * (h : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hα hR.1) hh_real
      linarith
    · have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
      have hsqrt_le : Real.sqrt (((k ^ 2 + 1 : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) * ((k : ℝ) - 1) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by linarith, ?_⟩
        push_cast
        have hpos : 0 ≤ 5 * (k : ℝ) ^ 2 - 18 * (k : ℝ) + 5 := by
          have hpoly : 5 * (k : ℝ) ^ 2 - 18 * (k : ℝ) + 5 =
              (k : ℝ) * (5 * (k : ℝ) - 18) + 5 := by ring
          rw [hpoly]; nlinarith
        linarith
      calc
        Real.sqrt (((k ^ 2 + 1 : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) * ((k : ℝ) - 1) := hsqrt_le
        _ ≤ (3 / 2 : ℝ) * (4 * β * (h : ℝ)) := by gcongr
        _ = 6 * β * (h : ℝ) := by ring
        _ ≤ 6 * α * β * (h : ℝ) := h6_le

/-- Infinite-family formulation matching `main2.tex`: there exists a constant `C > 0` and an
explicit family of finite connected unit-capacity graphs of diameter `4` and unbounded size
`(k + 3) ^ 2 + 1` such that every tree-based `h`-hop oblivious routing (`h ≥ 1`) satisfies
`C * Real.sqrt (Fintype.card _) ≤ α * β * (h : ℝ)`. -/
theorem exists_unit_capacity_diam_four_family_tree_lower_bound :
    ∃ C > (0 : ℝ), ∀ k : ℕ,
      (spiderLadderGraph (k + 3)).Connected ∧
      (spiderLadderGraph (k + 3)).diam = 4 ∧
      (k + 3) ^ 2 + 1 = Fintype.card ((Fin (k + 3) × Fin (k + 3)) ⊕ Unit) ∧
      HasPolyBoundedWeights (spiderLadderGraph (k + 3)) 0 (fun _ ↦ 1) ∧
      ∀ (h : ℕ), 1 ≤ h → ∀ (β α : ℝ)
        (𝒯 : PMF (spiderLadderGraph (k + 3)).PartialTreeEmbedding)
        (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete),
        IsHopObliviousRouting (spiderLadderGraph (k + 3)) (fun _ ↦ 1) h β α
          (treeBasedRouting 𝒯 hcomp) →
          C * Real.sqrt (Fintype.card ((Fin (k + 3) × Fin (k + 3)) ⊕ Unit)) ≤ α * β * (h : ℝ) := by
  refine ⟨1 / 6, by norm_num, fun k ↦ ?_⟩
  refine ⟨spiderLadderGraph_connected, spiderLadderGraph_diam_eq_four (by omega),
    (card_spiderLadderGraph_vertices (k + 3)).symm, ⟨le_rfl, fun _ _ ↦ by norm_num⟩, ?_⟩
  intro h hh β α 𝒯 hcomp hR
  have hlb := treeBasedRouting_spiderLadderGraph_lower_bound (k := k + 3) (by omega) hh hcomp hR
  linarith

end LowerBound

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Depth-`2` BFS spanning tree of `spiderLadderGraph k` rooted at the apex `Sum.inr ()`, keeping
only uplinks and cross-links. -/
@[expose] def spiderLadderSpanningTree (k : ℕ) : SimpleGraph ((Fin k × Fin k) ⊕ Unit) where
  Adj u v := match u, v with
    | Sum.inl p, Sum.inl q =>
        p.2 = q.2 ∧ ((p.1.1 = 0 ∧ q.1.1 ≠ 0) ∨ (q.1.1 = 0 ∧ p.1.1 ≠ 0))
    | Sum.inl p, Sum.inr _ => p.1.1 = 0
    | Sum.inr _, Sum.inl q => q.1.1 = 0
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with p | _ <;> rcases v with q | _
    · rcases h with ⟨hpq, ⟨hi, hi'⟩ | ⟨hi', hi⟩⟩
      · exact ⟨hpq.symm, Or.inr ⟨hi, hi'⟩⟩
      · exact ⟨hpq.symm, Or.inl ⟨hi', hi⟩⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with p | _
    · rcases h with ⟨_, ⟨h0, hne⟩ | ⟨h0, hne⟩⟩ <;> omega
    · exact h⟩

/-- Definitional characterization of adjacency in `spiderLadderSpanningTree k`. -/
lemma spiderLadderSpanningTree_adj (k : ℕ) (u v : (Fin k × Fin k) ⊕ Unit) :
    (spiderLadderSpanningTree k).Adj u v ↔
      match u, v with
      | Sum.inl p, Sum.inl q =>
          p.2 = q.2 ∧ ((p.1.1 = 0 ∧ q.1.1 ≠ 0) ∨ (q.1.1 = 0 ∧ p.1.1 ≠ 0))
      | Sum.inl p, Sum.inr _ => p.1.1 = 0
      | Sum.inr _, Sum.inl q => q.1.1 = 0
      | Sum.inr _, Sum.inr _ => False :=
  Iff.rfl

@[simp, grind =]
lemma spiderLadderSpanningTree_adj_inl_inl (k : ℕ) (p q : Fin k × Fin k) :
    (spiderLadderSpanningTree k).Adj (Sum.inl p) (Sum.inl q) ↔
      p.2 = q.2 ∧ ((p.1.1 = 0 ∧ q.1.1 ≠ 0) ∨ (q.1.1 = 0 ∧ p.1.1 ≠ 0)) :=
  Iff.rfl

@[simp, grind =]
lemma spiderLadderSpanningTree_adj_inl_inr (k : ℕ) (p : Fin k × Fin k) (u : Unit) :
    (spiderLadderSpanningTree k).Adj (Sum.inl p) (Sum.inr u) ↔ p.1.1 = 0 :=
  Iff.rfl

@[simp, grind =]
lemma spiderLadderSpanningTree_adj_inr_inl (k : ℕ) (u : Unit) (p : Fin k × Fin k) :
    (spiderLadderSpanningTree k).Adj (Sum.inr u) (Sum.inl p) ↔ p.1.1 = 0 :=
  Iff.rfl

/-- The apex of `spiderLadderSpanningTree k` has no self-loops. -/
lemma spiderLadderSpanningTree_adj_inr_inr (k : ℕ) (u v : Unit) :
    (spiderLadderSpanningTree k).Adj (Sum.inr u) (Sum.inr v) ↔ False :=
  Iff.rfl

/-- `spiderLadderSpanningTree k` is a spanning subgraph of `spiderLadderGraph k`. -/
theorem spiderLadderSpanningTree_le (k : ℕ) :
    spiderLadderSpanningTree k ≤ spiderLadderGraph k := by
  intro u v h
  rcases u with p | _ <;> rcases v with q | _
  · exact Or.inr h
  · exact h
  · exact h
  · exact h

private def spanningTreeToApex (k : ℕ) :
    ∀ u : (Fin k × Fin k) ⊕ Unit,
      {w : (spiderLadderSpanningTree k).Walk u (Sum.inr ()) // w.length ≤ 2}
  | Sum.inr () => ⟨Walk.nil, by simp⟩
  | Sum.inl (i, j) =>
      if hi : i.1 = 0 then ⟨Walk.cons (by simp [hi]) Walk.nil, by simp⟩
      else
        let i₀ : Fin k := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
        have hadj₁ : (spiderLadderSpanningTree k).Adj (Sum.inl (i, j)) (Sum.inl (i₀, j)) :=
          ⟨rfl, Or.inr ⟨rfl, hi⟩⟩
        have hadj₂ : (spiderLadderSpanningTree k).Adj (Sum.inl (i₀, j)) (Sum.inr ()) := rfl
        ⟨Walk.cons hadj₁ (Walk.cons hadj₂ Walk.nil), by simp⟩

/-- Every `spiderLadderSpanningTree k` is a tree. -/
theorem spiderLadderSpanningTree_isTree (k : ℕ) : (spiderLadderSpanningTree k).IsTree := by
  classical
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ⟨(spanningTreeToApex k u).1.append (spanningTreeToApex k v).1.reverse⟩⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    card_spiderLadderGraph_vertices]
  let φ : Fin k × Fin k → Sym2 ((Fin k × Fin k) ⊕ Unit) := fun (i, j) ↦
    if i.1 = 0 then s(Sum.inr (), Sum.inl (i, j))
    else s(Sum.inl (⟨0, Nat.zero_lt_of_lt i.isLt⟩, j), Sum.inl (i, j))
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    by_cases h1 : i₁.1 = 0 <;> by_cases h2 : i₂.1 = 0
    · simp only [φ, h1, h2, ↓reduceIte, Sym2.eq_iff] at heq
      rcases heq with ⟨_, hpair⟩ | ⟨hbad, _⟩
      · exact Prod.ext (Fin.ext (by rw [h1, h2])) (congrArg Prod.snd (Sum.inl.inj hpair))
      · exact absurd hbad (by simp)
    · simp only [φ, h1, h2, ↓reduceIte, Sym2.eq_iff] at heq
      rcases heq with ⟨hbad, _⟩ | ⟨hbad, _⟩ <;> exact absurd hbad (by simp)
    · simp only [φ, h1, h2, ↓reduceIte, Sym2.eq_iff] at heq
      rcases heq with ⟨hbad, _⟩ | ⟨_, hbad⟩ <;> exact absurd hbad (by simp)
    · simp only [φ, h1, h2, ↓reduceIte, Sym2.eq_iff] at heq
      rcases heq with ⟨_, hp2⟩ | ⟨hp1, _⟩
      · exact Sum.inl.inj hp2 ▸ rfl
      · have hzero : (⟨0, Nat.zero_lt_of_lt i₁.isLt⟩ : Fin k) = i₂ :=
          congrArg Prod.fst (Sum.inl.inj hp1)
        exact absurd (congrArg Fin.val hzero).symm h2
  have himg : (spiderLadderSpanningTree k).edgeFinset = Finset.univ.image φ := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hadj
        rcases u with ⟨i₁, j₁⟩ | ⟨⟩ <;> rcases v with ⟨i₂, j₂⟩ | ⟨⟩
        · simp only [spiderLadderSpanningTree_adj_inl_inl] at hadj
          rcases hadj with ⟨rfl, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
          · refine ⟨(i₂, j₁), ?_⟩
            simp only [φ, h2, ↓reduceIte]
            rw [show (⟨0, Nat.zero_lt_of_lt i₂.isLt⟩ : Fin k) = i₁ from Fin.ext h1.symm]
          · refine ⟨(i₁, j₁), ?_⟩
            simp only [φ, h1, ↓reduceIte]
            rw [show (⟨0, Nat.zero_lt_of_lt i₁.isLt⟩ : Fin k) = i₂ from Fin.ext h2.symm,
              Sym2.eq_swap]
        · simp only [spiderLadderSpanningTree_adj_inl_inr] at hadj
          exact ⟨(i₁, j₁), by simp [φ, hadj, Sym2.eq_swap]⟩
        · simp only [spiderLadderSpanningTree_adj_inr_inl] at hadj
          exact ⟨(i₂, j₂), by simp [φ, hadj]⟩
        · exact absurd hadj (by simp)
      · rintro ⟨⟨i, j⟩, heq⟩
        rw [← mem_edgeSet (G := spiderLadderSpanningTree k), ← heq]
        by_cases hi : i.1 = 0 <;> simp [φ, hi]
  rw [himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, sq]

private noncomputable def spiderLadderTreeEmbedding (k : ℕ) :
    (spiderLadderGraph k).PartialTreeEmbedding where
  vertices := Set.univ
  tree := (spiderLadderSpanningTree k).comap Subtype.val
  isTree := by
    let iso : (spiderLadderSpanningTree k).comap Subtype.val ≃g spiderLadderSpanningTree k :=
      { toEquiv := Equiv.Set.univ ((Fin k × Fin k) ⊕ Unit), map_rel_iff' := Iff.rfl }
    exact iso.isTree_iff.mpr (spiderLadderSpanningTree_isTree k)
  edgePath := fun h ↦ ((spiderLadderSpanningTree_le k) h).toWalk
  edgePath_reverse := fun _ ↦ rfl

private lemma spiderLadderTreeEmbedding_glueWalk_isPath (k : ℕ) :
    ∀ {u v : (spiderLadderTreeEmbedding k).vertices}
      (q : (spiderLadderTreeEmbedding k).tree.Walk u v),
      q.IsPath → ((spiderLadderTreeEmbedding k).glueWalk q).IsPath := by
  intro u v q hq
  have hsupp : ((spiderLadderTreeEmbedding k).glueWalk q).support =
      q.support.map Subtype.val := by
    induction q with
    | nil => simp
    | cons hadj q' ih =>
      have hsub := ih hq.of_cons
      rw [PartialTreeEmbedding.glueWalk_cons, Walk.support_append, hsub]
      have hedge : ((spiderLadderTreeEmbedding k).edgePath hadj).support = [_, _] := rfl
      cases q' <;> simp [hedge]
  rw [Walk.isPath_def, hsupp]
  exact hq.support_nodup.map Subtype.val_injective

private lemma spiderLadderTreeEmbedding_glueWalk_length (k : ℕ) :
    ∀ {u v : (spiderLadderTreeEmbedding k).vertices}
      (q : (spiderLadderTreeEmbedding k).tree.Walk u v),
      ((spiderLadderTreeEmbedding k).glueWalk q).length = q.length
  | _, _, Walk.nil => rfl
  | _, _, Walk.cons hadj q' => by
    rw [PartialTreeEmbedding.glueWalk_cons, Walk.length_append, Walk.length_cons,
      spiderLadderTreeEmbedding_glueWalk_length k q']
    have hel : ((spiderLadderTreeEmbedding k).edgePath hadj).length = 1 := rfl
    omega

/-- Concrete nontrivial positive witness on `spiderLadderGraph 3`: the graph is nonempty,
connected, has diameter `4`, has `10` vertices, admits polynomially bounded unit capacities
`HasPolyBoundedWeights _ 0 (fun _ ↦ 1)`, and admits an explicit tree-based `4`-hop oblivious
routing with `β = 1` and `α = 50`. -/
theorem spiderLadderGraph_three_witness :
    Nonempty ((Fin 3 × Fin 3) ⊕ Unit) ∧
      (spiderLadderGraph 3).Connected ∧
      (spiderLadderGraph 3).diam = 4 ∧
      Fintype.card ((Fin 3 × Fin 3) ⊕ Unit) = 10 ∧
      HasPolyBoundedWeights (spiderLadderGraph 3) 0 (fun _ ↦ 1) ∧
      ∃ (𝒯 : PMF (spiderLadderGraph 3).PartialTreeEmbedding)
        (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete),
        IsHopObliviousRouting (spiderLadderGraph 3) (fun _ ↦ 1) 4 1 50
          (treeBasedRouting 𝒯 hcomp) := by
  refine ⟨⟨Sum.inr ()⟩, spiderLadderGraph_connected, spiderLadderGraph_diam_eq_four (by omega),
    by simp, ⟨le_rfl, fun _ _ ↦ by norm_num⟩, ?_⟩
  let T := spiderLadderTreeEmbedding 3
  let 𝒯 : PMF (spiderLadderGraph 3).PartialTreeEmbedding := PMF.pure T
  have hcomp : ∀ T' ∈ 𝒯.support, T'.IsComplete := fun T' hT' ↦ by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hT'
    subst hT'; rfl
  refine ⟨𝒯, hcomp, le_rfl, by norm_num, ?_, ?_⟩
  · intro s t _ p hp
    refine treeBasedRouting_length_le 𝒯 hcomp (fun T' hT' u v ↦ ?_) s t hp
    rw [PMF.support_pure, Set.mem_singleton_iff] at hT'
    subst hT'
    rw [PartialTreeEmbedding.walk_def, spiderLadderTreeEmbedding_glueWalk_length]
    let q₀ : (spiderLadderSpanningTree 3).Walk u.1 v.1 :=
      (spanningTreeToApex 3 u.1).1.append (spanningTreeToApex 3 v.1).1.reverse
    have hlen₀ : q₀.length ≤ 4 := by
      have h1 := (spanningTreeToApex 3 u.1).2
      have h2 := (spanningTreeToApex 3 v.1).2
      simp only [q₀, Walk.length_append, Walk.length_reverse]; omega
    let iso : (spiderLadderSpanningTree 3) ≃g T.tree :=
      { toEquiv := (Equiv.Set.univ ((Fin 3 × Fin 3) ⊕ Unit)).symm, map_rel_iff' := Iff.rfl }
    have hdist : T.tree.dist u v ≤ (q₀.map iso.toHom).length := dist_le (q₀.map iso.toHom)
    rw [T.isTree.uniquePath_length_eq_dist u v]
    rw [Walk.length_map] at hdist
    exact_mod_cast hdist.trans hlen₀ |>.trans (by norm_num : (4 : ℕ) ≤ 1 * 4)
  · intro D hD
    have hc : ∀ e ∈ (spiderLadderGraph 3).edgeSet, (0 : ℝ) < 1 := fun _ _ ↦ zero_lt_one
    have hd1 : hopCongestionENN (spiderLadderGraph 3) (fun _ ↦ 1)
        (hopFlowENN (spiderLadderGraph 3) (d1Demand (spiderLadderGraph 3) (fun _ ↦ 1))
          (treeBasedRouting 𝒯 hcomp)) ≤ ENNReal.ofReal 100 := by
      rw [hopCongestionENN_le_iff hc]
      intro e _
      rw [ENNReal.ofReal_one, mul_one, hopFlowENN_def]
      calc
        ∑ s : (Fin 3 × Fin 3) ⊕ Unit, ∑ t : (Fin 3 × Fin 3) ⊕ Unit,
            ENNReal.ofReal (d1Demand (spiderLadderGraph 3) (fun _ ↦ 1) s t) *
              walkExpectedEdgeCount (treeBasedRouting 𝒯 hcomp s t) e
            ≤ ∑ _s : (Fin 3 × Fin 3) ⊕ Unit, ∑ _t : (Fin 3 × Fin 3) ⊕ Unit, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
          have hd_le : ENNReal.ofReal (d1Demand (spiderLadderGraph 3) (fun _ ↦ 1) s t) ≤ 1 := by
            by_cases hst : (spiderLadderGraph 3).Adj s t <;> simp [hst]
          have hw_le : walkExpectedEdgeCount (treeBasedRouting 𝒯 hcomp s t) e ≤ 1 := by
            rw [treeBasedRouting_walkExpectedEdgeCount, tsum_eq_single T]
            · have hT_mem : ∀ x : (Fin 3 × Fin 3) ⊕ Unit, x ∈ T.vertices := fun x ↦ Set.mem_univ x
              have hpath : (T.walk ⟨s, hT_mem s⟩ ⟨t, hT_mem t⟩).IsPath := by
                rw [PartialTreeEmbedding.walk_def]
                exact spiderLadderTreeEmbedding_glueWalk_isPath 3 _
                  (T.isTree.uniquePath_isPath _ _)
              simp only [𝒯, PMF.pure_apply, ↓reduceIte, one_mul,
                T.partialWalkEdgeCount_mk e (hT_mem s) (hT_mem t)]
              exact_mod_cast hpath.edgeCount_le_one e
            · intro T' hT'; simp [𝒯, hT']
          calc
            ENNReal.ofReal (d1Demand (spiderLadderGraph 3) (fun _ ↦ 1) s t) *
                walkExpectedEdgeCount (treeBasedRouting 𝒯 hcomp s t) e ≤ 1 * 1 :=
              mul_le_mul' hd_le hw_le
            _ = 1 := one_mul 1
        _ = ENNReal.ofReal 100 := by
          simp [Fintype.card_sum, Fintype.card_prod, ENNReal.ofReal_ofNat]; norm_num
    have htrans := hopCongestionENN_treeBasedRouting_le_half_mul_of_d1Demand hc hcomp
      (by norm_num : (0 : ℝ) ≤ 100) hd1 hD
    have hhalf : (100 : ℝ) / 2 = 50 := by norm_num
    rw [hhalf] at htrans
    exact htrans.trans (mul_le_mul_of_nonneg_left
      (optHopCongestion_anti_hop (spiderLadderGraph 3) (fun _ ↦ 1) le_top D) bot_le)

/-- Concrete nontrivial negative witnesses: `spiderLadderGraph 7` admits no tree-based `1`-hop
oblivious routing with `β = 1` and `α = 1`, and zero capacities violate `HasPolyBoundedWeights`
on `spiderLadderGraph 3`. -/
theorem not_exists_treeBasedRouting_spiderLadderGraph_seven :
    (¬ ∃ (𝒯 : PMF (spiderLadderGraph 7).PartialTreeEmbedding)
      (hcomp : ∀ T ∈ 𝒯.support, T.IsComplete),
      IsHopObliviousRouting (spiderLadderGraph 7) (fun _ ↦ 1) 1 1 1
        (treeBasedRouting 𝒯 hcomp)) ∧
      ¬ HasPolyBoundedWeights (spiderLadderGraph 3) 0 (fun _ ↦ 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨𝒯, hcomp, hR⟩
    have hlb := treeBasedRouting_spiderLadderGraph_lower_bound (k := 7) (by omega) le_rfl hcomp hR
    rw [card_spiderLadderGraph_vertices] at hlb
    have h7 : (6 : ℝ) < Real.sqrt (((7 ^ 2 + 1 : ℕ) : ℝ)) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    norm_num at h7 hlb; linarith
  · intro hw
    have hadj : (spiderLadderGraph 3).Adj (Sum.inr ())
        (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)) := by simp
    have hle := (hw.2 _ ((mem_edgeSet (G := spiderLadderGraph 3)).mpr hadj)).1
    norm_num at hle

end Witnesses

end Papers.«arxiv_2011_10446»
