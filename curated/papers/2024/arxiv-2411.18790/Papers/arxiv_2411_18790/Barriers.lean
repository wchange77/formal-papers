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

public import Papers.arxiv_2411_18790.HighProbAndAllMaximal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Barriers to Improvement and Realizability of Bounded Strict Partial Orders

This module formalizes Section 4 (`sec:barriers`, `main.tex:311-430`) of Arora, Eppstein, and
Le Huynh, *Fast Schulze Voting Using Quickselect* (`arXiv:2411.18790`):

* Section 4.1 (`main.tex:320-353`): Example 1 (Figure 1, Table 1) showing that locally refining
  the Schulze order using a randomly chosen ballot creates a cycle.
* Section 4.2 (`main.tex:361-401`): Example 2 (Figure 2, Table 2) showing that restricting
  beatpath computations to the induced subgraph `{A, B, C}` or `{A, B}` reverses `A > B`.
* Section 4.3 (`main.tex:409-430`): Theorem 4 and Example 3 proving that every finite strict
  partial order with a unique maximal element `t` and a unique minimal element `b` is realized
  as the Schulze order of a weighted majority graph (even with total-order ballots and distinct
  edge weights), together with a formalization note witness for the `|M| = 2` boundary case of
  Example 3's weight assignment.
* Non-degenerate intended-domain joint-hypothesis witnesses for the main theorems.

## Main definitions

* `example1Profile`, `example1Graph`: the 3-candidate, 4-voter election of Example 1
  (`fig:example-1-weighted-majority`, `tab:example-1-beatpaths`).
* `example2Weight`, `example2Graph`: the 4-candidate antisymmetric graph of Example 2
  (`fig:example-2-weighted-majority`, `tab:example-2-beatpaths`).
* `example3Weight`: the 4-pool (`tiny < small < medium < large`) weight assignment of Example 3
  (`main.tex:416-425`).

## Main results

* `example1_majorityGraph_eq`, `example1_beatpaths`, `example1_local_tiebreak_cycle`:
  complete verification of Example 1 (`main.tex:320-353`).
* `example2_beatpaths`, `example2_schulzeOrder`, `example2_induced_ABC_reverses_AB`,
  `example2_induced_AB_reverses_AB`: complete verification of Example 2 (`main.tex:361-401`).
* `example3_card_two_reverses`: formalization note witness showing that literally assigning a
  positive small weight to `(b, t)` in Example 3 reverses the order when `|M| = 2`.
* `schulzeOrder_realizes_bounded_strictPartialOrder`: **Theorem 4** (`main.tex:409-411`).
-/

public section

namespace Papers.arxiv_2411_18790

open Cslib.GameTheory.SocialChoice

/-! ### Private computable beatpath evaluator on finite complete graphs -/

section ConcreteBeatpath

private theorem foldl_max_ge {α β : Type*} [LinearOrder β] (f : α → β) :
    ∀ (l : List α) (init : β),
      init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], _ => ⟨le_rfl, fun _ h => by simp at h⟩
  | a :: l, init => by
      rcases foldl_max_ge f l (max init (f a)) with ⟨hinit, hmem⟩
      refine ⟨(le_max_left _ _).trans hinit, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans hinit
      · exact hmem x hx'

private theorem foldl_max_le {α β : Type*} [LinearOrder β] (f : α → β) (b : β) :
    ∀ (l : List α) (init : β),
      init ≤ b → (∀ x ∈ l, f x ≤ b) → l.foldl (fun acc x => max acc (f x)) init ≤ b
  | [], _, hinit, _ => hinit
  | a :: l, init, hinit, hall =>
      foldl_max_le f b l (max init (f a))
        (max_le hinit (hall a List.mem_cons_self))
        (fun x hx => hall x (List.mem_cons_of_mem a hx))

private def bpComplete {n : ℕ} (w : Fin n → Fin n → ℤ) :
    ℕ → Fin n → Fin n → WithTop (WithBot ℤ)
  | 0, u, v => if u = v then ⊤ else ⊥
  | k + 1, u, v =>
      (List.finRange n).foldl
        (fun acc x =>
          let e : WithTop (WithBot ℤ) := if u = x then ⊥ else ↑(↑(w u x) : WithBot ℤ)
          max acc (min e (bpComplete w k x v)))
        (bpComplete w k u v)

private theorem bpComplete_self {n : ℕ} (w : Fin n → Fin n → ℤ) (k : ℕ) (u : Fin n) :
    bpComplete w k u u = ⊤ := by
  induction k with
  | zero => simp [bpComplete]
  | succ k ih =>
      apply top_unique
      rw [← ih]
      exact (foldl_max_ge _ (List.finRange n) (bpComplete w k u u)).1

private theorem bottleneck_le_bpComplete {n : ℕ} {G : WeightedDigraph (Fin n) ℤ}
    {w : Fin n → Fin n → ℤ}
    (hdiag : ∀ u, G.weight u u = ⊥)
    (hoff : ∀ u v, u ≠ v → G.weight u v = ↑(w u v)) :
    ∀ {k : ℕ} {u v : Fin n} (p : DirWalk (Fin n) u v), p.length ≤ k →
      p.bottleneck G ≤ bpComplete w k u v
  | 0, _, _, .nil, _ => by simp [bpComplete]
  | 0, _, _, .cons p, hlen => by simp only [DirWalk.length_cons] at hlen; omega
  | k + 1, u, _, .nil, _ => by simp [bpComplete_self]
  | k + 1, u, v, @DirWalk.cons _ _ x _ p, hlen => by
      have hp : p.length ≤ k := by simp only [DirWalk.length_cons] at hlen; omega
      have ih := bottleneck_le_bpComplete hdiag hoff p hp
      have hedge : (G.weight u x : WithTop (WithBot ℤ)) =
          (if u = x then ⊥ else ↑(↑(w u x) : WithBot ℤ)) := by
        by_cases hux : u = x
        · subst hux; simp [hdiag u]
        · simp [hux, hoff u x hux]
      rw [DirWalk.bottleneck_cons, hedge]
      let g : Fin n → WithTop (WithBot ℤ) := fun y =>
        min (if u = y then (⊥ : WithTop (WithBot ℤ)) else ↑(↑(w u y) : WithBot ℤ))
          (bpComplete w k y v)
      exact (min_le_min_left _ ih).trans
        ((foldl_max_ge g (List.finRange n) (bpComplete w k u v)).2 x (List.mem_finRange x))

private theorem bpComplete_le_beatpath {n : ℕ} {G : WeightedDigraph (Fin n) ℤ}
    {w : Fin n → Fin n → ℤ}
    (hdiag : ∀ u, G.weight u u = ⊥)
    (hoff : ∀ u v, u ≠ v → G.weight u v = ↑(w u v)) :
    ∀ (k : ℕ) (u v : Fin n), bpComplete w k u v ≤ beatpath G u v
  | 0, u, v => by
      by_cases huv : u = v
      · subst huv; simp [bpComplete]
      · simp [bpComplete, huv]
  | k + 1, u, v => by
      refine foldl_max_le _ (beatpath G u v) (List.finRange n) (bpComplete w k u v)
        (bpComplete_le_beatpath hdiag hoff k u v) fun x _ => ?_
      have hedge : (if u = x then (⊥ : WithTop (WithBot ℤ)) else ↑(↑(w u x) : WithBot ℤ)) =
          (G.weight u x : WithTop (WithBot ℤ)) := by
        by_cases hux : u = x
        · subst hux; simp [hdiag u]
        · simp [hux, hoff u x hux]
      rw [hedge]
      exact (min_le_min (weight_le_beatpath G u x)
        (bpComplete_le_beatpath hdiag hoff k x v)).trans (min_beatpath_le G u x v)

private theorem beatpath_eq_bpComplete {n : ℕ} {G : WeightedDigraph (Fin n) ℤ}
    {w : Fin n → Fin n → ℤ}
    (hdiag : ∀ u, G.weight u u = ⊥)
    (hoff : ∀ u v, u ≠ v → G.weight u v = ↑(w u v)) (u v : Fin n) :
    beatpath G u v = bpComplete w (n - 1) u v := by
  apply le_antisymm
  · rcases exists_isPath_bottleneck_eq_beatpath G u v with ⟨p, hp, hbot⟩
    rw [← hbot]
    have hlen : p.length ≤ n - 1 := by
      have hlt := hp.length_lt_card
      simp only [Fintype.card_fin] at hlt
      omega
    exact bottleneck_le_bpComplete hdiag hoff p hlen
  · exact bpComplete_le_beatpath hdiag hoff (n - 1) u v

end ConcreteBeatpath

/-! ### Section 4.1: Example 1 — Tiebreak order barrier (`main.tex:320-353`) -/

section Example1

/-- Construct a `Ranking α` from an injective rank function `r : α → ℕ` (smaller rank means
more preferred). -/
def rankingOfInjective {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : Ranking α where
  Prefers a b := r a < r b
  irrefl a := lt_irrefl (r a)
  trans _ _ _ h₁ h₂ := lt_trans h₁ h₂
  total a b hab := by
    rcases lt_trichotomy (r a) (r b) with h | h | h
    · exact Or.inl h
    · exact absurd (hr h) hab
    · exact Or.inr h

/-- The 4-voter preference profile over 3 candidates `{0 = A, 1 = B, 2 = C}` in Example 1
(`main.tex:321`): `A>B>C`, `C>A>B`, `A>C>B`, and `B>C>A`. -/
def example1Profile : Profile (Fin 4) (Fin 3)
  | 0 => rankingOfInjective (fun x : Fin 3 => match x.1 with | 0 => 0 | 1 => 1 | _ => 2)
      (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
  | 1 => rankingOfInjective (fun x : Fin 3 => match x.1 with | 2 => 0 | 0 => 1 | _ => 2)
      (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
  | 2 => rankingOfInjective (fun x : Fin 3 => match x.1 with | 0 => 0 | 2 => 1 | _ => 2)
      (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)
  | 3 => rankingOfInjective (fun x : Fin 3 => match x.1 with | 1 => 0 | 2 => 1 | _ => 2)
      (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all)

/-- Edge weights of Figure 1 (`fig:example-1-weighted-majority`, `main.tex:323-336`). -/
def example1Weight : Fin 3 → Fin 3 → ℤ
  | 0, 1 => 2
  | 1, 0 => -2
  | _, _ => 0

/-- Weighted majority graph for Example 1 (`fig:example-1-weighted-majority`). -/
def example1Graph : WeightedDigraph (Fin 3) ℤ :=
  WeightedDigraph.ofComplete example1Weight

private theorem example1_prefers_decide (v : Fin 4) (x y : Fin 3) :
    (example1Profile v).Prefers x y ↔
      match v.1, x.1, y.1 with
      | 0, 0, 1 | 0, 0, 2 | 0, 1, 2 => True
      | 1, 2, 0 | 1, 2, 1 | 1, 0, 1 => True
      | 2, 0, 2 | 2, 0, 1 | 2, 2, 1 => True
      | 3, 1, 2 | 3, 1, 0 | 3, 2, 0 => True
      | _, _, _ => False := by
  fin_cases v <;> fin_cases x <;> fin_cases y <;>
    simp [example1Profile, rankingOfInjective]

/-- The weighted majority graph of `example1Profile` equals `example1Graph` (Figure 1,
`main.tex:321`). -/
theorem example1_majorityGraph_eq :
    WeightedDigraph.majorityGraph (profileToStrictOrder example1Profile) = example1Graph := by
  have hvc : ∀ a b : Fin 3,
      voteCount (profileToStrictOrder example1Profile) a b =
      ∑ v : Fin 4, if (match v.1, a.1, b.1 with
        | 0, 0, 1 | 0, 0, 2 | 0, 1, 2 => true
        | 1, 2, 0 | 1, 2, 1 | 1, 0, 1 => true
        | 2, 0, 2 | 2, 0, 1 | 2, 2, 1 => true
        | 3, 1, 2 | 3, 1, 0 | 3, 2, 0 => true
        | _, _, _ => false) then (1 : ℕ) else 0 := by
    classical
    intro a b
    rw [voteCount_profileToStrictOrder, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [example1_prefers_decide]
    fin_cases v <;> fin_cases a <;> fin_cases b <;> simp
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [example1Graph]
  · rw [WeightedDigraph.majorityGraph_weight_ne _ hxy,
      example1Graph, WeightedDigraph.ofComplete_weight_ne _ hxy]
    congr 1
    rw [majorityWeight_eq_sub, hvc x y, hvc y x]
    fin_cases x <;> fin_cases y <;>
      first | exact absurd rfl hxy | decide

private theorem example1_beatpath_eq (u v : Fin 3) :
    beatpath example1Graph u v = bpComplete example1Weight 2 u v :=
  beatpath_eq_bpComplete (fun a => by simp [example1Graph])
    (fun a b hab => by simp [example1Graph, hab]) u v

/-- Exact beatpath matrix of Example 1 (Table 1, `tab:example-1-beatpaths`, `main.tex:339-350`):
`B(A, B) = 2` and all other off-diagonal entries equal `0`. -/
theorem example1_beatpaths :
    beatpath example1Graph 0 1 = ↑(↑(2 : ℤ) : WithBot ℤ) ∧
    beatpath example1Graph 0 2 = ↑(↑(0 : ℤ) : WithBot ℤ) ∧
    beatpath example1Graph 1 0 = ↑(↑(0 : ℤ) : WithBot ℤ) ∧
    beatpath example1Graph 1 2 = ↑(↑(0 : ℤ) : WithBot ℤ) ∧
    beatpath example1Graph 2 0 = ↑(↑(0 : ℤ) : WithBot ℤ) ∧
    beatpath example1Graph 2 1 = ↑(↑(0 : ℤ) : WithBot ℤ) := by
  simp only [example1_beatpath_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Schulze order and maximal elements of Example 1 (`main.tex:321`): the unique strict
comparison is `B < A` (`A > B`), while `A || C` and `B || C`, so `{A, C}` are the two maximal
elements. -/
theorem example1_schulzeOrder :
    (schulzeOrder example1Graph).lt 1 0 ∧
    (schulzeOrder example1Graph).incomp 0 2 ∧
    (schulzeOrder example1Graph).incomp 1 2 ∧
    maximalElements example1Graph = {0, 2} := by
  rcases example1_beatpaths with ⟨h01, h02, h10, h12, h20, h21⟩
  have h10_lt : (schulzeOrder example1Graph).lt 1 0 := by
    rw [schulzeOrder_lt_iff, h10, h01]
    decide
  have h02_inc : (schulzeOrder example1Graph).incomp 0 2 := by
    rw [schulzeOrder_incomp_iff, h02, h20]
  have h12_inc : (schulzeOrder example1Graph).incomp 1 2 := by
    rw [schulzeOrder_incomp_iff, h12, h21]
  refine ⟨h10_lt, h02_inc, h12_inc, ?_⟩
  ext x
  rw [mem_maximalElements_iff, StrictPartialOrder.isMaximal_iff]
  fin_cases x
  · refine ⟨fun _ => by simp, fun _ y => ?_⟩
    fin_cases y
    · exact (schulzeOrder example1Graph).irrefl 0
    · exact (schulzeOrder example1Graph).asymm h10_lt
    · exact ((StrictPartialOrder.incomp_iff _).mp h02_inc).1
  · refine ⟨fun hmax => absurd h10_lt (hmax 0), fun hx => by simp at hx⟩
  · refine ⟨fun _ => by simp, fun _ y => ?_⟩
    fin_cases y
    · exact ((StrictPartialOrder.incomp_iff _).mp h02_inc).2
    · exact ((StrictPartialOrder.incomp_iff _).mp h12_inc).2
    · exact (schulzeOrder example1Graph).irrefl 2

/-- Local tiebreak relation refining the Schulze order of Example 1 by breaking incomparable
pairs according to voter 3's ballot `B > C > A` (`main.tex:352`). -/
def example1LocalTiebreak (x y : Fin 3) : Prop :=
  (schulzeOrder example1Graph).lt x y ∨
    ((schulzeOrder example1Graph).incomp x y ∧ (example1Profile 3).Prefers y x)

/-- **Example 1 barrier** (`main.tex:352`): using voter 3's ballot `B > C > A` to locally break
ties between incomparable pairs produces the 3-cycle `B < A`, `C < B`, `A < C`
(`A > B > C > A`), so no strict partial order has relation `example1LocalTiebreak`. -/
theorem example1_local_tiebreak_cycle :
    example1LocalTiebreak 1 0 ∧
    example1LocalTiebreak 2 1 ∧
    example1LocalTiebreak 0 2 ∧
    ¬ ∃ ord : StrictPartialOrder (Fin 3), ord.lt = example1LocalTiebreak := by
  rcases example1_schulzeOrder with ⟨h10, h02, h12, _⟩
  have hc1 : example1LocalTiebreak 1 0 := Or.inl h10
  have hc2 : example1LocalTiebreak 2 1 :=
    Or.inr ⟨(schulzeOrder example1Graph).incomp_symm h12,
      (example1_prefers_decide 3 1 2).mpr trivial⟩
  have hc3 : example1LocalTiebreak 0 2 :=
    Or.inr ⟨h02, (example1_prefers_decide 3 2 0).mpr trivial⟩
  refine ⟨hc1, hc2, hc3, ?_⟩
  rintro ⟨ord, hord⟩
  have h1 : ord.lt 1 0 := by rw [hord]; exact hc1
  have h2 : ord.lt 2 1 := by rw [hord]; exact hc2
  have h3 : ord.lt 0 2 := by rw [hord]; exact hc3
  exact ord.irrefl 0 (ord.trans h3 (ord.trans h2 h1))

end Example1

/-! ### Section 4.2: Example 2 — Induced subgraph barrier (`main.tex:361-401`) -/

section Example2

/-- Antisymmetric integer edge weights of Figure 2 (`fig:example-2-weighted-majority`,
`main.tex:363-380`) on `{0 = A, 1 = B, 2 = C, 3 = D}`:
`B→A: 1`, `D→B: 2`, `C→D: 3`, `A→D: 4`, `B→C: 5`, `A→C: 6`, and negations on reversed edges. -/
def example2Weight : Fin 4 → Fin 4 → ℤ
  | 1, 0 => 1 | 0, 1 => -1
  | 3, 1 => 2 | 1, 3 => -2
  | 2, 3 => 3 | 3, 2 => -3
  | 0, 3 => 4 | 3, 0 => -4
  | 1, 2 => 5 | 2, 1 => -5
  | 0, 2 => 6 | 2, 0 => -6
  | _, _ => 0

/-- Complete antisymmetric weighted majority graph for Example 2
(`fig:example-2-weighted-majority`). -/
def example2Graph : WeightedDigraph (Fin 4) ℤ :=
  WeightedDigraph.ofComplete example2Weight

theorem example2Weight_antisymm (x y : Fin 4) : example2Weight y x = -example2Weight x y := by
  fin_cases x <;> fin_cases y <;> decide

theorem example2Graph_hasDistinctWeights : example2Graph.HasDistinctWeights := by
  rw [WeightedDigraph.hasDistinctWeights_iff]
  intro u₁ v₁ u₂ v₂ h₁ h₂ _ heq
  fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;>
    simp_all [example2Graph, example2Weight]

/-- `example2Graph` is realizable as the weighted majority graph `G_{M,N,P}` of a finite
strict partial order voter profile (`main.tex:362`). -/
theorem example2Graph_realizable :
    ∃ (K : ℕ) (P : StrictOrderProfile (Fin K) (Fin 4)),
      WeightedDigraph.majorityGraph P = example2Graph := by
  rcases exists_strictOrderProfile_majorityWeight example2Weight example2Weight_antisymm with
    ⟨K, P, hP⟩
  refine ⟨K, P, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [example2Graph]
  · simp [example2Graph, hxy, hP x y]

private theorem example2_beatpath_eq (u v : Fin 4) :
    beatpath example2Graph u v = bpComplete example2Weight 3 u v :=
  beatpath_eq_bpComplete (fun a => by simp [example2Graph])
    (fun a b hab => by simp [example2Graph, hab]) u v

/-- Exact beatpath matrix of Example 2 (Table 2, `tab:example-2-beatpaths`, `main.tex:384-396`). -/
theorem example2_beatpaths :
    beatpath example2Graph 0 1 = ↑(↑(2 : ℤ) : WithBot ℤ) ∧
    beatpath example2Graph 0 2 = ↑(↑(6 : ℤ) : WithBot ℤ) ∧
    beatpath example2Graph 0 3 = ↑(↑(4 : ℤ) : WithBot ℤ) ∧
    beatpath example2Graph 1 0 = ↑(↑(1 : ℤ) : WithBot ℤ) ∧
    beatpath example2Graph 1 2 = ↑(↑(5 : ℤ) : WithBot ℤ) ∧
    beatpath example2Graph 1 3 = ↑(↑(3 : ℤ) : WithBot ℤ) ∧
    beatpath example2Graph 2 0 = ↑(↑(1 : ℤ) : WithBot ℤ) ∧
    beatpath example2Graph 2 1 = ↑(↑(2 : ℤ) : WithBot ℤ) ∧
    beatpath example2Graph 2 3 = ↑(↑(3 : ℤ) : WithBot ℤ) ∧
    beatpath example2Graph 3 0 = ↑(↑(1 : ℤ) : WithBot ℤ) ∧
    beatpath example2Graph 3 1 = ↑(↑(2 : ℤ) : WithBot ℤ) ∧
    beatpath example2Graph 3 2 = ↑(↑(2 : ℤ) : WithBot ℤ) := by
  simp only [example2_beatpath_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Full-graph Schulze order of Example 2 (`main.tex:398`): the total order `A > B > C > D`
(`0 > 1 > 2 > 3`), with `A = 0` as the unique top element. -/
theorem example2_schulzeOrder :
    (∀ x y : Fin 4, (schulzeOrder example2Graph).lt x y ↔ y < x) ∧
    (schulzeOrder example2Graph).IsTop 0 := by
  have hlt : ∀ x y : Fin 4, (schulzeOrder example2Graph).lt x y ↔ y < x := by
    intro x y
    rw [schulzeOrder_lt_iff, example2_beatpath_eq, example2_beatpath_eq]
    fin_cases x <;> fin_cases y <;> decide
  refine ⟨hlt, (StrictPartialOrder.isTop_iff _).mpr fun x hx => ?_⟩
  rw [hlt]
  fin_cases x <;> simp_all

/-- Induced subgraph of Example 2 on `{A, B, C}` (`Fin 3` embedded via `Fin.castSucc`,
`main.tex:400`). -/
def example2SubABC : WeightedDigraph (Fin 3) ℤ :=
  ⟨fun i j => example2Graph.weight i.castSucc j.castSucc⟩

/-- Induced subgraph of Example 2 on `{A, B}` (`Fin 2` embedded via `Fin.castLE`,
`main.tex:400`). -/
def example2SubAB : WeightedDigraph (Fin 2) ℤ :=
  ⟨fun i j => example2Graph.weight (Fin.castLE (by omega) i) (Fin.castLE (by omega) j)⟩

private theorem example2SubABC_beatpath_eq (u v : Fin 3) :
    beatpath example2SubABC u v =
      bpComplete (fun i j : Fin 3 => example2Weight i.castSucc j.castSucc) 2 u v :=
  beatpath_eq_bpComplete (fun a => by simp [example2SubABC, example2Graph])
    (fun a b hab => by
      have hne : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective 3 h)
      simp [example2SubABC, example2Graph, hne]) u v

private theorem example2SubAB_beatpath_eq (u v : Fin 2) :
    beatpath example2SubAB u v =
      bpComplete (fun i j : Fin 2 =>
        example2Weight (Fin.castLE (by omega) i) (Fin.castLE (by omega) j)) 1 u v :=
  beatpath_eq_bpComplete (fun a => by simp [example2SubAB, example2Graph])
    (fun a b hab => by
      have hne : Fin.castLE (by omega : 2 ≤ 4) a ≠ Fin.castLE (by omega) b :=
        fun h => hab (Fin.castLE_injective (by omega) h)
      simp [example2SubAB, example2Graph, hne]) u v

/-- **Example 2 barrier (induced subgraph `{A, B, C}`)** (`main.tex:400`): removing `D` leaves
`B(A, B) = -1 < 1 = B(B, A)`, yielding `B > A` (`0 < 1`) in the induced subgraph `{A, B, C}`,
disagreeing with `A > B` in the full graph. -/
theorem example2_induced_ABC_reverses_AB :
    beatpath example2SubABC 0 1 = ↑(↑(-1 : ℤ) : WithBot ℤ) ∧
    beatpath example2SubABC 1 0 = ↑(↑(1 : ℤ) : WithBot ℤ) ∧
    (schulzeOrder example2SubABC).lt 0 1 ∧
    (schulzeOrder example2Graph).lt 1 0 := by
  refine ⟨?_, ?_, ?_, (example2_schulzeOrder.1 1 0).mpr (by decide)⟩
  · rw [example2SubABC_beatpath_eq]; decide
  · rw [example2SubABC_beatpath_eq]; decide
  · rw [schulzeOrder_lt_iff, example2SubABC_beatpath_eq, example2SubABC_beatpath_eq]; decide

/-- **Example 2 barrier (induced subgraph `{A, B}`)** (`main.tex:400`): in the induced subgraph
`{A, B}`, `B(A, B) = -1 < 1 = B(B, A)`, yielding `B > A` (`0 < 1`), again disagreeing with
`A > B` in the full graph. -/
theorem example2_induced_AB_reverses_AB :
    beatpath example2SubAB 0 1 = ↑(↑(-1 : ℤ) : WithBot ℤ) ∧
    beatpath example2SubAB 1 0 = ↑(↑(1 : ℤ) : WithBot ℤ) ∧
    (schulzeOrder example2SubAB).lt 0 1 ∧
    (schulzeOrder example2Graph).lt 1 0 := by
  refine ⟨?_, ?_, ?_, (example2_schulzeOrder.1 1 0).mpr (by decide)⟩
  · rw [example2SubAB_beatpath_eq]; decide
  · rw [example2SubAB_beatpath_eq]; decide
  · rw [schulzeOrder_lt_iff, example2SubAB_beatpath_eq, example2SubAB_beatpath_eq]; decide

end Example2

/-! ### Section 4.3: Example 3 and Theorem 4 (`main.tex:403-430`) -/

section StructureTheorem

variable {M : Type*} [Fintype M]

/-- Pair index `code e x y < m^2` from an enumeration `e : M ≃ Fin m`. -/
private def pairCode (e : M ≃ Fin (Fintype.card M)) (x y : M) : ℤ :=
  ((e x).1 * Fintype.card M + (e y).1 : ℕ)

private theorem pairCode_bounds (e : M ≃ Fin (Fintype.card M)) (x y : M) :
    0 ≤ pairCode e x y ∧ pairCode e x y < ((Fintype.card M) ^ 2 : ℕ) := by
  unfold pairCode
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have hx : (e x).1 < Fintype.card M := (e x).2
  have hy : (e y).1 < Fintype.card M := (e y).2
  have hlt : (e x).1 * Fintype.card M + (e y).1 < Fintype.card M * Fintype.card M := by
    have h1 : (e x).1 + 1 ≤ Fintype.card M := hx
    calc (e x).1 * Fintype.card M + (e y).1
        < (e x).1 * Fintype.card M + Fintype.card M := by omega
      _ = ((e x).1 + 1) * Fintype.card M := by ring
      _ ≤ Fintype.card M * Fintype.card M := Nat.mul_le_mul_right _ h1
  have hsq : Fintype.card M * Fintype.card M = (Fintype.card M) ^ 2 := by ring
  rw [← hsq]
  exact_mod_cast hlt

private theorem pairCode_injective (e : M ≃ Fin (Fintype.card M))
    {x₁ y₁ x₂ y₂ : M} (h : pairCode e x₁ y₁ = pairCode e x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  unfold pairCode at h
  have hnat : (e x₁).1 * Fintype.card M + (e y₁).1 = (e x₂).1 * Fintype.card M + (e y₂).1 := by
    exact_mod_cast h
  have hy₁ : (e y₁).1 < Fintype.card M := (e y₁).2
  have hy₂ : (e y₂).1 < Fintype.card M := (e y₂).2
  have hx_eq : (e x₁).1 = (e x₂).1 := by
    have hm : 0 < Fintype.card M := lt_of_le_of_lt (Nat.zero_le _) hy₁
    have h1 : ((e x₁).1 * Fintype.card M + (e y₁).1) / Fintype.card M = (e x₁).1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hy₁, add_zero]
    have h2 : ((e x₂).1 * Fintype.card M + (e y₂).1) / Fintype.card M = (e x₂).1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hy₂, add_zero]
    rw [← h1, hnat, h2]
  have hy_eq : (e y₁).1 = (e y₂).1 := by
    rw [hx_eq] at hnat
    omega
  exact ⟨e.injective (Fin.ext hx_eq), e.injective (Fin.ext hy_eq)⟩

variable [DecidableEq M]

/-- **Example 3 weight assignment** (`main.tex:416-425`): given a strict partial order `ord`
with unique top element `t`, unique bottom element `b` (`t ≠ b`), and an enumeration
`e : M ≃ Fin m`, assign disjoint positive integer pools `tiny < small < medium < large`:
* `large` (`[4P, 5P)`): edges `(t, x)` and `(x, b)` for `x ∈ M \ {t, b}`;
* `medium` (`[2P, 3P)`): edges `(x, y)` for `x, y ∈ M \ {t, b}` with `y < x`;
* `small` (`P`): the edge `(b, t)`;
* `tiny` (`[1, P)`): one orientation of each incomparable pair `x || y` in `M \ {t, b}`;
with negated weights on all reversed edges (where `P = m^2 + 1`). -/
noncomputable def example3Weight (ord : StrictPartialOrder M) (t b : M)
    (e : M ≃ Fin (Fintype.card M)) (x y : M) : ℤ :=
  let := Classical.decRel ord.lt
  let P : ℤ := ((Fintype.card M) ^ 2 + 1 : ℕ)
  if x = y then 0
  else if x = b ∧ y = t then P
  else if x = t ∧ y = b then -P
  else if x = t then 4 * P + pairCode e t y
  else if y = t then -(4 * P + pairCode e t x)
  else if y = b then 4 * P + pairCode e x b
  else if x = b then -(4 * P + pairCode e y b)
  else if ord.lt y x then 2 * P + pairCode e x y
  else if ord.lt x y then -(2 * P + pairCode e y x)
  else if (e x).1 < (e y).1 then 1 + pairCode e x y
  else -(1 + pairCode e y x)

/-- Antisymmetry of `example3Weight`. -/
theorem example3Weight_antisymm (ord : StrictPartialOrder M) {t b : M} (htb : t ≠ b)
    (e : M ≃ Fin (Fintype.card M)) (x y : M) :
    example3Weight ord t b e y x = -example3Weight ord t b e x y := by
  classical
  unfold example3Weight
  by_cases hxy : x = y
  · subst hxy; simp
  have hyx : y ≠ x := Ne.symm hxy
  simp only [hxy, hyx, ↓reduceIte]
  by_cases hxb : x = b
  · subst hxb
    by_cases hyt : y = t
    · subst hyt
      simp [htb, htb.symm]
    · simp [hyt, htb.symm, hyx]
  by_cases hxt : x = t
  · subst hxt
    by_cases hyb : y = b
    · subst hyb
      simp [htb, htb.symm]
    · simp [hyb, htb, hyx]
  by_cases hyt : y = t
  · subst hyt
    simp [hxb, hxt, htb]
  by_cases hyb : y = b
  · subst hyb
    simp [hxb, hxt, hyt]
  simp only [hxb, hxt, hyt, hyb, and_false, ↓reduceIte]
  by_cases hlt₁ : ord.lt y x
  · have hlt₂ : ¬ ord.lt x y := ord.asymm hlt₁
    simp [hlt₁, hlt₂]
  · by_cases hlt₂ : ord.lt x y
    · simp [hlt₁, hlt₂]
    · have hne_e : (e x).1 ≠ (e y).1 := fun h => hxy (e.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne_e with h1 | h2
      · have hnot : ¬ (e y).1 < (e x).1 := not_lt.mpr h1.le
        simp [hlt₁, hlt₂, h1, hnot]
      · have hnot : ¬ (e x).1 < (e y).1 := not_lt.mpr h2.le
        simp [hlt₁, hlt₂, h2, hnot]

private theorem example3Weight_pos_pool (ord : StrictPartialOrder M) {t b : M}
    (e : M ≃ Fin (Fintype.card M)) {x y : M} (hxy : x ≠ y)
    (hp : 0 < example3Weight ord t b e x y) :
    let P : ℤ := ((Fintype.card M) ^ 2 + 1 : ℕ)
    (example3Weight ord t b e x y = 4 * P + pairCode e x y ∧
      4 * P ≤ example3Weight ord t b e x y ∧ example3Weight ord t b e x y < 5 * P) ∨
    (example3Weight ord t b e x y = 2 * P + pairCode e x y ∧
      2 * P ≤ example3Weight ord t b e x y ∧ example3Weight ord t b e x y < 3 * P) ∨
    (example3Weight ord t b e x y = P ∧ x = b ∧ y = t) ∨
    (example3Weight ord t b e x y = 1 + pairCode e x y ∧
      1 ≤ example3Weight ord t b e x y ∧ example3Weight ord t b e x y < P) := by
  classical
  dsimp only
  let P : ℤ := ((Fintype.card M) ^ 2 + 1 : ℕ)
  have hcb : ∀ u v : M, 0 ≤ pairCode e u v ∧ pairCode e u v < P - 1 := fun u v => by
    have hb := pairCode_bounds e u v
    refine ⟨hb.1, ?_⟩
    dsimp only [P]
    omega
  have hbc := hcb x y
  have hbc_yx := hcb y x
  have hbc_tx := hcb t x
  have hbc_yb := hcb y b
  unfold example3Weight at hp ⊢
  simp only [hxy, ↓reduceIte] at hp ⊢
  split_ifs at hp ⊢ with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1.1, h1.2⟩))
  · omega
  · subst h3
    exact Or.inl ⟨rfl, by omega, by omega⟩
  · omega
  · subst h5
    exact Or.inl ⟨rfl, by omega, by omega⟩
  · omega
  · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
  · omega
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))
  · omega

/-- All directed off-diagonal edge weights in `example3Weight` are distinct (`main.tex:417`). -/
theorem example3Weight_distinct (ord : StrictPartialOrder M) {t b : M} (htb : t ≠ b)
    (e : M ≃ Fin (Fintype.card M)) :
    (WeightedDigraph.ofComplete (example3Weight ord t b e)).HasDistinctWeights := by
  classical
  let P : ℤ := ((Fintype.card M) ^ 2 + 1 : ℕ)
  have hP_pos : 1 ≤ P := by dsimp only [P]; omega
  -- Helper: classify positive weights into disjoint intervals with unique `(x, y)` recovery.
  have hpos_inj : ∀ ⦃x₁ y₁ x₂ y₂ : M⦄, x₁ ≠ y₁ → x₂ ≠ y₂ →
      0 < example3Weight ord t b e x₁ y₁ →
      example3Weight ord t b e x₁ y₁ = example3Weight ord t b e x₂ y₂ →
      x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ hne₁ hne₂ hpos heq
    have hp1 := example3Weight_pos_pool ord e hne₁ hpos
    have hp2 := example3Weight_pos_pool ord e hne₂ (heq ▸ hpos)
    dsimp only at hp1 hp2
    change (example3Weight ord t b e x₁ y₁ = 4 * P + pairCode e x₁ y₁ ∧ _) ∨ _ at hp1
    change (example3Weight ord t b e x₂ y₂ = 4 * P + pairCode e x₂ y₂ ∧ _) ∨ _ at hp2
    rw [heq] at hp1
    clear hpos heq
    generalize example3Weight ord t b e x₂ y₂ = w at hp1 hp2
    rcases hp1 with ⟨h1, l1, u1⟩ | ⟨h1, l1, u1⟩ | ⟨h1, xb1, yt1⟩ | ⟨h1, l1, u1⟩ <;>
      rcases hp2 with ⟨h2, l2, u2⟩ | ⟨h2, l2, u2⟩ | ⟨h2, xb2, yt2⟩ | ⟨h2, l2, u2⟩
    · exact pairCode_injective e (by omega)
    · omega
    · omega
    · omega
    · omega
    · exact pairCode_injective e (by omega)
    · omega
    · omega
    · omega
    · omega
    · exact ⟨xb1.trans xb2.symm, yt1.trans yt2.symm⟩
    · omega
    · omega
    · omega
    · omega
    · exact pairCode_injective e (by omega)
  -- No off-diagonal edge has weight 0.
  have hne_zero : ∀ ⦃x y : M⦄, x ≠ y → example3Weight ord t b e x y ≠ 0 := by
    intro x y hxy
    have hcb : ∀ u v : M, 0 ≤ pairCode e u v := fun u v => (pairCode_bounds e u v).1
    have h1 := hcb t y; have h2 := hcb t x; have h3 := hcb x b; have h4 := hcb y b
    have h5 := hcb x y; have h6 := hcb y x
    unfold example3Weight
    simp only [hxy, ↓reduceIte]
    split_ifs <;> omega
  rw [WeightedDigraph.hasDistinctWeights_iff]
  intro u₁ v₁ u₂ v₂ h₁ h₂ _ heq
  rw [WeightedDigraph.ofComplete_weight_ne _ h₁, WeightedDigraph.ofComplete_weight_ne _ h₂,
    WithBot.coe_inj] at heq
  rcases lt_or_gt_of_ne (hne_zero h₁) with hneg | hpos
  · have hpos₁ : 0 < example3Weight ord t b e v₁ u₁ := by
      rw [example3Weight_antisymm ord htb e u₁ v₁]; omega
    have heq' : example3Weight ord t b e v₁ u₁ = example3Weight ord t b e v₂ u₂ := by
      rw [example3Weight_antisymm ord htb e u₁ v₁, example3Weight_antisymm ord htb e u₂ v₂, heq]
    rcases hpos_inj h₁.symm h₂.symm hpos₁ heq' with ⟨hv, hu⟩
    exact ⟨hu, hv⟩
  · exact hpos_inj h₁ h₂ hpos heq

/-- **Example 3 correctness (`|M| ≥ 3`)** (`main.tex:416-430`): when `ord` has unique top `t`,
unique bottom `b` (`t ≠ b`), and at least one intermediate element `z ∉ {t, b}`, the Schulze
order of `ofComplete (example3Weight ord t b e)` equals `ord`. -/
theorem example3_schulzeOrder_eq (ord : StrictPartialOrder M) {t b : M}
    (ht : ord.IsTop t) (hb : ord.IsBottom b) (htb : t ≠ b)
    (hmid : ∃ z : M, z ≠ t ∧ z ≠ b) (e : M ≃ Fin (Fintype.card M)) :
    schulzeOrder (WeightedDigraph.ofComplete (example3Weight ord t b e)) = ord := by
  classical
  let P : ℤ := ((Fintype.card M) ^ 2 + 1 : ℕ)
  have hP_pos : 1 ≤ P := by dsimp only [P]; omega
  let w := example3Weight ord t b e
  let G := WeightedDigraph.ofComplete w
  have hcb : ∀ u v : M, 0 ≤ pairCode e u v ∧ pairCode e u v < P - 1 := fun u v => by
    have h := pairCode_bounds e u v
    refine ⟨h.1, ?_⟩
    dsimp only [P]
    omega
  -- Basic edge weight bounds for each pool.
  have hw_tx : ∀ x : M, x ≠ t → x ≠ b → 4 * P ≤ w t x := by
    intro x hxt hxb
    have := (hcb t x).1
    simp only [w, example3Weight, hxt.symm, htb, hxb, ↓reduceIte, false_and, and_false]
    omega
  have hw_xb : ∀ x : M, x ≠ t → x ≠ b → 4 * P ≤ w x b := by
    intro x hxt hxb
    have := (hcb x b).1
    simp only [w, example3Weight, hxb, hxt, htb.symm, ↓reduceIte, and_false, and_true]
    omega
  have hw_bt : w b t = P := by
    dsimp only [w, P, example3Weight]
    simp [htb.symm]
  have hw_in_t : ∀ u : M, u ≠ t → w u t ≤ P := by
    intro u hut
    by_cases hub : u = b
    · subst hub; rw [hw_bt]
    · have := (hcb t u).1
      simp only [w, example3Weight, hut, hub, ↓reduceIte, false_and]
      omega
  have hw_out_b : ∀ v : M, v ≠ b → w b v ≤ P := by
    intro v hvb
    by_cases hvt : v = t
    · subst hvt; rw [hw_bt]
    · have := (hcb v b).1
      simp only [w, example3Weight, hvb, hvb.symm, hvt, htb.symm, ↓reduceIte, and_false]
      omega
  have hw_med : ∀ x y : M, x ≠ t → x ≠ b → y ≠ t → y ≠ b → ord.lt y x → 2 * P ≤ w x y := by
    intro x y hxt hxb hyt hyb hlt
    have hxy : x ≠ y := (ord.ne_of_lt hlt).symm
    have := (hcb x y).1
    simp only [w, example3Weight, hxy, hxt, hxb, hyt, hyb, hlt, ↓reduceIte, and_false]
    omega
  have hw_gt_P_mid : ∀ u v : M, u ≠ t → u ≠ b → P < w u v →
      v = b ∨ (v ≠ t ∧ v ≠ b ∧ ord.lt v u) := by
    intro u v hut hub hgt
    by_cases huv : u = v
    · subst huv
      have : w u u = 0 := by simp [w, example3Weight]
      omega
    by_cases hvb : v = b
    · exact Or.inl hvb
    by_cases hvt : v = t
    · subst hvt
      have := hw_in_t u hut
      omega
    refine Or.inr ⟨hvt, hvb, ?_⟩
    have hbc := hcb u v
    have hbc' := hcb v u
    simp only [w, example3Weight, huv, hut, hub, hvt, hvb, ↓reduceIte, and_false] at hgt
    split_ifs at hgt with hlt1 hlt2 hlt3
    · exact hlt1
    · omega
    · omega
    · omega
  -- Beatpath bounds from `t` and into `b`, and incoming to `t` / outgoing from `b`.
  have hB_in_t : ∀ x : M, x ≠ t → beatpath G x t ≤ ↑(↑P : WithBot ℤ) := by
    intro x hxt
    rcases exists_isPath_bottleneck_eq_beatpath G x t with ⟨p, hp_path, hp_bot⟩
    rw [← hp_bot]
    have hlast : ∀ {a c : M} (q : DirWalk M a c), a ≠ c → q.IsPath →
        ∃ y : M, y ≠ c ∧ (y, c) ∈ q.edges := by
      intro a c q hac hq
      induction q with
      | nil => exact absurd rfl hac
      | @cons u v c' r ih =>
        by_cases hvc : v = c'
        · subst hvc
          exact ⟨u, hac, by rw [DirWalk.edges_cons]; exact List.mem_cons_self⟩
        · rcases ih hvc ((DirWalk.isPath_cons_iff r).mp hq).2 with ⟨y, hyc, hy⟩
          exact ⟨y, hyc, by rw [DirWalk.edges_cons]; exact List.mem_cons_of_mem _ hy⟩
    rcases hlast p hxt hp_path with ⟨y, hyt, hy_edge⟩
    calc p.bottleneck G
        ≤ (G.weight y t : WithTop (WithBot ℤ)) := p.bottleneck_le_of_mem_edges G hy_edge
      _ = ↑(↑(w y t) : WithBot ℤ) := by simp [G, hyt]
      _ ≤ ↑(↑P : WithBot ℤ) := WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (hw_in_t y hyt))
  have hB_out_b : ∀ y : M, y ≠ b → beatpath G b y ≤ ↑(↑P : WithBot ℤ) := by
    intro y hyb
    rcases exists_isPath_bottleneck_eq_beatpath G b y with ⟨p, hp_path, hp_bot⟩
    rw [← hp_bot]
    cases p with
    | nil => exact absurd rfl hyb.symm
    | @cons _ v _ q =>
      have hbv : b ≠ v := hp_path.edge_ne (by rw [DirWalk.edges_cons]; exact List.mem_cons_self)
      calc (DirWalk.cons (u := b) q).bottleneck G
          ≤ (G.weight b v : WithTop (WithBot ℤ)) := by
              rw [DirWalk.bottleneck_cons]; exact min_le_left _ _
        _ = ↑(↑(w b v) : WithBot ℤ) := by simp [G, hbv]
        _ ≤ ↑(↑P : WithBot ℤ) :=
            WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (hw_out_b v hbv.symm))
  have hB_tx : ∀ x : M, x ≠ t → x ≠ b →
      (↑(↑(4 * P) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G t x := by
    intro x hxt hxb
    calc (↑(↑(4 * P) : WithBot ℤ) : WithTop (WithBot ℤ))
        ≤ ↑(↑(w t x) : WithBot ℤ) :=
            WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (hw_tx x hxt hxb))
      _ = (G.weight t x : WithTop (WithBot ℤ)) := by simp [G, hxt.symm]
      _ ≤ beatpath G t x := weight_le_beatpath G t x
  have hB_xb : ∀ x : M, x ≠ t → x ≠ b →
      (↑(↑(4 * P) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G x b := by
    intro x hxt hxb
    calc (↑(↑(4 * P) : WithBot ℤ) : WithTop (WithBot ℤ))
        ≤ ↑(↑(w x b) : WithBot ℤ) :=
            WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (hw_xb x hxt hxb))
      _ = (G.weight x b : WithTop (WithBot ℤ)) := by simp [G, hxb]
      _ ≤ beatpath G x b := weight_le_beatpath G x b
  have hB_tb : (↑(↑(4 * P) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G t b := by
    rcases hmid with ⟨z, hzt, hzb⟩
    exact (le_min (hB_tx z hzt hzb) (hB_xb z hzt hzb)).trans (min_beatpath_le G t z b)
  -- For intermediate elements `x, y ∈ M \ {t, b}`: `P ≤ B(x, y)` via `x → b → t → y`.
  have hB_mid_ge_P : ∀ x y : M, x ≠ t → x ≠ b → y ≠ t → y ≠ b →
      (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G x y := by
    intro x y hxt hxb hyt hyb
    have h1 : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G x b :=
      (WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by omega))).trans (hB_xb x hxt hxb)
    have h2 : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G b t := by
      have : (G.weight b t : WithTop (WithBot ℤ)) = ↑(↑P : WithBot ℤ) := by
        simp [G, htb.symm, hw_bt]
      rw [← this]
      exact weight_le_beatpath G b t
    have h3 : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G t y :=
      (WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by omega))).trans (hB_tx y hyt hyb)
    have hbt_y : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G b y :=
      (le_min h2 h3).trans (min_beatpath_le G b t y)
    exact (le_min h1 hbt_y).trans (min_beatpath_le G x b y)
  -- Key characterization on intermediate elements: `P < B(x, y) ↔ ord.lt y x` (for `x ≠ y`).
  have hwalk_gt_P : ∀ {u v : M} (q : DirWalk M u v), q.IsPath →
      u ≠ t → u ≠ b → v ≠ t → v ≠ b →
      (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) < q.bottleneck G →
      u = v ∨ ord.lt v u := by
    intro u v q
    induction q with
    | nil => intros; exact Or.inl rfl
    | @cons a c d r ih =>
      intro hq hat hab hdt hdb hbot
      have hac : a ≠ c := hq.edge_ne (by rw [DirWalk.edges_cons]; exact List.mem_cons_self)
      rw [DirWalk.bottleneck_cons] at hbot
      have hwa : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) <
          (G.weight a c : WithTop (WithBot ℤ)) :=
        hbot.trans_le (min_le_left _ _)
      have hwa_int : P < w a c := by
        simp only [G, WeightedDigraph.ofComplete_weight_ne _ hac] at hwa
        exact WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp hwa)
      have hr_bot : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) < r.bottleneck G :=
        hbot.trans_le (min_le_right _ _)
      rcases hw_gt_P_mid a c hat hab hwa_int with hcb | ⟨hct, hcb', hca⟩
      · -- `c = b`: impossible because every outgoing edge from `b` has weight `≤ P`,
        -- while `d ≠ b` forces `r` to take an edge out of `b`.
        subst c
        exfalso
        cases r with
        | nil => exact hdb rfl
        | @cons _ v' _ r' =>
          have hbv' : b ≠ v' :=
            ((DirWalk.isPath_cons_iff _).mp hq).2.edge_ne
              (by rw [DirWalk.edges_cons]; exact List.mem_cons_self)
          rw [DirWalk.bottleneck_cons] at hr_bot
          have hw_bv' : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) <
              (G.weight b v' : WithTop (WithBot ℤ)) :=
            hr_bot.trans_le (min_le_left _ _)
          simp only [G, WeightedDigraph.ofComplete_weight_ne _ hbv'] at hw_bv'
          have hlt' : P < w b v' := WithBot.coe_lt_coe.mp (WithTop.coe_lt_coe.mp hw_bv')
          exact not_le_of_gt hlt' (hw_out_b v' hbv'.symm)
      · rcases ih ((DirWalk.isPath_cons_iff r).mp hq).2 hct hcb' hdt hdb hr_bot with rfl | hdc
        · exact Or.inr hca
        · exact Or.inr (ord.trans hdc hca)
  have hB_mid_gt_P_iff : ∀ x y : M, x ≠ y → x ≠ t → x ≠ b → y ≠ t → y ≠ b →
      ((↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) < beatpath G x y ↔ ord.lt y x) := by
    intro x y hxy hxt hxb hyt hyb
    constructor
    · intro hgt
      rcases exists_isPath_bottleneck_eq_beatpath G x y with ⟨p, hp_path, hp_bot⟩
      rw [← hp_bot] at hgt
      rcases hwalk_gt_P p hp_path hxt hxb hyt hyb hgt with heq | hlt
      · exact absurd heq hxy
      · exact hlt
    · intro hlt
      have h1 : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) <
          (G.weight x y : WithTop (WithBot ℤ)) := by
        simp only [G, WeightedDigraph.ofComplete_weight_ne _ hxy]
        exact WithTop.coe_lt_coe.mpr
          (WithBot.coe_lt_coe.mpr (by linarith [hw_med x y hxt hxb hyt hyb hlt]))
      exact h1.trans_le (weight_le_beatpath G x y)
  -- Assemble all pairs `(x, y)` to prove `schulzeOrder G = ord`.
  ext x y
  rw [schulzeOrder_lt_iff]
  by_cases hxy : x = y
  · subst hxy
    simp [ord.irrefl]
  by_cases hyt : y = t
  · subst y
    have hlt_ord : ord.lt x t := (StrictPartialOrder.isTop_iff _).mp ht x hxy
    have h1 : beatpath G x t ≤ ↑(↑P : WithBot ℤ) := hB_in_t x hxy
    have h2 : (↑(↑(4 * P) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G t x := by
      by_cases hxb : x = b
      · subst x; exact hB_tb
      · exact hB_tx x hxy hxb
    have hstrict : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) < ↑(↑(4 * P) : WithBot ℤ) :=
      WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr (by omega))
    exact iff_of_true (h1.trans_lt (hstrict.trans_le h2)) hlt_ord
  by_cases hxt : x = t
  · subst x
    have hnot_ord : ¬ ord.lt t y :=
      (StrictPartialOrder.isMaximal_iff _).mp (ht.isMaximal ord) y
    have h1 : beatpath G y t ≤ ↑(↑P : WithBot ℤ) := hB_in_t y (Ne.symm hxy)
    have h2 : (↑(↑(4 * P) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G t y := by
      by_cases hyb : y = b
      · subst y; exact hB_tb
      · exact hB_tx y (Ne.symm hxy) hyb
    have hstrict : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) < ↑(↑(4 * P) : WithBot ℤ) :=
      WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr (by omega))
    exact iff_of_false (not_lt.mpr (h1.trans (hstrict.le.trans h2))) hnot_ord
  by_cases hxb : x = b
  · subst x
    have hlt_ord : ord.lt b y := (StrictPartialOrder.isBottom_iff _).mp hb y (Ne.symm hxy)
    have h1 : beatpath G b y ≤ ↑(↑P : WithBot ℤ) := hB_out_b y (Ne.symm hxy)
    have h2 : (↑(↑(4 * P) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G y b :=
      hB_xb y hyt (Ne.symm hxy)
    have hstrict : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) < ↑(↑(4 * P) : WithBot ℤ) :=
      WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr (by omega))
    exact iff_of_true (h1.trans_lt (hstrict.trans_le h2)) hlt_ord
  by_cases hyb : y = b
  · subst y
    have hnot_ord : ¬ ord.lt x b :=
      (StrictPartialOrder.isMinimal_iff _).mp (hb.isMinimal ord) x
    have h1 : beatpath G b x ≤ ↑(↑P : WithBot ℤ) := hB_out_b x hxy
    have h2 : (↑(↑(4 * P) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G x b :=
      hB_xb x hxt hxy
    have hstrict : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) < ↑(↑(4 * P) : WithBot ℤ) :=
      WithTop.coe_lt_coe.mpr (WithBot.coe_lt_coe.mpr (by omega))
    exact iff_of_false (not_lt.mpr (h1.trans (hstrict.le.trans h2))) hnot_ord
  -- Both `x, y ∈ M \ {t, b}` with `x ≠ y`.
  have hxy_ge : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G x y :=
    hB_mid_ge_P x y hxt hxb hyt hyb
  have hyx_ge : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G y x :=
    hB_mid_ge_P y x hyt hyb hxt hxb
  constructor
  · intro hlt_B
    have hgt_yx : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) < beatpath G y x :=
      hxy_ge.trans_lt hlt_B
    exact (hB_mid_gt_P_iff y x (Ne.symm hxy) hyt hyb hxt hxb).mp hgt_yx
  · intro hlt_ord
    have hgt_yx : (↑(↑P : WithBot ℤ) : WithTop (WithBot ℤ)) < beatpath G y x :=
      (hB_mid_gt_P_iff y x (Ne.symm hxy) hyt hyb hxt hxb).mpr hlt_ord
    have hle_xy : beatpath G x y ≤ ↑(↑P : WithBot ℤ) := by
      by_contra hgt
      have hlt_rev := (hB_mid_gt_P_iff x y hxy hxt hxb hyt hyb).mp (not_le.mp hgt)
      exact ord.asymm hlt_ord hlt_rev
    exact hle_xy.trans_lt hgt_yx

/-- **Formalization note witness (`main.tex:416-425`)**: when `|M| = 2` (`M = Fin 2`, `b = 0`,
`t = 1`, `0 < 1`), there are no intermediate candidates `z ∉ {t, b}`, so literally applying
Example 3's rule of assigning a positive small weight to `(b, t)` and its negation to `(t, b)`
yields `1 < 0` in the Schulze order, reversing the given strict partial order. -/
theorem example3_card_two_reverses :
    let ord : StrictPartialOrder (Fin 2) :=
      { lt := fun x y => x.1 < y.1
        asymm := fun _ _ h => not_lt.mpr (le_of_lt h)
        trans := fun _ _ _ => lt_trans }
    let G := WeightedDigraph.ofComplete (example3Weight ord 1 0 (Equiv.refl (Fin 2)))
    ord.IsTop 1 ∧ ord.IsBottom 0 ∧ ord.lt 0 1 ∧ (schulzeOrder G).lt 1 0 := by
  let ord : StrictPartialOrder (Fin 2) :=
    { lt := fun x y => x.1 < y.1
      asymm := fun _ _ h => not_lt.mpr (le_of_lt h)
      trans := fun _ _ _ => lt_trans }
  let G := WeightedDigraph.ofComplete (example3Weight ord 1 0 (Equiv.refl (Fin 2)))
  have ht : ord.IsTop 1 := (StrictPartialOrder.isTop_iff _).mpr fun x hx => by
    fin_cases x <;> simp_all [ord]
  have hb : ord.IsBottom 0 := (StrictPartialOrder.isBottom_iff _).mpr fun x hx => by
    fin_cases x <;> simp_all [ord]
  refine ⟨ht, hb, by decide, ?_⟩
  rw [schulzeOrder_lt_iff]
  have hw01 : example3Weight ord 1 0 (Equiv.refl (Fin 2)) 0 1 = 5 := by
    simp [example3Weight]
  have hw10 : example3Weight ord 1 0 (Equiv.refl (Fin 2)) 1 0 = -5 := by
    simp [example3Weight]
  have hB01 : (↑(↑(5 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) ≤ beatpath G 0 1 := by
    have h1 : (G.weight 0 1 : WithTop (WithBot ℤ)) = ↑(↑(5 : ℤ) : WithBot ℤ) := by
      simp [G, hw01]
    rw [← h1]
    exact weight_le_beatpath G 0 1
  have hB10 : beatpath G 1 0 ≤ ↑(↑(-5 : ℤ) : WithBot ℤ) := by
    rcases exists_isPath_bottleneck_eq_beatpath G 1 0 with ⟨p, hp_path, hp_bot⟩
    rw [← hp_bot]
    cases p with
    | @cons _ v _ q =>
      have h1v : (1 : Fin 2) ≠ v :=
        hp_path.edge_ne (by rw [DirWalk.edges_cons]; exact List.mem_cons_self)
      have hv0 : v = 0 := by fin_cases v <;> simp_all
      subst hv0
      calc (DirWalk.cons (u := (1 : Fin 2)) q).bottleneck G
          ≤ (G.weight 1 0 : WithTop (WithBot ℤ)) := by
              rw [DirWalk.bottleneck_cons]; exact min_le_left _ _
        _ = ↑(↑(-5 : ℤ) : WithBot ℤ) := by simp [G, hw10]
  have hstrict : (↑(↑(-5 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) < ↑(↑(5 : ℤ) : WithBot ℤ) := by
    decide
  exact hB10.trans_lt (hstrict.trans_le hB01)

/-- **Theorem 4** (`main.tex:409-411`): for any finite candidate set `M` and strict partial
order `ord` on `M` with a unique maximal element `t` and a unique minimal element `b`, there
exist a finite voter set `Fin K` and total-order (hence strict partial order) preferences
`P : Profile (Fin K) M` whose weighted majority graph `G_{M,N,P}` has all distinct edge weights
and whose Schulze order equals `ord`. -/
theorem schulzeOrder_realizes_bounded_strictPartialOrder (ord : StrictPartialOrder M)
    (hmax : ∃! t : M, ord.IsMaximal t) (hmin : ∃! b : M, ord.IsMinimal b) :
    ∃ (K : ℕ) (P : Profile (Fin K) M),
      (WeightedDigraph.majorityGraph (profileToStrictOrder P)).HasDistinctWeights ∧
      schulzeOrder (WeightedDigraph.majorityGraph (profileToStrictOrder P)) = ord := by
  have htop_ex : ∃ t, ord.IsTop t :=
    (StrictPartialOrder.isTopHeavy_iff_exists_isTop _).mp
      ((StrictPartialOrder.isTopHeavy_iff_existsUnique_isMaximal _).mpr hmax)
  have hbot_ex : ∃ b, ord.IsBottom b :=
    (StrictPartialOrder.isBottomHeavy_iff_exists_isBottom _).mp
      ((StrictPartialOrder.isBottomHeavy_iff_existsUnique_isMinimal _).mpr hmin)
  rcases htop_ex with ⟨t, ht⟩
  rcases hbot_ex with ⟨b, hb⟩
  have hpos : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨t⟩
  by_cases h1 : Fintype.card M = 1
  · let P : Profile (Fin 0) M := fun v => Fin.elim0 v
    refine ⟨0, P, ?_, ?_⟩
    · rw [WeightedDigraph.hasDistinctWeights_iff]
      intro u₁ v₁ _ _ hne _ _
      have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact absurd (Subsingleton.elim u₁ v₁) hne
    · ext x y
      have hsub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp [ord.irrefl]
  by_cases h2 : Fintype.card M = 2
  · have htb : t ≠ b := by
      intro heq
      subst heq
      have hall : ∀ x : M, x = t := by
        intro x
        by_contra hxt
        exact ord.asymm ((StrictPartialOrder.isTop_iff _).mp ht x hxt)
          ((StrictPartialOrder.isBottom_iff _).mp hb x hxt)
      have hsub : Subsingleton M := ⟨fun x y => (hall x).trans (hall y).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    let r : Ranking M :=
      { Prefers := fun x y => x = t ∧ y = b
        irrefl := fun x h => htb (h.1.symm.trans h.2)
        trans := fun _ _ _ h₁ h₂ => absurd (h₁.2.symm.trans h₂.1) htb.symm
        total := fun x y hxy => by
          have hall : ∀ z : M, z = t ∨ z = b := by
            intro z
            by_contra hnot
            push Not at hnot
            have h3 : ({t, b, z} : Finset M).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [hnot.2.symm]
              · simp [htb, hnot.1.symm]
            have hle : ({t, b, z} : Finset M).card ≤ Fintype.card M := Finset.card_le_univ _
            omega
          rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hxy }
    let P : Profile (Fin 1) M := fun _ => r
    have hP_unit : WeightedDigraph.majorityGraph (profileToStrictOrder P) =
        WeightedDigraph.majorityGraph (profileToStrictOrder (fun _ : Unit => r)) := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [WeightedDigraph.majorityGraph_weight_ne _ hxy,
          WeightedDigraph.majorityGraph_weight_ne _ hxy]
        congr 1
        classical
        have hvc : ∀ a c : M,
            voteCount (profileToStrictOrder P) a c =
              voteCount (profileToStrictOrder (fun _ : Unit => r)) a c := by
          intro a c
          rw [voteCount_profileToStrictOrder, voteCount_profileToStrictOrder]
          refine Finset.card_bij (fun _ _ => ()) ?_ ?_ ?_
          · intro _ hv; by_cases hp : r.Prefers a c <;> simp [P, hp] at hv ⊢
          · intro v₁ _ v₂ _ _; exact Subsingleton.elim v₁ v₂
          · intro _ hu; refine ⟨0, ?_, rfl⟩; by_cases hp : r.Prefers a c <;> simp [P, hp] at hu ⊢
        rw [majorityWeight_eq_sub, majorityWeight_eq_sub, hvc x y, hvc y x]
    have hall2 : ∀ z : M, z = t ∨ z = b := by
      intro z
      by_contra hnot
      push Not at hnot
      have h3 : ({t, b, z} : Finset M).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hnot.2.symm]
        · simp [htb, hnot.1.symm]
      have hle : ({t, b, z} : Finset M).card ≤ Fintype.card M := Finset.card_le_univ _
      omega
    refine ⟨1, P, ?_, ?_⟩
    · rw [WeightedDigraph.hasDistinctWeights_iff]
      intro u₁ v₁ u₂ v₂ h₁ h₂ _ heq
      rw [hP_unit, WeightedDigraph.majorityGraph_weight_ne _ h₁,
        WeightedDigraph.majorityGraph_weight_ne _ h₂, WithBot.coe_inj] at heq
      have hmw_tb : majorityWeight (profileToStrictOrder (fun _ : Unit => r)) t b = 1 := by
        classical
        rw [majorityWeight_eq_sub, voteCount_profileToStrictOrder, voteCount_profileToStrictOrder]
        have h1' : r.Prefers t b := ⟨rfl, rfl⟩
        have h2' : ¬ r.Prefers b t := r.asymm h1'
        simp [h1', h2']
      have hmw_bt : majorityWeight (profileToStrictOrder (fun _ : Unit => r)) b t = -1 := by
        rw [majorityWeight_antisymm, hmw_tb]
      rcases hall2 u₁ with rfl | rfl <;> rcases hall2 v₁ with rfl | rfl <;>
        rcases hall2 u₂ with rfl | rfl <;> rcases hall2 v₂ with rfl | rfl <;>
        first
        | exact absurd rfl h₁
        | exact absurd rfl h₂
        | exact ⟨rfl, rfl⟩
        | (rw [hmw_tb, hmw_bt] at heq; omega)
    · rw [hP_unit, schulzeOrder_singleVoter_ranking r]
      ext x y
      simp only [StrictPartialOrder.ofRanking_lt, r]
      rcases hall2 x with hx | hx <;> rcases hall2 y with hy | hy <;> rw [hx, hy]
      · simp [ord.irrefl, htb]
      · simp [htb, (StrictPartialOrder.isMaximal_iff _).mp (ht.isMaximal ord) b]
      · simp [(StrictPartialOrder.isTop_iff _).mp ht b htb.symm]
      · simp [ord.irrefl, htb.symm]
  · -- Case `3 ≤ Fintype.card M`: use Example 3 + weight doubling.
    have htb : t ≠ b := by
      intro heq
      subst heq
      have hall : ∀ x : M, x = t := by
        intro x
        by_contra hxt
        exact ord.asymm ((StrictPartialOrder.isTop_iff _).mp ht x hxt)
          ((StrictPartialOrder.isBottom_iff _).mp hb x hxt)
      have hsub : Subsingleton M := ⟨fun x y => (hall x).trans (hall y).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    have hmid : ∃ z : M, z ≠ t ∧ z ≠ b := by
      by_contra hnot
      push Not at hnot
      have hsub : (Finset.univ : Finset M) ⊆ {t, b} := by
        intro z _
        by_cases hzt : z = t
        · simp [hzt]
        · simp [hnot z hzt]
      have hcard_le : Fintype.card M ≤ 2 := by
        calc Fintype.card M = (Finset.univ : Finset M).card := rfl
          _ ≤ ({t, b} : Finset M).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      omega
    let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
    let w := example3Weight ord t b e
    have hanti := example3Weight_antisymm ord htb e
    rcases exists_rankingProfile_schulzeOrder_eq w hanti with ⟨K, P, hP, hschulze⟩
    refine ⟨K, P, ?_, ?_⟩
    · rw [WeightedDigraph.hasDistinctWeights_iff]
      intro u₁ v₁ u₂ v₂ h₁ h₂ _ heq
      rw [WeightedDigraph.majorityGraph_weight_ne _ h₁,
        WeightedDigraph.majorityGraph_weight_ne _ h₂, WithBot.coe_inj, hP u₁ v₁, hP u₂ v₂] at heq
      have hw_eq : example3Weight ord t b e u₁ v₁ = example3Weight ord t b e u₂ v₂ := by
        dsimp only [w] at heq
        omega
      have hdist := (WeightedDigraph.hasDistinctWeights_iff).mp (example3Weight_distinct ord htb e)
      exact hdist h₁ h₂ (by simp [h₁]) (by simp [h₁, h₂, hw_eq])
    · rw [hschulze]
      exact example3_schulzeOrder_eq ord ht hb htb hmid e

end StructureTheorem

/-! ### Non-degenerate joint-hypothesis witnesses for headline theorems -/

section NonVacuityWitnesses

/-- Non-degenerate 4-candidate witness (`example2Graph`) simultaneously satisfying the hypotheses
of Lemma 2 (`schulzeOrder_isTopHeavy_of_distinct_weights`), Lemma 5 (`quickselectSchulze_correct`),
Theorem 2 (`quickselectSchulze_high_prob_steps`), and Theorem 3 (`allMaximalSchulze_correct`,
`allMaximalSchulze_expected_steps_O`). -/
theorem witness_example2_main_hypotheses :
    example2Graph.IsComplete ∧
    example2Graph.HasDistinctWeights ∧
    2 ≤ Fintype.card (Fin 4) ∧
    (schulzeOrder example2Graph).IsTopHeavy ∧
    maximalElements example2Graph = {0} := by
  have hcomp : example2Graph.IsComplete := WeightedDigraph.ofComplete_isComplete example2Weight
  have hdist : example2Graph.HasDistinctWeights := example2Graph_hasDistinctWeights
  refine ⟨hcomp, hdist, by simp, schulzeOrder_isTopHeavy_of_distinct_weights hcomp hdist, ?_⟩
  ext x
  rw [mem_maximalElements_iff, StrictPartialOrder.isMaximal_iff, Finset.mem_singleton]
  constructor
  · intro hmax
    by_contra hx0
    exact hmax 0 ((example2_schulzeOrder.1 x 0).mpr (by fin_cases x <;> simp_all))
  · rintro rfl
    exact (StrictPartialOrder.isMaximal_iff _).mp
      (example2_schulzeOrder.2.isMaximal (schulzeOrder example2Graph))

/-- Non-degenerate 4-element diamond partial order `{0 < 1, 0 < 2, 1 < 3, 2 < 3}` (neither a
total order nor a weak order, with `1 || 2`) witnessing the hypotheses of Theorem 4
(`schulzeOrder_realizes_bounded_strictPartialOrder`). -/
theorem witness_diamond_theorem4 :
    ∃ (ord : StrictPartialOrder (Fin 4)),
      (∃! t, ord.IsMaximal t) ∧
      (∃! b, ord.IsMinimal b) ∧
      ord.incomp 1 2 ∧
      ∃ (K : ℕ) (P : Profile (Fin K) (Fin 4)),
        (WeightedDigraph.majorityGraph (profileToStrictOrder P)).HasDistinctWeights ∧
        schulzeOrder (WeightedDigraph.majorityGraph (profileToStrictOrder P)) = ord := by
  let ord : StrictPartialOrder (Fin 4) :=
    { lt := fun x y => (x = 0 ∧ y ≠ 0) ∨ (x ≠ 3 ∧ y = 3)
      asymm := fun x y h₁ h₂ => by fin_cases x <;> fin_cases y <;> simp_all
      trans := fun x y z h₁ h₂ => by fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all }
  have hmax : ∃! t : Fin 4, ord.IsMaximal t := by
    refine ⟨3, (StrictPartialOrder.isMaximal_iff _).mpr fun y => by
      fin_cases y <;> simp [ord], fun m hm => ?_⟩
    have hm' := (StrictPartialOrder.isMaximal_iff _).mp hm
    fin_cases m
    · exact absurd (Or.inl ⟨rfl, by decide⟩) (hm' 3)
    · exact absurd (Or.inr ⟨by decide, rfl⟩) (hm' 3)
    · exact absurd (Or.inr ⟨by decide, rfl⟩) (hm' 3)
    · rfl
  have hmin : ∃! b : Fin 4, ord.IsMinimal b := by
    refine ⟨0, (StrictPartialOrder.isMinimal_iff _).mpr fun y => by
      fin_cases y <;> simp [ord], fun m hm => ?_⟩
    have hm' := (StrictPartialOrder.isMinimal_iff _).mp hm
    fin_cases m
    · rfl
    · exact absurd (Or.inl ⟨rfl, by decide⟩) (hm' 0)
    · exact absurd (Or.inl ⟨rfl, by decide⟩) (hm' 0)
    · exact absurd (Or.inl ⟨rfl, by decide⟩) (hm' 0)
  have hinc : ord.incomp 1 2 := (StrictPartialOrder.incomp_iff _).mpr ⟨by simp [ord], by simp [ord]⟩
  exact ⟨ord, hmax, hmin, hinc, schulzeOrder_realizes_bounded_strictPartialOrder ord hmax hmin⟩

end NonVacuityWitnesses

end Papers.arxiv_2411_18790
