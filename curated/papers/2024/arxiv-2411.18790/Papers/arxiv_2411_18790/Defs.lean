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

public import CslibFrontier.GameTheory.SocialChoice.Ranking
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Order.Extension.Linear
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Fast Schulze Voting Using Quickselect

This module formalizes Section 2 (`sec:definitions`) of Arora, Eppstein, and Le Huynh,
*Fast Schulze Voting Using Quickselect* (`arXiv:2411.18790`): strict partial orders, top-heavy
partial orders, linear extensions, weighted directed graphs, weighted majority graphs
$G_{M,N,P}$, directed walks and simple paths, and maxmin-weight beatpath strengths $B(x, y)$.

## Main definitions

* `StrictPartialOrder`: strict partial order on a carrier type (`main.tex:58-65`), with
  incomparability, maximality, top-heaviness, and linear extensions.
* `WeightedDigraph`: directed graph with edge weights in `WithBot W` (`⊥` representing absent
  edges), reversal, induced subgraphs, and `majorityGraph` ($G_{M,N,P}$, `main.tex:89-91`).
* `DirWalk`, `DirWalk.bottleneck`, and `beatpath`: directed walks, simple paths, and exact
  maxmin-weight beatpath strength $B(x, y) \in \mathrm{WithTop}\,(\mathrm{WithBot}\,W)$
  (`main.tex:95-99`).

## Main results

* `StrictPartialOrder.exists_linearExtension`: every finite strict partial order admits a
  linear extension (and a decreasing enumeration).
* `StrictPartialOrder.isTopHeavy_iff_existsUnique_isMaximal`: on a finite carrier,
  top-heaviness is equivalent to having a unique maximal element.
* `bottleneck_le_beatpath`, `exists_isPath_bottleneck_eq_beatpath`: `beatpath G u v` is the
  exact maximum bottleneck weight over all directed walks (attained by a simple path), with
  `beatpath G u u = ⊤` and `beatpath G u v = ⊥` when no path exists.
* `min_beatpath_le`, `beatpath_reverse`: max-min triangle inequality and edge-reversal duality.
-/

public section

namespace Papers.arxiv_2411_18790

open Cslib.GameTheory.SocialChoice

/-! ### Strict partial orders, top-heaviness, and linear extensions -/

/-- A strict partial order on `α`: an asymmetric and transitive binary relation
(`main.tex:58-65`). -/
@[ext]
structure StrictPartialOrder (α : Type*) where
  /-- The strict order relation `x < y`. -/
  lt : α → α → Prop
  /-- Asymmetry: at most one of `lt x y` and `lt y x` holds. -/
  asymm : ∀ ⦃x y : α⦄, lt x y → ¬ lt y x
  /-- Transitivity: `lt x y` and `lt y z` imply `lt x z`. -/
  trans : ∀ ⦃x y z : α⦄, lt x y → lt y z → lt x z

namespace StrictPartialOrder

variable {α : Type*} (ord : StrictPartialOrder α)

/-- Irreflexivity follows from asymmetry (`main.tex:61`). -/
theorem irrefl (x : α) : ¬ ord.lt x x :=
  fun h => ord.asymm h h

/-- Comparable elements under a strict partial order are distinct. -/
theorem ne_of_lt {x y : α} (h : ord.lt x y) : x ≠ y := by
  rintro rfl
  exact ord.irrefl x h

/-- Mathlib `IsStrictOrder` instance induced by `ord.lt`. -/
theorem isStrictOrder : IsStrictOrder α ord.lt where
  irrefl := ord.irrefl
  trans := fun _ _ _ h₁ h₂ => ord.trans h₁ h₂

/-- Two elements `x` and `y` are incomparable (`x || y`) when neither `x < y` nor `y < x` holds
(`main.tex:64`). -/
def incomp (x y : α) : Prop :=
  ¬ ord.lt x y ∧ ¬ ord.lt y x

theorem incomp_iff {x y : α} : ord.incomp x y ↔ ¬ ord.lt x y ∧ ¬ ord.lt y x := by
  rfl

@[simp]
theorem incomp_refl (x : α) : ord.incomp x x :=
  ⟨ord.irrefl x, ord.irrefl x⟩

theorem incomp_symm {x y : α} (h : ord.incomp x y) : ord.incomp y x :=
  ⟨h.2, h.1⟩

/-- Every pair satisfies exactly one of `x < y`, `x || y`, or `y < x`. -/
theorem lt_or_incomp_or_gt (x y : α) : ord.lt x y ∨ ord.incomp x y ∨ ord.lt y x := by
  by_cases hxy : ord.lt x y
  · exact Or.inl hxy
  · by_cases hyx : ord.lt y x
    · exact Or.inr (Or.inr hyx)
    · exact Or.inr (Or.inl ⟨hxy, hyx⟩)

/-- An element `x` is maximal when no element is strictly greater than `x`. -/
def IsMaximal (x : α) : Prop :=
  ∀ y, ¬ ord.lt x y

theorem isMaximal_iff {x : α} : ord.IsMaximal x ↔ ∀ y, ¬ ord.lt x y := by
  rfl

/-- An element `x` is minimal when no element is strictly smaller than `x`. -/
def IsMinimal (x : α) : Prop :=
  ∀ y, ¬ ord.lt y x

theorem isMinimal_iff {x : α} : ord.IsMinimal x ↔ ∀ y, ¬ ord.lt y x := by
  rfl

/-- An element `t` is the top element when every other element is strictly below `t`
(`main.tex:64`). -/
def IsTop (t : α) : Prop :=
  ∀ x, x ≠ t → ord.lt x t

theorem isTop_iff {t : α} : ord.IsTop t ↔ ∀ x, x ≠ t → ord.lt x t := by
  rfl

/-- An element `b` is the bottom element when `b` is strictly below every other element. -/
def IsBottom (b : α) : Prop :=
  ∀ x, x ≠ b → ord.lt b x

theorem isBottom_iff {b : α} : ord.IsBottom b ↔ ∀ x, x ≠ b → ord.lt b x := by
  rfl

/-- A top element is unique. -/
theorem IsTop.unique {t₁ t₂ : α} (h₁ : ord.IsTop t₁) (h₂ : ord.IsTop t₂) : t₁ = t₂ := by
  by_contra hne
  exact ord.asymm (h₁ t₂ (Ne.symm hne)) (h₂ t₁ hne)

/-- A bottom element is unique. -/
theorem IsBottom.unique {b₁ b₂ : α} (h₁ : ord.IsBottom b₁) (h₂ : ord.IsBottom b₂) : b₁ = b₂ := by
  by_contra hne
  exact ord.asymm (h₁ b₂ (Ne.symm hne)) (h₂ b₁ hne)

/-- A top element is maximal. -/
theorem IsTop.isMaximal {t : α} (ht : ord.IsTop t) : ord.IsMaximal t := by
  intro y hy
  exact ord.asymm (ht y (ord.ne_of_lt hy).symm) hy

/-- A bottom element is minimal. -/
theorem IsBottom.isMinimal {b : α} (hb : ord.IsBottom b) : ord.IsMinimal b := by
  intro y hy
  exact ord.asymm (hb y (ord.ne_of_lt hy)) hy

/-- A strict partial order is top-heavy if it has a unique top element (`main.tex:64`). -/
def IsTopHeavy : Prop :=
  ∃! t, ord.IsTop t

/-- A strict partial order is bottom-heavy if it has a unique bottom element. -/
def IsBottomHeavy : Prop :=
  ∃! b, ord.IsBottom b

theorem isTopHeavy_iff_exists_isTop : ord.IsTopHeavy ↔ ∃ t, ord.IsTop t :=
  ⟨fun ⟨t, ht, _⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨t, ht, fun _ ht' => ht'.unique ord ht⟩⟩

theorem isBottomHeavy_iff_exists_isBottom : ord.IsBottomHeavy ↔ ∃ b, ord.IsBottom b :=
  ⟨fun ⟨b, hb, _⟩ => ⟨b, hb⟩, fun ⟨b, hb⟩ => ⟨b, hb, fun _ hb' => hb'.unique ord hb⟩⟩

/-- The reversed strict partial order obtained by flipping `<`. -/
def reverse : StrictPartialOrder α where
  lt x y := ord.lt y x
  asymm _ _ h := ord.asymm h
  trans _ _ _ h₁ h₂ := ord.trans h₂ h₁

@[simp]
theorem reverse_lt {x y : α} : ord.reverse.lt x y ↔ ord.lt y x := by
  rfl

@[simp]
theorem reverse_reverse : ord.reverse.reverse = ord := by
  ext x y
  rfl

theorem reverse_isMaximal_iff {x : α} : ord.reverse.IsMaximal x ↔ ord.IsMinimal x := by
  rfl

theorem reverse_isTop_iff {x : α} : ord.reverse.IsTop x ↔ ord.IsBottom x := by
  rfl

theorem reverse_isTopHeavy_iff : ord.reverse.IsTopHeavy ↔ ord.IsBottomHeavy := by
  rfl

/-- Restricting a strict partial order to a subset. -/
def restrict (S : Set α) : StrictPartialOrder S where
  lt x y := ord.lt x.1 y.1
  asymm _ _ h := ord.asymm h
  trans _ _ _ h₁ h₂ := ord.trans h₁ h₂

@[simp]
theorem restrict_lt {S : Set α} {x y : S} : (ord.restrict S).lt x y ↔ ord.lt x.1 y.1 := by
  rfl

/-- Every element in a finite nonempty subset lies weakly below a maximal element of that
subset. -/
theorem exists_maximal_in_finset {S : Finset α} {x : α} (hx : x ∈ S) :
    ∃ m ∈ S, (x = m ∨ ord.lt x m) ∧ ∀ y ∈ S, ¬ ord.lt m y := by
  classical
  have haux : ∀ n : ℕ, ∀ T : Finset α, T.card = n → ∀ a ∈ T,
      ∃ m ∈ T, (a = m ∨ ord.lt a m) ∧ ∀ y ∈ T, ¬ ord.lt m y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hcard a ha
      by_cases hmax : ∀ y ∈ T, ¬ ord.lt a y
      · exact ⟨a, ha, Or.inl rfl, hmax⟩
      · push Not at hmax
        rcases hmax with ⟨b, hb, hab⟩
        let T' := T.filter (fun z => ord.lt a z)
        have hT'_sub : T' ⊆ T := Finset.filter_subset _ T
        have ha_not : a ∉ T' := by
          simp [T', ord.irrefl a]
        have hT'_lt : T'.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card ⟨hT'_sub, fun hsub => ha_not (hsub ha)⟩
        have hb' : b ∈ T' := Finset.mem_filter.mpr ⟨hb, hab⟩
        rcases ih T'.card hT'_lt T' rfl b hb' with ⟨m, hm', hbm, hmmax⟩
        have hmT : m ∈ T := hT'_sub hm'
        have ham : ord.lt a m := by
          rcases hbm with rfl | hlt
          · exact hab
          · exact ord.trans hab hlt
        refine ⟨m, hmT, Or.inr ham, fun y hy hmy => ?_⟩
        exact hmmax y (Finset.mem_filter.mpr ⟨hy, ord.trans ham hmy⟩) hmy
  exact haux S.card S rfl x hx

/-- Every element of a finite type lies weakly below a maximal element. -/
theorem exists_isMaximal_ge [Finite α] (x : α) :
    ∃ m : α, ord.IsMaximal m ∧ (x = m ∨ ord.lt x m) := by
  let _ := Fintype.ofFinite α
  rcases ord.exists_maximal_in_finset (Finset.mem_univ x) with ⟨m, _, hxm, hmax⟩
  exact ⟨m, fun y => hmax y (Finset.mem_univ y), hxm⟩

/-- Every element of a finite type lies weakly above a minimal element. -/
theorem exists_isMinimal_le [Finite α] (x : α) :
    ∃ m : α, ord.IsMinimal m ∧ (x = m ∨ ord.lt m x) := by
  rcases ord.reverse.exists_isMaximal_ge x with ⟨m, hmax, hxm⟩
  exact ⟨m, hmax, hxm⟩

/-- On a finite type, `t` is the top element iff `t` is the unique maximal element. -/
theorem isTop_iff_unique_isMaximal [Finite α] (t : α) :
    ord.IsTop t ↔ ord.IsMaximal t ∧ ∀ m, ord.IsMaximal m → m = t := by
  constructor
  · intro ht
    refine ⟨ht.isMaximal ord, fun m hm => ?_⟩
    by_contra hmt
    exact hm t (ht m hmt)
  · rintro ⟨_, huniq⟩ x hxt
    rcases ord.exists_isMaximal_ge x with ⟨m, hm, rfl | hxm⟩
    · exact absurd (huniq x hm) hxt
    · rwa [huniq m hm] at hxm

/-- On a finite type, top-heaviness is equivalent to having a unique maximal element. -/
theorem isTopHeavy_iff_existsUnique_isMaximal [Finite α] :
    ord.IsTopHeavy ↔ ∃! t, ord.IsMaximal t := by
  rw [isTopHeavy_iff_exists_isTop]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, (ord.isTop_iff_unique_isMaximal t).mp ht⟩
  · rintro ⟨t, hmax, huniq⟩
    exact ⟨t, (ord.isTop_iff_unique_isMaximal t).mpr ⟨hmax, huniq⟩⟩

/-- On a finite type, bottom-heaviness is equivalent to having a unique minimal element. -/
theorem isBottomHeavy_iff_existsUnique_isMinimal [Finite α] :
    ord.IsBottomHeavy ↔ ∃! b, ord.IsMinimal b :=
  ord.reverse.isTopHeavy_iff_existsUnique_isMaximal

/-- A linear extension of `ord` on an `n`-element type: a bijection `e : Fin n ≃ α` such that
`e i < e j` implies `i < j` (`main.tex:67`). -/
def IsLinearExtension {n : ℕ} (e : Fin n ≃ α) : Prop :=
  ∀ i j : Fin n, ord.lt (e i) (e j) → i < j

/-- Every finite strict partial order admits a linear extension (`main.tex:67`), constructed via
Mathlib's Szpilrajn extension `extend_partialOrder`. -/
theorem exists_linearExtension [Fintype α] :
    ∃ e : Fin (Fintype.card α) ≃ α, ord.IsLinearExtension e := by
  classical
  let le : α → α → Prop := fun x y => x = y ∨ ord.lt x y
  have hpo : IsPartialOrder α le :=
    { refl := fun _ => Or.inl rfl
      trans := fun a b c hab hbc => by
        rcases hab with rfl | hab
        · exact hbc
        · rcases hbc with rfl | hbc
          · exact Or.inr hab
          · exact Or.inr (ord.trans hab hbc)
      antisymm := fun a b hab hba => by
        rcases hab with rfl | hab
        · rfl
        · rcases hba with rfl | hba
          · rfl
          · exact absurd hba (ord.asymm hab) }
  rcases @extend_partialOrder α le hpo with ⟨s, hslin, hle_s⟩
  let instLin : LinearOrder α :=
    { le := s
      le_refl := hslin.refl
      le_trans := hslin.trans
      le_antisymm := hslin.antisymm
      le_total := hslin.total
      toDecidableLE := Classical.decRel s }
  let eIso : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  refine ⟨eIso.toEquiv, fun i j hij => ?_⟩
  have hs_ij : s (eIso i) (eIso j) := hle_s _ _ (Or.inr hij)
  have hle_ij : i ≤ j := eIso.map_rel_iff.mp hs_ij
  have hne : i ≠ j := by
    intro h
    subst h
    exact ord.irrefl _ hij
  exact lt_of_le_of_ne hle_ij hne

/-- Decreasing linear extension of a finite subset `S`: an enumeration `e : Fin S.card ≃ S`
such that `e i < e j` implies `j < i` (larger elements appear at smaller indices, as used in
`lem:iter-size`, `main.tex:218`). -/
theorem exists_decreasing_linearExtension (S : Finset α) :
    ∃ e : Fin S.card ≃ S, ∀ i j : Fin S.card, ord.lt (e i).1 (e j).1 → j < i := by
  classical
  rcases (ord.restrict (S : Set α)).reverse.exists_linearExtension with ⟨e₀, he₀⟩
  have hcard : Fintype.card (S : Set α) = S.card := Fintype.card_coe S
  let e : Fin S.card ≃ S := (finCongr hcard.symm).trans e₀
  refine ⟨e, fun i j hij => ?_⟩
  have hlt := he₀ (finCongr hcard.symm j) (finCongr hcard.symm i) hij
  exact Fin.lt_def.mpr hlt

/-- Convert a strict total order `Cslib.GameTheory.SocialChoice.Ranking` to a
`StrictPartialOrder`, orienting `lt x y` as "`y` is preferred over `x`" (`r.Prefers y x`). -/
def ofRanking (r : Ranking α) : StrictPartialOrder α where
  lt x y := r.Prefers y x
  asymm _ _ h := r.asymm h
  trans _ _ _ h₁ h₂ := r.trans _ _ _ h₂ h₁

@[simp]
theorem ofRanking_lt {r : Ranking α} {x y : α} : (ofRanking r).lt x y ↔ r.Prefers y x := by
  rfl

theorem ofRanking_isTop_iff {r : Ranking α} {t : α} : (ofRanking r).IsTop t ↔ r.IsTop t := by
  rfl

/-- An empty strict partial order (no pair is comparable). -/
def empty (α : Type*) : StrictPartialOrder α where
  lt _ _ := False
  asymm _ _ h := False.elim h
  trans _ _ _ h := False.elim h

/-- A single-pair strict partial order in which only `b < a` (`a` preferred to `b`). -/
def singlePair {a b : α} (hab : a ≠ b) : StrictPartialOrder α where
  lt x y := x = b ∧ y = a
  asymm _ _ h₁ h₂ := hab (h₁.2.symm.trans h₂.1)
  trans _ _ _ h₁ h₂ := absurd (h₁.2.symm.trans h₂.1) hab

theorem singlePair_lt_iff {a b : α} (hab : a ≠ b) {x y : α} :
    (singlePair hab).lt x y ↔ x = b ∧ y = a := by
  rfl

end StrictPartialOrder

/-! ### Voter preference profiles and weighted majority graphs -/

/-- A voter preference profile assigning each voter `v : N` a strict partial order over
candidates `M`, where `(P v).lt y x` means voter `v` prefers `x` to `y` (`main.tex:89`). -/
abbrev StrictOrderProfile (N M : Type*) := N → StrictPartialOrder M

/-- Convert a total-order `Cslib.GameTheory.SocialChoice.Profile` into a `StrictOrderProfile`. -/
def profileToStrictOrder {N M : Type*} (P : Profile N M) : StrictOrderProfile N M :=
  fun v => StrictPartialOrder.ofRanking (P v)

@[simp]
theorem profileToStrictOrder_apply {N M : Type*} (P : Profile N M) (v : N) :
    profileToStrictOrder P v = StrictPartialOrder.ofRanking (P v) := by
  rfl

/-- `voteCount P x y` is the number of voters in `N` who prefer candidate `x` to candidate `y`
(`P(x, y)` in `main.tex:89-90`). -/
noncomputable def voteCount {N M : Type*} [Fintype N] (P : StrictOrderProfile N M) (x y : M) : ℕ :=
  let := Classical.decPred fun v : N => (P v).lt y x
  (Finset.univ.filter fun v : N => (P v).lt y x).card

/-- `majorityWeight P x y` is the pairwise margin `P(x, y) - P(y, x)` (`main.tex:90`). -/
noncomputable def majorityWeight {N M : Type*} [Fintype N] (P : StrictOrderProfile N M)
    (x y : M) : ℤ :=
  (voteCount P x y : ℤ) - (voteCount P y x : ℤ)

theorem majorityWeight_eq_sub {N M : Type*} [Fintype N] (P : StrictOrderProfile N M) (x y : M) :
    majorityWeight P x y = (voteCount P x y : ℤ) - (voteCount P y x : ℤ) := by
  rfl

theorem majorityWeight_self {N M : Type*} [Fintype N] (P : StrictOrderProfile N M) (x : M) :
    majorityWeight P x x = 0 := by
  simp [majorityWeight]

theorem majorityWeight_antisymm {N M : Type*} [Fintype N] (P : StrictOrderProfile N M)
    (x y : M) : majorityWeight P y x = -majorityWeight P x y := by
  simp [majorityWeight]

theorem voteCount_eq_card_filter {N M : Type*} [Fintype N] (P : StrictOrderProfile N M)
    (x y : M) [DecidablePred fun v : N => (P v).lt y x] :
    voteCount P x y = (Finset.univ.filter fun v : N => (P v).lt y x).card := by
  unfold voteCount
  dsimp only
  congr 1
  ext v
  simp

theorem voteCount_profileToStrictOrder {N M : Type*} [Fintype N] (P : Profile N M) (x y : M)
    [DecidablePred fun v : N => (P v).Prefers x y] :
    voteCount (profileToStrictOrder P) x y =
      (Finset.univ.filter fun v : N => (P v).Prefers x y).card := by
  unfold voteCount profileToStrictOrder
  dsimp only
  congr 1
  ext v
  simp

/-! ### Weighted directed graphs, walks, and beatpath strengths -/

/-- A weighted directed graph on vertex set `V` with edge weights in `WithBot W`, where `⊥`
denotes the absence of a directed edge (`main.tex:95-99`). -/
@[ext]
structure WeightedDigraph (V : Type*) (W : Type*) where
  /-- Weight of the directed edge from `u` to `v` (`⊥` if absent). -/
  weight : V → V → WithBot W

namespace WeightedDigraph

variable {V W : Type*}

/-- Build a loopless complete weighted directed graph from a weight function `w : V → V → W`. -/
def ofComplete [DecidableEq V] (w : V → V → W) : WeightedDigraph V W where
  weight u v := if u = v then ⊥ else ↑(w u v)

@[simp]
theorem ofComplete_weight_self [DecidableEq V] (w : V → V → W) (u : V) :
    (ofComplete w).weight u u = ⊥ := by
  simp [ofComplete]

@[simp]
theorem ofComplete_weight_ne [DecidableEq V] (w : V → V → W) {u v : V} (h : u ≠ v) :
    (ofComplete w).weight u v = ↑(w u v) := by
  simp [ofComplete, h]

/-- The weighted majority graph `G_{M,N,P}` (`main.tex:89-91`): complete loopless directed graph
whose edge `(x, y)` ($x \neq y$) carries weight `P(x, y) - P(y, x)`. -/
noncomputable def majorityGraph {N M : Type*} [Fintype N] [DecidableEq M]
    (P : StrictOrderProfile N M) : WeightedDigraph M ℤ :=
  ofComplete (majorityWeight P)

@[simp]
theorem majorityGraph_weight_self {N M : Type*} [Fintype N] [DecidableEq M]
    (P : StrictOrderProfile N M) (x : M) :
    (majorityGraph P).weight x x = ⊥ := by
  simp [majorityGraph]

@[simp]
theorem majorityGraph_weight_ne {N M : Type*} [Fintype N] [DecidableEq M]
    (P : StrictOrderProfile N M) {x y : M} (h : x ≠ y) :
    (majorityGraph P).weight x y = ↑(majorityWeight P x y) := by
  simp [majorityGraph, h]

/-- Reverse all directed edges of `G`. -/
def reverse (G : WeightedDigraph V W) : WeightedDigraph V W where
  weight u v := G.weight v u

@[simp]
theorem reverse_weight (G : WeightedDigraph V W) (u v : V) :
    G.reverse.weight u v = G.weight v u := by
  rfl

@[simp]
theorem reverse_reverse (G : WeightedDigraph V W) : G.reverse.reverse = G := by
  ext u v
  rfl

/-- Induced weighted directed subgraph on a subset `S : Set V`. -/
def induce (G : WeightedDigraph V W) (S : Set V) : WeightedDigraph S W where
  weight u v := G.weight u.1 v.1

@[simp]
theorem induce_weight (G : WeightedDigraph V W) (S : Set V) (u v : S) :
    (G.induce S).weight u v = G.weight u.1 v.1 := by
  rfl

/-- `G` is complete if every pair of distinct vertices has a directed edge. -/
def IsComplete (G : WeightedDigraph V W) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → G.weight u v ≠ ⊥

theorem isComplete_iff {G : WeightedDigraph V W} :
    G.IsComplete ↔ ∀ ⦃u v : V⦄, u ≠ v → G.weight u v ≠ ⊥ := by
  rfl

/-- `G` has distinct edge weights on distinct directed edges (`main.tex:109`). -/
def HasDistinctWeights (G : WeightedDigraph V W) : Prop :=
  ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ≠ v₁ → u₂ ≠ v₂ → G.weight u₁ v₁ ≠ ⊥ →
    G.weight u₁ v₁ = G.weight u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂

theorem hasDistinctWeights_iff {G : WeightedDigraph V W} :
    G.HasDistinctWeights ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, u₁ ≠ v₁ → u₂ ≠ v₂ → G.weight u₁ v₁ ≠ ⊥ →
        G.weight u₁ v₁ = G.weight u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂ := by
  rfl

/-- `G` is complete with antisymmetric edge weights. -/
def IsAntisymm [Neg W] (G : WeightedDigraph V W) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ w : W, G.weight u v = ↑w ∧ G.weight v u = ↑(-w)

theorem isAntisymm_iff [Neg W] {G : WeightedDigraph V W} :
    G.IsAntisymm ↔ ∀ ⦃u v : V⦄, u ≠ v → ∃ w : W, G.weight u v = ↑w ∧ G.weight v u = ↑(-w) := by
  rfl

theorem ofComplete_isComplete [DecidableEq V] (w : V → V → W) :
    (ofComplete w).IsComplete := by
  intro u v huv
  simp [ofComplete, huv]

theorem majorityGraph_isComplete {N M : Type*} [Fintype N] [DecidableEq M]
    (P : StrictOrderProfile N M) : (majorityGraph P).IsComplete :=
  ofComplete_isComplete _

theorem majorityGraph_isAntisymm {N M : Type*} [Fintype N] [DecidableEq M]
    (P : StrictOrderProfile N M) : (majorityGraph P).IsAntisymm := by
  intro u v huv
  refine ⟨majorityWeight P u v, ?_, ?_⟩
  · simp [majorityGraph, huv]
  · rw [majorityGraph, ofComplete_weight_ne _ huv.symm, majorityWeight_antisymm]

theorem reverse_isComplete {G : WeightedDigraph V W} (h : G.IsComplete) :
    G.reverse.IsComplete :=
  fun _ _ huv => h huv.symm

theorem reverse_hasDistinctWeights {G : WeightedDigraph V W} (h : G.HasDistinctWeights) :
    G.reverse.HasDistinctWeights := by
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne heq
  rcases h h₁.symm h₂.symm hne heq with ⟨hv, hu⟩
  exact ⟨hu, hv⟩

end WeightedDigraph

/-- A directed walk from `u` to `v` in vertex type `V`. -/
inductive DirWalk (V : Type*) : V → V → Type _ where
  /-- Empty walk at vertex `u`. -/
  | nil {u : V} : DirWalk V u u
  /-- Prepend a step from `u` to `v` before a walk from `v` to `w`. -/
  | cons {u v w : V} (p : DirWalk V v w) : DirWalk V u w

namespace DirWalk

variable {V W : Type*}

/-- Number of edges in a directed walk. -/
def length : ∀ {u v : V}, DirWalk V u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons p => p.length + 1

@[simp]
theorem length_nil (u : V) : (DirWalk.nil (u := u)).length = 0 := by
  rfl

@[simp]
theorem length_cons {u v w : V} (p : DirWalk V v w) :
    (DirWalk.cons (u := u) p).length = p.length + 1 := by
  rfl

/-- The list of vertices visited by a directed walk (from start to end). -/
def vertices : ∀ {u v : V}, DirWalk V u v → List V
  | u, _, .nil => [u]
  | u, _, .cons p => u :: p.vertices

@[simp]
theorem vertices_nil (u : V) : (DirWalk.nil (u := u)).vertices = [u] := by
  rfl

@[simp]
theorem vertices_cons {u v w : V} (p : DirWalk V v w) :
    (DirWalk.cons (u := u) p).vertices = u :: p.vertices := by
  rfl

theorem length_vertices : ∀ {u v : V} (p : DirWalk V u v), p.vertices.length = p.length + 1
  | _, _, .nil => rfl
  | _, _, .cons p => by simp [vertices, length, length_vertices p]

theorem start_mem_vertices : ∀ {u v : V} (p : DirWalk V u v), u ∈ p.vertices
  | _, _, .nil => List.mem_singleton_self _
  | _, _, .cons _ => List.mem_cons_self

theorem end_mem_vertices : ∀ {u v : V} (p : DirWalk V u v), v ∈ p.vertices
  | _, _, .nil => List.mem_singleton_self _
  | _, _, .cons p => List.mem_cons_of_mem _ (end_mem_vertices p)

/-- A directed walk is a simple path if its vertex list has no duplicates. -/
def IsPath {u v : V} (p : DirWalk V u v) : Prop :=
  p.vertices.Nodup

theorem isPath_nil (u : V) : (DirWalk.nil (u := u)).IsPath :=
  List.nodup_singleton u

theorem isPath_cons_iff {u v w : V} (p : DirWalk V v w) :
    (DirWalk.cons (u := u) p).IsPath ↔ u ∉ p.vertices ∧ p.IsPath := by
  simp [IsPath]

/-- Concatenate two directed walks. -/
def append : ∀ {u v w : V}, DirWalk V u v → DirWalk V v w → DirWalk V u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons p, q => .cons (p.append q)

@[simp]
theorem length_append : ∀ {u v w : V} (p : DirWalk V u v) (q : DirWalk V v w),
    (p.append q).length = p.length + q.length
  | _, _, _, .nil, _ => by simp [append, length]
  | _, _, _, .cons p, q => by
      simp only [append, length, length_append p q]
      omega

/-- Reverse a directed walk. -/
def reverse : ∀ {u v : V}, DirWalk V u v → DirWalk V v u
  | _, _, .nil => .nil
  | _, _, .cons p => p.reverse.append (.cons .nil)

/-- Minimum edge weight (bottleneck weight) along a directed walk, with `⊤` (`+∞`) for the
empty walk and `⊥` (`-∞`) if any step uses a missing edge (`main.tex:96`). -/
def bottleneck [LinearOrder W] (G : WeightedDigraph V W) :
    ∀ {u v : V}, DirWalk V u v → WithTop (WithBot W)
  | _, _, .nil => ⊤
  | u, _, @DirWalk.cons _ _ v _ p =>
      min (G.weight u v : WithTop (WithBot W)) (p.bottleneck G)

@[simp]
theorem bottleneck_nil [LinearOrder W] (G : WeightedDigraph V W) (u : V) :
    (DirWalk.nil (u := u)).bottleneck G = ⊤ := by
  rfl

@[simp]
theorem bottleneck_cons [LinearOrder W] (G : WeightedDigraph V W) {u v w : V}
    (p : DirWalk V v w) :
    (DirWalk.cons (u := u) p).bottleneck G =
      min (G.weight u v : WithTop (WithBot W)) (p.bottleneck G) := by
  rfl

theorem bottleneck_append [LinearOrder W] (G : WeightedDigraph V W) :
    ∀ {u v w : V} (p : DirWalk V u v) (q : DirWalk V v w),
      (p.append q).bottleneck G = min (p.bottleneck G) (q.bottleneck G)
  | _, _, _, .nil, q => by simp [append, bottleneck]
  | u, v, w, .cons p, q => by
      simp only [append, bottleneck, bottleneck_append G p q, min_assoc]

theorem bottleneck_reverse [LinearOrder W] (G : WeightedDigraph V W) :
    ∀ {u v : V} (p : DirWalk V u v), p.reverse.bottleneck G.reverse = p.bottleneck G
  | _, _, .nil => rfl
  | u, v, .cons p => by
      simp only [reverse, bottleneck_append, bottleneck_reverse G p, bottleneck,
        WeightedDigraph.reverse_weight, min_top_right]
      exact min_comm _ _

/-- List of directed edges `(a, b)` traversed by a walk. -/
def edges : ∀ {u v : V}, DirWalk V u v → List (V × V)
  | _, _, .nil => []
  | u, _, @DirWalk.cons _ _ v _ p => (u, v) :: p.edges

@[simp]
theorem edges_nil (u : V) : (DirWalk.nil (u := u)).edges = [] := by
  rfl

@[simp]
theorem edges_cons {u v w : V} (p : DirWalk V v w) :
    (DirWalk.cons (u := u) p).edges = (u, v) :: p.edges := by
  rfl

theorem edges_append : ∀ {u v w : V} (p : DirWalk V u v) (q : DirWalk V v w),
    (p.append q).edges = p.edges ++ q.edges
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons p, q => by simp [append, edges, edges_append p q]

theorem mem_vertices_of_mem_edges_left :
    ∀ {u v : V} (p : DirWalk V u v) {a b : V}, (a, b) ∈ p.edges → a ∈ p.vertices
  | _, _, .nil, _, _, h => by simp [edges] at h
  | _, _, .cons p, _, _, h => by
      simp only [edges, List.mem_cons] at h
      rcases h with ⟨rfl, rfl⟩ | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_vertices_of_mem_edges_left p hmem)

theorem mem_vertices_of_mem_edges_right :
    ∀ {u v : V} (p : DirWalk V u v) {a b : V}, (a, b) ∈ p.edges → b ∈ p.vertices
  | _, _, .nil, _, _, h => by simp [edges] at h
  | _, _, .cons p, _, _, h => by
      simp only [edges, List.mem_cons] at h
      rcases h with ⟨rfl, rfl⟩ | hmem
      · exact List.mem_cons_of_mem _ p.start_mem_vertices
      · exact List.mem_cons_of_mem _ (mem_vertices_of_mem_edges_right p hmem)

theorem mem_vertices_iff_eq_or_mem_edges_right :
    ∀ {u v : V} (p : DirWalk V u v) {x : V},
      x ∈ p.vertices → x = u ∨ ∃ y, (y, x) ∈ p.edges
  | _, _, .nil, _, h => Or.inl (List.mem_singleton.mp h)
  | u, _, .cons p, _, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl rfl
      · rcases mem_vertices_iff_eq_or_mem_edges_right p h' with rfl | ⟨y, hy⟩
        · exact Or.inr ⟨u, List.mem_cons_self⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy⟩

theorem bottleneck_le_of_mem_edges [LinearOrder W] (G : WeightedDigraph V W) :
    ∀ {u v : V} (p : DirWalk V u v) {a b : V}, (a, b) ∈ p.edges →
      p.bottleneck G ≤ (G.weight a b : WithTop (WithBot W))
  | _, _, .nil, _, _, h => by simp [edges] at h
  | _, _, .cons p, _, _, h => by
      simp only [edges, List.mem_cons] at h
      rcases h with ⟨rfl, rfl⟩ | hmem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (bottleneck_le_of_mem_edges G p hmem)

theorem le_bottleneck_iff [LinearOrder W] (G : WeightedDigraph V W) {c : WithTop (WithBot W)} :
    ∀ {u v : V} (p : DirWalk V u v),
      c ≤ p.bottleneck G ↔ ∀ e ∈ p.edges, c ≤ (G.weight e.1 e.2 : WithTop (WithBot W))
  | _, _, .nil => by simp [bottleneck, edges]
  | _, _, .cons p => by
      simp only [bottleneck, edges, List.mem_cons, forall_eq_or_imp, le_min_iff,
        le_bottleneck_iff G p]

/-- Every non-empty walk achieves its bottleneck weight at one of its edges. -/
theorem exists_mem_edges_bottleneck_eq [LinearOrder W] (G : WeightedDigraph V W) :
    ∀ {u v : V} (p : DirWalk V u v), p.length ≠ 0 →
      ∃ e ∈ p.edges, (G.weight e.1 e.2 : WithTop (WithBot W)) = p.bottleneck G
  | _, _, .nil, h => absurd rfl h
  | u, _, @DirWalk.cons _ _ v _ .nil, _ =>
      ⟨(u, v), by simp [edges], by simp [bottleneck]⟩
  | u, _, @DirWalk.cons _ _ v _ (.cons q), _ => by
      rcases exists_mem_edges_bottleneck_eq G (.cons q) (by simp) with ⟨e, he, hbot⟩
      rcases le_total (G.weight u v : WithTop (WithBot W)) ((DirWalk.cons q).bottleneck G) with
        hle | hge
      · exact ⟨(u, v), List.mem_cons_self, by rw [bottleneck_cons, min_eq_left hle]⟩
      · exact ⟨e, List.mem_cons_of_mem _ he, by rw [bottleneck_cons, min_eq_right hge, hbot]⟩

/-- Extract a suffix starting at any vertex `x` appearing on the walk `p`. -/
def dropUntil [DecidableEq V] :
    ∀ {u v : V} (p : DirWalk V u v) (x : V), x ∈ p.vertices → DirWalk V x v
  | u, _, .nil, x, hx => by
      have h : x = u := List.mem_singleton.mp hx
      subst h
      exact .nil
  | u, _, .cons p, x, hx =>
      if h : x = u then h ▸ .cons p
      else p.dropUntil x ((List.mem_cons.mp hx).resolve_left h)

theorem length_dropUntil_le [DecidableEq V] :
    ∀ {u v : V} (p : DirWalk V u v) (x : V) (hx : x ∈ p.vertices),
      (p.dropUntil x hx).length ≤ p.length
  | u, _, .nil, x, hx => by
      have h : x = u := List.mem_singleton.mp hx
      subst h
      exact le_rfl
  | u, _, .cons p, x, hx => by
      unfold dropUntil
      split_ifs with h
      · subst h; exact le_rfl
      · exact (length_dropUntil_le p x _).trans (Nat.le_succ _)

theorem bottleneck_le_dropUntil [DecidableEq V] [LinearOrder W] (G : WeightedDigraph V W) :
    ∀ {u v : V} (p : DirWalk V u v) (x : V) (hx : x ∈ p.vertices),
      p.bottleneck G ≤ (p.dropUntil x hx).bottleneck G
  | u, _, .nil, x, hx => by
      have h : x = u := List.mem_singleton.mp hx
      subst h
      exact le_rfl
  | u, _, .cons p, x, hx => by
      unfold dropUntil
      split_ifs with h
      · subst h; exact le_rfl
      · exact (min_le_right _ _).trans (bottleneck_le_dropUntil G p x _)

/-- Cycle elimination: every directed walk from `u` to `v` can be shortened to a simple path
from `u` to `v` with no smaller bottleneck weight. -/
theorem exists_isPath_bottleneck_ge [LinearOrder W] (G : WeightedDigraph V W) :
    ∀ {u v : V} (p : DirWalk V u v),
      ∃ q : DirWalk V u v, q.IsPath ∧ p.bottleneck G ≤ q.bottleneck G ∧ q.length ≤ p.length := by
  classical
  have haux : ∀ n : ℕ, ∀ {u v : V} (p : DirWalk V u v), p.length = n →
      ∃ q : DirWalk V u v, q.IsPath ∧ p.bottleneck G ≤ q.bottleneck G ∧ q.length ≤ p.length := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v p hlen
      cases p with
      | nil => exact ⟨.nil, isPath_nil u, le_rfl, le_rfl⟩
      | @cons _ w _ p' =>
        by_cases hu : u ∈ p'.vertices
        · let r := p'.dropUntil u hu
          have hrlen : r.length < n := by
            have hle : r.length ≤ p'.length := length_dropUntil_le p' u hu
            simp only [length] at hlen
            omega
          rcases ih r.length hrlen r rfl with ⟨q, hqpath, hqbot, hqlen⟩
          refine ⟨q, hqpath, ?_, ?_⟩
          · exact ((min_le_right _ _).trans (bottleneck_le_dropUntil G p' u hu)).trans hqbot
          · exact hqlen.trans (by omega)
        · have hp'len : p'.length < n := by
            simp only [length] at hlen
            omega
          rcases ih p'.length hp'len p' rfl with ⟨q', hq'path, hq'bot, hq'len⟩
          by_cases huq : u ∈ q'.vertices
          · let r := q'.dropUntil u huq
            have hrlen : r.length < n := by
              have hle : r.length ≤ q'.length := length_dropUntil_le q' u huq
              omega
            rcases ih r.length hrlen r rfl with ⟨q, hqpath, hqbot, hqlen⟩
            refine ⟨q, hqpath, ?_, ?_⟩
            · exact (((min_le_right _ _).trans hq'bot).trans
                (bottleneck_le_dropUntil G q' u huq)).trans hqbot
            · exact hqlen.trans (by omega)
          · refine ⟨.cons q', List.nodup_cons.mpr ⟨huq, hq'path⟩, ?_, ?_⟩
            · exact min_le_min_left _ hq'bot
            · simp only [length]
              omega
  intro u v p
  exact haux p.length p rfl

/-- A simple path in a finite graph has length strictly less than the number of vertices. -/
theorem IsPath.length_lt_card [Fintype V] {u v : V} {p : DirWalk V u v} (hp : p.IsPath) :
    p.length < Fintype.card V := by
  have hle : p.vertices.length ≤ Fintype.card V := hp.length_le_card
  rw [length_vertices] at hle
  omega

/-- Every edge on a simple path connects two distinct vertices. -/
theorem IsPath.edge_ne :
    ∀ {u v : V} {p : DirWalk V u v}, p.IsPath → ∀ {a b : V}, (a, b) ∈ p.edges → a ≠ b
  | _, _, .nil, _, _, _, h => by simp [edges] at h
  | _, _, .cons p, hp, _, _, h => by
      simp only [IsPath, vertices_cons, List.nodup_cons] at hp
      simp only [edges, List.mem_cons] at h
      rcases h with ⟨rfl, rfl⟩ | hmem
      · intro heq
        subst heq
        exact hp.1 p.start_mem_vertices
      · exact IsPath.edge_ne hp.2 hmem

/-- Split a simple path at one of its edges `(a, b)` into a prefix `u ⇝ a` and suffix `b ⇝ v`,
neither containing `(a, b)`, with `b ≠ u` and `a ≠ v`. -/
theorem IsPath.split_at_edge :
    ∀ {u v : V} {p : DirWalk V u v}, p.IsPath → ∀ {a b : V}, (a, b) ∈ p.edges →
      ∃ (p₁ : DirWalk V u a) (p₂ : DirWalk V b v),
        p₁.IsPath ∧ p₂.IsPath ∧
        b ≠ u ∧ a ≠ v ∧
        (a, b) ∉ p₁.edges ∧ (a, b) ∉ p₂.edges ∧
        (∀ e ∈ p₁.edges, e ∈ p.edges) ∧
        (∀ e ∈ p₂.edges, e ∈ p.edges)
  | _, _, .nil, _, _, _, h => by simp [edges] at h
  | u, v, @DirWalk.cons _ _ w _ p, hp, a, b, h => by
      simp only [IsPath, vertices_cons, List.nodup_cons] at hp
      simp only [edges, List.mem_cons] at h
      rcases h with ⟨rfl, rfl⟩ | hmem
      · refine ⟨.nil, p, isPath_nil u, hp.2, ?_, ?_, by simp, ?_, by simp,
          fun e he => List.mem_cons_of_mem _ he⟩
        · intro hbu
          subst hbu
          exact hp.1 p.start_mem_vertices
        · intro huv
          subst huv
          exact hp.1 p.end_mem_vertices
        · intro hmem'
          exact hp.1 (mem_vertices_of_mem_edges_left p hmem')
      · rcases IsPath.split_at_edge hp.2 hmem with
          ⟨p₁, p₂, hp₁, hp₂, _, hav, hab₁, hab₂, hsub₁, hsub₂⟩
        have hu_not_p₁ : u ∉ p₁.vertices := by
          intro hu
          rcases mem_vertices_iff_eq_or_mem_edges_right p₁ hu with rfl | ⟨y, hy⟩
          · exact hp.1 p.start_mem_vertices
          · exact hp.1 (mem_vertices_of_mem_edges_right p (hsub₁ (y, u) hy))
        have hbu : b ≠ u := by
          intro hbu
          subst hbu
          exact hp.1 (mem_vertices_of_mem_edges_right p hmem)
        have hab_not_uw : (a, b) ≠ (u, w) := by
          rintro ⟨rfl, rfl⟩
          exact hp.1 (mem_vertices_of_mem_edges_left p hmem)
        refine ⟨.cons p₁, p₂, List.nodup_cons.mpr ⟨hu_not_p₁, hp₁⟩, hp₂, hbu, hav, ?_, hab₂,
          ?_, fun e he => List.mem_cons_of_mem _ (hsub₂ e he)⟩
        · simp only [edges, List.mem_cons, not_or]
          exact ⟨hab_not_uw, hab₁⟩
        · intro e he
          simp only [edges, List.mem_cons] at he
          rcases he with rfl | he'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub₁ e he')

end DirWalk

/-! ### Exact maxmin-weight beatpath strength -/

section Beatpath

variable {V W : Type*} [Fintype V] [DecidableEq V] [LinearOrder W]

/-- Dynamic-programming table for the maximum bottleneck weight of a directed walk from `u` to
`v` of length at most `k`. -/
def walkWeightBound (G : WeightedDigraph V W) : ℕ → V → V → WithTop (WithBot W)
  | 0, u, v => if u = v then ⊤ else ⊥
  | k + 1, u, v =>
      max (walkWeightBound G k u v)
        (Finset.univ.sup fun x =>
          min (G.weight u x : WithTop (WithBot W)) (walkWeightBound G k x v))

/-- The beatpath strength `B(u, v)` of candidate `u` against candidate `v` in `G`
(`main.tex:95-99`): the maximum over all directed paths from `u` to `v` of the minimum edge
weight on the path, with `B(u, u) = +∞` (`⊤`) and `B(u, v) = -∞` (`⊥`) if no path exists. -/
def beatpath (G : WeightedDigraph V W) (u v : V) : WithTop (WithBot W) :=
  walkWeightBound G (Fintype.card V) u v

private theorem walkWeightBound_mono (G : WeightedDigraph V W) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (u v : V) : walkWeightBound G k₁ u v ≤ walkWeightBound G k₂ u v := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

private theorem walkWeightBound_self (G : WeightedDigraph V W) (k : ℕ) (u : V) :
    walkWeightBound G k u u = ⊤ := by
  have h0 : walkWeightBound G 0 u u = ⊤ := by simp [walkWeightBound]
  exact top_unique (h0 ▸ walkWeightBound_mono G (Nat.zero_le k) u u)

@[simp]
theorem beatpath_self (G : WeightedDigraph V W) (u : V) : beatpath G u u = ⊤ :=
  walkWeightBound_self G (Fintype.card V) u

private theorem bottleneck_le_walkWeightBound (G : WeightedDigraph V W) :
    ∀ {k : ℕ} {u v : V} (p : DirWalk V u v), p.length ≤ k →
      p.bottleneck G ≤ walkWeightBound G k u v
  | 0, u, _, .nil, _ => by simp [walkWeightBound]
  | 0, _, _, .cons p, h => by simp [DirWalk.length] at h
  | k + 1, u, _, .nil, _ => by
      simp [walkWeightBound_self]
  | k + 1, u, v, @DirWalk.cons _ _ x _ p, h => by
      have hp : p.length ≤ k := by simp [DirWalk.length] at h; omega
      have ih := bottleneck_le_walkWeightBound G p hp
      calc (DirWalk.cons p).bottleneck G
          = min (G.weight u x : WithTop (WithBot W)) (p.bottleneck G) := rfl
        _ ≤ min (G.weight u x : WithTop (WithBot W)) (walkWeightBound G k x v) :=
            min_le_min_left _ ih
        _ ≤ Finset.univ.sup (fun y =>
              min (G.weight u y : WithTop (WithBot W)) (walkWeightBound G k y v)) :=
            Finset.le_sup (f := fun y =>
              min (G.weight u y : WithTop (WithBot W)) (walkWeightBound G k y v))
              (Finset.mem_univ x)
        _ ≤ walkWeightBound G (k + 1) u v := le_max_right _ _

private theorem exists_walk_eq_walkWeightBound (G : WeightedDigraph V W) :
    ∀ (k : ℕ) (u v : V),
      walkWeightBound G k u v = ⊥ ∨
        ∃ p : DirWalk V u v, p.length ≤ k ∧ p.bottleneck G = walkWeightBound G k u v
  | 0, u, v => by
      by_cases h : u = v
      · subst h
        exact Or.inr ⟨.nil, le_rfl, by simp [walkWeightBound]⟩
      · exact Or.inl (by simp [walkWeightBound, h])
  | k + 1, u, v => by
      let f : V → WithTop (WithBot W) := fun x =>
        min (G.weight u x : WithTop (WithBot W)) (walkWeightBound G k x v)
      have hdef :
          walkWeightBound G (k + 1) u v = max (walkWeightBound G k u v) (Finset.univ.sup f) :=
        rfl
      rw [hdef]
      rcases le_total (Finset.univ.sup f) (walkWeightBound G k u v) with hle | hge
      · rw [max_eq_left hle]
        rcases exists_walk_eq_walkWeightBound G k u v with hbot | ⟨p, hplen, hpbot⟩
        · exact Or.inl hbot
        · exact Or.inr ⟨p, hplen.trans (Nat.le_succ k), hpbot⟩
      · rw [max_eq_right hge]
        by_cases hbot : Finset.univ.sup f = ⊥
        · exact Or.inl hbot
        · have hne : (Finset.univ : Finset V).Nonempty := ⟨u, Finset.mem_univ u⟩
          rcases Finset.exists_mem_eq_sup Finset.univ hne f with ⟨x, _, hsup⟩
          rw [hsup]
          have hfx_ne : f x ≠ ⊥ := hsup ▸ hbot
          have hwk_ne : walkWeightBound G k x v ≠ ⊥ := by
            intro hzero
            apply hfx_ne
            simp [f, hzero]
          rcases exists_walk_eq_walkWeightBound G k x v with hbot' | ⟨p, hplen, hpbot⟩
          · exact absurd hbot' hwk_ne
          · refine Or.inr ⟨.cons p, by simp [DirWalk.length]; omega, ?_⟩
            simp [DirWalk.bottleneck, f, hpbot]

/-- Every directed walk from `u` to `v` has bottleneck weight at most `beatpath G u v`
(`main.tex:96`). -/
theorem bottleneck_le_beatpath (G : WeightedDigraph V W) {u v : V} (p : DirWalk V u v) :
    p.bottleneck G ≤ beatpath G u v := by
  rcases p.exists_isPath_bottleneck_ge G with ⟨q, hqpath, hqbot, _⟩
  exact hqbot.trans (bottleneck_le_walkWeightBound G q (Nat.le_of_lt hqpath.length_lt_card))

/-- Direct edge weight is a lower bound on beatpath strength. -/
theorem weight_le_beatpath (G : WeightedDigraph V W) (u v : V) :
    (G.weight u v : WithTop (WithBot W)) ≤ beatpath G u v := by
  let p : DirWalk V u v := DirWalk.cons (u := u) (DirWalk.nil (u := v))
  simpa [p, DirWalk.bottleneck] using bottleneck_le_beatpath G p

/-- For every pair of vertices `u, v`, `beatpath G u v` is attained by a simple path from `u` to
`v` (`main.tex:96`). -/
theorem exists_isPath_bottleneck_eq_beatpath (G : WeightedDigraph V W) (u v : V) :
    ∃ p : DirWalk V u v, p.IsPath ∧ p.bottleneck G = beatpath G u v := by
  rcases exists_walk_eq_walkWeightBound G (Fintype.card V) u v with hbot | ⟨p, _, hpbot⟩
  · by_cases huv : u = v
    · subst huv
      exact ⟨.nil, DirWalk.isPath_nil u, by simp⟩
    · have hw : (G.weight u v : WithTop (WithBot W)) = ⊥ :=
        le_bot_iff.mp ((weight_le_beatpath G u v).trans (le_of_eq hbot))
      refine ⟨.cons .nil, ?_, ?_⟩
      · simp [DirWalk.IsPath, DirWalk.vertices, huv]
      · simp [DirWalk.bottleneck, hw, beatpath, hbot]
  · rcases p.exists_isPath_bottleneck_ge G with ⟨q, hqpath, hqbot, _⟩
    have hge : beatpath G u v ≤ q.bottleneck G := by
      rw [beatpath, ← hpbot]
      exact hqbot
    exact ⟨q, hqpath, le_antisymm (bottleneck_le_beatpath G q) hge⟩

/-- Beatpath strength between distinct vertices is never `+∞` (`⊤`). -/
theorem beatpath_ne_top_of_ne (G : WeightedDigraph V W) {u v : V} (huv : u ≠ v) :
    beatpath G u v ≠ ⊤ := by
  rcases exists_isPath_bottleneck_eq_beatpath G u v with ⟨p, _, hp⟩
  rw [← hp]
  cases p with
  | nil => exact absurd rfl huv
  | cons q =>
      simp only [DirWalk.bottleneck]
      intro htop
      have h1 : (G.weight u _ : WithTop (WithBot W)) = ⊤ :=
        top_unique (htop.symm.le.trans (min_le_left _ _))
      exact WithTop.coe_ne_top h1

/-- Beatpath strength between distinct vertices equals `-∞` (`⊥`) iff every walk from `u` to `v`
has bottleneck `-∞` (no path of edges exists). -/
theorem beatpath_eq_bot_iff (G : WeightedDigraph V W) {u v : V} :
    beatpath G u v = ⊥ ↔ ∀ p : DirWalk V u v, p.bottleneck G = ⊥ := by
  constructor
  · intro h p
    exact le_bot_iff.mp ((bottleneck_le_beatpath G p).trans h.le)
  · intro h
    rcases exists_isPath_bottleneck_eq_beatpath G u v with ⟨p, _, hp⟩
    exact hp.symm.trans (h p)

/-- Complete weighted directed graphs have finite (non-`⊥`) beatpath strengths between all
vertices. -/
theorem beatpath_ne_bot_of_isComplete {G : WeightedDigraph V W} (hG : G.IsComplete) (u v : V) :
    beatpath G u v ≠ ⊥ := by
  by_cases huv : u = v
  · subst huv
    simp
  · intro hbot
    have hw : (G.weight u v : WithTop (WithBot W)) = ⊥ :=
      le_bot_iff.mp ((weight_le_beatpath G u v).trans hbot.le)
    have : G.weight u v = ⊥ := WithTop.coe_injective hw
    exact hG huv this

/-- Max-min triangle inequality for beatpath strengths:
`min (B(u, v)) (B(v, w)) ≤ B(u, w)`. -/
theorem min_beatpath_le (G : WeightedDigraph V W) (u v w : V) :
    min (beatpath G u v) (beatpath G v w) ≤ beatpath G u w := by
  rcases exists_isPath_bottleneck_eq_beatpath G u v with ⟨p, _, hp⟩
  rcases exists_isPath_bottleneck_eq_beatpath G v w with ⟨q, _, hq⟩
  rw [← hp, ← hq, ← DirWalk.bottleneck_append]
  exact bottleneck_le_beatpath G (p.append q)

/-- Reversing all edges transposes the beatpath strength matrix (`main.tex:145, 407`). -/
theorem beatpath_reverse (G : WeightedDigraph V W) (u v : V) :
    beatpath G.reverse u v = beatpath G v u := by
  apply le_antisymm
  · rcases exists_isPath_bottleneck_eq_beatpath G.reverse u v with ⟨p, _, hp⟩
    rw [← hp]
    have hrev : p.reverse.bottleneck G = p.bottleneck G.reverse := by
      have h := p.bottleneck_reverse G.reverse
      simpa [WeightedDigraph.reverse_reverse] using h
    rw [← hrev]
    exact bottleneck_le_beatpath G p.reverse
  · rcases exists_isPath_bottleneck_eq_beatpath G v u with ⟨p, _, hp⟩
    rw [← hp, ← p.bottleneck_reverse G]
    exact bottleneck_le_beatpath G.reverse p.reverse

/-- Any strictly monotone map on edge weights commutes with beatpath strength. -/
theorem beatpath_map_strictMono {W' : Type*} [LinearOrder W'] (G : WeightedDigraph V W)
    {f : W → W'} (hf : StrictMono f) (u v : V) :
    beatpath ⟨fun a b => (G.weight a b).map f⟩ u v =
      (beatpath G u v).map (WithBot.map f) := by
  let G' : WeightedDigraph V W' := ⟨fun a b => (G.weight a b).map f⟩
  have hmono : Monotone (WithTop.map (WithBot.map f)) := by
    intro a b hab
    cases a with
    | top =>
      cases b with
      | top => exact le_rfl
      | coe _ => exact absurd hab (not_le_of_gt (WithTop.coe_lt_top _))
    | coe a' =>
      cases b with
      | top => exact le_top
      | coe b' =>
        simp only [WithTop.map_coe, WithTop.coe_le_coe]
        cases a' with
        | bot => simp
        | coe x =>
          cases b' with
          | bot =>
            exact absurd (WithTop.coe_le_coe.mp hab) (not_le_of_gt (WithBot.bot_lt_coe _))
          | coe y =>
            simp only [WithBot.map_coe, WithBot.coe_le_coe]
            exact hf.monotone (WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hab))
  have hbot_map : ∀ {a b : V} (p : DirWalk V a b),
      p.bottleneck G' = (p.bottleneck G).map (WithBot.map f) := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons x y z q ih =>
      simp only [DirWalk.bottleneck, ih, G']
      have hcoe : WithTop.some (WithBot.map f (G.weight x y)) =
          (G.weight x y : WithTop (WithBot W)).map (WithBot.map f) := by
        simp [WithTop.map_coe]
      rw [hcoe]
      exact (hmono.map_min).symm
  apply le_antisymm
  · rcases exists_isPath_bottleneck_eq_beatpath G' u v with ⟨p, _, hp⟩
    rw [← hp, hbot_map p]
    exact hmono (bottleneck_le_beatpath G p)
  · rcases exists_isPath_bottleneck_eq_beatpath G u v with ⟨p, _, hp⟩
    rw [← hp, ← hbot_map p]
    exact bottleneck_le_beatpath G' p

end Beatpath

end Papers.arxiv_2411_18790
