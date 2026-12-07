module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Tinoco, Alexandre Madeira, Manuel A.
   Martins, José Proença, "Reactive graphs in action (extended version)", arXiv:2407.14705,
   https://arxiv.org/abs/2407.14705, DOI: https://doi.org/10.1007/978-3-031-71261-6_6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Common

/-!
# Multi-Action Reactive Graphs: Core Definitions and Operational Semantics

This module formalizes Section 2 (`sec:defns`) of *Reactive graphs in action (extended version)*
(`arXiv:2407.14705`, `main.tex`), establishing the core structure
of multi-action reactive graphs, hyperedge activation and deactivation, the operational semantics
as a `Cslib.LTS`, and the five behavioural and structural properties analysed by MARGe.

## Main definitions

- `ReactiveGraph` (`def:Mar`, `main.tex:624-638`): a multi-action reactive graph
  `M = (W, Act, E, →, ↠, →*, overline, w₀, α₀)`.
- `Config` (`def:sem`, `main.tex:697-707`): a runtime configuration `⟨w, α⟩` consisting of a state
  `w : W` and an active edge set `α : Set E`.
- `ReactiveGraph.fromEdges`, `ReactiveGraph.TriggeredFrom`, `ReactiveGraph.fromStar`,
  `ReactiveGraph.on`, `ReactiveGraph.off` (`main.tex:660-685`): hyperedge traversal and triggered
  activation/deactivation sets.
- `ReactiveGraph.updateActive`, `ReactiveGraph.Step`, `ReactiveGraph.toLTS`
  (`def:sem`, `main.tex:697-716`): the operational semantics and induced `Cslib.LTS`.
- `ReactiveGraph.IsDeadlock`, `ReactiveGraph.HasDeadlock`, `ReactiveGraph.IsReachableState`,
  `ReactiveGraph.IsUnreachableState`, `ReactiveGraph.BehaviourallyEquiv`,
  `BehaviourallyEquivGraphs`, `ReactiveGraph.HasContradictoryEffectAt`,
  `ReactiveGraph.HasReachableContradictoryEffect`, `ReactiveGraph.IsReachableEdge`,
  `ReactiveGraph.IsUnreachableEdge` (`main.tex:715-747`): properties of reactive graphs built
  directly on `Cslib.LTS` and `Cslib.LTS.Bisimilarity`.

## Main results

- `ReactiveGraph.fromStar_eq`: exact unfolding identity for `from*` on arbitrary (finite or
  infinite) edge sets.
- `ReactiveGraph.fromStar_unique_of_finite`: uniqueness of the solution to the recursive `from*`
  equation on every finite active edge set.
- `ReactiveGraph.mem_fromStar_of_ne_iff_transGen`: exact graph-theoretic reachability
  characterization of `from*` via `Relation.TransGen`.
- `ReactiveGraph.updateActive_comm_iff_not_contradictory`: activation and deactivation commute at
  `(e, α)` if and only if `(e, α)` has no contradictory effect.
- `ReactiveGraph.behaviourallyEquiv_equivalence` and preservation of deadlocks and traces under
  bisimilarity.
-/

public section

namespace Papers.arxiv_2407_14705

universe u v w u' w'

/-- A multi-action reactive graph `M = (W, Act, E, →, ↠, →*, overline, w₀, α₀)`
(`def:Mar`, `main.tex:624-638`).

Ground edges are represented in `W × Act × W`, while activating and deactivating hyperedges are
subsets of `E × E`. The injective map `detail` assigns each edge identifier `e : E` either a
ground edge in `groundEdges` (`Sum.inl`) or a hyperedge in `onEdges ∪ offEdges` (`Sum.inr`).
The initial state `initState : W` automatically witnesses nonemptiness of `W`. -/
@[ext]
structure ReactiveGraph (W : Type u) (Act : Type v) (E : Type w) where
  /-- The set of ground edges `→ ⊆ W × Act × W`. -/
  groundEdges : Set (W × Act × W)
  /-- The set of activating hyperedges `↠ ⊆ E × E`. -/
  onEdges : Set (E × E)
  /-- The set of deactivating hyperedges `→* ⊆ E × E`. -/
  offEdges : Set (E × E)
  /-- Injective map `overline(·)` sending each edge identifier to its internal details. -/
  detail : E → (W × Act × W) ⊕ (E × E)
  /-- Injectivity of `detail`. -/
  detail_injective : Function.Injective detail
  /-- Every edge identifier maps into `groundEdges` or `onEdges ∪ offEdges`. -/
  detail_mem : ∀ e, match detail e with
    | Sum.inl g => g ∈ groundEdges
    | Sum.inr h => h ∈ onEdges ∪ offEdges
  /-- The initial state `w₀ ∈ W`. -/
  initState : W
  /-- The set of initially active edges `α₀ ⊆ E`. -/
  initActive : Set E

/-- A runtime configuration `⟨w, α⟩` of a reactive graph (`def:sem`, `main.tex:697-707`), pairing a
current state `w : W` with the current set of active edges `α : Set E`. -/
@[ext]
structure Config (W : Type u) (E : Type w) where
  /-- The current state. -/
  state : W
  /-- The set of currently active edges. -/
  active : Set E

namespace ReactiveGraph

variable {W : Type u} {Act : Type v} {E : Type w}

/-- Every multi-action reactive graph has a nonempty state space (`W ≠ ∅`). -/
theorem nonempty_states (M : ReactiveGraph W Act E) : Nonempty W :=
  ⟨M.initState⟩

/-- The initial configuration `⟨w₀, α₀⟩` of `M` (`def:sem`, `main.tex:698`). -/
def initConfig (M : ReactiveGraph W Act E) : Config W E :=
  ⟨M.initState, M.initActive⟩

@[simp]
theorem initConfig_state (M : ReactiveGraph W Act E) : M.initConfig.state = M.initState := by
  rfl

@[simp]
theorem initConfig_active (M : ReactiveGraph W Act E) : M.initConfig.active = M.initActive := by
  rfl

/-- `M.fromEdges eₛ` is the set `from(eₛ) = { e | ∃ eₜ, overline(e) = (eₛ, eₜ) }` of hyperedges
whose source is `eₛ` (`main.tex:663`). -/
def fromEdges (M : ReactiveGraph W Act E) (eₛ : E) : Set E :=
  { e | ∃ eₜ, M.detail e = Sum.inr (eₛ, eₜ) }

/-- Membership characterization for `fromEdges`. -/
theorem mem_fromEdges_iff (M : ReactiveGraph W Act E) (eₛ e : E) :
    e ∈ M.fromEdges eₛ ↔ ∃ eₜ, M.detail e = Sum.inr (eₛ, eₜ) :=
  Iff.rfl

/-- Ground edges never belong to `fromEdges`. -/
theorem not_mem_fromEdges_of_ground (M : ReactiveGraph W Act E) {eₛ e : E} {g : W × Act × W}
    (hg : M.detail e = Sum.inl g) : e ∉ M.fromEdges eₛ := by
  rintro ⟨eₜ, h⟩
  rw [hg] at h
  cases h

/-- Inductive definition of hyperedges triggered from `e` using active edges `α`, giving the least
fixed point of the recursive equation `from*(e, α) = ⋃_{r ∈ from(e) ∩ α} (from*(r, α \ {e}) ∪ {r})`
(`main.tex:665-669`) for arbitrary (possibly infinite) edge sets. -/
inductive TriggeredFrom (M : ReactiveGraph W Act E) : E → Set E → E → Prop where
  /-- An active hyperedge directly emanating from `e` is triggered. -/
  | base {e : E} {α : Set E} {r : E} :
      r ∈ M.fromEdges e → r ∈ α → TriggeredFrom M e α r
  /-- Any hyperedge triggered from an active outgoing hyperedge `r` of `e` (with `e` removed from
  the active set) is triggered from `e`. -/
  | step {e : E} {α : Set E} {r t : E} :
      r ∈ M.fromEdges e → r ∈ α → TriggeredFrom M r (α \ {e}) t → TriggeredFrom M e α t

/-- `M.fromStar e α` is the set `from*(e, α)` of all active hyperedges transitively triggered by
edge `e` under active set `α` (`main.tex:665-669`). -/
def fromStar (M : ReactiveGraph W Act E) (e : E) (α : Set E) : Set E :=
  { t | M.TriggeredFrom e α t }

/-- Membership characterization for `fromStar`. -/
theorem mem_fromStar_iff (M : ReactiveGraph W Act E) (e : E) (α : Set E) (t : E) :
    t ∈ M.fromStar e α ↔ M.TriggeredFrom e α t :=
  Iff.rfl

/-- Exact unfolding equation for `from*(e, α)` (`main.tex:665-669`), holding unconditionally for
all (finite or infinite) active sets `α`. -/
theorem fromStar_eq (M : ReactiveGraph W Act E) (e : E) (α : Set E) :
    M.fromStar e α = ⋃ r ∈ M.fromEdges e ∩ α, (M.fromStar r (α \ {e}) ∪ {r}) := by
  ext t
  simp only [mem_fromStar_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · intro h
    cases h with
    | base hfrom hmem => exact ⟨t, ⟨hfrom, hmem⟩, Or.inr rfl⟩
    | step hfrom hmem hrec => exact ⟨_, ⟨hfrom, hmem⟩, Or.inl hrec⟩
  · rintro ⟨r, ⟨hfrom, hmem⟩, hrec | rfl⟩
    · exact TriggeredFrom.step hfrom hmem hrec
    · exact TriggeredFrom.base hfrom hmem

/-- Every edge triggered in `from*(e, α)` is active (belongs to `α`). -/
theorem fromStar_subset_active (M : ReactiveGraph W Act E) (e : E) (α : Set E) :
    M.fromStar e α ⊆ α := by
  intro t ht
  induction ht with
  | base _ hmem => exact hmem
  | step _ _ _ ih => exact ih.1

/-- Ground edges are never triggered in `from*(e, α)`. -/
theorem not_mem_fromStar_of_ground (M : ReactiveGraph W Act E) {e t : E} {α : Set E}
    {g : W × Act × W} (hg : M.detail t = Sum.inl g) : t ∉ M.fromStar e α := by
  intro ht
  induction ht with
  | base hfrom _ => exact M.not_mem_fromEdges_of_ground hg hfrom
  | step _ _ _ ih => exact ih hg

/-- `from*(e, α)` is monotone in the active set `α`. -/
@[gcongr]
theorem fromStar_mono (M : ReactiveGraph W Act E) (e : E) {α β : Set E} (h : α ⊆ β) :
    M.fromStar e α ⊆ M.fromStar e β := by
  intro t ht
  induction ht generalizing β with
  | base hfrom hmem => exact TriggeredFrom.base hfrom (h hmem)
  | step hfrom hmem _ ih =>
    exact TriggeredFrom.step hfrom (h hmem) (ih (Set.sdiff_subset_sdiff_left h))

/-- No hyperedges are triggered when no edges are active. -/
@[simp]
theorem fromStar_empty (M : ReactiveGraph W Act E) (e : E) : M.fromStar e ∅ = ∅ :=
  Set.eq_empty_of_subset (M.fromStar_subset_active e ∅) rfl

/-- When no hyperedge starting at `e` has any outgoing hyperedge of its own, `from*(e, α)` is
simply `from(e) ∩ α`. -/
theorem fromStar_eq_fromEdges_inter_of_no_chain (M : ReactiveGraph W Act E) (e : E) (α : Set E)
    (hno : ∀ r ∈ M.fromEdges e, M.fromEdges r = ∅) :
    M.fromStar e α = M.fromEdges e ∩ α := by
  ext t
  constructor
  · intro ht
    cases ht with
    | base hfrom hmem => exact ⟨hfrom, hmem⟩
    | step hfrom _ hrec =>
      cases hrec with
      | base hr _ => rw [hno _ hfrom] at hr; exact False.elim hr
      | step hr _ _ => rw [hno _ hfrom] at hr; exact False.elim hr
  · rintro ⟨hfrom, hmem⟩
    exact TriggeredFrom.base hfrom hmem

/-- `e ∈ from*(e, α)` holds if and only if `e` is an active self-originating hyperedge. -/
theorem mem_fromStar_self_iff (M : ReactiveGraph W Act E) (e : E) (α : Set E) :
    e ∈ M.fromStar e α ↔ e ∈ M.fromEdges e ∩ α := by
  constructor
  · intro ht
    cases ht with
    | base hfrom hmem => exact ⟨hfrom, hmem⟩
    | step _ _ hrec =>
      have hmem := M.fromStar_subset_active _ _ hrec
      exact False.elim (hmem.2 rfl)
  · rintro ⟨hfrom, hmem⟩
    exact TriggeredFrom.base hfrom hmem

private lemma triggeredFrom_unique_aux (M : ReactiveGraph W Act E)
    (F : E → Set E → Set E) (α : Set E)
    (hF : ∀ e' β, β ⊆ α →
      F e' β = ⋃ r ∈ M.fromEdges e' ∩ β, (F r (β \ {e'}) ∪ {r})) :
    ∀ n : ℕ, ∀ s : Finset E, s.card = n → (s : Set E) ⊆ α →
      ∀ e : E, F e (s : Set E) = M.fromStar e (s : Set E) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs hsub e
    classical
    by_cases he : e ∈ s
    · rw [hF e (s : Set E) hsub, M.fromStar_eq e (s : Set E)]
      apply Set.iUnion₂_congr
      intro r hr
      have hcard : (s.erase e).card < n := by
        rw [← hs]
        exact Finset.card_erase_lt_of_mem he
      have hcoe : ((s.erase e : Finset E) : Set E) = (s : Set E) \ {e} := by
        ext x
        simp [and_comm]
      have hsub' : ((s.erase e : Finset E) : Set E) ⊆ α := by
        rw [hcoe]
        exact Set.sdiff_subset.trans hsub
      rw [← hcoe, ih (s.erase e).card hcard (s.erase e) rfl hsub' r]
    · have hdiff : (s : Set E) \ {e} = (s : Set E) := by
        ext x
        simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, and_iff_left_iff_imp]
        intro hx hxe
        exact he (hxe ▸ hx)
      rw [hF e (s : Set E) hsub, M.fromStar_eq e (s : Set E)]
      apply Set.iUnion₂_congr
      intro r hr
      rw [hdiff]
      have hrs : r ∈ s := hr.2
      have hFr : F r (s : Set E) = M.fromStar r (s : Set E) := by
        rw [hF r (s : Set E) hsub, M.fromStar_eq r (s : Set E)]
        apply Set.iUnion₂_congr
        intro r' _
        have hcard : (s.erase r).card < n := by
          rw [← hs]
          exact Finset.card_erase_lt_of_mem hrs
        have hcoe : ((s.erase r : Finset E) : Set E) = (s : Set E) \ {r} := by
          ext x
          simp [and_comm]
        have hsub' : ((s.erase r : Finset E) : Set E) ⊆ α := by
          rw [hcoe]
          exact Set.sdiff_subset.trans hsub
        rw [← hcoe, ih (s.erase r).card hcard (s.erase r) rfl hsub' r']
      rw [hFr]

/-- For every finite active set `α`, `fromStar` is the unique solution to the recursive equation of
Definition 2 (`main.tex:665-669`) on subsets of `α`. -/
theorem fromStar_unique_of_finite (M : ReactiveGraph W Act E) (α : Set E) (hfin : α.Finite)
    (F : E → Set E → Set E)
    (hF : ∀ e' β, β ⊆ α →
      F e' β = ⋃ r ∈ M.fromEdges e' ∩ β, (F r (β \ {e'}) ∪ {r}))
    (e : E) : F e α = M.fromStar e α := by
  have hcoe : (hfin.toFinset : Set E) = α := hfin.coe_toFinset
  rw [← hcoe]
  exact M.triggeredFrom_unique_aux F α hF hfin.toFinset.card hfin.toFinset rfl
    (by rw [hcoe]) e

/-- One-step active hyperedge relation `v ∈ from(u) ∧ v ∈ α`. -/
def ActiveHyperStep (M : ReactiveGraph W Act E) (α : Set E) (u v : E) : Prop :=
  v ∈ M.fromEdges u ∧ v ∈ α

/-- Every triggered edge in `from*(e, α)` is reachable from `e` in one or more active hyperedge
steps. -/
theorem transGen_activeHyperStep_of_mem_fromStar (M : ReactiveGraph W Act E) {e t : E} {α : Set E}
    (ht : t ∈ M.fromStar e α) : Relation.TransGen (M.ActiveHyperStep α) e t := by
  induction ht with
  | base hfrom hmem => exact Relation.TransGen.single ⟨hfrom, hmem⟩
  | @step e' α' r t' hfrom hmem _ ih =>
    have ih' : Relation.TransGen (M.ActiveHyperStep α') r t' :=
      Relation.TransGen.mono (fun _ _ (h : M.ActiveHyperStep (α' \ {e'}) _ _) => ⟨h.1, h.2.1⟩)
        r t' ih
    exact Relation.TransGen.head ⟨hfrom, hmem⟩ ih'

private inductive HyperWalk (M : ReactiveGraph W Act E) (α : Set E) : ℕ → E → E → Prop where
  | single {u v : E} : M.ActiveHyperStep α u v → HyperWalk M α 1 u v
  | cons {n : ℕ} {u v w : E} :
      M.ActiveHyperStep α u v → HyperWalk M α n v w → HyperWalk M α (n + 1) u w

private lemma hyperWalk_of_transGen {M : ReactiveGraph W Act E} {α : Set E} {u v : E}
    (h : Relation.TransGen (M.ActiveHyperStep α) u v) : ∃ n, HyperWalk M α n u v := by
  induction h with
  | single hstep => exact ⟨1, HyperWalk.single hstep⟩
  | tail _ hstep ih =>
    obtain ⟨n, hw⟩ := ih
    suffices ∀ m x y, HyperWalk M α m x y → M.ActiveHyperStep α y _ →
        ∃ k, HyperWalk M α k x _ from this n u _ hw hstep
    intro m x y hw'
    induction hw' with
    | single h1 => intro h2; exact ⟨2, HyperWalk.cons h1 (HyperWalk.single h2)⟩
    | cons h1 _ ihw =>
      intro h2
      obtain ⟨k, hk⟩ := ihw h2
      exact ⟨k + 1, HyperWalk.cons h1 hk⟩

private lemma hyperWalk_avoid_or_shorter {M : ReactiveGraph W Act E} {α : Set E} {e : E} :
    ∀ {n : ℕ} {u t : E}, HyperWalk M α n u t → t ≠ e →
      HyperWalk M (α \ {e}) n u t ∨ ∃ k < n, HyperWalk M α k e t := by
  intro n u t hw ht
  induction hw with
  | single hstep =>
    exact Or.inl (HyperWalk.single ⟨hstep.1, hstep.2, ht⟩)
  | @cons m x y z hxy hyz ih =>
    by_cases hye : y = e
    · subst hye
      exact Or.inr ⟨m, Nat.lt_succ_self m, hyz⟩
    · rcases ih ht with hyz' | ⟨k, hk, hke⟩
      · exact Or.inl (HyperWalk.cons ⟨hxy.1, hxy.2, hye⟩ hyz')
      · exact Or.inr ⟨k, Nat.lt_trans hk (Nat.lt_succ_self m), hke⟩

private lemma triggeredFrom_of_hyperWalk (M : ReactiveGraph W Act E) :
    ∀ n : ℕ, ∀ α : Set E, ∀ e t : E, t ≠ e → HyperWalk M α n e t → M.TriggeredFrom e α t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α e t hne hw
    cases hw with
    | single hstep =>
      exact TriggeredFrom.base hstep.1 hstep.2
    | @cons m _ r _ her hrt =>
      by_cases hrt_eq : r = t
      · subst hrt_eq
        exact TriggeredFrom.base her.1 her.2
      · rcases hyperWalk_avoid_or_shorter hrt hne with hrt' | ⟨k, hk, hke⟩
        · have htrig := ih m (Nat.lt_succ_self m) (α \ {e}) r t (Ne.symm hrt_eq) hrt'
          exact TriggeredFrom.step her.1 her.2 htrig
        · exact ih k (Nat.lt_trans hk (Nat.lt_succ_self m)) α e t hne hke

/-- For any `t ≠ e`, `t ∈ from*(e, α)` holds if and only if `t` is reachable from `e` in one or
more active hyperedge steps (`Relation.TransGen`). -/
theorem mem_fromStar_of_ne_iff_transGen (M : ReactiveGraph W Act E) {e t : E} {α : Set E}
    (hne : t ≠ e) :
    t ∈ M.fromStar e α ↔ Relation.TransGen (M.ActiveHyperStep α) e t := by
  constructor
  · exact M.transGen_activeHyperStep_of_mem_fromStar
  · intro h
    obtain ⟨n, hw⟩ := hyperWalk_of_transGen h
    exact M.triggeredFrom_of_hyperWalk n α e t hne hw

/-- `M.on e α` is the set `on(e, α)` of edges activated by executing edge `e` under active set `α`
(`main.tex:671-676`). -/
def on (M : ReactiveGraph W Act E) (e : E) (α : Set E) : Set E :=
  { eₜ | ∃ eₜᵣ ∈ M.fromStar e α, ∃ eₛ, M.detail eₜᵣ = Sum.inr (eₛ, eₜ) ∧ (eₛ, eₜ) ∈ M.onEdges }

/-- Membership characterization for `on`. -/
theorem mem_on_iff (M : ReactiveGraph W Act E) (e : E) (α : Set E) (eₜ : E) :
    eₜ ∈ M.on e α ↔
      ∃ eₜᵣ ∈ M.fromStar e α, ∃ eₛ, M.detail eₜᵣ = Sum.inr (eₛ, eₜ) ∧ (eₛ, eₜ) ∈ M.onEdges :=
  Iff.rfl

/-- `on(e, α)` is monotone in the active set `α`. -/
@[gcongr]
theorem on_mono (M : ReactiveGraph W Act E) (e : E) {α β : Set E} (h : α ⊆ β) :
    M.on e α ⊆ M.on e β := by
  rintro eₜ ⟨eₜᵣ, htr, eₛ, hdet, hon⟩
  exact ⟨eₜᵣ, M.fromStar_mono e h htr, eₛ, hdet, hon⟩

/-- No edges are activated when no edges are active. -/
@[simp]
theorem on_empty (M : ReactiveGraph W Act E) (e : E) : M.on e ∅ = ∅ := by
  ext eₜ
  simp [mem_on_iff]

/-- `M.off e α` is the set `off(e, α)` of edges deactivated by executing edge `e` under active set
`α` (`main.tex:678-683`). -/
def off (M : ReactiveGraph W Act E) (e : E) (α : Set E) : Set E :=
  { eₜ | ∃ eₜᵣ ∈ M.fromStar e α, ∃ eₛ, M.detail eₜᵣ = Sum.inr (eₛ, eₜ) ∧ (eₛ, eₜ) ∈ M.offEdges }

/-- Membership characterization for `off`. -/
theorem mem_off_iff (M : ReactiveGraph W Act E) (e : E) (α : Set E) (eₜ : E) :
    eₜ ∈ M.off e α ↔
      ∃ eₜᵣ ∈ M.fromStar e α, ∃ eₛ, M.detail eₜᵣ = Sum.inr (eₛ, eₜ) ∧ (eₛ, eₜ) ∈ M.offEdges :=
  Iff.rfl

/-- `off(e, α)` is monotone in the active set `α`. -/
@[gcongr]
theorem off_mono (M : ReactiveGraph W Act E) (e : E) {α β : Set E} (h : α ⊆ β) :
    M.off e α ⊆ M.off e β := by
  rintro eₜ ⟨eₜᵣ, htr, eₛ, hdet, hoff⟩
  exact ⟨eₜᵣ, M.fromStar_mono e h htr, eₛ, hdet, hoff⟩

/-- No edges are deactivated when no edges are active. -/
@[simp]
theorem off_empty (M : ReactiveGraph W Act E) (e : E) : M.off e ∅ = ∅ := by
  ext eₜ
  simp [mem_off_iff]

/-- The updated active edge set `(α ∪ on(e, α)) \ off(e, α)` produced by firing edge `e` from
active set `α` (`def:sem`, `main.tex:702-703`). -/
def updateActive (M : ReactiveGraph W Act E) (e : E) (α : Set E) : Set E :=
  (α ∪ M.on e α) \ M.off e α

/-- Membership characterization for `updateActive`. -/
theorem mem_updateActive_iff (M : ReactiveGraph W Act E) (e : E) (α : Set E) (e' : E) :
    e' ∈ M.updateActive e α ↔ (e' ∈ α ∨ e' ∈ M.on e α) ∧ e' ∉ M.off e α :=
  Iff.rfl

/-- Deactivation takes precedence over activation in `updateActive` (`main.tex:711`). -/
theorem not_mem_updateActive_of_mem_off (M : ReactiveGraph W Act E) {e e' : E} {α : Set E}
    (hoff : e' ∈ M.off e α) : e' ∉ M.updateActive e α :=
  fun h => h.2 hoff

/-- Single-step operational semantics `⟨w, α⟩ --a-->_M ⟨w', α'⟩` (`def:sem`, `main.tex:697-707`). -/
def Step (M : ReactiveGraph W Act E) (c : Config W E) (a : Act) (c' : Config W E) : Prop :=
  ∃ e ∈ c.active,
    M.detail e = Sum.inl (c.state, a, c'.state) ∧ c'.active = M.updateActive e c.active

/-- Characterization of a single operational step of `M`. -/
theorem step_iff (M : ReactiveGraph W Act E) (c : Config W E) (a : Act) (c' : Config W E) :
    M.Step c a c' ↔
      ∃ e ∈ c.active,
        M.detail e = Sum.inl (c.state, a, c'.state) ∧ c'.active = M.updateActive e c.active :=
  Iff.rfl

/-- Constructor lemma for `Step`. -/
theorem step_of_mem (M : ReactiveGraph W Act E) {c : Config W E} {a : Act} {w' : W} {e : E}
    (hact : e ∈ c.active) (hdet : M.detail e = Sum.inl (c.state, a, w')) :
    M.Step c a ⟨w', M.updateActive e c.active⟩ :=
  ⟨e, hact, hdet, rfl⟩

/-- The labelled transition system induced by a reactive graph `M` (`def:sem`, `main.tex:716`),
reusing the canonical `Cslib.LTS` carrier. -/
def toLTS (M : ReactiveGraph W Act E) : Cslib.LTS (Config W E) Act where
  Tr := M.Step

/-- Transitions in `M.toLTS` coincide definitionally with `M.Step`. -/
@[simp]
theorem toLTS_tr_iff (M : ReactiveGraph W Act E) (c : Config W E) (a : Act) (c' : Config W E) :
    M.toLTS.Tr c a c' ↔ M.Step c a c' :=
  Iff.rfl

/-- The unlabelled transition relation `→_M = ⋃ { →^a_M | a ∈ Act }` (`main.tex:716`) matches
`Cslib.LTS.UnlabelledTr`. -/
theorem unlabelledTr_iff (M : ReactiveGraph W Act E) (c c' : Config W E) :
    M.toLTS.UnlabelledTr c c' ↔ ∃ a, M.Step c a c' :=
  Iff.rfl

/-! ### Relevant properties of reactive graphs (`main.tex:715-747`) -/

/-- A configuration `c` is a deadlock if it has no outgoing transitions in `M.toLTS`
(`main.tex:721-724`), directly reusing `Cslib.LTS.IsTerminal`. -/
def IsDeadlock (M : ReactiveGraph W Act E) (c : Config W E) : Prop :=
  M.toLTS.IsTerminal c

/-- Characterization of `IsDeadlock` via `Cslib.LTS.IsTerminal`. -/
theorem isDeadlock_iff (M : ReactiveGraph W Act E) (c : Config W E) :
    M.IsDeadlock c ↔ M.toLTS.IsTerminal c :=
  Iff.rfl

/-- Characterization of a deadlock configuration via absence of active outgoing ground edges. -/
theorem isDeadlock_iff_no_active_ground (M : ReactiveGraph W Act E) (c : Config W E) :
    M.IsDeadlock c ↔ ∀ e ∈ c.active, ∀ a w', M.detail e ≠ Sum.inl (c.state, a, w') := by
  constructor
  · intro h e hact a w' hdet
    exact h a ⟨w', M.updateActive e c.active⟩ ⟨e, hact, hdet, rfl⟩
  · rintro h a c' ⟨e, hact, hdet, _⟩
    exact h e hact a c'.state hdet

/-- `M` has a deadlock if some configuration reachable from `M.initConfig` is a deadlock
(`main.tex:723-724`). -/
def HasDeadlock (M : ReactiveGraph W Act E) : Prop :=
  ∃ c, M.toLTS.CanReach M.initConfig c ∧ M.IsDeadlock c

/-- Characterization of `HasDeadlock`. -/
theorem hasDeadlock_iff (M : ReactiveGraph W Act E) :
    M.HasDeadlock ↔ ∃ c, M.toLTS.CanReach M.initConfig c ∧ M.IsDeadlock c :=
  Iff.rfl

/-- A state `w : W` is reachable if some configuration with state `w` is reachable from
`M.initConfig` (`main.tex:727-728`). -/
def IsReachableState (M : ReactiveGraph W Act E) (w : W) : Prop :=
  ∃ α, M.toLTS.CanReach M.initConfig ⟨w, α⟩

/-- Characterization of `IsReachableState`. -/
theorem isReachableState_iff (M : ReactiveGraph W Act E) (w : W) :
    M.IsReachableState w ↔ ∃ α, M.toLTS.CanReach M.initConfig ⟨w, α⟩ :=
  Iff.rfl

/-- A state `w : W` is unreachable if no configuration with state `w` is reachable from
`M.initConfig` (`main.tex:727-728`). -/
def IsUnreachableState (M : ReactiveGraph W Act E) (w : W) : Prop :=
  ¬ M.IsReachableState w

/-- Characterization of `IsUnreachableState`. -/
theorem isUnreachableState_iff (M : ReactiveGraph W Act E) (w : W) :
    M.IsUnreachableState w ↔ ¬ M.IsReachableState w :=
  Iff.rfl

/-- The initial state `M.initState` is always reachable. -/
theorem initState_isReachable (M : ReactiveGraph W Act E) : M.IsReachableState M.initState :=
  ⟨M.initActive, Cslib.LTS.CanReach.refl M.toLTS M.initConfig⟩

/-- Two configurations of `M` are behaviourally equivalent if they are strongly bisimilar in
`M.toLTS` (`main.tex:731-732`), reusing `Cslib.LTS.HomBisimilarity`. -/
def BehaviourallyEquiv (M : ReactiveGraph W Act E) (c₁ c₂ : Config W E) : Prop :=
  Cslib.LTS.HomBisimilarity M.toLTS c₁ c₂

/-- Characterization of `BehaviourallyEquiv` via `Cslib.LTS.HomBisimilarity`. -/
theorem behaviourallyEquiv_iff (M : ReactiveGraph W Act E) (c₁ c₂ : Config W E) :
    M.BehaviourallyEquiv c₁ c₂ ↔ Cslib.LTS.HomBisimilarity M.toLTS c₁ c₂ :=
  Iff.rfl

/-- Behavioural equivalence on configurations of `M` is an equivalence relation. -/
theorem behaviourallyEquiv_equivalence (M : ReactiveGraph W Act E) :
    Equivalence M.BehaviourallyEquiv :=
  Cslib.LTS.HomBisimilarity.eqv

/-- Behaviourally equivalent configurations have identical deadlock status. -/
theorem BehaviourallyEquiv.isDeadlock_iff (M : ReactiveGraph W Act E) {c₁ c₂ : Config W E}
    (h : M.BehaviourallyEquiv c₁ c₂) : M.IsDeadlock c₁ ↔ M.IsDeadlock c₂ := by
  constructor
  · intro hd a c₂' htr₂
    obtain ⟨c₁', htr₁, _⟩ := Cslib.LTS.Bisimilarity.follow_snd h htr₂
    exact hd a c₁' htr₁
  · intro hd a c₁' htr₁
    obtain ⟨c₂', htr₂, _⟩ := Cslib.LTS.Bisimilarity.follow_fst h htr₁
    exact hd a c₂' htr₂

/-- Behaviourally equivalent configurations are trace-equivalent in `M.toLTS`. -/
theorem BehaviourallyEquiv.traceEq (M : ReactiveGraph W Act E) {c₁ c₂ : Config W E}
    (h : M.BehaviourallyEquiv c₁ c₂) : Cslib.LTS.HomTraceEq M.toLTS c₁ c₂ := by
  obtain ⟨r, hrel, hbis⟩ := h
  exact hbis.traceEq hrel

/-- Two reactive graphs over the same action alphabet `Act` are behaviourally equivalent if their
initial configurations are strongly bisimilar (`main.tex:731-732, 926-927`), reusing
`Cslib.LTS.Bisimilarity`. -/
def BehaviourallyEquivGraphs {W₁ : Type u} {E₁ : Type w} {W₂ : Type u'} {E₂ : Type w'}
    {Act : Type v} (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂) : Prop :=
  Cslib.LTS.Bisimilarity M₁.toLTS M₂.toLTS M₁.initConfig M₂.initConfig

/-- Characterization of `BehaviourallyEquivGraphs` via `Cslib.LTS.Bisimilarity`. -/
theorem behaviourallyEquivGraphs_iff {W₁ : Type u} {E₁ : Type w} {W₂ : Type u'} {E₂ : Type w'}
    {Act : Type v} (M₁ : ReactiveGraph W₁ Act E₁) (M₂ : ReactiveGraph W₂ Act E₂) :
    BehaviourallyEquivGraphs M₁ M₂ ↔
      Cslib.LTS.Bisimilarity M₁.toLTS M₂.toLTS M₁.initConfig M₂.initConfig :=
  Iff.rfl

/-- Behavioural equivalence of reactive graphs is reflexive. -/
theorem behaviourallyEquivGraphs_refl (M : ReactiveGraph W Act E) :
    BehaviourallyEquivGraphs M M :=
  Cslib.LTS.HomBisimilarity.refl M.initConfig

/-- Behavioural equivalence of reactive graphs is symmetric. -/
theorem behaviourallyEquivGraphs_symm {W₁ : Type u} {E₁ : Type w} {W₂ : Type u'} {E₂ : Type w'}
    {M₁ : ReactiveGraph W₁ Act E₁} {M₂ : ReactiveGraph W₂ Act E₂}
    (h : BehaviourallyEquivGraphs M₁ M₂) : BehaviourallyEquivGraphs M₂ M₁ :=
  Cslib.LTS.Bisimilarity.symm h

/-- Behavioural equivalence of reactive graphs is transitive. -/
theorem behaviourallyEquivGraphs_trans {W₁ W₂ W₃ E₁ E₂ E₃ : Type*}
    {M₁ : ReactiveGraph W₁ Act E₁} {M₂ : ReactiveGraph W₂ Act E₂} {M₃ : ReactiveGraph W₃ Act E₃}
    (h₁₂ : BehaviourallyEquivGraphs M₁ M₂) (h₂₃ : BehaviourallyEquivGraphs M₂ M₃) :
    BehaviourallyEquivGraphs M₁ M₃ :=
  Cslib.LTS.Bisimilarity.trans h₁₂ h₂₃

/-- Firing edge `e` at active set `α` produces a contradictory effect when some edge is both
activated and deactivated (`main.tex:738-740`). -/
def HasContradictoryEffectAt (M : ReactiveGraph W Act E) (e : E) (α : Set E) : Prop :=
  (M.on e α ∩ M.off e α).Nonempty

/-- Characterization of `HasContradictoryEffectAt`. -/
theorem hasContradictoryEffectAt_iff (M : ReactiveGraph W Act E) (e : E) (α : Set E) :
    M.HasContradictoryEffectAt e α ↔ (M.on e α ∩ M.off e α).Nonempty :=
  Iff.rfl

/-- `M` has a reachable contradictory effect if some firing of an active ground edge at a reachable
configuration triggers both activation and deactivation of the same edge (`main.tex:738-740`). -/
def HasReachableContradictoryEffect (M : ReactiveGraph W Act E) : Prop :=
  ∃ c e a w',
    M.toLTS.CanReach M.initConfig c ∧
    e ∈ c.active ∧
    M.detail e = Sum.inl (c.state, a, w') ∧
    M.HasContradictoryEffectAt e c.active

/-- Characterization of `HasReachableContradictoryEffect`. -/
theorem hasReachableContradictoryEffect_iff (M : ReactiveGraph W Act E) :
    M.HasReachableContradictoryEffect ↔
      ∃ c e a w',
        M.toLTS.CanReach M.initConfig c ∧
        e ∈ c.active ∧
        M.detail e = Sum.inl (c.state, a, w') ∧
        M.HasContradictoryEffectAt e c.active :=
  Iff.rfl

/-- Applying deactivation after activation agrees with applying activation after deactivation if
and only if `(e, α)` has no contradictory effect (`main.tex:711, 738-740`). -/
theorem updateActive_comm_iff_not_contradictory (M : ReactiveGraph W Act E) (e : E) (α : Set E) :
    M.updateActive e α = (α \ M.off e α) ∪ M.on e α ↔ ¬ M.HasContradictoryEffectAt e α := by
  constructor
  · intro heq ⟨x, hxon, hxoff⟩
    have hx : x ∈ (α \ M.off e α) ∪ M.on e α := Or.inr hxon
    rw [← heq] at hx
    exact hx.2 hxoff
  · intro hno
    ext x
    simp only [mem_updateActive_iff, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨hxα | hxon, hxoff⟩
      · exact Or.inl ⟨hxα, hxoff⟩
      · exact Or.inr hxon
    · rintro (⟨hxα, hxoff⟩ | hxon)
      · exact ⟨Or.inl hxα, hxoff⟩
      · refine ⟨Or.inr hxon, fun hxoff => hno ⟨x, hxon, hxoff⟩⟩

/-- An edge `e : E` (ground edge or hyperedge) is reachable (firable) in `M` if at some reachable
configuration `c` some active ground edge `e_g` can fire such that either `e = e_g` or `e` is
triggered in `from*(e_g, c.active)` (`main.tex:744-745`). -/
def IsReachableEdge (M : ReactiveGraph W Act E) (e : E) : Prop :=
  ∃ c e_g a w',
    M.toLTS.CanReach M.initConfig c ∧
    e_g ∈ c.active ∧
    M.detail e_g = Sum.inl (c.state, a, w') ∧
    (e = e_g ∨ e ∈ M.fromStar e_g c.active)

/-- Characterization of `IsReachableEdge`. -/
theorem isReachableEdge_iff (M : ReactiveGraph W Act E) (e : E) :
    M.IsReachableEdge e ↔
      ∃ c e_g a w',
        M.toLTS.CanReach M.initConfig c ∧
        e_g ∈ c.active ∧
        M.detail e_g = Sum.inl (c.state, a, w') ∧
        (e = e_g ∨ e ∈ M.fromStar e_g c.active) :=
  Iff.rfl

/-- An edge `e : E` is unreachable if it can never be fired or triggered from `M.initConfig`
(`main.tex:744-745`). -/
def IsUnreachableEdge (M : ReactiveGraph W Act E) (e : E) : Prop :=
  ¬ M.IsReachableEdge e

/-- Characterization of `IsUnreachableEdge`. -/
theorem isUnreachableEdge_iff (M : ReactiveGraph W Act E) (e : E) :
    M.IsUnreachableEdge e ↔ ¬ M.IsReachableEdge e :=
  Iff.rfl

/-- A ground edge `e` with `detail e = inl (w, a, w')` is reachable if and only if some reachable
configuration at state `w` keeps `e` active. -/
theorem isReachableEdge_of_ground_iff (M : ReactiveGraph W Act E) {e : E} {w w' : W} {a : Act}
    (hdet : M.detail e = Sum.inl (w, a, w')) :
    M.IsReachableEdge e ↔ ∃ α, M.toLTS.CanReach M.initConfig ⟨w, α⟩ ∧ e ∈ α := by
  constructor
  · rintro ⟨c, e_g, a', w'', hreach, hact, hdet_g, rfl | htrig⟩
    · rw [hdet] at hdet_g
      injection hdet_g with htuple
      injection htuple with hw _
      subst hw
      exact ⟨c.active, hreach, hact⟩
    · exact False.elim (M.not_mem_fromStar_of_ground hdet htrig)
  · rintro ⟨α, hreach, hact⟩
    exact ⟨⟨w, α⟩, e, a, w', hreach, hact, hdet, Or.inl rfl⟩

/-- A hyperedge `e` with `detail e = inr h` is reachable if and only if some firable ground edge at
a reachable configuration triggers `e` in `from*`. -/
theorem isReachableEdge_of_hyper_iff (M : ReactiveGraph W Act E) {e : E} {h : E × E}
    (hdet : M.detail e = Sum.inr h) :
    M.IsReachableEdge e ↔
      ∃ c e_g a w',
        M.toLTS.CanReach M.initConfig c ∧
        e_g ∈ c.active ∧
        M.detail e_g = Sum.inl (c.state, a, w') ∧
        e ∈ M.fromStar e_g c.active := by
  constructor
  · rintro ⟨c, e_g, a, w', hreach, hact, hdet_g, rfl | htrig⟩
    · rw [hdet] at hdet_g
      cases hdet_g
    · exact ⟨c, e_g, a, w', hreach, hact, hdet_g, htrig⟩
  · rintro ⟨c, e_g, a, w', hreach, hact, hdet_g, htrig⟩
    exact ⟨c, e_g, a, w', hreach, hact, hdet_g, Or.inr htrig⟩

/-- Non-vacuity witness for multi-step hyperedge traversal (`TriggeredFrom.step`) and reachable
contradictory effects (`HasReachableContradictoryEffect`) with disjoint `onEdges` and `offEdges`:
a 2-state reactive graph whose ground edge `e₀` triggers an activating hyperedge `h₁ = (e₀, e₀)`
which in turn triggers a deactivating hyperedge `h₂ = (h₁, e₀)`, causing `e₀ ∈ on ∩ off` and
strictly distinguishing deactivation precedence from activation precedence (`main.tex:711, 738`).
-/
theorem exists_multiHop_contradictory_effect :
    ∃ (M : ReactiveGraph Bool Unit (Fin 3)),
      Disjoint M.onEdges M.offEdges ∧
      M.HasReachableContradictoryEffect ∧
      M.updateActive 0 M.initActive ≠
        (M.initActive \ M.off 0 M.initActive) ∪ M.on 0 M.initActive := by
  let det : Fin 3 → (Bool × Unit × Bool) ⊕ (Fin 3 × Fin 3)
    | ⟨0, _⟩ => Sum.inl (false, (), true)
    | ⟨1, _⟩ => Sum.inr (0, 0)
    | ⟨2, _⟩ => Sum.inr (1, 0)
  let detInv : (Bool × Unit × Bool) ⊕ (Fin 3 × Fin 3) → Fin 3
    | Sum.inl _ => 0
    | Sum.inr (⟨0, _⟩, _) => 1
    | _ => 2
  let M : ReactiveGraph Bool Unit (Fin 3) :=
    { groundEdges := {(false, (), true)}
      onEdges := {(0, 0)}
      offEdges := {(1, 0)}
      detail := det
      detail_injective := Function.LeftInverse.injective (g := detInv) (by
        rintro ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl)
      detail_mem := by
        rintro ⟨i, hi⟩
        match i, hi with
        | 0, _ => simp [det]
        | 1, _ => simp [det]
        | 2, _ => simp [det]
      initState := false
      initActive := Set.univ }
  have h1_from : (1 : Fin 3) ∈ M.fromEdges 0 := ⟨0, rfl⟩
  have h2_from : (2 : Fin 3) ∈ M.fromEdges 1 := ⟨0, rfl⟩
  have h1_star : (1 : Fin 3) ∈ M.fromStar 0 M.initActive :=
    TriggeredFrom.base h1_from trivial
  have h2_star : (2 : Fin 3) ∈ M.fromStar 0 M.initActive :=
    TriggeredFrom.step h1_from trivial
      (TriggeredFrom.base h2_from ⟨trivial, by decide⟩)
  have h0_on : (0 : Fin 3) ∈ M.on 0 M.initActive :=
    ⟨1, h1_star, 0, rfl, rfl⟩
  have h0_off : (0 : Fin 3) ∈ M.off 0 M.initActive :=
    ⟨2, h2_star, 1, rfl, rfl⟩
  have hcon : M.HasContradictoryEffectAt 0 M.initActive := ⟨0, h0_on, h0_off⟩
  refine ⟨M, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro p hp1 hp2
    simp only [M, Set.mem_singleton_iff] at hp1 hp2
    rw [hp1] at hp2
    exact absurd (congrArg Prod.fst hp2) (by decide)
  · exact ⟨M.initConfig, 0, (), true, Cslib.LTS.CanReach.refl _ _, trivial, rfl, hcon⟩
  · intro heq
    exact ((M.updateActive_comm_iff_not_contradictory 0 M.initActive).mp heq) hcon

end ReactiveGraph

end Papers.arxiv_2407_14705
