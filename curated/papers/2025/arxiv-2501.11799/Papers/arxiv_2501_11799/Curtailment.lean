module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Joyce, "Policy-Adaptable Methods For
   Resolving Normative Conflicts Through Argumentation and Graph Colouring", arXiv:2501.11799
   (v1), https://arxiv.org/abs/2501.11799v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2501_11799.ColourResolve
public import Papers.arxiv_2501_11799.CompleteExtension

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Norm Curtailment, `ColourCurtail`, `ColourCurtailComplete`, and Cubic Complexity

This module formalizes semantic norm curtailment, `ColourCurtail`,
`ColourCurtailComplete`, their relative performance analysis, and the worst-case
`\mathcal{O}(n^3)` loop-complexity bound from `arXiv:2501.11799v1`
(Sections 4.4–4.5), proved under standard Lean axioms:

- **Colour preference schedules & scope curtailment**: total preorder `colourPrefLe`, descending
  colour schedules
  `IsDescendingColourSchedule` (`exists_isDescendingColourSchedule`, head maximality), context
  curtailment `curtailScope` and `curtailScopeAgainst` (order-independence, active conflict-edge
  elimination via `activeConflictGraph`), and the `[9, 17]` vs `[12, 13]` timeline theorems.
- **`ColourCurtail`**: `colourCurtailStep` and `colourCurtailRun`,
  first-iteration equivalence with `colourResolve` (uncurtailed), invariant conflict elimination at
  every step, and full norm admission `Finset.univ`.
- **`ColourCurtailComplete`**: proper-colouring-preserving
  completion `curtailCompleteColoring`, `colourCurtailCompleteStep`, `colourCurtailCompleteRun`,
  first-iteration complete-extension theorem (admitted uncurtailed), full norm admission as a
  superset of a complete extension, and pairwise conflict-free curtailed scopes.
- **Relative algorithm performance & promotion analysis**: inclusion hierarchy across
  `colourResolve`,
  `curtailResolveComplete`, `colourCurtailRun`, and `colourCurtailCompleteRun`; exact conservation
  `∑ v, #(curtailedBy v) = #G.edgeFinset` in both curtailment algorithms; sharp promotion
  monotonicity when no later neighbour is promoted ahead; and the explicit `6`-vertex counterexample
  (`exists_promoted_vertex_more_curtailed_colourCurtailComplete`) showing that an earlier-admitted
  promoted norm can be curtailed with respect to strictly more norms (`2 > 1`).
- **Cubic time complexity**: nested-loop step counter
  `colourCurtailCompleteLoopSteps`, explicit `2 * (Fintype.card V) ^ 3` bound, and asymptotic
  `worstCaseCurtailCompleteSteps =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ 3`.
-/

public section
namespace Papers.arxiv_2501_11799
open Finset SimpleGraph Digraph Asymptotics

/-! ### 1. Colour Preference Schedules, Scope Curtailment, and Timeline Example -/

section PreferenceAndCurtailment
variable {V α S : Type*}

/-- Heuristic-induced weak preference relation `c₁ ⪰ c₂` (`h G φ c₂ ≤ h G φ c₁`) on colours. -/
@[expose] def colourPrefLe (G : SimpleGraph V) (φ : V → α) (h : ColourHeuristic V α)
    (c₁ c₂ : α) : Prop := h G φ c₂ ≤ h G φ c₁
lemma colourPrefLe_def (G : SimpleGraph V) (φ : V → α) (h : ColourHeuristic V α) (c₁ c₂ : α) :
    colourPrefLe G φ h c₁ c₂ = (h G φ c₂ ≤ h G φ c₁) := rfl
@[simp, grind =] theorem colourPrefLe_iff {G : SimpleGraph V} {φ : V → α}
    {h : ColourHeuristic V α} {c₁ c₂ : α} : colourPrefLe G φ h c₁ c₂ ↔ h G φ c₂ ≤ h G φ c₁ := .rfl
theorem colourPrefLe_refl (G : SimpleGraph V) (φ : V → α) (h : ColourHeuristic V α) (c : α) :
    colourPrefLe G φ h c c := le_rfl
theorem colourPrefLe_trans {G : SimpleGraph V} {φ : V → α} {h : ColourHeuristic V α} {c₁ c₂ c₃ : α}
    (h₁₂ : colourPrefLe G φ h c₁ c₂) (h₂₃ : colourPrefLe G φ h c₂ c₃) :
    colourPrefLe G φ h c₁ c₃ := h₂₃.trans h₁₂
theorem colourPrefLe_total (G : SimpleGraph V) (φ : V → α) (h : ColourHeuristic V α) (c₁ c₂ : α) :
    colourPrefLe G φ h c₁ c₂ ∨ colourPrefLe G φ h c₂ c₁ := le_total (h G φ c₂) (h G φ c₁)

/-- A duplicate-free enumeration `schedule` of `palette` ordered in descending heuristic value. -/
@[expose] def IsDescendingColourSchedule (G : SimpleGraph V) (φ : V → α) (h : ColourHeuristic V α)
    (palette : Finset α) (schedule : List α) : Prop :=
  schedule.Nodup ∧ (∀ c : α, c ∈ schedule ↔ c ∈ palette) ∧ schedule.Pairwise (colourPrefLe G φ h)
lemma isDescendingColourSchedule_def (G : SimpleGraph V) (φ : V → α) (h : ColourHeuristic V α)
    (palette : Finset α) (schedule : List α) : IsDescendingColourSchedule G φ h palette schedule =
      (schedule.Nodup ∧ (∀ c : α, c ∈ schedule ↔ c ∈ palette) ∧
        schedule.Pairwise (colourPrefLe G φ h)) := rfl
@[simp, grind =] theorem isDescendingColourSchedule_iff {G : SimpleGraph V} {φ : V → α}
    {h : ColourHeuristic V α} {palette : Finset α} {schedule : List α} :
    IsDescendingColourSchedule G φ h palette schedule ↔ schedule.Nodup ∧
      (∀ c : α, c ∈ schedule ↔ c ∈ palette) ∧ schedule.Pairwise (colourPrefLe G φ h) := .rfl
theorem isDescendingColourSchedule_iff_toFinset [DecidableEq α] {G : SimpleGraph V} {φ : V → α}
    {h : ColourHeuristic V α} {palette : Finset α} {schedule : List α} :
    IsDescendingColourSchedule G φ h palette schedule ↔
      schedule.Nodup ∧ schedule.toFinset = palette ∧ schedule.Pairwise (colourPrefLe G φ h) := by
  simp only [isDescendingColourSchedule_iff, Finset.ext_iff, List.mem_toFinset]

theorem IsDescendingColourSchedule.nodup {G : SimpleGraph V} {φ : V → α} {h : ColourHeuristic V α}
    {palette : Finset α} {schedule : List α}
    (hs : IsDescendingColourSchedule G φ h palette schedule) : schedule.Nodup := hs.1
theorem IsDescendingColourSchedule.mem_iff {G : SimpleGraph V} {φ : V → α}
    {h : ColourHeuristic V α} {palette : Finset α} {schedule : List α}
    (hs : IsDescendingColourSchedule G φ h palette schedule) {c : α} :
    c ∈ schedule ↔ c ∈ palette := hs.2.1 c
theorem IsDescendingColourSchedule.pairwise {G : SimpleGraph V} {φ : V → α}
    {h : ColourHeuristic V α} {palette : Finset α} {schedule : List α}
    (hs : IsDescendingColourSchedule G φ h palette schedule) :
    schedule.Pairwise (colourPrefLe G φ h) := hs.2.2
theorem IsDescendingColourSchedule.length_eq_card {G : SimpleGraph V} {φ : V → α}
    {h : ColourHeuristic V α} {palette : Finset α} {schedule : List α}
    (hs : IsDescendingColourSchedule G φ h palette schedule) : schedule.length = #palette := by
  classical
  rw [← (isDescendingColourSchedule_iff_toFinset.mp hs).2.1, List.toFinset_card_of_nodup hs.nodup]

/-- Every finite colour `palette` admits a descending heuristic schedule. -/
theorem exists_isDescendingColourSchedule (G : SimpleGraph V) (φ : V → α) (h : ColourHeuristic V α)
    (palette : Finset α) :
    ∃ schedule : List α, IsDescendingColourSchedule G φ h palette schedule := by
  classical
  induction palette using Finset.strongInduction with
  | H pal ih =>
    by_cases hne : pal.Nonempty
    · obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image pal (fun c ↦ h G φ c) hne
      obtain ⟨rest, hnd, hmem, hpair⟩ := ih (pal.erase c₀) (Finset.erase_ssubset hc₀)
      refine ⟨c₀ :: rest, List.nodup_cons.mpr ⟨fun h ↦ (Finset.mem_erase.mp ((hmem c₀).mp h)).1 rfl,
        hnd⟩, fun c ↦ ?_, List.pairwise_cons.mpr ⟨fun c hc ↦
          hmax c (Finset.erase_subset c₀ pal ((hmem c).mp hc)), hpair⟩⟩
      simp only [List.mem_cons, hmem, Finset.mem_erase]
      exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ hc₀) And.right,
        fun hc ↦ if heq : c = c₀ then .inl heq else .inr ⟨heq, hc⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨[], List.nodup_nil, fun _ ↦ by simp, List.Pairwise.nil⟩

/-- The head of any nonempty descending heuristic schedule is a maximising colour on `palette`. -/
theorem IsDescendingColourSchedule.isMaximisingColour_head {G : SimpleGraph V} {C : G.Coloring α}
    {h : ColourHeuristic V α} {palette : Finset α} {c₁ : α} {rest : List α}
    (hs : IsDescendingColourSchedule G C h palette (c₁ :: rest)) :
    IsMaximisingColour G C h palette c₁ :=
  isMaximisingColour_iff.mpr ⟨hs.mem_iff.mp List.mem_cons_self, fun c hc ↦
    (List.mem_cons.mp (hs.mem_iff.mpr hc)).elim (fun heq ↦ heq ▸ le_rfl)
      ((List.pairwise_cons.mp hs.pairwise).1 c)⟩

/-- When `c₀` strictly dominates all other colours in `palette`, every descending schedule begins
with `c₀ = bestColour G C h hne`. -/
theorem IsDescendingColourSchedule.head_eq_bestColour_of_strict_max {G : SimpleGraph V}
    {C : G.Coloring α} {h : ColourHeuristic V α} {palette : Finset α} (hne : palette.Nonempty)
    {c₀ c₁ : α} {rest : List α} (hc₀ : c₀ ∈ palette)
    (hstrict : ∀ c ∈ palette, c ≠ c₀ → h G C c < h G C c₀)
    (hs : IsDescendingColourSchedule G C h palette (c₁ :: rest)) : c₁ = bestColour G C h hne := by
  have hmax := hs.isMaximisingColour_head
  have hc₁ : c₁ = c₀ := by_contra fun hne₁ ↦ (hstrict c₁ hmax.1 hne₁).not_ge (hmax.2 c₀ hc₀)
  rw [hc₁, bestColour_eq_of_strict_max hne hc₀ hstrict]

/-- Single-norm context-domain curtailment of `D₁` with respect to a higher-priority scope `D₂`. -/
@[expose] def curtailScope (D₁ D₂ : Set S) : Set S := D₁ \ D₂
lemma curtailScope_def (D₁ D₂ : Set S) : curtailScope D₁ D₂ = D₁ \ D₂ := rfl
@[simp, grind =] theorem mem_curtailScope_iff {D₁ D₂ : Set S} {x : S} :
    x ∈ curtailScope D₁ D₂ ↔ x ∈ D₁ ∧ x ∉ D₂ := .rfl
@[simp] theorem curtailScope_empty_right (D : Set S) : curtailScope D ∅ = D := Set.sdiff_empty
@[simp] theorem curtailScope_self (D : Set S) : curtailScope D D = ∅ := Set.sdiff_self
theorem curtailScope_curtailScope (D D₁ D₂ : Set S) :
    curtailScope (curtailScope D D₁) D₂ = D \ (D₁ ∪ D₂) := Set.sdiff_sdiff
theorem curtailScope_comm (D D₁ D₂ : Set S) :
    curtailScope (curtailScope D D₁) D₂ = curtailScope (curtailScope D D₂) D₁ := by
  ext; simp [and_right_comm]
theorem disjoint_curtailScope_right (D₁ D₂ : Set S) : Disjoint (curtailScope D₁ D₂) D₂ :=
  Set.disjoint_sdiff_left

/-- Iterated curtailment of norm `v`'s scope against a finite set `W` of higher-priority norms. -/
@[expose] def curtailScopeAgainst (scope : V → Set S) (W : Finset V) (v : V) : Set S :=
  scope v \ ⋃ w ∈ W, scope w
lemma curtailScopeAgainst_def (scope : V → Set S) (W : Finset V) (v : V) :
    curtailScopeAgainst scope W v = scope v \ ⋃ w ∈ W, scope w := rfl
@[simp, grind =] theorem mem_curtailScopeAgainst_iff {scope : V → Set S} {W : Finset V} {v : V}
    {x : S} : x ∈ curtailScopeAgainst scope W v ↔ x ∈ scope v ∧ ∀ w ∈ W, x ∉ scope w := by
  simp [curtailScopeAgainst]
@[simp] theorem curtailScopeAgainst_empty (scope : V → Set S) (v : V) :
    curtailScopeAgainst scope ∅ v = scope v := by simp [curtailScopeAgainst]
theorem curtailScopeAgainst_subset (scope : V → Set S) (W : Finset V) (v : V) :
    curtailScopeAgainst scope W v ⊆ scope v := Set.sdiff_subset
theorem curtailScopeAgainst_anti (scope : V → Set S) {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) (v : V) :
    curtailScopeAgainst scope W₂ v ⊆ curtailScopeAgainst scope W₁ v := by
  intro x hx; rw [mem_curtailScopeAgainst_iff] at hx ⊢; exact ⟨hx.1, fun w hw ↦ hx.2 w (hW hw)⟩

/-- Sequential in-place `curtailScope` along any list `L` covering `W` equals `curtailScopeAgainst`,
establishing order-independence of the inner curtailment loop. -/
theorem foldl_curtailScope_eq_curtailScopeAgainst (scope : V → Set S) {W : Finset V} {L : List V}
    (hLW : ∀ w : V, w ∈ L ↔ w ∈ W) (v : V) :
    L.foldl (fun D w ↦ curtailScope D (scope w)) (scope v) = curtailScopeAgainst scope W v := by
  have hfold : ∀ (M : List V) (D₀ : Set S),
      M.foldl (fun D w ↦ curtailScope D (scope w)) D₀ = D₀ \ ⋃ w ∈ M, scope w := fun M ↦ by
    induction M with
    | nil => intro D₀; simp
    | cons w rest ih =>
      intro D₀; rw [List.foldl_cons, ih, curtailScope_def, Set.sdiff_sdiff]; ext; simp
  rw [hfold, curtailScopeAgainst_def]; ext; simp [hLW]

theorem disjoint_curtailScopeAgainst_of_mem (scope : V → Set S) {W₁ W₂ : Finset V} {u v : V}
    (h : u ∈ W₂ ∨ v ∈ W₁) :
    Disjoint (curtailScopeAgainst scope W₁ u) (curtailScopeAgainst scope W₂ v) := by
  rw [Set.disjoint_left]; intro x hxu hxv; rcases h with hu | hv
  · exact (mem_curtailScopeAgainst_iff.mp hxv).2 u hu (mem_curtailScopeAgainst_iff.mp hxu).1
  · exact (mem_curtailScopeAgainst_iff.mp hxu).2 v hv (mem_curtailScopeAgainst_iff.mp hxv).1

/-- Active conflict graph induced by `G` on norms whose current context scopes overlap. -/
@[expose] def activeConflictGraph (G : SimpleGraph V) (curScope : V → Set S) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (curScope u ∩ curScope v).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.1⟩
@[simp, grind =] theorem activeConflictGraph_adj (G : SimpleGraph V) (curScope : V → Set S)
    (u v : V) : (activeConflictGraph G curScope).Adj u v ↔
      G.Adj u v ∧ (curScope u ∩ curScope v).Nonempty := .rfl
theorem activeConflictGraph_le (G : SimpleGraph V) (curScope : V → Set S) :
    activeConflictGraph G curScope ≤ G := fun _ _ h ↦ h.1

/-- Curtailing norm `v` in-place wrt a distinct norm `w` removes the conflict edge `{v, w}` and
never introduces new conflict edges. -/
theorem not_activeConflictGraph_adj_update_curtailScope [DecidableEq V] (G : SimpleGraph V)
    (curScope : V → Set S) {v w : V} (hne : v ≠ w) :
    ¬ (activeConflictGraph G (Function.update curScope v
        (curtailScope (curScope v) (curScope w)))).Adj v w := by
  rintro ⟨-, x, hx⟩; rw [Function.update_self, Function.update_of_ne hne.symm] at hx
  exact hx.1.2 hx.2

theorem activeConflictGraph_update_curtailScope_le [DecidableEq V] (G : SimpleGraph V)
    (curScope : V → Set S) (v w : V) :
    activeConflictGraph G (Function.update curScope v (curtailScope (curScope v) (curScope w))) ≤
      activeConflictGraph G curScope := by
  intro x y ⟨hxy, z, hz⟩; refine ⟨hxy, z, ?_, ?_⟩
  · by_cases hxv : x = v
    · subst hxv; rw [Function.update_self] at hz; exact hz.1.1
    · rw [Function.update_of_ne hxv] at hz; exact hz.1
  · by_cases hyv : y = v
    · subst hyv; rw [Function.update_self] at hz; exact hz.2.1
    · rw [Function.update_of_ne hyv] at hz; exact hz.2

/-- Once every conflict edge in `G` is curtailed in at least one direction, the active conflict
graph becomes `⊥` and `Set.univ` is admissible. -/
theorem activeConflictGraph_curtailScopeAgainst_eq_bot {G : SimpleGraph V} (scope : V → Set S)
    {curtailedBy : V → Finset V}
    (hcurt : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ curtailedBy v ∨ v ∈ curtailedBy u) :
    activeConflictGraph G (fun v ↦ curtailScopeAgainst scope (curtailedBy v) v) = ⊥ := by
  ext u v; simp only [activeConflictGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
  intro huv ⟨x, hxu, hxv⟩
  exact Set.disjoint_left.mp (disjoint_curtailScopeAgainst_of_mem scope (hcurt huv)) hxu hxv

theorem isAdmissible_univ_activeConflictGraph_curtailScopeAgainst {G : SimpleGraph V}
    (scope : V → Set S) {curtailedBy : V → Finset V}
    (hcurt : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ curtailedBy v ∨ v ∈ curtailedBy u) :
    (activeConflictGraph G
      (fun v ↦ curtailScopeAgainst scope (curtailedBy v) v)).toDigraph.IsAdmissible Set.univ := by
  rw [activeConflictGraph_curtailScopeAgainst_eq_bot scope hcurt,
    SimpleGraph.isAdmissible_toDigraph_iff]
  exact fun _ _ _ _ _ h ↦ h

end PreferenceAndCurtailment

/-- Work-hours norm scope `[9, 17]` on `ℝ`. -/
@[expose] def workScopeX1 : Set ℝ := Set.Icc 9 17
/-- Lunch-break norm scope `[12, 13]` on `ℝ`. -/
@[expose] def lunchScopeY : Set ℝ := Set.Icc 12 13

theorem nonempty_workScopeX1_inter_lunchScopeY : (workScopeX1 ∩ lunchScopeY).Nonempty :=
  ⟨25 / 2, by simp only [workScopeX1, lunchScopeY, Set.mem_inter_iff, Set.mem_Icc]; norm_num⟩

/-- Curtailing `workScopeX1` (`[9, 17]`) wrt `lunchScopeY` (`[12, 13]`) yields `[9, 12) ∪ (13, 17]`,
which is nonempty and disjoint from `lunchScopeY`. -/
theorem curtailScope_workScopeX1_lunchScopeY :
    curtailScope workScopeX1 lunchScopeY = Set.Ico 9 12 ∪ Set.Ioc 13 17 := by
  ext t; simp only [curtailScope_def, workScopeX1, lunchScopeY, Set.mem_sdiff, Set.mem_Icc,
    Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
  refine ⟨fun ⟨⟨h9, h17⟩, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases h12 : t < 12
    · exact .inl ⟨h9, h12⟩
    · exact .inr ⟨lt_of_not_ge fun h13 ↦ hnot ⟨by linarith, h13⟩, h17⟩
  · rcases h with ⟨h9, h12⟩ | ⟨h13, h17⟩
    · exact ⟨⟨h9, by linarith⟩, fun ⟨hge, _⟩ ↦ by linarith⟩
    · exact ⟨⟨by linarith, h17⟩, fun ⟨_, hle⟩ ↦ by linarith⟩

theorem disjoint_curtailScope_workScopeX1_lunchScopeY :
    Disjoint (curtailScope workScopeX1 lunchScopeY) lunchScopeY :=
  disjoint_curtailScope_right workScopeX1 lunchScopeY
theorem nonempty_curtailScope_workScopeX1_lunchScopeY :
    (curtailScope workScopeX1 lunchScopeY).Nonempty :=
  ⟨10, by rw [curtailScope_workScopeX1_lunchScopeY]; left; simp only [Set.mem_Ico]; norm_num⟩

/-- Curtailing `lunchScopeY` (`[12, 13]`) wrt `workScopeX1` (`[9, 17]`) leaves `∅` (no effect). -/
theorem curtailScope_lunchScopeY_workScopeX1 : curtailScope lunchScopeY workScopeX1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨h12, h13⟩, hnot⟩ ↦ hnot ⟨by linarith, by linarith⟩

theorem lexSpecialisRel_lunchScopeY_workScopeX1 :
    lexSpecialisRel (fun b : Bool ↦ if b then lunchScopeY else workScopeX1) true false := by
  rw [lexSpecialisRel_iff, Set.ssubset_iff_subset_ne]
  refine ⟨fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun heq ↦ ?_⟩
  simp only [↓reduceIte, Bool.false_eq_true] at heq
  have h10 : (10 : ℝ) ∈ lunchScopeY := by rw [heq]; simp only [workScopeX1, Set.mem_Icc]; norm_num
  simp only [lunchScopeY, Set.mem_Icc] at h10; linarith

/-! ### 2. `ColourCurtail` and Sequential Conflict Elimination -/

private lemma idxOf_append_singleton_lt_iff {α : Type*} [DecidableEq α] {L : List α} {c x : α}
    (hc : c ∉ L) (hx : x ∈ L ++ [c]) : (L ++ [c]).idxOf x < L.length ↔ x ∈ L := by
  refine ⟨fun hlt ↦ (List.mem_append.mp hx).elim id fun hxc ↦ ?_, fun hxL ↦ ?_⟩
  · rw [List.mem_singleton.mp hxc, List.idxOf_append_of_notMem hc, List.idxOf_cons_self,
      add_zero] at hlt; exact (lt_irrefl _ hlt).elim
  · rw [List.idxOf_append_of_mem hxL]; exact List.idxOf_lt_length_iff.mpr hxL

private lemma idxOf_append_lt_self_iff {α : Type*} [DecidableEq α] {L : List α} {c x : α}
    (hc : c ∉ L) : (x ∈ L ++ [c] ∧ (L ++ [c]).idxOf x < (L ++ [c]).idxOf c) ↔ x ∈ L := by
  rw [List.idxOf_append_of_notMem hc, List.idxOf_cons_self, add_zero]
  exact ⟨fun ⟨hx, hlt⟩ ↦ (idxOf_append_singleton_lt_iff hc hx).mp hlt,
    fun hxL ↦ ⟨List.mem_append_left [c] hxL,
      (idxOf_append_singleton_lt_iff hc (List.mem_append_left [c] hxL)).mpr hxL⟩⟩

private lemma idxOf_append_lt_of_mem_iff {α : Type*} [DecidableEq α] {L : List α} {c x y : α}
    (hc : c ∉ L) (hy : y ∈ L) :
    (x ∈ L ++ [c] ∧ (L ++ [c]).idxOf x < (L ++ [c]).idxOf y) ↔ x ∈ L ∧ L.idxOf x < L.idxOf y := by
  rw [List.idxOf_append_of_mem hy]
  refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, fun ⟨hxL, hlt⟩ ↦ ⟨List.mem_append_left [c] hxL, by
    rwa [List.idxOf_append_of_mem hxL]⟩⟩
  have hxL := (idxOf_append_singleton_lt_iff hc hx).mp (hlt.trans (List.idxOf_lt_length_iff.mpr hy))
  rw [List.idxOf_append_of_mem hxL] at hlt; exact ⟨hxL, hlt⟩

private lemma pairwise_of_idxOf_lt {α : Type*} [DecidableEq α] {R : α → α → Prop} {L : List α}
    (hpair : L.Pairwise R) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hlt : L.idxOf a < L.idxOf b) :
    R a b := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpair
    by_cases hax : a = x
    · subst hax; exact hx b ((List.mem_cons.mp hb).resolve_left fun h ↦ by subst h; simp at hlt)
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left hax
      have hbx : b ≠ x := fun h ↦ by subst h; simp [List.idxOf_cons_ne _ (Ne.symm hax)] at hlt
      rw [List.idxOf_cons_ne _ (Ne.symm hax), List.idxOf_cons_ne _ (Ne.symm hbx)] at hlt
      exact ih hxs ha' ((List.mem_cons.mp hb).resolve_left hbx) (Nat.succ_lt_succ_iff.mp hlt)

private lemma sum_card_curtailed_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {curt : V → Finset V} (hadj : ∀ ⦃v w : V⦄, w ∈ curt v → G.Adj v w)
    (hexcl : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ curt v ↔ v ∉ curt u)) :
    ∑ v : V, #(curt v) = #G.edgeFinset := by
  classical
  have hcard (v : V) : #(curt v) = ∑ w : V, if w ∈ curt v then 1 else 0 := by
    have hf : Finset.univ.filter (· ∈ curt v) = curt v := by ext; simp
    rw [← Finset.card_filter, hf]
  have htwo : 2 * ∑ v : V, #(curt v) = 2 * #G.edgeFinset := by
    rw [Nat.two_mul, Finset.sum_congr rfl fun v _ ↦ hcard v]
    nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]
    have hpair : (∑ v : V, ((∑ y : V, if y ∈ curt v then 1 else 0) +
        ∑ y : V, if v ∈ curt y then 1 else 0)) =
        ∑ v : V, ∑ y : V, if G.Adj v y then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : G.Adj x y
      · simp only [hxy, ↓reduceIte]
        by_cases hyx : y ∈ curt x
        · simp [hyx, (hexcl hxy.symm).mp hyx]
        · simp [hyx, (hexcl hxy).mpr hyx]
      · have h1 : y ∉ curt x := fun h ↦ hxy (hadj h)
        have h2 : x ∉ curt y := fun h ↦ hxy (hadj h).symm
        simp [hxy, h1, h2]
    have hedg : (∑ v : V, ∑ y : V, if G.Adj v y then 1 else 0) = 2 * #G.edgeFinset := by
      rw [G.two_mul_card_edgeFinset, Finset.card_filter]
      exact (Fintype.sum_prod_type fun p : V × V ↦ if G.Adj p.1 p.2 then 1 else 0).symm
    rw [hpair, hedg]
  omega

/-- State `(admitted, curtailedBy)` maintained by `ColourCurtail`. -/
abbrev CurtailState (V : Type*) : Type _ := Finset V × (V → Finset V)
/-- Initial state `(∅, fun _ ↦ ∅)` of `ColourCurtail`. -/
@[expose] def initCurtailState (V : Type*) : CurtailState V := (∅, fun _ ↦ ∅)
@[simp] theorem admitted_initCurtailState {V : Type*} : (initCurtailState V).1 = ∅ := rfl
@[simp] theorem curtailedBy_initCurtailState {V : Type*} (v : V) :
    (initCurtailState V).2 v = ∅ := rfl

section ColourCurtail
variable {V α S : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]

/-- Single outer-loop iteration of `ColourCurtail` admitting colour class `c` with curtailment. -/
@[expose] def colourCurtailStep (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring α)
    (s : CurtailState V) (c : α) : CurtailState V :=
  let V' := colourClassFinset C c
  (s.1 ∪ V', fun v ↦ if v ∈ V' then s.2 v ∪ s.1.filter (G.Adj v) else s.2 v)

/-- Execution of `ColourCurtail` across a colour schedule `schedule`. -/
@[expose] def colourCurtailRun (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring α)
    (schedule : List α) : CurtailState V :=
  schedule.foldl (colourCurtailStep G C) (initCurtailState V)

/-- At every prefix `schedule`, the set of admitted norms is `{v : V | C v ∈ schedule}`. -/
theorem admitted_colourCurtailRun (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring α)
    (schedule : List α) :
    (colourCurtailRun G C schedule).1 = Finset.univ.filter (fun v ↦ C v ∈ schedule) := by
  induction schedule using List.reverseRecOn with
  | nil => ext v; simp [colourCurtailRun]
  | append_singleton L c ih =>
    have hstep : colourCurtailRun G C (L ++ [c]) =
        colourCurtailStep G C (colourCurtailRun G C L) c := by simp [colourCurtailRun]
    rw [hstep]; dsimp only [colourCurtailStep]; rw [ih]; ext v; simp [or_comm]

/-- When `schedule` covers every vertex's colour in `C`, `ColourCurtail` admits all norms. -/
theorem admitted_colourCurtailRun_eq_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) {schedule : List α} (hcov : ∀ v : V, C v ∈ schedule) :
    (colourCurtailRun G C schedule).1 = Finset.univ := by
  rw [admitted_colourCurtailRun]; ext v; simp [hcov v]

/-- Exact closed form of `(colourCurtailRun G C schedule).2 v` along any duplicate-free schedule. -/
theorem curtailedBy_colourCurtailRun_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) {schedule : List α} (hnd : schedule.Nodup) (v : V) :
    (colourCurtailRun G C schedule).2 v =
      if C v ∈ schedule then Finset.univ.filter fun w ↦
        G.Adj v w ∧ C w ∈ schedule ∧ schedule.idxOf (C w) < schedule.idxOf (C v) else ∅ := by
  induction schedule using List.reverseRecOn with
  | nil => simp [colourCurtailRun]
  | append_singleton L c ih =>
    have hndL : L.Nodup := (List.nodup_append.mp hnd).1
    have hc : c ∉ L := fun hcL ↦
      (List.nodup_append.mp hnd).2.2 c hcL c (List.mem_singleton_self c) rfl
    have hstep : colourCurtailRun G C (L ++ [c]) =
        colourCurtailStep G C (colourCurtailRun G C L) c := by simp [colourCurtailRun]
    rw [hstep]; dsimp only [colourCurtailStep]
    by_cases hcv : C v = c
    · have hv_mem : v ∈ colourClassFinset C c := mem_colourClassFinset.mpr hcv
      have ihv : (colourCurtailRun G C L).2 v = ∅ := by rw [ih hndL]; simp [hcv, hc]
      have hc_mem : c ∈ L ++ [c] := List.mem_append_right L (List.mem_singleton_self c)
      rw [ite_eq_left_iff.mpr fun h ↦ (h hv_mem).elim, ihv, Finset.empty_union,
        admitted_colourCurtailRun, hcv, ite_eq_left_iff.mpr fun h ↦ (h hc_mem).elim]
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, idxOf_append_lt_self_iff hc,
        and_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hcv (mem_colourClassFinset.mp h)).elim, ih hndL]
      by_cases hvL : C v ∈ L
      · have hv_app : C v ∈ L ++ [c] := List.mem_append_left [c] hvL
        rw [ite_eq_left_iff.mpr fun h ↦ (h hvL).elim, ite_eq_left_iff.mpr fun h ↦ (h hv_app).elim]
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          idxOf_append_lt_of_mem_iff hc hvL]
      · simp [hvL, hcv]

/-- On the first iteration `c₁`, `ColourCurtail` admits `colourClassFinset C c₁` uncurtailed,
matching `colourResolve` when `c₁ = bestColour`. -/
@[simp] theorem admitted_colourCurtailStep_init (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (c₁ : α) :
    (colourCurtailStep G C (initCurtailState V) c₁).1 = colourClassFinset C c₁ := by
  simp [colourCurtailStep, initCurtailState]
@[simp] theorem curtailedBy_colourCurtailStep_init (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (c₁ : α) (v : V) :
    (colourCurtailStep G C (initCurtailState V) c₁).2 v = ∅ := by
  simp [colourCurtailStep, initCurtailState]
theorem admitted_colourCurtailStep_init_bestColour_eq_colourResolve {k : ℕ} [NeZero k]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring (Fin k))
    (h : ColourHeuristic V (Fin k)) :
    (colourCurtailStep G C (initCurtailState V) (bestColour G C h Finset.univ_nonempty)).1 =
      colourResolve G C h := by rw [admitted_colourCurtailStep_init, colourResolve_def]

theorem curtailedBy_colourCurtailRun_head_eq_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) {c₁ : α} {rest : List α} (hnd : (c₁ :: rest).Nodup) {v : V}
    (hv : v ∈ colourClassFinset C c₁) : (colourCurtailRun G C (c₁ :: rest)).2 v = ∅ := by
  rw [curtailedBy_colourCurtailRun_eq G C hnd, mem_colourClassFinset.mp hv]
  simp [List.idxOf_cons_self]
theorem colourClassFinset_head_subset_admitted_colourCurtailRun (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (c₁ : α) (rest : List α) :
    colourClassFinset C c₁ ⊆ (colourCurtailRun G C (c₁ :: rest)).1 := by
  intro v hv; rw [admitted_colourCurtailRun]; simp [mem_colourClassFinset.mp hv]

/-- At every iteration of a duplicate-free schedule, every conflict edge inside the admitted set is
curtailed in exactly one direction. -/
theorem curtailedBy_colourCurtailRun_exclusive_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) {schedule : List α} (hnd : schedule.Nodup) {u v : V}
    (hu : u ∈ (colourCurtailRun G C schedule).1) (hv : v ∈ (colourCurtailRun G C schedule).1)
    (huv : G.Adj u v) :
    (u ∈ (colourCurtailRun G C schedule).2 v ∧ v ∉ (colourCurtailRun G C schedule).2 u) ∨
      (v ∈ (colourCurtailRun G C schedule).2 u ∧ u ∉ (colourCurtailRun G C schedule).2 v) := by
  have huC : C u ∈ schedule := by
    rw [admitted_colourCurtailRun] at hu; exact (Finset.mem_filter.mp hu).2
  have hvC : C v ∈ schedule := by
    rw [admitted_colourCurtailRun] at hv; exact (Finset.mem_filter.mp hv).2
  have hne : schedule.idxOf (C u) ≠ schedule.idxOf (C v) := fun heq ↦
    C.valid huv ((List.idxOf_inj huC).mp heq)
  rw [curtailedBy_colourCurtailRun_eq G C hnd v, curtailedBy_colourCurtailRun_eq G C hnd u,
    ite_eq_left_iff.mpr fun h ↦ (h hvC).elim, ite_eq_left_iff.mpr fun h ↦ (h huC).elim]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact .inl ⟨⟨huv.symm, huC, hlt⟩, fun h ↦ (lt_asymm hlt h.2.2).elim⟩
  · exact .inr ⟨⟨huv, hvC, hgt⟩, fun h ↦ (lt_asymm hgt h.2.2).elim⟩

/-- Along any descending heuristic schedule, norms are only curtailed with respect to norms from
weakly higher-valued colour classes. -/
theorem colourPrefLe_of_mem_curtailedBy_colourCurtailRun (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) {h : ColourHeuristic V α} {palette : Finset α} {schedule : List α}
    (hs : IsDescendingColourSchedule G C h palette schedule) {v w : V}
    (hw : w ∈ (colourCurtailRun G C schedule).2 v) : colourPrefLe G C h (C w) (C v) := by
  rw [curtailedBy_colourCurtailRun_eq G C hs.nodup v] at hw
  split_ifs at hw with hv
  · obtain ⟨-, hwC, hlt⟩ := (Finset.mem_filter.mp hw).2
    exact pairwise_of_idxOf_lt hs.pairwise hwC hv hlt
  · simp at hw

theorem disjoint_curtailScopeAgainst_colourCurtailRun_of_adj (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (scope : V → Set S) {schedule : List α}
    (hnd : schedule.Nodup) {u v : V} (hu : u ∈ (colourCurtailRun G C schedule).1)
    (hv : v ∈ (colourCurtailRun G C schedule).1) (huv : G.Adj u v) :
    Disjoint (curtailScopeAgainst scope ((colourCurtailRun G C schedule).2 u) u)
      (curtailScopeAgainst scope ((colourCurtailRun G C schedule).2 v) v) := by
  rcases curtailedBy_colourCurtailRun_exclusive_of_adj G C hnd hu hv huv with ⟨h, _⟩ | ⟨h, _⟩
  · exact disjoint_curtailScopeAgainst_of_mem scope (.inl h)
  · exact disjoint_curtailScopeAgainst_of_mem scope (.inr h)

theorem activeConflictGraph_colourCurtailRun_eq_bot (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (scope : V → Set S) {schedule : List α} (hnd : schedule.Nodup)
    (hcov : ∀ v : V, C v ∈ schedule) :
    activeConflictGraph G
      (fun v ↦ curtailScopeAgainst scope ((colourCurtailRun G C schedule).2 v) v) = ⊥ := by
  refine activeConflictGraph_curtailScopeAgainst_eq_bot scope fun u v huv ↦ ?_
  have huniv := admitted_colourCurtailRun_eq_univ G C hcov
  rcases curtailedBy_colourCurtailRun_exclusive_of_adj G C hnd
    (huniv ▸ Finset.mem_univ u) (huniv ▸ Finset.mem_univ v) huv with ⟨h, _⟩ | ⟨h, _⟩
  · exact .inl h
  · exact .inr h

end ColourCurtail

/-! ### 3. `ColourCurtailComplete` and First-Iteration Complete Extensions -/

section ColourCurtailComplete
variable {V α S : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]

/-- Single-vertex greedy recolouring map assigning `c` to `v` iff no neighbour of `v` has `c`. -/
@[expose] def curtailRecolorMap (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V → α) (c : α)
    (v : V) : V → α :=
  if ∀ w : V, G.Adj v w → φ w ≠ c then Function.update φ v c else φ

/-- Single-vertex proper-colouring completion step towards colour `c`. -/
@[expose] def curtailRecolorStep (G : SimpleGraph V) [DecidableRel G.Adj] (c : α)
    (C : G.Coloring α) (v : V) : G.Coloring α :=
  Coloring.mk (curtailRecolorMap G C c v) fun {x y} hxy ↦ by
    dsimp only [curtailRecolorMap]; split_ifs with hno
    · by_cases hxv : x = v <;> by_cases hyv : y = v
      · subst hxv hyv; exact (G.loopless.irrefl _ hxy).elim
      · subst hxv; rw [Function.update_self, Function.update_of_ne hyv]; exact (hno y hxy).symm
      · subst hyv; rw [Function.update_of_ne hxv, Function.update_self]; exact hno x hxy.symm
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]; exact C.valid hxy
    · exact C.valid hxy
@[simp] theorem curtailRecolorStep_apply (G : SimpleGraph V) [DecidableRel G.Adj] (c : α)
    (C : G.Coloring α) (v u : V) : curtailRecolorStep G c C v u = curtailRecolorMap G C c v u := rfl

/-- Sequential proper-colouring completion towards colour `c` along a candidate list `verts`. -/
@[expose] def curtailCompleteColoring (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring α)
    (c : α) (verts : List V) : G.Coloring α := verts.foldl (curtailRecolorStep G c) C
/-- Completed colour class of `c` obtained by sequentially scanning `order`. -/
@[expose] def curtailResolveCompleteFor (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (c : α) (order : List V) : Finset V :=
  colourClassFinset (curtailCompleteColoring G C c order) c
/-- `ColourResolveComplete` on a `k`-colouring (`k ≥ 1`) for the heuristic-maximising colour. -/
noncomputable def curtailResolveComplete {k : ℕ} [NeZero k] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k))
    (order : List V) : Finset V :=
  curtailResolveCompleteFor G C (bestColour G C h Finset.univ_nonempty) order

theorem curtailRecolorMap_eq_recolorStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : V → α) (c : α) (v : V) :
    curtailRecolorMap G φ c v = recolorStep G c φ v := by
  by_cases hex : ∃ w, G.Adj v w ∧ φ w = c
  · rw [recolorStep_of_exists_adj hex]; dsimp only [curtailRecolorMap]
    exact ite_eq_right_iff.mpr fun hall ↦ by obtain ⟨w, hvw, hw⟩ := hex; exact (hall w hvw hw).elim
  · push Not at hex; rw [recolorStep_of_forall_not_adj hex]; dsimp only [curtailRecolorMap]
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hex).elim

theorem curtailCompleteColoring_apply_eq_completeColoring (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (c : α) (verts : List V) :
    (curtailCompleteColoring G C c verts : V → α) = completeColoring G C c verts := by
  rw [completeColoring_def]
  have haux : ∀ (L : List V) (D : G.Coloring α),
      ((L.foldl (curtailRecolorStep G c) D : G.Coloring α) : V → α) =
        recolorList G c (D : V → α) L := fun L ↦ by
    induction L with
    | nil => intro D; rfl
    | cons v rest ih =>
      intro D; rw [List.foldl_cons, recolorList_cons, ih (curtailRecolorStep G c D v)]
      have hstep : ((curtailRecolorStep G c D v : G.Coloring α) : V → α) =
          recolorStep G c (D : V → α) v := curtailRecolorMap_eq_recolorStep G D c v
      rw [hstep]
  exact haux verts C

theorem curtailResolveCompleteFor_eq_colourResolveCompleteAt (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (c : α) (order : List V) :
    curtailResolveCompleteFor G C c order = colourResolveCompleteAt G C c order := by
  ext v
  simp only [curtailResolveCompleteFor, mem_colourClassFinset, mem_colourResolveCompleteAt,
    curtailCompleteColoring_apply_eq_completeColoring]

theorem curtailResolveComplete_eq_colourResolveComplete {k : ℕ} [NeZero k] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k))
    (order : List V) :
    curtailResolveComplete G C h order = colourResolveComplete G C h order :=
  curtailResolveCompleteFor_eq_colourResolveCompleteAt G C _ order

theorem curtailCompleteColoring_eq_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (c : α) {verts : List V} {u : V} (hu : u ∉ verts) :
    curtailCompleteColoring G C c verts u = C u := by
  induction verts generalizing C with
  | nil => rfl
  | cons v rest ih =>
    have huv : u ≠ v := fun h ↦ hu (h ▸ List.mem_cons_self)
    change curtailCompleteColoring G (curtailRecolorStep G c C v) c rest u = C u
    rw [ih (curtailRecolorStep G c C v) (fun h ↦ hu (List.mem_cons_of_mem v h)),
      curtailRecolorStep_apply]
    simp only [curtailRecolorMap]; split_ifs <;> simp [Function.update_of_ne huv]

theorem curtailCompleteColoring_eq_of_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (c : α) (verts : List V) {u : V} (hu : C u = c) :
    curtailCompleteColoring G C c verts u = c := by
  induction verts generalizing C with
  | nil => exact hu
  | cons v rest ih =>
    change curtailCompleteColoring G (curtailRecolorStep G c C v) c rest u = c
    refine ih (curtailRecolorStep G c C v) ?_
    rw [curtailRecolorStep_apply]; simp only [curtailRecolorMap]
    split_ifs
    · by_cases huv : u = v
      · subst huv; simp
      · simp [Function.update_of_ne huv, hu]
    · exact hu

theorem curtailCompleteColoring_eq_or_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (c : α) (verts : List V) (u : V) :
    curtailCompleteColoring G C c verts u = C u ∨ curtailCompleteColoring G C c verts u = c := by
  induction verts generalizing C with
  | nil => exact .inl rfl
  | cons v rest ih =>
    change curtailCompleteColoring G (curtailRecolorStep G c C v) c rest u = C u ∨
      curtailCompleteColoring G (curtailRecolorStep G c C v) c rest u = c
    rcases ih (curtailRecolorStep G c C v) with hprev | hc
    · rw [hprev, curtailRecolorStep_apply]; simp only [curtailRecolorMap]; split_ifs
      · by_cases huv : u = v
        · subst huv; exact .inr (Function.update_self u c C)
        · exact .inl (Function.update_of_ne huv c C)
      · exact .inl rfl
    · exact .inr hc

private lemma exists_adj_eq_of_mem_verts (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (c : α) {verts : List V} {u : V} (hu : u ∈ verts)
    (hne : curtailCompleteColoring G C c verts u ≠ c) :
    ∃ w : V, G.Adj u w ∧ curtailCompleteColoring G C c verts w = c := by
  induction verts generalizing C with
  | nil => cases hu
  | cons v rest ih =>
    change curtailCompleteColoring G (curtailRecolorStep G c C v) c rest u ≠ c at hne
    by_cases hmem : u ∈ rest
    · exact ih (curtailRecolorStep G c C v) hmem hne
    · have huv : u = v := (List.mem_cons.mp hu).resolve_right hmem
      subst huv
      rw [curtailCompleteColoring_eq_of_notMem G (curtailRecolorStep G c C u) c hmem,
        curtailRecolorStep_apply] at hne
      dsimp only [curtailRecolorMap] at hne
      have hnot : ¬ ∀ w : V, G.Adj u w → C w ≠ c := fun hall ↦
        hne (by rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim, Function.update_self])
      push Not at hnot; obtain ⟨w, huw, hCw⟩ := hnot
      have hstep_w : curtailRecolorStep G c C u w = c := by
        rw [curtailRecolorStep_apply]; simp only [curtailRecolorMap]; split_ifs
        · rw [Function.update_of_ne huw.ne.symm, hCw]
        · exact hCw
      exact ⟨w, huw, curtailCompleteColoring_eq_of_eq G _ c rest hstep_w⟩

theorem colourClassFinset_subset_curtailResolveCompleteFor (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (c : α) (order : List V) :
    colourClassFinset C c ⊆ curtailResolveCompleteFor G C c order := fun _ hv ↦
  mem_colourClassFinset.mpr (curtailCompleteColoring_eq_of_eq G C c order
    (mem_colourClassFinset.mp hv))
theorem colourResolve_subset_curtailResolveComplete {k : ℕ} [NeZero k] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k))
    (order : List V) : colourResolve G C h ⊆ curtailResolveComplete G C h order := by
  rw [colourResolve_def]; exact colourClassFinset_subset_curtailResolveCompleteFor G C _ order
theorem card_colourResolve_le_curtailResolveComplete {k : ℕ} [NeZero k] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k))
    (order : List V) : #(colourResolve G C h) ≤ #(curtailResolveComplete G C h order) :=
  Finset.card_le_card (colourResolve_subset_curtailResolveComplete G C h order)

/-- Whenever `order` visits every vertex of `V`, `curtailResolveCompleteFor G C c order` is a
maximal independent set of `G`, and hence a complete, stable, and preferred extension of
`G.toDigraph`. -/
theorem maximal_isIndepSet_curtailResolveCompleteFor (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (c : α) {order : List V} (hord : ∀ v : V, v ∈ order) :
    Maximal G.IsIndepSet (curtailResolveCompleteFor G C c order : Set V) := by
  refine ⟨isIndepSet_colourClassFinset (curtailCompleteColoring G C c order) c,
    fun T hT hST u huT ↦ by_contra fun huS ↦ ?_⟩
  obtain ⟨w, huw, hwc⟩ := exists_adj_eq_of_mem_verts G C c (hord u)
    (fun heq ↦ huS (Finset.mem_coe.mpr (mem_colourClassFinset.mpr heq)))
  exact hT huT (hST (Finset.mem_coe.mpr (mem_colourClassFinset.mpr hwc))) huw.ne huw
theorem isCompleteExtension_curtailResolveCompleteFor (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (c : α) {order : List V} (hord : ∀ v : V, v ∈ order) :
    G.toDigraph.IsCompleteExtension (curtailResolveCompleteFor G C c order : Set V) :=
  SimpleGraph.isCompleteExtension_toDigraph_of_maximal_isIndepSet
    (maximal_isIndepSet_curtailResolveCompleteFor G C c hord)
theorem isStableExtension_curtailResolveCompleteFor (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (c : α) {order : List V} (hord : ∀ v : V, v ∈ order) :
    G.toDigraph.IsStableExtension (curtailResolveCompleteFor G C c order : Set V) :=
  SimpleGraph.isStableExtension_toDigraph_iff.mpr
    (maximal_isIndepSet_curtailResolveCompleteFor G C c hord)
theorem isPreferredExtension_curtailResolveCompleteFor (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (c : α) {order : List V} (hord : ∀ v : V, v ∈ order) :
    G.toDigraph.IsPreferredExtension (curtailResolveCompleteFor G C c order : Set V) :=
  SimpleGraph.isPreferredExtension_toDigraph_iff.mpr
    (maximal_isIndepSet_curtailResolveCompleteFor G C c hord)
theorem isCompleteExtension_curtailResolveComplete {k : ℕ} [NeZero k] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k))
    {order : List V} (hord : ∀ v : V, v ∈ order) :
    G.toDigraph.IsCompleteExtension (curtailResolveComplete G C h order : Set V) :=
  isCompleteExtension_curtailResolveCompleteFor G C _ hord

/-- State `(coloring, admitted, curtailedBy)` maintained by `ColourCurtailComplete`. -/
abbrev CurtailCompleteState {W : Type*} (G : SimpleGraph W) (β : Type*) : Type _ :=
  G.Coloring β × Finset W × (W → Finset W)
/-- Initial state `(C, ∅, fun _ ↦ ∅)` of `ColourCurtailComplete`. -/
@[expose] def initCurtailCompleteState {W β : Type*} {G : SimpleGraph W} (C : G.Coloring β) :
    CurtailCompleteState G β := (C, ∅, fun _ ↦ ∅)
/-- Single outer-loop iteration of `ColourCurtailComplete` for colour `c`. -/
@[expose] def colourCurtailCompleteStep (G : SimpleGraph V) [DecidableRel G.Adj] (order : List V)
    (s : CurtailCompleteState G α) (c : α) : CurtailCompleteState G α :=
  let C' := curtailCompleteColoring G s.1 c (order.filter fun v ↦ v ∉ s.2.1)
  let V' := colourClassFinset C' c
  (C', s.2.1 ∪ V', fun v ↦ if v ∈ V' then s.2.2 v ∪ s.2.1.filter (G.Adj v) else s.2.2 v)
/-- Execution of `ColourCurtailComplete` across `schedule` with vertex traversal `order`. -/
@[expose] def colourCurtailCompleteRun (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (schedule : List α) (order : List V) : CurtailCompleteState G α :=
  schedule.foldl (colourCurtailCompleteStep G order) (initCurtailCompleteState C)

@[simp] theorem admitted_colourCurtailCompleteStep_init (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (order : List V) (c₁ : α) :
    (colourCurtailCompleteStep G order (initCurtailCompleteState C) c₁).2.1 =
      curtailResolveCompleteFor G C c₁ order := by
  simp [colourCurtailCompleteStep, initCurtailCompleteState, curtailResolveCompleteFor]
@[simp] theorem curtailedBy_colourCurtailCompleteStep_init (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (order : List V) (c₁ : α) (v : V) :
    (colourCurtailCompleteStep G order (initCurtailCompleteState C) c₁).2.2 v = ∅ := by
  simp [colourCurtailCompleteStep, initCurtailCompleteState]
theorem admitted_colourCurtailCompleteStep_init_bestColour {k : ℕ} [NeZero k] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k))
    (order : List V) : (colourCurtailCompleteStep G order (initCurtailCompleteState C)
      (bestColour G C h Finset.univ_nonempty)).2.1 = colourResolveComplete G C h order := by
  rw [admitted_colourCurtailCompleteStep_init]
  exact curtailResolveComplete_eq_colourResolveComplete G C h order
theorem isCompleteExtension_colourCurtailCompleteStep_init (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) {order : List V} (hord : ∀ v : V, v ∈ order)
    (c₁ : α) : G.toDigraph.IsCompleteExtension
      ((colourCurtailCompleteStep G order (initCurtailCompleteState C) c₁).2.1 : Set V) := by
  rw [admitted_colourCurtailCompleteStep_init]
  exact isCompleteExtension_curtailResolveCompleteFor G C c₁ hord

private lemma ccc_run_invariant (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring α)
    (order : List V) {schedule : List α} (hnd : schedule.Nodup) :
    let s := colourCurtailCompleteRun G C schedule order
    (∀ v : V, v ∈ s.2.1 ↔ s.1 v ∈ schedule) ∧ (∀ v : V, v ∉ s.2.1 → s.1 v = C v) ∧
      (∀ v : V, C v ∈ schedule → s.1 v ∈ schedule ∧ schedule.idxOf (s.1 v) ≤ schedule.idxOf (C v)) ∧
      (∀ v : V, s.2.2 v = if s.1 v ∈ schedule then Finset.univ.filter fun w ↦
        G.Adj v w ∧ s.1 w ∈ schedule ∧ schedule.idxOf (s.1 w) < schedule.idxOf (s.1 v) else ∅) := by
  induction schedule using List.reverseRecOn with
  | nil => simp [colourCurtailCompleteRun, initCurtailCompleteState]
  | append_singleton L c ih =>
    have hndL : L.Nodup := (List.nodup_append.mp hnd).1
    have hc : c ∉ L := fun hcL ↦
      (List.nodup_append.mp hnd).2.2 c hcL c (List.mem_singleton_self c) rfl
    obtain ⟨hI1, hI2, hI3, hI4⟩ := ih hndL
    set s := colourCurtailCompleteRun G C L order
    set verts := order.filter fun v ↦ v ∉ s.2.1
    set C' := curtailCompleteColoring G s.1 c verts
    have hrun : colourCurtailCompleteRun G C (L ++ [c]) order =
        colourCurtailCompleteStep G order s c := by simp [colourCurtailCompleteRun, s]
    have hC'_adm : ∀ u ∈ s.2.1, C' u = s.1 u := fun u hu ↦
      curtailCompleteColoring_eq_of_notMem G s.1 c (by simp [verts, hu])
    have hC'_unadm_ne : ∀ u ∉ s.2.1, C' u ≠ c → C' u = C u ∧ C u ∉ L ∧ C u ≠ c := fun u hu hne_c ↦
      let hs1 := hI2 u hu
      ⟨((curtailCompleteColoring_eq_or_eq G s.1 c verts u).resolve_right hne_c).trans hs1,
        hs1 ▸ mt (hI1 u).mpr hu, fun heq ↦
          hne_c (curtailCompleteColoring_eq_of_eq G s.1 c verts (hs1.trans heq))⟩
    have hw_iff : ∀ w : V, C' w ∈ L ↔ w ∈ s.2.1 := fun w ↦
      ⟨fun hwL ↦ by_contra fun hw_not ↦
        let hw_ne_c : C' w ≠ c := fun h ↦ hc (h ▸ hwL)
        (hC'_unadm_ne w hw_not hw_ne_c).2.1 ((hC'_unadm_ne w hw_not hw_ne_c).1 ▸ hwL),
      fun hw_adm ↦ hC'_adm w hw_adm ▸ (hI1 w).mp hw_adm⟩
    have hI1' : ∀ u : V, u ∈ s.2.1 ∪ colourClassFinset C' c ↔ C' u ∈ L ++ [c] := fun u ↦ by
      simp only [Finset.mem_union, mem_colourClassFinset, List.mem_append, List.mem_singleton]
      by_cases hu : u ∈ s.2.1
      · simp [hu, hC'_adm u hu, (hI1 u).mp hu]
      · by_cases hc' : C' u = c
        · simp [hu, hc']
        · obtain ⟨heq, hnotL, hnec⟩ := hC'_unadm_ne u hu hc'; simp [hu, heq, hnotL, hnec]
    rw [hrun]; refine ⟨hI1', fun u hu ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · simp only [colourCurtailCompleteStep, Finset.mem_union, mem_colourClassFinset, not_or] at hu
      exact (hC'_unadm_ne u hu.1 hu.2).1
    · change C' v ∈ L ++ [c] ∧ (L ++ [c]).idxOf (C' v) ≤ (L ++ [c]).idxOf (C v)
      rcases List.mem_append.mp hv with hvL | hvc
      · obtain ⟨hs1L, hle⟩ := hI3 v hvL; rw [hC'_adm v ((hI1 v).mpr hs1L)]
        exact ⟨List.mem_append_left [c] hs1L, by
          rwa [List.idxOf_append_of_mem hs1L, List.idxOf_append_of_mem hvL]⟩
      · have hvc' : C v = c := List.mem_singleton.mp hvc
        by_cases hv_adm : v ∈ s.2.1
        · have hs1L : s.1 v ∈ L := (hI1 v).mp hv_adm; rw [hC'_adm v hv_adm, hvc']
          refine ⟨List.mem_append_left [c] hs1L, ?_⟩
          rw [List.idxOf_append_of_mem hs1L, List.idxOf_append_of_notMem hc, List.idxOf_cons_self,
            add_zero]; exact (List.idxOf_lt_length_iff.mpr hs1L).le
        · rw [curtailCompleteColoring_eq_of_eq G s.1 c verts ((hI2 v hv_adm).trans hvc'), hvc']
          exact ⟨List.mem_append_right L (List.mem_singleton_self c), le_rfl⟩
    · change (if v ∈ colourClassFinset C' c then s.2.2 v ∪ s.2.1.filter (G.Adj v) else s.2.2 v) =
        if C' v ∈ L ++ [c] then Finset.univ.filter fun w ↦
          G.Adj v w ∧ C' w ∈ L ++ [c] ∧ (L ++ [c]).idxOf (C' w) < (L ++ [c]).idxOf (C' v) else ∅
      by_cases hv' : v ∈ colourClassFinset C' c
      · have hC'v : C' v = c := mem_colourClassFinset.mp hv'
        have hv_not_adm : v ∉ s.2.1 := fun hv_adm ↦ hc (hC'v ▸ (hw_iff v).mpr hv_adm)
        have hs22 : s.2.2 v = ∅ := by rw [hI4 v]; simp [mt (hI1 v).mpr hv_not_adm]
        have hc_mem : c ∈ L ++ [c] := List.mem_append_right L (List.mem_singleton_self c)
        rw [ite_eq_left_iff.mpr fun h ↦ (h hv').elim, hs22, Finset.empty_union, hC'v,
          ite_eq_left_iff.mpr fun h ↦ (h hc_mem).elim]
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, idxOf_append_lt_self_iff hc,
          hw_iff, and_comm]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hv' h).elim, hI4 v]
        by_cases hv_adm : v ∈ s.2.1
        · have hs1L : s.1 v ∈ L := (hI1 v).mp hv_adm
          have hC'v_eq : C' v = s.1 v := hC'_adm v hv_adm
          have hv_app : C' v ∈ L ++ [c] := hC'v_eq ▸ List.mem_append_left [c] hs1L
          rw [ite_eq_left_iff.mpr fun h ↦ (h hs1L).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hv_app).elim, hC'v_eq]
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            idxOf_append_lt_of_mem_iff hc hs1L]
          exact ⟨fun ⟨hvw, hwL, hlt⟩ ↦ by rw [hC'_adm w ((hI1 w).mpr hwL)]; exact ⟨hvw, hwL, hlt⟩,
            fun ⟨hvw, hwL, hlt⟩ ↦ by
              have hw_adm := (hw_iff w).mp hwL; rw [hC'_adm w hw_adm] at hwL hlt
              exact ⟨hvw, hwL, hlt⟩⟩
        · have hs1_notL : s.1 v ∉ L := mt (hI1 v).mpr hv_adm
          have hC'v_not_app : C' v ∉ L ++ [c] := mt (hI1' v).mpr (by simp [hv_adm, hv'])
          rw [ite_eq_right_iff.mpr fun h ↦ (hs1_notL h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hC'v_not_app h).elim]

theorem mem_admitted_colourCurtailCompleteRun_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (order : List V) {schedule : List α} (hnd : schedule.Nodup) (v : V) :
    v ∈ (colourCurtailCompleteRun G C schedule order).2.1 ↔
      (colourCurtailCompleteRun G C schedule order).1 v ∈ schedule :=
  (ccc_run_invariant G C order hnd).1 v

theorem admitted_colourCurtailCompleteRun_eq_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (order : List V) {schedule : List α} (hnd : schedule.Nodup)
    (hcov : ∀ v : V, C v ∈ schedule) :
    (colourCurtailCompleteRun G C schedule order).2.1 = Finset.univ := by
  have hinv := ccc_run_invariant G C order hnd
  ext v; simp only [Finset.mem_univ, iff_true]; exact (hinv.1 v).mpr (hinv.2.2.1 v (hcov v)).1

theorem idxOf_coloring_colourCurtailCompleteRun_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (order : List V) {schedule : List α} (hnd : schedule.Nodup) {v : V}
    (hv : C v ∈ schedule) :
    schedule.idxOf ((colourCurtailCompleteRun G C schedule order).1 v) ≤ schedule.idxOf (C v) :=
  ((ccc_run_invariant G C order hnd).2.2.1 v hv).2

theorem curtailedBy_colourCurtailCompleteRun_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring α) (order : List V) {schedule : List α} (hnd : schedule.Nodup) (v : V) :
    let s := colourCurtailCompleteRun G C schedule order
    s.2.2 v = if s.1 v ∈ schedule then Finset.univ.filter fun w ↦
      G.Adj v w ∧ s.1 w ∈ schedule ∧ schedule.idxOf (s.1 w) < schedule.idxOf (s.1 v) else ∅ :=
  (ccc_run_invariant G C order hnd).2.2.2 v

private lemma coloring_colourCurtailCompleteRun_eq_of_mem_round_one (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (order : List V) (c₁ : α) (rest : List α) {v : V}
    (hv : v ∈ curtailResolveCompleteFor G C c₁ order) :
    (colourCurtailCompleteRun G C (c₁ :: rest) order).1 v = c₁ := by
  have hpres : ∀ (L : List α) (s : CurtailCompleteState G α), v ∈ s.2.1 → s.1 v = c₁ →
      (L.foldl (colourCurtailCompleteStep G order) s).1 v = c₁ ∧
        v ∈ (L.foldl (colourCurtailCompleteStep G order) s).2.1 := fun L ↦ by
    induction L with
    | nil => intro s hmem heq; exact ⟨heq, hmem⟩
    | cons c tail ih =>
      intro s hmem heq; rw [List.foldl_cons]
      exact ih (colourCurtailCompleteStep G order s c) (Finset.mem_union_left _ hmem)
        ((curtailCompleteColoring_eq_of_notMem G s.1 c (by simp [hmem])).trans heq)
  simp only [colourCurtailCompleteRun, List.foldl_cons]
  refine (hpres rest (colourCurtailCompleteStep G order (initCurtailCompleteState C) c₁) ?_ ?_).1
  · rwa [admitted_colourCurtailCompleteStep_init]
  · have hfilt : (order.filter fun u ↦ u ∉ (initCurtailCompleteState C).2.1) = order :=
      List.filter_eq_self.mpr fun _ _ ↦ by simp [initCurtailCompleteState]
    dsimp only [colourCurtailCompleteStep]; rw [hfilt]; exact mem_colourClassFinset.mp hv

theorem curtailResolveCompleteFor_subset_admitted_colourCurtailCompleteRun (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (order : List V) {c₁ : α} {rest : List α}
    (hnd : (c₁ :: rest).Nodup) : curtailResolveCompleteFor G C c₁ order ⊆
      (colourCurtailCompleteRun G C (c₁ :: rest) order).2.1 := fun v hv ↦ by
  rw [mem_admitted_colourCurtailCompleteRun_iff G C order hnd,
    coloring_colourCurtailCompleteRun_eq_of_mem_round_one G C order c₁ rest hv]
  exact List.mem_cons_self

theorem curtailedBy_colourCurtailCompleteRun_eq_empty_of_mem_round_one (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (order : List V) {c₁ : α} {rest : List α}
    (hnd : (c₁ :: rest).Nodup) {v : V} (hv : v ∈ curtailResolveCompleteFor G C c₁ order) :
    (colourCurtailCompleteRun G C (c₁ :: rest) order).2.2 v = ∅ := by
  have hcol := coloring_colourCurtailCompleteRun_eq_of_mem_round_one G C order c₁ rest hv
  have hex := curtailedBy_colourCurtailCompleteRun_eq G C order hnd v
  dsimp only at hex; rw [hex, hcol]; simp [List.idxOf_cons_self]

/-- The output of `ColourCurtailComplete` on any nonempty duplicate-free schedule with full vertex
traversal `order` is a superset of an uncurtailed complete extension of `G.toDigraph`. -/
theorem exists_completeExtension_subset_colourCurtailCompleteRun (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) {order : List V} (hord : ∀ v : V, v ∈ order) {c₁ : α}
    {rest : List α} (hnd : (c₁ :: rest).Nodup) :
    ∃ Ω₁ : Finset V, G.toDigraph.IsCompleteExtension (Ω₁ : Set V) ∧ colourClassFinset C c₁ ⊆ Ω₁ ∧
      Ω₁ ⊆ (colourCurtailCompleteRun G C (c₁ :: rest) order).2.1 ∧
      ∀ v ∈ Ω₁, (colourCurtailCompleteRun G C (c₁ :: rest) order).2.2 v = ∅ :=
  ⟨curtailResolveCompleteFor G C c₁ order,
    isCompleteExtension_curtailResolveCompleteFor G C c₁ hord,
    colourClassFinset_subset_curtailResolveCompleteFor G C c₁ order,
    curtailResolveCompleteFor_subset_admitted_colourCurtailCompleteRun G C order hnd,
    fun _ hv ↦ curtailedBy_colourCurtailCompleteRun_eq_empty_of_mem_round_one G C order hnd hv⟩

theorem curtailedBy_colourCurtailCompleteRun_exclusive_of_adj (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (order : List V) {schedule : List α}
    (hnd : schedule.Nodup) {u v : V} (hu : u ∈ (colourCurtailCompleteRun G C schedule order).2.1)
    (hv : v ∈ (colourCurtailCompleteRun G C schedule order).2.1) (huv : G.Adj u v) :
    let s := colourCurtailCompleteRun G C schedule order
    (u ∈ s.2.2 v ∧ v ∉ s.2.2 u) ∨ (v ∈ s.2.2 u ∧ u ∉ s.2.2 v) := by
  set s := colourCurtailCompleteRun G C schedule order
  have huC : s.1 u ∈ schedule := (mem_admitted_colourCurtailCompleteRun_iff G C order hnd u).mp hu
  have hvC : s.1 v ∈ schedule := (mem_admitted_colourCurtailCompleteRun_iff G C order hnd v).mp hv
  have hne : schedule.idxOf (s.1 u) ≠ schedule.idxOf (s.1 v) := fun heq ↦
    s.1.valid huv ((List.idxOf_inj huC).mp heq)
  have eq_v := curtailedBy_colourCurtailCompleteRun_eq G C order hnd v
  have eq_u := curtailedBy_colourCurtailCompleteRun_eq G C order hnd u
  dsimp only at eq_v eq_u ⊢
  rw [eq_v, eq_u, ite_eq_left_iff.mpr fun h ↦ (h huC).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hvC).elim]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact .inl ⟨⟨huv.symm, huC, hlt⟩, fun h ↦ (lt_asymm hlt h.2.2).elim⟩
  · exact .inr ⟨⟨huv, hvC, hgt⟩, fun h ↦ (lt_asymm hgt h.2.2).elim⟩

theorem disjoint_curtailScopeAgainst_colourCurtailCompleteRun_of_adj (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (scope : V → Set S) (order : List V)
    {schedule : List α} (hnd : schedule.Nodup) {u v : V}
    (hu : u ∈ (colourCurtailCompleteRun G C schedule order).2.1)
    (hv : v ∈ (colourCurtailCompleteRun G C schedule order).2.1) (huv : G.Adj u v) :
    Disjoint (curtailScopeAgainst scope ((colourCurtailCompleteRun G C schedule order).2.2 u) u)
      (curtailScopeAgainst scope ((colourCurtailCompleteRun G C schedule order).2.2 v) v) := by
  rcases curtailedBy_colourCurtailCompleteRun_exclusive_of_adj G C order hnd hu hv huv with
    ⟨h, _⟩ | ⟨h, _⟩
  · exact disjoint_curtailScopeAgainst_of_mem scope (.inl h)
  · exact disjoint_curtailScopeAgainst_of_mem scope (.inr h)

theorem activeConflictGraph_colourCurtailCompleteRun_eq_bot (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (scope : V → Set S) (order : List V)
    {schedule : List α} (hnd : schedule.Nodup) (hcov : ∀ v : V, C v ∈ schedule) :
    activeConflictGraph G (fun v ↦ curtailScopeAgainst scope
      ((colourCurtailCompleteRun G C schedule order).2.2 v) v) = ⊥ := by
  refine activeConflictGraph_curtailScopeAgainst_eq_bot scope fun u v huv ↦ ?_
  have huniv := admitted_colourCurtailCompleteRun_eq_univ G C order hnd hcov
  rcases curtailedBy_colourCurtailCompleteRun_exclusive_of_adj G C order hnd
    (huniv ▸ Finset.mem_univ u) (huniv ▸ Finset.mem_univ v) huv with ⟨h, _⟩ | ⟨h, _⟩
  · exact .inl h
  · exact .inr h

/-! ### 4. Relative Algorithm Performance, Edge Conservation, and Promotion Counterexample -/

/-- Total pairwise curtailments across all vertices equals `#G.edgeFinset` in both algorithms. -/
theorem sum_card_curtailedBy_colourCurtailRun_eq_card_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) {schedule : List α} (hnd : schedule.Nodup)
    (hcov : ∀ v : V, C v ∈ schedule) :
    ∑ v : V, #((colourCurtailRun G C schedule).2 v) = #G.edgeFinset := by
  have huniv := admitted_colourCurtailRun_eq_univ G C hcov
  refine sum_card_curtailed_eq_card_edgeFinset G (fun v w hw ↦ ?_) (fun u v huv ↦ ?_)
  · rw [curtailedBy_colourCurtailRun_eq G C hnd v] at hw
    simp only [hcov v, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hw; exact hw.1
  · rcases curtailedBy_colourCurtailRun_exclusive_of_adj G C hnd
      (huniv ▸ Finset.mem_univ u) (huniv ▸ Finset.mem_univ v) huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2]

theorem sum_card_curtailedBy_colourCurtailCompleteRun_eq_card_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (order : List V) {schedule : List α}
    (hnd : schedule.Nodup) (hcov : ∀ v : V, C v ∈ schedule) :
    ∑ v : V, #((colourCurtailCompleteRun G C schedule order).2.2 v) = #G.edgeFinset := by
  have huniv := admitted_colourCurtailCompleteRun_eq_univ G C order hnd hcov
  refine sum_card_curtailed_eq_card_edgeFinset G (fun v w hw ↦ ?_) (fun u v huv ↦ ?_)
  · have hex := curtailedBy_colourCurtailCompleteRun_eq G C order hnd v
    dsimp only at hex; rw [hex] at hw; split_ifs at hw
    · exact ((Finset.mem_filter.mp hw).2).1
    · simp at hw
  · rcases curtailedBy_colourCurtailCompleteRun_exclusive_of_adj G C order hnd
      (huniv ▸ Finset.mem_univ u) (huniv ▸ Finset.mem_univ v) huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2]

theorem sum_card_curtailedBy_colourCurtailCompleteRun_eq_colourCurtailRun (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (order : List V) {schedule : List α}
    (hnd : schedule.Nodup) (hcov : ∀ v : V, C v ∈ schedule) :
    ∑ v : V, #((colourCurtailCompleteRun G C schedule order).2.2 v) =
      ∑ v : V, #((colourCurtailRun G C schedule).2 v) := by
  rw [sum_card_curtailedBy_colourCurtailCompleteRun_eq_card_edgeFinset G C order hnd hcov,
    sum_card_curtailedBy_colourCurtailRun_eq_card_edgeFinset G C hnd hcov]

/-- **Sharp Promotion Monotonicity**: if no neighbour `w` of `v` originally scheduled after `v` is
promoted ahead of `v`'s completed colour in `ColourCurtailComplete`, then `v`'s curtailment set in
`ColourCurtailComplete` is a subset of its curtailment set in `ColourCurtail`. -/
theorem curtailedBy_colourCurtailCompleteRun_subset_of_no_promoted_neighbor (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (order : List V) {schedule : List α}
    (hnd : schedule.Nodup) (hcov : ∀ u : V, C u ∈ schedule) {v : V}
    (hno_jump : ∀ w : V, G.Adj v w → schedule.idxOf (C v) < schedule.idxOf (C w) →
      schedule.idxOf ((colourCurtailCompleteRun G C schedule order).1 v) ≤
        schedule.idxOf ((colourCurtailCompleteRun G C schedule order).1 w)) :
    (colourCurtailCompleteRun G C schedule order).2.2 v ⊆ (colourCurtailRun G C schedule).2 v := by
  intro w hw; have hex_ccc := curtailedBy_colourCurtailCompleteRun_eq G C order hnd v
  dsimp only at hex_ccc; rw [hex_ccc] at hw; split_ifs at hw with hsv
  · obtain ⟨hvw, -, hlt_ccc⟩ := (Finset.mem_filter.mp hw).2
    rw [curtailedBy_colourCurtailRun_eq G C hnd v]
    simp only [hcov v, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hvw, hcov w, ?_⟩
    have hne : schedule.idxOf (C w) ≠ schedule.idxOf (C v) := fun heq ↦
      C.valid hvw.symm ((List.idxOf_inj (hcov w)).mp heq)
    exact (lt_or_gt_of_ne hne).elim id fun hgt ↦ (hlt_ccc.not_ge (hno_jump w hvw hgt)).elim
  · simp at hw

end ColourCurtailComplete

/-- Six-vertex conflict graph and surjective proper `4`-colouring witnessing that an
earlier-admitted promoted norm can undergo strictly more curtailments. -/
def curtailPromoGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5)) ∨ (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (u = 2 ∧ v = 3)) ∨
    ((v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) ∨ (v = 2 ∧ u = 3))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> simp at h⟩
@[simp, grind =] theorem curtailPromoGraph_adj (u v : Fin 6) : curtailPromoGraph.Adj u v ↔
    ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 5)) ∨ (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (u = 2 ∧ v = 3)) ∨
    ((v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) ∨ (v = 2 ∧ u = 3)) :=
  .rfl
instance instDecidableRelCurtailPromoGraphAdj : DecidableRel curtailPromoGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (curtailPromoGraph_adj u v).symm

/-- Surjective proper `4`-colouring `![0, 1, 2, 3, 2, 2]` of `curtailPromoGraph`. -/
@[expose] def curtailPromoColoring : curtailPromoGraph.Coloring (Fin 4) :=
  Coloring.mk ![0, 1, 2, 3, 2, 2] fun {u v} huv ↦ by fin_cases u <;> fin_cases v <;> simp_all
theorem surjective_curtailPromoColoring : Function.Surjective curtailPromoColoring := fun c ↦ by
  fin_cases c <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]

private lemma promo_score_nat (c : Fin 4) : (∑ v ∈ colourClassFinset curtailPromoColoring c,
    #(Finset.univ.filter fun v' : Fin 6 ↦ curtailPromoGraph.Adj v v' ∧ v < v')) = ![4, 2, 1, 0] c :=
  by fin_cases c <;> decide

private lemma promo_colourPrefLe_iff (c₁ c₂ : Fin 4) :
    colourPrefLe curtailPromoGraph curtailPromoColoring
      (lexPosteriorHeuristic (id : Fin 6 → Fin 6)) c₁ c₂ ↔ c₁ ≤ c₂ := by
  have hscore (c : Fin 4) : lexPosteriorHeuristic (id : Fin 6 → Fin 6) curtailPromoGraph
      curtailPromoColoring c = ((![4, 2, 1, 0] c : ℕ) : ℝ) := by
    rw [lexPosteriorHeuristic_apply]; simp only [id_eq, ← Nat.cast_sum]
    exact congrArg Nat.cast (promo_score_nat c)
  rw [colourPrefLe_iff, hscore c₁, hscore c₂, Nat.cast_le]
  fin_cases c₁ <;> fin_cases c₂ <;> decide

/-- Under `lexPosteriorHeuristic id`, `curtailPromoColoring` has strictly descending colour scores
`4 > 2 > 1 > 0`, making `[0, 1, 2, 3]` the unique descending heuristic colour schedule. -/
theorem isDescendingColourSchedule_curtailPromo_iff (schedule : List (Fin 4)) :
    IsDescendingColourSchedule curtailPromoGraph curtailPromoColoring
      (lexPosteriorHeuristic (id : Fin 6 → Fin 6)) Finset.univ schedule ↔ schedule = [0, 1, 2, 3] :=
  ⟨fun hs ↦ by
    have hlen : schedule.length = 4 := hs.length_eq_card.trans (by decide)
    rcases schedule with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | _⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨hab_nd, hnd1⟩ := List.nodup_cons.mp hs.nodup
    obtain ⟨hbd_nd, hnd2⟩ := List.nodup_cons.mp hnd1
    obtain ⟨hde_nd, -⟩ := List.nodup_cons.mp hnd2
    obtain ⟨hp1, hpr1⟩ := List.pairwise_cons.mp hs.pairwise
    obtain ⟨hp2, hpr2⟩ := List.pairwise_cons.mp hpr1
    obtain ⟨hp3, -⟩ := List.pairwise_cons.mp hpr2
    have hab : a < b := lt_of_le_of_ne ((promo_colourPrefLe_iff a b).mp (hp1 b (by simp)))
      fun h ↦ hab_nd (by simp [h])
    have hbd : b < d := lt_of_le_of_ne ((promo_colourPrefLe_iff b d).mp (hp2 d (by simp)))
      fun h ↦ hbd_nd (by simp [h])
    have hde : d < e := lt_of_le_of_ne ((promo_colourPrefLe_iff d e).mp (hp3 e (by simp)))
      fun h ↦ hde_nd (by simp [h])
    have := a.isLt; have := b.isLt; have := d.isLt; have := e.isLt
    rw [Fin.lt_def] at hab hbd hde
    simp [show a = 0 from Fin.ext (by omega), show b = 1 from Fin.ext (by omega),
      show d = 2 from Fin.ext (by omega), show e = 3 from Fin.ext (by omega)],
  fun heq ↦ by
    subst heq; rw [isDescendingColourSchedule_iff]
    refine ⟨by decide, fun c ↦ by fin_cases c <;> decide, ?_⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, promo_colourPrefLe_iff]; decide⟩

/-- **Counterexample to Unqualified Pointwise Promotion Monotonicity**: on `curtailPromoGraph`
with surjective proper `4`-colouring `curtailPromoColoring` and `lexPosteriorHeuristic id`
(unique tie-free schedule `[0, 1, 2, 3]`), norm `2` is promoted from the third iteration (`c = 2`)
to an earlier second iteration (`c = 1`) by completion, yet its curtailment set grows strictly from
`{0}` (`1` norm) in `ColourCurtail` to `{0, 3}` (`2` norms) in `ColourCurtailComplete`, and its
curtailed active scope strictly shrinks on concrete interval scopes. -/
theorem exists_promoted_vertex_more_curtailed_colourCurtailComplete :
    let sched : List (Fin 4) := [0, 1, 2, 3]
    let ord : List (Fin 6) := [0, 1, 2, 3, 4, 5]
    IsDescendingColourSchedule curtailPromoGraph curtailPromoColoring
        (lexPosteriorHeuristic (id : Fin 6 → Fin 6)) Finset.univ sched ∧
      (∀ s, IsDescendingColourSchedule curtailPromoGraph curtailPromoColoring
        (lexPosteriorHeuristic (id : Fin 6 → Fin 6)) Finset.univ s ↔ s = sched) ∧
      ord.Nodup ∧ (∀ v : Fin 6, v ∈ ord) ∧
      ∃ v : Fin 6,
        sched.idxOf
            ((colourCurtailCompleteRun curtailPromoGraph curtailPromoColoring sched ord).1 v) <
          sched.idxOf (curtailPromoColoring v) ∧
        #((colourCurtailRun curtailPromoGraph curtailPromoColoring sched).2 v) <
          #((colourCurtailCompleteRun curtailPromoGraph curtailPromoColoring sched ord).2.2 v) ∧
        ∃ scope : Fin 6 → Set ℝ,
          curtailScopeAgainst scope
            ((colourCurtailCompleteRun curtailPromoGraph curtailPromoColoring sched ord).2.2 v) v ⊂
          curtailScopeAgainst scope
            ((colourCurtailRun curtailPromoGraph curtailPromoColoring sched).2 v) v := by
  have hcc : (colourCurtailRun curtailPromoGraph curtailPromoColoring [0, 1, 2, 3]).2 2 = {0} :=
    by decide
  have hccc : (colourCurtailCompleteRun curtailPromoGraph curtailPromoColoring [0, 1, 2, 3]
      [0, 1, 2, 3, 4, 5]).2.2 2 = {0, 3} := by decide
  refine ⟨(isDescendingColourSchedule_curtailPromo_iff [0, 1, 2, 3]).mpr rfl,
    isDescendingColourSchedule_curtailPromo_iff, by decide, fun v ↦ by fin_cases v <;> decide,
    2, by decide, by rw [hcc, hccc]; decide, ?_⟩
  rw [hcc, hccc]
  let sc : Fin 6 → Set ℝ := fun u ↦
    if u = 0 then Set.Icc 0 1 else if u = 3 then Set.Icc 2 3 else Set.Icc 0 3
  refine ⟨sc, ⟨curtailScopeAgainst_anti sc (by decide) 2, fun hsub ↦ ?_⟩⟩
  have hmem : (5 / 2 : ℝ) ∈ curtailScopeAgainst sc {0} 2 := by
    rw [mem_curtailScopeAgainst_iff]; refine ⟨by dsimp only [sc]; norm_num, fun w hw ↦ ?_⟩
    rw [Finset.mem_singleton.mp hw]; dsimp only [sc]; simp only [↓reduceIte, Set.mem_Icc]; norm_num
  have hnot : (5 / 2 : ℝ) ∉ curtailScopeAgainst sc {0, 3} 2 := by
    rw [mem_curtailScopeAgainst_iff]; rintro ⟨-, hall⟩
    have h3ne0 : (3 : Fin 6) ≠ 0 := by decide
    exact hall 3 (by decide)
      (by dsimp only [sc]; simp only [h3ne0, ↓reduceIte, Set.mem_Icc]; norm_num)
  exact hnot (hsub hmem)

/-! ### 5. Cubic Worst-Case Loop Complexity of `ColourCurtailComplete` -/

section Complexity
variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]

/-- Elementary adjacency/colour-check count performed by one outer iteration of
`ColourCurtailComplete`. -/
def colourCurtailCompleteStepSteps (G : SimpleGraph V) [DecidableRel G.Adj] (order : List V)
    (s : CurtailCompleteState G α) (c : α) : ℕ :=
  let unadmitted := order.filter fun v ↦ v ∉ s.2.1
  let V' := colourClassFinset (curtailCompleteColoring G s.1 c unadmitted) c
  unadmitted.length * Fintype.card V + #V' * #s.2.1
/-- Total nested-loop step count of `ColourCurtailComplete` across `schedule`. -/
def colourCurtailCompleteLoopSteps (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring α)
    (schedule : List α) (order : List V) : ℕ :=
  (schedule.foldl (fun acc c ↦ (colourCurtailCompleteStep G order acc.1 c,
    acc.2 + colourCurtailCompleteStepSteps G order acc.1 c)) (initCurtailCompleteState C, 0)).2

theorem colourCurtailCompleteStepSteps_le_two_mul_card_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    {order : List V} (hord : order.Nodup) (s : CurtailCompleteState G α) (c : α) :
    colourCurtailCompleteStepSteps G order s c ≤ 2 * Fintype.card V ^ 2 := by
  dsimp only [colourCurtailCompleteStepSteps]
  have hlen : (order.filter fun v ↦ v ∉ s.2.1).length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup (hord.filter _)]; exact Finset.card_le_univ _
  have h1 : (order.filter fun v ↦ v ∉ s.2.1).length * Fintype.card V ≤ Fintype.card V ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_right _ hlen
  have h2 : #(colourClassFinset (curtailCompleteColoring G s.1 c
      (order.filter fun v ↦ v ∉ s.2.1)) c) * #s.2.1 ≤ Fintype.card V ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)
  omega

theorem colourCurtailCompleteLoopSteps_le_two_mul_length_mul_card_sq (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) (schedule : List α) {order : List V}
    (hord : order.Nodup) : colourCurtailCompleteLoopSteps G C schedule order ≤
      2 * schedule.length * Fintype.card V ^ 2 := by
  have hfold : ∀ (L : List α) (s : CurtailCompleteState G α) (acc : ℕ),
      (L.foldl (fun p c ↦ (colourCurtailCompleteStep G order p.1 c,
        p.2 + colourCurtailCompleteStepSteps G order p.1 c)) (s, acc)).2 ≤
        acc + L.length * (2 * Fintype.card V ^ 2) := fun L ↦ by
    induction L with
    | nil => intro s acc; simp
    | cons c rest ih =>
      intro s acc; rw [List.foldl_cons]
      have hstep := colourCurtailCompleteStepSteps_le_two_mul_card_sq G hord s c
      have hrec := ih (colourCurtailCompleteStep G order s c)
        (acc + colourCurtailCompleteStepSteps G order s c)
      simp only [List.length_cons, Nat.succ_mul] at hrec ⊢; omega
  have h := hfold schedule (initCurtailCompleteState C) 0
  dsimp only [colourCurtailCompleteLoopSteps]; linarith

/-- **Worst-case `2 n^3` bound**: whenever `schedule.length ≤ |V|` and `order.Nodup`,
`colourCurtailCompleteLoopSteps` is bounded by `2 * |V|^3`. -/
theorem colourCurtailCompleteLoopSteps_le_two_mul_card_pow_three (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) {schedule : List α}
    (hsched : schedule.length ≤ Fintype.card V) {order : List V} (hord : order.Nodup) :
    colourCurtailCompleteLoopSteps G C schedule order ≤ 2 * Fintype.card V ^ 3 := by
  refine (colourCurtailCompleteLoopSteps_le_two_mul_length_mul_card_sq G C schedule hord).trans ?_
  calc 2 * schedule.length * Fintype.card V ^ 2
      = 2 * (schedule.length * Fintype.card V ^ 2) := Nat.mul_assoc _ _ _
    _ ≤ 2 * (Fintype.card V * Fintype.card V ^ 2) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hsched)
    _ = 2 * Fintype.card V ^ 3 := by ring

theorem colourCurtailCompleteLoopSteps_le_two_mul_card_pow_three_of_image (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Coloring α) {h : ColourHeuristic V α} {schedule : List α}
    (hs : IsDescendingColourSchedule G C h (Finset.univ.image C) schedule) {order : List V}
    (hord : order.Nodup) :
    colourCurtailCompleteLoopSteps G C schedule order ≤ 2 * Fintype.card V ^ 3 :=
  colourCurtailCompleteLoopSteps_le_two_mul_card_pow_three G C
    (hs.length_eq_card.le.trans (Finset.card_image_le.trans_eq Finset.card_univ)) hord

end Complexity

/-- Worst-case nested-loop step count of `ColourCurtailComplete` over all `n`-vertex conflict
graphs, `n`-colourings, duplicate-free colour schedules, and duplicate-free vertex orders. -/
noncomputable def worstCaseCurtailCompleteSteps (n : ℕ) : ℕ :=
  sSup {steps : ℕ | ∃ (G : SimpleGraph (Fin n)) (hDec : DecidableRel G.Adj)
    (C : G.Coloring (Fin n)) (schedule order : List (Fin n)), schedule.Nodup ∧ order.Nodup ∧
      steps = @colourCurtailCompleteLoopSteps (Fin n) (Fin n) inferInstance inferInstance
        inferInstance G hDec C schedule order}

theorem colourCurtailCompleteLoopSteps_le_worstCase {n : ℕ} (G : SimpleGraph (Fin n))
    [hDec : DecidableRel G.Adj] (C : G.Coloring (Fin n)) {schedule order : List (Fin n)}
    (hsched : schedule.Nodup) (hord : order.Nodup) :
    colourCurtailCompleteLoopSteps G C schedule order ≤ worstCaseCurtailCompleteSteps n := by
  dsimp only [worstCaseCurtailCompleteSteps]
  refine le_csSup ⟨2 * n ^ 3, ?_⟩ ⟨G, hDec, C, schedule, order, hsched, hord, rfl⟩
  rintro _ ⟨G', hDec', C', s', o', hs', ho', rfl⟩
  have hlen : s'.length ≤ Fintype.card (Fin n) := by
    rw [← List.toFinset_card_of_nodup hs']; exact Finset.card_le_univ _
  simpa only [Fintype.card_fin] using
    @colourCurtailCompleteLoopSteps_le_two_mul_card_pow_three (Fin n) (Fin n) inferInstance
      inferInstance inferInstance G' hDec' C' s' hlen o' ho'

theorem worstCaseCurtailCompleteSteps_le_two_mul_pow_three (n : ℕ) :
    worstCaseCurtailCompleteSteps n ≤ 2 * n ^ 3 := by
  refine csSup_le' ?_
  rintro _ ⟨G, hDec, C, schedule, order, hsched, hord, rfl⟩
  have hlen : schedule.length ≤ Fintype.card (Fin n) := by
    rw [← List.toFinset_card_of_nodup hsched]; exact Finset.card_le_univ _
  simpa only [Fintype.card_fin] using
    @colourCurtailCompleteLoopSteps_le_two_mul_card_pow_three (Fin n) (Fin n) inferInstance
      inferInstance inferInstance G hDec C schedule hlen order hord

/-- **Asymptotic `\mathcal{O}(n^3)` worst-case loop complexity** of `ColourCurtailComplete`. -/
theorem isBigO_worstCaseCurtailCompleteSteps_pow_three :
    (fun n : ℕ ↦ (worstCaseCurtailCompleteSteps n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun n ↦ ?_)
  have hle : (worstCaseCurtailCompleteSteps n : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by
    exact_mod_cast worstCaseCurtailCompleteSteps_le_two_mul_pow_three n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3)]
  exact hle

end Papers.arxiv_2501_11799
end
