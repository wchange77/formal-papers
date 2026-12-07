module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derek Egolf, Stavros Tripakis,
   "Accelerating Protocol Synthesis and Detecting Unrealizability with Interpretation
   Reduction", arXiv:2501.14585v1, https://arxiv.org/abs/2501.14585. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14585.Protocol
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.FinRange

/-!
# Pruning Constraints and Exact Counterexample Generalization

This module formalizes the pruning-constraint syntax, semantics, interpretation extraction
(`interp`), parametric gadgets (`χ_move`, `χ_disable`, `χ_enable`), counterexample
generalization (`π_safe`, `π_dead`, `π_live`, `π_stut`, `π_stut_alt`, and `Generalize`),
exactness, and all pruning theorems from Section 4, Section 5 (`lem:interp-equiv`), and
Appendix A (`lem:pruning-stut-alt`) of `arXiv:2501.14585v1`.

## Main definitions

- `PruningConstraint`, `PruningConstraint.Satisfies`, `PruningConstraint.interps`, and
  `PruningConstraint.interpList`: pruning-constraint AST, satisfaction, and interpretations.
- `chiMove`, `chiDisable`, `chiEnable`: the three parametric pruning gadgets (`main.tex:614-620`).
- `piSafe`, `piDead`, `piLive`, `piStut`, `piStutAlt`, and `generalize`: counterexample
  generalization constraints (plus literal source variants `piLiveLiteral` and
  `piStutAltLiteral` used for counterexample verification in `Witnesses.lean`).
- `IsUnderPruning`, `IsOverPruning`, `IsExactPruning`: exactness notions (`main.tex:801-808`).

## Main results

- `PruningConstraint.satisfies_iff_of_interpEquiv`: Lemma 5 (`lem:interp-equiv`,
  `main.tex:958-962`).
- `satisfies_piSafe_iff` and `piSafe_isExact`: Lemma 1 (`lem:pruning-safe`, `main.tex:703-709`).
- `satisfies_piDead_iff` and `piDead_isExact`: Lemma 2 (`lem:pruning-dead`, `main.tex:715-721`).
- `satisfies_piLive_iff` and `piLive_isExact`: Lemma 3 (`lem:pruning-live`, `main.tex:727-733`,
  with the repaired `Acts_strong` / `Acts_weak` excluding actions taken in the loop).
- `pruning_stut`: Lemma 4 (`lem:pruning-stut`, `main.tex:739-746`).
- `generalize_forward`: Theorem 1 (`thm:pruning-forward`, `main.tex:752-759`).
- `generalize_backward`: Theorem 2 (`thm:pruning-backward`, `main.tex:771-780`).
- `satisfies_piStutAlt_iff` and `piStutAlt_isExact`: Lemma 8 (Appendix A, `lem:pruning-stut-alt`,
  `main.tex:1479-1485`, with `χ_deadlocked` repaired to quantify over can-enable actions).
-/

public section

namespace Papers.arxiv_2501_14585

universe u₁ u₂ u₃ u₄ v w t

/-- Syntax of pruning constraints over a protocol sketch `S` (`main.tex:583-590`),
together with logical constants `top` and `bot` for empty conjunctions and disjunctions. -/
inductive PruningConstraint {Var : Type u₁} {Act : Type u₂} {DataSrt : Type u₃}
    {DataVal : DataSrt → Type w}
    {Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v}
    (S : ProtocolSketch Var Act DataSrt DataVal Op) where
  /-- Empty conjunction (always satisfied). -/
  | top
  /-- Empty disjunction (never satisfied). -/
  | bot
  /-- Atomic inequality constraint `h(α) ≠ c`. -/
  | ne (h : S.Hole) (α : S.State) (c : SortVal DataVal (S.holeSrt h))
  /-- Disjunction `π₁ ∨ π₂`. -/
  | or (π₁ π₂ : PruningConstraint S)
  /-- Conjunction `π₁ ∧ π₂`. -/
  | and (π₁ π₂ : PruningConstraint S)

namespace PruningConstraint

variable {Var : Type u₁} {Act : Type u₂} {DataSrt : Type u₃}
variable {DataVal : DataSrt → Type w}
variable {Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v}
variable {S : ProtocolSketch Var Act DataSrt DataVal Op}

/-- Big disjunction over a finite list of pruning constraints. -/
def any (l : List (PruningConstraint S)) : PruningConstraint S :=
  l.foldr .or .bot

/-- Big conjunction over a finite list of pruning constraints. -/
def all (l : List (PruningConstraint S)) : PruningConstraint S :=
  l.foldr .and .top

/-- Satisfaction of a pruning constraint by a completion `e` (`main.tex:593-598`). -/
def Satisfies (e : Completion S) : PruningConstraint S → Prop
  | .top => True
  | .bot => False
  | .ne h α c => e.evalHole h α ≠ c
  | .or π₁ π₂ => π₁.Satisfies e ∨ π₂.Satisfies e
  | .and π₁ π₂ => π₁.Satisfies e ∧ π₂.Satisfies e

/-- `top` is always satisfied. -/
@[simp]
theorem satisfies_top (e : Completion S) : (PruningConstraint.top (S := S)).Satisfies e :=
  trivial

/-- `bot` is never satisfied. -/
@[simp]
theorem satisfies_bot (e : Completion S) : ¬ (PruningConstraint.bot (S := S)).Satisfies e :=
  id

/-- Satisfaction of an atomic constraint `h(α) ≠ c`. -/
@[simp]
theorem satisfies_ne (e : Completion S) (h : S.Hole) (α : S.State)
    (c : SortVal DataVal (S.holeSrt h)) :
    (PruningConstraint.ne h α c).Satisfies e ↔ e.evalHole h α ≠ c := by rfl

/-- Satisfaction of a disjunction. -/
@[simp]
theorem satisfies_or (e : Completion S) (π₁ π₂ : PruningConstraint S) :
    (PruningConstraint.or π₁ π₂).Satisfies e ↔ π₁.Satisfies e ∨ π₂.Satisfies e := by rfl

/-- Satisfaction of a conjunction. -/
@[simp]
theorem satisfies_and (e : Completion S) (π₁ π₂ : PruningConstraint S) :
    (PruningConstraint.and π₁ π₂).Satisfies e ↔ π₁.Satisfies e ∧ π₂.Satisfies e := by rfl

/-- Characterization of satisfaction for `PruningConstraint.any`. -/
theorem satisfies_any_iff (e : Completion S) (l : List (PruningConstraint S)) :
    (any l).Satisfies e ↔ ∃ π ∈ l, π.Satisfies e := by
  induction l with
  | nil => simp [any]
  | cons hd tl ih =>
    simp only [any, List.foldr_cons, satisfies_or, List.mem_cons]
    change hd.Satisfies e ∨ (any tl).Satisfies e ↔ _
    rw [ih]
    constructor
    · rintro (h | ⟨π, hmem, hsat⟩)
      · exact ⟨hd, Or.inl rfl, h⟩
      · exact ⟨π, Or.inr hmem, hsat⟩
    · rintro ⟨π, rfl | hmem, hsat⟩
      · exact Or.inl hsat
      · exact Or.inr ⟨π, hmem, hsat⟩

/-- Characterization of satisfaction for `PruningConstraint.any` over a mapped list. -/
theorem satisfies_any_map_iff {α : Type*} (e : Completion S) (l : List α)
    (f : α → PruningConstraint S) :
    (any (l.map f)).Satisfies e ↔ ∃ x ∈ l, (f x).Satisfies e := by
  rw [satisfies_any_iff]
  constructor
  · rintro ⟨_, hmem, hsat⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
    exact ⟨x, hx, hsat⟩
  · rintro ⟨x, hx, hsat⟩
    exact ⟨f x, List.mem_map.mpr ⟨x, hx, rfl⟩, hsat⟩

/-- Characterization of satisfaction for `PruningConstraint.all`. -/
theorem satisfies_all_iff (e : Completion S) (l : List (PruningConstraint S)) :
    (all l).Satisfies e ↔ ∀ π ∈ l, π.Satisfies e := by
  induction l with
  | nil => simp [all]
  | cons hd tl ih =>
    simp only [all, List.foldr_cons, satisfies_and, List.mem_cons]
    change hd.Satisfies e ∧ (all tl).Satisfies e ↔ _
    rw [ih]
    constructor
    · rintro ⟨h1, h2⟩ π (rfl | hmem)
      · exact h1
      · exact h2 π hmem
    · intro h
      exact ⟨h hd (Or.inl rfl), fun π hmem ↦ h π (Or.inr hmem)⟩

/-- Characterization of satisfaction for `PruningConstraint.all` over a mapped list. -/
theorem satisfies_all_map_iff {α : Type*} (e : Completion S) (l : List α)
    (f : α → PruningConstraint S) :
    (all (l.map f)).Satisfies e ↔ ∀ x ∈ l, (f x).Satisfies e := by
  rw [satisfies_all_iff]
  constructor
  · intro h x hx
    exact h (f x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h _ hmem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
    exact h x hx

/-- Set of interpretations `interp(π)` appearing in a pruning constraint (`main.tex:946-950`). -/
def interps : PruningConstraint S → Set S.State
  | .top => ∅
  | .bot => ∅
  | .ne _ α _ => {α}
  | .or π₁ π₂ => π₁.interps ∪ π₂.interps
  | .and π₁ π₂ => π₁.interps ∪ π₂.interps

/-- Finite list of interpretations appearing in a pruning constraint. -/
def interpList : PruningConstraint S → List S.State
  | .top => []
  | .bot => []
  | .ne _ α _ => [α]
  | .or π₁ π₂ => π₁.interpList ++ π₂.interpList
  | .and π₁ π₂ => π₁.interpList ++ π₂.interpList

/-- `interps` of `top` is empty. -/
@[simp]
theorem interps_top : (PruningConstraint.top (S := S)).interps = ∅ := by rfl

/-- `interps` of `bot` is empty. -/
@[simp]
theorem interps_bot : (PruningConstraint.bot (S := S)).interps = ∅ := by rfl

/-- `interps` of `ne h α c` is `{α}`. -/
@[simp]
theorem interps_ne (h : S.Hole) (α : S.State) (c : SortVal DataVal (S.holeSrt h)) :
    (PruningConstraint.ne h α c).interps = {α} := by rfl

/-- `interps` of `or` is the union. -/
@[simp]
theorem interps_or (π₁ π₂ : PruningConstraint S) :
    (PruningConstraint.or π₁ π₂).interps = π₁.interps ∪ π₂.interps := by rfl

/-- `interps` of `and` is the union. -/
@[simp]
theorem interps_and (π₁ π₂ : PruningConstraint S) :
    (PruningConstraint.and π₁ π₂).interps = π₁.interps ∪ π₂.interps := by rfl

/-- Membership in `π.interpList` coincides with membership in `π.interps`. -/
theorem mem_interpList_iff (π : PruningConstraint S) (α : S.State) :
    α ∈ π.interpList ↔ α ∈ π.interps := by
  induction π with
  | top => simp [interpList, interps]
  | bot => simp [interpList, interps]
  | ne h β c => simp [interpList, interps]
  | or π₁ π₂ ih₁ ih₂ => simp [interpList, interps, ih₁, ih₂]
  | and π₁ π₂ ih₁ ih₂ => simp [interpList, interps, ih₁, ih₂]

/-- Monotonic form of Lemma 5: if `e₁ ≡_𝒜 e₂` and `interp(π) ⊆ 𝒜`, then `e₁ ⊨ π ↔ e₂ ⊨ π`. -/
theorem satisfies_iff_of_interpEquiv_superset {π : PruningConstraint S} {𝒜 : Set S.State}
    (hsub : π.interps ⊆ 𝒜) {e₁ e₂ : Completion S} (heq : Completion.InterpEquiv 𝒜 e₁ e₂) :
    π.Satisfies e₁ ↔ π.Satisfies e₂ := by
  induction π with
  | top => simp
  | bot => simp
  | ne h α c =>
    have hα : α ∈ 𝒜 := hsub (Set.mem_singleton α)
    have heval : e₁.evalHole h α = e₂.evalHole h α :=
      (Completion.interpEquiv_iff 𝒜 e₁ e₂).mp heq h α hα
    simp [heval]
  | or π₁ π₂ ih₁ ih₂ =>
    have h₁ := ih₁ (Set.Subset.trans Set.subset_union_left hsub)
    have h₂ := ih₂ (Set.Subset.trans Set.subset_union_right hsub)
    simp [h₁, h₂]
  | and π₁ π₂ ih₁ ih₂ =>
    have h₁ := ih₁ (Set.Subset.trans Set.subset_union_left hsub)
    have h₂ := ih₂ (Set.Subset.trans Set.subset_union_right hsub)
    simp [h₁, h₂]

/-- **Lemma 5** (`lem:interp-equiv`, `main.tex:958-962`):
Suppose `e₁ ≡_𝒜 e₂` with `𝒜 = interp(π)`. Then `e₁ ⊨ π` if and only if `e₂ ⊨ π`. -/
theorem satisfies_iff_of_interpEquiv {π : PruningConstraint S} {𝒜 : Set S.State}
    (h𝒜 : 𝒜 = π.interps) {e₁ e₂ : Completion S} (heq : Completion.InterpEquiv 𝒜 e₁ e₂) :
    π.Satisfies e₁ ↔ π.Satisfies e₂ :=
  satisfies_iff_of_interpEquiv_superset (h𝒜 ▸ Set.Subset.rfl) heq

end PruningConstraint

section Generalization

variable {Var : Type u₁} {Act : Type u₂} {DataSrt : Type u₃}
variable {DataVal : DataSrt → Type w}
variable {Op : (n : ℕ) → (Fin n → Option DataSrt) → Option DataSrt → Type v}

/-- Noncomputable list of all elements of a finite type satisfying predicate `p`. -/
private noncomputable def filterList {α : Type*} [Fintype α] (p : α → Prop) : List α := by
  classical
  exact (Finset.univ.filter p).toList

private theorem mem_filterList_iff {α : Type*} [Fintype α] (p : α → Prop) (x : α) :
    x ∈ filterList p ↔ p x := by
  classical
  simp [filterList]

/-- List of all pre-holes belonging to action `a`. -/
noncomputable def preHolesOf
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype S.PreHole] (a : Act) : List S.PreHole :=
  filterList (fun h ↦ S.preAction h = a)

/-- Membership in `preHolesOf S a`. -/
theorem mem_preHolesOf_iff
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype S.PreHole] (a : Act) (h : S.PreHole) :
    h ∈ preHolesOf S a ↔ S.preAction h = a :=
  mem_filterList_iff (fun h' ↦ S.preAction h' = a) h

/-- List of all post-holes belonging to action `a`. -/
noncomputable def postHolesOf
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] [Fintype Var] (a : Act) : List S.PostHole :=
  filterList (fun h : S.PostHole ↦ h.action = a)

/-- Membership in `postHolesOf S a`. -/
theorem mem_postHolesOf_iff
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] [Fintype Var] (a : Act) (h : S.PostHole) :
    h ∈ postHolesOf S a ↔ h.action = a :=
  mem_filterList_iff (fun (h' : S.PostHole) ↦ h'.action = a) h

/-- List of all can-enable actions at state `s` (`Acts_dead`, `main.tex:655-657`). -/
noncomputable def canEnableActs
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] (s : S.State) : List Act :=
  filterList (fun a ↦ S.CanEnable a s)

/-- Membership in `canEnableActs S s`. -/
theorem mem_canEnableActs_iff
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] (s : S.State) (a : Act) :
    a ∈ canEnableActs S s ↔ S.CanEnable a s :=
  mem_filterList_iff (fun a' ↦ S.CanEnable a' s) a

/-- The `χ_move(Acts, Ξ, e)` gadget (`main.tex:614-615`): some action in `acts`, state in
`states`, and post-hole of that action evaluates differently from `e`. -/
noncomputable def chiMove
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var]
    (acts : List Act) (states : List S.State) (e : Completion S) : PruningConstraint S :=
  PruningConstraint.any (acts.map fun a ↦
    PruningConstraint.any (states.map fun s ↦
      PruningConstraint.any ((postHolesOf S a).map fun h ↦
        .ne (.post h) s (e.evalHole (.post h) s))))

/-- Satisfaction characterization for `chiMove`. -/
theorem satisfies_chiMove_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var]
    (acts : List Act) (states : List S.State) (e₁ e₂ : Completion S) :
    (chiMove acts states e₁).Satisfies e₂ ↔
      ∃ a ∈ acts, ∃ s ∈ states, ∃ h : S.PostHole,
        h.action = a ∧ e₂.evalHole (.post h) s ≠ e₁.evalHole (.post h) s := by
  simp only [chiMove, PruningConstraint.satisfies_any_map_iff, PruningConstraint.satisfies_ne,
    mem_postHolesOf_iff]

/-- The `χ_disable(Acts, Ξ)` gadget (`main.tex:616-617`): some action in `acts`, state in
`states`, and pre-hole of that action does not evaluate to `true`. -/
noncomputable def chiDisable
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype S.PreHole]
    (acts : List Act) (states : List S.State) : PruningConstraint S :=
  PruningConstraint.any (acts.map fun a ↦
    PruningConstraint.any (states.map fun s ↦
      PruningConstraint.any ((preHolesOf S a).map fun h ↦
        .ne (.pre h) s (ULift.up true))))

/-- Satisfaction characterization for `chiDisable`. -/
theorem satisfies_chiDisable_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype S.PreHole]
    (acts : List Act) (states : List S.State) (e : Completion S) :
    (chiDisable (S := S) acts states).Satisfies e ↔
      ∃ a ∈ acts, ∃ s ∈ states, ∃ h : S.PreHole,
        S.preAction h = a ∧ e.evalPre h s ≠ true := by
  simp only [chiDisable, PruningConstraint.satisfies_any_map_iff, mem_preHolesOf_iff]
  constructor
  · rintro ⟨a, ha, s, hs, h, hact, hne⟩
    refine ⟨a, ha, s, hs, h, hact, fun ht ↦ hne ?_⟩
    change ULift.up (e.evalPre h s) = ULift.up true
    exact congrArg ULift.up ht
  · rintro ⟨a, ha, s, hs, h, hact, hne⟩
    exact ⟨a, ha, s, hs, h, hact, fun ht ↦ hne (congrArg ULift.down ht)⟩

/-- The `χ_enable(Acts, Ξ)` gadget (`main.tex:618-619`): some action in `acts` has every
pre-hole evaluating to `true` (i.e. `≠ false`) at every state in `states`. -/
noncomputable def chiEnable
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype S.PreHole]
    (acts : List Act) (states : List S.State) : PruningConstraint S :=
  PruningConstraint.any (acts.map fun a ↦
    PruningConstraint.all (states.map fun s ↦
      PruningConstraint.all ((preHolesOf S a).map fun h ↦
        .ne (.pre h) s (ULift.up false))))

/-- Satisfaction characterization for `chiEnable`. -/
theorem satisfies_chiEnable_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype S.PreHole]
    (acts : List Act) (states : List S.State) (e : Completion S) :
    (chiEnable (S := S) acts states).Satisfies e ↔
      ∃ a ∈ acts, ∀ s ∈ states, ∀ h : S.PreHole,
        S.preAction h = a → e.evalPre h s = true := by
  simp only [chiEnable, PruningConstraint.satisfies_any_map_iff,
    PruningConstraint.satisfies_all_map_iff, mem_preHolesOf_iff]
  constructor
  · rintro ⟨a, ha, hall⟩
    refine ⟨a, ha, fun s hs h hact ↦ ?_⟩
    have hne := hall s hs h hact
    cases hb : e.evalPre h s with
    | true => rfl
    | false =>
      exfalso
      apply hne
      change ULift.up (e.evalPre h s) = ULift.up false
      exact congrArg ULift.up hb
  · rintro ⟨a, ha, hall⟩
    refine ⟨a, ha, fun s hs h hact hfalse ↦ ?_⟩
    have ht := hall s hs h hact
    have hf : e.evalPre h s = false := congrArg ULift.down hfalse
    rw [ht] at hf
    cases hf

/-- Safety pruning constraint `π_safe(r, e, S)` (`main.tex:642-643`). -/
noncomputable def piSafe
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (r : FiniteRun S.State Act) (e : Completion S) : PruningConstraint S :=
  PruningConstraint.any ((List.finRange r.actions.length).map fun i ↦
    .or (chiMove [r.actionAt i.1 i.2] [r.stateAt i.1 (Nat.le_of_lt i.2)] e)
        (chiDisable [r.actionAt i.1 i.2] [r.stateAt i.1 (Nat.le_of_lt i.2)]))

/-- Deadlock pruning constraint `π_dead(r, e, S)` (`main.tex:652-656`). -/
noncomputable def piDead
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (r : FiniteRun S.State Act) (e : Completion S) : PruningConstraint S :=
  .or (piSafe r e) (chiEnable (canEnableActs S r.lastState) [r.lastState])

/-- Weakly fair actions not taken in the loop of `L` that are can-enable at every state in
`cycle(L)` (`Acts_weak`, `main.tex:674`, `567-568`). -/
noncomputable def weakLoopActs
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] (L : Lasso S.State Act) : List Act :=
  filterList (fun a ↦
    S.fairness a = .weak ∧ a ∉ L.loopActions ∧ ∀ s ∈ L.cycleStates, S.CanEnable a s)

/-- Strongly fair, disabled, can-enable actions not taken in the loop of `L` at state `s`
(repaired `Acts_strong^(s)` excluding actions taken in the loop; see `main.tex:564-565`,
`677-679`). -/
noncomputable def strongLoopActsAt
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] (L : Lasso S.State Act) (e : Completion S) (s : S.State) : List Act :=
  filterList (fun a ↦
    S.fairness a = .strong ∧ a ∉ L.loopActions ∧ s ∉ e.toProtocol.enabled a ∧ S.CanEnable a s)

/-- Literal prose version of `Acts_strong^(s)` from `main.tex:678-679` ("strongly fair,
disabled, can-enable actions in `S` at state `s`", omitting `a ∉ L.loopActions`).
Retained solely to prove the literal-prose counterexample in `Witnesses.lean`. -/
noncomputable def strongLoopActsAtLiteral
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] (e : Completion S) (s : S.State) : List Act :=
  filterList (fun a ↦ S.fairness a = .strong ∧ s ∉ e.toProtocol.enabled a ∧ S.CanEnable a s)

/-- Membership characterization for `strongLoopActsAtLiteral`. -/
theorem mem_strongLoopActsAtLiteral_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] (e : Completion S) (s : S.State) (a : Act) :
    a ∈ strongLoopActsAtLiteral e s ↔
      S.fairness a = .strong ∧ s ∉ e.toProtocol.enabled a ∧ S.CanEnable a s :=
  mem_filterList_iff
    (fun a' ↦ S.fairness a' = .strong ∧ s ∉ e.toProtocol.enabled a' ∧ S.CanEnable a' s) a

/-- Liveness pruning constraint `π_live(L, e, S)` (`main.tex:672-679`, with the sharp repair
requiring actions in `Acts_strong^(s)` and `Acts_weak` not to be taken in the loop). -/
noncomputable def piLive
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (L : Lasso S.State Act) (e : Completion S) : PruningConstraint S :=
  .or (piSafe L.run e)
    (.or (chiEnable (weakLoopActs S L) L.cycleStateList)
      (PruningConstraint.any (L.cycleStateList.map fun s ↦
        chiEnable (strongLoopActsAt L e s) [s])))

/-- Literal `main.tex:678` variant of `π_live` using `strongLoopActsAtLiteral` (without
excluding actions taken in the loop). Disproved to be exact in `Witnesses.lean`. -/
noncomputable def piLiveLiteral
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (L : Lasso S.State Act) (e : Completion S) : PruningConstraint S :=
  .or (piSafe L.run e)
    (.or (chiEnable (weakLoopActs S L) L.cycleStateList)
      (PruningConstraint.any (L.cycleStateList.map fun s ↦
        chiEnable (strongLoopActsAtLiteral e s) [s])))

/-- Satisfaction characterization for `piLiveLiteral`. -/
theorem satisfies_piLiveLiteral_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (L : Lasso S.State Act) (e₁ e₂ : Completion S) :
    (piLiveLiteral L e₁).Satisfies e₂ ↔
      (piSafe L.run e₁).Satisfies e₂ ∨
      (chiEnable (weakLoopActs S L) L.cycleStateList).Satisfies e₂ ∨
      ∃ s ∈ L.cycleStateList, (chiEnable (strongLoopActsAtLiteral e₁ s) [s]).Satisfies e₂ := by
  simp only [piLiveLiteral, PruningConstraint.satisfies_or,
    PruningConstraint.satisfies_any_map_iff]

/-- Fair actions enabled in `e` at `s` (`Acts_enabled`, `main.tex:690-691`). -/
noncomputable def enabledFairActs
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] (e : Completion S) (s : S.State) : List Act :=
  filterList (fun a ↦ (S.fairness a).isFair = true ∧ s ∈ e.toProtocol.enabled a)

/-- Fair, disabled, can-enable actions in `e` at `s` (`Acts_disabled`, `main.tex:691-692`). -/
noncomputable def disabledFairActs
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] (e : Completion S) (s : S.State) : List Act :=
  filterList (fun a ↦
    (S.fairness a).isFair = true ∧ s ∉ e.toProtocol.enabled a ∧ S.CanEnable a s)

/-- Stuttering pruning constraint `π_stut(r, e, S)` (`main.tex:687-692`). -/
noncomputable def piStut
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (r : FiniteRun S.State Act) (e : Completion S) : PruningConstraint S :=
  .or (piSafe r e)
    (.or (chiMove (enabledFairActs e r.lastState) [r.lastState] e)
         (chiEnable (disabledFairActs e r.lastState) [r.lastState]))

/-- Fair, can-enable, `s`-equivalent actions (`Acts_eq`, Appendix A, `main.tex:1452-1459`). -/
noncomputable def fairStateEquivActs
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] (s : S.State) : List Act :=
  filterList (fun a ↦
    (S.fairness a).isFair = true ∧ S.CanEnable a s ∧ S.IsStateEquiv a s)

/-- Fair, can-enable actions that are not `s`-equivalent (`Acts_neq`, `main.tex:1453-1454`). -/
noncomputable def fairStateNeqActs
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] (s : S.State) : List Act :=
  filterList (fun a ↦
    (S.fairness a).isFair = true ∧ S.CanEnable a s ∧ ¬ S.IsStateEquiv a s)

/-- Membership characterization for `fairStateNeqActs`. -/
theorem mem_fairStateNeqActs_iff
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] (s : S.State) (a : Act) :
    a ∈ fairStateNeqActs S s ↔
      (S.fairness a).isFair = true ∧ S.CanEnable a s ∧ ¬ S.IsStateEquiv a s :=
  mem_filterList_iff
    (fun a' ↦ (S.fairness a').isFair = true ∧ S.CanEnable a' s ∧ ¬ S.IsStateEquiv a' s) a

/-- The `χ_unstut` gadget (`main.tex:1437-1441`): some fair can-enable `s`-equivalent action
is enabled at `s` and changes some post-hole variable away from `s[h.var]`. -/
noncomputable def chiUnstut
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] [Fintype Var] [Fintype S.PreHole] (s : S.State) : PruningConstraint S :=
  PruningConstraint.any ((fairStateEquivActs S s).map fun a ↦
    .and
      (PruningConstraint.all ((preHolesOf S a).map fun h ↦ .ne (.pre h) s (ULift.up false)))
      (PruningConstraint.any ((postHolesOf S a).map fun h ↦ .ne (.post h) s (s h.var))))

/-- Repaired `χ_deadlocked` gadget (`main.tex:1443-1444` repaired from `Acts` to
`canEnableActs S s`): every can-enable action at `s` is disabled by some pre-hole. -/
noncomputable def chiDeadlocked
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] [Fintype S.PreHole] (s : S.State) : PruningConstraint S :=
  PruningConstraint.all ((canEnableActs S s).map fun a ↦
    PruningConstraint.any ((preHolesOf S a).map fun h ↦ .ne (.pre h) s (ULift.up true)))

/-- Literal `main.tex:1443-1444` `χ_deadlocked` quantifying over all actions `Acts` rather than
only can-enable actions. Disproved to be exact in `Witnesses.lean`. -/
noncomputable def chiDeadlockedLiteral
    (S : ProtocolSketch Var Act DataSrt DataVal Op)
    [Fintype Act] [Fintype S.PreHole] (s : S.State) : PruningConstraint S :=
  PruningConstraint.all ((filterList (fun _ : Act ↦ True)).map fun a ↦
    PruningConstraint.any ((preHolesOf S a).map fun h ↦ .ne (.pre h) s (ULift.up true)))

/-- Satisfaction characterization for `chiDeadlockedLiteral`. -/
theorem satisfies_chiDeadlockedLiteral_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype S.PreHole] (s : S.State) (e : Completion S) :
    (chiDeadlockedLiteral S s).Satisfies e ↔
      ∀ a : Act, ∃ h : S.PreHole, S.preAction h = a ∧ e.evalPre h s ≠ true := by
  simp only [chiDeadlockedLiteral, PruningConstraint.satisfies_all_map_iff,
    PruningConstraint.satisfies_any_map_iff, mem_filterList_iff, true_implies,
    mem_preHolesOf_iff]
  constructor
  · intro hall a
    obtain ⟨h, hact, hne⟩ := hall a
    refine ⟨h, hact, fun ht ↦ hne ?_⟩
    change ULift.up (e.evalPre h s) = ULift.up true
    exact congrArg ULift.up ht
  · intro hall a
    obtain ⟨h, hact, hne⟩ := hall a
    exact ⟨h, hact, fun ht ↦ hne (congrArg ULift.down ht)⟩

/-- Exact alternative stuttering pruning constraint `π_stut_alt` (`main.tex:1446-1450`,
with `χ_deadlocked` repaired to quantify over can-enable actions at `s_k`). -/
noncomputable def piStutAlt
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (r : FiniteRun S.State Act) (e : Completion S) : PruningConstraint S :=
  .or (piSafe r e)
    (.or (chiEnable (fairStateNeqActs S r.lastState) [r.lastState])
      (.or (chiUnstut S r.lastState) (chiDeadlocked S r.lastState)))

/-- Literal Appendix A (`main.tex:1443-1452`) variant of `π_stut_alt` using
`chiDeadlockedLiteral`. Disproved to be exact in `Witnesses.lean`. -/
noncomputable def piStutAltLiteral
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (r : FiniteRun S.State Act) (e : Completion S) : PruningConstraint S :=
  .or (piSafe r e)
    (.or (chiEnable (fairStateNeqActs S r.lastState) [r.lastState])
      (.or (chiUnstut S r.lastState) (chiDeadlockedLiteral S r.lastState)))

/-- Satisfaction characterization for `piStutAltLiteral`. -/
theorem satisfies_piStutAltLiteral_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (r : FiniteRun S.State Act) (e₁ e₂ : Completion S) :
    (piStutAltLiteral r e₁).Satisfies e₂ ↔
      (piSafe r e₁).Satisfies e₂ ∨
      (chiEnable (fairStateNeqActs S r.lastState) [r.lastState]).Satisfies e₂ ∨
      (chiUnstut S r.lastState).Satisfies e₂ ∨
      (chiDeadlockedLiteral S r.lastState).Satisfies e₂ := by
  have hdef :
      piStutAltLiteral r e₁ =
        .or (piSafe r e₁)
          (.or (chiEnable (fairStateNeqActs S r.lastState) [r.lastState])
            (.or (chiUnstut S r.lastState) (chiDeadlockedLiteral S r.lastState))) := rfl
  rw [hdef]
  simp only [PruningConstraint.satisfies_or]

/-- Satisfaction characterization for `chiUnstut`. -/
theorem satisfies_chiUnstut_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (s : S.State) (e : Completion S) :
    (chiUnstut S s).Satisfies e ↔
      ∃ a ∈ fairStateEquivActs S s,
        (∀ h : S.PreHole, S.preAction h = a → e.evalHole (.pre h) s ≠ ULift.up false) ∧
        (∃ h : S.PostHole, h.action = a ∧ e.evalHole (.post h) s ≠ s h.var) := by
  cases e
  simp only [chiUnstut, PruningConstraint.satisfies_any_map_iff, PruningConstraint.satisfies_and,
    PruningConstraint.satisfies_all_map_iff, mem_preHolesOf_iff, mem_postHolesOf_iff]
  rfl

/-- The `Generalize(r, e, S)` routine (`main.tex:698-701`), dispatching to `π_safe`,
`π_dead`, `π_live`, or `π_stut` according to the violation type of `cex`. -/
noncomputable def generalize
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (cex : Counterexample S.State Act) (e : Completion S) : PruningConstraint S :=
  match cex with
  | .safety r => piSafe r e
  | .deadlock r => piDead r e
  | .liveness L => piLive L e
  | .stuttering r => piStut r e

/-- A pruning constraint `π` is *under-pruning* for `cex` if some completion satisfies `π`
yet still exhibits `cex` (`main.tex:801-803`). -/
def IsUnderPruning
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (Φ : ProtocolProperty S.State) (cex : Counterexample S.State Act)
    (π : PruningConstraint S) : Prop :=
  ∃ e : Completion S, π.Satisfies e ∧ e.toProtocol.IsCounterexample Φ cex

/-- A pruning constraint `π` is *over-pruning* for `cex` if some completion violates `π`
yet does not exhibit `cex` (`main.tex:803-806`). -/
def IsOverPruning
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (Φ : ProtocolProperty S.State) (cex : Counterexample S.State Act)
    (π : PruningConstraint S) : Prop :=
  ∃ e : Completion S, ¬ π.Satisfies e ∧ ¬ e.toProtocol.IsCounterexample Φ cex

/-- A pruning constraint `π` is *exact* if it is neither under-pruning nor over-pruning
(`main.tex:806-808`). -/
def IsExactPruning
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (Φ : ProtocolProperty S.State) (cex : Counterexample S.State Act)
    (π : PruningConstraint S) : Prop :=
  ¬ IsUnderPruning Φ cex π ∧ ¬ IsOverPruning Φ cex π

/-- Exactness is equivalent to `π.Satisfies e ↔ ¬ e.toProtocol.IsCounterexample Φ cex`
for every completion `e`. -/
theorem isExactPruning_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    (Φ : ProtocolProperty S.State) (cex : Counterexample S.State Act)
    (π : PruningConstraint S) :
    IsExactPruning Φ cex π ↔
      ∀ e : Completion S, π.Satisfies e ↔ ¬ e.toProtocol.IsCounterexample Φ cex := by
  constructor
  · rintro ⟨hnu, hno⟩ e
    constructor
    · intro hsat hcex
      exact hnu ⟨e, hsat, hcex⟩
    · intro hnotCex
      by_contra hnsat
      exact hno ⟨e, hnsat, hnotCex⟩
  · intro hall
    refine ⟨?_, ?_⟩
    · rintro ⟨e, hsat, hcex⟩
      exact (hall e).mp hsat hcex
    · rintro ⟨e, hnsat, hnotCex⟩
      exact hnsat ((hall e).mpr hnotCex)

/-- Core characterization of `piSafe`: if `r` is a run of `e₁`, then `e₂ ⊨ π_safe(r, e₁, S)`
iff `r` is not a run of `e₂`. -/
theorem satisfies_piSafe_iff_not_isRun
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {r : FiniteRun S.State Act} {e₁ : Completion S} (hrun₁ : e₁.toProtocol.IsRun r)
    (e₂ : Completion S) :
    (piSafe r e₁).Satisfies e₂ ↔ ¬ e₂.toProtocol.IsRun r := by
  obtain ⟨hinit₁, htr₁⟩ := (e₁.toProtocol.isRun_iff r).mp hrun₁
  rw [e₂.toProtocol.isRun_iff r]
  have hinit₂ : r.startState ∈ e₂.toProtocol.init := by simpa using hinit₁
  simp only [piSafe, PruningConstraint.satisfies_any_map_iff, List.mem_finRange, true_and,
    PruningConstraint.satisfies_or, satisfies_chiMove_iff, satisfies_chiDisable_iff,
    List.mem_singleton]
  constructor
  · rintro ⟨i, hstep⟩ ⟨_, htr₂⟩
    have htr₁_i := htr₁ i.1 i.2
    have htr₂_i := htr₂ i.1 i.2
    rw [Protocol.toLTS_tr_iff] at htr₁_i htr₂_i
    rcases hstep with
        ⟨_, rfl, _, rfl, h, hact, hne⟩ | ⟨_, rfl, _, rfl, h, hact, hne⟩
    · have h1 := congrFun htr₁_i.2 h.var
      have h2 := congrFun htr₂_i.2 h.var
      rw [Protocol.nextState_apply, ← hact, Completion.toProtocol_post_hole] at h1 h2
      exact hne (h2.symm.trans h1)
    · have hen₂ := (e₂.toProtocol_enabled_iff _ _).mp htr₂_i.1
      exact hne (hen₂.2 h hact)
  · intro hnotRun
    have hex : ∃ i : Fin r.actions.length,
        ¬ e₂.toProtocol.toLTS.Tr (r.stateAt i.1 (Nat.le_of_lt i.2))
          (r.actionAt i.1 i.2) (r.stateAt (i.1 + 1) i.2) := by
      by_contra hall
      push Not at hall
      exact hnotRun ⟨hinit₂, fun i hi ↦ hall ⟨i, hi⟩⟩
    obtain ⟨i, hnotTr⟩ := hex
    refine ⟨i, ?_⟩
    have htr₁_i := htr₁ i.1 i.2
    rw [Protocol.toLTS_tr_iff] at htr₁_i hnotTr
    by_cases hen₂ :
        r.stateAt i.1 (Nat.le_of_lt i.2) ∈ e₂.toProtocol.enabled (r.actionAt i.1 i.2)
    · left
      have hneqState :
          r.stateAt (i.1 + 1) i.2 ≠
            e₂.toProtocol.nextState (r.actionAt i.1 i.2) (r.stateAt i.1 (Nat.le_of_lt i.2)) :=
        fun heq ↦ hnotTr ⟨hen₂, heq⟩
      have hexVar : ∃ v : Var,
          r.stateAt (i.1 + 1) i.2 v ≠
            e₂.toProtocol.post (r.actionAt i.1 i.2) v (r.stateAt i.1 (Nat.le_of_lt i.2)) := by
        by_contra hallv
        push Not at hallv
        exact hneqState (funext hallv)
      obtain ⟨v, hvne⟩ := hexVar
      have hv₁ := congrFun htr₁_i.2 v
      rw [Protocol.nextState_apply] at hv₁
      cases hspec : S.postSpec (r.actionAt i.1 i.2) v with
      | fixed f =>
        rw [e₁.toProtocol_post_fixed hspec] at hv₁
        rw [e₂.toProtocol_post_fixed hspec] at hvne
        exact absurd hv₁ hvne
      | hole G =>
        let h : S.PostHole := ⟨r.actionAt i.1 i.2, v, by simp [hspec]⟩
        refine ⟨r.actionAt i.1 i.2, rfl, r.stateAt i.1 (Nat.le_of_lt i.2), rfl, h, rfl, ?_⟩
        rw [← e₁.toProtocol_post_hole h, ← e₂.toProtocol_post_hole h]
        intro heq
        exact hvne (hv₁.trans heq.symm)
    · right
      have hcan : S.CanEnable (r.actionAt i.1 i.2) (r.stateAt i.1 (Nat.le_of_lt i.2)) :=
        ((e₁.toProtocol_enabled_iff _ _).mp htr₁_i.1).1
      have hexPre : ∃ h : S.PreHole,
          S.preAction h = r.actionAt i.1 i.2 ∧
            e₂.evalPre h (r.stateAt i.1 (Nat.le_of_lt i.2)) ≠ true := by
        by_contra hallPre
        push Not at hallPre
        exact hen₂ ((e₂.toProtocol_enabled_iff _ _).mpr ⟨hcan, hallPre⟩)
      obtain ⟨h, hact, hne⟩ := hexPre
      exact ⟨r.actionAt i.1 i.2, rfl, r.stateAt i.1 (Nat.le_of_lt i.2), rfl, h, hact, hne⟩

/-- **Lemma 1** (`lem:pruning-safe`, `main.tex:703-709`):
If `r` is a safety counterexample of `e₁`, then for every completion `e₂`,
`e₂ ⊨ π_safe(r, e₁, S)` iff `r` is not a safety counterexample of `e₂`. -/
theorem satisfies_piSafe_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {Φ : ProtocolProperty S.State} {r : FiniteRun S.State Act} {e₁ : Completion S}
    (hcex₁ : e₁.toProtocol.IsSafetyCex Φ r) (e₂ : Completion S) :
    (piSafe r e₁).Satisfies e₂ ↔ ¬ e₂.toProtocol.IsSafetyCex Φ r := by
  have ⟨hrun₁, hnsafe⟩ := (e₁.toProtocol.isSafetyCex_iff Φ r).mp hcex₁
  rw [satisfies_piSafe_iff_not_isRun hrun₁ e₂, e₂.toProtocol.isSafetyCex_iff Φ r]
  simp only [hnsafe, not_false_eq_true, and_true]

/-- `π_safe` is exact (`main.tex:808-810`). -/
theorem piSafe_isExact
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {Φ : ProtocolProperty S.State} {r : FiniteRun S.State Act} {e₁ : Completion S}
    (hcex₁ : e₁.toProtocol.IsSafetyCex Φ r) :
    IsExactPruning Φ (.safety r) (piSafe r e₁) := by
  rw [isExactPruning_iff]
  intro e₂
  simpa only [Protocol.isCounterexample_safety] using satisfies_piSafe_iff hcex₁ e₂

/-- Characterization of `chiEnable (canEnableActs S s) [s]`: satisfied by `e` iff `s` is not
a deadlock state (not terminal in `e.toProtocol.toLTS`). -/
private theorem satisfies_chiEnable_canEnable_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype S.PreHole] (s : S.State) (e : Completion S) :
    (chiEnable (canEnableActs S s) [s]).Satisfies e ↔ ¬ e.toProtocol.toLTS.IsTerminal s := by
  rw [satisfies_chiEnable_iff, Protocol.isTerminal_iff_forall_not_enabled]
  push Not
  constructor
  · rintro ⟨a, ha, hall⟩
    refine ⟨a, (e.toProtocol_enabled_iff a s).mpr ⟨(mem_canEnableActs_iff S s a).mp ha, ?_⟩⟩
    exact hall s (List.mem_singleton_self s)
  · rintro ⟨a, hen⟩
    obtain ⟨hcan, hall⟩ := (e.toProtocol_enabled_iff a s).mp hen
    refine ⟨a, (mem_canEnableActs_iff S s a).mpr hcan, fun s' hs' ↦ ?_⟩
    rw [List.mem_singleton.mp hs']
    exact hall

/-- **Lemma 2** (`lem:pruning-dead`, `main.tex:715-721`):
If `r` is a deadlock counterexample of `e₁`, then for every completion `e₂`,
`e₂ ⊨ π_dead(r, e₁, S)` iff `r` is not a deadlock counterexample of `e₂`. -/
theorem satisfies_piDead_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {r : FiniteRun S.State Act} {e₁ : Completion S}
    (hcex₁ : e₁.toProtocol.IsDeadlockCex r) (e₂ : Completion S) :
    (piDead r e₁).Satisfies e₂ ↔ ¬ e₂.toProtocol.IsDeadlockCex r := by
  have ⟨hrun₁, _⟩ := (e₁.toProtocol.isDeadlockCex_iff r).mp hcex₁
  rw [e₂.toProtocol.isDeadlockCex_iff r]
  simp only [piDead, PruningConstraint.satisfies_or,
    satisfies_piSafe_iff_not_isRun hrun₁ e₂,
    satisfies_chiEnable_canEnable_iff r.lastState e₂, not_and_or]

/-- `π_dead` is exact (`main.tex:808-810`). -/
theorem piDead_isExact
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    (Φ : ProtocolProperty S.State) {r : FiniteRun S.State Act} {e₁ : Completion S}
    (hcex₁ : e₁.toProtocol.IsDeadlockCex r) :
    IsExactPruning Φ (.deadlock r) (piDead r e₁) := by
  rw [isExactPruning_iff]
  intro e₂
  simpa only [Protocol.isCounterexample_deadlock] using satisfies_piDead_iff hcex₁ e₂

/-- **Lemma 3** (`lem:pruning-live`, `main.tex:727-733`, repaired `Acts_strong` / `Acts_weak`):
If `L` is a liveness counterexample of `e₁`, then for every completion `e₂`,
`e₂ ⊨ π_live(L, e₁, S)` iff `L` is not a liveness counterexample of `e₂`. -/
theorem satisfies_piLive_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {Φ : ProtocolProperty S.State} {L : Lasso S.State Act} {e₁ : Completion S}
    (hcex₁ : e₁.toProtocol.IsLivenessCex Φ L) (e₂ : Completion S) :
    (piLive L e₁).Satisfies e₂ ↔ ¬ e₂.toProtocol.IsLivenessCex Φ L := by
  have ⟨hrun₁, hunfair₁, hnotLive⟩ := (e₁.toProtocol.isLivenessCex_iff Φ L).mp hcex₁
  have hweak : (chiEnable (weakLoopActs S L) L.cycleStateList).Satisfies e₂ ↔
      e₂.toProtocol.IsWeaklyFairCycle L := by
    rw [satisfies_chiEnable_iff, e₂.toProtocol.isWeaklyFairCycle_iff L]
    simp only [Completion.toProtocol_fairness]
    constructor
    · rintro ⟨a, ha, hall⟩
      obtain ⟨hfair, hnotAct, hcanAll⟩ := (mem_filterList_iff _ a).mp ha
      refine ⟨a, hfair, hnotAct, fun s hs ↦ ?_⟩
      exact (e₂.toProtocol_enabled_iff a s).mpr
        ⟨hcanAll s hs, hall s ((L.mem_cycleStateList_iff s).mpr hs)⟩
    · rintro ⟨a, hfair, hnotAct, henAll⟩
      have hcanAll : ∀ s ∈ L.cycleStates, S.CanEnable a s := fun s hs ↦
        ((e₂.toProtocol_enabled_iff a s).mp (henAll s hs)).1
      refine ⟨a, (mem_filterList_iff _ a).mpr ⟨hfair, hnotAct, hcanAll⟩, fun s hs ↦ ?_⟩
      exact ((e₂.toProtocol_enabled_iff a s).mp
        (henAll s ((L.mem_cycleStateList_iff s).mp hs))).2
  have hstrong :
      (PruningConstraint.any (L.cycleStateList.map fun s ↦
        chiEnable (strongLoopActsAt L e₁ s) [s])).Satisfies e₂ ↔
      e₂.toProtocol.IsStronglyFairCycle L := by
    rw [PruningConstraint.satisfies_any_map_iff, e₂.toProtocol.isStronglyFairCycle_iff L]
    simp only [satisfies_chiEnable_iff, Completion.toProtocol_fairness]
    constructor
    · rintro ⟨s, hs, a, ha, hall⟩
      obtain ⟨hfair, hnotAct, _, hcan⟩ := (mem_filterList_iff _ a).mp ha
      refine ⟨a, hfair, hnotAct, s, (L.mem_cycleStateList_iff s).mp hs, ?_⟩
      exact (e₂.toProtocol_enabled_iff a s).mpr ⟨hcan, hall s (List.mem_singleton_self s)⟩
    · rintro ⟨a, hfair, hnotAct, s, hs, hen⟩
      obtain ⟨hcan, hall⟩ := (e₂.toProtocol_enabled_iff a s).mp hen
      have hdis₁ : s ∉ e₁.toProtocol.enabled a := fun hen₁ ↦
        ((e₁.toProtocol.isUnfairCycle_iff L).mp hunfair₁).1
          ((e₁.toProtocol.isStronglyFairCycle_iff L).mpr
            ⟨a, (e₁.toProtocol_fairness a).trans hfair, hnotAct, s, hs, hen₁⟩)
      refine ⟨s, (L.mem_cycleStateList_iff s).mpr hs,
        a, (mem_filterList_iff _ a).mpr ⟨hfair, hnotAct, hdis₁, hcan⟩, fun s' hs' ↦ ?_⟩
      rw [List.mem_singleton.mp hs']
      exact hall
  rw [e₂.toProtocol.isLivenessCex_iff Φ L, e₂.toProtocol.isUnfairCycle_iff L]
  simp only [piLive, PruningConstraint.satisfies_or,
    satisfies_piSafe_iff_not_isRun hrun₁ e₂, hweak, hstrong, hnotLive]
  tauto

/-- Repaired `π_live` is exact (`main.tex:808-810`). -/
theorem piLive_isExact
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {Φ : ProtocolProperty S.State} {L : Lasso S.State Act} {e₁ : Completion S}
    (hcex₁ : e₁.toProtocol.IsLivenessCex Φ L) :
    IsExactPruning Φ (.liveness L) (piLive L e₁) := by
  rw [isExactPruning_iff]
  intro e₂
  simpa only [Protocol.isCounterexample_liveness] using satisfies_piLive_iff hcex₁ e₂

/-- **Lemma 4** (`lem:pruning-stut`, `main.tex:739-746`):
If `r` is a stuttering counterexample of `e₁` to `Φ` and `π = π_stut(r, e₁, S)`, then:
1. `e₁` does not satisfy `π`, and
2. for every completion `e₂`, if `e₂` does not satisfy `π`, then `e₂` does not satisfy `Φ`. -/
theorem pruning_stut
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {Φ : ProtocolProperty S.State} {r : FiniteRun S.State Act} {e₁ : Completion S}
    (hcex₁ : e₁.toProtocol.IsStutteringCex Φ r) :
    ¬ (piStut r e₁).Satisfies e₁ ∧
      ∀ e₂ : Completion S, ¬ (piStut r e₁).Satisfies e₂ → ¬ e₂.toProtocol.Satisfies Φ := by
  obtain ⟨hrun₁, hself₁, hnotLive₁, _⟩ := (e₁.toProtocol.isStutteringCex_iff Φ r).mp hcex₁
  constructor
  · intro hsat
    simp only [piStut, PruningConstraint.satisfies_or,
      satisfies_piSafe_iff_not_isRun hrun₁ e₁, satisfies_chiMove_iff,
      satisfies_chiEnable_iff, List.mem_singleton] at hsat
    rcases hsat with hnotRun | ⟨_, _, _, _, _, _, hne⟩ | ⟨a, ha, hall⟩
    · exact hnotRun hrun₁
    · exact hne rfl
    · obtain ⟨_, hdis, hcan⟩ := (mem_filterList_iff _ a).mp ha
      exact hdis ((e₁.toProtocol_enabled_iff a r.lastState).mpr
        ⟨hcan, hall r.lastState rfl⟩)
  · intro e₂ hnsat
    simp only [piStut, PruningConstraint.satisfies_or,
      satisfies_piSafe_iff_not_isRun hrun₁ e₂, satisfies_chiMove_iff,
      satisfies_chiEnable_iff, List.mem_singleton, not_or, not_not] at hnsat
    obtain ⟨hrun₂, hnoMove, hnoEnable⟩ := hnsat
    by_cases hdead₂ : e₂.toProtocol.toLTS.IsTerminal r.lastState
    · have hdc : e₂.toProtocol.IsCounterexample Φ (.deadlock r) :=
        (e₂.toProtocol.isCounterexample_deadlock Φ r).mpr
          ((e₂.toProtocol.isDeadlockCex_iff r).mpr ⟨hrun₂, hdead₂⟩)
      exact hdc.not_satisfies
    · have hsc : e₂.toProtocol.IsCounterexample Φ (.stuttering r) := by
        rw [Protocol.isCounterexample_stuttering, Protocol.isStutteringCex_iff]
        refine ⟨hrun₂, ?_, hnotLive₁, hdead₂⟩
        intro a hfair hen₂
        have hfairS : (S.fairness a).isFair = true := by simpa using hfair
        have hen₁ : r.lastState ∈ e₁.toProtocol.enabled a := by
          by_contra hdis₁
          have hcan := ((e₂.toProtocol_enabled_iff a r.lastState).mp hen₂).1
          apply hnoEnable
          refine ⟨a, (mem_filterList_iff _ a).mpr ⟨hfairS, hdis₁, hcan⟩, fun s hs ↦ ?_⟩
          rw [hs]
          exact ((e₂.toProtocol_enabled_iff a r.lastState).mp hen₂).2
        have hself_a := hself₁ a (by simpa using hfairS) hen₁
        funext v
        have h1 := congrFun hself_a v
        rw [Protocol.nextState_apply] at h1 ⊢
        cases hspec : S.postSpec a v with
        | fixed f =>
          rw [e₁.toProtocol_post_fixed hspec] at h1
          rw [e₂.toProtocol_post_fixed hspec]
          exact h1
        | hole G =>
          let h : S.PostHole := ⟨a, v, by simp [hspec]⟩
          rw [e₁.toProtocol_post_hole h] at h1
          rw [e₂.toProtocol_post_hole h]
          have heq : e₂.evalHole (.post h) r.lastState = e₁.evalHole (.post h) r.lastState := by
            by_contra hne
            exact hnoMove ⟨a, (mem_filterList_iff _ a).mpr ⟨hfairS, hen₁⟩,
              r.lastState, rfl, h, rfl, hne⟩
          rw [heq]
          exact h1
      exact hsc.not_satisfies

/-- **Theorem 1** (`thm:pruning-forward`, `main.tex:752-759`):
Let `r` be a counterexample of completion `e₁` of sketch `S` and `π = Generalize(r, e₁, S)`.
Then `e₁` does not satisfy `π`. Furthermore, if `r` is not a stuttering counterexample, then
for all completions `e₂`, `e₂ ⊨ π` implies `r` is not a counterexample of `e₂`. -/
theorem generalize_forward
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {Φ : ProtocolProperty S.State} {cex : Counterexample S.State Act} {e₁ : Completion S}
    (hcex₁ : e₁.toProtocol.IsCounterexample Φ cex) :
    ¬ (generalize cex e₁).Satisfies e₁ ∧
      ((∀ r, cex ≠ .stuttering r) →
        ∀ e₂ : Completion S, (generalize cex e₁).Satisfies e₂ →
          ¬ e₂.toProtocol.IsCounterexample Φ cex) := by
  cases cex with
  | safety r =>
    rw [Protocol.isCounterexample_safety] at hcex₁
    refine ⟨fun h ↦ (satisfies_piSafe_iff hcex₁ e₁).mp h hcex₁, fun _ e₂ h ↦ ?_⟩
    rw [Protocol.isCounterexample_safety]
    exact (satisfies_piSafe_iff hcex₁ e₂).mp h
  | deadlock r =>
    rw [Protocol.isCounterexample_deadlock] at hcex₁
    refine ⟨fun h ↦ (satisfies_piDead_iff hcex₁ e₁).mp h hcex₁, fun _ e₂ h ↦ ?_⟩
    rw [Protocol.isCounterexample_deadlock]
    exact (satisfies_piDead_iff hcex₁ e₂).mp h
  | liveness L =>
    rw [Protocol.isCounterexample_liveness] at hcex₁
    refine ⟨fun h ↦ (satisfies_piLive_iff hcex₁ e₁).mp h hcex₁, fun _ e₂ h ↦ ?_⟩
    rw [Protocol.isCounterexample_liveness]
    exact (satisfies_piLive_iff hcex₁ e₂).mp h
  | stuttering r =>
    rw [Protocol.isCounterexample_stuttering] at hcex₁
    exact ⟨(pruning_stut hcex₁).1, fun hne ↦ absurd rfl (hne r)⟩

/-- **Theorem 2** (`thm:pruning-backward`, `main.tex:771-780`):
Let `Φ` be a property, `r` a counterexample to `Φ` of completion `e₁` of sketch `S`, and
`π = Generalize(r, e₁, S)`. Then for all completions `e₂`:
1. if `e₂ ⊭ π`, then `e₂ ⊭ Φ`;
2. if `r` is not a stuttering counterexample and `e₂ ⊭ π`, then `r` is a counterexample of `e₂`. -/
theorem generalize_backward
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {Φ : ProtocolProperty S.State} {cex : Counterexample S.State Act} {e₁ : Completion S}
    (hcex₁ : e₁.toProtocol.IsCounterexample Φ cex) (e₂ : Completion S) :
    (¬ (generalize cex e₁).Satisfies e₂ → ¬ e₂.toProtocol.Satisfies Φ) ∧
      ((∀ r, cex ≠ .stuttering r) → ¬ (generalize cex e₁).Satisfies e₂ →
        e₂.toProtocol.IsCounterexample Φ cex) := by
  cases cex with
  | safety r =>
    rw [Protocol.isCounterexample_safety] at hcex₁
    have hback : ¬ (piSafe r e₁).Satisfies e₂ → e₂.toProtocol.IsCounterexample Φ (.safety r) := by
      intro hnsat
      rw [Protocol.isCounterexample_safety]
      by_contra hnc
      exact hnsat ((satisfies_piSafe_iff hcex₁ e₂).mpr hnc)
    exact ⟨fun h ↦ (hback h).not_satisfies, fun _ h ↦ hback h⟩
  | deadlock r =>
    rw [Protocol.isCounterexample_deadlock] at hcex₁
    have hback : ¬ (piDead r e₁).Satisfies e₂ → e₂.toProtocol.IsCounterexample Φ (.deadlock r) := by
      intro hnsat
      rw [Protocol.isCounterexample_deadlock]
      by_contra hnc
      exact hnsat ((satisfies_piDead_iff hcex₁ e₂).mpr hnc)
    exact ⟨fun h ↦ (hback h).not_satisfies, fun _ h ↦ hback h⟩
  | liveness L =>
    rw [Protocol.isCounterexample_liveness] at hcex₁
    have hback : ¬ (piLive L e₁).Satisfies e₂ → e₂.toProtocol.IsCounterexample Φ (.liveness L) := by
      intro hnsat
      rw [Protocol.isCounterexample_liveness]
      by_contra hnc
      exact hnsat ((satisfies_piLive_iff hcex₁ e₂).mpr hnc)
    exact ⟨fun h ↦ (hback h).not_satisfies, fun _ h ↦ hback h⟩
  | stuttering r =>
    rw [Protocol.isCounterexample_stuttering] at hcex₁
    exact ⟨(pruning_stut hcex₁).2 e₂, fun hne ↦ absurd rfl (hne r)⟩

/-- Characterization of `chiDeadlocked`: satisfied by `e` iff `s` is a deadlock state. -/
private theorem satisfies_chiDeadlocked_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype S.PreHole] (s : S.State) (e : Completion S) :
    (chiDeadlocked S s).Satisfies e ↔ e.toProtocol.toLTS.IsTerminal s := by
  rw [Protocol.isTerminal_iff_forall_not_enabled]
  simp only [chiDeadlocked, PruningConstraint.satisfies_all_map_iff,
    PruningConstraint.satisfies_any_map_iff, mem_canEnableActs_iff, mem_preHolesOf_iff]
  constructor
  · intro hall a hen
    obtain ⟨hcan, hpre⟩ := (e.toProtocol_enabled_iff a s).mp hen
    obtain ⟨h, hact, hne⟩ := hall a hcan
    apply hne
    change ULift.up (e.evalPre h s) = ULift.up true
    exact congrArg ULift.up (hpre h hact)
  · intro hno a hcan
    have hex : ∃ h : S.PreHole, S.preAction h = a ∧ e.evalPre h s ≠ true := by
      by_contra hall
      push Not at hall
      exact hno a ((e.toProtocol_enabled_iff a s).mpr ⟨hcan, hall⟩)
    obtain ⟨h, hact, hne⟩ := hex
    exact ⟨h, hact, fun ht ↦ hne (congrArg ULift.down ht)⟩

/-- **Lemma 8 (Appendix A)** (`lem:pruning-stut-alt`, `main.tex:1479-1485`, with `χ_deadlocked`
repaired to quantify over can-enable actions):
If `r` is a stuttering counterexample of `e₁`, then for every completion `e₂`,
`e₂ ⊨ π_stut_alt(r, e₁, S)` iff `r` is not a stuttering counterexample of `e₂`. -/
theorem satisfies_piStutAlt_iff
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {Φ : ProtocolProperty S.State} {r : FiniteRun S.State Act} {e₁ : Completion S}
    (hcex₁ : e₁.toProtocol.IsStutteringCex Φ r) (e₂ : Completion S) :
    (piStutAlt r e₁).Satisfies e₂ ↔ ¬ e₂.toProtocol.IsStutteringCex Φ r := by
  obtain ⟨hrun₁, _, hnotLive₁, _⟩ := (e₁.toProtocol.isStutteringCex_iff Φ r).mp hcex₁
  have hneq : (chiEnable (fairStateNeqActs S r.lastState) [r.lastState]).Satisfies e₂ ↔
      ∃ a, (S.fairness a).isFair = true ∧ r.lastState ∈ e₂.toProtocol.enabled a ∧
        ¬ S.IsStateEquiv a r.lastState := by
    rw [satisfies_chiEnable_iff]
    constructor
    · rintro ⟨a, ha, hall⟩
      obtain ⟨hfair, hcan, hne⟩ := (mem_filterList_iff _ a).mp ha
      exact ⟨a, hfair,
        (e₂.toProtocol_enabled_iff a r.lastState).mpr
          ⟨hcan, hall r.lastState (List.mem_singleton_self _)⟩,
        hne⟩
    · rintro ⟨a, hfair, hen, hne⟩
      obtain ⟨hcan, hall⟩ := (e₂.toProtocol_enabled_iff a r.lastState).mp hen
      refine ⟨a, (mem_filterList_iff _ a).mpr ⟨hfair, hcan, hne⟩, fun s hs ↦ ?_⟩
      rw [List.mem_singleton.mp hs]
      exact hall
  have hunstut : (chiUnstut S r.lastState).Satisfies e₂ ↔
      ∃ a, (S.fairness a).isFair = true ∧ r.lastState ∈ e₂.toProtocol.enabled a ∧
        S.IsStateEquiv a r.lastState ∧ e₂.toProtocol.nextState a r.lastState ≠ r.lastState := by
    simp only [chiUnstut, PruningConstraint.satisfies_any_map_iff, PruningConstraint.satisfies_and,
      PruningConstraint.satisfies_all_map_iff, mem_preHolesOf_iff, mem_postHolesOf_iff]
    constructor
    · rintro ⟨a, ha, hpre, h, hact, hpost⟩
      obtain ⟨hfair, hcan, heq⟩ := (mem_filterList_iff _ a).mp ha
      have hen : r.lastState ∈ e₂.toProtocol.enabled a := by
        refine (e₂.toProtocol_enabled_iff a r.lastState).mpr ⟨hcan, fun hp hpa ↦ ?_⟩
        have hnf := hpre hp hpa
        cases hb : e₂.evalPre hp r.lastState with
        | true => rfl
        | false =>
          exfalso
          apply hnf
          change ULift.up (e₂.evalPre hp r.lastState) = ULift.up false
          exact congrArg ULift.up hb
      refine ⟨a, hfair, hen, heq, ?_⟩
      intro hself
      have hv := congrFun hself h.var
      rw [Protocol.nextState_apply, ← hact, Completion.toProtocol_post_hole] at hv
      exact hpost hv
    · rintro ⟨a, hfair, hen, heq, hneState⟩
      obtain ⟨hcan, hall⟩ := (e₂.toProtocol_enabled_iff a r.lastState).mp hen
      have hexVar : ∃ v : Var, e₂.toProtocol.post a v r.lastState ≠ r.lastState v := by
        by_contra hallv
        push Not at hallv
        exact hneState (funext hallv)
      obtain ⟨v, hvne⟩ := hexVar
      cases hspec : S.postSpec a v with
      | fixed f =>
        rw [e₂.toProtocol_post_fixed hspec] at hvne
        exact absurd ((S.isStateEquiv_iff a r.lastState).mp heq v f hspec) hvne
      | hole G =>
        let h : S.PostHole := ⟨a, v, by simp [hspec]⟩
        refine ⟨a, (mem_filterList_iff _ a).mpr ⟨hfair, hcan, heq⟩, ?_, ?_⟩
        · intro hp hpa hfalse
          have ht := hall hp hpa
          have hf : e₂.evalPre hp r.lastState = false := congrArg ULift.down hfalse
          rw [ht] at hf
          cases hf
        · refine ⟨h, rfl, ?_⟩
          change e₂.evalHole (.post h) r.lastState ≠ r.lastState v
          rw [← e₂.toProtocol_post_hole h]
          exact hvne
  have hnotSelf : (∃ a, (S.fairness a).isFair = true ∧ r.lastState ∈ e₂.toProtocol.enabled a ∧
        e₂.toProtocol.nextState a r.lastState ≠ r.lastState) ↔
      (chiEnable (fairStateNeqActs S r.lastState) [r.lastState]).Satisfies e₂ ∨
        (chiUnstut S r.lastState).Satisfies e₂ := by
    rw [hneq, hunstut]
    constructor
    · rintro ⟨a, hfair, hen, hneState⟩
      by_cases heq : S.IsStateEquiv a r.lastState
      · exact Or.inr ⟨a, hfair, hen, heq, hneState⟩
      · exact Or.inl ⟨a, hfair, hen, heq⟩
    · rintro (⟨a, hfair, hen, hnotEq⟩ | ⟨a, hfair, hen, _, hneState⟩)
      · refine ⟨a, hfair, hen, fun hself ↦ hnotEq ?_⟩
        rw [S.isStateEquiv_iff]
        intro v f hspec
        have hv := congrFun hself v
        rw [Protocol.nextState_apply, e₂.toProtocol_post_fixed hspec] at hv
        exact hv
      · exact ⟨a, hfair, hen, hneState⟩
  rw [e₂.toProtocol.isStutteringCex_iff Φ r]
  simp only [piStutAlt, PruningConstraint.satisfies_or,
    satisfies_piSafe_iff_not_isRun hrun₁ e₂,
    satisfies_chiDeadlocked_iff r.lastState e₂, Completion.toProtocol_fairness,
    hnotLive₁, not_false_eq_true, true_and]
  constructor
  · intro h ⟨hrun₂, hself₂, hnotDead₂⟩
    rcases h with hnr | hne | hu | hd
    · exact hnr hrun₂
    · obtain ⟨a, hfair, hen, hneState⟩ := hnotSelf.mpr (Or.inl hne)
      exact hneState (hself₂ a hfair hen)
    · obtain ⟨a, hfair, hen, hneState⟩ := hnotSelf.mpr (Or.inr hu)
      exact hneState (hself₂ a hfair hen)
    · exact hnotDead₂ hd
  · intro hnotCex
    by_cases hrun₂ : e₂.toProtocol.IsRun r
    · by_cases hdead₂ : e₂.toProtocol.toLTS.IsTerminal r.lastState
      · exact Or.inr (Or.inr (Or.inr hdead₂))
      · have hex : ∃ a, (S.fairness a).isFair = true ∧ r.lastState ∈ e₂.toProtocol.enabled a ∧
            e₂.toProtocol.nextState a r.lastState ≠ r.lastState := by
          by_contra hall
          push Not at hall
          exact hnotCex ⟨hrun₂, hall, hdead₂⟩
        rcases hnotSelf.mp hex with hne | hu
        · exact Or.inr (Or.inl hne)
        · exact Or.inr (Or.inr (Or.inl hu))
    · exact Or.inl hrun₂

/-- Repaired `π_stut_alt` is exact (`main.tex:1434-1435`, `1479-1485`). -/
theorem piStutAlt_isExact
    {S : ProtocolSketch Var Act DataSrt DataVal Op}
    [Fintype Act] [Fintype Var] [Fintype S.PreHole]
    {Φ : ProtocolProperty S.State} {r : FiniteRun S.State Act} {e₁ : Completion S}
    (hcex₁ : e₁.toProtocol.IsStutteringCex Φ r) :
    IsExactPruning Φ (.stuttering r) (piStutAlt r e₁) := by
  rw [isExactPruning_iff]
  intro e₂
  simpa only [Protocol.isCounterexample_stuttering] using satisfies_piStutAlt_iff hcex₁ e₂

end Generalization

end Papers.arxiv_2501_14585
