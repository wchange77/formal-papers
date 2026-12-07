module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Bouyer, B Srivathsan, Vaishnavi
   Vishwanath, "Model-checking real-time systems: revisiting the alternating automaton route",
   arXiv:2501.17576, https://arxiv.org/abs/2501.17576. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17576.MTL
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.NormNum

/-!
# Bounded Width of One-Sided MTL 1-ATAs (`lem:mtltobddcon`)

This module proves **Lemma 3.2 (`lem:mtltobddcon`, `main.tex:333-335, 1382-1406`)**: for every
one-sided MTL formula `φ`, the modified 1-ATA `𝒜'_φ` with clock deactivation has bounded width
(both for `mtlToATA φ` with bound `widthBound φ` and for the literal Appendix A clause
`mtlToATALiteral φ` with bound `widthBound φ + (mtlClosure φ).card`), together with the concrete
Fig. 3 witness `(F a) U_{[1,2]} c`.
-/

public section

namespace Papers.arxiv_2501_17576

section

variable {α : Type*}

/-! ### Lemma 3.2 (`lem:mtltobddcon`): Bounded Width for One-Sided MTL -/

/-- Structural active-state width bound `k_ψ` from Appendix A (`main.tex:1386-1391`). -/
def widthBound {α : Type*} : MTLFormula α → ℕ
  | .atom _ => 1
  | .negAtom _ => 1
  | .and ψ₁ ψ₂ => if (MTLFormula.and ψ₁ ψ₂).isPureLTL then 1 else widthBound ψ₁ + widthBound ψ₂
  | .or ψ₁ ψ₂ => max (widthBound ψ₁) (widthBound ψ₂)
  | .next _ ψ' => widthBound ψ'
  | .untilOp _ _ ψ₂ => widthBound ψ₂

theorem one_le_widthBound {α : Type*} (ψ : MTLFormula α) : 1 ≤ widthBound ψ := by
  induction ψ with
  | atom _ => exact le_rfl
  | negAtom _ => exact le_rfl
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    unfold widthBound
    split_ifs
    · exact le_rfl
    · omega
  | or ψ₁ ψ₂ ih₁ _ => exact le_trans ih₁ (le_max_left _ _)
  | next _ _ ih => exact ih
  | untilOp _ _ _ _ ih₂ => exact ih₂

/-- Whether a location in `MTLLoc α` originates from a pure LTL subformula. -/
def MTLLoc.isPureLTLLoc {α : Type*} : MTLLoc α → Bool
  | .init => false
  | .formula ψ => ψ.isPureLTL
  | .nextR I ψ => (I == Interval.univ) && ψ.isPureLTL

/-- Inductive predicate tracking states that can appear from pure LTL obligations:
with `deactNext = true`, all states are inactive pure-LTL locations;
with `deactNext = false`, active states only have pure-LTL `nextR` locations at clock `0` (before
time elapse). -/
private def IsPureLTLState {α : Type*} (deactNext : Bool) (s : State (MTLLoc α)) : Prop :=
  s.1.isPureLTLLoc = true ∧
    (s.2 = .inactive ∨ (deactNext = false ∧ s.2 = .active 0 ∧ ∃ ψ, s.1 = .nextR Interval.univ ψ))

private theorem mem_minModel_map_applyDeactivate_iff {Q : Type*} (C : Conjunct Q) (v : ClockVal)
    (s : State Q) :
    s ∈ Conjunct.minModel (C.map Atom.applyDeactivate) v ↔ s ∈ Conjunct.minModel C .inactive := by
  simp only [Conjunct.mem_minModel_iff, List.mem_map]
  constructor
  · rintro (⟨⟨a, _, hEq⟩, _⟩ | ⟨⟨a, ha, hEq⟩, hv⟩ | ⟨⟨a, ha, hEq⟩, hv⟩)
    · cases a <;> simp only [Atom.applyDeactivate_loc, Atom.applyDeactivate_resetLoc,
        Atom.applyDeactivate_deactivateLoc, Atom.applyDeactivate_guard, Atom.applyDeactivate_ff,
        reduceCtorEq] at hEq
    · cases a <;> simp only [Atom.applyDeactivate_loc, Atom.applyDeactivate_resetLoc,
        Atom.applyDeactivate_deactivateLoc, Atom.applyDeactivate_guard, Atom.applyDeactivate_ff,
        Atom.resetLoc.injEq, reduceCtorEq] at hEq
      subst hEq
      exact Or.inr (Or.inl ⟨ha, hv⟩)
    · cases a <;> simp only [Atom.applyDeactivate_loc, Atom.applyDeactivate_resetLoc,
        Atom.applyDeactivate_deactivateLoc, Atom.applyDeactivate_guard, Atom.applyDeactivate_ff,
        Atom.deactivateLoc.injEq, reduceCtorEq] at hEq
      · subst hEq; exact Or.inl ⟨ha, hv⟩
      · subst hEq; exact Or.inr (Or.inr ⟨ha, hv⟩)
  · rintro (⟨ha, hv⟩ | ⟨ha, hv⟩ | ⟨ha, hv⟩)
    · exact Or.inr (Or.inr ⟨⟨.loc s.1, ha, Atom.applyDeactivate_loc _⟩, hv⟩)
    · exact Or.inr (Or.inl ⟨⟨.resetLoc s.1, ha, Atom.applyDeactivate_resetLoc _⟩, hv⟩)
    · exact Or.inr (Or.inr ⟨⟨.deactivateLoc s.1, ha, Atom.applyDeactivate_deactivateLoc _⟩, hv⟩)

private theorem mem_minModel_map_applyReset_iff {Q : Type*} (C : Conjunct Q) (v : ClockVal)
    (s : State Q) :
    s ∈ Conjunct.minModel (C.map Atom.applyReset) v ↔ s ∈ Conjunct.minModel C (.active 0) := by
  simp only [Conjunct.mem_minModel_iff, List.mem_map]
  constructor
  · rintro (⟨⟨a, _, hEq⟩, _⟩ | ⟨⟨a, ha, hEq⟩, hv⟩ | ⟨⟨a, ha, hEq⟩, hv⟩)
    · cases a <;> simp only [Atom.applyReset_loc, Atom.applyReset_resetLoc,
        Atom.applyReset_deactivateLoc, Atom.applyReset_guard, Atom.applyReset_ff,
        reduceCtorEq] at hEq
      split_ifs at hEq
    · cases a <;> simp only [Atom.applyReset_loc, Atom.applyReset_resetLoc,
        Atom.applyReset_deactivateLoc, Atom.applyReset_guard, Atom.applyReset_ff,
        Atom.resetLoc.injEq, reduceCtorEq] at hEq
      · subst hEq; exact Or.inl ⟨ha, hv⟩
      · subst hEq; exact Or.inr (Or.inl ⟨ha, hv⟩)
      · split_ifs at hEq
    · cases a <;> simp only [Atom.applyReset_loc, Atom.applyReset_resetLoc,
        Atom.applyReset_deactivateLoc, Atom.applyReset_guard, Atom.applyReset_ff,
        Atom.deactivateLoc.injEq, reduceCtorEq] at hEq
      · subst hEq; exact Or.inr (Or.inr ⟨ha, hv⟩)
      · split_ifs at hEq
  · rintro (⟨ha, hv⟩ | ⟨ha, hv⟩ | ⟨ha, hv⟩)
    · exact Or.inr (Or.inl ⟨⟨.loc s.1, ha, Atom.applyReset_loc _⟩, hv⟩)
    · exact Or.inr (Or.inl ⟨⟨.resetLoc s.1, ha, Atom.applyReset_resetLoc _⟩, hv⟩)
    · exact Or.inr (Or.inr ⟨⟨.deactivateLoc s.1, ha, Atom.applyReset_deactivateLoc _⟩, hv⟩)

private theorem pureLTL_minModel_of_mtlDelta [DecidableEq α] (deactNext : Bool)
    (ψ : MTLFormula α) (hp : ψ.isPureLTL = true) (a : α)
    {C : Conjunct (MTLLoc α)} (hC : C ∈ (mtlDelta deactNext ψ a).toDNF) :
    ∀ s ∈ Conjunct.minModel C .inactive, IsPureLTLState deactNext s := by
  classical
  induction ψ generalizing C with
  | atom b =>
    rw [mtlDelta_atom] at hC
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, Formula.toDNF_tt, List.mem_cons, List.not_mem_nil,
        or_false] at hC
      subst hC
      intro s hs
      simp [Conjunct.mem_minModel_iff] at hs
    · simp only [hba, ↓reduceIte, Formula.toDNF_ff, List.not_mem_nil] at hC
  | negAtom b =>
    rw [mtlDelta_negAtom] at hC
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, Formula.toDNF_ff, List.not_mem_nil] at hC
    · simp only [hba, ↓reduceIte, Formula.toDNF_tt, List.mem_cons, List.not_mem_nil,
        or_false] at hC
      subst hC
      intro s hs
      simp [Conjunct.mem_minModel_iff] at hs
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [MTLFormula.isPureLTL_and, Bool.and_eq_true] at hp
    simp only [mtlDelta_and, hp.1, hp.2, ↓reduceIte, Formula.toDNF_and, Formula.toDNF_deactivate,
      List.mem_flatMap, List.mem_map] at hC
    rcases hC with ⟨C₁, ⟨C₁', hC₁', rfl⟩, C₂, ⟨C₂', hC₂', rfl⟩, rfl⟩
    intro s hs
    rw [Conjunct.minModel_append, Finset.mem_union,
      mem_minModel_map_applyDeactivate_iff, mem_minModel_map_applyDeactivate_iff] at hs
    rcases hs with hs | hs
    · exact ih₁ hp.1 hC₁' s hs
    · exact ih₂ hp.2 hC₂' s hs
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [MTLFormula.isPureLTL_or, Bool.and_eq_true] at hp
    simp only [mtlDelta_or, hp.1, hp.2, ↓reduceIte, Formula.toDNF_or, Formula.toDNF_deactivate,
      List.mem_append, List.mem_map] at hC
    rcases hC with ⟨C₁', hC₁', rfl⟩ | ⟨C₂', hC₂', rfl⟩
    · intro s hs
      rw [mem_minModel_map_applyDeactivate_iff] at hs
      exact ih₁ hp.1 hC₁' s hs
    · intro s hs
      rw [mem_minModel_map_applyDeactivate_iff] at hs
      exact ih₂ hp.2 hC₂' s hs
  | next I ψ₁ _ =>
    simp only [MTLFormula.isPureLTL_next, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨rfl, hp1⟩
    rw [mtlDelta_next] at hC
    cases deactNext with
    | true =>
      have hcond : (true && (MTLFormula.next Interval.univ ψ₁).isPureLTL) = true := by
        simp [hp1]
      simp only [hcond, ↓reduceIte, Formula.toDNF_deactivate, Formula.toDNF_loc, List.map_cons,
        List.map_nil, Atom.applyDeactivate_loc, List.mem_cons, List.not_mem_nil, or_false] at hC
      subst hC
      intro s hs
      rw [Conjunct.mem_minModel_iff] at hs
      simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, Atom.deactivateLoc.injEq,
        false_or, false_and, or_false] at hs
      rcases hs with ⟨h1, h2⟩
      unfold IsPureLTLState
      rw [h1, h2]
      exact ⟨by simp [MTLLoc.isPureLTLLoc, hp1], Or.inl rfl⟩
    | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Formula.toDNF_reset,
        Formula.toDNF_loc, List.map_cons, List.map_nil, Atom.applyReset_loc, List.mem_cons,
        List.not_mem_nil, or_false] at hC
      subst hC
      intro s hs
      rw [Conjunct.mem_minModel_iff] at hs
      simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, Atom.resetLoc.injEq,
        false_or, false_and, or_false] at hs
      rcases hs with ⟨h1, h2⟩
      unfold IsPureLTLState
      rw [h1, h2]
      exact ⟨by simp [MTLLoc.isPureLTLLoc, hp1], Or.inr ⟨rfl, rfl, ψ₁, rfl⟩⟩
  | untilOp I ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [MTLFormula.isPureLTL_untilOp, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨⟨rfl, hp1⟩, hp2⟩
    simp only [mtlDelta_untilOp, wrapClock_of_pure hp1, wrapClock_of_pure hp2, Formula.toDNF_or,
      Formula.toDNF_and, Formula.toDNF_deactivate, Formula.toDNF_guard, Formula.toDNF_loc,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hC
    rcases hC with ⟨C₂, ⟨C₂', hC₂', rfl⟩, Cg, rfl, rfl⟩ | ⟨C₁, ⟨C₁', hC₁', rfl⟩, Cu, rfl, rfl⟩
    · intro s hs
      rw [Conjunct.minModel_append, Finset.mem_union, mem_minModel_map_applyDeactivate_iff] at hs
      rcases hs with hs | hs
      · exact ih₂ hp2 hC₂' s hs
      · simp [Conjunct.mem_minModel_iff] at hs
    · intro s hs
      rw [Conjunct.minModel_append, Finset.mem_union, mem_minModel_map_applyDeactivate_iff] at hs
      rcases hs with hs | hs
      · exact ih₁ hp1 hC₁' s hs
      · simp only [Conjunct.mem_minModel_iff, List.mem_cons, List.not_mem_nil, reduceCtorEq,
          Atom.loc.injEq, false_and, or_false] at hs
        rcases hs with ⟨h1, h2⟩
        unfold IsPureLTLState
        rw [h1, h2]
        exact ⟨by simp [MTLLoc.isPureLTLLoc, hp1, hp2], Or.inl rfl⟩

private theorem pureLTLState_preserved_step [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α)
    {d : NNReal} {a : α} {γ γ' : Config (MTLLoc α)}
    (hγ : ∀ s ∈ γ, IsPureLTLState deactNext s)
    (hstep : (mtlToATAFull deactNext φ).Step d a γ γ') :
    ∀ s ∈ γ', IsPureLTLState deactNext s := by
  classical
  rw [OneATA.step_iff, OneATA.discreteStep_iff] at hstep
  rcases hstep with ⟨ch, hmem, _, hγ'⟩
  intro r hr
  obtain ⟨s, hs, hrs⟩ := (hγ' r).1 hr
  rw [Config.mem_shift_iff] at hs
  rcases hs with ⟨v₀, hv₀, hval⟩
  have hp := hγ (s.1, v₀) hv₀
  have hC := hmem s ((Config.mem_shift_iff _ _ _).2 ⟨v₀, hv₀, hval⟩)
  rw [mtlToATAFull_trans] at hC
  cases hloc : s.1 with
  | init => simp [hloc, IsPureLTLState, MTLLoc.isPureLTLLoc] at hp
  | formula ψ =>
    rw [hloc] at hp hC
    rw [mtlLocDelta_formula] at hC
    have hpψ : ψ.isPureLTL = true := hp.1
    have hv0_inact : v₀ = .inactive := by
      rcases hp.2 with h | ⟨_, _, _, hEq⟩
      · exact h
      · cases hEq
    have hs2 : s.2 = .inactive := by rw [hval, hv0_inact, ClockVal.addDelay_inactive]
    rw [hs2] at hrs
    exact pureLTL_minModel_of_mtlDelta deactNext ψ hpψ a hC r hrs
  | nextR I ψ =>
    rw [hloc] at hp hC
    rw [mtlLocDelta_nextR] at hC
    simp only [IsPureLTLState, MTLLoc.isPureLTLLoc, Bool.and_eq_true, beq_iff_eq] at hp
    have hpψ : ψ.isPureLTL = true := hp.1.2
    simp only [wrapClock_of_pure hpψ, Formula.toDNF_and, Formula.toDNF_guard,
      Formula.toDNF_deactivate, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hC
    rcases hC with ⟨Cg, rfl, C', ⟨C₀, hC₀, rfl⟩, hEq⟩
    rw [← hEq, Conjunct.minModel_append, Finset.mem_union] at hrs
    rcases hrs with hrs | hrs
    · simp [Conjunct.mem_minModel_iff] at hrs
    · rw [mem_minModel_map_applyDeactivate_iff] at hrs
      exact pureLTL_minModel_of_mtlDelta deactNext ψ hpψ a hC₀ r hrs

private theorem pureLTLState_preserved_run [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α)
    {w : TimedWord α} {γ γ' : Config (MTLLoc α)}
    (hγ : ∀ s ∈ γ, IsPureLTLState deactNext s)
    (hrun : (mtlToATAFull deactNext φ).Run w γ γ') :
    ∀ s ∈ γ', IsPureLTLState deactNext s := by
  induction w generalizing γ with
  | nil =>
    rw [OneATA.run_nil_iff] at hrun
    subst hrun
    exact hγ
  | cons da rest ih =>
    rcases da with ⟨d, a⟩
    rw [OneATA.run_cons_iff] at hrun
    rcases hrun with ⟨γ₁, hstep, hrest⟩
    exact ih (pureLTLState_preserved_step deactNext φ hγ hstep) hrest

/-- Every configuration reachable in `mtlToATAFull deactNext φ` from a state set `γ` can be split
into a main active part of width `≤ k` plus pure-LTL states. -/
private noncomputable def BoundedUpToPure {α : Type*} (deactNext : Bool) (k : ℕ)
    (γ : Config (MTLLoc α)) : Prop := by
  classical
  exact ((γ.filter fun s : State (MTLLoc α) ↦ s.2.isActive).filter
    fun s : State (MTLLoc α) ↦ ¬ IsPureLTLState deactNext s).card ≤ k

private theorem boundedUpToPure_iff {α : Type*} (deactNext : Bool) (k : ℕ)
    (γ : Config (MTLLoc α))
    [DecidablePred fun s : State (MTLLoc α) ↦ ¬ IsPureLTLState deactNext s] :
    BoundedUpToPure deactNext k γ ↔
      ((γ.filter fun s : State (MTLLoc α) ↦ s.2.isActive).filter
        fun s : State (MTLLoc α) ↦ ¬ IsPureLTLState deactNext s).card ≤ k := by
  unfold BoundedUpToPure
  apply Iff.of_eq
  congr 1
  congr 1
  ext s
  simp only [Finset.mem_filter]

private theorem boundedUpToPure_of_pure {α : Type*} (deactNext : Bool) {γ : Config (MTLLoc α)}
    (h : ∀ s ∈ γ, IsPureLTLState deactNext s) : BoundedUpToPure deactNext 0 γ := by
  classical
  rw [boundedUpToPure_iff]
  have hempty :
      ((γ.filter fun s : State (MTLLoc α) ↦ s.2.isActive).filter
        fun s : State (MTLLoc α) ↦ ¬ IsPureLTLState deactNext s) = ∅ := by
    ext s
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hs
    exact h s hs.1
  rw [hempty, Finset.card_empty]

private theorem boundedUpToPure_mono_k {α : Type*} {deactNext : Bool} {k₁ k₂ : ℕ}
    {γ : Config (MTLLoc α)} (hk : k₁ ≤ k₂) (h : BoundedUpToPure deactNext k₁ γ) :
    BoundedUpToPure deactNext k₂ γ := by
  classical
  rw [boundedUpToPure_iff] at h ⊢
  exact le_trans h hk

private theorem boundedUpToPure_union {α : Type*} [DecidableEq (State (MTLLoc α))]
    {deactNext : Bool} {k₁ k₂ : ℕ} {γ₁ γ₂ : Config (MTLLoc α)}
    (h1 : BoundedUpToPure deactNext k₁ γ₁) (h2 : BoundedUpToPure deactNext k₂ γ₂) :
    BoundedUpToPure deactNext (k₁ + k₂) (γ₁ ∪ γ₂) := by
  classical
  rw [boundedUpToPure_iff] at h1 h2 ⊢
  rw [Finset.filter_union, Finset.filter_union]
  exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)

private theorem run_union_split {Q α : Type*} [DecidableEq (State Q)] (A : OneATA Q α)
    {w : TimedWord α} {γ₁ γ₂ γ' : Config Q} (hrun : A.Run w (γ₁ ∪ γ₂) γ') :
    ∃ γ₁' γ₂', A.Run w γ₁ γ₁' ∧ A.Run w γ₂ γ₂' ∧ γ' ⊆ γ₁' ∪ γ₂' := by
  classical
  induction w generalizing γ₁ γ₂ with
  | nil =>
    rw [OneATA.run_nil_iff] at hrun
    subst hrun
    exact ⟨γ₁, γ₂, (OneATA.run_nil_iff _ _ _).2 rfl, (OneATA.run_nil_iff _ _ _).2 rfl,
      Finset.Subset.rfl⟩
  | cons da rest ih =>
    rcases da with ⟨d, a⟩
    rw [OneATA.run_cons_iff] at hrun
    rcases hrun with ⟨γm, hstep, hrest⟩
    rw [OneATA.step_iff, OneATA.discreteStep_iff] at hstep
    rcases hstep with ⟨ch, hmem, hsat, hγm⟩
    let γ₁m : Config Q := (Config.shift d γ₁).biUnion fun s ↦ Conjunct.minModel (ch s) s.2
    let γ₂m : Config Q := (Config.shift d γ₂).biUnion fun s ↦ Conjunct.minModel (ch s) s.2
    have hstep1 : A.Step d a γ₁ γ₁m := by
      rw [OneATA.step_iff, OneATA.discreteStep_iff]
      exact ⟨ch, fun s hs ↦ hmem s (Config.shift_mono Finset.subset_union_left hs),
        fun s hs ↦ hsat s (Config.shift_mono Finset.subset_union_left hs),
        fun r ↦ by simp only [γ₁m, Finset.mem_biUnion]⟩
    have hstep2 : A.Step d a γ₂ γ₂m := by
      rw [OneATA.step_iff, OneATA.discreteStep_iff]
      exact ⟨ch, fun s hs ↦ hmem s (Config.shift_mono Finset.subset_union_right hs),
        fun s hs ↦ hsat s (Config.shift_mono Finset.subset_union_right hs),
        fun r ↦ by simp only [γ₂m, Finset.mem_biUnion]⟩
    have hEq : γm = γ₁m ∪ γ₂m := by
      ext r
      rw [hγm, Finset.mem_union]
      simp only [γ₁m, γ₂m, Finset.mem_biUnion, Config.shift_union, Finset.mem_union]
      constructor
      · rintro ⟨s, hs | hs, hrs⟩
        · exact Or.inl ⟨s, hs, hrs⟩
        · exact Or.inr ⟨s, hs, hrs⟩
      · rintro (⟨s, hs, hrs⟩ | ⟨s, hs, hrs⟩)
        · exact ⟨s, Or.inl hs, hrs⟩
        · exact ⟨s, Or.inr hs, hrs⟩
    rw [hEq] at hrest
    obtain ⟨γ₁', γ₂', hrun1, hrun2, hsubFin⟩ := ih hrest
    exact ⟨γ₁', γ₂', (OneATA.run_cons_iff _ _ _ _ _ _).2 ⟨γ₁m, hstep1, hrun1⟩,
      (OneATA.run_cons_iff _ _ _ _ _ _).2 ⟨γ₂m, hstep2, hrun2⟩, hsubFin⟩

private theorem boundedUpToPure_subset {α : Type*} {deactNext : Bool} {k : ℕ}
    {γ₁ γ₂ : Config (MTLLoc α)} (hsub : γ₁ ⊆ γ₂) (h : BoundedUpToPure deactNext k γ₂) :
    BoundedUpToPure deactNext k γ₁ := by
  classical
  rw [boundedUpToPure_iff] at h ⊢
  refine le_trans (Finset.card_le_card ?_) h
  exact Finset.filter_subset_filter _ (Finset.filter_subset_filter _ hsub)

private theorem oneSided_boundedUpToPure [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α)
    (ψ : MTLFormula α) (hos : ψ.IsOneSided) :
    ∀ (a : α) (C : Conjunct (MTLLoc α)),
      C ∈ (mtlDelta deactNext ψ a).toDNF →
      ∀ (w : TimedWord α) (γ : Config (MTLLoc α)),
        (mtlToATAFull deactNext φ).Run w
          (Conjunct.minModel C (if ψ.isPureLTL then .inactive else .active 0)) γ →
        BoundedUpToPure deactNext (widthBound ψ) γ := by
  classical
  induction ψ with
  | atom b =>
    intro a C hC w γ hrun
    rw [mtlDelta_atom] at hC
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, Formula.toDNF_tt, List.mem_cons, List.not_mem_nil,
        or_false] at hC
      subst hC
      have hempty : Conjunct.minModel ([] : Conjunct (MTLLoc α))
          (if (MTLFormula.atom b).isPureLTL then .inactive else .active 0) = ∅ := by
        ext s; simp [Conjunct.mem_minModel_iff]
      rw [hempty] at hrun
      have hpure : ∀ s ∈ γ, IsPureLTLState deactNext s :=
        pureLTLState_preserved_run deactNext φ (fun s hs ↦ by cases hs) hrun
      exact boundedUpToPure_mono_k (Nat.zero_le _) (boundedUpToPure_of_pure deactNext hpure)
    · simp only [hba, ↓reduceIte, Formula.toDNF_ff, List.not_mem_nil] at hC
  | negAtom b =>
    intro a C hC w γ hrun
    rw [mtlDelta_negAtom] at hC
    by_cases hba : b = a
    · simp only [hba, ↓reduceIte, Formula.toDNF_ff, List.not_mem_nil] at hC
    · simp only [hba, ↓reduceIte, Formula.toDNF_tt, List.mem_cons, List.not_mem_nil,
        or_false] at hC
      subst hC
      have hempty : Conjunct.minModel ([] : Conjunct (MTLLoc α))
          (if (MTLFormula.negAtom b).isPureLTL then .inactive else .active 0) = ∅ := by
        ext s; simp [Conjunct.mem_minModel_iff]
      rw [hempty] at hrun
      have hpure : ∀ s ∈ γ, IsPureLTLState deactNext s :=
        pureLTLState_preserved_run deactNext φ (fun s hs ↦ by cases hs) hrun
      exact boundedUpToPure_mono_k (Nat.zero_le _) (boundedUpToPure_of_pure deactNext hpure)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro a C hC w γ hrun
    rw [MTLFormula.isOneSided_and_iff] at hos
    by_cases hp : (MTLFormula.and ψ₁ ψ₂).isPureLTL = true
    · have hpure0 : ∀ s ∈ Conjunct.minModel C .inactive, IsPureLTLState deactNext s :=
        pureLTL_minModel_of_mtlDelta deactNext (.and ψ₁ ψ₂) hp a hC
      have hrun' : (mtlToATAFull deactNext φ).Run w (Conjunct.minModel C .inactive) γ := by
        simpa [hp] using hrun
      have hpure := pureLTLState_preserved_run deactNext φ hpure0 hrun'
      exact boundedUpToPure_mono_k (Nat.zero_le _) (boundedUpToPure_of_pure deactNext hpure)
    · have hp_false : (MTLFormula.and ψ₁ ψ₂).isPureLTL = false := Bool.eq_false_iff.2 hp
      have hrun' : (mtlToATAFull deactNext φ).Run w (Conjunct.minModel C (.active 0)) γ := by
        simpa [hp_false] using hrun
      simp only [mtlDelta_and, Formula.toDNF_and, List.mem_flatMap, List.mem_map] at hC
      rcases hC with ⟨C₁, hC₁, C₂, hC₂, rfl⟩
      rw [Conjunct.minModel_append] at hrun'
      obtain ⟨γ₁, γ₂, hrun1, hrun2, hsub⟩ := run_union_split _ hrun'
      have hb1 : BoundedUpToPure deactNext (widthBound ψ₁) γ₁ := by
        cases hp1 : ψ₁.isPureLTL with
        | true =>
          simp only [hp1, ↓reduceIte, Formula.toDNF_deactivate, List.mem_map] at hC₁
          rcases hC₁ with ⟨C₁', hC₁', rfl⟩
          have hEq : Conjunct.minModel (C₁'.map Atom.applyDeactivate) (.active 0) =
              Conjunct.minModel C₁' .inactive := by
            ext s; exact mem_minModel_map_applyDeactivate_iff C₁' (.active 0) s
          rw [hEq] at hrun1
          exact ih₁ hos.1 a C₁' hC₁' w γ₁ (by simpa [hp1] using hrun1)
        | false =>
          simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hC₁
          exact ih₁ hos.1 a C₁ hC₁ w γ₁ (by simpa [hp1] using hrun1)
      have hb2 : BoundedUpToPure deactNext (widthBound ψ₂) γ₂ := by
        cases hp2 : ψ₂.isPureLTL with
        | true =>
          simp only [hp2, ↓reduceIte, Formula.toDNF_deactivate, List.mem_map] at hC₂
          rcases hC₂ with ⟨C₂', hC₂', rfl⟩
          have hEq : Conjunct.minModel (C₂'.map Atom.applyDeactivate) (.active 0) =
              Conjunct.minModel C₂' .inactive := by
            ext s; exact mem_minModel_map_applyDeactivate_iff C₂' (.active 0) s
          rw [hEq] at hrun2
          exact ih₂ hos.2 a C₂' hC₂' w γ₂ (by simpa [hp2] using hrun2)
        | false =>
          simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hC₂
          exact ih₂ hos.2 a C₂ hC₂ w γ₂ (by simpa [hp2] using hrun2)
      have hwb : widthBound (.and ψ₁ ψ₂) = widthBound ψ₁ + widthBound ψ₂ := by
        simp [widthBound, hp_false]
      rw [hwb]
      exact boundedUpToPure_subset hsub (boundedUpToPure_union hb1 hb2)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro a C hC w γ hrun
    rw [MTLFormula.isOneSided_or_iff] at hos
    by_cases hp : (MTLFormula.or ψ₁ ψ₂).isPureLTL = true
    · have hpure0 := pureLTL_minModel_of_mtlDelta deactNext (.or ψ₁ ψ₂) hp a hC
      have hrun' : (mtlToATAFull deactNext φ).Run w (Conjunct.minModel C .inactive) γ := by
        simpa [hp] using hrun
      exact boundedUpToPure_mono_k (Nat.zero_le _)
        (boundedUpToPure_of_pure deactNext (pureLTLState_preserved_run deactNext φ hpure0 hrun'))
    · have hp_false : (MTLFormula.or ψ₁ ψ₂).isPureLTL = false := Bool.eq_false_iff.2 hp
      have hrun' : (mtlToATAFull deactNext φ).Run w (Conjunct.minModel C (.active 0)) γ := by
        simpa [hp_false] using hrun
      simp only [mtlDelta_or, Formula.toDNF_or, List.mem_append] at hC
      rcases hC with hC₁ | hC₂
      · have hb1 : BoundedUpToPure deactNext (widthBound ψ₁) γ := by
          cases hp1 : ψ₁.isPureLTL with
          | true =>
            simp only [hp1, ↓reduceIte, Formula.toDNF_deactivate, List.mem_map] at hC₁
            rcases hC₁ with ⟨C₁', hC₁', rfl⟩
            have hEq : Conjunct.minModel (C₁'.map Atom.applyDeactivate) (.active 0) =
                Conjunct.minModel C₁' .inactive := by
              ext s; exact mem_minModel_map_applyDeactivate_iff C₁' (.active 0) s
            rw [hEq] at hrun'
            exact ih₁ hos.1 a C₁' hC₁' w γ (by simpa [hp1] using hrun')
          | false =>
            simp only [hp1, Bool.false_eq_true, ↓reduceIte] at hC₁
            exact ih₁ hos.1 a C hC₁ w γ (by simpa [hp1] using hrun')
        exact boundedUpToPure_mono_k (le_max_left _ _) hb1
      · have hb2 : BoundedUpToPure deactNext (widthBound ψ₂) γ := by
          cases hp2 : ψ₂.isPureLTL with
          | true =>
            simp only [hp2, ↓reduceIte, Formula.toDNF_deactivate, List.mem_map] at hC₂
            rcases hC₂ with ⟨C₂', hC₂', rfl⟩
            have hEq : Conjunct.minModel (C₂'.map Atom.applyDeactivate) (.active 0) =
                Conjunct.minModel C₂' .inactive := by
              ext s; exact mem_minModel_map_applyDeactivate_iff C₂' (.active 0) s
            rw [hEq] at hrun'
            exact ih₂ hos.2 a C₂' hC₂' w γ (by simpa [hp2] using hrun')
          | false =>
            simp only [hp2, Bool.false_eq_true, ↓reduceIte] at hC₂
            exact ih₂ hos.2 a C hC₂ w γ (by simpa [hp2] using hrun')
        exact boundedUpToPure_mono_k (le_max_right _ _) hb2
  | next I ψ₁ ih =>
    intro a C hC w γ hrun
    rw [MTLFormula.isOneSided_next_iff] at hos
    by_cases hp : (MTLFormula.next I ψ₁).isPureLTL = true
    · have hpure0 := pureLTL_minModel_of_mtlDelta deactNext (.next I ψ₁) hp a hC
      have hrun' : (mtlToATAFull deactNext φ).Run w (Conjunct.minModel C .inactive) γ := by
        simpa [hp] using hrun
      exact boundedUpToPure_mono_k (Nat.zero_le _)
        (boundedUpToPure_of_pure deactNext (pureLTLState_preserved_run deactNext φ hpure0 hrun'))
    · have hp_false : (MTLFormula.next I ψ₁).isPureLTL = false := Bool.eq_false_iff.2 hp
      simp only [mtlDelta_next, hp_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Formula.toDNF_reset, Formula.toDNF_loc, List.map_cons, List.map_nil, Atom.applyReset_loc,
        List.mem_cons, List.not_mem_nil, or_false] at hC
      subst hC
      have hmod : Conjunct.minModel [Atom.resetLoc (MTLLoc.nextR I ψ₁)]
          (if (MTLFormula.next I ψ₁).isPureLTL then .inactive else .active 0) =
          {(MTLLoc.nextR I ψ₁, ClockVal.active 0)} := by
        ext s
        simp only [Conjunct.mem_minModel_iff, List.mem_cons, List.not_mem_nil, reduceCtorEq,
          Atom.resetLoc.injEq, false_or, false_and, or_false, Finset.mem_singleton]
        rcases s with ⟨q, v⟩
        simp only [Prod.mk.injEq]
      rw [hmod] at hrun
      cases w with
      | nil =>
        rw [OneATA.run_nil_iff] at hrun
        subst hrun
        rw [boundedUpToPure_iff]
        refine le_trans ?_ (one_le_widthBound ψ₁)
        exact le_trans (Finset.card_filter_le _ _)
          (le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_singleton]))
      | cons da' rest' =>
        rcases da' with ⟨d', a'⟩
        rw [OneATA.run_cons_iff] at hrun
        rcases hrun with ⟨γ₁, hstep, hrest⟩
        rw [OneATA.step_iff, OneATA.discreteStep_iff] at hstep
        rcases hstep with ⟨ch, hmem, _, hγ₁⟩
        have hshift : (MTLLoc.nextR I ψ₁, ClockVal.active d') ∈
            Config.shift d' ({(MTLLoc.nextR I ψ₁, ClockVal.active 0)} : Config (MTLLoc α)) := by
          rw [Config.mem_shift_iff]
          exact ⟨.active 0, Finset.mem_singleton_self _, by simp⟩
        have hch := hmem _ hshift
        have hγ₁Eq : γ₁ = Conjunct.minModel (ch (.nextR I ψ₁, .active d')) (.active d') := by
          ext r
          rw [hγ₁]
          constructor
          · rintro ⟨s, hs, hr⟩
            rw [Config.mem_shift_iff] at hs
            rcases hs with ⟨v₀, hv₀, hval⟩
            simp only [Finset.mem_singleton] at hv₀
            rcases Prod.mk.inj hv₀ with ⟨hq, hv0⟩
            have hsEq : s = (.nextR I ψ₁, .active d') := by
              rw [hv0] at hval
              exact Prod.ext hq (by simpa using hval)
            rwa [hsEq] at hr
          · intro hr
            exact ⟨(.nextR I ψ₁, .active d'), hshift, hr⟩
        rw [hγ₁Eq] at hrest
        rw [mtlToATAFull_trans, mtlLocDelta_nextR] at hch
        simp only [Formula.toDNF_and, Formula.toDNF_guard, List.mem_flatMap, List.mem_map,
          List.mem_cons, List.not_mem_nil, or_false] at hch
        rcases hch with ⟨Cg, rfl, C₂, hC₂, hEq⟩
        have hmodEq : Conjunct.minModel (ch (.nextR I ψ₁, .active d')) (.active d') =
            Conjunct.minModel C₂ (.active d') := by
          rw [← hEq]
          ext s
          simp only [Conjunct.mem_minModel_iff, List.mem_append, List.mem_singleton,
            reduceCtorEq, false_or]
        rw [hmodEq] at hrest
        cases hp1 : ψ₁.isPureLTL with
        | true =>
          simp only [wrapClock_of_pure hp1, Formula.toDNF_deactivate, List.mem_map] at hC₂
          rcases hC₂ with ⟨C₀, hC₀, rfl⟩
          have hEq2 : Conjunct.minModel (C₀.map Atom.applyDeactivate) (.active d') =
              Conjunct.minModel C₀ .inactive := by
            ext s; exact mem_minModel_map_applyDeactivate_iff C₀ (.active d') s
          rw [hEq2] at hrest
          exact ih hos a' C₀ hC₀ rest' γ (by simpa [hp1] using hrest)
        | false =>
          simp only [wrapClock_of_not_pure hp1, Formula.toDNF_reset, List.mem_map] at hC₂
          rcases hC₂ with ⟨C₀, hC₀, rfl⟩
          have hEq2 : Conjunct.minModel (C₀.map Atom.applyReset) (.active d') =
              Conjunct.minModel C₀ (.active 0) := by
            ext s; exact mem_minModel_map_applyReset_iff C₀ (.active d') s
          rw [hEq2] at hrest
          exact ih hos a' C₀ hC₀ rest' γ (by simpa [hp1] using hrest)
  | untilOp I ψ₁ ψ₂ ih₁ ih₂ =>
    rw [MTLFormula.isOneSided_untilOp_iff] at hos
    have hself : ∀ (w : TimedWord α) (v : ClockVal) (γ : Config (MTLLoc α)),
        (mtlToATAFull deactNext φ).Run w {(.formula (.untilOp I ψ₁ ψ₂), v)} γ →
        BoundedUpToPure deactNext (widthBound ψ₂) γ := by
      intro w
      induction w with
      | nil =>
        intro v γ hrun
        rw [OneATA.run_nil_iff] at hrun
        subst hrun
        rw [boundedUpToPure_iff]
        refine le_trans ?_ (one_le_widthBound ψ₂)
        exact le_trans (Finset.card_filter_le _ _)
          (le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_singleton]))
      | cons da' rest' ihw =>
        rcases da' with ⟨d', a'⟩
        intro v γ hrun
        rw [OneATA.run_cons_iff] at hrun
        rcases hrun with ⟨γ₁, hstep, hrest⟩
        rw [OneATA.step_iff, OneATA.discreteStep_iff] at hstep
        rcases hstep with ⟨ch, hmem, _, hγ₁⟩
        have hshift : (MTLLoc.formula (.untilOp I ψ₁ ψ₂), v.addDelay d') ∈
            Config.shift d' ({(.formula (.untilOp I ψ₁ ψ₂), v)} : Config (MTLLoc α)) := by
          rw [Config.mem_shift_iff]
          exact ⟨v, Finset.mem_singleton_self _, rfl⟩
        have hch := hmem _ hshift
        have hγ₁Eq : γ₁ =
            Conjunct.minModel (ch (.formula (.untilOp I ψ₁ ψ₂), v.addDelay d'))
              (v.addDelay d') := by
          ext r
          rw [hγ₁]
          constructor
          · rintro ⟨s, hs, hr⟩
            rw [Config.mem_shift_iff] at hs
            rcases hs with ⟨v₀, hv₀, hval⟩
            simp only [Finset.mem_singleton] at hv₀
            rcases Prod.mk.inj hv₀ with ⟨hq, hv0⟩
            rw [hv0] at hval
            have hsEq : s = (.formula (.untilOp I ψ₁ ψ₂), v.addDelay d') := Prod.ext hq hval
            rwa [hsEq] at hr
          · intro hr
            exact ⟨(.formula (.untilOp I ψ₁ ψ₂), v.addDelay d'), hshift, hr⟩
        rw [hγ₁Eq] at hrest
        rw [mtlToATAFull_trans, mtlLocDelta_formula] at hch
        simp only [mtlDelta_untilOp, Formula.toDNF_or, Formula.toDNF_and, Formula.toDNF_guard,
          Formula.toDNF_loc, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hch
        rcases hch with ⟨C₂, hC₂, Cg, rfl, hEq⟩ | ⟨C₁, hC₁, Cu, rfl, hEq⟩
        · have hmodEq : Conjunct.minModel
              (ch (.formula (.untilOp I ψ₁ ψ₂), v.addDelay d')) (v.addDelay d') =
              Conjunct.minModel C₂ (v.addDelay d') := by
            rw [← hEq]
            ext s
            simp only [Conjunct.mem_minModel_iff, List.mem_append, List.mem_cons,
              List.not_mem_nil, reduceCtorEq, or_false]
          rw [hmodEq] at hrest
          cases hp2 : ψ₂.isPureLTL with
          | true =>
            simp only [wrapClock_of_pure hp2, Formula.toDNF_deactivate, List.mem_map] at hC₂
            rcases hC₂ with ⟨C₀, hC₀, rfl⟩
            have hEq2 : Conjunct.minModel (C₀.map Atom.applyDeactivate) (v.addDelay d') =
                Conjunct.minModel C₀ .inactive := by
              ext s; exact mem_minModel_map_applyDeactivate_iff C₀ (v.addDelay d') s
            rw [hEq2] at hrest
            exact ih₂ hos.2 a' C₀ hC₀ rest' γ (by simpa [hp2] using hrest)
          | false =>
            simp only [wrapClock_of_not_pure hp2, Formula.toDNF_reset, List.mem_map] at hC₂
            rcases hC₂ with ⟨C₀, hC₀, rfl⟩
            have hEq2 : Conjunct.minModel (C₀.map Atom.applyReset) (v.addDelay d') =
                Conjunct.minModel C₀ (.active 0) := by
              ext s; exact mem_minModel_map_applyReset_iff C₀ (v.addDelay d') s
            rw [hEq2] at hrest
            exact ih₂ hos.2 a' C₀ hC₀ rest' γ (by simpa [hp2] using hrest)
        · simp only [wrapClock_of_pure hos.1, Formula.toDNF_deactivate, List.mem_map] at hC₁
          rcases hC₁ with ⟨C₀, hC₀, rfl⟩
          have hmodEq : Conjunct.minModel
              (ch (.formula (.untilOp I ψ₁ ψ₂), v.addDelay d')) (v.addDelay d') =
              Conjunct.minModel C₀ .inactive ∪
                {(.formula (.untilOp I ψ₁ ψ₂), v.addDelay d')} := by
            rw [← hEq, Conjunct.minModel_append]
            ext ⟨q, wv⟩
            rw [Finset.mem_union, Finset.mem_union, mem_minModel_map_applyDeactivate_iff]
            simp only [Finset.mem_singleton, Conjunct.mem_minModel_iff, List.mem_cons,
              List.not_mem_nil, reduceCtorEq, Atom.loc.injEq, false_and, or_false, Prod.mk.injEq]
          rw [hmodEq] at hrest
          obtain ⟨γp, γu, hrunp, hrunu, hsub⟩ := run_union_split _ hrest
          have hpure0 := pureLTL_minModel_of_mtlDelta deactNext ψ₁ hos.1 a' hC₀
          have hpure := pureLTLState_preserved_run deactNext φ hpure0 hrunp
          have hbp := boundedUpToPure_of_pure deactNext hpure
          have hbu := ihw (v.addDelay d') γu hrunu
          have hsum := boundedUpToPure_union hbp hbu
          rw [zero_add] at hsum
          exact boundedUpToPure_subset hsub hsum
    intro a C hC w γ hrun
    let v0 : ClockVal := if (MTLFormula.untilOp I ψ₁ ψ₂).isPureLTL then .inactive else .active 0
    change (mtlToATAFull deactNext φ).Run w (Conjunct.minModel C v0) γ at hrun
    simp only [mtlDelta_untilOp, Formula.toDNF_or, Formula.toDNF_and, Formula.toDNF_guard,
      Formula.toDNF_loc, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hC
    rcases hC with ⟨C₂, hC₂, Cg, rfl, rfl⟩ | ⟨C₁, hC₁, Cu, rfl, rfl⟩
    · have hmodEq : Conjunct.minModel (C₂ ++ [.guard I]) v0 = Conjunct.minModel C₂ v0 := by
        ext s
        simp only [Conjunct.mem_minModel_iff, List.mem_append, List.mem_cons, List.not_mem_nil,
          reduceCtorEq, or_false]
      rw [hmodEq] at hrun
      cases hp2 : ψ₂.isPureLTL with
      | true =>
        simp only [wrapClock_of_pure hp2, Formula.toDNF_deactivate, List.mem_map] at hC₂
        rcases hC₂ with ⟨C₀, hC₀, rfl⟩
        have hEq2 : Conjunct.minModel (C₀.map Atom.applyDeactivate) v0 =
            Conjunct.minModel C₀ .inactive := by
          ext s; exact mem_minModel_map_applyDeactivate_iff C₀ v0 s
        rw [hEq2] at hrun
        exact ih₂ hos.2 a C₀ hC₀ w γ (by simpa [hp2] using hrun)
      | false =>
        simp only [wrapClock_of_not_pure hp2, Formula.toDNF_reset, List.mem_map] at hC₂
        rcases hC₂ with ⟨C₀, hC₀, rfl⟩
        have hEq2 : Conjunct.minModel (C₀.map Atom.applyReset) v0 =
            Conjunct.minModel C₀ (.active 0) := by
          ext s; exact mem_minModel_map_applyReset_iff C₀ v0 s
        rw [hEq2] at hrun
        exact ih₂ hos.2 a C₀ hC₀ w γ (by simpa [hp2] using hrun)
    · simp only [wrapClock_of_pure hos.1, Formula.toDNF_deactivate, List.mem_map] at hC₁
      rcases hC₁ with ⟨C₀, hC₀, rfl⟩
      have hmodEq : Conjunct.minModel (C₀.map Atom.applyDeactivate ++
            [.loc (.formula (.untilOp I ψ₁ ψ₂))]) v0 =
          Conjunct.minModel C₀ .inactive ∪ {(.formula (.untilOp I ψ₁ ψ₂), v0)} := by
        rw [Conjunct.minModel_append]
        ext ⟨q, wv⟩
        rw [Finset.mem_union, Finset.mem_union, mem_minModel_map_applyDeactivate_iff]
        simp only [Finset.mem_singleton, Conjunct.mem_minModel_iff, List.mem_cons,
          List.not_mem_nil, reduceCtorEq, Atom.loc.injEq, false_and, or_false, Prod.mk.injEq]
      rw [hmodEq] at hrun
      obtain ⟨γp, γu, hrunp, hrunu, hsub⟩ := run_union_split _ hrun
      have hpure0 := pureLTL_minModel_of_mtlDelta deactNext ψ₁ hos.1 a hC₀
      have hpure := pureLTLState_preserved_run deactNext φ hpure0 hrunp
      have hbp := boundedUpToPure_of_pure deactNext hpure
      have hbu := hself w v0 γu hrunu
      have hsum := boundedUpToPure_union hbp hbu
      rw [zero_add] at hsum
      exact boundedUpToPure_subset hsub hsum

private theorem oneSided_run_boundedUpToPure [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α)
    (hos : φ.IsOneSided) (w : TimedWord α) (γ : Config (MTLLoc α))
    (hrun : (mtlToATAFull deactNext φ).Run w (Config.init .init) γ) :
    BoundedUpToPure deactNext (widthBound φ) γ := by
  classical
  cases w with
  | nil =>
    rw [OneATA.run_nil_iff] at hrun
    subst hrun
    rw [boundedUpToPure_iff]
    refine le_trans ?_ (one_le_widthBound φ)
    have hinit : Config.init (MTLLoc.init : MTLLoc α) = {(.init, .active 0)} := by
      ext s; simp
    rw [hinit]
    exact le_trans (Finset.card_filter_le _ _)
      (le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_singleton]))
  | cons da rest =>
    rcases da with ⟨d, a⟩
    rw [OneATA.run_cons_iff] at hrun
    rcases hrun with ⟨γ₁, hstep, hrest⟩
    rw [OneATA.step_iff, OneATA.discreteStep_iff] at hstep
    rcases hstep with ⟨ch, hmem, _, hγ₁⟩
    have hshift : (MTLLoc.init, ClockVal.active d) ∈
        Config.shift d (Config.init (MTLLoc.init : MTLLoc α)) := by
      rw [Config.mem_shift_iff]
      exact ⟨.active 0, (Config.mem_init_iff _ _).2 rfl, by simp⟩
    have hch := hmem _ hshift
    have hγ₁Eq : γ₁ = Conjunct.minModel (ch (.init, .active d)) (.active d) := by
      ext r
      rw [hγ₁]
      constructor
      · rintro ⟨s, hs, hr⟩
        rw [Config.mem_shift_iff] at hs
        rcases hs with ⟨v₀, hv₀, hval⟩
        rw [Config.mem_init_iff] at hv₀
        rcases Prod.mk.inj hv₀ with ⟨hq, hv0⟩
        rw [hv0] at hval
        have hsEq : s = (.init, .active d) := Prod.ext hq (by simpa using hval)
        rwa [hsEq] at hr
      · intro hr
        exact ⟨(.init, .active d), hshift, hr⟩
    rw [hγ₁Eq] at hrest
    rw [mtlToATAFull_trans, mtlLocDelta_init] at hch
    cases hp : φ.isPureLTL with
    | true =>
      simp only [wrapClock_of_pure hp, Formula.toDNF_deactivate, List.mem_map] at hch
      rcases hch with ⟨C₀, hC₀, hEq⟩
      rw [← hEq] at hrest
      have hEq2 : Conjunct.minModel (C₀.map Atom.applyDeactivate) (.active d) =
          Conjunct.minModel C₀ .inactive := by
        ext s; exact mem_minModel_map_applyDeactivate_iff C₀ (.active d) s
      rw [hEq2] at hrest
      exact oneSided_boundedUpToPure deactNext φ φ hos a C₀ hC₀ rest γ (by simpa [hp] using hrest)
    | false =>
      simp only [wrapClock_of_not_pure hp, Formula.toDNF_reset, List.mem_map] at hch
      rcases hch with ⟨C₀, hC₀, hEq⟩
      rw [← hEq] at hrest
      have hEq2 : Conjunct.minModel (C₀.map Atom.applyReset) (.active d) =
          Conjunct.minModel C₀ (.active 0) := by
        ext s; exact mem_minModel_map_applyReset_iff C₀ (.active d) s
      rw [hEq2] at hrest
      exact oneSided_boundedUpToPure deactNext φ φ hos a C₀ hC₀ rest γ (by simpa [hp] using hrest)

/-- **Lemma 3.2 (`lem:mtltobddcon`, `main.tex:333-335`)**: For any one-sided MTL formula `φ`,
the constructed 1-ATA `𝒜'_φ` (`mtlToATA φ`) has bounded width `k_φ = widthBound φ`. -/
theorem mtlToATA_hasWidth_of_isOneSided [DecidableEq α] (φ : MTLFormula α)
    (hos : φ.IsOneSided) : (mtlToATA φ).HasWidth (widthBound φ) := by
  classical
  rw [mtlToATA_eq_restricted, OneATA.hasWidth_iff_after_runs]
  intro w γ hrun
  have hrunFull := (run_restricted_iff_full true φ w _ γ).1 hrun
  have hinit : liftConfig (Config.init (mtlToATARestricted true φ).init) =
      Config.init (MTLLoc.init : MTLLoc α) := by
    ext ⟨q, v⟩
    rw [mem_liftConfig_iff, mtlToATARestricted_init]
    simp only [Config.mem_init_iff, Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · rintro ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨mem_mtlClosure_init φ, rfl, rfl⟩
  rw [hinit] at hrunFull
  have hb := oneSided_run_boundedUpToPure true φ hos w (liftConfig γ) hrunFull
  rw [boundedUpToPure_iff] at hb
  rw [← liftConfig_width γ, Config.width_eq_card_filter]
  have hEq :
      ((liftConfig γ).filter fun s : State (MTLLoc α) ↦ s.2.isActive) =
        ((liftConfig γ).filter fun s : State (MTLLoc α) ↦ s.2.isActive).filter
          fun s : State (MTLLoc α) ↦ ¬ IsPureLTLState true s := by
    ext s
    constructor
    · intro hs
      rw [Finset.mem_filter]
      refine ⟨hs, fun hpure ↦ ?_⟩
      have hact := (Finset.mem_filter.1 hs).2
      rcases hpure.2 with hinact | ⟨hfalse, _⟩
      · rw [hinact] at hact; simp at hact
      · cases hfalse
    · intro hs
      exact (Finset.mem_filter.1 hs).1
  rw [hEq]
  exact hb

/-- **Lemma 3.2 (`lem:mtltobddcon`)** also holds for the literal Appendix A (`main.tex:1346`)
variant `mtlToATALiteral φ`, with bound `widthBound φ + (mtlClosure φ).card`. -/
theorem mtlToATALiteral_hasWidth_of_isOneSided [DecidableEq α] (φ : MTLFormula α)
    (hos : φ.IsOneSided) : (mtlToATALiteral φ).HasWidth (widthBound φ + (mtlClosure φ).card) := by
  classical
  rw [mtlToATALiteral_eq_restricted, OneATA.hasWidth_iff_after_runs]
  intro w γ hrun
  have hrunFull := (run_restricted_iff_full false φ w _ γ).1 hrun
  have hinit : liftConfig (Config.init (mtlToATARestricted false φ).init) =
      Config.init (MTLLoc.init : MTLLoc α) := by
    ext ⟨q, v⟩
    rw [mem_liftConfig_iff, mtlToATARestricted_init]
    simp only [Config.mem_init_iff, Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · rintro ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨mem_mtlClosure_init φ, rfl, rfl⟩
  rw [hinit] at hrunFull
  have hb := oneSided_run_boundedUpToPure false φ hos w (liftConfig γ) hrunFull
  rw [boundedUpToPure_iff] at hb
  rw [← liftConfig_width γ, Config.width_eq_card_filter]
  let A : Finset (State (MTLLoc α)) := (liftConfig γ).filter fun s ↦ s.2.isActive
  have hsplit : A.card =
      (A.filter fun s ↦ ¬ IsPureLTLState false s).card +
        (A.filter fun s ↦ IsPureLTLState false s).card := by
    have hunion : A = (A.filter fun s ↦ ¬ IsPureLTLState false s) ∪
        (A.filter fun s ↦ IsPureLTLState false s) := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hp : IsPureLTLState false s <;> simp [hp]
    have hdisj : Disjoint (A.filter fun s ↦ ¬ IsPureLTLState false s)
        (A.filter fun s ↦ IsPureLTLState false s) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      exact (Finset.mem_filter.1 hs1).2 (Finset.mem_filter.1 hs2).2
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  change A.card ≤ widthBound φ + (mtlClosure φ).card
  rw [hsplit]
  refine Nat.add_le_add hb ?_
  have hinj :
      Set.InjOn Prod.fst (A.filter fun s ↦ IsPureLTLState false s : Set (State (MTLLoc α))) := by
    rintro ⟨q₁, v₁⟩ h1 ⟨q₂, v₂⟩ h2 hq
    simp only [Finset.mem_coe, Finset.mem_filter, A] at h1 h2
    have hv1 : v₁ = .active 0 := by
      rcases h1.2.2 with hinact | ⟨_, hv, _⟩
      · dsimp only at hinact; rw [hinact] at h1; simp at h1
      · exact hv
    have hv2 : v₂ = .active 0 := by
      rcases h2.2.2 with hinact | ⟨_, hv, _⟩
      · dsimp only at hinact; rw [hinact] at h2; simp at h2
      · exact hv
    exact Prod.ext hq (hv1.trans hv2.symm)
  have hsub : (A.filter fun s ↦ IsPureLTLState false s).image Prod.fst ⊆ mtlClosure φ := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨s, hs, rfl⟩
    simp only [Finset.mem_filter, A] at hs
    exact ((mem_liftConfig_iff γ s).1 hs.1.1).1
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- Existence form of **Lemma 3.2 (`lem:mtltobddcon`, `main.tex:333-335`)**. -/
theorem exists_width_mtlToATA_of_isOneSided [DecidableEq α] (φ : MTLFormula α)
    (hos : φ.IsOneSided) : ∃ k, (mtlToATA φ).HasWidth k :=
  ⟨widthBound φ, mtlToATA_hasWidth_of_isOneSided φ hos⟩

/-! ### Concrete Non-Degenerate Witness: `(F a) U_{[1,2]} c` (Fig. 3, `main.tex:309-330`) -/

/-- Three-letter alphabet `{a, b, c}` for the Fig. 3 example `(F a) U_{[1,2]} c`. -/
inductive Fig3Alpha : Type
  /-- Letter `a`. -/
  | a
  /-- Letter `b`. -/
  | b
  /-- Letter `c`. -/
  | c
  deriving DecidableEq

/-- The Fig. 3 formula `φ := (F a) U_{[1,2]} c`, where `F a = (a ∨ ¬a) U_{[0,∞)} a`. -/
def fig3Formula : MTLFormula Fig3Alpha :=
  .untilOp (Interval.closed 1 2)
    (.untilOp Interval.univ (.or (.atom .a) (.negAtom .a)) (.atom .a))
    (.atom .c)

/-- `fig3Formula` is a non-degenerate one-sided MTL formula whose 1-ATA has width `1`
(`main.tex:316, 329`). -/
theorem fig3Formula_isOneSided_and_width_one :
    fig3Formula.IsOneSided ∧ (mtlToATA fig3Formula).HasWidth 1 := by
  have hos : fig3Formula.IsOneSided := by
    simp [fig3Formula]
  refine ⟨hos, ?_⟩
  have hw := mtlToATA_hasWidth_of_isOneSided fig3Formula hos
  simpa [fig3Formula, widthBound] using hw

/-- The Fig. 3 timed word `(0, b)(0.3, b)(0.2, b)(0.6, c)(1, a)` (including the initial step out of
`φ_init` omitted in Fig. 3 for clarity, followed by the exact Fig. 3 run suffix) belongs to
`L(𝒜'_φ)`. -/
theorem fig3Formula_accepts_witness :
    [((0 : NNReal), Fig3Alpha.b), ((3 / 10 : NNReal), Fig3Alpha.b),
      ((2 / 10 : NNReal), Fig3Alpha.b), ((6 / 10 : NNReal), Fig3Alpha.c),
      ((1 : NNReal), Fig3Alpha.a)] ∈ (mtlToATA fig3Formula).Lang := by
  rw [mtlToATA_lang_eq, MTLFormula.mem_lang_iff]
  unfold fig3Formula
  rw [MTLFormula.sat_untilOp_iff]
  refine ⟨3, Nat.zero_le 3, by simp, ?_, ?_, ?_⟩
  · rw [MTLFormula.elapsedDelay_eq_sum]
    simp only [List.drop_succ_cons, List.drop_zero, Nat.sub_zero,
      List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Interval.mem_closed_iff]
    constructor <;> norm_num
  · rw [MTLFormula.sat_atom_iff]
    exact ⟨by simp, rfl⟩
  · intro j _ hj
    rw [MTLFormula.sat_untilOp_iff]
    refine ⟨4, by omega, by simp, ?_, (MTLFormula.sat_atom_iff _ _ _).2 ⟨by simp, rfl⟩, ?_⟩
    · simp only [Interval.mem_univ_iff]
      exact NNReal.coe_nonneg _
    · intro l _ hl
      rw [MTLFormula.sat_or_iff, MTLFormula.sat_atom_iff, MTLFormula.sat_negAtom_iff]
      by_cases hla : ([((0 : NNReal), Fig3Alpha.b), ((3 / 10 : NNReal), Fig3Alpha.b),
          ((2 / 10 : NNReal), Fig3Alpha.b), ((6 / 10 : NNReal), Fig3Alpha.c),
          ((1 : NNReal), Fig3Alpha.a)][l]'(by simp; omega)).2 = Fig3Alpha.a
      · exact Or.inl ⟨by simp; omega, hla⟩
      · exact Or.inr ⟨by simp; omega, hla⟩

end

end Papers.arxiv_2501_17576
