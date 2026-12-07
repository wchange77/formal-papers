module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Dijkstra, Benedikt Ahrens,
   "Verification of a DPLL Transition System in Rocq", arXiv:2607.14999,
   https://arxiv.org/abs/2607.14999. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Termination
public import Papers.arxiv_2607_14999.Syntax

/-!
# DPLL Transition Systems, Derivations, and Final States

This module formalizes Section 3 (`sec:transition_systems`), Section 3.1 (classical and base DPLL
transition systems), Theorem `final_model` (`main.tex:636-641`), Lemma `fail_predecessor`
(`main.tex:772-776`), and Lemma `final__final_b` (`main.tex:959-963`) of
"Verification of a DPLL Transition System in Rocq" (`arXiv:2607.14999`).

## Main definitions

* `Papers.arxiv_2607_14999.State`, `initState`: solver states (`fail` or `m ∥ f`).
* `Papers.arxiv_2607_14999.TransRule`, `TransSystem`: abstract transition rules and systems.
* `Papers.arxiv_2607_14999.Trans`, `TransB`: classical DPLL (`C`) and base DPLL (`B`).
* `Papers.arxiv_2607_14999.Derivation`, `DerivationStrict`, `Final`, `FinalB`: closures and
  finality reusing `Relation.ReflTransGen`, `Relation.TransGen`, and `Relation.Normal`.

## Main results

* `Papers.arxiv_2607_14999.final_model`: every final non-fail state `m ∥ f` yields a model of `f`
  (generalizing `theorem:final_model` by not requiring `WellFormed m f`).
* `Papers.arxiv_2607_14999.fail_predecessor`: every derivation to `fail` factors through a
  non-fail predecessor (`lemma:fail_predecessor`).
* `Papers.arxiv_2607_14999.final_iff_finalB`: finality in `C` coincides with finality in `B`
  (`lemma:final__final_b`).
* `Papers.arxiv_2607_14999.example_dpll_sat`, `example_dpll_unsat`: verified concrete DPLL
  derivations from `main.tex:592-627`.
-/

public section

namespace Papers.arxiv_2607_14999

open Cslib.Logic.PL
open Cslib.Algorithms.Lean.CDCL

/-! ### States and abstract transition systems -/

/-- A solver state is either the distinguished `fail` state or a pair `m ∥ f`
(`main.tex:495-498`). -/
inductive State : Type
  /-- The distinguished failure state. -/
  | fail
  /-- A partial assignment `m` together with a CNF formula `f`. -/
  | state (m : PA) (f : CNF)
  deriving DecidableEq

/-- The initial state `∅ ∥ f` for a CNF formula `f`. -/
@[expose] def initState (f : CNF) : State := .state [] f

/-- A transition rule is a binary relation on states (`main.tex:500-503`). -/
abbrev TransRule : Type := State → State → Prop

/-- A transition system on a set of rules `T` relates two states if some rule in `T` applies
(`main.tex:506-509`). -/
def TransSystem (T : Set TransRule) (s s' : State) : Prop :=
  ∃ r ∈ T, r s s'

/-! ### Classical DPLL (`C`) and base DPLL (`B`) transition systems -/

/-- Literal `l` occurs in some clause of `f`. -/
def OccursInFormula (l : Lit) (f : CNF) : Prop := ∃ c ∈ f, l ∈ c

theorem occursInFormula_iff (l : Lit) (f : CNF) :
    OccursInFormula l f ↔ ∃ c ∈ f, l ∈ c := Iff.rfl

/-- Atom of `l` occurs in `f` (equivalently `l` or `¬l` occurs in a clause of `f`). -/
theorem atom_mem_vars_iff_occurs (l : Lit) (f : CNF) :
    l.1 ∈ f.vars ↔ OccursInFormula l f ∨ OccursInFormula (neg l) f := by
  rw [CNF.mem_vars]
  constructor
  · rintro ⟨c, hc, b, hmem⟩
    obtain ⟨v, b₀⟩ := l
    cases b <;> cases b₀
    · exact Or.inl ⟨c, hc, hmem⟩
    · exact Or.inr ⟨c, hc, hmem⟩
    · exact Or.inr ⟨c, hc, hmem⟩
    · exact Or.inl ⟨c, hc, hmem⟩
  · rintro (⟨c, hc, hmem⟩ | ⟨c, hc, hmem⟩)
    · exact ⟨c, hc, l.2, hmem⟩
    · exact ⟨c, hc, (neg l).2, hmem⟩

/-- The classical DPLL transition system `C = {UnitPropagate, Decide, Fail, Backtrack, Pure}`
(`main.tex:534-582`). -/
inductive Trans : State → State → Prop
  /-- `UnitPropagate`: assign `l` (propagated) when a clause of `f` has `l` undefined and all
  other literals false under `m`. -/
  | unitPropagate {m : PA} {f : CNF} {c : Clause} {l : Lit}
      (hc : c ∈ f) (hl : l ∈ c)
      (hfalse : ∀ l' ∈ c, l' ≠ l → lEval m l' = .F)
      (hundef : lEval m l = .U) :
      Trans (.state m f) (.state (addProp m l) f)
  /-- `Decide`: assign an undefined literal whose atom occurs in `f` as a decision literal. -/
  | decide {m : PA} {f : CNF} {l : Lit}
      (hocc : l.1 ∈ f.vars) (hundef : lEval m l = .U) :
      Trans (.state m f) (.state (addDec m l) f)
  /-- `Fail`: transition to `fail` when a clause of `f` is false in `m` and `m` has no
  decision literals. -/
  | fail {m : PA} {f : CNF} {c : Clause}
      (hc : c ∈ f) (hfalse : cEval m c = .F) (hnodec : NoDecisions m) :
      Trans (.state m f) .fail
  /-- `Backtrack`: undo assignments after the last decision `lᵈ` and flip it to propagated `¬l`
  when a clause of `f` is false in `m lᵈ n`. -/
  | backtrack {m n : PA} {f : CNF} {c : Clause} {l : Lit}
      (hc : c ∈ f) (hfalse : cEval (extendPA (addDec m l) n) c = .F)
      (hnodec : NoDecisions n) :
      Trans (.state (extendPA (addDec m l) n) f) (.state (addProp m (neg l)) f)
  /-- `Pure`: assign a pure literal `l` (occurring in `f`, while `¬l` does not) as propagated. -/
  | pure {m : PA} {f : CNF} {l : Lit}
      (hocc : OccursInFormula l f)
      (hpure : ¬ OccursInFormula (neg l) f)
      (hundef : lEval m l = .U) :
      Trans (.state m f) (.state (addProp m l) f)

/-- The base DPLL transition system `B = {Decide, Fail, Backtrack}` (`main.tex:583-586`). -/
inductive TransB : State → State → Prop
  /-- `Decide` rule in `B`. -/
  | decide {m : PA} {f : CNF} {l : Lit}
      (hocc : l.1 ∈ f.vars) (hundef : lEval m l = .U) :
      TransB (.state m f) (.state (addDec m l) f)
  /-- `Fail` rule in `B`. -/
  | fail {m : PA} {f : CNF} {c : Clause}
      (hc : c ∈ f) (hfalse : cEval m c = .F) (hnodec : NoDecisions m) :
      TransB (.state m f) .fail
  /-- `Backtrack` rule in `B`. -/
  | backtrack {m n : PA} {f : CNF} {c : Clause} {l : Lit}
      (hc : c ∈ f) (hfalse : cEval (extendPA (addDec m l) n) c = .F)
      (hnodec : NoDecisions n) :
      TransB (.state (extendPA (addDec m l) n) f) (.state (addProp m (neg l)) f)

/-- Derivations in classical DPLL (`⟹*`, `main.tex:511-514`), reusing `Relation.ReflTransGen`. -/
abbrev Derivation : State → State → Prop := Relation.ReflTransGen Trans

/-- Strict derivations in classical DPLL (`⟹+`, `main.tex:515-518`), reusing
`Relation.TransGen`. -/
abbrev DerivationStrict : State → State → Prop := Relation.TransGen Trans

/-- A state is final in classical DPLL `C` iff no `Trans` step applies (`main.tex:520-522`),
reusing `Relation.Normal`. -/
abbrev Final : State → Prop := Relation.Normal Trans

/-- A state is final in base DPLL `B` iff no `TransB` step applies (`main.tex:520-522`),
reusing `Relation.Normal`. -/
abbrev FinalB : State → Prop := Relation.Normal TransB

/-- Individual `UnitPropagate` transition rule (`main.tex:535-541`). -/
def unitPropagateRule : TransRule := fun s s' ↦
  ∃ (m : PA) (f : CNF) (c : Clause) (l : Lit),
    s = .state m f ∧ s' = .state (addProp m l) f ∧
    c ∈ f ∧ l ∈ c ∧ (∀ l' ∈ c, l' ≠ l → lEval m l' = .F) ∧ lEval m l = .U

/-- Individual `Decide` transition rule (`main.tex:543-549`). -/
def decideRule : TransRule := fun s s' ↦
  ∃ (m : PA) (f : CNF) (l : Lit),
    s = .state m f ∧ s' = .state (addDec m l) f ∧ l.1 ∈ f.vars ∧ lEval m l = .U

/-- Individual `Fail` transition rule (`main.tex:551-557`). -/
def failRule : TransRule := fun s s' ↦
  ∃ (m : PA) (f : CNF) (c : Clause),
    s = .state m f ∧ s' = .fail ∧ c ∈ f ∧ cEval m c = .F ∧ NoDecisions m

/-- Individual `Backtrack` transition rule (`main.tex:559-565`). -/
def backtrackRule : TransRule := fun s s' ↦
  ∃ (m n : PA) (f : CNF) (c : Clause) (l : Lit),
    s = .state (extendPA (addDec m l) n) f ∧ s' = .state (addProp m (neg l)) f ∧
    c ∈ f ∧ cEval (extendPA (addDec m l) n) c = .F ∧ NoDecisions n

/-- Individual `Pure` transition rule (`main.tex:567-574`). -/
def pureRule : TransRule := fun s s' ↦
  ∃ (m : PA) (f : CNF) (l : Lit),
    s = .state m f ∧ s' = .state (addProp m l) f ∧
    OccursInFormula l f ∧ ¬ OccursInFormula (neg l) f ∧ lEval m l = .U

/-- Classical DPLL `Trans` coincides with `TransSystem` on
`C = {UnitPropagate, Decide, Fail, Backtrack, Pure}` (`main.tex:579-582`). -/
theorem trans_iff_transSystem (s s' : State) :
    Trans s s' ↔
      TransSystem {unitPropagateRule, decideRule, failRule, backtrackRule, pureRule} s s' := by
  constructor
  · intro h
    cases h with
    | unitPropagate hc hl hfalse hundef =>
      exact ⟨unitPropagateRule, by simp, _, _, _, _, rfl, rfl, hc, hl, hfalse, hundef⟩
    | decide hocc hundef =>
      exact ⟨decideRule, by simp, _, _, _, rfl, rfl, hocc, hundef⟩
    | fail hc hfalse hnodec =>
      exact ⟨failRule, by simp, _, _, _, rfl, rfl, hc, hfalse, hnodec⟩
    | backtrack hc hfalse hnodec =>
      exact ⟨backtrackRule, by simp, _, _, _, _, _, rfl, rfl, hc, hfalse, hnodec⟩
    | pure hocc hpure hundef =>
      exact ⟨pureRule, by simp, _, _, _, rfl, rfl, hocc, hpure, hundef⟩
  · rintro ⟨r, hr, hstep⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_, _, _, _, rfl, rfl, hc, hl, hfalse, hundef⟩ := hstep
      exact Trans.unitPropagate hc hl hfalse hundef
    · obtain ⟨_, _, _, rfl, rfl, hocc, hundef⟩ := hstep
      exact Trans.decide hocc hundef
    · obtain ⟨_, _, _, rfl, rfl, hc, hfalse, hnodec⟩ := hstep
      exact Trans.fail hc hfalse hnodec
    · obtain ⟨_, _, _, _, _, rfl, rfl, hc, hfalse, hnodec⟩ := hstep
      exact Trans.backtrack hc hfalse hnodec
    · obtain ⟨_, _, _, rfl, rfl, hocc, hpure, hundef⟩ := hstep
      exact Trans.pure hocc hpure hundef

/-- Base DPLL `TransB` coincides with `TransSystem` on
`B = {Decide, Fail, Backtrack}` (`main.tex:583-586`). -/
theorem transB_iff_transSystem (s s' : State) :
    TransB s s' ↔ TransSystem {decideRule, failRule, backtrackRule} s s' := by
  constructor
  · intro h
    cases h with
    | decide hocc hundef =>
      exact ⟨decideRule, by simp, _, _, _, rfl, rfl, hocc, hundef⟩
    | fail hc hfalse hnodec =>
      exact ⟨failRule, by simp, _, _, _, rfl, rfl, hc, hfalse, hnodec⟩
    | backtrack hc hfalse hnodec =>
      exact ⟨backtrackRule, by simp, _, _, _, _, _, rfl, rfl, hc, hfalse, hnodec⟩
  · rintro ⟨r, hr, hstep⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · obtain ⟨_, _, _, rfl, rfl, hocc, hundef⟩ := hstep
      exact TransB.decide hocc hundef
    · obtain ⟨_, _, _, rfl, rfl, hc, hfalse, hnodec⟩ := hstep
      exact TransB.fail hc hfalse hnodec
    · obtain ⟨_, _, _, _, _, rfl, rfl, hc, hfalse, hnodec⟩ := hstep
      exact TransB.backtrack hc hfalse hnodec

/-! ### Basic transition properties and invariants -/

/-- Every base DPLL transition is a classical DPLL transition (`B ⊆ C`). -/
theorem transB_le_trans {s s' : State} (h : TransB s s') : Trans s s' := by
  cases h with
  | decide hocc hundef => exact Trans.decide hocc hundef
  | fail hc hfalse hnodec => exact Trans.fail hc hfalse hnodec
  | backtrack hc hfalse hnodec => exact Trans.backtrack hc hfalse hnodec

/-- No transition leaves the `fail` state. -/
theorem trans_fail_false (s' : State) : ¬ Trans .fail s' := by
  intro h
  cases h

/-- The `fail` state is final in `C`. -/
theorem final_fail : Final .fail := by
  rintro ⟨s', h⟩
  exact trans_fail_false s' h

/-- The `fail` state is final in `B`. -/
theorem finalB_fail : FinalB .fail := by
  rintro ⟨s', h⟩
  exact trans_fail_false s' (transB_le_trans h)

/-- Any transition between non-fail states preserves the CNF formula. -/
theorem trans_preserves_cnf {m m' : PA} {f f' : CNF} (h : Trans (.state m f) (.state m' f')) :
    f' = f := by
  cases h <;> rfl

/-- Any derivation between non-fail states preserves the CNF formula. -/
theorem derivation_preserves_cnf {m m' : PA} {f f' : CNF}
    (h : Derivation (.state m f) (.state m' f')) : f' = f := by
  generalize hs₁ : State.state m f = s₁ at h
  generalize hs₂ : State.state m' f' = s₂ at h
  induction h generalizing m' f' with
  | refl =>
    rw [← hs₁] at hs₂
    cases hs₂
    rfl
  | @tail b _ hrest hstep ih =>
    subst hs₂
    cases b with
    | fail => exact (trans_fail_false _ hstep).elim
    | state m₁ f₁ =>
      have hf₁ : f₁ = f := ih rfl
      have hf' : f' = f₁ := trans_preserves_cnf hstep
      exact hf'.trans hf₁

/-- Every transition preserves well-formedness of non-fail states. -/
theorem trans_preserves_wellFormed {m m' : PA} {f f' : CNF}
    (hwf : WellFormed m f) (h : Trans (.state m f) (.state m' f')) : WellFormed m' f' := by
  rcases (wellFormed_iff m f).1 hwf with ⟨hnd, hbd⟩
  cases h with
  | unitPropagate hc hl _ hundef =>
    exact (wellFormed_iff _ _).2
      ⟨noDuplicates_cons_iff.2 ⟨(lEval_eq_U_iff m _).1 hundef, hnd⟩,
        bounded_cons_iff.2 ⟨CNF.mem_vars.2 ⟨_, hc, _, hl⟩, hbd⟩⟩
  | decide hocc hundef =>
    exact (wellFormed_iff _ _).2
      ⟨noDuplicates_cons_iff.2 ⟨(lEval_eq_U_iff m _).1 hundef, hnd⟩,
        bounded_cons_iff.2 ⟨hocc, hbd⟩⟩
  | pure hocc _ hundef =>
    obtain ⟨c, hc, hl⟩ := hocc
    exact (wellFormed_iff _ _).2
      ⟨noDuplicates_cons_iff.2 ⟨(lEval_eq_U_iff m _).1 hundef, hnd⟩,
        bounded_cons_iff.2 ⟨CNF.mem_vars.2 ⟨c, hc, _, hl⟩, hbd⟩⟩
  | @backtrack m₁ n _ c l _ _ _ =>
    have hnd_sub : NoDuplicates (addDec m₁ l) := noDuplicates_of_extendPA_left hnd
    have hnd' : NoDuplicates (addProp m₁ (neg l)) := by
      rw [addDec_eq_cons, noDuplicates_cons_iff] at hnd_sub
      exact noDuplicates_cons_iff.2 hnd_sub
    have hbd' : Bounded (addProp m₁ (neg l)) f := by
      rw [bounded_iff] at hbd ⊢
      intro e he
      rcases List.mem_cons.1 he with rfl | hm₁
      · exact hbd ⟨l, true⟩ (List.mem_append_right n List.mem_cons_self)
      · exact hbd e (List.mem_append_right n (List.mem_cons_of_mem _ hm₁))
    exact (wellFormed_iff _ _).2 ⟨hnd', hbd'⟩

/-- Every derivation preserves well-formedness of non-fail states. -/
theorem derivation_preserves_wellFormed {m m' : PA} {f f' : CNF}
    (hwf : WellFormed m f) (h : Derivation (.state m f) (.state m' f')) : WellFormed m' f' := by
  generalize hs₁ : State.state m f = s₁ at h
  generalize hs₂ : State.state m' f' = s₂ at h
  induction h generalizing m' f' with
  | refl =>
    rw [← hs₁] at hs₂
    cases hs₂
    exact hwf
  | @tail b _ hrest hstep ih =>
    subst hs₂
    cases b with
    | fail => exact (trans_fail_false _ hstep).elim
    | state m₁ f₁ =>
      exact trans_preserves_wellFormed (ih rfl) hstep

/-! ### Splitting a partial assignment at its last decision -/

/-- Every partial assignment either has no decision literals or splits at its most recent
decision literal `m₁ lᵈ n` with `n` decision-free. -/
theorem noDecisions_or_exists_last_decision (m : PA) :
    NoDecisions m ∨ ∃ m₁ n : PA, ∃ l : Lit, NoDecisions n ∧ m = extendPA (addDec m₁ l) n := by
  induction m with
  | nil => exact Or.inl noDecisions_nil
  | cons e rest ih =>
    cases hd : e.decision with
    | true =>
      obtain ⟨l, d⟩ := e
      simp only at hd
      subst hd
      exact Or.inr ⟨rest, [], l, noDecisions_nil, rfl⟩
    | false =>
      rcases ih with hnd | ⟨m₁, n, l, hnd, heq⟩
      · exact Or.inl (noDecisions_cons_iff.2 ⟨hd, hnd⟩)
      · refine Or.inr ⟨m₁, e :: n, l, noDecisions_cons_iff.2 ⟨hd, hnd⟩, ?_⟩
        rw [extendPA_cons_right, heq]

/-! ### Core lemmas and Theorem `final_model` -/

/-- **Lemma `fail_predecessor`** (`lemma:fail_predecessor`, `main.tex:772-776`): if there is a
derivation from `m ∥ f` to `fail`, then there exists `m'` with a derivation from `m ∥ f` to
`m' ∥ f` and a single transition from `m' ∥ f` to `fail`. -/
theorem fail_predecessor {m : PA} {f : CNF} (h : Derivation (.state m f) .fail) :
    ∃ m' : PA, Derivation (.state m f) (.state m' f) ∧ Trans (.state m' f) .fail := by
  generalize hs₁ : State.state m f = s₁ at h
  generalize hs₂ : State.fail = s₂ at h
  cases h with
  | refl => cases hs₁.trans hs₂.symm
  | @tail b _ hrest hstep =>
    subst hs₁ hs₂
    cases b with
    | fail => exact (trans_fail_false .fail hstep).elim
    | state m' f' =>
      have hf' : f' = f := derivation_preserves_cnf hrest
      subst hf'
      exact ⟨m', hrest, hstep⟩

/-- **Lemma `final__final_b`** (`lemma:final__final_b`, `main.tex:959-963`): a state is final in
classical DPLL `C` if and only if it is final in base DPLL `B`. -/
theorem final_iff_finalB (s : State) : Final s ↔ FinalB s := by
  constructor
  · rintro hfin ⟨s', hs'⟩
    exact hfin ⟨s', transB_le_trans hs'⟩
  · rintro hfinB ⟨s', hs'⟩
    cases hs' with
    | unitPropagate hc hl _ hundef =>
      exact hfinB ⟨_, TransB.decide (CNF.mem_vars.2 ⟨_, hc, _, hl⟩) hundef⟩
    | decide hocc hundef =>
      exact hfinB ⟨_, TransB.decide hocc hundef⟩
    | fail hc hfalse hnodec =>
      exact hfinB ⟨_, TransB.fail hc hfalse hnodec⟩
    | backtrack hc hfalse hnodec =>
      exact hfinB ⟨_, TransB.backtrack hc hfalse hnodec⟩
    | pure hocc _ hundef =>
      obtain ⟨c, hc, hl⟩ := hocc
      exact hfinB ⟨_, TransB.decide (CNF.mem_vars.2 ⟨c, hc, _, hl⟩) hundef⟩

/-- **Theorem `final_model`** (`theorem:final_model`, `main.tex:636-641`): if `m ∥ f` is a final
state, then `m` is a model of `f`. (This generalizes the paper statement by not requiring
`WellFormed m f`.) -/
theorem final_model {m : PA} {f : CNF} (hfin : Final (.state m f)) : Model m f := by
  rw [model_iff_fEval_eq_T, fEval_eq_T_iff]
  intro c hc
  cases hv : cEval m c with
  | T => rfl
  | F =>
    rcases noDecisions_or_exists_last_decision m with hnd | ⟨m₁, n, l, hnd, rfl⟩
    · exact (hfin ⟨.fail, Trans.fail hc hv hnd⟩).elim
    · exact (hfin ⟨_, Trans.backtrack hc hv hnd⟩).elim
  | U =>
    obtain ⟨_, l, hl, hU⟩ := (cEval_eq_U_iff m c).1 hv
    exact (hfin ⟨_, Trans.decide (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩) hU⟩).elim

/-- Every literal occurring in any clause of `f` is defined in `m`. -/
def AllDef (m : PA) (f : CNF) : Prop :=
  ∀ c ∈ f, ∀ l ∈ c, lEval m l ≠ .U

theorem allDef_iff (m : PA) (f : CNF) : AllDef m f ↔ ∀ c ∈ f, ∀ l ∈ c, lEval m l ≠ .U := Iff.rfl

/-- A model `m` of `f` that defines every literal occurring in `f` yields a final state `m ∥ f`. -/
theorem final_of_model_of_allDef {m : PA} {f : CNF} (hmod : Model m f) (hdef : AllDef m f) :
    Final (.state m f) := by
  rw [final_iff_finalB]
  rintro ⟨s', hs'⟩
  generalize hs : State.state m f = s at hs'
  cases hs' with
  | @decide _ _ l hocc hundef =>
    cases hs
    obtain ⟨c, hc, b, hl⟩ := CNF.mem_vars.1 hocc
    have hne := (allDef_iff m f).1 hdef c hc (l.1, b) hl
    exact hne ((lEval_eq_U_of_var_eq (l₁ := l) (l₂ := (l.1, b)) rfl).1 hundef)
  | fail hc hfalse _ =>
    cases hs
    have hT : cEval m _ = .T := (fEval_eq_T_iff m f).1 ((model_iff_fEval_eq_T m f).1 hmod) _ hc
    rw [hfalse] at hT
    cases hT
  | backtrack hc hfalse _ =>
    cases hs
    have hT : cEval _ _ = .T := (fEval_eq_T_iff _ f).1 ((model_iff_fEval_eq_T _ f).1 hmod) _ hc
    rw [hfalse] at hT
    cases hT

/-! ### Examples from Section 3.1 (`main.tex:592-627`) -/

/-- Verification of the satisfiable DPLL derivation example (`main.tex:592-608`):
`f = (x₁ ∨ x₂) ∧ (x₁ ∨ x₃) ∧ (x₂ ∨ x₃) ∧ (¬x₂ ∨ ¬x₃)` admits the derivation
`∅ ∥ f ⟹[Pure] x₁ ∥ f ⟹[Decide] x₁ x₂ᵈ ∥ f ⟹[UnitPropagate] x₁ x₂ᵈ ¬x₃ ∥ f`
reaching a final state whose partial assignment is a model of `f`. -/
theorem example_dpll_sat :
    let f : CNF := [
      [posLit 1, posLit 2],
      [posLit 1, posLit 3],
      [posLit 2, posLit 3],
      [negLit 2, negLit 3]
    ]
    let m₁ : PA := addProp [] (posLit 1)
    let m₂ : PA := addDec m₁ (posLit 2)
    let m₃ : PA := addProp m₂ (negLit 3)
    Derivation (initState f) (.state m₃ f) ∧ Final (.state m₃ f) ∧ Model m₃ f := by
  intro f m₁ m₂ m₃
  have h1 : Trans (initState f) (.state m₁ f) := by
    refine Trans.pure ⟨[posLit 1, posLit 2], by simp [f], by simp⟩ ?_ rfl
    rintro ⟨c, hc, hmem⟩
    simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
       rcases hmem with hmem | hmem <;> cases hmem)
  have h2 : Trans (.state m₁ f) (.state m₂ f) :=
    Trans.decide (CNF.mem_vars.2
      ⟨[posLit 1, posLit 2], by simp [f], true, List.mem_cons_of_mem _ List.mem_cons_self⟩) rfl
  have h3 : Trans (.state m₂ f) (.state m₃ f) := by
    refine Trans.unitPropagate (c := [negLit 2, negLit 3]) (by simp [f]) (by simp) ?_ rfl
    intro l' hl' hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · rfl
    · exact (hne rfl).elim
  have hderiv : Derivation (initState f) (.state m₃ f) :=
    ((Relation.ReflTransGen.single h1).tail h2).tail h3
  have hmod : Model m₃ f := (model_iff_fEval_eq_T m₃ f).2 rfl
  have hdef : AllDef m₃ f := by
    rw [allDef_iff]
    intro c hc l hl
    simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
       rcases hl with rfl | rfl <;> decide)
  exact ⟨hderiv, final_of_model_of_allDef hmod hdef, hmod⟩

/-- Verification of Example `example:rules_2` (`main.tex:609-627`):
`f = x₁ ∧ (¬x₁ ∨ x₂) ∧ (¬x₁ ∨ ¬x₂)` admits the derivation
`∅ ∥ f ⟹[Decide] x₁ᵈ ∥ f ⟹[UnitPropagate] x₁ᵈ x₂ ∥ f ⟹[Backtrack] ¬x₁ ∥ f ⟹[Fail] fail`. -/
theorem example_dpll_unsat :
    let f : CNF := [
      [posLit 1],
      [negLit 1, posLit 2],
      [negLit 1, negLit 2]
    ]
    Derivation (initState f) .fail := by
  intro f
  let m₁ : PA := addDec [] (posLit 1)
  let m₂ : PA := addProp m₁ (posLit 2)
  let m₃ : PA := addProp [] (negLit 1)
  have h1 : Trans (initState f) (.state m₁ f) :=
    Trans.decide (CNF.mem_vars.2 ⟨[posLit 1], by simp [f], true, List.mem_cons_self⟩) rfl
  have h2 : Trans (.state m₁ f) (.state m₂ f) := by
    refine Trans.unitPropagate (c := [negLit 1, posLit 2]) (by simp [f]) (by simp) ?_ rfl
    intro l' hl' hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · rfl
    · exact (hne rfl).elim
  have h3 : Trans (.state m₂ f) (.state m₃ f) := by
    have hm₂ : m₂ = extendPA (addDec [] (posLit 1)) [⟨posLit 2, false⟩] := rfl
    rw [hm₂]
    exact Trans.backtrack (c := [negLit 1, negLit 2]) (by simp [f]) rfl
      (noDecisions_cons_iff.2 ⟨rfl, noDecisions_nil⟩)
  have h4 : Trans (.state m₃ f) .fail :=
    Trans.fail (c := [posLit 1]) (by simp [f]) rfl
      (noDecisions_cons_iff.2 ⟨rfl, noDecisions_nil⟩)
  exact (((Relation.ReflTransGen.single h1).tail h2).tail h3).tail h4

end Papers.arxiv_2607_14999
