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

public import Papers.arxiv_2607_14999.Entailment
public import Papers.arxiv_2607_14999.Normalization

/-!
# Abstract and Concrete Solve Procedures

This module formalizes Section 4 (`sec:solve_procedures`, `main.tex:938-1017`) of
"Verification of a DPLL Transition System in Rocq" (`arXiv:2607.14999`).

## Main definitions

* `Papers.arxiv_2607_14999.Strategy` (`main.tex:944-951`): abstract notion of strategy
  `next : State → Option State` taking strict DPLL derivations and terminating on base-final
  states.
* `Papers.arxiv_2607_14999.solveFrom`, `solve` (`main.tex:971-974`): terminating solver induced
  by any `Strategy` via well-founded recursion on `wf_trans.to_transGen`.
* `Papers.arxiv_2607_14999.findConflict`, `splitLastDecision`, `findUnitInClause`, `findUnit`,
  `findDecision`, `nextState` (`lst:next_state`, `main.tex:987-1005`): concrete deterministic
  DPLL strategy implementing `Fail`, `Backtrack`, `UnitPropagate`, and `Decide`.
* `Papers.arxiv_2607_14999.concreteStrategy`, `concreteSolve`: verified concrete strategy and
  induced solver.

## Main results

* `Papers.arxiv_2607_14999.solve_derivation`, `solve_final`, `solve_eq_fail_iff`,
  `solve_eq_state_model`, `solve_ne_fail_iff` (`main.tex:975`): soundness, completeness, and
  finality of the abstract solver for any `Strategy`.
* `Papers.arxiv_2607_14999.nextState_sound` (`main.tex:1008-1011`): every step of `nextState`
  is a valid classical DPLL transition.
* `Papers.arxiv_2607_14999.nextState_exists` (`main.tex:1012-1015`): whenever a base DPLL
  transition exists, `nextState` produces a successor state.
* `Papers.arxiv_2607_14999.concreteSolve_eq_fail_iff`, `concreteSolve_eq_state_model`,
  `concreteSolve_ne_fail_iff`: end-to-end correctness of the concrete solver.
-/

public section

namespace Papers.arxiv_2607_14999

open Cslib.Logic.PL
open Cslib.Algorithms.Lean.CDCL

/-! ### Abstract strategy and solver (`main.tex:942-976`) -/

/-- A **strategy** (`main.tex:944-951`) is a function `next : State → Option State` such that:
1. `next fail = none`;
2. `next s = none` implies `s` is final in base DPLL `B`;
3. `next s = some s'` implies a strict derivation `s ⟹+ s'` in classical DPLL `C`. -/
@[ext] structure Strategy where
  /-- Next-state transition function (`none` signals a final state). -/
  next : State → Option State
  /-- The failure state has no successor. -/
  next_fail : next .fail = none
  /-- Returning `none` guarantees finality in base DPLL `B`. -/
  next_none : ∀ s : State, next s = none → FinalB s
  /-- Returning `some s'` yields a strict derivation in classical DPLL `C`. -/
  next_some : ∀ s s' : State, next s = some s' → DerivationStrict s s'

/-- Iterate `strat` from a state `s` until `strat.next` returns `none`, terminating by
well-foundedness of `DerivationStrict` (`wf_trans.to_transGen`). -/
def solveFrom (strat : Strategy) (s : State) : State :=
  wf_trans.to_transGen.fix
    (fun s rec ↦
      match h : strat.next s with
      | none => s
      | some s' => rec s' (strat.next_some s s' h))
    s

/-- Unfolding equation for `solveFrom`. -/
theorem solveFrom_eq (strat : Strategy) (s : State) :
    solveFrom strat s =
      match strat.next s with
      | none => s
      | some s' => solveFrom strat s' := by
  rw [solveFrom, WellFounded.fix_eq]
  split
  · rename_i h
    simp [h]
  · rename_i s' h
    simp [h, solveFrom]

/-- Abstract solve procedure `solve(next) : CNF → State` (`main.tex:971-974`): repeatedly applies
`strat` starting from the initial state `∅ ∥ f` until `strat.next` returns `none`. -/
def solve (strat : Strategy) (f : CNF) : State :=
  solveFrom strat (initState f)

/-- `solveFrom` reaches its returned state via a valid classical DPLL derivation. -/
theorem solveFrom_derivation (strat : Strategy) (s : State) :
    Derivation s (solveFrom strat s) := by
  refine wf_trans.to_transGen.induction (C := fun s ↦ Derivation s (solveFrom strat s)) s ?_
  intro s ih
  rw [solveFrom_eq]
  cases h : strat.next s with
  | none => exact Relation.ReflTransGen.refl
  | some s' =>
    have hstep : DerivationStrict s s' := strat.next_some s s' h
    exact Relation.ReflTransGen.trans hstep.to_reflTransGen (ih s' hstep)

/-- `solveFrom` always returns a final state in classical DPLL `C`. -/
theorem solveFrom_final (strat : Strategy) (s : State) :
    Final (solveFrom strat s) := by
  refine wf_trans.to_transGen.induction (C := fun s ↦ Final (solveFrom strat s)) s ?_
  intro s ih
  rw [solveFrom_eq]
  cases h : strat.next s with
  | none => exact (final_iff_finalB s).2 (strat.next_none s h)
  | some s' => exact ih s' (strat.next_some s s' h)

/-- `solve strat f` is derivable from the initial state `∅ ∥ f`. -/
theorem solve_derivation (strat : Strategy) (f : CNF) :
    Derivation (initState f) (solve strat f) :=
  solveFrom_derivation strat (initState f)

/-- `solve strat f` is a final state in classical DPLL `C` (`main.tex:975`). -/
theorem solve_final (strat : Strategy) (f : CNF) :
    Final (solve strat f) :=
  solveFrom_final strat (initState f)

/-- If `solve strat f` returns a non-fail state `m ∥ f'`, then `f' = f` and `m` is a model of `f`
(`main.tex:975`). -/
theorem solve_eq_state_model (strat : Strategy) {f : CNF} {m : PA} {f' : CNF}
    (h : solve strat f = .state m f') : f' = f ∧ Model m f := by
  have hderiv : Derivation (initState f) (.state m f') := h ▸ solve_derivation strat f
  have hf' : f' = f := derivation_preserves_cnf hderiv
  subst hf'
  have hfin : Final (.state m f') := h ▸ solve_final strat f'
  exact ⟨rfl, final_model hfin⟩

/-- `solve strat f = fail` if and only if `f` is unsatisfiable (`main.tex:975`). -/
theorem solve_eq_fail_iff (strat : Strategy) (f : CNF) :
    solve strat f = .fail ↔ Unsat f := by
  constructor
  · intro hfail
    exact (final_unsat_refl f).1 (hfail ▸ solve_derivation strat f)
  · intro hunsat
    cases hs : solve strat f with
    | fail => rfl
    | state m f' =>
      obtain ⟨_, hmod⟩ := solve_eq_state_model strat hs
      exact ((unsat_iff f).1 hunsat ((sat_iff f).2 ⟨m, hmod⟩)).elim

/-- `solve strat f ≠ fail` if and only if `f` is satisfiable. -/
theorem solve_ne_fail_iff (strat : Strategy) (f : CNF) :
    solve strat f ≠ .fail ↔ Sat f := by
  rw [ne_eq, solve_eq_fail_iff, unsat_iff, not_not]

/-! ### Concrete strategy `nextState` (`lst:next_state`, `main.tex:977-1015`) -/

/-- Find a clause of `f` falsified by `m`, if one exists (`find_conflict`). -/
@[expose] def findConflict (m : PA) (f : CNF) : Option Clause :=
  f.find? fun c ↦ cEval m c == .F

/-- Split `m` at its most recent decision literal (`split_last_decision`), returning `some (m', l)`
when `m = m' lᵈ n` with `n` decision-free, and `none` when `m` contains no decisions. -/
@[expose] def splitLastDecision : PA → Option (PA × Lit)
  | [] => none
  | e :: rest =>
    if e.decision then some (rest, e.lit)
    else splitLastDecision rest

/-- Find a unit literal in clause `c` under `m`: a literal `l ∈ c` with `lEval m l = U` such that
every other literal `l' ∈ c` (`l' ≠ l`) has `lEval m l' = F`. -/
@[expose] def findUnitInClause (m : PA) (c : Clause) : Option Lit :=
  c.find? fun l ↦
    (lEval m l == .U) && c.all fun l' ↦ (l' == l) || (lEval m l' == .F)

/-- Find a unit clause and its unit literal in `f` under `m`, if one exists (`find_unit`). -/
@[expose] def findUnit (m : PA) (f : CNF) : Option (Clause × Lit) :=
  f.findSome? fun c ↦ (findUnitInClause m c).map (c, ·)

/-- Find an undefined literal occurring in `f` under `m`, if one exists (`find_decision`). -/
@[expose] def findDecision (m : PA) (f : CNF) : Option Lit :=
  f.findSome? fun c ↦ c.find? fun l ↦ lEval m l == .U

/-- Concrete deterministic strategy `next_state` (`lst:next_state`, `main.tex:987-1005`):
checks for a conflict (`Fail` / `Backtrack`), then a unit clause (`UnitPropagate`), and finally
an undefined literal (`Decide`). -/
@[expose] def nextState : State → Option State
  | .fail => none
  | .state m f =>
    match findConflict m f with
    | some _ =>
      match splitLastDecision m with
      | none => some .fail
      | some (m', l) => some (.state (addProp m' (neg l)) f)
    | none =>
      match findUnit m f with
      | some (_, l) => some (.state (addProp m l) f)
      | none =>
        match findDecision m f with
        | some l => some (.state (addDec m l) f)
        | none => none

/-! ### Helper specifications for `nextState` -/

private theorem findConflict_eq_some_spec {m : PA} {f : CNF} {c : Clause}
    (h : findConflict m f = some c) : c ∈ f ∧ cEval m c = .F := by
  have hpred := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.1 hpred⟩

private theorem findConflict_eq_none_spec {m : PA} {f : CNF}
    (h : findConflict m f = none) : ∀ c ∈ f, cEval m c ≠ .F := by
  intro c hc hF
  exact List.find?_eq_none.1 h c hc (beq_iff_eq.2 hF)

private theorem splitLastDecision_eq_none_spec {m : PA} (h : splitLastDecision m = none) :
    NoDecisions m := by
  induction m with
  | nil => exact noDecisions_nil
  | cons e rest ih =>
    simp only [splitLastDecision] at h
    cases hd : e.decision
    · simp only [hd, Bool.false_eq_true, ite_false] at h
      exact noDecisions_cons_iff.2 ⟨hd, ih h⟩
    · simp only [hd, ite_true] at h
      cases h

private theorem splitLastDecision_eq_some_spec {m m' : PA} {l : Lit}
    (h : splitLastDecision m = some (m', l)) :
    ∃ n : PA, NoDecisions n ∧ m = extendPA (addDec m' l) n := by
  induction m with
  | nil => cases h
  | cons e rest ih =>
    simp only [splitLastDecision] at h
    cases hd : e.decision
    · simp only [hd, Bool.false_eq_true, ite_false] at h
      obtain ⟨n, hnd, rfl⟩ := ih h
      exact ⟨e :: n, noDecisions_cons_iff.2 ⟨hd, hnd⟩, rfl⟩
    · simp only [hd, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨l₀, d₀⟩ := e
      simp only at hd
      subst hd
      exact ⟨[], noDecisions_nil, rfl⟩

private theorem findUnit_eq_some_spec {m : PA} {f : CNF} {c : Clause} {l : Lit}
    (h : findUnit m f = some (c, l)) :
    c ∈ f ∧ l ∈ c ∧ lEval m l = .U ∧ ∀ l' ∈ c, l' ≠ l → lEval m l' = .F := by
  obtain ⟨c₀, hc₀, hmap⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨l₀, hl₀, hpair⟩ := Option.map_eq_some_iff.1 hmap
  cases hpair
  have hmem : l ∈ c := List.mem_of_find?_eq_some hl₀
  have hpred := List.find?_some hl₀
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hpred
  refine ⟨hc₀, hmem, hpred.1, fun l' hl' hne ↦ ?_⟩
  rcases hpred.2 l' hl' with heq | hF
  · exact (hne heq).elim
  · exact hF

private theorem findDecision_eq_some_spec {m : PA} {f : CNF} {l : Lit}
    (h : findDecision m f = some l) : l.1 ∈ f.vars ∧ lEval m l = .U := by
  obtain ⟨c, hc, hfind⟩ := List.exists_of_findSome?_eq_some h
  have hmem : l ∈ c := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  exact ⟨CNF.mem_vars.2 ⟨c, hc, l.2, hmem⟩, beq_iff_eq.1 hpred⟩

private theorem findDecision_eq_none_spec {m : PA} {f : CNF}
    (h : findDecision m f = none) : ∀ c ∈ f, ∀ l ∈ c, lEval m l ≠ .U := by
  intro c hc l hl hU
  have hnone : c.find? (fun k ↦ lEval m k == .U) = none :=
    List.findSome?_eq_none_iff.1 h c hc
  exact List.find?_eq_none.1 hnone l hl (beq_iff_eq.2 hU)

/-! ### Lemmas `next_state_sound` and `next_state_exists` (`main.tex:1008-1015`) -/

/-- **Lemma `next_state_sound`** (`main.tex:1008-1011`): if `nextState s = some s'`, then there
is a single classical DPLL transition from `s` to `s'`. -/
theorem nextState_sound {s s' : State} (h : nextState s = some s') : Trans s s' := by
  cases s with
  | fail => cases h
  | state m f =>
    simp only [nextState] at h
    cases hc : findConflict m f with
    | some c =>
      rw [hc] at h
      obtain ⟨hcmem, hcf⟩ := findConflict_eq_some_spec hc
      cases hsp : splitLastDecision m with
      | none =>
        rw [hsp] at h
        cases h
        exact Trans.fail hcmem hcf (splitLastDecision_eq_none_spec hsp)
      | some p =>
        obtain ⟨m', l⟩ := p
        rw [hsp] at h
        cases h
        obtain ⟨n, hnd, rfl⟩ := splitLastDecision_eq_some_spec hsp
        exact Trans.backtrack hcmem hcf hnd
    | none =>
      rw [hc] at h
      cases hu : findUnit m f with
      | some p =>
        obtain ⟨c, l⟩ := p
        rw [hu] at h
        cases h
        obtain ⟨hcmem, hlmem, hU, hfalse⟩ := findUnit_eq_some_spec hu
        exact Trans.unitPropagate hcmem hlmem hfalse hU
      | none =>
        rw [hu] at h
        cases hd : findDecision m f with
        | some l =>
          rw [hd] at h
          cases h
          obtain ⟨hocc, hU⟩ := findDecision_eq_some_spec hd
          exact Trans.decide hocc hU
        | none =>
          rw [hd] at h
          cases h

/-- **Lemma `next_state_exists`** (`main.tex:1012-1015`): if there is a transition from `s` to `s'`
in the base DPLL system `B`, then there exists a state `s''` with `nextState s = some s''`. -/
theorem nextState_exists {s s' : State} (h : TransB s s') :
    ∃ s'' : State, nextState s = some s'' := by
  cases h with
  | @decide m f l hocc hundef =>
    simp only [nextState]
    cases hc : findConflict m f with
    | some _ =>
      cases splitLastDecision m with
      | none => exact ⟨.fail, rfl⟩
      | some p => exact ⟨.state (addProp p.1 (neg p.2)) f, rfl⟩
    | none =>
      cases hu : findUnit m f with
      | some p => exact ⟨.state (addProp m p.2) f, rfl⟩
      | none =>
        cases hd : findDecision m f with
        | some l' => exact ⟨.state (addDec m l') f, rfl⟩
        | none =>
          obtain ⟨c, hc_mem, b, hl_mem⟩ := CNF.mem_vars.1 hocc
          have hne := findDecision_eq_none_spec hd c hc_mem (l.1, b) hl_mem
          exact (hne ((lEval_eq_U_of_var_eq (l₁ := l) (l₂ := (l.1, b)) rfl).1 hundef)).elim
  | @fail m f c hc hfalse _ =>
    simp only [nextState]
    cases hfc : findConflict m f with
    | some _ =>
      cases splitLastDecision m with
      | none => exact ⟨.fail, rfl⟩
      | some p => exact ⟨.state (addProp p.1 (neg p.2)) f, rfl⟩
    | none =>
      exact (findConflict_eq_none_spec hfc c hc hfalse).elim
  | @backtrack m₁ n f c l hc hfalse _ =>
    simp only [nextState]
    cases hfc : findConflict (extendPA (addDec m₁ l) n) f with
    | some _ =>
      cases splitLastDecision (extendPA (addDec m₁ l) n) with
      | none => exact ⟨.fail, rfl⟩
      | some p => exact ⟨.state (addProp p.1 (neg p.2)) f, rfl⟩
    | none =>
      exact (findConflict_eq_none_spec hfc c hc hfalse).elim

/-- The concrete strategy obtained by packaging `nextState` with its soundness and completeness
proofs (`main.tex:1007-1015`). -/
def concreteStrategy : Strategy where
  next := nextState
  next_fail := rfl
  next_none := fun s hnone ⟨s', hs'⟩ ↦ by
    obtain ⟨s'', hs''⟩ := nextState_exists hs'
    rw [hnone] at hs''
    cases hs''
  next_some := fun _ _ hsome ↦ Relation.TransGen.single (nextState_sound hsome)

/-- Concrete verified DPLL solver induced by `concreteStrategy`. -/
def concreteSolve (f : CNF) : State :=
  solve concreteStrategy f

/-- `concreteSolve f = fail` iff `f` is unsatisfiable. -/
theorem concreteSolve_eq_fail_iff (f : CNF) : concreteSolve f = .fail ↔ Unsat f :=
  solve_eq_fail_iff concreteStrategy f

/-- If `concreteSolve f = m ∥ f'`, then `f' = f` and `m` is a model of `f`. -/
theorem concreteSolve_eq_state_model {f : CNF} {m : PA} {f' : CNF}
    (h : concreteSolve f = .state m f') : f' = f ∧ Model m f :=
  solve_eq_state_model concreteStrategy h

/-- `concreteSolve f ≠ fail` iff `f` is satisfiable (equivalently
`Cslib.Logic.PL.CNF.Satisfiable`). -/
theorem concreteSolve_ne_fail_iff (f : CNF) : concreteSolve f ≠ .fail ↔ f.Satisfiable :=
  (solve_ne_fail_iff concreteStrategy f).trans (sat_iff_cslib_satisfiable f)

/-! ### Non-vacuity and concrete ground witnesses -/

/-- Joint non-vacuity witness for `concreteSolve` on a non-trivial satisfiable 3-variable CNF
(`(x₁ ∨ x₂) ∧ (x₁ ∨ x₃) ∧ (x₂ ∨ x₃) ∧ (¬x₂ ∨ ¬x₃)` from `main.tex:594`):
`concreteSolve` returns a non-fail final state carrying a concrete model. -/
theorem concreteSolve_witness_sat :
    let f : CNF := [
      [posLit 1, posLit 2],
      [posLit 1, posLit 3],
      [posLit 2, posLit 3],
      [negLit 2, negLit 3]
    ]
    ∃ m : PA, concreteSolve f = .state m f ∧ Model m f ∧ WellFormed m f := by
  intro f
  have hne : concreteSolve f ≠ .fail := by
    rw [concreteSolve_ne_fail_iff]
    refine ⟨fun v ↦ v == 1 || v == 2, ?_⟩
    rfl
  cases hs : concreteSolve f with
  | fail => exact (hne hs).elim
  | state m f' =>
    obtain ⟨rfl, hmod⟩ := concreteSolve_eq_state_model hs
    have hderiv : Derivation (initState f) (.state m f) :=
      hs ▸ solve_derivation concreteStrategy f
    exact ⟨m, rfl, hmod, derivation_preserves_wellFormed (wellFormed_nil f) hderiv⟩

/-- Joint non-vacuity witness for `concreteSolve` on the non-trivial unsatisfiable CNF
`x₁ ∧ (¬x₁ ∨ x₂) ∧ (¬x₁ ∨ ¬x₂)` (`example:rules_2`, `main.tex:612`):
`concreteSolve` returns `fail` and establishes `Unsat f`. -/
theorem concreteSolve_witness_unsat :
    let f : CNF := [[posLit 1], [negLit 1, posLit 2], [negLit 1, negLit 2]]
    concreteSolve f = .fail ∧ Unsat f := by
  intro f
  have hunsat : Unsat f := (final_unsat_refl f).1 example_dpll_unsat
  exact ⟨(concreteSolve_eq_fail_iff f).2 hunsat, hunsat⟩

end Papers.arxiv_2607_14999
