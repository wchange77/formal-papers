module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Belardinelli, Angelo Ferrando,
   Vadim Malvone, "3vLTL: A Tool to Generate Automata for Three-valued LTL", arXiv:2311.09787,
   https://arxiv.org/abs/2311.09787, DOI: https://doi.org/10.4204/EPTCS.395.13. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2311_09787.GNBA
import Cslib.Foundations.Data.OmegaSequence.InfOcc
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Correctness and Exponential Size of the 3vLTL Automaton Construction

This module proves Theorem 1 (`main`, `main.tex:713-730`) of Belardinelli, Ferrando, and Malvone,
*3vLTL: A Tool to Generate Automata for Three-valued LTL* (`arXiv:2311.09787`, `main.tex`):
for every LTL formula `ψ` and truth value `v ∈ {tt, ff, uu}`, the GNBA `A_{ψ, v}` recognizes
exactly `Paths(ψ, v)` and has size exponential in the size of `ψ`.

## Main definitions

- `canonicalState`, `canonicalRun`: the canonical run `B*_i = {φ ∈ cl(ψ) | p_{≥ i} ⊨³ φ = tt}`
  associated with a consistent literal trace.

## Main results

- `gnba_language_eq_paths`: `ωAcceptor.language (gnba ψ v) = Paths ψ v` for every formula `ψ`
  and truth value `v` (Theorem 1, language equality).
- `literalGNBA_language_eq_paths_of_atoms_univ`: the literal Definition 6 automaton satisfies
  `ωAcceptor.language (literalGNBA ψ v) = Paths ψ v` whenever every atom of `AP` occurs in `ψ`.
- `gnba_accepts_transitionModel_path_iff`: Transition Model path satisfaction agrees with
  membership of the induced literal trace in `ωAcceptor.language (gnba ψ v)`.
- `card_elementarySet_le_three_pow_subformulas`, `card_elementarySet_le_three_pow_size`,
  `card_elementarySet_le_three_pow_ops`, `ncard_acceptSetsOf_le`: sharp exponential upper bounds
  on the state space (`≤ 3 ^ |sub(ψ)| ≤ 3 ^ |ψ|`) and linear upper bound on the acceptance family.
- `card_elementarySet_iterNext`: exact exponential state count `3 ^ (n + 1)` on `X^n q`.
- `theorem_main`: combined Theorem 1 statement (`main`, `main.tex:713-730`).
-/

public section

namespace Papers.arxiv_2311_09787

open Cslib Cslib.Automata Cslib.Logic Filter

universe u v

section Correctness

variable {AP : Type u} [DecidableEq AP]

/-! ### Part 1: Canonical Run and Completeness (`Paths(ψ, v) ⊆ L(A_{ψ, v})`) -/

/-- The finite set `{φ ∈ cl(ψ) | evalTrace u φ = tt}` induced by a valuation trace `u`. -/
private noncomputable def canonicalFinset (ψ : Formula AP)
    (u : ωSequence (AP → Kleene.Value)) : Finset (Formula AP) := by
  classical
  exact ψ.closure.filter (fun φ => evalTrace u φ = .true)

private theorem mem_canonicalFinset_iff {ψ : Formula AP}
    {u : ωSequence (AP → Kleene.Value)} {φ : Formula AP} :
    φ ∈ canonicalFinset ψ u ↔ φ ∈ ψ.closure ∧ evalTrace u φ = .true := by
  classical
  simp [canonicalFinset]

private theorem canonicalFinset_isElementary (ψ : Formula AP)
    (u : ωSequence (AP → Kleene.Value)) :
    IsElementary ψ (canonicalFinset ψ u) := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro φ hφ
    exact (mem_canonicalFinset_iff.mp hφ).1
  · intro φ₁ φ₂ hcl
    have hsub := Formula.and_mem_closure_iff.mp hcl
    have ⟨h₁, h₂⟩ := Formula.mem_subformulas_of_and_mem hsub
    simp only [mem_canonicalFinset_iff, hcl, Formula.subformulas_subset_closure ψ h₁,
      Formula.subformulas_subset_closure ψ h₂, true_and, evalTrace_and_eq_true_iff]
  · intro φ₁ φ₂ hcl
    have hsub := Formula.and_mem_closure_iff.mp hcl
    have ⟨h₁, h₂⟩ := Formula.mem_subformulas_of_and_mem hsub
    have hneg := Formula.neg_mem_closure_of_mem_subformulas hsub
    have hneg₁ := Formula.neg_mem_closure_of_mem_subformulas h₁
    have hneg₂ := Formula.neg_mem_closure_of_mem_subformulas h₂
    simp only [mem_canonicalFinset_iff, hneg, hneg₁, hneg₂, true_and, evalTrace_neg,
      Kleene.Value.compl_eq_true_iff, evalTrace_and_eq_false_iff]
  · intro φ _ hmem hneg
    have ht := (mem_canonicalFinset_iff.mp hmem).2
    have hf := (mem_canonicalFinset_iff.mp hneg).2
    rw [evalTrace_neg, ht] at hf
    cases hf
  · intro φ hcl
    have hneg_sub := Formula.neg_mem_closure_iff.mp hcl
    have hsub := Formula.mem_subformulas_of_neg_mem hneg_sub
    simp only [mem_canonicalFinset_iff, hcl, Formula.subformulas_subset_closure ψ hsub, true_and,
      evalTrace_neg, Kleene.Value.compl_compl]
  · intro φ₁ φ₂ hcl h₂
    rw [mem_canonicalFinset_iff] at h₂ ⊢
    refine ⟨hcl, (evalTrace_until_step_true_iff u φ₁ φ₂).mpr (Or.inl h₂.2)⟩
  · intro φ₁ φ₂ hcl hneg
    have hsub := Formula.until_mem_closure_iff.mp hcl
    have ⟨_, h₂⟩ := Formula.mem_subformulas_of_until_mem hsub
    rw [mem_canonicalFinset_iff] at hneg ⊢
    refine ⟨Formula.neg_mem_closure_of_mem_subformulas h₂, ?_⟩
    rw [evalTrace_neg, Kleene.Value.compl_eq_true_iff] at hneg ⊢
    exact ((evalTrace_until_step_false_iff u φ₁ φ₂).mp hneg.2).1
  · intro φ₁ φ₂ hcl hu h₂
    have hsub := Formula.until_mem_closure_iff.mp hcl
    have ⟨h₁, h₂sub⟩ := Formula.mem_subformulas_of_until_mem hsub
    rw [mem_canonicalFinset_iff] at hu ⊢
    refine ⟨Formula.subformulas_subset_closure ψ h₁, ?_⟩
    rcases (evalTrace_until_step_true_iff u φ₁ φ₂).mp hu.2 with h2t | ⟨h1t, _⟩
    · exact False.elim (h₂ (mem_canonicalFinset_iff.mpr
        ⟨Formula.subformulas_subset_closure ψ h₂sub, h2t⟩))
    · exact h1t
  · intro φ₁ φ₂ hcl hneg₁ hneg₂
    have hsub := Formula.until_mem_closure_iff.mp hcl
    rw [mem_canonicalFinset_iff] at hneg₁ hneg₂ ⊢
    refine ⟨Formula.neg_mem_closure_of_mem_subformulas hsub, ?_⟩
    rw [evalTrace_neg, Kleene.Value.compl_eq_true_iff] at hneg₁ hneg₂ ⊢
    exact (evalTrace_until_step_false_iff u φ₁ φ₂).mpr ⟨hneg₂.2, Or.inl hneg₁.2⟩

/-- The canonical elementary state `B*(u) = {φ ∈ cl(ψ) | evalTrace u φ = tt}`. -/
noncomputable def canonicalState (ψ : Formula AP)
    (u : ωSequence (AP → Kleene.Value)) : ElementarySet ψ :=
  ⟨canonicalFinset ψ u, canonicalFinset_isElementary ψ u⟩

theorem mem_canonicalState_iff {ψ : Formula AP}
    {u : ωSequence (AP → Kleene.Value)} {φ : Formula AP} :
    φ ∈ (canonicalState ψ u).formulas ↔ φ ∈ ψ.closure ∧ evalTrace u φ = .true :=
  mem_canonicalFinset_iff

/-- The canonical run `i ↦ B*(p_{≥ i})` of `A_{ψ, v}` on a literal-set trace `w`. -/
noncomputable def canonicalRun (ψ : Formula AP) (w : ωSequence (Set (Literal AP))) :
    ωSequence (ElementarySet ψ) :=
  fun i => canonicalState ψ ((w.map valuationOfLitSet).drop i)

theorem canonicalRun_get (ψ : Formula AP) (w : ωSequence (Set (Literal AP))) (i : ℕ) :
    canonicalRun ψ w i = canonicalState ψ ((w.map valuationOfLitSet).drop i) := by
  rfl

private theorem canonicalRun_start {ψ : Formula AP} {v : Kleene.Value}
    {w : ωSequence (Set (Literal AP))} (heval : evalLitTrace w ψ = v) :
    canonicalRun ψ w 0 ∈ (gnba ψ v).start := by
  rw [evalLitTrace_eq_evalTrace] at heval
  rw [gnba_start, canonicalRun_get, ωSequence.drop_zero]
  cases v with
  | true =>
    rw [mem_startStates_true, mem_canonicalState_iff]
    exact ⟨Formula.self_mem_closure ψ, heval⟩
  | false =>
    rw [mem_startStates_false, mem_canonicalState_iff]
    refine ⟨Formula.neg_self_mem_closure ψ, ?_⟩
    rw [evalTrace_neg, heval]; rfl
  | unknown =>
    rw [mem_startStates_unknown, mem_canonicalState_iff, mem_canonicalState_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [heval] at h; cases h.2
    · rw [evalTrace_neg, heval] at h; cases h.2

private theorem canonicalRun_stepRel {ψ : Formula AP}
    (u : ωSequence (AP → Kleene.Value)) :
    StepRel ψ (canonicalState ψ u) (canonicalState ψ u.tail) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ hcl
    have hsub := Formula.mem_subformulas_of_next_mem (Formula.next_mem_closure_iff.mp hcl)
    simp only [mem_canonicalState_iff, hcl, Formula.subformulas_subset_closure ψ hsub, true_and,
      evalTrace_next]
  · intro φ hcl
    have hnext := Formula.next_mem_closure_iff.mp hcl
    have hsub := Formula.mem_subformulas_of_next_mem hnext
    simp only [mem_canonicalState_iff, Formula.neg_mem_closure_of_mem_subformulas hnext,
      Formula.neg_mem_closure_of_mem_subformulas hsub, true_and, evalTrace_neg, evalTrace_next]
  · intro φ₁ φ₂ hcl
    have hu := Formula.until_mem_closure_iff.mp hcl
    have ⟨h₁, h₂⟩ := Formula.mem_subformulas_of_until_mem hu
    simp only [mem_canonicalState_iff, hcl, Formula.subformulas_subset_closure ψ h₁,
      Formula.subformulas_subset_closure ψ h₂, true_and]
    exact evalTrace_until_step_true_iff u φ₁ φ₂
  · intro φ₁ φ₂ hcl
    have hu := Formula.until_mem_closure_iff.mp hcl
    have ⟨h₁, h₂⟩ := Formula.mem_subformulas_of_until_mem hu
    simp only [mem_canonicalState_iff, Formula.neg_mem_closure_of_mem_subformulas hu,
      Formula.neg_mem_closure_of_mem_subformulas h₁,
      Formula.neg_mem_closure_of_mem_subformulas h₂, true_and, evalTrace_neg,
      Kleene.Value.compl_eq_true_iff]
    exact evalTrace_until_step_false_iff u φ₁ φ₂

private theorem canonicalRun_trans {ψ : Formula AP} {v : Kleene.Value}
    {w : ωSequence (Set (Literal AP))} (hcons : ∀ i : ℕ, ConsistentLitSet (w i)) :
    (gnba ψ v).OmegaExecution (canonicalRun ψ w) w := by
  intro i
  rw [gnba_tr_iff]
  refine ⟨hcons i, ?_, ?_⟩
  · ext l
    simp only [Set.mem_inter_iff, Literal.mem_closureLiterals_iff, ElementarySet.mem_literals_iff,
      canonicalRun_get, mem_canonicalState_iff]
    cases l with
    | pos q =>
      simp only [Literal.toFormula_pos, evalTrace_atom, ωSequence.get_drop, ωSequence.get_map,
        Nat.add_zero]
      rw [valuationOfLitSet_eq_true_iff (hcons i) q, and_comm]
    | neg q =>
      simp only [Literal.toFormula_neg, evalTrace_neg, evalTrace_atom, ωSequence.get_drop,
        ωSequence.get_map, Nat.add_zero, Kleene.Value.compl_eq_true_iff]
      rw [valuationOfLitSet_eq_false_iff (hcons i) q, and_comm]
  · rw [canonicalRun_get, canonicalRun_get, ← ωSequence.tail_drop']
    exact canonicalRun_stepRel ((w.map valuationOfLitSet).drop i)

private theorem canonicalRun_frequently_acceptSetFor {ψ φ₁ φ₂ : Formula AP}
    (hcl : .until φ₁ φ₂ ∈ ψ.closure) (w : ωSequence (Set (Literal AP))) :
    ∃ᶠ i in atTop, canonicalRun ψ w i ∈ acceptSetFor ψ φ₁ φ₂ := by
  have hsub := Formula.until_mem_closure_iff.mp hcl
  set u := w.map valuationOfLitSet
  by_cases h₂ : ∃ᶠ i in atTop, evalTrace (u.drop i) φ₂ = .true
  · refine h₂.mono fun i hi => ?_
    rw [mem_acceptSetFor_iff]
    refine ⟨fun _ => ?_, fun hneg => ?_⟩
    · rw [canonicalRun_get, mem_canonicalState_iff]
      exact ⟨Formula.subformulas_subset_closure ψ (Formula.mem_subformulas_of_until_mem hsub).2, hi⟩
    · rw [canonicalRun_get, mem_canonicalState_iff] at hneg
      rw [evalTrace_neg, hi] at hneg
      cases hneg.2
  · rw [Filter.not_frequently, Filter.eventually_atTop] at h₂
    rcases h₂ with ⟨N, hN⟩
    have hnot_u : ∀ i ≥ N, evalTrace (u.drop i) (.until φ₁ φ₂) ≠ .true := by
      intro i hi hu
      rcases (evalTrace_until_eq_true_iff (u.drop i) φ₁ φ₂).mp hu with ⟨k, hψk, _⟩
      rw [ωSequence.drop_drop] at hψk
      exact hN (i + k) (by omega) hψk
    by_cases h₂f : ∃ᶠ i in atTop, evalTrace (u.drop i) φ₂ ≠ .false
    · rw [Filter.frequently_atTop] at h₂f ⊢
      intro M
      rcases h₂f (max N M) with ⟨i, hi, hne⟩
      refine ⟨i, le_trans (le_max_right N M) hi, ?_⟩
      rw [mem_acceptSetFor_iff]
      refine ⟨fun hu => ?_, fun hneg => ?_⟩
      · rw [canonicalRun_get, mem_canonicalState_iff] at hu
        exact False.elim (hnot_u i (le_trans (le_max_left N M) hi) hu.2)
      · rw [canonicalRun_get, mem_canonicalState_iff] at hneg
        rw [evalTrace_neg, Kleene.Value.compl_eq_true_iff] at hneg
        exact False.elim (hne hneg.2)
    · rw [Filter.not_frequently, Filter.eventually_atTop] at h₂f
      rcases h₂f with ⟨K, hK⟩
      rw [Filter.frequently_atTop]
      intro M
      refine ⟨max (max N K) M, le_max_right _ _, ?_⟩
      have hiN : N ≤ max (max N K) M := le_trans (le_max_left N K) (le_max_left _ _)
      have hiK : K ≤ max (max N K) M := le_trans (le_max_right N K) (le_max_left _ _)
      rw [mem_acceptSetFor_iff]
      refine ⟨fun hu => ?_, fun _ => ?_⟩
      · rw [canonicalRun_get, mem_canonicalState_iff] at hu
        exact False.elim (hnot_u _ hiN hu.2)
      · rw [canonicalRun_get, mem_canonicalState_iff]
        have hfalse : evalTrace (u.drop (max (max N K) M)) (.until φ₁ φ₂) = .false := by
          rw [evalTrace_until_eq_false_iff]
          refine Or.inl fun k => ?_
          rw [ωSequence.drop_drop]
          by_contra hne
          exact hK (max (max N K) M + k) (by omega) hne
        have hneg_t : evalTrace (u.drop (max (max N K) M)) (.neg (.until φ₁ φ₂)) = .true := by
          rw [evalTrace_neg, hfalse]; rfl
        exact ⟨Formula.neg_mem_closure_of_mem_subformulas hsub, hneg_t⟩

/-- Every path in `Paths(ψ, v)` is accepted by `gnba ψ v` (completeness). -/
theorem paths_subset_gnba_language (ψ : Formula AP) (v : Kleene.Value) :
    Paths ψ v ≤ ωAcceptor.language (gnba ψ v) := by
  intro w hw
  change w ∈ Paths ψ v at hw
  change w ∈ ωAcceptor.language (gnba ψ v)
  rw [mem_paths_iff] at hw
  rcases hw with ⟨hcons, heval⟩
  rw [GNBA.mem_language_iff]
  refine ⟨canonicalRun ψ w, (GNBA.isAcceptingRun_iff_frequently).mpr ⟨?_, ?_⟩⟩
  · exact ⟨canonicalRun_start heval, canonicalRun_trans hcons⟩
  · intro F hF
    rw [gnba_acceptSets, mem_acceptSetsOf_iff] at hF
    rcases hF with ⟨φ₁, φ₂, hcl, rfl⟩ | rfl
    · exact canonicalRun_frequently_acceptSetFor hcl w
    · exact Filter.Frequently.of_forall fun _ => Set.mem_univ _

/-! ### Part 2: Soundness (`L(A_{ψ, v}) ⊆ Paths(ψ, v)`) -/

/-- Fundamental soundness lemma: along any accepting run `ρ` of `gnba ψ v` on `w`, every
subformula `φ ∈ sub(ψ)` and its negation `¬φ` belong to `ρ i` iff `φ` evaluates to `tt`
(resp. `ff`) at suffix `i`. -/
theorem mem_acceptingRun_iff_evalTrace {ψ : Formula AP} {v : Kleene.Value}
    {w : ωSequence (Set (Literal AP))} {ρ : ωSequence (ElementarySet ψ)}
    (hacc : (gnba ψ v).IsAcceptingRun w ρ) {φ : Formula AP} (hφ : φ ∈ ψ.subformulas) :
    ∀ i : ℕ,
      (φ ∈ (ρ i).formulas ↔ evalTrace ((w.map valuationOfLitSet).drop i) φ = .true) ∧
      (.neg φ ∈ (ρ i).formulas ↔ evalTrace ((w.map valuationOfLitSet).drop i) φ = .false) := by
  have hfreq := (GNBA.isAcceptingRun_iff_frequently.mp hacc).2
  have htrans : ∀ i, (gnba ψ v).Tr (ρ i) (w i) (ρ (i + 1)) :=
    (GNBA.isAcceptingRun_iff.mp hacc).1.trans
  set u := w.map valuationOfLitSet
  induction φ with
  | atom q =>
    intro i
    have htr := (gnba_tr_iff).mp (htrans i)
    rcases htr with ⟨hcons, hlit, _⟩
    have hq : q ∈ ψ.atoms := Formula.mem_atoms_iff_atom_mem_subformulas.mpr hφ
    constructor
    · have hpos_cl : Literal.pos q ∈ Literal.closureLiterals ψ :=
        Literal.mem_closureLiterals_pos_iff.mpr hq
      have hpos : Literal.pos q ∈ (ρ i).literals ↔ Literal.pos q ∈ w i := by
        rw [← hlit]
        exact ⟨fun h => h.1, fun h => ⟨h, hpos_cl⟩⟩
      simp only [evalTrace_atom, u, ωSequence.get_drop, ωSequence.get_map, Nat.add_zero]
      rw [valuationOfLitSet_eq_true_iff hcons q, ← hpos, ElementarySet.mem_literals_iff,
        Literal.toFormula_pos]
    · have hneg_cl : Literal.neg q ∈ Literal.closureLiterals ψ :=
        Literal.mem_closureLiterals_neg_iff.mpr hq
      have hneg : Literal.neg q ∈ (ρ i).literals ↔ Literal.neg q ∈ w i := by
        rw [← hlit]
        exact ⟨fun h => h.1, fun h => ⟨h, hneg_cl⟩⟩
      simp only [evalTrace_atom, u, ωSequence.get_drop, ωSequence.get_map, Nat.add_zero]
      rw [valuationOfLitSet_eq_false_iff hcons q, ← hneg, ElementarySet.mem_literals_iff,
        Literal.toFormula_neg]
  | neg χ ih =>
    intro i
    have hχ : χ ∈ ψ.subformulas := Formula.mem_subformulas_of_neg_mem hφ
    have hih := ih hχ i
    have hnn_cl : .neg (.neg χ) ∈ ψ.closure := Formula.neg_mem_closure_of_mem_subformulas hφ
    constructor
    · rw [hih.2, evalTrace_neg, Kleene.Value.compl_eq_true_iff]
    · rw [(ρ i).elementary.consistent.neg_neg_mem χ hnn_cl, hih.1, evalTrace_neg,
        Kleene.Value.compl_eq_false_iff]
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro i
    have ⟨h₁, h₂⟩ := Formula.mem_subformulas_of_and_mem hφ
    have hcl : .and φ₁ φ₂ ∈ ψ.closure := Formula.subformulas_subset_closure ψ hφ
    have hih₁ := ih₁ h₁ i
    have hih₂ := ih₂ h₂ i
    constructor
    · rw [(ρ i).elementary.consistent.and_mem φ₁ φ₂ hcl, hih₁.1, hih₂.1,
        evalTrace_and_eq_true_iff]
    · rw [(ρ i).elementary.consistent.neg_and_mem φ₁ φ₂ hcl, hih₁.2, hih₂.2,
        evalTrace_and_eq_false_iff]
  | next χ ih =>
    intro i
    have hχ : χ ∈ ψ.subformulas := Formula.mem_subformulas_of_next_mem hφ
    have hcl : .next χ ∈ ψ.closure := Formula.subformulas_subset_closure ψ hφ
    have hstep := ((gnba_tr_iff).mp (htrans i)).2.2
    have hih := ih hχ (i + 1)
    constructor
    · rw [hstep.next_mem χ hcl, hih.1, evalTrace_next, ωSequence.tail_drop']
    · rw [hstep.neg_next_mem χ hcl, hih.2, evalTrace_next, ωSequence.tail_drop']
  | «until» φ₁ φ₂ ih₁ ih₂ =>
    have ⟨h₁, h₂⟩ := Formula.mem_subformulas_of_until_mem hφ
    have hcl : .until φ₁ φ₂ ∈ ψ.closure := Formula.subformulas_subset_closure ψ hφ
    have hF_mem : acceptSetFor ψ φ₁ φ₂ ∈ (gnba ψ v).acceptSets := by
      rw [gnba_acceptSets, mem_acceptSetsOf_iff]
      exact Or.inl ⟨φ₁, φ₂, hcl, rfl⟩
    have hF_freq : ∃ᶠ k in atTop, ρ k ∈ acceptSetFor ψ φ₁ φ₂ := hfreq _ hF_mem
    have hstep : ∀ k, StepRel ψ (ρ k) (ρ (k + 1)) := fun k => ((gnba_tr_iff).mp (htrans k)).2.2
    have hih₁ : ∀ k, (φ₁ ∈ (ρ k).formulas ↔ evalTrace (u.drop k) φ₁ = .true) ∧
        (.neg φ₁ ∈ (ρ k).formulas ↔ evalTrace (u.drop k) φ₁ = .false) := ih₁ h₁
    have hih₂ : ∀ k, (φ₂ ∈ (ρ k).formulas ↔ evalTrace (u.drop k) φ₂ = .true) ∧
        (.neg φ₂ ∈ (ρ k).formulas ↔ evalTrace (u.drop k) φ₂ = .false) := ih₂ h₂
    intro i
    constructor
    · -- Positive equivalence: `φ₁ U φ₂ ∈ ρ i ↔ eval (u.drop i) (φ₁ U φ₂) = tt`
      constructor
      · intro hu_in
        -- Use acceptance to find `k ≥ i` with `ρ k ∈ F_{φ₁ U φ₂}`, forcing `φ₂ ∈ ρ m` for some `m`
        rcases Filter.frequently_atTop.mp hF_freq i with ⟨k, hik, hkF⟩
        have hex : ∃ d : ℕ, φ₂ ∈ (ρ (i + d)).formulas := by
          by_contra hno
          push Not at hno
          have hstay : ∀ d : ℕ, .until φ₁ φ₂ ∈ (ρ (i + d)).formulas := by
            intro d
            induction d with
            | zero => simpa using hu_in
            | succ d ihd =>
              have hstep_d := ((hstep (i + d)).until_mem φ₁ φ₂ hcl).mp ihd
              rcases hstep_d with h2in | ⟨_, hunext⟩
              · exact False.elim (hno d h2in)
              · exact hunext
          have hu_k : .until φ₁ φ₂ ∈ (ρ k).formulas := by
            have := hstay (k - i)
            rwa [Nat.add_sub_of_le hik] at this
          have h2_k : φ₂ ∈ (ρ k).formulas := (mem_acceptSetFor_iff.mp hkF).1 hu_k
          exact hno (k - i) (by rwa [Nat.add_sub_of_le hik])
        classical
        let d := Nat.find hex
        have hd_mem : φ₂ ∈ (ρ (i + d)).formulas := Nat.find_spec hex
        have hd_min : ∀ j < d, φ₂ ∉ (ρ (i + j)).formulas := fun j hj => Nat.find_min hex hj
        have hchain : ∀ j ≤ d, .until φ₁ φ₂ ∈ (ρ (i + j)).formulas := by
          intro j hj
          induction j with
          | zero => simpa using hu_in
          | succ j ihj =>
            have hprev := ihj (Nat.le_of_succ_le hj)
            rcases ((hstep (i + j)).until_mem φ₁ φ₂ hcl).mp hprev with h2in | ⟨_, hunext⟩
            · exact False.elim (hd_min j (Nat.lt_of_succ_le hj) h2in)
            · exact hunext
        rw [evalTrace_until_eq_true_iff]
        refine ⟨d, ?_, ?_⟩
        · rw [ωSequence.drop_drop]
          exact (hih₂ (i + d)).1.mp hd_mem
        · intro j hj
          rw [ωSequence.drop_drop]
          have huj := hchain j (Nat.le_of_lt hj)
          rcases ((hstep (i + j)).until_mem φ₁ φ₂ hcl).mp huj with h2in | ⟨h1in, _⟩
          · exact False.elim (hd_min j hj h2in)
          · exact (hih₁ (i + j)).1.mp h1in
      · intro hu_eval
        rw [evalTrace_until_eq_true_iff] at hu_eval
        rcases hu_eval with ⟨d, hψd, hφd⟩
        induction d generalizing i with
        | zero =>
          simp only [ωSequence.drop_zero] at hψd
          exact ((hstep i).until_mem φ₁ φ₂ hcl).mpr (Or.inl ((hih₂ i).1.mpr hψd))
        | succ d ihd =>
          have h1i : φ₁ ∈ (ρ i).formulas := (hih₁ i).1.mpr (by
            simpa only [ωSequence.drop_zero] using hφd 0 (Nat.zero_lt_succ d))
          have hnext : .until φ₁ φ₂ ∈ (ρ (i + 1)).formulas := by
            apply ihd (i + 1)
            · simpa only [ωSequence.drop_drop, Nat.add_assoc, Nat.add_comm 1 d] using hψd
            · intro j hj
              simpa only [ωSequence.drop_drop, Nat.add_assoc, Nat.add_comm 1 j] using
                hφd (j + 1) (Nat.succ_lt_succ hj)
          exact ((hstep i).until_mem φ₁ φ₂ hcl).mpr (Or.inr ⟨h1i, hnext⟩)
    · -- Negative equivalence: `¬(φ₁ U φ₂) ∈ ρ i ↔ eval (u.drop i) (φ₁ U φ₂) = ff`
      constructor
      · intro hnu_in
        rw [evalTrace_until_eq_false_iff]
        by_cases hall : ∀ d : ℕ, .neg (.until φ₁ φ₂) ∈ (ρ (i + d)).formulas
        · refine Or.inl fun d => ?_
          rw [ωSequence.drop_drop]
          have hn2 : .neg φ₂ ∈ (ρ (i + d)).formulas :=
            (((hstep (i + d)).neg_until_mem φ₁ φ₂ hcl).mp (hall d)).1
          exact (hih₂ (i + d)).2.mp hn2
        · push Not at hall
          classical
          let d := Nat.find hall
          have hd_out : .neg (.until φ₁ φ₂) ∉ (ρ (i + d)).formulas := Nat.find_spec hall
          have hd_pos : 0 < d := by
            by_contra h0
            have hd0 : d = 0 := by omega
            rw [hd0, Nat.add_zero] at hd_out
            exact hd_out hnu_in
          let m := d - 1
          have hdm : m + 1 = d := Nat.sub_add_cancel hd_pos
          have hstay : ∀ r ≤ m, .neg (.until φ₁ φ₂) ∈ (ρ (i + r)).formulas := by
            intro r hr
            by_contra hnot
            exact Nat.find_min hall (by omega : r < d) hnot
          refine Or.inr ⟨m, ?_, ?_⟩
          · rw [ωSequence.drop_drop]
            have hm_in := hstay m le_rfl
            have hstep_m := ((hstep (i + m)).neg_until_mem φ₁ φ₂ hcl).mp hm_in
            rcases hstep_m.2 with hn1 | hnext
            · exact (hih₁ (i + m)).2.mp hn1
            · rw [Nat.add_assoc, hdm] at hnext
              exact False.elim (hd_out hnext)
          · intro r hr
            rw [ωSequence.drop_drop]
            have hr_in := hstay r hr
            have hn2 := (((hstep (i + r)).neg_until_mem φ₁ φ₂ hcl).mp hr_in).1
            exact (hih₂ (i + r)).2.mp hn2
      · intro hu_eval
        rw [evalTrace_until_eq_false_iff] at hu_eval
        rcases hu_eval with hall | ⟨d, hφd, hψd⟩
        · have hall_neg : ∀ k : ℕ, .neg φ₂ ∈ (ρ (i + k)).formulas := fun k =>
            (hih₂ (i + k)).2.mpr (by simpa only [ωSequence.drop_drop] using hall k)
          rcases Filter.frequently_atTop.mp hF_freq i with ⟨k, hik, hkF⟩
          have hnu_k : .neg (.until φ₁ φ₂) ∈ (ρ k).formulas := by
            have hn2_k : .neg φ₂ ∈ (ρ k).formulas := by
              have := hall_neg (k - i)
              rwa [Nat.add_sub_of_le hik] at this
            exact (mem_acceptSetFor_iff.mp hkF).2 hn2_k
          -- Step backwards from `k` down to `i`
          have hback : ∀ d : ℕ, ∀ j : ℕ, (∀ r ≤ d, .neg φ₂ ∈ (ρ (j + r)).formulas) →
              .neg (.until φ₁ φ₂) ∈ (ρ (j + d)).formulas →
              .neg (.until φ₁ φ₂) ∈ (ρ j).formulas := by
            intro d
            induction d with
            | zero =>
              intro j _ h
              simpa using h
            | succ d ihd =>
              intro j hneg2 htop
              have hnext : .neg (.until φ₁ φ₂) ∈ (ρ (j + 1)).formulas := by
                apply ihd (j + 1)
                · intro r hr
                  simpa only [Nat.add_assoc, Nat.add_comm 1 r] using hneg2 (r + 1) (by omega)
                · simpa only [Nat.add_assoc, Nat.add_comm 1 d] using htop
              have hn2_j : .neg φ₂ ∈ (ρ j).formulas := by
                simpa using hneg2 0 (Nat.zero_le _)
              exact ((hstep j).neg_until_mem φ₁ φ₂ hcl).mpr ⟨hn2_j, Or.inr hnext⟩
          exact hback (k - i) i (fun r _ => hall_neg r) (by rwa [Nat.add_sub_of_le hik])
        · induction d generalizing i with
          | zero =>
            simp only [ωSequence.drop_zero] at hφd
            have hn1 : .neg φ₁ ∈ (ρ i).formulas := (hih₁ i).2.mpr hφd
            have hn2 : .neg φ₂ ∈ (ρ i).formulas :=
              (hih₂ i).2.mpr (by simpa only [ωSequence.drop_zero] using hψd 0 le_rfl)
            exact ((hstep i).neg_until_mem φ₁ φ₂ hcl).mpr ⟨hn2, Or.inl hn1⟩
          | succ d ihd =>
            have hn2 : .neg φ₂ ∈ (ρ i).formulas :=
              (hih₂ i).2.mpr (by simpa only [ωSequence.drop_zero] using hψd 0 (Nat.zero_le _))
            have hnext : .neg (.until φ₁ φ₂) ∈ (ρ (i + 1)).formulas := by
              apply ihd (i + 1)
              · simpa only [ωSequence.drop_drop, Nat.add_assoc, Nat.add_comm 1 d] using hφd
              · intro r hr
                simpa only [ωSequence.drop_drop, Nat.add_assoc, Nat.add_comm 1 r] using
                  hψd (r + 1) (Nat.succ_le_succ hr)
            exact ((hstep i).neg_until_mem φ₁ φ₂ hcl).mpr ⟨hn2, Or.inr hnext⟩

/-- Every word accepted by `gnba ψ v` belongs to `Paths(ψ, v)` (soundness). -/
theorem gnba_language_subset_paths (ψ : Formula AP) (v : Kleene.Value) :
    ωAcceptor.language (gnba ψ v) ≤ Paths ψ v := by
  intro w hw
  change w ∈ ωAcceptor.language (gnba ψ v) at hw
  change w ∈ Paths ψ v
  rw [GNBA.mem_language_iff] at hw
  rcases hw with ⟨ρ, hacc⟩
  have hrun := (GNBA.isAcceptingRun_iff.mp hacc).1
  rw [mem_paths_iff]
  refine ⟨fun i => ((gnba_tr_iff).mp (hrun.trans i)).1, ?_⟩
  have hmem := mem_acceptingRun_iff_evalTrace hacc (Formula.self_mem_subformulas ψ) 0
  simp only [ωSequence.drop_zero] at hmem
  rw [evalLitTrace_eq_evalTrace]
  have hstart := hrun.start
  rw [gnba_start] at hstart
  cases v with
  | true =>
    exact hmem.1.mp (mem_startStates_true ψ (ρ 0) |>.mp hstart)
  | false =>
    exact hmem.2.mp (mem_startStates_false ψ (ρ 0) |>.mp hstart)
  | unknown =>
    rcases (mem_startStates_unknown ψ (ρ 0)).mp hstart with ⟨hnt, hnf⟩
    cases hv : evalTrace (w.map valuationOfLitSet) ψ with
    | true => exact False.elim (hnt (hmem.1.mpr hv))
    | false => exact False.elim (hnf (hmem.2.mpr hv))
    | unknown => rfl

/-- **Theorem 1 (`main`, `main.tex:713-730`), language equality**: for every LTL formula `ψ`
and truth value `v ∈ {tt, ff, uu}`, `L(A_{ψ, v}) = Paths(ψ, v)`. -/
theorem gnba_language_eq_paths (ψ : Formula AP) (v : Kleene.Value) :
    ωAcceptor.language (gnba ψ v) = Paths ψ v :=
  le_antisymm (gnba_language_subset_paths ψ v) (paths_subset_gnba_language ψ v)

/-- **Theorem 1 for the literal Definition 6 automaton**: when every atom in `AP` occurs in `ψ`,
`literalGNBA ψ v` satisfies `L(A_{ψ, v}) = Paths(ψ, v)` verbatim. -/
theorem literalGNBA_language_eq_paths_of_atoms_univ (ψ : Formula AP) (v : Kleene.Value)
    (hatoms : ∀ q : AP, q ∈ ψ.atoms) :
    ωAcceptor.language (literalGNBA ψ v) = Paths ψ v := by
  rw [← gnba_eq_literalGNBA_of_atoms_univ ψ v hatoms]
  exact gnba_language_eq_paths ψ v

/-- Model-checking bridge connecting Definitions 1, 3, and 6: a Transition Model path `p` assigns
truth value `v` to `ψ` iff its literal trace is accepted by `gnba ψ v`. -/
theorem gnba_accepts_transitionModel_path_iff {S : Type v} (M : TransitionModel S AP)
    (p : ωSequence S) (ψ : Formula AP) (v : Kleene.Value) :
    M.evalPath p ψ = v ↔ M.litTraceOfPath p ∈ ωAcceptor.language (gnba ψ v) := by
  rw [gnba_language_eq_paths, mem_paths_iff, M.evalPath_eq_evalLitTrace]
  exact ⟨fun h => ⟨M.litTraceOfPath_consistent p, h⟩, fun h => h.2⟩

end Correctness

/-! ### Part 3: Exponential Size Bounds and Exact Witness Family (`main.tex:727-730`) -/

section SizeBounds

variable {AP : Type u} [DecidableEq AP]

/-- Encode an elementary set `B ⊆ cl(ψ)` as a three-valued assignment on `ψ.subformulas`:
`φ ↦ tt` if `φ ∈ B`, `ff` if `¬φ ∈ B`, `uu` otherwise. -/
private def elementaryToVal (ψ : Formula AP) (B : ElementarySet ψ)
    (φ : { χ // χ ∈ ψ.subformulas }) : Kleene.Value :=
  if φ.val ∈ B.formulas then .true
  else if .neg φ.val ∈ B.formulas then .false
  else .unknown

private theorem elementaryToVal_injective (ψ : Formula AP) :
    Function.Injective (elementaryToVal ψ) := by
  have hsub : ∀ {B₁ B₂ : ElementarySet ψ},
      elementaryToVal ψ B₁ = elementaryToVal ψ B₂ → B₁.formulas ⊆ B₂.formulas := by
    intro B₁ B₂ hEq α hα
    have hcl := B₁.elementary.subset_closure hα
    rw [Formula.mem_closure_iff] at hcl
    rcases hcl with hsub | ⟨χ, hχ, rfl⟩
    · have hval := congrFun hEq ⟨α, hsub⟩
      simp only [elementaryToVal, hα, ↓reduceIte] at hval
      by_cases h2 : α ∈ B₂.formulas
      · exact h2
      · by_cases h2n : .neg α ∈ B₂.formulas <;> simp [h2, h2n] at hval
    · have hnot : χ ∉ B₁.formulas := fun hχ1 =>
        B₁.elementary.consistent.not_both χ (Formula.neg_mem_closure_of_mem_subformulas hχ) hχ1 hα
      have hval := congrFun hEq ⟨χ, hχ⟩
      simp only [elementaryToVal, hnot, hα, ↓reduceIte] at hval
      by_cases h2 : χ ∈ B₂.formulas
      · simp [h2] at hval
      · by_cases h2n : .neg χ ∈ B₂.formulas
        · exact h2n
        · simp [h2, h2n] at hval
  intro B₁ B₂ hEq
  exact ElementarySet.ext (Finset.Subset.antisymm (hsub hEq) (hsub hEq.symm))

/-- Sharp exponential upper bound: `|Q| ≤ 3 ^ |sub(ψ)|`. -/
theorem card_elementarySet_le_three_pow_subformulas (ψ : Formula AP) :
    Fintype.card (ElementarySet ψ) ≤ 3 ^ ψ.subformulas.card := by
  have hle := Fintype.card_le_of_injective (elementaryToVal ψ) (elementaryToVal_injective ψ)
  have hcard : Fintype.card ({ χ // χ ∈ ψ.subformulas } → Kleene.Value) =
      3 ^ ψ.subformulas.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
    have hkv : Fintype.card Kleene.Value = 3 := by decide
    rw [hkv]
  exact hle.trans_eq hcard

/-- Exponential upper bound in AST size: `|Q| ≤ 3 ^ |ψ|`. -/
theorem card_elementarySet_le_three_pow_size (ψ : Formula AP) :
    Fintype.card (ElementarySet ψ) ≤ 3 ^ ψ.size :=
  (card_elementarySet_le_three_pow_subformulas ψ).trans
    (Nat.pow_le_pow_right (by omega) (Formula.card_subformulas_le_size ψ))

/-- Exponential upper bound in the number of operators (`main.tex:1123-1125`):
`|Q| ≤ 3 ^ (2 * numOps(ψ) + 1)`. -/
theorem card_elementarySet_le_three_pow_ops (ψ : Formula AP) :
    Fintype.card (ElementarySet ψ) ≤ 3 ^ (2 * ψ.numOps + 1) :=
  (card_elementarySet_le_three_pow_size ψ).trans
    (Nat.pow_le_pow_right (by omega) (Formula.size_le_two_mul_numOps_add_one ψ))

/-- The family of acceptance sets `ℱ` is finite and has size at most `numUntils(ψ) + 1`. -/
theorem acceptSetsOf_finite_and_ncard_le (ψ : Formula AP) :
    (acceptSetsOf ψ).Finite ∧ (acceptSetsOf ψ).ncard ≤ ψ.numUntils + 1 := by
  let U : Finset (Formula AP) := ψ.closure.filter (fun φ => φ.isUntil = true)
  let f : Formula AP → Set (ElementarySet ψ) := fun φ =>
    match φ with
    | .until φ₁ φ₂ => acceptSetFor ψ φ₁ φ₂
    | _ => Set.univ
  have hsub : acceptSetsOf ψ ⊆ (f '' (U : Set (Formula AP))) ∪ {Set.univ} := by
    intro F hF
    rw [mem_acceptSetsOf_iff] at hF
    rcases hF with ⟨φ₁, φ₂, hcl, rfl⟩ | rfl
    · refine Or.inl ⟨.until φ₁ φ₂, ?_, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hcl, Formula.isUntil_until φ₁ φ₂⟩)
    · exact Or.inr rfl
  have hfin_img : (f '' (U : Set (Formula AP))).Finite := U.finite_toSet.image f
  have hfin_rhs : ((f '' (U : Set (Formula AP))) ∪ {Set.univ}).Finite :=
    hfin_img.union (Set.finite_singleton Set.univ)
  refine ⟨hfin_rhs.subset hsub, ?_⟩
  calc
    (acceptSetsOf ψ).ncard
      ≤ ((f '' (U : Set (Formula AP))) ∪ {Set.univ}).ncard := Set.ncard_le_ncard hsub hfin_rhs
    _ ≤ (f '' (U : Set (Formula AP))).ncard + ({Set.univ} : Set (Set (ElementarySet ψ))).ncard :=
        Set.ncard_union_le _ _
    _ ≤ (U : Set (Formula AP)).ncard + 1 := by
        rw [Set.ncard_singleton]
        exact Nat.add_le_add_right (Set.ncard_image_le U.finite_toSet) 1
    _ = U.card + 1 := by rw [Set.ncard_coe_finset]
    _ ≤ ψ.numUntils + 1 := Nat.add_le_add_right (Formula.card_until_subformulas_le_numUntils ψ) 1

/-- Exact exponential lower/upper witness: for `ψ_n = X^n q` (which has `numOps = n` and
`size = n + 1`), the state space `Q` of `A_{ψ_n, v}` has exact cardinality `3 ^ (n + 1)`. -/
theorem card_elementarySet_iterNext (n : ℕ) (q : AP) :
    Fintype.card (ElementarySet (Formula.iterNext n q)) = 3 ^ (n + 1) := by
  let ψ := Formula.iterNext n q
  have hsurj : Function.Surjective (elementaryToVal ψ) := by
    intro f
    let B : Finset (Formula AP) :=
      (ψ.subformulas.attach.filter (fun x => f x = .true)).image Subtype.val ∪
      (ψ.subformulas.attach.filter (fun x => f x = .false)).image (fun x => Formula.neg x.val)
    have hmem_pos : ∀ x : { χ // χ ∈ ψ.subformulas }, x.val ∈ B ↔ f x = .true := by
      intro x
      simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
        true_and]
      constructor
      · rintro (⟨y, hy, heq⟩ | ⟨y, _, heq⟩)
        · have : y = x := Subtype.ext heq
          rwa [← this]
        · exact False.elim (Formula.not_neg_mem_subformulas_iterNext (heq ▸ x.property))
      · intro hf
        exact Or.inl ⟨x, hf, rfl⟩
    have hmem_neg : ∀ x : { χ // χ ∈ ψ.subformulas }, .neg x.val ∈ B ↔ f x = .false := by
      intro x
      simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
        true_and]
      constructor
      · rintro (⟨y, _, heq⟩ | ⟨y, hy, heq⟩)
        · exact False.elim (Formula.not_neg_mem_subformulas_iterNext (heq ▸ y.property))
        · injection heq with hval
          have : y = x := Subtype.ext hval
          rwa [← this]
      · intro hf
        exact Or.inr ⟨x, hf, rfl⟩
    have helem : IsElementary ψ B := by
      refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
      · intro α hα
        simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
          true_and] at hα
        rcases hα with ⟨y, _, rfl⟩ | ⟨y, _, rfl⟩
        · exact Formula.subformulas_subset_closure ψ y.property
        · exact Formula.neg_mem_closure_of_mem_subformulas y.property
      · intro φ₁ φ₂ hcl; exact False.elim (Formula.not_and_mem_closure_iterNext hcl)
      · intro φ₁ φ₂ hcl; exact False.elim (Formula.not_and_mem_closure_iterNext hcl)
      · intro φ hcl hφ hneg
        have hsub : φ ∈ ψ.subformulas := Formula.neg_mem_closure_iff.mp hcl
        have ht := (hmem_pos ⟨φ, hsub⟩).mp hφ
        have hf := (hmem_neg ⟨φ, hsub⟩).mp hneg
        rw [ht] at hf
        cases hf
      · intro φ hcl; exact False.elim (Formula.not_neg_neg_mem_closure_iterNext hcl)
      · intro φ₁ φ₂ hcl; exact False.elim (Formula.not_until_mem_closure_iterNext hcl)
      · intro φ₁ φ₂ hcl; exact False.elim (Formula.not_until_mem_closure_iterNext hcl)
      · intro φ₁ φ₂ hcl; exact False.elim (Formula.not_until_mem_closure_iterNext hcl)
      · intro φ₁ φ₂ hcl; exact False.elim (Formula.not_until_mem_closure_iterNext hcl)
    refine ⟨⟨B, helem⟩, ?_⟩
    funext x
    simp only [elementaryToVal]
    split_ifs with h1 h2
    · exact ((hmem_pos x).mp h1).symm
    · exact ((hmem_neg x).mp h2).symm
    · cases hfx : f x with
      | true => exact False.elim (h1 ((hmem_pos x).mpr hfx))
      | false => exact False.elim (h2 ((hmem_neg x).mpr hfx))
      | unknown => rfl
  have hbij : Function.Bijective (elementaryToVal ψ) := ⟨elementaryToVal_injective ψ, hsurj⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [hcard, Fintype.card_fun, Fintype.card_coe, Formula.card_subformulas_iterNext]
  have hkv : Fintype.card Kleene.Value = 3 := by decide
  rw [hkv]

/-- **Theorem 1 (`main`, `main.tex:713-730`)**: for every LTL formula `ψ` and truth value
`v ∈ {tt, ff, uu}`, the GNBA `A_{ψ, v} = gnba ψ v` recognizes `Paths(ψ, v)`, has at most
`3 ^ |ψ|` states (and at most `3 ^ (2 * numOps(ψ) + 1)`), and has a finite family of at most
`numUntils(ψ) + 1` acceptance sets. -/
theorem theorem_main (ψ : Formula AP) (v : Kleene.Value) :
    ωAcceptor.language (gnba ψ v) = Paths ψ v ∧
      Fintype.card (ElementarySet ψ) ≤ 3 ^ ψ.size ∧
      Fintype.card (ElementarySet ψ) ≤ 3 ^ (2 * ψ.numOps + 1) ∧
      (gnba ψ v).acceptSets.Finite ∧
      (gnba ψ v).acceptSets.ncard ≤ ψ.numUntils + 1 := by
  rw [gnba_acceptSets]
  exact ⟨gnba_language_eq_paths ψ v,
   card_elementarySet_le_three_pow_size ψ,
   card_elementarySet_le_three_pow_ops ψ,
   (acceptSetsOf_finite_and_ncard_le ψ).1,
   (acceptSetsOf_finite_and_ncard_le ψ).2⟩

end SizeBounds

end Papers.arxiv_2311_09787
