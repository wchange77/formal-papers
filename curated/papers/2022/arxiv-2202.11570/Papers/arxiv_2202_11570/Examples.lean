module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Aceto, Antonios Achilleos, Elli
   Anastasiadi, Adrian Francalanza, "Monitoring hyperproperties with circuits",
   arXiv:2202.11570, https://arxiv.org/abs/2202.11570. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2202_11570.CircuitMonitor
public import Papers.arxiv_2202_11570.Completeness
public import Papers.arxiv_2202_11570.Complexity
public import Papers.arxiv_2202_11570.Logic
public import Papers.arxiv_2202_11570.RegularMonitor
public import Papers.arxiv_2202_11570.Soundness

import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Worked Examples, Non-Vacuity Witnesses, and Guardedness Sharpness

Formalizes Example 2 / Figure 1 (`main.tex:360-449`, ) over the
concrete trace set `T = {a^ω, b.a.b^ω, b^ω}`, a complementary positive non-vacuity witness
`T_pos = {b.a.b^ω, b^ω}` satisfying Example 1, and a sharpness witness showing that guardedness
(`Hyper1SHML.IsGuarded`) is strictly required for synchronous violation completeness in
Proposition 1.

## Main definitions

- `Papers.arxiv_2202_11570.ex2Traces` and `Papers.arxiv_2202_11570.ex2TraceSet`: The three
  concrete traces `{a^ω, b.a.b^ω, b^ω}` from Figure 1 (`main.tex:447`).
- `Papers.arxiv_2202_11570.ex1PosTraceSet`: Positive satisfying trace set `{b.a.b^ω, b^ω}`.
- `Papers.arxiv_2202_11570.unguardedFormula`: Closed unguarded formula
  `(∀_π [a] ff) ⊓ (∀_π (max x. x))`.

## Main results

- `Papers.arxiv_2202_11570.ex2_not_satisfiesSet`,
  `Papers.arxiv_2202_11570.ex2_syn_rejectsFinset`, and
  `Papers.arxiv_2202_11570.ex2_toBooleanCircuit_eval_false`: Example 2 / Figure 1 witness.
- `Papers.arxiv_2202_11570.ex1_pos_satisfiesSet`,
  `Papers.arxiv_2202_11570.ex1_pos_syn_not_rejectsFinset`, and
  `Papers.arxiv_2202_11570.ex1_pos_toBooleanCircuit_eval_true`: Non-vacuity positive witness.
- `Papers.arxiv_2202_11570.unguarded_stalls_sync_rejection`: Guardedness sharpness witness.
-/

public section

namespace Papers.arxiv_2202_11570

open Cslib Cslib.Circuits.Boolean

/-! ### 1. Example 2 / Figure 1 (`main.tex:360-449`) -/

/-- First trace `a^ω` of Figure 1 (`main.tex:379, 447`). -/
def ex2Trace0 : ωSequence TwoAct :=
  ωSequence.const .a

/-- Second trace `b.a.b^ω` of Figure 1 (`main.tex:380, 447`). -/
def ex2Trace1 : ωSequence TwoAct :=
  ωSequence.cons .b (ωSequence.cons .a (ωSequence.const .b))

/-- Third trace `b^ω` of Figure 1 (`main.tex:381, 447`). -/
def ex2Trace2 : ωSequence TwoAct :=
  ωSequence.const .b

/-- Indexed tuple `(a^ω, b.a.b^ω, b^ω)` from Figure 1 (`main.tex:447`). -/
def ex2Traces : Fin 3 → ωSequence TwoAct
  | ⟨0, _⟩ => ex2Trace0
  | ⟨1, _⟩ => ex2Trace1
  | ⟨2, _⟩ => ex2Trace2

/-- Finite trace set `T = {a^ω, b.a.b^ω, b^ω}` from Figure 1 (`main.tex:447`). -/
noncomputable def ex2TraceSet : Finset (ωSequence TwoAct) := by
  classical
  exact {ex2Trace0, ex2Trace1, ex2Trace2}

private theorem ex2Trace0_ne_ex2Trace1 : ex2Trace0 ≠ ex2Trace1 := by
  intro h
  have h0 := congrArg (fun t : ωSequence TwoAct ↦ t 0) h
  cases h0

private theorem ex2Trace0_ne_ex2Trace2 : ex2Trace0 ≠ ex2Trace2 := by
  intro h
  have h0 := congrArg (fun t : ωSequence TwoAct ↦ t 0) h
  cases h0

private theorem ex2Trace1_ne_ex2Trace2 : ex2Trace1 ≠ ex2Trace2 := by
  intro h
  have h1 := congrArg (fun t : ωSequence TwoAct ↦ t 1) h
  cases h1

private noncomputable def ex2Equiv : Fin 3 ≃ ex2TraceSet where
  toFun i :=
    ⟨ex2Traces i, by
      classical
      fin_cases i <;> simp [ex2Traces, ex2TraceSet]⟩
  invFun s := by
    classical
    exact if s.1 = ex2Trace0 then ⟨0, by omega⟩
      else if s.1 = ex2Trace1 then ⟨1, by omega⟩
      else ⟨2, by omega⟩
  left_inv i := by
    classical
    fin_cases i
    · simp [ex2Traces]
    · simp [ex2Traces, ex2Trace0_ne_ex2Trace1.symm]
    · simp [ex2Traces, ex2Trace0_ne_ex2Trace2.symm, ex2Trace1_ne_ex2Trace2.symm]
  right_inv s := by
    classical
    rcases s with ⟨t, ht⟩
    simp only [ex2TraceSet, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · simp [ex2Traces]
    · simp [ex2Traces, ex2Trace0_ne_ex2Trace1.symm]
    · simp [ex2Traces, ex2Trace0_ne_ex2Trace2.symm, ex2Trace1_ne_ex2Trace2.symm]

/-- The Figure 1 trace set `T = {a^ω, b.a.b^ω, b^ω}` violates `ex1Formula` because `a^ω` starts
with `a`. -/
theorem ex2_not_satisfiesSet : ¬ ex1Formula.SatisfiesSet ex2TraceSet := by
  rw [ex1Formula_satisfiesSet_iff]
  rintro ⟨hnoa, _⟩
  have hmem : ex2Trace0 ∈ ex2TraceSet := by
    classical
    simp [ex2TraceSet]
  exact hnoa ex2Trace0 hmem rfl

private theorem satisfiesTuple_cast_iff {Act : Type _} {Var : Type _} {TraceVar : Type _}
    {m n : ℕ} (h : m = n) (T : Fin n → ωSequence Act) (φ : Hyper1SHML Act Var TraceVar) :
    φ.SatisfiesTuple (T ∘ Fin.cast h) ↔ φ.SatisfiesTuple T := by
  subst h
  rfl

/-- The Figure 1 tuple `(a^ω, b.a.b^ω, b^ω)` violates `ex1Formula`. -/
theorem ex2_not_satisfiesTuple : ¬ ex1Formula.SatisfiesTuple ex2Traces := by
  have hcard : ex2TraceSet.card = 3 := by
    classical
    rw [ex2TraceSet]
    simp [Finset.card_insert_of_notMem, ex2Trace0_ne_ex2Trace1, ex2Trace0_ne_ex2Trace2,
      ex2Trace1_ne_ex2Trace2]
  let fc : Fin ex2TraceSet.card ≃ Fin 3 :=
    ⟨Fin.cast hcard, Fin.cast hcard.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : Fin ex2TraceSet.card ≃ ex2TraceSet := fc.trans ex2Equiv
  have hiff₁ := satisfiesTuple_cast_iff hcard ex2Traces ex1Formula
  have hiff₂ := Hyper1SHML.satisfiesTuple_iff_satisfiesSet e ex1Formula
  intro hsat
  exact ex2_not_satisfiesSet (hiff₂.mp (hiff₁.mpr hsat))

/-- Example 2 / Figure 1 (`main.tex:360-449`): `Syn(ex1Formula)` rejects `T = {a^ω, b.a.b^ω, b^ω}`
as a finite trace set. -/
theorem ex2_syn_rejectsFinset : (syn ex1Formula).RejectsFinset ex2TraceSet :=
  (CircuitMonitor.isViolationComplete_iff _ _).mp
    (syn_violationComplete ex1Formula_isClosed ex1Formula_isGuarded)
    ex2TraceSet ex2_not_satisfiesSet

/-- Example 2 / Figure 1 (`main.tex:360-449`): `Syn(ex1Formula)` rejects the indexed tuple
`(a^ω, b.a.b^ω, b^ω)`. -/
theorem ex2_syn_rejectsTuple : (syn ex1Formula).Rejects ex2Traces :=
  (CircuitMonitor.isViolationCompleteTuple_iff _ _).mp
    (syn_violationComplete_tuple ex1Formula_isClosed ex1Formula_isGuarded)
    3 ex2Traces ex2_not_satisfiesTuple

/-- On the Figure 1 tuple, the unbounded-fan-in Boolean circuit
`(syn ex1Formula).toBooleanCircuit 3` evaluates to `false`. -/
theorem ex2_toBooleanCircuit_eval_false :
    ((syn ex1Formula).toBooleanCircuit 3).eval Unbounded.interpretation
      (leafSatBits ex2Traces ex1Formula) 0 = false := by
  cases h : ((syn ex1Formula).toBooleanCircuit 3).eval Unbounded.interpretation
      (leafSatBits ex2Traces ex1Formula) 0 with
  | false => rfl
  | true =>
    exact False.elim (ex2_not_satisfiesTuple
      ((syn_toBooleanCircuit_eval_iff_satisfiesTuple ex1Formula ex2Traces).mp h))

/-! ### 2. Positive Non-Vacuity Witness for Example 1 -/

/-- Positive satisfying tuple `(b.a.b^ω, b^ω)` for Example 1. -/
def ex1PosTraces : Fin 2 → ωSequence TwoAct
  | ⟨0, _⟩ => ex2Trace1
  | ⟨1, _⟩ => ex2Trace2

/-- Positive satisfying finite trace set `{b.a.b^ω, b^ω}` for Example 1. -/
noncomputable def ex1PosTraceSet : Finset (ωSequence TwoAct) := by
  classical
  exact {ex2Trace1, ex2Trace2}

private noncomputable def ex1PosEquiv : Fin 2 ≃ ex1PosTraceSet where
  toFun i :=
    ⟨ex1PosTraces i, by
      classical
      fin_cases i <;> simp [ex1PosTraces, ex1PosTraceSet]⟩
  invFun s := by
    classical
    exact if s.1 = ex2Trace1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  left_inv i := by
    classical
    fin_cases i
    · simp [ex1PosTraces]
    · simp [ex1PosTraces, ex2Trace1_ne_ex2Trace2.symm]
  right_inv s := by
    classical
    rcases s with ⟨t, ht⟩
    simp only [ex1PosTraceSet, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · simp [ex1PosTraces]
    · simp [ex1PosTraces, ex2Trace1_ne_ex2Trace2.symm]

/-- `{b.a.b^ω, b^ω}` satisfies Example 1 (no trace starts with `a` and `b^ω` is present). -/
theorem ex1_pos_satisfiesSet : ex1Formula.SatisfiesSet ex1PosTraceSet := by
  rw [ex1Formula_satisfiesSet_iff]
  refine ⟨fun t ht hhead ↦ ?_, ?_⟩
  · classical
    simp only [ex1PosTraceSet, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> cases hhead
  · classical
    simp [ex1PosTraceSet, ex2Trace2]

/-- `(b.a.b^ω, b^ω)` satisfies Example 1 as a trace tuple. -/
theorem ex1_pos_satisfiesTuple : ex1Formula.SatisfiesTuple ex1PosTraces := by
  have hcard : ex1PosTraceSet.card = 2 := by
    classical
    rw [ex1PosTraceSet]
    simp [Finset.card_insert_of_notMem, ex2Trace1_ne_ex2Trace2]
  let fc : Fin ex1PosTraceSet.card ≃ Fin 2 :=
    ⟨Fin.cast hcard, Fin.cast hcard.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : Fin ex1PosTraceSet.card ≃ ex1PosTraceSet := fc.trans ex1PosEquiv
  have hiff₁ := satisfiesTuple_cast_iff hcard ex1PosTraces ex1Formula
  have hiff₂ := Hyper1SHML.satisfiesTuple_iff_satisfiesSet e ex1Formula
  exact hiff₁.mp (hiff₂.mpr ex1_pos_satisfiesSet)

/-- By soundness of `Syn(ex1Formula)`, `Syn(ex1Formula)` never rejects `{b.a.b^ω, b^ω}`. -/
theorem ex1_pos_syn_not_rejectsFinset : ¬ (syn ex1Formula).RejectsFinset ex1PosTraceSet :=
  fun hrej ↦
    ((CircuitMonitor.isSound_iff _ _).mp (syn_sound ex1Formula_isClosed) ex1PosTraceSet).2
      hrej ex1_pos_satisfiesSet

/-- On the positive tuple `(b.a.b^ω, b^ω)`, `(syn ex1Formula).toBooleanCircuit 2` evaluates to
`true`. -/
theorem ex1_pos_toBooleanCircuit_eval_true :
    ((syn ex1Formula).toBooleanCircuit 2).eval Unbounded.interpretation
      (leafSatBits ex1PosTraces ex1Formula) 0 = true :=
  (syn_toBooleanCircuit_eval_iff_satisfiesTuple ex1Formula ex1PosTraces).mpr ex1_pos_satisfiesTuple

/-! ### 3. Guardedness Sharpness Witness for Proposition 1 -/

/-- Closed unguarded formula `(∀_π [a] ff) ⊓ (∀_π (max x. x))`: the unguarded sub-formula
`max x. x` compiles to `rec x. x`, which only takes `τ`-steps and therefore blocks synchronous
Rule 3 on any trace, preventing the sibling monitor `a.no` from ever observing `a`. -/
def unguardedFormula : Hyper1SHML TwoAct Unit Unit :=
  .inf (.forallTrace () (.box .a .ff)) (.forallTrace () (.max () (.var ())))

/-- `unguardedFormula` is closed. -/
theorem unguardedFormula_isClosed : unguardedFormula.IsClosed := by
  rw [unguardedFormula, Hyper1SHML.isClosed_inf_iff]
  refine ⟨?_, ?_⟩
  · rw [Hyper1SHML.isClosed_forallTrace_iff, SHML.isClosed_box_iff]
    exact SHML.isClosed_ff
  · rw [Hyper1SHML.isClosed_forallTrace_iff, SHML.isClosed_max_iff]
    intro x _
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim x ())

/-- `unguardedFormula` is not guarded. -/
theorem unguardedFormula_not_isGuarded : ¬ unguardedFormula.IsGuarded := by
  rw [unguardedFormula, Hyper1SHML.isGuarded_inf_iff]
  rintro ⟨_, h2⟩
  rw [Hyper1SHML.isGuarded_forallTrace_iff, SHML.isGuarded_max_iff] at h2
  exact h2.1 ((SHML.hasUnguardedVar_var () ()).mpr rfl)

private theorem recSelf_tau_eq {m' : RegMon TwoAct Unit}
    (h : RegMonStep (.fix () (.var ())) .tau m') : m' = .fix () (.var ()) := by
  cases h
  exact RegMon.subst_var_self () (.fix () (.var ()))

private theorem recSelf_no_act_instr {t : ωSequence TwoAct} {act : TwoAct}
    {m' : RegMon TwoAct Unit}
    (h : RegInstrStep (.fix () (.var ()), t) (.act act) (m', t.tail)) : False := by
  cases h with
  | mon _ hmon => cases hmon
  | term _ _ hnoτ =>
    exact hnoτ _ (RegMonStep.recUnfold () (.var ()))

private abbrev unguardedMon : CircuitMonitor TwoAct Unit :=
  .and (.bigAnd (.act .a (.verdict .no))) (.bigAnd (.fix () (.var ())))

private theorem syn_unguardedFormula : syn unguardedFormula = unguardedMon := by
  simp [unguardedFormula, unguardedMon]

private def UnguardedStallInv (ic : InstrConfig unguardedMon 1) : Prop :=
  ic.cfg = Config.init unguardedMon 1 ∧
  ic.mons (.andLeft .hereAnd) 0 = .act .a (.verdict .no) ∧
  ic.mons (.andRight .hereAnd) 0 = .fix () (.var ())

private theorem initCode_bit0_ne {k n : ℕ} (hk : 0 < k) (h0 : n.testBit 0 = false)
    (heq : (GateVal.initCode k).val = n) : False := by
  have hbit := congrArg (fun m ↦ m.testBit 0) heq
  rw [GateVal.testBit_initCode, h0] at hbit
  simp [hk] at hbit

private theorem unguardedStallInv_step {ic ic' : InstrConfig unguardedMon 1}
    (hstep : InstrStep ic ic') (hinv : UnguardedStallInv ic) : UnguardedStallInv ic' := by
  induction hstep with
  | tau l i m' hτ =>
    rcases hinv with ⟨hcfg, hleft, hright⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    cases l with
    | andLeft l₁ =>
      cases l₁
      rw [hleft] at hτ
      cases hτ with
      | tau hmon => cases hmon
    | andRight l₂ =>
      cases l₂
      rw [hright] at hτ
      cases hτ with
      | tau hmon =>
        have hm' := recSelf_tau_eq hmon
        subst hm'
        refine ⟨hcfg, ?_, ?_⟩
        · dsimp only
          rw [updateMon_ne _ (Or.inl (by intro h; cases h))]
          exact hleft
        · dsimp only
          rw [updateMon_self]
  | syncAct i act ms' hsteps =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hbad := hsteps (.andRight .hereAnd)
    rw [hinv.2.2] at hbad
    exact False.elim (recSelf_no_act_instr hbad)
  | gate cfg' hgate =>
    rw [hinv.1] at hgate
    rw [Config.init_and, Config.init_bigAnd, Config.init_bigAnd] at hgate
    cases hgate with
    | and_noL h | and_yesL h | and_endL h => simp at h
    | and_noR h | and_yesR h | and_endR h => simp at h
    | and_zero h => exact False.elim (initCode_bit0_ne (by omega) rfl h)
    | and_allEnd h => exact False.elim (initCode_bit0_ne (by omega) rfl h)
    | and_left hsub =>
      cases hsub with
      | bigAnd_no _ h | bigAnd_yes _ h | bigAnd_end _ h => cases h
      | bigAnd_zero h => exact False.elim (initCode_bit0_ne (by omega) rfl h)
      | bigAnd_allEnd h => exact False.elim (initCode_bit0_ne (by omega) rfl h)
    | and_right hsub =>
      cases hsub with
      | bigAnd_no _ h | bigAnd_yes _ h | bigAnd_end _ h => cases h
      | bigAnd_zero h => exact False.elim (initCode_bit0_ne (by omega) rfl h)
      | bigAnd_allEnd h => exact False.elim (initCode_bit0_ne (by omega) rfl h)
  | verdictProp ic₁ l i v _ _ hmon ih =>
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    cases l with
    | andLeft l₁ =>
      cases l₁
      rw [ih.2.1] at hmon
      cases hmon
    | andRight l₂ =>
      cases l₂
      rw [ih.2.2] at hmon
      cases hmon

/-- Guardedness sharpness witness: `unguardedFormula` is closed and violated by `{a^ω}`, yet
`Syn(unguardedFormula)` cannot reject `{a^ω}` under the synchronous circuit instrumentation
semantics (`InstrStep`), because the unguarded sibling `rec x. x` stalls Rule 3. -/
theorem unguarded_stalls_sync_rejection :
    let T : Fin 1 → ωSequence TwoAct := fun _ ↦ ωSequence.const .a
    unguardedFormula.IsClosed ∧
    ¬ unguardedFormula.IsGuarded ∧
    ¬ unguardedFormula.SatisfiesTuple T ∧
    ¬ (syn unguardedFormula).Rejects T := by
  intro T
  refine ⟨unguardedFormula_isClosed, unguardedFormula_not_isGuarded, ?_, ?_⟩
  · intro hsat
    rw [unguardedFormula, Hyper1SHML.satisfiesTuple_inf_iff] at hsat
    have h0 := (Hyper1SHML.satisfiesTuple_forallTrace_iff T _ _).mp hsat.1 ⟨0, by omega⟩
    rw [SHML.satisfies_box_iff] at h0
    exact SHML.not_satisfies_ff _ (h0 rfl)
  · rw [syn_unguardedFormula, CircuitMonitor.rejects_iff]
    rintro ⟨ic, hreach, hroot⟩
    have hinv : UnguardedStallInv ic := by
      clear hroot
      rw [instrReach_iff] at hreach
      induction hreach with
      | refl =>
        refine ⟨initInstrConfig_cfg _ _, ?_, ?_⟩
        · simp
        · simp
      | tail _ hstep ih =>
        exact unguardedStallInv_step hstep ih
    rw [hinv.1, Config.init_and] at hroot
    simp at hroot

end Papers.arxiv_2202_11570
