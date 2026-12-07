module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Maderbacher, Roderick Bloem,
   "Reactive Synthesis Modulo Theories Using Abstraction Refinement", arXiv:2108.00090,
   https://arxiv.org/abs/2108.00090. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00090.ConsistencyAnalysis

/-!
# Abstraction-Refinement Synthesis Procedure (Algorithm 2 and Theorems 1–2)

This module formalizes Section 4 (`alg:synth`, Theorem 1, and Theorem 2) of Maderbacher and Bloem,
*Reactive Synthesis Modulo Theories Using Abstraction Refinement* (`arXiv:2108.00090`,
`main.tex:540-689`).

We formalize Algorithm 2 (`alg:synth`, `main.tex:551-570`) both as an inductive big-step
operational semantics (`SynthExec`) — faithfully capturing arbitrary finite refinement chains and
possible non-termination — and as a bounded-fuel executable loop (`synthFuel`) over a sound
propositional LTL synthesis step.

## Main definitions

* `SynthOutcome`: termination outcomes (`unrealizable` or a finite-state `TheoryMealyMachine`).
* `SynthExec`: inductive operational semantics of the CEGAR loop in Algorithm 2 (`alg:synth`).
* `LTLSynthStepResult`, `synthFuel`: bounded-fuel functional realization of Algorithm 2.

## Main results

* `synth_unrealizable_exists_theoryMoore`: whenever Algorithm 2 returns `unrealizable`, there
  exists a finite-state Theory Moore counterstrategy `M_T' ⊨ ¬φ` (using Lemmas 1 and 2).
* `synth_unrealizable_sound`: **Theorem 1** (`main.tex:659-667`) — if Algorithm 2 returns
  `unrealizable`, there is no Theory Mealy machine `M_T ⊨ φ`.
* `synth_realizable_sound`: **Theorem 2** (`main.tex:681-688`) — if Algorithm 2 returns a Theory
  Mealy machine `M_T`, then `M_T ⊨ φ`.
* `synthFuel_sound`, `synthFuel_unrealizable_sound`, `synthFuel_realizable_sound`: soundness
  corollaries for the bounded-fuel functional loop.
-/

public section

namespace Papers.arxiv_2108_00090

open FirstOrder FirstOrder.Language Cslib

universe u v w uR uI uQ uQ'

/-- Termination outcome of Algorithm 2 (`alg:synth`, `main.tex:553`): either `unrealizable` or a
finite-state Theory Mealy machine realizing the specification. -/
inductive SynthOutcome (L : FirstOrder.Language.{u, v}) (R : Type uR) (I : Type uI)
    (U : UpdateAlphabet L R I) : Type (max u v uR uI (uQ + 1)) where
  /-- The synthesis loop proved the specification unrealizable. -/
  | unrealizable
  /-- The synthesis loop produced a finite-state Theory Mealy machine. -/
  | realizable (Q : Type uQ) [Fintype Q] (M : TheoryMealyMachine L R I U Q)

/-- Inductive big-step operational semantics of **Algorithm 2** (`alg:synth`, `main.tex:551-570`).
Each iteration encodes the current `TSL(T)` formula `φ` into `propEncode U φ` and queries the
propositional LTL synthesis tool:
* `returnRealizable`: LTL synthesis succeeds with `M_B ⊨ propEncode U φ`, and Algorithm 2 returns a
  concretization `M_T ~ M_B`.
* `returnUnrealizable`: LTL synthesis returns a Boolean Moore counterstrategy `M_B` certified as
  `consistent` by Algorithm 1 (`isConsistent`), and Algorithm 2 returns `unrealizable`.
* `refine`: LTL synthesis returns a counterstrategy `M_B` for which Algorithm 1 yields
  `inconsistent ψs`; Algorithm 2 strengthens `φ` to `(conj ψs).imp φ` and repeats. -/
inductive SynthExec {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
    {R : Type uR} {I : Type uI} [Fintype R] [Fintype I]
    (solver : TheorySolver L T) (U : UpdateAlphabet L R I) :
    TSLFormula L R I → SynthOutcome.{u, v, uR, uI, uQ} L R I U → Prop where
  /-- Propositional synthesis succeeds; return a concretized Theory Mealy machine. -/
  | returnRealizable {φ : TSLFormula L R I} {Q : Type uQ} [Fintype Q]
      (M_B : BooleanMealyMachine L R I U Q)
      (M_T : TheoryMealyMachine L R I U Q)
      (hReal : M_B.Realizes (propEncode U φ))
      (hSim : MealySim (T := T) M_T M_B) :
      SynthExec solver U φ (.realizable Q M_T)
  /-- Propositional synthesis returns a theory-consistent Boolean Moore counterstrategy. -/
  | returnUnrealizable {φ : TSLFormula L R I} {Q : Type uQ} [Fintype Q]
      (M_B : BooleanMooreMachine L R I U Q)
      (hCounter : M_B.RealizesCounterstrategy φ)
      (hCons : isConsistent solver M_B = .consistent) :
      SynthExec solver U φ .unrealizable
  /-- Propositional synthesis returns a spurious counterstrategy; add assumptions `ψs` and loop. -/
  | refine {φ : TSLFormula L R I} {Q : Type uQ} [Fintype Q]
      {out : SynthOutcome.{u, v, uR, uI, uQ} L R I U}
      (M_B : BooleanMooreMachine L R I U Q)
      (hCounter : M_B.RealizesCounterstrategy φ)
      (ψs : List (TSLFormula L R I))
      (hIncons : isConsistent solver M_B = .inconsistent ψs)
      (hNext : SynthExec solver U ((TSLFormula.conj ψs).imp φ) out) :
      SynthExec solver U φ out

section Correctness

variable {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
  {R : Type uR} {I : Type uI} [Fintype R] [Fintype I]
  {solver : TheorySolver L T} {U : UpdateAlphabet L R I}

/-- Intermediate counterstrategy existence theorem for Algorithm 2 (`main.tex:663-665`): whenever
Algorithm 2 returns `unrealizable`, there exists a finite-state Theory Moore machine `M_T'`
realizing `¬φ`. -/
theorem synth_unrealizable_exists_theoryMoore {φ : TSLFormula L R I}
    (hExec : SynthExec.{u, v, w, uR, uI, uQ} solver U φ .unrealizable) :
    ∃ (Q : Type uQ) (_ : Fintype Q) (M_T' : TheoryMooreMachine L T R I U Q),
      M_T'.Realizes φ.not := by
  generalize hout :
    (SynthOutcome.unrealizable : SynthOutcome.{u, v, uR, uI, uQ} L R I U) = out at hExec
  induction hExec with
  | returnRealizable => cases hout
  | returnUnrealizable M_B hCounter hCons =>
    rename_i Q _
    obtain ⟨M_T', hSim⟩ := exists_theoryMoore_of_isConsistent solver M_B hCons
    exact ⟨Q, ‹Fintype Q›, M_T', mooreCounterstrategy_concretize hCounter hSim⟩
  | refine M_B _ ψs hIncons _ ih =>
    obtain ⟨Q', hFin', M_T', hReal'⟩ := ih hout
    refine ⟨Q', hFin', M_T', ?_⟩
    rw [TheoryMooreMachine.realizes_iff]
    intro us
    have hNegImp : ((TSLFormula.conj ψs).imp _).not.Satisfies (M_T'.trace us) :=
      (TheoryMooreMachine.realizes_iff M_T' _).mp hReal' us
    rw [TSLFormula.satisfies_not, TSLFormula.satisfies_imp_iff] at hNegImp
    rw [TSLFormula.satisfies_not]
    intro hφ
    exact hNegImp fun _ ↦ hφ

/-- **Theorem 1 (`main.tex:659-667`)**: If Algorithm 2 (`alg:synth`) returns `unrealizable` on `φ`,
then there is no Theory Mealy machine `M_T` (of any state space `Q'`) realizing `φ`. -/
theorem synth_unrealizable_sound {φ : TSLFormula L R I}
    (hExec : SynthExec.{u, v, w, uR, uI, uQ} solver U φ .unrealizable)
    {Q' : Type uQ'} (M_T : TheoryMealyMachine L R I U Q') :
    ¬ M_T.Realizes (T := T) φ := by
  obtain ⟨_, _, M_T', hM'⟩ := synth_unrealizable_exists_theoryMoore hExec
  exact not_realizes_of_theoryMoore_not M_T' hM' M_T

/-- **Theorem 2 (`main.tex:681-688`)**: If Algorithm 2 (`alg:synth`) returns a Theory Mealy machine
`M_T`, then `M_T` realizes `φ`. -/
theorem synth_realizable_sound {φ : TSLFormula L R I} {Q : Type uQ} [Fintype Q]
    {M_T : TheoryMealyMachine L R I U Q}
    (hExec : SynthExec.{u, v, w, uR, uI, uQ} solver U φ (.realizable Q M_T)) :
    M_T.Realizes (T := T) φ := by
  generalize hout :
    (SynthOutcome.realizable Q M_T : SynthOutcome.{u, v, uR, uI, uQ} L R I U) = out at hExec
  induction hExec with
  | returnRealizable M_B M_T' hReal hSim =>
    cases hout
    exact boolReal_implies_theoryReal hReal hSim
  | returnUnrealizable => cases hout
  | refine M_B _ ψs hIncons _ ih =>
    have hImp := ih hout
    rw [TheoryMealyMachine.realizes_iff] at hImp ⊢
    intro r0 ins
    have hTraceImp := (TSLFormula.satisfies_imp_iff (M_T.trace r0 ins) _ _).mp (hImp r0 ins)
    apply hTraceImp
    rw [TSLFormula.satisfies_conj_iff]
    intro ψ hψ
    exact isConsistent_assumptions_tautological solver M_B hIncons hψ (M_T.trace_isValidRun r0 ins)

/-- Positive-update corollary of Theorem 2 (`main.tex:681-688`) under literal value-equality
semantics (`main.tex:217`). -/
theorem synth_realizable_valueSound_of_positiveUpdates {φ : TSLFormula L R I}
    {Q : Type uQ} [Fintype Q] {M_T : TheoryMealyMachine L R I U Q}
    (hpos : φ.PositiveUpdates)
    (hExec : SynthExec.{u, v, w, uR, uI, uQ} solver U φ (.realizable Q M_T)) :
    M_T.ValueRealizes (T := T) φ :=
  (synth_realizable_sound hExec).toValueRealizes_of_positiveUpdates hpos

omit [Fintype R] [Fintype I] in
/-- Equivalence between iterative implication refinement `(ψ_n → ... → ψ_1 → φ)` (`main.tex:560`)
and cumulative conjunction refinement `((⋀_{k=1}^n ψ_k) → φ)` (`main.tex:574`). -/
theorem iterative_refinement_satisfies_iff (ρ : TheoryTrace L T R I)
    (ψs : List (TSLFormula L R I)) (φ : TSLFormula L R I) :
    (ψs.foldr TSLFormula.imp φ).Satisfies ρ ↔
      ((TSLFormula.conj ψs).imp φ).Satisfies ρ := by
  induction ψs with
  | nil =>
    simp [TSLFormula.satisfies_imp_iff, TSLFormula.satisfies_conj_iff]
  | cons ψ rest ih =>
    simp only [List.foldr_cons, TSLFormula.satisfies_imp_iff, TSLFormula.satisfies_conj_iff, ih]
    constructor
    · intro h hall
      exact h (hall ψ (List.mem_cons_self ..)) fun χ hχ ↦ hall χ (List.mem_cons_of_mem _ hχ)
    · intro h hψ hrest
      apply h
      intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hmem
      · exact hψ
      · exact hrest χ hmem

end Correctness

/-! ### Bounded-Fuel Functional Form of Algorithm 2 -/

/-- Result of a single call to the propositional LTL synthesis procedure `synth(φ_B)`
(`main.tex:556`), carrying its soundness certificate. -/
inductive LTLSynthStepResult (L : FirstOrder.Language.{u, v}) (R : Type uR) (I : Type uI)
    [Fintype R] (U : UpdateAlphabet L R I) (φ : TSLFormula L R I) :
    Type (max u v uR uI (uQ + 1)) where
  /-- Propositional synthesis found a Boolean Mealy machine realizing `propEncode U φ`. -/
  | realizable (Q : Type uQ) (hFin : Fintype Q) (M_B : BooleanMealyMachine L R I U Q)
      (hReal : M_B.Realizes (propEncode U φ))
  /-- Propositional synthesis found a Boolean Moore counterstrategy violating `propEncode U φ`. -/
  | unrealizable (Q : Type uQ) (hFin : Fintype Q) (M_B : BooleanMooreMachine L R I U Q)
      (hCounter : M_B.RealizesCounterstrategy φ)

section SynthFuel

variable {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
  {R : Type uR} {I : Type uI} [Fintype R] [Fintype I]
  {solver : TheorySolver L T} {U : UpdateAlphabet L R I}

/-- Bounded-fuel functional execution of Algorithm 2 (`alg:synth`, `main.tex:551-570`), returning
`none` if `fuel` iterations are exhausted without termination. -/
noncomputable def synthFuel (solver : TheorySolver L T) (U : UpdateAlphabet L R I)
    (ltlSynth : ∀ φ : TSLFormula L R I, LTLSynthStepResult.{u, v, uR, uI, uQ} L R I U φ) :
    ℕ → TSLFormula L R I → Option (SynthOutcome.{u, v, uR, uI, uQ} L R I U)
  | 0, _ => none
  | fuel + 1, φ =>
    match ltlSynth φ with
    | .realizable Q hFin M_B _ => some (@SynthOutcome.realizable _ _ _ _ Q hFin M_B.toTheoryMealy)
    | .unrealizable _ hFin M_B _ =>
      match @isConsistent _ _ _ _ _ _ _ _ _ hFin solver M_B with
      | .consistent => some .unrealizable
      | .inconsistent ψs => synthFuel solver U ltlSynth fuel ((TSLFormula.conj ψs).imp φ)

/-- Every terminating run of `synthFuel` yields a valid `SynthExec` derivation. -/
theorem synthFuel_sound
    (ltlSynth : ∀ φ : TSLFormula L R I, LTLSynthStepResult.{u, v, uR, uI, uQ} L R I U φ)
    {fuel : ℕ} {φ : TSLFormula L R I} {out : SynthOutcome.{u, v, uR, uI, uQ} L R I U}
    (hRun : synthFuel solver U ltlSynth fuel φ = some out) :
    SynthExec solver U φ out := by
  induction fuel generalizing φ with
  | zero => simp [synthFuel] at hRun
  | succ k ih =>
    unfold synthFuel at hRun
    cases hStep : ltlSynth φ with
    | realizable Q hFin M_B hReal =>
      rw [hStep] at hRun
      simp only [Option.some.injEq] at hRun
      subst hRun
      exact @SynthExec.returnRealizable _ _ _ _ _ _ _ _ _ _ Q hFin M_B M_B.toTheoryMealy
        hReal M_B.toTheoryMealy_sim
    | unrealizable Q hFin M_B hCounter =>
      rw [hStep] at hRun
      dsimp only at hRun
      cases hCons : @isConsistent _ _ _ _ _ _ _ _ _ hFin solver M_B with
      | consistent =>
        rw [hCons] at hRun
        simp only [Option.some.injEq] at hRun
        subst hRun
        exact @SynthExec.returnUnrealizable _ _ _ _ _ _ _ _ _ _ Q hFin M_B hCounter hCons
      | inconsistent ψs =>
        rw [hCons] at hRun
        exact @SynthExec.refine _ _ _ _ _ _ _ _ _ _ Q hFin _ M_B hCounter ψs hCons (ih hRun)

/-- Functional form of **Theorem 1** (`main.tex:659-667`) for `synthFuel`. -/
theorem synthFuel_unrealizable_sound
    (ltlSynth : ∀ φ : TSLFormula L R I, LTLSynthStepResult.{u, v, uR, uI, uQ} L R I U φ)
    {fuel : ℕ} {φ : TSLFormula L R I}
    (hRun : synthFuel solver U ltlSynth fuel φ = some .unrealizable)
    {Q' : Type uQ'} (M_T : TheoryMealyMachine L R I U Q') :
    ¬ M_T.Realizes (T := T) φ :=
  synth_unrealizable_sound (synthFuel_sound ltlSynth hRun) M_T

/-- Functional form of **Theorem 2** (`main.tex:681-688`) for `synthFuel`. -/
theorem synthFuel_realizable_sound
    (ltlSynth : ∀ φ : TSLFormula L R I, LTLSynthStepResult.{u, v, uR, uI, uQ} L R I U φ)
    {fuel : ℕ} {φ : TSLFormula L R I} {Q : Type uQ} [Fintype Q]
    {M_T : TheoryMealyMachine L R I U Q}
    (hRun : synthFuel solver U ltlSynth fuel φ = some (.realizable Q M_T)) :
    M_T.Realizes (T := T) φ :=
  synth_realizable_sound (synthFuel_sound ltlSynth hRun)

end SynthFuel

end Papers.arxiv_2108_00090
