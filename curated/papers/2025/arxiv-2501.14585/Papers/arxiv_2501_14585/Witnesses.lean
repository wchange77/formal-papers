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

public import Papers.arxiv_2501_14585.Synthesis
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.IntervalCases

/-!
# Intended-Domain Non-Vacuity Witnesses and Statement Discrepancy Counterexamples

This module provides:
1. Unconditional, non-degenerate intended-domain joint-hypothesis witnesses for the
   protocol-sketch, grammar-reduction, counterexample, and `Synth` theorems (`Problem 1`,
   `Lemmas 1–8`, `Corollary 1`, `Theorems 1–5`) on concrete multi-state, multi-action sketches
   with infinite expression grammars and finite interpretation quotients.
2. Compiling counterexample theorems under standard Lean axioms verifying the two
   statement discrepancies documented in `README.md`
   (`## Formalization Notes`):
   - `not_piLiveLiteral_exact`: the literal prose for `Acts_strong^(s)` (`main.tex:678-679`),
     which omits excluding actions taken in the loop, makes `π_live` under-pruning and refutes
     the exactness claim of Lemma 3 (`lem:pruning-live`); excluding actions taken in the loop
     (`piLive`) restores exactness (`piLive_isExact`).
   - `not_piStutAltLiteral_exact`: the literal formula for `χ_deadlocked`
     (`main.tex:1443-1452`), which quantifies over all actions `Acts` rather than can-enable
     actions, makes `π_stut_alt` over-pruning and refutes Lemma 8 (Appendix A,
     `lem:pruning-stut-alt`); restricting to can-enable actions (`piStutAlt`) restores
     exactness (`piStutAlt_isExact`).

## Main results

- `fullBoolGrammar_language_infinite` and `fullBoolGrammar_hasFiniteQuotients`: concrete
  grammar generating infinitely many distinct expressions with finitely many
  interpretation-equivalence classes.
- `not_piLiveLiteral_exact`: concrete disproof of exactness for literal `main.tex:678` `π_live`.
- `not_piStutAltLiteral_exact`: concrete disproof of exactness for literal `main.tex:1443`
  `π_stut_alt`.
- `synth_realizable_witness` and `synth_unrealizable_witness`: non-degenerate intended-domain
  realizable and unrealizable synthesis instances with infinite syntactic grammars and finite
  interpretation quotients.
-/

public section

namespace Papers.arxiv_2501_14585

/-! ### Shared Boolean-Formula Operator Language (Infinite Grammar, Finite Quotient) -/

/-- Operators for a boolean expression language over state variables `Var`:
constants `false`/`true`, variable lookup, unary negation, and binary conjunction. -/
inductive BoolOp (Var : Type) : (n : ℕ) → (Fin n → Option Empty) → Option Empty → Type where
  /-- Boolean constant `b`. -/
  | const (b : Bool) : BoolOp Var 0 (fun _ ↦ none) none
  /-- State variable lookup `s[v]`. -/
  | var (v : Var) : BoolOp Var 0 (fun _ ↦ none) none
  /-- Boolean negation `¬e`. -/
  | not : BoolOp Var 1 (fun _ ↦ none) none
  /-- Boolean conjunction `e₁ ∧ e₂`. -/
  | and : BoolOp Var 2 (fun _ ↦ none) none

/-- Empty data-value family in `Type 0` for pure boolean-variable examples. -/
@[expose]
def emptyDataVal : Empty → Type := Empty.elim

/-- Compositional semantics of `BoolOp`. -/
@[expose]
def boolOpSem {Var : Type} :
    ∀ {n : ℕ} {argSrts : Fin n → Option Empty} {resSrt : Option Empty},
      BoolOp Var n argSrts resSrt →
      ((i : Fin n) → SortVal emptyDataVal (argSrts i)) →
      ((v : Var) → SortVal emptyDataVal none) →
      SortVal emptyDataVal resSrt
  | _, _, _, .const b, _, _ => ULift.up b
  | _, _, _, .var v, _, s => s v
  | _, _, _, .not, args, _ => ULift.up (!(args 0).down)
  | _, _, _, .and, args, _ => ULift.up ((args 0).down && (args 1).down)

/-- Expression grammar generating all boolean formulas over `Var` (infinitely many syntactic
expressions via `not`/`and`, yet finitely many interpretation-equivalence classes). -/
@[expose]
def fullBoolGrammar (Var : Type) :
    ExprGrammar.{0, 0, 0, 0, 0}
      ((v : Var) → SortVal emptyDataVal none) (SortVal emptyDataVal) (BoolOp Var) none where
  AuxNT := PEmpty.{1}
  auxSrt := PEmpty.elim
  prods := Set.univ
  sem := boolOpSem

private theorem generated_fullBoolGrammar_aux {Var : Type} {τ : Option Empty}
    (e : Expr (BoolOp Var) τ) :
    match τ with
    | none => (fullBoolGrammar Var).Generated (fullBoolGrammar Var).start e
    | some x => Empty.elim x := by
  induction e with
  | @app n argSrts resSrt op args ih =>
    cases op with
    | const b =>
      let p : Production (fullBoolGrammar Var).NT (fullBoolGrammar Var).sortOf (BoolOp Var) :=
        ⟨none, 0, fun _ ↦ none, .const b⟩
      exact ExprGrammar.Generated.rule (p := p) (Set.mem_univ p) args (fun i ↦ Fin.elim0 i)
    | var v =>
      let p : Production (fullBoolGrammar Var).NT (fullBoolGrammar Var).sortOf (BoolOp Var) :=
        ⟨none, 0, fun _ ↦ none, .var v⟩
      exact ExprGrammar.Generated.rule (p := p) (Set.mem_univ p) args (fun i ↦ Fin.elim0 i)
    | not =>
      let p : Production (fullBoolGrammar Var).NT (fullBoolGrammar Var).sortOf (BoolOp Var) :=
        ⟨none, 1, fun _ ↦ none, .not⟩
      exact ExprGrammar.Generated.rule (p := p) (Set.mem_univ p) args (fun i ↦ ih i)
    | and =>
      let p : Production (fullBoolGrammar Var).NT (fullBoolGrammar Var).sortOf (BoolOp Var) :=
        ⟨none, 2, fun _ ↦ none, .and⟩
      exact ExprGrammar.Generated.rule (p := p) (Set.mem_univ p) args (fun i ↦ ih i)

/-- Every expression in `BoolOp Var` belongs to `(fullBoolGrammar Var).language`. -/
private theorem mem_fullBoolGrammar_language {Var : Type}
    (e : Expr (BoolOp Var) none) :
    e ∈ (fullBoolGrammar Var).language :=
  ((fullBoolGrammar Var).mem_language_iff e).mpr (generated_fullBoolGrammar_aux e)

/-- `fullBoolGrammar Var` has finite quotients modulo interpretation equivalence. -/
theorem fullBoolGrammar_hasFiniteQuotients (Var : Type) :
    (fullBoolGrammar Var).HasFiniteQuotients := by
  have : ∀ τ : Option Empty, Finite (SortVal emptyDataVal τ) := fun τ ↦ by
    cases τ with
    | none => change Finite (ULift Bool); infer_instance
    | some x => exact Empty.elim x
  have : Finite (fullBoolGrammar Var).AuxNT := by
    change Finite PEmpty.{1}; infer_instance
  exact (fullBoolGrammar Var).hasFiniteQuotients_of_finite

/-- Iterated negation `¬^k true` used to witness infinitude of `fullBoolGrammar`. -/
private def iterNot (Var : Type) : ℕ → Expr (BoolOp Var) none
  | 0 => .app (.const true) Fin.elim0
  | k + 1 => .app .not (fun _ ↦ iterNot Var k)

/-- `fullBoolGrammar Var` generates infinitely many distinct syntactic expressions (iterated
negations of `true`), illustrating non-degeneracy of interpretation reduction. -/
theorem fullBoolGrammar_language_infinite (Var : Type) :
    (fullBoolGrammar Var).language.Infinite := by
  have hinj : Function.Injective (iterNot Var) := by
    intro m n h
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => rfl
      | succ k => cases h
    | succ m ih =>
      cases n with
      | zero => cases h
      | succ k =>
        have heq := Expr.app.inj h
        have hargs : (fun _ : Fin 1 ↦ iterNot Var m) = (fun _ : Fin 1 ↦ iterNot Var k) :=
          eq_of_heq heq.2.2.2
        exact congrArg Nat.succ (ih (congrFun hargs 0))
  exact Set.infinite_of_injective_forall_mem hinj (fun k ↦ mem_fullBoolGrammar_language _)

/-! ### Counterexample 1: Literal `main.tex:678` `π_live` (`Acts_strong^(s)`) -/

/-- Two-state, two-action sketch refuting exactness of literal `main.tex:678` `π_live`:
action `false` (`A`) is strongly fair with pre-hole `hA` and fixed post `v' = true`;
action `true` (`B`) is unfair with fixed pre `True` and fixed post `v' = false`. -/
@[expose]
def liveCexSketch :
    ProtocolSketch.{0, 0, 0, 0, 0, 0, 0} Unit Bool Empty emptyDataVal (BoolOp Unit) where
  varSrt _ := none
  init := { s | s () = ULift.up false }
  fairness a := if a then .none else .strong
  fixedPre _ := Set.univ
  PreHole := Unit
  preAction _ := false
  preGrammar _ := fullBoolGrammar Unit
  postSpec a _ := if a then .fixed (fun _ ↦ ULift.up false) else .fixed (fun _ ↦ ULift.up true)

/-- Finite-type instance on `liveCexSketch.PreHole`. -/
instance instFintypeLiveCexPreHole : Fintype liveCexSketch.PreHole :=
  inferInstanceAs (Fintype Unit)

/-- State `s₀` (`v = false`) of `liveCexSketch`. -/
@[expose]
def liveState0 : liveCexSketch.State := fun _ ↦ ULift.up false

/-- State `s₁` (`v = true`) of `liveCexSketch`. -/
@[expose]
def liveState1 : liveCexSketch.State := fun _ ↦ ULift.up true

/-- Lasso `s₀ —[A]→ s₁ —[B]→ s₀` (loop starting at index 0, taking strongly fair action `A`). -/
@[expose]
def liveCexLasso : Lasso liveCexSketch.State Bool where
  run :=
    { states := [liveState0, liveState1, liveState0]
      actions := [false, true]
      length_eq := rfl }
  loopStart := 0
  loopStart_lt := Nat.zero_lt_succ 1
  loop_closed := rfl

/-- Liveness property violated by `liveCexLasso`: states must always satisfy `v = true`. -/
@[expose]
def liveCexProp : ProtocolProperty liveCexSketch.State where
  safety := Set.univ
  liveness := ⟨{ ss | ∀ n, ss n () = ULift.up true }⟩

/-- `liveCexSketch` has no post-holes. -/
theorem liveCexSketch_noPostHole (p : liveCexSketch.PostHole) : False := by
  cases p with
  | mk a v his => cases a <;> cases his

/-- Completion `e₁` filling pre-hole `hA` with `¬v` (so `A` is enabled at `s₀`, disabled at
`s₁`). -/
@[expose]
def liveCexComp1 : Completion liveCexSketch where
  expr h := match h with
    | .pre _ => .app .not (fun _ ↦ .app (.var ()) Fin.elim0)
    | .post p => (liveCexSketch_noPostHole p).elim
  mem_lang h := by
    cases h with
    | pre _ => exact mem_fullBoolGrammar_language _
    | post p => exact (liveCexSketch_noPostHole p).elim

/-- Completion `e₂` filling pre-hole `hA` with `true` (so `A` is enabled at both `s₀` and
`s₁`). -/
@[expose]
def liveCexComp2 : Completion liveCexSketch where
  expr h := match h with
    | .pre _ => .app (.const true) Fin.elim0
    | .post p => (liveCexSketch_noPostHole p).elim
  mem_lang h := by
    cases h with
    | pre _ => exact mem_fullBoolGrammar_language _
    | post p => exact (liveCexSketch_noPostHole p).elim

/-- **Literal-Prose Counterexample 1** (`main.tex:678-679`, `lem:pruning-live`):
Under the literal prose definition of `Acts_strong^(s)` (omitting `a ∉ L.loopActions`),
there exists a concrete 2-state, 2-action sketch `S`, a liveness counterexample `L` of
completion `e₁`, and a completion `e₂` such that `e₂ ⊨ piLiveLiteral L e₁` yet `L` remains
a liveness counterexample of `e₂`. Hence `piLiveLiteral` is under-pruning and not exact. -/
theorem not_piLiveLiteral_exact :
    liveCexComp1.toProtocol.IsLivenessCex liveCexProp liveCexLasso ∧
    (piLiveLiteral liveCexLasso liveCexComp1).Satisfies liveCexComp2 ∧
    liveCexComp2.toProtocol.IsLivenessCex liveCexProp liveCexLasso ∧
    ¬ IsExactPruning liveCexProp (.liveness liveCexLasso)
        (piLiveLiteral liveCexLasso liveCexComp1) := by
  have hA_in_loop : false ∈ liveCexLasso.loopActions :=
    liveCexLasso.actionAt_mem_loopActions (i := 0) le_rfl (by decide)
  have hnotLive : liveCexLasso.omegaStates ∉ liveCexProp.liveness := by
    intro hmem
    have h0 := hmem 0
    rw [liveCexLasso.omegaStates_zero] at h0
    change ULift.up false = ULift.up true at h0
    cases h0
  have hunfair : ∀ e : Completion liveCexSketch, e.toProtocol.IsUnfairCycle liveCexLasso := by
    intro e
    rw [Protocol.isUnfairCycle_iff, Protocol.isStronglyFairCycle_iff,
      Protocol.isWeaklyFairCycle_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, hfair, hnotAct, _⟩
      rw [Completion.toProtocol_fairness] at hfair
      cases a
      · exact hnotAct hA_in_loop
      · simp [liveCexSketch] at hfair
    · rintro ⟨a, hfair, _⟩
      rw [Completion.toProtocol_fairness] at hfair
      cases a <;> simp [liveCexSketch] at hfair
  have hrun : ∀ e : Completion liveCexSketch,
      e.evalPre () liveState0 = true → e.toProtocol.IsRun liveCexLasso.run := by
    intro e he0
    rw [Protocol.isRun_iff]
    refine ⟨(Completion.toProtocol_init e _).mpr rfl, fun i hi ↦ ?_⟩
    have hi2 : i < 2 := hi
    interval_cases i
    · rw [Protocol.toLTS_tr_iff]
      refine ⟨(e.toProtocol_enabled_iff false liveState0).mpr
        ⟨(liveCexSketch.canEnable_iff false liveState0).mpr trivial, fun _ _ ↦ he0⟩, ?_⟩
      funext u; cases u
      rw [Protocol.nextState_apply,
        e.toProtocol_post_fixed (f := fun _ ↦ ULift.up true) rfl]
      rfl
    · rw [Protocol.toLTS_tr_iff]
      refine ⟨(e.toProtocol_enabled_iff true liveState1).mpr
        ⟨(liveCexSketch.canEnable_iff true liveState1).mpr trivial,
          fun _ hact ↦ by simp [liveCexSketch] at hact⟩, ?_⟩
      funext u; cases u
      rw [Protocol.nextState_apply,
        e.toProtocol_post_fixed (f := fun _ ↦ ULift.up false) rfl]
      rfl
  have hcex1 : liveCexComp1.toProtocol.IsLivenessCex liveCexProp liveCexLasso := by
    rw [Protocol.isLivenessCex_iff]
    exact ⟨hrun liveCexComp1 rfl, hunfair liveCexComp1, hnotLive⟩
  have hcex2 : liveCexComp2.toProtocol.IsLivenessCex liveCexProp liveCexLasso := by
    rw [Protocol.isLivenessCex_iff]
    exact ⟨hrun liveCexComp2 rfl, hunfair liveCexComp2, hnotLive⟩
  have hsat2 : (piLiveLiteral liveCexLasso liveCexComp1).Satisfies liveCexComp2 := by
    rw [satisfies_piLiveLiteral_iff]
    right; right
    have hs1 : liveState1 ∈ liveCexLasso.cycleStateList :=
      (liveCexLasso.mem_cycleStateList_iff liveState1).mpr
        (liveCexLasso.stateAt_mem_cycleStates (i := 1) (Nat.zero_le 1) (by decide))
    refine ⟨liveState1, hs1, ?_⟩
    rw [satisfies_chiEnable_iff]
    have hdis1 : liveState1 ∉ liveCexComp1.toProtocol.enabled false := by
      intro hen
      have hpre := ((liveCexComp1.toProtocol_enabled_iff false liveState1).mp hen).2 () rfl
      change false = true at hpre
      cases hpre
    have ha_mem : false ∈ strongLoopActsAtLiteral liveCexComp1 liveState1 := by
      rw [mem_strongLoopActsAtLiteral_iff]
      exact ⟨rfl, hdis1, (liveCexSketch.canEnable_iff false liveState1).mpr trivial⟩
    exact ⟨false, ha_mem, fun s hs _ _ ↦ by rw [List.mem_singleton.mp hs]; rfl⟩
  refine ⟨hcex1, hsat2, hcex2, fun hexact ↦ ?_⟩
  have hiff := (isExactPruning_iff liveCexProp (.liveness liveCexLasso)
    (piLiveLiteral liveCexLasso liveCexComp1)).mp hexact liveCexComp2
  exact hiff.mp hsat2 ((Protocol.isCounterexample_liveness _ _ _).mpr hcex2)

/-! ### Counterexample 2: Literal `main.tex:1443-1452` `π_stut_alt` (`χ_deadlocked`) -/

/-- Two-state, two-action sketch refuting exactness of literal Appendix A `π_stut_alt`:
action `false` (`A₁`) is strongly fair, can-enable at `s₀`, has pre-hole `h₁`, and self-loops;
action `true` (`A₂`) is disabled at `s₀` by a fixed pre-condition (`v = true`) and has NO
pre-holes. -/
@[expose]
def stutAltCexSketch :
    ProtocolSketch.{0, 0, 0, 0, 0, 0, 0} Unit Bool Empty emptyDataVal (BoolOp Unit) where
  varSrt _ := none
  init := { s | s () = ULift.up false }
  fairness a := if a then .none else .strong
  fixedPre a := { s | if a then s () = ULift.up true else True }
  PreHole := Unit
  preAction _ := false
  preGrammar _ := fullBoolGrammar Unit
  postSpec _ _ := .fixed (fun s ↦ s ())

/-- Finite-type instance on `stutAltCexSketch.PreHole`. -/
instance instFintypeStutAltCexPreHole : Fintype stutAltCexSketch.PreHole :=
  inferInstanceAs (Fintype Unit)

/-- Initial state `s₀` (`v = false`) of `stutAltCexSketch`. -/
@[expose]
def stutState0 : stutAltCexSketch.State := fun _ ↦ ULift.up false

/-- Zero-step run `[s₀]` of `stutAltCexSketch`. -/
@[expose]
def stutCexRun : FiniteRun stutAltCexSketch.State Bool where
  states := [stutState0]
  actions := []
  length_eq := rfl

/-- Liveness property violated by stuttering at `s₀`: eventually `v = true`. -/
@[expose]
def stutCexProp : ProtocolProperty stutAltCexSketch.State where
  safety := Set.univ
  liveness := ⟨{ ss | ∃ n, ss n () = ULift.up true }⟩

/-- Completion `e₁` enabling `A₁` (`h₁ := true`). -/
@[expose]
def stutCexComp1 : Completion stutAltCexSketch where
  expr h := match h with
    | .pre _ => .app (.const true) Fin.elim0
    | .post p => by
      have his := p.isHole
      simp [stutAltCexSketch] at his
  mem_lang h := by
    cases h with
    | pre _ => exact mem_fullBoolGrammar_language _
    | post p =>
      have his := p.isHole
      simp [stutAltCexSketch] at his

/-- Completion `e₂` disabling `A₁` (`h₁ := false`), turning `s₀` into a deadlock state. -/
@[expose]
def stutCexComp2 : Completion stutAltCexSketch where
  expr h := match h with
    | .pre _ => .app (.const false) Fin.elim0
    | .post p => by
      have his := p.isHole
      simp [stutAltCexSketch] at his
  mem_lang h := by
    cases h with
    | pre _ => exact mem_fullBoolGrammar_language _
    | post p =>
      have his := p.isHole
      simp [stutAltCexSketch] at his

/-- **Literal-Formula Counterexample 2** (`main.tex:1443-1452`, `lem:pruning-stut-alt`):
Under the literal formula for `χ_deadlocked` quantifying over all actions `A ∈ Acts` rather
than can-enable actions, there exists a concrete 2-state, 2-action sketch `S`, a stuttering
counterexample `r` of completion `e₁`, and a completion `e₂` such that `e₂ ⊭ piStutAltLiteral`
yet `r` is NOT a stuttering counterexample of `e₂` (because `s₀` is deadlocked in `e₂`).
Hence `piStutAltLiteral` is over-pruning and not exact. -/
theorem not_piStutAltLiteral_exact :
    stutCexComp1.toProtocol.IsStutteringCex stutCexProp stutCexRun ∧
    ¬ (piStutAltLiteral stutCexRun stutCexComp1).Satisfies stutCexComp2 ∧
    ¬ stutCexComp2.toProtocol.IsStutteringCex stutCexProp stutCexRun ∧
    ¬ IsExactPruning stutCexProp (.stuttering stutCexRun)
        (piStutAltLiteral stutCexRun stutCexComp1) := by
  have hrun : ∀ e : Completion stutAltCexSketch, e.toProtocol.IsRun stutCexRun := by
    intro e
    rw [Protocol.isRun_iff]
    exact ⟨(Completion.toProtocol_init e _).mpr rfl, fun _ hi ↦ nomatch hi⟩
  have hnotLive : stutCexRun.stutterSeq ∉ stutCexProp.liveness := by
    rintro ⟨n, hn⟩
    rw [stutCexRun.stutterSeq_of_ge (Nat.zero_le n)] at hn
    change ULift.up false = ULift.up true at hn
    cases hn
  have hcex1 : stutCexComp1.toProtocol.IsStutteringCex stutCexProp stutCexRun := by
    rw [Protocol.isStutteringCex_iff]
    refine ⟨hrun stutCexComp1, fun a _ _ ↦ ?_, hnotLive, ?_⟩
    · funext u; cases u
      rw [Protocol.nextState_apply,
        stutCexComp1.toProtocol_post_fixed (f := fun s ↦ s ()) rfl]
    · rw [Protocol.isTerminal_iff_forall_not_enabled]
      push Not
      exact ⟨false, (stutCexComp1.toProtocol_enabled_iff false _).mpr
        ⟨(stutAltCexSketch.canEnable_iff false _).mpr trivial, fun _ _ ↦ rfl⟩⟩
  have hdead2 : stutCexComp2.toProtocol.toLTS.IsTerminal stutCexRun.lastState := by
    rw [Protocol.isTerminal_iff_forall_not_enabled]
    intro a hen
    obtain ⟨hcan, hpre⟩ := (stutCexComp2.toProtocol_enabled_iff a stutCexRun.lastState).mp hen
    cases a
    · have ht := hpre () rfl
      change false = true at ht
      cases ht
    · rw [ProtocolSketch.canEnable_iff] at hcan
      have hcan' : stutState0 () = ULift.up true := hcan
      cases hcan'
  have hnotCex2 : ¬ stutCexComp2.toProtocol.IsStutteringCex stutCexProp stutCexRun := by
    intro h
    exact ((Protocol.isStutteringCex_iff _ _ _).mp h).2.2.2 hdead2
  have hnotSat2 : ¬ (piStutAltLiteral stutCexRun stutCexComp1).Satisfies stutCexComp2 := by
    rw [satisfies_piStutAltLiteral_iff,
      satisfies_piSafe_iff_not_isRun (hrun stutCexComp1) stutCexComp2]
    rintro (hnotRun | hneq | hunstut | hdl)
    · exact hnotRun (hrun stutCexComp2)
    · rw [satisfies_chiEnable_iff] at hneq
      rcases hneq with ⟨a, ha, _⟩
      have hns := ((mem_fairStateNeqActs_iff stutAltCexSketch stutCexRun.lastState a).mp ha).2.2
      apply hns
      rw [ProtocolSketch.isStateEquiv_iff]
      intro v f hspec
      cases v
      cases hspec
      rfl
    · rw [satisfies_chiUnstut_iff] at hunstut
      rcases hunstut with ⟨a, _, _, h, _, _⟩
      have his := h.isHole
      simp [stutAltCexSketch] at his
    · rw [satisfies_chiDeadlockedLiteral_iff] at hdl
      obtain ⟨h, hact, _⟩ := hdl true
      simp [stutAltCexSketch] at hact
  refine ⟨hcex1, hnotSat2, hnotCex2, fun hexact ↦ ?_⟩
  have hiff := (isExactPruning_iff stutCexProp (.stuttering stutCexRun)
    (piStutAltLiteral stutCexRun stutCexComp1)).mp hexact stutCexComp2
  exact hnotSat2 (hiff.mpr (by rw [Protocol.isCounterexample_stuttering]; exact hnotCex2))

/-! ### Intended-Domain Non-Vacuity Witnesses for `Synth` (Realizable & Unrealizable) -/

/-- Non-degenerate 2-variable, 2-action sketch with both a pre-hole and a post-hole and
infinite boolean-formula grammars (`fullBoolGrammar Bool`, 4 distinct states). -/
@[expose]
def demoSketch :
    ProtocolSketch.{0, 0, 0, 0, 0, 0, 0} Bool Bool Empty emptyDataVal (BoolOp Bool) where
  varSrt _ := none
  init := { s | s false = ULift.up false ∧ s true = ULift.up false }
  fairness a := if a then .weak else .strong
  fixedPre a := { s | if a then s false = ULift.up true else True }
  PreHole := Unit
  preAction _ := false
  preGrammar _ := fullBoolGrammar Bool
  postSpec a v :=
    if a then .fixed (fun _ ↦ ULift.up true)
    else if v then .fixed (fun s ↦ s false)
    else .hole (fullBoolGrammar Bool)

/-- Finite-type instance on `demoSketch.PreHole`. -/
instance instFintypeDemoSketchPreHole : Fintype demoSketch.PreHole :=
  inferInstanceAs (Fintype Unit)

private theorem demoSketch_postHole_eq (p : demoSketch.PostHole) :
    p.action = false ∧ p.var = false := by
  cases p with
  | mk a v his =>
    cases a with
    | true =>
      cases v <;> cases his
    | false =>
      cases v with
      | true => cases his
      | false => exact ⟨rfl, rfl⟩

/-- Finite-quotient hypothesis holds for every hole of `demoSketch`, even though every hole
grammar generates infinitely many distinct syntactic expressions. -/
theorem demoSketch_hasFiniteQuotients :
    ∀ h : demoSketch.Hole, (demoSketch.grammar h).HasFiniteQuotients := by
  intro h
  cases h with
  | pre _ => exact fullBoolGrammar_hasFiniteQuotients Bool
  | post p =>
    obtain ⟨ha, hv⟩ := demoSketch_postHole_eq p
    cases p with
    | mk a v his =>
      dsimp only at ha hv
      subst ha; subst hv
      exact fullBoolGrammar_hasFiniteQuotients Bool

/-- Safety + liveness property realizable on `demoSketch` (requiring deadlock-freedom across
all reachable states). -/
@[expose]
def demoRealizableProp : ProtocolProperty demoSketch.State where
  safety := Set.univ
  liveness := ⟨Set.univ⟩

/-- Unrealizable safety property on `demoSketch`: requires `v_false = true` at every state
(violated immediately by the initial state `(false, false)` regardless of hole completions). -/
@[expose]
def demoUnrealizableProp : ProtocolProperty demoSketch.State where
  safety := { ss | ∀ s ∈ ss, s false = ULift.up true }
  liveness := ⟨Set.univ⟩

/-- A valid completion of `demoSketch` satisfying `demoRealizableProp` (fills pre-hole with
`true` and post-hole with `true`, eliminating all deadlocks). -/
private def demoGoodCompletion : Completion demoSketch where
  expr h := match h with
    | .pre _ => .app (.const true) Fin.elim0
    | .post p =>
      match p with
      | ⟨false, false, _⟩ => .app (.const true) Fin.elim0
      | ⟨true, v, his⟩ => (Bool.false_ne_true (demoSketch_postHole_eq ⟨true, v, his⟩).1.symm).elim
      | ⟨false, true, his⟩ =>
        (Bool.false_ne_true (demoSketch_postHole_eq ⟨false, true, his⟩).2.symm).elim
  mem_lang h := by
    cases h with
    | pre _ => exact mem_fullBoolGrammar_language _
    | post p =>
      obtain ⟨ha, hv⟩ := demoSketch_postHole_eq p
      cases p with
      | mk a v his =>
        dsimp only at ha hv
        subst ha; subst hv
        exact mem_fullBoolGrammar_language _

/-- Concrete verifier for `demoRealizableProp` returning a deadlock counterexample whenever
a completion deadlocks. -/
noncomputable def demoRealizableVerifier : Verifier demoSketch demoRealizableProp where
  check e := by
    classical
    exact if h : ∃ r : FiniteRun demoSketch.State Bool, e.toProtocol.IsDeadlockCex r then
      some (.deadlock (Classical.choose h))
    else none
  sound e hchk := by
    classical
    simp only [dite_eq_right_iff, reduceCtorEq, imp_false] at hchk
    rw [Protocol.satisfies_iff]
    refine ⟨fun _ _ ↦ trivial, fun r hrun hterm ↦ ?_,
      fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
    exact hchk ⟨r, (Protocol.isDeadlockCex_iff _ _).mpr ⟨hrun, hterm⟩⟩
  cex_valid e cex hchk := by
    classical
    split_ifs at hchk with hex
    · cases hchk
      exact (Protocol.isCounterexample_deadlock _ _ _).mpr (Classical.choose_spec hex)

/-- Concrete verifier for `demoUnrealizableProp` returning the 0-step initial-state safety
counterexample `[(false, false)]`. -/
def demoUnrealizableVerifier : Verifier demoSketch demoUnrealizableProp where
  check _ := some (.safety ⟨[fun _ ↦ ULift.up false], [], rfl⟩)
  sound _ hchk := by cases hchk
  cex_valid e cex hchk := by
    cases hchk
    rw [Protocol.isCounterexample_safety, Protocol.isSafetyCex_iff, Protocol.isRun_iff]
    refine ⟨⟨(Completion.toProtocol_init e _).mpr ⟨rfl, rfl⟩, fun _ hi ↦ nomatch hi⟩, ?_⟩
    intro hsafe
    have h0 := hsafe (fun _ ↦ ULift.up false) (List.mem_singleton_self _)
    cases h0

/-- **Realizable intended-domain witness**: `demoSketch` has 4 states, 2 actions, both a
pre-hole and a post-hole, infinite hole grammars with finite quotients, and `Synth`
terminates with a valid completion `some e` satisfying `demoRealizableProp`. -/
theorem synth_realizable_witness :
    ∃ e : Completion demoSketch,
      some e ∈ synth demoSketch demoRealizableProp demoRealizableVerifier ∧
      e.toProtocol.Satisfies demoRealizableProp := by
  have hgood : demoGoodCompletion.toProtocol.Satisfies demoRealizableProp := by
    rw [Protocol.satisfies_iff]
    refine ⟨fun _ _ ↦ trivial, fun r _ hterm ↦ ?_,
      fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
    rw [Protocol.isTerminal_iff_forall_not_enabled] at hterm
    exact hterm false ((demoGoodCompletion.toProtocol_enabled_iff false _).mpr
      ⟨(demoSketch.canEnable_iff false _).mpr trivial, fun _ _ ↦ rfl⟩)
  have : Finite demoSketch.State := by
    have : ∀ v : Bool, Finite (SortVal emptyDataVal (demoSketch.varSrt v)) := fun _ ↦ by
      change Finite (ULift Bool); infer_instance
    infer_instance
  obtain ⟨res, hmem, hsol⟩ := synth_solves_synthesis_problem
    demoSketch_hasFiniteQuotients demoRealizableVerifier
  cases res with
  | none =>
    rw [isSynthesisSolution_none] at hsol
    exact absurd hgood (hsol demoGoodCompletion)
  | some e =>
    rw [isSynthesisSolution_some] at hsol
    exact ⟨e, hmem, hsol⟩

/-- **Unrealizable intended-domain witness**: on `demoSketch` with `demoUnrealizableProp`,
`Synth` terminates with `none` (`⊥`), certifying unrealizability over the infinite grammar. -/
theorem synth_unrealizable_witness :
    none ∈ synth demoSketch demoUnrealizableProp demoUnrealizableVerifier ∧
    ∀ e : Completion demoSketch, ¬ e.toProtocol.Satisfies demoUnrealizableProp := by
  have : Finite demoSketch.State := by
    have : ∀ v : Bool, Finite (SortVal emptyDataVal (demoSketch.varSrt v)) := fun _ ↦ by
      change Finite (ULift Bool); infer_instance
    infer_instance
  obtain ⟨res, hmem, hsol⟩ := synth_solves_synthesis_problem
    demoSketch_hasFiniteQuotients demoUnrealizableVerifier
  cases res with
  | none =>
    rw [isSynthesisSolution_none] at hsol
    exact ⟨hmem, hsol⟩
  | some e =>
    rw [isSynthesisSolution_some] at hsol
    have hcex := demoUnrealizableVerifier.cex_valid e
      (.safety ⟨[fun _ ↦ ULift.up false], [], rfl⟩) rfl
    exact absurd hsol hcex.not_satisfies

end Papers.arxiv_2501_14585
