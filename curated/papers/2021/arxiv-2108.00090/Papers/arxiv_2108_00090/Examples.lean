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


public import Papers.arxiv_2108_00090.LRASolver
public import Papers.arxiv_2108_00090.Synthesis
public import Papers.arxiv_2108_00090.Undecidability
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Computability.StateTransition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Non-Vacuity Witnesses and Formalization Notes Counterexamples

This module exercises the full `TSL(T)` abstraction-refinement framework on the constructive Linear
Rational Arithmetic solver `lraSolver : TheorySolver LRALang ℚ` (`LRASolver.lean`):
1. Intended-domain witnesses for all four branches of Algorithm 1 (Cases 1, 2, 3 with genuine input
   quantifier elimination, and `consistent`).
2. Multi-step `SynthExec` derivations for Algorithm 2 illustrating Theorems 1 and 2
   (`main.tex:659, 681, 716`).
3. Semantic witnesses for the Section 4.3 non-termination limitation examples (`main.tex:755, 763`).
4. Four compiling counterexamples under standard Lean axioms substantiating the formalization notes
   documented in `README.md` (`main.tex:217, 232, 743`).

## Main results

* `example_isConsistent_case1`, `example_isConsistent_case2`, `example_isConsistent_case3`:
  witnesses for Cases 1–3 of Algorithm 1.
* `example_synth_unrealizable_witness` (`main.tex:716`), `example_synth_realizable_witness`:
  multi-step `SynthExec` witnesses for Theorems 1 and 2.
* `example_reachability_realizable` (`main.tex:755`), `example_badLasso_unrealizable`
  (`main.tex:763`): semantic witnesses for the Section 4.3 limitation examples.
* `counterexample_valueSemantics_lemma3`, `counterexample_valueSemantics_theorem1`,
  `counterexample_fixedInit_theorem1`, `counterexample_theorem3_omitted_until`: formalization-note
  counterexamples.
-/

public section

namespace Papers.arxiv_2108_00090

open FirstOrder FirstOrder.Language Cslib

/-- Single register variable `x` in `LRALang`. -/
def varX {I : Type*} : LRALang.Term (Unit ⊕ I) := .var (.inl ())

/-- Single input variable `i` in `LRALang`. -/
def varI : LRALang.Term (Unit ⊕ Unit) := .var (.inr ())

/-- Affine update term `x + q` in `LRALang`. -/
def termXPlus {I : Type*} (q : ℚ) : LRALang.Term (Unit ⊕ I) := lraAdd varX (lraConst q)

/-! ### Intended-Domain Witnesses for Algorithm 1 (Cases 1, 2, 3, and `consistent`) -/

/-- Update alphabet `{x + 1, x - 1}` over a single register `x` with no inputs. -/
noncomputable def alphaIncDec : UpdateAlphabet LRALang Unit Empty := by
  classical
  exact { allowed := fun _ ↦ {termXPlus 1, termXPlus (-1)} }

/-- Increment update `[x ← x + 1]` in `alphaIncDec`. -/
noncomputable def updInc : UpdateFn alphaIncDec :=
  ⟨fun _ ↦ termXPlus 1, fun _ ↦ by classical simp [alphaIncDec]⟩

/-- Decrement update `[x ← x - 1]` in `alphaIncDec`. -/
noncomputable def updDec : UpdateFn alphaIncDec :=
  ⟨fun _ ↦ termXPlus (-1), fun _ ↦ by classical simp [alphaIncDec]⟩

/-- **Algorithm 1, Case 1 non-vacuity witness (`main.tex:359-363, 604`)**: on the unsatisfiable
state output `¬(0 ≤ x) ∧ ¬(x < 10)`, `isConsistent lraSolver` returns `.inconsistent` via Case 1.
-/
theorem example_isConsistent_case1 :
    let p0 : LRALang.Formula (Unit ⊕ Empty) := lraLe (lraConst 0) varX
    let p1 : LRALang.Formula (Unit ⊕ Empty) := lraLt varX (lraConst 10)
    let m : BooleanMooreMachine LRALang Unit Empty alphaIncDec Unit := by
      classical
      exact {
        q0 := ()
        preds := {p0, p1}
        δ := fun _ _ ↦ ()
        o := fun _ _ ↦ false
      }
    ∃ ψs, isConsistent lraSolver m = .inconsistent ψs ∧ ψs ≠ [] := by
  intro p0 p1 m
  have hnot_cons : isConsistent lraSolver m ≠ .consistent := by
    intro h
    rw [isConsistent_eq_consistent_iff] at h
    rcases h with ⟨h1, _⟩
    obtain ⟨r, i, hri⟩ := h1 () .init
    rw [BooleanMooreMachine.realize_stateFormula_iff] at hri
    have hp0 : ¬ p0.Realize (Sum.elim r i) := by
      have := hri ⟨p0, by classical simp [m]⟩
      simpa [m] using this
    have hp1 : ¬ p1.Realize (Sum.elim r i) := by
      have := hri ⟨p1, by classical simp [m]⟩
      simpa [m] using this
    rw [realize_lraLe, realize_lraConst] at hp0
    rw [realize_lraLt, realize_lraConst] at hp1
    simp only [varX, Term.realize, Sum.elim_inl] at hp0 hp1
    linarith
  cases h : isConsistent lraSolver m with
  | consistent => exact absurd h hnot_cons
  | inconsistent ψs =>
    refine ⟨ψs, rfl, ?_⟩
    exact isConsistent_inconsistent_ne_nil lraSolver m h

/-- **Algorithm 1, Case 2 non-vacuity witness (`main.tex:365-369, 613`)**: every state output is
individually satisfiable (`x < 10` and `¬(x < 10)`), but the transition `(false, [x ← x - 1], true)`
is unsatisfiable in `ℚ`, so Algorithm 1 detects Case 2 inconsistency. -/
theorem example_isConsistent_case2 :
    let p : LRALang.Formula (Unit ⊕ Empty) := lraLt varX (lraConst 10)
    let m : BooleanMooreMachine LRALang Unit Empty alphaIncDec Bool := by
      classical
      exact {
        q0 := false
        preds := {p}
        δ := fun q u ↦ if q = false ∧ u = updDec then true else q
        o := fun q _ ↦ !q
      }
    (∀ q, ReachableState m q → ∃ (r : Unit → ℚ) (i : Empty → ℚ),
      (m.stateFormula q).Realize (Sum.elim r i)) ∧
    ∃ ψs, isConsistent lraSolver m = .inconsistent ψs ∧ ψs ≠ [] := by
  intro p m
  have hstates : ∀ q, ReachableState m q → ∃ (r : Unit → ℚ) (i : Empty → ℚ),
      (m.stateFormula q).Realize (Sum.elim r i) := by
    intro q _
    cases q
    · refine ⟨fun _ ↦ 0, fun e ↦ e.elim, (BooleanMooreMachine.realize_stateFormula_iff ..).mpr ?_⟩
      intro ⟨q', hq'⟩
      have hq : q' = p := by classical simpa [m] using hq'
      subst hq
      simp [m, p, realize_lraLt, realize_lraConst, varX, Term.realize]
    · refine ⟨fun _ ↦ 10, fun e ↦ e.elim, (BooleanMooreMachine.realize_stateFormula_iff ..).mpr ?_⟩
      intro ⟨q', hq'⟩
      have hq : q' = p := by classical simpa [m] using hq'
      subst hq
      simp [m, p, realize_lraLt, realize_lraConst, varX, Term.realize]
  refine ⟨hstates, ?_⟩
  have hnot_cons : isConsistent lraSolver m ≠ .consistent := by
    intro h
    rw [isConsistent_eq_consistent_iff] at h
    rcases h with ⟨_, h2⟩
    have htr : ReachableTrans m false updDec true :=
      (reachableTrans_iff ..).mpr ⟨.init, by simp [m]⟩
    obtain ⟨⟨r, i, i', h1, h2'⟩, _⟩ := h2 false updDec true htr
    rw [BooleanMooreMachine.realize_stateFormula_iff] at h1 h2'
    have hp1 := (h1 ⟨p, by classical simp [m]⟩).mpr (by simp [m])
    have hp2 : ¬ p.Realize (Sum.elim (applyUpdate updDec.term r i) i') := by
      have := h2' ⟨p, by classical simp [m]⟩
      simpa [m] using this
    rw [realize_lraLt, realize_lraConst] at hp1 hp2
    simp only [varX, Term.realize, Sum.elim_inl, applyUpdate_apply, updDec, termXPlus,
      realize_lraAdd, realize_lraConst] at hp1 hp2
    linarith
  cases h : isConsistent lraSolver m with
  | consistent => exact absurd h hnot_cons
  | inconsistent ψs => exact ⟨ψs, rfl, isConsistent_inconsistent_ne_nil lraSolver m h⟩

/-- Update alphabet `{x - 1}` over a single register `x` and a single input `i`. -/
noncomputable def alphaDecI : UpdateAlphabet LRALang Unit Unit := by
  classical
  exact { allowed := fun _ ↦ {termXPlus (-1)} }

/-- Decrement update `[x ← x - 1]` in `alphaDecI`. -/
noncomputable def updDecI : UpdateFn alphaDecI :=
  ⟨fun _ ↦ termXPlus (-1), fun _ ↦ by classical simp [alphaDecI]⟩

/-- **Algorithm 1, Case 3 non-vacuity witness with genuine input quantifier elimination
(`main.tex:371-378, 628`)**: over `R = Unit, I = Unit`, state `q = ()` outputs `0 ≤ x ∧ 0 ≤ i` and
self-loops on `[x ← x - 1]`. Both Case 1 (state satisfiable at `x = 1, i = 0`) and Case 2
(transition satisfiable at `x = 1, i = 0, i' = 0`) pass, while Case 3 triggers (at `x = 0, i = 0` no
future input `i'` yields `0 ≤ x - 1`) and `lraSolver` learns a quantifier-free predicate equivalent
to `1 ≤ x ∧ 0 ≤ i`. -/
theorem example_isConsistent_case3 :
    let px : LRALang.Formula (Unit ⊕ Unit) := lraLe (lraConst 0) varX
    let pi : LRALang.Formula (Unit ⊕ Unit) := lraLe (lraConst 0) varI
    let m : BooleanMooreMachine LRALang Unit Unit alphaDecI Unit := by
      classical
      exact {
        q0 := ()
        preds := {px, pi}
        δ := fun _ _ ↦ ()
        o := fun _ _ ↦ true
      }
    (learnedPred lraSolver m () updDecI ()).IsQF ∧
    (learnedPred lraSolver m () updDecI ()).Realize
      (Sum.elim (fun _ ↦ (1 : ℚ)) (fun _ ↦ (0 : ℚ))) ∧
    ¬ (learnedPred lraSolver m () updDecI ()).Realize
      (Sum.elim (fun _ ↦ (0 : ℚ)) (fun _ ↦ (0 : ℚ))) ∧
    ∃ ψs, isConsistent lraSolver m = .inconsistent ψs ∧ ψs ≠ [] := by
  intro px pi m
  have hst_iff : ∀ (r i : Unit → ℚ),
      (m.stateFormula ()).Realize (Sum.elim r i) ↔ 0 ≤ r () ∧ 0 ≤ i () := by
    intro r i
    rw [BooleanMooreMachine.realize_stateFormula_iff]
    constructor
    · intro h
      have h1 := (h ⟨px, by classical simp [m]⟩).mpr (by simp [m])
      have h2 := (h ⟨pi, by classical simp [m]⟩).mpr (by simp [m])
      simp only [px, pi, realize_lraLe, realize_lraConst, varX, varI, Term.realize,
        Sum.elim_inl, Sum.elim_inr] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨hx, hi⟩ ⟨q, hq⟩
      have hmem : q = px ∨ q = pi := by classical simpa [m] using hq
      rcases hmem with rfl | rfl <;>
        simp [m, px, pi, realize_lraLe, realize_lraConst, varX, varI, Term.realize, hx, hi]
  refine ⟨learnedPred_isQF lraSolver m () updDecI (), ?_, ?_, ?_⟩
  · rw [realize_learnedPred_iff]
    refine ⟨fun _ ↦ 0, (hst_iff _ _).mpr ?_, (hst_iff _ _).mpr ⟨by norm_num, le_refl 0⟩⟩
    simp only [applyUpdate_apply, updDecI, termXPlus, realize_lraAdd, realize_lraConst, varX,
      Term.realize, Sum.elim_inl]
    constructor <;> norm_num
  · rw [realize_learnedPred_iff]
    rintro ⟨i', hnext, _⟩
    have h1 := ((hst_iff _ _).mp hnext).1
    simp only [applyUpdate_apply, updDecI, termXPlus, realize_lraAdd, realize_lraConst, varX,
      Term.realize, Sum.elim_inl] at h1
    norm_num at h1
  · have hnot_cons : isConsistent lraSolver m ≠ .consistent := by
      intro h
      rw [isConsistent_eq_consistent_iff] at h
      rcases h with ⟨_, h2⟩
      obtain ⟨_, huniv⟩ := h2 () updDecI () ((reachableTrans_iff ..).mpr ⟨.init, rfl⟩)
      obtain ⟨i', hnext⟩ := huniv (fun _ ↦ 0) (fun _ ↦ 0) ((hst_iff _ _).mpr ⟨le_refl 0, le_refl 0⟩)
      have h1 := ((hst_iff _ _).mp hnext).1
      simp only [applyUpdate_apply, updDecI, termXPlus, realize_lraAdd, realize_lraConst, varX,
        Term.realize, Sum.elim_inl] at h1
      norm_num at h1
    cases h : isConsistent lraSolver m with
    | consistent => exact absurd h hnot_cons
    | inconsistent ψs => exact ⟨ψs, rfl, isConsistent_inconsistent_ne_nil lraSolver m h⟩

/-! ### Multi-Step `SynthExec` Witnesses for Theorems 1 and 2 (`main.tex:659, 681, 716`) -/

/-- Update alphabet `{x + 1}` over a single register `x` with no inputs. -/
noncomputable def alphaIncOnly : UpdateAlphabet LRALang Unit Empty := by
  classical
  exact { allowed := fun _ ↦ {termXPlus 1} }

/-- Increment update `[x ← x + 1]` in `alphaIncOnly`. -/
noncomputable def updIncOnly : UpdateFn alphaIncOnly :=
  ⟨fun _ ↦ termXPlus 1, fun _ ↦ by classical simp [alphaIncOnly]⟩

private theorem updIncOnly_eq (u : UpdateFn alphaIncOnly) : u = updIncOnly := by
  ext r
  cases r
  have hu := u.mem_allowed ()
  simpa [alphaIncOnly, updIncOnly] using hu

/-- **Multi-step Algorithm 2 unrealizability witness & Theorem 1 (`main.tex:659, 716-721`)**: on the
paper's exact unrealizability example `φ := (x = 0) → G([x ← x + 1] ∧ x < 3)`, we exhibit a
multi-step `SynthExec` derivation (first refining a spurious counterstrategy, then terminating with
the consistent 4-state Boolean Moore counterstrategy using learned predicates `x ≥ 1` and `x ≥ 2`)
and apply `synth_unrealizable_sound` to prove that no `TheoryMealyMachine` realizes `φ`. -/
theorem example_synth_unrealizable_witness :
    let pEq0 : LRALang.Formula (Unit ⊕ Empty) := lraEq varX (lraConst 0)
    let pLt3 : LRALang.Formula (Unit ⊕ Empty) := lraLt varX (lraConst 3)
    let φ : TSLFormula LRALang Unit Empty :=
      (TSLFormula.ap pEq0).imp ((TSLFormula.upd () (termXPlus 1)).and (TSLFormula.ap pLt3)).globally
    SynthExec.{0, 0, 0, 0, 0, 0} lraSolver alphaIncOnly φ .unrealizable ∧
      ∀ (Q : Type) (M_T : TheoryMealyMachine LRALang Unit Empty alphaIncOnly Q),
        ¬ M_T.Realizes (T := ℚ) φ := by
  intro pEq0 pLt3 φ
  let pGe1 : LRALang.Formula (Unit ⊕ Empty) := lraLe (lraConst 1) varX
  let pGe2 : LRALang.Formula (Unit ⊕ Empty) := lraLe (lraConst 2) varX
  -- Step 1 spurious counterstrategy (inconsistent state: `x = 0 ∧ ¬(x < 3)`).
  let mSpur : BooleanMooreMachine LRALang Unit Empty alphaIncOnly Unit := by
    classical
    exact {
      q0 := ()
      preds := {pEq0, pLt3}
      δ := fun _ _ ↦ ()
      o := fun _ p ↦ decide (p.1 = pEq0)
    }
  have hp_ne : pLt3 ≠ pEq0 := by
    intro heq
    have h1 := congrArg (fun f : LRALang.Formula (Unit ⊕ Empty) ↦
      f.Realize (Sum.elim (fun _ ↦ (1 : ℚ)) Empty.elim)) heq
    simp only [pLt3, pEq0, realize_lraLt, realize_lraEq, realize_lraConst, varX, Term.realize,
      Sum.elim_inl] at h1
    have : (1 : ℚ) = 0 := h1.mp (by norm_num)
    norm_num at this
  have hSpurCounter : mSpur.RealizesCounterstrategy φ := by
    rw [BooleanMooreMachine.realizesCounterstrategy_iff]
    intro us env henv hsat
    have hraw := (satisfies_propEncode_iff ..).mp hsat |>.2
    simp only [φ, encodeRaw_imp, encodeRaw_globally, encodeRaw_ap, encodeRaw_upd, encodeRaw_and,
      LTLFormula.satisfies_imp_iff, LTLFormula.satisfies_globally_iff, LTLFormula.satisfies_and,
      LTLFormula.satisfies_atom] at hraw
    have h0 : env 0 pEq0 = true := by
      have := henv 0 ⟨pEq0, by classical simp [mSpur]⟩
      simpa [mSpur] using this
    have h0' : env 0 pLt3 = false := by
      have := henv 0 ⟨pLt3, by classical simp [mSpur]⟩
      simpa [mSpur, hp_ne] using this
    have hlt3 := (hraw (by simpa [mkBoolWord_pred] using h0) 0).2
    simp [mkBoolWord_pred, h0'] at hlt3
  have hSpurIncons : ∃ ψs, isConsistent lraSolver mSpur = .inconsistent ψs := by
    have hne : isConsistent lraSolver mSpur ≠ .consistent := by
      intro h
      rw [isConsistent_eq_consistent_iff] at h
      rcases h with ⟨h1, _⟩
      obtain ⟨r, i, hri⟩ := h1 () .init
      rw [BooleanMooreMachine.realize_stateFormula_iff] at hri
      have heq0 := (hri ⟨pEq0, by classical simp [mSpur]⟩).mpr (by simp [mSpur])
      have hnot3 : ¬ pLt3.Realize (Sum.elim r i) := by
        have := hri ⟨pLt3, by classical simp [mSpur]⟩
        simpa [mSpur, hp_ne] using this
      simp only [pEq0, pLt3, realize_lraEq, realize_lraLt, realize_lraConst, varX, Term.realize,
        Sum.elim_inl] at heq0 hnot3
      linarith
    cases h : isConsistent lraSolver mSpur with
    | consistent => exact absurd h hne
    | inconsistent ψs => exact ⟨ψs, rfl⟩
  rcases hSpurIncons with ⟨ψs, hSpurIncons⟩
  -- Step 2 consistent 4-state counterstrategy (`0 -> 1 -> 2 -> 3 -> 3`) using `x ≥ 1, x ≥ 2`.
  let mCons : BooleanMooreMachine LRALang Unit Empty alphaIncOnly (Fin 4) := by
    classical
    exact {
      q0 := 0
      preds := {pEq0, pLt3, pGe1, pGe2}
      δ := fun q _ ↦ match q with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3
      o := fun q p ↦
        if p.1 = pEq0 then decide (q = 0)
        else if p.1 = pLt3 then decide (q.val < 3)
        else if p.1 = pGe1 then decide (1 ≤ q.val)
        else decide (2 ≤ q.val)
    }
  have hpGe1_ne_0 : pGe1 ≠ pEq0 := by
    intro h; have := congrArg (fun f : LRALang.Formula (Unit ⊕ Empty) ↦
      f.Realize (Sum.elim (fun _ ↦ (2 : ℚ)) Empty.elim)) h
    simp only [pGe1, pEq0, realize_lraLe, realize_lraEq, realize_lraConst, varX, Term.realize,
      Sum.elim_inl] at this
    have : (2 : ℚ) = 0 := this.mp (by norm_num); norm_num at this
  have hpGe1_ne_3 : pGe1 ≠ pLt3 := by
    intro h; have := congrArg (fun f : LRALang.Formula (Unit ⊕ Empty) ↦
      f.Realize (Sum.elim (fun _ ↦ (0 : ℚ)) Empty.elim)) h
    simp only [pGe1, pLt3, realize_lraLe, realize_lraLt, realize_lraConst, varX, Term.realize,
      Sum.elim_inl] at this
    have : (1 : ℚ) ≤ 0 := this.mpr (by norm_num); norm_num at this
  have hpGe2_ne_0 : pGe2 ≠ pEq0 := by
    intro h; have := congrArg (fun f : LRALang.Formula (Unit ⊕ Empty) ↦
      f.Realize (Sum.elim (fun _ ↦ (2 : ℚ)) Empty.elim)) h
    simp only [pGe2, pEq0, realize_lraLe, realize_lraEq, realize_lraConst, varX, Term.realize,
      Sum.elim_inl] at this
    have : (2 : ℚ) = 0 := this.mp (by norm_num); norm_num at this
  have hpGe2_ne_3 : pGe2 ≠ pLt3 := by
    intro h; have := congrArg (fun f : LRALang.Formula (Unit ⊕ Empty) ↦
      f.Realize (Sum.elim (fun _ ↦ (0 : ℚ)) Empty.elim)) h
    simp only [pGe2, pLt3, realize_lraLe, realize_lraLt, realize_lraConst, varX, Term.realize,
      Sum.elim_inl] at this
    have : (2 : ℚ) ≤ 0 := this.mpr (by norm_num); norm_num at this
  have hpGe2_ne_1 : pGe2 ≠ pGe1 := by
    intro h; have := congrArg (fun f : LRALang.Formula (Unit ⊕ Empty) ↦
      f.Realize (Sum.elim (fun _ ↦ (1 : ℚ)) Empty.elim)) h
    simp only [pGe2, pGe1, realize_lraLe, realize_lraConst, varX, Term.realize,
      Sum.elim_inl] at this
    have : (2 : ℚ) ≤ 1 := this.mpr (by norm_num); norm_num at this
  have hst_cons : ∀ (q : Fin 4) (x : ℚ),
      (mCons.stateFormula q).Realize (Sum.elim (fun _ ↦ x) Empty.elim) ↔
        match q with
        | 0 => x = 0
        | 1 => 1 ≤ x ∧ x < 2
        | 2 => 2 ≤ x ∧ x < 3
        | 3 => 3 ≤ x := by
    intro q x
    rw [BooleanMooreMachine.realize_stateFormula_iff]
    constructor
    · intro h
      have h0 := h ⟨pEq0, by classical simp [mCons]⟩
      have h3 := h ⟨pLt3, by classical simp [mCons]⟩
      have h1 := h ⟨pGe1, by classical simp [mCons]⟩
      have h2 := h ⟨pGe2, by classical simp [mCons]⟩
      simp only [mCons, hp_ne, hpGe1_ne_0, hpGe1_ne_3, hpGe2_ne_0, hpGe2_ne_3, hpGe2_ne_1,
        ↓reduceIte] at h0 h3 h1 h2
      simp only [pEq0, pLt3, pGe1, pGe2, realize_lraEq, realize_lraLt, realize_lraLe,
        realize_lraConst, varX, Term.realize, Sum.elim_inl] at h0 h3 h1 h2
      fin_cases q
      · exact h0.mpr (by decide)
      · exact ⟨h1.mpr (by decide), by have := mt h2.mp (by decide); linarith⟩
      · exact ⟨h2.mpr (by decide), h3.mpr (by decide)⟩
      · have := mt h3.mp (by decide); linarith
    · intro hx ⟨p, hp⟩
      have hmem : p = pEq0 ∨ p = pLt3 ∨ p = pGe1 ∨ p = pGe2 := by classical simpa [mCons] using hp
      fin_cases q <;>
        rcases hmem with rfl | rfl | rfl | rfl <;>
        simp only [mCons, hp_ne, hpGe1_ne_0, hpGe1_ne_3, hpGe2_ne_0, hpGe2_ne_3, hpGe2_ne_1,
          ↓reduceIte] <;>
        simp only [pEq0, pLt3, pGe1, pGe2, realize_lraEq, realize_lraLt, realize_lraLe,
          realize_lraConst, varX, Term.realize, Sum.elim_inl] at hx ⊢ <;>
        simp <;> linarith
  have hCons : isConsistent lraSolver mCons = .consistent := by
    rw [isConsistent_eq_consistent_iff]
    refine ⟨fun q _ ↦ ?_, fun q₁ u q₂ ht ↦ ?_⟩
    · fin_cases q
      · exact ⟨fun _ ↦ 0, Empty.elim, (hst_cons 0 0).mpr rfl⟩
      · exact ⟨fun _ ↦ 1, Empty.elim, (hst_cons 1 1).mpr ⟨by norm_num, by norm_num⟩⟩
      · exact ⟨fun _ ↦ 2, Empty.elim, (hst_cons 2 2).mpr ⟨by norm_num, by norm_num⟩⟩
      · exact ⟨fun _ ↦ 3, Empty.elim, (hst_cons 3 3).mpr (by norm_num)⟩
    · rcases (reachableTrans_iff ..).mp ht with ⟨_, rfl⟩
      have hu : u = updIncOnly := updIncOnly_eq u
      subst hu
      have hstep : ∀ (r : Unit → ℚ) (i : Empty → ℚ),
          (mCons.stateFormula q₁).Realize (Sum.elim r i) →
          (mCons.stateFormula (mCons.δ q₁ updIncOnly)).Realize
            (Sum.elim (applyUpdate updIncOnly.term r i) Empty.elim) := by
        intro r i hr
        have hi : i = Empty.elim := funext fun e ↦ e.elim
        subst hi
        have hr' : (mCons.stateFormula q₁).Realize (Sum.elim (fun _ ↦ r ()) Empty.elim) := by
          convert hr using 2
        have hval := (hst_cons q₁ (r ())).mp hr'
        have happ : applyUpdate updIncOnly.term r Empty.elim = fun _ ↦ r () + 1 := by
          funext _; simp [applyUpdate_apply, updIncOnly, termXPlus, realize_lraAdd,
            realize_lraConst, varX, Term.realize]
        rw [happ, hst_cons]
        fin_cases q₁ <;> dsimp only [mCons] at hval ⊢ <;>
          (try (constructor <;> linarith)) <;> linarith
      refine ⟨?_, fun r i hr ↦ ⟨Empty.elim, hstep r i hr⟩⟩
      fin_cases q₁
      · exact ⟨fun _ ↦ 0, Empty.elim, Empty.elim, (hst_cons 0 0).mpr rfl,
          hstep (fun _ ↦ 0) Empty.elim ((hst_cons 0 0).mpr rfl)⟩
      · exact ⟨fun _ ↦ 1, Empty.elim, Empty.elim, (hst_cons 1 1).mpr ⟨by norm_num, by norm_num⟩,
          hstep (fun _ ↦ 1) Empty.elim ((hst_cons 1 1).mpr ⟨by norm_num, by norm_num⟩)⟩
      · exact ⟨fun _ ↦ 2, Empty.elim, Empty.elim, (hst_cons 2 2).mpr ⟨by norm_num, by norm_num⟩,
          hstep (fun _ ↦ 2) Empty.elim ((hst_cons 2 2).mpr ⟨by norm_num, by norm_num⟩)⟩
      · exact ⟨fun _ ↦ 3, Empty.elim, Empty.elim, (hst_cons 3 3).mpr (by norm_num),
          hstep (fun _ ↦ 3) Empty.elim ((hst_cons 3 3).mpr (by norm_num))⟩
  have hConsCounter : mCons.RealizesCounterstrategy ((TSLFormula.conj ψs).imp φ) := by
    rw [BooleanMooreMachine.realizesCounterstrategy_iff]
    intro us env henv hsat
    have hraw := (satisfies_propEncode_iff ..).mp hsat |>.2
    rw [encodeRaw_imp, LTLFormula.satisfies_imp_iff] at hraw
    have hunsat_spur : lraSolver.satFormula (mSpur.stateFormula ()) = false := by
      rw [Bool.eq_false_iff, ne_eq, lraSolver.satFormula_eq_true_iff]
      rintro ⟨val, hval⟩
      have hri : (mSpur.stateFormula ()).Realize
          (Sum.elim (val ∘ Sum.inl) (val ∘ Sum.inr)) := by
        simpa [Sum.elim_comp_inl_inr] using hval
      rw [BooleanMooreMachine.realize_stateFormula_iff] at hri
      have heq0 := (hri ⟨pEq0, by classical simp [mSpur]⟩).mpr (by simp [mSpur])
      have hnot3 : ¬ pLt3.Realize (Sum.elim (val ∘ Sum.inl) (val ∘ Sum.inr)) := by
        have := hri ⟨pLt3, by classical simp [mSpur]⟩
        simpa [mSpur, hp_ne] using this
      simp only [pEq0, pLt3, realize_lraEq, realize_lraLt, realize_lraConst, varX,
        Term.realize, Sum.elim_inl] at heq0 hnot3
      linarith
    have hmem_c1 : case1Assumption mSpur () ∈ case1Assumptions lraSolver mSpur :=
      (mem_case1Assumptions_iff lraSolver mSpur _).mpr ⟨(), .init, hunsat_spur, rfl⟩
    have hψs_eq : ψs = case1Assumptions lraSolver mSpur := by
      have hc1_ne : case1Assumptions lraSolver mSpur ≠ [] := fun h ↦ by
        rw [h] at hmem_c1; cases hmem_c1
      have hres := isConsistent_eq_inconsistent_case1 lraSolver mSpur hc1_ne
      rw [hSpurIncons] at hres
      exact ConsistencyResult.inconsistent.inj hres
    have hconj : (encodeRaw (TSLFormula.conj ψs)).Satisfies (mkBoolWord env us) := by
      rw [encodeRaw_conj, LTLFormula.satisfies_conj_iff]
      intro χ hχ
      rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
      rw [hψs_eq, mem_case1Assumptions_iff] at hψ
      rcases hψ with ⟨q, _, _, rfl⟩
      cases q
      rw [case1Assumption_eq, encodeRaw_globally, LTLFormula.satisfies_globally_iff]
      intro k
      rw [encodeRaw_not, LTLFormula.satisfies_not,
        BooleanMooreMachine.encodeRaw_stateTSLFormula_iff]
      intro hall
      have h1 := hall ⟨pEq0, by classical simp [mSpur]⟩
      have h2 := hall ⟨pLt3, by classical simp [mSpur]⟩
      simp only [ωSequence.get_drop, Nat.add_zero, mkBoolWord_pred, mSpur,
        decide_true, hp_ne, decide_false] at h1 h2
      have hm1 := henv k ⟨pEq0, by classical simp [mCons]⟩
      have hm2 := henv k ⟨pLt3, by classical simp [mCons]⟩
      rw [h1] at hm1; rw [h2] at hm2
      generalize hq : mCons.runState us k = q at hm1 hm2
      fin_cases q <;> simp [mCons, hp_ne] at hm1 hm2
    have hφ := hraw hconj
    simp only [φ, encodeRaw_imp, encodeRaw_globally, encodeRaw_ap, encodeRaw_upd, encodeRaw_and,
      LTLFormula.satisfies_imp_iff, LTLFormula.satisfies_globally_iff, LTLFormula.satisfies_and,
      LTLFormula.satisfies_atom, ωSequence.get_drop, Nat.add_zero, mkBoolWord_pred] at hφ
    have h0 : env 0 pEq0 = true := by
      have := henv 0 ⟨pEq0, by classical simp [mCons]⟩
      simpa [mCons] using this
    have h3_state : mCons.runState us 3 = 3 := by
      simp [BooleanMooreMachine.runState_succ, BooleanMooreMachine.runState_zero, mCons]
    have h3 : env 3 pLt3 = false := by
      have := henv 3 ⟨pLt3, by classical simp [mCons]⟩
      simpa [h3_state, mCons, hp_ne] using this
    have hlt3 := (hφ h0 3).2
    rw [h3] at hlt3
    cases hlt3
  have hExec : SynthExec.{0, 0, 0, 0, 0, 0} lraSolver alphaIncOnly φ .unrealizable :=
    .refine mSpur hSpurCounter ψs hSpurIncons (.returnUnrealizable mCons hConsCounter hCons)
  exact ⟨hExec, fun Q M_T ↦ synth_unrealizable_sound hExec M_T⟩

/-- **Multi-step Algorithm 2 realizability witness & Theorem 2 (`main.tex:681-688`)**: on
`φ := (0 ≤ x) → G(0 ≤ x ∧ ([x ← x + 1] ∨ [x ← x - 1]))`, Algorithm 2 first refines a Case-2
spurious counterstrategy (`0 ≤ x` followed by `[x ← x + 1]` transitioning to `¬(0 ≤ x)`) and then
synthesizes a 1-state Boolean Mealy machine always choosing `[x ← x + 1]`. Applying
`synth_realizable_sound` certifies that its concretization `M_T` realizes `φ`. -/
theorem example_synth_realizable_witness :
    let pGe0 : LRALang.Formula (Unit ⊕ Empty) := lraLe (lraConst 0) varX
    let φ : TSLFormula LRALang Unit Empty :=
      (TSLFormula.ap pGe0).imp
        ((TSLFormula.ap pGe0).and
          ((TSLFormula.upd () (termXPlus 1)).or (TSLFormula.upd () (termXPlus (-1))))).globally
    ∃ (M_T : TheoryMealyMachine LRALang Unit Empty alphaIncDec Unit),
      SynthExec.{0, 0, 0, 0, 0, 0} lraSolver alphaIncDec φ (.realizable Unit M_T) ∧
      M_T.Realizes (T := ℚ) φ := by
  intro pGe0 φ
  -- Spurious 2-state counterstrategy: `false` (`0 ≤ x`) -> `true` (`¬(0 ≤ x)`) on any update.
  let mSpur : BooleanMooreMachine LRALang Unit Empty alphaIncDec Bool := by
    classical
    exact {
      q0 := false
      preds := {pGe0}
      δ := fun _ _ ↦ true
      o := fun q _ ↦ !q
    }
  have hSpurCounter : mSpur.RealizesCounterstrategy φ := by
    rw [BooleanMooreMachine.realizesCounterstrategy_iff]
    intro us env henv hsat
    have hraw := (satisfies_propEncode_iff ..).mp hsat |>.2
    simp only [φ, encodeRaw_imp, encodeRaw_globally, encodeRaw_ap, encodeRaw_and,
      LTLFormula.satisfies_imp_iff, LTLFormula.satisfies_globally_iff, LTLFormula.satisfies_and,
      LTLFormula.satisfies_atom, ωSequence.get_drop, Nat.add_zero, mkBoolWord_pred] at hraw
    have h0 : env 0 pGe0 = true := by
      have := henv 0 ⟨pGe0, by classical simp [mSpur]⟩
      simpa [mSpur] using this
    have h1 : env 1 pGe0 = false := by
      have := henv 1 ⟨pGe0, by classical simp [mSpur]⟩
      simpa [BooleanMooreMachine.runState_succ, BooleanMooreMachine.runState_zero, mSpur] using this
    have hge := (hraw h0 1).1
    rw [h1] at hge
    cases hge
  have hstate_sat : ∀ q : Bool, lraSolver.satFormula (mSpur.stateFormula q) = true := by
    intro q
    rw [lraSolver.satFormula_eq_true_iff]
    cases q
    · refine ⟨Sum.elim (fun _ ↦ 0) Empty.elim, ?_⟩
      rw [BooleanMooreMachine.realize_stateFormula_iff]
      intro ⟨p, hp⟩
      have hp' : p = pGe0 := by classical simpa [mSpur] using hp
      subst hp'
      simp [mSpur, pGe0, realize_lraLe, realize_lraConst, varX, Term.realize]
    · refine ⟨Sum.elim (fun _ ↦ -1) Empty.elim, ?_⟩
      rw [BooleanMooreMachine.realize_stateFormula_iff]
      intro ⟨p, hp⟩
      have hp' : p = pGe0 := by classical simpa [mSpur] using hp
      subst hp'
      simp [mSpur, pGe0, realize_lraLe, realize_lraConst, varX, Term.realize]
  have hc1_nil : case1Assumptions lraSolver mSpur = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun ψ hψ ↦ ?_
    rcases (mem_case1Assumptions_iff lraSolver mSpur ψ).mp hψ with ⟨q, _, hq, _⟩
    rw [hstate_sat q] at hq
    cases hq
  have htr_unsat : lraSolver.satFormula (transSatFormula mSpur false updInc true) = false := by
    rw [Bool.eq_false_iff, ne_eq, lraSolver.satFormula_eq_true_iff]
    rintro ⟨val, hval⟩
    let r : Unit → ℚ := fun u ↦ val (Sum.inl (Sum.inl u))
    let i : Empty → ℚ := fun e ↦ val (Sum.inl (Sum.inr e))
    let i' : Empty → ℚ := fun e ↦ val (Sum.inr e)
    have hv : Sum.elim (Sum.elim r i) i' = val := by
      funext x; rcases x with (u | e) | e <;> rfl
    rw [← hv, realize_transSatFormula_iff] at hval
    rcases hval with ⟨h1, h2⟩
    rw [BooleanMooreMachine.realize_stateFormula_iff] at h1 h2
    have hp1 := (h1 ⟨pGe0, by classical simp [mSpur]⟩).mpr (by simp [mSpur])
    have hp2 : ¬ pGe0.Realize (Sum.elim (applyUpdate updInc.term r i) i') := by
      have := h2 ⟨pGe0, by classical simp [mSpur]⟩
      simpa [mSpur] using this
    simp only [pGe0, realize_lraLe, realize_lraConst, varX, Term.realize, Sum.elim_inl,
      applyUpdate_apply, updInc, termXPlus, realize_lraAdd] at hp1 hp2
    linarith
  have hmem_c2 : case2Assumption mSpur false updInc true ∈ case2Assumptions lraSolver mSpur :=
    (mem_case2Assumptions_iff lraSolver mSpur _).mpr ⟨false, updInc, true,
      (reachableTrans_iff ..).mpr ⟨.init, rfl⟩, htr_unsat, rfl⟩
  have hSpurIncons : isConsistent lraSolver mSpur = .inconsistent (case2Assumptions lraSolver mSpur)
      := by
    refine isConsistent_eq_inconsistent_case2 lraSolver mSpur hc1_nil fun h ↦ ?_
    rw [h] at hmem_c2
    cases hmem_c2
  -- 1-state Boolean Mealy machine always choosing `[x ← x + 1]`.
  let mBool : BooleanMealyMachine LRALang Unit Empty alphaIncDec Unit := by
    classical
    exact {
      q0 := ()
      preds := {pGe0}
      δ := fun _ _ ↦ ()
      μ := fun _ _ ↦ updInc
    }
  have hBoolReal : mBool.Realizes (propEncode alphaIncDec
      ((TSLFormula.conj (case2Assumptions lraSolver mSpur)).imp φ)) := by
    rw [BooleanMealyMachine.realizes_iff]
    intro env
    rw [satisfies_propEncode_iff]
    refine ⟨mBool.satisfies_updateMutex_boolWord env, ?_⟩
    rw [encodeRaw_imp, LTLFormula.satisfies_imp_iff]
    intro hAssump
    rw [encodeRaw_conj, LTLFormula.satisfies_conj_iff] at hAssump
    have hStep := hAssump (encodeRaw (case2Assumption mSpur false updInc true))
      (List.mem_map.mpr ⟨_, hmem_c2, rfl⟩)
    simp only [case2Assumption_eq, encodeRaw_globally, encodeRaw_imp, encodeRaw_and, encodeRaw_next,
      encodeRaw_not, LTLFormula.satisfies_globally_iff, LTLFormula.satisfies_imp_iff,
      LTLFormula.satisfies_and, LTLFormula.satisfies_next, LTLFormula.satisfies_not,
      ωSequence.drop_drop, BooleanMooreMachine.encodeRaw_stateTSLFormula_iff] at hStep
    simp only [φ, encodeRaw_imp, encodeRaw_globally, encodeRaw_ap, encodeRaw_and, encodeRaw_or,
      encodeRaw_upd, LTLFormula.satisfies_imp_iff, LTLFormula.satisfies_globally_iff,
      LTLFormula.satisfies_and, LTLFormula.satisfies_or_iff, LTLFormula.satisfies_atom,
      ωSequence.get_drop, Nat.add_zero, BooleanMealyMachine.boolWord_pred,
      BooleanMealyMachine.boolWord_upd_eq_true_iff]
    intro h0 k
    have hge_k : env k pGe0 = true := by
      induction k with
      | zero => exact h0
      | succ k ih =>
        by_contra hne
        have hfalse : env (k + 1) pGe0 = false := Bool.eq_false_iff.mpr hne
        apply hStep k ⟨?_, ?_⟩
        · intro ⟨p, hp⟩
          have hp' : p = pGe0 := by classical simpa [mSpur] using hp
          subst hp'
          simp [mSpur, BooleanMealyMachine.boolWord_pred, hfalse]
        · intro ⟨p, hp⟩
          have hp' : p = pGe0 := by classical simpa [mSpur] using hp
          subst hp'
          simp [mSpur, BooleanMealyMachine.boolWord_pred, ih]
        · have hupd : (encodeRaw (TSLFormula.updateConj updInc.term)).Satisfies
              ((mBool.boolWord env).drop k) := by
            simp only [TSLFormula.updateConj_eq, TSLFormula.updateConjList_eq, encodeRaw_conj,
              LTLFormula.satisfies_conj_iff]
            intro χ hχ
            rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
            rcases List.mem_map.mp hψ with ⟨r, _, rfl⟩
            cases r
            simp [BooleanMealyMachine.boolWord_upd_eq_true_iff, mBool]
          exact hupd
    exact ⟨hge_k, Or.inl (by simp [mBool, updInc])⟩
  have hExec : SynthExec.{0, 0, 0, 0, 0, 0} lraSolver alphaIncDec φ
      (.realizable Unit mBool.toTheoryMealy) :=
    .refine mSpur hSpurCounter _ hSpurIncons
      (.returnRealizable mBool mBool.toTheoryMealy hBoolReal mBool.toTheoryMealy_sim)
  exact ⟨mBool.toTheoryMealy, hExec, synth_realizable_sound hExec⟩

/-! ### Section 4.3 Non-Termination Limitation Examples (`main.tex:755, 763`) -/

/-- **Section 4.3 reachability example (`main.tex:755-757`)**: the specification
`0 ≤ x → (F (x < 0) ∧ G([x ← x + 1] ∨ [x ← x - 1]))` is realized over `ℚ` by the 1-state Theory
Mealy machine always applying `[x ← x - 1]`. -/
theorem example_reachability_realizable :
    let φ : TSLFormula LRALang Unit Empty :=
      (TSLFormula.ap (lraLe (lraConst 0) varX)).imp
        ((TSLFormula.ap (lraLt varX (lraConst 0))).eventually.and
          ((TSLFormula.upd () (termXPlus 1)).or (TSLFormula.upd () (termXPlus (-1)))).globally)
    ∃ M : TheoryMealyMachine LRALang Unit Empty alphaIncDec Unit, M.Realizes (T := ℚ) φ := by
  intro φ
  let M : TheoryMealyMachine LRALang Unit Empty alphaIncDec Unit := {
    q0 := ()
    preds := ∅
    δ := fun _ _ ↦ ()
    μ := fun _ _ ↦ updDec
  }
  refine ⟨M, (TheoryMealyMachine.realizes_iff M φ).mpr fun r0 ins ↦ ?_⟩
  have hrun : ∀ k : ℕ, (M.runCfg r0 ins k).2 () = r0 () - (k : ℚ) := by
    intro k
    induction k with
    | zero => simp [TheoryMealyMachine.runCfg_zero]
    | succ k ih =>
      rw [TheoryMealyMachine.runCfg_succ]
      dsimp only
      rw [applyUpdate_apply]
      have hμ : M.μ (M.runCfg r0 ins k).1 (evalPreds M.preds (M.runCfg r0 ins k).2 (ins k)) =
          updDec := rfl
      rw [hμ]
      simp only [updDec, termXPlus, realize_lraAdd, realize_lraConst, varX, Term.realize,
        Sum.elim_inl, ih, Nat.cast_succ]
      ring
  rw [TSLFormula.satisfies_imp_iff]
  intro _
  rw [TSLFormula.satisfies_and, TSLFormula.satisfies_eventually_iff,
    TSLFormula.satisfies_globally_iff]
  refine ⟨?_, fun k ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (r0 ())
    refine ⟨k, ?_⟩
    simp only [TSLFormula.satisfies_ap, TheoryTrace.drop_states, Nat.add_zero,
      TheoryMealyMachine.trace_states, realize_lraLt, realize_lraConst, varX, Term.realize,
      Sum.elim_inl, hrun k]
    linarith
  · rw [TSLFormula.satisfies_or_iff]
    right
    simp [TheoryTrace.drop_updates, TheoryMealyMachine.trace_updates, M, updDec]

/-- **Section 4.3 bad-lasso example (`main.tex:763-767`)**: the specification
`x = 1 → (F (x = 0) ∧ G [x ← x + 1])` is unrealizable over `ℚ` by any Theory Mealy machine (over
any update alphabet and state space). -/
theorem example_badLasso_unrealizable
    {U : UpdateAlphabet LRALang Unit Empty} {Q : Type*}
    (M : TheoryMealyMachine LRALang Unit Empty U Q) :
    ¬ M.Realizes (T := ℚ)
      ((TSLFormula.ap (lraEq varX (lraConst 1))).imp
        ((TSLFormula.ap (lraEq varX (lraConst 0))).eventually.and
          (TSLFormula.upd () (termXPlus 1)).globally)) := by
  intro hReal
  let ins : ωSequence (Empty → ℚ) := ωSequence.mk fun _ e ↦ e.elim
  have hSat := (TheoryMealyMachine.realizes_iff M _).mp hReal (fun _ ↦ 1) ins
  rw [TSLFormula.satisfies_imp_iff] at hSat
  have hAnd := hSat (by simp [realize_lraEq, realize_lraConst, varX, Term.realize])
  rw [TSLFormula.satisfies_and, TSLFormula.satisfies_eventually_iff,
    TSLFormula.satisfies_globally_iff] at hAnd
  rcases hAnd with ⟨⟨N, hZero⟩, hGlob⟩
  have hState : ∀ k : ℕ, (M.trace (fun _ ↦ 1) ins).states k () = 1 + (k : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hval := congrFun ((M.trace_isValidRun (fun _ ↦ 1) ins).step k) ()
      have hupd : (M.trace (fun _ ↦ 1) ins).updates k () = termXPlus 1 := by
        simpa [TheoryTrace.drop_updates] using hGlob k
      rw [applyUpdate_apply, hupd] at hval
      simp only [termXPlus, realize_lraAdd, realize_lraConst, varX, Term.realize, Sum.elim_inl,
        ih] at hval
      rw [Nat.cast_succ]
      linarith
  simp only [TSLFormula.satisfies_ap, TheoryTrace.drop_states, Nat.add_zero, realize_lraEq,
    realize_lraConst, varX, Term.realize, Sum.elim_inl, hState N] at hZero
  have hnonneg : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
  linarith

/-! ### Formalization Notes Counterexamples (Standard Lean Axioms) -/

/-- Update alphabet `{x, x + 0}` with two syntactically distinct semantically equivalent updates.
-/
noncomputable def alphaIdZero : UpdateAlphabet LRALang Unit Empty := by
  classical
  exact { allowed := fun _ ↦ {varX, termXPlus 0} }

/-- Identity update `[x ← x]` in `alphaIdZero`. -/
noncomputable def updId : UpdateFn alphaIdZero :=
  ⟨fun _ ↦ varX, fun _ ↦ by classical simp [alphaIdZero]⟩

private theorem termXPlus0_ne_varX :
    (termXPlus (I := Empty) 0) ≠ (varX (I := Empty)) :=
  lraAdd_ne_var _ _ _

/-- **Formalization Note 1a (`main.tex:217` vs Lemma 3 / Theorem 2)**: Under literal value-equality
semantics (`ValueRealizes`), Lemma 3 (`boolReal_implies_theoryReal`) fails for formulas with
negated updates when two syntactically distinct update terms evaluate to the same value. For
`U = {x, x + 0}` and `φ = ¬[x ← x + 0]`, the Boolean Mealy machine choosing `[x ← x]` realizes
`propEncode U φ` (and its concretization `M_T` realizes `φ` under update-choice semantics), yet
`M_T` does **not** realize `φ` under `ValueRealizes`. -/
theorem counterexample_valueSemantics_lemma3 :
    let φ : TSLFormula LRALang Unit Empty := (TSLFormula.upd () (termXPlus 0)).not
    ∃ (M_B : BooleanMealyMachine LRALang Unit Empty alphaIdZero Unit),
      M_B.Realizes (propEncode alphaIdZero φ) ∧
      M_B.toTheoryMealy.Realizes (T := ℚ) φ ∧
      ¬ M_B.toTheoryMealy.ValueRealizes (T := ℚ) φ := by
  intro φ
  let M_B : BooleanMealyMachine LRALang Unit Empty alphaIdZero Unit := {
    q0 := ()
    preds := ∅
    δ := fun _ _ ↦ ()
    μ := fun _ _ ↦ updId
  }
  have hRealB : M_B.Realizes (propEncode alphaIdZero φ) := by
    rw [BooleanMealyMachine.realizes_iff]
    intro env
    rw [satisfies_propEncode_iff]
    refine ⟨M_B.satisfies_updateMutex_boolWord env, ?_⟩
    simp [φ, encodeRaw_not, encodeRaw_upd, BooleanMealyMachine.boolWord_upd_eq_true_iff, M_B, updId,
      termXPlus0_ne_varX.symm]
  refine ⟨M_B, hRealB, boolReal_implies_theoryReal hRealB M_B.toTheoryMealy_sim, ?_⟩
  intro hVal
  let ins : ωSequence (Empty → ℚ) := ωSequence.mk fun _ e ↦ e.elim
  have hSat := (TheoryMealyMachine.valueRealizes_iff M_B.toTheoryMealy φ).mp hVal (fun _ ↦ 0) ins
  simp only [φ, TSLFormula.valueSatisfies_not, TSLFormula.valueSatisfies_upd,
    TheoryTrace.toValueTrace_apply, TheoryMealyMachine.trace_states,
    TheoryMealyMachine.runCfg_succ, TheoryMealyMachine.runCfg_zero, applyUpdate_apply,
    M_B.toTheoryMealy_sim.μ_compat, termXPlus, realize_lraAdd, realize_lraConst,
    varX, Term.realize, Sum.elim_inl, add_zero] at hSat
  simp only [M_B, updId, varX, Term.realize, Sum.elim_inl] at hSat
  exact hSat trivial

/-- **Formalization Note 1b (`main.tex:217` vs Theorem 1)**: Under literal value-equality semantics
(`ValueRealizes`), Theorem 1 (`synth_unrealizable_sound`) fails even for positive-update formulas.
For `U = {x, x + 0}` and `φ = [x ← x] ∧ [x ← x + 0]`, Algorithm 2 returns `.unrealizable` (because
`updateMutex` forbids selecting both updates simultaneously), yet the 1-state Theory Mealy machine
choosing `[x ← x]` satisfies `ValueRealizes φ`. -/
theorem counterexample_valueSemantics_theorem1 :
    let φ : TSLFormula LRALang Unit Empty :=
      (TSLFormula.upd () varX).and (TSLFormula.upd () (termXPlus 0))
    SynthExec.{0, 0, 0, 0, 0, 0} lraSolver alphaIdZero φ .unrealizable ∧
    ∃ M_T : TheoryMealyMachine LRALang Unit Empty alphaIdZero Unit,
      M_T.ValueRealizes (T := ℚ) φ := by
  intro φ
  let mCons : BooleanMooreMachine LRALang Unit Empty alphaIdZero Unit := {
    q0 := ()
    preds := ∅
    δ := fun _ _ ↦ ()
    o := fun _ p ↦ False.elim (Finset.notMem_empty p.1 p.2)
  }
  have hCons : isConsistent lraSolver mCons = .consistent := by
    rw [isConsistent_eq_consistent_iff]
    have hst : ∀ (q : Unit) (r : Unit → ℚ) (i : Empty → ℚ),
        (mCons.stateFormula q).Realize (Sum.elim r i) := by
      intro q r i
      rw [BooleanMooreMachine.realize_stateFormula_iff]
      intro ⟨p, hp⟩
      exact False.elim (Finset.notMem_empty p hp)
    exact ⟨fun q _ ↦ ⟨fun _ ↦ 0, Empty.elim, hst q _ _⟩,
      fun q₁ u q₂ _ ↦ ⟨⟨fun _ ↦ 0, Empty.elim, Empty.elim, hst q₁ _ _, hst q₂ _ _⟩,
        fun r i _ ↦ ⟨Empty.elim, hst q₂ _ _⟩⟩⟩
  have hCounter : mCons.RealizesCounterstrategy φ := by
    rw [BooleanMooreMachine.realizesCounterstrategy_iff]
    intro us env _ hsat
    have hraw := (satisfies_propEncode_iff ..).mp hsat |>.2
    simp only [φ, encodeRaw_and, encodeRaw_upd, LTLFormula.satisfies_and,
      LTLFormula.satisfies_atom, mkBoolWord_upd_eq_true_iff] at hraw
    exact termXPlus0_ne_varX (hraw.2.symm.trans hraw.1)
  refine ⟨.returnUnrealizable mCons hCounter hCons, ?_⟩
  let M_T : TheoryMealyMachine LRALang Unit Empty alphaIdZero Unit := {
    q0 := ()
    preds := ∅
    δ := fun _ _ ↦ ()
    μ := fun _ _ ↦ updId
  }
  refine ⟨M_T, (TheoryMealyMachine.valueRealizes_iff M_T φ).mpr fun r0 ins ↦ ?_⟩
  simp [φ, TheoryTrace.toValueTrace_apply, TheoryMealyMachine.trace_states,
    TheoryMealyMachine.runCfg_succ, TheoryMealyMachine.runCfg_zero, applyUpdate_apply, M_T, updId,
    termXPlus, realize_lraAdd, realize_lraConst, varX, Term.realize]

/-- Singleton update alphabet `{x}` over a single register `x` with no inputs. -/
noncomputable def alphaIdOnly : UpdateAlphabet LRALang Unit Empty := by
  classical
  exact { allowed := fun _ ↦ {varX} }

/-- Identity update `[x ← x]` in `alphaIdOnly`. -/
noncomputable def updIdOnly : UpdateFn alphaIdOnly :=
  ⟨fun _ ↦ varX, fun _ ↦ by classical simp [alphaIdOnly]⟩

/-- **Formalization Note 2 (`main.tex:232` vs `main.tex:593, 663`)**: Under the environment-chosen
initial-valuation convention used in Section 4 (`main.tex:593, 663`), `φ := (x = 0) → ⊥` is
certified unrealizable by Algorithm 2 (`SynthExec ... .unrealizable`); however, if a Theory Mealy
machine could fix its own initial register valuation `r₀ () = 1` as written in `main.tex:232`, then
every run starting from `r₀` would satisfy `φ`. -/
theorem counterexample_fixedInit_theorem1 :
    let φ : TSLFormula LRALang Unit Empty := (TSLFormula.ap (lraEq varX (lraConst 0))).imp .bot
    SynthExec.{0, 0, 0, 0, 0, 0} lraSolver alphaIdOnly φ .unrealizable ∧
    ∃ (M_T : TheoryMealyMachine LRALang Unit Empty alphaIdOnly Unit) (r0 : Unit → ℚ),
      ∀ ins : ωSequence (Empty → ℚ), φ.Satisfies (M_T.trace r0 ins) := by
  intro φ
  let p0 : LRALang.Formula (Unit ⊕ Empty) := lraEq varX (lraConst 0)
  let mCons : BooleanMooreMachine LRALang Unit Empty alphaIdOnly Unit := by
    classical
    exact {
      q0 := ()
      preds := {p0}
      δ := fun _ _ ↦ ()
      o := fun _ _ ↦ true
    }
  have hst : ∀ (r : Unit → ℚ) (i : Empty → ℚ),
      (mCons.stateFormula ()).Realize (Sum.elim r i) ↔ r () = 0 := by
    intro r i
    rw [BooleanMooreMachine.realize_stateFormula_iff]
    constructor
    · intro h
      have h0 := (h ⟨p0, by classical simp [mCons]⟩).mpr (by simp [mCons])
      simpa [p0, realize_lraEq, realize_lraConst, varX, Term.realize] using h0
    · intro hr ⟨p, hp⟩
      have hp' : p = p0 := by classical simpa [mCons] using hp
      subst hp'
      simp [mCons, p0, realize_lraEq, realize_lraConst, varX, Term.realize, hr]
  have hCons : isConsistent lraSolver mCons = .consistent := by
    rw [isConsistent_eq_consistent_iff]
    refine ⟨fun q _ ↦ by cases q; exact ⟨fun _ ↦ 0, Empty.elim, (hst _ _).mpr rfl⟩,
      fun q₁ u q₂ _ ↦ ?_⟩
    cases q₁; cases q₂
    have hu : u = updIdOnly := by
      ext r; cases r; simpa [alphaIdOnly, updIdOnly] using u.mem_allowed ()
    subst hu
    have hpres : ∀ (r : Unit → ℚ) (i : Empty → ℚ),
        r () = 0 → applyUpdate updIdOnly.term r i () = 0 := by
      intro r i hr; simpa [applyUpdate_apply, updIdOnly, varX, Term.realize] using hr
    refine ⟨⟨fun _ ↦ 0, Empty.elim, Empty.elim, (hst _ _).mpr rfl,
        (hst _ _).mpr (hpres _ _ rfl)⟩,
      fun r i hr ↦ ⟨Empty.elim, (hst _ _).mpr (hpres r i ((hst r i).mp hr))⟩⟩
  have hCounter : mCons.RealizesCounterstrategy φ := by
    rw [BooleanMooreMachine.realizesCounterstrategy_iff]
    intro us env henv hsat
    have hraw := (satisfies_propEncode_iff ..).mp hsat |>.2
    simp only [φ, encodeRaw_imp, encodeRaw_ap, encodeRaw_bot, LTLFormula.satisfies_imp_iff,
      LTLFormula.satisfies_atom, LTLFormula.satisfies_bot, mkBoolWord_pred] at hraw
    have h0 : env 0 p0 = true := by
      have := henv 0 ⟨p0, by classical simp [mCons]⟩
      simpa [mCons] using this
    exact hraw h0
  refine ⟨.returnUnrealizable mCons hCounter hCons, ?_⟩
  let M_T : TheoryMealyMachine LRALang Unit Empty alphaIdOnly Unit := {
    q0 := ()
    preds := ∅
    δ := fun _ _ ↦ ()
    μ := fun _ _ ↦ updIdOnly
  }
  refine ⟨M_T, fun _ ↦ 1, fun ins ↦ ?_⟩
  rw [TSLFormula.satisfies_imp_iff]
  intro h0
  simp only [TSLFormula.satisfies_ap, TheoryMealyMachine.trace_states,
    TheoryMealyMachine.runCfg_zero, realize_lraEq, realize_lraConst, varX, Term.realize,
    Sum.elim_inl] at h0
  norm_num at h0

/-- **Formalization Note 3 (`main.tex:743`)**: Omitting the temporal `Until` operator from the
disjunction of instruction encodings in `main.tex:743` breaks the halting equivalence: the
non-halting self-looping program `[.jz .r1 0 0]` does not halt, yet the literal formula
`(ic = 0 ∧ r₁ = 0 ∧ r₂ = 0) → ((⋁_l ⟦l : prog[l]⟧) ∧ F(ic = 1))` is realized by a 2-state
`TheoryMealyMachine` that simulates step `0` once and then jumps directly to `ic = 1`. -/
theorem counterexample_theorem3_omitted_until :
    let prog : TwoCounterProg := [.jz .r1 0 0]
    let icEq (n : ℕ) : TSLFormula IntCounterLang (Fin 3) Empty :=
      .ap ((Term.var (Sum.inl (0 : Fin 3))).equal (.func (l := 0) n Fin.elim0))
    let r1Eq (n : ℕ) : TSLFormula IntCounterLang (Fin 3) Empty :=
      .ap ((Term.var (Sum.inl (1 : Fin 3))).equal (.func (l := 0) n Fin.elim0))
    let r2Eq (n : ℕ) : TSLFormula IntCounterLang (Fin 3) Empty :=
      .ap ((Term.var (Sum.inl (2 : Fin 3))).equal (.func (l := 0) n Fin.elim0))
    let literalFormula : TSLFormula IntCounterLang (Fin 3) Empty :=
      ((icEq 0).and ((r1Eq 0).and (r2Eq 0))).imp
        ((TSLFormula.disj [encodeTwoCounterInstr 0 (.jz .r1 0 0)]).and (icEq 1).eventually)
    ¬ prog.Halts ∧
    TSLRealizable.{0, 0, 0, 0, 0, 0} IntCounterLang ℤ literalFormula := by
  intro prog icEq r1Eq r2Eq literalFormula
  constructor
  · rw [TwoCounterProg.halts_iff]
    rintro ⟨r1, r2, hmem⟩
    obtain ⟨hreach, _⟩ := StateTransition.mem_eval.mp hmem
    have hinv : ∀ cfg : TwoCounterCfg,
        StateTransition.Reaches prog.step (0, 0, 0) cfg → cfg = (0, 0, 0) :=
      by
        intro cfg hrc
        induction hrc with
        | refl => rfl
        | tail _ hstep ih =>
          subst ih
          have hget : prog[0]? = some (.jz .r1 0 0) := rfl
          rw [TwoCounterProg.step_eq_of_getElem? hget] at hstep
          injection hstep with h
          simpa using h.symm
    have h0 := hinv _ hreach
    simp [prog] at h0
  · rw [tslRealizable_iff]
    let c0 : IntCounterLang.Term (Fin 3 ⊕ Empty) := .func (l := 0) 0 Fin.elim0
    let c1 : IntCounterLang.Term (Fin 3 ⊕ Empty) := .func (l := 0) 1 Fin.elim0
    let v1 : IntCounterLang.Term (Fin 3 ⊕ Empty) := .var (.inl 1)
    let v2 : IntCounterLang.Term (Fin 3 ⊕ Empty) := .var (.inl 2)
    let U : UpdateAlphabet IntCounterLang (Fin 3) Empty := by
      classical
      exact {
        allowed := fun r ↦
          match r with
          | 0 => {c0, c1}
          | 1 => {v1}
          | 2 => {v2}
      }
    let u0 : UpdateFn U :=
      ⟨fun | 0 => c0 | 1 => v1 | 2 => v2, fun r ↦ by classical fin_cases r <;> simp [U]⟩
    let u1 : UpdateFn U :=
      ⟨fun | 0 => c1 | 1 => v1 | 2 => v2, fun r ↦ by classical fin_cases r <;> simp [U]⟩
    let M : TheoryMealyMachine IntCounterLang (Fin 3) Empty U Bool := {
      q0 := false
      preds := ∅
      δ := fun _ _ ↦ true
      μ := fun q _ ↦ if q then u1 else u0
    }
    refine ⟨U, Bool, inferInstance, M, (TheoryMealyMachine.realizes_iff M _).mpr fun r0 ins ↦ ?_⟩
    rw [TSLFormula.satisfies_imp_iff]
    intro hInit
    simp only [icEq, r1Eq, r2Eq, TSLFormula.satisfies_and, TSLFormula.satisfies_ap,
      TheoryMealyMachine.trace_states, TheoryMealyMachine.runCfg_zero, Formula.realize_equal,
      Term.realize, Sum.elim_inl, IntCounterLang.funMap_const, Nat.cast_zero] at hInit
    rw [TSLFormula.satisfies_and, TSLFormula.satisfies_disj_iff,
      TSLFormula.satisfies_eventually_iff]
    refine ⟨⟨encodeTwoCounterInstr 0 (.jz .r1 0 0), List.mem_singleton_self _, ?_⟩, ?_⟩
    · exact satisfies_encodeTwoCounterInstr_jz_r1_zero 0 0 0 _
        (by simpa [TheoryMealyMachine.trace_states, TheoryMealyMachine.runCfg_zero] using hInit.1)
        (by simpa [TheoryMealyMachine.trace_states, TheoryMealyMachine.runCfg_zero] using hInit.2.1)
        (by simp [TheoryMealyMachine.trace_updates, TheoryMealyMachine.runCfg_zero, M, u0, c0])
        (by simp [TheoryMealyMachine.trace_updates, TheoryMealyMachine.runCfg_zero, M, u0, v1])
        (by simp [TheoryMealyMachine.trace_updates, TheoryMealyMachine.runCfg_zero, M, u0, v2])
    · refine ⟨2, ?_⟩
      simp [icEq, TheoryTrace.drop_states, TheoryMealyMachine.trace_states,
        TheoryMealyMachine.runCfg_succ, TheoryMealyMachine.runCfg_zero, applyUpdate_apply,
        M, u0, u1, c0, c1, v1, v2, Formula.realize_equal, Term.realize,
        IntCounterLang.funMap_const]

end Papers.arxiv_2108_00090

