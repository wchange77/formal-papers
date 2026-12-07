module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, Max von Hippel, Cristina
   Nita-Rotaru, "Automated Channel Fault Analysis with Tofu", arXiv:2605.01721,
   https://arxiv.org/abs/2605.01721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
# Linear Temporal Logic and Büchi Automaton Correspondence

This module formalizes Linear Temporal Logic (LTL) syntax (`def:ltl-syntax`), execution semantics
over infinite words (`def:ltl-sem`), and the effective LTL--Büchi Automaton correspondence with an
explicit `2 ^ |φ|` state bound (`thm:ltl-ba`) from Ginesin, von Hippel, and Nita-Rotaru,
*Automated Channel Fault Analysis with Tofu* (`arXiv:2605.01721`).

## Main definitions

* `Papers.arxiv_2605_01721.LTLFormula`: inductive syntax of LTL formulas over atomic propositions
  `AP`, together with derived connectives `or`, `imp`, `eventually` (`F`), and `always` (`G`).
* `Papers.arxiv_2605_01721.LTLFormula.Sat`: satisfaction relation `σ, i ⊨ φ` over
  `Cslib.ωSequence (Set AP)`.
* `Papers.arxiv_2605_01721.LTLFormula.language`: the `Cslib.ωLanguage (Set AP)` defined by `φ`.
* `Papers.arxiv_2605_01721.ltlToBuchi`: effective Vardi--Wolper breakpoint Büchi automaton
  construction on `Cslib.Automata.NA.Buchi`.

## Main results

* `Papers.arxiv_2605_01721.LTLFormula.sat_always_eventually_iff`: `σ, 0 ⊨ G F φ` iff `φ` holds
  infinitely often along `σ`.
* `Papers.arxiv_2605_01721.language_ltlToBuchi`: exact language equivalence
  `ωAcceptor.language (ltlToBuchi φ) = φ.language` (`thm:ltl-ba`).
* `Papers.arxiv_2605_01721.card_ltlBuchiState_le`: explicit exponential state bound
  `Fintype.card (LTLBuchiState φ) ≤ 2 ^ φ.size` (`thm:ltl-ba`).
* `Papers.arxiv_2605_01721.ltlLanguage_isRegular`: every LTL formula defines an ω-regular
  language in `Cslib.ωLanguage.IsRegular`.
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Filter

/-- Linear Temporal Logic (LTL) formulas over a type `AP` of atomic propositions
(`def:ltl-syntax`). -/
inductive LTLFormula (AP : Type*) where
  /-- Constant truth (`⊤`). -/
  | top
  /-- Atomic proposition `p ∈ AP`. -/
  | atom (p : AP)
  /-- Propositional negation (`¬ φ`). -/
  | neg (φ : LTLFormula AP)
  /-- Propositional conjunction (`φ₁ ∧ φ₂`). -/
  | and (φ₁ φ₂ : LTLFormula AP)
  /-- Next temporal operator (`X φ`). -/
  | next (φ : LTLFormula AP)
  /-- Until temporal operator (`φ₁ U φ₂`). -/
  | until (φ₁ φ₂ : LTLFormula AP)
  deriving DecidableEq, Repr

namespace LTLFormula

variable {AP : Type*}

/-- Derived disjunction `φ₁ ∨ φ₂ ≡ ¬(¬φ₁ ∧ ¬φ₂)`. -/
def or (φ₁ φ₂ : LTLFormula AP) : LTLFormula AP :=
  .neg (.and (.neg φ₁) (.neg φ₂))

/-- Derived implication `φ₁ ⇒ φ₂ ≡ ¬φ₁ ∨ φ₂` (`def:ltl-syntax`). -/
def imp (φ₁ φ₂ : LTLFormula AP) : LTLFormula AP :=
  .or (.neg φ₁) φ₂

/-- Derived eventually operator `F φ ≡ ⊤ U φ` (`def:ltl-syntax`). -/
def eventually (φ : LTLFormula AP) : LTLFormula AP :=
  .until .top φ

/-- Derived always operator `G φ ≡ ¬ F ¬ φ` (`def:ltl-syntax`). -/
def always (φ : LTLFormula AP) : LTLFormula AP :=
  .neg (.eventually (.neg φ))

/-- Syntactic size (number of AST nodes) of an LTL formula. -/
def size : LTLFormula AP → ℕ
  | .top => 1
  | .atom _ => 1
  | .neg φ => 1 + φ.size
  | .and φ₁ φ₂ => 1 + φ₁.size + φ₂.size
  | .next φ => 1 + φ.size
  | .until φ₁ φ₂ => 1 + φ₁.size + φ₂.size

/-- Number of `next` (`X`) operator occurrences in an LTL formula. -/
def numNext : LTLFormula AP → ℕ
  | .top => 0
  | .atom _ => 0
  | .neg φ => φ.numNext
  | .and φ₁ φ₂ => φ₁.numNext + φ₂.numNext
  | .next φ => 1 + φ.numNext
  | .until φ₁ φ₂ => φ₁.numNext + φ₂.numNext

/-- Number of `until` (`U`) operator occurrences in an LTL formula. -/
def numUntil : LTLFormula AP → ℕ
  | .top => 0
  | .atom _ => 0
  | .neg φ => φ.numUntil
  | .and φ₁ φ₂ => φ₁.numUntil + φ₂.numUntil
  | .next φ => φ.numUntil
  | .until φ₁ φ₂ => 1 + φ₁.numUntil + φ₂.numUntil

/-- Every LTL formula has size at least `1 + numNext + 2 * numUntil`. -/
theorem one_add_numNext_add_two_mul_numUntil_le_size (φ : LTLFormula AP) :
    1 + φ.numNext + 2 * φ.numUntil ≤ φ.size := by
  induction φ with
  | top | atom _ => simp [size, numNext, numUntil]
  | neg φ ih => simp only [size, numNext, numUntil]; omega
  | and φ₁ φ₂ ih₁ ih₂ => simp only [size, numNext, numUntil]; omega
  | next φ ih => simp only [size, numNext, numUntil]; omega
  | «until» φ₁ φ₂ ih₁ ih₂ => simp only [size, numNext, numUntil]; omega

/-- Satisfaction relation `σ, i ⊨ φ` for an LTL formula `φ` over an infinite word
`σ : ωSequence (Set AP)` (`def:ltl-sem`). -/
def Sat (σ : ωSequence (Set AP)) : ℕ → LTLFormula AP → Prop
  | _, .top => True
  | i, .atom p => p ∈ σ i
  | i, .neg φ => ¬ Sat σ i φ
  | i, .and φ₁ φ₂ => Sat σ i φ₁ ∧ Sat σ i φ₂
  | i, .next φ => Sat σ (i + 1) φ
  | i, .until φ₁ φ₂ => ∃ j ≥ i, Sat σ j φ₂ ∧ ∀ k, i ≤ k → k < j → Sat σ k φ₁

/-- Word satisfaction `σ ⊨ φ` defined as `σ, 0 ⊨ φ` (`def:ltl-sem`). -/
def ModelsWord (σ : ωSequence (Set AP)) (φ : LTLFormula AP) : Prop :=
  φ.Sat σ 0

/-- The ω-language `L(φ)` of all infinite words satisfying `φ` (`def:ltl-sem`). -/
def language (φ : LTLFormula AP) : ωLanguage (Set AP) :=
  ⟨{σ | φ.ModelsWord σ}⟩

@[simp]
theorem sat_top (σ : ωSequence (Set AP)) (i : ℕ) : Sat σ i .top :=
  trivial

@[simp]
theorem sat_atom_iff (σ : ωSequence (Set AP)) (i : ℕ) (p : AP) :
    Sat σ i (.atom p) ↔ p ∈ σ i :=
  Iff.rfl

@[simp]
theorem sat_neg_iff (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLFormula AP) :
    Sat σ i (.neg φ) ↔ ¬ Sat σ i φ :=
  Iff.rfl

theorem sat_and_iff (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLFormula AP) :
    Sat σ i (.and φ₁ φ₂) ↔ Sat σ i φ₁ ∧ Sat σ i φ₂ :=
  Iff.rfl

@[simp]
theorem sat_next_iff (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLFormula AP) :
    Sat σ i (.next φ) ↔ Sat σ (i + 1) φ :=
  Iff.rfl

theorem sat_until_iff (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLFormula AP) :
    Sat σ i (.until φ₁ φ₂) ↔
      ∃ j ≥ i, Sat σ j φ₂ ∧ ∀ k, i ≤ k → k < j → Sat σ k φ₁ :=
  Iff.rfl

theorem sat_or_iff (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLFormula AP) :
    Sat σ i (.or φ₁ φ₂) ↔ Sat σ i φ₁ ∨ Sat σ i φ₂ := by
  simp only [or, Sat]
  tauto

theorem sat_imp_iff (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLFormula AP) :
    Sat σ i (.imp φ₁ φ₂) ↔ (Sat σ i φ₁ → Sat σ i φ₂) := by
  simp only [imp, sat_or_iff, sat_neg_iff]
  tauto

theorem sat_eventually_iff (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLFormula AP) :
    Sat σ i (.eventually φ) ↔ ∃ j ≥ i, Sat σ j φ := by
  simp [eventually, Sat]

theorem sat_always_iff (σ : ωSequence (Set AP)) (i : ℕ) (φ : LTLFormula AP) :
    Sat σ i (.always φ) ↔ ∀ j ≥ i, Sat σ j φ := by
  simp [always, sat_eventually_iff]

/-- `G F φ` holds at `0` iff `φ` holds at infinitely many positions along `σ`. -/
theorem sat_always_eventually_iff (σ : ωSequence (Set AP)) (φ : LTLFormula AP) :
    Sat σ 0 (.always (.eventually φ)) ↔ ∃ᶠ j in atTop, Sat σ j φ := by
  simp only [sat_always_iff, sat_eventually_iff, Nat.zero_le, forall_true_left,
    Filter.frequently_atTop]

/-- Expansion law for the `until` operator. -/
theorem sat_until_unfold (σ : ωSequence (Set AP)) (i : ℕ) (φ₁ φ₂ : LTLFormula AP) :
    Sat σ i (.until φ₁ φ₂) ↔ Sat σ i φ₂ ∨ (Sat σ i φ₁ ∧ Sat σ (i + 1) (.until φ₁ φ₂)) := by
  constructor
  · rintro ⟨j, hij, hj, hmid⟩
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Or.inl hj
    · refine Or.inr ⟨hmid i le_rfl hlt, j, hlt, hj, fun k hk hkj ↦ hmid k (by omega) hkj⟩
  · rintro (h₂ | ⟨h₁, j, hij, hj, hmid⟩)
    · exact ⟨i, le_rfl, h₂, fun k hk hki ↦ by omega⟩
    · refine ⟨j, by omega, hj, fun k hk hkj ↦ ?_⟩
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact h₁
      · exact hmid k hlt hkj

theorem modelsWord_iff (φ : LTLFormula AP) (σ : ωSequence (Set AP)) :
    φ.ModelsWord σ ↔ φ.Sat σ 0 :=
  Iff.rfl

theorem mem_language_iff (φ : LTLFormula AP) (σ : ωSequence (Set AP)) :
    σ ∈ φ.language ↔ φ.ModelsWord σ :=
  Iff.rfl

@[simp]
theorem language_top : (LTLFormula.top : LTLFormula AP).language = ⊤ := by
  apply ωLanguage.mem_ext
  intro σ
  simp [mem_language_iff, ModelsWord]

theorem language_neg (φ : LTLFormula AP) : φ.neg.language = φ.languageᶜ := by
  apply ωLanguage.mem_ext
  intro σ
  simp [mem_language_iff, ModelsWord, ωLanguage.mem_compl]

theorem language_and (φ₁ φ₂ : LTLFormula AP) :
    (φ₁.and φ₂).language = φ₁.language ⊓ φ₂.language := by
  apply ωLanguage.mem_ext
  intro σ
  simp [mem_language_iff, ModelsWord, Sat]

/-- Atomic propositions occurring in an LTL formula. -/
def atomicProps : LTLFormula AP → Set AP
  | .top => ∅
  | .atom p => {p}
  | .neg φ => φ.atomicProps
  | .and φ₁ φ₂ => φ₁.atomicProps ∪ φ₂.atomicProps
  | .next φ => φ.atomicProps
  | .until φ₁ φ₂ => φ₁.atomicProps ∪ φ₂.atomicProps

/-- Two infinite words agreeing on all atomic propositions occurring in `φ` satisfy the same
truth value for `φ`. -/
theorem sat_congr_on_atomicProps {σ₁ σ₂ : ωSequence (Set AP)} {φ : LTLFormula AP}
    (h : ∀ i, ∀ p ∈ φ.atomicProps, p ∈ σ₁ i ↔ p ∈ σ₂ i) :
    ∀ i, φ.Sat σ₁ i ↔ φ.Sat σ₂ i := by
  induction φ with
  | top => intro _; simp [Sat]
  | atom p => intro i; exact h i p (by simp [atomicProps])
  | neg φ ih =>
    intro i
    simp only [Sat]
    exact not_congr (ih h i)
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro i
    have h₁ : ∀ j, ∀ p ∈ φ₁.atomicProps, p ∈ σ₁ j ↔ p ∈ σ₂ j :=
      fun j p hp ↦ h j p (Or.inl hp)
    have h₂ : ∀ j, ∀ p ∈ φ₂.atomicProps, p ∈ σ₁ j ↔ p ∈ σ₂ j :=
      fun j p hp ↦ h j p (Or.inr hp)
    exact and_congr (ih₁ h₁ i) (ih₂ h₂ i)
  | next φ ih => intro i; exact ih h (i + 1)
  | «until» φ₁ φ₂ ih₁ ih₂ =>
    intro i
    have h₁ : ∀ j, ∀ p ∈ φ₁.atomicProps, p ∈ σ₁ j ↔ p ∈ σ₂ j :=
      fun j p hp ↦ h j p (Or.inl hp)
    have h₂ : ∀ j, ∀ p ∈ φ₂.atomicProps, p ∈ σ₁ j ↔ p ∈ σ₂ j :=
      fun j p hp ↦ h j p (Or.inr hp)
    simp only [Sat]
    constructor
    · rintro ⟨j, hij, hj, hmid⟩
      exact ⟨j, hij, (ih₂ h₂ j).mp hj, fun k hk hkj ↦ (ih₁ h₁ k).mp (hmid k hk hkj)⟩
    · rintro ⟨j, hij, hj, hmid⟩
      exact ⟨j, hij, (ih₂ h₂ j).mpr hj, fun k hk hkj ↦ (ih₁ h₁ k).mpr (hmid k hk hkj)⟩

end LTLFormula

/-! ### Effective LTL--Büchi Automaton Correspondence (`thm:ltl-ba`) -/

section LTLToBuchi

variable {AP : Type*}

/-- State space of the breakpoint Büchi automaton for an LTL formula `φ`:
- `none` is the unique initial state;
- `some (x, t)` records truth obligations `x` for each `X`-subformula and 3-valued breakpoint
  obligations `t` for each `U`-subformula (`0`: false, `1`: true and discharged, `2`: true and
  currently in the breakpoint debt set). -/
abbrev LTLBuchiState (φ : LTLFormula AP) : Type :=
  Option ((Fin φ.numNext → Bool) × (Fin φ.numUntil → Fin 3))

/-- Truth bit encoded by a 3-valued `U`-obligation (`0 ↦ false`, `1, 2 ↦ true`). -/
private def uBit (v : Fin 3) : Bool := decide (v.val ≠ 0)

/-- Breakpoint debt bit encoded by a 3-valued `U`-obligation (`2 ↦ true`, `0, 1 ↦ false`). -/
private def dBit (v : Fin 3) : Bool := decide (v.val = 2)

/-- Extend a finite assignment on `Fin n` to `ℕ` by `false` outside `[0, n)`. -/
private def extBool {n : ℕ} (f : Fin n → Bool) (k : ℕ) : Bool :=
  if h : k < n then f ⟨k, h⟩ else false

private def extU {n : ℕ} (t : Fin n → Fin 3) (k : ℕ) : Bool :=
  if h : k < n then uBit (t ⟨k, h⟩) else false

private def extD {n : ℕ} (t : Fin n → Fin 3) (k : ℕ) : Bool :=
  if h : k < n then dBit (t ⟨k, h⟩) else false

/-- Local one-step evaluation of an LTL subformula at letter `a`, given the next-step truth
predictions `x` (for `X`-nodes) and `u` (for `U`-nodes) indexed from offsets `ox, ou`. -/
private def evalSub (a : Set AP) (x u : ℕ → Bool) : LTLFormula AP → ℕ → ℕ → Prop
  | .top, _, _ => True
  | .atom p, _, _ => p ∈ a
  | .neg ψ, ox, ou => ¬ evalSub a x u ψ ox ou
  | .and ψ₁ ψ₂, ox, ou =>
      evalSub a x u ψ₁ ox ou ∧ evalSub a x u ψ₂ (ox + ψ₁.numNext) (ou + ψ₁.numUntil)
  | .next _, ox, _ => x ox = true
  | .until ψ₁ ψ₂, ox, ou =>
      evalSub a x u ψ₂ (ox + ψ₁.numNext) (ou + 1 + ψ₁.numUntil) ∨
        (evalSub a x u ψ₁ ox (ou + 1) ∧ u ou = true)

/-- Consistency of current-step `X`-obligations `xCur` with local evaluation under `(a, x, u)`. -/
private def nextAgree (a : Set AP) (x u xCur : ℕ → Bool) : LTLFormula AP → ℕ → ℕ → Prop
  | .top, _, _ => True
  | .atom _, _, _ => True
  | .neg ψ, ox, ou => nextAgree a x u xCur ψ ox ou
  | .and ψ₁ ψ₂, ox, ou =>
      nextAgree a x u xCur ψ₁ ox ou ∧
        nextAgree a x u xCur ψ₂ (ox + ψ₁.numNext) (ou + ψ₁.numUntil)
  | .next ψ, ox, ou =>
      (xCur ox = true ↔ evalSub a x u ψ (ox + 1) ou) ∧ nextAgree a x u xCur ψ (ox + 1) ou
  | .until ψ₁ ψ₂, ox, ou =>
      nextAgree a x u xCur ψ₁ ox (ou + 1) ∧
        nextAgree a x u xCur ψ₂ (ox + ψ₁.numNext) (ou + 1 + ψ₁.numUntil)

/-- Consistency of current-step `U`-obligations `uCur` with local evaluation under `(a, x, u)`. -/
private def untilAgree (a : Set AP) (x u uCur : ℕ → Bool) : LTLFormula AP → ℕ → ℕ → Prop
  | .top, _, _ => True
  | .atom _, _, _ => True
  | .neg ψ, ox, ou => untilAgree a x u uCur ψ ox ou
  | .and ψ₁ ψ₂, ox, ou =>
      untilAgree a x u uCur ψ₁ ox ou ∧
        untilAgree a x u uCur ψ₂ (ox + ψ₁.numNext) (ou + ψ₁.numUntil)
  | .next ψ, ox, ou => untilAgree a x u uCur ψ (ox + 1) ou
  | .until ψ₁ ψ₂, ox, ou =>
      (uCur ou = true ↔ evalSub a x u (.until ψ₁ ψ₂) ox ou) ∧
        untilAgree a x u uCur ψ₁ ox (ou + 1) ∧
        untilAgree a x u uCur ψ₂ (ox + ψ₁.numNext) (ou + 1 + ψ₁.numUntil)

/-- Breakpoint debt-set update along all `U`-subformulas of `ψ`. -/
private def debtUpdate (a : Set AP) (x u : ℕ → Bool) (reload : Bool) (dCur dNext : ℕ → Bool) :
    LTLFormula AP → ℕ → ℕ → Prop
  | .top, _, _ => True
  | .atom _, _, _ => True
  | .neg ψ, ox, ou => debtUpdate a x u reload dCur dNext ψ ox ou
  | .and ψ₁ ψ₂, ox, ou =>
      debtUpdate a x u reload dCur dNext ψ₁ ox ou ∧
        debtUpdate a x u reload dCur dNext ψ₂ (ox + ψ₁.numNext) (ou + ψ₁.numUntil)
  | .next ψ, ox, ou => debtUpdate a x u reload dCur dNext ψ (ox + 1) ou
  | .until ψ₁ ψ₂, ox, ou =>
      (dNext ou = true ↔
        if reload then u ou = true
        else dCur ou = true ∧ ¬ evalSub a x u ψ₂ (ox + ψ₁.numNext) (ou + 1 + ψ₁.numUntil)) ∧
        debtUpdate a x u reload dCur dNext ψ₁ ox (ou + 1) ∧
        debtUpdate a x u reload dCur dNext ψ₂ (ox + ψ₁.numNext) (ou + 1 + ψ₁.numUntil)

/-- Transition relation of `ltlToBuchi φ`. -/
private def ltlToBuchiTr (φ : LTLFormula AP) :
    LTLBuchiState φ → Set AP → LTLBuchiState φ → Prop
  | none, a, some (x', t') =>
      evalSub a (extBool x') (extU t') φ 0 0 ∧ ∀ k, dBit (t' k) = false
  | some (x, t), a, some (x', t') =>
      nextAgree a (extBool x') (extU t') (extBool x) φ 0 0 ∧
        untilAgree a (extBool x') (extU t') (extU t) φ 0 0 ∧
        debtUpdate a (extBool x') (extU t') (decide (∀ k, dBit (t k) = false))
          (extD t) (extD t') φ 0 0
  | _, _, none => False

/-- Accepting states of `ltlToBuchi φ`: non-initial states with empty breakpoint debt set. -/
private def ltlToBuchiAccept (φ : LTLFormula AP) : Set (LTLBuchiState φ) :=
  {s | ∃ x t, s = some (x, t) ∧ ∀ k, dBit (t k) = false}

/-- Effective breakpoint Büchi automaton `B_φ` for an LTL formula `φ` over alphabet `Set AP`
(`thm:ltl-ba`). -/
def ltlToBuchi (φ : LTLFormula AP) : NA.Buchi (LTLBuchiState φ) (Set AP) where
  Tr := ltlToBuchiTr φ
  start := {none}
  accept := ltlToBuchiAccept φ

/-- Exact state count of `LTLBuchiState φ`: `1 + 2 ^ numNext * 3 ^ numUntil`. -/
theorem card_ltlBuchiState (φ : LTLFormula AP) :
    Fintype.card (LTLBuchiState φ) = 1 + 2 ^ φ.numNext * 3 ^ φ.numUntil := by
  simp [LTLBuchiState, Fintype.card_option, Fintype.card_prod, Fintype.card_pi, Nat.add_comm]

/-- Exponential state bound `|Q(B_φ)| ≤ 2 ^ |φ|` (`thm:ltl-ba`). -/
theorem card_ltlBuchiState_le (φ : LTLFormula AP) :
    Fintype.card (LTLBuchiState φ) ≤ 2 ^ φ.size := by
  rw [card_ltlBuchiState]
  have hlin := φ.one_add_numNext_add_two_mul_numUntil_le_size
  have h34 : 3 ^ φ.numUntil ≤ 2 ^ (2 * φ.numUntil) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hpos : 1 ≤ 2 ^ φ.numNext * 2 ^ (2 * φ.numUntil) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmul : 2 ^ φ.numNext * 3 ^ φ.numUntil ≤ 2 ^ φ.numNext * 2 ^ (2 * φ.numUntil) :=
    Nat.mul_le_mul_left _ h34
  have hpow : 1 + 2 ^ φ.numNext * 3 ^ φ.numUntil ≤ 2 ^ (1 + φ.numNext + 2 * φ.numUntil) := by
    calc
      1 + 2 ^ φ.numNext * 3 ^ φ.numUntil
          ≤ 2 ^ φ.numNext * 2 ^ (2 * φ.numUntil) + 2 ^ φ.numNext * 2 ^ (2 * φ.numUntil) :=
            Nat.add_le_add hpos hmul
      _ = 2 * (2 ^ φ.numNext * 2 ^ (2 * φ.numUntil)) := by omega
      _ = 2 ^ (1 + φ.numNext + 2 * φ.numUntil) := by
            rw [← pow_add, ← pow_succ']
            congr 1
            omega
  exact hpow.trans (Nat.pow_le_pow_right (by omega) hlin)

/-- Soundness helper: along any accepting run of `ltlToBuchi φ`, `evalSub` coincides with `Sat`
for every subformula. -/
private lemma evalSub_iff_sat_of_run
    {σ : ωSequence (Set AP)} {x u d : ℕ → ℕ → Bool} {reload : ℕ → Bool}
    (hfreq : ∃ᶠ r in atTop, reload r = true)
    (hrel : ∀ r ou, reload r = true → d r ou = false) :
    ∀ (ψ : LTLFormula AP) (ox ou : ℕ),
      (∀ i, nextAgree (σ (i + 1)) (x (i + 1)) (u (i + 1)) (x i) ψ ox ou) →
      (∀ i, untilAgree (σ (i + 1)) (x (i + 1)) (u (i + 1)) (u i) ψ ox ou) →
      (∀ i, debtUpdate (σ (i + 1)) (x (i + 1)) (u (i + 1)) (reload i) (d i) (d (i + 1)) ψ ox ou) →
      ∀ i, evalSub (σ i) (x i) (u i) ψ ox ou ↔ ψ.Sat σ i
  | .top, _, _, _, _, _, _ => by simp [evalSub, LTLFormula.Sat]
  | .atom _, _, _, _, _, _, _ => by simp [evalSub, LTLFormula.Sat]
  | .neg ψ, ox, ou, hn, hu, hd, i => by
    simp only [evalSub, LTLFormula.Sat]
    exact not_congr (evalSub_iff_sat_of_run hfreq hrel ψ ox ou hn hu hd i)
  | .and ψ₁ ψ₂, ox, ou, hn, hu, hd, i => by
    simp only [evalSub, LTLFormula.Sat]
    exact and_congr
      (evalSub_iff_sat_of_run hfreq hrel ψ₁ ox ou (fun k ↦ (hn k).1) (fun k ↦ (hu k).1)
        (fun k ↦ (hd k).1) i)
      (evalSub_iff_sat_of_run hfreq hrel ψ₂ (ox + ψ₁.numNext) (ou + ψ₁.numUntil)
        (fun k ↦ (hn k).2) (fun k ↦ (hu k).2) (fun k ↦ (hd k).2) i)
  | .next ψ, ox, ou, hn, hu, hd, i => by
    simp only [evalSub, LTLFormula.Sat]
    exact (hn i).1.trans (evalSub_iff_sat_of_run hfreq hrel ψ (ox + 1) ou
      (fun k ↦ (hn k).2) hu hd (i + 1))
  | .until ψ₁ ψ₂, ox, ou, hn, hu, hd, i => by
    have ih₁ := evalSub_iff_sat_of_run hfreq hrel ψ₁ ox (ou + 1)
      (fun k ↦ (hn k).1) (fun k ↦ (hu k).2.1) (fun k ↦ (hd k).2.1)
    have ih₂ := evalSub_iff_sat_of_run hfreq hrel ψ₂ (ox + ψ₁.numNext) (ou + 1 + ψ₁.numUntil)
      (fun k ↦ (hn k).2) (fun k ↦ (hu k).2.2) (fun k ↦ (hd k).2.2)
    have hstep : ∀ k, evalSub (σ k) (x k) (u k) (.until ψ₁ ψ₂) ox ou ↔
        ψ₂.Sat σ k ∨ (ψ₁.Sat σ k ∧ evalSub (σ (k + 1)) (x (k + 1)) (u (k + 1))
          (.until ψ₁ ψ₂) ox ou) := by
      intro k
      simp only [evalSub, ih₁ k, ih₂ k, (hu k).1]
    constructor
    · intro heval
      have hex : ∃ j ≥ i, ψ₂.Sat σ j := Classical.byContradiction fun hno ↦ by
        push Not at hno
        have hall : ∀ m, evalSub (σ (i + m)) (x (i + m)) (u (i + m)) (.until ψ₁ ψ₂) ox ou ∧
            u (i + m) ou = true := by
          intro m
          induction m with
          | zero =>
            have h2 : ¬ ψ₂.Sat σ i := hno i le_rfl
            rcases heval with h | ⟨h1, hu0⟩
            · exact (h2 ((ih₂ i).mp h)).elim
            · exact ⟨Or.inr ⟨h1, hu0⟩, hu0⟩
          | succ m ihm =>
            have hev' : evalSub (σ (i + m + 1)) (x (i + m + 1)) (u (i + m + 1))
                (.until ψ₁ ψ₂) ox ou := (hu (i + m)).1.mp ihm.2
            have h2 : ¬ ψ₂.Sat σ (i + m + 1) := hno (i + m + 1) (by omega)
            rcases hev' with h | ⟨h1, hum⟩
            · exact (h2 ((ih₂ (i + m + 1)).mp h)).elim
            · exact ⟨Or.inr ⟨h1, hum⟩, hum⟩
        obtain ⟨r, hri, hreload_r⟩ := Filter.frequently_atTop.mp hfreq i
        have hd_r1 : d (r + 1) ou = true := by
          have hupd := (hd r).1
          simp only [hreload_r, ↓reduceIte] at hupd
          have hu_r1 : u (r + 1) ou = true := by
            have := (hall (r + 1 - i)).2
            rwa [show i + (r + 1 - i) = r + 1 by omega] at this
          exact hupd.mpr hu_r1
        have hstuck : ∀ n, d (r + 1 + n) ou = true := by
          intro n
          induction n with
          | zero => simpa using hd_r1
          | succ n ihn =>
            have hnr : reload (r + 1 + n) = false := Classical.byContradiction fun hr ↦ by
              have hrt : reload (r + 1 + n) = true := Bool.eq_true_of_not_eq_false hr
              have hfalse := hrel (r + 1 + n) ou hrt
              rw [ihn] at hfalse
              exact Bool.false_ne_true hfalse.symm
            have hupd := (hd (r + 1 + n)).1
            rw [hnr] at hupd
            simp only [Bool.false_eq_true, ↓reduceIte] at hupd
            exact hupd.mpr ⟨ihn, fun h2 ↦ hno (r + 1 + n + 1) (by omega) ((ih₂ _).mp h2)⟩
        obtain ⟨r', hr'ge, hreload_r'⟩ := Filter.frequently_atTop.mp hfreq (r + 1)
        have h1 := hrel r' ou hreload_r'
        have h2 := hstuck (r' - (r + 1))
        rw [show r + 1 + (r' - (r + 1)) = r' by omega] at h2
        rw [h2] at h1
        exact Bool.false_ne_true h1.symm
      classical
      let j := Nat.find hex
      have hj_spec : j ≥ i ∧ ψ₂.Sat σ j := Nat.find_spec hex
      have hj_min : ∀ k, i ≤ k → k < j → ¬ ψ₂.Sat σ k :=
        fun k hki hkj h2 ↦ Nat.find_min hex hkj ⟨hki, h2⟩
      refine ⟨j, hj_spec.1, hj_spec.2, ?_⟩
      have hprefix : ∀ m, i + m < j →
          evalSub (σ (i + m)) (x (i + m)) (u (i + m)) (.until ψ₁ ψ₂) ox ou ∧
            ψ₁.Sat σ (i + m) := by
        intro m
        induction m with
        | zero =>
          intro hlt
          rcases (hstep i).mp heval with h | ⟨h1, _⟩
          · exact (hj_min i le_rfl hlt h).elim
          · exact ⟨heval, h1⟩
        | succ m ihm =>
          intro hlt
          have hprev := ihm (by omega)
          have hnext : evalSub (σ (i + m + 1)) (x (i + m + 1)) (u (i + m + 1))
              (.until ψ₁ ψ₂) ox ou := by
            rcases (hstep (i + m)).mp hprev.1 with h | ⟨_, h'⟩
            · exact (hj_min (i + m) (by omega) (by omega) h).elim
            · exact h'
          rcases (hstep (i + m + 1)).mp hnext with h | ⟨h1, _⟩
          · exact (hj_min (i + m + 1) (by omega) hlt h).elim
          · exact ⟨hnext, h1⟩
      intro k hki hkj
      have hk := (hprefix (k - i) (by omega)).2
      rwa [show i + (k - i) = k by omega] at hk
    · rintro ⟨j, hij, hj, hmid⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction m generalizing i with
      | zero => exact (hstep i).mpr (Or.inl hj)
      | succ m ihm =>
        have h1 : ψ₁.Sat σ i := hmid i le_rfl (by omega)
        have htail : evalSub (σ (i + 1)) (x (i + 1)) (u (i + 1)) (.until ψ₁ ψ₂) ox ou :=
          ihm (i + 1) (by omega) (by rwa [show i + 1 + m = i + (m + 1) by omega])
            (fun k hk hkj ↦ hmid k (by omega) (by omega))
        exact (hstep i).mpr (Or.inr ⟨h1, htail⟩)

/-- Subformula indexed by the `k`-th `X`-occurrence in `ψ` (argument of `X`). -/
private def nthNextArg : LTLFormula AP → ℕ → Option (LTLFormula AP)
  | .top, _ => none
  | .atom _, _ => none
  | .neg ψ, k => nthNextArg ψ k
  | .and ψ₁ ψ₂, k =>
      if k < ψ₁.numNext then nthNextArg ψ₁ k else nthNextArg ψ₂ (k - ψ₁.numNext)
  | .next ψ, 0 => some ψ
  | .next ψ, k + 1 => nthNextArg ψ k
  | .until ψ₁ ψ₂, k =>
      if k < ψ₁.numNext then nthNextArg ψ₁ k else nthNextArg ψ₂ (k - ψ₁.numNext)

/-- Subformula indexed by the `k`-th `U`-occurrence in `ψ` (returns `(ψ₁, ψ₂)`). -/
private def nthUntilPair : LTLFormula AP → ℕ → Option (LTLFormula AP × LTLFormula AP)
  | .top, _ => none
  | .atom _, _ => none
  | .neg ψ, k => nthUntilPair ψ k
  | .and ψ₁ ψ₂, k =>
      if k < ψ₁.numUntil then nthUntilPair ψ₁ k else nthUntilPair ψ₂ (k - ψ₁.numUntil)
  | .next ψ, k => nthUntilPair ψ k
  | .until ψ₁ ψ₂, 0 => some (ψ₁, ψ₂)
  | .until ψ₁ ψ₂, k + 1 =>
      if k < ψ₁.numUntil then nthUntilPair ψ₁ k else nthUntilPair ψ₂ (k - ψ₁.numUntil)

/-- Predicate stating that `P` holds at every `X`-occurrence of `ψ` starting at offset `ox`. -/
private def AllNext (P : ℕ → LTLFormula AP → Prop) (ψ : LTLFormula AP) (ox : ℕ) : Prop :=
  ∀ k < ψ.numNext, ∀ χ, nthNextArg ψ k = some χ → P (ox + k) χ

/-- Predicate stating that `P` holds at every `U`-occurrence of `ψ` starting at offset `ou`. -/
private def AllUntil (P : ℕ → LTLFormula AP → LTLFormula AP → Prop)
    (ψ : LTLFormula AP) (ou : ℕ) : Prop :=
  ∀ k < ψ.numUntil, ∀ χ₁ χ₂, nthUntilPair ψ k = some (χ₁, χ₂) → P (ou + k) χ₁ χ₂

private lemma AllNext.and_left {P : ℕ → LTLFormula AP → Prop} {ψ₁ ψ₂ : LTLFormula AP} {ox : ℕ}
    (h : AllNext P (.and ψ₁ ψ₂) ox) : AllNext P ψ₁ ox :=
  fun k hk χ hχ ↦ h k (by simp only [LTLFormula.numNext]; omega) χ (by simp [nthNextArg, hk, hχ])

private lemma AllNext.and_right {P : ℕ → LTLFormula AP → Prop} {ψ₁ ψ₂ : LTLFormula AP} {ox : ℕ}
    (h : AllNext P (.and ψ₁ ψ₂) ox) : AllNext P ψ₂ (ox + ψ₁.numNext) := by
  intro k hk χ hχ
  have := h (ψ₁.numNext + k) (by simp only [LTLFormula.numNext]; omega) χ
    (by simp [nthNextArg, show ¬ (ψ₁.numNext + k < ψ₁.numNext) by omega, hχ])
  rwa [← Nat.add_assoc] at this

private lemma AllNext.next_inner {P : ℕ → LTLFormula AP → Prop} {ψ : LTLFormula AP} {ox : ℕ}
    (h : AllNext P (.next ψ) ox) : AllNext P ψ (ox + 1) := by
  intro k hk χ hχ
  have := h (k + 1) (by simp only [LTLFormula.numNext]; omega) χ (by simp [nthNextArg, hχ])
  rwa [show ox + (k + 1) = ox + 1 + k by omega] at this

private lemma AllNext.until_left {P : ℕ → LTLFormula AP → Prop} {ψ₁ ψ₂ : LTLFormula AP} {ox : ℕ}
    (h : AllNext P (.until ψ₁ ψ₂) ox) : AllNext P ψ₁ ox :=
  fun k hk χ hχ ↦ h k (by simp only [LTLFormula.numNext]; omega) χ (by simp [nthNextArg, hk, hχ])

private lemma AllNext.until_right {P : ℕ → LTLFormula AP → Prop} {ψ₁ ψ₂ : LTLFormula AP} {ox : ℕ}
    (h : AllNext P (.until ψ₁ ψ₂) ox) : AllNext P ψ₂ (ox + ψ₁.numNext) := by
  intro k hk χ hχ
  have := h (ψ₁.numNext + k) (by simp only [LTLFormula.numNext]; omega) χ
    (by simp [nthNextArg, show ¬ (ψ₁.numNext + k < ψ₁.numNext) by omega, hχ])
  rwa [← Nat.add_assoc] at this

private lemma AllUntil.and_left {P : ℕ → LTLFormula AP → LTLFormula AP → Prop}
    {ψ₁ ψ₂ : LTLFormula AP} {ou : ℕ} (h : AllUntil P (.and ψ₁ ψ₂) ou) : AllUntil P ψ₁ ou :=
  fun k hk χ₁ χ₂ hχ ↦
    h k (by simp only [LTLFormula.numUntil]; omega) χ₁ χ₂ (by simp [nthUntilPair, hk, hχ])

private lemma AllUntil.and_right {P : ℕ → LTLFormula AP → LTLFormula AP → Prop}
    {ψ₁ ψ₂ : LTLFormula AP} {ou : ℕ} (h : AllUntil P (.and ψ₁ ψ₂) ou) :
    AllUntil P ψ₂ (ou + ψ₁.numUntil) := by
  intro k hk χ₁ χ₂ hχ
  have := h (ψ₁.numUntil + k) (by simp only [LTLFormula.numUntil]; omega) χ₁ χ₂
    (by simp [nthUntilPair, show ¬ (ψ₁.numUntil + k < ψ₁.numUntil) by omega, hχ])
  rwa [← Nat.add_assoc] at this

private lemma AllUntil.until_left {P : ℕ → LTLFormula AP → LTLFormula AP → Prop}
    {ψ₁ ψ₂ : LTLFormula AP} {ou : ℕ} (h : AllUntil P (.until ψ₁ ψ₂) ou) :
    AllUntil P ψ₁ (ou + 1) := by
  intro k hk χ₁ χ₂ hχ
  have := h (k + 1) (by simp only [LTLFormula.numUntil]; omega) χ₁ χ₂
    (by simp [nthUntilPair, hk, hχ])
  rwa [show ou + (k + 1) = ou + 1 + k by omega] at this

private lemma AllUntil.until_right {P : ℕ → LTLFormula AP → LTLFormula AP → Prop}
    {ψ₁ ψ₂ : LTLFormula AP} {ou : ℕ} (h : AllUntil P (.until ψ₁ ψ₂) ou) :
    AllUntil P ψ₂ (ou + 1 + ψ₁.numUntil) := by
  intro k hk χ₁ χ₂ hχ
  have := h (ψ₁.numUntil + k + 1) (by simp only [LTLFormula.numUntil]; omega) χ₁ χ₂
    (by simp [nthUntilPair, show ¬ (ψ₁.numUntil + k < ψ₁.numUntil) by omega, hχ])
  rwa [show ou + (ψ₁.numUntil + k + 1) = ou + 1 + ψ₁.numUntil + k by omega] at this

private lemma evalSub_eq_sat_of_truth
    {σ : ωSequence (Set AP)} {x u : ℕ → Bool} {i : ℕ} :
    ∀ (ψ : LTLFormula AP) (ox ou : ℕ),
      AllNext (fun idx χ ↦ x idx = true ↔ χ.Sat σ (i + 1)) ψ ox →
      AllUntil (fun idx χ₁ χ₂ ↦ u idx = true ↔ (LTLFormula.until χ₁ χ₂).Sat σ (i + 1)) ψ ou →
      (evalSub (σ i) x u ψ ox ou ↔ ψ.Sat σ i)
  | .top, _, _, _, _ => by simp [evalSub, LTLFormula.Sat]
  | .atom _, _, _, _, _ => by simp [evalSub, LTLFormula.Sat]
  | .neg ψ, ox, ou, hx, hu => by
    simp only [evalSub, LTLFormula.Sat]
    exact not_congr (evalSub_eq_sat_of_truth ψ ox ou hx hu)
  | .and ψ₁ ψ₂, ox, ou, hx, hu =>
    and_congr (evalSub_eq_sat_of_truth ψ₁ ox ou hx.and_left hu.and_left)
      (evalSub_eq_sat_of_truth ψ₂ (ox + ψ₁.numNext) (ou + ψ₁.numUntil) hx.and_right hu.and_right)
  | .next ψ, ox, _, hx, _ => by
    simpa [evalSub, LTLFormula.Sat] using hx 0 (by simp [LTLFormula.numNext]) ψ rfl
  | .until ψ₁ ψ₂, ox, ou, hx, hu => by
    have h0 : u ou = true ↔ (LTLFormula.until ψ₁ ψ₂).Sat σ (i + 1) := by
      simpa using hu 0 (by simp [LTLFormula.numUntil]) ψ₁ ψ₂ rfl
    have ih₁ := evalSub_eq_sat_of_truth ψ₁ ox (ou + 1) hx.until_left hu.until_left
    have ih₂ := evalSub_eq_sat_of_truth ψ₂ (ox + ψ₁.numNext) (ou + 1 + ψ₁.numUntil)
      hx.until_right hu.until_right
    simp only [evalSub, ih₁, ih₂, h0]
    exact (LTLFormula.sat_until_unfold σ i ψ₁ ψ₂).symm

private lemma nextAgree_of_truth
    {σ : ωSequence (Set AP)} {x u xCur : ℕ → Bool} {i : ℕ} :
    ∀ (ψ : LTLFormula AP) (ox ou : ℕ),
      AllNext (fun idx χ ↦ xCur idx = true ↔ χ.Sat σ i) ψ ox →
      AllNext (fun idx χ ↦ x idx = true ↔ χ.Sat σ (i + 1)) ψ ox →
      AllUntil (fun idx χ₁ χ₂ ↦ u idx = true ↔ (LTLFormula.until χ₁ χ₂).Sat σ (i + 1)) ψ ou →
      nextAgree (σ i) x u xCur ψ ox ou
  | .top, _, _, _, _, _ => trivial
  | .atom _, _, _, _, _, _ => trivial
  | .neg ψ, ox, ou, hxc, hx, hu => nextAgree_of_truth ψ ox ou hxc hx hu
  | .and ψ₁ ψ₂, ox, ou, hxc, hx, hu =>
    ⟨nextAgree_of_truth ψ₁ ox ou hxc.and_left hx.and_left hu.and_left,
      nextAgree_of_truth ψ₂ (ox + ψ₁.numNext) (ou + ψ₁.numUntil)
        hxc.and_right hx.and_right hu.and_right⟩
  | .next ψ, ox, ou, hxc, hx, hu => by
    have h0 : xCur ox = true ↔ ψ.Sat σ i := by
      simpa using hxc 0 (by simp [LTLFormula.numNext]) ψ rfl
    exact ⟨h0.trans (evalSub_eq_sat_of_truth ψ (ox + 1) ou hx.next_inner hu).symm,
      nextAgree_of_truth ψ (ox + 1) ou hxc.next_inner hx.next_inner hu⟩
  | .until ψ₁ ψ₂, ox, ou, hxc, hx, hu =>
    ⟨nextAgree_of_truth ψ₁ ox (ou + 1) hxc.until_left hx.until_left hu.until_left,
      nextAgree_of_truth ψ₂ (ox + ψ₁.numNext) (ou + 1 + ψ₁.numUntil)
        hxc.until_right hx.until_right hu.until_right⟩

private lemma untilAgree_of_truth
    {σ : ωSequence (Set AP)} {x u uCur : ℕ → Bool} {i : ℕ} :
    ∀ (ψ : LTLFormula AP) (ox ou : ℕ),
      AllUntil (fun idx χ₁ χ₂ ↦ uCur idx = true ↔ (LTLFormula.until χ₁ χ₂).Sat σ i) ψ ou →
      AllNext (fun idx χ ↦ x idx = true ↔ χ.Sat σ (i + 1)) ψ ox →
      AllUntil (fun idx χ₁ χ₂ ↦ u idx = true ↔ (LTLFormula.until χ₁ χ₂).Sat σ (i + 1)) ψ ou →
      untilAgree (σ i) x u uCur ψ ox ou
  | .top, _, _, _, _, _ => trivial
  | .atom _, _, _, _, _, _ => trivial
  | .neg ψ, ox, ou, huc, hx, hu => untilAgree_of_truth ψ ox ou huc hx hu
  | .and ψ₁ ψ₂, ox, ou, huc, hx, hu =>
    ⟨untilAgree_of_truth ψ₁ ox ou huc.and_left hx.and_left hu.and_left,
      untilAgree_of_truth ψ₂ (ox + ψ₁.numNext) (ou + ψ₁.numUntil)
        huc.and_right hx.and_right hu.and_right⟩
  | .next ψ, ox, ou, huc, hx, hu => untilAgree_of_truth ψ (ox + 1) ou huc hx.next_inner hu
  | .until ψ₁ ψ₂, ox, ou, huc, hx, hu => by
    have h0 : uCur ou = true ↔ (LTLFormula.until ψ₁ ψ₂).Sat σ i := by
      simpa using huc 0 (by simp [LTLFormula.numUntil]) ψ₁ ψ₂ rfl
    exact ⟨h0.trans (evalSub_eq_sat_of_truth (.until ψ₁ ψ₂) ox ou hx hu).symm,
      untilAgree_of_truth ψ₁ ox (ou + 1) huc.until_left hx.until_left hu.until_left,
      untilAgree_of_truth ψ₂ (ox + ψ₁.numNext) (ou + 1 + ψ₁.numUntil)
        huc.until_right hx.until_right hu.until_right⟩

private lemma debtUpdate_of_truth
    {σ : ωSequence (Set AP)} {x u dCur dNext : ℕ → Bool} {reload : Bool} {i : ℕ} :
    ∀ (ψ : LTLFormula AP) (ox ou : ℕ),
      AllNext (fun idx χ ↦ x idx = true ↔ χ.Sat σ (i + 1)) ψ ox →
      AllUntil (fun idx χ₁ χ₂ ↦ u idx = true ↔ (LTLFormula.until χ₁ χ₂).Sat σ (i + 1)) ψ ou →
      AllUntil (fun idx _ χ₂ ↦
        dNext idx = true ↔ if reload then u idx = true else dCur idx = true ∧ ¬ χ₂.Sat σ i) ψ ou →
      debtUpdate (σ i) x u reload dCur dNext ψ ox ou
  | .top, _, _, _, _, _ => trivial
  | .atom _, _, _, _, _, _ => trivial
  | .neg ψ, ox, ou, hx, hu, hd => debtUpdate_of_truth ψ ox ou hx hu hd
  | .and ψ₁ ψ₂, ox, ou, hx, hu, hd =>
    ⟨debtUpdate_of_truth ψ₁ ox ou hx.and_left hu.and_left hd.and_left,
      debtUpdate_of_truth ψ₂ (ox + ψ₁.numNext) (ou + ψ₁.numUntil)
        hx.and_right hu.and_right hd.and_right⟩
  | .next ψ, ox, ou, hx, hu, hd => debtUpdate_of_truth ψ (ox + 1) ou hx.next_inner hu hd
  | .until ψ₁ ψ₂, ox, ou, hx, hu, hd => by
    have hev₂ := evalSub_eq_sat_of_truth ψ₂ (ox + ψ₁.numNext) (ou + 1 + ψ₁.numUntil)
      hx.until_right hu.until_right
    have h0 : dNext ou = true ↔
        if reload then u ou = true else dCur ou = true ∧ ¬ ψ₂.Sat σ i := by
      simpa using hd 0 (by simp [LTLFormula.numUntil]) ψ₁ ψ₂ rfl
    refine ⟨?_, debtUpdate_of_truth ψ₁ ox (ou + 1) hx.until_left hu.until_left hd.until_left,
      debtUpdate_of_truth ψ₂ (ox + ψ₁.numNext) (ou + 1 + ψ₁.numUntil)
        hx.until_right hu.until_right hd.until_right⟩
    rw [h0]
    cases reload <;> simp [hev₂]

/-- Encode a pair of booleans `(uVal, dVal)` (where `dVal → uVal`) as a `Fin 3`. -/
private def mkFin3 (uVal dVal : Bool) : Fin 3 :=
  if uVal then (if dVal then 2 else 1) else 0

private lemma uBit_mkFin3 (uVal dVal : Bool) : uBit (mkFin3 uVal dVal) = uVal := by
  cases uVal <;> cases dVal <;> rfl

private lemma dBit_mkFin3 {uVal dVal : Bool} (h : dVal = true → uVal = true) :
    dBit (mkFin3 uVal dVal) = dVal := by
  cases uVal <;> cases dVal <;> simp_all [mkFin3, dBit]

/-- **Theorem (`thm:ltl-ba`, LTL--BA Correspondence)**: the Büchi automaton `ltlToBuchi φ`
accepts the exact ω-language `φ.language`. -/
theorem language_ltlToBuchi (φ : LTLFormula AP) :
    ωAcceptor.language (ltlToBuchi φ) = φ.language := by
  classical
  apply ωLanguage.mem_ext
  intro σ
  simp only [mem_language, LTLFormula.mem_language_iff, LTLFormula.ModelsWord]
  constructor
  · -- Soundness: accepting run implies `φ.Sat σ 0`
    rintro ⟨ss, hrun, hacc⟩
    have h0 : ss 0 = none := hrun.start
    have hsome : ∀ i, ∃ x t, ss (i + 1) = some (x, t) := by
      intro i
      have htr := hrun.trans i
      cases hs : ss (i + 1) with
      | none =>
        rw [hs] at htr
        cases hprev : ss i with
        | none => rw [hprev] at htr; exact False.elim htr
        | some p => rw [hprev] at htr; exact False.elim htr
      | some p => exact ⟨p.1, p.2, rfl⟩
    let xSeq : ℕ → Fin φ.numNext → Bool := fun i ↦ (hsome i).choose
    let tSeq : ℕ → Fin φ.numUntil → Fin 3 := fun i ↦ (hsome i).choose_spec.choose
    have hss : ∀ i, ss (i + 1) = some (xSeq i, tSeq i) := fun i ↦ (hsome i).choose_spec.choose_spec
    let x : ℕ → ℕ → Bool := fun i ↦ extBool (xSeq i)
    let u : ℕ → ℕ → Bool := fun i ↦ extU (tSeq i)
    let d : ℕ → ℕ → Bool := fun i ↦ extD (tSeq i)
    let reload : ℕ → Bool := fun i ↦ decide (∀ k, dBit (tSeq i k) = false)
    have hfreq : ∃ᶠ r in atTop, reload r = true := by
      rw [Filter.frequently_atTop] at hacc ⊢
      intro n
      obtain ⟨m, hmn, hm⟩ := hacc (n + 1)
      obtain ⟨x', t', hss', hd'⟩ := hm
      refine ⟨m - 1, by omega, ?_⟩
      have hsm : ss (m - 1 + 1) = ss m := by congr 1; omega
      rw [hss (m - 1), hss'] at hsm
      cases hsm
      simp only [reload, decide_eq_true_eq]
      exact hd'
    have hrel : ∀ r ou, reload r = true → d r ou = false := by
      intro r ou hr
      simp only [reload, decide_eq_true_eq] at hr
      simp only [d, extD]
      split_ifs with h
      · exact hr ⟨ou, h⟩
      · rfl
    have hstep_all : ∀ i, nextAgree (σ (i + 1)) (x (i + 1)) (u (i + 1)) (x i) φ 0 0 ∧
        untilAgree (σ (i + 1)) (x (i + 1)) (u (i + 1)) (u i) φ 0 0 ∧
        debtUpdate (σ (i + 1)) (x (i + 1)) (u (i + 1)) (reload i) (d i) (d (i + 1)) φ 0 0 := by
      intro i
      have htr := hrun.trans (i + 1)
      rw [hss i, hss (i + 1)] at htr
      exact htr
    have hmain := evalSub_iff_sat_of_run hfreq hrel φ 0 0
      (fun i ↦ (hstep_all i).1) (fun i ↦ (hstep_all i).2.1) (fun i ↦ (hstep_all i).2.2) 0
    have htr0 := hrun.trans 0
    rw [h0, hss 0] at htr0
    exact hmain.mp htr0.1
  · -- Completeness: `φ.Sat σ 0` implies an accepting run exists
    intro hsat
    let xSeq : ℕ → Fin φ.numNext → Bool := fun i k ↦
      match nthNextArg φ k.val with
      | some χ => decide (χ.Sat σ (i + 1))
      | none => false
    let uSeq : ℕ → Fin φ.numUntil → Bool := fun i k ↦
      match nthUntilPair φ k.val with
      | some (χ₁, χ₂) => decide ((LTLFormula.until χ₁ χ₂).Sat σ (i + 1))
      | none => false
    let rhsHolds : ℕ → Fin φ.numUntil → Bool := fun i k ↦
      match nthUntilPair φ k.val with
      | some (_, χ₂) => decide (χ₂.Sat σ i)
      | none => false
    let allFalse (f : Fin φ.numUntil → Bool) : Bool :=
      (List.finRange φ.numUntil).all fun m ↦ !f m
    have hallFalse_iff : ∀ f, allFalse f = true ↔ ∀ m, f m = false := by
      intro f
      simp [allFalse, List.all_eq_true, List.mem_finRange]
    let dSeq : ℕ → Fin φ.numUntil → Bool := fun i ↦
      Nat.rec (fun _ ↦ false)
        (fun j prev k ↦
          if allFalse prev then uSeq (j + 1) k
          else prev k && !(rhsHolds (j + 1) k)) i
    have hdSeq_succ : ∀ j k, dSeq (j + 1) k =
        if allFalse (dSeq j) then uSeq (j + 1) k
        else dSeq j k && !(rhsHolds (j + 1) k) := fun _ _ ↦ rfl
    have hd_imp_u : ∀ i k, dSeq i k = true → uSeq i k = true := by
      intro i
      induction i with
      | zero => intro k hk; simp [dSeq] at hk
      | succ j ih =>
        intro k hk
        simp only [dSeq] at hk
        split_ifs at hk with hall
        · exact hk
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
          have hu_j : uSeq j k = true := ih k hk.1
          cases hpair : nthUntilPair φ k.val with
          | none => simp [uSeq, hpair] at hu_j
          | some p =>
            rcases p with ⟨χ₁, χ₂⟩
            simp only [uSeq, hpair, decide_eq_true_eq] at hu_j ⊢
            simp only [rhsHolds, hpair, decide_eq_false_iff_not] at hk
            rcases (LTLFormula.sat_until_unfold σ (j + 1) χ₁ χ₂).mp hu_j with h2 | ⟨_, hnext⟩
            · exact (hk.2 h2).elim
            · exact hnext
    let tSeq : ℕ → Fin φ.numUntil → Fin 3 := fun i k ↦ mkFin3 (uSeq i k) (dSeq i k)
    let ss : ωSequence (LTLBuchiState φ) :=
      ⟨fun n ↦ match n with | 0 => none | i + 1 => some (xSeq i, tSeq i)⟩
    have hx_spec : ∀ i, AllNext (fun idx χ ↦ extBool (xSeq i) idx = true ↔ χ.Sat σ (i + 1)) φ 0 :=
      fun i k hk χ hχ ↦ by
        simp only [Nat.zero_add, extBool, hk, ↓reduceDIte, xSeq, hχ, decide_eq_true_eq]
    have hu_spec : ∀ i, AllUntil
        (fun idx χ₁ χ₂ ↦ extU (tSeq i) idx = true ↔ (LTLFormula.until χ₁ χ₂).Sat σ (i + 1)) φ 0 :=
      fun i k hk χ₁ χ₂ hχ ↦ by
        simp only [Nat.zero_add, extU, hk, ↓reduceDIte, tSeq, uBit_mkFin3, uSeq, hχ,
          decide_eq_true_eq]
    have hd_spec : ∀ i, AllUntil (fun idx _ χ₂ ↦
        extD (tSeq (i + 1)) idx = true ↔
          if decide (∀ m, dBit (tSeq i m) = false) then extU (tSeq (i + 1)) idx = true
          else extD (tSeq i) idx = true ∧ ¬ χ₂.Sat σ (i + 1)) φ 0 := by
      intro i k hk χ₁ χ₂ hχ
      have hdb : ∀ m, dBit (tSeq i m) = dSeq i m := fun m ↦ dBit_mkFin3 (hd_imp_u i m)
      have hdb1 : dBit (tSeq (i + 1) ⟨k, hk⟩) = dSeq (i + 1) ⟨k, hk⟩ :=
        dBit_mkFin3 (hd_imp_u (i + 1) ⟨k, hk⟩)
      have hall_iff : (∀ m, dBit (tSeq i m) = false) ↔ (∀ m, dSeq i m = false) :=
        forall_congr' fun m ↦ by rw [hdb m]
      simp only [Nat.zero_add, extD, extU, hk, ↓reduceDIte, hdb, hdb1]
      change dSeq (i + 1) ⟨k, hk⟩ = true ↔ _
      cases haf : allFalse (dSeq i) with
      | true =>
        have hall : ∀ m, dSeq i m = false := (hallFalse_iff (dSeq i)).mp haf
        have hstep : dSeq (i + 1) ⟨k, hk⟩ = uSeq (i + 1) ⟨k, hk⟩ := by
          rw [hdSeq_succ, haf]; rfl
        have hdec : decide (∀ m, dBit (tSeq i m) = false) = true :=
          decide_eq_true (hall_iff.mpr hall)
        rw [hdec, hstep]
        simp [tSeq, uBit_mkFin3]
      | false =>
        have hall : ¬ ∀ m, dSeq i m = false := fun h ↦ by
          have := (hallFalse_iff (dSeq i)).mpr h
          rw [haf] at this
          exact Bool.false_ne_true this
        have hstep : dSeq (i + 1) ⟨k, hk⟩ =
            (dSeq i ⟨k, hk⟩ && !(rhsHolds (i + 1) ⟨k, hk⟩)) := by
          rw [hdSeq_succ, haf]; rfl
        have hdec : decide (∀ m, dBit (tSeq i m) = false) = false :=
          decide_eq_false (fun h ↦ hall (hall_iff.mp h))
        rw [hdec]
        simp [hstep, rhsHolds, hχ]
    refine ⟨ss, ⟨rfl, ?_⟩, ?_⟩
    · intro n
      cases n with
      | zero =>
        change evalSub (σ 0) (extBool (xSeq 0)) (extU (tSeq 0)) φ 0 0 ∧
          ∀ k, dBit (tSeq 0 k) = false
        refine ⟨(evalSub_eq_sat_of_truth φ 0 0 (hx_spec 0) (hu_spec 0)).mpr hsat, fun k ↦ ?_⟩
        rw [dBit_mkFin3 (hd_imp_u 0 k)]
        rfl
      | succ i =>
        change nextAgree (σ (i + 1)) (extBool (xSeq (i + 1))) (extU (tSeq (i + 1)))
            (extBool (xSeq i)) φ 0 0 ∧
          untilAgree (σ (i + 1)) (extBool (xSeq (i + 1))) (extU (tSeq (i + 1)))
            (extU (tSeq i)) φ 0 0 ∧
          debtUpdate (σ (i + 1)) (extBool (xSeq (i + 1))) (extU (tSeq (i + 1)))
            (decide (∀ k, dBit (tSeq i k) = false)) (extD (tSeq i)) (extD (tSeq (i + 1))) φ 0 0
        exact ⟨nextAgree_of_truth φ 0 0 (hx_spec i) (hx_spec (i + 1)) (hu_spec (i + 1)),
          untilAgree_of_truth φ 0 0 (hu_spec i) (hx_spec (i + 1)) (hu_spec (i + 1)),
          debtUpdate_of_truth φ 0 0 (hx_spec (i + 1)) (hu_spec (i + 1)) (hd_spec i)⟩
    · rw [Filter.frequently_atTop]
      intro N
      have hclear : ∃ m ≥ N, ∀ k, dSeq m k = false := Classical.byContradiction fun hnever ↦ by
        push Not at hnever
        have hex_wit : ∀ k : Fin φ.numUntil, dSeq N k = true →
            ∃ j ≥ N + 1, rhsHolds j k = true := by
          intro k hk
          have huN : uSeq N k = true := hd_imp_u N k hk
          cases hpair : nthUntilPair φ k.val with
          | none => simp [uSeq, hpair] at huN
          | some p =>
            rcases p with ⟨χ₁, χ₂⟩
            simp only [uSeq, hpair, decide_eq_true_eq] at huN
            obtain ⟨j, hjge, hj2, _⟩ := huN
            exact ⟨j, hjge, by simp [rhsHolds, hpair, hj2]⟩
        let wit : Fin φ.numUntil → ℕ := fun k ↦
          if h : dSeq N k = true then (hex_wit k h).choose else N + 1
        let M' := max (Finset.univ.sup wit) N
        have hdrop : ∀ t k, N ≤ t → dSeq t k = false → ∀ r, dSeq (t + r) k = false := by
          intro t k hNt hdt r
          induction r with
          | zero => simpa using hdt
          | succ r ihr =>
            have hnotall : allFalse (dSeq (t + r)) = false :=
              Bool.eq_false_iff.mpr fun h ↦ by
                obtain ⟨k₀, hk₀⟩ := hnever (t + r) (by omega)
                exact hk₀ ((hallFalse_iff _).mp h k₀)
            rw [Nat.add_succ, hdSeq_succ, hnotall]
            simp [ihr]
        have hall_false : ∀ k, dSeq M' k = false := by
          intro k
          cases hdk : dSeq N k with
          | false =>
            have := hdrop N k le_rfl hdk (M' - N)
            rwa [show N + (M' - N) = M' by omega] at this
          | true =>
            have hwit_spec := (hex_wit k hdk).choose_spec
            let j := (hex_wit k hdk).choose
            have hj_ge : j ≥ N + 1 := hwit_spec.1
            have hj_rhs : rhsHolds j k = true := hwit_spec.2
            have hj_le_M' : j ≤ M' := by
              have hle : wit k ≤ Finset.univ.sup wit := Finset.le_sup (f := wit) (Finset.mem_univ k)
              exact (by simpa [wit, hdk, j] using hle : j ≤ Finset.univ.sup wit).trans
                (le_max_left _ _)
            have hdj : dSeq j k = false := by
              have hnotall : allFalse (dSeq (j - 1)) = false :=
                Bool.eq_false_iff.mpr fun h ↦ by
                  obtain ⟨k₀, hk₀⟩ := hnever (j - 1) (by omega)
                  exact hk₀ ((hallFalse_iff _).mp h k₀)
              have hjm : j = (j - 1) + 1 := by omega
              rw [hjm, hdSeq_succ, hnotall, ← hjm, hj_rhs]
              simp
            have := hdrop j k (by omega) hdj (M' - j)
            rwa [show j + (M' - j) = M' by omega] at this
        obtain ⟨k₀, hk₀⟩ := hnever M' (le_max_right _ _)
        exact hk₀ (hall_false k₀)
      obtain ⟨m, hmN, hm⟩ := hclear
      refine ⟨m + 1, by omega, xSeq m, tSeq m, rfl, fun k ↦ ?_⟩
      rw [dBit_mkFin3 (hd_imp_u m k)]
      exact hm k

/-- Every LTL formula defines an ω-regular language (`Cslib.ωLanguage.IsRegular`). -/
theorem ltlLanguage_isRegular (φ : LTLFormula AP) : φ.language.IsRegular :=
  ⟨LTLBuchiState φ, inferInstance, ltlToBuchi φ, language_ltlToBuchi φ⟩

end LTLToBuchi

end Papers.arxiv_2605_01721
