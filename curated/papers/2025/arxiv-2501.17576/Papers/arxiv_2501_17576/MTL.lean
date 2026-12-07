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

public import Papers.arxiv_2501_17576.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Metric Temporal Logic (MTL) to 1-ATA Construction

This module formalizes Section 3 and Appendix A of Patricia Bouyer, B Srivathsan, and Vaishnavi
Vishwanath, *"Model-checking real-time systems: revisiting the alternating automaton route"*
(`arXiv:2501.17576`):

* Syntax and timed-word semantics of MTL in negation normal form and the one-sided MTL fragment
  (`main.tex:260-274, 322-327`).
* The modified MTL-to-1-ATA construction `𝒜'_φ` using clock deactivation on pure LTL subformulas
  (`main.tex:293-303, 1325-1363`), both with pure-LTL deactivation on `X_{[0,∞)}` (matching
  Section 3 and the proof of Lemma 3.2 at `main.tex:1400`) and the literal Appendix A clause
  (`main.tex:1346`).
* **Lemma 3.1 (`lem:constcorr`)**: `L(φ) = L(𝒜'_φ)` (`mtlToATA_lang_eq` and
  `mtlToATALiteral_lang_eq`). Bounded width (**Lemma 3.2**) is proved in
  `Papers.arxiv_2501_17576.MTLWidth`.
-/

public section

namespace Papers.arxiv_2501_17576

/-! ### MTL Syntax, Semantics, Pure LTL, and One-Sided MTL -/

/-- Metric Temporal Logic (MTL) formulas in negation normal form over alphabet `α`
(`main.tex:260`). -/
inductive MTLFormula (α : Type*) : Type _
  /-- Positive atomic letter `a`. -/
  | atom (a : α)
  /-- Negated atomic letter `¬a`. -/
  | negAtom (a : α)
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : MTLFormula α)
  /-- Disjunction `φ₁ ∨ φ₂`. -/
  | or (φ₁ φ₂ : MTLFormula α)
  /-- Timed next `X_I φ`. -/
  | next (I : Interval) (φ : MTLFormula α)
  /-- Timed until `φ₁ U_I φ₂`. -/
  | untilOp (I : Interval) (φ₁ φ₂ : MTLFormula α)
  deriving DecidableEq

namespace MTLFormula

variable {α : Type*}

/-- Whether `φ` is a purely LTL formula (all temporal intervals are unconstrained `[0, ∞)`). -/
def isPureLTL : MTLFormula α → Bool
  | atom _ => true
  | negAtom _ => true
  | and φ₁ φ₂ => φ₁.isPureLTL && φ₂.isPureLTL
  | or φ₁ φ₂ => φ₁.isPureLTL && φ₂.isPureLTL
  | next I φ => (I == Interval.univ) && φ.isPureLTL
  | untilOp I φ₁ φ₂ => (I == Interval.univ) && φ₁.isPureLTL && φ₂.isPureLTL

@[simp] theorem isPureLTL_atom (a : α) : (atom a).isPureLTL = true := by rfl
@[simp] theorem isPureLTL_negAtom (a : α) : (negAtom a).isPureLTL = true := by rfl
@[simp] theorem isPureLTL_and (φ₁ φ₂ : MTLFormula α) :
    (and φ₁ φ₂).isPureLTL = (φ₁.isPureLTL && φ₂.isPureLTL) := by rfl
@[simp] theorem isPureLTL_or (φ₁ φ₂ : MTLFormula α) :
    (or φ₁ φ₂).isPureLTL = (φ₁.isPureLTL && φ₂.isPureLTL) := by rfl
@[simp] theorem isPureLTL_next (I : Interval) (φ : MTLFormula α) :
    (next I φ).isPureLTL = ((I == Interval.univ) && φ.isPureLTL) := by rfl
@[simp] theorem isPureLTL_untilOp (I : Interval) (φ₁ φ₂ : MTLFormula α) :
    (untilOp I φ₁ φ₂).isPureLTL = ((I == Interval.univ) && φ₁.isPureLTL && φ₂.isPureLTL) := by rfl

/-- One-sided MTL fragment (`main.tex:322-327`): in every `ψ U_I φ`, the left argument `ψ` is a
pure LTL formula. -/
def IsOneSided : MTLFormula α → Prop
  | atom _ => True
  | negAtom _ => True
  | and φ₁ φ₂ => φ₁.IsOneSided ∧ φ₂.IsOneSided
  | or φ₁ φ₂ => φ₁.IsOneSided ∧ φ₂.IsOneSided
  | next _ φ => φ.IsOneSided
  | untilOp _ φ₁ φ₂ => φ₁.isPureLTL = true ∧ φ₂.IsOneSided

@[simp] theorem isOneSided_atom (a : α) : (atom a).IsOneSided := by trivial
@[simp] theorem isOneSided_negAtom (a : α) : (negAtom a).IsOneSided := by trivial
@[simp] theorem isOneSided_and_iff (φ₁ φ₂ : MTLFormula α) :
    (and φ₁ φ₂).IsOneSided ↔ φ₁.IsOneSided ∧ φ₂.IsOneSided := by rfl
@[simp] theorem isOneSided_or_iff (φ₁ φ₂ : MTLFormula α) :
    (or φ₁ φ₂).IsOneSided ↔ φ₁.IsOneSided ∧ φ₂.IsOneSided := by rfl
@[simp] theorem isOneSided_next_iff (I : Interval) (φ : MTLFormula α) :
    (next I φ).IsOneSided ↔ φ.IsOneSided := by rfl
@[simp] theorem isOneSided_untilOp_iff (I : Interval) (φ₁ φ₂ : MTLFormula α) :
    (untilOp I φ₁ φ₂).IsOneSided ↔ φ₁.isPureLTL = true ∧ φ₂.IsOneSided := by rfl

theorem isOneSided_of_isPureLTL {φ : MTLFormula α} (h : φ.isPureLTL = true) : φ.IsOneSided := by
  induction φ with
  | atom _ => trivial
  | negAtom _ => trivial
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [isPureLTL, Bool.and_eq_true] at h
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [isPureLTL, Bool.and_eq_true] at h
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | next I φ ih =>
    simp only [isPureLTL, Bool.and_eq_true] at h
    exact ih h.2
  | untilOp I φ₁ φ₂ ih₁ ih₂ =>
    simp only [isPureLTL, Bool.and_eq_true] at h
    exact ⟨h.1.2, ih₂ h.2⟩

/-- Elapsed delay between 0-based positions `i` and `k` (`i ≤ k < w.length`) in a timed word `w`,
equal to `∑_{c = i+1}^{k} d_c`. -/
def elapsedDelay (w : TimedWord α) (i k : ℕ) : NNReal :=
  (((w.drop (i + 1)).take (k - i)).map Prod.fst).sum

/-- Prefix timestamp `∑_{c = 0}^{k} d_c` at 0-based position `k`. -/
def prefixTime (w : TimedWord α) (k : ℕ) : NNReal :=
  ((w.take (k + 1)).map Prod.fst).sum

theorem prefixTime_eq_add_elapsedDelay (w : TimedWord α) {i k : ℕ} (hik : i ≤ k) :
    prefixTime w k = prefixTime w i + elapsedDelay w i k := by
  unfold prefixTime elapsedDelay
  have htake : w.take (k + 1) = w.take (i + 1) ++ (w.drop (i + 1)).take (k - i) := by
    have hsplit := List.take_add (l := w) (i := i + 1) (j := k - i)
    have hidx : i + 1 + (k - i) = k + 1 := by omega
    rw [hidx] at hsplit
    exact hsplit
  rw [htake, List.map_append, List.sum_append]

/-- Satisfaction `(w, i) ⊨ φ` at 0-based position `i` of a timed word `w` (`main.tex:260-273`). -/
def Sat (w : TimedWord α) : ℕ → MTLFormula α → Prop
  | i, atom a => ∃ hi : i < w.length, w[i].2 = a
  | i, negAtom a => ∃ hi : i < w.length, w[i].2 ≠ a
  | i, and φ₁ φ₂ => Sat w i φ₁ ∧ Sat w i φ₂
  | i, or φ₁ φ₂ => Sat w i φ₁ ∨ Sat w i φ₂
  | i, next I φ =>
    ∃ hi : i + 1 < w.length, I.mem (w[i + 1].1 : ℝ) ∧ Sat w (i + 1) φ
  | i, untilOp I φ₁ φ₂ =>
    ∃ k, i ≤ k ∧ k < w.length ∧ I.mem (elapsedDelay w i k : ℝ) ∧
      Sat w k φ₂ ∧ ∀ j, i ≤ j → j < k → Sat w j φ₁

/-- Language `L(φ)` of timed words satisfying `φ` at the first position (`main.tex:274`). -/
def Lang (φ : MTLFormula α) : Set (TimedWord α) :=
  {w | Sat w 0 φ}

@[simp] theorem mem_lang_iff (φ : MTLFormula α) (w : TimedWord α) :
    w ∈ φ.Lang ↔ Sat w 0 φ := by rfl

theorem sat_atom_iff (w : TimedWord α) (i : ℕ) (a : α) :
    Sat w i (atom a) ↔ ∃ hi : i < w.length, w[i].2 = a := by rfl

theorem sat_negAtom_iff (w : TimedWord α) (i : ℕ) (a : α) :
    Sat w i (negAtom a) ↔ ∃ hi : i < w.length, w[i].2 ≠ a := by rfl

@[simp] theorem sat_and_iff (w : TimedWord α) (i : ℕ) (φ₁ φ₂ : MTLFormula α) :
    Sat w i (and φ₁ φ₂) ↔ Sat w i φ₁ ∧ Sat w i φ₂ := by rfl

@[simp] theorem sat_or_iff (w : TimedWord α) (i : ℕ) (φ₁ φ₂ : MTLFormula α) :
    Sat w i (or φ₁ φ₂) ↔ Sat w i φ₁ ∨ Sat w i φ₂ := by rfl

theorem sat_next_iff (w : TimedWord α) (i : ℕ) (I : Interval) (φ : MTLFormula α) :
    Sat w i (next I φ) ↔ ∃ hi : i + 1 < w.length, I.mem (w[i + 1].1 : ℝ) ∧ Sat w (i + 1) φ := by
  rfl

theorem sat_untilOp_iff (w : TimedWord α) (i : ℕ) (I : Interval) (φ₁ φ₂ : MTLFormula α) :
    Sat w i (untilOp I φ₁ φ₂) ↔
      ∃ k, i ≤ k ∧ k < w.length ∧ I.mem (elapsedDelay w i k : ℝ) ∧
        Sat w k φ₂ ∧ ∀ j, i ≤ j → j < k → Sat w j φ₁ := by
  rfl

theorem elapsedDelay_eq_sum (w : TimedWord α) (i k : ℕ) :
    elapsedDelay w i k = (((w.drop (i + 1)).take (k - i)).map Prod.fst).sum := by rfl

theorem sat_lt_length {w : TimedWord α} {i : ℕ} {φ : MTLFormula α} (h : Sat w i φ) :
    i < w.length := by
  induction φ generalizing i with
  | atom _ => exact h.1
  | negAtom _ => exact h.1
  | and _ _ ih₁ _ => exact ih₁ h.1
  | or _ _ ih₁ ih₂ => exact h.elim ih₁ ih₂
  | next _ _ _ =>
    rcases h with ⟨hi, _, _⟩
    omega
  | untilOp _ _ _ _ _ =>
    rcases h with ⟨k, hik, hk, _, _, _⟩
    omega

theorem sat_nil_false (i : ℕ) (φ : MTLFormula α) : ¬ Sat ([] : TimedWord α) i φ := by
  intro h
  have := sat_lt_length h
  simp at this

theorem elapsedDelay_drop (w : TimedWord α) (m i k : ℕ) :
    elapsedDelay (w.drop m) i k = elapsedDelay w (m + i) (m + k) := by
  unfold elapsedDelay
  rw [List.drop_drop]
  have h1 : m + (i + 1) = m + i + 1 := by omega
  have h2 : m + k - (m + i) = k - i := by omega
  rw [h1, h2]

theorem sat_drop_iff (w : TimedWord α) (m i : ℕ) (φ : MTLFormula α) :
    Sat (w.drop m) i φ ↔ Sat w (m + i) φ := by
  induction φ generalizing i with
  | atom a =>
    simp only [Sat, List.length_drop, List.getElem_drop]
    constructor <;> rintro ⟨hi, hEq⟩ <;> exact ⟨by omega, hEq⟩
  | negAtom a =>
    simp only [Sat, List.length_drop, List.getElem_drop]
    constructor <;> rintro ⟨hi, hne⟩ <;> exact ⟨by omega, hne⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [Sat, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [Sat, ih₁, ih₂]
  | next I φ ih =>
    simp only [Sat, List.length_drop, List.getElem_drop]
    have hidx : m + (i + 1) = m + i + 1 := by omega
    constructor
    · rintro ⟨hi, hmem, hsat⟩
      refine ⟨by omega, ?_, ?_⟩
      · simpa [hidx] using hmem
      · rw [← hidx]
        exact (ih (i + 1)).1 hsat
    · rintro ⟨hi, hmem, hsat⟩
      refine ⟨by omega, ?_, ?_⟩
      · simpa [hidx] using hmem
      · rw [ih (i + 1), hidx]
        exact hsat
  | untilOp I φ₁ φ₂ ih₁ ih₂ =>
    simp only [Sat, List.length_drop]
    constructor
    · rintro ⟨k, hik, hk, hdel, h2, h1⟩
      refine ⟨m + k, by omega, by omega, ?_, (ih₂ k).1 h2, ?_⟩
      · rwa [← elapsedDelay_drop]
      · intro j hj1 hj2
        have hjm : j = m + (j - m) := by omega
        rw [hjm]
        exact (ih₁ (j - m)).1 (h1 (j - m) (by omega) (by omega))
    · rintro ⟨k, hik, hk, hdel, h2, h1⟩
      refine ⟨k - m, by omega, by omega, ?_, ?_, ?_⟩
      · rw [elapsedDelay_drop]
        have hkm : m + (k - m) = k := by omega
        rwa [hkm]
      · rw [ih₂ (k - m)]
        have hkm : m + (k - m) = k := by omega
        rwa [hkm]
      · intro j hj1 hj2
        rw [ih₁ j]
        exact h1 (m + j) (by omega) (by omega)

theorem sat_cons_zero_iff_indep_delay (d₁ d₂ : NNReal) (a : α) (rest : TimedWord α)
    (φ : MTLFormula α) :
    Sat ((d₁, a) :: rest) 0 φ ↔ Sat ((d₂, a) :: rest) 0 φ := by
  induction φ with
  | atom b => simp [Sat]
  | negAtom b => simp [Sat]
  | and φ₁ φ₂ ih₁ ih₂ => simp [Sat, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ => simp [Sat, ih₁, ih₂]
  | next I φ _ =>
    simp only [Sat, List.length_cons, List.getElem_cons_succ]
    have hsat : Sat ((d₁, a) :: rest) 1 φ ↔ Sat ((d₂, a) :: rest) 1 φ := by
      have h1 := sat_drop_iff ((d₁, a) :: rest) 1 0 φ
      have h2 := sat_drop_iff ((d₂, a) :: rest) 1 0 φ
      simp only [List.drop_succ_cons, List.drop_zero, add_zero] at h1 h2
      rw [← h1, ← h2]
    rw [hsat]
  | untilOp I φ₁ φ₂ ih₁ ih₂ =>
    simp only [Sat, List.length_cons, elapsedDelay, List.drop_succ_cons, List.drop_zero,
      Nat.sub_zero]
    constructor <;> rintro ⟨k, hk0, hkl, hdel, h2, h1⟩ <;> refine ⟨k, hk0, hkl, hdel, ?_, ?_⟩
    · cases k with
      | zero => exact ih₂.1 h2
      | succ k' =>
        have ha := sat_drop_iff ((d₁, a) :: rest) 1 k' φ₂
        have hb := sat_drop_iff ((d₂, a) :: rest) 1 k' φ₂
        simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at ha hb
        exact hb.1 (ha.2 h2)
    · intro j hj0 hjk
      cases j with
      | zero => exact ih₁.1 (h1 0 le_rfl hjk)
      | succ j' =>
        have ha := sat_drop_iff ((d₁, a) :: rest) 1 j' φ₁
        have hb := sat_drop_iff ((d₂, a) :: rest) 1 j' φ₁
        simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at ha hb
        exact hb.1 (ha.2 (h1 (j' + 1) hj0 hjk))
    · cases k with
      | zero => exact ih₂.2 h2
      | succ k' =>
        have ha := sat_drop_iff ((d₁, a) :: rest) 1 k' φ₂
        have hb := sat_drop_iff ((d₂, a) :: rest) 1 k' φ₂
        simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at ha hb
        exact ha.1 (hb.2 h2)
    · intro j hj0 hjk
      cases j with
      | zero => exact ih₁.2 (h1 0 le_rfl hjk)
      | succ j' =>
        have ha := sat_drop_iff ((d₁, a) :: rest) 1 j' φ₁
        have hb := sat_drop_iff ((d₂, a) :: rest) 1 j' φ₁
        simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at ha hb
        exact ha.1 (hb.2 (h1 (j' + 1) hj0 hjk))

end MTLFormula

section

variable {α : Type*}

/-! ### Modified MTL-to-1-ATA Construction (`𝒜'_φ`, Appendix A) -/

/-- Locations for the MTL-to-1-ATA construction (`main.tex:1325`): the initial location `φ_init`,
subformula locations `ψ`, and delayed next-step locations `(X_I ψ)^r`. -/
inductive MTLLoc (α : Type*) : Type _
  /-- Special initial location `φ_init`. -/
  | init
  /-- Subformula location `ψ`. -/
  | formula (ψ : MTLFormula α)
  /-- Reset/delayed location `(X_I ψ)^r` for a subformula `X_I ψ`. -/
  | nextR (I : Interval) (ψ : MTLFormula α)
  deriving DecidableEq

/-- Subformula locations of `φ` needed in `cl(φ)` (`main.tex:1325`). -/
def mtlSubLocs [DecidableEq α] : MTLFormula α → Finset (MTLLoc α)
  | .atom _ => ∅
  | .negAtom _ => ∅
  | .and φ₁ φ₂ => mtlSubLocs φ₁ ∪ mtlSubLocs φ₂
  | .or φ₁ φ₂ => mtlSubLocs φ₁ ∪ mtlSubLocs φ₂
  | .next I φ₁ => insert (.nextR I φ₁) (mtlSubLocs φ₁)
  | .untilOp I φ₁ φ₂ => insert (.formula (.untilOp I φ₁ φ₂)) (mtlSubLocs φ₁ ∪ mtlSubLocs φ₂)

/-- The finite closure `cl(φ)` of locations for `𝒜'_φ` (`main.tex:1325`). -/
def mtlClosure [DecidableEq α] (φ : MTLFormula α) : Finset (MTLLoc α) :=
  insert .init (insert (.formula φ) (mtlSubLocs φ))

/-- The initial location always belongs to `mtlClosure φ`. -/
@[simp]
theorem mem_mtlClosure_init [DecidableEq α] (φ : MTLFormula α) :
    MTLLoc.init ∈ mtlClosure φ := by
  exact Finset.mem_insert_self _ _

/-- Wrap a formula with clock deactivation `x̄.` if `ψ` is pure LTL, and clock reset `x.`
otherwise (`main.tex:297-302`). -/
def wrapClock {α : Type*} (ψ : MTLFormula α) (f : Formula (MTLLoc α)) : Formula (MTLLoc α) :=
  if ψ.isPureLTL then .deactivate f else .reset f

@[simp] theorem wrapClock_of_pure {α : Type*} {ψ : MTLFormula α} (h : ψ.isPureLTL = true)
    (f : Formula (MTLLoc α)) : wrapClock ψ f = .deactivate f := by
  simp [wrapClock, h]

@[simp] theorem wrapClock_of_not_pure {α : Type*} {ψ : MTLFormula α} (h : ψ.isPureLTL = false)
    (f : Formula (MTLLoc α)) : wrapClock ψ f = .reset f := by
  simp [wrapClock, h]

/-- Recursive transition formula `δ(ψ, a)` on all MTL formulas (`main.tex:1331-1362`).
When `deactNext = true`, pure-LTL `X_{[0,∞)} ψ` also deactivates its clock (`main.tex:297-302,
1400`); when `deactNext = false`, `δ(X_I ψ, a) = x.(X_I ψ)^r` literally (`main.tex:1346`). -/
def mtlDelta [DecidableEq α] (deactNext : Bool) : MTLFormula α → α → Formula (MTLLoc α)
  | .atom b, a => if b = a then .tt else .ff
  | .negAtom b, a => if b = a then .ff else .tt
  | .and φ₁ φ₂, a =>
    let f₁ := if φ₁.isPureLTL then .deactivate (mtlDelta deactNext φ₁ a)
      else mtlDelta deactNext φ₁ a
    let f₂ := if φ₂.isPureLTL then .deactivate (mtlDelta deactNext φ₂ a)
      else mtlDelta deactNext φ₂ a
    .and f₁ f₂
  | .or φ₁ φ₂, a =>
    let f₁ := if φ₁.isPureLTL then .deactivate (mtlDelta deactNext φ₁ a)
      else mtlDelta deactNext φ₁ a
    let f₂ := if φ₂.isPureLTL then .deactivate (mtlDelta deactNext φ₂ a)
      else mtlDelta deactNext φ₂ a
    .or f₁ f₂
  | .next I φ₁, _ =>
    if deactNext && (MTLFormula.next I φ₁).isPureLTL then
      .deactivate (.loc (.nextR I φ₁))
    else
      .reset (.loc (.nextR I φ₁))
  | .untilOp I φ₁ φ₂, a =>
    .or
      (.and (wrapClock φ₂ (mtlDelta deactNext φ₂ a)) (.guard I))
      (.and (wrapClock φ₁ (mtlDelta deactNext φ₁ a)) (.loc (.formula (.untilOp I φ₁ φ₂))))

@[simp] theorem mtlDelta_atom [DecidableEq α] (deactNext : Bool) (b a : α) :
    mtlDelta deactNext (.atom b) a = if b = a then .tt else .ff := by rfl
@[simp] theorem mtlDelta_negAtom [DecidableEq α] (deactNext : Bool) (b a : α) :
    mtlDelta deactNext (.negAtom b) a = if b = a then .ff else .tt := by rfl
@[simp] theorem mtlDelta_and [DecidableEq α] (deactNext : Bool) (φ₁ φ₂ : MTLFormula α) (a : α) :
    mtlDelta deactNext (.and φ₁ φ₂) a =
      .and (if φ₁.isPureLTL then .deactivate (mtlDelta deactNext φ₁ a)
            else mtlDelta deactNext φ₁ a)
           (if φ₂.isPureLTL then .deactivate (mtlDelta deactNext φ₂ a)
            else mtlDelta deactNext φ₂ a) := by rfl
@[simp] theorem mtlDelta_or [DecidableEq α] (deactNext : Bool) (φ₁ φ₂ : MTLFormula α) (a : α) :
    mtlDelta deactNext (.or φ₁ φ₂) a =
      .or (if φ₁.isPureLTL then .deactivate (mtlDelta deactNext φ₁ a)
           else mtlDelta deactNext φ₁ a)
          (if φ₂.isPureLTL then .deactivate (mtlDelta deactNext φ₂ a)
           else mtlDelta deactNext φ₂ a) := by rfl
@[simp] theorem mtlDelta_next [DecidableEq α] (deactNext : Bool) (I : Interval)
    (φ₁ : MTLFormula α) (a : α) :
    mtlDelta deactNext (.next I φ₁) a =
      if deactNext && (MTLFormula.next I φ₁).isPureLTL then
        .deactivate (.loc (.nextR I φ₁))
      else
        .reset (.loc (.nextR I φ₁)) := by rfl
@[simp] theorem mtlDelta_untilOp [DecidableEq α] (deactNext : Bool) (I : Interval)
    (φ₁ φ₂ : MTLFormula α) (a : α) :
    mtlDelta deactNext (.untilOp I φ₁ φ₂) a =
      .or (.and (wrapClock φ₂ (mtlDelta deactNext φ₂ a)) (.guard I))
          (.and (wrapClock φ₁ (mtlDelta deactNext φ₁ a))
                (.loc (.formula (.untilOp I φ₁ φ₂)))) := by rfl

/-- Transition formula `δ(q, a)` for any location `q : MTLLoc α` of `𝒜'_φ`. -/
def mtlLocDelta [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α) (q : MTLLoc α) (a : α) :
    Formula (MTLLoc α) :=
  match q with
  | .init => wrapClock φ (mtlDelta deactNext φ a)
  | .formula ψ => mtlDelta deactNext ψ a
  | .nextR I ψ => .and (.guard I) (wrapClock ψ (mtlDelta deactNext ψ a))

@[simp] theorem mtlLocDelta_init [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α) (a : α) :
    mtlLocDelta deactNext φ .init a = wrapClock φ (mtlDelta deactNext φ a) := by rfl
@[simp] theorem mtlLocDelta_formula [DecidableEq α] (deactNext : Bool) (φ ψ : MTLFormula α)
    (a : α) : mtlLocDelta deactNext φ (.formula ψ) a = mtlDelta deactNext ψ a := by rfl
@[simp] theorem mtlLocDelta_nextR [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α)
    (I : Interval) (ψ : MTLFormula α) (a : α) :
    mtlLocDelta deactNext φ (.nextR I ψ) a =
      .and (.guard I) (wrapClock ψ (mtlDelta deactNext ψ a)) := by rfl

/-- The unrestricted 1-ATA `𝒜'_φ` on `MTLLoc α` (with `F = ∅`, `q₀ = init`). -/
def mtlToATAFull [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α) : OneATA (MTLLoc α) α :=
  OneATA.ofFormulaTrans .init ∅ (mtlLocDelta deactNext φ)

@[simp] theorem mtlToATAFull_init [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α) :
    (mtlToATAFull deactNext φ).init = .init := by
  simp [mtlToATAFull]

@[simp] theorem mtlToATAFull_accepting [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α) :
    (mtlToATAFull deactNext φ).accepting = ∅ := by
  simp [mtlToATAFull]

/-- Transition function of `mtlToATAFull`. -/
@[simp]
theorem mtlToATAFull_trans [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α)
    (q : MTLLoc α) (a : α) :
    (mtlToATAFull deactNext φ).trans q a = (mtlLocDelta deactNext φ q a).toDNF := by
  simp [mtlToATAFull]

/-- Locations inside a `Formula` all lie in a target set `S`. -/
def Formula.LocsIn {Q : Type*} (S : Finset Q) : Formula Q → Prop
  | .tt => True
  | .ff => True
  | .loc q => q ∈ S
  | .guard _ => True
  | .and f₁ f₂ => f₁.LocsIn S ∧ f₂.LocsIn S
  | .or f₁ f₂ => f₁.LocsIn S ∧ f₂.LocsIn S
  | .reset f => f.LocsIn S
  | .deactivate f => f.LocsIn S

private theorem formula_locsIn_mono {Q : Type*} {S₁ S₂ : Finset Q} (hsub : S₁ ⊆ S₂)
    {f : Formula Q} (h : f.LocsIn S₁) : f.LocsIn S₂ := by
  induction f with
  | tt => trivial
  | ff => trivial
  | loc q => exact hsub h
  | guard _ => trivial
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | reset _ ih => exact ih h
  | deactivate _ ih => exact ih h

private theorem mtlDelta_locsIn [DecidableEq α] (deactNext : Bool) (ψ : MTLFormula α) (a : α) :
    (mtlDelta deactNext ψ a).LocsIn (mtlSubLocs ψ) := by
  induction ψ with
  | atom b =>
    unfold mtlDelta
    split_ifs <;> trivial
  | negAtom b =>
    unfold mtlDelta
    split_ifs <;> trivial
  | and φ₁ φ₂ ih₁ ih₂ =>
    have h1 : (if φ₁.isPureLTL then Formula.deactivate (mtlDelta deactNext φ₁ a)
        else mtlDelta deactNext φ₁ a).LocsIn (mtlSubLocs φ₁ ∪ mtlSubLocs φ₂) := by
      split_ifs <;> exact formula_locsIn_mono Finset.subset_union_left ih₁
    have h2 : (if φ₂.isPureLTL then Formula.deactivate (mtlDelta deactNext φ₂ a)
        else mtlDelta deactNext φ₂ a).LocsIn (mtlSubLocs φ₁ ∪ mtlSubLocs φ₂) := by
      split_ifs <;> exact formula_locsIn_mono Finset.subset_union_right ih₂
    exact ⟨h1, h2⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    have h1 : (if φ₁.isPureLTL then Formula.deactivate (mtlDelta deactNext φ₁ a)
        else mtlDelta deactNext φ₁ a).LocsIn (mtlSubLocs φ₁ ∪ mtlSubLocs φ₂) := by
      split_ifs <;> exact formula_locsIn_mono Finset.subset_union_left ih₁
    have h2 : (if φ₂.isPureLTL then Formula.deactivate (mtlDelta deactNext φ₂ a)
        else mtlDelta deactNext φ₂ a).LocsIn (mtlSubLocs φ₁ ∪ mtlSubLocs φ₂) := by
      split_ifs <;> exact formula_locsIn_mono Finset.subset_union_right ih₂
    exact ⟨h1, h2⟩
  | next I φ₁ _ =>
    unfold mtlDelta mtlSubLocs
    split_ifs <;> exact Finset.mem_insert_self _ _
  | untilOp I φ₁ φ₂ ih₁ ih₂ =>
    have h1 : (wrapClock φ₁ (mtlDelta deactNext φ₁ a)).LocsIn (mtlSubLocs (.untilOp I φ₁ φ₂)) := by
      unfold wrapClock
      split_ifs <;>
        exact formula_locsIn_mono
          (Finset.subset_union_left.trans (Finset.subset_insert _ _)) ih₁
    have h2 : (wrapClock φ₂ (mtlDelta deactNext φ₂ a)).LocsIn (mtlSubLocs (.untilOp I φ₁ φ₂)) := by
      unfold wrapClock
      split_ifs <;>
        exact formula_locsIn_mono
          (Finset.subset_union_right.trans (Finset.subset_insert _ _)) ih₂
    exact ⟨⟨h2, trivial⟩, ⟨h1, Finset.mem_insert_self _ _⟩⟩

private theorem mtlSubLocs_sub_of_mem_formula [DecidableEq α] {φ ψ : MTLFormula α}
    (h : MTLLoc.formula ψ ∈ mtlSubLocs φ) : mtlSubLocs ψ ⊆ mtlSubLocs φ := by
  induction φ with
  | atom _ => simp [mtlSubLocs] at h
  | negAtom _ => simp [mtlSubLocs] at h
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [mtlSubLocs, Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact (ih₁ h).trans Finset.subset_union_left
    · exact (ih₂ h).trans Finset.subset_union_right
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [mtlSubLocs, Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact (ih₁ h).trans Finset.subset_union_left
    · exact (ih₂ h).trans Finset.subset_union_right
  | next I φ₁ ih =>
    simp only [mtlSubLocs, Finset.mem_insert, reduceCtorEq, false_or] at h
    exact (ih h).trans (Finset.subset_insert _ _)
  | untilOp I φ₁ φ₂ ih₁ ih₂ =>
    simp only [mtlSubLocs, Finset.mem_insert, MTLLoc.formula.injEq, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

private theorem mtlSubLocs_sub_of_mem_nextR [DecidableEq α] {φ ψ : MTLFormula α} {I : Interval}
    (h : MTLLoc.nextR I ψ ∈ mtlSubLocs φ) : mtlSubLocs ψ ⊆ mtlSubLocs φ := by
  induction φ with
  | atom _ => simp [mtlSubLocs] at h
  | negAtom _ => simp [mtlSubLocs] at h
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [mtlSubLocs, Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact (ih₁ h).trans Finset.subset_union_left
    · exact (ih₂ h).trans Finset.subset_union_right
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [mtlSubLocs, Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact (ih₁ h).trans Finset.subset_union_left
    · exact (ih₂ h).trans Finset.subset_union_right
  | next I' φ₁ ih =>
    simp only [mtlSubLocs, Finset.mem_insert, MTLLoc.nextR.injEq] at h
    rcases h with ⟨_, rfl⟩ | h
    · exact Finset.subset_insert _ _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | untilOp I' φ₁ φ₂ ih₁ ih₂ =>
    simp only [mtlSubLocs, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_union] at h
    rcases h with h | h
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- Every location referenced in `mtlLocDelta deactNext φ q a` for `q ∈ mtlClosure φ` stays inside
`mtlClosure φ`. -/
theorem mtlLocDelta_locsIn_closure [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α)
    {q : MTLLoc α} (hq : q ∈ mtlClosure φ) (a : α) :
    (mtlLocDelta deactNext φ q a).LocsIn (mtlClosure φ) := by
  have hsub : mtlSubLocs φ ⊆ mtlClosure φ :=
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  cases q with
  | init =>
    unfold mtlLocDelta wrapClock
    split_ifs <;> exact formula_locsIn_mono hsub (mtlDelta_locsIn deactNext φ a)
  | formula ψ =>
    simp only [mtlClosure, Finset.mem_insert, reduceCtorEq, MTLLoc.formula.injEq, false_or] at hq
    rcases hq with rfl | hmem
    · exact formula_locsIn_mono hsub (mtlDelta_locsIn deactNext ψ a)
    · exact formula_locsIn_mono ((mtlSubLocs_sub_of_mem_formula hmem).trans hsub)
        (mtlDelta_locsIn deactNext ψ a)
  | nextR I ψ =>
    simp only [mtlClosure, Finset.mem_insert, reduceCtorEq, false_or] at hq
    refine ⟨trivial, ?_⟩
    unfold wrapClock
    split_ifs <;>
      exact formula_locsIn_mono ((mtlSubLocs_sub_of_mem_nextR hq).trans hsub)
        (mtlDelta_locsIn deactNext ψ a)

/-- Restrict a `Formula Q` whose locations lie in `S` to a `Formula {q // q ∈ S}`. -/
def Formula.restrictLocs {Q : Type*} {S : Finset Q} :
    (f : Formula Q) → f.LocsIn S → Formula {q // q ∈ S}
  | .tt, _ => .tt
  | .ff, _ => .ff
  | .loc q, h => .loc ⟨q, h⟩
  | .guard I, _ => .guard I
  | .and f₁ f₂, h => .and (f₁.restrictLocs h.1) (f₂.restrictLocs h.2)
  | .or f₁ f₂, h => .or (f₁.restrictLocs h.1) (f₂.restrictLocs h.2)
  | .reset f, h => .reset (f.restrictLocs h)
  | .deactivate f, h => .deactivate (f.restrictLocs h)

/-- The finite-state 1-ATA `𝒜'_φ` with location set `cl(φ)` (`main.tex:1327-1363`), using the
deactivation operator on all pure LTL subformulas including `X_{[0,∞)}`. -/
def mtlToATA [DecidableEq α] (φ : MTLFormula α) :
    OneATA {q : MTLLoc α // q ∈ mtlClosure φ} α :=
  OneATA.ofFormulaTrans
    ⟨.init, mem_mtlClosure_init φ⟩
    ∅
    (fun q a ↦ (mtlLocDelta true φ q.1 a).restrictLocs (mtlLocDelta_locsIn_closure true φ q.2 a))

/-- The literal Appendix A (`main.tex:1346`) variant of `𝒜'_φ` where `δ(X_I ψ, a) = x.(X_I ψ)^r`
always resets the clock. -/
def mtlToATALiteral [DecidableEq α] (φ : MTLFormula α) :
    OneATA {q : MTLLoc α // q ∈ mtlClosure φ} α :=
  OneATA.ofFormulaTrans
    ⟨.init, mem_mtlClosure_init φ⟩
    ∅
    (fun q a ↦ (mtlLocDelta false φ q.1 a).restrictLocs (mtlLocDelta_locsIn_closure false φ q.2 a))

/-! ### Helper Lemmas Relating `Formula.toDNF`, Minimal Models, and Acceptance -/

private theorem exists_conjunct_accepts_iff_of_toDNF {Q α : Type*} (A : OneATA Q α)
    (f : Formula Q) (v : ClockVal) (rest : TimedWord α) :
    (∃ C ∈ f.toDNF, Conjunct.SatisfiableAt C v ∧ A.AcceptsFrom (Conjunct.minModel C v) rest) ↔
      f.Sat {s | A.AcceptsFrom {s} rest} v := by
  classical
  have hbiUnion : ∀ (M : Finset (State Q)),
      A.AcceptsFrom M rest ↔ ∀ s ∈ M, A.AcceptsFrom {s} rest := by
    intro M
    induction M using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, false_implies, implies_true, iff_true]
      exact OneATA.acceptsFrom_empty A rest
    | insert a s ha ih =>
      have hU : insert a s = {a} ∪ s := by
        ext x; simp
      rw [hU, OneATA.acceptsFrom_union_iff, ih]
      simp only [Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩ x (rfl | hx)
        · exact h1
        · exact h2 x hx
      · intro h
        exact ⟨h a (Or.inl rfl), fun x hx ↦ h x (Or.inr hx)⟩
  rw [← Formula.toDNF_sat_iff, DNF.toFormula_sat_iff]
  constructor
  · rintro ⟨C, hC, hsat, hacc⟩
    refine ⟨C, hC, (Conjunct.sat_iff_satisfiableAt_and_subset C _ v).2 ⟨hsat, ?_⟩⟩
    intro s hs
    exact (hbiUnion (Conjunct.minModel C v)).1 hacc s (Finset.mem_coe.1 hs)
  · rintro ⟨C, hC, hsatC⟩
    rw [Conjunct.sat_iff_satisfiableAt_and_subset] at hsatC
    refine ⟨C, hC, hsatC.1, (hbiUnion (Conjunct.minModel C v)).2 ?_⟩
    intro s hs
    exact hsatC.2 (Finset.mem_coe.2 hs)

private theorem acceptsFrom_singleton_cons_iff {Q α : Type*} (A : OneATA Q α)
    (q : Q) (v : ClockVal) (d : NNReal) (a : α) (rest : TimedWord α) :
    A.AcceptsFrom {(q, v)} ((d, a) :: rest) ↔
      ∃ C ∈ A.trans q a,
        Conjunct.SatisfiableAt C (v.addDelay d) ∧
        A.AcceptsFrom (Conjunct.minModel C (v.addDelay d)) rest := by
  classical
  simp only [OneATA.acceptsFrom_iff, OneATA.run_cons_iff, OneATA.step_iff, OneATA.discreteStep_iff]
  constructor
  · rintro ⟨γf, ⟨γ₁, ⟨ch, hmem, hsat, hγ₁⟩, hrun⟩, hacc⟩
    have hshift : (q, v.addDelay d) ∈ Config.shift d ({(q, v)} : Config Q) := by
      rw [Config.mem_shift_iff]
      exact ⟨v, Finset.mem_singleton_self _, rfl⟩
    refine ⟨ch (q, v.addDelay d), hmem _ hshift, hsat _ hshift, ?_⟩
    have hEq : γ₁ = Conjunct.minModel (ch (q, v.addDelay d)) (v.addDelay d) := by
      ext r
      rw [hγ₁]
      constructor
      · rintro ⟨s, hs, hr⟩
        rw [Config.mem_shift_iff] at hs
        rcases hs with ⟨v₀, hv₀, hval⟩
        simp only [Finset.mem_singleton] at hv₀
        rcases Prod.mk.inj hv₀ with ⟨hq, hv0⟩
        subst hv0
        have hsEq : s = (q, v₀.addDelay d) := Prod.ext hq hval
        rwa [hsEq] at hr
      · intro hr
        exact ⟨(q, v.addDelay d), hshift, hr⟩
    rw [← hEq]
    exact ⟨γf, hrun, hacc⟩
  · rintro ⟨C, hC, hsat, γf, hrun, hacc⟩
    refine ⟨γf, ⟨Conjunct.minModel C (v.addDelay d), ⟨fun _ ↦ C, ?_, ?_, ?_⟩, hrun⟩, hacc⟩
    · intro s hs
      rw [Config.mem_shift_iff] at hs
      rcases hs with ⟨v₀, hv₀, _⟩
      simp only [Finset.mem_singleton] at hv₀
      have hq : s.1 = q := congrArg Prod.fst hv₀
      rw [hq]
      exact hC
    · intro s hs
      rw [Config.mem_shift_iff] at hs
      rcases hs with ⟨v₀, hv₀, hval⟩
      simp only [Finset.mem_singleton] at hv₀
      rcases Prod.mk.inj hv₀ with ⟨_, rfl⟩
      rw [hval]
      exact hsat
    · intro r
      constructor
      · intro hr
        refine ⟨(q, v.addDelay d), ?_, hr⟩
        rw [Config.mem_shift_iff]
        exact ⟨v, Finset.mem_singleton_self _, rfl⟩
      · rintro ⟨s, hs, hr⟩
        rw [Config.mem_shift_iff] at hs
        rcases hs with ⟨v₀, hv₀, hval⟩
        simp only [Finset.mem_singleton] at hv₀
        rcases Prod.mk.inj hv₀ with ⟨_, rfl⟩
        rwa [hval] at hr

/-! ### Lemma 3.1 (`lem:constcorr`): Language Equivalence `L(φ) = L(𝒜'_φ)` -/

private theorem sat_mtlDelta_iff_full [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α)
    (ψ : MTLFormula α) :
    ∀ (w : TimedWord α) (d : NNReal) (a : α) (rest : TimedWord α),
      w = (d, a) :: rest →
      ((mtlDelta deactNext ψ a).Sat {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest}
          (if ψ.isPureLTL then .inactive else .active 0) ↔
        MTLFormula.Sat w 0 ψ) := by
  induction ψ with
  | atom b =>
    intro w d a rest hw
    subst hw
    simp only [mtlDelta, MTLFormula.isPureLTL, ↓reduceIte, MTLFormula.Sat, List.length_cons,
      Nat.zero_lt_succ, List.getElem_cons_zero, exists_true_left]
    split_ifs with hba
    · subst hba; simp
    · simp [Ne.symm hba]
  | negAtom b =>
    intro w d a rest hw
    subst hw
    simp only [mtlDelta, MTLFormula.isPureLTL, ↓reduceIte, MTLFormula.Sat, List.length_cons,
      Nat.zero_lt_succ, List.getElem_cons_zero, exists_true_left]
    split_ifs with hba
    · subst hba; simp
    · simp [Ne.symm hba]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro w d a rest hw
    subst hw
    simp only [mtlDelta, Formula.sat_and_iff, MTLFormula.Sat]
    have h1 : (if ψ₁.isPureLTL then Formula.deactivate (mtlDelta deactNext ψ₁ a)
        else mtlDelta deactNext ψ₁ a).Sat
          {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest}
          (if (MTLFormula.and ψ₁ ψ₂).isPureLTL then .inactive else .active 0) ↔
        MTLFormula.Sat ((d, a) :: rest) 0 ψ₁ := by
      cases hp1 : ψ₁.isPureLTL with
      | true =>
        simpa [hp1] using ih₁ ((d, a) :: rest) d a rest rfl
      | false =>
        have hband : (MTLFormula.and ψ₁ ψ₂).isPureLTL = false := by
          simp [MTLFormula.isPureLTL, hp1]
        simpa [hp1, hband] using ih₁ ((d, a) :: rest) d a rest rfl
    have h2 : (if ψ₂.isPureLTL then Formula.deactivate (mtlDelta deactNext ψ₂ a)
        else mtlDelta deactNext ψ₂ a).Sat
          {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest}
          (if (MTLFormula.and ψ₁ ψ₂).isPureLTL then .inactive else .active 0) ↔
        MTLFormula.Sat ((d, a) :: rest) 0 ψ₂ := by
      cases hp2 : ψ₂.isPureLTL with
      | true =>
        simpa [hp2] using ih₂ ((d, a) :: rest) d a rest rfl
      | false =>
        have hband : (MTLFormula.and ψ₁ ψ₂).isPureLTL = false := by
          simp [MTLFormula.isPureLTL, hp2]
        simpa [hp2, hband] using ih₂ ((d, a) :: rest) d a rest rfl
    rw [h1, h2]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro w d a rest hw
    subst hw
    simp only [mtlDelta, Formula.sat_or_iff, MTLFormula.Sat]
    have h1 : (if ψ₁.isPureLTL then Formula.deactivate (mtlDelta deactNext ψ₁ a)
        else mtlDelta deactNext ψ₁ a).Sat
          {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest}
          (if (MTLFormula.or ψ₁ ψ₂).isPureLTL then .inactive else .active 0) ↔
        MTLFormula.Sat ((d, a) :: rest) 0 ψ₁ := by
      cases hp1 : ψ₁.isPureLTL with
      | true =>
        simpa [hp1] using ih₁ ((d, a) :: rest) d a rest rfl
      | false =>
        have hbor : (MTLFormula.or ψ₁ ψ₂).isPureLTL = false := by
          simp [MTLFormula.isPureLTL, hp1]
        simpa [hp1, hbor] using ih₁ ((d, a) :: rest) d a rest rfl
    have h2 : (if ψ₂.isPureLTL then Formula.deactivate (mtlDelta deactNext ψ₂ a)
        else mtlDelta deactNext ψ₂ a).Sat
          {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest}
          (if (MTLFormula.or ψ₁ ψ₂).isPureLTL then .inactive else .active 0) ↔
        MTLFormula.Sat ((d, a) :: rest) 0 ψ₂ := by
      cases hp2 : ψ₂.isPureLTL with
      | true =>
        simpa [hp2] using ih₂ ((d, a) :: rest) d a rest rfl
      | false =>
        have hbor : (MTLFormula.or ψ₁ ψ₂).isPureLTL = false := by
          simp [MTLFormula.isPureLTL, hp2]
        simpa [hp2, hbor] using ih₂ ((d, a) :: rest) d a rest rfl
    rw [h1, h2]
  | next I ψ₁ ih =>
    intro w d a rest hw
    subst hw
    cases rest with
    | nil =>
      have hfalse : ¬ MTLFormula.Sat [(d, a)] 0 (.next I ψ₁) := by
        rintro ⟨hi, _, _⟩
        simp at hi
      refine ⟨fun hsat ↦ ?_, fun h ↦ (hfalse h).elim⟩
      exfalso
      rw [mtlDelta_next] at hsat
      split_ifs at hsat <;>
      · simp only [Formula.sat_deactivate, Formula.sat_reset, Formula.sat_loc, Set.mem_ofPred_eq,
          OneATA.acceptsFrom_iff, OneATA.run_nil_iff, Config.isAccepting_iff,
          mtlToATAFull_accepting] at hsat
        rcases hsat with ⟨γf, rfl, hacc⟩
        exact hacc (.nextR I _, _) (Finset.mem_singleton_self _)
    | cons da' rest' =>
      rcases da' with ⟨d', a'⟩
      have hsat_next : MTLFormula.Sat ((d, a) :: (d', a') :: rest') 0 (.next I ψ₁) ↔
          I.mem (d' : ℝ) ∧ MTLFormula.Sat ((d', a') :: rest') 0 ψ₁ := by
        simp only [MTLFormula.Sat, List.length_cons, Nat.add_lt_add_iff_right, Nat.zero_lt_succ,
          List.getElem_cons_succ, List.getElem_cons_zero, exists_true_left]
        have hdrop := MTLFormula.sat_drop_iff ((d, a) :: (d', a') :: rest') 1 0 ψ₁
        simp only [List.drop_succ_cons, List.drop_zero, add_zero] at hdrop
        rw [← hdrop]
      rw [hsat_next, ← ih ((d', a') :: rest') d' a' rest' rfl]
      have hstep : ∀ v1 : ClockVal,
          (v1 = .inactive → I = Interval.univ) →
          (v1 = .active 0 ∨ v1 = .inactive) →
          ((mtlToATAFull deactNext φ).AcceptsFrom {(.nextR I ψ₁, v1)} ((d', a') :: rest') ↔
            I.mem (d' : ℝ) ∧ (mtlDelta deactNext ψ₁ a').Sat
              {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest'}
              (if ψ₁.isPureLTL then .inactive else .active 0)) := by
        intro v1 hI hv1
        rw [acceptsFrom_singleton_cons_iff]
        simp only [mtlToATAFull_trans]
        rw [exists_conjunct_accepts_iff_of_toDNF]
        simp only [mtlLocDelta_nextR, Formula.sat_and_iff, Formula.sat_guard]
        have hwrap : (wrapClock ψ₁ (mtlDelta deactNext ψ₁ a')).Sat
            {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest'} (v1.addDelay d') ↔
            (mtlDelta deactNext ψ₁ a').Sat
              {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest'}
              (if ψ₁.isPureLTL then .inactive else .active 0) := by
          unfold wrapClock
          cases hp : ψ₁.isPureLTL <;> simp
        rw [hwrap]
        rcases hv1 with rfl | rfl
        · simp [ClockVal.addDelay_active]
        · have hIu := hI rfl
          subst hIu
          simp [ClockVal.addDelay_inactive, Interval.mem_univ_iff, d'.coe_nonneg]
      rw [mtlDelta_next]
      cases hdn : deactNext && (MTLFormula.next I ψ₁).isPureLTL with
      | true =>
        simp only [↓reduceIte, Formula.sat_deactivate, Formula.sat_loc, Set.mem_ofPred_eq]
        apply hstep .inactive
        · intro _
          simp only [Bool.and_eq_true, MTLFormula.isPureLTL_next, beq_iff_eq] at hdn
          exact hdn.2.1
        · exact Or.inr rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Formula.sat_reset, Formula.sat_loc,
          Set.mem_ofPred_eq]
        exact hstep (.active 0) (fun h ↦ by cases h) (Or.inl rfl)
  | untilOp I ψ₁ ψ₂ ih₁ ih₂ =>
    have htail : ∀ (tail : TimedWord α) (v : ClockVal),
        (v = .inactive → I = Interval.univ) →
        ((mtlToATAFull deactNext φ).AcceptsFrom {(.formula (.untilOp I ψ₁ ψ₂), v)} tail ↔
          ∃ k < tail.length,
            (v.addDelay (((tail.take (k + 1)).map Prod.fst).sum)).satInterval I ∧
            MTLFormula.Sat tail k ψ₂ ∧
            ∀ j < k, MTLFormula.Sat tail j ψ₁) := by
      intro tail
      induction tail with
      | nil =>
        intro v _
        simp only [OneATA.acceptsFrom_iff, OneATA.run_nil_iff, Config.isAccepting_iff,
          mtlToATAFull, OneATA.ofFormulaTrans_accepting]
        constructor
        · rintro ⟨γf, rfl, hacc⟩
          exact (hacc (.formula (.untilOp I ψ₁ ψ₂), v) (Finset.mem_singleton_self _)).elim
        · rintro ⟨k, hk, _⟩
          simp at hk
      | cons da' rest' ihtail =>
        rcases da' with ⟨d', a'⟩
        intro v hI
        rw [acceptsFrom_singleton_cons_iff]
        simp only [mtlToATAFull_trans, mtlLocDelta_formula]
        rw [exists_conjunct_accepts_iff_of_toDNF]
        simp only [mtlDelta_untilOp, Formula.sat_or_iff, Formula.sat_and_iff, Formula.sat_guard,
          Formula.sat_loc, Set.mem_ofPred_eq]
        have hwrap1 : (wrapClock ψ₁ (mtlDelta deactNext ψ₁ a')).Sat
            {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest'} (v.addDelay d') ↔
            MTLFormula.Sat ((d', a') :: rest') 0 ψ₁ := by
          unfold wrapClock
          cases hp : ψ₁.isPureLTL <;>
            simpa [hp] using ih₁ ((d', a') :: rest') d' a' rest' rfl
        have hwrap2 : (wrapClock ψ₂ (mtlDelta deactNext ψ₂ a')).Sat
            {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest'} (v.addDelay d') ↔
            MTLFormula.Sat ((d', a') :: rest') 0 ψ₂ := by
          unfold wrapClock
          cases hp : ψ₂.isPureLTL <;>
            simpa [hp] using ih₂ ((d', a') :: rest') d' a' rest' rfl
        rw [hwrap1, hwrap2, ihtail (v.addDelay d') (fun h ↦ hI (by cases v <;> simp at h; rfl))]
        constructor
        · rintro (⟨h2, hgv⟩ | ⟨h1, ⟨k, hk, hgv, h2, h1s⟩⟩)
          · refine ⟨0, by simp, ?_, h2, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
            simpa using hgv
          · refine ⟨k + 1, by simpa using Nat.succ_lt_succ hk, ?_, ?_, ?_⟩
            · simpa [List.take_succ_cons, ClockVal.addDelay_add] using hgv
            · have hd := MTLFormula.sat_drop_iff ((d', a') :: rest') 1 k ψ₂
              simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at hd
              exact hd.1 h2
            · intro j hj
              cases j with
              | zero => exact h1
              | succ j' =>
                have hd := MTLFormula.sat_drop_iff ((d', a') :: rest') 1 j' ψ₁
                simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at hd
                exact hd.1 (h1s j' (Nat.lt_of_succ_lt_succ hj))
        · rintro ⟨k, hk, hgv, h2, h1s⟩
          cases k with
          | zero =>
            left
            exact ⟨h2, by simpa using hgv⟩
          | succ k' =>
            right
            refine ⟨h1s 0 (Nat.zero_lt_succ k'), k', Nat.lt_of_succ_lt_succ hk, ?_, ?_, ?_⟩
            · simpa [List.take_succ_cons, ClockVal.addDelay_add] using hgv
            · have hd := MTLFormula.sat_drop_iff ((d', a') :: rest') 1 k' ψ₂
              simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at hd
              exact hd.2 h2
            · intro j hj
              have hd := MTLFormula.sat_drop_iff ((d', a') :: rest') 1 j ψ₁
              simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at hd
              exact hd.2 (h1s (j + 1) (Nat.succ_lt_succ hj))
    intro w d a rest hw
    subst hw
    let v0 : ClockVal := if (MTLFormula.untilOp I ψ₁ ψ₂).isPureLTL then .inactive else .active 0
    have hI0 : v0 = .inactive → I = Interval.univ := by
      intro hv
      dsimp only [v0] at hv
      split_ifs at hv with hp
      simp only [MTLFormula.isPureLTL_untilOp, Bool.and_eq_true, beq_iff_eq] at hp
      exact hp.1.1
    simp only [mtlDelta_untilOp, Formula.sat_or_iff, Formula.sat_and_iff, Formula.sat_guard,
      Formula.sat_loc, Set.mem_ofPred_eq]
    have hwrap1 : (wrapClock ψ₁ (mtlDelta deactNext ψ₁ a)).Sat
        {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest} v0 ↔
        MTLFormula.Sat ((d, a) :: rest) 0 ψ₁ := by
      unfold wrapClock
      cases hp : ψ₁.isPureLTL <;> simpa [hp] using ih₁ ((d, a) :: rest) d a rest rfl
    have hwrap2 : (wrapClock ψ₂ (mtlDelta deactNext ψ₂ a)).Sat
        {s | (mtlToATAFull deactNext φ).AcceptsFrom {s} rest} v0 ↔
        MTLFormula.Sat ((d, a) :: rest) 0 ψ₂ := by
      unfold wrapClock
      cases hp : ψ₂.isPureLTL <;> simpa [hp] using ih₂ ((d, a) :: rest) d a rest rfl
    rw [hwrap1, hwrap2, htail rest v0 hI0]
    have hsatI : ∀ r : NNReal, (v0.addDelay r).satInterval I ↔ I.mem (r : ℝ) := by
      intro r
      dsimp only [v0]
      split_ifs with hp
      · simp only [MTLFormula.isPureLTL_untilOp, Bool.and_eq_true, beq_iff_eq] at hp
        rw [hp.1.1, ClockVal.addDelay_inactive, Interval.mem_univ_iff]
        exact ⟨fun _ ↦ r.coe_nonneg, fun _ ↦ ClockVal.satInterval_inactive _⟩
      · simp [ClockVal.addDelay_active]
    have hsat0 : v0.satInterval I ↔ I.mem (0 : ℝ) := by
      simpa using hsatI 0
    rw [hsat0]
    simp only [MTLFormula.Sat, List.length_cons, Nat.zero_le, true_and, MTLFormula.elapsedDelay,
      List.drop_succ_cons, List.drop_zero, Nat.sub_zero]
    constructor
    · rintro (⟨h2, hIzero⟩ | ⟨h1, ⟨k, hk, hgv, h2, h1s⟩⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using hIzero, h2,
          fun j _ hj ↦ (Nat.not_lt_zero j hj).elim⟩
      · refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_, ?_⟩
        · exact (hsatI _).1 hgv
        · have hd := MTLFormula.sat_drop_iff ((d, a) :: rest) 1 k ψ₂
          simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at hd
          exact hd.1 h2
        · intro j _ hj
          cases j with
          | zero => exact h1
          | succ j' =>
            have hd := MTLFormula.sat_drop_iff ((d, a) :: rest) 1 j' ψ₁
            simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at hd
            exact hd.1 (h1s j' (Nat.lt_of_succ_lt_succ hj))
    · rintro ⟨k, hk, hdel, h2, h1s⟩
      cases k with
      | zero =>
        left
        exact ⟨h2, by simpa using hdel⟩
      | succ k' =>
        right
        refine ⟨h1s 0 trivial (Nat.zero_lt_succ k'), k', Nat.lt_of_succ_lt_succ hk,
          (hsatI _).2 hdel, ?_, ?_⟩
        · have hd := MTLFormula.sat_drop_iff ((d, a) :: rest) 1 k' ψ₂
          simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at hd
          exact hd.2 h2
        · intro j hj
          have hd := MTLFormula.sat_drop_iff ((d, a) :: rest) 1 j ψ₁
          simp only [List.drop_succ_cons, List.drop_zero, Nat.one_add] at hd
          exact hd.2 (h1s (j + 1) trivial (Nat.succ_lt_succ hj))

private theorem mtlToATAFull_lang_eq [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α) :
    (mtlToATAFull deactNext φ).Lang = φ.Lang := by
  ext w
  cases w with
  | nil =>
    simp only [OneATA.mem_lang_iff, OneATA.acceptsFrom_iff, OneATA.run_nil_iff,
      Config.isAccepting_iff, mtlToATAFull_accepting, mtlToATAFull_init, MTLFormula.Lang,
      Set.mem_ofPred_eq, MTLFormula.sat_nil_false, iff_false]
    rintro ⟨γf, rfl, hacc⟩
    exact hacc (.init, .active 0) ((Config.mem_init_iff _ _).2 rfl)
  | cons da rest =>
    rcases da with ⟨d, a⟩
    simp only [OneATA.mem_lang_iff, MTLFormula.Lang, Set.mem_ofPred_eq, mtlToATAFull_init]
    have hinit : Config.init (MTLLoc.init : MTLLoc α) = {(.init, .active 0)} := by
      ext s; simp
    rw [hinit, acceptsFrom_singleton_cons_iff]
    simp only [mtlToATAFull_trans]
    rw [exists_conjunct_accepts_iff_of_toDNF]
    simp only [mtlLocDelta_init, wrapClock]
    cases hp : φ.isPureLTL <;>
      simpa [hp] using sat_mtlDelta_iff_full deactNext φ φ ((d, a) :: rest) d a rest rfl

/-! ### Equivalence Between Restricted `cl(φ)` Automaton and Full Automaton -/

private def liftAtom {Q : Type*} {S : Finset Q} : Atom {q // q ∈ S} → Atom Q
  | .loc q => .loc q.1
  | .resetLoc q => .resetLoc q.1
  | .deactivateLoc q => .deactivateLoc q.1
  | .guard I => .guard I
  | .ff => .ff

private theorem liftAtom_applyReset {Q : Type*} {S : Finset Q} (a : Atom {q // q ∈ S}) :
    liftAtom a.applyReset = (liftAtom a).applyReset := by
  cases a with
  | guard I =>
    simp only [Atom.applyReset_guard, liftAtom]
    split_ifs <;> rfl
  | _ => simp [liftAtom]

private theorem liftAtom_applyDeactivate {Q : Type*} {S : Finset Q} (a : Atom {q // q ∈ S}) :
    liftAtom a.applyDeactivate = (liftAtom a).applyDeactivate := by
  cases a <;> simp [liftAtom]

private theorem toDNF_restrictLocs_map_lift {Q : Type*} {S : Finset Q} (f : Formula Q)
    (hf : f.LocsIn S) :
    (f.restrictLocs hf).toDNF.map (List.map liftAtom) = f.toDNF := by
  induction f with
  | tt => simp [Formula.restrictLocs]
  | ff => simp [Formula.restrictLocs]
  | loc q => simp [Formula.restrictLocs, liftAtom]
  | guard I => simp [Formula.restrictLocs, liftAtom]
  | or f₁ f₂ ih₁ ih₂ =>
    simp only [Formula.restrictLocs, Formula.toDNF_or, List.map_append, ih₁ hf.1, ih₂ hf.2]
  | and f₁ f₂ ih₁ ih₂ =>
    simp only [Formula.restrictLocs, Formula.toDNF_and, List.map_flatMap, List.map_map,
      Function.comp_def, List.map_append]
    rw [← ih₁ hf.1, ← ih₂ hf.2, List.flatMap_map]
    simp only [List.map_map, Function.comp_def]
  | reset f ih =>
    simp only [Formula.restrictLocs, Formula.toDNF_reset, List.map_map, Function.comp_def]
    rw [← ih hf, List.map_map]
    congr 1
    funext C
    simp only [Function.comp_def, List.map_map]
    congr 1
    funext a
    exact liftAtom_applyReset a
  | deactivate f ih =>
    simp only [Formula.restrictLocs, Formula.toDNF_deactivate, List.map_map, Function.comp_def]
    rw [← ih hf, List.map_map]
    congr 1
    funext C
    simp only [Function.comp_def, List.map_map]
    congr 1
    funext a
    exact liftAtom_applyDeactivate a

private def liftState {Q : Type*} {S : Finset Q} (s : State {q // q ∈ S}) : State Q :=
  (s.1.1, s.2)

private theorem liftState_injective {Q : Type*} {S : Finset Q} :
    Function.Injective (liftState (S := S)) := by
  rintro ⟨⟨q₁, h₁⟩, v₁⟩ ⟨⟨q₂, h₂⟩, v₂⟩ h
  simp only [liftState, Prod.mk.injEq] at h
  cases h.1
  cases h.2
  rfl

/-- Lift a configuration on `S` into `Q`. -/
noncomputable def liftConfig {Q : Type*} {S : Finset Q}
    (γ : Config {q // q ∈ S}) : Config Q := by
  classical
  exact γ.image liftState

/-- Membership in a lifted configuration. -/
theorem mem_liftConfig_iff {Q : Type*} {S : Finset Q}
    (γ : Config {q // q ∈ S}) (r : State Q) :
    r ∈ liftConfig γ ↔ ∃ h : r.1 ∈ S, (⟨r.1, h⟩, r.2) ∈ γ := by
  classical
  unfold liftConfig
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨q, hq⟩, v⟩, hmem, hEq⟩
    cases hEq
    exact ⟨hq, hmem⟩
  · rintro ⟨hq, hmem⟩
    exact ⟨(⟨r.1, hq⟩, r.2), hmem, rfl⟩

private theorem liftConfig_shift {Q : Type*} {S : Finset Q} (d : NNReal)
    (γ : Config {q // q ∈ S}) :
    liftConfig (Config.shift d γ) = Config.shift d (liftConfig γ) := by
  ext ⟨q, v⟩
  simp only [mem_liftConfig_iff, Config.mem_shift_iff]
  constructor
  · rintro ⟨hq, v₀, hmem, hEq⟩
    exact ⟨v₀, ⟨hq, hmem⟩, hEq⟩
  · rintro ⟨v₀, ⟨hq, hmem⟩, hEq⟩
    exact ⟨hq, v₀, hmem, hEq⟩

/-- Lifting preserves configuration width. -/
theorem liftConfig_width {Q : Type*} {S : Finset Q} (γ : Config {q // q ∈ S}) :
    Config.width (liftConfig γ) = Config.width γ := by
  classical
  rw [Config.width_eq_card_filter, Config.width_eq_card_filter]
  unfold liftConfig
  have hEq :
      (γ.image liftState).filter (fun s ↦ s.2.isActive) =
        (γ.filter fun s ↦ s.2.isActive).image liftState := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hact⟩
      exact ⟨s, ⟨hs, hact⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hact⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, hact⟩
  rw [hEq, Finset.card_image_of_injective _ liftState_injective]

private theorem satisfiableAt_map_liftAtom_iff {Q : Type*} {S : Finset Q}
    (C : Conjunct {q // q ∈ S}) (v : ClockVal) :
    Conjunct.SatisfiableAt (C.map liftAtom) v ↔ Conjunct.SatisfiableAt C v := by
  simp only [Conjunct.satisfiableAt_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor <;> intro h a ha <;> specialize h a ha <;> cases a <;> exact h

private theorem mem_minModel_map_liftAtom_iff {Q : Type*} {S : Finset Q}
    (C : Conjunct {q // q ∈ S}) (v : ClockVal) (r : State Q) :
    r ∈ Conjunct.minModel (C.map liftAtom) v ↔
      ∃ h : r.1 ∈ S, (⟨r.1, h⟩, r.2) ∈ Conjunct.minModel C v := by
  rcases r with ⟨rq, rv⟩
  simp only [Conjunct.mem_minModel_iff, List.mem_map]
  constructor
  · rintro (⟨⟨a, ha, hEq⟩, hv⟩ | ⟨⟨a, ha, hEq⟩, hv⟩ | ⟨⟨a, ha, hEq⟩, hv⟩)
    · cases a <;> simp only [liftAtom, Atom.loc.injEq, reduceCtorEq] at hEq
      rename_i q'
      cases hEq
      exact ⟨q'.2, Or.inl ⟨ha, hv⟩⟩
    · cases a <;> simp only [liftAtom, Atom.resetLoc.injEq, reduceCtorEq] at hEq
      rename_i q'
      cases hEq
      exact ⟨q'.2, Or.inr (Or.inl ⟨ha, hv⟩)⟩
    · cases a <;> simp only [liftAtom, Atom.deactivateLoc.injEq, reduceCtorEq] at hEq
      rename_i q'
      cases hEq
      exact ⟨q'.2, Or.inr (Or.inr ⟨ha, hv⟩)⟩
  · rintro ⟨hr, (⟨ha, hv⟩ | ⟨ha, hv⟩ | ⟨ha, hv⟩)⟩
    · exact Or.inl ⟨⟨.loc ⟨rq, hr⟩, ha, rfl⟩, hv⟩
    · exact Or.inr (Or.inl ⟨⟨.resetLoc ⟨rq, hr⟩, ha, rfl⟩, hv⟩)
    · exact Or.inr (Or.inr ⟨⟨.deactivateLoc ⟨rq, hr⟩, ha, rfl⟩, hv⟩)

/-- Parameterized `cl(φ)` 1-ATA (`deactNext = true` for `mtlToATA`, `false` for literal). -/
def mtlToATARestricted [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α) :
    OneATA {q : MTLLoc α // q ∈ mtlClosure φ} α :=
  OneATA.ofFormulaTrans
    ⟨.init, mem_mtlClosure_init φ⟩
    ∅
    (fun q a ↦ (mtlLocDelta deactNext φ q.1 a).restrictLocs
      (mtlLocDelta_locsIn_closure deactNext φ q.2 a))

/-- `mtlToATA φ` is `mtlToATARestricted true φ`. -/
theorem mtlToATA_eq_restricted [DecidableEq α] (φ : MTLFormula α) :
    mtlToATA φ = mtlToATARestricted true φ := by rfl

/-- `mtlToATALiteral φ` is `mtlToATARestricted false φ`. -/
theorem mtlToATALiteral_eq_restricted [DecidableEq α] (φ : MTLFormula α) :
    mtlToATALiteral φ = mtlToATARestricted false φ := by rfl

/-- Initial location of `mtlToATARestricted`. -/
@[simp]
theorem mtlToATARestricted_init [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α) :
    (mtlToATARestricted deactNext φ).init = ⟨.init, mem_mtlClosure_init φ⟩ := by
  simp [mtlToATARestricted]

/-- Accepting locations of `mtlToATARestricted`. -/
@[simp]
theorem mtlToATARestricted_accepting [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α) :
    (mtlToATARestricted deactNext φ).accepting = ∅ := by
  simp [mtlToATARestricted]

/-- Runs of the restricted `cl(φ)` 1-ATA correspond to lifted runs of `mtlToATAFull`. -/
theorem run_restricted_iff_full [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α)
    (w : TimedWord α) (γ : Config {q : MTLLoc α // q ∈ mtlClosure φ}) :
    ∀ γ', (mtlToATARestricted deactNext φ).Run w γ γ' ↔
      (mtlToATAFull deactNext φ).Run w (liftConfig γ) (liftConfig γ') := by
  classical
  have hstep : ∀ d a (γ₁ γ₂ : Config {q : MTLLoc α // q ∈ mtlClosure φ}),
      (mtlToATARestricted deactNext φ).Step d a γ₁ γ₂ ↔
        (mtlToATAFull deactNext φ).Step d a (liftConfig γ₁) (liftConfig γ₂) := by
    intro d a γ₁ γ₂
    simp only [OneATA.step_iff, OneATA.discreteStep_iff]
    rw [← liftConfig_shift]
    constructor
    · rintro ⟨ch, hmem, hsat, hγ₂⟩
      let chFull : State (MTLLoc α) → Conjunct (MTLLoc α) := fun s ↦
        if h : s.1 ∈ mtlClosure φ then (ch (⟨s.1, h⟩, s.2)).map liftAtom else []
      refine ⟨chFull, ?_, ?_, ?_⟩
      · intro s hs
        rw [mem_liftConfig_iff] at hs
        rcases hs with ⟨hS, hs'⟩
        simp only [chFull, hS, ↓reduceDIte]
        have hC := hmem (⟨s.1, hS⟩, s.2) hs'
        simp only [mtlToATAFull_trans, mtlToATARestricted, OneATA.ofFormulaTrans_trans] at hC ⊢
        rw [← toDNF_restrictLocs_map_lift _ (mtlLocDelta_locsIn_closure deactNext φ hS a)]
        exact List.mem_map_of_mem hC
      · intro s hs
        rw [mem_liftConfig_iff] at hs
        rcases hs with ⟨hS, hs'⟩
        simp only [chFull, hS, ↓reduceDIte]
        exact (satisfiableAt_map_liftAtom_iff _ _).2 (hsat _ hs')
      · intro r
        rw [mem_liftConfig_iff]
        constructor
        · rintro ⟨hrS, hr⟩
          obtain ⟨s, hs, hrs⟩ := (hγ₂ _).1 hr
          refine ⟨liftState s, (mem_liftConfig_iff _ _).2 ⟨s.1.2, hs⟩, ?_⟩
          simp only [chFull, liftState, s.1.2, ↓reduceDIte]
          exact (mem_minModel_map_liftAtom_iff _ _ _).2 ⟨hrS, hrs⟩
        · rintro ⟨s, hs, hrs⟩
          rw [mem_liftConfig_iff] at hs
          rcases hs with ⟨hS, hs'⟩
          simp only [chFull, hS, ↓reduceDIte] at hrs
          rcases (mem_minModel_map_liftAtom_iff _ _ _).1 hrs with ⟨hrS, hrs'⟩
          exact ⟨hrS, (hγ₂ _).2 ⟨(⟨s.1, hS⟩, s.2), hs', hrs'⟩⟩
    · rintro ⟨chFull, hmem, hsat, hγ₂⟩
      have hex : ∀ s : State {q : MTLLoc α // q ∈ mtlClosure φ},
          s ∈ Config.shift d γ₁ →
          ∃ C ∈ (mtlToATARestricted deactNext φ).trans s.1 a,
            C.map liftAtom = chFull (liftState s) := by
        intro s hs
        have hsFull : liftState s ∈ liftConfig (Config.shift d γ₁) :=
          (mem_liftConfig_iff _ _).2 ⟨s.1.2, hs⟩
        have hC := hmem (liftState s) hsFull
        simp only [mtlToATAFull_trans, mtlToATARestricted, OneATA.ofFormulaTrans_trans] at hC ⊢
        dsimp only [liftState] at hC
        rw [← toDNF_restrictLocs_map_lift _ (mtlLocDelta_locsIn_closure deactNext φ s.1.2 a)] at hC
        exact List.mem_map.1 hC
      let ch : State {q : MTLLoc α // q ∈ mtlClosure φ} →
          Conjunct {q : MTLLoc α // q ∈ mtlClosure φ} :=
        fun s ↦ if h : s ∈ Config.shift d γ₁ then (hex s h).choose else []
      refine ⟨ch, ?_, ?_, ?_⟩
      · intro s hs
        simp only [ch, hs, ↓reduceDIte]
        exact (hex s hs).choose_spec.1
      · intro s hs
        simp only [ch, hs, ↓reduceDIte]
        rw [← satisfiableAt_map_liftAtom_iff, (hex s hs).choose_spec.2]
        exact hsat (liftState s) ((mem_liftConfig_iff _ _).2 ⟨s.1.2, hs⟩)
      · intro r
        have hrFull := hγ₂ (liftState r)
        rw [mem_liftConfig_iff] at hrFull
        constructor
        · intro hr
          obtain ⟨s, hs, hrs⟩ := hrFull.1 ⟨r.1.2, hr⟩
          rw [mem_liftConfig_iff] at hs
          rcases hs with ⟨hS, hs'⟩
          refine ⟨(⟨s.1, hS⟩, s.2), hs', ?_⟩
          simp only [ch, hs', ↓reduceDIte]
          have hmap := (hex (⟨s.1, hS⟩, s.2) hs').choose_spec.2
          have hmem' : liftState r ∈
              Conjunct.minModel ((hex (⟨s.1, hS⟩, s.2) hs').choose.map liftAtom) s.2 := by
            rwa [hmap]
          rcases (mem_minModel_map_liftAtom_iff _ _ _).1 hmem' with ⟨_, h⟩
          exact h
        · rintro ⟨s, hs, hrs⟩
          simp only [ch, hs, ↓reduceDIte] at hrs
          have hmap := (hex s hs).choose_spec.2
          have hmem' : liftState r ∈ Conjunct.minModel (chFull (liftState s)) s.2 := by
            rw [← hmap]
            exact (mem_minModel_map_liftAtom_iff _ _ _).2 ⟨r.1.2, hrs⟩
          exact (hrFull.2 ⟨liftState s, (mem_liftConfig_iff _ _).2 ⟨s.1.2, hs⟩, hmem'⟩).2
  induction w generalizing γ with
  | nil =>
    intro γ'
    simp only [OneATA.run_nil_iff]
    constructor
    · rintro rfl; rfl
    · intro h
      ext r
      have := Finset.ext_iff.1 h (liftState r)
      simpa [mem_liftConfig_iff, liftState] using this
  | cons da rest ih =>
    rcases da with ⟨d, a⟩
    intro γ'
    simp only [OneATA.run_cons_iff]
    constructor
    · rintro ⟨γ₁, hs, hr⟩
      exact ⟨liftConfig γ₁, (hstep d a γ γ₁).1 hs, (ih γ₁ γ').1 hr⟩
    · rintro ⟨γ₁Full, hsFull, hrFull⟩
      have hdom : ∀ r ∈ γ₁Full, r.1 ∈ mtlClosure φ := by
        rw [OneATA.step_iff, OneATA.discreteStep_iff] at hsFull
        rcases hsFull with ⟨ch, hmem, _, hγ₁⟩
        intro r hr
        obtain ⟨s, hs, hrs⟩ := (hγ₁ r).1 hr
        have hC := hmem s hs
        rw [← liftConfig_shift, mem_liftConfig_iff] at hs
        rcases hs with ⟨hS, _⟩
        simp only [mtlToATAFull_trans] at hC
        rw [← toDNF_restrictLocs_map_lift _ (mtlLocDelta_locsIn_closure deactNext φ hS a)] at hC
        rcases List.mem_map.1 hC with ⟨C₀, _, hEq⟩
        rw [← hEq] at hrs
        exact ((mem_minModel_map_liftAtom_iff C₀ s.2 r).1 hrs).1
      let γ₁ : Config {q : MTLLoc α // q ∈ mtlClosure φ} :=
        γ₁Full.attach.image fun s ↦ (⟨s.1.1, hdom s.1 s.2⟩, s.1.2)
      have hlift : liftConfig γ₁ = γ₁Full := by
        ext ⟨q, v⟩
        rw [mem_liftConfig_iff]
        simp only [γ₁, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨hq, s', hs', hpair⟩
          rcases s' with ⟨q', v'⟩
          simp only [Prod.mk.injEq, Subtype.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl⟩
          exact hs'
        · intro hmem
          exact ⟨hdom _ hmem, (q, v), hmem, rfl⟩
      rw [← hlift] at hsFull hrFull
      exact ⟨γ₁, (hstep d a γ γ₁).2 hsFull, (ih γ₁ γ').2 hrFull⟩

private theorem mtlToATARestricted_lang_eq [DecidableEq α] (deactNext : Bool) (φ : MTLFormula α) :
    (mtlToATARestricted deactNext φ).Lang = φ.Lang := by
  rw [← mtlToATAFull_lang_eq deactNext φ]
  ext w
  simp only [OneATA.mem_lang_iff, OneATA.acceptsFrom_iff, Config.isAccepting_iff,
    mtlToATARestricted_accepting, mtlToATARestricted_init,
    mtlToATAFull_accepting, mtlToATAFull_init]
  have hinit : liftConfig (Config.init (⟨MTLLoc.init, mem_mtlClosure_init φ⟩ :
      {q : MTLLoc α // q ∈ mtlClosure φ})) = Config.init (MTLLoc.init : MTLLoc α) := by
    ext ⟨q, v⟩
    rw [mem_liftConfig_iff]
    simp only [Config.mem_init_iff, Prod.mk.injEq, Subtype.mk.injEq]
    constructor
    · rintro ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨mem_mtlClosure_init φ, rfl, rfl⟩
  constructor
  · rintro ⟨γf, hrun, hacc⟩
    have hrun' := (run_restricted_iff_full deactNext φ w _ γf).1 hrun
    rw [hinit] at hrun'
    refine ⟨liftConfig γf, hrun', ?_⟩
    intro s hs
    rcases (mem_liftConfig_iff γf s).1 hs with ⟨hS, hs'⟩
    exact hacc (⟨s.1, hS⟩, s.2) hs'
  · rintro ⟨γf, hrun, hacc⟩
    have hempty : γf = ∅ := by
      ext s
      simp only [Finset.notMem_empty, iff_false]
      intro hs
      exact hacc s hs
    subst hempty
    have hliftEmpty : liftConfig (∅ : Config {q : MTLLoc α // q ∈ mtlClosure φ}) = ∅ := by
      ext r
      simp [mem_liftConfig_iff]
    rw [← hinit, ← hliftEmpty] at hrun
    exact ⟨∅, (run_restricted_iff_full deactNext φ w _ ∅).2 hrun,
      (Config.isAccepting_iff _ _).1 (Config.isAccepting_empty _)⟩

/-- **Lemma 3.1 (`lem:constcorr`, `main.tex:305-307`)**: For any MTL formula `φ`, the constructed
1-ATA `𝒜'_φ` with deactivation recognizes the exact same language as `φ`: `L(𝒜'_φ) = L(φ)`. -/
theorem mtlToATA_lang_eq [DecidableEq α] (φ : MTLFormula α) :
    (mtlToATA φ).Lang = φ.Lang :=
  mtlToATARestricted_lang_eq true φ

/-- **Lemma 3.1 (`lem:constcorr`)** also holds verbatim for the literal Appendix A (`main.tex:1346`)
variant `mtlToATALiteral φ`. -/
theorem mtlToATALiteral_lang_eq [DecidableEq α] (φ : MTLFormula α) :
    (mtlToATALiteral φ).Lang = φ.Lang :=
  mtlToATARestricted_lang_eq false φ

end

end Papers.arxiv_2501_17576
