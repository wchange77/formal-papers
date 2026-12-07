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

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One-Clock Alternating Timed Automata with Deactivation

This module formalizes the syntax and operational semantics of one-clock alternating timed automata
(1-ATAs) extended with a clock deactivation operator from Section 2 (`def:1-ata`) of Patricia
Bouyer, B Srivathsan, and Vaishnavi Vishwanath, *"Model-checking real-time systems: revisiting the
alternating automaton route"* (`arXiv:2501.17576`).

## Main definitions

* `Papers.arxiv_2501_17576.Interval`: natural-endpoint clock constraint intervals (`[a,b]`,
  `[a,b)`, `(a,b]`, `(a,b)`, `[a,∞)`, `(a,∞)`).
* `Papers.arxiv_2501_17576.ClockVal`: clock valuations `ℝ≥0 ∪ {⊥}` (`active` or `inactive`).
* `Papers.arxiv_2501_17576.Formula`: positive Boolean transition formulas `Φ(Q)` with reset
  `x.φ` and deactivation `x̄.φ`.
* `Papers.arxiv_2501_17576.Atom`, `Conjunct`, `DNF`: disjunctive normal form representation of
  transition formulas and `Formula.toDNF`.
* `Papers.arxiv_2501_17576.OneATA`: 1-clock alternating timed automata (`def:1-ata`).
* `Papers.arxiv_2501_17576.Config`, `OneATA.DiscreteStep`, `OneATA.Step`, `OneATA.Run`,
  `OneATA.Lang`, `OneATA.HasWidth`: configurations, timed/discrete transitions, runs, languages,
  and bounded width.

## Main results

* `Formula.toDNF_sat_iff`: `Formula.toDNF` preserves satisfaction on every set of states and clock
  valuation.
* `Conjunct.isMinimalModel_iff`: characterization of minimal models of a DNF disjunct.
* `OneATA.acceptsFrom_union_iff`: alternation splits acceptance across configuration unions.
* `exampleA1_accepts_eg` and `exampleA1_rejects_unit`: concrete verification of `𝒜₁`
  (Fig. 1, Example 2.2).
-/

public section

namespace Papers.arxiv_2501_17576

/-! ### Clock Intervals -/

/-- A timing interval with natural-number endpoints from `ℐ`: `[a, b]`, `[a, b)`, `(a, b]`,
`(a, b)`, `[a, ∞)`, or `(a, ∞)`. -/
@[ext]
structure Interval where
  /-- The lower endpoint `a ∈ ℕ`. -/
  lower : ℕ
  /-- Whether the lower endpoint is closed (`true` for `[a, ...`, `false` for `(a, ...`). -/
  lowerClosed : Bool
  /-- Optional upper endpoint `(b, closed)` where `none` represents `+∞`. -/
  upper : Option (ℕ × Bool)
  deriving DecidableEq, Repr

namespace Interval

/-- The closed interval `[a, b]`. -/
def closed (a b : ℕ) : Interval := ⟨a, true, some (b, true)⟩

/-- The half-open interval `[a, b)`. -/
def closedOpen (a b : ℕ) : Interval := ⟨a, true, some (b, false)⟩

/-- The half-open interval `(a, b]`. -/
def openClosed (a b : ℕ) : Interval := ⟨a, false, some (b, true)⟩

/-- The open interval `(a, b)`. -/
def openOpen (a b : ℕ) : Interval := ⟨a, false, some (b, false)⟩

/-- The unbounded closed interval `[a, ∞)`. -/
def ge (a : ℕ) : Interval := ⟨a, true, none⟩

/-- The unbounded open interval `(a, ∞)`. -/
def gt (a : ℕ) : Interval := ⟨a, false, none⟩

/-- The unconstrained non-negative interval `[0, ∞)`. -/
def univ : Interval := ge 0

/-- Membership of a real number `r` in the interval `I`. -/
def mem (I : Interval) (r : ℝ) : Prop :=
  (if I.lowerClosed then (I.lower : ℝ) ≤ r else (I.lower : ℝ) < r) ∧
  match I.upper with
  | none => True
  | some (b, true) => r ≤ (b : ℝ)
  | some (b, false) => r < (b : ℝ)

/-- Characterization of interval membership in terms of endpoints. -/
theorem mem_iff (I : Interval) (r : ℝ) :
    I.mem r ↔
      (if I.lowerClosed then (I.lower : ℝ) ≤ r else (I.lower : ℝ) < r) ∧
      match I.upper with
      | none => True
      | some (b, true) => r ≤ (b : ℝ)
      | some (b, false) => r < (b : ℝ) := by rfl

/-- The largest natural constant appearing as an endpoint of `I`. -/
def maxConst (I : Interval) : ℕ :=
  match I.upper with
  | none => I.lower
  | some (b, _) => max I.lower b

@[simp]
theorem mem_univ_iff (r : ℝ) : Interval.univ.mem r ↔ 0 ≤ r := by
  simp [univ, ge, mem]

theorem mem_closed_iff (a b : ℕ) (r : ℝ) :
    (closed a b).mem r ↔ (a : ℝ) ≤ r ∧ r ≤ (b : ℝ) := by
  simp [closed, mem]

theorem mem_closedOpen_iff (a b : ℕ) (r : ℝ) :
    (closedOpen a b).mem r ↔ (a : ℝ) ≤ r ∧ r < (b : ℝ) := by
  simp [closedOpen, mem]

theorem mem_openClosed_iff (a b : ℕ) (r : ℝ) :
    (openClosed a b).mem r ↔ (a : ℝ) < r ∧ r ≤ (b : ℝ) := by
  simp [openClosed, mem]

theorem mem_openOpen_iff (a b : ℕ) (r : ℝ) :
    (openOpen a b).mem r ↔ (a : ℝ) < r ∧ r < (b : ℝ) := by
  simp [openOpen, mem]

theorem mem_ge_iff (a : ℕ) (r : ℝ) : (ge a).mem r ↔ (a : ℝ) ≤ r := by
  simp [ge, mem]

theorem mem_gt_iff (a : ℕ) (r : ℝ) : (gt a).mem r ↔ (a : ℝ) < r := by
  simp [gt, mem]

/-- Membership of `0` in an interval is decidable by comparing endpoints. -/
def memZeroBool (I : Interval) : Bool :=
  (I.lowerClosed && I.lower == 0) &&
  match I.upper with
  | none => true
  | some (_, true) => true
  | some (b, false) => 0 < b

theorem memZeroBool_eq_true_iff (I : Interval) : I.memZeroBool = true ↔ I.mem 0 := by
  unfold memZeroBool mem
  cases I.lowerClosed <;> cases I.upper with
  | none => simp
  | some p =>
    rcases p with ⟨b, uc⟩
    cases uc <;> simp

theorem lower_le_maxConst (I : Interval) : I.lower ≤ I.maxConst := by
  unfold maxConst
  cases I.upper with
  | none => exact le_rfl
  | some p => exact le_max_left _ _

theorem upper_le_maxConst {I : Interval} {b : ℕ} {c : Bool} (h : I.upper = some (b, c)) :
    b ≤ I.maxConst := by
  unfold maxConst
  rw [h]
  exact le_max_right _ _

end Interval

/-! ### Clock Valuations -/

/-- A valuation of the single clock of a 1-ATA: either an active non-negative real value `v ∈ ℝ≥0`
or the inactive sentinel `⊥`. -/
inductive ClockVal : Type
  /-- Active clock with non-negative real value. -/
  | active (v : NNReal)
  /-- Inactive (deactivated) clock `⊥`. -/
  | inactive

namespace ClockVal

/-- Advance an active clock by delay `d ≥ 0`, leaving an inactive clock unchanged. -/
def addDelay (d : NNReal) : ClockVal → ClockVal
  | active v => active (v + d)
  | inactive => inactive

/-- Whether a clock valuation is active. -/
def isActive : ClockVal → Bool
  | active _ => true
  | inactive => false

/-- Satisfaction of an interval guard `I` by a clock valuation `v`: inactive clocks satisfy every
interval guard (`v = ⊥ ∨ v ∈ I`). -/
def satInterval (v : ClockVal) (I : Interval) : Prop :=
  match v with
  | inactive => True
  | active r => I.mem (r : ℝ)

@[simp]
theorem addDelay_active (d v : NNReal) : addDelay d (active v) = active (v + d) := by rfl

@[simp]
theorem addDelay_inactive (d : NNReal) : addDelay d inactive = inactive := by rfl

@[simp]
theorem addDelay_zero (v : ClockVal) : addDelay 0 v = v := by
  cases v <;> simp [addDelay]

theorem addDelay_add (d₁ d₂ : NNReal) (v : ClockVal) :
    addDelay d₂ (addDelay d₁ v) = addDelay (d₁ + d₂) v := by
  cases v <;> simp [addDelay, add_assoc]

theorem addDelay_injective (d : NNReal) : Function.Injective (addDelay d) := by
  intro v₁ v₂ h
  cases v₁ with
  | active r₁ =>
    cases v₂ with
    | active r₂ =>
      simp only [addDelay_active, active.injEq, add_left_inj] at h
      exact congrArg active h
    | inactive => simp only [addDelay_active, addDelay_inactive, reduceCtorEq] at h
  | inactive =>
    cases v₂ with
    | active r₂ => simp only [addDelay_inactive, addDelay_active, reduceCtorEq] at h
    | inactive => rfl

@[simp]
theorem isActive_active (v : NNReal) : isActive (active v) = true := by rfl

@[simp]
theorem isActive_inactive : isActive inactive = false := by rfl

@[simp]
theorem isActive_addDelay (d : NNReal) (v : ClockVal) : isActive (addDelay d v) = isActive v := by
  cases v <;> rfl

@[simp]
theorem satInterval_inactive (I : Interval) : satInterval inactive I := by trivial

@[simp]
theorem satInterval_active (r : NNReal) (I : Interval) :
    satInterval (active r) I ↔ I.mem (r : ℝ) := by rfl

@[simp]
theorem satInterval_univ (v : ClockVal) : satInterval v Interval.univ := by
  cases v with
  | inactive => trivial
  | active r => exact (Interval.mem_univ_iff _).2 r.coe_nonneg

end ClockVal

/-! ### Transition Formulas `Φ(Q)` and Disjunctive Normal Form -/

/-- Positive Boolean transition formulas `Φ(Q)` with interval guards, clock reset `x.φ`, and clock
deactivation `x̄.φ`. -/
inductive Formula (Q : Type*) : Type _
  /-- Truth constant `true`. -/
  | tt
  /-- Falsity constant `false`. -/
  | ff
  /-- Control location atom `q`. -/
  | loc (q : Q)
  /-- Clock interval guard `I`. -/
  | guard (I : Interval)
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : Formula Q)
  /-- Disjunction `φ₁ ∨ φ₂`. -/
  | or (φ₁ φ₂ : Formula Q)
  /-- Clock reset `x.φ`. -/
  | reset (φ : Formula Q)
  /-- Clock deactivation `x̄.φ`. -/
  | deactivate (φ : Formula Q)

namespace Formula

variable {Q : Type*}

/-- Satisfaction relation `M ⊨_v φ` of a transition formula `φ ∈ Φ(Q)` by a set of states
`M ⊆ Q × Val` at clock valuation `v`. -/
def Sat (M : Set (Q × ClockVal)) : ClockVal → Formula Q → Prop
  | _, tt => True
  | _, ff => False
  | v, loc q => (q, v) ∈ M
  | v, guard I => v.satInterval I
  | v, and φ₁ φ₂ => Sat M v φ₁ ∧ Sat M v φ₂
  | v, or φ₁ φ₂ => Sat M v φ₁ ∨ Sat M v φ₂
  | _, reset φ => Sat M (.active 0) φ
  | _, deactivate φ => Sat M .inactive φ

@[simp]
theorem sat_tt (M : Set (Q × ClockVal)) (v : ClockVal) : Sat M v tt := by trivial

@[simp]
theorem sat_ff (M : Set (Q × ClockVal)) (v : ClockVal) : ¬ Sat M v ff := by exact id

@[simp]
theorem sat_loc (M : Set (Q × ClockVal)) (v : ClockVal) (q : Q) :
    Sat M v (loc q) ↔ (q, v) ∈ M := by rfl

@[simp]
theorem sat_guard (M : Set (Q × ClockVal)) (v : ClockVal) (I : Interval) :
    Sat M v (guard I) ↔ v.satInterval I := by rfl

theorem sat_and_iff (M : Set (Q × ClockVal)) (v : ClockVal) (φ₁ φ₂ : Formula Q) :
    Sat M v (and φ₁ φ₂) ↔ Sat M v φ₁ ∧ Sat M v φ₂ := by rfl

theorem sat_or_iff (M : Set (Q × ClockVal)) (v : ClockVal) (φ₁ φ₂ : Formula Q) :
    Sat M v (or φ₁ φ₂) ↔ Sat M v φ₁ ∨ Sat M v φ₂ := by rfl

@[simp]
theorem sat_reset (M : Set (Q × ClockVal)) (v : ClockVal) (φ : Formula Q) :
    Sat M v (reset φ) ↔ Sat M (.active 0) φ := by rfl

@[simp]
theorem sat_deactivate (M : Set (Q × ClockVal)) (v : ClockVal) (φ : Formula Q) :
    Sat M v (deactivate φ) ↔ Sat M .inactive φ := by rfl

/-- Satisfaction of positive formulas is monotone in the state set `M`. -/
theorem Sat.mono {M₁ M₂ : Set (Q × ClockVal)} (hsub : M₁ ⊆ M₂) {v : ClockVal} {φ : Formula Q}
    (h : Sat M₁ v φ) : Sat M₂ v φ := by
  induction φ generalizing v with
  | tt => trivial
  | ff => exact h.elim
  | loc q => exact hsub h
  | guard I => exact h
  | and φ₁ φ₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or φ₁ φ₂ ih₁ ih₂ => exact h.elim (fun h1 ↦ Or.inl (ih₁ h1)) (fun h2 ↦ Or.inr (ih₂ h2))
  | reset φ ih => exact ih h
  | deactivate φ ih => exact ih h

/-- Minimal model of `φ` on valuation `v`: `M ⊨_v φ` and no proper subset `M' ⊂ M` satisfies
`φ` on `v`. -/
def IsMinimalModel (M : Finset (Q × ClockVal)) (v : ClockVal) (φ : Formula Q) : Prop :=
  Sat (M : Set (Q × ClockVal)) v φ ∧
    ∀ M' : Finset (Q × ClockVal), M' ⊂ M → ¬ Sat (M' : Set (Q × ClockVal)) v φ

/-- Largest natural constant appearing in any interval guard of `φ`. -/
def maxConst : Formula Q → ℕ
  | tt => 0
  | ff => 0
  | loc _ => 0
  | guard I => I.maxConst
  | and φ₁ φ₂ => max (maxConst φ₁) (maxConst φ₂)
  | or φ₁ φ₂ => max (maxConst φ₁) (maxConst φ₂)
  | reset φ => maxConst φ
  | deactivate φ => maxConst φ

end Formula

/-- Atomic conjunct appearing in a DNF disjunct of a 1-ATA transition formula. -/
inductive Atom (Q : Type*) : Type _
  /-- Location atom `q` preserving the current clock value. -/
  | loc (q : Q)
  /-- Reset atom `x.q` setting the clock to `0`. -/
  | resetLoc (q : Q)
  /-- Deactivation atom `x̄.q` setting the clock to `⊥`. -/
  | deactivateLoc (q : Q)
  /-- Interval guard `I` on the current clock value. -/
  | guard (I : Interval)
  /-- Falsity atom `false`. -/
  | ff
  deriving DecidableEq

/-- A single disjunct in disjunctive normal form: a conjunction of atoms. -/
abbrev Conjunct (Q : Type*) := List (Atom Q)

/-- A transition formula in disjunctive normal form: a disjunction of conjuncts. -/
abbrev DNF (Q : Type*) := List (Conjunct Q)

namespace Atom

variable {Q : Type*}

/-- Embed an atom into `Formula Q`. -/
def toFormula : Atom Q → Formula Q
  | loc q => .loc q
  | resetLoc q => .reset (.loc q)
  | deactivateLoc q => .deactivate (.loc q)
  | guard I => .guard I
  | ff => .ff

/-- Largest natural constant in an atom. -/
def maxConst : Atom Q → ℕ
  | guard I => I.maxConst
  | _ => 0

@[simp] theorem maxConst_loc (q : Q) : (Atom.loc q).maxConst = 0 := by rfl
@[simp] theorem maxConst_resetLoc (q : Q) : (Atom.resetLoc q).maxConst = 0 := by rfl
@[simp] theorem maxConst_deactivateLoc (q : Q) : (Atom.deactivateLoc q).maxConst = 0 := by rfl
@[simp] theorem maxConst_guard (I : Interval) :
    (Atom.guard (Q := Q) I).maxConst = I.maxConst := by rfl
@[simp] theorem maxConst_ff : (Atom.ff (Q := Q)).maxConst = 0 := by rfl

/-- Apply clock reset `x.` to an atom. -/
def applyReset : Atom Q → Atom Q
  | loc q => resetLoc q
  | resetLoc q => resetLoc q
  | deactivateLoc q => deactivateLoc q
  | guard I => if I.memZeroBool then guard Interval.univ else ff
  | ff => ff

/-- Apply clock deactivation `x̄.` to an atom. -/
def applyDeactivate : Atom Q → Atom Q
  | loc q => deactivateLoc q
  | resetLoc q => resetLoc q
  | deactivateLoc q => deactivateLoc q
  | guard _ => guard Interval.univ
  | ff => ff

theorem sat_applyReset_iff (M : Set (Q × ClockVal)) (v : ClockVal) (a : Atom Q) :
    (a.applyReset.toFormula).Sat M v ↔ a.toFormula.Sat M (.active 0) := by
  cases a with
  | loc q => simp [applyReset, toFormula]
  | resetLoc q => simp [applyReset, toFormula]
  | deactivateLoc q => simp [applyReset, toFormula]
  | guard I =>
    cases h : I.memZeroBool with
    | true =>
      simp only [applyReset, h, ↓reduceIte, toFormula, Formula.sat_guard, ClockVal.satInterval_univ,
        ClockVal.satInterval_active, NNReal.coe_zero, true_iff]
      exact (Interval.memZeroBool_eq_true_iff I).1 h
    | false =>
      simp only [applyReset, h, Bool.false_eq_true, ↓reduceIte, toFormula, Formula.sat_ff,
        Formula.sat_guard, ClockVal.satInterval_active, NNReal.coe_zero, false_iff]
      intro hmem
      have ht := (Interval.memZeroBool_eq_true_iff I).2 hmem
      rw [h] at ht
      cases ht
  | ff => simp [applyReset, toFormula]

theorem sat_applyDeactivate_iff (M : Set (Q × ClockVal)) (v : ClockVal) (a : Atom Q) :
    (a.applyDeactivate.toFormula).Sat M v ↔ a.toFormula.Sat M .inactive := by
  cases a <;> simp [applyDeactivate, toFormula]

theorem maxConst_applyReset_le (a : Atom Q) : a.applyReset.maxConst ≤ a.maxConst := by
  cases a with
  | guard I =>
    cases h : I.memZeroBool <;>
      simp [applyReset, h, maxConst, Interval.maxConst, Interval.univ, Interval.ge]
  | _ => simp [applyReset, maxConst]

theorem maxConst_applyDeactivate_le (a : Atom Q) : a.applyDeactivate.maxConst ≤ a.maxConst := by
  cases a <;> simp [applyDeactivate, maxConst, Interval.maxConst, Interval.univ, Interval.ge]

@[simp]
theorem applyReset_loc (q : Q) : (Atom.loc q).applyReset = .resetLoc q := by rfl

@[simp]
theorem applyReset_resetLoc (q : Q) : (Atom.resetLoc q).applyReset = .resetLoc q := by rfl

@[simp]
theorem applyReset_deactivateLoc (q : Q) :
    (Atom.deactivateLoc q).applyReset = .deactivateLoc q := by rfl

@[simp]
theorem applyReset_guard (I : Interval) :
    (Atom.guard (Q := Q) I).applyReset = if I.memZeroBool then .guard Interval.univ else .ff := by
  rfl

@[simp]
theorem applyReset_ff : (Atom.ff (Q := Q)).applyReset = .ff := by rfl

@[simp]
theorem applyDeactivate_loc (q : Q) : (Atom.loc q).applyDeactivate = .deactivateLoc q := by rfl

@[simp]
theorem applyDeactivate_resetLoc (q : Q) : (Atom.resetLoc q).applyDeactivate = .resetLoc q := by rfl

@[simp]
theorem applyDeactivate_deactivateLoc (q : Q) :
    (Atom.deactivateLoc q).applyDeactivate = .deactivateLoc q := by rfl

@[simp]
theorem applyDeactivate_guard (I : Interval) :
    (Atom.guard (Q := Q) I).applyDeactivate = .guard Interval.univ := by rfl

@[simp]
theorem applyDeactivate_ff : (Atom.ff (Q := Q)).applyDeactivate = .ff := by rfl

end Atom

namespace Conjunct

variable {Q : Type*}

/-- Embed a conjunct into `Formula Q`. -/
def toFormula : Conjunct Q → Formula Q
  | [] => .tt
  | a :: rest => .and a.toFormula (toFormula rest)

/-- Largest natural constant appearing in a conjunct. -/
def maxConst : Conjunct Q → ℕ
  | [] => 0
  | a :: rest => max a.maxConst (maxConst rest)

@[simp]
theorem maxConst_nil : Conjunct.maxConst ([] : Conjunct Q) = 0 := by rfl

@[simp]
theorem maxConst_cons (a : Atom Q) (rest : Conjunct Q) :
    Conjunct.maxConst (a :: rest) = max a.maxConst (Conjunct.maxConst rest) := by rfl

theorem maxConst_of_mem {C : Conjunct Q} {a : Atom Q} (ha : a ∈ C) :
    a.maxConst ≤ Conjunct.maxConst C := by
  induction C with
  | nil => cases ha
  | cons a' rest ih =>
    simp only [List.mem_cons] at ha
    simp only [maxConst_cons]
    rcases ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

/-- Whether all guard/falsity atoms in `C` are satisfied at valuation `v`. -/
def SatisfiableAt (C : Conjunct Q) (v : ClockVal) : Prop :=
  ∀ a ∈ C, match a with
    | .ff => False
    | .guard I => v.satInterval I
    | _ => True

/-- The unique minimal set of target states generated by a satisfiable conjunct `C` on `v`. -/
noncomputable def minModel (C : Conjunct Q) (v : ClockVal) : Finset (Q × ClockVal) := by
  classical
  exact C.foldr (fun a acc ↦ match a with
    | .loc q => insert (q, v) acc
    | .resetLoc q => insert (q, ClockVal.active 0) acc
    | .deactivateLoc q => insert (q, ClockVal.inactive) acc
    | .guard _ => acc
    | .ff => acc) ∅

theorem mem_minModel_iff (C : Conjunct Q) (v : ClockVal) (s : Q × ClockVal) :
    s ∈ Conjunct.minModel C v ↔
      (.loc s.1 ∈ C ∧ s.2 = v) ∨
      (.resetLoc s.1 ∈ C ∧ s.2 = .active 0) ∨
      (.deactivateLoc s.1 ∈ C ∧ s.2 = .inactive) := by
  classical
  induction C with
  | nil => simp [minModel]
  | cons a rest ih =>
    cases a with
    | loc q =>
      change s ∈ insert (q, v) (Conjunct.minModel rest v) ↔ _
      rw [Finset.mem_insert, ih]
      rcases s with ⟨q', v'⟩
      simp only [Prod.mk.injEq, List.mem_cons, Atom.loc.injEq, reduceCtorEq, false_or]
      tauto
    | resetLoc q =>
      change s ∈ insert (q, ClockVal.active 0) (Conjunct.minModel rest v) ↔ _
      rw [Finset.mem_insert, ih]
      rcases s with ⟨q', v'⟩
      simp only [Prod.mk.injEq, List.mem_cons, Atom.resetLoc.injEq, reduceCtorEq, false_or]
      tauto
    | deactivateLoc q =>
      change s ∈ insert (q, ClockVal.inactive) (Conjunct.minModel rest v) ↔ _
      rw [Finset.mem_insert, ih]
      rcases s with ⟨q', v'⟩
      simp only [Prod.mk.injEq, List.mem_cons, Atom.deactivateLoc.injEq, reduceCtorEq, false_or]
      tauto
    | guard I =>
      change s ∈ Conjunct.minModel rest v ↔ _
      rw [ih]
      simp only [List.mem_cons, reduceCtorEq, false_or]
    | ff =>
      change s ∈ Conjunct.minModel rest v ↔ _
      rw [ih]
      simp only [List.mem_cons, reduceCtorEq, false_or]

theorem toFormula_sat_iff (C : Conjunct Q) (M : Set (Q × ClockVal)) (v : ClockVal) :
    (Conjunct.toFormula C).Sat M v ↔ ∀ a ∈ C, a.toFormula.Sat M v := by
  induction C with
  | nil => simp [toFormula]
  | cons a rest ih =>
    simp only [toFormula, Formula.sat_and_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem sat_iff_satisfiableAt_and_subset (C : Conjunct Q) (M : Set (Q × ClockVal)) (v : ClockVal) :
    (Conjunct.toFormula C).Sat M v ↔
      Conjunct.SatisfiableAt C v ∧ (Conjunct.minModel C v : Set (Q × ClockVal)) ⊆ M := by
  rw [toFormula_sat_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a ha
      have ha' := h a ha
      cases a with
      | ff => exact ha'
      | guard I => exact ha'
      | _ => trivial
    · rintro ⟨q, w⟩ hs
      rw [Finset.mem_coe, mem_minModel_iff] at hs
      rcases hs with ⟨hloc, rfl⟩ | ⟨hres, rfl⟩ | ⟨hdeact, rfl⟩
      · exact h (.loc q) hloc
      · exact h (.resetLoc q) hres
      · exact h (.deactivateLoc q) hdeact
  · rintro ⟨hsat, hsub⟩ a ha
    cases a with
    | loc q =>
      exact hsub (Finset.mem_coe.2 ((mem_minModel_iff C v (q, v)).2 (Or.inl ⟨ha, rfl⟩)))
    | resetLoc q =>
      exact hsub (Finset.mem_coe.2 ((mem_minModel_iff C v (q, .active 0)).2
        (Or.inr (Or.inl ⟨ha, rfl⟩))))
    | deactivateLoc q =>
      exact hsub (Finset.mem_coe.2 ((mem_minModel_iff C v (q, .inactive)).2
        (Or.inr (Or.inr ⟨ha, rfl⟩))))
    | guard I => exact hsat (.guard I) ha
    | ff => exact (hsat .ff ha).elim

/-- A finite set `M` is a minimal model of a DNF conjunct `C` on `v` if and only if `C` is
satisfiable at `v` and `M = Conjunct.minModel C v`. -/
theorem isMinimalModel_iff (C : Conjunct Q) (M : Finset (Q × ClockVal)) (v : ClockVal) :
    (Conjunct.toFormula C).IsMinimalModel M v ↔
      Conjunct.SatisfiableAt C v ∧ M = Conjunct.minModel C v := by
  constructor
  · rintro ⟨hsat, hmin⟩
    rw [sat_iff_satisfiableAt_and_subset] at hsat
    refine ⟨hsat.1, ?_⟩
    have hsub : Conjunct.minModel C v ⊆ M := Finset.coe_subset.1 hsat.2
    by_contra hne
    have hssub : Conjunct.minModel C v ⊂ M := ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm hne⟩
    exact hmin (Conjunct.minModel C v) hssub
      ((sat_iff_satisfiableAt_and_subset C _ v).2 ⟨hsat.1, Set.Subset.rfl⟩)
  · rintro ⟨hsat, rfl⟩
    refine ⟨(sat_iff_satisfiableAt_and_subset C _ v).2 ⟨hsat, Set.Subset.rfl⟩, ?_⟩
    intro M' hssub hM'
    rw [sat_iff_satisfiableAt_and_subset] at hM'
    exact hssub.not_subset (Finset.coe_subset.1 hM'.2)

theorem toFormula_sat_append_iff (C₁ C₂ : Conjunct Q) (M : Set (Q × ClockVal)) (v : ClockVal) :
    (Conjunct.toFormula (C₁ ++ C₂)).Sat M v ↔
      (Conjunct.toFormula C₁).Sat M v ∧ (Conjunct.toFormula C₂).Sat M v := by
  simp only [toFormula_sat_iff, List.mem_append]
  constructor
  · intro h
    exact ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩
  · rintro ⟨h1, h2⟩ a (ha | ha)
    · exact h1 a ha
    · exact h2 a ha

theorem minModel_append [DecidableEq (Q × ClockVal)] (C₁ C₂ : Conjunct Q) (v : ClockVal) :
    Conjunct.minModel (C₁ ++ C₂) v = Conjunct.minModel C₁ v ∪ Conjunct.minModel C₂ v := by
  ext s
  simp only [Finset.mem_union, mem_minModel_iff, List.mem_append]
  tauto

theorem satisfiableAt_append_iff (C₁ C₂ : Conjunct Q) (v : ClockVal) :
    Conjunct.SatisfiableAt (C₁ ++ C₂) v ↔
      Conjunct.SatisfiableAt C₁ v ∧ Conjunct.SatisfiableAt C₂ v := by
  simp only [SatisfiableAt, List.mem_append]
  constructor
  · intro h
    exact ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩
  · rintro ⟨h1, h2⟩ a (ha | ha)
    · exact h1 a ha
    · exact h2 a ha

theorem maxConst_append (C₁ C₂ : Conjunct Q) :
    Conjunct.maxConst (C₁ ++ C₂) = max (Conjunct.maxConst C₁) (Conjunct.maxConst C₂) := by
  induction C₁ with
  | nil => simp [maxConst]
  | cons a rest ih => simp [maxConst, ih, max_assoc]

theorem maxConst_map_applyReset_le (C : Conjunct Q) :
    Conjunct.maxConst (C.map Atom.applyReset) ≤ Conjunct.maxConst C := by
  induction C with
  | nil => simp [maxConst]
  | cons a rest ih =>
    simp only [List.map_cons, maxConst]
    exact max_le_max (Atom.maxConst_applyReset_le a) ih

theorem maxConst_map_applyDeactivate_le (C : Conjunct Q) :
    Conjunct.maxConst (C.map Atom.applyDeactivate) ≤ Conjunct.maxConst C := by
  induction C with
  | nil => simp [maxConst]
  | cons a rest ih =>
    simp only [List.map_cons, maxConst]
    exact max_le_max (Atom.maxConst_applyDeactivate_le a) ih

theorem sat_map_applyReset_iff (C : Conjunct Q) (M : Set (Q × ClockVal)) (v : ClockVal) :
    (Conjunct.toFormula (C.map Atom.applyReset)).Sat M v ↔
      (Conjunct.toFormula C).Sat M (.active 0) := by
  simp only [toFormula_sat_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Atom.sat_applyReset_iff]

theorem sat_map_applyDeactivate_iff (C : Conjunct Q) (M : Set (Q × ClockVal)) (v : ClockVal) :
    (Conjunct.toFormula (C.map Atom.applyDeactivate)).Sat M v ↔
      (Conjunct.toFormula C).Sat M .inactive := by
  simp only [toFormula_sat_iff, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Atom.sat_applyDeactivate_iff]

/-- Characterization of `Conjunct.SatisfiableAt` by its constituent atoms. -/
theorem satisfiableAt_iff (C : Conjunct Q) (v : ClockVal) :
    Conjunct.SatisfiableAt C v ↔
      ∀ a ∈ C, match a with
        | .ff => False
        | .guard I => v.satInterval I
        | _ => True := by rfl

end Conjunct

namespace DNF

variable {Q : Type*}

/-- Embed a DNF formula into `Formula Q`. -/
def toFormula : DNF Q → Formula Q
  | [] => .ff
  | C :: rest => .or (Conjunct.toFormula C) (toFormula rest)

/-- Largest natural constant appearing in a DNF formula. -/
def maxConst : DNF Q → ℕ
  | [] => 0
  | C :: rest => max (Conjunct.maxConst C) (maxConst rest)

@[simp]
theorem maxConst_nil : DNF.maxConst ([] : DNF Q) = 0 := by rfl

@[simp]
theorem maxConst_cons (C : Conjunct Q) (rest : DNF Q) :
    DNF.maxConst (C :: rest) = max (Conjunct.maxConst C) (DNF.maxConst rest) := by rfl

theorem toFormula_sat_iff (D : DNF Q) (M : Set (Q × ClockVal)) (v : ClockVal) :
    (DNF.toFormula D).Sat M v ↔ ∃ C ∈ D, (Conjunct.toFormula C).Sat M v := by
  induction D with
  | nil => simp [toFormula]
  | cons C rest ih =>
    simp only [toFormula, Formula.sat_or_iff, ih, List.mem_cons, exists_eq_or_imp]

theorem maxConst_append (D₁ D₂ : DNF Q) :
    DNF.maxConst (D₁ ++ D₂) = max (DNF.maxConst D₁) (DNF.maxConst D₂) := by
  induction D₁ with
  | nil => simp [maxConst]
  | cons C rest ih => simp [maxConst, ih, max_assoc]

theorem maxConst_of_mem {D : DNF Q} {C : Conjunct Q} (hC : C ∈ D) :
    Conjunct.maxConst C ≤ DNF.maxConst D := by
  induction D with
  | nil => cases hC
  | cons C' rest ih =>
    simp only [List.mem_cons] at hC
    simp only [maxConst]
    rcases hC with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

theorem maxConst_le_of_forall {D : DNF Q} {M : ℕ} (h : ∀ C ∈ D, Conjunct.maxConst C ≤ M) :
    DNF.maxConst D ≤ M := by
  induction D with
  | nil => simp [maxConst]
  | cons C rest ih =>
    simp only [maxConst]
    exact max_le (h C List.mem_cons_self) (ih fun C' hC' ↦ h C' (List.mem_cons_of_mem C hC'))

end DNF

namespace Formula

variable {Q : Type*}

/-- Convert an arbitrary transition formula `φ ∈ Φ(Q)` into an equivalent disjunctive normal form
by pushing `x.` and `x̄.` down to atoms and distributing conjunctions over disjunctions. -/
def toDNF : Formula Q → DNF Q
  | tt => [[]]
  | ff => []
  | loc q => [[.loc q]]
  | guard I => [[.guard I]]
  | or φ₁ φ₂ => toDNF φ₁ ++ toDNF φ₂
  | and φ₁ φ₂ => (toDNF φ₁).flatMap fun C₁ ↦ (toDNF φ₂).map fun C₂ ↦ C₁ ++ C₂
  | reset φ => (toDNF φ).map (List.map Atom.applyReset)
  | deactivate φ => (toDNF φ).map (List.map Atom.applyDeactivate)

/-- `Formula.toDNF` preserves satisfaction on every state set `M` and clock valuation `v`. -/
theorem toDNF_sat_iff (φ : Formula Q) (M : Set (Q × ClockVal)) (v : ClockVal) :
    (DNF.toFormula φ.toDNF).Sat M v ↔ φ.Sat M v := by
  induction φ generalizing v with
  | tt => simp [toDNF, DNF.toFormula, Conjunct.toFormula, Formula.sat_or_iff]
  | ff => simp [toDNF, DNF.toFormula]
  | loc q =>
    simp [toDNF, DNF.toFormula, Conjunct.toFormula, Atom.toFormula,
      Formula.sat_or_iff, Formula.sat_and_iff]
  | guard I =>
    simp [toDNF, DNF.toFormula, Conjunct.toFormula, Atom.toFormula,
      Formula.sat_or_iff, Formula.sat_and_iff]
  | or φ₁ φ₂ ih₁ ih₂ =>
    rw [toDNF, DNF.toFormula_sat_iff]
    simp only [List.mem_append]
    rw [Formula.sat_or_iff, ← ih₁, ← ih₂, DNF.toFormula_sat_iff, DNF.toFormula_sat_iff]
    constructor
    · rintro ⟨C, hC | hC, hsat⟩
      · exact Or.inl ⟨C, hC, hsat⟩
      · exact Or.inr ⟨C, hC, hsat⟩
    · rintro (⟨C, hC, hsat⟩ | ⟨C, hC, hsat⟩)
      · exact ⟨C, Or.inl hC, hsat⟩
      · exact ⟨C, Or.inr hC, hsat⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    rw [toDNF, DNF.toFormula_sat_iff, Formula.sat_and_iff, ← ih₁, ← ih₂,
      DNF.toFormula_sat_iff, DNF.toFormula_sat_iff]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨C, ⟨C₁, hC₁, C₂, hC₂, rfl⟩, hsat⟩
      rw [Conjunct.toFormula_sat_append_iff] at hsat
      exact ⟨⟨C₁, hC₁, hsat.1⟩, ⟨C₂, hC₂, hsat.2⟩⟩
    · rintro ⟨⟨C₁, hC₁, h1⟩, ⟨C₂, hC₂, h2⟩⟩
      exact ⟨C₁ ++ C₂, ⟨C₁, hC₁, C₂, hC₂, rfl⟩,
        (Conjunct.toFormula_sat_append_iff C₁ C₂ M v).2 ⟨h1, h2⟩⟩
  | reset φ ih =>
    rw [toDNF, DNF.toFormula_sat_iff, Formula.sat_reset, ← ih, DNF.toFormula_sat_iff]
    simp only [List.mem_map, exists_exists_and_eq_and, Conjunct.sat_map_applyReset_iff]
  | deactivate φ ih =>
    rw [toDNF, DNF.toFormula_sat_iff, Formula.sat_deactivate, ← ih, DNF.toFormula_sat_iff]
    simp only [List.mem_map, exists_exists_and_eq_and, Conjunct.sat_map_applyDeactivate_iff]

/-- `Formula.toDNF` does not increase the largest interval constant. -/
theorem maxConst_toDNF_le (φ : Formula Q) : DNF.maxConst φ.toDNF ≤ φ.maxConst := by
  induction φ with
  | tt => simp [toDNF, maxConst]
  | ff => simp [toDNF, maxConst]
  | loc q => simp [toDNF, maxConst]
  | guard I => simp [toDNF, maxConst]
  | or φ₁ φ₂ ih₁ ih₂ =>
    rw [toDNF, DNF.maxConst_append]
    exact max_le_max ih₁ ih₂
  | and φ₁ φ₂ ih₁ ih₂ =>
    apply DNF.maxConst_le_of_forall
    intro C hC
    simp only [toDNF, List.mem_flatMap, List.mem_map] at hC
    rcases hC with ⟨C₁, hC₁, C₂, hC₂, rfl⟩
    rw [Conjunct.maxConst_append]
    exact max_le_max (le_trans (DNF.maxConst_of_mem hC₁) ih₁)
      (le_trans (DNF.maxConst_of_mem hC₂) ih₂)
  | reset φ ih =>
    apply DNF.maxConst_le_of_forall
    intro C hC
    simp only [toDNF, List.mem_map] at hC
    rcases hC with ⟨C₀, hC₀, rfl⟩
    exact le_trans (Conjunct.maxConst_map_applyReset_le C₀)
      (le_trans (DNF.maxConst_of_mem hC₀) ih)
  | deactivate φ ih =>
    apply DNF.maxConst_le_of_forall
    intro C hC
    simp only [toDNF, List.mem_map] at hC
    rcases hC with ⟨C₀, hC₀, rfl⟩
    exact le_trans (Conjunct.maxConst_map_applyDeactivate_le C₀)
      (le_trans (DNF.maxConst_of_mem hC₀) ih)

@[simp]
theorem toDNF_tt : (Formula.tt (Q := Q)).toDNF = [[]] := by rfl

@[simp]
theorem toDNF_ff : (Formula.ff (Q := Q)).toDNF = [] := by rfl

@[simp]
theorem toDNF_loc (q : Q) : (Formula.loc q).toDNF = [[.loc q]] := by rfl

@[simp]
theorem toDNF_guard (I : Interval) : (Formula.guard (Q := Q) I).toDNF = [[.guard I]] := by rfl

@[simp]
theorem toDNF_or (φ₁ φ₂ : Formula Q) : (Formula.or φ₁ φ₂).toDNF = φ₁.toDNF ++ φ₂.toDNF := by rfl

@[simp]
theorem toDNF_and (φ₁ φ₂ : Formula Q) :
    (Formula.and φ₁ φ₂).toDNF =
      φ₁.toDNF.flatMap fun C₁ ↦ φ₂.toDNF.map fun C₂ ↦ C₁ ++ C₂ := by rfl

@[simp]
theorem toDNF_reset (φ : Formula Q) :
    (Formula.reset φ).toDNF = φ.toDNF.map (List.map Atom.applyReset) := by rfl

@[simp]
theorem toDNF_deactivate (φ : Formula Q) :
    (Formula.deactivate φ).toDNF = φ.toDNF.map (List.map Atom.applyDeactivate) := by rfl

end Formula

/-! ### 1-ATA Definition and Semantics (`def:1-ata`) -/

/-- A one-clock alternating timed automaton (1-ATA) with deactivation (`def:1-ata`):
`𝒜 = (Q, Σ, q₀, F, δ)` where `δ(q, a)` is given in disjunctive normal form. Missing transitions
correspond to the empty DNF `[]` (equivalent to `false`). -/
structure OneATA (Q : Type*) (α : Type*) where
  /-- The initial control location `q₀ ∈ Q`. -/
  init : Q
  /-- The set of accepting locations `F ⊆ Q`. -/
  accepting : Set Q
  /-- The transition function `δ : Q → α → DNF Q`. -/
  trans : Q → α → DNF Q

/-- Construct a 1-ATA from arbitrary transition formulas `δ : Q → α → Formula Q` by converting
each transition to DNF. -/
def OneATA.ofFormulaTrans {Q α : Type*} (init : Q) (accepting : Set Q)
    (δ : Q → α → Formula Q) : OneATA Q α where
  init := init
  accepting := accepting
  trans q a := (δ q a).toDNF

@[simp]
theorem OneATA.ofFormulaTrans_init {Q α : Type*} (init : Q) (accepting : Set Q)
    (δ : Q → α → Formula Q) : (OneATA.ofFormulaTrans init accepting δ).init = init := by rfl

@[simp]
theorem OneATA.ofFormulaTrans_accepting {Q α : Type*} (init : Q) (accepting : Set Q)
    (δ : Q → α → Formula Q) :
    (OneATA.ofFormulaTrans init accepting δ).accepting = accepting := by rfl

@[simp]
theorem OneATA.ofFormulaTrans_trans {Q α : Type*} (init : Q) (accepting : Set Q)
    (δ : Q → α → Formula Q) (q : Q) (a : α) :
    (OneATA.ofFormulaTrans init accepting δ).trans q a = (δ q a).toDNF := by rfl

/-- A state of a 1-ATA is a pair `(q, v) ∈ Q × Val`. -/
abbrev State (Q : Type*) := Q × ClockVal

/-- A configuration `γ` of a 1-ATA is a finite set of states. -/
abbrev Config (Q : Type*) := Finset (State Q)

/-- A finite timed word `(d₁, a₁) … (dₙ, aₙ)` with non-negative time delays `dᵢ ∈ ℝ≥0`. -/
abbrev TimedWord (α : Type*) := List (NNReal × α)

namespace Config

variable {Q : Type*}

/-- The initial configuration `γ₀ = {(q₀, 0)}`. -/
def init (q₀ : Q) : Config Q := {(q₀, .active 0)}

/-- A configuration `γ` is accepting iff every state `(q, v) ∈ γ` has `q ∈ F`. In particular,
the empty configuration `∅` is accepting. -/
def IsAccepting (F : Set Q) (γ : Config Q) : Prop :=
  ∀ s ∈ γ, s.1 ∈ F

/-- Timed transition `γ + d`: advances every active clock in `γ` by `d ≥ 0` and leaves inactive
states unchanged. -/
noncomputable def shift (d : NNReal) (γ : Config Q) : Config Q := by
  classical
  exact γ.image fun s ↦ (s.1, s.2.addDelay d)

/-- The width of a configuration `γ`: the number of active states in `γ`. -/
def width (γ : Config Q) : ℕ :=
  (γ.filter fun s ↦ s.2.isActive).card

@[simp]
theorem isAccepting_empty (F : Set Q) : IsAccepting F (∅ : Config Q) := by
  intro s hs
  cases hs

theorem isAccepting_mono {F : Set Q} {γ₁ γ₂ : Config Q} (hsub : γ₁ ⊆ γ₂)
    (h : IsAccepting F γ₂) : IsAccepting F γ₁ :=
  fun s hs ↦ h s (hsub hs)

theorem isAccepting_union_iff [DecidableEq (State Q)] (F : Set Q) (γ₁ γ₂ : Config Q) :
    IsAccepting F (γ₁ ∪ γ₂) ↔ IsAccepting F γ₁ ∧ IsAccepting F γ₂ := by
  simp only [IsAccepting, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun s hs ↦ h s (Or.inl hs), fun s hs ↦ h s (Or.inr hs)⟩
  · rintro ⟨h1, h2⟩ s (hs | hs)
    · exact h1 s hs
    · exact h2 s hs

theorem mem_shift_iff (d : NNReal) (γ : Config Q) (s : State Q) :
    s ∈ Config.shift d γ ↔ ∃ v, (s.1, v) ∈ γ ∧ s.2 = v.addDelay d := by
  classical
  unfold shift
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨q, v⟩, hmem, hEq⟩
    cases hEq
    exact ⟨v, hmem, rfl⟩
  · rintro ⟨v, hmem, hEq⟩
    refine ⟨(s.1, v), hmem, ?_⟩
    exact Prod.ext rfl hEq.symm

@[simp]
theorem shift_empty (d : NNReal) : Config.shift d (∅ : Config Q) = ∅ := by
  classical
  simp [shift]

@[simp]
theorem shift_zero (γ : Config Q) : Config.shift 0 γ = γ := by
  classical
  ext ⟨q, v⟩
  rw [mem_shift_iff]
  simp

theorem shift_add (d₁ d₂ : NNReal) (γ : Config Q) :
    Config.shift d₂ (Config.shift d₁ γ) = Config.shift (d₁ + d₂) γ := by
  classical
  ext ⟨q, v⟩
  simp only [mem_shift_iff]
  constructor
  · rintro ⟨v₁, ⟨v₀, hmem, rfl⟩, rfl⟩
    exact ⟨v₀, hmem, ClockVal.addDelay_add d₁ d₂ v₀⟩
  · rintro ⟨v₀, hmem, rfl⟩
    exact ⟨v₀.addDelay d₁, ⟨v₀, hmem, rfl⟩, (ClockVal.addDelay_add d₁ d₂ v₀).symm⟩

theorem shift_mono {d : NNReal} {γ₁ γ₂ : Config Q} (hsub : γ₁ ⊆ γ₂) :
    Config.shift d γ₁ ⊆ Config.shift d γ₂ := by
  classical
  intro s hs
  rw [mem_shift_iff] at hs ⊢
  rcases hs with ⟨v, hmem, hEq⟩
  exact ⟨v, hsub hmem, hEq⟩

theorem shift_union [DecidableEq (State Q)] (d : NNReal) (γ₁ γ₂ : Config Q) :
    Config.shift d (γ₁ ∪ γ₂) = Config.shift d γ₁ ∪ Config.shift d γ₂ := by
  ext s
  simp only [Finset.mem_union, mem_shift_iff]
  constructor
  · rintro ⟨v, hmem | hmem, hEq⟩
    · exact Or.inl ⟨v, hmem, hEq⟩
    · exact Or.inr ⟨v, hmem, hEq⟩
  · rintro (⟨v, hmem, hEq⟩ | ⟨v, hmem, hEq⟩)
    · exact ⟨v, Or.inl hmem, hEq⟩
    · exact ⟨v, Or.inr hmem, hEq⟩

theorem width_shift (d : NNReal) (γ : Config Q) :
    Config.width (Config.shift d γ) = Config.width γ := by
  classical
  unfold width shift
  have hEq :
      (γ.image fun s ↦ (s.1, s.2.addDelay d)).filter (fun s ↦ s.2.isActive) =
        (γ.filter fun s ↦ s.2.isActive).image (fun s ↦ (s.1, s.2.addDelay d)) := by
    ext ⟨q, v⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨q', v'⟩, hmem, hpair⟩, hact⟩
      cases hpair
      refine ⟨(q', v'), ⟨hmem, ?_⟩, rfl⟩
      simpa using hact
    · rintro ⟨⟨q', v'⟩, ⟨hmem, hact⟩, hpair⟩
      cases hpair
      refine ⟨⟨(q', v'), hmem, rfl⟩, ?_⟩
      simpa using hact
  rw [hEq, Finset.card_image_of_injective]
  intro s₁ s₂ h
  rcases s₁ with ⟨q₁, v₁⟩
  rcases s₂ with ⟨q₂, v₂⟩
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (ClockVal.addDelay_injective d h.2)

theorem width_union_le [DecidableEq (State Q)] (γ₁ γ₂ : Config Q) :
    Config.width (γ₁ ∪ γ₂) ≤ Config.width γ₁ + Config.width γ₂ := by
  unfold width
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

theorem width_singleton_active (q : Q) (v : NNReal) :
    Config.width ({(q, ClockVal.active v)} : Config Q) = 1 := by
  simp [width, Finset.filter_singleton]

theorem width_singleton_inactive (q : Q) :
    Config.width ({(q, ClockVal.inactive)} : Config Q) = 0 := by
  simp [width]

theorem width_empty : Config.width (∅ : Config Q) = 0 := by
  simp [width]

@[simp]
theorem mem_init_iff (q₀ : Q) (s : State Q) :
    s ∈ Config.init q₀ ↔ s = (q₀, .active 0) := by
  simp [init]

/-- Characterization of `Config.IsAccepting`. -/
theorem isAccepting_iff (F : Set Q) (γ : Config Q) :
    Config.IsAccepting F γ ↔ ∀ s ∈ γ, s.1 ∈ F := by rfl

/-- Characterization of `Config.width` as the cardinality of active states. -/
theorem width_eq_card_filter (γ : Config Q) :
    Config.width γ = (γ.filter fun s ↦ s.2.isActive).card := by rfl

end Config

namespace OneATA

variable {Q α : Type*}

/-- Whether `M` is an upper bound on all interval constants occurring in `A.trans`. -/
def ConstBoundedBy (A : OneATA Q α) (M : ℕ) : Prop :=
  ∀ q a, DNF.maxConst (A.trans q a) ≤ M

/-- Characterization of `OneATA.ConstBoundedBy`. -/
theorem constBoundedBy_iff (A : OneATA Q α) (M : ℕ) :
    A.ConstBoundedBy M ↔ ∀ q a, DNF.maxConst (A.trans q a) ≤ M := by rfl

/-- Discrete transition `γ —(a, C)→ γ'`: for each state `(q, v) ∈ γ`, choose a disjunct
`choose (q, v)` of `δ(q, a)` satisfiable at `v`, and take `γ'` to be the union of their
minimal models. -/
def DiscreteStep (A : OneATA Q α) (a : α) (γ γ' : Config Q) : Prop :=
  ∃ choose : State Q → Conjunct Q,
    (∀ s ∈ γ, choose s ∈ A.trans s.1 a) ∧
    (∀ s ∈ γ, Conjunct.SatisfiableAt (choose s) s.2) ∧
    ∀ r, r ∈ γ' ↔ ∃ s ∈ γ, r ∈ Conjunct.minModel (choose s) s.2

/-- Characterization of `DiscreteStep` via `Formula.IsMinimalModel` (`main.tex:227`). -/
theorem discreteStep_iff_exists_minimalModels (A : OneATA Q α) (a : α)
    (γ γ' : Config Q) :
    A.DiscreteStep a γ γ' ↔
      ∃ (choose : State Q → Conjunct Q) (M : State Q → Config Q),
        (∀ s ∈ γ, choose s ∈ A.trans s.1 a) ∧
        (∀ s ∈ γ, (Conjunct.toFormula (choose s)).IsMinimalModel (M s) s.2) ∧
        ∀ r, r ∈ γ' ↔ ∃ s ∈ γ, r ∈ M s := by
  constructor
  · rintro ⟨choose, hmem, hsat, hγ'⟩
    refine ⟨choose, fun s ↦ Conjunct.minModel (choose s) s.2, hmem, ?_, hγ'⟩
    intro s hs
    exact (Conjunct.isMinimalModel_iff _ _ _).2 ⟨hsat s hs, rfl⟩
  · rintro ⟨choose, M, hmem, hmin, hγ'⟩
    refine ⟨choose, hmem, fun s hs ↦ ((Conjunct.isMinimalModel_iff _ _ _).1 (hmin s hs)).1, ?_⟩
    intro r
    rw [hγ']
    constructor <;> rintro ⟨s, hs, hr⟩
    · refine ⟨s, hs, ?_⟩
      rwa [← ((Conjunct.isMinimalModel_iff _ _ _).1 (hmin s hs)).2]
    · refine ⟨s, hs, ?_⟩
      rwa [((Conjunct.isMinimalModel_iff _ _ _).1 (hmin s hs)).2]

/-- Combined timed-then-discrete transition `γ —(d, a)→ γ'`. -/
def Step (A : OneATA Q α) (d : NNReal) (a : α) (γ γ' : Config Q) : Prop :=
  A.DiscreteStep a (Config.shift d γ) γ'

/-- A run of `A` from `γ` to `γ'` on a timed word `w`. -/
def Run (A : OneATA Q α) : TimedWord α → Config Q → Config Q → Prop
  | [], γ, γ' => γ' = γ
  | (d, a) :: rest, γ, γ' => ∃ γ₁, A.Step d a γ γ₁ ∧ A.Run rest γ₁ γ'

/-- `A` has an accepting run from configuration `γ` on timed word `w`. -/
def AcceptsFrom (A : OneATA Q α) (γ : Config Q) (w : TimedWord α) : Prop :=
  ∃ γ', A.Run w γ γ' ∧ Config.IsAccepting A.accepting γ'

/-- The language `L(𝒜)` of timed words accepted by `A` from `γ₀ = {(q₀, 0)}`. -/
def Lang (A : OneATA Q α) : Set (TimedWord α) :=
  {w | A.AcceptsFrom (Config.init A.init) w}

/-- Reachable configurations of `A` from `γ₀ = {(q₀, 0)}` via timed and discrete transitions. -/
def Reachable (A : OneATA Q α) (γ : Config Q) : Prop :=
  ∃ w γ₁ d, A.Run w (Config.init A.init) γ₁ ∧ γ = Config.shift d γ₁

/-- A 1-ATA `A` has width `k` if every reachable configuration has at most `k` active states. -/
def HasWidth (A : OneATA Q α) (k : ℕ) : Prop :=
  ∀ γ, A.Reachable γ → Config.width γ ≤ k

theorem discreteStep_empty (A : OneATA Q α) (a : α) : A.DiscreteStep a ∅ ∅ := by
  classical
  refine ⟨fun _ ↦ [], ?_, ?_, ?_⟩ <;> simp

theorem step_empty (A : OneATA Q α) (d : NNReal) (a : α) : A.Step d a ∅ ∅ := by
  unfold Step
  rw [Config.shift_empty]
  exact discreteStep_empty A a

theorem run_empty (A : OneATA Q α) (w : TimedWord α) : A.Run w ∅ ∅ := by
  induction w with
  | nil => rfl
  | cons da rest ih =>
    rcases da with ⟨d, a⟩
    exact ⟨∅, step_empty A d a, ih⟩

theorem acceptsFrom_empty (A : OneATA Q α) (w : TimedWord α) : A.AcceptsFrom ∅ w :=
  ⟨∅, run_empty A w, Config.isAccepting_empty A.accepting⟩

/-- Subset monotonicity of discrete transitions: if `γ₁ ⊆ γ₂` and `γ₂ —a→ γ₂'`, then `γ₁ —a→ γ₁'`
for some `γ₁' ⊆ γ₂'`. -/
theorem discreteStep_mono {A : OneATA Q α} {a : α} {γ₁ γ₂ γ₂' : Config Q}
    (hsub : γ₁ ⊆ γ₂) (hstep : A.DiscreteStep a γ₂ γ₂') :
    ∃ γ₁', A.DiscreteStep a γ₁ γ₁' ∧ γ₁' ⊆ γ₂' := by
  classical
  rcases hstep with ⟨choose, hmem, hsat, hγ₂'⟩
  refine ⟨γ₁.biUnion fun s ↦ Conjunct.minModel (choose s) s.2,
    ⟨choose, fun s hs ↦ hmem s (hsub hs), fun s hs ↦ hsat s (hsub hs), ?_⟩, ?_⟩
  · intro r
    simp only [Finset.mem_biUnion]
  · intro r hr
    rw [Finset.mem_biUnion] at hr
    rcases hr with ⟨s, hs, hr⟩
    exact (hγ₂' r).2 ⟨s, hsub hs, hr⟩

/-- Subset monotonicity of timed-discrete steps. -/
theorem step_mono {A : OneATA Q α} {d : NNReal} {a : α} {γ₁ γ₂ γ₂' : Config Q}
    (hsub : γ₁ ⊆ γ₂) (hstep : A.Step d a γ₂ γ₂') :
    ∃ γ₁', A.Step d a γ₁ γ₁' ∧ γ₁' ⊆ γ₂' :=
  discreteStep_mono (Config.shift_mono hsub) hstep

/-- Subset monotonicity of runs. -/
theorem run_mono {A : OneATA Q α} {w : TimedWord α} {γ₁ γ₂ γ₂' : Config Q}
    (hsub : γ₁ ⊆ γ₂) (hrun : A.Run w γ₂ γ₂') :
    ∃ γ₁', A.Run w γ₁ γ₁' ∧ γ₁' ⊆ γ₂' := by
  induction w generalizing γ₁ γ₂ with
  | nil =>
    cases hrun
    exact ⟨γ₁, rfl, hsub⟩
  | cons da rest ih =>
    rcases da with ⟨d, a⟩
    rcases hrun with ⟨γmid, hstep, hrest⟩
    obtain ⟨γmid', hstep', hsub'⟩ := step_mono hsub hstep
    obtain ⟨γ₁', hrest', hsub''⟩ := ih hsub' hrest
    exact ⟨γ₁', ⟨γmid', hstep', hrest'⟩, hsub''⟩

/-- Subset monotonicity of acceptance: fewer obligations can always be discharged if more can. -/
theorem acceptsFrom_mono {A : OneATA Q α} {γ₁ γ₂ : Config Q} {w : TimedWord α}
    (hsub : γ₁ ⊆ γ₂) (hacc : A.AcceptsFrom γ₂ w) : A.AcceptsFrom γ₁ w := by
  rcases hacc with ⟨γ₂', hrun, hfin⟩
  obtain ⟨γ₁', hrun', hsub'⟩ := run_mono hsub hrun
  exact ⟨γ₁', hrun', Config.isAccepting_mono hsub' hfin⟩

/-- Alternation splits acceptance across unions of configurations. -/
theorem acceptsFrom_union_iff [DecidableEq (State Q)] (A : OneATA Q α) (γ₁ γ₂ : Config Q)
    (w : TimedWord α) :
    A.AcceptsFrom (γ₁ ∪ γ₂) w ↔ A.AcceptsFrom γ₁ w ∧ A.AcceptsFrom γ₂ w := by
  classical
  constructor
  · intro h
    exact ⟨acceptsFrom_mono Finset.subset_union_left h,
      acceptsFrom_mono Finset.subset_union_right h⟩
  · induction w generalizing γ₁ γ₂ with
    | nil =>
      rintro ⟨⟨γ₁', rfl, h1⟩, ⟨γ₂', rfl, h2⟩⟩
      refine ⟨γ₁' ∪ γ₂', rfl, ?_⟩
      intro s hs
      rcases Finset.mem_union.1 hs with hs | hs
      · exact h1 s hs
      · exact h2 s hs
    | cons da rest ih =>
      rcases da with ⟨d, a⟩
      rintro ⟨⟨γ₁f, ⟨γ₁m, hstep₁, hrun₁⟩, hfin₁⟩, ⟨γ₂f, ⟨γ₂m, hstep₂, hrun₂⟩, hfin₂⟩⟩
      rcases hstep₁ with ⟨ch₁, hmem₁, hsat₁, hγ₁m⟩
      rcases hstep₂ with ⟨ch₂, hmem₂, hsat₂, hγ₂m⟩
      let ch : State Q → Conjunct Q := fun s ↦ if s ∈ Config.shift d γ₁ then ch₁ s else ch₂ s
      let γm : Config Q :=
        (Config.shift d (γ₁ ∪ γ₂)).biUnion fun s ↦ Conjunct.minModel (ch s) s.2
      have hstep : A.Step d a (γ₁ ∪ γ₂) γm := by
        refine ⟨ch, ?_, ?_, ?_⟩
        · intro s hs
          rw [Config.shift_union, Finset.mem_union] at hs
          by_cases h1 : s ∈ Config.shift d γ₁
          · simp only [ch, h1, ↓reduceIte]
            exact hmem₁ s h1
          · simp only [ch, h1, ↓reduceIte]
            exact hmem₂ s (hs.resolve_left h1)
        · intro s hs
          rw [Config.shift_union, Finset.mem_union] at hs
          by_cases h1 : s ∈ Config.shift d γ₁
          · simp only [ch, h1, ↓reduceIte]
            exact hsat₁ s h1
          · simp only [ch, h1, ↓reduceIte]
            exact hsat₂ s (hs.resolve_left h1)
        · intro r
          simp only [γm, Finset.mem_biUnion]
      have hsub : γm ⊆ γ₁m ∪ γ₂m := by
        intro r hr
        rw [Finset.mem_biUnion] at hr
        rcases hr with ⟨s, hs, hrs⟩
        rw [Config.shift_union, Finset.mem_union] at hs
        rw [Finset.mem_union]
        by_cases h1 : s ∈ Config.shift d γ₁
        · left
          exact (hγ₁m r).2 ⟨s, h1, by simpa [ch, h1] using hrs⟩
        · right
          exact (hγ₂m r).2 ⟨s, hs.resolve_left h1, by simpa [ch, h1] using hrs⟩
      have haccUnion : A.AcceptsFrom (γ₁m ∪ γ₂m) rest :=
        ih γ₁m γ₂m ⟨⟨γ₁f, hrun₁, hfin₁⟩, ⟨γ₂f, hrun₂, hfin₂⟩⟩
      obtain ⟨γf, hrunf, hfinf⟩ := acceptsFrom_mono hsub haccUnion
      exact ⟨γf, ⟨γm, hstep, hrunf⟩, hfinf⟩

/-- Composition of runs along concatenated timed words. -/
theorem run_append {A : OneATA Q α} {w₁ w₂ : TimedWord α} {γ₀ γ₁ γ₂ : Config Q}
    (h₁ : A.Run w₁ γ₀ γ₁) (h₂ : A.Run w₂ γ₁ γ₂) : A.Run (w₁ ++ w₂) γ₀ γ₂ := by
  induction w₁ generalizing γ₀ with
  | nil =>
    cases h₁
    exact h₂
  | cons da rest ih =>
    rcases da with ⟨d, a⟩
    rcases h₁ with ⟨γmid, hstep, hrest⟩
    exact ⟨γmid, hstep, ih hrest⟩

theorem reachable_init (A : OneATA Q α) : A.Reachable (Config.init A.init) :=
  ⟨[], Config.init A.init, 0, rfl, (Config.shift_zero _).symm⟩

theorem hasWidth_iff_after_runs (A : OneATA Q α) (k : ℕ) :
    A.HasWidth k ↔ ∀ w γ, A.Run w (Config.init A.init) γ → Config.width γ ≤ k := by
  constructor
  · intro h w γ hrun
    exact h γ ⟨w, γ, 0, hrun, (Config.shift_zero γ).symm⟩
  · rintro h γ ⟨w, γ₁, d, hrun, rfl⟩
    rw [Config.width_shift]
    exact h w γ₁ hrun

/-- Characterization of `OneATA.DiscreteStep`. -/
theorem discreteStep_iff (A : OneATA Q α) (a : α) (γ γ' : Config Q) :
    A.DiscreteStep a γ γ' ↔
      ∃ choose : State Q → Conjunct Q,
        (∀ s ∈ γ, choose s ∈ A.trans s.1 a) ∧
        (∀ s ∈ γ, Conjunct.SatisfiableAt (choose s) s.2) ∧
        ∀ r, r ∈ γ' ↔ ∃ s ∈ γ, r ∈ Conjunct.minModel (choose s) s.2 := by rfl

/-- Characterization of `OneATA.Step`. -/
theorem step_iff (A : OneATA Q α) (d : NNReal) (a : α) (γ γ' : Config Q) :
    A.Step d a γ γ' ↔ A.DiscreteStep a (Config.shift d γ) γ' := by rfl

@[simp]
theorem run_nil_iff (A : OneATA Q α) (γ γ' : Config Q) : A.Run [] γ γ' ↔ γ' = γ := by rfl

/-- Characterization of `OneATA.Run` on a nonempty timed word. -/
theorem run_cons_iff (A : OneATA Q α) (d : NNReal) (a : α) (rest : TimedWord α)
    (γ γ' : Config Q) :
    A.Run ((d, a) :: rest) γ γ' ↔ ∃ γ₁, A.Step d a γ γ₁ ∧ A.Run rest γ₁ γ' := by rfl

/-- Characterization of `OneATA.AcceptsFrom`. -/
theorem acceptsFrom_iff (A : OneATA Q α) (γ : Config Q) (w : TimedWord α) :
    A.AcceptsFrom γ w ↔ ∃ γ', A.Run w γ γ' ∧ Config.IsAccepting A.accepting γ' := by rfl

@[simp]
theorem mem_lang_iff (A : OneATA Q α) (w : TimedWord α) :
    w ∈ A.Lang ↔ A.AcceptsFrom (Config.init A.init) w := by rfl

/-- Characterization of `OneATA.Reachable`. -/
theorem reachable_iff (A : OneATA Q α) (γ : Config Q) :
    A.Reachable γ ↔ ∃ w γ₁ d, A.Run w (Config.init A.init) γ₁ ∧ γ = Config.shift d γ₁ := by rfl

end OneATA

/-! ### Concrete Witness: Example `𝒜₁` (Fig. 1 and Example 2.2) -/

/-- Locations of the example 1-ATA `𝒜₁` from Fig. 1 (`main.tex:148-176`). -/
inductive ExampleA1Loc : Type
  /-- Initial accepting location `q₀`. -/
  | q0
  /-- Monitoring accepting location `q₁`. -/
  | q1
  /-- Rejecting sink location `q₂`. -/
  | q2
  deriving DecidableEq

/-- The example 1-ATA `𝒜₁` from Fig. 1 (`main.tex:148-176`), recognizing timed words over `{a}`
with no two `a`s at distance `1` apart. -/
def exampleA1 : OneATA ExampleA1Loc Unit where
  init := .q0
  accepting := {.q0, .q1}
  trans q _ :=
    match q with
    | .q0 => [[.loc .q0, .resetLoc .q1]]
    | .q1 =>
      [ [.guard (Interval.gt 1), .loc .q1],
        [.guard (Interval.closedOpen 0 1), .loc .q1],
        [.guard (Interval.closed 1 1), .loc .q2] ]
    | .q2 => [[.loc .q2]]

/-- Verification of Example 2.2 (`eg:run-of-A1`, `main.tex:241-250`): the timed word
`(0.5, a)(0.7, a)` is accepted by `𝒜₁`. -/
theorem exampleA1_accepts_eg :
    [((1 / 2 : NNReal), ()), ((7 / 10 : NNReal), ())] ∈ exampleA1.Lang := by
  classical
  let d1 : NNReal := 1 / 2
  let d2 : NNReal := 7 / 10
  let d12 : NNReal := d1 + d2
  let γ₁ : Config ExampleA1Loc := {(.q0, .active d1), (.q1, .active 0)}
  let γ₂ : Config ExampleA1Loc := {(.q0, .active d12), (.q1, .active 0), (.q1, .active d2)}
  refine ⟨γ₂, ⟨γ₁, ?_, ⟨γ₂, ?_, rfl⟩⟩, ?_⟩
  · refine ⟨fun _ ↦ [.loc .q0, .resetLoc .q1], ?_, ?_, ?_⟩
    · intro s hs
      rw [Config.mem_shift_iff] at hs
      rcases hs with ⟨v, hv, _⟩
      simp only [Config.init, Finset.mem_singleton] at hv
      have hq : s.1 = .q0 := congrArg Prod.fst hv
      simp [exampleA1, hq]
    · intro s _ a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> trivial
    · rintro ⟨qs, vs⟩
      simp only [γ₁, Finset.mem_insert, Finset.mem_singleton, Config.mem_shift_iff, Config.init,
        Conjunct.mem_minModel_iff, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (h | h)
        · cases h
          exact ⟨(.q0, .active d1), ⟨.active 0, rfl, by simp [d1]⟩, Or.inl ⟨Or.inl rfl, rfl⟩⟩
        · cases h
          exact ⟨(.q0, .active d1), ⟨.active 0, rfl, by simp [d1]⟩,
            Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)⟩
      · rintro ⟨⟨q, v⟩, ⟨v₀, hv₀, hEq⟩, hmod⟩
        rcases Prod.mk.inj hv₀ with ⟨rfl, rfl⟩
        simp only [ClockVal.addDelay_active, zero_add] at hEq
        subst hEq
        rcases hmod with ⟨(h1 | h2), hval⟩ | ⟨(h1 | h2), hval⟩ | ⟨(h1 | h2), hval⟩
        · cases h1; left; exact Prod.ext rfl hval
        · cases h2
        · cases h1
        · cases h2; right; exact Prod.ext rfl hval
        · cases h1
        · cases h2
  · let ch : State ExampleA1Loc → Conjunct ExampleA1Loc := fun s ↦
      match s.1 with
      | .q0 => [.loc .q0, .resetLoc .q1]
      | .q1 => [.guard (Interval.closedOpen 0 1), .loc .q1]
      | .q2 => [.loc .q2]
    refine ⟨ch, ?_, ?_, ?_⟩
    · intro s _
      cases hq : s.1 <;> simp [ch, exampleA1, hq]
    · intro s hs a ha
      rw [Config.mem_shift_iff] at hs
      rcases hs with ⟨v, hv, hEq⟩
      simp only [γ₁, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · rcases Prod.mk.inj hv with ⟨hq, rfl⟩
        simp only [ch, hq, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> trivial
      · rcases Prod.mk.inj hv with ⟨hq, rfl⟩
        simp only [ch, hq, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · change s.2.satInterval (Interval.closedOpen 0 1)
          rw [hEq, ClockVal.addDelay_active, zero_add, ClockVal.satInterval_active,
            Interval.mem_closedOpen_iff]
          constructor <;> norm_num
        · trivial
    · rintro ⟨qs, vs⟩
      simp only [γ₂, Finset.mem_insert, Finset.mem_singleton, Config.mem_shift_iff, γ₁]
      constructor
      · rintro (h | h | h)
        · cases h
          refine ⟨(.q0, .active d12), ⟨.active d1, Or.inl rfl, rfl⟩, ?_⟩
          rw [Conjunct.mem_minModel_iff]
          exact Or.inl ⟨by simp [ch], rfl⟩
        · cases h
          refine ⟨(.q0, .active d12), ⟨.active d1, Or.inl rfl, rfl⟩, ?_⟩
          rw [Conjunct.mem_minModel_iff]
          exact Or.inr (Or.inl ⟨by simp [ch], rfl⟩)
        · cases h
          refine ⟨(.q1, .active d2), ⟨.active 0, Or.inr rfl, by simp [d2]⟩, ?_⟩
          rw [Conjunct.mem_minModel_iff]
          exact Or.inl ⟨by simp [ch], rfl⟩
      · rintro ⟨⟨q, v⟩, ⟨v₀, hv₀, hEq⟩, hmod⟩
        rcases hv₀ with hv₀ | hv₀
        · rcases Prod.mk.inj hv₀ with ⟨rfl, rfl⟩
          simp only [ClockVal.addDelay_active] at hEq
          subst hEq
          rw [Conjunct.mem_minModel_iff] at hmod
          simp only [ch, List.mem_cons, List.not_mem_nil, Atom.loc.injEq, Atom.resetLoc.injEq,
            reduceCtorEq, or_false, false_or, false_and] at hmod
          rcases hmod with ⟨rfl, hval⟩ | ⟨rfl, hval⟩
          · left; exact Prod.ext rfl hval
          · right; left; exact Prod.ext rfl hval
        · rcases Prod.mk.inj hv₀ with ⟨rfl, rfl⟩
          simp only [ClockVal.addDelay_active, zero_add] at hEq
          subst hEq
          rw [Conjunct.mem_minModel_iff] at hmod
          simp only [ch, List.mem_cons, List.not_mem_nil, Atom.loc.injEq, reduceCtorEq, or_false,
            false_or, false_and] at hmod
          rcases hmod with ⟨rfl, hval⟩
          right; right; exact Prod.ext rfl hval
  · intro s hs
    simp only [γ₂, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> simp [exampleA1]

/-- Negative witness for `𝒜₁`: `(0.5, a)(1, a)` has two `a`s at distance `1` and is rejected. -/
theorem exampleA1_rejects_unit :
    [((1 / 2 : NNReal), ()), ((1 : NNReal), ())] ∉ exampleA1.Lang := by
  rintro ⟨γ₂, ⟨γ₁, hstep₁, ⟨γ₂', hstep₂, rfl⟩⟩, hacc⟩
  rcases hstep₁ with ⟨ch₁, hmem₁, _, hγ₁⟩
  have hq0_mem : (ExampleA1Loc.q0, ClockVal.active (1 / 2 : NNReal)) ∈
      Config.shift (1 / 2 : NNReal) (Config.init ExampleA1Loc.q0) := by
    rw [Config.mem_shift_iff]
    exact ⟨.active 0, by simp [Config.init], by simp⟩
  have hch1 : ch₁ (.q0, .active (1 / 2 : NNReal)) = [.loc .q0, .resetLoc .q1] := by
    simpa [exampleA1] using hmem₁ _ hq0_mem
  have hq1_mem : (ExampleA1Loc.q1, ClockVal.active 0) ∈ γ₁ := by
    refine (hγ₁ _).2 ⟨(.q0, .active (1 / 2 : NNReal)), hq0_mem, ?_⟩
    rw [hch1, Conjunct.mem_minModel_iff]
    exact Or.inr (Or.inl ⟨by simp, rfl⟩)
  rcases hstep₂ with ⟨ch₂, hmem₂, hsat₂, hγ₂⟩
  have hq1_shift : (ExampleA1Loc.q1, ClockVal.active 1) ∈ Config.shift 1 γ₁ := by
    rw [Config.mem_shift_iff]
    exact ⟨.active 0, hq1_mem, by simp⟩
  have hch2_mem := hmem₂ _ hq1_shift
  have hch2_sat := hsat₂ _ hq1_shift
  simp only [exampleA1, List.mem_cons, List.not_mem_nil, or_false] at hch2_mem
  rcases hch2_mem with h1 | h2 | h3
  · have hg := hch2_sat (.guard (Interval.gt 1)) (by simp [h1])
    simp only [ClockVal.satInterval_active, NNReal.coe_one, Interval.mem_gt_iff, Nat.cast_one] at hg
    linarith
  · have hg := hch2_sat (.guard (Interval.closedOpen 0 1)) (by simp [h2])
    simp only [ClockVal.satInterval_active, NNReal.coe_one, Interval.mem_closedOpen_iff,
      Nat.cast_one] at hg
    linarith
  · have hq2_in : (ExampleA1Loc.q2, ClockVal.active 1) ∈ γ₂ := by
      refine (hγ₂ _).2 ⟨(.q1, .active 1), hq1_shift, ?_⟩
      rw [h3, Conjunct.mem_minModel_iff]
      exact Or.inl ⟨by simp, rfl⟩
    have hq2_acc := hacc _ hq2_in
    simp [exampleA1] at hq2_acc

end Papers.arxiv_2501_17576
