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

public import CslibFrontier.Algorithms.Lean.CDCL.System
public import CslibFrontier.Logics.Propositional.CNF

/-!
# Propositional Logic, Partial Assignments, and Three-Valued Evaluation

This module formalizes Section 2 (`sec:propositional_logic`) of
"Verification of a DPLL Transition System in Rocq" (`arXiv:2607.14999`, `main.tex:221-491`).

## Main definitions

* `Papers.arxiv_2607_14999.Atom`, `Lit`, `neg`, `Clause`, `CNF`: syntactic carriers reusing
  `Cslib.Logic.PL.{Literal, Clause, CNF}` over `ℕ`.
* `Papers.arxiv_2607_14999.PA`: partial assignments (newest-first lists of annotated literals,
  reusing `Cslib.Algorithms.Lean.CDCL.Trail`), with helpers `addProp`, `addDec`, and `extendPA`.
* `Papers.arxiv_2607_14999.NoDuplicates`, `Bounded`, `WellFormed`, `NoDecisions`, `OnlyDec`:
  structural invariants on partial assignments.
* `Papers.arxiv_2607_14999.EvalVal`, `lEval`, `cEval`, `fEval`: three-valued evaluation of
  literals, clauses, and CNF formulas (`def:leval`, `def:ceval`, `def:feval`).
* `Papers.arxiv_2607_14999.Model`, `Sat`, `Unsat`, `SatPA`: satisfaction and satisfiability.

## Main results

* `Papers.arxiv_2607_14999.sat_iff_cslib_satisfiable`: equivalence between the paper's
  partial-assignment satisfiability `Sat` and `Cslib.Logic.PL.CNF.Satisfiable`.
* `Papers.arxiv_2607_14999.example_non_wellFormed_eval`: verification of the non-well-formed
  evaluation example (`main.tex:484-486`).
-/

public section

namespace Papers.arxiv_2607_14999

open Cslib.Logic.PL
open Cslib.Algorithms.Lean.CDCL

/-! ### Propositional syntax -/

/-- Propositional atoms, identified with natural numbers (`main.tex:229-236`). -/
abbrev Atom : Type := ℕ

/-- A literal over `Atom` (`main.tex:240-243`), reusing `Cslib.Logic.PL.Literal`. -/
abbrev Lit : Type := Literal Atom

/-- Involutive negation on literals (`main.tex:240-243`), reusing `Std.Sat.Literal.negate`. -/
abbrev neg (l : Lit) : Lit := Std.Sat.Literal.negate l

/-- A clause is a finite disjunction of literals (`main.tex:246-249`). -/
abbrev Clause : Type := Cslib.Logic.PL.Clause Atom

/-- A CNF formula is a finite conjunction of clauses (`main.tex:251-254`). -/
abbrev CNF : Type := Cslib.Logic.PL.CNF Atom

/-- Positive literal for an atom `p`. -/
abbrev posLit (p : Atom) : Lit := (p, true)

/-- Negative literal for an atom `p`. -/
abbrev negLit (p : Atom) : Lit := (p, false)

/-- Negation is involutive (`main.tex:242`). -/
theorem neg_neg (l : Lit) : neg (neg l) = l := negate_negate l

/-- Negation of a positive literal is the corresponding negative literal. -/
theorem neg_posLit (p : Atom) : neg (posLit p) = negLit p := rfl

/-- Negation of a negative literal is the corresponding positive literal. -/
theorem neg_negLit (p : Atom) : neg (negLit p) = posLit p := rfl

/-- Negation preserves the underlying atom. -/
@[simp] theorem neg_fst (l : Lit) : (neg l).1 = l.1 := rfl

/-- Negation flips polarity. -/
@[simp] theorem neg_snd (l : Lit) : (neg l).2 = !l.2 := rfl

/-- A literal is never equal to its negation. -/
@[simp] theorem neg_ne_self (l : Lit) : neg l ≠ l := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [neg, Std.Sat.Literal.negate]

/-- A literal is never equal to its negation (symmetric orientation). -/
@[simp] theorem self_ne_neg (l : Lit) : l ≠ neg l :=
  (neg_ne_self l).symm

/-- Negation is injective. -/
theorem neg_injective : Function.Injective neg := by
  intro l₁ l₂ h
  have := congrArg neg h
  simpa using this

/-- Two literals have the same atom iff they are equal or negations of each other. -/
theorem fst_eq_iff_eq_or_eq_neg (l₁ l₂ : Lit) :
    l₁.1 = l₂.1 ↔ l₁ = l₂ ∨ l₁ = neg l₂ := by
  obtain ⟨v₁, b₁⟩ := l₁
  obtain ⟨v₂, b₂⟩ := l₂
  cases b₁ <;> cases b₂ <;> simp [neg, Std.Sat.Literal.negate]

/-! ### Partial assignments and annotations -/

/-- Literal annotations (`dec` for decision literal `lᵈ`, `prop` for propagated literal `l`;
`main.tex:430-432`). -/
inductive Ann : Type
  /-- Decision literal annotation (`lᵈ`). -/
  | dec
  /-- Propagated literal annotation (`l`). -/
  | prop
  deriving DecidableEq, Repr

/-- Convert an annotation to the `decision : Bool` flag used by
`Cslib.Algorithms.Lean.CDCL.Entry`. -/
@[expose] def Ann.toBool : Ann → Bool
  | .dec => true
  | .prop => false

/-- Recover an `Ann` from a `Cslib.Algorithms.Lean.CDCL.Entry` decision flag. -/
@[expose] def Ann.ofBool : Bool → Ann
  | true => .dec
  | false => .prop

/-- A partial assignment is a list of annotated literals, stored newest-first (`main.tex:433-435`),
reusing `Cslib.Algorithms.Lean.CDCL.Trail`. In paper notation, the head of the list is the
rightmost literal, so `m l` is `addProp m l` and `m lᵈ` is `addDec m l`. -/
abbrev PA : Type := Trail

/-- Extend partial assignment `m` with a propagated literal `l` (written `m l` or `m ++p l`). -/
@[expose] def addProp (m : PA) (l : Lit) : PA := ⟨l, false⟩ :: m

/-- Extend partial assignment `m` with a decision literal `l` (written `m lᵈ` or `m ++d l`). -/
@[expose] def addDec (m : PA) (l : Lit) : PA := ⟨l, true⟩ :: m

/-- Chronological concatenation of partial assignments `m₁` followed by `m₂` (written `m₁ m₂` in
the paper; newest-first representation is `m₂ ++ m₁`). -/
@[expose] def extendPA (m₁ m₂ : PA) : PA := m₂ ++ m₁

@[simp] theorem extendPA_nil_right (m : PA) : extendPA m [] = m := rfl

@[simp] theorem extendPA_nil_left (m : PA) : extendPA [] m = m := List.append_nil m

theorem extendPA_assoc (m₁ m₂ m₃ : PA) :
    extendPA (extendPA m₁ m₂) m₃ = extendPA m₁ (extendPA m₂ m₃) :=
  (List.append_assoc m₃ m₂ m₁).symm

theorem extendPA_addProp_right (m₁ m₂ : PA) (l : Lit) :
    extendPA m₁ (addProp m₂ l) = addProp (extendPA m₁ m₂) l := rfl

theorem extendPA_addDec_right (m₁ m₂ : PA) (l : Lit) :
    extendPA m₁ (addDec m₂ l) = addDec (extendPA m₁ m₂) l := rfl

theorem extendPA_cons_right (m₁ : PA) (e : Entry) (m₂ : PA) :
    extendPA m₁ (e :: m₂) = e :: extendPA m₁ m₂ := rfl

theorem extendPA_eq_append (m₁ m₂ : PA) : extendPA m₁ m₂ = m₂ ++ m₁ := rfl

theorem addProp_eq_cons (m : PA) (l : Lit) : addProp m l = ⟨l, false⟩ :: m := rfl

theorem addDec_eq_cons (m : PA) (l : Lit) : addDec m l = ⟨l, true⟩ :: m := rfl

@[simp] theorem length_addProp (m : PA) (l : Lit) : (addProp m l).length = m.length + 1 := rfl

@[simp] theorem length_addDec (m : PA) (l : Lit) : (addDec m l).length = m.length + 1 := rfl

@[simp] theorem length_extendPA (m₁ m₂ : PA) :
    (extendPA m₁ m₂).length = m₂.length + m₁.length := List.length_append

theorem addProp_injective_left {m₁ m₂ : PA} {l₁ l₂ : Lit}
    (h : addProp m₁ l₁ = addProp m₂ l₂) : l₁ = l₂ ∧ m₁ = m₂ := by
  simp only [addProp, List.cons.injEq, Entry.mk.injEq, and_true] at h
  exact h

theorem addDec_injective_left {m₁ m₂ : PA} {l₁ l₂ : Lit}
    (h : addDec m₁ l₁ = addDec m₂ l₂) : l₁ = l₂ ∧ m₁ = m₂ := by
  simp only [addDec, List.cons.injEq, Entry.mk.injEq, and_true] at h
  exact h

theorem addDec_ne_cons_of_decision_false {m₁ m₂ : PA} {l : Lit} {e : Entry}
    (hd : e.decision = false) : addDec m₁ l ≠ e :: m₂ := by
  intro h
  simp only [addDec, List.cons.injEq] at h
  have : ({ lit := l, decision := true } : Entry).decision = false := h.1 ▸ hd
  cases this

theorem addDec_ne_addProp (m₁ m₂ : PA) (l₁ l₂ : Lit) : addDec m₁ l₁ ≠ addProp m₂ l₂ :=
  addDec_ne_cons_of_decision_false rfl

/-- A partial assignment is duplicate-free when no atom appears more than once
(`main.tex:437-439`). -/
def NoDuplicates (m : PA) : Prop := (Trail.vars m).Nodup

/-- A partial assignment is bounded by `f` when every literal's atom occurs in `f`
(`main.tex:437-439`, `main.tex:651`). -/
def Bounded (m : PA) (f : CNF) : Prop := ∀ e ∈ m, e.var ∈ f.vars

/-- A partial assignment is well-formed in `f` when it is duplicate-free and bounded by `f`
(`main.tex:437-439`). -/
def WellFormed (m : PA) (f : CNF) : Prop := NoDuplicates m ∧ Bounded m f

/-- A partial assignment contains no decision literals. -/
def NoDecisions (m : PA) : Prop := ∀ e ∈ m, e.decision = false

/-- Every literal in a partial assignment is a decision literal. -/
def OnlyDec (m : PA) : Prop := ∀ e ∈ m, e.decision = true

theorem noDuplicates_iff (m : PA) : NoDuplicates m ↔ (Trail.vars m).Nodup := Iff.rfl

theorem bounded_iff (m : PA) (f : CNF) : Bounded m f ↔ ∀ e ∈ m, e.var ∈ f.vars := Iff.rfl

theorem wellFormed_iff (m : PA) (f : CNF) : WellFormed m f ↔ NoDuplicates m ∧ Bounded m f := Iff.rfl

theorem noDecisions_iff (m : PA) : NoDecisions m ↔ ∀ e ∈ m, e.decision = false := Iff.rfl

theorem onlyDec_iff (m : PA) : OnlyDec m ↔ ∀ e ∈ m, e.decision = true := Iff.rfl

theorem noDuplicates_nil : NoDuplicates [] := List.nodup_nil

theorem noDuplicates_cons_iff {e : Entry} {m : PA} :
    NoDuplicates (e :: m) ↔ e.var ∉ Trail.vars m ∧ NoDuplicates m := by
  simp [NoDuplicates, Trail.vars]

theorem noDuplicates_of_extendPA_left {m₁ m₂ : PA} (h : NoDuplicates (extendPA m₁ m₂)) :
    NoDuplicates m₁ := by
  rw [NoDuplicates, Trail.vars, extendPA, List.map_append, List.nodup_append] at h
  exact h.2.1

theorem bounded_nil (f : CNF) : Bounded [] f := fun _ h ↦ nomatch h

theorem bounded_cons_iff {e : Entry} {m : PA} {f : CNF} :
    Bounded (e :: m) f ↔ e.var ∈ f.vars ∧ Bounded m f := by
  simp [Bounded]

theorem wellFormed_nil (f : CNF) : WellFormed [] f :=
  ⟨noDuplicates_nil, bounded_nil f⟩

theorem noDecisions_nil : NoDecisions [] := fun _ h ↦ nomatch h

theorem noDecisions_cons_iff {e : Entry} {m : PA} :
    NoDecisions (e :: m) ↔ e.decision = false ∧ NoDecisions m := by
  simp [NoDecisions]

theorem noDecisions_append_iff {m₁ m₂ : PA} :
    NoDecisions (m₁ ++ m₂) ↔ NoDecisions m₁ ∧ NoDecisions m₂ := by
  simp [NoDecisions, or_imp, forall_and]

theorem noDecisions_extendPA_iff {m₁ m₂ : PA} :
    NoDecisions (extendPA m₁ m₂) ↔ NoDecisions m₁ ∧ NoDecisions m₂ := by
  rw [extendPA, noDecisions_append_iff, and_comm]

theorem onlyDec_nil : OnlyDec [] := fun _ h ↦ nomatch h

theorem onlyDec_cons_iff {e : Entry} {m : PA} :
    OnlyDec (e :: m) ↔ e.decision = true ∧ OnlyDec m := by
  simp [OnlyDec]

/-! ### Three-valued evaluation -/

/-- Three-valued truth values `{T, F, U}` (`main.tex:441`). -/
inductive EvalVal : Type
  /-- True under the partial assignment. -/
  | T
  /-- False under the partial assignment. -/
  | F
  /-- Undefined under the partial assignment. -/
  | U
  deriving DecidableEq, Repr

/-- Evaluation of a literal `l` under a partial assignment `m` (`def:leval`, `main.tex:445-456`).
Scans `m` from head (newest) to tail: `T` if `l` appears before `¬l`, `F` if `¬l` appears
before `l`, and `U` otherwise. -/
@[expose] def lEval : PA → Lit → EvalVal
  | [], _ => .U
  | e :: rest, l =>
    if e.lit = l then .T
    else if e.lit = neg l then .F
    else lEval rest l

/-- Evaluation of a clause `c` under a partial assignment `m` (`def:ceval`, `main.tex:458-469`). -/
@[expose] def cEval (m : PA) (c : Clause) : EvalVal :=
  if c.any (fun l ↦ lEval m l == .T) then .T
  else if c.all (fun l ↦ lEval m l == .F) then .F
  else .U

/-- Evaluation of a CNF formula `f` under a partial assignment `m`
(`def:feval`, `main.tex:471-482`). -/
@[expose] def fEval (m : PA) (f : CNF) : EvalVal :=
  if f.all (fun c ↦ cEval m c == .T) then .T
  else if f.any (fun c ↦ cEval m c == .F) then .F
  else .U

/-! ### Literal evaluation API -/

@[simp] theorem lEval_nil (l : Lit) : lEval [] l = .U := rfl

@[simp] theorem lEval_cons_self (m : PA) (l : Lit) (d : Bool) :
    lEval (⟨l, d⟩ :: m) l = .T := by
  simp [lEval]

@[simp] theorem lEval_cons_neg (m : PA) (l : Lit) (d : Bool) :
    lEval (⟨neg l, d⟩ :: m) l = .F := by
  simp [lEval]

@[simp] theorem lEval_cons_self_neg (m : PA) (l : Lit) (d : Bool) :
    lEval (⟨l, d⟩ :: m) (neg l) = .F := by
  simp [lEval]

theorem lEval_cons_of_var_ne {m : PA} {e : Entry} {l : Lit} (h : e.var ≠ l.1) :
    lEval (e :: m) l = lEval m l := by
  have h1 : e.lit ≠ l := fun heq ↦ h (by rw [Entry.var, heq])
  have h2 : e.lit ≠ neg l := fun heq ↦ h (by rw [Entry.var, heq, neg_fst])
  simp [lEval, h1, h2]

theorem lEval_cons_eq_self {m : PA} {e : Entry} {l : Lit} (h : e.lit = l) :
    lEval (e :: m) l = .T := by
  simp [lEval, h]

theorem lEval_cons_eq_neg {m : PA} {e : Entry} {l : Lit} (h : e.lit = neg l) :
    lEval (e :: m) l = .F := by
  simp [lEval, h]

theorem lEval_cons_eq (e : Entry) (m : PA) (l : Lit) :
    lEval (e :: m) l =
      if e.lit = l then .T else if e.lit = neg l then .F else lEval m l := rfl

@[simp] theorem lEval_addProp_self (m : PA) (l : Lit) : lEval (addProp m l) l = .T :=
  lEval_cons_self m l false

@[simp] theorem lEval_addProp_self_neg (m : PA) (l : Lit) : lEval (addProp m l) (neg l) = .F :=
  lEval_cons_self_neg m l false

theorem lEval_addProp_of_var_ne {m : PA} {l k : Lit} (h : l.1 ≠ k.1) :
    lEval (addProp m l) k = lEval m k :=
  lEval_cons_of_var_ne h

@[simp] theorem lEval_addDec_self (m : PA) (l : Lit) : lEval (addDec m l) l = .T :=
  lEval_cons_self m l true

@[simp] theorem lEval_addDec_self_neg (m : PA) (l : Lit) : lEval (addDec m l) (neg l) = .F :=
  lEval_cons_self_neg m l true

theorem lEval_addDec_of_var_ne {m : PA} {l k : Lit} (h : l.1 ≠ k.1) :
    lEval (addDec m l) k = lEval m k :=
  lEval_cons_of_var_ne h

/-- Evaluating the negation of a literal flips `T` and `F` while preserving `U`. -/
theorem lEval_neg (m : PA) (l : Lit) :
    lEval m (neg l) =
      match lEval m l with
      | .T => .F
      | .F => .T
      | .U => .U := by
  induction m with
  | nil => rfl
  | cons e rest ih =>
    simp only [lEval, neg_neg]
    by_cases h1 : e.lit = l
    · simp [h1]
    · by_cases h2 : e.lit = neg l
      · simp [h2]
      · simp [h1, h2, ih]

theorem lEval_neg_eq_T_iff (m : PA) (l : Lit) : lEval m (neg l) = .T ↔ lEval m l = .F := by
  rw [lEval_neg]
  cases lEval m l <;> simp

theorem lEval_neg_eq_F_iff (m : PA) (l : Lit) : lEval m (neg l) = .F ↔ lEval m l = .T := by
  rw [lEval_neg]
  cases lEval m l <;> simp

theorem lEval_neg_eq_U_iff (m : PA) (l : Lit) : lEval m (neg l) = .U ↔ lEval m l = .U := by
  rw [lEval_neg]
  cases lEval m l <;> simp

/-- A literal is undefined in `m` iff its atom does not occur in `m`. -/
theorem lEval_eq_U_iff (m : PA) (l : Lit) : lEval m l = .U ↔ l.1 ∉ Trail.vars m := by
  induction m with
  | nil => simp [Trail.vars]
  | cons e rest ih =>
    simp only [Trail.vars, List.map_cons, List.mem_cons, not_or]
    by_cases hv : e.var = l.1
    · have hor := (fst_eq_iff_eq_or_eq_neg e.lit l).1 hv
      rcases hor with h1 | h2
      · simp [lEval, h1, Entry.var]
      · simp [lEval, h2, Entry.var]
    · rw [lEval_cons_of_var_ne hv, ih]
      exact ⟨fun hr ↦ ⟨Ne.symm hv, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩

theorem lEval_eq_U_of_var_eq {m : PA} {l₁ l₂ : Lit} (hv : l₁.1 = l₂.1) :
    lEval m l₁ = .U ↔ lEval m l₂ = .U := by
  rw [lEval_eq_U_iff, lEval_eq_U_iff, hv]

theorem lEval_append_of_ne_U {m₁ m₂ : PA} {l : Lit} (h : lEval m₁ l ≠ .U) :
    lEval (m₁ ++ m₂) l = lEval m₁ l := by
  induction m₁ with
  | nil => exact (h rfl).elim
  | cons e rest ih =>
    simp only [List.cons_append, lEval] at h ⊢
    split_ifs at h ⊢
    · rfl
    · rfl
    · exact ih h

theorem lEval_append_of_eq_U {m₁ m₂ : PA} {l : Lit} (h : lEval m₁ l = .U) :
    lEval (m₁ ++ m₂) l = lEval m₂ l := by
  induction m₁ with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, lEval] at h ⊢
    split_ifs at h ⊢
    exact ih h

theorem lEval_append (m₁ m₂ : PA) (l : Lit) :
    lEval (m₁ ++ m₂) l = if lEval m₁ l = .U then lEval m₂ l else lEval m₁ l := by
  by_cases h : lEval m₁ l = .U
  · simp [h, lEval_append_of_eq_U h]
  · simp [h, lEval_append_of_ne_U h]

theorem lEval_eq_T_of_mem_of_noDuplicates {m : PA} (hnd : NoDuplicates m) {e : Entry} (he : e ∈ m) :
    lEval m e.lit = .T := by
  induction m with
  | nil => cases he
  | cons e' rest ih =>
    rw [noDuplicates_cons_iff] at hnd
    rcases List.mem_cons.1 he with rfl | hmem
    · exact lEval_cons_self rest e.lit e.decision
    · have hne : e'.var ≠ e.var := fun heq ↦
        hnd.1 (heq ▸ List.mem_map.2 ⟨e, hmem, rfl⟩)
      rw [lEval_cons_of_var_ne hne]
      exact ih hnd.2 hmem

/-! ### Clause and formula evaluation API -/

@[simp] theorem cEval_nil (m : PA) : cEval m [] = .F := rfl

theorem cEval_eq_T_iff (m : PA) (c : Clause) :
    cEval m c = .T ↔ ∃ l ∈ c, lEval m l = .T := by
  unfold cEval
  split_ifs with h1 h2
  · simpa using h1
  · simp only [false_iff]
    simpa using h1
  · simp only [false_iff]
    simpa using h1

theorem cEval_eq_F_iff (m : PA) (c : Clause) :
    cEval m c = .F ↔ ∀ l ∈ c, lEval m l = .F := by
  unfold cEval
  split_ifs with h1 h2
  · simp only [false_iff]
    intro hall
    obtain ⟨l, hl, hT⟩ : ∃ l ∈ c, lEval m l = .T := by simpa using h1
    have hF := hall l hl
    rw [hT] at hF
    cases hF
  · simpa using h2
  · simp only [false_iff]
    simpa using h2

theorem cEval_eq_U_iff (m : PA) (c : Clause) :
    cEval m c = .U ↔ (∀ l ∈ c, lEval m l ≠ .T) ∧ (∃ l ∈ c, lEval m l = .U) := by
  constructor
  · intro hU
    have hnotT : ∀ l ∈ c, lEval m l ≠ .T := by
      intro l hl hT
      have : cEval m c = .T := (cEval_eq_T_iff m c).2 ⟨l, hl, hT⟩
      rw [hU] at this
      cases this
    have hnotF : ¬ ∀ l ∈ c, lEval m l = .F := by
      intro hF
      have : cEval m c = .F := (cEval_eq_F_iff m c).2 hF
      rw [hU] at this
      cases this
    push Not at hnotF
    obtain ⟨l, hl, hneF⟩ := hnotF
    refine ⟨hnotT, l, hl, ?_⟩
    have hneT := hnotT l hl
    cases hv : lEval m l with
    | T => exact (hneT hv).elim
    | F => exact (hneF hv).elim
    | U => rfl
  · rintro ⟨hnotT, l, hl, hU⟩
    cases hc : cEval m c with
    | T =>
      obtain ⟨l', hl', hT⟩ := (cEval_eq_T_iff m c).1 hc
      exact (hnotT l' hl' hT).elim
    | F =>
      have hF := (cEval_eq_F_iff m c).1 hc l hl
      rw [hU] at hF
      cases hF
    | U => rfl

@[simp] theorem fEval_nil (m : PA) : fEval m [] = .T := rfl

theorem fEval_eq_T_iff (m : PA) (f : CNF) :
    fEval m f = .T ↔ ∀ c ∈ f, cEval m c = .T := by
  unfold fEval
  split_ifs with h1 h2
  · simpa using h1
  · simp only [false_iff]
    simpa using h1
  · simp only [false_iff]
    simpa using h1

theorem fEval_eq_F_iff (m : PA) (f : CNF) :
    fEval m f = .F ↔ ∃ c ∈ f, cEval m c = .F := by
  unfold fEval
  split_ifs with h1 h2
  · simp only [false_iff]
    rintro ⟨c, hc, hF⟩
    have hT : cEval m c = .T := beq_iff_eq.1 (List.all_eq_true.1 h1 c hc)
    rw [hF] at hT
    cases hT
  · simpa using h2
  · simp only [false_iff]
    simpa using h2

theorem fEval_eq_U_iff (m : PA) (f : CNF) :
    fEval m f = .U ↔ (∃ c ∈ f, cEval m c = .U) ∧ (∀ c ∈ f, cEval m c ≠ .F) := by
  constructor
  · intro hU
    have hnotF : ∀ c ∈ f, cEval m c ≠ .F := by
      intro c hc hF
      have : fEval m f = .F := (fEval_eq_F_iff m f).2 ⟨c, hc, hF⟩
      rw [hU] at this
      cases this
    have hnotT : ¬ ∀ c ∈ f, cEval m c = .T := by
      intro hT
      have : fEval m f = .T := (fEval_eq_T_iff m f).2 hT
      rw [hU] at this
      cases this
    push Not at hnotT
    obtain ⟨c, hc, hneT⟩ := hnotT
    refine ⟨⟨c, hc, ?_⟩, hnotF⟩
    have hneF := hnotF c hc
    cases hv : cEval m c with
    | T => exact (hneT hv).elim
    | F => exact (hneF hv).elim
    | U => rfl
  · rintro ⟨⟨c, hc, hU⟩, hnotF⟩
    cases hf : fEval m f with
    | T =>
      have hT := (fEval_eq_T_iff m f).1 hf c hc
      rw [hU] at hT
      cases hT
    | F =>
      obtain ⟨c', hc', hF⟩ := (fEval_eq_F_iff m f).1 hf
      exact (hnotF c' hc' hF).elim
    | U => rfl

/-- Evaluation of a clause depends only on `lEval` of its literals. -/
theorem cEval_congr {m₁ m₂ : PA} {c : Clause} (h : ∀ l ∈ c, lEval m₁ l = lEval m₂ l) :
    cEval m₁ c = cEval m₂ c := by
  have hany : c.any (fun l ↦ lEval m₁ l == .T) = c.any (fun l ↦ lEval m₂ l == .T) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, beq_iff_eq]
    exact exists_congr fun l ↦ and_congr_right fun hl ↦ by rw [h l hl]
  have hall : c.all (fun l ↦ lEval m₁ l == .F) = c.all (fun l ↦ lEval m₂ l == .F) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, beq_iff_eq]
    exact forall₂_congr fun l hl ↦ by rw [h l hl]
  simp only [cEval, hany, hall]

/-- Evaluation of a formula depends only on `lEval` of atoms appearing in `f`. -/
theorem fEval_congr {m₁ m₂ : PA} {f : CNF} (h : ∀ l : Lit, l.1 ∈ f.vars → lEval m₁ l = lEval m₂ l) :
    fEval m₁ f = fEval m₂ f := by
  have hc : ∀ c ∈ f, cEval m₁ c = cEval m₂ c := fun c hc ↦
    cEval_congr fun l hl ↦ h l (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩)
  have hall : f.all (fun c ↦ cEval m₁ c == .T) = f.all (fun c ↦ cEval m₂ c == .T) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, beq_iff_eq]
    exact forall₂_congr fun c hcm ↦ by rw [hc c hcm]
  have hany : f.any (fun c ↦ cEval m₁ c == .F) = f.any (fun c ↦ cEval m₂ c == .F) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, beq_iff_eq]
    exact exists_congr fun c ↦ and_congr_right fun hcm ↦ by rw [hc c hcm]
  simp only [fEval, hall, hany]

/-! ### Models, satisfiability, and partial-assignment satisfaction -/

/-- A partial assignment `m` is a model of `f` (`m ⊨ f`) if `f` evaluates to `T` under `m`
(`main.tex:487-490`). -/
def Model (m : PA) (f : CNF) : Prop := fEval m f = .T

/-- A formula `f` is satisfiable if it has a model (`main.tex:487-490`). -/
def Sat (f : CNF) : Prop := ∃ m : PA, Model m f

/-- A formula `f` is unsatisfiable if it has no model (`main.tex:487-490`). -/
def Unsat (f : CNF) : Prop := ¬ Sat f

/-- Partial assignment `m₁` satisfies partial assignment `m₂` when every literal made true by `m₂`
is also made true by `m₁`. -/
def SatPA (m₁ m₂ : PA) : Prop := ∀ l : Lit, lEval m₂ l = .T → lEval m₁ l = .T

theorem model_iff_fEval_eq_T (m : PA) (f : CNF) : Model m f ↔ fEval m f = .T := Iff.rfl

theorem sat_iff (f : CNF) : Sat f ↔ ∃ m : PA, Model m f := Iff.rfl

theorem unsat_iff (f : CNF) : Unsat f ↔ ¬ Sat f := Iff.rfl

theorem satPA_iff (m₁ m₂ : PA) :
    SatPA m₁ m₂ ↔ ∀ l : Lit, lEval m₂ l = .T → lEval m₁ l = .T := Iff.rfl

theorem model_iff (m : PA) (f : CNF) : Model m f ↔ ∀ c ∈ f, ∃ l ∈ c, lEval m l = .T := by
  simp only [Model, fEval_eq_T_iff, cEval_eq_T_iff]

theorem satPA_nil (m : PA) : SatPA m [] := fun _ h ↦ by cases h

theorem satPA_refl (m : PA) : SatPA m m := fun _ h ↦ h

theorem satPA_trans {m₁ m₂ m₃ : PA} (h₁₂ : SatPA m₁ m₂) (h₂₃ : SatPA m₂ m₃) : SatPA m₁ m₃ :=
  fun l hl ↦ h₁₂ l (h₂₃ l hl)

theorem satPA_append_left (m₁ m₂ : PA) : SatPA (m₁ ++ m₂) m₁ := by
  intro l hl
  rw [lEval_append_of_ne_U (by rw [hl]; decide)]
  exact hl

theorem satPA_extendPA_right (m₁ m₂ : PA) : SatPA (extendPA m₁ m₂) m₂ :=
  satPA_append_left m₂ m₁

theorem satPA_of_satPA_append {m m₁ m₂ : PA} (h₁ : SatPA m m₁) (h₂ : SatPA m m₂) :
    SatPA m (m₁ ++ m₂) := by
  intro l hl
  rw [lEval_append] at hl
  split_ifs at hl with hu
  · exact h₂ l hl
  · exact h₁ l hl

theorem satPA_extendPA {m m₁ m₂ : PA} (h₁ : SatPA m m₁) (h₂ : SatPA m m₂) :
    SatPA m (extendPA m₁ m₂) :=
  satPA_of_satPA_append h₂ h₁

theorem satPA_cons_cons {m₁ m₂ : PA} (h : SatPA m₁ m₂) (l : Lit) (d₁ d₂ : Bool) :
    SatPA (⟨l, d₁⟩ :: m₁) (⟨l, d₂⟩ :: m₂) := by
  intro k hk
  by_cases hv : l.1 = k.1
  · rcases (fst_eq_iff_eq_or_eq_neg l k).1 hv with rfl | hneg
    · exact lEval_cons_self m₁ l d₁
    · have hkn : k = neg l := by rw [hneg, neg_neg]
      subst hkn
      rw [lEval_cons_self_neg] at hk
      cases hk
  · rw [lEval_cons_of_var_ne hv] at hk ⊢
    exact h k hk

theorem lEval_append_eq_of_satPA {m₁ m₂ : PA} (h : SatPA m₁ m₂) (l : Lit) :
    lEval (m₂ ++ m₁) l = lEval m₁ l := by
  rw [lEval_append]
  split_ifs with hu
  · rfl
  · cases hv : lEval m₂ l with
    | U => exact (hu hv).elim
    | T => exact (h l hv).symm
    | F =>
      have hT : lEval m₂ (neg l) = .T := (lEval_neg_eq_T_iff m₂ l).2 hv
      have hF : lEval m₁ l = .F := (lEval_neg_eq_T_iff m₁ l).1 (h (neg l) hT)
      exact hF.symm

theorem model_extendPA_of_satPA {m₁ m₂ : PA} {f : CNF} (hmod : Model m₁ f) (hsat : SatPA m₁ m₂) :
    Model (extendPA m₁ m₂) f := by
  rw [Model, extendPA, fEval_congr (fun l _ ↦ lEval_append_eq_of_satPA hsat l)]
  exact hmod

/-- Adding a literal whose atom is undefined in `m` preserves `Model m f`. -/
theorem model_cons_of_lEval_eq_U {m : PA} {f : CNF} {l : Lit} {d : Bool}
    (hmod : Model m f) (hu : lEval m l = .U) : Model (⟨l, d⟩ :: m) f := by
  rw [model_iff] at hmod ⊢
  intro c hc
  obtain ⟨k, hk, hT⟩ := hmod c hc
  refine ⟨k, hk, ?_⟩
  have hne : l.1 ≠ k.1 := by
    intro heq
    have hkU : lEval m k = .U := (lEval_eq_U_of_var_eq heq).1 hu
    rw [hT] at hkU
    cases hkU
  rw [lEval_cons_of_var_ne hne]
  exact hT

/-- Equivalence between partial-assignment satisfiability (`Sat`) and total-assignment
satisfiability (`Cslib.Logic.PL.CNF.Satisfiable`). -/
theorem sat_iff_cslib_satisfiable (f : CNF) : Sat f ↔ f.Satisfiable := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨fun v ↦ lEval m (v, true) == .T, (CNF.eval_eq_true_iff _ f).2 fun c hc ↦ ?_⟩
    obtain ⟨⟨v, b⟩, hmem, hT⟩ := (model_iff m f).1 hm c hc
    refine (Clause.eval_eq_true_iff _ c).2 ⟨(v, b), hmem, ?_⟩
    cases b
    · have hF : lEval m (v, true) = .F := (lEval_neg_eq_T_iff m (v, true)).1 hT
      simp [hF]
    · simp [hT]
  · rintro ⟨σ, hσ⟩
    let m : PA := f.vars.dedup.map fun v ↦ ⟨(v, σ v), false⟩
    refine ⟨m, (model_iff m f).2 fun c hc ↦ ?_⟩
    obtain ⟨⟨v, b⟩, hmem, hv⟩ := (Clause.eval_eq_true_iff σ c).1
      ((CNF.eval_eq_true_iff σ f).1 hσ c hc)
    refine ⟨(v, b), hmem, ?_⟩
    have hnd : NoDuplicates m := by
      simp only [NoDuplicates, Trail.vars, m, List.map_map]
      have : (Entry.var ∘ fun v ↦ ({ lit := (v, σ v), decision := false } : Entry)) = id := rfl
      rw [this, List.map_id]
      exact List.nodup_dedup f.vars
    have hvmem : v ∈ f.vars.dedup :=
      List.mem_dedup.2 (CNF.mem_vars.2 ⟨c, hc, b, hmem⟩)
    have he : ({ lit := (v, b), decision := false } : Entry) ∈ m := by
      refine List.mem_map.2 ⟨v, hvmem, ?_⟩
      simp [hv]
    exact lEval_eq_T_of_mem_of_noDuplicates hnd he

/-! ### Example from Section 2 (`main.tex:484-486`) -/

/-- Verification of Example (`main.tex:484-486`): the partial assignment `m = ¬x x`
(newest-first `[⟨(0, true), false⟩, ⟨(0, false), false⟩]`) is not well-formed (not duplicate-free),
yet evaluates `x` to `T` and `¬x` to `F`. -/
theorem example_non_wellFormed_eval :
    let m : PA := addProp (addProp [] (negLit 0)) (posLit 0)
    ¬ NoDuplicates m ∧ lEval m (posLit 0) = .T ∧ lEval m (negLit 0) = .F := by
  refine ⟨?_, rfl, rfl⟩
  simp [NoDuplicates, Trail.vars, addProp, Entry.var]

end Papers.arxiv_2607_14999
