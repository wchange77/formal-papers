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

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Fintype.EquivFin

/-!
# Temporal Stream Logic Modulo Theories (`TSL(T)`)

This module formalizes Section 2 of Maderbacher and Bloem, *Reactive Synthesis Modulo Theories
Using Abstraction Refinement* (`arXiv:2108.00090`, `main.tex:168-248`).

We model first-order theories over canonical Mathlib structures (`FirstOrder.Language` and
`FirstOrder.Language.Structure`) together with sound satisfiability and quantifier-elimination
procedures (`TheorySolver`), finite update alphabets (`UpdateAlphabet`, `UpdateFn`), the syntax
and semantics of `TSL(T)` (`TSLFormula`, `TSLFormula.Satisfies`), and Theory Mealy and Moore
machines (`TheoryMealyMachine`, `TheoryMooreMachine`).

We also include the literal value-equality update semantics (`TSLFormula.ValueSatisfies`, matching
`main.tex:217`), prove that standard update-choice satisfaction implies value-equality satisfaction
for positive-update formulas, and establish mutual exclusion between Theory Mealy and Theory Moore
strategies (`not_realizes_of_theoryMoore_not`).

## Main definitions

* `TheorySolver`: sound satisfiability checker and quantifier-elimination procedure for a
  first-order structure `(L, T)`.
* `UpdateAlphabet`, `UpdateFn`, `applyUpdate`: finite sets of allowed register update terms and
  their evaluation on valuations.
* `TSLFormula`: syntax of `TSL(T)` formulas over atomic theory formulas and register updates,
  together with derived operators `or`, `imp`, `eventually`, `globally`, `conj`, `disj`.
* `TheoryTrace`, `TSLFormula.Satisfies`, `TSLFormula.ValueSatisfies`: extended trace semantics and
  literal value-equality semantics of `TSL(T)`.
* `TheoryMealyMachine`, `TheoryMooreMachine`: finite-control reactive machines over a theory
  domain `T`, with realization predicates and joint play construction.

## Main results

* `TSLFormula.Satisfies.toValueSatisfies_of_positiveUpdates`: positive-update transfer from
  standard update-choice semantics to literal value-equality semantics on valid runs.
* `play_trace_eq`: playing a `TheoryMealyMachine` against a `TheoryMooreMachine` produces a common
  `TheoryTrace`.
* `not_realizes_of_theoryMoore_not`: if a `TheoryMooreMachine` realizes `¬φ`, no
  `TheoryMealyMachine` realizes `φ`.
-/

public section

namespace Papers.arxiv_2108_00090

open FirstOrder FirstOrder.Language Cslib

universe u v w uR uI uQ uQ'

/-! ### Section 2.1: Theories, Solvers, and Updates -/

/-- A first-order theory equipped with a sound and complete satisfiability decision procedure
`sat` and a sound quantifier-elimination procedure `quantElim` over a fixed interpretation `T`
(`main.tex:179-180`). -/
structure TheorySolver (L : FirstOrder.Language.{u, v}) (T : Type w) [L.Structure T] where
  /-- Satisfiability checker for formulas over `Fin n`. -/
  sat : ∀ {n : ℕ}, L.Formula (Fin n) → Bool
  /-- Soundness and completeness of `sat` with respect to `T`. -/
  sat_eq_true_iff : ∀ {n : ℕ} (φ : L.Formula (Fin n)),
    sat φ = true ↔ ∃ val : Fin n → T, φ.Realize val
  /-- Quantifier-elimination procedure returning an equivalent quantifier-free formula. -/
  quantElim : ∀ {n : ℕ}, L.Formula (Fin n) → L.Formula (Fin n)
  /-- Every output of `quantElim` is quantifier-free. -/
  quantElim_isQF : ∀ {n : ℕ} (φ : L.Formula (Fin n)), (quantElim φ).IsQF
  /-- Semantic equivalence of `quantElim φ` and `φ` in `T`. -/
  quantElim_realize_iff : ∀ {n : ℕ} (φ : L.Formula (Fin n)) (val : Fin n → T),
    (quantElim φ).Realize val ↔ φ.Realize val

section TheorySolverAPI

variable {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]

/-- Decide satisfiability of a formula over any variable type equipped with an equivalence to
`Fin n`. -/
def TheorySolver.satWith (solver : TheorySolver L T) {V : Type*} {n : ℕ} (e : V ≃ Fin n)
    (φ : L.Formula V) : Bool :=
  solver.sat (φ.relabel e)

/-- Soundness and completeness of `TheorySolver.satWith`. -/
theorem TheorySolver.satWith_eq_true_iff (solver : TheorySolver L T) {V : Type*} {n : ℕ}
    (e : V ≃ Fin n) (φ : L.Formula V) :
    solver.satWith e φ = true ↔ ∃ val : V → T, φ.Realize val := by
  rw [satWith, solver.sat_eq_true_iff]
  constructor
  · rintro ⟨val, hval⟩
    exact ⟨val ∘ e, (Formula.realize_relabel.mp hval)⟩
  · rintro ⟨val, hval⟩
    refine ⟨val ∘ e.symm, Formula.realize_relabel.mpr ?_⟩
    convert hval using 1
    ext x
    simp

/-- Eliminate quantifiers from a formula over any variable type equipped with an equivalence to
`Fin n`. -/
def TheorySolver.quantElimWith (solver : TheorySolver L T) {V : Type*} {n : ℕ} (e : V ≃ Fin n)
    (φ : L.Formula V) : L.Formula V :=
  (solver.quantElim (φ.relabel e)).relabel e.symm

/-- `TheorySolver.quantElimWith` always produces a quantifier-free formula. -/
theorem TheorySolver.quantElimWith_isQF (solver : TheorySolver L T) {V : Type*} {n : ℕ}
    (e : V ≃ Fin n) (φ : L.Formula V) :
    (solver.quantElimWith e φ).IsQF := by
  exact (solver.quantElim_isQF (φ.relabel e)).relabel _

/-- Semantic equivalence of `TheorySolver.quantElimWith`. -/
theorem TheorySolver.quantElimWith_realize_iff (solver : TheorySolver L T) {V : Type*} {n : ℕ}
    (e : V ≃ Fin n) (φ : L.Formula V) (val : V → T) :
    (solver.quantElimWith e φ).Realize val ↔ φ.Realize val := by
  rw [quantElimWith, Formula.realize_relabel, solver.quantElim_realize_iff,
    Formula.realize_relabel]
  have hcomp : (val ∘ e.symm) ∘ e = val := by
    ext x
    simp
  rw [hcomp]

/-- Decide satisfiability of a formula over any `Fintype` variable set. -/
noncomputable def TheorySolver.satFormula (solver : TheorySolver L T) {V : Type*} [Fintype V]
    (φ : L.Formula V) : Bool :=
  solver.satWith (Fintype.equivFin V) φ

/-- Soundness and completeness of `TheorySolver.satFormula`. -/
theorem TheorySolver.satFormula_eq_true_iff (solver : TheorySolver L T) {V : Type*} [Fintype V]
    (φ : L.Formula V) :
    solver.satFormula φ = true ↔ ∃ val : V → T, φ.Realize val :=
  solver.satWith_eq_true_iff (Fintype.equivFin V) φ

/-- Eliminate quantifiers from a formula over any `Fintype` variable set. -/
noncomputable def TheorySolver.quantElimFormula (solver : TheorySolver L T) {V : Type*} [Fintype V]
    (φ : L.Formula V) : L.Formula V :=
  solver.quantElimWith (Fintype.equivFin V) φ

/-- `TheorySolver.quantElimFormula` produces a quantifier-free formula. -/
theorem TheorySolver.quantElimFormula_isQF (solver : TheorySolver L T) {V : Type*} [Fintype V]
    (φ : L.Formula V) :
    (solver.quantElimFormula φ).IsQF :=
  solver.quantElimWith_isQF (Fintype.equivFin V) φ

/-- Semantic equivalence of `TheorySolver.quantElimFormula`. -/
theorem TheorySolver.quantElimFormula_realize_iff (solver : TheorySolver L T) {V : Type*}
    [Fintype V] (φ : L.Formula V) (val : V → T) :
    (solver.quantElimFormula φ).Realize val ↔ φ.Realize val :=
  solver.quantElimWith_realize_iff (Fintype.equivFin V) φ val

end TheorySolverAPI

/-- An unconstrained update function assigns a theory term over `R ⊕ I` to every state variable
`r : R` (`main.tex:194`). -/
abbrev RawUpdateFn (L : FirstOrder.Language.{u, v}) (R : Type uR) (I : Type uI) :=
  R → L.Term (R ⊕ I)

/-- A finite alphabet of allowed update terms per state variable (`main.tex:267, 305, 357`). -/
@[ext]
structure UpdateAlphabet (L : FirstOrder.Language.{u, v}) (R : Type uR) (I : Type uI) where
  /-- The finite set of allowed update terms for each state variable `r : R`. -/
  allowed : R → Finset (L.Term (R ⊕ I))

/-- An update function restricted to an `UpdateAlphabet U` (`main.tex:194, 305`). -/
@[ext]
structure UpdateFn {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (U : UpdateAlphabet L R I) where
  /-- The term assigned to each state variable. -/
  term : RawUpdateFn L R I
  /-- Every assigned term belongs to the allowed finite alphabet for that register. -/
  mem_allowed : ∀ r : R, term r ∈ U.allowed r

/-- Equivalence between `UpdateFn U` and the dependent product of allowed terms. -/
def UpdateFn.equivPi {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}
    (U : UpdateAlphabet L R I) :
    UpdateFn U ≃ ∀ r : R, { e : L.Term (R ⊕ I) // e ∈ U.allowed r } where
  toFun u r := ⟨u.term r, u.mem_allowed r⟩
  invFun f := ⟨fun r ↦ (f r).1, fun r ↦ (f r).2⟩
  left_inv u := by cases u; rfl
  right_inv f := rfl

noncomputable instance UpdateFn.instFintype {L : FirstOrder.Language.{u, v}} {R : Type uR}
    {I : Type uI} [Fintype R] (U : UpdateAlphabet L R I) : Fintype (UpdateFn U) := by
  classical
  exact Fintype.ofEquiv _ (UpdateFn.equivPi U).symm

/-- Applying an update function `u` to state valuation `r` and input valuation `i` produces the
next state valuation `u[r, i]` (`main.tex:201`). -/
def applyUpdate {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
    {R : Type uR} {I : Type uI}
    (u : RawUpdateFn L R I) (r : R → T) (i : I → T) : R → T :=
  fun v ↦ (u v).realize (Sum.elim r i)

@[simp]
theorem applyUpdate_apply {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
    {R : Type uR} {I : Type uI}
    (u : RawUpdateFn L R I) (r : R → T) (i : I → T) (v : R) :
    applyUpdate u r i v = (u v).realize (Sum.elim r i) := by
  rfl

/-! ### Section 2.2: Temporal Stream Logic Modulo Theories (`TSL(T)`) -/

/-- Syntax of `TSL(T)` formulas over first-order language `L`, state variables `R`, and input
variables `I` (`main.tex:206-212`). Atomic propositions are formulas in `L.Formula (R ⊕ I)` and
updates `[r ← e]` assign a term `e : L.Term (R ⊕ I)` to a state variable `r : R`. -/
inductive TSLFormula (L : FirstOrder.Language.{u, v}) (R : Type uR) (I : Type uI) where
  /-- Atomic theory predicate `p ∈ E_T^B(R ∪ I)`. -/
  | ap (p : L.Formula (R ⊕ I))
  /-- Register update `[r ← e]` with `r ∈ R` and `e ∈ E_T^T(R ⊕ I)`. -/
  | upd (r : R) (e : L.Term (R ⊕ I))
  /-- Boolean constant `true`. -/
  | top
  /-- Boolean constant `false`. -/
  | bot
  /-- Logical negation `¬φ`. -/
  | not (φ : TSLFormula L R I)
  /-- Logical conjunction `φ ∧ ψ`. -/
  | and (φ ψ : TSLFormula L R I)
  /-- Temporal until `φ U ψ`. -/
  | untilOp (φ ψ : TSLFormula L R I)
  /-- Temporal next `X φ`. -/
  | next (φ : TSLFormula L R I)

namespace TSLFormula

variable {L : FirstOrder.Language.{u, v}} {R : Type uR} {I : Type uI}

/-- Disjunction `φ ∨ ψ`. -/
def or (φ ψ : TSLFormula L R I) : TSLFormula L R I :=
  (φ.not.and ψ.not).not

/-- Implication `φ → ψ`. -/
def imp (φ ψ : TSLFormula L R I) : TSLFormula L R I :=
  φ.not.or ψ

/-- Temporal eventually `F φ ≜ true U φ` (`main.tex:226`). -/
def eventually (φ : TSLFormula L R I) : TSLFormula L R I :=
  .untilOp .top φ

/-- Temporal globally `G φ ≜ ¬ F ¬ φ` (`main.tex:226`). -/
def globally (φ : TSLFormula L R I) : TSLFormula L R I :=
  (eventually φ.not).not

/-- Finite conjunction of a list of `TSL(T)` formulas. -/
def conj : List (TSLFormula L R I) → TSLFormula L R I
  | [] => .top
  | φ :: rest => φ.and (conj rest)

/-- Finite disjunction of a list of `TSL(T)` formulas. -/
def disj : List (TSLFormula L R I) → TSLFormula L R I
  | [] => .bot
  | φ :: rest => φ.or (disj rest)

theorem or_eq (φ ψ : TSLFormula L R I) : φ.or ψ = (φ.not.and ψ.not).not := by rfl

theorem imp_eq (φ ψ : TSLFormula L R I) : φ.imp ψ = φ.not.or ψ := by rfl

theorem eventually_eq (φ : TSLFormula L R I) : φ.eventually = .untilOp .top φ := by rfl

theorem globally_eq (φ : TSLFormula L R I) : φ.globally = φ.not.eventually.not := by rfl

theorem conj_nil : (conj ([] : List (TSLFormula L R I))) = .top := by rfl

theorem conj_cons (φ : TSLFormula L R I) (rest : List (TSLFormula L R I)) :
    conj (φ :: rest) = φ.and (conj rest) := by rfl

theorem disj_nil : (disj ([] : List (TSLFormula L R I))) = .bot := by rfl

theorem disj_cons (φ : TSLFormula L R I) (rest : List (TSLFormula L R I)) :
    disj (φ :: rest) = φ.or (disj rest) := by rfl

/-- Conjunction of updates `[r ← u r]` for all registers `r` in a list. -/
def updateConjList (rs : List R) (u : RawUpdateFn L R I) : TSLFormula L R I :=
  conj (rs.map fun r ↦ .upd r (u r))

/-- Conjunction of updates `[r ← u r]` over all registers `r : R` (`Fintype R`). -/
noncomputable def updateConj [Fintype R] (u : RawUpdateFn L R I) : TSLFormula L R I :=
  updateConjList (Finset.univ : Finset R).toList u

theorem updateConjList_eq (rs : List R) (u : RawUpdateFn L R I) :
    updateConjList rs u = conj (rs.map fun r ↦ .upd r (u r)) := by rfl

theorem updateConj_eq [Fintype R] (u : RawUpdateFn L R I) :
    updateConj u = updateConjList (Finset.univ : Finset R).toList u := by rfl

/-- Predicate asserting that every atomic theory predicate occurring in `φ` lies in `P`. -/
def UsesPreds (P : Finset (L.Formula (R ⊕ I))) : TSLFormula L R I → Prop
  | .ap p => p ∈ P
  | .upd _ _ => True
  | .top => True
  | .bot => True
  | .not φ => UsesPreds P φ
  | .and φ ψ => UsesPreds P φ ∧ UsesPreds P ψ
  | .untilOp φ ψ => UsesPreds P φ ∧ UsesPreds P ψ
  | .next φ => UsesPreds P φ

@[simp]
theorem usesPreds_ap (P : Finset (L.Formula (R ⊕ I))) (p : L.Formula (R ⊕ I)) :
    (ap p).UsesPreds P ↔ p ∈ P := by rfl

@[simp]
theorem usesPreds_upd (P : Finset (L.Formula (R ⊕ I))) (r : R) (e : L.Term (R ⊕ I)) :
    (upd r e).UsesPreds P ↔ True := by rfl

@[simp]
theorem usesPreds_top (P : Finset (L.Formula (R ⊕ I))) :
    (top : TSLFormula L R I).UsesPreds P ↔ True := by rfl

@[simp]
theorem usesPreds_bot (P : Finset (L.Formula (R ⊕ I))) :
    (bot : TSLFormula L R I).UsesPreds P ↔ True := by rfl

@[simp]
theorem usesPreds_not (P : Finset (L.Formula (R ⊕ I))) (φ : TSLFormula L R I) :
    φ.not.UsesPreds P ↔ φ.UsesPreds P := by rfl

theorem usesPreds_and_iff (P : Finset (L.Formula (R ⊕ I))) (φ ψ : TSLFormula L R I) :
    (φ.and ψ).UsesPreds P ↔ φ.UsesPreds P ∧ ψ.UsesPreds P := by rfl

theorem usesPreds_untilOp_iff (P : Finset (L.Formula (R ⊕ I))) (φ ψ : TSLFormula L R I) :
    (φ.untilOp ψ).UsesPreds P ↔ φ.UsesPreds P ∧ ψ.UsesPreds P := by rfl

@[simp]
theorem usesPreds_next (P : Finset (L.Formula (R ⊕ I))) (φ : TSLFormula L R I) :
    φ.next.UsesPreds P ↔ φ.UsesPreds P := by rfl

theorem usesPreds_or_iff (P : Finset (L.Formula (R ⊕ I))) (φ ψ : TSLFormula L R I) :
    (φ.or ψ).UsesPreds P ↔ φ.UsesPreds P ∧ ψ.UsesPreds P := by
  simp only [or, usesPreds_not, usesPreds_and_iff]

theorem usesPreds_imp_iff (P : Finset (L.Formula (R ⊕ I))) (φ ψ : TSLFormula L R I) :
    (φ.imp ψ).UsesPreds P ↔ φ.UsesPreds P ∧ ψ.UsesPreds P := by
  simp only [imp, usesPreds_or_iff, usesPreds_not]

theorem usesPreds_eventually_iff (P : Finset (L.Formula (R ⊕ I))) (φ : TSLFormula L R I) :
    φ.eventually.UsesPreds P ↔ φ.UsesPreds P := by
  simp only [eventually, usesPreds_untilOp_iff, usesPreds_top, true_and]

theorem usesPreds_globally_iff (P : Finset (L.Formula (R ⊕ I))) (φ : TSLFormula L R I) :
    φ.globally.UsesPreds P ↔ φ.UsesPreds P := by
  simp only [globally, usesPreds_not, usesPreds_eventually_iff]

theorem usesPreds_conj_iff (P : Finset (L.Formula (R ⊕ I))) (φs : List (TSLFormula L R I)) :
    (conj φs).UsesPreds P ↔ ∀ φ ∈ φs, φ.UsesPreds P := by
  induction φs with
  | nil => simp [conj]
  | cons φ rest ih => simp [conj, usesPreds_and_iff, ih]

/-- Predicate asserting that every update `[r ← e]` occurring in `φ` lies in `U.allowed r`. -/
def UsesUpdates (U : UpdateAlphabet L R I) : TSLFormula L R I → Prop
  | .ap _ => True
  | .upd r e => e ∈ U.allowed r
  | .top => True
  | .bot => True
  | .not φ => UsesUpdates U φ
  | .and φ ψ => UsesUpdates U φ ∧ UsesUpdates U ψ
  | .untilOp φ ψ => UsesUpdates U φ ∧ UsesUpdates U ψ
  | .next φ => UsesUpdates U φ

/-- Polarity-aware syntactic check: `PolarityUpdates pol φ` holds when `pol = true` means updates
appear only positively in `φ`, and `pol = false` means updates appear only negatively in `φ`. -/
def PolarityUpdates : Bool → TSLFormula L R I → Prop
  | _, .ap _ => True
  | pol, .upd _ _ => pol = true
  | _, .top => True
  | _, .bot => True
  | pol, .not φ => PolarityUpdates (!pol) φ
  | pol, .and φ ψ => PolarityUpdates pol φ ∧ PolarityUpdates pol ψ
  | pol, .untilOp φ ψ => PolarityUpdates pol φ ∧ PolarityUpdates pol ψ
  | pol, .next φ => PolarityUpdates pol φ

/-- A `TSL(T)` formula has only positive updates if every update `[r ← e]` lies under an even
number of negations. -/
def PositiveUpdates (φ : TSLFormula L R I) : Prop :=
  PolarityUpdates true φ

@[simp]
theorem polarityUpdates_ap (pol : Bool) (p : L.Formula (R ⊕ I)) :
    (ap p : TSLFormula L R I).PolarityUpdates pol ↔ True := by rfl

@[simp]
theorem polarityUpdates_top (pol : Bool) :
    (top : TSLFormula L R I).PolarityUpdates pol ↔ True := by rfl

@[simp]
theorem polarityUpdates_bot (pol : Bool) :
    (bot : TSLFormula L R I).PolarityUpdates pol ↔ True := by rfl

@[simp]
theorem polarityUpdates_not (pol : Bool) (φ : TSLFormula L R I) :
    φ.not.PolarityUpdates pol ↔ φ.PolarityUpdates (!pol) := by rfl

theorem polarityUpdates_and_iff (pol : Bool) (φ ψ : TSLFormula L R I) :
    (φ.and ψ).PolarityUpdates pol ↔ φ.PolarityUpdates pol ∧ ψ.PolarityUpdates pol := by rfl

theorem positiveUpdates_imp_iff (φ ψ : TSLFormula L R I) :
    (φ.imp ψ).PositiveUpdates ↔ φ.PolarityUpdates false ∧ ψ.PositiveUpdates := by
  simp [imp, or, PositiveUpdates, PolarityUpdates]

@[simp]
theorem positiveUpdates_not_iff (φ : TSLFormula L R I) :
    φ.not.PositiveUpdates ↔ φ.PolarityUpdates false := by rfl

@[simp]
theorem positiveUpdates_ap (p : L.Formula (R ⊕ I)) :
    (ap p : TSLFormula L R I).PositiveUpdates ↔ True := by rfl

@[simp]
theorem positiveUpdates_upd (r : R) (e : L.Term (R ⊕ I)) :
    (upd r e : TSLFormula L R I).PositiveUpdates ↔ True := by
  simp [PositiveUpdates, PolarityUpdates]

@[simp]
theorem positiveUpdates_top : (top : TSLFormula L R I).PositiveUpdates ↔ True := by rfl

@[simp]
theorem positiveUpdates_bot : (bot : TSLFormula L R I).PositiveUpdates ↔ True := by rfl

theorem positiveUpdates_and_iff (φ ψ : TSLFormula L R I) :
    (φ.and ψ).PositiveUpdates ↔ φ.PositiveUpdates ∧ ψ.PositiveUpdates := by rfl

theorem positiveUpdates_untilOp_iff (φ ψ : TSLFormula L R I) :
    (φ.untilOp ψ).PositiveUpdates ↔ φ.PositiveUpdates ∧ ψ.PositiveUpdates := by rfl

@[simp]
theorem positiveUpdates_next (φ : TSLFormula L R I) :
    φ.next.PositiveUpdates ↔ φ.PositiveUpdates := by rfl

theorem positiveUpdates_or_iff (φ ψ : TSLFormula L R I) :
    (φ.or ψ).PositiveUpdates ↔ φ.PositiveUpdates ∧ ψ.PositiveUpdates := by
  simp [or, PositiveUpdates, PolarityUpdates]

theorem positiveUpdates_eventually_iff (φ : TSLFormula L R I) :
    φ.eventually.PositiveUpdates ↔ φ.PositiveUpdates := by
  simp [eventually, PositiveUpdates, PolarityUpdates]

theorem positiveUpdates_globally_iff (φ : TSLFormula L R I) :
    φ.globally.PositiveUpdates ↔ φ.PositiveUpdates := by
  simp [globally, eventually, PositiveUpdates, PolarityUpdates]

theorem positiveUpdates_disj_iff (φs : List (TSLFormula L R I)) :
    (disj φs).PositiveUpdates ↔ ∀ φ ∈ φs, φ.PositiveUpdates := by
  induction φs with
  | nil => simp [disj]
  | cons φ rest ih => simp [disj, positiveUpdates_or_iff, ih]

end TSLFormula

/-- An extended theory trace recording, at each time step `k : ℕ`, the state valuation
`states k : R → T`, input valuation `inputs k : I → T`, and chosen update function
`updates k : RawUpdateFn L R I`. -/
@[ext]
structure TheoryTrace (L : FirstOrder.Language.{u, v}) (T : Type w) (R : Type uR) (I : Type uI)
    where
  /-- Sequence of register valuations `r₀, r₁, ...`. -/
  states : ωSequence (R → T)
  /-- Sequence of input valuations `i₀, i₁, ...`. -/
  inputs : ωSequence (I → T)
  /-- Sequence of update functions `u₀, u₁, ...`. -/
  updates : ωSequence (RawUpdateFn L R I)

namespace TheoryTrace

variable {L : FirstOrder.Language.{u, v}} {T : Type w} {R : Type uR} {I : Type uI}

/-- Shift a trace forward by `k` time steps. -/
def drop (k : ℕ) (ρ : TheoryTrace L T R I) : TheoryTrace L T R I where
  states := ρ.states.drop k
  inputs := ρ.inputs.drop k
  updates := ρ.updates.drop k

@[simp]
theorem drop_zero (ρ : TheoryTrace L T R I) : ρ.drop 0 = ρ := by
  ext k r <;> simp [drop]

@[simp]
theorem drop_drop (m n : ℕ) (ρ : TheoryTrace L T R I) :
    (ρ.drop m).drop n = ρ.drop (m + n) := by
  ext k r <;> simp [drop, ωSequence.drop_drop]

@[simp]
theorem drop_states (k n : ℕ) (ρ : TheoryTrace L T R I) :
    (ρ.drop k).states n = ρ.states (k + n) := by
  simp [drop, ωSequence.get_drop]

@[simp]
theorem drop_inputs (k n : ℕ) (ρ : TheoryTrace L T R I) :
    (ρ.drop k).inputs n = ρ.inputs (k + n) := by
  simp [drop, ωSequence.get_drop]

@[simp]
theorem drop_updates (k n : ℕ) (ρ : TheoryTrace L T R I) :
    (ρ.drop k).updates n = ρ.updates (k + n) := by
  simp [drop, ωSequence.get_drop]

/-- A `TheoryTrace` is a valid theory run if each next register valuation is obtained by applying
the current update function to the current register and input valuations. -/
def IsValidRun [L.Structure T] (ρ : TheoryTrace L T R I) : Prop :=
  ∀ k : ℕ, ρ.states (k + 1) = applyUpdate (ρ.updates k) (ρ.states k) (ρ.inputs k)

theorem IsValidRun.step [L.Structure T] {ρ : TheoryTrace L T R I} (h : ρ.IsValidRun) (k : ℕ) :
    ρ.states (k + 1) = applyUpdate (ρ.updates k) (ρ.states k) (ρ.inputs k) :=
  h k

theorem IsValidRun.drop [L.Structure T] {ρ : TheoryTrace L T R I} (h : ρ.IsValidRun) (k : ℕ) :
    (ρ.drop k).IsValidRun := by
  intro j
  have hk := h (k + j)
  simpa [TheoryTrace.drop, Nat.add_assoc] using hk

/-- Forget the update labels, projecting to the value trace `(r_k, i_k)_{k ≥ 0}` of `main.tex:214`.
-/
def toValueTrace (ρ : TheoryTrace L T R I) : ωSequence ((R → T) × (I → T)) :=
  ωSequence.zip Prod.mk ρ.states ρ.inputs

@[simp]
theorem toValueTrace_apply (ρ : TheoryTrace L T R I) (k : ℕ) :
    ρ.toValueTrace k = (ρ.states k, ρ.inputs k) := by
  simp [toValueTrace]

@[simp]
theorem toValueTrace_drop (k : ℕ) (ρ : TheoryTrace L T R I) :
    (ρ.drop k).toValueTrace = ρ.toValueTrace.drop k := by
  ext n <;> simp [toValueTrace, drop]

end TheoryTrace

namespace TSLFormula

variable {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
  {R : Type uR} {I : Type uI}

/-- Standard `TSL(T)` satisfaction relation on extended traces (`ρ ⊨ φ`), where `[r ← e]` holds at
step `0` iff the emitted update assigns term `e` to register `r`. -/
def Satisfies (ρ : TheoryTrace L T R I) : TSLFormula L R I → Prop
  | .ap p => p.Realize (Sum.elim (ρ.states 0) (ρ.inputs 0))
  | .upd r e => ρ.updates 0 r = e
  | .top => True
  | .bot => False
  | .not φ => ¬ Satisfies ρ φ
  | .and φ ψ => Satisfies ρ φ ∧ Satisfies ρ ψ
  | .untilOp φ ψ => ∃ j : ℕ, Satisfies (ρ.drop j) ψ ∧ ∀ i < j, Satisfies (ρ.drop i) φ
  | .next φ => Satisfies (ρ.drop 1) φ

@[simp]
theorem satisfies_ap (ρ : TheoryTrace L T R I) (p : L.Formula (R ⊕ I)) :
    (ap p).Satisfies ρ ↔ p.Realize (Sum.elim (ρ.states 0) (ρ.inputs 0)) := by
  rfl

@[simp]
theorem satisfies_upd (ρ : TheoryTrace L T R I) (r : R) (e : L.Term (R ⊕ I)) :
    (upd r e).Satisfies ρ ↔ ρ.updates 0 r = e := by
  rfl

@[simp]
theorem satisfies_top (ρ : TheoryTrace L T R I) : (top : TSLFormula L R I).Satisfies ρ ↔ True := by
  rfl

@[simp]
theorem satisfies_bot (ρ : TheoryTrace L T R I) :
    (bot : TSLFormula L R I).Satisfies ρ ↔ False := by
  rfl

@[simp]
theorem satisfies_not (ρ : TheoryTrace L T R I) (φ : TSLFormula L R I) :
    φ.not.Satisfies ρ ↔ ¬ φ.Satisfies ρ := by
  rfl

@[simp]
theorem satisfies_and (ρ : TheoryTrace L T R I) (φ ψ : TSLFormula L R I) :
    (φ.and ψ).Satisfies ρ ↔ φ.Satisfies ρ ∧ ψ.Satisfies ρ := by
  rfl

theorem satisfies_untilOp_iff (ρ : TheoryTrace L T R I) (φ ψ : TSLFormula L R I) :
    (φ.untilOp ψ).Satisfies ρ ↔
      ∃ j : ℕ, ψ.Satisfies (ρ.drop j) ∧ ∀ i < j, φ.Satisfies (ρ.drop i) := by
  rfl

@[simp]
theorem satisfies_next (ρ : TheoryTrace L T R I) (φ : TSLFormula L R I) :
    φ.next.Satisfies ρ ↔ φ.Satisfies (ρ.drop 1) := by
  rfl

theorem satisfies_or_iff (ρ : TheoryTrace L T R I) (φ ψ : TSLFormula L R I) :
    (φ.or ψ).Satisfies ρ ↔ φ.Satisfies ρ ∨ ψ.Satisfies ρ := by
  simp only [or, satisfies_not, satisfies_and]
  tauto

theorem satisfies_imp_iff (ρ : TheoryTrace L T R I) (φ ψ : TSLFormula L R I) :
    (φ.imp ψ).Satisfies ρ ↔ (φ.Satisfies ρ → ψ.Satisfies ρ) := by
  simp only [imp, satisfies_or_iff, satisfies_not]
  tauto

theorem satisfies_eventually_iff (ρ : TheoryTrace L T R I) (φ : TSLFormula L R I) :
    φ.eventually.Satisfies ρ ↔ ∃ j : ℕ, φ.Satisfies (ρ.drop j) := by
  simp [eventually, satisfies_untilOp_iff]

theorem satisfies_globally_iff (ρ : TheoryTrace L T R I) (φ : TSLFormula L R I) :
    φ.globally.Satisfies ρ ↔ ∀ j : ℕ, φ.Satisfies (ρ.drop j) := by
  simp [globally, satisfies_eventually_iff]

theorem satisfies_conj_iff (ρ : TheoryTrace L T R I) (φs : List (TSLFormula L R I)) :
    (conj φs).Satisfies ρ ↔ ∀ φ ∈ φs, φ.Satisfies ρ := by
  induction φs with
  | nil => simp [conj]
  | cons φ rest ih =>
    simp [conj, ih]

theorem satisfies_disj_iff (ρ : TheoryTrace L T R I) (φs : List (TSLFormula L R I)) :
    (disj φs).Satisfies ρ ↔ ∃ φ ∈ φs, φ.Satisfies ρ := by
  induction φs with
  | nil => simp [disj]
  | cons φ rest ih =>
    simp [disj, satisfies_or_iff, ih]

theorem satisfies_updateConjList_iff (ρ : TheoryTrace L T R I) (rs : List R)
    (u : RawUpdateFn L R I) :
    (updateConjList rs u).Satisfies ρ ↔ ∀ r ∈ rs, ρ.updates 0 r = u r := by
  simp [updateConjList, satisfies_conj_iff]

theorem satisfies_updateConj_iff [Fintype R] (ρ : TheoryTrace L T R I) (u : RawUpdateFn L R I) :
    (updateConj u).Satisfies ρ ↔ ρ.updates 0 = u := by
  rw [updateConj, satisfies_updateConjList_iff]
  constructor
  · intro h
    funext r
    exact h r (by simp)
  · intro h r _
    exact congrFun h r

/-- Literal value-equality `TSL(T)` semantics (`main.tex:214-224`), evaluated directly on a trace
`ρ ∈ (R × I)^ω`, where `[r ← e]` holds iff the next register value `(ρ 1).1 r` equals the
evaluation of `e` at `(ρ 0).1, (ρ 0).2`. -/
def ValueSatisfies (ρ : ωSequence ((R → T) × (I → T))) : TSLFormula L R I → Prop
  | .ap p => p.Realize (Sum.elim (ρ 0).1 (ρ 0).2)
  | .upd r e => (ρ 1).1 r = e.realize (Sum.elim (ρ 0).1 (ρ 0).2)
  | .top => True
  | .bot => False
  | .not φ => ¬ ValueSatisfies ρ φ
  | .and φ ψ => ValueSatisfies ρ φ ∧ ValueSatisfies ρ ψ
  | .untilOp φ ψ => ∃ j : ℕ, ValueSatisfies (ρ.drop j) ψ ∧ ∀ i < j, ValueSatisfies (ρ.drop i) φ
  | .next φ => ValueSatisfies (ρ.drop 1) φ

@[simp]
theorem valueSatisfies_ap (ρ : ωSequence ((R → T) × (I → T))) (p : L.Formula (R ⊕ I)) :
    (ap p).ValueSatisfies ρ ↔ p.Realize (Sum.elim (ρ 0).1 (ρ 0).2) := by rfl

@[simp]
theorem valueSatisfies_upd (ρ : ωSequence ((R → T) × (I → T))) (r : R) (e : L.Term (R ⊕ I)) :
    (upd r e).ValueSatisfies ρ ↔ (ρ 1).1 r = e.realize (Sum.elim (ρ 0).1 (ρ 0).2) := by rfl

@[simp]
theorem valueSatisfies_top (ρ : ωSequence ((R → T) × (I → T))) :
    (top : TSLFormula L R I).ValueSatisfies ρ ↔ True := by rfl

@[simp]
theorem valueSatisfies_bot (ρ : ωSequence ((R → T) × (I → T))) :
    (bot : TSLFormula L R I).ValueSatisfies ρ ↔ False := by rfl

@[simp]
theorem valueSatisfies_not (ρ : ωSequence ((R → T) × (I → T))) (φ : TSLFormula L R I) :
    φ.not.ValueSatisfies ρ ↔ ¬ φ.ValueSatisfies ρ := by rfl

@[simp]
theorem valueSatisfies_and (ρ : ωSequence ((R → T) × (I → T))) (φ ψ : TSLFormula L R I) :
    (φ.and ψ).ValueSatisfies ρ ↔ φ.ValueSatisfies ρ ∧ ψ.ValueSatisfies ρ := by rfl

theorem valueSatisfies_untilOp_iff (ρ : ωSequence ((R → T) × (I → T))) (φ ψ : TSLFormula L R I) :
    (φ.untilOp ψ).ValueSatisfies ρ ↔
      ∃ j : ℕ, ψ.ValueSatisfies (ρ.drop j) ∧ ∀ i < j, φ.ValueSatisfies (ρ.drop i) := by
  rfl

@[simp]
theorem valueSatisfies_next (ρ : ωSequence ((R → T) × (I → T))) (φ : TSLFormula L R I) :
    φ.next.ValueSatisfies ρ ↔ φ.ValueSatisfies (ρ.drop 1) := by rfl

theorem valueSatisfies_or_iff (ρ : ωSequence ((R → T) × (I → T))) (φ ψ : TSLFormula L R I) :
    (φ.or ψ).ValueSatisfies ρ ↔ φ.ValueSatisfies ρ ∨ ψ.ValueSatisfies ρ := by
  simp only [or, ValueSatisfies]
  tauto

theorem valueSatisfies_imp_iff (ρ : ωSequence ((R → T) × (I → T))) (φ ψ : TSLFormula L R I) :
    (φ.imp ψ).ValueSatisfies ρ ↔ (φ.ValueSatisfies ρ → ψ.ValueSatisfies ρ) := by
  simp only [imp, valueSatisfies_or_iff, ValueSatisfies]
  tauto

theorem valueSatisfies_eventually_iff (ρ : ωSequence ((R → T) × (I → T))) (φ : TSLFormula L R I) :
    φ.eventually.ValueSatisfies ρ ↔ ∃ j : ℕ, φ.ValueSatisfies (ρ.drop j) := by
  simp [eventually, ValueSatisfies]

theorem valueSatisfies_globally_iff (ρ : ωSequence ((R → T) × (I → T))) (φ : TSLFormula L R I) :
    φ.globally.ValueSatisfies ρ ↔ ∀ j : ℕ, φ.ValueSatisfies (ρ.drop j) := by
  simp [globally, valueSatisfies_eventually_iff, ValueSatisfies]

theorem valueSatisfies_conj_iff (ρ : ωSequence ((R → T) × (I → T)))
    (φs : List (TSLFormula L R I)) :
    (conj φs).ValueSatisfies ρ ↔ ∀ φ ∈ φs, φ.ValueSatisfies ρ := by
  induction φs with
  | nil => simp [conj]
  | cons φ rest ih => simp [conj, ih]

theorem valueSatisfies_disj_iff (ρ : ωSequence ((R → T) × (I → T)))
    (φs : List (TSLFormula L R I)) :
    (disj φs).ValueSatisfies ρ ↔ ∃ φ ∈ φs, φ.ValueSatisfies ρ := by
  induction φs with
  | nil => simp [disj]
  | cons φ rest ih => simp [disj, valueSatisfies_or_iff, ih]

theorem valueSatisfies_updateConj_iff [Fintype R] (ρ : ωSequence ((R → T) × (I → T)))
    (u : RawUpdateFn L R I) :
    (updateConj u).ValueSatisfies ρ ↔ (ρ 1).1 = applyUpdate u (ρ 0).1 (ρ 0).2 := by
  rw [updateConj, updateConjList, valueSatisfies_conj_iff]
  constructor
  · intro h
    funext r
    exact h (.upd r (u r)) (List.mem_map.mpr ⟨r, by simp, rfl⟩)
  · intro h ψ hψ
    rcases List.mem_map.mp hψ with ⟨r, _, rfl⟩
    exact congrFun h r

private theorem polarity_transfer {pol : Bool} {φ : TSLFormula L R I}
    (hpol : PolarityUpdates pol φ) :
    ∀ {ρ : TheoryTrace L T R I}, ρ.IsValidRun →
      (if pol then φ.Satisfies ρ → φ.ValueSatisfies ρ.toValueTrace
       else φ.ValueSatisfies ρ.toValueTrace → φ.Satisfies ρ) := by
  induction φ generalizing pol with
  | ap p =>
    intro ρ _
    cases pol <;> simp [Satisfies, ValueSatisfies, TheoryTrace.toValueTrace]
  | upd r e =>
    intro ρ hvalid
    cases pol with
    | false => cases hpol
    | true =>
      intro hsat
      change (ρ.states 1) r = e.realize (Sum.elim (ρ.states 0) (ρ.inputs 0))
      rw [hvalid 0, applyUpdate_apply, hsat]
  | top =>
    intro ρ _
    cases pol <;> simp [Satisfies, ValueSatisfies]
  | bot =>
    intro ρ _
    cases pol <;> simp [Satisfies, ValueSatisfies]
  | not φ ih =>
    intro ρ hvalid
    have hrec := ih hpol hvalid
    cases pol with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrec
      intro hns hv
      exact hns (hrec hv)
    | false =>
      simp only [Bool.not_false, ↓reduceIte] at hrec
      intro hnv hs
      exact hnv (hrec hs)
  | and φ ψ ihφ ihψ =>
    intro ρ hvalid
    have h1 := ihφ hpol.1 hvalid
    have h2 := ihψ hpol.2 hvalid
    cases pol with
    | true =>
      rintro ⟨hs1, hs2⟩
      exact ⟨h1 hs1, h2 hs2⟩
    | false =>
      rintro ⟨hv1, hv2⟩
      exact ⟨h1 hv1, h2 hv2⟩
  | untilOp φ ψ ihφ ihψ =>
    intro ρ hvalid
    cases pol with
    | true =>
      rintro ⟨j, hj, hi⟩
      refine ⟨j, ?_, fun i hil ↦ ?_⟩
      · rw [← TheoryTrace.toValueTrace_drop]
        exact ihψ hpol.2 (hvalid.drop j) hj
      · rw [← TheoryTrace.toValueTrace_drop]
        exact ihφ hpol.1 (hvalid.drop i) (hi i hil)
    | false =>
      rintro ⟨j, hj, hi⟩
      refine ⟨j, ?_, fun i hil ↦ ?_⟩
      · rw [← TheoryTrace.toValueTrace_drop] at hj
        exact ihψ hpol.2 (hvalid.drop j) hj
      · have h := hi i hil
        rw [← TheoryTrace.toValueTrace_drop] at h
        exact ihφ hpol.1 (hvalid.drop i) h
  | next φ ih =>
    intro ρ hvalid
    have hrec := ih hpol (hvalid.drop 1)
    cases pol with
    | true =>
      intro hs
      change φ.ValueSatisfies (ρ.toValueTrace.drop 1)
      rw [← TheoryTrace.toValueTrace_drop]
      exact hrec hs
    | false =>
      intro hv
      change φ.Satisfies (ρ.drop 1)
      change φ.ValueSatisfies (ρ.toValueTrace.drop 1) at hv
      rw [← TheoryTrace.toValueTrace_drop] at hv
      exact hrec hv

/-- On any valid theory run, standard update-choice satisfaction implies literal value-equality
satisfaction whenever updates occur only positively in `φ`. -/
theorem Satisfies.toValueSatisfies_of_positiveUpdates {ρ : TheoryTrace L T R I}
    {φ : TSLFormula L R I} (hvalid : ρ.IsValidRun) (hpos : φ.PositiveUpdates)
    (hsat : φ.Satisfies ρ) :
    φ.ValueSatisfies ρ.toValueTrace :=
  polarity_transfer hpos hvalid hsat

end TSLFormula

/-! ### Section 2.3: Theory Mealy and Moore Machines -/

/-- Evaluate a finite set of predicates `P ⊆ E_T^B(R ∪ I)` at a state/input valuation `(r, i)`,
corresponding to `P_{(r, i)} ⊆ P` in `main.tex:234`. -/
noncomputable def evalPreds {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
    {R : Type uR} {I : Type uI} (P : Finset (L.Formula (R ⊕ I)))
    (r : R → T) (i : I → T) : P → Bool :=
  fun p ↦ @decide (p.1.Realize (Sum.elim r i)) (Classical.propDecidable _)

@[simp]
theorem evalPreds_eq_true_iff {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
    {R : Type uR} {I : Type uI} (P : Finset (L.Formula (R ⊕ I)))
    (r : R → T) (i : I → T) (p : P) :
    evalPreds P r i p = true ↔ p.1.Realize (Sum.elim r i) := by
  simp [evalPreds]

/-- A Theory Mealy machine `M_T = (Q, q0, P, δ, μ)` (`main.tex:232`) operating over a finite
update alphabet `U`. Realization quantifies universally over environment-chosen initial register
valuations `r₀ : R → T` and input streams `i : ωSequence (I → T)` (`main.tex:116, 300, 593, 879`).
-/
structure TheoryMealyMachine (L : FirstOrder.Language.{u, v}) (R : Type uR) (I : Type uI)
    (U : UpdateAlphabet L R I) (Q : Type uQ) where
  /-- Initial control state `q₀ ∈ Q`. -/
  q0 : Q
  /-- Finite set of theory predicates `P ⊆ E_T^B(R ∪ I)` observed by the controller. -/
  preds : Finset (L.Formula (R ⊕ I))
  /-- Transition function `δ : Q × 2^P → Q`. -/
  δ : Q → (preds → Bool) → Q
  /-- Update selection function `μ : Q × 2^P → U`. -/
  μ : Q → (preds → Bool) → UpdateFn U

namespace TheoryMealyMachine

variable {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
  {R : Type uR} {I : Type uI} {U : UpdateAlphabet L R I} {Q : Type uQ}

/-- Sequence of configurations `(q_k, r_k)` along the run of `M` starting from initial register
valuation `r0` under input stream `ins` (`main.tex:236`). -/
noncomputable def runCfg (M : TheoryMealyMachine L R I U Q) (r0 : R → T)
    (ins : ωSequence (I → T)) : ℕ → Q × (R → T)
  | 0 => (M.q0, r0)
  | k + 1 =>
    let cfg := runCfg M r0 ins k
    let pv := evalPreds M.preds cfg.2 (ins k)
    (M.δ cfg.1 pv, applyUpdate (M.μ cfg.1 pv).term cfg.2 (ins k))

@[simp]
theorem runCfg_zero (M : TheoryMealyMachine L R I U Q) (r0 : R → T) (ins : ωSequence (I → T)) :
    M.runCfg r0 ins 0 = (M.q0, r0) := by
  rfl

@[simp]
theorem runCfg_succ (M : TheoryMealyMachine L R I U Q) (r0 : R → T) (ins : ωSequence (I → T))
    (k : ℕ) :
    M.runCfg r0 ins (k + 1) =
      (M.δ (M.runCfg r0 ins k).1 (evalPreds M.preds (M.runCfg r0 ins k).2 (ins k)),
        applyUpdate
          (M.μ (M.runCfg r0 ins k).1 (evalPreds M.preds (M.runCfg r0 ins k).2 (ins k))).term
          (M.runCfg r0 ins k).2 (ins k)) := by
  rfl

/-- Extended theory trace induced by `M` from initial register valuation `r0` and input stream
`ins`. -/
noncomputable def trace (M : TheoryMealyMachine L R I U Q) (r0 : R → T)
    (ins : ωSequence (I → T)) : TheoryTrace L T R I where
  states := ωSequence.mk fun k ↦ (M.runCfg r0 ins k).2
  inputs := ins
  updates := ωSequence.mk fun k ↦
    (M.μ (M.runCfg r0 ins k).1 (evalPreds M.preds (M.runCfg r0 ins k).2 (ins k))).term

@[simp]
theorem trace_states (M : TheoryMealyMachine L R I U Q) (r0 : R → T)
    (ins : ωSequence (I → T)) (k : ℕ) :
    (M.trace r0 ins).states k = (M.runCfg r0 ins k).2 := by
  rfl

@[simp]
theorem trace_inputs (M : TheoryMealyMachine L R I U Q) (r0 : R → T)
    (ins : ωSequence (I → T)) (k : ℕ) :
    (M.trace r0 ins).inputs k = ins k := by
  rfl

@[simp]
theorem trace_updates (M : TheoryMealyMachine L R I U Q) (r0 : R → T)
    (ins : ωSequence (I → T)) (k : ℕ) :
    (M.trace r0 ins).updates k =
      (M.μ (M.runCfg r0 ins k).1 (evalPreds M.preds (M.runCfg r0 ins k).2 (ins k))).term := by
  rfl

/-- Every trace of a Theory Mealy machine is a valid theory run. -/
theorem trace_isValidRun (M : TheoryMealyMachine L R I U Q) (r0 : R → T)
    (ins : ωSequence (I → T)) :
    (M.trace r0 ins).IsValidRun := by
  intro k
  rfl

/-- `M` realizes `φ` (`M ⊨ φ`, `main.tex:238`) iff every initial register valuation `r0` and input
stream `ins` induces a trace satisfying `φ`. -/
def Realizes (M : TheoryMealyMachine L R I U Q) (φ : TSLFormula L R I) : Prop :=
  ∀ (r0 : R → T) (ins : ωSequence (I → T)), φ.Satisfies (M.trace r0 ins)

theorem realizes_iff (M : TheoryMealyMachine L R I U Q) (φ : TSLFormula L R I) :
    M.Realizes (T := T) φ ↔
      ∀ (r0 : R → T) (ins : ωSequence (I → T)), φ.Satisfies (M.trace r0 ins) := by
  rfl

/-- Realization of `φ` under literal value-equality semantics (`main.tex:217`). -/
def ValueRealizes (M : TheoryMealyMachine L R I U Q) (φ : TSLFormula L R I) : Prop :=
  ∀ (r0 : R → T) (ins : ωSequence (I → T)), φ.ValueSatisfies (M.trace r0 ins).toValueTrace

theorem valueRealizes_iff (M : TheoryMealyMachine L R I U Q) (φ : TSLFormula L R I) :
    M.ValueRealizes (T := T) φ ↔
      ∀ (r0 : R → T) (ins : ωSequence (I → T)), φ.ValueSatisfies (M.trace r0 ins).toValueTrace := by
  rfl

/-- Realization with a fixed Mealy-chosen initial valuation `r0` (for documenting the discrepancy in
`main.tex:232` vs. `main.tex:593, 663`). -/
def FixedInitRealizes (M : TheoryMealyMachine L R I U Q) (r0 : R → T)
    (φ : TSLFormula L R I) : Prop :=
  ∀ ins : ωSequence (I → T), φ.Satisfies (M.trace r0 ins)

theorem fixedInitRealizes_iff (M : TheoryMealyMachine L R I U Q) (r0 : R → T)
    (φ : TSLFormula L R I) :
    M.FixedInitRealizes r0 φ ↔ ∀ ins : ωSequence (I → T), φ.Satisfies (M.trace r0 ins) := by
  rfl

theorem Realizes.toValueRealizes_of_positiveUpdates {M : TheoryMealyMachine L R I U Q}
    {φ : TSLFormula L R I} (hpos : φ.PositiveUpdates) (hreal : M.Realizes (T := T) φ) :
    M.ValueRealizes (T := T) φ :=
  fun r0 ins ↦ (hreal r0 ins).toValueSatisfies_of_positiveUpdates (M.trace_isValidRun r0 ins) hpos

end TheoryMealyMachine

/-- A Theory Moore machine `M_T = (Q, q0, P, r0, δ, ι)` (`main.tex:243`), reading update sequences
`u : ωSequence (UpdateFn U)` and producing input valuations `ι q r : I → T`. -/
structure TheoryMooreMachine (L : FirstOrder.Language.{u, v}) (T : Type w) (R : Type uR)
    (I : Type uI) (U : UpdateAlphabet L R I) (Q : Type uQ) where
  /-- Initial control state `q₀ ∈ Q`. -/
  q0 : Q
  /-- Finite set of predicates `P ⊆ E_T^B(R ∪ I)`. -/
  preds : Finset (L.Formula (R ⊕ I))
  /-- Initial register valuation `r₀ : R → T`. -/
  r0 : R → T
  /-- Transition function `δ : Q × U → Q`. -/
  δ : Q → UpdateFn U → Q
  /-- Output function `ι : Q × R → I` producing the environment input valuation. -/
  ι : Q → (R → T) → (I → T)

namespace TheoryMooreMachine

variable {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
  {R : Type uR} {I : Type uI} {U : UpdateAlphabet L R I} {Q : Type uQ}

/-- Sequence of configurations `(q_k, r_k)` along the run of `M'` induced by an infinite sequence of
update functions `us` (`main.tex:245`). -/
def runCfg (M' : TheoryMooreMachine L T R I U Q) (us : ωSequence (UpdateFn U)) :
    ℕ → Q × (R → T)
  | 0 => (M'.q0, M'.r0)
  | k + 1 =>
    let cfg := runCfg M' us k
    (M'.δ cfg.1 (us k), applyUpdate (us k).term cfg.2 (M'.ι cfg.1 cfg.2))

@[simp]
theorem runCfg_zero (M' : TheoryMooreMachine L T R I U Q) (us : ωSequence (UpdateFn U)) :
    M'.runCfg us 0 = (M'.q0, M'.r0) := by
  rfl

@[simp]
theorem runCfg_succ (M' : TheoryMooreMachine L T R I U Q) (us : ωSequence (UpdateFn U)) (k : ℕ) :
    M'.runCfg us (k + 1) =
      (M'.δ (M'.runCfg us k).1 (us k),
        applyUpdate (us k).term (M'.runCfg us k).2
          (M'.ι (M'.runCfg us k).1 (M'.runCfg us k).2)) := by
  rfl

/-- Extended theory trace induced by a Theory Moore machine on an update sequence `us`. -/
def trace (M' : TheoryMooreMachine L T R I U Q) (us : ωSequence (UpdateFn U)) :
    TheoryTrace L T R I where
  states := ωSequence.mk fun k ↦ (M'.runCfg us k).2
  inputs := ωSequence.mk fun k ↦ M'.ι (M'.runCfg us k).1 (M'.runCfg us k).2
  updates := ωSequence.mk fun k ↦ (us k).term

@[simp]
theorem trace_states (M' : TheoryMooreMachine L T R I U Q) (us : ωSequence (UpdateFn U)) (k : ℕ) :
    (M'.trace us).states k = (M'.runCfg us k).2 := by
  rfl

@[simp]
theorem trace_inputs (M' : TheoryMooreMachine L T R I U Q) (us : ωSequence (UpdateFn U)) (k : ℕ) :
    (M'.trace us).inputs k = M'.ι (M'.runCfg us k).1 (M'.runCfg us k).2 := by
  rfl

@[simp]
theorem trace_updates (M' : TheoryMooreMachine L T R I U Q) (us : ωSequence (UpdateFn U)) (k : ℕ) :
    (M'.trace us).updates k = (us k).term := by
  rfl

/-- Every trace of a Theory Moore machine is a valid theory run. -/
theorem trace_isValidRun (M' : TheoryMooreMachine L T R I U Q) (us : ωSequence (UpdateFn U)) :
    (M'.trace us).IsValidRun := by
  intro k
  rfl

/-- A Theory Moore machine realizes `φ` (`M' ⊨ φ`) iff every update sequence induces a trace
satisfying `φ`. -/
def Realizes (M' : TheoryMooreMachine L T R I U Q) (φ : TSLFormula L R I) : Prop :=
  ∀ us : ωSequence (UpdateFn U), φ.Satisfies (M'.trace us)

theorem realizes_iff (M' : TheoryMooreMachine L T R I U Q) (φ : TSLFormula L R I) :
    M'.Realizes φ ↔ ∀ us : ωSequence (UpdateFn U), φ.Satisfies (M'.trace us) := by
  rfl

end TheoryMooreMachine

/-! ### Joint Play Between Theory Mealy and Theory Moore Machines -/

section Play

variable {L : FirstOrder.Language.{u, v}} {T : Type w} [L.Structure T]
  {R : Type uR} {I : Type uI} {U : UpdateAlphabet L R I} {Q₁ : Type uQ} {Q₂ : Type uQ'}

/-- Joint configuration sequence `(q₁_k, q₂_k, r_k)` obtained by playing a Theory Mealy machine `M`
against a Theory Moore machine `M'`. -/
noncomputable def playCfg (M : TheoryMealyMachine L R I U Q₁)
    (M' : TheoryMooreMachine L T R I U Q₂) : ℕ → Q₁ × Q₂ × (R → T)
  | 0 => (M.q0, M'.q0, M'.r0)
  | k + 1 =>
    let cfg := playCfg M M' k
    let i := M'.ι cfg.2.1 cfg.2.2
    let pv := evalPreds M.preds cfg.2.2 i
    let u := M.μ cfg.1 pv
    (M.δ cfg.1 pv, M'.δ cfg.2.1 u, applyUpdate u.term cfg.2.2 i)

/-- Input stream produced by `M'` during the joint play with `M`. -/
noncomputable def playInputs (M : TheoryMealyMachine L R I U Q₁)
    (M' : TheoryMooreMachine L T R I U Q₂) : ωSequence (I → T) :=
  ωSequence.mk fun k ↦ M'.ι (playCfg M M' k).2.1 (playCfg M M' k).2.2

/-- Update stream produced by `M` during the joint play with `M'`. -/
noncomputable def playUpdates (M : TheoryMealyMachine L R I U Q₁)
    (M' : TheoryMooreMachine L T R I U Q₂) : ωSequence (UpdateFn U) :=
  ωSequence.mk fun k ↦
    M.μ (playCfg M M' k).1 (evalPreds M.preds (playCfg M M' k).2.2 (playInputs M M' k))

private theorem play_runCfg_mealy (M : TheoryMealyMachine L R I U Q₁)
    (M' : TheoryMooreMachine L T R I U Q₂) (k : ℕ) :
    M.runCfg M'.r0 (playInputs M M') k = ((playCfg M M' k).1, (playCfg M M' k).2.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [TheoryMealyMachine.runCfg_succ, ih]
    rfl

private theorem play_runCfg_moore (M : TheoryMealyMachine L R I U Q₁)
    (M' : TheoryMooreMachine L T R I U Q₂) (k : ℕ) :
    M'.runCfg (playUpdates M M') k = ((playCfg M M' k).2.1, (playCfg M M' k).2.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [TheoryMooreMachine.runCfg_succ, ih]
    rfl

/-- The trace generated by `M` on `playInputs M M'` coincides with the trace generated by `M'` on
`playUpdates M M'`. -/
theorem play_trace_eq (M : TheoryMealyMachine L R I U Q₁)
    (M' : TheoryMooreMachine L T R I U Q₂) :
    M.trace M'.r0 (playInputs M M') = M'.trace (playUpdates M M') := by
  ext k r
  · simp [TheoryMealyMachine.trace, TheoryMooreMachine.trace, play_runCfg_mealy, play_runCfg_moore]
  · simp [TheoryMealyMachine.trace, TheoryMooreMachine.trace, playInputs, play_runCfg_moore]
  · simp [TheoryMealyMachine.trace, TheoryMooreMachine.trace, playUpdates, play_runCfg_mealy]

/-- Mutual exclusion of Theory Mealy and Theory Moore strategies (`main.tex:663`): if there exists a
Theory Moore machine `M'` realizing `¬φ`, then no Theory Mealy machine `M` can realize `φ`. -/
theorem not_realizes_of_theoryMoore_not {φ : TSLFormula L R I}
    (M' : TheoryMooreMachine L T R I U Q₂) (hM' : M'.Realizes φ.not)
    (M : TheoryMealyMachine L R I U Q₁) :
    ¬ M.Realizes (T := T) φ := by
  intro hM
  have h1 : φ.Satisfies (M.trace M'.r0 (playInputs M M')) := hM M'.r0 (playInputs M M')
  have h2 : ¬ φ.Satisfies (M'.trace (playUpdates M M')) := hM' (playUpdates M M')
  rw [play_trace_eq M M'] at h1
  exact h2 h1

end Play

end Papers.arxiv_2108_00090
