module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Stefano, "Symbolic ω-Automata with
   Obligations", arXiv:2512.02873v1, https://arxiv.org/abs/2512.02873v1. Original paper copyright
   (c) 2025 Luca Di Stefano, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.Acceptors.OmegaAcceptor
public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.ModelTheory.Semantics

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Cofinite

/-!
# Core Definitions for Symbolic ω-Automata with Obligations

This module formalizes the foundational objects from Section 2 of
Luca Di Stefano, *Symbolic ω-Automata with Obligations* (`arXiv:2512.02873v1`).

## Main definitions

- `Theory`: multi-sorted (and, via `Theory.ofFirstOrder`, first-order) theories with terms,
  predicates, total valuations, conjunction, equality, and truth.
- `Obligation`: finite partial mappings from variables to terms, with evaluation semantics
  `Obligation.Satisfies`, binary product `Obligation.prod` / `Obligation.overlapGuard`, and
  list product `Obligation.prodList` / `Obligation.overlapGuardList`.
- `EmersonLei`: Emerson-Lei acceptance conditions over `Fin n` accepting sets, with run-trace
  satisfaction `EmersonLei.Satisfies` and index-relabelling `EmersonLei.map`.
- `ObligationAutomaton`: existential-branching symbolic ω-automata with obligations over state
  type `Q`, edge type `E`, and `n` transition-based acceptance sets, with
  `Cslib.Automata.ωAcceptor` integration, obligation stripping `stripObligations`, product
  `prod`, sum `sum`, and gated Emerson-Lei sum `sumEL`.
-/

public section

namespace Papers.arxiv_2512_02873

open Cslib Cslib.Automata Filter

universe uS uD uV uT uP uQ uE uQ₁ uE₁ uQ₂ uE₂

/-! ### Theories and Valuations -/

/-- A theory `T` specifies sorts, their value domains, variables, terms, predicates, and a
fixed interpretation supporting truth (`topPred`), conjunction (`andPred`), and term equality
(`eqTerm`). Multi-sorted theories such as `HOApp` and single-sorted first-order theories
(`Theory.ofFirstOrder`) are both instances. -/
structure Theory where
  /-- Type of sorts in the theory (a singleton for single-sorted theories). -/
  SortTy : Type uS
  /-- Semantic domain of constants for each sort. -/
  Dom : SortTy → Type uD
  /-- Set of variables `V`. -/
  Var : Type uV
  /-- Sort assigned to each variable. -/
  varSort : Var → SortTy
  /-- Terms of each sort with free variables in `Var`. -/
  Term : SortTy → Type uT
  /-- Predicates over terms. -/
  Pred : Type uP
  /-- Evaluation `⟦t⟧ v` of a term `t` under a total valuation `v`. -/
  evalTerm : ∀ {s : SortTy}, Term s → ((x : Var) → Dom (varSort x)) → Dom s
  /-- Satisfaction `v ⊨ p` of a predicate `p` under a total valuation `v`. -/
  evalPred : Pred → ((x : Var) → Dom (varSort x)) → Prop
  /-- The constant true predicate. -/
  topPred : Pred
  /-- Conjunction of two predicates. -/
  andPred : Pred → Pred → Pred
  /-- Equality predicate `t₁ = t₂` between terms of the same sort. -/
  eqTerm : ∀ {s : SortTy}, Term s → Term s → Pred
  /-- `topPred` holds under every valuation. -/
  evalPred_top : ∀ v, evalPred topPred v
  /-- Conjunction semantics. -/
  evalPred_and : ∀ p q v, evalPred (andPred p q) v ↔ evalPred p v ∧ evalPred q v
  /-- Term equality semantics. -/
  evalPred_eqTerm : ∀ {s : SortTy} (t₁ t₂ : Term s) v,
    evalPred (eqTerm t₁ t₂) v ↔ evalTerm t₁ v = evalTerm t₂ v

namespace Theory

/-- A total valuation maps every variable `x` to a value in its sort's domain. -/
abbrev Valuation (T : Theory.{uS, uD, uV, uT, uP}) : Type (max uV uD) :=
  (x : T.Var) → T.Dom (T.varSort x)

/-- An infinite word of valuations `v₀ v₁ … ∈ 𝒱^ω`. -/
abbrev Word (T : Theory.{uS, uD, uV, uT, uP}) : Type (max uV uD) :=
  ωSequence T.Valuation

/-- Finite conjunction of a list of predicates. -/
def conjList (T : Theory.{uS, uD, uV, uT, uP}) : List T.Pred → T.Pred
  | [] => T.topPred
  | p :: ps => T.andPred p (conjList T ps)

@[simp]
theorem conjList_nil (T : Theory.{uS, uD, uV, uT, uP}) :
    T.conjList [] = T.topPred := by rfl

@[simp]
theorem conjList_cons (T : Theory.{uS, uD, uV, uT, uP}) (p : T.Pred) (ps : List T.Pred) :
    T.conjList (p :: ps) = T.andPred p (T.conjList ps) := by rfl

/-- A list conjunction holds under `v` iff every predicate in the list holds under `v`. -/
theorem evalPred_conjList (T : Theory.{uS, uD, uV, uT, uP}) (ps : List T.Pred) (v : T.Valuation) :
    T.evalPred (T.conjList ps) v ↔ ∀ p ∈ ps, T.evalPred p v := by
  induction ps with
  | nil =>
    simp [T.evalPred_top]
  | cons p ps ih =>
    simp [T.evalPred_and, ih]

/-- Any Mathlib first-order language `L` with an `L`-structure on `M` and variable type `V`
induces a single-sorted `Theory`. -/
abbrev ofFirstOrder (L : FirstOrder.Language) (M : Type*) [L.Structure M]
    (V : Type*) : Theory where
  SortTy := PUnit
  Dom _ := M
  Var := V
  varSort _ := PUnit.unit
  Term _ := L.Term V
  Pred := L.Formula V
  evalTerm t v := t.realize v
  evalPred φ v := φ.Realize v
  topPred := ⊤
  andPred := (· ⊓ ·)
  eqTerm t₁ t₂ := FirstOrder.Language.Term.equal t₁ t₂
  evalPred_top _ := FirstOrder.Language.Formula.realize_top.mpr trivial
  evalPred_and _ _ _ := FirstOrder.Language.Formula.realize_inf
  evalPred_eqTerm _ _ _ := FirstOrder.Language.Formula.realize_equal

end Theory

/-! ### Obligations and Product of Obligations -/

/-- An obligation modulo `T` is a finite partial mapping from variables `x : T.Var` to terms of
sort `T.varSort x`. -/
@[ext]
structure Obligation (T : Theory.{uS, uD, uV, uT, uP}) where
  /-- Partial assignment mapping each variable to an optional term of its sort. -/
  toFun : (x : T.Var) → Option (T.Term (T.varSort x))
  /-- Only finitely many variables are constrained by an obligation. -/
  finite_dom : { x : T.Var | (toFun x).isSome }.Finite

namespace Obligation

variable {T : Theory.{uS, uD, uV, uT, uP}}

/-- The empty obligation `ε`, placing no constraints on the next valuation. -/
def empty : Obligation T where
  toFun _ := none
  finite_dom := by simp

@[simp]
theorem empty_toFun (x : T.Var) : (empty : Obligation T).toFun x = none := by rfl

/-- A singleton obligation `{x ↦ t}` (noncomputable to avoid `[DecidableEq T.Var]` binders). -/
noncomputable def singleton (x : T.Var) (t : T.Term (T.varSort x)) : Obligation T := by
  classical
  exact {
    toFun := fun y ↦ if h : y = x then some (h ▸ t) else none
    finite_dom := by
      refine (Set.finite_singleton x).subset ?_
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      by_contra hne
      have hyx : y ≠ x := hne
      simp [hyx] at hy
  }

@[simp]
theorem singleton_toFun_self (x : T.Var) (t : T.Term (T.varSort x)) :
    (singleton x t).toFun x = some t := by
  classical
  simp [singleton]

theorem singleton_toFun_ne {x y : T.Var} (h : y ≠ x)
    (t : T.Term (T.varSort x)) :
    (singleton x t).toFun y = none := by
  classical
  simp [singleton, h]

/-- Satisfaction `v' ⊨ ⟦o⟧ v`: for every binding `x ↦ t` in `o`, the next valuation `v'`
assigns `v' x = ⟦t⟧ v`. -/
def Satisfies (o : Obligation T) (v v' : T.Valuation) : Prop :=
  ∀ x t, o.toFun x = some t → v' x = T.evalTerm t v

/-- Characterization of `Satisfies`. -/
theorem satisfies_iff (o : Obligation T) (v v' : T.Valuation) :
    o.Satisfies v v' ↔ ∀ x t, o.toFun x = some t → v' x = T.evalTerm t v := Iff.rfl

@[simp]
theorem satisfies_empty (v v' : T.Valuation) :
    (empty : Obligation T).Satisfies v v' := by
  intro x t ht
  simp at ht

theorem satisfies_singleton (x : T.Var) (t : T.Term (T.varSort x))
    (v v' : T.Valuation) :
    (singleton x t).Satisfies v v' ↔ v' x = T.evalTerm t v := by
  constructor
  · intro h
    exact h x t (singleton_toFun_self x t)
  · intro h y u hu
    by_cases hy : y = x
    · subst hy
      rw [singleton_toFun_self] at hu
      cases hu
      exact h
    · rw [singleton_toFun_ne hy] at hu
      cases hu

/-- Product obligation `o₁ × o₂` (`main.tex:339`): preserves bindings from `o₁` and takes
bindings from `o₂` outside `dom(o₁)`. -/
def prod (o₁ o₂ : Obligation T) : Obligation T where
  toFun x := (o₁.toFun x).or (o₂.toFun x)
  finite_dom := by
    refine (o₁.finite_dom.union o₂.finite_dom).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    cases h1 : o₁.toFun x with
    | some t =>
      left
      simp
    | none =>
      right
      simpa [h1] using hx

theorem prod_toFun (o₁ o₂ : Obligation T) (x : T.Var) :
    (o₁.prod o₂).toFun x = (o₁.toFun x).or (o₂.toFun x) := by rfl

@[simp]
theorem empty_prod (o : Obligation T) : (empty : Obligation T).prod o = o := by
  ext x
  simp [prod_toFun]

@[simp]
theorem prod_empty (o : Obligation T) : o.prod (empty : Obligation T) = o := by
  ext x
  cases h : o.toFun x <;> simp [prod_toFun, h]

/-- Auxiliary guard `γ'` for the product `o₁ × o₂` (`main.tex:338`), conjoining `t₁ = t₂`
for every variable `x ∈ dom(o₁) ∩ dom(o₂)`. -/
noncomputable def overlapGuard (o₁ o₂ : Obligation T) : T.Pred :=
  let hfin : { x : T.Var | (o₁.toFun x).isSome ∧ (o₂.toFun x).isSome }.Finite :=
    o₁.finite_dom.subset (fun _ hx ↦ hx.1)
  let eqs : List T.Pred := hfin.toFinset.toList.map fun x ↦
    match o₁.toFun x, o₂.toFun x with
    | some t₁, some t₂ => T.eqTerm t₁ t₂
    | _, _ => T.topPred
  T.conjList eqs

/-- `overlapGuard o₁ o₂` holds under `v` iff `o₁` and `o₂` agree under `v` on every shared
variable in `dom(o₁) ∩ dom(o₂)`. -/
theorem evalPred_overlapGuard (o₁ o₂ : Obligation T) (v : T.Valuation) :
    T.evalPred (o₁.overlapGuard o₂) v ↔
      ∀ x t₁ t₂, o₁.toFun x = some t₁ → o₂.toFun x = some t₂ →
        T.evalTerm t₁ v = T.evalTerm t₂ v := by
  unfold overlapGuard
  rw [Theory.evalPred_conjList]
  constructor
  · intro h x t₁ t₂ h1 h2
    have hfin : { y : T.Var | (o₁.toFun y).isSome ∧ (o₂.toFun y).isSome }.Finite :=
      o₁.finite_dom.subset (fun _ hy ↦ hy.1)
    have hx : x ∈ hfin.toFinset.toList := by
      simp [h1, h2]
    have hmem := h (match o₁.toFun x, o₂.toFun x with
      | some a, some b => T.eqTerm a b
      | _, _ => T.topPred) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [h1, h2] at hmem
    exact (T.evalPred_eqTerm t₁ t₂ v).mp hmem
  · intro h p hp
    rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
    cases h1 : o₁.toFun x with
    | none => exact T.evalPred_top v
    | some t₁ =>
      cases h2 : o₂.toFun x with
      | none => exact T.evalPred_top v
      | some t₂ => exact (T.evalPred_eqTerm t₁ t₂ v).mpr (h x t₁ t₂ h1 h2)

/-- Semantic characterization of the obligation product `o₁ × o₂`: enforcing the overlap guard
on `v` and `o₁.prod o₂` on `(v, v')` is equivalent to satisfying both `o₁` and `o₂`. -/
theorem prod_semantics (o₁ o₂ : Obligation T) (v v' : T.Valuation) :
    (T.evalPred (o₁.overlapGuard o₂) v ∧ (o₁.prod o₂).Satisfies v v') ↔
      (o₁.Satisfies v v' ∧ o₂.Satisfies v v') := by
  rw [evalPred_overlapGuard]
  constructor
  · rintro ⟨hguard, hprod⟩
    refine ⟨?_, ?_⟩
    · intro x t₁ h1
      exact hprod x t₁ (by simp [prod_toFun, h1])
    · intro x t₂ h2
      cases h1 : o₁.toFun x with
      | none =>
        exact hprod x t₂ (by simp [prod_toFun, h1, h2])
      | some t₁ =>
        rw [hprod x t₁ (by simp [prod_toFun, h1])]
        exact hguard x t₁ t₂ h1 h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro x t₁ t₂ ho1 ho2
      rw [← h1 x t₁ ho1, h2 x t₂ ho2]
    · intro x t ht
      rw [prod_toFun] at ht
      cases ho1 : o₁.toFun x with
      | some t₁ =>
        rw [ho1] at ht
        cases ht
        exact h1 x t ho1
      | none =>
        rw [ho1] at ht
        exact h2 x t ht

/-- Semantic commutativity of obligation product (`main.tex:346-349`): although `o₁ × o₂` and
`o₂ × o₁` need not be syntactically equal, their combined guard-and-obligation semantics
coincide. -/
theorem prod_semantically_comm (o₁ o₂ : Obligation T) (v v' : T.Valuation) :
    (T.evalPred (o₁.overlapGuard o₂) v ∧ (o₁.prod o₂).Satisfies v v') ↔
      (T.evalPred (o₂.overlapGuard o₁) v ∧ (o₂.prod o₁).Satisfies v v') := by
  rw [prod_semantics, prod_semantics, and_comm]

/-- Iterated product `o₁ × … × oₙ` of a list of obligations. -/
def prodList : List (Obligation T) → Obligation T
  | [] => empty
  | o :: os => o.prod (prodList os)

/-- Combined overlap guard for an iterated list product of obligations. -/
noncomputable def overlapGuardList : List (Obligation T) → T.Pred
  | [] => T.topPred
  | o :: os => T.andPred (o.overlapGuard (prodList os)) (overlapGuardList os)

@[simp]
theorem prodList_nil : (prodList ([] : List (Obligation T))) = empty := by rfl

@[simp]
theorem prodList_cons (o : Obligation T) (os : List (Obligation T)) :
    prodList (o :: os) = o.prod (prodList os) := by rfl

@[simp]
theorem overlapGuardList_nil : (overlapGuardList ([] : List (Obligation T))) = T.topPred := by rfl

@[simp]
theorem overlapGuardList_cons (o : Obligation T) (os : List (Obligation T)) :
    overlapGuardList (o :: os) =
      T.andPred (o.overlapGuard (prodList os)) (overlapGuardList os) := by rfl

/-- Exact semantics of the iterated list product of obligations. -/
theorem prodList_semantics (os : List (Obligation T)) (v v' : T.Valuation) :
    (T.evalPred (overlapGuardList os) v ∧ (prodList os).Satisfies v v') ↔
      ∀ o ∈ os, o.Satisfies v v' := by
  induction os with
  | nil =>
    simp [T.evalPred_top]
  | cons o os ih =>
    rw [overlapGuardList_cons, prodList_cons, T.evalPred_and]
    calc
      (T.evalPred (o.overlapGuard (prodList os)) v ∧ T.evalPred (overlapGuardList os) v) ∧
          (o.prod (prodList os)).Satisfies v v'
        ↔ (T.evalPred (o.overlapGuard (prodList os)) v ∧ (o.prod (prodList os)).Satisfies v v') ∧
            T.evalPred (overlapGuardList os) v := by tauto
      _ ↔ (o.Satisfies v v' ∧ (prodList os).Satisfies v v') ∧
            T.evalPred (overlapGuardList os) v := by rw [prod_semantics]
      _ ↔ o.Satisfies v v' ∧
            (T.evalPred (overlapGuardList os) v ∧ (prodList os).Satisfies v v') := by tauto
      _ ↔ o.Satisfies v v' ∧ ∀ o' ∈ os, o'.Satisfies v v' := by rw [ih]
      _ ↔ ∀ o' ∈ o :: os, o'.Satisfies v v' := by simp

end Obligation

/-! ### Emerson-Lei Acceptance Conditions -/

/-- An Emerson-Lei acceptance condition over `n` acceptance sets (`main.tex:272-283`). -/
inductive EmersonLei (n : ℕ) : Type
  /-- Constant true acceptance condition. -/
  | true : EmersonLei n
  /-- Constant false acceptance condition. -/
  | false : EmersonLei n
  /-- `Fin(k)`: acceptance set `k` is visited only finitely often. -/
  | fin : Fin n → EmersonLei n
  /-- `Inf(k)`: acceptance set `k` is visited infinitely often. -/
  | inf : Fin n → EmersonLei n
  /-- Conjunction of acceptance conditions. -/
  | and : EmersonLei n → EmersonLei n → EmersonLei n
  /-- Disjunction of acceptance conditions. -/
  | or : EmersonLei n → EmersonLei n → EmersonLei n
  deriving DecidableEq

namespace EmersonLei

/-- Satisfaction of an Emerson-Lei condition by a trace of visited acceptance-set indices
`trace : ℕ → Set (Fin n)` (`main.tex:304-307`, `480-483`). -/
def Satisfies {n : ℕ} : EmersonLei n → (ℕ → Set (Fin n)) → Prop
  | .true, _ => True
  | .false, _ => False
  | .fin k, trace => { i : ℕ | k ∈ trace i }.Finite
  | .inf k, trace => { i : ℕ | k ∈ trace i }.Infinite
  | .and ζ₁ ζ₂, trace => ζ₁.Satisfies trace ∧ ζ₂.Satisfies trace
  | .or ζ₁ ζ₂, trace => ζ₁.Satisfies trace ∨ ζ₂.Satisfies trace

@[simp]
theorem satisfies_true {n : ℕ} (trace : ℕ → Set (Fin n)) :
    (EmersonLei.true : EmersonLei n).Satisfies trace := by trivial

@[simp]
theorem satisfies_false {n : ℕ} (trace : ℕ → Set (Fin n)) :
    ¬ (EmersonLei.false : EmersonLei n).Satisfies trace := by
  intro h
  exact h

theorem satisfies_fin_iff {n : ℕ} (k : Fin n) (trace : ℕ → Set (Fin n)) :
    (EmersonLei.fin k).Satisfies trace ↔ { i : ℕ | k ∈ trace i }.Finite := by rfl

theorem satisfies_inf_iff {n : ℕ} (k : Fin n) (trace : ℕ → Set (Fin n)) :
    (EmersonLei.inf k).Satisfies trace ↔ { i : ℕ | k ∈ trace i }.Infinite := by rfl

theorem satisfies_and_iff {n : ℕ} (ζ₁ ζ₂ : EmersonLei n) (trace : ℕ → Set (Fin n)) :
    (ζ₁.and ζ₂).Satisfies trace ↔ ζ₁.Satisfies trace ∧ ζ₂.Satisfies trace := by rfl

theorem satisfies_or_iff {n : ℕ} (ζ₁ ζ₂ : EmersonLei n) (trace : ℕ → Set (Fin n)) :
    (ζ₁.or ζ₂).Satisfies trace ↔ ζ₁.Satisfies trace ∨ ζ₂.Satisfies trace := by rfl

/-- `Inf(k)` holds iff `k` occurs frequently as `i → ∞`. -/
theorem satisfies_inf_iff_frequently {n : ℕ} (k : Fin n) (trace : ℕ → Set (Fin n)) :
    (EmersonLei.inf k).Satisfies trace ↔ ∃ᶠ i in atTop, k ∈ trace i := by
  rw [satisfies_inf_iff, Nat.frequently_atTop_iff_infinite]

/-- `Fin(k)` holds iff `k` eventually stops occurring as `i → ∞`. -/
theorem satisfies_fin_iff_eventually {n : ℕ} (k : Fin n) (trace : ℕ → Set (Fin n)) :
    (EmersonLei.fin k).Satisfies trace ↔ ∀ᶠ i in atTop, k ∉ trace i := by
  rw [satisfies_fin_iff, ← not_iff_not, ← Set.Infinite, ← Nat.frequently_atTop_iff_infinite,
    Filter.not_eventually]
  simp

/-- Any Emerson-Lei condition is invariant under finite prefix modifications of the trace. -/
theorem satisfies_congr_eventually {n : ℕ} (ζ : EmersonLei n)
    {t₁ t₂ : ℕ → Set (Fin n)} (h : ∃ N, ∀ i ≥ N, t₁ i = t₂ i) :
    ζ.Satisfies t₁ ↔ ζ.Satisfies t₂ := by
  rcases h with ⟨N, hN⟩
  induction ζ with
  | true => rfl
  | false => rfl
  | fin k =>
    rw [satisfies_fin_iff_eventually, satisfies_fin_iff_eventually]
    exact Filter.eventually_congr (Filter.eventually_atTop.mpr ⟨N, fun i hi ↦ by rw [hN i hi]⟩)
  | inf k =>
    rw [satisfies_inf_iff_frequently, satisfies_inf_iff_frequently]
    exact Filter.frequently_congr (Filter.eventually_atTop.mpr ⟨N, fun i hi ↦ by rw [hN i hi]⟩)
  | and ζ₁ ζ₂ ih₁ ih₂ =>
    exact and_congr ih₁ ih₂
  | or ζ₁ ζ₂ ih₁ ih₂ =>
    exact or_congr ih₁ ih₂

/-- Relabel acceptance-set indices along `f : Fin n → Fin m`. -/
def map {n m : ℕ} (f : Fin n → Fin m) : EmersonLei n → EmersonLei m
  | .true => .true
  | .false => .false
  | .fin k => .fin (f k)
  | .inf k => .inf (f k)
  | .and ζ₁ ζ₂ => .and (ζ₁.map f) (ζ₂.map f)
  | .or ζ₁ ζ₂ => .or (ζ₁.map f) (ζ₂.map f)

/-- Satisfaction of a relabelled Emerson-Lei condition pulls back along `f`. -/
theorem satisfies_map {n m : ℕ} (f : Fin n → Fin m) (ζ : EmersonLei n)
    (trace : ℕ → Set (Fin m)) :
    (ζ.map f).Satisfies trace ↔ ζ.Satisfies (fun i ↦ f ⁻¹' trace i) := by
  induction ζ with
  | true => rfl
  | false => rfl
  | fin k => rfl
  | inf k => rfl
  | and ζ₁ ζ₂ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or ζ₁ ζ₂ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- Lift an Emerson-Lei condition over `n` sets into the left summand of `n + m` sets. -/
def mapLeft {n : ℕ} (m : ℕ) (ζ : EmersonLei n) : EmersonLei (n + m) :=
  ζ.map (Fin.castAdd m)

/-- Lift an Emerson-Lei condition over `m` sets into the right summand of `n + m` sets. -/
def mapRight {m : ℕ} (n : ℕ) (ζ : EmersonLei m) : EmersonLei (n + m) :=
  ζ.map (Fin.natAdd n)

theorem satisfies_mapLeft {n m : ℕ} (ζ : EmersonLei n) (trace : ℕ → Set (Fin (n + m))) :
    (ζ.mapLeft m).Satisfies trace ↔ ζ.Satisfies (fun i ↦ (Fin.castAdd m) ⁻¹' trace i) :=
  satisfies_map (Fin.castAdd m) ζ trace

theorem satisfies_mapRight {n m : ℕ} (ζ : EmersonLei m) (trace : ℕ → Set (Fin (n + m))) :
    (ζ.mapRight n).Satisfies trace ↔ ζ.Satisfies (fun i ↦ (Fin.natAdd n) ⁻¹' trace i) :=
  satisfies_map (Fin.natAdd n) ζ trace

/-- Positive-`Inf` acceptance conditions (built from `false`, `Inf`, `and`, `or`), which never
accept the empty trace `fun _ ↦ ∅`. Includes Büchi and generalized Büchi conditions. -/
inductive IsPositiveInf {n : ℕ} : EmersonLei n → Prop
  | false : IsPositiveInf .false
  | inf (k : Fin n) : IsPositiveInf (.inf k)
  | and {ζ₁ ζ₂ : EmersonLei n} : IsPositiveInf ζ₁ → IsPositiveInf ζ₂ → IsPositiveInf (.and ζ₁ ζ₂)
  | or {ζ₁ ζ₂ : EmersonLei n} : IsPositiveInf ζ₁ → IsPositiveInf ζ₂ → IsPositiveInf (.or ζ₁ ζ₂)

/-- No positive-`Inf` condition accepts the empty trace. -/
theorem not_satisfies_empty_of_isPositiveInf {n : ℕ} {ζ : EmersonLei n}
    (h : ζ.IsPositiveInf) : ¬ ζ.Satisfies (fun _ ↦ ∅) := by
  induction h with
  | false => exact satisfies_false _
  | inf k =>
    rw [satisfies_inf_iff]
    simp
  | and _ _ ih₁ _ =>
    intro hsat
    exact ih₁ hsat.1
  | or _ _ ih₁ ih₂ =>
    intro hsat
    rcases hsat with h1 | h2
    · exact ih₁ h1
    · exact ih₂ h2

/-- Standard single-set Büchi condition `Inf(0)` over 1 acceptance set. -/
def buchi : EmersonLei 1 := .inf 0

/-- Standard single-set co-Büchi condition `Fin(0)` over 1 acceptance set. -/
def coBuchi : EmersonLei 1 := .fin 0

theorem satisfies_buchi_iff (trace : ℕ → Set (Fin 1)) :
    buchi.Satisfies trace ↔ { i : ℕ | (0 : Fin 1) ∈ trace i }.Infinite := by rfl

theorem satisfies_coBuchi_iff (trace : ℕ → Set (Fin 1)) :
    coBuchi.Satisfies trace ↔ { i : ℕ | (0 : Fin 1) ∈ trace i }.Finite := by rfl

/-- Disjunctive Büchi condition `⋁_{k < n} Inf(k)` over `n` acceptance sets. -/
def disjBuchi : (n : ℕ) → EmersonLei n
  | 0 => .false
  | n + 1 => .or (.inf ⟨0, Nat.zero_lt_succ n⟩) ((disjBuchi n).map Fin.succ)

theorem isPositiveInf_buchi : (buchi : EmersonLei 1).IsPositiveInf :=
  .inf 0

theorem isPositiveInf_map {n m : ℕ} {f : Fin n → Fin m} {ζ : EmersonLei n}
    (h : ζ.IsPositiveInf) : (ζ.map f).IsPositiveInf := by
  induction h with
  | false => exact .false
  | inf k => exact .inf (f k)
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂

theorem isPositiveInf_disjBuchi (n : ℕ) : (disjBuchi n).IsPositiveInf := by
  induction n with
  | zero => exact .false
  | succ n ih => exact .or (.inf _) (isPositiveInf_map ih)

end EmersonLei

/-! ### Existential-Branching Obligation Automata -/

/-- An existential-branching obligation automaton modulo a theory `T` (`main.tex:247-292`),
parameterized by state type `Q`, edge type `E`, and number `n` of transition-based acceptance
sets (mirroring `Cslib.Automata.NA`). -/
structure ObligationAutomaton (T : Theory.{uS, uD, uV, uT, uP})
    (Q : Type uQ) (E : Type uE) (n : ℕ) where
  /-- Source state of each edge. -/
  src : E → Q
  /-- Target state of each edge. -/
  tgt : E → Q
  /-- Guard predicate `γ ∈ Pr(V)` on each edge. -/
  guard : E → T.Pred
  /-- Obligation `o` on each edge. -/
  obl : E → Obligation T
  /-- Set of initial states `I ⊆ Q`. -/
  initial : Set Q
  /-- Acceptance sets `F_k ⊆ R` for `k : Fin n`. -/
  accSet : Fin n → Set E
  /-- Emerson-Lei acceptance condition `Acc` over `F`. -/
  acc : EmersonLei n

namespace ObligationAutomaton

variable {T : Theory.{uS, uD, uV, uT, uP}} {Q : Type uQ} {E : Type uE} {n : ℕ}
variable {Q₁ : Type uQ₁} {E₁ : Type uE₁} {n₁ : ℕ}
variable {Q₂ : Type uQ₂} {E₂ : Type uE₂} {n₂ : ℕ}

/-- Standing non-emptiness condition on acceptance sets (`main.tex:256`). -/
def HasNonemptyAccSets (A : ObligationAutomaton T Q E n) : Prop :=
  ∀ k : Fin n, (A.accSet k).Nonempty

theorem hasNonemptyAccSets_iff (A : ObligationAutomaton T Q E n) :
    A.HasNonemptyAccSets ↔ ∀ k : Fin n, (A.accSet k).Nonempty := by rfl

/-- A symbolic ω-automaton is an obligation automaton whose edges all carry the empty
obligation `ε`. -/
def IsSymbolic (A : ObligationAutomaton T Q E n) : Prop :=
  ∀ e : E, A.obl e = Obligation.empty

theorem isSymbolic_iff (A : ObligationAutomaton T Q E n) :
    A.IsSymbolic ↔ ∀ e : E, A.obl e = Obligation.empty := by rfl

/-- Acceptance-index trace induced by an infinite sequence of edges `ρ : ℕ → E`. -/
def accTrace (A : ObligationAutomaton T Q E n) (ρ : ℕ → E) : ℕ → Set (Fin n) :=
  fun i ↦ { k : Fin n | ρ i ∈ A.accSet k }

theorem mem_accTrace_iff (A : ObligationAutomaton T Q E n) (ρ : ℕ → E) (i : ℕ) (k : Fin n) :
    k ∈ A.accTrace ρ i ↔ ρ i ∈ A.accSet k := by rfl

/-- A run of `A` over an infinite word `w` (`main.tex:296-303`). -/
structure Run (A : ObligationAutomaton T Q E n) (w : T.Word) (ρ : ℕ → E) : Prop where
  /-- The first edge leaves an initial state. -/
  init : A.src (ρ 0) ∈ A.initial
  /-- Successive edges connect target to source. -/
  consecutive : ∀ i : ℕ, A.tgt (ρ i) = A.src (ρ (i + 1))
  /-- Every symbol satisfies the guard of the edge taken at that step. -/
  guard_sat : ∀ i : ℕ, T.evalPred (A.guard (ρ i)) (w i)
  /-- Every next symbol satisfies the obligation produced at the current step. -/
  obl_sat : ∀ i : ℕ, (A.obl (ρ i)).Satisfies (w i) (w (i + 1))

/-- An accepting run of `A` over `w` is a run whose acceptance trace satisfies `A.acc`. -/
def AcceptingRun (A : ObligationAutomaton T Q E n) (w : T.Word) (ρ : ℕ → E) : Prop :=
  A.Run w ρ ∧ A.acc.Satisfies (A.accTrace ρ)

theorem acceptingRun_iff (A : ObligationAutomaton T Q E n) (w : T.Word) (ρ : ℕ → E) :
    A.AcceptingRun w ρ ↔ A.Run w ρ ∧ A.acc.Satisfies (A.accTrace ρ) := by rfl

/-- Integration with `Cslib.Automata.ωAcceptor`: `A` accepts `w` iff there exists an accepting
run of `A` over `w`. -/
instance instOmegaAcceptor :
    ωAcceptor (ObligationAutomaton T Q E n) T.Valuation where
  Accepts A w := ∃ ρ, A.AcceptingRun w ρ

/-- The ω-language `ℒ(A)` recognized by `A`, reusing `Cslib.Automata.ωAcceptor.language`. -/
abbrev language (A : ObligationAutomaton T Q E n) : ωLanguage T.Valuation :=
  ωAcceptor.language A

/-- Membership characterization for `A.language`. -/
theorem mem_language_iff (A : ObligationAutomaton T Q E n) (w : T.Word) :
    w ∈ A.language ↔ ∃ ρ, A.AcceptingRun w ρ := by rfl

/-- `A` is empty iff its recognized ω-language is `⊥` (`main.tex:309`). -/
def IsEmpty (A : ObligationAutomaton T Q E n) : Prop :=
  A.language = ⊥

/-- Characterization of emptiness of an obligation automaton. -/
theorem isEmpty_iff (A : ObligationAutomaton T Q E n) :
    A.IsEmpty ↔ A.language = ⊥ := by rfl

/-- Stripping all obligations from `A` (`\hat{\mathcal{A}}` in Theorem 1 (obligation stripping),
`main.tex:498-506`). -/
@[expose] def stripObligations (A : ObligationAutomaton T Q E n) :
    ObligationAutomaton T Q E n where
  src := A.src
  tgt := A.tgt
  guard := A.guard
  obl _ := Obligation.empty
  initial := A.initial
  accSet := A.accSet
  acc := A.acc

/-- Product `A₁ ⊗ A₂` of two obligation automata modulo the same theory (`main.tex:351-372`). -/
@[expose, simps] noncomputable def prod
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂) :
    ObligationAutomaton T (Q₁ × Q₂) (E₁ × E₂) (n₁ + n₂) where
  src e := (A₁.src e.1, A₂.src e.2)
  tgt e := (A₁.tgt e.1, A₂.tgt e.2)
  guard e :=
    T.andPred (T.andPred (A₁.guard e.1) (A₂.guard e.2))
      ((A₁.obl e.1).overlapGuard (A₂.obl e.2))
  obl e := (A₁.obl e.1).prod (A₂.obl e.2)
  initial := A₁.initial ×ˢ A₂.initial
  accSet := Fin.addCases
    (fun i ↦ { e : E₁ × E₂ | e.1 ∈ A₁.accSet i })
    (fun j ↦ { e : E₁ × E₂ | e.2 ∈ A₂.accSet j })
  acc := (A₁.acc.mapLeft n₂).and (A₂.acc.mapRight n₁)

/-- Disjoint sum `A₁ ⊕ A₂` of two obligation automata (`main.tex:373-376`), with acceptance
condition `Acc₁ ∨ Acc₂`. Exact for positive-`Inf` (in particular Büchi) conditions. -/
@[expose, simps] def sum
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂) :
    ObligationAutomaton T (Q₁ ⊕ Q₂) (E₁ ⊕ E₂) (n₁ + n₂) where
  src := Sum.map A₁.src A₂.src
  tgt := Sum.map A₁.tgt A₂.tgt
  guard := Sum.elim A₁.guard A₂.guard
  obl := Sum.elim A₁.obl A₂.obl
  initial := Sum.inl '' A₁.initial ∪ Sum.inr '' A₂.initial
  accSet := Fin.addCases
    (fun i ↦ Sum.inl '' A₁.accSet i)
    (fun j ↦ Sum.inr '' A₂.accSet j)
  acc := (A₁.acc.mapLeft n₂).or (A₂.acc.mapRight n₁)

/-- Gated Emerson-Lei sum `A₁ ⊕_EL A₂`, adding two indicator acceptance sets for the two
components so that `ℒ(A₁ ⊕_EL A₂) = ℒ(A₁) ∪ ℒ(A₂)` holds for arbitrary Emerson-Lei conditions
(including `Fin` and `true`). -/
@[expose, simps] def sumEL
    (A₁ : ObligationAutomaton T Q₁ E₁ n₁)
    (A₂ : ObligationAutomaton T Q₂ E₂ n₂) :
    ObligationAutomaton T (Q₁ ⊕ Q₂) (E₁ ⊕ E₂) ((n₁ + n₂) + 2) where
  src := Sum.map A₁.src A₂.src
  tgt := Sum.map A₁.tgt A₂.tgt
  guard := Sum.elim A₁.guard A₂.guard
  obl := Sum.elim A₁.obl A₂.obl
  initial := Sum.inl '' A₁.initial ∪ Sum.inr '' A₂.initial
  accSet := Fin.addCases
    (Fin.addCases
      (fun i ↦ Sum.inl '' A₁.accSet i)
      (fun j ↦ Sum.inr '' A₂.accSet j))
    (fun idx ↦ if idx.1 = 0 then Set.range Sum.inl else Set.range Sum.inr)
  acc :=
    let leftAcc :=
      (EmersonLei.inf (Fin.natAdd (n₁ + n₂) ⟨0, by decide⟩)).and
        ((A₁.acc.mapLeft n₂).mapLeft 2)
    let rightAcc :=
      (EmersonLei.inf (Fin.natAdd (n₁ + n₂) ⟨1, by decide⟩)).and
        ((A₂.acc.mapRight n₁).mapLeft 2)
    leftAcc.or rightAcc

end ObligationAutomaton

end Papers.arxiv_2512_02873
