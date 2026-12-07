module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Bollig, "Causal Past Logic for
   Runtime Verification of Distributed LLM Agent Workflows", arXiv:2605.20923,
   https://arxiv.org/abs/2605.20923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Basic

/-!
# Causal Past Logic Syntax, Subformulas, and Monitored Variables

This module formalizes Section 4 (`def:cpl-syntax`, `main.tex:501-518`, `main.tex:610-641`)
and the subformula/variable closures (`main.tex:659-665`) of Benedikt Bollig,
*Causal Past Logic for Runtime Verification of Distributed LLM Agent Workflows*
(`arXiv:2605.20923`).

## Main definitions

* `Papers.arxiv_2605_20923.VarTerm` — variable terms `x` and `@A.x`.
* `Papers.arxiv_2605_20923.Atom` — atomic conditions `p(t₁, ..., tₙ)`.
* `Papers.arxiv_2605_20923.Formula` — Definition 2 (`main.tex:501-518`), CPL formulas.
* `Papers.arxiv_2605_20923.Formula.pastAt`, `Formula.past`, `Formula.seen` — derived
  causal-past and visibility shorthands unfolded into primitive CPL syntax.
* `Papers.arxiv_2605_20923.sub`, `crossVars`, `localVars` — finite subformula closure
  `sub(Φ)`, cross-lifeline monitored variables `Vars(Φ)`, and unqualified local variables.

## Main results

* Subformula closure lemmas (`subset_sub`, `mem_sub_of_atLifeline`, `mem_sub_of_prev`,
  `mem_sub_of_since_left`, `mem_sub_of_since_right`, Boolean subformula lemmas).
* Variable closure lemmas (`mem_crossVars_of_atom`, `mem_localVars_of_atom`).
-/

public section

namespace Papers.arxiv_2605_20923

universe u w p

/-- **Variable terms (`main.tex:508`)**: either an unqualified local workflow variable `x`
or a cross-lifeline field term `@A.x` referencing the value of `x` at the latest visible
event on lifeline `A`. -/
inductive VarTerm (L : Type u) (Var : Type w) where
  /-- Unqualified local workflow variable `x`. -/
  | localVar (x : Var)
  /-- Cross-lifeline term `@lifeline.x`. -/
  | atField (lifeline : L) (x : Var)
  deriving @[expose] DecidableEq, Repr

/-- **Atomic conditions (`main.tex:509`)**: an application-level predicate symbol `pred`
applied to a finite list of variable terms `args`. -/
@[ext]
structure Atom (L : Type u) (Var : Type w) (Pred : Type p) where
  /-- Application-level predicate symbol `p`. -/
  pred : Pred
  /-- Argument variable terms `t₁, ..., tₙ`. -/
  args : List (VarTerm L Var)
  deriving @[expose] DecidableEq, Repr

/-- **Definition 2 (CPL syntax, `main.tex:501-518`)**:
Causal Past Logic formulas built from atomic conditions, the causal latest-visible
modality `@A(φ)`, local previous `Y φ`, local since `φ₁ S φ₂`, and Boolean connectives. -/
inductive Formula (L : Type u) (Var : Type w) (Pred : Type p) where
  /-- Atomic condition `α`. -/
  | atom (α : Atom L Var Pred)
  /-- Causal latest-visible modality `@lifeline(φ)`. -/
  | atLifeline (lifeline : L) (φ : Formula L Var Pred)
  /-- Local previous modality `Y φ`. -/
  | prev (φ : Formula L Var Pred)
  /-- Local since modality `φ₁ S φ₂`. -/
  | since (φ₁ φ₂ : Formula L Var Pred)
  /-- Conjunction `φ₁ ∧ φ₂`. -/
  | and (φ₁ φ₂ : Formula L Var Pred)
  /-- Disjunction `φ₁ ∨ φ₂`. -/
  | or (φ₁ φ₂ : Formula L Var Pred)
  /-- Negation `¬φ`. -/
  | not (φ : Formula L Var Pred)
  deriving @[expose] DecidableEq, Repr

namespace Formula

variable {L : Type u} {Var : Type w} {Pred : Type p}

/-- Tautology `true` encoded in primitive CPL syntax using a 0-ary predicate symbol `p₀`
(introducing no monitored variables). -/
@[expose] def top (p₀ : Pred) : Formula L Var Pred :=
  .or (.atom ⟨p₀, []⟩) (.not (.atom ⟨p₀, []⟩))

/-- Lifeline-specific causal past shorthand `P_A(φ) := @A(true S φ)` (`main.tex:617-622`),
unfolded into primitive CPL syntax using the tautology `φ ∨ ¬φ`. -/
@[expose] def pastAt (A : L) (φ : Formula L Var Pred) : Formula L Var Pred :=
  .atLifeline A (.since (.or φ (.not φ)) φ)

/-- Expansion of `Formula.pastAt` into primitive CPL constructors. -/
theorem pastAt_eq_atLifeline (A : L) (φ : Formula L Var Pred) :
    pastAt A φ = .atLifeline A (.since (.or φ (.not φ)) φ) :=
  rfl

/-- Global causal past shorthand `P φ := ⋁_{B ∈ lifelines} @B(true S φ)` (`main.tex:610-616`),
unfolded into primitive CPL syntax over an explicit finite enumeration `lifelines` of `L`. -/
@[expose] def past (lifelines : List L) (φ : Formula L Var Pred) : Formula L Var Pred :=
  lifelines.foldr (fun B acc ↦ .or (.pastAt B φ) acc) (.and φ (.not φ))

/-- Lifeline visibility shorthand `Seen_A := @A(true)` (`main.tex:636-641`). -/
@[expose] def seen (p₀ : Pred) (A : L) : Formula L Var Pred :=
  .atLifeline A (.top p₀)

/-- Expansion of `Formula.seen` into primitive CPL constructors. -/
theorem seen_eq_atLifeline (p₀ : Pred) (A : L) :
    (seen (Var := Var) p₀ A : Formula L Var Pred) = .atLifeline A (.top p₀) :=
  rfl

end Formula

section SubformulasAndVars

variable {L : Type u} {Var : Type w} {Pred : Type p}
variable [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]

/-- Finite set of all subformulas of a single CPL formula `φ`. -/
@[expose] def Formula.subformulas : Formula L Var Pred → Finset (Formula L Var Pred)
  | .atom α => {.atom α}
  | .atLifeline A φ => insert (.atLifeline A φ) φ.subformulas
  | .prev φ => insert (.prev φ) φ.subformulas
  | .since φ₁ φ₂ => insert (.since φ₁ φ₂) (φ₁.subformulas ∪ φ₂.subformulas)
  | .and φ₁ φ₂ => insert (.and φ₁ φ₂) (φ₁.subformulas ∪ φ₂.subformulas)
  | .or φ₁ φ₂ => insert (.or φ₁ φ₂) (φ₁.subformulas ∪ φ₂.subformulas)
  | .not φ => insert (.not φ) φ.subformulas

/-- Every formula belongs to its own set of subformulas. -/
theorem Formula.self_mem_subformulas (φ : Formula L Var Pred) : φ ∈ φ.subformulas := by
  cases φ <;> simp [Formula.subformulas]

/-- Generic monotonicity helper along `Formula.subformulas`: any `Finset`-valued function
monotone across every formula constructor preserves inclusion along subformulas. -/
private theorem Formula.subset_of_mem_subformulas_of_mono {α : Type*}
    (f : Formula L Var Pred → Finset α)
    (hAt : ∀ A φ, f φ ⊆ f (.atLifeline A φ))
    (hPrev : ∀ φ, f φ ⊆ f (.prev φ))
    (hSince : ∀ φ₁ φ₂, f φ₁ ⊆ f (.since φ₁ φ₂) ∧ f φ₂ ⊆ f (.since φ₁ φ₂))
    (hAnd : ∀ φ₁ φ₂, f φ₁ ⊆ f (.and φ₁ φ₂) ∧ f φ₂ ⊆ f (.and φ₁ φ₂))
    (hOr : ∀ φ₁ φ₂, f φ₁ ⊆ f (.or φ₁ φ₂) ∧ f φ₂ ⊆ f (.or φ₁ φ₂))
    (hNot : ∀ φ, f φ ⊆ f (.not φ))
    {φ ψ : Formula L Var Pred} (h : ψ ∈ φ.subformulas) : f ψ ⊆ f φ := by
  induction φ with
  | atom α =>
    simp only [Formula.subformulas, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | atLifeline A φ ih =>
    simp only [Formula.subformulas, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.refl _
    · exact (ih hmem).trans (hAt A φ)
  | prev φ ih =>
    simp only [Formula.subformulas, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.refl _
    · exact (ih hmem).trans (hPrev φ)
  | since φ₁ φ₂ ih₁ ih₂ =>
    simp only [Formula.subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h1 | h2
    · exact Finset.Subset.refl _
    · exact (ih₁ h1).trans (hSince φ₁ φ₂).1
    · exact (ih₂ h2).trans (hSince φ₁ φ₂).2
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [Formula.subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h1 | h2
    · exact Finset.Subset.refl _
    · exact (ih₁ h1).trans (hAnd φ₁ φ₂).1
    · exact (ih₂ h2).trans (hAnd φ₁ φ₂).2
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [Formula.subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h1 | h2
    · exact Finset.Subset.refl _
    · exact (ih₁ h1).trans (hOr φ₁ φ₂).1
    · exact (ih₂ h2).trans (hOr φ₁ φ₂).2
  | not φ ih =>
    simp only [Formula.subformulas, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.refl _
    · exact (ih hmem).trans (hNot φ)

/-- Subformula relation is transitive: every subformula of a subformula of `φ` is a
subformula of `φ`. -/
theorem Formula.subformulas_subset_of_mem {φ ψ : Formula L Var Pred}
    (h : ψ ∈ φ.subformulas) : ψ.subformulas ⊆ φ.subformulas :=
  Formula.subset_of_mem_subformulas_of_mono Formula.subformulas
    (fun _ _ ↦ Finset.subset_insert _ _)
    (fun _ ↦ Finset.subset_insert _ _)
    (fun _ _ ↦ ⟨Finset.subset_union_left.trans (Finset.subset_insert _ _),
      Finset.subset_union_right.trans (Finset.subset_insert _ _)⟩)
    (fun _ _ ↦ ⟨Finset.subset_union_left.trans (Finset.subset_insert _ _),
      Finset.subset_union_right.trans (Finset.subset_insert _ _)⟩)
    (fun _ _ ↦ ⟨Finset.subset_union_left.trans (Finset.subset_insert _ _),
      Finset.subset_union_right.trans (Finset.subset_insert _ _)⟩)
    (fun _ ↦ Finset.subset_insert _ _)
    h

/-- The finite subformula closure `sub(Φ)` of a finite set of CPL formulas `Φ`
(`main.tex:659-660`). -/
@[expose] def sub (Φ : Finset (Formula L Var Pred)) : Finset (Formula L Var Pred) :=
  Φ.biUnion Formula.subformulas

/-- Every formula in `Φ` belongs to `sub Φ`. -/
theorem mem_sub_of_mem {Φ : Finset (Formula L Var Pred)} {φ : Formula L Var Pred}
    (h : φ ∈ Φ) : φ ∈ sub Φ :=
  Finset.mem_biUnion.mpr ⟨φ, h, φ.self_mem_subformulas⟩

/-- `sub Φ` is closed under taking subformulas. -/
theorem subformulas_subset_sub {Φ : Finset (Formula L Var Pred)} {ψ : Formula L Var Pred}
    (h : ψ ∈ sub Φ) : ψ.subformulas ⊆ sub Φ := by
  obtain ⟨φ, hφ, hψ⟩ := Finset.mem_biUnion.mp h
  intro θ hθ
  exact Finset.mem_biUnion.mpr ⟨φ, hφ, Formula.subformulas_subset_of_mem hψ hθ⟩

/-- Subformula closure for `@A(θ)`. -/
theorem mem_sub_of_atLifeline {Φ : Finset (Formula L Var Pred)} {A : L}
    {θ : Formula L Var Pred} (h : Formula.atLifeline A θ ∈ sub Φ) : θ ∈ sub Φ :=
  subformulas_subset_sub h (Finset.mem_insert_of_mem θ.self_mem_subformulas)

/-- Subformula closure for `Y θ`. -/
theorem mem_sub_of_prev {Φ : Finset (Formula L Var Pred)} {θ : Formula L Var Pred}
    (h : Formula.prev θ ∈ sub Φ) : θ ∈ sub Φ :=
  subformulas_subset_sub h (Finset.mem_insert_of_mem θ.self_mem_subformulas)

/-- Left subformula closure for `θ₁ S θ₂`. -/
theorem mem_sub_of_since_left {Φ : Finset (Formula L Var Pred)}
    {θ₁ θ₂ : Formula L Var Pred} (h : Formula.since θ₁ θ₂ ∈ sub Φ) : θ₁ ∈ sub Φ :=
  subformulas_subset_sub h
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ θ₁.self_mem_subformulas))

/-- Right subformula closure for `θ₁ S θ₂`. -/
theorem mem_sub_of_since_right {Φ : Finset (Formula L Var Pred)}
    {θ₁ θ₂ : Formula L Var Pred} (h : Formula.since θ₁ θ₂ ∈ sub Φ) : θ₂ ∈ sub Φ :=
  subformulas_subset_sub h
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ θ₂.self_mem_subformulas))

/-- Left subformula closure for `θ₁ ∧ θ₂`. -/
theorem mem_sub_of_and_left {Φ : Finset (Formula L Var Pred)}
    {θ₁ θ₂ : Formula L Var Pred} (h : Formula.and θ₁ θ₂ ∈ sub Φ) : θ₁ ∈ sub Φ :=
  subformulas_subset_sub h
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ θ₁.self_mem_subformulas))

/-- Right subformula closure for `θ₁ ∧ θ₂`. -/
theorem mem_sub_of_and_right {Φ : Finset (Formula L Var Pred)}
    {θ₁ θ₂ : Formula L Var Pred} (h : Formula.and θ₁ θ₂ ∈ sub Φ) : θ₂ ∈ sub Φ :=
  subformulas_subset_sub h
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ θ₂.self_mem_subformulas))

/-- Left subformula closure for `θ₁ ∨ θ₂`. -/
theorem mem_sub_of_or_left {Φ : Finset (Formula L Var Pred)}
    {θ₁ θ₂ : Formula L Var Pred} (h : Formula.or θ₁ θ₂ ∈ sub Φ) : θ₁ ∈ sub Φ :=
  subformulas_subset_sub h
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ θ₁.self_mem_subformulas))

/-- Right subformula closure for `θ₁ ∨ θ₂`. -/
theorem mem_sub_of_or_right {Φ : Finset (Formula L Var Pred)}
    {θ₁ θ₂ : Formula L Var Pred} (h : Formula.or θ₁ θ₂ ∈ sub Φ) : θ₂ ∈ sub Φ :=
  subformulas_subset_sub h
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ θ₂.self_mem_subformulas))

/-- Subformula closure for `¬θ`. -/
theorem mem_sub_of_not {Φ : Finset (Formula L Var Pred)} {θ : Formula L Var Pred}
    (h : Formula.not θ ∈ sub Φ) : θ ∈ sub Φ :=
  subformulas_subset_sub h (Finset.mem_insert_of_mem θ.self_mem_subformulas)

/-! ### Monitored variables (`Vars(Φ)` and unqualified local variables) -/

end SubformulasAndVars

section MonitoredVars

variable {L : Type u} {Var : Type w} {Pred : Type p}
variable [DecidableEq Var]

/-- Cross-lifeline variable appearing in a variable term (`∅` for local variables,
`{x}` for `@B.x`). -/
@[expose] def VarTerm.crossVars : VarTerm L Var → Finset Var
  | .localVar _ => ∅
  | .atField _ x => {x}

/-- Unqualified local variable appearing in a variable term (`{x}` for `x`,
`∅` for `@B.x`). -/
@[expose] def VarTerm.localVars : VarTerm L Var → Finset Var
  | .localVar x => {x}
  | .atField _ _ => ∅

/-- Cross-lifeline variables appearing in an atomic condition `α`. -/
@[expose] def Atom.crossVars (α : Atom L Var Pred) : Finset Var :=
  α.args.foldr (fun t acc ↦ t.crossVars ∪ acc) ∅

/-- Unqualified local variables appearing in an atomic condition `α`. -/
@[expose] def Atom.localVars (α : Atom L Var Pred) : Finset Var :=
  α.args.foldr (fun t acc ↦ t.localVars ∪ acc) ∅

/-- Cross-lifeline variables appearing in a CPL formula `φ`. -/
@[expose] def Formula.crossVars : Formula L Var Pred → Finset Var
  | .atom α => α.crossVars
  | .atLifeline _ φ => φ.crossVars
  | .prev φ => φ.crossVars
  | .since φ₁ φ₂ => φ₁.crossVars ∪ φ₂.crossVars
  | .and φ₁ φ₂ => φ₁.crossVars ∪ φ₂.crossVars
  | .or φ₁ φ₂ => φ₁.crossVars ∪ φ₂.crossVars
  | .not φ => φ.crossVars

/-- Unqualified local variables appearing in a CPL formula `φ`. -/
@[expose] def Formula.localVars : Formula L Var Pred → Finset Var
  | .atom α => α.localVars
  | .atLifeline _ φ => φ.localVars
  | .prev φ => φ.localVars
  | .since φ₁ φ₂ => φ₁.localVars ∪ φ₂.localVars
  | .and φ₁ φ₂ => φ₁.localVars ∪ φ₂.localVars
  | .or φ₁ φ₂ => φ₁.localVars ∪ φ₂.localVars
  | .not φ => φ.localVars

/-- The finite set `Vars(Φ)` of variable names appearing in cross-lifeline terms `@B.x`
in `Φ` (`main.tex:660-662`). -/
@[expose] def crossVars (Φ : Finset (Formula L Var Pred)) : Finset Var :=
  Φ.biUnion Formula.crossVars

/-- The finite set of unqualified local variables monitored by formulas in `Φ`
(`main.tex:802`). -/
@[expose] def localVars (Φ : Finset (Formula L Var Pred)) : Finset Var :=
  Φ.biUnion Formula.localVars

private theorem mem_foldr_union {α β : Type*} [DecidableEq β]
    (f : α → Finset β) {l : List α} {a : α} {b : β} (ha : a ∈ l) (hb : b ∈ f a) :
    b ∈ l.foldr (fun t acc ↦ f t ∪ acc) ∅ := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp ha with rfl | htl
    · exact Or.inl hb
    · exact Or.inr (ih htl)

/-- Every variable in a cross-lifeline argument `@B.x` of `α` belongs to `α.crossVars`. -/
theorem Atom.mem_crossVars_of_mem_args {α : Atom L Var Pred} {B : L} {x : Var}
    (h : VarTerm.atField B x ∈ α.args) : x ∈ α.crossVars :=
  mem_foldr_union VarTerm.crossVars h (Finset.mem_singleton_self x)

/-- Every unqualified local variable argument `x` of `α` belongs to `α.localVars`. -/
theorem Atom.mem_localVars_of_mem_args {α : Atom L Var Pred} {x : Var}
    (h : VarTerm.localVar x ∈ α.args) : x ∈ α.localVars :=
  mem_foldr_union VarTerm.localVars h (Finset.mem_singleton_self x)

end MonitoredVars

section SubformulaVarClosure

variable {L : Type u} {Var : Type w} {Pred : Type p}
variable [DecidableEq L] [DecidableEq Var] [DecidableEq Pred]

/-- Cross-lifeline variables of a subformula are contained in those of the parent formula. -/
theorem Formula.crossVars_subset_of_mem_subformulas {φ ψ : Formula L Var Pred}
    (h : ψ ∈ φ.subformulas) : ψ.crossVars ⊆ φ.crossVars :=
  Formula.subset_of_mem_subformulas_of_mono Formula.crossVars
    (fun _ _ ↦ Finset.Subset.refl _)
    (fun _ ↦ Finset.Subset.refl _)
    (fun _ _ ↦ ⟨Finset.subset_union_left, Finset.subset_union_right⟩)
    (fun _ _ ↦ ⟨Finset.subset_union_left, Finset.subset_union_right⟩)
    (fun _ _ ↦ ⟨Finset.subset_union_left, Finset.subset_union_right⟩)
    (fun _ ↦ Finset.Subset.refl _)
    h

/-- Local variables of a subformula are contained in those of the parent formula. -/
theorem Formula.localVars_subset_of_mem_subformulas {φ ψ : Formula L Var Pred}
    (h : ψ ∈ φ.subformulas) : ψ.localVars ⊆ φ.localVars :=
  Formula.subset_of_mem_subformulas_of_mono Formula.localVars
    (fun _ _ ↦ Finset.Subset.refl _)
    (fun _ ↦ Finset.Subset.refl _)
    (fun _ _ ↦ ⟨Finset.subset_union_left, Finset.subset_union_right⟩)
    (fun _ _ ↦ ⟨Finset.subset_union_left, Finset.subset_union_right⟩)
    (fun _ _ ↦ ⟨Finset.subset_union_left, Finset.subset_union_right⟩)
    (fun _ ↦ Finset.Subset.refl _)
    h

/-- If `.atom α ∈ sub Φ` and `@B.x` occurs in `α.args`, then `x ∈ crossVars Φ`. -/
theorem mem_crossVars_of_atom {Φ : Finset (Formula L Var Pred)} {α : Atom L Var Pred}
    {B : L} {x : Var} (hα : Formula.atom α ∈ sub Φ) (ht : VarTerm.atField B x ∈ α.args) :
    x ∈ crossVars Φ := by
  obtain ⟨φ, hφ, hsub⟩ := Finset.mem_biUnion.mp hα
  exact Finset.mem_biUnion.mpr
    ⟨φ, hφ, Formula.crossVars_subset_of_mem_subformulas hsub (α.mem_crossVars_of_mem_args ht)⟩

/-- If `.atom α ∈ sub Φ` and `x` occurs in `α.args`, then `x ∈ localVars Φ`. -/
theorem mem_localVars_of_atom {Φ : Finset (Formula L Var Pred)} {α : Atom L Var Pred}
    {x : Var} (hα : Formula.atom α ∈ sub Φ) (ht : VarTerm.localVar x ∈ α.args) :
    x ∈ localVars Φ := by
  obtain ⟨φ, hφ, hsub⟩ := Finset.mem_biUnion.mp hα
  exact Finset.mem_biUnion.mpr
    ⟨φ, hφ, Formula.localVars_subset_of_mem_subformulas hsub (α.mem_localVars_of_mem_args ht)⟩

end SubformulaVarClosure

end Papers.arxiv_2605_20923
