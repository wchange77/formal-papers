module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ramanujam, "Reasoning about Emergence of
   Collective Memory", arXiv:2106.11505v1, https://arxiv.org/abs/2106.11505v1, DOI:
   https://doi.org/10.4204/EPTCS.335.26. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11505.Defs

/-!
# Counting Temporal Logic for Collective Memory (Section 3)

This module formalizes Section 3 and Section 3.1 (`main.tex:651–780`) of R. Ramanujam,
*Reasoning about Emergence of Collective Memory* (`arXiv:2106.11505`, TARK 2021): the syntax,
derived operators, history semantics, model satisfaction relation `M ⊨ φ`, and the specification
examples of Section 3.1.

## Main definitions

- `Term`, `CmpOp`, `Formula`: syntax of agent terms, counting comparison operators, and temporal
  counting formulas (`main.tex:660–678`).
- `Formula.freeVars`, `Formula.IsSentence`, `Formula.WellFormed`, `Formula.size`,
  `Formula.IsQuantifierFree`.
- `Formula.existsAgent`, `Formula.forallAgent`, `Formula.signalAllIn`, `Formula.stable`,
  `Formula.emergence`, `Formula.collectiveMemory`, `Formula.collectiveAmnesia`
  (`main.tex:688–700`, `767–772`).
- `Sat`, `ModelSatisfies`: semantics on maximal histories of `(M, val, η)` (`main.tex:702–733`).

## Main results

- `sat_congr_freeVars`, `sat_of_isSentence`: coincidence lemma for free variables and sentences.
- `sat_existsAgent`, `sat_forallAgent`, `sat_signalAllIn`, `sat_stable`,
  `sat_collectiveMemory_iff_inCollectiveMemory`, `sat_collectiveAmnesia`: exact semantic
  characterizations of all derived operators.
- Semantic characterizations for Section 3.1 examples (`main.tex:737–773`).
-/

public section

namespace Papers.arxiv_2106_11505

/-! ### Terms, comparison operators, and formulas (`main.tex:660–678`) -/

/-- Agent terms `τ ::= i | x` (`main.tex:662`). -/
inductive Term (N V : Type*) where
  /-- Constant agent name `i ∈ N`. -/
  | agent (i : N)
  /-- Agent variable `x ∈ V`. -/
  | var (x : V)
  deriving DecidableEq, Repr

/-- Evaluation of an agent term under assignment `η : V → N`. -/
@[expose] def Term.eval {N V : Type*} (η : V → N) : Term N V → N
  | .agent i => i
  | .var x => η x

/-- Evaluating a constant agent term returns that agent. -/
@[simp] theorem Term.eval_agent {N V : Type*} (η : V → N) (i : N) :
    (Term.agent i).eval η = i := rfl

/-- Evaluating a variable term returns its assignment. -/
@[simp] theorem Term.eval_var {N V : Type*} (η : V → N) (x : V) :
    (Term.var x).eval η = η x := rfl

/-- Free variables of a term. -/
@[expose] def Term.freeVars {N V : Type*} : Term N V → Finset V
  | .agent _ => ∅
  | .var x => {x}

/-- Comparison operators `op ∈ {=, ≠, <, ≤, >, ≥}` (`main.tex:678`). -/
inductive CmpOp where
  /-- Equality `=`. -/
  | eq
  /-- Disequality `≠`. -/
  | ne
  /-- Strict less-than `<`. -/
  | lt
  /-- Less-than-or-equal `≤`. -/
  | le
  /-- Strict greater-than `>`. -/
  | gt
  /-- Greater-than-or-equal `≥`. -/
  | ge
  deriving DecidableEq, Repr

/-- Evaluation of a comparison operator on natural numbers. -/
@[expose] def CmpOp.eval : CmpOp → ℕ → ℕ → Prop
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b

instance instDecidableCmpOpEval (op : CmpOp) (a b : ℕ) : Decidable (op.eval a b) := by
  cases op with
  | eq => exact inferInstanceAs (Decidable (a = b))
  | ne => exact inferInstanceAs (Decidable (a ≠ b))
  | lt => exact inferInstanceAs (Decidable (a < b))
  | le => exact inferInstanceAs (Decidable (a ≤ b))
  | gt => exact inferInstanceAs (Decidable (a > b))
  | ge => exact inferInstanceAs (Decidable (a ≥ b))

/-- Formulas of the rationale logic (`main.tex:669–678`). -/
inductive Formula (N Γ P V : Type*) where
  /-- Term equality `τ₁ = τ₂`. -/
  | eq (τ₁ τ₂ : Term N V)
  /-- Neighbourhood membership `τ ∈ I`. -/
  | mem (τ : Term N V) (I : Finset N)
  /-- Propositional atom `p @ τ`. -/
  | prop (p : P) (τ : Term N V)
  /-- Signal atom `γ @ τ`. -/
  | sig (γ : Γ) (τ : Term N V)
  /-- Boolean negation `¬ φ`. -/
  | neg (φ : Formula N Γ P V)
  /-- Boolean disjunction `φ₁ ∨ φ₂`. -/
  | or (φ₁ φ₂ : Formula N Γ P V)
  /-- Previous instant `⊖ φ`. -/
  | prev (φ : Formula N Γ P V)
  /-- Next instant `○ φ`. -/
  | next (φ : Formula N Γ P V)
  /-- Sometime in the past `⬦⁻ φ`. -/
  | past (φ : Formula N Γ P V)
  /-- Sometime in the future `◇ φ`. -/
  | future (φ : Formula N Γ P V)
  /-- Counting quantifier `# x · φ(x) op k`. -/
  | count (x : V) (φ : Formula N Γ P V) (op : CmpOp) (k : ℕ)
  deriving DecidableEq

namespace Formula

variable {N Γ P V : Type*}

/-- Syntactic size (number of AST nodes) of a formula. -/
@[expose] def size : Formula N Γ P V → ℕ
  | .eq _ _ => 1
  | .mem _ _ => 1
  | .prop _ _ => 1
  | .sig _ _ => 1
  | .neg φ => φ.size + 1
  | .or φ₁ φ₂ => φ₁.size + φ₂.size + 1
  | .prev φ => φ.size + 1
  | .next φ => φ.size + 1
  | .past φ => φ.size + 1
  | .future φ => φ.size + 1
  | .count _ φ _ _ => φ.size + 1

/-- Every formula has strictly positive size. -/
theorem size_pos (φ : Formula N Γ P V) : 0 < φ.size := by
  cases φ <;> simp [size]

/-- Size of an equality atom. -/
@[simp] theorem size_eq (τ₁ τ₂ : Term N V) : (Formula.eq (Γ := Γ) (P := P) τ₁ τ₂).size = 1 := rfl
/-- Size of a membership atom. -/
@[simp] theorem size_mem (τ : Term N V) (I : Finset N) :
    (Formula.mem (Γ := Γ) (P := P) τ I).size = 1 := rfl
/-- Size of a propositional atom. -/
@[simp] theorem size_prop (p : P) (τ : Term N V) :
    (Formula.prop (Γ := Γ) p τ).size = 1 := rfl
/-- Size of a signal atom. -/
@[simp] theorem size_sig (γ : Γ) (τ : Term N V) :
    (Formula.sig (P := P) γ τ).size = 1 := rfl
/-- Size of a negation. -/
@[simp] theorem size_neg (φ : Formula N Γ P V) : (Formula.neg φ).size = φ.size + 1 := rfl
/-- Size of a disjunction. -/
@[simp] theorem size_or (φ₁ φ₂ : Formula N Γ P V) :
    (Formula.or φ₁ φ₂).size = φ₁.size + φ₂.size + 1 := rfl
/-- Size of a previous-time formula. -/
@[simp] theorem size_prev (φ : Formula N Γ P V) : (Formula.prev φ).size = φ.size + 1 := rfl
/-- Size of a next-time formula. -/
@[simp] theorem size_next (φ : Formula N Γ P V) : (Formula.next φ).size = φ.size + 1 := rfl
/-- Size of a past formula. -/
@[simp] theorem size_past (φ : Formula N Γ P V) : (Formula.past φ).size = φ.size + 1 := rfl
/-- Size of a future formula. -/
@[simp] theorem size_future (φ : Formula N Γ P V) : (Formula.future φ).size = φ.size + 1 := rfl
/-- Size of a counting formula. -/
@[simp] theorem size_count (x : V) (φ : Formula N Γ P V) (op : CmpOp) (c : ℕ) :
    (Formula.count x φ op c).size = φ.size + 1 := rfl

/-- Predicate characterizing quantifier-free formulas (no `count` subformulas). -/
@[expose] def IsQuantifierFree : Formula N Γ P V → Prop
  | .eq _ _ => True
  | .mem _ _ => True
  | .prop _ _ => True
  | .sig _ _ => True
  | .neg φ => φ.IsQuantifierFree
  | .or φ₁ φ₂ => φ₁.IsQuantifierFree ∧ φ₂.IsQuantifierFree
  | .prev φ => φ.IsQuantifierFree
  | .next φ => φ.IsQuantifierFree
  | .past φ => φ.IsQuantifierFree
  | .future φ => φ.IsQuantifierFree
  | .count _ _ _ _ => False

/-- Free variables of a formula (`main.tex:689–690`). -/
@[expose] def freeVars [DecidableEq V] : Formula N Γ P V → Finset V
  | .eq τ₁ τ₂ => τ₁.freeVars ∪ τ₂.freeVars
  | .mem τ _ => τ.freeVars
  | .prop _ τ => τ.freeVars
  | .sig _ τ => τ.freeVars
  | .neg φ => φ.freeVars
  | .or φ₁ φ₂ => φ₁.freeVars ∪ φ₂.freeVars
  | .prev φ => φ.freeVars
  | .next φ => φ.freeVars
  | .past φ => φ.freeVars
  | .future φ => φ.freeVars
  | .count x φ _ _ => φ.freeVars.erase x

/-- All variables (free or bound) occurring in a formula. -/
@[expose] def allVars [DecidableEq V] : Formula N Γ P V → Finset V
  | .eq τ₁ τ₂ => τ₁.freeVars ∪ τ₂.freeVars
  | .mem τ _ => τ.freeVars
  | .prop _ τ => τ.freeVars
  | .sig _ τ => τ.freeVars
  | .neg φ => φ.allVars
  | .or φ₁ φ₂ => φ₁.allVars ∪ φ₂.allVars
  | .prev φ => φ.allVars
  | .next φ => φ.allVars
  | .past φ => φ.allVars
  | .future φ => φ.allVars
  | .count x φ _ _ => insert x φ.allVars

/-- A formula is a sentence iff it has no free variables (`main.tex:690–691`). -/
@[expose] def IsSentence [DecidableEq V] (φ : Formula N Γ P V) : Prop :=
  φ.freeVars = ∅

/-- For quantifier-free formulas, `allVars = freeVars`. -/
theorem allVars_eq_freeVars_of_quantifierFree [DecidableEq V] {φ : Formula N Γ P V}
    (hqf : φ.IsQuantifierFree) : φ.allVars = φ.freeVars := by
  induction φ with
  | eq _ _ | mem _ _ | prop _ _ | sig _ _ => rfl
  | neg _ ih | prev _ ih | next _ ih | past _ ih | future _ ih => exact ih hqf
  | or _ _ ih₁ ih₂ => simp [allVars, freeVars, ih₁ hqf.1, ih₂ hqf.2]
  | count _ _ _ _ => exact absurd hqf id

/-- A quantifier-free sentence has `allVars = ∅`. -/
theorem allVars_eq_empty_of_qf_sentence [DecidableEq V] {φ : Formula N Γ P V}
    (hqf : φ.IsQuantifierFree) (hsent : φ.IsSentence) : φ.allVars = ∅ := by
  rw [allVars_eq_freeVars_of_quantifierFree hqf, hsent]

/-- Free variables are a subset of all variables occurring in a formula. -/
theorem freeVars_subset_allVars [DecidableEq V] (φ : Formula N Γ P V) :
    φ.freeVars ⊆ φ.allVars := by
  induction φ with
  | eq _ _ | mem _ _ | prop _ _ | sig _ _ => exact Finset.Subset.refl _
  | neg _ ih | prev _ ih | next _ ih | past _ ih | future _ ih => exact ih
  | or _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | count x _ _ _ ih => exact (Finset.erase_subset x _).trans (ih.trans (Finset.subset_insert x _))

/-- Finite set of all subformulas of `φ`. -/
@[expose] def subformulas [DecidableEq N] [DecidableEq Γ] [DecidableEq P] [DecidableEq V] :
    Formula N Γ P V → Finset (Formula N Γ P V)
  | f@(.eq _ _) => {f}
  | f@(.mem _ _) => {f}
  | f@(.prop _ _) => {f}
  | f@(.sig _ _) => {f}
  | f@(.neg φ) => insert f φ.subformulas
  | f@(.or φ₁ φ₂) => insert f (φ₁.subformulas ∪ φ₂.subformulas)
  | f@(.prev φ) => insert f φ.subformulas
  | f@(.next φ) => insert f φ.subformulas
  | f@(.past φ) => insert f φ.subformulas
  | f@(.future φ) => insert f φ.subformulas
  | f@(.count _ φ _ _) => insert f φ.subformulas

/-- Every formula belongs to its own `subformulas`. -/
theorem self_mem_subformulas [DecidableEq N] [DecidableEq Γ] [DecidableEq P] [DecidableEq V]
    (φ : Formula N Γ P V) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

/-- The number of subformulas is bounded by `φ.size`. -/
theorem card_subformulas_le_size [DecidableEq N] [DecidableEq Γ] [DecidableEq P] [DecidableEq V]
    (φ : Formula N Γ P V) : φ.subformulas.card ≤ φ.size := by
  induction φ with
  | eq _ _ | mem _ _ | prop _ _ | sig _ _ => simp [subformulas, size]
  | neg φ ih | prev φ ih | next φ ih | past φ ih | future φ ih | count _ φ _ _ ih =>
    calc (insert _ φ.subformulas).card
        ≤ φ.subformulas.card + 1 := Finset.card_insert_le _ _
      _ ≤ φ.size + 1 := Nat.add_le_add_right ih 1
  | or φ₁ φ₂ ih₁ ih₂ =>
    calc (insert _ (φ₁.subformulas ∪ φ₂.subformulas)).card
        ≤ (φ₁.subformulas ∪ φ₂.subformulas).card + 1 := Finset.card_insert_le _ _
      _ ≤ (φ₁.subformulas.card + φ₂.subformulas.card) + 1 :=
          Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (φ₁.size + φ₂.size) + 1 := Nat.add_le_add_right (Nat.add_le_add ih₁ ih₂) 1

/-- Every subformula `ψ ∈ φ.subformulas` has `ψ.allVars ⊆ φ.allVars`. -/
theorem allVars_subset_of_mem_subformulas
    [DecidableEq N] [DecidableEq Γ] [DecidableEq P] [DecidableEq V]
    {φ ψ : Formula N Γ P V} (h : ψ ∈ φ.subformulas) : ψ.allVars ⊆ φ.allVars := by
  induction φ with
  | eq _ _ | mem _ _ | prop _ _ | sig _ _ =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _
  | neg φ ih | prev φ ih | next φ ih | past φ ih | future φ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact Finset.Subset.refl _
    · exact ih h'
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.refl _
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right
  | count x φ _ _ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact Finset.Subset.refl _
    · exact (ih h').trans (Finset.subset_insert x _)

/-- Subformulas are downward closed under immediate subformulas. -/
theorem subformulas_subset_of_mem [DecidableEq N] [DecidableEq Γ] [DecidableEq P] [DecidableEq V]
    {φ ψ : Formula N Γ P V} (h : ψ ∈ φ.subformulas) : ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | eq _ _ | mem _ _ | prop _ _ | sig _ _ =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.refl _
  | neg φ ih | prev φ ih | next φ ih | past φ ih | future φ ih | count _ φ _ _ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact Finset.Subset.refl _
    · exact (ih h').trans (Finset.subset_insert _ _)
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.refl _
    · exact (ih₁ h₁).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h₂).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- Well-formedness wrt a memory system's neighbourhood family `C` and population size `|N|`
(`main.tex:678`): every `τ ∈ I` uses `I ∈ C`, and every `# x · φ op k` has `k ≤ |N|`. -/
@[expose] def WellFormed [Fintype N] (C : Finset (Finset N)) : Formula N Γ P V → Prop
  | .eq _ _ => True
  | .mem _ I => I ∈ C
  | .prop _ _ => True
  | .sig _ _ => True
  | .neg φ => φ.WellFormed C
  | .or φ₁ φ₂ => φ₁.WellFormed C ∧ φ₂.WellFormed C
  | .prev φ => φ.WellFormed C
  | .next φ => φ.WellFormed C
  | .past φ => φ.WellFormed C
  | .future φ => φ.WellFormed C
  | .count _ φ _ k => k ≤ Fintype.card N ∧ φ.WellFormed C

/-! ### Derived connectives, quantifiers, and temporal abbreviations (`main.tex:688–700`) -/

/-- Conjunction `φ₁ ∧ φ₂`. -/
@[expose] def and (φ₁ φ₂ : Formula N Γ P V) : Formula N Γ P V :=
  .neg (.or (.neg φ₁) (.neg φ₂))

/-- Implication `φ₁ ⊃ φ₂`. -/
@[expose] def imp (φ₁ φ₂ : Formula N Γ P V) : Formula N Γ P V :=
  .or (.neg φ₁) φ₂

/-- Constant truth `⊤` constructed from an agent name `i`. -/
@[expose] def top (i : N) : Formula N Γ P V :=
  .eq (.agent i) (.agent i)

/-- Constant falsity `⊥` constructed from an agent name `i`. -/
@[expose] def bot (i : N) : Formula N Γ P V :=
  .neg (.top i)

/-- Dual past modality `⊟ φ := ¬ ⬦⁻ ¬ φ` (`main.tex:688–689`). -/
@[expose] def alwaysPast (φ : Formula N Γ P V) : Formula N Γ P V :=
  .neg (.past (.neg φ))

/-- Dual future modality `□ φ := ¬ ◇ ¬ φ` (`main.tex:688–689`). -/
@[expose] def alwaysFuture (φ : Formula N Γ P V) : Formula N Γ P V :=
  .neg (.future (.neg φ))

/-- Existential agent quantifier `∃ x · φ(x) := # x · φ(x) > 0` (`main.tex:693–694`). -/
@[expose] def existsAgent (x : V) (φ : Formula N Γ P V) : Formula N Γ P V :=
  .count x φ .gt 0

/-- Universal agent quantifier `∀ x · φ(x) := ¬ ∃ x · ¬ φ(x)` (`main.tex:694`). -/
@[expose] def forallAgent (x : V) (φ : Formula N Γ P V) : Formula N Γ P V :=
  .neg (.existsAgent x (.neg φ))

/-- Size of `top`. -/
@[simp] theorem size_top (i : N) : (Formula.top (Γ := Γ) (P := P) (V := V) i).size = 1 := rfl

/-- Size of conjunction `φ₁ ∧ φ₂`. -/
@[simp] theorem size_and (φ₁ φ₂ : Formula N Γ P V) :
    (Formula.and φ₁ φ₂).size = φ₁.size + φ₂.size + 4 := by
  simp [and, size]; omega

/-- Size of existential quantifier `∃ x · φ`. -/
@[simp] theorem size_existsAgent (x : V) (φ : Formula N Γ P V) :
    (Formula.existsAgent x φ).size = φ.size + 1 := rfl

/-- Size of universal quantifier `∀ x · φ`. -/
@[simp] theorem size_forallAgent (x : V) (φ : Formula N Γ P V) :
    (Formula.forallAgent x φ).size = φ.size + 3 := rfl

/-- Neighbourhood signal abbreviation `γ @ I := ∀ x · (x ∈ I ⊃ γ @ x)` (`main.tex:695–696`). -/
def signalAllIn (γ : Γ) (I : Finset N) (x : V) : Formula N Γ P V :=
  .forallAgent x (.imp (.mem (.var x) I) (.sig γ (.var x)))

/-- Stability formula `stable(γ) := □ ∀ x · γ @ x` (`main.tex:698`). -/
def stable (γ : Γ) (x : V) : Formula N Γ P V :=
  .alwaysFuture (.forallAgent x (.sig γ (.var x)))

/-- Finite disjunction of a list of formulas, defaulting to `bot i₀` on the empty list. -/
def bigOr (i₀ : N) : List (Formula N Γ P V) → Formula N Γ P V
  | [] => .bot i₀
  | [φ] => φ
  | φ :: rest => .or φ (bigOr i₀ rest)

/-- Emergence formula `⋁_{γ ∈ Γ} stable(γ)` (`main.tex:698–700`), parameterized by a list
enumerating `Γ` and a base agent `i₀` (for the empty fallback). -/
def emergence (i₀ : N) (signals : List Γ) (x : V) : Formula N Γ P V :=
  bigOr i₀ (signals.map fun γ ↦ stable γ x)

/-- Collective memory formula `◇ □ (∀ x · γ @ x)` (`main.tex:767–768`). -/
def collectiveMemory (γ : Γ) (x : V) : Formula N Γ P V :=
  .future (.stable γ x)

/-- Collective amnesia formula `◇ □ (∀ x · ¬ γ @ x)` (`main.tex:770–771`). -/
def collectiveAmnesia (γ : Γ) (x : V) : Formula N Γ P V :=
  .future (.alwaysFuture (.forallAgent x (.neg (.sig γ (.var x)))))

end Formula

/-! ### History semantics (`main.tex:702–733`) -/

section Semantics

variable {N Γ Q P V : Type*}
  [Fintype N] [DecidableEq N] [Fintype Γ] [DecidableEq Γ] [Fintype Q] [DecidableEq Q]
  [DecidableEq V]

/-- Lifted configuration valuation `val̂(χ)(i) = val(χ(i))` (`main.tex:704–706`). -/
@[expose] def liftVal (val : Q → P → Prop) (χ : Config N Q) (i : N) (p : P) : Prop :=
  val (χ i) p

/-- Satisfaction relation `(M, val, η), ρ, k ⊨ φ` (`main.tex:708–729`).
At every valid instant `k` (`ρ.stateAt k = some χ`), each clause matches `main.tex:712–729`
verbatim. -/
@[expose] noncomputable def Sat (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) : Formula N Γ P V → Prop
  | .eq τ₁ τ₂ => τ₁.eval η = τ₂.eval η
  | .mem τ I => τ.eval η ∈ I
  | .prop p τ =>
    match ρ.stateAt k with
    | some χ => liftVal val χ (τ.eval η) p
    | none => False
  | .sig γ τ =>
    match ρ.stateAt k with
    | some χ => M.signal (χ (τ.eval η)) = γ
    | none => False
  | .neg φ => ¬ Sat M val η ρ k φ
  | .or φ₁ φ₂ => Sat M val η ρ k φ₁ ∨ Sat M val η ρ k φ₂
  | .prev φ => 0 < k ∧ Sat M val η ρ (k - 1) φ
  | .next φ => ρ.validIdx (k + 1) ∧ Sat M val η ρ (k + 1) φ
  | .past φ => ∃ l : ℕ, l ≤ k ∧ Sat M val η ρ l φ
  | .future φ => ∃ l : ℕ, k ≤ l ∧ ρ.validIdx l ∧ Sat M val η ρ l φ
  | .count x φ op c => by
    classical
    exact op.eval (Finset.univ.filter fun j : N ↦ Sat M val (Function.update η x j) ρ k φ).card c

/-- Model satisfaction `M ⊨ φ` (`main.tex:731–733`): every maximal history `ρ ∈ ℋ_M` satisfies
`φ` at instant `0` (for all assignments `η`, reducing to any single assignment when `φ` is a
sentence). -/
@[expose] def ModelSatisfies (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (φ : Formula N Γ P V) : Prop :=
  ∀ (ρ : M.MaximalHistory) (η : V → N), Sat M val η ρ 0 φ

/-- Characterization of `ModelSatisfies` in terms of `Sat` at instant `0`. -/
theorem modelSatisfies_iff (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (φ : Formula N Γ P V) :
    ModelSatisfies M val φ ↔ ∀ (ρ : M.MaximalHistory) (η : V → N), Sat M val η ρ 0 φ :=
  Iff.rfl

/-- Satisfaction of an equality atom. -/
theorem sat_eq (M : MemorySystem N Γ Q) (val : Q → P → Prop) (η : V → N)
    (ρ : M.MaximalHistory) (k : ℕ) (τ₁ τ₂ : Term N V) :
    Sat M val η ρ k (.eq τ₁ τ₂) ↔ τ₁.eval η = τ₂.eval η := Iff.rfl

/-- Satisfaction of a membership atom. -/
theorem sat_mem (M : MemorySystem N Γ Q) (val : Q → P → Prop) (η : V → N)
    (ρ : M.MaximalHistory) (k : ℕ) (τ : Term N V) (I : Finset N) :
    Sat M val η ρ k (.mem τ I) ↔ τ.eval η ∈ I := Iff.rfl

/-- Satisfaction of a propositional atom when `ρ.stateAt k = some χ`. -/
theorem sat_prop_of_stateAt {M : MemorySystem N Γ Q} {val : Q → P → Prop} {η : V → N}
    {ρ : M.MaximalHistory} {k : ℕ} {χ : Config N Q} (hχ : ρ.stateAt k = some χ)
    (p : P) (τ : Term N V) :
    Sat M val η ρ k (.prop p τ) ↔ val (χ (τ.eval η)) p := by
  simp [Sat, liftVal, hχ]

/-- Satisfaction of a propositional atom when `ρ.stateAt k = none`. -/
theorem sat_prop_of_none {M : MemorySystem N Γ Q} {val : Q → P → Prop} {η : V → N}
    {ρ : M.MaximalHistory} {k : ℕ} (hχ : ρ.stateAt k = none) (p : P) (τ : Term N V) :
    Sat M val η ρ k (.prop p τ) ↔ False := by
  simp [Sat, hχ]

/-- Satisfaction of a signal atom when `ρ.stateAt k = some χ`. -/
theorem sat_sig_of_stateAt {M : MemorySystem N Γ Q} {val : Q → P → Prop} {η : V → N}
    {ρ : M.MaximalHistory} {k : ℕ} {χ : Config N Q} (hχ : ρ.stateAt k = some χ)
    (γ : Γ) (τ : Term N V) :
    Sat M val η ρ k (.sig γ τ) ↔ M.signal (χ (τ.eval η)) = γ := by
  simp [Sat, hχ]

/-- Satisfaction of a signal atom when `ρ.stateAt k = none`. -/
theorem sat_sig_of_none {M : MemorySystem N Γ Q} {val : Q → P → Prop} {η : V → N}
    {ρ : M.MaximalHistory} {k : ℕ} (hχ : ρ.stateAt k = none) (γ : Γ) (τ : Term N V) :
    Sat M val η ρ k (.sig γ τ) ↔ False := by
  simp [Sat, hχ]

/-- Satisfaction of a negation. -/
theorem sat_neg (M : MemorySystem N Γ Q) (val : Q → P → Prop) (η : V → N)
    (ρ : M.MaximalHistory) (k : ℕ) (φ : Formula N Γ P V) :
    Sat M val η ρ k (.neg φ) ↔ ¬ Sat M val η ρ k φ := Iff.rfl

/-- Satisfaction of a disjunction. -/
theorem sat_or (M : MemorySystem N Γ Q) (val : Q → P → Prop) (η : V → N)
    (ρ : M.MaximalHistory) (k : ℕ) (φ₁ φ₂ : Formula N Γ P V) :
    Sat M val η ρ k (.or φ₁ φ₂) ↔ Sat M val η ρ k φ₁ ∨ Sat M val η ρ k φ₂ := Iff.rfl

/-- Satisfaction of a previous-time formula. -/
theorem sat_prev (M : MemorySystem N Γ Q) (val : Q → P → Prop) (η : V → N)
    (ρ : M.MaximalHistory) (k : ℕ) (φ : Formula N Γ P V) :
    Sat M val η ρ k (.prev φ) ↔ 0 < k ∧ Sat M val η ρ (k - 1) φ := Iff.rfl

/-- Satisfaction of a next-time formula. -/
theorem sat_next (M : MemorySystem N Γ Q) (val : Q → P → Prop) (η : V → N)
    (ρ : M.MaximalHistory) (k : ℕ) (φ : Formula N Γ P V) :
    Sat M val η ρ k (.next φ) ↔ ρ.validIdx (k + 1) ∧ Sat M val η ρ (k + 1) φ := Iff.rfl

/-- Satisfaction of a past formula. -/
theorem sat_past (M : MemorySystem N Γ Q) (val : Q → P → Prop) (η : V → N)
    (ρ : M.MaximalHistory) (k : ℕ) (φ : Formula N Γ P V) :
    Sat M val η ρ k (.past φ) ↔ ∃ l : ℕ, l ≤ k ∧ Sat M val η ρ l φ := Iff.rfl

/-- Satisfaction of a future formula. -/
theorem sat_future (M : MemorySystem N Γ Q) (val : Q → P → Prop) (η : V → N)
    (ρ : M.MaximalHistory) (k : ℕ) (φ : Formula N Γ P V) :
    Sat M val η ρ k (.future φ) ↔ ∃ l : ℕ, k ≤ l ∧ ρ.validIdx l ∧ Sat M val η ρ l φ := Iff.rfl

/-- Satisfaction of a counting formula. -/
theorem sat_count (M : MemorySystem N Γ Q) (val : Q → P → Prop) (η : V → N)
    (ρ : M.MaximalHistory) (k : ℕ) (x : V) (φ : Formula N Γ P V) (op : CmpOp) (c : ℕ)
    [DecidablePred fun j : N ↦ Sat M val (Function.update η x j) ρ k φ] :
    Sat M val η ρ k (.count x φ op c) ↔
      op.eval (Finset.univ.filter fun j : N ↦ Sat M val (Function.update η x j) ρ k φ).card c := by
  simp only [Sat]
  exact iff_of_eq (congrArg (fun s : Finset N ↦ op.eval s.card c) (by ext j; simp))

/-- Satisfaction of constant truth `top i`. -/
theorem sat_top (M : MemorySystem N Γ Q) (val : Q → P → Prop) (η : V → N)
    (ρ : M.MaximalHistory) (k : ℕ) (i : N) :
    Sat M val η ρ k (.top i) := rfl

omit [Fintype N] [DecidableEq N] [DecidableEq V] in
/-- Coincidence lemma for terms: `eval` depends only on `freeVars`. -/
theorem Term.eval_congr {η₁ η₂ : V → N} {τ : Term N V}
    (h : ∀ x ∈ τ.freeVars, η₁ x = η₂ x) : τ.eval η₁ = τ.eval η₂ := by
  cases τ with
  | agent _ => rfl
  | var x => exact h x (Finset.mem_singleton_self x)

/-- Coincidence lemma for formulas: `Sat` depends only on the values of `η` on `φ.freeVars`. -/
theorem sat_congr_freeVars (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (ρ : M.MaximalHistory) (φ : Formula N Γ P V) :
    ∀ {k : ℕ} {η₁ η₂ : V → N}, (∀ x ∈ φ.freeVars, η₁ x = η₂ x) →
      (Sat M val η₁ ρ k φ ↔ Sat M val η₂ ρ k φ) := by
  induction φ with
  | eq τ₁ τ₂ =>
    intro k η₁ η₂ h
    simp only [Sat, Formula.freeVars, Finset.mem_union] at h ⊢
    rw [Term.eval_congr (fun x hx ↦ h x (Or.inl hx)),
        Term.eval_congr (fun x hx ↦ h x (Or.inr hx))]
  | mem τ I =>
    intro k η₁ η₂ h
    simp only [Sat, Formula.freeVars] at h ⊢
    rw [Term.eval_congr h]
  | prop p τ =>
    intro k η₁ η₂ h
    simp only [Sat, Formula.freeVars] at h ⊢
    rw [Term.eval_congr h]
  | sig γ τ =>
    intro k η₁ η₂ h
    simp only [Sat, Formula.freeVars] at h ⊢
    rw [Term.eval_congr h]
  | neg φ ih =>
    intro k η₁ η₂ h
    simp only [Sat]
    exact not_congr (ih h)
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro k η₁ η₂ h
    simp only [Sat, Formula.freeVars, Finset.mem_union] at h ⊢
    exact or_congr (ih₁ fun x hx ↦ h x (Or.inl hx)) (ih₂ fun x hx ↦ h x (Or.inr hx))
  | prev φ ih =>
    intro k η₁ η₂ h
    simp only [Sat]
    exact and_congr_right fun _ ↦ ih h
  | next φ ih =>
    intro k η₁ η₂ h
    simp only [Sat]
    exact and_congr_right fun _ ↦ ih h
  | past φ ih =>
    intro k η₁ η₂ h
    simp only [Sat]
    exact exists_congr fun l ↦ and_congr_right fun _ ↦ ih h
  | future φ ih =>
    intro k η₁ η₂ h
    simp only [Sat]
    exact exists_congr fun l ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih h
  | count x φ op c ih =>
    intro k η₁ η₂ h
    simp only [Sat]
    have heq : ∀ j : N,
        Sat M val (Function.update η₁ x j) ρ k φ ↔
        Sat M val (Function.update η₂ x j) ρ k φ := by
      intro j
      apply ih
      intro y hy
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [Function.update_of_ne hyx]
        exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
    classical
    have hfilt :
        (Finset.univ.filter fun j : N ↦ Sat M val (Function.update η₁ x j) ρ k φ) =
        (Finset.univ.filter fun j : N ↦ Sat M val (Function.update η₂ x j) ρ k φ) := by
      ext j
      simp [heq j]
    rw [hfilt]

/-- For a sentence `φ`, `Sat` is independent of the variable assignment `η`. -/
theorem sat_of_isSentence (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (ρ : M.MaximalHistory) {φ : Formula N Γ P V} (hsent : φ.IsSentence)
    (k : ℕ) (η₁ η₂ : V → N) :
    Sat M val η₁ ρ k φ ↔ Sat M val η₂ ρ k φ :=
  sat_congr_freeVars M val ρ φ (fun x hx ↦ by
    have h0 : φ.freeVars = ∅ := hsent
    simp [h0] at hx)

/-- For a sentence `φ` and any fixed assignment `η₀`, `ModelSatisfies M val φ` holds iff
`∀ ρ ∈ ℋ_M, Sat M val η₀ ρ 0 φ`. -/
theorem modelSatisfies_iff_of_isSentence (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    {φ : Formula N Γ P V} (hsent : φ.IsSentence) (η₀ : V → N) :
    ModelSatisfies M val φ ↔ ∀ ρ : M.MaximalHistory, Sat M val η₀ ρ 0 φ := by
  constructor
  · intro h ρ; exact h ρ η₀
  · intro h ρ η; exact (sat_of_isSentence M val ρ hsent 0 η₀ η).mp (h ρ)

/-! ### Semantic lemmas for derived operators (`main.tex:688–700`, `735–773`) -/

/-- Semantics of conjunction `φ₁ ∧ φ₂`. -/
theorem sat_and (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) (φ₁ φ₂ : Formula N Γ P V) :
    Sat M val η ρ k (.and φ₁ φ₂) ↔ Sat M val η ρ k φ₁ ∧ Sat M val η ρ k φ₂ := by
  simp [Formula.and, Sat]

/-- Semantics of implication `φ₁ ⊃ φ₂`. -/
theorem sat_imp (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) (φ₁ φ₂ : Formula N Γ P V) :
    Sat M val η ρ k (.imp φ₁ φ₂) ↔ (Sat M val η ρ k φ₁ → Sat M val η ρ k φ₂) := by
  simp [Formula.imp, Sat, imp_iff_not_or]

/-- Semantics of `⊟ φ` (always in the past). -/
theorem sat_alwaysPast (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) (φ : Formula N Γ P V) :
    Sat M val η ρ k (.alwaysPast φ) ↔ ∀ l : ℕ, l ≤ k → Sat M val η ρ l φ := by
  simp [Formula.alwaysPast, Sat]

/-- Semantics of `□ φ` (always in the future). -/
theorem sat_alwaysFuture (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) (φ : Formula N Γ P V) :
    Sat M val η ρ k (.alwaysFuture φ) ↔ ∀ l : ℕ, k ≤ l → ρ.validIdx l → Sat M val η ρ l φ := by
  simp [Formula.alwaysFuture, Sat]

/-- Semantics of existential quantification `∃ x · φ` (`main.tex:693–694`). -/
theorem sat_existsAgent (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) (x : V) (φ : Formula N Γ P V) :
    Sat M val η ρ k (.existsAgent x φ) ↔ ∃ j : N, Sat M val (Function.update η x j) ρ k φ := by
  classical
  simp [Formula.existsAgent, Sat, CmpOp.eval, Finset.card_pos, Finset.Nonempty]

/-- Semantics of universal quantification `∀ x · φ` (`main.tex:694`). -/
theorem sat_forallAgent (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) (x : V) (φ : Formula N Γ P V) :
    Sat M val η ρ k (.forallAgent x φ) ↔ ∀ j : N, Sat M val (Function.update η x j) ρ k φ := by
  simp [Formula.forallAgent, Sat, sat_existsAgent]

/-- Semantics of `γ @ I` (`main.tex:695–696`): at valid instant `k` with `ρ.stateAt k = some χ`,
all agents in neighbourhood `I` signal `γ`. -/
theorem sat_signalAllIn (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) (χ : Config N Q)
    (hχ : ρ.stateAt k = some χ) (γ : Γ) (I : Finset N) (x : V) :
    Sat M val η ρ k (.signalAllIn γ I x) ↔ ∀ j ∈ I, M.signal (χ j) = γ := by
  simp [Formula.signalAllIn, sat_forallAgent, sat_imp, Sat, Term.eval, hχ]

/-- Semantics of `bigOr` over a list of formulas. -/
theorem sat_bigOr (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) (i₀ : N) (fs : List (Formula N Γ P V)) :
    Sat M val η ρ k (.bigOr i₀ fs) ↔ ∃ φ ∈ fs, Sat M val η ρ k φ := by
  induction fs with
  | nil => simp [Formula.bigOr, Formula.bot, Formula.top, Sat, Term.eval]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [Formula.bigOr]
    | cons φ₂ rest₂ =>
      simp only [Formula.bigOr, Sat, List.mem_cons, exists_eq_or_imp]
      rw [ih]
      simp

/-- Semantics of `stable(γ)` (`main.tex:698`): from instant `k` onward, every agent signals `γ`. -/
theorem sat_stable (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) (γ : Γ) (x : V) :
    Sat M val η ρ k (.stable γ x) ↔
      ∀ l : ℕ, k ≤ l → ∀ χ : Config N Q, ρ.stateAt l = some χ →
        ∀ j : N, M.signal (χ j) = γ := by
  rw [Formula.stable, sat_alwaysFuture]
  constructor
  · intro h l hl χ hχ j
    have hv : ρ.validIdx l := MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some hχ
    have hall := (sat_forallAgent M val η ρ l x (.sig γ (.var x))).mp (h l hl hv) j
    simpa [Sat, Term.eval, hχ] using hall
  · intro h l hl hv
    rcases (MemorySystem.MaximalHistory.validIdx_iff_exists_stateAt ρ l).mp hv with ⟨χ, hχ⟩
    rw [sat_forallAgent]
    intro j
    simpa [Sat, Term.eval, hχ] using h l hl χ hχ j

/-- Semantics of `emergence` (`main.tex:698–700`) when `signals` enumerates `Γ`. -/
theorem sat_emergence (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) (i₀ : N)
    {signals : List Γ} (hfull : ∀ γ : Γ, γ ∈ signals) (x : V) :
    Sat M val η ρ k (.emergence i₀ signals x) ↔
      ∃ γ : Γ, ∀ l : ℕ, k ≤ l → ∀ χ : Config N Q, ρ.stateAt l = some χ →
        ∀ j : N, M.signal (χ j) = γ := by
  rw [Formula.emergence, sat_bigOr]
  constructor
  · rintro ⟨ψ, hmem, hsat⟩
    rcases List.mem_map.mp hmem with ⟨γ, _, rfl⟩
    exact ⟨γ, (sat_stable M val η ρ k γ x).mp hsat⟩
  · rintro ⟨γ, hstab⟩
    exact ⟨.stable γ x, List.mem_map.mpr ⟨γ, hfull γ, rfl⟩,
      (sat_stable M val η ρ k γ x).mpr hstab⟩

/-- Section 3.1 (`main.tex:767–768`): `◇ □ (∀ x · γ @ x)` holds at instant `0` of `ρ` if and
only if `γ` is in collective memory in `ρ` (`Definition 3`). -/
theorem sat_collectiveMemory_iff_inCollectiveMemory (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (γ : Γ) (x : V) :
    Sat M val η ρ 0 (.collectiveMemory γ x) ↔ M.InCollectiveMemory γ ρ := by
  simp only [Formula.collectiveMemory, Sat, Nat.zero_le, true_and]
  constructor
  · rintro ⟨k, hvk, hst⟩
    refine ⟨k, hvk, fun l hl χ hχ j _ ↦ ?_⟩
    exact (sat_stable M val η ρ k γ x).mp hst l hl χ hχ j
  · rintro ⟨k, hvk, hst⟩
    refine ⟨k, hvk, (sat_stable M val η ρ k γ x).mpr fun l hl χ hχ j ↦
      hst l hl χ hχ j (Finset.mem_univ j)⟩

/-- Section 3.1 (`main.tex:770–771`): `◇ □ (∀ x · ¬ γ @ x)` characterizes collective amnesia
(eventually no agent ever emits signal `γ` again). -/
theorem sat_collectiveAmnesia (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (γ : Γ) (x : V) :
    Sat M val η ρ 0 (.collectiveAmnesia γ x) ↔
      ∃ k : ℕ, ρ.validIdx k ∧
        ∀ l : ℕ, k ≤ l → ∀ χ : Config N Q, ρ.stateAt l = some χ →
          ∀ j : N, M.signal (χ j) ≠ γ := by
  simp only [Formula.collectiveAmnesia, Sat, Nat.zero_le, true_and]
  constructor
  · rintro ⟨k, hvk, hbox⟩
    refine ⟨k, hvk, fun l hl χ hχ j ↦ ?_⟩
    have hv : ρ.validIdx l := MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some hχ
    have hall := (sat_alwaysFuture ..).mp hbox l hl hv
    have hj := (sat_forallAgent ..).mp hall j
    simpa [Sat, Term.eval, hχ] using hj
  · rintro ⟨k, hvk, hno⟩
    refine ⟨k, hvk, (sat_alwaysFuture ..).mpr fun l hl hv ↦ ?_⟩
    rcases (MemorySystem.MaximalHistory.validIdx_iff_exists_stateAt ρ l).mp hv with ⟨χ, hχ⟩
    rw [sat_forallAgent]
    intro j
    simpa [Sat, Term.eval, hχ] using hno l hl χ hχ j

/-! ### Additional Section 3.1 examples (`main.tex:737–766`) -/

/-- Section 3.1 (`main.tex:738–740`): specifying an exact `(c₁, c₂)` distribution of signals
`γ₁, γ₂`. -/
def exampleExactDist (γ₁ γ₂ : Γ) (c₁ c₂ : ℕ) (x : V) : Formula N Γ P V :=
  .and (.count x (.sig γ₁ (.var x)) .eq c₁) (.count x (.sig γ₂ (.var x)) .eq c₂)

/-- `exampleExactDist` characterizes configurations having exactly `c₁` agents signalling `γ₁`
and `c₂` agents signalling `γ₂`. -/
theorem sat_exampleExactDist (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (k : ℕ) (χ : Config N Q)
    (hχ : ρ.stateAt k = some χ) (γ₁ γ₂ : Γ) (c₁ c₂ : ℕ) (x : V) :
    Sat M val η ρ k (exampleExactDist γ₁ γ₂ c₁ c₂ x) ↔
      (Finset.univ.filter fun j : N ↦ M.signal (χ j) = γ₁).card = c₁ ∧
      (Finset.univ.filter fun j : N ↦ M.signal (χ j) = γ₂).card = c₂ := by
  classical
  simp [exampleExactDist, sat_and, Sat, Term.eval, CmpOp.eval, hχ]

/-- Section 3.1 (`main.tex:759–761`): agent `i` alternates between signals `γ_a` and `γ_b`. -/
def exampleAlternating (γa γb : Γ) (i : N) : Formula N Γ P V :=
  .alwaysFuture
    (.and (.imp (.prev (.sig γa (.agent i))) (.sig γb (.agent i)))
          (.imp (.prev (.sig γb (.agent i))) (.sig γa (.agent i))))

/-- Semantic characterization of `exampleAlternating` at instant `0`. -/
theorem sat_exampleAlternating (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (γa γb : Γ) (i : N) :
    Sat M val η ρ 0 (exampleAlternating γa γb i) ↔
      ∀ t : ℕ, ∀ χ₁ χ₂ : Config N Q,
        ρ.stateAt t = some χ₁ → ρ.stateAt (t + 1) = some χ₂ →
        (M.signal (χ₁ i) = γa → M.signal (χ₂ i) = γb) ∧
        (M.signal (χ₁ i) = γb → M.signal (χ₂ i) = γa) := by
  rw [exampleAlternating, sat_alwaysFuture]
  constructor
  · intro h t χ₁ χ₂ h1 h2
    have hv2 : ρ.validIdx (t + 1) := MemorySystem.MaximalHistory.validIdx_of_stateAt_eq_some h2
    have hstep := h (t + 1) (Nat.zero_le _) hv2
    rw [sat_and, sat_imp, sat_imp] at hstep
    constructor
    · intro ha
      have := hstep.1 ⟨Nat.succ_pos t, by simpa [Sat, Term.eval, h1] using ha⟩
      simpa [Sat, Term.eval, h2] using this
    · intro hb
      have := hstep.2 ⟨Nat.succ_pos t, by simpa [Sat, Term.eval, h1] using hb⟩
      simpa [Sat, Term.eval, h2] using this
  · intro h l _ hvl
    rw [sat_and, sat_imp, sat_imp]
    rcases Option.isSome_iff_exists.mp hvl with ⟨χ₂, h2⟩
    constructor
    · rintro ⟨hlpos, hprev⟩
      cases l with
      | zero => omega
      | succ t =>
        have hvt : ρ.validIdx t := ρ.validIdx_of_le (Nat.le_succ t) hvl
        rcases Option.isSome_iff_exists.mp hvt with ⟨χ₁, h1⟩
        have ha : M.signal (χ₁ i) = γa := by simpa [Sat, Term.eval, h1] using hprev
        simpa [Sat, Term.eval, h2] using (h t χ₁ χ₂ h1 h2).1 ha
    · rintro ⟨hlpos, hprev⟩
      cases l with
      | zero => omega
      | succ t =>
        have hvt : ρ.validIdx t := ρ.validIdx_of_le (Nat.le_succ t) hvl
        rcases Option.isSome_iff_exists.mp hvt with ⟨χ₁, h1⟩
        have hb : M.signal (χ₁ i) = γb := by simpa [Sat, Term.eval, h1] using hprev
        simpa [Sat, Term.eval, h2] using (h t χ₁ χ₂ h1 h2).2 hb

/-- Section 3.1 (`main.tex:763–765`): if more than `k` agents in neighbourhood `I` previously
signalled `γa`, then `i` signals `γa`. -/
def examplePrevThreshold (γa : Γ) (I : Finset N) (i : N) (k : ℕ) (x : V) : Formula N Γ P V :=
  .imp (.and (.mem (.agent i) I)
             (.count x (.and (.mem (.var x) I) (.prev (.sig γa (.var x)))) .gt k))
       (.sig γa (.agent i))

/-- Semantic characterization of `examplePrevThreshold` at instant `t + 1`. -/
theorem sat_examplePrevThreshold (M : MemorySystem N Γ Q) (val : Q → P → Prop)
    (η : V → N) (ρ : M.MaximalHistory) (t : ℕ) (χ₁ χ₂ : Config N Q)
    (h1 : ρ.stateAt t = some χ₁) (h2 : ρ.stateAt (t + 1) = some χ₂)
    (γa : Γ) (I : Finset N) (i : N) (k : ℕ) (x : V) :
    Sat M val η ρ (t + 1) (examplePrevThreshold γa I i k x) ↔
      (i ∈ I ∧ k < (I.filter fun j : N ↦ M.signal (χ₁ j) = γa).card →
        M.signal (χ₂ i) = γa) := by
  classical
  simp only [examplePrevThreshold, sat_imp, sat_and, Sat, Term.eval, Nat.add_sub_cancel, h1, h2,
    CmpOp.eval, Nat.succ_pos, true_and, Function.update_self]
  have hfilt : (Finset.univ.filter fun j : N ↦ j ∈ I ∧ M.signal (χ₁ j) = γa) =
      I.filter (fun j : N ↦ M.signal (χ₁ j) = γa) := by
    ext j; simp
  rw [hfilt]

end Semantics

end Papers.arxiv_2106_11505
