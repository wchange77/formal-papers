module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Montesi, Marco Peressotti,
   Alexandre Rademaker, "Hennessy-Milner Logic in CSLib, the Lean Computer Science Library",
   arXiv:2602.15409, https://arxiv.org/abs/2602.15409. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Hennessy-Milner Logic: Syntax, Satisfaction, Denotation, and Theories

Formalizes Section 3 of Fabrizio Montesi, Marco Peressotti, and Alexandre Rademaker,
*Hennessy-Milner Logic in CSLib, the Lean Computer Science Library* (`arXiv:2602.15409`), built
directly on CSLib's canonical labelled transition system API (`Cslib.LTS`, `Cslib.LTS.image`,
`Cslib.LTS.ImageFinite`).

## Main definitions

- `Papers.arxiv_2602_15409.Proposition`: universe-polymorphic negation-free HML syntax
  (`main.tex:155-170`).
- `Papers.arxiv_2602_15409.Proposition.neg`: syntactic De Morgan negation (`main.tex:177-180`).
- `Papers.arxiv_2602_15409.Proposition.conjunction`: finite conjunction over a list of
  propositions (`main.tex:341`).
- `Papers.arxiv_2602_15409.Satisfies`: inductive satisfaction relation $s \models \varphi$
  (`main.tex:185-205`).
- `Papers.arxiv_2602_15409.Proposition.denotation`: compositional denotational semantics
  $\llbracket \varphi \rrbracket$ (`main.tex:218-236`).
- `Papers.arxiv_2602_15409.theory` and `Papers.arxiv_2602_15409.TheoryEq`: state theories
  and theory equivalence (`main.tex:242-256`).

## Main results

- `Papers.arxiv_2602_15409.neg_satisfies`: correctness of syntactic negation (`main.tex:212`).
- `Papers.arxiv_2602_15409.not_theoryEq_satisfies`: existence of a distinguishing proposition
  for non-theory-equivalent states (`main.tex:260-262`).
-/

public section

namespace Papers.arxiv_2602_15409

universe u v

/-! ### Propositions and syntactic operations -/

/-- Universe-polymorphic syntax of negation-free Hennessy-Milner Logic (HML) propositions
over a type of transition labels `Label` (`main.tex:155-170`). -/
inductive Proposition (Label : Type u) : Type u where
  /-- Logical truth (`true`). -/
  | true
  /-- Logical falsehood (`false`). -/
  | false
  /-- Conjunction (`φ₁ ∧ φ₂`). -/
  | and (φ₁ φ₂ : Proposition Label)
  /-- Disjunction (`φ₁ ∨ φ₂`). -/
  | or (φ₁ φ₂ : Proposition Label)
  /-- Possibility / diamond modality (`⟨μ⟩φ`). -/
  | diamond (μ : Label) (φ : Proposition Label)
  /-- Necessity / box modality (`[μ]φ`). -/
  | box (μ : Label) (φ : Proposition Label)
deriving DecidableEq

namespace Proposition

/-- Syntactic De Morgan negation transforming a negation-free HML proposition into its logical
dual (`main.tex:177-180`). -/
def neg {Label : Type u} : Proposition Label → Proposition Label
  | .true => .false
  | .false => .true
  | .and φ₁ φ₂ => .or φ₁.neg φ₂.neg
  | .or φ₁ φ₂ => .and φ₁.neg φ₂.neg
  | .diamond μ φ => .box μ φ.neg
  | .box μ φ => .diamond μ φ.neg

/-- Negation of `true` is `false`. -/
@[simp]
theorem neg_true {Label : Type u} : (Proposition.true : Proposition Label).neg = .false := by rfl

/-- Negation of `false` is `true`. -/
@[simp]
theorem neg_false {Label : Type u} : (Proposition.false : Proposition Label).neg = .true := by rfl

/-- Negation distributes over conjunction by De Morgan duality. -/
@[simp]
theorem neg_and {Label : Type u} (φ₁ φ₂ : Proposition Label) :
    (Proposition.and φ₁ φ₂).neg = .or φ₁.neg φ₂.neg := by rfl

/-- Negation distributes over disjunction by De Morgan duality. -/
@[simp]
theorem neg_or {Label : Type u} (φ₁ φ₂ : Proposition Label) :
    (Proposition.or φ₁ φ₂).neg = .and φ₁.neg φ₂.neg := by rfl

/-- Negation dualizes the diamond modality into the box modality. -/
@[simp]
theorem neg_diamond {Label : Type u} (μ : Label) (φ : Proposition Label) :
    (Proposition.diamond μ φ).neg = .box μ φ.neg := by rfl

/-- Negation dualizes the box modality into the diamond modality. -/
@[simp]
theorem neg_box {Label : Type u} (μ : Label) (φ : Proposition Label) :
    (Proposition.box μ φ).neg = .diamond μ φ.neg := by rfl

/-- Syntactic negation is an involution: `φ.neg.neg = φ`. -/
@[simp]
theorem neg_neg {Label : Type u} (φ : Proposition Label) : φ.neg.neg = φ := by
  induction φ with
  | true => simp only [neg_true, neg_false]
  | false => simp only [neg_false, neg_true]
  | and φ₁ φ₂ ih₁ ih₂ => simp only [neg_and, neg_or, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ => simp only [neg_or, neg_and, ih₁, ih₂]
  | diamond μ φ ih => simp only [neg_diamond, neg_box, ih]
  | box μ φ ih => simp only [neg_box, neg_diamond, ih]

/-- Syntactic negation is involutive as a function on `Proposition Label`. -/
theorem neg_involutive {Label : Type u} : Function.Involutive (neg (Label := Label)) :=
  neg_neg

/-- Finite conjunction `⋀ φs` of a list of HML propositions, used in the proof of the
Hennessy-Milner theorem (`main.tex:341`). -/
def conjunction {Label : Type u} : List (Proposition Label) → Proposition Label
  | [] => .true
  | φ :: φs => .and φ (conjunction φs)

/-- The empty conjunction is `true`. -/
@[simp]
theorem conjunction_nil {Label : Type u} :
    (conjunction ([] : List (Proposition Label))) = .true := by rfl

/-- Conjunction over a cons list unfolds to binary `and`. -/
@[simp]
theorem conjunction_cons {Label : Type u} (φ : Proposition Label) (φs : List (Proposition Label)) :
    conjunction (φ :: φs) = .and φ (conjunction φs) := by rfl

end Proposition

/-! ### Satisfaction relation -/

/-- Inductive satisfaction relation `Satisfies lts s φ` (`s ⊨ φ`) for HML propositions over a
labelled transition system `lts` (`main.tex:185-205`). There is no constructor for `.false`. -/
inductive Satisfies {State : Type u} {Label : Type v} (lts : Cslib.LTS State Label) :
    State → Proposition Label → Prop where
  /-- Every state satisfies `true`. -/
  | true {s : State} : Satisfies lts s .true
  /-- A state satisfies `φ₁ ∧ φ₂` if it satisfies both `φ₁` and `φ₂`. -/
  | and {s : State} {φ₁ φ₂ : Proposition Label} :
      Satisfies lts s φ₁ → Satisfies lts s φ₂ → Satisfies lts s (.and φ₁ φ₂)
  /-- A state satisfies `φ₁ ∨ φ₂` if it satisfies `φ₁`. -/
  | or₁ {s : State} {φ₁ φ₂ : Proposition Label} :
      Satisfies lts s φ₁ → Satisfies lts s (.or φ₁ φ₂)
  /-- A state satisfies `φ₁ ∨ φ₂` if it satisfies `φ₂`. -/
  | or₂ {s : State} {φ₁ φ₂ : Proposition Label} :
      Satisfies lts s φ₂ → Satisfies lts s (.or φ₁ φ₂)
  /-- A state satisfies `⟨μ⟩φ` if it has a `μ`-derivative satisfying `φ`. -/
  | diamond {s s' : State} {μ : Label} {φ : Proposition Label} :
      lts.Tr s μ s' → Satisfies lts s' φ → Satisfies lts s (.diamond μ φ)
  /-- A state satisfies `[μ]φ` if every `μ`-derivative satisfies `φ`. -/
  | box {s : State} {μ : Label} {φ : Proposition Label} :
      (∀ s', lts.Tr s μ s' → Satisfies lts s' φ) → Satisfies lts s (.box μ φ)

section SatisfactionAPI

variable {State : Type u} {Label : Type v} {lts : Cslib.LTS State Label}

/-- Every state satisfies `.true`. -/
@[simp]
theorem satisfies_true {s : State} : Satisfies lts s .true :=
  Satisfies.true

/-- No state satisfies `.false`. -/
@[simp]
theorem not_satisfies_false {s : State} : ¬Satisfies lts s .false := by
  intro h
  cases h

/-- Inversion characterization for conjunction satisfaction. -/
theorem satisfies_and_iff {s : State} {φ₁ φ₂ : Proposition Label} :
    Satisfies lts s (.and φ₁ φ₂) ↔ Satisfies lts s φ₁ ∧ Satisfies lts s φ₂ := by
  constructor
  · intro h
    cases h with
    | and h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact Satisfies.and h₁ h₂

/-- Inversion characterization for disjunction satisfaction. -/
theorem satisfies_or_iff {s : State} {φ₁ φ₂ : Proposition Label} :
    Satisfies lts s (.or φ₁ φ₂) ↔ Satisfies lts s φ₁ ∨ Satisfies lts s φ₂ := by
  constructor
  · intro h
    cases h with
    | or₁ h₁ => exact Or.inl h₁
    | or₂ h₂ => exact Or.inr h₂
  · rintro (h₁ | h₂)
    · exact Satisfies.or₁ h₁
    · exact Satisfies.or₂ h₂

/-- Inversion characterization for diamond modality satisfaction. -/
theorem satisfies_diamond_iff {s : State} {μ : Label} {φ : Proposition Label} :
    Satisfies lts s (.diamond μ φ) ↔ ∃ s', lts.Tr s μ s' ∧ Satisfies lts s' φ := by
  constructor
  · intro h
    cases h with
    | diamond htr hs' => exact ⟨_, htr, hs'⟩
  · rintro ⟨s', htr, hs'⟩
    exact Satisfies.diamond htr hs'

/-- Inversion characterization for box modality satisfaction. -/
theorem satisfies_box_iff {s : State} {μ : Label} {φ : Proposition Label} :
    Satisfies lts s (.box μ φ) ↔ ∀ s', lts.Tr s μ s' → Satisfies lts s' φ := by
  constructor
  · intro h
    cases h with
    | box hbox => exact hbox
  · exact Satisfies.box

/-- A state satisfies a finite conjunction `Proposition.conjunction φs` iff it satisfies every
proposition in `φs`. -/
theorem satisfies_conjunction_iff {s : State} {φs : List (Proposition Label)} :
    Satisfies lts s (.conjunction φs) ↔ ∀ φ ∈ φs, Satisfies lts s φ := by
  induction φs with
  | nil => simp only [Proposition.conjunction_nil, satisfies_true, List.not_mem_nil, false_implies,
      implies_true]
  | cons φ φs ih =>
    simp only [Proposition.conjunction_cons, satisfies_and_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- Correctness of syntactic negation: a state fails to satisfy `φ.neg` iff it satisfies `φ`
(`main.tex:212`). -/
theorem neg_satisfies {s : State} {φ : Proposition Label} :
    ¬Satisfies lts s φ.neg ↔ Satisfies lts s φ := by
  classical
  induction φ generalizing s with
  | true => simp only [Proposition.neg_true, not_satisfies_false, not_false_eq_true, satisfies_true]
  | false => simp only [Proposition.neg_false, satisfies_true, not_true_eq_false,
      not_satisfies_false]
  | and φ₁ φ₂ ih₁ ih₂ =>
    rw [Proposition.neg_and, satisfies_or_iff, satisfies_and_iff, not_or, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    rw [Proposition.neg_or, satisfies_and_iff, satisfies_or_iff, not_and_or, ih₁, ih₂]
  | diamond μ φ ih =>
    rw [Proposition.neg_diamond, satisfies_box_iff, satisfies_diamond_iff]
    push Not
    exact exists_congr fun s' ↦ and_congr_right fun _ ↦ ih
  | box μ φ ih =>
    rw [Proposition.neg_box, satisfies_diamond_iff, satisfies_box_iff]
    push Not
    exact forall_congr' fun s' ↦ imp_congr_right fun _ ↦ ih

/-- Equivalent polarity of `neg_satisfies`: a state satisfies `φ.neg` iff it does not satisfy `φ`.
-/
theorem satisfies_neg_iff {s : State} {φ : Proposition Label} :
    Satisfies lts s φ.neg ↔ ¬Satisfies lts s φ := by
  rw [← neg_satisfies, Proposition.neg_neg]

end SatisfactionAPI

/-! ### Denotational semantics -/

namespace Proposition

/-- Compositional denotational semantics mapping an HML proposition `φ` to the set of states of
`lts` satisfying it (`main.tex:218-236`). -/
def denotation {State : Type u} {Label : Type v}
    (φ : Proposition Label) (lts : Cslib.LTS State Label) : Set State :=
  match φ with
  | .true => Set.univ
  | .false => ∅
  | .and φ₁ φ₂ => φ₁.denotation lts ∩ φ₂.denotation lts
  | .or φ₁ φ₂ => φ₁.denotation lts ∪ φ₂.denotation lts
  | .diamond μ φ => { s | ∃ s', lts.Tr s μ s' ∧ s' ∈ φ.denotation lts }
  | .box μ φ => { s | ∀ s', lts.Tr s μ s' → s' ∈ φ.denotation lts }

section DenotationAPI

variable {State : Type u} {Label : Type v} {lts : Cslib.LTS State Label}

/-- Denotation of `true` is `Set.univ`. -/
@[simp]
theorem denotation_true :
    (Proposition.true : Proposition Label).denotation lts = Set.univ := by rfl

/-- Denotation of `false` is `∅`. -/
@[simp]
theorem denotation_false :
    (Proposition.false : Proposition Label).denotation lts = ∅ := by rfl

/-- Denotation of a conjunction is the intersection of denotations. -/
@[simp]
theorem denotation_and (φ₁ φ₂ : Proposition Label) :
    (Proposition.and φ₁ φ₂).denotation lts = φ₁.denotation lts ∩ φ₂.denotation lts := by rfl

/-- Denotation of a disjunction is the union of denotations. -/
@[simp]
theorem denotation_or (φ₁ φ₂ : Proposition Label) :
    (Proposition.or φ₁ φ₂).denotation lts = φ₁.denotation lts ∪ φ₂.denotation lts := by rfl

/-- Denotation of a diamond proposition is the existential preimage under `lts.Tr`. -/
@[simp]
theorem denotation_diamond (μ : Label) (φ : Proposition Label) :
    (Proposition.diamond μ φ).denotation lts =
      { s | ∃ s', lts.Tr s μ s' ∧ s' ∈ φ.denotation lts } := by rfl

/-- Denotation of a box proposition is the universal preimage under `lts.Tr`. -/
@[simp]
theorem denotation_box (μ : Label) (φ : Proposition Label) :
    (Proposition.box μ φ).denotation lts =
      { s | ∀ s', lts.Tr s μ s' → s' ∈ φ.denotation lts } := by rfl

end DenotationAPI

end Proposition

/-! ### Theories and theory equivalence -/

/-- The HML theory of a state `s` in `lts`: the set of all HML propositions satisfied by `s`
(`main.tex:242-253`). -/
def theory {State : Type u} {Label : Type v}
    (lts : Cslib.LTS State Label) (s : State) : Set (Proposition Label) :=
  { φ | Satisfies lts s φ }

/-- Two states are theory equivalent under `lts` if they have identical HML theories
(`main.tex:247-255`). -/
def TheoryEq {State : Type u} {Label : Type v}
    (lts : Cslib.LTS State Label) (s₁ s₂ : State) : Prop :=
  theory lts s₁ = theory lts s₂

section TheoryAPI

variable {State : Type u} {Label : Type v} {lts : Cslib.LTS State Label}

/-- Membership in `theory lts s` is satisfaction in `lts`. -/
@[simp]
theorem mem_theory_iff {s : State} {φ : Proposition Label} :
    φ ∈ theory lts s ↔ Satisfies lts s φ := by rfl

/-- Characterization of `TheoryEq` as equality of state theories. -/
theorem theoryEq_iff_theory_eq {s₁ s₂ : State} :
    TheoryEq lts s₁ s₂ ↔ theory lts s₁ = theory lts s₂ := by rfl

/-- Pointwise satisfaction characterization of theory equivalence. -/
theorem theoryEq_iff {s₁ s₂ : State} :
    TheoryEq lts s₁ s₂ ↔ ∀ φ, Satisfies lts s₁ φ ↔ Satisfies lts s₂ φ := by
  rw [theoryEq_iff_theory_eq, Set.ext_iff]
  rfl

/-- Theory equivalence is reflexive. -/
theorem TheoryEq.refl (s : State) : TheoryEq lts s s := by rfl

/-- Theory equivalence is symmetric. -/
theorem TheoryEq.symm {s₁ s₂ : State} (h : TheoryEq lts s₁ s₂) : TheoryEq lts s₂ s₁ :=
  Eq.symm h

/-- Theory equivalence is transitive. -/
theorem TheoryEq.trans {s₁ s₂ s₃ : State}
    (h₁ : TheoryEq lts s₁ s₂) (h₂ : TheoryEq lts s₂ s₃) : TheoryEq lts s₁ s₃ :=
  Eq.trans h₁ h₂

/-- `TheoryEq lts` is an equivalence relation on states. -/
theorem theoryEq_equivalence (lts : Cslib.LTS State Label) : Equivalence (TheoryEq lts) where
  refl := TheoryEq.refl
  symm := TheoryEq.symm
  trans := TheoryEq.trans

/-- Theory-equivalent states satisfy the same HML propositions. -/
theorem TheoryEq.satisfies {s₁ s₂ : State} {φ : Proposition Label}
    (h : TheoryEq lts s₁ s₂) (hs : Satisfies lts s₁ φ) : Satisfies lts s₂ φ :=
  (theoryEq_iff.mp h φ).mp hs

/-- Any two states that are not theory equivalent admit a distinguishing HML proposition
satisfied by the first and falsified by the second (`main.tex:260-262`). -/
theorem not_theoryEq_satisfies {s₁ s₂ : State} (h : ¬TheoryEq lts s₁ s₂) :
    ∃ φ : Proposition Label, Satisfies lts s₁ φ ∧ ¬Satisfies lts s₂ φ := by
  classical
  rw [theoryEq_iff] at h
  push Not at h
  obtain ⟨φ, ⟨hs₁, hns₂⟩ | ⟨hns₁, hs₂⟩⟩ := h
  · exact ⟨φ, hs₁, hns₂⟩
  · exact ⟨φ.neg, satisfies_neg_iff.mpr hns₁, fun hneg ↦ (satisfies_neg_iff.mp hneg) hs₂⟩

end TheoryAPI

end Papers.arxiv_2602_15409

end
