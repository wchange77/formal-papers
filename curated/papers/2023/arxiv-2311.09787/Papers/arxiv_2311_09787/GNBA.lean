module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Belardinelli, Angelo Ferrando,
   Vadim Malvone, "3vLTL: A Tool to Generate Automata for Three-valued LTL", arXiv:2311.09787,
   https://arxiv.org/abs/2311.09787, DOI: https://doi.org/10.4204/EPTCS.395.13. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2311_09787.LTL
import Cslib.Foundations.Data.OmegaSequence.InfOcc
import Mathlib.Data.Fintype.Powerset

/-!
# Generalized Non-deterministic Büchi Automata and the 3vLTL Construction

This module formalizes Definition 4 (`GNBA`, `main.tex:335-364`), Definition 5
(`Closure and Elementarity`, `main.tex:380-432`), and Definition 6 (`Automaton A_{ψ,v}`,
`main.tex:445-502`) of Belardinelli, Ferrando, and Malvone,
*3vLTL: A Tool to Generate Automata for Three-valued LTL* (`arXiv:2311.09787`, `main.tex`).

## Main definitions

- `GNBA`: generalized non-deterministic Büchi automaton extending `Cslib.Automata.NA`, with
  `GNBA.IsAcceptingRun` and a `Cslib.Automata.ωAcceptor` instance.
- `IsConsistent`, `IsLocallyConsistent`, `IsElementary`, `ElementarySet`: propositional
  consistency, local consistency for `U`, and elementary subsets of `cl(ψ)` with a computable
  `Fintype` instance.
- `StepRel`, `startStates`, `acceptSetFor`, `acceptSetsOf`, `gnba`, `literalGNBA`: the
  automaton `A_{ψ, v}` of Definition 6, in both its literal transition-guard form (`A = B ∩ Lit`,
  `literalGNBA`) and its repaired form for arbitrary atom alphabets `AP` (`gnba`).
- `IsLiteralConsistent`: literal reading of Definition 5 clause (iv) (`main.tex:388,401`).

## Main results

- `GNBA.isAcceptingRun_iff_frequently`: for finite state spaces, `Inf(ρ) ∩ F ≠ ∅` is equivalent
  to visiting `F` infinitely often.
- `literalConsistent_counterexample`: under the literal quantifier of `main.tex:388,401`, the
  state `B₂ = {a}` of Example 1 (`ψ = X a`) would fail consistency.
- `gnba_eq_literalGNBA_of_atoms_univ`: `gnba ψ v = literalGNBA ψ v` whenever every atom of `AP`
  occurs in `ψ`.
- `literalGNBA_counterexample`: when `AP` contains an atom outside `ψ`, the literal transition
  guard `A = B ∩ Lit` (`main.tex:468`) causes `L(A_{ψ, v}) ≠ Paths(ψ, v)`.
-/

public section

namespace Papers.arxiv_2311_09787

open Cslib Cslib.Automata Cslib.Logic Filter

universe u v

/-! ### Definition 4: Generalized Non-deterministic Büchi Automaton (`main.tex:335-364`) -/

/-- A Generalized Non-deterministic Büchi Automaton `A = ⟨Q, Q₀, Σ, π, ℱ⟩` (`main.tex:335-352`),
extending `Cslib.Automata.NA` with a family `acceptSets` of acceptance sets `ℱ ⊆ 2^Q`. -/
@[ext]
structure GNBA (State : Type u) (Symbol : Type v) extends NA State Symbol where
  /-- The (possibly empty) family `ℱ` of acceptance sets. -/
  acceptSets : Set (Set State)

namespace GNBA

variable {State : Type u} {Symbol : Type v}

/-- An infinite run `ρ ∈ Q^ω` on `w ∈ Σ^ω` is accepting in a GNBA `A` iff it starts in `Q₀`,
respects the transition relation, and satisfies `Inf(ρ) ∩ F ≠ ∅` for every `F ∈ ℱ`
(`main.tex:355-363`). -/
def IsAcceptingRun (A : GNBA State Symbol) (w : ωSequence Symbol) (ρ : ωSequence State) : Prop :=
  A.Run w ρ ∧ ∀ F ∈ A.acceptSets, (ρ.infOcc ∩ F).Nonempty

/-- Semantic characterization of accepting GNBA runs. -/
theorem isAcceptingRun_iff {A : GNBA State Symbol} {w : ωSequence Symbol}
    {ρ : ωSequence State} :
    A.IsAcceptingRun w ρ ↔ A.Run w ρ ∧ ∀ F ∈ A.acceptSets, (ρ.infOcc ∩ F).Nonempty := by
  rfl

/-- `GNBA` is an `ω`-acceptor in the sense of `Cslib.Automata.ωAcceptor` (`main.tex:361-363`). -/
instance instOmegaAcceptor : ωAcceptor (GNBA State Symbol) Symbol where
  Accepts A w := ∃ ρ : ωSequence State, A.IsAcceptingRun w ρ

/-- Membership in the accepted `ω`-language `L(A)` of a GNBA `A`. -/
theorem mem_language_iff {A : GNBA State Symbol} {w : ωSequence Symbol} :
    w ∈ ωAcceptor.language A ↔ ∃ ρ : ωSequence State, A.IsAcceptingRun w ρ := by
  rfl

/-- On a finite state space `Q`, `Inf(ρ) ∩ F ≠ ∅` is equivalent to visiting `F` infinitely often
(`main.tex:357-359`). -/
theorem infOcc_inter_nonempty_iff_frequently [Finite State]
    {ρ : ωSequence State} {F : Set State} :
    (ρ.infOcc ∩ F).Nonempty ↔ ∃ᶠ i in atTop, ρ i ∈ F := by
  rw [ωSequence.frequently_in_finite_type]
  constructor
  · rintro ⟨q, hinf, hF⟩
    exact ⟨q, hF, hinf⟩
  · rintro ⟨q, hF, hinf⟩
    exact ⟨q, hinf, hF⟩

/-- On a finite state space, a GNBA run is accepting iff it visits every `F ∈ ℱ` infinitely
often. -/
theorem isAcceptingRun_iff_frequently [Finite State]
    {A : GNBA State Symbol} {w : ωSequence Symbol} {ρ : ωSequence State} :
    A.IsAcceptingRun w ρ ↔ A.Run w ρ ∧ ∀ F ∈ A.acceptSets, ∃ᶠ i in atTop, ρ i ∈ F := by
  simp only [isAcceptingRun_iff, infOcc_inter_nonempty_iff_frequently]

end GNBA

/-! ### Definition 5: Consistency, Local Consistency, and Elementarity (`main.tex:380-432`) -/

section Elementarity

variable {AP : Type u} [DecidableEq AP]

/-- Propositional consistency of `B ⊆ cl(ψ)` (`consistent`, `main.tex:385-401`), with clause (iv)
quantified over double negations `¬¬φ ∈ cl(ψ)`. -/
structure IsConsistent (ψ : Formula AP) (B : Finset (Formula AP)) : Prop where
  /-- (i) `ψ₁ ∧ ψ₂ ∈ B ↔ ψ₁ ∈ B ∧ ψ₂ ∈ B` for `ψ₁ ∧ ψ₂ ∈ cl(ψ)`. -/
  and_mem : ∀ φ₁ φ₂, .and φ₁ φ₂ ∈ ψ.closure → (.and φ₁ φ₂ ∈ B ↔ φ₁ ∈ B ∧ φ₂ ∈ B)
  /-- (ii) `¬(ψ₁ ∧ ψ₂) ∈ B ↔ ¬ψ₁ ∈ B ∨ ¬ψ₂ ∈ B` for `ψ₁ ∧ ψ₂ ∈ cl(ψ)`. -/
  neg_and_mem : ∀ φ₁ φ₂, .and φ₁ φ₂ ∈ ψ.closure →
    (.neg (.and φ₁ φ₂) ∈ B ↔ .neg φ₁ ∈ B ∨ .neg φ₂ ∈ B)
  /-- (iii) `φ ∈ B → ¬φ ∉ B` for `¬φ ∈ cl(ψ)`. -/
  not_both : ∀ φ, .neg φ ∈ ψ.closure → φ ∈ B → .neg φ ∉ B
  /-- (iv) `¬¬φ ∈ B ↔ φ ∈ B` for `¬¬φ ∈ cl(ψ)`. -/
  neg_neg_mem : ∀ φ, .neg (.neg φ) ∈ ψ.closure → (.neg (.neg φ) ∈ B ↔ φ ∈ B)

/-- Local consistency of `B ⊆ cl(ψ)` with respect to the until operator
(`locallyconsistent`, `main.tex:410-423`). -/
structure IsLocallyConsistent (ψ : Formula AP) (B : Finset (Formula AP)) : Prop where
  /-- (i) `ψ₂ ∈ B → ψ₁ U ψ₂ ∈ B`. -/
  until_of_right : ∀ φ₁ φ₂, .until φ₁ φ₂ ∈ ψ.closure → φ₂ ∈ B → .until φ₁ φ₂ ∈ B
  /-- (ii) `¬(ψ₁ U ψ₂) ∈ B → ¬ψ₂ ∈ B`. -/
  neg_right_of_neg_until : ∀ φ₁ φ₂, .until φ₁ φ₂ ∈ ψ.closure →
    .neg (.until φ₁ φ₂) ∈ B → .neg φ₂ ∈ B
  /-- (iii) `ψ₁ U ψ₂ ∈ B ∧ ψ₂ ∉ B → ψ₁ ∈ B`. -/
  left_of_until : ∀ φ₁ φ₂, .until φ₁ φ₂ ∈ ψ.closure →
    .until φ₁ φ₂ ∈ B → φ₂ ∉ B → φ₁ ∈ B
  /-- (iv) `¬ψ₁ ∈ B ∧ ¬ψ₂ ∈ B → ¬(ψ₁ U ψ₂) ∈ B`. -/
  neg_until_of_neg_both : ∀ φ₁ φ₂, .until φ₁ φ₂ ∈ ψ.closure →
    .neg φ₁ ∈ B → .neg φ₂ ∈ B → .neg (.until φ₁ φ₂) ∈ B

/-- A subset `B ⊆ cl(ψ)` is elementary iff it is both propositionally consistent and locally
consistent (`main.tex:425-427`). -/
structure IsElementary (ψ : Formula AP) (B : Finset (Formula AP)) : Prop where
  /-- `B ⊆ cl(ψ)`. -/
  subset_closure : B ⊆ ψ.closure
  /-- Propositional consistency. -/
  consistent : IsConsistent ψ B
  /-- Local consistency for `U`. -/
  locallyConsistent : IsLocallyConsistent ψ B

/-- Literal reading of Definition 5 clause (iv) (`main.tex:388,401`), quantifying `¬¬φ ∈ B ↔ φ ∈ B`
over all `¬φ ∈ cl(ψ)` rather than `¬¬φ ∈ cl(ψ)`. -/
structure IsLiteralConsistent (ψ : Formula AP) (B : Finset (Formula AP)) : Prop where
  /-- Clause (i). -/
  and_mem : ∀ φ₁ φ₂, .and φ₁ φ₂ ∈ ψ.closure → (.and φ₁ φ₂ ∈ B ↔ φ₁ ∈ B ∧ φ₂ ∈ B)
  /-- Clause (ii). -/
  neg_and_mem : ∀ φ₁ φ₂, .and φ₁ φ₂ ∈ ψ.closure →
    (.neg (.and φ₁ φ₂) ∈ B ↔ .neg φ₁ ∈ B ∨ .neg φ₂ ∈ B)
  /-- Clause (iii). -/
  not_both : ∀ φ, .neg φ ∈ ψ.closure → φ ∈ B → .neg φ ∉ B
  /-- Literal clause (iv) quantified over `¬φ ∈ cl(ψ)`. -/
  neg_neg_mem_literal : ∀ φ, .neg φ ∈ ψ.closure → (.neg (.neg φ) ∈ B ↔ φ ∈ B)

/-- Counterexample showing why clause (iv) of Definition 5 (`main.tex:388,401`) must be scoped
to `¬¬φ ∈ cl(ψ)`: for `ψ = X a` and `B₂ = {a}` of Example 1 (`main.tex:521-522`), `B₂` is
elementary, yet `¬a ∈ cl(X a)` while `¬¬a ∉ cl(X a)`, so `B₂` violates the literal quantifier. -/
theorem literalConsistent_counterexample :
    let ψ : Formula Unit := .next (.atom ())
    let B : Finset (Formula Unit) := {.atom ()}
    IsElementary ψ B ∧ ¬ IsLiteralConsistent ψ B := by
  intro ψ B
  have hcl : ∀ φ, φ ∈ ψ.closure ↔
      φ = .atom () ∨ φ = .next (.atom ()) ∨
        φ = .neg (.atom ()) ∨ φ = .neg (.next (.atom ())) := by
    intro φ
    simp only [ψ, Formula.mem_closure_iff, Formula.subformulas_next, Formula.subformulas_atom,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | ⟨χ, rfl | rfl, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨.atom (), Or.inr rfl, rfl⟩
      · exact Or.inr ⟨.next (.atom ()), Or.inl rfl, rfl⟩
  refine ⟨⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro φ hφ
    simp only [B, Finset.mem_singleton] at hφ
    subst hφ
    exact (hcl _).mpr (Or.inl rfl)
  · intro φ₁ φ₂ h
    have := (hcl _).mp h
    rcases this with h | h | h | h <;> cases h
  · intro φ₁ φ₂ h
    have := (hcl _).mp h
    rcases this with h | h | h | h <;> cases h
  · intro φ _ hmem hneg
    simp only [B, Finset.mem_singleton] at hmem hneg
    cases hneg
  · intro φ h
    have := (hcl _).mp h
    rcases this with h | h | h | h <;> cases h
  · intro φ₁ φ₂ h
    have := (hcl _).mp h
    rcases this with h | h | h | h <;> cases h
  · intro φ₁ φ₂ h
    have := (hcl _).mp h
    rcases this with h | h | h | h <;> cases h
  · intro φ₁ φ₂ h
    have := (hcl _).mp h
    rcases this with h | h | h | h <;> cases h
  · intro φ₁ φ₂ h
    have := (hcl _).mp h
    rcases this with h | h | h | h <;> cases h
  · intro hlit
    have hneg_mem : .neg (.atom ()) ∈ ψ.closure :=
      (hcl _).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hiff := hlit.neg_neg_mem_literal (.atom ()) hneg_mem
    have hnn : .neg (.neg (.atom ())) ∈ B := hiff.mpr (Finset.mem_singleton_self _)
    simp only [B, Finset.mem_singleton] at hnn
    cases hnn

/-- Computable decidability of `IsConsistent ψ B`. -/
instance instDecidableIsConsistent (ψ : Formula AP) (B : Finset (Formula AP)) :
    Decidable (IsConsistent ψ B) := by
  have h1 : ∀ φ : Formula AP, Decidable (match φ with
      | Formula.and φ₁ φ₂ =>
          (Formula.and φ₁ φ₂ ∈ B ↔ φ₁ ∈ B ∧ φ₂ ∈ B) ∧
            (Formula.neg (Formula.and φ₁ φ₂) ∈ B ↔ Formula.neg φ₁ ∈ B ∨ Formula.neg φ₂ ∈ B)
      | _ => True) := fun φ => by cases φ <;> dsimp only <;> infer_instance
  have h2 : ∀ φ : Formula AP, Decidable (match φ with
      | Formula.neg χ => χ ∈ B → Formula.neg χ ∉ B
      | _ => True) := fun φ => by cases φ <;> dsimp only <;> infer_instance
  have h3 : ∀ φ : Formula AP, Decidable (match φ with
      | Formula.neg (Formula.neg χ) => Formula.neg (Formula.neg χ) ∈ B ↔ χ ∈ B
      | _ => True) := fun φ => by
    cases φ with
    | neg χ => cases χ <;> dsimp only <;> infer_instance
    | atom _ | and _ _ | next _ | «until» _ _ => dsimp only; infer_instance
  refine decidable_of_iff
    ((∀ φ ∈ ψ.closure,
        match φ with
        | Formula.and φ₁ φ₂ =>
            (Formula.and φ₁ φ₂ ∈ B ↔ φ₁ ∈ B ∧ φ₂ ∈ B) ∧
              (Formula.neg (Formula.and φ₁ φ₂) ∈ B ↔ Formula.neg φ₁ ∈ B ∨ Formula.neg φ₂ ∈ B)
        | _ => True) ∧
      (∀ φ ∈ ψ.closure,
        match φ with
        | Formula.neg χ => χ ∈ B → Formula.neg χ ∉ B
        | _ => True) ∧
      (∀ φ ∈ ψ.closure,
        match φ with
        | Formula.neg (Formula.neg χ) => Formula.neg (Formula.neg χ) ∈ B ↔ χ ∈ B
        | _ => True)) ?_
  constructor
  · rintro ⟨ha, hb, hc⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro φ₁ φ₂ hφ; exact (ha (.and φ₁ φ₂) hφ).1
    · intro φ₁ φ₂ hφ; exact (ha (.and φ₁ φ₂) hφ).2
    · intro φ hφ; exact hb (.neg φ) hφ
    · intro φ hφ; exact hc (.neg (.neg φ)) hφ
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro φ hφ
      cases φ with
      | and φ₁ φ₂ => exact ⟨h.and_mem φ₁ φ₂ hφ, h.neg_and_mem φ₁ φ₂ hφ⟩
      | atom _ | neg _ | next _ | «until» _ _ => trivial
    · intro φ hφ
      cases φ with
      | neg χ => exact h.not_both χ hφ
      | atom _ | and _ _ | next _ | «until» _ _ => trivial
    · intro φ hφ
      cases φ with
      | neg χ =>
        cases χ with
        | neg η => exact h.neg_neg_mem η hφ
        | atom _ | and _ _ | next _ | «until» _ _ => trivial
      | atom _ | and _ _ | next _ | «until» _ _ => trivial

/-- Computable decidability of `IsLocallyConsistent ψ B`. -/
instance instDecidableIsLocallyConsistent (ψ : Formula AP) (B : Finset (Formula AP)) :
    Decidable (IsLocallyConsistent ψ B) := by
  have h1 : ∀ φ : Formula AP, Decidable (match φ with
      | Formula.until φ₁ φ₂ =>
          (φ₂ ∈ B → Formula.until φ₁ φ₂ ∈ B) ∧
          (Formula.neg (Formula.until φ₁ φ₂) ∈ B → Formula.neg φ₂ ∈ B) ∧
          (Formula.until φ₁ φ₂ ∈ B → φ₂ ∉ B → φ₁ ∈ B) ∧
          (Formula.neg φ₁ ∈ B → Formula.neg φ₂ ∈ B → Formula.neg (Formula.until φ₁ φ₂) ∈ B)
      | _ => True) := fun φ => by cases φ <;> dsimp only <;> infer_instance
  refine decidable_of_iff
    (∀ φ ∈ ψ.closure,
      match φ with
      | Formula.until φ₁ φ₂ =>
          (φ₂ ∈ B → Formula.until φ₁ φ₂ ∈ B) ∧
          (Formula.neg (Formula.until φ₁ φ₂) ∈ B → Formula.neg φ₂ ∈ B) ∧
          (Formula.until φ₁ φ₂ ∈ B → φ₂ ∉ B → φ₁ ∈ B) ∧
          (Formula.neg φ₁ ∈ B → Formula.neg φ₂ ∈ B → Formula.neg (Formula.until φ₁ φ₂) ∈ B)
      | _ => True) ?_
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro φ₁ φ₂ hφ; exact (h (.until φ₁ φ₂) hφ).1
    · intro φ₁ φ₂ hφ; exact (h (.until φ₁ φ₂) hφ).2.1
    · intro φ₁ φ₂ hφ; exact (h (.until φ₁ φ₂) hφ).2.2.1
    · intro φ₁ φ₂ hφ; exact (h (.until φ₁ φ₂) hφ).2.2.2
  · intro h φ hφ
    cases φ with
    | «until» φ₁ φ₂ =>
      exact ⟨h.until_of_right φ₁ φ₂ hφ, h.neg_right_of_neg_until φ₁ φ₂ hφ,
        h.left_of_until φ₁ φ₂ hφ, h.neg_until_of_neg_both φ₁ φ₂ hφ⟩
    | atom _ | neg _ | and _ _ | next _ => trivial

/-- Computable decidability of `IsElementary ψ B`. -/
instance instDecidableIsElementary (ψ : Formula AP) (B : Finset (Formula AP)) :
    Decidable (IsElementary ψ B) :=
  decidable_of_iff (B ⊆ ψ.closure ∧ IsConsistent ψ B ∧ IsLocallyConsistent ψ B)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩,
      fun h => ⟨h.subset_closure, h.consistent, h.locallyConsistent⟩⟩

/-- An elementary subset `B ⊆ cl(ψ)` forming a state of the automaton `A_{ψ, v}`
(`main.tex:425-427, 457`). -/
@[ext]
structure ElementarySet (ψ : Formula AP) where
  /-- The underlying finite set of formulas from `cl(ψ)`. -/
  formulas : Finset (Formula AP)
  /-- Proof that `formulas` is elementary with respect to `ψ`. -/
  elementary : IsElementary ψ formulas

namespace ElementarySet

/-- Decidable equality on `ElementarySet ψ` inherited from `Finset (Formula AP)`. -/
instance instDecidableEq (ψ : Formula AP) : DecidableEq (ElementarySet ψ) :=
  fun B₁ B₂ =>
    decidable_of_iff (B₁.formulas = B₂.formulas)
      ⟨fun h => ElementarySet.ext h, fun h => congrArg ElementarySet.formulas h⟩

/-- Equivalence between `ElementarySet ψ` and the filtered powerset of `cl(ψ)`. -/
def equivFilteredPowerset (ψ : Formula AP) :
    { B : Finset (Formula AP) // B ∈ ψ.closure.powerset.filter (IsElementary ψ) } ≃
      ElementarySet ψ where
  toFun B := ⟨B.val, (Finset.mem_filter.mp B.property).2⟩
  invFun B := ⟨B.formulas, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr B.elementary.subset_closure, B.elementary⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `ElementarySet ψ` (so `Q` is finite, matching Def. 4(i)). -/
instance instFintype (ψ : Formula AP) : Fintype (ElementarySet ψ) :=
  Fintype.ofEquiv _ (equivFilteredPowerset ψ)

/-- The set of literals `B ∩ Lit` contained in an elementary set `B` (`main.tex:468`). -/
def literals {ψ : Formula AP} (B : ElementarySet ψ) : Set (Literal AP) :=
  { l | l.toFormula ∈ B.formulas }

theorem mem_literals_iff {ψ : Formula AP} {B : ElementarySet ψ} {l : Literal AP} :
    l ∈ B.literals ↔ l.toFormula ∈ B.formulas := by
  rfl

/-- Every literal occurring in an elementary set belongs to `cl(ψ)`. -/
theorem literals_subset_closure {ψ : Formula AP} (B : ElementarySet ψ) :
    B.literals ⊆ Literal.closureLiterals ψ :=
  fun _ hl => Literal.mem_closureLiterals_iff.mpr (B.elementary.subset_closure hl)

/-- The literals in an elementary set are always consistent (no `q` and `¬q` both appear). -/
theorem literals_consistent {ψ : Formula AP} (B : ElementarySet ψ) :
    ConsistentLitSet B.literals := by
  rw [consistentLitSet_iff]
  intro q ⟨hpos, hneg⟩
  rw [mem_literals_iff, Literal.toFormula_pos] at hpos
  rw [mem_literals_iff, Literal.toFormula_neg] at hneg
  have hcl : .neg (.atom q) ∈ ψ.closure := B.elementary.subset_closure hneg
  exact B.elementary.consistent.not_both (.atom q) hcl hpos hneg

/-- The cardinality of `ElementarySet ψ` is at most `2 ^ |cl(ψ)|`. -/
theorem card_le_two_pow_closure (ψ : Formula AP) :
    Fintype.card (ElementarySet ψ) ≤ 2 ^ ψ.closure.card := by
  have h1 : Fintype.card (ElementarySet ψ) =
      (ψ.closure.powerset.filter (IsElementary ψ)).card := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr (equivFilteredPowerset ψ)).symm
  rw [h1]
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_powerset])

end ElementarySet

end Elementarity

/-! ### Definition 6: The Automaton `A_{ψ, v}` (`aut`, `main.tex:445-502`) -/

section AutomatonConstruction

variable {AP : Type u} [DecidableEq AP]

/-- Initial states `Q₀` of `A_{ψ, v}` (`main.tex:458`):
- `v = tt`: `{B ∈ Q | ψ ∈ B}`
- `v = ff`: `{B ∈ Q | ¬ψ ∈ B}`
- `v = uu`: `{B ∈ Q | ψ ∉ B ∧ ¬ψ ∉ B}` -/
def startStates (ψ : Formula AP) : Kleene.Value → Set (ElementarySet ψ)
  | .true => { B | ψ ∈ B.formulas }
  | .false => { B | .neg ψ ∈ B.formulas }
  | .unknown => { B | ψ ∉ B.formulas ∧ .neg ψ ∉ B.formulas }

@[simp]
theorem mem_startStates_true (ψ : Formula AP) (B : ElementarySet ψ) :
    B ∈ startStates ψ .true ↔ ψ ∈ B.formulas := by rfl

@[simp]
theorem mem_startStates_false (ψ : Formula AP) (B : ElementarySet ψ) :
    B ∈ startStates ψ .false ↔ .neg ψ ∈ B.formulas := by rfl

theorem mem_startStates_unknown (ψ : Formula AP) (B : ElementarySet ψ) :
    B ∈ startStates ψ .unknown ↔ ψ ∉ B.formulas ∧ .neg ψ ∉ B.formulas := by rfl

/-- Temporal transition constraints (i)–(iv) between consecutive elementary sets `B` and `B'`
(`aut`, `main.tex:473-486`). -/
structure StepRel (ψ : Formula AP) (B B' : ElementarySet ψ) : Prop where
  /-- (i) `X φ ∈ B ↔ φ ∈ B'`. -/
  next_mem : ∀ φ, .next φ ∈ ψ.closure → (.next φ ∈ B.formulas ↔ φ ∈ B'.formulas)
  /-- (ii) `¬ X φ ∈ B ↔ ¬φ ∈ B'`. -/
  neg_next_mem : ∀ φ, .next φ ∈ ψ.closure → (.neg (.next φ) ∈ B.formulas ↔ .neg φ ∈ B'.formulas)
  /-- (iii) `ψ₁ U ψ₂ ∈ B ↔ ψ₂ ∈ B ∨ (ψ₁ ∈ B ∧ ψ₁ U ψ₂ ∈ B')`. -/
  until_mem : ∀ φ₁ φ₂, .until φ₁ φ₂ ∈ ψ.closure →
    (.until φ₁ φ₂ ∈ B.formulas ↔
      φ₂ ∈ B.formulas ∨ (φ₁ ∈ B.formulas ∧ .until φ₁ φ₂ ∈ B'.formulas))
  /-- (iv) `¬(ψ₁ U ψ₂) ∈ B ↔ ¬ψ₂ ∈ B ∧ (¬ψ₁ ∈ B ∨ ¬(ψ₁ U ψ₂) ∈ B')`. -/
  neg_until_mem : ∀ φ₁ φ₂, .until φ₁ φ₂ ∈ ψ.closure →
    (.neg (.until φ₁ φ₂) ∈ B.formulas ↔
      .neg φ₂ ∈ B.formulas ∧ (.neg φ₁ ∈ B.formulas ∨ .neg (.until φ₁ φ₂) ∈ B'.formulas))

/-- Acceptance set `F_{ψ₁ U ψ₂}` (`main.tex:499`):
`{B ∈ Q | (ψ₁ U ψ₂ ∈ B → ψ₂ ∈ B) ∧ (¬ψ₂ ∈ B → ¬(ψ₁ U ψ₂) ∈ B)}`. -/
def acceptSetFor (ψ φ₁ φ₂ : Formula AP) : Set (ElementarySet ψ) :=
  { B | (.until φ₁ φ₂ ∈ B.formulas → φ₂ ∈ B.formulas) ∧
    (.neg φ₂ ∈ B.formulas → .neg (.until φ₁ φ₂) ∈ B.formulas) }

theorem mem_acceptSetFor_iff {ψ φ₁ φ₂ : Formula AP} {B : ElementarySet ψ} :
    B ∈ acceptSetFor ψ φ₁ φ₂ ↔
      (.until φ₁ φ₂ ∈ B.formulas → φ₂ ∈ B.formulas) ∧
        (.neg φ₂ ∈ B.formulas → .neg (.until φ₁ φ₂) ∈ B.formulas) := by
  rfl

/-- Family of acceptance sets `ℱ = {F_{ψ₁ U ψ₂} | ψ₁ U ψ₂ ∈ cl(ψ)} ∪ {Q}` (`main.tex:496-499`). -/
def acceptSetsOf (ψ : Formula AP) : Set (Set (ElementarySet ψ)) :=
  { F | ∃ φ₁ φ₂, .until φ₁ φ₂ ∈ ψ.closure ∧ F = acceptSetFor ψ φ₁ φ₂ } ∪ {Set.univ}

theorem mem_acceptSetsOf_iff {ψ : Formula AP} {F : Set (ElementarySet ψ)} :
    F ∈ acceptSetsOf ψ ↔
      (∃ φ₁ φ₂, .until φ₁ φ₂ ∈ ψ.closure ∧ F = acceptSetFor ψ φ₁ φ₂) ∨ F = Set.univ := by
  rfl

/-- The GNBA `A_{ψ, v}` of Definition 6 (`main.tex:445-502`), with the transition guard
`ConsistentLitSet A ∧ A ∩ cl(ψ) = B ∩ Lit` handling arbitrary atom alphabets `AP` (including atoms
not occurring in `ψ`). When every atom of `AP` occurs in `ψ`, this coincides identically with
`literalGNBA ψ v`. -/
def gnba (ψ : Formula AP) (v : Kleene.Value) : GNBA (ElementarySet ψ) (Set (Literal AP)) where
  Tr B A B' := ConsistentLitSet A ∧ A ∩ Literal.closureLiterals ψ = B.literals ∧ StepRel ψ B B'
  start := startStates ψ v
  acceptSets := acceptSetsOf ψ

/-- The literal Definition 6 automaton `A_{ψ, v}` using the literal transition guard
`A = B ∩ Lit` (`main.tex:468`). -/
def literalGNBA (ψ : Formula AP) (v : Kleene.Value) :
    GNBA (ElementarySet ψ) (Set (Literal AP)) where
  Tr B A B' := A = B.literals ∧ StepRel ψ B B'
  start := startStates ψ v
  acceptSets := acceptSetsOf ψ

theorem gnba_tr_iff {ψ : Formula AP} {v : Kleene.Value}
    {B B' : ElementarySet ψ} {A : Set (Literal AP)} :
    (gnba ψ v).Tr B A B' ↔
      ConsistentLitSet A ∧ A ∩ Literal.closureLiterals ψ = B.literals ∧ StepRel ψ B B' := by
  rfl

theorem literalGNBA_tr_iff {ψ : Formula AP} {v : Kleene.Value}
    {B B' : ElementarySet ψ} {A : Set (Literal AP)} :
    (literalGNBA ψ v).Tr B A B' ↔ A = B.literals ∧ StepRel ψ B B' := by
  rfl

@[simp]
theorem gnba_start (ψ : Formula AP) (v : Kleene.Value) :
    (gnba ψ v).start = startStates ψ v := by
  rfl

@[simp]
theorem gnba_acceptSets (ψ : Formula AP) (v : Kleene.Value) :
    (gnba ψ v).acceptSets = acceptSetsOf ψ := by
  rfl

/-- When every atom in `AP` occurs in `ψ`, the literal Definition 6 guard `A = B ∩ Lit` is
equivalent to the general guard, so `gnba ψ v = literalGNBA ψ v`. -/
theorem gnba_eq_literalGNBA_of_atoms_univ (ψ : Formula AP) (v : Kleene.Value)
    (hatoms : ∀ q : AP, q ∈ ψ.atoms) :
    gnba ψ v = literalGNBA ψ v := by
  have hcl : Literal.closureLiterals ψ = Set.univ := by
    ext l
    cases l with
    | pos q =>
      simp only [Literal.mem_closureLiterals_pos_iff, Set.mem_univ, iff_true]
      exact hatoms q
    | neg q =>
      simp only [Literal.mem_closureLiterals_neg_iff, Set.mem_univ, iff_true]
      exact hatoms q
  ext B A B'
  · simp only [gnba_tr_iff, literalGNBA_tr_iff, hcl, Set.inter_univ]
    constructor
    · rintro ⟨_, hEq, hStep⟩
      exact ⟨hEq, hStep⟩
    · rintro ⟨rfl, hStep⟩
      exact ⟨B.literals_consistent, rfl, hStep⟩
  · rfl
  · rfl

/-- Counterexample showing that when `AP` contains an atom not occurring in `ψ`, the literal
transition guard `A = B ∩ Lit` (`main.tex:468`) falsifies `L(A_{ψ, v}) = Paths(ψ, v)`
(`main.tex:719`): for `AP = Fin 2`, `ψ = q₀`, `v = tt`, the constant path from a 1-state
Transition Model setting both `q₀` and `q₁` to `tt` belongs to `Paths(q₀, tt)` but is rejected by
`literalGNBA (atom 0) .true`. -/
theorem literalGNBA_counterexample :
    let ψ : Formula (Fin 2) := .atom 0
    let M : TransitionModel Unit (Fin 2) :=
      { finite := inferInstance
        init := ()
        trans := Set.univ
        serial := fun _ => ⟨(), Set.mem_univ _⟩
        val := fun _ _ => .true }
    let p : ωSequence Unit := ωSequence.const ()
    M.IsPath p ∧
      M.evalPath p ψ = .true ∧
      M.litTraceOfPath p ∈ Paths ψ .true ∧
      M.litTraceOfPath p ∉ ωAcceptor.language (literalGNBA ψ .true) ∧
      ωAcceptor.language (literalGNBA ψ .true) ≠ Paths ψ .true := by
  intro ψ M p
  have hpath : M.IsPath p := TransitionModel.isPath_iff.mpr fun _ => Set.mem_univ _
  have heval : M.evalPath p ψ = .true := M.evalPath_atom p 0
  have hmem : M.litTraceOfPath p ∈ Paths ψ .true := by
    rw [mem_paths_iff]
    refine ⟨fun i => M.litTraceOfPath_consistent p i, ?_⟩
    rw [← M.evalPath_eq_evalLitTrace p ψ]
    exact heval
  have hnot : M.litTraceOfPath p ∉ ωAcceptor.language (literalGNBA ψ .true) := by
    rintro ⟨ρ, ⟨_, htrans⟩, _⟩
    have hstep := (literalGNBA_tr_iff).mp (htrans 0)
    have hEq : M.litTraceOfPath p 0 = (ρ 0).literals := hstep.1
    have h1_in : Literal.pos (1 : Fin 2) ∈ M.litTraceOfPath p 0 := by
      simp [TransitionModel.litTraceOfPath_get, M, p]
    rw [hEq] at h1_in
    have h1_cl : Literal.pos (1 : Fin 2) ∈ Literal.closureLiterals ψ :=
      (ρ 0).literals_subset_closure h1_in
    rw [Literal.mem_closureLiterals_pos_iff] at h1_cl
    simp [ψ] at h1_cl
  refine ⟨hpath, heval, hmem, hnot, ?_⟩
  intro heq
  rw [heq] at hnot
  exact hnot hmem

end AutomatonConstruction

end Papers.arxiv_2311_09787
