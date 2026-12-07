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

public import Cslib.Logics.HML.Basic
public import Papers.arxiv_2602_15409.Defs

/-!
# Semantic Equivalence with Upstream `Cslib.Logics.HML.Basic`

Establishes a bidirectional satisfaction-preserving translation between the negation-free,
atom-free Hennessy-Milner Logic formalized in `arXiv:2602.15409` and the generalized
modal-logic formulation in upstream `Cslib.Logics.HML.Basic` instantiated with `Atom := Empty`.

## Main definitions

- `Papers.arxiv_2602_15409.toCslibHMLModel`: views an LTS as a `Cslib.Logic.Modal.HML.Model`
  over the empty atom type `Empty`.
- `Papers.arxiv_2602_15409.Proposition.toCslibHML`: embeds negation-free HML propositions into
  `Cslib.Logic.Modal.HML.Proposition Label Empty`.
- `Papers.arxiv_2602_15409.Proposition.ofCslibHML`: translates atom-free upstream HML
  propositions back into negation-free `Proposition Label` via syntactic De Morgan negation.

## Main results

- `Papers.arxiv_2602_15409.satisfies_iff_cslibHML` and
  `Papers.arxiv_2602_15409.cslibHML_satisfies_iff`: exact preservation of satisfaction in
  both directions.
- `Papers.arxiv_2602_15409.theoryEq_eq_cslibHML`: both formalisms induce the exact same
  theory-equivalence relation on every LTS.
-/

public section

namespace Papers.arxiv_2602_15409

universe u v

/-- Views a `Cslib.LTS` as an upstream `Cslib.Logic.Modal.HML.Model` with no atomic propositions
(`Atom := Empty`). -/
def toCslibHMLModel {State : Type u} {Label : Type v} (lts : Cslib.LTS State Label) :
    Cslib.Logic.Modal.HML.Model State Label Empty where
  lts := lts
  v := fun _ p ↦ p.elim

namespace Proposition

/-- Embeds a negation-free HML proposition into upstream
`Cslib.Logic.Modal.HML.Proposition Label Empty`. -/
def toCslibHML {Label : Type u} :
    Proposition Label → Cslib.Logic.Modal.HML.Proposition Label Empty
  | .true => Cslib.Logic.Modal.Proposition.true
  | .false => .false
  | .and φ₁ φ₂ => (toCslibHML φ₁).and (toCslibHML φ₂)
  | .or φ₁ φ₂ => .or (toCslibHML φ₁) (toCslibHML φ₂)
  | .diamond μ φ => .triangle μ (fun _ ↦ toCslibHML φ)
  | .box μ φ => .nabla μ (fun _ ↦ toCslibHML φ)

/-- Translates an atom-free upstream `Cslib.Logic.Modal.HML.Proposition Label Empty` into
negation-free `Proposition Label` by pushing negation inward via `Proposition.neg`. -/
def ofCslibHML {Label : Type u} :
    Cslib.Logic.Modal.HML.Proposition Label Empty → Proposition Label
  | .atom p => p.elim
  | .false => .false
  | .not φ => (ofCslibHML φ).neg
  | .or φ₁ φ₂ => .or (ofCslibHML φ₁) (ofCslibHML φ₂)
  | .triangle μ φs => .diamond μ (ofCslibHML (φs ()))

end Proposition

section BridgeTheorems

variable {State : Type u} {Label : Type v}

/-- `Proposition.toCslibHML` preserves satisfaction identically over any LTS. -/
theorem satisfies_iff_cslibHML {lts : Cslib.LTS State Label} {s : State} {φ : Proposition Label} :
    Satisfies lts s φ ↔
      Cslib.Logic.Modal.Satisfies (toCslibHMLModel lts).toModal s φ.toCslibHML := by
  induction φ generalizing s with
  | true =>
    constructor
    · intro _; exact Cslib.Logic.Modal.Satisfies.true
    · intro _; exact Satisfies.true
  | false =>
    constructor
    · intro h; exact (not_satisfies_false h).elim
    · intro h; exact h.elim
  | and φ₁ φ₂ ih₁ ih₂ =>
    rw [satisfies_and_iff, ih₁, ih₂]
    exact (Cslib.Logic.Modal.Satisfies.and_iff_and (m := (toCslibHMLModel lts).toModal)
      (w := s) (φ₁ := φ₁.toCslibHML) (φ₂ := φ₂.toCslibHML)).symm
  | or φ₁ φ₂ ih₁ ih₂ =>
    rw [satisfies_or_iff, ih₁, ih₂]
    exact (Cslib.Logic.Modal.Satisfies.or_iff_or (m := (toCslibHMLModel lts).toModal)
      (w := s) (φ₁ := φ₁.toCslibHML) (φ₂ := φ₂.toCslibHML)).symm
  | diamond μ φ ih =>
    rw [satisfies_diamond_iff]
    have hdyn : Cslib.Logic.Modal.Satisfies (toCslibHMLModel lts).toModal s
        (Cslib.Logic.Modal.Proposition.triangle μ (fun _ ↦ φ.toCslibHML)) ↔
        ∃ s', lts.Tr s μ s' ∧
          Cslib.Logic.Modal.Satisfies (toCslibHMLModel lts).toModal s' φ.toCslibHML :=
      Cslib.Logic.Modal.Satisfies.hml_dynDiamond_iff_exists
        (m := toCslibHMLModel lts) (s := s) (μ := μ) (φ := φ.toCslibHML)
    rw [Proposition.toCslibHML, hdyn]
    exact exists_congr fun s' ↦ and_congr_right fun _ ↦ ih
  | box μ φ ih =>
    rw [satisfies_box_iff]
    have hdyn : Cslib.Logic.Modal.Satisfies (toCslibHMLModel lts).toModal s
        (Cslib.Logic.Modal.Proposition.nabla μ (fun _ ↦ φ.toCslibHML)) ↔
        ∀ s', lts.Tr s μ s' →
          Cslib.Logic.Modal.Satisfies (toCslibHMLModel lts).toModal s' φ.toCslibHML :=
      Cslib.Logic.Modal.Satisfies.hml_dynBox_iff_forall
        (m := toCslibHMLModel lts) (s := s) (μ := μ) (φ := φ.toCslibHML)
    rw [Proposition.toCslibHML, hdyn]
    exact forall_congr' fun s' ↦ imp_congr_right fun _ ↦ ih

/-- `Proposition.ofCslibHML` preserves satisfaction identically over any LTS. -/
theorem cslibHML_satisfies_iff {lts : Cslib.LTS State Label} {s : State}
    {ψ : Cslib.Logic.Modal.HML.Proposition Label Empty} :
    Cslib.Logic.Modal.Satisfies (toCslibHMLModel lts).toModal s ψ ↔
      Satisfies lts s (Proposition.ofCslibHML ψ) := by
  induction ψ generalizing s with
  | atom p => exact p.elim
  | false =>
    constructor
    · intro h; exact h.elim
    · intro h; exact (not_satisfies_false h).elim
  | not ψ ih =>
    rw [Proposition.ofCslibHML, satisfies_neg_iff]
    exact not_congr ih
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    rw [Proposition.ofCslibHML, satisfies_or_iff, ← ih₁, ← ih₂]
    exact Cslib.Logic.Modal.Satisfies.or_iff_or (m := (toCslibHMLModel lts).toModal)
      (w := s) (φ₁ := ψ₁) (φ₂ := ψ₂)
  | triangle μ φs ih =>
    rw [Proposition.ofCslibHML, satisfies_diamond_iff]
    have hdyn : Cslib.Logic.Modal.Satisfies (toCslibHMLModel lts).toModal s
        (Cslib.Logic.Modal.Proposition.triangle μ φs) ↔
        ∃ s', lts.Tr s μ s' ∧
          Cslib.Logic.Modal.Satisfies (toCslibHMLModel lts).toModal s' (φs ()) :=
      Cslib.Logic.Modal.Satisfies.hml_dynDiamond_iff_exists
        (m := toCslibHMLModel lts) (s := s) (μ := μ) (φ := φs ())
    rw [hdyn]
    exact exists_congr fun s' ↦ and_congr_right fun _ ↦ ih ()

/-- The negation-free HML of `arXiv:2602.15409` and upstream `Cslib.Logics.HML.Basic` (with
`Atom := Empty`) induce the exact same theory-equivalence relation on every LTS. -/
theorem theoryEq_eq_cslibHML (lts : Cslib.LTS State Label) :
    TheoryEq lts = Cslib.Logic.Modal.TheoryEq (toCslibHMLModel lts).toModal := by
  funext s₁ s₂
  apply propext
  rw [theoryEq_iff, Cslib.Logic.Modal.TheoryEq.ext_iff]
  constructor
  · intro h ψ
    change Cslib.Logic.Modal.Satisfies (toCslibHMLModel lts).toModal s₁ ψ ↔
      Cslib.Logic.Modal.Satisfies (toCslibHMLModel lts).toModal s₂ ψ
    rw [cslibHML_satisfies_iff, cslibHML_satisfies_iff]
    exact h (Proposition.ofCslibHML ψ)
  · intro h φ
    rw [satisfies_iff_cslibHML, satisfies_iff_cslibHML]
    exact h φ.toCslibHML

end BridgeTheorems

end Papers.arxiv_2602_15409

end
