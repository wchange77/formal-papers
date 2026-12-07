module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Cignarale, Stephan Felber, Hugo
   Rincon Galeana, "A Sufficient Epistemic Condition for Solving Stabilizing Agreement",
   arXiv:2403.01025, https://arxiv.org/abs/2403.01025. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01025.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic

/-!
# Primitive Value Formulas and Epistemic Knowledge Limits

This module formalizes Definitions 1–5 and the explicit sets `𝕍_{(a,σ,t)}`, `𝕍_{(a,σ)}`,
`𝕍*_{(a,σ,t)}`, and `𝕍*_{(a,σ)}` from Section 3 of Cignarale, Felber, and Rincon Galeana,
*"A Sufficient Epistemic Condition for Solving Stabilizing Agreement"* (`arXiv:2403.01025`,
`main.tex`, lines 104–133).

## Main definitions

- `PrimitiveValueFormula`: canonical primitive value formulas `Φ` (nonempty functional finite
  sets of `(agent, value)` pairs, identifying formulas up to conjunct permutation per
  footnote 2 of `main.tex:112`).
- `PrimitiveValueFormula.toFormula`: embedding of `Φ` into `EpistemicFormula`.
- `IsCurrentPrimitiveKnowledge` (`def:phibar`, `main.tex:112-114`).
- `IsPrimitiveKnowledgeLimit` (`def:phibarlim`, `main.tex:117-119`).
- `IsCurrentMutuallyKnownPrimitiveKnowledge` (`def:phistar`, `main.tex:122-124`).
- `IsMutuallyKnownPrimitiveKnowledgeLimit` (`def:phistarlim`, `main.tex:126-128`).
- `knownInitPairs`, `limitKnownInitPairs`, `knownMutualInitPairs`, `limitKnownMutualInitPairs`:
  the explicit constructions from `main.tex:130-132`.

## Main results

- `propEntails_toFormula_iff` and `propEquiv_toFormula_iff`: propositional entailment between
  primitive value formulas is reverse inclusion of conjunct pairs, and propositional equivalence
  is equality in `PrimitiveValueFormula`.
- Uniqueness theorems for all four primitive-knowledge notions (`unique` up to permutation).
-/

public section

namespace Papers.arxiv_2403_01025

open Cslib

universe u v w x

/-- A primitive value formula `φ ∈ Φ` (`main.tex:104-106`), representing
`⋀_{a ∈ X} init_a(v_a)` for a nonempty finite subset `X ⊆ 𝒜` and values `v_a ∈ 𝕍`.
Representing `φ` by its finite set of `(a, v_a)` pairs identifies formulas that differ only by
permutation of conjuncts, matching Footnote 2 (`main.tex:112`). -/
@[ext]
structure PrimitiveValueFormula (A : Type u) (V : Type v) where
  /-- The finite set of `(agent, value)` conjuncts. -/
  pairs : Finset (A × V)
  /-- Nonemptiness of the agent subset `X ≠ ∅`. -/
  nonempty : pairs.Nonempty
  /-- Functional assignment: each agent appears with at most one value. -/
  functional : ∀ {a v₁ v₂}, (a, v₁) ∈ pairs → (a, v₂) ∈ pairs → v₁ = v₂

namespace PrimitiveValueFormula

variable {A : Type u} {V : Type v} {G : Type w} {Extra : Type x}

/-- Singleton primitive value formula `init_a(v)`. -/
def singleton (a : A) (v : V) : PrimitiveValueFormula A V where
  pairs := {(a, v)}
  nonempty := Finset.singleton_nonempty (a, v)
  functional h₁ h₂ := by
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
    exact h₁.2.trans h₂.2.symm

/-- Membership in a singleton primitive value formula. -/
@[simp]
theorem mem_singleton_pairs {a b : A} {v w : V} :
    (b, w) ∈ (singleton a v).pairs ↔ b = a ∧ w = v := by
  simp [singleton]

/-- Finiteness of `Φ` when `𝒜` and `𝕍` are finite (`main.tex:108`). -/
instance instFinite [Finite A] [Finite V] : Finite (PrimitiveValueFormula A V) := by
  have : Fintype A := Fintype.ofFinite A
  have : Fintype V := Fintype.ofFinite V
  exact Finite.of_injective PrimitiveValueFormula.pairs fun _ _ h ↦ PrimitiveValueFormula.ext h

/-- The finite set of all primitive value formulas `Φ` when `𝒜` and `𝕍` are finite
(`main.tex:108`). -/
noncomputable def univFinset [Finite A] [Finite V] : Finset (PrimitiveValueFormula A V) :=
  (Set.toFinite (Set.univ : Set (PrimitiveValueFormula A V))).toFinset

/-- Every primitive value formula belongs to `univFinset`. -/
@[simp]
theorem mem_univFinset [Finite A] [Finite V] (φ : PrimitiveValueFormula A V) :
    φ ∈ univFinset := by
  simp [univFinset]

/-- Interpretation of a primitive value formula `φ ∈ Φ` as an explicit formula
`⋀_{(a, v) ∈ φ.pairs} init_a(v)` in the temporal-epistemic language `ℒ` (`main.tex:105`). -/
noncomputable def toFormula (φ : PrimitiveValueFormula A V) :
    EpistemicFormula A V Extra :=
  bigAnd φ.pairs fun p ↦ initAtom p.1 p.2

/-- Propositional evaluation of `φ.toFormula` checks every `(a, v) ∈ φ.pairs`. -/
theorem propEval_toFormula_iff (val : EpistemicAtom A V Extra → Prop)
    (φ : PrimitiveValueFormula A V) :
    PropEval val (φ.toFormula (Extra := Extra)) ↔ ∀ a v, (a, v) ∈ φ.pairs → val (.init a v) := by
  rw [toFormula, propEval_bigAnd_iff]
  constructor
  · intro h a v hmem
    exact (propEval_initAtom val a v).mp (h (a, v) hmem)
  · rintro h ⟨a, v⟩ hmem
    exact (propEval_initAtom val a v).mpr (h a v hmem)

/-- Propositional entailment `φ₁ →_prop φ₂` holds iff `φ₂.pairs ⊆ φ₁.pairs`. -/
theorem propEntails_toFormula_iff (φ₁ φ₂ : PrimitiveValueFormula A V) :
    PropEntails (φ₁.toFormula (Extra := Extra)) (φ₂.toFormula (Extra := Extra)) ↔
      φ₂.pairs ⊆ φ₁.pairs := by
  rw [propEntails_iff]
  constructor
  · intro hent p hp
    rcases p with ⟨a, v⟩
    let val : EpistemicAtom A V Extra → Prop := fun
      | .init b w => (b, w) ∈ φ₁.pairs
      | .choose _ _ => False
      | .extra _ => False
    have h₁ : PropEval val (φ₁.toFormula (Extra := Extra)) :=
      (propEval_toFormula_iff val φ₁).mpr fun _ _ hmem ↦ hmem
    have h₂ : PropEval val (φ₂.toFormula (Extra := Extra)) := hent val h₁
    exact (propEval_toFormula_iff val φ₂).mp h₂ a v hp
  · intro hsub val h₁
    rw [propEval_toFormula_iff] at h₁ ⊢
    intro a v hmem
    exact h₁ a v (hsub hmem)

/-- Propositional equivalence `φ₁ ↔_prop φ₂` coincides with equality in
`PrimitiveValueFormula` (formalizing Footnote 2, `main.tex:112`). -/
theorem propEquiv_toFormula_iff (φ₁ φ₂ : PrimitiveValueFormula A V) :
    PropEquiv (φ₁.toFormula (Extra := Extra)) (φ₂.toFormula (Extra := Extra)) ↔ φ₁ = φ₂ := by
  rw [propEquiv_iff, propEntails_toFormula_iff, propEntails_toFormula_iff,
    ← Finset.Subset.antisymm_iff]
  constructor
  · intro h
    exact PrimitiveValueFormula.ext h.symm
  · rintro rfl
    rfl

/-- Pointwise satisfaction of `φ.toFormula` in an interpreted system `I`. -/
theorem satisfiesPoint_toFormula_iff {I : InterpretedSystem A V G Extra}
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {φ : PrimitiveValueFormula A V} :
    I.SatisfiesPoint σ hσ t (φ.toFormula (Extra := Extra)) ↔
      ∀ a v, (a, v) ∈ φ.pairs → I.SatisfiesPoint σ hσ t (initAtom a v) := by
  rw [toFormula, InterpretedSystem.satisfiesPoint_bigAnd_iff]
  constructor
  · intro h a v hmem
    exact h (a, v) hmem
  · rintro h ⟨a, v⟩ hmem
    exact h a v hmem

/-- Satisfaction of a singleton primitive value formula reduces to `init_a(v)`. -/
theorem satisfiesPoint_singleton_iff {I : InterpretedSystem A V G Extra}
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {a : A} {v : V} :
    I.SatisfiesPoint σ hσ t ((singleton a v).toFormula (Extra := Extra)) ↔
      I.SatisfiesPoint σ hσ t (initAtom a v) := by
  rw [satisfiesPoint_toFormula_iff]
  constructor
  · intro h
    exact h a v (mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
  · intro h b w hmem
    rcases mem_singleton_pairs.mp hmem with ⟨rfl, rfl⟩
    exact h

/-- `K_a` distributes over the conjunction of a primitive value formula. -/
theorem satisfiesPoint_know_toFormula_iff {I : InterpretedSystem A V G Extra}
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {a : A}
    {φ : PrimitiveValueFormula A V} :
    I.SatisfiesPoint σ hσ t (know a (φ.toFormula (Extra := Extra))) ↔
      ∀ b v, (b, v) ∈ φ.pairs → I.SatisfiesPoint σ hσ t (know a (initAtom b v)) := by
  simp only [InterpretedSystem.satisfiesPoint_know_iff, satisfiesPoint_toFormula_iff]
  constructor
  · intro h b v hmem σ' hσ' t' hrel
    exact h σ' hσ' t' hrel b v hmem
  · intro h σ' hσ' t' hrel b v hmem
    exact h b v hmem σ' hσ' t' hrel

/-- `K_a` of a singleton primitive value formula is equivalent to `K_a init_b(v)`. -/
theorem satisfiesPoint_know_singleton_iff {I : InterpretedSystem A V G Extra}
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {a b : A} {v : V} :
    I.SatisfiesPoint σ hσ t (know a ((singleton b v).toFormula (Extra := Extra))) ↔
      I.SatisfiesPoint σ hσ t (know a (initAtom b v)) := by
  rw [satisfiesPoint_know_toFormula_iff]
  constructor
  · intro h
    exact h b v (mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
  · intro h c w hmem
    rcases mem_singleton_pairs.mp hmem with ⟨rfl, rfl⟩
    exact h

/-- `K_a E_𝒜` distributes over the conjunction of a primitive value formula. -/
theorem satisfiesPoint_know_mutualKnow_toFormula_iff [Fintype A]
    {I : InterpretedSystem A V G Extra} {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ}
    {a : A} {φ : PrimitiveValueFormula A V} :
    I.SatisfiesPoint σ hσ t (know a (mutualKnow (φ.toFormula (Extra := Extra)))) ↔
      ∀ b v, (b, v) ∈ φ.pairs →
        I.SatisfiesPoint σ hσ t (know a (mutualKnow (initAtom b v))) := by
  simp only [InterpretedSystem.satisfiesPoint_know_iff,
    InterpretedSystem.satisfiesPoint_mutualKnow_iff, satisfiesPoint_toFormula_iff]
  constructor
  · intro h b v hmem σ₁ hσ₁ t₁ hrel₁ c σ₂ hσ₂ t₂ hrel₂
    exact h σ₁ hσ₁ t₁ hrel₁ c σ₂ hσ₂ t₂ hrel₂ b v hmem
  · intro h σ₁ hσ₁ t₁ hrel₁ c σ₂ hσ₂ t₂ hrel₂ b v hmem
    exact h b v hmem σ₁ hσ₁ t₁ hrel₁ c σ₂ hσ₂ t₂ hrel₂

/-- `K_a E_𝒜` of a singleton primitive value formula reduces to `K_a E_𝒜 init_b(v)`. -/
theorem satisfiesPoint_know_mutualKnow_singleton_iff [Fintype A]
    {I : InterpretedSystem A V G Extra} {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ}
    {a b : A} {v : V} :
    I.SatisfiesPoint σ hσ t
        (know a (mutualKnow ((singleton b v).toFormula (Extra := Extra)))) ↔
      I.SatisfiesPoint σ hσ t (know a (mutualKnow (initAtom b v))) := by
  rw [satisfiesPoint_know_mutualKnow_toFormula_iff]
  constructor
  · intro h
    exact h b v (mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
  · intro h c w hmem
    rcases mem_singleton_pairs.mp hmem with ⟨rfl, rfl⟩
    exact h

/-- Every primitive value formula is temporally persistent along every run (`main.tex:100`). -/
theorem valid_toFormula_imp_always (I : InterpretedSystem A V G Extra)
    (φ : PrimitiveValueFormula A V) :
    I.Valid (fImp (φ.toFormula (Extra := Extra)) (always (φ.toFormula (Extra := Extra)))) := by
  rw [InterpretedSystem.valid_iff]
  intro σ hσ t
  rw [InterpretedSystem.satisfiesPoint_imp_iff, InterpretedSystem.satisfiesPoint_always_iff]
  intro h t' _
  rw [satisfiesPoint_toFormula_iff] at h ⊢
  intro a v hmem
  exact (InterpretedSystem.satisfiesPoint_initAtom_iff_of_time t t').mp (h a v hmem)

end PrimitiveValueFormula

section KnowledgeDefinitions

variable {A : Type u} {V : Type v} {G : Type w} {Extra : Type x}

/-- Definition 2 (`def:phibar`, `main.tex:112-114`): `φ` is the *current primitive knowledge*
`φ̄_{(a,σ,t)}` of agent `a` at `(σ, t)` iff `(ℐ, σ, t) ⊨ K_a φ` and `φ →_prop φ'` for every
`φ' ∈ Φ` with `(ℐ, σ, t) ⊨ K_a φ'`. -/
structure IsCurrentPrimitiveKnowledge (I : InterpretedSystem A V G Extra)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (t : ℕ) (a : A)
    (φ : PrimitiveValueFormula A V) : Prop where
  /-- Agent `a` currently knows `φ` at `(σ, t)`. -/
  satisfies : I.SatisfiesPoint σ hσ t (know a (φ.toFormula (Extra := Extra)))
  /-- `φ` propositionally entails every primitive value formula currently known by `a`. -/
  strongest : ∀ φ' : PrimitiveValueFormula A V,
    I.SatisfiesPoint σ hσ t (know a (φ'.toFormula (Extra := Extra))) →
    PropEntails (φ.toFormula (Extra := Extra)) (φ'.toFormula (Extra := Extra))

/-- Definition 3 (`def:phibarlim`, `main.tex:117-119`): `φ` is the *primitive knowledge limit*
`φ̄_{(a,σ)}` of agent `a` on run `σ` iff `(ℐ, σ) ⊨ ◇ K_a φ` and for every time `t` and every
`φ' ∈ Φ` with `(ℐ, σ, t) ⊨ K_a φ'`, `φ →_prop φ'`. -/
structure IsPrimitiveKnowledgeLimit (I : InterpretedSystem A V G Extra)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (a : A)
    (φ : PrimitiveValueFormula A V) : Prop where
  /-- Agent `a` eventually knows `φ` along run `σ`. -/
  satisfies : I.ValidOnRun σ hσ (eventually (know a (φ.toFormula (Extra := Extra))))
  /-- `φ` propositionally entails every primitive value formula ever known by `a` on `σ`. -/
  strongest : ∀ (t : ℕ) (φ' : PrimitiveValueFormula A V),
    I.SatisfiesPoint σ hσ t (know a (φ'.toFormula (Extra := Extra))) →
    PropEntails (φ.toFormula (Extra := Extra)) (φ'.toFormula (Extra := Extra))

/-- Formula `⋁_{φ ∈ Φ} K_a E_𝒜 φ` expressing that agent `a` currently has some
mutually-known primitive knowledge (`main.tex:123,211`). -/
noncomputable def hasMutuallyKnownPrimitiveFormula [Fintype A] [Finite V] (a : A) :
    EpistemicFormula A V Extra :=
  bigOr PrimitiveValueFormula.univFinset fun φ ↦
    know a (mutualKnow (φ.toFormula (Extra := Extra)))

/-- Semantic characterization of `hasMutuallyKnownPrimitiveFormula`. -/
theorem satisfiesPoint_hasMutuallyKnownPrimitiveFormula_iff [Fintype A] [Finite V]
    {I : InterpretedSystem A V G Extra} {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ}
    {a : A} :
    I.SatisfiesPoint σ hσ t (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a) ↔
      ∃ φ : PrimitiveValueFormula A V,
        I.SatisfiesPoint σ hσ t (know a (mutualKnow (φ.toFormula (Extra := Extra)))) := by
  simp only [hasMutuallyKnownPrimitiveFormula, InterpretedSystem.satisfiesPoint_bigOr_iff,
    PrimitiveValueFormula.mem_univFinset, true_and]

/-- Definition 4 (`def:phistar`, `main.tex:122-124`): `φ` is the *current mutually-known
primitive knowledge* `φ*_{(a,σ,t)}` of agent `a` at `(σ, t)` iff
`(ℐ, σ, t) ⊨ K_a E_𝒜 φ` and `φ →_prop φ'` for every `φ' ∈ Φ` with
`(ℐ, σ, t) ⊨ K_a E_𝒜 φ'`. -/
structure IsCurrentMutuallyKnownPrimitiveKnowledge [Fintype A]
    (I : InterpretedSystem A V G Extra) (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs)
    (t : ℕ) (a : A) (φ : PrimitiveValueFormula A V) : Prop where
  /-- Agent `a` currently knows `E_𝒜 φ` at `(σ, t)`. -/
  satisfies : I.SatisfiesPoint σ hσ t (know a (mutualKnow (φ.toFormula (Extra := Extra))))
  /-- `φ` propositionally entails every `φ' ∈ Φ` with `K_a E_𝒜 φ'` at `(σ, t)`. -/
  strongest : ∀ φ' : PrimitiveValueFormula A V,
    I.SatisfiesPoint σ hσ t (know a (mutualKnow (φ'.toFormula (Extra := Extra)))) →
    PropEntails (φ.toFormula (Extra := Extra)) (φ'.toFormula (Extra := Extra))

/-- Definition 5 (`def:phistarlim`, `main.tex:126-128`): `φ` is the *mutually-known primitive
knowledge limit* `φ*_{(a,σ)}` of agent `a` on run `σ` iff
`(ℐ, σ) ⊨ ◇ K_a E_𝒜 φ` and `φ →_prop φ'` for every `φ' ∈ Φ` with
`(ℐ, σ) ⊨ ◇ K_a E_𝒜 φ'`. -/
structure IsMutuallyKnownPrimitiveKnowledgeLimit [Fintype A]
    (I : InterpretedSystem A V G Extra) (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs)
    (a : A) (φ : PrimitiveValueFormula A V) : Prop where
  /-- Agent `a` eventually knows `E_𝒜 φ` along run `σ`. -/
  satisfies :
    I.ValidOnRun σ hσ (eventually (know a (mutualKnow (φ.toFormula (Extra := Extra)))))
  /-- `φ` propositionally entails every `φ' ∈ Φ` with `(ℐ, σ) ⊨ ◇ K_a E_𝒜 φ'`. -/
  strongest : ∀ φ' : PrimitiveValueFormula A V,
    I.ValidOnRun σ hσ (eventually (know a (mutualKnow (φ'.toFormula (Extra := Extra))))) →
    PropEntails (φ.toFormula (Extra := Extra)) (φ'.toFormula (Extra := Extra))

/-- Uniqueness of current primitive knowledge `φ̄_{(a,σ,t)}` (modulo permutation, i.e., equality
in `PrimitiveValueFormula`). -/
theorem IsCurrentPrimitiveKnowledge.unique {I : InterpretedSystem A V G Extra}
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {a : A}
    {φ₁ φ₂ : PrimitiveValueFormula A V}
    (h₁ : IsCurrentPrimitiveKnowledge I σ hσ t a φ₁)
    (h₂ : IsCurrentPrimitiveKnowledge I σ hσ t a φ₂) : φ₁ = φ₂ :=
  (PrimitiveValueFormula.propEquiv_toFormula_iff (Extra := Extra) φ₁ φ₂).mp
    (propEquiv_iff.mpr ⟨h₁.strongest φ₂ h₂.satisfies, h₂.strongest φ₁ h₁.satisfies⟩)

/-- Uniqueness of primitive knowledge limit `φ̄_{(a,σ)}`. -/
theorem IsPrimitiveKnowledgeLimit.unique {I : InterpretedSystem A V G Extra}
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {a : A}
    {φ₁ φ₂ : PrimitiveValueFormula A V}
    (h₁ : IsPrimitiveKnowledgeLimit I σ hσ a φ₁)
    (h₂ : IsPrimitiveKnowledgeLimit I σ hσ a φ₂) : φ₁ = φ₂ := by
  obtain ⟨t₁, _, ht₁⟩ := InterpretedSystem.satisfiesPoint_eventually_iff.mp
    (InterpretedSystem.validOnRun_iff.mp h₁.satisfies 0)
  obtain ⟨t₂, _, ht₂⟩ := InterpretedSystem.satisfiesPoint_eventually_iff.mp
    (InterpretedSystem.validOnRun_iff.mp h₂.satisfies 0)
  exact (PrimitiveValueFormula.propEquiv_toFormula_iff (Extra := Extra) φ₁ φ₂).mp
    (propEquiv_iff.mpr ⟨h₁.strongest t₂ φ₂ ht₂, h₂.strongest t₁ φ₁ ht₁⟩)

/-- Uniqueness of current mutually-known primitive knowledge `φ*_{(a,σ,t)}`. -/
theorem IsCurrentMutuallyKnownPrimitiveKnowledge.unique [Fintype A]
    {I : InterpretedSystem A V G Extra} {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs}
    {t : ℕ} {a : A} {φ₁ φ₂ : PrimitiveValueFormula A V}
    (h₁ : IsCurrentMutuallyKnownPrimitiveKnowledge I σ hσ t a φ₁)
    (h₂ : IsCurrentMutuallyKnownPrimitiveKnowledge I σ hσ t a φ₂) : φ₁ = φ₂ :=
  (PrimitiveValueFormula.propEquiv_toFormula_iff (Extra := Extra) φ₁ φ₂).mp
    (propEquiv_iff.mpr ⟨h₁.strongest φ₂ h₂.satisfies, h₂.strongest φ₁ h₁.satisfies⟩)

/-- Uniqueness of mutually-known primitive knowledge limit `φ*_{(a,σ)}`. -/
theorem IsMutuallyKnownPrimitiveKnowledgeLimit.unique [Fintype A]
    {I : InterpretedSystem A V G Extra} {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs}
    {a : A} {φ₁ φ₂ : PrimitiveValueFormula A V}
    (h₁ : IsMutuallyKnownPrimitiveKnowledgeLimit I σ hσ a φ₁)
    (h₂ : IsMutuallyKnownPrimitiveKnowledgeLimit I σ hσ a φ₂) : φ₁ = φ₂ :=
  (PrimitiveValueFormula.propEquiv_toFormula_iff (Extra := Extra) φ₁ φ₂).mp
    (propEquiv_iff.mpr ⟨h₁.strongest φ₂ h₂.satisfies, h₂.strongest φ₁ h₁.satisfies⟩)

/-- Explicit set `𝕍_{(a,σ,t)} = {(b, v) | (ℐ, σ, t) ⊨ K_a init_b(v)}` (`main.tex:130`). -/
noncomputable def knownInitPairs [Fintype A] [Fintype V] (I : InterpretedSystem A V G Extra)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (t : ℕ) (a : A) : Finset (A × V) := by
  classical
  exact Finset.univ.filter fun p : A × V ↦ I.SatisfiesPoint σ hσ t (know a (initAtom p.1 p.2))

/-- Membership characterization of `knownInitPairs`. -/
theorem mem_knownInitPairs_iff [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra}
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {a b : A} {v : V} :
    (b, v) ∈ knownInitPairs I σ hσ t a ↔ I.SatisfiesPoint σ hσ t (know a (initAtom b v)) := by
  classical
  simp [knownInitPairs]

/-- Explicit set `𝕍_{(a,σ)} = {(b, v) | ∃ t, (ℐ, σ, t) ⊨ K_a init_b(v)}` (`main.tex:130`). -/
noncomputable def limitKnownInitPairs [Fintype A] [Fintype V]
    (I : InterpretedSystem A V G Extra) (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (a : A) :
    Finset (A × V) := by
  classical
  exact Finset.univ.filter fun p : A × V ↦
    ∃ t : ℕ, I.SatisfiesPoint σ hσ t (know a (initAtom p.1 p.2))

/-- Membership characterization of `limitKnownInitPairs`. -/
theorem mem_limitKnownInitPairs_iff [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra}
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {a b : A} {v : V} :
    (b, v) ∈ limitKnownInitPairs I σ hσ a ↔
      ∃ t : ℕ, I.SatisfiesPoint σ hσ t (know a (initAtom b v)) := by
  classical
  simp [limitKnownInitPairs]

/-- Explicit set `𝕍*_{(a,σ,t)} = {(b, v) | (ℐ, σ, t) ⊨ K_a E_𝒜 init_b(v)}`
(`main.tex:132`). -/
noncomputable def knownMutualInitPairs [Fintype A] [Fintype V]
    (I : InterpretedSystem A V G Extra) (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs)
    (t : ℕ) (a : A) : Finset (A × V) := by
  classical
  exact Finset.univ.filter fun p : A × V ↦
    I.SatisfiesPoint σ hσ t (know a (mutualKnow (initAtom p.1 p.2)))

/-- Membership characterization of `knownMutualInitPairs`. -/
theorem mem_knownMutualInitPairs_iff [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra}
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {a b : A} {v : V} :
    (b, v) ∈ knownMutualInitPairs I σ hσ t a ↔
      I.SatisfiesPoint σ hσ t (know a (mutualKnow (initAtom b v))) := by
  classical
  simp [knownMutualInitPairs]

/-- Explicit set `𝕍*_{(a,σ)} = {(b, v) | (ℐ, σ) ⊨ ◇ K_a E_𝒜 init_b(v)}`
(`main.tex:132`). -/
noncomputable def limitKnownMutualInitPairs [Fintype A] [Fintype V]
    (I : InterpretedSystem A V G Extra) (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (a : A) :
    Finset (A × V) := by
  classical
  exact Finset.univ.filter fun p : A × V ↦
    I.ValidOnRun σ hσ (eventually (know a (mutualKnow (initAtom p.1 p.2))))

/-- Membership characterization of `limitKnownMutualInitPairs`. -/
theorem mem_limitKnownMutualInitPairs_iff [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs}
    {a b : A} {v : V} :
    (b, v) ∈ limitKnownMutualInitPairs I σ hσ a ↔
      I.ValidOnRun σ hσ (eventually (know a (mutualKnow (initAtom b v)))) := by
  classical
  simp [limitKnownMutualInitPairs]

end KnowledgeDefinitions

end Papers.arxiv_2403_01025

end
