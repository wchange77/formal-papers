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

public import Cslib.Foundations.Data.OmegaSequence.Init
public import Cslib.Logics.Modal.Basic
public import Cslib.Logics.Modal.Semantics
public import Cslib.Logics.Modal.Unary.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Epistemic Runs-and-Systems Framework for Stabilizing Agreement

This module formalizes the Runs-and-Systems epistemic-temporal framework and language `ℒ`
from Sections 2 and 3 of Cignarale, Felber, and Rincon Galeana,
*"A Sufficient Epistemic Condition for Solving Stabilizing Agreement"* (`arXiv:2403.01025`,
`main.tex`, lines 75–101).

## Main definitions

- `EpistemicAtom`: propositional atoms containing `init_a(v)`, `choose_a(v)`, and arbitrary
  additional atoms `Extra`.
- `EpistemicTempOp`, `τEpistemicTemp`, `EpistemicFormula`: the multi-agent temporal-epistemic
  language `ℒ` built directly on `Cslib.Logic.Modal.Proposition`.
- `InterpretedSystem`: runs (`Cslib.ωSequence G`), per-agent equivalence accessibility relations
  `R_a`, world reachability, valuation `π`, and per-run input stability.
- `InterpretedSystem.toModalModel`, `SatisfiesPoint`, `ValidOnRun`, `Valid`: Kripke semantics
  via `Cslib.Logic.Modal.Model` and `Cslib.Logic.Modal.Satisfies`.
- `PropEval`, `PropEntails`: propositional valuation and entailment for modal-free formulas.
-/

public section

namespace Papers.arxiv_2403_01025

open Cslib
open Cslib.Logic.Modal
open scoped Cslib.Logic Cslib.Logic.Modal Cslib.Logic.InferenceSystem

universe u v w x

/-- Propositional atoms `Prop` for stabilizing agreement (`main.tex:81-82,95`), including
`init_a(v)`, `choose_a(v)`, and arbitrary additional atoms `Extra`. -/
inductive EpistemicAtom (A : Type u) (V : Type v) (Extra : Type x) where
  /-- Initial-value atom `init_a(v)`: agent `a` has initial value `v`. -/
  | init (a : A) (v : V)
  /-- Choice atom `choose_a(v)`: agent `a` chooses value `v`. -/
  | choose (a : A) (v : V)
  /-- Any additional propositional atom in `Prop`. -/
  | extra (p : Extra)
  deriving DecidableEq

/-- Unary modal operators of `ℒ`: epistemic knowledge `K_a` for each agent `a` and
future temporal modality `◇` / `□` (`main.tex:93-97`). -/
inductive EpistemicTempOp (A : Type u) where
  /-- Epistemic indistinguishability modality for agent `a`. -/
  | know (a : A)
  /-- Future temporal accessibility (`t ≤ t'` along the same run). -/
  | future
  deriving DecidableEq

/-- Unary polynomial-functor modal signature for the temporal-epistemic language `ℒ`. -/
abbrev τEpistemicTemp (A : Type u) : PFunctor.{u, 0} :=
  PFunctor.linear.{u, 0} (EpistemicTempOp A)

/-- Formulas of the temporal-epistemic language `ℒ` (`main.tex:93-95`), instantiated as
`Cslib.Logic.Modal.Proposition` over `τEpistemicTemp A` and `EpistemicAtom A V Extra`. -/
abbrev EpistemicFormula (A : Type u) (V : Type v) (Extra : Type x) :=
  Cslib.Logic.Modal.Proposition (τEpistemicTemp A) (EpistemicAtom A V Extra)

section FormulaConstructors

variable {A : Type u} {V : Type v} {Extra : Type x}

/-- Atomic formula `init_a(v)` (`main.tex:81`). -/
@[expose] def initAtom (a : A) (v : V) : EpistemicFormula A V Extra :=
  .atom (.init a v)

/-- Atomic formula `choose_a(v)` (`main.tex:82`). -/
@[expose] def chooseAtom (a : A) (v : V) : EpistemicFormula A V Extra :=
  .atom (.choose a v)

/-- Negation `¬ φ` in `ℒ`. -/
@[expose] def fNot (φ : EpistemicFormula A V Extra) : EpistemicFormula A V Extra :=
  ¬φ

/-- Conjunction `φ ∧ ψ` in `ℒ`. -/
@[expose] def fAnd (φ ψ : EpistemicFormula A V Extra) : EpistemicFormula A V Extra :=
  φ ∧ ψ

/-- Disjunction `φ ∨ ψ` in `ℒ`. -/
@[expose] def fOr (φ ψ : EpistemicFormula A V Extra) : EpistemicFormula A V Extra :=
  φ ∨ ψ

/-- Implication `φ → ψ` in `ℒ`. -/
@[expose] def fImp (φ ψ : EpistemicFormula A V Extra) : EpistemicFormula A V Extra :=
  φ → ψ

/-- Bi-implication `φ ↔ ψ` in `ℒ`. -/
@[expose] def fIff (φ ψ : EpistemicFormula A V Extra) : EpistemicFormula A V Extra :=
  φ ↔ ψ

/-- Epistemic knowledge operator `K_a φ` (`main.tex:93,97`), defined as the dynamic box
for operator `EpistemicTempOp.know a`. -/
@[expose] def know (a : A) (φ : EpistemicFormula A V Extra) : EpistemicFormula A V Extra :=
  d[EpistemicTempOp.know a]φ

/-- Temporal eventuality operator `◇ φ` (`main.tex:93,97`), defined as the dynamic diamond
for operator `EpistemicTempOp.future`. -/
@[expose] def eventually (φ : EpistemicFormula A V Extra) : EpistemicFormula A V Extra :=
  d⟨EpistemicTempOp.future⟩φ

/-- Temporal always operator `□ φ := ¬ ◇ ¬ φ` (`main.tex:95`), definitionally equal to the
dynamic box for `EpistemicTempOp.future`. -/
@[expose] def always (φ : EpistemicFormula A V Extra) : EpistemicFormula A V Extra :=
  d[EpistemicTempOp.future]φ

/-- Forever choosing value `v`: `decide_a(v) := □ choose_a(v)` (`main.tex:134-135`). -/
@[expose] def decide (a : A) (v : V) : EpistemicFormula A V Extra :=
  always (chooseAtom a v)

/-- Finite conjunction `⋀_{i ∈ s} f i` as a formula in `ℒ`. -/
@[expose] noncomputable def bigAnd {ι : Type*} (s : Finset ι)
    (f : ι → EpistemicFormula A V Extra) : EpistemicFormula A V Extra :=
  ⋀(s.toList.map f)

/-- Finite disjunction `⋁_{i ∈ s} f i` as a formula in `ℒ`. -/
@[expose] noncomputable def bigOr {ι : Type*} (s : Finset ι)
    (f : ι → EpistemicFormula A V Extra) : EpistemicFormula A V Extra :=
  ⋁(s.toList.map f)

/-- Mutual knowledge `E_𝒜 φ := ⋀_{a ∈ 𝒜} K_a φ` (`main.tex:95`). -/
@[expose] noncomputable def mutualKnow [Fintype A] (φ : EpistemicFormula A V Extra) :
    EpistemicFormula A V Extra :=
  bigAnd Finset.univ fun a ↦ know a φ

end FormulaConstructors

/-- An interpreted system `ℐ` in the Runs-and-Systems framework (`main.tex:78-100`).
Global states form a type `G`, runs are infinite sequences `Cslib.ωSequence G`, each agent
has an equivalence indistinguishability relation `rel a` on `G`, every world `g : G` occurs on
some run at some time, `valuation` assigns a set of global states to each atom, and input
atoms `init_a(v)` are stable along every run. -/
structure InterpretedSystem (A : Type u) (V : Type v) (G : Type w) (Extra : Type x) where
  /-- Set of runs `Σ` of the system (`main.tex:86-87`). -/
  runs : Set (Cslib.ωSequence G)
  /-- Per-agent indistinguishability relation `ℛ_a ⊆ 𝒢 × 𝒢` (`main.tex:85`). -/
  relSet : A → Set (G × G)
  /-- Each indistinguishability relation `ℛ_a` is an equivalence relation (`main.tex:85`). -/
  rel_equiv : ∀ a, Equivalence (fun g₁ g₂ ↦ (g₁, g₂) ∈ relSet a)
  /-- Every global state `g ∈ 𝒢` is reached by some run `σ ∈ Σ` at some time `t ∈ ℕ`
  (`main.tex:87`). -/
  world_reachable : ∀ g : G, ∃ σ ∈ runs, ∃ t : ℕ, σ t = g
  /-- Propositional valuation `π : Prop → 2^𝒢` (`main.tex:97`). -/
  valuation : EpistemicAtom A V Extra → Set G
  /-- Input values are stable during every run: either `init_a(v)` holds at every time `t`
  on `σ`, or `¬ init_a(v)` holds at every time `t` on `σ` (`main.tex:100`). -/
  input_stable : ∀ σ ∈ runs, ∀ a v,
    (∀ t : ℕ, σ t ∈ valuation (.init a v)) ∨ (∀ t : ℕ, σ t ∉ valuation (.init a v))

namespace InterpretedSystem

variable {A : Type u} {V : Type v} {G : Type w} {Extra : Type x}

/-- Binary indistinguishability relation `(g₁, g₂) ∈ ℛ_a` (`main.tex:85`). -/
@[expose] def rel (I : InterpretedSystem A V G Extra) (a : A) (g₁ g₂ : G) : Prop :=
  (g₁, g₂) ∈ I.relSet a

/-- The unary Kripke frame on points `I.runs × ℕ` induced by an interpreted system `I`
(`main.tex:97`). -/
def toFrame (I : InterpretedSystem A V G Extra) :
    Frame (I.runs × ℕ) (τEpistemicTemp A) :=
  Frame.ofRelations fun
    | .know a, p₁, p₂ => I.rel a (p₁.1.1 p₁.2) (p₂.1.1 p₂.2)
    | .future, p₁, p₂ => p₁.1 = p₂.1 ∧ p₁.2 ≤ p₂.2

/-- The Kripke modal model (`Cslib.Logic.Modal.Model`) induced by an interpreted system `I`
(`main.tex:97`). -/
def toModalModel (I : InterpretedSystem A V G Extra) :
    Cslib.Logic.Modal.Model (I.runs × ℕ) (τEpistemicTemp A) (EpistemicAtom A V Extra) where
  toFrame := I.toFrame
  v p atom := p.1.1 p.2 ∈ I.valuation atom

/-- Pointwise satisfaction `(ℐ, σ, t) ⊨ φ` (`main.tex:97`), defined via
`Cslib.Logic.Modal.Satisfies` on `I.toModalModel`. -/
def SatisfiesPoint (I : InterpretedSystem A V G Extra) (σ : Cslib.ωSequence G)
    (hσ : σ ∈ I.runs) (t : ℕ) (φ : EpistemicFormula A V Extra) : Prop :=
  Cslib.Logic.Modal.Satisfies I.toModalModel (⟨σ, hσ⟩, t) φ

/-- Run validity `(ℐ, σ) ⊨ φ`, holding iff `(ℐ, σ, t) ⊨ φ` for all `t ∈ ℕ` (`main.tex:98`). -/
def ValidOnRun (I : InterpretedSystem A V G Extra) (σ : Cslib.ωSequence G)
    (hσ : σ ∈ I.runs) (φ : EpistemicFormula A V Extra) : Prop :=
  ∀ t : ℕ, I.SatisfiesPoint σ hσ t φ

/-- System validity `ℐ ⊨ φ`, holding iff `(ℐ, σ, t) ⊨ φ` for all `σ ∈ Σ` and `t ∈ ℕ`
(`main.tex:99`). -/
def Valid (I : InterpretedSystem A V G Extra) (φ : EpistemicFormula A V Extra) : Prop :=
  ∀ σ (hσ : σ ∈ I.runs), I.ValidOnRun σ hσ φ

/-- Characterization of run validity `(ℐ, σ) ⊨ φ`. -/
theorem validOnRun_iff {I : InterpretedSystem A V G Extra} {σ : Cslib.ωSequence G}
    {hσ : σ ∈ I.runs} {φ : EpistemicFormula A V Extra} :
    I.ValidOnRun σ hσ φ ↔ ∀ t : ℕ, I.SatisfiesPoint σ hσ t φ :=
  Iff.rfl

/-- Characterization of system validity `ℐ ⊨ φ`. -/
theorem valid_iff {I : InterpretedSystem A V G Extra} {φ : EpistemicFormula A V Extra} :
    I.Valid φ ↔ ∀ σ (hσ : σ ∈ I.runs) (t : ℕ), I.SatisfiesPoint σ hσ t φ :=
  Iff.rfl

section Semantics

variable {I : InterpretedSystem A V G Extra} {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ}

/-- Satisfaction of an atomic proposition at `(σ, t)` (`main.tex:97`). -/
@[simp]
theorem satisfiesPoint_atom_iff {p : EpistemicAtom A V Extra} :
    I.SatisfiesPoint σ hσ t (.atom p) ↔ σ t ∈ I.valuation p :=
  Iff.rfl

/-- Satisfaction of `init_a(v)` at `(σ, t)`. -/
@[simp]
theorem satisfiesPoint_initAtom_iff {a : A} {v : V} :
    I.SatisfiesPoint σ hσ t (initAtom a v) ↔ σ t ∈ I.valuation (.init a v) :=
  Iff.rfl

/-- Satisfaction of `choose_a(v)` at `(σ, t)`. -/
@[simp]
theorem satisfiesPoint_chooseAtom_iff {a : A} {v : V} :
    I.SatisfiesPoint σ hσ t (chooseAtom a v) ↔ σ t ∈ I.valuation (.choose a v) :=
  Iff.rfl

/-- Satisfaction of negation `¬ φ` at `(σ, t)`. -/
theorem satisfiesPoint_not_iff {φ : EpistemicFormula A V Extra} :
    I.SatisfiesPoint σ hσ t (fNot φ) ↔ ¬ I.SatisfiesPoint σ hσ t φ :=
  Iff.rfl

/-- Satisfaction of conjunction `φ ∧ ψ` at `(σ, t)`. -/
theorem satisfiesPoint_and_iff {φ ψ : EpistemicFormula A V Extra} :
    I.SatisfiesPoint σ hσ t (fAnd φ ψ) ↔
      I.SatisfiesPoint σ hσ t φ ∧ I.SatisfiesPoint σ hσ t ψ :=
  Satisfies.and_iff_and

/-- Satisfaction of disjunction `φ ∨ ψ` at `(σ, t)`. -/
theorem satisfiesPoint_or_iff {φ ψ : EpistemicFormula A V Extra} :
    I.SatisfiesPoint σ hσ t (fOr φ ψ) ↔
      I.SatisfiesPoint σ hσ t φ ∨ I.SatisfiesPoint σ hσ t ψ :=
  Iff.rfl

/-- Satisfaction of implication `φ → ψ` at `(σ, t)`. -/
theorem satisfiesPoint_imp_iff {φ ψ : EpistemicFormula A V Extra} :
    I.SatisfiesPoint σ hσ t (fImp φ ψ) ↔
      (I.SatisfiesPoint σ hσ t φ → I.SatisfiesPoint σ hσ t ψ) :=
  Satisfies.imp_iff_imp

/-- Satisfaction of bi-implication `φ ↔ ψ` at `(σ, t)`. -/
theorem satisfiesPoint_iff_iff {φ ψ : EpistemicFormula A V Extra} :
    I.SatisfiesPoint σ hσ t (fIff φ ψ) ↔
      (I.SatisfiesPoint σ hσ t φ ↔ I.SatisfiesPoint σ hσ t ψ) :=
  Satisfies.iff_iff_iff

/-- Satisfaction of knowledge `K_a φ` at `(σ, t)` (`main.tex:97`). -/
theorem satisfiesPoint_know_iff {a : A} {φ : EpistemicFormula A V Extra} :
    I.SatisfiesPoint σ hσ t (know a φ) ↔
      ∀ σ' (hσ' : σ' ∈ I.runs) (t' : ℕ),
        I.rel a (σ t) (σ' t') → I.SatisfiesPoint σ' hσ' t' φ := by
  change ⇓Modal[I.toModalModel, (⟨σ, hσ⟩, t) ⊨ d[EpistemicTempOp.know a]φ] ↔ _
  rw [Satisfies.dynBox_iff_forall]
  constructor
  · intro h σ' hσ' t' hrel
    exact h (⟨σ', hσ'⟩, t') hrel
  · rintro h ⟨⟨σ', hσ'⟩, t'⟩ hrel
    exact h σ' hσ' t' hrel

/-- Satisfaction of eventuality `◇ φ` at `(σ, t)` (`main.tex:97`). -/
theorem satisfiesPoint_eventually_iff {φ : EpistemicFormula A V Extra} :
    I.SatisfiesPoint σ hσ t (eventually φ) ↔
      ∃ t' : ℕ, t ≤ t' ∧ I.SatisfiesPoint σ hσ t' φ := by
  change ⇓Modal[I.toModalModel, (⟨σ, hσ⟩, t) ⊨ d⟨EpistemicTempOp.future⟩φ] ↔ _
  rw [Satisfies.dynDiamond_iff_exists]
  constructor
  · rintro ⟨⟨⟨σ', hσ'⟩, t'⟩, ⟨heq, hle⟩, hsat⟩
    have hσeq : σ = σ' := congrArg Subtype.val heq
    subst hσeq
    exact ⟨t', hle, hsat⟩
  · rintro ⟨t', hle, hsat⟩
    exact ⟨(⟨σ, hσ⟩, t'), ⟨rfl, hle⟩, hsat⟩

/-- Satisfaction of always `□ φ` at `(σ, t)` (`main.tex:95`). -/
theorem satisfiesPoint_always_iff {φ : EpistemicFormula A V Extra} :
    I.SatisfiesPoint σ hσ t (always φ) ↔
      ∀ t' : ℕ, t ≤ t' → I.SatisfiesPoint σ hσ t' φ := by
  change ⇓Modal[I.toModalModel, (⟨σ, hσ⟩, t) ⊨ d[EpistemicTempOp.future]φ] ↔ _
  rw [Satisfies.dynBox_iff_forall]
  constructor
  · intro h t' hle
    exact h (⟨σ, hσ⟩, t') ⟨rfl, hle⟩
  · rintro h ⟨⟨σ', hσ'⟩, t'⟩ ⟨heq, hle⟩
    have hσeq : σ = σ' := congrArg Subtype.val heq
    subst hσeq
    exact h t' hle

/-- Satisfaction of `decide_a(v) := □ choose_a(v)` at `(σ, t)` (`main.tex:134-135`). -/
theorem satisfiesPoint_decide_iff {a : A} {v : V} :
    I.SatisfiesPoint σ hσ t (decide a v) ↔
      ∀ t' : ℕ, t ≤ t' → I.SatisfiesPoint σ hσ t' (chooseAtom a v) :=
  satisfiesPoint_always_iff

/-- Satisfaction of a finite conjunction `⋀_{i ∈ s} f i` at `(σ, t)`. -/
theorem satisfiesPoint_bigAnd_iff {ι : Type*} {s : Finset ι}
    {f : ι → EpistemicFormula A V Extra} :
    I.SatisfiesPoint σ hσ t (bigAnd s f) ↔ ∀ i ∈ s, I.SatisfiesPoint σ hσ t (f i) := by
  change ⇓Modal[I.toModalModel, (⟨σ, hσ⟩, t) ⊨ ⋀(s.toList.map f)] ↔ _
  rw [Satisfies.finiteAnd_iff_forall]
  constructor
  · intro h i hi
    exact h (f i) (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
  · rintro h _ hmem
    rcases List.mem_map.mp hmem with ⟨i, hi, rfl⟩
    exact h i (Finset.mem_toList.mp hi)

/-- Satisfaction of a finite disjunction `⋁_{i ∈ s} f i` at `(σ, t)`. -/
theorem satisfiesPoint_bigOr_iff {ι : Type*} {s : Finset ι}
    {f : ι → EpistemicFormula A V Extra} :
    I.SatisfiesPoint σ hσ t (bigOr s f) ↔ ∃ i ∈ s, I.SatisfiesPoint σ hσ t (f i) := by
  change ⇓Modal[I.toModalModel, (⟨σ, hσ⟩, t) ⊨ ⋁(s.toList.map f)] ↔ _
  rw [Satisfies.finiteOr_iff_exists]
  constructor
  · rintro ⟨_, hmem, hsat⟩
    rcases List.mem_map.mp hmem with ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_toList.mp hi, hsat⟩
  · rintro ⟨i, hi, hsat⟩
    exact ⟨f i, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩, hsat⟩

/-- Satisfaction of mutual knowledge `E_𝒜 φ` at `(σ, t)` (`main.tex:95`). -/
theorem satisfiesPoint_mutualKnow_iff [Fintype A] {φ : EpistemicFormula A V Extra} :
    I.SatisfiesPoint σ hσ t (mutualKnow φ) ↔
      ∀ a : A, I.SatisfiesPoint σ hσ t (know a φ) := by
  simp only [mutualKnow, satisfiesPoint_bigAnd_iff, Finset.mem_univ, forall_const]

/-- Knowledge factivity (S5 axiom `T`): because `ℛ_a` is reflexive, `K_a φ` implies `φ`
(`main.tex:85,232`). -/
theorem satisfiesPoint_of_know {a : A} {φ : EpistemicFormula A V Extra}
    (h : I.SatisfiesPoint σ hσ t (know a φ)) : I.SatisfiesPoint σ hσ t φ :=
  (satisfiesPoint_know_iff.mp h) σ hσ t ((I.rel_equiv a).refl (σ t))

/-- Knowledge monotonicity under system validity (epistemic rule of necessitation / `K`). -/
theorem satisfiesPoint_know_mono {a : A} {φ ψ : EpistemicFormula A V Extra}
    (himp : I.Valid (fImp φ ψ)) (h : I.SatisfiesPoint σ hσ t (know a φ)) :
    I.SatisfiesPoint σ hσ t (know a ψ) := by
  rw [satisfiesPoint_know_iff] at h ⊢
  intro σ' hσ' t' hrel
  exact (satisfiesPoint_imp_iff.mp (himp σ' hσ' t')) (h σ' hσ' t' hrel)

/-- Mutual knowledge implies every individual agent's knowledge. -/
theorem satisfiesPoint_know_of_mutualKnow [Fintype A] {φ : EpistemicFormula A V Extra}
    (h : I.SatisfiesPoint σ hσ t (mutualKnow φ)) (a : A) :
    I.SatisfiesPoint σ hσ t (know a φ) :=
  satisfiesPoint_mutualKnow_iff.mp h a

/-- Factivity of mutual knowledge when the agent set is nonempty. -/
theorem satisfiesPoint_of_mutualKnow [Fintype A] [Nonempty A] {φ : EpistemicFormula A V Extra}
    (h : I.SatisfiesPoint σ hσ t (mutualKnow φ)) :
    I.SatisfiesPoint σ hσ t φ := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact satisfiesPoint_of_know (satisfiesPoint_know_of_mutualKnow h a)

/-- Input stability along a run transfers `init_a(v)` between any two time steps
(`main.tex:100`). -/
theorem satisfiesPoint_initAtom_iff_of_time {a : A} {v : V} (t₁ t₂ : ℕ) :
    I.SatisfiesPoint σ hσ t₁ (initAtom a v) ↔ I.SatisfiesPoint σ hσ t₂ (initAtom a v) := by
  rcases I.input_stable σ hσ a v with hall | hnone
  · simp only [satisfiesPoint_initAtom_iff, hall]
  · simp only [satisfiesPoint_initAtom_iff, hnone]

/-- Input atoms are temporally persistent: `ℐ ⊨ init_a(v) → □ init_a(v)` (`main.tex:100`). -/
theorem valid_initAtom_imp_always (I : InterpretedSystem A V G Extra) (a : A) (v : V) :
    I.Valid (fImp (initAtom a v) (always (initAtom a v))) := by
  intro σ hσ t
  rw [satisfiesPoint_imp_iff, satisfiesPoint_always_iff]
  intro h t' _
  exact (satisfiesPoint_initAtom_iff_of_time t t').mp h

end Semantics

end InterpretedSystem

section PropositionalEntailment

variable {A : Type u} {V : Type v} {Extra : Type x}

/-- Propositional evaluation of a formula under an atomic truth assignment `val` (treating
modal operators trivially via a single-world dead-end frame). Used to formalize propositional
entailment between modal-free primitive value formulas (`main.tex:112-128`). -/
def PropEval (val : EpistemicAtom A V Extra → Prop) : EpistemicFormula A V Extra → Prop
  | .atom p => val p
  | .false => False
  | .not φ => ¬ PropEval val φ
  | .or φ₁ φ₂ => PropEval val φ₁ ∨ PropEval val φ₂
  | .triangle _ _ => False

/-- Propositional entailment `φ →_prop ψ`: every atomic truth assignment satisfying `φ` also
satisfies `ψ`. -/
def PropEntails (φ ψ : EpistemicFormula A V Extra) : Prop :=
  ∀ val : EpistemicAtom A V Extra → Prop, PropEval val φ → PropEval val ψ

/-- Characterization of propositional entailment. -/
theorem propEntails_iff {φ ψ : EpistemicFormula A V Extra} :
    PropEntails φ ψ ↔
      ∀ val : EpistemicAtom A V Extra → Prop, PropEval val φ → PropEval val ψ :=
  Iff.rfl

/-- Propositional equivalence `φ ↔_prop ψ`: mutual propositional entailment. -/
def PropEquiv (φ ψ : EpistemicFormula A V Extra) : Prop :=
  PropEntails φ ψ ∧ PropEntails ψ φ

/-- Characterization of propositional equivalence. -/
theorem propEquiv_iff {φ ψ : EpistemicFormula A V Extra} :
    PropEquiv φ ψ ↔ PropEntails φ ψ ∧ PropEntails ψ φ :=
  Iff.rfl

/-- Propositional evaluation of an atomic proposition. -/
@[simp]
theorem propEval_atom (val : EpistemicAtom A V Extra → Prop) (p : EpistemicAtom A V Extra) :
    PropEval val (.atom p) ↔ val p :=
  Iff.rfl

/-- Propositional evaluation of `init_a(v)`. -/
@[simp]
theorem propEval_initAtom (val : EpistemicAtom A V Extra → Prop) (a : A) (v : V) :
    PropEval val (initAtom a v) ↔ val (.init a v) :=
  Iff.rfl

/-- Propositional evaluation of `⊤`. -/
@[simp]
theorem propEval_top (val : EpistemicAtom A V Extra → Prop) :
    PropEval val (⊤ : EpistemicFormula A V Extra) := by
  intro h
  exact h

/-- Propositional evaluation of conjunction `φ ∧ ψ`. -/
theorem propEval_and_iff (val : EpistemicAtom A V Extra → Prop)
    (φ ψ : EpistemicFormula A V Extra) :
    PropEval val (fAnd φ ψ) ↔ PropEval val φ ∧ PropEval val ψ := by
  change ¬ (¬ PropEval val φ ∨ ¬ PropEval val ψ) ↔ _
  tauto

/-- Propositional evaluation of a list conjunction `⋀ φs`. -/
theorem propEval_finiteAnd_iff (val : EpistemicAtom A V Extra → Prop)
    (φs : List (EpistemicFormula A V Extra)) :
    PropEval val (⋀φs) ↔ ∀ φ ∈ φs, PropEval val φ := by
  induction φs with
  | nil => simp [propEval_top]
  | cons φ rest ih =>
    rw [Cslib.Logic.finiteAnd_cons]
    change PropEval val (fAnd φ (⋀rest)) ↔ _
    rw [propEval_and_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

/-- Propositional evaluation of a finite conjunction `bigAnd s f`. -/
theorem propEval_bigAnd_iff {ι : Type*} (val : EpistemicAtom A V Extra → Prop)
    (s : Finset ι) (f : ι → EpistemicFormula A V Extra) :
    PropEval val (bigAnd s f) ↔ ∀ i ∈ s, PropEval val (f i) := by
  simp only [bigAnd, propEval_finiteAnd_iff, List.mem_map, Finset.mem_toList]
  constructor
  · intro h i hi
    exact h (f i) ⟨i, hi, rfl⟩
  · rintro h _ ⟨i, hi, rfl⟩
    exact h i hi

/-- Propositional entailment is reflexive. -/
theorem propEntails_refl (φ : EpistemicFormula A V Extra) : PropEntails φ φ :=
  fun _ h ↦ h

/-- Propositional entailment is transitive. -/
theorem propEntails_trans {φ ψ χ : EpistemicFormula A V Extra}
    (h₁ : PropEntails φ ψ) (h₂ : PropEntails ψ χ) : PropEntails φ χ :=
  fun val h ↦ h₂ val (h₁ val h)

end PropositionalEntailment

end Papers.arxiv_2403_01025

end
