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

public import Papers.arxiv_2403_01025.PrimitiveKnowledge
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Stabilizing Agreement and Sufficient Epistemic Conditions

This module formalizes Definitions 6–10, the explicit primitive-knowledge constructions
(`main.tex:130-132`), and the main theorem (Section 4, `main.tex:216-241`) of Cignarale,
Felber, and Rincon Galeana, *"A Sufficient Epistemic Condition for Solving Stabilizing
Agreement"* (`arXiv:2403.01025`, `main.tex`).

## Main definitions

- Definition 6 (`def:stabchoice`, `main.tex:137-168`): `StableChoice`, `ChoiceDeterminism`,
  `LocalStateIntrospection`, `PerfectInputRecall`, `StableChoiceSystem`.
- Definition 7 (`def:Ef_ST`, `main.tex:172-186`): `Agreement`, `Validity`,
  `IsConsistentWithStabilizingAgreement`.
- Definition 8 (`def:secdepthbr`, `main.tex:192-198`): `SecondDepthBroadcaster`.
- Definition 9 (`def:valselstrat`, `main.tex:202-205`): `ValueSelectionStrategy`.
- Definition 10 (`def:Largest_E_CC`, `main.tex:208-212`): `LargestMutuallyKnownChoice`,
  `LargestMutuallyKnownChoiceCondition`.
- Clarified hypotheses from Sections 2 and 4 prose: `PerfectRecall` (`main.tex:80`),
  `SecondOrderKnowledgeStability`, `SecondDepthStability` (`main.tex:230`),
  `ChoicePrecondition` (`main.tex:190`), and `PrimitiveKnowledgeChoice` (`main.tex:82,240`).

## Main results

- Existence, uniqueness, and explicit constructions for Definitions 2–5 (`main.tex:130-132`):
  `existsUnique_currentPrimitiveKnowledge`, `existsUnique_primitiveKnowledgeLimit`,
  `existsUnique_currentMutuallyKnownPrimitiveKnowledge`, and
  `existsUnique_mutuallyKnownPrimitiveKnowledgeLimit`.
- `PerfectRecall.perfectInputRecall` and `PerfectRecall.secondOrderKnowledgeStability`:
  standard Runs-and-Systems perfect recall implies both perfect input recall and stability
  of second-order mutual knowledge.
- `agreement_of_secondDepthStability`, `eventual_validity_of_secondDepthStability`,
  `stabilizingAgreement_of_secondDepthStability_and_precondition`,
  `stabilizingAgreement_of_perfectRecall_and_precondition`, and
  `stabilizingAgreement_of_perfectRecall_and_primitiveKnowledgeChoice`.
-/

public section

namespace Papers.arxiv_2403_01025

open Cslib

universe u v w x

section StableChoiceDefinitions

variable {A : Type u} {V : Type v} {G : Type w} {Extra : Type x}

/-- Formula for *Stable Choice* (`main.tex:144`):
`⋀_{a ∈ 𝒜} ⋁_{v ∈ 𝕍} ◇ decide_a(v)`. -/
noncomputable def stableChoiceFormula [Fintype A] [Fintype V] :
    EpistemicFormula A V Extra :=
  bigAnd Finset.univ fun a ↦ bigOr Finset.univ fun v ↦ eventually (decide a v)

/-- *Stable Choice* (`def:stabchoice`, `main.tex:142-145`): each agent eventually decides
some value forever. -/
def StableChoice [Fintype A] [Fintype V] (I : InterpretedSystem A V G Extra) : Prop :=
  I.Valid (stableChoiceFormula (A := A) (V := V) (Extra := Extra))

/-- Semantic characterization of `StableChoice`. -/
theorem stableChoice_iff [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra} :
    StableChoice I ↔
      ∀ σ (hσ : σ ∈ I.runs) (t : ℕ) (a : A),
        ∃ v : V, ∃ t' : ℕ, t ≤ t' ∧
          ∀ t'' : ℕ, t' ≤ t'' → I.SatisfiesPoint σ hσ t'' (chooseAtom a v) := by
  simp only [StableChoice, InterpretedSystem.valid_iff,
    stableChoiceFormula, InterpretedSystem.satisfiesPoint_bigAnd_iff,
    InterpretedSystem.satisfiesPoint_bigOr_iff, Finset.mem_univ, true_and, forall_const,
    InterpretedSystem.satisfiesPoint_eventually_iff, InterpretedSystem.satisfiesPoint_decide_iff]

/-- Formula for *Choice Determinism* (`eq:ChoiceDeterminism`, `main.tex:148-149`):
`⋀_{a ∈ 𝒜} ⋀_{v ∈ 𝕍} (choose_a(v) → ⋀_{w ∈ 𝕍 \ {v}} ¬ choose_a(w))`. -/
noncomputable def choiceDeterminismFormula [Fintype A] [Fintype V] :
    EpistemicFormula A V Extra :=
  bigAnd Finset.univ fun a ↦
    bigAnd Finset.univ fun v ↦
      fImp (chooseAtom a v)
        (bigAnd (@Finset.erase V (Classical.decEq V) Finset.univ v) fun w ↦
          fNot (chooseAtom a w))

/-- *Choice Determinism* (`def:stabchoice`, `main.tex:146-150`): each agent chooses at most
one value at any point in any run. -/
def ChoiceDeterminism [Fintype A] [Fintype V] (I : InterpretedSystem A V G Extra) : Prop :=
  I.Valid (choiceDeterminismFormula (A := A) (V := V) (Extra := Extra))

/-- Semantic characterization of `ChoiceDeterminism`. -/
theorem choiceDeterminism_iff [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra} :
    ChoiceDeterminism I ↔
      ∀ σ (hσ : σ ∈ I.runs) (t : ℕ) (a : A) (v w : V),
        v ≠ w → I.SatisfiesPoint σ hσ t (chooseAtom a v) →
          ¬ I.SatisfiesPoint σ hσ t (chooseAtom a w) := by
  simp only [ChoiceDeterminism, InterpretedSystem.valid_iff,
    choiceDeterminismFormula, InterpretedSystem.satisfiesPoint_bigAnd_iff,
    InterpretedSystem.satisfiesPoint_imp_iff, InterpretedSystem.satisfiesPoint_not_iff,
    Finset.mem_univ, forall_const]
  constructor
  · intro h σ hσ t a v w hne hv
    have hmem : w ∈ @Finset.erase V (Classical.decEq V) Finset.univ v :=
      (@Finset.mem_erase V (Classical.decEq V) w v Finset.univ).mpr ⟨hne.symm, Finset.mem_univ w⟩
    exact h σ hσ t a v hv w hmem
  · intro h σ hσ t a v hv w hmem
    have hne : w ≠ v := ((@Finset.mem_erase V (Classical.decEq V) w v Finset.univ).mp hmem).1
    exact h σ hσ t a v w hne.symm hv

/-- Under `ChoiceDeterminism`, any two values chosen simultaneously by agent `a` are equal. -/
theorem ChoiceDeterminism.eq_of_choose [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hCD : ChoiceDeterminism I)
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {a : A} {v w : V}
    (hv : I.SatisfiesPoint σ hσ t (chooseAtom a v))
    (hw : I.SatisfiesPoint σ hσ t (chooseAtom a w)) : v = w := by
  by_contra hne
  exact (choiceDeterminism_iff.mp hCD σ hσ t a v w hne hv) hw

/-- Formula for *Local State Introspection* (`def:stabchoice`, `main.tex:152-160`):
agents know their own initial value and have a unique initial value. -/
noncomputable def localStateIntrospectionFormula [Fintype A] [Fintype V] :
    EpistemicFormula A V Extra :=
  fAnd
    (bigAnd Finset.univ fun a ↦
      bigAnd Finset.univ fun v ↦ fImp (initAtom a v) (know a (initAtom a v)))
    (bigAnd Finset.univ fun a ↦
      bigOr Finset.univ fun v ↦
        fAnd (initAtom a v)
          (bigAnd (@Finset.erase V (Classical.decEq V) Finset.univ v) fun w ↦
            fNot (initAtom a w)))

/-- *Local State Introspection* (`def:stabchoice`, `main.tex:152-160`). -/
def LocalStateIntrospection [Fintype A] [Fintype V]
    (I : InterpretedSystem A V G Extra) : Prop :=
  I.Valid (localStateIntrospectionFormula (A := A) (V := V) (Extra := Extra))

/-- Semantic characterization of `LocalStateIntrospection`. -/
theorem localStateIntrospection_iff [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} :
    LocalStateIntrospection I ↔
      (∀ σ (hσ : σ ∈ I.runs) (t : ℕ) (a : A) (v : V),
        I.SatisfiesPoint σ hσ t (initAtom a v) →
          I.SatisfiesPoint σ hσ t (know a (initAtom a v))) ∧
      (∀ σ (hσ : σ ∈ I.runs) (t : ℕ) (a : A),
        ∃! v : V, I.SatisfiesPoint σ hσ t (initAtom a v)) := by
  simp only [LocalStateIntrospection, InterpretedSystem.valid_iff,
    localStateIntrospectionFormula, InterpretedSystem.satisfiesPoint_and_iff,
    InterpretedSystem.satisfiesPoint_bigAnd_iff, InterpretedSystem.satisfiesPoint_bigOr_iff,
    InterpretedSystem.satisfiesPoint_imp_iff, InterpretedSystem.satisfiesPoint_not_iff,
    Finset.mem_univ, true_and, forall_const]
  constructor
  · intro h
    refine ⟨fun σ hσ t a v hv ↦ (h σ hσ t).1 a v hv, fun σ hσ t a ↦ ?_⟩
    obtain ⟨v, hv, huniq⟩ := (h σ hσ t).2 a
    refine ⟨v, hv, fun w hw ↦ ?_⟩
    by_contra hne
    have hmem : w ∈ @Finset.erase V (Classical.decEq V) Finset.univ v :=
      (@Finset.mem_erase V (Classical.decEq V) w v Finset.univ).mpr ⟨hne, Finset.mem_univ w⟩
    exact huniq w hmem hw
  · rintro ⟨hknow, huniq⟩ σ hσ t
    refine ⟨fun a v hv ↦ hknow σ hσ t a v hv, fun a ↦ ?_⟩
    obtain ⟨v, hv, honly⟩ := huniq σ hσ t a
    refine ⟨v, hv, fun w hmem hw ↦ ?_⟩
    have hne : w ≠ v := ((@Finset.mem_erase V (Classical.decEq V) w v Finset.univ).mp hmem).1
    exact hne (honly w hw)

/-- Under `LocalStateIntrospection`, an agent knows its own initial value. -/
theorem LocalStateIntrospection.know_init_of_init [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {a : A} {v : V}
    (hv : I.SatisfiesPoint σ hσ t (initAtom a v)) :
    I.SatisfiesPoint σ hσ t (know a (initAtom a v)) :=
  (localStateIntrospection_iff.mp hLSI).1 σ hσ t a v hv

/-- Under `LocalStateIntrospection`, every agent has a unique initial value at `(σ, t)`. -/
theorem LocalStateIntrospection.existsUnique_init [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (t : ℕ) (a : A) :
    ∃! v : V, I.SatisfiesPoint σ hσ t (initAtom a v) :=
  (localStateIntrospection_iff.mp hLSI).2 σ hσ t a

/-- Under `LocalStateIntrospection`, two initial values for the same agent at `(σ, t)` coincide. -/
theorem LocalStateIntrospection.eq_of_init [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {a : A} {v₁ v₂ : V}
    (h₁ : I.SatisfiesPoint σ hσ t (initAtom a v₁))
    (h₂ : I.SatisfiesPoint σ hσ t (initAtom a v₂)) : v₁ = v₂ := by
  obtain ⟨v, _, huniq⟩ := hLSI.existsUnique_init σ hσ t a
  exact (huniq v₁ h₁).trans (huniq v₂ h₂).symm

/-- Under `LocalStateIntrospection` and input stability, knowledge of `init_b(v₁)` at `t₁` and
`init_b(v₂)` at `t₂` along the same run forces `v₁ = v₂`. -/
theorem LocalStateIntrospection.eq_of_know_init_times [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t₁ t₂ : ℕ} {a b : A} {v₁ v₂ : V}
    (h₁ : I.SatisfiesPoint σ hσ t₁ (know a (initAtom b v₁)))
    (h₂ : I.SatisfiesPoint σ hσ t₂ (know a (initAtom b v₂))) : v₁ = v₂ := by
  have hi₁ : I.SatisfiesPoint σ hσ t₁ (initAtom b v₁) :=
    InterpretedSystem.satisfiesPoint_of_know h₁
  have hi₂ : I.SatisfiesPoint σ hσ t₂ (initAtom b v₂) :=
    InterpretedSystem.satisfiesPoint_of_know h₂
  have hi₂' : I.SatisfiesPoint σ hσ t₁ (initAtom b v₂) :=
    (InterpretedSystem.satisfiesPoint_initAtom_iff_of_time t₂ t₁).mp hi₂
  exact hLSI.eq_of_init hi₁ hi₂'

/-- Formula for *Perfect Input Recall* (`eq:perfectrecall`, `main.tex:161-165`):
`⋀_{a ∈ 𝒜} ⋀_{φ ∈ Φ} (K_a φ → □ K_a φ)`. -/
noncomputable def perfectInputRecallFormula [Fintype A] [Fintype V] :
    EpistemicFormula A V Extra :=
  bigAnd Finset.univ fun a ↦
    bigAnd PrimitiveValueFormula.univFinset fun φ ↦
      fImp (know a (φ.toFormula (Extra := Extra)))
        (always (know a (φ.toFormula (Extra := Extra))))

/-- *Perfect Input Recall* (`def:stabchoice`, `eq:perfectrecall`, `main.tex:161-165`):
agents never forget primitive input knowledge. -/
def PerfectInputRecall [Fintype A] [Fintype V] (I : InterpretedSystem A V G Extra) : Prop :=
  I.Valid (perfectInputRecallFormula (A := A) (V := V) (Extra := Extra))

/-- Semantic characterization of `PerfectInputRecall`. -/
theorem perfectInputRecall_iff [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra} :
    PerfectInputRecall I ↔
      ∀ σ (hσ : σ ∈ I.runs) (t₁ t₂ : ℕ) (a : A) (φ : PrimitiveValueFormula A V),
        t₁ ≤ t₂ →
        I.SatisfiesPoint σ hσ t₁ (know a (φ.toFormula (Extra := Extra))) →
        I.SatisfiesPoint σ hσ t₂ (know a (φ.toFormula (Extra := Extra))) := by
  simp only [PerfectInputRecall, InterpretedSystem.valid_iff,
    perfectInputRecallFormula, InterpretedSystem.satisfiesPoint_bigAnd_iff,
    InterpretedSystem.satisfiesPoint_imp_iff, InterpretedSystem.satisfiesPoint_always_iff,
    Finset.mem_univ, PrimitiveValueFormula.mem_univFinset, forall_const]
  constructor
  · intro h σ hσ t₁ t₂ a φ hle hknow
    exact h σ hσ t₁ a φ hknow t₂ hle
  · intro h σ hσ t₁ a φ hknow t₂ hle
    exact h σ hσ t₁ t₂ a φ hle hknow

/-- Under `PerfectInputRecall`, knowledge of a single initial value `init_b(v)` is monotone
in time. -/
theorem PerfectInputRecall.know_init_mono [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hPIR : PerfectInputRecall I)
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t₁ t₂ : ℕ} {a b : A} {v : V}
    (hle : t₁ ≤ t₂) (hknow : I.SatisfiesPoint σ hσ t₁ (know a (initAtom b v))) :
    I.SatisfiesPoint σ hσ t₂ (know a (initAtom b v)) := by
  have hsing : I.SatisfiesPoint σ hσ t₁
      (know a ((PrimitiveValueFormula.singleton b v).toFormula (Extra := Extra))) :=
    PrimitiveValueFormula.satisfiesPoint_know_singleton_iff.mpr hknow
  have hsing₂ := perfectInputRecall_iff.mp hPIR σ hσ t₁ t₂ a
    (PrimitiveValueFormula.singleton b v) hle hsing
  exact PrimitiveValueFormula.satisfiesPoint_know_singleton_iff.mp hsing₂

/-- Definition 6 (`def:stabchoice`, `main.tex:137-168`): a *stable choice system* satisfies
Stable Choice, Choice Determinism, Local State Introspection, and Perfect Input Recall. -/
structure StableChoiceSystem [Fintype A] [Fintype V]
    (I : InterpretedSystem A V G Extra) : Prop where
  /-- Each agent eventually decides some value (`main.tex:144`). -/
  stableChoice : StableChoice I
  /-- Each agent chooses at most one value at any time (`main.tex:148-149`). -/
  choiceDeterminism : ChoiceDeterminism I
  /-- Agents know their own initial value and have a unique initial value (`main.tex:152-160`). -/
  localStateIntrospection : LocalStateIntrospection I
  /-- Agents never forget primitive input knowledge (`main.tex:161-165`). -/
  perfectInputRecall : PerfectInputRecall I

end StableChoiceDefinitions

section StabilityAndPerfectRecall

variable {A : Type u} {V : Type v} {G : Type w} {Extra : Type x}

/-- Standard Runs-and-Systems *Perfect Recall* (`main.tex:80`; Fagin–Halpern–Moses–Vardi):
if `(σ(t₂), σ'(t₂')) ∈ ℛ_a` and `t₁ ≤ t₂`, then there exists `t₁' ≤ t₂'` with
`(σ(t₁), σ'(t₁')) ∈ ℛ_a`. -/
def PerfectRecall (I : InterpretedSystem A V G Extra) : Prop :=
  ∀ (a : A) (σ : Cslib.ωSequence G) (_ : σ ∈ I.runs)
    (σ' : Cslib.ωSequence G) (_ : σ' ∈ I.runs) {t₁ t₂ t₂' : ℕ},
    t₁ ≤ t₂ → I.rel a (σ t₂) (σ' t₂') → ∃ t₁' : ℕ, t₁' ≤ t₂' ∧ I.rel a (σ t₁) (σ' t₁')

/-- Semantic characterization of `PerfectRecall`. -/
theorem perfectRecall_iff {I : InterpretedSystem A V G Extra} :
    PerfectRecall I ↔
      ∀ (a : A) (σ : Cslib.ωSequence G) (_ : σ ∈ I.runs)
        (σ' : Cslib.ωSequence G) (_ : σ' ∈ I.runs) {t₁ t₂ t₂' : ℕ},
        t₁ ≤ t₂ → I.rel a (σ t₂) (σ' t₂') → ∃ t₁' : ℕ, t₁' ≤ t₂' ∧ I.rel a (σ t₁) (σ' t₁') :=
  Iff.rfl

/-- Persistence of knowledge under `PerfectRecall`: if `ψ` is temporally persistent
(`ℐ ⊨ ψ → □ ψ`), then `K_a ψ` is also temporally persistent (`ℐ ⊨ K_a ψ → □ K_a ψ`). -/
theorem valid_know_imp_always_of_perfectRecall {I : InterpretedSystem A V G Extra}
    (hPR : PerfectRecall I) (a : A) {ψ : EpistemicFormula A V Extra}
    (hψ : I.Valid (fImp ψ (always ψ))) :
    I.Valid (fImp (know a ψ) (always (know a ψ))) := by
  rw [InterpretedSystem.valid_iff]
  intro σ hσ t₁
  rw [InterpretedSystem.satisfiesPoint_imp_iff, InterpretedSystem.satisfiesPoint_always_iff]
  intro hknow t₂ hle
  rw [InterpretedSystem.satisfiesPoint_know_iff] at hknow ⊢
  intro σ' hσ' t₂' hrel₂
  obtain ⟨t₁', hle', hrel₁⟩ := hPR a σ hσ σ' hσ' hle hrel₂
  have hsat₁ : I.SatisfiesPoint σ' hσ' t₁' ψ := hknow σ' hσ' t₁' hrel₁
  have halways : I.SatisfiesPoint σ' hσ' t₁' (always ψ) :=
    (InterpretedSystem.satisfiesPoint_imp_iff.mp
      (InterpretedSystem.valid_iff.mp hψ σ' hσ' t₁')) hsat₁
  exact (InterpretedSystem.satisfiesPoint_always_iff.mp halways) t₂' hle'

/-- Persistence of mutual knowledge under `PerfectRecall`: if `ψ` is persistent, then
`E_𝒜 ψ` is persistent. -/
theorem valid_mutualKnow_imp_always_of_perfectRecall [Fintype A]
    {I : InterpretedSystem A V G Extra} (hPR : PerfectRecall I)
    {ψ : EpistemicFormula A V Extra} (hψ : I.Valid (fImp ψ (always ψ))) :
    I.Valid (fImp (mutualKnow ψ) (always (mutualKnow ψ))) := by
  rw [InterpretedSystem.valid_iff]
  intro σ hσ t₁
  rw [InterpretedSystem.satisfiesPoint_imp_iff, InterpretedSystem.satisfiesPoint_always_iff]
  intro hE t₂ hle
  rw [InterpretedSystem.satisfiesPoint_mutualKnow_iff] at hE ⊢
  intro a
  have hka := InterpretedSystem.valid_iff.mp
    (valid_know_imp_always_of_perfectRecall hPR a hψ) σ hσ t₁
  exact (InterpretedSystem.satisfiesPoint_always_iff.mp
    ((InterpretedSystem.satisfiesPoint_imp_iff.mp hka) (hE a))) t₂ hle

/-- Formula for *Second-Order Knowledge Stability*:
`⋀_{a ∈ 𝒜} ⋀_{φ ∈ Φ} (K_a E_𝒜 φ → □ K_a E_𝒜 φ)`. -/
noncomputable def secondOrderKnowledgeStabilityFormula [Fintype A] [Fintype V] :
    EpistemicFormula A V Extra :=
  bigAnd Finset.univ fun a ↦
    bigAnd PrimitiveValueFormula.univFinset fun φ ↦
      fImp (know a (mutualKnow (φ.toFormula (Extra := Extra))))
        (always (know a (mutualKnow (φ.toFormula (Extra := Extra)))))

/-- *Second-Order Knowledge Stability*: knowledge of mutual primitive knowledge is
temporally persistent (`K_a E_𝒜 φ → □ K_a E_𝒜 φ` for all `a ∈ 𝒜`, `φ ∈ Φ`). -/
def SecondOrderKnowledgeStability [Fintype A] [Fintype V]
    (I : InterpretedSystem A V G Extra) : Prop :=
  I.Valid (secondOrderKnowledgeStabilityFormula (A := A) (V := V) (Extra := Extra))

/-- Semantic characterization of `SecondOrderKnowledgeStability`. -/
theorem secondOrderKnowledgeStability_iff [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} :
    SecondOrderKnowledgeStability I ↔
      ∀ σ (hσ : σ ∈ I.runs) (t₁ t₂ : ℕ) (a : A) (φ : PrimitiveValueFormula A V),
        t₁ ≤ t₂ →
        I.SatisfiesPoint σ hσ t₁ (know a (mutualKnow (φ.toFormula (Extra := Extra)))) →
        I.SatisfiesPoint σ hσ t₂ (know a (mutualKnow (φ.toFormula (Extra := Extra)))) := by
  simp only [SecondOrderKnowledgeStability, InterpretedSystem.valid_iff,
    secondOrderKnowledgeStabilityFormula,
    InterpretedSystem.satisfiesPoint_bigAnd_iff, InterpretedSystem.satisfiesPoint_imp_iff,
    InterpretedSystem.satisfiesPoint_always_iff, Finset.mem_univ,
    PrimitiveValueFormula.mem_univFinset, forall_const]
  constructor
  · intro h σ hσ t₁ t₂ a φ hle hsat
    exact h σ hσ t₁ a φ hsat t₂ hle
  · intro h σ hσ t₁ a φ hsat t₂ hle
    exact h σ hσ t₁ t₂ a φ hle hsat

/-- Formula for *Second-Depth Mutual Knowledge Stability* (the exact persistence step
invoked at `main.tex:230`):
`⋀_{φ ∈ Φ} (E_𝒜 E_𝒜 φ → □ E_𝒜 E_𝒜 φ)`. -/
noncomputable def secondDepthStabilityFormula [Fintype A] [Fintype V] :
    EpistemicFormula A V Extra :=
  bigAnd PrimitiveValueFormula.univFinset fun φ ↦
    fImp (mutualKnow (mutualKnow (φ.toFormula (Extra := Extra))))
      (always (mutualKnow (mutualKnow (φ.toFormula (Extra := Extra)))))

/-- *Second-Depth Mutual Knowledge Stability* (`main.tex:230`): second-depth mutual
knowledge of primitive value formulas is temporally persistent. -/
def SecondDepthStability [Fintype A] [Fintype V]
    (I : InterpretedSystem A V G Extra) : Prop :=
  I.Valid (secondDepthStabilityFormula (A := A) (V := V) (Extra := Extra))

/-- Semantic characterization of `SecondDepthStability`. -/
theorem secondDepthStability_iff [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} :
    SecondDepthStability I ↔
      ∀ σ (hσ : σ ∈ I.runs) (t₁ t₂ : ℕ) (φ : PrimitiveValueFormula A V),
        t₁ ≤ t₂ →
        I.SatisfiesPoint σ hσ t₁ (mutualKnow (mutualKnow (φ.toFormula (Extra := Extra)))) →
        I.SatisfiesPoint σ hσ t₂ (mutualKnow (mutualKnow (φ.toFormula (Extra := Extra)))) := by
  simp only [SecondDepthStability, InterpretedSystem.valid_iff,
    secondDepthStabilityFormula, InterpretedSystem.satisfiesPoint_bigAnd_iff,
    InterpretedSystem.satisfiesPoint_imp_iff, InterpretedSystem.satisfiesPoint_always_iff,
    PrimitiveValueFormula.mem_univFinset, forall_const]
  constructor
  · intro h σ hσ t₁ t₂ φ hle hsat
    exact h σ hσ t₁ φ hsat t₂ hle
  · intro h σ hσ t₁ φ hsat t₂ hle
    exact h σ hσ t₁ t₂ φ hle hsat

/-- `PerfectRecall` implies `PerfectInputRecall`. -/
theorem PerfectRecall.perfectInputRecall [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hPR : PerfectRecall I) :
    PerfectInputRecall I := by
  rw [perfectInputRecall_iff]
  intro σ hσ t₁ t₂ a φ hle hknow
  have hpersist := InterpretedSystem.valid_iff.mp
    (valid_know_imp_always_of_perfectRecall hPR a
      (PrimitiveValueFormula.valid_toFormula_imp_always I φ)) σ hσ t₁
  exact (InterpretedSystem.satisfiesPoint_always_iff.mp
    ((InterpretedSystem.satisfiesPoint_imp_iff.mp hpersist) hknow)) t₂ hle

/-- `PerfectRecall` implies `SecondOrderKnowledgeStability`. -/
theorem PerfectRecall.secondOrderKnowledgeStability [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hPR : PerfectRecall I) :
    SecondOrderKnowledgeStability I := by
  rw [secondOrderKnowledgeStability_iff]
  intro σ hσ t₁ t₂ a φ hle hsat
  have hE := valid_mutualKnow_imp_always_of_perfectRecall hPR
    (PrimitiveValueFormula.valid_toFormula_imp_always I φ)
  have hKE := InterpretedSystem.valid_iff.mp
    (valid_know_imp_always_of_perfectRecall hPR a hE) σ hσ t₁
  exact (InterpretedSystem.satisfiesPoint_always_iff.mp
    ((InterpretedSystem.satisfiesPoint_imp_iff.mp hKE) hsat)) t₂ hle

/-- `SecondOrderKnowledgeStability` implies `SecondDepthStability`. -/
theorem SecondOrderKnowledgeStability.secondDepthStability [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hStab : SecondOrderKnowledgeStability I) :
    SecondDepthStability I := by
  rw [secondDepthStability_iff]
  intro σ hσ t₁ t₂ φ hle hEE
  rw [InterpretedSystem.satisfiesPoint_mutualKnow_iff] at hEE ⊢
  intro a
  exact secondOrderKnowledgeStability_iff.mp hStab σ hσ t₁ t₂ a φ hle (hEE a)

/-- `PerfectRecall` implies `SecondDepthStability`. -/
theorem PerfectRecall.secondDepthStability [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hPR : PerfectRecall I) :
    SecondDepthStability I :=
  hPR.secondOrderKnowledgeStability.secondDepthStability

end StabilityAndPerfectRecall

section ExplicitConstructions

variable {A : Type u} {V : Type v} {G : Type w} {Extra : Type x}

/-- Explicit construction of `φ̄_{(a,σ,t)}` (`main.tex:130`) via `knownInitPairs`. -/
noncomputable def currentPrimitiveKnowledge [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (t : ℕ) (a : A) :
    PrimitiveValueFormula A V where
  pairs := knownInitPairs I σ hσ t a
  nonempty := by
    obtain ⟨v, hv, _⟩ := hLSI.existsUnique_init σ hσ t a
    exact ⟨(a, v), mem_knownInitPairs_iff.mpr (hLSI.know_init_of_init hv)⟩
  functional h₁ h₂ :=
    hLSI.eq_of_know_init_times (mem_knownInitPairs_iff.mp h₁) (mem_knownInitPairs_iff.mp h₂)

/-- `currentPrimitiveKnowledge` satisfies Definition 2 (`def:phibar`, `main.tex:112-114,130`). -/
theorem isCurrentPrimitiveKnowledge_currentPrimitiveKnowledge [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (t : ℕ) (a : A) :
    IsCurrentPrimitiveKnowledge I σ hσ t a (currentPrimitiveKnowledge hLSI σ hσ t a) := by
  refine ⟨?_, ?_⟩
  · rw [PrimitiveValueFormula.satisfiesPoint_know_toFormula_iff]
    intro b v hmem
    exact mem_knownInitPairs_iff.mp hmem
  · intro φ' hknow'
    rw [PrimitiveValueFormula.propEntails_toFormula_iff]
    intro p hp
    rcases p with ⟨b, v⟩
    exact mem_knownInitPairs_iff.mpr
      ((PrimitiveValueFormula.satisfiesPoint_know_toFormula_iff.mp hknow') b v hp)

/-- Existence and uniqueness of current primitive knowledge `φ̄_{(a,σ,t)}` under
`LocalStateIntrospection` (`def:phibar`, `main.tex:112-114,130`). -/
theorem existsUnique_currentPrimitiveKnowledge [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (t : ℕ) (a : A) :
    ∃! φ : PrimitiveValueFormula A V, IsCurrentPrimitiveKnowledge I σ hσ t a φ :=
  ⟨currentPrimitiveKnowledge hLSI σ hσ t a,
    isCurrentPrimitiveKnowledge_currentPrimitiveKnowledge hLSI σ hσ t a,
    fun _ h ↦ h.unique (isCurrentPrimitiveKnowledge_currentPrimitiveKnowledge hLSI σ hσ t a)⟩

/-- Explicit characterization of `φ̄_{(a,σ,t)}` (`main.tex:130`): any current primitive
knowledge formula has conjunct set equal to `knownInitPairs` (`𝕍_{(a,σ,t)}`). -/
theorem IsCurrentPrimitiveKnowledge.pairs_eq_knownInitPairs [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {a : A}
    {φ : PrimitiveValueFormula A V} (h : IsCurrentPrimitiveKnowledge I σ hσ t a φ) :
    φ.pairs = knownInitPairs I σ hσ t a :=
  congrArg PrimitiveValueFormula.pairs
    (h.unique (isCurrentPrimitiveKnowledge_currentPrimitiveKnowledge hLSI σ hσ t a))

/-- Explicit construction of `φ̄_{(a,σ)}` (`main.tex:130`) via `limitKnownInitPairs`. -/
noncomputable def primitiveKnowledgeLimit [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (a : A) :
    PrimitiveValueFormula A V where
  pairs := limitKnownInitPairs I σ hσ a
  nonempty := by
    obtain ⟨v, hv, _⟩ := hLSI.existsUnique_init σ hσ 0 a
    exact ⟨(a, v), mem_limitKnownInitPairs_iff.mpr ⟨0, hLSI.know_init_of_init hv⟩⟩
  functional h₁ h₂ := by
    obtain ⟨t₁, ht₁⟩ := mem_limitKnownInitPairs_iff.mp h₁
    obtain ⟨t₂, ht₂⟩ := mem_limitKnownInitPairs_iff.mp h₂
    exact hLSI.eq_of_know_init_times ht₁ ht₂

/-- `primitiveKnowledgeLimit` satisfies Definition 3 (`def:phibarlim`, `main.tex:117-119,130`)
under `LocalStateIntrospection` and `PerfectInputRecall`. -/
theorem isPrimitiveKnowledgeLimit_primitiveKnowledgeLimit [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (hPIR : PerfectInputRecall I) (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (a : A) :
    IsPrimitiveKnowledgeLimit I σ hσ a (primitiveKnowledgeLimit hLSI σ hσ a) := by
  classical
  refine ⟨?_, ?_⟩
  · let witnessTime : A × V → ℕ := fun p ↦
      if h : ∃ t : ℕ, I.SatisfiesPoint σ hσ t (know a (initAtom p.1 p.2)) then
        Classical.choose h
      else 0
    let t₀ : ℕ := (limitKnownInitPairs I σ hσ a).sup witnessTime
    have hall : ∀ t' : ℕ, t₀ ≤ t' →
        I.SatisfiesPoint σ hσ t'
          (know a ((primitiveKnowledgeLimit hLSI σ hσ a).toFormula (Extra := Extra))) := by
      intro t' ht'
      rw [PrimitiveValueFormula.satisfiesPoint_know_toFormula_iff]
      intro b v hmem
      have hex : ∃ t : ℕ, I.SatisfiesPoint σ hσ t (know a (initAtom b v)) :=
        mem_limitKnownInitPairs_iff.mp hmem
      have hspec : I.SatisfiesPoint σ hσ (Classical.choose hex) (know a (initAtom b v)) :=
        Classical.choose_spec hex
      have hle_wt : witnessTime (b, v) ≤ t₀ := Finset.le_sup (f := witnessTime) hmem
      have hwt_eq : witnessTime (b, v) = Classical.choose hex := by simp [witnessTime, hex]
      exact hPIR.know_init_mono (le_trans (hwt_eq ▸ hle_wt) ht') hspec
    rw [InterpretedSystem.validOnRun_iff]
    intro t
    rw [InterpretedSystem.satisfiesPoint_eventually_iff]
    exact ⟨max t t₀, le_max_left t t₀, hall (max t t₀) (le_max_right t t₀)⟩
  · intro t φ' hknow'
    rw [PrimitiveValueFormula.propEntails_toFormula_iff]
    intro p hp
    rcases p with ⟨b, v⟩
    exact mem_limitKnownInitPairs_iff.mpr
      ⟨t, (PrimitiveValueFormula.satisfiesPoint_know_toFormula_iff.mp hknow') b v hp⟩

/-- Existence and uniqueness of the primitive knowledge limit `φ̄_{(a,σ)}` under
`LocalStateIntrospection` and `PerfectInputRecall` (`def:phibarlim`, `main.tex:117-119,130`). -/
theorem existsUnique_primitiveKnowledgeLimit [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (hPIR : PerfectInputRecall I) (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (a : A) :
    ∃! φ : PrimitiveValueFormula A V, IsPrimitiveKnowledgeLimit I σ hσ a φ :=
  ⟨primitiveKnowledgeLimit hLSI σ hσ a,
    isPrimitiveKnowledgeLimit_primitiveKnowledgeLimit hLSI hPIR σ hσ a,
    fun _ h ↦ h.unique (isPrimitiveKnowledgeLimit_primitiveKnowledgeLimit hLSI hPIR σ hσ a)⟩

/-- Explicit characterization of `φ̄_{(a,σ)}` (`main.tex:130`): any primitive knowledge limit
formula has conjunct set equal to `limitKnownInitPairs` (`𝕍_{(a,σ)}`). -/
theorem IsPrimitiveKnowledgeLimit.pairs_eq_limitKnownInitPairs [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (hPIR : PerfectInputRecall I) {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {a : A}
    {φ : PrimitiveValueFormula A V} (h : IsPrimitiveKnowledgeLimit I σ hσ a φ) :
    φ.pairs = limitKnownInitPairs I σ hσ a :=
  congrArg PrimitiveValueFormula.pairs
    (h.unique (isPrimitiveKnowledgeLimit_primitiveKnowledgeLimit hLSI hPIR σ hσ a))

/-- Explicit construction of `φ*_{(a,σ,t)}` (`main.tex:132`) via `knownMutualInitPairs`. -/
noncomputable def currentMutuallyKnown [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (t : ℕ) (a : A)
    (hhas : I.SatisfiesPoint σ hσ t
      (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a)) :
    PrimitiveValueFormula A V where
  pairs := knownMutualInitPairs I σ hσ t a
  nonempty := by
    obtain ⟨φ, hφ⟩ := satisfiesPoint_hasMutuallyKnownPrimitiveFormula_iff.mp hhas
    obtain ⟨⟨b, v⟩, hmem⟩ := φ.nonempty
    exact ⟨(b, v), mem_knownMutualInitPairs_iff.mpr
      ((PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff.mp hφ) b v hmem)⟩
  functional h₁ h₂ := by
    have hE₁ := InterpretedSystem.satisfiesPoint_of_know (mem_knownMutualInitPairs_iff.mp h₁)
    have hE₂ := InterpretedSystem.satisfiesPoint_of_know (mem_knownMutualInitPairs_iff.mp h₂)
    exact hLSI.eq_of_know_init_times
      (InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE₁ a)
      (InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE₂ a)

/-- `currentMutuallyKnown` satisfies Definition 4 (`def:phistar`, `main.tex:122-124,132`). -/
theorem isCurrentMutuallyKnown_currentMutuallyKnown [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (t : ℕ) (a : A)
    (hhas : I.SatisfiesPoint σ hσ t
      (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a)) :
    IsCurrentMutuallyKnownPrimitiveKnowledge I σ hσ t a
      (currentMutuallyKnown hLSI σ hσ t a hhas) := by
  refine ⟨?_, ?_⟩
  · rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff]
    intro b v hmem
    exact mem_knownMutualInitPairs_iff.mp hmem
  · intro φ' hsat'
    rw [PrimitiveValueFormula.propEntails_toFormula_iff]
    intro p hp
    rcases p with ⟨b, v⟩
    exact mem_knownMutualInitPairs_iff.mpr
      ((PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff.mp hsat') b v hp)

/-- Existence and uniqueness of current mutually-known primitive knowledge `φ*_{(a,σ,t)}`
under `LocalStateIntrospection` (`def:phistar`, `main.tex:122-124,132`). -/
theorem existsUnique_currentMutuallyKnownPrimitiveKnowledge [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (t : ℕ) (a : A)
    (hhas : I.SatisfiesPoint σ hσ t
      (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a)) :
    ∃! φ : PrimitiveValueFormula A V,
      IsCurrentMutuallyKnownPrimitiveKnowledge I σ hσ t a φ :=
  ⟨currentMutuallyKnown hLSI σ hσ t a hhas,
    isCurrentMutuallyKnown_currentMutuallyKnown hLSI σ hσ t a hhas,
    fun _ h ↦ h.unique (isCurrentMutuallyKnown_currentMutuallyKnown hLSI σ hσ t a hhas)⟩

/-- Explicit characterization of `φ*_{(a,σ,t)}` (`main.tex:132`): any current mutually-known
primitive knowledge formula has conjunct set equal to `knownMutualInitPairs` (`𝕍*_{(a,σ,t)}`). -/
theorem IsCurrentMutuallyKnownPrimitiveKnowledge.pairs_eq_knownMutualInitPairs
    [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra}
    (hLSI : LocalStateIntrospection I) {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs}
    {t : ℕ} {a : A} {φ : PrimitiveValueFormula A V}
    (h : IsCurrentMutuallyKnownPrimitiveKnowledge I σ hσ t a φ) :
    φ.pairs = knownMutualInitPairs I σ hσ t a := by
  have hhas : I.SatisfiesPoint σ hσ t
      (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a) :=
    satisfiesPoint_hasMutuallyKnownPrimitiveFormula_iff.mpr ⟨φ, h.satisfies⟩
  exact congrArg PrimitiveValueFormula.pairs
    (h.unique (isCurrentMutuallyKnown_currentMutuallyKnown hLSI σ hσ t a hhas))

/-- Explicit construction of `φ*_{(a,σ)}` (`main.tex:132`) via `limitKnownMutualInitPairs`,
under `LocalStateIntrospection` and `SecondOrderKnowledgeStability`. -/
noncomputable def mutuallyKnownLimit [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (hStab : SecondOrderKnowledgeStability I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (a : A)
    (hhas : I.ValidOnRun σ hσ
      (eventually (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a))) :
    PrimitiveValueFormula A V where
  pairs := limitKnownMutualInitPairs I σ hσ a
  nonempty := by
    obtain ⟨t₀, _, ht₀⟩ := InterpretedSystem.satisfiesPoint_eventually_iff.mp
      (InterpretedSystem.validOnRun_iff.mp hhas 0)
    obtain ⟨φ, hφ⟩ := satisfiesPoint_hasMutuallyKnownPrimitiveFormula_iff.mp ht₀
    obtain ⟨⟨b, v⟩, hmem⟩ := φ.nonempty
    refine ⟨(b, v), mem_limitKnownMutualInitPairs_iff.mpr ?_⟩
    rw [InterpretedSystem.validOnRun_iff]
    intro t
    rw [InterpretedSystem.satisfiesPoint_eventually_iff]
    refine ⟨max t t₀, le_max_left t t₀, ?_⟩
    have hmono := secondOrderKnowledgeStability_iff.mp hStab σ hσ t₀ (max t t₀) a φ
      (le_max_right t t₀) hφ
    exact (PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff.mp hmono) b v hmem
  functional h₁ h₂ := by
    obtain ⟨t₁, _, ht₁⟩ := InterpretedSystem.satisfiesPoint_eventually_iff.mp
      (InterpretedSystem.validOnRun_iff.mp (mem_limitKnownMutualInitPairs_iff.mp h₁) 0)
    obtain ⟨t₂, _, ht₂⟩ := InterpretedSystem.satisfiesPoint_eventually_iff.mp
      (InterpretedSystem.validOnRun_iff.mp (mem_limitKnownMutualInitPairs_iff.mp h₂) 0)
    have hE₁ := InterpretedSystem.satisfiesPoint_of_know ht₁
    have hE₂ := InterpretedSystem.satisfiesPoint_of_know ht₂
    exact hLSI.eq_of_know_init_times
      (InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE₁ a)
      (InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE₂ a)

/-- `mutuallyKnownLimit` satisfies Definition 5 (`def:phistarlim`, `main.tex:126-128,132`)
under `LocalStateIntrospection` and `SecondOrderKnowledgeStability`. -/
theorem isMutuallyKnownLimit_mutuallyKnownLimit [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (hStab : SecondOrderKnowledgeStability I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (a : A)
    (hhas : I.ValidOnRun σ hσ
      (eventually (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a))) :
    IsMutuallyKnownPrimitiveKnowledgeLimit I σ hσ a
      (mutuallyKnownLimit hLSI hStab σ hσ a hhas) := by
  classical
  refine ⟨?_, ?_⟩
  · let witnessTime : A × V → ℕ := fun p ↦
      if h : ∃ t : ℕ, I.SatisfiesPoint σ hσ t (know a (mutualKnow (initAtom p.1 p.2))) then
        Classical.choose h
      else 0
    let t₀ : ℕ := (limitKnownMutualInitPairs I σ hσ a).sup witnessTime
    have hall : ∀ t' : ℕ, t₀ ≤ t' →
        I.SatisfiesPoint σ hσ t'
          (know a (mutualKnow
            ((mutuallyKnownLimit hLSI hStab σ hσ a hhas).toFormula (Extra := Extra)))) := by
      intro t' ht'
      rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff]
      intro b v hmem
      have hvalid := mem_limitKnownMutualInitPairs_iff.mp hmem
      obtain ⟨tw, _, htw⟩ := InterpretedSystem.satisfiesPoint_eventually_iff.mp
        (InterpretedSystem.validOnRun_iff.mp hvalid 0)
      have hex : ∃ t : ℕ, I.SatisfiesPoint σ hσ t (know a (mutualKnow (initAtom b v))) :=
        ⟨tw, htw⟩
      have hspec : I.SatisfiesPoint σ hσ (Classical.choose hex)
          (know a (mutualKnow (initAtom b v))) := Classical.choose_spec hex
      have hle_wt : witnessTime (b, v) ≤ t₀ := Finset.le_sup (f := witnessTime) hmem
      have hwt_eq : witnessTime (b, v) = Classical.choose hex := by simp [witnessTime, hex]
      have hsing : I.SatisfiesPoint σ hσ (Classical.choose hex)
          (know a (mutualKnow
            ((PrimitiveValueFormula.singleton b v).toFormula (Extra := Extra)))) :=
        PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff.mpr hspec
      have hmono := secondOrderKnowledgeStability_iff.mp hStab σ hσ (Classical.choose hex) t' a
        (PrimitiveValueFormula.singleton b v) (le_trans (hwt_eq ▸ hle_wt) ht') hsing
      exact PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff.mp hmono
    rw [InterpretedSystem.validOnRun_iff]
    intro t
    rw [InterpretedSystem.satisfiesPoint_eventually_iff]
    exact ⟨max t t₀, le_max_left t t₀, hall (max t t₀) (le_max_right t t₀)⟩
  · intro φ' hvalid'
    rw [PrimitiveValueFormula.propEntails_toFormula_iff]
    intro p hp
    rcases p with ⟨b, v⟩
    refine mem_limitKnownMutualInitPairs_iff.mpr ?_
    rw [InterpretedSystem.validOnRun_iff]
    intro t
    obtain ⟨t', hle, ht'⟩ := InterpretedSystem.satisfiesPoint_eventually_iff.mp
      (InterpretedSystem.validOnRun_iff.mp hvalid' t)
    rw [InterpretedSystem.satisfiesPoint_eventually_iff]
    exact ⟨t', hle,
      (PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff.mp ht') b v hp⟩

/-- Existence and uniqueness of the mutually-known primitive knowledge limit `φ*_{(a,σ)}`
under `LocalStateIntrospection` and `SecondOrderKnowledgeStability`
(`def:phistarlim`, `main.tex:126-128,132`). -/
theorem existsUnique_mutuallyKnownPrimitiveKnowledgeLimit [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    (hStab : SecondOrderKnowledgeStability I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) (a : A)
    (hhas : I.ValidOnRun σ hσ
      (eventually (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a))) :
    ∃! φ : PrimitiveValueFormula A V,
      IsMutuallyKnownPrimitiveKnowledgeLimit I σ hσ a φ :=
  ⟨mutuallyKnownLimit hLSI hStab σ hσ a hhas,
    isMutuallyKnownLimit_mutuallyKnownLimit hLSI hStab σ hσ a hhas,
    fun _ h ↦ h.unique (isMutuallyKnownLimit_mutuallyKnownLimit hLSI hStab σ hσ a hhas)⟩

/-- Explicit characterization of `φ*_{(a,σ)}` (`main.tex:132`): under
`LocalStateIntrospection` and `SecondOrderKnowledgeStability`, any mutually-known primitive
knowledge limit formula has conjunct set equal to `limitKnownMutualInitPairs`
(`𝕍*_{(a,σ)}`). -/
theorem IsMutuallyKnownPrimitiveKnowledgeLimit.pairs_eq_limitKnownMutualInitPairs
    [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra}
    (hLSI : LocalStateIntrospection I) (hStab : SecondOrderKnowledgeStability I)
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {a : A} {φ : PrimitiveValueFormula A V}
    (h : IsMutuallyKnownPrimitiveKnowledgeLimit I σ hσ a φ) :
    φ.pairs = limitKnownMutualInitPairs I σ hσ a := by
  have hhas : I.ValidOnRun σ hσ
      (eventually (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a)) := by
    rw [InterpretedSystem.validOnRun_iff]
    intro t
    obtain ⟨t', hle, ht'⟩ := InterpretedSystem.satisfiesPoint_eventually_iff.mp
      (InterpretedSystem.validOnRun_iff.mp h.satisfies t)
    rw [InterpretedSystem.satisfiesPoint_eventually_iff]
    exact ⟨t', hle, satisfiesPoint_hasMutuallyKnownPrimitiveFormula_iff.mpr ⟨φ, ht'⟩⟩
  exact congrArg PrimitiveValueFormula.pairs
    (h.unique (isMutuallyKnownLimit_mutuallyKnownLimit hLSI hStab σ hσ a hhas))

end ExplicitConstructions

section StabilizingAgreementDefinitions

variable {A : Type u} {V : Type v} {G : Type w} {Extra : Type x}

/-- Formula for *Agreement* (`def:Ef_ST`, `main.tex:176-179`):
`⋁_{v ∈ 𝕍} ⋀_{a ∈ 𝒜} ◇ decide_a(v)`. -/
noncomputable def agreementFormula [Fintype A] [Fintype V] :
    EpistemicFormula A V Extra :=
  bigOr Finset.univ fun v ↦ bigAnd Finset.univ fun a ↦ eventually (decide a v)

/-- *Agreement* (`def:Ef_ST`, `main.tex:176-179`): on every run there is a common value
that every agent eventually chooses forever. -/
def Agreement [Fintype A] [Fintype V] (I : InterpretedSystem A V G Extra) : Prop :=
  I.Valid (agreementFormula (A := A) (V := V) (Extra := Extra))

/-- Semantic characterization of `Agreement`. -/
theorem agreement_iff [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra} :
    Agreement I ↔
      ∀ σ (hσ : σ ∈ I.runs) (t : ℕ),
        ∃ v : V, ∀ a : A, ∃ t' : ℕ, t ≤ t' ∧
          ∀ t'' : ℕ, t' ≤ t'' → I.SatisfiesPoint σ hσ t'' (chooseAtom a v) := by
  simp only [Agreement, InterpretedSystem.valid_iff,
    agreementFormula, InterpretedSystem.satisfiesPoint_bigOr_iff,
    InterpretedSystem.satisfiesPoint_bigAnd_iff, Finset.mem_univ, true_and, forall_const,
    InterpretedSystem.satisfiesPoint_eventually_iff, InterpretedSystem.satisfiesPoint_decide_iff]

/-- `Agreement` immediately implies `StableChoice`. -/
theorem Agreement.stableChoice [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra}
    (hAgr : Agreement I) : StableChoice I := by
  rw [stableChoice_iff]
  intro σ hσ t a
  obtain ⟨v, hv⟩ := agreement_iff.mp hAgr σ hσ t
  exact ⟨v, hv a⟩

/-- Formula for *Validity* (`def:Ef_ST`, `main.tex:180-183`):
`⋀_{a ∈ 𝒜} ⋀_{v ∈ 𝕍} (choose_a(v) → K_a ⋁_{b ∈ 𝒜} init_b(v))`. -/
noncomputable def validityFormula [Fintype A] [Fintype V] :
    EpistemicFormula A V Extra :=
  bigAnd Finset.univ fun a ↦
    bigAnd Finset.univ fun v ↦
      fImp (chooseAtom a v) (know a (bigOr Finset.univ fun b ↦ initAtom b v))

/-- *Validity* (`def:Ef_ST`, `main.tex:180-183`): an agent can only choose a value that it
knows to be some agent's initial value. -/
def Validity [Fintype A] [Fintype V] (I : InterpretedSystem A V G Extra) : Prop :=
  I.Valid (validityFormula (A := A) (V := V) (Extra := Extra))

/-- Semantic characterization of `Validity`. -/
theorem validity_iff [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra} :
    Validity I ↔
      ∀ σ (hσ : σ ∈ I.runs) (t : ℕ) (a : A) (v : V),
        I.SatisfiesPoint σ hσ t (chooseAtom a v) →
        ∀ σ' (hσ' : σ' ∈ I.runs) (t' : ℕ),
          I.rel a (σ t) (σ' t') → ∃ b : A, I.SatisfiesPoint σ' hσ' t' (initAtom b v) := by
  simp only [Validity, InterpretedSystem.valid_iff,
    validityFormula, InterpretedSystem.satisfiesPoint_bigAnd_iff,
    InterpretedSystem.satisfiesPoint_imp_iff, InterpretedSystem.satisfiesPoint_know_iff,
    InterpretedSystem.satisfiesPoint_bigOr_iff, Finset.mem_univ, true_and, forall_const]

/-- Definition 7 (`def:Ef_ST`, `main.tex:172-186`): a *stable choice system* is consistent
with stabilizing agreement iff it satisfies both Agreement and Validity. -/
structure IsConsistentWithStabilizingAgreement [Fintype A] [Fintype V]
    (I : InterpretedSystem A V G Extra) : Prop extends StableChoiceSystem I where
  /-- Every agent eventually decides on a common value (`main.tex:176-179`). -/
  agreement : Agreement I
  /-- Agents only choose values known to be some agent's initial value (`main.tex:180-183`). -/
  validity : Validity I

/-- Formula for *The Second Depth Broadcaster Condition* (`def:secdepthbr`, `main.tex:192-198`):
`⋁_{a ∈ 𝒜} ⋀_{φ ∈ Φ} (K_a φ → ◇ E_𝒜 E_𝒜 φ)`. -/
noncomputable def secondDepthBroadcasterFormula [Fintype A] [Fintype V] :
    EpistemicFormula A V Extra :=
  bigOr Finset.univ fun a ↦
    bigAnd PrimitiveValueFormula.univFinset fun φ ↦
      fImp (know a (φ.toFormula (Extra := Extra)))
        (eventually (mutualKnow (mutualKnow (φ.toFormula (Extra := Extra)))))

/-- Definition 8 (`def:secdepthbr`, `main.tex:192-198`): *The Second Depth Broadcaster
Condition*. -/
def SecondDepthBroadcaster [Fintype A] [Fintype V]
    (I : InterpretedSystem A V G Extra) : Prop :=
  I.Valid (secondDepthBroadcasterFormula (A := A) (V := V) (Extra := Extra))

/-- Semantic characterization of `SecondDepthBroadcaster`. -/
theorem secondDepthBroadcaster_iff [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} :
    SecondDepthBroadcaster I ↔
      ∀ σ (hσ : σ ∈ I.runs) (t : ℕ),
        ∃ a : A, ∀ φ : PrimitiveValueFormula A V,
          I.SatisfiesPoint σ hσ t (know a (φ.toFormula (Extra := Extra))) →
          ∃ t' : ℕ, t ≤ t' ∧
            I.SatisfiesPoint σ hσ t'
              (mutualKnow (mutualKnow (φ.toFormula (Extra := Extra)))) := by
  simp only [SecondDepthBroadcaster, InterpretedSystem.valid_iff,
    secondDepthBroadcasterFormula, InterpretedSystem.satisfiesPoint_bigOr_iff,
    InterpretedSystem.satisfiesPoint_bigAnd_iff, InterpretedSystem.satisfiesPoint_imp_iff,
    InterpretedSystem.satisfiesPoint_eventually_iff, Finset.mem_univ,
    PrimitiveValueFormula.mem_univFinset, true_and, forall_const]

/-- By the pigeonhole principle on the finite agent set `𝒜` and infinite time `ℕ`,
`SecondDepthBroadcaster` yields an agent `a` who can lift its primitive knowledge to
eventual second-depth mutual knowledge infinitely often along any run `σ`
(`main.tex:193,222-226`). -/
theorem SecondDepthBroadcaster.exists_infinitelyOften_broadcaster [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hSDB : SecondDepthBroadcaster I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) :
    ∃ a : A, ∀ t₀ : ℕ, ∃ t₁ : ℕ, t₀ ≤ t₁ ∧
      ∀ φ : PrimitiveValueFormula A V,
        I.SatisfiesPoint σ hσ t₁ (know a (φ.toFormula (Extra := Extra))) →
        ∃ t₂ : ℕ, t₁ ≤ t₂ ∧
          I.SatisfiesPoint σ hσ t₂
            (mutualKnow (mutualKnow (φ.toFormula (Extra := Extra)))) := by
  by_contra hnone
  push Not at hnone
  choose bound hbound using hnone
  let T : ℕ := Finset.univ.sup bound
  obtain ⟨a, ha⟩ := secondDepthBroadcaster_iff.mp hSDB σ hσ T
  have hle : bound a ≤ T := Finset.le_sup (f := bound) (Finset.mem_univ a)
  obtain ⟨φ, hknow, hnot⟩ := hbound a T hle
  obtain ⟨t₂, hle₂, hEE⟩ := ha φ hknow
  exact hnot t₂ hle₂ hEE

/-- Definition 9 (`def:valselstrat`, `main.tex:202-205`): a *value selection strategy*
`f : Φ → 𝕍` satisfies `ℐ ⊨ φ → ⋁_{a ∈ 𝒜} init_a(f(φ))` for every `φ ∈ Φ`. -/
def ValueSelectionStrategy [Fintype A] (I : InterpretedSystem A V G Extra)
    (f : PrimitiveValueFormula A V → V) : Prop :=
  ∀ φ : PrimitiveValueFormula A V,
    I.Valid (fImp (φ.toFormula (Extra := Extra))
      (bigOr Finset.univ fun a ↦ initAtom a (f φ)))

/-- Semantic characterization of `ValueSelectionStrategy`. -/
theorem valueSelectionStrategy_iff [Fintype A] {I : InterpretedSystem A V G Extra}
    {f : PrimitiveValueFormula A V → V} :
    ValueSelectionStrategy I f ↔
      ∀ (φ : PrimitiveValueFormula A V) σ (hσ : σ ∈ I.runs) (t : ℕ),
        I.SatisfiesPoint σ hσ t (φ.toFormula (Extra := Extra)) →
        ∃ a : A, I.SatisfiesPoint σ hσ t (initAtom a (f φ)) := by
  simp only [ValueSelectionStrategy, InterpretedSystem.valid_iff,
    InterpretedSystem.satisfiesPoint_imp_iff, InterpretedSystem.satisfiesPoint_bigOr_iff,
    Finset.mem_univ, true_and]

/-- Definition 10 (`def:Largest_E_CC`, `main.tex:208-212`) with fixed value selection
strategy `f`: whenever `φ` is agent `a`'s current mutually-known primitive knowledge
`φ*_{(a,σ,t)}`, agent `a` chooses `f(φ)` at `(σ, t)`. -/
def LargestMutuallyKnownChoice [Fintype A] (I : InterpretedSystem A V G Extra)
    (f : PrimitiveValueFormula A V → V) : Prop :=
  ∀ σ (hσ : σ ∈ I.runs) (t : ℕ) (a : A) (φ : PrimitiveValueFormula A V),
    IsCurrentMutuallyKnownPrimitiveKnowledge I σ hσ t a φ →
    I.SatisfiesPoint σ hσ t (chooseAtom a (f φ))

/-- Semantic characterization of `LargestMutuallyKnownChoice`. -/
theorem largestMutuallyKnownChoice_iff [Fintype A] {I : InterpretedSystem A V G Extra}
    {f : PrimitiveValueFormula A V → V} :
    LargestMutuallyKnownChoice I f ↔
      ∀ σ (hσ : σ ∈ I.runs) (t : ℕ) (a : A) (φ : PrimitiveValueFormula A V),
        IsCurrentMutuallyKnownPrimitiveKnowledge I σ hσ t a φ →
        I.SatisfiesPoint σ hσ t (chooseAtom a (f φ)) :=
  Iff.rfl

/-- Under `LocalStateIntrospection`, `LargestMutuallyKnownChoice I f` is equivalent to the
formula-indexed statement `(ℐ, σ, t) ⊨ (⋁_{φ ∈ Φ} K_a E_𝒜 φ) → choose_a(f(φ*_{(a,σ,t)}))`
(`main.tex:211`). -/
theorem largestMutuallyKnownChoice_iff_currentMutuallyKnown [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} (hLSI : LocalStateIntrospection I)
    {f : PrimitiveValueFormula A V → V} :
    LargestMutuallyKnownChoice I f ↔
      ∀ σ (hσ : σ ∈ I.runs) (t : ℕ) (a : A)
        (hhas : I.SatisfiesPoint σ hσ t
          (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a)),
        I.SatisfiesPoint σ hσ t
          (chooseAtom a (f (currentMutuallyKnown hLSI σ hσ t a hhas))) := by
  constructor
  · intro h σ hσ t a hhas
    exact h σ hσ t a _ (isCurrentMutuallyKnown_currentMutuallyKnown hLSI σ hσ t a hhas)
  · intro h σ hσ t a φ hφ
    have hhas : I.SatisfiesPoint σ hσ t
        (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a) :=
      satisfiesPoint_hasMutuallyKnownPrimitiveFormula_iff.mpr ⟨φ, hφ.satisfies⟩
    have heq : φ = currentMutuallyKnown hLSI σ hσ t a hhas :=
      hφ.unique (isCurrentMutuallyKnown_currentMutuallyKnown hLSI σ hσ t a hhas)
    rw [heq]
    exact h σ hσ t a hhas

/-- Definition 10 (`def:Largest_E_CC`, `main.tex:208-212`): *The Largest Mutually-Known
Choice Condition* holds iff there exists a value selection strategy `f` satisfying
`LargestMutuallyKnownChoice I f`. -/
def LargestMutuallyKnownChoiceCondition [Fintype A]
    (I : InterpretedSystem A V G Extra) : Prop :=
  ∃ f : PrimitiveValueFormula A V → V,
    ValueSelectionStrategy I f ∧ LargestMutuallyKnownChoice I f

/-- Characterization of `LargestMutuallyKnownChoiceCondition`. -/
theorem largestMutuallyKnownChoiceCondition_iff [Fintype A]
    {I : InterpretedSystem A V G Extra} :
    LargestMutuallyKnownChoiceCondition I ↔
      ∃ f : PrimitiveValueFormula A V → V,
        ValueSelectionStrategy I f ∧ LargestMutuallyKnownChoice I f :=
  Iff.rfl

/-- Formula for *Choice Precondition* (Section 4 prose, `main.tex:190`: "it implicitly
implies a precondition for choosing a value"):
`⋀_{a ∈ 𝒜} ⋀_{v ∈ 𝕍} (choose_a(v) → ⋁_{φ ∈ Φ} K_a E_𝒜 φ)`. -/
noncomputable def choicePreconditionFormula [Fintype A] [Fintype V] :
    EpistemicFormula A V Extra :=
  bigAnd Finset.univ fun a ↦
    bigAnd Finset.univ fun v ↦
      fImp (chooseAtom a v)
        (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a)

/-- *Choice Precondition* (`main.tex:190`): an agent chooses a value only when it has some
mutually-known primitive knowledge. Combined with `ChoiceDeterminism` and
`LargestMutuallyKnownChoice`, this makes Definition 10 a biconditional. -/
def ChoicePrecondition [Fintype A] [Fintype V]
    (I : InterpretedSystem A V G Extra) : Prop :=
  I.Valid (choicePreconditionFormula (A := A) (V := V) (Extra := Extra))

/-- Semantic characterization of `ChoicePrecondition`. -/
theorem choicePrecondition_iff [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra} :
    ChoicePrecondition I ↔
      ∀ σ (hσ : σ ∈ I.runs) (t : ℕ) (a : A) (v : V),
        I.SatisfiesPoint σ hσ t (chooseAtom a v) →
        I.SatisfiesPoint σ hσ t
          (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a) := by
  simp only [ChoicePrecondition, InterpretedSystem.valid_iff,
    choicePreconditionFormula, InterpretedSystem.satisfiesPoint_bigAnd_iff,
    InterpretedSystem.satisfiesPoint_imp_iff, Finset.mem_univ, forall_const]

/-- Formula for *Primitive-Knowledge Choice* (Section 2, `main.tex:82`, and proof line 240:
"processes only choose values from their current primitive knowledge"):
`⋀_{a ∈ 𝒜} ⋀_{v ∈ 𝕍} (choose_a(v) → ⋁_{b ∈ 𝒜} K_a init_b(v))`. -/
noncomputable def primitiveKnowledgeChoiceFormula [Fintype A] [Fintype V] :
    EpistemicFormula A V Extra :=
  bigAnd Finset.univ fun a ↦
    bigAnd Finset.univ fun v ↦
      fImp (chooseAtom a v) (bigOr Finset.univ fun b ↦ know a (initAtom b v))

/-- *Primitive-Knowledge Choice* (`main.tex:82,240`): an agent only chooses values appearing
in its current primitive knowledge. -/
def PrimitiveKnowledgeChoice [Fintype A] [Fintype V]
    (I : InterpretedSystem A V G Extra) : Prop :=
  I.Valid (primitiveKnowledgeChoiceFormula (A := A) (V := V) (Extra := Extra))

/-- Semantic characterization of `PrimitiveKnowledgeChoice`. -/
theorem primitiveKnowledgeChoice_iff [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra} :
    PrimitiveKnowledgeChoice I ↔
      ∀ σ (hσ : σ ∈ I.runs) (t : ℕ) (a : A) (v : V),
        I.SatisfiesPoint σ hσ t (chooseAtom a v) →
        ∃ b : A, I.SatisfiesPoint σ hσ t (know a (initAtom b v)) := by
  simp only [PrimitiveKnowledgeChoice, InterpretedSystem.valid_iff,
    primitiveKnowledgeChoiceFormula, InterpretedSystem.satisfiesPoint_bigAnd_iff,
    InterpretedSystem.satisfiesPoint_imp_iff, InterpretedSystem.satisfiesPoint_bigOr_iff,
    Finset.mem_univ, true_and, forall_const]

end StabilizingAgreementDefinitions

section MainTheorems

variable {A : Type u} {V : Type v} {G : Type w} {Extra : Type x}

/-- Core synchronization lemma (`main.tex:222-236`): on any run `σ`, under
`LocalStateIntrospection`, `PerfectInputRecall`, `SecondDepthStability`, and
`SecondDepthBroadcaster`, there exist an agent `a` and time `t₂` such that for all `t' ≥ t₂`
and all agents `b`, `φ̄_{(a,σ)}` is `b`'s current mutually-known primitive knowledge
`φ*_{(b,σ,t')}`. -/
theorem exists_eventual_common_mutuallyKnown [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra}
    (hLSI : LocalStateIntrospection I)
    (hPIR : PerfectInputRecall I)
    (hSDS : SecondDepthStability I)
    (hSDB : SecondDepthBroadcaster I)
    (σ : Cslib.ωSequence G) (hσ : σ ∈ I.runs) :
    ∃ (a : A) (t₂ : ℕ), ∀ (t' : ℕ), t₂ ≤ t' → ∀ b : A,
      IsCurrentMutuallyKnownPrimitiveKnowledge I σ hσ t' b
        (primitiveKnowledgeLimit hLSI σ hσ a) := by
  -- Step 1: Select an infinitely-often broadcaster `a` via finite pigeonhole.
  obtain ⟨a, ha_io⟩ := hSDB.exists_infinitelyOften_broadcaster σ hσ
  let φbar := primitiveKnowledgeLimit hLSI σ hσ a
  have hφbar : IsPrimitiveKnowledgeLimit I σ hσ a φbar :=
    isPrimitiveKnowledgeLimit_primitiveKnowledgeLimit hLSI hPIR σ hσ a
  -- Step 2: Obtain a time `t₀` at which `a` knows `φ̄_{(a,σ)}`, then lift via `a` at `t₁ ≥ t₀`.
  obtain ⟨t₀, _, ht₀⟩ := InterpretedSystem.satisfiesPoint_eventually_iff.mp
    (InterpretedSystem.validOnRun_iff.mp hφbar.satisfies 0)
  obtain ⟨t₁, ht₀₁, ha_t₁⟩ := ha_io t₀
  have ht₁ : I.SatisfiesPoint σ hσ t₁ (know a (φbar.toFormula (Extra := Extra))) :=
    perfectInputRecall_iff.mp hPIR σ hσ t₀ t₁ a φbar ht₀₁ ht₀
  obtain ⟨t₂, _, ht₂⟩ := ha_t₁ φbar ht₁
  -- Step 3: For every `t' ≥ t₂` and every agent `b`, show `φ*_{(b,σ,t')} = φ̄_{(a,σ)}`.
  refine ⟨a, t₂, fun t' hle b ↦ ?_⟩
  have hEE : I.SatisfiesPoint σ hσ t'
      (mutualKnow (mutualKnow (φbar.toFormula (Extra := Extra)))) :=
    secondDepthStability_iff.mp hSDS σ hσ t₂ t' φbar hle ht₂
  have hKbE : I.SatisfiesPoint σ hσ t'
      (know b (mutualKnow (φbar.toFormula (Extra := Extra)))) :=
    InterpretedSystem.satisfiesPoint_know_of_mutualKnow hEE b
  have hhas : I.SatisfiesPoint σ hσ t'
      (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) b) :=
    satisfiesPoint_hasMutuallyKnownPrimitiveFormula_iff.mpr ⟨φbar, hKbE⟩
  let φstar := currentMutuallyKnown hLSI σ hσ t' b hhas
  have hφstar : IsCurrentMutuallyKnownPrimitiveKnowledge I σ hσ t' b φstar :=
    isCurrentMutuallyKnown_currentMutuallyKnown hLSI σ hσ t' b hhas
  -- `φ̄_{(a,σ)} →_prop φ*_{(b,σ,t')}` by factivity of `K_b` and maximality of `φ̄_{(a,σ)}`.
  have hKa_star : I.SatisfiesPoint σ hσ t' (know a (φstar.toFormula (Extra := Extra))) :=
    InterpretedSystem.satisfiesPoint_know_of_mutualKnow
      (InterpretedSystem.satisfiesPoint_of_know hφstar.satisfies) a
  have hent₁ : PropEntails (φbar.toFormula (Extra := Extra))
      (φstar.toFormula (Extra := Extra)) :=
    hφbar.strongest t' φstar hKa_star
  -- `φ*_{(b,σ,t')} →_prop φ̄_{(a,σ)}` by `K_b E_𝒜 φ̄_{(a,σ)}` and maximality of `φ*_{(b,σ,t')}`.
  have hent₂ : PropEntails (φstar.toFormula (Extra := Extra))
      (φbar.toFormula (Extra := Extra)) :=
    hφstar.strongest φbar hKbE
  have heq : φbar = φstar :=
    (PrimitiveValueFormula.propEquiv_toFormula_iff (Extra := Extra) φbar φstar).mp
      (propEquiv_iff.mpr ⟨hent₁, hent₂⟩)
  change IsCurrentMutuallyKnownPrimitiveKnowledge I σ hσ t' b φbar
  rw [heq]
  exact hφstar

/-- Agreement part of the Main Theorem (`main.tex:216-238`): `LocalStateIntrospection`,
`PerfectInputRecall`, `SecondDepthStability`, `SecondDepthBroadcaster`, and
`LargestMutuallyKnownChoiceCondition` entail `Agreement` (and hence `StableChoice`). -/
theorem agreement_of_secondDepthStability [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra}
    (hLSI : LocalStateIntrospection I)
    (hPIR : PerfectInputRecall I)
    (hSDS : SecondDepthStability I)
    (hSDB : SecondDepthBroadcaster I)
    (hLMK : LargestMutuallyKnownChoiceCondition I) : Agreement I := by
  obtain ⟨f, _, hchoice⟩ := hLMK
  rw [agreement_iff]
  intro σ hσ t
  obtain ⟨a, t₂, hsync⟩ :=
    exists_eventual_common_mutuallyKnown hLSI hPIR hSDS hSDB σ hσ
  refine ⟨f (primitiveKnowledgeLimit hLSI σ hσ a), fun b ↦ ?_⟩
  refine ⟨max t t₂, le_max_left t t₂, fun t'' ht'' ↦ ?_⟩
  exact hchoice σ hσ t'' b _ (hsync t'' (le_trans (le_max_right t t₂) ht'') b)

/-- Pointwise validity whenever `hasMutuallyKnownPrimitiveFormula` holds, under
`ChoiceDeterminism`, `LocalStateIntrospection`, and `LargestMutuallyKnownChoiceCondition`. -/
theorem validity_at_of_hasMutuallyKnown [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra}
    (hCD : ChoiceDeterminism I)
    (hLSI : LocalStateIntrospection I)
    (hLMK : LargestMutuallyKnownChoiceCondition I)
    {σ : Cslib.ωSequence G} {hσ : σ ∈ I.runs} {t : ℕ} {a : A} {v : V}
    (hhas : I.SatisfiesPoint σ hσ t
      (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) a))
    (hch : I.SatisfiesPoint σ hσ t (chooseAtom a v)) :
    I.SatisfiesPoint σ hσ t (know a (bigOr Finset.univ fun b ↦ initAtom b v)) := by
  obtain ⟨f, hf_val, hf_lmk⟩ := hLMK
  let φstar := currentMutuallyKnown hLSI σ hσ t a hhas
  have hφstar := isCurrentMutuallyKnown_currentMutuallyKnown hLSI σ hσ t a hhas
  have hch_f : I.SatisfiesPoint σ hσ t (chooseAtom a (f φstar)) :=
    hf_lmk σ hσ t a φstar hφstar
  have hv_eq : v = f φstar := hCD.eq_of_choose hch hch_f
  rw [hv_eq, InterpretedSystem.satisfiesPoint_know_iff]
  intro σ' hσ' t' hrel
  have hE : I.SatisfiesPoint σ' hσ' t' (mutualKnow (φstar.toFormula (Extra := Extra))) :=
    (InterpretedSystem.satisfiesPoint_know_iff.mp hφstar.satisfies) σ' hσ' t' hrel
  have hsat : I.SatisfiesPoint σ' hσ' t' (φstar.toFormula (Extra := Extra)) :=
    InterpretedSystem.satisfiesPoint_of_know
      (InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE a)
  exact (InterpretedSystem.satisfiesPoint_imp_iff.mp
    (InterpretedSystem.valid_iff.mp (hf_val φstar) σ' hσ' t')) hsat

/-- Even without `ChoicePrecondition`, `ChoiceDeterminism`, `LocalStateIntrospection`,
`PerfectInputRecall`, `SecondDepthStability`, `SecondDepthBroadcaster`, and
`LargestMutuallyKnownChoiceCondition` entail eventual persistent validity
(`ℐ ⊨ ◇ □ Validity`). -/
theorem eventual_validity_of_secondDepthStability [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra}
    (hCD : ChoiceDeterminism I)
    (hLSI : LocalStateIntrospection I)
    (hPIR : PerfectInputRecall I)
    (hSDS : SecondDepthStability I)
    (hSDB : SecondDepthBroadcaster I)
    (hLMK : LargestMutuallyKnownChoiceCondition I) :
    I.Valid (eventually (always (validityFormula (A := A) (V := V) (Extra := Extra)))) := by
  rw [InterpretedSystem.valid_iff]
  intro σ hσ t
  obtain ⟨a, t₂, hsync⟩ :=
    exists_eventual_common_mutuallyKnown hLSI hPIR hSDS hSDB σ hσ
  rw [InterpretedSystem.satisfiesPoint_eventually_iff]
  refine ⟨max t t₂, le_max_left t t₂, ?_⟩
  rw [InterpretedSystem.satisfiesPoint_always_iff]
  intro t' ht'
  simp only [validityFormula, InterpretedSystem.satisfiesPoint_bigAnd_iff,
    InterpretedSystem.satisfiesPoint_imp_iff, Finset.mem_univ, forall_const]
  intro b v hch
  have hhas : I.SatisfiesPoint σ hσ t'
      (hasMutuallyKnownPrimitiveFormula (V := V) (Extra := Extra) b) :=
    satisfiesPoint_hasMutuallyKnownPrimitiveFormula_iff.mpr
      ⟨primitiveKnowledgeLimit hLSI σ hσ a,
        (hsync t' (le_trans (le_max_right t t₂) ht') b).satisfies⟩
  exact validity_at_of_hasMutuallyKnown hCD hLSI hLMK hhas hch

/-- Validity part of the Main Theorem under `ChoicePrecondition` (`main.tex:190,240`). -/
theorem validity_of_choicePrecondition [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra}
    (hCD : ChoiceDeterminism I)
    (hLSI : LocalStateIntrospection I)
    (hLMK : LargestMutuallyKnownChoiceCondition I)
    (hPre : ChoicePrecondition I) : Validity I := by
  rw [validity_iff]
  intro σ hσ t a v hch
  have hhas := choicePrecondition_iff.mp hPre σ hσ t a v hch
  have hval := validity_at_of_hasMutuallyKnown hCD hLSI hLMK hhas hch
  intro σ' hσ' t' hrel
  have hdisj := (InterpretedSystem.satisfiesPoint_know_iff.mp hval) σ' hσ' t' hrel
  obtain ⟨b, _, hb⟩ := InterpretedSystem.satisfiesPoint_bigOr_iff.mp hdisj
  exact ⟨b, hb⟩

/-- Validity under `PrimitiveKnowledgeChoice` (`main.tex:82,240`). -/
theorem validity_of_primitiveKnowledgeChoice [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra}
    (hPKC : PrimitiveKnowledgeChoice I) : Validity I := by
  rw [validity_iff]
  intro σ hσ t a v hch σ' hσ' t' hrel
  obtain ⟨b, hb⟩ := primitiveKnowledgeChoice_iff.mp hPKC σ hσ t a v hch
  exact ⟨b, (InterpretedSystem.satisfiesPoint_know_iff.mp hb) σ' hσ' t' hrel⟩

/-- Sharp repaired Main Theorem (`main.tex:216-241`): combining `ChoiceDeterminism`,
`LocalStateIntrospection`, `PerfectInputRecall`, `SecondDepthStability` (`main.tex:230`),
`SecondDepthBroadcaster`, `LargestMutuallyKnownChoiceCondition`, and `ChoicePrecondition`
(`main.tex:190`) yields consistency with stabilizing agreement. -/
theorem stabilizingAgreement_of_secondDepthStability_and_precondition [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra}
    (hCD : ChoiceDeterminism I)
    (hLSI : LocalStateIntrospection I)
    (hPIR : PerfectInputRecall I)
    (hSDS : SecondDepthStability I)
    (hSDB : SecondDepthBroadcaster I)
    (hLMK : LargestMutuallyKnownChoiceCondition I)
    (hPre : ChoicePrecondition I) :
    IsConsistentWithStabilizingAgreement I := by
  have hAgr : Agreement I :=
    agreement_of_secondDepthStability hLSI hPIR hSDS hSDB hLMK
  exact
    { stableChoice := hAgr.stableChoice
      choiceDeterminism := hCD
      localStateIntrospection := hLSI
      perfectInputRecall := hPIR
      agreement := hAgr
      validity := validity_of_choicePrecondition hCD hLSI hLMK hPre }

/-- Repaired Main Theorem under standard Runs-and-Systems `PerfectRecall` (`main.tex:80`)
and `ChoicePrecondition` (`main.tex:190`): directly derives both `PerfectInputRecall` and
`SecondDepthStability` from `PerfectRecall`. -/
theorem stabilizingAgreement_of_perfectRecall_and_precondition [Fintype A] [Fintype V]
    {I : InterpretedSystem A V G Extra}
    (hCD : ChoiceDeterminism I)
    (hLSI : LocalStateIntrospection I)
    (hPR : PerfectRecall I)
    (hSDB : SecondDepthBroadcaster I)
    (hLMK : LargestMutuallyKnownChoiceCondition I)
    (hPre : ChoicePrecondition I) :
    IsConsistentWithStabilizingAgreement I :=
  stabilizingAgreement_of_secondDepthStability_and_precondition
    hCD hLSI hPR.perfectInputRecall hPR.secondDepthStability hSDB hLMK hPre

/-- Alternative repaired Main Theorem under `PerfectRecall` (`main.tex:80`) and
`PrimitiveKnowledgeChoice` (`main.tex:82,240`). -/
theorem stabilizingAgreement_of_perfectRecall_and_primitiveKnowledgeChoice
    [Fintype A] [Fintype V] {I : InterpretedSystem A V G Extra}
    (hCD : ChoiceDeterminism I)
    (hLSI : LocalStateIntrospection I)
    (hPR : PerfectRecall I)
    (hSDB : SecondDepthBroadcaster I)
    (hLMK : LargestMutuallyKnownChoiceCondition I)
    (hPKC : PrimitiveKnowledgeChoice I) :
    IsConsistentWithStabilizingAgreement I := by
  have hPIR := hPR.perfectInputRecall
  have hAgr : Agreement I :=
    agreement_of_secondDepthStability hLSI hPIR hPR.secondDepthStability hSDB hLMK
  exact
    { stableChoice := hAgr.stableChoice
      choiceDeterminism := hCD
      localStateIntrospection := hLSI
      perfectInputRecall := hPIR
      agreement := hAgr
      validity := validity_of_primitiveKnowledgeChoice hPKC }

end MainTheorems

end Papers.arxiv_2403_01025

end
