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

public import Papers.arxiv_2403_01025.StabilizingAgreement

/-!
# Counterexamples for Literal Statement Gaps and Aldinga–Beluga Witness

This module provides:

1. **Counterexample 1 (`counterexampleAgreementSystem`)**: a concrete 2-agent, 2-value, 3-run
   interpreted system satisfying *all five* literal hypotheses of the Main Theorem in
   `main.tex` (lines 216–219) — `ChoiceDeterminism`,
   `LocalStateIntrospection`, `PerfectInputRecall`, `SecondDepthBroadcaster`, and
   `LargestMutuallyKnownChoiceCondition` — together with `ChoicePrecondition` and `Validity`,
   yet violating `StableChoice` and `Agreement` because `PerfectInputRecall` does not entail
   `SecondDepthStability` (`main.tex:230`).
2. **Counterexample 2 (`counterexampleValiditySystem`)**: a concrete 2-agent, 2-value, 4-run
   interpreted system satisfying *all five* literal hypotheses of the Main Theorem **and**
   full `PerfectRecall` (hence `SecondDepthStability`, `StableChoice`, and `Agreement`), yet
   violating `Validity` because the one-way implication in Definition 10 (`main.tex:211`)
   imposes no precondition before mutual knowledge is reached.
3. **Intended-Domain Joint Non-Vacuity Witness (`aldingaBelugaSystem`)**: a concrete
   2-agent (`Fin 2`), 2-value (`Fin 2`), 12-run model of the Aldinga & Beluga dragon-valley
   scenario (`main.tex:59-64`) satisfying all hypotheses of
   `stabilizingAgreement_of_perfectRecall_and_precondition`, exhibiting private initial values
   at `t = 0`, first-order mutual knowledge without second-order mutual knowledge and a
   tentative choice that is later revised at `t = 1`, and stabilizing agreement from `t = 2`.

## Main results

- `counterexample_agreement_without_secondDepthStability`
- `counterexample_validity_without_choicePrecondition`
- `aldingaBeluga_joint_witness`, `aldingaBeluga_first_not_second_order_t1`,
  `aldingaBeluga_choice_revision`
-/

public section

namespace Papers.arxiv_2403_01025

open Cslib

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  omega

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  omega

section MaxStrategy

/-- Maximum value selection strategy on `Fin 2`: selects `1` if any agent has initial value `1`
in `φ`, and `0` otherwise (`main.tex:200`). -/
def maxStrategy (φ : PrimitiveValueFormula (Fin 2) (Fin 2)) : Fin 2 :=
  if (0, (1 : Fin 2)) ∈ φ.pairs ∨ (1, (1 : Fin 2)) ∈ φ.pairs then 1 else 0

/-- `maxStrategy` is a `ValueSelectionStrategy` in every interpreted system over `Fin 2`. -/
theorem valueSelectionStrategy_maxStrategy {G : Type*} {Extra : Type*}
    (I : InterpretedSystem (Fin 2) (Fin 2) G Extra) :
    ValueSelectionStrategy I maxStrategy := by
  rw [valueSelectionStrategy_iff]
  intro φ σ hσ t hsat
  rw [PrimitiveValueFormula.satisfiesPoint_toFormula_iff] at hsat
  by_cases h1 : (0, (1 : Fin 2)) ∈ φ.pairs ∨ (1, (1 : Fin 2)) ∈ φ.pairs
  · have hmax : maxStrategy φ = 1 := by simp [maxStrategy, h1]
    rw [hmax]
    rcases h1 with h01 | h11
    · exact ⟨0, hsat 0 1 h01⟩
    · exact ⟨1, hsat 1 1 h11⟩
  · have hmax : maxStrategy φ = 0 := by simp [maxStrategy, h1]
    rw [hmax]
    obtain ⟨⟨a, v⟩, hmem⟩ := φ.nonempty
    rcases fin2_cases v with rfl | rfl
    · exact ⟨a, hsat a 0 hmem⟩
    · exfalso
      rcases fin2_cases a with rfl | rfl
      · exact h1 (Or.inl hmem)
      · exact h1 (Or.inr hmem)

private lemma maxStrategy_eq_of_only_0 {φ : PrimitiveValueFormula (Fin 2) (Fin 2)} {v₀ : Fin 2}
    (h0 : (0, v₀) ∈ φ.pairs) (hno1 : ∀ w, (1, w) ∉ φ.pairs) : maxStrategy φ = v₀ := by
  rcases fin2_cases v₀ with rfl | rfl
  · have hne : ¬ ((0, (1 : Fin 2)) ∈ φ.pairs ∨ (1, (1 : Fin 2)) ∈ φ.pairs) := by
      rintro (hc | hc)
      · exact absurd (φ.functional hc h0) (by decide)
      · exact hno1 1 hc
    simp [maxStrategy, hne]
  · simp [maxStrategy, h0]

private lemma maxStrategy_eq_of_only_1 {φ : PrimitiveValueFormula (Fin 2) (Fin 2)} {v₁ : Fin 2}
    (h1 : (1, v₁) ∈ φ.pairs) (hno0 : ∀ w, (0, w) ∉ φ.pairs) : maxStrategy φ = v₁ := by
  rcases fin2_cases v₁ with rfl | rfl
  · have hne : ¬ ((0, (1 : Fin 2)) ∈ φ.pairs ∨ (1, (1 : Fin 2)) ∈ φ.pairs) := by
      rintro (hc | hc)
      · exact hno0 1 hc
      · exact absurd (φ.functional hc h1) (by decide)
    simp [maxStrategy, hne]
  · simp [maxStrategy, h1]

private lemma maxStrategy_eq_max_of_both {φ : PrimitiveValueFormula (Fin 2) (Fin 2)}
    {v₀ v₁ : Fin 2} (h0 : (0, v₀) ∈ φ.pairs) (h1 : (1, v₁) ∈ φ.pairs) :
    maxStrategy φ = max v₀ v₁ := by
  rcases fin2_cases v₀ with rfl | rfl <;> rcases fin2_cases v₁ with rfl | rfl
  · have hne : ¬ ((0, (1 : Fin 2)) ∈ φ.pairs ∨ (1, (1 : Fin 2)) ∈ φ.pairs) := by
      rintro (hc | hc)
      · exact absurd (φ.functional hc h0) (by decide)
      · exact absurd (φ.functional hc h1) (by decide)
    simp [maxStrategy, hne]
  · simp [maxStrategy, h1]
  · simp [maxStrategy, h0]
  · simp [maxStrategy, h0]

end MaxStrategy

section CounterexampleAgreement

/-- Run `r` in the 3-run Agreement counterexample system: `σ_r(t) = (r, t)`. -/
def ceAgrRun (r : Fin 3) : Cslib.ωSequence (Fin 3 × ℕ) :=
  Cslib.ωSequence.mk fun t ↦ (r, t)

/-- Initial values in `counterexampleAgreementSystem`: agent `0` always has `0`; agent `1`
has `1` on runs `0, 1` and `0` on run `2`. -/
def ceAgrInit (r : Fin 3) (a : Fin 2) : Fin 2 :=
  match a with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => if r = 2 then 0 else 1

/-- Local observations inducing equivalence relations in `counterexampleAgreementSystem`.
Agent `0` always separates run `0` from `{1, 2}`. Agent `1` separates all 3 runs at even
times, but merges `{0, 1}` at odd times — preserving `PerfectInputRecall` while breaking
`SecondDepthStability`. -/
def ceAgrObs (a : Fin 2) (g : Fin 3 × ℕ) : Fin 3 × ℕ :=
  match a with
  | ⟨0, _⟩ => (if g.1 = 0 then 0 else 1, g.2)
  | ⟨1, _⟩ => (if g.2 % 2 = 0 then g.1 else if g.1 = 2 then 2 else 0, g.2)

/-- Deterministic choice function in `counterexampleAgreementSystem`: equals
`maxStrategy φ*_{(a,σ,t)}` at every point. -/
def ceAgrChoose (a : Fin 2) (g : Fin 3 × ℕ) : Fin 2 :=
  if g.1 = 0 ∧ (a = 0 ∨ g.2 % 2 = 0) then 1 else 0

/-- Concrete 3-run interpreted system refuting Agreement and Stable Choice when only
`PerfectInputRecall` (not `SecondDepthStability` / `PerfectRecall`) is assumed. -/
def counterexampleAgreementSystem :
    InterpretedSystem (Fin 2) (Fin 2) (Fin 3 × ℕ) Empty where
  runs := {σ | ∃ r : Fin 3, σ = ceAgrRun r}
  relSet a := {p | ceAgrObs a p.1 = ceAgrObs a p.2}
  rel_equiv _ := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  world_reachable g := ⟨ceAgrRun g.1, ⟨g.1, rfl⟩, g.2, rfl⟩
  valuation
    | .init a v => {g | v = ceAgrInit g.1 a}
    | .choose a v => {g | v = ceAgrChoose a g}
    | .extra p => p.elim
  input_stable σ hσ a v := by
    rcases hσ with ⟨r, rfl⟩
    by_cases h : v = ceAgrInit r a
    · exact Or.inl fun _ ↦ h
    · exact Or.inr fun _ ↦ h

private lemma ceAgrRun_mem (r : Fin 3) :
    ceAgrRun r ∈ counterexampleAgreementSystem.runs :=
  ⟨r, rfl⟩

private lemma ceAgr_mem_runs {σ : Cslib.ωSequence (Fin 3 × ℕ)}
    (hσ : σ ∈ counterexampleAgreementSystem.runs) : ∃ r : Fin 3, σ = ceAgrRun r :=
  hσ

private lemma ceAgr_init_iff (r : Fin 3) (t : ℕ) (a v : Fin 2) :
    counterexampleAgreementSystem.SatisfiesPoint (ceAgrRun r) (ceAgrRun_mem r) t
        (initAtom a v) ↔ v = ceAgrInit r a := by
  rw [InterpretedSystem.satisfiesPoint_initAtom_iff]
  rfl

private lemma ceAgr_choose_iff (r : Fin 3) (t : ℕ) (a v : Fin 2) :
    counterexampleAgreementSystem.SatisfiesPoint (ceAgrRun r) (ceAgrRun_mem r) t
        (chooseAtom a v) ↔ v = ceAgrChoose a (r, t) := by
  rw [InterpretedSystem.satisfiesPoint_chooseAtom_iff]
  rfl

private lemma ceAgr_obs0_eq {r r' : Fin 3} {t t' : ℕ}
    (h : ceAgrObs 0 (r, t) = ceAgrObs 0 (r', t')) :
    (r = 0 ↔ r' = 0) ∧ t = t' := by
  simp only [ceAgrObs, Prod.mk.injEq] at h
  refine ⟨?_, h.2⟩
  rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases r' with rfl | rfl | rfl <;>
    simp_all

private lemma ceAgr_obs1_eq {r r' : Fin 3} {t t' : ℕ}
    (h : ceAgrObs 1 (r, t) = ceAgrObs 1 (r', t')) :
    (t % 2 = 0 → r = r') ∧ (r = 2 ↔ r' = 2) ∧ t = t' := by
  simp only [ceAgrObs, Prod.mk.injEq] at h
  have ht : t = t' := h.2
  subst ht
  refine ⟨fun hev ↦ ?_, ?_, rfl⟩
  · simpa [hev] using h.1
  · by_cases hev : t % 2 = 0
    · have hr : r = r' := by simpa [hev] using h.1
      rw [hr]
    · have h1 : (if r = 2 then (2 : Fin 3) else 0) = if r' = 2 then 2 else 0 := by
        simpa [hev] using h.1
      rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases r' with rfl | rfl | rfl <;>
        simp_all

private lemma ceAgr_know_init_iff (r : Fin 3) (t : ℕ) (a b v : Fin 2) :
    counterexampleAgreementSystem.SatisfiesPoint (ceAgrRun r) (ceAgrRun_mem r) t
        (know a (initAtom b v)) ↔
      (b = 0 ∧ v = 0) ∨
      (b = 1 ∧ ((a = 0 ∧ r = 0 ∧ v = 1) ∨ (a = 1 ∧ v = ceAgrInit r 1))) := by
  rw [InterpretedSystem.satisfiesPoint_know_iff]
  constructor
  · intro h
    have hself : v = ceAgrInit r b :=
      (ceAgr_init_iff r t b v).mp (h (ceAgrRun r) (ceAgrRun_mem r) t rfl)
    rcases fin2_cases b with rfl | rfl
    · exact Or.inl ⟨rfl, hself⟩
    · right
      refine ⟨rfl, ?_⟩
      rcases fin2_cases a with rfl | rfl
      · left
        have hr0 : r = 0 := by
          by_contra hr0
          have h12 : ceAgrObs 0 (r, t) = ceAgrObs 0 (1, t) := by simp [ceAgrObs, hr0]
          have h22 : ceAgrObs 0 (r, t) = ceAgrObs 0 (2, t) := by simp [ceAgrObs, hr0]
          have hv1 : v = 1 :=
            (ceAgr_init_iff 1 t 1 v).mp (h (ceAgrRun 1) (ceAgrRun_mem 1) t h12)
          have hv2 : v = 0 :=
            (ceAgr_init_iff 2 t 1 v).mp (h (ceAgrRun 2) (ceAgrRun_mem 2) t h22)
          exact absurd (hv1.symm.trans hv2) (by decide)
        refine ⟨rfl, hr0, ?_⟩
        simpa [ceAgrInit, hr0] using hself
      · exact Or.inr ⟨rfl, hself⟩
  · intro h σ' hσ' t' hrel
    obtain ⟨r', rfl⟩ := ceAgr_mem_runs hσ'
    rw [ceAgr_init_iff]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · have hr' : r' = 0 := (ceAgr_obs0_eq hrel).1.mp rfl
      simp [ceAgrInit, hr']
    · have h2 : r = 2 ↔ r' = 2 := (ceAgr_obs1_eq hrel).2.1
      simp only [ceAgrInit]
      by_cases hr2 : r = 2
      · have hr'2 : r' = 2 := h2.mp hr2
        simp [hr2, hr'2]
      · have hr'2 : r' ≠ 2 := fun h' ↦ hr2 (h2.mpr h')
        simp [hr2, hr'2]

private lemma ceAgr_know_mutualKnow_init_iff (r : Fin 3) (t : ℕ) (a b v : Fin 2) :
    counterexampleAgreementSystem.SatisfiesPoint (ceAgrRun r) (ceAgrRun_mem r) t
        (know a (mutualKnow (initAtom b v))) ↔
      (b = 0 ∧ v = 0) ∨ (b = 1 ∧ r = 0 ∧ (a = 0 ∨ t % 2 = 0) ∧ v = 1) := by
  rw [InterpretedSystem.satisfiesPoint_know_iff]
  constructor
  · intro h
    have hself := InterpretedSystem.satisfiesPoint_know_of_mutualKnow
      (h (ceAgrRun r) (ceAgrRun_mem r) t rfl) 0
    have h0 := (ceAgr_know_init_iff r t 0 b v).mp hself
    rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, ⟨_, rfl, rfl⟩ | ⟨h01, _⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · right
      refine ⟨rfl, rfl, ?_, rfl⟩
      rcases fin2_cases a with rfl | rfl
      · exact Or.inl rfl
      · right
        by_contra hodd
        have hrel : ceAgrObs 1 (0, t) = ceAgrObs 1 (1, t) := by simp [ceAgrObs, hodd]
        have h1 := InterpretedSystem.satisfiesPoint_know_of_mutualKnow
          (h (ceAgrRun 1) (ceAgrRun_mem 1) t hrel) 0
        have hk := (ceAgr_know_init_iff 1 t 0 1 1).mp h1
        simp at hk
    · exact absurd h01 (by decide)
  · intro h σ' hσ' t' hrel
    obtain ⟨r', rfl⟩ := ceAgr_mem_runs hσ'
    rw [InterpretedSystem.satisfiesPoint_mutualKnow_iff]
    intro c
    rw [ceAgr_know_init_iff]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, haev, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · have hr' : r' = 0 := by
        rcases haev with rfl | hev
        · exact (ceAgr_obs0_eq hrel).1.mp rfl
        · rcases fin2_cases a with rfl | rfl
          · exact (ceAgr_obs0_eq hrel).1.mp rfl
          · exact ((ceAgr_obs1_eq hrel).1 hev).symm
      subst hr'
      right
      refine ⟨rfl, ?_⟩
      rcases fin2_cases c with rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

/-- **Counterexample 1**: `counterexampleAgreementSystem` satisfies every literal hypothesis
of the Main Theorem (`main.tex:216-219`) plus `ChoicePrecondition` and `Validity`, yet fails
`StableChoice`, `Agreement`, and `IsConsistentWithStabilizingAgreement`. -/
theorem counterexample_agreement_without_secondDepthStability :
    ChoiceDeterminism counterexampleAgreementSystem ∧
    LocalStateIntrospection counterexampleAgreementSystem ∧
    PerfectInputRecall counterexampleAgreementSystem ∧
    SecondDepthBroadcaster counterexampleAgreementSystem ∧
    LargestMutuallyKnownChoiceCondition counterexampleAgreementSystem ∧
    ChoicePrecondition counterexampleAgreementSystem ∧
    Validity counterexampleAgreementSystem ∧
    ¬ StableChoice counterexampleAgreementSystem ∧
    ¬ Agreement counterexampleAgreementSystem ∧
    ¬ IsConsistentWithStabilizingAgreement counterexampleAgreementSystem := by
  have hCD : ChoiceDeterminism counterexampleAgreementSystem := by
    rw [choiceDeterminism_iff]
    intro σ hσ t a v w hne hv hw
    obtain ⟨r, rfl⟩ := ceAgr_mem_runs hσ
    rw [ceAgr_choose_iff] at hv hw
    exact hne (hv.trans hw.symm)
  have hLSI : LocalStateIntrospection counterexampleAgreementSystem := by
    rw [localStateIntrospection_iff]
    refine ⟨?_, ?_⟩
    · intro σ hσ t a v hv
      obtain ⟨r, rfl⟩ := ceAgr_mem_runs hσ
      rw [ceAgr_init_iff] at hv
      rw [ceAgr_know_init_iff]
      rcases fin2_cases a with rfl | rfl
      · exact Or.inl ⟨rfl, hv⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, hv⟩⟩
    · intro σ hσ t a
      obtain ⟨r, rfl⟩ := ceAgr_mem_runs hσ
      refine ⟨ceAgrInit r a, (ceAgr_init_iff r t a _).mpr rfl, fun w hw ↦ ?_⟩
      exact (ceAgr_init_iff r t a w).mp hw
  have hPIR : PerfectInputRecall counterexampleAgreementSystem := by
    rw [perfectInputRecall_iff]
    intro σ hσ t₁ t₂ a φ _ hknow
    obtain ⟨r, rfl⟩ := ceAgr_mem_runs hσ
    rw [PrimitiveValueFormula.satisfiesPoint_know_toFormula_iff] at hknow ⊢
    intro b v hmem
    exact (ceAgr_know_init_iff r t₂ a b v).mpr
      ((ceAgr_know_init_iff r t₁ a b v).mp (hknow b v hmem))
  have hSDB : SecondDepthBroadcaster counterexampleAgreementSystem := by
    rw [secondDepthBroadcaster_iff]
    intro σ hσ t
    obtain ⟨r, rfl⟩ := ceAgr_mem_runs hσ
    refine ⟨0, fun φ hknow ↦ ?_⟩
    let t' : ℕ := if t % 2 = 0 then t else t + 1
    have ht_le : t ≤ t' := by dsimp [t']; split_ifs <;> omega
    have ht_ev : t' % 2 = 0 := by dsimp [t']; split_ifs <;> omega
    refine ⟨t', ht_le, ?_⟩
    rw [InterpretedSystem.satisfiesPoint_mutualKnow_iff]
    intro c
    rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff]
    intro b v hmem
    rw [ceAgr_know_mutualKnow_init_iff]
    have h0 := (ceAgr_know_init_iff r t 0 b v).mp
      ((PrimitiveValueFormula.satisfiesPoint_know_toFormula_iff.mp hknow) b v hmem)
    rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, ⟨_, rfl, rfl⟩ | ⟨h01, _⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, Or.inr ht_ev, rfl⟩
    · exact absurd h01 (by decide)
  have hLMK : LargestMutuallyKnownChoiceCondition counterexampleAgreementSystem := by
    rw [largestMutuallyKnownChoiceCondition_iff]
    refine ⟨maxStrategy, valueSelectionStrategy_maxStrategy _, ?_⟩
    rw [largestMutuallyKnownChoice_iff]
    intro σ hσ t a φ hφ
    obtain ⟨r, rfl⟩ := ceAgr_mem_runs hσ
    rw [ceAgr_choose_iff]
    have hiff : ((0, (1 : Fin 2)) ∈ φ.pairs ∨ (1, (1 : Fin 2)) ∈ φ.pairs) ↔
        r = 0 ∧ (a = 0 ∨ t % 2 = 0) := by
      constructor
      · rintro (h01 | h11)
        · have hk :=
            (PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff.mp hφ.satisfies)
              0 1 h01
          have h := (ceAgr_know_mutualKnow_init_iff r t a 0 1).mp hk
          simp at h
        · have hk :=
            (PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff.mp hφ.satisfies)
              1 1 h11
          have h := (ceAgr_know_mutualKnow_init_iff r t a 1 1).mp hk
          rcases h with ⟨h10, _⟩ | ⟨_, hr0, haev, _⟩
          · exact absurd h10 (by decide)
          · exact ⟨hr0, haev⟩
      · rintro ⟨hr0, haev⟩
        right
        have hsing : counterexampleAgreementSystem.SatisfiesPoint (ceAgrRun r) (ceAgrRun_mem r) t
            (know a (mutualKnow
              ((PrimitiveValueFormula.singleton 1 1).toFormula (Extra := Empty)))) := by
          rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
            ceAgr_know_mutualKnow_init_iff]
          exact Or.inr ⟨rfl, hr0, haev, rfl⟩
        have hsub := (PrimitiveValueFormula.propEntails_toFormula_iff (Extra := Empty) φ
          (PrimitiveValueFormula.singleton 1 1)).mp (hφ.strongest _ hsing)
        exact hsub (PrimitiveValueFormula.mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
    by_cases hcond : r = 0 ∧ (a = 0 ∨ t % 2 = 0)
    · have hl : (0, (1 : Fin 2)) ∈ φ.pairs ∨ (1, (1 : Fin 2)) ∈ φ.pairs := hiff.mpr hcond
      simp [maxStrategy, ceAgrChoose, hl, hcond]
    · have hl : ¬ ((0, (1 : Fin 2)) ∈ φ.pairs ∨ (1, (1 : Fin 2)) ∈ φ.pairs) :=
        fun h ↦ hcond (hiff.mp h)
      simp [maxStrategy, ceAgrChoose, hl, hcond]
  have hPre : ChoicePrecondition counterexampleAgreementSystem := by
    rw [choicePrecondition_iff]
    intro σ hσ t a _ _
    obtain ⟨r, rfl⟩ := ceAgr_mem_runs hσ
    rw [satisfiesPoint_hasMutuallyKnownPrimitiveFormula_iff]
    refine ⟨PrimitiveValueFormula.singleton 0 0, ?_⟩
    rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
      ceAgr_know_mutualKnow_init_iff]
    exact Or.inl ⟨rfl, rfl⟩
  have hVal : Validity counterexampleAgreementSystem :=
    validity_of_choicePrecondition hCD hLSI hLMK hPre
  have hNotSC : ¬ StableChoice counterexampleAgreementSystem := by
    intro hSC
    obtain ⟨v, t', _, ht'⟩ := stableChoice_iff.mp hSC (ceAgrRun 0) (ceAgrRun_mem 0) 0 1
    have hev : v = ceAgrChoose 1 (0, 2 * t') :=
      (ceAgr_choose_iff 0 (2 * t') 1 v).mp (ht' (2 * t') (by omega))
    have hodd : v = ceAgrChoose 1 (0, 2 * t' + 1) :=
      (ceAgr_choose_iff 0 (2 * t' + 1) 1 v).mp (ht' (2 * t' + 1) (by omega))
    have hv1 : v = 1 := by
      have hmod : (2 * t') % 2 = 0 := by omega
      simpa [ceAgrChoose, hmod] using hev
    have hv0 : v = 0 := by
      have hmod : (2 * t' + 1) % 2 ≠ 0 := by omega
      simpa [ceAgrChoose, hmod] using hodd
    exact absurd (hv1.symm.trans hv0) (by decide)
  have hNotAgr : ¬ Agreement counterexampleAgreementSystem :=
    fun hAgr ↦ hNotSC hAgr.stableChoice
  have hNotSA : ¬ IsConsistentWithStabilizingAgreement counterexampleAgreementSystem :=
    fun hSA ↦ hNotSC hSA.stableChoice
  exact ⟨hCD, hLSI, hPIR, hSDB, hLMK, hPre, hVal, hNotSC, hNotAgr, hNotSA⟩

end CounterexampleAgreement

section CounterexampleValidity

/-- Run `r = (v₀, v₁)` in the 4-run Validity counterexample system. -/
def ceValRun (r : Fin 2 × Fin 2) : Cslib.ωSequence ((Fin 2 × Fin 2) × ℕ) :=
  Cslib.ωSequence.mk fun t ↦ (r, t)

/-- Initial value of agent `a` on run `r = (v₀, v₁)`. -/
def ceValInit (r : Fin 2 × Fin 2) (a : Fin 2) : Fin 2 :=
  match a with
  | ⟨0, _⟩ => r.1
  | ⟨1, _⟩ => r.2

/-- Local observation in `counterexampleValiditySystem`: at `t = 0`, each agent sees only
its own initial value; at `t ≥ 1`, each agent sees both initial values and the clock. -/
def ceValObs (a : Fin 2) (g : (Fin 2 × Fin 2) × ℕ) : Fin 2 × Option (Fin 2) × ℕ :=
  match g.2 with
  | 0 => (ceValInit g.1 a, none, 0)
  | t + 1 =>
    match a with
    | ⟨0, _⟩ => (g.1.1, some g.1.2, t + 1)
    | ⟨1, _⟩ => (g.1.2, some g.1.1, t + 1)

/-- Concrete 4-run interpreted system satisfying all literal Main Theorem hypotheses AND full
`PerfectRecall` (hence `Agreement` and `StableChoice`), yet failing `Validity` at `t = 0`
because agent `0` chooses `1` on run `(0, 0)` before any mutual knowledge is achieved. -/
def counterexampleValiditySystem :
    InterpretedSystem (Fin 2) (Fin 2) ((Fin 2 × Fin 2) × ℕ) Empty where
  runs := {σ | ∃ r : Fin 2 × Fin 2, σ = ceValRun r}
  relSet a := {p | ceValObs a p.1 = ceValObs a p.2}
  rel_equiv _ := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  world_reachable g := ⟨ceValRun g.1, ⟨g.1, rfl⟩, g.2, rfl⟩
  valuation
    | .init a v => {g | v = ceValInit g.1 a}
    | .choose a v =>
      {g | (g.2 = 0 ∧ g.1 = (0, 0) ∧ a = 0 ∧ v = 1) ∨
           (0 < g.2 ∧ v = max g.1.1 g.1.2)}
    | .extra p => p.elim
  input_stable σ hσ a v := by
    rcases hσ with ⟨r, rfl⟩
    by_cases h : v = ceValInit r a
    · exact Or.inl fun _ ↦ h
    · exact Or.inr fun _ ↦ h

private lemma ceValRun_mem (r : Fin 2 × Fin 2) :
    ceValRun r ∈ counterexampleValiditySystem.runs :=
  ⟨r, rfl⟩

private lemma ceVal_mem_runs {σ : Cslib.ωSequence ((Fin 2 × Fin 2) × ℕ)}
    (hσ : σ ∈ counterexampleValiditySystem.runs) : ∃ r : Fin 2 × Fin 2, σ = ceValRun r :=
  hσ

private lemma ceVal_init_iff (r : Fin 2 × Fin 2) (t : ℕ) (a v : Fin 2) :
    counterexampleValiditySystem.SatisfiesPoint (ceValRun r) (ceValRun_mem r) t
        (initAtom a v) ↔ v = ceValInit r a := by
  rw [InterpretedSystem.satisfiesPoint_initAtom_iff]
  rfl

private lemma ceVal_choose_iff (r : Fin 2 × Fin 2) (t : ℕ) (a v : Fin 2) :
    counterexampleValiditySystem.SatisfiesPoint (ceValRun r) (ceValRun_mem r) t
        (chooseAtom a v) ↔
      (t = 0 ∧ r = (0, 0) ∧ a = 0 ∧ v = 1) ∨ (0 < t ∧ v = max r.1 r.2) := by
  rw [InterpretedSystem.satisfiesPoint_chooseAtom_iff]
  rfl

private lemma ceValObs_time_eq {a : Fin 2} {r r' : Fin 2 × Fin 2} {t t' : ℕ}
    (h : ceValObs a (r, t) = ceValObs a (r', t')) : t = t' := by
  have h2 := congrArg (fun p ↦ p.2.2) h
  cases t <;> cases t' <;> rcases fin2_cases a with rfl | rfl <;> exact h2

private lemma ceValObs_init_eq {a : Fin 2} {r r' : Fin 2 × Fin 2} {t t' : ℕ}
    (h : ceValObs a (r, t) = ceValObs a (r', t')) : ceValInit r a = ceValInit r' a := by
  have ht := ceValObs_time_eq h
  subst ht
  have h1 := congrArg Prod.fst h
  cases t <;> rcases fin2_cases a with rfl | rfl <;> exact h1

private lemma ceValObs_succ_eq {a : Fin 2} {r r' : Fin 2 × Fin 2} {t : ℕ}
    (h : ceValObs a (r, t + 1) = ceValObs a (r', t + 1)) : r = r' := by
  rcases r with ⟨v₀, v₁⟩
  rcases r' with ⟨w₀, w₁⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p ↦ p.2.1) h
  rcases fin2_cases a with rfl | rfl
  · exact Prod.ext h1 (Option.some.inj h2)
  · exact Prod.ext (Option.some.inj h2) h1

private lemma ceVal_not_know_mutualKnow_zero (r : Fin 2 × Fin 2) (a : Fin 2)
    (φ : PrimitiveValueFormula (Fin 2) (Fin 2)) :
    ¬ counterexampleValiditySystem.SatisfiesPoint (ceValRun r) (ceValRun_mem r) 0
        (know a (mutualKnow (φ.toFormula (Extra := Empty)))) := by
  intro h
  have hE := InterpretedSystem.satisfiesPoint_of_know h
  obtain ⟨⟨b, v⟩, hmem⟩ := φ.nonempty
  rcases r with ⟨v₀, v₁⟩
  rcases fin2_cases b with rfl | rfl
  · have hk1 := InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE 1
    have hi := (PrimitiveValueFormula.satisfiesPoint_know_toFormula_iff.mp hk1) 0 v hmem
    have hv0 : v = 0 := (ceVal_init_iff (0, v₁) 0 0 v).mp
      ((InterpretedSystem.satisfiesPoint_know_iff.mp hi)
        (ceValRun (0, v₁)) (ceValRun_mem (0, v₁)) 0 rfl)
    have hv1 : v = 1 := (ceVal_init_iff (1, v₁) 0 0 v).mp
      ((InterpretedSystem.satisfiesPoint_know_iff.mp hi)
        (ceValRun (1, v₁)) (ceValRun_mem (1, v₁)) 0 rfl)
    exact absurd (hv0.symm.trans hv1) (by decide)
  · have hk0 := InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE 0
    have hi := (PrimitiveValueFormula.satisfiesPoint_know_toFormula_iff.mp hk0) 1 v hmem
    have hv0 : v = 0 := (ceVal_init_iff (v₀, 0) 0 1 v).mp
      ((InterpretedSystem.satisfiesPoint_know_iff.mp hi)
        (ceValRun (v₀, 0)) (ceValRun_mem (v₀, 0)) 0 rfl)
    have hv1 : v = 1 := (ceVal_init_iff (v₀, 1) 0 1 v).mp
      ((InterpretedSystem.satisfiesPoint_know_iff.mp hi)
        (ceValRun (v₀, 1)) (ceValRun_mem (v₀, 1)) 0 rfl)
    exact absurd (hv0.symm.trans hv1) (by decide)

private lemma ceVal_know_mutualKnow_succ_iff (r : Fin 2 × Fin 2) (t : ℕ) (a b v : Fin 2) :
    counterexampleValiditySystem.SatisfiesPoint (ceValRun r) (ceValRun_mem r) (t + 1)
        (know a (mutualKnow (initAtom b v))) ↔ v = ceValInit r b := by
  rw [InterpretedSystem.satisfiesPoint_know_iff]
  constructor
  · intro h
    have hE := h (ceValRun r) (ceValRun_mem r) (t + 1) rfl
    exact (ceVal_init_iff r (t + 1) b v).mp
      (InterpretedSystem.satisfiesPoint_of_know
        (InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE a))
  · rintro rfl σ₁ hσ₁ t₁ hrel₁
    obtain ⟨r₁, rfl⟩ := ceVal_mem_runs hσ₁
    have ht₁ := ceValObs_time_eq hrel₁
    subst ht₁
    have hr₁ := ceValObs_succ_eq hrel₁
    subst hr₁
    rw [InterpretedSystem.satisfiesPoint_mutualKnow_iff]
    intro c
    rw [InterpretedSystem.satisfiesPoint_know_iff]
    intro σ₂ hσ₂ t₂ hrel₂
    obtain ⟨r₂, rfl⟩ := ceVal_mem_runs hσ₂
    have ht₂ := ceValObs_time_eq hrel₂
    subst ht₂
    have hr₂ := ceValObs_succ_eq hrel₂
    subst hr₂
    exact (ceVal_init_iff r (t + 1) b _).mpr rfl

/-- **Counterexample 2**: `counterexampleValiditySystem` satisfies every literal hypothesis
of the Main Theorem (`main.tex:216-219`) together with full `PerfectRecall`, `StableChoice`,
and `Agreement`, yet fails `Validity` and `IsConsistentWithStabilizingAgreement`. -/
theorem counterexample_validity_without_choicePrecondition :
    ChoiceDeterminism counterexampleValiditySystem ∧
    LocalStateIntrospection counterexampleValiditySystem ∧
    PerfectRecall counterexampleValiditySystem ∧
    PerfectInputRecall counterexampleValiditySystem ∧
    SecondDepthStability counterexampleValiditySystem ∧
    SecondDepthBroadcaster counterexampleValiditySystem ∧
    LargestMutuallyKnownChoiceCondition counterexampleValiditySystem ∧
    StableChoice counterexampleValiditySystem ∧
    Agreement counterexampleValiditySystem ∧
    ¬ Validity counterexampleValiditySystem ∧
    ¬ IsConsistentWithStabilizingAgreement counterexampleValiditySystem := by
  have hCD : ChoiceDeterminism counterexampleValiditySystem := by
    rw [choiceDeterminism_iff]
    intro σ hσ t a v w hne hv hw
    obtain ⟨r, rfl⟩ := ceVal_mem_runs hσ
    rw [ceVal_choose_iff] at hv hw
    rcases hv with ⟨ht0, _, _, rfl⟩ | ⟨htpos, rfl⟩
    · rcases hw with ⟨_, _, _, rfl⟩ | ⟨htpos, _⟩
      · exact hne rfl
      · omega
    · rcases hw with ⟨ht0, _, _, _⟩ | ⟨_, rfl⟩
      · omega
      · exact hne rfl
  have hLSI : LocalStateIntrospection counterexampleValiditySystem := by
    rw [localStateIntrospection_iff]
    refine ⟨?_, ?_⟩
    · intro σ hσ t a v hv
      obtain ⟨r, rfl⟩ := ceVal_mem_runs hσ
      rw [ceVal_init_iff] at hv
      rw [InterpretedSystem.satisfiesPoint_know_iff]
      intro σ' hσ' t' hrel
      obtain ⟨r', rfl⟩ := ceVal_mem_runs hσ'
      exact (ceVal_init_iff r' t' a v).mpr (hv.trans (ceValObs_init_eq hrel))
    · intro σ hσ t a
      obtain ⟨r, rfl⟩ := ceVal_mem_runs hσ
      refine ⟨ceValInit r a, (ceVal_init_iff r t a _).mpr rfl, fun w hw ↦ ?_⟩
      exact (ceVal_init_iff r t a w).mp hw
  have hPR : PerfectRecall counterexampleValiditySystem := by
    rw [perfectRecall_iff]
    intro a σ hσ σ' hσ' t₁ t₂ t₂' hle hrel
    obtain ⟨r, rfl⟩ := ceVal_mem_runs hσ
    obtain ⟨r', rfl⟩ := ceVal_mem_runs hσ'
    have ht₂ : t₂ = t₂' := ceValObs_time_eq hrel
    subst ht₂
    refine ⟨t₁, hle, ?_⟩
    cases t₁ with
    | zero =>
      change ceValObs a (r, 0) = ceValObs a (r', 0)
      simp only [ceValObs]
      exact congrArg (fun x ↦ (x, (none : Option (Fin 2)), 0)) (ceValObs_init_eq hrel)
    | succ k =>
      obtain ⟨m, rfl⟩ : ∃ m, t₂ = m + 1 := ⟨t₂ - 1, by omega⟩
      have hr : r = r' := ceValObs_succ_eq hrel
      subst hr
      rfl
  have hSDB : SecondDepthBroadcaster counterexampleValiditySystem := by
    rw [secondDepthBroadcaster_iff]
    intro σ hσ t
    obtain ⟨r, rfl⟩ := ceVal_mem_runs hσ
    refine ⟨0, fun φ hknow ↦ ?_⟩
    have hsat := InterpretedSystem.satisfiesPoint_of_know hknow
    refine ⟨max t 1, le_max_left t 1, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, max t 1 = m + 1 := ⟨max t 1 - 1, by omega⟩
    rw [hm, InterpretedSystem.satisfiesPoint_mutualKnow_iff]
    intro c
    rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff]
    intro b v hmem
    rw [ceVal_know_mutualKnow_succ_iff]
    exact (ceVal_init_iff r t b v).mp
      ((PrimitiveValueFormula.satisfiesPoint_toFormula_iff.mp hsat) b v hmem)
  have hLMK : LargestMutuallyKnownChoiceCondition counterexampleValiditySystem := by
    rw [largestMutuallyKnownChoiceCondition_iff]
    refine ⟨maxStrategy, valueSelectionStrategy_maxStrategy _, ?_⟩
    rw [largestMutuallyKnownChoice_iff]
    intro σ hσ t a φ hφ
    obtain ⟨r, rfl⟩ := ceVal_mem_runs hσ
    cases t with
    | zero => exact absurd hφ.satisfies (ceVal_not_know_mutualKnow_zero r a φ)
    | succ k =>
      rw [ceVal_choose_iff]
      right
      refine ⟨Nat.succ_pos k, ?_⟩
      have h0 : (0, r.1) ∈ φ.pairs := by
        have hsing : counterexampleValiditySystem.SatisfiesPoint (ceValRun r) (ceValRun_mem r)
            (k + 1) (know a (mutualKnow
              ((PrimitiveValueFormula.singleton 0 r.1).toFormula (Extra := Empty)))) := by
          rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
            ceVal_know_mutualKnow_succ_iff]
          rfl
        exact ((PrimitiveValueFormula.propEntails_toFormula_iff (Extra := Empty) φ
          (PrimitiveValueFormula.singleton 0 r.1)).mp (hφ.strongest _ hsing))
          (PrimitiveValueFormula.mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
      have h1 : (1, r.2) ∈ φ.pairs := by
        have hsing : counterexampleValiditySystem.SatisfiesPoint (ceValRun r) (ceValRun_mem r)
            (k + 1) (know a (mutualKnow
              ((PrimitiveValueFormula.singleton 1 r.2).toFormula (Extra := Empty)))) := by
          rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
            ceVal_know_mutualKnow_succ_iff]
          rfl
        exact ((PrimitiveValueFormula.propEntails_toFormula_iff (Extra := Empty) φ
          (PrimitiveValueFormula.singleton 1 r.2)).mp (hφ.strongest _ hsing))
          (PrimitiveValueFormula.mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
      exact maxStrategy_eq_max_of_both h0 h1
  have hAgr : Agreement counterexampleValiditySystem :=
    agreement_of_secondDepthStability hLSI hPR.perfectInputRecall hPR.secondDepthStability
      hSDB hLMK
  have hNotVal : ¬ Validity counterexampleValiditySystem := by
    intro hVal
    have hch : counterexampleValiditySystem.SatisfiesPoint (ceValRun (0, 0))
        (ceValRun_mem (0, 0)) 0 (chooseAtom 0 1) :=
      (ceVal_choose_iff (0, 0) 0 0 1).mpr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    obtain ⟨b, hb⟩ := validity_iff.mp hVal (ceValRun (0, 0)) (ceValRun_mem (0, 0)) 0 0 1 hch
      (ceValRun (0, 0)) (ceValRun_mem (0, 0)) 0 rfl
    have hbe := (ceVal_init_iff (0, 0) 0 b 1).mp hb
    rcases fin2_cases b with rfl | rfl <;> exact absurd hbe (by decide)
  have hNotSA : ¬ IsConsistentWithStabilizingAgreement counterexampleValiditySystem :=
    fun hSA ↦ hNotVal hSA.validity
  exact ⟨hCD, hLSI, hPR, hPR.perfectInputRecall, hPR.secondDepthStability, hSDB, hLMK,
    hAgr.stableChoice, hAgr, hNotVal, hNotSA⟩

end CounterexampleValidity

section AldingaBelugaWitness

/-- A run parameter in the Aldinga & Beluga dragon-valley model (`main.tex:59-64`):
initial values `(v₀, v₁) : Fin 2 × Fin 2` and dragon-action tag `s : Fin 3` at round 1
(`0` = eats neither messenger, `1` = eats Aldinga→Beluga, `2` = eats Beluga→Aldinga). -/
abbrev AldingaRunParam := (Fin 2 × Fin 2) × Fin 3

/-- Run `p` in `aldingaBelugaSystem`. -/
def abRun (p : AldingaRunParam) : Cslib.ωSequence (AldingaRunParam × ℕ) :=
  Cslib.ωSequence.mk fun t ↦ (p, t)

/-- Initial value of kingdom `a` (`0` = Aldinga, `1` = Beluga). -/
def abInit (p : AldingaRunParam) (a : Fin 2) : Fin 2 :=
  match a with
  | ⟨0, _⟩ => p.1.1
  | ⟨1, _⟩ => p.1.2

/-- Local observation history in `aldingaBelugaSystem`:
- `t = 0`: own initial value only.
- `t = 1`: own initial value plus the incoming round-1 messenger if not eaten by the dragon.
- `t ≥ 2`: full run history (both messengers arrive from round 2 onward). -/
def abObs (a : Fin 2) (g : AldingaRunParam × ℕ) :
    Fin 2 × Option (Fin 2) × Option (Fin 2 × Fin 3) × ℕ :=
  match g.2 with
  | 0 => (abInit g.1 a, none, none, 0)
  | 1 =>
    match a with
    | ⟨0, _⟩ => (g.1.1.1, if g.1.2 = 2 then none else some g.1.1.2, none, 1)
    | ⟨1, _⟩ => (g.1.1.2, if g.1.2 = 1 then none else some g.1.1.1, none, 1)
  | t + 2 =>
    match a with
    | ⟨0, _⟩ => (g.1.1.1, if g.1.2 = 2 then none else some g.1.1.2,
        some (g.1.1.2, g.1.2), t + 2)
    | ⟨1, _⟩ => (g.1.1.2, if g.1.2 = 1 then none else some g.1.1.1,
        some (g.1.1.1, g.1.2), t + 2)

/-- Deterministic choice predicate in `aldingaBelugaSystem`:
- `t = 0`: no choice yet (no mutually-known value).
- `t = 1`: chooses the unique mutually-known value (`v₀` if `s = 2` else `v₁` for Aldinga;
  `v₁` if `s = 1` else `v₀` for Beluga).
- `t ≥ 2`: both kingdoms choose `max v₀ v₁`. -/
def abChoose (a : Fin 2) (g : AldingaRunParam × ℕ) (v : Fin 2) : Prop :=
  match g.2 with
  | 0 => False
  | 1 =>
    match a with
    | ⟨0, _⟩ => v = if g.1.2 = 2 then g.1.1.1 else g.1.1.2
    | ⟨1, _⟩ => v = if g.1.2 = 1 then g.1.1.2 else g.1.1.1
  | _ + 2 => v = max g.1.1.1 g.1.1.2

/-- Concrete 12-run interpreted system modeling the Aldinga & Beluga dragon-valley scenario
(`main.tex:59-64`). -/
def aldingaBelugaSystem :
    InterpretedSystem (Fin 2) (Fin 2) (AldingaRunParam × ℕ) Empty where
  runs := {σ | ∃ p : AldingaRunParam, σ = abRun p}
  relSet a := {p | abObs a p.1 = abObs a p.2}
  rel_equiv _ := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  world_reachable g := ⟨abRun g.1, ⟨g.1, rfl⟩, g.2, rfl⟩
  valuation
    | .init a v => {g | v = abInit g.1 a}
    | .choose a v => {g | abChoose a g v}
    | .extra p => p.elim
  input_stable σ hσ a v := by
    rcases hσ with ⟨p, rfl⟩
    by_cases h : v = abInit p a
    · exact Or.inl fun _ ↦ h
    · exact Or.inr fun _ ↦ h

/-- Every parameterized run `abRun p` belongs to `aldingaBelugaSystem.runs`. -/
theorem abRun_mem (p : AldingaRunParam) : abRun p ∈ aldingaBelugaSystem.runs :=
  ⟨p, rfl⟩

private lemma ab_mem_runs {σ : Cslib.ωSequence (AldingaRunParam × ℕ)}
    (hσ : σ ∈ aldingaBelugaSystem.runs) : ∃ p : AldingaRunParam, σ = abRun p :=
  hσ

private lemma ab_init_iff (p : AldingaRunParam) (t : ℕ) (a v : Fin 2) :
    aldingaBelugaSystem.SatisfiesPoint (abRun p) (abRun_mem p) t (initAtom a v) ↔
      v = abInit p a := by
  rw [InterpretedSystem.satisfiesPoint_initAtom_iff]
  rfl

private lemma ab_choose_iff (p : AldingaRunParam) (t : ℕ) (a v : Fin 2) :
    aldingaBelugaSystem.SatisfiesPoint (abRun p) (abRun_mem p) t (chooseAtom a v) ↔
      abChoose a (p, t) v := by
  rw [InterpretedSystem.satisfiesPoint_chooseAtom_iff]
  rfl

private lemma abObs_time (a : Fin 2) (p : AldingaRunParam) (t : ℕ) :
    (abObs a (p, t)).2.2.2 = t := by
  rcases t with _ | _ | t <;> rcases fin2_cases a with rfl | rfl <;> rfl

private lemma abObs_fst (a : Fin 2) (p : AldingaRunParam) (t : ℕ) :
    (abObs a (p, t)).1 = abInit p a := by
  rcases t with _ | _ | t <;> rcases fin2_cases a with rfl | rfl <;> rfl

private lemma abObs_time_eq {a : Fin 2} {p p' : AldingaRunParam} {t t' : ℕ}
    (h : abObs a (p, t) = abObs a (p', t')) : t = t' := by
  have ht := congrArg (fun q ↦ q.2.2.2) h
  simpa only [abObs_time] using ht

private lemma abObs_init_eq {a : Fin 2} {p p' : AldingaRunParam} {t t' : ℕ}
    (h : abObs a (p, t) = abObs a (p', t')) : abInit p a = abInit p' a := by
  have h1 := congrArg Prod.fst h
  simpa only [abObs_fst] using h1

private lemma abObs_ge2_eq {a : Fin 2} {p p' : AldingaRunParam} {k : ℕ}
    (h : abObs a (p, k + 2) = abObs a (p', k + 2)) : p = p' := by
  rcases p with ⟨⟨v₀, v₁⟩, s⟩
  rcases p' with ⟨⟨w₀, w₁⟩, s'⟩
  rcases fin2_cases a with rfl | rfl
  · have h1 : v₀ = w₀ := congrArg Prod.fst h
    have h3 : (v₁, s) = (w₁, s') := Option.some.inj (congrArg (fun q ↦ q.2.2.1) h)
    have h2 : v₁ = w₁ := congrArg Prod.fst h3
    have h4 : s = s' := congrArg Prod.snd h3
    subst h1; subst h2; subst h4; rfl
  · have h1 : v₁ = w₁ := congrArg Prod.fst h
    have h3 : (v₀, s) = (w₀, s') := Option.some.inj (congrArg (fun q ↦ q.2.2.1) h)
    have h2 : v₀ = w₀ := congrArg Prod.fst h3
    have h4 : s = s' := congrArg Prod.snd h3
    subst h1; subst h2; subst h4; rfl

private lemma ab_not_know_mutualKnow_zero (p : AldingaRunParam) (a : Fin 2)
    (φ : PrimitiveValueFormula (Fin 2) (Fin 2)) :
    ¬ aldingaBelugaSystem.SatisfiesPoint (abRun p) (abRun_mem p) 0
        (know a (mutualKnow (φ.toFormula (Extra := Empty)))) := by
  intro h
  have hE := InterpretedSystem.satisfiesPoint_of_know h
  obtain ⟨⟨b, v⟩, hmem⟩ := φ.nonempty
  rcases p with ⟨⟨v₀, v₁⟩, s⟩
  rcases fin2_cases b with rfl | rfl
  · have hk1 := InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE 1
    have hi := (PrimitiveValueFormula.satisfiesPoint_know_toFormula_iff.mp hk1) 0 v hmem
    have hv0 : v = 0 := (ab_init_iff ((0, v₁), s) 0 0 v).mp
      ((InterpretedSystem.satisfiesPoint_know_iff.mp hi)
        (abRun ((0, v₁), s)) (abRun_mem ((0, v₁), s)) 0 rfl)
    have hv1 : v = 1 := (ab_init_iff ((1, v₁), s) 0 0 v).mp
      ((InterpretedSystem.satisfiesPoint_know_iff.mp hi)
        (abRun ((1, v₁), s)) (abRun_mem ((1, v₁), s)) 0 rfl)
    exact absurd (hv0.symm.trans hv1) (by decide)
  · have hk0 := InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE 0
    have hi := (PrimitiveValueFormula.satisfiesPoint_know_toFormula_iff.mp hk0) 1 v hmem
    have hv0 : v = 0 := (ab_init_iff ((v₀, 0), s) 0 1 v).mp
      ((InterpretedSystem.satisfiesPoint_know_iff.mp hi)
        (abRun ((v₀, 0), s)) (abRun_mem ((v₀, 0), s)) 0 rfl)
    have hv1 : v = 1 := (ab_init_iff ((v₀, 1), s) 0 1 v).mp
      ((InterpretedSystem.satisfiesPoint_know_iff.mp hi)
        (abRun ((v₀, 1), s)) (abRun_mem ((v₀, 1), s)) 0 rfl)
    exact absurd (hv0.symm.trans hv1) (by decide)

private lemma ab_know_init_one_iff (p : AldingaRunParam) (a b v : Fin 2) :
    aldingaBelugaSystem.SatisfiesPoint (abRun p) (abRun_mem p) 1 (know a (initAtom b v)) ↔
      v = abInit p b ∧ (b = a ∨ (a = 0 ∧ p.2 ≠ 2) ∨ (a = 1 ∧ p.2 ≠ 1)) := by
  rcases p with ⟨⟨v₀, v₁⟩, s⟩
  rw [InterpretedSystem.satisfiesPoint_know_iff]
  constructor
  · intro h
    have hself : v = abInit ((v₀, v₁), s) b :=
      (ab_init_iff ((v₀, v₁), s) 1 b v).mp (h (abRun ((v₀, v₁), s)) (abRun_mem _) 1 rfl)
    refine ⟨hself, ?_⟩
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · exact Or.inl rfl
    · right; left; refine ⟨rfl, ?_⟩
      intro hs2
      subst hs2
      have hv0 : v = 0 := (ab_init_iff ((v₀, 0), 2) 1 1 v).mp
        (h (abRun ((v₀, 0), 2)) (abRun_mem _) 1 rfl)
      have hv1 : v = 1 := (ab_init_iff ((v₀, 1), 2) 1 1 v).mp
        (h (abRun ((v₀, 1), 2)) (abRun_mem _) 1 rfl)
      exact absurd (hv0.symm.trans hv1) (by decide)
    · right; right; refine ⟨rfl, ?_⟩
      intro hs1
      subst hs1
      have hv0 : v = 0 := (ab_init_iff ((0, v₁), 1) 1 0 v).mp
        (h (abRun ((0, v₁), 1)) (abRun_mem _) 1 rfl)
      have hv1 : v = 1 := (ab_init_iff ((1, v₁), 1) 1 0 v).mp
        (h (abRun ((1, v₁), 1)) (abRun_mem _) 1 rfl)
      exact absurd (hv0.symm.trans hv1) (by decide)
    · exact Or.inl rfl
  · rintro ⟨rfl, hcond⟩ σ' hσ' t' hrel
    obtain ⟨⟨⟨w₀, w₁⟩, s'⟩, rfl⟩ := ab_mem_runs hσ'
    have ht' := abObs_time_eq hrel
    subst ht'
    rw [ab_init_iff]
    rcases hcond with rfl | ⟨rfl, hs2⟩ | ⟨rfl, hs1⟩
    · exact abObs_init_eq hrel
    · rcases fin2_cases b with rfl | rfl
      · exact abObs_init_eq hrel
      · have h2 : (if s = 2 then none else some v₁) = (if s' = 2 then none else some w₁) :=
          congrArg (fun q ↦ q.2.1) hrel
        simp only [hs2, ↓reduceIte] at h2
        by_cases hs'2 : s' = 2
        · simp only [hs'2, ↓reduceIte] at h2
          cases h2
        · simp only [hs'2, ↓reduceIte] at h2
          exact Option.some.inj h2
    · rcases fin2_cases b with rfl | rfl
      · have h2 : (if s = 1 then none else some v₀) = (if s' = 1 then none else some w₀) :=
          congrArg (fun q ↦ q.2.1) hrel
        simp only [hs1, ↓reduceIte] at h2
        by_cases hs'1 : s' = 1
        · simp only [hs'1, ↓reduceIte] at h2
          cases h2
        · simp only [hs'1, ↓reduceIte] at h2
          exact Option.some.inj h2
      · exact abObs_init_eq hrel

private lemma ab_know_mutualKnow_one_iff (p : AldingaRunParam) (a b v : Fin 2) :
    aldingaBelugaSystem.SatisfiesPoint (abRun p) (abRun_mem p) 1
        (know a (mutualKnow (initAtom b v))) ↔
      v = abInit p b ∧ ((a = 0 ∧ (b = 0 ↔ p.2 = 2)) ∨ (a = 1 ∧ (b = 1 ↔ p.2 = 1))) := by
  rcases p with ⟨⟨v₀, v₁⟩, s⟩
  rw [InterpretedSystem.satisfiesPoint_know_iff]
  constructor
  · intro h
    have hE := h (abRun ((v₀, v₁), s)) (abRun_mem _) 1 rfl
    have hv : v = abInit ((v₀, v₁), s) b :=
      (ab_init_iff ((v₀, v₁), s) 1 b v).mp
        (InterpretedSystem.satisfiesPoint_of_know
          (InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE a))
    refine ⟨hv, ?_⟩
    rcases fin2_cases a with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      rcases fin2_cases b with rfl | rfl
      · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
        by_contra hs2
        have hrel : aldingaBelugaSystem.rel 0 ((abRun ((v₀, v₁), s)) 1)
            ((abRun ((v₀, v₁), 1)) 1) := by
          change abObs 0 (((v₀, v₁), s), 1) = abObs 0 (((v₀, v₁), 1), 1)
          simp [abObs, hs2]
        have hk1 := InterpretedSystem.satisfiesPoint_know_of_mutualKnow
          (h (abRun ((v₀, v₁), 1)) (abRun_mem _) 1 hrel) 1
        have hbad := (ab_know_init_one_iff ((v₀, v₁), 1) 1 0 v).mp hk1
        simp at hbad
      · refine ⟨fun h10 ↦ absurd h10 (by decide), fun hs2 ↦ ?_⟩
        subst hs2
        have hk0 := InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE 0
        have hbad := (ab_know_init_one_iff ((v₀, v₁), 2) 0 1 v).mp hk0
        simp at hbad
    · right
      refine ⟨rfl, ?_⟩
      rcases fin2_cases b with rfl | rfl
      · refine ⟨fun h01 ↦ absurd h01 (by decide), fun hs1 ↦ ?_⟩
        subst hs1
        have hk1 := InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE 1
        have hbad := (ab_know_init_one_iff ((v₀, v₁), 1) 1 0 v).mp hk1
        simp at hbad
      · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
        by_contra hs1
        have hrel : aldingaBelugaSystem.rel 1 ((abRun ((v₀, v₁), s)) 1)
            ((abRun ((v₀, v₁), 2)) 1) := by
          change abObs 1 (((v₀, v₁), s), 1) = abObs 1 (((v₀, v₁), 2), 1)
          simp [abObs, hs1]
        have hk0 := InterpretedSystem.satisfiesPoint_know_of_mutualKnow
          (h (abRun ((v₀, v₁), 2)) (abRun_mem _) 1 hrel) 0
        have hbad := (ab_know_init_one_iff ((v₀, v₁), 2) 0 1 v).mp hk0
        simp at hbad
  · rintro ⟨rfl, ⟨rfl, hiff⟩ | ⟨rfl, hiff⟩⟩ σ' hσ' t' hrel
    · obtain ⟨⟨⟨w₀, w₁⟩, s'⟩, rfl⟩ := ab_mem_runs hσ'
      have ht' := abObs_time_eq hrel
      subst ht'
      rw [InterpretedSystem.satisfiesPoint_mutualKnow_iff]
      intro c
      rw [ab_know_init_one_iff]
      rcases fin2_cases b with rfl | rfl
      · have hs2 : s = 2 := hiff.mp rfl
        subst hs2
        have h1 : v₀ = w₀ := abObs_init_eq hrel
        have h2 : (none : Option (Fin 2)) = if s' = 2 then none else some w₁ :=
          congrArg (fun q ↦ q.2.1) hrel
        have hs'2 : s' = 2 := by
          by_contra hne
          simp only [hne, ↓reduceIte] at h2
          cases h2
        subst hs'2
        refine ⟨h1, ?_⟩
        rcases fin2_cases c with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, show (2 : Fin 3) ≠ 1 by decide⟩)
      · have hs2 : s ≠ 2 := fun h ↦ absurd (hiff.mpr h) (by decide)
        have h2 : (if s = 2 then none else some v₁) = (if s' = 2 then none else some w₁) :=
          congrArg (fun q ↦ q.2.1) hrel
        simp only [hs2, ↓reduceIte] at h2
        have hs'2 : s' ≠ 2 := by
          intro h'
          simp only [h', ↓reduceIte] at h2
          cases h2
        simp only [hs'2, ↓reduceIte] at h2
        refine ⟨Option.some.inj h2, ?_⟩
        rcases fin2_cases c with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, hs'2⟩)
        · exact Or.inl rfl
    · obtain ⟨⟨⟨w₀, w₁⟩, s'⟩, rfl⟩ := ab_mem_runs hσ'
      have ht' := abObs_time_eq hrel
      subst ht'
      rw [InterpretedSystem.satisfiesPoint_mutualKnow_iff]
      intro c
      rw [ab_know_init_one_iff]
      rcases fin2_cases b with rfl | rfl
      · have hs1 : s ≠ 1 := fun h ↦ absurd (hiff.mpr h) (by decide)
        have h2 : (if s = 1 then none else some v₀) = (if s' = 1 then none else some w₀) :=
          congrArg (fun q ↦ q.2.1) hrel
        simp only [hs1, ↓reduceIte] at h2
        have hs'1 : s' ≠ 1 := by
          intro h'
          simp only [h', ↓reduceIte] at h2
          cases h2
        simp only [hs'1, ↓reduceIte] at h2
        refine ⟨Option.some.inj h2, ?_⟩
        rcases fin2_cases c with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, hs'1⟩)
      · have hs1 : s = 1 := hiff.mp rfl
        subst hs1
        have h1 : v₁ = w₁ := abObs_init_eq hrel
        have h2 : (none : Option (Fin 2)) = if s' = 1 then none else some w₀ :=
          congrArg (fun q ↦ q.2.1) hrel
        have hs'1 : s' = 1 := by
          by_contra hne
          simp only [hne, ↓reduceIte] at h2
          cases h2
        subst hs'1
        refine ⟨h1, ?_⟩
        rcases fin2_cases c with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, show (1 : Fin 3) ≠ 2 by decide⟩)
        · exact Or.inl rfl

private lemma ab_know_mutualKnow_ge2_iff (p : AldingaRunParam) (k : ℕ) (a b v : Fin 2) :
    aldingaBelugaSystem.SatisfiesPoint (abRun p) (abRun_mem p) (k + 2)
        (know a (mutualKnow (initAtom b v))) ↔ v = abInit p b := by
  rw [InterpretedSystem.satisfiesPoint_know_iff]
  constructor
  · intro h
    have hE := h (abRun p) (abRun_mem p) (k + 2) rfl
    exact (ab_init_iff p (k + 2) b v).mp
      (InterpretedSystem.satisfiesPoint_of_know
        (InterpretedSystem.satisfiesPoint_know_of_mutualKnow hE a))
  · rintro rfl σ₁ hσ₁ t₁ hrel₁
    obtain ⟨p₁, rfl⟩ := ab_mem_runs hσ₁
    have ht₁ := abObs_time_eq hrel₁
    subst ht₁
    have hp₁ := abObs_ge2_eq hrel₁
    subst hp₁
    rw [InterpretedSystem.satisfiesPoint_mutualKnow_iff]
    intro c
    rw [InterpretedSystem.satisfiesPoint_know_iff]
    intro σ₂ hσ₂ t₂ hrel₂
    obtain ⟨p₂, rfl⟩ := ab_mem_runs hσ₂
    have ht₂ := abObs_time_eq hrel₂
    subst ht₂
    have hp₂ := abObs_ge2_eq hrel₂
    subst hp₂
    exact (ab_init_iff p (k + 2) b _).mpr rfl

/-- Intended-domain joint non-vacuity witness: `aldingaBelugaSystem` simultaneously
satisfies every hypothesis of `stabilizingAgreement_of_perfectRecall_and_precondition`
(and hence is consistent with stabilizing agreement). -/
theorem aldingaBeluga_joint_witness :
    ChoiceDeterminism aldingaBelugaSystem ∧
    LocalStateIntrospection aldingaBelugaSystem ∧
    PerfectRecall aldingaBelugaSystem ∧
    SecondDepthBroadcaster aldingaBelugaSystem ∧
    LargestMutuallyKnownChoiceCondition aldingaBelugaSystem ∧
    ChoicePrecondition aldingaBelugaSystem ∧
    IsConsistentWithStabilizingAgreement aldingaBelugaSystem := by
  have hCD : ChoiceDeterminism aldingaBelugaSystem := by
    rw [choiceDeterminism_iff]
    intro σ hσ t a v w hne hv hw
    obtain ⟨p, rfl⟩ := ab_mem_runs hσ
    rw [ab_choose_iff] at hv hw
    match t with
    | 0 => exact hv
    | 1 =>
      rcases fin2_cases a with rfl | rfl <;> exact hne (hv.trans hw.symm)
    | _ + 2 => exact hne (hv.trans hw.symm)
  have hLSI : LocalStateIntrospection aldingaBelugaSystem := by
    rw [localStateIntrospection_iff]
    refine ⟨?_, ?_⟩
    · intro σ hσ t a v hv
      obtain ⟨p, rfl⟩ := ab_mem_runs hσ
      rw [ab_init_iff] at hv
      rw [InterpretedSystem.satisfiesPoint_know_iff]
      intro σ' hσ' t' hrel
      obtain ⟨p', rfl⟩ := ab_mem_runs hσ'
      exact (ab_init_iff p' t' a v).mpr (hv.trans (abObs_init_eq hrel))
    · intro σ hσ t a
      obtain ⟨p, rfl⟩ := ab_mem_runs hσ
      refine ⟨abInit p a, (ab_init_iff p t a _).mpr rfl, fun w hw ↦ ?_⟩
      exact (ab_init_iff p t a w).mp hw
  have hPR : PerfectRecall aldingaBelugaSystem := by
    rw [perfectRecall_iff]
    intro a σ hσ σ' hσ' t₁ t₂ t₂' hle hrel
    obtain ⟨p, rfl⟩ := ab_mem_runs hσ
    obtain ⟨p', rfl⟩ := ab_mem_runs hσ'
    have ht₂ := abObs_time_eq hrel
    subst ht₂
    refine ⟨t₁, hle, ?_⟩
    match t₁ with
    | 0 =>
      change abObs a (p, 0) = abObs a (p', 0)
      simp only [abObs]
      exact congrArg (fun x ↦ (x, (none : Option (Fin 2)), (none : Option (Fin 2 × Fin 3)), 0))
        (abObs_init_eq hrel)
    | 1 =>
      match t₂ with
      | 0 => omega
      | 1 => exact hrel
      | _ + 2 =>
        have hp := abObs_ge2_eq hrel
        subst hp
        rfl
    | k + 2 =>
      obtain ⟨m, rfl⟩ : ∃ m, t₂ = m + 2 := ⟨t₂ - 2, by omega⟩
      have hp := abObs_ge2_eq hrel
      subst hp
      rfl
  have hSDB : SecondDepthBroadcaster aldingaBelugaSystem := by
    rw [secondDepthBroadcaster_iff]
    intro σ hσ t
    obtain ⟨p, rfl⟩ := ab_mem_runs hσ
    refine ⟨0, fun φ hknow ↦ ?_⟩
    have hsat := InterpretedSystem.satisfiesPoint_of_know hknow
    refine ⟨max t 2, le_max_left t 2, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, max t 2 = m + 2 := ⟨max t 2 - 2, by omega⟩
    rw [hm, InterpretedSystem.satisfiesPoint_mutualKnow_iff]
    intro c
    rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff]
    intro b v hmem
    rw [ab_know_mutualKnow_ge2_iff]
    exact (ab_init_iff p t b v).mp
      ((PrimitiveValueFormula.satisfiesPoint_toFormula_iff.mp hsat) b v hmem)
  have hLMK : LargestMutuallyKnownChoiceCondition aldingaBelugaSystem := by
    rw [largestMutuallyKnownChoiceCondition_iff]
    refine ⟨maxStrategy, valueSelectionStrategy_maxStrategy _, ?_⟩
    rw [largestMutuallyKnownChoice_iff]
    intro σ hσ t a φ hφ
    obtain ⟨⟨⟨v₀, v₁⟩, s⟩, rfl⟩ := ab_mem_runs hσ
    match t with
    | 0 => exact absurd hφ.satisfies (ab_not_know_mutualKnow_zero ((v₀, v₁), s) a φ)
    | 1 =>
      rw [ab_choose_iff]
      rcases fin2_cases a with rfl | rfl
      · by_cases hs2 : s = 2
        · subst hs2
          have hmem0 : (0, v₀) ∈ φ.pairs := by
            have hsing : aldingaBelugaSystem.SatisfiesPoint (abRun ((v₀, v₁), 2))
                (abRun_mem _) 1 (know 0 (mutualKnow
                  ((PrimitiveValueFormula.singleton 0 v₀).toFormula (Extra := Empty)))) := by
              rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
                ab_know_mutualKnow_one_iff]
              exact ⟨rfl, Or.inl ⟨rfl, by simp⟩⟩
            exact ((PrimitiveValueFormula.propEntails_toFormula_iff (Extra := Empty) φ
              (PrimitiveValueFormula.singleton 0 v₀)).mp (hφ.strongest _ hsing))
              (PrimitiveValueFormula.mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
          have hno1 : ∀ w, (1, w) ∉ φ.pairs := by
            intro w hw
            have hk := (PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff.mp
              hφ.satisfies) 1 w hw
            have h := (ab_know_mutualKnow_one_iff ((v₀, v₁), 2) 0 1 w).mp hk
            simp at h
          dsimp only [abChoose]
          simp only [↓reduceIte]
          exact maxStrategy_eq_of_only_0 hmem0 hno1
        · have hmem1 : (1, v₁) ∈ φ.pairs := by
            have hsing : aldingaBelugaSystem.SatisfiesPoint (abRun ((v₀, v₁), s))
                (abRun_mem _) 1 (know 0 (mutualKnow
                  ((PrimitiveValueFormula.singleton 1 v₁).toFormula (Extra := Empty)))) := by
              rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
                ab_know_mutualKnow_one_iff]
              exact ⟨rfl, Or.inl ⟨rfl, by simp [hs2]⟩⟩
            exact ((PrimitiveValueFormula.propEntails_toFormula_iff (Extra := Empty) φ
              (PrimitiveValueFormula.singleton 1 v₁)).mp (hφ.strongest _ hsing))
              (PrimitiveValueFormula.mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
          have hno0 : ∀ w, (0, w) ∉ φ.pairs := by
            intro w hw
            have hk := (PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff.mp
              hφ.satisfies) 0 w hw
            have h := (ab_know_mutualKnow_one_iff ((v₀, v₁), s) 0 0 w).mp hk
            simp [hs2] at h
          dsimp only [abChoose]
          simp only [hs2, ↓reduceIte]
          exact maxStrategy_eq_of_only_1 hmem1 hno0
      · by_cases hs1 : s = 1
        · subst hs1
          have hmem1 : (1, v₁) ∈ φ.pairs := by
            have hsing : aldingaBelugaSystem.SatisfiesPoint (abRun ((v₀, v₁), 1))
                (abRun_mem _) 1 (know 1 (mutualKnow
                  ((PrimitiveValueFormula.singleton 1 v₁).toFormula (Extra := Empty)))) := by
              rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
                ab_know_mutualKnow_one_iff]
              exact ⟨rfl, Or.inr ⟨rfl, by simp⟩⟩
            exact ((PrimitiveValueFormula.propEntails_toFormula_iff (Extra := Empty) φ
              (PrimitiveValueFormula.singleton 1 v₁)).mp (hφ.strongest _ hsing))
              (PrimitiveValueFormula.mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
          have hno0 : ∀ w, (0, w) ∉ φ.pairs := by
            intro w hw
            have hk := (PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff.mp
              hφ.satisfies) 0 w hw
            have h := (ab_know_mutualKnow_one_iff ((v₀, v₁), 1) 1 0 w).mp hk
            simp at h
          dsimp only [abChoose]
          simp only [↓reduceIte]
          exact maxStrategy_eq_of_only_1 hmem1 hno0
        · have hmem0 : (0, v₀) ∈ φ.pairs := by
            have hsing : aldingaBelugaSystem.SatisfiesPoint (abRun ((v₀, v₁), s))
                (abRun_mem _) 1 (know 1 (mutualKnow
                  ((PrimitiveValueFormula.singleton 0 v₀).toFormula (Extra := Empty)))) := by
              rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
                ab_know_mutualKnow_one_iff]
              exact ⟨rfl, Or.inr ⟨rfl, by simp [hs1]⟩⟩
            exact ((PrimitiveValueFormula.propEntails_toFormula_iff (Extra := Empty) φ
              (PrimitiveValueFormula.singleton 0 v₀)).mp (hφ.strongest _ hsing))
              (PrimitiveValueFormula.mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
          have hno1 : ∀ w, (1, w) ∉ φ.pairs := by
            intro w hw
            have hk := (PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_toFormula_iff.mp
              hφ.satisfies) 1 w hw
            have h := (ab_know_mutualKnow_one_iff ((v₀, v₁), s) 1 1 w).mp hk
            simp [hs1] at h
          dsimp only [abChoose]
          simp only [hs1, ↓reduceIte]
          exact maxStrategy_eq_of_only_0 hmem0 hno1
    | k + 2 =>
      rw [ab_choose_iff]
      dsimp only [abChoose]
      have h0 : (0, v₀) ∈ φ.pairs := by
        have hsing : aldingaBelugaSystem.SatisfiesPoint (abRun ((v₀, v₁), s))
            (abRun_mem _) (k + 2) (know a (mutualKnow
              ((PrimitiveValueFormula.singleton 0 v₀).toFormula (Extra := Empty)))) := by
          rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
            ab_know_mutualKnow_ge2_iff]
          rfl
        exact ((PrimitiveValueFormula.propEntails_toFormula_iff (Extra := Empty) φ
          (PrimitiveValueFormula.singleton 0 v₀)).mp (hφ.strongest _ hsing))
          (PrimitiveValueFormula.mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
      have h1 : (1, v₁) ∈ φ.pairs := by
        have hsing : aldingaBelugaSystem.SatisfiesPoint (abRun ((v₀, v₁), s))
            (abRun_mem _) (k + 2) (know a (mutualKnow
              ((PrimitiveValueFormula.singleton 1 v₁).toFormula (Extra := Empty)))) := by
          rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
            ab_know_mutualKnow_ge2_iff]
          rfl
        exact ((PrimitiveValueFormula.propEntails_toFormula_iff (Extra := Empty) φ
          (PrimitiveValueFormula.singleton 1 v₁)).mp (hφ.strongest _ hsing))
          (PrimitiveValueFormula.mem_singleton_pairs.mpr ⟨rfl, rfl⟩)
      exact maxStrategy_eq_max_of_both h0 h1
  have hPre : ChoicePrecondition aldingaBelugaSystem := by
    rw [choicePrecondition_iff]
    intro σ hσ t a v hch
    obtain ⟨⟨⟨v₀, v₁⟩, s⟩, rfl⟩ := ab_mem_runs hσ
    rw [ab_choose_iff] at hch
    rw [satisfiesPoint_hasMutuallyKnownPrimitiveFormula_iff]
    match t with
    | 0 => exact hch.elim
    | 1 =>
      rcases fin2_cases a with rfl | rfl
      · by_cases hs2 : s = 2
        · refine ⟨PrimitiveValueFormula.singleton 0 v₀, ?_⟩
          rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
            ab_know_mutualKnow_one_iff]
          exact ⟨rfl, Or.inl ⟨rfl, by simp [hs2]⟩⟩
        · refine ⟨PrimitiveValueFormula.singleton 1 v₁, ?_⟩
          rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
            ab_know_mutualKnow_one_iff]
          exact ⟨rfl, Or.inl ⟨rfl, by simp [hs2]⟩⟩
      · by_cases hs1 : s = 1
        · refine ⟨PrimitiveValueFormula.singleton 1 v₁, ?_⟩
          rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
            ab_know_mutualKnow_one_iff]
          exact ⟨rfl, Or.inr ⟨rfl, by simp [hs1]⟩⟩
        · refine ⟨PrimitiveValueFormula.singleton 0 v₀, ?_⟩
          rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
            ab_know_mutualKnow_one_iff]
          exact ⟨rfl, Or.inr ⟨rfl, by simp [hs1]⟩⟩
    | k + 2 =>
      refine ⟨PrimitiveValueFormula.singleton 0 v₀, ?_⟩
      rw [PrimitiveValueFormula.satisfiesPoint_know_mutualKnow_singleton_iff,
        ab_know_mutualKnow_ge2_iff]
      rfl
  exact ⟨hCD, hLSI, hPR, hSDB, hLMK, hPre,
    stabilizingAgreement_of_perfectRecall_and_precondition hCD hLSI hPR hSDB hLMK hPre⟩

/-- Non-degeneracy of `aldingaBelugaSystem` at `t = 1` on run `((1, 0), 0)`: both kingdoms
mutually know `init_0(1)` (`E_𝒜 init_0(1)` holds), yet second-order mutual knowledge
`E_𝒜 E_𝒜 init_0(1)` fails because Aldinga cannot tell whether the dragon ate her messenger. -/
theorem aldingaBeluga_first_not_second_order_t1 :
    aldingaBelugaSystem.SatisfiesPoint (abRun ((1, 0), 0)) (abRun_mem _) 1
      (mutualKnow (initAtom 0 1)) ∧
    ¬ aldingaBelugaSystem.SatisfiesPoint (abRun ((1, 0), 0)) (abRun_mem _) 1
      (mutualKnow (mutualKnow (initAtom 0 1))) := by
  constructor
  · rw [InterpretedSystem.satisfiesPoint_mutualKnow_iff]
    intro a
    rw [ab_know_init_one_iff]
    rcases fin2_cases a with rfl | rfl
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩
  · intro hEE
    have hk0 := InterpretedSystem.satisfiesPoint_know_of_mutualKnow hEE 0
    have h := (ab_know_mutualKnow_one_iff ((1, 0), 0) 0 0 1).mp hk0
    simp at h

/-- Non-terminating choice revision in `aldingaBelugaSystem` (`main.tex:69`): on run
`((1, 0), 0)`, Aldinga makes no choice at `t = 0`, tentatively chooses `0` at `t = 1`, and
revises her choice to `1` for all `t ≥ 2`. -/
theorem aldingaBeluga_choice_revision :
    (∀ v : Fin 2, ¬ aldingaBelugaSystem.SatisfiesPoint (abRun ((1, 0), 0)) (abRun_mem _) 0
      (chooseAtom 0 v)) ∧
    aldingaBelugaSystem.SatisfiesPoint (abRun ((1, 0), 0)) (abRun_mem _) 1 (chooseAtom 0 0) ∧
    (∀ t : ℕ, 2 ≤ t →
      aldingaBelugaSystem.SatisfiesPoint (abRun ((1, 0), 0)) (abRun_mem _) t (chooseAtom 0 1)) := by
  refine ⟨fun v hv ↦ (ab_choose_iff _ 0 0 v).mp hv, ?_, fun t ht ↦ ?_⟩
  · rw [ab_choose_iff]
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    rw [ab_choose_iff]
    rfl

end AldingaBelugaWitness

end Papers.arxiv_2403_01025

end
