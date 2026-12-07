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

public import Papers.arxiv_2311_09787.MainTheorem
import Cslib.Foundations.Data.OmegaSequence.InfOcc
import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Example 1 (`ψ = X a`, `v = uu`) and Joint Non-Vacuity Witnesses

This module formalizes Example 1 (`example`, `main.tex:511-531`) and the automaton `A_{X a, uu}`
of Figure 1 (`next`, `main.tex:533-708`) of Belardinelli, Ferrando, and Malvone,
*3vLTL: A Tool to Generate Automata for Three-valued LTL* (`arXiv:2311.09787`, `main.tex`),
together with non-degenerate joint-hypothesis witnesses for `TransitionModel`, `evalPath`,
`evalState`, and `gnba` on `until` formulas across all three truth values.

## Main definitions

- `exampleFormula`: the formula `ψ = X a` over `AP = Unit`.
- `exampleB1` through `exampleB9`: the 9 elementary states `B₁, …, B₉` of `A_{X a, uu}`
  (`main.tex:521-524`).
- `witnessModel`: a 3-state, 2-atom non-deterministic `TransitionModel` realizing all three
  Kleene truth values (`tt`, `ff`, `uu`) for `q₀ U q₁` along distinct paths from `s₀ = 0`.

## Main results

- `exampleFormula_closure`: `cl(X a) = {a, ¬a, X a, ¬ X a}`.
- `example_card_states`, `example_all_states_eq`: `Q` has exact size 9 and consists of `B₁, …, B₉`.
- `example_start_states`: `Q₀ = {B₁, B₂, B₃}` for `v = uu`.
- `example_acceptSets`, `example_every_run_accepting`: `ℱ = {Q}`, so every infinite run is
  accepting.
- `example_transitions_from_init`, `example_transitions_from_posNext`,
  `example_transitions_from_negNext`: exact verification of all 27 transitions in Figure 1.
- `witnessModel_nonvacuity`: unconditional non-degenerate joint-hypothesis witness across all
  three truth values for `q₀ U q₁`.
-/

public section

namespace Papers.arxiv_2311_09787

open Cslib Cslib.Automata Cslib.Logic Filter

/-! ### Example 1 and Figure 1 (`main.tex:511-708`) -/

/-- The formula `ψ = X a` of Example 1 (`main.tex:512`), over the singleton atom set `Unit`. -/
def exampleFormula : Formula Unit :=
  .next (.atom ())

/-- Every atom of `Unit` occurs in `exampleFormula`, so `gnba` and `literalGNBA` coincide. -/
theorem exampleFormula_atoms_univ (q : Unit) : q ∈ exampleFormula.atoms := by
  cases q
  simp [exampleFormula]

/-- Exact equality between the repaired and literal Definition 6 automata on Example 1. -/
theorem example_gnba_eq_literalGNBA (v : Kleene.Value) :
    gnba exampleFormula v = literalGNBA exampleFormula v :=
  gnba_eq_literalGNBA_of_atoms_univ exampleFormula v exampleFormula_atoms_univ

/-- Exact closure `cl(X a) = {a, ¬a, X a, ¬ X a}` (`main.tex:517-518`). -/
theorem exampleFormula_closure :
    exampleFormula.closure =
      {.atom (), .neg (.atom ()), .next (.atom ()), .neg (.next (.atom ()))} := by
  ext φ
  simp only [exampleFormula, Formula.mem_closure_iff, Formula.subformulas_next,
    Formula.subformulas_atom, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ((rfl | rfl) | ⟨χ, rfl | rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨.atom (), Or.inr rfl, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨.next (.atom ()), Or.inl rfl, rfl⟩

/-- Helper to construct elementary states for `exampleFormula = X a`. -/
private theorem isElementary_exampleFormula {B : Finset (Formula Unit)}
    (hsub : B ⊆ exampleFormula.closure)
    (ha : .atom () ∈ B → .neg (.atom ()) ∉ B)
    (hx : .next (.atom ()) ∈ B → .neg (.next (.atom ())) ∉ B) :
    IsElementary exampleFormula B := by
  have hcl := exampleFormula_closure
  refine ⟨hsub, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro φ₁ φ₂ h; rw [hcl] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h <;> cases h
  · intro φ₁ φ₂ h; rw [hcl] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h <;> cases h
  · intro φ h; rw [hcl] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · cases h
    · injection h with h'; subst h'; exact ha
    · cases h
    · injection h with h'; subst h'; exact hx
  · intro φ h; rw [hcl] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h <;> cases h
  · intro φ₁ φ₂ h; rw [hcl] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h <;> cases h
  · intro φ₁ φ₂ h; rw [hcl] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h <;> cases h
  · intro φ₁ φ₂ h; rw [hcl] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h <;> cases h
  · intro φ₁ φ₂ h; rw [hcl] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h <;> cases h

/-- Elementary state `B₁ = ∅` (`main.tex:521`). -/
def exampleB1 : ElementarySet exampleFormula :=
  ⟨∅, isElementary_exampleFormula (by simp [exampleFormula_closure]) (by simp) (by simp)⟩

/-- Elementary state `B₂ = {a}` (`main.tex:521-522`). -/
def exampleB2 : ElementarySet exampleFormula :=
  ⟨{.atom ()}, isElementary_exampleFormula (by simp [exampleFormula_closure])
    (by simp) (by simp)⟩

/-- Elementary state `B₃ = {¬a}` (`main.tex:522`). -/
def exampleB3 : ElementarySet exampleFormula :=
  ⟨{.neg (.atom ())}, isElementary_exampleFormula (by simp [exampleFormula_closure])
    (by simp) (by simp)⟩

/-- Elementary state `B₄ = {X a}` (`main.tex:522`). -/
def exampleB4 : ElementarySet exampleFormula :=
  ⟨{.next (.atom ())}, isElementary_exampleFormula (by simp [exampleFormula_closure])
    (by simp) (by simp)⟩

/-- Elementary state `B₅ = {¬ X a}` (`main.tex:522`). -/
def exampleB5 : ElementarySet exampleFormula :=
  ⟨{.neg (.next (.atom ()))}, isElementary_exampleFormula (by simp [exampleFormula_closure])
    (by simp) (by simp)⟩

/-- Elementary state `B₆ = {a, X a}` (`main.tex:522-523`). -/
def exampleB6 : ElementarySet exampleFormula :=
  ⟨{.atom (), .next (.atom ())}, isElementary_exampleFormula (by simp [exampleFormula_closure])
    (by simp) (by simp)⟩

/-- Elementary state `B₇ = {a, ¬ X a}` (`main.tex:523`; labeled `B₈` in Figure 1). -/
def exampleB7 : ElementarySet exampleFormula :=
  ⟨{.atom (), .neg (.next (.atom ()))}, isElementary_exampleFormula
    (by simp [exampleFormula_closure]) (by simp) (by simp)⟩

/-- Elementary state `B₈ = {¬a, X a}` (`main.tex:523`; labeled `B₇` in Figure 1). -/
def exampleB8 : ElementarySet exampleFormula :=
  ⟨{.neg (.atom ()), .next (.atom ())}, isElementary_exampleFormula
    (by
      intro φ hφ
      rw [exampleFormula_closure]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hφ ⊢
      rcases hφ with rfl | rfl <;> simp)
    (by simp) (by simp)⟩

/-- Elementary state `B₉ = {¬a, ¬ X a}` (`main.tex:523-524`). -/
def exampleB9 : ElementarySet exampleFormula :=
  ⟨{.neg (.atom ()), .neg (.next (.atom ()))}, isElementary_exampleFormula
    (by
      intro φ hφ
      rw [exampleFormula_closure]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hφ ⊢
      rcases hφ with rfl | rfl <;> simp)
    (by simp) (by simp)⟩

/-- The state space of `A_{X a, uu}` has exact cardinality 9 (`main.tex:521-524`). -/
theorem example_card_states : Fintype.card (ElementarySet exampleFormula) = 9 := by
  have heq : exampleFormula = Formula.iterNext 1 () := by simp [exampleFormula]
  rw [heq]
  exact card_elementarySet_iterNext 1 ()

/-- Every elementary state of `A_{X a, uu}` is one of `B₁, …, B₉` (`main.tex:521-524`). -/
theorem example_all_states_eq (B : ElementarySet exampleFormula) :
    B = exampleB1 ∨ B = exampleB2 ∨ B = exampleB3 ∨ B = exampleB4 ∨ B = exampleB5 ∨
      B = exampleB6 ∨ B = exampleB7 ∨ B = exampleB8 ∨ B = exampleB9 := by
  have hsub := B.elementary.subset_closure
  rw [exampleFormula_closure] at hsub
  have ha_cl : .neg (.atom ()) ∈ exampleFormula.closure := by
    rw [exampleFormula_closure]; simp
  have hx_cl : .neg (.next (.atom ())) ∈ exampleFormula.closure := by
    rw [exampleFormula_closure]; simp
  have hna := B.elementary.consistent.not_both (.atom ()) ha_cl
  have hnx := B.elementary.consistent.not_both (.next (.atom ())) hx_cl
  have hcase : ∀ (f : Finset (Formula Unit)),
      (∀ φ ∈ f, φ = .atom () ∨ φ = .neg (.atom ()) ∨
        φ = .next (.atom ()) ∨ φ = .neg (.next (.atom ()))) →
      (.atom () ∈ B.formulas ↔ .atom () ∈ f) →
      (.neg (.atom ()) ∈ B.formulas ↔ .neg (.atom ()) ∈ f) →
      (.next (.atom ()) ∈ B.formulas ↔ .next (.atom ()) ∈ f) →
      (.neg (.next (.atom ())) ∈ B.formulas ↔ .neg (.next (.atom ())) ∈ f) →
      B.formulas = f := by
    intro f hf h1 h2 h3 h4
    ext φ
    constructor
    · intro hφ
      have hmem := hsub hφ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact h1.mp hφ
      · exact h2.mp hφ
      · exact h3.mp hφ
      · exact h4.mp hφ
    · intro hφ
      rcases hf φ hφ with rfl | rfl | rfl | rfl
      · exact h1.mpr hφ
      · exact h2.mpr hφ
      · exact h3.mpr hφ
      · exact h4.mpr hφ
  by_cases ha : .atom () ∈ B.formulas
  · have hna' : .neg (.atom ()) ∉ B.formulas := hna ha
    by_cases hx : .next (.atom ()) ∈ B.formulas
    · have hnx' : .neg (.next (.atom ())) ∉ B.formulas := hnx hx
      right; right; right; right; right; left
      apply ElementarySet.ext
      exact hcase _ (by simp [exampleB6]) (by simp [exampleB6, ha]) (by simp [exampleB6, hna'])
        (by simp [exampleB6, hx]) (by simp [exampleB6, hnx'])
    · by_cases hnx' : .neg (.next (.atom ())) ∈ B.formulas
      · right; right; right; right; right; right; left
        apply ElementarySet.ext
        exact hcase _ (by simp [exampleB7]) (by simp [exampleB7, ha]) (by simp [exampleB7, hna'])
          (by simp [exampleB7, hx]) (by simp [exampleB7, hnx'])
      · right; left
        apply ElementarySet.ext
        exact hcase _ (by simp [exampleB2]) (by simp [exampleB2, ha]) (by simp [exampleB2, hna'])
          (by simp [exampleB2, hx]) (by simp [exampleB2, hnx'])
  · by_cases hna' : .neg (.atom ()) ∈ B.formulas
    · by_cases hx : .next (.atom ()) ∈ B.formulas
      · have hnx' : .neg (.next (.atom ())) ∉ B.formulas := hnx hx
        right; right; right; right; right; right; right; left
        apply ElementarySet.ext
        exact hcase _ (by simp [exampleB8]) (by simp [exampleB8, ha]) (by simp [exampleB8, hna'])
          (by simp [exampleB8, hx]) (by simp [exampleB8, hnx'])
      · by_cases hnx' : .neg (.next (.atom ())) ∈ B.formulas
        · right; right; right; right; right; right; right; right
          apply ElementarySet.ext
          exact hcase _ (by simp [exampleB9]) (by simp [exampleB9, ha]) (by simp [exampleB9, hna'])
            (by simp [exampleB9, hx]) (by simp [exampleB9, hnx'])
        · right; right; left
          apply ElementarySet.ext
          exact hcase _ (by simp [exampleB3]) (by simp [exampleB3, ha]) (by simp [exampleB3, hna'])
            (by simp [exampleB3, hx]) (by simp [exampleB3, hnx'])
    · by_cases hx : .next (.atom ()) ∈ B.formulas
      · have hnx' : .neg (.next (.atom ())) ∉ B.formulas := hnx hx
        right; right; right; left
        apply ElementarySet.ext
        exact hcase _ (by simp [exampleB4]) (by simp [exampleB4, ha]) (by simp [exampleB4, hna'])
          (by simp [exampleB4, hx]) (by simp [exampleB4, hnx'])
      · by_cases hnx' : .neg (.next (.atom ())) ∈ B.formulas
        · right; right; right; right; left
          apply ElementarySet.ext
          exact hcase _ (by simp [exampleB5]) (by simp [exampleB5, ha]) (by simp [exampleB5, hna'])
            (by simp [exampleB5, hx]) (by simp [exampleB5, hnx'])
        · left
          apply ElementarySet.ext
          exact hcase _ (by simp [exampleB1]) (by simp [exampleB1, ha]) (by simp [exampleB1, hna'])
            (by simp [exampleB1, hx]) (by simp [exampleB1, hnx'])

private theorem mem_init_triple_iff (B : ElementarySet exampleFormula) :
    B ∈ ({exampleB1, exampleB2, exampleB3} : Set _) ↔
      .next (.atom ()) ∉ B.formulas ∧ .neg (.next (.atom ())) ∉ B.formulas := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp [exampleB1, exampleB2, exampleB3]
  · rintro ⟨hx, hnx⟩
    rcases example_all_states_eq B with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · simp [exampleB4] at hx
    · simp [exampleB5] at hnx
    · simp [exampleB6] at hx
    · simp [exampleB7] at hnx
    · simp [exampleB8] at hx
    · simp [exampleB9] at hnx

private theorem mem_unkAtom_triple_iff (B : ElementarySet exampleFormula) :
    B ∈ ({exampleB1, exampleB4, exampleB5} : Set _) ↔
      .atom () ∉ B.formulas ∧ .neg (.atom ()) ∉ B.formulas := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp [exampleB1, exampleB4, exampleB5]
  · rintro ⟨ha, hna⟩
    rcases example_all_states_eq B with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · simp [exampleB2] at ha
    · simp [exampleB3] at hna
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · simp [exampleB6] at ha
    · simp [exampleB7] at ha
    · simp [exampleB8] at hna
    · simp [exampleB9] at hna

private theorem mem_posAtom_triple_iff (B : ElementarySet exampleFormula) :
    B ∈ ({exampleB2, exampleB6, exampleB7} : Set _) ↔ .atom () ∈ B.formulas := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp [exampleB2, exampleB6, exampleB7]
  · intro ha
    rcases example_all_states_eq B with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [exampleB1] at ha
    · exact Or.inl rfl
    · simp [exampleB3] at ha
    · simp [exampleB4] at ha
    · simp [exampleB5] at ha
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · simp [exampleB8] at ha
    · simp [exampleB9] at ha

private theorem mem_negAtom_triple_iff (B : ElementarySet exampleFormula) :
    B ∈ ({exampleB3, exampleB8, exampleB9} : Set _) ↔ .neg (.atom ()) ∈ B.formulas := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp [exampleB3, exampleB8, exampleB9]
  · intro hna
    rcases example_all_states_eq B with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [exampleB1] at hna
    · simp [exampleB2] at hna
    · exact Or.inl rfl
    · simp [exampleB4] at hna
    · simp [exampleB5] at hna
    · simp [exampleB6] at hna
    · simp [exampleB7] at hna
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- The initial states of `A_{X a, uu}` are exactly `Q₀ = {B₁, B₂, B₃}` (`main.tex:524-526`). -/
theorem example_start_states :
    (gnba exampleFormula .unknown).start = {exampleB1, exampleB2, exampleB3} := by
  ext B
  rw [gnba_start, mem_startStates_unknown, mem_init_triple_iff]
  rfl

/-- The acceptance family of `A_{X a, uu}` is `{Q}` since `X a` contains no until operators
(`main.tex:527-528`). -/
theorem example_acceptSets :
    (gnba exampleFormula .unknown).acceptSets = {Set.univ} := by
  ext F
  rw [gnba_acceptSets, mem_acceptSetsOf_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨φ₁, φ₂, hcl, rfl⟩ | rfl)
    · rw [exampleFormula_closure] at hcl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcl
      rcases hcl with h | h | h | h <;> cases h
    · rfl
  · exact Or.inr

/-- Every infinite run in `A_{X a, uu}` is accepting (`main.tex:528-530`). -/
theorem example_every_run_accepting {w : ωSequence (Set (Literal Unit))}
    {ρ : ωSequence (ElementarySet exampleFormula)}
    (hrun : (gnba exampleFormula .unknown).Run w ρ) :
    (gnba exampleFormula .unknown).IsAcceptingRun w ρ := by
  rw [GNBA.isAcceptingRun_iff_frequently]
  refine ⟨hrun, fun F hF => ?_⟩
  rw [example_acceptSets, Set.mem_singleton_iff] at hF
  subst hF
  exact Filter.Frequently.of_forall fun _ => Set.mem_univ _

/-- Exact characterization of `StepRel exampleFormula B B'` (all 27 transitions of Figure 1,
`main.tex:533-708`):
- From `B₁, B₂, B₃` (neither `X a` nor `¬ X a` in `B`), targets are `{B₁, B₄, B₅}`.
- From `B₄, B₆, B₈` (`X a ∈ B`), targets are `{B₂, B₆, B₇}`.
- From `B₅, B₇, B₉` (`¬ X a ∈ B`), targets are `{B₃, B₈, B₉}`. -/
theorem example_stepRel_iff (B B' : ElementarySet exampleFormula) :
    StepRel exampleFormula B B' ↔
      ((.next (.atom ()) ∈ B.formulas ↔ .atom () ∈ B'.formulas) ∧
        (.neg (.next (.atom ())) ∈ B.formulas ↔ .neg (.atom ()) ∈ B'.formulas)) := by
  have hcl_x : .next (.atom ()) ∈ exampleFormula.closure := by
    rw [exampleFormula_closure]; simp
  constructor
  · intro h
    exact ⟨h.next_mem (.atom ()) hcl_x, h.neg_next_mem (.atom ()) hcl_x⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro φ h
      rw [exampleFormula_closure] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · cases h
      · cases h
      · injection h with h'; subst h'; exact h1
      · cases h
    · intro φ h
      rw [exampleFormula_closure] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · cases h
      · cases h
      · injection h with h'; subst h'; exact h2
      · cases h
    · intro φ₁ φ₂ h
      rw [exampleFormula_closure] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h <;> cases h
    · intro φ₁ φ₂ h
      rw [exampleFormula_closure] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h <;> cases h

/-- Figure 1 transitions from initial states `{B₁, B₂, B₃}` target exactly `{B₁, B₄, B₅}`. -/
theorem example_transitions_from_init {B B' : ElementarySet exampleFormula}
    (hB : B ∈ ({exampleB1, exampleB2, exampleB3} : Set _)) :
    StepRel exampleFormula B B' ↔ B' ∈ ({exampleB1, exampleB4, exampleB5} : Set _) := by
  rcases (mem_init_triple_iff B).mp hB with ⟨hx, hnx⟩
  rw [example_stepRel_iff, mem_unkAtom_triple_iff]
  simp only [hx, hnx, false_iff]

/-- Figure 1 transitions from `{B₄, B₆, B₈}` (`X a ∈ B`) target exactly `{B₂, B₆, B₇}`. -/
theorem example_transitions_from_posNext {B B' : ElementarySet exampleFormula}
    (hB : B ∈ ({exampleB4, exampleB6, exampleB8} : Set _)) :
    StepRel exampleFormula B B' ↔ B' ∈ ({exampleB2, exampleB6, exampleB7} : Set _) := by
  have hx : .next (.atom ()) ∈ B.formulas := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
    rcases hB with rfl | rfl | rfl <;> simp [exampleB4, exampleB6, exampleB8]
  have hnx : .neg (.next (.atom ())) ∉ B.formulas := by
    have hcl : .neg (.next (.atom ())) ∈ exampleFormula.closure := by
      rw [exampleFormula_closure]; simp
    exact B.elementary.consistent.not_both (.next (.atom ())) hcl hx
  rw [example_stepRel_iff, mem_posAtom_triple_iff]
  simp only [hx, hnx, true_iff, false_iff]
  constructor
  · exact And.left
  · intro ha
    have hcl : .neg (.atom ()) ∈ exampleFormula.closure := by
      rw [exampleFormula_closure]; simp
    exact ⟨ha, B'.elementary.consistent.not_both (.atom ()) hcl ha⟩

/-- Figure 1 transitions from `{B₅, B₇, B₉}` (`¬ X a ∈ B`) target exactly `{B₃, B₈, B₉}`. -/
theorem example_transitions_from_negNext {B B' : ElementarySet exampleFormula}
    (hB : B ∈ ({exampleB5, exampleB7, exampleB9} : Set _)) :
    StepRel exampleFormula B B' ↔ B' ∈ ({exampleB3, exampleB8, exampleB9} : Set _) := by
  have hnx : .neg (.next (.atom ())) ∈ B.formulas := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
    rcases hB with rfl | rfl | rfl <;> simp [exampleB5, exampleB7, exampleB9]
  have hx : .next (.atom ()) ∉ B.formulas := by
    intro h
    have hcl : .neg (.next (.atom ())) ∈ exampleFormula.closure := by
      rw [exampleFormula_closure]; simp
    exact B.elementary.consistent.not_both (.next (.atom ())) hcl h hnx
  rw [example_stepRel_iff, mem_negAtom_triple_iff]
  simp only [hx, hnx, true_iff, false_iff]
  constructor
  · exact And.right
  · intro hna
    refine ⟨fun ha => ?_, hna⟩
    have hcl : .neg (.atom ()) ∈ exampleFormula.closure := by
      rw [exampleFormula_closure]; simp
    exact B'.elementary.consistent.not_both (.atom ()) hcl ha hna

/-- Concrete accepted and rejected words for `A_{X a, uu}`: a trace with `a = tt` at step 0 and
`a = uu` afterwards is accepted, whereas a trace with `a = tt` at step 1 is rejected. -/
theorem example_word_membership :
    let wUnk : ωSequence (Set (Literal Unit)) :=
      ωSequence.mk fun i => if i = 0 then {Literal.pos ()} else ∅
    let wTrue : ωSequence (Set (Literal Unit)) :=
      ωSequence.mk fun i => if i = 1 then {Literal.pos ()} else ∅
    wUnk ∈ ωAcceptor.language (gnba exampleFormula .unknown) ∧
      wTrue ∉ ωAcceptor.language (gnba exampleFormula .unknown) ∧
      wTrue ∈ ωAcceptor.language (gnba exampleFormula .true) := by
  intro wUnk wTrue
  have hconsU : ∀ i, ConsistentLitSet (wUnk i) := by
    intro i; rw [consistentLitSet_iff]
    intro q ⟨hp, hn⟩
    by_cases hi : i = 0 <;> simp [wUnk, hi] at hp hn
  have hconsT : ∀ i, ConsistentLitSet (wTrue i) := by
    intro i; rw [consistentLitSet_iff]
    intro q ⟨hp, hn⟩
    by_cases hi : i = 1 <;> simp [wTrue, hi] at hp hn
  have hevalU : evalLitTrace wUnk exampleFormula = .unknown := by
    rw [evalLitTrace_eq_evalTrace, exampleFormula, evalTrace_next, evalTrace_atom]
    simp only [ωSequence.get_tail, ωSequence.get_map]
    have h1 : wUnk 1 = ∅ := by simp [wUnk]
    rw [h1]
    cases hv : valuationOfLitSet (∅ : Set (Literal Unit)) () with
    | true =>
      have := (valuationOfLitSet_eq_true_iff (h1 ▸ hconsU 1) ()).mp hv
      exact False.elim this
    | false =>
      have := (valuationOfLitSet_eq_false_iff (h1 ▸ hconsU 1) ()).mp hv
      exact False.elim this
    | unknown => rfl
  have hevalT : evalLitTrace wTrue exampleFormula = .true := by
    rw [evalLitTrace_eq_evalTrace, exampleFormula, evalTrace_next, evalTrace_atom]
    simp only [ωSequence.get_tail, ωSequence.get_map]
    rw [valuationOfLitSet_eq_true_iff (hconsT 1) ()]
    simp [wTrue]
  simp only [gnba_language_eq_paths, mem_paths_iff]
  refine ⟨⟨hconsU, hevalU⟩, ?_, ⟨hconsT, hevalT⟩⟩
  intro h
  rw [hevalT] at h
  cases h.2

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- A concrete 3-state, 2-atom non-deterministic `TransitionModel` (`Fin 3`, `Fin 2`):
- transitions: `0 ⟶ 0`, `0 ⟶ 1`, `1 ⟶ 1`, `1 ⟶ 2`, `2 ⟶ 0`;
- valuations:
  - state `0`: `q₀ = tt`, `q₁ = ff`;
  - state `1`: `q₀ = tt`, `q₁ = uu`;
  - state `2`: `q₀ = ff`, `q₁ = tt`. -/
def witnessModel : TransitionModel (Fin 3) (Fin 2) where
  finite := inferInstance
  init := 0
  trans := { p |
    (p.1 = 0 ∧ (p.2 = 0 ∨ p.2 = 1)) ∨ (p.1 = 1 ∧ (p.2 = 1 ∨ p.2 = 2)) ∨ (p.1 = 2 ∧ p.2 = 0) }
  serial s := by
    fin_cases s
    · exact ⟨1, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · exact ⟨2, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩
    · exact ⟨0, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  val s q :=
    match s.val, q.val with
    | 0, 0 => .true
    | 0, _ => .false
    | 1, 0 => .true
    | 1, _ => .unknown
    | _, 0 => .false
    | _, _ => .true

/-- Joint non-vacuity witness: on the 3-state non-deterministic Transition Model `witnessModel`
and the formula `φ = q₀ U q₁`, three distinct valid paths starting at `s₀ = 0` realize all three
truth values `tt`, `ff`, `uu`, are accepted by the corresponding GNBAs `A_{φ, tt}`, `A_{φ, ff}`,
`A_{φ, uu}`, and witness `((witnessModel, 0) ⊨³ A (q₀ U q₁)) = ff`. -/
theorem witnessModel_nonvacuity :
    let φ : Formula (Fin 2) := .until (.atom 0) (.atom 1)
    let pTrue : ωSequence (Fin 3) := ωSequence.mk fun i => ⟨i % 3, Nat.mod_lt i (by omega)⟩
    let pFalse : ωSequence (Fin 3) := ωSequence.const 0
    let pUnk : ωSequence (Fin 3) := ωSequence.mk fun i => if i = 0 then (0 : Fin 3) else 1
    pTrue 0 = witnessModel.init ∧ witnessModel.IsPath pTrue ∧
      witnessModel.evalPath pTrue φ = .true ∧
      witnessModel.litTraceOfPath pTrue ∈ ωAcceptor.language (gnba φ .true) ∧
    pFalse 0 = witnessModel.init ∧ witnessModel.IsPath pFalse ∧
      witnessModel.evalPath pFalse φ = .false ∧
      witnessModel.litTraceOfPath pFalse ∈ ωAcceptor.language (gnba φ .false) ∧
    pUnk 0 = witnessModel.init ∧ witnessModel.IsPath pUnk ∧
      witnessModel.evalPath pUnk φ = .unknown ∧
      witnessModel.litTraceOfPath pUnk ∈ ωAcceptor.language (gnba φ .unknown) ∧
    witnessModel.evalState witnessModel.init φ = .false := by
  intro φ pTrue pFalse pUnk
  have hpT_path : witnessModel.IsPath pTrue := by
    rw [TransitionModel.isPath_iff]
    intro i
    have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hmod with h | h | h
    · left
      refine ⟨Fin.ext h, Or.inr (Fin.ext ?_)⟩
      change (i + 1) % 3 = 1; omega
    · right; left
      refine ⟨Fin.ext h, Or.inr (Fin.ext ?_)⟩
      change (i + 1) % 3 = 2; omega
    · right; right
      refine ⟨Fin.ext h, Fin.ext ?_⟩
      change (i + 1) % 3 = 0; omega
  have hpT_eval : witnessModel.evalPath pTrue φ = .true := by
    rw [TransitionModel.evalPath_until_eq_true_iff]
    refine ⟨2, ?_, ?_⟩
    · simp only [TransitionModel.evalPath_atom, ωSequence.get_drop]
      rfl
    · intro j hj
      simp only [TransitionModel.evalPath_atom, ωSequence.get_drop]
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl <;> rfl
  have hpF_path : witnessModel.IsPath pFalse := by
    rw [TransitionModel.isPath_iff]
    intro _
    exact Or.inl ⟨rfl, Or.inl rfl⟩
  have hpF_eval : witnessModel.evalPath pFalse φ = .false := by
    rw [TransitionModel.evalPath_until_eq_false_iff]
    refine Or.inl fun _ => ?_
    simp only [TransitionModel.evalPath_atom, ωSequence.get_drop]
    rfl
  have hpU_path : witnessModel.IsPath pUnk := by
    rw [TransitionModel.isPath_iff]
    intro i
    cases i with
    | zero => exact Or.inl ⟨rfl, Or.inr rfl⟩
    | succ _ => exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hpU_eval : witnessModel.evalPath pUnk φ = .unknown := by
    cases hv : witnessModel.evalPath pUnk φ with
    | true =>
      rcases (TransitionModel.evalPath_until_eq_true_iff witnessModel pUnk _ _).mp hv with
        ⟨k, hk, _⟩
      simp only [TransitionModel.evalPath_atom, ωSequence.get_drop] at hk
      cases k with
      | zero => cases hk
      | succ _ => cases hk
    | false =>
      rcases (TransitionModel.evalPath_until_eq_false_iff witnessModel pUnk _ _).mp hv with
        hall | ⟨j, hj, _⟩
      · have h1 := hall 1
        simp only [TransitionModel.evalPath_atom, ωSequence.get_drop] at h1
        cases h1
      · simp only [TransitionModel.evalPath_atom, ωSequence.get_drop] at hj
        cases j with
        | zero => cases hj
        | succ _ => cases hj
    | unknown => rfl
  have hstate : witnessModel.evalState witnessModel.init φ = .false := by
    rw [TransitionModel.evalState_eq_false_iff]
    exact ⟨pFalse, rfl, hpF_path, hpF_eval⟩
  exact ⟨rfl, hpT_path, hpT_eval,
    (gnba_accepts_transitionModel_path_iff witnessModel pTrue φ .true).mp hpT_eval,
    rfl, hpF_path, hpF_eval,
    (gnba_accepts_transitionModel_path_iff witnessModel pFalse φ .false).mp hpF_eval,
    rfl, hpU_path, hpU_eval,
    (gnba_accepts_transitionModel_path_iff witnessModel pUnk φ .unknown).mp hpU_eval,
    hstate⟩

end Papers.arxiv_2311_09787
