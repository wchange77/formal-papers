module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Zhimei Ren, "Confidence on the
   Focal: Conformal Prediction with Selection-Conditional Coverage", arXiv:2403.03868 (v3),
   https://arxiv.org/abs/2403.03868. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Tactic.FinCases

/-!
# Selection-Conditional Coverage, False Coverage Rate, and Taxonomy Relations

Formalization of Section 2 (`setup.tex`) and Appendices D.1–D.3 (`appendix.tex:644-752`) of
Jin and Ren, *Confidence on the Focal: Conformal Prediction with Selection-Conditional Coverage*
(`arXiv:2403.03868v3`):

1. **Selection-conditional coverage notions**:
   - Selection events `selectionEvent` (`j ∈ Ŝ`) and taxonomy-restricted selection events
     `selectionTaxonomyEvent` (`j ∈ Ŝ ∧ Ŝ ∈ 𝔖`).
   - Strong selection-conditional coverage `HasStrongSelectionCoverage` and weak
     selection-conditional coverage
     `HasWeakSelectionCoverage`.
   - False coverage proportion `fcp` and false coverage rate `fcr`.
2. **Relations among selective coverage notions**:
   - **Proposition 1** (`\label{prop:strong_weak}`, `strong_implies_weak_selection_coverage`):
     strong selection-conditional coverage of a cell-indexed family `{Ĉ^{(ℓ)}}` across a mutually
     disjoint taxonomy family `{𝔖_ℓ}` covering `2^{[m]}` implies weak selection-conditional
     coverage for the spliced prediction set `Ĉ = Ĉ^{(ℓ)}` on `Ŝ ∈ 𝔖_ℓ` (`splicedPredictionSet`).
   - **Proposition 2** (`\label{prop:notions}`, `fcr_le_mul_prob_nonempty_of_strong_coverage`,
     `fcr_le_of_strong_coverage`): strong selection-conditional coverage of a cell-indexed family
     `{Ĉ^{(ℓ)}}` across a mutually disjoint fixed-cardinality taxonomy family covering `2^{[m]}`
     implies `FCR ≤ α * ℙ(Ŝ ≠ ∅) ≤ α` for the spliced prediction set `Ĉ`.
   - **Proposition 3** (`\label{prop:weak_FCR}`, `exists_weak_selection_coverage_not_fcr_le`): for
     every `α ∈ (0, 1)`, an explicit two-unit instance on a probability space where weak
     selection-conditional coverage holds with exact probability `1 - α` for every test unit
     `j ∈ {1, 2}`, while `FCR = 2α / (1 + α) > α`.

## Main declarations

- `Papers.arxiv_2403_03868.selectionEvent`
- `Papers.arxiv_2403_03868.selectionTaxonomyEvent`
- `Papers.arxiv_2403_03868.coverageEvent`
- `Papers.arxiv_2403_03868.miscoverageEvent`
- `Papers.arxiv_2403_03868.HasStrongSelectionCoverage`
- `Papers.arxiv_2403_03868.HasWeakSelectionCoverage`
- `Papers.arxiv_2403_03868.splicedPredictionSet`
- `Papers.arxiv_2403_03868.fcp`
- `Papers.arxiv_2403_03868.fcr`
- `Papers.arxiv_2403_03868.strong_implies_weak_selection_coverage`
- `Papers.arxiv_2403_03868.fcr_le_mul_prob_nonempty_of_strong_coverage`
- `Papers.arxiv_2403_03868.fcr_le_of_strong_coverage`
- `Papers.arxiv_2403_03868.exists_spliced_strong_coverage_witness`
- `Papers.arxiv_2403_03868.exists_weak_selection_coverage_not_fcr_le`

## Source correspondence

- `\label{eq:def_sel_coverage}` (`intro.tex:81-83`): `HasWeakSelectionCoverage`.
- `\label{eq:def_cond_cov_set}` (`setup.tex:42-45`): `HasStrongSelectionCoverage`.
- **Proposition 1** (`\label{prop:strong_weak}`, `setup.tex:96-105`, `appendix.tex:644-664`):
  `splicedPredictionSet`, `strong_implies_weak_selection_coverage`,
  `strong_implies_weak_selection_coverage_spliced`, `cond_coverage_ge_of_strong_selection_coverage`.
- `\label{eq:def_fcr}` (`setup.tex:116-119`): `fcp`, `fcr`, `fcr_fin_one_eq_measureReal`.
- **Proposition 2** (`\label{prop:notions}`, `setup.tex:135-146`, `appendix.tex:668-710`):
  `fcr_le_mul_prob_nonempty_of_strong_coverage`, `fcr_le_of_strong_coverage`,
  `fcr_le_mul_prob_nonempty_of_strong_coverage_spliced`, `fcr_le_of_strong_coverage_spliced`,
  `exists_spliced_strong_coverage_witness`.
- **Proposition 3** (`\label{prop:weak_FCR}`, `setup.tex:182-186`, `appendix.tex:714-752`):
  `weakFcrMeasure`, `weakFcrSelection`, `weakFcrPredictionSet`,
  `weakFcr_hasWeakSelectionCoverage`, `weakFcr_fcr_eq`, `weakFcr_fcr_gt`,
  `exists_weak_selection_coverage_not_fcr_le`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2403_03868

/-! ### Selection events and selection-conditional coverage -/

section EventDefinitions

variable {Ω 𝒴 : Type*} {m : ℕ}

/-- The event `{ω | j ∈ Ŝ(ω)}` that test unit `j` is selected by the focal selection set `Ŝ`. -/
@[expose] def selectionEvent (Shat : Ω → Finset (Fin m)) (j : Fin m) : Set Ω :=
  {ω | j ∈ Shat ω}

theorem selectionEvent_def (Shat : Ω → Finset (Fin m)) (j : Fin m) :
    selectionEvent Shat j = {ω | j ∈ Shat ω} := by
  rfl

@[simp, grind =]
theorem mem_selectionEvent_iff (Shat : Ω → Finset (Fin m)) (j : Fin m) (ω : Ω) :
    ω ∈ selectionEvent Shat j ↔ j ∈ Shat ω := by
  exact Iff.rfl

/-- The taxonomy-refined selection event `{ω | j ∈ Ŝ(ω) ∧ Ŝ(ω) ∈ 𝔖}` that test unit `j` is
selected and the realized selection set `Ŝ(ω)` belongs to the selection taxonomy `𝔖`. -/
@[expose] def selectionTaxonomyEvent (Shat : Ω → Finset (Fin m)) (j : Fin m)
    (𝔖 : Set (Finset (Fin m))) : Set Ω :=
  {ω | j ∈ Shat ω ∧ Shat ω ∈ 𝔖}

theorem selectionTaxonomyEvent_def (Shat : Ω → Finset (Fin m)) (j : Fin m)
    (𝔖 : Set (Finset (Fin m))) :
    selectionTaxonomyEvent Shat j 𝔖 = {ω | j ∈ Shat ω ∧ Shat ω ∈ 𝔖} := by
  rfl

@[simp, grind =]
theorem mem_selectionTaxonomyEvent_iff (Shat : Ω → Finset (Fin m)) (j : Fin m)
    (𝔖 : Set (Finset (Fin m))) (ω : Ω) :
    ω ∈ selectionTaxonomyEvent Shat j 𝔖 ↔ j ∈ Shat ω ∧ Shat ω ∈ 𝔖 := by
  exact Iff.rfl

@[simp]
theorem selectionTaxonomyEvent_univ (Shat : Ω → Finset (Fin m)) (j : Fin m) :
    selectionTaxonomyEvent Shat j Set.univ = selectionEvent Shat j := by
  ext ω
  simp [selectionTaxonomyEvent_def, selectionEvent_def]

@[simp]
theorem selectionTaxonomyEvent_empty (Shat : Ω → Finset (Fin m)) (j : Fin m) :
    selectionTaxonomyEvent Shat j ∅ = ∅ := by
  ext ω
  simp [selectionTaxonomyEvent_def]

/-- The coverage event `{ω | Y_j(ω) ∈ Ĉ_j(ω)}` that the outcome of test unit `j` is covered by its
prediction set `Ĉ_j`. -/
@[expose] def coverageEvent (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (j : Fin m) :
    Set Ω :=
  {ω | Y j ω ∈ Chat j ω}

theorem coverageEvent_def (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (j : Fin m) :
    coverageEvent Y Chat j = {ω | Y j ω ∈ Chat j ω} := by
  rfl

@[simp, grind =]
theorem mem_coverageEvent_iff (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (j : Fin m)
    (ω : Ω) :
    ω ∈ coverageEvent Y Chat j ↔ Y j ω ∈ Chat j ω := by
  exact Iff.rfl

/-- The miscoverage event `{ω | Y_j(ω) ∉ Ĉ_j(ω)}` that the outcome of test unit `j` is missed by
its prediction set `Ĉ_j`. -/
@[expose] def miscoverageEvent (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (j : Fin m) :
    Set Ω :=
  {ω | Y j ω ∉ Chat j ω}

theorem miscoverageEvent_def (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (j : Fin m) :
    miscoverageEvent Y Chat j = {ω | Y j ω ∉ Chat j ω} := by
  rfl

@[simp, grind =]
theorem mem_miscoverageEvent_iff (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (j : Fin m)
    (ω : Ω) :
    ω ∈ miscoverageEvent Y Chat j ↔ Y j ω ∉ Chat j ω := by
  exact Iff.rfl

@[simp]
theorem compl_coverageEvent (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (j : Fin m) :
    (coverageEvent Y Chat j)ᶜ = miscoverageEvent Y Chat j := by
  rfl

@[simp]
theorem compl_miscoverageEvent (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (j : Fin m) :
    (miscoverageEvent Y Chat j)ᶜ = coverageEvent Y Chat j := by
  ext ω
  simp [miscoverageEvent_def, coverageEvent_def]

end EventDefinitions

section CoverageDefinitions

variable {Ω 𝒴 : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- **Strong selection-conditional coverage** (`\label{eq:def_cond_cov_set}`, `setup.tex:42-45`):
for test unit `j` and selection taxonomy `𝔖`, whenever the conditioning event
`{ω | j ∈ Ŝ(ω) ∧ Ŝ(ω) ∈ 𝔖}` has nonzero measure under `μ`, the conditional probability
`ℙ(Y_{n+j} ∈ Ĉ_{α,n+j} | j ∈ Ŝ, Ŝ ∈ 𝔖)` is at least `1 - α`. -/
@[expose] def HasStrongSelectionCoverage (μ : Measure Ω) (Shat : Ω → Finset (Fin m))
    (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (α : ℝ) (j : Fin m)
    (𝔖 : Set (Finset (Fin m))) : Prop :=
  μ (selectionTaxonomyEvent Shat j 𝔖) ≠ 0 →
    1 - α ≤ (μ[|selectionTaxonomyEvent Shat j 𝔖]).real (coverageEvent Y Chat j)

theorem hasStrongSelectionCoverage_def (μ : Measure Ω) (Shat : Ω → Finset (Fin m))
    (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (α : ℝ) (j : Fin m)
    (𝔖 : Set (Finset (Fin m))) :
    HasStrongSelectionCoverage μ Shat Y Chat α j 𝔖 =
      (μ (selectionTaxonomyEvent Shat j 𝔖) ≠ 0 →
        1 - α ≤ (μ[|selectionTaxonomyEvent Shat j 𝔖]).real (coverageEvent Y Chat j)) := by
  rfl

@[grind =]
theorem hasStrongSelectionCoverage_iff (μ : Measure Ω) (Shat : Ω → Finset (Fin m))
    (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (α : ℝ) (j : Fin m)
    (𝔖 : Set (Finset (Fin m))) :
    HasStrongSelectionCoverage μ Shat Y Chat α j 𝔖 ↔
      (μ (selectionTaxonomyEvent Shat j 𝔖) ≠ 0 →
        1 - α ≤ (μ[|selectionTaxonomyEvent Shat j 𝔖]).real (coverageEvent Y Chat j)) := by
  exact Iff.rfl

/-- **Weak selection-conditional coverage** (`\label{eq:def_sel_coverage}`, `intro.tex:81-83`):
for test unit `j`, whenever `{ω | j ∈ Ŝ(ω)}` has nonzero measure under `μ`, the conditional
probability `ℙ(Y_{n+j} ∈ Ĉ_{α,n+j} | j ∈ Ŝ)` is at least `1 - α`. -/
@[expose] def HasWeakSelectionCoverage (μ : Measure Ω) (Shat : Ω → Finset (Fin m))
    (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (α : ℝ) (j : Fin m) : Prop :=
  μ (selectionEvent Shat j) ≠ 0 →
    1 - α ≤ (μ[|selectionEvent Shat j]).real (coverageEvent Y Chat j)

theorem hasWeakSelectionCoverage_def (μ : Measure Ω) (Shat : Ω → Finset (Fin m))
    (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (α : ℝ) (j : Fin m) :
    HasWeakSelectionCoverage μ Shat Y Chat α j =
      (μ (selectionEvent Shat j) ≠ 0 →
        1 - α ≤ (μ[|selectionEvent Shat j]).real (coverageEvent Y Chat j)) := by
  rfl

@[grind =]
theorem hasWeakSelectionCoverage_iff (μ : Measure Ω) (Shat : Ω → Finset (Fin m))
    (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (α : ℝ) (j : Fin m) :
    HasWeakSelectionCoverage μ Shat Y Chat α j ↔
      (μ (selectionEvent Shat j) ≠ 0 →
        1 - α ≤ (μ[|selectionEvent Shat j]).real (coverageEvent Y Chat j)) := by
  exact Iff.rfl

/-- Taking the full taxonomy `𝔖 = 2^{[m]}` (`Set.univ`) in strong selection-conditional coverage
recovers weak selection-conditional coverage (`setup.tex:62-66`). -/
theorem hasStrongSelectionCoverage_univ_iff (μ : Measure Ω) (Shat : Ω → Finset (Fin m))
    (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) (α : ℝ) (j : Fin m) :
    HasStrongSelectionCoverage μ Shat Y Chat α j Set.univ ↔
      HasWeakSelectionCoverage μ Shat Y Chat α j := by
  simp [HasStrongSelectionCoverage, HasWeakSelectionCoverage]

private theorem cond_real_apply_of_measurableSet_left {μ : Measure Ω} {s t : Set Ω}
    (hms : MeasurableSet s) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  simp [measureReal_def, cond_apply hms, ENNReal.toReal_inv, div_eq_inv_mul]

/-- If `Ŝ` is measurable, then `selectionEvent Ŝ j` is measurable. -/
theorem measurableSet_selectionEvent {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat)
    (j : Fin m) : MeasurableSet (selectionEvent Shat j) := by
  change MeasurableSet (Shat ⁻¹' {S : Finset (Fin m) | j ∈ S})
  exact hS (Set.toFinite _).measurableSet

/-- If `Ŝ` is measurable, then `selectionTaxonomyEvent Ŝ j 𝔖` is measurable for any taxonomy `𝔖`. -/
theorem measurableSet_selectionTaxonomyEvent {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat)
    (j : Fin m) (𝔖 : Set (Finset (Fin m))) :
    MeasurableSet (selectionTaxonomyEvent Shat j 𝔖) := by
  change MeasurableSet (Shat ⁻¹' {S : Finset (Fin m) | j ∈ S ∧ S ∈ 𝔖})
  exact hS (Set.toFinite _).measurableSet

/-- Multiplicative form of strong selection-conditional coverage on a finite measure space. -/
theorem measureReal_inter_ge_of_hasStrongSelectionCoverage {μ : Measure Ω} [IsFiniteMeasure μ]
    {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat) {Y : Fin m → Ω → 𝒴}
    {Chat : Fin m → Ω → Set 𝒴} {α : ℝ} {j : Fin m} {𝔖 : Set (Finset (Fin m))}
    (hCov : HasStrongSelectionCoverage μ Shat Y Chat α j 𝔖) :
    (1 - α) * μ.real (selectionTaxonomyEvent Shat j 𝔖) ≤
      μ.real (selectionTaxonomyEvent Shat j 𝔖 ∩ coverageEvent Y Chat j) := by
  by_cases h0 : μ (selectionTaxonomyEvent Shat j 𝔖) = 0
  · have h0' : μ.real (selectionTaxonomyEvent Shat j 𝔖) = 0 := by simp [measureReal_def, h0]
    have hInter0 : μ.real (selectionTaxonomyEvent Shat j 𝔖 ∩ coverageEvent Y Chat j) = 0 := by
      have hle : μ (selectionTaxonomyEvent Shat j 𝔖 ∩ coverageEvent Y Chat j) ≤
          μ (selectionTaxonomyEvent Shat j 𝔖) := measure_mono Set.inter_subset_left
      rw [h0, nonpos_iff_eq_zero] at hle
      simp [measureReal_def, hle]
    rw [h0', hInter0, mul_zero]
  · have hpos : 0 < μ.real (selectionTaxonomyEvent Shat j 𝔖) :=
      ENNReal.toReal_pos h0 (measure_ne_top μ _)
    have hcond := hCov h0
    rw [cond_real_apply_of_measurableSet_left
      (measurableSet_selectionTaxonomyEvent hS j 𝔖)] at hcond
    exact (le_div_iff₀ hpos).mp hcond

/-- Equivalence between strong selection-conditional coverage and the joint probability bound
`(1 - α) * ℙ(j ∈ Ŝ, Ŝ ∈ 𝔖) ≤ ℙ(j ∈ Ŝ, Ŝ ∈ 𝔖, Y_{n+j} ∈ Ĉ_{α,n+j})`. -/
theorem hasStrongSelectionCoverage_iff_mul_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat) {Y : Fin m → Ω → 𝒴}
    {Chat : Fin m → Ω → Set 𝒴} (α : ℝ) (j : Fin m) (𝔖 : Set (Finset (Fin m))) :
    HasStrongSelectionCoverage μ Shat Y Chat α j 𝔖 ↔
      (1 - α) * μ.real (selectionTaxonomyEvent Shat j 𝔖) ≤
        μ.real (selectionTaxonomyEvent Shat j 𝔖 ∩ coverageEvent Y Chat j) := by
  constructor
  · exact measureReal_inter_ge_of_hasStrongSelectionCoverage hS
  · intro h h0
    have hpos : 0 < μ.real (selectionTaxonomyEvent Shat j 𝔖) :=
      ENNReal.toReal_pos h0 (measure_ne_top μ _)
    rw [cond_real_apply_of_measurableSet_left (measurableSet_selectionTaxonomyEvent hS j 𝔖)]
    exact (le_div_iff₀ hpos).mpr h

/-- Miscoverage probability bound from strong selection-conditional coverage:
`ℙ(j ∈ Ŝ, Ŝ ∈ 𝔖, Y_{n+j} ∉ Ĉ_{α,n+j}) ≤ α * ℙ(j ∈ Ŝ, Ŝ ∈ 𝔖)`. -/
theorem measureReal_miscoverage_inter_le_of_hasStrongSelectionCoverage {μ : Measure Ω}
    [IsFiniteMeasure μ] {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat)
    {Y : Fin m → Ω → 𝒴} {Chat : Fin m → Ω → Set 𝒴} {α : ℝ} {j : Fin m}
    {𝔖 : Set (Finset (Fin m))} (hMeasCov : MeasurableSet (coverageEvent Y Chat j))
    (hCov : HasStrongSelectionCoverage μ Shat Y Chat α j 𝔖) :
    μ.real (selectionTaxonomyEvent Shat j 𝔖 ∩ miscoverageEvent Y Chat j) ≤
      α * μ.real (selectionTaxonomyEvent Shat j 𝔖) := by
  by_cases h0 : μ (selectionTaxonomyEvent Shat j 𝔖) = 0
  · have hInter0 : μ (selectionTaxonomyEvent Shat j 𝔖 ∩ miscoverageEvent Y Chat j) = 0 :=
      measure_mono_null Set.inter_subset_left h0
    simp [measureReal_def, h0, hInter0]
  · have hpos : 0 < μ.real (selectionTaxonomyEvent Shat j 𝔖) :=
      ENNReal.toReal_pos h0 (measure_ne_top μ _)
    have hcond := hCov h0
    rw [cond_real_apply_of_measurableSet_left
      (measurableSet_selectionTaxonomyEvent hS j 𝔖)] at hcond
    have hmul : (1 - α) * μ.real (selectionTaxonomyEvent Shat j 𝔖) ≤
        μ.real (selectionTaxonomyEvent Shat j 𝔖 ∩ coverageEvent Y Chat j) :=
      (le_div_iff₀ hpos).mp hcond
    have hpart :
        μ.real (selectionTaxonomyEvent Shat j 𝔖 ∩ coverageEvent Y Chat j) +
          μ.real (selectionTaxonomyEvent Shat j 𝔖 ∩ miscoverageEvent Y Chat j) =
        μ.real (selectionTaxonomyEvent Shat j 𝔖) := by
      have hm := measure_inter_add_sdiff (μ := μ) (selectionTaxonomyEvent Shat j 𝔖) hMeasCov
      have hdiff :
          selectionTaxonomyEvent Shat j 𝔖 \ coverageEvent Y Chat j =
            selectionTaxonomyEvent Shat j 𝔖 ∩ miscoverageEvent Y Chat j := rfl
      rw [hdiff] at hm
      have htoReal := ENNReal.toReal_add
        (measure_ne_top μ (selectionTaxonomyEvent Shat j 𝔖 ∩ coverageEvent Y Chat j))
        (measure_ne_top μ (selectionTaxonomyEvent Shat j 𝔖 ∩ miscoverageEvent Y Chat j))
      simp only [measureReal_def]
      rw [← htoReal, hm]
    linarith

end CoverageDefinitions

/-! ### Proposition 1: Strong selection-conditional coverage implies weak coverage -/

section StrongImpliesWeak

variable {Ω 𝒴 ℒ : Type*} {m : ℕ}

/-- Piecewise spliced prediction set (`setup.tex:102-103, 143`): given a taxonomy family
`𝔖 : ℒ → Set (Finset (Fin m))` and cell-wise prediction sets `ChatFam : ℒ → Fin m → Ω → Set 𝒴`,
evaluates to `ChatFam ℓ j ω` at a cell `ℓ` containing `Ŝ(ω)` when `Ŝ(ω) ∈ ⋃ ℓ, 𝔖 ℓ`. -/
noncomputable def splicedPredictionSet (Shat : Ω → Finset (Fin m))
    (𝔖 : ℒ → Set (Finset (Fin m))) (ChatFam : ℒ → Fin m → Ω → Set 𝒴)
    (j : Fin m) (ω : Ω) : Set 𝒴 :=
  @dite (Set 𝒴) (∃ ℓ : ℒ, Shat ω ∈ 𝔖 ℓ) (Classical.propDecidable _)
    (fun h ↦ ChatFam h.choose j ω) (fun _ ↦ ∅)

theorem splicedPredictionSet_eq_of_mem {Shat : Ω → Finset (Fin m)}
    {𝔖 : ℒ → Set (Finset (Fin m))}
    (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (ChatFam : ℒ → Fin m → Ω → Set 𝒴) {ℓ : ℒ} {j : Fin m} {ω : Ω}
    (hmem : Shat ω ∈ 𝔖 ℓ) :
    splicedPredictionSet Shat 𝔖 ChatFam j ω = ChatFam ℓ j ω := by
  classical
  have hex : ∃ ℓ' : ℒ, Shat ω ∈ 𝔖 ℓ' := ⟨ℓ, hmem⟩
  rw [splicedPredictionSet, dite_eq_left_of_eq_true (eq_true hex)]
  have heq : hex.choose = ℓ := by
    by_contra hne
    exact Set.disjoint_left.mp (hDisj hne) hex.choose_spec hmem
  exact congrArg (fun ℓ' ↦ ChatFam ℓ' j ω) heq

variable [MeasurableSpace Ω]

theorem measurableSet_coverageEvent_splicedPredictionSet [Finite ℒ]
    {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat) {Y : Fin m → Ω → 𝒴}
    {𝔖 : ℒ → Set (Finset (Fin m))}
    (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (hUnion : (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ)
    {ChatFam : ℒ → Fin m → Ω → Set 𝒴} {j : Fin m}
    (hMeasCovFam : ∀ ℓ : ℒ, MeasurableSet (coverageEvent Y (ChatFam ℓ) j)) :
    MeasurableSet (coverageEvent Y (splicedPredictionSet Shat 𝔖 ChatFam) j) := by
  classical
  cases nonempty_fintype ℒ
  have heq : coverageEvent Y (splicedPredictionSet Shat 𝔖 ChatFam) j =
      ⋃ ℓ ∈ (Finset.univ : Finset ℒ),
        ({ω | Shat ω ∈ 𝔖 ℓ} ∩ coverageEvent Y (ChatFam ℓ) j) := by
    ext ω
    simp only [mem_coverageEvent_iff, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      have hmem : Shat ω ∈ (⋃ ℓ : ℒ, 𝔖 ℓ) := by rw [hUnion]; trivial
      obtain ⟨ℓ, hℓ⟩ := Set.mem_iUnion.mp hmem
      refine ⟨ℓ, hℓ, ?_⟩
      rwa [← splicedPredictionSet_eq_of_mem hDisj ChatFam hℓ]
    · rintro ⟨ℓ, hℓ, hcov⟩
      rwa [splicedPredictionSet_eq_of_mem hDisj ChatFam hℓ]
  rw [heq]
  refine Finset.measurableSet_biUnion Finset.univ fun ℓ _ ↦ ?_
  have hMeasTax : MeasurableSet {ω | Shat ω ∈ 𝔖 ℓ} := by
    change MeasurableSet (Shat ⁻¹' 𝔖 ℓ)
    exact hS (Set.toFinite _).measurableSet
  exact hMeasTax.inter (hMeasCovFam ℓ)

/-- **Proposition 1** (`\label{prop:strong_weak}`, `setup.tex:96-105`, proof in
`appendix.tex:644-664`): if a family of prediction sets `{Ĉ^{(ℓ)}}` satisfies strong
selection-conditional coverage across a mutually disjoint family of selection taxonomies
`{𝔖_ℓ}_{ℓ ∈ ℒ}` covering `2^{[m]}`, and `Ĉ_{α,n+j} = Ĉ^{(ℓ)}_{α,n+j}` whenever `j ∈ Ŝ` and
`Ŝ ∈ 𝔖_ℓ`, then `Ĉ` satisfies weak selection-conditional coverage. -/
theorem strong_implies_weak_selection_coverage [Finite ℒ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat) {Y : Fin m → Ω → 𝒴}
    (ChatFam : ℒ → Fin m → Ω → Set 𝒴) {Chat : Fin m → Ω → Set 𝒴} {α : ℝ} {j : Fin m}
    (𝔖 : ℒ → Set (Finset (Fin m))) (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (hUnion : (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ)
    (hSplice : ∀ (ℓ : ℒ) (ω : Ω), Shat ω ∈ 𝔖 ℓ → j ∈ Shat ω → Chat j ω = ChatFam ℓ j ω)
    (hStrong : ∀ ℓ : ℒ, HasStrongSelectionCoverage μ Shat Y (ChatFam ℓ) α j (𝔖 ℓ)) :
    HasWeakSelectionCoverage μ Shat Y Chat α j := by
  cases nonempty_fintype ℒ
  intro hSel0
  have hpos : 0 < μ.real (selectionEvent Shat j) :=
    ENNReal.toReal_pos hSel0 (measure_ne_top μ _)
  rw [cond_real_apply_of_measurableSet_left (measurableSet_selectionEvent hS j), le_div_iff₀ hpos]
  have hDisjEv : Pairwise (fun ℓ₁ ℓ₂ : ℒ ↦
      Disjoint (selectionTaxonomyEvent Shat j (𝔖 ℓ₁))
        (selectionTaxonomyEvent Shat j (𝔖 ℓ₂))) := by
    intro ℓ₁ ℓ₂ hne
    rw [Set.disjoint_iff]
    intro ω ⟨h₁, h₂⟩
    exact Set.disjoint_left.mp (hDisj hne) h₁.2 h₂.2
  have hUnionEv : (⋃ ℓ : ℒ, selectionTaxonomyEvent Shat j (𝔖 ℓ)) = selectionEvent Shat j := by
    ext ω
    simp only [Set.mem_iUnion, mem_selectionTaxonomyEvent_iff, mem_selectionEvent_iff]
    constructor
    · rintro ⟨_, hj, _⟩
      exact hj
    · intro hj
      have hmem : Shat ω ∈ (⋃ ℓ : ℒ, 𝔖 ℓ) := by rw [hUnion]; trivial
      obtain ⟨ℓ, hℓ⟩ := Set.mem_iUnion.mp hmem
      exact ⟨ℓ, hj, hℓ⟩
  have hSumEv :
      ∑ ℓ : ℒ, μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ)) =
        μ.real (selectionEvent Shat j) := by
    have hU : (⋃ ℓ ∈ (Finset.univ : Finset ℒ), selectionTaxonomyEvent Shat j (𝔖 ℓ)) =
        selectionEvent Shat j := by
      simpa using hUnionEv
    rw [← hU]
    exact (measureReal_biUnion_finset
      (fun ℓ₁ _ ℓ₂ _ hne ↦ hDisjEv hne)
      (fun ℓ _ ↦ measurableSet_selectionTaxonomyEvent hS j (𝔖 ℓ))).symm
  have hPieceEq : ∀ ℓ : ℒ,
      selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩ coverageEvent Y (ChatFam ℓ) j =
        selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩ coverageEvent Y Chat j := by
    intro ℓ
    ext ω
    simp only [Set.mem_inter_iff, mem_selectionTaxonomyEvent_iff, mem_coverageEvent_iff]
    exact and_congr_right fun ⟨hj, hℓ⟩ ↦ by rw [hSplice ℓ ω hℓ hj]
  have hSumCov :
      ∑ ℓ : ℒ, μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩ coverageEvent Y (ChatFam ℓ) j) =
        μ.real (selectionEvent Shat j ∩ coverageEvent Y Chat j) := by
    let ν : Measure Ω := μ.restrict (selectionEvent Shat j ∩ coverageEvent Y Chat j)
    have hpiece : ∀ ℓ : ℒ,
        μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩ coverageEvent Y (ChatFam ℓ) j) =
          ν.real (selectionTaxonomyEvent Shat j (𝔖 ℓ)) := by
      intro ℓ
      rw [hPieceEq ℓ, measureReal_restrict_apply (measurableSet_selectionTaxonomyEvent hS j (𝔖 ℓ))]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, mem_selectionTaxonomyEvent_iff, mem_selectionEvent_iff,
        mem_coverageEvent_iff]
      tauto
    simp_rw [hpiece]
    have hν : ∑ ℓ : ℒ, ν.real (selectionTaxonomyEvent Shat j (𝔖 ℓ)) =
        ν.real (⋃ ℓ ∈ (Finset.univ : Finset ℒ), selectionTaxonomyEvent Shat j (𝔖 ℓ)) :=
      (measureReal_biUnion_finset
        (fun ℓ₁ _ ℓ₂ _ hne ↦ hDisjEv hne)
        (fun ℓ _ ↦ measurableSet_selectionTaxonomyEvent hS j (𝔖 ℓ))).symm
    rw [hν]
    have hU : (⋃ ℓ ∈ (Finset.univ : Finset ℒ), selectionTaxonomyEvent Shat j (𝔖 ℓ)) =
        selectionEvent Shat j := by
      simpa using hUnionEv
    rw [hU, measureReal_restrict_apply (measurableSet_selectionEvent hS j)]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff]
    tauto
  calc (1 - α) * μ.real (selectionEvent Shat j)
      = ∑ ℓ : ℒ, (1 - α) * μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ)) := by
        rw [← hSumEv, Finset.mul_sum]
    _ ≤ ∑ ℓ : ℒ, μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩
          coverageEvent Y (ChatFam ℓ) j) := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        exact measureReal_inter_ge_of_hasStrongSelectionCoverage hS (hStrong ℓ)
    _ = μ.real (selectionEvent Shat j ∩ coverageEvent Y Chat j) := hSumCov

/-- Canonical spliced-set form of Proposition 1. -/
theorem strong_implies_weak_selection_coverage_spliced [Finite ℒ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat)
    {Y : Fin m → Ω → 𝒴} (ChatFam : ℒ → Fin m → Ω → Set 𝒴) {α : ℝ} {j : Fin m}
    (𝔖 : ℒ → Set (Finset (Fin m))) (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (hUnion : (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ)
    (hStrong : ∀ ℓ : ℒ, HasStrongSelectionCoverage μ Shat Y (ChatFam ℓ) α j (𝔖 ℓ)) :
    HasWeakSelectionCoverage μ Shat Y (splicedPredictionSet Shat 𝔖 ChatFam) α j :=
  strong_implies_weak_selection_coverage hS ChatFam 𝔖 hDisj hUnion
    (fun _ _ hℓ _ ↦ splicedPredictionSet_eq_of_mem hDisj ChatFam hℓ) hStrong

/-- Constant prediction-set specialization of Proposition 1. -/
theorem strong_implies_weak_selection_coverage_const [Finite ℒ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat)
    {Y : Fin m → Ω → 𝒴} {Chat : Fin m → Ω → Set 𝒴} {α : ℝ} {j : Fin m}
    (𝔖 : ℒ → Set (Finset (Fin m))) (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (hUnion : (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ)
    (hStrong : ∀ ℓ : ℒ, HasStrongSelectionCoverage μ Shat Y Chat α j (𝔖 ℓ)) :
    HasWeakSelectionCoverage μ Shat Y Chat α j :=
  strong_implies_weak_selection_coverage hS (fun _ ↦ Chat) 𝔖 hDisj hUnion
    (fun _ _ _ _ ↦ rfl) hStrong

/-- Direct conditional probability form of Proposition 1. -/
theorem cond_coverage_ge_of_strong_selection_coverage [Finite ℒ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat)
    {Y : Fin m → Ω → 𝒴} (ChatFam : ℒ → Fin m → Ω → Set 𝒴) {Chat : Fin m → Ω → Set 𝒴}
    {α : ℝ} {j : Fin m} (𝔖 : ℒ → Set (Finset (Fin m)))
    (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (hUnion : (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ)
    (hSplice : ∀ (ℓ : ℒ) (ω : Ω), Shat ω ∈ 𝔖 ℓ → j ∈ Shat ω → Chat j ω = ChatFam ℓ j ω)
    (hStrong : ∀ ℓ : ℒ, HasStrongSelectionCoverage μ Shat Y (ChatFam ℓ) α j (𝔖 ℓ))
    (hSel0 : μ (selectionEvent Shat j) ≠ 0) :
    1 - α ≤ (μ[|selectionEvent Shat j]).real (coverageEvent Y Chat j) :=
  strong_implies_weak_selection_coverage hS ChatFam 𝔖 hDisj hUnion hSplice hStrong hSel0

end StrongImpliesWeak

/-! ### False coverage proportion, false coverage rate, and Proposition 2 -/

section FalseCoverageRate

variable {Ω 𝒴 ℒ : Type*} {m : ℕ}

/-- The **false coverage proportion** (`FCP`) of prediction sets `Ĉ` on selected units `Ŝ`:
`(∑_{j ∈ [m]} 1{j ∈ Ŝ, Y_{n+j} ∉ Ĉ_{α,n+j}}) / (|Ŝ| ∨ 1)` (`\label{eq:def_fcr}`,
`setup.tex:116-119`). -/
@[expose] noncomputable def fcp (Shat : Ω → Finset (Fin m)) (Y : Fin m → Ω → 𝒴)
    (Chat : Fin m → Ω → Set 𝒴) (ω : Ω) : ℝ :=
  (∑ j : Fin m, (selectionEvent Shat j ∩ miscoverageEvent Y Chat j).indicator (fun _ ↦ (1 : ℝ)) ω) /
    max (#(Shat ω) : ℝ) 1

theorem fcp_def (Shat : Ω → Finset (Fin m)) (Y : Fin m → Ω → 𝒴)
    (Chat : Fin m → Ω → Set 𝒴) (ω : Ω) :
    fcp Shat Y Chat ω =
      (∑ j : Fin m,
        (selectionEvent Shat j ∩ miscoverageEvent Y Chat j).indicator (fun _ ↦ (1 : ℝ)) ω) /
        max (#(Shat ω) : ℝ) 1 := by
  rfl

/-- The false coverage proportion is nonnegative. -/
theorem fcp_nonneg (Shat : Ω → Finset (Fin m)) (Y : Fin m → Ω → 𝒴)
    (Chat : Fin m → Ω → Set 𝒴) (ω : Ω) : 0 ≤ fcp Shat Y Chat ω := by
  rw [fcp_def]
  refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) (by positivity)
  exact Set.indicator_nonneg (fun _ _ ↦ by norm_num) ω

/-- The false coverage proportion is bounded above by `1`. -/
theorem fcp_le_one (Shat : Ω → Finset (Fin m)) (Y : Fin m → Ω → 𝒴)
    (Chat : Fin m → Ω → Set 𝒴) (ω : Ω) : fcp Shat Y Chat ω ≤ 1 := by
  rw [fcp_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  have hsum :
      (∑ j : Fin m,
        (selectionEvent Shat j ∩ miscoverageEvent Y Chat j).indicator (fun _ ↦ (1 : ℝ)) ω) ≤
      (∑ j : Fin m, if j ∈ Shat ω then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j ∈ Shat ω
    · simp only [hj, ↓reduceIte]
      by_cases hmem : ω ∈ selectionEvent Shat j ∩ miscoverageEvent Y Chat j
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        norm_num
    · have hnot : ω ∉ selectionEvent Shat j ∩ miscoverageEvent Y Chat j := fun h ↦ hj h.1
      rw [Set.indicator_of_notMem hnot]
      simp [hj]
  have hcard : (∑ j : Fin m, if j ∈ Shat ω then (1 : ℝ) else 0) = (#(Shat ω) : ℝ) := by
    simp
  exact (hsum.trans_eq hcard).trans (le_max_left _ _)

/-- When `Ŝ(ω) = ∅`, the false coverage proportion is `0`. -/
@[simp]
theorem fcp_of_eq_empty {Shat : Ω → Finset (Fin m)} {Y : Fin m → Ω → 𝒴}
    {Chat : Fin m → Ω → Set 𝒴} {ω : Ω} (h : Shat ω = ∅) :
    fcp Shat Y Chat ω = 0 := by
  rw [fcp_def, div_eq_zero_iff]
  left
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : ω ∉ selectionEvent Shat j ∩ miscoverageEvent Y Chat j := by
    simp [selectionEvent_def, h]
  exact Set.indicator_of_notMem hnot _

variable [MeasurableSpace Ω]

/-- The **false coverage rate** (`FCR`, `setup.tex:116-119`): the expected
proportion of selected units missed by their prediction sets. -/
@[expose] noncomputable def fcr (μ : Measure Ω) (Shat : Ω → Finset (Fin m))
    (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) : ℝ :=
  ∫ ω, fcp Shat Y Chat ω ∂μ

theorem fcr_def (μ : Measure Ω) (Shat : Ω → Finset (Fin m))
    (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) :
    fcr μ Shat Y Chat = ∫ ω, fcp Shat Y Chat ω ∂μ := by
  rfl

/-- The false coverage rate is nonnegative. -/
theorem fcr_nonneg (μ : Measure Ω) (Shat : Ω → Finset (Fin m))
    (Y : Fin m → Ω → 𝒴) (Chat : Fin m → Ω → Set 𝒴) :
    0 ≤ fcr μ Shat Y Chat :=
  integral_nonneg (fcp_nonneg Shat Y Chat)

/-- For a single test unit (`m = 1`), the false coverage rate equals the joint probability
`ℙ(1 ∈ Ŝ, Y_{n+1} ∉ Ĉ_{α,n+1})` (`setup.tex:122-124`). -/
theorem fcr_fin_one_eq_measureReal {μ : Measure Ω}
    {Shat : Ω → Finset (Fin 1)} (hS : Measurable Shat) {Y : Fin 1 → Ω → 𝒴}
    {Chat : Fin 1 → Ω → Set 𝒴} (hMeasCov : MeasurableSet (coverageEvent Y Chat 0)) :
    fcr μ Shat Y Chat =
      μ.real (selectionEvent Shat 0 ∩ miscoverageEvent Y Chat 0) := by
  have hEv : MeasurableSet (selectionEvent Shat 0 ∩ miscoverageEvent Y Chat 0) :=
    (measurableSet_selectionEvent hS 0).inter hMeasCov.compl
  have hfcp : ∀ ω : Ω,
      fcp Shat Y Chat ω =
        (selectionEvent Shat 0 ∩ miscoverageEvent Y Chat 0).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    rw [fcp_def, Fintype.sum_unique]
    have hcard : #(Shat ω) ≤ 1 := by
      have := Finset.card_le_univ (Shat ω)
      simpa using this
    have hmax : max (#(Shat ω) : ℝ) 1 = 1 :=
      max_eq_right (by exact_mod_cast hcard)
    rw [hmax, div_one]
    rfl
  rw [fcr_def]
  simp_rw [hfcp]
  rw [integral_indicator_const 1 hEv, smul_eq_mul, mul_one]

private theorem integrable_finset_sum_real {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero Ω ℝ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Proposition 2** (`\label{prop:notions}`, `setup.tex:135-146`, proof in
`appendix.tex:668-710`): if a family of prediction sets `{Ĉ^{(ℓ)}}` satisfies strong
selection-conditional coverage at level `α` for every test unit `j ∈ [m]` across a mutually
disjoint family of taxonomies `{𝔖_ℓ}_{ℓ ∈ ℒ}` covering `2^{[m]}` such that each `𝔖_ℓ` consists
of subsets of fixed cardinality `r(ℓ)`, and `Ĉ_{α,n+j} = Ĉ^{(ℓ)}_{α,n+j}` whenever `j ∈ Ŝ` and
`Ŝ ∈ 𝔖_ℓ`, then `FCR ≤ α * ℙ(Ŝ ≠ ∅)`. -/
theorem fcr_le_mul_prob_nonempty_of_strong_coverage [Finite ℒ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat)
    {Y : Fin m → Ω → 𝒴} (ChatFam : ℒ → Fin m → Ω → Set 𝒴) {Chat : Fin m → Ω → Set 𝒴}
    (hMeasCovFam : ∀ (j : Fin m) (ℓ : ℒ), MeasurableSet (coverageEvent Y (ChatFam ℓ) j))
    {α : ℝ} (𝔖 : ℒ → Set (Finset (Fin m)))
    (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (hUnion : (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ)
    (r : ℒ → ℕ) (hr : ∀ (ℓ : ℒ) (S : Finset (Fin m)), S ∈ 𝔖 ℓ → #S = r ℓ)
    (hSplice : ∀ (ℓ : ℒ) (j : Fin m) (ω : Ω),
      Shat ω ∈ 𝔖 ℓ → j ∈ Shat ω → Chat j ω = ChatFam ℓ j ω)
    (hStrong : ∀ (j : Fin m) (ℓ : ℒ),
      HasStrongSelectionCoverage μ Shat Y (ChatFam ℓ) α j (𝔖 ℓ)) :
    fcr μ Shat Y Chat ≤ α * μ.real {ω | (Shat ω).Nonempty} := by
  classical
  cases nonempty_fintype ℒ
  have hTaxPart : ∀ S : Finset (Fin m), ∃! ℓ : ℒ, S ∈ 𝔖 ℓ := by
    intro S
    have hmem : S ∈ (⋃ ℓ : ℒ, 𝔖 ℓ) := by rw [hUnion]; trivial
    obtain ⟨ℓ, hℓ⟩ := Set.mem_iUnion.mp hmem
    refine ⟨ℓ, hℓ, fun ℓ' hℓ' ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hDisj (Ne.symm hne)) hℓ hℓ'
  have hPointwise : ∀ ω : Ω,
      fcp Shat Y Chat ω =
        ∑ ℓ : ℒ, ∑ j : Fin m,
          (1 / (max (r ℓ : ℝ) 1)) *
            (selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩
              miscoverageEvent Y (ChatFam ℓ) j).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    obtain ⟨ℓ₀, hℓ₀, huniq⟩ := hTaxPart (Shat ω)
    have hcard : #(Shat ω) = r ℓ₀ := hr ℓ₀ (Shat ω) hℓ₀
    rw [Finset.sum_eq_single ℓ₀]
    · rw [fcp_def, hcard, div_eq_inv_mul, one_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      by_cases hj : j ∈ Shat ω ∧ Y j ω ∉ Chat j ω
      · have hnotFam : Y j ω ∉ ChatFam ℓ₀ j ω := by
          change Y j ω ∈ ChatFam ℓ₀ j ω → False
          rw [← hSplice ℓ₀ j ω hℓ₀ hj.1]
          exact hj.2
        have hm1 : ω ∈ selectionEvent Shat j ∩ miscoverageEvent Y Chat j := hj
        have hm2 :
            ω ∈ selectionTaxonomyEvent Shat j (𝔖 ℓ₀) ∩
              miscoverageEvent Y (ChatFam ℓ₀) j := ⟨⟨hj.1, hℓ₀⟩, hnotFam⟩
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hn1 : ω ∉ selectionEvent Shat j ∩ miscoverageEvent Y Chat j := hj
        have hn2 :
            ω ∉ selectionTaxonomyEvent Shat j (𝔖 ℓ₀) ∩
              miscoverageEvent Y (ChatFam ℓ₀) j := fun h ↦ by
          have hmem : Y j ω ∉ Chat j ω := by
            change Y j ω ∈ Chat j ω → False
            rw [hSplice ℓ₀ j ω hℓ₀ h.1.1]
            exact h.2
          exact hj ⟨h.1.1, hmem⟩
        rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
    · intro ℓ _ hne
      have hnotℓ : Shat ω ∉ 𝔖 ℓ := fun h ↦ hne (huniq ℓ h)
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot :
          ω ∉ selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩ miscoverageEvent Y (ChatFam ℓ) j :=
        fun hmem ↦ hnotℓ hmem.1.2
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro habs
      exact False.elim (habs (Finset.mem_univ ℓ₀))
  have hMeasTerm : ∀ (ℓ : ℒ) (j : Fin m),
      MeasurableSet (selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩
        miscoverageEvent Y (ChatFam ℓ) j) :=
    fun ℓ j ↦ (measurableSet_selectionTaxonomyEvent hS j (𝔖 ℓ)).inter (hMeasCovFam j ℓ).compl
  have hIntInd : ∀ (ℓ : ℒ) (j : Fin m),
      Integrable
        ((selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩ miscoverageEvent Y (ChatFam ℓ) j).indicator
          (fun _ ↦ (1 : ℝ))) μ :=
    fun ℓ j ↦ (integrable_const (1 : ℝ)).indicator (hMeasTerm ℓ j)
  have hIntTerm : ∀ (ℓ : ℒ) (j : Fin m),
      Integrable (fun ω : Ω ↦
        (1 / (max (r ℓ : ℝ) 1)) *
          (selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩ miscoverageEvent Y (ChatFam ℓ) j).indicator
            (fun _ ↦ (1 : ℝ)) ω) μ :=
    fun ℓ j ↦ (hIntInd ℓ j).const_mul _
  rw [fcr_def]
  simp_rw [hPointwise]
  rw [integral_finset_sum_real Finset.univ _
    (fun ℓ _ ↦ integrable_finset_sum_real Finset.univ _ fun j _ ↦ hIntTerm ℓ j)]
  have hSumInt :
      (∑ ℓ : ℒ, ∫ ω, ∑ j : Fin m,
        (1 / (max (r ℓ : ℝ) 1)) *
          (selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩ miscoverageEvent Y (ChatFam ℓ) j).indicator
            (fun _ ↦ (1 : ℝ)) ω ∂μ) =
      ∑ ℓ : ℒ, ∑ j : Fin m,
        (1 / (max (r ℓ : ℝ) 1)) *
          μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩
            miscoverageEvent Y (ChatFam ℓ) j) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [integral_finset_sum_real Finset.univ _ fun j _ ↦ hIntTerm ℓ j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_indicator_const 1 (hMeasTerm ℓ j), smul_eq_mul, mul_one]
  rw [hSumInt]
  have hStep2 :
      (∑ ℓ : ℒ, ∑ j : Fin m,
        (1 / (max (r ℓ : ℝ) 1)) *
          μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩
            miscoverageEvent Y (ChatFam ℓ) j)) ≤
      ∑ ℓ : ℒ, ∑ j : Fin m,
        (α / (max (r ℓ : ℝ) 1)) * μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ)) := by
    refine Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hmis := measureReal_miscoverage_inter_le_of_hasStrongSelectionCoverage hS
      (hMeasCovFam j ℓ) (hStrong j ℓ)
    have hpos : 0 ≤ (1 / max (r ℓ : ℝ) 1) := by positivity
    calc (1 / max (r ℓ : ℝ) 1) *
          μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ) ∩ miscoverageEvent Y (ChatFam ℓ) j)
        ≤ (1 / max (r ℓ : ℝ) 1) * (α * μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ))) :=
          mul_le_mul_of_nonneg_left hmis hpos
      _ = (α / max (r ℓ : ℝ) 1) * μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ)) := by ring
  refine hStep2.trans_eq ?_
  have hCellSum : ∀ ℓ : ℒ,
      (∑ j : Fin m, (α / max (r ℓ : ℝ) 1) * μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ))) =
        α * μ.real {ω | (Shat ω).Nonempty ∧ Shat ω ∈ 𝔖 ℓ} := by
    intro ℓ
    rw [← Finset.mul_sum]
    have hMeasTax : MeasurableSet {ω | Shat ω ∈ 𝔖 ℓ} := by
      change MeasurableSet (Shat ⁻¹' 𝔖 ℓ)
      exact hS (Set.toFinite _).measurableSet
    have hSumJ :
        (∑ j : Fin m, μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ))) =
          (r ℓ : ℝ) * μ.real {ω | Shat ω ∈ 𝔖 ℓ} := by
      have hInd : ∀ j : Fin m,
          μ.real (selectionTaxonomyEvent Shat j (𝔖 ℓ)) =
            ∫ ω, (selectionTaxonomyEvent Shat j (𝔖 ℓ)).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
        intro j
        rw [integral_indicator_const 1 (measurableSet_selectionTaxonomyEvent hS j (𝔖 ℓ)),
          smul_eq_mul, mul_one]
      simp_rw [hInd]
      rw [← integral_finset_sum_real Finset.univ _ fun j _ ↦
        (integrable_const (1 : ℝ)).indicator (measurableSet_selectionTaxonomyEvent hS j (𝔖 ℓ))]
      have hPointJ : ∀ ω : Ω,
          (∑ j : Fin m,
            (selectionTaxonomyEvent Shat j (𝔖 ℓ)).indicator (fun _ ↦ (1 : ℝ)) ω) =
          (r ℓ : ℝ) * ({ω | Shat ω ∈ 𝔖 ℓ} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) ω := by
        intro ω
        by_cases hω : Shat ω ∈ 𝔖 ℓ
        · have hcard : #(Shat ω) = r ℓ := hr ℓ (Shat ω) hω
          have hterm : ∀ j : Fin m,
              (selectionTaxonomyEvent Shat j (𝔖 ℓ)).indicator (fun _ ↦ (1 : ℝ)) ω =
                if j ∈ Shat ω then 1 else 0 := by
            intro j
            by_cases hj : j ∈ Shat ω
            · have hm : ω ∈ selectionTaxonomyEvent Shat j (𝔖 ℓ) := ⟨hj, hω⟩
              rw [Set.indicator_of_mem hm]
              simp [hj]
            · have hm : ω ∉ selectionTaxonomyEvent Shat j (𝔖 ℓ) := fun h ↦ hj h.1
              rw [Set.indicator_of_notMem hm]
              simp [hj]
          simp_rw [hterm]
          have hmem : ω ∈ ({ω | Shat ω ∈ 𝔖 ℓ} : Set Ω) := hω
          rw [Set.indicator_of_mem hmem]
          simp [hcard]
        · have hterm : ∀ j : Fin m,
              (selectionTaxonomyEvent Shat j (𝔖 ℓ)).indicator (fun _ ↦ (1 : ℝ)) ω = 0 := by
            intro j
            have hm : ω ∉ selectionTaxonomyEvent Shat j (𝔖 ℓ) := fun h ↦ hω h.2
            exact Set.indicator_of_notMem hm _
          simp_rw [hterm]
          have hnot : ω ∉ ({ω | Shat ω ∈ 𝔖 ℓ} : Set Ω) := hω
          rw [Set.indicator_of_notMem hnot]
          simp
      simp_rw [hPointJ]
      rw [integral_const_mul, integral_indicator_const 1 hMeasTax, smul_eq_mul, mul_one]
    rw [hSumJ]
    rcases Nat.eq_zero_or_pos (r ℓ) with hr0 | hrpos
    · have hempty : {ω | (Shat ω).Nonempty ∧ Shat ω ∈ 𝔖 ℓ} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hne hmem
        have hc := hr ℓ (Shat ω) hmem
        rw [hr0] at hc
        exact Finset.card_ne_zero.mpr hne hc
      simp [hr0, hempty]
    · have hmax : max (r ℓ : ℝ) 1 = (r ℓ : ℝ) :=
        max_eq_left (by exact_mod_cast hrpos)
      have heqSet : {ω | (Shat ω).Nonempty ∧ Shat ω ∈ 𝔖 ℓ} = {ω | Shat ω ∈ 𝔖 ℓ} := by
        ext ω
        simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
        intro hmem
        exact Finset.card_pos.mp (by rw [hr ℓ (Shat ω) hmem]; exact hrpos)
      have hrne : (r ℓ : ℝ) ≠ 0 := by exact_mod_cast hrpos.ne'
      rw [hmax, heqSet]
      field_simp [hrne]
  simp_rw [hCellSum, ← Finset.mul_sum]
  congr 1
  have hDisjNonempty :
      Pairwise (fun ℓ₁ ℓ₂ : ℒ ↦
        Disjoint ({ω | (Shat ω).Nonempty ∧ Shat ω ∈ 𝔖 ℓ₁} : Set Ω)
          ({ω | (Shat ω).Nonempty ∧ Shat ω ∈ 𝔖 ℓ₂} : Set Ω)) := by
    intro ℓ₁ ℓ₂ hne
    rw [Set.disjoint_iff]
    intro ω ⟨h₁, h₂⟩
    exact Set.disjoint_left.mp (hDisj hne) h₁.2 h₂.2
  have hUnionNonempty :
      (⋃ ℓ ∈ (Finset.univ : Finset ℒ), ({ω | (Shat ω).Nonempty ∧ Shat ω ∈ 𝔖 ℓ} : Set Ω)) =
        {ω | (Shat ω).Nonempty} := by
    ext ω
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hne, _⟩
      exact hne
    · intro hne
      have hmem : Shat ω ∈ (⋃ ℓ : ℒ, 𝔖 ℓ) := by rw [hUnion]; trivial
      obtain ⟨ℓ, hℓ⟩ := Set.mem_iUnion.mp hmem
      exact ⟨ℓ, hne, hℓ⟩
  rw [← hUnionNonempty]
  exact (measureReal_biUnion_finset
    (fun ℓ₁ _ ℓ₂ _ hne ↦ hDisjNonempty hne)
    (fun ℓ _ ↦ by
      change MeasurableSet (Shat ⁻¹' {S : Finset (Fin m) | S.Nonempty ∧ S ∈ 𝔖 ℓ})
      exact hS (Set.toFinite _).measurableSet)).symm

/-- Canonical spliced-set form of Proposition 2. -/
theorem fcr_le_mul_prob_nonempty_of_strong_coverage_spliced [Finite ℒ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat)
    {Y : Fin m → Ω → 𝒴} (ChatFam : ℒ → Fin m → Ω → Set 𝒴)
    (hMeasCovFam : ∀ (j : Fin m) (ℓ : ℒ), MeasurableSet (coverageEvent Y (ChatFam ℓ) j))
    {α : ℝ} (𝔖 : ℒ → Set (Finset (Fin m)))
    (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (hUnion : (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ)
    (r : ℒ → ℕ) (hr : ∀ (ℓ : ℒ) (S : Finset (Fin m)), S ∈ 𝔖 ℓ → #S = r ℓ)
    (hStrong : ∀ (j : Fin m) (ℓ : ℒ),
      HasStrongSelectionCoverage μ Shat Y (ChatFam ℓ) α j (𝔖 ℓ)) :
    fcr μ Shat Y (splicedPredictionSet Shat 𝔖 ChatFam) ≤
      α * μ.real {ω | (Shat ω).Nonempty} :=
  fcr_le_mul_prob_nonempty_of_strong_coverage hS ChatFam hMeasCovFam 𝔖 hDisj hUnion r hr
    (fun _ _ _ hℓ _ ↦ splicedPredictionSet_eq_of_mem hDisj ChatFam hℓ) hStrong

/-- Constant prediction-set specialization of Proposition 2. -/
theorem fcr_le_mul_prob_nonempty_of_strong_coverage_const [Finite ℒ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat)
    {Y : Fin m → Ω → 𝒴} {Chat : Fin m → Ω → Set 𝒴}
    (hMeasCov : ∀ j : Fin m, MeasurableSet (coverageEvent Y Chat j))
    {α : ℝ} (𝔖 : ℒ → Set (Finset (Fin m)))
    (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (hUnion : (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ)
    (r : ℒ → ℕ) (hr : ∀ (ℓ : ℒ) (S : Finset (Fin m)), S ∈ 𝔖 ℓ → #S = r ℓ)
    (hStrong : ∀ (j : Fin m) (ℓ : ℒ), HasStrongSelectionCoverage μ Shat Y Chat α j (𝔖 ℓ)) :
    fcr μ Shat Y Chat ≤ α * μ.real {ω | (Shat ω).Nonempty} :=
  fcr_le_mul_prob_nonempty_of_strong_coverage hS (fun _ ↦ Chat) (fun j _ ↦ hMeasCov j)
    𝔖 hDisj hUnion r hr (fun _ _ _ _ _ ↦ rfl) hStrong

/-- Corollary of Proposition 2: on a probability space, strong
selection-conditional coverage across a fixed-cardinality taxonomy partition controls the false
coverage rate at level `α` (`FCR ≤ α`). -/
theorem fcr_le_of_strong_coverage [Finite ℒ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat) {Y : Fin m → Ω → 𝒴}
    (ChatFam : ℒ → Fin m → Ω → Set 𝒴) {Chat : Fin m → Ω → Set 𝒴}
    (hMeasCovFam : ∀ (j : Fin m) (ℓ : ℒ), MeasurableSet (coverageEvent Y (ChatFam ℓ) j))
    {α : ℝ} (hα₀ : 0 ≤ α) (𝔖 : ℒ → Set (Finset (Fin m)))
    (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (hUnion : (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ)
    (r : ℒ → ℕ) (hr : ∀ (ℓ : ℒ) (S : Finset (Fin m)), S ∈ 𝔖 ℓ → #S = r ℓ)
    (hSplice : ∀ (ℓ : ℒ) (j : Fin m) (ω : Ω),
      Shat ω ∈ 𝔖 ℓ → j ∈ Shat ω → Chat j ω = ChatFam ℓ j ω)
    (hStrong : ∀ (j : Fin m) (ℓ : ℒ),
      HasStrongSelectionCoverage μ Shat Y (ChatFam ℓ) α j (𝔖 ℓ)) :
    fcr μ Shat Y Chat ≤ α :=
  (fcr_le_mul_prob_nonempty_of_strong_coverage hS ChatFam hMeasCovFam 𝔖 hDisj hUnion r hr
    hSplice hStrong).trans (mul_le_of_le_one_right hα₀ measureReal_le_one)

/-- Canonical spliced-set corollary of Proposition 2 (`FCR ≤ α`). -/
theorem fcr_le_of_strong_coverage_spliced [Finite ℒ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat) {Y : Fin m → Ω → 𝒴}
    (ChatFam : ℒ → Fin m → Ω → Set 𝒴)
    (hMeasCovFam : ∀ (j : Fin m) (ℓ : ℒ), MeasurableSet (coverageEvent Y (ChatFam ℓ) j))
    {α : ℝ} (hα₀ : 0 ≤ α) (𝔖 : ℒ → Set (Finset (Fin m)))
    (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (hUnion : (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ)
    (r : ℒ → ℕ) (hr : ∀ (ℓ : ℒ) (S : Finset (Fin m)), S ∈ 𝔖 ℓ → #S = r ℓ)
    (hStrong : ∀ (j : Fin m) (ℓ : ℒ),
      HasStrongSelectionCoverage μ Shat Y (ChatFam ℓ) α j (𝔖 ℓ)) :
    fcr μ Shat Y (splicedPredictionSet Shat 𝔖 ChatFam) ≤ α :=
  (fcr_le_mul_prob_nonempty_of_strong_coverage_spliced hS ChatFam hMeasCovFam 𝔖 hDisj hUnion r hr
    hStrong).trans (mul_le_of_le_one_right hα₀ measureReal_le_one)

/-- Constant prediction-set specialization of Proposition 2 (`FCR ≤ α`). -/
theorem fcr_le_of_strong_coverage_const [Finite ℒ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Shat : Ω → Finset (Fin m)} (hS : Measurable Shat) {Y : Fin m → Ω → 𝒴}
    {Chat : Fin m → Ω → Set 𝒴} (hMeasCov : ∀ j : Fin m, MeasurableSet (coverageEvent Y Chat j))
    {α : ℝ} (hα₀ : 0 ≤ α) (𝔖 : ℒ → Set (Finset (Fin m)))
    (hDisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)))
    (hUnion : (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ)
    (r : ℒ → ℕ) (hr : ∀ (ℓ : ℒ) (S : Finset (Fin m)), S ∈ 𝔖 ℓ → #S = r ℓ)
    (hStrong : ∀ (j : Fin m) (ℓ : ℒ), HasStrongSelectionCoverage μ Shat Y Chat α j (𝔖 ℓ)) :
    fcr μ Shat Y Chat ≤ α :=
  (fcr_le_mul_prob_nonempty_of_strong_coverage_const hS hMeasCov 𝔖 hDisj hUnion r hr
    hStrong).trans (mul_le_of_le_one_right hα₀ measureReal_le_one)

private noncomputable def uniformFin5Measure : Measure (Fin 5) :=
  ENNReal.ofReal (1 / 5) •
    (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3 + Measure.dirac 4)

private lemma isProbabilityMeasure_uniformFin5Measure :
    IsProbabilityMeasure uniformFin5Measure := by
  constructor
  simp only [uniformFin5Measure, smul_apply, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 + 1 = ENNReal.ofReal 5 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

private lemma uniformFin5Measure_real_singleton (k : Fin 5) :
    uniformFin5Measure.real {k} = 1 / 5 := by
  rw [measureReal_def, uniformFin5Measure, smul_apply, smul_eq_mul]
  fin_cases k <;> simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]

/-- Non-degenerate joint witness for Propositions 1 and 2 (`setup.tex:96-105, 135-146`):
exhibits a probability space on `Fin 5` with `m = 2`, `α = 1 / 2`, a `3`-cell cardinality partition
`𝔖 ℓ = {S | #S = ℓ}` of `2^{[2]}` (distinct cell cardinalities `0, 1, 2`), strictly distinct cell
prediction sets `ChatFam 0 ≠ ChatFam 1 ≠ ChatFam 2`, positive measure on empty and nonempty cells,
strong selection-conditional coverage in every cell, weak coverage of the spliced prediction set,
and `0 < FCR ≤ α * ℙ(Ŝ ≠ ∅)`. -/
theorem exists_spliced_strong_coverage_witness :
    ∃ (Ω 𝒴 ℒ : Type) (_ : MeasurableSpace Ω) (_ : Finite ℒ) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (Shat : Ω → Finset (Fin 2)) (Y : Fin 2 → Ω → 𝒴)
      (ChatFam : ℒ → Fin 2 → Ω → Set 𝒴) (𝔖 : ℒ → Set (Finset (Fin 2))) (r : ℒ → ℕ)
      (α : ℝ),
      0 < α ∧ α < 1 ∧ Measurable Shat ∧
      (∀ (j : Fin 2) (ℓ : ℒ), MeasurableSet (coverageEvent Y (ChatFam ℓ) j)) ∧
      Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)) ∧
      (⋃ ℓ : ℒ, 𝔖 ℓ) = Set.univ ∧
      (∀ (ℓ : ℒ) (S : Finset (Fin 2)), S ∈ 𝔖 ℓ → #S = r ℓ) ∧
      (∃ ℓ₁ ℓ₂ : ℒ, r ℓ₁ ≠ r ℓ₂ ∧ ChatFam ℓ₁ ≠ ChatFam ℓ₂ ∧
        μ {ω | Shat ω ∈ 𝔖 ℓ₁} ≠ 0 ∧ μ {ω | Shat ω ∈ 𝔖 ℓ₂} ≠ 0) ∧
      (∃ ℓ₀ : ℒ, r ℓ₀ = 0 ∧ μ {ω | Shat ω ∈ 𝔖 ℓ₀} ≠ 0) ∧
      (∀ (j : Fin 2) (ℓ : ℒ), HasStrongSelectionCoverage μ Shat Y (ChatFam ℓ) α j (𝔖 ℓ)) ∧
      (∀ j : Fin 2, HasWeakSelectionCoverage μ Shat Y (splicedPredictionSet Shat 𝔖 ChatFam) α j) ∧
      0 < fcr μ Shat Y (splicedPredictionSet Shat 𝔖 ChatFam) ∧
      fcr μ Shat Y (splicedPredictionSet Shat 𝔖 ChatFam) ≤
        α * μ.real {ω | (Shat ω).Nonempty} := by
  let μ : Measure (Fin 5) := uniformFin5Measure
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformFin5Measure
  let Shat : Fin 5 → Finset (Fin 2) :=
    fun ω ↦ if ω = 0 then ∅ else if ω = 1 ∨ ω = 2 then {0} else {0, 1}
  let Y : Fin 2 → Fin 5 → ℕ := fun _ ω ↦ if ω = 2 then 1 else if ω = 4 then 2 else 0
  let 𝔖 : Fin 3 → Set (Finset (Fin 2)) := fun ℓ ↦ {S : Finset (Fin 2) | #S = ℓ.1}
  let r : Fin 3 → ℕ := fun ℓ ↦ ℓ.1
  let ChatFam : Fin 3 → Fin 2 → Fin 5 → Set ℕ :=
    fun ℓ _ _ ↦ if ℓ = 0 then {99} else if ℓ = 1 then {0} else {0, 1}
  have hS : Measurable Shat := fun _ _ ↦ trivial
  have hDisj : Pairwise (fun ℓ₁ ℓ₂ : Fin 3 ↦ Disjoint (𝔖 ℓ₁) (𝔖 ℓ₂)) := by
    intro ℓ₁ ℓ₂ hne
    rw [Set.disjoint_iff]
    intro S ⟨h1, h2⟩
    exact hne (Fin.ext (h1.symm.trans h2))
  have hUnion : (⋃ ℓ : Fin 3, 𝔖 ℓ) = Set.univ := by
    ext S
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hlt : #S < 3 := Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin 2))
    exact ⟨⟨#S, hlt⟩, rfl⟩
  have hStrong : ∀ (j : Fin 2) (ℓ : Fin 3),
      HasStrongSelectionCoverage μ Shat Y (ChatFam ℓ) (1 / 2) j (𝔖 ℓ) := by
    intro j ℓ hSel0
    rw [cond_real_apply_of_measurableSet_left ((Set.toFinite _).measurableSet)]
    have h0_2 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have h1_2 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    have h0_3 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have h1_3 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have h2_3 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    fin_cases j <;> fin_cases ℓ <;>
      simp only [h0_2, h1_2, h0_3, h1_3, h2_3] at hSel0 ⊢
    · have hempty : selectionTaxonomyEvent Shat 0 (𝔖 0) = ∅ := by
        ext ω; fin_cases ω <;> simp [selectionTaxonomyEvent_def, Shat, 𝔖]
      exact absurd (hempty ▸ hSel0) (fun h ↦ h measure_empty)
    · have hEv : selectionTaxonomyEvent Shat 0 (𝔖 1) = ({1} : Set (Fin 5)) ∪ {2} := by
        ext ω; fin_cases ω <;> simp [selectionTaxonomyEvent_def, Shat, 𝔖]
      have hCov : selectionTaxonomyEvent Shat 0 (𝔖 1) ∩ coverageEvent Y (ChatFam 1) 0 = {1} := by
        ext ω; fin_cases ω <;> simp [selectionTaxonomyEvent_def, coverageEvent_def, Shat, 𝔖, Y,
          ChatFam]
      rw [hCov, hEv, measureReal_union (by simp) (MeasurableSet.singleton 2),
        uniformFin5Measure_real_singleton 1, uniformFin5Measure_real_singleton 2]
      norm_num
    · have hEv : selectionTaxonomyEvent Shat 0 (𝔖 2) = ({3} : Set (Fin 5)) ∪ {4} := by
        ext ω; fin_cases ω <;> simp [selectionTaxonomyEvent_def, Shat, 𝔖]
      have hCov : selectionTaxonomyEvent Shat 0 (𝔖 2) ∩ coverageEvent Y (ChatFam 2) 0 = {3} := by
        ext ω; fin_cases ω <;> simp [selectionTaxonomyEvent_def, coverageEvent_def, Shat, 𝔖, Y,
          ChatFam]
      rw [hCov, hEv, measureReal_union (by simp) (MeasurableSet.singleton 4),
        uniformFin5Measure_real_singleton 3, uniformFin5Measure_real_singleton 4]
      norm_num
    · have hempty : selectionTaxonomyEvent Shat 1 (𝔖 0) = ∅ := by
        ext ω; fin_cases ω <;> simp [selectionTaxonomyEvent_def, Shat, 𝔖]
      exact absurd (hempty ▸ hSel0) (fun h ↦ h measure_empty)
    · have hempty : selectionTaxonomyEvent Shat 1 (𝔖 1) = ∅ := by
        ext ω; fin_cases ω <;> simp [selectionTaxonomyEvent_def, Shat, 𝔖]
      exact absurd (hempty ▸ hSel0) (fun h ↦ h measure_empty)
    · have hEv : selectionTaxonomyEvent Shat 1 (𝔖 2) = ({3} : Set (Fin 5)) ∪ {4} := by
        ext ω; fin_cases ω <;> simp [selectionTaxonomyEvent_def, Shat, 𝔖]
      have hCov : selectionTaxonomyEvent Shat 1 (𝔖 2) ∩ coverageEvent Y (ChatFam 2) 1 = {3} := by
        ext ω; fin_cases ω <;> simp [selectionTaxonomyEvent_def, coverageEvent_def, Shat, 𝔖, Y,
          ChatFam]
      rw [hCov, hEv, measureReal_union (by simp) (MeasurableSet.singleton 4),
        uniformFin5Measure_real_singleton 3, uniformFin5Measure_real_singleton 4]
      norm_num
  have hChatNe : ChatFam 1 ≠ ChatFam 2 := by
    intro h
    have hmem : (1 : ℕ) ∈ ChatFam 2 0 0 := by simp [ChatFam]
    rw [← h] at hmem
    simp [ChatFam] at hmem
  have hCellPos : ∀ (k : Fin 5) (ℓ : Fin 3),
      ({ω : Fin 5 | Shat ω ∈ 𝔖 ℓ} = {k} ∨
        ∃ k', {ω : Fin 5 | Shat ω ∈ 𝔖 ℓ} = ({k} : Set (Fin 5)) ∪ {k'}) →
      μ {ω | Shat ω ∈ 𝔖 ℓ} ≠ 0 := by
    intro k ℓ hcase h0
    have hreal : μ.real {ω | Shat ω ∈ 𝔖 ℓ} = 0 := by simp [measureReal_def, h0]
    have hle : (1 / 5 : ℝ) ≤ μ.real {ω | Shat ω ∈ 𝔖 ℓ} := by
      rw [← uniformFin5Measure_real_singleton k]
      refine measureReal_mono ?_ (measure_ne_top μ _)
      rcases hcase with hk | ⟨k', hk⟩
      · rw [hk]
      · rw [hk]; exact Set.subset_union_left
    linarith
  have hCell0 : μ {ω | Shat ω ∈ 𝔖 0} ≠ 0 :=
    hCellPos 0 0 (Or.inl (by ext ω; fin_cases ω <;> simp [Shat, 𝔖]))
  have hCell1 : μ {ω | Shat ω ∈ 𝔖 1} ≠ 0 :=
    hCellPos 1 1 (Or.inr ⟨2, by ext ω; fin_cases ω <;> simp [Shat, 𝔖]⟩)
  have hCell2 : μ {ω | Shat ω ∈ 𝔖 2} ≠ 0 :=
    hCellPos 3 2 (Or.inr ⟨4, by ext ω; fin_cases ω <;> simp [Shat, 𝔖]⟩)
  have hFcrPos : 0 < fcr μ Shat Y (splicedPredictionSet Shat 𝔖 ChatFam) := by
    have hpt : ∀ ω : Fin 5,
        ({2} : Set (Fin 5)).indicator (fun _ ↦ (1 : ℝ)) ω ≤
          fcp Shat Y (splicedPredictionSet Shat 𝔖 ChatFam) ω := by
      intro ω
      by_cases hω : ω = 2
      · subst hω
        have hmem : Shat 2 ∈ 𝔖 1 := by simp [Shat, 𝔖]
        have hspl : ∀ j : Fin 2,
            splicedPredictionSet Shat 𝔖 ChatFam j 2 = ChatFam 1 j 2 := fun j ↦
          splicedPredictionSet_eq_of_mem hDisj ChatFam hmem
        simp [fcp_def, Fin.sum_univ_two, selectionEvent_def, miscoverageEvent_def, hspl, Shat,
          Y, ChatFam]
      · rw [Set.indicator_of_notMem (show ω ∉ ({2} : Set (Fin 5)) from hω)]
        exact fcp_nonneg _ _ _ _
    have hint : (1 / 5 : ℝ) ≤ fcr μ Shat Y (splicedPredictionSet Shat 𝔖 ChatFam) := by
      calc (1 / 5 : ℝ) = μ.real {2} := (uniformFin5Measure_real_singleton 2).symm
        _ = ∫ ω, ({2} : Set (Fin 5)).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
            rw [integral_indicator_const 1 (MeasurableSet.singleton 2), smul_eq_mul, mul_one]
        _ ≤ fcr μ Shat Y (splicedPredictionSet Shat 𝔖 ChatFam) :=
            integral_mono ((integrable_const (1 : ℝ)).indicator (MeasurableSet.singleton 2))
              (Integrable.of_bound
                (Measurable.of_discrete (α := Fin 5)).aestronglyMeasurable 1
                (Filter.Eventually.of_forall fun ω ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (fcp_nonneg _ _ _ _)]
                  exact fcp_le_one _ _ _ _))
              hpt
    linarith
  exact ⟨Fin 5, ℕ, Fin 3, inferInstance, inferInstance, μ, inferInstance, Shat, Y, ChatFam, 𝔖, r,
    1 / 2, by norm_num, by norm_num, hS, fun j ℓ ↦ trivial, hDisj, hUnion, fun _ _ h ↦ h,
    ⟨1, 2, by decide, hChatNe, hCell1, hCell2⟩, ⟨0, rfl, hCell0⟩, hStrong,
    fun j ↦ strong_implies_weak_selection_coverage_spliced hS ChatFam 𝔖 hDisj hUnion
      (fun ℓ ↦ hStrong j ℓ),
    hFcrPos,
    fcr_le_mul_prob_nonempty_of_strong_coverage_spliced hS ChatFam (fun j ℓ ↦ trivial)
      𝔖 hDisj hUnion r (fun _ _ h ↦ h) hStrong⟩

end FalseCoverageRate

/-! ### Proposition 3: Weak selection-conditional coverage does not imply FCR control -/

section WeakNotImpliesFCR

/-- The 3-point probability measure on `Fin 3` used in the proof of Proposition 3
(`\label{prop:weak_FCR}`, `appendix.tex:717-727`): outcome `0` (selecting `{1, 2}`) has probability
`(1 - α) / (1 + α) = 1 - 2α / (1 + α)`, outcome `1` (selecting `{1}`) has probability
`α / (1 + α)`, and outcome `2` (selecting `{2}`) has probability `α / (1 + α)`. -/
noncomputable def weakFcrMeasure (α : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal ((1 - α) / (1 + α)) • Measure.dirac 0 +
    ENNReal.ofReal (α / (1 + α)) • Measure.dirac 1 +
    ENNReal.ofReal (α / (1 + α)) • Measure.dirac 2

/-- For `α ∈ (0, 1)`, `weakFcrMeasure α` is a probability measure on `Fin 3`. -/
theorem isProbabilityMeasure_weakFcrMeasure {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsProbabilityMeasure (weakFcrMeasure α) := by
  constructor
  simp only [weakFcrMeasure, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  have h0 : 0 ≤ (1 - α) / (1 + α) := div_nonneg (by linarith) (by linarith)
  have h1 : 0 ≤ α / (1 + α) := div_nonneg (by linarith) (by linarith)
  rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (add_nonneg h0 h1) h1]
  have hsum : (1 - α) / (1 + α) + α / (1 + α) + α / (1 + α) = 1 := by
    have hne : (1 + α) ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- The selection rule on `Fin 3` in the proof of Proposition 3 (`appendix.tex:720-727`):
`Ŝ(0) = {0, 1}`, `Ŝ(1) = {0}`, `Ŝ(2) = {1}`. -/
def weakFcrSelection (ω : Fin 3) : Finset (Fin 2) :=
  if ω = 0 then {0, 1} else if ω = 1 then {0} else {1}

/-- The prediction sets on `Fin 3` in the proof of Proposition 3 (`appendix.tex:728-733`):
`Ĉ_j(0) = ℝ` when `Ŝ = {0, 1}`, and `Ĉ_j(ω) = ∅` otherwise. -/
def weakFcrPredictionSet (_ : Fin 2) (ω : Fin 3) : Set ℝ :=
  if ω = 0 then Set.univ else ∅

/-- Outcome process `Y_j(ω) = 0 ∈ ℝ` for the Proposition 3 construction (`appendix.tex:717`). -/
def weakFcrOutcome (_ : Fin 2) (_ : Fin 3) : ℝ := 0

private lemma weakFcrMeasure_real_singleton_zero {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (weakFcrMeasure α).real {0} = (1 - α) / (1 + α) := by
  have h0 : 0 ≤ (1 - α) / (1 + α) := div_nonneg (by linarith) (by linarith)
  simp [measureReal_def, weakFcrMeasure,
    Measure.dirac_apply' _ (MeasurableSet.singleton (0 : Fin 3)),
    ENNReal.toReal_ofReal h0]

private lemma weakFcrMeasure_real_singleton_one {α : ℝ} (hα₀ : 0 < α) :
    (weakFcrMeasure α).real {1} = α / (1 + α) := by
  have h1 : 0 ≤ α / (1 + α) := div_nonneg (by linarith) (by linarith)
  simp [measureReal_def, weakFcrMeasure,
    Measure.dirac_apply' _ (MeasurableSet.singleton (1 : Fin 3)),
    ENNReal.toReal_ofReal h1]

private lemma weakFcrMeasure_real_singleton_two {α : ℝ} (hα₀ : 0 < α) :
    (weakFcrMeasure α).real {2} = α / (1 + α) := by
  have h1 : 0 ≤ α / (1 + α) := div_nonneg (by linarith) (by linarith)
  simp [measureReal_def, weakFcrMeasure,
    Measure.dirac_apply' _ (MeasurableSet.singleton (2 : Fin 3)),
    ENNReal.toReal_ofReal h1]

/-- In the Proposition 3 construction (`appendix.tex:736-742`), every test unit `j ∈ Fin 2` is
selected with positive probability `1 / (1 + α)` and achieves exact weak selection-conditional
coverage `1 - α`. -/
theorem weakFcr_cond_coverage_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (j : Fin 2) :
    ((weakFcrMeasure α)[|selectionEvent weakFcrSelection j]).real
      (coverageEvent weakFcrOutcome weakFcrPredictionSet j) = 1 - α := by
  have : IsProbabilityMeasure (weakFcrMeasure α) := isProbabilityMeasure_weakFcrMeasure hα₀ hα₁
  rw [cond_real_apply_of_measurableSet_left ((Set.toFinite _).measurableSet)]
  have hCovInter :
      selectionEvent weakFcrSelection j ∩
        coverageEvent weakFcrOutcome weakFcrPredictionSet j = {0} := by
    ext ω
    fin_cases j <;> fin_cases ω <;>
      simp [selectionEvent_def, coverageEvent_def, weakFcrSelection, weakFcrPredictionSet,
        weakFcrOutcome]
  rw [hCovInter, weakFcrMeasure_real_singleton_zero hα₀ hα₁]
  have hne : (1 + α) ≠ 0 := by linarith
  fin_cases j
  · change (1 - α) / (1 + α) / (weakFcrMeasure α).real (selectionEvent weakFcrSelection 0) = 1 - α
    have hSel0 : selectionEvent weakFcrSelection 0 = {0} ∪ {1} := by
      ext ω
      fin_cases ω <;> simp [selectionEvent_def, weakFcrSelection]
    rw [hSel0, measureReal_union (by simp) (MeasurableSet.singleton 1),
      weakFcrMeasure_real_singleton_zero hα₀ hα₁, weakFcrMeasure_real_singleton_one hα₀]
    field_simp [hne]
    ring
  · change (1 - α) / (1 + α) / (weakFcrMeasure α).real (selectionEvent weakFcrSelection 1) = 1 - α
    have hSel1 : selectionEvent weakFcrSelection 1 = {0} ∪ {2} := by
      ext ω
      fin_cases ω <;> simp [selectionEvent_def, weakFcrSelection]
    rw [hSel1, measureReal_union (by simp) (MeasurableSet.singleton 2),
      weakFcrMeasure_real_singleton_zero hα₀ hα₁, weakFcrMeasure_real_singleton_two hα₀]
    field_simp [hne]
    ring

/-- The Proposition 3 construction satisfies weak selection-conditional coverage at level `α` for
every test unit `j ∈ Fin 2`. -/
theorem weakFcr_hasWeakSelectionCoverage {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (j : Fin 2) :
    HasWeakSelectionCoverage (weakFcrMeasure α) weakFcrSelection
      weakFcrOutcome weakFcrPredictionSet α j := by
  intro _
  rw [weakFcr_cond_coverage_eq hα₀ hα₁ j]

/-- In the Proposition 3 construction (`appendix.tex:745-748`), the false coverage rate equals
`2α / (1 + α)`. -/
theorem weakFcr_fcr_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    fcr (weakFcrMeasure α) weakFcrSelection weakFcrOutcome weakFcrPredictionSet =
      2 * α / (1 + α) := by
  have : IsProbabilityMeasure (weakFcrMeasure α) := isProbabilityMeasure_weakFcrMeasure hα₀ hα₁
  have hfcp_eq : ∀ ω : Fin 3,
      fcp weakFcrSelection weakFcrOutcome weakFcrPredictionSet ω =
        ({1} : Set (Fin 3)).indicator (fun _ ↦ (1 : ℝ)) ω +
          ({2} : Set (Fin 3)).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    fin_cases ω <;>
      simp [fcp_def, Fin.sum_univ_two, selectionEvent_def, miscoverageEvent_def,
        weakFcrSelection, weakFcrPredictionSet, weakFcrOutcome]
  rw [fcr_def]
  simp_rw [hfcp_eq]
  rw [integral_add ((integrable_const (1 : ℝ)).indicator (MeasurableSet.singleton 1))
      ((integrable_const (1 : ℝ)).indicator (MeasurableSet.singleton 2)),
    integral_indicator_const 1 (MeasurableSet.singleton 1),
    integral_indicator_const 1 (MeasurableSet.singleton 2),
    smul_eq_mul, mul_one, smul_eq_mul, mul_one,
    weakFcrMeasure_real_singleton_one hα₀, weakFcrMeasure_real_singleton_two hα₀]
  ring

/-- In the Proposition 3 construction (`appendix.tex:746-747`), the false coverage rate strictly
exceeds `α` for every `α ∈ (0, 1)`. -/
theorem weakFcr_fcr_gt {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    α < fcr (weakFcrMeasure α) weakFcrSelection weakFcrOutcome weakFcrPredictionSet := by
  rw [weakFcr_fcr_eq hα₀ hα₁, lt_div_iff₀ (by linarith)]
  nlinarith

/-- **Proposition 3** (`\label{prop:weak_FCR}`, `setup.tex:182-186`, proof in
`appendix.tex:714-752`): for every target miscoverage level `α ∈ (0, 1)`, there exists an instance
with `m = 2` test units on a probability space such that every test unit `j ∈ Fin 2` is selected
with positive probability and satisfies weak selection-conditional coverage at level `α`, while the
false coverage rate strictly exceeds `α`. -/
theorem exists_weak_selection_coverage_not_fcr_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Shat : Ω → Finset (Fin 2)) (Y : Fin 2 → Ω → ℝ) (Chat : Fin 2 → Ω → Set ℝ),
      (∀ j : Fin 2, μ (selectionEvent Shat j) ≠ 0) ∧
      (∀ j : Fin 2, HasWeakSelectionCoverage μ Shat Y Chat α j) ∧
      α < fcr μ Shat Y Chat := by
  have : IsProbabilityMeasure (weakFcrMeasure α) := isProbabilityMeasure_weakFcrMeasure hα₀ hα₁
  refine ⟨Fin 3, inferInstance, weakFcrMeasure α, inferInstance,
    weakFcrSelection, weakFcrOutcome, weakFcrPredictionSet, ?_,
    weakFcr_hasWeakSelectionCoverage hα₀ hα₁, weakFcr_fcr_gt hα₀ hα₁⟩
  intro j h0
  have hzero : (weakFcrMeasure α).real {0} = 0 := by
    have hsub : ({0} : Set (Fin 3)) ⊆ selectionEvent weakFcrSelection j := by
      intro ω hω
      rw [Set.mem_singleton_iff] at hω
      subst hω
      fin_cases j <;> simp [selectionEvent_def, weakFcrSelection]
    have hnull := measure_mono_null hsub h0
    simp [measureReal_def, hnull]
  rw [weakFcrMeasure_real_singleton_zero hα₀ hα₁] at hzero
  have hpos : 0 < (1 - α) / (1 + α) := div_pos (by linarith) (by linarith)
  linarith

end WeakNotImpliesFCR

end Papers.arxiv_2403_03868
