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

public import Papers.arxiv_2403_03868.ConditionalValidity
public import TauCeti.Probability.Exchangeability.Family

import Mathlib.Tactic.FinCases
import TauCeti.Probability.Exchangeability.IID
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sample Splitting for Feature-Dependent Selection (Appendix E.4, Proposition 8)

Formalization of Appendix E.4 (`\label{app:splitting}`,
**Proposition 8**, `appendix.tex:2668-2716`) of Jin and Ren, *Confidence on the Focal:
Conformal Prediction with Selection-Conditional Coverage* (`arXiv:2403.03868v3`), under standard
Lean axioms:

- `splittingSelection`, `splittingRefSet`, `splittingPredictionSet`, `splittingRandPredictionSet`.
- JOMI reductions (`refSet_splittingSelection_eq`, `jomiPredictionSet_splittingSelection_eq`, ...).
- Proposition 8 (fixed split 1 and random exchangeable split via covariate lifting) and
  non-degenerate witness `exists_splitting_witness`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Papers.arxiv_2403_03868

/-! ### Sample-splitting selection, closed-form reference set, and prediction sets -/

section SampleSplittingDefs

variable {𝒳 𝒴 : Type*} {n₁ n₂ m : ℕ}

/-- **Split-calibration selection rule** (`appendix.tex:2691-2692`): holding `dc₁` fixed, selects
test units `j : Fin m` with `f dc₁ (dt j) = true`, independently of `dc₂`. -/
def splittingSelection (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool) (dc₁ : Fin n₁ → 𝒳 × 𝒴) :
    (Fin n₂ → 𝒳 × 𝒴) → (Fin m → 𝒳) → Finset (Fin m) :=
  fun _ dt ↦ Finset.univ.filter fun j ↦ f dc₁ (dt j) = true

@[simp, grind =]
theorem mem_splittingSelection_iff (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool) (dc₁ : Fin n₁ → 𝒳 × 𝒴)
    (dc₂ : Fin n₂ → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) :
    j ∈ splittingSelection f dc₁ dc₂ dt ↔ f dc₁ (dt j) = true := by simp [splittingSelection]

/-- `splittingSelection f dc₁` is invariant under permutations of the second split `dc₂`. -/
theorem isCalibPermInvariant_splittingSelection (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool)
    (dc₁ : Fin n₁ → 𝒳 × 𝒴) :
    IsCalibPermInvariant (splittingSelection (n₂ := n₂) (m := m) f dc₁) := by
  intro _ _ _; ext j; simp

/-- **Closed-form sample-splitting reference set** `\widehat{\mathcal{R}}`
(`\label{eq:splitting_ps}`, `appendix.tex:2698`): indices `i : Fin n₂` with
`f dc₁ (dc₂ i).1 = true`. -/
def splittingRefSet (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool) (dc₁ : Fin n₁ → 𝒳 × 𝒴)
    (dc₂ : Fin n₂ → 𝒳 × 𝒴) : Finset (Fin n₂) :=
  Finset.univ.filter fun i ↦ f dc₁ (dc₂ i).1 = true

@[simp, grind =]
theorem mem_splittingRefSet_iff (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool) (dc₁ : Fin n₁ → 𝒳 × 𝒴)
    (dc₂ : Fin n₂ → 𝒳 × 𝒴) (i : Fin n₂) :
    i ∈ splittingRefSet f dc₁ dc₂ ↔ f dc₁ (dc₂ i).1 = true := by simp [splittingRefSet]

/-- **Sample-splitting prediction set** `\widehat{C}_{\alpha,n+j}` (`\label{eq:splitting_ps}`,
`appendix.tex:2696-2697`). -/
def splittingPredictionSet (V : 𝒳 → 𝒴 → ℝ) (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool)
    (dc₁ : Fin n₁ → 𝒳 × 𝒴) (dc₂ : Fin n₂ → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ)
    (j : Fin m) : Set 𝒴 :=
  {y : 𝒴 | (V (dt j) y : EReal) ≤ augmentedQuantile (1 - α) (splittingRefSet f dc₁ dc₂)
    (fun i : Fin n₂ ↦ V (dc₂ i).1 (dc₂ i).2)}

@[simp, grind =]
theorem mem_splittingPredictionSet_iff (V : 𝒳 → 𝒴 → ℝ) (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool)
    (dc₁ : Fin n₁ → 𝒳 × 𝒴) (dc₂ : Fin n₂ → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m)
    (y : 𝒴) :
    y ∈ splittingPredictionSet V f dc₁ dc₂ dt α j ↔ (V (dt j) y : EReal) ≤
      augmentedQuantile (1 - α) (splittingRefSet f dc₁ dc₂)
        (fun i : Fin n₂ ↦ V (dc₂ i).1 (dc₂ i).2) := Iff.rfl

/-- **Randomized sample-splitting tie-breaking statistic**. -/
noncomputable def splittingRandStat (V : 𝒳 → 𝒴 → ℝ) (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool)
    (dc₁ : Fin n₁ → 𝒳 × 𝒴) (dc₂ : Fin n₂ → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) (u : ℝ)
    (y : 𝒴) : ℝ :=
  (((#(@Finset.filter (Fin n₂) (fun i ↦ V (dt j) y < V (dc₂ i).1 (dc₂ i).2)
      (Classical.decPred _) (splittingRefSet f dc₁ dc₂)) : ℝ) +
    u * (1 + (#(@Finset.filter (Fin n₂) (fun i ↦ V (dt j) y = V (dc₂ i).1 (dc₂ i).2)
      (Classical.decPred _) (splittingRefSet f dc₁ dc₂)) : ℝ))) /
    (1 + (#(splittingRefSet f dc₁ dc₂) : ℝ)))

/-- **Randomized sample-splitting prediction set**. -/
def splittingRandPredictionSet (V : 𝒳 → 𝒴 → ℝ) (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool)
    (dc₁ : Fin n₁ → 𝒳 × 𝒴) (dc₂ : Fin n₂ → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m)
    (u : ℝ) : Set 𝒴 :=
  {y : 𝒴 | splittingRandStat V f dc₁ dc₂ dt j u y ≤ 1 - α}

@[simp, grind =]
theorem mem_splittingRandPredictionSet_iff (V : 𝒳 → 𝒴 → ℝ) (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool)
    (dc₁ : Fin n₁ → 𝒳 × 𝒴) (dc₂ : Fin n₂ → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m)
    (u : ℝ) (y : 𝒴) :
    y ∈ splittingRandPredictionSet V f dc₁ dc₂ dt α j u ↔
      splittingRandStat V f dc₁ dc₂ dt j u y ≤ 1 - α := Iff.rfl

end SampleSplittingDefs

/-! ### JOMI reductions (`appendix.tex:2712-2714`) -/

section JOMIReductions

variable {𝒳 𝒴 : Type*} {n₁ n₂ m : ℕ}

private lemma mem_swapSelection_splittingSelection_iff (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool)
    (dc₁ : Fin n₁ → 𝒳 × 𝒴) (dc₂ : Fin n₂ → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (i : Fin n₂)
    (j ℓ : Fin m) (y : 𝒴) :
    ℓ ∈ swapSelection (splittingSelection f dc₁) dc₂ dt i j y ↔
      (if ℓ = j then f dc₁ (dc₂ i).1 = true else f dc₁ (dt ℓ) = true) := by
  rw [swapSelection_def, mem_splittingSelection_iff]; by_cases hℓ : ℓ =
    j <;> simp [swapTest_of_ne, hℓ]

/-- **JOMI reference-set reduction** (`appendix.tex:2712-2714`) for `𝔖 = Set.univ`. -/
theorem refSet_splittingSelection_eq (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool) (dc₁ : Fin n₁ → 𝒳 × 𝒴)
    (dc₂ : Fin n₂ → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (j : Fin m) (y : 𝒴) :
    refSet (splittingSelection f dc₁) Set.univ dc₂ dt j y = splittingRefSet f dc₁ dc₂ := by
  ext i; simp [mem_refSet_iff, mem_swapSelection_splittingSelection_iff, mem_splittingRefSet_iff]

/-- **Taxonomy-restricted JOMI reference-set reduction** when `j ∈ Ŝ` and `Ŝ ∈ 𝔖`. -/
theorem refSet_splittingSelection_eq_of_mem (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool)
    (𝔖 : Set (Finset (Fin m))) (dc₁ : Fin n₁ → 𝒳 × 𝒴) (dc₂ : Fin n₂ → 𝒳 × 𝒴)
    (dt : Fin m → 𝒳) {j : Fin m} (hj : j ∈ splittingSelection f dc₁ dc₂ dt)
    (h𝔖 : splittingSelection f dc₁ dc₂ dt ∈ 𝔖) (y : 𝒴) :
    refSet (splittingSelection f dc₁) 𝔖 dc₂ dt j y = splittingRefSet f dc₁ dc₂ := by
  ext i; rw [mem_refSet_iff, mem_splittingRefSet_iff]
  refine ⟨fun h ↦ by simpa [mem_swapSelection_splittingSelection_iff] using h.1, fun hi ↦ ?_⟩
  have hswap : swapSelection (splittingSelection f dc₁) dc₂ dt i j y =
      splittingSelection f dc₁ dc₂ dt := by
    ext ℓ; rw [mem_swapSelection_splittingSelection_iff, mem_splittingSelection_iff]
    split_ifs with hℓ
    · subst hℓ; simp [hi, (mem_splittingSelection_iff _ _ _ _ _).mp hj]
    · rfl
  exact hswap ▸ ⟨hj, h𝔖⟩

/-- Deterministic JOMI at `𝔖 = Set.univ` agrees with `splittingPredictionSet`
(`\eqref{eq:splitting_ps}`, `appendix.tex:2712-2714`). -/
theorem jomiPredictionSet_splittingSelection_eq (V : 𝒳 → 𝒴 → ℝ)
    (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool) (dc₁ : Fin n₁ → 𝒳 × 𝒴) (dc₂ : Fin n₂ → 𝒳 × 𝒴)
    (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) :
    jomiPredictionSet V (splittingSelection f dc₁) Set.univ dc₂ dt α j =
      splittingPredictionSet V f dc₁ dc₂ dt α j := by
  ext y; simp [mem_jomiPredictionSet_iff, mem_splittingPredictionSet_iff,
    refSet_splittingSelection_eq]

/-- Taxonomy-restricted JOMI agrees with `splittingPredictionSet` when `j ∈ Ŝ` and `Ŝ ∈ 𝔖`. -/
theorem jomiPredictionSet_splittingSelection_eq_of_mem (V : 𝒳 → 𝒴 → ℝ)
    (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool) (𝔖 : Set (Finset (Fin m))) (dc₁ : Fin n₁ → 𝒳 × 𝒴)
    (dc₂ : Fin n₂ → 𝒳 × 𝒴) (dt : Fin m → 𝒳) (α : ℝ) {j : Fin m}
    (hj : j ∈ splittingSelection f dc₁ dc₂ dt) (h𝔖 : splittingSelection f dc₁ dc₂ dt ∈ 𝔖) :
    jomiPredictionSet V (splittingSelection f dc₁) 𝔖 dc₂ dt α j =
      splittingPredictionSet V f dc₁ dc₂ dt α j := by
  ext y; simp [mem_jomiPredictionSet_iff, mem_splittingPredictionSet_iff,
    refSet_splittingSelection_eq_of_mem f 𝔖 dc₁ dc₂ dt hj h𝔖 y]

/-- Randomized JOMI at `𝔖 = Set.univ` agrees with `splittingRandPredictionSet`. -/
theorem jomiRandPredictionSet_splittingSelection_eq (V : 𝒳 → 𝒴 → ℝ)
    (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool) (dc₁ : Fin n₁ → 𝒳 × 𝒴) (dc₂ : Fin n₂ → 𝒳 × 𝒴)
    (dt : Fin m → 𝒳) (α : ℝ) (j : Fin m) (u : ℝ) :
    jomiRandPredictionSet V (splittingSelection f dc₁) Set.univ dc₂ dt α j u =
      splittingRandPredictionSet V f dc₁ dc₂ dt α j u := by
  ext y; simp [mem_jomiRandPredictionSet_iff, mem_splittingRandPredictionSet_iff,
    jomiRandStat_def, splittingRandStat, refSet_splittingSelection_eq]

end JOMIReductions

/-! ### Proposition 8: Conditional-on-split-1 validity (`appendix.tex:2704-2716`) -/

section ConditionalOnSplitOne

variable {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
variable {n₁ n₂ m : ℕ}

private lemma measurable_splittingSelection_fixed {f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool}
    {dc₁ : Fin n₁ → 𝒳 × 𝒴} (hMeasF : Measurable (f dc₁)) :
    Measurable (Function.uncurry (splittingSelection (n₂ := n₂) (m := m) f dc₁)) :=
  measurable_finset_iff.mpr fun j ↦ by
    rw [show (fun p : (Fin n₂ → 𝒳 × 𝒴) × (Fin m → 𝒳) ↦ j ∈ Function.uncurry
        (splittingSelection (n₂ := n₂) (m := m) f dc₁) p) = fun p ↦ f dc₁ (p.2 j) = true by
      ext p; simp [Function.uncurry]]
    exact ((hMeasF.comp ((measurable_pi_apply j).comp measurable_snd))
      (MeasurableSet.singleton true)).mem

/-- **Proposition 8 (strong selection-conditional coverage, fixed first split)**
(`appendix.tex:2704-2716`). -/
theorem splitting_hasStrongSelectionCoverage {μ : Measure Ω} [IsFiniteMeasure μ]
    {V : 𝒳 → 𝒴 → ℝ} (hMeasV : Measurable (Function.uncurry V))
    {f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool} (dc₁ : Fin n₁ → 𝒳 × 𝒴) (hMeasF : Measurable (f dc₁))
    (𝔖 : Set (Finset (Fin m))) {Zcalib2 : Fin n₂ → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴}
    (hMeasC2 : ∀ i, Measurable (Zcalib2 i)) (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib2 Ztest j) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    HasStrongSelectionCoverage μ (fun ω ↦ splittingSelection f dc₁ (fun i ↦ Zcalib2 i ω)
        (fun ℓ ↦ (Ztest ℓ ω).1)) (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ splittingPredictionSet
        V f dc₁ (fun i ↦ Zcalib2 i ω) (fun r ↦ (Ztest r ω).1) α ℓ) α j 𝔖 := by
  have hSMeas := measurable_splittingSelection_fixed (n₂ := n₂) (m := m) hMeasF
  have hSel : Measurable fun ω ↦ splittingSelection f dc₁ (fun i ↦ Zcalib2 i ω)
      (fun ℓ ↦ (Ztest ℓ ω).1) := hSMeas.comp ((Measurable.of_eval hMeasC2).prodMk
    (Measurable.of_eval fun ℓ ↦ measurable_fst.comp (hMeasT ℓ)))
  have hJomi := jomi_hasStrongSelectionCoverage hMeasV
    (isCalibPermInvariant_splittingSelection f dc₁) hSMeas 𝔖 hMeasC2 hMeasT j hExch hα₀ hα₁
  rw [hasStrongSelectionCoverage_iff_mul_le hSel] at hJomi ⊢
  refine hJomi.trans_eq (congrArg μ.real ?_); ext ω
  simp only [mem_inter_iff, mem_selectionTaxonomyEvent_iff, mem_coverageEvent_iff]
  exact and_congr_right fun hω ↦ by rw [jomiPredictionSet_splittingSelection_eq_of_mem V f 𝔖 dc₁
    (fun i ↦ Zcalib2 i ω) (fun r ↦ (Ztest r ω).1) α hω.1 hω.2]

/-- **Proposition 8 (weak selection-conditional coverage, fixed first split)**
(`appendix.tex:2704-2716`), proved directly via `jomi_hasStrongSelectionCoverage`. -/
theorem splitting_hasWeakSelectionCoverage {μ : Measure Ω} [IsFiniteMeasure μ] {V : 𝒳 → 𝒴 → ℝ}
    (hMeasV : Measurable (Function.uncurry V)) {f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool}
    (dc₁ : Fin n₁ → 𝒳 × 𝒴) (hMeasF : Measurable (f dc₁)) {Zcalib2 : Fin n₂ → Ω → 𝒳 × 𝒴}
    {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hMeasC2 : ∀ i, Measurable (Zcalib2 i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib2 Ztest j) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    HasWeakSelectionCoverage μ (fun ω ↦ splittingSelection f dc₁ (fun i ↦ Zcalib2 i ω)
        (fun ℓ ↦ (Ztest ℓ ω).1)) (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ splittingPredictionSet
        V f dc₁ (fun i ↦ Zcalib2 i ω) (fun r ↦ (Ztest r ω).1) α ℓ) α j :=
  (hasStrongSelectionCoverage_univ_iff _ _ _ _ _ _).mp
    (splitting_hasStrongSelectionCoverage hMeasV dc₁ hMeasF Set.univ hMeasC2 hMeasT j hExch hα₀
      hα₁)

/-- **Randomized Proposition 8 (fixed first split)**: exact `1 - α` weak selection-conditional
coverage via `jomiRand_cond_coverage_eq`. -/
theorem splittingRand_cond_coverage_eq {μ : Measure Ω} [IsProbabilityMeasure μ] {V : 𝒳 → 𝒴 → ℝ}
    (hMeasV : Measurable (Function.uncurry V)) {f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool}
    (dc₁ : Fin n₁ → 𝒳 × 𝒴) (hMeasF : Measurable (f dc₁)) {Zcalib2 : Fin n₂ → Ω → 𝒳 × 𝒴}
    {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hMeasC2 : ∀ i, Measurable (Zcalib2 i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableAt μ Zcalib2 Ztest j) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {Uj : Ω → ℝ} (hLawU : HasLaw Uj (TauCeti.Probability.uniformMeasure 0 1) μ)
    (hIndep : IndepFun (fun ω ↦ (fun i ↦ Zcalib2 i ω, fun ℓ ↦ Ztest ℓ ω)) Uj μ)
    (hSel0 : μ (selectionEvent (fun ω ↦ splittingSelection f dc₁ (fun i ↦ Zcalib2 i ω)
      (fun ℓ ↦ (Ztest ℓ ω).1)) j) ≠ 0) :
    (μ[|selectionEvent (fun ω ↦ splittingSelection f dc₁ (fun i ↦ Zcalib2 i ω)
      (fun ℓ ↦ (Ztest ℓ ω).1)) j]).real (coverageEvent (fun ℓ ω ↦ (Ztest ℓ ω).2)
      (fun ℓ ω ↦ splittingRandPredictionSet V f dc₁ (fun i ↦ Zcalib2 i ω)
        (fun r ↦ (Ztest r ω).1) α ℓ (Uj ω)) j) = 1 - α :=
  by simpa only [selectionTaxonomyEvent_univ, jomiRandPredictionSet_splittingSelection_eq] using
    jomiRand_cond_coverage_eq hMeasV (isCalibPermInvariant_splittingSelection f dc₁)
      (measurable_splittingSelection_fixed (n₂ := n₂) (m := m) hMeasF) Set.univ hMeasC2 hMeasT j
      hExch hα₀ hα₁ hLawU hIndep (by simpa using hSel0)

end ConditionalOnSplitOne

/-! ### Proposition 8: Random-split exchangeable validity via covariate lifting -/

section RandomSplitExchangeable

variable {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
variable {n₁ n₂ m : ℕ}

/-- **Conditional exchangeability given split 1 and `D_j^c`**: permutations of `(Zcalib2, Ztest j)`
preserve the joint law of `(Zcalib1, [Zcalib2, Ztest_j], D_j^c)`. -/
@[expose] def IsCondExchangeableGivenSplitAt (μ : Measure Ω) (Zcalib1 : Fin n₁ → Ω → 𝒳 × 𝒴)
    (Zcalib2 : Fin n₂ → Ω → 𝒳 × 𝒴) (Ztest : Fin m → Ω → 𝒳 × 𝒴) (j : Fin m) : Prop :=
  ∀ σ : Equiv.Perm (Fin (n₂ + 1)),
    μ.map (fun ω ↦ (fun r ↦ Zcalib1 r ω,
      augmentedTuple (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ Ztest ℓ ω) j ∘ σ,
      otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j)) =
    μ.map (fun ω ↦ (fun r ↦ Zcalib1 r ω,
      augmentedTuple (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ Ztest ℓ ω) j,
      otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j))

/-- Joint exchangeability of `(Zcalib1, Zcalib2, Ztest)` implies
`IsCondExchangeableGivenSplitAt` for every `j : Fin m`. -/
theorem IsCondExchangeableGivenSplitAt.of_exchangeableFamily {μ : Measure Ω} [IsFiniteMeasure μ]
    {Zcalib1 : Fin n₁ → Ω → 𝒳 × 𝒴} {Zcalib2 : Fin n₂ → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴}
    (hC1 : ∀ r, AEMeasurable (Zcalib1 r) μ) (hC2 : ∀ i, AEMeasurable (Zcalib2 i) μ)
    (hT : ∀ ℓ, AEMeasurable (Ztest ℓ) μ)
    (hExch : TauCeti.Probability.ExchangeableFamily μ (Sum.elim Zcalib1 (Sum.elim Zcalib2 Ztest)))
    (j : Fin m) : IsCondExchangeableGivenSplitAt μ Zcalib1 Zcalib2 Ztest j := by
  intro σ
  let κ := Fin n₁ ⊕ Fin (n₂ + 1) ⊕ {ℓ : Fin m // ℓ ≠ j}
  let e : κ → Fin n₁ ⊕ Fin n₂ ⊕ Fin m := fun x ↦ match x with
    | Sum.inl r => Sum.inl r
    | Sum.inr (Sum.inl k) => Sum.inr (Fin.lastCases (Sum.inr j) Sum.inl k)
    | Sum.inr (Sum.inr ℓ) => Sum.inr (Sum.inr ℓ.1)
  let eInv : Fin n₁ ⊕ Fin n₂ ⊕ Fin m → κ := fun y ↦ match y with
    | Sum.inl r => Sum.inl r
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl i.castSucc)
    | Sum.inr (Sum.inr ℓ) =>
      if h : ℓ = j then Sum.inr (Sum.inl (Fin.last n₂)) else Sum.inr (Sum.inr ⟨ℓ, h⟩)
  have he : Function.Injective e := Function.LeftInverse.injective (g := eInv) fun x ↦ by
    rcases x with r | k | ⟨ℓ, hℓ⟩
    · rfl
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl <;> simp [e, eInv]
    · simp [e, eInv, hℓ]
  have heσ : Function.Injective (e ∘ Equiv.sumCongr (Equiv.refl (Fin n₁))
      (Equiv.sumCongr σ (Equiv.refl _))) :=
    he.comp (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr σ (Equiv.refl _))).injective
  have hMeasAll : ∀ idx, AEMeasurable (Sum.elim Zcalib1 (Sum.elim Zcalib2 Ztest) idx) μ :=
    fun | Sum.inl r => hC1 r | Sum.inr (Sum.inl i) => hC2 i | Sum.inr (Sum.inr ℓ) => hT ℓ
  let proj : (κ → 𝒳 × 𝒴) →
      (Fin n₁ → 𝒳 × 𝒴) × (Fin (n₂ + 1) → 𝒳 × 𝒴) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳) := fun g ↦
    (fun r ↦ g (Sum.inl r), fun k ↦ g (Sum.inr (Sum.inl k)), fun ℓ ↦ (g (Sum.inr (Sum.inr ℓ))).1)
  have hproj : Measurable proj :=
    (Measurable.of_eval fun r ↦ measurable_pi_apply (Sum.inl r)).prodMk
    ((Measurable.of_eval fun k ↦ measurable_pi_apply (Sum.inr (Sum.inl k))).prodMk
      (Measurable.of_eval fun ℓ ↦ measurable_fst.comp (measurable_pi_apply (Sum.inr (Sum.inr ℓ)))))
  have hSide (π : Equiv.Perm (Fin (n₂ + 1))) :
      (μ.map (fun ω (x : κ) ↦ Sum.elim Zcalib1 (Sum.elim Zcalib2 Ztest)
        (e (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr π (Equiv.refl _)) x)) ω)).map proj =
      μ.map (fun ω ↦ (fun r ↦ Zcalib1 r ω,
        augmentedTuple (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ Ztest ℓ ω) j ∘ π,
        otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
      (AEMeasurable.of_eval fun x ↦ hMeasAll _)]
    refine congrArg μ.map (funext fun ω ↦ Prod.ext rfl (Prod.ext (funext fun k ↦ ?_) rfl))
    simp only [Function.comp_apply, proj, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, e]
    exact Fin.lastCases (by simp) (fun i ↦ by simp) (π k)
  have hL := hSide σ; have hR := hSide (Equiv.refl _)
  simp only [Equiv.sumCongr_refl, Equiv.refl_apply, Equiv.coe_refl, Function.comp_id] at hR
  exact hL.symm.trans ((congrArg (Measure.map proj)
    (hExch.map_eq_of_injective hMeasAll heσ he)).trans hR)

private def liftSplitSample {ι : Type*} (Zcalib1 : Fin n₁ → Ω → 𝒳 × 𝒴)
    (Z : ι → Ω → 𝒳 × 𝒴) : ι → Ω → (𝒳 × (Fin n₁ → 𝒳 × 𝒴)) × 𝒴 :=
  fun i ω ↦ (((Z i ω).1, fun r ↦ Zcalib1 r ω), (Z i ω).2)

private def liftSplitSelection (f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool) :
    (Fin n₂ → (𝒳 × (Fin n₁ → 𝒳 × 𝒴)) × 𝒴) → (Fin m → 𝒳 × (Fin n₁ → 𝒳 × 𝒴)) →
    Finset (Fin m) :=
  fun _ dt' ↦ Finset.univ.filter fun ℓ ↦ f (dt' ℓ).2 (dt' ℓ).1 = true

private lemma measurable_liftSplitSample {ι : Type*} {Zcalib1 : Fin n₁ → Ω → 𝒳 × 𝒴}
    {Z : ι → Ω → 𝒳 × 𝒴} (hC1 : ∀ r, Measurable (Zcalib1 r)) (hZ : ∀ i, Measurable (Z i))
    (i : ι) : Measurable (liftSplitSample Zcalib1 Z i) :=
  ((measurable_fst.comp (hZ i)).prodMk (Measurable.of_eval hC1)).prodMk
    (measurable_snd.comp (hZ i))

private lemma measurable_liftSplitSelection {f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hMeasF : Measurable (Function.uncurry f)) :
    Measurable (Function.uncurry (liftSplitSelection (n₁ := n₁) (n₂ := n₂) (m := m) f)) :=
  measurable_finset_iff.mpr fun ℓ ↦ by
    rw [show (fun p : (Fin n₂ → (𝒳 × (Fin n₁ → 𝒳 × 𝒴)) × 𝒴) × (Fin m → 𝒳 × (Fin n₁ → 𝒳 × 𝒴)) ↦
        ℓ ∈ Function.uncurry (liftSplitSelection (n₁ := n₁) (n₂ := n₂) (m := m) f) p) =
      fun p ↦ Function.uncurry f ((p.2 ℓ).2, (p.2 ℓ).1) = true by
      ext p; simp [Function.uncurry, liftSplitSelection]]
    exact ((hMeasF.comp ((measurable_snd.comp ((measurable_pi_apply ℓ).comp
      measurable_snd)).prodMk (measurable_fst.comp ((measurable_pi_apply ℓ).comp measurable_snd))))
      (MeasurableSet.singleton true)).mem

private lemma isCondExchangeableAt_liftSplitSample {μ : Measure Ω}
    {Zcalib1 : Fin n₁ → Ω → 𝒳 × 𝒴} {Zcalib2 : Fin n₂ → Ω → 𝒳 × 𝒴}
    {Ztest : Fin m → Ω → 𝒳 × 𝒴} (hC1 : ∀ r, Measurable (Zcalib1 r))
    (hC2 : ∀ i, Measurable (Zcalib2 i)) (hT : ∀ ℓ, Measurable (Ztest ℓ)) {j : Fin m}
    (hExch : IsCondExchangeableGivenSplitAt μ Zcalib1 Zcalib2 Ztest j) :
    IsCondExchangeableAt μ (liftSplitSample Zcalib1 Zcalib2) (liftSplitSample Zcalib1 Ztest) j := by
  intro σ
  let liftAug : (Fin n₁ → 𝒳 × 𝒴) × (Fin (n₂ + 1) → 𝒳 × 𝒴) × ({ℓ : Fin m // ℓ ≠ j} → 𝒳) →
      (Fin (n₂ + 1) → (𝒳 × (Fin n₁ → 𝒳 × 𝒴)) × 𝒴) ×
        ({ℓ : Fin m // ℓ ≠ j} → 𝒳 × (Fin n₁ → 𝒳 × 𝒴)) :=
    fun p ↦ (fun k ↦ (((p.2.1 k).1, p.1), (p.2.1 k).2), fun ℓ ↦ (p.2.2 ℓ, p.1))
  have hLift : Measurable liftAug :=
    (Measurable.of_eval fun k ↦ ((measurable_fst.comp ((measurable_pi_apply k).comp
      (measurable_fst.comp measurable_snd))).prodMk measurable_fst).prodMk (measurable_snd.comp
      ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)))).prodMk
    (Measurable.of_eval fun ℓ ↦ ((measurable_pi_apply ℓ).comp
      (measurable_snd.comp measurable_snd)).prodMk measurable_fst)
  have hAug : Measurable fun ω ↦ (augmentedTuple (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ Ztest ℓ ω) j,
      otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j) :=
    (Measurable.of_eval fun k ↦ Fin.lastCases (by simp [hT j]) (fun i ↦ by simp [hC2 i]) k).prodMk
      (Measurable.of_eval fun ℓ ↦ measurable_fst.comp (hT ℓ.1))
  have hBase (π : Equiv.Perm (Fin (n₂ + 1))) : Measurable fun ω ↦ (fun r ↦ Zcalib1 r ω,
      augmentedTuple (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ Ztest ℓ ω) j ∘ π,
      otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j) := (Measurable.of_eval hC1).prodMk
    (((Measurable.of_eval fun k ↦ measurable_pi_apply (π k)).comp hAug.fst).prodMk hAug.snd)
  have hComp (π : Equiv.Perm (Fin (n₂ + 1))) : liftAug ∘ (fun ω ↦ (fun r ↦ Zcalib1 r ω,
      augmentedTuple (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ Ztest ℓ ω) j ∘ π,
      otherTestCovariates (fun ℓ ↦ Ztest ℓ ω) j)) = fun ω ↦ (augmentedTuple (fun i ↦
      liftSplitSample Zcalib1 Zcalib2 i ω) (fun ℓ ↦ liftSplitSample Zcalib1 Ztest ℓ ω) j ∘ π,
      otherTestCovariates (fun ℓ ↦ liftSplitSample Zcalib1 Ztest ℓ ω) j) :=
    funext fun ω ↦ Prod.ext (funext fun k ↦ by
      rcases Fin.eq_castSucc_or_eq_last (π k) with ⟨i, hi⟩ | hi <;>
        simp [liftAug, Function.comp_apply, hi, liftSplitSample]) (funext fun _ ↦ rfl)
  have hBase0 := hBase (Equiv.refl _); have hComp0 := hComp (Equiv.refl _)
  simp only [Equiv.coe_refl, Function.comp_id] at hBase0 hComp0
  rw [← hComp σ, ← hComp0, ← Measure.map_map hLift (hBase σ), ← Measure.map_map hLift hBase0,
    hExch σ]

/-- **Proposition 8 (weak selection-conditional coverage, random split)** under
`IsCondExchangeableGivenSplitAt`, proved via `jomi_hasStrongSelectionCoverage`. -/
theorem splitting_hasWeakSelectionCoverage_givenSplit {μ : Measure Ω} [IsFiniteMeasure μ]
    {V : 𝒳 → 𝒴 → ℝ} (hMeasV : Measurable (Function.uncurry V)) {f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hMeasF : Measurable (Function.uncurry f)) {Zcalib1 : Fin n₁ → Ω → 𝒳 × 𝒴}
    {Zcalib2 : Fin n₂ → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴}
    (hMeasC1 : ∀ r, Measurable (Zcalib1 r)) (hMeasC2 : ∀ i, Measurable (Zcalib2 i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : IsCondExchangeableGivenSplitAt μ Zcalib1 Zcalib2 Ztest j) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) :
    HasWeakSelectionCoverage μ (fun ω ↦ splittingSelection f (fun r ↦ Zcalib1 r ω)
        (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) (fun ℓ ω ↦ (Ztest ℓ ω).2)
      (fun ℓ ω ↦ splittingPredictionSet V f (fun r ↦ Zcalib1 r ω) (fun i ↦ Zcalib2 i ω)
        (fun r ↦ (Ztest r ω).1) α ℓ) α j := by
  have hMeasV' : Measurable (Function.uncurry fun (x' : 𝒳 × (Fin n₁ → 𝒳 × 𝒴)) y ↦ V x'.1 y) :=
    hMeasV.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hJomi := (hasStrongSelectionCoverage_univ_iff _ _ _ _ _ _).mp
    (jomi_hasStrongSelectionCoverage hMeasV' (fun _ _ _ ↦ rfl)
      (measurable_liftSplitSelection hMeasF)
      Set.univ (measurable_liftSplitSample hMeasC1 hMeasC2)
      (measurable_liftSplitSample hMeasC1 hMeasT) j
      (isCondExchangeableAt_liftSplitSample hMeasC1 hMeasC2 hMeasT hExch) hα₀ hα₁)
  have hShatEq : (fun ω ↦ liftSplitSelection f (fun i ↦ liftSplitSample Zcalib1 Zcalib2 i ω)
      (fun ℓ ↦ (liftSplitSample Zcalib1 Ztest ℓ ω).1)) = fun ω ↦ splittingSelection f
      (fun r ↦ Zcalib1 r ω) (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ (Ztest ℓ ω).1) := funext fun ω ↦ by
    ext ℓ; rw [liftSplitSelection, Finset.mem_filter, mem_splittingSelection_iff]
    simp [liftSplitSample]
  have hCeq : (fun ℓ ω ↦ jomiPredictionSet (fun (x' : 𝒳 × (Fin n₁ → 𝒳 × 𝒴)) y ↦ V x'.1 y)
      (liftSplitSelection f) Set.univ (fun i ↦ liftSplitSample Zcalib1 Zcalib2 i ω)
      (fun r ↦ (liftSplitSample Zcalib1 Ztest r ω).1) α ℓ) = fun ℓ ω ↦ splittingPredictionSet V f
      (fun r ↦ Zcalib1 r ω) (fun i ↦ Zcalib2 i ω) (fun r ↦ (Ztest r ω).1) α ℓ := by
    funext ℓ ω; ext y; simp only [mem_jomiPredictionSet_iff, mem_splittingPredictionSet_iff]
    rw [show refSet (liftSplitSelection f) Set.univ (fun i ↦ liftSplitSample Zcalib1 Zcalib2 i ω)
      (fun r ↦ (liftSplitSample Zcalib1 Ztest r ω).1) ℓ y =
      splittingRefSet f (fun r ↦ Zcalib1 r ω) (fun i ↦ Zcalib2 i ω) by
      ext i; simp [mem_refSet_iff, swapSelection_def, liftSplitSelection, liftSplitSample,
        mem_splittingRefSet_iff]]; rfl
  simpa only [hShatEq, show (fun ℓ ω ↦ (liftSplitSample Zcalib1 Ztest ℓ ω).2) =
    fun ℓ ω ↦ (Ztest ℓ ω).2 from rfl, hCeq] using hJomi

/-- **Proposition 8 (weak selection-conditional coverage, jointly exchangeable sample)**
(`appendix.tex:2704-2716`). -/
theorem splitting_hasWeakSelectionCoverage_of_exchangeable {μ : Measure Ω} [IsFiniteMeasure μ]
    {V : 𝒳 → 𝒴 → ℝ} (hMeasV : Measurable (Function.uncurry V)) {f : (Fin n₁ → 𝒳 × 𝒴) → 𝒳 → Bool}
    (hMeasF : Measurable (Function.uncurry f)) {Zcalib1 : Fin n₁ → Ω → 𝒳 × 𝒴}
    {Zcalib2 : Fin n₂ → Ω → 𝒳 × 𝒴} {Ztest : Fin m → Ω → 𝒳 × 𝒴}
    (hMeasC1 : ∀ r, Measurable (Zcalib1 r)) (hMeasC2 : ∀ i, Measurable (Zcalib2 i))
    (hMeasT : ∀ ℓ, Measurable (Ztest ℓ)) (j : Fin m)
    (hExch : TauCeti.Probability.ExchangeableFamily μ (Sum.elim Zcalib1 (Sum.elim Zcalib2 Ztest)))
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    HasWeakSelectionCoverage μ (fun ω ↦ splittingSelection f (fun r ↦ Zcalib1 r ω)
        (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) (fun ℓ ω ↦ (Ztest ℓ ω).2)
      (fun ℓ ω ↦ splittingPredictionSet V f (fun r ↦ Zcalib1 r ω) (fun i ↦ Zcalib2 i ω)
        (fun r ↦ (Ztest r ω).1) α ℓ) α j :=
  splitting_hasWeakSelectionCoverage_givenSplit hMeasV hMeasF hMeasC1 hMeasC2 hMeasT j
    (IsCondExchangeableGivenSplitAt.of_exchangeableFamily (fun r ↦ (hMeasC1 r).aemeasurable)
      (fun i ↦ (hMeasC2 i).aemeasurable) (fun ℓ ↦ (hMeasT ℓ).aemeasurable) hExch j) hα₀ hα₁

end RandomSplitExchangeable

/-! ### Non-degenerate joint-hypothesis witness -/

section Witness

private lemma uniformZeroOne_Ioc_ne_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Ioc a b) ≠ 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply, show Set.Ioc a b ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc a b
    by ext x; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨ha.trans_lt h.1, h.2.trans hb⟩⟩⟩,
    Real.volume_Ioc]
  norm_num; exact hab

/-- **Non-degenerate joint-hypothesis witness for Proposition 8** (`n₁ = 1, n₂ = 2, m = 2` on
i.i.d. `Uniform(0, 1)` data). -/
theorem exists_splitting_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Zcalib1 : Fin 1 → Ω → ℝ × ℝ) (Zcalib2 : Fin 2 → Ω → ℝ × ℝ)
      (Ztest : Fin 2 → Ω → ℝ × ℝ) (V : ℝ → ℝ → ℝ) (f : (Fin 1 → ℝ × ℝ) → ℝ → Bool) (α : ℝ),
      0 ≤ α ∧ α < 1 ∧ (∀ r, Measurable (Zcalib1 r)) ∧ (∀ i, Measurable (Zcalib2 i)) ∧
      (∀ ℓ, Measurable (Ztest ℓ)) ∧ Measurable (Function.uncurry V) ∧
      Measurable (Function.uncurry f) ∧
      TauCeti.Probability.ExchangeableFamily μ (Sum.elim Zcalib1 (Sum.elim Zcalib2 Ztest)) ∧
      μ (selectionEvent (fun ω ↦ splittingSelection f (fun r ↦ Zcalib1 r ω)
        (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) 0) ≠ 0 ∧
      (∃ ω : Ω, (0 : Fin 2) ∈ splittingSelection f (fun r ↦ Zcalib1 r ω) (fun i ↦ Zcalib2 i ω)
        (fun ℓ ↦ (Ztest ℓ ω).1) ∧ 0 < #(splittingRefSet f (fun r ↦ Zcalib1 r ω)
        (fun i ↦ Zcalib2 i ω)) ∧ #(splittingRefSet f (fun r ↦ Zcalib1 r ω)
        (fun i ↦ Zcalib2 i ω)) < 2) ∧
      1 - α ≤ (μ[|selectionEvent (fun ω ↦ splittingSelection f (fun r ↦ Zcalib1 r ω)
        (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) 0]).real
        (coverageEvent (fun ℓ ω ↦ (Ztest ℓ ω).2) (fun ℓ ω ↦ splittingPredictionSet V f
          (fun r ↦ Zcalib1 r ω) (fun i ↦ Zcalib2 i ω) (fun r ↦ (Ztest r ω).1) α ℓ) 0) := by
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let ι := Fin 1 ⊕ Fin 2 ⊕ Fin 2; let Ω := ι → ℝ; let μ : Measure Ω := Measure.infinitePi fun _ ↦ ν
  let Z : ι → Ω → ℝ × ℝ := fun idx ω ↦ (ω idx, ω idx)
  let Zcalib1 : Fin 1 → Ω → ℝ × ℝ := fun r ↦ Z (Sum.inl r)
  let Zcalib2 : Fin 2 → Ω → ℝ × ℝ := fun i ↦ Z (Sum.inr (Sum.inl i))
  let Ztest : Fin 2 → Ω → ℝ × ℝ := fun ℓ ↦ Z (Sum.inr (Sum.inr ℓ))
  let f : (Fin 1 → ℝ × ℝ) → ℝ → Bool := fun dc₁ x ↦ decide ((dc₁ 0).1 < x)
  have hZ : ∀ idx, Measurable (Z idx) := fun idx ↦ (measurable_pi_apply idx).prodMk (by fun_prop)
  have hMeasF : Measurable (Function.uncurry f) := measurable_to_countable' fun b ↦ by
    have hlt : MeasurableSet {p : (Fin 1 → ℝ × ℝ) × ℝ | (p.1 0).1 < p.2} := measurableSet_lt
      (measurable_fst.comp ((measurable_pi_apply 0).comp measurable_fst)) measurable_snd
    cases b
    · convert hlt.compl using 1; ext p; simp [Function.uncurry, f, not_lt]
    · convert hlt using 1; ext p; simp [Function.uncurry, f]
  have hExchAll :
      TauCeti.Probability.ExchangeableFamily μ (Sum.elim Zcalib1 (Sum.elim Zcalib2 Ztest)) := by
    rw [show Sum.elim Zcalib1 (Sum.elim Zcalib2 Ztest) = Z by
      funext idx ω; rcases idx with r | i | ℓ <;> rfl]
    exact (TauCeti.Probability.MixedIID.of_iIndepFun_identDistrib_at (Sum.inl 0)
      ((TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ ν).comp
        (fun _ (x : ℝ) ↦ (x, x)) (fun _ ↦ measurable_id.prodMk measurable_id))
      fun idx ↦ (Measure.identDistrib_eval_infinitePi ν idx (Sum.inl 0)).comp
        (measurable_id.prodMk measurable_id)).exchangeableFamily
  let box : ι → Set ℝ := fun idx ↦ match idx with
    | Sum.inl _ => Set.Ioc 0 (1 / 2) | Sum.inr (Sum.inr 0) => Set.Ioc (1 / 2) 1
    | _ => Set.Ioc 0 1
  have hbox_ne : μ (Set.univ.pi box) ≠ 0 := by
    dsimp only [μ]; rw [Measure.infinitePi_eq_pi, Measure.pi_pi, Finset.prod_ne_zero_iff]
    rintro (r | i | ℓ) _
    · exact uniformZeroOne_Ioc_ne_zero (by norm_num) (by norm_num) (by norm_num)
    · exact uniformZeroOne_Ioc_ne_zero (by norm_num) (by norm_num) (by norm_num)
    · fin_cases ℓ <;> exact uniformZeroOne_Ioc_ne_zero (by norm_num) (by norm_num) (by norm_num)
  have hSel0 : μ (selectionEvent (fun ω ↦ splittingSelection f (fun r ↦ Zcalib1 r ω)
      (fun i ↦ Zcalib2 i ω) (fun ℓ ↦ (Ztest ℓ ω).1)) 0) ≠ 0 := fun h ↦ hbox_ne (measure_mono_null
    (fun ω hω ↦ by
      rw [mem_selectionEvent_iff, mem_splittingSelection_iff]
      simp only [f, Zcalib1, Ztest, Z, decide_eq_true_eq]
      linarith [(hω (Sum.inl 0) (Set.mem_univ _)).2, (hω (Sum.inr (Sum.inr 0)) (Set.mem_univ _)).1])
    h)
  let ω₀ : Ω := fun idx ↦ match idx with
    | Sum.inl _ => 3 / 8 | Sum.inr (Sum.inl 0) => 3 / 4 | Sum.inr (Sum.inl 1) => 1 / 8
    | Sum.inr (Sum.inr 0) => 3 / 4 | Sum.inr (Sum.inr 1) => 1 / 2
  have hSelω₀ : (0 : Fin 2) ∈ splittingSelection f (fun r ↦ Zcalib1 r ω₀) (fun i ↦ Zcalib2 i ω₀)
      (fun ℓ ↦ (Ztest ℓ ω₀).1) := by
    rw [mem_splittingSelection_iff]; norm_num [f, Zcalib1, Ztest, Z, ω₀]
  have hRefω₀ : splittingRefSet f (fun r ↦ Zcalib1 r ω₀) (fun i ↦ Zcalib2 i ω₀) = {0} := by
    ext i; rw [mem_splittingRefSet_iff]; fin_cases i <;> norm_num [f, Zcalib1, Zcalib2, Z, ω₀]
  exact ⟨Ω, inferInstance, μ, inferInstance, Zcalib1, Zcalib2, Ztest, (fun _ y ↦ y), f,
    (1 / 2 : ℝ), by norm_num, by norm_num, fun r ↦ hZ _, fun i ↦ hZ _, fun ℓ ↦ hZ _,
    measurable_snd, hMeasF, hExchAll, hSel0, ⟨ω₀, hSelω₀, by simp [hRefω₀]⟩,
    splitting_hasWeakSelectionCoverage_of_exchangeable measurable_snd hMeasF
      (fun r ↦ hZ _) (fun i ↦ hZ _) (fun ℓ ↦ hZ _) 0 hExchAll (by norm_num) (by norm_num) hSel0⟩

end Witness

end Papers.arxiv_2403_03868
