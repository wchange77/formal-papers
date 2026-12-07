module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berkay Anahtarci, "NL-PAC: Specification
   Ambiguity and Certified Minimax Risk Floors in LLM-Mediated Supervision", arXiv:2607.08961
   (v1), https://arxiv.org/abs/2607.08961v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2607_08961.MinimaxDefs

import Mathlib.Probability.Independence.Basic

/-!
# Admissible Multiplicity, Uniform Strategy, and Hoeffding Concentration for NL-PAC

This module provides the admissible-multiplicity functional, uniform admissible strategy, and
reusable bounded i.i.d. Hoeffding concentration APIs underlying Sections 3.2, 3.3, and 4 of
NL-PAC:

1. **Admissible multiplicity and uniform admissible strategy**:
   - `repairedAdmissibleSet` ($\bar A_\tau(x)$), `admissibleMultiplicity` ($k(x)$),
     `multiplicityScore` ($\phi(A)$), `exactBlindValue` ($V^\star_\tau$), and
     `uniformAdmissibleKernel` ($x \mapsto \mathrm{Uniform}(\bar A_\tau(x))$).
2. **Reusable bounded i.i.d. Hoeffding concentration**:
   - `hoeffdingRadius` ($\varepsilon_N = \sqrt{\log(2/\delta)/(2N)}$), `empMean`, and one- and
     two-sided i.i.d. Hoeffding tail bounds on $[0, b]$ built from Mathlib's `HasSubgaussianMGF`.

## Main declarations

- `Papers.arxiv_2607_08961.repairedAdmissibleSet`,
  `Papers.arxiv_2607_08961.admissibleMultiplicity`,
  `Papers.arxiv_2607_08961.multiplicityScore`,
  `Papers.arxiv_2607_08961.exactBlindValue`,
  `Papers.arxiv_2607_08961.uniformAdmissibleKernel`,
  `Papers.arxiv_2607_08961.classifierKernelRisk_uniformAdmissibleKernel_eq`: admissible
  multiplicity functional and uniform admissible randomized classifier.
- `Papers.arxiv_2607_08961.hoeffdingRadius`,
  `Papers.arxiv_2607_08961.empMean`,
  `Papers.arxiv_2607_08961.iid_hoeffding_upper_mem_Icc`,
  `Papers.arxiv_2607_08961.iid_hoeffding_abs_le_radius`,
  `Papers.arxiv_2607_08961.iid_hoeffding_one_sided_fail_le`: i.i.d. Hoeffding bounds on $[0, b]$.

## Source correspondence

Corresponds to Section 3.2, Section 4.1, and Section 4.5 of `arXiv:2607.08961v1`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_08961

private lemma probReal_le_one_mult {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {s : Set α} :
    μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

/-! ### Admissible-multiplicity functional and uniform admissible strategy -/

section ExactBlindCarriers

/-- Repaired admissible set $\bar A_\tau(x)$: equals $A_\tau(x)$ when nonempty, and $\{y_0\}$
when $A_\tau(x) = \emptyset$. -/
noncomputable def repairedAdmissibleSet {X Y : Type*} [Fintype Y]
    (y₀ : Y) (π : Y → X → ℝ) (τ : ℝ) (x : X) : Finset Y :=
  if (admissibleSet π τ x).Nonempty then admissibleSet π τ x else {y₀}

/-- Definitional unfolding of `repairedAdmissibleSet`. -/
lemma repairedAdmissibleSet_def {X Y : Type*} [Fintype Y]
    (y₀ : Y) (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    repairedAdmissibleSet y₀ π τ x =
      if (admissibleSet π τ x).Nonempty then admissibleSet π τ x else {y₀} := by
  unfold repairedAdmissibleSet; rfl

/-- `repairedAdmissibleSet` is nonempty at every input $x$. -/
lemma repairedAdmissibleSet_nonempty {X Y : Type*} [Fintype Y]
    (y₀ : Y) (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    (repairedAdmissibleSet y₀ π τ x).Nonempty := by
  rw [repairedAdmissibleSet_def]
  split_ifs with h
  · exact h
  · exact Finset.singleton_nonempty y₀

/-- Admissible multiplicity $k(x) := |\bar A_\tau(x)| = \max\{|A_\tau(x)|, 1\}$. -/
noncomputable def admissibleMultiplicity {X Y : Type*} [Fintype Y]
    (π : Y → X → ℝ) (τ : ℝ) (x : X) : ℕ :=
  max (admissibleSet π τ x).card 1

/-- Definitional unfolding of `admissibleMultiplicity`. -/
lemma admissibleMultiplicity_def {X Y : Type*} [Fintype Y]
    (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    admissibleMultiplicity π τ x = max (admissibleSet π τ x).card 1 := by
  unfold admissibleMultiplicity; rfl

/-- Cardinality of `repairedAdmissibleSet` equals `admissibleMultiplicity`, independently of the
default label $y_0$. -/
@[simp, grind =]
lemma card_repairedAdmissibleSet {X Y : Type*} [Fintype Y]
    (y₀ : Y) (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    (repairedAdmissibleSet y₀ π τ x).card = admissibleMultiplicity π τ x := by
  rw [repairedAdmissibleSet_def, admissibleMultiplicity_def]
  split_ifs with h
  · exact (max_eq_left h.card_pos).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Finset.card_singleton]
    rfl

/-- Admissible multiplicity is always at least $1$. -/
lemma one_le_admissibleMultiplicity {X Y : Type*} [Fintype Y]
    (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    1 ≤ admissibleMultiplicity π τ x := by
  rw [admissibleMultiplicity_def]
  exact le_max_right _ _

/-- Admissible multiplicity is at most $|\mathcal{Y}|$ when $\mathcal{Y}$ is nonempty. -/
lemma admissibleMultiplicity_le_card {X Y : Type*} [Fintype Y] [Nonempty Y]
    (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    admissibleMultiplicity π τ x ≤ Fintype.card Y := by
  rw [admissibleMultiplicity_def]
  exact max_le (Finset.card_le_univ _) Fintype.card_pos

/-- Per-set non-modal multiplicity score $\phi(A) := 1 - 1/|A|$ for $A \neq \emptyset$ and
$\phi(\emptyset) := 0$. -/
noncomputable def multiplicityScore {Y : Type*} (A : Finset Y) : ℝ :=
  if A.Nonempty then 1 - 1 / (A.card : ℝ) else 0

/-- Definitional unfolding of `multiplicityScore`. -/
lemma multiplicityScore_def {Y : Type*} (A : Finset Y) :
    multiplicityScore A = if A.Nonempty then 1 - 1 / (A.card : ℝ) else 0 := by
  unfold multiplicityScore; rfl

/-- `multiplicityScore` on the empty set is $0$. -/
@[simp, grind =]
lemma multiplicityScore_empty {Y : Type*} : multiplicityScore (∅ : Finset Y) = 0 := by
  simp [multiplicityScore_def]

/-- Pointwise identity $1 - 1/k(x) = \phi(A_\tau(x))$ at every input $x$. -/
lemma one_sub_inv_admissibleMultiplicity_eq {X Y : Type*} [Fintype Y]
    (π : Y → X → ℝ) (τ : ℝ) (x : X) :
    1 - 1 / (admissibleMultiplicity π τ x : ℝ) = multiplicityScore (admissibleSet π τ x) := by
  rw [admissibleMultiplicity_def, multiplicityScore_def]
  split_ifs with h
  · rw [max_eq_left h.card_pos]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    norm_num

/-- `multiplicityScore` lies in $[0, 1 - 1/|\mathcal{Y}|]$ for every subset $A \subseteq
\mathcal{Y}$ when $\mathcal{Y}$ is nonempty. -/
lemma multiplicityScore_mem_Icc {Y : Type*} [Fintype Y] [Nonempty Y] (A : Finset Y) :
    multiplicityScore A ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card Y : ℝ)) := by
  rw [multiplicityScore_def]
  have hC : (1 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h.card_pos
    have hle : (A.card : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast Finset.card_le_univ A
    refine ⟨sub_nonneg.mpr (div_le_one_of_le₀ h1 (by positivity)), ?_⟩
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hle) 1
  · exact ⟨le_rfl, sub_nonneg.mpr (div_le_one_of_le₀ hC (by positivity))⟩

/-- Measurability of $x \mapsto \phi(A_\tau(x))$ under `IsAdmissibilityMeasurable π`. -/
lemma measurable_multiplicityScore_admissibleSet {X Y : Type*}
    [MeasurableSpace X] [Fintype Y]
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) :
    Measurable (fun x : X ↦ multiplicityScore (admissibleSet π τ x)) := by
  classical
  have heq : (fun x : X ↦ multiplicityScore (admissibleSet π τ x)) =
      fun x ↦ ∑ A : Finset Y,
        {x' : X | admissibleSet π τ x' = A}.indicator (fun _ ↦ multiplicityScore A) x := by
    ext x
    rw [Finset.sum_eq_single (admissibleSet π τ x)]
    · simp
    · intro A _ hA
      have hn : x ∉ {x' : X | admissibleSet π τ x' = A} := fun hx ↦ hA hx.symm
      exact Set.indicator_of_notMem hn _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun A _ ↦
    measurable_const.indicator (measurableSet_admissibleSet_prop hπ τ fun B ↦ B = A)

/-- Expected non-modal admissible mass $V^\star_\tau := \mathbb{E}_{x \sim P}[1 - 1/k(x)]$. -/
noncomputable def exactBlindValue {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) : ℝ :=
  ∫ x, (1 - 1 / (admissibleMultiplicity π τ x : ℝ)) ∂P

/-- Definitional unfolding of `exactBlindValue`. -/
lemma exactBlindValue_def {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) :
    exactBlindValue P π τ = ∫ x, (1 - 1 / (admissibleMultiplicity π τ x : ℝ)) ∂P := by
  unfold exactBlindValue; rfl

/-- `exactBlindValue` equals the expectation of `multiplicityScore (admissibleSet π τ x)`. -/
lemma exactBlindValue_eq_integral_multiplicityScore {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) :
    exactBlindValue P π τ = ∫ x, multiplicityScore (admissibleSet π τ x) ∂P := by
  rw [exactBlindValue_def]
  simp_rw [one_sub_inv_admissibleMultiplicity_eq]

/-- `exactBlindValue` is nonnegative. -/
lemma exactBlindValue_nonneg {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (P : Measure X) (π : Y → X → ℝ) (τ : ℝ) :
    0 ≤ exactBlindValue P π τ := by
  rw [exactBlindValue_def]
  refine integral_nonneg fun x ↦ ?_
  have h1 : (1 : ℝ) ≤ (admissibleMultiplicity π τ x : ℝ) := by
    exact_mod_cast one_le_admissibleMultiplicity π τ x
  exact sub_nonneg.mpr (div_le_one_of_le₀ h1 (by positivity))

/-- Uniform probability measure on a nonempty finite label set $A$ (defaulting to $\delta_{y_0}$ if
$A = \emptyset$). -/
noncomputable def uniformFinsetMeasure {Y : Type*} [MeasurableSpace Y]
    (y₀ : Y) (A : Finset Y) : Measure Y :=
  if A.Nonempty then
    ∑ y ∈ A, ((A.card : ℝ≥0∞)⁻¹) • Measure.dirac y
  else
    Measure.dirac y₀

instance instIsProbabilityMeasureUniformFinsetMeasure {Y : Type*} [MeasurableSpace Y]
    (y₀ : Y) (A : Finset Y) : IsProbabilityMeasure (uniformFinsetMeasure y₀ A) where
  measure_univ := by
    unfold uniformFinsetMeasure
    split_ifs with h
    · simp only [sum_apply, smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, Finset.sum_const,
        nsmul_eq_mul]
      have h0 : (A.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
      exact ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top A.card)
    · simp

/-- Error probability of `uniformFinsetMeasure` on a nonempty finite set $A$ against a label $y$. -/
lemma uniformFinsetMeasure_real_ne {Y : Type*} [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (y₀ : Y) {A : Finset Y} (hA : A.Nonempty) (y : Y) :
    (uniformFinsetMeasure y₀ A).real {y' : Y | y' ≠ y} =
      @ite ℝ (y ∈ A) (Classical.propDecidable (y ∈ A)) (1 - 1 / (A.card : ℝ)) 1 := by
  classical
  have hprob : IsProbabilityMeasure (uniformFinsetMeasure y₀ A) := inferInstance
  have hcompl : (uniformFinsetMeasure y₀ A).real {y' : Y | y' ≠ y} =
      1 - (uniformFinsetMeasure y₀ A).real {y} := by
    have hadd := measureReal_add_measureReal_compl (MeasurableSet.singleton y)
      (μ := uniformFinsetMeasure y₀ A)
    rw [probReal_univ] at hadd
    have hc : ({y} : Set Y)ᶜ = {y' : Y | y' ≠ y} := rfl
    rw [hc] at hadd
    linarith
  rw [hcompl]
  have hsing : (uniformFinsetMeasure y₀ A) {y} =
      if y ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0 := by
    unfold uniformFinsetMeasure
    rw [ite_eq_left hA]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    by_cases hy : y ∈ A
    · rw [ite_eq_left hy, Finset.sum_eq_single y]
      · simp
      · intro b _ hby
        have hnot : b ∉ ({y} : Set Y) := by simp [hby]
        simp [Measure.dirac_apply' b (MeasurableSet.singleton y), Set.indicator_of_notMem hnot]
      · intro hnot
        exact absurd hy hnot
    · rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hby : b ≠ y := fun heq ↦ hy (heq ▸ hb)
      have hnot : b ∉ ({y} : Set Y) := by simp [hby]
      simp [Measure.dirac_apply' b (MeasurableSet.singleton y), Set.indicator_of_notMem hnot]
  rw [Measure.real_def, hsing]
  by_cases hy : y ∈ A
  · simp [hy, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  · simp [hy]

/-- Measurable Markov kernel $x \mapsto \mathrm{Uniform}(\bar A_\tau(x))$ implementing the uniform
admissible randomized strategy. -/
noncomputable def uniformAdmissibleKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (y₀ : Y) {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) : Kernel X Y where
  toFun x := uniformFinsetMeasure y₀ (repairedAdmissibleSet y₀ π τ x)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have heq : (fun x : X ↦ uniformFinsetMeasure y₀ (repairedAdmissibleSet y₀ π τ x) s) =
        fun x ↦ ∑ A : Finset Y,
          {x' : X | admissibleSet π τ x' = A}.indicator
            (fun _ ↦ uniformFinsetMeasure y₀ (if A.Nonempty then A else {y₀}) s) x := by
      ext x
      rw [Finset.sum_eq_single (admissibleSet π τ x)]
      · simp [repairedAdmissibleSet_def]
      · intro A _ hA
        have hn : x ∉ {x' : X | admissibleSet π τ x' = A} := fun hx ↦ hA hx.symm
        exact Set.indicator_of_notMem hn _
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun A _ ↦
      measurable_const.indicator (measurableSet_admissibleSet_prop hπ τ fun B ↦ B = A)

instance instIsMarkovKernelUniformAdmissibleKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype Y]
    (y₀ : Y) {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ) :
    IsMarkovKernel (uniformAdmissibleKernel y₀ hπ τ) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (uniformFinsetMeasure y₀ (repairedAdmissibleSet y₀ π τ x))
    infer_instance

/-- Against every core selection $f \in \mathsf{Sel}_\tau$, `uniformAdmissibleKernel` achieves exact
expected risk $V^\star_\tau$. -/
theorem classifierKernelRisk_uniformAdmissibleKernel_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y]
    (P : Measure X) (y₀ : Y)
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ)
    {f : X → Y} (hf : f ∈ admissibleCore P π τ) :
    classifierKernelRisk P (uniformAdmissibleKernel y₀ hπ τ) f = exactBlindValue P π τ := by
  classical
  rw [classifierKernelRisk_def, exactBlindValue_def]
  refine integral_congr_ae ?_
  filter_upwards [(mem_admissibleCore_iff.mp hf).2] with x hx
  have hne : (admissibleSet π τ x).Nonempty := ⟨f x, hx⟩
  unfold uniformAdmissibleKernel
  change (uniformFinsetMeasure y₀ (repairedAdmissibleSet y₀ π τ x)).real {y' : Y | y' ≠ f x} = _
  rw [uniformFinsetMeasure_real_ne y₀ (repairedAdmissibleSet_nonempty y₀ π τ x) (f x)]
  have hmem : f x ∈ repairedAdmissibleSet y₀ π τ x := by
    rw [repairedAdmissibleSet_def, ite_eq_left hne]
    exact hx
  simp [hmem, card_repairedAdmissibleSet]

/-- Against any measurable labeling $f : \mathcal{X} \to \mathcal{Y}$, `uniformAdmissibleKernel`
incurs risk at most $V^\star_\tau + P(f(x) \notin A_\tau(x))$. -/
theorem classifierKernelRisk_uniformAdmissibleKernel_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace Y] [Fintype Y] [Nonempty Y]
    (P : Measure X) [IsProbabilityMeasure P] (y₀ : Y)
    {π : Y → X → ℝ} (hπ : IsAdmissibilityMeasurable π) (τ : ℝ)
    {f : X → Y} (hf : Measurable f) :
    classifierKernelRisk P (uniformAdmissibleKernel y₀ hπ τ) f ≤
      exactBlindValue P π τ + P.real {x : X | f x ∉ admissibleSet π τ x} := by
  classical
  have hN : MeasurableSet {x : X | f x ∉ admissibleSet π τ x} :=
    (measurableSet_mem_admissibleSet_comp hπ τ hf).compl
  let errFun : X → ℝ := fun x ↦ (uniformAdmissibleKernel y₀ hπ τ x).real {y : Y | y ≠ f x}
  have herr_m : Measurable errFun := by
    have heq : errFun = fun x ↦ ∑ y : Y,
        {x' : X | f x' = y}.indicator
          (fun x' ↦ (uniformAdmissibleKernel y₀ hπ τ x').real ({y}ᶜ)) x := by
      ext x
      rw [Finset.sum_eq_single (f x)]
      · have hm : x ∈ {x' : X | f x' = f x} := rfl
        rw [Set.indicator_of_mem hm]; rfl
      · intro y _ hy
        exact Set.indicator_of_notMem (fun (h : f x = y) ↦ hy h.symm) _
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun y _ ↦
      ((uniformAdmissibleKernel y₀ hπ τ).measurable_coe
        (MeasurableSet.singleton y).compl).ennreal_toReal.indicator
          (hf (MeasurableSet.singleton y))
  have hintL : Integrable errFun P := by
    refine Integrable.of_bound herr_m.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact probReal_le_one_mult
  have hintV : Integrable (fun x : X ↦ 1 - 1 / (admissibleMultiplicity π τ x : ℝ)) P := by
    simp_rw [one_sub_inv_admissibleMultiplicity_eq]
    refine Integrable.of_bound
      (measurable_multiplicityScore_admissibleSet hπ τ).aestronglyMeasurable 1 ?_
    filter_upwards with x
    have hm := multiplicityScore_mem_Icc (admissibleSet π τ x)
    rw [Real.norm_of_nonneg hm.1]
    linarith [hm.2, show (0 : ℝ) ≤ 1 / (Fintype.card Y : ℝ) by positivity]
  have hintN : Integrable ({x : X | f x ∉ admissibleSet π τ x}.indicator (1 : X → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hN
  rw [classifierKernelRisk_def, exactBlindValue_def, ← integral_indicator_one hN,
    ← integral_add hintV hintN]
  refine integral_mono hintL (hintV.add hintN) fun x ↦ ?_
  dsimp only [Pi.add_apply]
  unfold uniformAdmissibleKernel
  change (uniformFinsetMeasure y₀ (repairedAdmissibleSet y₀ π τ x)).real {y : Y | y ≠ f x} ≤ _
  rw [uniformFinsetMeasure_real_ne y₀ (repairedAdmissibleSet_nonempty y₀ π τ x) (f x)]
  by_cases hx : f x ∈ admissibleSet π τ x
  · have hne : (admissibleSet π τ x).Nonempty := ⟨f x, hx⟩
    have hmem : f x ∈ repairedAdmissibleSet y₀ π τ x := by
      rw [repairedAdmissibleSet_def, ite_eq_left hne]; exact hx
    have hn : x ∉ {x' : X | f x' ∉ admissibleSet π τ x'} := fun hnot ↦ hnot hx
    rw [ite_eq_left hmem, card_repairedAdmissibleSet, Set.indicator_of_notMem hn]
    linarith
  · have hm : x ∈ {x' : X | f x' ∉ admissibleSet π τ x'} := hx
    rw [Set.indicator_of_mem hm, Pi.one_apply, card_repairedAdmissibleSet]
    have hnonneg : 0 ≤ 1 - 1 / (admissibleMultiplicity π τ x : ℝ) := by
      rw [one_sub_inv_admissibleMultiplicity_eq]
      exact (multiplicityScore_mem_Icc (admissibleSet π τ x)).1
    split_ifs <;> linarith

end ExactBlindCarriers

/-! ### Reusable bounded i.i.d. Hoeffding concentration bounds -/

section HoeffdingAPI

/-- Two-sided Hoeffding sampling radius $\varepsilon_N := \sqrt{\frac{\log(2/\delta)}{2N}}$. -/
noncomputable def hoeffdingRadius (δ : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ)))

/-- Definitional unfolding of `hoeffdingRadius`. -/
lemma hoeffdingRadius_def (δ : ℝ) (N : ℕ) :
    hoeffdingRadius δ N = Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ))) := by
  unfold hoeffdingRadius; rfl

/-- `hoeffdingRadius` is nonnegative. -/
lemma hoeffdingRadius_nonneg (δ : ℝ) (N : ℕ) : 0 ≤ hoeffdingRadius δ N := by
  rw [hoeffdingRadius_def]
  exact Real.sqrt_nonneg _

/-- Identity $\exp(-2 N \varepsilon_N^2) = \delta / 2$ for $\delta \in (0, 1]$ and $N \ge 1$. -/
lemma exp_neg_two_mul_sq_hoeffdingRadius {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    Real.exp (-2 * (N : ℝ) * (hoeffdingRadius δ N) ^ 2) = δ / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2δ : 1 ≤ 2 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  have hlog : 0 ≤ Real.log (2 / δ) / (2 * (N : ℝ)) :=
    div_nonneg (Real.log_nonneg h2δ) (by positivity)
  rw [hoeffdingRadius_def, Real.sq_sqrt hlog]
  have hsimpl : -2 * (N : ℝ) * (Real.log (2 / δ) / (2 * (N : ℝ))) = -Real.log (2 / δ) := by
    field_simp [hNpos.ne']
  rw [hsimpl, Real.exp_neg, Real.exp_log (by positivity), inv_div]

/-- Empirical mean $\frac{1}{N} \sum_{i=1}^N g(z_i)$ over an $N$-sample $z : \mathrm{Fin}\, N \to
\alpha$. -/
noncomputable def empMean {α : Type*} {N : ℕ} (g : α → ℝ) (z : Fin N → α) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, g (z i)

/-- Definitional unfolding of `empMean`. -/
lemma empMean_def {α : Type*} {N : ℕ} (g : α → ℝ) (z : Fin N → α) :
    empMean g z = (1 / (N : ℝ)) * ∑ i : Fin N, g (z i) := by
  unfold empMean; rfl

/-- Measurability of `empMean g` when $g$ is measurable. -/
lemma measurable_empMean {α : Type*} [MeasurableSpace α] {N : ℕ}
    {g : α → ℝ} (hg : Measurable g) :
    Measurable (empMean (N := N) g) := by
  unfold empMean
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    hg.comp (measurable_pi_apply i))

/-- Upper i.i.d. Hoeffding tail bound for $[0, b]$-valued observables ($b > 0$):
$\Pr[\widehat g - \mathbb{E}g \ge b t] \le \exp(-2 N t^2)$. -/
theorem iid_hoeffding_upper_mem_Icc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {b : ℝ} (hb_pos : 0 < b) {t : ℝ} (ht : 0 ≤ t)
    {g : α → ℝ} (hg : Measurable g) (hgb : ∀ x, g x ∈ Set.Icc 0 b) :
    (Measure.pi fun _ : Fin N ↦ μ).real {z : Fin N → α | ∫ x, g x ∂μ + b * t ≤ empMean g z} ≤
      Real.exp (-2 * (N : ℝ) * t ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hb0 : 0 ≤ b := hb_pos.le
  let c : ℝ≥0 := (‖b - (0 : ℝ)‖₊ / 2) ^ 2
  have hsub1 : HasSubgaussianMGF (fun x ↦ g x - ∫ x', g x' ∂μ) c μ :=
    hasSubgaussianMGF_of_mem_Icc hg.aemeasurable (ae_of_all μ hgb)
  let X : Fin N → (Fin N → α) → ℝ := fun i z ↦ g (z i) - ∫ x', g x' ∂μ
  have hindep : iIndepFun X (Measure.pi fun _ : Fin N ↦ μ) :=
    iIndepFun_pi fun _ ↦ (hg.sub_const _).aemeasurable
  have hsubi : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasSubgaussianMGF (X i) c (Measure.pi fun _ : Fin N ↦ μ) := by
    intro i _
    have hmap := (measurePreserving_eval (fun _ : Fin N ↦ μ) i).map_eq
    exact HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable (by rwa [hmap])
  have hε : 0 ≤ (N : ℝ) * b * t := by positivity
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubi hε
  have hset : {z : Fin N → α | ∫ x, g x ∂μ + b * t ≤ empMean g z} =
      {z : Fin N → α | (N : ℝ) * b * t ≤ ∑ i ∈ Finset.univ, X i z} := by
    ext z
    simp only [mem_ofPred_eq, empMean_def, X, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor <;> intro h
    · have hm := mul_le_mul_of_nonneg_left h hNpos.le
      field_simp [hNpos.ne'] at hm ⊢
      linarith
    · rw [one_div, le_inv_mul_iff₀ hNpos]
      linarith
  have hc_val : (c : ℝ) = b ^ 2 / 4 := by
    change ((‖b - (0 : ℝ)‖₊ / 2 : ℝ≥0) ^ 2 : ℝ) = b ^ 2 / 4
    push_cast
    rw [sub_zero, Real.norm_of_nonneg hb0]
    ring
  have hexp : -((N : ℝ) * b * t) ^ 2 / (2 * ↑(∑ _i ∈ (Finset.univ : Finset (Fin N)), c)) =
      -2 * (N : ℝ) * t ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, hc_val]
    field_simp [hb_pos.ne']
    ring
  rw [hset, ← hexp]
  exact htail

/-- Strict upper i.i.d. Hoeffding tail bound for $[0, b]$-valued observables ($b \ge 0$):
$\Pr[\widehat g - \mathbb{E}g > b t] \le \exp(-2 N t^2)$. -/
theorem iid_hoeffding_upper_lt_mem_Icc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {b : ℝ} (hb0 : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t)
    {g : α → ℝ} (hg : Measurable g) (hgb : ∀ x, g x ∈ Set.Icc 0 b) :
    (Measure.pi fun _ : Fin N ↦ μ).real {z : Fin N → α | ∫ x, g x ∂μ + b * t < empMean g z} ≤
      Real.exp (-2 * (N : ℝ) * t ^ 2) := by
  by_cases hb_pos : 0 < b
  · have hsub : {z : Fin N → α | ∫ x, g x ∂μ + b * t < empMean g z} ⊆
        {z : Fin N → α | ∫ x, g x ∂μ + b * t ≤ empMean g z} :=
      fun _ hz ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hz))
    exact (measureReal_mono hsub).trans (iid_hoeffding_upper_mem_Icc μ hN hb_pos ht hg hgb)
  · have hb_eq : b = 0 := le_antisymm (not_lt.mp hb_pos) hb0
    subst hb_eq
    have hg0 : g = fun _ ↦ 0 := by
      ext x
      exact le_antisymm (hgb x).2 (hgb x).1
    have hemp : {z : Fin N → α | ∫ x, g x ∂μ + (0 : ℝ) * t < empMean g z} = ∅ := by
      ext z
      simp [hg0, empMean_def]
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le

/-- Strict lower i.i.d. Hoeffding tail bound for $[0, b]$-valued observables ($b \ge 0$):
$\Pr[\mathbb{E}g - \widehat g > b t] \le \exp(-2 N t^2)$. -/
theorem iid_hoeffding_lower_lt_mem_Icc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {b : ℝ} (hb0 : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t)
    {g : α → ℝ} (hg : Measurable g) (hgb : ∀ x, g x ∈ Set.Icc 0 b) :
    (Measure.pi fun _ : Fin N ↦ μ).real {z : Fin N → α | empMean g z < ∫ x, g x ∂μ - b * t} ≤
      Real.exp (-2 * (N : ℝ) * t ^ 2) := by
  let g' : α → ℝ := fun x ↦ b - g x
  have hg'm : Measurable g' := measurable_const.sub hg
  have hg'b : ∀ x, g' x ∈ Set.Icc 0 b := fun x ↦
    ⟨sub_nonneg.mpr (hgb x).2, sub_le_self b (hgb x).1⟩
  have hint_g : Integrable g μ := by
    refine Integrable.of_bound hg.aestronglyMeasurable b ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hgb x).1]
    exact (hgb x).2
  have hint_eq : ∫ x, g' x ∂μ = b - ∫ x, g x ∂μ := by
    change ∫ x, (b - g x) ∂μ = b - ∫ x, g x ∂μ
    rw [integral_sub (integrable_const b) hint_g]
    simp
  have hemp_eq : ∀ z : Fin N → α, empMean g' z = b - empMean g z := by
    intro z
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    simp only [empMean_def, g', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNne]
  have hset : {z : Fin N → α | empMean g z < ∫ x, g x ∂μ - b * t} =
      {z : Fin N → α | ∫ x, g' x ∂μ + b * t < empMean g' z} := by
    ext z
    simp only [mem_ofPred_eq, hint_eq, hemp_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact iid_hoeffding_upper_lt_mem_Icc μ hN hb0 ht hg'm hg'b

/-- Two-sided Hoeffding confidence bound at level $1 - \delta$: for $g : \alpha \to [0, b]$,
$\Pr[|\widehat g - \mathbb{E}g| \le b \varepsilon_N] \ge 1 - \delta$. -/
theorem iid_hoeffding_abs_le_radius {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {b : ℝ} (hb0 : 0 ≤ b) {g : α → ℝ} (hg : Measurable g) (hgb : ∀ x, g x ∈ Set.Icc 0 b) :
    1 - δ ≤ (Measure.pi fun _ : Fin N ↦ μ).real
      {z : Fin N → α | |empMean g z - ∫ x, g x ∂μ| ≤ b * hoeffdingRadius δ N} := by
  let P_N := Measure.pi fun _ : Fin N ↦ μ
  let r := hoeffdingRadius δ N
  have hr : 0 ≤ r := hoeffdingRadius_nonneg δ N
  have hexp : Real.exp (-2 * (N : ℝ) * r ^ 2) = δ / 2 :=
    exp_neg_two_mul_sq_hoeffdingRadius hδ0 hδ1 hN
  let E := {z : Fin N → α | |empMean g z - ∫ x, g x ∂μ| ≤ b * r}
  have hEm : MeasurableSet E := by
    have hnorm : E = {z : Fin N → α | ‖empMean g z - ∫ x, g x ∂μ‖ ≤ b * r} := by
      ext z; simp [E, Real.norm_eq_abs]
    rw [hnorm]
    exact measurableSet_le ((measurable_empMean hg).sub measurable_const).norm measurable_const
  have hcompl_sub : Eᶜ ⊆
      {z : Fin N → α | ∫ x, g x ∂μ + b * r < empMean g z} ∪
        {z : Fin N → α | empMean g z < ∫ x, g x ∂μ - b * r} := by
    intro z hz
    simp only [E, mem_compl_iff, mem_ofPred_eq, not_le] at hz
    simp only [mem_union, mem_ofPred_eq]
    rcases lt_abs.mp hz with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hcompl_le : P_N.real Eᶜ ≤ δ := by
    calc P_N.real Eᶜ
      _ ≤ P_N.real ({z | ∫ x, g x ∂μ + b * r < empMean g z} ∪
            {z | empMean g z < ∫ x, g x ∂μ - b * r}) := measureReal_mono hcompl_sub
      _ ≤ P_N.real {z | ∫ x, g x ∂μ + b * r < empMean g z} +
            P_N.real {z | empMean g z < ∫ x, g x ∂μ - b * r} := measureReal_union_le _ _
      _ ≤ Real.exp (-2 * (N : ℝ) * r ^ 2) + Real.exp (-2 * (N : ℝ) * r ^ 2) :=
          add_le_add (iid_hoeffding_upper_lt_mem_Icc μ hN hb0 hr hg hgb)
            (iid_hoeffding_lower_lt_mem_Icc μ hN hb0 hr hg hgb)
      _ = δ := by rw [hexp]; ring
  have hadd := measureReal_add_measureReal_compl hEm (μ := P_N)
  rw [probReal_univ] at hadd
  linarith

/-- One-sided Hoeffding failure bound at level $\eta \in (0, 1]$: for $g : \alpha \to [0, b]$,
$\Pr[\widehat g - \mathbb{E}g > b \sqrt{\log(1/\eta)/(2N)}] \le \eta$. -/
theorem iid_hoeffding_one_sided_fail_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {b : ℝ} (hb0 : 0 ≤ b) {g : α → ℝ} (hg : Measurable g) (hgb : ∀ x, g x ∈ Set.Icc 0 b) :
    (Measure.pi fun _ : Fin N ↦ μ).real
      {z : Fin N → α | ∫ x, g x ∂μ + b * Real.sqrt (Real.log (1 / η) / (2 * (N : ℝ))) <
        empMean g z} ≤ η := by
  let t := Real.sqrt (Real.log (1 / η) / (2 * (N : ℝ)))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1η : 1 ≤ 1 / η := one_le_one_div hη0 hη1
  have hlog : 0 ≤ Real.log (1 / η) / (2 * (N : ℝ)) :=
    div_nonneg (Real.log_nonneg h1η) (by positivity)
  have hexp : Real.exp (-2 * (N : ℝ) * t ^ 2) = η := by
    dsimp [t]
    rw [Real.sq_sqrt hlog]
    have hsimpl : -2 * (N : ℝ) * (Real.log (1 / η) / (2 * (N : ℝ))) = -Real.log (1 / η) := by
      field_simp [hNpos.ne']
    rw [hsimpl, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  exact (iid_hoeffding_upper_lt_mem_Icc μ hN hb0 (Real.sqrt_nonneg _) hg hgb).trans_eq hexp

end HoeffdingAPI

end Papers.arxiv_2607_08961

end
