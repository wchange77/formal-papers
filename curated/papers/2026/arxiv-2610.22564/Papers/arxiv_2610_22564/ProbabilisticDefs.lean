module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Maria Gottschling, Jakob Gawlikowski,
   Michele Caprio, "Deterministic Bounds on Accuracy and Stability of Metric-Space Regression
   and Classification", arXiv:2610.22564 (v1), https://arxiv.org/abs/2610.22564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_22564.ClassificationDefs

/-!
# Regular Conditional Distributions, Standard Borel Quotients, and Distributional Kernel Size

Formalizes regular conditional distributions and their existence and almost-everywhere uniqueness
on standard Borel spaces, the pseudo-metric separation quotient `\overline{\mathcal{M}}_2 =
\mathcal{M}_2 / {\sim}`, the distributional analogue average kernel size
`\mathrm{Kersize}(\mathcal{D}_\mu, p)`, generalized regression risk and classification accuracy,
conditional mean, bounded target diameter `v_{\max}`, and the ideal two-stage conditional-sampling
design and `U`-statistic estimator under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_22564.IsRegularCondDistrib`,
  `Papers.arxiv_2610_22564.exists_isRegularCondDistrib_and_ae_unique`: regular conditional
  distributions and existence plus `\mathbb{P}_Z`-a.e. uniqueness on standard Borel spaces.
- `Papers.arxiv_2610_22564.QuotientInput`, `Papers.arxiv_2610_22564.quotientInputMap`,
  `Papers.arxiv_2610_22564.quotientInputRV`, `Papers.arxiv_2610_22564.jointLaw`,
  `Papers.arxiv_2610_22564.condTargetKernel`: separation quotient of `\mathcal{M}_2` by zero
  pseudo-distance, quotient random variable `\overline{X} = q(X)`, joint law `\mu`, and regular
  conditional law `\mu_{\bar{x}}`.
- `Papers.arxiv_2610_22564.distKernelESizePow`, `Papers.arxiv_2610_22564.distKernelSize`:
  distributional analogue average kernel size `\mathrm{Kersize}(\mathcal{D}_\mu, p)`.
- `Papers.arxiv_2610_22564.genERisk`, `Papers.arxiv_2610_22564.genRisk`,
  `Papers.arxiv_2610_22564.genAccuracy`: generalized regression risk and classification accuracy.
- `Papers.arxiv_2610_22564.condMean`: measurable conditional mean `m(\bar{x})` on `\mathbb{R}^d`.
- `Papers.arxiv_2610_22564.vEMax`, `Papers.arxiv_2610_22564.vMax`,
  `Papers.arxiv_2610_22564.replicateKernel`, `Papers.arxiv_2610_22564.IsIdealTwoStageSample`,
  `Papers.arxiv_2610_22564.idealKernelEstimatorPow`: bounded target diameter, ideal two-stage
  conditional-sampling kernel and specification, and empirical `U`-statistic estimator
  `\widehat{\kappa}_{K, N_K}^p`.

## Source correspondence

- `arXiv:2610.22564v1`, `arxiv_draft.tex`:
  - Definition `\label{def:regconddist}`: `IsRegularCondDistrib`
  - Theorem `\label{thm:exitsregdist}`: `exists_isRegularCondDistrib_and_ae_unique`
  - Assumption `\label{as:completeY}`: `QuotientInput`, `quotientInputMap`,
    `quotientInputMap_eq_iff`, `measurable_quotientInputMap`
  - Assumption `\label{as:measure}`: `quotientInputRV`, `jointLaw`, `condTargetKernel`
  - Distributional average kernel size, generalized risk, and generalized accuracy:
    `distKernelESizePow`, `distKernelSize`, `genERisk`, `genRisk`, `genAccuracy`
  - Conditional mean (`\label{prop:bayes-kernel-identity}` setup): `condMean`
  - Ideal two-stage conditional-sampling estimator (`\label{thm:convavgalgnon}` setup): `vEMax`,
    `vMax`, `replicateKernel`, `IsIdealTwoStageSample`, `idealKernelEstimatorPow`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22564

open scoped ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Metric Set

/-! ### Regular conditional distributions and existence on standard Borel spaces -/

section RegularCondDistrib

/-- A Markov kernel `K : Kernel S T` is a regular conditional distribution of `Y : Ω → T` given
`Z : Ω → S` under `P` if each `K z` is a probability measure, `z ↦ K z A` is measurable for every
measurable `A ⊆ T`, and `P {ω | Y ω ∈ A ∧ Z ω ∈ B} = ∫⁻ z in B, K z A ∂(P.map Z)` for all
measurable `A ⊆ T` and `B ⊆ S`. -/
def IsRegularCondDistrib {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] (P : Measure Ω) (Z : Ω → S) (Y : Ω → T) (K : Kernel S T) : Prop :=
  IsMarkovKernel K ∧
    ∀ (A : Set T) (B : Set S), MeasurableSet A → MeasurableSet B →
      P {ω | Y ω ∈ A ∧ Z ω ∈ B} = ∫⁻ z in B, K z A ∂(P.map Z)

@[simp]
theorem isRegularCondDistrib_iff {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] {P : Measure Ω} {Z : Ω → S} {Y : Ω → T} {K : Kernel S T} :
    IsRegularCondDistrib P Z Y K ↔
      IsMarkovKernel K ∧
        ∀ (A : Set T) (B : Set S), MeasurableSet A → MeasurableSet B →
          P {ω | Y ω ∈ A ∧ Z ω ∈ B} = ∫⁻ z in B, K z A ∂(P.map Z) := by
  rfl

theorem IsRegularCondDistrib.real_eq {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → S} {Y : Ω → T}
    {K : Kernel S T} (hK : IsRegularCondDistrib P Z Y K) (hZ : Measurable Z)
    {A : Set T} {B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real {ω | Y ω ∈ A ∧ Z ω ∈ B} = ∫ z in B, (K z).real A ∂(P.map Z) := by
  have _ : IsMarkovKernel K := hK.1
  have _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  rw [measureReal_def, hK.2 A B hA hB,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((K.measurable_coe hA).ennreal_toReal.aestronglyMeasurable.restrict)]
  congr 1
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (K z) A)]

private lemma compProd_eq_map_of_isRegularCondDistrib {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → S} {Y : Ω → T} (hZ : Measurable Z) (hY : Measurable Y)
    {K : Kernel S T} (hK : IsRegularCondDistrib P Z Y K) :
    (P.map Z) ⊗ₘ K = P.map fun ω ↦ (Z ω, Y ω) := by
  have _ : IsMarkovKernel K := hK.1
  have _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {B A} hB hA ↦ ?_
  rw [Measure.compProd_apply (hB.prod hA), Measure.map_apply (hZ.prodMk hY) (hB.prod hA)]
  have hpre : (fun ω ↦ (Z ω, Y ω)) ⁻¹' (B ×ˢ A) = {ω | Y ω ∈ A ∧ Z ω ∈ B} := by
    ext ω; simp [and_comm]
  rw [hpre, hK.2 A B hA hB, ← lintegral_indicator hB]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ B
  · have : Prod.mk z ⁻¹' (B ×ˢ A) = A := by ext y; simp [hz]
    simp [hz, this]
  · have : Prod.mk z ⁻¹' (B ×ˢ A) = ∅ := by ext y; simp [hz]
    simp [hz, this]

/-- If `T` is a standard Borel space and `Z : Ω → S`, `Y : Ω → T` are measurable random variables
on a probability space `(Ω, P)`, then a regular conditional distribution of `Y` given `Z` exists
and is unique up to `P.map Z`-almost-everywhere equality. -/
theorem exists_isRegularCondDistrib_and_ae_unique {Ω S T : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T] [StandardBorelSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → S} {Y : Ω → T}
    (hZ : Measurable Z) (hY : Measurable Y) :
    ∃ K : Kernel S T, IsRegularCondDistrib P Z Y K ∧
      ∀ K' : Kernel S T, IsRegularCondDistrib P Z Y K' → K' =ᵐ[P.map Z] K := by
  have hΩ : Nonempty Ω := by
    by_contra! h
    have h1 := IsProbabilityMeasure.measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  have _ : Nonempty T := Nonempty.map Y hΩ
  refine ⟨condDistrib Y Z P, ?_, ?_⟩
  · refine ⟨inferInstance, fun A B hA hB ↦ ?_⟩
    have hcomp := compProd_map_condDistrib (μ := P) hZ.aemeasurable hY.aemeasurable
    have happ : ((P.map Z) ⊗ₘ condDistrib Y Z P) (B ×ˢ A) =
        (P.map fun ω ↦ (Z ω, Y ω)) (B ×ˢ A) :=
      congrArg (fun ν : Measure (S × T) ↦ ν (B ×ˢ A)) hcomp
    rw [Measure.compProd_apply (hB.prod hA), Measure.map_apply (hZ.prodMk hY) (hB.prod hA)] at happ
    have hpre : (fun ω ↦ (Z ω, Y ω)) ⁻¹' (B ×ˢ A) = {ω | Y ω ∈ A ∧ Z ω ∈ B} := by
      ext ω; simp [and_comm]
    rw [← hpre, ← happ, ← lintegral_indicator hB]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ B
    · have : Prod.mk z ⁻¹' (B ×ˢ A) = A := by ext y; simp [hz]
      simp [hz, this]
    · have : Prod.mk z ⁻¹' (B ×ˢ A) = ∅ := by ext y; simp [hz]
      simp [hz, this]
  · intro K' hK'
    have _ : IsMarkovKernel K' := hK'.1
    have heq := compProd_eq_map_of_isRegularCondDistrib hZ hY hK'
    exact (condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hY.aemeasurable heq.symm).symm

end RegularCondDistrib

/-! ### Standard Borel quotient input space and distributional average kernel size -/

section QuotientAndDistributional

/-- Separation quotient `\overline{\mathcal{M}}_2 = \mathcal{M}_2 / {\sim}` identifying inputs at
zero pseudo-distance `d_X(x, x') = 0`, equipped with its quotient metric and Borel
`\sigma`-algebra. -/
@[ext]
structure QuotientInput {X : Type*} [PseudoMetricSpace X] (M₂ : Set X) where
  /-- Underlying equivalence class in `SeparationQuotient M₂`. -/
  raw : SeparationQuotient M₂

/-- Quotient metric `\bar{d}_X([x], [x']) = d_X(x, x')` on `QuotientInput M₂`. -/
noncomputable instance instMetricSpaceQuotientInput {X : Type*} [PseudoMetricSpace X]
    (M₂ : Set X) : MetricSpace (QuotientInput M₂) :=
  MetricSpace.induced QuotientInput.raw (fun _ _ ↦ QuotientInput.ext)
    SeparationQuotient.instMetricSpace

/-- Canonical Borel `\sigma`-algebra `\mathcal{B}(\overline{\mathcal{M}}_2)` on
`QuotientInput M₂`. -/
noncomputable instance instMeasurableSpaceQuotientInput {X : Type*} [PseudoMetricSpace X]
    (M₂ : Set X) : MeasurableSpace (QuotientInput M₂) :=
  borel (QuotientInput M₂)

/-- `QuotientInput M₂` is equipped with its Borel `\sigma`-algebra. -/
instance instBorelSpaceQuotientInput {X : Type*} [PseudoMetricSpace X]
    (M₂ : Set X) : BorelSpace (QuotientInput M₂) :=
  ⟨rfl⟩

/-- Canonical quotient projection `q : \mathcal{M}_2 \to \overline{\mathcal{M}}_2`. -/
def quotientInputMap {X : Type*} [PseudoMetricSpace X] (M₂ : Set X) (x : M₂) : QuotientInput M₂ :=
  ⟨SeparationQuotient.mk x⟩

@[simp]
theorem quotientInputMap_raw {X : Type*} [PseudoMetricSpace X] {M₂ : Set X} (x : M₂) :
    (quotientInputMap M₂ x).raw = SeparationQuotient.mk x := by
  rfl

theorem quotientInputMap_surjective {X : Type*} [PseudoMetricSpace X] (M₂ : Set X) :
    Function.Surjective (quotientInputMap M₂) := by
  rintro ⟨q⟩
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
  exact ⟨x, rfl⟩

@[simp]
theorem dist_quotientInputMap {X : Type*} [PseudoMetricSpace X] {M₂ : Set X} (x x' : M₂) :
    dist (quotientInputMap M₂ x) (quotientInputMap M₂ x') = dist x x' :=
  SeparationQuotient.dist_mk x x'

theorem isometry_quotientInputMap {X : Type*} [PseudoMetricSpace X] (M₂ : Set X) :
    Isometry (quotientInputMap M₂) :=
  Isometry.of_dist_eq dist_quotientInputMap

theorem quotientInputMap_eq_iff {X : Type*} [PseudoMetricSpace X] {M₂ : Set X} (x x' : M₂) :
    quotientInputMap M₂ x = quotientInputMap M₂ x' ↔ dist x x' = 0 := by
  rw [QuotientInput.ext_iff, quotientInputMap_raw, quotientInputMap_raw]
  exact SeparationQuotient.mk_eq_mk.trans Metric.inseparable_iff

theorem continuous_quotientInputMap {X : Type*} [PseudoMetricSpace X] (M₂ : Set X) :
    Continuous (quotientInputMap M₂) :=
  (isometry_quotientInputMap M₂).continuous

theorem measurable_quotientInputMap {X : Type*} [PseudoMetricSpace X] (M₂ : Set X)
    [MeasurableSpace M₂] [OpensMeasurableSpace M₂] :
    Measurable (quotientInputMap M₂) :=
  (continuous_quotientInputMap M₂).measurable

/-- Quotient input random variable
`\overline{X} = q \circ X : \Omega \to \overline{\mathcal{M}}_2`. -/
def quotientInputRV {Ω X : Type*} [PseudoMetricSpace X] {M₂ : Set X}
    (X_rv : Ω → M₂) : Ω → QuotientInput M₂ :=
  fun ω ↦ quotientInputMap M₂ (X_rv ω)

@[simp]
theorem quotientInputRV_apply {Ω X : Type*} [PseudoMetricSpace X] {M₂ : Set X}
    (X_rv : Ω → M₂) (ω : Ω) :
    quotientInputRV X_rv ω = quotientInputMap M₂ (X_rv ω) := by
  rfl

theorem measurable_quotientInputRV {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} [MeasurableSpace M₂] [OpensMeasurableSpace M₂]
    {X_rv : Ω → M₂} (hX : Measurable X_rv) :
    Measurable (quotientInputRV X_rv) :=
  (measurable_quotientInputMap M₂).comp hX

/-- Joint law `\mu` of `(Y, \overline{X})` on `\mathcal{Y} \times \overline{\mathcal{M}}_2`. -/
noncomputable def jointLaw {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} [MeasurableSpace Y]
    (P : Measure Ω) (X_rv : Ω → M₂) (Y_rv : Ω → Y) : Measure (Y × QuotientInput M₂) :=
  P.map fun ω ↦ (Y_rv ω, quotientInputRV X_rv ω)

theorem jointLaw_def {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} [MeasurableSpace Y]
    (P : Measure Ω) (X_rv : Ω → M₂) (Y_rv : Ω → Y) :
    jointLaw P X_rv Y_rv = P.map fun ω ↦ (Y_rv ω, quotientInputRV X_rv ω) := by
  rfl

/-- Regular conditional distribution kernel `\mu_{\bar{x}}` of `Y` given `\overline{X} = \bar{x}`
on a standard Borel target space `Y`. -/
noncomputable def condTargetKernel {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsFiniteMeasure P] (X_rv : Ω → M₂) (Y_rv : Ω → Y) :
    Kernel (QuotientInput M₂) Y :=
  @dite _ (Nonempty Y) (Classical.propDecidable _)
    (fun hne ↦ by
      have _ : Nonempty Y := hne
      exact condDistrib Y_rv (quotientInputRV X_rv) P)
    (fun _ ↦ 0)

theorem condTargetKernel_eq_condDistrib {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (P : Measure Ω) [IsFiniteMeasure P] (X_rv : Ω → M₂) (Y_rv : Ω → Y) :
    condTargetKernel P X_rv Y_rv = condDistrib Y_rv (quotientInputRV X_rv) P := by
  rw [condTargetKernel]
  split_ifs
  rfl

instance instIsMarkovKernelCondTargetKernel {Ω X Y : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] {M₂ : Set X}
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (X_rv : Ω → M₂) (Y_rv : Ω → Y) :
    IsMarkovKernel (condTargetKernel P X_rv Y_rv) := by
  have hΩ : Nonempty Ω := by
    by_contra! h
    have h1 := IsProbabilityMeasure.measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  have _ : Nonempty Y := Nonempty.map Y_rv hΩ
  rw [condTargetKernel_eq_condDistrib]
  infer_instance

/-- Extended-real `p`-th power `\mathbb{E}_{\overline{X}} \mathbb{E}_{Y, Y' \mid \overline{X}}
[d_Y(Y, Y')^p]` of the distributional analogue average kernel size. -/
noncomputable def distKernelESizePow {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    [MetricSpace Y] {M₂ : Set X} [MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Measure Ω) [IsFiniteMeasure P]
    (X_rv : Ω → M₂) (Y_rv : Ω → Y) (p : ℝ) : ℝ≥0∞ :=
  let μX := P.map (quotientInputRV X_rv)
  let κ := condTargetKernel P X_rv Y_rv
  ∫⁻ xbar, ∫⁻ yy : Y × Y, ENNReal.ofReal (dist yy.1 yy.2 ^ p) ∂((κ xbar).prod (κ xbar)) ∂μX

theorem distKernelESizePow_def {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    [MetricSpace Y] {M₂ : Set X} [MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Measure Ω) [IsFiniteMeasure P]
    (X_rv : Ω → M₂) (Y_rv : Ω → Y) (p : ℝ) :
    distKernelESizePow P X_rv Y_rv p =
      ∫⁻ xbar,
        ∫⁻ yy : Y × Y, ENNReal.ofReal (dist yy.1 yy.2 ^ p)
          ∂((condTargetKernel P X_rv Y_rv xbar).prod (condTargetKernel P X_rv Y_rv xbar))
        ∂(P.map (quotientInputRV X_rv)) := by
  rfl

/-- Distributional analogue average kernel size `\mathrm{Kersize}(\mathcal{D}_\mu, p)`. -/
noncomputable def distKernelSize {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    [MetricSpace Y] {M₂ : Set X} [MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Measure Ω) [IsFiniteMeasure P]
    (X_rv : Ω → M₂) (Y_rv : Ω → Y) (p : ℝ) : ℝ :=
  (distKernelESizePow P X_rv Y_rv p).toReal ^ (1 / p)

theorem distKernelSize_def {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    [MetricSpace Y] {M₂ : Set X} [MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Measure Ω) [IsFiniteMeasure P]
    (X_rv : Ω → M₂) (Y_rv : Ω → Y) (p : ℝ) :
    distKernelSize P X_rv Y_rv p = (distKernelESizePow P X_rv Y_rv p).toReal ^ (1 / p) := by
  rfl

theorem distKernelSize_nonneg {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    [MetricSpace Y] {M₂ : Set X} [MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Measure Ω) [IsFiniteMeasure P]
    (X_rv : Ω → M₂) (Y_rv : Ω → Y) (p : ℝ) :
    0 ≤ distKernelSize P X_rv Y_rv p :=
  Real.rpow_nonneg ENNReal.toReal_nonneg (1 / p)

/-- Extended-real generalized regression risk `\mathcal{L}(\mathcal{D}_\mu, \overline{\phi}, p)` in
`[0, \infty]`, so finiteness `genERisk ... < ⊤` expresses `p`-integrability without junk
clamping. -/
noncomputable def genERisk {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    [MetricSpace Y] {M₂ : Set X} (P : Measure Ω) (X_rv : Ω → M₂) (Y_rv : Ω → Y)
    (φbar : QuotientInput M₂ → Y) (p : ℝ) : ℝ≥0∞ :=
  (∫⁻ ω, ENNReal.ofReal (dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ^ p) ∂P) ^ (1 / p)

theorem genERisk_def {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    [MetricSpace Y] {M₂ : Set X} (P : Measure Ω) (X_rv : Ω → M₂) (Y_rv : Ω → Y)
    (φbar : QuotientInput M₂ → Y) (p : ℝ) :
    genERisk P X_rv Y_rv φbar p =
      (∫⁻ ω, ENNReal.ofReal (dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ^ p) ∂P) ^ (1 / p) := by
  rfl

/-- Real-valued generalized regression risk `\mathcal{L}(\mathcal{D}_\mu, \overline{\phi}, p)`. -/
noncomputable def genRisk {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    [MetricSpace Y] {M₂ : Set X} (P : Measure Ω) (X_rv : Ω → M₂) (Y_rv : Ω → Y)
    (φbar : QuotientInput M₂ → Y) (p : ℝ) : ℝ :=
  (genERisk P X_rv Y_rv φbar p).toReal

theorem genRisk_def {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    [MetricSpace Y] {M₂ : Set X} (P : Measure Ω) (X_rv : Ω → M₂) (Y_rv : Ω → Y)
    (φbar : QuotientInput M₂ → Y) (p : ℝ) :
    genRisk P X_rv Y_rv φbar p = (genERisk P X_rv Y_rv φbar p).toReal := by
  rfl

/-- Generalized classification accuracy `\mathrm{Acc}(\mathcal{D}_\mu, \overline{\phi})`. -/
noncomputable def genAccuracy {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} {C : ℕ} (P : Measure Ω) (X_rv : Ω → M₂) (Y_rv : Ω → OneHotTarget C)
    (φbar : QuotientInput M₂ → OneHotTarget C) : ℝ :=
  1 - ∫ ω, dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ∂P

theorem genAccuracy_def {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} {C : ℕ} (P : Measure Ω) (X_rv : Ω → M₂) (Y_rv : Ω → OneHotTarget C)
    (φbar : QuotientInput M₂ → OneHotTarget C) :
    genAccuracy P X_rv Y_rv φbar =
      1 - ∫ ω, dist (φbar (quotientInputRV X_rv ω)) (Y_rv ω) ∂P := by
  rfl

/-- Measurable conditional mean `m(\bar{x}) = \int y\, d\mu_{\bar{x}}(y)` on Euclidean space
`\mathbb{R}^d`. -/
noncomputable def condMean {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} {d : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (X_rv : Ω → M₂)
    (Y_rv : Ω → EuclideanSpace ℝ (Fin d)) (xbar : QuotientInput M₂) : EuclideanSpace ℝ (Fin d) :=
  ∫ y, y ∂(condTargetKernel P X_rv Y_rv xbar)

theorem condMean_apply {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} {d : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (X_rv : Ω → M₂)
    (Y_rv : Ω → EuclideanSpace ℝ (Fin d)) (xbar : QuotientInput M₂) :
    condMean P X_rv Y_rv xbar = ∫ y, y ∂(condTargetKernel P X_rv Y_rv xbar) := by
  rfl

end QuotientAndDistributional

/-! ### Bounded target diameter and ideal two-stage conditional-sampling estimator -/

section IdealTwoStageSampling

/-- Extended-real supremum `v_{\max} = \sup_{y, y' \in Y} d_Y(y, y')^p \in [0, \infty]`. -/
noncomputable def vEMax (Y : Type*) [MetricSpace Y] (p : ℝ) : ℝ≥0∞ :=
  ⨆ q : Y × Y, ENNReal.ofReal (dist q.1 q.2 ^ p)

theorem vEMax_def (Y : Type*) [MetricSpace Y] (p : ℝ) :
    vEMax Y p = ⨆ q : Y × Y, ENNReal.ofReal (dist q.1 q.2 ^ p) := by
  rfl

/-- Real-valued supremum `v_{\max} = \sup_{y, y' \in Y} d_Y(y, y')^p` when `vEMax Y p < ⊤`. -/
noncomputable def vMax (Y : Type*) [MetricSpace Y] (p : ℝ) : ℝ :=
  (vEMax Y p).toReal

theorem vMax_def (Y : Type*) [MetricSpace Y] (p : ℝ) :
    vMax Y p = (vEMax Y p).toReal := by
  rfl

private lemma measurable_pi_replicate {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (K N : ℕ) (κ : Kernel α β) [IsMarkovKernel κ] :
    Measurable fun x : Fin K → α ↦
      Measure.pi fun k : Fin K ↦ Measure.pi fun _ : Fin N ↦ κ (x k) := by
  have hsingle : ∀ k : Fin K, Measurable fun x : Fin K → α ↦
      Measure.pi fun _ : Fin N ↦ κ (x k) := by
    intro k
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
    rintro S ⟨s, t, ht, rfl⟩
    simp only [mem_univ_pi, Set.mem_ofPred_eq] at ht
    have heq :
        (fun x : Fin K → α ↦ (Measure.pi fun _ : Fin N ↦ κ (x k)) ((s : Set (Fin N)).pi t)) =
          fun x : Fin K → α ↦ ∏ n ∈ s, κ (x k) (t n) := by
      ext x
      rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_pi _ (fun n _ ↦ ht n)]
    rw [heq]
    exact Finset.measurable_prod s fun n _ ↦ (κ.measurable_coe (ht n)).comp (measurable_pi_apply k)
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
  rintro S ⟨s, t, ht, rfl⟩
  simp only [mem_univ_pi, Set.mem_ofPred_eq] at ht
  have heq :
      (fun x : Fin K → α ↦
          (Measure.pi fun k : Fin K ↦
            Measure.pi fun _ : Fin N ↦ κ (x k)) ((s : Set (Fin K)).pi t)) =
        fun x : Fin K → α ↦ ∏ k ∈ s, (Measure.pi fun _ : Fin N ↦ κ (x k)) (t k) := by
    ext x
    rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_pi _ (fun k _ ↦ ht k)]
  rw [heq]
  exact Finset.measurable_prod s fun k _ ↦ (Measure.measurable_coe (ht k)).comp (hsingle k)

/-- Markov kernel mapping an anchor tuple `(\bar{x}_1, \dots, \bar{x}_K)` to the conditional law
`\bigotimes_{k=1}^K \mu_{\bar{x}_k}^{\otimes N_K}` of independent target replicate arrays. -/
noncomputable def replicateKernel {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (X_rv : Ω → M₂) (Y_rv : Ω → Y)
    (K N_K : ℕ) : Kernel (Fin K → QuotientInput M₂) (Fin K → Fin N_K → Y) where
  toFun xbar := Measure.pi fun k : Fin K ↦ Measure.pi fun _ : Fin N_K ↦
    condTargetKernel P X_rv Y_rv (xbar k)
  measurable' := measurable_pi_replicate K N_K (condTargetKernel P X_rv Y_rv)

@[simp]
theorem replicateKernel_apply {Ω X Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {M₂ : Set X} [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (X_rv : Ω → M₂) (Y_rv : Ω → Y)
    (K N_K : ℕ) (xbar : Fin K → QuotientInput M₂) :
    replicateKernel P X_rv Y_rv K N_K xbar =
      Measure.pi fun k : Fin K ↦ Measure.pi fun _ : Fin N_K ↦
        condTargetKernel P X_rv Y_rv (xbar k) := by
  rfl

instance instIsMarkovKernelReplicateKernel {Ω X Y : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] {M₂ : Set X}
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (X_rv : Ω → M₂) (Y_rv : Ω → Y) (K N_K : ℕ) :
    IsMarkovKernel (replicateKernel P X_rv Y_rv K N_K) where
  isProbabilityMeasure xbar := by
    rw [replicateKernel_apply]
    infer_instance

/-- Specification of the ideal two-stage conditional-sampling design on `(Ω', P')`: anchors
`\overline{X}_1, \dots, \overline{X}_K` are i.i.d. from `\mu_{\overline{X}}`, and conditional on
`(\overline{X}_1, \dots, \overline{X}_K)`, the arrays `Y_k = (Y_{k,1}, \dots, Y_{k,N_K})` are
mutually independent across `k` with `Y_{k,n} \stackrel{\mathrm{i.i.d.}}{\sim}
\mu_{\overline{X}_k}` (even if anchors coincide). -/
def IsIdealTwoStageSample {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace X] {M₂ : Set X}
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (X_rv : Ω → M₂) (Y_rv : Ω → Y)
    (P' : Measure Ω') {K N_K : ℕ}
    (Xbar_anc : Fin K → Ω' → QuotientInput M₂) (Y_rep : Fin K → Fin N_K → Ω' → Y) : Prop :=
  (∀ k, Measurable (Xbar_anc k)) ∧
    (∀ k n, Measurable (Y_rep k n)) ∧
    P'.map (fun ω' k ↦ Xbar_anc k ω') = Measure.pi (fun _ : Fin K ↦ P.map (quotientInputRV X_rv)) ∧
    P'.map (fun ω' ↦ (fun k ↦ Xbar_anc k ω', fun k n ↦ Y_rep k n ω')) =
      (P'.map fun ω' k ↦ Xbar_anc k ω') ⊗ₘ replicateKernel P X_rv Y_rv K N_K

@[simp]
theorem isIdealTwoStageSample_iff {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace X] {M₂ : Set X}
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X_rv : Ω → M₂} {Y_rv : Ω → Y}
    {P' : Measure Ω'} {K N_K : ℕ}
    {Xbar_anc : Fin K → Ω' → QuotientInput M₂} {Y_rep : Fin K → Fin N_K → Ω' → Y} :
    IsIdealTwoStageSample P X_rv Y_rv P' Xbar_anc Y_rep ↔
      (∀ k, Measurable (Xbar_anc k)) ∧
        (∀ k n, Measurable (Y_rep k n)) ∧
        P'.map (fun ω' k ↦ Xbar_anc k ω') =
          Measure.pi (fun _ : Fin K ↦ P.map (quotientInputRV X_rv)) ∧
        P'.map (fun ω' ↦ (fun k ↦ Xbar_anc k ω', fun k n ↦ Y_rep k n ω')) =
          (P'.map fun ω' k ↦ Xbar_anc k ω') ⊗ₘ replicateKernel P X_rv Y_rv K N_K := by
  rfl

/-- Order-two `U`-statistic estimator `\widehat{\kappa}_{K, N_K}^p` of
`\mathrm{Kersize}(\mathcal{D}_\mu, p)^p` under the ideal two-stage conditional-sampling design. -/
noncomputable def idealKernelEstimatorPow {Ω' Y : Type*} [MetricSpace Y] {K N_K : ℕ}
    (Y_rep : Fin K → Fin N_K → Ω' → Y) (p : ℝ) (ω' : Ω') : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K,
    (2 / ((N_K : ℝ) * ((N_K : ℝ) - 1))) *
      ∑ q ∈ (Finset.univ : Finset (Fin N_K × Fin N_K)).filter (fun q ↦ q.1 < q.2),
        dist (Y_rep k q.1 ω') (Y_rep k q.2 ω') ^ p

theorem idealKernelEstimatorPow_apply {Ω' Y : Type*} [MetricSpace Y] {K N_K : ℕ}
    (Y_rep : Fin K → Fin N_K → Ω' → Y) (p : ℝ) (ω' : Ω') :
    idealKernelEstimatorPow Y_rep p ω' =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        (2 / ((N_K : ℝ) * ((N_K : ℝ) - 1))) *
          ∑ q ∈ (Finset.univ : Finset (Fin N_K × Fin N_K)).filter (fun q ↦ q.1 < q.2),
            dist (Y_rep k q.1 ω') (Y_rep k q.2 ω') ^ p := by
  rfl

end IdealTwoStageSampling

end Papers.arxiv_2610_22564
