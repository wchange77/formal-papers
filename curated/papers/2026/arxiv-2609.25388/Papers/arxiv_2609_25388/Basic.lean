module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelin Yang, Baihe Huang, Yilong Hou, Guido
   Imbens, Michael I. Jordan, "PICPIs: Prediction-Interval-Conditional Prediction Intervals",
   arXiv:2609.25388 (v2), https://arxiv.org/abs/2609.25388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.ConditionalProbability

/-!
# Prediction-Interval-Conditional Prediction Intervals: Core Definitions and Algorithms

This module formalizes the core definitions (Section 2), the regression extension (Remark 3.6),
population-mode calibration (Algorithm 1), empirical self-consistency (Section 5.2, Algorithm 3),
and weighted interval scheduling for maximum-coverage disjoint selection (Appendix D, Algorithm 4)
of `arXiv:2609.25388v2`:

- **PICPI definition (Definition 2.1)**: Population prediction mass `predMass`, conditional
  positive-outcome probability `condOutcomeProb`, conditional outcome expectation
  `condOutcomeMean`, the binary PICPI predicates `IsPICPI`, `IsPICPIFamily`, `IsPICPISet`, and the
  regression extension `IsRegressionPICPI` (Remark 3.6), together with the binary equivalence
  `isRegressionPICPI_iff_isPICPI` and affine rescaling invariance `isRegressionPICPI_affine_iff`.
- **Population-mode calibration algorithm (Algorithm 1)**: Discretized candidate intervals
  `gridCandidates`, empirical count `empiricalCount`, empirical label sum `empiricalLabelSum`,
  empirical label mean `empiricalLabelMean`, Hoeffding concentration margin `hoeffdingMargin`,
  main-text acceptance `acceptsPopulation` and `calibrationPopulation`, boundary-relaxed acceptance
  `acceptsPopulationBoundary` and `calibrationPopulationBoundary` (Appendix A proofs of Theorems
  2.2 and 3.2), and shortest-interval inference `inferencePopulation`.
- **Empirical self-consistency (Section 5.2, Algorithm 3)**: Empirical PICPI predicates
  `IsEmpiricalPICPI` and `IsEmpiricalPICPISet`, greedy grid-partition calibration
  `empiricalGridCalibration` with partition and self-consistency theorems, and inference rule
  `empiricalGridInference`.
- **Maximum-coverage disjoint selection (Appendix D, Algorithm 4)**: weighted interval scheduling
  DP `disjointCalibration` (`e_i < s_j`) preserving PICPI validity
  (`disjointCalibration_isPICPISet`), pairwise closed-interval disjointness
  (`disjointCalibration_pairwiseDisjoint`), and total-length optimality
  (`disjointCalibration_max_length`), plus literal `disjointCalibrationLiteral` (`e_i ≤ s_j`) and
  its disjointness counterexample `disjointCalibrationLiteral_violates_disjointness`.

## Main declarations

- `Papers.arxiv_2609_25388.predMass`, `Papers.arxiv_2609_25388.condOutcomeProb`,
  `Papers.arxiv_2609_25388.condOutcomeMean`: prediction stratum mass, conditional outcome
  probability, and conditional outcome expectation.
- `Papers.arxiv_2609_25388.IsPICPI`, `Papers.arxiv_2609_25388.IsPICPIFamily`,
  `Papers.arxiv_2609_25388.IsPICPISet`, `Papers.arxiv_2609_25388.IsRegressionPICPI`:
  binary and regression PICPI predicates.
- `Papers.arxiv_2609_25388.condOutcomeMean_eq_condOutcomeProb`,
  `Papers.arxiv_2609_25388.isRegressionPICPI_iff_isPICPI`,
  `Papers.arxiv_2609_25388.isRegressionPICPI_affine_iff`: binary-regression bridge and affine
  rescaling invariance.
- `Papers.arxiv_2609_25388.gridCandidates`, `Papers.arxiv_2609_25388.empiricalCount`,
  `Papers.arxiv_2609_25388.empiricalLabelSum`, `Papers.arxiv_2609_25388.empiricalLabelMean`,
  `Papers.arxiv_2609_25388.hoeffdingMargin`, `Papers.arxiv_2609_25388.calibrationPopulation`,
  `Papers.arxiv_2609_25388.calibrationPopulationBoundary`,
  `Papers.arxiv_2609_25388.inferencePopulation`: population-mode calibration and inference.
- `Papers.arxiv_2609_25388.IsEmpiricalPICPI`, `Papers.arxiv_2609_25388.IsEmpiricalPICPISet`,
  `Papers.arxiv_2609_25388.empiricalGridCalibration`,
  `Papers.arxiv_2609_25388.empiricalGridInference`,
  `Papers.arxiv_2609_25388.disjointCalibration`,
  `Papers.arxiv_2609_25388.disjointCalibration_isPICPISet`,
  `Papers.arxiv_2609_25388.disjointCalibration_pairwiseDisjoint`,
  `Papers.arxiv_2609_25388.disjointCalibration_max_length`,
  `Papers.arxiv_2609_25388.disjointCalibrationLiteral`,
  `Papers.arxiv_2609_25388.disjointCalibrationLiteral_violates_disjointness`: empirical
  self-consistency and maximum-coverage disjoint interval selection.

## Source correspondence

- `sections/2-method.tex`:
  - Definition 2.1 (Eq. (5)): `IsPICPI`, `IsPICPIFamily`, `IsPICPISet`.
- `sections/4-consistency.tex`:
  - Remark 3.6: `IsRegressionPICPI`, `condOutcomeMean_eq_condOutcomeProb`,
    `isRegressionPICPI_iff_isPICPI`, `isRegressionPICPI_affine_iff`.
- `sections/3-input_alg_population.tex` & `sections/3-alg.tex`:
  - Algorithm 1 (Line 6): `gridCandidates`, `empiricalCount`, `empiricalLabelSum`,
    `empiricalLabelMean`, `hoeffdingMargin`, `acceptsPopulation`, `calibrationPopulation`,
    `acceptsPopulationBoundary`, `calibrationPopulationBoundary`, `inferencePopulation`.
- `sections/3-input_alg_empirical.tex` & `sections/6-alg_empirical.tex`:
  - Section 5.2, Algorithm 3: `IsEmpiricalPICPI`, `IsEmpiricalPICPISet`,
    `empiricalGridCalibration`, `empiricalGridInference`.
- `sections/appendix/appendix_algorithm.tex`:
  - Appendix D, Algorithm 4: `disjointCalibration`, `disjointCalibration_isPICPISet`,
    `disjointCalibration_pairwiseDisjoint`, `disjointCalibration_max_length`.

## Formalization notes

- In Appendix A (`sections/proofs/proofs_3-alg/proof_thm_algorithm_population.tex`, line 26), the
  displayed boundary-relaxed acceptance interval writes `1{a = 0}` and `1{b = 1}` on the
  concentration margins, whereas the surrounding justification (lines 22–28) and the Appendix A
  proof of Theorem 3.2 require `1(a ≠ 0)` and `1(b ≠ 1)`. Both `calibrationPopulation` and
  `calibrationPopulationBoundary` are defined here.
- In Appendix D (`sections/appendix/appendix_algorithm.tex`, line 43, Algorithm 4), the predecessor
  rule writes `e_i ≤ s_j`, permitting touching closed intervals; downstream theorems (Theorems 4.1,
  4.3, 4.4, and 4.5) require strict closed-interval disjointness `IsPairwiseDisjointIcc`
  (`e_i < s_j`), implemented in `disjointCalibration` and contrasted with literal `e_i ≤ s_j` in
  `disjointCalibrationLiteral_violates_disjointness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_25388

/-! ### PICPI Definition and Regression Extension -/

section Definitions

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The population probability mass `ℙ(p(X) ∈ I)` of predictions falling in `I`. -/
def predMass (p : 𝒳 → ℝ) (X : Ω → 𝒳) (I : Set ℝ) : ℝ :=
  μ.real {ω | p (X ω) ∈ I}

lemma predMass_def (p : 𝒳 → ℝ) (X : Ω → 𝒳) (I : Set ℝ) :
    predMass μ p X I = μ.real {ω | p (X ω) ∈ I} := rfl

@[simp]
lemma predMass_nonneg (p : 𝒳 → ℝ) (X : Ω → 𝒳) (I : Set ℝ) :
    0 ≤ predMass μ p X I :=
  measureReal_nonneg

/-- The conditional positive-outcome probability `ℙ(Y = 1 | p(X) ∈ I)` under `μ`. -/
def condOutcomeProb (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : Set ℝ) : ℝ :=
  (μ[|{ω | p (X ω) ∈ I}]).real {ω | Y ω = 1}

lemma condOutcomeProb_def (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : Set ℝ) :
    condOutcomeProb μ p X Y I = (μ[|{ω | p (X ω) ∈ I}]).real {ω | Y ω = 1} := rfl

@[simp]
lemma condOutcomeProb_nonneg (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : Set ℝ) :
    0 ≤ condOutcomeProb μ p X Y I :=
  measureReal_nonneg

lemma condOutcomeProb_le_one [IsFiniteMeasure μ] (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ)
    (I : Set ℝ) :
    condOutcomeProb μ p X Y I ≤ 1 := by
  unfold condOutcomeProb
  by_cases h0 : μ {ω | p (X ω) ∈ I} = 0
  · simp [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]
  · have : IsProbabilityMeasure (μ[|{ω | p (X ω) ∈ I}]) :=
      ProbabilityTheory.cond_isProbabilityMeasure h0
    exact measureReal_le_one

lemma condOutcomeProb_mem_unitInterval [IsFiniteMeasure μ] (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ)
    (I : Set ℝ) :
    condOutcomeProb μ p X Y I ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨condOutcomeProb_nonneg μ p X Y I, condOutcomeProb_le_one μ p X Y I⟩

/-- The conditional outcome expectation `𝔼[Y | p(X) ∈ I]` under `μ`. -/
def condOutcomeMean (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : Set ℝ) : ℝ :=
  ∫ ω, Y ω ∂(μ[|{ω | p (X ω) ∈ I}])

lemma condOutcomeMean_def (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : Set ℝ) :
    condOutcomeMean μ p X Y I = ∫ ω, Y ω ∂(μ[|{ω | p (X ω) ∈ I}]) := rfl

/-- Scaling `condOutcomeMean` by `predMass` recovers the set integral of `Y` over
`{ω | p (X ω) ∈ I}`. -/
lemma predMass_mul_condOutcomeMean_eq_setIntegral [IsFiniteMeasure μ]
    (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : Set ℝ) :
    predMass μ p X I * condOutcomeMean μ p X Y I =
      ∫ ω in {ω | p (X ω) ∈ I}, Y ω ∂μ := by
  have h := Measure.toNNReal_smul_integral_cond_eq_setIntegral μ {ω | p (X ω) ∈ I} Y
    (measure_ne_top μ _)
  rw [NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal] at h
  exact h

/-- Scaling `condOutcomeProb` by `predMass` recovers the measure of `{ω | p (X ω) ∈ I ∧ Y ω = 1}`
when `{ω | p (X ω) ∈ I}` is measurable. -/
lemma predMass_mul_condOutcomeProb_eq_inter [IsFiniteMeasure μ]
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ} {I : Set ℝ}
    (hA : MeasurableSet {ω | p (X ω) ∈ I}) :
    predMass μ p X I * condOutcomeProb μ p X Y I =
      μ.real ({ω | p (X ω) ∈ I} ∩ {ω | Y ω = 1}) := by
  unfold predMass condOutcomeProb
  simp only [measureReal_def]
  rw [mul_comm, ← ENNReal.toReal_mul, ProbabilityTheory.cond_mul_eq_inter hA]

/-- An interval (or prediction stratum) `I ⊆ ℝ` is a Prediction-Interval-Conditional Prediction
Interval (PICPI) with respect to `p` if whenever `ℙ(p(X) ∈ I) > 0`, the conditional
positive-outcome probability `ℙ(Y = 1 | p(X) ∈ I)` lies in `I`. -/
def IsPICPI (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : Set ℝ) : Prop :=
  0 < predMass μ p X I → condOutcomeProb μ p X Y I ∈ I

@[simp]
lemma isPICPI_iff (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : Set ℝ) :
    IsPICPI μ p X Y I ↔ (0 < predMass μ p X I → condOutcomeProb μ p X Y I ∈ I) := Iff.rfl

/-- The full unit interval `[0, 1]` is always a PICPI with respect to any predictor `p`. -/
lemma isPICPI_unitInterval [IsFiniteMeasure μ] (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) :
    IsPICPI μ p X Y (Set.Icc (0 : ℝ) 1) :=
  fun _ ↦ condOutcomeProb_mem_unitInterval μ p X Y (Set.Icc 0 1)

/-- An indexed family `{I_j}` is a collection of PICPIs with respect to `p` if every `I_j` is a
PICPI with respect to `p`. -/
def IsPICPIFamily {ι : Type*} (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : ι → Set ℝ) : Prop :=
  ∀ j, IsPICPI μ p X Y (I j)

@[simp]
lemma isPICPIFamily_iff {ι : Type*} (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : ι → Set ℝ) :
    IsPICPIFamily μ p X Y I ↔ ∀ j, IsPICPI μ p X Y (I j) := Iff.rfl

/-- A finite set `ℐ` of endpoint pairs `(a, b)` representing closed intervals `[a, b]` is a
collection of PICPIs with respect to `p` if every `[a, b] ∈ ℐ` is a PICPI with respect to `p`. -/
def IsPICPISet (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (ℐ : Finset (ℝ × ℝ)) : Prop :=
  ∀ ab ∈ ℐ, IsPICPI μ p X Y (Set.Icc ab.1 ab.2)

@[simp]
lemma isPICPISet_iff (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (ℐ : Finset (ℝ × ℝ)) :
    IsPICPISet μ p X Y ℐ ↔ ∀ ab ∈ ℐ, IsPICPI μ p X Y (Set.Icc ab.1 ab.2) := Iff.rfl

/-- For a real-valued outcome `Y`, an interval `I` is a regression PICPI with respect to `p` if
whenever `ℙ(p(X) ∈ I) > 0`, the conditional mean `𝔼[Y | p(X) ∈ I]` lies in `I`. -/
def IsRegressionPICPI (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : Set ℝ) : Prop :=
  0 < predMass μ p X I → condOutcomeMean μ p X Y I ∈ I

@[simp]
lemma isRegressionPICPI_iff (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (I : Set ℝ) :
    IsRegressionPICPI μ p X Y I ↔
      (0 < predMass μ p X I → condOutcomeMean μ p X Y I ∈ I) := Iff.rfl

/-- When the outcome `Y` is `{0, 1}`-valued almost everywhere, the conditional expectation
`𝔼[Y | p(X) ∈ I]` coincides with the conditional positive-outcome probability
`ℙ(Y = 1 | p(X) ∈ I)`. -/
theorem condOutcomeMean_eq_condOutcomeProb
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ} {I : Set ℝ}
    (hY_meas : MeasurableSet {ω | Y ω = 1})
    (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1) :
    condOutcomeMean μ p X Y I = condOutcomeProb μ p X Y I := by
  unfold condOutcomeMean condOutcomeProb
  have hY_cond : ∀ᵐ ω ∂(μ[|{ω | p (X ω) ∈ I}]), Y ω = ({ω | Y ω = 1} : Set Ω).indicator 1 ω := by
    refine ProbabilityTheory.cond_absolutelyContinuous ?_
    filter_upwards [hY_binary] with ω hω
    rcases hω with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [integral_congr_ae hY_cond, integral_indicator_one hY_meas]

/-- For a binary `{0, 1}`-valued outcome `Y`, the regression PICPI condition
`𝔼[Y | p(X) ∈ I] ∈ I` is equivalent to the binary PICPI condition `ℙ(Y = 1 | p(X) ∈ I) ∈ I`. -/
theorem isRegressionPICPI_iff_isPICPI
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ} {I : Set ℝ}
    (hY_meas : MeasurableSet {ω | Y ω = 1})
    (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1) :
    IsRegressionPICPI μ p X Y I ↔ IsPICPI μ p X Y I := by
  simp only [IsRegressionPICPI, IsPICPI, condOutcomeMean_eq_condOutcomeProb μ hY_meas hY_binary]

/-- Affine rescaling invariance of the regression PICPI property under a strictly increasing
affine map `z ↦ c * z + d` (`0 < c`). -/
theorem isRegressionPICPI_affine_iff [IsFiniteMeasure μ]
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ} {a b c d : ℝ}
    (hc : 0 < c) (hY : Integrable Y (μ[|{ω | p (X ω) ∈ Set.Icc a b}])) :
    IsRegressionPICPI μ (fun x ↦ c * p x + d) X (fun ω ↦ c * Y ω + d)
      (Set.Icc (c * a + d) (c * b + d)) ↔
      IsRegressionPICPI μ p X Y (Set.Icc a b) := by
  have hset : {ω | c * p (X ω) + d ∈ Set.Icc (c * a + d) (c * b + d)} =
      {ω | p (X ω) ∈ Set.Icc a b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, add_le_add_iff_right,
      mul_le_mul_iff_right₀ hc]
  simp only [IsRegressionPICPI, predMass, condOutcomeMean, hset]
  refine ⟨fun h hpos ↦ ?_, fun h hpos ↦ ?_⟩
  · specialize h hpos
    have hpos_meas : μ {ω | p (X ω) ∈ Set.Icc a b} ≠ 0 := by
      intro h0
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    have : IsProbabilityMeasure (μ[|{ω | p (X ω) ∈ Set.Icc a b}]) :=
      ProbabilityTheory.cond_isProbabilityMeasure hpos_meas
    rw [integral_add (hY.const_mul c) (integrable_const d), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h
    exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
  · specialize h hpos
    have hpos_meas : μ {ω | p (X ω) ∈ Set.Icc a b} ≠ 0 := by
      intro h0
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    have : IsProbabilityMeasure (μ[|{ω | p (X ω) ∈ Set.Icc a b}]) :=
      ProbabilityTheory.cond_isProbabilityMeasure hpos_meas
    rw [integral_add (hY.const_mul c) (integrable_const d), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

end Definitions

/-! ### Population-Mode Calibration and Inference -/

section PopulationAlgorithm

variable {𝒳 : Type*}

/-- Discretized candidate interval endpoints `(i / K, j / K)` for `0 ≤ i < j ≤ K`. -/
def gridCandidates (K : ℕ) : Finset (ℝ × ℝ) :=
  (((Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter fun ij : ℕ × ℕ ↦ ij.1 < ij.2).image
    fun ij : ℕ × ℕ ↦ ((ij.1 : ℝ) / (K : ℝ), (ij.2 : ℝ) / (K : ℝ)))

lemma mem_gridCandidates_iff {K : ℕ} {ab : ℝ × ℝ} :
    ab ∈ gridCandidates K ↔
      ∃ i ≤ K, ∃ j ≤ K, i < j ∧ ab = ((i : ℝ) / (K : ℝ), (j : ℝ) / (K : ℝ)) := by
  simp only [gridCandidates, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Nat.lt_succ_iff, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    exact ⟨i, hi, j, hj, hij, rfl⟩
  · rintro ⟨i, hi, j, hj, hij, rfl⟩
    exact ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, rfl⟩

lemma fst_lt_snd_of_mem_gridCandidates {K : ℕ} (hK : 0 < K) {ab : ℝ × ℝ}
    (hab : ab ∈ gridCandidates K) :
    0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1 := by
  rcases mem_gridCandidates_iff.mp hab with ⟨i, hi, j, hj, hij, rfl⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine ⟨by positivity, ?_, ?_⟩
  · exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hKpos
  · exact (div_le_one hKpos).mpr (Nat.cast_le.mpr hj)

lemma card_gridCandidates_le_sq (K : ℕ) :
    (gridCandidates K).card ≤ K ^ 2 := by
  unfold gridCandidates
  refine Finset.card_image_le.trans ?_
  have h_sub : ((Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
      fun ij : ℕ × ℕ ↦ ij.1 < ij.2) ⊆
      Finset.range K ×ˢ Finset.Ico 1 (K + 1) := by
    intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hij ⊢
    omega
  calc ((Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
        fun ij : ℕ × ℕ ↦ ij.1 < ij.2).card
    _ ≤ (Finset.range K ×ˢ Finset.Ico 1 (K + 1)).card := Finset.card_le_card h_sub
    _ = K ^ 2 := by simp [sq]

/-- The empirical count `∑_{k=1}^n 1(p(x_k) ∈ I)` of calibration points falling in `I`. -/
def empiricalCount {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (I : Set ℝ) : ℕ :=
  let _ := Classical.decPred fun k : Fin n ↦ p (x k) ∈ I
  ((Finset.univ : Finset (Fin n)).filter fun k ↦ p (x k) ∈ I).card

lemma empiricalCount_def {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (I : Set ℝ) :
    empiricalCount p x I =
      (let _ := Classical.decPred fun k : Fin n ↦ p (x k) ∈ I
      ((Finset.univ : Finset (Fin n)).filter fun k ↦ p (x k) ∈ I).card) := rfl

lemma empiricalCount_eq_sum_indicator {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (I : Set ℝ) :
    (empiricalCount p x I : ℝ) =
      ∑ k : Fin n, I.indicator (fun _ ↦ (1 : ℝ)) (p (x k)) := by
  classical
  rw [empiricalCount_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : p (x k) ∈ I <;> simp [hk]

@[simp]
lemma empiricalCount_univ {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) :
    empiricalCount p x Set.univ = n := by
  classical
  simp [empiricalCount_def]

/-- The empirical positive-outcome sum `∑_{k=1}^n y_k · 1(p(x_k) ∈ I)` on `I`. -/
def empiricalLabelSum {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) (I : Set ℝ) : ℝ :=
  let _ := Classical.decPred fun k : Fin n ↦ p (x k) ∈ I
  ∑ k ∈ (Finset.univ : Finset (Fin n)).filter fun k ↦ p (x k) ∈ I, y k

lemma empiricalLabelSum_def {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) (I : Set ℝ) :
    empiricalLabelSum p x y I =
      (let _ := Classical.decPred fun k : Fin n ↦ p (x k) ∈ I
      ∑ k ∈ (Finset.univ : Finset (Fin n)).filter fun k ↦ p (x k) ∈ I, y k) := rfl

lemma empiricalLabelSum_eq_sum_indicator {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    (I : Set ℝ) :
    empiricalLabelSum p x y I =
      ∑ k : Fin n, I.indicator (fun _ ↦ y k) (p (x k)) := by
  classical
  rw [empiricalLabelSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : p (x k) ∈ I <;> simp [hk]

@[simp]
lemma empiricalLabelSum_univ {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    empiricalLabelSum p x y Set.univ = ∑ k : Fin n, y k := by
  classical
  simp [empiricalLabelSum_def]

/-- The empirical conditional outcome mean
`(∑_{k=1}^n y_k · 1(p(x_k) ∈ I)) / (∑_{k=1}^n 1(p(x_k) ∈ I))` on `I`. -/
def empiricalLabelMean {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) (I : Set ℝ) : ℝ :=
  empiricalLabelSum p x y I / (empiricalCount p x I : ℝ)

lemma empiricalLabelMean_def {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) (I : Set ℝ) :
    empiricalLabelMean p x y I = empiricalLabelSum p x y I / (empiricalCount p x I : ℝ) := rfl

lemma empiricalLabelMean_mem_Icc {n : ℕ} {p : 𝒳 → ℝ} {x : Fin n → 𝒳} {y : Fin n → ℝ}
    {I : Set ℝ} (hy : ∀ k, y k ∈ Set.Icc (0 : ℝ) 1)
    (hN : 0 < empiricalCount p x I) :
    empiricalLabelMean p x y I ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold empiricalLabelMean empiricalLabelSum empiricalCount
  set S := (Finset.univ : Finset (Fin n)).filter fun k ↦ p (x k) ∈ I
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hN
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun k _ ↦ (hy k).1) hS_pos.le
  · rw [div_le_iff₀ hS_pos, one_mul]
    calc ∑ k ∈ S, y k ≤ ∑ _k ∈ S, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ (hy k).2
      _ = S.card := by simp

/-- The concentration margin `2 * √(log(K^2 / δ) / N)` in population-mode calibration. -/
def hoeffdingMargin (K : ℕ) (δ : ℝ) (N : ℕ) : ℝ :=
  2 * Real.sqrt (Real.log ((K : ℝ) ^ 2 / δ) / (N : ℝ))

lemma hoeffdingMargin_def (K : ℕ) (δ : ℝ) (N : ℕ) :
    hoeffdingMargin K δ N = 2 * Real.sqrt (Real.log ((K : ℝ) ^ 2 / δ) / (N : ℝ)) := rfl

@[simp]
lemma hoeffdingMargin_nonneg (K : ℕ) (δ : ℝ) (N : ℕ) :
    0 ≤ hoeffdingMargin K δ N := by
  unfold hoeffdingMargin
  positivity

/-- Main-text acceptance condition of population-mode calibration: the empirical count in `[a, b]`
is positive and the empirical label mean lies in `[a + margin, b - margin]`. -/
def acceptsPopulation {n : ℕ} (K : ℕ) (δ : ℝ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    (ab : ℝ × ℝ) : Prop :=
  let I := Set.Icc ab.1 ab.2
  let N := empiricalCount p x I
  let m := hoeffdingMargin K δ N
  0 < N ∧ empiricalLabelMean p x y I ∈ Set.Icc (ab.1 + m) (ab.2 - m)

lemma acceptsPopulation_def {n : ℕ} (K : ℕ) (δ : ℝ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳)
    (y : Fin n → ℝ) (ab : ℝ × ℝ) :
    acceptsPopulation K δ p x y ab ↔
      0 < empiricalCount p x (Set.Icc ab.1 ab.2) ∧
        empiricalLabelMean p x y (Set.Icc ab.1 ab.2) ∈
          Set.Icc (ab.1 + hoeffdingMargin K δ (empiricalCount p x (Set.Icc ab.1 ab.2)))
            (ab.2 - hoeffdingMargin K δ (empiricalCount p x (Set.Icc ab.1 ab.2))) :=
  Iff.rfl

/-- The population-mode `Calibration` procedure: filters `gridCandidates K` by
`acceptsPopulation`. -/
def calibrationPopulation {n : ℕ} (K : ℕ) (δ : ℝ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳)
    (y : Fin n → ℝ) : Finset (ℝ × ℝ) :=
  let _ := Classical.decPred (acceptsPopulation K δ p x y)
  (gridCandidates K).filter (acceptsPopulation K δ p x y)

lemma mem_calibrationPopulation_iff {n : ℕ} (K : ℕ) (δ : ℝ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳)
    (y : Fin n → ℝ) (ab : ℝ × ℝ) :
    ab ∈ calibrationPopulation K δ p x y ↔
      ab ∈ gridCandidates K ∧ acceptsPopulation K δ p x y ab := by
  classical
  simp [calibrationPopulation]

/-- Boundary-relaxed acceptance condition where the concentration margin is multiplied by
`1(a ≠ 0)` at the left endpoint and `1(b ≠ 1)` at the right endpoint. -/
def acceptsPopulationBoundary {n : ℕ} (K : ℕ) (δ : ℝ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳)
    (y : Fin n → ℝ) (ab : ℝ × ℝ) : Prop :=
  let I := Set.Icc ab.1 ab.2
  let N := empiricalCount p x I
  let m := hoeffdingMargin K δ N
  let mL := if ab.1 = 0 then (0 : ℝ) else m
  let mR := if ab.2 = 1 then (0 : ℝ) else m
  0 < N ∧ empiricalLabelMean p x y I ∈ Set.Icc (ab.1 + mL) (ab.2 - mR)

lemma acceptsPopulationBoundary_def {n : ℕ} (K : ℕ) (δ : ℝ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳)
    (y : Fin n → ℝ) (ab : ℝ × ℝ) :
    acceptsPopulationBoundary K δ p x y ab ↔
      0 < empiricalCount p x (Set.Icc ab.1 ab.2) ∧
        empiricalLabelMean p x y (Set.Icc ab.1 ab.2) ∈
          Set.Icc
            (ab.1 + if ab.1 = 0 then (0 : ℝ) else
              hoeffdingMargin K δ (empiricalCount p x (Set.Icc ab.1 ab.2)))
            (ab.2 - if ab.2 = 1 then (0 : ℝ) else
              hoeffdingMargin K δ (empiricalCount p x (Set.Icc ab.1 ab.2))) :=
  Iff.rfl

/-- The boundary-relaxed `Calibration` procedure of population-mode PICPI construction. -/
def calibrationPopulationBoundary {n : ℕ} (K : ℕ) (δ : ℝ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳)
    (y : Fin n → ℝ) : Finset (ℝ × ℝ) :=
  let _ := Classical.decPred (acceptsPopulationBoundary K δ p x y)
  (gridCandidates K).filter (acceptsPopulationBoundary K δ p x y)

lemma mem_calibrationPopulationBoundary_iff {n : ℕ} (K : ℕ) (δ : ℝ) (p : 𝒳 → ℝ)
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (ab : ℝ × ℝ) :
    ab ∈ calibrationPopulationBoundary K δ p x y ↔
      ab ∈ gridCandidates K ∧ acceptsPopulationBoundary K δ p x y ab := by
  classical
  simp [calibrationPopulationBoundary]

/-- Every interval accepted by `calibrationPopulation` is also accepted by
`calibrationPopulationBoundary`. -/
lemma calibrationPopulation_subset_calibrationPopulationBoundary {n : ℕ} (K : ℕ) (δ : ℝ)
    (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    calibrationPopulation K δ p x y ⊆ calibrationPopulationBoundary K δ p x y := by
  intro ab hab
  rw [mem_calibrationPopulation_iff] at hab
  rw [mem_calibrationPopulationBoundary_iff]
  refine ⟨hab.1, hab.2.1, ?_, ?_⟩
  · have hm := hoeffdingMargin_nonneg K δ (empiricalCount p x (Set.Icc ab.1 ab.2))
    split_ifs <;> linarith [hab.2.2.1]
  · have hm := hoeffdingMargin_nonneg K δ (empiricalCount p x (Set.Icc ab.1 ab.2))
    split_ifs <;> linarith [hab.2.2.2]

/-- The `Inference` procedure of population-mode PICPI construction: given a collection `ℐ` of
intervals and a covariate input `x₀`, returns the intervals `[a, b] ∈ ℐ` containing `p(x₀)` of
minimal length `b - a`. -/
def inferencePopulation (ℐ : Finset (ℝ × ℝ)) (p : 𝒳 → ℝ) (x₀ : 𝒳) : Finset (ℝ × ℝ) :=
  let _ := Classical.decPred fun ab : ℝ × ℝ ↦ p x₀ ∈ Set.Icc ab.1 ab.2
  let containing := ℐ.filter fun ab ↦ p x₀ ∈ Set.Icc ab.1 ab.2
  let _ := Classical.decPred fun ab : ℝ × ℝ ↦ ∀ cd ∈ containing, ab.2 - ab.1 ≤ cd.2 - cd.1
  containing.filter fun ab ↦ ∀ cd ∈ containing, ab.2 - ab.1 ≤ cd.2 - cd.1

lemma mem_inferencePopulation_iff {ℐ : Finset (ℝ × ℝ)} {p : 𝒳 → ℝ} {x₀ : 𝒳} {ab : ℝ × ℝ} :
    ab ∈ inferencePopulation ℐ p x₀ ↔
      ab ∈ ℐ ∧ p x₀ ∈ Set.Icc ab.1 ab.2 ∧
        ∀ cd ∈ ℐ, p x₀ ∈ Set.Icc cd.1 cd.2 → ab.2 - ab.1 ≤ cd.2 - cd.1 := by
  classical
  simp [inferencePopulation, and_assoc]

lemma inferencePopulation_subset (ℐ : Finset (ℝ × ℝ)) (p : 𝒳 → ℝ) (x₀ : 𝒳) :
    inferencePopulation ℐ p x₀ ⊆ ℐ := fun _ hab ↦ (mem_inferencePopulation_iff.mp hab).1

lemma inferencePopulation_nonempty_of_exists {ℐ : Finset (ℝ × ℝ)} {p : 𝒳 → ℝ} {x₀ : 𝒳}
    (h : ∃ ab ∈ ℐ, p x₀ ∈ Set.Icc ab.1 ab.2) :
    (inferencePopulation ℐ p x₀).Nonempty := by
  classical
  set containing := ℐ.filter fun ab ↦ p x₀ ∈ Set.Icc ab.1 ab.2
  have hne : containing.Nonempty := by
    rcases h with ⟨ab, hab, hp⟩
    exact ⟨ab, Finset.mem_filter.mpr ⟨hab, hp⟩⟩
  obtain ⟨ab₀, hab₀, hmin⟩ := containing.exists_minimalFor (fun ab : ℝ × ℝ ↦ ab.2 - ab.1) hne
  refine ⟨ab₀, mem_inferencePopulation_iff.mpr ⟨(Finset.mem_filter.mp hab₀).1,
    (Finset.mem_filter.mp hab₀).2, fun cd hcd hcd_mem ↦ ?_⟩⟩
  by_contra! hlt
  exact not_le_of_gt hlt (hmin (Finset.mem_filter.mpr ⟨hcd, hcd_mem⟩) hlt.le)

end PopulationAlgorithm

/-! ### Empirical-Mode Self-Consistency and Greedy Grid Partition -/

section EmpiricalMode

variable {𝒳 : Type*}

/-- An interval `I ⊆ ℝ` satisfies empirical self-consistency on observed data `{(x_k, y_k)}_{k=1}^n`
with respect to `p` if whenever at least one sample prediction falls in `I`, the empirical outcome
mean `empiricalLabelMean p x y I` lies in `I`. -/
def IsEmpiricalPICPI {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) (I : Set ℝ) : Prop :=
  0 < empiricalCount p x I → empiricalLabelMean p x y I ∈ I

@[simp]
lemma isEmpiricalPICPI_iff {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) (I : Set ℝ) :
    IsEmpiricalPICPI p x y I ↔ (0 < empiricalCount p x I → empiricalLabelMean p x y I ∈ I) :=
  Iff.rfl

/-- A finite collection `ℐ` of closed intervals `[a, b]` satisfies empirical self-consistency on
observed data `{(x_k, y_k)}_{k=1}^n` if every interval `[a, b] ∈ ℐ` is an empirical PICPI. -/
def IsEmpiricalPICPISet {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    (ℐ : Finset (ℝ × ℝ)) : Prop :=
  ∀ ab ∈ ℐ, IsEmpiricalPICPI p x y (Set.Icc ab.1 ab.2)

@[simp]
lemma isEmpiricalPICPISet_iff {n : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    (ℐ : Finset (ℝ × ℝ)) :
    IsEmpiricalPICPISet p x y ℐ ↔ ∀ ab ∈ ℐ, IsEmpiricalPICPI p x y (Set.Icc ab.1 ab.2) :=
  Iff.rfl

/-- Every interval returned by population-mode `calibrationPopulation` also satisfies empirical
self-consistency on the calibration sample. -/
theorem calibrationPopulation_isEmpiricalPICPISet {n : ℕ} (K : ℕ) (δ : ℝ) (p : 𝒳 → ℝ)
    (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    IsEmpiricalPICPISet p x y (calibrationPopulation K δ p x y) := by
  intro ab hab _hN
  rw [mem_calibrationPopulation_iff] at hab
  have hm := hoeffdingMargin_nonneg K δ (empiricalCount p x (Set.Icc ab.1 ab.2))
  exact ⟨by linarith [hab.2.2.1], by linarith [hab.2.2.2]⟩

/-- Any step endpoint `t_curr ∈ (t_prev, 1]` admitted by empirical calibration produces a half-open
bin `(t_prev, t_curr]` and remainder `(t_curr, 1]` that both satisfy empirical self-consistency. -/
theorem empirical_step_isEmpiricalPICPI {n : ℕ} {p : 𝒳 → ℝ} {x : Fin n → 𝒳} {y : Fin n → ℝ}
    {t_prev t_curr : ℝ}
    (h_bin : empiricalLabelMean p x y (Set.Ioc t_prev t_curr) ∈ Set.Ioc t_prev t_curr)
    (h_rem : empiricalLabelMean p x y (Set.Ioc t_curr 1) ∈ Set.Ioc t_curr 1) :
    IsEmpiricalPICPI p x y (Set.Ioc t_prev t_curr) ∧
      IsEmpiricalPICPI p x y (Set.Ioc t_curr 1) :=
  ⟨fun _ ↦ h_bin, fun _ ↦ h_rem⟩

/-- Single-step predicate for empirical-mode grid calibration: `j` is a valid next grid index
after `s` if `(s / K, j / K]` and (when `j < K`) the remainder `(j / K, 1]` are empirically
self-consistent. -/
def empiricalGridStepValid {n : ℕ} (K : ℕ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    (s j : ℕ) : Prop :=
  IsEmpiricalPICPI p x y (Set.Ioc ((s : ℝ) / (K : ℝ)) ((j : ℝ) / (K : ℝ))) ∧
    (j = K ∨ IsEmpiricalPICPI p x y (Set.Ioc ((j : ℝ) / (K : ℝ)) 1))

/-- Greedy selection of the smallest valid next grid endpoint `j ∈ (s, K]` in empirical-mode
calibration, defaulting to `K` when no earlier grid endpoint qualifies. -/
def empiricalGridNext {n : ℕ} (K : ℕ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    (s : ℕ) : ℕ :=
  let _ := Classical.decPred (empiricalGridStepValid K p x y s)
  let valid := (Finset.Ioc s K).filter (empiricalGridStepValid K p x y s)
  if h : valid.Nonempty then valid.min' h else K

lemma empiricalGridNext_gt {n : ℕ} {K : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    {s : ℕ} (hs : s < K) :
    s < empiricalGridNext K p x y s ∧ empiricalGridNext K p x y s ≤ K := by
  classical
  unfold empiricalGridNext
  dsimp only
  split_ifs with h
  · have hmem := Finset.mem_filter.mp (Finset.min'_mem _ h)
    exact Finset.mem_Ioc.mp hmem.1
  · exact ⟨hs, le_rfl⟩

lemma empiricalGridNext_step_valid {n : ℕ} {K : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    {s : ℕ} (hs : s < K) (h_tail : IsEmpiricalPICPI p x y (Set.Ioc ((s : ℝ) / (K : ℝ)) 1)) :
    empiricalGridStepValid K p x y s (empiricalGridNext K p x y s) := by
  classical
  unfold empiricalGridNext
  dsimp only
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · refine ⟨?_, Or.inl rfl⟩
    intro hN
    have hK0 : K ≠ 0 := by omega
    have hK_div : ((K : ℝ) / (K : ℝ)) = 1 := div_self (Nat.cast_ne_zero.mpr hK0)
    rw [hK_div]
    exact h_tail (hK_div ▸ hN)

/-- Recursive index-pair partition `(s_0, s_1), (s_1, s_2), ..., (s_{m-1}, K)` produced by greedy
empirical-mode grid calibration starting from index `s ≤ K`. -/
def empiricalGridPairsAux {n : ℕ} (K : ℕ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    (s : ℕ) : List (ℕ × ℕ) :=
  if _hs : s < K then
    let j := empiricalGridNext K p x y s
    (s, j) :: empiricalGridPairsAux K p x y j
  else []
termination_by K - s
decreasing_by
  exact Nat.sub_lt_sub_left ‹_› (empiricalGridNext_gt p x y ‹_›).1

/-- Empirical-mode `Calibration` procedure over the `K`-discretized grid of `(0, 1]`, returning
consecutive half-open bins `(a, b]` represented as endpoint pairs `(a, b)`. -/
def empiricalGridCalibration {n : ℕ} (K : ℕ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    List (ℝ × ℝ) :=
  (empiricalGridPairsAux K p x y 0).map fun ij ↦
    ((ij.1 : ℝ) / (K : ℝ), (ij.2 : ℝ) / (K : ℝ))

private lemma empiricalGridPairsAux_partition_aux {n : ℕ} (K : ℕ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳)
    (y : Fin n → ℝ) :
    ∀ d s : ℕ, s ≤ K → K - s = d →
      (∀ ij ∈ empiricalGridPairsAux K p x y s, s ≤ ij.1 ∧ ij.1 < ij.2 ∧ ij.2 ≤ K) ∧
      (∀ t : ℕ, s < t → t ≤ K →
        ∃! ij, ij ∈ empiricalGridPairsAux K p x y s ∧ ij.1 < t ∧ t ≤ ij.2) ∧
      (IsEmpiricalPICPI p x y (Set.Ioc ((s : ℝ) / (K : ℝ)) 1) →
        ∀ ij ∈ empiricalGridPairsAux K p x y s,
          IsEmpiricalPICPI p x y (Set.Ioc ((ij.1 : ℝ) / (K : ℝ)) ((ij.2 : ℝ) / (K : ℝ)))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro s _hs hds
    by_cases hsK : s < K
    · set j := empiricalGridNext K p x y s
      have hj_gt : s < j ∧ j ≤ K := empiricalGridNext_gt p x y hsK
      have h_eq : empiricalGridPairsAux K p x y s =
          (s, j) :: empiricalGridPairsAux K p x y j := by
        rw [empiricalGridPairsAux, dite_eq_left_of_eq_true (eq_true hsK)]
      obtain ⟨ih_bounds, ih_uniq, ih_picpi⟩ :=
        ih (K - j) (hds ▸ Nat.sub_lt_sub_left hsK hj_gt.1) j hj_gt.2 rfl
      rw [h_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro ij hij
        rcases List.mem_cons.mp hij with rfl | hij_tail
        · exact ⟨le_rfl, hj_gt⟩
        · obtain ⟨h1, h2, h3⟩ := ih_bounds ij hij_tail
          exact ⟨hj_gt.1.le.trans h1, h2, h3⟩
      · intro t hst htK
        by_cases htj : t ≤ j
        · refine ⟨(s, j), ⟨List.mem_cons_self, hst, htj⟩, ?_⟩
          rintro ab ⟨hab_mem, hab1, _⟩
          rcases List.mem_cons.mp hab_mem with rfl | hab_tail
          · rfl
          · exact False.elim (by have := (ih_bounds ab hab_tail).1; omega)
        · push Not at htj
          obtain ⟨ij, ⟨hij_mem, hij1, hij2⟩, hij_uniq⟩ := ih_uniq t htj htK
          refine ⟨ij, ⟨List.mem_cons_of_mem _ hij_mem, hij1, hij2⟩, ?_⟩
          rintro ab ⟨hab_mem, hab1, hab2⟩
          rcases List.mem_cons.mp hab_mem with rfl | hab_tail
          · exact False.elim (by omega)
          · exact hij_uniq ab ⟨hab_tail, hab1, hab2⟩
      · intro h_tail ij hij
        have h_step := empiricalGridNext_step_valid p x y hsK h_tail
        rcases List.mem_cons.mp hij with rfl | hij_tail
        · exact h_step.1
        · rcases h_step.2 with hjK | hj_tail
          · rw [show j = K from hjK] at hij_tail
            have h_nil : empiricalGridPairsAux K p x y K = [] := by
              rw [empiricalGridPairsAux, dite_eq_right_of_eq_false (eq_false (lt_irrefl K))]
            rw [h_nil] at hij_tail
            cases hij_tail
          · exact ih_picpi hj_tail ij hij_tail
    · have hs_eq : s = K := by omega
      have h_nil : empiricalGridPairsAux K p x y s = [] := by
        rw [empiricalGridPairsAux, dite_eq_right_of_eq_false (eq_false hsK)]
      rw [h_nil]
      exact ⟨(fun _ hij ↦ nomatch hij), (fun t hst htK ↦ False.elim (by omega)),
        (fun _ _ hij ↦ nomatch hij)⟩

/-- Every interval `(a, b]` returned by `empiricalGridCalibration` satisfies `0 ≤ a < b ≤ 1`. -/
lemma empiricalGridCalibration_bounds {n K : ℕ} (hK : 0 < K) (p : 𝒳 → ℝ) (x : Fin n → 𝒳)
    (y : Fin n → ℝ) {ab : ℝ × ℝ} (hab : ab ∈ empiricalGridCalibration K p x y) :
    0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1 := by
  unfold empiricalGridCalibration at hab
  rcases List.mem_map.mp hab with ⟨ij, hij, rfl⟩
  have hb := (empiricalGridPairsAux_partition_aux K p x y K 0 (Nat.zero_le K) rfl).1 ij hij
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  exact ⟨by positivity, div_lt_div_of_pos_right (Nat.cast_lt.mpr hb.2.1) hKpos,
    (div_le_one hKpos).mpr (Nat.cast_le.mpr hb.2.2)⟩

/-- `empiricalGridCalibration` forms a partition of `(0, 1]` into half-open bins `(a, b]`: every
`z ∈ (0, 1]` belongs to a unique interval in `empiricalGridCalibration K p x y`. -/
theorem empiricalGridCalibration_partition {n K : ℕ} (hK : 0 < K) (p : 𝒳 → ℝ) (x : Fin n → 𝒳)
    (y : Fin n → ℝ) {z : ℝ} (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    ∃! ab, ab ∈ empiricalGridCalibration K p x y ∧ z ∈ Set.Ioc ab.1 ab.2 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set t := Nat.ceil (z * (K : ℝ))
  have ht_pos : 0 < t := Nat.ceil_pos.mpr (mul_pos hz.1 hKpos)
  have ht_le : t ≤ K := Nat.ceil_le.mpr (by nlinarith [hz.2])
  obtain ⟨ij, ⟨hij_mem, hij1, hij2⟩, hij_uniq⟩ :=
    (empiricalGridPairsAux_partition_aux K p x y K 0 (Nat.zero_le K) rfl).2.1 t ht_pos ht_le
  have h_mem_iff : ∀ a b : ℕ, (a : ℝ) / (K : ℝ) < z ∧ z ≤ (b : ℝ) / (K : ℝ) ↔ a < t ∧ t ≤ b := by
    intro a b
    rw [div_lt_iff₀ hKpos, le_div_iff₀ hKpos, ← Nat.lt_ceil, ← Nat.ceil_le]
  refine ⟨((ij.1 : ℝ) / (K : ℝ), (ij.2 : ℝ) / (K : ℝ)),
    ⟨List.mem_map_of_mem hij_mem, (h_mem_iff ij.1 ij.2).mpr ⟨hij1, hij2⟩⟩, ?_⟩
  rintro ab ⟨hab_mem, hab_Ioc⟩
  unfold empiricalGridCalibration at hab_mem
  rcases List.mem_map.mp hab_mem with ⟨cd, hcd_mem, rfl⟩
  have hcd_t := (h_mem_iff cd.1 cd.2).mp hab_Ioc
  rw [hij_uniq cd ⟨hcd_mem, hcd_t.1, hcd_t.2⟩]

/-- When `(0, 1]` satisfies empirical self-consistency (which holds whenever `y k ≤ 1` for all `k`
and `0 < empiricalLabelSum p x y (Set.Ioc 0 1)`), every bin returned by `empiricalGridCalibration`
satisfies empirical self-consistency. -/
theorem empiricalGridCalibration_isEmpiricalPICPI {n K : ℕ} (p : 𝒳 → ℝ) (x : Fin n → 𝒳)
    (y : Fin n → ℝ) (h_init : IsEmpiricalPICPI p x y (Set.Ioc (0 : ℝ) 1))
    {ab : ℝ × ℝ} (hab : ab ∈ empiricalGridCalibration K p x y) :
    IsEmpiricalPICPI p x y (Set.Ioc ab.1 ab.2) := by
  unfold empiricalGridCalibration at hab
  rcases List.mem_map.mp hab with ⟨ij, hij, rfl⟩
  have h_zero : IsEmpiricalPICPI p x y (Set.Ioc (((0 : ℕ) : ℝ) / (K : ℝ)) 1) := by
    simpa using h_init
  exact (empiricalGridPairsAux_partition_aux K p x y K 0 (Nat.zero_le K) rfl).2.2 h_zero ij hij

/-- Empirical self-consistency of `(0, 1]` holds whenever outcomes lie in `(-∞, 1]` and at least
one positive-outcome mass lies in `(0, 1]`. -/
lemma isEmpiricalPICPI_Ioc_zero_one {n : ℕ} {p : 𝒳 → ℝ} {x : Fin n → 𝒳} {y : Fin n → ℝ}
    (hy : ∀ k, y k ≤ 1) (h_sum : 0 < empiricalLabelSum p x y (Set.Ioc (0 : ℝ) 1)) :
    IsEmpiricalPICPI p x y (Set.Ioc (0 : ℝ) 1) := by
  intro hN
  rw [empiricalLabelMean_def]
  have hN_pos : (0 : ℝ) < empiricalCount p x (Set.Ioc 0 1) := Nat.cast_pos.mpr hN
  refine ⟨div_pos h_sum hN_pos, (div_le_one hN_pos).mpr ?_⟩
  rw [empiricalLabelSum_eq_sum_indicator, empiricalCount_eq_sum_indicator]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : p (x k) ∈ Set.Ioc (0 : ℝ) 1
  · simp [hk, hy k]
  · simp [hk]

/-- Empirical-mode `Inference` rule: given calibrated bins `ℐ` from `empiricalGridCalibration`,
returns the unique bin `(a, b) ∈ ℐ` containing `z` when `z ∈ (0, 1]`, defaulting to `(0, 1)`. -/
def empiricalGridInference (ℐ : List (ℝ × ℝ)) (z : ℝ) : ℝ × ℝ :=
  (ℐ.find? fun ab ↦ @decide (z ∈ Set.Ioc ab.1 ab.2) (Classical.propDecidable _)).getD (0, 1)

/-- For `z ∈ (0, 1]`, `empiricalGridInference` returns the unique interval in
`empiricalGridCalibration K p x y` containing `z`, and this interval satisfies empirical
self-consistency whenever `(0, 1]` does. -/
theorem empiricalGridInference_spec {n K : ℕ} (hK : 0 < K) (p : 𝒳 → ℝ) (x : Fin n → 𝒳)
    (y : Fin n → ℝ) {z : ℝ} (hz : z ∈ Set.Ioc (0 : ℝ) 1) :
    let ab := empiricalGridInference (empiricalGridCalibration K p x y) z
    ab ∈ empiricalGridCalibration K p x y ∧ z ∈ Set.Ioc ab.1 ab.2 ∧
      (IsEmpiricalPICPI p x y (Set.Ioc (0 : ℝ) 1) →
        IsEmpiricalPICPI p x y (Set.Ioc ab.1 ab.2)) := by
  set ℐ := empiricalGridCalibration K p x y
  obtain ⟨ab₀, hab₀, _⟩ := empiricalGridCalibration_partition hK p x y hz
  let pred : ℝ × ℝ → Bool := fun ab ↦ @decide (z ∈ Set.Ioc ab.1 ab.2) (Classical.propDecidable _)
  have h_find_ne : ℐ.find? pred ≠ none := by
    intro hnone
    rw [List.find?_eq_none] at hnone
    exact hnone ab₀ hab₀.1 (by simp only [pred, decide_eq_true_eq]; exact hab₀.2)
  obtain ⟨ab, hab_some⟩ := Option.ne_none_iff_exists'.mp h_find_ne
  have hab_mem : ab ∈ ℐ := List.mem_of_find?_eq_some hab_some
  have hab_z : z ∈ Set.Ioc ab.1 ab.2 := by
    have hs := List.find?_some hab_some
    simpa [pred] using hs
  have hab_eq : empiricalGridInference ℐ z = ab := by
    unfold empiricalGridInference
    change (ℐ.find? pred).getD (0, 1) = ab
    rw [hab_some]
    rfl
  refine ⟨hab_eq ▸ hab_mem, hab_eq ▸ hab_z, fun h_init ↦ ?_⟩
  rw [hab_eq]
  exact empiricalGridCalibration_isEmpiricalPICPI p x y h_init hab_mem

end EmpiricalMode

/-! ### Maximum-Coverage Disjoint Interval Selection -/

section DisjointCalibration

/-- Total covered length `∑_{[a, b] ∈ 𝒮} (b - a)` of a finite set of intervals `𝒮`. -/
def totalCoveredLength (𝒮 : Finset (ℝ × ℝ)) : ℝ :=
  ∑ ab ∈ 𝒮, (ab.2 - ab.1)

@[simp]
lemma totalCoveredLength_empty : totalCoveredLength ∅ = 0 := by
  simp [totalCoveredLength]

/-- A finite collection `𝒮` of endpoint pairs `(a, b)` represents pairwise disjoint closed
intervals `{[a, b] : (a, b) ∈ 𝒮}`. -/
def IsPairwiseDisjointIcc (𝒮 : Finset (ℝ × ℝ)) : Prop :=
  (𝒮 : Set (ℝ × ℝ)).PairwiseDisjoint fun ab ↦ Set.Icc ab.1 ab.2

lemma isPairwiseDisjointIcc_iff (𝒮 : Finset (ℝ × ℝ)) :
    IsPairwiseDisjointIcc 𝒮 ↔ (𝒮 : Set (ℝ × ℝ)).PairwiseDisjoint fun ab ↦ Set.Icc ab.1 ab.2 :=
  Iff.rfl

@[simp]
lemma isPairwiseDisjointIcc_empty : IsPairwiseDisjointIcc ∅ := by
  simp [IsPairwiseDisjointIcc]

/-- The family of all pairwise disjoint subcollections of intervals in `ℐ` of length at most `l`. -/
def validDisjointSubsets (l : ℝ) (ℐ : Finset (ℝ × ℝ)) : Finset (Finset (ℝ × ℝ)) :=
  let _ := Classical.decPred IsPairwiseDisjointIcc
  (ℐ.filter fun ab ↦ ab.2 - ab.1 ≤ l).powerset.filter IsPairwiseDisjointIcc

lemma empty_mem_validDisjointSubsets (l : ℝ) (ℐ : Finset (ℝ × ℝ)) :
    ∅ ∈ validDisjointSubsets l ℐ := by
  classical
  simp [validDisjointSubsets]

lemma validDisjointSubsets_nonempty (l : ℝ) (ℐ : Finset (ℝ × ℝ)) :
    (validDisjointSubsets l ℐ).Nonempty :=
  ⟨∅, empty_mem_validDisjointSubsets l ℐ⟩

lemma mem_validDisjointSubsets_iff {l : ℝ} {ℐ 𝒮 : Finset (ℝ × ℝ)} :
    𝒮 ∈ validDisjointSubsets l ℐ ↔
      𝒮 ⊆ ℐ ∧ (∀ ab ∈ 𝒮, ab.2 - ab.1 ≤ l) ∧ IsPairwiseDisjointIcc 𝒮 := by
  classical
  simp only [validDisjointSubsets, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_iff]
  aesop

/-- Boolean right-endpoint comparator `a.2 ≤ b.2` for sorting candidate intervals. -/
def rightEndpointLE (a b : ℝ × ℝ) : Bool :=
  let _ := Classical.propDecidable
  decide (a.2 ≤ b.2)

/-- Strict predecessor suffix (`e_i < s_j`) in descending right-endpoint order for weighted
interval scheduling. -/
def maxCovPredStrict (x : ℝ × ℝ) (rest : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  let _ := Classical.propDecidable
  rest.dropWhile fun y ↦ decide (x.1 ≤ y.2)

private lemma maxCovPredStrict_sublist (x : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    List.Sublist (maxCovPredStrict x rest) rest :=
  List.dropWhile_sublist _

private lemma mem_maxCovPredStrict_lt {x y : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (hpw : rest.Pairwise fun a b ↦ b.2 ≤ a.2) (hy : y ∈ maxCovPredStrict x rest) :
    y.2 < x.1 := by
  induction rest with
  | nil => simp [maxCovPredStrict] at hy
  | cons z zs ih =>
    unfold maxCovPredStrict at hy
    rw [List.dropWhile_cons] at hy
    split_ifs at hy with hz
    · exact ih hpw.tail hy
    · have hzx : z.2 < x.1 := by
        let _ := Classical.propDecidable
        simpa [decide_eq_true_eq, not_le] using hz
      rcases List.mem_cons.mp hy with rfl | hy_zs
      · exact hzx
      · exact lt_of_le_of_lt (List.rel_of_pairwise_cons hpw hy_zs) hzx

private lemma sublist_maxCovPredStrict {x : ℝ × ℝ} {S rest : List (ℝ × ℝ)}
    (hS : List.Sublist S rest) (hlt : ∀ y ∈ S, y.2 < x.1) :
    List.Sublist S (maxCovPredStrict x rest) := by
  induction rest generalizing S with
  | nil =>
    cases hS
    simp [maxCovPredStrict]
  | cons z zs ih =>
    unfold maxCovPredStrict
    rw [List.dropWhile_cons]
    split_ifs with hz
    · have hxz : x.1 ≤ z.2 := by
        let _ := Classical.propDecidable
        simpa [decide_eq_true_eq] using hz
      cases hS with
      | cons _ hS' => exact ih hS' hlt
      | cons_cons _ hS' => exact absurd (hlt z (by simp)) (not_lt.mpr hxz)
    · exact hS

/-- Optimal total length achievable by strictly disjoint sublists of `rev`. -/
def maxCovOpt : List (ℝ × ℝ) → ℝ
  | [] => 0
  | x :: rest =>
    max ((x.2 - x.1) + maxCovOpt (maxCovPredStrict x rest)) (maxCovOpt rest)
termination_by rev => rev.length
decreasing_by
  · exact Nat.lt_succ_of_le (maxCovPredStrict_sublist _ _).length_le
  · exact Nat.lt_succ_of_le le_rfl

private lemma maxCovOpt_cons (x : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    maxCovOpt (x :: rest) =
      max ((x.2 - x.1) + maxCovOpt (maxCovPredStrict x rest)) (maxCovOpt rest) := by
  rw [maxCovOpt.eq_2]

/-- Dynamic programming backtracking step recovering a maximum-coverage strictly disjoint list of
intervals from `rev`. -/
def maxCovBacktrack : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | x :: rest =>
    let _ := Classical.propDecidable
    let compat := maxCovPredStrict x rest
    if (x.2 - x.1) + maxCovOpt compat > maxCovOpt rest then
      x :: maxCovBacktrack compat
    else
      maxCovBacktrack rest
termination_by rev => rev.length
decreasing_by
  · exact Nat.lt_succ_of_le (maxCovPredStrict_sublist _ _).length_le
  · exact Nat.lt_succ_of_le le_rfl

private lemma maxCovBacktrack_cons (x : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    maxCovBacktrack (x :: rest) =
      let _ := Classical.propDecidable
      if (x.2 - x.1) + maxCovOpt (maxCovPredStrict x rest) > maxCovOpt rest then
        x :: maxCovBacktrack (maxCovPredStrict x rest)
      else
        maxCovBacktrack rest := by
  rw [maxCovBacktrack.eq_2]

private lemma maxCovBacktrack_sublist (rev : List (ℝ × ℝ)) :
    List.Sublist (maxCovBacktrack rev) rev := by
  suffices h : ∀ k : ℕ, ∀ r : List (ℝ × ℝ), r.length ≤ k →
      List.Sublist (maxCovBacktrack r) r from
    h rev.length rev le_rfl
  intro k
  induction k with
  | zero =>
    intro r hr
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr)
    rw [maxCovBacktrack.eq_1]
  | succ k ih =>
    intro r hr
    cases r with
    | nil =>
      rw [maxCovBacktrack.eq_1]
    | cons x rest =>
      have hrest : rest.length ≤ k := Nat.le_of_lt_succ hr
      have hcompat : (maxCovPredStrict x rest).length ≤ k :=
        (maxCovPredStrict_sublist x rest).length_le.trans hrest
      rw [maxCovBacktrack_cons]
      split_ifs
      · exact .cons_cons x ((ih _ hcompat).trans (maxCovPredStrict_sublist x rest))
      · exact .cons x (ih _ hrest)

private lemma maxCovBacktrack_sum (rev : List (ℝ × ℝ)) :
    ((maxCovBacktrack rev).map fun ab ↦ ab.2 - ab.1).sum = maxCovOpt rev := by
  suffices h : ∀ k : ℕ, ∀ r : List (ℝ × ℝ), r.length ≤ k →
      ((maxCovBacktrack r).map fun ab ↦ ab.2 - ab.1).sum = maxCovOpt r from
    h rev.length rev le_rfl
  intro k
  induction k with
  | zero =>
    intro r hr
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr)
    rw [maxCovBacktrack.eq_1, maxCovOpt.eq_1]
    rfl
  | succ k ih =>
    intro r hr
    cases r with
    | nil =>
      rw [maxCovBacktrack.eq_1, maxCovOpt.eq_1]
      rfl
    | cons x rest =>
      have hrest : rest.length ≤ k := Nat.le_of_lt_succ hr
      have hcompat : (maxCovPredStrict x rest).length ≤ k :=
        (maxCovPredStrict_sublist x rest).length_le.trans hrest
      rw [maxCovBacktrack_cons, maxCovOpt_cons]
      split_ifs with hgt
      · simp only [List.map_cons, List.sum_cons, ih _ hcompat]
        rw [max_eq_left hgt.le]
      · rw [ih _ hrest, max_eq_right (not_lt.mp hgt)]

private lemma maxCovBacktrack_pairwise (rev : List (ℝ × ℝ))
    (hpw : rev.Pairwise fun a b ↦ b.2 ≤ a.2) :
    (maxCovBacktrack rev).Pairwise fun a b ↦ b.2 < a.1 := by
  suffices h : ∀ k : ℕ, ∀ r : List (ℝ × ℝ), r.length ≤ k →
      (r.Pairwise fun a b ↦ b.2 ≤ a.2) → (maxCovBacktrack r).Pairwise fun a b ↦ b.2 < a.1 from
    h rev.length rev le_rfl hpw
  intro k
  induction k with
  | zero =>
    intro r hr _
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr)
    rw [maxCovBacktrack.eq_1]
    exact List.Pairwise.nil
  | succ k ih =>
    intro r hr hpw_r
    cases r with
    | nil =>
      rw [maxCovBacktrack.eq_1]
      exact List.Pairwise.nil
    | cons x rest =>
      have hrest : rest.length ≤ k := Nat.le_of_lt_succ hr
      have hcompat : (maxCovPredStrict x rest).length ≤ k :=
        (maxCovPredStrict_sublist x rest).length_le.trans hrest
      rw [maxCovBacktrack_cons]
      split_ifs
      · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih _ hcompat
          (hpw_r.tail.sublist (maxCovPredStrict_sublist x rest))⟩
        exact mem_maxCovPredStrict_lt hpw_r.tail ((maxCovBacktrack_sublist _).mem hy)
      · exact ih _ hrest hpw_r.tail

private lemma sum_sublist_le_maxCovOpt (rev : List (ℝ × ℝ))
    (hpw : rev.Pairwise fun a b ↦ b.2 ≤ a.2) (h_ord : ∀ x ∈ rev, x.1 ≤ x.2)
    {S : List (ℝ × ℝ)} (hS_sub : List.Sublist S rev)
    (hS_disj : S.Pairwise fun a b ↦ Disjoint (Set.Icc a.1 a.2) (Set.Icc b.1 b.2)) :
    (S.map fun ab ↦ ab.2 - ab.1).sum ≤ maxCovOpt rev := by
  suffices h : ∀ k : ℕ, ∀ r s : List (ℝ × ℝ), r.length ≤ k →
      (r.Pairwise fun a b ↦ b.2 ≤ a.2) → (∀ x ∈ r, x.1 ≤ x.2) → List.Sublist s r →
      (s.Pairwise fun a b ↦ Disjoint (Set.Icc a.1 a.2) (Set.Icc b.1 b.2)) →
      (s.map fun ab ↦ ab.2 - ab.1).sum ≤ maxCovOpt r from
    h rev.length rev S le_rfl hpw h_ord hS_sub hS_disj
  intro k
  induction k with
  | zero =>
    intro r s hr _ _ hs_sub _
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr)
    cases hs_sub
    rw [maxCovOpt.eq_1]
    simp
  | succ k ih =>
    intro r s hr hpw_r hord_r hs_sub hs_disj
    cases r with
    | nil =>
      cases hs_sub
      rw [maxCovOpt.eq_1]
      simp
    | cons x rest =>
      have hrest : rest.length ≤ k := Nat.le_of_lt_succ hr
      have hord_rest : ∀ y ∈ rest, y.1 ≤ y.2 := fun y hy ↦ hord_r y (by simp [hy])
      rw [maxCovOpt_cons]
      cases s with
      | nil =>
        have h0 : (([] : List (ℝ × ℝ)).map fun ab ↦ ab.2 - ab.1).sum = 0 := rfl
        rw [h0]
        exact (ih rest [] hrest hpw_r.tail hord_rest (List.nil_sublist rest)
          List.Pairwise.nil).trans (le_max_right _ _)
      | cons y₀ s' =>
        cases hs_sub with
        | cons _ hs' =>
          exact (ih rest (y₀ :: s') hrest hpw_r.tail hord_rest hs' hs_disj).trans
            (le_max_right _ _)
        | cons_cons _ hs' =>
          have hlt : ∀ y ∈ s', y.2 < x.1 := by
            intro y hy
            have hy_rest : y ∈ rest := hs'.mem hy
            have hy_le_x : y.2 ≤ x.2 := List.rel_of_pairwise_cons hpw_r hy_rest
            have hy_le : y.1 ≤ y.2 := hord_rest y hy_rest
            have hdisj := List.rel_of_pairwise_cons hs_disj hy
            by_contra! hle
            exact Set.disjoint_left.mp hdisj ⟨hle, hy_le_x⟩ ⟨hy_le, le_rfl⟩
          have hs_compat := sublist_maxCovPredStrict hs' hlt
          have hcompat_len : (maxCovPredStrict x rest).length ≤ k :=
            (maxCovPredStrict_sublist x rest).length_le.trans hrest
          have ih_compat := ih _ s' hcompat_len
            (hpw_r.tail.sublist (maxCovPredStrict_sublist x rest))
            (fun y hy ↦ hord_rest y ((maxCovPredStrict_sublist x rest).mem hy))
            hs_compat hs_disj.tail
          simp only [List.map_cons, List.sum_cons]
          exact (add_le_add le_rfl ih_compat).trans (le_max_left _ _)

/-- Boolean admissibility predicate checking `a ≤ b` and `b - a ≤ l`. -/
def validIntervalLengthBool (l : ℝ) (ab : ℝ × ℝ) : Bool :=
  let _ := Classical.propDecidable
  decide (ab.1 ≤ ab.2 ∧ ab.2 - ab.1 ≤ l)

/-- Candidate intervals `[s, e] ∈ ℐ` of length at most `l`, sorted in nonincreasing order of
right endpoint `e`. -/
def sortedDescCandidates (l : ℝ) (ℐ : Finset (ℝ × ℝ)) : List (ℝ × ℝ) :=
  let filtered := ℐ.toList.filter (validIntervalLengthBool l)
  (filtered.mergeSort rightEndpointLE).reverse

private lemma sortedDescCandidates_nodup (l : ℝ) (ℐ : Finset (ℝ × ℝ)) :
    (sortedDescCandidates l ℐ).Nodup := by
  unfold sortedDescCandidates
  rw [List.nodup_reverse]
  exact ((List.mergeSort_perm _ rightEndpointLE).nodup_iff).mpr
    ((Finset.nodup_toList ℐ).filter _)

private lemma sortedDescCandidates_pairwise (l : ℝ) (ℐ : Finset (ℝ × ℝ)) :
    (sortedDescCandidates l ℐ).Pairwise fun a b ↦ b.2 ≤ a.2 := by
  unfold sortedDescCandidates
  rw [List.pairwise_reverse]
  have hsort :
      ((ℐ.toList.filter (validIntervalLengthBool l)).mergeSort rightEndpointLE).Pairwise
        (fun a b ↦ rightEndpointLE a b = true) := by
    refine List.pairwise_mergeSort (fun a b c hab hbc ↦ ?_) (fun a b ↦ ?_) _
    · simp only [rightEndpointLE, decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc
    · simp only [rightEndpointLE, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total a.2 b.2
  refine hsort.imp ?_
  intro a b hab
  simpa [rightEndpointLE, decide_eq_true_eq] using hab

private lemma mem_sortedDescCandidates_iff {l : ℝ} {ℐ : Finset (ℝ × ℝ)} {ab : ℝ × ℝ} :
    ab ∈ sortedDescCandidates l ℐ ↔ ab ∈ ℐ ∧ ab.1 ≤ ab.2 ∧ ab.2 - ab.1 ≤ l := by
  unfold sortedDescCandidates
  rw [List.mem_reverse, (List.mergeSort_perm _ rightEndpointLE).mem_iff, List.mem_filter,
    Finset.mem_toList]
  let _ := Classical.propDecidable
  simp only [validIntervalLengthBool, decide_eq_true_eq]

private lemma mem_toFinset_classical {l : List (ℝ × ℝ)} {x : ℝ × ℝ} :
    x ∈ @List.toFinset _ (Classical.decEq _) l ↔ x ∈ l :=
  @List.mem_toFinset _ (Classical.decEq _) l x

private lemma sum_toFinset_classical (f : ℝ × ℝ → ℝ) {l : List (ℝ × ℝ)} (hl : l.Nodup) :
    (@List.toFinset _ (Classical.decEq _) l).sum f = (l.map f).sum :=
  @List.sum_toFinset _ _ (Classical.decEq _) _ f l hl

private lemma pairwise_rel_or {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} {a b : α}, l.Pairwise R → a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => absurd ha (List.not_mem_nil)
  | x :: xs, a, b, hpw, ha, hb, hne => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact Or.inl (List.rel_of_pairwise_cons hpw hb')
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr (List.rel_of_pairwise_cons hpw ha')
      · exact pairwise_rel_or hpw.tail ha' hb' hne

/-- `disjointCalibration l ℐ` implements the sorted weighted interval scheduling dynamic
programming procedure (`\label{alg:max_coverage_intervals}`, `\label{app:alg}`) with strict
closed-interval compatibility (`e_i < s_j`): it filters `ℐ` to valid intervals `[s, e]` of length
at most `l`, sorts by right endpoint, computes `maxCovOpt`, and backtracks via `maxCovBacktrack` to
return a strictly pairwise disjoint subcollection maximizing total covered length. -/
def disjointCalibration (l : ℝ) (ℐ : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  @List.toFinset _ (Classical.decEq _) (maxCovBacktrack (sortedDescCandidates l ℐ))

/-- Every interval selected by `disjointCalibration l ℐ` belongs to `ℐ`. -/
theorem disjointCalibration_subset (l : ℝ) (ℐ : Finset (ℝ × ℝ)) :
    disjointCalibration l ℐ ⊆ ℐ := by
  intro ab hab
  unfold disjointCalibration at hab
  rw [mem_toFinset_classical] at hab
  exact (mem_sortedDescCandidates_iff.mp ((maxCovBacktrack_sublist _).mem hab)).1

/-- Every interval selected by `disjointCalibration l ℐ` has length at most `l`. -/
theorem disjointCalibration_length_le (l : ℝ) (ℐ : Finset (ℝ × ℝ)) :
    ∀ ab ∈ disjointCalibration l ℐ, ab.2 - ab.1 ≤ l := by
  intro ab hab
  unfold disjointCalibration at hab
  rw [mem_toFinset_classical] at hab
  exact (mem_sortedDescCandidates_iff.mp ((maxCovBacktrack_sublist _).mem hab)).2.2

/-- The intervals selected by `disjointCalibration l ℐ` are pairwise disjoint closed intervals. -/
theorem disjointCalibration_pairwiseDisjoint (l : ℝ) (ℐ : Finset (ℝ × ℝ)) :
    IsPairwiseDisjointIcc (disjointCalibration l ℐ) := by
  intro x hx y hy hne
  change Disjoint (Set.Icc x.1 x.2) (Set.Icc y.1 y.2)
  unfold disjointCalibration at hx hy
  rw [Finset.mem_coe, mem_toFinset_classical] at hx hy
  have hpw := maxCovBacktrack_pairwise (sortedDescCandidates l ℐ)
    (sortedDescCandidates_pairwise l ℐ)
  rcases pairwise_rel_or hpw hx hy hne with hxy | hyx
  · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    linarith [hz1.1, hz1.2, hz2.1, hz2.2]
  · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    linarith [hz1.1, hz1.2, hz2.1, hz2.2]

/-- If `ℐ` is a collection of PICPIs, then `disjointCalibration l ℐ` is a collection of pairwise
disjoint PICPIs of length at most `l`. -/
theorem disjointCalibration_isPICPISet {Ω 𝒳 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : 𝒳 → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (l : ℝ) {ℐ : Finset (ℝ × ℝ)}
    (hℐ : IsPICPISet μ p X Y ℐ) :
    IsPICPISet μ p X Y (disjointCalibration l ℐ) :=
  fun ab hab ↦ hℐ ab (disjointCalibration_subset l ℐ hab)

/-- `disjointCalibration l ℐ` attains the maximum total covered length among all pairwise disjoint
subcollections `𝒮 ⊆ ℐ` of intervals of length at most `l`. -/
theorem disjointCalibration_max_length (l : ℝ) (ℐ : Finset (ℝ × ℝ))
    {𝒮 : Finset (ℝ × ℝ)} (h𝒮_sub : 𝒮 ⊆ ℐ) (h𝒮_len : ∀ ab ∈ 𝒮, ab.2 - ab.1 ≤ l)
    (h𝒮_disj : IsPairwiseDisjointIcc 𝒮) :
    totalCoveredLength 𝒮 ≤ totalCoveredLength (disjointCalibration l ℐ) := by
  classical
  let rev := sortedDescCandidates l ℐ
  let 𝒮_pos := 𝒮.filter fun ab ↦ ab.1 ≤ ab.2
  have h𝒮_le_pos : totalCoveredLength 𝒮 ≤ totalCoveredLength 𝒮_pos := by
    unfold totalCoveredLength
    have hsplit : ∑ ab ∈ 𝒮, (ab.2 - ab.1) =
        ∑ ab ∈ 𝒮_pos, (ab.2 - ab.1) +
          ∑ ab ∈ (𝒮.filter fun ab ↦ ¬ ab.1 ≤ ab.2), (ab.2 - ab.1) := by
      simpa [𝒮_pos] using (Finset.sum_filter_add_sum_filter_not 𝒮 (fun ab ↦ ab.1 ≤ ab.2)
        (fun ab ↦ ab.2 - ab.1)).symm
    have hneg : ∑ ab ∈ (𝒮.filter fun ab ↦ ¬ ab.1 ≤ ab.2), (ab.2 - ab.1) ≤ 0 := by
      refine Finset.sum_nonpos fun ab hab ↦ ?_
      rw [Finset.mem_filter] at hab
      linarith
    linarith
  let S := rev.filter fun ab ↦ decide (ab ∈ 𝒮_pos)
  have hS_sub : List.Sublist S rev := List.filter_sublist
  have hrev_nodup : rev.Nodup := sortedDescCandidates_nodup l ℐ
  have hS_nodup : S.Nodup := hrev_nodup.sublist hS_sub
  have hS_fin : S.toFinset = 𝒮_pos := by
    ext ab
    simp only [S, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h ↦ h.2
    · intro hab
      have hab_mem : ab ∈ 𝒮 ∧ ab.1 ≤ ab.2 := Finset.mem_filter.mp hab
      exact ⟨mem_sortedDescCandidates_iff.mpr
        ⟨h𝒮_sub hab_mem.1, hab_mem.2, h𝒮_len ab hab_mem.1⟩, hab⟩
  have hS_disj : S.Pairwise fun a b ↦ Disjoint (Set.Icc a.1 a.2) (Set.Icc b.1 b.2) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hne : S[i] ≠ S[j] := hS_nodup.getElem_inj_iff.not.mpr hij.ne
    have hi_mem : S[i] ∈ 𝒮 := (Finset.mem_filter.mp (hS_fin ▸ List.mem_toFinset.mpr
      (List.getElem_mem hi))).1
    have hj_mem : S[j] ∈ 𝒮 := (Finset.mem_filter.mp (hS_fin ▸ List.mem_toFinset.mpr
      (List.getElem_mem hj))).1
    exact h𝒮_disj hi_mem hj_mem hne
  have h_sum_S : totalCoveredLength 𝒮_pos ≤ maxCovOpt rev := by
    rw [← hS_fin, totalCoveredLength, List.sum_toFinset _ hS_nodup]
    exact sum_sublist_le_maxCovOpt rev (sortedDescCandidates_pairwise l ℐ)
      (fun x hx ↦ (mem_sortedDescCandidates_iff.mp hx).2.1) hS_sub hS_disj
  have h_bt_nodup : (maxCovBacktrack rev).Nodup := hrev_nodup.sublist (maxCovBacktrack_sublist rev)
  have h_bt_sum : totalCoveredLength (disjointCalibration l ℐ) = maxCovOpt rev := by
    unfold totalCoveredLength disjointCalibration
    rw [sum_toFinset_classical _ h_bt_nodup, maxCovBacktrack_sum]
  exact h𝒮_le_pos.trans (h_sum_S.trans_eq h_bt_sum.symm)

/-- Literal predecessor suffix (`e_i ≤ s_j`) from `\label{alg:max_coverage_intervals}`. -/
def maxCovPredLiteral (x : ℝ × ℝ) (rest : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  let _ := Classical.propDecidable
  rest.dropWhile fun y ↦ decide (x.1 < y.2)

private lemma maxCovPredLiteral_sublist (x : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    List.Sublist (maxCovPredLiteral x rest) rest :=
  List.dropWhile_sublist _

/-- Optimal DP value under the literal `e_i ≤ s_j` rule in `\label{alg:max_coverage_intervals}`. -/
def maxCovOptLiteral : List (ℝ × ℝ) → ℝ
  | [] => 0
  | x :: rest =>
    max ((x.2 - x.1) + maxCovOptLiteral (maxCovPredLiteral x rest)) (maxCovOptLiteral rest)
termination_by rev => rev.length
decreasing_by
  · exact Nat.lt_succ_of_le (maxCovPredLiteral_sublist _ _).length_le
  · exact Nat.lt_succ_of_le le_rfl

/-- Backtracking under the literal `e_i ≤ s_j` rule in `\label{alg:max_coverage_intervals}`. -/
def maxCovBacktrackLiteral : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | x :: rest =>
    let _ := Classical.propDecidable
    let compat := maxCovPredLiteral x rest
    if (x.2 - x.1) + maxCovOptLiteral compat > maxCovOptLiteral rest then
      x :: maxCovBacktrackLiteral compat
    else
      maxCovBacktrackLiteral rest
termination_by rev => rev.length
decreasing_by
  · exact Nat.lt_succ_of_le (maxCovPredLiteral_sublist _ _).length_le
  · exact Nat.lt_succ_of_le le_rfl

/-- Literal weighted interval scheduling DP from `\label{alg:max_coverage_intervals}`
(`\label{app:alg}`) using the printed non-strict compatibility condition `e_i ≤ s_j`. -/
def disjointCalibrationLiteral (l : ℝ) (ℐ : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  @List.toFinset _ (Classical.decEq _) (maxCovBacktrackLiteral (sortedDescCandidates l ℐ))

/-- Counterexample against the literal `e_i ≤ s_j` compatibility condition in
`\label{alg:max_coverage_intervals}`: on `ℐ = {(0, 1/2), (1/2, 1)}` with `l = 1`, literal
`disjointCalibrationLiteral` retains both touching intervals (`totalCoveredLength = 1`), violating
`IsPairwiseDisjointIcc` and giving summed interval mass `2 > 1` on `p ≡ 1/2`, whereas repaired
`disjointCalibration` enforces strict closed-interval disjointness (`totalCoveredLength = 1/2`). -/
theorem disjointCalibrationLiteral_violates_disjointness :
    let ℐ : Finset (ℝ × ℝ) := {(0, 1 / 2), (1 / 2, 1)}
    ¬ IsPairwiseDisjointIcc (disjointCalibrationLiteral 1 ℐ) ∧
      totalCoveredLength (disjointCalibrationLiteral 1 ℐ) = 1 ∧
      IsPairwiseDisjointIcc (disjointCalibration 1 ℐ) ∧
      totalCoveredLength (disjointCalibration 1 ℐ) = 1 / 2 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (p : Unit → ℝ) (X : Ω → Unit),
        1 < ∑ ab ∈ disjointCalibrationLiteral 1 ℐ, predMass μ p X (Set.Icc ab.1 ab.2) := by
  classical
  let a : ℝ × ℝ := (0, 1 / 2)
  let b : ℝ × ℝ := (1 / 2, 1)
  let ℐ : Finset (ℝ × ℝ) := {a, b}
  have hab_ne : a ≠ b := by simp [a, b]
  have hrev_perm : (sortedDescCandidates 1 ℐ).Perm [b, a] := by
    refine (List.perm_ext_iff_of_nodup (sortedDescCandidates_nodup 1 ℐ)
      (by simp [hab_ne.symm])).mpr ?_
    intro x
    rw [mem_sortedDescCandidates_iff]
    simp only [ℐ, Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · rintro ⟨rfl | rfl, _, _⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨Or.inr rfl, by norm_num [b], by norm_num [b]⟩
      · exact ⟨Or.inl rfl, by norm_num [a], by norm_num [a]⟩
  have hrev_eq : sortedDescCandidates 1 ℐ = [b, a] := by
    have hlen : (sortedDescCandidates 1 ℐ).length = 2 := by simpa using hrev_perm.length_eq
    match h : sortedDescCandidates 1 ℐ, hlen with
    | [u, v], _ =>
      have hpw := h ▸ sortedDescCandidates_pairwise 1 ℐ
      have h_uv_le : v.2 ≤ u.2 := List.rel_of_pairwise_cons hpw (by simp)
      have hu_mem : u ∈ [b, a] := hrev_perm.mem_iff.mp (by simp [h])
      have hv_mem : v ∈ [b, a] := hrev_perm.mem_iff.mp (by simp [h])
      have h_nodup : [u, v].Nodup := h ▸ sortedDescCandidates_nodup 1 ℐ
      rcases List.mem_pair.mp hu_mem with rfl | rfl
      · rcases List.mem_pair.mp hv_mem with rfl | rfl
        · simp at h_nodup
        · rfl
      · rcases List.mem_pair.mp hv_mem with rfl | rfl
        · norm_num [a, b] at h_uv_le
        · simp at h_nodup
  have h_bt_lit : maxCovBacktrackLiteral [b, a] = [b, a] := by
    rw [maxCovBacktrackLiteral.eq_2]
    have h_pred : maxCovPredLiteral b [a] = [a] := by
      simp [maxCovPredLiteral, a, b]
    have h_opt_a : maxCovOptLiteral [a] = 1 / 2 := by
      rw [maxCovOptLiteral.eq_2, maxCovPredLiteral, List.dropWhile_nil, maxCovOptLiteral.eq_1]
      simp [a]
    rw [h_pred, h_opt_a]
    split_ifs with hgt
    · rw [maxCovBacktrackLiteral.eq_2, maxCovPredLiteral, List.dropWhile_nil,
        maxCovOptLiteral.eq_1]
      simp [a, maxCovBacktrackLiteral.eq_1]
    · exfalso; apply hgt; norm_num [b]
  have h_lit_eq : disjointCalibrationLiteral 1 ℐ = ℐ := by
    unfold disjointCalibrationLiteral
    rw [hrev_eq, h_bt_lit]
    ext x
    simp only [mem_toFinset_classical, List.mem_cons, List.not_mem_nil, or_false, ℐ,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h_not_disj : ¬ IsPairwiseDisjointIcc (disjointCalibrationLiteral 1 ℐ) := by
    rw [h_lit_eq]
    intro hdisj
    have h12 := hdisj (by simp [ℐ]) (by simp [ℐ]) hab_ne
    exact Set.disjoint_left.mp h12 (by norm_num [a] : (1 / 2 : ℝ) ∈ Set.Icc a.1 a.2)
      (by norm_num [b] : (1 / 2 : ℝ) ∈ Set.Icc b.1 b.2)
  have h_lit_len : totalCoveredLength (disjointCalibrationLiteral 1 ℐ) = 1 := by
    rw [h_lit_eq, totalCoveredLength, Finset.sum_pair hab_ne]
    norm_num [a, b]
  have h_strict_disj : IsPairwiseDisjointIcc (disjointCalibration 1 ℐ) :=
    disjointCalibration_pairwiseDisjoint 1 ℐ
  have h_strict_len : totalCoveredLength (disjointCalibration 1 ℐ) = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · have hsub := disjointCalibration_subset 1 ℐ
      by_cases ha : a ∈ disjointCalibration 1 ℐ
      · have hb : b ∉ disjointCalibration 1 ℐ := fun hb_in ↦
          Set.disjoint_left.mp (h_strict_disj ha hb_in hab_ne)
            (by norm_num [a] : (1 / 2 : ℝ) ∈ Set.Icc a.1 a.2)
            (by norm_num [b] : (1 / 2 : ℝ) ∈ Set.Icc b.1 b.2)
        have h_eq : disjointCalibration 1 ℐ = {a} := by
          ext x
          simp only [Finset.mem_singleton]
          refine ⟨fun hx_mem ↦ ?_, fun hx_eq ↦ hx_eq ▸ ha⟩
          have hmem : x ∈ ℐ := hsub hx_mem
          simp only [ℐ, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · rfl
          · exact absurd hx_mem hb
        rw [h_eq, totalCoveredLength, Finset.sum_singleton]
        norm_num [a]
      · by_cases hb : b ∈ disjointCalibration 1 ℐ
        · have h_eq : disjointCalibration 1 ℐ = {b} := by
            ext x
            simp only [Finset.mem_singleton]
            refine ⟨fun hx_mem ↦ ?_, fun hx_eq ↦ hx_eq ▸ hb⟩
            have hmem : x ∈ ℐ := hsub hx_mem
            simp only [ℐ, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact absurd hx_mem ha
            · rfl
          rw [h_eq, totalCoveredLength, Finset.sum_singleton]
          norm_num [b]
        · have h_eq : disjointCalibration 1 ℐ = ∅ := by
            ext x
            simp only [Finset.notMem_empty, iff_false]
            intro hx_mem
            have hmem : x ∈ ℐ := hsub hx_mem
            simp only [ℐ, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact ha hx_mem
            · exact hb hx_mem
          rw [h_eq, totalCoveredLength_empty]
          norm_num
    · have h_one_disj : IsPairwiseDisjointIcc ({a} : Finset (ℝ × ℝ)) := by
        intro x hx y hy hne
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
        exact absurd (hx.trans hy.symm) hne
      have h_le := disjointCalibration_max_length 1 ℐ
        (Finset.singleton_subset_iff.mpr (by simp [ℐ]))
        (fun x hx ↦ by simp only [Finset.mem_singleton] at hx; rw [hx]; norm_num [a])
        h_one_disj
      simpa [totalCoveredLength, a] using h_le
  refine ⟨h_not_disj, h_lit_len, h_strict_disj, h_strict_len, Unit, inferInstance,
    Measure.dirac (), inferInstance, (fun _ ↦ 1 / 2), id, ?_⟩
  rw [h_lit_eq, Finset.sum_pair hab_ne]
  have hm_a : predMass (Measure.dirac ()) (fun _ : Unit ↦ (1 / 2 : ℝ)) id (Set.Icc a.1 a.2) =
      1 := by
    rw [predMass_def, show {ω : Unit | (1 / 2 : ℝ) ∈ Set.Icc a.1 a.2} = Set.univ by
      ext ω; simp [a], probReal_univ]
  have hm_b : predMass (Measure.dirac ()) (fun _ : Unit ↦ (1 / 2 : ℝ)) id (Set.Icc b.1 b.2) =
      1 := by
    rw [predMass_def, show {ω : Unit | (1 / 2 : ℝ) ∈ Set.Icc b.1 b.2} = Set.univ by
      ext ω; simp [b]; norm_num, probReal_univ]
  rw [hm_a, hm_b]
  norm_num

end DisjointCalibration

end Papers.arxiv_2609_25388
