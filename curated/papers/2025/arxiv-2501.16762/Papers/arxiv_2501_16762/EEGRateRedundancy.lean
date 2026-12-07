module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Østergaard, Sangeeth Geetha
   Jayaprakash, Rodrigo Ordoñez, "Rate-Distortion under Neural Tracking of Speech: A Directed
   Redundancy Approach", arXiv:2501.16762 (v1), https://arxiv.org/abs/2501.16762. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16762.DirectedRedundancy
public import Papers.arxiv_2501_16762.StimulusReconstruction

/-!
# EEG Rate Redundancy, Support Domination, and Deterministic Reconstruction Dichotomy

Formalizes Section 5 (*Rate Redundancy in EEG Signals*, lines 310–342, Eqs. (9)–(12)
`\label{eq:Retohs}`, and the line 319
deterministic joint-reconstruction dichotomy) and Section 6 line 362 (rate-support domination) of
Østergaard, Jayaprakash, and Ordoñez (`arXiv:2501.16762v1`) in `ℝ≥0∞` over arbitrary standard
Borel alphabets `[StandardBorelSpace] [Nonempty]` (including `ℝ`), together with finite-alphabet
Shannon-entropy bridges under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Zero-measure, congruence, horizon-1 vanishing, and finiteness**:
   `rateElectrodeToRecon_zero_measure`, `rateStimulusToElectrode_zero_measure`,
   `rateStimulusToRecon_zero_measure`, `eegDirectedRedundancyBound_zero_measure`, their
   `P`-almost-everywhere congruence theorems, and `ℝ≥0∞` finiteness under finite target/electrode
   alphabets (`rateElectrodeToRecon_ne_top_of_finite_right`,
   `rateStimulusToElectrode_ne_top_of_finite_right`,
   `rateStimulusToRecon_ne_top_of_finite_right`,
   `eegDirectedRedundancyBound_ne_top_of_finite_right`,
   `eegDirectedRedundancyBound_ne_top_of_finite_electrode`).
2. **EEG rate ordering, support domination (§6 line 362), and pairwise Lemma 1 characterizations**:
   `rateElectrodeToRecon_le`, `rateStimulusToElectrode_le`,
   `eegDirectedRedundancyBound_le_rateStimulusToRecon`,
   `eegDirectedRedundancyBound_le_rateElectrodeToRecon`,
   `eegDirectedRedundancyBound_le_rateStimulusToElectrode`, exceedance-set and measure
   domination (`support_eegDirectedRedundancyBound_subset_rateStimulusToRecon`,
   `measure_eegDirectedRedundancyBound_gt_le_rateStimulusToRecon`),
   `eegDirectedRedundancyBound_le_pairwise_upperBound`,
   `eegDirectedRedundancyBound_eq_inf_pairwise_upperBound`,
   `inf_pairwise_directedRedundancy_self_le_eegDirectedRedundancyBound`, and
   `eegDirectedRedundancyBound_const`.
3. **Finite-alphabet Shannon-entropy bridges**: exact `ENNReal.ofReal` identifications with
   `condMutualInfoRVReal` and marginal Shannon-entropy upper bounds for `rateElectrodeToRecon`,
   `rateStimulusToElectrode`, `rateStimulusToRecon`, and `eegDirectedRedundancyBound`.
4. **Deterministic joint reconstruction vs. single-electrode mutual information (§5 line 319)**:
   general continuous / standard-Borel `{0, ⊤}` dichotomy and `⊤` criterion
   (`nullSingletonClass_map_processTuple_of_sample`,
   `mutualInfo_deterministic_joint_eq_zero_or_top`, `mutualInfo_deterministic_joint_eq_top`),
   direct `reconstructStimulus` instantiations
   (`mutualInfo_reconstructStimulus_joint_eq_zero_or_top`,
   `mutualInfo_reconstructStimulus_joint_eq_top`), and the finite-alphabet entropy-finiteness
   theorem (`mutualInfo_deterministic_joint_and_single_electrode_le`).

## Source correspondence & errata

`main.tex` (`arXiv:2501.16762v1`), Section 5 (lines 310–342: `\label{eq:Retohs}`, and line 319)
and Section 6 (line 362). Source discrepancies: none
in Sections 5–6; see `README.md#formalization-notes` for Section 3 Lemma 1.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2501_16762

/-! ### 1. Zero-measure, congruence, horizon-1 vanishing, and finiteness (`ℝ≥0∞`) -/

section BasicRateProperties

variable {n : ℕ} {Ω ι σ ε σHat : Type*} [MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι]
  [MeasurableSpace σ] [StandardBorelSpace σ] [Nonempty σ]
  [MeasurableSpace ε] [StandardBorelSpace ε] [Nonempty ε]
  [MeasurableSpace σHat] [StandardBorelSpace σHat] [Nonempty σHat]

/-- Under the zero measure, $R_{E \to \hat{S}} = 0$. -/
@[simp]
theorem rateElectrodeToRecon_zero_measure (E : ι → Fin (n + 1) → Ω → ε)
    (S_hat : Fin (n + 1) → Ω → σHat) :
    rateElectrodeToRecon E S_hat (0 : Measure Ω) = 0 := by
  rw [rateElectrodeToRecon_def]
  simp only [transferEntropy_zero_measure]
  exact Finset.inf'_const _ _

/-- Under the zero measure, $R_{S \to E} = 0$. -/
@[simp]
theorem rateStimulusToElectrode_zero_measure (S : Fin (n + 1) → Ω → σ)
    (E : ι → Fin (n + 1) → Ω → ε) :
    rateStimulusToElectrode S E (0 : Measure Ω) = 0 := by
  rw [rateStimulusToElectrode_def]
  simp only [transferEntropy_zero_measure]
  exact Finset.inf'_const _ _

/-- Under the zero measure, $R_{S \to \hat{S}} = 0$. -/
@[simp]
theorem rateStimulusToRecon_zero_measure (S : Fin (n + 1) → Ω → σ)
    (S_hat : Fin (n + 1) → Ω → σHat) :
    rateStimulusToRecon S S_hat (0 : Measure Ω) = 0 := by
  rw [rateStimulusToRecon_def, transferEntropy_zero_measure]

/-- Under the zero measure, the directed rate redundancy bound $R = 0$. -/
@[simp]
theorem eegDirectedRedundancyBound_zero_measure (S : Fin (n + 1) → Ω → σ)
    (E : ι → Fin (n + 1) → Ω → ε) (S_hat : Fin (n + 1) → Ω → σHat) :
    eegDirectedRedundancyBound S E S_hat (0 : Measure Ω) = 0 := by
  rw [eegDirectedRedundancyBound_def]
  simp only [rateStimulusToRecon_zero_measure, rateElectrodeToRecon_zero_measure,
    rateStimulusToElectrode_zero_measure, min_self]

/-- Congruence of $R_{E \to \hat{S}}$ under `P`-almost-everywhere equality. -/
theorem rateElectrodeToRecon_congr {E E' : ι → Fin (n + 1) → Ω → ε}
    {S_hat S_hat' : Fin (n + 1) → Ω → σHat} {P : Measure Ω} [IsFiniteMeasure P]
    (hE : ∀ j k, E j k =ᵐ[P] E' j k) (hS_hat : ∀ k, S_hat k =ᵐ[P] S_hat' k) :
    rateElectrodeToRecon E S_hat P = rateElectrodeToRecon E' S_hat' P := by
  rw [rateElectrodeToRecon_def, rateElectrodeToRecon_def]
  congr 1
  funext j
  exact transferEntropy_congr (hE j) hS_hat

/-- Congruence of $R_{S \to E}$ under `P`-almost-everywhere equality. -/
theorem rateStimulusToElectrode_congr {S S' : Fin (n + 1) → Ω → σ}
    {E E' : ι → Fin (n + 1) → Ω → ε} {P : Measure Ω} [IsFiniteMeasure P]
    (hS : ∀ k, S k =ᵐ[P] S' k) (hE : ∀ j k, E j k =ᵐ[P] E' j k) :
    rateStimulusToElectrode S E P = rateStimulusToElectrode S' E' P := by
  rw [rateStimulusToElectrode_def, rateStimulusToElectrode_def]
  congr 1
  funext j
  exact transferEntropy_congr hS (hE j)

/-- Congruence of $R_{S \to \hat{S}}$ under `P`-almost-everywhere equality. -/
theorem rateStimulusToRecon_congr {S S' : Fin (n + 1) → Ω → σ}
    {S_hat S_hat' : Fin (n + 1) → Ω → σHat} {P : Measure Ω} [IsFiniteMeasure P]
    (hS : ∀ k, S k =ᵐ[P] S' k) (hS_hat : ∀ k, S_hat k =ᵐ[P] S_hat' k) :
    rateStimulusToRecon S S_hat P = rateStimulusToRecon S' S_hat' P := by
  rw [rateStimulusToRecon_def, rateStimulusToRecon_def]
  exact transferEntropy_congr hS hS_hat

/-- Congruence of $R$ under `P`-almost-everywhere equality. -/
theorem eegDirectedRedundancyBound_congr {S S' : Fin (n + 1) → Ω → σ}
    {E E' : ι → Fin (n + 1) → Ω → ε} {S_hat S_hat' : Fin (n + 1) → Ω → σHat}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hS : ∀ k, S k =ᵐ[P] S' k) (hE : ∀ j k, E j k =ᵐ[P] E' j k)
    (hS_hat : ∀ k, S_hat k =ᵐ[P] S_hat' k) :
    eegDirectedRedundancyBound S E S_hat P = eegDirectedRedundancyBound S' E' S_hat' P := by
  rw [eegDirectedRedundancyBound_def, eegDirectedRedundancyBound_def,
    rateStimulusToRecon_congr hS hS_hat, rateElectrodeToRecon_congr hE hS_hat,
    rateStimulusToElectrode_congr hS hE]

/-- For one-step processes (`n = 0`), $R_{E \to \hat{S}} = 0$. -/
@[simp]
theorem rateElectrodeToRecon_fin_one (E : ι → Fin 1 → Ω → ε) (S_hat : Fin 1 → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] :
    rateElectrodeToRecon E S_hat P = 0 := by
  rw [rateElectrodeToRecon_def]
  simp only [transferEntropy_fin_one]
  exact Finset.inf'_const _ _

/-- For one-step processes (`n = 0`), $R_{S \to E} = 0$. -/
@[simp]
theorem rateStimulusToElectrode_fin_one (S : Fin 1 → Ω → σ) (E : ι → Fin 1 → Ω → ε)
    (P : Measure Ω) [IsFiniteMeasure P] :
    rateStimulusToElectrode S E P = 0 := by
  rw [rateStimulusToElectrode_def]
  simp only [transferEntropy_fin_one]
  exact Finset.inf'_const _ _

/-- For one-step processes (`n = 0`), $R_{S \to \hat{S}} = 0$. -/
@[simp]
theorem rateStimulusToRecon_fin_one (S : Fin 1 → Ω → σ) (S_hat : Fin 1 → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] :
    rateStimulusToRecon S S_hat P = 0 := by
  rw [rateStimulusToRecon_def, transferEntropy_fin_one]

/-- For one-step processes (`n = 0`), $R = 0$. -/
@[simp]
theorem eegDirectedRedundancyBound_fin_one (S : Fin 1 → Ω → σ) (E : ι → Fin 1 → Ω → ε)
    (S_hat : Fin 1 → Ω → σHat) (P : Measure Ω) [IsFiniteMeasure P] :
    eegDirectedRedundancyBound S E S_hat P = 0 := by
  rw [eegDirectedRedundancyBound_def]
  simp only [rateStimulusToRecon_fin_one, rateElectrodeToRecon_fin_one,
    rateStimulusToElectrode_fin_one, min_self]

/-- Finiteness of $R_{E \to \hat{S}}$ when the reconstructed stimulus alphabet `σHat` is finite. -/
theorem rateElectrodeToRecon_ne_top_of_finite_right [Finite σHat]
    (E : ι → Fin (n + 1) → Ω → ε) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] :
    rateElectrodeToRecon E S_hat P ≠ ⊤ := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  rw [rateElectrodeToRecon_def]
  exact ne_top_of_le_ne_top (transferEntropy_ne_top_of_finite_right (E j₀) S_hat P)
    (Finset.inf'_le _ (Finset.mem_univ j₀))

/-- Finiteness of $R_{S \to E}$ when the electrode alphabet `ε` is finite. -/
theorem rateStimulusToElectrode_ne_top_of_finite_right [Finite ε]
    (S : Fin (n + 1) → Ω → σ) (E : ι → Fin (n + 1) → Ω → ε)
    (P : Measure Ω) [IsFiniteMeasure P] :
    rateStimulusToElectrode S E P ≠ ⊤ := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  rw [rateStimulusToElectrode_def]
  exact ne_top_of_le_ne_top (transferEntropy_ne_top_of_finite_right S (E j₀) P)
    (Finset.inf'_le _ (Finset.mem_univ j₀))

/-- Finiteness of $R_{S \to \hat{S}}$ when the reconstructed stimulus alphabet `σHat` is finite. -/
theorem rateStimulusToRecon_ne_top_of_finite_right [Finite σHat]
    (S : Fin (n + 1) → Ω → σ) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] :
    rateStimulusToRecon S S_hat P ≠ ⊤ := by
  rw [rateStimulusToRecon_def]
  exact transferEntropy_ne_top_of_finite_right S S_hat P

/-- Finiteness of $R$ when the reconstructed stimulus alphabet `σHat` is finite. -/
theorem eegDirectedRedundancyBound_ne_top_of_finite_right [Finite σHat]
    (S : Fin (n + 1) → Ω → σ) (E : ι → Fin (n + 1) → Ω → ε)
    (S_hat : Fin (n + 1) → Ω → σHat) (P : Measure Ω) [IsFiniteMeasure P] :
    eegDirectedRedundancyBound S E S_hat P ≠ ⊤ := by
  rw [eegDirectedRedundancyBound_def]
  exact ne_top_of_le_ne_top (rateStimulusToRecon_ne_top_of_finite_right S S_hat P) (min_le_left _ _)

/-- Finiteness of $R$ when the electrode alphabet `ε` is finite. -/
theorem eegDirectedRedundancyBound_ne_top_of_finite_electrode [Finite ε]
    (S : Fin (n + 1) → Ω → σ) (E : ι → Fin (n + 1) → Ω → ε)
    (S_hat : Fin (n + 1) → Ω → σHat) (P : Measure Ω) [IsFiniteMeasure P] :
    eegDirectedRedundancyBound S E S_hat P ≠ ⊤ := by
  rw [eegDirectedRedundancyBound_def]
  exact ne_top_of_le_ne_top (rateStimulusToElectrode_ne_top_of_finite_right S E P)
    ((min_le_right _ _).trans (min_le_right _ _))

end BasicRateProperties

/-! ### 2. Rate ordering, support domination (§6 line 362), and pairwise Lemma 1 (§5) -/

section RateOrderingAndPairwise

variable {n : ℕ} {Ω ι σ ε σHat : Type*} [MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι]
  [MeasurableSpace σ] [StandardBorelSpace σ] [Nonempty σ]
  [MeasurableSpace ε] [StandardBorelSpace ε] [Nonempty ε]
  [MeasurableSpace σHat] [StandardBorelSpace σHat] [Nonempty σHat]

/-- For every electrode $j \in \iota$, $R_{E \to \hat{S}} \le \mathbb{TE}(E^n(j) \to \hat{S}^n)$. -/
theorem rateElectrodeToRecon_le (E : ι → Fin (n + 1) → Ω → ε) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] (j : ι) :
    rateElectrodeToRecon E S_hat P ≤ transferEntropy (E j) S_hat P := by
  rw [rateElectrodeToRecon_def]
  exact Finset.inf'_le _ (Finset.mem_univ j)

/-- For every electrode $j \in \iota$, $R_{S \to E} \le \mathbb{TE}(S^n \to E^n(j))$. -/
theorem rateStimulusToElectrode_le (S : Fin (n + 1) → Ω → σ) (E : ι → Fin (n + 1) → Ω → ε)
    (P : Measure Ω) [IsFiniteMeasure P] (j : ι) :
    rateStimulusToElectrode S E P ≤ transferEntropy S (E j) P := by
  rw [rateStimulusToElectrode_def]
  exact Finset.inf'_le _ (Finset.mem_univ j)

/-- **Rate-support ordering $R \le R_{S \to \hat{S}}$** (Section 6, line 362): the directed rate
redundancy bound $R$ never exceeds the stimulus-to-reconstruction transfer entropy
$R_{S \to \hat{S}}$. -/
theorem eegDirectedRedundancyBound_le_rateStimulusToRecon (S : Fin (n + 1) → Ω → σ)
    (E : ι → Fin (n + 1) → Ω → ε) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] :
    eegDirectedRedundancyBound S E S_hat P ≤ rateStimulusToRecon S S_hat P := by
  rw [eegDirectedRedundancyBound_def]
  exact min_le_left _ _

/-- **Rate-support ordering $R \le R_{E \to \hat{S}}$**: the directed rate redundancy bound $R$
never exceeds the minimum electrode-to-reconstruction rate $R_{E \to \hat{S}}$. -/
theorem eegDirectedRedundancyBound_le_rateElectrodeToRecon (S : Fin (n + 1) → Ω → σ)
    (E : ι → Fin (n + 1) → Ω → ε) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] :
    eegDirectedRedundancyBound S E S_hat P ≤ rateElectrodeToRecon E S_hat P := by
  rw [eegDirectedRedundancyBound_def]
  exact (min_le_right _ _).trans (min_le_left _ _)

/-- **Rate-support ordering $R \le R_{S \to E}$**: the directed rate redundancy bound $R$ never
exceeds the minimum stimulus-to-electrode rate $R_{S \to E}$. -/
theorem eegDirectedRedundancyBound_le_rateStimulusToElectrode (S : Fin (n + 1) → Ω → σ)
    (E : ι → Fin (n + 1) → Ω → ε) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] :
    eegDirectedRedundancyBound S E S_hat P ≤ rateStimulusToElectrode S E P := by
  rw [eegDirectedRedundancyBound_def]
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- **Rate-support threshold domination for $R$ vs. $R_{S \to \hat{S}}$** (Section 6, line 362):
for any family `(S ω, E ω, S_hat ω, P ω)` and any threshold `τ : ℝ≥0∞`, every `ω` with
`τ < R ω` also satisfies `τ < R_{S \to \hat{S}} ω`. -/
theorem support_eegDirectedRedundancyBound_subset_rateStimulusToRecon {Θ : Type*}
    (S : Θ → Fin (n + 1) → Ω → σ) (E : Θ → ι → Fin (n + 1) → Ω → ε)
    (S_hat : Θ → Fin (n + 1) → Ω → σHat) (P : Θ → Measure Ω)
    [∀ ω, IsFiniteMeasure (P ω)] (τ : ℝ≥0∞) :
    {ω : Θ | τ < eegDirectedRedundancyBound (S ω) (E ω) (S_hat ω) (P ω)} ⊆
      {ω : Θ | τ < rateStimulusToRecon (S ω) (S_hat ω) (P ω)} :=
  fun ω hω ↦ hω.trans_le
    (eegDirectedRedundancyBound_le_rateStimulusToRecon (S ω) (E ω) (S_hat ω) (P ω))

/-- **Measure-level exceedance domination for $R$ vs. $R_{S \to \hat{S}}$** (Section 6,
line 362): under any measure `μ` on parameter space `Θ`, the exceedance mass above `τ` of $R$ is
at most that of $R_{S \to \hat{S}}$. -/
theorem measure_eegDirectedRedundancyBound_gt_le_rateStimulusToRecon {Θ : Type*}
    [MeasurableSpace Θ] (μ : Measure Θ)
    (S : Θ → Fin (n + 1) → Ω → σ) (E : Θ → ι → Fin (n + 1) → Ω → ε)
    (S_hat : Θ → Fin (n + 1) → Ω → σHat) (P : Θ → Measure Ω)
    [∀ ω, IsFiniteMeasure (P ω)] (τ : ℝ≥0∞) :
    μ {ω : Θ | τ < eegDirectedRedundancyBound (S ω) (E ω) (S_hat ω) (P ω)} ≤
      μ {ω : Θ | τ < rateStimulusToRecon (S ω) (S_hat ω) (P ω)} :=
  measure_mono (support_eegDirectedRedundancyBound_subset_rateStimulusToRecon S E S_hat P τ)

/-- Rate-support threshold domination for $R$ vs. $R_{E \to \hat{S}}$. -/
theorem support_eegDirectedRedundancyBound_subset_rateElectrodeToRecon {Θ : Type*}
    (S : Θ → Fin (n + 1) → Ω → σ) (E : Θ → ι → Fin (n + 1) → Ω → ε)
    (S_hat : Θ → Fin (n + 1) → Ω → σHat) (P : Θ → Measure Ω)
    [∀ ω, IsFiniteMeasure (P ω)] (τ : ℝ≥0∞) :
    {ω : Θ | τ < eegDirectedRedundancyBound (S ω) (E ω) (S_hat ω) (P ω)} ⊆
      {ω : Θ | τ < rateElectrodeToRecon (E ω) (S_hat ω) (P ω)} :=
  fun ω hω ↦ hω.trans_le
    (eegDirectedRedundancyBound_le_rateElectrodeToRecon (S ω) (E ω) (S_hat ω) (P ω))

/-- Rate-support threshold domination for $R$ vs. $R_{S \to E}$. -/
theorem support_eegDirectedRedundancyBound_subset_rateStimulusToElectrode {Θ : Type*}
    (S : Θ → Fin (n + 1) → Ω → σ) (E : Θ → ι → Fin (n + 1) → Ω → ε)
    (S_hat : Θ → Fin (n + 1) → Ω → σHat) (P : Θ → Measure Ω)
    [∀ ω, IsFiniteMeasure (P ω)] (τ : ℝ≥0∞) :
    {ω : Θ | τ < eegDirectedRedundancyBound (S ω) (E ω) (S_hat ω) (P ω)} ⊆
      {ω : Θ | τ < rateStimulusToElectrode (S ω) (E ω) (P ω)} :=
  fun ω hω ↦ hω.trans_le
    (eegDirectedRedundancyBound_le_rateStimulusToElectrode (S ω) (E ω) (S_hat ω) (P ω))

/-- Rate-support threshold domination for $R_{E \to \hat{S}}$ vs. any single electrode
transfer entropy $\mathbb{TE}(E^n(j) \to \hat{S}^n)$. -/
theorem support_rateElectrodeToRecon_subset_transferEntropy {Θ : Type*}
    (E : Θ → ι → Fin (n + 1) → Ω → ε) (S_hat : Θ → Fin (n + 1) → Ω → σHat)
    (P : Θ → Measure Ω) [∀ ω, IsFiniteMeasure (P ω)] (j : ι) (τ : ℝ≥0∞) :
    {ω : Θ | τ < rateElectrodeToRecon (E ω) (S_hat ω) (P ω)} ⊆
      {ω : Θ | τ < transferEntropy (E ω j) (S_hat ω) (P ω)} :=
  fun ω hω ↦ hω.trans_le (rateElectrodeToRecon_le (E ω) (S_hat ω) (P ω) j)

/-- Rate-support threshold domination for $R_{S \to E}$ vs. any single electrode
transfer entropy $\mathbb{TE}(S^n \to E^n(j))$. -/
theorem support_rateStimulusToElectrode_subset_transferEntropy {Θ : Type*}
    (S : Θ → Fin (n + 1) → Ω → σ) (E : Θ → ι → Fin (n + 1) → Ω → ε)
    (P : Θ → Measure Ω) [∀ ω, IsFiniteMeasure (P ω)] (j : ι) (τ : ℝ≥0∞) :
    {ω : Θ | τ < rateStimulusToElectrode (S ω) (E ω) (P ω)} ⊆
      {ω : Θ | τ < transferEntropy (S ω) (E ω j) (P ω)} :=
  fun ω hω ↦ hω.trans_le (rateStimulusToElectrode_le (S ω) (E ω) (P ω) j)

/-- **Pairwise Lemma 1 domination**: for every pair of electrodes $j_1, j_2 \in \iota$, the
brain-region directed redundancy bound $R$ is at most the 5-term Lemma 1 upper bound
`directedRedundancyUpperBound S (E j₁) (E j₂) S_hat P`. -/
theorem eegDirectedRedundancyBound_le_pairwise_upperBound (S : Fin (n + 1) → Ω → σ)
    (E : ι → Fin (n + 1) → Ω → ε) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] (j₁ j₂ : ι) :
    eegDirectedRedundancyBound S E S_hat P ≤
      directedRedundancyUpperBound S (E j₁) (E j₂) S_hat P := by
  rw [eegDirectedRedundancyBound_def, directedRedundancyUpperBound_def, rateStimulusToRecon_def]
  refine le_min (min_le_left _ _)
    (le_min ((min_le_right _ _).trans ((min_le_right _ _).trans
        (rateStimulusToElectrode_le S E P j₁)))
      (le_min ((min_le_right _ _).trans ((min_le_right _ _).trans
          (rateStimulusToElectrode_le S E P j₂)))
        (le_min ((min_le_right _ _).trans ((min_le_left _ _).trans
            (rateElectrodeToRecon_le E S_hat P j₁)))
          ((min_le_right _ _).trans ((min_le_left _ _).trans
            (rateElectrodeToRecon_le E S_hat P j₂))))))

/-- **Exact pairwise Lemma 1 representation of $R$ (Equation `\label{eq:RminLT}`)**:
the brain-region rate redundancy $R = \min(R_{S \to \hat{S}}, R_{E \to \hat{S}}, R_{S \to E})$
equals the minimum over all electrode pairs $(j_1, j_2) \in \iota \times \iota$ of the 5-term
Lemma 1 upper bound
$\min\bigl(\mathbb{TE}(S \to \hat{S}), \mathbb{TE}(S \to E(j_1)), \mathbb{TE}(S \to E(j_2)),
\mathbb{TE}(E(j_1) \to \hat{S}), \mathbb{TE}(E(j_2) \to \hat{S})\bigr)$. -/
theorem eegDirectedRedundancyBound_eq_inf_pairwise_upperBound (S : Fin (n + 1) → Ω → σ)
    (E : ι → Fin (n + 1) → Ω → ε) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] :
    eegDirectedRedundancyBound S E S_hat P =
      Finset.univ.inf' Finset.univ_nonempty fun p : ι × ι ↦
        directedRedundancyUpperBound S (E p.1) (E p.2) S_hat P := by
  refine le_antisymm ?_ ?_
  · exact (Finset.le_inf'_iff _ _).2 fun p _ ↦
      eegDirectedRedundancyBound_le_pairwise_upperBound S E S_hat P p.1 p.2
  · obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : ι ↦ transferEntropy (E j) S_hat P)
    obtain ⟨j₂, _, hj₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : ι ↦ transferEntropy S (E j) P)
    refine (Finset.inf'_le _ (Finset.mem_univ (j₁, j₂))).trans ?_
    rw [eegDirectedRedundancyBound_def, rateStimulusToRecon_def, rateElectrodeToRecon_def,
      rateStimulusToElectrode_def, hj₁, hj₂, directedRedundancyUpperBound_def]
    refine le_min (min_le_left _ _)
      (le_min ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))

/-- The minimum process-level directed redundancy across all pairs of electrodes
$(j_1, j_2) \in \iota \times \iota$ is bounded above by the brain-region rate redundancy $R$. -/
theorem inf_pairwise_directedRedundancy_self_le_eegDirectedRedundancyBound
    (S : Fin (n + 1) → Ω → σ) (E : ι → Fin (n + 1) → Ω → ε)
    (S_hat : Fin (n + 1) → Ω → σHat) (P : Measure Ω) [IsFiniteMeasure P] :
    (Finset.univ.inf' Finset.univ_nonempty fun p : ι × ι ↦
      directedRedundancy S S_hat (E p.1) (E p.2) P) ≤
      eegDirectedRedundancyBound S E S_hat P := by
  rw [eegDirectedRedundancyBound_eq_inf_pairwise_upperBound]
  refine (Finset.le_inf'_iff _ _).2 fun p hp ↦ ?_
  exact (Finset.inf'_le _ hp).trans
    (directedRedundancy_self_le_upperBound S (E p.1) (E p.2) S_hat P)

/-- When all electrodes $j \in \iota$ share a common process $E(j) = E_0$, the brain-region rate
redundancy bound $R$ equals `directedRedundancyUpperBound S E₀ E₀ S_hat P`. -/
@[simp]
theorem eegDirectedRedundancyBound_const (S : Fin (n + 1) → Ω → σ)
    (E₀ : Fin (n + 1) → Ω → ε) (S_hat : Fin (n + 1) → Ω → σHat)
    (P : Measure Ω) [IsFiniteMeasure P] :
    eegDirectedRedundancyBound S (fun _ : ι ↦ E₀) S_hat P =
      directedRedundancyUpperBound S E₀ E₀ S_hat P := by
  rw [eegDirectedRedundancyBound_eq_inf_pairwise_upperBound, Finset.inf'_const]

end RateOrderingAndPairwise

/-! ### 3. Finite-alphabet Shannon-entropy bridges -/

section FiniteAlphabetRateBridges

variable {n : ℕ} {Ω ι σ ε σHat : Type*} [MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι]
  [MeasurableSpace σ] [StandardBorelSpace σ] [Nonempty σ]
  [MeasurableSpace ε] [StandardBorelSpace ε] [Nonempty ε]
  [MeasurableSpace σHat] [StandardBorelSpace σHat] [Nonempty σHat]

/-- On finite alphabets `σ` and `σHat`, `rateStimulusToRecon S S_hat P` agrees with
`ENNReal.ofReal` of the discrete conditional mutual information `condMutualInfoRVReal`. -/
theorem rateStimulusToRecon_eq_ofReal_condMutualInfoRVReal [Fintype σ] [Fintype σHat]
    {S : Fin (n + 1) → Ω → σ} {S_hat : Fin (n + 1) → Ω → σHat}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : ∀ k, AEMeasurable (S k) P) (hS_hat : ∀ k, AEMeasurable (S_hat k) P) :
    rateStimulusToRecon S S_hat P = ENNReal.ofReal
      (condMutualInfoRVReal (processPast S) (processCurr S_hat) (processPast S_hat) P) := by
  rw [rateStimulusToRecon_def]
  exact transferEntropy_eq_ofReal_condMutualInfoRVReal hS hS_hat

/-- On finite alphabets `ε` and `σHat`, `rateElectrodeToRecon E S_hat P` equals `ENNReal.ofReal`
of the minimum discrete conditional mutual information across electrodes `j : ι`. -/
theorem rateElectrodeToRecon_eq_ofReal_inf_condMutualInfoRVReal [Fintype ε] [Fintype σHat]
    {E : ι → Fin (n + 1) → Ω → ε} {S_hat : Fin (n + 1) → Ω → σHat}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hE : ∀ j k, AEMeasurable (E j k) P) (hS_hat : ∀ k, AEMeasurable (S_hat k) P) :
    rateElectrodeToRecon E S_hat P = ENNReal.ofReal
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦
        condMutualInfoRVReal (processPast (E j)) (processCurr S_hat) (processPast S_hat) P) := by
  let f : ι → ℝ := fun j ↦
    condMutualInfoRVReal (processPast (E j)) (processCurr S_hat) (processPast S_hat) P
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  rw [rateElectrodeToRecon_def]
  simp_rw [transferEntropy_eq_ofReal_condMutualInfoRVReal (hE _) hS_hat]
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le (fun j ↦ ENNReal.ofReal (f j)) (Finset.mem_univ j₀)).trans_eq
      (congrArg ENNReal.ofReal hj₀.symm)
  · exact (Finset.le_inf'_iff _ _).2 fun j _ ↦
      ENNReal.ofReal_le_ofReal (Finset.inf'_le f (Finset.mem_univ j))

/-- On finite alphabets `σ` and `ε`, `rateStimulusToElectrode S E P` equals `ENNReal.ofReal` of
the minimum discrete conditional mutual information across electrodes `j : ι`. -/
theorem rateStimulusToElectrode_eq_ofReal_inf_condMutualInfoRVReal [Fintype σ] [Fintype ε]
    {S : Fin (n + 1) → Ω → σ} {E : ι → Fin (n + 1) → Ω → ε}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : ∀ k, AEMeasurable (S k) P) (hE : ∀ j k, AEMeasurable (E j k) P) :
    rateStimulusToElectrode S E P = ENNReal.ofReal
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦
        condMutualInfoRVReal (processPast S) (processCurr (E j)) (processPast (E j)) P) := by
  let f : ι → ℝ := fun j ↦
    condMutualInfoRVReal (processPast S) (processCurr (E j)) (processPast (E j)) P
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  rw [rateStimulusToElectrode_def]
  simp_rw [transferEntropy_eq_ofReal_condMutualInfoRVReal hS (hE _)]
  refine le_antisymm ?_ ?_
  · exact (Finset.inf'_le (fun j ↦ ENNReal.ofReal (f j)) (Finset.mem_univ j₀)).trans_eq
      (congrArg ENNReal.ofReal hj₀.symm)
  · exact (Finset.le_inf'_iff _ _).2 fun j _ ↦
      ENNReal.ofReal_le_ofReal (Finset.inf'_le f (Finset.mem_univ j))

/-- For finite `σHat` and arbitrary standard Borel `ε`, `(rateElectrodeToRecon E S_hat P).toReal`
is bounded by `shannonEntropyRVReal (processCurr S_hat) P`. -/
theorem toReal_rateElectrodeToRecon_le_shannonEntropy [Fintype σHat]
    {E : ι → Fin (n + 1) → Ω → ε} {S_hat : Fin (n + 1) → Ω → σHat}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hE : ∀ j k, AEMeasurable (E j k) P) (hS_hat : ∀ k, AEMeasurable (S_hat k) P) :
    (rateElectrodeToRecon E S_hat P).toReal ≤ shannonEntropyRVReal (processCurr S_hat) P := by
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact (ENNReal.toReal_mono (transferEntropy_ne_top_of_finite_right (E j₀) S_hat P)
    (rateElectrodeToRecon_le E S_hat P j₀)).trans
    (toReal_transferEntropy_le_shannonEntropy (hE j₀) hS_hat)

/-- For finite `ε` and arbitrary standard Borel `σ`, `(rateStimulusToElectrode S E P).toReal` is
bounded by `shannonEntropyRVReal (processCurr (E j)) P` for every `j : ι`. -/
theorem toReal_rateStimulusToElectrode_le_shannonEntropy [Fintype ε]
    {S : Fin (n + 1) → Ω → σ} {E : ι → Fin (n + 1) → Ω → ε}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : ∀ k, AEMeasurable (S k) P) (hE : ∀ j k, AEMeasurable (E j k) P) (j : ι) :
    (rateStimulusToElectrode S E P).toReal ≤ shannonEntropyRVReal (processCurr (E j)) P :=
  (ENNReal.toReal_mono (transferEntropy_ne_top_of_finite_right S (E j) P)
    (rateStimulusToElectrode_le S E P j)).trans
    (toReal_transferEntropy_le_shannonEntropy hS (hE j))

/-- For finite `σHat` and arbitrary standard Borel `σ`, `(rateStimulusToRecon S S_hat P).toReal`
is bounded by `shannonEntropyRVReal (processCurr S_hat) P`. -/
theorem toReal_rateStimulusToRecon_le_shannonEntropy [Fintype σHat]
    {S : Fin (n + 1) → Ω → σ} {S_hat : Fin (n + 1) → Ω → σHat}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : ∀ k, AEMeasurable (S k) P) (hS_hat : ∀ k, AEMeasurable (S_hat k) P) :
    (rateStimulusToRecon S S_hat P).toReal ≤ shannonEntropyRVReal (processCurr S_hat) P := by
  rw [rateStimulusToRecon_def]
  exact toReal_transferEntropy_le_shannonEntropy hS hS_hat

/-- For finite `σHat` and arbitrary standard Borel `σ`, `ε`, `(eegDirectedRedundancyBound S E
S_hat P).toReal` is bounded by `shannonEntropyRVReal (processCurr S_hat) P`. -/
theorem toReal_eegDirectedRedundancyBound_le_shannonEntropy [Fintype σHat]
    {S : Fin (n + 1) → Ω → σ} {E : ι → Fin (n + 1) → Ω → ε}
    {S_hat : Fin (n + 1) → Ω → σHat} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : ∀ k, AEMeasurable (S k) P) (hS_hat : ∀ k, AEMeasurable (S_hat k) P) :
    (eegDirectedRedundancyBound S E S_hat P).toReal ≤
      shannonEntropyRVReal (processCurr S_hat) P :=
  (ENNReal.toReal_mono (rateStimulusToRecon_ne_top_of_finite_right S S_hat P)
    (eegDirectedRedundancyBound_le_rateStimulusToRecon S E S_hat P)).trans
    (toReal_rateStimulusToRecon_le_shannonEntropy hS hS_hat)

end FiniteAlphabetRateBridges

/-! ### 4. Deterministic joint reconstruction vs. single-electrode mutual info (§5, line 319) -/

section DeterministicReconstructionDichotomy

private lemma measurableEq_fin_fun {n : ℕ} {α : Type*} [MeasurableSpace α] [MeasurableEq α] :
    MeasurableEq (Fin n → α) := by
  refine ⟨?_⟩
  have hdiag : Set.diagonal (Fin n → α) =
      ⋂ k : Fin n, (fun p : (Fin n → α) × (Fin n → α) ↦ (p.1 k, p.2 k)) ⁻¹'
        Set.diagonal α := by
    ext ⟨u, v⟩
    simp [Set.diagonal, funext_iff]
  rw [hdiag]
  exact MeasurableSet.iInter fun k ↦ measurableSet_diagonal.preimage
    (((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd))

/-- If at least one sample coordinate `P.map (S_hat k)` has no point masses
(`NullSingletonClass`), then the pushforward law `P.map (processTuple S_hat)` of the full
trajectory has no point masses either. -/
theorem nullSingletonClass_map_processTuple_of_sample
    {n : ℕ} {Ω σHat : Type*} [MeasurableSpace Ω] [MeasurableSpace σHat] [MeasurableEq σHat]
    {S_hat : Fin (n + 1) → Ω → σHat} {P : Measure Ω}
    (hS_hat : ∀ i, AEMeasurable (S_hat i) P) {k : Fin (n + 1)}
    (hk : NullSingletonClass (P.map (S_hat k))) :
    NullSingletonClass (P.map (processTuple S_hat)) := by
  refine ⟨fun u ↦ ?_⟩
  have hTup : AEMeasurable (processTuple S_hat) P := aemeasurable_processTuple hS_hat
  have hmap : (P.map (processTuple S_hat)).map (Function.eval k) = P.map (S_hat k) := by
    have heval : Function.eval k ∘ processTuple S_hat = S_hat k := by
      funext ω
      simp
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable hTup, heval]
  have hle : (P.map (processTuple S_hat)) {u} ≤
      (P.map (processTuple S_hat)) ((Function.eval k) ⁻¹' {u k}) :=
    measure_mono fun v hv ↦ by rw [Set.mem_singleton_iff.mp hv]; rfl
  have hzero : (P.map (processTuple S_hat)) ((Function.eval k) ⁻¹' {u k}) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton (u k)), hmap]
    exact hk.measure_singleton (u k)
  exact le_antisymm (hle.trans_eq hzero) zero_le

/-- **Deterministic joint-reconstruction `{0, ∞}` dichotomy** (Section 5, line 319): when the
reconstructed trajectory $\hat{S}^n =_{\mathrm{a.e.}} f((E^n(j))_{j \in \iota})$ is a
measurable deterministic function of the joint electrode trajectories and $\hat{S}^n$ is either
`P`-a.e. constant or has atomless law `P.map (processTuple S_hat)`, the joint mutual information
$I(E^n(1), \dotsc, E^n(|\mathcal{LT}|); \hat{S}^n)$ equals either `0` or `⊤`. -/
theorem mutualInfo_deterministic_joint_eq_zero_or_top
    {n : ℕ} {Ω ι ε σHat : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace ε] [MeasurableSpace σHat] [MeasurableEq σHat]
    {E : ι → Fin (n + 1) → Ω → ε} {S_hat : Fin (n + 1) → Ω → σHat}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hE : ∀ j k, AEMeasurable (E j k) P)
    {f : (ι → Fin (n + 1) → ε) → (Fin (n + 1) → σHat)} (hf : Measurable f)
    (hrecon : processTuple S_hat =ᵐ[P] f ∘ fun ω j ↦ processTuple (E j) ω)
    (h : (∃ c : Fin (n + 1) → σHat, processTuple S_hat =ᵐ[P] fun _ ↦ c) ∨
      NullSingletonClass (P.map (processTuple S_hat))) :
    mutualInfoRV (fun ω j ↦ processTuple (E j) ω) (processTuple S_hat) P = 0 ∨
      mutualInfoRV (fun ω j ↦ processTuple (E j) ω) (processTuple S_hat) P = ⊤ := by
  have hE_all : AEMeasurable (fun ω j ↦ processTuple (E j) ω) P :=
    AEMeasurable.of_eval fun j ↦ aemeasurable_processTuple (hE j)
  let _ : MeasurableEq (Fin (n + 1) → σHat) := measurableEq_fin_fun
  exact mutualInfoRV_comp_eq_zero_or_top hE_all hf hrecon h

/-- **Infinite deterministic joint-reconstruction mutual information** (Section 5, line 319):
if $\hat{S}^n =_{\mathrm{a.e.}} f((E^n(j))_{j \in \iota})$ and at least one sample coordinate
`P.map (S_hat k)` is atomless (`NullSingletonClass`), then
$I(E^n(1), \dotsc, E^n(|\mathcal{LT}|); \hat{S}^n) = \infty$. -/
theorem mutualInfo_deterministic_joint_eq_top
    {n : ℕ} {Ω ι ε σHat : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace ε] [MeasurableSpace σHat] [MeasurableEq σHat]
    {E : ι → Fin (n + 1) → Ω → ε} {S_hat : Fin (n + 1) → Ω → σHat}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hE : ∀ j k, AEMeasurable (E j k) P)
    {f : (ι → Fin (n + 1) → ε) → (Fin (n + 1) → σHat)} (hf : Measurable f)
    (hrecon : processTuple S_hat =ᵐ[P] f ∘ fun ω j ↦ processTuple (E j) ω)
    {k : Fin (n + 1)} (hk : NullSingletonClass (P.map (S_hat k))) :
    mutualInfoRV (fun ω j ↦ processTuple (E j) ω) (processTuple S_hat) P = ⊤ := by
  have hE_all : AEMeasurable (fun ω j ↦ processTuple (E j) ω) P :=
    AEMeasurable.of_eval fun j ↦ aemeasurable_processTuple (hE j)
  have hS_tup : AEMeasurable (processTuple S_hat) P :=
    (hf.comp_aemeasurable hE_all).congr hrecon.symm
  have hS_hat : ∀ i, AEMeasurable (S_hat i) P := fun i ↦ by
    have heval : S_hat i = Function.eval i ∘ processTuple S_hat := by
      funext ω
      simp
    rw [heval]
    exact (measurable_pi_apply i).comp_aemeasurable hS_tup
  let _ : NullSingletonClass (P.map (processTuple S_hat)) :=
    nullSingletonClass_map_processTuple_of_sample hS_hat hk
  let _ : MeasurableEq (Fin (n + 1) → σHat) := measurableEq_fin_fun
  exact mutualInfoRV_comp_eq_top hE_all hf hrecon

/-- Measurable factorization of backward linear stimulus reconstruction
through the joint electrode trajectory `(fun ω j ↦ processTuple (E j) ω)`. -/
theorem exists_measurable_reconstructStimulus_factor
    {n : ℕ} {Ω ι Delay : Type*} [Fintype ι] [Fintype Delay]
    {E : ι → Fin (n + 1) → Ω → ℝ} {S_hat : Fin (n + 1) → Ω → ℝ}
    {r : Ω → Fin (n + 1) → Delay → ι → ℝ} {g : Delay → ι → ℝ}
    {F : (Fin (n + 1) → ℝ) → Fin (n + 1) → Delay → ℝ} (hF : Measurable F)
    (hr : ∀ ω t τ j, r ω t τ j = F (processTuple (E j) ω) t τ)
    (hrecon : ∀ t ω, S_hat t ω = reconstructStimulus (Delay := Delay) (Chan := ι) (r ω) g t) :
    ∃ f : (ι → Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      Measurable f ∧ processTuple S_hat = f ∘ fun ω j ↦ processTuple (E j) ω := by
  let f : (ι → Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun y t ↦
    reconstructStimulus (Delay := Delay) (Chan := ι) (fun t' τ j ↦ F (y j) t' τ) g t
  have hf : Measurable f := Measurable.of_eval fun t ↦ by
    have hsum : (fun y : ι → Fin (n + 1) → ℝ ↦ f y t) =
        fun y ↦ ∑ j : ι, ∑ τ : Delay, F (y j) t τ * g τ j := by
      funext y
      exact reconstructStimulus_apply _ g t
    rw [hsum]
    refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun τ _ ↦ ?_
    exact ((measurable_pi_apply τ).comp ((measurable_pi_apply t).comp
      (hF.comp (measurable_pi_apply j)))).mul measurable_const
  refine ⟨f, hf, ?_⟩
  funext ω t
  rw [Function.comp_apply, processTuple_apply, hrecon t ω, reconstructStimulus_apply]
  refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_).trans
    (reconstructStimulus_apply _ g t).symm
  rw [hr ω t τ j]

/-- **Deterministic backward-reconstruction `{0, ∞}` dichotomy** (Equations `\label{eq:recon}`
and Section 5, line 319): when $\hat{s}_t = \sum_j \sum_\tau r(t + \tau, j) g(\tau, j)$ factors
measurably through the joint electrode trajectories `(E j) j`, the joint mutual information
$I(E^n(1), \dotsc, E^n(|\mathcal{LT}|); \hat{S}^n)$ is either `0` or `⊤` whenever $\hat{S}^n$ is
a.e. constant or atomless. -/
theorem mutualInfo_reconstructStimulus_joint_eq_zero_or_top
    {n : ℕ} {Ω ι Delay : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype Delay]
    {E : ι → Fin (n + 1) → Ω → ℝ} {S_hat : Fin (n + 1) → Ω → ℝ}
    {r : Ω → Fin (n + 1) → Delay → ι → ℝ} {g : Delay → ι → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hE : ∀ j k, AEMeasurable (E j k) P)
    {F : (Fin (n + 1) → ℝ) → Fin (n + 1) → Delay → ℝ} (hF : Measurable F)
    (hr : ∀ ω t τ j, r ω t τ j = F (processTuple (E j) ω) t τ)
    (hrecon : ∀ t ω, S_hat t ω = reconstructStimulus (Delay := Delay) (Chan := ι) (r ω) g t)
    (h : (∃ c : Fin (n + 1) → ℝ, processTuple S_hat =ᵐ[P] fun _ ↦ c) ∨
      NullSingletonClass (P.map (processTuple S_hat))) :
    mutualInfoRV (fun ω j ↦ processTuple (E j) ω) (processTuple S_hat) P = 0 ∨
      mutualInfoRV (fun ω j ↦ processTuple (E j) ω) (processTuple S_hat) P = ⊤ := by
  obtain ⟨_, hf, hcomp⟩ := exists_measurable_reconstructStimulus_factor hF hr hrecon
  exact mutualInfo_deterministic_joint_eq_zero_or_top hE hf (Filter.EventuallyEq.of_eq hcomp) h

/-- **Infinite mutual information for atomless backward linear reconstruction** (Equations
`\label{eq:recon}` and Section 5, line 319): if at least one reconstructed time sample `S_hat k`
has an atomless law `P.map (S_hat k)`, then
$I(E^n(1), \dotsc, E^n(|\mathcal{LT}|); \hat{S}^n) = \infty$. -/
theorem mutualInfo_reconstructStimulus_joint_eq_top
    {n : ℕ} {Ω ι Delay : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype Delay]
    {E : ι → Fin (n + 1) → Ω → ℝ} {S_hat : Fin (n + 1) → Ω → ℝ}
    {r : Ω → Fin (n + 1) → Delay → ι → ℝ} {g : Delay → ι → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hE : ∀ j k, AEMeasurable (E j k) P)
    {F : (Fin (n + 1) → ℝ) → Fin (n + 1) → Delay → ℝ} (hF : Measurable F)
    (hr : ∀ ω t τ j, r ω t τ j = F (processTuple (E j) ω) t τ)
    (hrecon : ∀ t ω, S_hat t ω = reconstructStimulus (Delay := Delay) (Chan := ι) (r ω) g t)
    {k : Fin (n + 1)} (hk : NullSingletonClass (P.map (S_hat k))) :
    mutualInfoRV (fun ω j ↦ processTuple (E j) ω) (processTuple S_hat) P = ⊤ := by
  obtain ⟨_, hf, hcomp⟩ := exists_measurable_reconstructStimulus_factor hF hr hrecon
  exact mutualInfo_deterministic_joint_eq_top hE hf (Filter.EventuallyEq.of_eq hcomp) hk

/-- **Finite-alphabet deterministic joint reconstruction vs. single-electrode mutual information
finiteness** (Section 5, line 319): on finite standard Borel alphabets `ε` and `σHat`, when
$\hat{S}^n = f(E^n)$ is a measurable deterministic function of the joint electrode array,
$H(\hat{S}^n \mid E^n) = 0$ and $(I(E^n; \hat{S}^n))_{\mathbb{R}} = H(\hat{S}^n)$, while for
every single electrode $j \in \iota$, $I(E^n(j); \hat{S}^n) < \infty$ and
$0 \le (I(E^n(j); \hat{S}^n))_{\mathbb{R}} \le \min(H(E^n(j)), H(\hat{S}^n)) \le
(n + 1) \log |\varepsilon|$. -/
theorem mutualInfo_deterministic_joint_and_single_electrode_le
    {n : ℕ} {Ω ι ε σHat : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype ε] [MeasurableSpace ε] [StandardBorelSpace ε]
    [Fintype σHat] [MeasurableSpace σHat] [StandardBorelSpace σHat]
    {E : ι → Fin (n + 1) → Ω → ε} {S_hat : Fin (n + 1) → Ω → σHat}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hE : ∀ j k, AEMeasurable (E j k) P) (hS_hat : ∀ k, AEMeasurable (S_hat k) P)
    {f : (ι → Fin (n + 1) → ε) → (Fin (n + 1) → σHat)} (hf : Measurable f)
    (hrecon : processTuple S_hat = f ∘ fun ω j ↦ processTuple (E j) ω) :
    condEntropyRVReal (processTuple S_hat) (fun ω j ↦ processTuple (E j) ω) P = 0 ∧
    (mutualInfoRV (fun ω j ↦ processTuple (E j) ω) (processTuple S_hat) P).toReal =
      shannonEntropyRVReal (processTuple S_hat) P ∧
    ∀ j : ι,
      0 ≤ (mutualInfoRV (processTuple (E j)) (processTuple S_hat) P).toReal ∧
      (mutualInfoRV (processTuple (E j)) (processTuple S_hat) P).toReal ≤
        min (shannonEntropyRVReal (processTuple (E j)) P)
          (shannonEntropyRVReal (processTuple S_hat) P) ∧
      min (shannonEntropyRVReal (processTuple (E j)) P)
        (shannonEntropyRVReal (processTuple S_hat) P) ≤
        ((n + 1 : ℕ) : ℝ) * Real.log (Fintype.card ε) ∧
      (mutualInfoRV (processTuple (E j)) (processTuple S_hat) P).toReal ≤
        ((n + 1 : ℕ) : ℝ) * Real.log (Fintype.card ε) ∧
      mutualInfoRV (processTuple (E j)) (processTuple S_hat) P < ⊤ := by
  have hE_all : AEMeasurable (fun ω j ↦ processTuple (E j) ω) P :=
    AEMeasurable.of_eval fun j ↦ aemeasurable_processTuple (hE j)
  have hS_tup : AEMeasurable (processTuple S_hat) P := aemeasurable_processTuple hS_hat
  have hcond0 : condEntropyRVReal (processTuple S_hat) (fun ω j ↦ processTuple (E j) ω) P = 0 := by
    rw [hrecon]
    exact condEntropyRVReal_comp_self hf hE_all
  refine ⟨hcond0, ?_, fun j ↦ ?_⟩
  · rw [mutualInfoRV_comm hE_all hS_tup,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hS_tup hE_all, hcond0, sub_zero]
  · have hEj : AEMeasurable (processTuple (E j)) P := aemeasurable_processTuple (hE j)
    have hmin_le :
        (mutualInfoRV (processTuple (E j)) (processTuple S_hat) P).toReal ≤
          min (shannonEntropyRVReal (processTuple (E j)) P)
            (shannonEntropyRVReal (processTuple S_hat) P) := by
      refine le_min ?_ ?_
      · rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hEj hS_tup]
        linarith [condEntropyRVReal_nonneg (processTuple (E j)) (processTuple S_hat) P]
      · rw [mutualInfoRV_comm hEj hS_tup,
          toReal_mutualInfoRV_eq_sub_condEntropyRVReal hS_tup hEj]
        linarith [condEntropyRVReal_nonneg (processTuple S_hat) (processTuple (E j)) P]
    have hmin_card :
        min (shannonEntropyRVReal (processTuple (E j)) P)
            (shannonEntropyRVReal (processTuple S_hat) P) ≤
          ((n + 1 : ℕ) : ℝ) * Real.log (Fintype.card ε) := by
      refine (min_le_left _ _).trans ?_
      rw [shannonEntropyRVReal_def]
      refine (shannonEntropyReal_le_log_card _).trans_eq ?_
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    exact ⟨ENNReal.toReal_nonneg, hmin_le, hmin_card, hmin_le.trans hmin_card,
      lt_top_iff_ne_top.mpr (mutualInfoRV_ne_top_of_fintype _ _ P)⟩

end DeterministicReconstructionDichotomy

end Papers.arxiv_2501_16762

end
