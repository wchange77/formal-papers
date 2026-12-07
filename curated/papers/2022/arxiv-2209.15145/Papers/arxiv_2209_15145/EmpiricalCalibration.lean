module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Jung, Georgy Noarov, Ramya
   Ramalingam, Aaron Roth, "Batch Multivalid Conformal Prediction", arXiv:2209.15145 (v1),
   https://arxiv.org/abs/2209.15145. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15145.Concentration

/-!
# Empirical Bucket, Conditional CDF, and Quantile Calibration Concentration

This module formalizes the empirical bucket-mass, joint bucket-CDF, conditional CDF, squared
quantile-deviation, and unconditional single-bucket squared quantile calibration error
concentration bounds of Appendix D.2 from *Batch Multivalid Conformal Prediction*
(`arXiv:2209.15145v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_15145.prob_measure_mult_chernoff_compl_le`,
  `Papers.arxiv_2209_15145.prob_measure_mult_chernoff`: multiplicative Chernoff concentration for
  empirical bucket mass $\tilde{\mathcal{S}}_S(B \times \mathbb{R})$.
* `Papers.arxiv_2209_15145.prob_measure_cdf_mult_chernoff_compl_le`,
  `Papers.arxiv_2209_15145.prob_measure_cdf_mult_chernoff`: multiplicative Chernoff concentration
  for joint bucket-CDF mass $\tilde{\mathcal{S}}_S(\{(x, s) \mid s \le f(x) \wedge x \in B\})$.
* `Papers.arxiv_2209_15145.add_cdf_chernoff_compl_le`,
  `Papers.arxiv_2209_15145.add_cdf_chernoff`: empirical conditional CDF concentration on a
  measurable bucket $B \subseteq \mathcal{X}$.
* `Papers.arxiv_2209_15145.quantile_difference_squared_chernoff_compl_le`,
  `Papers.arxiv_2209_15145.quantile_difference_squared_chernoff`: concentration of squared
  conditional quantile deviation $(q - \mathcal{S}(s \le f(x) \mid x \in B))^2$.
* `Papers.arxiv_2209_15145.quantile_error_add_chernoff_compl_le`,
  `Papers.arxiv_2209_15145.quantile_error_add_chernoff`,
  `Papers.arxiv_2209_15145.quantile_error_add_chernoff_tight_compl_le`,
  `Papers.arxiv_2209_15145.quantile_error_add_chernoff_tight`: unconditional additive
  concentration of single-bucket unnormalized squared quantile calibration error and its sharpened
  rational Bernstein variant.
* `Papers.arxiv_2209_15145.bucketQuantileError_add_chernoff_compl_le`,
  `Papers.arxiv_2209_15145.bucketQuantileError_add_chernoff`,
  `Papers.arxiv_2209_15145.bucketQuantileError_bernstein_compl_le`,
  `Papers.arxiv_2209_15145.bucketQuantileError_bernstein_bound`: direct specializations to
  `bucketQuantileError` on level-group buckets `levelGroupSet f v G`.

## Source correspondence

* Lemma D.3 (`lem:prob-measure-mult-chernoff`, `main.tex`,
  lines 1082--1091): `prob_measure_mult_chernoff_compl_le`, `prob_measure_mult_chernoff`.
* Lemma D.4 (`lem:prob-measure-cdf-mult-chernoff`, `main.tex`, lines 1092--1101):
  `prob_measure_cdf_mult_chernoff_compl_le`, `prob_measure_cdf_mult_chernoff`.
* Lemma D.5 (`lem:add-cdf-chernoff`, `main.tex`, lines 1105--1139):
  `add_cdf_chernoff_compl_le`, `add_cdf_chernoff`.
* Lemma D.6 (`lem:quantile-difference-squared-chernoff`, `main.tex`, lines 1142--1159):
  `quantile_difference_squared_chernoff_compl_le`, `quantile_difference_squared_chernoff`.
* Lemma D.7 (`lem:quantile-error-add-chernoff`, `main.tex`, lines 1164--1208):
  `quantile_error_add_chernoff_compl_le`, `quantile_error_add_chernoff`,
  `quantile_error_add_chernoff_tight_compl_le`, `quantile_error_add_chernoff_tight`,
  `bucketQuantileError_add_chernoff_compl_le`, `bucketQuantileError_add_chernoff`,
  `bucketQuantileError_bernstein_compl_le`, `bucketQuantileError_bernstein_bound`.

## Formalization Notes

* In Lemmas D.3 and D.4 (`lem:prob-measure-mult-chernoff` and `lem:prob-measure-cdf-mult-chernoff`,
  `main.tex`, lines 1082--1101), the inequalities hold with probability at least $1 - \delta$
  (rather than deterministically) and require the $\eta \le 1$ condition inherited from Theorem D.2
  (`thm:mult-chernoff-bound`); counterexamples for $\eta > 1$ are formalized in
  `Papers/arxiv_2209_15145/Errata.lean` and documented in `README.md#formalization-notes`. By
  combining `empirical_measure_bernstein_compl_le` with the $\le 1 / 2$ relative-error regime on
  $\mathcal{S}(B \times \mathbb{R})$, Lemmas D.5, D.6, and D.7 require no $\eta \le 1$ restriction
  on joint bucket-CDF probabilities, and Lemma D.7 holds unconditionally for all bucket masses.
-/

public section

namespace Papers.arxiv_2209_15145

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Internal probability and conditional-measure helpers -/

section InternalHelpers

private theorem measureReal_mono_any {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B : Set Ω} (hAB : A ⊆ B) :
    P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top P B) (measure_mono hAB)

private theorem measureReal_le_add_of_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A B C : Set Ω} (h : A ⊆ B ∪ C) :
    P.real A ≤ P.real B + P.real C := by
  have hle : P A ≤ P B + P C := (measure_mono h).trans (measure_union_le B C)
  rw [Measure.real, Measure.real, Measure.real,
    ← ENNReal.toReal_add (measure_ne_top P B) (measure_ne_top P C)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top P B, measure_ne_top P C⟩) hle

private theorem probReal_compl_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Set Ω} (hG : MeasurableSet G) :
    P.real Gᶜ = 1 - P.real G := by
  have hle : P G ≤ 1 := (measure_mono (Set.subset_univ G)).trans_eq measure_univ
  rw [Measure.real, Measure.real, measure_compl hG (measure_ne_top P G), measure_univ,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one]

private theorem probReal_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G A : Set Ω}
    (hG : MeasurableSet G) (hGA : G ⊆ A) {δ : ℝ} (hδ : P.real Gᶜ ≤ δ) :
    1 - δ ≤ P.real A ∧ P.real Aᶜ ≤ δ := by
  have hcompl : P.real Aᶜ ≤ P.real Gᶜ :=
    measureReal_mono_any (Set.compl_subset_compl.mpr hGA)
  have hmono : P.real G ≤ P.real A := measureReal_mono_any hGA
  have hprob : P.real Gᶜ = 1 - P.real G := probReal_compl_eq hG
  exact ⟨by linarith, hcompl.trans hδ⟩

private theorem probReal_abs_sub_le_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ : Measurable φ) {c t δ : ℝ}
    (hδ : P.real {ω | |φ ω - c| ≤ t}ᶜ ≤ δ) :
    1 - δ ≤ P.real {ω | |φ ω - c| ≤ t} :=
  (probReal_ge_one_sub_of_compl_le
    (measurableSet_le (continuous_abs.measurable.comp (hφ.sub measurable_const)) measurable_const)
    Set.Subset.rfl hδ).1

private theorem probReal_const_sub_le_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → ℝ} (hφ : Measurable φ) {c t δ : ℝ}
    (hδ : P.real {ω | |c - φ ω| ≤ t}ᶜ ≤ δ) :
    1 - δ ≤ P.real {ω | |c - φ ω| ≤ t} :=
  (probReal_ge_one_sub_of_compl_le
    (measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub hφ)) measurable_const)
    Set.Subset.rfl hδ).1

private theorem mul_sqrt_div_mul_eq {p c m : ℝ} (hp : 0 < p) (hm : 0 < m) :
    p * √(c / (m * p)) = √(c * p / m) := by
  calc
    p * √(c / (m * p)) = √(p ^ 2) * √(c / (m * p)) := by rw [Real.sqrt_sq hp.le]
    _ = √(p ^ 2 * (c / (m * p))) := (Real.sqrt_mul (sq_nonneg p) _).symm
    _ = √(c * p / m) := by congr 1; field_simp [hm.ne', hp.ne']

private theorem measurable_empiricalScoreMeasure_real {𝒳 : Type*} [MeasurableSpace 𝒳]
    {n : ℕ} [NeZero n] {E : Set (𝒳 × ℝ)} (hE : MeasurableSet E) :
    Measurable fun S : Fin n → 𝒳 × ℝ ↦ (empiricalScoreMeasure S).real E := by
  have heq : (fun S : Fin n → 𝒳 × ℝ ↦ (empiricalScoreMeasure S).real E) =
      fun S ↦ ((n : ℝ))⁻¹ * ∑ k : Fin n, E.indicator (1 : 𝒳 × ℝ → ℝ) (S k) := by
    ext S
    exact empiricalScoreMeasure_apply_real S hE
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_const.indicator hE).comp (measurable_pi_apply k))

private theorem cond_real_mem_Icc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (B A : Set α) :
    (μ[|B]).real A ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  by_cases h0 : μ B = 0
  · simp [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0, Measure.real]
  · by_cases htop : μ B = ⊤
    · simp [ProbabilityTheory.cond, htop, Measure.real]
    · have _ : IsProbabilityMeasure (μ[|B]) :=
        ProbabilityTheory.cond_isProbabilityMeasure_of_finite h0 htop
      exact measureReal_le_one

private theorem cond_real_mul_measureReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {B : Set α} (hB : MeasurableSet B) (A : Set α) :
    (μ[|B]).real A * μ.real B = μ.real (B ∩ A) := by
  by_cases h0 : μ B = 0
  · have hsub : μ (B ∩ A) = 0 := measure_mono_null Set.inter_subset_left h0
    simp [Measure.real, h0, hsub]
  · have hmul := ProbabilityTheory.cond_mul_eq_inter hB A μ
    simp only [Measure.real]
    rw [← ENNReal.toReal_mul, hmul]

private theorem cond_real_eq_div_of_pos {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {B : Set α} (hB : MeasurableSet B)
    (A : Set α) (hpos : 0 < μ.real B) :
    (μ[|B]).real A = μ.real (B ∩ A) / μ.real B := by
  rw [eq_div_iff hpos.ne']
  exact cond_real_mul_measureReal μ hB A

end InternalHelpers

/-! ### Empirical Bucket, Conditional CDF, and Quantile Calibration Concentration -/

section EmpiricalCDFConcentration

/-- Failure-probability multiplicative Chernoff bound for empirical bucket mass
$\tilde{\mathcal{S}}_S(B \times \mathbb{R})$ when $0 < \delta \le 2$,
$\mathcal{S}(B \times \mathbb{R}) > 0$, and
$\sqrt{3 \log(2 / \delta) / (n \mathcal{S}(B \times \mathbb{R}))} \le 1$. -/
theorem prob_measure_mult_chernoff_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hpB : 0 < 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))
    (hη : √(3 * Real.log (2 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))) ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |(empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) -
          𝒮.real (B ×ˢ (Set.univ : Set ℝ))| ≤
        √(3 * Real.log (2 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ))}ᶜ ≤ δ :=
  empirical_event_mult_chernoff_compl_le 𝒮 (hB.prod MeasurableSet.univ) hδ0 hδ2 hpB hη

/-- High-probability $(1 - \delta)$ multiplicative Chernoff bound for empirical bucket mass:
for a measurable feature subset $B \subseteq \mathcal{X}$ with
$\mathcal{S}(B \times \mathbb{R}) > 0$, $0 < \delta \le 2$, and
$\sqrt{3 \log(2 / \delta) / (n \mathcal{S}(B \times \mathbb{R}))} \le 1$, with probability at least
$1 - \delta$ over $S \sim \mathcal{S}^n$,
$|\tilde{\mathcal{S}}_S(B \times \mathbb{R}) - \mathcal{S}(B \times \mathbb{R})| \le
\sqrt{3 \log(2 / \delta) \mathcal{S}(B \times \mathbb{R}) / n}$. -/
theorem prob_measure_mult_chernoff {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hpB : 0 < 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))
    (hη : √(3 * Real.log (2 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))) ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |(empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) -
          𝒮.real (B ×ˢ (Set.univ : Set ℝ))| ≤
        √(3 * Real.log (2 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ))} :=
  probReal_abs_sub_le_of_compl_le (measurable_empiricalScoreMeasure_real (hB.prod .univ))
    (prob_measure_mult_chernoff_compl_le 𝒮 hB hδ0 hδ2 hpB hη)

/-- Failure-probability multiplicative Chernoff bound for joint bucket-CDF empirical mass
$\tilde{\mathcal{S}}_S(\{(x, s) \mid s \le f(x) \wedge x \in B\})$ together with monotonicity in
$\mathcal{S}(B \times \mathbb{R})$ when $0 < \delta \le 2$ and the relative deviation parameter
satisfies $\eta \le 1$. -/
theorem prob_measure_cdf_mult_chernoff_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hpE : 0 < 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B})
    (hη : √(3 * Real.log (2 / δ) /
      ((n : ℝ) * 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B})) ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |(empiricalScoreMeasure S).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} -
          𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}| ≤
        √(3 * Real.log (2 / δ) * 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} / (n : ℝ)) ∧
        √(3 * Real.log (2 / δ) * 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} / (n : ℝ)) ≤
          √(3 * Real.log (2 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ))}ᶜ ≤ δ := by
  have hE : MeasurableSet {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} :=
    (measurableSet_le measurable_snd (hf.comp measurable_fst)).inter (hB.preimage measurable_fst)
  have hlog_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  have hle_B : 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} ≤
      𝒮.real (B ×ˢ (Set.univ : Set ℝ)) :=
    measureReal_mono_any fun ⟨x, s⟩ hx ↦ ⟨hx.2, trivial⟩
  have hsqrt_le : √(3 * Real.log (2 / δ) *
        𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} / (n : ℝ)) ≤
      √(3 * Real.log (2 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) := by
    gcongr
  have hsub : {S : Fin n → 𝒳 × ℝ |
      |(empiricalScoreMeasure S).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} -
          𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}| ≤
        √(3 * Real.log (2 / δ) * 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} / (n : ℝ)) ∧
      √(3 * Real.log (2 / δ) * 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} / (n : ℝ)) ≤
        √(3 * Real.log (2 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ))}ᶜ ⊆
      {S | |(empiricalScoreMeasure S).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} -
          𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}| ≤
        √(3 * Real.log (2 / δ) * 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} / (n : ℝ))}ᶜ := by
    intro S hS h1
    exact hS ⟨h1, hsqrt_le⟩
  exact (measureReal_mono_any hsub).trans
    (empirical_event_mult_chernoff_compl_le 𝒮 hE hδ0 hδ2 hpE hη)

/-- High-probability $(1 - \delta)$ multiplicative Chernoff bound for joint bucket-CDF empirical
mass together with monotonicity in the ambient bucket probability
$\mathcal{S}(B \times \mathbb{R})$ when $0 < \delta \le 2$ and $\eta \le 1$. -/
theorem prob_measure_cdf_mult_chernoff {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hpE : 0 < 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B})
    (hη : √(3 * Real.log (2 / δ) /
      ((n : ℝ) * 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B})) ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |(empiricalScoreMeasure S).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} -
          𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}| ≤
        √(3 * Real.log (2 / δ) * 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} / (n : ℝ)) ∧
        √(3 * Real.log (2 / δ) * 𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} / (n : ℝ)) ≤
          √(3 * Real.log (2 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ))} := by
  have hE : MeasurableSet {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} :=
    (measurableSet_le measurable_snd (hf.comp measurable_fst)).inter (hB.preimage measurable_fst)
  exact (probReal_ge_one_sub_of_compl_le
    ((measurableSet_le
      (continuous_abs.measurable.comp
        ((measurable_empiricalScoreMeasure_real hE).sub measurable_const))
      measurable_const).inter (MeasurableSet.const _))
    Set.Subset.rfl (prob_measure_cdf_mult_chernoff_compl_le 𝒮 hB hf hδ0 hδ2 hpE hη)).1

private theorem prob_measure_cdf_outer_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hpB : 0 < 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))
    (hcond : √(3 * Real.log (2 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))) ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |(empiricalScoreMeasure S).real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} -
          𝒮.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}| ≤
        √(3 * Real.log (2 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ))}ᶜ ≤ δ := by
  let E : Set (𝒳 × ℝ) := {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd (hf.comp measurable_fst)).inter (hB.preimage measurable_fst)
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set L : ℝ := Real.log (2 / δ)
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  set pB : ℝ := 𝒮.real (B ×ˢ (Set.univ : Set ℝ))
  have hpE_le : 𝒮.real E ≤ pB := measureReal_mono_any fun ⟨x, s⟩ hx ↦ ⟨hx.2, trivial⟩
  set M : ℝ := √(3 * L * pB / (n : ℝ))
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM_sq : M ^ 2 = 3 * L * pB / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hratio : 3 * L / ((n : ℝ) * pB) ≤ 1 / 4 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hcond
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity), show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      at hsq
  have hL_le : L / (n : ℝ) ≤ pB / 12 := by
    have := mul_le_mul_of_nonneg_right hratio hpB.le
    have hsimp : 3 * L / ((n : ℝ) * pB) * pB = 3 * (L / (n : ℝ)) := by
      field_simp [hnr_pos.ne', hpB.ne']
    linarith
  have hterm1 : √(2 * L * 𝒮.real E / (n : ℝ)) ≤ 8 / 9 * M := by
    rw [← Real.sqrt_sq (show 0 ≤ 8 / 9 * M by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : 2 * L * 𝒮.real E / (n : ℝ) ≤ 2 * (L * pB / (n : ℝ)) := by
      calc
        2 * L * 𝒮.real E / (n : ℝ) ≤ 2 * L * pB / (n : ℝ) := by gcongr
        _ = 2 * (L * pB / (n : ℝ)) := by ring
    have h2 : (8 / 9 * M) ^ 2 = 64 / 27 * (L * pB / (n : ℝ)) := by rw [mul_pow, hM_sq]; ring
    have h3 : 0 ≤ L * pB / (n : ℝ) := by positivity
    linarith
  have hterm2 : 2 * L / (3 * (n : ℝ)) ≤ 1 / 9 * M := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * L / (3 * (n : ℝ)) by positivity),
      ← Real.sqrt_sq (show 0 ≤ 1 / 9 * M by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (2 * L / (3 * (n : ℝ))) ^ 2 = 4 / 9 * (L / (n : ℝ)) * (L / (n : ℝ)) := by ring
    have h2 : 4 / 9 * (L / (n : ℝ)) * (L / (n : ℝ)) ≤
        4 / 9 * (pB / 12) * (L / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL_le (by norm_num)) (by positivity)
    have h3 : (1 / 9 * M) ^ 2 = 4 / 9 * (pB / 12) * (L / (n : ℝ)) := by
      rw [mul_pow, hM_sq]; ring
    linarith
  have hsum_le : √(2 * L * 𝒮.real E / (n : ℝ)) + 2 * L / (3 * (n : ℝ)) ≤ M := by linarith
  have hsub : {S : Fin n → 𝒳 × ℝ | |(empiricalScoreMeasure S).real E - 𝒮.real E| ≤ M}ᶜ ⊆
      {S | |(empiricalScoreMeasure S).real E - 𝒮.real E| ≤
        √(2 * L * 𝒮.real E / (n : ℝ)) + 2 * L / (3 * (n : ℝ))}ᶜ := by
    intro S hS hbern
    exact hS (hbern.trans hsum_le)
  exact (measureReal_mono_any hsub).trans
    (empirical_measure_bernstein_compl_le 𝒮 (n := n) hE hδ0 hδ2)

private theorem measurable_emp_cond_cdf {𝒳 : Type*} [MeasurableSpace 𝒳]
    {n : ℕ} [NeZero n] {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f) :
    Measurable fun S : Fin n → 𝒳 × ℝ ↦
      ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1} := by
  have hB_prod : MeasurableSet (B ×ˢ (Set.univ : Set ℝ)) := hB.prod MeasurableSet.univ
  have hF : MeasurableSet {p : 𝒳 × ℝ | p.2 ≤ f p.1} :=
    measurableSet_le measurable_snd (hf.comp measurable_fst)
  have heq : (fun S : Fin n → 𝒳 × ℝ ↦
      ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) =
      fun S ↦ ((empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)))⁻¹ *
        (empiricalScoreMeasure S).real ((B ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ f p.1}) := by
    ext S
    by_cases h0 : (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) = 0
    · have hm0 : empiricalScoreMeasure S (B ×ˢ (Set.univ : Set ℝ)) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)
      rw [h0]
      simp [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hm0, Measure.real]
    · have hp : 0 < (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      rw [cond_real_eq_div_of_pos (empiricalScoreMeasure S) hB_prod _ hp, div_eq_inv_mul]
  rw [heq]
  exact (measurable_empiricalScoreMeasure_real hB_prod).inv.mul
    (measurable_empiricalScoreMeasure_real (hB_prod.inter hF))

/-- Failure-probability conditional CDF concentration on a measurable bucket
$B \subseteq \mathcal{X}$ with $\mathcal{S}(B \times \mathbb{R}) > 0$ when $0 < \delta \le 4$ and
$\sqrt{3 \log(4 / \delta) / (n \mathcal{S}(B \times \mathbb{R}))} \le 1 / 2$. -/
theorem add_cdf_chernoff_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 4)
    (hpB : 0 < 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))
    (hcond : √(3 * Real.log (4 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))) ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
            {p : 𝒳 × ℝ | p.2 ≤ f p.1} -
          (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}| ≤
        5 * √(3 * Real.log (4 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ))))}ᶜ ≤ δ := by
  have hB_prod : MeasurableSet (B ×ˢ (Set.univ : Set ℝ)) := hB.prod MeasurableSet.univ
  let E : Set (𝒳 × ℝ) := {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}
  have hinter : (B ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ f p.1} = E := by
    ext ⟨x, s⟩; simp [E, and_comm]
  have hδhalf0 : 0 < δ / 2 := by linarith
  have hδhalf2 : δ / 2 ≤ 2 := by linarith
  have hlog_eq : 2 / (δ / 2) = 4 / δ := by ring
  set pB : ℝ := 𝒮.real (B ×ˢ (Set.univ : Set ℝ))
  set x : ℝ := √(3 * Real.log (4 / δ) / ((n : ℝ) * pB))
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
  set ε : ℝ := √(3 * Real.log (4 / δ) * pB / (n : ℝ))
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_eq : ε = pB * x := (mul_sqrt_div_mul_eq hpB hnr_pos).symm
  have h1 := prob_measure_mult_chernoff_compl_le 𝒮 (n := n) hB hδhalf0 hδhalf2 hpB
    (by rw [hlog_eq]; exact hcond.trans (by norm_num))
  have h2 := prob_measure_cdf_outer_compl_le 𝒮 (n := n) hB hf hδhalf0 hδhalf2 hpB
    (by rwa [hlog_eq])
  rw [hlog_eq] at h1 h2
  refine (measureReal_le_add_of_subset (B := {S | |(empiricalScoreMeasure S).real
        (B ×ˢ (Set.univ : Set ℝ)) - pB| ≤ ε}ᶜ)
      (C := {S | |(empiricalScoreMeasure S).real E - 𝒮.real E| ≤ ε}ᶜ) ?_).trans (by linarith)
  intro S hS
  rw [Set.mem_union]
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hB_good, hE_good⟩
  simp only [Set.mem_compl_iff, not_not, Set.mem_ofPred_eq] at hB_good hE_good
  apply hS
  simp only [Set.mem_ofPred_eq]
  set pHat : ℝ := (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ))
  set c : ℝ := 𝒮.real E
  set cHat : ℝ := (empiricalScoreMeasure S).real E
  have hpHat_lb : pB * (1 - x) ≤ pHat := by linarith [(abs_sub_le_iff.mp hB_good).2, hε_eq]
  have hpHat_ub : pHat ≤ pB * (1 + x) := by linarith [(abs_sub_le_iff.mp hB_good).1, hε_eq]
  have hpHat_pos : 0 < pHat := by nlinarith [hcond, hpB]
  have hc_nn : 0 ≤ c := measureReal_nonneg
  have hc_le : c ≤ pB := measureReal_mono_any fun ⟨u, s⟩ hu ↦ ⟨hu.2, trivial⟩
  have hcHat_nn : 0 ≤ cHat := measureReal_nonneg
  have hcHat_ub : cHat ≤ c + pB * x := by linarith [(abs_sub_le_iff.mp hE_good).1, hε_eq]
  have hcHat_lb : c - pB * x ≤ cHat := by linarith [(abs_sub_le_iff.mp hE_good).2, hε_eq]
  rw [cond_real_eq_div_of_pos (empiricalScoreMeasure S) hB_prod _ hpHat_pos,
    cond_real_eq_div_of_pos 𝒮 hB_prod _ hpB, hinter]
  change |cHat / pHat - c / pB| ≤ 5 * x
  have h1mx_pos : 0 < 1 - x := by linarith [hcond]
  have hupper : cHat / pHat ≤ c / pB + 5 * x := by
    have hstep1 : cHat / pHat ≤ (c + pB * x) / (pB * (1 - x)) :=
      (div_le_div_of_nonneg_right hcHat_ub hpHat_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hpB h1mx_pos) hpHat_lb)
    have hstep2 : (c + pB * x) / (pB * (1 - x)) = (c / pB + x) / (1 - x) := by
      field_simp [hpB.ne', h1mx_pos.ne']
    have hstep3 : (c / pB + x) / (1 - x) ≤ (c / pB + x) * (1 + 2 * x) := by
      rw [div_le_iff₀ h1mx_pos]
      have hcp_nn : 0 ≤ c / pB + x := by positivity
      have h12 : 1 ≤ (1 + 2 * x) * (1 - x) := by nlinarith [hx_nn, hcond]
      nlinarith
    have hcp_le1 : c / pB ≤ 1 := (div_le_one hpB).mpr hc_le
    nlinarith [hx_nn, hcond]
  have hlower : c / pB - 5 * x ≤ cHat / pHat := by
    by_cases hcx : c - pB * x ≤ 0
    · have hcx' : c / pB ≤ x := by rw [div_le_iff₀ hpB]; linarith
      have : 0 ≤ cHat / pHat := div_nonneg hcHat_nn hpHat_pos.le
      linarith [hx_nn]
    · push Not at hcx
      have h1px_pos : 0 < 1 + x := by linarith [hx_nn]
      have hstep1 : (c - pB * x) / (pB * (1 + x)) ≤ cHat / pHat :=
        (div_le_div_of_nonneg_left hcx.le hpHat_pos hpHat_ub).trans
          (div_le_div_of_nonneg_right hcHat_lb hpHat_pos.le)
      have hstep2 : (c - pB * x) / (pB * (1 + x)) = (c / pB - x) / (1 + x) := by
        field_simp [hpB.ne', h1px_pos.ne']
      have hstep3 : (c / pB - x) * (1 - x) ≤ (c / pB - x) / (1 + x) := by
        rw [le_div_iff₀ h1px_pos]
        have hcp_pos : 0 < c / pB - x := by rw [sub_pos, lt_div_iff₀ hpB]; linarith
        have h11 : (1 - x) * (1 + x) ≤ 1 := by nlinarith [hx_nn]
        nlinarith
      have hcp_le1 : c / pB ≤ 1 := (div_le_one hpB).mpr hc_le
      nlinarith [hx_nn, hcond]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- High-probability $(1 - \delta)$ conditional CDF concentration on a measurable bucket
$B \subseteq \mathcal{X}$ with $\mathcal{S}(B \times \mathbb{R}) > 0$ when $0 < \delta \le 4$ and
$\sqrt{3 \log(4 / \delta) / (n \mathcal{S}(B \times \mathbb{R}))} \le 1 / 2$. -/
theorem add_cdf_chernoff {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 4)
    (hpB : 0 < 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))
    (hcond : √(3 * Real.log (4 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))) ≤ 1 / 2) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
            {p : 𝒳 × ℝ | p.2 ≤ f p.1} -
          (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}| ≤
        5 * √(3 * Real.log (4 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ))))} :=
  probReal_abs_sub_le_of_compl_le (measurable_emp_cond_cdf hB hf)
    (add_cdf_chernoff_compl_le 𝒮 hB hf hδ0 hδ4 hpB hcond)

/-- Failure-probability concentration for squared conditional quantile deviation
$(q - \mathcal{S}(s \le f(x) \mid x \in B))^2$ when $q \in [0, 1]$, $0 < \delta \le 4$,
$\mathcal{S}(B \times \mathbb{R}) > 0$, and
$\sqrt{3 \log(4 / \delta) / (n \mathcal{S}(B \times \mathbb{R}))} \le 1 / 2$. -/
theorem quantile_difference_squared_chernoff_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 4)
    (hpB : 0 < 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))
    (hcond : √(3 * Real.log (4 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))) ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |(q - (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 -
          (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
            {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2| ≤
        20 * √(3 * Real.log (4 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ))))}ᶜ ≤ δ := by
  refine (measureReal_mono_any ?_).trans
    (add_cdf_chernoff_compl_le 𝒮 hB hf hδ0 hδ4 hpB hcond)
  intro S hS hcdf
  apply hS
  simp only [Set.mem_ofPred_eq] at hcdf ⊢
  set a : ℝ := (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}
  set b : ℝ := ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
    {p : 𝒳 × ℝ | p.2 ≤ f p.1}
  obtain ⟨ha0, ha1⟩ := cond_real_mem_Icc 𝒮 (B ×ˢ (Set.univ : Set ℝ)) {p : 𝒳 × ℝ | p.2 ≤ f p.1}
  obtain ⟨hb0, hb1⟩ := cond_real_mem_Icc (empiricalScoreMeasure S)
    (B ×ˢ (Set.univ : Set ℝ)) {p : 𝒳 × ℝ | p.2 ≤ f p.1}
  have hfactor : |(q - a) ^ 2 - (q - b) ^ 2| = |b - a| * |2 * q - (a + b)| := by
    rw [← abs_mul]; congr 1; ring
  have h2q : |2 * q - (a + b)| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |(q - a) ^ 2 - (q - b) ^ 2| = |b - a| * |2 * q - (a + b)| := hfactor
    _ ≤ |b - a| * 4 := mul_le_mul_of_nonneg_left h2q (abs_nonneg _)
    _ ≤ 20 * √(3 * Real.log (4 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))) := by
      linarith

/-- High-probability $(1 - \delta)$ concentration of squared conditional quantile deviation
$(q - \mathcal{S}(s \le f(x) \mid x \in B))^2$ for $q \in [0, 1]$, $0 < \delta \le 4$,
$\mathcal{S}(B \times \mathbb{R}) > 0$, and
$\sqrt{3 \log(4 / \delta) / (n \mathcal{S}(B \times \mathbb{R}))} \le 1 / 2$. -/
theorem quantile_difference_squared_chernoff {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 4)
    (hpB : 0 < 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))
    (hcond : √(3 * Real.log (4 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)))) ≤ 1 / 2) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |(q - (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 -
          (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
            {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2| ≤
        20 * √(3 * Real.log (4 / δ) / ((n : ℝ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ))))} :=
  probReal_const_sub_le_of_compl_le
    ((measurable_const.sub (measurable_emp_cond_cdf hB hf)).pow_const 2)
    (quantile_difference_squared_chernoff_compl_le 𝒮 hB hf hq0 hq1 hδ0 hδ4 hpB hcond)

private theorem empirical_bucket_small_mass_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsmall : 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) < 12 * Real.log (8 / δ) / (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) ≤
        √(3 * Real.log (8 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
          12 * Real.log (8 / δ) / (n : ℝ)}ᶜ ≤ δ := by
  have hB_prod : MeasurableSet (B ×ˢ (Set.univ : Set ℝ)) := hB.prod MeasurableSet.univ
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set pB : ℝ := 𝒮.real (B ×ˢ (Set.univ : Set ℝ))
  have hpB_nn : 0 ≤ pB := measureReal_nonneg
  set L8 : ℝ := Real.log (8 / δ)
  set L2 : ℝ := Real.log (2 / δ)
  have h2d : 1 < 2 / δ := by rw [one_lt_div hδ0]; linarith
  have hL2_pos : 0 < L2 := Real.log_pos h2d
  have hL2_le_L8 : L2 ≤ L8 :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ0.le)
  have hL8_pos : 0 < L8 := hL2_pos.trans_le hL2_le_L8
  by_cases hpB11 : pB ≤ 11 * L8 / (n : ℝ)
  · refine (measureReal_mono_any ?_).trans
      (empirical_measure_bernstein_compl_le 𝒮 (n := n) hB_prod hδ0 (by linarith))
    intro S hS hbern
    apply hS
    simp only [Set.mem_ofPred_eq] at hbern ⊢
    have hub : (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) - pB ≤
        √(2 * L2 * pB / (n : ℝ)) + 2 * L2 / (3 * (n : ℝ)) :=
      (abs_sub_le_iff.mp hbern).1
    have hsq_cmp : √(2 * L2 * pB / (n : ℝ)) ≤ √(3 * L8 * pB / (n : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hpB_nn) hnr_pos.le)
    have hlin_cmp : 2 * L2 / (3 * (n : ℝ)) ≤ L8 / (n : ℝ) := by
      have : 2 * L2 ≤ 3 * L8 := by linarith
      rw [div_le_div_iff₀ (by positivity) hnr_pos]
      nlinarith
    have h12 : 11 * L8 / (n : ℝ) + L8 / (n : ℝ) = 12 * L8 / (n : ℝ) := by ring
    linarith
  · push Not at hpB11
    have hpB_pos : 0 < pB := lt_trans (by positivity) hpB11
    have hη_le1 : √(3 * L2 / ((n : ℝ) * pB)) ≤ 1 := by
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_one (by positivity)]
      have : 11 * L8 < (n : ℝ) * pB := (div_lt_iff₀' hnr_pos).mp hpB11
      linarith
    refine (measureReal_mono_any ?_).trans
      (prob_measure_mult_chernoff_compl_le 𝒮 (n := n) hB hδ0 (by linarith) hpB_pos hη_le1)
    intro S hS hmult
    apply hS
    simp only [Set.mem_ofPred_eq] at hmult ⊢
    have hub : (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) - pB ≤
        √(3 * L2 * pB / (n : ℝ)) := (abs_sub_le_iff.mp hmult).1
    have hsq_cmp : √(3 * L2 * pB / (n : ℝ)) ≤ √(3 * L8 * pB / (n : ℝ)) := by gcongr
    linarith [hsmall]

/-- Failure-probability unconditional additive concentration of single-bucket unnormalized squared
quantile calibration error for any measurable $B \subseteq \mathcal{X}$ (without any lower bound on
$\mathcal{S}(B \times \mathbb{R})$), measurable $f : \mathcal{X} \to \mathbb{R}$, $q \in [0, 1]$,
and $0 < \delta \le 1$. -/
theorem quantile_error_add_chernoff_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |𝒮.real (B ×ˢ (Set.univ : Set ℝ)) *
            (q - (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 -
          (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) *
            (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
              {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2| ≤
        21 * √(3 * Real.log (8 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
          12 * Real.log (8 / δ) / (n : ℝ)}ᶜ ≤ δ := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set pB : ℝ := 𝒮.real (B ×ˢ (Set.univ : Set ℝ))
  have hpB_nn : 0 ≤ pB := measureReal_nonneg
  set L8 : ℝ := Real.log (8 / δ)
  set L4 : ℝ := Real.log (4 / δ)
  have hL4_pos : 0 < L4 := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hL4_le_L8 : L4 ≤ L8 :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ0.le)
  have hL8_pos : 0 < L8 := hL4_pos.trans_le hL4_le_L8
  have hsq_le_one : ∀ (μ : Measure (𝒳 × ℝ)),
      (q - (μ[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 ≤ 1 := by
    intro μ
    obtain ⟨hr0, hr1⟩ := cond_real_mem_Icc μ (B ×ˢ (Set.univ : Set ℝ)) {p : 𝒳 × ℝ | p.2 ≤ f p.1}
    nlinarith
  by_cases hsmall : pB < 12 * L8 / (n : ℝ)
  · refine (measureReal_mono_any ?_).trans
      (empirical_bucket_small_mass_compl_le 𝒮 hB hδ0 hδ1 hsmall)
    intro S hS hpHat
    apply hS
    simp only [Set.mem_ofPred_eq] at hpHat ⊢
    have hA0 : 0 ≤ pB * (q - (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 :=
      mul_nonneg hpB_nn (sq_nonneg _)
    have hA_ub : pB * (q - (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 ≤
        12 * L8 / (n : ℝ) :=
      (mul_le_of_le_one_right hpB_nn (hsq_le_one 𝒮)).trans hsmall.le
    have hB0 : 0 ≤ (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) *
        (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
          {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 :=
      mul_nonneg measureReal_nonneg (sq_nonneg _)
    have hB_ub : (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) *
        (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
          {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 ≤
        √(3 * L8 * pB / (n : ℝ)) + 12 * L8 / (n : ℝ) :=
      (mul_le_of_le_one_right measureReal_nonneg (hsq_le_one (empiricalScoreMeasure S))).trans
        hpHat
    have hsqrt_nn : 0 ≤ √(3 * L8 * pB / (n : ℝ)) := Real.sqrt_nonneg _
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · push Not at hsmall
    have hpB_pos : 0 < pB := lt_of_lt_of_le (by positivity) hsmall
    have hcond8 : √(3 * L8 / ((n : ℝ) * pB)) ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by positivity)]
      have hnp : 12 * L8 ≤ (n : ℝ) * pB := (div_le_iff₀' hnr_pos).mp hsmall
      linarith
    have hcond4 : √(3 * L4 / ((n : ℝ) * pB)) ≤ 1 := by
      have hle : √(3 * L4 / ((n : ℝ) * pB)) ≤ √(3 * L8 / ((n : ℝ) * pB)) := by gcongr
      linarith
    have hδhalf0 : 0 < δ / 2 := by linarith
    have hlog4 : 2 / (δ / 2) = 4 / δ := by ring
    have hlog8 : 4 / (δ / 2) = 8 / δ := by ring
    have h1 := prob_measure_mult_chernoff_compl_le 𝒮 (n := n) hB hδhalf0 (by linarith) hpB_pos
      (by rwa [hlog4])
    have h2 := quantile_difference_squared_chernoff_compl_le 𝒮 (n := n) hB hf hq0 hq1 hδhalf0
      (by linarith) hpB_pos (by rwa [hlog8])
    rw [hlog4] at h1
    rw [hlog8] at h2
    refine (measureReal_le_add_of_subset
      (B := {S | |(empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) - pB| ≤
        √(3 * L4 * pB / (n : ℝ))}ᶜ)
      (C := {S | |(q - (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 -
          (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
            {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2| ≤ 20 * √(3 * L8 / ((n : ℝ) * pB))}ᶜ)
      ?_).trans (by linarith)
    intro S hS
    rw [Set.mem_union]
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hB_good, hQ_good⟩
    simp only [Set.mem_compl_iff, not_not, Set.mem_ofPred_eq] at hB_good hQ_good
    apply hS
    simp only [Set.mem_ofPred_eq]
    set uSq : ℝ := (q - (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2
    set uHatSq : ℝ := (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
      {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2
    set pHat : ℝ := (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ))
    have huHat_nn : 0 ≤ uHatSq := sq_nonneg _
    have huHat_le1 : uHatSq ≤ 1 := hsq_le_one (empiricalScoreMeasure S)
    have htri : |pB * uSq - pHat * uHatSq| ≤ pB * |uSq - uHatSq| + |pHat - pB| * uHatSq := by
      rw [show pB * uSq - pHat * uHatSq = pB * (uSq - uHatSq) + (pB - pHat) * uHatSq by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hpB_pos, abs_sub_comm pB pHat, abs_of_nonneg huHat_nn]
    have hpB_mul_sqrt : pB * √(3 * L8 / ((n : ℝ) * pB)) = √(3 * L8 * pB / (n : ℝ)) :=
      mul_sqrt_div_mul_eq hpB_pos hnr_pos
    have hB_good' : |pHat - pB| ≤ √(3 * L4 * pB / (n : ℝ)) := hB_good
    have hε1_le : |pHat - pB| * uHatSq ≤ √(3 * L8 * pB / (n : ℝ)) := by
      calc
        |pHat - pB| * uHatSq ≤ |pHat - pB| * 1 :=
          mul_le_mul_of_nonneg_left huHat_le1 (abs_nonneg _)
        _ ≤ √(3 * L4 * pB / (n : ℝ)) := by linarith
        _ ≤ √(3 * L8 * pB / (n : ℝ)) := by gcongr
    have hε2_le : pB * |uSq - uHatSq| ≤ 20 * √(3 * L8 * pB / (n : ℝ)) := by
      calc
        pB * |uSq - uHatSq| ≤ pB * (20 * √(3 * L8 / ((n : ℝ) * pB))) :=
          mul_le_mul_of_nonneg_left hQ_good hpB_pos.le
        _ = 20 * (pB * √(3 * L8 / ((n : ℝ) * pB))) := by ring
        _ = 20 * √(3 * L8 * pB / (n : ℝ)) := by rw [hpB_mul_sqrt]
    have hlin_nn : 0 ≤ 12 * L8 / (n : ℝ) := by positivity
    linarith

private theorem measurable_emp_bucket_error {𝒳 : Type*} [MeasurableSpace 𝒳]
    {n : ℕ} [NeZero n] {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    (q : ℝ) :
    Measurable fun S : Fin n → 𝒳 × ℝ ↦
      (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) *
        (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
          {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 :=
  (measurable_empiricalScoreMeasure_real (hB.prod MeasurableSet.univ)).mul
    ((measurable_const.sub (measurable_emp_cond_cdf hB hf)).pow_const 2)

/-- High-probability $(1 - \delta)$ unconditional additive concentration of single-bucket
unnormalized squared quantile calibration error for any measurable $B \subseteq \mathcal{X}$,
measurable $f : \mathcal{X} \to \mathbb{R}$, $q \in [0, 1]$, and $0 < \delta \le 1$. -/
theorem quantile_error_add_chernoff {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |𝒮.real (B ×ˢ (Set.univ : Set ℝ)) *
            (q - (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 -
          (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) *
            (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
              {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2| ≤
        21 * √(3 * Real.log (8 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
          12 * Real.log (8 / δ) / (n : ℝ)} :=
  probReal_const_sub_le_of_compl_le (measurable_emp_bucket_error hB hf q)
    (quantile_error_add_chernoff_compl_le 𝒮 hB hf hq0 hq1 hδ0 hδ1)

private theorem abs_unnormalized_quantile_error_sub_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ ν : Measure (𝒳 × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : Set 𝒳} (hB : MeasurableSet B) (f : 𝒳 → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    |μ.real (B ×ˢ (Set.univ : Set ℝ)) *
        (q - (μ[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 -
      ν.real (B ×ˢ (Set.univ : Set ℝ)) *
        (q - (ν[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2| ≤
      |μ.real (B ×ˢ (Set.univ : Set ℝ)) - ν.real (B ×ˢ (Set.univ : Set ℝ))| +
        2 * |μ.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} -
          ν.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}| := by
  have hB_prod : MeasurableSet (B ×ˢ (Set.univ : Set ℝ)) := hB.prod MeasurableSet.univ
  have hinter : (B ×ˢ (Set.univ : Set ℝ)) ∩ {p : 𝒳 × ℝ | p.2 ≤ f p.1} =
      {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} := by
    ext ⟨x, s⟩; simp [and_comm]
  have hone_dir : ∀ (m₁ m₂ : Measure (𝒳 × ℝ)) [IsFiniteMeasure m₁] [IsFiniteMeasure m₂],
      m₁.real (B ×ˢ (Set.univ : Set ℝ)) *
          (q - (m₁[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 -
        m₂.real (B ×ˢ (Set.univ : Set ℝ)) *
          (q - (m₂[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 ≤
        |m₁.real (B ×ˢ (Set.univ : Set ℝ)) - m₂.real (B ×ˢ (Set.univ : Set ℝ))| +
          2 * |m₁.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B} -
            m₂.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}| := by
    intro m₁ m₂ _ _
    set p₁ : ℝ := m₁.real (B ×ˢ (Set.univ : Set ℝ))
    set p₂ : ℝ := m₂.real (B ×ˢ (Set.univ : Set ℝ))
    set r₁ : ℝ := (m₁[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}
    set r₂ : ℝ := (m₂[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}
    set c₁ : ℝ := m₁.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}
    set c₂ : ℝ := m₂.real {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}
    have hp₂_nn : 0 ≤ p₂ := measureReal_nonneg
    obtain ⟨hr₁0, hr₁1⟩ := cond_real_mem_Icc m₁ (B ×ˢ (Set.univ : Set ℝ)) {p : 𝒳 × ℝ | p.2 ≤ f p.1}
    have hmul₁ : r₁ * p₁ = c₁ := by
      simpa [r₁, p₁, c₁, hinter] using
        cond_real_mul_measureReal m₁ hB_prod {p : 𝒳 × ℝ | p.2 ≤ f p.1}
    have hmul₂ : r₂ * p₂ = c₂ := by
      simpa [r₂, p₂, c₂, hinter] using
        cond_real_mul_measureReal m₂ hB_prod {p : 𝒳 × ℝ | p.2 ≤ f p.1}
    have hident : p₁ * (q - r₁) ^ 2 - p₂ * (q - r₂) ^ 2 =
        (q ^ 2 - r₁ ^ 2) * (p₁ - p₂) - 2 * (q - r₁) * (c₁ - c₂) - (r₁ - r₂) ^ 2 * p₂ := by
      rw [← hmul₁, ← hmul₂]
      ring
    have hdrop : (r₁ - r₂) ^ 2 * p₂ ≥ 0 := mul_nonneg (sq_nonneg _) hp₂_nn
    have hcoef1 : |q ^ 2 - r₁ ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hcoef2 : |q - r₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht1 : (q ^ 2 - r₁ ^ 2) * (p₁ - p₂) ≤ |p₁ - p₂| := by
      calc
        (q ^ 2 - r₁ ^ 2) * (p₁ - p₂) ≤ |(q ^ 2 - r₁ ^ 2) * (p₁ - p₂)| := le_abs_self _
        _ = |q ^ 2 - r₁ ^ 2| * |p₁ - p₂| := abs_mul _ _
        _ ≤ 1 * |p₁ - p₂| := mul_le_mul_of_nonneg_right hcoef1 (abs_nonneg _)
        _ = |p₁ - p₂| := one_mul _
    have ht2 : -2 * (q - r₁) * (c₁ - c₂) ≤ 2 * |c₁ - c₂| := by
      calc
        -2 * (q - r₁) * (c₁ - c₂) ≤ |-2 * (q - r₁) * (c₁ - c₂)| := le_abs_self _
        _ = 2 * |q - r₁| * |c₁ - c₂| := by
          rw [show -2 * (q - r₁) * (c₁ - c₂) = (-2) * ((q - r₁) * (c₁ - c₂)) by ring,
            abs_mul, abs_mul]; norm_num; ring
        _ ≤ 2 * 1 * |c₁ - c₂| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef2 (by norm_num))
            (abs_nonneg _)
        _ = 2 * |c₁ - c₂| := by ring
    linarith
  refine abs_sub_le_iff.mpr ⟨hone_dir μ ν, ?_⟩
  simpa [abs_sub_comm] using hone_dir ν μ

/-- Failure-probability form of the sharpened unconditional rational Bernstein concentration bound
for single-bucket unnormalized squared quantile calibration error ($0 < \delta \le 4$,
$q \in [0, 1]$). -/
theorem quantile_error_add_chernoff_tight_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 4) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |𝒮.real (B ×ˢ (Set.univ : Set ℝ)) *
            (q - (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 -
          (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) *
            (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
              {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2| ≤
        3 * √(2 * Real.log (4 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
          2 * Real.log (4 / δ) / (n : ℝ)}ᶜ ≤ δ := by
  have hB_prod : MeasurableSet (B ×ˢ (Set.univ : Set ℝ)) := hB.prod MeasurableSet.univ
  let E : Set (𝒳 × ℝ) := {p : 𝒳 × ℝ | p.2 ≤ f p.1 ∧ p.1 ∈ B}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd (hf.comp measurable_fst)).inter (hB.preimage measurable_fst)
  have hδhalf0 : 0 < δ / 2 := by linarith
  have hδhalf2 : δ / 2 ≤ 2 := by linarith
  have hlog : 2 / (δ / 2) = 4 / δ := by ring
  have h1 := empirical_measure_bernstein_compl_le 𝒮 (n := n) hB_prod hδhalf0 hδhalf2
  have h2 := empirical_measure_bernstein_compl_le 𝒮 (n := n) hE hδhalf0 hδhalf2
  rw [hlog] at h1 h2
  set L4 : ℝ := Real.log (4 / δ)
  have hL4_nn : 0 ≤ L4 := Real.log_nonneg ((one_le_div hδ0).mpr hδ4)
  have hpE_le : 𝒮.real E ≤ 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) :=
    measureReal_mono_any fun ⟨x, s⟩ hx ↦ ⟨hx.2, trivial⟩
  have hsqrt_le : √(2 * L4 * 𝒮.real E / (n : ℝ)) ≤
      √(2 * L4 * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) := by gcongr
  refine (measureReal_le_add_of_subset
    (B := {S | |(empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) -
        𝒮.real (B ×ˢ (Set.univ : Set ℝ))| ≤
      √(2 * L4 * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) + 2 * L4 / (3 * (n : ℝ))}ᶜ)
    (C := {S | |(empiricalScoreMeasure S).real E - 𝒮.real E| ≤
      √(2 * L4 * 𝒮.real E / (n : ℝ)) + 2 * L4 / (3 * (n : ℝ))}ᶜ)
    ?_).trans (by linarith)
  intro S hS
  rw [Set.mem_union]
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hB_good, hE_good⟩
  simp only [Set.mem_compl_iff, not_not, Set.mem_ofPred_eq] at hB_good hE_good
  apply hS
  simp only [Set.mem_ofPred_eq]
  have hdet := abs_unnormalized_quantile_error_sub_le 𝒮 (empiricalScoreMeasure S) hB f hq0 hq1
  change |𝒮.real (B ×ˢ (Set.univ : Set ℝ)) *
        (q - (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 -
      (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) *
        (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
          {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2| ≤
      |𝒮.real (B ×ˢ (Set.univ : Set ℝ)) -
        (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ))| +
        2 * |𝒮.real E - (empiricalScoreMeasure S).real E| at hdet
  rw [abs_sub_comm (𝒮.real (B ×ˢ (Set.univ : Set ℝ))) _, abs_sub_comm (𝒮.real E) _] at hdet
  have hlin_sum : 2 * L4 / (3 * (n : ℝ)) + 2 * (2 * L4 / (3 * (n : ℝ))) = 2 * L4 / (n : ℝ) := by
    ring
  linarith

/-- High-probability $(1 - \delta)$ form of the sharpened unconditional rational Bernstein
concentration bound for single-bucket unnormalized squared quantile calibration error
($0 < \delta \le 4$, $q \in [0, 1]$). -/
theorem quantile_error_add_chernoff_tight {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {B : Set 𝒳} (hB : MeasurableSet B) {f : 𝒳 → ℝ} (hf : Measurable f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 4) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |𝒮.real (B ×ˢ (Set.univ : Set ℝ)) *
            (q - (𝒮[|B ×ˢ (Set.univ : Set ℝ)]).real {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2 -
          (empiricalScoreMeasure S).real (B ×ˢ (Set.univ : Set ℝ)) *
            (q - ((empiricalScoreMeasure S)[|B ×ˢ (Set.univ : Set ℝ)]).real
              {p : 𝒳 × ℝ | p.2 ≤ f p.1}) ^ 2| ≤
        3 * √(2 * Real.log (4 / δ) * 𝒮.real (B ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
          2 * Real.log (4 / δ) / (n : ℝ)} :=
  probReal_const_sub_le_of_compl_le (measurable_emp_bucket_error hB hf q)
    (quantile_error_add_chernoff_tight_compl_le 𝒮 hB hf hq0 hq1 hδ0 hδ4)

/-- Failure-probability specialization of `quantile_error_add_chernoff_compl_le` to
`bucketQuantileError` on a level-group bucket `levelGroupSet f v G`. -/
theorem bucketQuantileError_add_chernoff_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {f : 𝒳 → ℝ} (hf : Measurable f) (v : ℝ) {G : Set 𝒳} (hG : MeasurableSet G)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |bucketQuantileError 𝒮 q f v G -
          bucketQuantileError (empiricalScoreMeasure S) q f v G| ≤
        21 * √(3 * Real.log (8 / δ) *
          𝒮.real (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
          12 * Real.log (8 / δ) / (n : ℝ)}ᶜ ≤ δ := by
  simp_rw [bucketQuantileError_def]
  exact quantile_error_add_chernoff_compl_le 𝒮 (measurableSet_levelGroupSet hf v hG) hf
    hq0 hq1 hδ0 hδ1

/-- High-probability $(1 - \delta)$ specialization of `quantile_error_add_chernoff` to
`bucketQuantileError` on a level-group bucket `levelGroupSet f v G`. -/
theorem bucketQuantileError_add_chernoff {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {f : 𝒳 → ℝ} (hf : Measurable f) (v : ℝ) {G : Set 𝒳} (hG : MeasurableSet G)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |bucketQuantileError 𝒮 q f v G -
          bucketQuantileError (empiricalScoreMeasure S) q f v G| ≤
        21 * √(3 * Real.log (8 / δ) *
          𝒮.real (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
          12 * Real.log (8 / δ) / (n : ℝ)} := by
  simp_rw [bucketQuantileError_def]
  exact quantile_error_add_chernoff 𝒮 (measurableSet_levelGroupSet hf v hG) hf
    hq0 hq1 hδ0 hδ1

/-- Failure-probability specialization of `quantile_error_add_chernoff_tight_compl_le` to
`bucketQuantileError` on `levelGroupSet f v G` ($0 < \delta \le 4$). -/
theorem bucketQuantileError_bernstein_compl_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {f : 𝒳 → ℝ} (hf : Measurable f) (v : ℝ) {G : Set 𝒳} (hG : MeasurableSet G)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 4) :
    (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |bucketQuantileError 𝒮 q f v G -
          bucketQuantileError (empiricalScoreMeasure S) q f v G| ≤
        3 * √(2 * Real.log (4 / δ) *
          𝒮.real (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
          2 * Real.log (4 / δ) / (n : ℝ)}ᶜ ≤ δ := by
  simp_rw [bucketQuantileError_def]
  exact quantile_error_add_chernoff_tight_compl_le 𝒮 (measurableSet_levelGroupSet hf v hG) hf
    hq0 hq1 hδ0 hδ4

/-- High-probability $(1 - \delta)$ specialization of `quantile_error_add_chernoff_tight` to
`bucketQuantileError` on `levelGroupSet f v G` ($0 < \delta \le 4$). -/
theorem bucketQuantileError_bernstein_bound {𝒳 : Type*} [MeasurableSpace 𝒳]
    (𝒮 : Measure (𝒳 × ℝ)) [IsProbabilityMeasure 𝒮] {n : ℕ} [NeZero n]
    {f : 𝒳 → ℝ} (hf : Measurable f) (v : ℝ) {G : Set 𝒳} (hG : MeasurableSet G)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 4) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ 𝒮).real
      {S | |bucketQuantileError 𝒮 q f v G -
          bucketQuantileError (empiricalScoreMeasure S) q f v G| ≤
        3 * √(2 * Real.log (4 / δ) *
          𝒮.real (levelGroupSet f v G ×ˢ (Set.univ : Set ℝ)) / (n : ℝ)) +
          2 * Real.log (4 / δ) / (n : ℝ)} := by
  simp_rw [bucketQuantileError_def]
  exact quantile_error_add_chernoff_tight 𝒮 (measurableSet_levelGroupSet hf v hG) hf
    hq0 hq1 hδ0 hδ4

end EmpiricalCDFConcentration

end Papers.arxiv_2209_15145
