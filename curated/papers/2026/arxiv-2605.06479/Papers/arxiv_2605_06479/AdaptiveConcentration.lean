module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2605_06479.RankDefs
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Process.EmpiricalMeasure
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adaptive Concentration for Exact-Safe Post-Processing

This module proves the adaptive uniform concentration bound (`cor:step1-eps1`) for the empirical
risk $\hat{R}_n(\tau)$ around the population risk $R(\tau)$ in the exact-safe fallback setting.

## Axiom disclosure

The main theorem `Papers.«arxiv-2605.06479».adaptive_concentration_exactSafe` (and its sequence
specialization `Papers.«arxiv-2605.06479».adaptive_concentration_exactSafe_nat`) uses
`ProbabilityTheory.measureReal_kolmogorovSmirnovDist_le_ge` (derived from Massart's tight
Birnbaum–Tingey pillar `ProbabilityTheory.massart_birnbaumTingeyExact_le_exp` in
`PaperLib.Probability.Concentration.DvoretzkyKieferWolfowitz`), via
`Papers.«arxiv-2605.06479».measureReal_forall_empIio_sub_le`. All other declarations depend only
on standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.06479».empBaseRate`: empirical baseline violation rate $\hat{p}$.
- `Papers.«arxiv-2605.06479».abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist`: strict left
  half-line bound $|\mu((-\infty, t)) - \nu((-\infty, t))| \le D_{\mathrm{KS}}(\mu, \nu)$.
- `Papers.«arxiv-2605.06479».measureReal_forall_empIio_sub_le`: uniform DKW bound over strict
  left half-lines $(-\infty, t)$.
- `Papers.«arxiv-2605.06479».integral_violationLoss_ofReal_eq_measureReal`: exact-safe population
  risk identity $R(\tau) = \mathbb{P}(\ell(\pi_0(X), Y) \ge c,\, \hat{\Delta}(X) < \tau)$.
- `Papers.«arxiv-2605.06479».measurableSet_adaptiveConcentration_event`: measurability of the
  uniform concentration event over $\tau \in [0, 1]$.
- `Papers.«arxiv-2605.06479».adaptive_concentration_exactSafe`: adaptive concentration
  corollary (`cor:step1-eps1`), together with `adaptive_concentration_exactSafe_nat`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06479v1`):

- Appendix C.4 (`\ref{cor:step1-eps1}`) and Appendix D.10 (`\ref{sec:proof-cor-step1-eps1}`):
  `empBaseRate`, `adaptive_concentration_exactSafe`, `adaptive_concentration_exactSafe_nat`.
-/

public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped ENNReal NNReal Topology ProbabilityTheory

section EmpiricalBaseRate

private theorem measurable_baselineEval {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a))
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y) :
    Measurable (fun ω ↦ ℓ (π₀ (X ω)) (Y ω)) := by
  classical
  have : Fintype 𝒜 := Fintype.ofFinite 𝒜
  have heq : (fun ω ↦ ℓ (π₀ (X ω)) (Y ω)) =
      fun ω ↦ ∑ a : 𝒜, if π₀ (X ω) = a then ℓ a (Y ω) else 0 := by
    ext ω
    simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    Measurable.ite ((hπ₀.comp hX) (measurableSet_singleton a))
      ((hℓ a).comp hY) measurable_const

private theorem measurable_baselineViolInd_apply {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒴} (hY : Measurable Y) :
    Measurable (fun ω ↦ baselineViolInd π₀ ℓ c (X ω) (Y ω)) := by
  have heq : (fun ω ↦ baselineViolInd π₀ ℓ c (X ω) (Y ω)) =
      fun ω ↦ if c ≤ ℓ (π₀ (X ω)) (Y ω) then 1 else 0 := by
    ext ω
    exact baselineViolInd_def π₀ ℓ c (X ω) (Y ω)
  rw [heq]
  exact Measurable.ite
    (measurableSet_le measurable_const (measurable_baselineEval hπ₀ hℓ hX hY))
    measurable_const measurable_const

/-- Empirical baseline violation rate
$\hat{p} := \frac{1}{n}\sum_{i=1}^n \mathbf{1}\{\ell(\pi_0(X_i), Y_i) \ge c\}$. -/
@[expose] def empBaseRate {𝒳 𝒴 𝒜 : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) : ℝ :=
  (∑ i : Fin n, baselineViolInd π₀ ℓ c (X i) (Y i)) / (n : ℝ)

theorem empBaseRate_def {𝒳 𝒴 𝒜 : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) :
    empBaseRate π₀ ℓ c X Y =
      (∑ i : Fin n, baselineViolInd π₀ ℓ c (X i) (Y i)) / (n : ℝ) :=
  rfl

private theorem baselineViolInd_nonneg {𝒳 𝒴 𝒜 : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    (x : 𝒳) (y : 𝒴) : 0 ≤ baselineViolInd π₀ ℓ c x y := by
  rw [baselineViolInd_def]
  split_ifs <;> norm_num

private theorem baselineViolInd_le_one {𝒳 𝒴 𝒜 : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ)
    (x : 𝒳) (y : 𝒴) : baselineViolInd π₀ ℓ c x y ≤ 1 := by
  rw [baselineViolInd_def]
  split_ifs <;> norm_num

@[simp]
theorem empBaseRate_nonneg {𝒳 𝒴 𝒜 : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) :
    0 ≤ empBaseRate π₀ ℓ c X Y := by
  rw [empBaseRate_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ baselineViolInd_nonneg π₀ ℓ c (X i) (Y i))
    (Nat.cast_nonneg n)

@[simp]
theorem empBaseRate_le_one {𝒳 𝒴 𝒜 : Type*} (π₀ : 𝒳 → 𝒜) (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) {n : ℕ}
    (X : Fin n → 𝒳) (Y : Fin n → 𝒴) :
    empBaseRate π₀ ℓ c X Y ≤ 1 := by
  rw [empBaseRate_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hn)]
    calc
      ∑ i : Fin n, baselineViolInd π₀ ℓ c (X i) (Y i)
          ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ baselineViolInd_le_one π₀ ℓ c (X i) (Y i)
      _ = (n : ℝ) := by simp

theorem measurable_empBaseRate {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ) {n : ℕ}
    {X : Fin n → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    {Y : Fin n → Ω → 𝒴} (hY : ∀ i, Measurable (Y i)) :
    Measurable (fun ω ↦ empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)) := by
  have heq : (fun ω ↦ empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)) =
      fun ω ↦ (∑ i : Fin n, baselineViolInd π₀ ℓ c (X i ω) (Y i ω)) / (n : ℝ) := by
    ext ω
    exact empBaseRate_def π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)
  rw [heq]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_baselineViolInd_apply hπ₀ hℓ c (hX i) (hY i)).div_const (n : ℝ)

end EmpiricalBaseRate

section StrictLeftKS

private theorem iUnion_Iic_sub_one_div_eq_Iio (t : ℝ) :
    ⋃ k : ℕ, Set.Iic (t - 1 / ((k : ℝ) + 1)) = Set.Iio t := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
  constructor
  · rintro ⟨k, hk⟩
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  · intro hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    refine ⟨k, ?_⟩
    linarith

private theorem monotone_Iic_sub_one_div (t : ℝ) :
    Monotone (fun k : ℕ ↦ Set.Iic (t - 1 / ((k : ℝ) + 1))) := by
  intro a b hab
  apply Set.Iic_subset_Iic.mpr
  have hle : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by
    gcongr
  linarith

private theorem tendsto_measureReal_Iio_approx (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Tendsto (fun k : ℕ ↦ μ.real (Set.Iic (t - 1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (μ.real (Set.Iio t))) := by
  have ht : Tendsto (fun k : ℕ ↦ μ (Set.Iic (t - 1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (μ (Set.Iio t))) := by
    rw [← iUnion_Iic_sub_one_div_eq_Iio t]
    exact tendsto_measure_iUnion_atTop (monotone_Iic_sub_one_div t)
  exact (ENNReal.tendsto_toReal (measure_ne_top μ (Set.Iio t))).comp ht

/-- Strict left half-line Kolmogorov–Smirnov bound:
$|\mu((-\infty, t)) - \nu((-\infty, t))| \le D_{\mathrm{KS}}(\mu, \nu)$. -/
theorem abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t : ℝ) :
    |μ.real (Set.Iio t) - ν.real (Set.Iio t)| ≤ ProbabilityTheory.kolmogorovSmirnovDist μ ν := by
  have hlim : Tendsto
      (fun k : ℕ ↦
        |μ.real (Set.Iic (t - 1 / ((k : ℝ) + 1))) - ν.real (Set.Iic (t - 1 / ((k : ℝ) + 1)))|)
      atTop (𝓝 |μ.real (Set.Iio t) - ν.real (Set.Iio t)|) :=
    ((tendsto_measureReal_Iio_approx μ t).sub (tendsto_measureReal_Iio_approx ν t)).abs
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [← cdf_eq_real μ, ← cdf_eq_real ν]
  exact ProbabilityTheory.abs_cdf_sub_le_kolmogorovSmirnovDist μ ν _

/-- Real measure of a strict left half-line under the empirical probability measure of a finite
sample. -/
theorem empiricalMeasureOfFintype_real_Iio {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (t : ℝ) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ).real (Set.Iio t) =
      (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, if x i < t then (1 : ℝ) else 0 := by
  rw [Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iio,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i < t <;> simp [hi]
  · intro i _
    by_cases hi : x i < t <;> simp [hi]

private theorem forall_Iio_sub_le_iff_rat {κ : Type*} [Fintype κ]
    (Q : Measure ℝ) [IsFiniteMeasure Q] (z : κ → ℝ) (η : ℝ) :
    (∀ t : ℝ, |((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, if z i < t then (1 : ℝ) else 0) -
        Q.real (Set.Iio t)| ≤ η) ↔
      (∀ q : ℚ, |((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, if z i < (q : ℝ) then (1 : ℝ) else 0) -
        Q.real (Set.Iio (q : ℝ))| ≤ η) := by
  refine ⟨fun h q ↦ h q, fun hq t ↦ ?_⟩
  let u : ℕ → ℝ := fun k ↦ t - 1 / ((k : ℝ) + 1)
  have hu_lt : ∀ k : ℕ, u k < t := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    dsimp only [u]
    linarith
  choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_lt k)
  have hu_lim : Tendsto u atTop (𝓝 t) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [u] using tendsto_const_nhds.sub hinv
  have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hu_lim tendsto_const_nhds
      (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le)
  have hemp_lim : Tendsto
      (fun k ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, if z i < (q k : ℝ) then (1 : ℝ) else 0)
      atTop (𝓝 ((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, if z i < t then (1 : ℝ) else 0)) := by
    have hterm : ∀ i : κ,
        ∀ᶠ k in atTop, (if z i < (q k : ℝ) then (1 : ℝ) else 0) =
          (if z i < t then (1 : ℝ) else 0) := by
      intro i
      by_cases hi : z i < t
      · filter_upwards [hq_lim.eventually (eventually_gt_nhds hi)] with k hk
        simp [hi, hk]
      · refine Filter.Eventually.of_forall fun k ↦ ?_
        have hnot : ¬ z i < (q k : ℝ) := not_lt.mpr ((hq2 k).le.trans (not_lt.mp hi))
        simp [hi, hnot]
    have hall : ∀ᶠ k in atTop,
        (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, (if z i < (q k : ℝ) then (1 : ℝ) else 0) =
          (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, (if z i < t then (1 : ℝ) else 0) := by
      filter_upwards [eventually_all.mpr hterm] with k hk
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ hk i
    exact tendsto_const_nhds.congr' (hall.mono fun _ h ↦ h.symm)
  have hQ_lim : Tendsto (fun k ↦ Q.real (Set.Iio (q k : ℝ))) atTop (𝓝 (Q.real (Set.Iio t))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_measureReal_Iio_approx Q t)
      tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
    · exact measureReal_mono (Set.Iic_subset_Iio.mpr (hq1 k))
    · exact measureReal_mono (Set.Iio_subset_Iio (hq2 k).le)
  exact le_of_tendsto (hemp_lim.sub hQ_lim).abs (Filter.Eventually.of_forall fun k ↦ hq (q k))

private theorem measurableSet_forall_empIio_sub_le {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] (Q : Measure ℝ) [IsFiniteMeasure Q] {Z : κ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (η : ℝ) :
    MeasurableSet {ω | ∀ t : ℝ,
      |((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, if Z i ω < t then (1 : ℝ) else 0) -
        Q.real (Set.Iio t)| ≤ η} := by
  have heq : {ω | ∀ t : ℝ,
      |((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, if Z i ω < t then (1 : ℝ) else 0) -
        Q.real (Set.Iio t)| ≤ η} =
      ⋂ q : ℚ, {ω | |((Fintype.card κ : ℝ)⁻¹ *
        ∑ i : κ, if Z i ω < (q : ℝ) then (1 : ℝ) else 0) - Q.real (Set.Iio (q : ℝ))| ≤ η} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact forall_Iio_sub_le_iff_rat Q (fun i ↦ Z i ω) η
  rw [heq]
  refine MeasurableSet.iInter fun q ↦ ?_
  have hm : Measurable (fun ω ↦
      |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, (if Z i ω < (q : ℝ) then (1 : ℝ) else 0) -
        Q.real (Set.Iio (q : ℝ))|) := by
    refine continuous_abs.measurable.comp
      ((Measurable.mul measurable_const ?_).sub measurable_const)
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (hZ i measurableSet_Iio) measurable_const measurable_const
  exact hm measurableSet_Iic

/-- Uniform Dvoretzky–Kiefer–Wolfowitz–Massart concentration bound over strict left half-lines
$(-\infty, t)$. -/
theorem measureReal_forall_empIio_sub_le {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [Nonempty κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {Z : κ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hmap : ∀ i, μ.map (Z i) = Q)
    (hindep : iIndepFun Z μ) {η : ℝ} (hη : 0 ≤ η) :
    1 - 2 * Real.exp (-2 * (Fintype.card κ : ℝ) * η ^ 2) ≤
      μ.real {ω | ∀ t : ℝ,
        |((Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, if Z i ω < t then (1 : ℝ) else 0) -
          Q.real (Set.Iio t)| ≤ η} := by
  refine (ProbabilityTheory.measureReal_kolmogorovSmirnovDist_le_ge hZ hmap hindep hη).trans ?_
  refine measureReal_mono fun ω hω t ↦ ?_
  rw [← empiricalMeasureOfFintype_real_Iio (fun i ↦ Z i ω) t]
  exact (abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Z i ω) : Measure ℝ) Q t).trans hω

end StrictLeftKS

section AdaptiveConcentration

/-- Exact-safe population risk identity: for $\tau \in [0, 1]$,
$R(\tau) = \mathbb{P}(\ell(\pi_0(X_0), Y_0) \ge c,\, \hat{\Delta}(X_0) < \tau)$. -/
theorem integral_violationLoss_ofReal_eq_measureReal {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω)
    {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀) {Y₀ : Ω → 𝒴} (hY₀ : Measurable Y₀)
    {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (πSafe : 𝒳 → 𝒜)
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat) (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ) (X₀ ω') (Y₀ ω') ∂P =
      P.real {ω' | c ≤ ℓ (π₀ (X₀ ω')) (Y₀ ω') ∧ ΔHat (X₀ ω') < τ} := by
  let S : Set Ω := {ω' | c ≤ ℓ (π₀ (X₀ ω')) (Y₀ ω') ∧ ΔHat (X₀ ω') < τ}
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const (measurable_baselineEval hπ₀ hℓ hX₀ hY₀)).inter
      ((hΔ.comp hX₀) measurableSet_Iio)
  have hind : (fun ω' ↦ violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ) (X₀ ω') (Y₀ ω')) =
      S.indicator (1 : Ω → ℝ) := by
    ext ω'
    rw [violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe (ExtThreshold.ofReal τ)]
    have hiff : ExtThreshold.ofReal (ΔHat (X₀ ω')) < ExtThreshold.ofReal τ ↔ ΔHat (X₀ ω') < τ :=
      ExtThreshold.ofReal_lt_ofReal_iff (hΔ01 (X₀ ω')).1 (hΔ01 (X₀ ω')).2 hτ.1 hτ.2
    by_cases hω' : c ≤ ℓ (π₀ (X₀ ω')) (Y₀ ω') ∧ ΔHat (X₀ ω') < τ
    · have h1 : c ≤ ℓ (π₀ (X₀ ω')) (Y₀ ω') ∧
          ExtThreshold.ofReal (ΔHat (X₀ ω')) < ExtThreshold.ofReal τ := ⟨hω'.1, hiff.mpr hω'.2⟩
      simp [S, hω', h1]
    · have h1 : ¬ (c ≤ ℓ (π₀ (X₀ ω')) (Y₀ ω') ∧
          ExtThreshold.ofReal (ΔHat (X₀ ω')) < ExtThreshold.ofReal τ) :=
        fun h ↦ hω' ⟨h.1, hiff.mp h.2⟩
      simp [S, hω', h1]
  rw [hind, integral_indicator_one hSm]

private theorem ofReal_proj_lt_ofReal_iff {r τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ExtThreshold.ofReal r < ExtThreshold.ofReal τ ↔
      (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ) < τ := by
  have hmem : (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    (Set.projIcc (0 : ℝ) 1 zero_le_one r).2
  rw [← ExtThreshold.ofReal_lt_ofReal_iff hmem.1 hmem.2 hτ.1 hτ.2]
  simp only [ExtThreshold.ofReal_def, Set.coe_projIcc]
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (max 0 (min 1 r)) =
      Set.projIcc (0 : ℝ) 1 zero_le_one r := by
    ext
    simp only [Set.coe_projIcc]
    have h0 : 0 ≤ max (0 : ℝ) (min 1 r) := le_max_left 0 _
    have h1 : max (0 : ℝ) (min 1 r) ≤ 1 := max_le zero_le_one (min_le_left 1 r)
    rw [min_eq_right h1, max_eq_right h0]
  rw [hproj]

private theorem measurable_violationLoss_exactSafe {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (πSafe : 𝒳 → 𝒜)
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat) {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c) (τ : ExtThreshold)
    {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀) {Y₀ : Ω → 𝒴} (hY₀ : Measurable Y₀) :
    Measurable (fun ω ↦ violationLoss π₀ πSafe ΔHat ℓ c τ (X₀ ω) (Y₀ ω)) := by
  have heq : (fun ω ↦ violationLoss π₀ πSafe ΔHat ℓ c τ (X₀ ω) (Y₀ ω)) =
      fun ω ↦ if c ≤ ℓ (π₀ (X₀ ω)) (Y₀ ω) ∧ ExtThreshold.ofReal (ΔHat (X₀ ω)) < τ then
        (1 : ℝ) else 0 := by
    ext ω
    exact violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe τ (X₀ ω) (Y₀ ω)
  rw [heq]
  have h1 : MeasurableSet {ω | c ≤ ℓ (π₀ (X₀ ω)) (Y₀ ω)} :=
    measurableSet_le measurable_const (measurable_baselineEval hπ₀ hℓ hX₀ hY₀)
  have h2 : MeasurableSet {ω | ExtThreshold.ofReal (ΔHat (X₀ ω)) < τ} :=
    (ExtThreshold.measurable_ofReal.comp (hΔ.comp hX₀)) measurableSet_Iio
  exact Measurable.ite (h1.inter h2) measurable_const measurable_const

private theorem adaptive_event_iff_rat {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsFiniteMeasure P] {n : ℕ}
    (X : Fin n → Ω → 𝒳) (Y : Fin n → Ω → 𝒴)
    (X₀ : Ω → 𝒳) (hX₀ : Measurable X₀) (Y₀ : Ω → 𝒴) (hY₀ : Measurable Y₀)
    (π₀ : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (πSafe : 𝒳 → 𝒜)
    (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    (δ : ℝ) (ω : Ω) :
    (∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) (ExtThreshold.ofReal τ) -
        ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ) (X₀ ω') (Y₀ ω') ∂P| ≤
        adaptiveConcBound n (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)) δ) ↔
      (∀ q : ℚ, (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 →
        |empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)
            (ExtThreshold.ofReal (q : ℝ)) -
          ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal (q : ℝ))
            (X₀ ω') (Y₀ ω') ∂P| ≤
          adaptiveConcBound n (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)) δ) := by
  refine ⟨fun h q hq ↦ h q hq, fun hq τ hτ ↦ ?_⟩
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · simpa using hq 0 (by simp)
  · let u : ℕ → ℝ := fun k ↦ max (τ / 2) (τ - 1 / ((k : ℝ) + 1))
    have hu_lt : ∀ k : ℕ, u k < τ := fun k ↦ by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact max_lt (by linarith) (by linarith)
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_lt k)
    have hq_mem : ∀ k : ℕ, (q k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨le_trans (by linarith) (le_trans (le_max_left _ _) (hq1 k).le),
       (hq2 k).le.trans hτ.2⟩
    have hu_lim : Tendsto u atTop (𝓝 τ) := by
      have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsub : Tendsto (fun k : ℕ ↦ τ - 1 / ((k : ℝ) + 1)) atTop (𝓝 τ) := by
        simpa using tendsto_const_nhds.sub hinv
      simpa [u, max_eq_right (by linarith : τ / 2 ≤ τ)] using
        (tendsto_const_nhds (x := τ / 2)).max hsub
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝 τ) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hu_lim tendsto_const_nhds
        (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le)
    have hloss_lim : ∀ (x : 𝒳) (y : 𝒴),
        Tendsto (fun k : ℕ ↦
          violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal (q k : ℝ)) x y)
          atTop (𝓝 (violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ) x y)) := by
      intro x y
      let d : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one (ΔHat x) : ℝ)
      have hev : ∀ᶠ k in atTop,
          violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal (q k : ℝ)) x y =
            violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ) x y := by
        by_cases hd : d < τ
        · filter_upwards [hq_lim.eventually (eventually_gt_nhds hd)] with k hk
          rw [violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe,
            violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe]
          have h1 : ExtThreshold.ofReal (ΔHat x) < ExtThreshold.ofReal (q k : ℝ) ↔
              d < (q k : ℝ) := ofReal_proj_lt_ofReal_iff (hq_mem k)
          have h2 : ExtThreshold.ofReal (ΔHat x) < ExtThreshold.ofReal τ ↔ d < τ :=
            ofReal_proj_lt_ofReal_iff hτ
          by_cases hc : c ≤ ℓ (π₀ x) y
          · simp [hc, h1.mpr hk, h2.mpr hd]
          · simp [hc]
        · refine Filter.Eventually.of_forall fun k ↦ ?_
          have hnot : ¬ d < (q k : ℝ) := not_lt.mpr ((hq2 k).le.trans (not_lt.mp hd))
          rw [violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe,
            violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe]
          have h1 : ExtThreshold.ofReal (ΔHat x) < ExtThreshold.ofReal (q k : ℝ) ↔
              d < (q k : ℝ) := ofReal_proj_lt_ofReal_iff (hq_mem k)
          have h2 : ExtThreshold.ofReal (ΔHat x) < ExtThreshold.ofReal τ ↔ d < τ :=
            ofReal_proj_lt_ofReal_iff hτ
          have h1n : ¬ ExtThreshold.ofReal (ΔHat x) < ExtThreshold.ofReal (q k : ℝ) :=
            fun h ↦ hnot (h1.mp h)
          have h2n : ¬ ExtThreshold.ofReal (ΔHat x) < ExtThreshold.ofReal τ :=
            fun h ↦ hd (h2.mp h)
          by_cases hc : c ≤ ℓ (π₀ x) y
          · simp [hc, h1n, h2n]
          · simp [hc]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hemp_lim : Tendsto (fun k : ℕ ↦
        empRisk π₀ πSafe ΔHat ℓ c (fun j ↦ X j ω) (fun j ↦ Y j ω)
          (ExtThreshold.ofReal (q k : ℝ)))
        atTop (𝓝 (empRisk π₀ πSafe ΔHat ℓ c (fun j ↦ X j ω) (fun j ↦ Y j ω)
          (ExtThreshold.ofReal τ))) := by
      simp_rw [empRisk_def]
      exact (tendsto_finsetSum Finset.univ fun j _ ↦ hloss_lim (X j ω) (Y j ω)).div_const _
    have hint_lim : Tendsto (fun k : ℕ ↦
        ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal (q k : ℝ))
          (X₀ ω') (Y₀ ω') ∂P)
        atTop (𝓝 (∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ)
          (X₀ ω') (Y₀ ω') ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (measurable_violationLoss_exactSafe hπ₀ πSafe hΔ hℓ c hsafe
          (ExtThreshold.ofReal (q k : ℝ)) hX₀ hY₀).aestronglyMeasurable)
        (integrable_const (1 : ℝ))
        (fun k ↦ Filter.Eventually.of_forall fun ω' ↦ ?_)
        (Filter.Eventually.of_forall fun ω' ↦ hloss_lim (X₀ ω') (Y₀ ω'))
      rw [Real.norm_of_nonneg (violationLoss_nonneg _ _ _ _ _ _ _ _)]
      exact violationLoss_le_one _ _ _ _ _ _ _ _
    exact le_of_tendsto (hemp_lim.sub hint_lim).abs
      (Filter.Eventually.of_forall fun k ↦ hq (q k) (hq_mem k))

/-- Measurability of the uniform exact-safe concentration event over $\tau \in [0, 1]$. -/
theorem measurableSet_adaptiveConcentration_event {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsFiniteMeasure P] {n : ℕ}
    {X : Fin n → Ω → 𝒳} (hX : ∀ i, Measurable (X i))
    {Y : Fin n → Ω → 𝒴} (hY : ∀ i, Measurable (Y i))
    {X₀ : Ω → 𝒳} (hX₀ : Measurable X₀) {Y₀ : Ω → 𝒴} (hY₀ : Measurable Y₀)
    {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (πSafe : 𝒳 → 𝒜)
    {ΔHat : 𝒳 → ℝ} (hΔ : Measurable ΔHat)
    {ℓ : 𝒜 → 𝒴 → ℝ} (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    (δ : ℝ) :
    MeasurableSet {ω | ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) (ExtThreshold.ofReal τ) -
        ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ) (X₀ ω') (Y₀ ω') ∂P| ≤
        adaptiveConcBound n (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)) δ} := by
  have heq : {ω | ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) (ExtThreshold.ofReal τ) -
        ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ) (X₀ ω') (Y₀ ω') ∂P| ≤
        adaptiveConcBound n (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)) δ} =
      ⋂ q : {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) 1},
        {ω | |empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)
            (ExtThreshold.ofReal (q.1 : ℝ)) -
          ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal (q.1 : ℝ))
            (X₀ ω') (Y₀ ω') ∂P| ≤
          adaptiveConcBound n (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)) δ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, Set.mem_Icc]
    exact adaptive_event_iff_rat P X Y X₀ hX₀ Y₀ hY₀ π₀ hπ₀ πSafe ΔHat hΔ ℓ hℓ c hsafe δ ω
  rw [heq]
  refine MeasurableSet.iInter fun q ↦ ?_
  have hemp : Measurable (fun ω ↦
      empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)
        (ExtThreshold.ofReal (q.1 : ℝ))) := by
    have hrew : (fun ω ↦
        empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)
          (ExtThreshold.ofReal (q.1 : ℝ))) =
        fun ω ↦ (∑ i : Fin n,
          violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal (q.1 : ℝ))
            (X i ω) (Y i ω)) / (n : ℝ) := by
      ext ω
      exact empRisk_def _ _ _ _ _ _ _ _
    rw [hrew]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_violationLoss_exactSafe hπ₀ πSafe hΔ hℓ c hsafe
        (ExtThreshold.ofReal (q.1 : ℝ)) (hX i) (hY i)).div_const (n : ℝ)
  have hlhs : Measurable (fun ω ↦
      |empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)
          (ExtThreshold.ofReal (q.1 : ℝ)) -
        ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal (q.1 : ℝ))
          (X₀ ω') (Y₀ ω') ∂P|) :=
    continuous_abs.measurable.comp (hemp.sub measurable_const)
  have hrhs : Measurable (fun ω ↦
      adaptiveConcBound n (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)) δ) := by
    have hrew : (fun ω ↦
        adaptiveConcBound n (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)) δ) =
        fun ω ↦ Real.sqrt (Real.log (4 / δ) / (2 * n)) +
          Real.sqrt (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) *
            Real.log (4 / δ) / (2 * n)) := by
      ext ω
      exact adaptiveConcBound_def n _ δ
    rw [hrew]
    exact measurable_const.add (Real.continuous_sqrt.measurable.comp
      (((measurable_empBaseRate hπ₀ hℓ c hX hY).mul measurable_const).div_const _))
  exact measurableSet_le hlhs hrhs

private theorem hoeffding_empBaseRate_tail {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : Fin n → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) =
      P.map (fun ω ↦ (X ⟨0, hn⟩ ω, Y ⟨0, hn⟩ ω)))
    (π₀ : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | Real.sqrt (Real.log (4 / δ) / (2 * (n : ℝ))) <
      |empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) -
        P.real {ω' | c ≤ ℓ (π₀ (X ⟨0, hn⟩ ω')) (Y ⟨0, hn⟩ ω')}|} ≤ δ / 2 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let p : ℝ := P.real {ω' | c ≤ ℓ (π₀ (X i₀ ω')) (Y i₀ ω')}
  let L : ℝ := Real.sqrt (Real.log (4 / δ) / (2 * (n : ℝ)))
  let W : Fin n → Ω → ℝ := fun i ω ↦ baselineViolInd π₀ ℓ c (X i ω) (Y i ω)
  let g : 𝒳 × 𝒴 → ℝ := fun q ↦ if c ≤ ℓ (π₀ q.1) q.2 then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le measurable_const
      (measurable_baselineEval hπ₀ hℓ measurable_fst measurable_snd))
      measurable_const measurable_const
  have hW_comp : ∀ i, W i = g ∘ (fun ω ↦ (X i ω, Y i ω)) := fun i ↦ by
    ext ω
    exact baselineViolInd_def π₀ ℓ c (X i ω) (Y i ω)
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦ by
    rw [hW_comp i]
    exact hg_meas.comp ((hX i).prodMk (hY i))
  have hW_int : ∀ i, ∫ ω, W i ω ∂P = p := fun i ↦ by
    let E : Set (𝒳 × 𝒴) := {q | c ≤ ℓ (π₀ q.1) q.2}
    have hEm : MeasurableSet E :=
      measurableSet_le measurable_const
        (measurable_baselineEval hπ₀ hℓ measurable_fst measurable_snd)
    have hpre : W i = ((fun ω ↦ (X i ω, Y i ω)) ⁻¹' E).indicator (1 : Ω → ℝ) := by
      ext ω
      dsimp only [W]
      rw [baselineViolInd_def]
      by_cases hω : c ≤ ℓ (π₀ (X i ω)) (Y i ω) <;> simp [E, hω]
    rw [hpre, integral_indicator_one (((hX i).prodMk (hY i)) hEm),
      ← map_measureReal_apply ((hX i).prodMk (hY i)) hEm, hident i,
      map_measureReal_apply ((hX i₀).prodMk (hY i₀)) hEm]
    rfl
  have hsubG : ∀ i : Fin n, HasSubgaussianMGF (fun ω ↦ W i ω - p) (4⁻¹ : ℝ≥0) P := fun i ↦ by
    have hpar : (‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0) ^ 2 = (4⁻¹ : ℝ≥0) := by
      ext
      norm_num
    rw [← hpar, ← hW_int i]
    exact hasSubgaussianMGF_of_mem_Icc (hW_meas i).aemeasurable
      (Filter.Eventually.of_forall fun ω ↦
        ⟨baselineViolInd_nonneg π₀ ℓ c (X i ω) (Y i ω),
         baselineViolInd_le_one π₀ ℓ c (X i ω) (Y i ω)⟩)
  have hsubG_neg : ∀ i : Fin n, HasSubgaussianMGF (fun ω ↦ -(W i ω - p)) (4⁻¹ : ℝ≥0) P :=
    fun i ↦ (hsubG i).neg
  have hind_pos : iIndepFun (fun i ω ↦ W i ω - p) P := by
    have hrew : (fun i ω ↦ W i ω - p) = fun i ↦ (fun q ↦ g q - p) ∘ (fun ω ↦ (X i ω, Y i ω)) := by
      ext i ω
      simp [hW_comp i]
    rw [hrew]
    exact hindep.comp (fun _ ↦ fun q ↦ g q - p) fun _ ↦ hg_meas.sub measurable_const
  have hind_neg : iIndepFun (fun i ω ↦ -(W i ω - p)) P := by
    have hrew : (fun i ω ↦ -(W i ω - p)) =
        fun i ↦ (fun x ↦ -x) ∘ (fun ω ↦ W i ω - p) := rfl
    rw [hrew]
    exact hind_pos.comp (fun _ ↦ fun x ↦ -x) fun _ ↦ measurable_neg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (4 / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hL_nonneg : 0 ≤ (n : ℝ) * L := mul_nonneg hn_pos.le (Real.sqrt_nonneg _)
  have hexp_eq : -((n : ℝ) * L) ^ 2 / (2 * ∑ _i : Fin n, (4 : ℝ)⁻¹) = -Real.log (4 / δ) := by
    have hsq : L ^ 2 = Real.log (4 / δ) / (2 * (n : ℝ)) :=
      Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))
    have hsum : ∑ _i : Fin n, (4 : ℝ)⁻¹ = (n : ℝ) / 4 := by
      simp [div_eq_mul_inv]
    rw [hsum, mul_pow, hsq]
    field_simp
    ring
  have hupper : P.real {ω | (n : ℝ) * L ≤ ∑ i ∈ Finset.univ, (W i ω - p)} ≤ δ / 4 := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_pos
      (c := fun _ ↦ (4⁻¹ : ℝ≥0)) (s := Finset.univ) (fun i _ ↦ hsubG i) hL_nonneg
    simp only [NNReal.coe_sum, NNReal.coe_inv, NNReal.coe_ofNat] at h
    rw [hexp_eq, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div] at h
    exact h
  have hlower : P.real {ω | (n : ℝ) * L ≤ ∑ i ∈ Finset.univ, (-(W i ω - p))} ≤ δ / 4 := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_neg
      (c := fun _ ↦ (4⁻¹ : ℝ≥0)) (s := Finset.univ) (fun i _ ↦ hsubG_neg i) hL_nonneg
    simp only [NNReal.coe_sum, NNReal.coe_inv, NNReal.coe_ofNat] at h
    rw [hexp_eq, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div] at h
    exact h
  have hsub : {ω | L < |empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) - p|} ⊆
      {ω | (n : ℝ) * L ≤ ∑ i ∈ Finset.univ, (W i ω - p)} ∪
        {ω | (n : ℝ) * L ≤ ∑ i ∈ Finset.univ, (-(W i ω - p))} := by
    intro ω hω
    have hdiff : ∑ i ∈ Finset.univ, (W i ω - p) =
        (n : ℝ) * (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) - p) := by
      dsimp only [W]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, empBaseRate_def]
      field_simp [hn_pos.ne']
    have hneg_diff : ∑ i ∈ Finset.univ, (-(W i ω - p)) =
        -(n : ℝ) * (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) - p) := by
      rw [Finset.sum_neg_distrib, hdiff]
      ring
    change L < |empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) - p| at hω
    rcases lt_abs.mp hω with hpos | hneg
    · refine Or.inl ?_
      change (n : ℝ) * L ≤ ∑ i ∈ Finset.univ, (W i ω - p)
      rw [hdiff]
      exact (mul_le_mul_of_nonneg_left hpos.le hn_pos.le)
    · refine Or.inr ?_
      change (n : ℝ) * L ≤ ∑ i ∈ Finset.univ, (-(W i ω - p))
      rw [hneg_diff]
      nlinarith
  calc
    P.real {ω | L < |empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) - p|}
        ≤ P.real ({ω | (n : ℝ) * L ≤ ∑ i ∈ Finset.univ, (W i ω - p)} ∪
            {ω | (n : ℝ) * L ≤ ∑ i ∈ Finset.univ, (-(W i ω - p))}) :=
      measureReal_mono hsub
    _ ≤ P.real {ω | (n : ℝ) * L ≤ ∑ i ∈ Finset.univ, (W i ω - p)} +
          P.real {ω | (n : ℝ) * L ≤ ∑ i ∈ Finset.univ, (-(W i ω - p))} :=
      measureReal_union_le _ _
    _ ≤ δ / 4 + δ / 4 := add_le_add hupper hlower
    _ = δ / 2 := by ring

private theorem cond_activeEvent_dkw_bad {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : Fin n → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) =
      P.map (fun ω ↦ (X ⟨0, hn⟩ ω, Y ⟨0, hn⟩ ω)))
    (π₀ : 𝒳 → 𝒜) (hπ₀ : Measurable π₀) (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    (hp0 : P {ω' | c ≤ ℓ (π₀ (X ⟨0, hn⟩ ω')) (Y ⟨0, hn⟩ ω')} ≠ 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    let i₀ : Fin n := ⟨0, hn⟩
    let Q : Measure ℝ := (P[|{ω' | c ≤ ℓ (π₀ (X i₀ ω')) (Y i₀ ω')}]).map
      (fun ω' ↦ ΔHat (X i₀ ω'))
    let AS : Set Ω := {ω | ∀ j : Fin n, c ≤ ℓ (π₀ (X j ω)) (Y j ω) ↔ j ∈ S}
    let badS : Set Ω := {ω | ∃ t : ℝ, Real.sqrt (Real.log (4 / δ) / (2 * (S.card : ℝ))) <
      |((S.card : ℝ)⁻¹ * ∑ i : S, if ΔHat (X i.1 ω) < t then (1 : ℝ) else 0) -
        Q.real (Set.Iio t)|}
    P.real (AS ∩ badS) ≤ (δ / 2) * P.real AS := by
  classical
  intro i₀ Q AS badS
  have : Nonempty S := hS.to_subtype
  have : IsProbabilityMeasure (P[|{ω' | c ≤ ℓ (π₀ (X i₀ ω')) (Y i₀ ω')}]) :=
    cond_isProbabilityMeasure hp0
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  have hΔX : ∀ j : Fin n, Measurable (fun ω ↦ ΔHat (X j ω)) := fun j ↦ hΔ.comp (hX j)
  let η : ℝ := Real.sqrt (Real.log (4 / δ) / (2 * (S.card : ℝ)))
  let goodS : Set Ω := {ω | ∀ t : ℝ,
    |((S.card : ℝ)⁻¹ * ∑ i : S, if ΔHat (X i.1 ω) < t then (1 : ℝ) else 0) -
      Q.real (Set.Iio t)| ≤ η}
  have hgood_meas : MeasurableSet goodS := by
    simpa [goodS, Fintype.card_coe] using
      measurableSet_forall_empIio_sub_le (κ := S) Q (fun i ↦ hΔ.comp (hX i.1)) η
  have hbad_eq : badS = goodSᶜ := by
    ext ω
    simp [badS, goodS, η]
  have hAS_meas : MeasurableSet AS := by
    have hrew : AS = ⋂ j : Fin n,
        if j ∈ S then {ω | c ≤ ℓ (π₀ (X j ω)) (Y j ω)}
        else {ω | ¬ c ≤ ℓ (π₀ (X j ω)) (Y j ω)} := by
      ext ω
      simp only [AS, Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun j ↦ ?_
      by_cases hj : j ∈ S <;> simp [hj]
    rw [hrew]
    refine MeasurableSet.iInter fun j ↦ ?_
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      exact measurableSet_le measurable_const (measurable_baselineEval hπ₀ hℓ (hX j) (hY j))
    · simp only [hj, ↓reduceIte]
      exact (measurableSet_le measurable_const
        (measurable_baselineEval hπ₀ hℓ (hX j) (hY j))).compl
  rcases eq_or_ne (P AS) 0 with hAS0 | hAS_ne
  · have hzero : P (AS ∩ badS) = 0 := measure_mono_null Set.inter_subset_left hAS0
    simp [Measure.real, hzero, hAS0]
  · let μS : Measure Ω := P[|AS]
    have hμS_prob : IsProbabilityMeasure μS := cond_isProbabilityMeasure hAS_ne
    let V₀ : Set (𝒳 × 𝒴) := {p : 𝒳 × 𝒴 | c ≤ ℓ (π₀ p.1) p.2}
    have hV₀ : MeasurableSet V₀ :=
      measurableSet_le measurable_const
        (measurable_baselineEval hπ₀ hℓ measurable_fst measurable_snd)
    let E : Fin n → Set Ω := fun j ↦
      (fun ω ↦ (X j ω, Y j ω)) ⁻¹' (if j ∈ S then V₀ else V₀ᶜ)
    have hAS_eq : AS = ⋂ j : Fin n, E j := by
      ext ω
      simp only [AS, E, V₀, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      refine forall_congr' fun j ↦ ?_
      by_cases hj : j ∈ S <;> simp [hj]
    have hE_comap : ∀ j, MeasurableSet[(inferInstance : MeasurableSpace (𝒳 × 𝒴)).comap
        (fun ω ↦ (X j ω, Y j ω))] (E j) := fun j ↦
      ⟨if j ∈ S then V₀ else V₀ᶜ, by by_cases hj : j ∈ S <;> simp [hj, hV₀, hV₀.compl], rfl⟩
    have hAS_prod : P AS = ∏ j : Fin n, P (E j) := by
      rw [hAS_eq]
      exact hindep.meas_iInter hE_comap
    have hEj_ne : ∀ j : Fin n, P (E j) ≠ 0 := by
      intro j hj0
      apply hAS_ne
      rw [hAS_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj0
    have hjoint : ∀ (T : S → Set ℝ), (∀ i, MeasurableSet (T i)) →
        μS (⋂ i : S, (fun ω ↦ ΔHat (X i.1 ω)) ⁻¹' T i) = ∏ i : S, Q (T i) := by
      intro T hT
      let F : Fin n → Set Ω := fun j ↦
        (fun ω ↦ (X j ω, Y j ω)) ⁻¹'
          if hj : j ∈ S then V₀ ∩ (fun p : 𝒳 × 𝒴 ↦ ΔHat p.1) ⁻¹' T ⟨j, hj⟩ else V₀ᶜ
      have hF_inter : AS ∩ (⋂ i : S, (fun ω ↦ ΔHat (X i.1 ω)) ⁻¹' T i) = ⋂ j : Fin n, F j := by
        ext ω
        simp only [AS, F, V₀, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
          Set.mem_preimage, Subtype.forall]
        constructor
        · rintro ⟨h1, h2⟩ j
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceDIte, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
            exact ⟨(h1 j).mpr hj, h2 j hj⟩
          · simp only [hj, ↓reduceDIte, Set.mem_compl_iff, Set.mem_ofPred_eq]
            exact fun hc ↦ hj ((h1 j).mp hc)
        · intro h
          refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
          · constructor
            · intro hc
              by_contra hnj
              have hFj := h j
              simp only [hnj, ↓reduceDIte, Set.mem_compl_iff, Set.mem_ofPred_eq] at hFj
              exact hFj hc
            · intro hj
              have hFj := h j
              simp only [hj, ↓reduceDIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hFj
              exact hFj.1
          · have hFj := h j
            simp only [hj, ↓reduceDIte, Set.mem_inter_iff, Set.mem_preimage] at hFj
            exact hFj.2
      have hF_comap : ∀ j, MeasurableSet[(inferInstance : MeasurableSpace (𝒳 × 𝒴)).comap
          (fun ω ↦ (X j ω, Y j ω))] (F j) := fun j ↦ by
        refine ⟨_, ?_, rfl⟩
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceDIte]
          exact hV₀.inter ((hΔ.comp measurable_fst) (hT ⟨j, hj⟩))
        · simp only [hj, ↓reduceDIte]
          exact hV₀.compl
      have hP_inter : P (AS ∩ ⋂ i : S, (fun ω ↦ ΔHat (X i.1 ω)) ⁻¹' T i) =
          ∏ j : Fin n, P (F j) := by
        rw [hF_inter]
        exact hindep.meas_iInter hF_comap
      have hcond_eq : μS (⋂ i : S, (fun ω ↦ ΔHat (X i.1 ω)) ⁻¹' T i) =
          ∏ j : Fin n, (P (E j))⁻¹ * P (F j) := by
        rw [cond_apply hAS_meas, hAS_prod, hP_inter,
          ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (measure_ne_top P _)),
          ← Finset.prod_mul_distrib]
      rw [hcond_eq]
      have hfac : ∀ j : Fin n,
          (P (E j))⁻¹ * P (F j) = if hj : j ∈ S then Q (T ⟨j, hj⟩) else 1 := by
        intro j
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceDIte]
          let E₀ : Set Ω := {ω' | c ≤ ℓ (π₀ (X i₀ ω')) (Y i₀ ω')}
          have hE₀m : MeasurableSet E₀ :=
            measurableSet_le measurable_const (measurable_baselineEval hπ₀ hℓ (hX i₀) (hY i₀))
          have hEj_eq : P (E j) = P E₀ := by
            have h1 : E j = (fun ω ↦ (X j ω, Y j ω)) ⁻¹' V₀ := by simp [E, hj]
            have h2 : E₀ = (fun ω ↦ (X i₀ ω, Y i₀ ω)) ⁻¹' V₀ := rfl
            rw [h1, h2, ← Measure.map_apply ((hX j).prodMk (hY j)) hV₀, hident j,
              Measure.map_apply ((hX i₀).prodMk (hY i₀)) hV₀]
          have hFj_eq : P (F j) = P (E₀ ∩ (fun ω' ↦ ΔHat (X i₀ ω')) ⁻¹' T ⟨j, hj⟩) := by
            let U : Set (𝒳 × 𝒴) := V₀ ∩ (fun p : 𝒳 × 𝒴 ↦ ΔHat p.1) ⁻¹' T ⟨j, hj⟩
            have hUm : MeasurableSet U := hV₀.inter ((hΔ.comp measurable_fst) (hT ⟨j, hj⟩))
            have h1 : F j = (fun ω ↦ (X j ω, Y j ω)) ⁻¹' U := by simp [F, hj, U]
            have h2 : E₀ ∩ (fun ω' ↦ ΔHat (X i₀ ω')) ⁻¹' T ⟨j, hj⟩ =
                (fun ω ↦ (X i₀ ω, Y i₀ ω)) ⁻¹' U := rfl
            rw [h1, h2, ← Measure.map_apply ((hX j).prodMk (hY j)) hUm, hident j,
              Measure.map_apply ((hX i₀).prodMk (hY i₀)) hUm]
          rw [hEj_eq, hFj_eq, ← cond_apply hE₀m,
            ← Measure.map_apply (hΔX i₀) (hT ⟨j, hj⟩)]
        · simp only [hj, ↓reduceDIte]
          have hFE : F j = E j := by simp [F, E, hj]
          rw [hFE, ENNReal.inv_mul_cancel (hEj_ne j) (measure_ne_top P (E j))]
      simp_rw [hfac]
      let gS : Fin n → ℝ≥0∞ := fun j ↦ if hj : j ∈ S then Q (T ⟨j, hj⟩) else 1
      have hgS : (∏ j : Fin n, if hj : j ∈ S then Q (T ⟨j, hj⟩) else 1) = ∏ i : S, Q (T i) := by
        change (∏ j : Fin n, gS j) = ∏ i : S, Q (T i)
        have h1 : (∏ j : Fin n, gS j) = ∏ j ∈ S, gS j := by
          rw [← Finset.prod_subset (Finset.subset_univ S)]
          intro j _ hj
          simp [gS, hj]
        rw [h1, ← Finset.prod_coe_sort S gS]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [gS, i.2]
      exact hgS
    have hmap_S : ∀ i : S, μS.map (fun ω ↦ ΔHat (X i.1 ω)) = Q := fun i ↦ by
      ext U hU
      rw [Measure.map_apply (hΔX i.1) hU]
      let T : S → Set ℝ := fun k ↦ if k = i then U else Set.univ
      have hinter : (fun ω ↦ ΔHat (X i.1 ω)) ⁻¹' U =
          ⋂ k : S, (fun ω ↦ ΔHat (X k.1 ω)) ⁻¹' T k := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iInter, T]
        constructor
        · intro h k
          split_ifs with hk
          · simpa [hk] using h
          · trivial
        · intro h
          simpa using h i
      rw [hinter, hjoint T (fun k ↦ by dsimp only [T]; split_ifs <;> simp [hU])]
      rw [Finset.prod_eq_single i (fun k _ hki ↦ by simp [T, hki])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [T]
    have hind_S : iIndepFun (fun i : S ↦ fun ω ↦ ΔHat (X i.1 ω)) μS := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro U sets hsets
      let T : S → Set ℝ := fun i ↦ if i ∈ U then sets i else Set.univ
      have hinter : (⋂ i ∈ U, (fun ω ↦ ΔHat (X i.1 ω)) ⁻¹' sets i) =
          ⋂ i : S, (fun ω ↦ ΔHat (X i.1 ω)) ⁻¹' T i := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, T]
        constructor
        · intro h i
          split_ifs with hi
          · exact h i hi
          · trivial
        · intro h i hi
          have h' := h i
          simpa [hi] using h'
      rw [hinter, hjoint T (fun i ↦ by
        dsimp only [T]
        split_ifs with hi
        · exact hsets i hi
        · exact MeasurableSet.univ)]
      have hprod : ∏ i : S, Q (T i) = ∏ i ∈ U, Q (sets i) := by
        have h1 : (∏ i : S, Q (T i)) = ∏ i ∈ U, Q (T i) := by
          rw [← Finset.prod_subset (Finset.subset_univ U)]
          intro i _ hi
          simp [T, hi, measure_univ]
        rw [h1]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [T, hi]
      rw [hprod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [← hmap_S i, Measure.map_apply (hΔX i.1) (hsets i hi)]
    have hdkw := measureReal_forall_empIio_sub_le (κ := S) (μ := μS) (Q := Q)
      (Z := fun i : S ↦ fun ω ↦ ΔHat (X i.1 ω)) (fun i ↦ hΔ.comp (hX i.1)) hmap_S hind_S
      (η := η) (Real.sqrt_nonneg _)
    have hlog_pos : 0 < Real.log (4 / δ) :=
      Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hexp_dkw : 2 * Real.exp (-2 * (Fintype.card S : ℝ) * η ^ 2) = δ / 2 := by
      have hsq : η ^ 2 = Real.log (4 / δ) / (2 * (S.card : ℝ)) :=
        Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))
      rw [Fintype.card_coe, hsq]
      have harg : -2 * (S.card : ℝ) * (Real.log (4 / δ) / (2 * (S.card : ℝ))) =
          -Real.log (4 / δ) := by
        field_simp [hcard_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0), inv_div]
      ring
    have hgood_ge : 1 - δ / 2 ≤ μS.real goodS := by
      have hdkw' : 1 - 2 * Real.exp (-2 * (Fintype.card S : ℝ) * η ^ 2) ≤ μS.real goodS := by
        simpa [goodS, Fintype.card_coe, η] using hdkw
      linarith
    have hbad_le : μS.real badS ≤ δ / 2 := by
      rw [hbad_eq, probReal_compl_eq_one_sub hgood_meas]
      linarith
    have hmul : P.real (AS ∩ badS) = μS.real badS * P.real AS := by
      have h := congrArg ENNReal.toReal (cond_mul_eq_inter hAS_meas badS P)
      simpa [μS, Measure.real, ENNReal.toReal_mul] using h.symm
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hbad_le measureReal_nonneg

/-- **Adaptive concentration for exact-safe post-processing** (`cor:step1-eps1`): for i.i.d.
calibration data $(X_i, Y_i)_{i=1}^n$ and any $\delta \in (0, 1)$, with probability at least
$1 - \delta$ simultaneously over all $\tau \in [0, 1]$,
$$|\hat{R}_n(\tau) - R(\tau)| \le \sqrt{\frac{\log(4/\delta)}{2n}} +
\sqrt{\frac{\hat{p}\log(4/\delta)}{2n}}.$$ -/
theorem adaptive_concentration_exactSafe {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : Fin n → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) =
      P.map (fun ω ↦ (X ⟨0, hn⟩ ω, Y ⟨0, hn⟩ ω)))
    (π₀ πSafe : 𝒳 → 𝒜) (hπ₀ : Measurable π₀)
    (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat) (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) (ExtThreshold.ofReal τ) -
        ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ)
          (X ⟨0, hn⟩ ω') (Y ⟨0, hn⟩ ω') ∂P| ≤
        adaptiveConcBound n (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)) δ} := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let E₀ : Set Ω := {ω' | c ≤ ℓ (π₀ (X i₀ ω')) (Y i₀ ω')}
  have hE₀m : MeasurableSet E₀ :=
    measurableSet_le measurable_const (measurable_baselineEval hπ₀ hℓ (hX i₀) (hY i₀))
  let goodEvent : Set Ω := {ω | ∀ τ ∈ Set.Icc (0 : ℝ) 1,
    |empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) (ExtThreshold.ofReal τ) -
      ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ) (X i₀ ω') (Y i₀ ω') ∂P| ≤
      adaptiveConcBound n (empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)) δ}
  change 1 - δ ≤ P.real goodEvent
  rcases eq_or_ne (P E₀) 0 with hE₀_zero | hE₀_pos
  · let V₀ : Set (𝒳 × 𝒴) := {q : 𝒳 × 𝒴 | c ≤ ℓ (π₀ q.1) q.2}
    have hV₀m : MeasurableSet V₀ :=
      measurableSet_le measurable_const
        (measurable_baselineEval hπ₀ hℓ measurable_fst measurable_snd)
    have hEi_zero : ∀ i : Fin n, P {ω | c ≤ ℓ (π₀ (X i ω)) (Y i ω)} = 0 := fun i ↦ by
      have h1 : {ω | c ≤ ℓ (π₀ (X i ω)) (Y i ω)} = (fun ω ↦ (X i ω, Y i ω)) ⁻¹' V₀ := rfl
      have h2 : E₀ = (fun ω ↦ (X i₀ ω, Y i₀ ω)) ⁻¹' V₀ := rfl
      rw [h1, ← Measure.map_apply ((hX i).prodMk (hY i)) hV₀m, hident i,
        Measure.map_apply ((hX i₀).prodMk (hY i₀)) hV₀m, ← h2, hE₀_zero]
    let bad0 : Set Ω := ⋃ i : Fin n, {ω | c ≤ ℓ (π₀ (X i ω)) (Y i ω)}
    have hbad0m : MeasurableSet bad0 := MeasurableSet.iUnion fun i ↦
      measurableSet_le measurable_const (measurable_baselineEval hπ₀ hℓ (hX i) (hY i))
    have hbad0_zero : P bad0 = 0 := measure_iUnion_null hEi_zero
    have hcompl_sub : bad0ᶜ ⊆ goodEvent := by
      intro ω hω τ hτ
      have hno : ∀ i : Fin n, ¬ c ≤ ℓ (π₀ (X i ω)) (Y i ω) := fun i hi ↦
        hω (Set.mem_iUnion.mpr ⟨i, hi⟩)
      have hemp0 : empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)
          (ExtThreshold.ofReal τ) = 0 := by
        rw [empRisk_def]
        have hsum : (∑ i : Fin n,
            violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ) (X i ω) (Y i ω)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe]
          simp [hno i]
        rw [hsum, zero_div]
      have hint0 : ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ)
          (X i₀ ω') (Y i₀ ω') ∂P = 0 := by
        rw [integral_violationLoss_ofReal_eq_measureReal P (hX i₀) (hY i₀) hπ₀ πSafe hΔ hΔ01 hℓ c
          hsafe hτ]
        have hle : P.real {ω' | c ≤ ℓ (π₀ (X i₀ ω')) (Y i₀ ω') ∧ ΔHat (X i₀ ω') < τ} ≤
            P.real E₀ := measureReal_mono fun _ h ↦ h.1
        have hE₀r : P.real E₀ = 0 := by simp [Measure.real, hE₀_zero]
        exact le_antisymm (hle.trans_eq hE₀r) measureReal_nonneg
      rw [hemp0, hint0, sub_self, abs_zero, adaptiveConcBound_def]
      exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hcompl_one : P.real (bad0ᶜ) = 1 := by
      rw [probReal_compl_eq_one_sub hbad0m]
      simp [Measure.real, hbad0_zero]
    linarith [measureReal_mono hcompl_sub (μ := P)]
  · let p : ℝ := P.real E₀
    let Q : Measure ℝ := (P[|E₀]).map (fun ω' ↦ ΔHat (X i₀ ω'))
    have : IsProbabilityMeasure (P[|E₀]) := cond_isProbabilityMeasure hE₀_pos
    have hQ_prob : IsProbabilityMeasure Q := inferInstance
    have hΔX₀ : Measurable (fun ω' ↦ ΔHat (X i₀ ω')) := hΔ.comp (hX i₀)
    let L : ℝ := Real.sqrt (Real.log (4 / δ) / (2 * (n : ℝ)))
    let bad1 : Set Ω :=
      {ω | L < |empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) - p|}
    have hbad1_meas : MeasurableSet bad1 :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((measurable_empBaseRate hπ₀ hℓ c hX hY).sub measurable_const))
    have hbad1_le : P.real bad1 ≤ δ / 2 :=
      hoeffding_empBaseRate_tail P hn X hX Y hY hindep hident π₀ hπ₀ ℓ hℓ c hδ0 hδ1
    let AS : Finset (Fin n) → Set Ω := fun S ↦
      {ω | ∀ j : Fin n, c ≤ ℓ (π₀ (X j ω)) (Y j ω) ↔ j ∈ S}
    let badS : Finset (Fin n) → Set Ω := fun S ↦
      {ω | ∃ t : ℝ, Real.sqrt (Real.log (4 / δ) / (2 * (S.card : ℝ))) <
        |((S.card : ℝ)⁻¹ * ∑ i : S, if ΔHat (X i.1 ω) < t then (1 : ℝ) else 0) -
          Q.real (Set.Iio t)|}
    let Snon : Finset (Finset (Fin n)) := Finset.univ.filter Finset.Nonempty
    let bad2 : Set Ω := ⋃ S ∈ Snon, (AS S ∩ badS S)
    have hAS_meas : ∀ S, MeasurableSet (AS S) := fun S ↦ by
      have hrew : AS S = ⋂ j : Fin n,
          if j ∈ S then {ω | c ≤ ℓ (π₀ (X j ω)) (Y j ω)}
          else {ω | ¬ c ≤ ℓ (π₀ (X j ω)) (Y j ω)} := by
        ext ω
        simp only [AS, Set.mem_ofPred_eq, Set.mem_iInter]
        refine forall_congr' fun j ↦ ?_
        by_cases hj : j ∈ S <;> simp [hj]
      rw [hrew]
      refine MeasurableSet.iInter fun j ↦ ?_
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]
        exact measurableSet_le measurable_const (measurable_baselineEval hπ₀ hℓ (hX j) (hY j))
      · simp only [hj, ↓reduceIte]
        exact (measurableSet_le measurable_const
          (measurable_baselineEval hπ₀ hℓ (hX j) (hY j))).compl
    have hbadS_meas : ∀ S : Finset (Fin n), MeasurableSet (badS S) := fun S ↦ by
      have hrew : badS S = ({ω | ∀ t : ℝ,
          |((S.card : ℝ)⁻¹ * ∑ i : S, if ΔHat (X i.1 ω) < t then (1 : ℝ) else 0) -
            Q.real (Set.Iio t)| ≤
          Real.sqrt (Real.log (4 / δ) / (2 * (S.card : ℝ)))})ᶜ := by
        ext ω
        simp [badS]
      rw [hrew]
      refine (MeasurableSet.compl ?_)
      simpa [Fintype.card_coe] using
        measurableSet_forall_empIio_sub_le (κ := S) Q (fun i : S ↦ hΔ.comp (hX i.1))
          (Real.sqrt (Real.log (4 / δ) / (2 * (S.card : ℝ))))
    have hbad2_meas : MeasurableSet bad2 :=
      Finset.measurableSet_biUnion Snon fun S _ ↦ (hAS_meas S).inter (hbadS_meas S)
    have hdisj_AS : (Snon : Set (Finset (Fin n))).PairwiseDisjoint (fun S ↦ AS S ∩ badS S) := by
      intro S₁ _ S₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      apply hne
      ext j
      exact ((h1.1 j).symm.trans (h2.1 j))
    have hbad2_le : P.real bad2 ≤ δ / 2 := by
      have hsum_part : P bad2 = ∑ S ∈ Snon, P (AS S ∩ badS S) := by
        simpa [bad2] using
          measure_biUnion_finset hdisj_AS fun S _ ↦ (hAS_meas S).inter (hbadS_meas S)
      have hsum_real : P.real bad2 = ∑ S ∈ Snon, P.real (AS S ∩ badS S) := by
        rw [Measure.real, hsum_part, ENNReal.toReal_sum fun S _ ↦ measure_ne_top P _]
        rfl
      have hbound : ∑ S ∈ Snon, P.real (AS S ∩ badS S) ≤ ∑ S ∈ Snon, (δ / 2) * P.real (AS S) :=
        Finset.sum_le_sum fun S hS ↦
          cond_activeEvent_dkw_bad P hn X hX Y hY hindep hident π₀ hπ₀ ΔHat hΔ ℓ hℓ c
            hE₀_pos hδ0 hδ1 S (Finset.mem_filter.mp hS).2
      have hdisj_all :
          ((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint AS :=
        by
          intro S₁ _ S₂ _ hne
          rw [Function.onFun, Set.disjoint_left]
          intro ω h1 h2
          apply hne
          ext j
          exact ((h1 j).symm.trans (h2 j))
      have huniv_eq : (⋃ S ∈ (Finset.univ : Finset (Finset (Fin n))), AS S) = Set.univ := by
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
        refine ⟨Finset.univ.filter (fun j : Fin n ↦ c ≤ ℓ (π₀ (X j ω)) (Y j ω)), fun j ↦ ?_⟩
        simp
      have hsum_all : ∑ S : Finset (Fin n), P.real (AS S) = 1 := by
        have hP1 : ∑ S : Finset (Fin n), P (AS S) = P Set.univ := by
          rw [← huniv_eq]
          exact (measure_biUnion_finset hdisj_all fun S _ ↦ hAS_meas S).symm
        have hP2 := congrArg ENNReal.toReal hP1
        rw [ENNReal.toReal_sum fun S _ ↦ measure_ne_top P _, measure_univ, ENNReal.toReal_one]
          at hP2
        exact hP2
      have hsum_sub : ∑ S ∈ Snon, P.real (AS S) ≤ ∑ S : Finset (Fin n), P.real (AS S) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ measureReal_nonneg
      calc
        P.real bad2 = ∑ S ∈ Snon, P.real (AS S ∩ badS S) := hsum_real
        _ ≤ ∑ S ∈ Snon, (δ / 2) * P.real (AS S) := hbound
        _ = (δ / 2) * ∑ S ∈ Snon, P.real (AS S) := (Finset.mul_sum _ _ _).symm
        _ ≤ (δ / 2) * 1 := by
          exact mul_le_mul_of_nonneg_left (hsum_sub.trans_eq hsum_all) (by linarith)
        _ = δ / 2 := mul_one _
    have hgood_sub : (bad1 ∪ bad2)ᶜ ⊆ goodEvent := by
      intro ω hω τ hτ
      have h1 : |empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) - p| ≤ L :=
        not_lt.mp fun hlt ↦ hω (Or.inl hlt)
      have hR_eq : ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ)
          (X i₀ ω') (Y i₀ ω') ∂P = p * Q.real (Set.Iio τ) := by
        rw [integral_violationLoss_ofReal_eq_measureReal P (hX i₀) (hY i₀) hπ₀ πSafe hΔ hΔ01 hℓ c
          hsafe hτ]
        have hcond := congrArg ENNReal.toReal
          (cond_mul_eq_inter hE₀m ((fun ω' ↦ ΔHat (X i₀ ω')) ⁻¹' Set.Iio τ) P)
        rw [ENNReal.toReal_mul, ← Measure.map_apply hΔX₀ measurableSet_Iio] at hcond
        change Q.real (Set.Iio τ) * p = P.real (E₀ ∩ (fun ω' ↦ ΔHat (X i₀ ω')) ⁻¹' Set.Iio τ)
          at hcond
        rw [mul_comm] at hcond
        exact hcond.symm
      let Sω : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ c ≤ ℓ (π₀ (X j ω)) (Y j ω))
      have hω_AS : ω ∈ AS Sω := fun j ↦ by simp [Sω]
      have hempBase_eq : empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) =
          (Sω.card : ℝ) / (n : ℝ) := by
        rw [empBaseRate_def]
        congr 1
        have hrew : (∑ j : Fin n, baselineViolInd π₀ ℓ c (X j ω) (Y j ω)) =
            ∑ j ∈ Finset.univ, if c ≤ ℓ (π₀ (X j ω)) (Y j ω) then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ baselineViolInd_def _ _ _ _ _
        rw [hrew, ← Finset.sum_filter]
        simp [Sω]
      have hempRisk_eq : empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)
          (ExtThreshold.ofReal τ) =
          (∑ j ∈ Sω, if ΔHat (X j ω) < τ then (1 : ℝ) else 0) / (n : ℝ) := by
        rw [empRisk_def]
        congr 1
        have hrew : (∑ j : Fin n, violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ)
              (X j ω) (Y j ω)) =
            ∑ j : Fin n, if c ≤ ℓ (π₀ (X j ω)) (Y j ω) then
              (if ΔHat (X j ω) < τ then (1 : ℝ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [violationLoss_eq_of_isExactSafe π₀ πSafe ΔHat ℓ c hsafe]
          have hiff : ExtThreshold.ofReal (ΔHat (X j ω)) < ExtThreshold.ofReal τ ↔
              ΔHat (X j ω) < τ :=
            ExtThreshold.ofReal_lt_ofReal_iff (hΔ01 (X j ω)).1 (hΔ01 (X j ω)).2 hτ.1 hτ.2
          by_cases hc : c ≤ ℓ (π₀ (X j ω)) (Y j ω)
          · by_cases hdt : ΔHat (X j ω) < τ
            · simp [hc, hdt, hiff.mpr hdt]
            · have hdtn : ¬ ExtThreshold.ofReal (ΔHat (X j ω)) < ExtThreshold.ofReal τ :=
                fun h ↦ hdt (hiff.mp h)
              simp [hc, hdt, hdtn]
          · simp [hc]
        rw [hrew, ← Finset.sum_filter]
      by_cases hSω : Sω.Nonempty
      · have h2 : |((Sω.card : ℝ)⁻¹ * ∑ i : Sω, if ΔHat (X i.1 ω) < τ then (1 : ℝ) else 0) -
            Q.real (Set.Iio τ)| ≤ Real.sqrt (Real.log (4 / δ) / (2 * (Sω.card : ℝ))) := by
          by_contra hlt
          apply hω
          refine Or.inr (Set.mem_iUnion₂.mpr ⟨Sω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSω⟩,
            ⟨hω_AS, ⟨τ, not_le.mp hlt⟩⟩⟩)
        let Fhat : ℝ := (Sω.card : ℝ)⁻¹ * ∑ i : Sω, if ΔHat (X i.1 ω) < τ then (1 : ℝ) else 0
        let pHat : ℝ := empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)
        have hSω_pos : (0 : ℝ) < (Sω.card : ℝ) := Nat.cast_pos.mpr hSω.card_pos
        have hemp_prod : empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)
            (ExtThreshold.ofReal τ) = pHat * Fhat := by
          rw [hempRisk_eq]
          dsimp only [pHat, Fhat]
          rw [hempBase_eq, ← Finset.sum_coe_sort Sω (fun i ↦ if ΔHat (X i ω) < τ then 1 else 0)]
          field_simp [hSω_pos.ne']
        have hsplit : pHat * Fhat - p * Q.real (Set.Iio τ) =
            (pHat - p) * Q.real (Set.Iio τ) + pHat * (Fhat - Q.real (Set.Iio τ)) := by
          ring
        have hQ0 : 0 ≤ Q.real (Set.Iio τ) := measureReal_nonneg
        have hQ1 : Q.real (Set.Iio τ) ≤ 1 := measureReal_le_one
        have hpHat0 : 0 ≤ pHat := empBaseRate_nonneg _ _ _ _ _
        have htri : |pHat * Fhat - p * Q.real (Set.Iio τ)| ≤
            |pHat - p| * Q.real (Set.Iio τ) + pHat * |Fhat - Q.real (Set.Iio τ)| := by
          rw [hsplit]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hQ0, abs_of_nonneg hpHat0]
        have hterm1 : |pHat - p| * Q.real (Set.Iio τ) ≤ L :=
          (mul_le_of_le_one_right (abs_nonneg _) hQ1).trans h1
        have hlog_nn : 0 ≤ Real.log (4 / δ) :=
          Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hterm2_eq : pHat * Real.sqrt (Real.log (4 / δ) / (2 * (Sω.card : ℝ))) =
            Real.sqrt (pHat * Real.log (4 / δ) / (2 * (n : ℝ))) := by
          dsimp only [pHat]
          rw [hempBase_eq]
          have hsq : (Sω.card : ℝ) / (n : ℝ) =
              Real.sqrt (((Sω.card : ℝ) / (n : ℝ)) ^ 2) :=
            (Real.sqrt_sq (div_nonneg hSω_pos.le hn_pos.le)).symm
          conv_lhs => rw [hsq]
          rw [← Real.sqrt_mul (sq_nonneg _)]
          congr 1
          field_simp [hSω_pos.ne', hn_pos.ne']
        have hterm2 : pHat * |Fhat - Q.real (Set.Iio τ)| ≤
            Real.sqrt (pHat * Real.log (4 / δ) / (2 * (n : ℝ))) :=
          (mul_le_mul_of_nonneg_left h2 hpHat0).trans_eq hterm2_eq
        rw [hemp_prod, hR_eq, adaptiveConcBound_def]
        exact htri.trans (add_le_add hterm1 hterm2)
      · rw [Finset.not_nonempty_iff_eq_empty] at hSω
        have hemp0 : empRisk π₀ πSafe ΔHat ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω)
            (ExtThreshold.ofReal τ) = 0 := by
          rw [hempRisk_eq, hSω]
          simp
        have hpHat0 : empBaseRate π₀ ℓ c (fun k ↦ X k ω) (fun k ↦ Y k ω) = 0 := by
          rw [hempBase_eq, hSω]
          simp
        have hQ0 : 0 ≤ Q.real (Set.Iio τ) := measureReal_nonneg
        have hQ1 : Q.real (Set.Iio τ) ≤ 1 := measureReal_le_one
        have hp0' : 0 ≤ p := measureReal_nonneg
        rw [hemp0, hR_eq, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hp0' hQ0), hpHat0]
        have h1' : p ≤ L := by
          simpa [hpHat0, abs_of_nonneg hp0'] using h1
        have hsqrt0 : Real.sqrt ((0 : ℝ) * Real.log (4 / δ) / (2 * (n : ℝ))) = 0 := by
          simp
        rw [adaptiveConcBound_def, hsqrt0, add_zero]
        exact (mul_le_of_le_one_right hp0' hQ1).trans h1'
    have hbad_union_le : P.real (bad1 ∪ bad2) ≤ δ := by
      have h12 := measureReal_union_le (μ := P) bad1 bad2
      linarith
    have hcompl_ge : 1 - δ ≤ P.real ((bad1 ∪ bad2)ᶜ) := by
      rw [probReal_compl_eq_one_sub (hbad1_meas.union hbad2_meas)]
      linarith
    exact hcompl_ge.trans (measureReal_mono hgood_sub)

/-- Sequence specialization of `adaptive_concentration_exactSafe`. -/
theorem adaptive_concentration_exactSafe_nat {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (X : ℕ → Ω → 𝒳) (hX : ∀ i, Measurable (X i))
    (Y : ℕ → Ω → 𝒴) (hY : ∀ i, Measurable (Y i))
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i, P.map (fun ω ↦ (X i ω, Y i ω)) = P.map (fun ω ↦ (X 0 ω, Y 0 ω)))
    (π₀ πSafe : 𝒳 → 𝒜) (hπ₀ : Measurable π₀)
    (ΔHat : 𝒳 → ℝ) (hΔ : Measurable ΔHat) (hΔ01 : ∀ x, ΔHat x ∈ Set.Icc (0 : ℝ) 1)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) (hsafe : IsExactSafe πSafe ℓ c)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ P.real {ω | ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      |empRisk π₀ πSafe ΔHat ℓ c (fun k : Fin n ↦ X k ω) (fun k : Fin n ↦ Y k ω)
          (ExtThreshold.ofReal τ) -
        ∫ ω', violationLoss π₀ πSafe ΔHat ℓ c (ExtThreshold.ofReal τ)
          (X 0 ω') (Y 0 ω') ∂P| ≤
        adaptiveConcBound n
          (empBaseRate π₀ ℓ c (fun k : Fin n ↦ X k ω) (fun k : Fin n ↦ Y k ω)) δ} := by
  have hindep_fin : iIndepFun (fun (i : Fin n) ω ↦ (X i ω, Y i ω)) P :=
    hindep.precomp Fin.val_injective
  have hident_fin : ∀ i : Fin n,
      P.map (fun ω ↦ (X i ω, Y i ω)) =
        P.map (fun ω ↦ (X (⟨0, hn⟩ : Fin n) ω, Y (⟨0, hn⟩ : Fin n) ω)) := fun i ↦ by
    rw [hident i.1, hident 0]
  simpa using adaptive_concentration_exactSafe P hn (fun k : Fin n ↦ X k) (fun k ↦ hX k)
    (fun k : Fin n ↦ Y k) (fun k ↦ hY k) hindep_fin hident_fin π₀ πSafe hπ₀ ΔHat hΔ hΔ01 ℓ hℓ c
    hsafe hδ0 hδ1

end AdaptiveConcentration

end

end Papers.arxiv_2605_06479
