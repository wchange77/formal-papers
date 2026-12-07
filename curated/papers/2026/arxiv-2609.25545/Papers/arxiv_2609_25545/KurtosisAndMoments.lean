module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Pieter Johannes Andrée, "Identifiable
   Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories",
   arXiv:2609.25545, https://arxiv.org/abs/2609.25545. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Central
public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2609_25545.InnovationDynamics
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration

/-!
# Standardized Excess Kurtosis, Conditional Shape Invariance, and Moment Comparisons

This module formalizes the scalar and conditional moment theory, kurtosis share identity,
disturbance-conditioned variance and kurtosis comparisons, scale-mixture pooling inequality,
and benchmark-portability ratio bounds from `arXiv:2609.25545` using standard Lean axioms:

1. **Standardized excess kurtosis and conditional moments (`prop:o3inv`(i), `rem:restoration`)**:
   `excessKurtosis`, `stdCentralMoment`, `condCentralMoment`, `condStdCentralMoment`, affine and
   predictable-scaling invariance, Gaussian zero excess kurtosis, and a state-dependent gain
   counterexample.
2. **Bernoulli-gated sparsity (`rem:kurtosis`)**: $\kappa_{BJ} = m / p - 3$ with $m \ge 1$,
   strict decrease in $p$, arbitrarily large excess kurtosis from bounded Rademacher jumps as
   $p \downarrow 0$, and the cross-regime ordering condition.
3. **Kurtosis share identity (`lem:kurtshare`)**: `kurtosisWeight`, variance and fourth-cumulant
   additivity for $R = (1 - \lambda) Z + \lambda N$,
   $\kappa_R = w^2 \kappa_Z + (1 - w)^2 \kappa_N$, and the unweighted sum specialization.
4. **Disturbance-conditioned moment comparisons (`prop:o2o3`)**: uncorrected self-twin identity,
   impulsive trace-variance additivity, impulsive kurtosis increments with bidirectional
   amplification counterexamples, cross-regime ordering $\kappa_C \le \kappa_I$ and strict gap
   identity, stabilized variance contrast bounds bridged to `condCovMatrix`, Assumption A3(d)
   level inequality, and stabilized conditional shape bounds.
5. **Scale-mixture pooling and monotonicity (`prop:o3inv`)**:
   $\kappa_{SZ} + 3 = (\kappa_Z + 3) \mathbb{E}[S^4] / (\mathbb{E}[S^2])^2 \ge \kappa_Z + 3$ with
   equality characterization, strict antitonicity on $[0, 1]$, and nonzero-floor exceedance.
6. **Benchmark portability (`app:portability`)**: coupling cancellation, event-to-quiet ratio
   inequalities with exact strictness criteria, and constant-gain ratio invariance versus level
   attenuation.

## Source correspondence

- `\label{rem:kurtosis}`: `one_le_fourth_div_sq_second`, `excessKurtosis_bernoulliGated`,
  `strictAntiOn_bernoulliGated_excessKurtosis`,
  `tendsto_bernoulliGated_rademacher_excessKurtosis`,
  `exists_bounded_jump_bernoulliGated_excessKurtosis_gt`, `bernoulliGated_crossRegime_iff`,
  `exists_bernoulliGated_arrivalRate_not_sufficient`.
- `\label{lem:kurtshare}`, `\label{proof:kurtshare}`: `kurtosisWeight`,
  `variance_withinStep_scalar`, `fourth_cumulant_withinStep_scalar`, `kurtosis_share_identity`,
  `kurtosis_share_add`.
- `\label{prop:o2o3}`, `\label{proof:o2o3}`: `uncorrected_twin_coincide`,
  `trace_condCovMatrix_add_of_orthog`, `impulsive_variance_contrast_eq_sum`,
  `impulsive_excessKurtosis_eq`, `impulsive_excessKurtosis_increment_pos_iff`,
  `exists_event_amplification_both_kurtosis_signs`, `kurtosis_crossRegime_sub_eq`,
  `kurtosis_crossRegime_le`, `kurtosis_crossRegime_lt`, `impulsive_excessKurtosis_le_inert`,
  `impulsive_excessKurtosis_lt_inert`, `trace_condCovMatrix_stabilized_input`,
  `stabilized_variance_contrast_eq`, `stabilized_variance_contrast_le`,
  `stabilized_variance_contrast_lt_of_lam_pos`, `stabilized_variance_contrast_lt_iff_of_lam_zero`,
  `stabilized_variance_contrast_const_gain`, `stabilized_variance_contrast_const_gain_lt_iff`,
  `stabilized_level_lt_of_trace_bound`, `stabilized_condCovMatrix_contrast_le`,
  `stabilized_excessKurtosis_bounds`, `stabilized_excessKurtosis_zero`,
  `stabilized_excessKurtosis_one`.
- `\label{prop:o3inv}`, `\label{rem:restoration}`: `condCentralMoment`,
  `condStdCentralMoment`, `condCentralMoment_mul_add_predictable`, `condVar_mul_add_predictable`,
  `condStdCentralMoment_mul_add_predictable`, `condStdCentralMoment_proj_recoveryScaledInput`,
  `exists_stateDependent_gain_changes_excessKurtosis`, `excessKurtosis_scaleMixture`,
  `excessKurtosis_le_scaleMixture`, `excessKurtosis_scaleMixture_eq_iff`,
  `excessKurtosis_scaleMixture_eq_iff_of_nonneg`, `strictAntiOn_kurtosisWeight`,
  `strictAntiOn_excessKurtosis_withinStep`, `kurtosis_share_gt_floor_iff`,
  `excessKurtosis_withinStep_gt_floor_iff`.
- `\label{app:portability}`: `portability_ratio_mul_cancel`,
  `portability_ratio_integral_mul_cancel`, `portability_ratio_le_withinStep`,
  `portability_ratio_lt_withinStep_iff`, `portability_withinStep_ratio_le`,
  `portability_withinStep_ratio_lt_iff`, `portability_ratio_const_gain_cancel`,
  `portability_ratio_const_gain_zero_floor`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_25545

/-! ### Internal discrete-measure and moment helpers -/

private lemma centralMoment_eq_int {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (p : ℕ) (μ : Measure Ω) :
    centralMoment X p μ = ∫ ω, (X ω - ∫ z, X z ∂μ) ^ p ∂μ := rfl

private lemma centralMoment_of_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} (h0 : ∫ ω, X ω ∂μ = 0) (p : ℕ) :
    centralMoment X p μ = ∫ ω, X ω ^ p ∂μ := by
  rw [centralMoment_eq_int, h0]; simp

private noncomputable def finProb {n : ℕ} (w : Fin n → ℝ≥0∞) : Measure (Fin n) :=
  ∑ i : Fin n, w i • Measure.dirac i

private lemma finProb_apply_univ {n : ℕ} (w : Fin n → ℝ≥0∞) :
    finProb w Set.univ = ∑ i : Fin n, w i := by
  have h : ∀ s : Finset (Fin n), (∑ i ∈ s, w i • Measure.dirac i) Set.univ = ∑ i ∈ s, w i := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => simp
  exact h Finset.univ

private lemma isProbabilityMeasure_finProb {n : ℕ} {w : Fin n → ℝ≥0∞}
    (hw : ∑ i : Fin n, w i = 1) : IsProbabilityMeasure (finProb w) :=
  ⟨by rw [finProb_apply_univ, hw]⟩

private lemma integral_finProb {n : ℕ} {w : Fin n → ℝ≥0∞} (hw : ∑ i : Fin n, w i = 1)
    (f : Fin n → ℝ) :
    ∫ i, f i ∂finProb w = ∑ i : Fin n, (w i).toReal * f i := by
  have hne : ∀ i : Fin n, w i ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (hw ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ i))
  have hfin : ∀ s : Finset (Fin n), IsFiniteMeasure (∑ i ∈ s, w i • Measure.dirac i) := fun s ↦ by
    refine ⟨?_⟩; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      rw [Finset.sum_cons, add_apply]
      exact ENNReal.add_lt_top.mpr ⟨by simp [lt_top_iff_ne_top.mpr (hne a)], ih⟩
  have h : ∀ s : Finset (Fin n),
      ∫ i, f i ∂(∑ i ∈ s, w i • Measure.dirac i) = ∑ i ∈ s, (w i).toReal * f i := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      have := hfin s
      have : IsFiniteMeasure (w a • Measure.dirac a) :=
        ⟨by simp [lt_top_iff_ne_top.mpr (hne a)]⟩
      rw [Finset.sum_cons, integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_smul_measure, integral_dirac, smul_eq_mul, ih, Finset.sum_cons]
  exact h Finset.univ

private lemma indepFun_pow {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω}
    (h : IndepFun X Y μ) (j k : ℕ) :
    IndepFun (fun ω ↦ X ω ^ j) (fun ω ↦ Y ω ^ k) μ :=
  h.comp (measurable_id.pow_const j) (measurable_id.pow_const k)

private lemma indepFun_const_mul {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω}
    (h : IndepFun X Y μ) (a b : ℝ) :
    IndepFun (fun ω ↦ a * X ω) (fun ω ↦ b * Y ω) μ :=
  h.comp (measurable_const_mul a) (measurable_const_mul b)

/-! ### Section 1: Excess kurtosis, standardized central moments, and conditional invariance -/

section StandardizedMoments

variable {Ω : Type*}

/-- Standardized excess kurtosis $\kappa_X = \mu_4(X) / \mu_2(X)^2 - 3$. -/
noncomputable def excessKurtosis [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  centralMoment X 4 μ / (centralMoment X 2 μ) ^ 2 - 3

theorem excessKurtosis_def [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    excessKurtosis X μ = centralMoment X 4 μ / (centralMoment X 2 μ) ^ 2 - 3 := by rfl

theorem excessKurtosis_congr_ae [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω}
    (hXY : X =ᵐ[μ] Y) : excessKurtosis X μ = excessKurtosis Y μ := by
  rw [excessKurtosis_def, excessKurtosis_def, centralMoment_congr_ae hXY,
    centralMoment_congr_ae hXY]

/-- Nonzero affine rescaling and shift invariance of standardized excess kurtosis. -/
theorem excessKurtosis_const_mul_add_const [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Integrable X μ) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    excessKurtosis (fun ω ↦ a * X ω + c) μ = excessKurtosis X μ := by
  rw [excessKurtosis_def, excessKurtosis_def,
    centralMoment_four_div_sq_const_mul_add_const hX ha c]

/-- Any nondegenerate real Gaussian law has zero excess kurtosis. -/
theorem excessKurtosis_gaussianReal_eq_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    excessKurtosis id (gaussianReal m v) = 0 := by
  have h4 : centralMoment id 4 (gaussianReal m v) = 3 * (v : ℝ) ^ 2 := by
    rw [centralMoment_eq_int]; dsimp only [id]; rw [integral_id_gaussianReal]
    exact TauCeti.Probability.integral_sub_pow_four_gaussianReal m v
  have h2 : centralMoment id 2 (gaussianReal m v) = (v : ℝ) := by
    rw [centralMoment_two_eq_variance aemeasurable_id, variance_id_gaussianReal]
  have hvpos : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [excessKurtosis_def, h4, h2]; field_simp [hvpos]; ring

/-- Standardized $k$-th central moment $\mu_k(X) / (\sqrt{\mu_2(X)})^k$. -/
noncomputable def stdCentralMoment [MeasurableSpace Ω] (X : Ω → ℝ) (k : ℕ) (μ : Measure Ω) : ℝ :=
  centralMoment X k μ / (√(centralMoment X 2 μ)) ^ k

theorem stdCentralMoment_def [MeasurableSpace Ω] (X : Ω → ℝ) (k : ℕ) (μ : Measure Ω) :
    stdCentralMoment X k μ = centralMoment X k μ / (√(centralMoment X 2 μ)) ^ k := by rfl

/-- The fourth standardized central moment minus $3$ equals `excessKurtosis`. -/
theorem stdCentralMoment_four_sub_three [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) :
    stdCentralMoment X 4 μ - 3 = excessKurtosis X μ := by
  have hnn : 0 ≤ centralMoment X 2 μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [stdCentralMoment_def, excessKurtosis_def,
    show (√(centralMoment X 2 μ)) ^ 4 = ((√(centralMoment X 2 μ)) ^ 2) ^ 2 by ring,
    Real.sq_sqrt hnn]

/-- Positive affine rescaling and shift invariance of every standardized central moment. -/
theorem stdCentralMoment_const_mul_add_const [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Integrable X μ) {c : ℝ} (hc : 0 < c) (b : ℝ) (k : ℕ) :
    stdCentralMoment (fun ω ↦ c * X ω + b) k μ = stdCentralMoment X k μ := by
  rw [stdCentralMoment_def, stdCentralMoment_def, centralMoment_const_mul_add_const hX c b k,
    centralMoment_const_mul_add_const hX c b 2, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc.le, mul_pow, mul_div_mul_left _ _ (pow_ne_zero k hc.ne')]

/-- Conditional $k$-th central moment $\mathbb{E}[(X - \mathbb{E}[X \mid m])^k \mid m]$. -/
noncomputable def condCentralMoment {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  μ[fun z ↦ (X z - μ[X | m] z) ^ k | m] ω

theorem condCentralMoment_def {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) (k : ℕ) :
    condCentralMoment μ m X k = μ[fun z ↦ (X z - μ[X | m] z) ^ k | m] := by rfl

@[simp, grind =]
theorem condCentralMoment_apply {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) (k : ℕ) (ω : Ω) :
    condCentralMoment μ m X k ω = μ[fun z ↦ (X z - μ[X | m] z) ^ k | m] ω := by rfl

/-- The second conditional central moment coincides with `ProbabilityTheory.condVar`. -/
theorem condCentralMoment_two_eq_condVar {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) :
    condCentralMoment μ m X 2 = Var[X; μ | m] := by
  rw [← condCov_self, condCov_def, condCentralMoment_def]; congr 1; funext z; simp [sq]

/-- Conditional $k$-th standardized central moment given $m$. -/
noncomputable def condStdCentralMoment {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  condCentralMoment μ m X k ω / (√(Var[X; μ | m] ω)) ^ k

theorem condStdCentralMoment_def {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) (k : ℕ) :
    condStdCentralMoment μ m X k =
      fun ω ↦ condCentralMoment μ m X k ω / (√(Var[X; μ | m] ω)) ^ k := by rfl

@[simp, grind =]
theorem condStdCentralMoment_apply {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) (k : ℕ) (ω : Ω) :
    condStdCentralMoment μ m X k ω =
      condCentralMoment μ m X k ω / (√(Var[X; μ | m] ω)) ^ k := by rfl

/-- Scaling by a bounded predictable factor $c$ and adding a predictable integrable shift $b$
multiplies the $k$-th conditional central moment by $c^k$ a.e. -/
theorem condCentralMoment_mul_add_predictable {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) {c b X : Ω → ℝ} {B : ℝ} {k : ℕ}
    (hcm : AEStronglyMeasurable[m] c μ) (hcb : ∀ᵐ ω ∂μ, |c ω| ≤ B)
    (hbm : AEStronglyMeasurable[m] b μ) (hb : Integrable b μ)
    (hX : MemLp X (max k 1 : ℕ) μ) :
    condCentralMoment μ m (fun ω ↦ c ω * X ω + b ω) k =ᵐ[μ]
      fun ω ↦ c ω ^ k * condCentralMoment μ m X k ω := by
  have hX1 : Integrable X μ := (integrable_pow_of_memLp_max hX).1
  have hcX_int : Integrable (fun ω ↦ c ω * X ω) μ :=
    hX1.bdd_mul (c := B) (hcm.mono hm) (hcb.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
  have hres_lp : MemLp (fun ω ↦ X ω - μ[X | m] ω) (max k 1 : ℕ) μ :=
    hX.sub (hX.condExp (by norm_cast; omega))
  have hres_pow : Integrable (fun ω ↦ (X ω - μ[X | m] ω) ^ k) μ :=
    (integrable_pow_of_memLp_max hres_lp).2 k le_rfl
  have hck_res : Integrable (fun ω ↦ c ω ^ k * (X ω - μ[X | m] ω) ^ k) μ :=
    hres_pow.bdd_mul (c := (max B 0) ^ k) ((hcm.pow k).mono hm)
      (hcb.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hω.trans (le_max_left B 0)) k)
  have hcongr : μ[fun z ↦ ((c z * X z + b z) - μ[fun w ↦ c w * X w + b w | m] z) ^ k | m] =ᵐ[μ]
      μ[fun z ↦ c z ^ k * (X z - μ[X | m] z) ^ k | m] := by
    refine condExp_congr_ae ?_
    filter_upwards [condExp_add hcX_int hb m, condExp_of_aestronglyMeasurable' hm hbm hb,
      condExp_mul_of_aestronglyMeasurable_left hcm hcX_int hX1] with ω hadd hbω hcXω
    change ((c ω * X ω + b ω) - μ[(fun w ↦ c w * X w) + b | m] ω) ^ k = _
    rw [hadd, Pi.add_apply, hbω]
    change ((c ω * X ω + b ω) - (μ[c * X | m] ω + b ω)) ^ k = _
    rw [hcXω, Pi.mul_apply, ← mul_pow]; congr 1; ring
  rw [condCentralMoment_def]
  exact hcongr.trans (condExp_mul_of_aestronglyMeasurable_left (hcm.pow k) hck_res hres_pow)

/-- Scaling by a bounded predictable factor $c$ and adding a predictable integrable shift $b$
multiplies the conditional variance by $c^2$ a.e. -/
theorem condVar_mul_add_predictable {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) {c b X : Ω → ℝ} {B : ℝ}
    (hcm : AEStronglyMeasurable[m] c μ) (hcb : ∀ᵐ ω ∂μ, |c ω| ≤ B)
    (hbm : AEStronglyMeasurable[m] b μ) (hb : Integrable b μ) (hX : MemLp X 2 μ) :
    Var[fun ω ↦ c ω * X ω + b ω; μ | m] =ᵐ[μ] fun ω ↦ c ω ^ 2 * Var[X; μ | m] ω := by
  simpa only [condCentralMoment_two_eq_condVar] using
    condCentralMoment_mul_add_predictable (k := 2) hm hcm hcb hbm hb (by simpa using hX)

/-- Proposition `prop:o3inv`(i) (conditional shape invariance): positive bounded predictable
scaling and predictable additive shifts preserve every conditional standardized central moment
a.e. -/
theorem condStdCentralMoment_mul_add_predictable {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) {c b X : Ω → ℝ} {B : ℝ} {k : ℕ}
    (hcm : AEStronglyMeasurable[m] c μ) (hcb : ∀ᵐ ω ∂μ, |c ω| ≤ B)
    (hcpos : ∀ᵐ ω ∂μ, 0 < c ω) (hbm : AEStronglyMeasurable[m] b μ) (hb : Integrable b μ)
    (hX : MemLp X (max k 2 : ℕ) μ) :
    condStdCentralMoment μ m (fun ω ↦ c ω * X ω + b ω) k =ᵐ[μ]
      condStdCentralMoment μ m X k := by
  have hXk1 : MemLp X (max k 1 : ℕ) μ := hX.mono_exponent (by norm_cast; omega)
  have hX2 : MemLp X 2 μ := hX.mono_exponent (by norm_cast; omega)
  filter_upwards [condCentralMoment_mul_add_predictable hm hcm hcb hbm hb hXk1,
    condVar_mul_add_predictable hm hcm hcb hbm hb hX2, hcpos] with ω hnum hvar hcω
  simp only [condStdCentralMoment_apply]
  rw [hnum, hvar, Real.sqrt_mul (sq_nonneg (c ω)), Real.sqrt_sq hcω.le, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero k hcω.ne')]

/-- Vector-projection specialization of Proposition `prop:o3inv`(i) for `recoveryScaledInput`. -/
theorem condStdCentralMoment_proj_recoveryScaledInput {ι : Type*} [Fintype ι]
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {K : Ω → ℝ} {M : ℝ} (hKm : AEStronglyMeasurable[m] K μ) (hKb : ∀ᵐ ω ∂μ, |K ω| ≤ M)
    (hKlt : ∀ᵐ ω ∂μ, K ω < 1) {r : Ω → EuclideanSpace ℝ ι} (v : EuclideanSpace ℝ ι) {k : ℕ}
    (hr : MemLp r (max k 2 : ℕ) μ) :
    condStdCentralMoment μ m (fun ω ↦ @inner ℝ _ _ v (recoveryScaledInput K r ω)) k =ᵐ[μ]
      condStdCentralMoment μ m (fun ω ↦ @inner ℝ _ _ v (r ω)) k := by
  have hproj : MemLp (fun ω ↦ @inner ℝ _ _ v (r ω)) (max k 2 : ℕ) μ := by
    simpa [Function.comp_def] using (innerSL ℝ v).comp_memLp' hr
  have hcb : ∀ᵐ ω ∂μ, |1 - K ω| ≤ 1 + |M| := hKb.mono fun ω hω ↦
    (abs_sub 1 (K ω)).trans (by rw [abs_one]; exact add_le_add_right (hω.trans (le_abs_self M)) 1)
  simpa [recoveryScaledInput_apply, inner_smul_right] using
    condStdCentralMoment_mul_add_predictable (b := fun _ ↦ (0 : ℝ)) hm
      (aestronglyMeasurable_const.sub hKm) hcb (hKlt.mono fun _ h ↦ sub_pos.mpr h)
      aestronglyMeasurable_const (integrable_zero _ _ _) hproj

/-- Remark `rem:restoration` counterexample: a state-dependent (non-predictable) positive gain
$g(Z) \in (0, 1]$ depending on the current disturbance $Z$ strictly changes excess kurtosis. -/
theorem exists_stateDependent_gain_changes_excessKurtosis :
    ∃ (μ : Measure (Fin 5)) (Z : Fin 5 → ℝ) (g : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ (∫ ω, Z ω ∂μ = 0) ∧ (0 < centralMoment Z 2 μ) ∧
      (∀ z, 0 < g z ∧ g z ≤ 1) ∧ excessKurtosis Z μ = 19 / 5 ∧
      excessKurtosis (fun ω ↦ g (Z ω) * Z ω) μ = 2 ∧
      excessKurtosis (fun ω ↦ g (Z ω) * Z ω) μ ≠ excessKurtosis Z μ := by
  let w : Fin 5 → ℝ≥0∞ := ![1 / 20, 1 / 20, 16 / 20, 1 / 20, 1 / 20]
  have hw : ∑ i : Fin 5, w i = 1 := by
    simp only [Fin.sum_univ_five, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div, ← ENNReal.add_div]
    norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)
  let μ := finProb w
  let Z : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]
  let g : ℝ → ℝ := fun z ↦ if |z| ≤ 1 then 1 else 1 / 2
  have hint : ∀ f : Fin 5 → ℝ, ∫ i, f i ∂μ =
      (1 / 20 : ℝ) * f 0 + (1 / 20 : ℝ) * f 1 + (16 / 20 : ℝ) * f 2 +
      (1 / 20 : ℝ) * f 3 + (1 / 20 : ℝ) * f 4 := fun f ↦ by
    rw [integral_finProb hw f, Fin.sum_univ_five]; simp [w, ENNReal.toReal_div]
  have hZ0 : ∫ i, Z i ∂μ = 0 := by rw [hint]; norm_num [Z]
  have hZ2 : centralMoment Z 2 μ = 1 / 2 := by
    rw [centralMoment_of_mean_zero hZ0, hint]; norm_num [Z]
  have hZ4 : centralMoment Z 4 μ = 17 / 10 := by
    rw [centralMoment_of_mean_zero hZ0, hint]; norm_num [Z]
  have hY0 : ∫ i, g (Z i) * Z i ∂μ = 0 := by rw [hint]; norm_num [Z, g]
  have hY2 : centralMoment (fun i ↦ g (Z i) * Z i) 2 μ = 1 / 5 := by
    rw [centralMoment_of_mean_zero hY0, hint]; norm_num [Z, g]
  have hY4 : centralMoment (fun i ↦ g (Z i) * Z i) 4 μ = 1 / 5 := by
    rw [centralMoment_of_mean_zero hY0, hint]; norm_num [Z, g]
  refine ⟨μ, Z, g, isProbabilityMeasure_finProb hw, hZ0, by rw [hZ2]; norm_num,
    fun z ↦ by dsimp only [g]; split_ifs <;> norm_num,
    by rw [excessKurtosis_def, hZ4, hZ2]; norm_num,
    by rw [excessKurtosis_def, hY4, hY2]; norm_num,
    by rw [excessKurtosis_def, excessKurtosis_def, hY4, hY2, hZ4, hZ2]; norm_num⟩

end StandardizedMoments

/-! ### Section 2: Remark `rem:kurtosis` — Bernoulli-gated sparsity and excess kurtosis -/

section BernoulliGated

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integral_sq_sub_mean_sq_eq {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : MemLp X 4 μ) :
    Integrable (fun ω ↦ (X ω ^ 2 - ∫ z, X z ^ 2 ∂μ) ^ 2) μ ∧
      ∫ ω, (X ω ^ 2 - ∫ z, X z ^ 2 ∂μ) ^ 2 ∂μ =
        (∫ ω, X ω ^ 4 ∂μ) - (∫ ω, X ω ^ 2 ∂μ) ^ 2 := by
  have hint := (integrable_pow_of_memLp_max (n := 4) (by simpa using hX)).2
  have h4 : Integrable (fun ω ↦ X ω ^ 4) μ := hint 4 le_rfl
  have h2 : Integrable (fun ω ↦ X ω ^ 2) μ := hint 2 (by omega)
  set m₂ : ℝ := ∫ ω, X ω ^ 2 ∂μ
  have hsub : Integrable (fun ω ↦ X ω ^ 4 - (2 * m₂) * X ω ^ 2) μ :=
    h4.sub (h2.const_mul (2 * m₂))
  have hfun : (fun ω ↦ (X ω ^ 2 - m₂) ^ 2) =
      fun ω ↦ (X ω ^ 4 - (2 * m₂) * X ω ^ 2) + m₂ ^ 2 := by funext ω; ring
  refine ⟨hfun ▸ hsub.add (integrable_const _), ?_⟩
  rw [hfun, integral_add hsub (integrable_const _), integral_sub h4 (h2.const_mul (2 * m₂)),
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul, m₂]; ring

/-- Cauchy–Schwarz / $\mathrm{Var}(X^2) \ge 0$: for $X \in L^4(\mu)$ with $\mathbb{E}[X^2] > 0$,
$\mathbb{E}[X^4] / (\mathbb{E}[X^2])^2 \ge 1$. -/
theorem one_le_fourth_div_sq_second {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : MemLp X 4 μ) (hX2 : 0 < ∫ ω, X ω ^ 2 ∂μ) :
    1 ≤ (∫ ω, X ω ^ 4 ∂μ) / (∫ ω, X ω ^ 2 ∂μ) ^ 2 := by
  have hnn : 0 ≤ (∫ ω, X ω ^ 4 ∂μ) - (∫ ω, X ω ^ 2 ∂μ) ^ 2 := by
    rw [← (integral_sq_sub_mean_sq_eq hX).2]; exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [one_le_div (sq_pos_of_pos hX2)]; linarith

/-- Equality in `one_le_fourth_div_sq_second` holds iff $X^2$ is a.e. constant. -/
theorem fourth_div_sq_second_eq_one_iff {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : MemLp X 4 μ) (hX2 : 0 < ∫ ω, X ω ^ 2 ∂μ) :
    (∫ ω, X ω ^ 4 ∂μ) / (∫ ω, X ω ^ 2 ∂μ) ^ 2 = 1 ↔
      (fun ω ↦ X ω ^ 2) =ᵐ[μ] fun _ ↦ ∫ z, X z ^ 2 ∂μ := by
  obtain ⟨hsq_int, hvar_eq⟩ := integral_sq_sub_mean_sq_eq hX
  rw [div_eq_one_iff_eq (sq_pos_of_pos hX2).ne', ← sub_eq_zero, ← hvar_eq,
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int]
  constructor <;> intro h <;> filter_upwards [h] with ω hω
  · simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hω; exact hω
  · simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero]; exact hω

/-- Remark `rem:kurtosis`: for an independent $\{0, 1\}$-valued Bernoulli($p$) gate $B$ with
$\mathbb{E}[B] = p > 0$ and centered $J \in L^4(\mu)$ with $\mathbb{E}[J^2] > 0$,
$\kappa_{BJ} = m / p - 3$ where $m = \mathbb{E}[J^4] / (\mathbb{E}[J^2])^2 \ge 1$. -/
theorem excessKurtosis_bernoulliGated {B J : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ} (hIndep : IndepFun B J μ) (hBm : AEStronglyMeasurable B μ)
    (hB01 : ∀ᵐ ω ∂μ, B ω = 0 ∨ B ω = 1) (hBp : ∫ ω, B ω ∂μ = p) (hp : 0 < p)
    (hJ : MemLp J 4 μ) (hJ0 : ∫ ω, J ω ∂μ = 0) (hJ2 : 0 < ∫ ω, J ω ^ 2 ∂μ) :
    excessKurtosis (B * J) μ =
        ((∫ ω, J ω ^ 4 ∂μ) / (∫ ω, J ω ^ 2 ∂μ) ^ 2) / p - 3 ∧
      1 ≤ (∫ ω, J ω ^ 4 ∂μ) / (∫ ω, J ω ^ 2 ∂μ) ^ 2 := by
  have hBpow : ∀ k : ℕ, 1 ≤ k → ∫ ω, B ω ^ k ∂μ = p := fun k hk ↦ by
    rw [← hBp]; refine integral_congr_ae (hB01.mono fun ω hω ↦ ?_)
    rcases hω with h0 | h1
    · dsimp only; rw [h0, zero_pow (by omega)]
    · dsimp only; rw [h1, one_pow]
  have hmean : ∫ ω, (B * J) ω ∂μ = 0 := by
    rw [hIndep.integral_mul_eq_mul_integral hBm hJ.aestronglyMeasurable, hJ0, mul_zero]
  have hmom : ∀ k : ℕ, 1 ≤ k → centralMoment (B * J) k μ = p * ∫ ω, J ω ^ k ∂μ := fun k hk ↦ by
    rw [centralMoment_of_mean_zero hmean]
    have hmul := (indepFun_pow hIndep k k).integral_mul_eq_mul_integral
      (hBm.pow k) (hJ.aestronglyMeasurable.pow k)
    have hfun : (fun ω ↦ (B * J) ω ^ k) = (fun ω ↦ B ω ^ k) * (fun ω ↦ J ω ^ k) := by
      funext ω; simp [mul_pow]
    rw [hfun, hmul, hBpow k hk]
  refine ⟨?_, one_le_fourth_div_sq_second hJ hJ2⟩
  rw [excessKurtosis_def, hmom 4 (by omega), hmom 2 (by omega)]
  have hp' : p ≠ 0 := hp.ne'
  have hJ2' : ∫ ω, J ω ^ 2 ∂μ ≠ 0 := hJ2.ne'
  field_simp [hp', hJ2']

/-- For fixed $m > 0$, $p \mapsto m / p - 3$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_bernoulliGated_excessKurtosis {m : ℝ} (hm : 0 < m) :
    StrictAntiOn (fun p : ℝ ↦ m / p - 3) (Set.Ioi 0) :=
  fun _ hp₁ _ _ hlt ↦ sub_lt_sub_right (div_lt_div_of_pos_left hm hp₁ hlt) 3

/-- Bounded Rademacher jumps ($m = 1$) satisfy $1 / p - 3 \to +\infty$ as $p \downarrow 0$. -/
theorem tendsto_bernoulliGated_rademacher_excessKurtosis :
    Tendsto (fun p : ℝ ↦ 1 / p - 3) (𝓝[>] 0) atTop := by
  simpa [one_div, sub_eq_add_neg] using
    tendsto_inv_nhdsGT_zero.atTop_add (tendsto_const_nhds (x := (-3 : ℝ)))

/-- Remark `rem:kurtosis`: bounded jumps ($|J| = 1$) under an independent Bernoulli($p$) gate
produce arbitrarily large positive excess kurtosis as $p \downarrow 0$. -/
theorem exists_bounded_jump_bernoulliGated_excessKurtosis_gt (M : ℝ) :
    ∃ (p : ℝ), p ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∃ (μ : Measure (Fin 2 × Fin 2)) (B J : Fin 2 × Fin 2 → ℝ),
        IsProbabilityMeasure μ ∧ IndepFun B J μ ∧
        (∀ ω, B ω = 0 ∨ B ω = 1) ∧ (∫ ω, B ω ∂μ = p) ∧
        (∀ ω, |J ω| = 1) ∧ (∫ ω, J ω ∂μ = 0) ∧
        excessKurtosis (B * J) μ = 1 / p - 3 ∧ M < excessKurtosis (B * J) μ := by
  let p : ℝ := 1 / (max M 0 + 4)
  have hden : 0 < max M 0 + 4 := by linarith [le_max_right M 0]
  have hp_pos : 0 < p := one_div_pos.mpr hden
  have hp_le : p ≤ 1 := (div_le_one hden).mpr (by linarith [le_max_right M 0])
  have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
  let wB : Fin 2 → ℝ≥0∞ := ![ENNReal.ofReal (1 - p), ENNReal.ofReal p]
  let wJ : Fin 2 → ℝ≥0∞ := ![1 / 2, 1 / 2]
  have hwB : ∑ i : Fin 2, wB i = 1 := by
    simp only [Fin.sum_univ_two, wB, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ENNReal.ofReal_add h1mp_nn hp_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  have hwJ : ∑ i : Fin 2, wJ i = 1 := by
    simp only [Fin.sum_univ_two, wJ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)
  have := isProbabilityMeasure_finProb hwB
  have := isProbabilityMeasure_finProb hwJ
  let B : Fin 2 × Fin 2 → ℝ := fun ω ↦ (![0, 1] : Fin 2 → ℝ) ω.1
  let J : Fin 2 × Fin 2 → ℝ := fun ω ↦ (![-1, 1] : Fin 2 → ℝ) ω.2
  let μ := (finProb wB).prod (finProb wJ)
  have hI : IndepFun B J μ :=
    indepFun_prod (measurable_of_finite (![0, 1] : Fin 2 → ℝ))
      (measurable_of_finite (![-1, 1] : Fin 2 → ℝ))
  have hB01 : ∀ ω, B ω = 0 ∨ B ω = 1 := fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [B]
  have hJabs : ∀ ω, |J ω| = 1 := fun ⟨_, j⟩ ↦ by fin_cases j <;> simp [J]
  have hBp : ∫ ω, B ω ∂μ = p := by
    rw [integral_prod _ Integrable.of_finite]
    simp only [B, integral_const, probReal_univ, one_smul]
    rw [integral_finProb hwB]
    simp [Fin.sum_univ_two, wB, ENNReal.toReal_ofReal h1mp_nn, ENNReal.toReal_ofReal hp_pos.le]
  have hJ0 : ∫ ω, J ω ∂μ = 0 := by
    rw [integral_prod _ Integrable.of_finite]
    have hinner : ∫ y, (![-1, 1] : Fin 2 → ℝ) y ∂finProb wJ = 0 := by
      rw [integral_finProb hwJ]; simp [Fin.sum_univ_two, wJ]
    simp [J, hinner]
  have hJpow : ∀ k : ℕ, ∫ ω, J ω ^ (2 * k) ∂μ = 1 := fun k ↦ by
    have h1 : ∀ ω, J ω ^ (2 * k) = 1 := fun ω ↦ by
      rw [pow_mul, ← sq_abs, hJabs ω, one_pow, one_pow]
    simp [h1]
  have hJ2 : ∫ ω, J ω ^ 2 ∂μ = 1 := hJpow 1
  have hJ4 : ∫ ω, J ω ^ 4 ∂μ = 1 := hJpow 2
  have hJ_lp : MemLp J 4 μ := (memLp_top_of_bound (measurable_of_finite J).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, hJabs ω])).mono_exponent le_top
  have hkurt_eq : excessKurtosis (B * J) μ = 1 / p - 3 := by
    have h := (excessKurtosis_bernoulliGated hI (measurable_of_finite B).aestronglyMeasurable
      (Eventually.of_forall hB01) hBp hp_pos hJ_lp hJ0 (by linarith)).1
    rw [h, hJ4, hJ2]; norm_num
  refine ⟨p, ⟨hp_pos, hp_le⟩, μ, B, J, inferInstance, hI, hB01, hBp, hJabs, hJ0, hkurt_eq, ?_⟩
  rw [hkurt_eq, show 1 / p = max M 0 + 4 by simp [p]]; linarith [le_max_left M 0]

/-- Cross-regime standing condition for Bernoulli-thinned channels. -/
theorem bernoulliGated_crossRegime_iff (m_b p_b m_I p_I : ℝ) :
    m_b / p_b - 3 ≤ m_I / p_I - 3 ↔ m_b / p_b ≤ m_I / p_I :=
  sub_le_sub_iff_right 3

/-- Arrival-rate ordering $p_I < p_b$ alone does not imply $m_b / p_b \le m_I / p_I$. -/
theorem exists_bernoulliGated_arrivalRate_not_sufficient :
    ∃ m_b p_b m_I p_I : ℝ,
      1 ≤ m_b ∧ 1 ≤ m_I ∧ p_I ∈ Set.Ioc (0 : ℝ) 1 ∧ p_b ∈ Set.Ioc (0 : ℝ) 1 ∧
      p_I < p_b ∧ m_I / p_I < m_b / p_b :=
  ⟨4, 1 / 2, 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

end BernoulliGated

/-! ### Section 3: Lemma `lem:kurtshare` — Kurtosis share identity -/

section KurtosisShare

/-- Disturbance variance share
$w = (1 - \lambda)^2 \sigma_Z^2 / ((1 - \lambda)^2 \sigma_Z^2 + \lambda^2 \sigma_N^2)$. -/
noncomputable def kurtosisWeight (lam varZ varN : ℝ) : ℝ :=
  ((1 - lam) ^ 2 * varZ) / ((1 - lam) ^ 2 * varZ + lam ^ 2 * varN)

theorem kurtosisWeight_def (lam varZ varN : ℝ) :
    kurtosisWeight lam varZ varN =
      ((1 - lam) ^ 2 * varZ) / ((1 - lam) ^ 2 * varZ + lam ^ 2 * varN) := by rfl

private lemma kurtosisWeight_denom_pos (lam : ℝ) {varZ varN : ℝ}
    (hZ : 0 < varZ) (hN : 0 < varN) :
    0 < (1 - lam) ^ 2 * varZ + lam ^ 2 * varN := by
  by_cases h : lam = 0
  · subst h; simp [hZ]
  · nlinarith [sq_nonneg (1 - lam), sq_pos_of_ne_zero h]

@[simp]
theorem kurtosisWeight_zero {varZ : ℝ} (hZ : varZ ≠ 0) (varN : ℝ) :
    kurtosisWeight 0 varZ varN = 1 := by simp [kurtosisWeight_def, hZ]

@[simp]
theorem kurtosisWeight_one (varZ varN : ℝ) :
    kurtosisWeight 1 varZ varN = 0 := by simp [kurtosisWeight_def]

theorem one_sub_kurtosisWeight (lam : ℝ) {varZ varN : ℝ}
    (hd : (1 - lam) ^ 2 * varZ + lam ^ 2 * varN ≠ 0) :
    1 - kurtosisWeight lam varZ varN =
      (lam ^ 2 * varN) / ((1 - lam) ^ 2 * varZ + lam ^ 2 * varN) := by
  rw [kurtosisWeight_def]; field_simp [hd]; ring

theorem kurtosisWeight_nonneg (lam : ℝ) {varZ varN : ℝ} (hZ : 0 < varZ) (hN : 0 < varN) :
    0 ≤ kurtosisWeight lam varZ varN :=
  div_nonneg (mul_nonneg (sq_nonneg _) hZ.le) (kurtosisWeight_denom_pos lam hZ hN).le

theorem kurtosisWeight_le_one (lam : ℝ) {varZ varN : ℝ} (hZ : 0 < varZ) (hN : 0 < varN) :
    kurtosisWeight lam varZ varN ≤ 1 := by
  rw [kurtosisWeight_def, div_le_one (kurtosisWeight_denom_pos lam hZ hN)]
  nlinarith [sq_nonneg lam]

theorem kurtosisWeight_pos {lam varZ varN : ℝ} (hlam : lam ≠ 1) (hZ : 0 < varZ) (hN : 0 < varN) :
    0 < kurtosisWeight lam varZ varN :=
  div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hlam.symm)) hZ)
    (kurtosisWeight_denom_pos lam hZ hN)

theorem kurtosisWeight_lt_one {lam varZ varN : ℝ} (hlam : lam ≠ 0)
    (hZ : 0 < varZ) (hN : 0 < varN) :
    kurtosisWeight lam varZ varN < 1 := by
  rw [kurtosisWeight_def, div_lt_one (kurtosisWeight_denom_pos lam hZ hN)]
  nlinarith [sq_pos_of_ne_zero hlam]

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_pow_mul_pow_four {Z N : Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hZ : MemLp Z 4 μ) (hN : MemLp N 4 μ) {j k : ℕ} (hjk : j + k = 4) :
    Integrable (fun ω ↦ Z ω ^ j * N ω ^ k) μ := by
  have hZ4 := (integrable_pow_of_memLp_max (n := 4) (by simpa using hZ)).2 4 le_rfl
  have hN4 := (integrable_pow_of_memLp_max (n := 4) (by simpa using hN)).2 4 le_rfl
  refine (hZ4.add hN4).mono' ((hZ.aestronglyMeasurable.pow j).mul (hN.aestronglyMeasurable.pow k))
    (Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, Pi.add_apply]
  have hle : |Z ω| ^ j * |N ω| ^ k ≤ (max |Z ω| |N ω|) ^ 4 := by
    rw [← hjk, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) j)
      (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) k) (by positivity) (by positivity)
  have hmax : (max |Z ω| |N ω|) ^ 4 ≤ Z ω ^ 4 + N ω ^ 4 := by
    rcases le_total |Z ω| |N ω| with h | h
    · rw [max_eq_right h, ← abs_pow, abs_of_nonneg (by positivity)]
      linarith [show (0 : ℝ) ≤ Z ω ^ 4 by positivity]
    · rw [max_eq_left h, ← abs_pow, abs_of_nonneg (by positivity)]
      linarith [show (0 : ℝ) ≤ N ω ^ 4 by positivity]
  exact hle.trans hmax

/-- Variance of a linear mixture $R = (1 - \lambda) Z + \lambda N$ of independent random
variables: $\mathrm{Var}(R) = (1 - \lambda)^2 \mathrm{Var}(Z) + \lambda^2 \mathrm{Var}(N)$. -/
theorem variance_withinStep_scalar {Z N : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hIndep : IndepFun Z N μ) (hZ : MemLp Z 2 μ) (hN : MemLp N 2 μ) (lam : ℝ) :
    Var[fun ω ↦ (1 - lam) * Z ω + lam * N ω; μ] =
      (1 - lam) ^ 2 * Var[Z; μ] + lam ^ 2 * Var[N; μ] := by
  have h1 := hZ.const_mul (1 - lam); have h2 := hN.const_mul lam
  have hI := indepFun_const_mul hIndep (1 - lam) lam
  change Var[(fun ω ↦ (1 - lam) * Z ω) + (fun ω ↦ lam * N ω); μ] = _
  rw [variance_add h1 h2, hI.covariance_eq_zero h1 h2, mul_zero, add_zero,
    variance_const_mul, variance_const_mul]

theorem variance_withinStep_scalar_pos {Z N : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hIndep : IndepFun Z N μ) (hZ : MemLp Z 2 μ) (hN : MemLp N 2 μ)
    (hVarZ : 0 < Var[Z; μ]) (hVarN : 0 < Var[N; μ]) (lam : ℝ) :
    0 < Var[fun ω ↦ (1 - lam) * Z ω + lam * N ω; μ] := by
  rw [variance_withinStep_scalar hIndep hZ hN lam]
  exact kurtosisWeight_denom_pos lam hVarZ hVarN

/-- Fourth-cumulant additivity for independent centered $Z, N \in L^4(\mu)$. -/
theorem fourth_cumulant_withinStep_scalar {Z N : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hIndep : IndepFun Z N μ) (hZ : MemLp Z 4 μ) (hN : MemLp N 4 μ)
    (hZ0 : ∫ ω, Z ω ∂μ = 0) (hN0 : ∫ ω, N ω ∂μ = 0)
    (hVarZ : 0 < Var[Z; μ]) (hVarN : 0 < Var[N; μ]) (lam : ℝ) :
    let R : Ω → ℝ := fun ω ↦ (1 - lam) * Z ω + lam * N ω
    centralMoment R 4 μ - 3 * Var[R; μ] ^ 2 =
      (1 - lam) ^ 4 * (excessKurtosis Z μ * Var[Z; μ] ^ 2) +
        lam ^ 4 * (excessKurtosis N μ * Var[N; μ] ^ 2) := by
  intro R
  have hZ2Lp : MemLp Z 2 μ := hZ.mono_exponent (by norm_num)
  have hN2Lp : MemLp N 2 μ := hN.mono_exponent (by norm_num)
  have hZint := integrable_pow_of_memLp_max (n := 4) (by simpa using hZ)
  have hNint := integrable_pow_of_memLp_max (n := 4) (by simpa using hN)
  have hR0 : ∫ ω, R ω ∂μ = 0 := by
    simp only [R]
    rw [integral_add (hZint.1.const_mul _) (hNint.1.const_mul _),
      integral_const_mul, integral_const_mul, hZ0, hN0]; ring
  have hZ_var : ∫ ω, Z ω ^ 2 ∂μ = Var[Z; μ] := by
    rw [← centralMoment_of_mean_zero hZ0,
      centralMoment_two_eq_variance hZ.aestronglyMeasurable.aemeasurable]
  have hN_var : ∫ ω, N ω ^ 2 ∂μ = Var[N; μ] := by
    rw [← centralMoment_of_mean_zero hN0,
      centralMoment_two_eq_variance hN.aestronglyMeasurable.aemeasurable]
  have hI31 : ∫ ω, Z ω ^ 3 * N ω ∂μ = 0 := by
    have h := (indepFun_pow hIndep 3 1).integral_mul_eq_mul_integral
      (hZ.aestronglyMeasurable.pow 3) (hN.aestronglyMeasurable.pow 1)
    simpa [pow_one, hN0] using h
  have hI22 : ∫ ω, Z ω ^ 2 * N ω ^ 2 ∂μ = Var[Z; μ] * Var[N; μ] := by
    have h := (indepFun_pow hIndep 2 2).integral_mul_eq_mul_integral
      (hZ.aestronglyMeasurable.pow 2) (hN.aestronglyMeasurable.pow 2)
    simpa [hZ_var, hN_var] using h
  have hI13 : ∫ ω, Z ω * N ω ^ 3 ∂μ = 0 := by
    have h := (indepFun_pow hIndep 1 3).integral_mul_eq_mul_integral
      (hZ.aestronglyMeasurable.pow 1) (hN.aestronglyMeasurable.pow 3)
    simpa [pow_one, hZ0] using h
  have h31_base : Integrable (fun ω ↦ Z ω ^ 3 * N ω) μ := by
    simpa [pow_one] using integrable_pow_mul_pow_four hZ hN (j := 3) (k := 1) rfl
  have h13_base : Integrable (fun ω ↦ Z ω * N ω ^ 3) μ := by
    simpa [pow_one] using integrable_pow_mul_pow_four hZ hN (j := 1) (k := 3) rfl
  have h40 := (hZint.2 4 le_rfl).const_mul ((1 - lam) ^ 4)
  have h31 := h31_base.const_mul (4 * (1 - lam) ^ 3 * lam)
  have h22 := (integrable_pow_mul_pow_four hZ hN (j := 2) (k := 2) rfl).const_mul
    (6 * (1 - lam) ^ 2 * lam ^ 2)
  have h13 := h13_base.const_mul (4 * (1 - lam) * lam ^ 3)
  have h04 := (hNint.2 4 le_rfl).const_mul (lam ^ 4)
  have hR4 : centralMoment R 4 μ =
      (1 - lam) ^ 4 * centralMoment Z 4 μ +
      6 * (1 - lam) ^ 2 * lam ^ 2 * Var[Z; μ] * Var[N; μ] +
      lam ^ 4 * centralMoment N 4 μ := by
    rw [centralMoment_of_mean_zero hR0]
    let f40 : Ω → ℝ := fun ω ↦ (1 - lam) ^ 4 * Z ω ^ 4
    let f31 : Ω → ℝ := fun ω ↦ 4 * (1 - lam) ^ 3 * lam * (Z ω ^ 3 * N ω)
    let f22 : Ω → ℝ := fun ω ↦ 6 * (1 - lam) ^ 2 * lam ^ 2 * (Z ω ^ 2 * N ω ^ 2)
    let f13 : Ω → ℝ := fun ω ↦ 4 * (1 - lam) * lam ^ 3 * (Z ω * N ω ^ 3)
    let f04 : Ω → ℝ := fun ω ↦ lam ^ 4 * N ω ^ 4
    have hI : ∫ ω, R ω ^ 4 ∂μ = (∫ ω, f40 ω ∂μ) + (∫ ω, f31 ω ∂μ) + (∫ ω, f22 ω ∂μ) +
        (∫ ω, f13 ω ∂μ) + ∫ ω, f04 ω ∂μ := by
      calc ∫ ω, R ω ^ 4 ∂μ
          = ∫ ω, ((f40 + f31 + f22 + f13) ω + f04 ω) ∂μ := by
              congr 1; funext ω; simp only [R, f40, f31, f22, f13, f04, Pi.add_apply]; ring
        _ = (∫ ω, ((f40 + f31 + f22) ω + f13 ω) ∂μ) + ∫ ω, f04 ω ∂μ :=
              integral_add (((h40.add h31).add h22).add h13) h04
        _ = (∫ ω, ((f40 + f31) ω + f22 ω) ∂μ) + (∫ ω, f13 ω ∂μ) + ∫ ω, f04 ω ∂μ := by
              rw [integral_add ((h40.add h31).add h22) h13]; rfl
        _ = (∫ ω, (f40 ω + f31 ω) ∂μ) + (∫ ω, f22 ω ∂μ) + (∫ ω, f13 ω ∂μ) + ∫ ω, f04 ω ∂μ := by
              rw [integral_add (h40.add h31) h22]; rfl
        _ = _ := by rw [integral_add h40 h31]
    rw [hI]
    simp only [f40, f31, f22, f13, f04, integral_const_mul, ← centralMoment_of_mean_zero hZ0 4,
      ← centralMoment_of_mean_zero hN0 4, hI31, hI22, hI13]; ring
  have hZk : excessKurtosis Z μ * Var[Z; μ] ^ 2 = centralMoment Z 4 μ - 3 * Var[Z; μ] ^ 2 := by
    rw [excessKurtosis_def, centralMoment_two_eq_variance hZ.aestronglyMeasurable.aemeasurable]
    have hne := hVarZ.ne'; field_simp [hne]
  have hNk : excessKurtosis N μ * Var[N; μ] ^ 2 = centralMoment N 4 μ - 3 * Var[N; μ] ^ 2 := by
    rw [excessKurtosis_def, centralMoment_two_eq_variance hN.aestronglyMeasurable.aemeasurable]
    have hne := hVarN.ne'; field_simp [hne]
  rw [hR4, variance_withinStep_scalar hIndep hZ2Lp hN2Lp lam, hZk, hNk]; ring

/-- Lemma `lem:kurtshare` (Kurtosis share identity): for independent centered $Z, N \in L^4(\mu)$
with positive variances and $R = (1 - \lambda) Z + \lambda N$,
$\kappa_R = w^2 \kappa_Z + (1 - w)^2 \kappa_N$. -/
theorem kurtosis_share_identity {Z N : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hIndep : IndepFun Z N μ) (hZ : MemLp Z 4 μ) (hN : MemLp N 4 μ)
    (hZ0 : ∫ ω, Z ω ∂μ = 0) (hN0 : ∫ ω, N ω ∂μ = 0)
    (hVarZ : 0 < Var[Z; μ]) (hVarN : 0 < Var[N; μ]) (lam : ℝ) :
    let w : ℝ := kurtosisWeight lam Var[Z; μ] Var[N; μ]
    excessKurtosis (fun ω ↦ (1 - lam) * Z ω + lam * N ω) μ =
      w ^ 2 * excessKurtosis Z μ + (1 - w) ^ 2 * excessKurtosis N μ := by
  intro w
  set R : Ω → ℝ := fun ω ↦ (1 - lam) * Z ω + lam * N ω
  have hZ2Lp : MemLp Z 2 μ := hZ.mono_exponent (by norm_num)
  have hN2Lp : MemLp N 2 μ := hN.mono_exponent (by norm_num)
  have hR_var := variance_withinStep_scalar hIndep hZ2Lp hN2Lp lam
  have hR_pos := variance_withinStep_scalar_pos hIndep hZ2Lp hN2Lp hVarZ hVarN lam
  have hR_aem : AEMeasurable R μ :=
    ((hZ.aestronglyMeasurable.const_mul (1 - lam)).add
      (hN.aestronglyMeasurable.const_mul lam)).aemeasurable
  have hne : (1 - lam) ^ 2 * Var[Z; μ] + lam ^ 2 * Var[N; μ] ≠ 0 := by
    rw [← hR_var]; exact hR_pos.ne'
  rw [excessKurtosis_def, centralMoment_two_eq_variance hR_aem]
  have hsub : centralMoment R 4 μ / Var[R; μ] ^ 2 - 3 =
      (centralMoment R 4 μ - 3 * Var[R; μ] ^ 2) / Var[R; μ] ^ 2 := by
    have hneR : Var[R; μ] ≠ 0 := hR_pos.ne'
    field_simp [hneR]
  rw [hsub, fourth_cumulant_withinStep_scalar hIndep hZ hN hZ0 hN0 hVarZ hVarN lam,
    show 1 - w = (lam ^ 2 * Var[N; μ]) / ((1 - lam) ^ 2 * Var[Z; μ] + lam ^ 2 * Var[N; μ]) from
      one_sub_kurtosisWeight lam hne,
    show w = ((1 - lam) ^ 2 * Var[Z; μ]) / ((1 - lam) ^ 2 * Var[Z; μ] + lam ^ 2 * Var[N; μ]) from
      kurtosisWeight_def lam Var[Z; μ] Var[N; μ], hR_var]
  field_simp [hne]

/-- Unweighted sum specialization of Lemma `lem:kurtshare` (for regime (C)). -/
theorem kurtosis_share_add {Z N : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hIndep : IndepFun Z N μ) (hZ : MemLp Z 4 μ) (hN : MemLp N 4 μ)
    (hZ0 : ∫ ω, Z ω ∂μ = 0) (hN0 : ∫ ω, N ω ∂μ = 0)
    (hVarZ : 0 < Var[Z; μ]) (hVarN : 0 < Var[N; μ]) :
    let wZ : ℝ := Var[Z; μ] / (Var[Z; μ] + Var[N; μ])
    let wN : ℝ := Var[N; μ] / (Var[Z; μ] + Var[N; μ])
    excessKurtosis (Z + N) μ =
        wZ ^ 2 * excessKurtosis Z μ + wN ^ 2 * excessKurtosis N μ ∧
      wZ + wN = 1 := by
  intro wZ wN
  have hsum : (Var[Z; μ] + Var[N; μ]) ≠ 0 := (add_pos hVarZ hVarN).ne'
  have hhalf_int : Integrable (fun ω ↦ (1 - (1 / 2 : ℝ)) * Z ω + (1 / 2 : ℝ) * N ω) μ :=
    ((integrable_pow_of_memLp_max (n := 4) (by simpa using hZ)).1.const_mul _).add
      ((integrable_pow_of_memLp_max (n := 4) (by simpa using hN)).1.const_mul _)
  have hscale : Z + N = fun ω ↦ 2 * ((1 - (1 / 2 : ℝ)) * Z ω + (1 / 2 : ℝ) * N ω) + 0 := by
    funext ω; simp only [Pi.add_apply]; ring
  have hw_eq : kurtosisWeight (1 / 2) Var[Z; μ] Var[N; μ] = wZ := by
    rw [kurtosisWeight_def]; simp only [wZ]; field_simp [hsum]; ring
  have h1mw : 1 - wZ = wN := by simp only [wZ, wN]; field_simp [hsum]; ring
  refine ⟨?_, by linarith⟩
  rw [hscale, excessKurtosis_const_mul_add_const hhalf_int (by norm_num : (2 : ℝ) ≠ 0) 0,
    kurtosis_share_identity hIndep hZ hN hZ0 hN0 hVarZ hVarN (1 / 2), hw_eq, h1mw]

end KurtosisShare

/-! ### Section 4: Proposition `prop:o2o3` — Disturbance-conditioned moment comparisons -/

section PropO2O3

private lemma integral_attenuated_affine_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V K : Ω → ℝ} (a b : ℝ)
    (hV : Integrable V μ) (hKm : AEStronglyMeasurable K μ)
    (hK01 : ∀ᵐ ω ∂μ, 0 ≤ K ω ∧ K ω ≤ 1) :
    Integrable (fun ω ↦ (1 - K ω) ^ 2 * (a * V ω + b)) μ ∧
    Integrable (fun ω ↦ (1 - (1 - K ω) ^ 2) * (a * V ω + b)) μ ∧
    ∫ ω, (1 - K ω) ^ 2 * (a * V ω + b) ∂μ =
      (a * ∫ ω, V ω ∂μ + b) - ∫ ω, (1 - (1 - K ω) ^ 2) * (a * V ω + b) ∂μ := by
  have hbase : Integrable (fun ω ↦ a * V ω + b) μ := (hV.const_mul a).add (integrable_const b)
  have hH : Integrable (fun ω ↦ (1 - K ω) ^ 2 * (a * V ω + b)) μ :=
    hbase.bdd_mul (c := 1) ((aestronglyMeasurable_const.sub hKm).pow 2)
      (hK01.mono fun ω ⟨h0, h1⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith)
  have hrem : Integrable (fun ω ↦ (1 - (1 - K ω) ^ 2) * (a * V ω + b)) μ := by
    have hEq : (fun ω ↦ (1 - (1 - K ω) ^ 2) * (a * V ω + b)) =
        fun ω ↦ (a * V ω + b) - (1 - K ω) ^ 2 * (a * V ω + b) := by funext ω; ring
    rw [hEq]; exact hbase.sub hH
  refine ⟨hH, hrem, ?_⟩
  have hsum : ∫ ω, (a * V ω + b) ∂μ =
      (∫ ω, (1 - K ω) ^ 2 * (a * V ω + b) ∂μ) +
        ∫ ω, (1 - (1 - K ω) ^ 2) * (a * V ω + b) ∂μ := by
    rw [← integral_add hH hrem]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
  have hlin : ∫ ω, (a * V ω + b) ∂μ = a * (∫ ω, V ω ∂μ) + b := by
    rw [integral_add (hV.const_mul a) (integrable_const b), integral_const_mul, integral_const]
    simp
  linarith

/-- Proposition `prop:o2o3`(i) (self-twin identity): with correction absent ($K = 0$,
$\lambda = 0$), the innovation coincides identically with its unstabilized twin. -/
theorem uncorrected_twin_coincide {E Ω : Type*} [AddCommMonoid E] [Module ℝ E]
    (ζ ν : Ω → E) :
    recoveryScaledInput 0 (withinStepMixedInput 0 ζ ν) = ζ := by
  rw [withinStepMixedInput_zero, recoveryScaledInput_zero]

private lemma memLp_withinStepMixedInput {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (lam : ℝ) {ζ ν : Ω → EuclideanSpace ℝ ι}
    (hζ : MemLp ζ 2 μ) (hν : MemLp ν 2 μ) :
    MemLp (withinStepMixedInput lam ζ ν) 2 μ := by
  have hEq : withinStepMixedInput lam ζ ν = (1 - lam) • ζ + lam • ν := by
    funext ω; simp [withinStepMixedInput_apply]
  rw [hEq]
  exact (hζ.const_smul _).add (hν.const_smul _)

/-- Proposition `prop:o2o3`(i) (impulsive trace-variance additivity): in regime (C), conditional
orthogonality adds the conditional covariance traces of external and body channels a.e. -/
theorem trace_condCovMatrix_add_of_orthog {Ω ι : Type*} [Fintype ι]
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {ζ_e ζ_b : Ω → EuclideanSpace ℝ ι} (hζe : MemLp ζ_e 2 μ) (hζb : MemLp ζ_b 2 μ)
    (horth : condCovMatrix μ m ζ_e ζ_b =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ,
      (condCovMatrix μ m (ζ_e + ζ_b) (ζ_e + ζ_b) ω).trace =
        (condCovMatrix μ m ζ_e ζ_e ω).trace + (condCovMatrix μ m ζ_b ζ_b ω).trace := by
  have hmixLp := memLp_withinStepMixedInput (1 / 2 : ℝ) hζe hζb
  have hEq : recoveryScaledInput (fun _ ↦ (-1 : ℝ)) (withinStepMixedInput (1 / 2 : ℝ) ζ_e ζ_b) =
      ζ_e + ζ_b := by
    funext ω; simp only [recoveryScaledInput_apply, withinStepMixedInput_apply, Pi.add_apply]
    rw [smul_add, smul_smul, smul_smul]; norm_num
  filter_upwards [trace_condCovMatrix_recoveryScaledInput hm (K := fun _ ↦ (-1 : ℝ)) (M := 1)
    aestronglyMeasurable_const (fun _ ↦ by norm_num) hmixLp,
    trace_condCovMatrix_withinStepMixedInput hm (1 / 2 : ℝ) hζe hζb horth] with ω hrec hmix
  rw [hEq] at hrec; rw [hrec, hmix]; ring

/-- Proposition `prop:o2o3`(i): under conditional orthogonality in both windows, the regime-(C)
event-minus-quiet trace-variance increment equals the sum of external and body increments. -/
theorem impulsive_variance_contrast_eq_sum {Ω_e Ω_q ι : Type*} [Fintype ι]
    {m_e m₀e : MeasurableSpace Ω_e} {m_q m₀q : MeasurableSpace Ω_q}
    {μ_e : Measure[m₀e] Ω_e} {μ_q : Measure[m₀q] Ω_q}
    [IsFiniteMeasure μ_e] [IsFiniteMeasure μ_q] (hm_e : m_e ≤ m₀e) (hm_q : m_q ≤ m₀q)
    {ζ_ee ζ_be : Ω_e → EuclideanSpace ℝ ι} {ζ_eq ζ_bq : Ω_q → EuclideanSpace ℝ ι}
    (hζee : MemLp ζ_ee 2 μ_e) (hζbe : MemLp ζ_be 2 μ_e)
    (horth_e : condCovMatrix μ_e m_e ζ_ee ζ_be =ᵐ[μ_e] 0)
    (hζeq : MemLp ζ_eq 2 μ_q) (hζbq : MemLp ζ_bq 2 μ_q)
    (horth_q : condCovMatrix μ_q m_q ζ_eq ζ_bq =ᵐ[μ_q] 0)
    (hie_e : Integrable (fun ω ↦ (condCovMatrix μ_e m_e ζ_ee ζ_ee ω).trace) μ_e)
    (hib_e : Integrable (fun ω ↦ (condCovMatrix μ_e m_e ζ_be ζ_be ω).trace) μ_e)
    (hie_q : Integrable (fun ω ↦ (condCovMatrix μ_q m_q ζ_eq ζ_eq ω).trace) μ_q)
    (hib_q : Integrable (fun ω ↦ (condCovMatrix μ_q m_q ζ_bq ζ_bq ω).trace) μ_q) :
    (∫ ω, (condCovMatrix μ_e m_e (ζ_ee + ζ_be) (ζ_ee + ζ_be) ω).trace ∂μ_e) -
        (∫ ω, (condCovMatrix μ_q m_q (ζ_eq + ζ_bq) (ζ_eq + ζ_bq) ω).trace ∂μ_q) =
      ((∫ ω, (condCovMatrix μ_e m_e ζ_ee ζ_ee ω).trace ∂μ_e) -
        (∫ ω, (condCovMatrix μ_q m_q ζ_eq ζ_eq ω).trace ∂μ_q)) +
      ((∫ ω, (condCovMatrix μ_e m_e ζ_be ζ_be ω).trace ∂μ_e) -
        (∫ ω, (condCovMatrix μ_q m_q ζ_bq ζ_bq ω).trace ∂μ_q)) := by
  rw [integral_congr_ae (trace_condCovMatrix_add_of_orthog hm_e hζee hζbe horth_e),
    integral_congr_ae (trace_condCovMatrix_add_of_orthog hm_q hζeq hζbq horth_q),
    integral_add hie_e hib_e, integral_add hie_q hib_q]; ring

/-- Proposition `prop:o2o3`(ii): excess kurtosis of the regime-(C) sum $Z_e + Z_b$. -/
theorem impulsive_excessKurtosis_eq {Ω : Type*} [MeasurableSpace Ω]
    {Z_e Z_b : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hIndep : IndepFun Z_e Z_b μ) (hZe : MemLp Z_e 4 μ) (hZb : MemLp Z_b 4 μ)
    (hZe0 : ∫ ω, Z_e ω ∂μ = 0) (hZb0 : ∫ ω, Z_b ω ∂μ = 0)
    (hVZe : 0 < Var[Z_e; μ]) (hVZb : 0 < Var[Z_b; μ]) :
    let w_b : ℝ := Var[Z_b; μ] / (Var[Z_e; μ] + Var[Z_b; μ])
    let w_e : ℝ := Var[Z_e; μ] / (Var[Z_e; μ] + Var[Z_b; μ])
    excessKurtosis (Z_e + Z_b) μ =
      w_b ^ 2 * excessKurtosis Z_b μ + w_e ^ 2 * excessKurtosis Z_e μ := by
  simpa [add_comm] using (kurtosis_share_add hIndep hZe hZb hZe0 hZb0 hVZe hVZb).1

/-- Proposition `prop:o2o3`(ii): exact iff condition for a positive event-minus-quiet
excess-kurtosis increment in regime (C). -/
theorem impulsive_excessKurtosis_increment_pos_iff {Ω_e Ω_q : Type*}
    [MeasurableSpace Ω_e] [MeasurableSpace Ω_q]
    {μ_e : Measure Ω_e} {μ_q : Measure Ω_q} [IsProbabilityMeasure μ_e] [IsProbabilityMeasure μ_q]
    {Z_ee Z_be : Ω_e → ℝ} {Z_eq Z_bq : Ω_q → ℝ}
    (hIe : IndepFun Z_ee Z_be μ_e) (hZee : MemLp Z_ee 4 μ_e) (hZbe : MemLp Z_be 4 μ_e)
    (hZee0 : ∫ ω, Z_ee ω ∂μ_e = 0) (hZbe0 : ∫ ω, Z_be ω ∂μ_e = 0)
    (hVZee : 0 < Var[Z_ee; μ_e]) (hVZbe : 0 < Var[Z_be; μ_e])
    (hIq : IndepFun Z_eq Z_bq μ_q) (hZeq : MemLp Z_eq 4 μ_q) (hZbq : MemLp Z_bq 4 μ_q)
    (hZeq0 : ∫ ω, Z_eq ω ∂μ_q = 0) (hZbq0 : ∫ ω, Z_bq ω ∂μ_q = 0)
    (hVZeq : 0 < Var[Z_eq; μ_q]) (hVZbq : 0 < Var[Z_bq; μ_q]) :
    let w_be := Var[Z_be; μ_e] / (Var[Z_ee; μ_e] + Var[Z_be; μ_e])
    let w_ee := Var[Z_ee; μ_e] / (Var[Z_ee; μ_e] + Var[Z_be; μ_e])
    let w_bq := Var[Z_bq; μ_q] / (Var[Z_eq; μ_q] + Var[Z_bq; μ_q])
    let w_eq := Var[Z_eq; μ_q] / (Var[Z_eq; μ_q] + Var[Z_bq; μ_q])
    0 < excessKurtosis (Z_ee + Z_be) μ_e - excessKurtosis (Z_eq + Z_bq) μ_q ↔
      w_bq ^ 2 * excessKurtosis Z_bq μ_q + w_eq ^ 2 * excessKurtosis Z_eq μ_q <
        w_be ^ 2 * excessKurtosis Z_be μ_e + w_ee ^ 2 * excessKurtosis Z_ee μ_e := by
  dsimp only
  rw [impulsive_excessKurtosis_eq hIe hZee hZbe hZee0 hZbe0 hVZee hVZbe,
    impulsive_excessKurtosis_eq hIq hZeq hZbq hZeq0 hZbq0 hVZeq hVZbq, sub_pos]

/-- Proposition `prop:o2o3`(ii) counterexample: event variance amplification alone forces neither
a positive nor a negative event-minus-quiet excess-kurtosis increment. -/
theorem exists_event_amplification_both_kurtosis_signs :
    ∃ (μ : Measure (Fin 3 × Fin 2)) (Z_e Z_b : Fin 3 × Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧ IndepFun Z_e Z_b μ ∧
      (∫ ω, Z_e ω ∂μ = 0) ∧ (∫ ω, Z_b ω ∂μ = 0) ∧
      (Var[Z_e + Z_b; μ] < Var[Z_e + fun ω ↦ 2 * Z_b ω; μ] ∧
        excessKurtosis (Z_e + fun ω ↦ 2 * Z_b ω) μ < excessKurtosis (Z_e + Z_b) μ) ∧
      (Var[Z_e + Z_b; μ] < Var[(fun ω ↦ 2 * Z_e ω) + Z_b; μ] ∧
        excessKurtosis (Z_e + Z_b) μ < excessKurtosis ((fun ω ↦ 2 * Z_e ω) + Z_b) μ) := by
  let wE : Fin 3 → ℝ≥0∞ := ![1 / 8, 6 / 8, 1 / 8]
  let wB : Fin 2 → ℝ≥0∞ := ![1 / 2, 1 / 2]
  have hwE : ∑ i : Fin 3, wE i = 1 := by
    simp only [Fin.sum_univ_three, wE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← ENNReal.add_div, ← ENNReal.add_div]; norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hwB : ∑ i : Fin 2, wB i = 1 := by
    simp only [Fin.sum_univ_two, wB, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)
  have := isProbabilityMeasure_finProb hwE
  have := isProbabilityMeasure_finProb hwB
  let eFun : Fin 3 → ℝ := ![-2, 0, 2]
  let bFun : Fin 2 → ℝ := ![-1, 1]
  let Z_e : Fin 3 × Fin 2 → ℝ := fun ω ↦ eFun ω.1
  let Z_b : Fin 3 × Fin 2 → ℝ := fun ω ↦ bFun ω.2
  let μ := (finProb wE).prod (finProb wB)
  have hI : IndepFun Z_e Z_b μ :=
    indepFun_prod (measurable_of_finite eFun) (measurable_of_finite bFun)
  have hZe_lp : MemLp Z_e 4 μ :=
    (memLp_top_of_bound (measurable_of_finite Z_e).aestronglyMeasurable 2
      (Eventually.of_forall fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [Z_e, eFun])).mono_exponent
      le_top
  have hZb_lp : MemLp Z_b 4 μ :=
    (memLp_top_of_bound (measurable_of_finite Z_b).aestronglyMeasurable 1
      (Eventually.of_forall fun ⟨_, j⟩ ↦ by fin_cases j <;> simp [Z_b, bFun])).mono_exponent
      le_top
  have hintE : ∀ f : Fin 3 → ℝ, ∫ ω, f ω.1 ∂μ =
      (1 / 8 : ℝ) * f 0 + (6 / 8 : ℝ) * f 1 + (1 / 8 : ℝ) * f 2 := fun f ↦ by
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_finProb hwE]; simp [Fin.sum_univ_three, wE, ENNReal.toReal_div]
  have hintB : ∀ f : Fin 2 → ℝ, ∫ ω, f ω.2 ∂μ =
      (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 := fun f ↦ by
    rw [integral_prod _ Integrable.of_finite]
    have hinner : ∫ y, f y ∂finProb wB = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 := by
      rw [integral_finProb hwB]; simp [Fin.sum_univ_two, wB]
    simp [hinner]
  have hZe0 : ∫ ω, Z_e ω ∂μ = 0 := by simpa [Z_e, eFun] using hintE eFun
  have hZb0 : ∫ ω, Z_b ω ∂μ = 0 := by simpa [Z_b, bFun] using hintB bFun
  have hVZe : Var[Z_e; μ] = 1 := by
    rw [← centralMoment_two_eq_variance (measurable_of_finite Z_e).aemeasurable,
      centralMoment_of_mean_zero hZe0]
    simpa [Z_e, eFun] using (hintE (fun i ↦ eFun i ^ 2)).trans (by norm_num [eFun])
  have hVZb : Var[Z_b; μ] = 1 := by
    rw [← centralMoment_two_eq_variance (measurable_of_finite Z_b).aemeasurable,
      centralMoment_of_mean_zero hZb0]
    simpa [Z_b, bFun] using (hintB (fun j ↦ bFun j ^ 2)).trans (by norm_num [bFun])
  have hKZe : excessKurtosis Z_e μ = 1 := by
    rw [excessKurtosis_def, centralMoment_two_eq_variance (measurable_of_finite Z_e).aemeasurable,
      hVZe, centralMoment_of_mean_zero hZe0]
    rw [show ∫ ω, Z_e ω ^ 4 ∂μ = 4 from (hintE (fun i ↦ eFun i ^ 4)).trans (by norm_num [eFun])]
    norm_num
  have hKZb : excessKurtosis Z_b μ = -2 := by
    rw [excessKurtosis_def, centralMoment_two_eq_variance (measurable_of_finite Z_b).aemeasurable,
      hVZb, centralMoment_of_mean_zero hZb0]
    rw [show ∫ ω, Z_b ω ^ 4 ∂μ = 1 from (hintB (fun j ↦ bFun j ^ 4)).trans (by norm_num [bFun])]
    norm_num
  have hZe2 := hZe_lp.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hZb2 := hZb_lp.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hVq : Var[Z_e + Z_b; μ] = 2 := by
    rw [variance_add hZe2 hZb2, hI.covariance_eq_zero hZe2 hZb2, hVZe, hVZb]; ring
  have hKq : excessKurtosis (Z_e + Z_b) μ = -1 / 4 := by
    rw [(kurtosis_share_add hI hZe_lp hZb_lp hZe0 hZb0 (by linarith) (by linarith)).1,
      hVZe, hVZb, hKZe, hKZb]; norm_num
  have hI2b : IndepFun Z_e (fun ω ↦ 2 * Z_b ω) μ := by
    simpa using indepFun_const_mul hI 1 2
  have hV2b : Var[fun ω ↦ 2 * Z_b ω; μ] = 4 := by rw [variance_const_mul, hVZb]; norm_num
  have hK2b : excessKurtosis (fun ω ↦ 2 * Z_b ω) μ = -2 := by
    have h := excessKurtosis_const_mul_add_const Integrable.of_finite (by norm_num : (2 : ℝ) ≠ 0)
      0 (X := Z_b) (μ := μ)
    simpa using h.trans hKZb
  have hVe1 : Var[Z_e + fun ω ↦ 2 * Z_b ω; μ] = 5 := by
    rw [variance_add hZe2 (hZb2.const_mul 2), hI2b.covariance_eq_zero hZe2 (hZb2.const_mul 2),
      hVZe, hV2b]; ring
  have hKe1 : excessKurtosis (Z_e + fun ω ↦ 2 * Z_b ω) μ = -31 / 25 := by
    rw [(kurtosis_share_add hI2b hZe_lp (hZb_lp.const_mul 2) hZe0
      (by rw [integral_const_mul, hZb0, mul_zero]) (by linarith) (by linarith)).1,
      hVZe, hV2b, hKZe, hK2b]; norm_num
  have hI2e : IndepFun (fun ω ↦ 2 * Z_e ω) Z_b μ := by
    simpa using indepFun_const_mul hI 2 1
  have hV2e : Var[fun ω ↦ 2 * Z_e ω; μ] = 4 := by rw [variance_const_mul, hVZe]; norm_num
  have hK2e : excessKurtosis (fun ω ↦ 2 * Z_e ω) μ = 1 := by
    have h := excessKurtosis_const_mul_add_const Integrable.of_finite (by norm_num : (2 : ℝ) ≠ 0)
      0 (X := Z_e) (μ := μ)
    simpa using h.trans hKZe
  have hVe2 : Var[(fun ω ↦ 2 * Z_e ω) + Z_b; μ] = 5 := by
    rw [variance_add (hZe2.const_mul 2) hZb2, hI2e.covariance_eq_zero (hZe2.const_mul 2) hZb2,
      hV2e, hVZb]; ring
  have hKe2 : excessKurtosis ((fun ω ↦ 2 * Z_e ω) + Z_b) μ = 14 / 25 := by
    rw [(kurtosis_share_add hI2e (hZe_lp.const_mul 2) hZb_lp
      (by rw [integral_const_mul, hZe0, mul_zero]) hZb0 (by linarith) (by linarith)).1,
      hV2e, hVZb, hK2e, hKZb]; norm_num
  exact ⟨μ, Z_e, Z_b, inferInstance, hI, hZe0, hZb0,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Exact algebraic gap identity for cross-regime kurtosis ordering (`prop:o2o3`(ii),
`cor:joint`(i)). -/
theorem kurtosis_crossRegime_sub_eq (w_b κ_I κ_b : ℝ) :
    κ_I - (w_b ^ 2 * κ_b + (1 - w_b) ^ 2 * κ_I) =
      2 * w_b * (1 - w_b) * κ_I + w_b ^ 2 * (κ_I - κ_b) := by ring

/-- Non-strict cross-regime kurtosis ordering. -/
theorem kurtosis_crossRegime_le {w_b κ_I κ_b : ℝ} (hw0 : 0 ≤ w_b) (hw1 : w_b ≤ 1)
    (hκI : 0 ≤ κ_I) (hκb : κ_b ≤ κ_I) :
    w_b ^ 2 * κ_b + (1 - w_b) ^ 2 * κ_I ≤ κ_I := by
  have hsub := kurtosis_crossRegime_sub_eq w_b κ_I κ_b
  have h1 : 0 ≤ 2 * w_b * (1 - w_b) * κ_I :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw0) (sub_nonneg.mpr hw1)) hκI
  have h2 : 0 ≤ w_b ^ 2 * (κ_I - κ_b) := mul_nonneg (sq_nonneg w_b) (sub_nonneg.mpr hκb)
  linarith

/-- Strict cross-regime kurtosis gap (`cor:joint`(i)). -/
theorem kurtosis_crossRegime_lt {w_b κ_I κ_b : ℝ} (hw0 : 0 < w_b) (hw1 : w_b < 1)
    (hκI : 0 < κ_I) (hκb : κ_b ≤ κ_I) :
    2 * w_b * (1 - w_b) * κ_I ≤ κ_I - (w_b ^ 2 * κ_b + (1 - w_b) ^ 2 * κ_I) ∧
      w_b ^ 2 * κ_b + (1 - w_b) ^ 2 * κ_I < κ_I := by
  have hsub := kurtosis_crossRegime_sub_eq w_b κ_I κ_b
  have h1 : 0 < 2 * w_b * (1 - w_b) * κ_I :=
    mul_pos (mul_pos (mul_pos (by norm_num) hw0) (sub_pos.mpr hw1)) hκI
  have h2 : 0 ≤ w_b ^ 2 * (κ_I - κ_b) := mul_nonneg (sq_nonneg w_b) (sub_nonneg.mpr hκb)
  exact ⟨by linarith, by linarith⟩

/-- Proposition `prop:o2o3`(ii) (cross-regime ordering): $\kappa_C \le \kappa_I$. -/
theorem impulsive_excessKurtosis_le_inert {Ω : Type*} [MeasurableSpace Ω]
    {Z_e Z_b : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {κ_I : ℝ}
    (hIndep : IndepFun Z_e Z_b μ) (hZe : MemLp Z_e 4 μ) (hZb : MemLp Z_b 4 μ)
    (hZe0 : ∫ ω, Z_e ω ∂μ = 0) (hZb0 : ∫ ω, Z_b ω ∂μ = 0)
    (hVZe : 0 < Var[Z_e; μ]) (hVZb : 0 < Var[Z_b; μ])
    (hKe : excessKurtosis Z_e μ = κ_I) (hκI : 0 ≤ κ_I) (hκb : excessKurtosis Z_b μ ≤ κ_I) :
    excessKurtosis (Z_e + Z_b) μ ≤ κ_I := by
  set w_b := Var[Z_b; μ] / (Var[Z_e; μ] + Var[Z_b; μ])
  have hsum := add_pos hVZe hVZb
  have h1mw : 1 - w_b = Var[Z_e; μ] / (Var[Z_e; μ] + Var[Z_b; μ]) := by
    simp only [w_b]; field_simp [hsum.ne']; ring
  rw [impulsive_excessKurtosis_eq hIndep hZe hZb hZe0 hZb0 hVZe hVZb, hKe, ← h1mw]
  exact kurtosis_crossRegime_le (div_nonneg hVZb.le hsum.le)
    ((div_le_one hsum).mpr (by linarith)) hκI hκb

/-- Strict cross-regime gap for `Z_e + Z_b` (`cor:joint`(i)). -/
theorem impulsive_excessKurtosis_lt_inert {Ω : Type*} [MeasurableSpace Ω]
    {Z_e Z_b : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {κ_I : ℝ}
    (hIndep : IndepFun Z_e Z_b μ) (hZe : MemLp Z_e 4 μ) (hZb : MemLp Z_b 4 μ)
    (hZe0 : ∫ ω, Z_e ω ∂μ = 0) (hZb0 : ∫ ω, Z_b ω ∂μ = 0)
    (hVZe : 0 < Var[Z_e; μ]) (hVZb : 0 < Var[Z_b; μ])
    (hKe : excessKurtosis Z_e μ = κ_I) (hκI : 0 < κ_I) (hκb : excessKurtosis Z_b μ ≤ κ_I) :
    let w_b : ℝ := Var[Z_b; μ] / (Var[Z_e; μ] + Var[Z_b; μ])
    κ_I - excessKurtosis (Z_e + Z_b) μ =
        2 * w_b * (1 - w_b) * κ_I + w_b ^ 2 * (κ_I - excessKurtosis Z_b μ) ∧
      excessKurtosis (Z_e + Z_b) μ < κ_I := by
  intro w_b
  have hsum := add_pos hVZe hVZb
  have h1mw : 1 - w_b = Var[Z_e; μ] / (Var[Z_e; μ] + Var[Z_b; μ]) := by
    simp only [w_b]; field_simp [hsum.ne']; ring
  rw [impulsive_excessKurtosis_eq hIndep hZe hZb hZe0 hZb0 hVZe hVZb, hKe, ← h1mw]
  exact ⟨kurtosis_crossRegime_sub_eq w_b κ_I (excessKurtosis Z_b μ),
    (kurtosis_crossRegime_lt (div_pos hVZb hsum) ((div_lt_one hsum).mpr (by linarith)) hκI hκb).2⟩

/-- Combined trace-covariance law for the stabilized innovation connecting
`condCovMatrix_recoveryScaledInput` and `condCovMatrix_withinStepMixedInput`. -/
theorem trace_condCovMatrix_stabilized_input {Ω ι : Type*} [Fintype ι]
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (lam : ℝ) {K : Ω → ℝ} {M : ℝ} (hKm : AEStronglyMeasurable[m] K μ) (hKb : ∀ ω, |K ω| ≤ M)
    {ζ ν : Ω → EuclideanSpace ℝ ι} (hζ : MemLp ζ 2 μ) (hν : MemLp ν 2 μ)
    (hζν : condCovMatrix μ m ζ ν =ᵐ[μ] 0) :
    let ε := recoveryScaledInput K (withinStepMixedInput lam ζ ν)
    ∀ᵐ ω ∂μ, (condCovMatrix μ m ε ε ω).trace =
      (1 - K ω) ^ 2 * ((1 - lam) ^ 2 * (condCovMatrix μ m ζ ζ ω).trace +
        lam ^ 2 * (condCovMatrix μ m ν ν ω).trace) := by
  have hmix := memLp_withinStepMixedInput lam hζ hν
  filter_upwards [trace_condCovMatrix_recoveryScaledInput hm hKm hKb hmix,
    trace_condCovMatrix_withinStepMixedInput hm lam hζ hν hζν] with ω hrec htr
  rw [hrec, htr]

/-- Proposition `prop:o2o3`(iii) exact stabilized variance contrast formula (quiet gain $0$,
event gain $K_e \in [0, 1]$ a.e.). -/
theorem stabilized_variance_contrast_eq {Ω_e Ω_q : Type*}
    [MeasurableSpace Ω_e] [MeasurableSpace Ω_q]
    {μ_e : Measure Ω_e} {μ_q : Measure Ω_q} [IsProbabilityMeasure μ_e] [IsProbabilityMeasure μ_q]
    {V_e K_e : Ω_e → ℝ} {V_q : Ω_q → ℝ} (lam trF : ℝ)
    (hVe : Integrable V_e μ_e) (hVq : Integrable V_q μ_q)
    (hKm : AEStronglyMeasurable K_e μ_e) (hK01 : ∀ᵐ ω ∂μ_e, 0 ≤ K_e ω ∧ K_e ω ≤ 1) :
    (∫ ω, (1 - K_e ω) ^ 2 * ((1 - lam) ^ 2 * V_e ω + lam ^ 2 * trF) ∂μ_e) -
        (∫ ω, ((1 - lam) ^ 2 * V_q ω + lam ^ 2 * trF) ∂μ_q) =
      (1 - lam) ^ 2 * ((∫ ω, V_e ω ∂μ_e) - (∫ ω, V_q ω ∂μ_q)) -
        ∫ ω, (1 - (1 - K_e ω) ^ 2) * ((1 - lam) ^ 2 * V_e ω + lam ^ 2 * trF) ∂μ_e := by
  have hHe := (integral_attenuated_affine_sub ((1 - lam) ^ 2) (lam ^ 2 * trF) hVe hKm hK01).2.2
  have hHq : ∫ ω, ((1 - lam) ^ 2 * V_q ω + lam ^ 2 * trF) ∂μ_q =
      (1 - lam) ^ 2 * (∫ ω, V_q ω ∂μ_q) + lam ^ 2 * trF := by
    rw [integral_add (hVq.const_mul _) (integrable_const _), integral_const_mul, integral_const]
    simp
  rw [hHe, hHq]; ring

/-- Proposition `prop:o2o3`(iii) bound: $\Delta H \le (1 - \lambda)^2 \Delta V$. -/
theorem stabilized_variance_contrast_le {Ω_e Ω_q : Type*}
    [MeasurableSpace Ω_e] [MeasurableSpace Ω_q]
    {μ_e : Measure Ω_e} {μ_q : Measure Ω_q} [IsProbabilityMeasure μ_e] [IsProbabilityMeasure μ_q]
    {V_e K_e : Ω_e → ℝ} {V_q : Ω_q → ℝ} {lam trF : ℝ}
    (hVe : Integrable V_e μ_e) (hVq : Integrable V_q μ_q)
    (hVe_nn : 0 ≤ᵐ[μ_e] V_e) (htrF : 0 ≤ trF)
    (hKm : AEStronglyMeasurable K_e μ_e) (hK01 : ∀ᵐ ω ∂μ_e, 0 ≤ K_e ω ∧ K_e ω ≤ 1) :
    (∫ ω, (1 - K_e ω) ^ 2 * ((1 - lam) ^ 2 * V_e ω + lam ^ 2 * trF) ∂μ_e) -
        (∫ ω, ((1 - lam) ^ 2 * V_q ω + lam ^ 2 * trF) ∂μ_q) ≤
      (1 - lam) ^ 2 * ((∫ ω, V_e ω ∂μ_e) - (∫ ω, V_q ω ∂μ_q)) := by
  rw [stabilized_variance_contrast_eq lam trF hVe hVq hKm hK01]
  have hnn : 0 ≤ ∫ ω, (1 - (1 - K_e ω) ^ 2) * ((1 - lam) ^ 2 * V_e ω + lam ^ 2 * trF) ∂μ_e :=
    integral_nonneg_of_ae (by
      filter_upwards [hK01, hVe_nn] with ω ⟨h0, h1⟩ hV
      exact mul_nonneg (by nlinarith)
        (add_nonneg (mul_nonneg (sq_nonneg _) hV) (mul_nonneg (sq_nonneg _) htrF)))
  linarith

/-- Proposition `prop:o2o3`(iii) strictness for $\lambda \in (0, 1]$: $\Delta H < \Delta V$. -/
theorem stabilized_variance_contrast_lt_of_lam_pos {Ω_e Ω_q : Type*}
    [MeasurableSpace Ω_e] [MeasurableSpace Ω_q]
    {μ_e : Measure Ω_e} {μ_q : Measure Ω_q} [IsProbabilityMeasure μ_e] [IsProbabilityMeasure μ_q]
    {V_e K_e : Ω_e → ℝ} {V_q : Ω_q → ℝ} {lam trF : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hVe : Integrable V_e μ_e) (hVq : Integrable V_q μ_q)
    (hVe_nn : 0 ≤ᵐ[μ_e] V_e) (htrF : 0 ≤ trF)
    (hKm : AEStronglyMeasurable K_e μ_e) (hK01 : ∀ᵐ ω ∂μ_e, 0 ≤ K_e ω ∧ K_e ω ≤ 1)
    (hΔV : 0 < (∫ ω, V_e ω ∂μ_e) - (∫ ω, V_q ω ∂μ_q)) :
    (∫ ω, (1 - K_e ω) ^ 2 * ((1 - lam) ^ 2 * V_e ω + lam ^ 2 * trF) ∂μ_e) -
        (∫ ω, ((1 - lam) ^ 2 * V_q ω + lam ^ 2 * trF) ∂μ_q) <
      (∫ ω, V_e ω ∂μ_e) - (∫ ω, V_q ω ∂μ_q) := by
  have hle := stabilized_variance_contrast_le hVe hVq hVe_nn htrF hKm hK01 (lam := lam)
  have ha : (1 - lam) ^ 2 < 1 := by nlinarith
  nlinarith

/-- Proposition `prop:o2o3`(iii) exact strictness at $\lambda = 0$. -/
theorem stabilized_variance_contrast_lt_iff_of_lam_zero {Ω_e Ω_q : Type*}
    [MeasurableSpace Ω_e] [MeasurableSpace Ω_q]
    {μ_e : Measure Ω_e} {μ_q : Measure Ω_q} [IsProbabilityMeasure μ_e] [IsProbabilityMeasure μ_q]
    {V_e K_e : Ω_e → ℝ} {V_q : Ω_q → ℝ}
    (hVe : Integrable V_e μ_e) (hVq : Integrable V_q μ_q)
    (hKm : AEStronglyMeasurable K_e μ_e) (hK01 : ∀ᵐ ω ∂μ_e, 0 ≤ K_e ω ∧ K_e ω ≤ 1) :
    (∫ ω, (1 - K_e ω) ^ 2 * V_e ω ∂μ_e) - (∫ ω, V_q ω ∂μ_q) <
        (∫ ω, V_e ω ∂μ_e) - (∫ ω, V_q ω ∂μ_q) ↔
      0 < ∫ ω, (1 - (1 - K_e ω) ^ 2) * V_e ω ∂μ_e := by
  have h := stabilized_variance_contrast_eq (lam := 0) (trF := 0) hVe hVq hKm hK01
  simp only [sub_zero, one_pow, one_mul, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at h
  rw [h]; constructor <;> intro h' <;> linarith

/-- Proposition `prop:o2o3`(iii) constant-gain variant: $\Delta H = (1 - K)^2 (1 - \lambda)^2
\Delta V$. -/
theorem stabilized_variance_contrast_const_gain {Ω_e Ω_q : Type*}
    [MeasurableSpace Ω_e] [MeasurableSpace Ω_q]
    {μ_e : Measure Ω_e} {μ_q : Measure Ω_q} [IsProbabilityMeasure μ_e] [IsProbabilityMeasure μ_q]
    {V_e : Ω_e → ℝ} {V_q : Ω_q → ℝ} (K lam trF : ℝ)
    (hVe : Integrable V_e μ_e) (hVq : Integrable V_q μ_q) :
    (∫ ω, (1 - K) ^ 2 * ((1 - lam) ^ 2 * V_e ω + lam ^ 2 * trF) ∂μ_e) -
        (∫ ω, (1 - K) ^ 2 * ((1 - lam) ^ 2 * V_q ω + lam ^ 2 * trF) ∂μ_q) =
      (1 - K) ^ 2 * (1 - lam) ^ 2 * ((∫ ω, V_e ω ∂μ_e) - (∫ ω, V_q ω ∂μ_q)) := by
  have hIe : ∫ ω, (1 - K) ^ 2 * ((1 - lam) ^ 2 * V_e ω + lam ^ 2 * trF) ∂μ_e =
      (1 - K) ^ 2 * ((1 - lam) ^ 2 * ∫ ω, V_e ω ∂μ_e + lam ^ 2 * trF) := by
    rw [integral_const_mul, integral_add (hVe.const_mul _) (integrable_const _),
      integral_const_mul, integral_const]; simp
  have hIq : ∫ ω, (1 - K) ^ 2 * ((1 - lam) ^ 2 * V_q ω + lam ^ 2 * trF) ∂μ_q =
      (1 - K) ^ 2 * ((1 - lam) ^ 2 * ∫ ω, V_q ω ∂μ_q + lam ^ 2 * trF) := by
    rw [integral_const_mul, integral_add (hVq.const_mul _) (integrable_const _),
      integral_const_mul, integral_const]; simp
  rw [hIe, hIq]; ring

/-- Proposition `prop:o2o3`(iii) constant-gain strictness: for $K \in [0, 1)$,
$\lambda \in [0, 1]$, and $\Delta V > 0$,
$(1 - K)^2 (1 - \lambda)^2 \Delta V < \Delta V \iff K > 0 \lor \lambda > 0$. -/
theorem stabilized_variance_contrast_const_gain_lt_iff {K lam ΔV : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hΔV : 0 < ΔV) :
    (1 - K) ^ 2 * (1 - lam) ^ 2 * ΔV < ΔV ↔ 0 < K ∨ 0 < lam := by
  constructor
  · intro hlt; by_contra h; push Not at h
    rw [le_antisymm h.1 hK0, le_antisymm h.2 hlam0] at hlt; linarith
  · rintro (hKpos | hlampos)
    · have : (1 - K) ^ 2 * (1 - lam) ^ 2 < 1 := by
        nlinarith [sq_nonneg (1 - K), show (1 - K) ^ 2 < 1 by nlinarith,
          show (1 - lam) ^ 2 ≤ 1 by nlinarith]
      nlinarith
    · have : (1 - K) ^ 2 * (1 - lam) ^ 2 < 1 := by
        nlinarith [sq_nonneg (1 - lam), show (1 - K) ^ 2 ≤ 1 by nlinarith,
          show (1 - lam) ^ 2 < 1 by nlinarith]
      nlinarith

/-- Proposition `prop:o2o3`(iii) level inequality under Assumption `ass:A3`(d). -/
theorem stabilized_level_lt_of_trace_bound {lam K V trF : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hK0 : 0 ≤ K) (hK1 : K < 1) (htrF : 0 ≤ trF)
    (hbd : lam * trF < (2 - lam) * V) :
    (1 - K) ^ 2 * ((1 - lam) ^ 2 * V + lam ^ 2 * trF) < V := by
  have hstep := (trace_withinStep_lt_iff hlam0).mpr hbd
  have hVpos : 0 < V := by nlinarith
  have hmix_nn : 0 ≤ (1 - lam) ^ 2 * V + lam ^ 2 * trF :=
    add_nonneg (mul_nonneg (sq_nonneg _) hVpos.le) (mul_nonneg (sq_nonneg _) htrF)
  have hKsq : (1 - K) ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- End-to-end `condCovMatrix` contrast bound bridging `InnovationDynamics` to
Proposition `prop:o2o3`(iii). -/
theorem stabilized_condCovMatrix_contrast_le {Ω_e Ω_q ι : Type*} [Fintype ι]
    {m_e m₀e : MeasurableSpace Ω_e} {m_q m₀q : MeasurableSpace Ω_q}
    {μ_e : Measure[m₀e] Ω_e} {μ_q : Measure[m₀q] Ω_q}
    [IsProbabilityMeasure μ_e] [IsProbabilityMeasure μ_q] (hm_e : m_e ≤ m₀e) (hm_q : m_q ≤ m₀q)
    {lam trF : ℝ} (htrF : 0 ≤ trF)
    {K_e : Ω_e → ℝ} (hKm : AEStronglyMeasurable[m_e] K_e μ_e) (hK01 : ∀ ω, 0 ≤ K_e ω ∧ K_e ω ≤ 1)
    {ζ_e ν_e : Ω_e → EuclideanSpace ℝ ι} {ζ_q ν_q : Ω_q → EuclideanSpace ℝ ι}
    (hζe : MemLp ζ_e 2 μ_e) (hνe : MemLp ν_e 2 μ_e)
    (horth_e : condCovMatrix μ_e m_e ζ_e ν_e =ᵐ[μ_e] 0)
    (hζq : MemLp ζ_q 2 μ_q) (hνq : MemLp ν_q 2 μ_q)
    (horth_q : condCovMatrix μ_q m_q ζ_q ν_q =ᵐ[μ_q] 0)
    (hFe : ∀ᵐ ω ∂μ_e, (condCovMatrix μ_e m_e ν_e ν_e ω).trace = trF)
    (hFq : ∀ᵐ ω ∂μ_q, (condCovMatrix μ_q m_q ν_q ν_q ω).trace = trF)
    (hVe_int : Integrable (fun ω ↦ (condCovMatrix μ_e m_e ζ_e ζ_e ω).trace) μ_e)
    (hVq_int : Integrable (fun ω ↦ (condCovMatrix μ_q m_q ζ_q ζ_q ω).trace) μ_q)
    (hVe_nn : ∀ᵐ ω ∂μ_e, 0 ≤ (condCovMatrix μ_e m_e ζ_e ζ_e ω).trace) :
    let ε_e := recoveryScaledInput K_e (withinStepMixedInput lam ζ_e ν_e)
    let ε_q := recoveryScaledInput 0 (withinStepMixedInput lam ζ_q ν_q)
    (∫ ω, (condCovMatrix μ_e m_e ε_e ε_e ω).trace ∂μ_e) -
        (∫ ω, (condCovMatrix μ_q m_q ε_q ε_q ω).trace ∂μ_q) ≤
      (1 - lam) ^ 2 *
        ((∫ ω, (condCovMatrix μ_e m_e ζ_e ζ_e ω).trace ∂μ_e) -
          (∫ ω, (condCovMatrix μ_q m_q ζ_q ζ_q ω).trace ∂μ_q)) := by
  intro ε_e ε_q
  have hKb : ∀ ω, |K_e ω| ≤ 1 := fun ω ↦ by rw [abs_of_nonneg (hK01 ω).1]; exact (hK01 ω).2
  have hεe : (fun ω ↦ (condCovMatrix μ_e m_e ε_e ε_e ω).trace) =ᵐ[μ_e]
      fun ω ↦ (1 - K_e ω) ^ 2 * ((1 - lam) ^ 2 * (condCovMatrix μ_e m_e ζ_e ζ_e ω).trace +
        lam ^ 2 * trF) := by
    filter_upwards [trace_condCovMatrix_stabilized_input hm_e lam hKm hKb hζe hνe horth_e, hFe]
      with ω h1 h2; rw [h1, h2]
  have hεq : (fun ω ↦ (condCovMatrix μ_q m_q ε_q ε_q ω).trace) =ᵐ[μ_q]
      fun ω ↦ (1 - lam) ^ 2 * (condCovMatrix μ_q m_q ζ_q ζ_q ω).trace + lam ^ 2 * trF := by
    filter_upwards [trace_condCovMatrix_stabilized_input hm_q lam (K := 0) (M := 0)
      aestronglyMeasurable_const (fun _ ↦ by simp) hζq hνq horth_q, hFq] with ω h1 h2
    simp only [Pi.zero_apply, sub_zero, one_pow, one_mul] at h1; rw [h1, h2]
  rw [integral_congr_ae hεe, integral_congr_ae hεq]
  exact stabilized_variance_contrast_le hVe_int hVq_int hVe_nn htrF (hKm.mono hm_e)
    (Eventually.of_forall hK01)

/-- Proposition `prop:o2o3`(iii) (stabilized conditional shape): for $\kappa_Z > 0$,
$\kappa_N = 0$, positive variances, and $0 < \lambda < 1$,
$0 < \kappa_R = w^2 \kappa_Z < \kappa_Z$. -/
theorem stabilized_excessKurtosis_bounds {Ω : Type*} [MeasurableSpace Ω]
    {Z N : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hIndep : IndepFun Z N μ) (hZ : MemLp Z 4 μ) (hN : MemLp N 4 μ)
    (hZ0 : ∫ ω, Z ω ∂μ = 0) (hN0 : ∫ ω, N ω ∂μ = 0)
    (hVarZ : 0 < Var[Z; μ]) (hVarN : 0 < Var[N; μ])
    (hκZ : 0 < excessKurtosis Z μ) (hκN : excessKurtosis N μ = 0)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let R : Ω → ℝ := fun ω ↦ (1 - lam) * Z ω + lam * N ω
    let w : ℝ := kurtosisWeight lam Var[Z; μ] Var[N; μ]
    0 < excessKurtosis R μ ∧
      excessKurtosis R μ = w ^ 2 * excessKurtosis Z μ ∧
      excessKurtosis R μ < excessKurtosis Z μ := by
  intro R w
  have hshare : excessKurtosis R μ = w ^ 2 * excessKurtosis Z μ := by
    simpa [R, w, hκN] using kurtosis_share_identity hIndep hZ hN hZ0 hN0 hVarZ hVarN lam
  have hw0 := kurtosisWeight_pos hlam1.ne hVarZ hVarN
  have hw1 := kurtosisWeight_lt_one hlam0.ne' hVarZ hVarN
  have hwsq_lt : w ^ 2 < 1 := by nlinarith
  exact ⟨by rw [hshare]; exact mul_pos (sq_pos_of_pos hw0) hκZ, hshare,
    by rw [hshare]; nlinarith⟩

/-- Endpoint $\lambda = 0$ of Proposition `prop:o2o3`(iii): twin shape is unchanged. -/
theorem stabilized_excessKurtosis_zero {Ω : Type*} [MeasurableSpace Ω]
    (Z N : Ω → ℝ) (μ : Measure Ω) :
    excessKurtosis (fun ω ↦ (1 - (0 : ℝ)) * Z ω + (0 : ℝ) * N ω) μ = excessKurtosis Z μ := by simp

/-- Endpoint $\lambda = 1$ of Proposition `prop:o2o3`(iii): floor shape is attained. -/
theorem stabilized_excessKurtosis_one {Ω : Type*} [MeasurableSpace Ω]
    (Z N : Ω → ℝ) (μ : Measure Ω) :
    excessKurtosis (fun ω ↦ (1 - (1 : ℝ)) * Z ω + (1 : ℝ) * N ω) μ = excessKurtosis N μ := by simp

end PropO2O3

/-! ### Section 5: Proposition `prop:o3inv` — Scale-mixture pooling and monotonicity in `λ` -/

section PropO3Inv

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Proposition `prop:o3inv`(i) (scale-mixture pooling identity):
$\kappa_{SZ} + 3 = (\kappa_Z + 3) \mathbb{E}[S^4] / (\mathbb{E}[S^2])^2$. -/
theorem excessKurtosis_scaleMixture {S Z : Ω → ℝ} {μ : Measure Ω}
    (hIndep : IndepFun S Z μ) (hS : MemLp S 4 μ) (hZ : MemLp Z 4 μ)
    (hZ0 : ∫ ω, Z ω ∂μ = 0) (hZ2 : ∫ ω, Z ω ^ 2 ∂μ = 1) (hS2 : 0 < ∫ ω, S ω ^ 2 ∂μ) :
    excessKurtosis (S * Z) μ + 3 =
      (excessKurtosis Z μ + 3) * ((∫ ω, S ω ^ 4 ∂μ) / (∫ ω, S ω ^ 2 ∂μ) ^ 2) := by
  have hmean : ∫ ω, (S * Z) ω ∂μ = 0 := by
    rw [hIndep.integral_mul_eq_mul_integral hS.aestronglyMeasurable hZ.aestronglyMeasurable,
      hZ0, mul_zero]
  have hmom : ∀ k : ℕ, centralMoment (S * Z) k μ =
      (∫ ω, S ω ^ k ∂μ) * (∫ ω, Z ω ^ k ∂μ) := fun k ↦ by
    rw [centralMoment_of_mean_zero hmean]
    have hfun : (fun ω ↦ (S * Z) ω ^ k) = (fun ω ↦ S ω ^ k) * (fun ω ↦ Z ω ^ k) := by
      funext ω; simp [mul_pow]
    rw [hfun]
    exact (indepFun_pow hIndep k k).integral_mul_eq_mul_integral
      (hS.aestronglyMeasurable.pow k) (hZ.aestronglyMeasurable.pow k)
  have hZk3 : excessKurtosis Z μ + 3 = ∫ ω, Z ω ^ 4 ∂μ := by
    rw [excessKurtosis_def, centralMoment_of_mean_zero hZ0 4,
      centralMoment_of_mean_zero hZ0 2, hZ2]; simp
  rw [excessKurtosis_def, sub_add_cancel, hmom 4, hmom 2, hZ2, mul_one, hZk3]
  have hS2' := hS2.ne'; field_simp [hS2']

/-- Proposition `prop:o3inv`(i) (scale-mixture pooling inequality): $\kappa_Z \le \kappa_{SZ}$. -/
theorem excessKurtosis_le_scaleMixture {S Z : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hIndep : IndepFun S Z μ) (hS : MemLp S 4 μ) (hZ : MemLp Z 4 μ)
    (hZ0 : ∫ ω, Z ω ∂μ = 0) (hZ2 : ∫ ω, Z ω ^ 2 ∂μ = 1) (hS2 : 0 < ∫ ω, S ω ^ 2 ∂μ) :
    excessKurtosis Z μ ≤ excessKurtosis (S * Z) μ := by
  have hratio := one_le_fourth_div_sq_second hS hS2
  have hZ4 : 1 ≤ excessKurtosis Z μ + 3 := by
    have h := one_le_fourth_div_sq_second hZ (by linarith)
    rw [excessKurtosis_def, centralMoment_of_mean_zero hZ0 4,
      centralMoment_of_mean_zero hZ0 2, hZ2]
    simpa [hZ2] using h
  have hmix := excessKurtosis_scaleMixture hIndep hS hZ hZ0 hZ2 hS2
  nlinarith

/-- Equality in scale-mixture pooling holds iff $S^2$ is a.e. constant. -/
theorem excessKurtosis_scaleMixture_eq_iff {S Z : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hIndep : IndepFun S Z μ) (hS : MemLp S 4 μ) (hZ : MemLp Z 4 μ)
    (hZ0 : ∫ ω, Z ω ∂μ = 0) (hZ2 : ∫ ω, Z ω ^ 2 ∂μ = 1) (hS2 : 0 < ∫ ω, S ω ^ 2 ∂μ) :
    excessKurtosis (S * Z) μ = excessKurtosis Z μ ↔
      (fun ω ↦ S ω ^ 2) =ᵐ[μ] fun _ ↦ ∫ z, S z ^ 2 ∂μ := by
  have hZ4_pos : 0 < excessKurtosis Z μ + 3 := by
    have h := one_le_fourth_div_sq_second hZ (by linarith)
    rw [hZ2] at h
    rw [excessKurtosis_def, centralMoment_of_mean_zero hZ0 4,
      centralMoment_of_mean_zero hZ0 2, hZ2]
    simp only [one_pow, div_one, sub_add_cancel] at h ⊢; linarith
  have hmix := excessKurtosis_scaleMixture hIndep hS hZ hZ0 hZ2 hS2
  rw [← fourth_div_sq_second_eq_one_iff hS hS2]
  exact ⟨fun heq ↦ mul_left_cancel₀ hZ4_pos.ne' (by linarith),
    fun hr ↦ by rw [hr, mul_one] at hmix; linarith⟩

/-- For nonnegative $S \ge 0$ a.e., scale-mixture equality holds iff $S$ is a.e. constant. -/
theorem excessKurtosis_scaleMixture_eq_iff_of_nonneg {S Z : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hIndep : IndepFun S Z μ) (hS : MemLp S 4 μ) (hSnn : 0 ≤ᵐ[μ] S)
    (hZ : MemLp Z 4 μ) (hZ0 : ∫ ω, Z ω ∂μ = 0) (hZ2 : ∫ ω, Z ω ^ 2 ∂μ = 1)
    (hS2 : 0 < ∫ ω, S ω ^ 2 ∂μ) :
    excessKurtosis (S * Z) μ = excessKurtosis Z μ ↔
      S =ᵐ[μ] fun _ ↦ √(∫ z, S z ^ 2 ∂μ) := by
  rw [excessKurtosis_scaleMixture_eq_iff hIndep hS hZ hZ0 hZ2 hS2]
  constructor <;> intro h
  · filter_upwards [h, hSnn] with ω hω hnn
    simpa [Real.sqrt_sq hnn] using congrArg Real.sqrt hω
  · filter_upwards [h] with ω hω
    rw [hω, Real.sq_sqrt hS2.le]

/-- Strict antitonicity of the disturbance share $\lambda \mapsto w(\lambda)$ on $[0, 1]$. -/
theorem strictAntiOn_kurtosisWeight {varZ varN : ℝ} (hZ : 0 < varZ) (hN : 0 < varN) :
    StrictAntiOn (fun lam ↦ kurtosisWeight lam varZ varN) (Set.Icc 0 1) := by
  intro lam₁ h₁ lam₂ h₂ hlt
  dsimp only
  have hd₁ := kurtosisWeight_denom_pos lam₁ hZ hN
  have hd₂ := kurtosisWeight_denom_pos lam₂ hZ hN
  rw [kurtosisWeight_def, kurtosisWeight_def, div_lt_div_iff₀ hd₂ hd₁]
  have h1 : 0 < (1 - lam₁) * lam₂ := mul_pos (by linarith [h₂.2]) (by linarith [h₁.1])
  have h2 : 0 ≤ (1 - lam₂) * lam₁ := mul_nonneg (by linarith [h₂.2]) h₁.1
  have hpos : 0 < varZ * varN * (lam₂ - lam₁) * ((1 - lam₁) * lam₂ + (1 - lam₂) * lam₁) :=
    mul_pos (mul_pos (mul_pos hZ hN) (sub_pos.mpr hlt)) (by linarith)
  have hfac : (1 - lam₁) ^ 2 * varZ * ((1 - lam₂) ^ 2 * varZ + lam₂ ^ 2 * varN) -
      (1 - lam₂) ^ 2 * varZ * ((1 - lam₁) ^ 2 * varZ + lam₁ ^ 2 * varN) =
      varZ * varN * (lam₂ - lam₁) * ((1 - lam₁) * lam₂ + (1 - lam₂) * lam₁) := by ring
  linarith

/-- Proposition `prop:o3inv`(ii): for fixed independent centered $Z, N \in L^4(\mu)$ with positive
variances, $\kappa_Z > 0$, and $\kappa_N = 0$, $\lambda \mapsto \kappa_{(1-\lambda)Z + \lambda N}$
is strictly decreasing on $[0, 1]$ from $\kappa_Z$ to $0$. -/
theorem strictAntiOn_excessKurtosis_withinStep {Z N : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hIndep : IndepFun Z N μ) (hZ : MemLp Z 4 μ) (hN : MemLp N 4 μ)
    (hZ0 : ∫ ω, Z ω ∂μ = 0) (hN0 : ∫ ω, N ω ∂μ = 0)
    (hVarZ : 0 < Var[Z; μ]) (hVarN : 0 < Var[N; μ])
    (hκZ : 0 < excessKurtosis Z μ) (hκN : excessKurtosis N μ = 0) :
    StrictAntiOn (fun lam ↦ excessKurtosis (fun ω ↦ (1 - lam) * Z ω + lam * N ω) μ)
        (Set.Icc 0 1) ∧
      excessKurtosis (fun ω ↦ (1 - (0 : ℝ)) * Z ω + (0 : ℝ) * N ω) μ = excessKurtosis Z μ ∧
      excessKurtosis (fun ω ↦ (1 - (1 : ℝ)) * Z ω + (1 : ℝ) * N ω) μ = 0 := by
  refine ⟨?_, by simp, by simp [hκN]⟩
  intro lam₁ h₁ lam₂ h₂ hlt; dsimp only
  rw [kurtosis_share_identity hIndep hZ hN hZ0 hN0 hVarZ hVarN lam₁,
    kurtosis_share_identity hIndep hZ hN hZ0 hN0 hVarZ hVarN lam₂, hκN]
  simp only [mul_zero, add_zero]
  have hwlt := strictAntiOn_kurtosisWeight hVarZ hVarN h₁ h₂ hlt
  have hwnn := kurtosisWeight_nonneg lam₂ hVarZ hVarN
  exact mul_lt_mul_of_pos_right (by nlinarith) hκZ

/-- Nonzero-floor exceedance criterion (`proof:o3inv`): for $w > 0$,
$w^2 \kappa_Z + (1 - w)^2 \kappa_N > \kappa_N \iff w \kappa_Z > (2 - w) \kappa_N$. -/
theorem kurtosis_share_gt_floor_iff {w κ_Z κ_N : ℝ} (hw : 0 < w) :
    κ_N < w ^ 2 * κ_Z + (1 - w) ^ 2 * κ_N ↔ (2 - w) * κ_N < w * κ_Z := by
  have hfac : w ^ 2 * κ_Z + (1 - w) ^ 2 * κ_N - κ_N = w * (w * κ_Z - (2 - w) * κ_N) := by ring
  constructor <;> intro h <;> nlinarith

/-- Random-variable form of the nonzero-floor exceedance criterion for $\lambda \ne 1$. -/
theorem excessKurtosis_withinStep_gt_floor_iff {Z N : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hIndep : IndepFun Z N μ) (hZ : MemLp Z 4 μ) (hN : MemLp N 4 μ)
    (hZ0 : ∫ ω, Z ω ∂μ = 0) (hN0 : ∫ ω, N ω ∂μ = 0)
    (hVarZ : 0 < Var[Z; μ]) (hVarN : 0 < Var[N; μ]) {lam : ℝ} (hlam : lam ≠ 1) :
    let w : ℝ := kurtosisWeight lam Var[Z; μ] Var[N; μ]
    excessKurtosis N μ < excessKurtosis (fun ω ↦ (1 - lam) * Z ω + lam * N ω) μ ↔
      (2 - w) * excessKurtosis N μ < w * excessKurtosis Z μ := by
  intro w; rw [kurtosis_share_identity hIndep hZ hN hZ0 hN0 hVarZ hVarN lam]
  exact kurtosis_share_gt_floor_iff (kurtosisWeight_pos hlam hVarZ hVarN)

end PropO3Inv

/-! ### Section 6: Appendix `app:portability` — Benchmark portability and object coupling -/

section Portability

/-- Appendix `app:portability`: multiplicative coupling cancels from the event-to-quiet ratio. -/
theorem portability_ratio_mul_cancel {c V_e V_q : ℝ} (hc : c ≠ 0) :
    (c * V_e) / (c * V_q) = V_e / V_q :=
  mul_div_mul_left V_e V_q hc

/-- Integral form of multiplicative coupling cancellation across event and quiet window laws. -/
theorem portability_ratio_integral_mul_cancel {Ω_e Ω_q : Type*}
    [MeasurableSpace Ω_e] [MeasurableSpace Ω_q]
    {μ_e : Measure Ω_e} {μ_q : Measure Ω_q} {γ_e : Ω_e → ℝ} {γ_q : Ω_q → ℝ}
    {c : ℝ} (hc : c ≠ 0) :
    (∫ ω, c * γ_e ω ∂μ_e) / (∫ ω, c * γ_q ω ∂μ_q) =
      (∫ ω, γ_e ω ∂μ_e) / (∫ ω, γ_q ω ∂μ_q) := by
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hc]

/-- Appendix `app:portability` first ratio inequality: dropping event gain attenuation gives
$\mathbb{E}_e[\mathrm{tr}\, H] / (a V_q + b) \le (a V_e + b) / (a V_q + b)$. -/
theorem portability_ratio_le_withinStep {Ω_e : Type*} [MeasurableSpace Ω_e]
    {μ_e : Measure Ω_e} [IsProbabilityMeasure μ_e]
    {V_e K_e : Ω_e → ℝ} {V_q a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hden : 0 < a * V_q + b)
    (hVe : Integrable V_e μ_e) (hVe_nn : 0 ≤ᵐ[μ_e] V_e)
    (hKm : AEStronglyMeasurable K_e μ_e) (hK01 : ∀ᵐ ω ∂μ_e, 0 ≤ K_e ω ∧ K_e ω ≤ 1) :
    (∫ ω, (1 - K_e ω) ^ 2 * (a * V_e ω + b) ∂μ_e) / (a * V_q + b) ≤
      (a * (∫ ω, V_e ω ∂μ_e) + b) / (a * V_q + b) := by
  rw [(integral_attenuated_affine_sub a b hVe hKm hK01).2.2]
  have hnn : 0 ≤ ∫ ω, (1 - (1 - K_e ω) ^ 2) * (a * V_e ω + b) ∂μ_e :=
    integral_nonneg_of_ae (by
      filter_upwards [hK01, hVe_nn] with ω ⟨h0, h1⟩ hV
      exact mul_nonneg (by nlinarith) (add_nonneg (mul_nonneg ha hV) hb))
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Appendix `app:portability` exact strictness condition for the first ratio inequality. -/
theorem portability_ratio_lt_withinStep_iff {Ω_e : Type*} [MeasurableSpace Ω_e]
    {μ_e : Measure Ω_e} [IsProbabilityMeasure μ_e]
    {V_e K_e : Ω_e → ℝ} {V_q a b : ℝ} (hden : 0 < a * V_q + b)
    (hVe : Integrable V_e μ_e) (hKm : AEStronglyMeasurable K_e μ_e)
    (hK01 : ∀ᵐ ω ∂μ_e, 0 ≤ K_e ω ∧ K_e ω ≤ 1) :
    (∫ ω, (1 - K_e ω) ^ 2 * (a * V_e ω + b) ∂μ_e) / (a * V_q + b) <
        (a * (∫ ω, V_e ω ∂μ_e) + b) / (a * V_q + b) ↔
      0 < ∫ ω, (1 - (1 - K_e ω) ^ 2) * (a * V_e ω + b) ∂μ_e := by
  rw [(integral_attenuated_affine_sub a b hVe hKm hK01).2.2, div_lt_div_iff_of_pos_right hden]
  constructor <;> intro h <;> linarith

/-- Appendix `app:portability` second ratio inequality:
$(a V_e + b) / (a V_q + b) \le V_e / V_q$. -/
theorem portability_withinStep_ratio_le {V_e V_q a b : ℝ}
    (hVq : 0 < V_q) (hVlt : V_q < V_e) (hb : 0 ≤ b) (hden : 0 < a * V_q + b) :
    (a * V_e + b) / (a * V_q + b) ≤ V_e / V_q := by
  rw [div_le_div_iff₀ hden hVq]; nlinarith

/-- Appendix `app:portability` exact strictness condition for the second ratio inequality:
$(a V_e + b) / (a V_q + b) < V_e / V_q \iff b > 0$. -/
theorem portability_withinStep_ratio_lt_iff {V_e V_q a b : ℝ}
    (hVq : 0 < V_q) (hVlt : V_q < V_e) (hden : 0 < a * V_q + b) :
    (a * V_e + b) / (a * V_q + b) < V_e / V_q ↔ 0 < b := by
  rw [div_lt_div_iff₀ hden hVq]; constructor <;> intro h <;> nlinarith

/-- Appendix `app:portability` constant-gain cancellation from the event-to-quiet ratio. -/
theorem portability_ratio_const_gain_cancel {K V_e V_q a b : ℝ} (hK : K ≠ 1) :
    ((1 - K) ^ 2 * (a * V_e + b)) / ((1 - K) ^ 2 * (a * V_q + b)) =
      (a * V_e + b) / (a * V_q + b) :=
  mul_div_mul_left _ _ (pow_ne_zero 2 (sub_ne_zero.mpr hK.symm))

/-- Appendix `app:portability` zero-floor contrast: constant gain $K \in (0, 1)$ with $b = 0$
preserves the uncorrected ratio $V_e / V_q$ while strictly attenuating levels and increments. -/
theorem portability_ratio_const_gain_zero_floor {K V_e V_q a : ℝ}
    (hK0 : 0 < K) (hK1 : K < 1) (ha : 0 < a) (hVq : 0 < V_q) (hVlt : V_q < V_e) :
    ((1 - K) ^ 2 * (a * V_e + 0)) / ((1 - K) ^ 2 * (a * V_q + 0)) = V_e / V_q ∧
      (1 - K) ^ 2 * (a * V_e) < a * V_e ∧
      (1 - K) ^ 2 * (a * (V_e - V_q)) < a * (V_e - V_q) := by
  have h1 : ((1 - K) ^ 2 * (a * V_e + 0)) / ((1 - K) ^ 2 * (a * V_q + 0)) = V_e / V_q := by
    rw [portability_ratio_const_gain_cancel hK1.ne, add_zero, add_zero,
      mul_div_mul_left _ _ ha.ne']
  have hKsq : (1 - K) ^ 2 < 1 := by nlinarith
  exact ⟨h1, mul_lt_of_lt_one_left (mul_pos ha (by linarith)) hKsq,
    mul_lt_of_lt_one_left (mul_pos ha (sub_pos.mpr hVlt)) hKsq⟩

end Portability

end Papers.arxiv_2609_25545
