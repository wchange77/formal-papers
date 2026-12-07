module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Bernt Øksendal, Frank Proske,
   Olena Tymoshenko, "A Kalman filter for linear systems driven by time-space Brownian sheet",
   arXiv:2407.06386, https://arxiv.org/abs/2407.06386. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06386.SignalKernelPDE
public import Papers.arxiv_2407_06386.WienerIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Linear Time-Space Filtering System, Projection Lemma, and Mean Formula

This module formalizes Sections 2, 2.1, and 3 (`\eqref{2.12a}`) of `arXiv:2407.06386`:

1. **Coefficients and `L²(P)`-valued Bochner drift operator
   (`section FilteringCoefficientsAndDrift`)**: `toNNPair`, `FilteringCoeff` encoding the standing
   bounded measurable coefficient assumptions of Section 2 with `D` bounded away from zero
   (`main.tex:211-214`), and `driftIntLp` representing `∫_0^z f(ζ) Y(ζ) dζ` in `Lp ℝ 2 P`.
2. **Picard iteration and unique continuous signal (`section SignalProcess`)**:
   `signalPicard` (`main.tex:240`), uniform factorial-squared convergence to `signalL2`, uniqueness
   `signalL2_unique`, boundary conditions, membership in `closedAffineSpan (Y₀, B₁) P`, and
   orthogonality / independence against `B₂` Wiener integrals.
3. **Observation process, §2.1 Lemmas 1–2, and mean PDE (`section ObservationAndProjection`)**:
   `obsL2` (`\eqref{obs1}`), joint Gaussianity `isGaussianProcess_signal_obs` (§2.1 Lemma 1),
   the orthogonal projection characterization `condExp_signal_eq_bestFilterL2` (§2.1 Lemma 2), the
   Pythagorean error identity `bestFilterL2_error_sq_eq` (`\eqref{5.12}`), and the exact mean
   formula `integral_signalL2_eq_riemannKernel` (`\eqref{2.12a}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace MeasureTheory

namespace Papers.arxiv_2407_06386

/-! ### 1. Filtering coefficients and `L²(P)`-valued Bochner drift integral -/

section FilteringCoefficientsAndDrift

/-- Canonical projection `(ℝ × ℝ) → ℝ≥0 × ℝ≥0` clamping each coordinate to `[0, ∞)`. -/
def toNNPair (p : ℝ × ℝ) : ℝ≥0 × ℝ≥0 :=
  (p.1.toNNReal, p.2.toNNReal)

/-- Definitional unfolding of `toNNPair`. -/
theorem toNNPair_def (p : ℝ × ℝ) : toNNPair p = (p.1.toNNReal, p.2.toNNReal) := by rfl

theorem continuous_toNNPair : Continuous toNNPair :=
  continuous_real_toNNReal.prodMap continuous_real_toNNReal

theorem measurable_toNNPair : Measurable toNNPair :=
  continuous_toNNPair.measurable

theorem toNNPair_mem_Iic_of_mem_sheetRect {z : ℝ≥0 × ℝ≥0} {p : ℝ × ℝ}
    (hp : p ∈ sheetRect z) : toNNPair p ≤ z := by
  rw [mem_sheetRect] at hp
  exact ⟨Real.toNNReal_le_iff_le_coe.mpr hp.1.2, Real.toNNReal_le_iff_le_coe.mpr hp.2.2⟩

theorem coe_toNNPair_of_mem_sheetRect {z : ℝ≥0 × ℝ≥0} {p : ℝ × ℝ}
    (hp : p ∈ sheetRect z) :
    ((toNNPair p).1 : ℝ) = p.1 ∧ ((toNNPair p).2 : ℝ) = p.2 := by
  rw [mem_sheetRect] at hp
  exact ⟨Real.coe_toNNReal p.1 hp.1.1.le, Real.coe_toNNReal p.2 hp.2.1.le⟩

theorem setIntegral_sheetRect_posQuadMeasure_eq_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : ℝ≥0 × ℝ≥0) (φ : ℝ × ℝ → E) :
    ∫ p in sheetRect z, φ p ∂posQuadMeasure =
      ∫ p in Icc (0 : ℝ) (z.1 : ℝ) ×ˢ Icc (0 : ℝ) (z.2 : ℝ), φ p ∂volume := by
  rw [posQuadMeasure_restrict_of_subset (sheetRect_subset_posQuad z), sheetRect_def,
    Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Standing deterministic coefficient data for the §2 linear time-space filtering system
(`main.tex:206-214`): bounded Borel measurable functions `F, C, G, D` on `ℝ≥0 × ℝ≥0` with `D`
bounded away from zero, together with deterministic observation boundary constant `U₀ : ℝ`. -/
structure FilteringCoeff where
  /-- Signal drift coefficient `F(t, x)` in `\eqref{signal1}`. -/
  F : ℝ≥0 × ℝ≥0 → ℝ
  /-- Signal noise diffusion coefficient `C(t, x)` in `\eqref{signal1}`. -/
  C : ℝ≥0 × ℝ≥0 → ℝ
  /-- Observation drift coefficient `G(t, x)` in `\eqref{obs1}`. -/
  G : ℝ≥0 × ℝ≥0 → ℝ
  /-- Observation noise diffusion coefficient `D(t, x)` in `\eqref{obs1}`. -/
  D : ℝ≥0 × ℝ≥0 → ℝ
  /-- Deterministic observation boundary constant `U₀` in `\eqref{obs1}`. -/
  U₀ : ℝ
  measurable_F : Measurable F
  measurable_C : Measurable C
  measurable_G : Measurable G
  measurable_D : Measurable D
  bounded_F : ∃ M : ℝ, ∀ z, |F z| ≤ M
  bounded_C : ∃ M : ℝ, ∀ z, |C z| ≤ M
  bounded_G : ∃ M : ℝ, ∀ z, |G z| ≤ M
  bounded_D : ∃ M : ℝ, ∀ z, |D z| ≤ M
  D_bounded_below : ∃ δ : ℝ, 0 < δ ∧ ∀ z, δ ≤ |D z|

namespace FilteringCoeff

private lemma exists_nonneg_bound_of {f : ℝ≥0 × ℝ≥0 → ℝ} (hf : ∃ M : ℝ, ∀ z, |f z| ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |f z| ≤ M := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, le_trans (abs_nonneg (f (0, 0))) (hM (0, 0)), hM⟩

theorem exists_nonneg_bound_F (coeff : FilteringCoeff) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |coeff.F z| ≤ M :=
  exists_nonneg_bound_of coeff.bounded_F

theorem exists_nonneg_bound_C (coeff : FilteringCoeff) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |coeff.C z| ≤ M :=
  exists_nonneg_bound_of coeff.bounded_C

theorem exists_nonneg_bound_G (coeff : FilteringCoeff) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |coeff.G z| ≤ M :=
  exists_nonneg_bound_of coeff.bounded_G

theorem exists_nonneg_bound_D (coeff : FilteringCoeff) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |coeff.D z| ≤ M :=
  exists_nonneg_bound_of coeff.bounded_D

end FilteringCoeff

/-- `L²(P)`-valued Bochner drift integral `∫_{(0, t] × (0, x]} f(ζ) • Y(ζ) dζ`. -/
def driftIntLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℝ≥0 × ℝ≥0 → ℝ) (Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P) (z : ℝ≥0 × ℝ≥0) : Lp ℝ 2 P :=
  ∫ p in sheetRect z, f (toNNPair p) • Y (toNNPair p) ∂posQuadMeasure

/-- Definitional unfolding of `driftIntLp`. -/
theorem driftIntLp_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℝ≥0 × ℝ≥0 → ℝ) (Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P) (z : ℝ≥0 × ℝ≥0) :
    driftIntLp f Y z =
      ∫ p in sheetRect z, f (toNNPair p) • Y (toNNPair p) ∂posQuadMeasure := by rfl

theorem stronglyMeasurable_toNNPair_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ≥0 × ℝ≥0 → ℝ} (hf : Measurable f) {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} (hY : Continuous Y) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦ f (toNNPair p) • Y (toNNPair p)) :=
  (hf.comp measurable_toNNPair).stronglyMeasurable.smul
    (hY.comp continuous_toNNPair).stronglyMeasurable

theorem integrableOn_driftIntLp_of_continuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ≥0 × ℝ≥0 → ℝ} (hf : Measurable f) {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} (hY : Continuous Y)
    (z : ℝ≥0 × ℝ≥0) {M C : ℝ} (hM : ∀ u ≤ z, |f u| ≤ M) (hC : ∀ u ≤ z, ‖Y u‖ ≤ C) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f (toNNPair p) • Y (toNNPair p))
      (sheetRect z) posQuadMeasure := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f z)) (hM z le_rfl)
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (Y z)) (hC z le_rfl)
  have hfin : HasFiniteIntegral (fun _ : ℝ × ℝ ↦ M * C)
      (posQuadMeasure.restrict (sheetRect z)) :=
    (integrableOn_const (C := M * C) (posQuadMeasure_sheetRect_ne_top z)).hasFiniteIntegral
  refine ⟨(stronglyMeasurable_toNNPair_smul hf hY).aestronglyMeasurable.restrict, hfin.mono' ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_sheetRect z)] with p hp
  have hpz := toNNPair_mem_Iic_of_mem_sheetRect hp
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hM _ hpz) (hC _ hpz) (norm_nonneg _) hM0

theorem integrableOn_driftIntLp_of_continuous_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℝ≥0 × ℝ≥0 → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ u, |f u| ≤ M)
    {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} (hY : Continuous Y) (z : ℝ≥0 × ℝ≥0) :
    IntegrableOn (fun p : ℝ × ℝ ↦ f (toNNPair p) • Y (toNNPair p))
      (sheetRect z) posQuadMeasure := by
  have hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) z) := by
    have heq : Icc (0 : ℝ≥0 × ℝ≥0) z = Icc 0 z.1 ×ˢ Icc 0 z.2 := by
      ext u; simp [Prod.le_def]
    rw [heq]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hY.continuousOn
  exact integrableOn_driftIntLp_of_continuous hf hY z (fun u _ ↦ hM u)
    fun u hu ↦ hC u ⟨⟨bot_le, bot_le⟩, hu⟩

theorem norm_driftIntLp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ≥0 × ℝ≥0 → ℝ} {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} (z : ℝ≥0 × ℝ≥0) {M C : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ u ≤ z, |f u| ≤ M) (hC : ∀ u ≤ z, ‖Y u‖ ≤ C) :
    ‖driftIntLp f Y z‖ ≤ M * C * ((z.1 : ℝ) * (z.2 : ℝ)) := by
  rw [driftIntLp_def]
  have hfin : IsFiniteMeasure (posQuadMeasure.restrict (sheetRect z)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (posQuadMeasure_sheetRect_ne_top z).lt_top⟩
  have hbd : ∀ᵐ p ∂(posQuadMeasure.restrict (sheetRect z)),
      ‖f (toNNPair p) • Y (toNNPair p)‖ ≤ M * C := by
    filter_upwards [ae_restrict_mem (measurableSet_sheetRect z)] with p hp
    have hpz := toNNPair_mem_Iic_of_mem_sheetRect hp
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hM _ hpz) (hC _ hpz) (norm_nonneg _) hM0
  have hle := norm_integral_le_of_norm_le_const hbd
  have hvol : (posQuadMeasure.restrict (sheetRect z)).real univ = (z.1 : ℝ) * (z.2 : ℝ) := by
    have hmul : (0 : ℝ) ≤ (z.1 : ℝ) * (z.2 : ℝ) := by positivity
    rw [measureReal_def, Measure.restrict_apply_univ,
      posQuadMeasure_apply_of_subset (sheetRect_subset_posQuad z), volume_sheetRect,
      ENNReal.toReal_ofReal hmul]
  rwa [hvol] at hle

@[simp]
theorem driftIntLp_zero_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℝ≥0 × ℝ≥0 → ℝ) (Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P) (x : ℝ≥0) :
    driftIntLp f Y (0, x) = 0 := by
  rw [driftIntLp_def]
  have h0 : posQuadMeasure (sheetRect (0, x)) = 0 := by
    rw [posQuadMeasure_apply_of_subset (sheetRect_subset_posQuad _), volume_sheetRect]
    simp
  exact setIntegral_measure_zero _ h0

@[simp]
theorem driftIntLp_zero_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℝ≥0 × ℝ≥0 → ℝ) (Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P) (t : ℝ≥0) :
    driftIntLp f Y (t, 0) = 0 := by
  rw [driftIntLp_def]
  have h0 : posQuadMeasure (sheetRect (t, 0)) = 0 := by
    rw [posQuadMeasure_apply_of_subset (sheetRect_subset_posQuad _), volume_sheetRect]
    simp
  exact setIntegral_measure_zero _ h0

theorem driftIntLp_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (f : ℝ≥0 × ℝ≥0 → ℝ) {Y₁ Y₂ : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} (z : ℝ≥0 × ℝ≥0)
    (h1 : IntegrableOn (fun p ↦ f (toNNPair p) • Y₁ (toNNPair p)) (sheetRect z) posQuadMeasure)
    (h2 : IntegrableOn (fun p ↦ f (toNNPair p) • Y₂ (toNNPair p)) (sheetRect z) posQuadMeasure) :
    driftIntLp f Y₁ z - driftIntLp f Y₂ z = driftIntLp f (fun w ↦ Y₁ w - Y₂ w) z := by
  rw [driftIntLp_def, driftIntLp_def, driftIntLp_def, ← integral_sub h1 h2]
  refine setIntegral_congr_fun (measurableSet_sheetRect z) fun p _ ↦ ?_
  rw [← smul_sub]

private lemma posQuadMeasure_coord_line_union_zero' (z : ℝ≥0 × ℝ≥0) :
    posQuadMeasure ({p : ℝ × ℝ | p.1 = (z.1 : ℝ)} ∪ {p : ℝ × ℝ | p.2 = (z.2 : ℝ)}) = 0 := by
  have h1 : volume {p : ℝ × ℝ | p.1 = (z.1 : ℝ)} = 0 := by
    have hs : {p : ℝ × ℝ | p.1 = (z.1 : ℝ)} = {(z.1 : ℝ)} ×ˢ univ := by ext ⟨x, y⟩; simp
    rw [hs, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h2 : volume {p : ℝ × ℝ | p.2 = (z.2 : ℝ)} = 0 := by
    have hs : {p : ℝ × ℝ | p.2 = (z.2 : ℝ)} = univ ×ˢ {(z.2 : ℝ)} := by ext ⟨x, y⟩; simp
    rw [hs, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  refine le_antisymm ?_ bot_le
  calc posQuadMeasure ({p : ℝ × ℝ | p.1 = (z.1 : ℝ)} ∪ {p : ℝ × ℝ | p.2 = (z.2 : ℝ)})
      ≤ volume ({p : ℝ × ℝ | p.1 = (z.1 : ℝ)} ∪ {p : ℝ × ℝ | p.2 = (z.2 : ℝ)}) := by
        rw [posQuadMeasure_def]
        exact Measure.restrict_apply_le _ _
    _ ≤ volume {p : ℝ × ℝ | p.1 = (z.1 : ℝ)} + volume {p : ℝ × ℝ | p.2 = (z.2 : ℝ)} :=
        measure_union_le _ _
    _ = 0 := by rw [h1, h2, add_zero]

/-- Continuity of `z ↦ driftIntLp f Y z` when `f` is bounded measurable and `Y` is continuous. -/
theorem continuous_driftIntLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ≥0 × ℝ≥0 → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ u, |f u| ≤ M)
    {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} (hY : Continuous Y) :
    Continuous (driftIntLp f Y) := by
  rw [continuous_iff_seqContinuous]
  intro u z huz
  have h1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 z.1) := continuous_fst.continuousAt.tendsto.comp huz
  have h2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 z.2) := continuous_snd.continuousAt.tendsto.comp huz
  let Z : ℝ≥0 × ℝ≥0 := (z.1 + 1, z.2 + 1)
  have hu_le : ∀ᶠ n in atTop, u n ≤ Z := by
    filter_upwards [h1 (Iio_mem_nhds (lt_add_one z.1)), h2 (Iio_mem_nhds (lt_add_one z.2))]
      with n hn1 hn2
    exact ⟨hn1.le, hn2.le⟩
  have hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) Z) := by
    have heq : Icc (0 : ℝ≥0 × ℝ≥0) Z = Icc 0 Z.1 ×ˢ Icc 0 Z.2 := by
      ext w; simp [Prod.le_def]
    rw [heq]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hY.continuousOn
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f Z)) (hM Z)
  let g : ℝ × ℝ → Lp ℝ 2 P := fun p ↦ f (toNNPair p) • Y (toNNPair p)
  let Fseq : ℕ → ℝ × ℝ → Lp ℝ 2 P := fun n p ↦ (sheetRect (u n)).indicator g p
  let Fz : ℝ × ℝ → Lp ℝ 2 P := (sheetRect z).indicator g
  let bound : ℝ × ℝ → ℝ := (sheetRect Z).indicator fun _ ↦ M * C
  have hg_sm : StronglyMeasurable g := stronglyMeasurable_toNNPair_smul hf hY
  have hF_meas (n : ℕ) : AEStronglyMeasurable (Fseq n) posQuadMeasure :=
    (hg_sm.indicator (measurableSet_sheetRect (u n))).aestronglyMeasurable
  have hbound_int : Integrable bound posQuadMeasure :=
    (integrableOn_const (C := M * C) (posQuadMeasure_sheetRect_ne_top Z)).integrable_indicator
      (measurableSet_sheetRect Z)
  have hbound_le : ∀ᶠ n in atTop, ∀ᵐ p ∂posQuadMeasure, ‖Fseq n p‖ ≤ bound p := by
    filter_upwards [hu_le] with n hn
    refine ae_of_all _ fun p ↦ ?_
    dsimp only [Fseq, bound]
    by_cases hpZ : p ∈ sheetRect Z
    · rw [indicator_of_mem hpZ]
      have hp_le : toNNPair p ≤ Z := toNNPair_mem_Iic_of_mem_sheetRect hpZ
      have hg_bd : ‖g p‖ ≤ M * C := by
        dsimp only [g]
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hM _) (hC _ ⟨⟨bot_le, bot_le⟩, hp_le⟩) (norm_nonneg _) hM0
      by_cases hpn : p ∈ sheetRect (u n)
      · rwa [indicator_of_mem hpn]
      · rw [indicator_of_notMem hpn, norm_zero]
        exact le_trans (norm_nonneg _) hg_bd
    · have hpn : p ∉ sheetRect (u n) := fun h ↦ hpZ (sheetRect_mono hn h)
      simp [hpZ, hpn]
  have hlim_ae : ∀ᵐ p ∂posQuadMeasure, Tendsto (fun n ↦ Fseq n p) atTop (𝓝 (Fz p)) := by
    have hnull : ∀ᵐ p ∂posQuadMeasure,
        p ∉ ({p : ℝ × ℝ | p.1 = (z.1 : ℝ)} ∪ {p : ℝ × ℝ | p.2 = (z.2 : ℝ)}) := by
      simp only [ae_iff, not_not]
      exact posQuadMeasure_coord_line_union_zero' z
    filter_upwards [hnull] with p hp
    simp only [mem_union, Set.mem_ofPred_eq, not_or] at hp
    have hev : ∀ᶠ n in atTop, Fseq n p = Fz p := by
      have h1' : Tendsto (fun n ↦ ((u n).1 : ℝ)) atTop (𝓝 (z.1 : ℝ)) :=
        NNReal.continuous_coe.continuousAt.tendsto.comp h1
      have h2' : Tendsto (fun n ↦ ((u n).2 : ℝ)) atTop (𝓝 (z.2 : ℝ)) :=
        NNReal.continuous_coe.continuousAt.tendsto.comp h2
      have hev1 : ∀ᶠ n in atTop,
          p.1 ∈ Ioc (0 : ℝ) ((u n).1 : ℝ) ↔ p.1 ∈ Ioc (0 : ℝ) (z.1 : ℝ) := by
        rcases lt_or_gt_of_ne hp.1 with hlt | hgt
        · filter_upwards [h1' (Ioi_mem_nhds hlt)] with n hn
          simp [mem_Ioc, hlt.le, hn.le]
        · filter_upwards [h1' (Iio_mem_nhds hgt)] with n hn
          simp [mem_Ioc, hgt.not_ge, hn.not_ge]
      have hev2 : ∀ᶠ n in atTop,
          p.2 ∈ Ioc (0 : ℝ) ((u n).2 : ℝ) ↔ p.2 ∈ Ioc (0 : ℝ) (z.2 : ℝ) := by
        rcases lt_or_gt_of_ne hp.2 with hlt | hgt
        · filter_upwards [h2' (Ioi_mem_nhds hlt)] with n hn
          simp [mem_Ioc, hlt.le, hn.le]
        · filter_upwards [h2' (Iio_mem_nhds hgt)] with n hn
          simp [mem_Ioc, hgt.not_ge, hn.not_ge]
      filter_upwards [hev1, hev2] with n hn1 hn2
      have hm : p ∈ sheetRect (u n) ↔ p ∈ sheetRect z := by
        rw [mem_sheetRect, mem_sheetRect, hn1, hn2]
      by_cases hmem : p ∈ sheetRect z
      · simp [Fseq, Fz, hmem, hm.mpr hmem]
      · simp [Fseq, Fz, hmem, mt hm.mp hmem]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend := tendsto_integral_filter_of_dominated_convergence bound (.of_forall hF_meas)
    hbound_le hbound_int hlim_ae
  have hL : (fun n ↦ ∫ p, Fseq n p ∂posQuadMeasure) =
      fun n ↦ driftIntLp f Y (u n) := funext fun n ↦ by
    dsimp only [Fseq, g, driftIntLp]
    rw [integral_indicator (measurableSet_sheetRect (u n))]
  have hR : ∫ p, Fz p ∂posQuadMeasure = driftIntLp f Y z := by
    dsimp only [Fz, g, driftIntLp]
    rw [integral_indicator (measurableSet_sheetRect z)]
  change Tendsto (fun n ↦ driftIntLp f Y (u n)) atTop (𝓝 (driftIntLp f Y z))
  rwa [hL, hR] at htend

/-- Inner product of `driftIntLp f Y z` against any fixed `W : Lp ℝ 2 P`. -/
theorem inner_driftIntLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ≥0 × ℝ≥0 → ℝ} {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} {z : ℝ≥0 × ℝ≥0}
    (hint : IntegrableOn (fun p ↦ f (toNNPair p) • Y (toNNPair p))
      (sheetRect z) posQuadMeasure) (W : Lp ℝ 2 P) :
    ⟪driftIntLp f Y z, W⟫_ℝ =
      ∫ p in sheetRect z, f (toNNPair p) * ⟪Y (toNNPair p), W⟫_ℝ ∂posQuadMeasure := by
  let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ W
  have hcomp := L.integral_comp_comm hint
  have hrew : (fun p ↦ L (f (toNNPair p) • Y (toNNPair p))) =
      fun p ↦ f (toNNPair p) * ⟪Y (toNNPair p), W⟫_ℝ := funext fun p ↦ by
    simp only [L, map_smul, innerSL_apply_apply, smul_eq_mul, real_inner_comm]
  rw [driftIntLp_def, real_inner_comm]
  change L (∫ p in sheetRect z, f (toNNPair p) • Y (toNNPair p) ∂posQuadMeasure) = _
  rw [← hcomp, ← hrew]

/-- Expectation of `driftIntLp f Y z`. -/
theorem integral_driftIntLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℝ≥0 × ℝ≥0 → ℝ} {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} {z : ℝ≥0 × ℝ≥0}
    (hint : IntegrableOn (fun p ↦ f (toNNPair p) • Y (toNNPair p))
      (sheetRect z) posQuadMeasure) :
    ∫ ω, (driftIntLp f Y z : Ω → ℝ) ω ∂P =
      ∫ p in sheetRect z,
        f (toNNPair p) * (∫ ω, (Y (toNNPair p) : Ω → ℝ) ω ∂P) ∂posQuadMeasure := by
  have hint_Lp (V : Lp ℝ 2 P) : ∫ ω, (V : Ω → ℝ) ω ∂P = ⟪V, Lp.const 2 P (1 : ℝ)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
    rw [h1]; simp
  rw [hint_Lp, inner_driftIntLp hint]
  refine setIntegral_congr_fun (measurableSet_sheetRect z) fun p _ ↦ ?_
  rw [hint_Lp]

/-- A Bochner drift integral `driftIntLp f Y z` remains in any closed submodule `K` containing
all `Y u` (`u ≤ z`). -/
theorem driftIntLp_mem_closedSubmodule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : Submodule ℝ (Lp ℝ 2 P)} (hK : IsClosed (K : Set (Lp ℝ 2 P)))
    {f : ℝ≥0 × ℝ≥0 → ℝ} {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} {z : ℝ≥0 × ℝ≥0}
    (hint : IntegrableOn (fun p ↦ f (toNNPair p) • Y (toNNPair p)) (sheetRect z) posQuadMeasure)
    (hmem : ∀ u ≤ z, Y u ∈ K) :
    driftIntLp f Y z ∈ K := by
  rw [← hK.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.mem_orthogonal]
  intro W hW
  rw [real_inner_comm, inner_driftIntLp hint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
  have hY_W : ⟪Y (toNNPair p), W⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal K W).mp hW _ (hmem _ (toNNPair_mem_Iic_of_mem_sheetRect hp))
  rw [hY_W, mul_zero]

end FilteringCoefficientsAndDrift

/-! ### 2. Signal Picard iteration and unique solution `signalL2` -/

section SignalProcess

/-- Picard iterates `Y_k(z)` (`main.tex:240`) in `Lp ℝ 2 P`. -/
def signalPicard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) :
    ℕ → ℝ≥0 × ℝ≥0 → Lp ℝ 2 P
  | 0, _ => hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  | k + 1, z =>
      hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ +
        driftIntLp coeff.F (signalPicard hN coeff k) z +
        sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p))

@[simp]
theorem signalPicard_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    signalPicard hN coeff 0 z = hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ := by rfl

theorem signalPicard_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (k : ℕ)
    (z : ℝ≥0 × ℝ≥0) :
    signalPicard hN coeff (k + 1) z =
      hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ +
        driftIntLp coeff.F (signalPicard hN coeff k) z +
        sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p)) := by rfl

private lemma memLp_sheetRect_evalNN {f : ℝ≥0 × ℝ≥0 → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ u, |f u| ≤ M) (z : ℝ≥0 × ℝ≥0) :
    MemLp ((sheetRect z).indicator fun p ↦ f (toNNPair p)) 2 posQuadMeasure :=
  memLp_indicator_sheetRect_of_bounded z
    (hf.comp measurable_toNNPair).aestronglyMeasurable.restrict
    fun p _ ↦ hM (toNNPair p)

/-- Continuity of each Picard iterate `signalPicard hN coeff k`. -/
theorem continuous_signalPicard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (k : ℕ) :
    Continuous (signalPicard hN coeff k) := by
  obtain ⟨M_F, _, hF⟩ := coeff.exists_nonneg_bound_F
  obtain ⟨M_C, _, hC⟩ := coeff.exists_nonneg_bound_C
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
      refine (continuous_const.add (continuous_driftIntLp coeff.measurable_F hF ih)).add ?_
      exact continuous_sheetWienerInt hN.sheet₁ fun z ↦
        memLp_sheetRect_evalNN coeff.measurable_C hC z

private lemma norm_sheetWienerInt_eval_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hB : IsTwoParamBrownianSheet B P)
    {f : ℝ≥0 × ℝ≥0 → ℝ} (hf : Measurable f) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u, |f u| ≤ M)
    (z : ℝ≥0 × ℝ≥0) :
    ‖sheetWienerInt hB z (fun p ↦ f (toNNPair p))‖ ≤ M * Real.sqrt ((z.1 : ℝ) * (z.2 : ℝ)) := by
  have hmem := memLp_sheetRect_evalNN hf hM z
  have hsq : ‖sheetWienerInt hB z (fun p ↦ f (toNNPair p))‖ ^ 2 ≤
      (M * Real.sqrt ((z.1 : ℝ) * (z.2 : ℝ))) ^ 2 := by
    have hsqrt_sq : Real.sqrt ((z.1 : ℝ) * (z.2 : ℝ)) ^ 2 = (z.1 : ℝ) * (z.2 : ℝ) :=
      Real.sq_sqrt (by positivity)
    rw [norm_sheetWienerInt_sq hB hmem, mul_pow, hsqrt_sq]
    have hfin : IsFiniteMeasure (posQuadMeasure.restrict (sheetRect z)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (posQuadMeasure_sheetRect_ne_top z).lt_top⟩
    have hle : ∫ p in sheetRect z, (f (toNNPair p)) ^ 2 ∂posQuadMeasure ≤
        ∫ _ in sheetRect z, M ^ 2 ∂posQuadMeasure := by
      refine integral_mono_ae ?_ (integrable_const (M ^ 2)) ?_
      · refine (hmem.integrable_sq.mono_measure Measure.restrict_le_self).congr ?_
        filter_upwards [ae_restrict_mem (measurableSet_sheetRect z)] with p hp
        simp [indicator_of_mem hp]
      · filter_upwards [ae_restrict_mem (measurableSet_sheetRect z)] with p _
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg hM0] using hM (toNNPair p))
    have hvol : ∫ _ in sheetRect z, M ^ 2 ∂posQuadMeasure = M ^ 2 * ((z.1 : ℝ) * (z.2 : ℝ)) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def,
        posQuadMeasure_apply_of_subset (sheetRect_subset_posQuad z), volume_sheetRect,
        ENNReal.toReal_ofReal (by positivity), mul_comm]
    exact hle.trans_eq hvol
  exact le_of_sq_le_sq hsq (mul_nonneg hM0 (Real.sqrt_nonneg _))

private lemma setIntegral_sheetRect_pow_mul (z : ℝ≥0 × ℝ≥0) (k : ℕ) :
    ∫ p in sheetRect z, p.1 ^ k * p.2 ^ k ∂posQuadMeasure =
      ((z.1 : ℝ) ^ (k + 1) * (z.2 : ℝ) ^ (k + 1)) / ((k + 1 : ℝ) ^ 2) := by
  rw [posQuadMeasure_restrict_of_subset (sheetRect_subset_posQuad z), sheetRect_def,
    Measure.volume_eq_prod, setIntegral_prod_mul (fun u : ℝ ↦ u ^ k) (fun v : ℝ ↦ v ^ k)]
  have h1D (a : ℝ≥0) : ∫ u in Ioc (0 : ℝ) (a : ℝ), u ^ k ∂volume =
      (a : ℝ) ^ (k + 1) / (k + 1 : ℝ) := by
    rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg a), integral_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero]
  rw [h1D z.1, h1D z.2]
  field_simp

private lemma fact_le_fact_sq' (k : ℕ) : (Nat.factorial k : ℝ) ≤ (Nat.factorial k : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  nlinarith

private lemma signalPicard_norm_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (Z : ℝ≥0 × ℝ≥0) :
    ∃ (M_F K₀ : ℝ), 0 ≤ M_F ∧ 0 ≤ K₀ ∧ (∀ u, |coeff.F u| ≤ M_F) ∧
      ∀ (k : ℕ) (z : ℝ≥0 × ℝ≥0), z ≤ Z →
        ‖signalPicard hN coeff (k + 1) z - signalPicard hN coeff k z‖ ≤
          K₀ * (M_F * (z.1 : ℝ) * (z.2 : ℝ)) ^ k / (Nat.factorial k : ℝ) ^ 2 := by
  obtain ⟨M_F, hMF0, hF⟩ := coeff.exists_nonneg_bound_F
  obtain ⟨M_C, hMC0, hC⟩ := coeff.exists_nonneg_bound_C
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  let K₀ : ℝ := M_F * ‖Y₀Lp‖ * ((Z.1 : ℝ) * (Z.2 : ℝ)) +
    M_C * Real.sqrt ((Z.1 : ℝ) * (Z.2 : ℝ))
  have hK₀ : 0 ≤ K₀ := by positivity
  refine ⟨M_F, K₀, hMF0, hK₀, hF, fun k ↦ ?_⟩
  induction k with
  | zero =>
      intro z hz
      rw [signalPicard_succ, signalPicard_zero]
      have hdiff : Y₀Lp + driftIntLp coeff.F (signalPicard hN coeff 0) z +
          sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p)) - Y₀Lp =
          driftIntLp coeff.F (signalPicard hN coeff 0) z +
          sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p)) := by abel
      rw [hdiff, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, one_pow, div_one]
      have h1 : ‖driftIntLp coeff.F (signalPicard hN coeff 0) z‖ ≤
          M_F * ‖Y₀Lp‖ * ((Z.1 : ℝ) * (Z.2 : ℝ)) := by
        refine (norm_driftIntLp_le z hMF0 (fun u _ ↦ hF u) (C := ‖Y₀Lp‖)
          (fun _ _ ↦ le_rfl)).trans ?_
        have hzx : (z.1 : ℝ) * (z.2 : ℝ) ≤ (Z.1 : ℝ) * (Z.2 : ℝ) :=
          mul_le_mul (NNReal.coe_le_coe.mpr hz.1) (NNReal.coe_le_coe.mpr hz.2) z.2.2 Z.1.2
        exact mul_le_mul_of_nonneg_left hzx (mul_nonneg hMF0 (norm_nonneg _))
      have h2 : ‖sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p))‖ ≤
          M_C * Real.sqrt ((Z.1 : ℝ) * (Z.2 : ℝ)) := by
        refine (norm_sheetWienerInt_eval_le hN.sheet₁ coeff.measurable_C hMC0 hC z).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hMC0
        exact mul_le_mul (NNReal.coe_le_coe.mpr hz.1) (NNReal.coe_le_coe.mpr hz.2) z.2.2 Z.1.2
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
  | succ k ih =>
      intro z hz
      have hint1 := integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_F hF
        (continuous_signalPicard hN coeff (k + 1)) z
      have hint0 := integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_F hF
        (continuous_signalPicard hN coeff k) z
      have hsub : signalPicard hN coeff (k + 2) z - signalPicard hN coeff (k + 1) z =
          driftIntLp coeff.F (fun w ↦ signalPicard hN coeff (k + 1) w -
            signalPicard hN coeff k w) z := by
        rw [signalPicard_succ, signalPicard_succ]
        have heq : (Y₀Lp + driftIntLp coeff.F (signalPicard hN coeff (k + 1)) z +
            sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p))) -
            (Y₀Lp + driftIntLp coeff.F (signalPicard hN coeff k) z +
              sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p))) =
            driftIntLp coeff.F (signalPicard hN coeff (k + 1)) z -
              driftIntLp coeff.F (signalPicard hN coeff k) z := by abel
        rw [heq, driftIntLp_sub coeff.F z hint1 hint0]
      rw [hsub, driftIntLp_def]
      let Ck : ℝ := K₀ * M_F ^ (k + 1) / (Nat.factorial k : ℝ) ^ 2
      have hC_int : IntegrableOn (fun p : ℝ × ℝ ↦ Ck * (p.1 ^ k * p.2 ^ k))
          (sheetRect z) posQuadMeasure := by
        have hcont : Continuous fun p : ℝ × ℝ ↦ Ck * (p.1 ^ k * p.2 ^ k) := by fun_prop
        have hint_icc : IntegrableOn (fun p : ℝ × ℝ ↦ Ck * (p.1 ^ k * p.2 ^ k))
            (Icc (0 : ℝ) z.1 ×ˢ Icc (0 : ℝ) z.2) volume :=
          hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        rw [IntegrableOn, posQuadMeasure_restrict_of_subset (sheetRect_subset_posQuad z)]
        refine hint_icc.mono_set ?_
        rw [sheetRect_def]
        exact prod_subset_prod_iff.mpr (Or.inl ⟨Ioc_subset_Icc_self, Ioc_subset_Icc_self⟩)
      have hint_sub : IntegrableOn
          (fun p ↦ coeff.F (toNNPair p) • (signalPicard hN coeff (k + 1) (toNNPair p) -
            signalPicard hN coeff k (toNNPair p)))
          (sheetRect z) posQuadMeasure :=
        integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_F hF
          ((continuous_signalPicard hN coeff (k + 1)).sub (continuous_signalPicard hN coeff k)) z
      have hint_le : ‖∫ p in sheetRect z, coeff.F (toNNPair p) •
            (signalPicard hN coeff (k + 1) (toNNPair p) -
              signalPicard hN coeff k (toNNPair p)) ∂posQuadMeasure‖ ≤
          ∫ p in sheetRect z, Ck * (p.1 ^ k * p.2 ^ k) ∂posQuadMeasure := by
        refine norm_integral_le_of_norm_le hC_int ?_
        filter_upwards [ae_restrict_mem (measurableSet_sheetRect z)] with p hp
        have hpz := toNNPair_mem_Iic_of_mem_sheetRect hp
        have hcoe := coe_toNNPair_of_mem_sheetRect hp
        have hih := ih (toNNPair p) (hpz.trans hz)
        rw [hcoe.1, hcoe.2] at hih
        rw [norm_smul, Real.norm_eq_abs]
        calc |coeff.F (toNNPair p)| *
              ‖signalPicard hN coeff (k + 1) (toNNPair p) -
                signalPicard hN coeff k (toNNPair p)‖
            ≤ M_F * (K₀ * (M_F * p.1 * p.2) ^ k / (Nat.factorial k : ℝ) ^ 2) :=
              mul_le_mul (hF _) hih (norm_nonneg _) hMF0
          _ = Ck * (p.1 ^ k * p.2 ^ k) := by
              simp only [Ck, mul_pow, pow_succ']; ring
      have heval : ∫ p in sheetRect z, Ck * (p.1 ^ k * p.2 ^ k) ∂posQuadMeasure =
          K₀ * (M_F * (z.1 : ℝ) * (z.2 : ℝ)) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ^ 2 := by
        rw [integral_const_mul, setIntegral_sheetRect_pow_mul z k]
        have hfac : (Nat.factorial (k + 1) : ℝ) = (k + 1 : ℝ) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [hfac, mul_pow]
        simp only [Ck, mul_pow]
        field_simp
      exact hint_le.trans_eq heval

/-- Canonical continuous `L²(P)` solution `Y(z)` of the §2 signal equation `\eqref{signal1}`
defined via unconditionally convergent Picard telescoping series. -/
def signalL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) : Lp ℝ 2 P :=
  signalPicard hN coeff 0 z +
    ∑' k : ℕ, (signalPicard hN coeff (k + 1) z - signalPicard hN coeff k z)

/-- Measurable real-valued process representative of `signalL2 hN coeff z`. -/
def signalProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) (ω : Ω) : ℝ :=
  (signalL2 hN coeff z : Ω → ℝ) ω

theorem signalProc_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) (ω : Ω) :
    signalProc hN coeff z ω = (signalL2 hN coeff z : Ω → ℝ) ω := by rfl

theorem signalL2_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    signalL2 hN coeff z = signalPicard hN coeff 0 z +
      ∑' k : ℕ, (signalPicard hN coeff (k + 1) z - signalPicard hN coeff k z) := by rfl

theorem summable_norm_signalPicard_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (Z : ℝ≥0 × ℝ≥0) :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ Summable a ∧
      ∀ (k : ℕ) (z : ℝ≥0 × ℝ≥0), z ≤ Z →
        ‖signalPicard hN coeff (k + 1) z - signalPicard hN coeff k z‖ ≤ a k := by
  obtain ⟨M_F, K₀, hMF0, hK₀, _, hbd⟩ := signalPicard_norm_sub_le hN coeff Z
  let r : ℝ := M_F * (Z.1 : ℝ) * (Z.2 : ℝ)
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg hMF0 Z.1.2) Z.2.2
  let a : ℕ → ℝ := fun k ↦ K₀ * r ^ k / (Nat.factorial k : ℝ) ^ 2
  have ha0 (k : ℕ) : 0 ≤ a k := div_nonneg (mul_nonneg hK₀ (pow_nonneg hr k)) (by positivity)
  have ha_sum : Summable a := by
    refine Summable.of_nonneg_of_le ha0 (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial r).mul_left K₀)
    dsimp only [a]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg hr k) (by positivity) (fact_le_fact_sq' k)) hK₀
  refine ⟨a, ha0, ha_sum, fun k z hz ↦ (hbd k z hz).trans ?_⟩
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ k) hK₀)
    (by positivity)
  · exact mul_nonneg (mul_nonneg hMF0 z.1.2) z.2.2
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hz.1) hMF0)
      (NNReal.coe_le_coe.mpr hz.2) z.2.2 (mul_nonneg hMF0 Z.1.2)

theorem tendsto_signalPicard {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    Tendsto (fun k ↦ signalPicard hN coeff k z) atTop (𝓝 (signalL2 hN coeff z)) := by
  obtain ⟨a, _, ha_sum, hbd⟩ := summable_norm_signalPicard_sub hN coeff z
  have hsum_norm : Summable (fun k ↦ ‖signalPicard hN coeff (k + 1) z -
      signalPicard hN coeff k z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbd k z le_rfl) ha_sum
  have hsum := hsum_norm.of_norm
  have htend := hsum.hasSum.tendsto_sum_nat
  have hpart (k : ℕ) :
      (∑ i ∈ Finset.range k, (signalPicard hN coeff (i + 1) z - signalPicard hN coeff i z)) =
        signalPicard hN coeff k z - signalPicard hN coeff 0 z :=
    Finset.sum_range_sub (fun i ↦ signalPicard hN coeff i z) k
  simp_rw [hpart] at htend
  have htend' := htend.const_add (signalPicard hN coeff 0 z)
  simpa [signalL2_def] using htend'

private lemma tendsto_tsum_nat_add_zero {a : ℕ → ℝ} (ha : Summable a) :
    Tendsto (fun n ↦ ∑' k : ℕ, a (n + k)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ (∑' i, a i) - ∑ i ∈ Finset.range n, a i) atTop
      (𝓝 ((∑' i, a i) - ∑' i, a i)) :=
    tendsto_const_nhds.sub ha.hasSum.tendsto_sum_nat
  rw [sub_self] at h1
  refine h1.congr fun n ↦ ?_
  have hsplit := ha.sum_add_tsum_nat_add n
  have hrew : (∑' k : ℕ, a (k + n)) = ∑' k : ℕ, a (n + k) :=
    tsum_congr fun k ↦ by rw [add_comm k n]
  linarith

theorem norm_signalL2_sub_signalPicard_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (Z : ℝ≥0 × ℝ≥0) :
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ Summable a ∧
      ∀ (n : ℕ) (z : ℝ≥0 × ℝ≥0), z ≤ Z →
        ‖signalL2 hN coeff z - signalPicard hN coeff n z‖ ≤ ∑' k : ℕ, a (n + k) := by
  obtain ⟨a, ha0, ha_sum, hbd⟩ := summable_norm_signalPicard_sub hN coeff Z
  refine ⟨a, ha0, ha_sum, fun n z hz ↦ ?_⟩
  have hsum_norm : Summable (fun k ↦ ‖signalPicard hN coeff (k + 1) z -
      signalPicard hN coeff k z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbd k z hz) ha_sum
  have hsum := hsum_norm.of_norm
  have hsplit := hsum.sum_add_tsum_nat_add n
  rw [Finset.sum_range_sub (fun i ↦ signalPicard hN coeff i z) n] at hsplit
  have hsub : signalL2 hN coeff z - signalPicard hN coeff n z =
      ∑' k : ℕ, (signalPicard hN coeff (n + k + 1) z - signalPicard hN coeff (n + k) z) := by
    have hrew : (∑' k : ℕ, (signalPicard hN coeff (k + n + 1) z -
          signalPicard hN coeff (k + n) z)) =
        ∑' k : ℕ, (signalPicard hN coeff (n + k + 1) z - signalPicard hN coeff (n + k) z) :=
      tsum_congr fun k ↦ by rw [add_comm k n]
    rw [signalL2_def, ← hsplit, hrew]
    abel
  rw [hsub]
  have hfn_norm : (fun k : ℕ ↦ ‖signalPicard hN coeff (n + k + 1) z -
        signalPicard hN coeff (n + k) z‖) =
      fun k : ℕ ↦ ‖signalPicard hN coeff (k + n + 1) z - signalPicard hN coeff (k + n) z‖ :=
    funext fun k ↦ by rw [add_comm n k]
  have hsum_shift : Summable (fun k : ℕ ↦ ‖signalPicard hN coeff (n + k + 1) z -
      signalPicard hN coeff (n + k) z‖) := by
    rw [hfn_norm]
    exact (summable_nat_add_iff n).mpr hsum_norm
  have hfn_a : (fun k : ℕ ↦ a (n + k)) = fun k : ℕ ↦ a (k + n) :=
    funext fun k ↦ by rw [add_comm n k]
  have ha_shift : Summable (fun k : ℕ ↦ a (n + k)) := by
    rw [hfn_a]
    exact (summable_nat_add_iff n).mpr ha_sum
  refine (norm_tsum_le_tsum_norm hsum_shift).trans ?_
  exact hsum_shift.tsum_le_tsum (fun k ↦ hbd (n + k) z hz) ha_shift

/-- Continuity of `signalL2 hN coeff` in `Lp ℝ 2 P`. -/
theorem continuous_signalL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) :
    Continuous (signalL2 hN coeff) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let Z : ℝ≥0 × ℝ≥0 := (z₀.1 + 1, z₀.2 + 1)
  obtain ⟨a, ha0, ha_sum, hbd⟩ := norm_signalL2_sub_signalPicard_le hN coeff Z
  have htail : Tendsto (fun n ↦ ∑' k : ℕ, a (n + k)) atTop (𝓝 0) :=
    tendsto_tsum_nat_add_zero ha_sum
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := (htail.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
  have hcont_n := Metric.continuousAt_iff.mp
    ((continuous_signalPicard hN coeff n).continuousAt (x := z₀)) (ε / 3) (by positivity)
  obtain ⟨δ₁, hδ₁, hsub_n⟩ := hcont_n
  let δ : ℝ := min δ₁ 1
  refine ⟨δ, lt_min hδ₁ zero_lt_one, fun {z} hz_dist ↦ ?_⟩
  have hle_1 : dist z z₀ < 1 := hz_dist.trans_le (min_le_right _ _)
  have hle_δ₁ : dist z z₀ < δ₁ := hz_dist.trans_le (min_le_left _ _)
  have hzZ : z ≤ Z := by
    have h1 : dist z.1 z₀.1 < 1 :=
      (le_max_left _ _ |>.trans_eq (Prod.dist_eq).symm).trans_lt hle_1
    have h2 : dist z.2 z₀.2 < 1 :=
      (le_max_right _ _ |>.trans_eq (Prod.dist_eq).symm).trans_lt hle_1
    rw [NNReal.dist_eq, abs_lt] at h1 h2
    have hZ1 : (Z.1 : ℝ) = z₀.1 + 1 := by simp [Z]
    have hZ2 : (Z.2 : ℝ) = z₀.2 + 1 := by simp [Z]
    exact ⟨NNReal.coe_le_coe.mp (by linarith), NNReal.coe_le_coe.mp (by linarith)⟩
  have hz₀Z : z₀ ≤ Z := ⟨le_self_add, le_self_add⟩
  have h1 := hbd n z hzZ
  have h2 := hbd n z₀ hz₀Z
  have h3 : dist (signalPicard hN coeff n z) (signalPicard hN coeff n z₀) < ε / 3 :=
    hsub_n hle_δ₁
  rw [dist_eq_norm] at h3 ⊢
  calc ‖signalL2 hN coeff z - signalL2 hN coeff z₀‖
      = ‖(signalL2 hN coeff z - signalPicard hN coeff n z) +
          (signalPicard hN coeff n z - signalPicard hN coeff n z₀) +
          (signalPicard hN coeff n z₀ - signalL2 hN coeff z₀)‖ := by
        congr 1; abel
    _ ≤ ‖signalL2 hN coeff z - signalPicard hN coeff n z‖ +
          ‖signalPicard hN coeff n z - signalPicard hN coeff n z₀‖ +
          ‖signalPicard hN coeff n z₀ - signalL2 hN coeff z₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖signalL2 hN coeff z - signalPicard hN coeff n z‖ +
          ‖signalPicard hN coeff n z - signalPicard hN coeff n z₀‖ +
          ‖signalL2 hN coeff z₀ - signalPicard hN coeff n z₀‖ := by
        rw [norm_sub_rev (signalPicard hN coeff n z₀)]
    _ < (ε / 3) + (ε / 3) + (ε / 3) := by
        refine add_lt_add (add_lt_add (h1.trans_lt hn) h3) (h2.trans_lt hn)
    _ = ε := by ring

/-- Integral equation `\eqref{signal1}` (`main.tex:207,326`): `signalL2` satisfies
`Y(z) = Y₀ + ∫_0^z F(ζ) Y(ζ) dζ + ∫_0^z C(ζ) B₁(dζ)` in `Lp ℝ 2 P`. -/
theorem signalL2_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    signalL2 hN coeff z =
      hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ +
        driftIntLp coeff.F (signalL2 hN coeff) z +
        sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p)) := by
  obtain ⟨M_F, hMF0, hF⟩ := coeff.exists_nonneg_bound_F
  obtain ⟨a, _, ha_sum, hbd⟩ := norm_signalL2_sub_signalPicard_le hN coeff z
  have htail : Tendsto (fun n ↦ ∑' k : ℕ, a (n + k)) atTop (𝓝 0) :=
    tendsto_tsum_nat_add_zero ha_sum
  have hdrift_tend : Tendsto (fun n ↦ driftIntLp coeff.F (signalPicard hN coeff n) z)
      atTop (𝓝 (driftIntLp coeff.F (signalL2 hN coeff) z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (htail.const_mul (M_F * ((z.1 : ℝ) * (z.2 : ℝ)))))
    have hintY := integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_F hF
      (continuous_signalL2 hN coeff) z
    have hintn := integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_F hF
      (continuous_signalPicard hN coeff n) z
    rw [norm_sub_rev, driftIntLp_sub coeff.F z hintY hintn]
    refine (norm_driftIntLp_le z hMF0 (fun u _ ↦ hF u) (hbd n)).trans_eq ?_
    ring
  have hrhs : Tendsto (fun n ↦ signalPicard hN coeff (n + 1) z) atTop
      (𝓝 (hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ +
        driftIntLp coeff.F (signalL2 hN coeff) z +
        sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p)))) := by
    simp only [signalPicard_succ]
    exact (tendsto_const_nhds.add hdrift_tend).add tendsto_const_nhds
  have hlhs := (tendsto_signalPicard hN coeff z).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlhs hrhs

@[simp]
theorem signalL2_zero_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (x : ℝ≥0) :
    signalL2 hN coeff (0, x) = hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ := by
  have h1 : sheetWienerInt hN.sheet₁ (0, x) (fun p ↦ coeff.C (toNNPair p)) = 0 := by
    obtain ⟨M_C, hMC0, hC⟩ := coeff.exists_nonneg_bound_C
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    simpa using norm_sheetWienerInt_eval_le hN.sheet₁ coeff.measurable_C hMC0 hC (0, x)
  rw [signalL2_eq, driftIntLp_zero_left, h1, add_zero, add_zero]

@[simp]
theorem signalL2_zero_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (t : ℝ≥0) :
    signalL2 hN coeff (t, 0) = hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ := by
  have h1 : sheetWienerInt hN.sheet₁ (t, 0) (fun p ↦ coeff.C (toNNPair p)) = 0 := by
    obtain ⟨M_C, hMC0, hC⟩ := coeff.exists_nonneg_bound_C
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    simpa using norm_sheetWienerInt_eval_le hN.sheet₁ coeff.measurable_C hMC0 hC (t, 0)
  rw [signalL2_eq, driftIntLp_zero_right, h1, add_zero, add_zero]

/-- Uniqueness of continuous `L²(P)` solutions to the signal integral equation `\eqref{signal1}`.
-/
theorem signalL2_unique {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} (hYc : Continuous Y)
    (hY : ∀ z, Y z = hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ + driftIntLp coeff.F Y z +
      sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p)))
    (z : ℝ≥0 × ℝ≥0) : Y z = signalL2 hN coeff z := by
  obtain ⟨M_F, hMF0, hF⟩ := coeff.exists_nonneg_bound_F
  have hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) z) := by
    have heq : Icc (0 : ℝ≥0 × ℝ≥0) z = Icc 0 z.1 ×ˢ Icc 0 z.2 := by
      ext u; simp [Prod.le_def]
    rw [heq]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn
    (hYc.sub (continuous_signalL2 hN coeff)).continuousOn
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK z ⟨⟨bot_le, bot_le⟩, le_rfl⟩)
  have hiter : ∀ (n : ℕ) (w : ℝ≥0 × ℝ≥0), w ≤ z →
      ‖Y w - signalL2 hN coeff w‖ ≤
        K * (M_F * (w.1 : ℝ) * (w.2 : ℝ)) ^ n / (Nat.factorial n : ℝ) ^ 2 := by
    intro n
    induction n with
    | zero =>
        intro w hw
        simpa using hK w ⟨⟨bot_le, bot_le⟩, hw⟩
    | succ n ih =>
        intro w hw
        have hintY := integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_F hF hYc w
        have hintS := integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_F hF
          (continuous_signalL2 hN coeff) w
        have hsub : Y w - signalL2 hN coeff w =
            driftIntLp coeff.F (fun u ↦ Y u - signalL2 hN coeff u) w := by
          rw [hY w, signalL2_eq hN coeff w]
          have heq : (hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ + driftIntLp coeff.F Y w +
              sheetWienerInt hN.sheet₁ w (fun p ↦ coeff.C (toNNPair p))) -
              (hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ +
                driftIntLp coeff.F (signalL2 hN coeff) w +
                sheetWienerInt hN.sheet₁ w (fun p ↦ coeff.C (toNNPair p))) =
              driftIntLp coeff.F Y w - driftIntLp coeff.F (signalL2 hN coeff) w := by abel
          rw [heq, driftIntLp_sub coeff.F w hintY hintS]
        rw [hsub, driftIntLp_def]
        let Cn : ℝ := K * M_F ^ (n + 1) / (Nat.factorial n : ℝ) ^ 2
        have hC_int : IntegrableOn (fun p : ℝ × ℝ ↦ Cn * (p.1 ^ n * p.2 ^ n))
            (sheetRect w) posQuadMeasure := by
          have hcont : Continuous fun p : ℝ × ℝ ↦ Cn * (p.1 ^ n * p.2 ^ n) := by fun_prop
          have hint_icc : IntegrableOn (fun p : ℝ × ℝ ↦ Cn * (p.1 ^ n * p.2 ^ n))
              (Icc (0 : ℝ) w.1 ×ˢ Icc (0 : ℝ) w.2) volume :=
            hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
          rw [IntegrableOn, posQuadMeasure_restrict_of_subset (sheetRect_subset_posQuad w)]
          refine hint_icc.mono_set ?_
          rw [sheetRect_def]
          exact prod_subset_prod_iff.mpr (Or.inl ⟨Ioc_subset_Icc_self, Ioc_subset_Icc_self⟩)
        have hint_le : ‖∫ p in sheetRect w, coeff.F (toNNPair p) •
              (Y (toNNPair p) - signalL2 hN coeff (toNNPair p)) ∂posQuadMeasure‖ ≤
            ∫ p in sheetRect w, Cn * (p.1 ^ n * p.2 ^ n) ∂posQuadMeasure := by
          refine norm_integral_le_of_norm_le hC_int ?_
          filter_upwards [ae_restrict_mem (measurableSet_sheetRect w)] with p hp
          have hpw := toNNPair_mem_Iic_of_mem_sheetRect hp
          have hcoe := coe_toNNPair_of_mem_sheetRect hp
          have hih := ih (toNNPair p) (hpw.trans hw)
          rw [hcoe.1, hcoe.2] at hih
          rw [norm_smul, Real.norm_eq_abs]
          calc |coeff.F (toNNPair p)| * ‖Y (toNNPair p) - signalL2 hN coeff (toNNPair p)‖
              ≤ M_F * (K * (M_F * p.1 * p.2) ^ n / (Nat.factorial n : ℝ) ^ 2) :=
                mul_le_mul (hF _) hih (norm_nonneg _) hMF0
            _ = Cn * (p.1 ^ n * p.2 ^ n) := by
                simp only [Cn, mul_pow, pow_succ']; ring
        have heval : ∫ p in sheetRect w, Cn * (p.1 ^ n * p.2 ^ n) ∂posQuadMeasure =
            K * (M_F * (w.1 : ℝ) * (w.2 : ℝ)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ^ 2 := by
          rw [integral_const_mul, setIntegral_sheetRect_pow_mul w n]
          have hfac : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℝ) * (Nat.factorial n : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          rw [hfac, mul_pow]
          simp only [Cn, mul_pow]
          field_simp
        exact hint_le.trans_eq heval
  let r : ℝ := M_F * (z.1 : ℝ) * (z.2 : ℝ)
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg hMF0 z.1.2) z.2.2
  have htend : Tendsto (fun n : ℕ ↦ K * r ^ n / (Nat.factorial n : ℝ)) atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial r).tendsto_atTop_zero
    simpa [mul_div_assoc] using h0.const_mul K
  have hle0 : ‖Y z - signalL2 hN coeff z‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall fun n ↦ ?_)
    refine (hiter n z le_rfl).trans ?_
    dsimp only
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg hr n) (by positivity) (fact_le_fact_sq' n)) hK0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- Every `signalL2 hN coeff z` lies in the closed affine `L²(P)` span of `(Y₀, B₁)`. -/
theorem signalL2_mem_closedAffineSpan_signal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    signalL2 hN coeff z ∈
      closedAffineSpan (fun k : Option (ℝ≥0 × ℝ≥0) ↦ Option.elim k Y₀ B₁) P := by
  let S := closedAffineSpan (fun k : Option (ℝ≥0 × ℝ≥0) ↦ Option.elim k Y₀ B₁) P
  have hS_closed : IsClosed (S : Set (Lp ℝ 2 P)) := isClosed_closedAffineSpan _ P
  obtain ⟨_, _, hF⟩ := coeff.exists_nonneg_bound_F
  have hpic : ∀ k w, signalPicard hN coeff k w ∈ S := by
    intro k
    induction k with
    | zero =>
        intro w
        rw [signalPicard_zero]
        exact toLp_mem_closedAffineSpan _ (t := none) hN.hasGaussianLaw_Y₀.memLp_two
    | succ k ih =>
        intro w
        rw [signalPicard_succ]
        refine Submodule.add_mem _ (Submodule.add_mem _
          (toLp_mem_closedAffineSpan _ (t := none) hN.hasGaussianLaw_Y₀.memLp_two) ?_) ?_
        · exact driftIntLp_mem_closedSubmodule hS_closed
            (integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_F hF
              (continuous_signalPicard hN coeff k) w)
            fun u _ ↦ ih u
        · have hsub : closedLinearSpanOfLp hN.sheet₁.toL2 ≤ S := by
            rw [closedLinearSpanOfLp_def]
            refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hS_closed
            rintro _ ⟨u, rfl⟩
            have heq : hN.sheet₁.toL2 u = (hN.sheet₁.memLp_two u).toLp (B₁ u) :=
              Lp.ext ((hN.sheet₁.coeFn_toL2 u).trans (hN.sheet₁.memLp_two u).coeFn_toLp.symm)
            rw [heq]
            exact toLp_mem_closedAffineSpan _ (t := some u) (hN.sheet₁.memLp_two u)
          exact hsub (sheetWienerInt_mem_closedLinearSpan hN.sheet₁ w _)
  exact hS_closed.mem_of_tendsto (tendsto_signalPicard hN coeff z)
    (Eventually.of_forall fun k ↦ hpic k z)

/-- `signalL2 hN coeff z` is orthogonal to and independent of every Wiener integral against `B₂`.
-/
theorem inner_signalL2_sheetWienerInt_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z w : ℝ≥0 × ℝ≥0) (f : ℝ × ℝ → ℝ) :
    ⟪signalL2 hN coeff z, sheetWienerInt hN.sheet₂ w f⟫_ℝ = 0 ∧
      IndepFun (signalProc hN coeff z) (fun ω ↦ (sheetWienerInt hN.sheet₂ w f : Ω → ℝ) ω) P := by
  have h := indepFun_sheetWiener_of_indep hN (signalL2_mem_closedAffineSpan_signal hN coeff z)
    (sheetWienerInt_mem_closedLinearSpan hN.sheet₂ w f)
  exact ⟨h.1, h.2.2⟩

end SignalProcess

/-! ### 3. Observation process, Section 2.1 Lemmas 1–2, and mean formula -/

section ObservationAndProjection

/-- Observation process `U(z)` (`\eqref{obs1}`, `main.tex:211`) in `Lp ℝ 2 P`. -/
def obsL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) : Lp ℝ 2 P :=
  (let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure; Lp.const 2 P coeff.U₀) +
    driftIntLp coeff.G (signalL2 hN coeff) z +
    sheetWienerInt hN.sheet₂ z (fun p ↦ coeff.D (toNNPair p))

/-- Measurable real-valued process representative of `obsL2 hN coeff z`. -/
def obsProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) (ω : Ω) : ℝ :=
  (obsL2 hN coeff z : Ω → ℝ) ω

theorem obsProc_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) (ω : Ω) :
    obsProc hN coeff z ω = (obsL2 hN coeff z : Ω → ℝ) ω := by rfl

theorem obsL2_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    obsL2 hN coeff z = Lp.const 2 P coeff.U₀ +
      driftIntLp coeff.G (signalL2 hN coeff) z +
      sheetWienerInt hN.sheet₂ z (fun p ↦ coeff.D (toNNPair p)) := by
  rfl

/-- Continuity of `obsL2 hN coeff` in `Lp ℝ 2 P`. -/
theorem continuous_obsL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) :
    Continuous (obsL2 hN coeff) := by
  obtain ⟨_, _, hG⟩ := coeff.exists_nonneg_bound_G
  obtain ⟨_, _, hD⟩ := coeff.exists_nonneg_bound_D
  refine (continuous_const.add
    (continuous_driftIntLp coeff.measurable_G hG (continuous_signalL2 hN coeff))).add ?_
  exact continuous_sheetWienerInt hN.sheet₂ fun z ↦
    memLp_sheetRect_evalNN coeff.measurable_D hD z

@[simp]
theorem obsL2_zero_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (x : ℝ≥0) :
    obsL2 hN coeff (0, x) = Lp.const 2 P coeff.U₀ := by
  have h1 : sheetWienerInt hN.sheet₂ (0, x) (fun p ↦ coeff.D (toNNPair p)) = 0 := by
    obtain ⟨M_D, hMD0, hD⟩ := coeff.exists_nonneg_bound_D
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    simpa using norm_sheetWienerInt_eval_le hN.sheet₂ coeff.measurable_D hMD0 hD (0, x)
  rw [obsL2_def, driftIntLp_zero_left, h1, add_zero, add_zero]

@[simp]
theorem obsL2_zero_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (t : ℝ≥0) :
    obsL2 hN coeff (t, 0) = Lp.const 2 P coeff.U₀ := by
  have h1 : sheetWienerInt hN.sheet₂ (t, 0) (fun p ↦ coeff.D (toNNPair p)) = 0 := by
    obtain ⟨M_D, hMD0, hD⟩ := coeff.exists_nonneg_bound_D
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    simpa using norm_sheetWienerInt_eval_le hN.sheet₂ coeff.measurable_D hMD0 hD (t, 0)
  rw [obsL2_def, driftIntLp_zero_right, h1, add_zero, add_zero]

/-- Closed affine `L²(P)` span of `(Y₀, B₁, B₂)` contains both `signalL2` and `obsL2`. -/
theorem signalL2_mem_closedAffineSpan_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    signalL2 hN coeff z ∈
      closedAffineSpan (fun k : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ↦
        Option.elim k Y₀ (Sum.elim B₁ B₂)) P := by
  let S_joint := closedAffineSpan (fun k : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ↦
    Option.elim k Y₀ (Sum.elim B₁ B₂)) P
  have hsub : closedAffineSpan (fun k : Option (ℝ≥0 × ℝ≥0) ↦ Option.elim k Y₀ B₁) P ≤
      S_joint := by
    dsimp only [S_joint]
    rw [closedAffineSpan_def, closedAffineSpan_def]
    refine Submodule.topologicalClosure_minimal _
      ((Submodule.span_mono ?_).trans (Submodule.le_topologicalClosure _))
      (Submodule.isClosed_topologicalClosure _)
    rintro f (hf | ⟨k, hk⟩)
    · exact Or.inl hf
    · refine Or.inr ⟨Option.map Sum.inl k, ?_⟩
      rcases k with _ | w <;> exact hk
  exact hsub (signalL2_mem_closedAffineSpan_signal hN coeff z)

theorem obsL2_mem_closedAffineSpan_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    obsL2 hN coeff z ∈
      closedAffineSpan (fun k : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ↦
        Option.elim k Y₀ (Sum.elim B₁ B₂)) P := by
  have := hN.isProbabilityMeasure
  let S_joint := closedAffineSpan (fun k : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ↦
    Option.elim k Y₀ (Sum.elim B₁ B₂)) P
  have hS_closed : IsClosed (S_joint : Set (Lp ℝ 2 P)) := isClosed_closedAffineSpan _ P
  obtain ⟨_, _, hG⟩ := coeff.exists_nonneg_bound_G
  rw [obsL2_def]
  refine Submodule.add_mem _ (Submodule.add_mem _ (const_mem_closedAffineSpan _ coeff.U₀) ?_) ?_
  · exact driftIntLp_mem_closedSubmodule hS_closed
      (integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_G hG
        (continuous_signalL2 hN coeff) z)
      fun u _ ↦ signalL2_mem_closedAffineSpan_joint hN coeff u
  · have hsub : closedLinearSpanOfLp hN.sheet₂.toL2 ≤ S_joint := by
      rw [closedLinearSpanOfLp_def]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hS_closed
      rintro _ ⟨u, rfl⟩
      have heq : hN.sheet₂.toL2 u = (hN.sheet₂.memLp_two u).toLp (B₂ u) :=
        Lp.ext ((hN.sheet₂.coeFn_toL2 u).trans (hN.sheet₂.memLp_two u).coeFn_toLp.symm)
      rw [heq]
      exact toLp_mem_closedAffineSpan _ (t := some (Sum.inr u)) (hN.sheet₂.memLp_two u)
    exact hsub (sheetWienerInt_mem_closedLinearSpan hN.sheet₂ z _)

/-- Joint Gaussianity of `(signalProc, obsProc)` (`main.tex:234-244`, §2.1 Lemma 1). -/
theorem isGaussianProcess_signal_obs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) :
    IsGaussianProcess (Sum.elim (signalProc hN coeff) (obsProc hN coeff)) P := by
  let Z : (ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0) → Lp ℝ 2 P :=
    Sum.elim (signalL2 hN coeff) (obsL2 hN coeff)
  have hfun_eq :
      (fun k : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ↦ Option.elim k Y₀ (Sum.elim B₁ B₂)) =
        fun k ω ↦ Option.elim k (Y₀ ω) (Sum.elim (B₁ · ω) (B₂ · ω)) := by
    funext k ω
    rcases k with _ | (x | x) <;> rfl
  have hZ : ∀ s, Z s ∈ closedAffineSpan (fun k : Option ((ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)) ↦
      fun ω ↦ Option.elim k (Y₀ ω) (Sum.elim (B₁ · ω) (B₂ · ω))) P := by
    rw [← hfun_eq]
    rintro (z | z)
    · exact signalL2_mem_closedAffineSpan_joint hN coeff z
    · exact obsL2_mem_closedAffineSpan_joint hN coeff z
  have hgp := (isGaussianProcess_of_mem_closedAffineSpan hN.isGaussianProcess_joint hZ).comp_right
    Sum.inr
  refine hgp.congr fun s ↦ .of_forall fun ω ↦ ?_
  rcases s with z | z <;> rfl

/-- §2.1 Lemma 1 (`main.tex:234-244`): `Y(z)` is a Gaussian process. -/
theorem isGaussianProcess_signal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) :
    IsGaussianProcess (signalProc hN coeff) P :=
  (isGaussianProcess_signal_obs hN coeff).comp_right Sum.inl

/-- §2.1 Lemma 1 (`main.tex:234-244`): `U(z)` is a Gaussian process. -/
theorem isGaussianProcess_obs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) :
    IsGaussianProcess (obsProc hN coeff) P :=
  (isGaussianProcess_signal_obs hN coeff).comp_right Sum.inr

/-- Closed affine `L²(P)` span `L(U, Z)` generated by `{1}` and `{U(w) : w ≤ Z}` (`main.tex:246`).
-/
def obsSpanSubmodule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (Z : ℝ≥0 × ℝ≥0) : Submodule ℝ (Lp ℝ 2 P) :=
  closedAffineSpan (fun w : { w : ℝ≥0 × ℝ≥0 // w ≤ Z } ↦ obsProc hN coeff w.1) P

theorem obsSpanSubmodule_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (Z : ℝ≥0 × ℝ≥0) :
    obsSpanSubmodule hN coeff Z =
      closedAffineSpan (fun w : { w : ℝ≥0 × ℝ≥0 // w ≤ Z } ↦ obsProc hN coeff w.1) P := by rfl

theorem isClosed_obsSpanSubmodule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (Z : ℝ≥0 × ℝ≥0) :
    IsClosed (obsSpanSubmodule hN coeff Z : Set (Lp ℝ 2 P)) :=
  isClosed_closedAffineSpan _ P

instance instHasOrthogonalProjectionObsSpanSubmodule {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (Z : ℝ≥0 × ℝ≥0) :
    (obsSpanSubmodule hN coeff Z).HasOrthogonalProjection :=
  instHasOrthogonalProjectionClosedAffineSpan _ P

theorem obsSpanSubmodule_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    {Z₁ Z₂ : ℝ≥0 × ℝ≥0} (hZ : Z₁ ≤ Z₂) :
    obsSpanSubmodule hN coeff Z₁ ≤ obsSpanSubmodule hN coeff Z₂ := by
  rw [obsSpanSubmodule, obsSpanSubmodule, closedAffineSpan_def, closedAffineSpan_def]
  refine Submodule.topologicalClosure_minimal _
    ((Submodule.span_mono ?_).trans (Submodule.le_topologicalClosure _))
    (Submodule.isClosed_topologicalClosure _)
  rintro f (hf | ⟨⟨w, hw⟩, hfw⟩)
  · exact Or.inl hf
  · exact Or.inr ⟨⟨w, hw.trans hZ⟩, hfw⟩

/-- Observation `σ`-algebra `𝒰_z = σ{U(s, a) : (s, a) ≤ z}` (`main.tex:223`). -/
@[instance_reducible]
def obsFiltr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) : MeasurableSpace Ω :=
  ⨆ w : { w : ℝ≥0 × ℝ≥0 // w ≤ z }, MeasurableSpace.comap (obsProc hN coeff w.1) inferInstance

theorem obsFiltr_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    obsFiltr hN coeff z ≤ mΩ :=
  iSup_le fun w ↦ (Lp.stronglyMeasurable (obsL2 hN coeff w.1)).measurable.comap_le

/-- Best linear/Gaussian filter `Ŷ(z) = 𝒫_{L(U, z)}(Y(z))` in `Lp ℝ 2 P` (`main.tex:257`). -/
def bestFilterL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) : Lp ℝ 2 P :=
  (obsSpanSubmodule hN coeff z).starProjection (signalL2 hN coeff z)

theorem bestFilterL2_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    bestFilterL2 hN coeff z = (obsSpanSubmodule hN coeff z).starProjection (signalL2 hN coeff z) :=
  by rfl

/-- Measurable real-valued process representative of `bestFilterL2 hN coeff z`. -/
def bestFilterProc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) (ω : Ω) : ℝ :=
  (bestFilterL2 hN coeff z : Ω → ℝ) ω

theorem bestFilterProc_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff)
    (z : ℝ≥0 × ℝ≥0) (ω : Ω) :
    bestFilterProc hN coeff z ω = (bestFilterL2 hN coeff z : Ω → ℝ) ω := by rfl

theorem bestFilterL2_mem_obsSpanSubmodule {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    bestFilterL2 hN coeff z ∈ obsSpanSubmodule hN coeff z :=
  Submodule.starProjection_apply_mem _ _

theorem bestFilterL2_inner_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0)
    {W : Lp ℝ 2 P} (hW : W ∈ obsSpanSubmodule hN coeff z) :
    ⟪signalL2 hN coeff z - bestFilterL2 hN coeff z, W⟫_ℝ = 0 :=
  Submodule.starProjection_inner_eq_zero (signalL2 hN coeff z) W hW

/-- §2.1 Lemma 2 (`main.tex:255-269`): `E[Y(z) | 𝒰_z]` coincides almost surely with the orthogonal
projection `𝒫_{L(U, z)}(Y(z))`. -/
theorem condExp_signal_eq_bestFilterL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    P[signalProc hN coeff z | obsFiltr hN coeff z] =ᵐ[P] bestFilterProc hN coeff z := by
  have hY_mem : MemLp (signalProc hN coeff z) 2 P := Lp.memLp (signalL2 hN coeff z)
  let idx : Option { w : ℝ≥0 × ℝ≥0 // w ≤ z } → (ℝ≥0 × ℝ≥0) ⊕ (ℝ≥0 × ℝ≥0)
    | none => Sum.inl z
    | some w => Sum.inr w.1
  have hGP : IsGaussianProcess
      (fun k : Option { w : ℝ≥0 × ℝ≥0 // w ≤ z } ↦
        Option.elim k (signalProc hN coeff z) (fun w ↦ obsProc hN coeff w.1)) P := by
    refine ((isGaussianProcess_signal_obs hN coeff).comp_right idx).congr fun k ↦ ?_
    rcases k with _ | w <;> exact EventuallyEq.rfl
  have hproj := condExp_eq_orthogonalProjection_closedAffineSpan hY_mem hGP
    (obsFiltr_le hN coeff z)
  have htoLp : hY_mem.toLp (signalProc hN coeff z) = signalL2 hN coeff z :=
    Lp.ext hY_mem.coeFn_toLp
  have hbf : bestFilterL2 hN coeff z =
      (closedAffineSpan (fun w : { w : ℝ≥0 × ℝ≥0 // w ≤ z } ↦ obsProc hN coeff w.1)
        P).starProjection (hY_mem.toLp (signalProc hN coeff z)) := by
    dsimp only [bestFilterL2, obsSpanSubmodule]
    rw [htoLp]
  change P[signalProc hN coeff z | obsFiltr hN coeff z] =ᵐ[P] ⇑(bestFilterL2 hN coeff z)
  rw [hbf]
  exact hproj

theorem integral_bestFilterL2_eq_integral_signalL2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    ∫ ω, bestFilterProc hN coeff z ω ∂P = ∫ ω, signalProc hN coeff z ω ∂P := by
  have := hN.isProbabilityMeasure
  have hint (V : Lp ℝ 2 P) : ∫ ω, (V : Ω → ℝ) ω ∂P = ⟪V, Lp.const 2 P (1 : ℝ)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
    rw [h1]; simp
  change ∫ ω, (bestFilterL2 hN coeff z : Ω → ℝ) ω ∂P =
    ∫ ω, (signalL2 hN coeff z : Ω → ℝ) ω ∂P
  rw [hint, hint]
  have horth : ⟪signalL2 hN coeff z - bestFilterL2 hN coeff z, Lp.const 2 P (1 : ℝ)⟫_ℝ = 0 :=
    bestFilterL2_inner_eq_zero hN coeff z (const_mem_closedAffineSpan _ 1)
  rw [inner_sub_left, sub_eq_zero] at horth
  exact horth.symm

/-- Pythagorean error variance identity `\eqref{5.12}` (`main.tex:518-521`):
`E[(Y(z) - Ŷ(z))²] = E[Y(z)²] - E[Ŷ(z)²]`. -/
theorem bestFilterL2_error_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    ‖signalL2 hN coeff z - bestFilterL2 hN coeff z‖ ^ 2 =
      ‖signalL2 hN coeff z‖ ^ 2 - ‖bestFilterL2 hN coeff z‖ ^ 2 := by
  have horth : ⟪signalL2 hN coeff z - bestFilterL2 hN coeff z, bestFilterL2 hN coeff z⟫_ℝ = 0 :=
    bestFilterL2_inner_eq_zero hN coeff z (bestFilterL2_mem_obsSpanSubmodule hN coeff z)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (signalL2 hN coeff z - bestFilterL2 hN coeff z) (bestFilterL2 hN coeff z) horth
  rw [sub_add_cancel] at hpyth
  linarith

/-- Integral equation for `E[Y(z)]` (`main.tex:330`). -/
theorem integral_signalL2_eq_integral_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    ∫ ω, signalProc hN coeff z ω ∂P = (∫ ω, Y₀ ω ∂P) +
      ∫ p in Icc (0 : ℝ) (z.1 : ℝ) ×ˢ Icc (0 : ℝ) (z.2 : ℝ),
        coeff.F (toNNPair p) * (∫ ω, signalProc hN coeff (toNNPair p) ω ∂P) ∂volume := by
  have := hN.isProbabilityMeasure
  obtain ⟨_, _, hF⟩ := coeff.exists_nonneg_bound_F
  have hint := integrableOn_driftIntLp_of_continuous_bounded coeff.measurable_F hF
    (continuous_signalL2 hN coeff) z
  change ∫ ω, (signalL2 hN coeff z : Ω → ℝ) ω ∂P = _
  rw [signalL2_eq hN coeff z]
  have hae1 : (⇑(hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ +
      driftIntLp coeff.F (signalL2 hN coeff) z +
      sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p)))) =ᵐ[P]
      (fun ω ↦ (hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ : Ω → ℝ) ω +
        (driftIntLp coeff.F (signalL2 hN coeff) z : Ω → ℝ) ω +
        (sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p)) : Ω → ℝ) ω) := by
    filter_upwards [Lp.coeFn_add (hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ +
        driftIntLp coeff.F (signalL2 hN coeff) z)
        (sheetWienerInt hN.sheet₁ z (fun p ↦ coeff.C (toNNPair p))),
      Lp.coeFn_add (hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀)
        (driftIntLp coeff.F (signalL2 hN coeff) z)] with ω h1 h2
    simp only [h1, h2, Pi.add_apply]
  rw [integral_congr_ae hae1, integral_add, integral_add]
  · rw [integral_congr_ae hN.hasGaussianLaw_Y₀.memLp_two.coeFn_toLp,
      integral_driftIntLp hint, integral_sheetWienerInt_eq_zero, add_zero,
      setIntegral_sheetRect_posQuadMeasure_eq_Icc]
    rfl
  · exact (Lp.memLp _).integrable one_le_two
  · exact (Lp.memLp _).integrable one_le_two
  · exact ((Lp.memLp _).add (Lp.memLp _)).integrable one_le_two
  · exact (Lp.memLp _).integrable one_le_two

/-- Exact formula `\eqref{2.12a}` (`main.tex:332-335`) for the signal expectation `E[Y(z)]`. -/
theorem integral_signalL2_eq_riemannKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff) (z : ℝ≥0 × ℝ≥0) :
    ∫ ω, signalProc hN coeff z ω ∂P =
      (∫ ω, Y₀ ω ∂P) * riemannKernel coeff.F (0, 0) z := by
  have := hN.isProbabilityMeasure
  obtain ⟨M_F, _, hF⟩ := coeff.exists_nonneg_bound_F
  let y : ℝ≥0 × ℝ≥0 → ℝ := fun u ↦ ∫ ω, signalProc hN coeff u ω ∂P
  let r : ℝ≥0 × ℝ≥0 → ℝ := fun u ↦ (∫ ω, Y₀ ω ∂P) * riemannKernel coeff.F (0, 0) u
  have hy_cont : Continuous y := by
    rw [continuous_iff_continuousAt]
    intro u₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hsub⟩ :=
      (Metric.continuousAt_iff.mp (continuous_signalL2 hN coeff).continuousAt) ε hε
    refine ⟨δ, hδ, fun {u} hu ↦ ?_⟩
    rw [dist_eq_norm, Real.norm_eq_abs]
    have hdiff_int : y u - y u₀ = ⟪signalL2 hN coeff u - signalL2 hN coeff u₀,
        Lp.const 2 P (1 : ℝ)⟫_ℝ := by
      have hint (V : Lp ℝ 2 P) : ⟪V, Lp.const 2 P (1 : ℝ)⟫_ℝ = ∫ ω, (V : Ω → ℝ) ω ∂P := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
        rw [h1]; simp
      rw [inner_sub_left, hint, hint]
      rfl
    have hn1 : ‖Lp.const 2 P (1 : ℝ)‖ ≤ 1 := by
      simpa using (Lp.norm_const_le (p := 2) (μ := P) (c := (1 : ℝ)))
    have hcs : |y u - y u₀| ≤ ‖signalL2 hN coeff u - signalL2 hN coeff u₀‖ := by
      rw [hdiff_int]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn1)
    exact hcs.trans_lt (by simpa [dist_eq_norm] using hsub hu)
  have hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) z) := by
    have heq : Icc (0 : ℝ≥0 × ℝ≥0) z = Icc 0 z.1 ×ˢ Icc 0 z.2 := by
      ext u; simp [Prod.le_def]
    rw [heq]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨Cy, hCy⟩ := hcomp.exists_bound_of_continuousOn hy_cont.continuousOn
  have hr_cont : ContinuousOn r (Icc (0, 0) z) :=
    continuousOn_const.mul (continuousOn_riemannKernel ⟨bot_le, bot_le⟩ coeff.measurable_F
      fun u _ ↦ hF u)
  obtain ⟨Cr, hCr⟩ := hcomp.exists_bound_of_continuousOn
    (by simpa [show (0 : ℝ≥0 × ℝ≥0) = (0, 0) from rfl] using hr_cont)
  let C : ℝ := max Cy Cr
  have hr_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ r (p.1.toNNReal, p.2.toNNReal))
      (volume.restrict (Icc (0 : ℝ) (z.1 : ℝ) ×ˢ Icc (0 : ℝ) (z.2 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Icc.prod measurableSet_Icc)
    refine hr_cont.comp continuous_toNNPair.continuousOn fun p hp ↦ ?_
    exact ⟨⟨bot_le, bot_le⟩,
      ⟨Real.toNNReal_le_iff_le_coe.mpr hp.1.2, Real.toNNReal_le_iff_le_coe.mpr hp.2.2⟩⟩
  refine pde_integral_eq_unique_on
    ((coeff.measurable_F.comp measurable_toNNPair).aestronglyMeasurable.restrict)
    (hy_cont.comp continuous_toNNPair).aestronglyMeasurable.restrict
    hr_meas
    (fun u _ ↦ hF u)
    (fun u hu ↦ le_trans (by simpa [Real.norm_eq_abs] using hCy u ⟨⟨bot_le, bot_le⟩, hu⟩)
      (le_max_left _ _))
    (fun u hu ↦ le_trans (by simpa [Real.norm_eq_abs] using hCr u ⟨⟨bot_le, bot_le⟩, hu⟩)
      (le_max_right _ _))
    (fun u _ ↦ by simpa [y, toNNPair] using integral_signalL2_eq_integral_add hN coeff u)
    (fun u _ ↦ riemannKernel_integral_eq coeff.measurable_F (fun v _ ↦ hF v) (∫ ω, Y₀ ω ∂P))
    z le_rfl

end ObservationAndProjection

end Papers.arxiv_2407_06386
