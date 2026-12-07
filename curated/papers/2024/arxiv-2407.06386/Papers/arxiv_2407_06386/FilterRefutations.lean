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

public import Papers.arxiv_2407_06386.ConstantSignalFilter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Case-2 Refutations for Innovations, Representation Formula, Kalman Filter, and Riccati PDE

This module formalizes the Case-2 counterexamples for Sections 4–7.1 of `arXiv:2407.06386`
(`main.tex:386-598`), using the canonical constant-signal system `constSignalCoeff` and
`exists_continuous_filteringNoiseSystem`:

1. **Section 4 Lemma 4.2(ii)–(vi) (`section InnovationRefutations`)**:
   - `refute_innovation_mean_4_2_ii` (`U₀ = 1 ≠ 0` gives `E[N(1, 1)] = 1 ≠ 0`);
   - `refute_innovation_variance_4_2_iii`, `refute_normalizedInnovation_cov_4_2_v`, and
     `refute_normalizedInnovation_isBrownianSheet_4_2_vi` (`μ₀ = 0, v₀ = 1/8` gives
     `E[N(1, 1)²] = E[M(1, 1)²] ≥ 1 + 47/1296 > 1`, so `M` is not a Brownian sheet);
   - `refute_innovation_orthIncrements_4_2_iv` and `refute_innovation_indepIncrements_4_2_iv`
     (`⟪N(1, 1), N(2, 1) - N(1, 1)⟫ ≥ 19/720 > 0`).
2. **Section 5 Lemma `\label{4.1}`, §6 Theorem `\label{5.1}`(i)–(ii), and §7.1 SDE
   (`section FilterEquationRefutations`)**:
   - `refute_kalman_filter_integral_5_1_and_7_1`, `refute_filter_representation_4_1`, and
     `refute_constant_signal_sde_7_1_any_riccati` (`μ₀ = 0, v₀ = 1`: testing against `Y₀` gives
     `⟪Y₀, RHS⟫ ≥ 7/12 > 1/2 = ⟪Y₀, Ŷ(1, 1)⟫` for `S_true` and any Riccati solution `S ≥ 1`).
3. **Section 6 Theorem `\label{5.1}`(iii) `\eqref{5.11}` and §7.1 Riccati
   (`section RiccatiRefutations`)**:
   - `refute_riccati_pde_5_1_iii_and_7_1` (differential form gives `0 < 1/4` at `(1, 1)` and
     strict inequality for all `t₀ > 0, x₀ > 0`, and integral form gives `1/2 < 1 + ∫ S_true²`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace MeasureTheory

namespace Papers.arxiv_2407_06386

/-! ### Shared constant-signal `L²(P)` identities -/

section SharedHelpers

private lemma integral_and_variance_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₀ : Ω → ℝ} {μ₀ : ℝ} {v₀ : ℝ≥0}
    (hY₀ : HasLaw Y₀ (gaussianReal μ₀ v₀) P) :
    ∫ ω, Y₀ ω ∂P = μ₀ ∧ Var[Y₀; P] = (v₀ : ℝ) ∧
      ∫ ω, (Y₀ ω - μ₀) ^ 2 ∂P = (v₀ : ℝ) := by
  have hm : ∫ ω, Y₀ ω ∂P = μ₀ := by
    change ∫ ω, id (Y₀ ω) ∂P = μ₀
    rw [← integral_map hY₀.aemeasurable aestronglyMeasurable_id, hY₀.map_eq]
    exact integral_id_gaussianReal
  have hv : Var[Y₀; P] = (v₀ : ℝ) := by
    rw [← variance_id_map hY₀.aemeasurable, hY₀.map_eq, variance_id_gaussianReal]
  have hint : ∫ ω, (Y₀ ω - μ₀) ^ 2 ∂P = (v₀ : ℝ) := by
    rw [← hm, ← variance_eq_integral hY₀.aemeasurable, hv]
  exact ⟨hm, hv, hint⟩

private lemma norm_Y₀Lp_sq_of_zero_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂)
    {v : ℝ} (hv : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = v) :
    ‖hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀‖ ^ 2 = v := by
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun ω ↦ ⟪Y₀Lp ω, Y₀Lp ω⟫_ℝ) =ᵐ[P] fun ω ↦ (Y₀ ω - 0) ^ 2 := by
    filter_upwards [hN.hasGaussianLaw_Y₀.memLp_two.coeFn_toLp] with ω hω
    rw [hω, RCLike.inner_apply, conj_trivial, sub_zero, sq]
  rw [integral_congr_ae hae, hv]

private lemma inner_Y₀Lp_sheet₂ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (w : ℝ≥0 × ℝ≥0) :
    ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀, hN.sheet₂.toL2 w⟫_ℝ = 0 := by
  have h := (inner_signalL2_sheetWienerInt_eq_zero hN (constSignalCoeff 0) (0, 0) w
    (fun _ ↦ 1)).1
  simpa [signalL2_zero_left, sheetWienerInt_const_one] using h

private lemma lp_const_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] : Lp.const 2 P (0 : ℝ) = 0 := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_const 2 P (0 : ℝ),
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω h1 h2
  rw [h1, h2, Function.const_apply, Pi.zero_apply]

private lemma continuous_sheet₂_toL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hB : IsTwoParamBrownianSheet B P) : Continuous hB.toL2 := by
  have heq : hB.toL2 = fun z ↦ sheetWienerInt hB z (fun _ ↦ (1 : ℝ)) :=
    funext fun z ↦ (sheetWienerInt_const_one hB z).symm
  rw [heq]
  exact continuous_sheetWienerInt hB fun z ↦
    memLp_indicator_sheetRect_of_bounded z aestronglyMeasurable_const (C := 1)
      fun _ _ ↦ by norm_num

private lemma integrableOn_sheetRect_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} (hf : Continuous f) (z : ℝ≥0 × ℝ≥0) :
    IntegrableOn f (sheetRect z) posQuadMeasure := by
  have hicc : IntegrableOn f (Icc (0 : ℝ) z.1 ×ˢ Icc (0 : ℝ) z.2) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, posQuadMeasure_restrict_of_subset (sheetRect_subset_posQuad z)]
  refine hicc.mono_set ?_
  rw [sheetRect_def]
  exact prod_subset_prod_iff.mpr (Or.inl ⟨Ioc_subset_Icc_self, Ioc_subset_Icc_self⟩)

private lemma integrableOn_drift_one_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℝ≥0 × ℝ≥0 → ℝ} (hS : Measurable S) {M : ℝ}
    (hS_bd : ∀ u : ℝ≥0 × ℝ≥0, u ≤ (1, 1) → |S u| ≤ M)
    {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} (hY : Continuous Y) :
    IntegrableOn (fun p ↦ S (toNNPair p) • Y (toNNPair p))
      (sheetRect (1, 1)) posQuadMeasure := by
  have hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) (1, 1)) := by
    have : Icc (0 : ℝ≥0 × ℝ≥0) (1, 1) = Icc 0 1 ×ˢ Icc 0 1 := by ext u; simp [Prod.le_def]
    rw [this]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hY.continuousOn
  exact integrableOn_driftIntLp_of_continuous hS hY (1, 1) hS_bd
    fun u hu ↦ by simpa using hC u ⟨⟨bot_le, bot_le⟩, hu⟩

private lemma signalProc_constSignal_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (U₀ : ℝ) (z : ℝ≥0 × ℝ≥0) :
    signalProc hN (constSignalCoeff U₀) z =ᵐ[P] Y₀ := by
  filter_upwards [hN.hasGaussianLaw_Y₀.memLp_two.coeFn_toLp] with ω hω
  rw [signalProc_apply, signalL2_constSignal, hω]

private lemma constSignal_residual_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hm : ∫ ω, Y₀ ω ∂P = 0)
    {v : ℝ} (hv : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = v) (w : ℝ≥0 × ℝ≥0) :
    signalL2 hN (constSignalCoeff 0) w - bestFilterL2 hN (constSignalCoeff 0) w =
      (1 + v * (w.1 : ℝ) * (w.2 : ℝ))⁻¹ • hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ -
        ((1 + v * (w.1 : ℝ) * (w.2 : ℝ))⁻¹ * v) • hN.sheet₂.toL2 w := by
  have := hN.isProbabilityMeasure
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  have hv_nonneg : 0 ≤ v := hv ▸ integral_nonneg fun ω ↦ sq_nonneg _
  have hd_ne : 1 + v * (w.1 : ℝ) * (w.2 : ℝ) ≠ 0 := by positivity
  have hsig : signalL2 hN (constSignalCoeff 0) w = Y₀Lp := signalL2_constSignal hN 0 w
  have hobs : obsL2 hN (constSignalCoeff 0) (w.1, w.2) =
      ((w.1 : ℝ) * (w.2 : ℝ)) • Y₀Lp + hN.sheet₂.toL2 (w.1, w.2) := by
    rw [obsL2_constSignal, lp_const_zero_eq_zero, zero_add]
  have hbf : bestFilterL2 hN (constSignalCoeff 0) (w.1, w.2) =
      (1 + v * (w.1 : ℝ) * (w.2 : ℝ))⁻¹ •
        ((v * (w.1 : ℝ) * (w.2 : ℝ)) • Y₀Lp + v • hN.sheet₂.toL2 (w.1, w.2)) := by
    rw [bestFilterL2_constSignal, hm, hv, lp_const_zero_eq_zero, sub_zero, add_zero, hobs,
      smul_add, smul_smul, mul_assoc]
  have hcoef : 1 - (1 + v * (w.1 : ℝ) * (w.2 : ℝ))⁻¹ * (v * (w.1 : ℝ) * (w.2 : ℝ)) =
      (1 + v * (w.1 : ℝ) * (w.2 : ℝ))⁻¹ := by field_simp; ring
  change signalL2 hN (constSignalCoeff 0) (w.1, w.2) -
      bestFilterL2 hN (constSignalCoeff 0) (w.1, w.2) = _
  rw [hsig, hbf]
  have halg : Y₀Lp - (1 + v * (w.1 : ℝ) * (w.2 : ℝ))⁻¹ •
        ((v * (w.1 : ℝ) * (w.2 : ℝ)) • Y₀Lp + v • hN.sheet₂.toL2 (w.1, w.2)) =
      (1 - (1 + v * (w.1 : ℝ) * (w.2 : ℝ))⁻¹ * (v * (w.1 : ℝ) * (w.2 : ℝ))) • Y₀Lp -
        ((1 + v * (w.1 : ℝ) * (w.2 : ℝ))⁻¹ * v) • hN.sheet₂.toL2 (w.1, w.2) := by module
  rw [halg, hcoef]

private def constSignalWeight (v : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 + v * ((toNNPair p).1 : ℝ) * ((toNNPair p).2 : ℝ))⁻¹

private lemma continuous_constSignalWeight (v : ℝ) (hv : 0 ≤ v) :
    Continuous (constSignalWeight v) := by
  refine Continuous.inv₀ ?_ fun p ↦ ?_
  · exact continuous_const.add ((continuous_const.mul
      ((continuous_subtype_val.comp continuous_fst).comp continuous_toNNPair)).mul
      ((continuous_subtype_val.comp continuous_snd).comp continuous_toNNPair))
  · have h1 : 0 ≤ ((toNNPair p).1 : ℝ) := (toNNPair p).1.2
    have h2 : 0 ≤ ((toNNPair p).2 : ℝ) := (toNNPair p).2.2
    positivity

private lemma constSignalWeight_nonneg (v : ℝ) (hv : 0 ≤ v) (p : ℝ × ℝ) :
    0 ≤ constSignalWeight v p := by
  dsimp only [constSignalWeight]
  have h1 : 0 ≤ ((toNNPair p).1 : ℝ) := (toNNPair p).1.2
  have h2 : 0 ≤ ((toNNPair p).2 : ℝ) := (toNNPair p).2.2
  positivity

private lemma constSignalWeight_le_one (v : ℝ) (hv : 0 ≤ v) (p : ℝ × ℝ) :
    constSignalWeight v p ≤ 1 := by
  dsimp only [constSignalWeight]
  have h1 : 0 ≤ ((toNNPair p).1 : ℝ) := (toNNPair p).1.2
  have h2 : 0 ≤ ((toNNPair p).2 : ℝ) := (toNNPair p).2.2
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hv h1) h2))

private lemma integrableOn_weight_smul_sheet₂ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) {v : ℝ} (hv : 0 ≤ v) (z : ℝ≥0 × ℝ≥0) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p))
      (sheetRect z) posQuadMeasure :=
  integrableOn_sheetRect_of_continuous
    (((continuous_constSignalWeight v hv).mul continuous_const).smul
      ((continuous_sheet₂_toL2 hN.sheet₂).comp continuous_toNNPair)) z

private lemma innovation_constSignal_eq_normalized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (z : ℝ≥0 × ℝ≥0) :
    innovationL2 hN (constSignalCoeff 0) z =
      normalizedInnovationL2 hN (constSignalCoeff 0) z := by
  have := hN.isProbabilityMeasure
  rw [innovationL2_eq_add, normalizedInnovationL2_def, constSignalCoeff_U₀,
    lp_const_zero_eq_zero, zero_add]
  have hG : (fun u : ℝ≥0 × ℝ≥0 ↦ (constSignalCoeff 0).G u / (constSignalCoeff 0).D u) =
      (constSignalCoeff 0).G := funext fun u ↦ by simp
  have hD : sheetWienerInt hN.sheet₂ z (fun p ↦ (constSignalCoeff 0).D (toNNPair p)) =
      hN.sheet₂.toL2 z := by
    rw [show (fun p : ℝ × ℝ ↦ (constSignalCoeff 0).D (toNNPair p)) = fun _ ↦ (1 : ℝ) from
      funext fun _ ↦ constSignalCoeff_D_apply 0 _, sheetWienerInt_const_one]
  rw [hG, hD]

private lemma normalizedInnovation_constSignal_decomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hm : ∫ ω, Y₀ ω ∂P = 0)
    {v : ℝ} (hv : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = v) (z : ℝ≥0 × ℝ≥0) :
    normalizedInnovationL2 hN (constSignalCoeff 0) z =
      (∫ p in sheetRect z, constSignalWeight v p ∂posQuadMeasure) •
          hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ +
        (hN.sheet₂.toL2 z -
          ∫ p in sheetRect z, (constSignalWeight v p * v) •
            hN.sheet₂.toL2 (toNNPair p) ∂posQuadMeasure) := by
  have hv0 : 0 ≤ v := hv ▸ integral_nonneg fun ω ↦ sq_nonneg _
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  have h1 : IntegrableOn (fun p : ℝ × ℝ ↦ constSignalWeight v p • Y₀Lp)
      (sheetRect z) posQuadMeasure :=
    integrableOn_sheetRect_of_continuous
      ((continuous_constSignalWeight v hv0).smul continuous_const) z
  have h2 := integrableOn_weight_smul_sheet₂ hN hv0 z
  have hdrift : driftIntLp (fun u ↦ (constSignalCoeff 0).G u / (constSignalCoeff 0).D u)
      (fun w ↦ signalL2 hN (constSignalCoeff 0) w - bestFilterL2 hN (constSignalCoeff 0) w) z =
      (∫ p in sheetRect z, constSignalWeight v p ∂posQuadMeasure) • Y₀Lp -
        ∫ p in sheetRect z, (constSignalWeight v p * v) •
          hN.sheet₂.toL2 (toNNPair p) ∂posQuadMeasure := by
    rw [driftIntLp_def]
    have hcongr : ∫ p in sheetRect z,
        ((constSignalCoeff 0).G (toNNPair p) / (constSignalCoeff 0).D (toNNPair p)) •
          (signalL2 hN (constSignalCoeff 0) (toNNPair p) -
            bestFilterL2 hN (constSignalCoeff 0) (toNNPair p)) ∂posQuadMeasure =
        ∫ p in sheetRect z, (constSignalWeight v p • Y₀Lp -
          (constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p)) ∂posQuadMeasure := by
      refine setIntegral_congr_fun (measurableSet_sheetRect z) fun p _ ↦ ?_
      rw [constSignalCoeff_G_apply, constSignalCoeff_D_apply, div_one, one_smul,
        constSignal_residual_eq hN hm hv (toNNPair p)]
      rfl
    rw [hcongr, integral_sub h1 h2, integral_smul_const]
  rw [normalizedInnovationL2_def, hdrift]
  abel

private lemma exists_stdNormal_constSignal_system :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂),
      ∫ ω, Y₀ ω ∂P = 0 ∧ Var[Y₀; P] = 1 ∧ ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = 1 ∧
      ∀ z : ℝ≥0 × ℝ≥0,
        ‖signalL2 hN (constSignalCoeff 0) z - bestFilterL2 hN (constSignalCoeff 0) z‖ ^ 2 =
          (1 + (z.1 : ℝ) * (z.2 : ℝ))⁻¹ := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hY₀_law, _⟩ :=
    exists_continuous_filteringNoiseSystem 0 1
  obtain ⟨hm, hv, hv_int⟩ := integral_and_variance_of_gaussianReal hY₀_law
  have hv_val : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = 1 := by simpa using hv_int
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hm, by simpa using hv, hv_val, fun z ↦ ?_⟩
  rw [bestFilterL2_constSignal_error_sq, hm, hv_val, one_mul, one_div]

end SharedHelpers

/-! ### 1. Section 4 Lemma 4.2(ii)–(vi) refutations -/

section InnovationRefutations

/-- Refutation of §4 Lemma 4.2(ii) (`main.tex:386`): when `U₀ = 1 ≠ 0`,
`E[N(1, 1)] = 1 ≠ 0`. -/
theorem refute_innovation_mean_4_2_ii :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constSignalCoeff 1 ∧
      ∫ ω, Y₀ ω ∂P = 0 ∧
      Var[Y₀; P] = 1 ∧
      ∫ ω, innovationProc hN coeff (1, 1) ω ∂P = 1 ∧
      ∫ ω, innovationProc hN coeff (1, 1) ω ∂P ≠ 0 := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hY₀_law, _⟩ :=
    exists_continuous_filteringNoiseSystem 0 1
  obtain ⟨hm, hv, _⟩ := integral_and_variance_of_gaussianReal hY₀_law
  let coeff := constSignalCoeff 1
  have hmean : ∫ ω, innovationProc hN coeff (1, 1) ω ∂P = 1 := by
    simpa [coeff] using integral_innovationL2_eq_U₀ hN coeff (1, 1)
  exact ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, rfl, hm, by simpa using hv, hmean,
    by rw [hmean]; norm_num⟩

private lemma posQuadMeasure_real_sheetRect_one_one :
    posQuadMeasure.real (sheetRect (1, 1)) = 1 := by
  rw [measureReal_def, posQuadMeasure_apply_of_subset (sheetRect_subset_posQuad _),
    volume_sheetRect]
  norm_num

private lemma setIntegral_sheetRect_one_one_prod :
    ∫ p in sheetRect (1, 1), p.1 * p.2 ∂posQuadMeasure = 1 / 4 := by
  rw [setIntegral_sheetRect_posQuadMeasure_eq_Icc, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun s : ℝ ↦ s) (fun a : ℝ ↦ a)]
  have h1 : ∫ s in Icc (0 : ℝ) 1, s ∂volume = 1 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  rw [NNReal.coe_one, h1]
  norm_num

private lemma diffRect_eq :
    let Rdiff : Set (ℝ × ℝ) := Ioc (1 : ℝ) 2 ×ˢ Ioc (0 : ℝ) 1
    sheetRect (2, 1) = sheetRect (1, 1) ∪ Rdiff ∧ Disjoint (sheetRect (1, 1)) Rdiff := by
  intro Rdiff
  refine ⟨?_, ?_⟩
  · have hIoc : Ioc (0 : ℝ) 2 = Ioc 0 1 ∪ Ioc 1 2 :=
      (Ioc_union_Ioc_eq_Ioc zero_le_one (by norm_num)).symm
    rw [sheetRect_def, sheetRect_def]
    change Ioc (0 : ℝ) 2 ×ˢ Ioc (0 : ℝ) 1 =
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) ∪ (Ioc (1 : ℝ) 2 ×ˢ Ioc (0 : ℝ) 1)
    rw [hIoc, union_prod]
  · rw [Set.disjoint_left]
    rintro p hp ⟨hp1, _⟩
    rw [mem_sheetRect] at hp
    have : p.1 ≤ 1 := by simpa using hp.1.2
    linarith [hp1.1]

private lemma diffRect_subset_posQuad :
    Ioc (1 : ℝ) 2 ×ˢ Ioc (0 : ℝ) 1 ⊆ Ioi 0 ×ˢ Ioi 0 :=
  fun _ hp ↦ ⟨lt_trans zero_lt_one hp.1.1, hp.2.1⟩

private lemma posQuadMeasure_real_diffRect :
    posQuadMeasure.real (Ioc (1 : ℝ) 2 ×ˢ Ioc (0 : ℝ) 1) = 1 := by
  rw [measureReal_def, posQuadMeasure_apply_of_subset diffRect_subset_posQuad,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
  norm_num

private lemma setIntegral_diffRect_snd :
    ∫ p in Ioc (1 : ℝ) 2 ×ˢ Ioc (0 : ℝ) 1, p.2 ∂posQuadMeasure = 1 / 2 := by
  rw [posQuadMeasure_restrict_of_subset diffRect_subset_posQuad, Measure.volume_eq_prod,
    show (fun p : ℝ × ℝ ↦ p.2) = fun p ↦ (1 : ℝ) * p.2 from funext fun _ ↦ (one_mul _).symm,
    setIntegral_prod_mul (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y)]
  have h1 : ∫ _ in Ioc (1 : ℝ) 2, (1 : ℝ) ∂volume = 1 := by
    rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const]
    norm_num
  have h2 : ∫ y in Ioc (0 : ℝ) 1, y ∂volume = 1 / 2 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
  rw [h1, h2]; norm_num

private lemma inner_Y₀Lp_Wsheet_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) {v : ℝ} (hv : 0 ≤ v) (s : Set (ℝ × ℝ))
    (hs : s ⊆ sheetRect (2, 1)) :
    ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀,
      ∫ p in s, (constSignalWeight v p * v) •
        hN.sheet₂.toL2 (toNNPair p) ∂posQuadMeasure⟫_ℝ = 0 := by
  let L := innerSL ℝ (hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀)
  have hint := (integrableOn_weight_smul_sheet₂ hN hv (2, 1)).mono_set hs
  change L (∫ p in s, (constSignalWeight v p * v) •
      hN.sheet₂.toL2 (toNNPair p) ∂posQuadMeasure) = 0
  rw [← L.integral_comp_comm hint]
  refine setIntegral_eq_zero_of_forall_eq_zero fun p _ ↦ ?_
  change ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀,
    (constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p)⟫_ℝ = 0
  rw [inner_smul_right, inner_Y₀Lp_sheet₂ hN, mul_zero]

private lemma alpha_one_lb :
    8 / 9 ≤ ∫ p in sheetRect (1, 1), constSignalWeight (1 / 8) p ∂posQuadMeasure := by
  have hconst : (8 / 9 : ℝ) = ∫ _ in sheetRect (1, 1), (8 / 9 : ℝ) ∂posQuadMeasure := by
    rw [setIntegral_const, smul_eq_mul, posQuadMeasure_real_sheetRect_one_one, one_mul]
  rw [hconst]
  refine setIntegral_mono_on (integrableOn_const (posQuadMeasure_sheetRect_ne_top (1, 1)))
    (integrableOn_sheetRect_of_continuous (continuous_constSignalWeight _ (by norm_num)) (1, 1))
    (measurableSet_sheetRect (1, 1)) fun p hp ↦ ?_
  have hcoe := coe_toNNPair_of_mem_sheetRect hp
  rw [mem_sheetRect] at hp
  have hp1 : 0 ≤ p.1 ∧ p.1 ≤ 1 := ⟨hp.1.1.le, by simpa using hp.1.2⟩
  have hp2 : 0 ≤ p.2 ∧ p.2 ≤ 1 := ⟨hp.2.1.le, by simpa using hp.2.2⟩
  dsimp only [constSignalWeight]
  rw [hcoe.1, hcoe.2]
  exact (inv_anti₀ (by nlinarith [hp1.1, hp2.1])
    (by nlinarith : 1 + (1 / 8 : ℝ) * p.1 * p.2 ≤ 9 / 8)).trans_eq' (by norm_num)

private lemma norm_sq_innovation_one_one_v_one_eighth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hm : ∫ ω, Y₀ ω ∂P = 0)
    (hv : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = 1 / 8) :
    1 + 47 / 1296 ≤ ‖normalizedInnovationL2 hN (constSignalCoeff 0) (1, 1)‖ ^ 2 := by
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  let v : ℝ := 1 / 8
  have hv0 : 0 ≤ v := by norm_num
  let α₁ : ℝ := ∫ p in sheetRect (1, 1), constSignalWeight v p ∂posQuadMeasure
  let W₁ : Lp ℝ 2 P := ∫ p in sheetRect (1, 1),
    (constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p) ∂posQuadMeasure
  have hdec := normalizedInnovation_constSignal_decomp hN hm hv (1, 1)
  change normalizedInnovationL2 hN (constSignalCoeff 0) (1, 1) =
    α₁ • Y₀Lp + (hN.sheet₂.toL2 (1, 1) - W₁) at hdec
  have horth : ⟪α₁ • Y₀Lp, hN.sheet₂.toL2 (1, 1) - W₁⟫_ℝ = 0 := by
    rw [inner_smul_left, conj_trivial, inner_sub_right, inner_Y₀Lp_sheet₂ hN,
      inner_Y₀Lp_Wsheet_eq_zero hN hv0 (sheetRect (1, 1)) (sheetRect_mono (by norm_num)),
      sub_zero, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (α₁ • Y₀Lp) (hN.sheet₂.toL2 (1, 1) - W₁) horth
  rw [← hdec] at hpyth
  simp only [← sq] at hpyth
  have hY₀_norm : ‖α₁ • Y₀Lp‖ ^ 2 = α₁ ^ 2 * (1 / 8) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_Y₀Lp_sq_of_zero_mean hN hv]
  have hBW_ub : ⟪hN.sheet₂.toL2 (1, 1), W₁⟫_ℝ ≤ 1 / 32 := by
    let L := innerSL ℝ (hN.sheet₂.toL2 (1, 1))
    have hintW := integrableOn_weight_smul_sheet₂ hN hv0 (1, 1)
    change L W₁ ≤ 1 / 32
    rw [← L.integral_comp_comm hintW]
    have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ (1 / 8 : ℝ) * (p.1 * p.2))
        (sheetRect (1, 1)) posQuadMeasure :=
      integrableOn_sheetRect_of_continuous (by fun_prop) (1, 1)
    calc ∫ p in sheetRect (1, 1),
          L ((constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p)) ∂posQuadMeasure
        ≤ ∫ p in sheetRect (1, 1), (1 / 8 : ℝ) * (p.1 * p.2) ∂posQuadMeasure := by
          refine setIntegral_mono_on (L.integrable_comp hintW) hint2
            (measurableSet_sheetRect (1, 1)) fun p hp ↦ ?_
          have hp_le := toNNPair_mem_Iic_of_mem_sheetRect hp
          have hcoe := coe_toNNPair_of_mem_sheetRect hp
          change ⟪hN.sheet₂.toL2 (1, 1),
            (constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p)⟫_ℝ ≤ _
          rw [inner_smul_right, hN.sheet₂.inner_toL2, twoParamSheetCov_def,
            min_eq_right (NNReal.coe_le_coe.mpr hp_le.1),
            min_eq_right (NNReal.coe_le_coe.mpr hp_le.2), hcoe.1, hcoe.2]
          rw [mem_sheetRect] at hp
          have hwt : constSignalWeight v p * v ≤ 1 / 8 := by
            have := constSignalWeight_le_one v hv0 p; nlinarith
          exact mul_le_mul_of_nonneg_right hwt (mul_nonneg hp.1.1.le hp.2.1.le)
      _ = 1 / 32 := by
          rw [integral_const_mul, setIntegral_sheetRect_one_one_prod]; norm_num
  have hsub_sq : 15 / 16 ≤ ‖hN.sheet₂.toL2 (1, 1) - W₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hN.sheet₂.norm_toL2_sq,
      real_inner_comm (hN.sheet₂.toL2 (1, 1)) W₁]
    norm_num
    linarith [hBW_ub, sq_nonneg ‖W₁‖]
  have hα₁_lb : 8 / 9 ≤ α₁ := alpha_one_lb
  have hα_sq : (8 / 9 : ℝ) ^ 2 ≤ α₁ ^ 2 := by nlinarith
  nlinarith

/-- Refutation of §4 Lemma 4.2(iii) (`main.tex:388`): for `Y₀ ~ N(0, 1/8)` and `F = C = 0`,
`G = D = 1`, `U₀ = 0`, `E[N(1, 1)²] ≥ 1 + 47/1296 > 1 = ∫_[0,1]² D²`. -/
theorem refute_innovation_variance_4_2_iii :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constSignalCoeff 0 ∧
      ∫ ω, Y₀ ω ∂P = 0 ∧
      Var[Y₀; P] = 1 / 8 ∧
      1 + 47 / 1296 ≤ ‖innovationL2 hN coeff (1, 1)‖ ^ 2 ∧
      ‖innovationL2 hN coeff (1, 1)‖ ^ 2 ≠
        ∫ p in sheetRect (1, 1), (coeff.D (toNNPair p)) ^ 2 ∂posQuadMeasure := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hY₀_law, _⟩ :=
    exists_continuous_filteringNoiseSystem 0 (1 / 8)
  obtain ⟨hm, hv, hv_int⟩ := integral_and_variance_of_gaussianReal hY₀_law
  have hv_val : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = 1 / 8 := by simpa using hv_int
  have hlb := norm_sq_innovation_one_one_v_one_eighth hN hm hv_val
  let coeff := constSignalCoeff 0
  rw [← innovation_constSignal_eq_normalized hN (1, 1)] at hlb
  have hrhs : ∫ p in sheetRect (1, 1), (coeff.D (toNNPair p)) ^ 2 ∂posQuadMeasure = 1 := by
    have h1 : (fun p : ℝ × ℝ ↦ (coeff.D (toNNPair p)) ^ 2) = fun _ ↦ (1 : ℝ) :=
      funext fun p ↦ by simp [coeff]
    rw [h1, setIntegral_const, smul_eq_mul, posQuadMeasure_real_sheetRect_one_one, mul_one]
  exact ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, rfl, hm, by simpa using hv, hlb, by linarith⟩

/-- Refutation of §4 Lemma 4.2(v) (`main.tex:398`): `E[M(1, 1)²] ≠ min 1 1 * min 1 1`. -/
theorem refute_normalizedInnovation_cov_4_2_v :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constSignalCoeff 0 ∧
      ∫ ω, Y₀ ω ∂P = 0 ∧
      Var[Y₀; P] = 1 / 8 ∧
      1 + 47 / 1296 ≤
        ⟪normalizedInnovationL2 hN coeff (1, 1), normalizedInnovationL2 hN coeff (1, 1)⟫_ℝ ∧
      ⟪normalizedInnovationL2 hN coeff (1, 1), normalizedInnovationL2 hN coeff (1, 1)⟫_ℝ ≠
        min (1 : ℝ) 1 * min (1 : ℝ) 1 ∧
      ∫ ω, normalizedInnovationProc hN coeff (1, 1) ω *
        normalizedInnovationProc hN coeff (1, 1) ω ∂P ≠ min (1 : ℝ) 1 * min (1 : ℝ) 1 := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hY₀_law, _⟩ :=
    exists_continuous_filteringNoiseSystem 0 (1 / 8)
  obtain ⟨hm, hv, hv_int⟩ := integral_and_variance_of_gaussianReal hY₀_law
  have hv_val : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = 1 / 8 := by simpa using hv_int
  let coeff := constSignalCoeff 0
  have hlb : 1 + 47 / 1296 ≤
      ⟪normalizedInnovationL2 hN coeff (1, 1), normalizedInnovationL2 hN coeff (1, 1)⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact norm_sq_innovation_one_one_v_one_eighth hN hm hv_val
  have hint_eq : ∫ ω, normalizedInnovationProc hN coeff (1, 1) ω *
      normalizedInnovationProc hN coeff (1, 1) ω ∂P =
      ⟪normalizedInnovationL2 hN coeff (1, 1), normalizedInnovationL2 hN coeff (1, 1)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [normalizedInnovationProc_apply, RCLike.inner_apply, conj_trivial]
  have hmin : min (1 : ℝ) 1 * min (1 : ℝ) 1 = 1 := by norm_num
  exact ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, rfl, hm, by simpa using hv, hlb,
    by linarith, by rw [hint_eq]; linarith⟩

/-- Refutation of §4 Lemma 4.2(vi) (`main.tex:400`): the normalized innovation process `M` is
not a two-parameter Brownian sheet. -/
theorem refute_normalizedInnovation_isBrownianSheet_4_2_vi :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constSignalCoeff 0 ∧
      ∫ ω, Y₀ ω ∂P = 0 ∧
      Var[Y₀; P] = 1 / 8 ∧
      ¬ IsTwoParamBrownianSheet (normalizedInnovationProc hN coeff) P := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, hc, hm, hv, hlb, _, hint_ne⟩ :=
    refute_normalizedInnovation_cov_4_2_v
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, hc, hm, hv, fun hM ↦ ?_⟩
  have heq := hM.integral_mul_eval (1, 1) (1, 1)
  rw [twoParamSheetCov_def] at heq
  exact hint_ne heq

private lemma inner_innovation_increment_v_one_eighth {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hm : ∫ ω, Y₀ ω ∂P = 0)
    (hv : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = 1 / 8) :
    19 / 720 ≤ ⟪innovationL2 hN (constSignalCoeff 0) (1, 1),
      innovationL2 hN (constSignalCoeff 0) (2, 1) -
        innovationL2 hN (constSignalCoeff 0) (1, 1)⟫_ℝ := by
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  let v : ℝ := 1 / 8
  have hv0 : 0 ≤ v := by norm_num
  let Rdiff : Set (ℝ × ℝ) := Ioc (1 : ℝ) 2 ×ˢ Ioc (0 : ℝ) 1
  have hRdiff_meas : MeasurableSet Rdiff := measurableSet_Ioc.prod measurableSet_Ioc
  have hsplit := diffRect_eq
  let α₁ : ℝ := ∫ p in sheetRect (1, 1), constSignalWeight v p ∂posQuadMeasure
  let α₂ : ℝ := ∫ p in sheetRect (2, 1), constSignalWeight v p ∂posQuadMeasure
  let Δα : ℝ := ∫ p in Rdiff, constSignalWeight v p ∂posQuadMeasure
  let W₁ : Lp ℝ 2 P := ∫ p in sheetRect (1, 1),
    (constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p) ∂posQuadMeasure
  let W₂ : Lp ℝ 2 P := ∫ p in sheetRect (2, 1),
    (constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p) ∂posQuadMeasure
  let ΔW : Lp ℝ 2 P := ∫ p in Rdiff,
    (constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p) ∂posQuadMeasure
  have hcw : ∀ z, IntegrableOn (constSignalWeight v) (sheetRect z) posQuadMeasure :=
    integrableOn_sheetRect_of_continuous (continuous_constSignalWeight v hv0)
  have hΔα_eq : α₂ - α₁ = Δα := by
    have hadd : α₂ = α₁ + Δα := by
      dsimp only [α₂, α₁, Δα]
      rw [hsplit.1]
      exact setIntegral_union hsplit.2 hRdiff_meas (hcw (1, 1))
        ((hcw (2, 1)).mono_set (hsplit.1 ▸ subset_union_right))
    linarith
  have hΔW_eq : W₂ - W₁ = ΔW := by
    have hint2 := integrableOn_weight_smul_sheet₂ hN hv0 (2, 1)
    have hadd : W₂ = W₁ + ΔW := by
      dsimp only [W₂, W₁, ΔW]
      rw [hsplit.1]
      exact setIntegral_union hsplit.2 hRdiff_meas
        (integrableOn_weight_smul_sheet₂ hN hv0 (1, 1))
        (hint2.mono_set (hsplit.1 ▸ subset_union_right))
    rw [hadd]; abel
  have hN₁ : innovationL2 hN (constSignalCoeff 0) (1, 1) =
      α₁ • Y₀Lp + (hN.sheet₂.toL2 (1, 1) - W₁) := by
    rw [innovation_constSignal_eq_normalized, normalizedInnovation_constSignal_decomp hN hm hv]
  have hN₂ : innovationL2 hN (constSignalCoeff 0) (2, 1) =
      α₂ • Y₀Lp + (hN.sheet₂.toL2 (2, 1) - W₂) := by
    rw [innovation_constSignal_eq_normalized, normalizedInnovation_constSignal_decomp hN hm hv]
  let ΔB₂ : Lp ℝ 2 P := hN.sheet₂.toL2 (2, 1) - hN.sheet₂.toL2 (1, 1)
  have hΔN : innovationL2 hN (constSignalCoeff 0) (2, 1) -
      innovationL2 hN (constSignalCoeff 0) (1, 1) = Δα • Y₀Lp + (ΔB₂ - ΔW) := by
    rw [hN₁, hN₂, ← hΔα_eq, ← hΔW_eq]; dsimp only [ΔB₂]; module
  have hY₀_ΔB₂ : ⟪Y₀Lp, ΔB₂⟫_ℝ = 0 := by
    dsimp only [ΔB₂]
    rw [inner_sub_right, inner_Y₀Lp_sheet₂ hN, inner_Y₀Lp_sheet₂ hN, sub_zero]
  have hY₀_W₁ := inner_Y₀Lp_Wsheet_eq_zero hN hv0 (sheetRect (1, 1))
    (sheetRect_mono (by norm_num))
  have hY₀_ΔW := inner_Y₀Lp_Wsheet_eq_zero hN hv0 Rdiff (hsplit.1 ▸ subset_union_right)
  have hsplit_inner : ⟪innovationL2 hN (constSignalCoeff 0) (1, 1),
      innovationL2 hN (constSignalCoeff 0) (2, 1) -
        innovationL2 hN (constSignalCoeff 0) (1, 1)⟫_ℝ =
      α₁ * Δα * (1 / 8) + ⟪hN.sheet₂.toL2 (1, 1), ΔB₂⟫_ℝ - ⟪W₁, ΔB₂⟫_ℝ -
        ⟪hN.sheet₂.toL2 (1, 1), ΔW⟫_ℝ + ⟪W₁, ΔW⟫_ℝ := by
    rw [hΔN, hN₁]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [real_inner_self_eq_norm_sq, norm_Y₀Lp_sq_of_zero_mean hN hv, hY₀_ΔB₂, hY₀_ΔW,
      real_inner_comm Y₀Lp (hN.sheet₂.toL2 (1, 1)), inner_Y₀Lp_sheet₂ hN,
      real_inner_comm Y₀Lp W₁, hY₀_W₁]
    ring
  have hB_ΔB : ⟪hN.sheet₂.toL2 (1, 1), ΔB₂⟫_ℝ = 0 := by
    dsimp only [ΔB₂]
    rw [inner_sub_right, hN.sheet₂.inner_toL2, hN.sheet₂.inner_toL2, twoParamSheetCov_def,
      twoParamSheetCov_def]
    norm_num
  have hW₁_ΔB : ⟪W₁, ΔB₂⟫_ℝ = 0 := by
    let L := innerSL ℝ ΔB₂
    have hint1 := integrableOn_weight_smul_sheet₂ hN hv0 (1, 1)
    rw [real_inner_comm]
    change L W₁ = 0
    rw [← L.integral_comp_comm hint1]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
    have hp_le := toNNPair_mem_Iic_of_mem_sheetRect hp
    change ⟪ΔB₂, (constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p)⟫_ℝ = 0
    rw [inner_smul_right, real_inner_comm (hN.sheet₂.toL2 (toNNPair p)) ΔB₂,
      show ⟪hN.sheet₂.toL2 (toNNPair p), ΔB₂⟫_ℝ = 0 by
      dsimp only [ΔB₂]
      rw [inner_sub_right, hN.sheet₂.inner_toL2, hN.sheet₂.inner_toL2, twoParamSheetCov_def,
        twoParamSheetCov_def, min_eq_left ((NNReal.coe_le_coe.mpr hp_le.1).trans (by norm_num)),
        min_eq_left (NNReal.coe_le_coe.mpr hp_le.1),
        min_eq_left (NNReal.coe_le_coe.mpr hp_le.2), sub_self], mul_zero]
  have hW₁_ΔW : 0 ≤ ⟪W₁, ΔW⟫_ℝ := by
    let L := innerSL ℝ ΔW
    have hint1 := integrableOn_weight_smul_sheet₂ hN hv0 (1, 1)
    have hintR := (integrableOn_weight_smul_sheet₂ hN hv0 (2, 1)).mono_set
      (hsplit.1 ▸ subset_union_right)
    rw [real_inner_comm]
    change 0 ≤ L W₁
    rw [← L.integral_comp_comm hint1]
    refine setIntegral_nonneg (measurableSet_sheetRect (1, 1)) fun p _ ↦ ?_
    change 0 ≤ ⟪ΔW, (constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p)⟫_ℝ
    rw [inner_smul_right, real_inner_comm (hN.sheet₂.toL2 (toNNPair p)) ΔW]
    let Lp2 := innerSL ℝ (hN.sheet₂.toL2 (toNNPair p))
    have hinner : 0 ≤ ⟪hN.sheet₂.toL2 (toNNPair p), ΔW⟫_ℝ := by
      change 0 ≤ Lp2 ΔW
      rw [← Lp2.integral_comp_comm hintR]
      refine setIntegral_nonneg hRdiff_meas fun q _ ↦ ?_
      change 0 ≤ ⟪hN.sheet₂.toL2 (toNNPair p),
        (constSignalWeight v q * v) • hN.sheet₂.toL2 (toNNPair q)⟫_ℝ
      rw [inner_smul_right, hN.sheet₂.inner_toL2]
      exact mul_nonneg (mul_nonneg (constSignalWeight_nonneg v hv0 q) hv0)
        (twoParamSheetCov_nonneg _ _)
    exact mul_nonneg (mul_nonneg (constSignalWeight_nonneg v hv0 p) hv0) hinner
  have hα₁_lb : 8 / 9 ≤ α₁ := alpha_one_lb
  have hΔα_lb : 4 / 5 ≤ Δα := by
    have hRdiff_ne_top : posQuadMeasure Rdiff ≠ ∞ := by
      rw [posQuadMeasure_apply_of_subset diffRect_subset_posQuad, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hconst : (4 / 5 : ℝ) = ∫ _ in Rdiff, (4 / 5 : ℝ) ∂posQuadMeasure := by
      rw [setIntegral_const, smul_eq_mul, posQuadMeasure_real_diffRect, one_mul]
    rw [hconst]
    refine setIntegral_mono_on (integrableOn_const hRdiff_ne_top)
      ((hcw (2, 1)).mono_set (hsplit.1 ▸ subset_union_right)) hRdiff_meas fun p hp ↦ ?_
    have hcoe := coe_toNNPair_of_mem_sheetRect (hsplit.1 ▸ subset_union_right hp)
    have hp1 : 0 ≤ p.1 ∧ p.1 ≤ 2 := ⟨le_trans zero_le_one hp.1.1.le, hp.1.2⟩
    have hp2 : 0 ≤ p.2 ∧ p.2 ≤ 1 := ⟨hp.2.1.le, hp.2.2⟩
    dsimp only [constSignalWeight]
    rw [hcoe.1, hcoe.2]
    exact (inv_anti₀ (by dsimp only [v]; nlinarith [hp1.1, hp2.1])
      (by nlinarith : 1 + v * p.1 * p.2 ≤ 5 / 4)).trans_eq' (by norm_num)
  have hB₁_ΔW_ub : ⟪hN.sheet₂.toL2 (1, 1), ΔW⟫_ℝ ≤ 1 / 16 := by
    let L := innerSL ℝ (hN.sheet₂.toL2 (1, 1))
    have hintR := (integrableOn_weight_smul_sheet₂ hN hv0 (2, 1)).mono_set
      (hsplit.1 ▸ subset_union_right)
    change L ΔW ≤ 1 / 16
    rw [← L.integral_comp_comm hintR]
    have hint2 : IntegrableOn (fun p : ℝ × ℝ ↦ (1 / 8 : ℝ) * p.2) Rdiff posQuadMeasure := by
      have hicc : IntegrableOn (fun p : ℝ × ℝ ↦ (1 / 8 : ℝ) * p.2)
          (Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) volume :=
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (1 / 8 : ℝ) * p.2
          ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, posQuadMeasure_restrict_of_subset diffRect_subset_posQuad]
      exact hicc.mono_set
        (prod_subset_prod_iff.mpr (Or.inl ⟨Ioc_subset_Icc_self, Ioc_subset_Icc_self⟩))
    calc ∫ p in Rdiff, L ((constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p))
          ∂posQuadMeasure
        ≤ ∫ p in Rdiff, (1 / 8 : ℝ) * p.2 ∂posQuadMeasure := by
          refine setIntegral_mono_on (L.integrable_comp hintR) hint2 hRdiff_meas fun p hp ↦ ?_
          have hcoe := coe_toNNPair_of_mem_sheetRect (hsplit.1 ▸ subset_union_right hp)
          change ⟪hN.sheet₂.toL2 (1, 1),
            (constSignalWeight v p * v) • hN.sheet₂.toL2 (toNNPair p)⟫_ℝ ≤ _
          rw [inner_smul_right, hN.sheet₂.inner_toL2, twoParamSheetCov_def, hcoe.1, hcoe.2]
          dsimp only
          rw [NNReal.coe_one, min_eq_left (by linarith [hp.1.1] : (1 : ℝ) ≤ p.1),
            min_eq_right (hp.2.2 : p.2 ≤ 1), one_mul]
          have hwt : constSignalWeight v p * v ≤ 1 / 8 := by
            have := constSignalWeight_le_one v hv0 p; nlinarith
          exact mul_le_mul_of_nonneg_right hwt hp.2.1.le
      _ = 1 / 16 := by
          rw [integral_const_mul, setIntegral_diffRect_snd]; norm_num
  rw [hsplit_inner, hB_ΔB, hW₁_ΔB]
  nlinarith

/-- Refutation of §4 Lemma 4.2(iv) (`main.tex:390`, orthogonal increments): for `Y₀ ~ N(0, 1/8)`
and `F = C = 0, G = D = 1, U₀ = 0`, `⟪N(1, 1), N(2, 1) - N(1, 1)⟫ ≥ 19/720 > 0`. -/
theorem refute_innovation_orthIncrements_4_2_iv :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constSignalCoeff 0 ∧
      ∫ ω, Y₀ ω ∂P = 0 ∧
      Var[Y₀; P] = 1 / 8 ∧
      19 / 720 ≤ ⟪innovationL2 hN coeff (1, 1),
        innovationL2 hN coeff (2, 1) - innovationL2 hN coeff (1, 1)⟫_ℝ ∧
      ⟪innovationL2 hN coeff (1, 1),
        innovationL2 hN coeff (2, 1) - innovationL2 hN coeff (1, 1)⟫_ℝ ≠ 0 := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hY₀_law, _⟩ :=
    exists_continuous_filteringNoiseSystem 0 (1 / 8)
  obtain ⟨hm, hv, hv_int⟩ := integral_and_variance_of_gaussianReal hY₀_law
  have hv_val : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = 1 / 8 := by simpa using hv_int
  have hlb := inner_innovation_increment_v_one_eighth hN hm hv_val
  exact ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, constSignalCoeff 0, rfl, hm, by simpa using hv, hlb,
    by linarith⟩

/-- Refutation of §4 Lemma 4.2(iv) (`main.tex:390`, independent increments): for `Y₀ ~ N(0, 1/8)`
and `F = C = 0, G = D = 1, U₀ = 0`, `N(1, 1)` and `N(2, 1) - N(1, 1)` are not independent. -/
theorem refute_innovation_indepIncrements_4_2_iv :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constSignalCoeff 0 ∧
      ∫ ω, Y₀ ω ∂P = 0 ∧
      Var[Y₀; P] = 1 / 8 ∧
      ¬ IndepFun (innovationProc hN coeff (1, 1))
        (fun ω ↦ innovationProc hN coeff (2, 1) ω - innovationProc hN coeff (1, 1) ω) P := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, hc, hm, hv, _, hne⟩ :=
    refute_innovation_orthIncrements_4_2_iv
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, hc, hm, hv, fun hind ↦ ?_⟩
  let X := innovationL2 hN coeff (1, 1)
  let Z := innovationL2 hN coeff (2, 1) - innovationL2 hN coeff (1, 1)
  have heqX : innovationProc hN coeff (1, 1) = (X : Ω → ℝ) :=
    funext fun ω ↦ innovationProc_apply hN coeff (1, 1) ω
  have heqZ : (fun ω ↦ innovationProc hN coeff (2, 1) ω - innovationProc hN coeff (1, 1) ω) =
      ((innovationL2 hN coeff (2, 1) : Ω → ℝ) - (X : Ω → ℝ)) :=
    funext fun ω ↦ by simp only [Pi.sub_apply, innovationProc_apply, X]
  have hmX : MemLp (innovationProc hN coeff (1, 1)) 2 P := heqX ▸ Lp.memLp X
  have heqX2 : innovationProc hN coeff (2, 1) = (innovationL2 hN coeff (2, 1) : Ω → ℝ) :=
    funext fun ω ↦ innovationProc_apply hN coeff (2, 1) ω
  have hmX2 : MemLp (innovationProc hN coeff (2, 1)) 2 P :=
    heqX2 ▸ Lp.memLp (innovationL2 hN coeff (2, 1))
  have hmZ : MemLp (fun ω ↦ innovationProc hN coeff (2, 1) ω -
      innovationProc hN coeff (1, 1) ω) 2 P :=
    heqZ ▸ (Lp.memLp (innovationL2 hN coeff (2, 1))).sub (Lp.memLp X)
  have hcov0 := hind.covariance_eq_zero hmX hmZ
  have hmeanX : ∫ ω, innovationProc hN coeff (1, 1) ω ∂P = 0 :=
    integral_innovationL2_eq_zero hN (by rw [hc, constSignalCoeff_U₀]) (1, 1)
  have hmeanZ : ∫ ω, (innovationProc hN coeff (2, 1) ω - innovationProc hN coeff (1, 1) ω) ∂P =
      0 := by
    rw [integral_sub (hmX2.integrable one_le_two) (hmX.integrable one_le_two),
      integral_innovationL2_eq_zero hN (by rw [hc, constSignalCoeff_U₀]) (2, 1), hmeanX, sub_zero]
  rw [covariance_eq_sub hmX hmZ, hmeanX, zero_mul, sub_zero] at hcov0
  have hin : ⟪X, Z⟫_ℝ = ∫ ω, innovationProc hN coeff (1, 1) ω *
      (innovationProc hN coeff (2, 1) ω - innovationProc hN coeff (1, 1) ω) ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (innovationL2 hN coeff (2, 1)) X] with ω hω
    simp only [X, Z, hω, Pi.sub_apply, RCLike.inner_apply, conj_trivial, innovationProc_apply,
      mul_comm]
  rw [hin] at hne
  exact hne hcov0

end InnovationRefutations

/-! ### 2. Section 5 `\label{4.1}`, §6 Theorem `\label{5.1}`(i)–(ii), and §7.1 SDE refutations -/

section FilterEquationRefutations

private lemma setIntegral_inv_one_add_mul_sq_ge :
    7 / 12 ≤ ∫ p in sheetRect (1, 1), (1 + p.1 * p.2)⁻¹ ^ 2 ∂posQuadMeasure := by
  have hint_icc : IntegrableOn (fun p : ℝ × ℝ ↦ (1 + p.1 * p.2)⁻¹ ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume :=
    (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) fun p hp ↦ by
      have := hp.1.1; have := hp.2.1; positivity) 2).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [setIntegral_sheetRect_posQuadMeasure_eq_Icc, NNReal.coe_one, Measure.volume_eq_prod,
    setIntegral_prod _ hint_icc]
  have hinner (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∫ a in Icc (0 : ℝ) 1, (1 + s * a)⁻¹ ^ 2 ∂volume = (1 + s)⁻¹ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hF : ∀ a ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x ↦ x / (1 + s * x)) ((1 + s * a)⁻¹ ^ 2) a := fun a ha ↦ by
      rw [uIcc_of_le zero_le_one] at ha
      have hne : 1 + s * a ≠ 0 := by have := hs.1; have := ha.1; positivity
      refine ((hasDerivAt_id a).div (((hasDerivAt_id a).const_mul s).const_add 1) hne).congr_deriv
        ?_
      simp only [id_eq]
      field_simp
      ring
    have hint_a : IntervalIntegrable (fun a : ℝ ↦ (1 + s * a)⁻¹ ^ 2) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      refine ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop) fun a ha ↦ ?_) 2
      have := hs.1; have := ha.1; positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_a]
    simp [mul_one, mul_zero, one_div]
  have houter : ∫ s in Icc (0 : ℝ) 1, (∫ a in Icc (0 : ℝ) 1, (1 + s * a)⁻¹ ^ 2 ∂volume) ∂volume =
      ∫ s in (0 : ℝ)..1, (1 + s)⁻¹ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le zero_le_one] at hs
    exact hinner s (Ioc_subset_Icc_self hs)
  rw [houter]
  have hint_01 : IntervalIntegrable (fun s : ℝ ↦ (1 + s)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ by linarith [hs.1]
  have h12 := hint_01.mono_set (uIcc_subset_uIcc_left (by norm_num : (1 / 2 : ℝ) ∈ uIcc 0 1))
  have h21 := hint_01.mono_set (uIcc_subset_uIcc_right (by norm_num : (1 / 2 : ℝ) ∈ uIcc 0 1))
  rw [← intervalIntegral.integral_add_adjacent_intervals h12 h21]
  have hpart1 : 1 / 3 ≤ ∫ s in (0 : ℝ)..(1 / 2), (1 + s)⁻¹ := by
    have hc : (1 / 3 : ℝ) = ∫ _ in (0 : ℝ)..(1 / 2), (2 / 3 : ℝ) := by
      rw [intervalIntegral.integral_const]; norm_num
    rw [hc]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const h12
      fun s hs ↦ (inv_anti₀ (by linarith [hs.1]) (by linarith [hs.2] : 1 + s ≤ 3 / 2)).trans_eq'
        (by norm_num)
  have hpart2 : 1 / 4 ≤ ∫ s in (1 / 2 : ℝ)..1, (1 + s)⁻¹ := by
    have hc : (1 / 4 : ℝ) = ∫ _ in (1 / 2 : ℝ)..1, (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const]; norm_num
    rw [hc]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const h21
      fun s hs ↦ (inv_anti₀ (by linarith [hs.1]) (by linarith [hs.2] : 1 + s ≤ 2)).trans_eq'
        (by norm_num)
  linarith

private lemma inner_Y₀Lp_bestFilter_one_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hm : ∫ ω, Y₀ ω ∂P = 0)
    (hv : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = 1) :
    ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀, bestFilterL2 hN (constSignalCoeff 0) (1, 1)⟫_ℝ =
      1 / 2 := by
  have := hN.isProbabilityMeasure
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  have hbf : bestFilterL2 hN (constSignalCoeff 0) (1, 1) =
      (1 / 2 : ℝ) • (Y₀Lp + hN.sheet₂.toL2 (1, 1)) := by
    rw [bestFilterL2_constSignal, hm, hv, lp_const_zero_eq_zero, sub_zero, add_zero,
      obsL2_constSignal, lp_const_zero_eq_zero, zero_add]
    norm_num
    module
  rw [hbf, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq,
    norm_Y₀Lp_sq_of_zero_mean hN hv, inner_Y₀Lp_sheet₂ hN, add_zero]
  norm_num

private lemma rhs_S_eq_res_add_sheetWiener {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hm : ∫ ω, Y₀ ω ∂P = 0)
    {S : ℝ≥0 × ℝ≥0 → ℝ} (hS_meas : Measurable S) {M : ℝ}
    (hS_bd : ∀ u : ℝ≥0 × ℝ≥0, u ≤ (1, 1) → |S u| ≤ M) :
    Lp.const 2 P (∫ ω, Y₀ ω ∂P) - driftIntLp S (bestFilterL2 hN (constSignalCoeff 0)) (1, 1) +
        obsWienerInt hN (constSignalCoeff 0) (1, 1) (fun p ↦ S (toNNPair p)) =
      driftIntLp S (fun w ↦ signalL2 hN (constSignalCoeff 0) w -
        bestFilterL2 hN (constSignalCoeff 0) w) (1, 1) +
        sheetWienerInt hN.sheet₂ (1, 1)
          (fun p ↦ S (toNNPair p) * (constSignalCoeff 0).D (toNNPair p)) := by
  let coeff := constSignalCoeff 0
  have hS_mem : MemLp ((sheetRect (1, 1)).indicator fun p ↦ S (toNNPair p)) 2 posQuadMeasure :=
    memLp_indicator_sheetRect_of_bounded (1, 1)
      (hS_meas.comp measurable_toNNPair).aestronglyMeasurable.restrict
      fun p hp ↦ hS_bd _ (toNNPair_mem_Iic_of_mem_sheetRect hp)
  have hobs := obsWienerInt_eq_add_of_memLp hN coeff hS_mem
  have hobs_drift : (∫ p in sheetRect (1, 1), (S (toNNPair p) * coeff.G (toNNPair p)) •
      signalL2 hN coeff (toNNPair p) ∂posQuadMeasure) =
      driftIntLp S (signalL2 hN coeff) (1, 1) := by
    rw [driftIntLp_def]
    refine setIntegral_congr_fun (measurableSet_sheetRect (1, 1)) fun p _ ↦ ?_
    rw [constSignalCoeff_G_apply, mul_one]
  have hint_sig := integrableOn_drift_one_one hS_meas hS_bd (continuous_signalL2 hN coeff)
  have hint_hat := integrableOn_drift_one_one hS_meas hS_bd (continuous_bestFilterL2 hN coeff)
  rw [hm, lp_const_zero_eq_zero, zero_sub, hobs, hobs_drift,
    ← driftIntLp_sub S (1, 1) hint_sig hint_hat]
  abel

private lemma inner_Y₀Lp_rhs_ge_seven_twelfths {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hm : ∫ ω, Y₀ ω ∂P = 0)
    (hv : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = 1) {S : ℝ≥0 × ℝ≥0 → ℝ}
    (hS_meas : Measurable S) {M : ℝ} (hS_bd : ∀ u : ℝ≥0 × ℝ≥0, u ≤ (1, 1) → |S u| ≤ M)
    (hS_lb : ∀ u : ℝ≥0 × ℝ≥0, u ≤ (1, 1) → (1 + (u.1 : ℝ) * (u.2 : ℝ))⁻¹ ≤ S u) :
    7 / 12 ≤ ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀,
      Lp.const 2 P (∫ ω, Y₀ ω ∂P) - driftIntLp S (bestFilterL2 hN (constSignalCoeff 0)) (1, 1) +
        obsWienerInt hN (constSignalCoeff 0) (1, 1) (fun p ↦ S (toNNPair p))⟫_ℝ := by
  let coeff := constSignalCoeff 0
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  have hint_res := integrableOn_drift_one_one hS_meas hS_bd
    ((continuous_signalL2 hN coeff).sub (continuous_bestFilterL2 hN coeff))
  have hB₂_0 : ⟪Y₀Lp, sheetWienerInt hN.sheet₂ (1, 1)
      (fun p ↦ S (toNNPair p) * coeff.D (toNNPair p))⟫_ℝ = 0 := by
    have h := (inner_signalL2_sheetWienerInt_eq_zero hN coeff (0, 0) (1, 1)
      (fun p ↦ S (toNNPair p) * coeff.D (toNNPair p))).1
    simpa [signalL2_zero_left] using h
  have hres_inner (u : ℝ≥0 × ℝ≥0) :
      ⟪signalL2 hN coeff u - bestFilterL2 hN coeff u, Y₀Lp⟫_ℝ =
        (1 + (u.1 : ℝ) * (u.2 : ℝ))⁻¹ := by
    rw [constSignal_residual_eq hN hm hv u, inner_sub_left, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial, real_inner_self_eq_norm_sq, norm_Y₀Lp_sq_of_zero_mean hN hv,
      real_inner_comm Y₀Lp (hN.sheet₂.toL2 u), inner_Y₀Lp_sheet₂ hN]
    ring
  have hinner_eq : ⟪Y₀Lp, Lp.const 2 P (∫ ω, Y₀ ω ∂P) -
        driftIntLp S (bestFilterL2 hN coeff) (1, 1) +
        obsWienerInt hN coeff (1, 1) (fun p ↦ S (toNNPair p))⟫_ℝ =
      ∫ p in sheetRect (1, 1), S (toNNPair p) * (1 + p.1 * p.2)⁻¹ ∂posQuadMeasure := by
    rw [rhs_S_eq_res_add_sheetWiener hN hm hS_meas hS_bd, inner_add_right, hB₂_0, add_zero,
      real_inner_comm]
    change ⟪driftIntLp S (signalL2 hN coeff - bestFilterL2 hN coeff) (1, 1), Y₀Lp⟫_ℝ = _
    rw [inner_driftIntLp hint_res]
    refine setIntegral_congr_fun (measurableSet_sheetRect (1, 1)) fun p hp ↦ ?_
    have hcoe := coe_toNNPair_of_mem_sheetRect hp
    change S (toNNPair p) *
      ⟪signalL2 hN coeff (toNNPair p) - bestFilterL2 hN coeff (toNNPair p), Y₀Lp⟫_ℝ = _
    rw [hres_inner (toNNPair p), hcoe.1, hcoe.2]
  have hint_sq : IntegrableOn (fun p : ℝ × ℝ ↦ (1 + p.1 * p.2)⁻¹ ^ 2)
      (sheetRect (1, 1)) posQuadMeasure := by
    refine (integrableOn_sheetRect_of_continuous
      ((continuous_constSignalWeight 1 zero_le_one).pow 2) (1, 1)).congr_fun
        (fun p hp ↦ ?_) (measurableSet_sheetRect (1, 1))
    have hcoe := coe_toNNPair_of_mem_sheetRect hp
    rw [Pi.pow_apply]
    dsimp only [constSignalWeight]
    rw [hcoe.1, hcoe.2, one_mul]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ S (toNNPair p) * (1 + p.1 * p.2)⁻¹)
      (sheetRect (1, 1)) posQuadMeasure := by
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (S (0, 0))) (hS_bd (0, 0) ⟨bot_le, bot_le⟩)
    have haes : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ S (toNNPair p) * (1 + p.1 * p.2)⁻¹)
        (posQuadMeasure.restrict (sheetRect (1, 1))) :=
      (hS_meas.comp measurable_toNNPair).aestronglyMeasurable.restrict.mul
        (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (1 + p.1 * p.2)⁻¹).aestronglyMeasurable.restrict
    have hfin : IsFiniteMeasure (posQuadMeasure.restrict (sheetRect (1, 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (posQuadMeasure_sheetRect_ne_top (1, 1)).lt_top⟩
    refine ⟨haes, (integrable_const M).hasFiniteIntegral.mono' ?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_sheetRect (1, 1))] with p hp
    have hp_le := toNNPair_mem_Iic_of_mem_sheetRect hp
    rw [mem_sheetRect] at hp
    have hp1 : 0 ≤ p.1 := hp.1.1.le
    have hp2 : 0 ≤ p.2 := hp.2.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 1 + p.1 * p.2)]
    exact (mul_le_mul_of_nonneg_right (hS_bd _ hp_le) (by positivity)).trans
      (mul_le_of_le_one_right hM0
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg hp1 hp2))))
  rw [hinner_eq]
  refine setIntegral_inv_one_add_mul_sq_ge.trans (setIntegral_mono_on hint_sq hint_prod
    (measurableSet_sheetRect (1, 1)) fun p hp ↦ ?_)
  have hp_le := toNNPair_mem_Iic_of_mem_sheetRect hp
  have hcoe := coe_toNNPair_of_mem_sheetRect hp
  rw [mem_sheetRect] at hp
  have hp1 : 0 ≤ p.1 := hp.1.1.le
  have hp2 : 0 ≤ p.2 := hp.2.1.le
  have hlb' := hS_lb (toNNPair p) hp_le
  rw [hcoe.1, hcoe.2] at hlb'
  rw [sq]
  exact mul_le_mul_of_nonneg_right hlb' (by positivity)

private lemma riemannKernel_zero_eq_one {ζ z : ℝ≥0 × ℝ≥0} (hζz : ζ ≤ z) :
    riemannKernel (0 : ℝ≥0 × ℝ≥0 → ℝ) ζ z = 1 := by
  have hsucc : ∀ n : ℕ, iteratedKernel (0 : ℝ≥0 × ℝ≥0 → ℝ) ζ (n + 1) z = 0 := fun n ↦ by
    rw [iteratedKernel_succ_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hζz.1, hζz.2⟩)]
    simp
  rw [riemannKernel_def, (summable_iteratedKernel (M := 0) fun _ _ ↦ by simp).tsum_eq_zero_add,
    iteratedKernel_zero, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hζz.1, hζz.2⟩)]
  simp [hsucc]

/-- Refutation of §6 Theorem `\label{5.1}`(i)–(ii) (`\eqref{5.2}`, `main.tex:489-499`) and §7.1
SDE (`main.tex:589-598`): for `Y₀ ~ N(0, 1)` and `constSignalCoeff 0`, the exact Kalman filter
`bestFilterL2` does not satisfy `\eqref{5.2}` at `(1, 1)`. -/
theorem refute_kalman_filter_integral_5_1_and_7_1 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constSignalCoeff 0 ∧
      ∫ ω, Y₀ ω ∂P = 0 ∧
      Var[Y₀; P] = 1 ∧
      let S_true : ℝ≥0 × ℝ≥0 → ℝ := fun z ↦ ‖signalL2 hN coeff z - bestFilterL2 hN coeff z‖ ^ 2
      bestFilterL2 hN coeff (1, 1) ≠
        Lp.const 2 P (∫ ω, signalProc hN coeff (1, 1) ω ∂P) -
          driftIntLp (fun z ↦ (coeff.G z ^ 2 / coeff.D z ^ 2) *
            riemannKernel coeff.F z (1, 1) * S_true z) (bestFilterL2 hN coeff) (1, 1) +
          obsWienerInt hN coeff (1, 1)
            (fun p ↦ (coeff.G (toNNPair p) / coeff.D (toNNPair p) ^ 2) *
              riemannKernel coeff.F (toNNPair p) (1, 1) * S_true (toNNPair p)) := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hm, hv, hv_val, hS_eq0⟩ :=
    exists_stdNormal_constSignal_system
  let coeff := constSignalCoeff 0
  let S_true : ℝ≥0 × ℝ≥0 → ℝ := fun z ↦ ‖signalL2 hN coeff z - bestFilterL2 hN coeff z‖ ^ 2
  have hS_eq (z : ℝ≥0 × ℝ≥0) : S_true z = (1 + (z.1 : ℝ) * (z.2 : ℝ))⁻¹ := hS_eq0 z
  have hS_cont : Continuous S_true :=
    ((continuous_signalL2 hN coeff).sub (continuous_bestFilterL2 hN coeff)).norm.pow 2
  have hS_bd : ∀ u : ℝ≥0 × ℝ≥0, u ≤ (1, 1) → |S_true u| ≤ 1 := fun u _ ↦ by
    rw [hS_eq u, abs_inv, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg u.1.2 u.2.2))
  have hmean_sig : ∫ ω, signalProc hN coeff (1, 1) ω ∂P = ∫ ω, Y₀ ω ∂P :=
    integral_congr_ae (signalProc_constSignal_ae hN 0 (1, 1))
  have hdrift_eq :
      driftIntLp (fun z ↦ (coeff.G z ^ 2 / coeff.D z ^ 2) *
          riemannKernel coeff.F z (1, 1) * S_true z) (bestFilterL2 hN coeff) (1, 1) =
        driftIntLp S_true (bestFilterL2 hN coeff) (1, 1) := by
    rw [driftIntLp_def, driftIntLp_def]
    refine setIntegral_congr_fun (measurableSet_sheetRect (1, 1)) fun p hp ↦ ?_
    have hp_le := toNNPair_mem_Iic_of_mem_sheetRect hp
    rw [constSignalCoeff_G_apply, constSignalCoeff_D_apply, constSignalCoeff_F,
      riemannKernel_zero_eq_one hp_le]
    ring_nf
  have hobs_eq :
      obsWienerInt hN coeff (1, 1)
          (fun p ↦ (coeff.G (toNNPair p) / coeff.D (toNNPair p) ^ 2) *
            riemannKernel coeff.F (toNNPair p) (1, 1) * S_true (toNNPair p)) =
        obsWienerInt hN coeff (1, 1) (fun p ↦ S_true (toNNPair p)) := by
    rw [obsWienerInt_def, obsWienerInt_def]
    congr 1
    have hmem : MemLp ((sheetRect (1, 1)).indicator fun p ↦ S_true (toNNPair p))
        2 posQuadMeasure :=
      memLp_indicator_sheetRect_of_bounded (1, 1)
        (hS_cont.measurable.comp measurable_toNNPair).aestronglyMeasurable.restrict
        fun p hp ↦ hS_bd _ (toNNPair_mem_Iic_of_mem_sheetRect hp)
    have hind : (sheetRect (1, 1)).indicator
          (fun p ↦ (coeff.G (toNNPair p) / coeff.D (toNNPair p) ^ 2) *
            riemannKernel coeff.F (toNNPair p) (1, 1) * S_true (toNNPair p)) =
        (sheetRect (1, 1)).indicator (fun p ↦ S_true (toNNPair p)) := by
      ext p
      by_cases hp : p ∈ sheetRect (1, 1)
      · have hp_le := toNNPair_mem_Iic_of_mem_sheetRect hp
        rw [indicator_of_mem hp, indicator_of_mem hp, constSignalCoeff_G_apply,
          constSignalCoeff_D_apply, constSignalCoeff_F, riemannKernel_zero_eq_one hp_le]
        ring
      · simp [hp]
    rw [sheetRectFuncLp_of_memLp (hind ▸ hmem), sheetRectFuncLp_of_memLp hmem]
    congr 1
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, rfl, hm, hv, fun heq ↦ ?_⟩
  rw [hmean_sig, hdrift_eq, hobs_eq] at heq
  have hcongr := congrArg (fun V ↦ ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀, V⟫_ℝ) heq
  have hLHS := inner_Y₀Lp_bestFilter_one_one hN hm hv_val
  have hRHS := inner_Y₀Lp_rhs_ge_seven_twelfths hN hm hv_val hS_cont.measurable hS_bd
    fun u _ ↦ (hS_eq u).ge
  linarith

private lemma mixedPartial_alpha_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (hm : ∫ ω, Y₀ ω ∂P = 0)
    (hv : ∫ ω, (Y₀ ω - 0) ^ 2 ∂P = 1) :
    let coeff := constSignalCoeff 0
    let g : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ deriv (fun v ↦
      ⟪signalL2 hN coeff (1, 1),
        normalizedInnovationL2 hN coeff (u.toNNReal, v.toNNReal)⟫_ℝ) p.2) p.1
    ∀ s a : ℝ, 0 < s → 0 < a → g (s, a) = (1 + s * a)⁻¹ := by
  intro coeff g s a hs ha
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  have hinner_z (z : ℝ≥0 × ℝ≥0) :
      ⟪signalL2 hN coeff (1, 1), normalizedInnovationL2 hN coeff z⟫_ℝ =
        ∫ p in sheetRect z, constSignalWeight 1 p ∂posQuadMeasure := by
    rw [signalL2_constSignal hN 0 (1, 1), normalizedInnovation_constSignal_decomp hN hm hv z,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_Y₀Lp_sq_of_zero_mean hN hv, mul_one, inner_sub_right, inner_Y₀Lp_sheet₂ hN]
    let L := innerSL ℝ Y₀Lp
    have hint := integrableOn_weight_smul_sheet₂ hN zero_le_one z
    have hW0 : ⟪Y₀Lp, ∫ p in sheetRect z,
        (constSignalWeight 1 p * 1) • hN.sheet₂.toL2 (toNNPair p) ∂posQuadMeasure⟫_ℝ = 0 := by
      change L (∫ p in sheetRect z, (constSignalWeight 1 p * 1) •
        hN.sheet₂.toL2 (toNNPair p) ∂posQuadMeasure) = 0
      rw [← L.integral_comp_comm hint]
      refine setIntegral_eq_zero_of_forall_eq_zero fun p _ ↦ ?_
      change ⟪Y₀Lp, (constSignalWeight 1 p * 1) • hN.sheet₂.toL2 (toNNPair p)⟫_ℝ = 0
      rw [inner_smul_right, inner_Y₀Lp_sheet₂ hN, mul_zero]
    rw [hW0, sub_zero, add_zero]
  let kern : ℝ × ℝ → ℝ := fun p ↦ (1 + max p.1 0 * max p.2 0)⁻¹
  have hkern_cont : Continuous kern := by
    refine Continuous.inv₀ (by fun_prop) fun p ↦ ?_
    have : 0 ≤ max p.1 0 * max p.2 0 := mul_nonneg (le_max_right _ _) (le_max_right _ _)
    linarith
  let Φ : ℝ → ℝ → ℝ := fun u x₂ ↦ ∫ x₁ in (0 : ℝ)..u, kern (x₁, x₂)
  have hΦ_cont (u : ℝ) : Continuous (Φ u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x₂ x₁ ↦ kern (x₁, x₂))
      (hkern_cont.comp (continuous_snd.prodMk continuous_fst)) 0 u
  have hinner_iter (u v : ℝ) (hu : 0 < u) (hv_pos : 0 < v) :
      ⟪signalL2 hN coeff (1, 1), normalizedInnovationL2 hN coeff (u.toNNReal, v.toNNReal)⟫_ℝ =
        ∫ x₂ in (0 : ℝ)..v, Φ u x₂ := by
    rw [hinner_z, setIntegral_sheetRect_posQuadMeasure_eq_Icc,
      Real.coe_toNNReal u hu.le, Real.coe_toNNReal v hv_pos.le,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hint_prod : Integrable (constSignalWeight 1)
        ((volume.restrict (Icc (0 : ℝ) u)).prod (volume.restrict (Icc (0 : ℝ) v))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (continuous_constSignalWeight 1 zero_le_one).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [integral_prod_symm _ hint_prod, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hv_pos.le]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x₂ hx₂
    rw [uIoc_of_le hv_pos.le] at hx₂
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.le]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x₁ hx₁
    rw [uIoc_of_le hu.le] at hx₁
    dsimp only [constSignalWeight, kern]
    rw [toNNPair_def, Real.coe_toNNReal x₁ hx₁.1.le, Real.coe_toNNReal x₂ hx₂.1.le,
      max_eq_left hx₁.1.le, max_eq_left hx₂.1.le, one_mul]
  have hderiv_v (u : ℝ) (hu : 0 < u) :
      deriv (fun v ↦ ⟪signalL2 hN coeff (1, 1),
        normalizedInnovationL2 hN coeff (u.toNNReal, v.toNNReal)⟫_ℝ) a = Φ u a := by
    have hev : (fun v ↦ ⟪signalL2 hN coeff (1, 1),
          normalizedInnovationL2 hN coeff (u.toNNReal, v.toNNReal)⟫_ℝ) =ᶠ[𝓝 a]
        fun v ↦ ∫ x₂ in (0 : ℝ)..v, Φ u x₂ :=
      Filter.Eventually.mono (Ioi_mem_nhds ha) fun v hv_pos ↦ hinner_iter u v hu hv_pos
    rw [hev.deriv_eq]
    exact (intervalIntegral.integral_hasDerivAt_right ((hΦ_cont u).intervalIntegrable 0 a)
      (hΦ_cont u).stronglyMeasurable.stronglyMeasurableAtFilter (hΦ_cont u).continuousAt).deriv
  have hev_u : (fun u ↦ deriv (fun v ↦ ⟪signalL2 hN coeff (1, 1),
        normalizedInnovationL2 hN coeff (u.toNNReal, v.toNNReal)⟫_ℝ) a) =ᶠ[𝓝 s]
      fun u ↦ ∫ x₁ in (0 : ℝ)..u, kern (x₁, a) :=
    Filter.Eventually.mono (Ioi_mem_nhds hs) fun u hu ↦ hderiv_v u hu
  dsimp only [g]
  rw [hev_u.deriv_eq]
  have hk_cont : Continuous (fun x₁ ↦ kern (x₁, a)) :=
    hkern_cont.comp (continuous_id.prodMk continuous_const)
  have hhas_s : HasDerivAt (fun u ↦ ∫ x₁ in (0 : ℝ)..u, kern (x₁, a)) (kern (s, a)) s :=
    intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 s)
      hk_cont.stronglyMeasurable.stronglyMeasurableAtFilter hk_cont.continuousAt
  rw [hhas_s.deriv]
  dsimp only [kern]
  rw [max_eq_left hs.le, max_eq_left ha.le]

/-- Refutation of §5 Lemma `\label{4.1}` (`main.tex:407-412`): the exact mixed partial kernel
`g(s, a) = ∂_s ∂_a E[Y(1, 1) M(s, a)]` evaluates to `(1 + s a)⁻¹` on `(0, ∞)²`, and both
equivalent forms of `E[Y(1, 1)] + ∫_0^(1,1) g(ζ) M(dζ)` fail to equal `bestFilterL2` at `(1, 1)`.
-/
theorem refute_filter_representation_4_1 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constSignalCoeff 0 ∧
      ∫ ω, Y₀ ω ∂P = 0 ∧
      Var[Y₀; P] = 1 ∧
      let g : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ deriv (fun v ↦
        ⟪signalL2 hN coeff (1, 1),
          normalizedInnovationL2 hN coeff (u.toNNReal, v.toNNReal)⟫_ℝ) p.2) p.1
      (∀ s a : ℝ, 0 < s → 0 < a → g (s, a) = (1 + s * a)⁻¹) ∧
      bestFilterL2 hN coeff (1, 1) ≠
        Lp.const 2 P (∫ ω, signalProc hN coeff (1, 1) ω ∂P) +
          (obsWienerInt hN coeff (1, 1) (fun p ↦ g p / coeff.D (toNNPair p)) -
            driftIntLp (fun u ↦ g ((u.1 : ℝ), (u.2 : ℝ)) * (coeff.G u / coeff.D u))
              (bestFilterL2 hN coeff) (1, 1)) ∧
      bestFilterL2 hN coeff (1, 1) ≠
        Lp.const 2 P (∫ ω, signalProc hN coeff (1, 1) ω ∂P) +
          (driftIntLp (fun u ↦ g ((u.1 : ℝ), (u.2 : ℝ)) * (coeff.G u / coeff.D u))
            (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) (1, 1) +
            sheetWienerInt hN.sheet₂ (1, 1) g) := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hm, hv, hv_val, _⟩ :=
    exists_stdNormal_constSignal_system
  let coeff := constSignalCoeff 0
  let g : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ deriv (fun v ↦
    ⟪signalL2 hN coeff (1, 1),
      normalizedInnovationL2 hN coeff (u.toNNReal, v.toNNReal)⟫_ℝ) p.2) p.1
  have hg_val : ∀ s a : ℝ, 0 < s → 0 < a → g (s, a) = (1 + s * a)⁻¹ :=
    mixedPartial_alpha_eq hN hm hv_val
  let S : ℝ≥0 × ℝ≥0 → ℝ := fun z ↦ (1 + (z.1 : ℝ) * (z.2 : ℝ))⁻¹
  have hS_cont : Continuous S := Continuous.inv₀ (by fun_prop) fun z ↦ by positivity
  have hS_bd : ∀ u : ℝ≥0 × ℝ≥0, u ≤ (1, 1) → |S u| ≤ 1 := fun u _ ↦ by
    dsimp only [S]
    rw [abs_inv, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg u.1.2 u.2.2))
  have hmean_sig : ∫ ω, signalProc hN coeff (1, 1) ω ∂P = ∫ ω, Y₀ ω ∂P :=
    integral_congr_ae (signalProc_constSignal_ae hN 0 (1, 1))
  have hobs_g : obsWienerInt hN coeff (1, 1) (fun p ↦ g p / coeff.D (toNNPair p)) =
      obsWienerInt hN coeff (1, 1) (fun p ↦ S (toNNPair p)) := by
    rw [obsWienerInt_def, obsWienerInt_def]
    congr 1
    have hmem : MemLp ((sheetRect (1, 1)).indicator fun p ↦ S (toNNPair p)) 2 posQuadMeasure :=
      memLp_indicator_sheetRect_of_bounded (1, 1)
        (hS_cont.measurable.comp measurable_toNNPair).aestronglyMeasurable.restrict
        fun p hp ↦ hS_bd _ (toNNPair_mem_Iic_of_mem_sheetRect hp)
    have hind : (sheetRect (1, 1)).indicator (fun p ↦ g p / coeff.D (toNNPair p)) =
        (sheetRect (1, 1)).indicator (fun p ↦ S (toNNPair p)) := by
      ext p
      by_cases hp : p ∈ sheetRect (1, 1)
      · have hp' := (mem_sheetRect (1, 1) p).mp hp
        have hcoe := coe_toNNPair_of_mem_sheetRect hp
        rw [indicator_of_mem hp, indicator_of_mem hp, constSignalCoeff_D_apply, div_one,
          hg_val p.1 p.2 hp'.1.1 hp'.2.1]
        dsimp only [S]
        rw [hcoe.1, hcoe.2]
      · simp [hp]
    rw [sheetRectFuncLp_of_memLp (hind ▸ hmem), sheetRectFuncLp_of_memLp hmem]
    congr 1
  have hdrift_eq {Y : ℝ≥0 × ℝ≥0 → Lp ℝ 2 P} :
      driftIntLp (fun u ↦ g ((u.1 : ℝ), (u.2 : ℝ)) * (coeff.G u / coeff.D u)) Y (1, 1) =
        driftIntLp S Y (1, 1) := by
    rw [driftIntLp_def, driftIntLp_def]
    refine setIntegral_congr_fun (measurableSet_sheetRect (1, 1)) fun p hp ↦ ?_
    have hp' := (mem_sheetRect (1, 1) p).mp hp
    have hcoe := coe_toNNPair_of_mem_sheetRect hp
    rw [constSignalCoeff_G_apply, constSignalCoeff_D_apply, div_one, mul_one, hcoe.1, hcoe.2,
      hg_val p.1 p.2 hp'.1.1 hp'.2.1]
    dsimp only [S]
    rw [hcoe.1, hcoe.2]
  have hLHS := inner_Y₀Lp_bestFilter_one_one hN hm hv_val
  have hRHS := inner_Y₀Lp_rhs_ge_seven_twelfths hN hm hv_val hS_cont.measurable hS_bd
    fun _ _ ↦ le_rfl
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, rfl, hm, hv, hg_val, ?_, ?_⟩
  · intro heq
    rw [hmean_sig, hobs_g, hdrift_eq] at heq
    have heq' : bestFilterL2 hN coeff (1, 1) = Lp.const 2 P (∫ ω, Y₀ ω ∂P) -
        driftIntLp S (bestFilterL2 hN coeff) (1, 1) +
        obsWienerInt hN coeff (1, 1) (fun p ↦ S (toNNPair p)) := by rw [heq]; abel
    have hcongr := congrArg (fun V ↦ ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀, V⟫_ℝ) heq'
    linarith
  · intro heq
    rw [hmean_sig, hm, lp_const_zero_eq_zero, zero_add, hdrift_eq] at heq
    have hB₂_0 : ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀,
        sheetWienerInt hN.sheet₂ (1, 1) g⟫_ℝ = 0 := by
      have h := (inner_signalL2_sheetWienerInt_eq_zero hN coeff (0, 0) (1, 1) g).1
      simpa [signalL2_zero_left] using h
    have hB₂_S : ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀,
        sheetWienerInt hN.sheet₂ (1, 1) (fun p ↦ S (toNNPair p) * coeff.D (toNNPair p))⟫_ℝ =
        0 := by
      have h := (inner_signalL2_sheetWienerInt_eq_zero hN coeff (0, 0) (1, 1)
        (fun p ↦ S (toNNPair p) * coeff.D (toNNPair p))).1
      simpa [signalL2_zero_left] using h
    have hcongr : ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀, bestFilterL2 hN coeff (1, 1)⟫_ℝ =
        ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀,
          driftIntLp S (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) (1, 1)⟫_ℝ := by
      dsimp only [g] at hB₂_0
      rw [heq, inner_add_right, hB₂_0, add_zero]
    have hcongr_S : ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀,
          Lp.const 2 P (∫ ω, Y₀ ω ∂P) - driftIntLp S (bestFilterL2 hN coeff) (1, 1) +
            obsWienerInt hN coeff (1, 1) (fun p ↦ S (toNNPair p))⟫_ℝ =
        ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀,
          driftIntLp S (fun w ↦ signalL2 hN coeff w - bestFilterL2 hN coeff w) (1, 1)⟫_ℝ := by
      rw [rhs_S_eq_res_add_sheetWiener hN hm hS_cont.measurable hS_bd, inner_add_right, hB₂_S,
        add_zero]
    dsimp only [coeff] at hcongr hcongr_S
    linarith

/-- Refutation of the §7.1 SDE (`main.tex:589-598`) for ANY continuous `S` solving the §7.1
Riccati integral equation on `[0, 1]²`: for `Y₀ ~ N(0, 1)` and `constSignalCoeff 0`, no such `S`
satisfies the §7.1 filtering equation at `(1, 1)`. -/
theorem refute_constant_signal_sde_7_1_any_riccati :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constSignalCoeff 0 ∧
      ∫ ω, Y₀ ω ∂P = 0 ∧
      Var[Y₀; P] = 1 ∧
      ∀ S : ℝ≥0 × ℝ≥0 → ℝ, Continuous S →
        (∀ t ≤ (1 : ℝ≥0), ∀ x ≤ (1 : ℝ≥0),
          S (t, x) = 1 + ∫ p in sheetRect (t, x), (S (toNNPair p)) ^ 2 ∂posQuadMeasure) →
        bestFilterL2 hN coeff (1, 1) ≠
          Lp.const 2 P (∫ ω, Y₀ ω ∂P) -
            driftIntLp S (bestFilterL2 hN coeff) (1, 1) +
            obsWienerInt hN coeff (1, 1) (fun p ↦ S (toNNPair p)) := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hm, hv, hv_val, _⟩ :=
    exists_stdNormal_constSignal_system
  refine ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, constSignalCoeff 0, rfl, hm, hv,
    fun S hS_cont hS_ric heq ↦ ?_⟩
  have hcomp : IsCompact (Icc (0 : ℝ≥0 × ℝ≥0) (1, 1)) := by
    have : Icc (0 : ℝ≥0 × ℝ≥0) (1, 1) = Icc 0 1 ×ˢ Icc 0 1 := by ext u; simp [Prod.le_def]
    rw [this]; exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hS_cont.continuousOn
  have hS_bd : ∀ u : ℝ≥0 × ℝ≥0, u ≤ (1, 1) → |S u| ≤ M := fun u hu ↦ by
    simpa [Real.norm_eq_abs] using hM u ⟨⟨bot_le, bot_le⟩, hu⟩
  have hS_lb : ∀ u : ℝ≥0 × ℝ≥0, u ≤ (1, 1) → (1 + (u.1 : ℝ) * (u.2 : ℝ))⁻¹ ≤ S u := by
    intro u hu
    have hnonneg : 0 ≤ ∫ p in sheetRect u, (S (toNNPair p)) ^ 2 ∂posQuadMeasure :=
      setIntegral_nonneg (measurableSet_sheetRect u) fun _ _ ↦ sq_nonneg _
    have hS1 : 1 ≤ S u := by
      have := hS_ric u.1 hu.1 u.2 hu.2
      linarith
    have hinv1 : (1 + (u.1 : ℝ) * (u.2 : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg u.1.2 u.2.2))
    exact hinv1.trans hS1
  have hcongr := congrArg (fun V ↦ ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀, V⟫_ℝ) heq
  have hLHS := inner_Y₀Lp_bestFilter_one_one hN hm hv_val
  have hRHS := inner_Y₀Lp_rhs_ge_seven_twelfths hN hm hv_val hS_cont.measurable hS_bd hS_lb
  linarith

end FilterEquationRefutations

/-! ### 3. Section 6 Theorem `\label{5.1}`(iii) `\eqref{5.11}` and §7.1 Riccati refutations -/

section RiccatiRefutations

private lemma iteratedKernel_zero_succ {ζ z : ℝ≥0 × ℝ≥0} (n : ℕ) :
    iteratedKernel (0 : ℝ≥0 × ℝ≥0 → ℝ) ζ (n + 1) z = 0 := by
  rw [iteratedKernel_succ_def]
  split_ifs <;> simp

/-- Refutation of §6 Theorem `\label{5.1}`(iii) (`\eqref{5.11}`, `main.tex:504-514`) and §7.1
Riccati PDE/integral equation (`main.tex:595-597`): for `Y₀ ~ N(0, 1)` and `constSignalCoeff 0`,
`S_true(t, x) = (1 + t x)⁻¹` violates the differential equation at `(1, 1)` (`0 ≠ 1/4`), satisfies
`∂_t ∂_x S_true(t, x) < S_true(t, x)²` for all `t > 0, x > 0`, and violates the integral equation
at `(1, 1)` (`1/2 < 1 + ∫ S_true²`). -/
theorem refute_riccati_pde_5_1_iii_and_7_1 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y₀ : Ω → ℝ) (B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ)
      (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (coeff : FilteringCoeff),
      coeff = constSignalCoeff 0 ∧
      ∫ ω, Y₀ ω ∂P = 0 ∧
      Var[Y₀; P] = 1 ∧
      let S_true : ℝ≥0 × ℝ≥0 → ℝ := fun z ↦ ‖signalL2 hN coeff z - bestFilterL2 hN coeff z‖ ^ 2
      let Lambda : ℝ → ℝ → ℝ := fun t x ↦
        deriv (fun u : ℝ ↦ deriv (fun v : ℝ ↦
          ∫ p in sheetRect (u.toNNReal, v.toNNReal),
            (coeff.G (toNNPair p) ^ 2 / coeff.D (toNNPair p) ^ 2) *
              (2 * (∑' n : ℕ,
                  iteratedKernel coeff.F (toNNPair p) (n + 1) (u.toNNReal, v.toNNReal)) +
                (∑' n : ℕ,
                  iteratedKernel coeff.F (toNNPair p) (n + 1) (u.toNNReal, v.toNNReal)) ^ 2) *
              S_true (toNNPair p) ^ 2 ∂posQuadMeasure) x) t
      deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦ S_true (t.toNNReal, x.toNNReal)) (1 : ℝ)) (1 : ℝ) =
        0 ∧
      (S_true (1, 1)) ^ 2 = 1 / 4 ∧
      deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦ S_true (t.toNNReal, x.toNNReal)) (1 : ℝ)) (1 : ℝ) ≠
        (S_true (1, 1)) ^ 2 ∧
      deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦ S_true (t.toNNReal, x.toNNReal)) (1 : ℝ)) (1 : ℝ) ≠
        2 * coeff.F (1, 1) *
            (‖signalL2 hN coeff (1, 1)‖ ^ 2 - (∫ ω, signalProc hN coeff (1, 1) ω ∂P) ^ 2) +
          coeff.C (1, 1) ^ 2 +
          (∫ p in sheetRect (1, 1),
            coeff.F (p.1.toNNReal, 1) * coeff.F (1, p.2.toNNReal) *
              (‖signalL2 hN coeff (toNNPair p)‖ ^ 2 -
                2 * (∫ ω, signalProc hN coeff (p.1.toNNReal, 1) ω ∂P) *
                  (∫ ω, signalProc hN coeff (1, p.2.toNNReal) ω ∂P)) ∂posQuadMeasure) +
          (coeff.G (1, 1) ^ 2 / coeff.D (1, 1) ^ 2) * S_true (1, 1) ^ 2 + Lambda 1 1 ∧
      (∀ t₀ x₀ : ℝ, 0 < t₀ → 0 < x₀ →
        deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦ S_true (t.toNNReal, x.toNNReal)) x₀) t₀ <
          (S_true (t₀.toNNReal, x₀.toNNReal)) ^ 2) ∧
      S_true (1, 1) ≠
        1 + ∫ p in sheetRect (1, 1), (S_true (toNNPair p)) ^ 2 ∂posQuadMeasure := by
  obtain ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, hm, hv, hv_val, hS_eq0⟩ :=
    exists_stdNormal_constSignal_system
  let coeff := constSignalCoeff 0
  let S_true : ℝ≥0 × ℝ≥0 → ℝ := fun z ↦ ‖signalL2 hN coeff z - bestFilterL2 hN coeff z‖ ^ 2
  have hS_eq (z : ℝ≥0 × ℝ≥0) : S_true z = (1 + (z.1 : ℝ) * (z.2 : ℝ))⁻¹ := hS_eq0 z
  have hderiv_eq {t₀ x₀ : ℝ} (ht₀ : 0 < t₀) (hx₀ : 0 < x₀) :
      deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦ S_true (t.toNNReal, x.toNNReal)) x₀) t₀ =
        deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦ (1 + t * x)⁻¹) x₀) t₀ := by
    have hev_t : (fun t : ℝ ↦ deriv (fun x : ℝ ↦ S_true (t.toNNReal, x.toNNReal)) x₀) =ᶠ[𝓝 t₀]
        fun t ↦ deriv (fun x ↦ (1 + t * x)⁻¹) x₀ := by
      filter_upwards [Ioi_mem_nhds ht₀] with t ht
      have hev_x : (fun x : ℝ ↦ S_true (t.toNNReal, x.toNNReal)) =ᶠ[𝓝 x₀]
          fun x ↦ (1 + t * x)⁻¹ := by
        filter_upwards [Ioi_mem_nhds hx₀] with x hx
        rw [hS_eq, Real.coe_toNNReal t ht.le, Real.coe_toNNReal x hx.le]
      exact hev_x.deriv_eq
    exact hev_t.deriv_eq
  have hderiv_11 :
      deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦ S_true (t.toNNReal, x.toNNReal)) (1 : ℝ)) (1 : ℝ) =
        0 := by
    rw [hderiv_eq zero_lt_one zero_lt_one,
      show (fun t : ℝ ↦ deriv (fun x : ℝ ↦ (1 + t * x)⁻¹) (1 : ℝ)) =
        fun t ↦ deriv (fun x ↦ (1 + 1 * t * x)⁻¹) (1 : ℝ) from
        funext fun t ↦ by simp only [one_mul],
      deriv_deriv_inv_one_add_mul 1 1 1 (by norm_num)]
    norm_num
  have hS_11_sq : (S_true (1, 1)) ^ 2 = 1 / 4 := by
    rw [hS_eq]
    norm_num
  have hLambda_0 : deriv (fun u : ℝ ↦ deriv (fun v : ℝ ↦
      ∫ p in sheetRect (u.toNNReal, v.toNNReal),
        (coeff.G (toNNPair p) ^ 2 / coeff.D (toNNPair p) ^ 2) *
          (2 * (∑' n : ℕ,
              iteratedKernel coeff.F (toNNPair p) (n + 1) (u.toNNReal, v.toNNReal)) +
            (∑' n : ℕ,
              iteratedKernel coeff.F (toNNPair p) (n + 1) (u.toNNReal, v.toNNReal)) ^ 2) *
          S_true (toNNPair p) ^ 2 ∂posQuadMeasure) (1 : ℝ)) (1 : ℝ) = 0 := by
    have h0 (u : ℝ) : (fun v : ℝ ↦ ∫ p in sheetRect (u.toNNReal, v.toNNReal),
        (coeff.G (toNNPair p) ^ 2 / coeff.D (toNNPair p) ^ 2) *
          (2 * (∑' n : ℕ,
              iteratedKernel coeff.F (toNNPair p) (n + 1) (u.toNNReal, v.toNNReal)) +
            (∑' n : ℕ,
              iteratedKernel coeff.F (toNNPair p) (n + 1) (u.toNNReal, v.toNNReal)) ^ 2) *
          S_true (toNNPair p) ^ 2 ∂posQuadMeasure) =
        fun _ ↦ (0 : ℝ) := by
      ext v
      have hfn : (fun p : ℝ × ℝ ↦
          (coeff.G (toNNPair p) ^ 2 / coeff.D (toNNPair p) ^ 2) *
            (2 * (∑' n : ℕ,
                iteratedKernel coeff.F (toNNPair p) (n + 1) (u.toNNReal, v.toNNReal)) +
              (∑' n : ℕ,
                iteratedKernel coeff.F (toNNPair p) (n + 1) (u.toNNReal, v.toNNReal)) ^ 2) *
            S_true (toNNPair p) ^ 2) = fun _ ↦ 0 := funext fun p ↦ by
        simp [coeff, constSignalCoeff_F, iteratedKernel_zero_succ]
      rw [hfn, integral_zero]
    simp [h0]
  have h511_ne :
      deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦ S_true (t.toNNReal, x.toNNReal)) (1 : ℝ)) (1 : ℝ) ≠
        2 * coeff.F (1, 1) *
            (‖signalL2 hN coeff (1, 1)‖ ^ 2 - (∫ ω, signalProc hN coeff (1, 1) ω ∂P) ^ 2) +
          coeff.C (1, 1) ^ 2 +
          (∫ p in sheetRect (1, 1),
            coeff.F (p.1.toNNReal, 1) * coeff.F (1, p.2.toNNReal) *
              (‖signalL2 hN coeff (toNNPair p)‖ ^ 2 -
                2 * (∫ ω, signalProc hN coeff (p.1.toNNReal, 1) ω ∂P) *
                  (∫ ω, signalProc hN coeff (1, p.2.toNNReal) ω ∂P)) ∂posQuadMeasure) +
          (coeff.G (1, 1) ^ 2 / coeff.D (1, 1) ^ 2) * S_true (1, 1) ^ 2 +
          deriv (fun u : ℝ ↦ deriv (fun v : ℝ ↦
            ∫ p in sheetRect (u.toNNReal, v.toNNReal),
              (coeff.G (toNNPair p) ^ 2 / coeff.D (toNNPair p) ^ 2) *
                (2 * (∑' n : ℕ,
                    iteratedKernel coeff.F (toNNPair p) (n + 1) (u.toNNReal, v.toNNReal)) +
                  (∑' n : ℕ,
                    iteratedKernel coeff.F (toNNPair p) (n + 1)
                      (u.toNNReal, v.toNNReal)) ^ 2) *
                S_true (toNNPair p) ^ 2 ∂posQuadMeasure) (1 : ℝ)) (1 : ℝ) := by
    have hF_int : (∫ p in sheetRect (1, 1),
        coeff.F (p.1.toNNReal, 1) * coeff.F (1, p.2.toNNReal) *
          (‖signalL2 hN coeff (toNNPair p)‖ ^ 2 -
            2 * (∫ ω, signalProc hN coeff (p.1.toNNReal, 1) ω ∂P) *
              (∫ ω, signalProc hN coeff (1, p.2.toNNReal) ω ∂P)) ∂posQuadMeasure) = 0 := by
      simp [coeff]
    rw [hderiv_11, hLambda_0, hF_int, constSignalCoeff_F_apply, constSignalCoeff_C_apply,
      constSignalCoeff_G_apply, constSignalCoeff_D_apply, hS_11_sq]
    norm_num
  have hlt_all : ∀ t₀ x₀ : ℝ, 0 < t₀ → 0 < x₀ →
      deriv (fun t : ℝ ↦ deriv (fun x : ℝ ↦ S_true (t.toNNReal, x.toNNReal)) x₀) t₀ <
        (S_true (t₀.toNNReal, x₀.toNNReal)) ^ 2 := by
    intro t₀ x₀ ht₀ hx₀
    rw [hderiv_eq ht₀ hx₀, hS_eq, Real.coe_toNNReal t₀ ht₀.le, Real.coe_toNNReal x₀ hx₀.le]
    exact deriv_deriv_inv_one_add_mul_one_lt_sq ht₀.le hx₀.le
  have hint_ne : S_true (1, 1) ≠
      1 + ∫ p in sheetRect (1, 1), (S_true (toNNPair p)) ^ 2 ∂posQuadMeasure := by
    have hS11 : S_true (1, 1) = 1 / 2 := by rw [hS_eq]; norm_num
    have hnonneg : 0 ≤ ∫ p in sheetRect (1, 1), (S_true (toNNPair p)) ^ 2 ∂posQuadMeasure :=
      setIntegral_nonneg (measurableSet_sheetRect (1, 1)) fun _ _ ↦ sq_nonneg _
    linarith
  exact ⟨Ω, mΩ, P, hP, Y₀, B₁, B₂, hN, coeff, rfl, hm, hv,
    hderiv_11, hS_11_sq, by rw [hderiv_11, hS_11_sq]; norm_num, h511_ne, hlt_all, hint_ne⟩

end RiccatiRefutations

end Papers.arxiv_2407_06386
