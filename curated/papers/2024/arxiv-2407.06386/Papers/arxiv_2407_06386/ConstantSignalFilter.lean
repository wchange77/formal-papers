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

public import Papers.arxiv_2407_06386.InnovationSpan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exact Closed-Form Kalman Filter for a Constant Signal

This module formalizes Section 7.1 (`main.tex:579-598`) of `arXiv:2407.06386`, where the signal
is a constant Gaussian random variable `Y(z) = Y₀` observed under additive two-parameter Brownian
sheet noise `U(t, x) = U₀ + t * x * Y₀ + B₂(t, x)`:

1. **`section ConstantSignalSystem`**: `constSignalCoeff`, `signalL2_constSignal`, and
   `obsL2_constSignal`.
2. **`section ExactConstantFilter`**: closed-form optimal filter `bestFilterL2_constSignal` and
   exact mean-squared error `bestFilterL2_constSignal_error_sq`, showing
   `E[(Y(t, x) - Ŷ(t, x))²] = v / (1 + v * t * x)` where `v = E[(Y₀ - E[Y₀])²]`.
3. **`section MixedPartialRiccati`**: exact mixed partial derivative of `S(t, x) = (1 + v t x)⁻¹`
   and strict inequality `(t x - 1) / (1 + t x)³ < (1 + t x)⁻²` at `v = 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace MeasureTheory

namespace Papers.arxiv_2407_06386

/-! ### 1. Constant-signal coefficients, signal, and observation -/

section ConstantSignalSystem

/-- Filtering coefficient data for a constant signal (`F = 0, C = 0, G = 1, D = 1`) with
deterministic observation boundary value `U₀`. -/
def constSignalCoeff (U₀ : ℝ) : FilteringCoeff where
  F := 0
  C := 0
  G := 1
  D := 1
  U₀ := U₀
  measurable_F := measurable_const
  measurable_C := measurable_const
  measurable_G := measurable_const
  measurable_D := measurable_const
  bounded_F := ⟨0, fun _ ↦ by simp⟩
  bounded_C := ⟨0, fun _ ↦ by simp⟩
  bounded_G := ⟨1, fun _ ↦ by simp⟩
  bounded_D := ⟨1, fun _ ↦ by simp⟩
  D_bounded_below := ⟨1, one_pos, fun _ ↦ by simp⟩

theorem constSignalCoeff_F (U₀ : ℝ) : (constSignalCoeff U₀).F = 0 := by rfl

@[simp]
theorem constSignalCoeff_F_apply (U₀ : ℝ) (z : ℝ≥0 × ℝ≥0) :
    (constSignalCoeff U₀).F z = 0 := by rfl

theorem constSignalCoeff_C (U₀ : ℝ) : (constSignalCoeff U₀).C = 0 := by rfl

@[simp]
theorem constSignalCoeff_C_apply (U₀ : ℝ) (z : ℝ≥0 × ℝ≥0) :
    (constSignalCoeff U₀).C z = 0 := by rfl

theorem constSignalCoeff_G (U₀ : ℝ) : (constSignalCoeff U₀).G = 1 := by rfl

@[simp]
theorem constSignalCoeff_G_apply (U₀ : ℝ) (z : ℝ≥0 × ℝ≥0) :
    (constSignalCoeff U₀).G z = 1 := by rfl

theorem constSignalCoeff_D (U₀ : ℝ) : (constSignalCoeff U₀).D = 1 := by rfl

@[simp]
theorem constSignalCoeff_D_apply (U₀ : ℝ) (z : ℝ≥0 × ℝ≥0) :
    (constSignalCoeff U₀).D z = 1 := by rfl

@[simp]
theorem constSignalCoeff_U₀ (U₀ : ℝ) : (constSignalCoeff U₀).U₀ = U₀ := by rfl

/-- For `constSignalCoeff U₀`, the unique `L²(P)` signal solution equals the initial Gaussian
random variable `Y₀` identically across `ℝ≥0 × ℝ≥0`. -/
theorem signalL2_constSignal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (U₀ : ℝ) (z : ℝ≥0 × ℝ≥0) :
    signalL2 hN (constSignalCoeff U₀) z = hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ := by
  let Y₀Lp : Lp ℝ 2 P := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  refine (signalL2_unique hN (constSignalCoeff U₀) (Y := fun _ ↦ Y₀Lp)
    continuous_const (fun w ↦ ?_) z).symm
  have hdrift : driftIntLp (constSignalCoeff U₀).F (fun _ ↦ Y₀Lp) w = 0 := by
    rw [driftIntLp_def, show (fun p : ℝ × ℝ ↦ (constSignalCoeff U₀).F (toNNPair p) • Y₀Lp) =
      fun _ ↦ 0 from funext fun _ ↦ by simp, integral_zero]
  have hwiener : sheetWienerInt hN.sheet₁ w
      (fun p ↦ (constSignalCoeff U₀).C (toNNPair p)) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    have hmem : MemLp ((sheetRect w).indicator
        fun p ↦ (constSignalCoeff U₀).C (toNNPair p)) 2 posQuadMeasure := by
      rw [show ((sheetRect w).indicator fun p ↦ (constSignalCoeff U₀).C (toNNPair p)) = 0 from by
        ext p; by_cases hp : p ∈ sheetRect w <;> simp [hp]]
      exact MemLp.zero
    rw [norm_sheetWienerInt_sq hN.sheet₁ hmem,
      show (fun p : ℝ × ℝ ↦ ((constSignalCoeff U₀).C (toNNPair p)) ^ 2) = fun _ ↦ 0 from
        funext fun _ ↦ by simp, integral_zero]
  rw [hdrift, hwiener, add_zero, add_zero]

/-- Explicit closed form for the observation process of a constant signal. -/
theorem obsL2_constSignal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (U₀ : ℝ) (t x : ℝ≥0) :
    obsL2 hN (constSignalCoeff U₀) (t, x) =
      (let _ := hN.isProbabilityMeasure; Lp.const 2 P U₀) +
        ((t : ℝ) * (x : ℝ)) • hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ +
        hN.sheet₂.toL2 (t, x) := by
  have := hN.isProbabilityMeasure
  let Y₀Lp := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀
  have hdrift : driftIntLp (constSignalCoeff U₀).G (signalL2 hN (constSignalCoeff U₀)) (t, x) =
      ((t : ℝ) * (x : ℝ)) • Y₀Lp := by
    rw [driftIntLp_def]
    have hcongr : ∫ p in sheetRect (t, x), (constSignalCoeff U₀).G (toNNPair p) •
        signalL2 hN (constSignalCoeff U₀) (toNNPair p) ∂posQuadMeasure =
        ∫ _ in sheetRect (t, x), Y₀Lp ∂posQuadMeasure := by
      refine setIntegral_congr_fun (measurableSet_sheetRect (t, x)) fun p _ ↦ ?_
      rw [constSignalCoeff_G_apply, one_smul, signalL2_constSignal]
    have hvol : posQuadMeasure.real (sheetRect (t, x)) = (t : ℝ) * (x : ℝ) := by
      have hmul : (0 : ℝ) ≤ (t : ℝ) * (x : ℝ) := by positivity
      rw [measureReal_def, posQuadMeasure_apply_of_subset (sheetRect_subset_posQuad (t, x)),
        volume_sheetRect, ENNReal.toReal_ofReal hmul]
    rw [hcongr, setIntegral_const, hvol]
  have hwiener : sheetWienerInt hN.sheet₂ (t, x)
      (fun p ↦ (constSignalCoeff U₀).D (toNNPair p)) = hN.sheet₂.toL2 (t, x) := by
    rw [show (fun p : ℝ × ℝ ↦ (constSignalCoeff U₀).D (toNNPair p)) = fun _ ↦ (1 : ℝ) from
      funext fun _ ↦ constSignalCoeff_D_apply U₀ _, sheetWienerInt_const_one]
  rw [obsL2_def, constSignalCoeff_U₀, hdrift, hwiener]

end ConstantSignalSystem

/-! ### 2. Exact closed-form Kalman filter and mean-squared error -/

section ExactConstantFilter

private lemma smul_lp_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (c d : ℝ) :
    c • Lp.const 2 P d = Lp.const 2 P (c * d) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul c (Lp.const 2 P d), Lp.coeFn_const 2 P d,
    Lp.coeFn_const 2 P (c * d)] with ω h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Function.const_apply, Function.const_apply]

private lemma lp_const_eq_smul_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (c : ℝ) :
    Lp.const 2 P c = c • Lp.const 2 P (1 : ℝ) := by
  rw [smul_lp_const, mul_one]

private lemma inner_centered_Y₀_const_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) :
    ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ -
        (let _ := hN.isProbabilityMeasure; Lp.const 2 P (∫ ω, Y₀ ω ∂P)),
      (let _ := hN.isProbabilityMeasure; Lp.const 2 P (1 : ℝ))⟫_ℝ = 0 := by
  have := hN.isProbabilityMeasure
  let μ₀ := ∫ ω, Y₀ ω ∂P
  rw [L2.inner_def]
  have hae : (fun ω ↦ ⟪(hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ - Lp.const 2 P μ₀) ω,
      (Lp.const 2 P (1 : ℝ)) ω⟫_ℝ) =ᵐ[P] fun ω ↦ Y₀ ω - μ₀ := by
    filter_upwards [Lp.coeFn_sub (hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀) (Lp.const 2 P μ₀),
      hN.hasGaussianLaw_Y₀.memLp_two.coeFn_toLp, Lp.coeFn_const 2 P μ₀,
      Lp.coeFn_const 2 P (1 : ℝ)] with ω hsub hY hμ h1
    rw [hsub, Pi.sub_apply, hY, hμ, h1, Function.const_apply, Function.const_apply,
      RCLike.inner_apply, conj_trivial, one_mul]
  rw [integral_congr_ae hae, integral_sub (hN.hasGaussianLaw_Y₀.integrable) (integrable_const μ₀),
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    sub_self]

private lemma norm_sq_centered_Y₀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) :
    ‖hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ -
        (let _ := hN.isProbabilityMeasure; Lp.const 2 P (∫ ω, Y₀ ω ∂P))‖ ^ 2 =
      ∫ ω, (Y₀ ω - ∫ ω', Y₀ ω' ∂P) ^ 2 ∂P := by
  have := hN.isProbabilityMeasure
  let μ₀ := ∫ ω, Y₀ ω ∂P
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀) (Lp.const 2 P μ₀),
    hN.hasGaussianLaw_Y₀.memLp_two.coeFn_toLp, Lp.coeFn_const 2 P μ₀] with ω hsub hY hμ
  rw [hsub, Pi.sub_apply, hY, hμ, Function.const_apply, RCLike.inner_apply, conj_trivial, sq]

private lemma inner_centered_Y₀_sheet₂ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂)
    (w : ℝ≥0 × ℝ≥0) :
    ⟪hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ -
        (let _ := hN.isProbabilityMeasure; Lp.const 2 P (∫ ω, Y₀ ω ∂P)),
      hN.sheet₂.toL2 w⟫_ℝ = 0 := by
  have := hN.isProbabilityMeasure
  exact (indepFun_sheetWiener_of_indep hN
    (Submodule.sub_mem _ (toLp_mem_closedAffineSpan _ (t := none) hN.hasGaussianLaw_Y₀.memLp_two)
      (const_mem_closedAffineSpan _ _))
    (by rw [closedLinearSpanOfLp_def]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, rfl⟩))).1

private lemma inner_const_one_sheet₂ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂)
    (w : ℝ≥0 × ℝ≥0) :
    ⟪(let _ := hN.isProbabilityMeasure; Lp.const 2 P (1 : ℝ)), hN.sheet₂.toL2 w⟫_ℝ = 0 := by
  have := hN.isProbabilityMeasure
  exact (indepFun_sheetWiener_of_indep hN (const_mem_closedAffineSpan _ 1)
    (by rw [closedLinearSpanOfLp_def]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, rfl⟩))).1

private lemma obsL2_constSignal_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂)
    (U₀ : ℝ) (s a : ℝ≥0) :
    let μ₀ := ∫ ω, Y₀ ω ∂P
    let Y₀c := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ -
      (let _ := hN.isProbabilityMeasure; Lp.const 2 P μ₀)
    obsL2 hN (constSignalCoeff U₀) (s, a) =
      (U₀ + (s : ℝ) * (a : ℝ) * μ₀) •
        (let _ := hN.isProbabilityMeasure; Lp.const 2 P (1 : ℝ)) +
        ((s : ℝ) * (a : ℝ)) • Y₀c + hN.sheet₂.toL2 (s, a) := by
  have := hN.isProbabilityMeasure
  intro μ₀ Y₀c
  have hY : hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ = Y₀c + Lp.const 2 P μ₀ := by
    dsimp only [Y₀c]; abel
  rw [obsL2_constSignal, hY, smul_add, smul_lp_const, lp_const_eq_smul_one U₀,
    lp_const_eq_smul_one ((s : ℝ) * (a : ℝ) * μ₀)]
  module

private lemma signalL2_sub_constFilter_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ} (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂)
    (U₀ : ℝ) (t x : ℝ≥0) :
    let μ₀ := ∫ ω, Y₀ ω ∂P
    let v := ∫ ω, (Y₀ ω - μ₀) ^ 2 ∂P
    let Y₀c := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ -
      (let _ := hN.isProbabilityMeasure; Lp.const 2 P μ₀)
    let W := (1 + v * (t : ℝ) * (x : ℝ))⁻¹ •
      (v • (obsL2 hN (constSignalCoeff U₀) (t, x) -
        (let _ := hN.isProbabilityMeasure; Lp.const 2 P U₀)) +
        (let _ := hN.isProbabilityMeasure; Lp.const 2 P μ₀))
    signalL2 hN (constSignalCoeff U₀) (t, x) - W =
      (1 + v * (t : ℝ) * (x : ℝ))⁻¹ • Y₀c -
        ((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v) • hN.sheet₂.toL2 (t, x) := by
  have := hN.isProbabilityMeasure
  intro μ₀ v Y₀c W
  have hv0 : 0 ≤ v := integral_nonneg fun ω ↦ sq_nonneg (Y₀ ω - μ₀)
  have hd_pos : 0 < 1 + v * (t : ℝ) * (x : ℝ) := by positivity
  have hd_ne : 1 + v * (t : ℝ) * (x : ℝ) ≠ 0 := hd_pos.ne'
  have h12 : obsL2 hN (constSignalCoeff U₀) (t, x) - Lp.const 2 P U₀ =
      ((t : ℝ) * (x : ℝ)) • Y₀c + ((t : ℝ) * (x : ℝ) * μ₀) • Lp.const 2 P (1 : ℝ) +
        hN.sheet₂.toL2 (t, x) := by
    rw [obsL2_constSignal_decomp, lp_const_eq_smul_one U₀]
    module
  have hμ1 : Lp.const 2 P μ₀ = μ₀ • Lp.const 2 P (1 : ℝ) := lp_const_eq_smul_one μ₀
  have hW_eq : W = ((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * (v * (t : ℝ) * (x : ℝ))) • Y₀c +
      μ₀ • Lp.const 2 P (1 : ℝ) +
      ((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v) • hN.sheet₂.toL2 (t, x) := by
    have hinv : (1 + v * (t : ℝ) * (x : ℝ))⁻¹ * (1 + v * (t : ℝ) * (x : ℝ)) = 1 :=
      inv_mul_cancel₀ hd_ne
    have hsplit : W = ((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * (v * (t : ℝ) * (x : ℝ))) • Y₀c +
        (((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * (1 + v * (t : ℝ) * (x : ℝ))) * μ₀) •
          Lp.const 2 P (1 : ℝ) +
        ((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v) • hN.sheet₂.toL2 (t, x) := by
      dsimp only [W]
      rw [h12, congrArg (_ + ·) hμ1]
      module
    rw [hsplit, hinv, one_mul]
  have hY : signalL2 hN (constSignalCoeff U₀) (t, x) = Y₀c + μ₀ • Lp.const 2 P (1 : ℝ) := by
    rw [signalL2_constSignal, ← hμ1]
    dsimp only [Y₀c]
    abel
  have hc : 1 - (1 + v * (t : ℝ) * (x : ℝ))⁻¹ * (v * (t : ℝ) * (x : ℝ)) =
      (1 + v * (t : ℝ) * (x : ℝ))⁻¹ := by
    field_simp
    ring
  have hdiff : (Y₀c + μ₀ • Lp.const 2 P (1 : ℝ)) -
      (((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * (v * (t : ℝ) * (x : ℝ))) • Y₀c +
        μ₀ • Lp.const 2 P (1 : ℝ) +
        ((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v) • hN.sheet₂.toL2 (t, x)) =
      (1 - (1 + v * (t : ℝ) * (x : ℝ))⁻¹ * (v * (t : ℝ) * (x : ℝ))) • Y₀c -
        ((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v) • hN.sheet₂.toL2 (t, x) := by
    module
  rw [hY, hW_eq, hdiff, hc]

/-- Exact closed-form optimal `L²(P)` filter for a constant Gaussian signal `Y(z) = Y₀`
under observations `U(t, x) = U₀ + t x Y₀ + B₂(t, x)`. -/
theorem bestFilterL2_constSignal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (U₀ : ℝ) (t x : ℝ≥0) :
    bestFilterL2 hN (constSignalCoeff U₀) (t, x) =
      (1 + (∫ ω, (Y₀ ω - ∫ ω', Y₀ ω' ∂P) ^ 2 ∂P) * (t : ℝ) * (x : ℝ))⁻¹ •
        ((∫ ω, (Y₀ ω - ∫ ω', Y₀ ω' ∂P) ^ 2 ∂P) •
          (obsL2 hN (constSignalCoeff U₀) (t, x) -
            (let _ := hN.isProbabilityMeasure; Lp.const 2 P U₀)) +
          (let _ := hN.isProbabilityMeasure; Lp.const 2 P (∫ ω, Y₀ ω ∂P))) := by
  have := hN.isProbabilityMeasure
  let μ₀ := ∫ ω, Y₀ ω ∂P
  let v := ∫ ω, (Y₀ ω - μ₀) ^ 2 ∂P
  let Y₀c := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ - Lp.const 2 P μ₀
  let W := (1 + v * (t : ℝ) * (x : ℝ))⁻¹ •
    (v • (obsL2 hN (constSignalCoeff U₀) (t, x) - Lp.const 2 P U₀) + Lp.const 2 P μ₀)
  change bestFilterL2 hN (constSignalCoeff U₀) (t, x) = W
  have hW_mem : W ∈ obsSpanSubmodule hN (constSignalCoeff U₀) (t, x) := by
    have hobs_mem : obsL2 hN (constSignalCoeff U₀) (t, x) ∈
        obsSpanSubmodule hN (constSignalCoeff U₀) (t, x) := by
      rw [obsSpanSubmodule_def, closedAffineSpan_def]
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span (Or.inr ⟨⟨(t, x), le_rfl⟩,
          Eventually.of_forall fun ω ↦ (obsProc_apply hN (constSignalCoeff U₀) (t, x) ω).symm⟩))
    have hc_mem (c : ℝ) : Lp.const 2 P c ∈ obsSpanSubmodule hN (constSignalCoeff U₀) (t, x) := by
      rw [obsSpanSubmodule_def]
      exact const_mem_closedAffineSpan _ c
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ hobs_mem (hc_mem U₀))) (hc_mem μ₀))
  have hres : signalL2 hN (constSignalCoeff U₀) (t, x) - W =
      (1 + v * (t : ℝ) * (x : ℝ))⁻¹ • Y₀c -
        ((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v) • hN.sheet₂.toL2 (t, x) :=
    signalL2_sub_constFilter_eq hN U₀ t x
  have hY₀c1 : ⟪Y₀c, Lp.const 2 P (1 : ℝ)⟫_ℝ = 0 := inner_centered_Y₀_const_one hN
  have hB2_1 : ⟪hN.sheet₂.toL2 (t, x), Lp.const 2 P (1 : ℝ)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_const_one_sheet₂ hN (t, x)
  have h1 : ⟪signalL2 hN (constSignalCoeff U₀) (t, x) - W, Lp.const 2 P (1 : ℝ)⟫_ℝ = 0 := by
    rw [hres, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, hY₀c1, hB2_1]
    ring
  have hY₀_norm : ⟪Y₀c, Y₀c⟫_ℝ = v := by
    rw [real_inner_self_eq_norm_sq, norm_sq_centered_Y₀ hN]
  have hB2_Y₀ : ⟪hN.sheet₂.toL2 (t, x), Y₀c⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_centered_Y₀_sheet₂ hN (t, x)
  have hobs : ∀ u ≤ (t, x),
      ⟪signalL2 hN (constSignalCoeff U₀) (t, x) - W,
        obsL2 hN (constSignalCoeff U₀) u⟫_ℝ = 0 := by
    rintro ⟨s, a⟩ ⟨hs, ha⟩
    have hdec : obsL2 hN (constSignalCoeff U₀) (s, a) =
        (U₀ + (s : ℝ) * (a : ℝ) * μ₀) • Lp.const 2 P (1 : ℝ) +
          ((s : ℝ) * (a : ℝ)) • Y₀c + hN.sheet₂.toL2 (s, a) :=
      obsL2_constSignal_decomp hN U₀ s a
    have hY₀B2_s : ⟪Y₀c, hN.sheet₂.toL2 (s, a)⟫_ℝ = 0 := inner_centered_Y₀_sheet₂ hN (s, a)
    have hB2_inner : ⟪hN.sheet₂.toL2 (t, x), hN.sheet₂.toL2 (s, a)⟫_ℝ = (s : ℝ) * (a : ℝ) := by
      rw [hN.sheet₂.inner_toL2, twoParamSheetCov_def,
        min_eq_right (NNReal.coe_le_coe.mpr hs), min_eq_right (NNReal.coe_le_coe.mpr ha)]
    have hR_Y₀ : ⟪signalL2 hN (constSignalCoeff U₀) (t, x) - W, Y₀c⟫_ℝ =
        (1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v := by
      rw [hres, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, hY₀_norm, hB2_Y₀]
      ring
    have hR_B2 : ⟪signalL2 hN (constSignalCoeff U₀) (t, x) - W, hN.sheet₂.toL2 (s, a)⟫_ℝ =
        -((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v * ((s : ℝ) * (a : ℝ))) := by
      rw [hres, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
        hY₀B2_s, hB2_inner]
      ring
    rw [hdec, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      h1, hR_Y₀, hR_B2]
    ring
  exact (eq_bestFilterL2_of_mem_of_inner_const_and_obs_eq_zero hN (constSignalCoeff U₀) (t, x)
    hW_mem h1 hobs).symm

/-- Exact mean-squared filtering error `E[(Y(t, x) - Ŷ(t, x))²] = v / (1 + v t x)` for the
constant Gaussian signal filtering problem. -/
theorem bestFilterL2_constSignal_error_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ : Ω → ℝ} {B₁ B₂ : ℝ≥0 × ℝ≥0 → Ω → ℝ}
    (hN : IsFilteringNoiseSystem P Y₀ B₁ B₂) (U₀ : ℝ) (t x : ℝ≥0) :
    ‖signalL2 hN (constSignalCoeff U₀) (t, x) -
        bestFilterL2 hN (constSignalCoeff U₀) (t, x)‖ ^ 2 =
      (∫ ω, (Y₀ ω - ∫ ω', Y₀ ω' ∂P) ^ 2 ∂P) /
        (1 + (∫ ω, (Y₀ ω - ∫ ω', Y₀ ω' ∂P) ^ 2 ∂P) * (t : ℝ) * (x : ℝ)) := by
  have := hN.isProbabilityMeasure
  let μ₀ := ∫ ω, Y₀ ω ∂P
  let v := ∫ ω, (Y₀ ω - μ₀) ^ 2 ∂P
  let Y₀c := hN.hasGaussianLaw_Y₀.memLp_two.toLp Y₀ - Lp.const 2 P μ₀
  have hv0 : 0 ≤ v := integral_nonneg fun ω ↦ sq_nonneg (Y₀ ω - μ₀)
  have hd_pos : 0 < 1 + v * (t : ℝ) * (x : ℝ) := by positivity
  have hd_ne : 1 + v * (t : ℝ) * (x : ℝ) ≠ 0 := hd_pos.ne'
  rw [bestFilterL2_constSignal, signalL2_sub_constFilter_eq]
  change ‖(1 + v * (t : ℝ) * (x : ℝ))⁻¹ • Y₀c -
      ((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v) • hN.sheet₂.toL2 (t, x)‖ ^ 2 =
    v / (1 + v * (t : ℝ) * (x : ℝ))
  have hY₀B2 : ⟪Y₀c, hN.sheet₂.toL2 (t, x)⟫_ℝ = 0 := inner_centered_Y₀_sheet₂ hN (t, x)
  have horth : ⟪(1 + v * (t : ℝ) * (x : ℝ))⁻¹ • Y₀c,
      -(((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v) • hN.sheet₂.toL2 (t, x))⟫_ℝ = 0 := by
    rw [inner_neg_right, inner_smul_left, inner_smul_right, hY₀B2, mul_zero, mul_zero, neg_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    ((1 + v * (t : ℝ) * (x : ℝ))⁻¹ • Y₀c)
    (-(((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v) • hN.sheet₂.toL2 (t, x))) horth
  rw [← sub_eq_add_neg, norm_neg] at hpyth
  simp only [← sq] at hpyth
  rw [hpyth, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs, norm_sq_centered_Y₀ hN, hN.sheet₂.norm_toL2_sq]
  change (1 + v * (t : ℝ) * (x : ℝ))⁻¹ ^ 2 * v +
      ((1 + v * (t : ℝ) * (x : ℝ))⁻¹ * v) ^ 2 * ((t : ℝ) * (x : ℝ)) =
    v / (1 + v * (t : ℝ) * (x : ℝ))
  field_simp

end ExactConstantFilter

/-! ### 3. Mixed partial derivative of `(1 + v t x)⁻¹` and comparison with `S²` -/

section MixedPartialRiccati

/-- First partial derivative of `x ↦ (1 + v t x)⁻¹` at `x₀`. -/
theorem hasDerivAt_inv_one_add_mul_snd (v t x₀ : ℝ) (hne : 1 + v * t * x₀ ≠ 0) :
    HasDerivAt (fun x ↦ (1 + v * t * x)⁻¹) (-(v * t) / (1 + v * t * x₀) ^ 2) x₀ := by
  have hg : HasDerivAt (fun x ↦ 1 + v * t * x) (v * t) x₀ := by
    simpa [mul_assoc] using ((hasDerivAt_id x₀).const_mul (v * t)).const_add 1
  exact hg.inv hne

/-- Value of the `x`-derivative of `x ↦ (1 + v t x)⁻¹` at `x₀`. -/
theorem deriv_inv_one_add_mul_snd (v t x₀ : ℝ) (hne : 1 + v * t * x₀ ≠ 0) :
    deriv (fun x ↦ (1 + v * t * x)⁻¹) x₀ = -(v * t) / (1 + v * t * x₀) ^ 2 :=
  (hasDerivAt_inv_one_add_mul_snd v t x₀ hne).deriv

/-- Mixed partial derivative (`HasDerivAt` form) of `(t, x) ↦ (1 + v t x)⁻¹`. -/
theorem hasDerivAt_deriv_inv_one_add_mul (v t₀ x₀ : ℝ) (hne : 1 + v * t₀ * x₀ ≠ 0) :
    HasDerivAt (fun t ↦ deriv (fun x ↦ (1 + v * t * x)⁻¹) x₀)
      (v * (v * t₀ * x₀ - 1) / (1 + v * t₀ * x₀) ^ 3) t₀ := by
  have hnhds : ∀ᶠ t in 𝓝 t₀, 1 + v * t * x₀ ≠ 0 :=
    (isOpen_ne.preimage (by fun_prop : Continuous fun t : ℝ ↦ 1 + v * t * x₀)).mem_nhds hne
  have hev : (fun t ↦ deriv (fun x ↦ (1 + v * t * x)⁻¹) x₀) =ᶠ[𝓝 t₀]
      fun t ↦ -(v * t) / (1 + v * t * x₀) ^ 2 :=
    hnhds.mono fun t ht ↦ deriv_inv_one_add_mul_snd v t x₀ ht
  have hf : HasDerivAt (fun t ↦ -(v * t)) (-v) t₀ := by
    simpa [neg_mul] using (hasDerivAt_id t₀).const_mul (-v)
  have hg1 : HasDerivAt (fun t ↦ 1 + v * t * x₀) (v * x₀) t₀ := by
    simpa using (((hasDerivAt_id t₀).const_mul v).mul_const x₀).const_add 1
  have hg2 : HasDerivAt (fun t ↦ (1 + v * t * x₀) ^ 2)
      (2 * (1 + v * t₀ * x₀) * (v * x₀)) t₀ := by
    simpa using hg1.fun_pow 2
  refine ((hf.fun_div hg2 (pow_ne_zero 2 hne)).congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp
  ring

/-- Exact mixed partial derivative formula `∂_t ∂_x ((1 + v t x)⁻¹)` whenever
`1 + v t₀ x₀ ≠ 0`. -/
theorem deriv_deriv_inv_one_add_mul (v t₀ x₀ : ℝ) (hne : 1 + v * t₀ * x₀ ≠ 0) :
    deriv (fun t ↦ deriv (fun x ↦ (1 + v * t * x)⁻¹) x₀) t₀ =
      v * (v * t₀ * x₀ - 1) / (1 + v * t₀ * x₀) ^ 3 :=
  (hasDerivAt_deriv_inv_one_add_mul v t₀ x₀ hne).deriv

/-- Nonnegative-parameter specialization of `deriv_deriv_inv_one_add_mul`. -/
theorem deriv_deriv_inv_one_add_mul_of_nonneg {v t₀ x₀ : ℝ}
    (hv : 0 ≤ v) (ht₀ : 0 ≤ t₀) (hx₀ : 0 ≤ x₀) :
    deriv (fun t ↦ deriv (fun x ↦ (1 + v * t * x)⁻¹) x₀) t₀ =
      v * (v * t₀ * x₀ - 1) / (1 + v * t₀ * x₀) ^ 3 :=
  deriv_deriv_inv_one_add_mul v t₀ x₀ (by positivity)

/-- Exact mixed partial derivative `∂_t ∂_x (v / (1 + v t x))` for the error variance
`S(t, x) = v / (1 + v t x)`. -/
theorem deriv_deriv_div_one_add_mul (v t₀ x₀ : ℝ) (hne : 1 + v * t₀ * x₀ ≠ 0) :
    deriv (fun t ↦ deriv (fun x ↦ v / (1 + v * t * x)) x₀) t₀ =
      v ^ 2 * (v * t₀ * x₀ - 1) / (1 + v * t₀ * x₀) ^ 3 := by
  have hnhds : ∀ᶠ t in 𝓝 t₀, 1 + v * t * x₀ ≠ 0 :=
    (isOpen_ne.preimage (by fun_prop : Continuous fun t : ℝ ↦ 1 + v * t * x₀)).mem_nhds hne
  have hev : (fun t ↦ deriv (fun x ↦ v / (1 + v * t * x)) x₀) =ᶠ[𝓝 t₀]
      fun t ↦ v * deriv (fun x ↦ (1 + v * t * x)⁻¹) x₀ := by
    refine hnhds.mono fun t ht ↦ ?_
    dsimp only
    rw [deriv_inv_one_add_mul_snd v t x₀ ht]
    simpa only [div_eq_mul_inv] using
      ((hasDerivAt_inv_one_add_mul_snd v t x₀ ht).const_mul v).deriv
  have hmul : HasDerivAt (fun t ↦ v * deriv (fun x ↦ (1 + v * t * x)⁻¹) x₀)
      (v * (v * (v * t₀ * x₀ - 1) / (1 + v * t₀ * x₀) ^ 3)) t₀ :=
    (hasDerivAt_deriv_inv_one_add_mul v t₀ x₀ hne).const_mul v
  rw [(hmul.congr_of_eventuallyEq hev).deriv]
  ring

/-- At `v = 1`, the mixed partial derivative `(t x - 1) / (1 + t x)³` is strictly smaller
than `S(t, x)² = (1 + t x)⁻²` for all `0 ≤ t, 0 ≤ x`. -/
theorem inv_one_add_mul_mixedPartial_lt_sq {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (t * x - 1) / (1 + t * x) ^ 3 < (1 + t * x)⁻¹ ^ 2 := by
  have hpos : 0 < 1 + t * x := by positivity
  rw [← sub_pos, show (1 + t * x)⁻¹ ^ 2 - (t * x - 1) / (1 + t * x) ^ 3 =
    2 / (1 + t * x) ^ 3 from by field_simp; ring]
  positivity

/-- At `v = 1`, the true mixed partial `∂_t ∂_x ((1 + t x)⁻¹)` is strictly less than
`((1 + t x)⁻¹)²` for all `0 ≤ t₀, 0 ≤ x₀`. -/
theorem deriv_deriv_inv_one_add_mul_one_lt_sq {t₀ x₀ : ℝ} (ht₀ : 0 ≤ t₀) (hx₀ : 0 ≤ x₀) :
    deriv (fun t ↦ deriv (fun x ↦ (1 + t * x)⁻¹) x₀) t₀ < (1 + t₀ * x₀)⁻¹ ^ 2 := by
  rw [show (fun t ↦ deriv (fun x ↦ (1 + t * x)⁻¹) x₀) =
    fun t ↦ deriv (fun x ↦ (1 + 1 * t * x)⁻¹) x₀ from funext fun t ↦ by simp only [one_mul],
    deriv_deriv_inv_one_add_mul_of_nonneg zero_le_one ht₀ hx₀]
  simpa only [one_mul] using inv_one_add_mul_mixedPartial_lt_sq ht₀ hx₀

end MixedPartialRiccati

end Papers.arxiv_2407_06386
