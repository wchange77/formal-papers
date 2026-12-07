module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Bochacik, Paweł Przybyłowicz,
   "Convergence and stability of randomized implicit two-stage Runge-Kutta schemes",
   arXiv:2404.19059, https://arxiv.org/abs/2404.19059v1, DOI:
   https://doi.org/10.1007/s10543-024-01050-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19059.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Mean-Square Stability of Randomized Implicit Two-Stage Runge–Kutta Schemes

Formalizes Sections 3.1–3.2 of Bochacik–Przybyłowicz (`arXiv:2404.19059v1`):
the Dahlquist test problem equivalence, A-stability of the deterministic reference region,
closed-form iterates of `(S1)` and `(S2)` on Dahlquist's test problem, the single-step
mean-square stability characterization `ℛ_{MS}`, conjugate symmetry, inclusion in the open
left half-plane, boundedness, non-A-stability in mean square, and explicit integral formulas
with openness of `ℛ_{MS}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `tendsto_dahlquistExact_zero_iff`: `exp(λ t) → 0` as `t → ∞` iff `λ ∈ ℂ_-`.
- `regionRef_eq_norm_lt`, `regionRef_eq_leftHalfPlane`: `ℛ_{ref} = {|z+2| < |z-2|} = ℂ_-`.
- `ae_one_sub_mul_tau_ne_zero`, `isDahlquistS1Sol_ae_eq_dahlquistIterate`,
  `isDahlquistS2Sol_ae_eq_dahlquistIterate`: closed-form solution for `(S1)` and `(S2)` on `(D)`.
- `msFactorIntegral`, `msFactorReal`, `eLpNorm_dahlquistIterate_sq`,
  `mem_regionMS_iff_msFactorIntegral_lt_one`: single-step mean-square factor characterization.
- `regionMS_conj`, `regionMS_subset_leftHalfPlane`, `isBounded_regionMS`,
  `not_leftHalfPlane_subset_regionMS`: symmetry, `ℛ_{MS} ⊆ ℂ_-`, boundedness, and Remark 1.
- `msFactor_real_formula`, `msFactor_complex_formula`, `continuousOn_leftHalfPlane_msFactorReal`,
  `isOpen_regionMS`: explicit integral formulas and openness of `ℛ_{MS}`.

## Source correspondence

- `main.tex` (`arXiv:2404.19059v1`), Sections 3.1–3.2 (L410–625):
  `TEST_PROBLEM`, `eq:test_V1`, `eq:regMS`, `eq:ref1`, `eq:regMS2`, `f:MS:conjugate`, `f:MS:C-`,
  `f:MS:bounded`, Remark 1, `eq:MS:interval`, `f:MS:formula`, and `f:MS:open`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Interval

namespace Papers.arxiv_2404_19059

section TestEquation

/-- The exact solution `z(t) = exp(λ t)` to Dahlquist's test problem `(D)` tends to `0` as
`t → ∞` if and only if `λ ∈ ℂ_-`. -/
theorem tendsto_dahlquistExact_zero_iff (lam : ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ dahlquistExact lam t) Filter.atTop (nhds 0) ↔
      lam ∈ leftHalfPlane := by
  rw [tendsto_zero_iff_norm_tendsto_zero, mem_leftHalfPlane_iff]
  have hnorm : ∀ t : ℝ, ‖dahlquistExact lam t‖ = Real.exp (lam.re * t) := fun t ↦ by
    rw [dahlquistExact_def, Complex.norm_exp]; simp [Complex.mul_re]
  simp_rw [hnorm]
  constructor
  · intro h
    by_contra hge
    have hre : 0 ≤ lam.re := not_lt.mp hge
    have hev : ∀ᶠ t : ℝ in Filter.atTop, 1 ≤ Real.exp (lam.re * t) :=
      Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ Real.one_le_exp (mul_nonneg hre ht)⟩
    linarith [ge_of_tendsto h hev]
  · intro hre
    exact Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg hre Filter.tendsto_id)

/-- Characterization of `ℛ_{ref}` as `{z : ℂ | ‖z + 2‖ < ‖z - 2‖}`. -/
theorem regionRef_eq_norm_lt : regionRef = {z : ℂ | ‖z + 2‖ < ‖z - 2‖} := by
  ext z
  rw [mem_regionRef_iff, Set.mem_ofPred_eq]
  by_cases hz : z = 2
  · subst hz; simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_lt]; norm_num
  · have hden : 1 - (1 / 2 : ℂ) * z ≠ 0 := fun h ↦ hz (by linear_combination -2 * h)
    have hsub : z - 2 ≠ 0 := sub_ne_zero.mpr hz
    have hfrac : 1 + z / (1 - (1 / 2 : ℂ) * z) = (z + 2) / (-(z - 2)) := by
      field_simp [hden, hsub]; ring
    rw [hfrac, norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hsub)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz, h⟩⟩

/-- Equality `ℛ_{ref} = ℂ_-`, showing A-stability of the deterministic schemes `(det S1)` and
`(det S2)`. -/
theorem regionRef_eq_leftHalfPlane : regionRef = leftHalfPlane := by
  rw [regionRef_eq_norm_lt]
  ext z
  rw [Set.mem_ofPred_eq, mem_leftHalfPlane_iff]
  have hsq : ‖z + 2‖ < ‖z - 2‖ ↔ ‖z + 2‖ ^ 2 < ‖z - 2‖ ^ 2 := by
    constructor
    · intro h; nlinarith [norm_nonneg (z + 2), norm_nonneg (z - 2)]
    · intro h
      by_contra hle
      have hle' : ‖z - 2‖ ≤ ‖z + 2‖ := not_lt.mp hle
      nlinarith [norm_nonneg (z - 2), norm_nonneg (z + 2)]
  rw [hsq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
  constructor <;> intro h <;> nlinarith

end TestEquation

section ClosedFormIterates

/-- Canonical intermediate stage variable `V_τ^j = V^{j-1} / (1 - z τ_j)` for `(S1)` on `(D)`. -/
noncomputable def dahlquistS1Stage {Ω : Type*} (τ : ℕ → Ω → ℝ) (z : ℂ) (j : ℕ) (ω : Ω) : ℂ :=
  dahlquistIterate τ z (j - 1) ω / (1 - z * (τ j ω : ℂ))

/-- Definitional unfolding of `dahlquistS1Stage`. -/
lemma dahlquistS1Stage_def {Ω : Type*} (τ : ℕ → Ω → ℝ) (z : ℂ) (j : ℕ) (ω : Ω) :
    dahlquistS1Stage τ z j ω = dahlquistIterate τ z (j - 1) ω / (1 - z * (τ j ω : ℂ)) := by
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τ : ℕ → Ω → ℝ}

/-- For `IsUniformIID μ τ` and any `z : ℂ`, `1 - z * τ_j ≠ 0` almost surely for all `j ≥ 1`. -/
theorem ae_one_sub_mul_tau_ne_zero (hτ : IsUniformIID μ τ) (z : ℂ) {j : ℕ} (hj : 1 ≤ j) :
    ∀ᵐ ω ∂μ, 1 - z * (τ j ω : ℂ) ≠ 0 := by
  obtain ⟨hmeas, hlaw, _⟩ := (isUniformIID_iff μ τ).mp hτ
  by_cases hz : z = 0
  · subst hz; exact Filter.Eventually.of_forall fun _ ↦ by norm_num
  · let c : ℝ := (z⁻¹).re
    have hsub : {ω : Ω | ¬ (1 - z * (τ j ω : ℂ) ≠ 0)} ⊆ τ j ⁻¹' {c} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_not] at hω
      have ht : (τ j ω : ℂ) = z⁻¹ := eq_inv_of_mul_eq_one_right (by linear_combination -hω)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, c]
      rw [← ht, Complex.ofReal_re]
    have hnull_u : TauCeti.Probability.uniformMeasure 0 1 {c} = 0 := by
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hvol : volume ({c} ∩ Set.Ioc (0 : ℝ) 1) = 0 :=
        measure_mono_null Set.inter_subset_left Real.volume_singleton
      simp [hvol]
    have hnull_pre : μ (τ j ⁻¹' {c}) = 0 := by
      rw [← Measure.map_apply (hmeas j hj) (measurableSet_singleton c),
        (hlaw j hj).map_eq, hnull_u]
    exact ae_iff.mpr (measure_mono_null hsub hnull_pre)

/-- Any solution `(vTau, V)` of `(S1)` on Dahlquist's test problem agrees `μ`-almost surely at
every step `k` with `dahlquistIterate τ z k`. -/
theorem isDahlquistS1Sol_ae_eq_dahlquistIterate (hτ : IsUniformIID μ τ) (z : ℂ)
    {vTau V : ℕ → Ω → ℂ} (hsol : IsDahlquistS1Sol μ τ z vTau V) :
    ∀ k, V k =ᵐ[μ] dahlquistIterate τ z k := by
  obtain ⟨hV0, hstep⟩ := (isDahlquistS1Sol_iff μ τ z vTau V).mp hsol
  intro k
  induction k with
  | zero =>
    filter_upwards with ω
    rw [congrFun hV0 ω, dahlquistIterate_zero]
  | succ k ih =>
    obtain ⟨hv, hV⟩ := hstep (k + 1) (Nat.succ_pos k)
    have hnz := ae_one_sub_mul_tau_ne_zero hτ z (Nat.succ_pos k)
    filter_upwards [ih, hv, hV, hnz] with ω hprev hvω hVω hnzω
    simp only [Nat.add_sub_cancel] at hvω hVω
    have hmul : vTau (k + 1) ω * (1 - z * (τ (k + 1) ω : ℂ)) = dahlquistIterate τ z k ω := by
      rw [← hprev]
      linear_combination hvω
    have hv_eq : vTau (k + 1) ω = dahlquistIterate τ z k ω / (1 - z * (τ (k + 1) ω : ℂ)) :=
      eq_div_of_mul_eq hnzω hmul
    rw [hVω, hv_eq, hprev, dahlquistIterate_succ]
    ring

/-- The canonical pair `(dahlquistS1Stage τ z, dahlquistIterate τ z)` solves `(S1)` on `(D)`. -/
theorem isDahlquistS1Sol_dahlquistIterate (hτ : IsUniformIID μ τ) (z : ℂ) :
    IsDahlquistS1Sol μ τ z (dahlquistS1Stage τ z) (dahlquistIterate τ z) := by
  rw [isDahlquistS1Sol_iff]
  refine ⟨funext fun ω ↦ dahlquistIterate_zero τ z ω, fun j hj ↦ ?_⟩
  have hnz := ae_one_sub_mul_tau_ne_zero hτ z hj
  refine ⟨?_, ?_⟩
  · filter_upwards [hnz] with ω hnzω
    rw [dahlquistS1Stage_def]; field_simp [hnzω]; ring
  · filter_upwards [hnz] with ω hnzω
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, dahlquistS1Stage_def, dahlquistIterate_succ]
    field_simp [hnzω]

/-- Any solution `V` of `(S2)` on Dahlquist's test problem agrees `μ`-almost surely at every step
`k` with `dahlquistIterate τ z k`. -/
theorem isDahlquistS2Sol_ae_eq_dahlquistIterate (hτ : IsUniformIID μ τ) (z : ℂ)
    {V : ℕ → Ω → ℂ} (hsol : IsDahlquistS2Sol μ τ z V) :
    ∀ k, V k =ᵐ[μ] dahlquistIterate τ z k := by
  obtain ⟨hV0, hstep⟩ := (isDahlquistS2Sol_iff μ τ z V).mp hsol
  intro k
  induction k with
  | zero =>
    filter_upwards with ω
    rw [congrFun hV0 ω, dahlquistIterate_zero]
  | succ k ih =>
    have hV := hstep (k + 1) (Nat.succ_pos k)
    have hnz := ae_one_sub_mul_tau_ne_zero hτ z (Nat.succ_pos k)
    filter_upwards [ih, hV, hnz] with ω hprev hVω hnzω
    simp only [Nat.add_sub_cancel, Complex.ofReal_sub, Complex.ofReal_one] at hVω
    rw [dahlquistIterate_succ, ← hprev]
    apply eq_of_sub_eq_zero
    have hmul : (1 - z * (τ (k + 1) ω : ℂ)) *
        (V k ω * (1 + z / (1 - z * (τ (k + 1) ω : ℂ)))) =
        V k ω * (1 - z * (τ (k + 1) ω : ℂ) + z) := by
      field_simp [hnzω]
    have hlin : (1 - z * (τ (k + 1) ω : ℂ)) *
        (V (k + 1) ω - V k ω * (1 + z / (1 - z * (τ (k + 1) ω : ℂ)))) = 0 := by
      rw [mul_sub, hmul]; linear_combination hVω
    exact (mul_eq_zero.mp hlin).resolve_left hnzω

/-- `dahlquistIterate τ z` solves `(S2)` on Dahlquist's test problem. -/
theorem isDahlquistS2Sol_dahlquistIterate (hτ : IsUniformIID μ τ) (z : ℂ) :
    IsDahlquistS2Sol μ τ z (dahlquistIterate τ z) := by
  rw [isDahlquistS2Sol_iff]
  refine ⟨funext fun ω ↦ dahlquistIterate_zero τ z ω, fun j hj ↦ ?_⟩
  have hnz := ae_one_sub_mul_tau_ne_zero hτ z hj
  filter_upwards [hnz] with ω hnzω
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, dahlquistIterate_succ, Complex.ofReal_sub,
    Complex.ofReal_one]
  field_simp [hnzω]; ring

end ClosedFormIterates

section MeanSquareCharacterization

/-- Single-step `L²` stability factor `∫₀¹ |1 + z / (1 - z t)|² dt` in `ℝ≥0∞`. -/
noncomputable def msFactorIntegral (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, (‖1 + z / (1 - z * (t : ℂ))‖₊ : ℝ≥0∞) ^ 2 ∂(TauCeti.Probability.uniformMeasure 0 1)

/-- Definitional unfolding of `msFactorIntegral`. -/
lemma msFactorIntegral_def (z : ℂ) :
    msFactorIntegral z =
      ∫⁻ t : ℝ, (‖1 + z / (1 - z * (t : ℂ))‖₊ : ℝ≥0∞) ^ 2
        ∂(TauCeti.Probability.uniformMeasure 0 1) := by rfl

/-- Real-valued single-step mean-square stability integral `∫₀¹ ‖1 + z / (1 - z t)‖² dt`. -/
noncomputable def msFactorReal (z : ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖1 + z / (1 - z * (t : ℂ))‖ ^ 2

/-- Definitional unfolding of `msFactorReal`. -/
lemma msFactorReal_def (z : ℂ) :
    msFactorReal z = ∫ t in (0 : ℝ)..1, ‖1 + z / (1 - z * (t : ℂ))‖ ^ 2 := by rfl

/-- Rewriting `msFactorIntegral` as a Lebesgue integral over `Set.Ioc 0 1`. -/
theorem msFactorIntegral_eq_lintegral_Ioc (z : ℂ) :
    msFactorIntegral z =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, (‖1 + z / (1 - z * (t : ℂ))‖₊ : ℝ≥0∞) ^ 2 := by
  rw [msFactorIntegral_def, TauCeti.Probability.uniformMeasure_eq_smul,
    lintegral_smul_measure, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]

/-- Rewriting `msFactorIntegral` as a Lebesgue integral over `Set.Ioo 0 1`. -/
theorem msFactorIntegral_eq_lintegral_Ioo (z : ℂ) :
    msFactorIntegral z =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, (‖1 + z / (1 - z * (t : ℂ))‖₊ : ℝ≥0∞) ^ 2 := by
  rw [msFactorIntegral_eq_lintegral_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma measurable_msFactorIntegrand (z : ℂ) :
    Measurable fun t : ℝ ↦ (‖1 + z / (1 - z * (t : ℂ))‖₊ : ℝ≥0∞) ^ 2 := by
  have h1 : Measurable fun t : ℝ ↦ 1 + z / (1 - z * (t : ℂ)) :=
    Measurable.const_add (Measurable.const_div (Measurable.const_sub
      (Measurable.const_mul Complex.continuous_ofReal.measurable z) 1) z) 1
  exact (measurable_eNorm.comp h1).pow_const 2

private lemma measurable_dahlquistIterate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) (z : ℂ) (k : ℕ) :
    Measurable (dahlquistIterate τ z k) := by
  have hmeas := ((isUniformIID_iff μ τ).mp hτ).1
  have hfn : dahlquistIterate τ z k =
      fun ω ↦ ∏ j ∈ Finset.Icc 1 k, (1 + z / (1 - z * (τ j ω : ℂ))) :=
    funext fun ω ↦ dahlquistIterate_def τ z k ω
  rw [hfn]
  refine Finset.measurable_prod (Finset.Icc 1 k) fun j hj ↦ ?_
  refine Measurable.const_add (Measurable.const_div (Measurable.const_sub
    (Measurable.const_mul (Complex.continuous_ofReal.measurable.comp
      (hmeas j (Finset.mem_Icc.mp hj).1)) z) 1) z) 1

private lemma one_sub_mul_ofReal_ne_zero {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 - z * (t : ℂ) ≠ 0 := by
  intro h
  have hmul : z * (t : ℂ) = 1 := by linear_combination -h
  have ht0 : t ≠ 0 := by intro h0; subst h0; simp at hmul
  have htpos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
  have hz_eq : z = ((t⁻¹ : ℝ) : ℂ) := calc
    z = z * (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) := by
      rw [mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht0, Complex.ofReal_one, mul_one]
    _ = ((t⁻¹ : ℝ) : ℂ) := by rw [hmul, one_mul]
  rcases hz with him | hre
  · exact him (by rw [hz_eq, Complex.ofReal_im])
  · have hge : 1 ≤ z.re := by rw [hz_eq, Complex.ofReal_re]; exact one_le_inv₀ htpos |>.mpr ht.2
    linarith

private lemma continuousOn_msFactorRealIntegrand {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 1) :
    ContinuousOn (fun t : ℝ ↦ ‖1 + z / (1 - z * (t : ℂ))‖ ^ 2) (Set.Icc 0 1) := by
  have hden : ContinuousOn (fun t : ℝ ↦ 1 - z * (t : ℂ)) (Set.Icc 0 1) :=
    (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  exact ((continuousOn_const.add (continuousOn_const.div hden fun t ht ↦
    one_sub_mul_ofReal_ne_zero hz ht)).norm).pow 2

/-- When `1 - z t ≠ 0` on `[0, 1]` (e.g. `z.im ≠ 0` or `z.re < 1`), `msFactorIntegral z` is
`ENNReal.ofReal (msFactorReal z)`. -/
theorem msFactorIntegral_eq_ofReal_msFactorReal {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 1) :
    msFactorIntegral z = ENNReal.ofReal (msFactorReal z) := by
  have hcont := continuousOn_msFactorRealIntegrand hz
  have hint : IntegrableOn (fun t : ℝ ↦ ‖1 + z / (1 - z * (t : ℂ))‖ ^ 2) (Set.Ioc 0 1) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have heq : (∫⁻ t in Set.Ioc (0 : ℝ) 1, (‖1 + z / (1 - z * (t : ℂ))‖₊ : ℝ≥0∞) ^ 2) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (‖1 + z / (1 - z * (t : ℂ))‖ ^ 2) := by
    congr 1 with t
    rw [← eNorm_eq_nnNorm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [msFactorIntegral_eq_lintegral_Ioc, msFactorReal_def,
    intervalIntegral.integral_of_le zero_le_one, heq,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-- Exact formula for the `2`-nd power of the `L²` norm of `dahlquistIterate τ z k`. -/
theorem eLpNorm_dahlquistIterate_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) (z : ℂ) (k : ℕ) :
    (eLpNorm (dahlquistIterate τ z k) 2 μ) ^ 2 = (msFactorIntegral z) ^ k := by
  obtain ⟨hmeas_τ, hlaw_τ, hind_τ⟩ := (isUniformIID_iff μ τ).mp hτ
  have hmeas : AEStronglyMeasurable (dahlquistIterate τ z k) μ :=
    (measurable_dahlquistIterate hτ z k).aestronglyMeasurable
  have hpow2 : (eLpNorm (dahlquistIterate τ z k) 2 μ) ^ 2 =
      ∫⁻ ω, ‖dahlquistIterate τ z k ω‖ₑ ^ 2 ∂μ := by
    simpa using (TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow (n := 2) (by norm_num) hmeas).symm
  rw [hpow2]
  have hprod_enorm : ∀ ω, ‖dahlquistIterate τ z k ω‖ₑ ^ 2 =
      ∏ j ∈ Finset.range k, (‖1 + z / (1 - z * (τ (j + 1) ω : ℂ))‖₊ : ℝ≥0∞) ^ 2 := by
    intro ω
    rw [dahlquistIterate_def]
    have hreindex : (∏ j ∈ Finset.Icc 1 k, (1 + z / (1 - z * (τ j ω : ℂ)))) =
        ∏ j ∈ Finset.range k, (1 + z / (1 - z * (τ (j + 1) ω : ℂ))) := by
      refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩, by simp⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1]
    rw [hreindex]
    have hnorm_prod : ∀ s : Finset ℕ, ∀ f : ℕ → ℂ,
        ‖∏ j ∈ s, f j‖ₑ = ∏ j ∈ s, (‖f j‖₊ : ℝ≥0∞) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.prod_insert has, eNorm_mul, ih, Finset.prod_insert has, eNorm_eq_nnNorm]
    rw [hnorm_prod, Finset.prod_pow]
  simp_rw [hprod_enorm]
  let X : ℕ → Ω → ℝ≥0∞ := fun j ω ↦ (‖1 + z / (1 - z * (τ (j + 1) ω : ℂ))‖₊ : ℝ≥0∞) ^ 2
  have hind : iIndepFun X μ :=
    hind_τ.comp (fun _ t ↦ (‖1 + z / (1 - z * (t : ℂ))‖₊ : ℝ≥0∞) ^ 2)
      fun _ ↦ measurable_msFactorIntegrand z
  have hXmeas : ∀ j, Measurable (X j) := fun j ↦
    (measurable_msFactorIntegrand z).comp (hmeas_τ (j + 1) (Nat.succ_pos j))
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range k) X hind hXmeas]
  have hfactor : ∀ j : ℕ, ∫⁻ ω, X j ω ∂μ = msFactorIntegral z := fun j ↦ by
    rw [msFactorIntegral_def, ← (hlaw_τ (j + 1) (Nat.succ_pos j)).map_eq,
      lintegral_map (measurable_msFactorIntegrand z) (hmeas_τ (j + 1) (Nat.succ_pos j))]
  simp_rw [hfactor, Finset.prod_const, Finset.card_range]

/-- Mean-square stability characterization: `z ∈ ℛ_{MS}` if and only if
`E|1 + z / (1 - z τ₁)|² < 1`. -/
theorem mem_regionMS_iff_msFactorIntegral_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) (z : ℂ) :
    z ∈ regionMS μ τ ↔ msFactorIntegral z < 1 := by
  rw [mem_regionMS_iff]
  constructor
  · intro htend
    have hsq : Filter.Tendsto (fun k ↦ (eLpNorm (dahlquistIterate τ z k) 2 μ) ^ 2)
        Filter.atTop (nhds 0) := by
      have hp := (ENNReal.continuous_pow 2).tendsto (0 : ℝ≥0∞)
      rw [zero_pow (by norm_num)] at hp
      exact hp.comp htend
    simp_rw [eLpNorm_dahlquistIterate_sq hτ z] at hsq
    by_contra hge
    have h1 : 1 ≤ msFactorIntegral z := not_lt.mp hge
    have hev : ∀ᶠ k in Filter.atTop, (1 : ℝ≥0∞) ≤ (msFactorIntegral z) ^ k :=
      Filter.Eventually.of_forall fun k ↦ one_le_pow₀ h1
    exact absurd (ge_of_tendsto hsq hev) (by simp)
  · intro hlt
    have hpow : Filter.Tendsto (fun k ↦ (msFactorIntegral z) ^ k) Filter.atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
    simp_rw [← eLpNorm_dahlquistIterate_sq hτ z] at hpow
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε2 : 0 < ε ^ 2 := by positivity
    filter_upwards [(ENNReal.tendsto_nhds_zero.mp hpow) (ε ^ 2) hε2] with k hk
    have hsq : (eLpNorm (dahlquistIterate τ z k) 2 μ) ^ (2 : ℝ) ≤ ε ^ (2 : ℝ) := by
      simpa only [ENNReal.rpow_two] using hk
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq

/-- For `z` with `z.im ≠ 0` or `z.re < 1`, `z ∈ ℛ_{MS}` iff `msFactorReal z < 1`. -/
theorem mem_regionMS_iff_msFactorReal_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 1) :
    z ∈ regionMS μ τ ↔ msFactorReal z < 1 := by
  rw [mem_regionMS_iff_msFactorIntegral_lt_one hτ, msFactorIntegral_eq_ofReal_msFactorReal hz,
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

end MeanSquareCharacterization

section PropertiesAndBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τ : ℕ → Ω → ℝ}

private lemma msFactorIntegral_conj (z : ℂ) :
    msFactorIntegral (star z) = msFactorIntegral z := by
  simp only [msFactorIntegral_def]
  congr 1 with t
  have hstar : 1 + star z / (1 - star z * (t : ℂ)) = star (1 + z / (1 - z * (t : ℂ))) := by
    simp [Complex.conj_ofReal]
  rw [hstar, nnNorm_star]

/-- Conjugation symmetry of `ℛ_{MS}`: `star z ∈ ℛ_{MS}` if and only if `z ∈ ℛ_{MS}`. -/
theorem regionMS_conj (hτ : IsUniformIID μ τ) (z : ℂ) :
    star z ∈ regionMS μ τ ↔ z ∈ regionMS μ τ := by
  rw [mem_regionMS_iff_msFactorIntegral_lt_one hτ, mem_regionMS_iff_msFactorIntegral_lt_one hτ,
    msFactorIntegral_conj]

private lemma msFactorIntegral_eq_top_of_real_ge_one {a : ℝ} (ha : 1 ≤ a) :
    msFactorIntegral (a : ℂ) = ⊤ := by
  refine le_antisymm le_top ?_
  by_contra hlt
  have hfin : msFactorIntegral (a : ℂ) ≠ ⊤ := lt_top_iff_ne_top.mp (not_le.mp hlt)
  obtain ⟨N, hN⟩ := exists_nat_gt (a * (msFactorIntegral (a : ℂ)).toReal + 2)
  have hN2 : 2 ≤ N := by
    have : 0 ≤ (msFactorIntegral (a : ℂ)).toReal := ENNReal.toReal_nonneg
    have hgt : (2 : ℝ) < N := by nlinarith
    exact_mod_cast hgt.le
  have hNpos : (0 : ℝ) < N := by positivity
  have hapos : (0 : ℝ) < a := by linarith
  let lo : ℝ := (1 - 1 / (N : ℝ)) / a
  let hi : ℝ := 1 / a
  have hlo_pos : 0 < lo := div_pos (by rw [sub_pos, div_lt_one hNpos]; exact_mod_cast hN2) hapos
  have hlo_hi : lo < hi :=
    div_lt_div_of_pos_right (by linarith [show (0 : ℝ) < 1 / N by positivity]) hapos
  have hhi_le : hi ≤ 1 := div_le_one_of_le₀ ha hapos.le
  have hsub : Set.Ioo lo hi ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht ↦ ⟨hlo_pos.trans ht.1, ht.2.trans_le hhi_le⟩
  have hlower : ∀ t ∈ Set.Ioo lo hi,
      ENNReal.ofReal ((N : ℝ) ^ 2) ≤ (‖1 + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ))‖₊ : ℝ≥0∞) ^ 2 := by
    intro t ht
    have hden_pos : 0 < 1 - a * t := by nlinarith [(lt_div_iff₀ hapos).mp ht.2]
    have hden_lt : 1 - a * t < 1 / (N : ℝ) := by linarith [(div_lt_iff₀ hapos).mp ht.1]
    have hfrac : (N : ℝ) ≤ 1 + a / (1 - a * t) := by
      have h1 : (N : ℝ) ≤ 1 / (1 - a * t) :=
        (le_div_iff₀ hden_pos).mpr ((lt_div_iff₀' hNpos).mp hden_lt).le
      linarith [div_le_div_of_nonneg_right ha hden_pos.le]
    have hnorm : ‖1 + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ))‖ = |1 + a / (1 - a * t)| := by
      have : (1 : ℂ) + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ)) = ((1 + a / (1 - a * t) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    have hsq : (N : ℝ) ^ 2 ≤ ‖1 + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ))‖ ^ 2 := by
      rw [hnorm, sq_abs]; nlinarith [sq_nonneg ((1 + a / (1 - a * t)) - N)]
    rw [← eNorm_eq_nnNorm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsq
  have hint_ge : ENNReal.ofReal ((N : ℝ) / a) ≤ msFactorIntegral (a : ℂ) := by
    rw [msFactorIntegral_eq_lintegral_Ioo]
    calc ENNReal.ofReal ((N : ℝ) / a)
        = ENNReal.ofReal ((N : ℝ) ^ 2) * ENNReal.ofReal (hi - lo) := by
          have hdiff : hi - lo = 1 / ((N : ℝ) * a) := by
            simp only [hi, lo]; field_simp [hNpos.ne', hapos.ne']; ring
          rw [hdiff, ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1; field_simp [hNpos.ne', hapos.ne']
      _ = ENNReal.ofReal ((N : ℝ) ^ 2) * volume (Set.Ioo lo hi) := by rw [Real.volume_Ioo]
      _ = ∫⁻ _ in Set.Ioo lo hi, ENNReal.ofReal ((N : ℝ) ^ 2) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ t in Set.Ioo lo hi, (‖1 + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ))‖₊ : ℝ≥0∞) ^ 2 :=
          setLIntegral_mono' measurableSet_Ioo hlower
      _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, (‖1 + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ))‖₊ : ℝ≥0∞) ^ 2 :=
          lintegral_mono_set hsub
  have hreal : (N : ℝ) / a ≤ (msFactorIntegral (a : ℂ)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hint_ge
  linarith [(div_le_iff₀ hapos).mp hreal]

private lemma ge_one_of_re_nonneg_im_pos {z : ℂ} (hre : 0 ≤ z.re) (him : 0 < z.im) :
    1 ≤ msFactorReal z := by
  have hz : z.im ≠ 0 ∨ z.re < 1 := Or.inl him.ne'
  have hint : IntervalIntegrable (fun t : ℝ ↦ ‖1 + z / (1 - z * (t : ℂ))‖ ^ 2) volume 0 1 :=
    (continuousOn_msFactorRealIntegrand hz).intervalIntegrable_of_Icc zero_le_one
  have hsub : msFactorReal z =
      ∫ t in (0 : ℝ)..1, ‖1 + z / (1 - z * ((1 - t : ℝ) : ℂ))‖ ^ 2 := by
    rw [msFactorReal_def]
    have h := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ ‖1 + z / (1 - z * (t : ℂ))‖ ^ 2) (a := 0) (b := 1) 1
    simpa using h.symm
  have havg : msFactorReal z = ∫ t in (0 : ℝ)..1,
      (1 / 2 : ℝ) * (‖1 + z / (1 - z * (t : ℂ))‖ ^ 2 +
        ‖1 + z / (1 - z * ((1 - t : ℝ) : ℂ))‖ ^ 2) := by
    have h1 : msFactorReal z + msFactorReal z = ∫ t in (0 : ℝ)..1,
        (‖1 + z / (1 - z * (t : ℂ))‖ ^ 2 + ‖1 + z / (1 - z * ((1 - t : ℝ) : ℂ))‖ ^ 2) := by
      conv_lhs => lhs; rw [msFactorReal_def]
      conv_lhs => rhs; rw [hsub]
      rw [← intervalIntegral.integral_add hint]
      simpa using hint.comp_sub_left 1 |>.symm
    have h2 : msFactorReal z = (1 / 2 : ℝ) * (msFactorReal z + msFactorReal z) := by ring
    rw [h2, h1, ← intervalIntegral.integral_const_mul]
  rw [havg]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℝ) ≤
      (1 / 2 : ℝ) * (‖1 + z / (1 - z * (t : ℂ))‖ ^ 2 +
        ‖1 + z / (1 - z * ((1 - t : ℝ) : ℂ))‖ ^ 2) := by
    intro t ht
    have hd1 : 1 - z * (t : ℂ) ≠ 0 := one_sub_mul_ofReal_ne_zero hz ht
    have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd2 : 1 - z * ((1 - t : ℝ) : ℂ) ≠ 0 := one_sub_mul_ofReal_ne_zero hz h1t
    have hamgm : ‖1 + z / (1 - z * (t : ℂ))‖ * ‖1 + z / (1 - z * ((1 - t : ℝ) : ℂ))‖ ≤
        (1 / 2 : ℝ) * (‖1 + z / (1 - z * (t : ℂ))‖ ^ 2 +
          ‖1 + z / (1 - z * ((1 - t : ℝ) : ℂ))‖ ^ 2) := by
      linarith [two_mul_le_add_sq ‖1 + z / (1 - z * (t : ℂ))‖
        ‖1 + z / (1 - z * ((1 - t : ℝ) : ℂ))‖]
    have hrew1 : 1 + z / (1 - z * (t : ℂ)) = (1 - (z * (t : ℂ) - z)) / (1 - z * (t : ℂ)) := by
      rw [one_add_div hd1]; congr 1; ring
    have hden : 1 - z * ((1 - t : ℝ) : ℂ) = 1 - (z - z * (t : ℂ)) := by push_cast; ring
    have hd2' : 1 - (z - z * (t : ℂ)) ≠ 0 := hden ▸ hd2
    have hrew2 : 1 + z / (1 - z * ((1 - t : ℝ) : ℂ)) =
        (1 + z * (t : ℂ)) / (1 - (z - z * (t : ℂ))) := by
      rw [hden, one_add_div hd2']; congr 1; ring
    have hnorm_diff_sq : ∀ w : ℂ, 0 ≤ w.re → ‖1 - w‖ ≤ ‖1 + w‖ := fun w hw ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.one_re,
        Complex.sub_im, Complex.add_im, Complex.one_im]
      nlinarith
    have hge1 : ‖1 - (z - z * (t : ℂ))‖ ≤ ‖1 - (z * (t : ℂ) - z)‖ := by
      have hpos : 0 ≤ (z - z * (t : ℂ)).re := by
        have : z - z * (t : ℂ) = ((1 - t : ℝ) : ℂ) * z := by push_cast; ring
        rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        nlinarith [ht.2]
      rw [show 1 - (z * (t : ℂ) - z) = 1 + (z - z * (t : ℂ)) by ring]
      exact hnorm_diff_sq _ hpos
    have hge2 : ‖1 - z * (t : ℂ)‖ ≤ ‖1 + z * (t : ℂ)‖ := by
      have hpos : 0 ≤ (z * (t : ℂ)).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; nlinarith [ht.1]
      exact hnorm_diff_sq _ hpos
    have hprod_ge : 1 ≤
        ‖1 + z / (1 - z * (t : ℂ))‖ * ‖1 + z / (1 - z * ((1 - t : ℝ) : ℂ))‖ := by
      rw [hrew1, hrew2, norm_div, norm_div]
      have hd1p : 0 < ‖1 - z * (t : ℂ)‖ := norm_pos_iff.mpr hd1
      have hd2p : 0 < ‖1 - (z - z * (t : ℂ))‖ := norm_pos_iff.mpr hd2'
      rw [div_mul_div_comm, one_le_div (mul_pos hd1p hd2p)]
      calc ‖1 - z * (t : ℂ)‖ * ‖1 - (z - z * (t : ℂ))‖
          ≤ ‖1 + z * (t : ℂ)‖ * ‖1 - (z * (t : ℂ) - z)‖ :=
            mul_le_mul hge2 hge1 (norm_nonneg _) (norm_nonneg _)
        _ = ‖1 - (z * (t : ℂ) - z)‖ * ‖1 + z * (t : ℂ)‖ := mul_comm _ _
    exact hprod_ge.trans hamgm
  have hint_avg : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) *
      (‖1 + z / (1 - z * (t : ℂ))‖ ^ 2 +
        ‖1 + z / (1 - z * ((1 - t : ℝ) : ℂ))‖ ^ 2)) volume 0 1 :=
    (hint.add (by simpa using hint.comp_sub_left 1 |>.symm)).const_mul (1 / 2)
  simpa using intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_avg hpt

/-- The mean-square stability region `ℛ_{MS}` is contained in the open left half-plane `ℂ_-`. -/
theorem regionMS_subset_leftHalfPlane (hτ : IsUniformIID μ τ) :
    regionMS μ τ ⊆ leftHalfPlane := by
  intro z hz
  by_contra hnot
  rw [mem_leftHalfPlane_iff, not_lt] at hnot
  suffices hge : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → w ∉ regionMS μ τ by
    rcases le_total 0 z.im with him | him
    · exact hge z hnot him hz
    · exact hge (star z) (by simpa using hnot) (by simpa using him) ((regionMS_conj hτ z).mpr hz)
  intro w hre him hw
  rcases eq_or_lt_of_le him with him0 | him_pos
  · have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him0.symm
    rcases lt_or_ge w.re 1 with _ | hge1
    · rw [hw_eq, mem_regionMS_iff_msFactorIntegral_lt_one hτ] at hw
      have h1 : (1 : ℝ≥0∞) ≤ msFactorIntegral (w.re : ℂ) := by
        rw [msFactorIntegral_def]
        calc (1 : ℝ≥0∞)
            = ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂(TauCeti.Probability.uniformMeasure 0 1) := by simp
          _ ≤ ∫⁻ t : ℝ, (‖1 + (w.re : ℂ) / (1 - (w.re : ℂ) * (t : ℂ))‖₊ : ℝ≥0∞) ^ 2
                ∂(TauCeti.Probability.uniformMeasure 0 1) := by
              refine lintegral_mono_ae ?_
              filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with t ht
              have hden : 0 < 1 - w.re * t := by nlinarith [ht.1, ht.2]
              have hle : 1 ≤ 1 + w.re / (1 - w.re * t) := by linarith [div_nonneg hre hden.le]
              have hnorm : 1 ≤ ‖1 + (w.re : ℂ) / (1 - (w.re : ℂ) * (t : ℂ))‖ := by
                have hcast : (1 : ℂ) + (w.re : ℂ) / (1 - (w.re : ℂ) * (t : ℂ)) =
                    ((1 + w.re / (1 - w.re * t) : ℝ) : ℂ) := by push_cast; rfl
                rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
                exact hle
              have hcoe : (1 : ℝ≥0∞) ≤
                  (‖1 + (w.re : ℂ) / (1 - (w.re : ℂ) * (t : ℂ))‖₊ : ℝ≥0∞) := by
                rw [← eNorm_eq_nnNorm, ← ofReal_norm, ← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal hnorm
              simpa using one_le_pow₀ hcoe
      exact not_lt_of_ge h1 hw
    · rw [hw_eq, mem_regionMS_iff_msFactorIntegral_lt_one hτ,
        msFactorIntegral_eq_top_of_real_ge_one hge1] at hw
      exact not_lt_of_ge le_top hw
  · rw [mem_regionMS_iff_msFactorReal_lt_one hτ (Or.inl him_pos.ne')] at hw
    exact not_lt_of_ge (ge_one_of_re_nonneg_im_pos hre him_pos) hw

private lemma sq_integral_le_integral_sq_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  let c : ℝ := ∫ t in (0 : ℝ)..1, f t
  have hi1 : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun t ↦ f t ^ 2) volume 0 1 :=
    (hf.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hexp : (fun t : ℝ ↦ (f t - c) ^ 2) = fun t ↦ (f t ^ 2 - 2 * c * f t) + c ^ 2 := by
    ext t; ring
  rw [hexp, intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * c)))
      intervalIntegrable_const,
    intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * c)),
    intervalIntegral.integral_const_mul] at hnonneg
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hnonneg
  change 0 ≤ (∫ t in (0 : ℝ)..1, f t ^ 2) - 2 * c * c + c ^ 2 at hnonneg
  linarith

private lemma re_integral_one_sub_inv {z : ℂ} (hz : z.re < 0) :
    (1 + z * ∫ t in (0 : ℝ)..1, (1 - z * (t : ℂ))⁻¹).re =
      1 - (1 / 2 : ℝ) * Real.log (1 - 2 * z.re + ‖z‖ ^ 2) := by
  have hcont_den : ContinuousOn (fun t : ℝ ↦ 1 - z * (t : ℂ)) (Set.Icc 0 1) :=
    (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - z * (t : ℂ) ≠ 0 :=
    fun t ht ↦ one_sub_mul_ofReal_ne_zero (Or.inr (by linarith)) ht
  have hint_mul : IntervalIntegrable (fun t : ℝ ↦ z * (1 - z * (t : ℂ))⁻¹) volume 0 1 :=
    ((hcont_den.inv₀ hne).intervalIntegrable_of_Icc zero_le_one).const_mul z
  have hre_comm : (z * ∫ t in (0 : ℝ)..1, (1 - z * (t : ℂ))⁻¹).re =
      ∫ t in (0 : ℝ)..1, (z * (1 - z * (t : ℂ))⁻¹).re := by
    rw [← intervalIntegral.integral_const_mul]
    exact (Complex.reCLM.intervalIntegral_comp_comm hint_mul).symm
  let q : ℝ → ℝ := fun t ↦ 1 - 2 * z.re * t + ‖z‖ ^ 2 * t ^ 2
  have hq_eq : ∀ t : ℝ, q t = ‖1 - z * (t : ℂ)‖ ^ 2 := fun t ↦ by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [q, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      ← Complex.normSq_eq_norm_sq]
    ring
  have hq_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < q t := fun t ht ↦ by
    rw [hq_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr (hne t ht))
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (z * (1 - z * (t : ℂ))⁻¹).re = (z.re - ‖z‖ ^ 2 * t) / q t := fun t _ ↦ by
    have hinv_re : (z * (1 - z * (t : ℂ))⁻¹).re =
        (z * (starRingEnd ℂ) (1 - z * (t : ℂ))).re / q t := by
      rw [Complex.inv_def, ← mul_assoc, div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.normSq_eq_norm_sq, hq_eq]
    rw [hinv_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (q s))
        ((z.re - ‖z‖ ^ 2 * t) / q t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hqt : HasDerivAt q (-2 * z.re + 2 * ‖z‖ ^ 2 * t) t := by
      have h1 := (hasDerivAt_const t 1).sub ((hasDerivAt_id' t).const_mul (2 * z.re))
      have h2 := (hasDerivAt_pow 2 t).const_mul (‖z‖ ^ 2)
      refine (h1.add h2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    exact ((hqt.log (hq_pos t ht).ne').const_mul (-(1 / 2 : ℝ))).congr_deriv
      (by field_simp [(hq_pos t ht).ne']; ring)
  have hcongr : ∫ t in (0 : ℝ)..1, (z * (1 - z * (t : ℂ))⁻¹).re =
      ∫ t in (0 : ℝ)..1, (z.re - ‖z‖ ^ 2 * t) / q t :=
    intervalIntegral.integral_congr fun t ht ↦
      hpt t (by simpa [Set.uIcc_of_le zero_le_one] using ht)
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (z.re - ‖z‖ ^ 2 * t) / q t) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div
        (by fun_prop) fun t ht ↦ (hq_pos t ht).ne')
  rw [Complex.add_re, Complex.one_re, hre_comm, hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_rhs]
  simp only [q, mul_one, one_pow, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, add_zero,
    Real.log_one]
  ring

private lemma norm_lt_of_mem_regionMS (hτ : IsUniformIID μ τ) {z : ℂ} (hz : z ∈ regionMS μ τ) :
    ‖z‖ < Real.sqrt (Real.exp 4 - 1) := by
  have hz_lhp : z.re < 0 := mem_leftHalfPlane_iff.mp (regionMS_subset_leftHalfPlane hτ hz)
  have hz_lt1 : msFactorReal z < 1 :=
    (mem_regionMS_iff_msFactorReal_lt_one hτ (Or.inr (by linarith))).mp hz
  by_contra hge
  have hge' : Real.sqrt (Real.exp 4 - 1) ≤ ‖z‖ := not_lt.mp hge
  have hden_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 - z * (t : ℂ) ≠ 0 :=
    fun t ht ↦ one_sub_mul_ofReal_ne_zero (Or.inr (by linarith)) ht
  have hcont_g : ContinuousOn (fun t : ℝ ↦ 1 + z / (1 - z * (t : ℂ))) (Set.Icc 0 1) :=
    continuousOn_const.add (continuousOn_const.div
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      hden_ne)
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun t : ℝ ↦ 1 + z / (1 - z * (t : ℂ))) zero_le_one
  have hsq1 : ‖∫ t in (0 : ℝ)..1, (1 + z / (1 - z * (t : ℂ)))‖ ^ 2 ≤
      (∫ t in (0 : ℝ)..1, ‖1 + z / (1 - z * (t : ℂ))‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hsq2 : (∫ t in (0 : ℝ)..1, ‖1 + z / (1 - z * (t : ℂ))‖) ^ 2 ≤ msFactorReal z :=
    sq_integral_le_integral_sq_of_continuousOn hcont_g.norm
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ z * (1 - z * (t : ℂ))⁻¹) volume 0 1 :=
    (((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn.inv₀
      hden_ne).const_mul z).intervalIntegrable_of_Icc zero_le_one
  have hsplit : (∫ t in (0 : ℝ)..1, (1 + z / (1 - z * (t : ℂ)))) =
      1 + z * ∫ t in (0 : ℝ)..1, (1 - z * (t : ℂ))⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_add intervalIntegrable_const hint2,
      intervalIntegral.integral_const_mul]
    simp
  have hre_le : |(1 + z * ∫ t in (0 : ℝ)..1, (1 - z * (t : ℂ))⁻¹).re| ^ 2 ≤
      ‖1 + z * ∫ t in (0 : ℝ)..1, (1 - z * (t : ℂ))⁻¹‖ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  rw [re_integral_one_sub_inv hz_lhp, sq_abs] at hre_le
  have hexp4 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hsq_z : Real.exp 4 - 1 ≤ ‖z‖ ^ 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ Real.exp 4 - 1 by linarith)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hge' 2
  have hlog : 4 < Real.log (1 - 2 * z.re + ‖z‖ ^ 2) := by
    rw [← Real.log_exp 4]
    exact Real.log_lt_log (by positivity) (by linarith)
  have hge_one : 1 < (1 - (1 / 2 : ℝ) * Real.log (1 - 2 * z.re + ‖z‖ ^ 2)) ^ 2 := by nlinarith
  have hms : 1 < msFactorReal z := calc
    (1 : ℝ) < (1 - (1 / 2 : ℝ) * Real.log (1 - 2 * z.re + ‖z‖ ^ 2)) ^ 2 := hge_one
    _ ≤ ‖1 + z * ∫ t in (0 : ℝ)..1, (1 - z * (t : ℂ))⁻¹‖ ^ 2 := hre_le
    _ = ‖∫ t in (0 : ℝ)..1, (1 + z / (1 - z * (t : ℂ)))‖ ^ 2 := by rw [← hsplit]
    _ ≤ (∫ t in (0 : ℝ)..1, ‖1 + z / (1 - z * (t : ℂ))‖) ^ 2 := hsq1
    _ ≤ msFactorReal z := hsq2
  linarith

/-- The mean-square stability region `ℛ_{MS}` is bounded in `ℂ`. -/
theorem isBounded_regionMS (hτ : IsUniformIID μ τ) :
    Bornology.IsBounded (regionMS μ τ) :=
  isBounded_iff_forall_norm_le.mpr
    ⟨Real.sqrt (Real.exp 4 - 1), fun _ hz ↦ (norm_lt_of_mem_regionMS hτ hz).le⟩

/-- The randomized implicit two-stage schemes `(S1)` and `(S2)` are not mean-square A-stable:
`¬ (ℂ_- ⊆ ℛ_{MS})`, whereas `ℛ_{ref} = ℂ_-`. -/
theorem not_leftHalfPlane_subset_regionMS (hτ : IsUniformIID μ τ) :
    ¬ (leftHalfPlane ⊆ regionMS μ τ) := by
  intro hsub
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (isBounded_regionMS hτ)
  let r : ℝ := max R 0 + 1
  have hr_mem : (-(r : ℂ)) ∈ leftHalfPlane := by
    rw [mem_leftHalfPlane_iff, Complex.neg_re, Complex.ofReal_re]
    linarith [le_max_right R 0]
  have hr_norm : ‖(-(r : ℂ))‖ ≤ R := hR _ (hsub hr_mem)
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hr_norm
  linarith [le_max_left R 0]

end PropertiesAndBounds

section FormulasAndOpenness

/-- Explicit real stability integral formula: for `a < 0`,
`∫₀¹ |1 + a / (1 - a t)|² dt = 1 + a² / (1 - a) - 2 log(1 - a)`. -/
theorem msFactor_real_formula {a : ℝ} (ha : a < 0) :
    ∫ t in (0 : ℝ)..1, ‖1 + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ))‖ ^ 2 =
      1 + a ^ 2 / (1 - a) - 2 * Real.log (1 - a) := by
  have hden : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - a * t := fun t ht ↦ by nlinarith [ht.1]
  have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ‖1 + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ))‖ ^ 2 = (1 + a / (1 - a * t)) ^ 2 := fun t _ ↦ by
    have hcast : (1 : ℂ) + (a : ℂ) / (1 - (a : ℂ) * (t : ℂ)) =
        ((1 + a / (1 - a * t) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s - 2 * Real.log (1 - a * s) + a / (1 - a * s))
        ((1 + a / (1 - a * t)) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hdt : HasDerivAt (fun s : ℝ ↦ 1 - a * s) (-a) t :=
      ((hasDerivAt_const t 1).sub ((hasDerivAt_id' t).const_mul a)).congr_deriv (by ring)
    have hne : 1 - a * t ≠ 0 := (hden t ht).ne'
    have h1 := (hasDerivAt_id' t).sub ((hdt.log hne).const_mul 2)
    have h2 := (hasDerivAt_const t a).div hdt hne
    exact (h1.add h2).congr_deriv (by field_simp [hne]; ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 + a / (1 - a * t)) ^ 2) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      ((continuousOn_const.add (continuousOn_const.div (by fun_prop)
        fun t ht ↦ (hden t ht).ne')).pow 2)
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_one, mul_zero, sub_zero, Real.log_one, div_one]
  field_simp [show 1 - a ≠ 0 by linarith]
  ring

/-- Explicit closed form for `∫₀¹ |1 + z / (1 - z t)|² dt` when `z = a + b i`, `a < 0`,
`b ≠ 0`. -/
theorem msFactor_complex_formula {a b : ℝ} (ha : a < 0) (hb : b ≠ 0) :
    let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
    ∫ t in (0 : ℝ)..1, ‖1 + z / (1 - z * (t : ℂ))‖ ^ 2 =
      1 - Real.log (1 - 2 * a + a ^ 2 + b ^ 2) +
        (a ^ 2 + b ^ 2) / |b| * Real.arctan (|b| / (1 - a)) := by
  intro z
  let r2 : ℝ := a ^ 2 + b ^ 2
  have hr2_pos : 0 < r2 := by positivity
  have hb_abs_pos : 0 < |b| := abs_pos.mpr hb
  let q : ℝ → ℝ := fun t ↦ 1 - 2 * a * t + r2 * t ^ 2
  have hq_eq : ∀ t : ℝ, q t = ‖1 - z * (t : ℂ)‖ ^ 2 := fun t ↦ by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [q, r2, z, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im]
    ring
  have hq_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < q t := fun t ht ↦ by
    have : 0 < 1 - a * t := by nlinarith [ht.1]
    have hquad : q t = (1 - a * t) ^ 2 + (b * t) ^ 2 := by simp only [q, r2]; ring
    rw [hquad]; positivity
  have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ‖1 + z / (1 - z * (t : ℂ))‖ ^ 2 = 1 + (2 * a + r2 * (1 - 2 * t)) / q t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hq0 : q t ≠ 0 := (hq_pos t ht).ne'
    have hden : 1 - z * (t : ℂ) ≠ 0 := fun h ↦ by
      have h0 : ‖1 - z * (t : ℂ)‖ ^ 2 = 0 := by simp [h]
      rw [← hq_eq t] at h0; exact hq0 h0
    have h1 : 1 + z / (1 - z * (t : ℂ)) = (1 - z * (t : ℂ) + z) / (1 - z * (t : ℂ)) := by
      field_simp [hden]
    rw [h1, norm_div, div_pow, ← hq_eq t, ← Complex.normSq_eq_norm_sq]
    have hnum : Complex.normSq (1 - z * (t : ℂ) + z) = q t + (2 * a + r2 * (1 - 2 * t)) := by
      simp only [q, r2, z, Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
      ring
    rw [hnum]; field_simp [hq0]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦
          s - Real.log (q s) + (r2 / |b|) * Real.arctan ((r2 * s - a) / |b|))
        (1 + (2 * a + r2 * (1 - 2 * t)) / q t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hqt : HasDerivAt q (-2 * a + 2 * r2 * t) t := by
      have h1 := (hasDerivAt_const t 1).sub ((hasDerivAt_id' t).const_mul (2 * a))
      have h2 := (hasDerivAt_pow 2 t).const_mul r2
      refine (h1.add h2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have harg : HasDerivAt (fun s : ℝ ↦ (r2 * s - a) / |b|) (r2 / |b|) t :=
      ((((hasDerivAt_id' t).const_mul r2).sub
        (hasDerivAt_const t a)).div_const |b|).congr_deriv (by ring)
    have harctan : HasDerivAt (fun s : ℝ ↦ (r2 / |b|) * Real.arctan ((r2 * s - a) / |b|))
        ((r2 / |b|) * ((1 + ((r2 * t - a) / |b|) ^ 2)⁻¹ * (r2 / |b|))) t :=
      ((Real.hasDerivAt_arctan' ((r2 * t - a) / |b|)).comp t harg).const_mul (r2 / |b|)
    have hinv : (r2 / |b|) * ((1 + ((r2 * t - a) / |b|) ^ 2)⁻¹ * (r2 / |b|)) = r2 / q t := by
      have hquad_id : |b| ^ 2 + (r2 * t - a) ^ 2 = r2 * q t := by
        simp only [sq_abs, q, r2]; ring
      have hden_eq : |b| ^ 2 * (1 + ((r2 * t - a) / |b|) ^ 2) = r2 * q t := by
        rw [mul_add, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hb_abs_pos.ne')]
        exact hquad_id
      have hpos_den : 0 < 1 + ((r2 * t - a) / |b|) ^ 2 := by positivity
      calc (r2 / |b|) * ((1 + ((r2 * t - a) / |b|) ^ 2)⁻¹ * (r2 / |b|))
          = r2 ^ 2 / (|b| ^ 2 * (1 + ((r2 * t - a) / |b|) ^ 2)) := by
            field_simp [hb_abs_pos.ne', hpos_den.ne']
        _ = r2 ^ 2 / (r2 * q t) := by rw [hden_eq]
        _ = r2 / q t := by field_simp [hr2_pos.ne', (hq_pos t ht).ne']
    rw [hinv] at harctan
    exact (((hasDerivAt_id' t).sub (hqt.log (hq_pos t ht).ne')).add harctan).congr_deriv
      (by field_simp [(hq_pos t ht).ne']; ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 + (2 * a + r2 * (1 - 2 * t)) / q t) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      (continuousOn_const.add ((continuousOn_const.add (continuousOn_const.mul
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))).div
        (by fun_prop) fun t ht ↦ (hq_pos t ht).ne'))
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hq0 : q 0 = 1 := by simp [q]
  have hq1 : q 1 = 1 - 2 * a + r2 := by simp [q]
  have harc : Real.arctan ((r2 - a) / |b|) - Real.arctan (-a / |b|) =
      Real.arctan (|b| / (1 - a)) := by
    have hxy : ((r2 - a) / |b|) * (a / |b|) < 1 := by
      have hneg : ((r2 - a) / |b|) * (a / |b|) < 0 := mul_neg_of_pos_of_neg
        (div_pos (by linarith) hb_abs_pos) (div_neg_of_neg_of_pos ha hb_abs_pos)
      linarith
    rw [sub_eq_add_neg, ← Real.arctan_neg, neg_div, neg_neg, Real.arctan_add hxy]
    congr 1
    have hnum : (r2 - a) / |b| + a / |b| = r2 / |b| := by ring
    have hden : 1 - (r2 - a) / |b| * (a / |b|) = r2 * (1 - a) / |b| ^ 2 := by
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      field_simp [hb_abs_pos.ne']
      simp only [r2]; rw [hb2]; ring
    rw [hnum, hden]
    have h1a : 1 - a ≠ 0 := by linarith
    field_simp [hb_abs_pos.ne', hr2_pos.ne', h1a]
  simp only [hq0, hq1, Real.log_one, sub_zero, zero_sub, mul_one, mul_zero, zero_add]
  have hrew : 1 - Real.log (1 - 2 * a + r2) + r2 / |b| * Real.arctan ((r2 - a) / |b|) -
      r2 / |b| * Real.arctan (-a / |b|) =
      1 - Real.log (1 - 2 * a + r2) +
        r2 / |b| * (Real.arctan ((r2 - a) / |b|) - Real.arctan (-a / |b|)) := by ring
  rw [hrew, harc]
  simp only [r2, add_assoc]

/-- `msFactorReal` is continuous on `ℂ_-`. -/
theorem continuousOn_leftHalfPlane_msFactorReal :
    ContinuousOn msFactorReal leftHalfPlane := by
  intro z₀ hz₀
  rw [mem_leftHalfPlane_iff] at hz₀
  refine ContinuousAt.continuousWithinAt ?_
  let r : ℝ := -z₀.re / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let bound : ℝ → ℝ := fun _ ↦ (1 + ‖z₀‖ + r) ^ 2
  have hball : Metric.ball z₀ r ∈ nhds z₀ := Metric.ball_mem_nhds z₀ hr
  have hball_re : ∀ z ∈ Metric.ball z₀ r, z.re < 0 := fun z hz ↦ by
    have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have hlt : ‖z - z₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
    dsimp [r] at hlt
    linarith [(abs_le.mp hre).2]
  have hF_meas : ∀ᶠ z in nhds z₀,
      AEStronglyMeasurable (fun t : ℝ ↦ ‖1 + z / (1 - z * (t : ℂ))‖ ^ 2)
        (volume.restrict (Ι (0 : ℝ) 1)) := by
    refine Filter.Eventually.mono hball fun z hz ↦ ?_
    have hcont := continuousOn_msFactorRealIntegrand (z := z)
      (Or.inr (by linarith [hball_re z hz]))
    have hsub : Ι (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self
    exact (hcont.mono hsub).aestronglyMeasurable (μ := volume) measurableSet_uIoc
  have h_bound : ∀ᶠ z in nhds z₀, ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ‖‖1 + z / (1 - z * (t : ℂ))‖ ^ 2‖ ≤ bound t := by
    refine Filter.Eventually.mono hball fun z hz ↦ Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hzre : z.re < 0 := hball_re z hz
    have hden_ge : 1 ≤ ‖1 - z * (t : ℂ)‖ := by
      have hre1 : 1 ≤ (1 - z * (t : ℂ)).re := by
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        nlinarith [ht.1]
      exact hre1.trans (Complex.re_le_norm _)
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + r := by
      have hdist : ‖z - z₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + r := by linarith
    have hdiv_le : ‖z / (1 - z * (t : ℂ))‖ ≤ ‖z₀‖ + r := by
      rw [norm_div]; exact (div_le_self (norm_nonneg z) hden_ge).trans hz_norm
    have htri : ‖1 + z / (1 - z * (t : ℂ))‖ ≤ 1 + ‖z₀‖ + r := by
      calc ‖1 + z / (1 - z * (t : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖z / (1 - z * (t : ℂ))‖ := norm_add_le _ _
        _ ≤ 1 + ‖z₀‖ + r := by rw [norm_one]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h_cont : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      ContinuousAt (fun z : ℂ ↦ ‖1 + z / (1 - z * (t : ℂ))‖ ^ 2) z₀ := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hden : 1 - z₀ * (t : ℂ) ≠ 0 :=
      one_sub_mul_ofReal_ne_zero (Or.inr (by linarith)) ⟨ht.1.le, ht.2⟩
    have hsub : ContinuousAt (fun z : ℂ ↦ 1 - z * (t : ℂ)) z₀ :=
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt
    exact (((continuousAt_const.add (continuousAt_id.div hsub hden)).norm).pow 2)
  exact intervalIntegral.continuousAt_of_dominated_interval hF_meas h_bound
    intervalIntegrable_const h_cont

/-- The mean-square stability region `ℛ_{MS}` is an open subset of `ℂ`. -/
theorem isOpen_regionMS {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {τ : ℕ → Ω → ℝ} (hτ : IsUniformIID μ τ) : IsOpen (regionMS μ τ) := by
  have heq : regionMS μ τ = leftHalfPlane ∩ msFactorReal ⁻¹' Set.Iio 1 := by
    ext z
    constructor
    · intro hz
      have hlhp : z ∈ leftHalfPlane := regionMS_subset_leftHalfPlane hτ hz
      exact ⟨hlhp, (mem_regionMS_iff_msFactorReal_lt_one hτ
        (Or.inr (by linarith [mem_leftHalfPlane_iff.mp hlhp]))).mp hz⟩
    · rintro ⟨hlhp, hlt⟩
      exact (mem_regionMS_iff_msFactorReal_lt_one hτ
        (Or.inr (by linarith [mem_leftHalfPlane_iff.mp hlhp]))).mpr hlt
  have hlhp_open : IsOpen leftHalfPlane := by
    simpa only [leftHalfPlane_def] using isOpen_lt Complex.continuous_re continuous_const
  rw [heq]
  exact continuousOn_leftHalfPlane_msFactorReal.isOpen_inter_preimage hlhp_open isOpen_Iio

end FormulasAndOpenness

end Papers.arxiv_2404_19059
