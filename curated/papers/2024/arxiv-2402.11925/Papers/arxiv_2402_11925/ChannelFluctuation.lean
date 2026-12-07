module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujin Kook, Won-Yong Shin, Seong-Lyun Kim,
   Seung-Woo Ko, "Energy-Efficient Edge Learning via Joint Data Deepening-and-Prefetching",
   arXiv:2402.11925 (v1), https://arxiv.org/abs/2402.11925. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_11925.PrefetchingOpt
public import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Wireless Channel Fluctuation and Unit-Mean Gamma Fading Analysis

This module formalizes the stochastic channel-fluctuation properties and unit-mean Gamma fading
analysis of `arXiv:2402.11925v1` (channel-capacity vs. energy-consumption remark,
`subsubsec:setting_offloading`, and `subsec:effec_of_channel`):

1. **Inverse-channel Jensen lower bound and spread monotonicity**: for any almost-everywhere
   positive channel probability law `μh` with integrable `h` and `h⁻¹`,
   `(∫ h, h ∂μh)⁻¹ ≤ invChannelMean μh` (`1 ≤ (∫ h, h ∂μh) * invChannelMean μh`), achieved with
   equality on deterministic channels `Measure.dirac h₀`, while symmetric unit-mean two-point
   fading `twoPointUnitMeanChannel δ` (`δ ∈ [0, 1)`) exhibits exact `invChannelMean = (1 - δ²)⁻¹`
   strictly increasing with spread `δ` and proportionally scaling expected offloading energy.
2. **Unit-mean Gamma fading channel (`unitMeanGammaChannel β = gammaMeasure β β`)**: exact density
   matching `x^{β - 1} e^{-β x} / ((1 / β)^β Γ(β))` on `[0, ∞)` (`β > 0`), unit mean `𝔼[h] = 1`,
   exact variance `Var(h) = 1 / β` strictly decreasing on `(0, ∞)`, exact `h⁻¹`-integrability
   threshold `1 < β`, closed-form inverse-channel expectation
   `invChannelMean (unitMeanGammaChannel β) = β / (β - 1) > 1`, strict antitonicity in `β` on
   `(1, ∞)`, limits `β → ∞` (`→ 1`) and `β → 1⁺` (`→ +∞`), and simulation benchmark `β = 2`
   (`invChannelMean = 2`, `variance = 1 / 2`).

## Main declarations

- `Papers.«arxiv-2402.11925».inv_integral_le_invChannelMean`,
  `Papers.«arxiv-2402.11925».one_le_integral_mul_invChannelMean`,
  `Papers.«arxiv-2402.11925».invChannelMean_dirac`
- `Papers.«arxiv-2402.11925».twoPointUnitMeanChannel`,
  `Papers.«arxiv-2402.11925».invChannelMean_twoPointUnitMeanChannel`,
  `Papers.«arxiv-2402.11925».one_lt_invChannelMean_twoPointUnitMeanChannel`,
  `Papers.«arxiv-2402.11925».strictMonoOn_invChannelMean_twoPointUnitMeanChannel`
- `Papers.«arxiv-2402.11925».expected_offloadEnergy_eq_mul_invChannelMean`,
  `Papers.«arxiv-2402.11925».stochasticPrefetchObj_strictMono_nu`,
  `Papers.«arxiv-2402.11925».upperBoundPrefetchObj_strictMono_nu`
- `Papers.«arxiv-2402.11925».unitMeanGammaChannel`,
  `Papers.«arxiv-2402.11925».gammaPDFReal_unitMean_eq`,
  `Papers.«arxiv-2402.11925».integral_id_unitMeanGammaChannel`,
  `Papers.«arxiv-2402.11925».variance_id_unitMeanGammaChannel`,
  `Papers.«arxiv-2402.11925».integrable_inv_unitMeanGammaChannel_iff`,
  `Papers.«arxiv-2402.11925».not_integrable_inv_unitMeanGammaChannel`,
  `Papers.«arxiv-2402.11925».invChannelMean_unitMeanGammaChannel`,
  `Papers.«arxiv-2402.11925».strictAntiOn_invChannelMean_unitMeanGammaChannel`,
  `Papers.«arxiv-2402.11925».strictAntiOn_stochasticPrefetchObj_unitMeanGammaChannel`,
  `Papers.«arxiv-2402.11925».tendsto_invChannelMean_unitMeanGammaChannel_atTop`,
  `Papers.«arxiv-2402.11925».tendsto_invChannelMean_unitMeanGammaChannel_nhdsGT_one`,
  `Papers.«arxiv-2402.11925».invChannelMean_unitMeanGammaChannel_two`

## Source correspondence

- `arXiv:2402.11925v1`, channel-capacity vs. energy-consumption remark (`EQ : energy(n_k)`,
  `eq:E_jd2p`), `subsubsec:setting_offloading` (unit-mean Gamma channel PDF and `β = 2`
  parameterization), and `subsec:effec_of_channel` (`fig:shape_parameter`)

## Formalization notes

In `arXiv:2402.11925v1`, `subsec:effec_of_channel` states in prose that "the expected energy
consumption decreases when `β` decreases, which empirically confirms our discussion in Remark 6."
Under the unit-mean Gamma channel `f_h(x) = x^{β - 1} e^{-β x} / ((1 / β)^β Γ(β))` (`β > 1`),
`Var(h) = 1 / β` and `ν(β) = 𝔼[1 / h] = β / (β - 1)` (`invChannelMean_unitMeanGammaChannel`),
which is strictly *decreasing* in `β` on `(1, ∞)`
(`strictAntiOn_invChannelMean_unitMeanGammaChannel`): expected energy decreases as `β` *increases*
(less channel fluctuation) and increases toward `+∞` as `β` decreases toward `1⁺` (higher channel
fluctuation, matching Remark 6 and `fig:shape_parameter`).
-/

public section

namespace Papers.arxiv_2402_11925

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Inverse-Channel Jensen Inequality and Fluctuation Monotonicity -/

/-- Any almost-everywhere positive integrable channel gain `h` on a probability space has strictly
positive expected gain `0 < ∫ h, h ∂μh`. -/
theorem integral_id_pos_of_ae_pos {μh : Measure ℝ} [IsProbabilityMeasure μh]
    (hh : ∀ᵐ h ∂μh, 0 < h) (hid : Integrable id μh) :
    0 < ∫ h, h ∂μh := by
  rw [integral_pos_iff_support_of_nonneg_ae]
  · have hc : μh (Function.support fun h : ℝ ↦ h)ᶜ = 0 := ae_iff.mp <| by
      filter_upwards [hh] with h hpos using Function.mem_support.mpr hpos.ne'
    have huniv := measure_univ_le_add_compl (μ := μh) (s := Function.support fun h : ℝ ↦ h)
    rw [measure_univ, hc, add_zero] at huniv
    exact zero_lt_one.trans_le huniv
  · filter_upwards [hh] with h hpos using hpos.le
  · exact hid

/-- Inverse-channel Jensen inequality: for any probability measure `μh` supported on `(0, ∞)` with
integrable `h` and `h⁻¹`, the reciprocal mean `(∫ h, h ∂μh)⁻¹` never exceeds
`invChannelMean μh = ∫ h, h⁻¹ ∂μh`. -/
theorem inv_integral_le_invChannelMean {μh : Measure ℝ} [IsProbabilityMeasure μh]
    (hh : ∀ᵐ h ∂μh, 0 < h) (hid : Integrable id μh) (hinv : Integrable (fun h : ℝ ↦ h⁻¹) μh) :
    (∫ h, h ∂μh)⁻¹ ≤ invChannelMean μh := by
  let m : ℝ := ∫ h, h ∂μh
  have hm : 0 < m := integral_id_pos_of_ae_pos hh hid
  have hid' : Integrable (fun h : ℝ ↦ h) μh := hid
  have hae : (fun h : ℝ ↦ 2 / m - h / m ^ 2) ≤ᵐ[μh] fun h : ℝ ↦ h⁻¹ := by
    filter_upwards [hh] with h hpos
    have hdiff : 0 ≤ (h - m) ^ 2 / (h * m ^ 2) :=
      div_nonneg (sq_nonneg (h - m)) (mul_pos hpos (sq_pos_of_pos hm)).le
    have hid_alg : h⁻¹ - (2 / m - h / m ^ 2) = (h - m) ^ 2 / (h * m ^ 2) := by
      field_simp [hpos.ne', hm.ne']; ring
    linarith
  have hint_lhs : Integrable (fun h : ℝ ↦ 2 / m - h / m ^ 2) μh :=
    (integrable_const (2 / m)).sub (hid'.div_const (m ^ 2))
  have hle := integral_mono_ae hint_lhs hinv hae
  have hlhs : ∫ h : ℝ, (2 / m - h / m ^ 2) ∂μh = m⁻¹ := by
    rw [integral_sub (integrable_const (2 / m)) (hid'.div_const (m ^ 2)), integral_const,
      probReal_univ, one_smul, integral_div]
    change 2 / m - m / m ^ 2 = m⁻¹
    field_simp [hm.ne']; ring
  rw [hlhs, ← invChannelMean_def] at hle
  exact hle

/-- Multiplicative form of the inverse-channel Jensen bound:
`1 ≤ (∫ h, h ∂μh) * invChannelMean μh` for any positive integrable channel law `μh`. -/
theorem one_le_integral_mul_invChannelMean {μh : Measure ℝ} [IsProbabilityMeasure μh]
    (hh : ∀ᵐ h ∂μh, 0 < h) (hid : Integrable id μh) (hinv : Integrable (fun h : ℝ ↦ h⁻¹) μh) :
    1 ≤ (∫ h, h ∂μh) * invChannelMean μh := by
  have hm : 0 < ∫ h, h ∂μh := integral_id_pos_of_ae_pos hh hid
  calc (1 : ℝ) = (∫ h, h ∂μh) * (∫ h, h ∂μh)⁻¹ := (mul_inv_cancel₀ hm.ne').symm
    _ ≤ (∫ h, h ∂μh) * invChannelMean μh :=
        mul_le_mul_of_nonneg_left (inv_integral_le_invChannelMean hh hid hinv) hm.le

/-- On a deterministic channel `Measure.dirac h₀`, `invChannelMean` equals `h₀⁻¹` with zero
Jensen gap. -/
@[simp] theorem invChannelMean_dirac (h₀ : ℝ) :
    invChannelMean (Measure.dirac h₀) = h₀⁻¹ := by
  rw [invChannelMean_def, integral_dirac]

/-- Expected single-round offloading energy under random channel `μh` scales linearly with
`invChannelMean μh`. -/
theorem expected_offloadEnergy_eq_mul_invChannelMean (lam b t ℓ : ℝ) (μh : Measure ℝ) :
    ∫ h, offloadEnergy lam b t h ℓ ∂μh = (lam * b ^ ℓ / t ^ (ℓ - 1)) * invChannelMean μh := by
  have hfac : (fun h : ℝ ↦ offloadEnergy lam b t h ℓ) =
      fun h : ℝ ↦ (lam * b ^ ℓ / t ^ (ℓ - 1)) * h⁻¹ := by
    ext h; rw [offloadEnergy_def]; ring
  rw [hfac, integral_const_mul, ← invChannelMean_def]

/-- Two-stage stochastic prefetching objective `stochasticPrefetchObj` is strictly increasing in
the inverse-channel expectation `ν` whenever the remaining binomial moment is positive. -/
theorem stochasticPrefetchObj_strictMono_nu {lam α h τ t : ℝ} {ℓ s p : ℕ} {ρ : unitInterval}
    (hlam : 0 < lam) (hα : 0 < α) (ht : 0 < t)
    (hmom : 0 < ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ)) :
    StrictMono (fun ν ↦ stochasticPrefetchObj lam α h ν τ t ℓ s ρ p) := by
  intro ν₁ ν₂ hν
  dsimp only
  rw [stochasticPrefetchObj_def, stochasticPrefetchObj_def]
  have hcoef : 0 < lam * α ^ ℓ / t ^ (ℓ - 1) * ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ) :=
    mul_pos (div_pos (mul_pos hlam (pow_pos hα ℓ)) (pow_pos ht (ℓ - 1))) hmom
  have hdiff :
      (lam * (ν₂ * α ^ ℓ / t ^ (ℓ - 1)) * ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ)) -
        (lam * (ν₁ * α ^ ℓ / t ^ (ℓ - 1)) * ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ)) =
      (ν₂ - ν₁) * (lam * α ^ ℓ / t ^ (ℓ - 1) * ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ)) := by
    ring
  linarith [mul_pos (sub_pos.mpr hν) hcoef]

/-- Normalized continuous upper-bound prefetching objective `upperBoundPrefetchObj` is strictly
increasing in the inverse-channel expectation `ν` on `p ≤ s` (`0 < t`, `0 < ℓ`, `0 ≤ ρ`). -/
theorem upperBoundPrefetchObj_strictMono_nu {h τ t ℓ s ρ p : ℝ}
    (ht : 0 < t) (hℓ : 0 < ℓ) (hρ : 0 ≤ ρ) (hp : p ≤ s) :
    StrictMono (fun ν ↦ upperBoundPrefetchObj h ν τ t ℓ s ρ p) := by
  intro ν₁ ν₂ hν
  dsimp only
  rw [upperBoundPrefetchObj_def, upperBoundPrefetchObj_def]
  have hbase : 0 < (s - p) * ρ + ℓ / 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp) hρ) (half_pos hℓ)
  have hcoef : 0 < ((s - p) * ρ + ℓ / 2) ^ ℓ / t ^ (ℓ - 1) :=
    div_pos (Real.rpow_pos_of_pos hbase ℓ) (Real.rpow_pos_of_pos ht (ℓ - 1))
  have hdiff :
      ν₂ / t ^ (ℓ - 1) * ((s - p) * ρ + ℓ / 2) ^ ℓ -
        ν₁ / t ^ (ℓ - 1) * ((s - p) * ρ + ℓ / 2) ^ ℓ =
      (ν₂ - ν₁) * (((s - p) * ρ + ℓ / 2) ^ ℓ / t ^ (ℓ - 1)) := by
    ring
  linarith [mul_pos (sub_pos.mpr hν) hcoef]

/-- Symmetric two-point unit-mean channel law placing mass `1 / 2` at `1 - δ` and `1 / 2` at
`1 + δ` (`δ` controls channel spread at fixed mean `1`). -/
noncomputable def twoPointUnitMeanChannel (δ : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 - δ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 + δ)

theorem twoPointUnitMeanChannel_def (δ : ℝ) :
    twoPointUnitMeanChannel δ =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 - δ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 + δ) := by rfl

/-- `twoPointUnitMeanChannel δ` is a probability measure for every `δ : ℝ`. -/
theorem isProbabilityMeasure_twoPointUnitMeanChannel (δ : ℝ) :
    IsProbabilityMeasure (twoPointUnitMeanChannel δ) := by
  rw [twoPointUnitMeanChannel_def]
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- For `δ ∈ [0, 1)`, `twoPointUnitMeanChannel δ` is supported on strictly positive gains, has
integrable `h` and `h⁻¹`, mean `1`, variance `δ²`, and exact inverse-channel mean `(1 - δ²)⁻¹`. -/
theorem invChannelMean_twoPointUnitMeanChannel {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ᵐ h ∂twoPointUnitMeanChannel δ, 0 < h) ∧
      Integrable id (twoPointUnitMeanChannel δ) ∧
      Integrable (fun h : ℝ ↦ h⁻¹) (twoPointUnitMeanChannel δ) ∧
      (∫ h, h ∂twoPointUnitMeanChannel δ = 1) ∧
      ProbabilityTheory.variance id (twoPointUnitMeanChannel δ) = δ ^ 2 ∧
      invChannelMean (twoPointUnitMeanChannel δ) = 1 / (1 - δ ^ 2) := by
  have h1 : 0 < 1 - δ := sub_pos.mpr hδ1
  have h2 : 0 < 1 + δ := by linarith
  have hprod : 1 - δ ^ 2 ≠ 0 := by nlinarith
  have hhalf_ne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
  have hint_all (g : ℝ → ℝ) : Integrable g (twoPointUnitMeanChannel δ) := by
    rw [twoPointUnitMeanChannel_def]
    exact ((integrable_dirac (by simp)).smul_measure hhalf_ne).add_measure
      ((integrable_dirac (by simp)).smul_measure hhalf_ne)
  have hint_eval (g : ℝ → ℝ) :
      ∫ h, g h ∂twoPointUnitMeanChannel δ = (g (1 - δ) + g (1 + δ)) / 2 := by
    rw [twoPointUnitMeanChannel_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure hhalf_ne)
        ((integrable_dirac (by simp)).smul_measure hhalf_ne),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  have hae : ∀ᵐ h ∂twoPointUnitMeanChannel δ, 0 < h := by
    rw [twoPointUnitMeanChannel_def, ae_add_measure_iff]
    exact ⟨ae_iff.mpr (by simp [smul_apply, hδ1]), ae_iff.mpr (by simp [smul_apply, h2])⟩
  have hmean : ∫ h, h ∂twoPointUnitMeanChannel δ = 1 := by
    rw [hint_eval (fun h : ℝ ↦ h)]; ring
  have hvar : ProbabilityTheory.variance id (twoPointUnitMeanChannel δ) = δ ^ 2 := by
    rw [ProbabilityTheory.variance_eq_integral aemeasurable_id]
    have hm : (twoPointUnitMeanChannel δ)[id] = 1 := hmean
    rw [hm, hint_eval (fun h : ℝ ↦ (id h - 1) ^ 2)]
    dsimp only [id]; ring
  have hinv : invChannelMean (twoPointUnitMeanChannel δ) = 1 / (1 - δ ^ 2) := by
    rw [invChannelMean_def, hint_eval (fun h : ℝ ↦ h⁻¹)]
    field_simp [h1.ne', h2.ne', hprod]; ring
  exact ⟨hae, hint_all id, hint_all (fun h : ℝ ↦ h⁻¹), hmean, hvar, hinv⟩

/-- Strict inverse-channel Jensen inequality `1 < invChannelMean (twoPointUnitMeanChannel δ)` for
every non-degenerate spread `δ ∈ (0, 1)`. -/
theorem one_lt_invChannelMean_twoPointUnitMeanChannel {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 < invChannelMean (twoPointUnitMeanChannel δ) := by
  rw [(invChannelMean_twoPointUnitMeanChannel hδ0.le hδ1).2.2.2.2.2]
  have hpos : 0 < 1 - δ ^ 2 := by nlinarith
  rw [one_lt_div hpos]
  nlinarith [sq_pos_of_pos hδ0]

/-- Across symmetric unit-mean two-point channels `twoPointUnitMeanChannel δ` (`δ ∈ [0, 1)`),
`invChannelMean` strictly increases with channel spread `δ`. -/
theorem strictMonoOn_invChannelMean_twoPointUnitMeanChannel :
    StrictMonoOn (fun δ ↦ invChannelMean (twoPointUnitMeanChannel δ)) (Set.Ico 0 1) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  dsimp only
  rw [(invChannelMean_twoPointUnitMeanChannel hδ₁.1 hδ₁.2).2.2.2.2.2,
    (invChannelMean_twoPointUnitMeanChannel hδ₂.1 hδ₂.2).2.2.2.2.2]
  have hpos₂ : 0 < 1 - δ₂ ^ 2 := by nlinarith [hδ₂.1, hδ₂.2]
  have hsub : 1 - δ₂ ^ 2 < 1 - δ₁ ^ 2 := by nlinarith [hδ₁.1, hlt]
  exact div_lt_div_of_pos_left zero_lt_one hpos₂ hsub

/-! ### 2. Unit-Mean Gamma Fading Channel Model -/

/-- Unit-mean Gamma fading channel measure `Gamma(β, β)` with shape `β` and rate `β`. -/
noncomputable def unitMeanGammaChannel (β : ℝ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure β β

theorem unitMeanGammaChannel_def (β : ℝ) :
    unitMeanGammaChannel β = ProbabilityTheory.gammaMeasure β β := by rfl

/-- Density identity matching `f_h(x) = x^{β - 1} e^{-β x} / ((1 / β)^β Γ(β))` on `[0, ∞)` for
`β > 0`. -/
theorem gammaPDFReal_unitMean_eq {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    ProbabilityTheory.gammaPDFReal β β x =
      x ^ (β - 1) * Real.exp (-(β * x)) / ((1 / β) ^ β * Real.Gamma β) := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx, one_div, Real.inv_rpow hβ.le]
  have hpow : β ^ β ≠ 0 := (Real.rpow_pos_of_pos hβ β).ne'
  have hgam : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  field_simp [hpow, hgam]

/-- For `β > 0`, `unitMeanGammaChannel β` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_unitMeanGammaChannel {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (unitMeanGammaChannel β) := by
  rw [unitMeanGammaChannel_def]
  exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure hβ hβ

/-- Channel gains drawn from `unitMeanGammaChannel β` are almost everywhere strictly positive. -/
theorem ae_pos_unitMeanGammaChannel (β : ℝ) :
    ∀ᵐ x ∂unitMeanGammaChannel β, 0 < x := by
  rw [unitMeanGammaChannel_def]
  exact TauCeti.Probability.ae_pos_gammaMeasure β β

/-- Exact unit mean `𝔼[h] = 1` of `unitMeanGammaChannel β` for all `β > 0`. -/
theorem integral_id_unitMeanGammaChannel {β : ℝ} (hβ : 0 < β) :
    ∫ x, x ∂unitMeanGammaChannel β = 1 := by
  rw [unitMeanGammaChannel_def, TauCeti.Probability.integral_id_gammaMeasure hβ hβ,
    div_self hβ.ne']

/-- Exact variance `Var(h) = 1 / β` of `unitMeanGammaChannel β` for all `β > 0`. -/
theorem variance_id_unitMeanGammaChannel {β : ℝ} (hβ : 0 < β) :
    ProbabilityTheory.variance id (unitMeanGammaChannel β) = 1 / β := by
  rw [unitMeanGammaChannel_def, TauCeti.Probability.variance_id_gammaMeasure hβ hβ]
  field_simp [hβ.ne']

/-- The variance `1 / β` of `unitMeanGammaChannel β` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_variance_unitMeanGammaChannel :
    StrictAntiOn (fun β ↦ ProbabilityTheory.variance id (unitMeanGammaChannel β)) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  dsimp only
  rw [variance_id_unitMeanGammaChannel hβ₁, variance_id_unitMeanGammaChannel hβ₂]
  exact div_lt_div_of_pos_left zero_lt_one hβ₁ hlt

/-- Exact real-power integrability criterion `∫ x^q d(unitMeanGammaChannel β) < ∞ ↔ -β < q` for
`β > 0`. -/
theorem integrable_rpow_unitMeanGammaChannel_iff {β : ℝ} (hβ : 0 < β) (q : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ q) (unitMeanGammaChannel β) ↔ -β < q := by
  rw [unitMeanGammaChannel_def]
  exact TauCeti.Probability.integrable_rpow_gammaMeasure_iff hβ hβ q

/-- For `β > 0`, the inverse channel gain `x ↦ x⁻¹` is integrable under `unitMeanGammaChannel β`
if and only if `1 < β`. -/
theorem integrable_inv_unitMeanGammaChannel_iff {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ℝ ↦ x⁻¹) (unitMeanGammaChannel β) ↔ 1 < β := by
  rw [unitMeanGammaChannel_def]
  simpa using TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff hβ hβ 1

/-- For `0 < β ≤ 1`, the inverse channel gain `x ↦ x⁻¹` is not integrable under
`unitMeanGammaChannel β` (explaining the shape-parameter domain `β > 1` required for finite
expected offloading energy). -/
theorem not_integrable_inv_unitMeanGammaChannel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ¬ Integrable (fun x : ℝ ↦ x⁻¹) (unitMeanGammaChannel β) := by
  rw [integrable_inv_unitMeanGammaChannel_iff hβ0]
  exact not_lt.mpr hβ1

/-- Closed-form inverse-channel expectation `𝔼[1 / h] = β / (β - 1)` under
`unitMeanGammaChannel β` for `β > 1`. -/
theorem invChannelMean_unitMeanGammaChannel {β : ℝ} (hβ : 1 < β) :
    invChannelMean (unitMeanGammaChannel β) = β / (β - 1) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsub : 0 < β - 1 := sub_pos.mpr hβ
  have hint := TauCeti.Probability.integral_inv_pow_gammaMeasure (a := β) hβ0 1 (by simpa using hβ)
  simp only [pow_one, Nat.cast_one] at hint
  rw [invChannelMean_def, unitMeanGammaChannel_def, hint]
  have hgam : Real.Gamma β = (β - 1) * Real.Gamma (β - 1) := by
    calc Real.Gamma β = Real.Gamma ((β - 1) + 1) := by ring_nf
      _ = (β - 1) * Real.Gamma (β - 1) := Real.Gamma_add_one hsub.ne'
  have hgam_ne : Real.Gamma (β - 1) ≠ 0 := (Real.Gamma_pos_of_pos hsub).ne'
  rw [hgam]
  field_simp [hgam_ne, hsub.ne']

/-- Strict inverse-channel Jensen inequality `1 < invChannelMean (unitMeanGammaChannel β)` for all
`β > 1` (despite `𝔼[h] = 1`). -/
theorem one_lt_invChannelMean_unitMeanGammaChannel {β : ℝ} (hβ : 1 < β) :
    1 < invChannelMean (unitMeanGammaChannel β) := by
  rw [invChannelMean_unitMeanGammaChannel hβ, one_lt_div (sub_pos.mpr hβ)]
  linarith

/-- Strict antitonicity of `β ↦ invChannelMean (unitMeanGammaChannel β)` on `(1, ∞)`: smaller
shape `β` (larger channel variance `1 / β`) strictly increases `𝔼[1 / h] = β / (β - 1)`. -/
theorem strictAntiOn_invChannelMean_unitMeanGammaChannel :
    StrictAntiOn (fun β ↦ invChannelMean (unitMeanGammaChannel β)) (Set.Ioi 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  dsimp only
  rw [invChannelMean_unitMeanGammaChannel hβ₁, invChannelMean_unitMeanGammaChannel hβ₂]
  have h1 : 0 < β₁ - 1 := sub_pos.mpr hβ₁
  have h2 : 0 < β₂ - 1 := sub_pos.mpr hβ₂
  have hrew₁ : β₁ / (β₁ - 1) = 1 + 1 / (β₁ - 1) := by field_simp [h1.ne']; ring
  have hrew₂ : β₂ / (β₂ - 1) = 1 + 1 / (β₂ - 1) := by field_simp [h2.ne']; ring
  rw [hrew₁, hrew₂]
  linarith [div_lt_div_of_pos_left zero_lt_one h1 (sub_lt_sub_right hlt 1)]

/-- Under `unitMeanGammaChannel β` (`β > 1`), expected single-round offloading energy strictly
decreases as the Gamma shape parameter `β` increases (i.e., as channel fluctuation decreases). -/
theorem strictAntiOn_expected_offloadEnergy_unitMeanGammaChannel {lam b t ℓ : ℝ}
    (hlam : 0 < lam) (hb : 0 < b) (ht : 0 < t) :
    StrictAntiOn (fun β ↦ ∫ h, offloadEnergy lam b t h ℓ ∂unitMeanGammaChannel β) (Set.Ioi 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  dsimp only
  rw [expected_offloadEnergy_eq_mul_invChannelMean lam b t ℓ (unitMeanGammaChannel β₁),
    expected_offloadEnergy_eq_mul_invChannelMean lam b t ℓ (unitMeanGammaChannel β₂)]
  have hcoef : 0 < lam * b ^ ℓ / t ^ (ℓ - 1) :=
    div_pos (mul_pos hlam (Real.rpow_pos_of_pos hb ℓ)) (Real.rpow_pos_of_pos ht (ℓ - 1))
  exact mul_lt_mul_of_pos_left (strictAntiOn_invChannelMean_unitMeanGammaChannel hβ₁ hβ₂ hlt) hcoef

/-- Under `unitMeanGammaChannel β` (`β > 1`), the two-stage stochastic prefetching objective
strictly decreases as the Gamma shape parameter `β` increases whenever the remaining binomial
moment is positive. -/
theorem strictAntiOn_stochasticPrefetchObj_unitMeanGammaChannel
    {lam α h τ t : ℝ} {ℓ s p : ℕ} {ρ : unitInterval}
    (hlam : 0 < lam) (hα : 0 < α) (ht : 0 < t)
    (hmom : 0 < ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ)) :
    StrictAntiOn
      (fun β ↦ stochasticPrefetchObj lam α h
        (invChannelMean (unitMeanGammaChannel β)) τ t ℓ s ρ p)
      (Set.Ioi 1) := by
  exact (stochasticPrefetchObj_strictMono_nu hlam hα ht hmom).comp_strictAntiOn
    strictAntiOn_invChannelMean_unitMeanGammaChannel

/-- As `β → ∞` (vanishing channel variance `1 / β → 0`), `invChannelMean (unitMeanGammaChannel β)`
converges to the deterministic unit-gain baseline `1`. -/
theorem tendsto_invChannelMean_unitMeanGammaChannel_atTop :
    Tendsto (fun β ↦ invChannelMean (unitMeanGammaChannel β)) atTop (𝓝 1) := by
  have heq : (fun β : ℝ ↦ 1 + (β - 1)⁻¹) =ᶠ[atTop]
      fun β ↦ invChannelMean (unitMeanGammaChannel β) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with β hβ
    rw [invChannelMean_unitMeanGammaChannel hβ]
    have hsub : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
    field_simp [hsub]; ring
  have hsub_top : Tendsto (fun β : ℝ ↦ β - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  have hlim : Tendsto (fun β : ℝ ↦ 1 + (β - 1)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hsub_top)
  rw [add_zero] at hlim
  exact hlim.congr' heq

/-- As `β → 1⁺` (heavy lower-tail fading), `invChannelMean (unitMeanGammaChannel β)` diverges to
`+∞`. -/
theorem tendsto_invChannelMean_unitMeanGammaChannel_nhdsGT_one :
    Tendsto (fun β ↦ invChannelMean (unitMeanGammaChannel β)) (𝓝[>] 1) atTop := by
  have hsub : Tendsto (fun β : ℝ ↦ β - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousWithinAt (fun β : ℝ ↦ β - 1) (Set.Ioi 1) 1 :=
        (continuous_id.sub continuous_const).continuousWithinAt
      simpa [ContinuousWithinAt] using hcont
    · filter_upwards [self_mem_nhdsWithin] with β hβ using sub_pos.mpr hβ
  have hinv : Tendsto (fun β : ℝ ↦ (β - 1)⁻¹) (𝓝[>] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  refine tendsto_atTop_mono' _ ?_ hinv
  filter_upwards [self_mem_nhdsWithin] with β hβ
  rw [invChannelMean_unitMeanGammaChannel hβ, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (Set.mem_Ioi.mp hβ).le (sub_pos.mpr hβ).le

/-- Simulation-setting specialization (`β = 2`): `invChannelMean (unitMeanGammaChannel 2) = 2`. -/
@[simp] theorem invChannelMean_unitMeanGammaChannel_two :
    invChannelMean (unitMeanGammaChannel 2) = 2 := by
  rw [invChannelMean_unitMeanGammaChannel one_lt_two]; norm_num

/-- Simulation-setting specialization (`β = 2`):
`variance id (unitMeanGammaChannel 2) = 1 / 2`. -/
@[simp] theorem variance_id_unitMeanGammaChannel_two :
    ProbabilityTheory.variance id (unitMeanGammaChannel 2) = 1 / 2 := by
  rw [variance_id_unitMeanGammaChannel zero_lt_two]

end Papers.arxiv_2402_11925
