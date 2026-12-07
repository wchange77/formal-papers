module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Krikidis, Constantinos Psomas,
   "Estimation-Energy Tradeoff for Scalar Gauss-Markov Signals with Kalman Filtering",
   arXiv:2110.13458 (v1), https://arxiv.org/abs/2110.13458. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2110_13458.HpaLinearization
public import Papers.arxiv_2110_13458.StaticEnergy
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import PaperLib.Analysis.SpecialFunctions.MeijerG.BetaExpIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# High Power Amplifier Harvested Energy, Meijer G-Function, and Saturation Recovery

This module formalizes Section II-C (lines 185–206) of Ioannis Krikidis and Constantinos Psomas,
*"Estimation-Energy Tradeoff for Scalar Gauss-Markov Signals with Kalman Filtering"*
(`arXiv:2110.13458v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_13458.ricianScaleSq`, `Papers.arxiv_2110_13458.ricianEnvelopePdf`,
  `Papers.arxiv_2110_13458.hpaRicianSecondMoment`,
  `Papers.arxiv_2110_13458.hpaHarvestedEnergy`,
  `Papers.arxiv_2110_13458.hpaRayleighSecondMoment`,
  `Papers.arxiv_2110_13458.hpaTransformedIntegral`,
  `Papers.arxiv_2110_13458.meijerDelta`:
  Rician and Rayleigh envelope densities, HPA output second moments, harvested energy, transformed
  Rayleigh integral, and Meijer G-function lower parameter sequence $\Delta(\beta)$.
* `integral_complexGaussian_radial`, `integral_properComplexGaussian_radial`,
  `integral_complexGaussian_normSq_sspaTransfer_eq_hpaRicianSecondMoment`,
  `integral_properComplexGaussian_sspa_eq_hpaRicianSecondMoment`,
  `integral_complexGaussian_normSq_sspaTransfer_eq_hpaRayleighSecondMoment`,
  `integral_properComplexGaussian_sspa_eq_hpaRayleighSecondMoment` (in
  `Papers.arxiv_2110_13458`):
  Polar-coordinate reduction from circularly symmetric complex Gaussian laws (and canonical
  `TauCeti.Probability.properComplexGaussianMeasure`) to the Rician and Rayleigh envelope integrals.
* `Papers.arxiv_2110_13458.exp_eq_meijerG_neg`,
  `Papers.arxiv_2110_13458.hpaRayleighSecondMoment_eq_hpaTransformedIntegral`,
  `Papers.arxiv_2110_13458.hpaRayleighSecondMoment_eq_meijerG`,
  `Papers.arxiv_2110_13458.hpaRayleighSecondMoment_beta_one_eq_upperIncompleteGamma`:
  Exponential Meijer G-function identity, $z = x^{2\beta}$ substitution, genuine Mellin--Barnes
  Meijer G-function evaluation via `Complex.meijerG`, and the $\beta = 1$ upper incomplete Gamma
  form.
* `Papers.arxiv_2110_13458.ricianScaleSq_pos`, `Papers.arxiv_2110_13458.ricianEnvelopePdf_pos`,
  `Papers.arxiv_2110_13458.integrableOn_ricianEnvelopePdf`,
  `Papers.arxiv_2110_13458.integrableOn_sq_mul_ricianEnvelopePdf`,
  `Papers.arxiv_2110_13458.integral_ricianEnvelopePdf_eq_one`,
  `Papers.arxiv_2110_13458.integral_rician_second_moment`,
  `Papers.arxiv_2110_13458.integral_rician_second_moment_stationary`,
  `Papers.arxiv_2110_13458.integral_rayleigh_second_moment`,
  `Papers.arxiv_2110_13458.hpaRayleighSecondMoment_le_sigmaSq`,
  `Papers.arxiv_2110_13458.hpaRayleighSecondMoment_lt_sigmaSq`,
  `Papers.arxiv_2110_13458.hpaRayleighSecondMoment_stationary_le`,
  `Papers.arxiv_2110_13458.hpaRicianSecondMoment_le_linear`,
  `Papers.arxiv_2110_13458.hpaRicianSecondMoment_lt_linear`,
  `Papers.arxiv_2110_13458.hpaRicianSecondMoment_le_stateSecondMoment`,
  `Papers.arxiv_2110_13458.hpaRicianSecondMoment_lt_stateSecondMoment`,
  `Papers.arxiv_2110_13458.hpaHarvestedEnergy_le_staticHarvestedEnergy`,
  `Papers.arxiv_2110_13458.tendsto_hpaRayleighSecondMoment_Asat_atTop`,
  `Papers.arxiv_2110_13458.tendsto_hpaRicianSecondMoment_Asat_atTop`,
  `Papers.arxiv_2110_13458.tendsto_hpaRicianSecondMoment_stationary_Asat_atTop`:
  Exact Rician normalization and second moment matching the linear state second moment, strict
  HPA clipping degradation bounds for both finite-time Rician and asymptotic Rayleigh regimes, and
  large-$A_{\mathrm{sat}}$ linear recovery by dominated convergence.

## Source correspondence

* Section II-C (`krikidis_WCL2021-1706.tex`, lines 185–206):
  eq. (30) (lines 187–188), `` (eq. (31), lines 192–193), eq. (32) (lines
  197–198), `` (eq. (33), lines 202–203), and the degradation and
  large-$A_{\mathrm{sat}}$ recovery statements (line 205).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13458

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix Topology ENNReal

/-! ### Part 1: Rician & Rayleigh Envelope Densities and HPA Harvested Energy -/

/-- Non-stationary Rician scale variance $\nu^2 = a^{2n+2}\sigma_0^2 + \sigma^2(1 - a^{2n+2})$. -/
def ricianScaleSq (a σ0Sq σSq : ℝ) (n : ℕ) : ℝ :=
  a ^ (2 * n + 2) * σ0Sq + σSq * (1 - a ^ (2 * n + 2))

/-- Unfolding lemma for `ricianScaleSq`. -/
theorem ricianScaleSq_def (a σ0Sq σSq : ℝ) (n : ℕ) :
    ricianScaleSq a σ0Sq σSq n = a ^ (2 * n + 2) * σ0Sq + σSq * (1 - a ^ (2 * n + 2)) := by rfl

/-- Positivity of `ricianScaleSq` when $|a| < 1$, $\sigma_0^2 \ge 0$, and $\sigma^2 > 0$. -/
theorem ricianScaleSq_pos {a σ0Sq σSq : ℝ} (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq) (hσSq : 0 < σSq)
    (n : ℕ) : 0 < ricianScaleSq a σ0Sq σSq n := by
  unfold ricianScaleSq
  have hpow_nonneg : 0 ≤ a ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]; positivity
  have hpow_lt : a ^ (2 * n + 2) < 1 := by
    have h1 : |a| ^ (2 * n + 2) < 1 := pow_lt_one₀ (abs_nonneg a) ha (by omega)
    rwa [← abs_pow, abs_of_nonneg hpow_nonneg] at h1
  nlinarith

/-- Positivity of `ricianScaleSq` specialized to `stationaryStateVar a σuSq`. -/
theorem ricianScaleSq_stationary_pos {a σ0Sq σuSq : ℝ} (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq)
    (hσuSq : 0 < σuSq) (n : ℕ) :
    0 < ricianScaleSq a σ0Sq (stationaryStateVar a σuSq) n := by
  rw [stationaryStateVar_apply]
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg a) ha two_ne_zero
  exact ricianScaleSq_pos ha hσ0 (div_pos hσuSq (by linarith)) n

/-- Envelope probability density function of $|x(n)|$ under non-zero prior mean $\mu_0$. -/
def ricianEnvelopePdf (a μ0 σ0Sq σSq : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (2 * x / ricianScaleSq a σ0Sq σSq n) *
    Real.exp (-(x ^ 2 + a ^ (2 * n + 2) * μ0 ^ 2) / ricianScaleSq a σ0Sq σSq n) *
    Real.besselI 0 (2 * x * a ^ (n + 1) * μ0 / ricianScaleSq a σ0Sq σSq n)

/-- Unfolding lemma for `ricianEnvelopePdf`. -/
theorem ricianEnvelopePdf_def (a μ0 σ0Sq σSq : ℝ) (n : ℕ) (x : ℝ) :
    ricianEnvelopePdf a μ0 σ0Sq σSq n x =
      (2 * x / ricianScaleSq a σ0Sq σSq n) *
        Real.exp (-(x ^ 2 + a ^ (2 * n + 2) * μ0 ^ 2) / ricianScaleSq a σ0Sq σSq n) *
        Real.besselI 0 (2 * x * a ^ (n + 1) * μ0 / ricianScaleSq a σ0Sq σSq n) := by rfl

/-- Strict positivity of `ricianEnvelopePdf` for $x > 0$ and $\nu^2 > 0$. -/
theorem ricianEnvelopePdf_pos {a μ0 σ0Sq σSq : ℝ} {n : ℕ}
    (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) {x : ℝ} (hx : 0 < x) :
    0 < ricianEnvelopePdf a μ0 σ0Sq σSq n x := by
  unfold ricianEnvelopePdf
  exact mul_pos (mul_pos (div_pos (by linarith) hνSq) (Real.exp_pos _))
    (Real.besselI_zero_left_pos _)

/-- Nonnegativity of `ricianEnvelopePdf` for $x \ge 0$ and $\nu^2 > 0$. -/
theorem ricianEnvelopePdf_nonneg {a μ0 σ0Sq σSq : ℝ} {n : ℕ}
    (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ricianEnvelopePdf a μ0 σ0Sq σSq n x := by
  unfold ricianEnvelopePdf
  exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) hνSq.le) (Real.exp_pos _).le)
    (Real.besselI_zero_left_pos _).le

/-- Finite-time HPA output second moment under the Rician envelope distribution. -/
def hpaRicianSecondMoment (Asat β a μ0 σ0Sq σSq : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), (sspaAmAm Asat β x) ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x

/-- Unfolding lemma for `hpaRicianSecondMoment`. -/
theorem hpaRicianSecondMoment_def (Asat β a μ0 σ0Sq σSq : ℝ) (n : ℕ) :
    hpaRicianSecondMoment Asat β a μ0 σ0Sq σSq n =
      ∫ x in Ioi (0 : ℝ), (sspaAmAm Asat β x) ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x := by rfl

/-- Average harvested energy $\mathcal{E}(n) = \zeta (1 - \rho) |h|^2
\mathbb{E}\{|F_{\mathrm{HPA}}(x(n))|^2\}$ under SSPA nonlinearity. -/
def hpaHarvestedEnergy (ζ ρ hNormSq Asat β a μ0 σ0Sq σSq : ℝ) (n : ℕ) : ℝ :=
  ζ * (1 - ρ) * hNormSq * hpaRicianSecondMoment Asat β a μ0 σ0Sq σSq n

/-- Unfolding lemma for `hpaHarvestedEnergy`. -/
theorem hpaHarvestedEnergy_def (ζ ρ hNormSq Asat β a μ0 σ0Sq σSq : ℝ) (n : ℕ) :
    hpaHarvestedEnergy ζ ρ hNormSq Asat β a μ0 σ0Sq σSq n =
      ζ * (1 - ρ) * hNormSq * hpaRicianSecondMoment Asat β a μ0 σ0Sq σSq n := by rfl

/-- Asymptotic ($n \to \infty$) HPA output second moment under the stationary Rayleigh envelope
distribution with variance parameter $\sigma^2$. -/
def hpaRayleighSecondMoment (Asat β σSq : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ),
    (x ^ 2 / ((x / Asat) ^ (2 * β) + 1) ^ (1 / β)) * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq)

/-- Unfolding lemma for `hpaRayleighSecondMoment`. -/
theorem hpaRayleighSecondMoment_def (Asat β σSq : ℝ) :
    hpaRayleighSecondMoment Asat β σSq =
      ∫ x in Ioi (0 : ℝ),
        (x ^ 2 / ((x / Asat) ^ (2 * β) + 1) ^ (1 / β)) *
          (2 * x / σSq) * Real.exp (-x ^ 2 / σSq) := by rfl

/-- Transformed Rayleigh HPA output second moment obtained via $z = x^{2\beta}$. -/
def hpaTransformedIntegral (Asat β σSq : ℝ) : ℝ :=
  (Asat ^ 2 / (β * σSq)) *
    ∫ z in Ioi (0 : ℝ),
      (z ^ (2 / β - 1) / (z + Asat ^ (2 * β)) ^ (1 / β)) * Real.exp (-(z ^ (1 / β) / σSq))

/-- Unfolding lemma for `hpaTransformedIntegral`. -/
theorem hpaTransformedIntegral_def (Asat β σSq : ℝ) :
    hpaTransformedIntegral Asat β σSq =
      (Asat ^ 2 / (β * σSq)) *
        ∫ z in Ioi (0 : ℝ),
          (z ^ (2 / β - 1) / (z + Asat ^ (2 * β)) ^ (1 / β)) *
            Real.exp (-(z ^ (1 / β) / σSq)) := by rfl

/-- Meijer G-function lower parameter sequence $\Delta(\beta)_k = k / \beta$. -/
def meijerDelta (β : ℕ) (k : Fin β) : ℝ := (k : ℝ) / (β : ℝ)

/-- Unfolding lemma for `meijerDelta`. -/
theorem meijerDelta_def (β : ℕ) (k : Fin β) : meijerDelta β k = (k : ℝ) / (β : ℝ) := by rfl

/-! ### Part 2: Complex Gaussian to Rician / Rayleigh Polar-Coordinate Bridge -/

private lemma measurable_sspaAmAm (Asat β : ℝ) : Measurable (sspaAmAm Asat β) := by
  have heq : sspaAmAm Asat β = fun r ↦ r / ((r / Asat) ^ (2 * β) + 1) ^ (1 / (2 * β)) := by
    ext r; exact sspaAmAm_def Asat β r
  rw [heq]; fun_prop

private lemma integral_Ioo_neg_pi_pi_exp_mul_cos (c : ℝ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, Real.exp (c * Real.cos θ) =
      2 * Real.pi * Real.besselI 0 c := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  simpa using Real.integral_exp_mul_cos_mul_cos c 0

private lemma besselI_zero_le_exp_abs (c : ℝ) : Real.besselI 0 c ≤ Real.exp |c| := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hle : ∫ θ in (-Real.pi)..Real.pi, Real.exp (c * Real.cos θ) ≤
      ∫ _ in (-Real.pi)..Real.pi, Real.exp |c| := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (c * Real.cos θ)).intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ ↦ Real.exp_le_exp.mpr ?_
    calc c * Real.cos θ ≤ |c * Real.cos θ| := le_abs_self _
      _ = |c| * |Real.cos θ| := abs_mul _ _
      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg c)
      _ = |c| := mul_one _
  have h1 : ∫ θ in (-Real.pi)..Real.pi, Real.exp (c * Real.cos θ) =
      2 * Real.pi * Real.besselI 0 c := by
    simpa using Real.integral_exp_mul_cos_mul_cos c 0
  have h2 : ∫ _ in (-Real.pi)..Real.pi, Real.exp |c| = 2 * Real.pi * Real.exp |c| := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [h1, h2] at hle
  exact le_of_mul_le_mul_left hle hpi

private lemma posDef_singleton_ofReal {νSq : ℝ} (hνSq : 0 < νSq) :
    (Matrix.of fun _ _ : Unit ↦ (νSq : ℂ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp, fun x hx ↦ ?_⟩
  have hx0 : x () ≠ 0 := fun h ↦ hx (funext fun i ↦ by cases i; exact h)
  have hval : star x ⬝ᵥ (Matrix.of fun _ _ : Unit ↦ (νSq : ℂ)) *ᵥ x =
      ((νSq * Complex.normSq (x ()) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Matrix.of_apply, Pi.star_apply,
      Complex.star_def]
    rw [← mul_assoc, mul_comm (starRingEnd ℂ (x ())) (νSq : ℂ), mul_assoc,
      Complex.conj_mul', Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hval, Complex.pos_iff]; exact ⟨mul_pos hνSq (Complex.normSq_pos.2 hx0), rfl⟩

private lemma properComplexGaussianPDFReal_singleton {μ νSq : ℝ} (hνSq : 0 < νSq) (z : Unit → ℂ) :
    TauCeti.Probability.properComplexGaussianPDFReal
        (fun _ : Unit ↦ (μ : ℂ)) (Matrix.of fun _ _ : Unit ↦ (νSq : ℂ)) z =
      (Real.pi * νSq)⁻¹ * Real.exp (-Complex.normSq (z () - (μ : ℂ)) / νSq) := by
  set C : Matrix Unit Unit ℂ := Matrix.of fun _ _ : Unit ↦ (νSq : ℂ)
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _ (posDef_singleton_ofReal hνSq)]
  have hdet : C.det = (νSq : ℂ) := by simp [C, Matrix.det_unique]
  have hinv : C⁻¹ = Matrix.of fun _ _ : Unit ↦ ((νSq : ℂ)⁻¹) := by
    apply Matrix.inv_eq_left_inv; ext i j; cases i; cases j
    simp [C, Matrix.mul_apply, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hνSq.ne')]
  have hquad : (star (z - fun _ : Unit ↦ (μ : ℂ)) ⬝ᵥ C⁻¹ *ᵥ (z - fun _ : Unit ↦ (μ : ℂ))).re =
      Complex.normSq (z () - (μ : ℂ)) / νSq := by
    rw [hinv]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Matrix.of_apply, Pi.star_apply,
      Pi.sub_apply, Complex.star_def]
    rw [← mul_assoc, mul_comm (starRingEnd ℂ _) _, mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← Complex.normSq_eq_norm_sq, inv_mul_eq_div]
  rw [hdet, hquad, Fintype.card_unique, pow_one, Complex.ofReal_re, div_eq_inv_mul, neg_div]

private lemma integrable_complexGaussian_density {μ νSq : ℝ} (hνSq : 0 < νSq) :
    Integrable (fun z : ℂ ↦
      (Real.pi * νSq)⁻¹ * Real.exp (-Complex.normSq (z - (μ : ℂ)) / νSq)) := by
  have h1 := TauCeti.Probability.integrable_properComplexGaussianPDFReal
    (fun _ : Unit ↦ (μ : ℂ)) (Matrix.of fun _ _ : Unit ↦ (νSq : ℂ))
  have h2 : Integrable
      ((fun z : ℂ ↦ (Real.pi * νSq)⁻¹ * Real.exp (-Complex.normSq (z - (μ : ℂ)) / νSq)) ∘
        (MeasurableEquiv.funUnique Unit ℂ)) volume :=
    h1.congr (Eventually.of_forall fun z ↦ properComplexGaussianPDFReal_singleton hνSq z)
  exact ((MeasureTheory.volume_preserving_funUnique Unit ℂ).integrable_comp_emb
    (MeasurableEquiv.funUnique Unit ℂ).measurableEmbedding).1 h2

/-- Polar-coordinate reduction of a circularly symmetric complex Gaussian expectation
$\mathbb{E}[g(|z|)]$ for $z \sim \mathcal{CN}(\mu, \nu^2)$ ($\mu \in \mathbb{R}$, $\nu^2 > 0$) to
the Rician radial integral over $(0, \infty)$. -/
theorem integral_complexGaussian_radial {g : ℝ → ℝ} {μ νSq : ℝ} (hνSq : 0 < νSq)
    (hg_meas : Measurable g)
    (hg_int : Integrable (fun z : ℂ ↦
      g ‖z‖ * ((Real.pi * νSq)⁻¹ * Real.exp (-Complex.normSq (z - (μ : ℂ)) / νSq)))) :
    ∫ z : ℂ, g ‖z‖ * ((Real.pi * νSq)⁻¹ * Real.exp (-Complex.normSq (z - (μ : ℂ)) / νSq)) =
      ∫ r in Ioi (0 : ℝ),
        g r * ((2 * r / νSq) * Real.exp (-(r ^ 2 + μ ^ 2) / νSq) *
          Real.besselI 0 (2 * r * μ / νSq)) := by
  let F : ℂ → ℝ := fun z ↦
    g ‖z‖ * ((Real.pi * νSq)⁻¹ * Real.exp (-Complex.normSq (z - (μ : ℂ)) / νSq))
  have hmeas_p : Measurable (fun p : ℝ × ℝ ↦ p.1 • F (Complex.polarCoord.symm p)) := by
    have hsymm : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
      have heq : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) =
          fun p ↦ (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
        funext Complex.polarCoord_symm_apply
      rw [heq]; fun_prop
    have hF_meas : Measurable F :=
      (hg_meas.comp continuous_norm.measurable).mul (by fun_prop)
    exact measurable_fst.smul (hF_meas.comp hsymm)
  have hint_p : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • F (Complex.polarCoord.symm p))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.volume_eq_prod]
    refine ⟨hmeas_p.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ‖p.1 • F (Complex.polarCoord.symm p)‖ₑ =
        ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • ‖F (Complex.polarCoord.symm p)‖ₑ := by
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
      rw [smul_eq_mul, eNorm_mul, Real.eNorm_eq_ofReal (le_of_lt hp.1), smul_eq_mul]
    rw [hcongr, Complex.lintegral_comp_polarCoord_symm (fun z ↦ ‖F z‖ₑ)]
    exact hg_int.hasFiniteIntegral
  rw [← Complex.integral_comp_polarCoord_symm F, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod _ hint_p]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := mem_Ioi.1 hr
  have hinner : ∀ θ : ℝ, r • F (Complex.polarCoord.symm (r, θ)) =
      (g r * (r * (Real.pi * νSq)⁻¹ * Real.exp (-(r ^ 2 + μ ^ 2) / νSq))) *
        Real.exp ((2 * r * μ / νSq) * Real.cos θ) := fun θ ↦ by
    dsimp [F]
    rw [Complex.norm_polarCoord_symm, abs_of_pos hr_pos]
    have hnormSq : Complex.normSq (Complex.polarCoord.symm (r, θ) - (μ : ℂ)) =
        r ^ 2 + μ ^ 2 - 2 * r * μ * Real.cos θ := by
      rw [Complex.polarCoord_symm_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [hnormSq, show -(r ^ 2 + μ ^ 2 - 2 * r * μ * Real.cos θ) / νSq =
        -(r ^ 2 + μ ^ 2) / νSq + (2 * r * μ / νSq) * Real.cos θ by ring, Real.exp_add]; ring
  simp_rw [hinner, integral_const_mul, integral_Ioo_neg_pi_pi_exp_mul_cos]
  field_simp [Real.pi_ne_zero, hνSq.ne']

/-- Polar-coordinate reduction of an expectation under the canonical proper complex Gaussian
probability measure `TauCeti.Probability.properComplexGaussianMeasure` on `Unit → ℂ` to the
Rician radial integral over $(0, \infty)$. -/
theorem integral_properComplexGaussian_radial {g : ℝ → ℝ} {μ νSq : ℝ} (hνSq : 0 < νSq)
    (hg_meas : Measurable g)
    (hg_int : Integrable (fun z : Unit → ℂ ↦ g ‖z ()‖)
      (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ (μ : ℂ))
        (Matrix.of fun _ _ : Unit ↦ (νSq : ℂ)))) :
    ∫ z, g ‖z ()‖
        ∂TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ (μ : ℂ))
          (Matrix.of fun _ _ : Unit ↦ (νSq : ℂ)) =
      ∫ r in Ioi (0 : ℝ),
        g r * ((2 * r / νSq) * Real.exp (-(r ^ 2 + μ ^ 2) / νSq) *
          Real.besselI 0 (2 * r * μ / νSq)) := by
  set m : Unit → ℂ := fun _ ↦ (μ : ℂ)
  set C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (νSq : ℂ)
  have hlaw := TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity m
    (posDef_singleton_ofReal hνSq)
  rw [hlaw, integral_withDensity_eq_integral_toReal_smul
    (TauCeti.Probability.measurable_properComplexGaussianPDF m C)
    (ae_of_all _ fun z ↦ (TauCeti.Probability.properComplexGaussianPDF_ne_top m C z).lt_top)]
  let h : ℂ → ℝ := fun z ↦
    g ‖z‖ * ((Real.pi * νSq)⁻¹ * Real.exp (-Complex.normSq (z - (μ : ℂ)) / νSq))
  have hrew : (fun z : Unit → ℂ ↦
      (TauCeti.Probability.properComplexGaussianPDF m C z).toReal • g ‖z ()‖) =
      fun z : Unit → ℂ ↦ h (MeasurableEquiv.funUnique Unit ℂ z) := by
    ext z
    simp only [h, MeasurableEquiv.funUnique_apply, smul_eq_mul,
      TauCeti.Probability.toReal_properComplexGaussianPDF]
    rw [properComplexGaussianPDFReal_singleton hνSq z]; ring
  have hint_prod : Integrable (h ∘ (MeasurableEquiv.funUnique Unit ℂ)) volume := by
    change Integrable (fun z : Unit → ℂ ↦ h (MeasurableEquiv.funUnique Unit ℂ z)) volume
    rw [← hrew]; rw [hlaw] at hg_int
    exact (integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_properComplexGaussianPDF m C)
      (ae_of_all _ fun z ↦ (TauCeti.Probability.properComplexGaussianPDF_ne_top m C z).lt_top)).1
      hg_int
  have hmp := MeasureTheory.volume_preserving_funUnique Unit ℂ
  have hint_C : Integrable h volume :=
    (hmp.integrable_comp_emb (MeasurableEquiv.funUnique Unit ℂ).measurableEmbedding).1 hint_prod
  rw [hrew, hmp.integral_comp (MeasurableEquiv.funUnique Unit ℂ).measurableEmbedding]
  exact integral_complexGaussian_radial hνSq hg_meas hint_C

private lemma integrable_sspaAmAm_sq_mul_complexGaussian {Asat β μ νSq : ℝ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (hνSq : 0 < νSq) :
    Integrable (fun z : ℂ ↦
      (sspaAmAm Asat β ‖z‖) ^ 2 *
        ((Real.pi * νSq)⁻¹ * Real.exp (-Complex.normSq (z - (μ : ℂ)) / νSq))) := by
  have hm : Measurable (fun z : ℂ ↦ (sspaAmAm Asat β ‖z‖) ^ 2 *
      ((Real.pi * νSq)⁻¹ * Real.exp (-Complex.normSq (z - (μ : ℂ)) / νSq))) :=
    (((measurable_sspaAmAm Asat β).comp continuous_norm.measurable).pow_const 2).mul (by fun_prop)
  refine ((integrable_complexGaussian_density (μ := μ) hνSq).const_mul (Asat ^ 2)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  have hpdf_nn : 0 ≤ (Real.pi * νSq)⁻¹ * Real.exp (-Complex.normSq (z - (μ : ℂ)) / νSq) := by
    positivity
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hpdf_nn)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sspaAmAm_nonneg hAsat (norm_nonneg z))
      (sspaAmAm_lt_Asat hAsat hβ (norm_nonneg z)).le 2) hpdf_nn

private lemma integrable_sspaAmAm_sq_properComplexGaussian {Asat β μ νSq : ℝ}
    (hAsat : 0 < Asat) (hβ : 0 < β) :
    Integrable (fun z : Unit → ℂ ↦ (sspaAmAm Asat β ‖z ()‖) ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ (μ : ℂ))
        (Matrix.of fun _ _ : Unit ↦ (νSq : ℂ))) := by
  have hm : Measurable (fun z : Unit → ℂ ↦ (sspaAmAm Asat β ‖z ()‖) ^ 2) :=
    (((measurable_sspaAmAm Asat β).comp (continuous_norm.comp (continuous_apply ())).measurable)
      |>.pow_const 2)
  refine (integrable_const (Asat ^ 2)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (sspaAmAm_nonneg hAsat (norm_nonneg _))
    (sspaAmAm_lt_Asat hAsat hβ (norm_nonneg _)).le 2

private lemma rician_radial_congr (a μ0 σ0Sq σSq : ℝ) (n : ℕ) (r : ℝ) :
    (2 * r / ricianScaleSq a σ0Sq σSq n) *
        Real.exp (-(r ^ 2 + (a ^ (n + 1) * μ0) ^ 2) / ricianScaleSq a σ0Sq σSq n) *
        Real.besselI 0 (2 * r * (a ^ (n + 1) * μ0) / ricianScaleSq a σ0Sq σSq n) =
      ricianEnvelopePdf a μ0 σ0Sq σSq n r := by
  unfold ricianEnvelopePdf
  have hpow : (a ^ (n + 1) * μ0) ^ 2 = a ^ (2 * n + 2) * μ0 ^ 2 := by
    rw [mul_pow, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring]
  rw [hpow, show 2 * r * (a ^ (n + 1) * μ0) = 2 * r * a ^ (n + 1) * μ0 by ring]

/-- Polar-coordinate derivation of the finite-time Rician HPA second moment (eq. (31),
lines 192–193): expectation of $|F_{\mathrm{HPA}}(z)|^2$ against the circularly symmetric complex
Gaussian density $\mathcal{CN}(a^{n+1}\mu_0, \nu^2)$ equals `hpaRicianSecondMoment`. -/
theorem integral_complexGaussian_normSq_sspaTransfer_eq_hpaRicianSecondMoment
    {Asat β a μ0 σ0Sq σSq : ℝ} {n : ℕ} (hAsat : 0 < Asat) (hβ : 0 < β)
    (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) :
    ∫ z : ℂ, Complex.normSq (sspaTransfer Asat β z) *
        ((Real.pi * ricianScaleSq a σ0Sq σSq n)⁻¹ *
          Real.exp (-Complex.normSq (z - ((a ^ (n + 1) * μ0 : ℝ) : ℂ)) /
            ricianScaleSq a σ0Sq σSq n)) =
      hpaRicianSecondMoment Asat β a μ0 σ0Sq σSq n := by
  simp_rw [normSq_sspaTransfer hAsat]
  rw [integral_complexGaussian_radial (g := fun r ↦ (sspaAmAm Asat β r) ^ 2) hνSq
    ((measurable_sspaAmAm Asat β).pow_const 2)
    (integrable_sspaAmAm_sq_mul_complexGaussian hAsat hβ hνSq)]
  unfold hpaRicianSecondMoment
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [rician_radial_congr]

/-- Canonical measure-theoretic derivation of `hpaRicianSecondMoment` under
`TauCeti.Probability.properComplexGaussianMeasure` on `Unit → ℂ`. -/
theorem integral_properComplexGaussian_sspa_eq_hpaRicianSecondMoment
    {Asat β a μ0 σ0Sq σSq : ℝ} {n : ℕ} (hAsat : 0 < Asat) (hβ : 0 < β)
    (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) :
    ∫ z, Complex.normSq (sspaTransfer Asat β (z ()))
        ∂TauCeti.Probability.properComplexGaussianMeasure
          (fun _ : Unit ↦ ((a ^ (n + 1) * μ0 : ℝ) : ℂ))
          (Matrix.of fun _ _ : Unit ↦ (ricianScaleSq a σ0Sq σSq n : ℂ)) =
      hpaRicianSecondMoment Asat β a μ0 σ0Sq σSq n := by
  simp_rw [normSq_sspaTransfer hAsat]
  rw [integral_properComplexGaussian_radial (g := fun r ↦ (sspaAmAm Asat β r) ^ 2) hνSq
    ((measurable_sspaAmAm Asat β).pow_const 2)
    (integrable_sspaAmAm_sq_properComplexGaussian hAsat hβ)]
  unfold hpaRicianSecondMoment
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [rician_radial_congr]

/-- Polar-coordinate derivation of the asymptotic Rayleigh HPA second moment (eq. (32), line 197):
expectation of $|F_{\mathrm{HPA}}(z)|^2$ against the centered complex Gaussian density
$\mathcal{CN}(0, \sigma^2)$ equals `hpaRayleighSecondMoment`. -/
theorem integral_complexGaussian_normSq_sspaTransfer_eq_hpaRayleighSecondMoment
    {Asat β σSq : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β) (hσSq : 0 < σSq) :
    ∫ z : ℂ, Complex.normSq (sspaTransfer Asat β z) *
        ((Real.pi * σSq)⁻¹ * Real.exp (-Complex.normSq z / σSq)) =
      hpaRayleighSecondMoment Asat β σSq := by
  have hcongr : (fun z : ℂ ↦ Complex.normSq (sspaTransfer Asat β z) *
      ((Real.pi * σSq)⁻¹ * Real.exp (-Complex.normSq z / σSq))) =
      fun z : ℂ ↦ (sspaAmAm Asat β ‖z‖) ^ 2 *
        ((Real.pi * σSq)⁻¹ * Real.exp (-Complex.normSq (z - ((0 : ℝ) : ℂ)) / σSq)) := by
    ext z; simp [normSq_sspaTransfer hAsat]
  rw [hcongr, integral_complexGaussian_radial (g := fun r ↦ (sspaAmAm Asat β r) ^ 2) hσSq
    ((measurable_sspaAmAm Asat β).pow_const 2)
    (integrable_sspaAmAm_sq_mul_complexGaussian hAsat hβ hσSq)]
  unfold hpaRayleighSecondMoment
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [sspaAmAm_sq hAsat hβ (mem_Ioi.1 hr).le]
  simp only [mul_zero, zero_div, Real.besselI_zero, ↓reduceIte, mul_one, sq, add_zero]
  ring

/-- Canonical measure-theoretic derivation of `hpaRayleighSecondMoment` under
`TauCeti.Probability.properComplexGaussianMeasure` on `Unit → ℂ`. -/
theorem integral_properComplexGaussian_sspa_eq_hpaRayleighSecondMoment
    {Asat β σSq : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β) (hσSq : 0 < σSq) :
    ∫ z, Complex.normSq (sspaTransfer Asat β (z ()))
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
          (Matrix.of fun _ _ : Unit ↦ (σSq : ℂ)) =
      hpaRayleighSecondMoment Asat β σSq := by
  have hm0 : (0 : Unit → ℂ) = fun _ : Unit ↦ ((0 : ℝ) : ℂ) := by ext; simp
  simp_rw [hm0, normSq_sspaTransfer hAsat]
  rw [integral_properComplexGaussian_radial (g := fun r ↦ (sspaAmAm Asat β r) ^ 2) hσSq
    ((measurable_sspaAmAm Asat β).pow_const 2)
    (integrable_sspaAmAm_sq_properComplexGaussian hAsat hβ)]
  unfold hpaRayleighSecondMoment
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [sspaAmAm_sq hAsat hβ (mem_Ioi.1 hr).le]
  simp only [mul_zero, zero_div, Real.besselI_zero, ↓reduceIte, mul_one, sq, add_zero]
  ring

/-! ### Part 3: Meijer G-Function Evaluation and $\beta = 1$ Incomplete Gamma Specialization -/

/-- Exponential Meijer G-function identity $\exp(x) = G_{0,1}^{1,0}(-x \mid - ; 0)$ for $x < 0$
along any vertical contour $\mathrm{Re}(s) = c < 0$. -/
theorem exp_eq_meijerG_neg {x c : ℝ} (hx : x < 0) (hc : c < 0) :
    (Real.exp x : ℂ) = Complex.meijerG 0 1 1 0 ![] ![0] c (-x : ℝ) := by
  rw [Complex.meijerG_zero_one_one_zero (neg_pos.mpr hx) hc, neg_neg]

/-- Equivalence of the asymptotic Rayleigh HPA second-moment integral and the transformed integral
under the change of variables $z = x^{2\beta}$ on $(0, \infty)$. -/
theorem hpaRayleighSecondMoment_eq_hpaTransformedIntegral {Asat β σSq : ℝ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (hσSq : 0 < σSq) :
    hpaRayleighSecondMoment Asat β σSq = hpaTransformedIntegral Asat β σSq := by
  unfold hpaRayleighSecondMoment hpaTransformedIntegral
  let g : ℝ → ℝ := fun z ↦
    (z ^ (2 / β - 1) / (z + Asat ^ (2 * β)) ^ (1 / β)) * Real.exp (-(z ^ (1 / β) / σSq))
  rw [← integral_comp_rpow_Ioi_of_pos (g := g) (by positivity : 0 < 2 * β), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := mem_Ioi.1 hx
  dsimp [g]
  have hrpow_sq : (x ^ (2 * β)) ^ (1 / β) = x ^ 2 := by
    rw [← Real.rpow_mul hx_pos.le, mul_assoc, mul_one_div_cancel hβ.ne', mul_one, Real.rpow_two]
  have hrpow_num : x ^ (2 * β - 1) * (x ^ (2 * β)) ^ (2 / β - 1) = x ^ 2 * x := by
    rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
    have hexp : 2 * β - 1 + 2 * β * (2 / β - 1) = ((3 : ℕ) : ℝ) := by
      push_cast; field_simp [hβ.ne']; ring
    rw [hexp, Real.rpow_natCast]; ring
  have hrpow_den : (x ^ (2 * β) + Asat ^ (2 * β)) ^ (1 / β) =
      Asat ^ 2 * ((x / Asat) ^ (2 * β) + 1) ^ (1 / β) := by
    have hfac : x ^ (2 * β) + Asat ^ (2 * β) = Asat ^ (2 * β) * ((x / Asat) ^ (2 * β) + 1) := by
      rw [Real.div_rpow hx_pos.le hAsat.le]; field_simp [(Real.rpow_pos_of_pos hAsat (2 * β)).ne']
    rw [hfac, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hAsat.le,
      mul_assoc, mul_one_div_cancel hβ.ne', mul_one, Real.rpow_two]
  have hden_pos : 0 < ((x / Asat) ^ (2 * β) + 1) ^ (1 / β) := by positivity
  rw [hrpow_sq, hrpow_den]
  have hrew :
      Asat ^ 2 / (β * σSq) * (2 * β * x ^ (2 * β - 1) *
        ((x ^ (2 * β)) ^ (2 / β - 1) / (Asat ^ 2 * ((x / Asat) ^ (2 * β) + 1) ^ (1 / β)) *
          Real.exp (-(x ^ 2 / σSq)))) =
      (Asat ^ 2 / (β * σSq)) * (2 * β) * ((x ^ (2 * β - 1) * (x ^ (2 * β)) ^ (2 / β - 1)) /
        (Asat ^ 2 * ((x / Asat) ^ (2 * β) + 1) ^ (1 / β))) * Real.exp (-x ^ 2 / σSq) := by
    rw [neg_div]; ring
  rw [hrew, hrpow_num]; field_simp [hAsat.ne', hβ.ne', hσSq.ne', hden_pos.ne']

/-- Closed-form Meijer G-function representation of the asymptotic Rayleigh HPA output second
moment for every positive integer smoothness parameter $\beta \in \mathbb{Z}^+$ and every
Mellin–Barnes contour abscissa $c \in (-2/\beta, -1/\beta)$. -/
theorem hpaRayleighSecondMoment_eq_meijerG {β : ℕ} (hβ : 1 ≤ β) {Asat σSq c : ℝ}
    (hAsat : 0 < Asat) (hσSq : 0 < σSq)
    (hc_gt : -(2 / (β : ℝ)) < c) (hc_lt : c < -(1 / (β : ℝ))) :
    (hpaRayleighSecondMoment Asat (β : ℝ) σSq : ℂ) =
      ((Asat ^ 4 * (2 * Real.pi) ^ ((1 - (β : ℝ)) / 2) /
        (Real.sqrt (β : ℝ) * σSq * Real.Gamma (1 / (β : ℝ))) : ℝ) : ℂ) *
        Complex.meijerG 1 (β + 1) (β + 1) 1 ![1 - 2 / (β : ℂ)]
          (Fin.cons (-1 / (β : ℂ)) (fun k : Fin β ↦ (meijerDelta β k : ℂ))) c
          (((Asat ^ 2 / ((β : ℝ) * σSq)) ^ β : ℝ) : ℂ) := by
  have hβ_pos : 0 < (β : ℝ) := Nat.cast_pos.2 hβ
  have hw_pos : 0 < (Asat ^ 2 / ((β : ℝ) * σSq)) ^ β := by positivity
  have hdelta : (fun k : Fin β ↦ (meijerDelta β k : ℂ)) =
      fun k : Fin β ↦ (k : ℂ) / (β : ℂ) := by
    ext k; rw [meijerDelta_def]; push_cast; rfl
  rw [hdelta, Complex.meijerG_beta_exp_integral hβ hc_gt hc_lt hw_pos, ← Complex.ofReal_mul]
  congr 1
  rw [hpaRayleighSecondMoment_eq_hpaTransformedIntegral hAsat hβ_pos hσSq]
  unfold hpaTransformedIntegral
  let b : ℝ := Asat ^ (2 * (β : ℝ))
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hAsat _
  let F : ℝ → ℝ := fun z ↦
    (z ^ (2 / (β : ℝ) - 1) / (z + b) ^ (1 / (β : ℝ))) * Real.exp (-(z ^ (1 / (β : ℝ)) / σSq))
  have hscale : ∫ z in Ioi (0 : ℝ), F z = b * ∫ u in Ioi (0 : ℝ), F (b * u) := by
    simpa [mul_zero] using (integral_comp_mul_left_Ioi' F 0 hb_pos).symm
  change (Asat ^ 2 / ((β : ℝ) * σSq)) * ∫ z in Ioi (0 : ℝ), F z = _; rw [hscale]
  have hw_rpow :
      (((Asat ^ 2 / ((β : ℝ) * σSq)) ^ β) ^ (1 / (β : ℝ))) = Asat ^ 2 / ((β : ℝ) * σSq) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hβ_pos.ne',
      Real.rpow_one]
  have hint_congr :
      ∫ u in Ioi (0 : ℝ), F (b * u) =
        ∫ u in Ioi (0 : ℝ), (Asat ^ 2 / b) *
          ((u ^ (2 / (β : ℝ) - 1) / (u + 1) ^ (1 / (β : ℝ))) *
            Real.exp (-((β : ℝ) * ((Asat ^ 2 / ((β : ℝ) * σSq)) ^ β) ^ (1 / (β : ℝ)) *
              u ^ (1 / (β : ℝ))))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := mem_Ioi.1 hu
    dsimp [F, b]; rw [hw_rpow]
    have hnum : (Asat ^ (2 * (β : ℝ)) * u) ^ (2 / (β : ℝ) - 1) =
        Asat ^ (4 - 2 * (β : ℝ)) * u ^ (2 / (β : ℝ) - 1) := by
      rw [Real.mul_rpow hb_pos.le hu_pos.le, ← Real.rpow_mul hAsat.le]
      congr 2; field_simp [hβ_pos.ne']; ring
    have hden : (Asat ^ (2 * (β : ℝ)) * u + Asat ^ (2 * (β : ℝ))) ^ (1 / (β : ℝ)) =
        Asat ^ 2 * (u + 1) ^ (1 / (β : ℝ)) := by
      rw [show Asat ^ (2 * (β : ℝ)) * u + Asat ^ (2 * (β : ℝ)) =
          Asat ^ (2 * (β : ℝ)) * (u + 1) by ring, Real.mul_rpow hb_pos.le (by linarith),
        ← Real.rpow_mul hAsat.le, mul_assoc, mul_one_div_cancel hβ_pos.ne', mul_one, Real.rpow_two]
    have hexp_u : (Asat ^ (2 * (β : ℝ)) * u) ^ (1 / (β : ℝ)) =
        Asat ^ 2 * u ^ (1 / (β : ℝ)) := by
      rw [Real.mul_rpow hb_pos.le hu_pos.le, ← Real.rpow_mul hAsat.le,
        mul_assoc, mul_one_div_cancel hβ_pos.ne', mul_one, Real.rpow_two]
    have hratio : Asat ^ (4 - 2 * (β : ℝ)) / Asat ^ 2 = Asat ^ 2 / Asat ^ (2 * (β : ℝ)) := by
      rw [← Real.rpow_two, ← Real.rpow_sub hAsat, ← Real.rpow_sub hAsat]; congr 1; ring
    have hexp_eq : -(Asat ^ 2 * u ^ (1 / (β : ℝ)) / σSq) =
        -((β : ℝ) * (Asat ^ 2 / ((β : ℝ) * σSq)) * u ^ (1 / (β : ℝ))) := by
      field_simp [hβ_pos.ne', hσSq.ne']
    rw [hnum, hden, hexp_u, hexp_eq, mul_div_mul_comm, hratio, mul_assoc]
  rw [hint_congr, integral_const_mul]
  have hpi_cancel :
      (2 * Real.pi) ^ ((1 - (β : ℝ)) / 2) * (2 * Real.pi) ^ (((β : ℝ) - 1) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity : 0 < 2 * Real.pi),
      show (1 - (β : ℝ)) / 2 + ((β : ℝ) - 1) / 2 = 0 by ring, Real.rpow_zero]
  have hGamma_ne : Real.Gamma (1 / (β : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (one_div_pos.2 hβ_pos)).ne'
  have hpref :
      Asat ^ 2 / ((β : ℝ) * σSq) * (b * (Asat ^ 2 / b)) =
        Asat ^ 4 * (2 * Real.pi) ^ ((1 - (β : ℝ)) / 2) /
          (Real.sqrt (β : ℝ) * σSq * Real.Gamma (1 / (β : ℝ))) *
          ((2 * Real.pi) ^ (((β : ℝ) - 1) / 2) * Real.Gamma (1 / (β : ℝ)) /
            Real.sqrt (β : ℝ)) := by
    rw [mul_div_cancel₀ _ hb_pos.ne']
    have h2 :
        Asat ^ 4 * (2 * Real.pi) ^ ((1 - (β : ℝ)) / 2) /
          (Real.sqrt (β : ℝ) * σSq * Real.Gamma (1 / (β : ℝ))) *
          ((2 * Real.pi) ^ (((β : ℝ) - 1) / 2) * Real.Gamma (1 / (β : ℝ)) / Real.sqrt (β : ℝ)) =
        (Asat ^ 4 * ((2 * Real.pi) ^ ((1 - (β : ℝ)) / 2) *
          (2 * Real.pi) ^ (((β : ℝ) - 1) / 2)) * Real.Gamma (1 / (β : ℝ))) /
          ((Real.sqrt (β : ℝ) * Real.sqrt (β : ℝ)) * σSq * Real.Gamma (1 / (β : ℝ))) := by ring
    rw [h2, hpi_cancel, Real.mul_self_sqrt hβ_pos.le]
    field_simp [hβ_pos.ne', hσSq.ne', hGamma_ne]
  linear_combination
    (∫ u in Ioi (0 : ℝ), (u ^ (2 / (β : ℝ) - 1) / (u + 1) ^ (1 / (β : ℝ))) *
      Real.exp (-((β : ℝ) * ((Asat ^ 2 / ((β : ℝ) * σSq)) ^ β) ^ (1 / (β : ℝ)) *
        u ^ (1 / (β : ℝ))))) * hpref

/-- For $\beta = 1$, the asymptotic Rayleigh HPA second moment simplifies in closed form to the
upper incomplete Gamma function $\Gamma(0, A_{\mathrm{sat}}^2 / \sigma^2)$. -/
theorem hpaRayleighSecondMoment_beta_one_eq_upperIncompleteGamma {Asat σSq : ℝ}
    (hAsat : 0 < Asat) (hσSq : 0 < σSq) :
    hpaRayleighSecondMoment Asat 1 σSq =
      Asat ^ 2 * (1 - (Asat ^ 2 / σSq) * Real.exp (Asat ^ 2 / σSq) *
        Real.upperIncompleteGamma 0 (Asat ^ 2 / σSq)) := by
  rw [hpaRayleighSecondMoment_eq_hpaTransformedIntegral hAsat one_pos hσSq]
  unfold hpaTransformedIntegral
  let c : ℝ := Asat ^ 2 / σSq
  have hc : 0 < c := div_pos (sq_pos_of_pos hAsat) hσSq
  have ha2_pos : 0 < Asat ^ 2 := sq_pos_of_pos hAsat
  let F : ℝ → ℝ := fun z ↦
    (z ^ ((2 : ℝ) / 1 - 1) / (z + Asat ^ (2 * (1 : ℝ))) ^ ((1 : ℝ) / 1)) *
      Real.exp (-(z ^ ((1 : ℝ) / 1) / σSq))
  have hscale : ∫ z in Ioi (0 : ℝ), F z = Asat ^ 2 * ∫ u in Ioi (0 : ℝ), F (Asat ^ 2 * u) := by
    simpa [mul_zero] using (integral_comp_mul_left_Ioi' F 0 ha2_pos).symm
  change (Asat ^ 2 / (1 * σSq)) * ∫ z in Ioi (0 : ℝ), F z = _; rw [hscale]
  have hint : ∫ u in Ioi (0 : ℝ), F (Asat ^ 2 * u) =
      ∫ u in Ioi (0 : ℝ), (1 + u) ^ (-1 : ℝ) * u ^ 1 * Real.exp (-(c * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp [F, c]
    rw [show (2 : ℝ) / 1 - 1 = 1 by norm_num, div_one, mul_one, Real.rpow_one, Real.rpow_one,
      Real.rpow_two, Real.rpow_neg_one, pow_one]
    have hfac : Asat ^ 2 * u / (Asat ^ 2 * u + Asat ^ 2) = (1 + u)⁻¹ * u := by
      rw [show Asat ^ 2 * u + Asat ^ 2 = Asat ^ 2 * (1 + u) by ring,
        mul_div_mul_left _ _ ha2_pos.ne', div_eq_inv_mul]
    rw [hfac]; congr 2; ring
  rw [hint, Real.integral_Ioi_one_add_rpow_mul_pow_exp_neg 1 (-1) hc, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [Real.scaledUpperGamma_def, Real.upperIncompleteGamma_one_left hc.le, Real.rpow_neg_one]
  have hexp_inv : Real.exp c * (c⁻¹ * Real.exp (-c)) = c⁻¹ := by
    rw [← mul_assoc, mul_comm (Real.exp c) c⁻¹, mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one]
  have hsub : Real.exp c * (-Real.upperIncompleteGamma 0 c + c⁻¹ * Real.exp (-c)) =
      c⁻¹ - Real.exp c * Real.upperIncompleteGamma 0 c := by linear_combination hexp_inv
  change (Asat ^ 2 / σSq) * (Asat ^ 2 *
      (Real.exp c * (-Real.upperIncompleteGamma 0 c + c⁻¹ * Real.exp (-c)))) =
    Asat ^ 2 * (1 - c * Real.exp c * Real.upperIncompleteGamma 0 c)
  rw [hsub]; dsimp [c]; field_simp [hAsat.ne', hσSq.ne']

/-! ### Part 4: Rician Normalization, Exact Second Moment, Clipping Bounds, and Recovery -/

private lemma integrableOn_pow_mul_ricianEnvelopePdf {a μ0 σ0Sq σSq : ℝ} {n : ℕ}
    (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * ricianEnvelopePdf a μ0 σ0Sq σSq n x) (Ioi 0) := by
  set νSq : ℝ := ricianScaleSq a σ0Sq σSq n
  set s : ℝ := a ^ (n + 1) * μ0
  have hdom : IntegrableOn
      (fun x : ℝ ↦ ((2 / νSq) * Real.exp (s ^ 2 / νSq)) *
        (x ^ (k + 1) * Real.exp (-x ^ 2 / (2 * νSq)))) (Ioi 0) := by
    let g : ℝ → ℝ := fun y ↦
      ((1 / νSq) * Real.exp (s ^ 2 / νSq)) *
        (y ^ (((k : ℝ) / 2 + 1) - 1) * Real.exp (-((1 / (2 * νSq)) * y)))
    have hg : IntegrableOn g (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (by positivity : (0 : ℝ) < (k : ℝ) / 2 + 1)
        (by positivity : 0 < 1 / (2 * νSq)) le_rfl).const_mul _
    refine ((integrableOn_Ioi_comp_rpow_iff g (p := 2) two_ne_zero).2 hg).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioi
    have hx_pos : 0 < x := mem_Ioi.1 hx
    dsimp [g]
    have hpow : x ^ ((2 : ℝ) - 1) * (x ^ (2 : ℝ)) ^ ((k : ℝ) / 2 + 1 - 1) = x ^ (k + 1) := by
      rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos,
        show (2 : ℝ) - 1 + 2 * ((k : ℝ) / 2 + 1 - 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [abs_of_pos two_pos, show -(1 / (2 * νSq) * x ^ (2 : ℝ)) = -x ^ 2 / (2 * νSq) by
      rw [Real.rpow_two]; ring]
    calc 2 * x ^ ((2 : ℝ) - 1) * ((1 / νSq * Real.exp (s ^ 2 / νSq)) *
            ((x ^ (2 : ℝ)) ^ ((k : ℝ) / 2 + 1 - 1) * Real.exp (-x ^ 2 / (2 * νSq))))
        = (2 / νSq * Real.exp (s ^ 2 / νSq)) *
            ((x ^ ((2 : ℝ) - 1) * (x ^ (2 : ℝ)) ^ ((k : ℝ) / 2 + 1 - 1)) *
              Real.exp (-x ^ 2 / (2 * νSq))) := by ring
      _ = (2 / νSq * Real.exp (s ^ 2 / νSq)) * (x ^ (k + 1) * Real.exp (-x ^ 2 / (2 * νSq))) := by
            rw [hpow]
  refine hdom.mono' (Measurable.aestronglyMeasurable (by unfold ricianEnvelopePdf; fun_prop)) ?_
  refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x hx ↦ ?_
  have hx_pos : 0 < x := mem_Ioi.1 hx
  rw [Real.norm_of_nonneg
    (mul_nonneg (pow_nonneg hx_pos.le k) (ricianEnvelopePdf_nonneg hνSq hx_pos.le))]
  unfold ricianEnvelopePdf
  have hs2 : a ^ (2 * n + 2) * μ0 ^ 2 = s ^ 2 := by
    dsimp [s]; rw [mul_pow, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring]
  change x ^ k * ((2 * x / νSq) * Real.exp (-(x ^ 2 + a ^ (2 * n + 2) * μ0 ^ 2) / νSq) *
      Real.besselI 0 (2 * x * a ^ (n + 1) * μ0 / νSq)) ≤ _
  rw [hs2, show 2 * x * a ^ (n + 1) * μ0 = 2 * x * s by dsimp [s]; ring]
  have hbessel : Real.besselI 0 (2 * x * s / νSq) ≤ Real.exp (2 * x * |s| / νSq) := by
    have h1 := besselI_zero_le_exp_abs (2 * x * s / νSq)
    rwa [abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hx_pos, abs_of_pos hνSq] at h1
  have hexp_le : Real.exp (-(x ^ 2 + s ^ 2) / νSq) * Real.besselI 0 (2 * x * s / νSq) ≤
      Real.exp (s ^ 2 / νSq) * Real.exp (-x ^ 2 / (2 * νSq)) := by
    calc Real.exp (-(x ^ 2 + s ^ 2) / νSq) * Real.besselI 0 (2 * x * s / νSq)
        ≤ Real.exp (-(x ^ 2 + s ^ 2) / νSq) * Real.exp (2 * x * |s| / νSq) :=
          mul_le_mul_of_nonneg_left hbessel (Real.exp_pos _).le
      _ = Real.exp ((-(x ^ 2 + s ^ 2) + 2 * x * |s|) / νSq) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((s ^ 2 - x ^ 2 / 2) / νSq) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (by nlinarith [sq_nonneg (x - 2 * |s|), sq_abs s]) hνSq.le)
      _ = Real.exp (s ^ 2 / νSq) * Real.exp (-x ^ 2 / (2 * νSq)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left hexp_le
    (mul_nonneg (pow_nonneg hx_pos.le k) (by positivity : 0 ≤ 2 * x / νSq))
  calc x ^ k * ((2 * x / νSq) * Real.exp (-(x ^ 2 + s ^ 2) / νSq) *
          Real.besselI 0 (2 * x * s / νSq))
      = x ^ k * (2 * x / νSq) *
          (Real.exp (-(x ^ 2 + s ^ 2) / νSq) * Real.besselI 0 (2 * x * s / νSq)) := by ring
    _ ≤ x ^ k * (2 * x / νSq) * (Real.exp (s ^ 2 / νSq) * Real.exp (-x ^ 2 / (2 * νSq))) := hmul
    _ = 2 / νSq * Real.exp (s ^ 2 / νSq) * (x ^ (k + 1) * Real.exp (-x ^ 2 / (2 * νSq))) := by
          rw [pow_succ]; ring

/-- Integrability of `ricianEnvelopePdf` on $(0, \infty)$ for $\nu^2 > 0$. -/
theorem integrableOn_ricianEnvelopePdf {a μ0 σ0Sq σSq : ℝ} {n : ℕ}
    (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) :
    IntegrableOn (ricianEnvelopePdf a μ0 σ0Sq σSq n) (Ioi 0) := by
  simpa using integrableOn_pow_mul_ricianEnvelopePdf (a := a) (μ0 := μ0) hνSq 0

/-- Integrability of $x^2 \cdot f_{|x(n)|}(x)$ on $(0, \infty)$ for $\nu^2 > 0$. -/
theorem integrableOn_sq_mul_ricianEnvelopePdf {a μ0 σ0Sq σSq : ℝ} {n : ℕ}
    (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x) (Ioi 0) :=
  integrableOn_pow_mul_ricianEnvelopePdf (a := a) (μ0 := μ0) hνSq 2

/-- Normalization of the Rician envelope density:
$\int_0^\infty f_{|x(n)|}(x)\,dx = 1$ for $\nu^2 > 0$. -/
theorem integral_ricianEnvelopePdf_eq_one {a μ0 σ0Sq σSq : ℝ} {n : ℕ}
    (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) :
    ∫ x in Ioi (0 : ℝ), ricianEnvelopePdf a μ0 σ0Sq σSq n x = 1 := by
  have h := integral_properComplexGaussian_radial (g := fun _ ↦ (1 : ℝ))
    (μ := a ^ (n + 1) * μ0) hνSq measurable_const (integrable_const 1)
  simp only [integral_const, probReal_univ, one_smul, one_mul] at h
  rw [h]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦
    (rician_radial_congr a μ0 σ0Sq σSq n r).symm

/-- Exact Rician envelope second-moment identity: for $\nu^2 > 0$,
$\int_0^\infty x^2 f_{|x(n)|}(x)\,dx = a^{2n+2}(\mu_0^2 + \sigma_0^2) + \sigma^2(1 - a^{2n+2})$. -/
theorem integral_rician_second_moment {a μ0 σ0Sq σSq : ℝ} {n : ℕ}
    (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x =
      a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) + σSq * (1 - a ^ (2 * n + 2)) := by
  set s : ℝ := a ^ (n + 1) * μ0
  set νSq : ℝ := ricianScaleSq a σ0Sq σSq n
  set m : Unit → ℂ := fun _ ↦ (s : ℂ)
  set C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (νSq : ℂ)
  set P := TauCeti.Probability.properComplexGaussianMeasure m C
  have hC : C.PosDef := posDef_singleton_ofReal hνSq
  have hint_z : Integrable (fun z : Unit → ℂ ↦ z ()) P :=
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure m C () 1 (by simp)).integrable
      le_rfl
  have hint_sub_z : Integrable (fun z : Unit → ℂ ↦ z () - m ()) P :=
    hint_z.sub (integrable_const (m ()))
  have hint_sub : Integrable (fun z : Unit → ℂ ↦ ‖z () - m ()‖ ^ 2) P :=
    TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure m C ()
  have hint_re : Integrable (fun z : Unit → ℂ ↦ 2 * s * (z () - m ()).re) P :=
    hint_sub_z.re.const_mul (2 * s)
  have hint_sum : Integrable (fun z : Unit → ℂ ↦ ‖z () - m ()‖ ^ 2 + 2 * s * (z () - m ()).re) P :=
    hint_sub.add hint_re
  have hsplit : ∀ z : Unit → ℂ, ‖z ()‖ ^ 2 =
      ‖z () - m ()‖ ^ 2 + 2 * s * (z () - m ()).re + s ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    conv_lhs => rw [show z () = (z () - m ()) + m () from (sub_add_cancel _ _).symm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, m, Complex.ofReal_re,
      Complex.ofReal_im, add_zero]; ring
  have hint_sq : Integrable (fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2) P := by
    rw [show (fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2) =
      fun z ↦ ‖z () - m ()‖ ^ 2 + 2 * s * (z () - m ()).re + s ^ 2 from funext hsplit]
    exact hint_sum.add (integrable_const _)
  have hbridge := integral_properComplexGaussian_radial (g := fun r : ℝ ↦ r ^ 2)
    (μ := s) hνSq (by fun_prop) hint_sq
  have hlhs_eq : ∫ x in Ioi (0 : ℝ), x ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x =
      ∫ z, ‖z ()‖ ^ 2 ∂P := by
    rw [hbridge]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [rician_radial_congr]
  have hmean_sub : ∫ z, (z () - m ()).re ∂P = 0 := by
    have hint_id : Integrable (id : (Unit → ℂ) → Unit → ℂ) P := by
      refine hint_z.norm.mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      simp [Pi.norm_def]
    have heval : ∫ z, z () ∂P = m () := by
      have h1 := congrFun (TauCeti.Probability.integral_id_properComplexGaussianMeasure m C) ()
      have h2 := ContinuousLinearMap.integral_comp_comm
        (ContinuousLinearMap.proj () : (Unit → ℂ) →L[ℝ] ℂ) hint_id
      simpa using h2.trans h1
    have hre := integral_re hint_sub_z
    simp only [RCLike.re_eq_complex_re] at hre
    rw [hre, integral_sub hint_z (integrable_const (m ())), heval, integral_const, probReal_univ,
      one_smul, sub_self, Complex.zero_re]
  rw [hlhs_eq, show (fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2) =
      fun z ↦ (‖z () - m ()‖ ^ 2 + 2 * s * (z () - m ()).re) + s ^ 2 from funext hsplit,
    integral_add hint_sum (integrable_const _), integral_add hint_sub hint_re,
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure m hC.posSemidef (),
    integral_const_mul, hmean_sub, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  have hpow : s ^ 2 = a ^ (2 * n + 2) * μ0 ^ 2 := by
    dsimp [s]; rw [mul_pow, ← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring]
  simp only [C, Matrix.of_apply, Complex.ofReal_re, νSq, ricianScaleSq_def, hpow]; ring

/-- Stationary Gauss-Markov specialization of the Rician envelope second moment, recovering the
linear state second moment `stateSecondMoment` (eq. (13), line 104). -/
theorem integral_rician_second_moment_stationary {a μ0 σ0Sq σuSq : ℝ} {n : ℕ}
    (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq) (hσuSq : 0 < σuSq) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * ricianEnvelopePdf a μ0 σ0Sq (stationaryStateVar a σuSq) n x =
      stateSecondMoment a μ0 σ0Sq σuSq n := by
  rw [integral_rician_second_moment (ricianScaleSq_stationary_pos ha hσ0 hσuSq n),
    stateSecondMoment_def]

/-- Stationary Rayleigh envelope second-moment identity:
$\int_0^\infty x^2 \frac{2x}{\sigma^2} \exp(-x^2 / \sigma^2)\,dx = \sigma^2$ for $\sigma^2 > 0$. -/
theorem integral_rayleigh_second_moment {σSq : ℝ} (hσSq : 0 < σSq) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq) = σSq := by
  let g : ℝ → ℝ := fun y ↦ (1 / σSq) * (y ^ ((2 : ℝ) - 1) * Real.exp (-((1 / σSq) * y)))
  have hcongr :
      ∫ x in Ioi (0 : ℝ), x ^ 2 * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq) =
        ∫ x in Ioi (0 : ℝ), (2 * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp [g]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, Real.rpow_one,
      show -x ^ 2 / σSq = -(1 / σSq * x ^ 2) by ring]; ring
  rw [hcongr, integral_comp_rpow_Ioi_of_pos (g := g) (p := 2) two_pos]; dsimp [g]
  rw [integral_const_mul,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul two_pos (one_div_pos.2 hσSq)]
  have hG2 : Real.Gamma 2 = 1 := by simp
  rw [hG2, mul_one, one_div, Real.inv_rpow hσSq.le, ← Real.rpow_neg hσSq.le, neg_neg,
    Real.rpow_two]
  field_simp [hσSq.ne']

private lemma integrableOn_rayleigh_second_moment {σSq : ℝ} (hσSq : 0 < σSq) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq)) (Ioi 0) := by
  let g : ℝ → ℝ := fun y ↦ (1 / σSq) * (y ^ ((2 : ℝ) - 1) * Real.exp (-((1 / σSq) * y)))
  have hg : IntegrableOn g (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos two_pos
      (one_div_pos.2 hσSq) le_rfl).const_mul (1 / σSq)
  refine ((integrableOn_Ioi_comp_rpow_iff g (p := 2) two_ne_zero).2 hg).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp [g]
  rw [abs_of_pos two_pos, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
    Real.rpow_one, show -x ^ 2 / σSq = -(1 / σSq * x ^ 2) by ring]; ring

private lemma hpaRayleigh_integrand_le {Asat β σSq x : ℝ} (hAsat : 0 < Asat) (hβ : 0 < β)
    (hσSq : 0 < σSq) (hx : 0 ≤ x) :
    (x ^ 2 / ((x / Asat) ^ (2 * β) + 1) ^ (1 / β)) * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq) ≤
      x ^ 2 * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq) := by
  rw [← sspaAmAm_sq hAsat hβ hx]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sspaAmAm_sq_le_sq hAsat hβ hx) (by positivity))
    (Real.exp_nonneg _)

private lemma integrableOn_hpaRayleigh_integrand {Asat β σSq : ℝ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (hσSq : 0 < σSq) :
    IntegrableOn
      (fun x : ℝ ↦
        (x ^ 2 / ((x / Asat) ^ (2 * β) + 1) ^ (1 / β)) * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq))
      (Ioi 0) := by
  refine (integrableOn_rayleigh_second_moment hσSq).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x hx ↦ ?_
  have hx_pos : 0 < x := mem_Ioi.1 hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact hpaRayleigh_integrand_le hAsat hβ hσSq hx_pos.le

private lemma integrableOn_hpaRician_integrand {Asat β a μ0 σ0Sq σSq : ℝ} {n : ℕ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) :
    IntegrableOn
      (fun x : ℝ ↦ (sspaAmAm Asat β x) ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x) (Ioi 0) := by
  have hm : Measurable
      (fun x : ℝ ↦ (sspaAmAm Asat β x) ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x) :=
    ((measurable_sspaAmAm Asat β).pow_const 2).mul (by unfold ricianEnvelopePdf; fun_prop)
  refine (integrableOn_sq_mul_ricianEnvelopePdf (a := a) (μ0 := μ0) hνSq).mono'
    hm.aestronglyMeasurable ?_
  refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x hx ↦ ?_
  have hx_pos : 0 < x := mem_Ioi.1 hx
  have hpdf := ricianEnvelopePdf_nonneg (a := a) (μ0 := μ0) hνSq hx_pos.le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hpdf)]
  exact mul_le_mul_of_nonneg_right (sspaAmAm_sq_le_sq hAsat hβ hx_pos.le) hpdf

/-- HPA clipping degradation bound in the asymptotic Rayleigh regime:
$\mathbb{E}\{|F_{\mathrm{HPA}}(x(n))|^2\} \le \sigma^2$. -/
theorem hpaRayleighSecondMoment_le_sigmaSq {Asat β σSq : ℝ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (hσSq : 0 < σSq) :
    hpaRayleighSecondMoment Asat β σSq ≤ σSq := by
  have hle : hpaRayleighSecondMoment Asat β σSq ≤
      ∫ x in Ioi (0 : ℝ), x ^ 2 * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq) := by
    rw [hpaRayleighSecondMoment_def]
    exact setIntegral_mono_on (integrableOn_hpaRayleigh_integrand hAsat hβ hσSq)
      (integrableOn_rayleigh_second_moment hσSq) measurableSet_Ioi fun x hx ↦
      hpaRayleigh_integrand_le hAsat hβ hσSq (mem_Ioi.1 hx).le
  rwa [integral_rayleigh_second_moment hσSq] at hle

/-- Strict HPA clipping degradation inequality in the asymptotic Rayleigh regime:
$\mathbb{E}\{|F_{\mathrm{HPA}}(x(n))|^2\} < \sigma^2$. -/
theorem hpaRayleighSecondMoment_lt_sigmaSq {Asat β σSq : ℝ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (hσSq : 0 < σSq) :
    hpaRayleighSecondMoment Asat β σSq < σSq := by
  have hf : ∀ x ∈ Ioi (0 : ℝ),
      0 < x ^ 2 * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq) -
        (x ^ 2 / ((x / Asat) ^ (2 * β) + 1) ^ (1 / β)) *
          (2 * x / σSq) * Real.exp (-x ^ 2 / σSq) := fun x hx ↦ by
    have hx_pos : 0 < x := mem_Ioi.1 hx; rw [← sspaAmAm_sq hAsat hβ hx_pos.le]
    exact sub_pos.2 (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (sspaAmAm_sq_lt_sq hAsat hβ hx_pos) (by positivity))
      (Real.exp_pos _))
  have hint_diff :=
    (integrableOn_rayleigh_second_moment hσSq).sub
      (integrableOn_hpaRayleigh_integrand hAsat hβ hσSq)
  have hsub_pos :
      0 < ∫ x in Ioi (0 : ℝ), (x ^ 2 * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq) -
        (x ^ 2 / ((x / Asat) ^ (2 * β) + 1) ^ (1 / β)) *
          (2 * x / σSq) * Real.exp (-x ^ 2 / σSq)) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_diff).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hf x hx).le
    · have hsup : Function.support
          ((fun x : ℝ ↦ x ^ 2 * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq)) -
            fun x : ℝ ↦ (x ^ 2 / ((x / Asat) ^ (2 * β) + 1) ^ (1 / β)) *
              (2 * x / σSq) * Real.exp (-x ^ 2 / σSq)) ∩ Ioi 0 = Ioi 0 :=
        Set.ext fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf x h).ne', h⟩⟩
      rw [hsup, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  rw [integral_sub (integrableOn_rayleigh_second_moment hσSq)
    (integrableOn_hpaRayleigh_integrand hAsat hβ hσSq),
    integral_rayleigh_second_moment hσSq, ← hpaRayleighSecondMoment_def] at hsub_pos
  linarith

/-- Stationary Gauss-Markov variance specialization of the HPA clipping bound. -/
theorem hpaRayleighSecondMoment_stationary_le {Asat β a σuSq : ℝ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (ha : |a| < 1) (hσuSq : 0 < σuSq) :
    hpaRayleighSecondMoment Asat β (σuSq / (1 - a ^ 2)) ≤ σuSq / (1 - a ^ 2) := by
  have ha2 : a ^ 2 < 1 := by rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg a) ha two_ne_zero
  exact hpaRayleighSecondMoment_le_sigmaSq hAsat hβ (div_pos hσuSq (by linarith))

/-- Strict finite-time Rician HPA output second-moment degradation inequality:
for $A_{\mathrm{sat}} > 0$, $\beta > 0$, and $\nu^2 > 0$, the HPA output second moment is
strictly smaller than the linear second moment $a^{2n+2}(\mu_0^2 + \sigma_0^2) +
\sigma^2(1 - a^{2n+2})$. -/
theorem hpaRicianSecondMoment_lt_linear {Asat β a μ0 σ0Sq σSq : ℝ} {n : ℕ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) :
    hpaRicianSecondMoment Asat β a μ0 σ0Sq σSq n <
      a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) + σSq * (1 - a ^ (2 * n + 2)) := by
  have hf : ∀ x ∈ Ioi (0 : ℝ),
      0 < x ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x -
        (sspaAmAm Asat β x) ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x := fun x hx ↦ by
    have hx_pos : 0 < x := mem_Ioi.1 hx
    exact sub_pos.2 (mul_lt_mul_of_pos_right (sspaAmAm_sq_lt_sq hAsat hβ hx_pos)
      (ricianEnvelopePdf_pos hνSq hx_pos))
  have hint_lin := integrableOn_sq_mul_ricianEnvelopePdf (a := a) (μ0 := μ0) hνSq
  have hint_hpa := integrableOn_hpaRician_integrand (a := a) (μ0 := μ0) hAsat hβ hνSq
  have hsub_pos :
      0 < ∫ x in Ioi (0 : ℝ), (x ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x -
        (sspaAmAm Asat β x) ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint_lin.sub hint_hpa)).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hf x hx).le
    · have hsup : Function.support
          ((fun x : ℝ ↦ x ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x) -
            fun x : ℝ ↦ (sspaAmAm Asat β x) ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x) ∩
            Ioi 0 = Ioi 0 :=
        Set.ext fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf x h).ne', h⟩⟩
      rw [hsup, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  rw [integral_sub hint_lin hint_hpa, integral_rician_second_moment hνSq,
    ← hpaRicianSecondMoment_def] at hsub_pos
  linarith

/-- Finite-time Rician HPA output second-moment degradation bound against the linear second
moment. -/
theorem hpaRicianSecondMoment_le_linear {Asat β a μ0 σ0Sq σSq : ℝ} {n : ℕ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) :
    hpaRicianSecondMoment Asat β a μ0 σ0Sq σSq n ≤
      a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) + σSq * (1 - a ^ (2 * n + 2)) :=
  (hpaRicianSecondMoment_lt_linear hAsat hβ hνSq).le

/-- Strict finite-time HPA output second-moment bound against `stateSecondMoment`
(eq. (13), line 104). -/
theorem hpaRicianSecondMoment_lt_stateSecondMoment {Asat β a μ0 σ0Sq σuSq : ℝ} {n : ℕ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq) (hσuSq : 0 < σuSq) :
    hpaRicianSecondMoment Asat β a μ0 σ0Sq (stationaryStateVar a σuSq) n <
      stateSecondMoment a μ0 σ0Sq σuSq n := by
  rw [stateSecondMoment_def]
  exact hpaRicianSecondMoment_lt_linear hAsat hβ (ricianScaleSq_stationary_pos ha hσ0 hσuSq n)

/-- Finite-time HPA output second-moment bound against `stateSecondMoment`
(eq. (13), line 104). -/
theorem hpaRicianSecondMoment_le_stateSecondMoment {Asat β a μ0 σ0Sq σuSq : ℝ} {n : ℕ}
    (hAsat : 0 < Asat) (hβ : 0 < β) (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq) (hσuSq : 0 < σuSq) :
    hpaRicianSecondMoment Asat β a μ0 σ0Sq (stationaryStateVar a σuSq) n ≤
      stateSecondMoment a μ0 σ0Sq σuSq n :=
  (hpaRicianSecondMoment_lt_stateSecondMoment hAsat hβ ha hσ0 hσuSq).le

/-- Nonlinear HPA average harvested energy (eq. (30), line 188) is bounded above by linear static
harvested energy (eq. (12), line 100). -/
theorem hpaHarvestedEnergy_le_staticHarvestedEnergy
    {ζ ρ hNormSq Asat β a μ0 σ0Sq σuSq : ℝ} {n : ℕ}
    (hζ : 0 ≤ ζ) (hρ : ρ ≤ 1) (hh : 0 ≤ hNormSq) (hAsat : 0 < Asat) (hβ : 0 < β)
    (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq) (hσuSq : 0 < σuSq) :
    hpaHarvestedEnergy ζ ρ hNormSq Asat β a μ0 σ0Sq (stationaryStateVar a σuSq) n ≤
      staticHarvestedEnergy ζ ρ hNormSq a μ0 σ0Sq σuSq n := by
  rw [hpaHarvestedEnergy_def, staticHarvestedEnergy_def]
  exact mul_le_mul_of_nonneg_left
    (hpaRicianSecondMoment_le_stateSecondMoment hAsat hβ ha hσ0 hσuSq)
    (mul_nonneg (mul_nonneg hζ (sub_nonneg.2 hρ)) hh)

/-- Large-saturation linear recovery `hpaRayleighSecondMoment Asat β σSq → σSq` as
$A_{\mathrm{sat}} \to \infty$. -/
theorem tendsto_hpaRayleighSecondMoment_Asat_atTop {β σSq : ℝ}
    (hβ : 0 < β) (hσSq : 0 < σSq) :
    Tendsto (fun Asat ↦ hpaRayleighSecondMoment Asat β σSq) atTop (𝓝 σSq) := by
  have htend :
      Tendsto (fun Asat ↦ hpaRayleighSecondMoment Asat β σSq) atTop
        (𝓝 (∫ x in Ioi (0 : ℝ), x ^ 2 * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun x : ℝ ↦ x ^ 2 * (2 * x / σSq) * Real.exp (-x ^ 2 / σSq))
      (μ := volume.restrict (Ioi (0 : ℝ))) ?_ ?_ (integrableOn_rayleigh_second_moment hσSq) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Asat hAsat
      exact (integrableOn_hpaRayleigh_integrand hAsat hβ hσSq).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Asat hAsat
      refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x hx ↦ ?_
      have hx_pos : 0 < x := mem_Ioi.1 hx; rw [Real.norm_of_nonneg (by positivity)]
      exact hpaRayleigh_integrand_le hAsat hβ hσSq hx_pos.le
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x hx ↦ ?_
      have hx_pos : 0 < x := mem_Ioi.1 hx
      have hq : Tendsto (fun Asat : ℝ ↦ x ^ 2 / ((x / Asat) ^ (2 * β) + 1) ^ (1 / β))
          atTop (𝓝 (x ^ 2)) := by
        refine ((tendsto_sspaAmAm_atTop (r := x) hβ).pow 2).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with Asat hAsat
        exact sspaAmAm_sq hAsat hβ hx_pos.le
      exact (hq.mul_const (2 * x / σSq)).mul_const (Real.exp (-x ^ 2 / σSq))
  rwa [integral_rayleigh_second_moment hσSq] at htend

/-- Large-saturation linear recovery of the finite-time Rician HPA second moment (eq. (31),
line 192) to the linear second moment as $A_{\mathrm{sat}} \to \infty$. -/
theorem tendsto_hpaRicianSecondMoment_Asat_atTop {β a μ0 σ0Sq σSq : ℝ} {n : ℕ}
    (hβ : 0 < β) (hνSq : 0 < ricianScaleSq a σ0Sq σSq n) :
    Tendsto (fun Asat ↦ hpaRicianSecondMoment Asat β a μ0 σ0Sq σSq n) atTop
      (𝓝 (a ^ (2 * n + 2) * (μ0 ^ 2 + σ0Sq) + σSq * (1 - a ^ (2 * n + 2)))) := by
  have htend :
      Tendsto (fun Asat ↦ hpaRicianSecondMoment Asat β a μ0 σ0Sq σSq n) atTop
        (𝓝 (∫ x in Ioi (0 : ℝ), x ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun x : ℝ ↦ x ^ 2 * ricianEnvelopePdf a μ0 σ0Sq σSq n x)
      (μ := volume.restrict (Ioi (0 : ℝ))) ?_ ?_
      (integrableOn_sq_mul_ricianEnvelopePdf (a := a) (μ0 := μ0) hνSq) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Asat hAsat
      exact (integrableOn_hpaRician_integrand (a := a) (μ0 := μ0) hAsat hβ
        hνSq).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Asat hAsat
      refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x hx ↦ ?_
      have hx_pos : 0 < x := mem_Ioi.1 hx
      have hpdf := ricianEnvelopePdf_nonneg (a := a) (μ0 := μ0) hνSq hx_pos.le
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hpdf)]
      exact mul_le_mul_of_nonneg_right (sspaAmAm_sq_le_sq hAsat hβ hx_pos.le) hpdf
    · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun x _ ↦ ?_
      exact ((tendsto_sspaAmAm_atTop (r := x) hβ).pow 2).mul_const _
  rwa [integral_rician_second_moment hνSq] at htend

/-- Stationary Gauss-Markov specialization of large-saturation recovery: eq. (31) (line 192)
converges to `stateSecondMoment` (eq. (13), line 104) as $A_{\mathrm{sat}} \to \infty$. -/
theorem tendsto_hpaRicianSecondMoment_stationary_Asat_atTop {β a μ0 σ0Sq σuSq : ℝ} {n : ℕ}
    (hβ : 0 < β) (ha : |a| < 1) (hσ0 : 0 ≤ σ0Sq) (hσuSq : 0 < σuSq) :
    Tendsto (fun Asat ↦ hpaRicianSecondMoment Asat β a μ0 σ0Sq (stationaryStateVar a σuSq) n)
      atTop (𝓝 (stateSecondMoment a μ0 σ0Sq σuSq n)) := by
  rw [stateSecondMoment_def]
  exact tendsto_hpaRicianSecondMoment_Asat_atTop hβ
    (ricianScaleSq_stationary_pos ha hσ0 hσuSq n)

end Papers.arxiv_2110_13458

end
