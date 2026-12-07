module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "A Hybrid Zernike-Lyapunov
   Framework for Aberration-Based Statistical Wavefront Reconstruction of Chaotic Optical
   Surfaces", arXiv:2506.16847 (v1), https://arxiv.org/abs/2506.16847v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import PaperLib.Analysis.OrthogonalPolynomials.ZernikeHilbertBasis
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration

import PaperLib.Analysis.OrthogonalPolynomials.ZernikeFourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chaotic Optical Performance Metrics, Strehl Ratio Justification, and Fractal MTF

Formalization under standard Lean axioms of the optical performance metrics, end-to-end Strehl
ratio justification, and high-frequency fractal modulation transfer function scaling from Moriya
(`arXiv:2506.16847v1`):

1. **Chaotic PSF & Constants** (`\ref{eq:chaotic_psf}`–`\ref{eq:correlation_length}`):
   `totalChaoticPhase`, `chaoticPhaseVariance`, `chaoticCorrelationTime`,
   `chaoticCorrelationLength`, and `chaoticPSF`, with Fourier form and peak upper bound.
2. **Strehl Ratio & Appendix F** (`\ref{eq:chaotic_strehl}`, `\ref{eq:strehl_expansion}`,
   `\ref{sec:strehl_justification}`): `chaoticStrehl`, `chaoticStrehlPupilEnsemble`,
   `chaoticStrehl_zernikeDisk_eq_psf_ratio` on canonical `Polynomial.zernikeDiskMeasure`,
   Gaussian and independent-mode factorizations, small-amplitude pupil bounds, the half-angle
   cosine erratum witness, and end-to-end multi-mode Strehl approximation theorems
   `chaoticStrehl_end_to_end_approx` and `chaoticStrehl_zernike_end_to_end_approx`.
3. **Fractal MTF** (`\ref{eq:chaotic_mtf}`–`\ref{eq:fractal_mtf}`): `chaoticMTF`, $L^1$ bound,
   continuity, symmetry, peak bound, rescaled dilation law, high-frequency asymptotic scaling
   `chaoticMTF_highFreq_dilation_tendsto_one`, and explicit Laplace-PSF witness
   `chaoticMTF_exp_neg_abs_witness`.

## Source correspondence

- `ACH_16.tex` (`arXiv:2506.16847v1`): Sections 5.1–5.3 and
  Appendix F (`\ref{sec:strehl_justification}`).

## Formalization Notes

- Appendix F (`ACH_16.tex:2018`, `\ref{eq:strehl_expansion}`) writes
  $\cos^2(C_j / 2) = 1 - C_j^2 / 2 + \mathcal{O}(C_j^4)$, whereas
  $\cos^2(C_j / 2) = 1 - C_j^2 / 4 + \mathcal{O}(C_j^4)$ and $\cos^2(C_j) = 1 - C_j^2 +
  \mathcal{O}(C_j^4)$ (`abs_cos_half_sq_sub_quadratic_le`,
  `erratum_strehl_cos_half_quadratic_discrepancy`, `chaoticStrehl_end_to_end_approx`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_16847

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal FourierTransform NNReal Real RealInnerProductSpace Topology

private lemma volume_real_ball_unit :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  have h1 := Polynomial.zernikeDisk_zero_zero_pupil_mean_ne_zero.1
  simp only [Polynomial.zernikeDisk_zero_zero, setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [one_div, inv_mul_eq_iff_eq_mul₀ Real.pi_pos.ne', mul_one] at h1
  exact h1

/-! ### Section 1: Chaotic Point Spread Function & Normalization Constants -/

section ChaoticPSF

/-- Total pupil phase $\Phi_{\mathrm{total}} = \Phi_{\mathrm{sys}} + \Phi_{\mathrm{chaos}}$. -/
def totalChaoticPhase (Φ_sys Φ_chaos : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Φ_sys x + Φ_chaos x

/-- Definitional equation for `totalChaoticPhase`. -/
theorem totalChaoticPhase_def (Φ_sys Φ_chaos : EuclideanSpace ℝ (Fin 2) → ℝ) :
    totalChaoticPhase Φ_sys Φ_chaos = fun x ↦ Φ_sys x + Φ_chaos x := by rfl

/-- Pointwise evaluation of `totalChaoticPhase`. -/
@[simp, grind =]
theorem totalChaoticPhase_apply (Φ_sys Φ_chaos : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : totalChaoticPhase Φ_sys Φ_chaos x = Φ_sys x + Φ_chaos x := by
  rfl

/-- Reduction to systematic phase when chaotic phase vanishes. -/
theorem totalChaoticPhase_zero_chaos (Φ_sys : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : totalChaoticPhase Φ_sys 0 x = Φ_sys x := by simp

/-- Chaotic phase variance $\sigma_{\mathrm{chaos}}^2 = \langle h_{\mathrm{chaos}}^2 \rangle
(4\pi \cos\theta_i / \lambda)^2$. -/
def chaoticPhaseVariance (h_ms θ_i wavelength : ℝ) : ℝ :=
  h_ms * (4 * Real.pi * Real.cos θ_i / wavelength) ^ 2

/-- Definitional equation for `chaoticPhaseVariance`. -/
theorem chaoticPhaseVariance_def (h_ms θ_i wavelength : ℝ) :
    chaoticPhaseVariance h_ms θ_i wavelength =
      h_ms * (4 * Real.pi * Real.cos θ_i / wavelength) ^ 2 := by rfl

/-- Nonnegativity of `chaoticPhaseVariance` for `0 ≤ h_ms`. -/
theorem chaoticPhaseVariance_nonneg {h_ms : ℝ} (hh : 0 ≤ h_ms) (θ_i wavelength : ℝ) :
    0 ≤ chaoticPhaseVariance h_ms θ_i wavelength := by rw [chaoticPhaseVariance_def]; positivity

/-- Strict positivity of `chaoticPhaseVariance` when `h_ms > 0`, `cos θ_i ≠ 0`, `wavelength ≠ 0`. -/
theorem chaoticPhaseVariance_pos {h_ms θ_i wavelength : ℝ}
    (hh : 0 < h_ms) (hcos : Real.cos θ_i ≠ 0) (hw : wavelength ≠ 0) :
    0 < chaoticPhaseVariance h_ms θ_i wavelength := by
  rw [chaoticPhaseVariance_def]
  exact mul_pos hh (sq_pos_of_ne_zero (by simp [Real.pi_ne_zero, hcos, hw]))

/-- Zero-chaos reduction `chaoticPhaseVariance 0 θ_i wavelength = 0`. -/
@[simp] theorem chaoticPhaseVariance_zero (θ_i wavelength : ℝ) :
    chaoticPhaseVariance 0 θ_i wavelength = 0 := by rw [chaoticPhaseVariance_def, zero_mul]

/-- Linear scaling of `chaoticPhaseVariance` in `h_ms` and inverse-square scaling in nonzero `λ`.
-/
theorem chaoticPhaseVariance_scaling {c : ℝ} (hc : c ≠ 0) (h_ms θ_i : ℝ) {wavelength : ℝ}
    (hw : wavelength ≠ 0) :
    chaoticPhaseVariance (c * h_ms) θ_i wavelength =
      c * chaoticPhaseVariance h_ms θ_i wavelength ∧
    chaoticPhaseVariance h_ms θ_i (c * wavelength) =
      c⁻¹ ^ 2 * chaoticPhaseVariance h_ms θ_i wavelength := by
  refine ⟨by simp only [chaoticPhaseVariance_def]; ring, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero hc hw))
  simp only [chaoticPhaseVariance_def]
  field_simp [hc, hw]

/-- Chaotic correlation time $\tau_{\mathrm{corr}} = L_{\mathrm{sys}} / (v_{\mathrm{typ}}
\lambda_L)$. -/
def chaoticCorrelationTime (L_sys v_typ lam_L : ℝ) : ℝ := L_sys / (v_typ * lam_L)

/-- Definitional equation for `chaoticCorrelationTime`. -/
theorem chaoticCorrelationTime_def (L_sys v_typ lam_L : ℝ) :
    chaoticCorrelationTime L_sys v_typ lam_L = L_sys / (v_typ * lam_L) := by rfl

/-- Positivity of `chaoticCorrelationTime` for positive parameters. -/
theorem chaoticCorrelationTime_pos {L_sys v_typ lam_L : ℝ}
    (hL : 0 < L_sys) (hv : 0 < v_typ) (hlam : 0 < lam_L) :
    0 < chaoticCorrelationTime L_sys v_typ lam_L := by
  rw [chaoticCorrelationTime_def]; positivity

/-- Rescaling invariance of `chaoticCorrelationTime` under `(c * L_sys, c * lam_L)` for nonzero
`c`, `v_typ`, and `lam_L`. -/
theorem chaoticCorrelationTime_scale {c : ℝ} (hc : c ≠ 0) (L_sys : ℝ) {v_typ lam_L : ℝ}
    (hv : v_typ ≠ 0) (hlam : lam_L ≠ 0) :
    chaoticCorrelationTime (c * L_sys) v_typ (c * lam_L) =
      chaoticCorrelationTime L_sys v_typ lam_L := by
  apply mul_right_cancel₀ (mul_ne_zero hv hlam)
  simp only [chaoticCorrelationTime_def]
  field_simp [hc, hv, hlam]

/-- Chaotic spatial correlation length $\xi_{\mathrm{chaos}} = \sqrt{D_{\mathrm{eff}} /
\lambda_L}$. -/
def chaoticCorrelationLength (D_eff lam_L : ℝ) : ℝ := Real.sqrt (D_eff / lam_L)

/-- Definitional equation for `chaoticCorrelationLength`. -/
theorem chaoticCorrelationLength_def (D_eff lam_L : ℝ) :
    chaoticCorrelationLength D_eff lam_L = Real.sqrt (D_eff / lam_L) := by rfl

/-- Nonnegativity and squared identity for `chaoticCorrelationLength` when `0 ≤ D_eff` and
`0 < lam_L`. -/
theorem chaoticCorrelationLength_nonneg_and_sq {D_eff lam_L : ℝ}
    (hD : 0 ≤ D_eff) (hlam : 0 < lam_L) :
    0 ≤ chaoticCorrelationLength D_eff lam_L ∧
      chaoticCorrelationLength D_eff lam_L ^ 2 = D_eff / lam_L :=
  ⟨Real.sqrt_nonneg _, Real.sq_sqrt (div_nonneg hD hlam.le)⟩

/-- Positivity and square-root scaling of `chaoticCorrelationLength`. -/
theorem chaoticCorrelationLength_pos_and_scale {c D_eff lam_L : ℝ}
    (hD : 0 < D_eff) (hlam : 0 < lam_L) (hc : 0 ≤ c) :
    0 < chaoticCorrelationLength D_eff lam_L ∧
      chaoticCorrelationLength (c ^ 2 * D_eff) lam_L =
        c * chaoticCorrelationLength D_eff lam_L := by
  refine ⟨Real.sqrt_pos.mpr (div_pos hD hlam), ?_⟩
  rw [chaoticCorrelationLength_def, chaoticCorrelationLength_def, mul_div_assoc,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Chaotic point spread function $\mathrm{PSF}_{\mathrm{chaos}}(\xi) = \lvert \int_{B(0,1)} A(x)
e^{i \Phi(x)} e^{-i 2\pi \langle \xi, x \rangle} dx \rvert^2$. -/
def chaoticPSF (A Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
    (A x : ℂ) * Complex.exp (Complex.I * (Φ x : ℂ)) *
      Complex.exp ((-2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I)‖ ^ 2

/-- Definitional equation for `chaoticPSF`. -/
theorem chaoticPSF_def (A Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    chaoticPSF A Φ ξ = ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (A x : ℂ) * Complex.exp (Complex.I * (Φ x : ℂ)) *
        Complex.exp ((-2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I)‖ ^ 2 := by rfl

/-- Nonnegativity of `chaoticPSF`. -/
theorem chaoticPSF_nonneg (A Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ chaoticPSF A Φ ξ := by rw [chaoticPSF_def]; positivity

/-- Identification of `chaoticPSF` with the squared 2D Fourier transform `𝓕`. -/
theorem chaoticPSF_eq_norm_fourier (A Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    chaoticPSF A Φ ξ = ‖(𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
      fun x ↦ (A x : ℂ) * Complex.exp (Complex.I * (Φ x : ℂ))) ξ)‖ ^ 2 := by
  rw [chaoticPSF_def, Real.fourier_eq', ← integral_indicator measurableSet_ball]
  congr 1; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  · simp only [Set.indicator_of_mem hx, smul_eq_mul, real_inner_comm x ξ,
      mul_comm _ (Complex.exp _)]
  · simp [Set.indicator_of_notMem hx]

/-- Peak bound: for nonnegative integrable pupil amplitude `A` on the unit disk, `chaoticPSF A Φ ξ`
is bounded by the ideal zero-phase on-axis peak `chaoticPSF A 0 0`. -/
theorem chaoticPSF_le_ideal_zero {A : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ A x)
    (hA_int : IntegrableOn A (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    chaoticPSF A Φ ξ ≤ chaoticPSF A 0 0 := by
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖(A x : ℂ) * Complex.exp (Complex.I * (Φ x : ℂ)) *
        Complex.exp ((-2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I)‖)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
    refine hA_int.norm.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_one]
  have hnorm_le : ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (A x : ℂ) * Complex.exp (Complex.I * (Φ x : ℂ)) *
        Complex.exp ((-2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I)‖ ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, A x := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hnorm_int hA_int ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA_nonneg x hx),
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
      mul_one]
  have hideal : ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (A x : ℂ) * Complex.exp (Complex.I * ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ)) *
        Complex.exp ((-2 * Real.pi * inner ℝ 0 x : ℝ) * Complex.I)‖ =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, A x := by
    have hcon : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (A x : ℂ) * Complex.exp (Complex.I * ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ)) *
          Complex.exp ((-2 * Real.pi * inner ℝ 0 x : ℝ) * Complex.I)) = fun x ↦ (A x : ℂ) := by
      ext x; simp
    rw [hcon, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (setIntegral_nonneg measurableSet_ball hA_nonneg)]
  rw [chaoticPSF_def, chaoticPSF_def, hideal]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

end ChaoticPSF

/-! ### Section 2: Chaos-Modified Strehl Ratio & Appendix F Justification -/

section StrehlRatio

/-- Chaos-modified Strehl ratio $S_{\mathrm{chaos}} = \lvert \mathbb{E}_\mu[e^{i\Phi}] \rvert^2$. -/
def chaoticStrehl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Ω → ℝ) : ℝ :=
  ‖∫ ω, Complex.exp (Complex.I * (Φ ω : ℂ)) ∂μ‖ ^ 2

/-- Definitional equation for `chaoticStrehl`. -/
theorem chaoticStrehl_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Ω → ℝ) :
    chaoticStrehl μ Φ = ‖∫ ω, Complex.exp (Complex.I * (Φ ω : ℂ)) ∂μ‖ ^ 2 := by rfl

/-- Joint pupil-plus-ensemble Strehl ratio
$\lvert \langle e^{i\varphi(x,\omega)} \rangle_{\mathrm{pupil}+\mathrm{ensemble}} \rvert^2$. -/
def chaoticStrehlPupilEnsemble {Ω : Type*} [MeasurableSpace Ω]
    (μ_pupil : Measure (EuclideanSpace ℝ (Fin 2))) (P : Measure Ω)
    (Φ : EuclideanSpace ℝ (Fin 2) → Ω → ℝ) : ℝ :=
  chaoticStrehl (μ_pupil.prod P) (fun p ↦ Φ p.1 p.2)

/-- Definitional equation for `chaoticStrehlPupilEnsemble`. -/
theorem chaoticStrehlPupilEnsemble_def {Ω : Type*} [MeasurableSpace Ω]
    (μ_pupil : Measure (EuclideanSpace ℝ (Fin 2))) (P : Measure Ω)
    (Φ : EuclideanSpace ℝ (Fin 2) → Ω → ℝ) :
    chaoticStrehlPupilEnsemble μ_pupil P Φ =
      chaoticStrehl (μ_pupil.prod P) (fun p ↦ Φ p.1 p.2) := by rfl

/-- **Appendix F Step 1**: Iterated pupil-then-ensemble form of `chaoticStrehlPupilEnsemble`
on canonical `Polynomial.zernikeDiskMeasure`. -/
theorem chaoticStrehlPupilEnsemble_eq_iterated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Φ : EuclideanSpace ℝ (Fin 2) → Ω → ℝ)
    (hΦ : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × Ω ↦ Φ p.1 p.2)
      (Polynomial.zernikeDiskMeasure.prod P)) :
    chaoticStrehlPupilEnsemble Polynomial.zernikeDiskMeasure P Φ =
      ‖∫ ω, ∫ x, Complex.exp (Complex.I * (Φ x ω : ℂ)) ∂Polynomial.zernikeDiskMeasure ∂P‖ ^ 2 := by
  have hc : Continuous fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ)) := by fun_prop
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × Ω ↦
      Complex.exp (Complex.I * (Φ p.1 p.2 : ℂ))) (Polynomial.zernikeDiskMeasure.prod P) := by
    refine Integrable.of_bound (hc.comp_aestronglyMeasurable hΦ) 1
      (Eventually.of_forall fun p ↦ ?_)
    rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  rw [chaoticStrehlPupilEnsemble_def, chaoticStrehl_def, integral_prod_symm _ hint]

/-- Nonnegativity of `chaoticStrehl`. -/
theorem chaoticStrehl_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Ω → ℝ) :
    0 ≤ chaoticStrehl μ Φ := by rw [chaoticStrehl_def]; positivity

/-- Upper bound `chaoticStrehl μ Φ ≤ 1` for every probability measure `μ`. -/
theorem chaoticStrehl_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Φ : Ω → ℝ) : chaoticStrehl μ Φ ≤ 1 := by
  rw [chaoticStrehl_def]
  have h1 : ‖∫ ω, Complex.exp (Complex.I * (Φ ω : ℂ)) ∂μ‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  nlinarith [norm_nonneg (∫ ω, Complex.exp (Complex.I * (Φ ω : ℂ)) ∂μ)]

/-- Classical reduction: zero phase yields unit Strehl ratio on any probability space. -/
@[simp] theorem chaoticStrehl_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : chaoticStrehl μ 0 = 1 := by
  simp [chaoticStrehl_def]

/-- Exact equivalence between `chaoticStrehl Polynomial.zernikeDiskMeasure Φ` and the normalized
on-axis PSF ratio `chaoticPSF (fun _ ↦ 1) Φ 0 / chaoticPSF (fun _ ↦ 1) 0 0`. -/
theorem chaoticStrehl_zernikeDisk_eq_psf_ratio (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    chaoticStrehl Polynomial.zernikeDiskMeasure Φ =
      chaoticPSF (fun _ ↦ 1) Φ 0 / chaoticPSF (fun _ ↦ 1) 0 0 := by
  have hideal : chaoticPSF (fun _ ↦ 1) 0 0 = Real.pi ^ 2 := by
    rw [chaoticPSF_def]
    have hcon : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) x : ℂ)) *
          Complex.exp ((-2 * Real.pi * inner ℝ 0 x : ℝ) * Complex.I)) = fun _ ↦ (1 : ℂ) := by
      ext x; simp
    rw [hcon, setIntegral_const, volume_real_ball_unit, Complex.real_smul, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hnum : chaoticPSF (fun _ ↦ 1) Φ 0 =
      ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (Complex.I * (Φ x : ℂ))‖ ^ 2 := by
    rw [chaoticPSF_def]; congr 2
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by simp
  rw [chaoticStrehl_def, Polynomial.integral_zernikeDiskMeasure_smul, Complex.real_smul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr Real.pi_pos), one_div,
    mul_pow, inv_pow, ← div_eq_inv_mul, hnum, hideal]

private lemma normSq_cexp_neg_half (v : ℝ≥0) :
    ‖Complex.exp (-(v : ℂ) / 2)‖ ^ 2 = Real.exp (-(v : ℝ)) := by
  have hc : (-(v : ℂ) / 2) = (((-(v : ℝ) / 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hc, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add, add_halves]

/-- **Appendix F Step 2a**: Characteristic expectation of a centered Gaussian phase `N(0, v)`. -/
theorem integral_cexp_gaussianReal (v : ℝ≥0) :
    ∫ y : ℝ, Complex.exp (Complex.I * (y : ℂ)) ∂(gaussianReal 0 v) =
      Complex.exp (-(v : ℂ) / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) 1
  rw [charFun_apply_real] at h
  simpa [mul_comm Complex.I, neg_div] using h

/-- **Appendix F Step 2b**: Strehl ratio of a centered Gaussian phase variable of variance `v`. -/
theorem chaoticStrehl_gaussianReal (v : ℝ≥0) :
    chaoticStrehl (gaussianReal 0 v) id = Real.exp (-(v : ℝ)) := by
  rw [chaoticStrehl_def]
  simp_rw [id_eq, integral_cexp_gaussianReal]
  exact normSq_cexp_neg_half v

/-- **Appendix F Step 2c**: Strehl factorization under an independent Gaussian residual phase
`δφ_rand ~ N(0, v)`: `S(Φ_low + δφ_rand) = exp (-v) * S(Φ_low)`. -/
theorem chaoticStrehl_add_gaussian_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_low δφ_rand : Ω → ℝ} {v : ℝ≥0}
    (h_ind : IndepFun Φ_low δφ_rand P) (hΦ : AEMeasurable Φ_low P)
    (hδ : HasLaw δφ_rand (gaussianReal 0 v) P) :
    chaoticStrehl P (Φ_low + δφ_rand) = Real.exp (-(v : ℝ)) * chaoticStrehl P Φ_low := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have hf_cont : Continuous f := by fun_prop
  have h_prod : ∫ ω, Complex.exp (Complex.I * ((Φ_low + δφ_rand) ω : ℂ)) ∂P =
      (∫ ω, f (Φ_low ω) ∂P) * (∫ ω, f (δφ_rand ω) ∂P) := by
    have heq : (fun ω ↦ Complex.exp (Complex.I * ((Φ_low + δφ_rand) ω : ℂ))) =
        fun ω ↦ f (Φ_low ω) * f (δφ_rand ω) := by
      ext ω; simp [f, Pi.add_apply, mul_add, Complex.exp_add]
    rw [heq]
    exact (h_ind.comp hf_cont.measurable hf_cont.measurable).integral_fun_mul_eq_mul_integral
      (hf_cont.comp_aestronglyMeasurable hΦ.aestronglyMeasurable)
      (hf_cont.comp_aestronglyMeasurable hδ.aemeasurable.aestronglyMeasurable)
  have h_gauss : ∫ ω, f (δφ_rand ω) ∂P = Complex.exp (-(v : ℂ) / 2) := by
    rw [← integral_map hδ.aemeasurable hf_cont.aestronglyMeasurable, hδ.map_eq]
    exact integral_cexp_gaussianReal v
  rw [chaoticStrehl_def, h_prod, h_gauss, norm_mul, mul_pow, normSq_cexp_neg_half, mul_comm,
    chaoticStrehl_def]

/-- **Appendix F Step 3a**: At each pupil point `x`, mutually independent modal coefficients
`C : Fin M → Ω → ℝ` factor `E[exp (i ∑ C_j Z_j(x))]` into `∏ j, E[exp (i C_j Z_j(x))]`. -/
theorem integral_cexp_sum_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {C : Fin M → Ω → ℝ} (hC : iIndepFun C P) (mC : ∀ j, AEMeasurable (C j) P)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, Complex.exp (Complex.I * ∑ j : Fin M, (C j ω * Z j x : ℂ)) ∂P =
      ∏ j : Fin M, ∫ ω, Complex.exp (Complex.I * (C j ω * Z j x : ℂ)) ∂P := by
  let f : Fin M → ℝ → ℂ := fun j c ↦ Complex.exp (Complex.I * ((c : ℂ) * (Z j x : ℂ)))
  have heq : (fun ω ↦ Complex.exp (Complex.I * ∑ j : Fin M, (C j ω * Z j x : ℂ))) =
      fun ω ↦ ∏ j : Fin M, f j (C j ω) := by
    ext ω; simp [f, Finset.mul_sum, Complex.exp_sum]
  rw [heq]
  exact hC.integral_fun_prod_comp mC fun j ↦
    (by fun_prop : Continuous (f j)).aestronglyMeasurable

/-- **Appendix F Step 3b**: Pointwise Strehl factorization for mutually independent modal
coefficients `C : Fin M → Ω → ℝ`. -/
theorem chaoticStrehl_sum_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {C : Fin M → Ω → ℝ} (hC : iIndepFun C P) (mC : ∀ j, AEMeasurable (C j) P)
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    chaoticStrehl P (fun ω ↦ ∑ j : Fin M, C j ω * Z j x) =
      ∏ j : Fin M, chaoticStrehl P (fun ω ↦ C j ω * Z j x) := by
  simp only [chaoticStrehl_def, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [integral_cexp_sum_iIndepFun hC mC Z x, norm_prod, Finset.prod_pow]

/-- Combined pointwise Strehl factorization for mutually independent modal coefficients `C` and
an independent Gaussian residual `δφ_rand ~ N(0, v)`. -/
theorem chaoticStrehl_indep_modes_add_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} {C : Fin M → Ω → ℝ} {δφ_rand : Ω → ℝ} {v : ℝ≥0}
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (h_ind : IndepFun (fun ω ↦ ∑ j : Fin M, C j ω * Z j x) δφ_rand P)
    (hC : iIndepFun C P) (mC : ∀ j, AEMeasurable (C j) P)
    (hδ : HasLaw δφ_rand (gaussianReal 0 v) P) :
    chaoticStrehl P (fun ω ↦ (∑ j : Fin M, C j ω * Z j x) + δφ_rand ω) =
      Real.exp (-(v : ℝ)) * ∏ j : Fin M, chaoticStrehl P (fun ω ↦ C j ω * Z j x) := by
  have hΦ : AEMeasurable (fun ω ↦ ∑ j : Fin M, C j ω * Z j x) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (mC j).mul_const (Z j x)
  rw [show (fun ω ↦ (∑ j : Fin M, C j ω * Z j x) + δφ_rand ω) =
      (fun ω ↦ ∑ j : Fin M, C j ω * Z j x) + δφ_rand from rfl,
    chaoticStrehl_add_gaussian_indep h_ind hΦ hδ, chaoticStrehl_sum_iIndepFun hC mC Z x]

private lemma sin_sq_gap_le (t : ℝ) :
    0 ≤ t ^ 2 - Real.sin t ^ 2 ∧ t ^ 2 - Real.sin t ^ 2 ≤ t ^ 4 / 3 := by
  refine ⟨sub_nonneg.mpr Real.sin_sq_le_sq, ?_⟩
  have h1 : |t| - |Real.sin t| ≤ |t| ^ 3 / 6 :=
    (abs_sub_abs_le_abs_sub t (Real.sin t)).trans (Real.abs_sub_sin_le t)
  have h2 : |t| + |Real.sin t| ≤ 2 * |t| := by linarith [Real.abs_sin_le_abs (x := t)]
  have hmul := mul_le_mul h1 h2 (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  calc t ^ 2 - Real.sin t ^ 2 = (|t| - |Real.sin t|) * (|t| + |Real.sin t|) := by
        rw [← sq_abs t, ← sq_abs (Real.sin t)]; ring
    _ ≤ (|t| ^ 3 / 6) * (2 * |t|) := hmul
    _ = t ^ 4 / 3 := by rw [show |t| ^ 3 / 6 * (2 * |t|) = (|t| ^ 2) ^ 2 / 3 by ring, sq_abs]; ring

private lemma abs_cos_sub_quadratic_le (c : ℝ) :
    |Real.cos c - (1 - c ^ 2 / 2)| ≤ c ^ 4 / 24 := by
  have hcos : Real.cos c = 1 - 2 * Real.sin (c / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub (c / 2)
    rw [show 2 * (c / 2) = c by ring] at h; linarith
  have hgap := sin_sq_gap_le (c / 2)
  rw [show Real.cos c - (1 - c ^ 2 / 2) = 2 * ((c / 2) ^ 2 - Real.sin (c / 2) ^ 2) by
    rw [hcos]; ring, abs_of_nonneg (by linarith [hgap.1])]
  linarith [hgap.2]

private lemma norm_pupil_exp_fun_sub_quadratic_le {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {Q S : ℝ}
    (hφ_int : IntegrableOn φ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hφ_mean : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, φ x = 0)
    (hφ_quad : Real.pi⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, φ x ^ 2 = Q)
    (hφ_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |φ x| ≤ S) :
    ‖((Real.pi⁻¹ : ℂ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (Complex.I * (φ x : ℂ))) - (1 - (Q : ℂ) / 2)‖ ≤
      S ^ 3 * Real.exp S := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let f1 : EuclideanSpace ℝ (Fin 2) → ℂ := fun _ ↦ (1 : ℂ)
  let f2 : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Complex.I * (φ x : ℂ)
  let f3 : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ -((φ x : ℂ) ^ 2 / 2)
  have hf1 : IntegrableOn f1 D := integrableOn_const measure_ball_lt_top.ne
  have hf2 : IntegrableOn f2 D := hφ_int.ofReal.const_mul Complex.I
  have hφ2 : IntegrableOn (fun x ↦ φ x ^ 2) D :=
    IntegrableOn.of_bound measure_ball_lt_top
      ((continuous_pow 2).comp_aestronglyMeasurable hφ_int.aestronglyMeasurable) (S ^ 2)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd x hx) 2)
  have hf3 : IntegrableOn f3 D := (hφ2.ofReal.const_mul (-(1 / 2 : ℂ))).congr
    (Eventually.of_forall fun _ ↦ by simp [f3]; ring)
  have hexp : IntegrableOn (fun x ↦ Complex.exp (Complex.I * (φ x : ℂ))) D := by
    have hc : Continuous fun z : ℝ ↦ Complex.exp (Complex.I * (z : ℂ)) := by fun_prop
    refine IntegrableOn.of_bound measure_ball_lt_top
      (hc.comp_aestronglyMeasurable hφ_int.aestronglyMeasurable) 1
      (ae_restrict_of_forall_mem measurableSet_ball fun x _ ↦ ?_)
    rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hI1 : (Real.pi⁻¹ : ℂ) * ∫ x in D, f1 x = 1 := by
    rw [setIntegral_const, volume_real_ball_unit, Complex.real_smul, mul_one, inv_mul_cancel₀ hpi]
  have hI2 : (Real.pi⁻¹ : ℂ) * ∫ x in D, f2 x = 0 := by
    rw [integral_const_mul, integral_complex_ofReal, hφ_mean, Complex.ofReal_zero, mul_zero,
      mul_zero]
  have hI3 : (Real.pi⁻¹ : ℂ) * ∫ x in D, f3 x = -((Q : ℂ) / 2) := by
    rw [show f3 = fun x ↦ (-(1 / 2 : ℂ)) * ((φ x ^ 2 : ℝ) : ℂ) from funext fun x ↦ by
      simp [f3]; ring, integral_const_mul, integral_complex_ofReal]
    have hnormC : (Real.pi⁻¹ : ℂ) * ((∫ x in D, φ x ^ 2 : ℝ) : ℂ) = (Q : ℂ) := by
      exact_mod_cast hφ_quad
    linear_combination (-(1 / 2 : ℂ)) * hnormC
  have hf12 : IntegrableOn (fun x ↦ f1 x + f2 x) D := hf1.add hf2
  have hf123 : IntegrableOn (fun x ↦ f1 x + f2 x + f3 x) D := hf12.add hf3
  have hrem_int : IntegrableOn
      (fun x ↦ Complex.exp (Complex.I * (φ x : ℂ)) - (f1 x + f2 x + f3 x)) D :=
    hexp.sub hf123
  have hrem : ((Real.pi⁻¹ : ℂ) * ∫ x in D, Complex.exp (Complex.I * (φ x : ℂ))) -
      (1 - (Q : ℂ) / 2) = (Real.pi⁻¹ : ℂ) * ∫ x in D,
        (Complex.exp (Complex.I * (φ x : ℂ)) - (f1 x + f2 x + f3 x)) := by
    rw [integral_sub hexp hf123, integral_add hf12 hf3, integral_add hf1 hf2,
      mul_sub, mul_add, mul_add, hI1, hI2, hI3]; ring
  have hbound : ∀ x ∈ D, ‖Complex.exp (Complex.I * (φ x : ℂ)) -
      (f1 x + f2 x + f3 x)‖ ≤ S ^ 3 * Real.exp S := fun x hx ↦ by
    let z : ℂ := Complex.I * (φ x : ℂ)
    have hsum : ∑ m ∈ Finset.range 3, z ^ m / m.factorial = f1 x + f2 x + f3 x := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [f1, f2, f3, z, Nat.factorial, mul_pow, Complex.I_sq]; ring
    have hzle : ‖z‖ ≤ S := by
      have hz : ‖z‖ = |φ x| := by simp [z, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      rw [hz]; exact hφ_bdd x hx
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hφ_bdd 0 (Metric.mem_ball_self zero_lt_one))
    rw [← hsum]
    exact (Complex.norm_exp_sub_sum_le_norm_mul_exp z 3).trans (by gcongr)
  rw [hrem, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc Real.pi⁻¹ * ‖∫ x in D, (Complex.exp (Complex.I * (φ x : ℂ)) -
        (f1 x + f2 x + f3 x))‖
      ≤ Real.pi⁻¹ * ∫ x in D,
          ‖Complex.exp (Complex.I * (φ x : ℂ)) - (f1 x + f2 x + f3 x)‖ := by
        gcongr; exact norm_integral_le_integral_norm _
    _ ≤ Real.pi⁻¹ * ∫ _x in D, S ^ 3 * Real.exp S :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hrem_int.norm (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball hbound) (inv_nonneg.mpr Real.pi_pos.le)
    _ = S ^ 3 * Real.exp S := by
        rw [setIntegral_const, volume_real_ball_unit, smul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ Real.pi_pos.ne', one_mul]

/-- **Appendix F Step 4a**: Small-amplitude quadratic pupil-average error bound via the third-order
complex exponential Taylor bound `Complex.norm_exp_sub_sum_le_norm_mul_exp`. -/
theorem norm_pupil_exp_sub_quadratic_le {Z : EuclideanSpace ℝ (Fin 2) → ℝ} {B : ℝ}
    (hZ_int : IntegrableOn Z (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hZ_mean : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Z x = 0)
    (hZ_norm : Real.pi⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Z x ^ 2 = 1)
    (hZ_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |Z x| ≤ B) (c : ℝ) :
    ‖((Real.pi⁻¹ : ℂ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (Complex.I * (c : ℂ) * (Z x : ℂ))) - (1 - (c : ℂ) ^ 2 / 2)‖ ≤
      B ^ 3 * Real.exp (|c| * B) * |c| ^ 3 := by
  have hmean : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, c * Z x = 0 := by
    rw [integral_const_mul, hZ_mean, mul_zero]
  have hquad : Real.pi⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (c * Z x) ^ 2 = c ^ 2 := by
    simp_rw [mul_pow, integral_const_mul]
    rw [mul_left_comm Real.pi⁻¹, hZ_norm, mul_one]
  have hbdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |c * Z x| ≤ |c| * B :=
    fun x hx ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hZ_bdd x hx) (abs_nonneg c)
  have h := norm_pupil_exp_fun_sub_quadratic_le (hZ_int.const_mul c) hmean hquad hbdd
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (c : ℂ) * (Z x : ℂ))) =
      fun x ↦ Complex.exp (Complex.I * ((c * Z x : ℝ) : ℂ)) := by
    ext x; simp [mul_assoc]
  rw [heq, ← Complex.ofReal_pow]
  refine h.trans_eq ?_
  ring

/-- **Appendix F Step 4b**: Small-amplitude cosine approximation error for a normalized mode. -/
theorem norm_pupil_exp_sub_cos_le {Z : EuclideanSpace ℝ (Fin 2) → ℝ} {B : ℝ}
    (hZ_int : IntegrableOn Z (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hZ_mean : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Z x = 0)
    (hZ_norm : Real.pi⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Z x ^ 2 = 1)
    (hZ_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |Z x| ≤ B) (c : ℝ) :
    ‖((Real.pi⁻¹ : ℂ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (Complex.I * (c : ℂ) * (Z x : ℂ))) - (Real.cos c : ℂ)‖ ≤
      (B ^ 3 * Real.exp (|c| * B) + |c| / 24) * |c| ^ 3 := by
  set w : ℂ := (Real.pi⁻¹ : ℂ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
    Complex.exp (Complex.I * (c : ℂ) * (Z x : ℂ))
  let q : ℂ := 1 - (c : ℂ) ^ 2 / 2
  have h1 : ‖w - q‖ ≤ B ^ 3 * Real.exp (|c| * B) * |c| ^ 3 :=
    norm_pupil_exp_sub_quadratic_le hZ_int hZ_mean hZ_norm hZ_bdd c
  have h2 : ‖q - (Real.cos c : ℂ)‖ ≤ |c| ^ 4 / 24 := by
    have hc4 : c ^ 4 = |c| ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
    rw [show q - (Real.cos c : ℂ) = (((1 - c ^ 2 / 2 - Real.cos c : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, ← hc4]
    exact abs_cos_sub_quadratic_le c
  calc ‖w - (Real.cos c : ℂ)‖
      ≤ ‖w - q‖ + ‖q - (Real.cos c : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub w q (Real.cos c : ℂ)
    _ ≤ B ^ 3 * Real.exp (|c| * B) * |c| ^ 3 + |c| ^ 4 / 24 := add_le_add h1 h2
    _ = (B ^ 3 * Real.exp (|c| * B) + |c| / 24) * |c| ^ 3 := by
        rw [show |c| ^ 4 = |c| * |c| ^ 3 by ring]; ring

/-- **Appendix F Step 4c**: Squared-modulus pupil Strehl bound against `cos(c)^2`. -/
theorem abs_normSq_pupil_exp_sub_cos_sq_le {Z : EuclideanSpace ℝ (Fin 2) → ℝ} {B : ℝ}
    (hZ_int : IntegrableOn Z (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hZ_mean : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Z x = 0)
    (hZ_norm : Real.pi⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Z x ^ 2 = 1)
    (hZ_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |Z x| ≤ B) (c : ℝ) :
    |‖(Real.pi⁻¹ : ℂ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (Complex.I * (c : ℂ) * (Z x : ℂ))‖ ^ 2 - (Real.cos c) ^ 2| ≤
      2 * (B ^ 3 * Real.exp (|c| * B) + |c| / 24) * |c| ^ 3 := by
  set w : ℂ := (Real.pi⁻¹ : ℂ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
    Complex.exp (Complex.I * (c : ℂ) * (Z x : ℂ))
  have hw_le : ‖w‖ ≤ 1 := by
    rw [show w = (Real.pi⁻¹ : ℂ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (Complex.I * (c : ℂ) * (Z x : ℂ)) from rfl,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hint_le : ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (Complex.I * (c : ℂ) * (Z x : ℂ))‖ ≤ Real.pi := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      have hcon : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖Complex.exp (Complex.I * (c : ℂ) * (Z x : ℂ))‖) = fun _ ↦ (1 : ℝ) := funext fun x ↦ by
        rw [show Complex.I * (c : ℂ) * (Z x : ℂ) = ((c * Z x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [hcon, setIntegral_const, volume_real_ball_unit, smul_eq_mul, mul_one]
    calc Real.pi⁻¹ * ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Complex.exp (Complex.I * (c : ℂ) * (Z x : ℂ))‖
        ≤ Real.pi⁻¹ * Real.pi := by gcongr
      _ = 1 := inv_mul_cancel₀ Real.pi_pos.ne'
  have hdiff : |‖w‖ ^ 2 - (Real.cos c) ^ 2| =
      abs (‖w‖ - |Real.cos c|) * (‖w‖ + |Real.cos c|) := by
    rw [← sq_abs (Real.cos c), sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg w) (abs_nonneg _)), mul_comm]
  have hsub_le : abs (‖w‖ - |Real.cos c|) ≤ ‖w - (Real.cos c : ℂ)‖ := by
    rw [show |Real.cos c| = ‖(Real.cos c : ℂ)‖ by rw [Complex.norm_real, Real.norm_eq_abs]]
    exact abs_norm_sub_norm_le w (Real.cos c : ℂ)
  have hsum_le : ‖w‖ + |Real.cos c| ≤ 2 := by linarith [Real.abs_cos_le_one c]
  have hcos_err : ‖w - (Real.cos c : ℂ)‖ ≤
      (B ^ 3 * Real.exp (|c| * B) + |c| / 24) * |c| ^ 3 :=
    norm_pupil_exp_sub_cos_le hZ_int hZ_mean hZ_norm hZ_bdd c
  calc |‖w‖ ^ 2 - (Real.cos c) ^ 2|
      = abs (‖w‖ - |Real.cos c|) * (‖w‖ + |Real.cos c|) := hdiff
    _ ≤ ‖w - (Real.cos c : ℂ)‖ * 2 := by gcongr
    _ ≤ (B ^ 3 * Real.exp (|c| * B) + |c| / 24) * |c| ^ 3 * 2 := by gcongr
    _ = 2 * (B ^ 3 * Real.exp (|c| * B) + |c| / 24) * |c| ^ 3 := by ring

/-- Specialization of the pupil small-amplitude Strehl bound to any valid non-piston Zernike mode
`Polynomial.zernikeDisk n m` with `(n, m) ≠ (0, 0)`. -/
theorem abs_normSq_pupil_exp_zernikeDisk_sub_cos_sq_le {n : ℕ} {m : ℤ}
    (hne : (n, m) ≠ (0, 0)) (hm : m.natAbs ≤ n) (heven : (n - m.natAbs) % 2 = 0) (c : ℝ) :
    |‖(Real.pi⁻¹ : ℂ) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Complex.exp (Complex.I * (c : ℂ) * (Polynomial.zernikeDisk n m x : ℂ))‖ ^ 2 -
        (Real.cos c) ^ 2| ≤
      2 * (Polynomial.zernikeNormConst n m ^ 3 *
        Real.exp (|c| * Polynomial.zernikeNormConst n m) + |c| / 24) * |c| ^ 3 := by
  have hZ_int : IntegrableOn (Polynomial.zernikeDisk n m)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    simpa [Polynomial.zernikeDisk_zero_zero] using Polynomial.integrableOn_zernikeDisk_mul n 0 m 0
  have hZ_norm : Real.pi⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeDisk n m x ^ 2 = 1 := by
    have hmul := Polynomial.integral_zernikeDisk_mul hm heven hm heven
    simp only [↓reduceIte, one_div] at hmul; simpa [sq] using hmul
  exact abs_normSq_pupil_exp_sub_cos_sq_le hZ_int
    (Polynomial.integral_zernikeDisk_eq_zero_of_ne_zero hne) hZ_norm
    (fun _ hx ↦ Polynomial.abs_zernikeDisk_le n m (Metric.ball_subset_closedBall hx)) c

/-- Exact half-angle quadratic approximation bound:
`|(cos (c / 2))^2 - (1 - c^2 / 4)| ≤ c^4 / 48`. -/
theorem abs_cos_half_sq_sub_quadratic_le (c : ℝ) :
    |(Real.cos (c / 2)) ^ 2 - (1 - c ^ 2 / 4)| ≤ c ^ 4 / 48 := by
  have hgap := sin_sq_gap_le (c / 2)
  rw [show (Real.cos (c / 2)) ^ 2 - (1 - c ^ 2 / 4) = (c / 2) ^ 2 - Real.sin (c / 2) ^ 2 by
    linarith [Real.cos_sq_add_sin_sq (c / 2)], abs_of_nonneg hgap.1]
  linarith [hgap.2]

/-- **Source erratum witness** (`ACH_16.tex:2018`): Appendix F states
$\cos^2(C_j / 2) = 1 - \frac{1}{2} C_j^2 + \mathcal{O}(C_j^4)$, whereas the true expansion is
$\cos^2(C_j / 2) = 1 - \frac{1}{4} C_j^2 + \mathcal{O}(C_j^4)$ (witnessed at $c = 1/2$). -/
theorem erratum_strehl_cos_half_quadratic_discrepancy :
    (∀ c : ℝ, |(Real.cos (c / 2)) ^ 2 - (1 - c ^ 2 / 4)| ≤ c ^ 4 / 16) ∧
      (Real.cos (1 / 4 : ℝ)) ^ 2 - (1 - (1 / 2 : ℝ) ^ 2 / 2) > 1 / 20 := by
  refine ⟨fun c ↦ ?_, ?_⟩
  · have h := abs_cos_half_sq_sub_quadratic_le c
    have hc4 : 0 ≤ c ^ 4 := by positivity
    linarith
  · have hlb := (abs_sub_le_iff.mp (abs_cos_half_sq_sub_quadratic_le (1 / 2))).2
    norm_num at hlb ⊢; linarith

/-- **Appendix F Exact Factorization**: For deterministic modal amplitudes `c : Fin M → ℝ` and
an independent centered Gaussian residual phase `δφ_rand ~ N(0, v)`, `chaoticStrehlPupilEnsemble`
factors into `exp(-v)` times the squared pupil characteristic expectation. -/
theorem chaoticStrehlPupilEnsemble_add_gaussian_const_modes {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {δφ_rand : Ω → ℝ} {v : ℝ≥0}
    (hδ : HasLaw δφ_rand (gaussianReal 0 v) P) {M : ℕ}
    (Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hZ_meas : ∀ j, AEStronglyMeasurable (Z j) (volume.restrict (Metric.ball 0 1)))
    (c : Fin M → ℝ) :
    chaoticStrehlPupilEnsemble Polynomial.zernikeDiskMeasure P
        (fun x ω ↦ (∑ j : Fin M, c j * Z j x) + δφ_rand ω) =
      Real.exp (-(v : ℝ)) *
        ‖∫ x, Complex.exp (Complex.I * (∑ j : Fin M, c j * Z j x : ℝ))
          ∂Polynomial.zernikeDiskMeasure‖ ^ 2 := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∑ j : Fin M, c j * Z j x
  have hφ_ball : AEStronglyMeasurable φ (volume.restrict (Metric.ball 0 1)) :=
    Finset.aemeasurable_fun_sum Finset.univ
      (fun j _ ↦ (hZ_meas j).aemeasurable.const_mul (c j)) |>.aestronglyMeasurable
  have hφ_disk : AEStronglyMeasurable φ Polynomial.zernikeDiskMeasure := by
    rw [Polynomial.zernikeDiskMeasure_def]
    exact hφ_ball.smul_measure _
  have hΦ_meas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × Ω ↦ φ p.1 + δφ_rand p.2)
      (Polynomial.zernikeDiskMeasure.prod P) :=
    (hφ_disk.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).add
      (hδ.aemeasurable.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  rw [chaoticStrehlPupilEnsemble_eq_iterated P _ hΦ_meas]
  have hinner : ∀ ω : Ω,
      (∫ x, Complex.exp (Complex.I * (((∑ j : Fin M, c j * Z j x) + δφ_rand ω : ℝ) : ℂ))
        ∂Polynomial.zernikeDiskMeasure) =
      (∫ x, Complex.exp (Complex.I * ((∑ j : Fin M, c j * Z j x : ℝ) : ℂ))
        ∂Polynomial.zernikeDiskMeasure) *
        Complex.exp (Complex.I * (δφ_rand ω : ℂ)) := fun ω ↦ by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (Complex.I * (((∑ j : Fin M, c j * Z j x) + δφ_rand ω : ℝ) : ℂ))) =
        fun x ↦ Complex.exp (Complex.I * ((∑ j : Fin M, c j * Z j x : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (δφ_rand ω : ℂ)) := by
      ext x; rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    rw [heq, integral_mul_const]
  simp_rw [hinner, integral_const_mul]
  have hgauss : ∫ ω, Complex.exp (Complex.I * (δφ_rand ω : ℂ)) ∂P =
      Complex.exp (-(v : ℂ) / 2) := by
    have hc : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) := by fun_prop
    rw [← integral_map hδ.aemeasurable hc.aestronglyMeasurable, hδ.map_eq]
    exact integral_cexp_gaussianReal v
  rw [hgauss, norm_mul, mul_pow, normSq_cexp_neg_half, mul_comm]

private lemma abs_prod_one_sub_sub_one_sub_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha2 : ∀ i ∈ s, a i ≤ 2) :
    |∏ i ∈ s, (1 - a i) - (1 - ∑ i ∈ s, a i)| ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert x s hx ih =>
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx2 : a x ≤ 2 := ha2 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have hs2 : ∀ i ∈ s, a i ≤ 2 := fun i hi ↦ ha2 i (Finset.mem_insert_of_mem hi)
    have hS0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    have hx1 : |1 - a x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hid : (1 - a x) * ∏ i ∈ s, (1 - a i) - (1 - (a x + ∑ i ∈ s, a i)) =
        (1 - a x) * (∏ i ∈ s, (1 - a i) - (1 - ∑ i ∈ s, a i)) + a x * ∑ i ∈ s, a i := by ring
    rw [hid]
    calc |(1 - a x) * (∏ i ∈ s, (1 - a i) - (1 - ∑ i ∈ s, a i)) + a x * ∑ i ∈ s, a i|
        ≤ |(1 - a x) * (∏ i ∈ s, (1 - a i) - (1 - ∑ i ∈ s, a i))| + |a x * ∑ i ∈ s, a i| :=
          abs_add_le _ _
      _ = |1 - a x| * |∏ i ∈ s, (1 - a i) - (1 - ∑ i ∈ s, a i)| + a x * ∑ i ∈ s, a i := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hx0 hS0)]
      _ ≤ 1 * (∑ i ∈ s, a i) ^ 2 + a x * ∑ i ∈ s, a i :=
          add_le_add (mul_le_mul hx1 (ih hs0 hs2) (abs_nonneg _) zero_le_one) le_rfl
      _ ≤ (a x + ∑ i ∈ s, a i) ^ 2 := by nlinarith [sq_nonneg (a x), mul_nonneg hx0 hS0]

private lemma abs_prod_le_one {ι : Type*} (s : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ s, |u i| ≤ 1) :
    |∏ i ∈ s, u i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, abs_mul]
    exact (mul_le_mul (hu x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, |u i| ≤ 1) (hv : ∀ i ∈ s, |v i| ≤ 1) :
    |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i - v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hs_u : ∀ i ∈ s, |u i| ≤ 1 := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hs_v : ∀ i ∈ s, |v i| ≤ 1 := fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hid : u x * ∏ i ∈ s, u i - v x * ∏ i ∈ s, v i =
        (u x - v x) * ∏ i ∈ s, u i + v x * (∏ i ∈ s, u i - ∏ i ∈ s, v i) := by ring
    rw [hid]
    calc |(u x - v x) * ∏ i ∈ s, u i + v x * (∏ i ∈ s, u i - ∏ i ∈ s, v i)|
        ≤ |(u x - v x) * ∏ i ∈ s, u i| + |v x * (∏ i ∈ s, u i - ∏ i ∈ s, v i)| :=
          abs_add_le _ _
      _ = |u x - v x| * |∏ i ∈ s, u i| + |v x| * |∏ i ∈ s, u i - ∏ i ∈ s, v i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |u x - v x| * 1 + 1 * ∑ i ∈ s, |u i - v i| :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_prod_le_one s u hs_u) (abs_nonneg _))
            (mul_le_mul (hv x (Finset.mem_insert_self x s)) (ih hs_u hs_v) (abs_nonneg _)
              zero_le_one)
      _ = |u x - v x| + ∑ i ∈ s, |u i - v i| := by ring

private lemma disk_sum_sq_eq {M : ℕ} (c : Fin M → ℝ)
    {Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ} {B : Fin M → ℝ}
    (hZ_int : ∀ j, IntegrableOn (Z j) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hZ_orth : ∀ j k, Real.pi⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j x * Z k x = if j = k then 1 else 0)
    (hZ_bdd : ∀ j, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |Z j x| ≤ B j) :
    Real.pi⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∑ j : Fin M, c j * Z j x) ^ 2 = ∑ j : Fin M, c j ^ 2 := by
  classical
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hB0 : ∀ j, 0 ≤ B j := fun j ↦
    (abs_nonneg _).trans (hZ_bdd j 0 (Metric.mem_ball_self zero_lt_one))
  have hint_jk : ∀ j k, IntegrableOn (fun x ↦ (c j * c k) * (Z j x * Z k x)) D := fun j k ↦ by
    refine (IntegrableOn.of_bound measure_ball_lt_top
      ((hZ_int j).aestronglyMeasurable.mul (hZ_int k).aestronglyMeasurable) (B j * B k)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_)).const_mul (c j * c k)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul (hZ_bdd j x hx) (hZ_bdd k x hx) (abs_nonneg _) (hB0 j)
  have hexp : (fun x ↦ (∑ j : Fin M, c j * Z j x) ^ 2) =
      fun x ↦ ∑ j : Fin M, ∑ k : Fin M, (c j * c k) * (Z j x * Z k x) := funext fun x ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ
    fun k _ ↦ hint_jk j k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint_jk j k, Finset.mul_sum]
  have hrow : ∀ k : Fin M,
      Real.pi⁻¹ * ∫ x in D, (c j * c k) * (Z j x * Z k x) =
        if k = j then c j ^ 2 else 0 := fun k ↦ by
    rw [integral_const_mul, mul_left_comm, hZ_orth j k]
    by_cases hjk : k = j
    · subst hjk; simp only [↓reduceIte]; ring
    · have hne : j ≠ k := Ne.symm hjk
      simp [hne, hjk]
  simp_rw [hrow]
  rw [Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- **End-to-End Appendix F Strehl Approximation** (`\ref{eq:strehl_expansion}`,
`\ref{sec:strehl_justification}`): Combines Steps 1–4 (Gaussian residual factorization, order-3
pupil Taylor expansion, cross-term orthogonality, and telescoping product bounds) to bound the
deviation of `chaoticStrehlPupilEnsemble` from $\exp(-\sigma_{\mathrm{chaos}}^2) \prod_j
\cos^2(c_j)$ (repairing Eq. `(915)`'s $\cos^2(C_j / 2)$). -/
theorem chaoticStrehl_end_to_end_approx {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {δφ_rand : Ω → ℝ} {v : ℝ≥0}
    (hδ : HasLaw δφ_rand (gaussianReal 0 v) P) {M : ℕ}
    {Z : Fin M → EuclideanSpace ℝ (Fin 2) → ℝ} {B : Fin M → ℝ}
    (hZ_int : ∀ j, IntegrableOn (Z j) (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hZ_mean : ∀ j, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Z j x = 0)
    (hZ_orth : ∀ j k, Real.pi⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Z j x * Z k x = if j = k then 1 else 0)
    (hZ_bdd : ∀ j, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |Z j x| ≤ B j)
    {c : Fin M → ℝ} (hc : ∀ j, |c j| ≤ 2) :
    |chaoticStrehlPupilEnsemble Polynomial.zernikeDiskMeasure P
        (fun x ω ↦ (∑ j : Fin M, c j * Z j x) + δφ_rand ω) -
      Real.exp (-(v : ℝ)) * ∏ j : Fin M, (Real.cos (c j)) ^ 2| ≤
      Real.exp (-(v : ℝ)) * 2 *
        ((∑ j : Fin M, |c j| * B j) ^ 3 * Real.exp (∑ j : Fin M, |c j| * B j) +
          (∑ j : Fin M, c j ^ 2) ^ 2 / 4 + ∑ j : Fin M, c j ^ 4 / 24) := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ∑ j : Fin M, c j * Z j x
  let S₁ : ℝ := ∑ j : Fin M, |c j| * B j
  let w : ℂ := ∫ x, Complex.exp (Complex.I * (φ x : ℂ)) ∂Polynomial.zernikeDiskMeasure
  let q_sum : ℂ := 1 - ((∑ j : Fin M, c j ^ 2 : ℝ) : ℂ) / 2
  let q_prod : ℂ := ((∏ j : Fin M, (1 - c j ^ 2 / 2) : ℝ) : ℂ)
  let cos_prod : ℂ := ((∏ j : Fin M, Real.cos (c j) : ℝ) : ℂ)
  have hφ_int : IntegrableOn φ D :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hZ_int j).const_mul (c j)
  have hφ_mean : ∫ x in D, φ x = 0 := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hZ_int j).const_mul (c j)]
    simp_rw [integral_const_mul, hZ_mean, mul_zero, Finset.sum_const_zero]
  have hφ_quad : Real.pi⁻¹ * ∫ x in D, φ x ^ 2 = ∑ j : Fin M, c j ^ 2 :=
    disk_sum_sq_eq c hZ_int hZ_orth hZ_bdd
  have hφ_bdd : ∀ x ∈ D, |φ x| ≤ S₁ := fun x hx ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hZ_bdd j x hx) (abs_nonneg _))
  have hw_eq : w = (Real.pi⁻¹ : ℂ) * ∫ x in D, Complex.exp (Complex.I * (φ x : ℂ)) := by
    dsimp [w]
    rw [Polynomial.integral_zernikeDiskMeasure_smul, Complex.real_smul, one_div,
      Complex.ofReal_inv]
  have hw_qsum : ‖w - q_sum‖ ≤ S₁ ^ 3 * Real.exp S₁ := by
    rw [hw_eq]
    exact norm_pupil_exp_fun_sub_quadratic_le hφ_int hφ_mean hφ_quad hφ_bdd
  have hc_sq2 : ∀ j ∈ (Finset.univ : Finset (Fin M)), c j ^ 2 / 2 ≤ 2 := fun j _ ↦ by
    have h1 : |c j| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
    rw [sq_abs] at h1; linarith
  have hqsum_qprod : ‖q_sum - q_prod‖ ≤ (∑ j : Fin M, c j ^ 2) ^ 2 / 4 := by
    have hdiv : (∑ j : Fin M, c j ^ 2) / 2 = ∑ j : Fin M, c j ^ 2 / 2 := Finset.sum_div _ _ _
    have hdiff : q_sum - q_prod =
        (((1 - ∑ j : Fin M, c j ^ 2 / 2) - ∏ j : Fin M, (1 - c j ^ 2 / 2) : ℝ) : ℂ) := by
      simp only [q_sum, q_prod, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum,
        Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, Finset.sum_div]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    refine (abs_prod_one_sub_sub_one_sub_sum_le Finset.univ (fun j ↦ c j ^ 2 / 2)
      (fun _ _ ↦ by positivity) hc_sq2).trans_eq ?_
    rw [← hdiv]; ring
  have hqprod_cos : ‖q_prod - cos_prod‖ ≤ ∑ j : Fin M, c j ^ 4 / 24 := by
    have hdiff : q_prod - cos_prod =
        (((∏ j : Fin M, (1 - c j ^ 2 / 2)) - ∏ j : Fin M, Real.cos (c j) : ℝ) : ℂ) := by
      simp only [q_prod, cos_prod, Complex.ofReal_sub]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_prod_sub_prod_le Finset.univ (fun j ↦ 1 - c j ^ 2 / 2) (fun j ↦ Real.cos (c j))
      (fun j hj ↦ abs_le.mpr ⟨by linarith [hc_sq2 j hj], by linarith [sq_nonneg (c j)]⟩)
      (fun j _ ↦ Real.abs_cos_le_one (c j))).trans ?_
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [abs_sub_comm]; exact abs_cos_sub_quadratic_le (c j)
  have hw_cos : ‖w - cos_prod‖ ≤
      S₁ ^ 3 * Real.exp S₁ + (∑ j : Fin M, c j ^ 2) ^ 2 / 4 + ∑ j : Fin M, c j ^ 4 / 24 := by
    calc ‖w - cos_prod‖
        ≤ ‖w - q_sum‖ + ‖q_sum - cos_prod‖ := norm_sub_le_norm_sub_add_norm_sub w q_sum cos_prod
      _ ≤ ‖w - q_sum‖ + (‖q_sum - q_prod‖ + ‖q_prod - cos_prod‖) :=
          add_le_add_right (norm_sub_le_norm_sub_add_norm_sub q_sum q_prod cos_prod) _
      _ ≤ S₁ ^ 3 * Real.exp S₁ + (∑ j : Fin M, c j ^ 2) ^ 2 / 4 + ∑ j : Fin M, c j ^ 4 / 24 := by
          linarith
  have hw_le1 : ‖w‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
  have hcos_le1 : ‖cos_prod‖ ≤ 1 := by
    dsimp [cos_prod]; rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_prod_le_one Finset.univ (fun j ↦ Real.cos (c j)) fun j _ ↦ Real.abs_cos_le_one (c j)
  have hcos_sq : ‖cos_prod‖ ^ 2 = ∏ j : Fin M, (Real.cos (c j)) ^ 2 := by
    dsimp [cos_prod]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.prod_pow]
  have hsq_diff : |‖w‖ ^ 2 - ∏ j : Fin M, (Real.cos (c j)) ^ 2| ≤
      2 * (S₁ ^ 3 * Real.exp S₁ + (∑ j : Fin M, c j ^ 2) ^ 2 / 4 + ∑ j : Fin M, c j ^ 4 / 24) := by
    rw [← hcos_sq]
    have hdiff : |‖w‖ ^ 2 - ‖cos_prod‖ ^ 2| = abs (‖w‖ - ‖cos_prod‖) * (‖w‖ + ‖cos_prod‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg w) (norm_nonneg cos_prod)),
        mul_comm]
    calc |‖w‖ ^ 2 - ‖cos_prod‖ ^ 2|
        = abs (‖w‖ - ‖cos_prod‖) * (‖w‖ + ‖cos_prod‖) := hdiff
      _ ≤ ‖w - cos_prod‖ * 2 :=
          mul_le_mul (abs_norm_sub_norm_le w cos_prod) (by linarith)
            (add_nonneg (norm_nonneg w) (norm_nonneg cos_prod)) (norm_nonneg _)
      _ ≤ 2 * (S₁ ^ 3 * Real.exp S₁ + (∑ j : Fin M, c j ^ 2) ^ 2 / 4 + ∑ j : Fin M, c j ^ 4 / 24) :=
          by linarith
  rw [chaoticStrehlPupilEnsemble_add_gaussian_const_modes P hδ Z
      (fun j ↦ (hZ_int j).aestronglyMeasurable) c,
    show Real.exp (-(v : ℝ)) * ‖w‖ ^ 2 - Real.exp (-(v : ℝ)) * ∏ j : Fin M, (Real.cos (c j)) ^ 2 =
      Real.exp (-(v : ℝ)) * (‖w‖ ^ 2 - ∏ j : Fin M, (Real.cos (c j)) ^ 2) by ring,
    abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hsq_diff (Real.exp_pos _).le

/-- Specialization of `chaoticStrehl_end_to_end_approx` to any family of distinct valid
non-piston Cartesian Zernike modes `Polynomial.zernikeDisk`. -/
theorem chaoticStrehl_zernike_end_to_end_approx {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {δφ_rand : Ω → ℝ} {v : ℝ≥0}
    (hδ : HasLaw δφ_rand (gaussianReal 0 v) P) {M : ℕ}
    (modes : Fin M → Polynomial.ValidZernikeIndex)
    (hne_zero : ∀ j, (modes j).1 ≠ (0, 0)) (hinj : Function.Injective modes)
    {c : Fin M → ℝ} (hc : ∀ j, |c j| ≤ 2) :
    |chaoticStrehlPupilEnsemble Polynomial.zernikeDiskMeasure P
        (fun x ω ↦ (∑ j : Fin M, c j * Polynomial.zernikeDisk (modes j).1.1 (modes j).1.2 x) +
          δφ_rand ω) -
      Real.exp (-(v : ℝ)) * ∏ j : Fin M, (Real.cos (c j)) ^ 2| ≤
      Real.exp (-(v : ℝ)) * 2 *
        ((∑ j : Fin M, |c j| * Polynomial.zernikeNormConst (modes j).1.1 (modes j).1.2) ^ 3 *
          Real.exp
            (∑ j : Fin M, |c j| * Polynomial.zernikeNormConst (modes j).1.1 (modes j).1.2) +
          (∑ j : Fin M, c j ^ 2) ^ 2 / 4 + ∑ j : Fin M, c j ^ 4 / 24) := by
  have hZ_int : ∀ j, IntegrableOn (Polynomial.zernikeDisk (modes j).1.1 (modes j).1.2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun j ↦ by
    simpa [Polynomial.zernikeDisk_zero_zero] using
      Polynomial.integrableOn_zernikeDisk_mul (modes j).1.1 0 (modes j).1.2 0
  have hZ_orth : ∀ j k, Real.pi⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeDisk (modes j).1.1 (modes j).1.2 x *
        Polynomial.zernikeDisk (modes k).1.1 (modes k).1.2 x = if j = k then 1 else 0 :=
    fun j k ↦ by
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte]
        have hv := (Polynomial.validZernikeIndex_iff _ _).mp (modes j).2
        have hmul := Polynomial.integral_zernikeDisk_mul hv.1 hv.2 hv.1 hv.2
        simpa only [↓reduceIte, one_div] using hmul
      · have hne : (modes j).1 ≠ (modes k).1 := fun h ↦ hjk (hinj (Subtype.ext h))
        simp only [hjk, ↓reduceIte]
        simpa only [one_div] using Polynomial.integral_zernikeDisk_mul_eq_zero hne
  exact chaoticStrehl_end_to_end_approx P hδ hZ_int
    (fun j ↦ Polynomial.integral_zernikeDisk_eq_zero_of_ne_zero (hne_zero j)) hZ_orth
    (fun j _ hx ↦ Polynomial.abs_zernikeDisk_le (modes j).1.1 (modes j).1.2
      (Metric.ball_subset_closedBall hx)) hc

end StrehlRatio

/-! ### Section 3: Fractal Modulation Transfer Function -/

section FractalMTF

/-- Chaotic modulation transfer function $\mathrm{MTF}_{\mathrm{chaos}}(f) = \lvert
\int_{-\infty}^{\infty} \mathrm{PSF}_{\mathrm{chaos}}(x) e^{-i 2\pi f x} dx \rvert$. -/
def chaoticMTF (psf : ℝ → ℝ) (f : ℝ) : ℝ :=
  ‖∫ x : ℝ, (psf x : ℂ) * Complex.exp ((-2 * Real.pi * f * x : ℝ) * Complex.I)‖

/-- Definitional equation for `chaoticMTF`. -/
theorem chaoticMTF_def (psf : ℝ → ℝ) (f : ℝ) :
    chaoticMTF psf f =
      ‖∫ x : ℝ, (psf x : ℂ) * Complex.exp ((-2 * Real.pi * f * x : ℝ) * Complex.I)‖ := by rfl

/-- Identification of `chaoticMTF` with the norm of the 1D Fourier transform `𝓕`. -/
theorem chaoticMTF_eq_norm_fourier (psf : ℝ → ℝ) (f : ℝ) :
    chaoticMTF psf f = ‖𝓕 (fun x : ℝ ↦ (psf x : ℂ)) f‖ := by
  rw [chaoticMTF_def, Real.fourier_real_eq_integral_exp_smul (fun x : ℝ ↦ (psf x : ℂ)) f]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have harg : -2 * Real.pi * f * x = -2 * Real.pi * x * f := by ring
  rw [smul_eq_mul, mul_comm _ (psf x : ℂ), harg]

/-- Nonnegativity of `chaoticMTF`. -/
theorem chaoticMTF_nonneg (psf : ℝ → ℝ) (f : ℝ) : 0 ≤ chaoticMTF psf f := by
  rw [chaoticMTF_def]; positivity

/-- $L^1$ upper bound `chaoticMTF psf f ≤ ∫ x, |psf x|`. -/
theorem chaoticMTF_le_integral_abs (psf : ℝ → ℝ) (f : ℝ) :
    chaoticMTF psf f ≤ ∫ x : ℝ, |psf x| := by
  rw [chaoticMTF_def]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
    fun x ↦ ?_))
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Continuity of `chaoticMTF psf` for an integrable `psf : ℝ → ℝ`. -/
theorem continuous_chaoticMTF {psf : ℝ → ℝ} (hpsf : Integrable psf) :
    Continuous (chaoticMTF psf) := by
  have hc : Continuous (𝓕 (fun x : ℝ ↦ (psf x : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hpsf.ofReal
  rw [show chaoticMTF psf = fun f ↦ ‖𝓕 (fun x : ℝ ↦ (psf x : ℂ)) f‖ from
    funext (chaoticMTF_eq_norm_fourier psf)]
  exact hc.norm

/-- Even symmetry `chaoticMTF psf (-f) = chaoticMTF psf f` for every real-valued `psf`. -/
theorem chaoticMTF_neg (psf : ℝ → ℝ) (f : ℝ) :
    chaoticMTF psf (-f) = chaoticMTF psf f := by
  rw [chaoticMTF_def, chaoticMTF_def]
  have hconj : (fun x : ℝ ↦ (psf x : ℂ) * Complex.exp ((-2 * Real.pi * (-f) * x : ℝ) * Complex.I)) =
      fun x : ℝ ↦ starRingEnd ℂ
        ((psf x : ℂ) * Complex.exp ((-2 * Real.pi * f * x : ℝ) * Complex.I)) := by
    ext x; simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
    congr 2; push_cast; ring
  rw [hconj, integral_conj, Complex.norm_conj]

/-- Zero-frequency peak bound: for a nonnegative integrable PSF,
`chaoticMTF psf f ≤ chaoticMTF psf 0`. -/
theorem chaoticMTF_le_zero {psf : ℝ → ℝ} (hpsf : Integrable psf)
    (hnonneg : ∀ x : ℝ, 0 ≤ psf x) (f : ℝ) :
    chaoticMTF psf f ≤ chaoticMTF psf 0 := by
  have hint_mod : Integrable (fun x : ℝ ↦
      ‖(psf x : ℂ) * Complex.exp ((-2 * Real.pi * f * x : ℝ) * Complex.I)‖) := by
    refine hpsf.norm.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_le : ‖∫ x : ℝ, (psf x : ℂ) *
      Complex.exp ((-2 * Real.pi * f * x : ℝ) * Complex.I)‖ ≤ ∫ x : ℝ, psf x := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint_mod hpsf fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg x),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hzero : (fun x : ℝ ↦ (psf x : ℂ) * Complex.exp ((-2 * Real.pi * 0 * x : ℝ) * Complex.I)) =
      fun x ↦ (psf x : ℂ) := by ext x; simp
  rw [chaoticMTF_def, chaoticMTF_def, hzero, integral_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (integral_nonneg hnonneg)]
  exact hnorm_le

/-- Frequency-dilation power law under spatial rescaling: for `α > 0`, rescaling the PSF by
`x ↦ α ^ (D_f - 1) * psf (α * x)` scales `chaoticMTF` at `α * f` by `α ^ (-(2 - D_f))`. -/
theorem chaoticMTF_rescaled_dilation (psf : ℝ → ℝ) (D_f : ℝ) {α : ℝ} (hα : 0 < α) (f : ℝ) :
    chaoticMTF (fun x ↦ α ^ (D_f - 1) * psf (α * x)) (α * f) =
      α ^ (-(2 - D_f)) * chaoticMTF psf f := by
  rw [chaoticMTF_def, chaoticMTF_def]
  have hcomp : (fun x : ℝ ↦ ((α ^ (D_f - 1) * psf (α * x) : ℝ) : ℂ) *
        Complex.exp ((-2 * Real.pi * (α * f) * x : ℝ) * Complex.I)) =
      fun x : ℝ ↦ ((α ^ (D_f - 1) : ℝ) : ℂ) *
        ((psf (α * x) : ℂ) * Complex.exp ((-2 * Real.pi * f * (α * x) : ℝ) * Complex.I)) := by
    ext x
    have harg : (-2 * Real.pi * (α * f) * x : ℝ) = -2 * Real.pi * f * (α * x) := by ring
    rw [Complex.ofReal_mul, mul_assoc, harg]
  rw [hcomp, integral_const_mul,
    Measure.integral_comp_mul_left
      (fun u : ℝ ↦ (psf u : ℂ) * Complex.exp ((-2 * Real.pi * f * u : ℝ) * Complex.I)) α,
    Complex.real_smul, abs_of_pos (inv_pos.mpr hα), ← mul_assoc, ← Complex.ofReal_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.rpow_pos_of_pos hα _) (inv_pos.mpr hα)), ← Real.rpow_neg_one α,
    ← Real.rpow_add hα, show D_f - 1 + -1 = -(2 - D_f) by ring]

/-- **High-frequency fractal MTF scaling** (`\ref{eq:fractal_mtf}`, `f ≫ f_chaos`): if
`f ^ (2 - D_f) * chaoticMTF psf f` converges to a positive limit `C > 0` as `f → +∞`, then for
every dilation factor `α > 0`, the ratio `chaoticMTF psf (α * f) / (α ^ (-(2 - D_f)) *
chaoticMTF psf f)` converges to `1` as `f → +∞`. -/
theorem chaoticMTF_highFreq_dilation_tendsto_one (psf : ℝ → ℝ) (D_f C : ℝ) (hC : 0 < C)
    (h_asymp : Tendsto (fun f : ℝ ↦ f ^ (2 - D_f) * chaoticMTF psf f) atTop (𝓝 C))
    {α : ℝ} (hα : 0 < α) :
    Tendsto (fun f : ℝ ↦ chaoticMTF psf (α * f) / (α ^ (-(2 - D_f)) * chaoticMTF psf f))
      atTop (𝓝 1) := by
  have h_dil : Tendsto (fun f : ℝ ↦ (α * f) ^ (2 - D_f) * chaoticMTF psf (α * f)) atTop (𝓝 C) :=
    h_asymp.comp (Tendsto.const_mul_atTop hα tendsto_id)
  have h_quot : Tendsto (fun f : ℝ ↦
      ((α * f) ^ (2 - D_f) * chaoticMTF psf (α * f)) / (f ^ (2 - D_f) * chaoticMTF psf f))
      atTop (𝓝 1) := by
    rw [← div_self hC.ne']
    exact h_dil.div h_asymp hC.ne'
  refine h_quot.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with f (hf : 0 < f)
  have hf_pow : f ^ (2 - D_f) ≠ 0 := (Real.rpow_pos_of_pos hf _).ne'
  rw [Real.mul_rpow hα.le hf.le, mul_comm (α ^ (2 - D_f)), mul_assoc,
    mul_div_mul_left _ _ hf_pow, Real.rpow_neg hα.le, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, inv_inv]
  ring

/-- Exact closed-form evaluation of `chaoticMTF` for the symmetric exponential PSF `x ↦ exp(-|x|)`:
`chaoticMTF (fun x ↦ Real.exp (-|x|)) f = 2 / (1 + (2 * Real.pi * f) ^ 2)`. -/
theorem chaoticMTF_exp_neg_abs (f : ℝ) :
    chaoticMTF (fun x : ℝ ↦ Real.exp (-|x|)) f = 2 / (1 + (2 * Real.pi * f) ^ 2) := by
  let a₁ : ℂ := -1 - 2 * Real.pi * f * Complex.I
  let a₂ : ℂ := 1 - 2 * Real.pi * f * Complex.I
  let g : ℝ → ℂ := fun x ↦
    (Real.exp (-|x|) : ℂ) * Complex.exp ((-2 * Real.pi * f * x : ℝ) * Complex.I)
  have ha₁_re : a₁.re < 0 := by simp [a₁]
  have ha₂_re : 0 < a₂.re := by simp [a₂]
  have hg_Ioi : EqOn g (fun x : ℝ ↦ Complex.exp (a₁ * x)) (Set.Ioi 0) := fun x (hx : 0 < x) ↦ by
    simp only [g, a₁, abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hg_Iic : EqOn g (fun x : ℝ ↦ Complex.exp (a₂ * x)) (Set.Iic 0) := fun x (hx : x ≤ 0) ↦ by
    simp only [g, a₂, abs_of_nonpos hx, neg_neg, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hint_Ioi : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi ha₁_re 0).congr_fun hg_Ioi.symm measurableSet_Ioi
  have hint_Iic : IntegrableOn g (Set.Iic 0) :=
    (integrableOn_exp_mul_complex_Iic ha₂_re 0).congr_fun hg_Iic.symm measurableSet_Iic
  have hval_Ioi : ∫ x in Set.Ioi 0, g x = -1 / a₁ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hg_Ioi, integral_exp_mul_complex_Ioi ha₁_re 0]
    simp
  have hval_Iic : ∫ x in Set.Iic 0, g x = 1 / a₂ := by
    rw [setIntegral_congr_fun measurableSet_Iic hg_Iic, integral_exp_mul_complex_Iic ha₂_re 0]
    simp
  have huniv : ∫ x : ℝ, g x = 1 / a₂ + (-1 / a₁) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hint_Ioi,
      hval_Iic, hval_Ioi]
  have ha₁_ne : a₁ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [a₁] at this
  have ha₂_ne : a₂ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [a₂] at this
  have hsum : (1 / a₂ + (-1 / a₁) : ℂ) =
      ((2 / (1 + (2 * Real.pi * f) ^ 2) : ℝ) : ℂ) := by
    have hprod : a₂ * a₁ = -((1 + (2 * Real.pi * f) ^ 2 : ℝ) : ℂ) := by
      dsimp [a₁, a₂]
      calc (1 - 2 * (Real.pi : ℂ) * f * Complex.I) * (-1 - 2 * (Real.pi : ℂ) * f * Complex.I)
          = -1 + (2 * (Real.pi : ℂ) * f) ^ 2 * Complex.I ^ 2 := by ring
        _ = -((1 + (2 * Real.pi * f) ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_sq]; push_cast; ring
    rw [div_add_div _ _ ha₂_ne ha₁_ne, hprod]
    have hnum : (1 * a₁ + a₂ * -1 : ℂ) = -(2 : ℂ) := by dsimp [a₁, a₂]; ring
    rw [hnum, neg_div_neg_eq, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [chaoticMTF_def]
  change ‖∫ x : ℝ, g x‖ = 2 / (1 + (2 * Real.pi * f) ^ 2)
  rw [huniv, hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- **Concrete High-Frequency Fractal MTF Witness** (`\ref{eq:fractal_mtf}`): for the nonzero
integrable exponential PSF `psf x = exp(-|x|)`, `chaoticMTF psf f = 2 / (1 + (2π f)^2)`,
`f^2 * chaoticMTF psf f → (2π^2)⁻¹` as `f → +∞`, and the dilation ratio converges to `1`. -/
theorem chaoticMTF_exp_neg_abs_witness :
    let psf : ℝ → ℝ := fun x ↦ Real.exp (-|x|)
    psf 0 ≠ 0 ∧ Integrable psf ∧
      (∀ f : ℝ, chaoticMTF psf f = 2 / (1 + (2 * Real.pi * f) ^ 2)) ∧
      Tendsto (fun f : ℝ ↦ f ^ 2 * chaoticMTF psf f) atTop (𝓝 ((2 * Real.pi ^ 2)⁻¹)) ∧
      ∀ {α : ℝ}, 0 < α →
        Tendsto (fun f : ℝ ↦ chaoticMTF psf (α * f) / (α ^ (-(2 : ℝ)) * chaoticMTF psf f))
          atTop (𝓝 1) := by
  dsimp only
  let psf : ℝ → ℝ := fun x ↦ Real.exp (-|x|)
  have h_int : Integrable psf := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := 0)]
    refine IntegrableOn.union ?_ ?_
    · exact (integrableOn_exp_Iic 0).congr_fun
        (fun x (hx : x ≤ 0) ↦ by simp [psf, abs_of_nonpos hx]) measurableSet_Iic
    · exact (integrableOn_exp_neg_Ioi 0).congr_fun
        (fun x (hx : 0 < x) ↦ by simp [psf, abs_of_pos hx]) measurableSet_Ioi
  have h_asymp :
      Tendsto (fun f : ℝ ↦ f ^ 2 * chaoticMTF psf f) atTop (𝓝 ((2 * Real.pi ^ 2)⁻¹)) := by
    have hlim : Tendsto (fun f : ℝ ↦ 2 / ((f⁻¹) ^ 2 + 4 * Real.pi ^ 2)) atTop
        (𝓝 (2 / ((0 : ℝ) ^ 2 + 4 * Real.pi ^ 2))) := by
      refine tendsto_const_nhds.div ?_ (by positivity)
      exact ((tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds)
    have hval : 2 / ((0 : ℝ) ^ 2 + 4 * Real.pi ^ 2) = (2 * Real.pi ^ 2)⁻¹ := by
      field_simp [Real.pi_pos.ne']; ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with f (hf : 0 < f)
    rw [chaoticMTF_exp_neg_abs f]
    field_simp [hf.ne', Real.pi_pos.ne']
    ring
  refine ⟨by norm_num [psf], h_int, chaoticMTF_exp_neg_abs, h_asymp, fun {α} hα ↦ ?_⟩
  have h_asymp' : Tendsto (fun f : ℝ ↦ f ^ (2 - (0 : ℝ)) * chaoticMTF psf f) atTop
      (𝓝 ((2 * Real.pi ^ 2)⁻¹)) := by
    simpa only [sub_zero, Real.rpow_two] using h_asymp
  simpa only [sub_zero] using
    chaoticMTF_highFreq_dilation_tendsto_one psf 0 ((2 * Real.pi ^ 2)⁻¹) (by positivity)
      h_asymp' hα

end FractalMTF

end Papers.arxiv_2506_16847
