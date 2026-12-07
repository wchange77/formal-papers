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
public import PaperLib.Analysis.OrthogonalPolynomials.ZernikeFourier
public import PaperLib.Analysis.OrthogonalPolynomials.ZernikeHilbertBasis
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Lyapunov-Weighted Chaotic Zernike Weights and Trajectory Transformation Operator

Formalization under standard Lean axioms of the normalized Zernike Fourier transforms, Lyapunov-
weighted chaotic modal weights, and trajectory transformation operator from Moriya
(`arXiv:2506.16847v1`):
1. **Normalized Zernike Fourier Transforms & Chaotic Modal Weights** (`\ref{eq:chaotic_weights}`):
   `plancherelZernikeFT`, `pupilZernikeFT`, `chaoticModalWeight`, `plancherelChaoticWeight`,
   `pupilChaoticWeight`, Plancherel/Parseval unit identities, and total-weight summability/bound.
2. **Chaotic Trajectory Phases, Transformation Operator & Coefficients**
   (`\ref{eq:chaotic_zernike}`–`\ref{eq:mode_phases}`): `chaoticModeTrajectoryPhase` in `[0, 2π)`,
   `chaoticTransformOp` with `integral_normSq_chaoticTransformOp_eq_one` and counterexample
   `erratum_chaoticTransformOp_not_eq_one_without_horth`, and `chaoticModalCoeff`.

OSA/ANSI single-index enumeration, Section 3.3 $L^2$ truncation bounds, and Appendix E polynomial
decay and uniform convergence theorems live in
`Papers.arxiv_2506_16847.ChaoticExpansionConvergence`.

Source: `ACH_16.tex` (Section 2.3, lines 429–518).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_16847

open Filter MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real Topology

/-! ### Section 1: Normalized Zernike Fourier Transforms & Chaotic Modal Weights -/

section ZernikeFourierAndWeights

/-- Plancherel-normalized 2D Fourier transform of a real Cartesian Zernike mode on the unit disk:
$\tilde{\mathcal{F}}\{Z_n^m\}(\mathbf{f}) = \pi^{-1/2} \int_{B(0, 1)} Z_n^m(\mathbf{x})
e^{-2\pi i \langle \mathbf{f}, \mathbf{x} \rangle}\,d\mathbf{x}$ (`ACH_16.tex` L457–458). -/
def plancherelZernikeFT (n : ℕ) (m : ℤ) (f : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Real.sqrt Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
    (Polynomial.zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)

/-- Definitional equation for `plancherelZernikeFT`. -/
theorem plancherelZernikeFT_def (n : ℕ) (m : ℤ) :
    plancherelZernikeFT n m = fun f ↦
      (Real.sqrt Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Polynomial.zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) :=
  by rfl

/-- Pointwise evaluation of `plancherelZernikeFT`. -/
@[simp, grind =] theorem plancherelZernikeFT_apply (n : ℕ) (m : ℤ) (f : EuclideanSpace ℝ (Fin 2)) :
    plancherelZernikeFT n m f =
      (Real.sqrt Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Polynomial.zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) :=
  by rfl

/-- Pupil-normalized 2D Fourier transform of a real Cartesian Zernike mode on the unit disk:
$\hat{Z}_n^m(\mathbf{f}) = \pi^{-1} \int_{B(0, 1)} Z_n^m(\mathbf{x})
e^{-2\pi i \langle \mathbf{f}, \mathbf{x} \rangle}\,d\mathbf{x}$. -/
def pupilZernikeFT (n : ℕ) (m : ℤ) (f : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
    (Polynomial.zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)

/-- Definitional equation for `pupilZernikeFT`. -/
theorem pupilZernikeFT_def (n : ℕ) (m : ℤ) :
    pupilZernikeFT n m = fun f ↦
      (Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Polynomial.zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) :=
  by rfl

/-- Pointwise evaluation of `pupilZernikeFT`. -/
@[simp, grind =] theorem pupilZernikeFT_apply (n : ℕ) (m : ℤ) (f : EuclideanSpace ℝ (Fin 2)) :
    pupilZernikeFT n m f =
      (Real.pi : ℂ)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (Polynomial.zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) :=
  by rfl

/-- Proportionality relation `pupilZernikeFT n m f = (√π)⁻¹ * plancherelZernikeFT n m f`. -/
theorem pupilZernikeFT_eq_inv_sqrt_pi_mul_plancherel (n : ℕ) (m : ℤ)
    (f : EuclideanSpace ℝ (Fin 2)) :
    pupilZernikeFT n m f = (Real.sqrt Real.pi : ℂ)⁻¹ * plancherelZernikeFT n m f := by
  rw [pupilZernikeFT_apply, plancherelZernikeFT_apply, ← mul_assoc, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]

private def zernikeIndicatorFn (n : ℕ) (m : ℤ) : EuclideanSpace ℝ (Fin 2) → ℂ :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
    (fun x ↦ ((Real.sqrt Real.pi)⁻¹ : ℂ) * (Polynomial.zernikeDisk n m x : ℂ))

private lemma integrable_zernikeIndicatorFn (n : ℕ) (m : ℤ) :
    Integrable (zernikeIndicatorFn n m) volume := by
  rw [zernikeIndicatorFn, integrable_indicator_iff measurableSet_ball]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((Real.sqrt Real.pi)⁻¹ : ℂ) * (Polynomial.zernikeDisk n m x : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (Polynomial.continuous_zernikeDisk n m))
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    Metric.ball_subset_closedBall

private lemma normSq_zernikeIndicatorFn_eq (n : ℕ) (m : ℤ) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖zernikeIndicatorFn n m x‖ ^ 2) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (fun x ↦ Real.pi⁻¹ * (Polynomial.zernikeDisk n m x) ^ 2) := by
  ext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  · simp only [zernikeIndicatorFn, Set.indicator_of_mem hx, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    rw [mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le, sq_abs]
  · simp only [zernikeIndicatorFn, Set.indicator_of_notMem hx, norm_zero, zero_pow two_ne_zero]

private lemma memLp_zernikeIndicatorFn (n : ℕ) (m : ℤ) :
    MemLp (zernikeIndicatorFn n m) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (integrable_zernikeIndicatorFn n m).aestronglyMeasurable,
    normSq_zernikeIndicatorFn_eq, integrable_indicator_iff measurableSet_ball]
  exact ((continuous_const.mul ((Polynomial.continuous_zernikeDisk n m).pow 2)).continuousOn
    |>.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall

private lemma fourier_zernikeIndicatorFn_eq (n : ℕ) (m : ℤ) (f : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (zernikeIndicatorFn n m) f = plancherelZernikeFT n m f := by
  rw [Real.fourier_eq', plancherelZernikeFT_apply]
  have hrew : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ x f) * Complex.I) • zernikeIndicatorFn n m x) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun x ↦
        (Real.sqrt Real.pi : ℂ)⁻¹ * ((Polynomial.zernikeDisk n m x : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I))) := by
    ext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · simp only [zernikeIndicatorFn, Set.indicator_of_mem hx, smul_eq_mul]
      rw [real_inner_comm x f]; push_cast; ring
    · simp only [zernikeIndicatorFn, Set.indicator_of_notMem hx, smul_zero]
  rw [hrew, integral_indicator measurableSet_ball, integral_const_mul]

/-- Continuity of `plancherelZernikeFT n m` on frequency space `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem continuous_plancherelZernikeFT (n : ℕ) (m : ℤ) :
    Continuous (plancherelZernikeFT n m) := by
  rw [show plancherelZernikeFT n m = 𝓕 (zernikeIndicatorFn n m) from
    funext fun f ↦ (fourier_zernikeIndicatorFn_eq n m f).symm]
  exact (integrable_zernikeIndicatorFn n m).continuous_fourier

/-- Continuity of `pupilZernikeFT n m` on frequency space `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem continuous_pupilZernikeFT (n : ℕ) (m : ℤ) :
    Continuous (pupilZernikeFT n m) := by
  rw [show pupilZernikeFT n m = fun f ↦ (Real.sqrt Real.pi : ℂ)⁻¹ * plancherelZernikeFT n m f
    from funext (pupilZernikeFT_eq_inv_sqrt_pi_mul_plancherel n m)]
  exact continuous_const.mul (continuous_plancherelZernikeFT n m)

/-- Square-integrability of `plancherelZernikeFT n m` over frequency space. -/
theorem integrable_normSq_plancherelZernikeFT (n : ℕ) (m : ℤ) :
    Integrable (fun f : EuclideanSpace ℝ (Fin 2) ↦ ‖plancherelZernikeFT n m f‖ ^ 2) volume := by
  have hmem := (integrable_zernikeIndicatorFn n m).memLp_fourier_two (memLp_zernikeIndicatorFn n m)
  rw [memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable] at hmem
  simpa only [fourier_zernikeIndicatorFn_eq] using hmem

/-- **Plancherel Unit-Norm Identity (`ACH_16.tex` Section 2.3, L458)**: for every valid Zernike
index `k`, `∫ f, ‖plancherelZernikeFT k.1.1 k.1.2 f‖ ^ 2 = 1`. -/
theorem integral_normSq_plancherelZernikeFT (k : Polynomial.ValidZernikeIndex) :
    ∫ f : EuclideanSpace ℝ (Fin 2), ‖plancherelZernikeFT k.1.1 k.1.2 f‖ ^ 2 = 1 := by
  let g := zernikeIndicatorFn k.1.1 k.1.2
  have hg_int : Integrable g volume := integrable_zernikeIndicatorFn k.1.1 k.1.2
  have hg_lp : MemLp g 2 volume := memLp_zernikeIndicatorFn k.1.1 k.1.2
  have hfg_lp : MemLp (𝓕 g) 2 volume := hg_int.memLp_fourier_two hg_lp
  have hpl : eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := hg_int.eLpNorm_fourier_two_eq hg_lp
  rw [hfg_lp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hg_lp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hpl
  simp only [ENNReal.toReal_ofNat] at hpl
  have hpow := congrArg (fun t : ℝ≥0∞ ↦ (t.toReal) ^ (2 : ℝ)) hpl
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, Real.rpow_one] at hpow
  simp only [Real.rpow_two, g, fourier_zernikeIndicatorFn_eq] at hpow
  rw [hpow, normSq_zernikeIndicatorFn_eq, integral_indicator measurableSet_ball, integral_const_mul]
  have hk := (Polynomial.validZernikeIndex_iff _ _).mp k.2
  have hunit := Polynomial.integral_zernikeDisk_mul hk.1 hk.2 hk.1 hk.2
  simp only [ite_true] at hunit; simpa only [sq, one_div] using hunit

/-- **Plane-wave Parseval identity for `pupilZernikeFT`**: at every frequency `f`,
`∑' k : ValidZernikeIndex, ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 = 1`. -/
theorem tsum_normSq_pupilZernikeFT_eq_one (f : EuclideanSpace ℝ (Fin 2)) :
    ∑' k : Polynomial.ValidZernikeIndex, ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 = 1 :=
  Polynomial.tsum_normSq_fourier_zernikeDisk_eq_one f

/-- Summability of squared moduli `‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2` at every frequency `f`. -/
theorem summable_normSq_pupilZernikeFT (f : EuclideanSpace ℝ (Fin 2)) :
    Summable (fun k : Polynomial.ValidZernikeIndex ↦ ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2) := by
  by_contra hnot; have h1 := tsum_normSq_pupilZernikeFT_eq_one f
  rw [tsum_eq_zero_of_not_summable hnot] at h1; norm_num at h1

/-- Uniform unit bound `‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 ≤ 1`. -/
theorem normSq_pupilZernikeFT_le_one (k : Polynomial.ValidZernikeIndex)
    (f : EuclideanSpace ℝ (Fin 2)) : ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 ≤ 1 := by
  have hle := (summable_normSq_pupilZernikeFT f).le_tsum k (fun _ _ ↦ sq_nonneg _)
  rwa [tsum_normSq_pupilZernikeFT_eq_one f] at hle

/-- Squared $L^2(\mathbb{R}^2)$ norm of `pupilZernikeFT`: equals `π⁻¹` for every valid mode. -/
theorem integral_normSq_pupilZernikeFT (k : Polynomial.ValidZernikeIndex) :
    ∫ f : EuclideanSpace ℝ (Fin 2), ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 = Real.pi⁻¹ := by
  have hrew : (fun f : EuclideanSpace ℝ (Fin 2) ↦ ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2) =
      fun f ↦ Real.pi⁻¹ * ‖plancherelZernikeFT k.1.1 k.1.2 f‖ ^ 2 := by
    ext f; rw [pupilZernikeFT_eq_inv_sqrt_pi_mul_plancherel, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [hrew, integral_const_mul, integral_normSq_plancherelZernikeFT, mul_one]

/-- Lyapunov-weighted chaotic modal weight (`ACH_16.tex` Section 2.3, `\ref{eq:chaotic_weights}`,
L450): $\omega_j^{(\mathrm{chaos})} = \sigma_{\mathrm{chaos}}^2 \int |F_Z(\mathbf{f})|^2
\tilde{S}(\mathbf{f}) \frac{|\lambda_L(\mathbf{f})|}{|\lambda_L|_{\max}}\,d^2\mathbf{f}$. -/
def chaoticModalWeight (σ_chaos : ℝ) (F_Z : EuclideanSpace ℝ (Fin 2) → ℂ)
    (S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ) (lam_f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (lam_max : ℝ) : ℝ :=
  σ_chaos ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), ‖F_Z f‖ ^ 2 * S_tilde f * (‖lam_f f‖ / lam_max)

/-- Definitional equation for `chaoticModalWeight`. -/
theorem chaoticModalWeight_def (σ_chaos : ℝ) (F_Z : EuclideanSpace ℝ (Fin 2) → ℂ)
    (S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ) (lam_f : EuclideanSpace ℝ (Fin 2) → ℂ) (lam_max : ℝ) :
    chaoticModalWeight σ_chaos F_Z S_tilde lam_f lam_max =
      σ_chaos ^ 2 *
        ∫ f : EuclideanSpace ℝ (Fin 2), ‖F_Z f‖ ^ 2 * S_tilde f * (‖lam_f f‖ / lam_max) := by rfl

/-- Plancherel-normalized chaotic modal weight for valid Zernike mode `k`. -/
def plancherelChaoticWeight (σ_chaos : ℝ) (S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam_f : EuclideanSpace ℝ (Fin 2) → ℂ) (lam_max : ℝ) (k : Polynomial.ValidZernikeIndex) : ℝ :=
  chaoticModalWeight σ_chaos (plancherelZernikeFT k.1.1 k.1.2) S_tilde lam_f lam_max

/-- Definitional equation for `plancherelChaoticWeight`. -/
theorem plancherelChaoticWeight_def (σ_chaos : ℝ) (S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam_f : EuclideanSpace ℝ (Fin 2) → ℂ) (lam_max : ℝ) :
    plancherelChaoticWeight σ_chaos S_tilde lam_f lam_max =
      fun k ↦ chaoticModalWeight σ_chaos (plancherelZernikeFT k.1.1 k.1.2) S_tilde lam_f lam_max :=
  by rfl

/-- Pointwise evaluation of `plancherelChaoticWeight`. -/
@[simp, grind =] theorem plancherelChaoticWeight_apply (σ_chaos : ℝ)
    (S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ) (lam_f : EuclideanSpace ℝ (Fin 2) → ℂ) (lam_max : ℝ)
    (k : Polynomial.ValidZernikeIndex) :
    plancherelChaoticWeight σ_chaos S_tilde lam_f lam_max k =
      chaoticModalWeight σ_chaos (plancherelZernikeFT k.1.1 k.1.2) S_tilde lam_f lam_max := by rfl

/-- Pupil-normalized chaotic modal weight for valid Zernike mode `k`. -/
def pupilChaoticWeight (σ_chaos : ℝ) (S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam_f : EuclideanSpace ℝ (Fin 2) → ℂ) (lam_max : ℝ) (k : Polynomial.ValidZernikeIndex) : ℝ :=
  chaoticModalWeight σ_chaos (pupilZernikeFT k.1.1 k.1.2) S_tilde lam_f lam_max

/-- Definitional equation for `pupilChaoticWeight`. -/
theorem pupilChaoticWeight_def (σ_chaos : ℝ) (S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam_f : EuclideanSpace ℝ (Fin 2) → ℂ) (lam_max : ℝ) :
    pupilChaoticWeight σ_chaos S_tilde lam_f lam_max =
      fun k ↦ chaoticModalWeight σ_chaos (pupilZernikeFT k.1.1 k.1.2) S_tilde lam_f lam_max :=
  by rfl

/-- Pointwise evaluation of `pupilChaoticWeight`. -/
@[simp, grind =] theorem pupilChaoticWeight_apply (σ_chaos : ℝ)
    (S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ) (lam_f : EuclideanSpace ℝ (Fin 2) → ℂ) (lam_max : ℝ)
    (k : Polynomial.ValidZernikeIndex) :
    pupilChaoticWeight σ_chaos S_tilde lam_f lam_max k =
      chaoticModalWeight σ_chaos (pupilZernikeFT k.1.1 k.1.2) S_tilde lam_f lam_max := by rfl

/-- Nonnegativity of `chaoticModalWeight` when `0 ≤ S_tilde` and `0 < lam_max`. -/
theorem chaoticModalWeight_nonneg (σ_chaos : ℝ) (F_Z : EuclideanSpace ℝ (Fin 2) → ℂ)
    {S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ} (hS : ∀ f, 0 ≤ S_tilde f)
    (lam_f : EuclideanSpace ℝ (Fin 2) → ℂ) {lam_max : ℝ} (hlam : 0 < lam_max) :
    0 ≤ chaoticModalWeight σ_chaos F_Z S_tilde lam_f lam_max :=
  mul_nonneg (sq_nonneg _) (integral_nonneg fun f ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (hS f)) (div_nonneg (norm_nonneg _) hlam.le))

/-- Vanishing of `chaoticModalWeight` when `σ_chaos = 0`. -/
@[simp] theorem chaoticModalWeight_zero_sigma (F_Z : EuclideanSpace ℝ (Fin 2) → ℂ)
    (S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ) (lam_f : EuclideanSpace ℝ (Fin 2) → ℂ) (lam_max : ℝ) :
    chaoticModalWeight 0 F_Z S_tilde lam_f lam_max = 0 := by simp [chaoticModalWeight_def]

/-- Lyapunov normalization upper bound (`ACH_16.tex` L466–474): when `‖lam_f f‖ ≤ lam_max`
(`0 < lam_max`), `chaoticModalWeight` is bounded by `σ_chaos ^ 2 * ∫ f, ‖F_Z f‖ ^ 2 * S_tilde f`. -/
theorem chaoticModalWeight_le_of_lyapunov_le_max (σ_chaos : ℝ)
    (F_Z : EuclideanSpace ℝ (Fin 2) → ℂ) {S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hS : ∀ f, 0 ≤ S_tilde f) {lam_f : EuclideanSpace ℝ (Fin 2) → ℂ} {lam_max : ℝ}
    (hlam_pos : 0 < lam_max) (hlam_le : ∀ f, ‖lam_f f‖ ≤ lam_max)
    (hint₁ : Integrable (fun f ↦ ‖F_Z f‖ ^ 2 * S_tilde f * (‖lam_f f‖ / lam_max)))
    (hint₂ : Integrable (fun f ↦ ‖F_Z f‖ ^ 2 * S_tilde f)) :
    chaoticModalWeight σ_chaos F_Z S_tilde lam_f lam_max ≤
      σ_chaos ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), ‖F_Z f‖ ^ 2 * S_tilde f :=
  mul_le_mul_of_nonneg_left (integral_mono hint₁ hint₂ fun f ↦
    mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hS f))
      ((div_le_one hlam_pos).mpr (hlam_le f))) (sq_nonneg _)

/-- **Parseval Total-Weight Summability and Variance Bound**: for normalized nonnegative integrable
`S_tilde` (`∫ S_tilde = 1`) and bounded measurable `lam_f` (`‖lam_f f‖ ≤ lam_max`, `0 < lam_max`),
`pupilChaoticWeight` is summable with total weight at most `σ_chaos ^ 2`. -/
theorem summable_and_tsum_pupilChaoticWeight_le (σ_chaos : ℝ)
    {S_tilde : EuclideanSpace ℝ (Fin 2) → ℝ} (hS_nn : ∀ f, 0 ≤ S_tilde f)
    (hS_int : Integrable S_tilde volume) (hS_one : ∫ f, S_tilde f = 1)
    {lam_f : EuclideanSpace ℝ (Fin 2) → ℂ} (hlam_meas : Measurable lam_f)
    {lam_max : ℝ} (hlam_pos : 0 < lam_max) (hlam_le : ∀ f, ‖lam_f f‖ ≤ lam_max) :
    Summable (fun k : Polynomial.ValidZernikeIndex ↦
        pupilChaoticWeight σ_chaos S_tilde lam_f lam_max k) ∧
      ∑' k : Polynomial.ValidZernikeIndex,
        pupilChaoticWeight σ_chaos S_tilde lam_f lam_max k ≤ σ_chaos ^ 2 := by
  have hint_k : ∀ k : Polynomial.ValidZernikeIndex,
      Integrable (fun f : EuclideanSpace ℝ (Fin 2) ↦
        ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 * S_tilde f * (‖lam_f f‖ / lam_max)) volume := fun k ↦ by
    have hae_Z : AEStronglyMeasurable
        (fun f : EuclideanSpace ℝ (Fin 2) ↦ ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2) volume :=
      ((continuous_pupilZernikeFT k.1.1 k.1.2).norm.pow 2).aestronglyMeasurable
    refine hS_int.mono' ((hae_Z.mul hS_int.aestronglyMeasurable).mul
      (hlam_meas.norm.div_const lam_max).aestronglyMeasurable) (ae_of_all _ fun f ↦ ?_)
    have hnn : 0 ≤ ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 * S_tilde f * (‖lam_f f‖ / lam_max) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (hS_nn f)) (div_nonneg (norm_nonneg _) hlam_pos.le)
    rw [Real.norm_of_nonneg hnn]
    calc _ ≤ ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 * S_tilde f :=
          mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (hS_nn f))
            ((div_le_one hlam_pos).mpr (hlam_le f))
      _ ≤ 1 * S_tilde f := mul_le_mul_of_nonneg_right (normSq_pupilZernikeFT_le_one k f) (hS_nn f)
      _ = S_tilde f := one_mul _
  have hfin_le : ∀ s : Finset Polynomial.ValidZernikeIndex,
      ∑ k ∈ s, pupilChaoticWeight σ_chaos S_tilde lam_f lam_max k ≤ σ_chaos ^ 2 := fun s ↦ by
    simp_rw [pupilChaoticWeight_apply, chaoticModalWeight_def]
    rw [← Finset.mul_sum, ← integral_finsetSum s fun k _ ↦ hint_k k]
    have hpt : ∀ f : EuclideanSpace ℝ (Fin 2),
        ∑ k ∈ s, ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 * S_tilde f * (‖lam_f f‖ / lam_max) ≤
          S_tilde f := fun f ↦ by
      have hfactor : ∑ k ∈ s,
            ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 * S_tilde f * (‖lam_f f‖ / lam_max) =
          (∑ k ∈ s, ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2) * (S_tilde f * (‖lam_f f‖ / lam_max)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor]
      have hsum_le : ∑ k ∈ s, ‖pupilZernikeFT k.1.1 k.1.2 f‖ ^ 2 ≤ 1 := by
        have h := (summable_normSq_pupilZernikeFT f).sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
        rwa [tsum_normSq_pupilZernikeFT_eq_one f] at h
      calc _ ≤ 1 * (S_tilde f * (‖lam_f f‖ / lam_max)) :=
            mul_le_mul_of_nonneg_right hsum_le
              (mul_nonneg (hS_nn f) (div_nonneg (norm_nonneg _) hlam_pos.le))
        _ = S_tilde f * (‖lam_f f‖ / lam_max) := one_mul _
        _ ≤ S_tilde f := mul_le_of_le_one_right (hS_nn f) ((div_le_one hlam_pos).mpr (hlam_le f))
    have hmono := integral_mono (integrable_finsetSum s fun k _ ↦ hint_k k) hS_int hpt
    rw [hS_one] at hmono
    exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg _)).trans_eq (mul_one _)
  have hsum : Summable (fun k : Polynomial.ValidZernikeIndex ↦
      pupilChaoticWeight σ_chaos S_tilde lam_f lam_max k) :=
    summable_of_sum_le (fun k ↦ chaoticModalWeight_nonneg σ_chaos _ hS_nn lam_f hlam_pos)
      hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

end ZernikeFourierAndWeights

/-! ### Section 2: Chaotic Trajectory Phases, Transformation Operator & Coefficients -/

section TrajectoryOperator

/-- Mode-specific chaotic trajectory phase modulo $2\pi$
(`ACH_16.tex` `\ref{eq:mode_phases}`, L511):
$\alpha_n^{(j)} = 2\pi j (\lambda_{L,n} / \langle\lambda_L\rangle) \bmod 2\pi$. -/
def chaoticModeTrajectoryPhase (j : ℕ) (lam_n lam_avg : ℝ) : ℝ :=
  2 * Real.pi * (j : ℝ) * (lam_n / lam_avg) -
    2 * Real.pi * (⌊(j : ℝ) * (lam_n / lam_avg)⌋ : ℝ)

/-- Definitional equation for `chaoticModeTrajectoryPhase`. -/
theorem chaoticModeTrajectoryPhase_def (j : ℕ) (lam_n lam_avg : ℝ) :
    chaoticModeTrajectoryPhase j lam_n lam_avg =
      2 * Real.pi * (j : ℝ) * (lam_n / lam_avg) -
        2 * Real.pi * (⌊(j : ℝ) * (lam_n / lam_avg)⌋ : ℝ) := by rfl

/-- `chaoticModeTrajectoryPhase` always lies in `[0, 2π)`, and vanishes when
`lam_n = lam_avg ≠ 0`. -/
theorem chaoticModeTrajectoryPhase_mem_Ico (j : ℕ) (lam_n : ℝ) {lam_avg : ℝ}
    (hlam_avg : lam_avg ≠ 0) :
    chaoticModeTrajectoryPhase j lam_n lam_avg ∈ Set.Ico 0 (2 * Real.pi) ∧
      (lam_n = lam_avg → chaoticModeTrajectoryPhase j lam_n lam_avg = 0) := by
  refine ⟨?_, fun hEq ↦ ?_⟩
  · rw [chaoticModeTrajectoryPhase_def]
    let x : ℝ := (j : ℝ) * (lam_n / lam_avg)
    have hfact : 2 * Real.pi * (j : ℝ) * (lam_n / lam_avg) - 2 * Real.pi * (⌊x⌋ : ℝ) =
        2 * Real.pi * Int.fract x := by
      have hfr : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
      rw [hfr]; dsimp only [x]; ring
    rw [hfact]
    exact ⟨mul_nonneg (by positivity) (Int.fract_nonneg x),
      (mul_lt_mul_of_pos_left (Int.fract_lt_one x) (by positivity)).trans_eq (mul_one _)⟩
  · subst hEq
    rw [chaoticModeTrajectoryPhase_def, div_self hlam_avg]
    simp only [mul_one, Int.floor_natCast, Int.cast_natCast]; ring

/-- $2\pi$-periodicity equivalence of the complex exponential of `chaoticModeTrajectoryPhase`,
specializing to `1` when `lam_n = lam_avg ≠ 0`. -/
theorem cexp_I_mul_chaoticModeTrajectoryPhase (j : ℕ) (lam_n : ℝ) {lam_avg : ℝ}
    (hlam_avg : lam_avg ≠ 0) :
    Complex.exp (Complex.I * (chaoticModeTrajectoryPhase j lam_n lam_avg : ℂ)) =
      Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) * (lam_n / lam_avg) : ℂ)) ∧
      (lam_n = lam_avg →
        Complex.exp (Complex.I * (chaoticModeTrajectoryPhase j lam_n lam_avg : ℂ)) = 1) := by
  refine ⟨?_, fun hEq ↦ ?_⟩
  · rw [chaoticModeTrajectoryPhase_def]
    set q : ℤ := ⌊(j : ℝ) * (lam_n / lam_avg)⌋
    have harg : Complex.I * ((2 * Real.pi * (j : ℝ) * (lam_n / lam_avg) -
        2 * Real.pi * (q : ℝ) : ℝ) : ℂ) =
        Complex.I * (2 * Real.pi * (j : ℝ) * (lam_n / lam_avg) : ℂ) -
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  · subst hEq
    rw [chaoticModeTrajectoryPhase_def, div_self hlam_avg]
    simp only [mul_one, Int.floor_natCast]; simp

/-- Trajectory transformation operator $\mathcal{T}_k[\{\mathbf{r}_n\}_{n=0}^{N-1}]$
(`ACH_16.tex` `\ref{eq:transformation_operator}`, L498). -/
def chaoticTransformOp (N : ℕ) (R_max : ℝ) (k : Polynomial.ValidZernikeIndex)
    (r : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
    (Polynomial.zernikeDisk k.1.1 k.1.2 (R_max⁻¹ • r n) : ℂ) * Complex.exp (Complex.I * (α n : ℂ))

/-- Definitional equation for `chaoticTransformOp`. -/
theorem chaoticTransformOp_def (N : ℕ) (R_max : ℝ) (k : Polynomial.ValidZernikeIndex)
    (r : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ) :
    chaoticTransformOp N R_max k r α =
      (Real.sqrt N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        (Polynomial.zernikeDisk k.1.1 k.1.2 (R_max⁻¹ • r n) : ℂ) *
          Complex.exp (Complex.I * (α n : ℂ)) := by rfl

/-- Empty-trajectory value of `chaoticTransformOp`. -/
@[simp]
theorem chaoticTransformOp_zero (R_max : ℝ) (k : Polynomial.ValidZernikeIndex)
    (r : ℕ → EuclideanSpace ℝ (Fin 2)) (α : ℕ → ℝ) :
    chaoticTransformOp 0 R_max k r α = 0 := by
  simp [chaoticTransformOp_def]

/-- If `P.map (fun ω ↦ R_max⁻¹ • r ω) = Polynomial.zernikeDiskMeasure`, then `R_max ≠ 0`. -/
theorem ne_zero_of_map_inv_smul_eq_zernikeDiskMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {R_max : ℝ}
    {r : Ω → EuclideanSpace ℝ (Fin 2)} (hr : Measurable r)
    (hmap : P.map (fun ω ↦ R_max⁻¹ • r ω) = Polynomial.zernikeDiskMeasure) : R_max ≠ 0 := by
  intro hR
  have hr_smul : Measurable (fun ω ↦ R_max⁻¹ • r ω) :=
    (continuous_const_smul R_max⁻¹).measurable.comp hr
  have hzero : P.map (fun ω ↦ R_max⁻¹ • r ω) ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
    rw [Measure.map_apply hr_smul (measurableSet_singleton 0),
      show (fun ω ↦ R_max⁻¹ • r ω) ⁻¹' {0} = Set.univ from by ext ω; simp [hR], measure_univ]
  have hdisk : Polynomial.zernikeDiskMeasure ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    rw [Polynomial.zernikeDiskMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton 0),
      measure_mono_null Set.inter_subset_left (measure_singleton 0), mul_zero]
  rw [hmap, hdisk] at hzero
  exact zero_ne_one hzero

/-- **Repaired Ensemble Unit-Variance Theorem (`ACH_16.tex` L497–517)**: for `1 ≤ N`,
probability space `(Ω, P)`, and measurable trajectories/phases whose rescaled positions follow
`zernikeDiskMeasure` (`hmap`) and whose modulated Zernike samples are pairwise orthogonal
(`horth`), `chaoticTransformOp` has unit second moment. Without `horth`, `hmap` and
`chaoticModeTrajectoryPhase` alone need not yield unit second moment (see
`erratum_chaoticTransformOp_not_eq_one_without_horth`). -/
theorem integral_normSq_chaoticTransformOp_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N)
    (R_max : ℝ) (k : Polynomial.ValidZernikeIndex)
    (r : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (α : ℕ → Ω → ℝ)
    (hr_meas : ∀ n < N, Measurable (r n)) (hα_meas : ∀ n < N, Measurable (α n))
    (hmap : ∀ n < N, P.map (fun ω ↦ R_max⁻¹ • r n ω) = Polynomial.zernikeDiskMeasure)
    (horth : ∀ n ∈ Finset.range N, ∀ m ∈ Finset.range N, n ≠ m →
      ∫ ω,
        ((Polynomial.zernikeDisk k.1.1 k.1.2 (R_max⁻¹ • r n ω) : ℂ) *
            Complex.exp (Complex.I * (α n ω : ℂ))) *
          starRingEnd ℂ
            ((Polynomial.zernikeDisk k.1.1 k.1.2 (R_max⁻¹ • r m ω) : ℂ) *
              Complex.exp (Complex.I * (α m ω : ℂ))) ∂P = 0) :
    ∫ ω, ‖chaoticTransformOp N R_max k (fun n ↦ r n ω) (fun n ↦ α n ω)‖ ^ 2 ∂P = 1 := by
  have hk := (Polynomial.validZernikeIndex_iff _ _).mp k.2
  have hsmul_meas : ∀ n < N, Measurable (fun ω ↦ R_max⁻¹ • r n ω) := fun n hn ↦
    (continuous_const_smul R_max⁻¹).measurable.comp (hr_meas n hn)
  let X : ℕ → Ω → ℂ := fun n ω ↦
    (Polynomial.zernikeDisk k.1.1 k.1.2 (R_max⁻¹ • r n ω) : ℂ) *
      Complex.exp (Complex.I * (α n ω : ℂ))
  have hX_meas : ∀ n < N, Measurable (X n) := fun n hn ↦
    (Complex.continuous_ofReal.measurable.comp
      ((Polynomial.continuous_zernikeDisk k.1.1 k.1.2).measurable.comp (hsmul_meas n hn))).mul
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp (hα_meas n hn)).const_mul Complex.I))
  have hX_ae_bound : ∀ n < N, ∀ᵐ ω ∂P, ‖X n ω‖ ≤ Polynomial.zernikeNormConst k.1.1 k.1.2 := by
    intro n hn
    have hmap_apply : P.map (fun ω ↦ R_max⁻¹ • r n ω)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ =
        P ((fun ω ↦ R_max⁻¹ • r n ω) ⁻¹' (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ) :=
      Measure.map_apply (hsmul_meas n hn) measurableSet_closedBall.compl
    have hnull : P ((fun ω ↦ R_max⁻¹ • r n ω) ⁻¹'
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ) = 0 := by
      rw [← hmap_apply, hmap n hn, Polynomial.zernikeDiskMeasure_compl_closedBall]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    dsimp [X]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * (α n ω : ℂ) = (α n ω : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Polynomial.abs_zernikeDisk_le k.1.1 k.1.2 (by simpa using hω)
  have hX_prod_int : ∀ n ∈ Finset.range N, ∀ m ∈ Finset.range N,
      Integrable (fun ω ↦ X n ω * starRingEnd ℂ (X m ω)) P := fun n hn m hm ↦ by
    refine Integrable.of_bound ((hX_meas n (Finset.mem_range.mp hn)).mul
      (Complex.continuous_conj.measurable.comp
        (hX_meas m (Finset.mem_range.mp hm)))).aestronglyMeasurable
      (Polynomial.zernikeNormConst k.1.1 k.1.2 ^ 2) ?_
    filter_upwards [hX_ae_bound n (Finset.mem_range.mp hn),
      hX_ae_bound m (Finset.mem_range.mp hm)] with ω h1 h2
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul h1 h2 (norm_nonneg _) (Polynomial.zernikeNormConst_pos k.1.1 k.1.2).le
  have hdiag : ∀ n < N, ∫ ω, X n ω * starRingEnd ℂ (X n ω) ∂P = (1 : ℂ) := fun n hn ↦ by
    have hpoint : (fun ω ↦ X n ω * starRingEnd ℂ (X n ω)) =
        fun ω ↦ (((Polynomial.zernikeDisk k.1.1 k.1.2 (R_max⁻¹ • r n ω)) ^ 2 : ℝ) : ℂ) := by
      ext ω; dsimp [X]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, show Complex.I * (α n ω : ℂ) = (α n ω : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
    have hchange := MeasureTheory.integral_map (μ := P) (hsmul_meas n hn).aemeasurable
      (f := fun x : EuclideanSpace ℝ (Fin 2) ↦ (Polynomial.zernikeDisk k.1.1 k.1.2 x) ^ 2)
      ((Polynomial.continuous_zernikeDisk k.1.1 k.1.2).pow 2).aestronglyMeasurable
    rw [hmap n hn] at hchange
    have hunit := Polynomial.integral_zernikeDisk_mul hk.1 hk.2 hk.1 hk.2
    simp only [ite_true] at hunit
    have hreal : ∫ ω, (Polynomial.zernikeDisk k.1.1 k.1.2 (R_max⁻¹ • r n ω)) ^ 2 ∂P = 1 := by
      rw [← hchange, Polynomial.integral_zernikeDiskMeasure]; simpa only [sq] using hunit
    rw [hpoint, integral_complex_ofReal, hreal, Complex.ofReal_one]
  have hint_double : Integrable (fun ω ↦ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
      X n ω * starRingEnd ℂ (X m ω)) P :=
    integrable_finsetSum (Finset.range N) fun n hn ↦
      integrable_finsetSum (Finset.range N) fun m hm ↦ hX_prod_int n hn m hm
  have hsum_int_c : ∫ ω, (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
      X n ω * starRingEnd ℂ (X m ω)) ∂P = (N : ℂ) := by
    rw [integral_finsetSum (Finset.range N) fun n hn ↦
      integrable_finsetSum (Finset.range N) fun m hm ↦ hX_prod_int n hn m hm]
    calc ∑ n ∈ Finset.range N, ∫ ω, (∑ m ∈ Finset.range N, X n ω * starRingEnd ℂ (X m ω)) ∂P
        = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, ∫ ω, X n ω * starRingEnd ℂ (X m ω) ∂P :=
          Finset.sum_congr rfl fun n hn ↦
            integral_finsetSum (Finset.range N) fun m hm ↦ hX_prod_int n hn m hm
      _ = ∑ n ∈ Finset.range N, ∫ ω, X n ω * starRingEnd ℂ (X n ω) ∂P :=
          Finset.sum_congr rfl fun n hn ↦ Finset.sum_eq_single n
            (fun m hm hmn ↦ horth n hn m hm hmn.symm) (fun hnot ↦ absurd hn hnot)
      _ = ∑ _n ∈ Finset.range N, (1 : ℂ) :=
          Finset.sum_congr rfl fun n hn ↦ hdiag n (Finset.mem_range.mp hn)
      _ = (N : ℂ) := by simp
  have hnorm_eq : (fun ω ↦ ‖chaoticTransformOp N R_max k (fun n ↦ r n ω) (fun n ↦ α n ω)‖ ^ 2) =
      fun ω ↦ (N : ℝ)⁻¹ * Complex.reCLM
        (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, X n ω * starRingEnd ℂ (X m ω)) := by
    ext ω; rw [chaoticTransformOp_def, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N), Complex.reCLM_apply]; congr 1
    set S : ℂ := ∑ n ∈ Finset.range N, X n ω
    rw [show (‖S‖ ^ 2 : ℝ) = (S * starRingEnd ℂ S).re by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]]
    congr 1; simp only [S, map_sum, Finset.sum_mul_sum]
  have hre : ∫ ω, Complex.reCLM (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        X n ω * starRingEnd ℂ (X m ω)) ∂P =
      Complex.reCLM (∫ ω, ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        X n ω * starRingEnd ℂ (X m ω) ∂P) := Complex.reCLM.integral_comp_comm hint_double
  rw [hnorm_eq, integral_const_mul, hre, hsum_int_c, Complex.reCLM_apply,
    Complex.natCast_re, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- **Section 2.3 `chaoticTransformOp` Orthogonality Erratum (`ACH_16.tex` L497–517)**:
without pairwise sample orthogonality `horth`, marginal disk laws `hmap` and the trajectory
phase formula `chaoticModeTrajectoryPhase` do not guarantee unit variance. For `N = 2`,
`R_max = 1`, piston mode `k₀ = (0, 0)`, `P = Polynomial.zernikeDiskMeasure`, `r n ω = ω`, and
`α n _ = chaoticModeTrajectoryPhase n 1 1`, all measurability and marginal-law hypotheses of
`integral_normSq_chaoticTransformOp_eq_one` hold, the off-diagonal `(0, 1)` cross-term integral
equals `1 ≠ 0`, and
`∫ ω, ‖chaoticTransformOp 2 1 k₀ (fun n ↦ r n ω) (fun n ↦ α n ω)‖ ^ 2 ∂P = 2 ≠ 1`. -/
theorem erratum_chaoticTransformOp_not_eq_one_without_horth :
    let k₀ : Polynomial.ValidZernikeIndex :=
      ⟨(0, 0), by simp [Polynomial.validZernikeIndex_iff]⟩
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := Polynomial.zernikeDiskMeasure
    let r : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ω ↦ ω
    let α : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n _ ↦ chaoticModeTrajectoryPhase n 1 1
    IsProbabilityMeasure P ∧
      (∀ n < 2, Measurable (r n)) ∧
      (∀ n < 2, Measurable (α n)) ∧
      (∀ n < 2, P.map (fun ω ↦ (1 : ℝ)⁻¹ • r n ω) = Polynomial.zernikeDiskMeasure) ∧
      (∫ ω,
        ((Polynomial.zernikeDisk k₀.1.1 k₀.1.2 ((1 : ℝ)⁻¹ • r 0 ω) : ℂ) *
            Complex.exp (Complex.I * (α 0 ω : ℂ))) *
          starRingEnd ℂ
            ((Polynomial.zernikeDisk k₀.1.1 k₀.1.2 ((1 : ℝ)⁻¹ • r 1 ω) : ℂ) *
              Complex.exp (Complex.I * (α 1 ω : ℂ))) ∂P = 1) ∧
      (∫ ω, ‖chaoticTransformOp 2 1 k₀ (fun n ↦ r n ω) (fun n ↦ α n ω)‖ ^ 2 ∂P = 2) ∧
      (∫ ω, ‖chaoticTransformOp 2 1 k₀ (fun n ↦ r n ω) (fun n ↦ α n ω)‖ ^ 2 ∂P ≠ 1) := by
  dsimp only
  let k₀ : Polynomial.ValidZernikeIndex :=
    ⟨(0, 0), by simp [Polynomial.validZernikeIndex_iff]⟩
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := Polynomial.zernikeDiskMeasure
  let r : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ω ↦ ω
  let α : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n _ ↦ chaoticModeTrajectoryPhase n 1 1
  have hα_zero : ∀ n ω, α n ω = 0 := fun n _ ↦
    (chaoticModeTrajectoryPhase_mem_Ico n 1 one_ne_zero).2 rfl
  have hmap : ∀ n < 2, P.map (fun ω ↦ (1 : ℝ)⁻¹ • r n ω) = Polynomial.zernikeDiskMeasure := by
    intro n _
    rw [show (fun ω : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)⁻¹ • r n ω) = id from by
      ext ω; simp [r], Measure.map_id]
  have hcross : ∫ ω,
      ((Polynomial.zernikeDisk k₀.1.1 k₀.1.2 ((1 : ℝ)⁻¹ • r 0 ω) : ℂ) *
          Complex.exp (Complex.I * (α 0 ω : ℂ))) *
        starRingEnd ℂ
          ((Polynomial.zernikeDisk k₀.1.1 k₀.1.2 ((1 : ℝ)⁻¹ • r 1 ω) : ℂ) *
            Complex.exp (Complex.I * (α 1 ω : ℂ))) ∂P = 1 := by
    have hcon : (fun ω ↦
        ((Polynomial.zernikeDisk k₀.1.1 k₀.1.2 ((1 : ℝ)⁻¹ • r 0 ω) : ℂ) *
            Complex.exp (Complex.I * (α 0 ω : ℂ))) *
          starRingEnd ℂ
            ((Polynomial.zernikeDisk k₀.1.1 k₀.1.2 ((1 : ℝ)⁻¹ • r 1 ω) : ℂ) *
              Complex.exp (Complex.I * (α 1 ω : ℂ)))) = fun _ ↦ (1 : ℂ) := by
      ext ω; simp [k₀, Polynomial.zernikeDisk_zero_zero, hα_zero]
    rw [hcon, integral_const, probReal_univ, one_smul]
  have hnorm : ∫ ω, ‖chaoticTransformOp 2 1 k₀ (fun n ↦ r n ω) (fun n ↦ α n ω)‖ ^ 2 ∂P = 2 := by
    have hval : ∀ ω,
        ‖chaoticTransformOp 2 1 k₀ (fun n ↦ r n ω) (fun n ↦ α n ω)‖ ^ 2 = (2 : ℝ) := fun ω ↦ by
      rw [chaoticTransformOp_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [k₀, Polynomial.zernikeDisk_zero_zero, hα_zero, Complex.ofReal_one,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_add_one_eq_two,
        Nat.cast_ofNat]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_ofNat, mul_pow, inv_pow, Real.sq_sqrt two_pos.le]
      norm_num
    simp_rw [hval, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨inferInstance, fun _ _ ↦ measurable_id, fun _ _ ↦ measurable_const, hmap, hcross,
    hnorm, ?_⟩
  rw [hnorm]; norm_num

/-- Chaotic modal Zernike coefficient $C_j^{(\mathrm{chaos})} = \sqrt{\omega_j}\,\xi_j$
(`ACH_16.tex` Section 2.3, `\ref{eq:chaotic_coefficients}`, L442). -/
def chaoticModalCoeff (ω ξ : ℝ) : ℝ := Real.sqrt ω * ξ

/-- Definitional equation for `chaoticModalCoeff`. -/
theorem chaoticModalCoeff_def (ω ξ : ℝ) : chaoticModalCoeff ω ξ = Real.sqrt ω * ξ := by rfl

/-- Absolute value of `chaoticModalCoeff`. -/
theorem abs_chaoticModalCoeff (ω ξ : ℝ) : |chaoticModalCoeff ω ξ| = Real.sqrt ω * |ξ| := by
  rw [chaoticModalCoeff_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg ω)]

/-- Squared chaotic modal coefficient `(chaoticModalCoeff ω ξ) ^ 2 = ω * ξ ^ 2` for `0 ≤ ω`. -/
theorem chaoticModalCoeff_sq {ω : ℝ} (hω : 0 ≤ ω) (ξ : ℝ) :
    chaoticModalCoeff ω ξ ^ 2 = ω * ξ ^ 2 := by
  rw [chaoticModalCoeff_def, mul_pow, Real.sq_sqrt hω]

/-- Variance domination `chaoticModalCoeff ω ξ ^ 2 ≤ ω` for `0 ≤ ω` and `|ξ| ≤ 1`. -/
theorem chaoticModalCoeff_sq_le {ω ξ : ℝ} (hω : 0 ≤ ω) (hξ : |ξ| ≤ 1) :
    chaoticModalCoeff ω ξ ^ 2 ≤ ω := by
  rw [chaoticModalCoeff_sq hω]
  exact mul_le_of_le_one_right hω (by nlinarith [sq_abs ξ, abs_nonneg ξ])

end TrajectoryOperator

end Papers.arxiv_2506_16847

end
