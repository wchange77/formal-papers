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

public import PaperLib.Analysis.Bochner.MatrixSpectralDensity
public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import PaperLib.Analysis.OrthogonalPolynomials.ZernikeFourier
public import PaperLib.Analysis.OrthogonalPolynomials.ZernikeHilbertBasis

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical Wavefront Reconstruction Framework (SWRF) — Core & Spectral Weights

Formalization under standard Lean axioms of the core Statistical Wavefront Reconstruction
Framework (SWRF) from Moriya (`arXiv:2506.16847v1`, Appendix A, `\ref{sec:SWRF}`,
`ACH_16.tex:1267–1374`; optical chaos foundations live in
`Papers.arxiv_2506_16847.WavefrontOptics`, and statistical realization, spectral consistency,
truncation, and ray correspondence continue in `SWRFConsistency` and `SWRFSpectralConsistency`):

1. **Wavefront Perturbation Model & Wiener--Khinchin Inversion** (Appendix A.1):
   `perturbedWavefront`, `swrfPSD` (bridged to `MeasureTheory.spectralDensityTransform`),
   `swrfPhaseFromField`, and `swrfCorrelationFromPSD`.
2. **Zernike Modal Basis & Normalized Spectral Weight Formula** (Appendix A.2.1--A.2.2):
   `paperUnnormalizedZernike`, `erratum_swrf_zernike_normalization`, `swrfModalCoeff`,
   `swrf_modal_expansion`, `zernikeBasisFT`, area-normalized `zernikeNormalizedBasisFT`,
   `swrf_spectral_weight_formula`, `swrf_zernike_spectral_weight_formula`, and
   `swrf_normalized_zernike_spectral_weight_formula`.
3. **Radial Zernike--Bessel Transform** (Appendix A.2.3):
   `swrf_radial_zernike_fourier_true` and printed prefactor/exponent counterexample
   `erratum_radial_zernike_ft_dai`.

## Formalization Notes

- Appendix A Zernike normalization omits $\sqrt{2}$ for $m \neq 0$ and unit-disk $\pi^{-1}$
  (`erratum_swrf_zernike_normalization`).
- Appendix A radial Zernike FT double-counts $(-1)^{n/2} i^n = +1$ for even $n$ and places
  $(f_r R)^{n+1}$ in the denominator (`erratum_radial_zernike_ft_dai`; exact formula in
  `swrf_radial_zernike_fourier_true`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_16847

open ComplexConjugate Filter Function InnerProductSpace MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform NNReal Real Topology

/-! ### Section 1: Wavefront Perturbation Model & Wiener--Khinchin Inversion (Appendix A.1) -/

section SWRFFoundation

/-- Additive perturbed wavefront decomposition
$\Phi_{\mathrm{total}}(\mathbf{x}) = \Phi_{\mathrm{ideal}}(\mathbf{x}) +
\Phi_{\mathrm{pert}}(\mathbf{x})$. -/
def perturbedWavefront (Φ_ideal Φ_pert : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Φ_ideal x + Φ_pert x
theorem perturbedWavefront_def (Φ_ideal Φ_pert : EuclideanSpace ℝ (Fin 2) → ℝ) :
    perturbedWavefront Φ_ideal Φ_pert = Φ_ideal + Φ_pert := by rfl
@[simp, grind =] theorem perturbedWavefront_apply (Φ_ideal Φ_pert : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    perturbedWavefront Φ_ideal Φ_pert x = Φ_ideal x + Φ_pert x := by rfl

/-- Spatial-frequency power spectral density $\mathrm{PSD}(\mathbf{f}) =
\int_{\mathbb{R}^2} R_h(\boldsymbol{\tau}) e^{-i 2\pi \langle \mathbf{f}, \boldsymbol{\tau}\rangle}
\,d\boldsymbol{\tau}$. -/
def swrfPSD (R_h : EuclideanSpace ℝ (Fin 2) → ℂ) (f : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ τ : EuclideanSpace ℝ (Fin 2), R_h τ * Complex.exp (-2 * Real.pi * inner ℝ f τ * Complex.I)
theorem swrfPSD_def (R_h : EuclideanSpace ℝ (Fin 2) → ℂ) : swrfPSD R_h = fun f ↦
    ∫ τ : EuclideanSpace ℝ (Fin 2), R_h τ * Complex.exp (-2 * Real.pi * inner ℝ f τ * Complex.I) :=
  by rfl
@[simp, grind =] theorem swrfPSD_apply (R_h : EuclideanSpace ℝ (Fin 2) → ℂ)
    (f : EuclideanSpace ℝ (Fin 2)) : swrfPSD R_h f = ∫ τ : EuclideanSpace ℝ (Fin 2),
      R_h τ * Complex.exp (-2 * Real.pi * inner ℝ f τ * Complex.I) := by rfl

/-- Linear phase-field coupling $\Phi_{\mathrm{pert}}(\mathbf{x}) = \kappa\,h(\mathbf{x})$. -/
def swrfPhaseFromField (κ : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := κ * h x
theorem swrfPhaseFromField_def (κ : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    swrfPhaseFromField κ h = fun x ↦ κ * h x := by rfl
@[simp, grind =] theorem swrfPhaseFromField_apply (κ : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : swrfPhaseFromField κ h x = κ * h x := by rfl

/-- Exact bridge between the cyclic spatial-frequency `swrfPSD` and the angular-frequency
`MeasureTheory.spectralDensityTransform` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem swrfPSD_eq_spectralDensityTransform (R_h : EuclideanSpace ℝ (Fin 2) → ℂ)
    (f : EuclideanSpace ℝ (Fin 2)) : swrfPSD R_h f = ((2 * Real.pi) ^ 2 : ℝ) •
      MeasureTheory.spectralDensityTransform R_h ((2 * Real.pi) • f) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [swrfPSD_apply, MeasureTheory.spectralDensityTransform_apply, finrank_euclideanSpace_fin,
    Nat.cast_ofNat, Real.rpow_neg hpi.le, Real.rpow_two, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hpi.ne'), one_smul]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only; rw [real_inner_smul_left, mul_comm (R_h τ)]; congr 2; push_cast; ring

/-- **Wiener--Khinchin Correlation Inversion**: for any continuous integrable spatial correlation
function $R_h$ on $\mathbb{R}^2$ whose `swrfPSD` is integrable, the inverse Fourier integral
recovers $R_h(\boldsymbol{\tau})$ at every lag $\boldsymbol{\tau}$. -/
theorem swrfCorrelationFromPSD {R_h : EuclideanSpace ℝ (Fin 2) → ℂ} (hR_cont : Continuous R_h)
    (hR_int : Integrable R_h) (hPSD_int : Integrable (swrfPSD R_h)) (τ : EuclideanSpace ℝ (Fin 2)) :
    ∫ f : EuclideanSpace ℝ (Fin 2),
      swrfPSD R_h f * Complex.exp (2 * Real.pi * inner ℝ f τ * Complex.I) = R_h τ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsd_eq : MeasureTheory.spectralDensityTransform R_h =
      fun ω ↦ ((2 * Real.pi) ^ 2)⁻¹ • swrfPSD R_h ((2 * Real.pi)⁻¹ • ω) := by
    ext ω; rw [swrfPSD_eq_spectralDensityTransform, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hpi.ne'), one_smul, smul_smul, mul_inv_cancel₀ hpi.ne',
      one_smul]
  have hSD_int : Integrable (MeasureTheory.spectralDensityTransform R_h) := by
    rw [hsd_eq]; exact ((integrable_comp_smul_iff volume (swrfPSD R_h)
      (inv_ne_zero hpi.ne')).mpr hPSD_int).smul (((2 * Real.pi) ^ 2)⁻¹)
  have hinv := MeasureTheory.spectralCovTransform_spectralDensityTransform hR_int hR_cont hSD_int τ
  rw [MeasureTheory.spectralCovTransform_apply] at hinv
  let g : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun f ↦ swrfPSD R_h f * Complex.exp (2 * Real.pi * inner ℝ f τ * Complex.I)
  have hrew : (fun ω : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp ((inner ℝ ω τ : ℂ) * Complex.I) * MeasureTheory.spectralDensityTransform R_h ω) =
      fun ω ↦ ((2 * Real.pi) ^ 2)⁻¹ • g ((2 * Real.pi)⁻¹ • ω) := by
    ext ω; rw [hsd_eq]; dsimp only [g]
    rw [real_inner_smul_left, Complex.real_smul, Complex.real_smul]
    have hmul : 2 * (Real.pi : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * (inner ℝ ω τ : ℂ)) =
        (inner ℝ ω τ : ℂ) := by field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    push_cast; rw [hmul]; ring
  rw [hrew, integral_smul, Measure.integral_comp_inv_smul_of_nonneg
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) g hpi.le, finrank_euclideanSpace_fin, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hpi.ne'), one_smul] at hinv
  exact hinv

/-- Zero-lag Wiener--Khinchin variance identity
$\int_{\mathbb{R}^2} \mathrm{PSD}(\mathbf{f})\,d\mathbf{f} = R_h(0)$. -/
theorem swrfCorrelationFromPSD_zero {R_h : EuclideanSpace ℝ (Fin 2) → ℂ} (hR_cont : Continuous R_h)
    (hR_int : Integrable R_h) (hPSD_int : Integrable (swrfPSD R_h)) :
    ∫ f : EuclideanSpace ℝ (Fin 2), swrfPSD R_h f = R_h 0 := by
  simpa using swrfCorrelationFromPSD hR_cont hR_int hPSD_int 0

end SWRFFoundation

/-! ### Section 2: Zernike Modal Basis, Normalization Erratum & Spectral Weight Formula -/

section ModalAndSpectralWeights

/-- Unnormalized Zernike formula $\sqrt{n+1}\,R_n^{|m|}(\|\mathbf{x}\|)\,\Theta_m(\theta)$ as
printed in Appendix A (omitting the azimuthal $\sqrt{2}$ factor for $m \neq 0$). -/
def paperUnnormalizedZernike (n : ℕ) (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0 then
    Real.sqrt ((n : ℝ) + 1) * (Polynomial.zernikeRadial n m.natAbs).eval ‖x‖ *
      Polynomial.zernikeAngular m (Complex.arg ⟨x 0, x 1⟩)
  else 0
theorem paperUnnormalizedZernike_def (n : ℕ) (m : ℤ) : paperUnnormalizedZernike n m = fun x ↦
    if m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0 then
      Real.sqrt ((n : ℝ) + 1) * (Polynomial.zernikeRadial n m.natAbs).eval ‖x‖ *
        Polynomial.zernikeAngular m (Complex.arg ⟨x 0, x 1⟩)
    else 0 := by rfl
@[simp, grind =] theorem paperUnnormalizedZernike_apply (n : ℕ) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) : paperUnnormalizedZernike n m x =
      if m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0 then
        Real.sqrt ((n : ℝ) + 1) * (Polynomial.zernikeRadial n m.natAbs).eval ‖x‖ *
          Polynomial.zernikeAngular m (Complex.arg ⟨x 0, x 1⟩)
      else 0 := by rfl

/-- **Erratum Counterexample (Zernike Basis Normalization)**: for horizontal tilt $(n, m) = (1, 1)$,
`paperUnnormalizedZernike 1 1` has unweighted unit-disk $L^2$ integral $\pi / 2 \neq 1$ and
$\pi^{-1}$-normalized integral $1 / 2 \neq 1$ (missing $\sqrt{2}$ for $m \neq 0$), whereas
`Polynomial.zernikeDisk` is exact orthonormal under `Polynomial.zernikeDiskMeasure`. -/
theorem erratum_swrf_zernike_normalization :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (paperUnnormalizedZernike 1 1 x) ^ 2 = Real.pi / 2) ∧
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (paperUnnormalizedZernike 1 1 x) ^ 2 ≠ 1) ∧
      ((1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (paperUnnormalizedZernike 1 1 x) ^ 2 = 1 / 2) ∧
      ((1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (paperUnnormalizedZernike 1 1 x) ^ 2 ≠ 1) ∧
      (∀ i j : Polynomial.ValidZernikeIndex,
        ∫ x, Polynomial.zernikeDisk i.1.1 i.1.2 x * Polynomial.zernikeDisk j.1.1 j.1.2 x
          ∂Polynomial.zernikeDiskMeasure = if i = j then 1 else 0) := by
  have hsq : ∀ x : EuclideanSpace ℝ (Fin 2), (paperUnnormalizedZernike 1 1 x) ^ 2 =
      (1 / 2 : ℝ) * (Polynomial.zernikeDisk 1 1 x * Polynomial.zernikeDisk 1 1 x) := fun x ↦ by
    rw [paperUnnormalizedZernike_apply, Polynomial.zernikeDisk_def,
      Polynomial.zernikePolar_eq (by decide) (by decide),
      Polynomial.zernikeNormConst_of_ne_zero 1 (by decide)]
    simp only [Int.natAbs_one, le_refl, Nat.sub_self, Nat.zero_mod, and_self, ↓reduceIte,
      Nat.cast_one]
    set u := (Polynomial.zernikeRadial 1 1).eval ‖x‖ *
      Polynomial.zernikeAngular 1 (Complex.arg ⟨x 0, x 1⟩)
    have h2 : Real.sqrt (1 + 1 : ℝ) ^ 2 = 2 := by norm_num
    have h4 : Real.sqrt (2 * (1 + 1) : ℝ) ^ 2 = 4 := by norm_num
    calc (Real.sqrt (1 + 1) * (Polynomial.zernikeRadial 1 1).eval ‖x‖ *
          Polynomial.zernikeAngular 1 (Complex.arg ⟨x 0, x 1⟩)) ^ 2
        = Real.sqrt (1 + 1) ^ 2 * u ^ 2 := by ring
      _ = (1 / 2) * Real.sqrt (2 * (1 + 1)) ^ 2 * u ^ 2 := by rw [h2, h4]; ring
      _ = (1 / 2) * ((Real.sqrt (2 * (1 + 1)) * (Polynomial.zernikeRadial 1 1).eval ‖x‖ *
            Polynomial.zernikeAngular 1 (Complex.arg ⟨x 0, x 1⟩)) *
            (Real.sqrt (2 * (1 + 1)) * (Polynomial.zernikeRadial 1 1).eval ‖x‖ *
            Polynomial.zernikeAngular 1 (Complex.arg ⟨x 0, x 1⟩))) := by ring
  have hnorm11 := Polynomial.integral_zernikeDisk_mul (n := 1) (n' := 1) (m := 1) (m' := 1)
    (by decide) (by decide) (by decide) (by decide)
  simp only [↓reduceIte] at hnorm11
  have hint11 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Polynomial.zernikeDisk 1 1 x * Polynomial.zernikeDisk 1 1 x = Real.pi := by
    have h := congrArg (Real.pi * ·) hnorm11
    rwa [← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul, mul_one] at h
  have hraw : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (paperUnnormalizedZernike 1 1 x) ^ 2 = Real.pi / 2 := by
    simp_rw [hsq, integral_const_mul, hint11]; ring
  have havg : (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (paperUnnormalizedZernike 1 1 x) ^ 2 = 1 / 2 := by rw [hraw]; field_simp [Real.pi_ne_zero]
  refine ⟨hraw, by rw [hraw]; linarith [Real.pi_gt_three], havg, by rw [havg]; norm_num,
    fun i j ↦ ?_⟩
  have hi := (Polynomial.validZernikeIndex_iff _ _).mp i.2
  have hj := (Polynomial.validZernikeIndex_iff _ _).mp j.2
  rw [Polynomial.integral_zernikeDiskMeasure,
    Polynomial.integral_zernikeDisk_mul hi.1 hi.2 hj.1 hj.2]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h); simp [hij, hval]

/-- Unit-disk normalized Zernike modal coefficient
$C_k = \frac{1}{\pi}\int_{B(0,1)} \Phi(\mathbf{x})\,Z_{n_k}^{m_k}(\mathbf{x})\,d\mathbf{x}$. -/
def swrfModalCoeff (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (k : Polynomial.ValidZernikeIndex) : ℝ :=
  (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
    Φ x * Polynomial.zernikeDisk k.1.1 k.1.2 x
theorem swrfModalCoeff_def (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) : swrfModalCoeff Φ = fun k ↦
    (1 / Real.pi) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Φ x * Polynomial.zernikeDisk k.1.1 k.1.2 x := by rfl
@[simp, grind =] theorem swrfModalCoeff_apply (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : Polynomial.ValidZernikeIndex) : swrfModalCoeff Φ k = (1 / Real.pi) *
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Φ x * Polynomial.zernikeDisk k.1.1 k.1.2 x := by rfl

/-- Hilbert-space inner product with `Polynomial.zernikeDiskHilbertBasis ℝ k` equals
`swrfModalCoeff` on representatives in `Lp ℝ 2 Polynomial.zernikeDiskMeasure`. -/
theorem inner_zernikeDiskHilbertBasis_eq_swrfModalCoeff
    (Φ : Lp ℝ 2 Polynomial.zernikeDiskMeasure) (k : Polynomial.ValidZernikeIndex) :
    inner ℝ (Polynomial.zernikeDiskHilbertBasis ℝ k) Φ = swrfModalCoeff Φ k := by
  rw [MeasureTheory.L2.inner_def, swrfModalCoeff_apply, ← Polynomial.integral_zernikeDiskMeasure]
  refine integral_congr_ae ?_
  filter_upwards [Polynomial.coeFn_zernikeDiskHilbertBasis ℝ k] with x hkx
  rw [hkx, Algebra.algebraMap_self, RingHom.id_apply, real_inner_eq_re_inner ℝ, RCLike.inner_apply,
    conj_trivial, RCLike.re_to_real, mul_comm]

/-- **SWRF Modal Expansion Theorem**: every square-integrable phase function
$\Phi \in L^2(\mu_{\mathrm{disk}})$ admits an unconditional Zernike Hilbert-basis expansion with
unique modal coefficients `swrfModalCoeff Φ` and satisfies Parseval's identity
$\sum_k C_k^2 = \|\Phi\|_{L^2}^2$. -/
theorem swrf_modal_expansion (Φ : Lp ℝ 2 Polynomial.zernikeDiskMeasure) :
    HasSum (fun k : Polynomial.ValidZernikeIndex ↦
        swrfModalCoeff Φ k • Polynomial.zernikeDiskHilbertBasis ℝ k) Φ ∧
      (∀ D : Polynomial.ValidZernikeIndex → ℝ,
        HasSum (fun k ↦ D k • Polynomial.zernikeDiskHilbertBasis ℝ k) Φ → D = swrfModalCoeff Φ) ∧
      (∑' k : Polynomial.ValidZernikeIndex, (swrfModalCoeff Φ k) ^ 2 = ‖Φ‖ ^ 2) := by
  let b := Polynomial.zernikeDiskHilbertBasis ℝ
  refine ⟨by simpa only [inner_zernikeDiskHilbertBasis_eq_swrfModalCoeff] using
    Polynomial.hasSum_repr_zernikeDisk ℝ Φ, fun D hD ↦ ?_,
    by simpa only [inner_zernikeDiskHilbertBasis_eq_swrfModalCoeff, Real.norm_eq_abs, sq_abs] using
      Polynomial.tsum_sq_repr_zernikeDisk ℝ Φ⟩
  ext j; have hinner := (innerSL ℝ (b j)).hasSum hD
  have horth := orthonormal_iff_ite.mp b.orthonormal j
  have hite : (fun k : Polynomial.ValidZernikeIndex ↦ (innerSL ℝ (b j)) (D k • b k)) =
      fun k ↦ if k = j then D j else 0 := by
    ext k; simp only [innerSL_apply_apply, real_inner_smul_right, horth k]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  rw [hite, innerSL_apply_apply] at hinner
  rw [← inner_zernikeDiskHilbertBasis_eq_swrfModalCoeff]
  exact (hasSum_ite_eq j (D j)).unique hinner

/-- Two-dimensional Fourier transform of the scaled Zernike basis mode $Z_n^m(R^{-1}\mathbf{x})$
over the circular aperture $B(0, R) \subset \mathbb{R}^2$. -/
def zernikeBasisFT (n : ℕ) (m : ℤ) (R : ℝ) (f : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
    (Polynomial.zernikeDisk n m (R⁻¹ • x) : ℂ) *
      Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)
theorem zernikeBasisFT_def (n : ℕ) (m : ℤ) (R : ℝ) : zernikeBasisFT n m R = fun f ↦
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      (Polynomial.zernikeDisk n m (R⁻¹ • x) : ℂ) *
        Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) := by rfl
@[simp, grind =] theorem zernikeBasisFT_apply (n : ℕ) (m : ℤ) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin 2)) : zernikeBasisFT n m R f =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        (Polynomial.zernikeDisk n m (R⁻¹ • x) : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) := by rfl

/-- Area-normalized two-dimensional Fourier transform of the scaled Zernike basis mode
$Z_n^m(R^{-1}\mathbf{x})$ over the circular aperture $B(0, R)$ of area $\pi R^2$:
$\widehat{Z}_{n,R}^m(\mathbf{f}) = (\pi R^2)^{-1} \int_{B(0, R)}
Z_n^m(R^{-1}\mathbf{x})\,e^{-i 2\pi \langle \mathbf{f}, \mathbf{x}\rangle}\,d\mathbf{x}$. -/
def zernikeNormalizedBasisFT (n : ℕ) (m : ℤ) (R : ℝ) (f : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((Real.pi * R ^ 2 : ℝ) : ℂ)⁻¹ * zernikeBasisFT n m R f
theorem zernikeNormalizedBasisFT_def (n : ℕ) (m : ℤ) (R : ℝ) :
    zernikeNormalizedBasisFT n m R = fun f ↦
      ((Real.pi * R ^ 2 : ℝ) : ℂ)⁻¹ * zernikeBasisFT n m R f := by rfl
theorem zernikeNormalizedBasisFT_apply (n : ℕ) (m : ℤ) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin 2)) :
    zernikeNormalizedBasisFT n m R f =
      ((Real.pi * R ^ 2 : ℝ) : ℂ)⁻¹ * zernikeBasisFT n m R f := by rfl
@[simp, grind =] theorem zernikeNormalizedBasisFT_one (n : ℕ) (m : ℤ)
    (f : EuclideanSpace ℝ (Fin 2)) :
    zernikeNormalizedBasisFT n m 1 f = (Real.pi : ℂ)⁻¹ * zernikeBasisFT n m 1 f := by
  rw [zernikeNormalizedBasisFT_apply]; simp

/-- Continuity of the unit-disk Zernike Fourier transform `zernikeBasisFT n m 1`. -/
theorem continuous_zernikeBasisFT_unit (n : ℕ) (m : ℤ) :
    Continuous (zernikeBasisFT n m 1) := by
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  rw [zernikeBasisFT_def]
  refine continuous_of_dominated
    (bound := fun _ : EuclideanSpace ℝ (Fin 2) ↦ Polynomial.zernikeNormConst n m)
    (fun f ↦ ((Complex.continuous_ofReal.comp ((Polynomial.continuous_zernikeDisk n m).comp
      (continuous_const_smul (T := EuclideanSpace ℝ (Fin 2)) (1 : ℝ)⁻¹))).mul
      (by fun_prop)).aestronglyMeasurable)
    (fun f ↦ by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have he : ‖Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ = 1 := by
        rw [show -2 * (Real.pi : ℂ) * (inner ℝ f x : ℂ) * Complex.I =
            ((-2 * Real.pi * inner ℝ f x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, inv_one, one_smul]
      exact Polynomial.abs_zernikeDisk_le n m (Metric.ball_subset_closedBall hx))
    (integrable_const _) (ae_of_all _ fun x ↦ by fun_prop)

/-- Covariance quadratic-form identity and integrability for pairing a stationary random field
against a bounded continuous mode over the open disk $B(0, R)$. -/
theorem swrf_disk_quadratic_form_eq_and_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ R : ℝ) (hR : 0 < R)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {R_h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcov_int : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Integrable (fun s ↦ h s x * h s y) P)
    (hcov : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ∫ s, h s x * h s y ∂P = R_h (x - y))
    {Z : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hZ : ContinuousOn Z (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)) :
    Integrable (fun s ↦ (κ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, h s x * Z x) ^ 2)
        P ∧
      ∫ s, (κ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, h s x * Z x) ^ 2 ∂P =
        κ ^ 2 * ∫ q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          Z q.1 * Z q.2 * R_h (q.1 - q.2)
            ∂((volume.restrict (Metric.ball 0 R)).prod (volume.restrict (Metric.ball 0 R))) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  set D : Set E2 := Metric.ball 0 R
  set μD : Measure E2 := volume.restrict D
  have hμD_fin : IsFiniteMeasure μD :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E2) R).exists_bound_of_continuousOn hZ
  have hM0 : 0 ≤ M := (norm_nonneg (Z 0)).trans (hM 0 (Metric.mem_closedBall_self hR.le))
  have hZ_meas : AEStronglyMeasurable Z μD :=
    (hZ.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hae_prod : ∀ᵐ q ∂(μD.prod μD), q.1 ∈ D ∧ q.2 ∈ D := by
    rw [Measure.prod_restrict D D]
    exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)
  let F : Ω × (E2 × E2) → ℝ := fun p ↦ (h p.1 p.2.1 * Z p.2.1) * (h p.1 p.2.2 * Z p.2.2)
  have hF_meas : AEStronglyMeasurable F (P.prod (μD.prod μD)) := by
    have hh1 : AEStronglyMeasurable (fun p : Ω × (E2 × E2) ↦ h p.1 p.2.1) (P.prod (μD.prod μD)) :=
      (hh_meas.comp (measurable_fst.prodMk
        (measurable_fst.comp (measurable_snd (α := Ω) (β := E2 × E2))))).aestronglyMeasurable
    have hh2 : AEStronglyMeasurable (fun p : Ω × (E2 × E2) ↦ h p.1 p.2.2) (P.prod (μD.prod μD)) :=
      (hh_meas.comp (measurable_fst.prodMk
        (measurable_snd.comp (measurable_snd (α := Ω) (β := E2 × E2))))).aestronglyMeasurable
    exact (hh1.mul (hZ_meas.comp_fst.comp_snd)).mul (hh2.mul (hZ_meas.comp_snd.comp_snd))
  have hF_int : Integrable F (P.prod (μD.prod μD)) := by
    refine ⟨hF_meas, ?_⟩; rw [HasFiniteIntegral, lintegral_prod_symm _ hF_meas.eNorm]
    have hbound : ∀ᵐ q ∂(μD.prod μD),
        ∫⁻ s, ‖F (s, q)‖ₑ ∂P ≤ ENNReal.ofReal (M ^ 2 * R_h 0) := by
      filter_upwards [hae_prod] with q ⟨hq1, hq2⟩
      have hZ1 : |Z q.1| ≤ M := by
        simpa only [Real.norm_eq_abs] using hM q.1 (Metric.ball_subset_closedBall hq1)
      have hZ2 : |Z q.2| ≤ M := by
        simpa only [Real.norm_eq_abs] using hM q.2 (Metric.ball_subset_closedBall hq2)
      let g : Ω → ℝ := fun s ↦ (M ^ 2 / 2) * (h s q.1 * h s q.1 + h s q.2 * h s q.2)
      have hg_nn : ∀ s, 0 ≤ g s := fun s ↦
        mul_nonneg (by positivity) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      have hg_int : Integrable g P :=
        ((hcov_int q.1 hq1 q.1 hq1).add (hcov_int q.2 hq2 q.2 hq2)).const_mul (M ^ 2 / 2)
      have hg_val : ∫ s, g s ∂P = M ^ 2 * R_h 0 := by
        rw [integral_const_mul,
          integral_add (hcov_int q.1 hq1 q.1 hq1) (hcov_int q.2 hq2 q.2 hq2),
          hcov q.1 hq1 q.1 hq1, hcov q.2 hq2 q.2 hq2, sub_self, sub_self]; ring
      have hpt : ∀ s, ‖F (s, q)‖ₑ ≤ ENNReal.ofReal (g s) := fun s ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ?_
        have hab : |h s q.1 * h s q.2| ≤ (h s q.1 * h s q.1 + h s q.2 * h s q.2) / 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|h s q.1| - |h s q.2|), sq_abs (h s q.1), sq_abs (h s q.2)]
        have hhb0 : 0 ≤ (h s q.1 * h s q.1 + h s q.2 * h s q.2) / 2 :=
          div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) zero_le_two
        calc |F (s, q)| = (|h s q.1| * |h s q.2|) * (|Z q.1| * |Z q.2|) := by
              dsimp only [F]; rw [abs_mul, abs_mul, abs_mul]; ring
          _ = |h s q.1 * h s q.2| * (|Z q.1| * |Z q.2|) := by rw [abs_mul]
          _ ≤ ((h s q.1 * h s q.1 + h s q.2 * h s q.2) / 2) * (M * M) :=
              mul_le_mul hab (mul_le_mul hZ1 hZ2 (abs_nonneg _) hM0)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hhb0
          _ = g s := by dsimp only [g]; ring
      calc ∫⁻ s, ‖F (s, q)‖ₑ ∂P ≤ ∫⁻ s, ENNReal.ofReal (g s) ∂P := lintegral_mono hpt
        _ = ENNReal.ofReal (∫ s, g s ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)).symm
        _ = ENNReal.ofReal (M ^ 2 * R_h 0) := by rw [hg_val]
    exact (lintegral_mono_ae hbound).trans_lt ((lintegral_const _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
  have hsq_eq : ∀ s : Ω,
      κ ^ 2 * ∫ q, F (s, q) ∂(μD.prod μD) = (κ * ∫ x, h s x * Z x ∂μD) ^ 2 := fun s ↦ by
    rw [mul_pow, sq (∫ x, h s x * Z x ∂μD), ← integral_prod_mul (μ := μD) (ν := μD)]
  refine ⟨(hF_int.integral_prod_left.const_mul (κ ^ 2)).congr (ae_of_all _ hsq_eq), ?_⟩
  rw [← integral_congr_ae (ae_of_all _ hsq_eq), integral_const_mul, integral_integral_swap hF_int]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hae_prod] with q ⟨hq1, hq2⟩
  have hfac : (fun s ↦ F (s, q)) = fun s ↦ (Z q.1 * Z q.2) * (h s q.1 * h s q.2) := by
    ext s; dsimp only [F]; ring
  rw [hfac, integral_const_mul, hcov q.1 hq1 q.2 hq2]

/-- **SWRF Spectral Weight Formula (Wiener--Khinchin--Fubini Theorem)**: for any jointly measurable
stationary second-order random field $h$ on $D = B(0, R)$ with continuous integrable covariance
$R_h$ and integrable `swrfPSD`, and any mode $Z$ continuous on $\overline{B}(0, R)$, the second
moment of $C = \kappa \int_D h(\mathbf{x}) Z(\mathbf{x})\,d\mathbf{x}$ equals
$\kappa^2 \int_{\mathbb{R}^2} \mathrm{Re}(\mathrm{PSD}(\mathbf{f}))
\,|\mathcal{F}\{Z\}(\mathbf{f})|^2\,d\mathbf{f}$. -/
theorem swrf_spectral_weight_formula {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ R : ℝ) (hR : 0 < R)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {R_h : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_cont : Continuous R_h) (hR_int : Integrable R_h)
    (hPSD_int : Integrable (swrfPSD (fun τ ↦ (R_h τ : ℂ))))
    (hcov_int : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Integrable (fun s ↦ h s x * h s y) P)
    (hcov : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ∫ s, h s x * h s y ∂P = R_h (x - y))
    {Z : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hZ : ContinuousOn Z (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)) :
    ∫ s, (κ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, h s x * Z x) ^ 2 ∂P =
      κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re *
        ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          (Z x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)‖ ^ 2 := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  set D : Set E2 := Metric.ball 0 R
  set μD : Measure E2 := volume.restrict D
  let νE : Measure E2 := volume
  have hμD_fin : IsFiniteMeasure μD :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E2) R).exists_bound_of_continuousOn hZ
  have hM0 : 0 ≤ M := (norm_nonneg (Z 0)).trans (hM 0 (Metric.mem_closedBall_self hR.le))
  have hZ_meas : AEStronglyMeasurable Z μD :=
    (hZ.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hae_prod : ∀ᵐ q ∂(μD.prod μD), q.1 ∈ D ∧ q.2 ∈ D := by
    rw [Measure.prod_restrict D D]
    exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)
  have hstep1 := (swrf_disk_quadratic_form_eq_and_integrable P κ R hR hh_meas hcov_int hcov hZ).2
  let R_hC : E2 → ℂ := fun τ ↦ (R_h τ : ℂ)
  let G : (E2 × E2) × E2 → ℂ := fun p ↦ swrfPSD R_hC p.2 *
    ((Z p.1.1 : ℂ) * Complex.exp (2 * Real.pi * inner ℝ p.2 p.1.1 * Complex.I)) *
    ((Z p.1.2 : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ p.2 p.1.2 * Complex.I))
  have hG_meas : AEStronglyMeasurable G ((μD.prod μD).prod νE) := by
    have hpsd_m := hPSD_int.aestronglyMeasurable.comp_snd (μ := μD.prod μD)
    have hZ1_m :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hZ_meas).comp_fst (ν := μD)).comp_fst
        (ν := νE)
    have hZ2_m :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hZ_meas).comp_snd (μ := μD)).comp_fst
        (ν := νE)
    have he1_m : AEStronglyMeasurable (fun p : (E2 × E2) × E2 ↦
        Complex.exp (2 * Real.pi * inner ℝ p.2 p.1.1 * Complex.I)) ((μD.prod μD).prod νE) :=
      (by fun_prop : Continuous _).aestronglyMeasurable
    have he2_m : AEStronglyMeasurable (fun p : (E2 × E2) × E2 ↦
        Complex.exp (-2 * Real.pi * inner ℝ p.2 p.1.2 * Complex.I)) ((μD.prod μD).prod νE) :=
      (by fun_prop : Continuous _).aestronglyMeasurable
    exact (hpsd_m.mul (hZ1_m.mul he1_m)).mul (hZ2_m.mul he2_m)
  have hG_int : Integrable G ((μD.prod μD).prod νE) := by
    have hdom : Integrable (fun p : (E2 × E2) × E2 ↦ M ^ 2 * ‖swrfPSD R_hC p.2‖)
        ((μD.prod μD).prod νE) := (integrable_const (M ^ 2)).mul_prod hPSD_int.norm
    have hae_G : ∀ᵐ p ∂((μD.prod μD).prod νE), p.1.1 ∈ D ∧ p.1.2 ∈ D := by
      have hmD : MeasurableSet {p : (E2 × E2) × E2 | p.1.1 ∈ D ∧ p.1.2 ∈ D} :=
        (measurableSet_ball.prod measurableSet_ball).preimage measurable_fst
      rw [Measure.ae_prod_iff_ae_ae hmD]
      filter_upwards [hae_prod] with q hq; exact ae_of_all _ fun _ ↦ hq
    refine hdom.mono' hG_meas ?_
    filter_upwards [hae_G] with p ⟨hq1, hq2⟩
    have hZ1 : ‖(Z p.1.1 : ℂ)‖ ≤ M := by
      simpa only [Complex.norm_real] using hM p.1.1 (Metric.ball_subset_closedBall hq1)
    have hZ2 : ‖(Z p.1.2 : ℂ)‖ ≤ M := by
      simpa only [Complex.norm_real] using hM p.1.2 (Metric.ball_subset_closedBall hq2)
    have he1 : ‖Complex.exp (2 * Real.pi * inner ℝ p.2 p.1.1 * Complex.I)‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * (inner ℝ p.2 p.1.1 : ℂ) * Complex.I =
          ((2 * Real.pi * inner ℝ p.2 p.1.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have he2 : ‖Complex.exp (-2 * Real.pi * inner ℝ p.2 p.1.2 * Complex.I)‖ = 1 := by
      rw [show -2 * (Real.pi : ℂ) * (inner ℝ p.2 p.1.2 : ℂ) * Complex.I =
          ((-2 * Real.pi * inner ℝ p.2 p.1.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    dsimp only [G]; rw [norm_mul, norm_mul, norm_mul, norm_mul, he1, he2, mul_one, mul_one]
    calc ‖swrfPSD R_hC p.2‖ * ‖(Z p.1.1 : ℂ)‖ * ‖(Z p.1.2 : ℂ)‖
        ≤ ‖swrfPSD R_hC p.2‖ * M * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hZ1 (norm_nonneg _)) hZ2 (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) hM0)
      _ = M ^ 2 * ‖swrfPSD R_hC p.2‖ := by ring
  have hG_eval : ∀ f : E2, ∫ q, G (q, f) ∂(μD.prod μD) = swrfPSD R_hC f *
      ((‖∫ x, (Z x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) ∂μD‖ ^ 2 : ℝ) :
        ℂ) := fun f ↦ by
    let φ₁ : E2 → ℂ := fun x ↦ (Z x : ℂ) * Complex.exp (2 * Real.pi * inner ℝ f x * Complex.I)
    let φ₂ : E2 → ℂ := fun x ↦ (Z x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I)
    have hfactor : (fun q : E2 × E2 ↦ G (q, f)) = fun q ↦ swrfPSD R_hC f * (φ₁ q.1 * φ₂ q.2) := by
      ext q; dsimp only [G, φ₁, φ₂]; ring
    rw [hfactor, integral_const_mul, integral_prod_mul (μ := μD) (ν := μD) φ₁ φ₂]
    have hconj : ∫ x, φ₁ x ∂μD = starRingEnd ℂ (∫ x, φ₂ x ∂μD) := by
      rw [← integral_conj]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [φ₁, φ₂]; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hstep2_C : ∫ q : E2 × E2, ((Z q.1 * Z q.2 * R_h (q.1 - q.2) : ℝ) : ℂ) ∂(μD.prod μD) =
      ∫ f : E2, swrfPSD R_hC f * ((‖∫ x, (Z x : ℂ) *
        Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) ∂μD‖ ^ 2 : ℝ) : ℂ) := by
    have hR_contC : Continuous R_hC := Complex.continuous_ofReal.comp hR_cont
    have hlhs : ∫ q, ((Z q.1 * Z q.2 * R_h (q.1 - q.2) : ℝ) : ℂ) ∂(μD.prod μD) =
        ∫ q, ∫ f, G (q, f) ∂νE ∂(μD.prod μD) := by
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      have hwk := swrfCorrelationFromPSD hR_contC hR_int.ofReal hPSD_int (q.1 - q.2)
      dsimp only [R_hC] at hwk; push_cast; rw [← hwk, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun f ↦ ?_); dsimp only [G]
      have hexp : Complex.exp (2 * Real.pi * inner ℝ f (q.1 - q.2) * Complex.I) =
          Complex.exp (2 * Real.pi * inner ℝ f q.1 * Complex.I) *
            Complex.exp (-2 * Real.pi * inner ℝ f q.2 * Complex.I) := by
        rw [← Complex.exp_add, inner_sub_right]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hlhs, integral_integral_swap hG_int]; exact integral_congr_ae (ae_of_all _ hG_eval)
  have hint_rhs : Integrable (fun f : E2 ↦ swrfPSD R_hC f * ((‖∫ x, (Z x : ℂ) *
      Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) ∂μD‖ ^ 2 : ℝ) : ℂ)) νE :=
    hG_int.integral_prod_right.congr (ae_of_all _ hG_eval)
  have hre := congrArg Complex.re hstep2_C
  rw [integral_complex_ofReal, Complex.ofReal_re] at hre
  change ∫ q, Z q.1 * Z q.2 * R_h (q.1 - q.2) ∂(μD.prod μD) = Complex.reCLM (∫ f, swrfPSD R_hC f *
    ((‖∫ x, (Z x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ f x * Complex.I) ∂μD‖ ^ 2 : ℝ) : ℂ)
    ∂νE) at hre
  rw [(Complex.reCLM.integral_comp_comm hint_rhs).symm] at hre
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hre; rw [hstep1, hre]

/-- **SWRF Zernike Spectral Weight Formula**: specialization of `swrf_spectral_weight_formula` to
the scaled circular-aperture Zernike mode $Z_n^m(R^{-1}\mathbf{x})$ over $B(0, R)$ for $R > 0$. -/
theorem swrf_zernike_spectral_weight_formula {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ R : ℝ) (hR : 0 < R) (n : ℕ) (m : ℤ)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {R_h : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_cont : Continuous R_h) (hR_int : Integrable R_h)
    (hPSD_int : Integrable (swrfPSD (fun τ ↦ (R_h τ : ℂ))))
    (hcov_int : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Integrable (fun s ↦ h s x * h s y) P)
    (hcov : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ∫ s, h s x * h s y ∂P = R_h (x - y)) :
    ∫ s, (κ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        h s x * Polynomial.zernikeDisk n m (R⁻¹ • x)) ^ 2 ∂P =
      κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
        (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖zernikeBasisFT n m R f‖ ^ 2 := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Polynomial.zernikeDisk n m (R⁻¹ • x)) :=
    (Polynomial.continuous_zernikeDisk n m).comp (continuous_const_smul R⁻¹)
  simpa only [zernikeBasisFT_apply] using
    swrf_spectral_weight_formula P κ R hR hh_meas hR_cont hR_int hPSD_int hcov_int hcov
      hcont.continuousOn

/-- **Scaled Area-Normalized SWRF Zernike Spectral Weight Formula**: for aperture radius $R > 0$,
dividing the aperture integral by $\pi R^2$ pairs the modal second moment directly with
`zernikeNormalizedBasisFT n m R`. -/
theorem swrf_normalized_zernike_spectral_weight_formula_scaled {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ R : ℝ) (hR : 0 < R) (n : ℕ) (m : ℤ)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {R_h : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_cont : Continuous R_h) (hR_int : Integrable R_h)
    (hPSD_int : Integrable (swrfPSD (fun τ ↦ (R_h τ : ℂ))))
    (hcov_int : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, Integrable (fun s ↦ h s x * h s y) P)
    (hcov : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ∫ s, h s x * h s y ∂P = R_h (x - y)) :
    ∫ s, (κ * ((Real.pi * R ^ 2)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        h s x * Polynomial.zernikeDisk n m (R⁻¹ • x))) ^ 2 ∂P =
      κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re *
        ‖zernikeNormalizedBasisFT n m R f‖ ^ 2 := by
  set c : ℝ := (Real.pi * R ^ 2)⁻¹
  have hlhs : ∫ s, (κ * (c * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
      h s x * Polynomial.zernikeDisk n m (R⁻¹ • x))) ^ 2 ∂P =
      c ^ 2 * ∫ s, (κ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        h s x * Polynomial.zernikeDisk n m (R⁻¹ • x)) ^ 2 ∂P := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); ring
  have hrhs : κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re *
      ‖zernikeNormalizedBasisFT n m R f‖ ^ 2 =
      c ^ 2 * (κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2),
        (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖zernikeBasisFT n m R f‖ ^ 2) := by
    have hnorm : ∀ f : EuclideanSpace ℝ (Fin 2),
        (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖zernikeNormalizedBasisFT n m R f‖ ^ 2 =
          c ^ 2 * ((swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re * ‖zernikeBasisFT n m R f‖ ^ 2) :=
      fun f ↦ by
        rw [zernikeNormalizedBasisFT_apply, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi * R ^ 2)]
        dsimp only [c]; ring
    simp_rw [hnorm]; rw [integral_const_mul]; ring
  rw [hlhs, hrhs, swrf_zernike_spectral_weight_formula P κ R hR n m hh_meas hR_cont hR_int hPSD_int
    hcov_int hcov]

/-- **SWRF Normalized Zernike Spectral Weight Formula**: on the unit disk $R = 1$, the second
moment of `swrfModalCoeff (fun x ↦ κ * h s x) k` equals
$\kappa^2 \int_{\mathbb{R}^2} \mathrm{Re}(\mathrm{PSD}(\mathbf{f}))
\|\mathrm{zernikeNormalizedBasisFT}\;n_k\;m_k\;1\;\mathbf{f}\|^2\,d\mathbf{f}$, unifying
`swrfModalCoeff` with Parseval modal energy. -/
theorem swrf_normalized_zernike_spectral_weight_formula {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (κ : ℝ) (k : Polynomial.ValidZernikeIndex)
    {h : Ω → EuclideanSpace ℝ (Fin 2) → ℝ} (hh_meas : Measurable (Function.uncurry h))
    {R_h : EuclideanSpace ℝ (Fin 2) → ℝ} (hR_cont : Continuous R_h) (hR_int : Integrable R_h)
    (hPSD_int : Integrable (swrfPSD (fun τ ↦ (R_h τ : ℂ))))
    (hcov_int : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Integrable (fun s ↦ h s x * h s y) P)
    (hcov : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∫ s, h s x * h s y ∂P = R_h (x - y)) :
    ∫ s, (swrfModalCoeff (fun x ↦ κ * h s x) k) ^ 2 ∂P =
      κ ^ 2 * ∫ f : EuclideanSpace ℝ (Fin 2), (swrfPSD (fun τ ↦ (R_h τ : ℂ)) f).re *
        ‖zernikeNormalizedBasisFT k.1.1 k.1.2 1 f‖ ^ 2 := by
  have hscaled := swrf_normalized_zernike_spectral_weight_formula_scaled P κ 1 one_pos k.1.1 k.1.2
    hh_meas hR_cont hR_int hPSD_int hcov_int hcov
  have hcoeff : ∀ s : Ω,
      κ * ((Real.pi * (1 : ℝ) ^ 2)⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        h s x * Polynomial.zernikeDisk k.1.1 k.1.2 ((1 : ℝ)⁻¹ • x)) =
      swrfModalCoeff (fun x ↦ κ * h s x) k := fun s ↦ by
    rw [swrfModalCoeff_apply]
    simp only [one_pow, mul_one, inv_one, one_smul, one_div]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (κ * h s x) * Polynomial.zernikeDisk k.1.1 k.1.2 x) =
        fun x ↦ κ * (h s x * Polynomial.zernikeDisk k.1.1 k.1.2 x) := by
      ext x; ring
    rw [hfun, integral_const_mul]; ring
  simpa only [hcoeff] using hscaled

end ModalAndSpectralWeights

/-! ### Section 3: Radial Zernike--Bessel Transform & Printed Prefactor Erratum -/

section RadialZernikeTransform

/-- **Exact Radial Zernike--Bessel Fourier Transform**: for even radial order $n$, aperture radius
$R > 0$, and nonzero spatial frequency $\mathbf{f} \neq 0$,
$\mathcal{F}\{Z_n^0(R^{-1}\cdot)\}(\mathbf{f}) =
(-1)^{n/2}\sqrt{n+1}\,R\,J_{n+1}(2\pi R \|\mathbf{f}\|) / \|\mathbf{f}\|$. -/
theorem swrf_radial_zernike_fourier_true {n : ℕ} (hn : n % 2 = 0) {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 2)} (hf : f ≠ 0) :
    zernikeBasisFT n 0 R f = (-1 : ℂ) ^ (n / 2) * Real.sqrt (n + 1) * R *
      (Real.besselJ (n + 1) (2 * Real.pi * R * ‖f‖) / ‖f‖) := by
  rw [zernikeBasisFT_apply]; exact Polynomial.integral_zernikeDisk_zero_scaled_mul_cexp hn hR hf

/-- Printed radial Zernike Fourier transform formula from Appendix A (`\ref{sec:SWRF}`):
$\frac{(-1)^{n/2} i^n}{2\pi (f_r R)^{n+1}} J_{n+1}(2\pi f_r R)$. -/
def paperPrintedRadialZernikeFT (n : ℕ) (R f_r : ℝ) : ℂ :=
  ((-1 : ℂ) ^ (n / 2) * Complex.I ^ n / (2 * Real.pi * (f_r * R) ^ (n + 1))) *
    Real.besselJ (n + 1) (2 * Real.pi * f_r * R)
theorem paperPrintedRadialZernikeFT_def (n : ℕ) (R f_r : ℝ) : paperPrintedRadialZernikeFT n R f_r =
    ((-1 : ℂ) ^ (n / 2) * Complex.I ^ n / (2 * Real.pi * (f_r * R) ^ (n + 1))) *
      Real.besselJ (n + 1) (2 * Real.pi * f_r * R) := by rfl
@[simp, grind =] theorem paperPrintedRadialZernikeFT_apply (n : ℕ) (R f_r : ℝ) :
    paperPrintedRadialZernikeFT n R f_r =
      ((-1 : ℂ) ^ (n / 2) * Complex.I ^ n / (2 * Real.pi * (f_r * R) ^ (n + 1))) *
        Real.besselJ (n + 1) (2 * Real.pi * f_r * R) := by rfl

/-- Strict positivity of the Bessel value $J_1(1) > 0$ via its alternating series tail. -/
theorem besselJ_one_one_pos : 0 < Real.besselJ 1 1 := by
  have ha_sum := Real.hasSum_besselJ_natCast 1 1; simp only [Nat.cast_one] at ha_sum
  set a : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * ((1 : ℝ) / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))
  have hsplit : Real.besselJ 1 1 = a 0 + ∑' k : ℕ, a (k + 1) := by
    rw [← ha_sum.tsum_eq, ha_sum.summable.tsum_eq_zero_add]
  have ha0 : a 0 = 1 / 2 := by simp [a]
  set b : ℕ → ℝ := fun k ↦ -((1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k)
  have hb_sum : Summable b :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
      (1 / 8 : ℝ)).neg
  have hb_tsum : ∑' k : ℕ, b k = -(1 / 6 : ℝ) := by
    simp only [b, tsum_neg, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)]; norm_num
  have hle : ∀ k : ℕ, b k ≤ a (k + 1) := fun k ↦ by
    have h1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
    have h2 : (1 : ℝ) ≤ ((k + 1 + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k + 1 + 1)
    have hfac : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) * ((k + 1 + 1).factorial : ℝ) := by nlinarith
    refine neg_le_of_abs_le ?_; dsimp only [a]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (2 * (k + 1) + 1)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + 1).factorial : ℝ) *
        ((k + 1 + 1).factorial : ℝ))]
    refine (div_le_self (by positivity) hfac).trans_eq ?_
    rw [show 2 * (k + 1) + 1 = 3 + 2 * k by omega, pow_add, pow_mul]; norm_num
  have htail_ge : -(1 / 6 : ℝ) ≤ ∑' k : ℕ, a (k + 1) := by
    rw [← hb_tsum]; exact hb_sum.tsum_le_tsum hle ((summable_nat_add_iff 1).mpr ha_sum.summable)
  rw [hsplit, ha0]; linarith

/-- **Erratum Counterexample (Radial Zernike Fourier Transform)**:
1. For every even order $n = 2k$, $(-1)^k i^{2k} = +1$ (e.g. $+1 \neq -1$ at defocus $n = 2$).
2. At piston $n = 0$, $R = 1$, and $\mathbf{f} = ((2\pi)^{-1}, 0)$, the true transform equals
   $2\pi J_1(1)$ whereas the printed formula evaluates to $J_1(1) \neq 2\pi J_1(1)$. -/
theorem erratum_radial_zernike_ft_dai :
    (∀ k : ℕ, (-1 : ℂ) ^ ((2 * k) / 2) * Complex.I ^ (2 * k) = 1) ∧
      ((-1 : ℂ) ^ (2 / 2) * Complex.I ^ 2 ≠ (-1 : ℂ) ^ (2 / 2)) ∧
      (let f : EuclideanSpace ℝ (Fin 2) := !₂[(2 * Real.pi)⁻¹, 0]
       f ≠ 0 ∧ zernikeBasisFT 0 0 1 f = 2 * Real.pi * (Real.besselJ 1 1 : ℂ) ∧
         paperPrintedRadialZernikeFT 0 1 ‖f‖ = (Real.besselJ 1 1 : ℂ) ∧
         zernikeBasisFT 0 0 1 f ≠ paperPrintedRadialZernikeFT 0 1 ‖f‖) := by
  have hsign : ∀ k : ℕ, (-1 : ℂ) ^ ((2 * k) / 2) * Complex.I ^ (2 * k) = 1 := fun k ↦ by
    rw [Nat.mul_div_right k two_pos, pow_mul, Complex.I_sq, ← mul_pow]; norm_num
  have hsign2 : (-1 : ℂ) ^ (2 / 2) * Complex.I ^ 2 ≠ (-1 : ℂ) ^ (2 / 2) := by
    norm_num [Complex.I_sq]
  dsimp only; set f : EuclideanSpace ℝ (Fin 2) := !₂[(2 * Real.pi)⁻¹, 0]
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [f, Real.pi_ne_zero] at h00
  have hf_norm : ‖f‖ = (2 * Real.pi)⁻¹ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [f, Real.pi_pos.le]
  have htrue : zernikeBasisFT 0 0 1 f = 2 * Real.pi * (Real.besselJ 1 1 : ℂ) := by
    rw [swrf_radial_zernike_fourier_true (by decide) one_pos hf_ne, hf_norm, mul_one,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    simp only [Nat.zero_div, pow_zero, one_mul, Nat.cast_zero, zero_add, Real.sqrt_one,
      Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      div_inv_eq_mul]; ring
  have hprinted : paperPrintedRadialZernikeFT 0 1 ‖f‖ = (Real.besselJ 1 1 : ℂ) := by
    rw [paperPrintedRadialZernikeFT_apply, hf_norm]
    simp only [Nat.zero_div, pow_zero, zero_add, pow_one, mul_one,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one, Nat.cast_zero]
    rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
      div_one, one_mul]
  have hneq : zernikeBasisFT 0 0 1 f ≠ paperPrintedRadialZernikeFT 0 1 ‖f‖ := by
    rw [htrue, hprinted]; intro heq
    have hJ : (Real.besselJ 1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr besselJ_one_one_pos.ne'
    have h2pi : (2 * (Real.pi : ℂ)) = 1 :=
      mul_right_cancel₀ hJ (by simpa [mul_assoc] using heq)
    have h2piR := congrArg Complex.re h2pi
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re] at h2piR
    linarith [Real.pi_gt_three]
  exact ⟨hsign, hsign2, hf_ne, htrue, hprinted, hneq⟩

end RadialZernikeTransform

end Papers.arxiv_2506_16847
end
