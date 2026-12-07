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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Optical Chaos Foundations, Eikonal Duality & 2D Chaotic Surfaces

Formalization under standard Lean axioms of the physical optical-chaos foundations,
geometric-wave eikonal duality, Fresnel--Kirchhoff diffraction bounds, and two-dimensional
chaotic map surface height expansions from Moriya (`arXiv:2506.16847v1`):

1. **Chaos-Induced Path Divergence & Fractal PSD Scaling** (Sections 1.1.1--1.1.2,
   `ACH_16.tex:158–215`): `chaoticPathDifference`, `chaoticPhaseDifference`, Lyapunov growth
   ODEs, divergence at $+\infty$, classical $\lambda_L = 0$ limit, `fractalSpectralExponent`
   ($8 - 2 D_f$), `selfAffineHurst` ($3 - D_f$), Berry--Hannay scaling $2 + 2 H = 8 - 2 D_f$,
   and `fractalPSDEnvelope` monotonicity.
2. **Geometric-Wave Eikonal Duality & Fresnel--Kirchhoff Diffraction** (Section 2.1,
   `ACH_16.tex:308–381`): `chaoticReflectionPhase`, `chaoticRayDeflection`, specular reflection
   bridge `chaoticRayDeflection_reflectionPhase`, 3D eikonal gradient `eikonalPhaseGradient`
   and `IsEikonalPhase` (Eq. `(352)`), norm identity `norm_eikonalPhaseGradient_eq`, ray
   deflection bridge `chaoticRayDeflection_eikonal_sub` (Eq. `(358)`), and
   `fresnelKirchhoffIntegral` amplitude bound.
3. **2D Parameterized Chaotic Maps & Surface Height Expansions** (Section 2.2,
   `ACH_16.tex:382–428`): `chaosCorrelationLength2D`, 2D chaotic map step `chaoticMapStep` and
   orbit `chaoticMapOrbit` (Eqs. `(403–404)`), `chaoticSurfaceHeight2D`, `chaoticModeAmplitude`,
   `chaoticModePhase`, orbit-connected `chaoticModePhaseFromOrbit` and
   `chaoticSurfaceHeight2DFromOrbit`, continuity, perturbation bounds, and Gaussian mode decay.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_16847

open Filter Function InnerProductSpace MeasureTheory Set
open scoped BigOperators Gradient Real Topology

/-! ### Section 1: Chaos-Induced Optical Path Divergence & Fractal PSD Scaling -/

section PhysicalFoundation

/-- Exponentially diverging optical path length difference
$\Delta L(t) = \Delta L_0 e^{\lambda_L t}$. -/
def chaoticPathDifference (ΔL₀ lam_L t : ℝ) : ℝ := ΔL₀ * Real.exp (lam_L * t)
theorem chaoticPathDifference_def (ΔL₀ lam_L : ℝ) :
    chaoticPathDifference ΔL₀ lam_L = fun t ↦ ΔL₀ * Real.exp (lam_L * t) := by rfl
@[simp, grind =] theorem chaoticPathDifference_apply (ΔL₀ lam_L t : ℝ) :
    chaoticPathDifference ΔL₀ lam_L t = ΔL₀ * Real.exp (lam_L * t) := by rfl

/-- Neighboring-trajectory optical phase difference
$\Delta\Phi(t) = (2\pi / \lambda)\,\Delta L_0 e^{\lambda_L t}$. -/
def chaoticPhaseDifference (lam ΔL₀ lam_L t : ℝ) : ℝ :=
  (2 * Real.pi / lam) * chaoticPathDifference ΔL₀ lam_L t
theorem chaoticPhaseDifference_def (lam ΔL₀ lam_L : ℝ) : chaoticPhaseDifference lam ΔL₀ lam_L =
    fun t ↦ (2 * Real.pi / lam) * chaoticPathDifference ΔL₀ lam_L t := by rfl
@[simp, grind =] theorem chaoticPhaseDifference_apply (lam ΔL₀ lam_L t : ℝ) :
    chaoticPhaseDifference lam ΔL₀ lam_L t =
      (2 * Real.pi / lam) * (ΔL₀ * Real.exp (lam_L * t)) := by rfl

/-- Linear growth ODE $\frac{d}{dt}\Delta L(t) = \lambda_L \Delta L(t)$. -/
theorem hasDerivAt_chaoticPathDifference (ΔL₀ lam_L t : ℝ) :
    HasDerivAt (chaoticPathDifference ΔL₀ lam_L) (lam_L * chaoticPathDifference ΔL₀ lam_L t) t := by
  refine (((hasDerivAt_id t).const_mul lam_L).exp.const_mul ΔL₀).congr_deriv ?_
  simp only [id_eq, mul_one, chaoticPathDifference_apply]; ring

/-- Linear growth ODE $\frac{d}{dt}\Delta\Phi(t) = \lambda_L \Delta\Phi(t)$ for $\lambda \neq 0$. -/
theorem hasDerivAt_chaoticPhaseDifference {lam : ℝ} (hlam : lam ≠ 0) (ΔL₀ lam_L t : ℝ) :
    HasDerivAt (chaoticPhaseDifference lam ΔL₀ lam_L)
      (lam_L * chaoticPhaseDifference lam ΔL₀ lam_L t) t := by
  have hmul : HasDerivAt (fun s ↦ lam * chaoticPhaseDifference lam ΔL₀ lam_L s)
      (lam * (lam_L * chaoticPhaseDifference lam ΔL₀ lam_L t)) t := by
    have hfun : (fun s ↦ lam * chaoticPhaseDifference lam ΔL₀ lam_L s) =
        fun s ↦ (2 * Real.pi) * chaoticPathDifference ΔL₀ lam_L s := by
      ext s; rw [chaoticPhaseDifference_apply, chaoticPathDifference_apply,
        ← mul_assoc, mul_div_cancel₀ _ hlam]
    rw [hfun]
    refine ((hasDerivAt_chaoticPathDifference ΔL₀ lam_L t).const_mul (2 * Real.pi)).congr_deriv ?_
    rw [chaoticPhaseDifference_apply, chaoticPathDifference_apply]
    field_simp [hlam]
  have hdiv := hmul.const_mul lam⁻¹
  refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only; exact (inv_mul_cancel_left₀ hlam _).symm
  · exact inv_mul_cancel_left₀ hlam _

/-- Unbounded exponential divergence of `chaoticPathDifference` as $t \to \infty$ when
$\Delta L_0 > 0$ and $\lambda_L > 0$. -/
theorem tendsto_chaoticPathDifference_atTop {ΔL₀ lam_L : ℝ} (hΔ : 0 < ΔL₀) (hL : 0 < lam_L) :
    Tendsto (chaoticPathDifference ΔL₀ lam_L) atTop atTop :=
  Tendsto.const_mul_atTop hΔ (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hL tendsto_id))

/-- Unbounded exponential divergence of `chaoticPhaseDifference` as $t \to \infty$ when
$\lambda > 0$, $\Delta L_0 > 0$, and $\lambda_L > 0$. -/
theorem tendsto_chaoticPhaseDifference_atTop {lam ΔL₀ lam_L : ℝ}
    (hlam : 0 < lam) (hΔ : 0 < ΔL₀) (hL : 0 < lam_L) :
    Tendsto (chaoticPhaseDifference lam ΔL₀ lam_L) atTop atTop :=
  Tendsto.const_mul_atTop (by positivity) (tendsto_chaoticPathDifference_atTop hΔ hL)

/-- Zero-Lyapunov classical limit at $\lambda_L = 0$ for $\lambda \neq 0$. -/
theorem chaoticPathAndPhase_zero_lyapunov {lam : ℝ} (hlam : lam ≠ 0) (ΔL₀ t : ℝ) :
    chaoticPathDifference ΔL₀ 0 t = ΔL₀ ∧
      chaoticPhaseDifference lam ΔL₀ 0 t = (2 * Real.pi / lam) * ΔL₀ := by
  refine ⟨by simp, mul_left_cancel₀ hlam ?_⟩
  rw [chaoticPhaseDifference_apply, zero_mul, Real.exp_zero, mul_one,
    ← mul_assoc, mul_div_cancel₀ _ hlam]

/-- Self-affine 2D surface PSD exponent $8 - 2 D_f$. -/
def fractalSpectralExponent (D_f : ℝ) : ℝ := 8 - 2 * D_f
theorem fractalSpectralExponent_def : fractalSpectralExponent = fun D_f ↦ 8 - 2 * D_f := by rfl
@[simp, grind =] theorem fractalSpectralExponent_apply (D_f : ℝ) :
    fractalSpectralExponent D_f = 8 - 2 * D_f := by rfl

/-- Hurst exponent $H = 3 - D_f$ of a 2D self-affine surface embedded in $\mathbb{R}^3$. -/
def selfAffineHurst (D_f : ℝ) : ℝ := 3 - D_f
theorem selfAffineHurst_def : selfAffineHurst = fun D_f ↦ 3 - D_f := by rfl
@[simp, grind =] theorem selfAffineHurst_apply (D_f : ℝ) : selfAffineHurst D_f = 3 - D_f := by rfl

/-- Isotropic power-law PSD envelope $C \|\mathbf{f}\|^{-(8 - 2 D_f)}$. -/
def fractalPSDEnvelope (C D_f : ℝ) (f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  C * ‖f‖ ^ (-fractalSpectralExponent D_f)
theorem fractalPSDEnvelope_def (C D_f : ℝ) :
    fractalPSDEnvelope C D_f = fun f ↦ C * ‖f‖ ^ (-fractalSpectralExponent D_f) := by rfl
@[simp, grind =] theorem fractalPSDEnvelope_apply (C D_f : ℝ) (f : EuclideanSpace ℝ (Fin 2)) :
    fractalPSDEnvelope C D_f f = C * ‖f‖ ^ (-(8 - 2 * D_f)) := by rfl

/-- Berry--Hannay Hurst identity $2 + 2 H = 8 - 2 D_f$. -/
theorem two_add_two_mul_selfAffineHurst (D_f : ℝ) :
    2 + 2 * selfAffineHurst D_f = fractalSpectralExponent D_f := by
  simp only [selfAffineHurst_apply, fractalSpectralExponent_apply]; ring

/-- Equivalence of $D_f \in (2, 3)$ with $H \in (0, 1)$ and $8 - 2 D_f \in (2, 4)$. -/
theorem fractalDimension_mem_Ioo_iff (D_f : ℝ) : D_f ∈ Set.Ioo 2 3 ↔
    selfAffineHurst D_f ∈ Set.Ioo 0 1 ∧ fractalSpectralExponent D_f ∈ Set.Ioo 2 4 := by
  simp only [Set.mem_Ioo, selfAffineHurst_apply, fractalSpectralExponent_apply]
  exact ⟨fun ⟨h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h0, h1⟩, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- High-frequency coupling enhancement: for $\|\mathbf{f}\| > 1$ and $C > 0$, larger fractal
dimension $D_1 < D_2$ strictly increases the PSD envelope. -/
theorem fractalPSDEnvelope_strictMono_high_freq {C D₁ D₂ : ℝ} {f : EuclideanSpace ℝ (Fin 2)}
    (hC : 0 < C) (hf : 1 < ‖f‖) (hD : D₁ < D₂) :
    fractalPSDEnvelope C D₁ f < fractalPSDEnvelope C D₂ f := by
  simp only [fractalPSDEnvelope_apply]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hf (by linarith)) hC

end PhysicalFoundation

/-! ### Section 2: Geometric-Wave Duality, Eikonal Equation & 2D Chaotic Surfaces -/

section GeometricWaveDualityAndSurfaces

/-- Reflecting-surface phase perturbation $\Phi_{\mathrm{chaos}}(\mathbf{x}) =
\frac{4\pi}{\lambda} h(\mathbf{x}) \cos\theta_i$ for wavelength $\lambda$ and incidence angle
$\theta_i$. -/
def chaoticReflectionPhase (lam θ_i : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (4 * Real.pi / lam) * h x * Real.cos θ_i
theorem chaoticReflectionPhase_def (lam θ_i : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    chaoticReflectionPhase lam θ_i h = fun x ↦ (4 * Real.pi / lam) * h x * Real.cos θ_i := by rfl
@[simp, grind =] theorem chaoticReflectionPhase_apply (lam θ_i : ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    chaoticReflectionPhase lam θ_i h x = (4 * Real.pi / lam) * h x * Real.cos θ_i := by rfl

/-- Paraxial eikonal ray-trajectory deflection vector
$\mathbf{D}_{\mathrm{chaos}}(\mathbf{x}) = -(\lambda / 2\pi)\,\nabla\Phi(\mathbf{x})$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def chaoticRayDeflection (lam : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -(lam / (2 * Real.pi)) • gradient Φ x
theorem chaoticRayDeflection_def (lam : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    chaoticRayDeflection lam Φ = fun x ↦ -(lam / (2 * Real.pi)) • gradient Φ x := by rfl
@[simp, grind =] theorem chaoticRayDeflection_apply (lam : ℝ)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    chaoticRayDeflection lam Φ x = -(lam / (2 * Real.pi)) • gradient Φ x := by rfl

/-- **Specular Reflection Geometric-Wave Bridge**: for a surface height $h$ differentiable at
$\mathbf{x}$ and nonzero wavelength $\lambda \neq 0$, the wave-optical eikonal deflection of
`chaoticReflectionPhase` equals $-(2 \cos\theta_i)\,\nabla h(\mathbf{x})$. -/
theorem chaoticRayDeflection_reflectionPhase {lam θ_i : ℝ} (hlam : lam ≠ 0)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hh : DifferentiableAt ℝ h x) :
    chaoticRayDeflection lam (chaoticReflectionPhase lam θ_i h) x =
      -(2 * Real.cos θ_i) • gradient h x := by
  have hphase : chaoticReflectionPhase lam θ_i h = ((4 * Real.pi / lam) * Real.cos θ_i) • h := by
    ext y; simp only [chaoticReflectionPhase_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hgrad : gradient (chaoticReflectionPhase lam θ_i h) x =
      ((4 * Real.pi / lam) * Real.cos θ_i) • gradient h x := by
    rw [hphase, gradient, fderiv_const_smul hh, map_smul]; rfl
  rw [chaoticRayDeflection_apply, hgrad, smul_smul]; congr 1
  field_simp [hlam, Real.pi_ne_zero]; ring

/-- Three-dimensional eikonal phase gradient $\frac{2\pi}{\lambda} n \hat{\mathbf{k}}$ in
`EuclideanSpace ℝ (Fin 3)` (Eq. `(352)`). -/
def eikonalPhaseGradient (lam n : ℝ) (k_hat : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (2 * Real.pi / lam * n) • k_hat
theorem eikonalPhaseGradient_def (lam n : ℝ) (k_hat : EuclideanSpace ℝ (Fin 3)) :
    eikonalPhaseGradient lam n k_hat = (2 * Real.pi / lam * n) • k_hat := by rfl
@[simp, grind =] theorem eikonalPhaseGradient_apply (lam n : ℝ)
    (k_hat : EuclideanSpace ℝ (Fin 3)) :
    eikonalPhaseGradient lam n k_hat = (2 * Real.pi / lam * n) • k_hat := by rfl

/-- Predicate asserting that a 3D optical phase function $\Phi$ satisfies the eikonal equation
$\nabla \Phi(\mathbf{x}) = \frac{2\pi}{\lambda} n \hat{\mathbf{k}}(\mathbf{x})$ on $U$
(Eq. `(352)`). -/
def IsEikonalPhase (lam n : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (k_hat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ x ∈ U, gradient Φ x = eikonalPhaseGradient lam n (k_hat x)
theorem isEikonalPhase_def (lam n : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (k_hat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsEikonalPhase lam n U k_hat Φ =
      ∀ x ∈ U, gradient Φ x = eikonalPhaseGradient lam n (k_hat x) := by rfl
@[simp, grind =] theorem isEikonalPhase_iff (lam n : ℝ) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (k_hat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsEikonalPhase lam n U k_hat Φ ↔
      ∀ x ∈ U, gradient Φ x = eikonalPhaseGradient lam n (k_hat x) := Iff.rfl

/-- Norm of the 3D eikonal gradient: $\|\frac{2\pi}{\lambda} n \hat{\mathbf{k}}\| =
\frac{2\pi}{|\lambda|} |n|$ whenever $\|\hat{\mathbf{k}}\| = 1$. -/
theorem norm_eikonalPhaseGradient_eq (lam n : ℝ) {k_hat : EuclideanSpace ℝ (Fin 3)}
    (hk : ‖k_hat‖ = 1) :
    ‖eikonalPhaseGradient lam n k_hat‖ = (2 * Real.pi / |lam|) * |n| := by
  rw [eikonalPhaseGradient_apply, norm_smul, hk, mul_one, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos Real.two_pi_pos]

/-- Gradient norm identity $\|\nabla \Phi(\mathbf{x})\| = \frac{2\pi}{|\lambda|} |n|$ for any
solution of `IsEikonalPhase` with unit ray direction $\|\hat{\mathbf{k}}(\mathbf{x})\| = 1$. -/
theorem IsEikonalPhase.norm_gradient_eq {lam n : ℝ} {U : Set (EuclideanSpace ℝ (Fin 3))}
    {k_hat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΦ : IsEikonalPhase lam n U k_hat Φ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U) (hk : ‖k_hat x‖ = 1) :
    ‖gradient Φ x‖ = (2 * Real.pi / |lam|) * |n| := by
  rw [hΦ x hx, norm_eikonalPhaseGradient_eq lam n hk]

/-- General 3D eikonal ray-direction difference identity for refractive index $n = 1$ and
$\lambda \neq 0$: $\hat{\mathbf{k}}_{\mathrm{total}}(\mathbf{x}) - \hat{\mathbf{k}}_0(\mathbf{x})
= \frac{\lambda}{2\pi}(\nabla\Phi_{\mathrm{total}}(\mathbf{x}) - \nabla\Phi_0(\mathbf{x}))$. -/
theorem eikonal_sub_eq {lam : ℝ} (hlam : lam ≠ 0) {U : Set (EuclideanSpace ℝ (Fin 3))}
    {k₀ k_total : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Φ₀ Φ_total : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hk₀ : IsEikonalPhase lam 1 U k₀ Φ₀) (hktot : IsEikonalPhase lam 1 U k_total Φ_total)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U) :
    k_total x - k₀ x = (lam / (2 * Real.pi)) • (gradient Φ_total x - gradient Φ₀ x) := by
  rw [hktot x hx, hk₀ x hx, eikonalPhaseGradient_apply, eikonalPhaseGradient_apply, mul_one,
    ← smul_sub, smul_smul]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [div_mul_div_cancel₀ hpi, div_self hlam, one_smul]

private lemma gradient_comp_proj2 (Φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hΦ : DifferentiableAt ℝ Φ !₂[x 0, x 1]) :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ Φ !₂[y 0, y 1]) x =
      !₂[(gradient Φ !₂[x 0, x 1]) 0, (gradient Φ !₂[x 0, x 1]) 1, 0] := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) i.castSucc)
  have hL : ∀ y : EuclideanSpace ℝ (Fin 3), L y = !₂[y 0, y 1] := fun y ↦ by
    ext i; fin_cases i <;> rfl
  have hcomp : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Φ !₂[y 0, y 1]) = Φ ∘ L := by
    ext y; simp [hL]
  let g' : EuclideanSpace ℝ (Fin 3) :=
    !₂[(gradient Φ !₂[x 0, x 1]) 0, (gradient Φ !₂[x 0, x 1]) 1, 0]
  have hfderiv : (fderiv ℝ Φ (L x)).comp L =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) g' := by
    apply ContinuousLinearMap.ext; intro v
    rw [ContinuousLinearMap.comp_apply, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Fin.sum_univ_three]
    simp [hL, g']
  have hgrad : HasGradientAt (Φ ∘ L) g' x := by
    rw [hasGradientAt_iff_hasFDerivAt, ← hfderiv]
    exact (hL x ▸ hΦ).hasFDerivAt.comp x L.hasFDerivAt
  rw [hcomp]; exact hgrad.gradient

/-- **Eikonal Ray Deflection Bridge** (Eq. `(358)`): for $n = 1$ and $\lambda \neq 0$, if
$\Phi_0$ and $\Phi_{\mathrm{total}}(\mathbf{x}) = \Phi_0(\mathbf{x}) -
\Phi_{\mathrm{chaos}}(x_0, x_1)$ satisfy the 3D eikonal equation on $U$ with ray directions
$\hat{\mathbf{k}}_0$ and $\hat{\mathbf{k}}_{\mathrm{total}}$, then the 3D ray direction change
$\hat{\mathbf{k}}_{\mathrm{total}}(\mathbf{x}) - \hat{\mathbf{k}}_0(\mathbf{x})$ has
transverse components equal to `chaoticRayDeflection lam Φ_chaos !₂[x 0, x 1]` and vanishing
longitudinal component. -/
theorem chaoticRayDeflection_eikonal_sub {lam : ℝ} (hlam : lam ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    {k₀ k_total : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Φ₀ Φ_total : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Φ_chaos : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk₀ : IsEikonalPhase lam 1 U k₀ Φ₀) (hktot : IsEikonalPhase lam 1 U k_total Φ_total)
    (hΦ_rel : ∀ y : EuclideanSpace ℝ (Fin 3), Φ_total y = Φ₀ y - Φ_chaos !₂[y 0, y 1])
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U)
    (hΦ₀ : DifferentiableAt ℝ Φ₀ x) (hΦc : DifferentiableAt ℝ Φ_chaos !₂[x 0, x 1]) :
    k_total x - k₀ x =
      !₂[(chaoticRayDeflection lam Φ_chaos !₂[x 0, x 1]) 0,
         (chaoticRayDeflection lam Φ_chaos !₂[x 0, x 1]) 1, 0] ∧
    !₂[(k_total x - k₀ x) 0, (k_total x - k₀ x) 1] =
      chaoticRayDeflection lam Φ_chaos !₂[x 0, x 1] ∧
    ‖k_total x - k₀ x‖ = ‖chaoticRayDeflection lam Φ_chaos !₂[x 0, x 1]‖ := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) i.castSucc)
  have hL : ∀ y : EuclideanSpace ℝ (Fin 3), L y = !₂[y 0, y 1] := fun y ↦ by
    ext i; fin_cases i <;> rfl
  have htot_eq : Φ_total = Φ₀ - (fun y : EuclideanSpace ℝ (Fin 3) ↦ Φ_chaos !₂[y 0, y 1]) := by
    ext y; exact hΦ_rel y
  have hdiff2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Φ_chaos !₂[y 0, y 1]) x := by
    have hcomp : (fun y : EuclideanSpace ℝ (Fin 3) ↦ Φ_chaos !₂[y 0, y 1]) = Φ_chaos ∘ L := by
      ext y; simp [hL]
    rw [hcomp]; exact (hL x ▸ hΦc).comp x L.differentiableAt
  have hgrad_tot : gradient Φ_total x = gradient Φ₀ x -
      !₂[(gradient Φ_chaos !₂[x 0, x 1]) 0, (gradient Φ_chaos !₂[x 0, x 1]) 1, 0] := by
    rw [htot_eq, TauCeti.gradient_sub hΦ₀ hdiff2, gradient_comp_proj2 Φ_chaos hΦc]
  have hsub : k_total x - k₀ x =
      !₂[(chaoticRayDeflection lam Φ_chaos !₂[x 0, x 1]) 0,
         (chaoticRayDeflection lam Φ_chaos !₂[x 0, x 1]) 1, 0] := by
    rw [eikonal_sub_eq hlam hk₀ hktot hx, hgrad_tot, sub_sub_cancel_left, smul_neg]
    ext i; fin_cases i <;> simp [chaoticRayDeflection_apply]
  refine ⟨hsub, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [hsub]
  · rw [hsub, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp

/-- Scalar Fresnel--Kirchhoff aperture diffraction integral incorporating a chaotic phase screen
$\Phi_{\mathrm{chaos}}$: $U = (i\lambda)^{-1} \int_A U_0(\mathbf{r}')
e^{i\Phi_{\mathrm{chaos}}(\mathbf{r}')}\frac{e^{i k R(\mathbf{r}')}}{R(\mathbf{r}')}\,d\mathbf{r}'$.
-/
def fresnelKirchhoffIntegral (lam k : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (U₀ : EuclideanSpace ℝ (Fin 2) → ℂ) (Φ_chaos R : EuclideanSpace ℝ (Fin 2) → ℝ) : ℂ :=
  (Complex.I * (lam : ℂ))⁻¹ * ∫ r' in A, U₀ r' * Complex.exp (Complex.I * (Φ_chaos r' : ℂ)) *
    (Complex.exp (Complex.I * (k : ℂ) * (R r' : ℂ)) / (R r' : ℂ))
theorem fresnelKirchhoffIntegral_def (lam k : ℝ) (A : Set (EuclideanSpace ℝ (Fin 2)))
    (U₀ : EuclideanSpace ℝ (Fin 2) → ℂ) (Φ_chaos R : EuclideanSpace ℝ (Fin 2) → ℝ) :
    fresnelKirchhoffIntegral lam k A U₀ Φ_chaos R = (Complex.I * (lam : ℂ))⁻¹ *
      ∫ r' in A, U₀ r' * Complex.exp (Complex.I * (Φ_chaos r' : ℂ)) *
        (Complex.exp (Complex.I * (k : ℂ) * (R r' : ℂ)) / (R r' : ℂ)) := by rfl

/-- Aperture triangle-inequality amplitude bound for `fresnelKirchhoffIntegral`: phase factors
$e^{i\Phi_{\mathrm{chaos}}}$ and $e^{ikR}$ have unit modulus, so for $\lambda > 0$, measurable $A$,
$R \neq 0$ on $A$, and integrable $\|U_0\| / |R|$ on $A$,
$\|U\| \le \lambda^{-1} \int_A \|U_0(\mathbf{r}')\| / |R(\mathbf{r}')|$. -/
theorem norm_fresnelKirchhoffIntegral_le {lam : ℝ} (hlam : 0 < lam) (k : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A)
    (U₀ : EuclideanSpace ℝ (Fin 2) → ℂ) (Φ_chaos : EuclideanSpace ℝ (Fin 2) → ℝ)
    {R : EuclideanSpace ℝ (Fin 2) → ℝ} (hR : ∀ r' ∈ A, R r' ≠ 0)
    (hU : IntegrableOn (fun r' ↦ ‖U₀ r'‖ / |R r'|) A) :
    ‖fresnelKirchhoffIntegral lam k A U₀ Φ_chaos R‖ ≤ lam⁻¹ * ∫ r' in A, ‖U₀ r'‖ / |R r'| := by
  have hpt_eq : ∀ r' : EuclideanSpace ℝ (Fin 2),
      ‖U₀ r' * Complex.exp (Complex.I * (Φ_chaos r' : ℂ)) *
        (Complex.exp (Complex.I * (k : ℂ) * (R r' : ℂ)) / (R r' : ℂ))‖ =
      ‖U₀ r'‖ / |R r'| := fun r' ↦ by
    have h1 : ‖Complex.exp (Complex.I * (Φ_chaos r' : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.exp (Complex.I * (k : ℂ) * (R r' : ℂ))‖ = 1 := by
      rw [show Complex.I * (k : ℂ) * (R r' : ℂ) = ((k * R r' : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, norm_div, h1, h2, mul_one, Complex.norm_real, Real.norm_eq_abs,
      mul_one_div]
  have hnorm_int : Integrable (fun r' : EuclideanSpace ℝ (Fin 2) ↦
      ‖U₀ r' * Complex.exp (Complex.I * (Φ_chaos r' : ℂ)) *
        (Complex.exp (Complex.I * (k : ℂ) * (R r' : ℂ)) / (R r' : ℂ))‖)
      (volume.restrict A) :=
    hU.congr (ae_of_all _ fun r' ↦ (hpt_eq r').symm)
  rw [fresnelKirchhoffIntegral_def, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hlam.le]; gcongr
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hnorm_int hU ?_)
  filter_upwards [ae_restrict_mem hA] with r' hr'
  refine (le_div_iff₀ (abs_pos.mpr (hR r' hr'))).mpr ?_
  rw [hpt_eq r', div_mul_cancel₀ _ (abs_ne_zero.mpr (hR r' hr'))]

/-- Characteristic chaos correlation length $\xi_{\mathrm{chaos}} = v_{\mathrm{typ}} / \lambda_L$.
-/
def chaosCorrelationLength2D (v_typ lam_L : ℝ) : ℝ := v_typ / lam_L
theorem chaosCorrelationLength2D_def :
    chaosCorrelationLength2D = fun v_typ lam_L ↦ v_typ / lam_L := by rfl
@[simp, grind =] theorem chaosCorrelationLength2D_apply (v_typ lam_L : ℝ) :
    chaosCorrelationLength2D v_typ lam_L = v_typ / lam_L := by rfl

/-- Single iteration step $(x_{n+1}, y_{n+1}) = (F(x_n, y_n, \boldsymbol{\mu}),
G(x_n, y_n, \boldsymbol{\mu}))$ of a 2D parameterized chaotic map (Eqs. `(403–404)`). -/
def chaoticMapStep {α : Type*} (F G : ℝ → ℝ → α → ℝ) (μ : α) (p : ℝ × ℝ) : ℝ × ℝ :=
  (F p.1 p.2 μ, G p.1 p.2 μ)
theorem chaoticMapStep_def {α : Type*} (F G : ℝ → ℝ → α → ℝ) (μ : α) :
    chaoticMapStep F G μ = fun p : ℝ × ℝ ↦ (F p.1 p.2 μ, G p.1 p.2 μ) := by rfl
@[simp, grind =] theorem chaoticMapStep_apply {α : Type*} (F G : ℝ → ℝ → α → ℝ) (μ : α)
    (p : ℝ × ℝ) : chaoticMapStep F G μ p = (F p.1 p.2 μ, G p.1 p.2 μ) := by rfl

/-- $n$-th iterate $(x_n, y_n) = (F, G)_{\boldsymbol{\mu}}^{[n]}(x_0, y_0)$ of the 2D
parameterized chaotic map starting from $p_0 = (x_0, y_0)$ (Eqs. `(403–404)`). -/
def chaoticMapOrbit {α : Type*} (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  (chaoticMapStep F G μ)^[n] p₀
theorem chaoticMapOrbit_def {α : Type*} (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) :
    chaoticMapOrbit F G μ p₀ = fun n ↦ (chaoticMapStep F G μ)^[n] p₀ := by rfl
theorem chaoticMapOrbit_apply {α : Type*} (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) (n : ℕ) :
    chaoticMapOrbit F G μ p₀ n = (chaoticMapStep F G μ)^[n] p₀ := by rfl
@[simp, grind =] theorem chaoticMapOrbit_zero {α : Type*} (F G : ℝ → ℝ → α → ℝ) (μ : α)
    (p₀ : ℝ × ℝ) : chaoticMapOrbit F G μ p₀ 0 = p₀ := by rfl
theorem chaoticMapOrbit_succ {α : Type*} (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) (n : ℕ) :
    chaoticMapOrbit F G μ p₀ (n + 1) = chaoticMapStep F G μ (chaoticMapOrbit F G μ p₀ n) := by
  rw [chaoticMapOrbit_apply, Function.iterate_succ_apply', chaoticMapOrbit_apply]

/-- First coordinate recurrence $x_{n+1} = F(x_n, y_n, \boldsymbol{\mu})$ (Eq. `(403)`). -/
theorem chaoticMapOrbit_succ_fst {α : Type*} (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ)
    (n : ℕ) : (chaoticMapOrbit F G μ p₀ (n + 1)).1 =
      F (chaoticMapOrbit F G μ p₀ n).1 (chaoticMapOrbit F G μ p₀ n).2 μ := by
  rw [chaoticMapOrbit_succ, chaoticMapStep_apply]

/-- Second coordinate recurrence $y_{n+1} = G(x_n, y_n, \boldsymbol{\mu})$ (Eq. `(404)`). -/
theorem chaoticMapOrbit_succ_snd {α : Type*} (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ)
    (n : ℕ) : (chaoticMapOrbit F G μ p₀ (n + 1)).2 =
      G (chaoticMapOrbit F G μ p₀ n).1 (chaoticMapOrbit F G μ p₀ n).2 μ := by
  rw [chaoticMapOrbit_succ, chaoticMapStep_apply]

/-- Two-dimensional deterministic chaotic surface height expansion
$h_{\mathrm{chaos}}(x, y) = h_0 + \epsilon \sum_{k,l=0}^N A_{kl}
\cos(2\pi k x / L_x + 2\pi l y / L_y + \phi_{kl})$. -/
def chaoticSurfaceHeight2D (h₀ ε L_x L_y : ℝ) (N : ℕ) (A φ : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  h₀ + ε * ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
    A k l * Real.cos (2 * Real.pi * (k : ℝ) * x 0 / L_x + 2 * Real.pi * (l : ℝ) * x 1 / L_y + φ k l)
theorem chaoticSurfaceHeight2D_def (h₀ ε L_x L_y : ℝ) (N : ℕ) (A φ : ℕ → ℕ → ℝ) :
    chaoticSurfaceHeight2D h₀ ε L_x L_y N A φ = fun x ↦ h₀ + ε * ∑ k ∈ Finset.range (N + 1),
      ∑ l ∈ Finset.range (N + 1), A k l * Real.cos
        (2 * Real.pi * (k : ℝ) * x 0 / L_x + 2 * Real.pi * (l : ℝ) * x 1 / L_y + φ k l) := by rfl
@[simp, grind =] theorem chaoticSurfaceHeight2D_apply (h₀ ε L_x L_y : ℝ) (N : ℕ) (A φ : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : chaoticSurfaceHeight2D h₀ ε L_x L_y N A φ x =
      h₀ + ε * ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), A k l * Real.cos
        (2 * Real.pi * (k : ℝ) * x 0 / L_x + 2 * Real.pi * (l : ℝ) * x 1 / L_y + φ k l) := by rfl

/-- Chaotic map spectral mode amplitude
$A_{kl} = A_0 \exp(-(k^2 + l^2)/\xi_{\mathrm{chaos}}^2)\sqrt{S_{\mathrm{map}}(k, l)}$. -/
def chaoticModeAmplitude (A₀ ξ_chaos : ℝ) (S_map : ℕ → ℕ → ℝ) (k l : ℕ) : ℝ :=
  A₀ * Real.exp (-(((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / ξ_chaos ^ 2)) * Real.sqrt (S_map k l)
theorem chaoticModeAmplitude_def (A₀ ξ_chaos : ℝ) (S_map : ℕ → ℕ → ℝ) :
    chaoticModeAmplitude A₀ ξ_chaos S_map = fun (k l : ℕ) ↦
      A₀ * Real.exp (-(((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / ξ_chaos ^ 2)) * Real.sqrt (S_map k l) := by rfl
@[simp, grind =] theorem chaoticModeAmplitude_apply (A₀ ξ_chaos : ℝ) (S_map : ℕ → ℕ → ℝ) (k l : ℕ) :
    chaoticModeAmplitude A₀ ξ_chaos S_map k l =
      A₀ * Real.exp (-(((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / ξ_chaos ^ 2)) * Real.sqrt (S_map k l) := by rfl

/-- Empirical trajectory Fourier phase
$\phi_{kl} = \arg\bigl(\frac{1}{N}\sum_{n=1}^N e^{i 2\pi (k x_n / L_x + l y_n / L_y)}\bigr)$ via
`Complex.arg`. -/
def chaoticModePhase (N : ℕ) (L_x L_y : ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin 2)) (k l : ℕ) : ℝ :=
  Complex.arg ((1 / (N : ℂ)) * ∑ n ∈ Finset.Icc 1 N,
    Complex.exp (Complex.I * (2 * Real.pi * ((k : ℝ) * traj n 0 / L_x + (l : ℝ) * traj n 1 / L_y))))
theorem chaoticModePhase_def (N : ℕ) (L_x L_y : ℝ) (traj : ℕ → EuclideanSpace ℝ (Fin 2)) :
    chaoticModePhase N L_x L_y traj = fun (k l : ℕ) ↦ Complex.arg ((1 / (N : ℂ)) *
      ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I *
        (2 * Real.pi * ((k : ℝ) * traj n 0 / L_x + (l : ℝ) * traj n 1 / L_y)))) := by rfl
@[simp, grind =] theorem chaoticModePhase_apply (N : ℕ) (L_x L_y : ℝ)
    (traj : ℕ → EuclideanSpace ℝ (Fin 2)) (k l : ℕ) : chaoticModePhase N L_x L_y traj k l =
      Complex.arg ((1 / (N : ℂ)) * ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I *
        (2 * Real.pi * ((k : ℝ) * traj n 0 / L_x + (l : ℝ) * traj n 1 / L_y)))) := by rfl

/-- Empirical mode phase $\phi_{kl}$ computed directly from the 2D chaotic map orbit
$(x_n, y_n) = \mathrm{chaoticMapOrbit}\;F\;G\;\mu\;p_0\;n$ (Eqs. `(403–404)` and `(422)`). -/
def chaoticModePhaseFromOrbit {α : Type*} (N : ℕ) (L_x L_y : ℝ)
    (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) (k l : ℕ) : ℝ :=
  Complex.arg ((1 / (N : ℂ)) * ∑ n ∈ Finset.Icc 1 N,
    Complex.exp (Complex.I * (2 * Real.pi *
      ((k : ℝ) * (chaoticMapOrbit F G μ p₀ n).1 / L_x +
       (l : ℝ) * (chaoticMapOrbit F G μ p₀ n).2 / L_y))))
theorem chaoticModePhaseFromOrbit_def {α : Type*} (N : ℕ) (L_x L_y : ℝ)
    (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) :
    chaoticModePhaseFromOrbit N L_x L_y F G μ p₀ = fun (k l : ℕ) ↦ Complex.arg ((1 / (N : ℂ)) *
      ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (2 * Real.pi *
        ((k : ℝ) * (chaoticMapOrbit F G μ p₀ n).1 / L_x +
         (l : ℝ) * (chaoticMapOrbit F G μ p₀ n).2 / L_y)))) := by rfl
@[simp, grind =] theorem chaoticModePhaseFromOrbit_apply {α : Type*} (N : ℕ) (L_x L_y : ℝ)
    (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) (k l : ℕ) :
    chaoticModePhaseFromOrbit N L_x L_y F G μ p₀ k l = Complex.arg ((1 / (N : ℂ)) *
      ∑ n ∈ Finset.Icc 1 N, Complex.exp (Complex.I * (2 * Real.pi *
        ((k : ℝ) * (chaoticMapOrbit F G μ p₀ n).1 / L_x +
         (l : ℝ) * (chaoticMapOrbit F G μ p₀ n).2 / L_y)))) := by rfl

/-- Exact bridge equating `chaoticModePhaseFromOrbit` with `chaoticModePhase` evaluated along the
embedded `EuclideanSpace ℝ (Fin 2)` orbit of `(F, G)`. -/
theorem chaoticModePhaseFromOrbit_eq_chaoticModePhase {α : Type*} (N : ℕ) (L_x L_y : ℝ)
    (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) :
    chaoticModePhaseFromOrbit N L_x L_y F G μ p₀ =
      chaoticModePhase N L_x L_y
        (fun n ↦ !₂[(chaoticMapOrbit F G μ p₀ n).1, (chaoticMapOrbit F G μ p₀ n).2]) := by
  ext k l; simp [chaoticModePhaseFromOrbit_apply, chaoticModePhase_apply]

/-- Two-dimensional chaotic surface height generated directly from the iterated map orbit
`chaoticMapOrbit F G μ p₀` via `chaoticModePhaseFromOrbit` (Eqs. `(403–404)` and `(412)`). -/
def chaoticSurfaceHeight2DFromOrbit {α : Type*} (h₀ ε L_x L_y : ℝ) (N : ℕ)
    (A : ℕ → ℕ → ℝ) (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  chaoticSurfaceHeight2D h₀ ε L_x L_y N A (chaoticModePhaseFromOrbit N L_x L_y F G μ p₀) x
theorem chaoticSurfaceHeight2DFromOrbit_def {α : Type*} (h₀ ε L_x L_y : ℝ) (N : ℕ)
    (A : ℕ → ℕ → ℝ) (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) :
    chaoticSurfaceHeight2DFromOrbit h₀ ε L_x L_y N A F G μ p₀ =
      chaoticSurfaceHeight2D h₀ ε L_x L_y N A
        (chaoticModePhaseFromOrbit N L_x L_y F G μ p₀) := by rfl
@[simp, grind =] theorem chaoticSurfaceHeight2DFromOrbit_apply {α : Type*} (h₀ ε L_x L_y : ℝ)
    (N : ℕ) (A : ℕ → ℕ → ℝ) (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    chaoticSurfaceHeight2DFromOrbit h₀ ε L_x L_y N A F G μ p₀ x =
      h₀ + ε * ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), A k l * Real.cos
        (2 * Real.pi * (k : ℝ) * x 0 / L_x + 2 * Real.pi * (l : ℝ) * x 1 / L_y +
          chaoticModePhaseFromOrbit N L_x L_y F G μ p₀ k l) := by rfl

/-- Direct identification of `chaoticSurfaceHeight2DFromOrbit` with `chaoticSurfaceHeight2D` at
the orbit-induced mode phases. -/
theorem chaoticSurfaceHeight2DFromOrbit_eq_chaoticSurfaceHeight2D {α : Type*} (h₀ ε L_x L_y : ℝ)
    (N : ℕ) (A : ℕ → ℕ → ℝ) (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) :
    chaoticSurfaceHeight2DFromOrbit h₀ ε L_x L_y N A F G μ p₀ =
      chaoticSurfaceHeight2D h₀ ε L_x L_y N A
        (chaoticModePhase N L_x L_y
          (fun n ↦ !₂[(chaoticMapOrbit F G μ p₀ n).1, (chaoticMapOrbit F G μ p₀ n).2])) := by
  rw [chaoticSurfaceHeight2DFromOrbit_def, chaoticModePhaseFromOrbit_eq_chaoticModePhase]

/-- Global continuity of `chaoticSurfaceHeight2D` on `EuclideanSpace ℝ (Fin 2)`. -/
@[continuity, fun_prop]
theorem continuous_chaoticSurfaceHeight2D (h₀ ε L_x L_y : ℝ) (N : ℕ) (A φ : ℕ → ℕ → ℝ) :
    Continuous (chaoticSurfaceHeight2D h₀ ε L_x L_y N A φ) := by
  have hx0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hx1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  rw [chaoticSurfaceHeight2D_def]
  refine continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (Real.continuous_cos.comp ?_)))
  exact (((continuous_const.mul hx0).div_const L_x).add
    ((continuous_const.mul hx1).div_const L_y)).add continuous_const

/-- Global continuity of `chaoticSurfaceHeight2DFromOrbit` on `EuclideanSpace ℝ (Fin 2)`. -/
@[continuity, fun_prop]
theorem continuous_chaoticSurfaceHeight2DFromOrbit {α : Type*} (h₀ ε L_x L_y : ℝ) (N : ℕ)
    (A : ℕ → ℕ → ℝ) (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) :
    Continuous (chaoticSurfaceHeight2DFromOrbit h₀ ε L_x L_y N A F G μ p₀) :=
  continuous_chaoticSurfaceHeight2D h₀ ε L_x L_y N A _

/-- Uniform height perturbation bound $|h_{\mathrm{chaos}}(\mathbf{x}) - h_0| \le
|\epsilon| \sum_{k,l=0}^N |A_{kl}|$. -/
theorem abs_chaoticSurfaceHeight2D_sub_le (h₀ ε L_x L_y : ℝ) (N : ℕ) (A φ : ℕ → ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : |chaoticSurfaceHeight2D h₀ ε L_x L_y N A φ x - h₀| ≤
      |ε| * ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), |A k l| := by
  rw [chaoticSurfaceHeight2D_apply, add_sub_cancel_left, abs_mul]; gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Uniform height perturbation bound for orbit-generated surfaces
`chaoticSurfaceHeight2DFromOrbit`. -/
theorem abs_chaoticSurfaceHeight2DFromOrbit_sub_le {α : Type*} (h₀ ε L_x L_y : ℝ) (N : ℕ)
    (A : ℕ → ℕ → ℝ) (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    |chaoticSurfaceHeight2DFromOrbit h₀ ε L_x L_y N A F G μ p₀ x - h₀| ≤
      |ε| * ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), |A k l| :=
  abs_chaoticSurfaceHeight2D_sub_le h₀ ε L_x L_y N A _ x

/-- Gaussian decay and monotonicity of `chaoticModeAmplitude` in radial mode number squared
$k^2 + l^2$ when $A_0 \ge 0$, $\xi_{\mathrm{chaos}} \neq 0$, and $S_{\mathrm{map}}(k, l) \le M$. -/
theorem chaoticModeAmplitude_gaussian_decay {A₀ ξ_chaos M : ℝ} {S_map : ℕ → ℕ → ℝ}
    (hA₀ : 0 ≤ A₀) (hξ : ξ_chaos ≠ 0) (hS : ∀ k l, S_map k l ≤ M) (k l : ℕ) :
    0 ≤ chaoticModeAmplitude A₀ ξ_chaos S_map k l ∧
      chaoticModeAmplitude A₀ ξ_chaos S_map k l ≤
        A₀ * Real.sqrt M * Real.exp (-(((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / ξ_chaos ^ 2)) ∧
      (∀ k' l' : ℕ, k ^ 2 + l ^ 2 ≤ k' ^ 2 + l' ^ 2 → S_map k' l' ≤ S_map k l →
        chaoticModeAmplitude A₀ ξ_chaos S_map k' l' ≤
          chaoticModeAmplitude A₀ ξ_chaos S_map k l) := by
  refine ⟨by rw [chaoticModeAmplitude_apply]; positivity, ?_, fun k' l' hkl hSkl ↦ ?_⟩
  · rw [chaoticModeAmplitude_apply, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hS k l)) hA₀) (Real.exp_nonneg _)
  · rw [chaoticModeAmplitude_apply, chaoticModeAmplitude_apply]
    have hcast : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 ≤ (k' : ℝ) ^ 2 + (l' : ℝ) ^ 2 := by exact_mod_cast hkl
    have hexp := Real.exp_le_exp.mpr
      (neg_le_neg (div_le_div_of_nonneg_right hcast (sq_pos_of_ne_zero hξ).le))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hA₀) (Real.sqrt_le_sqrt hSkl)
      (Real.sqrt_nonneg _) (by positivity)

/-- Uniform height perturbation bound for orbit-generated surfaces with Gaussian-damped mode
amplitudes `chaoticModeAmplitude A₀ ξ_chaos S_map`. -/
theorem abs_chaoticSurfaceHeight2DFromOrbit_modeAmplitude_sub_le {α : Type*}
    {A₀ ξ_chaos M : ℝ} {S_map : ℕ → ℕ → ℝ} (hA₀ : 0 ≤ A₀) (hξ : ξ_chaos ≠ 0)
    (hS : ∀ k l, S_map k l ≤ M) (h₀ ε L_x L_y : ℝ) (N : ℕ)
    (F G : ℝ → ℝ → α → ℝ) (μ : α) (p₀ : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    |chaoticSurfaceHeight2DFromOrbit h₀ ε L_x L_y N
        (chaoticModeAmplitude A₀ ξ_chaos S_map) F G μ p₀ x - h₀| ≤
      |ε| * (A₀ * Real.sqrt M) * ∑ k ∈ Finset.range (N + 1),
        ∑ l ∈ Finset.range (N + 1),
          Real.exp (-(((k : ℝ) ^ 2 + (l : ℝ) ^ 2) / ξ_chaos ^ 2)) := by
  refine (abs_chaoticSurfaceHeight2DFromOrbit_sub_le h₀ ε L_x L_y N _ F G μ p₀ x).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  obtain ⟨hnn, hle, _⟩ := chaoticModeAmplitude_gaussian_decay hA₀ hξ hS k l
  rwa [abs_of_nonneg hnn]

end GeometricWaveDualityAndSurfaces

end Papers.arxiv_2506_16847
end
