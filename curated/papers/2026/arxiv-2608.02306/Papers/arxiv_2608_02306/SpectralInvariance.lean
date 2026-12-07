module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roua Rouatbi, Juan-Esteban Suarez Cardona,
   Ivo F. Sbalzarini, "The Push-Forward Transform for Continuous and Robust Comparison of
   Dynamic Shapes", arXiv:2608.02306 (v1), https://arxiv.org/abs/2608.02306. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2608_02306.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Sphere.LinearIsometry

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Spectral Push-Forward Transform and $O(d)$ Invariance

Formalizes the spectral push-forward transform in dimensions $d = 2, 3$, planar rotational-symmetry
harmonic vanishing, and $O(d)$ invariance (`arXiv:2608.02306v1`).

## Main declarations
* `orthogonallyTransformedField`, `matrixTransformedField`, `radialFourierCoeff`,
  `normalizedFourierDescriptor`, `dcRemovedFourierDescriptor`, `HasRotationalSymmetry2D`,
  `radialFourierCoeff_eq_zero_of_hasRotationalSymmetry2D`, `radialSphericalHarmonicCoeff`,
  `sphericalSpectralEnergy`, `sphericalHarmonicDescriptor`, `spectralPushForwardTransform`,
  `sphericalHarmonicRepMatrix`, `sphericalHarmonicRepMatrix_mem_unitaryGroup`,
  `spectralPushForwardTransform_orthogonallyTransformedField`.

## Source correspondence
* Section 3.2 (`main.tex:232-329`), Section 5.1 (`main.tex:628-663`),
  and Appendix B (`main.tex:887-959`).

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2608_02306
open Filter InnerProductSpace MeasureTheory Metric Real Set SphericalHarmonic Topology
open scoped Matrix
local notation "S2" => Metric.sphere (0 : Euc 3) 1
/-! ### Orthogonal transformations on reference scalar fields (`main.tex:305-310`) -/
/-- Orthogonally transformed reference field $f_{S_{\mathbb{K}}^*}(x) := f_{S^*}(\mathbb{K}x)$. -/
def orthogonallyTransformedField {d : ℕ} (K : Euc d ≃ₗᵢ[ℝ] Euc d) (f : Euc d → ℝ) : Euc d → ℝ :=
  fun x ↦ f (K x)
theorem orthogonallyTransformedField_def {d : ℕ} (K : Euc d ≃ₗᵢ[ℝ] Euc d) (f : Euc d → ℝ) :
    orthogonallyTransformedField K f = fun x ↦ f (K x) := by rfl
@[simp, grind =] theorem orthogonallyTransformedField_apply {d : ℕ} (K : Euc d ≃ₗᵢ[ℝ] Euc d)
    (f : Euc d → ℝ) (x : Euc d) : orthogonallyTransformedField K f x = f (K x) := by rfl
@[simp] theorem orthogonallyTransformedField_refl {d : ℕ} (f : Euc d → ℝ) :
    orthogonallyTransformedField (LinearIsometryEquiv.refl ℝ (Euc d)) f = f := by rfl
/-- Orthogonal precomposition commutes with `pushForwardTransform` via $\Psi \circ \mathbb{K}$. -/
theorem orthogonallyTransformedField_pushForwardTransform {d : ℕ} {Y : Type*}
    (K : Euc d ≃ₗᵢ[ℝ] Euc d) (Ψ : Euc d → Y) (fS : Y → ℝ) :
    orthogonallyTransformedField K (pushForwardTransform Ψ fS) =
      pushForwardTransform (Ψ ∘ K) fS := by ext x; simp
/-- Matrix-group action of $M \in O(d)$ (`Matrix.orthogonalGroup (Fin d) ℝ`) on $f_{S^*}$. -/
noncomputable def matrixTransformedField {d : ℕ} (M : Matrix.orthogonalGroup (Fin d) ℝ)
    (f : Euc d → ℝ) : Euc d → ℝ :=
  orthogonallyTransformedField (Matrix.UnitaryGroup.toLinearIsometryEquiv M) f
theorem matrixTransformedField_def {d : ℕ} (M : Matrix.orthogonalGroup (Fin d) ℝ) (f : Euc d → ℝ) :
    matrixTransformedField M f =
      orthogonallyTransformedField (Matrix.UnitaryGroup.toLinearIsometryEquiv M) f := by rfl
@[simp, grind =] theorem matrixTransformedField_apply {d : ℕ}
    (M : Matrix.orthogonalGroup (Fin d) ℝ) (f : Euc d → ℝ) (x : Euc d) :
    matrixTransformedField M f x =
      f (WithLp.toLp 2 ((M : Matrix (Fin d) (Fin d) ℝ) *ᵥ x.ofLp)) := by
  simp [matrixTransformedField_def, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
/-- Continuity on $\overline{B_r}$ is preserved under orthogonal precomposition. -/
theorem continuousOn_orthogonallyTransformedField {d : ℕ} (K : Euc d ≃ₗᵢ[ℝ] Euc d) {f : Euc d → ℝ}
    (hf : ContinuousOn f (refClosedBall d)) :
    ContinuousOn (orthogonallyTransformedField K f) (refClosedBall d) :=
  hf.comp K.continuous.continuousOn fun x hx ↦ by
    rw [mem_refClosedBall_iff, K.norm_map]; exact mem_refClosedBall_iff.mp hx
/-! ### 2D Fourier representation and rotational symmetry (`main.tex:240-274`, `628-663`) -/
/-- Radial angular Fourier coefficient $c_k(r) := \frac{1}{2\pi} \int_0^{2\pi} f(r, \theta)\,
e^{-i k \theta}\, \mathrm{d}\theta$. -/
noncomputable def radialFourierCoeff (f : Euc 2 → ℝ) (r : ℝ) (k : ℤ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (f (r • circleParam θ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))
theorem radialFourierCoeff_def (f : Euc 2 → ℝ) (r : ℝ) (k : ℤ) :
    radialFourierCoeff f r k = (1 / (2 * (Real.pi : ℂ))) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (f (r • circleParam θ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) := by rfl
/-- Truncated Fourier coefficient vector $c(r) = (c_k(r))_{0 \le k < N_F} \in \mathbb{C}^{N_F}$. -/
noncomputable def truncatedFourierCoeffs (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) : Fin NF → ℂ :=
  fun k ↦ radialFourierCoeff f r (k : ℤ)
theorem truncatedFourierCoeffs_def (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) :
    truncatedFourierCoeffs f NF r = fun k : Fin NF ↦ radialFourierCoeff f r (k : ℤ) := by rfl
@[simp, grind =] theorem truncatedFourierCoeffs_apply (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ)
    (k : Fin NF) : truncatedFourierCoeffs f NF r k = radialFourierCoeff f r (k : ℤ) := by rfl
/-- Normalization sum $\sum_{k=0}^{N_F - 1} |c_k(r)|$ of truncated 2D Fourier magnitudes. -/
noncomputable def fourierMagnitudeSum (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) : ℝ :=
  ∑ k : Fin NF, ‖radialFourierCoeff f r (k : ℤ)‖
theorem fourierMagnitudeSum_def (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) :
    fourierMagnitudeSum f NF r = ∑ k : Fin NF, ‖radialFourierCoeff f r (k : ℤ)‖ := by rfl
/-- Nonnegativity of `fourierMagnitudeSum`. -/
theorem fourierMagnitudeSum_nonneg (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) :
    0 ≤ fourierMagnitudeSum f NF r := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
/-- Normalized 2D Fourier descriptor $\mathbf{c}^F_{S^*}(r) \in \mathbb{R}^{N_F}$. -/
noncomputable def normalizedFourierDescriptor (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) : Euc NF :=
  WithLp.toLp 2 fun k : Fin NF ↦ ‖radialFourierCoeff f r (k : ℤ)‖ / fourierMagnitudeSum f NF r
theorem normalizedFourierDescriptor_def (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) :
    normalizedFourierDescriptor f NF r = WithLp.toLp 2 fun k : Fin NF ↦
      ‖radialFourierCoeff f r (k : ℤ)‖ / fourierMagnitudeSum f NF r := by rfl
@[simp, grind =] theorem normalizedFourierDescriptor_apply (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ)
    (k : Fin NF) : normalizedFourierDescriptor f NF r k =
      ‖radialFourierCoeff f r (k : ℤ)‖ / fourierMagnitudeSum f NF r := by rfl
/-- Nonnegativity of `normalizedFourierDescriptor` coordinates when `0 < fourierMagnitudeSum`. -/
theorem normalizedFourierDescriptor_nonneg {f : Euc 2 → ℝ} {NF : ℕ} {r : ℝ}
    (hsum : 0 < fourierMagnitudeSum f NF r) (k : Fin NF) :
    0 ≤ normalizedFourierDescriptor f NF r k := div_nonneg (norm_nonneg _) hsum.le
/-- Coordinates of `normalizedFourierDescriptor` sum to `1` when `0 < fourierMagnitudeSum`. -/
theorem sum_normalizedFourierDescriptor_eq_one {f : Euc 2 → ℝ} {NF : ℕ} {r : ℝ}
    (hsum : 0 < fourierMagnitudeSum f NF r) :
    ∑ k : Fin NF, normalizedFourierDescriptor f NF r k = 1 := by
  simp_rw [normalizedFourierDescriptor_apply, ← Finset.sum_div, ← fourierMagnitudeSum_def]
  exact div_self hsum.ne'
/-- DC-excluded 2D Fourier descriptor retaining modes $k = 1, \ldots, N_F - 1$. -/
noncomputable def dcRemovedFourierDescriptor (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) : Euc (NF - 1) :=
  WithLp.toLp 2 fun k : Fin (NF - 1) ↦ normalizedFourierDescriptor f NF r ⟨k.1 + 1, by omega⟩
theorem dcRemovedFourierDescriptor_def (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) :
    dcRemovedFourierDescriptor f NF r = WithLp.toLp 2 fun k : Fin (NF - 1) ↦
      normalizedFourierDescriptor f NF r ⟨k.1 + 1, by omega⟩ := by rfl
@[simp, grind =] theorem dcRemovedFourierDescriptor_apply (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ)
    (k : Fin (NF - 1)) : dcRemovedFourierDescriptor f NF r k =
      normalizedFourierDescriptor f NF r ⟨k.1 + 1, by omega⟩ := by rfl
/-- $m$-fold planar rotational symmetry $f(r, \theta + 2\pi / m) = f(r, \theta)$ with $m > 0$. -/
def HasRotationalSymmetry2D (m : ℕ) (f : Euc 2 → ℝ) (r : ℝ) : Prop :=
  0 < m ∧ ∀ θ : ℝ, f (r • circleParam (θ + 2 * Real.pi / m)) = f (r • circleParam θ)
theorem hasRotationalSymmetry2D_def (m : ℕ) (f : Euc 2 → ℝ) (r : ℝ) :
    HasRotationalSymmetry2D m f r =
      (0 < m ∧ ∀ θ : ℝ, f (r • circleParam (θ + 2 * Real.pi / m)) = f (r • circleParam θ)) := by rfl
@[simp, grind =] theorem hasRotationalSymmetry2D_iff {m : ℕ} {f : Euc 2 → ℝ} {r : ℝ} :
    HasRotationalSymmetry2D m f r ↔
      0 < m ∧ ∀ θ : ℝ, f (r • circleParam (θ + 2 * Real.pi / m)) = f (r • circleParam θ) := by rfl
private lemma fourierIntegrand_periodic (f : Euc 2 → ℝ) (r : ℝ) (k : ℤ) :
    Function.Periodic (fun θ : ℝ ↦ (f (r • circleParam θ) : ℂ) *
      Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) (2 * Real.pi) := fun θ ↦ by
  dsimp only; have hc : circleParam (θ + 2 * Real.pi) = circleParam θ := by
    ext i; fin_cases i <;> simp [circleParam_def, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [hc, Complex.ofReal_add, show -Complex.I * (k : ℂ) * ((θ : ℂ) + ↑(2 * Real.pi)) =
    -Complex.I * (k : ℂ) * (θ : ℂ) + (-k : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma integral_fourier_add_angle (f : Euc 2 → ℝ) (r α : ℝ) (k : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (f (r • circleParam (θ + α)) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) * radialFourierCoeff f r k := by
  let g (u : ℝ) : ℂ := (f (r • circleParam u) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))
  have hrew : (fun θ : ℝ ↦ (f (r • circleParam (θ + α)) : ℂ) *
      Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
      fun θ ↦ Complex.exp (Complex.I * (k : ℂ) * (α : ℂ)) * g (θ + α) := by
    ext θ; simp only [g, Complex.ofReal_add]; rw [show -Complex.I * (k : ℂ) * (θ : ℂ) =
      Complex.I * (k : ℂ) * (α : ℂ) + (-Complex.I * (k : ℂ) * ((θ : ℂ) + (α : ℂ))) by ring,
      Complex.exp_add]; ring
  have hper : ∫ u in (0 + α)..(2 * Real.pi + α), g u = ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
    simpa [g, zero_add, add_comm] using
      (fourierIntegrand_periodic f r k).intervalIntegral_add_eq α 0
  rw [radialFourierCoeff_def, hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right, hper]; dsimp [g]; ring
/-- Under $m$-fold planar rotational symmetry, $c_k(r) = 0$ whenever $m \nmid k$. -/
theorem radialFourierCoeff_eq_zero_of_hasRotationalSymmetry2D {m : ℕ} {f : Euc 2 → ℝ} {r : ℝ}
    (hsym : HasRotationalSymmetry2D m f r) {k : ℤ} (hndvd : ¬ ((m : ℤ) ∣ k)) :
    radialFourierCoeff f r k = 0 := by
  rcases hsym with ⟨hm, hrot⟩
  have hshift := integral_fourier_add_angle f r (2 * Real.pi / m) k
  simp_rw [hrot, ← radialFourierCoeff_def] at hshift
  have hexp_ne : Complex.exp (Complex.I * (k : ℂ) * ↑(2 * Real.pi / (m : ℝ))) ≠ 1 := fun heq ↦
    hndvd <| by
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
      have h1 : Complex.I * (k : ℂ) * (2 * (Real.pi : ℂ) / (m : ℂ)) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by simpa using hn
      field_simp [Nat.cast_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
        Complex.I_ne_zero] at h1
      exact ⟨n, by exact_mod_cast (by push_cast; linear_combination h1 : (k : ℂ) = (m : ℤ) * n)⟩
  exact (mul_eq_zero.mp (by linear_combination -hshift :
    (Complex.exp (Complex.I * (k : ℂ) * ↑(2 * Real.pi / (m : ℝ))) - 1) * _ = 0)).resolve_left
    (sub_ne_zero.mpr hexp_ne)
/-- Non-multiple modes of `normalizedFourierDescriptor` vanish under $m$-fold planar symmetry. -/
theorem normalizedFourierDescriptor_eq_zero_of_hasRotationalSymmetry2D {m NF : ℕ} {f : Euc 2 → ℝ}
    {r : ℝ} (hsym : HasRotationalSymmetry2D m f r) {k : Fin NF} (hndvd : ¬ (m ∣ k.1)) :
    normalizedFourierDescriptor f NF r k = 0 := by
  have hndvdZ : ¬ ((m : ℤ) ∣ (k.1 : ℤ)) := by simpa [Int.natCast_dvd_natCast] using hndvd
  rw [normalizedFourierDescriptor_apply,
    radialFourierCoeff_eq_zero_of_hasRotationalSymmetry2D hsym hndvdZ, norm_zero, zero_div]
/-- Non-multiple modes of `dcRemovedFourierDescriptor` vanish under $m$-fold planar symmetry. -/
theorem dcRemovedFourierDescriptor_eq_zero_of_hasRotationalSymmetry2D {m NF : ℕ} {f : Euc 2 → ℝ}
    {r : ℝ} (hsym : HasRotationalSymmetry2D m f r) {k : Fin (NF - 1)} (hndvd : ¬ (m ∣ k.1 + 1)) :
    dcRemovedFourierDescriptor f NF r k = 0 :=
  normalizedFourierDescriptor_eq_zero_of_hasRotationalSymmetry2D hsym hndvd
/-! ### 3D spherical harmonics representation & unified spectral PF-T (`main.tex:276-296`) -/
/-- Radial spherical harmonic expansion coefficient $c_{\ell,m}(r)$ on $\mathbb{S}^2$. -/
noncomputable def radialSphericalHarmonicCoeff (f : Euc 3 → ℝ) (r : ℝ) (ℓ : ℕ) (m : ℤ) : ℂ :=
  ∫ ω : S2, (f (r • (ω : Euc 3)) : ℂ) * star (sphereHarmonic3D ℓ m ω) ∂volume.toSphere
theorem radialSphericalHarmonicCoeff_def (f : Euc 3 → ℝ) (r : ℝ) (ℓ : ℕ) (m : ℤ) :
    radialSphericalHarmonicCoeff f r ℓ m = ∫ ω : S2,
      (f (r • (ω : Euc 3)) : ℂ) * star (sphereHarmonic3D ℓ m ω) ∂volume.toSphere := by rfl
private lemma integrable_of_continuous_on_sphere3D {F : Type*} [NormedAddCommGroup F]
    {g : S2 → F} (hg : Continuous g) : Integrable g (volume : Measure (Euc 3)).toSphere := by
  have : IsFiniteMeasure ((volume : Measure (Euc 3)).toSphere) :=
    ⟨by rw [toSphere_volume_fin_three_univ]; exact ENNReal.ofReal_lt_top⟩
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
private lemma integrable_and_integral_sphere3D_sum {ι : Type*} (s : Finset ι) (f : ι → S2 → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Integrable (fun ω : S2 ↦ ∑ i ∈ s, f i ω) volume.toSphere ∧
      ∫ ω : S2, (∑ i ∈ s, f i ω) ∂volume.toSphere = ∑ i ∈ s, ∫ ω : S2, f i ω ∂volume.toSphere := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := integrable_of_continuous_on_sphere3D (hf a (Finset.mem_insert_self a s))
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
private lemma integral_sphere3D_sum {ι : Type*} {s : Finset ι} {f : ι → S2 → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ ω : S2, (∑ i ∈ s, f i ω) ∂volume.toSphere = ∑ i ∈ s, ∫ ω : S2, f i ω ∂volume.toSphere :=
  (integrable_and_integral_sphere3D_sum s f hf).2
private lemma continuous_sphere_slice {f : Euc 3 → ℝ}
    (hf : ContinuousOn f (refClosedBall 3)) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    Continuous (fun ω : S2 ↦ (f (r • (ω : Euc 3)) : ℂ)) :=
  Complex.continuous_ofReal.comp <| hf.comp_continuous (by fun_prop) fun ω ↦ by
    rw [mem_refClosedBall_iff, norm_smul, Real.norm_of_nonneg hr.1,
      mem_sphere_zero_iff_norm.mp ω.2, mul_one]; exact hr.2
/-- Spherical-coordinate integral formula for `radialSphericalHarmonicCoeff` on $r \in [0, 1]$. -/
theorem radialSphericalHarmonicCoeff_eq_spherical_integral {f : Euc 3 → ℝ}
    (hf : ContinuousOn f (refClosedBall 3)) {r : ℝ} (hr : r ∈ Set.Icc 0 1) (ℓ : ℕ) (m : ℤ) :
    radialSphericalHarmonicCoeff f r ℓ m = ∫ θ in (0 : ℝ)..Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (f (polarPoint3D r θ φ) : ℂ) *
        star (sphericalHarmonic ℓ m φ θ)) * (Real.sin θ : ℂ) := by
  have hslice := continuous_sphere_slice hf hr
  rw [radialSphericalHarmonicCoeff_def,
    integral_unitSphere3D (integrable_of_continuous_on_sphere3D (by fun_prop))]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hθ' : θ ∈ Set.Icc (0 : ℝ) Real.pi := by rwa [Set.uIcc_of_le Real.pi_pos.le] at hθ
  congr 1; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [← polarPoint3D_eq_smul_colatSpherePoint, sphereHarmonic3D_colatSpherePoint ℓ m hθ' φ]
/-- Degree-$\ell$ spectral energy $E_\ell(r) := \sum_{m=-\ell}^{\ell} |c_{\ell,m}(r)|^2$. -/
noncomputable def sphericalSpectralEnergy (f : Euc 3 → ℝ) (r : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖radialSphericalHarmonicCoeff f r ℓ m‖ ^ 2
theorem sphericalSpectralEnergy_def (f : Euc 3 → ℝ) (r : ℝ) (ℓ : ℕ) :
    sphericalSpectralEnergy f r ℓ =
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖radialSphericalHarmonicCoeff f r ℓ m‖ ^ 2 := by rfl
/-- Nonnegativity of `sphericalSpectralEnergy`. -/
theorem sphericalSpectralEnergy_nonneg (f : Euc 3 → ℝ) (r : ℝ) (ℓ : ℕ) :
    0 ≤ sphericalSpectralEnergy f r ℓ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- 3D spherical harmonic descriptor $\mathbf{c}^H_{S^*}(r) \in \mathbb{R}^{L+1}$. -/
noncomputable def sphericalHarmonicDescriptor (f : Euc 3 → ℝ) (L : ℕ) (r : ℝ) : Euc (L + 1) :=
  WithLp.toLp 2 fun ℓ : Fin (L + 1) ↦ sphericalSpectralEnergy f r ℓ.1
theorem sphericalHarmonicDescriptor_def (f : Euc 3 → ℝ) (L : ℕ) (r : ℝ) :
    sphericalHarmonicDescriptor f L r =
      WithLp.toLp 2 fun ℓ : Fin (L + 1) ↦ sphericalSpectralEnergy f r ℓ.1 := by rfl
@[simp, grind =] theorem sphericalHarmonicDescriptor_apply (f : Euc 3 → ℝ) (L : ℕ) (r : ℝ)
    (ℓ : Fin (L + 1)) :
    sphericalHarmonicDescriptor f L r ℓ = sphericalSpectralEnergy f r ℓ.1 := by rfl
/-- Dimension of the spectral push-forward descriptor (`NF` for $d = 2$, `L + 1` for $d = 3$). -/
@[expose] def spectralDescriptorDim (d param : ℕ) : ℕ :=
  match d with | 2 => param | 3 => param + 1 | _ => 0
@[simp] theorem spectralDescriptorDim_two (NF : ℕ) : spectralDescriptorDim 2 NF = NF := by rfl
@[simp] theorem spectralDescriptorDim_three (L : ℕ) : spectralDescriptorDim 3 L = L + 1 := by rfl
/-- Unified spectral push-forward transform for $d = 2$ and $d = 3$. -/
noncomputable def spectralPushForwardTransform {d : ℕ} (f : Euc d → ℝ) (param : ℕ) (r : ℝ) :
    Euc (spectralDescriptorDim d param) := match d, f with
  | 2, f2 => normalizedFourierDescriptor f2 param r
  | 3, f3 => sphericalHarmonicDescriptor f3 param r
  | 0, _ => 0 | 1, _ => 0 | _ + 4, _ => 0
@[simp] theorem spectralPushForwardTransform_two (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) :
    spectralPushForwardTransform f NF r = normalizedFourierDescriptor f NF r := by rfl
@[simp] theorem spectralPushForwardTransform_three (f : Euc 3 → ℝ) (L : ℕ) (r : ℝ) :
    spectralPushForwardTransform f L r = sphericalHarmonicDescriptor f L r := by rfl
/-! ### Appendix B (`d = 2`): Planar $O(2)$ action and Fourier descriptor invariance -/
private lemma exists_int_sign_angle_of_orthogonal2D (K : Euc 2 ≃ₗᵢ[ℝ] Euc 2) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ α : ℝ, ∀ θ : ℝ,
      K (circleParam θ) = circleParam ((σ : ℝ) * θ + α) := by
  set e₀ : Euc 2 := circleParam 0; set e₁ : Euc 2 := circleParam (Real.pi / 2)
  set u : Euc 2 := K e₀; set v : Euc 2 := K e₁
  have hsq (w : Euc 2) (hw : ‖w‖ = 1) : (K w) 0 ^ 2 + (K w) 1 ^ 2 = 1 := by
    have h1 : ‖K w‖ ^ 2 = 1 := by rw [K.norm_map, hw, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1; simpa using h1
  have hu_sq := hsq e₀ (norm_circleParam 0); have hv_sq := hsq e₁ (norm_circleParam _)
  have huv_orth : u 0 * v 0 + u 1 * v 1 = 0 := by
    have h0 : ⟪u, v⟫_ℝ = 0 := by
      rw [K.inner_map_map]; simp [e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two, circleParam_def]
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using h0
  set z : ℂ := ⟨u 0, u 1⟩; have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]; simpa [sq] using congrArg Real.sqrt hu_sq
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_norm
  set α : ℝ := z.arg
  have hcos : Real.cos α = u 0 := by simpa [α, z, hz_norm] using Complex.cos_arg hz_ne
  have hsin : Real.sin α = u 1 := by simpa [α, z, hz_norm] using Complex.sin_arg z
  have hlin : Real.cos α * v 0 + Real.sin α * v 1 = 0 := by rwa [hcos, hsin]
  set s : ℝ := -Real.sin α * v 0 + Real.cos α * v 1
  have hs_sq : s ^ 2 = 1 := by
    calc s ^ 2 = (Real.cos α * v 0 + Real.sin α * v 1) ^ 2 + s ^ 2 := by rw [hlin]; ring
      _ = (Real.cos α ^ 2 + Real.sin α ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by dsimp [s]; ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, hv_sq, mul_one]
  have hcs := Real.cos_sq_add_sin_sq α
  have hv0 : v 0 = -s * Real.sin α := by dsimp [s]; linear_combination Real.cos α * hlin - v 0 * hcs
  have hv1 : v 1 = s * Real.cos α := by dsimp [s]; linear_combination Real.sin α * hlin - v 1 * hcs
  have hdecomp (θ : ℝ) : K (circleParam θ) = Real.cos θ • u + Real.sin θ • v := by
    have hc : circleParam θ = Real.cos θ • e₀ + Real.sin θ • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁, circleParam_def]
    rw [hc, map_add, map_smul, map_smul]
  rcases sq_eq_one_iff.mp hs_sq with hs | hs
  · refine ⟨1, Or.inl rfl, α, fun θ ↦ ?_⟩; rw [hdecomp θ]; ext i; fin_cases i <;>
      simp [circleParam_def, Real.cos_add, Real.sin_add, hcos, hsin, hv0, hv1, hs] <;> ring
  · refine ⟨-1, Or.inr rfl, α, fun θ ↦ ?_⟩; rw [hdecomp θ]; ext i; fin_cases i <;>
      simp [circleParam_def, Real.cos_add, Real.sin_add, hcos, hsin, hv0, hv1, hs]; ring
/-- Every $\mathbb{K} \in O(2)$ acts on `circleParam` as $\theta \mapsto \sigma \theta + \alpha$
with $\sigma \in \{1, -1\}$. -/
theorem exists_sign_angle_of_orthogonal2D (K : Euc 2 ≃ₗᵢ[ℝ] Euc 2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ α : ℝ, ∀ θ : ℝ,
      K (circleParam θ) = circleParam (σ * θ + α) := by
  obtain ⟨σ, hσ, α, hα⟩ := exists_int_sign_angle_of_orthogonal2D K
  exact ⟨(σ : ℝ), by rcases hσ with rfl | rfl <;> simp, α, hα⟩
/-- Fourier phase-shift formula under $\theta \mapsto \sigma \theta + \alpha$ ($\sigma = \pm 1$). -/
theorem radialFourierCoeff_orthogonallyTransformedField_of_angle {K : Euc 2 ≃ₗᵢ[ℝ] Euc 2} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) {α : ℝ}
    (hK : ∀ θ : ℝ, K (circleParam θ) = circleParam ((σ : ℝ) * θ + α))
    (f : Euc 2 → ℝ) (r : ℝ) (k : ℤ) :
    radialFourierCoeff (orthogonallyTransformedField K f) r k =
      Complex.exp (Complex.I * ((σ * k : ℤ) : ℂ) * (α : ℂ)) * radialFourierCoeff f r (σ * k) := by
  rcases hσ with rfl | rfl
  · simp only [Int.cast_one, one_mul] at hK ⊢
    simp_rw [radialFourierCoeff_def, orthogonallyTransformedField_apply, map_smul, hK,
      ← radialFourierCoeff_def]; exact integral_fourier_add_angle f r α k
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hK ⊢
    let g (u : ℝ) : ℂ :=
      (f (r • circleParam u) : ℂ) * Complex.exp (-Complex.I * ((-k : ℤ) : ℂ) * (u : ℂ))
    rw [radialFourierCoeff_def, radialFourierCoeff_def]
    have hrew : (fun θ : ℝ ↦ (orthogonallyTransformedField K f (r • circleParam θ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))) =
        fun θ ↦ Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (α : ℂ)) * g (α - θ) := by
      ext θ; simp only [g, orthogonallyTransformedField_apply, map_smul, hK θ,
        show -θ + α = α - θ by ring, Complex.ofReal_sub, Int.cast_neg]
      rw [show -Complex.I * (k : ℂ) * (θ : ℂ) = Complex.I * -(k : ℂ) * (α : ℂ) +
        (-Complex.I * -(k : ℂ) * ((α : ℂ) - (θ : ℂ))) by ring, Complex.exp_add]; ring
    have hper : ∫ u in (α - 2 * Real.pi)..(α - 0), g u = ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
      simpa [g, sub_eq_add_neg, zero_add] using
        (fourierIntegrand_periodic f r (-k)).intervalIntegral_add_eq (α - 2 * Real.pi) 0
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left, hper]
    dsimp [g]; push_cast; ring
/-- Unit-modulus phase identity $c_k^{\mathbb{K}}(r) = e^{i\beta} c_{\sigma k}(r)$ on $O(2)$. -/
theorem exists_phase_radialFourierCoeff_orthogonallyTransformedField (K : Euc 2 ≃ₗᵢ[ℝ] Euc 2) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ (f : Euc 2 → ℝ) (r : ℝ) (k : ℤ),
      ∃ β : ℝ, radialFourierCoeff (orthogonallyTransformedField K f) r k =
        Complex.exp (Complex.I * (β : ℂ)) * radialFourierCoeff f r (σ * k) := by
  obtain ⟨σ, hσ, α, hα⟩ := exists_int_sign_angle_of_orthogonal2D K
  refine ⟨σ, hσ, fun f r k ↦ ⟨(σ * k : ℤ) * α, ?_⟩⟩
  rw [radialFourierCoeff_orthogonallyTransformedField_of_angle hσ hα f r k]; push_cast; ring_nf
private lemma star_integral_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℂ) :
    star (∫ x, g x ∂μ) = ∫ x, star (g x) ∂μ :=
  (LinearIsometry.integral_comp_comm Complex.conjLIE.toLinearIsometry g (μ := μ)).symm
private lemma star_intervalIntegral_eq (a b : ℝ) (g : ℝ → ℂ) :
    star (∫ θ in a..b, g θ) = ∫ θ in a..b, star (g θ) :=
  (LinearIsometry.intervalIntegral_comp_comm Complex.conjLIE.toLinearIsometry g).symm
/-- Conjugation symmetry $c_{-k}(r) = \overline{c_k(r)}$ for real-valued planar fields. -/
theorem radialFourierCoeff_neg (f : Euc 2 → ℝ) (r : ℝ) (k : ℤ) :
    radialFourierCoeff f r (-k) = star (radialFourierCoeff f r k) := by
  rw [radialFourierCoeff_def, radialFourierCoeff_def, star_mul', star_intervalIntegral_eq,
    show star (1 / (2 * (Real.pi : ℂ))) = 1 / (2 * (Real.pi : ℂ)) by simp]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
  simp only [Int.cast_neg, map_mul, map_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal]; ring
/-- Norm invariance $|c_k^{\mathbb{K}}(r)| = |c_k(r)|$ under $\mathbb{K} \in O(2)$. -/
theorem norm_radialFourierCoeff_orthogonallyTransformedField (K : Euc 2 ≃ₗᵢ[ℝ] Euc 2)
    (f : Euc 2 → ℝ) (r : ℝ) (k : ℤ) :
    ‖radialFourierCoeff (orthogonallyTransformedField K f) r k‖ = ‖radialFourierCoeff f r k‖ := by
  obtain ⟨σ, hσ, hphase⟩ := exists_phase_radialFourierCoeff_orthogonallyTransformedField K
  obtain ⟨β, hβ⟩ := hphase f r k
  rw [hβ, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  rcases hσ with rfl | rfl <;> simp [radialFourierCoeff_neg]
@[simp] theorem fourierMagnitudeSum_orthogonallyTransformedField (K : Euc 2 ≃ₗᵢ[ℝ] Euc 2)
    (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) :
    fourierMagnitudeSum (orthogonallyTransformedField K f) NF r = fourierMagnitudeSum f NF r := by
  simp_rw [fourierMagnitudeSum_def, norm_radialFourierCoeff_orthogonallyTransformedField]
/-- Invariance of `normalizedFourierDescriptor` under planar rotations and reflections $O(2)$. -/
@[simp] theorem normalizedFourierDescriptor_orthogonallyTransformedField (K : Euc 2 ≃ₗᵢ[ℝ] Euc 2)
    (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) :
    normalizedFourierDescriptor (orthogonallyTransformedField K f) NF r =
      normalizedFourierDescriptor f NF r := by
  ext k; simp [norm_radialFourierCoeff_orthogonallyTransformedField]
@[simp] theorem dcRemovedFourierDescriptor_orthogonallyTransformedField (K : Euc 2 ≃ₗᵢ[ℝ] Euc 2)
    (f : Euc 2 → ℝ) (NF : ℕ) (r : ℝ) :
    dcRemovedFourierDescriptor (orthogonallyTransformedField K f) NF r =
      dcRemovedFourierDescriptor f NF r := by ext k; simp
/-! ### Appendix B (`d = 3`): Unitary $O(3)$ representation on degree-$\ell$ spherical harmonics -/
/-- Index type $\{-\ell, \ldots, \ell\}$ of magnetic quantum numbers for degree $\ell$. -/
abbrev HarmonicOrder (ℓ : ℕ) : Type := ↥(Finset.Icc (-(ℓ : ℤ)) ℓ)
/-- Cardinality $2\ell + 1$ of `HarmonicOrder ℓ`. -/
theorem card_harmonicOrder (ℓ : ℕ) : Fintype.card (HarmonicOrder ℓ) = 2 * ℓ + 1 := by
  rw [Fintype.card_coe, Int.card_Icc]; omega
private lemma nonempty_harmonicOrder (ℓ : ℕ) : Nonempty (HarmonicOrder ℓ) :=
  ⟨⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
private lemma abs_le_of_mem_harmonicOrder {ℓ : ℕ} (m : HarmonicOrder ℓ) : |m.1| ≤ (ℓ : ℤ) :=
  abs_le.mpr (Finset.mem_Icc.mp m.2)
/-- $L^2(\mathbb{S}^2)$ orthonormality of `sphereHarmonic3D` for $|m_1|, |m_2| \le \ell$. -/
theorem integral_sphereHarmonic3D_mul_star {ℓ : ℕ} {m₁ m₂ : ℤ} (hm₁ : |m₁| ≤ (ℓ : ℤ))
    (hm₂ : |m₂| ≤ (ℓ : ℤ)) : ∫ ω : S2,
      sphereHarmonic3D ℓ m₁ ω * star (sphereHarmonic3D ℓ m₂ ω) ∂volume.toSphere =
      if m₁ = m₂ then 1 else 0 := by
  rw [integral_unitSphere3D (integrable_of_continuous_on_sphere3D (by fun_prop))]
  have heq : (∫ θ in (0 : ℝ)..Real.pi, (∫ φ in (0 : ℝ)..(2 * Real.pi),
      sphereHarmonic3D ℓ m₁ (colatSpherePoint θ φ) *
        star (sphereHarmonic3D ℓ m₂ (colatSpherePoint θ φ))) * (Real.sin θ : ℂ)) =
      sphericalInner (sphericalHarmonic ℓ m₁) (sphericalHarmonic ℓ m₂) := by
    rw [sphericalInner_def]; refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have hθ' : θ ∈ Set.Icc (0 : ℝ) Real.pi := by rwa [Set.uIcc_of_le Real.pi_pos.le] at hθ
    congr 1; refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [sphereHarmonic3D_colatSpherePoint ℓ m₁ hθ' φ, sphereHarmonic3D_colatSpherePoint ℓ m₂ hθ' φ]
  rw [heq, sphericalInner_sphericalHarmonic hm₁ hm₂]; simp
/-- Linear independence of $\{Y_\ell^m\}_{m = -\ell}^\ell$ in $C(\mathbb{S}^2, \mathbb{C})$. -/
theorem linearIndependent_sphereHarmonic3D (ℓ : ℕ) :
    LinearIndependent ℂ (fun m : HarmonicOrder ℓ ↦ sphereHarmonic3D ℓ m.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc m₀
  have h0 (ω : S2) : ∑ m : HarmonicOrder ℓ,
      c m * (sphereHarmonic3D ℓ m.1 ω * star (sphereHarmonic3D ℓ m₀.1 ω)) = 0 := by
    have hω := congrArg (fun f : C(S2, ℂ) ↦ f ω) hc
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.zero_apply] at hω
    simpa [Finset.sum_mul, mul_assoc] using congrArg (· * star (sphereHarmonic3D ℓ m₀.1 ω)) hω
  have hint : ∫ ω : S2, (∑ m : HarmonicOrder ℓ, c m * (sphereHarmonic3D ℓ m.1 ω *
      star (sphereHarmonic3D ℓ m₀.1 ω))) ∂volume.toSphere = 0 := by simp_rw [h0, integral_zero]
  rw [integral_sphere3D_sum (fun m _ ↦ by fun_prop)] at hint
  simp_rw [integral_const_mul, integral_sphereHarmonic3D_mul_star (abs_le_of_mem_harmonicOrder _)
    (abs_le_of_mem_harmonicOrder m₀), Subtype.ext_iff.symm] at hint; simpa using hint
/-- Basis family $\{Y_\ell^m\}_{m = -\ell}^\ell$ inside `complexSphericalHarmonicSubmodule3D ℓ`. -/
noncomputable def sphereHarmonicSubmoduleFamily (ℓ : ℕ) (m : HarmonicOrder ℓ) :
    complexSphericalHarmonicSubmodule3D ℓ :=
  ⟨sphereHarmonic3D ℓ m.1, sphereHarmonic3D_mem_complexSphericalHarmonicSubmodule3D ℓ m.1⟩
/-- `{sphereHarmonic3D ℓ m}_{m ∈ HarmonicOrder ℓ}` spans `complexSphericalHarmonicSubmodule3D ℓ`. -/
theorem span_sphereHarmonic3D_eq_top (ℓ : ℕ) :
    Submodule.span ℂ (Set.range (sphereHarmonicSubmoduleFamily ℓ)) = ⊤ := by
  have : Nonempty (HarmonicOrder ℓ) := nonempty_harmonicOrder ℓ
  have hli : LinearIndependent ℂ (sphereHarmonicSubmoduleFamily ℓ) :=
    LinearIndependent.of_comp (complexSphericalHarmonicSubmodule3D ℓ).subtype
      (linearIndependent_sphereHarmonic3D ℓ)
  have hcard : Fintype.card (HarmonicOrder ℓ) =
      Module.finrank ℂ (complexSphericalHarmonicSubmodule3D ℓ) := by
    rw [card_harmonicOrder, finrank_complexSphericalHarmonicSubmodule3D]
  rw [← coe_basisOfLinearIndependentOfCardEqFinrank hli hcard]
  exact (basisOfLinearIndependentOfCardEqFinrank hli hcard).span_eq
/-- Orthonormal expansion of any `g ∈ complexSphericalHarmonicSubmodule3D ℓ`. -/
theorem eq_sum_sphereHarmonic3D_of_mem {ℓ : ℕ} {g : C(S2, ℂ)}
    (hg : g ∈ complexSphericalHarmonicSubmodule3D ℓ) (ω : S2) : g ω = ∑ m : HarmonicOrder ℓ,
      (∫ ξ : S2, g ξ * star (sphereHarmonic3D ℓ m.1 ξ) ∂volume.toSphere) *
        sphereHarmonic3D ℓ m.1 ω := by
  have hmem : (⟨g, hg⟩ : complexSphericalHarmonicSubmodule3D ℓ) ∈
      Submodule.span ℂ (Set.range (sphereHarmonicSubmoduleFamily ℓ)) := by
    rw [span_sphereHarmonic3D_eq_top]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.mp hmem
  have hg_eq (ξ : S2) : g ξ = ∑ m' : HarmonicOrder ℓ, c m' * sphereHarmonic3D ℓ m'.1 ξ := by
    simpa [sphereHarmonicSubmoduleFamily] using
      congrArg (fun u : complexSphericalHarmonicSubmodule3D ℓ ↦ (u : C(S2, ℂ)) ξ) hc.symm
  rw [hg_eq ω]; refine Finset.sum_congr rfl fun m _ ↦ ?_; congr 1
  have hfun (ξ : S2) : g ξ * star (sphereHarmonic3D ℓ m.1 ξ) = ∑ m' : HarmonicOrder ℓ,
      c m' * (sphereHarmonic3D ℓ m'.1 ξ * star (sphereHarmonic3D ℓ m.1 ξ)) := by
    rw [hg_eq ξ, Finset.sum_mul]; simp_rw [mul_assoc]
  simp_rw [hfun]; rw [integral_sphere3D_sum (fun m' _ ↦ by fun_prop)]
  simp_rw [integral_const_mul, integral_sphereHarmonic3D_mul_star (abs_le_of_mem_harmonicOrder _)
    (abs_le_of_mem_harmonicOrder m), Subtype.ext_iff.symm]; simp
private noncomputable def polyLinearSubst3D (A : Matrix (Fin 3) (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval fun i ↦ ∑ j, MvPolynomial.C ((A i j : ℝ) : ℂ) * MvPolynomial.X j
private lemma pderiv_polyLinearSubst3D (A : Matrix (Fin 3) (Fin 3) ℝ)
    (p : MvPolynomial (Fin 3) ℂ) (k : Fin 3) : MvPolynomial.pderiv k (polyLinearSubst3D A p) =
      ∑ i : Fin 3, MvPolynomial.C ((A i k : ℝ) : ℂ) *
        polyLinearSubst3D A (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [polyLinearSubst3D]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p m hp =>
    rw [map_mul, Derivation.leibniz, hp, show MvPolynomial.pderiv k
      (polyLinearSubst3D A (MvPolynomial.X m)) = MvPolynomial.C ((A m k : ℝ) : ℂ) by
      simp [polyLinearSubst3D, MvPolynomial.pderiv_X, Pi.single_apply]]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
      MvPolynomial.pderiv_X, Pi.single_apply]
    have h1 : ∑ x : Fin 3, MvPolynomial.C ((A x k : ℝ) : ℂ) *
        (polyLinearSubst3D A (MvPolynomial.X m) * polyLinearSubst3D A (MvPolynomial.pderiv x p)) =
        polyLinearSubst3D A (MvPolynomial.X m) * ∑ x : Fin 3, MvPolynomial.C ((A x k : ℝ) : ℂ) *
          polyLinearSubst3D A (MvPolynomial.pderiv x p) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hite (x : Fin 3) : polyLinearSubst3D A (if m = x then 1 else 0) =
        if m = x then 1 else 0 := by split_ifs <;> simp
    rw [h1]; congr 1; simp only [hite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]; ring
private lemma laplacian_polyLinearSubst3D_of_orthogonal {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (p : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.laplacian (polyLinearSubst3D A p) =
      polyLinearSubst3D A (MvPolynomial.laplacian p) := by
  have horth (i j : Fin 3) : ∑ k : Fin 3, A i k * A j k = if i = j then 1 else 0 := by
    have hmul : A * Aᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul i) j
  rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, map_sum]
  have hstep (k : Fin 3) : MvPolynomial.pderiv k (MvPolynomial.pderiv k (polyLinearSubst3D A p)) =
      ∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.C (((A i k * A j k : ℝ) : ℂ)) *
        polyLinearSubst3D A (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
    rw [pderiv_polyLinearSubst3D, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero,
      pderiv_polyLinearSubst3D, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.ofReal_mul, MvPolynomial.C_mul]; ring
  simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; trans ∑ j : Fin 3, (if i = j then (1 : MvPolynomial (Fin 3) ℂ) else 0) *
      polyLinearSubst3D A (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_mul]; congr 1
    rw [← map_sum, ← Complex.ofReal_sum, horth i j]; split_ifs <;> simp
  · simp
/-- Continuity of the orthogonal action $\omega \mapsto L \cdot \omega$ on $\mathbb{S}^2$. -/
theorem continuous_unitSphere_smul (L : Euc 3 ≃ₗᵢ[ℝ] Euc 3) : Continuous (fun ω : S2 ↦ L • ω) := by
  have heq : (fun ω : S2 ↦ L • ω) = L.unitSphereIsometryEquiv :=
    funext fun ω ↦ (LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul L ω).symm
  rw [heq]; exact L.unitSphereIsometryEquiv.continuous
/-- Precomposing `sphereHarmonic3D ℓ m` by $\mathbb{K}^{-1} \in O(3)$ preserves degree $\ell$. -/
theorem sphereHarmonic3D_comp_symm_mem (ℓ : ℕ) (m : ℤ) (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3) :
    (⟨fun ω : S2 ↦ sphereHarmonic3D ℓ m (K.symm • ω),
      (sphereHarmonic3D ℓ m).continuous.comp (continuous_unitSphere_smul K.symm)⟩ : C(S2, ℂ)) ∈
      complexSphericalHarmonicSubmodule3D ℓ := by
  obtain ⟨M, hM⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective K.symm
  have hp := solidHarmonicPoly3D_mem_complexHarmonicHomog3D ℓ m
  rw [complexHarmonicHomog3D_def, MvPolynomial.mem_harmonicSubmodule_iff] at hp
  refine ⟨polyLinearSubst3D M.1 (solidHarmonicPoly3D ℓ m), ?_, ?_⟩
  · change polyLinearSubst3D M.1 (solidHarmonicPoly3D ℓ m) ∈ complexHarmonicHomog3D ℓ
    rw [complexHarmonicHomog3D_def, MvPolynomial.mem_harmonicSubmodule_iff]
    refine ⟨?_, by rw [laplacian_polyLinearSubst3D_of_orthogonal M.2, hp.2, map_zero]⟩
    simpa [polyLinearSubst3D, one_mul] using hp.1.aeval _ fun i ↦
      MvPolynomial.IsHomogeneous.sum _ _ 1 fun j _ ↦
        MvPolynomial.isHomogeneous_C_mul_X ((M.1 i j : ℝ) : ℂ) j
  · ext ω; rw [AlgHom.toLinearMap_apply, sphereEval3DC_apply, ← MvPolynomial.aeval_eq_eval,
      polyLinearSubst3D, MvPolynomial.comp_aeval_apply]
    simp only [ContinuousMap.coe_mk, sphereHarmonic3D_def, sphereEval3DC_apply,
      ← MvPolynomial.aeval_eq_eval]; congr 1; ext i
    rw [LinearIsometryEquiv.coe_smul_unitSphere, ← hM,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; simp [Matrix.mulVec, dotProduct]
private lemma integral_toSphere_orthog_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3) (g : S2 → F) :
    ∫ ω : S2, g (K • ω) ∂volume.toSphere = ∫ η : S2, g η ∂volume.toSphere := by
  let e : S2 ≃ᵐ S2 := K.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have hmap : ((volume : Measure (Euc 3)).toSphere).map e = (volume : Measure (Euc 3)).toSphere :=
    by have heq : (e : S2 → S2) = Subtype.map K fun x hx ↦ by simpa using hx :=
        funext fun ω ↦ Subtype.ext (LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply K ω)
       rw [heq, LinearIsometryEquiv.map_toSphere K volume, K.measurePreserving.map_eq]
  have hint := MeasureTheory.integral_map_equiv e g (μ := (volume : Measure (Euc 3)).toSphere)
  rw [hmap] at hint; exact (integral_congr_ae (ae_of_all _ fun ω ↦
    congrArg g (LinearIsometryEquiv.unitSphereIsometryEquiv_apply_eq_smul K ω).symm)).trans
    hint.symm
/-- Matrix entry $D^\ell_{m,m'}(\mathbb{K})$ of the degree-$\ell$ $O(3)$ representation. -/
noncomputable def sphericalHarmonicRepEntry (ℓ : ℕ) (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3) (m m' : ℤ) : ℂ :=
  ∫ η : S2, star (sphereHarmonic3D ℓ m (K.symm • η)) * sphereHarmonic3D ℓ m' η ∂volume.toSphere
theorem sphericalHarmonicRepEntry_def (ℓ : ℕ) (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3) (m m' : ℤ) :
    sphericalHarmonicRepEntry ℓ K m m' = ∫ η : S2,
      star (sphereHarmonic3D ℓ m (K.symm • η)) * sphereHarmonic3D ℓ m' η ∂volume.toSphere := by rfl
/-- Degree-$\ell$ representation matrix $D^\ell(\mathbb{K})$ on `HarmonicOrder ℓ`. -/
noncomputable def sphericalHarmonicRepMatrix (ℓ : ℕ) (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3) :
    Matrix (HarmonicOrder ℓ) (HarmonicOrder ℓ) ℂ :=
  Matrix.of fun m m' ↦ sphericalHarmonicRepEntry ℓ K m.1 m'.1
theorem sphericalHarmonicRepMatrix_def (ℓ : ℕ) (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3) :
    sphericalHarmonicRepMatrix ℓ K =
      Matrix.of fun m m' ↦ sphericalHarmonicRepEntry ℓ K m.1 m'.1 := by rfl
@[simp, grind =] theorem sphericalHarmonicRepMatrix_apply (ℓ : ℕ) (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3)
    (m m' : HarmonicOrder ℓ) :
    sphericalHarmonicRepMatrix ℓ K m m' = sphericalHarmonicRepEntry ℓ K m.1 m'.1 := by rfl
private lemma star_sphereHarmonic3D_comp_symm_eq_sum (ℓ : ℕ) (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3) (m : ℤ)
    (η : S2) : star (sphereHarmonic3D ℓ m (K.symm • η)) = ∑ m' : HarmonicOrder ℓ,
      sphericalHarmonicRepEntry ℓ K m m'.1 * star (sphereHarmonic3D ℓ m'.1 η) := by
  have hstar := congrArg star
    (eq_sum_sphereHarmonic3D_of_mem (sphereHarmonic3D_comp_symm_mem ℓ m K) η)
  simp only [ContinuousMap.coe_mk, star_sum, star_mul'] at hstar
  rw [hstar]; refine Finset.sum_congr rfl fun m' _ ↦ ?_; congr 1
  rw [star_integral_eq, sphericalHarmonicRepEntry_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [star_mul', star_star])
/-- Unitarity of $D^\ell(\mathbb{K})$ for all $\mathbb{K} \in O(3)$. -/
theorem sphericalHarmonicRepMatrix_mem_unitaryGroup (ℓ : ℕ) (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3) :
    sphericalHarmonicRepMatrix ℓ K ∈ Matrix.unitaryGroup (HarmonicOrder ℓ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext m₁ m₂; rw [Matrix.mul_apply, Matrix.one_apply]
  have hstar_entry (m' : HarmonicOrder ℓ) : (star (sphericalHarmonicRepMatrix ℓ K)) m' m₂ =
      ∫ η : S2, sphereHarmonic3D ℓ m₂.1 (K.symm • η) *
        star (sphereHarmonic3D ℓ m'.1 η) ∂volume.toSphere := by
    rw [Matrix.star_apply, sphericalHarmonicRepMatrix_apply, sphericalHarmonicRepEntry_def,
      star_integral_eq]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [star_mul', star_star])
  simp_rw [sphericalHarmonicRepMatrix_apply, hstar_entry, ← integral_const_mul]
  have hsmul := continuous_unitSphere_smul K.symm
  rw [← integral_sphere3D_sum (fun m' _ ↦ by fun_prop)]
  have hcollapse (η : S2) : ∑ m' : HarmonicOrder ℓ, sphericalHarmonicRepEntry ℓ K m₁.1 m'.1 *
      (sphereHarmonic3D ℓ m₂.1 (K.symm • η) * star (sphereHarmonic3D ℓ m'.1 η)) =
      sphereHarmonic3D ℓ m₂.1 (K.symm • η) * star (sphereHarmonic3D ℓ m₁.1 (K.symm • η)) := by
    rw [star_sphereHarmonic3D_comp_symm_eq_sum ℓ K m₁.1 η, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hcollapse]; rw [integral_toSphere_orthog_smul K.symm (fun ω ↦
      sphereHarmonic3D ℓ m₂.1 ω * star (sphereHarmonic3D ℓ m₁.1 ω)),
    integral_sphereHarmonic3D_mul_star (abs_le_of_mem_harmonicOrder m₂)
      (abs_le_of_mem_harmonicOrder m₁)]
  by_cases h : m₁ = m₂
  · subst h; simp
  · have hne : m₂.1 ≠ m₁.1 := fun heq ↦ h (Subtype.ext heq.symm); simp [h, hne]
/-- Basis-change identity $c_{\ell,m}^{\mathbb{K}}(r) = \sum_{m'=-\ell}^\ell
D^\ell_{m,m'}(\mathbb{K})\, c_{\ell,m'}(r)$ on $r \in (0, 1]$. -/
theorem radialSphericalHarmonicCoeff_orthogonallyTransformedField (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3)
    {f : Euc 3 → ℝ} (hf : ContinuousOn f (refClosedBall 3)) {r : ℝ} (hr : r ∈ Set.Ioc 0 1)
    (ℓ : ℕ) (m : ℤ) : radialSphericalHarmonicCoeff (orthogonallyTransformedField K f) r ℓ m =
      ∑ m' ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        sphericalHarmonicRepEntry ℓ K m m' * radialSphericalHarmonicCoeff f r ℓ m' := by
  have hslice := continuous_sphere_slice hf ⟨hr.1.le, hr.2⟩; rw [radialSphericalHarmonicCoeff_def]
  have hfun (ω : S2) : (orthogonallyTransformedField K f (r • (ω : Euc 3)) : ℂ) *
      star (sphereHarmonic3D ℓ m ω) = (f (r • ((K • ω : S2) : Euc 3)) : ℂ) *
      star (sphereHarmonic3D ℓ m (K.symm • (K • ω))) := by
    have hk : K.symm • (K • ω) = ω :=
      Subtype.ext (by simp [LinearIsometryEquiv.coe_smul_unitSphere])
    rw [orthogonallyTransformedField_apply, map_smul, LinearIsometryEquiv.coe_smul_unitSphere, hk]
  simp_rw [hfun]; rw [integral_toSphere_orthog_smul K
    (fun η : S2 ↦ (f (r • (η : Euc 3)) : ℂ) * star (sphereHarmonic3D ℓ m (K.symm • η)))]
  have hexp (η : S2) : (f (r • (η : Euc 3)) : ℂ) * star (sphereHarmonic3D ℓ m (K.symm • η)) =
      ∑ m' : HarmonicOrder ℓ, sphericalHarmonicRepEntry ℓ K m m'.1 *
        ((f (r • (η : Euc 3)) : ℂ) * star (sphereHarmonic3D ℓ m'.1 η)) := by
    rw [star_sphereHarmonic3D_comp_symm_eq_sum ℓ K m η, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]; rw [integral_sphere3D_sum (fun m' _ ↦ by fun_prop)]
  simp_rw [integral_const_mul, ← radialSphericalHarmonicCoeff_def]
  exact Finset.sum_coe_sort (Finset.Icc (-(ℓ : ℤ)) ℓ) fun m' ↦
    sphericalHarmonicRepEntry ℓ K m m' * radialSphericalHarmonicCoeff f r ℓ m'
/-- Matrix-indexed form of `radialSphericalHarmonicCoeff_orthogonallyTransformedField`. -/
theorem radialSphericalHarmonicCoeff_orthogonallyTransformedField_matrix
    (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3) {f : Euc 3 → ℝ} (hf : ContinuousOn f (refClosedBall 3))
    {r : ℝ} (hr : r ∈ Set.Ioc 0 1) (ℓ : ℕ) (m : HarmonicOrder ℓ) :
    radialSphericalHarmonicCoeff (orthogonallyTransformedField K f) r ℓ m.1 =
      ∑ m' : HarmonicOrder ℓ,
        sphericalHarmonicRepMatrix ℓ K m m' * radialSphericalHarmonicCoeff f r ℓ m'.1 := by
  rw [radialSphericalHarmonicCoeff_orthogonallyTransformedField K hf hr ℓ m.1,
    ← Finset.sum_coe_sort (Finset.Icc (-(ℓ : ℤ)) ℓ)]; rfl
/-- Spectral energy preservation $E_\ell^{\mathbb{K}}(r) = E_\ell(r)$ on $r \in (0, 1]$. -/
theorem sphericalSpectralEnergy_orthogonallyTransformedField (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3)
    {f : Euc 3 → ℝ} (hf : ContinuousOn f (refClosedBall 3)) {r : ℝ} (hr : r ∈ Set.Ioc 0 1)
    (ℓ : ℕ) : sphericalSpectralEnergy (orthogonallyTransformedField K f) r ℓ =
      sphericalSpectralEnergy f r ℓ := by
  let U : Matrix.unitaryGroup (HarmonicOrder ℓ) ℂ :=
    ⟨sphericalHarmonicRepMatrix ℓ K, sphericalHarmonicRepMatrix_mem_unitaryGroup ℓ K⟩
  let v : EuclideanSpace ℂ (HarmonicOrder ℓ) :=
    WithLp.toLp 2 fun m ↦ radialSphericalHarmonicCoeff f r ℓ m.1
  let vK : EuclideanSpace ℂ (HarmonicOrder ℓ) :=
    WithLp.toLp 2 fun m ↦ radialSphericalHarmonicCoeff (orthogonallyTransformedField K f) r ℓ m.1
  have hvK : vK = Matrix.UnitaryGroup.toLinearIsometryEquiv U v := by
    ext m; rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; simpa [vK, v, U, Matrix.mulVec,
      dotProduct] using radialSphericalHarmonicCoeff_orthogonallyTransformedField_matrix K hf hr ℓ m
  have hnorm_sq : ‖vK‖ ^ 2 = ‖v‖ ^ 2 := by rw [hvK, LinearIsometryEquiv.norm_map]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hnorm_sq
  simpa [sphericalSpectralEnergy_def, ← Finset.sum_coe_sort (Finset.Icc (-(ℓ : ℤ)) ℓ), vK, v] using
    hnorm_sq
/-- Invariance of `sphericalHarmonicDescriptor` under $\mathbb{K} \in O(3)$ for $r \in (0, 1]$. -/
theorem sphericalHarmonicDescriptor_orthogonallyTransformedField (K : Euc 3 ≃ₗᵢ[ℝ] Euc 3)
    {f : Euc 3 → ℝ} (hf : ContinuousOn f (refClosedBall 3)) (L : ℕ) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    sphericalHarmonicDescriptor (orthogonallyTransformedField K f) L r =
      sphericalHarmonicDescriptor f L r := by
  ext ℓ; exact sphericalSpectralEnergy_orthogonallyTransformedField K hf hr ℓ.1
/-- Unified $O(d)$ invariance of `spectralPushForwardTransform` for $d \in \{2, 3\}$ on $(0, 1]$. -/
theorem spectralPushForwardTransform_orthogonallyTransformedField {d : ℕ} (hd : d = 2 ∨ d = 3)
    (K : Euc d ≃ₗᵢ[ℝ] Euc d) {f : Euc d → ℝ} (hf : ContinuousOn f (refClosedBall d))
    (param : ℕ) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    spectralPushForwardTransform (orthogonallyTransformedField K f) param r =
      spectralPushForwardTransform f param r := by
  rcases hd with rfl | rfl
  · exact normalizedFourierDescriptor_orthogonallyTransformedField K f param r
  · exact sphericalHarmonicDescriptor_orthogonallyTransformedField K hf param hr
/-- Matrix-group $O(d)$ invariance of `spectralPushForwardTransform` for $d \in \{2, 3\}$. -/
theorem spectralPushForwardTransform_matrixTransformedField {d : ℕ} (hd : d = 2 ∨ d = 3)
    (M : Matrix.orthogonalGroup (Fin d) ℝ) {f : Euc d → ℝ} (hf : ContinuousOn f (refClosedBall d))
    (param : ℕ) {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    spectralPushForwardTransform (matrixTransformedField M f) param r =
      spectralPushForwardTransform f param r :=
  spectralPushForwardTransform_orthogonallyTransformedField hd
    (Matrix.UnitaryGroup.toLinearIsometryEquiv M) hf param hr
/-! ### Non-degenerate spectral invariance witness -/
/-- Concrete non-radial planar scalar field $f(x) = x_0 + 2$ on $\mathbb{R}^2$. -/
def witnessField2D (x : Euc 2) : ℝ := x 0 + 2
@[simp, grind =] theorem witnessField2D_apply (x : Euc 2) : witnessField2D x = x 0 + 2 := by rfl
/-- Planar $90^\circ$ rotation $(x_0, x_1) \mapsto (-x_1, x_0)$ in $O(2)$. -/
noncomputable def witnessRot90 : Euc 2 ≃ₗᵢ[ℝ] Euc 2 :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Matrix.of ![![0, -1], ![1, 0]], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
private lemma integral_exp_I_int_two_pi {n : ℤ} (hn : n ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((Complex.I * (n : ℂ)) * (θ : ℂ)) = 0 := by
  have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
  rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    show (Complex.I * (n : ℂ)) * ↑(2 * Real.pi) = (n : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]
/-- Non-vacuity witness at $r = 1/2$: `witnessField2D` has `0 < fourierMagnitudeSum`, dipole mode
$c_1(1/2) = 1/4$ whose phase rotates under `witnessRot90`, and invariant Fourier descriptor. -/
theorem witnessField2D_spectral_nonvacuous :
    ContinuousOn witnessField2D (refClosedBall 2) ∧ (1 / 2 : ℝ) ∈ Set.Ioc 0 1 ∧
      0 < fourierMagnitudeSum witnessField2D 2 (1 / 2) ∧
      radialFourierCoeff witnessField2D (1 / 2) 1 = 1 / 4 ∧
      radialFourierCoeff (orthogonallyTransformedField witnessRot90 witnessField2D) (1 / 2) 1 ≠
        radialFourierCoeff witnessField2D (1 / 2) 1 ∧
      normalizedFourierDescriptor (orthogonallyTransformedField witnessRot90 witnessField2D) 2
        (1 / 2) = normalizedFourierDescriptor witnessField2D 2 (1 / 2) := by
  have expInt (c : ℂ) (n : ℤ) : IntervalIntegrable
      (fun θ : ℝ ↦ c * Complex.exp ((Complex.I * (n : ℂ)) * (θ : ℂ))) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hc1 : radialFourierCoeff witnessField2D (1 / 2) 1 = 1 / 4 := by
    rw [radialFourierCoeff_def]
    have hfun : (fun θ : ℝ ↦ (witnessField2D ((1 / 2 : ℝ) • circleParam θ) : ℂ) *
        Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ))) =
        fun θ : ℝ ↦ (1 / 4 : ℂ) + ((1 / 4 : ℂ) * Complex.exp ((Complex.I * (-2 : ℤ)) * (θ : ℂ)) +
          (2 : ℂ) * Complex.exp ((Complex.I * (-1 : ℤ)) * (θ : ℂ))) := by
      ext θ; simp only [witnessField2D_apply, PiLp.smul_apply, smul_eq_mul, circleParam_zero,
        Int.cast_one, Int.cast_neg, Int.cast_ofNat, mul_one, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_cos,
        Complex.cos]
      have he0 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp [mul_comm]
      have he2 : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-Complex.I * (θ : ℂ)) =
          Complex.exp ((Complex.I * -2) * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
      have he1 : Complex.exp (-Complex.I * (θ : ℂ)) =
          Complex.exp ((Complex.I * -1) * (θ : ℂ)) := by congr 1; ring
      linear_combination (1 / 4 : ℂ) * he0 + (1 / 4 : ℂ) * he2 + (2 : ℂ) * he1
    rw [hfun, intervalIntegral.integral_add (intervalIntegrable_const (c := (1 / 4 : ℂ)))
        ((expInt _ _).add (expInt _ _)), intervalIntegral.integral_add (expInt _ _) (expInt _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_exp_I_int_two_pi (by decide),
      integral_exp_I_int_two_pi (by decide)]
    simp only [sub_zero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_zero,
      add_zero]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hrot_angle (θ : ℝ) : witnessRot90 (circleParam θ) =
      circleParam (((1 : ℤ) : ℝ) * θ + Real.pi / 2) := by
    ext i; fin_cases i <;> simp [witnessRot90, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      circleParam_def, Real.cos_add, Real.sin_add]
  have hc1_rot : radialFourierCoeff (orthogonallyTransformedField witnessRot90 witnessField2D)
      (1 / 2) 1 = Complex.I / 4 := by
    rw [radialFourierCoeff_orthogonallyTransformedField_of_angle (Or.inl rfl) hrot_angle, one_mul,
      hc1, show Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * ↑(Real.pi / 2)) = Complex.I by
        rw [Int.cast_one, mul_one, mul_comm, Complex.exp_mul_I]; simp]; ring
  refine ⟨((EuclideanSpace.proj 0).continuous.add continuous_const).continuousOn,
    ⟨by norm_num, by norm_num⟩, ?_, hc1, ?_,
    normalizedFourierDescriptor_orthogonallyTransformedField witnessRot90 witnessField2D 2 (1 / 2)⟩
  · rw [fourierMagnitudeSum_def, Fin.sum_univ_two]
    have h1 : ‖radialFourierCoeff witnessField2D (1 / 2) ((1 : Fin 2) : ℤ)‖ = 1 / 4 := by
      rw [Fin.val_one, Nat.cast_one, hc1]; norm_num
    linarith [norm_nonneg (radialFourierCoeff witnessField2D (1 / 2) ((0 : Fin 2) : ℤ))]
  · rw [hc1_rot, hc1]; intro heq; have him := congrArg Complex.im heq; norm_num at him
end Papers.arxiv_2608_02306
