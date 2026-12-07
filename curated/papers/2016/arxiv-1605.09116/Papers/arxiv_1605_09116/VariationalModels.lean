module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baoli Shi, Zhi-Feng Pang, and Jing Xu,
   "Image segmentation based on the hybrid total variation model and the K-means clustering
   strategy", arXiv:1605.09116 (v1), https://arxiv.org/abs/1605.09116. Original paper copyright
   (c) 2016 Baoli Shi, Zhi-Feng Pang, and Jing Xu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1605_09116.PottsRelaxation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Section 2 Variational Image Segmentation Models

Formalization under standard Lean axioms of the variational segmentation models reviewed in
Sections 2.1, 2.2, and 2.4 (re-exporting Section 2.3 from `PottsRelaxation`) of Baoli Shi, Zhi-Feng
Pang, and Jing Xu, *Image segmentation based on the hybrid total variation model and the K-means
clustering strategy* (`arXiv:1605.09116v1`):

- **Section 2.1 (Eq. `(2.1)`)**: the Mumford–Shah energy `mumfordShahEnergy`, its gradient norm
  and real Bochner-integral representations, nonnegativity, and its reduction to the multiphase
  piecewise-constant Mumford–Shah energy `piecewiseConstantMSEnergy` when `u` is constant on each
  open region of a pairwise-disjoint partition of `Ω \ Γ`.
- **Section 2.2 (Eqs. `(2.2)`, `(2.3)`)**: `piecewiseConstantMSEnergy`, the two-phase
  Chan–Vese region averages `chanVeseMean` and fitting energy `chanVeseTwoPhaseFitting`, exact
  quadratic variance decomposition and unique optimality characterization (in both region-set and
  Heaviside-indicator forms), the level-set curvature divergence `unitNormalDiv` and evolution
  velocity `chanVeseVelocity`, and strict pointwise descent of the regularized Heaviside fitting
  integrand along the data-fitting velocity.
- **Section 2.3 (Eqs. `(2.4)`–`(2.6)`)**: re-exported from
  `Papers.arxiv_1605_09116.PottsRelaxation`.
- **Section 2.4 (Eq. `(2.7)`)**: planar Lebesgue nullity `volume Γ = 0` when `μH[1] Γ < ⊤`,
  vanishing of `∫_Γ ‖W1p.gradient u‖²` and equality of `∫_{Ω \ Γ} ‖W1p.gradient u‖²` with
  `∫_Ω ‖W1p.gradient u‖²` for `u ∈ W^{1,2}(Ω)`, and the Cai–Chan–Zeng two-stage first-step convex
  energy `caiChanZengEnergy` together with its Sobolev gradient-TV identity, finiteness, real
  nonnegativity, and global convexity on `W^{1,2}(Ω)`.

## Source correspondence

Anchored to `arXiv:1605.09116v1`:

- Section 2.1 (Eq. `(2.1)`, lines 94–100): `mumfordShahEnergy`, `mumfordShahEnergy_eq_gradient`,
  `mumfordShahEnergy_toReal_eq`, `mumfordShahEnergy_toReal_nonneg`,
  `mumfordShahEnergy_eq_of_piecewiseConstant`,
  `two_mul_mumfordShahEnergy_eq_piecewiseConstantMSEnergy`.
- Section 2.2 (Eqs. `(2.2)`, `(2.3)`, lines 101–122): `piecewiseConstantMSEnergy`,
  `chanVeseMean`, `chanVeseTwoPhaseFitting`, `chanVeseTwoPhaseFitting_eq_optimal_add`,
  `chanVeseTwoPhaseFitting_optimal_le`, `chanVeseTwoPhaseFitting_eq_optimal_iff`,
  `chanVeseHeavisideFitting_eq_optimal_iff`, `unitNormalDiv`, `chanVeseVelocity`,
  `chanVeseRegularizedIntegrand`, `chanVeseRegularizedIntegrand_strict_descent`.
- Section 2.4 (Eq. `(2.7)`, lines 160–175): `volume_eq_zero_of_hausdorffMeasure_one_lt_top`,
  `setIntegral_norm_gradient_sq_eq_zero_of_hausdorffMeasure_one_lt_top`,
  `setIntegral_sdiff_norm_gradient_sq_eq`, `totalVariationOn_value_eq_setLIntegral_gradient`,
  `caiChanZengEnergy`, `caiChanZengEnergy_convexCombo_le`, `caiChanZengEnergy_lt_top`,
  `caiChanZengEnergy_toReal_eq`, `caiChanZengEnergy_toReal_nonneg`,
  `convexOn_toReal_caiChanZengEnergy`.
-/

public section

namespace Papers.arxiv_1605_09116

open Set TopologicalSpace Filter MeasureTheory TauCeti
open scoped Topology ENNReal BigOperators Gradient InnerProductSpace

section MumfordShah

/-- Any subset `Γ ⊆ ℝ²` of finite 1-dimensional Hausdorff length `μH[1] Γ < ⊤` has planar Lebesgue
measure zero. -/
theorem volume_eq_zero_of_hausdorffMeasure_one_lt_top
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ : μH[1] Γ < ⊤) :
    volume Γ = 0 := by
  have hor := Measure.euclideanHausdorffMeasure_zero_or_top
    (X := EuclideanSpace ℝ (Fin 2)) (by decide : 1 < 2) Γ
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    Measure.euclideanHausdorffMeasure_one] at hor
  exact hor.resolve_right hΓ.ne

private lemma restrict_sdiff_eq_of_measure_zero {E : Type*} [MeasurableSpace E]
    {μ : Measure E} (s : Set E) {Γ : Set E} (hΓ : μ Γ = 0) :
    μ.restrict (s \ Γ) = μ.restrict s := by
  refine Measure.restrict_congr_set ?_
  rw [eventuallyEqSet_iff, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hΓ
  by_cases hxΓ : x ∈ Γ
  · exact hxΓ
  · exfalso; apply hx; simp [hxΓ]

/-- Mumford–Shah segmentation energy (Eq. `(2.1)`, line 97):
`(1/2) ∫_Ω |f - u|² dμ + λ ∫_{Ω \ Γ} ‖fderiv ℝ u‖² dμ + γ μH[1](Γ)`. -/
noncomputable def mumfordShahEnergy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (Ω : Opens E) (f u : E → ℝ) (Γ : Set E)
    (lam γ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2) * (∫⁻ x in Ω, ENNReal.ofReal ((f x - u x) ^ 2) ∂μ) +
    ENNReal.ofReal lam * (∫⁻ x in (Ω : Set E) \ Γ, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2) ∂μ) +
    ENNReal.ofReal γ * μH[1] Γ

lemma mumfordShahEnergy_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (Ω : Opens E) (f : E → ℝ) (lam γ : ℝ) :
    (fun u Γ ↦ mumfordShahEnergy μ Ω f u Γ lam γ) = fun u Γ ↦
      ENNReal.ofReal (1 / 2) * (∫⁻ x in Ω, ENNReal.ofReal ((f x - u x) ^ 2) ∂μ) +
        ENNReal.ofReal lam * (∫⁻ x in (Ω : Set E) \ Γ, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2) ∂μ) +
        ENNReal.ofReal γ * μH[1] Γ := by rfl

@[simp, grind =] lemma mumfordShahEnergy_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (Ω : Opens E) (f u : E → ℝ) (Γ : Set E)
    (lam γ : ℝ) :
    mumfordShahEnergy μ Ω f u Γ lam γ =
      ENNReal.ofReal (1 / 2) * (∫⁻ x in Ω, ENNReal.ofReal ((f x - u x) ^ 2) ∂μ) +
        ENNReal.ofReal lam * (∫⁻ x in (Ω : Set E) \ Γ, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2) ∂μ) +
        ENNReal.ofReal γ * μH[1] Γ := by rfl

/-- On a complete real inner product space, `‖fderiv ℝ u x‖ = ‖∇ u x‖` gives the gradient form of
`mumfordShahEnergy` written in Eq. `(2.1)`. -/
theorem mumfordShahEnergy_eq_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (Ω : Opens E)
    (f u : E → ℝ) (Γ : Set E) (lam γ : ℝ) :
    mumfordShahEnergy μ Ω f u Γ lam γ =
      ENNReal.ofReal (1 / 2) * (∫⁻ x in Ω, ENNReal.ofReal ((f x - u x) ^ 2) ∂μ) +
        ENNReal.ofReal lam * (∫⁻ x in (Ω : Set E) \ Γ, ENNReal.ofReal (‖∇ u x‖ ^ 2) ∂μ) +
        ENNReal.ofReal γ * μH[1] Γ := by
  have hnorm : ∀ x : E, ‖fderiv ℝ u x‖ = ‖∇ u x‖ := fun x ↦ by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  simp_rw [mumfordShahEnergy_apply, hnorm]

/-- Bochner-integral representation of `(mumfordShahEnergy μ Ω f u Γ lam γ).toReal` when the
data-fidelity term, bulk Dirichlet term, and Hausdorff length of `Γ` are finite and `0 ≤ lam`,
`0 ≤ γ`. -/
theorem mumfordShahEnergy_toReal_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {f u : E → ℝ} {Γ : Set E}
    {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hfit : IntegrableOn (fun x ↦ (f x - u x) ^ 2) Ω μ)
    (hgrad : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) ((Ω : Set E) \ Γ) μ)
    (hΓ : μH[1] Γ ≠ ⊤) :
    (mumfordShahEnergy μ Ω f u Γ lam γ).toReal =
      (1 / 2) * (∫ x in Ω, (f x - u x) ^ 2 ∂μ) +
        lam * (∫ x in (Ω : Set E) \ Γ, ‖fderiv ℝ u x‖ ^ 2 ∂μ) +
        γ * (μH[1] Γ).toReal := by
  rw [mumfordShahEnergy_apply,
    ← ofReal_integral_eq_lintegral_ofReal hfit (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hgrad (Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.ofReal_mul hlam]
  have hne₁ : ENNReal.ofReal ((1 / 2) * ∫ x in Ω, (f x - u x) ^ 2 ∂μ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hne₂ : ENNReal.ofReal (lam * ∫ x in (Ω : Set E) \ Γ, ‖fderiv ℝ u x‖ ^ 2 ∂μ) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hne₃ : ENNReal.ofReal γ * μH[1] Γ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΓ
  have hfit_nn : 0 ≤ (1 / 2) * ∫ x in Ω, (f x - u x) ^ 2 ∂μ :=
    mul_nonneg (by norm_num) (setIntegral_nonneg Ω.isOpen.measurableSet fun _ _ ↦ sq_nonneg _)
  have hgrad_nn : 0 ≤ lam * ∫ x in (Ω : Set E) \ Γ, ‖fderiv ℝ u x‖ ^ 2 ∂μ :=
    mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne₁, hne₂⟩) hne₃, ENNReal.toReal_add hne₁ hne₂,
    ENNReal.toReal_ofReal hfit_nn, ENNReal.toReal_ofReal hgrad_nn, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hγ]

/-- Real nonnegativity of the Bochner-integral Mumford–Shah energy when `0 ≤ lam` and `0 ≤ γ`. -/
theorem mumfordShahEnergy_toReal_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E} {f u : E → ℝ} {Γ : Set E}
    {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (hfit : IntegrableOn (fun x ↦ (f x - u x) ^ 2) Ω μ)
    (hgrad : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) ((Ω : Set E) \ Γ) μ)
    (hΓ : μH[1] Γ ≠ ⊤) :
    0 ≤ (1 / 2) * (∫ x in Ω, (f x - u x) ^ 2 ∂μ) +
      lam * (∫ x in (Ω : Set E) \ Γ, ‖fderiv ℝ u x‖ ^ 2 ∂μ) + γ * (μH[1] Γ).toReal := by
  rw [← mumfordShahEnergy_toReal_eq hlam hγ hfit hgrad hΓ]
  exact ENNReal.toReal_nonneg

/-- Multiphase piecewise-constant Mumford–Shah energy (Eq. `(2.2)`, line 105):
`(∑ i, ∫_{Ω_i} |f - c_i|² dμ) + γ μH[1](Γ)`. -/
noncomputable def piecewiseConstantMSEnergy {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) (f : E → ℝ) {M : ℕ} (Ω_part : Fin M → Set E) (c : Fin M → ℝ)
    (Γ : Set E) (γ : ℝ) : ℝ≥0∞ :=
  (∑ i : Fin M, ∫⁻ x in Ω_part i, ENNReal.ofReal ((f x - c i) ^ 2) ∂μ) +
    ENNReal.ofReal γ * μH[1] Γ

lemma piecewiseConstantMSEnergy_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) (f : E → ℝ) {M : ℕ} (Ω_part : Fin M → Set E) (γ : ℝ) :
    (fun c Γ ↦ piecewiseConstantMSEnergy μ f Ω_part c Γ γ) = fun c Γ ↦
      (∑ i : Fin M, ∫⁻ x in Ω_part i, ENNReal.ofReal ((f x - c i) ^ 2) ∂μ) +
        ENNReal.ofReal γ * μH[1] Γ := by rfl

@[simp, grind =] lemma piecewiseConstantMSEnergy_apply {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (f : E → ℝ) {M : ℕ}
    (Ω_part : Fin M → Set E) (c : Fin M → ℝ) (Γ : Set E) (γ : ℝ) :
    piecewiseConstantMSEnergy μ f Ω_part c Γ γ =
      (∑ i : Fin M, ∫⁻ x in Ω_part i, ENNReal.ofReal ((f x - c i) ^ 2) ∂μ) +
        ENNReal.ofReal γ * μH[1] Γ := by rfl

/-- Reduction of `mumfordShahEnergy` (Eq. `(2.1)`) when `u` takes constant value `c i` on each
region `Ω_part i` of a pairwise-disjoint open partition of `(Ω : Set E) \ Γ` and `μ Γ = 0`. -/
theorem mumfordShahEnergy_eq_of_piecewiseConstant {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
    {f u : E → ℝ} {Γ : Set E} {lam γ : ℝ} {M : ℕ} {Ω_part : Fin M → Set E} {c : Fin M → ℝ}
    (hΓ : μ Γ = 0) (hOpen : ∀ i, IsOpen (Ω_part i))
    (hDisj : Pairwise fun i j ↦ Disjoint (Ω_part i) (Ω_part j))
    (hUnion : (⋃ i, Ω_part i) = (Ω : Set E) \ Γ) (hu : ∀ i, ∀ x ∈ Ω_part i, u x = c i) :
    mumfordShahEnergy μ Ω f u Γ lam γ =
      ENNReal.ofReal (1 / 2) *
        (∑ i : Fin M, ∫⁻ x in Ω_part i, ENNReal.ofReal ((f x - c i) ^ 2) ∂μ) +
        ENNReal.ofReal γ * μH[1] Γ := by
  have hfderiv : ∀ x ∈ (Ω : Set E) \ Γ, fderiv ℝ u x = 0 := by
    intro x hx
    rw [← hUnion, mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    have heq : u =ᶠ[𝓝 x] fun _ ↦ c i :=
      eventuallyEq_of_mem ((hOpen i).mem_nhds hxi) (hu i)
    rw [heq.fderiv_eq, fderiv_const_apply]
  have hgrad : ∫⁻ x in (Ω : Set E) \ Γ, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2) ∂μ = 0 := by
    have hs_meas : MeasurableSet ((Ω : Set E) \ Γ) := hUnion ▸ (isOpen_iUnion hOpen).measurableSet
    rw [setLIntegral_congr_fun (g := fun _ ↦ 0) hs_meas (fun x hx ↦ by simp [hfderiv x hx]),
      lintegral_zero]
  have hbiUnion : (⋃ i ∈ (Finset.univ : Finset (Fin M)), Ω_part i) = (Ω : Set E) \ Γ := by
    simpa using hUnion
  have hfit : ∫⁻ x in Ω, ENNReal.ofReal ((f x - u x) ^ 2) ∂μ =
      ∑ i : Fin M, ∫⁻ x in Ω_part i, ENNReal.ofReal ((f x - c i) ^ 2) ∂μ := by
    rw [← restrict_sdiff_eq_of_measure_zero (Ω : Set E) hΓ, ← hbiUnion,
      lintegral_biUnion_finset (fun i _ j _ hij ↦ hDisj hij) (fun i _ ↦ (hOpen i).measurableSet)]
    refine Finset.sum_congr rfl fun i _ ↦ setLIntegral_congr_fun (hOpen i).measurableSet ?_
    intro x hxi; simp [hu i x hxi]
  rw [mumfordShahEnergy_apply, hgrad, mul_zero, add_zero, hfit]

/-- Exact rescaled equivalence between `mumfordShahEnergy` (Eq. `(2.1)`, with `1/2` data weight)
and `piecewiseConstantMSEnergy` (Eq. `(2.2)`, rescaled by `2` with edge weight `γ > 0`) on `ℝ²`
whenever `u` is constant on each open region of a pairwise-disjoint partition of `Ω \ Γ`. -/
theorem two_mul_mumfordShahEnergy_eq_piecewiseConstantMSEnergy
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} {lam γ : ℝ} {M : ℕ}
    {Ω_part : Fin M → Set (EuclideanSpace ℝ (Fin 2))} {c : Fin M → ℝ}
    (hγ : 0 < γ) (hOpen : ∀ i, IsOpen (Ω_part i))
    (hDisj : Pairwise fun i j ↦ Disjoint (Ω_part i) (Ω_part j))
    (hUnion : (⋃ i, Ω_part i) = (Ω : Set (EuclideanSpace ℝ (Fin 2))) \ Γ)
    (hu : ∀ i, ∀ x ∈ Ω_part i, u x = c i) :
    ENNReal.ofReal 2 * mumfordShahEnergy volume Ω f u Γ lam (γ / 2) =
      piecewiseConstantMSEnergy volume f Ω_part c Γ γ := by
  rcases lt_or_eq_of_le (le_top : μH[1] Γ ≤ ⊤) with hlt | htop
  · have h2half : ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_mul zero_le_two]; norm_num
    have h2γ : ENNReal.ofReal 2 * ENNReal.ofReal (γ / 2) = ENNReal.ofReal γ := by
      rw [← ENNReal.ofReal_mul zero_le_two]; ring_nf
    rw [mumfordShahEnergy_eq_of_piecewiseConstant
      (volume_eq_zero_of_hausdorffMeasure_one_lt_top hlt) hOpen hDisj hUnion hu,
      piecewiseConstantMSEnergy_apply, mul_add, ← mul_assoc, h2half, one_mul, ← mul_assoc, h2γ]
  · have hγ2 : ENNReal.ofReal (γ / 2) ≠ 0 := by simp [half_pos hγ]
    have hγ0 : ENNReal.ofReal γ ≠ 0 := by simp [hγ]
    have h2 : ENNReal.ofReal 2 ≠ 0 := by simp
    rw [mumfordShahEnergy_apply, piecewiseConstantMSEnergy_apply, htop,
      ENNReal.mul_top hγ2, ENNReal.mul_top hγ0, add_top, add_top, ENNReal.mul_top h2]

end MumfordShah

section ChanVese
variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Empirical region mean `(\int_A f d\mu) / \mu.\mathrm{real}(A)` on a set `A`. -/
noncomputable def chanVeseMean (μ : Measure E) (A : Set E) (f : E → ℝ) : ℝ :=
  (∫ x in A, f x ∂μ) / μ.real A

lemma chanVeseMean_def (μ : Measure E) (A : Set E) :
    chanVeseMean μ A = fun f ↦ (∫ x in A, f x ∂μ) / μ.real A := by rfl

@[simp, grind =] lemma chanVeseMean_apply (μ : Measure E) (A : Set E) (f : E → ℝ) :
    chanVeseMean μ A f = (∫ x in A, f x ∂μ) / μ.real A := by rfl

/-- Two-phase piecewise-constant Chan–Vese fitting energy
`\int_S (f - c_1)^2 d\mu + \int_{\Omega \setminus S} (f - c_2)^2 d\mu`. -/
noncomputable def chanVeseTwoPhaseFitting (μ : Measure E) (Ω S : Set E) (f : E → ℝ)
    (c₁ c₂ : ℝ) : ℝ :=
  (∫ x in S, (f x - c₁) ^ 2 ∂μ) + (∫ x in Ω \ S, (f x - c₂) ^ 2 ∂μ)

lemma chanVeseTwoPhaseFitting_def (μ : Measure E) (Ω S : Set E) (f : E → ℝ) :
    chanVeseTwoPhaseFitting μ Ω S f = fun c₁ c₂ ↦
      (∫ x in S, (f x - c₁) ^ 2 ∂μ) + (∫ x in Ω \ S, (f x - c₂) ^ 2 ∂μ) := by rfl

@[simp, grind =] lemma chanVeseTwoPhaseFitting_apply (μ : Measure E) (Ω S : Set E) (f : E → ℝ)
    (c₁ c₂ : ℝ) : chanVeseTwoPhaseFitting μ Ω S f c₁ c₂ =
      (∫ x in S, (f x - c₁) ^ 2 ∂μ) + (∫ x in Ω \ S, (f x - c₂) ^ 2 ∂μ) := by rfl

private lemma regionFitting_eq_mean_add {A : Set E} {f : E → ℝ} (hA_pos : 0 < μ A)
    (hA_top : μ A ≠ ⊤) (hf : MemLp f 2 (μ.restrict A)) (c : ℝ) :
    ∫ x in A, (f x - c) ^ 2 ∂μ =
      (∫ x in A, (f x - chanVeseMean μ A f) ^ 2 ∂μ) +
        μ.real A * (chanVeseMean μ A f - c) ^ 2 := by
  let _ : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hA_top.lt_top⟩
  set m := chanVeseMean μ A f
  have hfm : MemLp (fun x ↦ f x - m) 2 (μ.restrict A) := hf.sub (memLp_const m)
  have hfm_sq : IntegrableOn (fun x ↦ (f x - m) ^ 2) A μ := hfm.integrable_sq
  have hcross : IntegrableOn (fun x ↦ 2 * (m - c) * (f x - m)) A μ :=
    (hfm.integrable one_le_two).const_mul (2 * (m - c))
  have hc_int : IntegrableOn (fun _ : E ↦ (m - c) ^ 2) A μ := integrableOn_const hA_top
  have hμreal : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' hA_top
  have hzero : ∫ x in A, (f x - m) ∂μ = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrableOn_const hA_top),
      setIntegral_const, smul_eq_mul]
    simp only [m, chanVeseMean_apply]; rw [mul_div_cancel₀ _ hμreal.ne', sub_self]
  have hsplit : ∀ x, (f x - c) ^ 2 = (f x - m) ^ 2 + 2 * (m - c) * (f x - m) + (m - c) ^ 2 :=
    fun _ ↦ by ring
  have hadd₁ : ∫ x in A, ((f x - m) ^ 2 + 2 * (m - c) * (f x - m) + (m - c) ^ 2) ∂μ =
      (∫ x in A, ((f x - m) ^ 2 + 2 * (m - c) * (f x - m)) ∂μ) + ∫ x in A, (m - c) ^ 2 ∂μ :=
    integral_add (hfm_sq.add hcross) hc_int
  have hadd₂ : ∫ x in A, ((f x - m) ^ 2 + 2 * (m - c) * (f x - m)) ∂μ =
      (∫ x in A, (f x - m) ^ 2 ∂μ) + ∫ x in A, 2 * (m - c) * (f x - m) ∂μ :=
    integral_add hfm_sq hcross
  simp_rw [hsplit]
  rw [hadd₁, hadd₂, integral_const_mul, hzero, mul_zero, add_zero, setIntegral_const, smul_eq_mul]

/-- Orthogonal variance decomposition for the two-phase Chan–Vese fitting energy around
`chanVeseMean μ S f` and `chanVeseMean μ (Ω \ S) f`. -/
theorem chanVeseTwoPhaseFitting_eq_optimal_add {Ω S : Set E} {f : E → ℝ} (hS : S ⊆ Ω)
    (hS_pos : 0 < μ S) (hS_top : μ S ≠ ⊤)
    (hSc_pos : 0 < μ (Ω \ S)) (hSc_top : μ (Ω \ S) ≠ ⊤)
    (hf : MemLp f 2 (μ.restrict Ω)) (c₁ c₂ : ℝ) :
    chanVeseTwoPhaseFitting μ Ω S f c₁ c₂ =
      chanVeseTwoPhaseFitting μ Ω S f (chanVeseMean μ S f) (chanVeseMean μ (Ω \ S) f) +
        μ.real S * (chanVeseMean μ S f - c₁) ^ 2 +
        μ.real (Ω \ S) * (chanVeseMean μ (Ω \ S) f - c₂) ^ 2 := by
  have hfS : MemLp f 2 (μ.restrict S) := hf.mono_measure (Measure.restrict_mono hS le_rfl)
  have hfSc : MemLp f 2 (μ.restrict (Ω \ S)) :=
    hf.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
  simp only [chanVeseTwoPhaseFitting_apply]
  rw [regionFitting_eq_mean_add hS_pos hS_top hfS c₁,
    regionFitting_eq_mean_add hSc_pos hSc_top hfSc c₂]; ring

/-- The region means `(chanVeseMean μ S f, chanVeseMean μ (Ω \ S) f)` minimize the two-phase
piecewise-constant Chan–Vese fitting energy over `(c₁, c₂) ∈ ℝ × ℝ`. -/
theorem chanVeseTwoPhaseFitting_optimal_le {Ω S : Set E} {f : E → ℝ} (hS : S ⊆ Ω)
    (hS_pos : 0 < μ S) (hS_top : μ S ≠ ⊤)
    (hSc_pos : 0 < μ (Ω \ S)) (hSc_top : μ (Ω \ S) ≠ ⊤)
    (hf : MemLp f 2 (μ.restrict Ω)) (c₁ c₂ : ℝ) :
    chanVeseTwoPhaseFitting μ Ω S f (chanVeseMean μ S f) (chanVeseMean μ (Ω \ S) f) ≤
      chanVeseTwoPhaseFitting μ Ω S f c₁ c₂ := by
  rw [chanVeseTwoPhaseFitting_eq_optimal_add hS hS_pos hS_top hSc_pos hSc_top hf c₁ c₂]
  have h₁ : 0 ≤ μ.real S * (chanVeseMean μ S f - c₁) ^ 2 := by positivity
  have h₂ : 0 ≤ μ.real (Ω \ S) * (chanVeseMean μ (Ω \ S) f - c₂) ^ 2 := by positivity
  linarith

/-- Uniqueness of the Chan–Vese optimal region constants over `(c₁, c₂) ∈ ℝ × ℝ`. -/
theorem chanVeseTwoPhaseFitting_eq_optimal_iff {Ω S : Set E} {f : E → ℝ} (hS : S ⊆ Ω)
    (hS_pos : 0 < μ S) (hS_top : μ S ≠ ⊤)
    (hSc_pos : 0 < μ (Ω \ S)) (hSc_top : μ (Ω \ S) ≠ ⊤)
    (hf : MemLp f 2 (μ.restrict Ω)) (c₁ c₂ : ℝ) :
    chanVeseTwoPhaseFitting μ Ω S f c₁ c₂ =
        chanVeseTwoPhaseFitting μ Ω S f (chanVeseMean μ S f) (chanVeseMean μ (Ω \ S) f) ↔
      c₁ = chanVeseMean μ S f ∧ c₂ = chanVeseMean μ (Ω \ S) f := by
  rw [chanVeseTwoPhaseFitting_eq_optimal_add hS hS_pos hS_top hSc_pos hSc_top hf c₁ c₂]
  have hμ₁ : 0 < μ.real S := ENNReal.toReal_pos hS_pos.ne' hS_top
  have hμ₂ : 0 < μ.real (Ω \ S) := ENNReal.toReal_pos hSc_pos.ne' hSc_top
  have h₁ : 0 ≤ μ.real S * (chanVeseMean μ S f - c₁) ^ 2 := by positivity
  have h₂ : 0 ≤ μ.real (Ω \ S) * (chanVeseMean μ (Ω \ S) f - c₂) ^ 2 := by positivity
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hz₁ : μ.real S * (chanVeseMean μ S f - c₁) ^ 2 = 0 := by linarith
  have hz₂ : μ.real (Ω \ S) * (chanVeseMean μ (Ω \ S) f - c₂) ^ 2 = 0 := by linarith
  rw [mul_eq_zero] at hz₁ hz₂
  exact ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp (hz₁.resolve_left hμ₁.ne'))).symm,
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (hz₂.resolve_left hμ₂.ne'))).symm⟩

private lemma setIntegral_mul_indicator_eq {Ω : Set E} {H : E → ℝ}
    (hHm : Measurable H) (hH : ∀ᵐ x ∂μ.restrict Ω, H x = 0 ∨ H x = 1) (g : E → ℝ) :
    ∫ x in Ω, g x * H x ∂μ = ∫ x in Ω ∩ {x | H x = 1}, g x ∂μ := by
  have hA : MeasurableSet {x : E | H x = 1} := hHm (MeasurableSet.singleton 1)
  have hae : (fun x ↦ g x * H x) =ᵐ[μ.restrict Ω] ({x : E | H x = 1}).indicator g := by
    filter_upwards [hH] with x hx
    rcases hx with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [integral_congr_ae hae, setIntegral_indicator hA]

private lemma setIntegral_mul_one_sub_indicator_eq {Ω : Set E} {H : E → ℝ}
    (hHm : Measurable H) (hH : ∀ᵐ x ∂μ.restrict Ω, H x = 0 ∨ H x = 1) (g : E → ℝ) :
    ∫ x in Ω, g x * (1 - H x) ∂μ = ∫ x in Ω \ (Ω ∩ {x | H x = 1}), g x ∂μ := by
  have hAc : MeasurableSet {x : E | H x = 1}ᶜ := (hHm (MeasurableSet.singleton 1)).compl
  have hdiff : Ω ∩ {x : E | H x = 1}ᶜ = Ω \ (Ω ∩ {x | H x = 1}) := by ext x; simp
  have hae : (fun x ↦ g x * (1 - H x)) =ᵐ[μ.restrict Ω] ({x : E | H x = 1}ᶜ).indicator g := by
    filter_upwards [hH] with x hx
    rcases hx with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [integral_congr_ae hae, setIntegral_indicator hAc, hdiff]

/-- Heaviside-indicator formulation (Eq. `(2.3)`, lines 115–116) of the Chan–Vese optimal region
constants and unique minimality for `∫_Ω (f - c₁)^2 H + ∫_Ω (f - c₂)^2 (1 - H)`. -/
theorem chanVeseHeavisideFitting_eq_optimal_iff {Ω : Set E} {H f : E → ℝ}
    (hHm : Measurable H) (hH : ∀ᵐ x ∂μ.restrict Ω, H x = 0 ∨ H x = 1)
    (hpos₁ : 0 < μ (Ω ∩ {x | H x = 1})) (htop₁ : μ (Ω ∩ {x | H x = 1}) ≠ ⊤)
    (hpos₂ : 0 < μ (Ω \ (Ω ∩ {x | H x = 1}))) (htop₂ : μ (Ω \ (Ω ∩ {x | H x = 1})) ≠ ⊤)
    (hf : MemLp f 2 (μ.restrict Ω)) (c₁ c₂ : ℝ) :
    let c₁Star := (∫ x in Ω, f x * H x ∂μ) / (∫ x in Ω, H x ∂μ)
    let c₂Star := (∫ x in Ω, f x * (1 - H x) ∂μ) / (∫ x in Ω, 1 - H x ∂μ)
    (∫ x in Ω, (f x - c₁) ^ 2 * H x ∂μ) + (∫ x in Ω, (f x - c₂) ^ 2 * (1 - H x) ∂μ) =
        (∫ x in Ω, (f x - c₁Star) ^ 2 * H x ∂μ) +
          (∫ x in Ω, (f x - c₂Star) ^ 2 * (1 - H x) ∂μ) ↔
      c₁ = c₁Star ∧ c₂ = c₂Star := by
  dsimp only
  set S := Ω ∩ {x | H x = 1}
  have hc₁ : (∫ x in Ω, f x * H x ∂μ) / (∫ x in Ω, H x ∂μ) = chanVeseMean μ S f := by
    have hden := setIntegral_mul_indicator_eq hHm hH (fun _ ↦ 1)
    simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at hden
    rw [setIntegral_mul_indicator_eq hHm hH f, hden, chanVeseMean_apply]
  have hc₂ : (∫ x in Ω, f x * (1 - H x) ∂μ) / (∫ x in Ω, 1 - H x ∂μ) =
      chanVeseMean μ (Ω \ S) f := by
    have hden := setIntegral_mul_one_sub_indicator_eq hHm hH (fun _ ↦ 1)
    simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at hden
    rw [setIntegral_mul_one_sub_indicator_eq hHm hH f, hden, chanVeseMean_apply]
  have hfit (a b : ℝ) :
      (∫ x in Ω, (f x - a) ^ 2 * H x ∂μ) + (∫ x in Ω, (f x - b) ^ 2 * (1 - H x) ∂μ) =
        chanVeseTwoPhaseFitting μ Ω S f a b := by
    rw [setIntegral_mul_indicator_eq hHm hH (fun x ↦ (f x - a) ^ 2),
      setIntegral_mul_one_sub_indicator_eq hHm hH (fun x ↦ (f x - b) ^ 2),
      chanVeseTwoPhaseFitting_apply]
  rw [hc₁, hc₂, hfit c₁ c₂, hfit]
  exact chanVeseTwoPhaseFitting_eq_optimal_iff inter_subset_left hpos₁ htop₁ hpos₂ htop₂ hf c₁ c₂

/-- Level-set mean-curvature divergence `div(∇φ / ‖∇φ‖)` of the normalized gradient field at `x`
(Eq. `(2.3)`, line 117; classical curvature when `∇ φ x ≠ 0`). -/
noncomputable def unitNormalDiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (φ : F → ℝ) (x : F) : ℝ :=
  LinearMap.trace ℝ F ((fderiv ℝ (fun y ↦ ‖∇ φ y‖⁻¹ • ∇ φ y) x : F →L[ℝ] F) : F →ₗ[ℝ] F)

lemma unitNormalDiv_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (φ : F → ℝ) :
    unitNormalDiv φ = fun x ↦
      LinearMap.trace ℝ F
        ((fderiv ℝ (fun y ↦ ‖∇ φ y‖⁻¹ • ∇ φ y) x : F →L[ℝ] F) : F →ₗ[ℝ] F) := by rfl

@[simp, grind =] lemma unitNormalDiv_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (φ : F → ℝ) (x : F) :
    unitNormalDiv φ x =
      LinearMap.trace ℝ F
        ((fderiv ℝ (fun y ↦ ‖∇ φ y‖⁻¹ • ∇ φ y) x : F →L[ℝ] F) : F →ₗ[ℝ] F) := by rfl

/-- Any affine signed-distance level-set function `y ↦ ⟪ν, y⟫_ℝ - c` has vanishing normalized
gradient divergence `unitNormalDiv = 0` everywhere (flat hyperplane interface). -/
theorem unitNormalDiv_inner_sub_const {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (ν : F) (c : ℝ) (x : F) :
    unitNormalDiv (fun y ↦ ⟪ν, y⟫_ℝ - c) x = 0 := by
  have hgrad : ∀ y : F, ∇ (fun z ↦ ⟪ν, z⟫_ℝ - c) y = ν := fun y ↦ by
    have h₁ : HasFDerivAt (fun z : F ↦ ⟪ν, z⟫_ℝ) (InnerProductSpace.toDual ℝ F ν) y :=
      (InnerProductSpace.toDual ℝ F ν).hasFDerivAt
    have h₂ : HasGradientAt (fun z : F ↦ ⟪ν, z⟫_ℝ - c) ν y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa using h₁.sub_const c
    exact h₂.gradient
  simp_rw [unitNormalDiv_apply, hgrad, fderiv_const_apply,
    ContinuousLinearMap.toLinearMap_zero, map_zero]

/-- Chan–Vese level-set evolution velocity (Eq. `(2.3)`, line 117):
`δ(φ(x)) [γ · curv(x) - (f(x) - c₁)² + (f(x) - c₂)²]`. -/
def chanVeseVelocity {F : Type*} (γ c₁ c₂ : ℝ) (δH : ℝ → ℝ) (curv f φ : F → ℝ) (x : F) : ℝ :=
  δH (φ x) * (γ * curv x - (f x - c₁) ^ 2 + (f x - c₂) ^ 2)

lemma chanVeseVelocity_def {F : Type*} (γ c₁ c₂ : ℝ) (δH : ℝ → ℝ) (curv f φ : F → ℝ) :
    chanVeseVelocity γ c₁ c₂ δH curv f φ = fun x ↦
      δH (φ x) * (γ * curv x - (f x - c₁) ^ 2 + (f x - c₂) ^ 2) := by rfl

@[simp, grind =] lemma chanVeseVelocity_apply {F : Type*} (γ c₁ c₂ : ℝ) (δH : ℝ → ℝ)
    (curv f φ : F → ℝ) (x : F) :
    chanVeseVelocity γ c₁ c₂ δH curv f φ x =
      δH (φ x) * (γ * curv x - (f x - c₁) ^ 2 + (f x - c₂) ^ 2) := by rfl

/-- At `γ = 0`, `chanVeseVelocity` reduces to the pure data-fitting velocity
`-(((f x - c₁)² - (f x - c₂)²) * δH (φ x))`. -/
theorem chanVeseVelocity_zero_gamma {F : Type*} (c₁ c₂ : ℝ) (δH : ℝ → ℝ)
    (curv f φ : F → ℝ) (x : F) :
    chanVeseVelocity 0 c₁ c₂ δH curv f φ x = -(((f x - c₁) ^ 2 - (f x - c₂) ^ 2) * δH (φ x)) := by
  rw [chanVeseVelocity_apply]; ring

/-- Pointwise regularized Heaviside two-phase Chan–Vese fitting integrand
`(f x - c₁)² H_ε(s) + (f x - c₂)² (1 - H_ε(s))`. -/
def chanVeseRegularizedIntegrand {F : Type*} (c₁ c₂ : ℝ) (Hε : ℝ → ℝ) (f : F → ℝ)
    (x : F) (s : ℝ) : ℝ :=
  (f x - c₁) ^ 2 * Hε s + (f x - c₂) ^ 2 * (1 - Hε s)

lemma chanVeseRegularizedIntegrand_def {F : Type*} (c₁ c₂ : ℝ) (Hε : ℝ → ℝ) (f : F → ℝ) (x : F) :
    chanVeseRegularizedIntegrand c₁ c₂ Hε f x = fun s ↦
      (f x - c₁) ^ 2 * Hε s + (f x - c₂) ^ 2 * (1 - Hε s) := by rfl

@[simp, grind =] lemma chanVeseRegularizedIntegrand_apply {F : Type*} (c₁ c₂ : ℝ) (Hε : ℝ → ℝ)
    (f : F → ℝ) (x : F) (s : ℝ) :
    chanVeseRegularizedIntegrand c₁ c₂ Hε f x s =
      (f x - c₁) ^ 2 * Hε s + (f x - c₂) ^ 2 * (1 - Hε s) := by rfl

/-- Derivative of the pointwise regularized Heaviside fitting integrand with respect to the
level-set value `s`. -/
theorem hasDerivAt_chanVeseRegularizedIntegrand {F : Type*} (c₁ c₂ : ℝ) {Hε δH : ℝ → ℝ}
    (f : F → ℝ) (x : F) {s : ℝ} (hH : HasDerivAt Hε (δH s) s) :
    HasDerivAt (chanVeseRegularizedIntegrand c₁ c₂ Hε f x)
      (((f x - c₁) ^ 2 - (f x - c₂) ^ 2) * δH s) s := by
  have h₁ : HasDerivAt (fun r ↦ (f x - c₁) ^ 2 * Hε r) ((f x - c₁) ^ 2 * δH s) s :=
    hH.const_mul ((f x - c₁) ^ 2)
  have h₂ : HasDerivAt (fun r ↦ (f x - c₂) ^ 2 * (1 - Hε r)) ((f x - c₂) ^ 2 * (-δH s)) s :=
    (hH.const_sub (1 : ℝ)).const_mul ((f x - c₂) ^ 2)
  convert h₁.add h₂ using 1
  · ext r; simp [chanVeseRegularizedIntegrand_apply]
  · ring

/-- Moving `φ x` in the Chan–Vese data-fitting velocity direction
`-(((f x - c₁)² - (f x - c₂)²) * δH (φ x))` (Eq. `(2.3)`, line 117) strictly decreases the
pointwise regularized Heaviside fitting integrand whenever `0 < δH (φ x)` and
`(f x - c₁)² ≠ (f x - c₂)²`. -/
theorem chanVeseRegularizedIntegrand_strict_descent {F : Type*} {c₁ c₂ : ℝ}
    {Hε δH : ℝ → ℝ} {f φ : F → ℝ} {x : F}
    (hH : HasDerivAt Hε (δH (φ x)) (φ x)) (hδ : 0 < δH (φ x))
    (hne : (f x - c₁) ^ 2 ≠ (f x - c₂) ^ 2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      chanVeseRegularizedIntegrand c₁ c₂ Hε f x
          (φ x + t * (-(((f x - c₁) ^ 2 - (f x - c₂) ^ 2) * δH (φ x)))) <
        chanVeseRegularizedIntegrand c₁ c₂ Hε f x (φ x) := by
  set d := ((f x - c₁) ^ 2 - (f x - c₂) ^ 2) * δH (φ x)
  have hd_ne : d ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hδ.ne'
  have hd_neg : -(d * d) < 0 := neg_lt_zero.mpr (mul_self_pos.mpr hd_ne)
  have hinner : HasDerivAt (fun t : ℝ ↦ φ x + t * (-d)) (-d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-d)).const_add (φ x)
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ chanVeseRegularizedIntegrand c₁ c₂ Hε f x (φ x + t * (-d)))
      (-(d * d)) 0 := by
    have h0 : φ x + (0 : ℝ) * (-d) = φ x := by ring
    have hg := hasDerivAt_chanVeseRegularizedIntegrand c₁ c₂ f x (h0.symm ▸ hH)
    convert hg.comp (0 : ℝ) hinner using 1
    · ext t; rfl
    · simp [d]
  have hsub_nhds : (Ioi (0 : ℝ)) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
  have hev := (hcomp.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub_nhds)).eventually
    (gt_mem_nhds hd_neg)
  filter_upwards [hev, self_mem_nhdsWithin] with t hslope (ht : 0 < t)
  simp only [zero_add, zero_mul, add_zero, smul_eq_mul] at hslope
  have hmul := mul_lt_mul_of_pos_left hslope ht
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, mul_zero] at hmul
  linarith

end ChanVese

section CaiChanZeng

/-- For any `u ∈ W^{1,2}(Ω)` on `Ω ⊆ ℝ²` and any edge set `Γ ⊆ ℝ²` of finite 1-dimensional
Hausdorff length `μH[1] Γ < ⊤`, `∫_Γ ‖W1p.gradient u‖² dx = 0` (Section 2.4, line 173). -/
theorem setIntegral_norm_gradient_sq_eq_zero_of_hausdorffMeasure_one_lt_top
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : W1p volume Ω 2)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ : μH[1] Γ < ⊤) :
    ∫ x in Γ, ‖W1p.gradient u x‖ ^ 2 ∂volume = 0 := by
  rw [Measure.restrict_eq_zero.mpr (volume_eq_zero_of_hausdorffMeasure_one_lt_top hΓ),
    integral_zero_measure]

/-- For any `u ∈ W^{1,2}(Ω)` on `Ω ⊆ ℝ²` and any edge set `Γ ⊆ ℝ²` of finite length `μH[1] Γ < ⊤`,
`∫_{Ω \ Γ} ‖W1p.gradient u‖² dx = ∫_Ω ‖W1p.gradient u‖² dx` (Section 2.4, line 173). -/
theorem setIntegral_sdiff_norm_gradient_sq_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (u : W1p volume Ω 2)
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hΓ : μH[1] Γ < ⊤) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))) \ Γ, ‖W1p.gradient u x‖ ^ 2 ∂volume =
      ∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂volume := by
  rw [restrict_sdiff_eq_of_measure_zero (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (volume_eq_zero_of_hausdorffMeasure_one_lt_top hΓ)]

section SobolevFunctional
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `u ∈ W^{1,2}(Ω)`, the De Giorgi total variation `totalVariationOn μ Ω (W1p.value u)` equals
`∫⁻ x in Ω, ‖W1p.gradient u x‖ₑ ∂μ` (`∫_Ω |∇u| dx` in Eq. `(2.7)`). -/
theorem totalVariationOn_value_eq_setLIntegral_gradient
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (u : W1p μ Ω 2) :
    totalVariationOn μ Ω (W1p.value u) = ∫⁻ x in Ω, ‖W1p.gradient u x‖ₑ ∂μ := by
  rw [(W1p.hasWeakFDerivOn u).totalVariationOn_eq_setLIntegral_enorm]
  refine setLIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  rw [← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]

/-- Cai–Chan–Zeng convex variant of the Mumford–Shah energy (Eq. `(2.7)`, line 166) on
`u ∈ W^{1,2}(Ω)` with bounded linear blurring operator `A` and data `f ∈ L²(Ω)`:
`‖f - A u‖²_{L²(Ω)} + λ ∫_Ω ‖∇u‖² dμ + γ |Du|(Ω)`. -/
noncomputable def caiChanZengEnergy (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (A : Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
    (f : Lp ℝ 2 (μ.restrict Ω)) (lam γ : ℝ) (u : W1p μ Ω 2) : ℝ≥0∞ :=
  ENNReal.ofReal (‖f - A (W1p.value u)‖ ^ 2 + lam * ∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂μ) +
    ENNReal.ofReal γ * totalVariationOn μ Ω (W1p.value u)

lemma caiChanZengEnergy_def (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (A : Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
    (f : Lp ℝ 2 (μ.restrict Ω)) (lam γ : ℝ) :
    caiChanZengEnergy μ Ω A f lam γ = fun u ↦
      ENNReal.ofReal (‖f - A (W1p.value u)‖ ^ 2 + lam * ∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂μ) +
        ENNReal.ofReal γ * totalVariationOn μ Ω (W1p.value u) := by rfl

@[simp, grind =] lemma caiChanZengEnergy_apply (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    (A : Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
    (f : Lp ℝ 2 (μ.restrict Ω)) (lam γ : ℝ) (u : W1p μ Ω 2) :
    caiChanZengEnergy μ Ω A f lam γ u =
      ENNReal.ofReal (‖f - A (W1p.value u)‖ ^ 2 + lam * ∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂μ) +
        ENNReal.ofReal γ * totalVariationOn μ Ω (W1p.value u) := by rfl

private lemma norm_sq_combo_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (x y : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq

omit [FiniteDimensional ℝ E] in
private lemma smoothPart_convexCombo_le {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (A : Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
    (f : Lp ℝ 2 (μ.restrict Ω)) {lam : ℝ} (hlam : 0 ≤ lam) (u v : W1p μ Ω 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖f - A (W1p.value (a • u + b • v))‖ ^ 2 +
        lam * (∫ x in Ω, ‖W1p.gradient (a • u + b • v) x‖ ^ 2 ∂μ) ≤
      a * (‖f - A (W1p.value u)‖ ^ 2 + lam * ∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂μ) +
        b * (‖f - A (W1p.value v)‖ ^ 2 + lam * ∫ x in Ω, ‖W1p.gradient v x‖ ^ 2 ∂μ) := by
  have hval : W1p.value (a • u + b • v) = a • W1p.value u + b • W1p.value v := by
    simp only [← W1p.valueL_apply, map_add, map_smul]
  have hgrad : W1p.gradient (a • u + b • v) = a • W1p.gradient u + b • W1p.gradient v := by
    simp only [← W1p.gradientL_apply, map_add, map_smul]
  have hres : f - A (W1p.value (a • u + b • v)) =
      a • (f - A (W1p.value u)) + b • (f - A (W1p.value v)) := by
    rw [hval, map_add, map_smul, map_smul, smul_sub, smul_sub]
    have hf : f = a • f + b • f := by rw [← add_smul, hab, one_smul]
    nth_rw 1 [hf]; abel
  have h₁ : ‖f - A (W1p.value (a • u + b • v))‖ ^ 2 ≤
      a * ‖f - A (W1p.value u)‖ ^ 2 + b * ‖f - A (W1p.value v)‖ ^ 2 := by
    rw [hres]; exact norm_sq_combo_le _ _ ha hb hab
  have h₂ : (∫ x in Ω, ‖W1p.gradient (a • u + b • v) x‖ ^ 2 ∂μ) ≤
      a * (∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂μ) + b * (∫ x in Ω, ‖W1p.gradient v x‖ ^ 2 ∂μ) := by
    rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, hgrad]
    exact norm_sq_combo_le _ _ ha hb hab
  have h₂' := mul_le_mul_of_nonneg_left h₂ hlam
  linarith

private lemma totalVariationOn_value_combo_le {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (u v : W1p μ Ω 2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    totalVariationOn μ Ω (W1p.value (a • u + b • v)) ≤
      ENNReal.ofReal a * totalVariationOn μ Ω (W1p.value u) +
        ENNReal.ofReal b * totalVariationOn μ Ω (W1p.value v) := by
  have hae : (W1p.value (a • u + b • v) : E → ℝ) =ᵐ[μ.restrict Ω]
      a • (W1p.value u : E → ℝ) + b • (W1p.value v : E → ℝ) := by
    refine (W1p.value_add_ae (a • u) (b • v)).trans ?_
    exact (W1p.value_smul_ae a u).add (W1p.value_smul_ae b v)
  have hloc : LocallyIntegrableOn (a • (W1p.value u : E → ℝ)) Ω μ :=
    ((W1p.hasWeakFDerivOn u).locallyIntegrableOn).smul a
  rw [totalVariationOn_congr_ae hae]
  exact (totalVariationOn_add_le hloc).trans_eq
    (by rw [totalVariationOn_smul_of_nonneg ha, totalVariationOn_smul_of_nonneg hb])

/-- Convexity inequality for `caiChanZengEnergy` (Eq. `(2.7)`) on convex combinations in
`W^{1,2}(Ω)` when `0 ≤ lam`. -/
theorem caiChanZengEnergy_convexCombo_le {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (A : Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
    (f : Lp ℝ 2 (μ.restrict Ω)) {lam : ℝ} (hlam : 0 ≤ lam) (γ : ℝ)
    (u v : W1p μ Ω 2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    caiChanZengEnergy μ Ω A f lam γ (a • u + b • v) ≤
      ENNReal.ofReal a * caiChanZengEnergy μ Ω A f lam γ u +
        ENNReal.ofReal b * caiChanZengEnergy μ Ω A f lam γ v := by
  have hSu : 0 ≤ ‖f - A (W1p.value u)‖ ^ 2 + lam * ∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂μ :=
    add_nonneg (sq_nonneg _) (mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _))
  have hSv : 0 ≤ ‖f - A (W1p.value v)‖ ^ 2 + lam * ∫ x in Ω, ‖W1p.gradient v x‖ ^ 2 ∂μ :=
    add_nonneg (sq_nonneg _) (mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsm := ENNReal.ofReal_le_ofReal (smoothPart_convexCombo_le A f hlam u v ha hb hab)
  rw [ENNReal.ofReal_add (mul_nonneg ha hSu) (mul_nonneg hb hSv),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb] at hsm
  have htv := mul_le_mul_of_nonneg_left (totalVariationOn_value_combo_le u v ha hb)
    (zero_le (a := ENNReal.ofReal γ))
  calc caiChanZengEnergy μ Ω A f lam γ (a • u + b • v)
      ≤ (ENNReal.ofReal a *
            ENNReal.ofReal (‖f - A (W1p.value u)‖ ^ 2 +
              lam * ∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂μ) +
          ENNReal.ofReal b *
            ENNReal.ofReal (‖f - A (W1p.value v)‖ ^ 2 +
              lam * ∫ x in Ω, ‖W1p.gradient v x‖ ^ 2 ∂μ)) +
        ENNReal.ofReal γ *
          (ENNReal.ofReal a * totalVariationOn μ Ω (W1p.value u) +
            ENNReal.ofReal b * totalVariationOn μ Ω (W1p.value v)) :=
        add_le_add hsm htv
    _ = ENNReal.ofReal a * caiChanZengEnergy μ Ω A f lam γ u +
        ENNReal.ofReal b * caiChanZengEnergy μ Ω A f lam γ v := by
        simp only [caiChanZengEnergy_apply]; ring

/-- On any finite-measure open domain `Ω` (`μ Ω ≠ ⊤`, e.g. bounded `Ω ⊆ ℝ²`), every
`u ∈ W^{1,2}(Ω)` has finite total variation and finite `caiChanZengEnergy`. -/
theorem caiChanZengEnergy_lt_top {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (hΩ : μ Ω ≠ ⊤) (A : Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
    (f : Lp ℝ 2 (μ.restrict Ω)) (lam γ : ℝ) (u : W1p μ Ω 2) :
    caiChanZengEnergy μ Ω A f lam γ u < ⊤ := by
  let _ : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ.lt_top⟩
  have hg_int : IntegrableOn (fun x ↦ innerSL ℝ (W1p.gradient u x)) Ω μ :=
    ContinuousLinearMap.integrable_comp (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
      ((Lp.memLp (W1p.gradient u)).integrable one_le_two)
  have htv_lt : totalVariationOn μ Ω (W1p.value u) < ⊤ :=
    (W1p.hasWeakFDerivOn u).totalVariationOn_lt_top_iff_integrableOn.mpr hg_int
  rw [caiChanZengEnergy_apply]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top htv_lt⟩

/-- Exact real-valued expression of `(caiChanZengEnergy μ Ω A f lam γ u).toReal` on a
finite-measure open domain `Ω` when `0 ≤ lam` and `0 ≤ γ`. -/
theorem caiChanZengEnergy_toReal_eq {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (hΩ : μ Ω ≠ ⊤) (A : Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
    (f : Lp ℝ 2 (μ.restrict Ω)) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) (u : W1p μ Ω 2) :
    (caiChanZengEnergy μ Ω A f lam γ u).toReal =
      ‖f - A (W1p.value u)‖ ^ 2 + lam * (∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂μ) +
        γ * (totalVariationOn μ Ω (W1p.value u)).toReal := by
  have hlt := caiChanZengEnergy_lt_top hΩ A f lam γ u
  rw [caiChanZengEnergy_apply] at hlt ⊢
  have hne₂ : ENNReal.ofReal γ * totalVariationOn μ Ω (W1p.value u) ≠ ⊤ :=
    ((ENNReal.add_lt_top.mp hlt).2).ne
  have hS : 0 ≤ ‖f - A (W1p.value u)‖ ^ 2 + lam * ∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂μ :=
    add_nonneg (sq_nonneg _) (mul_nonneg hlam (integral_nonneg fun _ ↦ sq_nonneg _))
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hne₂, ENNReal.toReal_ofReal hS,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ]

/-- Real nonnegativity of the Cai–Chan–Zeng objective (Eq. `(2.7)`) when `0 ≤ lam` and `0 ≤ γ`. -/
theorem caiChanZengEnergy_toReal_nonneg {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (hΩ : μ Ω ≠ ⊤) (A : Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
    (f : Lp ℝ 2 (μ.restrict Ω)) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) (u : W1p μ Ω 2) :
    0 ≤ ‖f - A (W1p.value u)‖ ^ 2 + lam * (∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂μ) +
      γ * (totalVariationOn μ Ω (W1p.value u)).toReal := by
  rw [← caiChanZengEnergy_toReal_eq hΩ A f hlam hγ u]
  exact ENNReal.toReal_nonneg

/-- Global convexity `ConvexOn ℝ univ` of the real-valued Cai–Chan–Zeng functional (Eq. `(2.7)`)
on `W^{1,2}(Ω)` when `μ Ω ≠ ⊤`, `0 ≤ lam`, and `0 ≤ γ`. -/
theorem convexOn_toReal_caiChanZengEnergy {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (hΩ : μ Ω ≠ ⊤) (A : Lp ℝ 2 (μ.restrict Ω) →L[ℝ] Lp ℝ 2 (μ.restrict Ω))
    (f : Lp ℝ 2 (μ.restrict Ω)) {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) :
    ConvexOn ℝ univ (fun u : W1p μ Ω 2 ↦
      ‖f - A (W1p.value u)‖ ^ 2 + lam * (∫ x in Ω, ‖W1p.gradient u x‖ ^ 2 ∂μ) +
        γ * (totalVariationOn μ Ω (W1p.value u)).toReal) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp_rw [← caiChanZengEnergy_toReal_eq hΩ A f hlam hγ]
  have hle := caiChanZengEnergy_convexCombo_le A f hlam γ u v ha hb hab
  have hne₁ : ENNReal.ofReal a * caiChanZengEnergy μ Ω A f lam γ u ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (caiChanZengEnergy_lt_top hΩ A f lam γ u).ne
  have hne₂ : ENNReal.ofReal b * caiChanZengEnergy μ Ω A f lam γ v ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (caiChanZengEnergy_lt_top hΩ A f lam γ v).ne
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne₁, hne₂⟩) hle
  rw [ENNReal.toReal_add hne₁ hne₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at htr
  simpa [smul_eq_mul] using htr

end SobolevFunctional

end CaiChanZeng

end Papers.arxiv_1605_09116
