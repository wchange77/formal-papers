module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zea, Marco Laudato, Joakim Andén, "A
   boostlet transform for wave-based acoustic signal processing in space-time", arXiv:2403.11362
   (v1), https://arxiv.org/abs/2403.11362, DOI: https://doi.org/10.1016/j.sigpro.2026.110528.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11362.Admissibility
public import Papers.arxiv_2403_11362.MeyerConstruction

/-!
# Boostlet Scaling Multiplier and Scale-Truncated Reproducing Formula

This module formalizes Section 3.3 (Definition 3.5, Theorem 3.2, and Remark 3.2) of Zea, Laudato,
and Andén (`arXiv:2403.11362v1`):

* Definition 3.5 (`truncatedConeFreqIntegral`, `IsL2BoostletScalingFunction`,
  `IsBoostletScalingMultiplier`): the scale-truncated directional admissibility integral
  $\Delta^\Omega(\xi) = \int_0^\Omega \int_{\mathbb{R}} (|\hat{\psi}(M_{a,\theta}^\top \xi)|^2 +
  |\hat{\psi}^*(M_{a,\theta}^\top \xi)|^2)\,a^{-1}\,\mathrm{d}\theta\,\mathrm{d}a$ (Eq. 28) and
  the scaling-filter condition $|\widehat{\Phi}(\xi)|^2 + \Delta^\Omega(\xi) = 1$ (Eq. 29).
* Non-existence of an $L^2(\mathbb{R}^2)$ scaling function
  (`erratum_no_l2_boostlet_scaling_function`): for any admissible mother boostlet $\psi$ and scale
  $\Omega > 0$, no $\phi \in L^2(\mathbb{R}^2)$ satisfies
  $|\hat{\phi}(\xi)|^2 + \Delta^\Omega(\xi) = 1$ almost everywhere, because $\{0 < a(\xi) < r\}$
  has infinite area in $\mathbb{R}^2$ along the light-cone asymptotes $k = \pm\omega$. Instead, a
  scaling filter defines a bounded $L^\infty(\mathbb{R}^2)$ Fourier multiplier
  (`IsBoostletScalingMultiplier`, `exists_scalingMultiplier_of_admissible`).
* Space-time translation $\phi_\tau(\varsigma) = \phi(\varsigma - \tau)$ (`translateAtom`,
  `translateLp`, Eq. 30) and its spatial Plancherel identity
  `integrable_and_integral_norm_sq_inner_translateLp`.
* Remark 3.2 (`scalingEnergyIdentity`): $L^2$-isometry of the scale-truncated continuous boostlet
  transform supplemented by the low-pass scaling multiplier operator `scalingMultiplierOp`.
* Theorem 3.2 (`thm_scaling_function`): weak $L^2$ reproducing formula (Eq. 31) recovering
  $\langle f, h\rangle_{L^2(\mathbb{R}^2)}$ from the low-pass scaling multiplier term and the
  continuous boostlet coefficients at scales $a \in (0, \Omega)$.
-/

public section

open MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal FourierTransform Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2403_11362

/-! ### Definition 3.5: Scale-Truncated Integral $\Delta^\Omega(\xi)$ and Scaling Multipliers -/

/-- Parameter domain $(0, \Omega) \times \mathbb{R} \times \mathbb{R}^2$ for the scale-truncated
continuous boostlet transform
($a \in (0, \Omega)$, $\theta \in \mathbb{R}$, $\tau \in \mathbb{R}^2$). -/
def truncatedBoostletParamSet (Ω : ℝ) : Set BoostletParamSpace :=
  Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ) ×ˢ (univ : Set SpaceTime)

theorem measurableSet_truncatedBoostletParamSet (Ω : ℝ) :
    MeasurableSet (truncatedBoostletParamSet Ω) :=
  measurableSet_Ioo.prod (MeasurableSet.univ.prod MeasurableSet.univ)

/-- Definition 3.5 (Eq. 28): truncated directional scale-boost integral
$\Delta^\Omega(\xi) = \int_{(0, \Omega) \times \mathbb{R}}
\left(|\hat{\psi}(M_{a,\theta}^\top \xi)|^2 + |\hat{\psi}^*(M_{a,\theta}^\top \xi)|^2\right)
\frac{\mathrm{d}a\,\mathrm{d}\theta}{a}$. -/
noncomputable def truncatedConeFreqIntegral (ψ : SpaceTime → ℂ) (Ω : ℝ) (ξ : SpaceTime) : ℝ :=
  ∫ q : ℝ × ℝ in Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ),
    (‖𝓕 ψ (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
      ‖𝓕 (farFieldFlip ψ) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) / q.1

/-- Literal $L^2(\mathbb{R}^2)$ scaling-function predicate from Definition 3.5 (Eq. 29):
$\phi \in L^2(\mathbb{R}^2)$ satisfies $|\hat{\phi}(\xi)|^2 + \Delta^\Omega(\xi) = 1$ a.e.
As proved in `erratum_no_l2_boostlet_scaling_function`, this $L^2$ requirement has no solutions for
any admissible mother boostlet $\psi$ and scale $\Omega > 0$. -/
def IsL2BoostletScalingFunction (ψ_fn φ_fn : SpaceTime → ℂ) (hφ_lp : MemLp φ_fn 2 volume)
    (Ω : ℝ) : Prop :=
  0 < Ω ∧
    (∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime),
      IntegrableOn
        (fun q : ℝ × ℝ ↦
          (‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
            ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) / q.1)
        (Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ)) (volume.prod volume) ∧
      ‖(𝓕 (hφ_lp.toLp φ_fn) : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 +
        truncatedConeFreqIntegral ψ_fn Ω ξ = 1)

/-- Repaired Definition 3.5 (Eq. 29): a bounded Fourier-domain scaling multiplier
$\widehat{\Phi} \in L^\infty(\mathbb{R}^2)$ associated with $\psi$ at scale $\Omega > 0$ satisfies
$|\widehat{\Phi}(\xi)|^2 + \Delta^\Omega(\xi) = 1$ for almost every $\xi \in \mathbb{R}^2$. -/
def IsBoostletScalingMultiplier (ψ_fn Φhat : SpaceTime → ℂ) (Ω : ℝ) : Prop :=
  0 < Ω ∧ MemLp Φhat ⊤ volume ∧
    (∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime),
      IntegrableOn
        (fun q : ℝ × ℝ ↦
          (‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
            ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) / q.1)
        (Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ)) (volume.prod volume) ∧
      ‖Φhat ξ‖ ^ 2 + truncatedConeFreqIntegral ψ_fn Ω ξ = 1)

private lemma continuous_fourier_of_integrable {g : SpaceTime → ℂ} (hg : Integrable g volume) :
    Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hg

private lemma integrable_farFieldFlip_sf {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) :
    Integrable (farFieldFlip ψ_fn) volume := by
  have hemb : MeasurableEmbedding swapST := swapST.toHomeomorph.measurableEmbedding
  have hcomp : farFieldFlip ψ_fn = ψ_fn ∘ swapST := by ext ς; rw [farFieldFlip_apply]; rfl
  rw [hcomp, ← hemb.integrable_map_iff, map_swapST_volume]
  exact hψ_int

private lemma truncatedConeFreqIntegral_eq_posNearFieldCone
    {ψ_fn : SpaceTime → ℂ} (hcone : ∀ η ∈ farFieldCone, 𝓕 ψ_fn η = 0)
    (Ω : ℝ) {ξ : SpaceTime} (hξ : ξ ∈ posNearFieldCone) :
    truncatedConeFreqIntegral ψ_fn Ω ξ =
      ∫ q : ℝ × ℝ in Ioo (0 : ℝ) (coneScale ξ * Ω) ×ˢ (univ : Set ℝ),
        ‖𝓕 ψ_fn (coneInverse q)‖ ^ 2 / q.1 := by
  have hc_pos : 0 < coneScale ξ := by
    rcases hξ with ⟨hk, hω⟩
    rw [abs_lt] at hω
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hnear : ξ ∈ nearFieldCone := by
    rcases hξ with ⟨hk, hω⟩
    rw [nearFieldCone_def, Set.mem_ofPred_eq, abs_of_pos hk]
    exact hω
  have hterm_eq : ∀ q ∈ Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ),
      (‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
        ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) / q.1 =
      ‖𝓕 ψ_fn (coneInverse (coneScale ξ * q.1, coneBoost ξ - q.2))‖ ^ 2 / q.1 := by
    intro q hq
    simp only [mem_prod, mem_Ioo, mem_univ, and_true] at hq
    have ha_pos : 0 < q.1 := hq.1
    have hact_near : matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ ∈ nearFieldCone := by
      rw [dilationBoostMatrix_transpose]
      exact dilationBoost_mem_nearFieldCone ha_pos.ne' q.2 hnear
    have hswap_far : swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) ∈ farFieldCone :=
      swapST_mem_farFieldCone_iff.mpr hact_near
    rw [fourier_farFieldFlip, hcone _ hswap_far, norm_zero, zero_pow two_ne_zero, add_zero]
    have hact_pos : matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ ∈ posNearFieldCone := by
      rw [dilationBoostMatrix_transpose]
      exact dilationBoost_mem_posNearFieldCone ha_pos q.2 hξ
    have hinv : matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ =
        coneInverse (coneScale ξ * q.1, coneBoost ξ - q.2) := by
      have hsc : coneScale (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) = coneScale ξ * q.1 := by
        rw [dilationBoostMatrix_transpose, coneScale_dilationBoost ha_pos q.2 ξ, mul_comm]
      have hbo : coneBoost (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) = coneBoost ξ - q.2 := by
        rw [dilationBoostMatrix_transpose]
        exact coneBoost_dilationBoost ha_pos q.2 hξ
      rw [← hsc, ← hbo]
      exact (coneInverse_coneScale_coneBoost hact_pos).symm
    rw [hinv]
  unfold truncatedConeFreqIntegral
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) hterm_eq]
  let S₀ : Set SpaceTime := {η : SpaceTime | 0 < η 0 ∧ η 0 < Ω}
  let S₁ : Set SpaceTime := {η : SpaceTime | 0 < η 0 ∧ η 0 < coneScale ξ * Ω}
  have hS₀_meas : MeasurableSet S₀ :=
    (measurableSet_lt measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_lt
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable measurable_const)
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_lt
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable measurable_const)
  let ΦST : SpaceTime → SpaceTime := fun η ↦ mkST (coneScale ξ * η 0) (coneBoost ξ - η 1)
  let DΦST : SpaceTime →L[ℝ] SpaceTime :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then (coneScale ξ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        else -EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hΦST_deriv : ∀ η : SpaceTime, HasFDerivAt ΦST DΦST η := by
    intro η
    have h0 : HasFDerivAt (fun ζ : SpaceTime ↦ coneScale ξ * ζ 0)
        ((coneScale ξ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) η :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (coneScale ξ)
    have h1 : HasFDerivAt (fun ζ : SpaceTime ↦ coneBoost ξ - ζ 1)
        (-EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) η :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_sub (coneBoost ξ)
    have hpi : HasFDerivAt (fun ζ : SpaceTime ↦ fun i : Fin 2 ↦
        if i = 0 then coneScale ξ * ζ 0 else coneBoost ξ - ζ 1)
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then (coneScale ξ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          else -EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) η := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · exact h0
      · exact h1
    have hcomp :=
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt).comp η hpi
    have hfun_eq :
        (⇑(WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv ∘
          fun ζ : SpaceTime ↦ fun i : Fin 2 ↦
            if i = 0 then coneScale ξ * ζ 0 else coneBoost ξ - ζ 1) = ΦST := by
      ext ζ : 1
      apply spaceTime_ext <;> rfl
    rw [← hfun_eq]
    exact hcomp
  have hDΦST_det : DΦST.det = -(coneScale ξ) := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    have h00 : LinearMap.toMatrix b b (DΦST : SpaceTime →ₗ[ℝ] SpaceTime) 0 0 = coneScale ξ := by
      simp [b, LinearMap.toMatrix_apply, DΦST]
    have h01 : LinearMap.toMatrix b b (DΦST : SpaceTime →ₗ[ℝ] SpaceTime) 0 1 = 0 := by
      simp [b, LinearMap.toMatrix_apply, DΦST]
    have h10 : LinearMap.toMatrix b b (DΦST : SpaceTime →ₗ[ℝ] SpaceTime) 1 0 = 0 := by
      simp [b, LinearMap.toMatrix_apply, DΦST]
    have h11 : LinearMap.toMatrix b b (DΦST : SpaceTime →ₗ[ℝ] SpaceTime) 1 1 = -1 := by
      simp [b, LinearMap.toMatrix_apply, DΦST]
    rw [Matrix.det_fin_two, h00, h01, h10, h11]
    ring
  have hΦST_inj : InjOn ΦST S₀ := by
    intro η₁ _ η₂ _ heq
    have h0 : η₁ 0 = η₂ 0 := by
      have := congrArg (fun ζ : SpaceTime ↦ ζ 0) heq
      simp only [ΦST, mkST_zero] at this
      exact mul_left_cancel₀ hc_pos.ne' this
    have h1 : η₁ 1 = η₂ 1 := by
      have := congrArg (fun ζ : SpaceTime ↦ ζ 1) heq
      simp only [ΦST, mkST_one] at this
      exact sub_right_injective this
    exact spaceTime_ext h0 h1
  have hΦST_img : ΦST '' S₀ = S₁ := by
    ext ζ
    simp only [ΦST, S₀, S₁, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨η, ⟨h1, h2⟩, rfl⟩
      simp only [mkST_zero]
      exact ⟨mul_pos hc_pos h1, (mul_lt_mul_iff_of_pos_left hc_pos).mpr h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨mkST ((coneScale ξ)⁻¹ * ζ 0) (coneBoost ξ - ζ 1), ?_, ?_⟩
      · simp only [mkST_zero]
        refine ⟨mul_pos (inv_pos.mpr hc_pos) h1, ?_⟩
        rw [inv_mul_eq_div, div_lt_iff₀ hc_pos, mul_comm]
        exact h2
      · apply spaceTime_ext
        · simp [mkST_zero, mul_inv_cancel_left₀ hc_pos.ne']
        · simp [mkST_one]
  have hpre₀ : prodMeasEquivSpaceTime ⁻¹' S₀ = Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ) := by
    ext q
    simp [S₀, prodMeasEquivSpaceTime_apply]
  have hmap₀ : Measure.map prodMeasEquivSpaceTime
      ((volume.prod volume).restrict (Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ))) =
      (volume : Measure SpaceTime).restrict S₀ := by
    rw [← hpre₀, ← prodMeasEquivSpaceTime.measurableEmbedding.restrict_map,
      measurePreserving_prodMeasEquivSpaceTime.map_eq]
  have hpre₁ : prodMeasEquivSpaceTime ⁻¹' S₁ =
      Ioo (0 : ℝ) (coneScale ξ * Ω) ×ˢ (univ : Set ℝ) := by
    ext q
    simp [S₁, prodMeasEquivSpaceTime_apply]
  have hmap₁ : Measure.map prodMeasEquivSpaceTime
      ((volume.prod volume).restrict (Ioo (0 : ℝ) (coneScale ξ * Ω) ×ˢ (univ : Set ℝ))) =
      (volume : Measure SpaceTime).restrict S₁ := by
    rw [← hpre₁, ← prodMeasEquivSpaceTime.measurableEmbedding.restrict_map,
      measurePreserving_prodMeasEquivSpaceTime.map_eq]
  have hlhs_ST :
      (∫ q : ℝ × ℝ in Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ),
        ‖𝓕 ψ_fn (coneInverse (coneScale ξ * q.1, coneBoost ξ - q.2))‖ ^ 2 / q.1) =
      ∫ η : SpaceTime in S₀,
        ‖𝓕 ψ_fn (coneInverse (coneScale ξ * η 0, coneBoost ξ - η 1))‖ ^ 2 / η 0 := by
    rw [← hmap₀, prodMeasEquivSpaceTime.measurableEmbedding.integral_map]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q _ ↦ ?_
    simp [prodMeasEquivSpaceTime_apply]
  have hrhs_ST :
      (∫ u : ℝ × ℝ in Ioo (0 : ℝ) (coneScale ξ * Ω) ×ˢ (univ : Set ℝ),
        ‖𝓕 ψ_fn (coneInverse u)‖ ^ 2 / u.1) =
      ∫ ζ : SpaceTime in S₁, ‖𝓕 ψ_fn (coneInverse (ζ 0, ζ 1))‖ ^ 2 / ζ 0 := by
    rw [← hmap₁, prodMeasEquivSpaceTime.measurableEmbedding.integral_map]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun u _ ↦ ?_
    simp [prodMeasEquivSpaceTime_apply]
  rw [hlhs_ST, hrhs_ST, ← hΦST_img,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS₀_meas
      (fun η _ ↦ (hΦST_deriv η).hasFDerivWithinAt) hΦST_inj]
  refine setIntegral_congr_fun hS₀_meas fun η hη ↦ ?_
  simp only [S₀, mem_ofPred_eq] at hη
  rw [hDΦST_det, abs_neg, abs_of_pos hc_pos, smul_eq_mul]
  simp only [ΦST, mkST_zero, mkST_one]
  field_simp [hc_pos.ne', hη.1.ne']

/-- Non-existence of an $L^2(\mathbb{R}^2)$ scaling function (`arXiv:2403.11362v1`, Section 3.3,
Definition 3.5, Eq. 31): for any near-field mother boostlet
$\psi \in L^1(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$ with finite admissibility integral and any
scale $\Omega \in \mathbb{R}$, no $\phi \in L^2(\mathbb{R}^2)$ satisfies
$|\hat{\phi}(\xi)|^2 + \Delta^\Omega(\xi) = 1$ almost everywhere. Indeed,
$\Delta^\Omega(\xi) \to 0$ as $a(\xi) = \sqrt{k^2 - \omega^2} \to 0^+$, forcing
$|\hat{\phi}(\xi)|^2 \ge 1/2$ on $\{0 < a(\xi) < r\}$, which has infinite Lebesgue area in
$\mathbb{R}^2$. -/
theorem erratum_no_l2_boostlet_scaling_function
    {ψ_fn : SpaceTime → ℂ}
    (hcone : ∀ η ∈ farFieldCone, 𝓕 ψ_fn η = 0)
    (hΔ : IntegrableOn (fun ξ : SpaceTime ↦ ‖𝓕 ψ_fn ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
      posNearFieldCone volume)
    (Ω : ℝ) :
    ¬ ∃ (φ_fn : SpaceTime → ℂ) (hφ_lp : MemLp φ_fn 2 volume),
      IsL2BoostletScalingFunction ψ_fn φ_fn hφ_lp Ω := by
  rintro ⟨φ_fn, hφ_lp, hΩ, hscal_ae⟩
  let g : ℝ × ℝ → ℝ := fun q ↦ ‖𝓕 ψ_fn (coneInverse q)‖ ^ 2 / q.1
  have hg_int : IntegrableOn g (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) :=
    integrableOn_scaleBoost_of_cone hΔ
  have hg_tendsto : Tendsto (fun s : ℝ ↦ ∫ q in Ioo (0 : ℝ) s ×ˢ (univ : Set ℝ), g q)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    let F : ℝ → ℝ × ℝ → ℝ := fun s q ↦ (Ioo (0 : ℝ) s ×ˢ (univ : Set ℝ)).indicator g q
    have hF_eq : ∀ s : ℝ, (∫ q in Ioo (0 : ℝ) s ×ˢ (univ : Set ℝ), g q) =
        ∫ q in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), F s q := by
      intro s
      rw [← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
        ← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
      congr 1
      ext q
      by_cases hq : q ∈ Ioo (0 : ℝ) s ×ˢ (univ : Set ℝ)
      · have hq' : q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := ⟨hq.1.1, trivial⟩
        rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq']
        dsimp only [F]
        rw [Set.indicator_of_mem hq]
      · dsimp only [F]
        by_cases hq' : q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
        · rw [Set.indicator_of_notMem hq, Set.indicator_of_mem hq', Set.indicator_of_notMem hq]
        · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
    simp_rw [hF_eq]
    have hzero : (0 : ℝ) = ∫ _ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), (0 : ℝ) := by simp
    rw [show (nhds (0 : ℝ)) = nhds (∫ _ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), (0 : ℝ)) from
      congrArg nhds hzero]
    refine tendsto_integral_filter_of_dominated_convergence (bound := g)
      (Eventually.of_forall fun s ↦ hg_int.aestronglyMeasurable.indicator
        (measurableSet_Ioo.prod MeasurableSet.univ))
      (Eventually.of_forall fun s ↦ ae_restrict_of_forall_mem
        (measurableSet_Ioi.prod MeasurableSet.univ) fun q hq ↦ ?_)
      hg_int ?_
    · dsimp only [F]
      have hnonneg_ind : 0 ≤ (Ioo (0 : ℝ) s ×ˢ (univ : Set ℝ)).indicator g q :=
        Set.indicator_nonneg
          (fun (u : ℝ × ℝ) (hu : u ∈ Ioo (0 : ℝ) s ×ˢ (univ : Set ℝ)) ↦
            div_nonneg (sq_nonneg _) hu.1.1.le) q
      rw [Real.norm_of_nonneg hnonneg_ind]
      by_cases hmem : q ∈ Ioo (0 : ℝ) s ×ˢ (univ : Set ℝ)
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem]
        exact div_nonneg (sq_nonneg _) hq.1.le
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with q hq
      have hq1 : 0 < q.1 := hq.1
      have hev : ∀ᶠ s : ℝ in nhdsWithin 0 (Ioi 0), s < q.1 :=
        eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hq1)
      refine tendsto_const_nhds.congr' (hev.mono fun s hs ↦ ?_)
      have hnot : q ∉ Ioo (0 : ℝ) s ×ˢ (univ : Set ℝ) := fun hmem ↦ by linarith [hmem.1.2]
      dsimp only [F]
      rw [Set.indicator_of_notMem hnot]
  have hev_half : ∀ᶠ s : ℝ in nhdsWithin 0 (Ioi 0),
      ∫ q in Ioo (0 : ℝ) s ×ˢ (univ : Set ℝ), g q ≤ 1 / 2 :=
    hg_tendsto (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hev_half)
  let s₁ : ℝ := min (δ₁ / 2) 1
  have hs₁_pos : 0 < s₁ := lt_min (half_pos hδ₁_pos) zero_lt_one
  have hs₁_le : ∫ q in Ioo (0 : ℝ) s₁ ×ˢ (univ : Set ℝ), g q ≤ 1 / 2 := by
    refine hδ₁ (y := s₁) ?_ (mem_Ioi.mpr hs₁_pos)
    rw [Real.dist_eq, sub_zero, abs_of_pos hs₁_pos]
    linarith [min_le_left (δ₁ / 2) 1]
  let r : ℝ := s₁ / Ω
  have hr_pos : 0 < r := div_pos hs₁_pos hΩ
  let S : Set SpaceTime := {η : SpaceTime | 0 < η 0 ∧ η 0 < r}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_lt
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable measurable_const)
  have hS_sub : S ⊆ {η : SpaceTime | 0 < η 0} := fun _ hη ↦ hη.1
  let E : Set SpaceTime := coneInverseST '' S
  have hE_le : ∀ ξ ∈ E, truncatedConeFreqIntegral ψ_fn Ω ξ ≤ 1 / 2 := by
    rintro _ ⟨η, hη, rfl⟩
    have hpos : coneInverseST η ∈ posNearFieldCone := by
      rw [coneInverseST_def]
      exact coneInverse_mem_posNearFieldCone hη.1 (η 1)
    rw [truncatedConeFreqIntegral_eq_posNearFieldCone hcone Ω hpos]
    have hsc : coneScale (coneInverseST η) = η 0 := by
      rw [coneInverseST_def]
      exact coneScale_coneInverse hη.1 (η 1)
    rw [hsc]
    have hlt : η 0 * Ω < s₁ := (lt_div_iff₀ hΩ).mp hη.2
    have hsub_set : Ioo (0 : ℝ) (η 0 * Ω) ×ˢ (univ : Set ℝ) ⊆ Ioo (0 : ℝ) s₁ ×ˢ (univ : Set ℝ) :=
      Set.prod_mono (Ioo_subset_Ioo_right hlt.le) Subset.rfl
    have hsub_all : Ioo (0 : ℝ) s₁ ×ˢ (univ : Set ℝ) ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
      Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
    calc ∫ q in Ioo (0 : ℝ) (η 0 * Ω) ×ˢ (univ : Set ℝ), g q
        ≤ ∫ q in Ioo (0 : ℝ) s₁ ×ˢ (univ : Set ℝ), g q :=
          setIntegral_mono_set (hg_int.mono_set hsub_all)
            (ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ)
              fun q hq ↦ div_nonneg (sq_nonneg _) hq.1.1.le)
            (Eventually.of_forall fun _ hq ↦ hsub_set hq)
      _ ≤ 1 / 2 := hs₁_le
  let fhat : Lp ℂ 2 volume := 𝓕 (hφ_lp.toLp φ_fn)
  have hE_eq : E = posNearFieldCone ∩ {ξ : SpaceTime | coneScale ξ < r} := by
    ext ξ
    simp only [E, S, mem_image, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨η, ⟨h0, hr⟩, rfl⟩
      rw [coneInverseST_def]
      refine ⟨coneInverse_mem_posNearFieldCone h0 (η 1), ?_⟩
      rwa [coneScale_coneInverse h0 (η 1)]
    · rintro ⟨hpos, hr⟩
      refine ⟨mkST (coneScale ξ) (coneBoost ξ), ⟨?_, ?_⟩, ?_⟩
      · simp only [mkST_zero]
        rcases hpos with ⟨hk, hω⟩
        rw [abs_lt] at hω
        exact Real.sqrt_pos.mpr (by nlinarith)
      · simpa only [mkST_zero] using hr
      · rw [coneInverseST_def, mkST_zero, mkST_one]
        exact coneInverse_coneScale_coneBoost hpos
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    have hpos_meas : MeasurableSet posNearFieldCone := by
      rw [posNearFieldCone_def]
      exact (measurableSet_lt measurable_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
        (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.norm
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
    have hconeScale_meas : Measurable coneScale := by
      rw [show coneScale = fun ξ : SpaceTime ↦ Real.sqrt ((ξ 0) ^ 2 - (ξ 1) ^ 2) from rfl]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.pow_const 2).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.pow_const 2)).sqrt
    exact hpos_meas.inter (measurableSet_lt hconeScale_meas measurable_const)
  have hE_lint_one : (∫⁻ _ in E, (1 : ℝ≥0∞)) = ⊤ := by
    dsimp only [E]
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas
      (fun η _ ↦ (hasFDerivAt_coneInverseST η).hasFDerivWithinAt)
      (injOn_coneInverseST_posHalf.mono hS_sub)]
    have h1 : (∫⁻ η : SpaceTime in S, ENNReal.ofReal |(coneInverseSTFDeriv η).det| * 1) =
        ∫⁻ η : SpaceTime in S, ENNReal.ofReal (η 0) := by
      refine setLIntegral_congr_fun hS_meas fun η hη ↦ ?_
      rw [det_coneInverseSTFDeriv, abs_of_pos hη.1, mul_one]
    rw [h1]
    have hpre_S : prodMeasEquivSpaceTime ⁻¹' S = Ioo (0 : ℝ) r ×ˢ (univ : Set ℝ) := by
      ext ⟨a, θ⟩
      simp [S, prodMeasEquivSpaceTime_apply]
    have hmap_S : Measure.map prodMeasEquivSpaceTime
        ((volume.prod volume).restrict (Ioo (0 : ℝ) r ×ˢ (univ : Set ℝ))) =
        (volume : Measure SpaceTime).restrict S := by
      rw [← hpre_S, ← prodMeasEquivSpaceTime.measurableEmbedding.restrict_map,
        measurePreserving_prodMeasEquivSpaceTime.map_eq]
    rw [← hmap_S, prodMeasEquivSpaceTime.measurableEmbedding.lintegral_map]
    have hcomp_S : (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((prodMeasEquivSpaceTime q) 0)) =
        fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 := by
      ext q
      simp [prodMeasEquivSpaceTime_apply]
    simp_rw [hcomp_S]
    rw [setLIntegral_prod (s := Ioo (0 : ℝ) r) (t := (univ : Set ℝ))
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1)
      (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable]
    have hconst_top : ∀ a ∈ Ioo (0 : ℝ) r,
        (∫⁻ _ : ℝ in (univ : Set ℝ), ENNReal.ofReal a) = ⊤ := by
      intro a ha
      have ha_ne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha.1).ne'
      simp [lintegral_const, ENNReal.mul_top ha_ne]
    have hIoo_pos : 0 < volume (Ioo (0 : ℝ) r) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hr_pos)
    rw [setLIntegral_congr_fun measurableSet_Ioo hconst_top,
      setLIntegral_const, ENNReal.top_mul hIoo_pos.ne']
  have hE_half : (∫⁻ ξ in E, ENNReal.ofReal (1 / 2)) ≤
      ∫⁻ ξ in E, ENNReal.ofReal (‖fhat ξ‖ ^ 2) := by
    refine setLIntegral_mono_ae
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((Lp.memLp fhat).aestronglyMeasurable.restrict.aemeasurable.norm.pow_const 2)) ?_
    filter_upwards [hscal_ae] with ξ ⟨_, h1⟩ hξE
    exact ENNReal.ofReal_le_ofReal (by linarith [hE_le ξ hξE])
  have hvolE : volume E = ⊤ := by
    simpa only [setLIntegral_const, one_mul] using hE_lint_one
  have hne_half : ENNReal.ofReal (1 / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hE_lhs : (∫⁻ _ in E, ENNReal.ofReal (1 / 2)) = ⊤ := by
    rw [setLIntegral_const, hvolE, ENNReal.mul_top hne_half]
  have hfhat_int : Integrable (fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp fhat).aestronglyMeasurable).mp (Lp.memLp fhat)
  have hfin_fhat : (∫⁻ ξ : SpaceTime, ENNReal.ofReal (‖fhat ξ‖ ^ 2)) < ⊤ := by
    have hfin : (∫⁻ ξ : SpaceTime, ‖‖fhat ξ‖ ^ 2‖ₑ) < ⊤ := hfhat_int.hasFiniteIntegral
    convert hfin using 2
    ext ξ
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  have hE_rhs_lt : (∫⁻ ξ in E, ENNReal.ofReal (‖fhat ξ‖ ^ 2)) < ⊤ :=
    lt_of_le_of_lt (setLIntegral_le_lintegral E _) hfin_fhat
  rw [hE_lhs] at hE_half
  exact not_top_lt (lt_of_le_of_lt hE_half hE_rhs_lt)

/-! ### Space-Time Translation $\phi_\tau$ and Spatial Plancherel (Eq. 30) -/

/-- Space-time translation $\phi_\tau(\varsigma) = \phi(\varsigma - \tau)$ (Eq. 30). -/
def translateAtom (φ : SpaceTime → ℂ) (τ ς : SpaceTime) : ℂ :=
  φ (ς - τ)

/-- `L^2(\mathbb{R}^2)` element representing the translated scaling function $\phi_\tau$. -/
noncomputable def translateLp (φ : Lp ℂ 2 (volume : Measure SpaceTime))
    (τ : SpaceTime) : Lp ℂ 2 (volume : Measure SpaceTime) :=
  boostletUnitary ⟨1, zero_lt_one, 0, τ⟩ φ

theorem translateLp_eq_boostletAtomLp (φ : Lp ℂ 2 (volume : Measure SpaceTime))
    (τ : SpaceTime) :
    translateLp φ τ = boostletAtomLp φ zero_lt_one 0 τ := by
  rw [translateLp, boostletAtomLp_def]

/-- Spatial Plancherel identity for scaling-function coefficients
$\langle f, \phi_\tau \rangle$:
$\int_{\mathbb{R}^2} |\langle f, \phi_\tau \rangle|^2\,\mathrm{d}\tau =
\int_{\mathbb{R}^2} |(\mathcal{F}_{L^2} f)(\xi)|^2 |\hat{\phi}(\xi)|^2\,\mathrm{d}\xi$. -/
theorem integrable_and_integral_norm_sq_inner_translateLp
    {φ_fn : SpaceTime → ℂ} (hφ_int : Integrable φ_fn) (hφ_lp : MemLp φ_fn 2)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) :
    Integrable (fun τ : SpaceTime ↦ ‖inner ℂ (translateLp (hφ_lp.toLp φ_fn) τ) f‖ ^ 2) volume ∧
      ∫ τ : SpaceTime, ‖inner ℂ (translateLp (hφ_lp.toLp φ_fn) τ) f‖ ^ 2 =
        ∫ ξ : SpaceTime,
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 * ‖𝓕 φ_fn ξ‖ ^ 2 := by
  obtain ⟨hint, heq⟩ :=
    integrable_and_integral_norm_sq_inner_boostletAtom_tau hφ_int hφ_lp f zero_lt_one 0
  have hmat : ∀ ξ : SpaceTime, matAction (dilationBoostMatrix 1 0)ᵀ ξ = ξ := by
    intro ξ
    rw [dilationBoostMatrix_transpose, dilationBoostMatrix_one_zero, matAction_one_mat]
  have htr : ∀ τ : SpaceTime,
      translateLp (hφ_lp.toLp φ_fn) τ = boostletAtomLp (hφ_lp.toLp φ_fn) zero_lt_one 0 τ :=
    fun τ ↦ translateLp_eq_boostletAtomLp _ τ
  simp_rw [htr]
  simp_rw [hmat, one_pow, one_mul] at heq
  exact ⟨hint, heq⟩

/-- Weak reproducing kernel integrand for a spatial scaling function $\phi_\tau$:
$\langle f, \phi_\tau \rangle \langle \phi_\tau, h \rangle$ (Eq. 31). -/
noncomputable def scalingKernelIntegrand
    (φ f h : Lp ℂ 2 (volume : Measure SpaceTime)) (τ : SpaceTime) : ℂ :=
  inner ℂ (translateLp φ τ) h * inner ℂ f (translateLp φ τ)

/-- Pointwise complex polarization for `scalingKernelIntegrand`. -/
theorem four_mul_scalingKernelIntegrand_eq
    (φ f h : Lp ℂ 2 (volume : Measure SpaceTime)) (τ : SpaceTime) :
    (4 : ℂ) * scalingKernelIntegrand φ f h τ =
      ((‖inner ℂ (translateLp φ τ) (f + h)‖ ^ 2 : ℝ) : ℂ) -
        ((‖inner ℂ (translateLp φ τ) (f - h)‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖inner ℂ (translateLp φ τ) (f + Complex.I • h)‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖inner ℂ (translateLp φ τ) (f - Complex.I • h)‖ ^ 2 : ℝ) : ℂ) := by
  unfold scalingKernelIntegrand
  set u := translateLp φ τ
  have sq_eq : ∀ v : Lp ℂ 2 (volume : Measure SpaceTime),
      ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) = inner ℂ u v * inner ℂ v u := by
    intro v
    rw [← inner_conj_symm, RCLike.conj_mul, Complex.norm_conj, Complex.ofReal_pow]
    rfl
  rw [sq_eq, sq_eq, sq_eq, sq_eq]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-! ### Low-Pass Fourier Multiplier Operator and Reproducing Formula (Theorem 3.2 & Remark 3.2) -/

/-- Low-pass Fourier multiplier operator $f \mapsto \mathcal{F}^{-1}(\widehat{\Phi} \cdot
\mathcal{F} f)$ on $L^2(\mathbb{R}^2)$ associated with a bounded scaling spectrum
$\widehat{\Phi} \in L^\infty(\mathbb{R}^2)$. -/
noncomputable def scalingMultiplierOp (Φhat : SpaceTime → ℂ) (hΦ : MemLp Φhat ⊤ volume)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) : Lp ℂ 2 (volume : Measure SpaceTime) :=
  (Lp.fourierTransformₗᵢ SpaceTime ℂ).symm
    ((hΦ.mul (Lp.memLp (𝓕 f : Lp ℂ 2 volume))).toLp
      (Φhat * ⇑(𝓕 f : Lp ℂ 2 volume)))

theorem scalingMultiplierOp_add (Φhat : SpaceTime → ℂ) (hΦ : MemLp Φhat ⊤ volume)
    (f h : Lp ℂ 2 (volume : Measure SpaceTime)) :
    scalingMultiplierOp Φhat hΦ (f + h) =
      scalingMultiplierOp Φhat hΦ f + scalingMultiplierOp Φhat hΦ h := by
  unfold scalingMultiplierOp
  rw [← map_add]
  congr 1
  refine Lp.ext ?_
  have hlin : (𝓕 (f + h) : Lp ℂ 2 volume) = 𝓕 f + 𝓕 h :=
    map_add (Lp.fourierTransformₗᵢ SpaceTime ℂ) f h
  let hm_fh : MemLp (Φhat * ⇑(𝓕 (f + h) : Lp ℂ 2 volume)) 2 volume :=
    hΦ.mul (r := (2 : ℝ≥0∞)) (Lp.memLp (𝓕 (f + h) : Lp ℂ 2 volume))
  let hm_f : MemLp (Φhat * ⇑(𝓕 f : Lp ℂ 2 volume)) 2 volume :=
    hΦ.mul (r := (2 : ℝ≥0∞)) (Lp.memLp (𝓕 f : Lp ℂ 2 volume))
  let hm_h : MemLp (Φhat * ⇑(𝓕 h : Lp ℂ 2 volume)) 2 volume :=
    hΦ.mul (r := (2 : ℝ≥0∞)) (Lp.memLp (𝓕 h : Lp ℂ 2 volume))
  filter_upwards [hm_fh.coeFn_toLp, hm_f.coeFn_toLp, hm_h.coeFn_toLp,
    Lp.coeFn_add (𝓕 f : Lp ℂ 2 volume) (𝓕 h : Lp ℂ 2 volume),
    Lp.coeFn_add (hm_f.toLp _) (hm_h.toLp _)] with ξ h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, Pi.mul_apply, h2, h3, Pi.mul_apply, Pi.mul_apply, hlin, h4,
    Pi.add_apply, mul_add]

theorem scalingMultiplierOp_sub (Φhat : SpaceTime → ℂ) (hΦ : MemLp Φhat ⊤ volume)
    (f h : Lp ℂ 2 (volume : Measure SpaceTime)) :
    scalingMultiplierOp Φhat hΦ (f - h) =
      scalingMultiplierOp Φhat hΦ f - scalingMultiplierOp Φhat hΦ h := by
  unfold scalingMultiplierOp
  rw [← map_sub]
  congr 1
  refine Lp.ext ?_
  have hlin : (𝓕 (f - h) : Lp ℂ 2 volume) = 𝓕 f - 𝓕 h :=
    map_sub (Lp.fourierTransformₗᵢ SpaceTime ℂ) f h
  let hm_fh : MemLp (Φhat * ⇑(𝓕 (f - h) : Lp ℂ 2 volume)) 2 volume :=
    hΦ.mul (r := (2 : ℝ≥0∞)) (Lp.memLp (𝓕 (f - h) : Lp ℂ 2 volume))
  let hm_f : MemLp (Φhat * ⇑(𝓕 f : Lp ℂ 2 volume)) 2 volume :=
    hΦ.mul (r := (2 : ℝ≥0∞)) (Lp.memLp (𝓕 f : Lp ℂ 2 volume))
  let hm_h : MemLp (Φhat * ⇑(𝓕 h : Lp ℂ 2 volume)) 2 volume :=
    hΦ.mul (r := (2 : ℝ≥0∞)) (Lp.memLp (𝓕 h : Lp ℂ 2 volume))
  filter_upwards [hm_fh.coeFn_toLp, hm_f.coeFn_toLp, hm_h.coeFn_toLp,
    Lp.coeFn_sub (𝓕 f : Lp ℂ 2 volume) (𝓕 h : Lp ℂ 2 volume),
    Lp.coeFn_sub (hm_f.toLp _) (hm_h.toLp _)] with ξ h1 h2 h3 h4 h5
  rw [h1, h5, Pi.sub_apply, Pi.mul_apply, h2, h3, Pi.mul_apply, Pi.mul_apply, hlin, h4,
    Pi.sub_apply, mul_sub]

theorem scalingMultiplierOp_smul (Φhat : SpaceTime → ℂ) (hΦ : MemLp Φhat ⊤ volume)
    (c : ℂ) (f : Lp ℂ 2 (volume : Measure SpaceTime)) :
    scalingMultiplierOp Φhat hΦ (c • f) = c • scalingMultiplierOp Φhat hΦ f := by
  unfold scalingMultiplierOp
  rw [← map_smul]
  congr 1
  refine Lp.ext ?_
  have hlin : (𝓕 (c • f) : Lp ℂ 2 volume) = c • 𝓕 f :=
    map_smul (Lp.fourierTransformₗᵢ SpaceTime ℂ) c f
  let hm_cf : MemLp (Φhat * ⇑(𝓕 (c • f) : Lp ℂ 2 volume)) 2 volume :=
    hΦ.mul (r := (2 : ℝ≥0∞)) (Lp.memLp (𝓕 (c • f) : Lp ℂ 2 volume))
  let hm_f : MemLp (Φhat * ⇑(𝓕 f : Lp ℂ 2 volume)) 2 volume :=
    hΦ.mul (r := (2 : ℝ≥0∞)) (Lp.memLp (𝓕 f : Lp ℂ 2 volume))
  filter_upwards [hm_cf.coeFn_toLp, hm_f.coeFn_toLp,
    Lp.coeFn_smul c (𝓕 f : Lp ℂ 2 volume),
    Lp.coeFn_smul c (hm_f.toLp _)] with ξ h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, Pi.mul_apply, h2, Pi.mul_apply, hlin, h3, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

theorem norm_sq_scalingMultiplierOp (Φhat : SpaceTime → ℂ) (hΦ : MemLp Φhat ⊤ volume)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) :
    ‖scalingMultiplierOp Φhat hΦ f‖ ^ 2 =
      ∫ ξ : SpaceTime,
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 * ‖Φhat ξ‖ ^ 2 := by
  let hm_f : MemLp (Φhat * ⇑(𝓕 f : Lp ℂ 2 volume)) 2 volume :=
    hΦ.mul (r := (2 : ℝ≥0∞)) (Lp.memLp (𝓕 f : Lp ℂ 2 volume))
  let gLp : Lp ℂ 2 volume := hm_f.toLp (Φhat * ⇑(𝓕 f : Lp ℂ 2 volume))
  have hnorm : ‖scalingMultiplierOp Φhat hΦ f‖ = ‖gLp‖ :=
    (Lp.fourierTransformₗᵢ SpaceTime ℂ).symm.norm_map gLp
  rw [hnorm]
  have hf2 : Integrable (fun ξ : SpaceTime ↦ ‖gLp ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp gLp).aestronglyMeasurable).mp (Lp.memLp gLp)
  have h1 : ((∫ ξ : SpaceTime, ‖gLp ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ ξ : SpaceTime, ((‖gLp ξ‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm hf2).symm
  have h2 : (fun ξ : SpaceTime ↦ ((‖gLp ξ‖ ^ 2 : ℝ) : ℂ)) =
      fun ξ : SpaceTime ↦ inner ℂ (gLp ξ) (gLp ξ) := by
    ext ξ
    rw [RCLike.inner_apply (𝕜 := ℂ), RCLike.mul_conj]
    push_cast
    rfl
  rw [h2, ← MeasureTheory.L2.inner_def, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) gLp,
    sq, ← map_mul (algebraMap ℝ ℂ), ← sq] at h1
  have hnorm_g : ‖gLp‖ ^ 2 = ∫ ξ : SpaceTime, ‖gLp ξ‖ ^ 2 := (Complex.ofReal_inj.mp h1).symm
  rw [hnorm_g]
  refine integral_congr_ae ?_
  filter_upwards [hm_f.coeFn_toLp] with ξ hξ
  dsimp only [gLp]
  rw [hξ, Pi.mul_apply, norm_mul, mul_pow, mul_comm]

/-- Remark 3.2 (Eq. 31 in $L^2$ norm): for any $f \in L^2(\mathbb{R}^2)$, $\psi \in L^1 \cap L^2$,
and associated low-pass scaling multiplier $\widehat{\Phi} \in L^\infty(\mathbb{R}^2)$ at scale
$\Omega > 0$,
$\|\mathcal{F}^{-1}(\widehat{\Phi}\,\mathcal{F} f)\|_{L^2(\mathbb{R}^2)}^2 +
\int_{(0, \Omega) \times \mathbb{R} \times \mathbb{R}^2}
(|\langle f, \psi_{a,\theta,\tau}\rangle|^2 + |\langle f, \psi_{a,\theta,\tau}^*\rangle|^2)
a^{-3}\,\mathrm{d}a\,\mathrm{d}\theta\,\mathrm{d}\tau = \|f\|_{L^2(\mathbb{R}^2)}^2$. -/
theorem scalingEnergyIdentity
    {ψ_fn Φhat : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (hΦ_top : MemLp Φhat ⊤ volume)
    {Ω : ℝ} (hscal : IsBoostletScalingMultiplier ψ_fn Φhat Ω)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) :
    IntegrableOn (boostletEnergyIntegrand (hψ_lp.toLp ψ_fn) f)
        (truncatedBoostletParamSet Ω) volume ∧
      ‖scalingMultiplierOp Φhat hΦ_top f‖ ^ 2 +
        (∫ p in truncatedBoostletParamSet Ω, boostletEnergyIntegrand (hψ_lp.toLp ψ_fn) f p) =
        ‖f‖ ^ 2 := by
  obtain ⟨_, _, hscal_ae⟩ := hscal
  let ψ := hψ_lp.toLp ψ_fn
  let fhat : SpaceTime → ℂ := ⇑(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime))
  have hf2_int : Integrable (fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable).mp
      (Lp.memLp (𝓕 f : Lp ℂ 2 volume))
  have hΦ_xi_int : Integrable (fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2 * ‖Φhat ξ‖ ^ 2) volume := by
    let C : ℝ := (eLpNorm Φhat ⊤ volume).toReal
    have hC_ae : ∀ᵐ ξ : SpaceTime ∂volume, ‖Φhat ξ‖ ≤ C := by
      have hae : ∀ᵐ ξ : SpaceTime ∂volume, ‖Φhat ξ‖ₑ ≤ eLpNormEssSup Φhat volume :=
        ae_le_eLpNormEssSup
      rw [← eLpNorm_exponent_top (hf := hΦ_top.aestronglyMeasurable)] at hae
      filter_upwards [hae] with ξ hξ
      simpa only [toReal_eNorm] using ENNReal.toReal_mono hΦ_top.eLpNorm_ne_top hξ
    have hb : Integrable (fun ξ : SpaceTime ↦ ‖Φhat ξ‖ ^ 2 * ‖fhat ξ‖ ^ 2) volume := by
      refine hf2_int.bdd_mul (c := C ^ 2)
        (hΦ_top.aestronglyMeasurable.norm.pow 2) ?_
      filter_upwards [hC_ae] with ξ hξ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr
        (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg ENNReal.toReal_nonneg])
    exact hb.congr (Eventually.of_forall fun ξ ↦ mul_comm _ _)
  have hΔ_nonneg : ∀ ξ : SpaceTime, 0 ≤ truncatedConeFreqIntegral ψ_fn Ω ξ := by
    intro ξ
    unfold truncatedConeFreqIntegral
    refine setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ ?_
    exact div_nonneg (by positivity) hq.1.1.le
  have hΔ_xi_int : Integrable (fun ξ : SpaceTime ↦
      ‖fhat ξ‖ ^ 2 * truncatedConeFreqIntegral ψ_fn Ω ξ) volume := by
    refine hf2_int.mono' ?_ ?_
    · refine ((Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.norm.pow 2).mul ?_
      have heq_ae : (fun ξ : SpaceTime ↦ truncatedConeFreqIntegral ψ_fn Ω ξ) =ᵐ[volume]
          fun ξ : SpaceTime ↦ 1 - ‖Φhat ξ‖ ^ 2 := by
        filter_upwards [hscal_ae] with ξ ⟨_, h1⟩
        linarith
      have hae_rhs : AEStronglyMeasurable (fun ξ : SpaceTime ↦ 1 - ‖Φhat ξ‖ ^ 2) volume :=
        aestronglyMeasurable_const.sub (hΦ_top.aestronglyMeasurable.norm.pow 2)
      exact hae_rhs.congr heq_ae.symm
    · filter_upwards [hscal_ae] with ξ ⟨_, h1⟩
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hΔ_nonneg ξ))]
      have hle : truncatedConeFreqIntegral ψ_fn Ω ξ ≤ 1 := by
        linarith [sq_nonneg ‖Φhat ξ‖]
      exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans_eq (mul_one _)
  let G : BoostletParamSpace → ℝ := boostletEnergyIntegrand ψ f
  have hG_nonneg : ∀ p : BoostletParamSpace, 0 ≤ G p := by
    intro p
    dsimp only [G]
    rw [boostletEnergyIntegrand_def]
    split_ifs with ha
    · positivity
    · exact le_rfl
  let H : (ℝ × ℝ) → SpaceTime → ℝ := fun q ξ ↦
    ‖fhat ξ‖ ^ 2 *
      ((‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
          ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) / q.1)
  have hH_nonneg : ∀ q ξ, 0 < q.1 → 0 ≤ H q ξ := by
    intro q ξ hq
    dsimp only [H]
    positivity
  have hH_aem : AEMeasurable (Function.uncurry H) ((volume.prod volume).prod volume) := by
    have hfhat_aem : AEMeasurable (fun p : (ℝ × ℝ) × SpaceTime ↦ fhat p.2)
        ((volume.prod volume).prod volume) :=
      (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hcont1 : Continuous (𝓕 ψ_fn) := continuous_fourier_of_integrable hψ_int
    have hcont2 : Continuous (𝓕 (farFieldFlip ψ_fn)) :=
      continuous_fourier_of_integrable (integrable_farFieldFlip_sf hψ_int)
    have hact_cont : Continuous fun p : (ℝ × ℝ) × SpaceTime ↦
        matAction (dilationBoostMatrix p.1.1 p.1.2)ᵀ p.2 := by
      have hpair : Continuous fun p : (ℝ × ℝ) × SpaceTime ↦
          ![p.1.1 * (Real.cosh p.1.2 * p.2 0 - Real.sinh p.1.2 * p.2 1),
            p.1.1 * (-Real.sinh p.1.2 * p.2 0 + Real.cosh p.1.2 * p.2 1)] := by
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · simp only
          refine continuous_fst.fst.mul ?_
          exact ((Real.continuous_cosh.comp continuous_fst.snd).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)).sub
            ((Real.continuous_sinh.comp continuous_fst.snd).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))
        · simp only
          refine continuous_fst.fst.mul ?_
          exact ((Real.continuous_sinh.comp continuous_fst.snd).neg.mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)).add
            ((Real.continuous_cosh.comp continuous_fst.snd).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))
      have heq : (fun p : (ℝ × ℝ) × SpaceTime ↦
          matAction (dilationBoostMatrix p.1.1 p.1.2)ᵀ p.2) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
            (fun p : (ℝ × ℝ) × SpaceTime ↦
              ![p.1.1 * (Real.cosh p.1.2 * p.2 0 - Real.sinh p.1.2 * p.2 1),
                p.1.1 * (-Real.sinh p.1.2 * p.2 0 + Real.cosh p.1.2 * p.2 1)]) := by
        ext p : 1
        apply spaceTime_ext <;>
          simp [matAction_def, dilationBoostMatrix_def] <;> ring
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpair
    dsimp only [Function.uncurry, H]
    refine (hfhat_aem.norm.pow_const 2).mul ?_
    refine Measurable.aemeasurable ?_
    refine Measurable.div ?_ measurable_fst.fst
    exact ((hcont1.comp hact_cont).measurable.norm.pow_const 2).add
      ((hcont2.comp hact_cont).measurable.norm.pow_const 2)
  have hG_meas : Measurable G := by
    have heqG : G = fun p : BoostletParamSpace ↦
        p.1 ^ (-3 : ℝ) *
          (‖if ha : 0 < p.1 then inner ℂ (boostletUnitary ⟨p.1, ha, p.2.1, p.2.2⟩ ψ) f else 0‖ ^ 2 +
            ‖if ha : 0 < p.1 then
                inner ℂ (boostletUnitary ⟨p.1, ha, p.2.1, p.2.2⟩ (farFieldFlipLp ψ)) f
              else 0‖ ^ 2) := by
      ext p
      dsimp only [G]
      rw [boostletEnergyIntegrand_def]
      split_ifs with ha
      · rw [boostletAtomLp_def, farFieldBoostletAtomLp_def]
      · simp
    rw [heqG]
    refine (by fun_prop : Measurable fun p : BoostletParamSpace ↦ p.1 ^ (-3 : ℝ)).mul ?_
    exact ((measurable_boostletUnitary_inner ψ f).norm.pow_const 2).add
      ((measurable_boostletUnitary_inner (farFieldFlipLp ψ) f).norm.pow_const 2)
  have hC1 : ∀ η : SpaceTime, ‖𝓕 ψ_fn η‖ ≤ ∫ x : SpaceTime, ‖ψ_fn x‖ := by
    intro η
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact Circle.norm_smul _ _
  have hC2 : ∀ η : SpaceTime, ‖𝓕 (farFieldFlip ψ_fn) η‖ ≤ ∫ x : SpaceTime, ‖ψ_fn x‖ := by
    intro η
    rw [fourier_farFieldFlip]
    exact hC1 _
  have hnonneg_ψ : 0 ≤ ∫ x : SpaceTime, ‖ψ_fn x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hH_xi_int : ∀ q : ℝ × ℝ, 0 < q.1 → Integrable (H q) volume := by
    intro q hq
    let B : ℝ := 2 * (∫ x : SpaceTime, ‖ψ_fn x‖) ^ 2 / q.1
    have hact_cont : Continuous fun ξ : SpaceTime ↦ matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ := by
      rw [dilationBoostMatrix_transpose]
      exact (dilationBoostCLE q.1 hq.ne' q.2).continuous
    have hcont1 : Continuous (𝓕 ψ_fn) := continuous_fourier_of_integrable hψ_int
    have hcont2 : Continuous (𝓕 (farFieldFlip ψ_fn)) :=
      continuous_fourier_of_integrable (integrable_farFieldFlip_sf hψ_int)
    have hHq_aem : AEStronglyMeasurable (H q) volume := by
      dsimp only [H]
      exact ((Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable.norm.pow 2).mul (Measurable.div
        (((hcont1.comp hact_cont).measurable.norm.pow_const 2).add
          ((hcont2.comp hact_cont).measurable.norm.pow_const 2))
        measurable_const).aestronglyMeasurable
    refine (hf2_int.const_mul B).mono' hHq_aem ?_
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (hH_nonneg q ξ hq)]
    dsimp only [H, B]
    have hnum : (‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
        ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) / q.1 ≤
        2 * (∫ x : SpaceTime, ‖ψ_fn x‖) ^ 2 / q.1 := by
      gcongr
      have h1 := hC1 (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)
      have h2 := hC2 (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)
      nlinarith [norm_nonneg (𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)),
        norm_nonneg (𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))]
    calc ‖fhat ξ‖ ^ 2 *
          ((‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
            ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) / q.1)
        ≤ ‖fhat ξ‖ ^ 2 * (2 * (∫ x : SpaceTime, ‖ψ_fn x‖) ^ 2 / q.1) := by gcongr
      _ = (2 * (∫ x : SpaceTime, ‖ψ_fn x‖) ^ 2 / q.1) * ‖fhat ξ‖ ^ 2 := by ring
  have htau_lint : ∀ q : ℝ × ℝ, 0 < q.1 →
      (∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ))) =
        ∫⁻ ξ : SpaceTime, ENNReal.ofReal (H q ξ) := by
    intro q hq
    obtain ⟨hint1, heq1⟩ :=
      integrable_and_integral_norm_sq_inner_boostletAtom_tau hψ_int hψ_lp f hq q.2
    obtain ⟨hint2, heq2⟩ :=
      integrable_and_integral_norm_sq_inner_farFieldBoostletAtom_tau hψ_int hψ_lp f hq q.2
    have hG_slice : (fun τ : SpaceTime ↦ G (q.1, q.2, τ)) =
        fun τ : SpaceTime ↦ q.1 ^ (-3 : ℝ) *
          (‖inner ℂ (boostletAtomLp ψ hq q.2 τ) f‖ ^ 2 +
            ‖inner ℂ (farFieldBoostletAtomLp ψ hq q.2 τ) f‖ ^ 2) := by
      ext τ
      dsimp only [G]
      rw [boostletEnergyIntegrand_def, dite_eq_left hq]
    have hG_int : Integrable (fun τ : SpaceTime ↦ G (q.1, q.2, τ)) volume := by
      rw [hG_slice]
      exact (hint1.add hint2).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int
        (Eventually.of_forall fun τ ↦ hG_nonneg (q.1, q.2, τ)),
      ← ofReal_integral_eq_lintegral_ofReal (hH_xi_int q hq)
        (Eventually.of_forall fun ξ ↦ hH_nonneg q ξ hq)]
    congr 1
    rw [hG_slice, integral_const_mul, integral_add hint1 hint2, heq1, heq2]
    have hcomb : (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 * ‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
        ‖fhat ξ‖ ^ 2 * ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) =
        fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2 *
          (‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
            ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) := by
      ext ξ
      ring
    have hact_cont : Continuous fun ξ : SpaceTime ↦ matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ := by
      rw [dilationBoostMatrix_transpose]
      exact (dilationBoostCLE q.1 hq.ne' q.2).continuous
    have hcont1 : Continuous (𝓕 ψ_fn) := continuous_fourier_of_integrable hψ_int
    have hcont2 : Continuous (𝓕 (farFieldFlip ψ_fn)) :=
      continuous_fourier_of_integrable (integrable_farFieldFlip_sf hψ_int)
    have hi1 : Integrable (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 * ‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) volume := by
      have hb : Integrable (fun ξ : SpaceTime ↦
          ‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 * ‖fhat ξ‖ ^ 2) volume := by
        refine hf2_int.bdd_mul (c := (∫ x : SpaceTime, ‖ψ_fn x‖) ^ 2) ?_
          (Eventually.of_forall fun ξ ↦ ?_)
        · exact ((hcont1.comp hact_cont).measurable.norm.pow_const 2).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := hC1 (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg_ψ])
      exact hb.congr (Eventually.of_forall fun ξ ↦ mul_comm _ _)
    have hi2 : Integrable (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 *
          ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) volume := by
      have hb : Integrable (fun ξ : SpaceTime ↦
          ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 *
            ‖fhat ξ‖ ^ 2) volume := by
        refine hf2_int.bdd_mul (c := (∫ x : SpaceTime, ‖ψ_fn x‖) ^ 2) ?_
          (Eventually.of_forall fun ξ ↦ ?_)
        · exact ((hcont2.comp hact_cont).measurable.norm.pow_const 2).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (sq_nonneg _), fourier_farFieldFlip]
          have h2 := hC1 (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg_ψ])
      exact hb.congr (Eventually.of_forall fun ξ ↦ mul_comm _ _)
    rw [← mul_add, ← integral_add hi1 hi2, hcomb, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [H]
    have hpow : q.1 ^ (-3 : ℝ) * q.1 ^ 2 = q.1⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hq]
      norm_num
      exact Real.rpow_neg_one q.1
    calc q.1 ^ (-3 : ℝ) * (q.1 ^ 2 * (‖fhat ξ‖ ^ 2 *
            (‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2)))
        = (q.1 ^ (-3 : ℝ) * q.1 ^ 2) * (‖fhat ξ‖ ^ 2 *
            (‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2)) := by
          ring
      _ = q.1⁻¹ * (‖fhat ξ‖ ^ 2 *
            (‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2)) := by
          rw [hpow]
      _ = ‖fhat ξ‖ ^ 2 *
            ((‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) / q.1) := by
          rw [div_eq_mul_inv]
          ring
  have htrunc_lint :
      (∫⁻ p in truncatedBoostletParamSet Ω, ENNReal.ofReal (G p)) =
        ENNReal.ofReal (∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * truncatedConeFreqIntegral ψ_fn Ω ξ) := by
    have hG_enn_meas : Measurable fun p : BoostletParamSpace ↦ ENNReal.ofReal (G p) :=
      ENNReal.measurable_ofReal.comp hG_meas
    have h1 : (∫⁻ p in truncatedBoostletParamSet Ω, ENNReal.ofReal (G p)) =
        ∫⁻ q : ℝ × ℝ in Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ),
          ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ)) := by
      have hG2_meas : Measurable fun p : (ℝ × ℝ) × SpaceTime ↦
          ENNReal.ofReal (G (p.1.1, p.1.2, p.2)) :=
        hG_enn_meas.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
      have hstep1 : (∫⁻ p in truncatedBoostletParamSet Ω, ENNReal.ofReal (G p)) =
          ∫⁻ a : ℝ in Ioo (0 : ℝ) Ω,
            ∫⁻ θ : ℝ, ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (a, θ, τ)) := by
        rw [truncatedBoostletParamSet, Measure.volume_eq_prod,
          setLIntegral_prod (fun p : ℝ × ℝ × SpaceTime ↦ ENNReal.ofReal (G p))
            hG_enn_meas.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioo fun a _ ↦ ?_
        have hGa_meas : Measurable fun p2 : ℝ × SpaceTime ↦ ENNReal.ofReal (G (a, p2)) :=
          hG_enn_meas.comp (measurable_const.prodMk measurable_id)
        rw [Measure.volume_eq_prod,
          setLIntegral_prod (fun p2 : ℝ × SpaceTime ↦ ENNReal.ofReal (G (a, p2)))
            hGa_meas.aemeasurable]
        simp_rw [setLIntegral_univ]
      have hstep2 : (∫⁻ q : ℝ × ℝ in Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ),
            ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ))) =
          ∫⁻ a : ℝ in Ioo (0 : ℝ) Ω,
            ∫⁻ θ : ℝ, ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (a, θ, τ)) := by
        rw [Measure.volume_eq_prod,
          setLIntegral_prod
            (fun q : ℝ × ℝ ↦ ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ)))
            hG2_meas.lintegral_prod_right'.aemeasurable]
        simp_rw [setLIntegral_univ]
      exact hstep1.trans hstep2.symm
    have h2 : (∫⁻ q : ℝ × ℝ in Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ),
          ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ))) =
        ∫⁻ q : ℝ × ℝ in Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ),
          ∫⁻ ξ : SpaceTime, ENNReal.ofReal (H q ξ) := by
      refine setLIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ ?_
      exact htau_lint q hq.1.1
    have h3 : (∫⁻ q : ℝ × ℝ in Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ),
          ∫⁻ ξ : SpaceTime, ENNReal.ofReal (H q ξ)) =
        ∫⁻ ξ : SpaceTime,
          ∫⁻ q : ℝ × ℝ in Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ), ENNReal.ofReal (H q ξ) := by
      let F_H : (ℝ × ℝ) → SpaceTime → ℝ≥0∞ := fun q ξ ↦ ENNReal.ofReal (H q ξ)
      have hH_enn_aem : AEMeasurable (Function.uncurry F_H)
          (((volume.prod volume).restrict (Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ))).prod volume) :=
        (ENNReal.measurable_ofReal.comp_aemeasurable hH_aem).mono_measure
          (Measure.prod_mono Measure.restrict_le_self le_rfl)
      exact (lintegral_prod (Function.uncurry F_H) hH_enn_aem).symm.trans
        (lintegral_prod_symm (Function.uncurry F_H) hH_enn_aem)
    have hinner_ξ : ∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime),
        (∫⁻ q : ℝ × ℝ in Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ), ENNReal.ofReal (H q ξ)) =
          ENNReal.ofReal (‖fhat ξ‖ ^ 2 * truncatedConeFreqIntegral ψ_fn Ω ξ) := by
      filter_upwards [hscal_ae] with ξ ⟨hint_q, _⟩
      have hint_Hq : IntegrableOn (fun q : ℝ × ℝ ↦ H q ξ)
          (Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ)) (volume.prod volume) :=
        hint_q.const_mul (‖fhat ξ‖ ^ 2)
      rw [Measure.volume_eq_prod,
        ← ofReal_integral_eq_lintegral_ofReal hint_Hq
          (ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ)
            fun q hq ↦ hH_nonneg q ξ hq.1.1)]
      congr 1
      exact integral_const_mul (‖fhat ξ‖ ^ 2) _
    rw [h1, h2, h3, lintegral_congr_ae hinner_ξ,
      ← ofReal_integral_eq_lintegral_ofReal hΔ_xi_int
        (Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _) (hΔ_nonneg ξ))]
  have htrunc_int : IntegrableOn G (truncatedBoostletParamSet Ω) volume := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG_nonneg), htrunc_lint]
    exact ENNReal.ofReal_lt_top
  have htrunc_eq : (∫ p in truncatedBoostletParamSet Ω, G p) =
      ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 * truncatedConeFreqIntegral ψ_fn Ω ξ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG_nonneg)
          hG_meas.aestronglyMeasurable,
        htrunc_lint,
        ENNReal.toReal_ofReal
          (integral_nonneg fun ξ ↦ mul_nonneg (sq_nonneg _) (hΔ_nonneg ξ))]
  have hnorm_fhat : ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 = ‖f‖ ^ 2 := by
    have h1 : ((∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 : ℝ) : ℂ) =
        ∫ ξ : SpaceTime, ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hf2_int).symm
    have h2 : (fun ξ : SpaceTime ↦ ((‖fhat ξ‖ ^ 2 : ℝ) : ℂ)) =
        fun ξ : SpaceTime ↦ inner ℂ ((𝓕 f : Lp ℂ 2 volume) ξ) ((𝓕 f : Lp ℂ 2 volume) ξ) := by
      ext ξ
      rw [RCLike.inner_apply (𝕜 := ℂ), RCLike.mul_conj]
      push_cast
      rfl
    rw [h2, ← MeasureTheory.L2.inner_def,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (𝓕 f : Lp ℂ 2 volume),
      Lp.norm_fourier_eq, sq, ← map_mul (algebraMap ℝ ℂ), ← sq] at h1
    exact Complex.ofReal_inj.mp h1
  refine ⟨htrunc_int, ?_⟩
  rw [norm_sq_scalingMultiplierOp, htrunc_eq, ← integral_add hΦ_xi_int hΔ_xi_int]
  have hsum_ae : (fun ξ : SpaceTime ↦
      ‖fhat ξ‖ ^ 2 * ‖Φhat ξ‖ ^ 2 + ‖fhat ξ‖ ^ 2 * truncatedConeFreqIntegral ψ_fn Ω ξ) =ᵐ[volume]
      fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2 := by
    filter_upwards [hscal_ae] with ξ ⟨_, h1⟩
    calc ‖fhat ξ‖ ^ 2 * ‖Φhat ξ‖ ^ 2 + ‖fhat ξ‖ ^ 2 * truncatedConeFreqIntegral ψ_fn Ω ξ
        = ‖fhat ξ‖ ^ 2 * (‖Φhat ξ‖ ^ 2 + truncatedConeFreqIntegral ψ_fn Ω ξ) := by ring
      _ = ‖fhat ξ‖ ^ 2 * 1 := by rw [h1]
      _ = ‖fhat ξ‖ ^ 2 := mul_one _
  rw [integral_congr_ae hsum_ae, hnorm_fhat]

/-- Theorem 3.2 (`\label{thm:scaling_function}`, Eq. 31): for any signals
$f, h \in L^2(\mathbb{R}^2)$, mother boostlet $\psi \in L^1(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$,
and associated bounded low-pass scaling multiplier $\widehat{\Phi} \in L^\infty(\mathbb{R}^2)$ at
scale $\Omega > 0$,
$\langle \mathcal{F}^{-1}(\widehat{\Phi}\,\mathcal{F} f),\,
\mathcal{F}^{-1}(\widehat{\Phi}\,\mathcal{F} h)\rangle_{L^2(\mathbb{R}^2)} +
\int_{(0, \Omega) \times \mathbb{R} \times \mathbb{R}^2}
(\langle \psi_{a,\theta,\tau}, h \rangle \langle f, \psi_{a,\theta,\tau} \rangle +
\langle \psi_{a,\theta,\tau}^*, h \rangle \langle f, \psi_{a,\theta,\tau}^* \rangle)
a^{-3}\,\mathrm{d}a\,\mathrm{d}\theta\,\mathrm{d}\tau =
\langle f, h \rangle_{L^2(\mathbb{R}^2)}$. -/
theorem thm_scaling_function
    {ψ_fn Φhat : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (hΦ_top : MemLp Φhat ⊤ volume)
    {Ω : ℝ} (hscal : IsBoostletScalingMultiplier ψ_fn Φhat Ω)
    (f h : Lp ℂ 2 (volume : Measure SpaceTime)) :
    IntegrableOn (reproducingKernelIntegrand (hψ_lp.toLp ψ_fn) f h)
        (truncatedBoostletParamSet Ω) volume ∧
      inner ℂ (scalingMultiplierOp Φhat hΦ_top f) (scalingMultiplierOp Φhat hΦ_top h) +
        (∫ p in truncatedBoostletParamSet Ω,
          reproducingKernelIntegrand (hψ_lp.toLp ψ_fn) f h p) =
        inner ℂ f h := by
  let ψ := hψ_lp.toLp ψ_fn
  let S := scalingMultiplierOp Φhat hΦ_top
  obtain ⟨hψ_add, heq_add⟩ := scalingEnergyIdentity hψ_int hψ_lp hΦ_top hscal (f + h)
  obtain ⟨hψ_sub, heq_sub⟩ := scalingEnergyIdentity hψ_int hψ_lp hΦ_top hscal (f - h)
  obtain ⟨hψ_iadd, heq_iadd⟩ :=
    scalingEnergyIdentity hψ_int hψ_lp hΦ_top hscal (f + Complex.I • h)
  obtain ⟨hψ_isub, heq_isub⟩ :=
    scalingEnergyIdentity hψ_int hψ_lp hΦ_top hscal (f - Complex.I • h)
  have hψ_ker_int : IntegrableOn (reproducingKernelIntegrand ψ f h)
      (truncatedBoostletParamSet Ω) volume := by
    have h4 : IntegrableOn
        (fun p : BoostletParamSpace ↦ (4 : ℂ) * reproducingKernelIntegrand ψ f h p)
        (truncatedBoostletParamSet Ω) volume := by
      simp_rw [four_mul_reproducingKernelIntegrand_eq]
      exact (((Complex.ofRealCLM.integrable_comp hψ_add).sub
        (Complex.ofRealCLM.integrable_comp hψ_sub)).sub
        ((Complex.ofRealCLM.integrable_comp hψ_iadd).const_mul Complex.I)).add
        ((Complex.ofRealCLM.integrable_comp hψ_isub).const_mul Complex.I)
    have h4_inv : IntegrableOn
        (fun p : BoostletParamSpace ↦ (4 : ℂ)⁻¹ * ((4 : ℂ) * reproducingKernelIntegrand ψ f h p))
        (truncatedBoostletParamSet Ω) volume := h4.const_mul ((4 : ℂ)⁻¹)
    refine h4_inv.congr_fun (fun p _ ↦ ?_) (measurableSet_truncatedBoostletParamSet Ω)
    exact inv_mul_cancel_left₀ (by norm_num : (4 : ℂ) ≠ 0) _
  have hint_S_split :
      (4 : ℂ) * inner ℂ (S f) (S h) =
        Complex.ofRealCLM (‖S (f + h)‖ ^ 2) -
          Complex.ofRealCLM (‖S (f - h)‖ ^ 2) -
          Complex.I * Complex.ofRealCLM (‖S (f + Complex.I • h)‖ ^ 2) +
          Complex.I * Complex.ofRealCLM (‖S (f - Complex.I • h)‖ ^ 2) := by
    dsimp only [S]
    rw [scalingMultiplierOp_add, scalingMultiplierOp_sub, scalingMultiplierOp_add,
      scalingMultiplierOp_sub, scalingMultiplierOp_smul, complex_polarization_inner]
    simp only [Complex.ofRealCLM_apply]
  have hint_ψ_split :
      (∫ p in truncatedBoostletParamSet Ω, (4 : ℂ) * reproducingKernelIntegrand ψ f h p) =
        Complex.ofRealCLM
            (∫ p in truncatedBoostletParamSet Ω, boostletEnergyIntegrand ψ (f + h) p) -
          Complex.ofRealCLM
            (∫ p in truncatedBoostletParamSet Ω, boostletEnergyIntegrand ψ (f - h) p) -
          Complex.I * Complex.ofRealCLM
            (∫ p in truncatedBoostletParamSet Ω, boostletEnergyIntegrand ψ (f + Complex.I • h) p) +
          Complex.I * Complex.ofRealCLM
            (∫ p in truncatedBoostletParamSet Ω,
              boostletEnergyIntegrand ψ (f - Complex.I • h) p) := by
    have h1 := Complex.ofRealCLM.integral_comp_comm hψ_add
    have h2 := Complex.ofRealCLM.integral_comp_comm hψ_sub
    have h3 := Complex.ofRealCLM.integral_comp_comm hψ_iadd
    have h4 := Complex.ofRealCLM.integral_comp_comm hψ_isub
    have hi1 := Complex.ofRealCLM.integrable_comp hψ_add
    have hi2 := Complex.ofRealCLM.integrable_comp hψ_sub
    have hi3 := (Complex.ofRealCLM.integrable_comp hψ_iadd).const_mul Complex.I
    have hi4 := (Complex.ofRealCLM.integrable_comp hψ_isub).const_mul Complex.I
    have h1' :
        ∫ p in truncatedBoostletParamSet Ω,
          Complex.ofRealCLM (boostletEnergyIntegrand ψ (f + h) p) =
        Complex.ofRealCLM
          (∫ p in truncatedBoostletParamSet Ω, boostletEnergyIntegrand ψ (f + h) p) := h1
    have h2' :
        ∫ p in truncatedBoostletParamSet Ω,
          Complex.ofRealCLM (boostletEnergyIntegrand ψ (f - h) p) =
        Complex.ofRealCLM
          (∫ p in truncatedBoostletParamSet Ω, boostletEnergyIntegrand ψ (f - h) p) := h2
    have h3' :
        ∫ p in truncatedBoostletParamSet Ω,
          Complex.ofRealCLM (boostletEnergyIntegrand ψ (f + Complex.I • h) p) =
        Complex.ofRealCLM
          (∫ p in truncatedBoostletParamSet Ω,
            boostletEnergyIntegrand ψ (f + Complex.I • h) p) := h3
    have h4' :
        ∫ p in truncatedBoostletParamSet Ω,
          Complex.ofRealCLM (boostletEnergyIntegrand ψ (f - Complex.I • h) p) =
        Complex.ofRealCLM
          (∫ p in truncatedBoostletParamSet Ω,
            boostletEnergyIntegrand ψ (f - Complex.I • h) p) := h4
    have hi1' : Integrable
        (fun p : BoostletParamSpace ↦ Complex.ofRealCLM (boostletEnergyIntegrand ψ (f + h) p))
        (volume.restrict (truncatedBoostletParamSet Ω)) := hi1
    have hi2' : Integrable
        (fun p : BoostletParamSpace ↦ Complex.ofRealCLM (boostletEnergyIntegrand ψ (f - h) p))
        (volume.restrict (truncatedBoostletParamSet Ω)) := hi2
    have hi3' : Integrable
        (fun p : BoostletParamSpace ↦
          Complex.I * Complex.ofRealCLM (boostletEnergyIntegrand ψ (f + Complex.I • h) p))
        (volume.restrict (truncatedBoostletParamSet Ω)) := hi3
    have hi4' : Integrable
        (fun p : BoostletParamSpace ↦
          Complex.I * Complex.ofRealCLM (boostletEnergyIntegrand ψ (f - Complex.I • h) p))
        (volume.restrict (truncatedBoostletParamSet Ω)) := hi4
    have hi12' : Integrable
        (fun p : BoostletParamSpace ↦
          Complex.ofRealCLM (boostletEnergyIntegrand ψ (f + h) p) -
            Complex.ofRealCLM (boostletEnergyIntegrand ψ (f - h) p))
        (volume.restrict (truncatedBoostletParamSet Ω)) := hi1'.sub hi2'
    have hi123' : Integrable
        (fun p : BoostletParamSpace ↦
          Complex.ofRealCLM (boostletEnergyIntegrand ψ (f + h) p) -
            Complex.ofRealCLM (boostletEnergyIntegrand ψ (f - h) p) -
            Complex.I *
              Complex.ofRealCLM (boostletEnergyIntegrand ψ (f + Complex.I • h) p))
        (volume.restrict (truncatedBoostletParamSet Ω)) := hi12'.sub hi3'
    rw [← h1', ← h2', ← h3', ← h4', ← integral_const_mul, ← integral_const_mul,
      ← integral_sub hi1' hi2', ← integral_sub hi12' hi3', ← integral_add hi123' hi4']
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [four_mul_reproducingKernelIntegrand_eq]
    simp only [Complex.ofRealCLM_apply]
  refine ⟨hψ_ker_int, ?_⟩
  apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
  rw [mul_add, ← integral_const_mul, hint_S_split, hint_ψ_split, complex_polarization_inner]
  simp only [Complex.ofRealCLM_apply]
  have hc_add : ((‖f + h‖ ^ 2 : ℝ) : ℂ) =
      ((‖S (f + h)‖ ^ 2 : ℝ) : ℂ) +
        ((∫ p in truncatedBoostletParamSet Ω, boostletEnergyIntegrand ψ (f + h) p : ℝ) : ℂ) := by
    exact_mod_cast heq_add.symm
  have hc_sub : ((‖f - h‖ ^ 2 : ℝ) : ℂ) =
      ((‖S (f - h)‖ ^ 2 : ℝ) : ℂ) +
        ((∫ p in truncatedBoostletParamSet Ω, boostletEnergyIntegrand ψ (f - h) p : ℝ) : ℂ) := by
    exact_mod_cast heq_sub.symm
  have hc_iadd : ((‖f + Complex.I • h‖ ^ 2 : ℝ) : ℂ) =
      ((‖S (f + Complex.I • h)‖ ^ 2 : ℝ) : ℂ) +
        ((∫ p in truncatedBoostletParamSet Ω,
          boostletEnergyIntegrand ψ (f + Complex.I • h) p : ℝ) : ℂ) := by
    exact_mod_cast heq_iadd.symm
  have hc_isub : ((‖f - Complex.I • h‖ ^ 2 : ℝ) : ℂ) =
      ((‖S (f - Complex.I • h)‖ ^ 2 : ℝ) : ℂ) +
        ((∫ p in truncatedBoostletParamSet Ω,
          boostletEnergyIntegrand ψ (f - Complex.I • h) p : ℝ) : ℂ) := by
    exact_mod_cast heq_isub.symm
  rw [hc_add, hc_sub, hc_iadd, hc_isub]
  ring

/-- Joint non-vacuity witness for `IsBoostletScalingMultiplier`: for every near-field mother
boostlet $\psi \in L^1(\mathbb{R}^2) \cap L^2(\mathbb{R}^2)$ with $|\hat{\psi}(-\eta)| =
|\hat{\psi}(\eta)|$ and $\Delta(\psi) \le 1$ (in particular $\Delta(\psi) = 1$), and every scale
$\Omega > 0$, there exists a bounded scaling multiplier $\widehat{\Phi} \in L^\infty(\mathbb{R}^2)$
satisfying `IsBoostletScalingMultiplier ψ_fn Φhat Ω`. -/
theorem exists_scalingMultiplier_of_admissible
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn)
    (hcone : ∀ η ∈ farFieldCone, 𝓕 ψ_fn η = 0)
    (hsym : ∀ η : SpaceTime, ‖𝓕 ψ_fn (-η)‖ = ‖𝓕 ψ_fn η‖)
    (hΔ_int : IntegrableOn (fun ξ : SpaceTime ↦ ‖𝓕 ψ_fn ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
      posNearFieldCone volume)
    (hΔ_le : boostletAdmissibilityConst ψ_fn ≤ 1)
    {Ω : ℝ} (hΩ : 0 < Ω) :
    ∃ Φhat : SpaceTime → ℂ, IsBoostletScalingMultiplier ψ_fn Φhat Ω := by
  let g_int : SpaceTime → (ℝ × ℝ) → ℝ := fun ξ q ↦
    (‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
      ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) / q.1
  have hg_joint_meas : Measurable (Function.uncurry g_int) := by
    have hcont1 : Continuous (𝓕 ψ_fn) := continuous_fourier_of_integrable hψ_int
    have hcont2 : Continuous (𝓕 (farFieldFlip ψ_fn)) :=
      continuous_fourier_of_integrable (integrable_farFieldFlip_sf hψ_int)
    have hact_cont : Continuous fun p : SpaceTime × (ℝ × ℝ) ↦
        matAction (dilationBoostMatrix p.2.1 p.2.2)ᵀ p.1 := by
      have hpair : Continuous fun p : SpaceTime × (ℝ × ℝ) ↦
          ![p.2.1 * (Real.cosh p.2.2 * p.1 0 - Real.sinh p.2.2 * p.1 1),
            p.2.1 * (-Real.sinh p.2.2 * p.1 0 + Real.cosh p.2.2 * p.1 1)] := by
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · simp only
          refine continuous_snd.fst.mul ?_
          exact ((Real.continuous_cosh.comp continuous_snd.snd).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)).sub
            ((Real.continuous_sinh.comp continuous_snd.snd).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst))
        · simp only
          refine continuous_snd.fst.mul ?_
          exact ((Real.continuous_sinh.comp continuous_snd.snd).neg.mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst)).add
            ((Real.continuous_cosh.comp continuous_snd.snd).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst))
      have heq : (fun p : SpaceTime × (ℝ × ℝ) ↦
          matAction (dilationBoostMatrix p.2.1 p.2.2)ᵀ p.1) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
            (fun p : SpaceTime × (ℝ × ℝ) ↦
              ![p.2.1 * (Real.cosh p.2.2 * p.1 0 - Real.sinh p.2.2 * p.1 1),
                p.2.1 * (-Real.sinh p.2.2 * p.1 0 + Real.cosh p.2.2 * p.1 1)]) := by
        ext p : 1
        apply spaceTime_ext <;>
          simp [matAction_def, dilationBoostMatrix_def] <;> ring
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpair
    dsimp only [Function.uncurry, g_int]
    refine Measurable.div ?_ measurable_snd.fst
    exact ((hcont1.comp hact_cont).measurable.norm.pow_const 2).add
      ((hcont2.comp hact_cont).measurable.norm.pow_const 2)
  have htrunc_meas : Measurable (truncatedConeFreqIntegral ψ_fn Ω) := by
    have heq : truncatedConeFreqIntegral ψ_fn Ω = fun ξ : SpaceTime ↦
        ∫ q : ℝ × ℝ in Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ), Function.uncurry g_int (ξ, q) := rfl
    rw [heq]
    exact hg_joint_meas.stronglyMeasurable.integral_prod_right'.measurable
  let Φhat : SpaceTime → ℂ := fun ξ ↦
    Complex.ofReal (Real.sqrt (max 0 (1 - truncatedConeFreqIntegral ψ_fn Ω ξ)))
  have hΔ_nonneg : ∀ ξ : SpaceTime, 0 ≤ truncatedConeFreqIntegral ψ_fn Ω ξ := by
    intro ξ
    unfold truncatedConeFreqIntegral
    refine setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ ?_
    exact div_nonneg (by positivity) hq.1.1.le
  have hΦ_meas : Measurable Φhat :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp
        (measurable_const.max (measurable_const.sub htrunc_meas)))
  have hΦ_bdd : ∀ ξ : SpaceTime, ‖Φhat ξ‖ ≤ 1 := by
    intro ξ
    dsimp only [Φhat]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact max_le zero_le_one (by linarith [hΔ_nonneg ξ])
  have hΦ_top : MemLp Φhat ⊤ volume :=
    memLp_top_of_bound hΦ_meas.aestronglyMeasurable 1 (Eventually.of_forall hΦ_bdd)
  refine ⟨Φhat, hΩ, hΦ_top, ?_⟩
  filter_upwards [ae_mem_nearFieldCone_union_farFieldCone] with ξ hξ_cone
  have hswap_cone : swapST ξ ∈ nearFieldCone ∪ farFieldCone :=
    hξ_cone.elim (fun hn ↦ Or.inr (swapST_mem_farFieldCone_iff.mpr hn))
      (fun hf ↦ Or.inl (swapST_mem_nearFieldCone_iff.mpr hf))
  have hint_left : IntegrableOn
      (fun q : ℝ × ℝ ↦ ‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) :=
    integrableOn_coneFreqIntegral hcone hsym hΔ_int hξ_cone
  have hint_right : IntegrableOn
      (fun q : ℝ × ℝ ↦
        ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
    refine (integrableOn_coneFreqIntegral hcone hsym hΔ_int hswap_cone).congr_fun
      (fun q _ ↦ ?_) (measurableSet_Ioi.prod MeasurableSet.univ)
    simp only
    rw [fourier_farFieldFlip, matAction_dilationBoostTranspose_swapST]
  have hint_full : IntegrableOn (g_int ξ) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) :=
    (hint_left.add hint_right).congr_fun
      (fun q _ ↦ by simp only [Pi.add_apply, g_int, add_div])
      (measurableSet_Ioi.prod MeasurableSet.univ)
  have hsub : Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ) ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  have hint_trunc : IntegrableOn (g_int ξ) (Ioo (0 : ℝ) Ω ×ˢ (univ : Set ℝ)) (volume.prod volume) :=
    hint_full.mono_set hsub
  refine ⟨hint_trunc, ?_⟩
  have hle_full : truncatedConeFreqIntegral ψ_fn Ω ξ ≤
      coneFreqIntegral ψ_fn ξ + coneFreqIntegral (farFieldFlip ψ_fn) ξ := by
    have hsplit : coneFreqIntegral ψ_fn ξ + coneFreqIntegral (farFieldFlip ψ_fn) ξ =
        ∫ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), g_int ξ q := by
      rw [coneFreqIntegral_def, coneFreqIntegral_def, Measure.volume_eq_prod,
        ← integral_add hint_left hint_right]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ ↦ ?_
      simp only [g_int, add_div]
    rw [hsplit]
    exact setIntegral_mono_set hint_full
      (ae_restrict_of_forall_mem (measurableSet_Ioi.prod MeasurableSet.univ)
        fun q hq ↦ div_nonneg (by positivity) hq.1.le)
      (Eventually.of_forall fun _ hq ↦ hsub hq)
  rw [coneFreqIntegral_add_farFieldFlip_eq hcone hsym hξ_cone] at hle_full
  have h1_sub : 0 ≤ 1 - truncatedConeFreqIntegral ψ_fn Ω ξ := by linarith
  dsimp only [Φhat]
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), max_eq_right h1_sub,
    Real.sq_sqrt h1_sub]
  ring

end Papers.arxiv_2403_11362
