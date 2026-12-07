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

public import Papers.arxiv_2403_11362.AdmissibilityDef
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import TauCeti.Analysis.Fourier.LpSpace

/-!
# Plancherel Cone Integration and $L^2$-Isometry of the Continuous Boostlet Transform

This module formalizes Lemma 3.4 (`lmm_admissible`) and Theorem 3.1 (`thm_admissible`) of Zea,
Laudato, and Andén (`arXiv:2403.11362v1`), together with the spatial Plancherel and radiation-cone
reduction of Appendix D:

* Directional scale-boost integral $\Delta_\psi(\xi)$ (`coneFreqIntegral`) and its evaluation on
  $\mathcal{C}^{\mathrm{far}}$ (`coneFreqIntegral_eq_zero_of_farFieldCone`),
  $\mathcal{C}_+^{\mathrm{near}}$ (`coneFreqIntegral_eq_of_posNearFieldCone`),
  $\mathcal{C}_-^{\mathrm{near}}$ (`coneFreqIntegral_eq_of_negNearFieldCone`), and their sum
  $\Delta_\psi(\xi) + \Delta_{\psi^*}(\xi) = \Delta(\psi)$ off the null radiation cone
  (`coneFreqIntegral_add_farFieldFlip_eq`, `ae_mem_nearFieldCone_union_farFieldCone`).
* Spatial Plancherel identity at fixed $(a, \theta)$ (`integral_norm_sq_inner_boostletAtom_tau`,
  `integral_norm_sq_inner_farFieldBoostletAtom_tau`).
* Lemma 3.4 (`lmm_admissible`):
  $\int_{\mathbb{B}} (|\langle f, \psi_{a,\theta,\tau}\rangle|^2 +
  |\langle f, \psi_{a,\theta,\tau}^*\rangle|^2)\,a^{-3}\,
  \mathrm{d}a\,\mathrm{d}\theta\,\mathrm{d}\tau = \Delta(\psi) \|f\|_{L^2(\mathbb{R}^2)}^2$.
* Theorem 3.1 (`thm_admissible`): if $\Delta(\psi) = 1$, then $\psi$ is an admissible boostlet
  (`IsAdmissibleBoostlet`).
-/

public section

open MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal FourierTransform Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2403_11362

/-! ### Cone Frequency Integral $\Delta_\psi(\xi)$ (Appendix D, Eqs. 68–72) -/

/-- Directional scale-boost integral $\Delta_\psi(\xi) =
\int_{(0,\infty)\times\mathbb{R}} |\hat{\psi}(M_{a,\theta}^\top \xi)|^2 a^{-1}\,
\mathrm{d}(a,\theta)$ from Appendix D (Eq. 68). -/
noncomputable def coneFreqIntegral (ψ : SpaceTime → ℂ) (ξ : SpaceTime) : ℝ :=
  ∫ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
    ‖𝓕 ψ (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1

theorem coneFreqIntegral_def (ψ : SpaceTime → ℂ) (ξ : SpaceTime) :
    coneFreqIntegral ψ ξ =
      ∫ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        ‖𝓕 ψ (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1 := by
  unfold coneFreqIntegral
  rfl

/-- Appendix D (Eq. 70): if $\hat{\psi}$ vanishes on $\mathcal{C}^{\mathrm{far}}$, then
$\Delta_\psi(\xi) = 0$ for every $\xi \in \mathcal{C}^{\mathrm{far}}$. -/
theorem coneFreqIntegral_eq_zero_of_farFieldCone {ψ : SpaceTime → ℂ}
    (hψ : ∀ η ∈ farFieldCone, 𝓕 ψ η = 0) {ξ : SpaceTime} (hξ : ξ ∈ farFieldCone) :
    coneFreqIntegral ψ ξ = 0 := by
  unfold coneFreqIntegral
  refine setIntegral_eq_zero_of_forall_eq_zero fun q hq ↦ ?_
  simp only [mem_prod, mem_Ioi, mem_univ, and_true] at hq
  rw [dilationBoostMatrix_transpose, hψ _ (dilationBoost_mem_farFieldCone hq.ne' q.2 hξ),
    norm_zero, sq, zero_mul, zero_div]

private lemma posNearFieldCone_subset_nearFieldCone {ξ : SpaceTime}
    (hξ : ξ ∈ posNearFieldCone) : ξ ∈ nearFieldCone := by
  change |ξ 1| < |ξ 0|
  rw [abs_of_pos hξ.1]
  exact hξ.2

private lemma coneScale_pos_of_nearFieldCone' {ξ : SpaceTime}
    (hξ : ξ ∈ nearFieldCone) : 0 < coneScale ξ := by
  change |ξ 1| < |ξ 0| at hξ
  rw [← sq_lt_sq] at hξ
  exact Real.sqrt_pos.mpr (by linarith)

private noncomputable def scaleBoostLinCLE (a₀ : ℝ) (ha₀ : 0 < a₀) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toFun := fun q ↦ (a₀ * q.1, -q.2)
    invFun := fun r ↦ (a₀⁻¹ * r.1, -r.2)
    left_inv := fun q ↦ by ext <;> dsimp <;> simp [ha₀.ne']
    right_inv := fun r ↦ by ext <;> dsimp <;> simp [ha₀.ne']
    map_add' := fun u v ↦ by ext <;> dsimp <;> ring
    map_smul' := fun c u ↦ by ext <;> dsimp <;> ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma image_scaleBoostShift (a₀ θ₀ : ℝ) (ha₀ : 0 < a₀) :
    (fun q : ℝ × ℝ ↦ (0, θ₀) + scaleBoostLinCLE a₀ ha₀ q) '' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) =
      Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
  ext r
  simp only [mem_image, mem_prod, mem_Ioi, mem_univ, and_true, scaleBoostLinCLE,
    ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk_add_mk, zero_add]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact mul_pos ha₀ hq
  · intro hr
    refine ⟨(a₀⁻¹ * r.1, θ₀ - r.2), mul_pos (inv_pos.mpr ha₀) hr, ?_⟩
    ext <;> dsimp <;> simp [ha₀.ne']

private lemma det_scaleBoostLinCLE (a₀ : ℝ) (ha₀ : 0 < a₀) :
    |LinearMap.det ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| = a₀ := by
  let b := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix b]
  have h00 : LinearMap.toMatrix b b
      ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 0 0 = a₀ := by
    simp [b, LinearMap.toMatrix_apply, scaleBoostLinCLE]
  have h01 : LinearMap.toMatrix b b
      ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 0 1 = 0 := by
    simp [b, LinearMap.toMatrix_apply, scaleBoostLinCLE]
  have h10 : LinearMap.toMatrix b b
      ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 1 0 = 0 := by
    simp [b, LinearMap.toMatrix_apply, scaleBoostLinCLE]
  have h11 : LinearMap.toMatrix b b
      ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) 1 1 = -1 := by
    simp [b, LinearMap.toMatrix_apply, scaleBoostLinCLE]
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  simp [abs_of_pos ha₀]

/-- Appendix D (Eq. 70): for $\xi \in \mathcal{C}_+^{\mathrm{near}}$,
$\Delta_\psi(\xi) = \Delta(\psi)$. -/
theorem coneFreqIntegral_eq_of_posNearFieldCone (ψ : SpaceTime → ℂ)
    {ξ : SpaceTime} (hξ : ξ ∈ posNearFieldCone) :
    coneFreqIntegral ψ ξ = boostletAdmissibilityConst ψ := by
  rw [boostletAdmissibilityConst_eq_scaleBoost]
  unfold coneFreqIntegral
  let a₀ := coneScale ξ
  let θ₀ := coneBoost ξ
  have ha₀ : 0 < a₀ := coneScale_pos_of_nearFieldCone' (posNearFieldCone_subset_nearFieldCone hξ)
  let L : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ (0, θ₀) + scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀) q
  have hL_fderiv : ∀ q : ℝ × ℝ,
      HasFDerivAt L (scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
    fun q ↦ (scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀)).hasFDerivAt.const_add (0, θ₀)
  have hL_inj : Function.Injective L :=
    (add_right_injective (0, θ₀)).comp (scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀)).injective
  have hset : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) = L '' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    (image_scaleBoostShift a₀⁻¹ θ₀ (inv_pos.mpr ha₀)).symm
  conv_lhs => rw [hset, Measure.volume_eq_prod]
  rw [integral_image_eq_integral_abs_det_fderiv_smul (volume.prod volume)
      (f := L) (s := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
      (measurableSet_Ioi.prod MeasurableSet.univ)
      (fun q _ ↦ (hL_fderiv q).hasFDerivWithinAt)
      hL_inj.injOn]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q hq ↦ ?_
  simp only [mem_prod, mem_Ioi, mem_univ, and_true] at hq
  change |LinearMap.det ((scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| • _ = _
  rw [det_scaleBoostLinCLE a₀⁻¹ (inv_pos.mpr ha₀), smul_eq_mul]
  have hLq : L q = (a₀⁻¹ * q.1, θ₀ - q.2) := by
    ext <;> simp [L, scaleBoostLinCLE, sub_eq_add_neg]
  rw [hLq]
  have hact : matAction (dilationBoostMatrix (a₀⁻¹ * q.1) (θ₀ - q.2))ᵀ ξ = coneInverse q := by
    rw [dilationBoostMatrix_transpose]
    have haq : 0 < a₀⁻¹ * q.1 := mul_pos (inv_pos.mpr ha₀) hq
    have hmem : matAction (dilationBoostMatrix (a₀⁻¹ * q.1) (θ₀ - q.2)) ξ ∈ posNearFieldCone :=
      dilationBoost_mem_posNearFieldCone (θ := θ₀ - q.2) haq hξ
    rw [← coneInverse_coneScale_coneBoost hmem, coneScale_dilationBoost (θ' := θ₀ - q.2) haq ξ,
      coneBoost_dilationBoost (θ' := θ₀ - q.2) haq hξ]
    dsimp only [a₀, θ₀]
    have hq1 : a₀⁻¹ * q.1 * a₀ = q.1 := by
      rw [mul_right_comm, inv_mul_cancel₀ ha₀.ne', one_mul]
    have hq2 : coneBoost ξ - (coneBoost ξ - q.2) = q.2 := by ring
    rw [hq1, hq2]
  rw [hact]
  dsimp only
  field_simp [ha₀.ne', hq.ne']

/-- Appendix D (Eq. 70): for $\xi \in \mathcal{C}_-^{\mathrm{near}}$, using reflection symmetry
$|\hat{\psi}(-\eta)|^2 = |\hat{\psi}(\eta)|^2$, we also have $\Delta_\psi(\xi) = \Delta(\psi)$. -/
theorem coneFreqIntegral_eq_of_negNearFieldCone {ψ : SpaceTime → ℂ}
    (hsym : ∀ η : SpaceTime, ‖𝓕 ψ (-η)‖ = ‖𝓕 ψ η‖)
    {ξ : SpaceTime} (hξ : ξ ∈ negNearFieldCone) :
    coneFreqIntegral ψ ξ = boostletAdmissibilityConst ψ := by
  have hneg : -ξ ∈ posNearFieldCone := ⟨by simp [hξ.1], by simpa using hξ.2⟩
  rw [← coneFreqIntegral_eq_of_posNearFieldCone ψ hneg]
  unfold coneFreqIntegral
  refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ ↦ ?_
  have hlin : matAction (dilationBoostMatrix q.1 q.2)ᵀ (-ξ) =
      -(matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) := by
    apply spaceTime_ext <;> simp [matAction_def] <;> ring
  rw [hlin, hsym]

/-- Commutation of `swapST` with $M_{a,\theta}^\top$:
$M_{a,\theta}^\top(\mathrm{swapST}(\xi)) = \mathrm{swapST}(M_{a,\theta}^\top \xi)$. -/
theorem matAction_dilationBoostTranspose_swapST (a θ : ℝ) (ξ : SpaceTime) :
    matAction (dilationBoostMatrix a θ)ᵀ (swapST ξ) =
      swapST (matAction (dilationBoostMatrix a θ)ᵀ ξ) := by
  apply spaceTime_ext <;>
    simp [matAction_def, dilationBoostMatrix_def, swapST_apply_zero, swapST_apply_one] <;> ring

/-- Appendix D (Eq. 71): for the far-field boostlet $\psi^*$,
$\Delta_{\psi^*}(\xi) = \Delta_\psi(\mathrm{swapST}(\xi))$. -/
theorem coneFreqIntegral_farFieldFlip (ψ : SpaceTime → ℂ) (ξ : SpaceTime) :
    coneFreqIntegral (farFieldFlip ψ) ξ = coneFreqIntegral ψ (swapST ξ) := by
  unfold coneFreqIntegral
  refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ ↦ ?_
  rw [fourier_farFieldFlip, matAction_dilationBoostTranspose_swapST]

private lemma nearFieldCone_cases {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone) :
    ξ ∈ posNearFieldCone ∨ ξ ∈ negNearFieldCone := by
  have hne : ξ 0 ≠ 0 := by
    intro h0
    have hlt : |ξ 1| < |ξ 0| := hξ
    rw [h0, abs_zero] at hlt
    linarith [abs_nonneg (ξ 1)]
  rcases lt_trichotomy (ξ 0) 0 with hlt | heq | hgt
  · right
    refine ⟨hlt, ?_⟩
    have h1 : |ξ 1| < |ξ 0| := hξ
    rwa [abs_of_neg hlt] at h1
  · exact absurd heq hne
  · left
    refine ⟨hgt, ?_⟩
    have h1 : |ξ 1| < |ξ 0| := hξ
    rwa [abs_of_pos hgt] at h1

/-- Integrability of the directional scale-boost integrand for any
$\xi \in \mathcal{C}^{\mathrm{near}} \cup \mathcal{C}^{\mathrm{far}}$. -/
theorem integrableOn_coneFreqIntegral {ψ : SpaceTime → ℂ}
    (hcone : ∀ η ∈ farFieldCone, 𝓕 ψ η = 0)
    (hsym : ∀ η : SpaceTime, ‖𝓕 ψ (-η)‖ = ‖𝓕 ψ η‖)
    (hΔ : IntegrableOn (fun η : SpaceTime ↦ ‖𝓕 ψ η‖ ^ 2 / ((η 0) ^ 2 - (η 1) ^ 2))
      posNearFieldCone volume)
    {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone ∪ farFieldCone) :
    IntegrableOn
      (fun q : ℝ × ℝ ↦ ‖𝓕 ψ (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
  have hpos_case : ∀ η ∈ posNearFieldCone,
      IntegrableOn
        (fun q : ℝ × ℝ ↦ ‖𝓕 ψ (matAction (dilationBoostMatrix q.1 q.2)ᵀ η)‖ ^ 2 / q.1)
        (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
    intro η hη
    let a₀ := coneScale η
    let θ₀ := coneBoost η
    have ha₀ : 0 < a₀ := coneScale_pos_of_nearFieldCone' (posNearFieldCone_subset_nearFieldCone hη)
    let L : (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ (0, θ₀) + scaleBoostLinCLE a₀ ha₀ q
    have hL_fderiv : ∀ q : ℝ × ℝ,
        HasFDerivAt L (scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q :=
      fun q ↦ (scaleBoostLinCLE a₀ ha₀).hasFDerivAt.const_add (0, θ₀)
    have hL_inj : Function.Injective L :=
      (add_right_injective (0, θ₀)).comp (scaleBoostLinCLE a₀ ha₀).injective
    have hint0 := integrableOn_scaleBoost_of_cone hΔ
    rw [← image_scaleBoostShift a₀ θ₀ ha₀,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume.prod volume)
        (measurableSet_Ioi.prod MeasurableSet.univ)
        (fun q _ ↦ (hL_fderiv q).hasFDerivWithinAt)
        hL_inj.injOn] at hint0
    have hint1 : IntegrableOn
        (fun q : ℝ × ℝ ↦
          |LinearMap.det ((scaleBoostLinCLE a₀ ha₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
            (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| * (‖𝓕 ψ (coneInverse (L q))‖ ^ 2 / (L q).1))
        (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
      refine hint0.congr_fun (fun q _ ↦ ?_) (measurableSet_Ioi.prod MeasurableSet.univ)
      dsimp only
      rw [smul_eq_mul]
    refine hint1.congr_fun (fun q hq ↦ ?_) (measurableSet_Ioi.prod MeasurableSet.univ)
    dsimp only
    simp only [mem_prod, mem_Ioi, mem_univ, and_true] at hq
    rw [det_scaleBoostLinCLE a₀ ha₀]
    have hLq : L q = (a₀ * q.1, θ₀ - q.2) := by
      ext <;> simp [L, scaleBoostLinCLE, sub_eq_add_neg]
    rw [hLq]
    have hact : matAction (dilationBoostMatrix q.1 q.2)ᵀ η =
        coneInverse (a₀ * q.1, θ₀ - q.2) := by
      rw [dilationBoostMatrix_transpose]
      have hmem : matAction (dilationBoostMatrix q.1 q.2) η ∈ posNearFieldCone :=
        dilationBoost_mem_posNearFieldCone (θ := q.2) hq hη
      rw [← coneInverse_coneScale_coneBoost hmem, coneScale_dilationBoost (θ' := q.2) hq η,
        coneBoost_dilationBoost (θ' := q.2) hq hη]
      dsimp only [a₀, θ₀]
      ring_nf
    rw [hact]
    dsimp only
    field_simp [ha₀.ne', hq.ne']
  rcases hξ with hnear | hfar
  · rcases nearFieldCone_cases hnear with hpos | hneg
    · exact hpos_case ξ hpos
    · have hneg' : -ξ ∈ posNearFieldCone := ⟨by simp [hneg.1], by simpa using hneg.2⟩
      refine (hpos_case (-ξ) hneg').congr_fun (fun q _ ↦ ?_)
        (measurableSet_Ioi.prod MeasurableSet.univ)
      dsimp only
      have hlin : matAction (dilationBoostMatrix q.1 q.2)ᵀ (-ξ) =
          -(matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) := by
        apply spaceTime_ext <;> simp [matAction_def] <;> ring
      rw [hlin, hsym]
  · refine (integrableOn_zero (μ := volume.prod volume)
        (s := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).congr_fun (fun q hq ↦ ?_)
      (measurableSet_Ioi.prod MeasurableSet.univ)
    simp only [mem_prod, mem_Ioi, mem_univ, and_true] at hq
    rw [dilationBoostMatrix_transpose, hcone _ (dilationBoost_mem_farFieldCone hq.ne' q.2 hfar),
      norm_zero, sq, zero_mul, zero_div]

/-- Appendix D (Eq. 72): for every $\xi$ off the null radiation cone boundary $|k| = |\omega|$,
$\Delta_\psi(\xi) + \Delta_{\psi^*}(\xi) = \Delta(\psi)$. -/
theorem coneFreqIntegral_add_farFieldFlip_eq {ψ : SpaceTime → ℂ}
    (hcone : ∀ η ∈ farFieldCone, 𝓕 ψ η = 0)
    (hsym : ∀ η : SpaceTime, ‖𝓕 ψ (-η)‖ = ‖𝓕 ψ η‖)
    {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone ∪ farFieldCone) :
    coneFreqIntegral ψ ξ + coneFreqIntegral (farFieldFlip ψ) ξ =
      boostletAdmissibilityConst ψ := by
  rcases hξ with hnear | hfar
  · rw [coneFreqIntegral_farFieldFlip,
      coneFreqIntegral_eq_zero_of_farFieldCone hcone (swapST_mem_farFieldCone_iff.mpr hnear),
      add_zero]
    rcases nearFieldCone_cases hnear with hpos | hneg
    · exact coneFreqIntegral_eq_of_posNearFieldCone ψ hpos
    · exact coneFreqIntegral_eq_of_negNearFieldCone hsym hneg
  · rw [coneFreqIntegral_eq_zero_of_farFieldCone hcone hfar, zero_add,
      coneFreqIntegral_farFieldFlip]
    have hnear' : swapST ξ ∈ nearFieldCone := swapST_mem_nearFieldCone_iff.mpr hfar
    rcases nearFieldCone_cases hnear' with hpos | hneg
    · exact coneFreqIntegral_eq_of_posNearFieldCone ψ hpos
    · exact coneFreqIntegral_eq_of_negNearFieldCone hsym hneg

/-- The radiation cone boundary $\{|k| = |\omega|\}$ has Lebesgue measure zero in $\mathbb{R}^2$. -/
theorem ae_mem_nearFieldCone_union_farFieldCone :
    ∀ᵐ ξ : SpaceTime ∂(volume : Measure SpaceTime), ξ ∈ nearFieldCone ∪ farFieldCone := by
  let e := prodMeasEquivSpaceTime
  have hemp := measurePreserving_prodMeasEquivSpaceTime
  have hsub : {ξ : SpaceTime | ξ ∉ nearFieldCone ∪ farFieldCone} ⊆
      e '' ({p : ℝ × ℝ | p.2 = p.1} ∪ {p : ℝ × ℝ | p.2 = -p.1}) := by
    intro ξ hξ
    refine ⟨(ξ 0, ξ 1), ?_, ?_⟩
    · simp only [mem_ofPred_eq, mem_union, nearFieldCone_def, farFieldCone_def] at hξ ⊢
      push Not at hξ
      rcases abs_eq_abs.mp (le_antisymm hξ.1 hξ.2) with h1 | h1
      · left; exact h1.symm
      · right; linarith
    · rw [prodMeasEquivSpaceTime_apply]
      apply spaceTime_ext <;> simp
  have hnull1 : (volume.prod volume) {p : ℝ × ℝ | p.2 = p.1} = 0 := by
    rw [Measure.measure_prod_null (measurableSet_eq_fun measurable_snd measurable_fst)]
    refine Eventually.of_forall fun k ↦ ?_
    change volume {ω : ℝ | ω = k} = 0
    simp
  have hnull2 : (volume.prod volume) {p : ℝ × ℝ | p.2 = -p.1} = 0 := by
    rw [Measure.measure_prod_null (s := {p : ℝ × ℝ | p.2 = -p.1})
      (measurableSet_eq_fun measurable_snd measurable_fst.neg)]
    refine Eventually.of_forall fun k ↦ ?_
    change volume {ω : ℝ | ω = -k} = 0
    simp
  rw [ae_iff]
  refine measure_mono_null hsub ?_
  have hmap_eq : volume (e '' ({p : ℝ × ℝ | p.2 = p.1} ∪ {p : ℝ × ℝ | p.2 = -p.1})) =
      (volume.prod volume) ({p : ℝ × ℝ | p.2 = p.1} ∪ {p : ℝ × ℝ | p.2 = -p.1}) := by
    rw [← hemp.map_eq, e.measurableEmbedding.map_apply,
      Set.preimage_image_eq _ e.injective]
  rw [hmap_eq]
  exact measure_union_null hnull1 hnull2

/-! ### Spatial Plancherel Identity at Fixed $(a, \theta)$ (Appendix D, Eq. 67) -/

private lemma integral_norm_sq_coeFn_lp (v : Lp ℂ 2 (volume : Measure SpaceTime)) :
    ∫ x : SpaceTime, ‖(v : SpaceTime → ℂ) x‖ ^ 2 = ‖v‖ ^ 2 := by
  have hint : Integrable (fun x : SpaceTime ↦ ‖(v : SpaceTime → ℂ) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
  have h1 : ((∫ x : SpaceTime, ‖(v : SpaceTime → ℂ) x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x : SpaceTime, ((‖(v : SpaceTime → ℂ) x‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm hint).symm
  have h2 : (fun x : SpaceTime ↦ ((‖(v : SpaceTime → ℂ) x‖ ^ 2 : ℝ) : ℂ)) =
      fun x : SpaceTime ↦ inner ℂ (v x) (v x) := by
    ext x
    rw [RCLike.inner_apply (𝕜 := ℂ), RCLike.mul_conj]
    push_cast
    rfl
  rw [h2, ← MeasureTheory.L2.inner_def, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v, sq,
    ← map_mul (algebraMap ℝ ℂ), ← sq] at h1
  exact Complex.ofReal_inj.mp h1

/-- Spatial Plancherel identity and $L^2(\mathbb{R}^2_\tau)$-integrability for the boostlet
coefficient at fixed $(a, \theta)$ (Appendix D, Eq. 67):
$\int_{\mathbb{R}^2} |\langle f, \psi_{a,\theta,\tau}\rangle|^2\,\mathrm{d}\tau =
a^2 \int_{\mathbb{R}^2} |(\mathcal{F}_{L^2} f)(\xi)|^2 |\hat{\psi}(M_{a,\theta}^\top \xi)|^2\,
\mathrm{d}\xi$. -/
theorem integrable_and_integral_norm_sq_inner_boostletAtom_tau
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Integrable (fun τ : SpaceTime ↦ ‖inner ℂ (boostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2)
        volume ∧
      ∫ τ : SpaceTime, ‖inner ℂ (boostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2 =
        a ^ 2 * ∫ ξ : SpaceTime,
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
            ‖𝓕 ψ_fn (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2 := by
  let ψ := hψ_lp.toLp ψ_fn
  let fhat : SpaceTime → ℂ := ⇑(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime))
  let A := dilationBoostCLE a ha.ne' θ
  let B_neg : SpaceTime ≃ₜ SpaceTime :=
    (Homeomorph.neg SpaceTime).trans A.toHomeomorph
  have hB_apply : ∀ ξ : SpaceTime, B_neg ξ = matAction (dilationBoostMatrix a θ)ᵀ (-ξ) := by
    intro ξ
    rw [dilationBoostMatrix_transpose]
    rfl
  have hB_map : Measure.map B_neg (volume : Measure SpaceTime) =
      ENNReal.ofReal ((a⁻¹) ^ 2) • (volume : Measure SpaceTime) := by
    have hcomp : (⇑B_neg : SpaceTime → SpaceTime) = (⇑A) ∘ (fun ξ : SpaceTime ↦ -ξ) := rfl
    have hdet : LinearMap.det (A : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
      (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
    simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
    rw [hcomp, ← Measure.map_map A.continuous.measurable measurable_neg,
      (Measure.measurePreserving_neg (volume : Measure SpaceTime)).map_eq, hmap]
    congr 2
    change |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| = (a⁻¹) ^ 2
    rw [det_dilationBoostCLE, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ha)), inv_pow]
  let g_factor : SpaceTime → ℂ :=
    fun ξ ↦ starRingEnd ℂ (𝓕 ψ_fn (matAction (dilationBoostMatrix a θ)ᵀ (-ξ)))
  have hg_memLp : MemLp g_factor 2 volume := by
    have hψhat_lp : MemLp (𝓕 ψ_fn) 2 volume := hψ_int.memLp_fourier_two hψ_lp
    have hcomp_memLp : MemLp (fun ξ : SpaceTime ↦ 𝓕 ψ_fn (B_neg ξ)) 2 volume := by
      change eLpNorm (fun ξ : SpaceTime ↦ 𝓕 ψ_fn (B_neg ξ)) 2 volume < ⊤
      have hcomp_eq : (fun ξ : SpaceTime ↦ 𝓕 ψ_fn (B_neg ξ)) = (𝓕 ψ_fn) ∘ B_neg := rfl
      have hpos : ENNReal.ofReal ((a⁻¹) ^ 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (inv_pos.mpr ha))).ne'
      rw [hcomp_eq, ← B_neg.measurableEmbedding.eLpNorm_map_measure, hB_map,
        eLpNorm_smul_measure_of_ne_zero hpos]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
        hψhat_lp.eLpNorm_lt_top
    have hstar : g_factor = fun ξ : SpaceTime ↦ starRingEnd ℂ (𝓕 ψ_fn (B_neg ξ)) := by
      ext ξ
      simp [g_factor, hB_apply]
    rw [hstar]
    exact hcomp_memLp.star
  have hg_bdd : ∀ ξ : SpaceTime, ‖g_factor ξ‖ ≤ ∫ x : SpaceTime, ‖ψ_fn x‖ := by
    intro ξ
    simp only [g_factor, starRingEnd_apply, norm_star, Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact Circle.norm_smul _ _
  have hfneg_memLp : MemLp (fun ξ : SpaceTime ↦ fhat (-ξ)) 2 volume := by
    have hfhat_lp : MemLp fhat 2 volume := Lp.memLp _
    change eLpNorm (fun ξ : SpaceTime ↦ fhat (-ξ)) 2 volume < ⊤
    have hcomp : (fun ξ : SpaceTime ↦ fhat (-ξ)) = fhat ∘ (Homeomorph.neg SpaceTime) := rfl
    rw [hcomp, ← (Homeomorph.neg SpaceTime).measurableEmbedding.eLpNorm_map_measure]
    change eLpNorm fhat 2 (Measure.map Neg.neg volume) < ⊤
    rw [(Measure.measurePreserving_neg (volume : Measure SpaceTime)).map_eq]
    exact hfhat_lp.eLpNorm_lt_top
  let h : SpaceTime → ℂ := fun ξ ↦ fhat (-ξ) * g_factor ξ
  have h_integrable : Integrable h volume := hfneg_memLp.integrable_mul hg_memLp
  have h_memLp : MemLp h 2 volume := by
    refine (hfneg_memLp.const_mul ((∫ x : SpaceTime, ‖ψ_fn x‖ : ℝ) : ℂ)).mono
      (hfneg_memLp.aestronglyMeasurable.mul hg_memLp.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [h]
    have hC_nonneg : 0 ≤ ∫ x : SpaceTime, ‖ψ_fn x‖ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bdd ξ) (norm_nonneg _)
  have hinner_eq : ∀ τ : SpaceTime,
      inner ℂ (boostletAtomLp ψ ha θ τ) f = (a : ℂ) * 𝓕 h τ := by
    intro τ
    rw [← Lp.inner_fourier_eq]
    let E_aff : SpaceTime ≃ₜ SpaceTime :=
      (Homeomorph.subRight τ).trans
        (dilationBoostCLE a⁻¹ (inv_ne_zero ha.ne') (-θ)).toHomeomorph
    have hmap_aff : Measure.map E_aff (volume : Measure SpaceTime) =
        ENNReal.ofReal (a ^ 2) • (volume : Measure SpaceTime) := by
      have hcomp_e : (⇑E_aff : SpaceTime → SpaceTime) =
          (⇑(dilationBoostCLE a⁻¹ (inv_ne_zero ha.ne') (-θ))) ∘
            (fun ς : SpaceTime ↦ ς + (-τ)) := by
        ext ς : 1
        simp [E_aff, sub_eq_add_neg]
      let Ainv := dilationBoostCLE a⁻¹ (inv_ne_zero ha.ne') (-θ)
      have hdet : LinearMap.det (Ainv : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
        (LinearEquiv.isUnit_det' Ainv.toLinearEquiv).ne_zero
      have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
      simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
      rw [hcomp_e, ← Measure.map_map Ainv.continuous.measurable (measurable_add_const (-τ)),
        (measurePreserving_add_right (volume : Measure SpaceTime) (-τ)).map_eq, hmap]
      congr 2
      change |(LinearMap.det Ainv.toLinearEquiv.toLinearMap)⁻¹| = a ^ 2
      rw [det_dilationBoostCLE, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (inv_pos.mpr ha))),
        inv_pow, inv_inv]
    have hqmp_aff : QuasiMeasurePreserving E_aff volume volume := by
      refine ⟨E_aff.measurable.aemeasurable, ?_⟩
      rw [hmap_aff]
      exact Measure.AbsolutelyContinuous.rfl.smul_left _
    have hae_atom : ⇑(boostletAtomLp ψ ha θ τ) =ᵐ[volume] boostletAtom ψ_fn a θ τ := by
      rw [boostletAtomLp_def]
      filter_upwards [coeFn_boostletUnitary ⟨a, ha, θ, τ⟩ ψ,
        hqmp_aff.ae_eq_comp hψ_lp.coeFn_toLp] with ς h1 h2
      rw [h1, boostletAtom_apply, boostletAtom_apply]
      have hE : matAction (dilationBoostMatrix a⁻¹ (-θ)) (ς - τ) = E_aff ς := rfl
      have h2' : (ψ : SpaceTime → ℂ) (E_aff ς) = ψ_fn (E_aff ς) := h2
      rw [hE, h2']
    have hatom_int : Integrable (boostletAtom ψ_fn a θ τ) volume := by
      have hcomp : boostletAtom ψ_fn a θ τ =
          fun ς ↦ ((a : ℂ)⁻¹) * (ψ_fn ∘ E_aff) ς := by
        ext ς
        rw [boostletAtom_apply]
        rfl
      rw [hcomp]
      refine Integrable.const_mul ?_ _
      rw [← E_aff.measurableEmbedding.integrable_map_iff, hmap_aff]
      exact hψ_int.smul_measure ENNReal.ofReal_ne_top
    have hatom_memLp : MemLp (boostletAtom ψ_fn a θ τ) 2 volume :=
      (Lp.memLp (boostletAtomLp ψ ha θ τ)).ae_eq hae_atom
    have hatom_lp_eq : boostletAtomLp ψ ha θ τ = hatom_memLp.toLp (boostletAtom ψ_fn a θ τ) := by
      refine Lp.ext ?_
      exact hae_atom.trans hatom_memLp.coeFn_toLp.symm
    have hae_fourier :
        ⇑(𝓕 (boostletAtomLp ψ ha θ τ) : Lp ℂ 2 (volume : Measure SpaceTime)) =ᵐ[volume]
          𝓕 (boostletAtom ψ_fn a θ τ) := by
      rw [hatom_lp_eq]
      exact hatom_int.coeFn_fourier_toLp hatom_memLp
    rw [MeasureTheory.L2.inner_def]
    have hint_eq : (∫ ξ : SpaceTime,
        inner ℂ ((𝓕 (boostletAtomLp ψ ha θ τ) : Lp ℂ 2 (volume : Measure SpaceTime)) ξ)
          ((𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ)) =
        ∫ ξ : SpaceTime,
          (a : ℂ) * ((𝐞 (-⟪-ξ, τ⟫) : ℂ) *
            (fhat (-(-ξ)) * g_factor (-ξ))) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_fourier] with ξ hξ
      rw [hξ, RCLike.inner_apply (𝕜 := ℂ), fourier_boostletAtom ψ_fn ha θ τ ξ]
      simp only [map_mul, Complex.conj_ofReal, neg_neg, g_factor, fhat]
      have hchar : starRingEnd ℂ (𝐞 (-⟪τ, ξ⟫) : ℂ) = (𝐞 (-⟪-ξ, τ⟫) : ℂ) := by
        rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg, inner_neg_left,
          neg_neg, real_inner_comm]
      rw [hchar]
      ring
    have hneg_eq : ∫ ξ : SpaceTime,
        (a : ℂ) * ((𝐞 (-⟪-ξ, τ⟫) : ℂ) * (fhat (-(-ξ)) * g_factor (-ξ))) =
        ∫ ξ : SpaceTime, (a : ℂ) * ((𝐞 (-⟪ξ, τ⟫) : ℂ) * h ξ) := by
      have hsub : (fun ξ : SpaceTime ↦
          (a : ℂ) * ((𝐞 (-⟪-ξ, τ⟫) : ℂ) * (fhat (-(-ξ)) * g_factor (-ξ)))) =
          (fun ξ : SpaceTime ↦ (a : ℂ) * ((𝐞 (-⟪ξ, τ⟫) : ℂ) * h ξ)) ∘
            (Homeomorph.neg SpaceTime) := by
        ext ξ
        dsimp only [h]
        simp only [Homeomorph.coe_neg, Function.comp_apply]
      rw [hsub]
      exact (Measure.measurePreserving_neg (volume : Measure SpaceTime)).integral_comp
        (Homeomorph.neg SpaceTime).measurableEmbedding
        (fun ξ : SpaceTime ↦ (a : ℂ) * ((𝐞 (-⟪ξ, τ⟫) : ℂ) * h ξ))
    have hpull : (a : ℂ) * ∫ ξ : SpaceTime, (𝐞 (-⟪ξ, τ⟫) : ℂ) * h ξ =
        ∫ ξ : SpaceTime, (a : ℂ) * ((𝐞 (-⟪ξ, τ⟫) : ℂ) * h ξ) :=
      (integral_const_mul _ _).symm
    rw [hint_eq, hneg_eq, ← hpull, Real.fourier_eq]
    congr 1
  have hnorm_sq : (fun τ : SpaceTime ↦ ‖inner ℂ (boostletAtomLp ψ ha θ τ) f‖ ^ 2) =
      fun τ : SpaceTime ↦ a ^ 2 * ‖𝓕 h τ‖ ^ 2 := by
    ext τ
    rw [hinner_eq τ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, mul_pow]
  have hfhat_int : Integrable (fun τ : SpaceTime ↦ ‖𝓕 h τ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
        (h_integrable.memLp_fourier_two h_memLp).aestronglyMeasurable).mp
      (h_integrable.memLp_fourier_two h_memLp)
  refine ⟨?_, ?_⟩
  · rw [hnorm_sq]
    exact hfhat_int.const_mul (a ^ 2)
  · rw [hnorm_sq, integral_const_mul]
    congr 1
    have hplanch : ∫ τ : SpaceTime, ‖𝓕 h τ‖ ^ 2 = ∫ ξ : SpaceTime, ‖h ξ‖ ^ 2 := by
      let v₁ : Lp ℂ 2 (volume : Measure SpaceTime) := h_memLp.toLp h
      let v₂ : Lp ℂ 2 (volume : Measure SpaceTime) :=
        (h_integrable.memLp_fourier_two h_memLp).toLp (𝓕 h)
      have hv₂ : v₂ = 𝓕 v₁ := by
        refine Lp.ext ?_
        exact (h_integrable.memLp_fourier_two h_memLp).coeFn_toLp.trans
          (h_integrable.coeFn_fourier_toLp h_memLp).symm
      have h1 : ∫ τ : SpaceTime, ‖𝓕 h τ‖ ^ 2 = ∫ τ : SpaceTime, ‖(v₂ : SpaceTime → ℂ) τ‖ ^ 2 :=
        integral_congr_ae ((h_integrable.memLp_fourier_two h_memLp).coeFn_toLp.mono fun _ hτ ↦ by
          dsimp only; rw [hτ])
      have h2 : ∫ ξ : SpaceTime, ‖h ξ‖ ^ 2 = ∫ ξ : SpaceTime, ‖(v₁ : SpaceTime → ℂ) ξ‖ ^ 2 :=
        integral_congr_ae (h_memLp.coeFn_toLp.mono fun _ hξ ↦ by dsimp only; rw [hξ])
      rw [h1, h2, integral_norm_sq_coeFn_lp v₂, integral_norm_sq_coeFn_lp v₁, hv₂,
        Lp.norm_fourier_eq]
    have hneg_int : (∫ ξ : SpaceTime, ‖h (-(-ξ))‖ ^ 2) = ∫ ξ : SpaceTime, ‖h (-ξ)‖ ^ 2 :=
      (Measure.measurePreserving_neg (volume : Measure SpaceTime)).integral_comp
        (Homeomorph.neg SpaceTime).measurableEmbedding
        (fun ξ : SpaceTime ↦ ‖h (-ξ)‖ ^ 2)
    have hdbl : (∫ ξ : SpaceTime, ‖h ξ‖ ^ 2) = ∫ ξ : SpaceTime, ‖h (-(-ξ))‖ ^ 2 := by
      simp only [neg_neg]
    rw [hplanch, hdbl, hneg_int]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [h, g_factor, fhat]
    simp only [neg_neg, norm_mul, starRingEnd_apply, norm_star, mul_pow]

theorem integral_norm_sq_inner_boostletAtom_tau
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∫ τ : SpaceTime, ‖inner ℂ (boostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2 =
      a ^ 2 * ∫ ξ : SpaceTime,
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
          ‖𝓕 ψ_fn (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2 :=
  (integrable_and_integral_norm_sq_inner_boostletAtom_tau hψ_int hψ_lp f ha θ).2

private lemma integrable_farFieldFlip {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) :
    Integrable (farFieldFlip ψ_fn) volume := by
  have hemb : MeasurableEmbedding swapST := swapST.toHomeomorph.measurableEmbedding
  have hcomp : farFieldFlip ψ_fn = ψ_fn ∘ swapST := by ext ς; rw [farFieldFlip_apply]; rfl
  rw [hcomp, ← hemb.integrable_map_iff, map_swapST_volume]
  exact hψ_int

private lemma memLp_farFieldFlip {ψ_fn : SpaceTime → ℂ} (hψ_lp : MemLp ψ_fn 2) :
    MemLp (farFieldFlip ψ_fn) 2 volume := by
  have hemb : MeasurableEmbedding swapST := swapST.toHomeomorph.measurableEmbedding
  change eLpNorm (farFieldFlip ψ_fn) 2 volume < ⊤
  have hcomp : farFieldFlip ψ_fn = ψ_fn ∘ swapST := by ext ς; rw [farFieldFlip_apply]; rfl
  rw [hcomp, ← hemb.eLpNorm_map_measure, map_swapST_volume]
  exact hψ_lp.eLpNorm_lt_top

/-- Spatial Plancherel identity and $L^2(\mathbb{R}^2_\tau)$-integrability for the far-field
boostlet coefficient at fixed $(a, \theta)$. -/
theorem integrable_and_integral_norm_sq_inner_farFieldBoostletAtom_tau
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Integrable
        (fun τ : SpaceTime ↦ ‖inner ℂ (farFieldBoostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2)
        volume ∧
      ∫ τ : SpaceTime, ‖inner ℂ (farFieldBoostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2 =
        a ^ 2 * ∫ ξ : SpaceTime,
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
            ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2 := by
  have hflip_int : Integrable (farFieldFlip ψ_fn) volume := integrable_farFieldFlip hψ_int
  have hflip_lp : MemLp (farFieldFlip ψ_fn) 2 volume := memLp_farFieldFlip hψ_lp
  have hqmp_swap : QuasiMeasurePreserving swapST volume volume := by
    refine ⟨swapST.continuous.measurable.aemeasurable, ?_⟩
    rw [map_swapST_volume]
  have hflip_eq : farFieldFlipLp (hψ_lp.toLp ψ_fn) = hflip_lp.toLp (farFieldFlip ψ_fn) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_farFieldFlipLp (hψ_lp.toLp ψ_fn),
      hqmp_swap.ae_eq_comp hψ_lp.coeFn_toLp, hflip_lp.coeFn_toLp] with ς h1 h2 h3
    rw [h1, h3, farFieldFlip_apply, farFieldFlip_apply]
    exact h2
  have hatom_eq : ∀ τ : SpaceTime,
      farFieldBoostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ =
        boostletAtomLp (hflip_lp.toLp (farFieldFlip ψ_fn)) ha θ τ := by
    intro τ
    rw [farFieldBoostletAtomLp_def, boostletAtomLp_def, hflip_eq]
  simp_rw [hatom_eq]
  exact integrable_and_integral_norm_sq_inner_boostletAtom_tau hflip_int hflip_lp f ha θ

theorem integral_norm_sq_inner_farFieldBoostletAtom_tau
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∫ τ : SpaceTime, ‖inner ℂ (farFieldBoostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2 =
      a ^ 2 * ∫ ξ : SpaceTime,
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
          ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2 :=
  (integrable_and_integral_norm_sq_inner_farFieldBoostletAtom_tau hψ_int hψ_lp f ha θ).2

/-! ### Lemma 3.4 and Theorem 3.1 (Admissibility and $L^2$-Isometry) -/

/-- Joint measurability in $(a, \theta, \tau) \in \mathbb{R} \times \mathbb{R} \times \mathbb{R}^2$
of the zero-extended boostlet inner product $\mathbf{1}_{a > 0} \langle \sigma(a, \theta, \tau)\psi,
f \rangle$. -/
theorem measurable_boostletUnitary_inner
    (ψ f : Lp ℂ 2 (volume : Measure SpaceTime)) :
    Measurable fun p : BoostletParamSpace ↦
      if ha : 0 < p.1 then inner ℂ (boostletUnitary ⟨p.1, ha, p.2.1, p.2.2⟩ ψ) f else 0 := by
  let U : Set BoostletParamSpace := {p : BoostletParamSpace | 0 < p.1}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_fst
  let g : U → ℂ := fun p ↦ inner ℂ (boostletUnitary ⟨p.1.1, p.2, p.1.2.1, p.1.2.2⟩ ψ) f
  have hcont_sub : Continuous g := by
    have hex : ∀ n : ℕ, ∃ φ : SpaceTime → ℂ,
        Continuous φ ∧ HasCompactSupport φ ∧ ∃ hmem : MemLp φ 2 volume,
          ‖ψ - hmem.toLp φ‖ ≤ ((n : ℝ) + 1)⁻¹ := by
      intro n
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((n : ℝ) + 1)⁻¹ :=
        ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))
      obtain ⟨φ, hcs, hdist, hcont, hmem⟩ :=
        (Lp.memLp ψ).exists_hasCompactSupport_eLpNorm_sub_le
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hpos.ne'
      refine ⟨φ, hcont, hcs, hmem, ?_⟩
      have hsub : ψ - hmem.toLp φ =ᵐ[volume] (ψ : SpaceTime → ℂ) - φ := by
        filter_upwards [Lp.coeFn_sub ψ (hmem.toLp φ), hmem.coeFn_toLp] with x h1 h2
        rw [h1, Pi.sub_apply, h2]
        rfl
      rw [Lp.norm_def, eLpNorm_congr_ae hsub]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hdist
    choose φ hφ_cont hφ_cs hφ_mem hφ_dist using hex
    let g_n : ℕ → U → ℂ := fun n p ↦
      inner ℂ (boostletUnitary ⟨p.1.1, p.2, p.1.2.1, p.1.2.2⟩ ((hφ_mem n).toLp (φ n))) f
    have happrox_cont : ∀ n : ℕ, Continuous (g_n n) := by
      intro n
      rw [continuous_iff_continuousAt]
      intro p₀
      obtain ⟨K, hK_comp, hK_supp⟩ := exists_compact_iff_hasCompactSupport.mpr (hφ_cs n)
      obtain ⟨Mφ, hMφ⟩ := hK_comp.exists_bound_of_continuousOn (hφ_cont n).continuousOn
      have hMφ_all : ∀ y : SpaceTime, ‖φ n y‖ ≤ max Mφ 0 := by
        intro y
        by_cases hy : y ∈ K
        · exact (hMφ y hy).trans (le_max_left _ _)
        · rw [hK_supp y hy, norm_zero]
          exact le_max_right _ _
      obtain ⟨R_K, hR_K⟩ := hK_comp.isBounded.exists_norm_le
      let R_K' : ℝ := max R_K 0
      let N_ball : Set U :=
        {p : U | p₀.1.1 / 2 < p.1.1} ∩ {p : U | p.1.1 < p₀.1.1 + 1} ∩
          {p : U | |p.1.2.1| < |p₀.1.2.1| + 1} ∩ {p : U | ‖p.1.2.2‖ < ‖p₀.1.2.2‖ + 1}
      have hN_open : IsOpen N_ball := by
        have h1 : IsOpen {p : U | p₀.1.1 / 2 < p.1.1} :=
          isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
        have h2 : IsOpen {p : U | p.1.1 < p₀.1.1 + 1} :=
          isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
        have h3 : IsOpen {p : U | |p.1.2.1| < |p₀.1.2.1| + 1} :=
          isOpen_lt (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).abs
            continuous_const
        have h4 : IsOpen {p : U | ‖p.1.2.2‖ < ‖p₀.1.2.2‖ + 1} :=
          isOpen_lt (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).norm
            continuous_const
        exact ((h1.inter h2).inter h3).inter h4
      have hN_nhds : N_ball ∈ 𝓝 p₀ := by
        refine hN_open.mem_nhds ?_
        simp only [N_ball, mem_inter_iff, mem_ofPred_eq]
        exact ⟨⟨⟨half_lt_self p₀.2, lt_add_one _⟩, lt_add_one _⟩, lt_add_one _⟩
      let E_aff : U → SpaceTime ≃ₜ SpaceTime := fun p ↦
        (Homeomorph.subRight p.1.2.2).trans
          (dilationBoostCLE p.1.1⁻¹ (inv_ne_zero p.2.ne') (-p.1.2.1)).toHomeomorph
      let F : U → SpaceTime → ℂ := fun p ς ↦
        f ς * starRingEnd ℂ (((p.1.1 : ℂ)⁻¹) * φ n (E_aff p ς))
      have heq_int : ∀ p : U, g_n n p = ∫ ς : SpaceTime, F p ς := by
        intro p
        have hmap_aff : Measure.map (E_aff p) (volume : Measure SpaceTime) =
            ENNReal.ofReal (p.1.1 ^ 2) • (volume : Measure SpaceTime) := by
          have hcomp_e : (⇑(E_aff p) : SpaceTime → SpaceTime) =
              (⇑(dilationBoostCLE p.1.1⁻¹ (inv_ne_zero p.2.ne') (-p.1.2.1))) ∘
                (fun ς : SpaceTime ↦ ς + (-p.1.2.2)) := by
            ext ς : 1
            simp [E_aff, sub_eq_add_neg]
          let Ainv := dilationBoostCLE p.1.1⁻¹ (inv_ne_zero p.2.ne') (-p.1.2.1)
          have hdet : LinearMap.det (Ainv : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
            (LinearEquiv.isUnit_det' Ainv.toLinearEquiv).ne_zero
          have hmap :=
            Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
          simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
          rw [hcomp_e,
            ← Measure.map_map Ainv.continuous.measurable (measurable_add_const (-p.1.2.2)),
            (measurePreserving_add_right (volume : Measure SpaceTime) (-p.1.2.2)).map_eq, hmap]
          congr 2
          change |(LinearMap.det Ainv.toLinearEquiv.toLinearMap)⁻¹| = p.1.1 ^ 2
          rw [det_dilationBoostCLE,
            abs_of_pos (inv_pos.mpr (sq_pos_of_pos (inv_pos.mpr p.2))), inv_pow, inv_inv]
        have hqmp : QuasiMeasurePreserving (E_aff p) volume volume := by
          refine ⟨(E_aff p).measurable.aemeasurable, ?_⟩
          rw [hmap_aff]
          exact Measure.AbsolutelyContinuous.rfl.smul_left _
        dsimp only [g_n]
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_boostletUnitary ⟨p.1.1, p.2, p.1.2.1, p.1.2.2⟩
            ((hφ_mem n).toLp (φ n)),
          hqmp.ae_eq_comp ((hφ_mem n).coeFn_toLp)] with ς h1 h2
        rw [h1, boostletAtom_apply, RCLike.inner_apply (𝕜 := ℂ)]
        have hE :
            matAction (dilationBoostMatrix p.1.1⁻¹ (-p.1.2.1)) (ς - p.1.2.2) = E_aff p ς := rfl
        have h2' : (((hφ_mem n).toLp (φ n) : SpaceTime → ℂ) (E_aff p ς)) = φ n (E_aff p ς) := h2
        rw [hE, h2']
      change ContinuousAt (fun p ↦ g_n n p) p₀
      simp_rw [heq_int]
      have hF_meas : ∀ p : U, AEStronglyMeasurable (F p) volume := by
        intro p
        refine (Lp.aestronglyMeasurable f).mul ?_
        exact (Complex.continuous_conj.comp (continuous_const.mul
          ((hφ_cont n).comp (E_aff p).continuous))).aestronglyMeasurable
      let R_big : ℝ :=
        ‖p₀.1.2.2‖ + 1 + 4 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K'
      let domFn : SpaceTime → ℝ :=
        (Metric.closedBall (0 : SpaceTime) R_big).indicator
          (fun ς ↦ ((2 / p₀.1.1) * max Mφ 0) * ‖f ς‖)
      have hF_bound : ∀ᶠ p in 𝓝 p₀, ∀ᵐ ς ∂(volume : Measure SpaceTime), ‖F p ς‖ ≤ domFn ς := by
        filter_upwards [hN_nhds] with p hp
        obtain ⟨⟨⟨hp_lo, hp_hi⟩, hθ_hi⟩, hτ_hi⟩ := hp
        refine Eventually.of_forall fun ς ↦ ?_
        by_cases hE_mem : E_aff p ς ∈ K
        · have hy_norm : ‖E_aff p ς‖ ≤ R_K' := (hR_K _ hE_mem).trans (le_max_left _ _)
          have hς_eq : ς = p.1.2.2 + matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς) := by
            have hE_def : E_aff p ς =
                matAction (dilationBoostMatrix p.1.1⁻¹ (-p.1.2.1)) (ς - p.1.2.2) := rfl
            rw [hE_def, ← matAction_mul, dilationBoostMatrix_mul_inv p.1.1 p.1.2.1 p.2.ne',
              matAction_one_mat, add_sub_cancel]
          have hmat_norm :
              ‖matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς)‖ ≤
                4 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by
            have hp₀_pos : 0 < p₀.1.1 := p₀.2
            have h0 : |E_aff p ς 0| ≤ R_K' := by
              have hsq := norm_sq_spaceTime_eq (E_aff p ς)
              have hny := norm_nonneg (E_aff p ς)
              have hRK0 : 0 ≤ R_K' := le_max_right _ _
              nlinarith [sq_abs (E_aff p ς 0), sq_nonneg (E_aff p ς 1)]
            have h1 : |E_aff p ς 1| ≤ R_K' := by
              have hsq := norm_sq_spaceTime_eq (E_aff p ς)
              have hny := norm_nonneg (E_aff p ς)
              have hRK0 : 0 ≤ R_K' := le_max_right _ _
              nlinarith [sq_abs (E_aff p ς 1), sq_nonneg (E_aff p ς 0)]
            have hcosh_le : Real.cosh p.1.2.1 ≤ Real.cosh (|p₀.1.2.1| + 1) := by
              rw [Real.cosh_le_cosh,
                abs_of_nonneg (by positivity : 0 ≤ |p₀.1.2.1| + 1)]
              exact hθ_hi.le
            have hsinh_le_cosh : |Real.sinh p.1.2.1| ≤ Real.cosh p.1.2.1 := by
              have hsq := Real.cosh_sq_sub_sinh_sq p.1.2.1
              have hcp := Real.cosh_pos p.1.2.1
              nlinarith [sq_abs (Real.sinh p.1.2.1)]
            have hsinh_le : |Real.sinh p.1.2.1| ≤ Real.cosh (|p₀.1.2.1| + 1) :=
              hsinh_le_cosh.trans hcosh_le
            have hcosh_pos : 0 < Real.cosh (|p₀.1.2.1| + 1) := Real.cosh_pos _
            have hRK_nonneg : 0 ≤ R_K' := le_max_right _ _
            have ha_pos : 0 < p.1.1 := p.2
            have ha_le : p.1.1 ≤ p₀.1.1 + 1 := hp_hi.le
            have hcomp0 : |matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς) 0| ≤
                2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by
              rw [matAction_zero, dilationBoostMatrix_def]
              dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]
              calc |p.1.1 * Real.cosh p.1.2.1 * E_aff p ς 0 +
                      -p.1.1 * Real.sinh p.1.2.1 * E_aff p ς 1|
                  ≤ |p.1.1 * Real.cosh p.1.2.1 * E_aff p ς 0| +
                      |-p.1.1 * Real.sinh p.1.2.1 * E_aff p ς 1| := abs_add_le _ _
                _ = p.1.1 * Real.cosh p.1.2.1 * |E_aff p ς 0| +
                      p.1.1 * |Real.sinh p.1.2.1| * |E_aff p ς 1| := by
                    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos ha_pos,
                      abs_of_pos (Real.cosh_pos _)]
                _ ≤ (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' +
                      (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by gcongr
                _ = 2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by ring
            have hcomp1 : |matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς) 1| ≤
                2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by
              rw [matAction_one, dilationBoostMatrix_def]
              dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]
              calc |-p.1.1 * Real.sinh p.1.2.1 * E_aff p ς 0 +
                      p.1.1 * Real.cosh p.1.2.1 * E_aff p ς 1|
                  ≤ |-p.1.1 * Real.sinh p.1.2.1 * E_aff p ς 0| +
                      |p.1.1 * Real.cosh p.1.2.1 * E_aff p ς 1| := abs_add_le _ _
                _ = p.1.1 * |Real.sinh p.1.2.1| * |E_aff p ς 0| +
                      p.1.1 * Real.cosh p.1.2.1 * |E_aff p ς 1| := by
                    rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos ha_pos,
                      abs_of_pos (Real.cosh_pos _)]
                _ ≤ (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' +
                      (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by gcongr
                _ = 2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by ring
            have hsq_le :
                ‖matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς)‖ ^ 2 ≤
                  (4 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K') ^ 2 := by
              rw [norm_sq_spaceTime_eq]
              have hsq0 : (matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς) 0) ^ 2 ≤
                  (2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K') ^ 2 :=
                sq_le_sq.mpr (by
                  rwa [abs_of_nonneg (by positivity :
                    0 ≤ 2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K')])
              have hsq1 : (matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς) 1) ^ 2 ≤
                  (2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K') ^ 2 :=
                sq_le_sq.mpr (by
                  rwa [abs_of_nonneg (by positivity :
                    0 ≤ 2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K')])
              nlinarith
            nlinarith [norm_nonneg (matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς)),
              (by positivity : 0 ≤ 4 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K')]
          have hς_mem : ς ∈ Metric.closedBall (0 : SpaceTime) R_big := by
            rw [Metric.mem_closedBall, dist_zero_right, hς_eq]
            calc ‖p.1.2.2 + matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς)‖
                ≤ ‖p.1.2.2‖ + ‖matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς)‖ :=
                  norm_add_le _ _
              _ ≤ (‖p₀.1.2.2‖ + 1) + 4 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' :=
                  add_le_add hτ_hi.le hmat_norm
              _ = R_big := rfl
          have hp₀_pos : 0 < p₀.1.1 := p₀.2
          have hM_nonneg : 0 ≤ max Mφ 0 := le_max_right _ _
          dsimp only [domFn, F]
          rw [Set.indicator_of_mem hς_mem, norm_mul, starRingEnd_apply, norm_star, norm_mul,
            norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.2]
          have hinv : p.1.1⁻¹ ≤ 2 / p₀.1.1 := by
            change p₀.1.1 / 2 < p.1.1 at hp_lo
            rw [inv_eq_one_div, div_le_div_iff₀ p.2 p₀.2]
            linarith
          have h2p : 0 ≤ 2 / p₀.1.1 := by positivity
          calc ‖f ς‖ * (p.1.1⁻¹ * ‖φ n (E_aff p ς)‖)
              ≤ ‖f ς‖ * ((2 / p₀.1.1) * max Mφ 0) := by
                gcongr
                exact hMφ_all _
            _ = ((2 / p₀.1.1) * max Mφ 0) * ‖f ς‖ := by ring
        · have hp₀_pos : 0 < p₀.1.1 := p₀.2
          have hM_nonneg : 0 ≤ max Mφ 0 := le_max_right _ _
          dsimp only [F]
          rw [hK_supp _ hE_mem, mul_zero, map_zero, mul_zero, norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ by positivity) ς
      have hbound_int : Integrable domFn volume := by
        have hball_lt :
            (volume : Measure SpaceTime) (Metric.closedBall (0 : SpaceTime) R_big) < ⊤ :=
          measure_closedBall_lt_top
        have hprod := (Lp.memLp f).norm.integrable_mul
          (memLp_indicator_const (μ := (volume : Measure SpaceTime)) 2
            (measurableSet_closedBall (x := (0 : SpaceTime)) (ε := R_big)).nullMeasurableSet
            ((2 / p₀.1.1) * max Mφ 0) (Or.inr hball_lt.ne))
        refine hprod.congr (Eventually.of_forall fun ς ↦ ?_)
        dsimp only [domFn]
        by_cases hς : ς ∈ Metric.closedBall (0 : SpaceTime) R_big
        · simp only [Pi.mul_apply, Set.indicator_of_mem hς]
          ring
        · simp only [Pi.mul_apply, Set.indicator_of_notMem hς, mul_zero]
      have hF_cont : ∀ᵐ ς ∂(volume : Measure SpaceTime), ContinuousAt (fun p : U ↦ F p ς) p₀ := by
        refine Eventually.of_forall fun ς ↦ Continuous.continuousAt ?_
        have ha_cont : Continuous fun p : U ↦ p.1.1 := continuous_fst.comp continuous_subtype_val
        have hθ_cont : Continuous fun p : U ↦ p.1.2.1 :=
          continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
        have hτ_cont : Continuous fun p : U ↦ p.1.2.2 :=
          continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
        have hE_cont : Continuous fun p : U ↦ E_aff p ς := by
          have hpair : Continuous fun p : U ↦
              ![p.1.1⁻¹ * (Real.cosh (-p.1.2.1) * (ς - p.1.2.2) 0 -
                  Real.sinh (-p.1.2.1) * (ς - p.1.2.2) 1),
                p.1.1⁻¹ * (-Real.sinh (-p.1.2.1) * (ς - p.1.2.2) 0 +
                  Real.cosh (-p.1.2.1) * (ς - p.1.2.2) 1)] := by
            rw [continuous_pi_iff]
            intro i
            fin_cases i
            · simp only
              refine (ha_cont.inv₀ fun p ↦ p.2.ne').mul ?_
              exact ((Real.continuous_cosh.comp hθ_cont.neg).mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
                    (continuous_const.sub hτ_cont))).sub
                ((Real.continuous_sinh.comp hθ_cont.neg).mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
                    (continuous_const.sub hτ_cont)))
            · simp only
              refine (ha_cont.inv₀ fun p ↦ p.2.ne').mul ?_
              exact ((Real.continuous_sinh.comp hθ_cont.neg).neg.mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
                    (continuous_const.sub hτ_cont))).add
                ((Real.continuous_cosh.comp hθ_cont.neg).mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
                    (continuous_const.sub hτ_cont)))
          have heqE : (fun p : U ↦ E_aff p ς) =
              (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
                (fun p : U ↦
                  ![p.1.1⁻¹ * (Real.cosh (-p.1.2.1) * (ς - p.1.2.2) 0 -
                      Real.sinh (-p.1.2.1) * (ς - p.1.2.2) 1),
                    p.1.1⁻¹ * (-Real.sinh (-p.1.2.1) * (ς - p.1.2.2) 0 +
                      Real.cosh (-p.1.2.1) * (ς - p.1.2.2) 1)]) := by
            ext p : 1
            apply spaceTime_ext <;>
              simp [E_aff, dilationBoostCLE_apply, matAction_def, dilationBoostMatrix_def] <;> ring
          rw [heqE]
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpair
        exact continuous_const.mul (Complex.continuous_conj.comp
          (((Complex.continuous_ofReal.comp ha_cont).inv₀
            fun p ↦ Complex.ofReal_ne_zero.mpr p.2.ne').mul ((hφ_cont n).comp hE_cont)))
      exact continuousAt_of_dominated
        (Eventually.of_forall hF_meas) hF_bound hbound_int hF_cont
    have hunif : TendstoUniformly g_n g atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (‖f‖ / ε)
      refine eventually_atTop.mpr ⟨N, fun n hn p ↦ ?_⟩
      dsimp only [g_n, g]
      have hnorm_symm : ‖(hφ_mem n).toLp (φ n) - ψ‖ = ‖ψ - (hφ_mem n).toLp (φ n)‖ :=
        norm_sub_rev _ _
      rw [dist_comm, dist_eq_norm, ← inner_sub_left, ← map_sub]
      calc ‖inner ℂ (boostletUnitary ⟨p.1.1, p.2, p.1.2.1, p.1.2.2⟩ ((hφ_mem n).toLp (φ n) - ψ)) f‖
          ≤ ‖boostletUnitary ⟨p.1.1, p.2, p.1.2.1, p.1.2.2⟩ ((hφ_mem n).toLp (φ n) - ψ)‖ * ‖f‖ :=
            norm_inner_le_norm _ _
        _ = ‖ψ - (hφ_mem n).toLp (φ n)‖ * ‖f‖ := by
            rw [LinearIsometryEquiv.norm_map, hnorm_symm]
        _ ≤ ((n : ℝ) + 1)⁻¹ * ‖f‖ := by
            gcongr
            exact hφ_dist n
        _ < ε := by
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            rw [inv_mul_lt_iff₀ hn1]
            have hlt : ‖f‖ / ε < (n : ℝ) + 1 := by
              have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              linarith
            exact (div_lt_iff₀ hε).mp hlt
    exact hunif.continuous (Eventually.of_forall happrox_cont).frequently
  have hext_eq : (fun p : BoostletParamSpace ↦
      if ha : 0 < p.1 then inner ℂ (boostletUnitary ⟨p.1, ha, p.2.1, p.2.2⟩ ψ) f else 0) =
      Function.extend Subtype.val g 0 := by
    ext p
    by_cases ha : 0 < p.1
    · rw [dite_eq_left ha]
      have hsub : Subtype.val (⟨p, ha⟩ : U) = p := rfl
      conv_rhs => rw [← hsub]
      exact (Subtype.val_injective.extend_apply g 0 ⟨p, ha⟩).symm
    · rw [dite_eq_right ha]
      exact (Function.extend_apply' (f := Subtype.val) g 0 p
        (fun ⟨⟨q, hq⟩, hEq⟩ ↦ ha (hEq ▸ hq))).symm
  rw [hext_eq]
  exact (MeasurableEmbedding.subtype_coe hU_open.measurableSet).measurable_extend
    hcont_sub.measurable measurable_const

/-- Lemma 3.4 (`\label{lmm:admissible}`, Eq. 23, Appendix D): for every signal
$f \in L^2(\mathbb{R}^2)$ and near-field mother boostlet $\psi \in L^1(\mathbb{R}^2) \cap
L^2(\mathbb{R}^2)$ with $\hat{\psi}(\xi) = 0$ on $\mathcal{C}^{\mathrm{far}}$,
$|\hat{\psi}(-\eta)| = |\hat{\psi}(\eta)|$, and finite admissibility constant $\Delta(\psi)$,
$\int_{\mathbb{B}} (|\langle f, \psi_{a,\theta,\tau}\rangle|^2 +
|\langle f, \psi_{a,\theta,\tau}^*\rangle|^2)\,a^{-3}\,\mathrm{d}a\,\mathrm{d}\theta\,\mathrm{d}\tau
= \Delta(\psi) \|f\|_{L^2(\mathbb{R}^2)}^2$. -/
theorem lmm_admissible
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (hcone : ∀ η ∈ farFieldCone, 𝓕 ψ_fn η = 0)
    (hsym : ∀ η : SpaceTime, ‖𝓕 ψ_fn (-η)‖ = ‖𝓕 ψ_fn η‖)
    (hΔ : IntegrableOn (fun ξ : SpaceTime ↦ ‖𝓕 ψ_fn ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
      posNearFieldCone volume)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) :
    IntegrableOn (boostletEnergyIntegrand (hψ_lp.toLp ψ_fn) f) boostletParamSet volume ∧
      ∫ p in boostletParamSet, boostletEnergyIntegrand (hψ_lp.toLp ψ_fn) f p =
        boostletAdmissibilityConst ψ_fn * ‖f‖ ^ 2 := by
  let ψ := hψ_lp.toLp ψ_fn
  let G : BoostletParamSpace → ℝ := boostletEnergyIntegrand ψ f
  have hG_nonneg : ∀ p : BoostletParamSpace, 0 ≤ G p := by
    intro p
    dsimp only [G]
    rw [boostletEnergyIntegrand_def]
    split_ifs with ha
    · positivity
    · exact le_rfl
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
  let fhat : SpaceTime → ℂ := ⇑(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime))
  have hfhat_aem : AEStronglyMeasurable fhat volume :=
    (Lp.memLp (𝓕 f : Lp ℂ 2 volume)).aestronglyMeasurable
  have hf2_int : Integrable (fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hfhat_aem).mp (Lp.memLp (𝓕 f : Lp ℂ 2 volume))
  have hcont1 : Continuous (𝓕 ψ_fn) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hψ_int
  have hflip_int : Integrable (farFieldFlip ψ_fn) volume := integrable_farFieldFlip hψ_int
  have hcont2 : Continuous (𝓕 (farFieldFlip ψ_fn)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hflip_int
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
  let H : (ℝ × ℝ) → SpaceTime → ℝ := fun q ξ ↦
    ‖fhat ξ‖ ^ 2 *
      ((‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
          ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) / q.1)
  have hH_nonneg : ∀ q ξ, 0 < q.1 → 0 ≤ H q ξ := by
    intro q ξ hq
    dsimp only [H]
    positivity
  have hH_aem : AEStronglyMeasurable (Function.uncurry H) ((volume.prod volume).prod volume) := by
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
    have hGrhs_meas : Measurable fun p : (ℝ × ℝ) × SpaceTime ↦
        (‖𝓕 ψ_fn (matAction (dilationBoostMatrix p.1.1 p.1.2)ᵀ p.2)‖ ^ 2 +
          ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix p.1.1 p.1.2)ᵀ p.2)‖ ^ 2) /
          p.1.1 := by
      refine Measurable.div ?_ measurable_fst.fst
      exact ((hcont1.comp hact_cont).measurable.norm.pow_const 2).add
        ((hcont2.comp hact_cont).measurable.norm.pow_const 2)
    dsimp only [Function.uncurry, H]
    exact (hfhat_aem.comp_snd.norm.pow 2).mul hGrhs_meas.aestronglyMeasurable
  have hH_xi_int : ∀ q : ℝ × ℝ, 0 < q.1 → Integrable (H q) volume := by
    intro q hq
    let B : ℝ := 2 * (∫ x : SpaceTime, ‖ψ_fn x‖) ^ 2 / q.1
    have hact_cont : Continuous fun ξ : SpaceTime ↦ matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ := by
      rw [dilationBoostMatrix_transpose]
      exact (dilationBoostCLE q.1 hq.ne' q.2).continuous
    have hHq_aem : AEStronglyMeasurable (H q) volume := by
      dsimp only [H]
      exact (hfhat_aem.norm.pow 2).mul (Measurable.div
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
  have hΔ_nonneg : 0 ≤ boostletAdmissibilityConst ψ_fn := by
    rw [boostletAdmissibilityConst_def]
    have hpos_meas : MeasurableSet posNearFieldCone :=
      (measurableSet_lt measurable_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
        (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.norm
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
    refine setIntegral_nonneg hpos_meas fun ξ hξ ↦ ?_
    rcases hξ with ⟨hk, hω⟩
    rw [abs_lt] at hω
    have hden : 0 < (ξ 0) ^ 2 - (ξ 1) ^ 2 := by nlinarith
    exact div_nonneg (sq_nonneg _) hden.le
  have htot_lint :
      (∫⁻ p in boostletParamSet, ENNReal.ofReal (G p)) =
        ENNReal.ofReal (boostletAdmissibilityConst ψ_fn * ‖f‖ ^ 2) := by
    have hG_enn_meas : Measurable fun p : BoostletParamSpace ↦ ENNReal.ofReal (G p) :=
      ENNReal.measurable_ofReal.comp hG_meas
    have h1 : (∫⁻ p in boostletParamSet, ENNReal.ofReal (G p)) =
        ∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ)) := by
      have hG2_meas : Measurable fun p : (ℝ × ℝ) × SpaceTime ↦
          ENNReal.ofReal (G (p.1.1, p.1.2, p.2)) :=
        hG_enn_meas.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
      have hstep1 : (∫⁻ p in boostletParamSet, ENNReal.ofReal (G p)) =
          ∫⁻ a : ℝ in Ioi (0 : ℝ),
            ∫⁻ θ : ℝ, ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (a, θ, τ)) := by
        rw [boostletParamSet_def, Measure.volume_eq_prod,
          setLIntegral_prod (fun p : ℝ × ℝ × SpaceTime ↦ ENNReal.ofReal (G p))
            hG_enn_meas.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
        have hGa_meas : Measurable fun p2 : ℝ × SpaceTime ↦ ENNReal.ofReal (G (a, p2)) :=
          hG_enn_meas.comp (measurable_const.prodMk measurable_id)
        rw [Measure.volume_eq_prod,
          setLIntegral_prod (fun p2 : ℝ × SpaceTime ↦ ENNReal.ofReal (G (a, p2)))
            hGa_meas.aemeasurable]
        simp_rw [setLIntegral_univ]
      have hstep2 : (∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ))) =
          ∫⁻ a : ℝ in Ioi (0 : ℝ),
            ∫⁻ θ : ℝ, ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (a, θ, τ)) := by
        rw [Measure.volume_eq_prod,
          setLIntegral_prod
            (fun q : ℝ × ℝ ↦ ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ)))
            hG2_meas.lintegral_prod_right'.aemeasurable]
        simp_rw [setLIntegral_univ]
      exact hstep1.trans hstep2.symm
    have h2 : (∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ))) =
        ∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          ∫⁻ ξ : SpaceTime, ENNReal.ofReal (H q ξ) := by
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q hq ↦ ?_
      exact htau_lint q hq.1
    have h3 : (∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          ∫⁻ ξ : SpaceTime, ENNReal.ofReal (H q ξ)) =
        ∫⁻ ξ : SpaceTime,
          ∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal (H q ξ) := by
      let F_H : (ℝ × ℝ) → SpaceTime → ℝ≥0∞ := fun q ξ ↦ ENNReal.ofReal (H q ξ)
      have hH_enn_aem : AEMeasurable (Function.uncurry F_H)
          (((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).prod volume) :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          (hH_aem.aemeasurable.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))
      exact (lintegral_prod (Function.uncurry F_H) hH_enn_aem).symm.trans
        (lintegral_prod_symm (Function.uncurry F_H) hH_enn_aem)
    have hinner_ξ : ∀ ξ ∈ nearFieldCone ∪ farFieldCone,
        (∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal (H q ξ)) =
          ENNReal.ofReal (‖fhat ξ‖ ^ 2 * boostletAdmissibilityConst ψ_fn) := by
      intro ξ hξ
      have hint_q1 := integrableOn_coneFreqIntegral hcone hsym hΔ hξ
      have hswap_mem : swapST ξ ∈ nearFieldCone ∪ farFieldCone := by
        rcases hξ with hnear | hfar
        · exact Or.inr (swapST_mem_farFieldCone_iff.mpr hnear)
        · exact Or.inl (swapST_mem_nearFieldCone_iff.mpr hfar)
      have hint_q2 : IntegrableOn
          (fun q : ℝ × ℝ ↦
            ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1)
          (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
        refine (integrableOn_coneFreqIntegral hcone hsym hΔ hswap_mem).congr_fun
          (fun q _ ↦ ?_) (measurableSet_Ioi.prod MeasurableSet.univ)
        dsimp only
        rw [fourier_farFieldFlip, matAction_dilationBoostTranspose_swapST]
      have hint_Hq : IntegrableOn (fun q : ℝ × ℝ ↦ H q ξ)
          (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
        have hfun : (fun q : ℝ × ℝ ↦ H q ξ) = fun q : ℝ × ℝ ↦ ‖fhat ξ‖ ^ 2 *
            (‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1 +
              ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1) := by
          ext q
          dsimp only [H]
          ring
        rw [hfun]
        exact (hint_q1.add hint_q2).const_mul _
      rw [Measure.volume_eq_prod,
        ← ofReal_integral_eq_lintegral_ofReal hint_Hq
          (ae_restrict_of_forall_mem (measurableSet_Ioi.prod MeasurableSet.univ)
            fun q hq ↦ hH_nonneg q ξ hq.1)]
      congr 1
      have hfun : (fun q : ℝ × ℝ ↦ H q ξ) = fun q : ℝ × ℝ ↦ ‖fhat ξ‖ ^ 2 *
          (‖𝓕 ψ_fn (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1 +
            ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1) := by
        ext q
        dsimp only [H]
        ring
      rw [hfun, integral_const_mul, integral_add hint_q1 hint_q2]
      change ‖fhat ξ‖ ^ 2 * (coneFreqIntegral ψ_fn ξ + coneFreqIntegral (farFieldFlip ψ_fn) ξ) = _
      rw [coneFreqIntegral_add_farFieldFlip_eq hcone hsym hξ]
    rw [h1, h2, h3,
      lintegral_congr_ae (ae_mem_nearFieldCone_union_farFieldCone.mono hinner_ξ),
      ← ofReal_integral_eq_lintegral_ofReal (hf2_int.mul_const (boostletAdmissibilityConst ψ_fn))
        (Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _) hΔ_nonneg),
      integral_mul_const, integral_norm_sq_coeFn_lp (𝓕 f : Lp ℂ 2 volume),
      Lp.norm_fourier_eq, mul_comm]
  refine ⟨?_, ?_⟩
  · refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG_nonneg), htot_lint]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG_nonneg)
        hG_meas.aestronglyMeasurable,
      htot_lint, ENNReal.toReal_ofReal (mul_nonneg hΔ_nonneg (sq_nonneg _))]

/-- Theorem 3.1 (`\label{thm:admissible}`, Eq. 24, Appendix E): if $\psi \in L^1(\mathbb{R}^2) \cap
L^2(\mathbb{R}^2)$ is a near-field mother boostlet with $\Delta(\psi) = 1$, then $\psi$ is an
admissible boostlet in 2D space-time (`IsAdmissibleBoostlet`). -/
theorem thm_admissible
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (hcone : ∀ η ∈ farFieldCone, 𝓕 ψ_fn η = 0)
    (hsym : ∀ η : SpaceTime, ‖𝓕 ψ_fn (-η)‖ = ‖𝓕 ψ_fn η‖)
    (hΔ_int : IntegrableOn (fun ξ : SpaceTime ↦ ‖𝓕 ψ_fn ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
      posNearFieldCone volume)
    (hΔ_eq : boostletAdmissibilityConst ψ_fn = 1) :
    IsAdmissibleBoostlet (hψ_lp.toLp ψ_fn) := by
  refine isAdmissibleBoostlet_of_norm_sq_eq fun f ↦ ?_
  obtain ⟨hint, heq⟩ := lmm_admissible hψ_int hψ_lp hcone hsym hΔ_int f
  rw [hΔ_eq, one_mul] at heq
  exact ⟨hint, heq⟩

end Papers.arxiv_2403_11362
