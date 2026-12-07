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

public import Papers.arxiv_2403_11362.GroupAndMatrices
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Fourier.ChangeOfVariables
public import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Continuous Boostlet Transform and Unitary Representation of $\mathbb{B}$

This module formalizes Section 3.1 of Zea, Laudato, and Andén (`arXiv:2403.11362v1`):

* Definition 3.2 (`boostletAtom`, `farFieldFlip`, `farFieldBoostletAtom`): the dilated, boosted,
  and translated near-field boostlet $\psi_{a,\theta,\tau}(\varsigma) =
  a^{-1}\psi(D_a^{-1}B_\theta^{-1}(\varsigma-\tau))$ (Eq. 14) and far-field boostlet
  $\psi^*(x, t) = \psi(t, x)$ (Eq. 17).
* Equations (15)–(17) (`fourier_boostletAtom`, `fourier_farFieldFlip`,
  `fourier_boostletAtom_eq_zero_of_farFieldCone`): the Fourier transform formula
  $\hat{\psi}_{a,\theta,\tau}(\xi) = a e^{-2\pi i \tau^\top \xi}\hat{\psi}(M_{a,\theta}^\top\xi)$
  and invariance of near-field and far-field Fourier cone supports.
* Lemma 3.2 (`boostletUnitary`, `boostletUnitary_mul`, `inner_boostletUnitary`): the unitary
  representation $\sigma : \mathbb{B} \to \mathfrak{U}(L^2(\mathbb{R}^2))$ (Eq. 20, Appendix B).
* Definition 3.3 (`continuousBoostletTransform`): the continuous boostlet transform
  $\mathcal{B}_f(a,\theta,\tau) = (\langle f, \psi_{a,\theta,\tau}\rangle,
  \langle f, \psi_{a,\theta,\tau}^*\rangle)$ (Eq. 18).
-/

public section

open MeasureTheory
open scoped ComplexConjugate ENNReal FourierTransform Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_11362

/-! ### Space-Time Coordinate Swap $\psi^*(x, t) = \psi(t, x)$ (Eq. 17) -/

/-- Orthogonal reflection swapping spatial and temporal coordinates $(x, t) \mapsto (t, x)$ on
`SpaceTime` (Eq. 17). -/
noncomputable def swapST : SpaceTime ≃ₗᵢ[ℝ] SpaceTime where
  toFun ς := mkST (ς 1) (ς 0)
  invFun ς := mkST (ς 1) (ς 0)
  map_add' u v := by
    apply spaceTime_ext <;> simp
  map_smul' c u := by
    apply spaceTime_ext <;> simp
  left_inv u := by
    apply spaceTime_ext <;> simp
  right_inv u := by
    apply spaceTime_ext <;> simp
  norm_map' u := by
    change ‖mkST (u 1) (u 0)‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_spaceTime_eq, norm_sq_spaceTime_eq]
    simp only [mkST_zero, mkST_one]
    ring

@[simp]
theorem swapST_apply_zero (ς : SpaceTime) : swapST ς 0 = ς 1 :=
  mkST_zero _ _

@[simp]
theorem swapST_apply_one (ς : SpaceTime) : swapST ς 1 = ς 0 :=
  mkST_one _ _

@[simp]
theorem swapST_symm : swapST.symm = swapST := by
  ext u : 1
  apply spaceTime_ext <;> rfl

@[simp]
theorem swapST_involutive (ς : SpaceTime) : swapST (swapST ς) = ς :=
  swapST.left_inv ς

theorem swapST_mem_nearFieldCone_iff {ξ : SpaceTime} :
    swapST ξ ∈ nearFieldCone ↔ ξ ∈ farFieldCone := by
  change |(swapST ξ) 1| < |(swapST ξ) 0| ↔ |ξ 0| < |ξ 1|
  rw [swapST_apply_zero, swapST_apply_one]

theorem swapST_mem_farFieldCone_iff {ξ : SpaceTime} :
    swapST ξ ∈ farFieldCone ↔ ξ ∈ nearFieldCone := by
  change |(swapST ξ) 0| < |(swapST ξ) 1| ↔ |ξ 1| < |ξ 0|
  rw [swapST_apply_zero, swapST_apply_one]

theorem swapST_adjoint_eq :
    ContinuousLinearMap.adjoint (swapST.toContinuousLinearEquiv : SpaceTime →L[ℝ] SpaceTime) =
      (swapST.toContinuousLinearEquiv : SpaceTime →L[ℝ] SpaceTime) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪u, swapST v⟫ = ⟪swapST u, v⟫
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Fin.sum_univ_two, dotProduct,
    swapST_apply_zero, swapST_apply_one]
  ring

theorem abs_det_swapST :
    |LinearMap.det (swapST.toContinuousLinearEquiv.toLinearEquiv.toLinearMap)| = 1 := by
  let L : SpaceTime →ₗ[ℝ] SpaceTime := swapST.toContinuousLinearEquiv.toLinearEquiv.toLinearMap
  have hcomp : L.comp L = LinearMap.id := by
    ext u : 1
    apply spaceTime_ext <;> simp [L]
  have hdet_sq : LinearMap.det L ^ 2 = 1 := by
    calc LinearMap.det L ^ 2 = LinearMap.det L * LinearMap.det L := sq _
      _ = LinearMap.det (L.comp L) := (LinearMap.det_comp L L).symm
      _ = LinearMap.det (LinearMap.id : SpaceTime →ₗ[ℝ] SpaceTime) := by rw [hcomp]
      _ = 1 := LinearMap.det_id
  have habs_sq : |LinearMap.det L| ^ 2 = 1 ^ 2 := by
    rw [sq_abs, hdet_sq, one_pow]
  nlinarith [abs_nonneg (LinearMap.det L)]

theorem map_swapST_volume :
    Measure.map swapST (volume : Measure SpaceTime) = (volume : Measure SpaceTime) := by
  have hlin := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime)
    (LinearEquiv.isUnit_det' swapST.toContinuousLinearEquiv.toLinearEquiv).ne_zero
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hlin
  have habs :
      |(LinearMap.det swapST.toContinuousLinearEquiv.toLinearEquiv.toLinearMap)⁻¹| = 1 := by
    rw [abs_inv, abs_det_swapST, inv_one]
  change Measure.map swapST.toContinuousLinearEquiv volume = volume
  rw [hlin]
  change ENNReal.ofReal
      |(LinearMap.det swapST.toContinuousLinearEquiv.toLinearEquiv.toLinearMap)⁻¹| • volume =
    volume
  rw [habs, ENNReal.ofReal_one, one_smul]

/-- Far-field flip $\psi^*(x, t) = \psi(t, x)$ of a spatiotemporal function (Eq. 17). -/
noncomputable def farFieldFlip (ψ : SpaceTime → ℂ) (ς : SpaceTime) : ℂ :=
  ψ (swapST ς)

theorem farFieldFlip_apply (ψ : SpaceTime → ℂ) (ς : SpaceTime) :
    farFieldFlip ψ ς = ψ (swapST ς) := by
  unfold farFieldFlip
  rfl

/-- Fourier transform of the far-field flip: $\widehat{\psi^*}(\xi) = \hat{\psi}(k, \omega)$
with coordinates swapped, i.e., $\widehat{\psi^*}(k, \omega) = \hat{\psi}(\omega, k)$ (Eq. 17). -/
theorem fourier_farFieldFlip (ψ : SpaceTime → ℂ) (ξ : SpaceTime) :
    𝓕 (farFieldFlip ψ) ξ = 𝓕 ψ (swapST ξ) := by
  have hcomp : farFieldFlip ψ = ψ ∘ swapST.toContinuousLinearEquiv := rfl
  have hsymm_cle : swapST.toContinuousLinearEquiv.symm = swapST.toContinuousLinearEquiv := by
    ext u <;> rfl
  rw [hcomp, ContinuousLinearEquiv.fourier_comp, hsymm_cle, swapST_adjoint_eq,
    abs_det_swapST, inv_one, one_smul]
  rfl

/-- If $\hat{\psi}$ vanishes on $\mathcal{C}^{\mathrm{far}}$, then $\widehat{\psi^*}$ vanishes
on $\mathcal{C}^{\mathrm{near}}$ (Eq. 17). -/
theorem fourier_farFieldFlip_eq_zero_of_nearFieldCone {ψ : SpaceTime → ℂ}
    (hψ : ∀ ξ ∈ farFieldCone, 𝓕 ψ ξ = 0) {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone) :
    𝓕 (farFieldFlip ψ) ξ = 0 := by
  rw [fourier_farFieldFlip]
  exact hψ _ (swapST_mem_farFieldCone_iff.mpr hξ)

/-! ### Boostlet Atoms and Fourier Transform Formula (Def. 3.2, Eqs. 14–17) -/

/-- Dilated, boosted, and translated boostlet function
$\psi_{a,\theta,\tau}(\varsigma) = a^{-1}\psi(D_a^{-1}B_\theta^{-1}(\varsigma - \tau)) =
a^{-1}\psi(M_{a,\theta}^{-1}(\varsigma - \tau))$ (Definition 3.2, Eq. 14). -/
noncomputable def boostletAtom (ψ : SpaceTime → ℂ) (a θ : ℝ) (τ ς : SpaceTime) : ℂ :=
  ((a : ℂ)⁻¹) * ψ (matAction (dilationBoostMatrix a⁻¹ (-θ)) (ς - τ))

theorem boostletAtom_apply (ψ : SpaceTime → ℂ) (a θ : ℝ) (τ ς : SpaceTime) :
    boostletAtom ψ a θ τ ς =
      ((a : ℂ)⁻¹) * ψ (matAction (dilationBoostMatrix a⁻¹ (-θ)) (ς - τ)) := by
  unfold boostletAtom
  rfl

/-- Far-field boostlet atom $\psi_{a,\theta,\tau}^* = (\psi^*)_{a,\theta,\tau}$ obtained by
dilating, boosting, and translating the flipped mother boostlet $\psi^*$ (Eqs. 17–18). -/
noncomputable def farFieldBoostletAtom (ψ : SpaceTime → ℂ) (a θ : ℝ) (τ ς : SpaceTime) : ℂ :=
  boostletAtom (farFieldFlip ψ) a θ τ ς

theorem farFieldBoostletAtom_apply (ψ : SpaceTime → ℂ) (a θ : ℝ) (τ ς : SpaceTime) :
    farFieldBoostletAtom ψ a θ τ ς = boostletAtom (farFieldFlip ψ) a θ τ ς := by
  unfold farFieldBoostletAtom
  rfl

/-- Spatial translation law for the Fourier integral:
$\mathcal{F}[g(\cdot - \tau)](\xi) = e^{-2\pi i \tau^\top \xi}\,\hat{g}(\xi)$. -/
theorem fourier_comp_sub_right (g : SpaceTime → ℂ) (τ ξ : SpaceTime) :
    𝓕 (fun ς ↦ g (ς - τ)) ξ = (𝐞 (-⟪τ, ξ⟫) : ℂ) * 𝓕 g ξ := by
  simp only [Real.fourier_eq]
  have hshift := MeasureTheory.integral_sub_right_eq_self
    (μ := (volume : Measure SpaceTime)) (fun ς ↦ 𝐞 (-⟪ς + τ, ξ⟫) • g ς) τ
  have hrew : (fun ς ↦ 𝐞 (-⟪ς, ξ⟫) • g (ς - τ)) =
      fun ς ↦ 𝐞 (-⟪(ς - τ) + τ, ξ⟫) • g (ς - τ) := by
    ext ς
    rw [sub_add_cancel]
  have hpull : (𝐞 (-⟪τ, ξ⟫) : ℂ) * ∫ v : SpaceTime, 𝐞 (-⟪v, ξ⟫) • g v =
      ∫ v : SpaceTime, (𝐞 (-⟪τ, ξ⟫) : ℂ) * (𝐞 (-⟪v, ξ⟫) • g v) := by
    rw [← integral_const_mul]
  rw [hrew, hshift, hpull]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ς ↦ ?_)
  dsimp only
  have hinner : -⟪ς + τ, ξ⟫ = -⟪τ, ξ⟫ + -⟪ς, ξ⟫ := by
    rw [inner_add_left]
    ring
  rw [hinner, AddChar.map_add_eq_mul, mul_smul]
  rfl

/-- Fourier transform of a boostlet atom (Eq. 15):
$\hat{\psi}_{a,\theta,\tau}(\xi) = a e^{-2\pi i \tau^\top \xi}\hat{\psi}(M_{a,\theta}^\top \xi)$
for $a > 0$, $\theta \in \mathbb{R}$, and $\tau, \xi \in \mathbb{R}^2$. -/
theorem fourier_boostletAtom (ψ : SpaceTime → ℂ) {a : ℝ} (ha : 0 < a) (θ : ℝ)
    (τ ξ : SpaceTime) :
    𝓕 (boostletAtom ψ a θ τ) ξ =
      (a : ℂ) * (𝐞 (-⟪τ, ξ⟫) : ℂ) * 𝓕 ψ (matAction (dilationBoostMatrix a θ)ᵀ ξ) := by
  let A := dilationBoostCLE a ha.ne' θ
  have hAinv : A.symm = dilationBoostCLE a⁻¹ (inv_ne_zero ha.ne') (-θ) :=
    dilationBoostCLE_symm a ha.ne' θ
  have hrew : boostletAtom ψ a θ τ =
      fun ς ↦ ((a : ℂ)⁻¹) * (ψ ∘ A.symm) (ς - τ) := by
    ext ς
    rfl
  have hconst : 𝓕 (fun ς ↦ ((a : ℂ)⁻¹) * (ψ ∘ A.symm) (ς - τ)) ξ =
      ((a : ℂ)⁻¹) * 𝓕 (fun ς ↦ (ψ ∘ A.symm) (ς - τ)) ξ := by
    simp only [Real.fourier_eq, Circle.smul_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ς ↦ ?_)
    ring
  have hsymm2 : (dilationBoostCLE a⁻¹ (inv_ne_zero ha.ne') (-θ)).symm =
      dilationBoostCLE a ha.ne' θ := by
    ext u <;>
      simp [dilationBoostCLE_symm, dilationBoostCLE_apply, matAction_def, dilationBoostMatrix_def]
  rw [hrew, hconst, fourier_comp_sub_right, ContinuousLinearEquiv.fourier_comp, hAinv,
    hsymm2, dilationBoostCLE_adjoint_eq, det_dilationBoostCLE, Complex.real_smul]
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have habs : |(a⁻¹) ^ 2|⁻¹ = a ^ 2 := by
    rw [abs_of_pos (sq_pos_of_pos (inv_pos.mpr ha)), inv_pow, inv_inv]
  rw [habs]
  push_cast
  have halg : ((a : ℂ)⁻¹) * ((𝐞 (-⟪τ, ξ⟫) : ℂ) * ((a : ℂ) ^ 2 *
      𝓕 ψ (dilationBoostCLE a ha.ne' θ ξ))) =
      (a : ℂ) * (𝐞 (-⟪τ, ξ⟫) : ℂ) * 𝓕 ψ (dilationBoostCLE a ha.ne' θ ξ) := by
    field_simp [ha_ne]
  rw [halg]
  rfl

/-- Near-field cone support invariance (Eq. 16): if $\hat{\psi}$ vanishes on
$\mathcal{C}^{\mathrm{far}}$, then $\hat{\psi}_{a,\theta,\tau}$ vanishes on
$\mathcal{C}^{\mathrm{far}}$ for all $a > 0$, $\theta \in \mathbb{R}$, $\tau \in \mathbb{R}^2$. -/
theorem fourier_boostletAtom_eq_zero_of_farFieldCone {ψ : SpaceTime → ℂ}
    (hψ : ∀ ξ ∈ farFieldCone, 𝓕 ψ ξ = 0) {a : ℝ} (ha : 0 < a) (θ : ℝ) (τ : SpaceTime)
    {ξ : SpaceTime} (hξ : ξ ∈ farFieldCone) :
    𝓕 (boostletAtom ψ a θ τ) ξ = 0 := by
  rw [fourier_boostletAtom ψ ha θ τ ξ, dilationBoostMatrix_transpose]
  have hmem : matAction (dilationBoostMatrix a θ) ξ ∈ farFieldCone :=
    dilationBoost_mem_farFieldCone ha.ne' θ hξ
  rw [hψ _ hmem, mul_zero]

/-- Far-field cone support invariance (Eq. 17): if $\hat{\psi}$ vanishes on
$\mathcal{C}^{\mathrm{far}}$, then $\widehat{\psi^*}_{a,\theta,\tau}$ vanishes on
$\mathcal{C}^{\mathrm{near}}$ for all $a > 0$, $\theta \in \mathbb{R}$, $\tau \in \mathbb{R}^2$. -/
theorem fourier_farFieldBoostletAtom_eq_zero_of_nearFieldCone {ψ : SpaceTime → ℂ}
    (hψ : ∀ ξ ∈ farFieldCone, 𝓕 ψ ξ = 0) {a : ℝ} (ha : 0 < a) (θ : ℝ) (τ : SpaceTime)
    {ξ : SpaceTime} (hξ : ξ ∈ nearFieldCone) :
    𝓕 (farFieldBoostletAtom ψ a θ τ) ξ = 0 := by
  unfold farFieldBoostletAtom
  rw [fourier_boostletAtom (farFieldFlip ψ) ha θ τ ξ, dilationBoostMatrix_transpose]
  have hmem : matAction (dilationBoostMatrix a θ) ξ ∈ nearFieldCone :=
    dilationBoost_mem_nearFieldCone ha.ne' θ hξ
  rw [fourier_farFieldFlip_eq_zero_of_nearFieldCone hψ hmem, mul_zero]

/-! ### Unitary Representation $\sigma : \mathbb{B} \to \mathfrak{U}(L^2(\mathbb{R}^2))$ -/

private noncomputable def affineInvMap (g : BoostletGroup) (ς : SpaceTime) : SpaceTime :=
  (dilationBoostCLE g.a⁻¹ (inv_ne_zero g.ha.ne') (-g.θ)) (ς - g.τ)

private noncomputable def affineFwdMap (g : BoostletGroup) (ς : SpaceTime) : SpaceTime :=
  g.τ + (dilationBoostCLE g.a g.ha.ne' g.θ) ς

private lemma measurable_affineInvMap (g : BoostletGroup) : Measurable (affineInvMap g) :=
  (dilationBoostCLE g.a⁻¹ (inv_ne_zero g.ha.ne') (-g.θ)).continuous.measurable.comp
    (measurable_id.sub_const g.τ)

private lemma measurable_affineFwdMap (g : BoostletGroup) : Measurable (affineFwdMap g) :=
  (measurable_const_add g.τ).comp
    (dilationBoostCLE g.a g.ha.ne' g.θ).continuous.measurable

private lemma affineInvMap_affineFwdMap (g : BoostletGroup) (ς : SpaceTime) :
    affineInvMap g (affineFwdMap g ς) = ς := by
  simp only [affineInvMap, affineFwdMap, add_sub_cancel_left, dilationBoostCLE_apply,
    ← matAction_mul, inv_dilationBoostMatrix_mul g.a g.θ g.ha.ne', matAction_one_mat]

private lemma affineFwdMap_affineInvMap (g : BoostletGroup) (ς : SpaceTime) :
    affineFwdMap g (affineInvMap g ς) = ς := by
  simp only [affineInvMap, affineFwdMap, dilationBoostCLE_apply, ← matAction_mul,
    dilationBoostMatrix_mul_inv g.a g.θ g.ha.ne', matAction_one_mat, add_sub_cancel]

private lemma map_affineInvMap_volume (g : BoostletGroup) :
    Measure.map (affineInvMap g) (volume : Measure SpaceTime) =
      ENNReal.ofReal (g.a ^ 2) • (volume : Measure SpaceTime) := by
  let Ainv := dilationBoostCLE g.a⁻¹ (inv_ne_zero g.ha.ne') (-g.θ)
  have hcomp : affineInvMap g = (⇑Ainv) ∘ (fun ς : SpaceTime ↦ ς + (-g.τ)) := by
    ext ς : 1
    simp [affineInvMap, Ainv, sub_eq_add_neg]
  rw [hcomp, ← Measure.map_map Ainv.continuous.measurable (measurable_add_const (-g.τ)),
    (measurePreserving_add_right (volume : Measure SpaceTime) (-g.τ)).map_eq]
  have hdet : LinearMap.det (Ainv : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
    (LinearEquiv.isUnit_det' Ainv.toLinearEquiv).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  rw [hmap]
  congr 2
  change |(LinearMap.det Ainv.toLinearEquiv.toLinearMap)⁻¹| = g.a ^ 2
  rw [det_dilationBoostCLE, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (inv_pos.mpr g.ha))),
    inv_pow, inv_inv]

private lemma map_affineFwdMap_volume (g : BoostletGroup) :
    Measure.map (affineFwdMap g) (volume : Measure SpaceTime) =
      ENNReal.ofReal ((g.a⁻¹) ^ 2) • (volume : Measure SpaceTime) := by
  let A := dilationBoostCLE g.a g.ha.ne' g.θ
  have hcomp : affineFwdMap g = (fun ς : SpaceTime ↦ ς + g.τ) ∘ (⇑A) := by
    ext ς : 1
    apply spaceTime_ext <;> simp [affineFwdMap, A, add_comm]
  have hdet : LinearMap.det (A : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  rw [hcomp, ← Measure.map_map (measurable_add_const g.τ) A.continuous.measurable, hmap,
    Measure.map_smul, (measurePreserving_add_right (volume : Measure SpaceTime) g.τ).map_eq]
  · congr 2
    change |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| = (g.a⁻¹) ^ 2
    rw [det_dilationBoostCLE, abs_of_pos (inv_pos.mpr (sq_pos_of_pos g.ha)), inv_pow]
  · exact (measurable_add_const g.τ).aemeasurable

/-- Unitary operator $\sigma(a, \theta, \tau) \in \mathfrak{U}(L^2(\mathbb{R}^2))$ associated with
$g = (a, \theta, \tau) \in \mathbb{B}$ (Lemma 3.2, Eq. 20). -/
noncomputable def boostletUnitary (g : BoostletGroup) :
    Lp ℂ 2 (volume : Measure SpaceTime) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure SpaceTime) :=
  let P : Lp ℂ 2 (volume : Measure SpaceTime) ≃L[ℂ] Lp ℂ 2 (volume : Measure SpaceTime) :=
    Lp.compEquivOfMapLeSmul ℂ
      (measurable_affineInvMap g) ENNReal.ofReal_ne_top (map_affineInvMap_volume g).le
      (measurable_affineFwdMap g) ENNReal.ofReal_ne_top (map_affineFwdMap_volume g).le
      (affineFwdMap_affineInvMap g) (affineInvMap_affineFwdMap g)
  let c : ℂ := ((g.a : ℂ)⁻¹)
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr g.ha.ne')
  { (P.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℂ _ _ hc)) with
    norm_map' f := by
      have hae : ((P.toLinearEquiv f : Lp ℂ 2 volume) : SpaceTime → ℂ) =ᵐ[volume]
          fun ς ↦ f (affineInvMap g ς) := by
        have hPf : P.toLinearEquiv f = P f := rfl
        rw [hPf]
        dsimp only [P]
        rw [Lp.compEquivOfMapLeSmul_apply]
        exact Lp.coeFn_compOfMapLeSmul _ _ _ f
      let u : SpaceTime → ℂ := ⇑f
      have hPf : ‖P.toLinearEquiv f‖ = g.a * ‖f‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae]
        have he : MeasurableEmbedding (affineInvMap g) := by
          let h1 : SpaceTime ≃ₜ SpaceTime :=
            (Homeomorph.subRight g.τ).trans
              (dilationBoostCLE g.a⁻¹ (inv_ne_zero g.ha.ne') (-g.θ)).toHomeomorph
          exact h1.measurableEmbedding
        have hcomp_u : (fun ς ↦ u (affineInvMap g ς)) = u ∘ affineInvMap g := rfl
        have hpos : ENNReal.ofReal (g.a ^ 2) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (sq_pos_of_pos g.ha)).ne'
        have hhalf : ((1 : ℝ≥0∞) / 2).toReal = (1 / 2 : ℝ) := by norm_num
        have hpow : (ENNReal.ofReal (g.a ^ 2) ^ (1 / 2 : ℝ)).toReal = g.a := by
          calc (ENNReal.ofReal (g.a ^ 2) ^ (1 / 2 : ℝ)).toReal
              = (ENNReal.ofReal (g.a ^ 2)).toReal ^ (1 / 2 : ℝ) := (ENNReal.toReal_rpow _ _).symm
            _ = (g.a ^ 2) ^ (1 / 2 : ℝ) := by rw [ENNReal.toReal_ofReal (sq_nonneg g.a)]
            _ = √(g.a ^ 2) := (Real.sqrt_eq_rpow _).symm
            _ = g.a := Real.sqrt_sq g.ha.le
        change (eLpNorm (fun ς ↦ u (affineInvMap g ς)) 2 volume).toReal =
          g.a * (eLpNorm u 2 volume).toReal
        rw [hcomp_u, ← he.eLpNorm_map_measure, map_affineInvMap_volume g,
          eLpNorm_smul_measure_of_ne_zero hpos, smul_eq_mul, ENNReal.toReal_mul, hhalf, hpow]
      simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, norm_smul, c,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos g.ha, hPf, ← mul_assoc,
        inv_mul_cancel₀ g.ha.ne', one_mul] }

/-- Pointwise a.e. representative of $\sigma(g) f$:
$(\sigma(a,\theta,\tau) f)(\varsigma) = a^{-1} f(M_{a,\theta}^{-1}(\varsigma - \tau))$ a.e. -/
theorem coeFn_boostletUnitary (g : BoostletGroup) (f : Lp ℂ 2 (volume : Measure SpaceTime)) :
    ⇑(boostletUnitary g f) =ᵐ[volume] boostletAtom f g.a g.θ g.τ := by
  let P : Lp ℂ 2 (volume : Measure SpaceTime) ≃L[ℂ] Lp ℂ 2 (volume : Measure SpaceTime) :=
    Lp.compEquivOfMapLeSmul ℂ
      (measurable_affineInvMap g) ENNReal.ofReal_ne_top (map_affineInvMap_volume g).le
      (measurable_affineFwdMap g) ENNReal.ofReal_ne_top (map_affineFwdMap_volume g).le
      (affineFwdMap_affineInvMap g) (affineInvMap_affineFwdMap g)
  have hdef : boostletUnitary g f = ((g.a : ℂ)⁻¹) • P f := rfl
  rw [hdef]
  filter_upwards [Lp.coeFn_smul ((g.a : ℂ)⁻¹) (P f),
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℂ) (measurable_affineInvMap g) ENNReal.ofReal_ne_top
      (map_affineInvMap_volume g).le f] with ς h1 h2
  have hP : (P f : SpaceTime → ℂ) ς =
      (Lp.compOfMapLeSmul ℂ
        (measurable_affineInvMap g) ENNReal.ofReal_ne_top (map_affineInvMap_volume g).le f :
        SpaceTime → ℂ) ς := by
    dsimp only [P]
    rw [Lp.compEquivOfMapLeSmul_apply]
  rw [h1, Pi.smul_apply, smul_eq_mul, hP, h2, Function.comp_apply]
  rfl

/-- Lemma 3.2 (identity): $\sigma(1, 0, 0) = \mathrm{id}_{L^2(\mathbb{R}^2)}$. -/
@[simp]
theorem boostletUnitary_one :
    boostletUnitary 1 = LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (volume : Measure SpaceTime)) := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_boostletUnitary 1 f] with ς hς
  rw [hς]
  simp only [boostletAtom, BoostletGroup.one_a, BoostletGroup.one_θ, BoostletGroup.one_τ,
    Complex.ofReal_one, inv_one, one_mul, neg_zero, sub_zero, dilationBoostMatrix_one_zero,
    matAction_one_mat]
  rfl

/-- Lemma 3.2 (group homomorphism): $\sigma(g_1 \cdot g_2) = \sigma(g_1) \circ \sigma(g_2)$. -/
theorem boostletUnitary_mul (g₁ g₂ : BoostletGroup) :
    boostletUnitary (g₁ * g₂) = (boostletUnitary g₂).trans (boostletUnitary g₁) := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  have hqmp : QuasiMeasurePreserving (affineInvMap g₁) volume volume := by
    refine ⟨(measurable_affineInvMap g₁).aemeasurable, ?_⟩
    rw [map_affineInvMap_volume g₁]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  filter_upwards [coeFn_boostletUnitary (g₁ * g₂) f,
    coeFn_boostletUnitary g₁ (boostletUnitary g₂ f),
    hqmp.ae_eq_comp (coeFn_boostletUnitary g₂ f)] with ς h12 h1 h2
  simp only [Function.comp_apply] at h2
  rw [h12, LinearIsometryEquiv.trans_apply, h1]
  unfold boostletAtom
  have h2' : (boostletUnitary g₂ f : SpaceTime → ℂ)
      (matAction (dilationBoostMatrix g₁.a⁻¹ (-g₁.θ)) (ς - g₁.τ)) =
      boostletAtom f g₂.a g₂.θ g₂.τ
        (matAction (dilationBoostMatrix g₁.a⁻¹ (-g₁.θ)) (ς - g₁.τ)) := h2
  rw [h2']
  unfold boostletAtom
  simp only [BoostletGroup.mul_a, BoostletGroup.mul_θ, BoostletGroup.mul_τ, Complex.ofReal_mul,
    mul_inv, ← mul_assoc, dilationBoostCLE_apply]
  congr 2
  have hvec : ς - (g₁.τ + matAction (dilationBoostMatrix g₁.a g₁.θ) g₂.τ) =
      (ς - g₁.τ) - matAction (dilationBoostMatrix g₁.a g₁.θ) g₂.τ := by
    apply spaceTime_ext <;> simp [sub_sub]
  rw [hvec]
  have hsub_act : ∀ (a' θ' : ℝ) (u v : SpaceTime),
      matAction (dilationBoostMatrix a' θ') (u - v) =
        matAction (dilationBoostMatrix a' θ') u - matAction (dilationBoostMatrix a' θ') v := by
    intro a' θ' u v
    apply spaceTime_ext <;> simp [matAction_def] <;> ring
  rw [hsub_act, hsub_act, hsub_act, hsub_act, hsub_act,
    ← matAction_mul, ← matAction_mul, ← matAction_mul,
    dilationBoostMatrix_mul, dilationBoostMatrix_mul]
  have ha1 : g₁.a⁻¹ * g₂.a⁻¹ = (g₁.a * g₂.a)⁻¹ := by ring
  have ha1' : g₂.a⁻¹ * g₁.a⁻¹ = (g₁.a * g₂.a)⁻¹ := by ring
  have hθ1 : -g₂.θ + -g₁.θ = -(g₁.θ + g₂.θ) := by ring
  have ha2 : ((g₁.a * g₂.a)⁻¹) * g₁.a = g₂.a⁻¹ := by
    field_simp [g₁.ha.ne', g₂.ha.ne']
  have hθ2 : -(g₁.θ + g₂.θ) + g₁.θ = -g₂.θ := by ring
  rw [ha1, ha1', hθ1, ha2, hθ2]

/-- Lemma 3.2 (inverse): $\sigma(g^{-1}) = \sigma(g)^{-1}$. -/
@[simp]
theorem boostletUnitary_inv (g : BoostletGroup) :
    boostletUnitary g⁻¹ = (boostletUnitary g).symm := by
  refine LinearIsometryEquiv.ext fun f ↦ (boostletUnitary g).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply,
    ← boostletUnitary_mul, mul_inv_cancel, boostletUnitary_one]
  rfl

/-- Lemma 3.2 (unitarity): $\langle \sigma(g) f, \sigma(g) h \rangle = \langle f, h \rangle$. -/
theorem inner_boostletUnitary (g : BoostletGroup)
    (f h : Lp ℂ 2 (volume : Measure SpaceTime)) :
    inner ℂ (boostletUnitary g f) (boostletUnitary g h) = inner ℂ f h :=
  (boostletUnitary g).inner_map_map f h

/-- Appendix B, Eq. (66): $\langle \sigma(g) f, h \rangle = \langle f, \sigma(g^{-1}) h \rangle$. -/
theorem inner_boostletUnitary_left (g : BoostletGroup)
    (f h : Lp ℂ 2 (volume : Measure SpaceTime)) :
    inner ℂ (boostletUnitary g f) h = inner ℂ f (boostletUnitary g⁻¹ h) := by
  calc inner ℂ (boostletUnitary g f) h
      = inner ℂ (boostletUnitary g f) (boostletUnitary g ((boostletUnitary g).symm h)) := by
          rw [LinearIsometryEquiv.apply_symm_apply]
    _ = inner ℂ f ((boostletUnitary g).symm h) := inner_boostletUnitary g f _
    _ = inner ℂ f (boostletUnitary g⁻¹ h) := by rw [boostletUnitary_inv]

/-- Unitary far-field flip operator $\psi \mapsto \psi^*$ on $L^2(\mathbb{R}^2)$ (Eq. 17). -/
noncomputable def farFieldFlipLp :
    Lp ℂ 2 (volume : Measure SpaceTime) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure SpaceTime) :=
  let hle : Measure.map swapST (volume : Measure SpaceTime) ≤
      ENNReal.ofReal 1 • (volume : Measure SpaceTime) := by
    rw [map_swapST_volume, ENNReal.ofReal_one, one_smul]
  let P : Lp ℂ 2 (volume : Measure SpaceTime) ≃L[ℂ] Lp ℂ 2 (volume : Measure SpaceTime) :=
    Lp.compEquivOfMapLeSmul ℂ
      swapST.continuous.measurable ENNReal.ofReal_ne_top hle
      swapST.continuous.measurable ENNReal.ofReal_ne_top hle
      swapST_involutive swapST_involutive
  { P.toLinearEquiv with
    norm_map' f := by
      have hae : ((P.toLinearEquiv f : Lp ℂ 2 volume) : SpaceTime → ℂ) =ᵐ[volume]
          fun ς ↦ f (swapST ς) := by
        have hPf : P.toLinearEquiv f = P f := rfl
        rw [hPf]
        dsimp only [P]
        rw [Lp.compEquivOfMapLeSmul_apply]
        exact Lp.coeFn_compOfMapLeSmul _ _ _ f
      let u : SpaceTime → ℂ := ⇑f
      have hcomp_u : (fun ς ↦ u (swapST ς)) = u ∘ swapST := rfl
      have he : MeasurableEmbedding swapST := swapST.toHomeomorph.measurableEmbedding
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae]
      change (eLpNorm (fun ς ↦ u (swapST ς)) 2 volume).toReal = (eLpNorm u 2 volume).toReal
      rw [hcomp_u, ← he.eLpNorm_map_measure, map_swapST_volume] }

theorem coeFn_farFieldFlipLp (f : Lp ℂ 2 (volume : Measure SpaceTime)) :
    ⇑(farFieldFlipLp f) =ᵐ[volume] farFieldFlip f := by
  let hle : Measure.map swapST (volume : Measure SpaceTime) ≤
      ENNReal.ofReal 1 • (volume : Measure SpaceTime) := by
    rw [map_swapST_volume, ENNReal.ofReal_one, one_smul]
  let P : Lp ℂ 2 (volume : Measure SpaceTime) ≃L[ℂ] Lp ℂ 2 (volume : Measure SpaceTime) :=
    Lp.compEquivOfMapLeSmul ℂ
      swapST.continuous.measurable ENNReal.ofReal_ne_top hle
      swapST.continuous.measurable ENNReal.ofReal_ne_top hle
      swapST_involutive swapST_involutive
  have hdef : farFieldFlipLp f = P f := rfl
  rw [hdef]
  dsimp only [P]
  rw [Lp.compEquivOfMapLeSmul_apply]
  exact Lp.coeFn_compOfMapLeSmul _ _ _ f

/-- `L^2(\mathbb{R}^2)` element representing the near-field boostlet atom $\psi_{a,\theta,\tau}$
for $a > 0$, $\theta \in \mathbb{R}$, $\tau \in \mathbb{R}^2$ (Definition 3.2). -/
noncomputable def boostletAtomLp (ψ : Lp ℂ 2 (volume : Measure SpaceTime))
    {a : ℝ} (ha : 0 < a) (θ : ℝ) (τ : SpaceTime) : Lp ℂ 2 (volume : Measure SpaceTime) :=
  boostletUnitary ⟨a, ha, θ, τ⟩ ψ

theorem boostletAtomLp_def (ψ : Lp ℂ 2 (volume : Measure SpaceTime))
    {a : ℝ} (ha : 0 < a) (θ : ℝ) (τ : SpaceTime) :
    boostletAtomLp ψ ha θ τ = boostletUnitary ⟨a, ha, θ, τ⟩ ψ := by
  unfold boostletAtomLp
  rfl

/-- `L^2(\mathbb{R}^2)` element representing the far-field boostlet atom
$\psi_{a,\theta,\tau}^*$ for $a > 0$, $\theta \in \mathbb{R}$, $\tau \in \mathbb{R}^2$ (Eq. 17). -/
noncomputable def farFieldBoostletAtomLp (ψ : Lp ℂ 2 (volume : Measure SpaceTime))
    {a : ℝ} (ha : 0 < a) (θ : ℝ) (τ : SpaceTime) : Lp ℂ 2 (volume : Measure SpaceTime) :=
  boostletUnitary ⟨a, ha, θ, τ⟩ (farFieldFlipLp ψ)

theorem farFieldBoostletAtomLp_def (ψ : Lp ℂ 2 (volume : Measure SpaceTime))
    {a : ℝ} (ha : 0 < a) (θ : ℝ) (τ : SpaceTime) :
    farFieldBoostletAtomLp ψ ha θ τ = boostletUnitary ⟨a, ha, θ, τ⟩ (farFieldFlipLp ψ) := by
  unfold farFieldBoostletAtomLp
  rfl

/-! ### Continuous Boostlet Transform (Definition 3.3, Eq. 18) -/

/-- Near-field continuous boostlet coefficient $\langle f, \psi_{a,\theta,\tau} \rangle =
\int_{\mathbb{R}^2} f(\varsigma)\,\overline{\psi_{a,\theta,\tau}(\varsigma)}\,\mathrm{d}\varsigma$
for $g = (a, \theta, \tau) \in \mathbb{B}$ (Definition 3.3). -/
noncomputable def continuousBoostletNear (ψ f : Lp ℂ 2 (volume : Measure SpaceTime))
    (g : BoostletGroup) : ℂ :=
  inner ℂ (boostletUnitary g ψ) f

/-- Far-field continuous boostlet coefficient $\langle f, \psi_{a,\theta,\tau}^* \rangle =
\int_{\mathbb{R}^2} f(\varsigma)\,\overline{\psi_{a,\theta,\tau}^*(\varsigma)}\,\mathrm{d}\varsigma$
for $g = (a, \theta, \tau) \in \mathbb{B}$ (Definition 3.3). -/
noncomputable def continuousBoostletFar (ψ f : Lp ℂ 2 (volume : Measure SpaceTime))
    (g : BoostletGroup) : ℂ :=
  inner ℂ (boostletUnitary g (farFieldFlipLp ψ)) f

/-- Continuous boostlet transform $\mathcal{B}_f(a,\theta,\tau) =
(\langle f, \psi_{a,\theta,\tau} \rangle, \langle f, \psi_{a,\theta,\tau}^* \rangle)$
(Definition 3.3, Eq. 18). -/
noncomputable def continuousBoostletTransform (ψ f : Lp ℂ 2 (volume : Measure SpaceTime))
    (g : BoostletGroup) : ℂ × ℂ :=
  (continuousBoostletNear ψ f g, continuousBoostletFar ψ f g)

theorem continuousBoostletNear_eq_integral (ψ f : Lp ℂ 2 (volume : Measure SpaceTime))
    (g : BoostletGroup) :
    continuousBoostletNear ψ f g =
      ∫ ς : SpaceTime, f ς * starRingEnd ℂ (boostletAtom ψ g.a g.θ g.τ ς) := by
  unfold continuousBoostletNear
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_boostletUnitary g ψ] with ς hς
  rw [hς, RCLike.inner_apply (𝕜 := ℂ)]

end Papers.arxiv_2403_11362
