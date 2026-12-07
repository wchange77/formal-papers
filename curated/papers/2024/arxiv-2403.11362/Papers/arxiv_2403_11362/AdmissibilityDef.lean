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

public import Papers.arxiv_2403_11362.ContinuousTransform
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Admissibility Definition, Polarization, and Curvilinear Cone Integral

This module formalizes Definition 3.4, the curvilinear scale-boost admissibility constant
$\Delta(\psi)$ (Eqs. 23, 25–27), and the complex polarization argument of Appendix E (Eqs. 73–76)
from Zea, Laudato, and Andén (`arXiv:2403.11362v1`):

* Definition 3.4 (`IsAdmissibleBoostlet`): admissibility of a mother boostlet
  $\psi \in L^2(\mathbb{R}^2)$ via the weak $L^2$ reproducing formula (Eq. 22, Eq. 76).
* Appendix E (`isAdmissibleBoostlet_of_norm_sq_eq`): deduction of weak $L^2$ admissibility from the
  $L^2$-isometry identity via complex polarization.
* Curvilinear scale-boost admissibility constant (`boostletAdmissibilityConst`,
  `boostletAdmissibilityConst_eq_iterated`, `boostletAdmissibilityConst_eq_scaleBoost`,
  `boostletAdmissibilityConst_of_scaleBoostWavelet`): equality of
  $\Delta(\psi) = \int_0^\infty \int_{-k}^k |\hat{\psi}(k,\omega)|^2 (k^2 - \omega^2)^{-1}\,
  \mathrm{d}\omega\,\mathrm{d}k$
  (Eq. 23) with $\int_0^\infty \int_{\mathbb{R}} |\hat{\Psi}(a,\theta)|^2 a^{-1}\,
  \mathrm{d}\theta\,\mathrm{d}a$ (Eqs. 25–27) via the Jacobian determinant $a$ of
  $(a,\theta) \mapsto (a\cosh\theta, a\sinh\theta)$.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate ENNReal FourierTransform Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_11362

/-! ### Admissibility Definition and Complex Polarization (Definition 3.4, Appendix E) -/

/-- Parameter domain $(0, \infty) \times \mathbb{R} \times \mathbb{R}^2$ of the boostlet group
$\mathbb{B}$ equipped with the product Lebesgue measure
$\mathrm{d}a\,\mathrm{d}\theta\,\mathrm{d}\tau$. -/
abbrev BoostletParamSpace : Type := ℝ × ℝ × SpaceTime

/-- Measurable subset $(0, \infty) \times \mathbb{R} \times \mathbb{R}^2$ parametrizing
$\mathbb{B}$. -/
def boostletParamSet : Set BoostletParamSpace :=
  Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) ×ˢ (univ : Set SpaceTime)

theorem measurableSet_boostletParamSet : MeasurableSet boostletParamSet :=
  measurableSet_Ioi.prod (MeasurableSet.univ.prod MeasurableSet.univ)

/-- Weak reproducing integrand
$a^{-3} (\langle f, \psi_{a,\theta,\tau}\rangle \langle \psi_{a,\theta,\tau}, h\rangle +
\langle f, \psi_{a,\theta,\tau}^*\rangle \langle \psi_{a,\theta,\tau}^*, h\rangle)$
appearing in Definition 3.4 (Eq. 22) and Appendix E (Eq. 76). -/
noncomputable def reproducingKernelIntegrand
    (ψ f h : Lp ℂ 2 (volume : Measure SpaceTime)) (p : BoostletParamSpace) : ℂ :=
  if ha : 0 < p.1 then
    ((p.1 ^ (-3 : ℝ) : ℝ) : ℂ) *
      (inner ℂ (boostletAtomLp ψ ha p.2.1 p.2.2) h *
          inner ℂ f (boostletAtomLp ψ ha p.2.1 p.2.2) +
        inner ℂ (farFieldBoostletAtomLp ψ ha p.2.1 p.2.2) h *
          inner ℂ f (farFieldBoostletAtomLp ψ ha p.2.1 p.2.2))
  else 0

/-- Energy density integrand
$a^{-3} (|\langle f, \psi_{a,\theta,\tau}\rangle|^2 + |\langle f, \psi_{a,\theta,\tau}^*\rangle|^2)$
appearing in Lemma 3.4 (Eq. 23) and Appendix E (Eq. 73). -/
noncomputable def boostletEnergyIntegrand
    (ψ f : Lp ℂ 2 (volume : Measure SpaceTime)) (p : BoostletParamSpace) : ℝ :=
  if ha : 0 < p.1 then
    p.1 ^ (-3 : ℝ) *
      (‖inner ℂ (boostletAtomLp ψ ha p.2.1 p.2.2) f‖ ^ 2 +
        ‖inner ℂ (farFieldBoostletAtomLp ψ ha p.2.1 p.2.2) f‖ ^ 2)
  else 0

theorem re_reproducingKernelIntegrand_self
    (ψ f : Lp ℂ 2 (volume : Measure SpaceTime)) (p : BoostletParamSpace) :
    (reproducingKernelIntegrand ψ f f p).re = boostletEnergyIntegrand ψ f p := by
  unfold reproducingKernelIntegrand boostletEnergyIntegrand
  split_ifs with ha
  · have h1 : inner ℂ (boostletAtomLp ψ ha p.2.1 p.2.2) f *
        inner ℂ f (boostletAtomLp ψ ha p.2.1 p.2.2) =
        ((‖inner ℂ (boostletAtomLp ψ ha p.2.1 p.2.2) f‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm, RCLike.conj_mul, Complex.norm_conj, Complex.ofReal_pow]
      rfl
    have h2 : inner ℂ (farFieldBoostletAtomLp ψ ha p.2.1 p.2.2) f *
        inner ℂ f (farFieldBoostletAtomLp ψ ha p.2.1 p.2.2) =
        ((‖inner ℂ (farFieldBoostletAtomLp ψ ha p.2.1 p.2.2) f‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm, RCLike.conj_mul, Complex.norm_conj, Complex.ofReal_pow]
      rfl
    rw [h1, h2, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp

/-- Definition 3.4 (Eq. 22, Appendix E Eq. 76): a mother boostlet $\psi \in L^2(\mathbb{R}^2)$ is
*admissible* with respect to $\mathbb{B}$ if the weak reproducing formula
$\int_{\mathbb{B}} (\langle f, \psi_{a,\theta,\tau}\rangle \langle \psi_{a,\theta,\tau}, h\rangle
+ \langle f, \psi_{a,\theta,\tau}^*\rangle \langle \psi_{a,\theta,\tau}^*, h\rangle)\,
a^{-3}\,\mathrm{d}a\,\mathrm{d}\theta\,\mathrm{d}\tau = \langle f, h\rangle$
holds for all $f, h \in L^2(\mathbb{R}^2)$. -/
def IsAdmissibleBoostlet (ψ : Lp ℂ 2 (volume : Measure SpaceTime)) : Prop :=
  ∀ f h : Lp ℂ 2 (volume : Measure SpaceTime),
    IntegrableOn (reproducingKernelIntegrand ψ f h) boostletParamSet volume ∧
      ∫ p in boostletParamSet, reproducingKernelIntegrand ψ f h p = inner ℂ f h

/-- Any admissible boostlet induces an $L^2$-isometry (Eq. 73). -/
theorem IsAdmissibleBoostlet.norm_sq_eq {ψ : Lp ℂ 2 (volume : Measure SpaceTime)}
    (hψ : IsAdmissibleBoostlet ψ) (f : Lp ℂ 2 (volume : Measure SpaceTime)) :
    ∫ p in boostletParamSet, boostletEnergyIntegrand ψ f p = ‖f‖ ^ 2 := by
  obtain ⟨hint, hrec⟩ := hψ f f
  have hre : (∫ p in boostletParamSet, reproducingKernelIntegrand ψ f f p).re =
      ∫ p in boostletParamSet, (reproducingKernelIntegrand ψ f f p).re :=
    (integral_re hint).symm
  simp_rw [re_reproducingKernelIntegrand_self] at hre
  rw [← hre, hrec]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) f

/-- Complex polarization identity on $L^2(\mathbb{R}^2)$:
$4 \langle f, h \rangle = \|f + h\|^2 - \|f - h\|^2 - i \|f + i h\|^2 + i \|f - i h\|^2$. -/
theorem complex_polarization_inner (f h : Lp ℂ 2 (volume : Measure SpaceTime)) :
    (4 : ℂ) * inner ℂ f h =
      ((‖f + h‖ ^ 2 : ℝ) : ℂ) - ((‖f - h‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖f + Complex.I • h‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖f - Complex.I • h‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ((‖f + h‖ ^ 2 : ℝ) : ℂ) = inner ℂ (f + h) (f + h) := by
    push_cast
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f + h)).symm
  have h2 : ((‖f - h‖ ^ 2 : ℝ) : ℂ) = inner ℂ (f - h) (f - h) := by
    push_cast
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f - h)).symm
  have h3 : ((‖f + Complex.I • h‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (f + Complex.I • h) (f + Complex.I • h) := by
    push_cast
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f + Complex.I • h)).symm
  have h4 : ((‖f - Complex.I • h‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (f - Complex.I • h) (f - Complex.I • h) := by
    push_cast
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f - Complex.I • h)).symm
  rw [h1, h2, h3, h4]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Pointwise complex polarization for `reproducingKernelIntegrand` in terms of
`boostletEnergyIntegrand` (Appendix E, Eqs. 73–74). -/
theorem four_mul_reproducingKernelIntegrand_eq
    (ψ f h : Lp ℂ 2 (volume : Measure SpaceTime)) (p : BoostletParamSpace) :
    (4 : ℂ) * reproducingKernelIntegrand ψ f h p =
      ((boostletEnergyIntegrand ψ (f + h) p : ℝ) : ℂ) -
        ((boostletEnergyIntegrand ψ (f - h) p : ℝ) : ℂ) -
        Complex.I * ((boostletEnergyIntegrand ψ (f + Complex.I • h) p : ℝ) : ℂ) +
        Complex.I * ((boostletEnergyIntegrand ψ (f - Complex.I • h) p : ℝ) : ℂ) := by
  unfold reproducingKernelIntegrand boostletEnergyIntegrand
  split_ifs with ha
  · have hpol : ∀ u : Lp ℂ 2 (volume : Measure SpaceTime),
        (4 : ℂ) * (inner ℂ u h * inner ℂ f u) =
          ((‖inner ℂ u (f + h)‖ ^ 2 : ℝ) : ℂ) -
            ((‖inner ℂ u (f - h)‖ ^ 2 : ℝ) : ℂ) -
            Complex.I * ((‖inner ℂ u (f + Complex.I • h)‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((‖inner ℂ u (f - Complex.I • h)‖ ^ 2 : ℝ) : ℂ) := by
      intro u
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
    simp only [Complex.ofReal_mul, Complex.ofReal_add]
    have hA := hpol (boostletAtomLp ψ ha p.2.1 p.2.2)
    have hB := hpol (farFieldBoostletAtomLp ψ ha p.2.1 p.2.2)
    linear_combination ((p.1 ^ (-3 : ℝ) : ℝ) : ℂ) * (hA + hB)
  · simp

/-- Appendix E (Eqs. 73–76): if the continuous boostlet transform is an $L^2$-isometry for all
$f \in L^2(\mathbb{R}^2)$, then $\psi$ is admissible in the weak $L^2$ sense. -/
theorem isAdmissibleBoostlet_of_norm_sq_eq {ψ : Lp ℂ 2 (volume : Measure SpaceTime)}
    (hiso : ∀ f : Lp ℂ 2 (volume : Measure SpaceTime),
      IntegrableOn (boostletEnergyIntegrand ψ f) boostletParamSet volume ∧
        ∫ p in boostletParamSet, boostletEnergyIntegrand ψ f p = ‖f‖ ^ 2) :
    IsAdmissibleBoostlet ψ := by
  intro f h
  have h1 := Complex.ofRealCLM.integrable_comp (hiso (f + h)).1
  have h2 := Complex.ofRealCLM.integrable_comp (hiso (f - h)).1
  have h3 := (Complex.ofRealCLM.integrable_comp (hiso (f + Complex.I • h)).1).const_mul Complex.I
  have h4 := (Complex.ofRealCLM.integrable_comp (hiso (f - Complex.I • h)).1).const_mul Complex.I
  have hcomb : IntegrableOn (fun p ↦ (4 : ℂ) * reproducingKernelIntegrand ψ f h p)
      boostletParamSet volume := by
    have hfun : (fun p ↦ (4 : ℂ) * reproducingKernelIntegrand ψ f h p) =
        fun p ↦ ((boostletEnergyIntegrand ψ (f + h) p : ℝ) : ℂ) -
          ((boostletEnergyIntegrand ψ (f - h) p : ℝ) : ℂ) -
          Complex.I * ((boostletEnergyIntegrand ψ (f + Complex.I • h) p : ℝ) : ℂ) +
          Complex.I * ((boostletEnergyIntegrand ψ (f - Complex.I • h) p : ℝ) : ℂ) := by
      ext p
      exact four_mul_reproducingKernelIntegrand_eq ψ f h p
    rw [hfun]
    exact ((h1.sub h2).sub h3).add h4
  have hint : IntegrableOn (reproducingKernelIntegrand ψ f h) boostletParamSet volume := by
    have hdiv : reproducingKernelIntegrand ψ f h =
        fun p ↦ (4 : ℂ)⁻¹ * ((4 : ℂ) * reproducingKernelIntegrand ψ f h p) := by
      ext p
      ring
    rw [hdiv]
    exact hcomb.const_mul _
  refine ⟨hint, ?_⟩
  have h4int : (4 : ℂ) * ∫ p in boostletParamSet, reproducingKernelIntegrand ψ f h p =
      (4 : ℂ) * inner ℂ f h := by
    rw [← integral_const_mul]
    simp_rw [four_mul_reproducingKernelIntegrand_eq]
    dsimp only [Complex.ofRealCLM_apply] at h1 h2 h3 h4
    have h12 : Integrable (fun a ↦
        ((boostletEnergyIntegrand ψ (f + h) a : ℝ) : ℂ) -
          ((boostletEnergyIntegrand ψ (f - h) a : ℝ) : ℂ))
        (volume.restrict boostletParamSet) := h1.sub h2
    have h123 : Integrable (fun a ↦
        ((boostletEnergyIntegrand ψ (f + h) a : ℝ) : ℂ) -
          ((boostletEnergyIntegrand ψ (f - h) a : ℝ) : ℂ) -
          Complex.I * ((boostletEnergyIntegrand ψ (f + Complex.I • h) a : ℝ) : ℂ))
        (volume.restrict boostletParamSet) := h12.sub h3
    rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul]
    change (∫ a in boostletParamSet, Complex.ofRealCLM (boostletEnergyIntegrand ψ (f + h) a)) -
        (∫ a in boostletParamSet, Complex.ofRealCLM (boostletEnergyIntegrand ψ (f - h) a)) -
        Complex.I * (∫ a in boostletParamSet,
          Complex.ofRealCLM (boostletEnergyIntegrand ψ (f + Complex.I • h) a)) +
        Complex.I * (∫ a in boostletParamSet,
          Complex.ofRealCLM (boostletEnergyIntegrand ψ (f - Complex.I • h) a)) =
      (4 : ℂ) * inner ℂ f h
    rw [Complex.ofRealCLM.integral_comp_comm (hiso (f + h)).1,
      Complex.ofRealCLM.integral_comp_comm (hiso (f - h)).1,
      Complex.ofRealCLM.integral_comp_comm (hiso (f + Complex.I • h)).1,
      Complex.ofRealCLM.integral_comp_comm (hiso (f - Complex.I • h)).1]
    change ((∫ a in boostletParamSet, boostletEnergyIntegrand ψ (f + h) a : ℝ) : ℂ) -
        ((∫ a in boostletParamSet, boostletEnergyIntegrand ψ (f - h) a : ℝ) : ℂ) -
        Complex.I *
          ((∫ a in boostletParamSet, boostletEnergyIntegrand ψ (f + Complex.I • h) a : ℝ) : ℂ) +
        Complex.I *
          ((∫ a in boostletParamSet, boostletEnergyIntegrand ψ (f - Complex.I • h) a : ℝ) : ℂ) =
      (4 : ℂ) * inner ℂ f h
    rw [(hiso (f + h)).2, (hiso (f - h)).2, (hiso (f + Complex.I • h)).2,
      (hiso (f - Complex.I • h)).2]
    exact (complex_polarization_inner f h).symm
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4int

/-! ### Admissibility Constant $\Delta$ and Scale-Boost Integral (Eqs. 23–27) -/

/-- Admissibility constant $\Delta(\psi)$ on the positive near-field cone
$\mathcal{C}_+^{\mathrm{near}}$ (Eqs. 23, 72):
$\Delta(\psi) = \int_{\mathcal{C}_+^{\mathrm{near}}}
\frac{|\hat{\psi}(k, \omega)|^2}{k^2 - \omega^2}\,\mathrm{d}k\,\mathrm{d}\omega$. -/
noncomputable def boostletAdmissibilityConst (ψ : SpaceTime → ℂ) : ℝ :=
  ∫ ξ in posNearFieldCone, ‖𝓕 ψ ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2)

private lemma measurableSet_posNearFieldCone : MeasurableSet posNearFieldCone :=
  (measurableSet_lt measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.norm
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)

/-- Measure-preserving identification of $\mathbb{R} \times \mathbb{R}$ with `SpaceTime`. -/
noncomputable def prodMeasEquivSpaceTime : ℝ × ℝ ≃ᵐ SpaceTime :=
  (MeasurableEquiv.finTwoArrow).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem measurePreserving_prodMeasEquivSpaceTime :
    MeasurePreserving prodMeasEquivSpaceTime (volume.prod volume) (volume : Measure SpaceTime) :=
  (volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

theorem prodMeasEquivSpaceTime_apply (p : ℝ × ℝ) :
    prodMeasEquivSpaceTime p = mkST p.1 p.2 := by
  apply spaceTime_ext <;> rfl

/-- Equivalence of the cone integral $\Delta(\psi)$ with the iterated integral
$\int_0^\infty \int_{-k}^k |\hat{\psi}(k,\omega)|^2 (k^2 - \omega^2)^{-1}\,
\mathrm{d}\omega\,\mathrm{d}k$ from Eq. (23) and Eq. (72). -/
theorem boostletAdmissibilityConst_eq_iterated (ψ : SpaceTime → ℂ)
    (hint : IntegrableOn (fun ξ : SpaceTime ↦ ‖𝓕 ψ ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
      posNearFieldCone volume) :
    boostletAdmissibilityConst ψ =
      ∫ k in Ioi (0 : ℝ), ∫ ω in Ioo (-k) k,
        ‖𝓕 ψ (mkST k ω)‖ ^ 2 / (k ^ 2 - ω ^ 2) := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ |p.2| < p.1}
  have hpre : prodMeasEquivSpaceTime ⁻¹' posNearFieldCone = S := by
    ext p
    simp only [mem_preimage, prodMeasEquivSpaceTime_apply, posNearFieldCone_def, S, mem_ofPred_eq,
      mkST_zero, mkST_one]
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_snd.norm measurable_fst)
  have hmap_S : Measure.map prodMeasEquivSpaceTime ((volume.prod volume).restrict S) =
      (volume : Measure SpaceTime).restrict posNearFieldCone := by
    rw [← hpre, ← prodMeasEquivSpaceTime.measurableEmbedding.restrict_map,
      measurePreserving_prodMeasEquivSpaceTime.map_eq]
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ ↦ ‖𝓕 ψ (mkST p.1 p.2)‖ ^ 2 / (p.1 ^ 2 - p.2 ^ 2))
      S (volume.prod volume) := by
    have hcomp : (fun p : ℝ × ℝ ↦ ‖𝓕 ψ (mkST p.1 p.2)‖ ^ 2 / (p.1 ^ 2 - p.2 ^ 2)) =
        (fun ξ : SpaceTime ↦ ‖𝓕 ψ ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2)) ∘
          prodMeasEquivSpaceTime := by
      ext p
      simp [prodMeasEquivSpaceTime_apply]
    rw [IntegrableOn, hcomp, ← prodMeasEquivSpaceTime.measurableEmbedding.integrable_map_iff,
      hmap_S]
    exact hint
  have h1 : boostletAdmissibilityConst ψ =
      ∫ p : ℝ × ℝ in S, ‖𝓕 ψ (mkST p.1 p.2)‖ ^ 2 / (p.1 ^ 2 - p.2 ^ 2) := by
    unfold boostletAdmissibilityConst
    rw [← hmap_S, prodMeasEquivSpaceTime.measurableEmbedding.integral_map]
    refine setIntegral_congr_fun hS_meas fun p _ ↦ ?_
    simp [prodMeasEquivSpaceTime_apply]
  rw [h1, ← integral_indicator hS_meas, Measure.volume_eq_prod,
    integral_prod _ (hint_prod.integrable_indicator hS_meas)]
  have hinner_eq : ∀ k : ℝ,
      (∫ ω : ℝ, S.indicator
        (fun p : ℝ × ℝ ↦ ‖𝓕 ψ (mkST p.1 p.2)‖ ^ 2 / (p.1 ^ 2 - p.2 ^ 2)) (k, ω)) =
      (Ioi (0 : ℝ)).indicator (fun k ↦ ∫ ω in Ioo (-k) k,
        ‖𝓕 ψ (mkST k ω)‖ ^ 2 / (k ^ 2 - ω ^ 2)) k := by
    intro k
    by_cases hk : 0 < k
    · simp only [mem_Ioi, hk, indicator_of_mem]
      have hslice : (fun ω : ℝ ↦ S.indicator
          (fun p : ℝ × ℝ ↦ ‖𝓕 ψ (mkST p.1 p.2)‖ ^ 2 / (p.1 ^ 2 - p.2 ^ 2)) (k, ω)) =
          (Ioo (-k) k).indicator (fun ω ↦ ‖𝓕 ψ (mkST k ω)‖ ^ 2 / (k ^ 2 - ω ^ 2)) := by
        ext ω
        by_cases hω : ω ∈ Ioo (-k) k
        · have habs : |ω| < k := abs_lt.mpr ⟨hω.1, hω.2⟩
          simp [S, hk, habs, hω]
        · have habs : ¬ |ω| < k := fun h ↦ hω ⟨(abs_lt.mp h).1, (abs_lt.mp h).2⟩
          simp [S, hk, habs, hω]
      rw [hslice, integral_indicator measurableSet_Ioo]
    · simp only [mem_Ioi, hk, not_false_eq_true, indicator_of_notMem]
      have hzero : (fun ω : ℝ ↦ S.indicator
          (fun p : ℝ × ℝ ↦ ‖𝓕 ψ (mkST p.1 p.2)‖ ^ 2 / (p.1 ^ 2 - p.2 ^ 2)) (k, ω)) = 0 := by
        ext ω
        simp [S, hk]
      rw [hzero]
      simp
  simp_rw [hinner_eq]
  rw [integral_indicator measurableSet_Ioi]

/-- Curvilinear scale-boost parameterization $\Phi(a, \theta) = (a\cosh\theta, a\sinh\theta)$
viewed as a self-map of `SpaceTime`. -/
noncomputable def coneInverseST (ξ : SpaceTime) : SpaceTime :=
  coneInverse (ξ 0, ξ 1)

/-- Fréchet derivative of `coneInverseST` at $\xi = (a, \theta) \in \mathbb{R}^2$. -/
noncomputable def coneInverseSTFDeriv (ξ : SpaceTime) : SpaceTime →L[ℝ] SpaceTime :=
  let d0 : SpaceTime →L[ℝ] ℝ :=
    (Real.cosh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (ξ 0 * Real.sinh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let d1 : SpaceTime →L[ℝ] ℝ :=
    (Real.sinh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (ξ 0 * Real.cosh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then d0 else d1)

theorem hasFDerivAt_coneInverseST (ξ : SpaceTime) :
    HasFDerivAt coneInverseST (coneInverseSTFDeriv ξ) ξ := by
  have h0 : HasFDerivAt (fun η : SpaceTime ↦ η 0 * Real.cosh (η 1))
      ((Real.cosh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (ξ 0 * Real.sinh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ξ := by
    have hmul := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.mul
      ((Real.hasDerivAt_cosh (ξ 1)).comp_hasFDerivAt ξ
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)
    have h_eq : ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ξ •
          (Real.sinh (ξ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
        (Real.cosh ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) ξ •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
        (Real.cosh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (ξ 0 * Real.sinh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext v
      simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul]
      change ξ 0 * (Real.sinh (ξ 1) * v 1) + Real.cosh (ξ 1) * v 0 =
        Real.cosh (ξ 1) * v 0 + ξ 0 * Real.sinh (ξ 1) * v 1
      ring
    exact h_eq ▸ hmul
  have h1 : HasFDerivAt (fun η : SpaceTime ↦ η 0 * Real.sinh (η 1))
      ((Real.sinh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (ξ 0 * Real.cosh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ξ := by
    have hmul := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.mul
      ((Real.hasDerivAt_sinh (ξ 1)).comp_hasFDerivAt ξ
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt)
    have h_eq : ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ξ •
          (Real.cosh (ξ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
        (Real.sinh ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) ξ •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) =
        (Real.sinh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (ξ 0 * Real.cosh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext v
      simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul]
      change ξ 0 * (Real.cosh (ξ 1) * v 1) + Real.sinh (ξ 1) * v 0 =
        Real.sinh (ξ 1) * v 0 + ξ 0 * Real.cosh (ξ 1) * v 1
      ring
    exact h_eq ▸ hmul
  have hpi : HasFDerivAt (fun η : SpaceTime ↦ fun i : Fin 2 ↦
      if i = 0 then η 0 * Real.cosh (η 1) else η 0 * Real.sinh (η 1))
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then
          (Real.cosh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (ξ 0 * Real.sinh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
        else
          (Real.sinh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (ξ 0 * Real.cosh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ξ := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hcomp :=
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt).comp ξ hpi
  have hfun_eq :
      (⇑(WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv ∘
        fun η : SpaceTime ↦ fun i : Fin 2 ↦
          if i = 0 then η 0 * Real.cosh (η 1) else η 0 * Real.sinh (η 1)) =
      coneInverseST := by
    ext η : 1
    apply spaceTime_ext <;> rfl
  have h_eq :
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then
            (Real.cosh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
              (ξ 0 * Real.sinh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
          else
            (Real.sinh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
              (ξ 0 * Real.cosh (ξ 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) =
      coneInverseSTFDeriv ξ := rfl
  rw [← hfun_eq, ← h_eq]
  exact hcomp

theorem det_coneInverseSTFDeriv (ξ : SpaceTime) :
    (coneInverseSTFDeriv ξ).det = ξ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  have h00 : LinearMap.toMatrix b b (coneInverseSTFDeriv ξ : SpaceTime →ₗ[ℝ] SpaceTime) 0 0 =
      Real.cosh (ξ 1) := by
    simp [b, LinearMap.toMatrix_apply, coneInverseSTFDeriv]
  have h01 : LinearMap.toMatrix b b (coneInverseSTFDeriv ξ : SpaceTime →ₗ[ℝ] SpaceTime) 0 1 =
      ξ 0 * Real.sinh (ξ 1) := by
    simp [b, LinearMap.toMatrix_apply, coneInverseSTFDeriv]
  have h10 : LinearMap.toMatrix b b (coneInverseSTFDeriv ξ : SpaceTime →ₗ[ℝ] SpaceTime) 1 0 =
      Real.sinh (ξ 1) := by
    simp [b, LinearMap.toMatrix_apply, coneInverseSTFDeriv]
  have h11 : LinearMap.toMatrix b b (coneInverseSTFDeriv ξ : SpaceTime →ₗ[ℝ] SpaceTime) 1 1 =
      ξ 0 * Real.cosh (ξ 1) := by
    simp [b, LinearMap.toMatrix_apply, coneInverseSTFDeriv]
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  calc Real.cosh (ξ 1) * (ξ 0 * Real.cosh (ξ 1)) - ξ 0 * Real.sinh (ξ 1) * Real.sinh (ξ 1)
      = ξ 0 * (Real.cosh (ξ 1) ^ 2 - Real.sinh (ξ 1) ^ 2) := by ring
    _ = ξ 0 * 1 := by rw [Real.cosh_sq_sub_sinh_sq]
    _ = ξ 0 := mul_one _

private lemma coneScale_pos_of_posNearFieldCone {ξ : SpaceTime}
    (hξ : ξ ∈ posNearFieldCone) : 0 < coneScale ξ := by
  rcases hξ with ⟨hk, hω⟩
  rw [abs_lt] at hω
  exact Real.sqrt_pos.mpr (by nlinarith)

theorem image_coneInverseST_posHalf :
    coneInverseST '' {ξ : SpaceTime | 0 < ξ 0} = posNearFieldCone := by
  ext η
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    exact coneInverse_mem_posNearFieldCone hξ (ξ 1)
  · intro hη
    refine ⟨mkST (coneScale η) (coneBoost η), ?_, ?_⟩
    · simp only [mkST_zero]
      exact coneScale_pos_of_posNearFieldCone hη
    · simp only [coneInverseST, mkST_zero, mkST_one]
      exact coneInverse_coneScale_coneBoost hη

theorem injOn_coneInverseST_posHalf :
    InjOn coneInverseST {ξ : SpaceTime | 0 < ξ 0} := by
  intro ξ₁ h1 ξ₂ h2 heq
  simp only [mem_ofPred_eq] at h1 h2
  have ha : ξ₁ 0 = ξ₂ 0 := by
    calc ξ₁ 0 = coneScale (coneInverseST ξ₁) := (coneScale_coneInverse h1 (ξ₁ 1)).symm
      _ = coneScale (coneInverseST ξ₂) := by rw [heq]
      _ = ξ₂ 0 := coneScale_coneInverse h2 (ξ₂ 1)
  have hθ : ξ₁ 1 = ξ₂ 1 := by
    calc ξ₁ 1 = coneBoost (coneInverseST ξ₁) := (coneBoost_coneInverse h1 (ξ₁ 1)).symm
      _ = coneBoost (coneInverseST ξ₂) := by rw [heq]
      _ = ξ₂ 1 := coneBoost_coneInverse h2 (ξ₂ 1)
  exact spaceTime_ext ha hθ

/-- Equations (25)–(27): change of variables $(k, \omega) = (a\cosh\theta, a\sinh\theta)$ expressing
the admissibility constant $\Delta(\psi)$ in scale-boost coordinates $(a, \theta) \in
(0, \infty) \times \mathbb{R}$:
$\Delta(\psi) = \int_{(0, \infty) \times \mathbb{R}}
|\hat{\psi}(a\cosh\theta, a\sinh\theta)|^2 a^{-1}\,\mathrm{d}(a, \theta)$. -/
theorem boostletAdmissibilityConst_eq_scaleBoost (ψ : SpaceTime → ℂ) :
    boostletAdmissibilityConst ψ =
      ∫ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        ‖𝓕 ψ (coneInverse q)‖ ^ 2 / q.1 := by
  let H : Set SpaceTime := {ξ : SpaceTime | 0 < ξ 0}
  have hH_meas : MeasurableSet H := measurableSet_lt measurable_const
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  unfold boostletAdmissibilityConst
  rw [← image_coneInverseST_posHalf,
    integral_image_eq_integral_abs_det_fderiv_smul volume hH_meas
      (fun ξ _ ↦ (hasFDerivAt_coneInverseST ξ).hasFDerivWithinAt)
      injOn_coneInverseST_posHalf]
  have h1 : (∫ ξ : SpaceTime in H,
      |(coneInverseSTFDeriv ξ).det| •
        (‖𝓕 ψ (coneInverseST ξ)‖ ^ 2 / ((coneInverseST ξ 0) ^ 2 - (coneInverseST ξ 1) ^ 2))) =
      ∫ ξ : SpaceTime in H, ‖𝓕 ψ (coneInverse (ξ 0, ξ 1))‖ ^ 2 / ξ 0 := by
    refine setIntegral_congr_fun hH_meas fun ξ hξ ↦ ?_
    simp only [H, mem_ofPred_eq] at hξ
    rw [det_coneInverseSTFDeriv, abs_of_pos hξ, smul_eq_mul]
    have hden : (coneInverseST ξ 0) ^ 2 - (coneInverseST ξ 1) ^ 2 = (ξ 0) ^ 2 := by
      simp only [coneInverseST, coneInverse_def, mkST_zero, mkST_one]
      calc (ξ 0 * Real.cosh (ξ 1)) ^ 2 - (ξ 0 * Real.sinh (ξ 1)) ^ 2
          = (ξ 0) ^ 2 * (Real.cosh (ξ 1) ^ 2 - Real.sinh (ξ 1) ^ 2) := by ring
        _ = (ξ 0) ^ 2 * 1 := by rw [Real.cosh_sq_sub_sinh_sq]
        _ = (ξ 0) ^ 2 := mul_one _
    rw [hden]
    change ξ 0 * (‖𝓕 ψ (coneInverse (ξ 0, ξ 1))‖ ^ 2 / (ξ 0) ^ 2) = _
    field_simp [hξ.ne']
  rw [h1]
  have hpre : prodMeasEquivSpaceTime ⁻¹' H = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext q
    simp [H, prodMeasEquivSpaceTime_apply]
  have hmap_H : Measure.map prodMeasEquivSpaceTime
      ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) =
      (volume : Measure SpaceTime).restrict H := by
    rw [← hpre, ← prodMeasEquivSpaceTime.measurableEmbedding.restrict_map,
      measurePreserving_prodMeasEquivSpaceTime.map_eq]
  rw [← hmap_H, prodMeasEquivSpaceTime.measurableEmbedding.integral_map]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q _ ↦ ?_
  simp [prodMeasEquivSpaceTime_apply]

/-- Integrability transfer between the cone integral for $\Delta(\psi)$ and the scale-boost
integral over $(0, \infty) \times \mathbb{R}$. -/
theorem integrableOn_scaleBoost_of_cone {ψ : SpaceTime → ℂ}
    (hint : IntegrableOn (fun ξ : SpaceTime ↦ ‖𝓕 ψ ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
      posNearFieldCone volume) :
    IntegrableOn (fun q : ℝ × ℝ ↦ ‖𝓕 ψ (coneInverse q)‖ ^ 2 / q.1)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
  let H : Set SpaceTime := {ξ : SpaceTime | 0 < ξ 0}
  have hH_meas : MeasurableSet H := measurableSet_lt measurable_const
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  rw [← image_coneInverseST_posHalf,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hH_meas
      (fun ξ _ ↦ (hasFDerivAt_coneInverseST ξ).hasFDerivWithinAt)
      injOn_coneInverseST_posHalf] at hint
  have hint_H : IntegrableOn (fun ξ : SpaceTime ↦ ‖𝓕 ψ (coneInverse (ξ 0, ξ 1))‖ ^ 2 / ξ 0)
      H volume := by
    refine hint.congr_fun (fun ξ hξ ↦ ?_) hH_meas
    dsimp only
    simp only [H, mem_ofPred_eq] at hξ
    rw [det_coneInverseSTFDeriv, abs_of_pos hξ, smul_eq_mul]
    have hden : (coneInverseST ξ 0) ^ 2 - (coneInverseST ξ 1) ^ 2 = (ξ 0) ^ 2 := by
      simp only [coneInverseST, coneInverse_def, mkST_zero, mkST_one]
      calc (ξ 0 * Real.cosh (ξ 1)) ^ 2 - (ξ 0 * Real.sinh (ξ 1)) ^ 2
          = (ξ 0) ^ 2 * (Real.cosh (ξ 1) ^ 2 - Real.sinh (ξ 1) ^ 2) := by ring
        _ = (ξ 0) ^ 2 * 1 := by rw [Real.cosh_sq_sub_sinh_sq]
        _ = (ξ 0) ^ 2 := mul_one _
    rw [hden]
    change ξ 0 * (‖𝓕 ψ (coneInverse (ξ 0, ξ 1))‖ ^ 2 / (ξ 0) ^ 2) = _
    field_simp [hξ.ne']
  have hpre : prodMeasEquivSpaceTime ⁻¹' H = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext q
    simp [H, prodMeasEquivSpaceTime_apply]
  have hmap_H : Measure.map prodMeasEquivSpaceTime
      ((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) =
      (volume : Measure SpaceTime).restrict H := by
    rw [← hpre, ← prodMeasEquivSpaceTime.measurableEmbedding.restrict_map,
      measurePreserving_prodMeasEquivSpaceTime.map_eq]
  have hcomp : (fun q : ℝ × ℝ ↦ ‖𝓕 ψ (coneInverse q)‖ ^ 2 / q.1) =
      (fun ξ : SpaceTime ↦ ‖𝓕 ψ (coneInverse (ξ 0, ξ 1))‖ ^ 2 / ξ 0) ∘
        prodMeasEquivSpaceTime := by
    ext q
    simp [prodMeasEquivSpaceTime_apply]
  rw [IntegrableOn, hcomp, ← prodMeasEquivSpaceTime.measurableEmbedding.integrable_map_iff,
    hmap_H]
  exact hint_H

/-- Corollary (Eqs. 26–27): if $\hat{\psi}(k, \omega) = \hat{\Psi}(a(k, \omega), \theta(k, \omega))$
on $\mathcal{C}_+^{\mathrm{near}}$, then
$\Delta(\psi) = \int_{(0, \infty) \times \mathbb{R}} \frac{|\hat{\Psi}(a, \theta)|^2}{a}\,
\mathrm{d}(a, \theta)$. -/
theorem boostletAdmissibilityConst_of_scaleBoostWavelet (ψ : SpaceTime → ℂ)
    (Ψhat : ℝ → ℝ → ℂ)
    (hψ : ∀ ξ ∈ posNearFieldCone, 𝓕 ψ ξ = Ψhat (coneScale ξ) (coneBoost ξ)) :
    boostletAdmissibilityConst ψ =
      ∫ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ‖Ψhat q.1 q.2‖ ^ 2 / q.1 := by
  rw [boostletAdmissibilityConst_eq_scaleBoost]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun q hq ↦ ?_
  simp only [mem_prod, mem_Ioi, mem_univ, and_true] at hq
  rw [hψ _ (coneInverse_mem_posNearFieldCone hq q.2), coneScale_coneInverse hq q.2,
    coneBoost_coneInverse hq q.2]

theorem boostletParamSet_def :
    boostletParamSet = Ioi (0 : ℝ) ×ˢ ((univ : Set ℝ) ×ˢ (univ : Set SpaceTime)) := by
  ext ⟨a, θ, τ⟩
  simp [boostletParamSet]

theorem boostletEnergyIntegrand_def
    (ψ f : Lp ℂ 2 (volume : Measure SpaceTime)) (p : BoostletParamSpace) :
    boostletEnergyIntegrand ψ f p =
      if ha : 0 < p.1 then
        p.1 ^ (-3 : ℝ) *
          (‖inner ℂ (boostletAtomLp ψ ha p.2.1 p.2.2) f‖ ^ 2 +
            ‖inner ℂ (farFieldBoostletAtomLp ψ ha p.2.1 p.2.2) f‖ ^ 2)
      else 0 := by
  unfold boostletEnergyIntegrand
  rfl

theorem boostletAdmissibilityConst_def (ψ : SpaceTime → ℂ) :
    boostletAdmissibilityConst ψ =
      ∫ ξ in posNearFieldCone, ‖𝓕 ψ ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2) := by
  unfold boostletAdmissibilityConst
  rfl

theorem coneInverseST_def (ξ : SpaceTime) :
    coneInverseST ξ = coneInverse (ξ 0, ξ 1) := by
  unfold coneInverseST
  rfl

end Papers.arxiv_2403_11362
