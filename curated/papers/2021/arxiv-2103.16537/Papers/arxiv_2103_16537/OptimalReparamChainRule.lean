module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esten Nicolai Wøien, Markus Grasmair, "A
   PDE-based Method for Shape Registration", arXiv:2103.16537, https://arxiv.org/abs/2103.16537.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16537.SRVTShapeSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Relaxed Reparametrisation Chain Rule and Smooth Density

Basic properties of the relaxed reparametrisation space $\Phi$ (`IsAdmissibleReparam`), the almost
everywhere chain rule for the scaled SRVT under $\Phi$, explicit objective representations of
`srvInner` and `srvDist`, smooth polynomial approximation of $\Phi$ by $\mathrm{Diff}_+(I)$, and
reduction of `shapeDistCurves` to an infimum over $\Phi^2$ and $\arccos$ of the supremum of
`srvObjective`.

## Main declarations

* `Papers.arxiv_2103_16537.isAdmissibleReparam_id`, `IsPosDiffeo01.isAdmissibleReparam`,
  `IsAdmissibleReparam.monotoneOn`, `IsAdmissibleReparam.mapsTo`,
  `IsAdmissibleReparam.integral_deriv`: order, range, and integral properties of $\Phi$.
* `Papers.arxiv_2103_16537.IsC1Immersion.absolutelyContinuousOnInterval_comp`,
  `curveLength_comp_admissibleReparam`, `srvt_comp_admissibleReparam_ae`,
  `srvInner_comp_admissibleReparam`, `srvDist_comp_admissibleReparam`: chain rule for $Q(c \circ
  \varphi)$ on $\Phi$ and explicit functional formulas.
* `Papers.arxiv_2103_16537.abs_srvObjective_le_one`, `srvConvexObjective_nonneg`,
  `srvConvexObjective_le_one`, `srvObjective_le_srvConvexObjective`: $L^2$ bounds and domination
  for $J$ and $J_c$.
* `Papers.arxiv_2103_16537.exists_posDiffeo01_approx_admissibleReparam`,
  `exists_posDiffeo01_srvObjective_near`, `shapeDistCurves_eq_sInf_admissibleReparam`,
  `shapeDistCurves_eq_arccos_sSup_srvObjective`: smooth density of $\mathrm{Diff}_+(I)$ in $\Phi$
  and functional reformulation of shape distance.

## Source correspondence

* `chapters/preliminaries.tex` (`arXiv:2103.16537`): relaxed reparametrisation space $\Phi$
  (lines 128–132), `\label{eq:minprob}` infimum equality (lines 134–139), chain rule for $Q(c \circ
  \varphi)$ and `\label{eq:Jdef}`–`\label{eq:Jmax}` (lines 147–173).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_16537

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Polynomial

private lemma zero_mem_unit01 : (0 : ℝ) ∈ unitInterval01 := by simp

private lemma one_mem_unit01 : (1 : ℝ) ∈ unitInterval01 := by simp

private lemma uIcc_01 : uIcc (0 : ℝ) 1 = unitInterval01 := by
  rw [unitInterval01_def, uIcc_of_le zero_le_one]

private lemma uIoc_01_subset : uIoc (0 : ℝ) 1 ⊆ unitInterval01 := by
  rw [uIoc_of_le zero_le_one, unitInterval01_def]
  exact Ioc_subset_Icc_self

private lemma ae_uIoc_of_ae_unitInterval01 {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict unitInterval01, P t) :
    ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → P t := by
  have hm : MeasurableSet unitInterval01 := unitInterval01_def ▸ measurableSet_Icc
  rw [ae_restrict_iff' hm] at h
  filter_upwards [h] with t ht hmem
  exact ht (uIoc_01_subset hmem)

private lemma ae_Icc_of_ae_unitInterval01 {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict unitInterval01, P t) :
    ∀ᵐ t, t ∈ Icc (0 : ℝ) 1 → P t := by
  have hm : MeasurableSet unitInterval01 := unitInterval01_def ▸ measurableSet_Icc
  rw [ae_restrict_iff' hm] at h
  filter_upwards [h] with t ht hmem
  exact ht (unitInterval01_def ▸ hmem)

private lemma ae_Ioo_of_ae_unitInterval01 {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict unitInterval01, P t) :
    ∀ᵐ t ∂volume.restrict unitInterval01, t ∈ Ioo (0 : ℝ) 1 ∧ P t := by
  have hIoo : ∀ᵐ t ∂volume.restrict unitInterval01, t ∈ Ioo (0 : ℝ) 1 := by
    rw [unitInterval01_def, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hIoo, h] with t ht hp using ⟨ht, hp⟩

private lemma two_mul_abs_mul_le {a b η : ℝ} (hη : 0 < η) :
    2 * |a * b| ≤ η * a ^ 2 + η⁻¹ * b ^ 2 := by
  have hsq := sq_nonneg (Real.sqrt η * |a| - (Real.sqrt η)⁻¹ * |b|)
  have hexp : (Real.sqrt η * |a| - (Real.sqrt η)⁻¹ * |b|) ^ 2 =
      Real.sqrt η ^ 2 * |a| ^ 2 - 2 * (Real.sqrt η * (Real.sqrt η)⁻¹) * (|a| * |b|) +
        (Real.sqrt η)⁻¹ ^ 2 * |b| ^ 2 := by ring
  have h1 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
  have h2 : (Real.sqrt η)⁻¹ ^ 2 = η⁻¹ := by rw [inv_pow, h1]
  have h3 : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hη).ne'
  rw [hexp, h1, h2, h3, sq_abs, sq_abs, ← abs_mul] at hsq
  linarith

private lemma intervalIntegrable_sub_sq {a b : ℝ → ℝ}
    (ha_m : AEStronglyMeasurable a (volume.restrict (uIoc 0 1)))
    (hb_m : AEStronglyMeasurable b (volume.restrict (uIoc 0 1)))
    (ha : IntervalIntegrable (fun t ↦ a t ^ 2) volume 0 1)
    (hb : IntervalIntegrable (fun t ↦ b t ^ 2) volume 0 1) :
    IntervalIntegrable (fun t ↦ (a t - b t) ^ 2) volume 0 1 := by
  refine ((ha.const_mul 2).add (hb.const_mul 2)).mono_fun' ((ha_m.sub hb_m).pow 2) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := sq_nonneg (a t + b t)
  linarith [show (a t + b t) ^ 2 + (a t - b t) ^ 2 = 2 * a t ^ 2 + 2 * b t ^ 2 by ring]

/-! ### Part 1: Basic Properties of Admissible Reparametrisations -/

/-- Every smooth orientation-preserving diffeomorphism $\varphi \in \mathrm{Diff}_+(I)$ belongs to
the relaxed reparametrisation space $\Phi$. -/
theorem IsPosDiffeo01.isAdmissibleReparam {φ : ℝ → ℝ} (hφ : IsPosDiffeo01 φ) :
    IsAdmissibleReparam φ := by
  rcases isPosDiffeo01_iff.mp hφ with ⟨hcd, h0, h1, hpos⟩
  have hc1 : ContDiffOn ℝ 1 φ (uIcc 0 1) := by
    rw [uIcc_01]; exact hcd.of_le (by simp)
  refine isAdmissibleReparam_iff.mpr ⟨hc1.absolutelyContinuousOnInterval, h0, h1, ?_⟩
  rw [unitInterval01_def, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hnhds : unitInterval01 ∈ 𝓝 t := unitInterval01_def ▸ Icc_mem_nhds ht.1 ht.2
  rw [← derivWithin_of_mem_nhds hnhds]
  exact (hpos t (mem_of_mem_nhds hnhds)).le

/-- The identity map belongs to $\Phi$. -/
theorem isAdmissibleReparam_id : IsAdmissibleReparam id :=
  isPosDiffeo01_id.isAdmissibleReparam

/-- Every $\varphi \in \Phi$ is continuous on $[0, 1]$. -/
theorem IsAdmissibleReparam.continuousOn {φ : ℝ → ℝ} (hφ : IsAdmissibleReparam φ) :
    ContinuousOn φ unitInterval01 := by
  rw [← uIcc_01]
  exact (isAdmissibleReparam_iff.mp hφ).1.continuousOn

/-- Every $\varphi \in \Phi$ is monotone non-decreasing on $[0, 1]$. -/
theorem IsAdmissibleReparam.monotoneOn {φ : ℝ → ℝ} (hφ : IsAdmissibleReparam φ) :
    MonotoneOn φ unitInterval01 := by
  rcases isAdmissibleReparam_iff.mp hφ with ⟨hac, _, _, hnn⟩
  intro a ha b hb hab
  have ha' := mem_unitInterval01_iff.mp ha
  have hb' := mem_unitInterval01_iff.mp hb
  have hsub : uIcc a b ⊆ uIcc 0 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha'.1 hb'.2
  have hftc := (hac.mono hsub).integral_deriv_eq_sub
  have hint : 0 ≤ ∫ x in a..b, deriv φ x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_Icc_of_ae_unitInterval01 hnn] with t ht hmem
    exact ht ⟨ha'.1.trans hmem.1, hmem.2.trans hb'.2⟩
  linarith

/-- Every $\varphi \in \Phi$ maps $[0, 1]$ into $[0, 1]$. -/
theorem IsAdmissibleReparam.mapsTo {φ : ℝ → ℝ} (hφ : IsAdmissibleReparam φ) :
    MapsTo φ unitInterval01 unitInterval01 := by
  rcases isAdmissibleReparam_iff.mp hφ with ⟨_, h0, h1, _⟩
  intro t ht
  have ht' := mem_unitInterval01_iff.mp ht
  refine mem_unitInterval01_iff.mpr ⟨?_, ?_⟩
  · simpa [h0] using hφ.monotoneOn zero_mem_unit01 ht ht'.1
  · simpa [h1] using hφ.monotoneOn ht one_mem_unit01 ht'.2

/-- The derivative of $\varphi \in \Phi$ integrates to $1$ on $[0, 1]$. -/
theorem IsAdmissibleReparam.integral_deriv {φ : ℝ → ℝ} (hφ : IsAdmissibleReparam φ) :
    (∫ t in (0 : ℝ)..1, deriv φ t) = 1 := by
  rcases isAdmissibleReparam_iff.mp hφ with ⟨hac, h0, h1, _⟩
  rw [hac.integral_deriv_eq_sub, h1, h0, sub_zero]

/-! ### Part 2: Chain Rule for the SRVT on $\Phi$ -/

/-- Re-parametrising a $C^1$ immersion by $\varphi \in \Phi$ yields an absolutely continuous curve
on $[0, 1]$. -/
theorem IsC1Immersion.absolutelyContinuousOnInterval_comp {d : ℕ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} {φ : ℝ → ℝ}
    (hc : IsC1Immersion d c) (hφ : IsAdmissibleReparam φ) :
    AbsolutelyContinuousOnInterval (c ∘ φ) 0 1 := by
  obtain ⟨K, hK⟩ := (isC1Immersion_iff.mp hc).1.exists_lipschitzOnWith (by decide)
    (unitInterval01_def ▸ convex_Icc 0 1) (unitInterval01_def ▸ isCompact_Icc)
  exact hK.comp_absolutelyContinuousOnInterval (uIcc_01 ▸ hφ.mapsTo)
    (isAdmissibleReparam_iff.mp hφ).1

/-- Almost everywhere chain rule for the velocity of $c \circ \varphi$ when $c$ is a $C^1$ immersion
and $\varphi \in \Phi$. -/
theorem derivWithin_comp_admissibleReparam_ae {d : ℕ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} {φ : ℝ → ℝ}
    (hc : IsC1Immersion d c) (hφ : IsAdmissibleReparam φ) :
    derivWithin (c ∘ φ) unitInterval01 =ᵐ[volume.restrict unitInterval01]
      fun t ↦ deriv φ t • derivWithin c unitInterval01 (φ t) := by
  have hac := (isAdmissibleReparam_iff.mp hφ).1
  have hdiff_ae : ∀ᵐ t ∂volume.restrict unitInterval01, DifferentiableAt ℝ φ t := by
    have h := hac.ae_differentiableAt
    rw [uIcc_01] at h
    rwa [ae_restrict_iff' (unitInterval01_def ▸ measurableSet_Icc)]
  filter_upwards [ae_Ioo_of_ae_unitInterval01 hdiff_ae] with t ⟨ht, hdt⟩
  have hnhds : unitInterval01 ∈ 𝓝 t := unitInterval01_def ▸ Icc_mem_nhds ht.1 ht.2
  have ht_mem : t ∈ unitInterval01 := mem_of_mem_nhds hnhds
  have hφ_within : HasDerivWithinAt φ (deriv φ t) unitInterval01 t :=
    hdt.hasDerivAt.hasDerivWithinAt
  have hc_within : HasDerivWithinAt c (derivWithin c unitInterval01 (φ t)) unitInterval01 (φ t) :=
    ((isC1Immersion_iff.mp hc).1.differentiableOn one_ne_zero (φ t)
      (hφ.mapsTo ht_mem)).hasDerivWithinAt
  exact (hc_within.scomp t hφ_within hφ.mapsTo).derivWithin
    (uniqueDiffOn_unitInterval01 t ht_mem)

/-- Arc length is invariant under admissible reparametrisations $\varphi \in \Phi$. -/
theorem curveLength_comp_admissibleReparam {d : ℕ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} {φ : ℝ → ℝ}
    (hc : IsC1Immersion d c) (hφ : IsAdmissibleReparam φ) :
    curveLength (c ∘ φ) = curveLength c := by
  rcases isAdmissibleReparam_iff.mp hφ with ⟨hac, h0, h1, hnn⟩
  rw [curveLength_def, curveLength_def]
  have hcongr : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 →
      ‖derivWithin (c ∘ φ) unitInterval01 t‖ =
        deriv φ t • ‖derivWithin c unitInterval01 (φ t)‖ := by
    filter_upwards [ae_uIoc_of_ae_unitInterval01 (derivWithin_comp_admissibleReparam_ae hc hφ),
      ae_uIoc_of_ae_unitInterval01 hnn] with t hderiv hpos hmem
    rw [hderiv hmem, norm_smul, Real.norm_of_nonneg (hpos hmem), smul_eq_mul]
  rw [intervalIntegral.integral_congr_ae hcongr]
  have hf_cont : ContinuousOn (fun u ↦ ‖derivWithin c unitInterval01 u‖) (uIcc (φ 0) (φ 1)) := by
    rw [h0, h1, uIcc_01]
    exact (continuousOn_derivWithin_of_isC1Immersion hc).norm
  have hsub := hac.integral_deriv_smul_comp_of_monotoneOn zero_le_one
    (unitInterval01_def ▸ hφ.monotoneOn) hf_cont.intervalIntegrable
  rwa [h0, h1] at hsub

/-- Almost everywhere chain rule $Q(c \circ \varphi)(t) = \sqrt{\varphi'(t)} \, Q(c)(\varphi(t))$
for $c \in \mathrm{Imm}(I; \mathbb{R}^d)$ and $\varphi \in \Phi$. -/
theorem srvt_comp_admissibleReparam_ae {d : ℕ}
    {c : ℝ → EuclideanSpace ℝ (Fin d)} {φ : ℝ → ℝ}
    (hc : IsC1Immersion d c) (hφ : IsAdmissibleReparam φ) :
    srvt (c ∘ φ) =ᵐ[volume.restrict unitInterval01]
      fun t ↦ Real.sqrt (deriv φ t) • srvt c (φ t) := by
  have hnn := (isAdmissibleReparam_iff.mp hφ).2.2.2
  filter_upwards [ae_Ioo_of_ae_unitInterval01 (derivWithin_comp_admissibleReparam_ae hc hφ),
    hnn] with t ⟨_, hderiv⟩ hpos
  rw [srvt_def, srvt_def, curveLength_comp_admissibleReparam hc hφ, hderiv]
  rcases eq_or_lt_of_le hpos with hzero | hgt
  · rw [← hzero]
    simp
  · set v := derivWithin c unitInterval01 (φ t)
    have hsq : (Real.sqrt (deriv φ t))⁻¹ * deriv φ t = Real.sqrt (deriv φ t) := by
      have hne : Real.sqrt (deriv φ t) ≠ 0 := (Real.sqrt_pos.mpr hgt).ne'
      calc (Real.sqrt (deriv φ t))⁻¹ * deriv φ t
        _ = (Real.sqrt (deriv φ t))⁻¹ * (Real.sqrt (deriv φ t) * Real.sqrt (deriv φ t)) := by
            rw [Real.mul_self_sqrt hgt.le]
        _ = Real.sqrt (deriv φ t) := inv_mul_cancel_left₀ hne _
    rw [norm_smul, Real.norm_of_nonneg hgt.le, Real.sqrt_mul hgt.le, mul_inv]
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul]
    calc (Real.sqrt (curveLength c))⁻¹ *
          (((Real.sqrt (deriv φ t))⁻¹ * (Real.sqrt ‖v‖)⁻¹) * (deriv φ t * v i))
      _ = ((Real.sqrt (deriv φ t))⁻¹ * deriv φ t) *
            ((Real.sqrt (curveLength c))⁻¹ * ((Real.sqrt ‖v‖)⁻¹ * v i)) := by ring
      _ = Real.sqrt (deriv φ t) *
            ((Real.sqrt (curveLength c))⁻¹ * ((Real.sqrt ‖v‖)⁻¹ * v i)) := by rw [hsq]

/-- Interval integrability of the integrand of `srvObjective` for continuous $q_1, q_2$ on $[0, 1]$
and $\varphi_1, \varphi_2 \in \Phi$. -/
theorem intervalIntegrable_srvObjective {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)} {φ₁ φ₂ : ℝ → ℝ}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01)
    (hφ₁ : IsAdmissibleReparam φ₁) (hφ₂ : IsAdmissibleReparam φ₂) :
    IntervalIntegrable
      (fun t ↦ ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv φ₁ t * deriv φ₂ t))
      volume 0 1 := by
  have hcont : ContinuousOn (fun t ↦ ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) unitInterval01 :=
    (hq₁.comp hφ₁.continuousOn hφ₁.mapsTo).inner (hq₂.comp hφ₂.continuousOn hφ₂.mapsTo)
  obtain ⟨C, hC⟩ := (unitInterval01_def ▸ isCompact_Icc).exists_bound_of_continuousOn hcont
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 zero_mem_unit01)
  have hd1 := (isAdmissibleReparam_iff.mp hφ₁).1.intervalIntegrable_deriv
  have hd2 := (isAdmissibleReparam_iff.mp hφ₂).1.intervalIntegrable_deriv
  have hdom : IntervalIntegrable (fun t ↦ C * (deriv φ₁ t + deriv φ₂ t)) volume 0 1 :=
    (hd1.add hd2).const_mul C
  have hcont' : ContinuousOn (fun t ↦ ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) (uIcc 0 1) := by
    rwa [uIcc_01]
  have hm1 : AEStronglyMeasurable (fun t ↦ ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ)
      (volume.restrict (uIoc 0 1)) :=
    (hcont'.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
  have hm2 : AEStronglyMeasurable (fun t ↦ Real.sqrt (deriv φ₁ t * deriv φ₂ t))
      (volume.restrict (uIoc 0 1)) :=
    ((measurable_deriv φ₁).mul (measurable_deriv φ₂)).sqrt.aestronglyMeasurable
  refine hdom.mono_fun' (hm1.mul hm2) ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_uIoc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hφ₁).2.2.2,
    ae_uIoc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hφ₂).2.2.2] with t h1 h2 hmem
  have ht_mem : t ∈ unitInterval01 := uIoc_01_subset hmem
  have hsq : Real.sqrt (deriv φ₁ t * deriv φ₂ t) ≤ deriv φ₁ t + deriv φ₂ t := by
    rw [← Real.sqrt_sq (add_nonneg (h1 hmem) (h2 hmem))]
    exact Real.sqrt_le_sqrt (by nlinarith [h1 hmem, h2 hmem])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (hC t ht_mem) hsq (Real.sqrt_nonneg _) hC0

/-- Interval integrability of the integrand of `srvConvexObjective` for continuous $q_1, q_2$ on
$[0, 1]$ and $\varphi_1, \varphi_2 \in \Phi$. -/
theorem intervalIntegrable_srvConvexObjective {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)} {φ₁ φ₂ : ℝ → ℝ}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01)
    (hφ₁ : IsAdmissibleReparam φ₁) (hφ₂ : IsAdmissibleReparam φ₂) :
    IntervalIntegrable
      (fun t ↦ max (⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) 0 * Real.sqrt (deriv φ₁ t * deriv φ₂ t))
      volume 0 1 := by
  have hcont : ContinuousOn (fun t ↦ max (⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) 0) unitInterval01 :=
    ((hq₁.comp hφ₁.continuousOn hφ₁.mapsTo).inner
      (hq₂.comp hφ₂.continuousOn hφ₂.mapsTo)).sup continuousOn_const
  obtain ⟨C, hC⟩ := (unitInterval01_def ▸ isCompact_Icc).exists_bound_of_continuousOn hcont
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 zero_mem_unit01)
  have hd1 := (isAdmissibleReparam_iff.mp hφ₁).1.intervalIntegrable_deriv
  have hd2 := (isAdmissibleReparam_iff.mp hφ₂).1.intervalIntegrable_deriv
  have hdom : IntervalIntegrable (fun t ↦ C * (deriv φ₁ t + deriv φ₂ t)) volume 0 1 :=
    (hd1.add hd2).const_mul C
  have hcont' : ContinuousOn (fun t ↦ max (⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) 0) (uIcc 0 1) := by
    rwa [uIcc_01]
  have hm1 : AEStronglyMeasurable (fun t ↦ max (⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) 0)
      (volume.restrict (uIoc 0 1)) :=
    (hcont'.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
  have hm2 : AEStronglyMeasurable (fun t ↦ Real.sqrt (deriv φ₁ t * deriv φ₂ t))
      (volume.restrict (uIoc 0 1)) :=
    ((measurable_deriv φ₁).mul (measurable_deriv φ₂)).sqrt.aestronglyMeasurable
  refine hdom.mono_fun' (hm1.mul hm2) ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_uIoc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hφ₁).2.2.2,
    ae_uIoc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hφ₂).2.2.2] with t h1 h2 hmem
  have ht_mem : t ∈ unitInterval01 := uIoc_01_subset hmem
  have hsq : Real.sqrt (deriv φ₁ t * deriv φ₂ t) ≤ deriv φ₁ t + deriv φ₂ t := by
    rw [← Real.sqrt_sq (add_nonneg (h1 hmem) (h2 hmem))]
    exact Real.sqrt_le_sqrt (by nlinarith [h1 hmem, h2 hmem])
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (hC t ht_mem) hsq (Real.sqrt_nonneg _) hC0

/-- Explicit representation of `srvInner (c₁ ∘ φ₁) (c₂ ∘ φ₂)` via `srvObjective` on $\Phi^2$. -/
theorem srvInner_comp_admissibleReparam {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} {φ₁ φ₂ : ℝ → ℝ}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (hφ₁ : IsAdmissibleReparam φ₁) (hφ₂ : IsAdmissibleReparam φ₂) :
    srvInner (c₁ ∘ φ₁) (c₂ ∘ φ₂) = srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂ := by
  rw [srvInner_def, srvObjective_def]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_uIoc_of_ae_unitInterval01 (srvt_comp_admissibleReparam_ae hc₁ hφ₁),
    ae_uIoc_of_ae_unitInterval01 (srvt_comp_admissibleReparam_ae hc₂ hφ₂),
    ae_uIoc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hφ₁).2.2.2] with t hq₁ hq₂ hnn₁ hmem
  rw [hq₁ hmem, hq₂ hmem, real_inner_smul_left, real_inner_smul_right,
    Real.sqrt_mul (hnn₁ hmem)]
  ring

/-- Explicit representation of `srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂)` via $\arccos \circ J$ on $\Phi^2$. -/
theorem srvDist_comp_admissibleReparam {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)} {φ₁ φ₂ : ℝ → ℝ}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂)
    (hφ₁ : IsAdmissibleReparam φ₁) (hφ₂ : IsAdmissibleReparam φ₂) :
    srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂) = Real.arccos (srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂) := by
  rw [srvDist_def, srvInner_comp_admissibleReparam hc₁ hc₂ hφ₁ hφ₂]

private lemma integral_deriv_mul_norm_sq_eq {d : ℕ}
    {q : ℝ → EuclideanSpace ℝ (Fin d)} {φ : ℝ → ℝ}
    (hq : ContinuousOn q unitInterval01) (hφ : IsAdmissibleReparam φ) :
    (∫ t in (0 : ℝ)..1, deriv φ t * ‖q (φ t)‖ ^ 2) = ∫ u in (0 : ℝ)..1, ‖q u‖ ^ 2 := by
  rcases isAdmissibleReparam_iff.mp hφ with ⟨hac, h0, h1, _⟩
  have hf_cont : ContinuousOn (fun u ↦ ‖q u‖ ^ 2) (uIcc (φ 0) (φ 1)) := by
    rw [h0, h1, uIcc_01]; exact hq.norm.pow 2
  have hsub := hac.integral_deriv_smul_comp_of_monotoneOn zero_le_one
    (unitInterval01_def ▸ hφ.monotoneOn) hf_cont.intervalIntegrable
  simpa only [smul_eq_mul, h0, h1] using hsub

/-- Non-negativity of `srvConvexObjective` on $\Phi^2$. -/
theorem srvConvexObjective_nonneg {d : ℕ}
    (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) (φ₁ φ₂ : ℝ → ℝ) :
    0 ≤ srvConvexObjective q₁ q₂ φ₁ φ₂ := by
  rw [srvConvexObjective_def]
  exact intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ ↦ mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _))

/-- Pointwise domination `srvObjective ≤ srvConvexObjective` on $\Phi^2$. -/
theorem srvObjective_le_srvConvexObjective {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)} {φ₁ φ₂ : ℝ → ℝ}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01)
    (hφ₁ : IsAdmissibleReparam φ₁) (hφ₂ : IsAdmissibleReparam φ₂) :
    srvObjective q₁ q₂ φ₁ φ₂ ≤ srvConvexObjective q₁ q₂ φ₁ φ₂ := by
  rw [srvObjective_def, srvConvexObjective_def]
  exact intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_srvObjective hq₁ hq₂ hφ₁ hφ₂)
    (intervalIntegrable_srvConvexObjective hq₁ hq₂ hφ₁ hφ₂)
    (fun _ _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- $L^2$ Cauchy–Schwarz bound `srvConvexObjective q₁ q₂ φ₁ φ₂ ≤ 1` for unit-norm continuous
fields $q_1, q_2$ on $[0, 1]$ and $\varphi_1, \varphi_2 \in \Phi$. -/
theorem srvConvexObjective_le_one {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)} {φ₁ φ₂ : ℝ → ℝ}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01)
    (hn₁ : (∫ u in (0 : ℝ)..1, ‖q₁ u‖ ^ 2) = 1)
    (hn₂ : (∫ u in (0 : ℝ)..1, ‖q₂ u‖ ^ 2) = 1)
    (hφ₁ : IsAdmissibleReparam φ₁) (hφ₂ : IsAdmissibleReparam φ₂) :
    srvConvexObjective q₁ q₂ φ₁ φ₂ ≤ 1 := by
  have hc1 : ContinuousOn (fun t ↦ ‖q₁ (φ₁ t)‖ ^ 2) (uIcc 0 1) := by
    rw [uIcc_01]; exact (hq₁.comp hφ₁.continuousOn hφ₁.mapsTo).norm.pow 2
  have hc2 : ContinuousOn (fun t ↦ ‖q₂ (φ₂ t)‖ ^ 2) (uIcc 0 1) := by
    rw [uIcc_01]; exact (hq₂.comp hφ₂.continuousOn hφ₂.mapsTo).norm.pow 2
  have hi1 : IntervalIntegrable (fun t ↦ deriv φ₁ t * ‖q₁ (φ₁ t)‖ ^ 2) volume 0 1 :=
    (isAdmissibleReparam_iff.mp hφ₁).1.intervalIntegrable_deriv.mul_continuousOn hc1
  have hi2 : IntervalIntegrable (fun t ↦ deriv φ₂ t * ‖q₂ (φ₂ t)‖ ^ 2) volume 0 1 :=
    (isAdmissibleReparam_iff.mp hφ₂).1.intervalIntegrable_deriv.mul_continuousOn hc2
  have hle : srvConvexObjective q₁ q₂ φ₁ φ₂ ≤
      ∫ t in (0 : ℝ)..1, (deriv φ₁ t * ‖q₁ (φ₁ t)‖ ^ 2 + deriv φ₂ t * ‖q₂ (φ₂ t)‖ ^ 2) / 2 := by
    rw [srvConvexObjective_def]
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one
      (intervalIntegrable_srvConvexObjective hq₁ hq₂ hφ₁ hφ₂) ((hi1.add hi2).div_const 2) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_Icc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hφ₁).2.2.2,
      ae_Icc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hφ₂).2.2.2] with t h1 h2 hmem
    have hd1 := h1 hmem
    have hd2 := h2 hmem
    have hmax : max (⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) 0 ≤ ‖q₁ (φ₁ t)‖ * ‖q₂ (φ₂ t)‖ :=
      max_le (real_inner_le_norm _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hmul : max (⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) 0 * Real.sqrt (deriv φ₁ t * deriv φ₂ t) ≤
        (‖q₁ (φ₁ t)‖ * Real.sqrt (deriv φ₁ t)) * (‖q₂ (φ₂ t)‖ * Real.sqrt (deriv φ₂ t)) := by
      calc max (⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) 0 * Real.sqrt (deriv φ₁ t * deriv φ₂ t)
        _ ≤ (‖q₁ (φ₁ t)‖ * ‖q₂ (φ₂ t)‖) * (Real.sqrt (deriv φ₁ t) * Real.sqrt (deriv φ₂ t)) := by
            rw [← Real.sqrt_mul hd1]
            exact mul_le_mul_of_nonneg_right hmax (Real.sqrt_nonneg _)
        _ = (‖q₁ (φ₁ t)‖ * Real.sqrt (deriv φ₁ t)) *
              (‖q₂ (φ₂ t)‖ * Real.sqrt (deriv φ₂ t)) := by ring
    have hamgm : (‖q₁ (φ₁ t)‖ * Real.sqrt (deriv φ₁ t)) *
        (‖q₂ (φ₂ t)‖ * Real.sqrt (deriv φ₂ t)) ≤
        (deriv φ₁ t * ‖q₁ (φ₁ t)‖ ^ 2 + deriv φ₂ t * ‖q₂ (φ₂ t)‖ ^ 2) / 2 := by
      have hsq1 : (Real.sqrt (deriv φ₁ t)) ^ 2 = deriv φ₁ t := Real.sq_sqrt hd1
      have hsq2 : (Real.sqrt (deriv φ₂ t)) ^ 2 = deriv φ₂ t := Real.sq_sqrt hd2
      have hdiff := sq_nonneg (‖q₁ (φ₁ t)‖ * Real.sqrt (deriv φ₁ t) -
        ‖q₂ (φ₂ t)‖ * Real.sqrt (deriv φ₂ t))
      have hexp : (‖q₁ (φ₁ t)‖ * Real.sqrt (deriv φ₁ t) -
          ‖q₂ (φ₂ t)‖ * Real.sqrt (deriv φ₂ t)) ^ 2 =
          (Real.sqrt (deriv φ₁ t)) ^ 2 * ‖q₁ (φ₁ t)‖ ^ 2 +
            (Real.sqrt (deriv φ₂ t)) ^ 2 * ‖q₂ (φ₂ t)‖ ^ 2 -
            2 * ((‖q₁ (φ₁ t)‖ * Real.sqrt (deriv φ₁ t)) *
              (‖q₂ (φ₂ t)‖ * Real.sqrt (deriv φ₂ t))) := by ring
      rw [hexp, hsq1, hsq2] at hdiff
      linarith
    exact hmul.trans hamgm
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2,
    integral_deriv_mul_norm_sq_eq hq₁ hφ₁, integral_deriv_mul_norm_sq_eq hq₂ hφ₂,
    hn₁, hn₂] at hle
  linarith

/-- Bound `|srvObjective q₁ q₂ φ₁ φ₂| ≤ 1` for unit-norm continuous fields $q_1, q_2$ on $[0, 1]$
and $\varphi_1, \varphi_2 \in \Phi$. -/
theorem abs_srvObjective_le_one {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)} {φ₁ φ₂ : ℝ → ℝ}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01)
    (hn₁ : (∫ u in (0 : ℝ)..1, ‖q₁ u‖ ^ 2) = 1)
    (hn₂ : (∫ u in (0 : ℝ)..1, ‖q₂ u‖ ^ 2) = 1)
    (hφ₁ : IsAdmissibleReparam φ₁) (hφ₂ : IsAdmissibleReparam φ₂) :
    |srvObjective q₁ q₂ φ₁ φ₂| ≤ 1 := by
  refine abs_le.mpr ⟨?_, (srvObjective_le_srvConvexObjective hq₁ hq₂ hφ₁ hφ₂).trans
    (srvConvexObjective_le_one hq₁ hq₂ hn₁ hn₂ hφ₁ hφ₂)⟩
  have hneg : -srvObjective q₁ q₂ φ₁ φ₂ = srvObjective (-q₁) q₂ φ₁ φ₂ := by
    rw [srvObjective_def, srvObjective_def, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp
  have hn₁' : (∫ u in (0 : ℝ)..1, ‖(-q₁) u‖ ^ 2) = 1 := by simpa using hn₁
  have hle := (srvObjective_le_srvConvexObjective hq₁.neg hq₂ hφ₁ hφ₂).trans
    (srvConvexObjective_le_one hq₁.neg hq₂ hn₁' hn₂ hφ₁ hφ₂)
  linarith

/-! ### Part 3: Smooth Polynomial Density of $\mathrm{Diff}_+(I)$ in $\Phi$ -/

private def polyAntideriv (R : ℝ[X]) (t : ℝ) : ℝ :=
  ∑ i ∈ R.support, R.coeff i * (t ^ (i + 1) / ((i : ℝ) + 1))

private lemma polyAntideriv_zero (R : ℝ[X]) : polyAntideriv R 0 = 0 := by
  simp [polyAntideriv]

private lemma contDiff_polyAntideriv (R : ℝ[X]) : ContDiff ℝ ⊤ (polyAntideriv R) := by
  unfold polyAntideriv
  refine ContDiff.sum fun i _ ↦ ?_
  exact (contDiff_const (c := R.coeff i)).mul
    (((contDiff_id (E := ℝ)).pow (i + 1)).div_const ((i : ℝ) + 1))

private lemma hasDerivAt_polyAntideriv (R : ℝ[X]) (t : ℝ) :
    HasDerivAt (polyAntideriv R) (R.eval t) t := by
  unfold polyAntideriv
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id' t
  have hpow : ∀ i : ℕ,
      HasDerivAt (fun x : ℝ ↦ x ^ (i + 1)) (((i : ℝ) + 1) * t ^ i) t := fun i ↦ by
    induction i with
    | zero => simpa using hid
    | succ i ih =>
        convert ih.mul hid using 1
        · ext x; exact pow_succ x (i + 1)
        · push_cast; ring
  have hterm : ∀ i : ℕ,
      HasDerivAt (fun x : ℝ ↦ R.coeff i * (x ^ (i + 1) / ((i : ℝ) + 1)))
        (R.coeff i * t ^ i) t := fun i ↦ by
    have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
    convert ((hpow i).div_const ((i : ℝ) + 1)).const_mul (R.coeff i) using 1
    field_simp
  induction R.support using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hterm i).add ih

private lemma polyAntideriv_eq_integral (R : ℝ[X]) (t : ℝ) :
    polyAntideriv R t = ∫ s in (0 : ℝ)..t, R.eval s := by
  have hcont : Continuous (fun s ↦ R.eval s) := R.continuous
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_polyAntideriv R x) (hcont.intervalIntegrable 0 t)
  rw [hftc, polyAntideriv_zero, sub_zero]

/-- Any $g \in L^2([0, 1])$ can be approximated in $L^2([0, 1])$ by a polynomial on $[0, 1]$. -/
private lemma exists_polynomial_l2_approx {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict unitInterval01))
    (hg_sq : Integrable (fun t ↦ g t ^ 2) (volume.restrict unitInterval01))
    {η : ℝ} (hη : 0 < η) :
    ∃ P : ℝ[X], (∫ t in (0 : ℝ)..1, (P.eval t - g t) ^ 2) ≤ η ^ 2 := by
  let f₀ : ℝ → ℝ := unitInterval01.indicator g
  have hmeas_set : MeasurableSet unitInterval01 := unitInterval01_def ▸ measurableSet_Icc
  have hf₀_meas : AEStronglyMeasurable f₀ volume :=
    (aestronglyMeasurable_indicator_iff hmeas_set).mpr hg_meas
  have hf₀_sq : Integrable (fun x ↦ f₀ x ^ 2) volume := by
    have heq : (fun x ↦ f₀ x ^ 2) = unitInterval01.indicator (fun x ↦ g x ^ 2) := by
      ext x; by_cases hx : x ∈ unitInterval01 <;> simp [f₀, hx]
    rw [heq, integrable_indicator_iff hmeas_set]
    exact hg_sq
  have hf₀_lp : MemLp f₀ (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hf₀_meas).mpr hf₀_sq
  have hδ : 0 < η ^ 2 / 4 := by positivity
  obtain ⟨h, hh_int, hh_lp_raw⟩ :=
    hf₀_lp.exists_boundedContinuous_integral_rpow_sub_le zero_lt_two hδ
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 h
    h.continuous.continuousOn (η / 2) (half_pos hη)
  refine ⟨P, ?_⟩
  have hg_uIoc : AEStronglyMeasurable g (volume.restrict (uIoc 0 1)) :=
    hg_meas.mono_measure (Measure.restrict_mono uIoc_01_subset le_rfl)
  have hg_int_01 : IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (unitInterval01_def ▸ hg_sq)
  have hh_int_01 : IntervalIntegrable (fun t ↦ h t ^ 2) volume 0 1 :=
    (show Continuous (fun t ↦ h t ^ 2) from h.continuous.pow 2).intervalIntegrable 0 1
  have hP_int_01 : IntervalIntegrable (fun t ↦ P.eval t ^ 2) volume 0 1 :=
    (show Continuous (fun t ↦ P.eval t ^ 2) from P.continuous.pow 2).intervalIntegrable 0 1
  have h_sub_int : IntervalIntegrable (fun t ↦ (g t - h t) ^ 2) volume 0 1 :=
    intervalIntegrable_sub_sq hg_uIoc h.continuous.aestronglyMeasurable hg_int_01 hh_int_01
  have hPh_int : IntervalIntegrable (fun t ↦ (P.eval t - h t) ^ 2) volume 0 1 :=
    intervalIntegrable_sub_sq P.continuous.aestronglyMeasurable
      h.continuous.aestronglyMeasurable hP_int_01 hh_int_01
  have hP_sub_int : IntervalIntegrable (fun t ↦ (P.eval t - g t) ^ 2) volume 0 1 :=
    intervalIntegrable_sub_sq P.continuous.aestronglyMeasurable hg_uIoc hP_int_01 hg_int_01
  have h_le1 : (∫ t in (0 : ℝ)..1, (g t - h t) ^ 2) ≤ η ^ 2 / 4 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← unitInterval01_def]
    have heq : ∀ t ∈ unitInterval01, (g t - h t) ^ 2 = ‖f₀ t - h t‖ ^ (2 : ℝ) := by
      intro t ht
      rw [show f₀ t = g t from indicator_of_mem ht g, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [setIntegral_congr_fun hmeas_set heq]
    have hreal_int : Integrable (fun x ↦ ‖f₀ x - h x‖ ^ (2 : ℝ)) volume := by
      have hdiff_lp : MemLp (fun x ↦ f₀ x - h x) 2 volume := by
        have hsub := hf₀_lp.sub hh_lp_raw
        rwa [ENNReal.ofReal_ofNat] at hsub
      have hsq_int := (memLp_two_iff_integrable_sq hdiff_lp.aestronglyMeasurable).mp hdiff_lp
      refine hsq_int.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    exact (setIntegral_le_integral hreal_int
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)).trans hh_int
  have h_le2 : (∫ t in (0 : ℝ)..1, (P.eval t - h t) ^ 2) ≤ η ^ 2 / 4 := by
    calc ∫ t in (0 : ℝ)..1, (P.eval t - h t) ^ 2
      _ ≤ ∫ _t in (0 : ℝ)..1, (η / 2) ^ 2 := by
          refine intervalIntegral.integral_mono_on zero_le_one hPh_int
            intervalIntegrable_const (fun t ht ↦ ?_)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hP t ht).le 2
      _ = η ^ 2 / 4 := by simp; ring
  have hpoint : ∀ t ∈ Icc (0 : ℝ) 1,
      (P.eval t - g t) ^ 2 ≤ 2 * (P.eval t - h t) ^ 2 + 2 * (g t - h t) ^ 2 := by
    intro t _
    have hsq := sq_nonneg ((P.eval t - h t) - (h t - g t))
    linarith [show ((P.eval t - h t) - (h t - g t)) ^ 2 + (P.eval t - g t) ^ 2 =
      2 * (P.eval t - h t) ^ 2 + 2 * (g t - h t) ^ 2 by ring]
  calc ∫ t in (0 : ℝ)..1, (P.eval t - g t) ^ 2
    _ ≤ ∫ t in (0 : ℝ)..1, (2 * (P.eval t - h t) ^ 2 + 2 * (g t - h t) ^ 2) :=
        intervalIntegral.integral_mono_on zero_le_one hP_sub_int
          ((hPh_int.const_mul 2).add (h_sub_int.const_mul 2)) hpoint
    _ = 2 * (∫ t in (0 : ℝ)..1, (P.eval t - h t) ^ 2) +
          2 * (∫ t in (0 : ℝ)..1, (g t - h t) ^ 2) := by
        rw [intervalIntegral.integral_add (hPh_int.const_mul 2) (h_sub_int.const_mul 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ 2 * (η ^ 2 / 4) + 2 * (η ^ 2 / 4) := by linarith
    _ = η ^ 2 := by ring

/-- Smooth polynomial density of $\mathrm{Diff}_+(I)$ in $\Phi$: every $\varphi \in \Phi$ can be
approximated uniformly on $[0, 1]$ and in square-root-derivative $L^2([0, 1])$ norm by smooth
orientation-preserving diffeomorphisms $\psi \in \mathrm{Diff}_+(I)$. -/
theorem exists_posDiffeo01_approx_admissibleReparam {φ : ℝ → ℝ}
    (hφ : IsAdmissibleReparam φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → ℝ, IsPosDiffeo01 ψ ∧
      (∀ t ∈ unitInterval01, |ψ t - φ t| ≤ ε) ∧
      (∫ t in (0 : ℝ)..1,
        (Real.sqrt (deriv ψ t) - Real.sqrt (max (deriv φ t) 0)) ^ 2) ≤ ε ^ 2 := by
  rcases isAdmissibleReparam_iff.mp hφ with ⟨hac, h0, h1, hnn⟩
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (max (deriv φ t) 0)
  have hg_meas : AEStronglyMeasurable g (volume.restrict unitInterval01) :=
    ((measurable_deriv φ).max measurable_const).sqrt.aestronglyMeasurable
  have hg_uIoc : AEStronglyMeasurable g (volume.restrict (uIoc 0 1)) :=
    hg_meas.mono_measure (Measure.restrict_mono uIoc_01_subset le_rfl)
  have hg_sq_ae : (fun t ↦ g t ^ 2) =ᵐ[volume.restrict unitInterval01] deriv φ := by
    filter_upwards [hnn] with t ht
    rw [show g t ^ 2 = max (deriv φ t) 0 from Real.sq_sqrt (le_max_right _ _), max_eq_left ht]
  have hd_int : Integrable (deriv φ) (volume.restrict unitInterval01) := by
    rw [unitInterval01_def, ← IntegrableOn]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      hac.intervalIntegrable_deriv
  have hg_sq_int : Integrable (fun t ↦ g t ^ 2) (volume.restrict unitInterval01) :=
    hd_int.congr hg_sq_ae.symm
  have hg_int_01 : IntervalIntegrable (fun t ↦ g t ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (unitInterval01_def ▸ hg_sq_int)
  have hg_norm : (∫ t in (0 : ℝ)..1, g t ^ 2) = 1 := by
    rw [intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_unitInterval01 hg_sq_ae),
      hφ.integral_deriv]
  let δ₂ : ℝ := min 1 (min (ε / 3) ε)
  have hδ₂_pos : 0 < δ₂ := by positivity
  let η : ℝ := min 1 (δ₂ / 8)
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := min_le_left _ _
  obtain ⟨P, hP⟩ := exists_polynomial_l2_approx hg_meas hg_sq_int hη_pos
  let R : ℝ[X] := P ^ 2 + Polynomial.C (η ^ 2)
  have hR_eval : ∀ s, R.eval s = P.eval s ^ 2 + η ^ 2 := fun s ↦ by simp [R, sq]
  have hR_pos : ∀ s, 0 < R.eval s := fun s ↦ by rw [hR_eval]; positivity
  have hP2_int : IntervalIntegrable (fun s ↦ P.eval s ^ 2) volume 0 1 :=
    (show Continuous (fun s ↦ P.eval s ^ 2) from P.continuous.pow 2).intervalIntegrable 0 1
  let Z : ℝ := polyAntideriv R 1
  have hZ_eq : Z = (∫ s in (0 : ℝ)..1, P.eval s ^ 2) + η ^ 2 := by
    change polyAntideriv R 1 = _
    rw [polyAntideriv_eq_integral]
    simp_rw [hR_eval]
    rw [intervalIntegral.integral_add hP2_int intervalIntegrable_const]
    simp
  have hZ_pos : 0 < Z := by
    have hnn_P : 0 ≤ ∫ s in (0 : ℝ)..1, P.eval s ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ ↦ sq_nonneg _)
    linarith [sq_pos_of_pos hη_pos]
  let ψ : ℝ → ℝ := fun t ↦ Z⁻¹ * polyAntideriv R t
  have hψ_deriv : ∀ t, HasDerivAt ψ (Z⁻¹ * R.eval t) t := fun t ↦
    (hasDerivAt_polyAntideriv R t).const_mul Z⁻¹
  have hψ_diffeo : IsPosDiffeo01 ψ := by
    refine isPosDiffeo01_iff.mpr
      ⟨(contDiff_const.mul (contDiff_polyAntideriv R)).contDiffOn.of_le le_top,
      by simp [ψ, polyAntideriv_zero], inv_mul_cancel₀ hZ_pos.ne', fun t ht ↦ ?_⟩
    rw [(hψ_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_unitInterval01 t ht)]
    exact mul_pos (inv_pos.mpr hZ_pos) (hR_pos t)
  have hPg_int : IntervalIntegrable (fun t ↦ (P.eval t - g t) ^ 2) volume 0 1 :=
    intervalIntegrable_sub_sq P.continuous.aestronglyMeasurable hg_uIoc hP2_int hg_int_01
  have hZ_close : |Z - 1| ≤ 4 * η := by
    have hdiff_int : IntervalIntegrable (fun s ↦ P.eval s ^ 2 - g s ^ 2) volume 0 1 :=
      hP2_int.sub hg_int_01
    have hdom_int : IntervalIntegrable
        (fun s ↦ (1 + η⁻¹) * (P.eval s - g s) ^ 2 + η * g s ^ 2) volume 0 1 :=
      (hPg_int.const_mul (1 + η⁻¹)).add (hg_int_01.const_mul η)
    have hpoint : ∀ s ∈ Icc (0 : ℝ) 1,
        |P.eval s ^ 2 - g s ^ 2| ≤ (1 + η⁻¹) * (P.eval s - g s) ^ 2 + η * g s ^ 2 := by
      intro s _
      have hid : P.eval s ^ 2 - g s ^ 2 = (P.eval s - g s) ^ 2 + 2 * g s * (P.eval s - g s) := by
        ring
      have ham := two_mul_abs_mul_le (a := g s) (b := P.eval s - g s) hη_pos
      have htri : |(P.eval s - g s) ^ 2 + 2 * g s * (P.eval s - g s)| ≤
          (P.eval s - g s) ^ 2 + 2 * |g s * (P.eval s - g s)| := by
        calc |(P.eval s - g s) ^ 2 + 2 * g s * (P.eval s - g s)|
          _ ≤ |(P.eval s - g s) ^ 2| + |2 * g s * (P.eval s - g s)| := abs_add_le _ _
          _ = (P.eval s - g s) ^ 2 + 2 * |g s * (P.eval s - g s)| := by
              rw [abs_of_nonneg (sq_nonneg _), mul_assoc, abs_mul, abs_of_pos zero_lt_two]
      rw [hid]
      linarith
    have hint_abs : |∫ s in (0 : ℝ)..1, (P.eval s ^ 2 - g s ^ 2)| ≤ η ^ 2 + 2 * η := by
      calc |∫ s in (0 : ℝ)..1, (P.eval s ^ 2 - g s ^ 2)|
        _ ≤ ∫ s in (0 : ℝ)..1, |P.eval s ^ 2 - g s ^ 2| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ s in (0 : ℝ)..1, ((1 + η⁻¹) * (P.eval s - g s) ^ 2 + η * g s ^ 2) :=
            intervalIntegral.integral_mono_on zero_le_one hdiff_int.abs hdom_int hpoint
        _ = (1 + η⁻¹) * (∫ s in (0 : ℝ)..1, (P.eval s - g s) ^ 2) +
              η * (∫ s in (0 : ℝ)..1, g s ^ 2) := by
            rw [intervalIntegral.integral_add (hPg_int.const_mul _) (hg_int_01.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ (1 + η⁻¹) * η ^ 2 + η * 1 := by gcongr; exact hg_norm.le
        _ = η ^ 2 + 2 * η := by field_simp; ring
    have hZ_sub : Z - 1 = (∫ s in (0 : ℝ)..1, (P.eval s ^ 2 - g s ^ 2)) + η ^ 2 := by
      rw [hZ_eq, intervalIntegral.integral_sub hP2_int hg_int_01, hg_norm]
      ring
    rw [hZ_sub]
    calc |(∫ s in (0 : ℝ)..1, (P.eval s ^ 2 - g s ^ 2)) + η ^ 2|
      _ ≤ |∫ s in (0 : ℝ)..1, (P.eval s ^ 2 - g s ^ 2)| + |η ^ 2| := abs_add_le _ _
      _ ≤ (η ^ 2 + 2 * η) + η ^ 2 := by rw [abs_of_nonneg (sq_nonneg η)]; linarith
      _ ≤ 4 * η := by nlinarith
  have hψ_deriv_eq : ∀ t, deriv ψ t = Z⁻¹ * R.eval t := fun t ↦ (hψ_deriv t).deriv
  have hψ_deriv_nn : ∀ s, 0 ≤ deriv ψ s := fun s ↦ by
    rw [hψ_deriv_eq]
    exact mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hR_pos s).le
  have hψ_sqrt_cont : Continuous (fun s ↦ Real.sqrt (deriv ψ s)) := by
    simp_rw [hψ_deriv_eq]
    exact (continuous_const.mul R.continuous).sqrt
  have hψ_sq_int : IntervalIntegrable (fun s ↦ (Real.sqrt (deriv ψ s)) ^ 2) volume 0 1 :=
    (show Continuous (fun s ↦ (Real.sqrt (deriv ψ s)) ^ 2) from
      hψ_sqrt_cont.pow 2).intervalIntegrable 0 1
  have hsub_sq_int : IntervalIntegrable
      (fun s ↦ (Real.sqrt (deriv ψ s) - g s) ^ 2) volume 0 1 :=
    intervalIntegrable_sub_sq hψ_sqrt_cont.aestronglyMeasurable hg_uIoc hψ_sq_int hg_int_01
  have hl2 : (∫ t in (0 : ℝ)..1, (Real.sqrt (deriv ψ t) - g t) ^ 2) ≤ δ₂ ^ 2 := by
    have hpoint : ∀ t ∈ Icc (0 : ℝ) 1,
        (Real.sqrt (deriv ψ t) - g t) ^ 2 ≤
          3 * (((Real.sqrt Z)⁻¹ - 1) ^ 2 * R.eval t + (P.eval t - g t) ^ 2 + η ^ 2) := by
      intro t _
      rw [hψ_deriv_eq, Real.sqrt_mul (inv_nonneg.mpr hZ_pos.le), Real.sqrt_inv]
      set A := ((Real.sqrt Z)⁻¹ - 1) * Real.sqrt (R.eval t)
      set B := Real.sqrt (R.eval t) - |P.eval t|
      set C := |P.eval t| - g t
      have hdecomp : (Real.sqrt Z)⁻¹ * Real.sqrt (R.eval t) - g t = A + B + C := by
        simp only [A, B, C]; ring
      have hABC : (A + B + C) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + C ^ 2) := by
        nlinarith [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (B - C)]
      have hA : A ^ 2 = ((Real.sqrt Z)⁻¹ - 1) ^ 2 * R.eval t := by
        simp only [A, mul_pow, Real.sq_sqrt (hR_pos t).le]
      have hB : B ^ 2 ≤ η ^ 2 := by
        have hb1 : |P.eval t| ≤ Real.sqrt (R.eval t) := by
          rw [← Real.sqrt_sq_eq_abs, hR_eval]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
        have hb2 : Real.sqrt (R.eval t) ≤ |P.eval t| + η := by
          rw [← Real.sqrt_sq (add_nonneg (abs_nonneg (P.eval t)) hη_pos.le), hR_eval]
          apply Real.sqrt_le_sqrt
          have : |P.eval t| ^ 2 = P.eval t ^ 2 := sq_abs _
          nlinarith [abs_nonneg (P.eval t)]
        have habs : |B| ≤ η := abs_le.mpr ⟨by simp [B]; linarith, by simp [B]; linarith⟩
        rw [← sq_abs B]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hC : C ^ 2 ≤ (P.eval t - g t) ^ 2 := by
        have hg_nn : 0 ≤ g t := Real.sqrt_nonneg _
        have habs : |C| ≤ |P.eval t - g t| := by
          simpa [C, abs_of_nonneg hg_nn] using abs_abs_sub_abs_le_abs_sub (P.eval t) (g t)
        rw [← sq_abs C, ← sq_abs (P.eval t - g t)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [hdecomp]
      linarith
    have hR_int : IntervalIntegrable (fun t ↦ R.eval t) volume 0 1 :=
      R.continuous.intervalIntegrable 0 1
    have hdom_int : IntervalIntegrable
        (fun t ↦ 3 * (((Real.sqrt Z)⁻¹ - 1) ^ 2 * R.eval t + (P.eval t - g t) ^ 2 + η ^ 2))
        volume 0 1 :=
      (((hR_int.const_mul _).add hPg_int).add intervalIntegrable_const).const_mul 3
    have hint_R : (∫ t in (0 : ℝ)..1, R.eval t) = Z :=
      (polyAntideriv_eq_integral R 1).symm
    have hZ_term : ((Real.sqrt Z)⁻¹ - 1) ^ 2 * Z ≤ 16 * η ^ 2 := by
      have hid : ((Real.sqrt Z)⁻¹ - 1) ^ 2 * Z = (1 - Real.sqrt Z) ^ 2 := by
        have hne : Real.sqrt Z ≠ 0 := (Real.sqrt_pos.mpr hZ_pos).ne'
        calc ((Real.sqrt Z)⁻¹ - 1) ^ 2 * Z
          _ = ((Real.sqrt Z)⁻¹ - 1) ^ 2 * (Real.sqrt Z) ^ 2 := by rw [Real.sq_sqrt hZ_pos.le]
          _ = (((Real.sqrt Z)⁻¹ - 1) * Real.sqrt Z) ^ 2 := (mul_pow _ _ 2).symm
          _ = ((Real.sqrt Z)⁻¹ * Real.sqrt Z - 1 * Real.sqrt Z) ^ 2 := by rw [sub_mul]
          _ = (1 - Real.sqrt Z) ^ 2 := by rw [inv_mul_cancel₀ hne, one_mul]
      have hle_z : |1 - Real.sqrt Z| ≤ |Z - 1| := by
        have hfac : |Z - 1| = |1 - Real.sqrt Z| * (1 + Real.sqrt Z) := by
          have hsq : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZ_pos.le
          have : Z - 1 = -(1 - Real.sqrt Z) * (1 + Real.sqrt Z) := by linarith
          have h1pos : 0 < 1 + Real.sqrt Z :=
            add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg Z)
          rw [this, abs_mul, abs_neg, abs_of_pos h1pos]
        nlinarith [Real.sqrt_nonneg Z, abs_nonneg (1 - Real.sqrt Z)]
      rw [hid, ← sq_abs]
      have hle4 : |1 - Real.sqrt Z| ≤ 4 * η := hle_z.trans hZ_close
      calc |1 - Real.sqrt Z| ^ 2 ≤ (4 * η) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle4 2
        _ = 16 * η ^ 2 := by ring
    have hη_bound : 54 * η ^ 2 ≤ δ₂ ^ 2 := by
      have hη8 : η ≤ δ₂ / 8 := min_le_right _ _
      have : η ^ 2 ≤ (δ₂ / 8) ^ 2 := pow_le_pow_left₀ hη_pos.le hη8 2
      nlinarith
    calc ∫ t in (0 : ℝ)..1, (Real.sqrt (deriv ψ t) - g t) ^ 2
      _ ≤ ∫ t in (0 : ℝ)..1,
            3 * (((Real.sqrt Z)⁻¹ - 1) ^ 2 * R.eval t + (P.eval t - g t) ^ 2 + η ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one hsub_sq_int hdom_int hpoint
      _ = 3 * (((Real.sqrt Z)⁻¹ - 1) ^ 2 * Z +
            (∫ t in (0 : ℝ)..1, (P.eval t - g t) ^ 2) + η ^ 2) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add ((hR_int.const_mul _).add hPg_int)
              intervalIntegrable_const,
            intervalIntegral.integral_add (hR_int.const_mul _) hPg_int,
            intervalIntegral.integral_const_mul, hint_R]
          simp
      _ ≤ 3 * (16 * η ^ 2 + η ^ 2 + η ^ 2) := by linarith
      _ = 54 * η ^ 2 := by ring
      _ ≤ δ₂ ^ 2 := hη_bound
  refine ⟨ψ, hψ_diffeo, ?_, hl2.trans (pow_le_pow_left₀ hδ₂_pos.le
    ((min_le_right _ _).trans (min_le_right _ _)) 2)⟩
  intro t ht
  have ht' := mem_unitInterval01_iff.mp ht
  have hsub : uIcc 0 t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht'.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right ht'.2
  have hψ_ac := (isAdmissibleReparam_iff.mp hψ_diffeo.isAdmissibleReparam).1
  have hψ_ftc := (hψ_ac.mono hsub).integral_deriv_eq_sub
  have hφ_ftc := (hac.mono hsub).integral_deriv_eq_sub
  have hψ0 : ψ 0 = 0 := (isPosDiffeo01_iff.mp hψ_diffeo).2.1
  rw [hψ0, sub_zero] at hψ_ftc
  rw [h0, sub_zero] at hφ_ftc
  have hψ_int := hψ_ac.intervalIntegrable_deriv
  have hφ_int := hac.intervalIntegrable_deriv
  have hdiff_eq : ψ t - φ t = ∫ s in (0 : ℝ)..t, (deriv ψ s - deriv φ s) := by
    rw [intervalIntegral.integral_sub (hψ_int.mono_set hsub) (hφ_int.mono_set hsub),
      hψ_ftc, hφ_ftc]
  have hcongr_ae : ∀ᵐ s, s ∈ uIoc (0 : ℝ) 1 →
      |deriv ψ s - deriv φ s| = |deriv ψ s - g s ^ 2| := by
    filter_upwards [ae_uIoc_of_ae_unitInterval01 hg_sq_ae] with s hs hmem
    rw [hs hmem]
  have hdom_l1 : IntervalIntegrable
      (fun s ↦ (1 + δ₂⁻¹) * (Real.sqrt (deriv ψ s) - g s) ^ 2 + δ₂ * g s ^ 2) volume 0 1 :=
    (hsub_sq_int.const_mul _).add (hg_int_01.const_mul _)
  have hpoint_l1 : ∀ s ∈ Icc (0 : ℝ) 1,
      |deriv ψ s - g s ^ 2| ≤
        (1 + δ₂⁻¹) * (Real.sqrt (deriv ψ s) - g s) ^ 2 + δ₂ * g s ^ 2 := by
    intro s _
    set a := Real.sqrt (deriv ψ s)
    set b := g s
    have ha_sq : a ^ 2 = deriv ψ s := Real.sq_sqrt (hψ_deriv_nn s)
    have hid : deriv ψ s - b ^ 2 = (a - b) ^ 2 + 2 * b * (a - b) := by
      rw [← ha_sq]; ring
    have ham := two_mul_abs_mul_le (a := b) (b := a - b) hδ₂_pos
    have htri : |(a - b) ^ 2 + 2 * b * (a - b)| ≤ (a - b) ^ 2 + 2 * |b * (a - b)| := by
      calc |(a - b) ^ 2 + 2 * b * (a - b)|
        _ ≤ |(a - b) ^ 2| + |2 * b * (a - b)| := abs_add_le _ _
        _ = (a - b) ^ 2 + 2 * |b * (a - b)| := by
            rw [abs_of_nonneg (sq_nonneg _), mul_assoc, abs_mul, abs_of_pos zero_lt_two]
    rw [hid]
    linarith
  have hl1_bound : (∫ s in (0 : ℝ)..1, |deriv ψ s - deriv φ s|) ≤ δ₂ ^ 2 + 2 * δ₂ := by
    rw [intervalIntegral.integral_congr_ae hcongr_ae]
    have habs_int : IntervalIntegrable (fun s ↦ |deriv ψ s - g s ^ 2|) volume 0 1 :=
      (hψ_int.sub hg_int_01).abs
    calc ∫ s in (0 : ℝ)..1, |deriv ψ s - g s ^ 2|
      _ ≤ ∫ s in (0 : ℝ)..1,
            ((1 + δ₂⁻¹) * (Real.sqrt (deriv ψ s) - g s) ^ 2 + δ₂ * g s ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one habs_int hdom_l1 hpoint_l1
      _ = (1 + δ₂⁻¹) * (∫ s in (0 : ℝ)..1, (Real.sqrt (deriv ψ s) - g s) ^ 2) +
            δ₂ * (∫ s in (0 : ℝ)..1, g s ^ 2) := by
          rw [intervalIntegral.integral_add (hsub_sq_int.const_mul _) (hg_int_01.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ (1 + δ₂⁻¹) * δ₂ ^ 2 + δ₂ * 1 := by gcongr; exact hg_norm.le
      _ = δ₂ ^ 2 + 2 * δ₂ := by field_simp; ring
  have hδ₂_le1 : δ₂ ≤ 1 := min_le_left _ _
  have hδ₂_le_eps3 : δ₂ ≤ ε / 3 := (min_le_right _ _).trans (min_le_left _ _)
  calc |ψ t - φ t|
    _ = |∫ s in (0 : ℝ)..t, (deriv ψ s - deriv φ s)| := by rw [hdiff_eq]
    _ ≤ ∫ s in (0 : ℝ)..t, |deriv ψ s - deriv φ s| :=
        intervalIntegral.abs_integral_le_integral_abs ht'.1
    _ ≤ ∫ s in (0 : ℝ)..1, |deriv ψ s - deriv φ s| :=
        intervalIntegral.integral_mono_interval le_rfl ht'.1 ht'.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (hψ_int.sub hφ_int).abs
    _ ≤ δ₂ ^ 2 + 2 * δ₂ := hl1_bound
    _ ≤ 3 * δ₂ := by nlinarith
    _ ≤ ε := by linarith

/-- Continuity of `srvObjective` with respect to smooth approximations in $\mathrm{Diff}_+(I)$:
for continuous $q_1, q_2$ on $[0, 1]$ and $\varphi_1, \varphi_2 \in \Phi$, there exist
$\psi_1, \psi_2 \in \mathrm{Diff}_+(I)$ achieving `srvObjective` arbitrarily close to
`srvObjective q₁ q₂ φ₁ φ₂`. -/
theorem exists_posDiffeo01_srvObjective_near {d : ℕ}
    {q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)} {φ₁ φ₂ : ℝ → ℝ}
    (hq₁ : ContinuousOn q₁ unitInterval01) (hq₂ : ContinuousOn q₂ unitInterval01)
    (hφ₁ : IsAdmissibleReparam φ₁) (hφ₂ : IsAdmissibleReparam φ₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ₁ ψ₂ : ℝ → ℝ, IsPosDiffeo01 ψ₁ ∧ IsPosDiffeo01 ψ₂ ∧
      |srvObjective q₁ q₂ ψ₁ ψ₂ - srvObjective q₁ q₂ φ₁ φ₂| < ε := by
  let K_sq : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK_cpt : IsCompact K_sq := isCompact_Icc.prod isCompact_Icc
  let F : ℝ × ℝ → ℝ := fun p ↦ ⟪q₁ p.1, q₂ p.2⟫_ℝ
  have hF_cont : ContinuousOn F K_sq :=
    (hq₁.comp continuousOn_fst (fun _ hp ↦ unitInterval01_def ▸ hp.1)).inner
      (hq₂.comp continuousOn_snd (fun _ hp ↦ unitInterval01_def ▸ hp.2))
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hF_cont
  have hM1 : 0 < max M 1 := by positivity
  have huc := Metric.uniformContinuousOn_iff.mp (hK_cpt.uniformContinuousOn_of_continuous hF_cont)
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := huc (ε / 4) (by positivity)
  let η : ℝ := min (min 1 (δ_u / 2)) (ε / (16 * max M 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨ψ₁, hψ₁, hunif₁, hl2_1⟩ := exists_posDiffeo01_approx_admissibleReparam hφ₁ hη_pos
  obtain ⟨ψ₂, hψ₂, hunif₂, hl2_2⟩ := exists_posDiffeo01_approx_admissibleReparam hφ₂ hη_pos
  refine ⟨ψ₁, ψ₂, hψ₁, hψ₂, ?_⟩
  have hψ₁_adm := hψ₁.isAdmissibleReparam
  have hψ₂_adm := hψ₂.isAdmissibleReparam
  let a₁ := fun t ↦ Real.sqrt (deriv ψ₁ t)
  let a₂ := fun t ↦ Real.sqrt (deriv ψ₂ t)
  let b₁ := fun t ↦ Real.sqrt (max (deriv φ₁ t) 0)
  let b₂ := fun t ↦ Real.sqrt (max (deriv φ₂ t) 0)
  have hF_close : ∀ t ∈ unitInterval01,
      |⟪q₁ (ψ₁ t), q₂ (ψ₂ t)⟫_ℝ - ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ| < ε / 4 := by
    intro t ht
    have hx : (ψ₁ t, ψ₂ t) ∈ K_sq :=
      ⟨unitInterval01_def ▸ hψ₁_adm.mapsTo ht, unitInterval01_def ▸ hψ₂_adm.mapsTo ht⟩
    have hy : (φ₁ t, φ₂ t) ∈ K_sq :=
      ⟨unitInterval01_def ▸ hφ₁.mapsTo ht, unitInterval01_def ▸ hφ₂.mapsTo ht⟩
    have hη_lt : η < δ_u := by
      have : η ≤ δ_u / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    have hdist : dist (ψ₁ t, ψ₂ t) (φ₁ t, φ₂ t) < δ_u := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact (max_le (hunif₁ t ht) (hunif₂ t ht)).trans_lt hη_lt
    simpa [F, Real.dist_eq] using hδ_u (ψ₁ t, ψ₂ t) hx (φ₁ t, φ₂ t) hy hdist
  have hF_bound : ∀ t ∈ unitInterval01, |⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ| ≤ max M 1 := by
    intro t ht
    have hy : (φ₁ t, φ₂ t) ∈ K_sq :=
      ⟨unitInterval01_def ▸ hφ₁.mapsTo ht, unitInterval01_def ▸ hφ₂.mapsTo ht⟩
    simpa [F, Real.norm_eq_abs] using (hM (φ₁ t, φ₂ t) hy).trans (le_max_left M 1)
  have hint_ψ := intervalIntegrable_srvObjective hq₁ hq₂ hψ₁_adm hψ₂_adm
  have hint_φ := intervalIntegrable_srvObjective hq₁ hq₂ hφ₁ hφ₂
  have hmid_int : IntervalIntegrable
      (fun t ↦ ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv ψ₁ t * deriv ψ₂ t)) volume 0 1 := by
    have hcont : ContinuousOn (fun t ↦ ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) (uIcc 0 1) := by
      rw [uIcc_01]
      exact (hq₁.comp hφ₁.continuousOn hφ₁.mapsTo).inner
        (hq₂.comp hφ₂.continuousOn hφ₂.mapsTo)
    have hd1 := (isAdmissibleReparam_iff.mp hψ₁_adm).1.intervalIntegrable_deriv
    have hd2 := (isAdmissibleReparam_iff.mp hψ₂_adm).1.intervalIntegrable_deriv
    have hdom := (hd1.add hd2).const_mul (max M 1)
    have hm1 : AEStronglyMeasurable (fun t ↦ ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ)
        (volume.restrict (uIoc 0 1)) :=
      (hcont.aestronglyMeasurable measurableSet_uIcc).mono_measure
        (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
    have hm2 : AEStronglyMeasurable (fun t ↦ Real.sqrt (deriv ψ₁ t * deriv ψ₂ t))
        (volume.restrict (uIoc 0 1)) :=
      ((measurable_deriv ψ₁).mul (measurable_deriv ψ₂)).sqrt.aestronglyMeasurable
    refine hdom.mono_fun' (hm1.mul hm2) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_uIoc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hψ₁_adm).2.2.2,
      ae_uIoc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hψ₂_adm).2.2.2] with t h1 h2 hmem
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) ≤ deriv ψ₁ t + deriv ψ₂ t := by
      rw [← Real.sqrt_sq (add_nonneg (h1 hmem) (h2 hmem))]
      exact Real.sqrt_le_sqrt (by nlinarith [h1 hmem, h2 hmem])
    exact mul_le_mul (hF_bound t (uIoc_01_subset hmem)) hsq (Real.sqrt_nonneg _) hM1.le
  have hterm1 : |∫ t in (0 : ℝ)..1,
      (⟪q₁ (ψ₁ t), q₂ (ψ₂ t)⟫_ℝ - ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) *
        Real.sqrt (deriv ψ₁ t * deriv ψ₂ t)| ≤ ε / 4 := by
    have hd1 := (isAdmissibleReparam_iff.mp hψ₁_adm).1.intervalIntegrable_deriv
    have hd2 := (isAdmissibleReparam_iff.mp hψ₂_adm).1.intervalIntegrable_deriv
    have hdiff := hint_ψ.sub hmid_int
    have heq_fn : (fun t ↦ (⟪q₁ (ψ₁ t), q₂ (ψ₂ t)⟫_ℝ - ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) *
        Real.sqrt (deriv ψ₁ t * deriv ψ₂ t)) =
        fun t ↦ ⟪q₁ (ψ₁ t), q₂ (ψ₂ t)⟫_ℝ * Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) -
          ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) := by
      ext t; ring
    rw [heq_fn]
    calc |∫ t in (0 : ℝ)..1, _|
      _ ≤ ∫ t in (0 : ℝ)..1, |⟪q₁ (ψ₁ t), q₂ (ψ₂ t)⟫_ℝ * Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) -
            ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv ψ₁ t * deriv ψ₂ t)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, (ε / 4) * ((deriv ψ₁ t + deriv ψ₂ t) / 2) := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one hdiff.abs
            (((hd1.add hd2).div_const 2).const_mul _) ?_
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [ae_Icc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hψ₁_adm).2.2.2,
            ae_Icc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hψ₂_adm).2.2.2]
            with t h1 h2 hmem
          rw [← sub_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          have ham : Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) ≤ (deriv ψ₁ t + deriv ψ₂ t) / 2 := by
            rw [← Real.sqrt_sq (div_nonneg (add_nonneg (h1 hmem) (h2 hmem)) zero_le_two)]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (deriv ψ₁ t - deriv ψ₂ t)])
          exact mul_le_mul (hF_close t (unitInterval01_def ▸ hmem)).le ham
            (Real.sqrt_nonneg _) (by positivity)
      _ = ε / 4 := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
            intervalIntegral.integral_add hd1 hd2, hψ₁_adm.integral_deriv,
            hψ₂_adm.integral_deriv]
          ring
  have hterm2 : |∫ t in (0 : ℝ)..1,
      ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ *
        (Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) - Real.sqrt (deriv φ₁ t * deriv φ₂ t))| <
      3 * ε / 4 := by
    have hd_ψ1 := (isAdmissibleReparam_iff.mp hψ₁_adm).1.intervalIntegrable_deriv
    have hd_ψ2 := (isAdmissibleReparam_iff.mp hψ₂_adm).1.intervalIntegrable_deriv
    have hd_φ1 := (isAdmissibleReparam_iff.mp hφ₁).1.intervalIntegrable_deriv
    have hd_φ2 := (isAdmissibleReparam_iff.mp hφ₂).1.intervalIntegrable_deriv
    have ha1_sq : IntervalIntegrable (fun t ↦ a₁ t ^ 2) volume 0 1 := by
      refine hd_ψ1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      filter_upwards [ae_uIoc_of_ae_unitInterval01
        (isAdmissibleReparam_iff.mp hψ₁_adm).2.2.2] with t ht hmem
      exact (Real.sq_sqrt (ht hmem)).symm
    have ha2_sq : IntervalIntegrable (fun t ↦ a₂ t ^ 2) volume 0 1 := by
      refine hd_ψ2.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      filter_upwards [ae_uIoc_of_ae_unitInterval01
        (isAdmissibleReparam_iff.mp hψ₂_adm).2.2.2] with t ht hmem
      exact (Real.sq_sqrt (ht hmem)).symm
    have hb1_sq : IntervalIntegrable (fun t ↦ b₁ t ^ 2) volume 0 1 := by
      refine hd_φ1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      filter_upwards [ae_uIoc_of_ae_unitInterval01
        (isAdmissibleReparam_iff.mp hφ₁).2.2.2] with t ht hmem
      simp only [b₁]
      rw [Real.sq_sqrt (le_max_right _ _), max_eq_left (ht hmem)]
    have hb2_sq : IntervalIntegrable (fun t ↦ b₂ t ^ 2) volume 0 1 := by
      refine hd_φ2.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      filter_upwards [ae_uIoc_of_ae_unitInterval01
        (isAdmissibleReparam_iff.mp hφ₂).2.2.2] with t ht hmem
      simp only [b₂]
      rw [Real.sq_sqrt (le_max_right _ _), max_eq_left (ht hmem)]
    have hint_diff1 : IntervalIntegrable (fun t ↦ (a₁ t - b₁ t) ^ 2) volume 0 1 :=
      intervalIntegrable_sub_sq (measurable_deriv ψ₁).sqrt.aestronglyMeasurable
        ((measurable_deriv φ₁).max measurable_const).sqrt.aestronglyMeasurable ha1_sq hb1_sq
    have hint_diff2 : IntervalIntegrable (fun t ↦ (a₂ t - b₂ t) ^ 2) volume 0 1 :=
      intervalIntegrable_sub_sq (measurable_deriv ψ₂).sqrt.aestronglyMeasurable
        ((measurable_deriv φ₂).max measurable_const).sqrt.aestronglyMeasurable ha2_sq hb2_sq
    have hdiff2 := hmid_int.sub hint_φ
    have heq_fn : (fun t ↦ ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ *
        (Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) - Real.sqrt (deriv φ₁ t * deriv φ₂ t))) =
        fun t ↦ ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) -
          ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv φ₁ t * deriv φ₂ t) := by
      ext t; ring
    have hdom_int : IntervalIntegrable
        (fun t ↦ max M 1 * ((η⁻¹ / 2) * (a₁ t - b₁ t) ^ 2 + (η / 2) * deriv ψ₁ t +
          (η⁻¹ / 2) * (a₂ t - b₂ t) ^ 2 + (η / 2) * deriv φ₂ t)) volume 0 1 :=
      ((((hint_diff1.const_mul _).add (hd_ψ1.const_mul _)).add
        (hint_diff2.const_mul _)).add (hd_φ2.const_mul _)).const_mul _
    rw [heq_fn]
    calc |∫ t in (0 : ℝ)..1, _|
      _ ≤ ∫ t in (0 : ℝ)..1,
            |⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) -
              ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv φ₁ t * deriv φ₂ t)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1,
            max M 1 * ((η⁻¹ / 2) * (a₁ t - b₁ t) ^ 2 + (η / 2) * deriv ψ₁ t +
              (η⁻¹ / 2) * (a₂ t - b₂ t) ^ 2 + (η / 2) * deriv φ₂ t) := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one hdiff2.abs hdom_int ?_
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [ae_Icc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hψ₁_adm).2.2.2,
            ae_Icc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hψ₂_adm).2.2.2,
            ae_Icc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hφ₁).2.2.2,
            ae_Icc_of_ae_unitInterval01 (isAdmissibleReparam_iff.mp hφ₂).2.2.2]
            with t hp1 hp2 hq1' hq2' hm
          rw [← mul_sub, abs_mul]
          have hsqrt1 : Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) = a₁ t * a₂ t :=
            Real.sqrt_mul (hp1 hm) _
          have hsqrt2 : Real.sqrt (deriv φ₁ t * deriv φ₂ t) = b₁ t * b₂ t := by
            rw [Real.sqrt_mul (hq1' hm)]
            simp [b₁, b₂, max_eq_left (hq1' hm), max_eq_left (hq2' hm)]
          rw [hsqrt1, hsqrt2]
          have hsplit : |a₁ t * a₂ t - b₁ t * b₂ t| ≤
              a₁ t * |a₂ t - b₂ t| + |a₁ t - b₁ t| * b₂ t := by
            have hid : a₁ t * a₂ t - b₁ t * b₂ t =
                a₁ t * (a₂ t - b₂ t) + (a₁ t - b₁ t) * b₂ t := by ring
            rw [hid]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (Real.sqrt_nonneg _)]
          have ham1 : a₁ t * |a₂ t - b₂ t| ≤
              (η / 2) * deriv ψ₁ t + (η⁻¹ / 2) * (a₂ t - b₂ t) ^ 2 := by
            have h := two_mul_abs_mul_le (a := a₁ t) (b := a₂ t - b₂ t) hη_pos
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              show a₁ t ^ 2 = deriv ψ₁ t from Real.sq_sqrt (hp1 hm)] at h
            linarith
          have ham2 : |a₁ t - b₁ t| * b₂ t ≤
              (η⁻¹ / 2) * (a₁ t - b₁ t) ^ 2 + (η / 2) * deriv φ₂ t := by
            have h := two_mul_abs_mul_le (a := b₂ t) (b := a₁ t - b₁ t) hη_pos
            have hb_sq : b₂ t ^ 2 = deriv φ₂ t := by
              simp only [b₂]
              rw [Real.sq_sqrt (le_max_right _ _), max_eq_left (hq2' hm)]
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hb_sq, mul_comm (b₂ t)] at h
            linarith
          exact mul_le_mul (hF_bound t (unitInterval01_def ▸ hm)) (by linarith)
            (abs_nonneg _) hM1.le
      _ ≤ max M 1 * (2 * η) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add
              (((hint_diff1.const_mul _).add (hd_ψ1.const_mul _)).add (hint_diff2.const_mul _))
              (hd_φ2.const_mul _),
            intervalIntegral.integral_add
              ((hint_diff1.const_mul _).add (hd_ψ1.const_mul _)) (hint_diff2.const_mul _),
            intervalIntegral.integral_add (hint_diff1.const_mul _) (hd_ψ1.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hψ₁_adm.integral_deriv, hφ₂.integral_deriv]
          have hsum_le : (η⁻¹ / 2) * (∫ x in (0 : ℝ)..1, (a₁ x - b₁ x) ^ 2) + (η / 2) * 1 +
              (η⁻¹ / 2) * (∫ x in (0 : ℝ)..1, (a₂ x - b₂ x) ^ 2) + (η / 2) * 1 ≤
              (η⁻¹ / 2) * η ^ 2 + (η / 2) * 1 + (η⁻¹ / 2) * η ^ 2 + (η / 2) * 1 := by
            gcongr
          have hring : (η⁻¹ / 2) * η ^ 2 + (η / 2) * 1 + (η⁻¹ / 2) * η ^ 2 + (η / 2) * 1 =
              2 * η := by field_simp; ring
          exact mul_le_mul_of_nonneg_left (hsum_le.trans_eq hring) hM1.le
      _ < 3 * ε / 4 := by
          have hη_bound : η ≤ ε / (16 * max M 1) := min_le_right _ _
          have : max M 1 * (2 * η) ≤ ε / 8 := by
            have := mul_le_mul_of_nonneg_left hη_bound (mul_nonneg hM1.le zero_le_two)
            calc max M 1 * (2 * η) = (max M 1 * 2) * η := by ring
              _ ≤ (max M 1 * 2) * (ε / (16 * max M 1)) := this
              _ = ε / 8 := by field_simp; ring
          linarith
  have hsplit_int : srvObjective q₁ q₂ ψ₁ ψ₂ - srvObjective q₁ q₂ φ₁ φ₂ =
      (∫ t in (0 : ℝ)..1,
        (⟪q₁ (ψ₁ t), q₂ (ψ₂ t)⟫_ℝ - ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) *
          Real.sqrt (deriv ψ₁ t * deriv ψ₂ t)) +
      (∫ t in (0 : ℝ)..1,
        ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ *
          (Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) - Real.sqrt (deriv φ₁ t * deriv φ₂ t))) := by
    rw [srvObjective_def, srvObjective_def]
    have h1 := intervalIntegral.integral_sub hint_ψ hmid_int
    have h2 := intervalIntegral.integral_sub hmid_int hint_φ
    have hc1 : (fun t ↦ (⟪q₁ (ψ₁ t), q₂ (ψ₂ t)⟫_ℝ - ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ) *
        Real.sqrt (deriv ψ₁ t * deriv ψ₂ t)) =
        fun t ↦ ⟪q₁ (ψ₁ t), q₂ (ψ₂ t)⟫_ℝ * Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) -
          ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) := by ext t; ring
    have hc2 : (fun t ↦ ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ *
        (Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) - Real.sqrt (deriv φ₁ t * deriv φ₂ t))) =
        fun t ↦ ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv ψ₁ t * deriv ψ₂ t) -
          ⟪q₁ (φ₁ t), q₂ (φ₂ t)⟫_ℝ * Real.sqrt (deriv φ₁ t * deriv φ₂ t) := by ext t; ring
    rw [hc1, hc2, h1, h2]
    ring
  rw [hsplit_int]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Equality of shape distance infima over $\mathrm{Diff}_+(I)^2$ and over the relaxed space
$\Phi^2$. -/
theorem shapeDistCurves_eq_sInf_admissibleReparam {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    shapeDistCurves c₁ c₂ =
      sInf {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ,
        IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧ r = srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂)} := by
  let S_diff := {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ,
    IsPosDiffeo01 φ₁ ∧ IsPosDiffeo01 φ₂ ∧ r = srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂)}
  let S_adm := {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ,
    IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧ r = srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂)}
  rw [shapeDistCurves_def]
  change sInf S_diff = sInf S_adm
  have hne_diff : S_diff.Nonempty := ⟨srvDist (c₁ ∘ id) (c₂ ∘ id), id, id,
    isPosDiffeo01_id, isPosDiffeo01_id, rfl⟩
  have hne_adm : S_adm.Nonempty := ⟨srvDist (c₁ ∘ id) (c₂ ∘ id), id, id,
    isAdmissibleReparam_id, isAdmissibleReparam_id, rfl⟩
  have hbdd_diff : BddBelow S_diff := ⟨0, by
    rintro _ ⟨_, _, _, _, rfl⟩; rw [srvDist_def]; exact Real.arccos_nonneg _⟩
  have hbdd_adm : BddBelow S_adm := ⟨0, by
    rintro _ ⟨_, _, _, _, rfl⟩; rw [srvDist_def]; exact Real.arccos_nonneg _⟩
  apply le_antisymm
  · refine le_csInf hne_adm ?_
    rintro _ ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hcont := Real.continuous_arccos.continuousAt (x := srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hnear⟩ := exists_posDiffeo01_srvObjective_near
      (continuousOn_srvt hc₁) (continuousOn_srvt hc₂) hφ₁ hφ₂ hδ_pos
    have hmem : srvDist (c₁ ∘ ψ₁) (c₂ ∘ ψ₂) ∈ S_diff := ⟨ψ₁, ψ₂, hψ₁, hψ₂, rfl⟩
    have hlt := hδ (by simpa [Real.dist_eq] using hnear)
    rw [Real.dist_eq, ← srvDist_comp_admissibleReparam hc₁ hc₂ hψ₁.isAdmissibleReparam
      hψ₂.isAdmissibleReparam, ← srvDist_comp_admissibleReparam hc₁ hc₂ hφ₁ hφ₂] at hlt
    exact (csInf_le hbdd_diff hmem).trans_lt (by linarith [(abs_lt.mp hlt).2])
  · exact csInf_le_csInf hbdd_adm hne_diff
      (by rintro _ ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
          exact ⟨φ₁, φ₂, hφ₁.isAdmissibleReparam, hφ₂.isAdmissibleReparam, rfl⟩)

/-- Reformulation of `shapeDistCurves` as $\arccos$ of the supremum of `srvObjective` over
$\Phi^2$. -/
theorem shapeDistCurves_eq_arccos_sSup_srvObjective {d : ℕ}
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc₁ : IsC1Immersion d c₁) (hc₂ : IsC1Immersion d c₂) :
    shapeDistCurves c₁ c₂ =
      Real.arccos (sSup {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ,
        IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧
          r = srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂}) := by
  rw [shapeDistCurves_eq_sInf_admissibleReparam hc₁ hc₂]
  let S_adm := {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ,
    IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧ r = srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂)}
  let J_set := {r : ℝ | ∃ φ₁ φ₂ : ℝ → ℝ,
    IsAdmissibleReparam φ₁ ∧ IsAdmissibleReparam φ₂ ∧
      r = srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂}
  change sInf S_adm = Real.arccos (sSup J_set)
  have hJ_ne : J_set.Nonempty := ⟨srvObjective (srvt c₁) (srvt c₂) id id, id, id,
    isAdmissibleReparam_id, isAdmissibleReparam_id, rfl⟩
  have hJ_bdd : BddAbove J_set := ⟨1, by
    rintro _ ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
    exact (abs_le.mp (abs_srvObjective_le_one (continuousOn_srvt hc₁) (continuousOn_srvt hc₂)
      (srvt_l2_norm_sq hc₁) (srvt_l2_norm_sq hc₂) hφ₁ hφ₂)).2⟩
  have hS_ne : S_adm.Nonempty := ⟨srvDist (c₁ ∘ id) (c₂ ∘ id), id, id,
    isAdmissibleReparam_id, isAdmissibleReparam_id, rfl⟩
  have hS_bdd : BddBelow S_adm := ⟨0, by
    rintro _ ⟨_, _, _, _, rfl⟩; rw [srvDist_def]; exact Real.arccos_nonneg _⟩
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hcont := Real.continuous_arccos.continuousAt (x := sSup J_set)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨r, ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩, hr_gt⟩ :=
      exists_lt_of_lt_csSup hJ_ne (sub_lt_self (sSup J_set) hδ_pos)
    have hr_le : srvObjective (srvt c₁) (srvt c₂) φ₁ φ₂ ≤ sSup J_set :=
      le_csSup hJ_bdd ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
    have hlt := hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hmem : srvDist (c₁ ∘ φ₁) (c₂ ∘ φ₂) ∈ S_adm := ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
    rw [Real.dist_eq, ← srvDist_comp_admissibleReparam hc₁ hc₂ hφ₁ hφ₂] at hlt
    exact (csInf_le hS_bdd hmem).trans_lt (by linarith [(abs_lt.mp hlt).2])
  · refine le_csInf hS_ne ?_
    rintro _ ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩
    rw [srvDist_comp_admissibleReparam hc₁ hc₂ hφ₁ hφ₂]
    exact Real.arccos_le_arccos (le_csSup hJ_bdd ⟨φ₁, φ₂, hφ₁, hφ₂, rfl⟩)

end Papers.arxiv_2103_16537
