module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Berman, Jacob Ginesin, Marco Pacini,
   Robin Walters, "On Uncertainty Calibration for Equivariant Functions", arXiv:2510.21691 (v4),
   https://arxiv.org/abs/2510.21691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2510_21691.EquivariantErrorBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Coarea.Real
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Coarea Pushforward Density and Lipschitz ECE Bounds

This module formalizes Section 4.3 of Edward Berman, Jacob Ginesin, Marco Pacini, and
Robin Walters, *On Uncertainty Calibration for Equivariant Functions* (`arXiv:2510.21691v4`),
under standard Lean axioms:

* The submersion coarea pushforward density formula (`eq:reparam_density`) expressing the
  pushforward confidence measure `(volume.withDensity q).map hP` via `(d - 1)`-dimensional
  Euclidean Hausdorff fiber integrals of `‖fderiv ℝ hP x‖⁻¹ * q x`, together with Lipschitz and
  anti-Lipschitz gradient bounds and the non-existence of anti-Lipschitz maps `ℝ^d → ℝ` for
  `d ≥ 2`.
* Sharp repaired coarea-gradient ECE upper bounds (`prop:bilipschitzbounds`) and a genuine
  1-dimensional bi-Lipschitz counterexample refuting the literal constant in `arXiv:2510.21691v1`.
  (The coarea and Lipschitz ECE lower bounds `prop:h_p_low` and `prop:lowest` of Section 4.5 are
  formalized in `Papers.«arxiv-2510.21691».LipschitzLowerBounds`.)

Note on bi-Lipschitz parameter order: `BiLipschitzWith K₁ K₂ f` in
`PaperLib.Topology.MetricSpace.BiLipschitz` means `AntilipschitzWith K₁ f ∧ LipschitzWith K₂ f`
(`K₁⁻¹ d(x, y) ≤ d(f x, f y) ≤ K₂ d(x, y)`), whereas Definition 2 of `arXiv:2510.21691v4` writes
`(K₁, K₂)`-bi-Lipschitz for `K₂⁻¹ d(x, y) ≤ d(f x, f y) ≤ K₁ d(x, y)`, which corresponds to
`BiLipschitzWith K₂ K₁ f`.

## Main declarations

* `Papers.«arxiv-2510.21691».coareaFiberDensity`,
  `Papers.«arxiv-2510.21691».integrable_coareaFiberDensity`,
  `Papers.«arxiv-2510.21691».map_withDensity_eq_withDensity_coareaFiberDensity`,
  `Papers.«arxiv-2510.21691».integral_coareaFiberDensity_mul`: submersion coarea pushforward
  density formula (`eq:reparam_density`).
* `Papers.«arxiv-2510.21691».norm_fderiv_le_of_lipschitzWith`,
  `Papers.«arxiv-2510.21691».inv_le_norm_fderiv_of_antilipschitzWith`,
  `Papers.«arxiv-2510.21691».not_biLipschitzWith_euclidean_to_real_of_two_le`: Lipschitz and
  anti-Lipschitz gradient bounds and `d ≥ 2` anti-Lipschitz obstruction.
* `Papers.«arxiv-2510.21691».ece_le_coarea_gradient_bounds`,
  `Papers.«arxiv-2510.21691».counterexample_prop_bilipschitzbounds`: sharp repaired Proposition 2
  (`prop:bilipschitzbounds`) and `1`-dimensional bi-Lipschitz counterexample.

## Source correspondence

* Section 4.3, `eq:reparam_density` (`main.tex:485-491`):
  `coareaFiberDensity`, `map_withDensity_eq_withDensity_coareaFiberDensity`,
  `integral_coareaFiberDensity_mul`.
* Section 4.3, Definition 2 & gradient remarks (`main.tex:495-506`):
  `norm_fderiv_le_of_lipschitzWith`, `inv_le_norm_fderiv_of_antilipschitzWith`,
  `not_antilipschitzWith_euclidean_to_real_of_two_le`,
  `not_biLipschitzWith_euclidean_to_real_of_two_le`.
* Section 4.3, Proposition 2 `prop:bilipschitzbounds` (`main.tex:508-534`):
  `ece_le_coarea_gradient_bounds`, `counterexample_prop_bilipschitzbounds`.
-/

public section

namespace Papers.arxiv_2510_21691

open MeasureTheory Measure Set Filter Function
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 4.3: Coarea pushforward density and gradient bounds (`eq:reparam_density`) -/

section CoareaDensity

/-- The coarea pushforward fiber density `r(p) = ∫_{hP⁻¹{p}} ‖∇ hP(x)‖⁻¹ q(x) dμHE[d - 1](x)`
associated to a density `q` and scalar confidence map `hP` on `ℝ^d`. -/
noncomputable def coareaFiberDensity (d : ℕ)
    (q hP : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) : ℝ :=
  ∫ x in hP ⁻¹' {p}, (‖fderiv ℝ hP x‖)⁻¹ * q x ∂Measure.euclideanHausdorffMeasure (d - 1)

/-- Definitional unfolding of `coareaFiberDensity`. -/
theorem coareaFiberDensity_def (d : ℕ) (q hP : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) :
    coareaFiberDensity d q hP p =
      ∫ x in hP ⁻¹' {p}, (‖fderiv ℝ hP x‖)⁻¹ * q x
        ∂Measure.euclideanHausdorffMeasure (d - 1) := by
  rfl

@[simp]
theorem coareaFiberDensity_apply (d : ℕ) (q hP : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) :
    coareaFiberDensity d q hP p =
      ∫ x in hP ⁻¹' {p}, (‖fderiv ℝ hP x‖)⁻¹ * q x
        ∂Measure.euclideanHausdorffMeasure (d - 1) := by
  rfl

/-- `coareaFiberDensity` is nonnegative whenever `q ≥ 0`. -/
theorem coareaFiberDensity_nonneg {d : ℕ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hP : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ) :
    0 ≤ coareaFiberDensity d q hP p :=
  integral_nonneg fun x ↦ mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hq x)

private theorem surjective_fderiv_of_ne_zero {d : ℕ} {hP : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : fderiv ℝ hP x ≠ 0) :
    Surjective (fderiv ℝ hP x) := by
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ hP x v ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (ContinuousLinearMap.ext fun w ↦ h w)
  intro r
  refine ⟨(r / fderiv ℝ hP x v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]

private theorem finrank_euclidean_sub_real (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - Module.finrank ℝ ℝ = d - 1 := by
  rw [finrank_euclideanSpace_fin, Module.finrank_self]

/-- Under a differentiable map `hP : ℝ^d → ℝ` with nowhere-vanishing derivative and an
integrable nonnegative density `q`, `coareaFiberDensity d q hP` is integrable with respect to
Lebesgue measure on `ℝ`. -/
theorem integrable_coareaFiberDensity {d : ℕ}
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q volume)
    (hhP : Differentiable ℝ hP) (hgrad : ∀ x, fderiv ℝ hP x ≠ 0) :
    Integrable (coareaFiberDensity d q hP) volume := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0 :=
    fun x ↦ Real.toNNReal ((‖fderiv ℝ hP x‖)⁻¹ * q x)
  have hg_meas : Measurable g :=
    ((measurable_fderiv ℝ hP).norm.inv.mul hq_meas).real_toNNReal
  have hg_coe : ∀ x, (g x : ℝ) = (‖fderiv ℝ hP x‖)⁻¹ * q x := fun x ↦
    Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hq_nn x))
  have hjac : (fun x ↦ (fderiv ℝ hP x).adjoint.normDet * (g x : ℝ)) = q := by
    ext x
    have hnx : ‖fderiv ℝ hP x‖ ≠ 0 := norm_ne_zero_iff.2 (hgrad x)
    rw [ContinuousLinearMap.normDet_adjoint_eq_norm, hg_coe x, ← mul_assoc,
      mul_inv_cancel₀ hnx, one_mul]
  have hint : IntegrableOn (fun x ↦ (fderiv ℝ hP x).adjoint.normDet * (g x : ℝ)) univ volume := by
    rw [hjac]
    exact integrableOn_univ.2 hq_int
  have houter := integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul
    MeasurableSet.univ.nullMeasurableSet (fun x _ ↦ hhP x)
    (fun x _ ↦ surjective_fderiv_of_ne_zero (hgrad x)) hg_meas hint
  rw [finrank_euclidean_sub_real] at houter
  refine houter.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp [hg_coe]

/-- Coarea preimage integration identity: for every measurable set `B ⊆ ℝ`,
`∫_{hP⁻¹(B)} q(x) dx = ∫_{p ∈ B} coareaFiberDensity d q hP p dp`. -/
theorem setIntegral_preimage_eq_setIntegral_coareaFiberDensity {d : ℕ}
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q volume)
    (hhP : Differentiable ℝ hP) (hgrad : ∀ x, fderiv ℝ hP x ≠ 0)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ x in hP ⁻¹' B, q x ∂volume = ∫ p in B, coareaFiberDensity d q hP p ∂volume := by
  have hhP_meas : Measurable hP := hhP.continuous.measurable
  let g : EuclideanSpace ℝ (Fin d) → ℝ≥0 :=
    fun x ↦ Real.toNNReal ((‖fderiv ℝ hP x‖)⁻¹ * q x * B.indicator (1 : ℝ → ℝ) (hP x))
  have hg_meas : Measurable g :=
    (((measurable_fderiv ℝ hP).norm.inv.mul hq_meas).mul
      ((measurable_const.indicator hB).comp hhP_meas)).real_toNNReal
  have hg_coe : ∀ x, (g x : ℝ) =
      (‖fderiv ℝ hP x‖)⁻¹ * q x * B.indicator (1 : ℝ → ℝ) (hP x) := fun x ↦
    Real.coe_toNNReal _ (mul_nonneg
      (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hq_nn x))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hjac : (fun x ↦ (fderiv ℝ hP x).adjoint.normDet * (g x : ℝ)) =
      (hP ⁻¹' B).indicator q := by
    ext x
    have hnx : ‖fderiv ℝ hP x‖ ≠ 0 := norm_ne_zero_iff.2 (hgrad x)
    rw [ContinuousLinearMap.normDet_adjoint_eq_norm, hg_coe x, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hnx, one_mul]
    by_cases hxB : hP x ∈ B <;> simp [Set.mem_preimage, hxB]
  have hint : IntegrableOn (fun x ↦ (fderiv ℝ hP x).adjoint.normDet * (g x : ℝ)) univ volume := by
    rw [hjac, integrableOn_univ]
    exact hq_int.indicator (hhP_meas hB)
  have hcoarea := integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber
    MeasurableSet.univ.nullMeasurableSet (fun x _ ↦ hhP x)
    (fun x _ ↦ surjective_fderiv_of_ne_zero (hgrad x)) hg_meas hint
  rw [finrank_euclidean_sub_real, restrict_univ, hjac,
    integral_indicator (hhP_meas hB)] at hcoarea
  rw [hcoarea, ← integral_indicator hB]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have hfib_meas : MeasurableSet (hP ⁻¹' {p}) := hhP_meas (measurableSet_singleton p)
  simp only [univ_inter]
  by_cases hpB : p ∈ B
  · rw [Set.indicator_of_mem hpB, coareaFiberDensity_def]
    refine setIntegral_congr_fun hfib_meas fun x hx ↦ ?_
    have hxp : hP x = p := hx
    simp [hg_coe, hxp, hpB]
  · rw [Set.indicator_of_notMem hpB]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hxp : hP x = p := hx
    simp [hg_coe, hxp, hpB]

/-- Pushing forward `volume.withDensity (ENNReal.ofReal ∘ q)` along a differentiable map
`hP : ℝ^d → ℝ` with nowhere-vanishing derivative yields
`volume.withDensity (ENNReal.ofReal ∘ coareaFiberDensity)`. -/
theorem map_withDensity_eq_withDensity_coareaFiberDensity {d : ℕ}
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q volume)
    (hhP : Differentiable ℝ hP) (hgrad : ∀ x, fderiv ℝ hP x ≠ 0) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (q x)).map hP =
      volume.withDensity fun p ↦ ENNReal.ofReal (coareaFiberDensity d q hP p) := by
  have hhP_meas : Measurable hP := hhP.continuous.measurable
  have hcf_int : Integrable (coareaFiberDensity d q hP) volume :=
    integrable_coareaFiberDensity hq_meas hq_nn hq_int hhP hgrad
  ext B hB
  rw [Measure.map_apply hhP_meas hB, withDensity_apply _ (hhP_meas hB), withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn
      (Filter.Eventually.of_forall fun x ↦ hq_nn x),
    ← ofReal_integral_eq_lintegral_ofReal hcf_int.integrableOn
      (Filter.Eventually.of_forall fun p ↦ coareaFiberDensity_nonneg hq_nn hP p),
    setIntegral_preimage_eq_setIntegral_coareaFiberDensity hq_meas hq_nn hq_int hhP hgrad hB]

/-- Coarea test-function integration formula: for every measurable test function `φ : ℝ → ℝ`,
`∫ p, coareaFiberDensity d q hP p * φ p = ∫ x, q x * φ (hP x)`. -/
theorem integral_coareaFiberDensity_mul {d : ℕ}
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q volume)
    (hhP : Differentiable ℝ hP) (hgrad : ∀ x, fderiv ℝ hP x ≠ 0)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ p, coareaFiberDensity d q hP p * φ p ∂volume = ∫ x, q x * φ (hP x) ∂volume := by
  have hcf_int : Integrable (coareaFiberDensity d q hP) volume :=
    integrable_coareaFiberDensity hq_meas hq_nn hq_int hhP hgrad
  have hmap := map_withDensity_eq_withDensity_coareaFiberDensity hq_meas hq_nn hq_int hhP hgrad
  have hlhs :
      ∫ p, φ p ∂volume.withDensity (fun p ↦ ENNReal.ofReal (coareaFiberDensity d q hP p)) =
      ∫ p, coareaFiberDensity d q hP p * φ p ∂volume := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hcf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (coareaFiberDensity_nonneg hq_nn hP p), smul_eq_mul]
  have hrhs : ∫ x, φ (hP x) ∂volume.withDensity (fun x ↦ ENNReal.ofReal (q x)) =
      ∫ x, q x * φ (hP x) ∂volume := by
    rw [integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hq_nn x), smul_eq_mul]
  rw [← hlhs, ← hmap, integral_map hhP.continuous.aemeasurable hφ.aestronglyMeasurable, hrhs]

/-- Upper Lipschitz gradient bound: if `LipschitzWith K₁ hP`, then `‖fderiv ℝ hP x‖ ≤ K₁` at every
point `x`. -/
theorem norm_fderiv_le_of_lipschitzWith {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K₁ : ℝ≥0} {hP : E → F} (hlip : LipschitzWith K₁ hP) (x : E) :
    ‖fderiv ℝ hP x‖ ≤ K₁ :=
  norm_fderiv_le_of_lipschitz ℝ hlip

/-- Lower anti-Lipschitz gradient bound: on any nontrivial real normed space `E` (such as
`EuclideanSpace ℝ (Fin 1)`), if `AntilipschitzWith K₂ hP` with `0 < K₂` and `hP` is differentiable
at `x`, then `(K₂ : ℝ)⁻¹ ≤ ‖fderiv ℝ hP x‖` and `(‖fderiv ℝ hP x‖)⁻¹ ≤ K₂`. -/
theorem inv_le_norm_fderiv_of_antilipschitzWith {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K₂ : ℝ≥0} (hK₂ : 0 < K₂) {hP : E → F} (hanti : AntilipschitzWith K₂ hP)
    {x : E} (hd : DifferentiableAt ℝ hP x) :
    (K₂ : ℝ)⁻¹ ≤ ‖fderiv ℝ hP x‖ ∧ (‖fderiv ℝ hP x‖)⁻¹ ≤ K₂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hK₂_pos : 0 < (K₂ : ℝ) := NNReal.coe_pos.2 hK₂
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd0 : HasFDerivAt hP (fderiv ℝ hP x) (x + (0 : ℝ) • v) := by
    simpa using hd.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ hP (x + t • v)) (fderiv ℝ hP x v) 0 :=
    hd0.comp_hasDerivAt 0 hline
  have hslope_raw : Tendsto (fun t : ℝ ↦ t⁻¹ • (hP (x + t • v) - hP x))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (fderiv ℝ hP x v)) := by
    simpa [zero_add, zero_smul, add_zero] using hasDerivAt_iff_tendsto_slope_zero.1 hcomp
  have hslope := hslope_raw.norm.const_mul (K₂ : ℝ)
  have hlow : ∀ᶠ t : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      ‖v‖ ≤ (K₂ : ℝ) * ‖t⁻¹ • (hP (x + t • v) - hP x)‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_abs : 0 < |t| := abs_pos.2 ht
    have hdist : dist (x + t • v) x ≤ (K₂ : ℝ) * dist (hP (x + t • v)) (hP x) :=
      hanti.le_mul_dist (x + t • v) x
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, dist_eq_norm] at hdist
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    calc ‖v‖ = |t|⁻¹ * (|t| * ‖v‖) := by rw [inv_mul_cancel_left₀ ht_abs.ne']
      _ ≤ |t|⁻¹ * ((K₂ : ℝ) * ‖hP (x + t • v) - hP x‖) :=
        mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 ht_abs.le)
      _ = (K₂ : ℝ) * (|t|⁻¹ * ‖hP (x + t • v) - hP x‖) := by ring
  have hv_le : ‖v‖ ≤ (K₂ : ℝ) * ‖fderiv ℝ hP x v‖ := ge_of_tendsto hslope hlow
  have hv_le' : 1 * ‖v‖ ≤ ((K₂ : ℝ) * ‖fderiv ℝ hP x‖) * ‖v‖ := by
    rw [one_mul, mul_assoc]
    exact hv_le.trans
      (mul_le_mul_of_nonneg_left ((fderiv ℝ hP x).le_opNorm v) hK₂_pos.le)
  have h1 : 1 ≤ (K₂ : ℝ) * ‖fderiv ℝ hP x‖ := le_of_mul_le_mul_right hv_le' hv_pos
  have hlo : (K₂ : ℝ)⁻¹ ≤ ‖fderiv ℝ hP x‖ := by
    rwa [inv_le_iff_one_le_mul₀' hK₂_pos]
  have hfd_pos : 0 < ‖fderiv ℝ hP x‖ := (inv_pos.2 hK₂_pos).trans_le hlo
  refine ⟨hlo, ?_⟩
  rwa [inv_le_iff_one_le_mul₀' hfd_pos, mul_comm]

/-- In dimensions `d ≥ 2`, no map `hP : EuclideanSpace ℝ (Fin d) → ℝ` (even discontinuous) can be
`AntilipschitzWith K₂`, because its inverse on `range hP` would be Lipschitz from a subset of `ℝ`
onto `ℝ^d`, forcing `volume (univ : Set (ℝ^d)) = 0`. Consequently, in dimensions `d ≥ 2`, the
pointwise gradient lower bound `(K₂ : ℝ)⁻¹ ≤ ‖fderiv ℝ hP x‖` is the non-vacuous formulation of a
uniform lower gradient hypothesis on `hP`. -/
theorem not_antilipschitzWith_euclidean_to_real_of_two_le {d : ℕ} (hd : 2 ≤ d)
    (K₂ : ℝ≥0) (hP : EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ AntilipschitzWith K₂ hP := by
  intro hanti
  have hinj : Injective hP := hanti.injective
  let g : ℝ → EuclideanSpace ℝ (Fin d) := Function.invFun hP
  have hleft : LeftInverse g hP := Function.leftInverse_invFun hinj
  have hglip : LipschitzOnWith K₂ g (range hP) := by
    intro a ha b hb
    rcases ha with ⟨x, rfl⟩
    rcases hb with ⟨y, rfl⟩
    rw [hleft x, hleft y]
    exact hanti x y
  let s : ℕ → Set ℝ := fun n ↦ range hP ∩ Metric.closedBall 0 n
  have hs_zero : ∀ n : ℕ, Measure.euclideanHausdorffMeasure d (g '' s n) = 0 := by
    intro n
    have hsub : s n ⊆ Set.Icc (-(n : ℝ)) n := by
      intro r hr
      simpa [Real.closedBall_eq_Icc, zero_sub, zero_add] using hr.2
    have h1_lt_top : Measure.euclideanHausdorffMeasure 1 (s n) < ∞ := by
      have hvol : (Measure.euclideanHausdorffMeasure 1 : Measure ℝ) = volume := by
        simpa [Module.finrank_self] using
          (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
      rw [hvol]
      exact (measure_mono hsub).trans_lt (by simp [Real.volume_Icc])
    have hd_zero : Measure.euclideanHausdorffMeasure d (s n) = 0 := by
      rcases Measure.euclideanHausdorffMeasure_zero_or_top (by omega : 1 < d) (s n) with h0 | htop
      · exact h0
      · exact absurd htop h1_lt_top.ne
    have himg := (hglip.mono (s := s n) inter_subset_left).euclideanHausdorffMeasure_image_le d
    rw [hd_zero, mul_zero, nonpos_iff_eq_zero] at himg
    exact himg
  have hcover : (univ : Set (EuclideanSpace ℝ (Fin d))) = ⋃ n : ℕ, g '' s n := by
    ext x
    simp only [mem_univ, mem_iUnion, mem_image, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖hP x‖
    refine ⟨n, hP x, ⟨⟨x, rfl⟩, ?_⟩, hleft x⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  have huniv_zero : (volume : Measure (EuclideanSpace ℝ (Fin d))) univ = 0 := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d, hcover]
    exact measure_iUnion_null hs_zero
  have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) :=
     Metric.measure_ball_pos volume 0 zero_lt_one
  exact absurd (measure_mono (subset_univ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    |>.trans_eq huniv_zero) (not_le.2 hpos)

/-- No map `hP : EuclideanSpace ℝ (Fin d) → ℝ` is `BiLipschitzWith K₂ K₁` when `2 ≤ d`. -/
theorem not_biLipschitzWith_euclidean_to_real_of_two_le {d : ℕ} (hd : 2 ≤ d)
    (K₂ K₁ : ℝ≥0) (hP : EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ BiLipschitzWith K₂ K₁ hP :=
  fun hbi ↦ not_antilipschitzWith_euclidean_to_real_of_two_le hd K₂ hP hbi.antilipschitzWith

end CoareaDensity

/-! ### Coarea-gradient ECE upper bounds and 1D bi-Lipschitz counterexample -/

section BiLipschitzUpperBounds

private theorem setIntegral_Icc_linear {a b c m : ℝ} (hab : a ≤ b) :
    ∫ p in Set.Icc a b, (c + m * p) ∂volume = c * (b - a) + m * (b ^ 2 - a ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ := fun p ↦ c * p + m * (p ^ 2 / 2)
  have hderiv : ∀ p ∈ Set.uIcc a b, HasDerivAt F (c + m * p) p := by
    intro p _
    have h1 : HasDerivAt (fun t : ℝ ↦ c * t) c p := by
      simpa using (hasDerivAt_id p).const_mul c
    have h2 : HasDerivAt (fun t : ℝ ↦ m * (t ^ 2 / 2)) (m * p) p := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p) p := by
        simpa [ pow_one ] using hasDerivAt_pow 2 p
      convert (hsq.div_const 2).const_mul m using 1
      ring
    exact h1.add h2
  have hint : IntervalIntegrable (fun p : ℝ ↦ c + m * p) volume a b :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private theorem setIntegral_Icc_zero_one_abs_half_sub :
    ∫ p in Set.Icc (0 : ℝ) 1, |1 / 2 - p| ∂volume = 1 / 4 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (fun p : ℝ ↦ |1 / 2 - p|) :=
    (continuous_const.sub continuous_id).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have h1 : (∫ p in (0 : ℝ)..(1 / 2), |1 / 2 - p|) =
      ∫ p in Set.Icc (0 : ℝ) (1 / 2), (1 / 2 + (-1 : ℝ) * p) ∂volume := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hp
    rw [abs_of_nonneg (by linarith [hp.2])]
    ring
  have h2 : (∫ p in (1 / 2 : ℝ)..1, |1 / 2 - p|) =
      ∫ p in Set.Icc (1 / 2 : ℝ) 1, (-1 / 2 + (1 : ℝ) * p) ∂volume := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hp
    rw [abs_of_nonpos (by linarith [hp.1])]
    ring
  rw [h1, h2, setIntegral_Icc_linear (by norm_num), setIntegral_Icc_linear (by norm_num)]
  norm_num

private theorem ae_integrableOn_fiber_pair {d : ℕ}
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q volume)
    (hhP : Differentiable ℝ hP) (hgrad : ∀ x, fderiv ℝ hP x ≠ 0)
    {K₁ : ℝ} (hgrad_hi : ∀ x, ‖fderiv ℝ hP x‖ ≤ K₁) :
    ∀ᵐ p ∂volume,
      IntegrableOn q (hP ⁻¹' {p}) (Measure.euclideanHausdorffMeasure (d - 1)) ∧
      IntegrableOn (fun x ↦ (‖fderiv ℝ hP x‖)⁻¹ * q x) (hP ⁻¹' {p})
        (Measure.euclideanHausdorffMeasure (d - 1)) := by
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun x ↦ Real.toNNReal (q x)
  have hg₁_meas : Measurable g₁ := hq_meas.real_toNNReal
  have hg₁_coe : ∀ x, (g₁ x : ℝ) = q x := fun x ↦ Real.coe_toNNReal _ (hq_nn x)
  have hint₁ :
      IntegrableOn (fun x ↦ (fderiv ℝ hP x).adjoint.normDet * (g₁ x : ℝ)) univ volume := by
    rw [integrableOn_univ]
    refine (hq_int.const_mul K₁).mono'
      (((measurable_fderiv ℝ hP).norm.mul hq_meas).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [Pi.mul_apply]
          rw [ContinuousLinearMap.normDet_adjoint_eq_norm, hg₁_coe x]))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [ContinuousLinearMap.normDet_adjoint_eq_norm, hg₁_coe x,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hq_nn x))]
    exact mul_le_mul_of_nonneg_right (hgrad_hi x) (hq_nn x)
  have hfib₁ := ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul
    MeasurableSet.univ.nullMeasurableSet (fun x _ ↦ hhP x)
    (fun x _ ↦ surjective_fderiv_of_ne_zero (hgrad x)) hg₁_meas hint₁
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ≥0 :=
    fun x ↦ Real.toNNReal ((‖fderiv ℝ hP x‖)⁻¹ * q x)
  have hg₂_meas : Measurable g₂ :=
    ((measurable_fderiv ℝ hP).norm.inv.mul hq_meas).real_toNNReal
  have hg₂_coe : ∀ x, (g₂ x : ℝ) = (‖fderiv ℝ hP x‖)⁻¹ * q x := fun x ↦
    Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hq_nn x))
  have hint₂ :
      IntegrableOn (fun x ↦ (fderiv ℝ hP x).adjoint.normDet * (g₂ x : ℝ)) univ volume := by
    have hjac : (fun x ↦ (fderiv ℝ hP x).adjoint.normDet * (g₂ x : ℝ)) = q := by
      ext x
      have hnx : ‖fderiv ℝ hP x‖ ≠ 0 := norm_ne_zero_iff.2 (hgrad x)
      rw [ContinuousLinearMap.normDet_adjoint_eq_norm, hg₂_coe x, ← mul_assoc,
        mul_inv_cancel₀ hnx, one_mul]
    rw [hjac, integrableOn_univ]
    exact hq_int
  have hfib₂ := ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul
    MeasurableSet.univ.nullMeasurableSet (fun x _ ↦ hhP x)
    (fun x _ ↦ surjective_fderiv_of_ne_zero (hgrad x)) hg₂_meas hint₂
  rw [finrank_euclidean_sub_real] at hfib₁ hfib₂
  filter_upwards [hfib₁, hfib₂] with p hp₁ hp₂
  simp only [univ_inter] at hp₁ hp₂
  have hm_sing : MeasurableSet (hP ⁻¹' {p}) :=
    hhP.continuous.measurable (measurableSet_singleton p)
  exact ⟨hp₁.congr_fun (fun x _ ↦ hg₁_coe x) hm_sing,
    hp₂.congr_fun (fun x _ ↦ hg₂_coe x) hm_sing⟩

/-- Lower bound on `coareaFiberDensity` from an upper bound `‖fderiv ℝ hP x‖ ≤ K₁` (`0 < K₁`) and
a lower bound `q_min ≤ ∫_{hP⁻¹{p}} q dμHE[d - 1]`. -/
theorem ae_coareaFiberDensity_ge_of_fderiv_le {d : ℕ}
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q volume)
    (hhP : Differentiable ℝ hP) (hgrad : ∀ x, fderiv ℝ hP x ≠ 0)
    {K₁ q_min : ℝ} (hK₁ : 0 < K₁) (hgrad_hi : ∀ x, ‖fderiv ℝ hP x‖ ≤ K₁)
    {s : Set ℝ}
    (hq_lo : ∀ᵐ p ∂volume, p ∈ s →
      q_min ≤ ∫ x in hP ⁻¹' {p}, q x ∂Measure.euclideanHausdorffMeasure (d - 1)) :
    ∀ᵐ p ∂volume, p ∈ s → q_min / K₁ ≤ coareaFiberDensity d q hP p := by
  filter_upwards [ae_integrableOn_fiber_pair hq_meas hq_nn hq_int hhP hgrad hgrad_hi, hq_lo] with
    p ⟨hp₁, hp₂⟩ hp_lo hps
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d), K₁⁻¹ * q x ≤ (‖fderiv ℝ hP x‖)⁻¹ * q x := fun x ↦ by
    have hnx : 0 < ‖fderiv ℝ hP x‖ := norm_pos_iff.2 (hgrad x)
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hK₁ hnx).2 (hgrad_hi x)) (hq_nn x)
  have hint_le : ∫ x in hP ⁻¹' {p}, K₁⁻¹ * q x ∂Measure.euclideanHausdorffMeasure (d - 1) ≤
      coareaFiberDensity d q hP p := by
    rw [coareaFiberDensity_def]
    exact integral_mono (hp₁.const_mul K₁⁻¹) hp₂ hpt
  rw [integral_const_mul] at hint_le
  calc q_min / K₁ = K₁⁻¹ * q_min := by rw [div_eq_inv_mul]
    _ ≤ K₁⁻¹ * ∫ x in hP ⁻¹' {p}, q x ∂Measure.euclideanHausdorffMeasure (d - 1) :=
      mul_le_mul_of_nonneg_left (hp_lo hps) (inv_nonneg.2 hK₁.le)
    _ ≤ coareaFiberDensity d q hP p := hint_le

/-- Upper bound on `coareaFiberDensity` from `K₂⁻¹ ≤ ‖fderiv ℝ hP x‖ ≤ K₁` and a fiber Hausdorff
integral bound `∫_{hP⁻¹{p}} q dμHE[d - 1] ≤ M`. -/
theorem ae_coareaFiberDensity_le_of_fderiv_bounds {d : ℕ}
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q volume)
    (hhP : Differentiable ℝ hP)
    {K₁ K₂ M : ℝ} (hK₂ : 0 < K₂)
    (hgrad_lo : ∀ x, K₂⁻¹ ≤ ‖fderiv ℝ hP x‖) (hgrad_hi : ∀ x, ‖fderiv ℝ hP x‖ ≤ K₁)
    {s : Set ℝ}
    (hM : ∀ᵐ p ∂volume, p ∈ s →
      ∫ x in hP ⁻¹' {p}, q x ∂Measure.euclideanHausdorffMeasure (d - 1) ≤ M) :
    ∀ᵐ p ∂volume, p ∈ s → coareaFiberDensity d q hP p ≤ K₂ * M := by
  have hgrad : ∀ x, fderiv ℝ hP x ≠ 0 := fun x ↦
    norm_pos_iff.1 ((inv_pos.2 hK₂).trans_le (hgrad_lo x))
  filter_upwards [ae_integrableOn_fiber_pair hq_meas hq_nn hq_int hhP hgrad hgrad_hi, hM] with
    p ⟨hp₁, hp₂⟩ hpM hps
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d), (‖fderiv ℝ hP x‖)⁻¹ * q x ≤ K₂ * q x := fun x ↦ by
    have hnx : 0 < ‖fderiv ℝ hP x‖ := (inv_pos.2 hK₂).trans_le (hgrad_lo x)
    have hinv : (‖fderiv ℝ hP x‖)⁻¹ ≤ K₂ := by
      rw [inv_le_iff_one_le_mul₀' hnx]
      exact (inv_le_iff_one_le_mul₀' hK₂).1 (hgrad_lo x) |>.trans_eq (mul_comm _ _)
    exact mul_le_mul_of_nonneg_right hinv (hq_nn x)
  have hint_le : coareaFiberDensity d q hP p ≤
      ∫ x in hP ⁻¹' {p}, K₂ * q x ∂Measure.euclideanHausdorffMeasure (d - 1) := by
    rw [coareaFiberDensity_def]
    exact integral_mono hp₂ (hp₁.const_mul K₂) hpt
  rw [integral_const_mul] at hint_le
  exact hint_le.trans (mul_le_mul_of_nonneg_left (hpM hps) hK₂.le)

/-- **Coarea-Gradient ECE Upper Bounds**: Let `hP : ℝ^d → ℝ` (`1 ≤ d`) be differentiable with
`K₂⁻¹ ≤ ‖fderiv ℝ hP x‖ ≤ K₁` (`0 < K₁`, `0 < K₂`), let `μP` be the coarea pushforward probability
measure supported on `Icc 0 1`, suppose the `(d - 1)`-Hausdorff fiber mass is at most `M` a.e. on
`Icc 0 1`, and on `P₂ = {p ∈ Icc 0 1 | 1 / 2 ≤ Acc_p(h)}` suppose the fiber mass is at least
`q_diam ≥ 0` and `Acc_p(h) ≤ 1 - k_fib` (`k_fib ≥ 0`). Then:
1. `coareaFiberDensity d q hP p ≤ K₂ * M` a.e. on `Icc 0 1`,
2. `q_diam / K₁ ≤ coareaFiberDensity d q hP p` a.e. on `P₂` (using `K₁⁻¹` rather than `K₂`),
3. `ece μP κ f h ≤ 1 / 2 + K₂ * M / 4` (unconstrained bound),
4. `ece μP κ f h ≤ 1 / 2 + K₂ * M / 4 - k_fib * (q_diam / K₁) * volume.real P₂`
   (tightened bound). -/
theorem ece_le_coarea_gradient_bounds {d : ℕ} {Y : Type*}
    {q hP : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x) (hq_int : Integrable q volume)
    (hhP : Differentiable ℝ hP)
    {K₁ K₂ M q_diam k_fib : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hq_diam : 0 ≤ q_diam) (hk_fib : 0 ≤ k_fib)
    (hgrad_lo : ∀ x, K₂⁻¹ ≤ ‖fderiv ℝ hP x‖) (hgrad_hi : ∀ x, ‖fderiv ℝ hP x‖ ≤ K₁)
    {μP : Measure ℝ}
    (hμP : μP = volume.withDensity fun p ↦ ENNReal.ofReal (coareaFiberDensity d q hP p))
    [IsProbabilityMeasure μP] (hsupp : μP (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {κ : ℝ → Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → Y} {h : EuclideanSpace ℝ (Fin d) → Y × ℝ}
    (hacc_meas : Measurable (fiberAcc κ f (Prod.fst ∘ h)))
    (hM : ∀ᵐ p ∂volume, p ∈ Set.Icc (0 : ℝ) 1 →
      ∫ x in hP ⁻¹' {p}, q x ∂Measure.euclideanHausdorffMeasure (d - 1) ≤ M)
    (hdiam : ∀ᵐ p ∂volume,
      p ∈ {p ∈ Set.Icc (0 : ℝ) 1 | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p} →
        q_diam ≤ ∫ x in hP ⁻¹' {p}, q x ∂Measure.euclideanHausdorffMeasure (d - 1))
    (hk : ∀ᵐ p ∂volume,
      p ∈ {p ∈ Set.Icc (0 : ℝ) 1 | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p} →
        fiberAcc κ f (Prod.fst ∘ h) p ≤ 1 - k_fib) :
    let P₂ := {p ∈ Set.Icc (0 : ℝ) 1 | 1 / 2 ≤ fiberAcc κ f (Prod.fst ∘ h) p}
    (∀ᵐ p ∂volume, p ∈ Set.Icc (0 : ℝ) 1 → coareaFiberDensity d q hP p ≤ K₂ * M) ∧
    (∀ᵐ p ∂volume, p ∈ P₂ → q_diam / K₁ ≤ coareaFiberDensity d q hP p) ∧
    ece μP κ f h ≤ 1 / 2 + K₂ * M / 4 ∧
    ece μP κ f h ≤ 1 / 2 + K₂ * M / 4 - k_fib * (q_diam / K₁) * volume.real P₂ := by
  intro P₂
  have hgrad : ∀ x, fderiv ℝ hP x ≠ 0 := fun x ↦
    norm_pos_iff.1 ((inv_pos.2 hK₂).trans_le (hgrad_lo x))
  have hcf_int : Integrable (coareaFiberDensity d q hP) volume :=
    integrable_coareaFiberDensity hq_meas hq_nn hq_int hhP hgrad
  have hcf_hi : ∀ᵐ p ∂volume, p ∈ Set.Icc (0 : ℝ) 1 → coareaFiberDensity d q hP p ≤ K₂ * M :=
    ae_coareaFiberDensity_le_of_fderiv_bounds hq_meas hq_nn hq_int hhP hK₂ hgrad_lo hgrad_hi hM
  have hcf_lo : ∀ᵐ p ∂volume, p ∈ P₂ → q_diam / K₁ ≤ coareaFiberDensity d q hP p :=
    ae_coareaFiberDensity_ge_of_fderiv_le hq_meas hq_nn hq_int hhP hgrad hK₁ hgrad_hi hdiam
  have hP₂_meas : MeasurableSet P₂ :=
    isClosed_Icc.measurableSet.inter (measurableSet_Ici.preimage hacc_meas)
  have hac_μP : μP ≪ volume := by
    rw [hμP]
    exact withDensity_absolutelyContinuous volume _
  have hk_μP : ∀ᵐ p ∂μP, p ∈ P₂ → fiberAcc κ f (Prod.fst ∘ h) p ≤ 1 - k_fib := hac_μP.ae_le hk
  have hmem_Icc : ∀ᵐ p ∂μP, p ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.2 hsupp
  have hpt_ae : ∀ᵐ p ∂μP,
      |fiberAcc κ f (Prod.fst ∘ h) p - p| ≤
        (1 / 2 + |1 / 2 - p|) - P₂.indicator (fun _ ↦ k_fib) p := by
    filter_upwards [hmem_Icc, hk_μP] with p hpIcc hpk
    set a := fiberAcc κ f (Prod.fst ∘ h) p
    have ha_nn : 0 ≤ a := by
      rw [show a = fiberAcc κ f (Prod.fst ∘ h) p from rfl, fiberAcc_def]
      exact accCls_nonneg (κ p) f (Prod.fst ∘ h)
    have htri : |a - p| ≤ |a - 1 / 2| + |1 / 2 - p| := by
      have : a - p = (a - 1 / 2) + (1 / 2 - p) := by ring
      rw [this]
      exact abs_add_le _ _
    by_cases ha_half : 1 / 2 ≤ a
    · have hpP₂ : p ∈ P₂ := ⟨hpIcc, ha_half⟩
      have ha_hi : a ≤ 1 - k_fib := hpk hpP₂
      have habs : |a - 1 / 2| = a - 1 / 2 := abs_of_nonneg (by linarith)
      rw [Set.indicator_of_mem hpP₂]
      rw [habs] at htri
      linarith
    · have hpP₂ : p ∉ P₂ := fun hm ↦ ha_half hm.2
      have habs : |a - 1 / 2| = -(a - 1 / 2) := abs_of_neg (by linarith)
      rw [Set.indicator_of_notMem hpP₂]
      rw [habs] at htri
      linarith
  have hint_half : Integrable (fun p : ℝ ↦ |1 / 2 - p|) μP := by
    refine Integrable.of_mem_Icc 0 1 ((continuous_const.sub continuous_id).abs.aemeasurable) ?_
    filter_upwards [hmem_Icc] with p hp
    exact ⟨abs_nonneg _, abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩⟩
  have hint_ind : Integrable (P₂.indicator fun _ : ℝ ↦ k_fib) μP :=
    (integrable_const k_fib).indicator hP₂_meas
  have hint_rhs : Integrable
      (fun p : ℝ ↦ (1 / 2 + |1 / 2 - p|) - P₂.indicator (fun _ ↦ k_fib) p) μP :=
    ((integrable_const (1 / 2 : ℝ)).add hint_half).sub hint_ind
  have hint_lhs : Integrable (fun p : ℝ ↦ |fiberAcc κ f (Prod.fst ∘ h) p - p|) μP := by
    refine (((integrable_const (1 / 2 : ℝ)).add hint_half).add
      ((integrable_const |k_fib|))).mono'
      (continuous_abs.measurable.comp (hacc_meas.sub measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hpt_ae] with p hp
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hind_le : -P₂.indicator (fun _ ↦ k_fib) p ≤ |k_fib| := by
      by_cases hpP₂ : p ∈ P₂ <;> simp [hpP₂, neg_le_abs]
    dsimp only [Pi.add_apply]
    linarith
  have hece_step : ece μP κ f h ≤
      1 / 2 + ∫ p, |1 / 2 - p| ∂μP - k_fib * μP.real P₂ := by
    rw [ece_def]
    calc ∫ p, |fiberAcc κ f (Prod.fst ∘ h) p - p| ∂μP
        ≤ ∫ p, ((1 / 2 + |1 / 2 - p|) - P₂.indicator (fun _ ↦ k_fib) p) ∂μP :=
          integral_mono_ae hint_lhs hint_rhs hpt_ae
      _ = ∫ p, (1 / 2 + |1 / 2 - p|) ∂μP - ∫ p, P₂.indicator (fun _ ↦ k_fib) p ∂μP :=
          integral_sub ((integrable_const (1 / 2 : ℝ)).add hint_half) hint_ind
      _ = (∫ _ : ℝ, (1 / 2 : ℝ) ∂μP + ∫ p, |1 / 2 - p| ∂μP) -
            ∫ p, P₂.indicator (fun _ ↦ k_fib) p ∂μP := by
          rw [integral_add (integrable_const _) hint_half]
      _ = 1 / 2 + ∫ p, |1 / 2 - p| ∂μP - k_fib * μP.real P₂ := by
          rw [integral_const, probReal_univ, one_smul, integral_indicator_const _ hP₂_meas,
            smul_eq_mul, mul_comm]
  have hmid_le : ∫ p, |1 / 2 - p| ∂μP ≤ K₂ * M / 4 := by
    have hres : μP.restrict (Set.Icc (0 : ℝ) 1) = μP :=
      Measure.restrict_eq_self_of_ae_mem hmem_Icc
    rw [← hres, ← integral_indicator isClosed_Icc.measurableSet, hμP,
      integral_withDensity_eq_integral_toReal_smul₀
        hcf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : ∫ p : ℝ,
        (ENNReal.ofReal (coareaFiberDensity d q hP p)).toReal •
          (Set.Icc (0 : ℝ) 1).indicator (fun t ↦ |1 / 2 - t|) p ∂volume =
        ∫ p in Set.Icc (0 : ℝ) 1, coareaFiberDensity d q hP p * |1 / 2 - p| ∂volume := by
      rw [← integral_indicator isClosed_Icc.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (coareaFiberDensity_nonneg hq_nn hP p), smul_eq_mul]
      by_cases hp : p ∈ Set.Icc (0 : ℝ) 1 <;> simp [hp]
    rw [hcongr]
    have hi_lhs : IntegrableOn
        (fun p ↦ coareaFiberDensity d q hP p * |1 / 2 - p|) (Set.Icc (0 : ℝ) 1) volume := by
      refine hcf_int.integrableOn.mono'
        (hcf_int.integrableOn.aestronglyMeasurable.mul
          (continuous_const.sub continuous_id).abs.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with p hp
      rw [Real.norm_of_nonneg (mul_nonneg (coareaFiberDensity_nonneg hq_nn hP p) (abs_nonneg _))]
      have habs : |1 / 2 - p| ≤ 1 := abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩
      calc coareaFiberDensity d q hP p * |1 / 2 - p|
          ≤ coareaFiberDensity d q hP p * 1 :=
            mul_le_mul_of_nonneg_left habs (coareaFiberDensity_nonneg hq_nn hP p)
        _ = coareaFiberDensity d q hP p := mul_one _
    have hi_rhs :
        IntegrableOn (fun p : ℝ ↦ K₂ * M * |1 / 2 - p|) (Set.Icc (0 : ℝ) 1) volume :=
      (continuous_const.mul
        (continuous_const.sub continuous_id).abs).continuousOn.integrableOn_Icc
    calc ∫ p in Set.Icc (0 : ℝ) 1, coareaFiberDensity d q hP p * |1 / 2 - p| ∂volume
        ≤ ∫ p in Set.Icc (0 : ℝ) 1, K₂ * M * |1 / 2 - p| ∂volume := by
          refine integral_mono_ae hi_lhs hi_rhs ?_
          filter_upwards [(ae_restrict_iff' isClosed_Icc.measurableSet).2 hcf_hi] with p hp
          exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
      _ = K₂ * M * ∫ p in Set.Icc (0 : ℝ) 1, |1 / 2 - p| ∂volume := integral_const_mul _ _
      _ = K₂ * M / 4 := by
          rw [setIntegral_Icc_zero_one_abs_half_sub]
          ring
  have hP₂_ge : (q_diam / K₁) * volume.real P₂ ≤ μP.real P₂ := by
    have hP₂_sub : P₂ ⊆ Set.Icc (0 : ℝ) 1 := fun _ hp ↦ hp.1
    have hP₂_fin : volume P₂ < ∞ :=
      (measure_mono hP₂_sub).trans_lt (by simp [Real.volume_Icc])
    have hμP_eq : μP.real P₂ = ∫ p in P₂, coareaFiberDensity d q hP p ∂volume := by
      rw [Measure.real, hμP, withDensity_apply _ hP₂_meas,
        ← ofReal_integral_eq_lintegral_ofReal hcf_int.integrableOn
          (Filter.Eventually.of_forall fun p ↦ coareaFiberDensity_nonneg hq_nn hP p),
        ENNReal.toReal_ofReal
          (integral_nonneg fun p ↦ coareaFiberDensity_nonneg hq_nn hP p)]
    rw [hμP_eq]
    have hi_const : IntegrableOn (fun _ : ℝ ↦ q_diam / K₁) P₂ volume := by
      rw [IntegrableOn]
      let _ : Fact (volume P₂ < ∞) := ⟨hP₂_fin⟩
      exact integrable_const _
    calc (q_diam / K₁) * volume.real P₂
        = ∫ _ in P₂, (q_diam / K₁) ∂volume := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ p in P₂, coareaFiberDensity d q hP p ∂volume :=
          integral_mono_ae hi_const hcf_int.integrableOn
            ((ae_restrict_iff' hP₂_meas).2 hcf_lo)
  have htight : ece μP κ f h ≤
      1 / 2 + K₂ * M / 4 - k_fib * (q_diam / K₁) * volume.real P₂ := by
    have hmul : k_fib * ((q_diam / K₁) * volume.real P₂) ≤ k_fib * μP.real P₂ :=
      mul_le_mul_of_nonneg_left hP₂_ge hk_fib
    linarith
  have hunconstr : ece μP κ f h ≤ 1 / 2 + K₂ * M / 4 := by
    have hsub_nn : 0 ≤ k_fib * (q_diam / K₁) * volume.real P₂ :=
      mul_nonneg (mul_nonneg hk_fib (div_nonneg hq_diam hK₁.le)) measureReal_nonneg
    linarith
  exact ⟨hcf_hi, hcf_lo, hunconstr, htight⟩

/-- **One-Dimensional Bi-Lipschitz Counterexample to Unadjusted Anti-Lipschitz ECE Bound**: On
`X = EuclideanSpace ℝ (Fin 1)` under the trivial symmetry group `G = (⊥ : Subgroup ℝˣ)`, there
exist a differentiable, nowhere-critical bi-Lipschitz confidence map `hP(x) = 2 x₀`
(`BiLipschitzWith 2⁻¹ 2 hP`), a probability density `q` (`∫ q = 1`), a `G`-invariant classifier
`h : X → Bool × ℝ`, and an exact `IsFiberwiseDisintegration` conditional kernel `κ` such that
`majorityOrbitDissent = 0`, `P₂ = ∅`, and `ece = 19 / 20 > 5 / 8 = 1 / 2 + (1 / 2) / 4`. -/
theorem counterexample_prop_bilipschitzbounds :
    ∃ (q hP : EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → Bool)
      (h : EuclideanSpace ℝ (Fin 1) → Bool × ℝ)
      (κ : ProbabilityTheory.Kernel ℝ (EuclideanSpace ℝ (Fin 1))),
      let μX : Measure (EuclideanSpace ℝ (Fin 1)) :=
        volume.withDensity fun x ↦ ENNReal.ofReal (q x)
      let μP : Measure ℝ := μX.map hP
      let P₂ : Set ℝ :=
        {p ∈ Set.Icc (0 : ℝ) 1 | 1 / 2 ≤ fiberAcc (fun p ↦ κ p) f (Prod.fst ∘ h) p}
      Differentiable ℝ hP ∧
      (∀ x, fderiv ℝ hP x ≠ 0) ∧
      BiLipschitzWith (2⁻¹ : ℝ≥0) 2 hP ∧
      Measurable q ∧ (∀ x, 0 ≤ q x) ∧ ∫ x, q x ∂volume = 1 ∧
      IsInvariant (⊥ : Subgroup ℝˣ) h ∧ Prod.snd ∘ h = hP ∧
      IsProbabilityMeasure μP ∧ μP (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      IsFiberwiseDisintegration hP μX (Set.Icc (9 / 10 : ℝ) 1)ᶜ κ ∧
      (∀ x, majorityOrbitDissent
        (orbitMeasure Measure.count (fun _ (_ : (⊥ : Subgroup ℝˣ)) ↦ 1)) q f x = 0) ∧
      P₂ = ∅ ∧
      ece μP (fun p ↦ κ p) f h = 19 / 20 ∧
      (1 / 2 + (1 / 2 : ℝ) / 4 : ℝ) < ece μP (fun p ↦ κ p) f h := by
  classical
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (2 : ℝ) • EuclideanSpace.proj 0
  let hP : EuclideanSpace ℝ (Fin 1) → ℝ := L
  let Sx : Set ℝ := Set.Icc (9 / 20 : ℝ) (1 / 2)
  let Sp : Set ℝ := Set.Icc (9 / 10 : ℝ) 1
  let q : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ Sx.indicator (fun _ ↦ (20 : ℝ)) (x 0)
  let f : EuclideanSpace ℝ (Fin 1) → Bool := fun _ ↦ false
  let h : EuclideanSpace ℝ (Fin 1) → Bool × ℝ := fun x ↦ (true, hP x)
  let sec : ℝ → EuclideanSpace ℝ (Fin 1) := fun p ↦ (p / 2) • EuclideanSpace.single 0 1
  have hsec_meas : Measurable sec :=
    ((continuous_id.div_const 2).smul continuous_const).measurable
  let κ : ProbabilityTheory.Kernel ℝ (EuclideanSpace ℝ (Fin 1)) :=
    ProbabilityTheory.Kernel.piecewise (s := Sp) isClosed_Icc.measurableSet
      (ProbabilityTheory.Kernel.deterministic sec hsec_meas) 0
  refine ⟨q, hP, f, h, κ, ?_⟩
  intro μX μP P₂
  have hL_apply : ∀ z : EuclideanSpace ℝ (Fin 1), hP z = 2 * z 0 := fun _ ↦ rfl
  have hmp1 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 1))
  have hmp1_emb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding
  have hhP_diff : Differentiable ℝ hP := L.differentiable
  have hhP_grad : ∀ x, fderiv ℝ hP x ≠ 0 := by
    intro x hzero
    have h2 : L (EuclideanSpace.single 0 1) = 2 := by
      simp [L]
    have h0 : L (EuclideanSpace.single 0 1) = 0 := by
      rw [← L.fderiv (x := x), hzero]
      rfl
    linarith
  have hhP_bilip : BiLipschitzWith (2⁻¹ : ℝ≥0) 2 hP := by
    rw [biLipschitzWith_iff_dist]
    intro x y
    have hnorm : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z ↦ by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    have hdxy : dist x y = |x 0 - y 0| := by
      rw [dist_eq_norm, hnorm]
      rfl
    have hdhP : dist (hP x) (hP y) = 2 * |x 0 - y 0| := by
      rw [hL_apply, hL_apply, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hdxy, hdhP]
    push_cast
    constructor <;> linarith [abs_nonneg (x 0 - y 0)]
  have hq_meas : Measurable q :=
    (measurable_const.indicator isClosed_Icc.measurableSet).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).measurable
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
  have hq_one : ∫ x, q x ∂volume = 1 := by
    have h1 := hmp1.integral_comp hmp1_emb (Sx.indicator fun _ ↦ (20 : ℝ))
    dsimp only at h1
    rw [show q = fun x : EuclideanSpace ℝ (Fin 1) ↦
      Sx.indicator (fun _ ↦ (20 : ℝ)) (x 0) from rfl, h1,
      integral_indicator isClosed_Icc.measurableSet, setIntegral_const, Real.volume_real_Icc]
    norm_num [Sx]
  have hh_inv : IsInvariant (⊥ : Subgroup ℝˣ) h := by
    rw [isInvariant_iff]
    intro g x
    have hg1 : g = 1 := Subsingleton.elim g 1
    rw [hg1, one_smul]
  have hμP_eq : μP = volume.withDensity (Sp.indicator fun _ ↦ (10 : ℝ≥0∞)) := by
    change μX.map hP = _
    ext B hB
    rw [Measure.map_apply hhP_diff.continuous.measurable hB,
      withDensity_apply _ (hhP_diff.continuous.measurable hB),
      withDensity_apply _ hB, ← lintegral_indicator hB,
      ← lintegral_indicator (hhP_diff.continuous.measurable hB)]
    have hlhs : ∫⁻ x : EuclideanSpace ℝ (Fin 1),
        (hP ⁻¹' B).indicator (fun z ↦ ENNReal.ofReal (q z)) x ∂volume =
        ∫⁻ t : ℝ, (B.indicator 1 (2 * t)) *
          Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) t ∂volume := by
      rw [← hmp1.lintegral_comp_emb hmp1_emb
        (fun t : ℝ ↦ B.indicator 1 (2 * t) * Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) t)]
      refine lintegral_congr fun x ↦ ?_
      have hx_pre : x ∈ hP ⁻¹' B ↔ 2 * x 0 ∈ B := Iff.rfl
      by_cases hxB : 2 * x 0 ∈ B <;> by_cases hxS : x 0 ∈ Sx
      · rw [indicator_of_mem (hx_pre.2 hxB), indicator_of_mem hxB]
        simp [q, hxS, ENNReal.ofReal_ofNat]
      · rw [indicator_of_mem (hx_pre.2 hxB), indicator_of_mem hxB]
        simp [q, hxS]
      · rw [indicator_of_notMem (mt hx_pre.1 hxB), indicator_of_notMem hxB, zero_mul]
      · rw [indicator_of_notMem (mt hx_pre.1 hxB), indicator_of_notMem hxB, zero_mul]
    rw [hlhs]
    have hmul2 : ∫⁻ t : ℝ, B.indicator 1 (2 * t) *
        Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) t ∂volume =
        ∫⁻ p : ℝ, B.indicator 1 p * Sp.indicator (fun _ ↦ (20 : ℝ≥0∞)) p
          ∂volume.map (fun t : ℝ ↦ 2 * t) := by
      rw [lintegral_map (f := fun p ↦ B.indicator 1 p * Sp.indicator (fun _ ↦ (20 : ℝ≥0∞)) p)
        (g := fun t : ℝ ↦ 2 * t)
        ((measurable_const.indicator hB).mul
          (measurable_const.indicator isClosed_Icc.measurableSet))
        (measurable_const.mul measurable_id)]
      refine lintegral_congr fun t ↦ ?_
      have hmem : 2 * t ∈ Sp ↔ t ∈ Sx := by
        simp only [Sp, Sx, mem_Icc]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      by_cases htS : t ∈ Sx
      · have h2t : 2 * t ∈ Sp := hmem.2 htS
        simp [htS, h2t]
      · have h2t : 2 * t ∉ Sp := fun hm ↦ htS (hmem.1 hm)
        simp [htS, h2t]
    rw [hmul2, Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0), lintegral_smul_measure,
      smul_eq_mul, ← lintegral_const_mul _
        (f := fun a ↦ B.indicator 1 a * Sp.indicator (fun _ ↦ (20 : ℝ≥0∞)) a)
        ((measurable_const.indicator hB).mul
          (measurable_const.indicator isClosed_Icc.measurableSet))]
    refine lintegral_congr fun p ↦ ?_
    have habs : ENNReal.ofReal |(2 : ℝ)⁻¹| = (2 : ℝ≥0∞)⁻¹ := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    rw [habs]
    have h20 : (2 : ℝ≥0∞)⁻¹ * 20 = 10 := by
      rw [show (20 : ℝ≥0∞) = 2 * 10 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    by_cases hpB : p ∈ B <;> by_cases hpS : p ∈ Sp <;> simp [hpB, hpS, h20]
  have hμP_prob : IsProbabilityMeasure μP := by
    refine ⟨?_⟩
    rw [hμP_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator isClosed_Icc.measurableSet, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc]
    have hsub : (1 : ℝ) - 9 / 10 = (10 : ℝ)⁻¹ := by norm_num
    rw [hsub, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hμP_supp : μP (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [hμP_eq, withDensity_apply _ isClosed_Icc.measurableSet.compl,
      ← lintegral_indicator isClosed_Icc.measurableSet.compl]
    refine lintegral_eq_zero_iff
      ((measurable_const.indicator isClosed_Icc.measurableSet).indicator
        isClosed_Icc.measurableSet.compl) |>.2 (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Icc (0 : ℝ) 1
    · rw [indicator_of_notMem (not_not.2 hp)]
      rfl
    · have hpS : p ∉ Sp := by
        rintro ⟨h1, h2⟩
        exact hp ⟨by linarith, h2⟩
      rw [indicator_of_mem hp, indicator_of_notMem hpS]
      rfl
  have hκ_on : ∀ p ∈ Sp, κ p = Measure.dirac (sec p) := fun p hp ↦ by
    simp [κ, ProbabilityTheory.Kernel.piecewise_apply, hp,
      ProbabilityTheory.Kernel.deterministic_apply]
  have hκ_off : ∀ p ∈ Spᶜ, κ p = 0 := fun p hp ↦ by
    have hp' : p ∉ Sp := hp
    simp [κ, ProbabilityTheory.Kernel.piecewise_apply, hp']
  let embed1 : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun u ↦ u • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hdisint : IsFiberwiseDisintegration hP μX Spᶜ κ := by
    rw [isFiberwiseDisintegration_iff]
    refine ⟨isClosed_Icc.measurableSet.compl, ?_, hκ_off, ?_, ?_⟩
    · change μP Spᶜ = 0
      rw [hμP_eq, withDensity_apply _ isClosed_Icc.measurableSet.compl,
        ← lintegral_indicator isClosed_Icc.measurableSet.compl]
      refine lintegral_eq_zero_iff
        ((measurable_const.indicator isClosed_Icc.measurableSet).indicator
          isClosed_Icc.measurableSet.compl) |>.2 (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hpS : p ∈ Sp
      · rw [indicator_of_notMem (not_not.2 hpS)]
        rfl
      · rw [indicator_of_mem hpS, indicator_of_notMem hpS]
        rfl
    · intro p hp
      have hpS : p ∈ Sp := not_not.1 hp
      rw [hκ_on p hpS]
      refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
      rw [Measure.dirac_apply' _ (hhP_diff.continuous.measurable
        (measurableSet_singleton p)).compl]
      have hhit : hP (sec p) = p := by
        dsimp only [hP, L, sec]
        simp
      simp [hhit]
    · intro B hB
      change ∫⁻ p, κ p B ∂μP = μX B
      have hsec_pre : ∫⁻ p, κ p B ∂μP =
          ∫⁻ p, (sec ⁻¹' B).indicator 1 p * Sp.indicator (fun _ ↦ (10 : ℝ≥0∞)) p ∂volume := by
        rw [hμP_eq, lintegral_withDensity_eq_lintegral_mul _
          (measurable_const.indicator isClosed_Icc.measurableSet) (κ.measurable_coe hB)]
        refine lintegral_congr fun p ↦ ?_
        dsimp only [Pi.mul_apply]
        by_cases hpS : p ∈ Sp
        · rw [hκ_on p hpS, Measure.dirac_apply' _ hB, indicator_of_mem hpS, mul_comm]
          rfl
        · rw [hκ_off p hpS]
          simp [hpS]
      rw [hsec_pre]
      have hμXB : μX B = ∫⁻ t : ℝ, (embed1 ⁻¹' B).indicator 1 t *
          Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) t ∂volume := by
        dsimp only [μX]
        rw [withDensity_apply _ hB, ← lintegral_indicator hB,
          ← hmp1.lintegral_comp_emb hmp1_emb
            (fun t : ℝ ↦ (embed1 ⁻¹' B).indicator 1 t *
              Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) t)]
        refine lintegral_congr fun x ↦ ?_
        have hxe : embed1 (x 0) = x := by
          ext i
          fin_cases i
          simp [embed1]
        have hx_pre : x ∈ B ↔ x 0 ∈ embed1 ⁻¹' B := by
          simp [mem_preimage, hxe]
        by_cases hxB : x ∈ B <;> by_cases hxS : x 0 ∈ Sx
        · rw [indicator_of_mem hxB, indicator_of_mem (hx_pre.1 hxB)]
          simp [q, hxS, ENNReal.ofReal_ofNat]
        · rw [indicator_of_mem hxB, indicator_of_mem (hx_pre.1 hxB)]
          simp [q, hxS]
        · rw [indicator_of_notMem hxB, indicator_of_notMem (mt hx_pre.2 hxB), zero_mul]
        · rw [indicator_of_notMem hxB, indicator_of_notMem (mt hx_pre.2 hxB), zero_mul]
      rw [hμXB]
      have hmap2 : ∫⁻ t : ℝ, (embed1 ⁻¹' B).indicator 1 t *
          Sx.indicator (fun _ ↦ (20 : ℝ≥0∞)) t ∂volume =
          ∫⁻ p : ℝ, (sec ⁻¹' B).indicator 1 p * Sp.indicator (fun _ ↦ (20 : ℝ≥0∞)) p
            ∂volume.map (fun t : ℝ ↦ 2 * t) := by
        rw [lintegral_map
          (f := fun p ↦ (sec ⁻¹' B).indicator 1 p * Sp.indicator (fun _ ↦ (20 : ℝ≥0∞)) p)
          (g := fun t : ℝ ↦ 2 * t)
          ((measurable_const.indicator (hsec_meas hB)).mul
            (measurable_const.indicator isClosed_Icc.measurableSet))
          (measurable_const.mul measurable_id)]
        refine lintegral_congr fun t ↦ ?_
        have hsec2 : sec (2 * t) = embed1 t := by
          dsimp only [sec, embed1]
          rw [mul_div_cancel_left₀ t two_ne_zero]
        have hmem : 2 * t ∈ Sp ↔ t ∈ Sx := by
          simp only [Sp, Sx, mem_Icc]
          constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases htS : t ∈ Sx
        · have h2t : 2 * t ∈ Sp := hmem.2 htS
          rw [indicator_of_mem htS, indicator_of_mem h2t]
          have hpre : t ∈ embed1 ⁻¹' B ↔ 2 * t ∈ sec ⁻¹' B := by
            simp [mem_preimage, hsec2]
          by_cases htB : t ∈ embed1 ⁻¹' B
          · rw [indicator_of_mem htB, indicator_of_mem (hpre.1 htB)]
            rfl
          · rw [indicator_of_notMem htB, indicator_of_notMem (mt hpre.2 htB)]
        · have h2t : 2 * t ∉ Sp := fun hm ↦ htS (hmem.1 hm)
          simp [htS, h2t]
      rw [hmap2, Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0), lintegral_smul_measure,
        smul_eq_mul, ← lintegral_const_mul _
          (f := fun a ↦ (sec ⁻¹' B).indicator 1 a * Sp.indicator (fun _ ↦ (20 : ℝ≥0∞)) a)
          ((measurable_const.indicator (hsec_meas hB)).mul
            (measurable_const.indicator isClosed_Icc.measurableSet))]
      refine lintegral_congr fun p ↦ ?_
      have habs : ENNReal.ofReal |(2 : ℝ)⁻¹| = (2 : ℝ≥0∞)⁻¹ := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
      rw [habs]
      have h20 : (2 : ℝ≥0∞)⁻¹ * 20 = 10 := by
        rw [show (20 : ℝ≥0∞) = 2 * 10 by norm_num, ← mul_assoc,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      by_cases hpB : p ∈ sec ⁻¹' B <;> by_cases hpS : p ∈ Sp <;> simp [hpB, hpS, h20]
  have hdissent : ∀ x, majorityOrbitDissent
      (orbitMeasure Measure.count (fun _ (_ : (⊥ : Subgroup ℝˣ)) ↦ 1)) q f x = 0 := by
    intro x
    apply le_antisymm
    · refine (majorityOrbitDissent_le _ q f x false).trans_eq ?_
      simp [f]
    · exact majorityOrbitDissent_nonneg _ hq_nn f x
  have hacc_zero : ∀ p : ℝ, fiberAcc (fun p ↦ κ p) f (Prod.fst ∘ h) p = 0 := fun p ↦ by
    simp [fiberAcc_apply, f, h]
  have hP₂_empty : P₂ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    have hge : (1 / 2 : ℝ) ≤ fiberAcc (fun p ↦ κ p) f (Prod.fst ∘ h) p := hp.2
    rw [hacc_zero p] at hge
    norm_num at hge
  have hece_val : ece μP (fun p ↦ κ p) f h = 19 / 20 := by
    rw [ece_def]
    simp_rw [hacc_zero, zero_sub, abs_neg]
    have h10 : μP =
        volume.withDensity (fun p ↦ ENNReal.ofReal (Sp.indicator (fun _ ↦ (10 : ℝ)) p)) := by
      rw [hμP_eq]
      congr 1
      ext p
      by_cases hp : p ∈ Sp <;> simp [hp, ENNReal.ofReal_ofNat]
    rw [h10, integral_withDensity_eq_integral_toReal_smul
      ((measurable_const.indicator isClosed_Icc.measurableSet).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : ∫ p : ℝ,
        (ENNReal.ofReal (Sp.indicator (fun _ ↦ (10 : ℝ)) p)).toReal • |p| ∂volume =
        ∫ p : ℝ, Sp.indicator (fun p ↦ 0 + (10 : ℝ) * p) p ∂volume := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      by_cases hp : p ∈ Sp
      · have hp_nn : 0 ≤ p := by linarith [hp.1]
        simp [hp, abs_of_nonneg hp_nn]
      · simp [hp]
    rw [hcongr, integral_indicator isClosed_Icc.measurableSet,
      setIntegral_Icc_linear (a := 9 / 10) (b := 1) (c := 0) (m := 10) (by norm_num)]
    norm_num
  refine ⟨hhP_diff, hhP_grad, hhP_bilip, hq_meas, hq_nn, hq_one, hh_inv, rfl,
    hμP_prob, hμP_supp, hdisint, hdissent, hP₂_empty, hece_val, ?_⟩
  rw [hece_val]
  norm_num

end BiLipschitzUpperBounds

end Papers.arxiv_2510_21691
