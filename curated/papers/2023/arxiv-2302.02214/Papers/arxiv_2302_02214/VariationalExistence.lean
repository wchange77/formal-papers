module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Johannes Schwab, Sebastien
   Court, Elke Gizewski, Markus Haltmeier, "Variational multichannel multiclass segmentation
   using unsupervised lifting with CNNs", arXiv:2302.02214 (v1),
   https://arxiv.org/abs/2302.02214. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02214.VariationalModel
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Variational Existence, Perturbation Stability, and Q-Minimising Limits

This module formalizes the analytical foundations of the variational multichannel multiphase
segmentation model of Gruber, Schwab, Court, Gizewski, and Haltmeier (and their companion paper on
joint image decomposition and segmentation) under standard Lean axioms.

Let `Ω` be an open subset of a finite-dimensional real inner product space `E` equipped with
Lebesgue volume, `K : ℕ` the number of lifted channels, `φ : FeatureMaps E Ω K` a tuple of
`L^∞(Ω)` feature maps, and `lam : ℝ` the total variation regularisation parameter:

1. **Lower semicontinuity of `reducedEnergy`**:
   On any finite-volume open set `Ω` (`volume Ω ≠ ⊤`), the fidelity infimum `fidelityInf Ω φ u` is
   Lipschitz continuous on `admissibleSet Ω K` with respect to componentwise `L¹(Ω)` convergence
   (`abs_fidelityInf_sub_le`, `tendsto_fidelityInf_of_tendsto_L1`). Combined with weak-* lower
   semicontinuity of the total variation regulariser `tvRegularizer`
   (`tvRegularizer_le_liminf_of_tendsto_L1`), the reduced energy `reducedEnergy Ω φ lam` is lower
   semicontinuous with respect to componentwise `L¹(Ω)` convergence for all `0 ≤ lam`
   (`reducedEnergy_le_liminf_of_tendsto_L1`).
2. **BV compactness on bounded open domains**:
   On any bounded open set `Ω` (`Bornology.IsBounded (Ω : Set E)`), any sequence in
   `admissibleSet Ω K` with uniformly bounded total variation admits a subsequence converging in
   `L¹(Ω)^K` to a limit in `admissibleSet Ω K` (`exists_subseq_tendsto_L1_of_admissible_tv_bdd`).
3. **Existence of global minimisers**:
   For any bounded open set `Ω`, any `φ : FeatureMaps E Ω K`, and any `0 < lam`, the reduced
   energy `reducedEnergy Ω φ lam` attains its global minimum on `admissibleSet Ω K`
   (`exists_global_minimizer_reducedEnergy`).
4. **Perturbation stability**:
   On finite-volume open domains, `fidelityInf Ω φ u` satisfies a quantitative `L¹(Ω)` stability
   estimate with respect to perturbations of the feature maps `φ`
   (`abs_fidelityInf_feature_sub_le`). When `Ω` is bounded open and `0 < lam`, minimisers
   corresponding to convergent sequences of feature maps converge along a subsequence in
   `L¹(Ω)^K` to a global minimiser of the limiting energy
   (`exists_subseq_tendsto_minimizer_of_tendsto_features` and
   `exists_subseq_tendsto_minimizer_of_tendsto_Lp_top`).
5. **Piecewise-constant feature maps and `Q`-minimising limits**:
   Pairwise disjoint measurable sets of finite perimeter induce admissible BV tuples
   `indicatorBV` (`indicatorBV_mem_admissibleSet`). When the feature maps are almost everywhere
   two-valued on these regions, `fidelityInf` vanishes (`fidelityInf_eq_zero_of_piecewise_const`),
   and if the sets have zero relative perimeter then `reducedEnergy` vanishes
   (`reducedEnergy_eq_zero_of_zero_tv_piecewise_const`). More generally, whenever there exists an
   admissible tuple with zero fidelity infimum, global minimisers for `lam_n → 0⁺` converge
   along a subsequence in `L¹(Ω)^K` to a `Q`-minimising solution (`tvRegularizer`-minimal among
   zero-fidelity admissible tuples, `exists_subseq_tendsto_tvMinimizer_of_tendsto_zero`).

## Main declarations

* `Papers.arxiv_2302_02214.abs_fidelityInf_sub_le`,
  `Papers.arxiv_2302_02214.tendsto_fidelityInf_of_tendsto_L1`,
  `Papers.arxiv_2302_02214.tvRegularizer_le_liminf_of_tendsto_L1`, and
  `Papers.arxiv_2302_02214.reducedEnergy_le_liminf_of_tendsto_L1`: `L¹(Ω)` continuity of
  `fidelityInf` and lower semicontinuity of `tvRegularizer` and `reducedEnergy`.
* `Papers.arxiv_2302_02214.exists_subseq_tendsto_L1_of_admissible_tv_bdd`: `L¹(Ω)^K` compactness
  of TV-bounded sequences in `admissibleSet Ω K` on bounded open domains.
* `Papers.arxiv_2302_02214.exists_global_minimizer_reducedEnergy`: existence of a global minimiser
  of `reducedEnergy Ω φ lam` for `0 < lam` on bounded open domains.
* `Papers.arxiv_2302_02214.abs_fidelityInf_feature_sub_le`,
  `Papers.arxiv_2302_02214.exists_subseq_tendsto_minimizer_of_tendsto_features`, and
  `Papers.arxiv_2302_02214.exists_subseq_tendsto_minimizer_of_tendsto_Lp_top`: stability of
  fidelity infima and global minimisers under feature-map perturbations.
* `Papers.arxiv_2302_02214.indicatorBV`,
  `Papers.arxiv_2302_02214.indicatorBV_mem_admissibleSet`,
  `Papers.arxiv_2302_02214.fidelityInf_eq_zero_of_piecewise_const`,
  `Papers.arxiv_2302_02214.reducedEnergy_eq_zero_of_zero_tv_piecewise_const`, and
  `Papers.arxiv_2302_02214.exists_subseq_tendsto_tvMinimizer_of_tendsto_zero`: piecewise-constant
  feature maps, zero-energy minimisers, and convergence to `Q`-minimising solutions as
  `lam → 0⁺`.

## Source correspondence

Formalizes the variational existence, feature-perturbation stability, and vanishing-regularisation
convergence to `Q`-minimising solutions referenced in Section 2 (`arXiv:2302.02214v1`) and proved
in the companion framework of Gruber, Schwab, Court, Gizewski, and Haltmeier (2022).

## Formalization Notes

None.

## References

* N. Gruber, J. Schwab, S. Court, E. Gizewski, M. Haltmeier, *Variational multichannel multiclass
  segmentation using unsupervised lifting with CNNs*, arXiv:2302.02214v1 (2023).
* N. Gruber, J. Schwab, S. Court, E. Gizewski, M. Haltmeier, *A Joint Variational Multichannel
  Multiphase Segmentation Framework*, arXiv:2202.04680 (2022).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_02214

open MeasureTheory TopologicalSpace Filter Set Function
open scoped ENNReal NNReal Topology

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
  {Ω : TopologicalSpace.Opens E} {K : ℕ}

/-! ### Lower Semicontinuity of the Reduced Energy -/

omit [OpensMeasurableSpace E] in
private theorem ae_norm_le_lp_top
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖ψ x‖ ≤ ‖ψ‖ := by
  let μ : Measure E := volume.restrict (Ω : Set E)
  have hess : essSup (fun x => ‖ψ x‖ₑ) μ = ENNReal.ofReal ‖ψ‖ := by
    rw [← eLpNormEssSup_eq_essSup_eNorm, ← eLpNorm_exponent_top (Lp.aestronglyMeasurable ψ)]
    exact (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ψ)).symm
  have hae : ∀ᵐ x ∂μ, ‖ψ x‖ₑ ≤ essSup (fun y => ‖ψ y‖ₑ) μ := ae_le_essSup
  filter_upwards [hae] with x hx
  rw [hess] at hx
  have hle : (‖ψ x‖ₑ).toReal ≤ ‖ψ‖ := by
    simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs] using hle

private theorem integrable_lp_mul_bv' (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E)))
    (w : TauCeti.BV volume Ω) :
    Integrable (fun x => ψ x * w x) (volume.restrict (Ω : Set E)) := by
  have hm : AEStronglyMeasurable (fun x => ψ x * w x) (volume.restrict (Ω : Set E)) :=
    (Lp.aestronglyMeasurable ψ).mul w.integrableOn.aestronglyMeasurable
  refine (w.integrableOn.norm.const_mul ‖ψ‖).mono' hm ?_
  filter_upwards [ae_norm_le_lp_top ψ] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private theorem integrable_sub_sq_mul_bv' (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E)))
    (w : TauCeti.BV volume Ω) (c : ℝ) :
    Integrable (fun x => (c - ψ x) ^ 2 * w x) (volume.restrict (Ω : Set E)) := by
  have hm : AEStronglyMeasurable (fun x => (c - ψ x) ^ 2 * w x)
      (volume.restrict (Ω : Set E)) :=
    ((aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable ψ)).pow 2).mul
      w.integrableOn.aestronglyMeasurable
  refine (w.integrableOn.norm.const_mul ((|c| + ‖ψ‖) ^ 2)).mono' hm ?_
  filter_upwards [ae_norm_le_lp_top ψ] with x hx
  rw [norm_mul, norm_pow, Real.norm_eq_abs]
  have hsub : |c - ψ x| ≤ |c| + ‖ψ‖ := by
    rw [Real.norm_eq_abs] at hx
    linarith [abs_sub c (ψ x)]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq' (by linarith [abs_nonneg (c - ψ x), abs_nonneg c, norm_nonneg (ψ x)]) hsub)
    (norm_nonneg _)

private theorem integrable_fidelityIntegrand (hΩ : volume (Ω : Set E) ≠ ⊤)
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E)))
    (w : TauCeti.BV volume Ω) (a b : ℝ) :
    Integrable (fun x => (a - ψ x) ^ 2 * w x + (b - ψ x) ^ 2 * (1 - w x))
      (volume.restrict (Ω : Set E)) := by
  refine (integrable_sub_sq_mul_bv' ψ w a).add ?_
  refine (integrable_sub_sq_mul_bv' ψ (oneSubBV hΩ w) b).congr ?_
  filter_upwards [coeFn_oneSubBV hΩ w] with x hx
  rw [hx]

private theorem abs_canonical_min_le_norm {w : TauCeti.BV volume Ω}
    (hw : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ w x)
    (ψ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) :
    |‖w.toL1‖⁻¹ * ∫ x in (Ω : Set E), ψ x * w x| ≤ ‖ψ‖ := by
  by_cases hnorm : ‖w.toL1‖ = 0
  · simp [hnorm, norm_nonneg]
  · have hpos : 0 < ‖w.toL1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
    have hint_w : (∫ x in (Ω : Set E), w x) = ‖w.toL1‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [hw] with x hx
      exact (Real.norm_of_nonneg hx).symm
    have hnorm_int : |∫ x in (Ω : Set E), ψ x * w x| ≤ ∫ x in (Ω : Set E), ‖ψ x * w x‖ := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict (Ω : Set E)) (fun x => ψ x * w x)
    have hint_le : |∫ x in (Ω : Set E), ψ x * w x| ≤ ‖ψ‖ * ‖w.toL1‖ := by
      refine hnorm_int.trans ?_
      calc ∫ x in (Ω : Set E), ‖ψ x * w x‖
          ≤ ∫ x in (Ω : Set E), ‖ψ‖ * w x := by
              refine integral_mono_ae (integrable_lp_mul_bv' ψ w).norm
                (w.integrableOn.const_mul ‖ψ‖) ?_
              filter_upwards [ae_norm_le_lp_top ψ, hw] with x hxψ hxw
              rw [norm_mul, Real.norm_of_nonneg hxw]
              exact mul_le_mul_of_nonneg_right hxψ hxw
        _ = ‖ψ‖ * ‖w.toL1‖ := by rw [integral_const_mul, hint_w]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
    simpa [mul_comm] using hint_le

private theorem canonicalFidelityMinimizer_abs_le (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ : FeatureMaps E Ω K) {u : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) (k : Fin K) :
    |(canonicalFidelityMinimizer hΩ u φ).1 k| ≤ ‖φ k‖ ∧
      |(canonicalFidelityMinimizer hΩ u φ).2 k| ≤ ‖φ k‖ := by
  refine ⟨abs_canonical_min_le_norm (ae_nonneg_of_mem_admissibleSet hu k) (φ k),
    abs_canonical_min_le_norm ?_ (φ k)⟩
  filter_upwards [coeFn_oneSubBV hΩ (u k), ae_one_sub_nonneg_of_mem_admissibleSet hu k] with x h1 h2
  rwa [h1]

private theorem abs_fidelityTerm_sub_le_of_box (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ : FeatureMaps E Ω K) (u v : Fin K → TauCeti.BV volume Ω)
    {a b : Fin K → ℝ} (ha : ∀ k : Fin K, |a k| ≤ ‖φ k‖) (hb : ∀ k : Fin K, |b k| ≤ ‖φ k‖) :
    |fidelityTerm Ω φ u a b - fidelityTerm Ω φ v a b| ≤
      ∑ k : Fin K, 4 * ‖φ k‖ ^ 2 * ‖(u k).toL1 - (v k).toL1‖ := by
  rw [fidelityTerm_def, fidelityTerm_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hint_u := integrable_fidelityIntegrand hΩ (φ k) (u k) (a k) (b k)
  have hint_v := integrable_fidelityIntegrand hΩ (φ k) (v k) (a k) (b k)
  rw [← integral_sub hint_u hint_v]
  have hnorm_uv : ‖(u k).toL1 - (v k).toL1‖ = ∫ x in (Ω : Set E), |u k x - v k x| := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u k).toL1 (v k).toL1] with x hx
    rw [hx, Pi.sub_apply, Real.norm_eq_abs]
  have hint_rhs : Integrable (fun x => 4 * ‖φ k‖ ^ 2 * |u k x - v k x|)
      (volume.restrict (Ω : Set E)) := by
    refine Integrable.congr ((u k - v k).integrableOn.norm.const_mul (4 * ‖φ k‖ ^ 2)) ?_
    filter_upwards [TauCeti.BV.coeFn_sub (u k) (v k)] with x hx
    rw [hx, Pi.sub_apply, Real.norm_eq_abs]
  have hnorm_int :
      |∫ x in (Ω : Set E),
        (((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x)) -
          ((a k - φ k x) ^ 2 * v k x + (b k - φ k x) ^ 2 * (1 - v k x)))| ≤
      ∫ x in (Ω : Set E),
        ‖((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x)) -
          ((a k - φ k x) ^ 2 * v k x + (b k - φ k x) ^ 2 * (1 - v k x))‖ := by
    have h0 := norm_integral_le_integral_norm (μ := volume.restrict (Ω : Set E)) (fun x =>
      ((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x)) -
        ((a k - φ k x) ^ 2 * v k x + (b k - φ k x) ^ 2 * (1 - v k x)))
    rwa [Real.norm_eq_abs] at h0
  rw [hnorm_uv, ← integral_const_mul]
  refine hnorm_int.trans (integral_mono_ae (hint_u.sub hint_v).norm hint_rhs ?_)
  filter_upwards [ae_norm_le_lp_top (φ k)] with x hx
  have hfact :
      ((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x)) -
        ((a k - φ k x) ^ 2 * v k x + (b k - φ k x) ^ 2 * (1 - v k x)) =
      ((a k - φ k x) ^ 2 - (b k - φ k x) ^ 2) * (u k x - v k x) := by ring
  rw [Real.norm_eq_abs, hfact, abs_mul]
  have ha_sq : (a k - φ k x) ^ 2 ≤ 4 * ‖φ k‖ ^ 2 := by
    have h1 : |a k - φ k x| ≤ 2 * ‖φ k‖ := by
      have := abs_sub (a k) (φ k x)
      rw [Real.norm_eq_abs] at hx
      linarith [ha k]
    nlinarith [abs_nonneg (a k - φ k x), norm_nonneg (φ k), sq_abs (a k - φ k x)]
  have hb_sq : (b k - φ k x) ^ 2 ≤ 4 * ‖φ k‖ ^ 2 := by
    have h1 : |b k - φ k x| ≤ 2 * ‖φ k‖ := by
      have := abs_sub (b k) (φ k x)
      rw [Real.norm_eq_abs] at hx
      linarith [hb k]
    nlinarith [abs_nonneg (b k - φ k x), norm_nonneg (φ k), sq_abs (b k - φ k x)]
  have hdiff : |(a k - φ k x) ^ 2 - (b k - φ k x) ^ 2| ≤ 4 * ‖φ k‖ ^ 2 :=
    abs_sub_le_iff.2 ⟨by linarith [sq_nonneg (b k - φ k x)],
      by linarith [sq_nonneg (a k - φ k x)]⟩
  exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)

/-- On a finite-volume open set `Ω`, `fidelityInf Ω φ` is Lipschitz continuous on
`admissibleSet Ω K` with respect to componentwise `L¹(Ω)` distance. -/
theorem abs_fidelityInf_sub_le (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ : FeatureMaps E Ω K) {u v : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) (hv : v ∈ admissibleSet Ω K) :
    |fidelityInf Ω φ u - fidelityInf Ω φ v| ≤
      ∑ k : Fin K, 4 * ‖φ k‖ ^ 2 * ‖(u k).toL1 - (v k).toL1‖ := by
  let pu := canonicalFidelityMinimizer hΩ u φ
  let pv := canonicalFidelityMinimizer hΩ v φ
  have hpu_inf : fidelityInf Ω φ u = fidelityTerm Ω φ u pu.1 pu.2 :=
    fidelityInf_eq_fidelityTerm_canonical hΩ φ hu
  have hpv_inf : fidelityInf Ω φ v = fidelityTerm Ω φ v pv.1 pv.2 :=
    fidelityInf_eq_fidelityTerm_canonical hΩ φ hv
  have hmin_u : fidelityTerm Ω φ u pu.1 pu.2 ≤ fidelityTerm Ω φ u pv.1 pv.2 :=
    (mem_fidelityMinimizerSet_iff_isMinOn hΩ φ hu pu.1 pu.2).mp
      (canonicalFidelityMinimizer_mem hΩ u φ) (Set.mem_univ pv)
  have hmin_v : fidelityTerm Ω φ v pv.1 pv.2 ≤ fidelityTerm Ω φ v pu.1 pu.2 :=
    (mem_fidelityMinimizerSet_iff_isMinOn hΩ φ hv pv.1 pv.2).mp
      (canonicalFidelityMinimizer_mem hΩ v φ) (Set.mem_univ pu)
  have hbu := abs_fidelityTerm_sub_le_of_box hΩ φ u v
    (fun k => (canonicalFidelityMinimizer_abs_le hΩ φ hu k).1)
    (fun k => (canonicalFidelityMinimizer_abs_le hΩ φ hu k).2)
  have hbv := abs_fidelityTerm_sub_le_of_box hΩ φ u v
    (fun k => (canonicalFidelityMinimizer_abs_le hΩ φ hv k).1)
    (fun k => (canonicalFidelityMinimizer_abs_le hΩ φ hv k).2)
  rw [hpu_inf, hpv_inf, abs_sub_le_iff]
  exact ⟨by linarith [(abs_sub_le_iff.1 hbv).1], by linarith [(abs_sub_le_iff.1 hbu).2]⟩

/-- On a finite-volume open set `Ω`, componentwise `L¹(Ω)` convergence in `admissibleSet Ω K`
implies convergence of `fidelityInf Ω φ`. -/
theorem tendsto_fidelityInf_of_tendsto_L1 (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ : FeatureMaps E Ω K) {u : ℕ → Fin K → TauCeti.BV volume Ω}
    {u₀ : Fin K → TauCeti.BV volume Ω}
    (hu : ∀ n : ℕ, u n ∈ admissibleSet Ω K)
    (htend : ∀ k : Fin K, Tendsto (fun n ↦ (u n k).toL1) atTop (𝓝 (u₀ k).toL1)) :
    Tendsto (fun n ↦ fidelityInf Ω φ (u n)) atTop (𝓝 (fidelityInf Ω φ u₀)) := by
  have hu₀ : u₀ ∈ admissibleSet Ω K :=
    mem_admissibleSet_of_tendsto_L1 (Eventually.of_forall hu) htend
  have hsum : Tendsto
      (fun n ↦ ∑ k : Fin K, 4 * ‖φ k‖ ^ 2 * ‖(u n k).toL1 - (u₀ k).toL1‖) atTop (𝓝 0) := by
    have h0 : (∑ _ : Fin K, (0 : ℝ)) = 0 := Finset.sum_const_zero
    rw [← h0]
    refine tendsto_finsetSum Finset.univ fun k _ => ?_
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (htend k)).const_mul (4 * ‖φ k‖ ^ 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsum
  rw [Real.norm_eq_abs]
  exact abs_fidelityInf_sub_le hΩ φ (hu n) hu₀

private theorem totalVariationOn_le_liminf_of_tendsto_L1
    {u : ℕ → TauCeti.BV volume Ω} {u₀ : TauCeti.BV volume Ω}
    (htend : Tendsto (fun n ↦ (u n).toL1) atTop (𝓝 u₀.toL1)) :
    TauCeti.totalVariationOn volume Ω u₀ ≤
      Filter.liminf (fun n ↦ TauCeti.totalVariationOn volume Ω (u n)) Filter.atTop := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨C, hLC, hCu⟩ := exists_between hlt
  have hfreq : ∃ᶠ n in atTop, TauCeti.totalVariationOn volume Ω (u n) ≤ C :=
    (Filter.frequently_lt_of_liminf_lt (h := hLC)).mono fun _ hn => hn.le
  exact not_lt_of_ge (TauCeti.totalVariationOn_le_of_tendsto_L1 htend hfreq) hCu

private theorem eventually_ofReal_sub_le_liminf (f : ℕ → ℝ≥0∞) {ε : ℝ} (hε : 0 < ε)
    (hf : Filter.liminf f Filter.atTop ≠ ⊤) :
    ∀ᶠ n in atTop, ENNReal.ofReal ((Filter.liminf f Filter.atTop).toReal - ε) ≤ f n := by
  set a := Filter.liminf f Filter.atTop
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ a.toReal) with ha0 | ha_pos
  · have ha'0 : ENNReal.ofReal (a.toReal - ε) = 0 := by
      rw [← ha0, zero_sub]
      exact ENNReal.ofReal_of_nonpos (by linarith)
    exact Eventually.of_forall fun _ => by rw [ha'0]; exact zero_le
  · have ha'lt : ENNReal.ofReal (a.toReal - ε) < a := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hf]
      exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).2 (by linarith)
    exact (Filter.eventually_lt_of_lt_liminf ha'lt).mono fun _ hn => hn.le

private theorem ennreal_le_liminf_add (f g : ℕ → ℝ≥0∞) :
    Filter.liminf f Filter.atTop + Filter.liminf g Filter.atTop ≤
      Filter.liminf (fun n ↦ f n + g n) Filter.atTop := by
  by_contra hlt
  rw [not_le] at hlt
  set L := Filter.liminf (fun n ↦ f n + g n) Filter.atTop
  set a := Filter.liminf f Filter.atTop
  set b := Filter.liminf g Filter.atTop
  have hL_lt_top : L < ⊤ := hlt.trans_le le_top
  rcases eq_or_lt_of_le (le_top : a ≤ ⊤) with ha_top | ha_lt
  · let M : ℝ≥0∞ := ENNReal.ofReal (L.toReal + 1)
    have hLM : L < M := by
      rw [← ENNReal.ofReal_toReal hL_lt_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    have hMa : M < a := ha_top ▸ ENNReal.ofReal_lt_top
    have hev : ∀ᶠ n in atTop, M < f n + g n :=
      (Filter.eventually_lt_of_lt_liminf hMa).mono fun _ hn => hn.trans_le le_self_add
    exact not_lt_of_ge (Filter.le_liminf_of_le (h := hev.mono fun _ hn => hn.le)) hLM
  · rcases eq_or_lt_of_le (le_top : b ≤ ⊤) with hb_top | hb_lt
    · let M : ℝ≥0∞ := ENNReal.ofReal (L.toReal + 1)
      have hLM : L < M := by
        rw [← ENNReal.ofReal_toReal hL_lt_top.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
      have hMb : M < b := hb_top ▸ ENNReal.ofReal_lt_top
      have hev : ∀ᶠ n in atTop, M < f n + g n :=
        (Filter.eventually_lt_of_lt_liminf hMb).mono fun _ hn => hn.trans_le le_add_self
      exact not_lt_of_ge (Filter.le_liminf_of_le (h := hev.mono fun _ hn => hn.le)) hLM
    · have hreal_lt : L.toReal < a.toReal + b.toReal := by
        have h1 : ENNReal.ofReal L.toReal < ENNReal.ofReal (a.toReal + b.toReal) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hL_lt_top.ne, ENNReal.ofReal_toReal ha_lt.ne,
            ENNReal.ofReal_toReal hb_lt.ne]
          exact hlt
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 h1
      let ε : ℝ := (a.toReal + b.toReal - L.toReal) / 3
      have hε : 0 < ε := by dsimp [ε]; linarith
      let a' : ℝ≥0∞ := ENNReal.ofReal (a.toReal - ε)
      let b' : ℝ≥0∞ := ENNReal.ofReal (b.toReal - ε)
      have hle_L : a' + b' ≤ L :=
        Filter.le_liminf_of_le (h := ((eventually_ofReal_sub_le_liminf f hε ha_lt.ne).and
          (eventually_ofReal_sub_le_liminf g hε hb_lt.ne)).mono fun _ ⟨h1, h2⟩ =>
            add_le_add h1 h2)
      have hL_lt_sum : L < a' + b' := by
        have hreal : L.toReal < max (a.toReal - ε) 0 + max (b.toReal - ε) 0 := by
          have h1 : a.toReal - ε ≤ max (a.toReal - ε) 0 := le_max_left _ _
          have h2 : b.toReal - ε ≤ max (b.toReal - ε) 0 := le_max_left _ _
          dsimp [ε] at *
          linarith
        have hpos : 0 < max (a.toReal - ε) 0 + max (b.toReal - ε) 0 :=
          lt_of_le_of_lt ENNReal.toReal_nonneg hreal
        have hmax_a : ENNReal.ofReal (max (a.toReal - ε) 0) = a' := by
          rcases le_total (a.toReal - ε) 0 with h | h <;> simp [a', h]
        have hmax_b : ENNReal.ofReal (max (b.toReal - ε) 0) = b' := by
          rcases le_total (b.toReal - ε) 0 with h | h <;> simp [b', h]
        rw [← ENNReal.ofReal_toReal hL_lt_top.ne, ← hmax_a, ← hmax_b,
          ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hreal
      exact not_lt_of_ge hle_L hL_lt_sum

private theorem liminf_finset_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, Filter.liminf (fun n ↦ f i n) Filter.atTop ≤
      Filter.liminf (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    exact (add_le_add_right ih _).trans (ennreal_le_liminf_add _ _)

/-- The total variation regulariser `tvRegularizer Ω` is lower semicontinuous under componentwise
`L¹(Ω)` convergence. -/
theorem tvRegularizer_le_liminf_of_tendsto_L1
    {u : ℕ → Fin K → TauCeti.BV volume Ω} {u₀ : Fin K → TauCeti.BV volume Ω}
    (htend : ∀ k : Fin K, Tendsto (fun n ↦ (u n k).toL1) atTop (𝓝 (u₀ k).toL1)) :
    tvRegularizer Ω u₀ ≤ Filter.liminf (fun n ↦ tvRegularizer Ω (u n)) Filter.atTop := by
  rw [tvRegularizer_def]
  refine (Finset.sum_le_sum fun k _ =>
    totalVariationOn_le_liminf_of_tendsto_L1 (htend k)).trans ?_
  simpa only [tvRegularizer_def] using
    liminf_finset_sum_ge Finset.univ (fun k n => TauCeti.totalVariationOn volume Ω (u n k))

private theorem exists_real_between_of_lt_coe {x : EReal} {r : ℝ} (h : x < (r : EReal)) :
    ∃ c : ℝ, x < (c : EReal) ∧ c < r := by
  induction x using EReal.rec with
  | bot => exact ⟨r - 1, EReal.bot_lt_coe _, by linarith⟩
  | coe y =>
    rw [EReal.coe_lt_coe_iff] at h
    exact ⟨(y + r) / 2, EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
  | top => exact absurd h (not_top_lt)

/-- On a finite-volume open set `Ω`, `reducedEnergy Ω φ lam` is lower semicontinuous under
componentwise `L¹(Ω)` convergence in `admissibleSet Ω K` for all `0 ≤ lam`. -/
theorem reducedEnergy_le_liminf_of_tendsto_L1 (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ : FeatureMaps E Ω K) {lam : ℝ} (hlam : 0 ≤ lam)
    {u : ℕ → Fin K → TauCeti.BV volume Ω} {u₀ : Fin K → TauCeti.BV volume Ω}
    (hu : ∀ n : ℕ, u n ∈ admissibleSet Ω K)
    (htend : ∀ k : Fin K, Tendsto (fun n ↦ (u n k).toL1) atTop (𝓝 (u₀ k).toL1)) :
    reducedEnergy Ω φ lam u₀ ≤
      Filter.liminf (fun n ↦ reducedEnergy Ω φ lam (u n)) Filter.atTop := by
  have hu₀ : u₀ ∈ admissibleSet Ω K :=
    mem_admissibleSet_of_tendsto_L1 (Eventually.of_forall hu) htend
  rw [reducedEnergy_of_mem Ω φ lam hu₀]
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hLc, hcr⟩ := exists_real_between_of_lt_coe hlt
  have hfreq : ∃ᶠ n in atTop,
      lam * tvRegularizerReal Ω (u n) + fidelityInf Ω φ (u n) < c := by
    refine (Filter.frequently_lt_of_liminf_lt (h := hLc)).mono fun n hn => ?_
    rwa [reducedEnergy_of_mem Ω φ lam (hu n), EReal.coe_lt_coe_iff] at hn
  let r₀ : ℝ := lam * tvRegularizerReal Ω u₀ + fidelityInf Ω φ u₀
  let ε : ℝ := (r₀ - c) / 2
  have hε : 0 < ε := by dsimp [ε, r₀] at *; linarith
  have hfid_ev : ∀ᶠ n in atTop, fidelityInf Ω φ u₀ - ε < fidelityInf Ω φ (u n) := by
    have htf := tendsto_fidelityInf_of_tendsto_L1 hΩ φ hu htend
    exact (Metric.tendsto_nhds.1 htf ε hε).mono fun n hn => by
      linarith [(abs_sub_lt_iff.1 hn).2]
  have hfreq_tv : ∃ᶠ n in atTop,
      lam * tvRegularizerReal Ω (u n) < lam * tvRegularizerReal Ω u₀ - ε := by
    refine (hfreq.and_eventually hfid_ev).mono fun n ⟨hn1, hn2⟩ => ?_
    dsimp [ε, r₀] at *
    linarith
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · obtain ⟨n, hn⟩ := hfreq_tv.exists
    linarith
  · have hq0_pos : 0 < tvRegularizerReal Ω u₀ := by
      obtain ⟨n, hn⟩ := hfreq_tv.exists
      have h0 : 0 ≤ lam * tvRegularizerReal Ω (u n) :=
        mul_nonneg hlam_pos.le (tvRegularizerReal_nonneg Ω (u n))
      have h1 : 0 < lam * tvRegularizerReal Ω u₀ := by linarith
      exact pos_of_mul_pos_right h1 hlam_pos.le
    let q_bound : ℝ≥0∞ := ENNReal.ofReal (tvRegularizerReal Ω u₀ - ε / lam)
    have hq_lt : q_bound < tvRegularizer Ω u₀ := by
      rw [← ofReal_tvRegularizerReal Ω u₀]
      exact (ENNReal.ofReal_lt_ofReal_iff hq0_pos).2 (sub_lt_self _ (div_pos hε hlam_pos))
    have hq_ev : ∀ᶠ n in atTop, q_bound < tvRegularizer Ω (u n) :=
      Filter.eventually_lt_of_lt_liminf
        (hq_lt.trans_le (tvRegularizer_le_liminf_of_tendsto_L1 htend))
    obtain ⟨n, hn_freq, hn_ev⟩ := (hfreq_tv.and_eventually hq_ev).exists
    have hle_real : tvRegularizerReal Ω (u n) ≤ tvRegularizerReal Ω u₀ - ε / lam := by
      have h1 : lam * tvRegularizerReal Ω (u n) < lam * (tvRegularizerReal Ω u₀ - ε / lam) := by
        rw [mul_sub, mul_div_cancel₀ _ hlam_pos.ne']
        exact hn_freq
      exact ((mul_lt_mul_iff_right₀ hlam_pos).1 h1).le
    have hle_enn : tvRegularizer Ω (u n) ≤ q_bound := by
      rw [← ofReal_tvRegularizerReal Ω (u n)]
      exact ENNReal.ofReal_le_ofReal hle_real
    exact not_lt_of_ge hle_enn hn_ev

/-! ### BV Compactness on Bounded Open Domains -/

omit [OpensMeasurableSpace E] in
private theorem ae_le_of_tendsto_setLIntegral_enorm {Kset : Set E}
    {w : ℕ → E → ℝ} {v : E → ℝ} {c : ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict Kset))
    (hw : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict Kset, w n x ≤ c)
    (htend : Tendsto (fun n ↦ ∫⁻ x in Kset, ‖w n x - v x‖ₑ ∂volume) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict Kset, v x ≤ c := by
  let posPart : ℝ → ℝ := fun t => max (t - c) 0
  have hmeas : AEStronglyMeasurable (fun x => posPart (v x)) (volume.restrict Kset) :=
    ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable hv
  have hbound : ∀ n : ℕ,
      ∫⁻ x in Kset, ‖posPart (v x)‖ₑ ∂volume ≤
        ∫⁻ x in Kset, ‖w n x - v x‖ₑ ∂volume := by
    intro n
    refine lintegral_mono_ae ?_
    filter_upwards [hw n] with x hx
    have h0 : max (w n x - c) 0 = 0 := max_eq_right (sub_nonpos.mpr hx)
    have hlip : |posPart (v x)| ≤ |w n x - v x| := by
      have h1 := abs_max_sub_max_le_abs (v x - c) (w n x - c) 0
      rw [h0, sub_zero] at h1
      simpa [posPart, abs_sub_comm] using h1
    simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hlip
  have hzero : ∫⁻ x in Kset, ‖posPart (v x)‖ₑ ∂volume = 0 :=
    le_antisymm (ge_of_tendsto htend (Eventually.of_forall hbound)) zero_le
  filter_upwards [(lintegral_eq_zero_iff' hmeas.eNorm).mp hzero] with x hx
  exact sub_nonpos.mp (le_trans (le_max_left _ _) (le_of_eq (eNorm_eq_zero.mp hx)))

private theorem exists_subseq_tendsto_L1_1D (hΩb : Bornology.IsBounded (Ω : Set E))
    {w : ℕ → TauCeti.BV volume Ω}
    (hw0 : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ w n x)
    (hw1 : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ω : Set E), w n x ≤ 1)
    {C : ℝ≥0∞} (htv : ∀ n : ℕ, TauCeti.totalVariationOn volume Ω (w n) ≤ C) (hC : C < ⊤) :
    ∃ w_lim : TauCeti.BV volume Ω, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun j ↦ (w (ψ j)).toL1) atTop (𝓝 w_lim.toL1) := by
  have hΩ_lt : volume (Ω : Set E) < ⊤ := hΩb.measure_lt_top
  have hΩ_ne : volume (Ω : Set E) ≠ ⊤ := hΩ_lt.ne
  let M₀ : ℝ≥0 := C.toNNReal + (volume (Ω : Set E)).toNNReal
  have hM₀ : (M₀ : ℝ≥0∞) = C + volume (Ω : Set E) := by
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hC.ne, ENNReal.coe_toNNReal hΩ_ne]
  have hbdd : ∀ Kset : Set E, IsCompact Kset → Kset ⊆ (Ω : Set E) →
      ∃ U : TopologicalSpace.Opens E, Kset ⊆ (U : Set E) ∧ U ≤ Ω ∧ ∃ M : ℝ≥0,
        ∀ n : ℕ, ∫⁻ x in U, ‖w n x‖ₑ ∂volume ≤ M ∧
          TauCeti.totalVariationOn volume U (w n) ≤ M := by
    intro Kset _ hKΩ
    refine ⟨Ω, hKΩ, le_rfl, M₀, fun n => ⟨?_, ?_⟩⟩
    · rw [hM₀]
      calc ∫⁻ x in Ω, ‖w n x‖ₑ ∂volume
          ≤ ∫⁻ _ in Ω, (1 : ℝ≥0∞) ∂volume := by
              refine lintegral_mono_ae ?_
              filter_upwards [hw0 n, hw1 n] with x hx0 hx1
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx0, ENNReal.ofReal_le_one]
              exact hx1
        _ = volume (Ω : Set E) := setLIntegral_one (Ω : Set E)
        _ ≤ C + volume (Ω : Set E) := le_add_self
    · rw [hM₀]
      exact (htv n).trans le_self_add
  obtain ⟨v, hv, ψ, hψ, hlim⟩ :=
    TauCeti.exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le
      (fun n => (w n).integrableOn.aestronglyMeasurable) hbdd
  obtain ⟨L, hLc, hLΩ, hLmono, hLsup⟩ :=
    @IsOpen.exists_monotone_isCompact_subset_forall_isCompact_subset_exists_subset
      E _ _ (Ω : Set E)
      (@sigmaCompactSpace_of_locallyCompact_secondCountable (Ω : Set E) _
        (IsOpen.locallyCompactSpace Ω.isOpen) inferInstance)
      Ω.isOpen
  have hL_union : (⋃ m : ℕ, L m) = (Ω : Set E) := by
    refine Set.Subset.antisymm (Set.iUnion_subset hLΩ) fun x hx => ?_
    obtain ⟨m, hm⟩ := hLsup {x} isCompact_singleton (Set.singleton_subset_iff.2 hx)
    exact Set.mem_iUnion.2 ⟨m, hm (Set.mem_singleton x)⟩
  have hv_ae0 : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ v x := by
    rw [← hL_union, ae_restrict_iUnion_iff]
    intro m
    have hv_m : AEStronglyMeasurable v (volume.restrict (L m)) :=
      (hv.integrableOn_compact_subset (hLΩ m) (hLc m)).aestronglyMeasurable
    have hw_m : ∀ j : ℕ, ∀ᵐ x ∂volume.restrict (L m), (-w (ψ j) x) ≤ 0 := fun j =>
      (ae_restrict_of_ae_restrict_of_subset (hLΩ m) (hw0 (ψ j))).mono fun x hx => neg_nonpos.mpr hx
    have hlim_neg : Tendsto (fun j ↦ ∫⁻ x in L m, ‖(-w (ψ j) x) - (-v x)‖ₑ ∂volume)
        atTop (𝓝 0) := by
      refine (hlim (L m) (hLc m) (hLΩ m)).congr fun j => lintegral_congr fun x => ?_
      have heq : (-w (ψ j) x) - (-v x) = -(w (ψ j) x - v x) := by ring
      rw [heq, eNorm_neg]
    filter_upwards [ae_le_of_tendsto_setLIntegral_enorm hv_m.neg hw_m hlim_neg] with x hx
    exact neg_nonpos.mp hx
  have hv_ae1 : ∀ᵐ x ∂volume.restrict (Ω : Set E), v x ≤ 1 := by
    rw [← hL_union, ae_restrict_iUnion_iff]
    intro m
    have hv_m : AEStronglyMeasurable v (volume.restrict (L m)) :=
      (hv.integrableOn_compact_subset (hLΩ m) (hLc m)).aestronglyMeasurable
    exact ae_le_of_tendsto_setLIntegral_enorm hv_m
      (fun j => ae_restrict_of_ae_restrict_of_subset (hLΩ m) (hw1 (ψ j)))
      (hlim (L m) (hLc m) (hLΩ m))
  have hv_int : IntegrableOn v Ω volume := by
    have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) := ⟨by simpa using hΩ_lt⟩
    refine Integrable.of_bound hv.aestronglyMeasurable 1 ?_
    filter_upwards [hv_ae0, hv_ae1] with x hx0 hx1
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx1
  have htv_v : TauCeti.totalVariationOn volume Ω v ≤ C := by
    refine (TauCeti.totalVariationOn_le_liminf
      (Eventually.of_forall fun j => (w (ψ j)).integrableOn.locallyIntegrableOn) hv hlim).trans ?_
    exact liminf_le_of_frequently_le' (Eventually.of_forall fun j => htv (ψ j)).frequently
  let w_lim : TauCeti.BV volume Ω :=
    TauCeti.BV.ofFunction v (TauCeti.memBV_iff.mpr ⟨hv_int, htv_v.trans_lt hC⟩)
  have hdiff_tend : Tendsto (fun j ↦ ∫⁻ x in Ω, ‖w (ψ j) x - v x‖ₑ ∂volume) atTop (𝓝 0) := by
    have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) := ⟨by simpa using hΩ_lt⟩
    have hmeas_union : Tendsto (fun m ↦ (volume.restrict (Ω : Set E)) (L m)) atTop
        (𝓝 ((volume.restrict (Ω : Set E)) (⋃ m : ℕ, L m))) :=
      tendsto_measure_iUnion_atTop hLmono
    have hmeas_eq : ∀ m : ℕ, (volume.restrict (Ω : Set E)) (L m) = volume (L m) := fun m => by
      rw [Measure.restrict_apply' Ω.isOpen.measurableSet, Set.inter_eq_left.2 (hLΩ m)]
    have hmeas_lim : Tendsto (fun m ↦ volume (L m)) atTop (𝓝 (volume (Ω : Set E))) := by
      simpa only [hmeas_eq, hL_union, Measure.restrict_apply_self] using hmeas_union
    have htail_lim : Tendsto (fun m ↦ volume ((Ω : Set E) \ L m)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun m ↦ (volume (Ω : Set E)).toReal - (volume (L m)).toReal)
          atTop (𝓝 ((volume (Ω : Set E)).toReal - (volume (Ω : Set E)).toReal)) :=
        tendsto_const_nhds.sub ((ENNReal.tendsto_toReal hΩ_ne).comp hmeas_lim)
      rw [sub_self] at hreal
      have hofReal : Tendsto
          (fun m ↦ ENNReal.ofReal ((volume (Ω : Set E)).toReal - (volume (L m)).toReal))
          atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
      refine hofReal.congr fun m => ?_
      have hLm_ne : volume (L m) ≠ ⊤ :=
        ne_top_of_le_ne_top hΩ_ne (measure_mono (hLΩ m))
      rw [measure_sdiff (hLΩ m) (hLc m).nullMeasurableSet hLm_ne,
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hΩ_ne,
        ENNReal.ofReal_toReal hLm_ne]
    have htail2 : Tendsto (fun m ↦ 2 * volume ((Ω : Set E) \ L m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul htail_lim (Or.inr (by norm_num))
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.1 htail2 (ε / 2)
      (ENNReal.half_pos hε.ne')).exists
    have hLm_lim := (ENNReal.tendsto_nhds_zero.1 (hlim (L m) (hLc m) (hLΩ m))
      (ε / 2) (ENNReal.half_pos hε.ne'))
    filter_upwards [hLm_lim] with j hj
    have hsplit : ∫⁻ x in Ω, ‖w (ψ j) x - v x‖ₑ ∂volume ≤
        (∫⁻ x in L m, ‖w (ψ j) x - v x‖ₑ ∂volume) +
        (∫⁻ x in (Ω : Set E) \ L m, ‖w (ψ j) x - v x‖ₑ ∂volume) := by
      have hsub : (Ω : Set E) ⊆ L m ∪ ((Ω : Set E) \ L m) := fun x hx =>
        (em (x ∈ L m)).imp_right fun hnx => ⟨hx, hnx⟩
      exact (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    have htail_j : ∫⁻ x in (Ω : Set E) \ L m, ‖w (ψ j) x - v x‖ₑ ∂volume ≤
        2 * volume ((Ω : Set E) \ L m) := by
      calc ∫⁻ x in (Ω : Set E) \ L m, ‖w (ψ j) x - v x‖ₑ ∂volume
          ≤ ∫⁻ _ in (Ω : Set E) \ L m, (2 : ℝ≥0∞) ∂volume := by
              refine lintegral_mono_ae ?_
              have hae_sub := ae_restrict_of_ae_restrict_of_subset
                (Set.sdiff_subset (s := (Ω : Set E)) (t := L m))
                ((hw0 (ψ j)).and ((hw1 (ψ j)).and (hv_ae0.and hv_ae1)))
              filter_upwards [hae_sub] with x ⟨h1, h2, h3, h4⟩
              rw [Real.eNorm_eq_ofReal_abs]
              have habs : |w (ψ j) x - v x| ≤ 2 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
              simpa using ENNReal.ofReal_le_ofReal habs
        _ = 2 * volume ((Ω : Set E) \ L m) := by
              rw [setLIntegral_const, mul_comm]
    calc ∫⁻ x in Ω, ‖w (ψ j) x - v x‖ₑ ∂volume
        ≤ (∫⁻ x in L m, ‖w (ψ j) x - v x‖ₑ ∂volume) + 2 * volume ((Ω : Set E) \ L m) :=
            hsplit.trans (add_le_add_right htail_j _)
      _ ≤ ε / 2 + ε / 2 := add_le_add hj hm
      _ = ε := ENNReal.add_halves ε
  refine ⟨w_lim, ψ, hψ, ?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  refine hdiff_tend.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [L1.edist_def]
  refine (lintegral_congr_ae ?_).symm
  filter_upwards
    [TauCeti.BV.coeFn_ofFunction v (TauCeti.memBV_iff.mpr ⟨hv_int, htv_v.trans_lt hC⟩)] with
    x hx2
  rw [eDist_eq_eNorm_sub, hx2]

/-- On a bounded open set `Ω`, any sequence in `admissibleSet Ω K` with uniformly bounded
total variation admits a subsequence converging in `L¹(Ω)^K` to an element of
`admissibleSet Ω K`. -/
theorem exists_subseq_tendsto_L1_of_admissible_tv_bdd
    (hΩb : Bornology.IsBounded (Ω : Set E))
    {u : ℕ → Fin K → TauCeti.BV volume Ω}
    (hu : ∀ n : ℕ, u n ∈ admissibleSet Ω K)
    {C : ℝ≥0∞} (htv : ∀ n : ℕ, tvRegularizer Ω (u n) ≤ C) (hC : C < ⊤) :
    ∃ u_lim ∈ admissibleSet Ω K, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ k : Fin K, Tendsto (fun j ↦ (u (ψ j) k).toL1) atTop (𝓝 (u_lim k).toL1) := by
  induction K with
  | zero =>
    refine ⟨0, zero_mem_admissibleSet Ω 0, id, strictMono_id, fun k => Fin.elim0 k⟩
  | succ K ih =>
    have htv0 : ∀ n : ℕ, TauCeti.totalVariationOn volume Ω (u n 0) ≤ C := fun n =>
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (0 : Fin (K + 1)))).trans
        (htv n)
    obtain ⟨w₀, ψ₁, hψ₁, hlim₀⟩ := exists_subseq_tendsto_L1_1D hΩb
      (fun n => ae_nonneg_of_mem_admissibleSet (hu n) 0)
      (fun n => ae_le_one_of_mem_admissibleSet (hu n) 0) htv0 hC
    let u' : ℕ → Fin K → TauCeti.BV volume Ω := fun j k => u (ψ₁ j) k.succ
    have hu' : ∀ j : ℕ, u' j ∈ admissibleSet Ω K := by
      intro j
      refine ⟨fun k => (hu (ψ₁ j)).1 k.succ, ?_⟩
      filter_upwards [(hu (ψ₁ j)).1 0, (hu (ψ₁ j)).2] with x hx0 hxsum
      rw [Fin.sum_univ_succ] at hxsum
      dsimp [u']
      linarith
    have htv' : ∀ j : ℕ, tvRegularizer Ω (u' j) ≤ C := by
      intro j
      have hle : tvRegularizer Ω (u' j) ≤ tvRegularizer Ω (u (ψ₁ j)) := by
        rw [tvRegularizer_def, tvRegularizer_def, Fin.sum_univ_succ]
        exact le_add_self
      exact hle.trans (htv (ψ₁ j))
    obtain ⟨v', _, ψ₂, hψ₂, hlim'⟩ := ih hu' htv'
    let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
    have hψ : StrictMono ψ := hψ₁.comp hψ₂
    let u_lim : Fin (K + 1) → TauCeti.BV volume Ω := Fin.cons w₀ v'
    have htend : ∀ k : Fin (K + 1),
        Tendsto (fun m ↦ (u (ψ m) k).toL1) atTop (𝓝 (u_lim k).toL1) := by
      intro k
      cases k using Fin.cases with
      | zero => exact hlim₀.comp hψ₂.tendsto_atTop
      | succ i => exact hlim' i
    exact ⟨u_lim, mem_admissibleSet_of_tendsto_L1 (Eventually.of_forall fun m => hu (ψ m)) htend,
      ψ, hψ, htend⟩

/-! ### Existence of Global Minimisers -/

/-- For any bounded open set `Ω`, any feature-map tuple `φ : FeatureMaps E Ω K`, and any
`0 < lam`, `reducedEnergy Ω φ lam` attains a global minimum on `admissibleSet Ω K`. -/
theorem exists_global_minimizer_reducedEnergy
    (hΩb : Bornology.IsBounded (Ω : Set E)) (φ : FeatureMaps E Ω K)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ u_star ∈ admissibleSet Ω K,
      ∀ u : Fin K → TauCeti.BV volume Ω,
        reducedEnergy Ω φ lam u_star ≤ reducedEnergy Ω φ lam u := by
  have hΩ : volume (Ω : Set E) ≠ ⊤ := hΩb.measure_lt_top.ne
  let E_inf : EReal := ⨅ u : Fin K → TauCeti.BV volume Ω, reducedEnergy Ω φ lam u
  have hE_nonneg : 0 ≤ E_inf := by
    refine le_iInf fun u => ?_
    by_cases hu : u ∈ admissibleSet Ω K
    · exact reducedEnergy_nonneg_of_mem φ hlam.le hu
    · rw [reducedEnergy_of_notMem Ω φ lam hu]
      exact le_top
  have hE_lt_top : E_inf < ⊤ := by
    refine (iInf_le _ (0 : Fin K → TauCeti.BV volume Ω)).trans_lt ?_
    rw [reducedEnergy_lt_top_iff]
    exact zero_mem_admissibleSet Ω K
  have hE_ne_top : E_inf ≠ ⊤ := hE_lt_top.ne
  have hE_ne_bot : E_inf ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hE_nonneg).ne'
  let e : ℝ := E_inf.toReal
  have hE_eq : E_inf = (e : EReal) := (EReal.coe_toReal hE_ne_top hE_ne_bot).symm
  have hmin_seq : ∀ n : ℕ, ∃ u_n : Fin K → TauCeti.BV volume Ω,
      reducedEnergy Ω φ lam u_n < ((e + (1 : ℝ) / (n + 1) : ℝ) : EReal) := by
    intro n
    have hlt : E_inf < ((e + (1 : ℝ) / (n + 1) : ℝ) : EReal) := by
      rw [hE_eq, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < 1 / (n + 1) by positivity]
    exact iInf_lt_iff.mp hlt
  choose u hu_lt using hmin_seq
  have hu_adm : ∀ n : ℕ, u n ∈ admissibleSet Ω K := fun n =>
    (reducedEnergy_lt_top_iff φ lam (u n)).mp ((hu_lt n).trans (EReal.coe_lt_top _))
  let C : ℝ≥0∞ := ENNReal.ofReal ((e + 1) / lam)
  have htv_bdd : ∀ n : ℕ, tvRegularizer Ω (u n) ≤ C := by
    intro n
    have h1 : lam * tvRegularizerReal Ω (u n) + fidelityInf Ω φ (u n) <
        e + (1 : ℝ) / (n + 1) := by
      have hlt := hu_lt n
      rwa [reducedEnergy_of_mem Ω φ lam (hu_adm n), EReal.coe_lt_coe_iff] at hlt
    have h2 : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h3 : lam * tvRegularizerReal Ω (u n) ≤ e + 1 := by
      linarith [fidelityInf_nonneg φ (hu_adm n)]
    have h4 : tvRegularizerReal Ω (u n) ≤ (e + 1) / lam :=
      (le_div_iff₀' hlam).2 h3
    rw [← ofReal_tvRegularizerReal Ω (u n)]
    exact ENNReal.ofReal_le_ofReal h4
  obtain ⟨u_star, hu_star, ψ, hψ, htend⟩ :=
    exists_subseq_tendsto_L1_of_admissible_tv_bdd hΩb hu_adm htv_bdd ENNReal.ofReal_lt_top
  have hlsc : reducedEnergy Ω φ lam u_star ≤
      Filter.liminf (fun j ↦ reducedEnergy Ω φ lam (u (ψ j))) Filter.atTop :=
    reducedEnergy_le_liminf_of_tendsto_L1 hΩ φ hlam.le (fun j => hu_adm (ψ j)) htend
  have hlim_le : Filter.liminf (fun j ↦ reducedEnergy Ω φ lam (u (ψ j))) Filter.atTop ≤ E_inf := by
    have hupper : ∀ j : ℕ, reducedEnergy Ω φ lam (u (ψ j)) ≤
        ((e + (1 : ℝ) / (j + 1) : ℝ) : EReal) := by
      intro j
      refine (hu_lt (ψ j)).le.trans (EReal.coe_le_coe_iff.2 ?_)
      have hψj : (j : ℝ) + 1 ≤ (ψ j : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (hψ.id_le j)
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < j + 1) hψj]
    have htend_rhs : Tendsto
        (fun j : ℕ ↦ ((e + (1 : ℝ) / (j + 1) : ℝ) : EReal)) atTop (𝓝 E_inf) := by
      rw [hE_eq]
      refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [← htend_rhs.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hupper)
  refine ⟨u_star, hu_star, fun v => ?_⟩
  exact hlsc.trans (hlim_le.trans (iInf_le _ v))

/-! ### Perturbation Stability -/

omit [OpensMeasurableSpace E] in
private theorem integrable_abs_lp_sub (hΩ : volume (Ω : Set E) ≠ ⊤)
    (ψ₁ ψ₂ : MeasureTheory.Lp ℝ ⊤ (volume.restrict (Ω : Set E))) :
    Integrable (fun x => |ψ₁ x - ψ₂ x|) (volume.restrict (Ω : Set E)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set E)) := ⟨by simpa using hΩ.lt_top⟩
  have hm : AEStronglyMeasurable (fun x => |ψ₁ x - ψ₂ x|) (volume.restrict (Ω : Set E)) :=
    continuous_abs.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable ψ₁).sub (Lp.aestronglyMeasurable ψ₂))
  refine Integrable.of_bound hm (‖ψ₁‖ + ‖ψ₂‖) ?_
  filter_upwards [ae_norm_le_lp_top ψ₁, ae_norm_le_lp_top ψ₂] with x h1 h2
  rw [Real.norm_eq_abs, abs_abs]
  rw [Real.norm_eq_abs] at h1 h2
  exact (abs_sub (ψ₁ x) (ψ₂ x)).trans (add_le_add h1 h2)

private theorem abs_fidelityTerm_feature_sub_le_of_box (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ φ' : FeatureMaps E Ω K) {u : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) {a b : Fin K → ℝ}
    (ha : ∀ k : Fin K, |a k| ≤ max ‖φ k‖ ‖φ' k‖)
    (hb : ∀ k : Fin K, |b k| ≤ max ‖φ k‖ ‖φ' k‖) :
    |fidelityTerm Ω φ u a b - fidelityTerm Ω φ' u a b| ≤
      ∑ k : Fin K, 4 * max ‖φ k‖ ‖φ' k‖ * ∫ x in (Ω : Set E), |φ k x - φ' k x| := by
  rw [fidelityTerm_def, fidelityTerm_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hint1 := integrable_fidelityIntegrand hΩ (φ k) (u k) (a k) (b k)
  have hint2 := integrable_fidelityIntegrand hΩ (φ' k) (u k) (a k) (b k)
  rw [← integral_sub hint1 hint2, ← integral_const_mul]
  have hnorm_int :
      |∫ x in (Ω : Set E),
        (((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x)) -
          ((a k - φ' k x) ^ 2 * u k x + (b k - φ' k x) ^ 2 * (1 - u k x)))| ≤
      ∫ x in (Ω : Set E),
        |(a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x) -
          ((a k - φ' k x) ^ 2 * u k x + (b k - φ' k x) ^ 2 * (1 - u k x))| := by
    have h0 := norm_integral_le_integral_norm (μ := volume.restrict (Ω : Set E)) (fun x =>
      ((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x)) -
        ((a k - φ' k x) ^ 2 * u k x + (b k - φ' k x) ^ 2 * (1 - u k x)))
    simpa only [Real.norm_eq_abs] using h0
  refine hnorm_int.trans (integral_mono_ae (hint1.sub hint2).norm
    ((integrable_abs_lp_sub hΩ (φ k) (φ' k)).const_mul (4 * max ‖φ k‖ ‖φ' k‖)) ?_)
  filter_upwards [ae_norm_le_lp_top (φ k), ae_norm_le_lp_top (φ' k),
    ae_nonneg_of_mem_admissibleSet hu k, ae_le_one_of_mem_admissibleSet hu k] with
    x hxφ hxφ' hx0 hx1
  let M : ℝ := max ‖φ k‖ ‖φ' k‖
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hxφ_le : |φ k x| ≤ M := by
    rw [Real.norm_eq_abs] at hxφ
    exact hxφ.trans (le_max_left _ _)
  have hxφ'_le : |φ' k x| ≤ M := by
    rw [Real.norm_eq_abs] at hxφ'
    exact hxφ'.trans (le_max_right _ _)
  have ha_bd : |2 * a k - φ k x - φ' k x| ≤ 4 * M := by
    have h1 : |2 * a k - φ k x - φ' k x| ≤ |2 * a k - φ k x| + |φ' k x| :=
      abs_sub (2 * a k - φ k x) (φ' k x)
    have h2 : |2 * a k - φ k x| ≤ |2 * a k| + |φ k x| := abs_sub (2 * a k) (φ k x)
    have h3 : |2 * a k| = 2 * |a k| := by rw [abs_mul, abs_of_pos (by norm_num)]
    linarith [ha k]
  have hb_bd : |2 * b k - φ k x - φ' k x| ≤ 4 * M := by
    have h1 : |2 * b k - φ k x - φ' k x| ≤ |2 * b k - φ k x| + |φ' k x| :=
      abs_sub (2 * b k - φ k x) (φ' k x)
    have h2 : |2 * b k - φ k x| ≤ |2 * b k| + |φ k x| := abs_sub (2 * b k) (φ k x)
    have h3 : |2 * b k| = 2 * |b k| := by rw [abs_mul, abs_of_pos (by norm_num)]
    linarith [hb k]
  have hfact :
      ((a k - φ k x) ^ 2 * u k x + (b k - φ k x) ^ 2 * (1 - u k x)) -
        ((a k - φ' k x) ^ 2 * u k x + (b k - φ' k x) ^ 2 * (1 - u k x)) =
      (φ' k x - φ k x) * (2 * a k - φ k x - φ' k x) * u k x +
        (φ' k x - φ k x) * (2 * b k - φ k x - φ' k x) * (1 - u k x) := by ring
  rw [hfact]
  have htri :
      |(φ' k x - φ k x) * (2 * a k - φ k x - φ' k x) * u k x +
        (φ' k x - φ k x) * (2 * b k - φ k x - φ' k x) * (1 - u k x)| ≤
      |(φ' k x - φ k x) * (2 * a k - φ k x - φ' k x) * u k x| +
        |(φ' k x - φ k x) * (2 * b k - φ k x - φ' k x) * (1 - u k x)| :=
    abs_add_le _ _
  have hterm1 :
      |(φ' k x - φ k x) * (2 * a k - φ k x - φ' k x) * u k x| ≤
        4 * M * |φ k x - φ' k x| * u k x := by
    rw [abs_mul, abs_mul, abs_sub_comm (φ' k x) (φ k x), abs_of_nonneg hx0]
    have hmul : |φ k x - φ' k x| * |2 * a k - φ k x - φ' k x| ≤
        |φ k x - φ' k x| * (4 * M) :=
      mul_le_mul_of_nonneg_left ha_bd (abs_nonneg _)
    nlinarith
  have hterm2 :
      |(φ' k x - φ k x) * (2 * b k - φ k x - φ' k x) * (1 - u k x)| ≤
        4 * M * |φ k x - φ' k x| * (1 - u k x) := by
    rw [abs_mul, abs_mul, abs_sub_comm (φ' k x) (φ k x), abs_of_nonneg (sub_nonneg.mpr hx1)]
    have hmul : |φ k x - φ' k x| * |2 * b k - φ k x - φ' k x| ≤
        |φ k x - φ' k x| * (4 * M) :=
      mul_le_mul_of_nonneg_left hb_bd (abs_nonneg _)
    nlinarith
  linarith

/-- On a finite-volume open set `Ω`, `fidelityInf Ω · u` satisfies a quantitative `L¹(Ω)`
stability bound with respect to perturbations of the feature maps `φ`. -/
theorem abs_fidelityInf_feature_sub_le (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ φ' : FeatureMaps E Ω K) {u : Fin K → TauCeti.BV volume Ω}
    (hu : u ∈ admissibleSet Ω K) :
    |fidelityInf Ω φ u - fidelityInf Ω φ' u| ≤
      ∑ k : Fin K, 4 * max ‖φ k‖ ‖φ' k‖ * ∫ x in (Ω : Set E), |φ k x - φ' k x| := by
  let p := canonicalFidelityMinimizer hΩ u φ
  let p' := canonicalFidelityMinimizer hΩ u φ'
  have hp_inf : fidelityInf Ω φ u = fidelityTerm Ω φ u p.1 p.2 :=
    fidelityInf_eq_fidelityTerm_canonical hΩ φ hu
  have hp'_inf : fidelityInf Ω φ' u = fidelityTerm Ω φ' u p'.1 p'.2 :=
    fidelityInf_eq_fidelityTerm_canonical hΩ φ' hu
  have hmin : fidelityTerm Ω φ u p.1 p.2 ≤ fidelityTerm Ω φ u p'.1 p'.2 :=
    (mem_fidelityMinimizerSet_iff_isMinOn hΩ φ hu p.1 p.2).mp
      (canonicalFidelityMinimizer_mem hΩ u φ) (Set.mem_univ p')
  have hmin' : fidelityTerm Ω φ' u p'.1 p'.2 ≤ fidelityTerm Ω φ' u p.1 p.2 :=
    (mem_fidelityMinimizerSet_iff_isMinOn hΩ φ' hu p'.1 p'.2).mp
      (canonicalFidelityMinimizer_mem hΩ u φ') (Set.mem_univ p)
  have hb := abs_fidelityTerm_feature_sub_le_of_box hΩ φ φ' hu
    (fun k => (canonicalFidelityMinimizer_abs_le hΩ φ hu k).1.trans (le_max_left _ _))
    (fun k => (canonicalFidelityMinimizer_abs_le hΩ φ hu k).2.trans (le_max_left _ _))
  have hb' := abs_fidelityTerm_feature_sub_le_of_box hΩ φ φ' hu
    (fun k => (canonicalFidelityMinimizer_abs_le hΩ φ' hu k).1.trans (le_max_right _ _))
    (fun k => (canonicalFidelityMinimizer_abs_le hΩ φ' hu k).2.trans (le_max_right _ _))
  rw [hp_inf, hp'_inf, abs_sub_le_iff]
  exact ⟨by linarith [(abs_sub_le_iff.1 hb').1], by linarith [(abs_sub_le_iff.1 hb).2]⟩

/-- On a bounded open set `Ω` with `0 < lam`, if a sequence of feature maps `φ_seq n` is
uniformly bounded in `L^∞(Ω)` and converges to `φ` in `L¹(Ω)^K`, then any sequence of global
minimisers `u n` of `reducedEnergy Ω (φ_seq n) lam` admits a subsequence converging in `L¹(Ω)^K`
to a global minimiser of `reducedEnergy Ω φ lam`. -/
theorem exists_subseq_tendsto_minimizer_of_tendsto_features
    (hΩb : Bornology.IsBounded (Ω : Set E))
    (φ_seq : ℕ → FeatureMaps E Ω K) (φ : FeatureMaps E Ω K)
    (hbdd : ∀ k : Fin K, ∃ M : ℝ, ∀ n : ℕ, ‖φ_seq n k‖ ≤ M)
    (hφ : ∀ k : Fin K,
      Tendsto (fun n ↦ ∫ x in (Ω : Set E), |φ_seq n k x - φ k x|) atTop (𝓝 0))
    {lam : ℝ} (hlam : 0 < lam)
    (u : ℕ → Fin K → TauCeti.BV volume Ω)
    (hmin : ∀ n : ℕ, ∀ v : Fin K → TauCeti.BV volume Ω,
      reducedEnergy Ω (φ_seq n) lam (u n) ≤ reducedEnergy Ω (φ_seq n) lam v) :
    ∃ u_star ∈ admissibleSet Ω K,
      (∀ v : Fin K → TauCeti.BV volume Ω,
        reducedEnergy Ω φ lam u_star ≤ reducedEnergy Ω φ lam v) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ k : Fin K, Tendsto (fun j ↦ (u (ψ j) k).toL1) atTop (𝓝 (u_star k).toL1) := by
  have hΩ : volume (Ω : Set E) ≠ ⊤ := hΩb.measure_lt_top.ne
  choose M_seq hM_seq using hbdd
  let M : Fin K → ℝ := fun k => max (max (M_seq k) ‖φ k‖) 0
  have hM_nonneg : ∀ k : Fin K, 0 ≤ M k := fun k => le_max_right _ _
  have hM_seq' : ∀ n : ℕ, ∀ k : Fin K, ‖φ_seq n k‖ ≤ M k := fun n k =>
    (hM_seq k n).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM_φ : ∀ k : Fin K, ‖φ k‖ ≤ M k := fun k =>
    (le_max_right _ _).trans (le_max_left _ _)
  let δ : ℕ → ℝ := fun n => ∑ k : Fin K, 4 * M k * ∫ x in (Ω : Set E), |φ_seq n k x - φ k x|
  have hδ_nonneg : ∀ n : ℕ, 0 ≤ δ n := fun n =>
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (by norm_num) (hM_nonneg k)) (integral_nonneg fun _ => abs_nonneg _)
  have hδ_bound : ∀ n : ℕ, ∀ {v : Fin K → TauCeti.BV volume Ω},
      v ∈ admissibleSet Ω K → |fidelityInf Ω (φ_seq n) v - fidelityInf Ω φ v| ≤ δ n := by
    intro n v hv
    refine (abs_fidelityInf_feature_sub_le hΩ (φ_seq n) φ hv).trans
      (Finset.sum_le_sum fun k _ => ?_)
    have hmax : max ‖φ_seq n k‖ ‖φ k‖ ≤ M k := max_le (hM_seq' n k) (hM_φ k)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by norm_num))
      (integral_nonneg fun _ => abs_nonneg _)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have h0 : (∑ _ : Fin K, (0 : ℝ)) = 0 := Finset.sum_const_zero
    rw [← h0]
    refine tendsto_finsetSum Finset.univ fun k _ => ?_
    simpa only [mul_zero] using (hφ k).const_mul (4 * M k)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ_tend 1 zero_lt_one
  let D : ℝ := max 1
    ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ δ)
  have hδ_le_D : ∀ n : ℕ, δ n ≤ D := by
    intro n
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' δ (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · have hlt : δ n < 1 := by
        have := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nonneg n)] at this
        exact this
      exact hlt.le.trans (le_max_left _ _)
  have hu_adm : ∀ n : ℕ, u n ∈ admissibleSet Ω K := by
    intro n
    have hle : reducedEnergy Ω (φ_seq n) lam (u n) < ⊤ :=
      (hmin n 0).trans_lt
        ((reducedEnergy_lt_top_iff (φ_seq n) lam 0).2 (zero_mem_admissibleSet Ω K))
    exact (reducedEnergy_lt_top_iff (φ_seq n) lam (u n)).1 hle
  let C : ℝ≥0∞ := ENNReal.ofReal ((fidelityInf Ω φ 0 + D) / lam)
  have htv_bdd : ∀ n : ℕ, tvRegularizer Ω (u n) ≤ C := by
    intro n
    have hle_0 : reducedEnergy Ω (φ_seq n) lam (u n) ≤ reducedEnergy Ω (φ_seq n) lam 0 :=
      hmin n 0
    rw [reducedEnergy_of_mem Ω (φ_seq n) lam (hu_adm n),
      reducedEnergy_of_mem Ω (φ_seq n) lam (zero_mem_admissibleSet Ω K),
      EReal.coe_le_coe_iff] at hle_0
    have h0_tv : tvRegularizerReal Ω (0 : Fin K → TauCeti.BV volume Ω) = 0 := by
      rw [tvRegularizerReal_def, tvRegularizer_def]
      have h0_comp : ∀ k : Fin K, TauCeti.totalVariationOn volume Ω
          ((0 : Fin K → TauCeti.BV volume Ω) k) = 0 := fun _ => by
        change TauCeti.totalVariationOn volume Ω ((0 : TauCeti.BV volume Ω) : E → ℝ) = 0
        rw [TauCeti.totalVariationOn_congr_ae TauCeti.BV.coeFn_zero, TauCeti.totalVariationOn_zero]
      rw [Finset.sum_eq_zero fun k _ => h0_comp k, ENNReal.toReal_zero]
    rw [h0_tv, mul_zero, zero_add] at hle_0
    have hfid_0 : fidelityInf Ω (φ_seq n) 0 ≤ fidelityInf Ω φ 0 + δ n := by
      have := (abs_sub_le_iff.1 (hδ_bound n (zero_mem_admissibleSet Ω K))).1
      linarith
    have htv_real : tvRegularizerReal Ω (u n) ≤ (fidelityInf Ω φ 0 + D) / lam := by
      refine (le_div_iff₀' hlam).2 ?_
      have h1 : lam * tvRegularizerReal Ω (u n) ≤ fidelityInf Ω (φ_seq n) 0 := by
        linarith [fidelityInf_nonneg (φ_seq n) (hu_adm n)]
      linarith [hδ_le_D n]
    rw [← ofReal_tvRegularizerReal Ω (u n)]
    exact ENNReal.ofReal_le_ofReal htv_real
  obtain ⟨u_star, hu_star, ψ, hψ, htend⟩ :=
    exists_subseq_tendsto_L1_of_admissible_tv_bdd hΩb hu_adm htv_bdd ENNReal.ofReal_lt_top
  refine ⟨u_star, hu_star, fun v => ?_, ψ, hψ, htend⟩
  by_cases hv : v ∈ admissibleSet Ω K
  · have hlsc : reducedEnergy Ω φ lam u_star ≤
        Filter.liminf (fun j ↦ reducedEnergy Ω φ lam (u (ψ j))) Filter.atTop :=
      reducedEnergy_le_liminf_of_tendsto_L1 hΩ φ hlam.le (fun j => hu_adm (ψ j)) htend
    have hupper : ∀ j : ℕ, reducedEnergy Ω φ lam (u (ψ j)) ≤
        ((lam * tvRegularizerReal Ω v + fidelityInf Ω φ v + 2 * δ (ψ j) : ℝ) : EReal) := by
      intro j
      have hmin_j := hmin (ψ j) v
      rw [reducedEnergy_of_mem Ω (φ_seq (ψ j)) lam (hu_adm (ψ j)),
        reducedEnergy_of_mem Ω (φ_seq (ψ j)) lam hv, EReal.coe_le_coe_iff] at hmin_j
      have hfu := (abs_sub_le_iff.1 (hδ_bound (ψ j) (hu_adm (ψ j)))).2
      have hfv := (abs_sub_le_iff.1 (hδ_bound (ψ j) hv)).1
      rw [reducedEnergy_of_mem Ω φ lam (hu_adm (ψ j)), EReal.coe_le_coe_iff]
      linarith
    have htend_rhs : Tendsto
        (fun j : ℕ ↦
          ((lam * tvRegularizerReal Ω v + fidelityInf Ω φ v + 2 * δ (ψ j) : ℝ) : EReal))
        atTop (𝓝 (reducedEnergy Ω φ lam v)) := by
      rw [reducedEnergy_of_mem Ω φ lam hv]
      refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
      have hδ_sub : Tendsto (fun j : ℕ ↦ 2 * δ (ψ j)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using (hδ_tend.comp hψ.tendsto_atTop).const_mul 2
      simpa only [add_zero] using tendsto_const_nhds.add hδ_sub
    have hlim_le : Filter.liminf (fun j ↦ reducedEnergy Ω φ lam (u (ψ j))) Filter.atTop ≤
        reducedEnergy Ω φ lam v := by
      rw [← htend_rhs.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall hupper)
    exact hlsc.trans hlim_le
  · rw [reducedEnergy_of_notMem Ω φ lam hv]
    exact le_top

/-- On a bounded open set `Ω` with `0 < lam`, if a sequence of feature maps `φ_seq n` converges
to `φ` in `L^∞(Ω)^K`, then any sequence of global minimisers `u n` of
`reducedEnergy Ω (φ_seq n) lam` admits a subsequence converging in `L¹(Ω)^K` to a global minimiser
of `reducedEnergy Ω φ lam`. -/
theorem exists_subseq_tendsto_minimizer_of_tendsto_Lp_top
    (hΩb : Bornology.IsBounded (Ω : Set E))
    (φ_seq : ℕ → FeatureMaps E Ω K) (φ : FeatureMaps E Ω K)
    (hφ : ∀ k : Fin K, Tendsto (fun n ↦ φ_seq n k) atTop (𝓝 (φ k)))
    {lam : ℝ} (hlam : 0 < lam)
    (u : ℕ → Fin K → TauCeti.BV volume Ω)
    (hmin : ∀ n : ℕ, ∀ v : Fin K → TauCeti.BV volume Ω,
      reducedEnergy Ω (φ_seq n) lam (u n) ≤ reducedEnergy Ω (φ_seq n) lam v) :
    ∃ u_star ∈ admissibleSet Ω K,
      (∀ v : Fin K → TauCeti.BV volume Ω,
        reducedEnergy Ω φ lam u_star ≤ reducedEnergy Ω φ lam v) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ k : Fin K, Tendsto (fun j ↦ (u (ψ j) k).toL1) atTop (𝓝 (u_star k).toL1) := by
  have hbdd : ∀ k : Fin K, ∃ M : ℝ, ∀ n : ℕ, ‖φ_seq n k‖ ≤ M := by
    intro k
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hφ k) 1 zero_lt_one
    refine ⟨max (‖φ k‖ + 1)
      ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩
        fun n => ‖φ_seq n k‖), fun n => ?_⟩
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' (fun m => ‖φ_seq m k‖)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    · have h1 : ‖φ_seq n k - φ k‖ < 1 := by
        simpa only [dist_eq_norm] using hN n (by omega)
      have h2 : ‖φ_seq n k‖ ≤ ‖φ k‖ + ‖φ_seq n k - φ k‖ := by
        calc ‖φ_seq n k‖ = ‖φ k + (φ_seq n k - φ k)‖ := by rw [add_sub_cancel]
          _ ≤ ‖φ k‖ + ‖φ_seq n k - φ k‖ := norm_add_le _ _
      linarith [le_max_left (‖φ k‖ + 1)
        ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩
          fun m => ‖φ_seq m k‖)]
  have hL1 : ∀ k : Fin K,
      Tendsto (fun n ↦ ∫ x in (Ω : Set E), |φ_seq n k x - φ k x|) atTop (𝓝 0) := by
    intro k
    have hle : ∀ n : ℕ, ∫ x in (Ω : Set E), |φ_seq n k x - φ k x| ≤
        (volume (Ω : Set E)).toReal * ‖φ_seq n k - φ k‖ := by
      intro n
      have hint : Integrable (fun x => |φ_seq n k x - φ k x|) (volume.restrict (Ω : Set E)) :=
        integrable_abs_lp_sub hΩb.measure_lt_top.ne (φ_seq n k) (φ k)
      calc ∫ x in (Ω : Set E), |φ_seq n k x - φ k x|
          ≤ ∫ _ in (Ω : Set E), ‖φ_seq n k - φ k‖ := by
              refine integral_mono_ae hint
                (integrableOn_const (hs := hΩb.measure_lt_top.ne)) ?_
              filter_upwards [ae_norm_le_lp_top (φ_seq n k - φ k),
                Lp.coeFn_sub (φ_seq n k) (φ k)] with x hx1 hx2
              rw [Real.norm_eq_abs] at hx1
              rw [← Pi.sub_apply, ← hx2]
              exact hx1
        _ = (volume (Ω : Set E)).toReal * ‖φ_seq n k - φ k‖ := by
              rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]
    have htend0 : Tendsto (fun n ↦ (volume (Ω : Set E)).toReal * ‖φ_seq n k - φ k‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp (hφ k)).const_mul (volume (Ω : Set E)).toReal
    exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) hle htend0
  exact exists_subseq_tendsto_minimizer_of_tendsto_features hΩb φ_seq φ hbdd hL1 hlam u hmin

/-! ### Piecewise-Constant Feature Maps and `Q`-Minimising Limits -/

/-- Construct a `BV(Ω)^K` tuple from measurable subsets `S : Fin K → Set E` of finite perimeter
in `Ω` when `volume Ω ≠ ⊤`. -/
def indicatorBV (hΩ : volume (Ω : Set E) ≠ ⊤) (S : Fin K → Set E)
    (hS : ∀ k : Fin K, MeasurableSet (S k))
    (htv : ∀ k : Fin K, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) < ⊤) :
    Fin K → TauCeti.BV volume Ω :=
  fun k => TauCeti.BV.ofFunction ((S k).indicator 1)
    (TauCeti.memBV_iff.mpr ⟨(integrableOn_const (hs := hΩ)).indicator (hS k), htv k⟩)

/-- The defining formula for `indicatorBV`. -/
theorem indicatorBV_def (hΩ : volume (Ω : Set E) ≠ ⊤) (S : Fin K → Set E)
    (hS : ∀ k : Fin K, MeasurableSet (S k))
    (htv : ∀ k : Fin K, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) < ⊤) :
    indicatorBV hΩ S hS htv = fun k => TauCeti.BV.ofFunction ((S k).indicator 1)
      (TauCeti.memBV_iff.mpr ⟨(integrableOn_const (hs := hΩ)).indicator (hS k), htv k⟩) :=
  rfl

/-- Each component of `indicatorBV` agrees almost everywhere on `Ω` with `(S k).indicator 1`. -/
theorem coeFn_indicatorBV (hΩ : volume (Ω : Set E) ≠ ⊤) (S : Fin K → Set E)
    (hS : ∀ k : Fin K, MeasurableSet (S k))
    (htv : ∀ k : Fin K, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) < ⊤) (k : Fin K) :
    (indicatorBV hΩ S hS htv k : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] (S k).indicator 1 :=
  TauCeti.BV.coeFn_ofFunction ((S k).indicator 1) _

/-- The total variation of each component of `indicatorBV` on `Ω` equals the perimeter of
`S k` in `Ω`. -/
@[simp]
theorem totalVariationOn_indicatorBV (hΩ : volume (Ω : Set E) ≠ ⊤) (S : Fin K → Set E)
    (hS : ∀ k : Fin K, MeasurableSet (S k))
    (htv : ∀ k : Fin K, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) < ⊤) (k : Fin K) :
    TauCeti.totalVariationOn volume Ω (indicatorBV hΩ S hS htv k) =
      TauCeti.totalVariationOn volume Ω ((S k).indicator 1) := by
  rw [indicatorBV, TauCeti.BV.totalVariationOn_ofFunction]

/-- When `S : Fin K → Set E` are pairwise disjoint measurable sets of finite perimeter in `Ω`,
`indicatorBV hΩ S hS htv` belongs to `admissibleSet Ω K`. -/
theorem indicatorBV_mem_admissibleSet (hΩ : volume (Ω : Set E) ≠ ⊤) (S : Fin K → Set E)
    (hS : ∀ k : Fin K, MeasurableSet (S k))
    (htv : ∀ k : Fin K, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) < ⊤)
    (hdisj : Pairwise (Disjoint on S)) :
    indicatorBV hΩ S hS htv ∈ admissibleSet Ω K := by
  refine ⟨fun k => ?_, ?_⟩
  · filter_upwards [coeFn_indicatorBV hΩ S hS htv k] with x hx
    rw [hx]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  · have hall : ∀ᵐ x ∂volume.restrict (Ω : Set E), ∀ k : Fin K,
        (indicatorBV hΩ S hS htv k : E → ℝ) x = (S k).indicator 1 x :=
      ae_all_iff.mpr fun k => coeFn_indicatorBV hΩ S hS htv k
    filter_upwards [hall] with x hx
    simp_rw [hx]
    by_cases hex : ∃ k₀ : Fin K, x ∈ S k₀
    · obtain ⟨k₀, hk₀⟩ := hex
      have hsum : ∑ k : Fin K, (S k).indicator (1 : E → ℝ) x = 1 := by
        rw [Finset.sum_eq_single k₀]
        · exact Set.indicator_of_mem hk₀ (1 : E → ℝ)
        · intro k _ hkne
          exact Set.indicator_of_notMem (Set.disjoint_right.1 (hdisj hkne) hk₀) (1 : E → ℝ)
        · intro hk₀_mem
          exact absurd (Finset.mem_univ k₀) hk₀_mem
      exact hsum.le
    · push Not at hex
      have hsum : ∑ k : Fin K, (S k).indicator (1 : E → ℝ) x = 0 :=
        Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (hex k) (1 : E → ℝ)
      linarith

/-- When each feature map `φ k` is almost everywhere two-valued on `S k` and `Ω \ S k`,
`fidelityInf Ω φ (indicatorBV hΩ S hS htv) = 0`. -/
theorem fidelityInf_eq_zero_of_piecewise_const (hΩ : volume (Ω : Set E) ≠ ⊤)
    (S : Fin K → Set E) [∀ k : Fin K, DecidablePred (· ∈ S k)]
    (hS : ∀ k : Fin K, MeasurableSet (S k))
    (htv : ∀ k : Fin K, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) < ⊤)
    (φ : FeatureMaps E Ω K) (c₁ c₂ : Fin K → ℝ)
    (hφ : ∀ k : Fin K, (φ k : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ if x ∈ S k then c₁ k else c₂ k) :
    fidelityInf Ω φ (indicatorBV hΩ S hS htv) = 0 := by
  let u := indicatorBV hΩ S hS htv
  have hu0 : ∀ k : Fin K, ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ u k x := by
    intro k
    filter_upwards [coeFn_indicatorBV hΩ S hS htv k] with x hx
    rw [hx]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hu1 : ∀ k : Fin K, ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ 1 - u k x := by
    intro k
    filter_upwards [coeFn_indicatorBV hΩ S hS htv k] with x hx
    rw [hx]
    by_cases h : x ∈ S k <;> simp [h]
  have hnonneg : 0 ≤ fidelityInf Ω φ u := by
    refine Real.sInf_nonneg ?_
    rintro y ⟨p, rfl⟩
    refine Finset.sum_nonneg fun k _ => integral_nonneg_of_ae ?_
    filter_upwards [hu0 k, hu1 k] with x hx0 hx1
    exact add_nonneg (mul_nonneg (sq_nonneg _) hx0) (mul_nonneg (sq_nonneg _) hx1)
  have hterm0 : fidelityTerm Ω φ u c₁ c₂ = 0 := by
    rw [fidelityTerm_def]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hae : (fun x => (c₁ k - φ k x) ^ 2 * u k x + (c₂ k - φ k x) ^ 2 * (1 - u k x))
        =ᵐ[volume.restrict (Ω : Set E)] fun _ => (0 : ℝ) := by
      filter_upwards [hφ k, coeFn_indicatorBV hΩ S hS htv k] with x hxφ hxu
      rw [hxφ, hxu]
      by_cases hx : x ∈ S k <;> simp [hx]
    rw [integral_congr_ae hae, integral_zero]
  have hle : fidelityInf Ω φ u ≤ 0 := by
    rw [← hterm0]
    refine csInf_le ⟨0, ?_⟩ ⟨(c₁, c₂), rfl⟩
    rintro y ⟨p, rfl⟩
    refine Finset.sum_nonneg fun k _ => integral_nonneg_of_ae ?_
    filter_upwards [hu0 k, hu1 k] with x hx0 hx1
    exact add_nonneg (mul_nonneg (sq_nonneg _) hx0) (mul_nonneg (sq_nonneg _) hx1)
  exact le_antisymm hle hnonneg

/-- When `S : Fin K → Set E` are pairwise disjoint measurable sets of zero relative perimeter in
`Ω` and `φ` is almost everywhere two-valued on `S k` and `Ω \ S k`, `reducedEnergy Ω φ lam`
vanishes at `indicatorBV`. -/
theorem reducedEnergy_eq_zero_of_zero_tv_piecewise_const (hΩ : volume (Ω : Set E) ≠ ⊤)
    (S : Fin K → Set E) [∀ k : Fin K, DecidablePred (· ∈ S k)]
    (hS : ∀ k : Fin K, MeasurableSet (S k))
    (htv0 : ∀ k : Fin K, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) = 0)
    (hdisj : Pairwise (Disjoint on S))
    (φ : FeatureMaps E Ω K) (c₁ c₂ : Fin K → ℝ)
    (hφ : ∀ k : Fin K, (φ k : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ if x ∈ S k then c₁ k else c₂ k)
    (lam : ℝ) :
    reducedEnergy Ω φ lam
      (indicatorBV hΩ S hS fun k => (htv0 k).symm ▸ ENNReal.zero_lt_top) = 0 := by
  let htv : ∀ k : Fin K, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) < ⊤ :=
    fun k => (htv0 k).symm ▸ ENNReal.zero_lt_top
  let u := indicatorBV hΩ S hS htv
  have hu : u ∈ admissibleSet Ω K := indicatorBV_mem_admissibleSet hΩ S hS htv hdisj
  have htv_u : tvRegularizer Ω u = 0 := by
    rw [tvRegularizer_def]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [totalVariationOn_indicatorBV, htv0 k]
  have htv_real : tvRegularizerReal Ω u = 0 := by
    rw [tvRegularizerReal_def, htv_u, ENNReal.toReal_zero]
  have hfid : fidelityInf Ω φ u = 0 :=
    fidelityInf_eq_zero_of_piecewise_const hΩ S hS htv φ c₁ c₂ hφ
  rw [reducedEnergy_of_mem Ω φ lam hu, htv_real, hfid, mul_zero, add_zero, EReal.coe_zero]

/-- On a bounded open set `Ω`, if there exists `u₀ ∈ admissibleSet Ω K` with
`fidelityInf Ω φ u₀ = 0` and `lam : ℕ → ℝ` satisfies `0 < lam n` and `lam n → 0`, then any
sequence of global minimisers `u n` of `reducedEnergy Ω φ (lam n)` admits a subsequence converging
in `L¹(Ω)^K` to an admissible tuple `u_star` with `fidelityInf Ω φ u_star = 0` that minimises
`tvRegularizer Ω` among all zero-fidelity admissible tuples. -/
theorem exists_subseq_tendsto_tvMinimizer_of_tendsto_zero
    (hΩb : Bornology.IsBounded (Ω : Set E)) (φ : FeatureMaps E Ω K)
    (h₀ : ∃ u₀ ∈ admissibleSet Ω K, fidelityInf Ω φ u₀ = 0)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n)
    (hlam_zero : Tendsto lam atTop (𝓝 0))
    (u : ℕ → Fin K → TauCeti.BV volume Ω)
    (hmin : ∀ n : ℕ, ∀ v : Fin K → TauCeti.BV volume Ω,
      reducedEnergy Ω φ (lam n) (u n) ≤ reducedEnergy Ω φ (lam n) v) :
    ∃ u_star ∈ admissibleSet Ω K,
      fidelityInf Ω φ u_star = 0 ∧
      (∀ v ∈ admissibleSet Ω K, fidelityInf Ω φ v = 0 →
        tvRegularizer Ω u_star ≤ tvRegularizer Ω v) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ k : Fin K, Tendsto (fun j ↦ (u (ψ j) k).toL1) atTop (𝓝 (u_star k).toL1) := by
  have hΩ : volume (Ω : Set E) ≠ ⊤ := hΩb.measure_lt_top.ne
  obtain ⟨u₀, hu₀, hfid₀⟩ := h₀
  have hu_adm : ∀ n : ℕ, u n ∈ admissibleSet Ω K := by
    intro n
    have hlt : reducedEnergy Ω φ (lam n) (u n) < ⊤ :=
      (hmin n u₀).trans_lt ((reducedEnergy_lt_top_iff φ (lam n) u₀).2 hu₀)
    exact (reducedEnergy_lt_top_iff φ (lam n) (u n)).1 hlt
  have htv_le_u₀ : ∀ n : ℕ, tvRegularizer Ω (u n) ≤ tvRegularizer Ω u₀ := by
    intro n
    have hle := hmin n u₀
    rw [reducedEnergy_of_mem Ω φ (lam n) (hu_adm n),
      reducedEnergy_of_mem Ω φ (lam n) hu₀, hfid₀, add_zero, EReal.coe_le_coe_iff] at hle
    have hmul : lam n * tvRegularizerReal Ω (u n) ≤ lam n * tvRegularizerReal Ω u₀ := by
      linarith [fidelityInf_nonneg φ (hu_adm n)]
    have hreal : tvRegularizerReal Ω (u n) ≤ tvRegularizerReal Ω u₀ :=
      (mul_le_mul_iff_right₀ (hlam_pos n)).1 hmul
    rw [← ofReal_tvRegularizerReal Ω (u n), ← ofReal_tvRegularizerReal Ω u₀]
    exact ENNReal.ofReal_le_ofReal hreal
  obtain ⟨u_star, hu_star, ψ, hψ, htend⟩ :=
    exists_subseq_tendsto_L1_of_admissible_tv_bdd hΩb hu_adm htv_le_u₀
      (tvRegularizer_lt_top Ω u₀)
  have hfid_star : fidelityInf Ω φ u_star = 0 := by
    have hnonneg : 0 ≤ fidelityInf Ω φ u_star := fidelityInf_nonneg φ hu_star
    have hfid_le : ∀ j : ℕ,
        fidelityInf Ω φ (u (ψ j)) ≤ lam (ψ j) * tvRegularizerReal Ω u₀ := by
      intro j
      have hle := hmin (ψ j) u₀
      rw [reducedEnergy_of_mem Ω φ (lam (ψ j)) (hu_adm (ψ j)),
        reducedEnergy_of_mem Ω φ (lam (ψ j)) hu₀, hfid₀, add_zero, EReal.coe_le_coe_iff] at hle
      have hmul : 0 ≤ lam (ψ j) * tvRegularizerReal Ω (u (ψ j)) :=
        mul_nonneg (hlam_pos (ψ j)).le (tvRegularizerReal_nonneg Ω (u (ψ j)))
      linarith
    have htend_fid : Tendsto (fun j ↦ fidelityInf Ω φ (u (ψ j))) atTop
        (𝓝 (fidelityInf Ω φ u_star)) :=
      tendsto_fidelityInf_of_tendsto_L1 hΩ φ (fun j => hu_adm (ψ j)) htend
    have htend_rhs : Tendsto (fun j ↦ lam (ψ j) * tvRegularizerReal Ω u₀) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (hlam_zero.comp hψ.tendsto_atTop).mul_const (tvRegularizerReal Ω u₀)
    have hle0 : fidelityInf Ω φ u_star ≤ 0 :=
      le_of_tendsto_of_tendsto htend_fid htend_rhs (Eventually.of_forall hfid_le)
    exact le_antisymm hle0 hnonneg
  refine ⟨u_star, hu_star, hfid_star, fun v hv hfid_v => ?_, ψ, hψ, htend⟩
  have htv_sub : ∀ j : ℕ, tvRegularizer Ω (u (ψ j)) ≤ tvRegularizer Ω v := by
    intro j
    have hle := hmin (ψ j) v
    rw [reducedEnergy_of_mem Ω φ (lam (ψ j)) (hu_adm (ψ j)),
      reducedEnergy_of_mem Ω φ (lam (ψ j)) hv, hfid_v, add_zero, EReal.coe_le_coe_iff] at hle
    have hmul :
        lam (ψ j) * tvRegularizerReal Ω (u (ψ j)) ≤ lam (ψ j) * tvRegularizerReal Ω v := by
      linarith [fidelityInf_nonneg φ (hu_adm (ψ j))]
    have hreal : tvRegularizerReal Ω (u (ψ j)) ≤ tvRegularizerReal Ω v :=
      (mul_le_mul_iff_right₀ (hlam_pos (ψ j))).1 hmul
    rw [← ofReal_tvRegularizerReal Ω (u (ψ j)), ← ofReal_tvRegularizerReal Ω v]
    exact ENNReal.ofReal_le_ofReal hreal
  exact (tvRegularizer_le_liminf_of_tendsto_L1 htend).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall htv_sub).frequently)

/-- When `0 ≤ lam`, the `indicatorBV` tuple associated with pairwise disjoint zero-perimeter
regions on which `φ` is almost everywhere two-valued is a global minimiser of
`reducedEnergy Ω φ lam`. -/
theorem isGlobalMinimizer_of_zero_tv_piecewise_const (hΩ : volume (Ω : Set E) ≠ ⊤)
    (S : Fin K → Set E) [∀ k : Fin K, DecidablePred (· ∈ S k)]
    (hS : ∀ k : Fin K, MeasurableSet (S k))
    (htv0 : ∀ k : Fin K, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) = 0)
    (hdisj : Pairwise (Disjoint on S))
    (φ : FeatureMaps E Ω K) (c₁ c₂ : Fin K → ℝ)
    (hφ : ∀ k : Fin K, (φ k : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ if x ∈ S k then c₁ k else c₂ k)
    {lam : ℝ} (hlam : 0 ≤ lam) (v : Fin K → TauCeti.BV volume Ω) :
    reducedEnergy Ω φ lam
      (indicatorBV hΩ S hS fun k => (htv0 k).symm ▸ ENNReal.zero_lt_top) ≤
      reducedEnergy Ω φ lam v := by
  rw [reducedEnergy_eq_zero_of_zero_tv_piecewise_const hΩ S hS htv0 hdisj φ c₁ c₂ hφ lam]
  by_cases hv : v ∈ admissibleSet Ω K
  · exact reducedEnergy_nonneg_of_mem φ hlam hv
  · rw [reducedEnergy_of_notMem Ω φ lam hv]
    exact le_top

/-- On a bounded open set `Ω`, when `φ` is almost everywhere two-valued on pairwise disjoint
measurable subsets `S : Fin K → Set E` of finite perimeter, global minimisers `u n` of
`reducedEnergy Ω φ (lam n)` for `lam n → 0⁺` converge along a subsequence in `L¹(Ω)^K` to a
`Q`-minimising zero-fidelity admissible tuple `u_star`. -/
theorem exists_subseq_tendsto_tvMinimizer_of_piecewise_const
    (hΩb : Bornology.IsBounded (Ω : Set E))
    (S : Fin K → Set E) [∀ k : Fin K, DecidablePred (· ∈ S k)]
    (hS : ∀ k : Fin K, MeasurableSet (S k))
    (htv : ∀ k : Fin K, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) < ⊤)
    (hdisj : Pairwise (Disjoint on S))
    (φ : FeatureMaps E Ω K) (c₁ c₂ : Fin K → ℝ)
    (hφ : ∀ k : Fin K, (φ k : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x ↦ if x ∈ S k then c₁ k else c₂ k)
    {lam : ℕ → ℝ} (hlam_pos : ∀ n : ℕ, 0 < lam n)
    (hlam_zero : Tendsto lam atTop (𝓝 0))
    (u : ℕ → Fin K → TauCeti.BV volume Ω)
    (hmin : ∀ n : ℕ, ∀ v : Fin K → TauCeti.BV volume Ω,
      reducedEnergy Ω φ (lam n) (u n) ≤ reducedEnergy Ω φ (lam n) v) :
    ∃ u_star ∈ admissibleSet Ω K,
      fidelityInf Ω φ u_star = 0 ∧
      (∀ v ∈ admissibleSet Ω K, fidelityInf Ω φ v = 0 →
        tvRegularizer Ω u_star ≤ tvRegularizer Ω v) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ k : Fin K, Tendsto (fun j ↦ (u (ψ j) k).toL1) atTop (𝓝 (u_star k).toL1) :=
  exists_subseq_tendsto_tvMinimizer_of_tendsto_zero hΩb φ
    ⟨indicatorBV hΩb.measure_lt_top.ne S hS htv,
      indicatorBV_mem_admissibleSet hΩb.measure_lt_top.ne S hS htv hdisj,
      fidelityInf_eq_zero_of_piecewise_const hΩb.measure_lt_top.ne S hS htv φ c₁ c₂ hφ⟩
    hlam_pos hlam_zero u hmin

end Existence

/-! ### Non-Vacuity Witness on a Bounded 2D Domain -/

/-- Non-vacuity witness on the bounded 2D open unit ball `Ω = B(0, 1) ⊂ ℝ²`: exhibits a
two-channel piecewise-constant feature map `φ` and a non-zero admissible BV tuple `u_star` with
`fidelityInf Ω φ u_star = 0` that globally minimises `reducedEnergy Ω φ lam` with zero energy
for all `0 ≤ lam`. -/
theorem exists_zeroEnergy_minimizer_witness_2D (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (Ω : ImageDomain2D) (φ : FeatureMaps (EuclideanSpace ℝ (Fin 2)) Ω 2)
      (u_star : Fin 2 → TauCeti.BV volume Ω),
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      u_star ∈ admissibleSet Ω 2 ∧
      u_star ≠ 0 ∧
      fidelityInf Ω φ u_star = 0 ∧
      reducedEnergy Ω φ lam u_star = 0 ∧
      ∀ v : Fin 2 → TauCeti.BV volume Ω,
        reducedEnergy Ω φ lam u_star ≤ reducedEnergy Ω φ lam v := by
  classical
  let Ω : ImageDomain2D := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
  have hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := hΩb.measure_lt_top.ne
  let S : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k => if k = 0 then (Ω : Set (EuclideanSpace ℝ (Fin 2))) else ∅
  have hS : ∀ k : Fin 2, MeasurableSet (S k) := by
    intro k
    fin_cases k
    · exact Ω.isOpen.measurableSet
    · exact MeasurableSet.empty
  have hdisj : Pairwise (Disjoint on S) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Function.onFun, S] at hij ⊢
  have htv0 : ∀ k : Fin 2, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) = 0 := by
    intro k
    fin_cases k
    · have hae : ((S 0).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ))
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] fun _ => (1 : ℝ) := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact Set.indicator_of_mem hx (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
      change TauCeti.totalVariationOn volume Ω ((S 0).indicator 1) = 0
      rw [TauCeti.totalVariationOn_congr_ae hae, TauCeti.totalVariationOn_const]
    · have hzero : ((S 1).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) = 0 := by
        ext x
        simp [S]
      change TauCeti.totalVariationOn volume Ω ((S 1).indicator 1) = 0
      rw [hzero, TauCeti.totalVariationOn_zero]
  let htv : ∀ k : Fin 2, TauCeti.totalVariationOn volume Ω ((S k).indicator 1) < ⊤ :=
    fun k => (htv0 k).symm ▸ ENNReal.zero_lt_top
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨by simpa using hΩb.measure_lt_top⟩
  let c₁ : Fin 2 → ℝ := fun k => if k = 0 then 3 else 0
  let c₂ : Fin 2 → ℝ := fun k => if k = 0 then 0 else -2
  let φ : FeatureMaps (EuclideanSpace ℝ (Fin 2)) Ω 2 := fun k =>
    MeasureTheory.Lp.const ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      (if k = 0 then (3 : ℝ) else (-2 : ℝ))
  have hφ : ∀ k : Fin 2,
      (φ k : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ if x ∈ S k then c₁ k else c₂ k := by
    intro k
    have hconst :
        (φ k : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
          fun _ => if k = 0 then (3 : ℝ) else (-2 : ℝ) :=
      MeasureTheory.Lp.coeFn_const ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) _
    filter_upwards [hconst, ae_restrict_mem Ω.isOpen.measurableSet] with x hcx hxΩ
    rw [hcx]
    fin_cases k <;> simp [S, c₁, c₂, hxΩ]
  let u_star := indicatorBV hΩ S hS htv
  have hu_mem : u_star ∈ admissibleSet Ω 2 := indicatorBV_mem_admissibleSet hΩ S hS htv hdisj
  have hfid : fidelityInf Ω φ u_star = 0 :=
    fidelityInf_eq_zero_of_piecewise_const hΩ S hS htv φ c₁ c₂ hφ
  have henergy : reducedEnergy Ω φ lam u_star = 0 :=
    reducedEnergy_eq_zero_of_zero_tv_piecewise_const hΩ S hS htv0 hdisj φ c₁ c₂ hφ lam
  have hmin : ∀ v : Fin 2 → TauCeti.BV volume Ω,
      reducedEnergy Ω φ lam u_star ≤ reducedEnergy Ω φ lam v :=
    isGlobalMinimizer_of_zero_tv_piecewise_const hΩ S hS htv0 hdisj φ c₁ c₂ hφ hlam
  have hne : u_star ≠ 0 := by
    intro heq
    have h0 : (u_star 0).toL1 = ((0 : Fin 2 → TauCeti.BV volume Ω) 0).toL1 := by
      rw [heq]
    have hae_eq : (u_star 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        ((0 : Fin 2 → TauCeti.BV volume Ω) 0 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      MeasureTheory.Lp.ext_iff.mp h0
    have hzero_ae : ((0 : Fin 2 → TauCeti.BV volume Ω) 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ => (0 : ℝ) :=
      TauCeti.BV.coeFn_zero
    have hae_one : (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ => (0 : ℝ) := by
      filter_upwards [hae_eq, coeFn_indicatorBV hΩ S hS htv 0, hzero_ae,
        ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hx3 hxΩ
      have h1 : (1 : ℝ) = (S 0).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
        simp [S, hxΩ]
      rw [h1, ← hx2, hx1, hx3]
    have hint_eq : (∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (1 : ℝ)) =
        ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (0 : ℝ) :=
      integral_congr_ae hae_one
    rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
      integral_zero] at hint_eq
    have hvol_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    linarith [ENNReal.toReal_pos hvol_pos.ne' hΩ]
  exact ⟨Ω, φ, u_star, hΩb, hu_mem, hne, hfid, henergy, hmin⟩

end Papers.arxiv_2302_02214

