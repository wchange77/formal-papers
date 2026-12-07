module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajmadan Lakshmanan, Alois Pichler, "Soft
   Quantization using Entropic Regularization", arXiv:2309.04428,
   https://arxiv.org/abs/2309.04428. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2309_04428.MeasureCenter

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Moments.Covariance
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Large-Regularization Global Dirac Optimality and Local Center Hessian

Formalization of the repaired large-regularization ($\lambda \to \infty$) global optimality and
local second-order stationarity results from Sections 1 and 4.3 of *Soft Quantization using
Entropic Regularization* (`arXiv:2309.04428v1`).

For $r = 2$, global Dirac optimality holds under directional $v$-sub-Gaussianity whenever
$\lambda > 2 v$ (`subgaussian_dirac_global_min`), and positive definiteness of the Hessian at the
center configuration $y_0 = (a, \dots, a)$ holds for *large* $\lambda$
($\lambda > 2 \max_{\|u\|=1} \mathrm{Cov}_P(u, u)$) rather than small $\lambda$
(`hessian_pos_of_large_lambda`, `not_isLocalMin_center_of_small_lambda`).

## Main declarations

* `Papers.arxiv_2309_04428.memLp_id_two_of_subgaussian`,
  `Papers.arxiv_2309_04428.integral_eq_of_subgaussian`,
  `Papers.arxiv_2309_04428.isMeasureCenter_two_of_subgaussian`,
  `Papers.arxiv_2309_04428.subgaussian_dirac_global_min`,
  `Papers.arxiv_2309_04428.subgaussian_softQuantValue_eq_dirac`,
  `Papers.arxiv_2309_04428.bounded_dirac_global_min`: repaired global Dirac optimality for
  $r = 2$ under directional sub-Gaussianity and bounded support.
* `Papers.arxiv_2309_04428.locationObj_fderiv_center_eq_zero`,
  `Papers.arxiv_2309_04428.deriv_locationObj_line`,
  `Papers.arxiv_2309_04428.hasDerivAt_locationObj_directional_deriv`,
  `Papers.arxiv_2309_04428.hasDerivAt_deriv_locationObj_line`,
  `Papers.arxiv_2309_04428.hessian_pos_of_large_lambda`,
  `Papers.arxiv_2309_04428.hessian_pos_of_two_mul_variance_lt`,
  `Papers.arxiv_2309_04428.not_isLocalMin_center_of_small_lambda`,
  `Papers.arxiv_2309_04428.center_not_localMin_small_lambda_counterexample`: second directional
  derivative at the center configuration and small-$\lambda$ counterexample.

## Source correspondence

* Sections 1 and 4.3 (Theorem 1.1, Eq. (4.5)): `subgaussian_dirac_global_min`,
  `subgaussian_softQuantValue_eq_dirac`, `bounded_dirac_global_min`,
  `locationObj_fderiv_center_eq_zero`, `hasDerivAt_locationObj_directional_deriv`,
  `hessian_pos_of_large_lambda`, `hessian_pos_of_two_mul_variance_lt`,
  `not_isLocalMin_center_of_small_lambda`, `center_not_localMin_small_lambda_counterexample`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2309_04428

private lemma integrable_half_dirac_add {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x y : X) (f : X → ℝ) :
    Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac x + (2 : ℝ≥0∞)⁻¹ • Measure.dirac y) :=
  ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)).add_measure
    ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero))

private lemma integral_half_dirac_add {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x y : X) (f : X → ℝ) :
    ∫ ξ, f ξ ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac x + (2 : ℝ≥0∞)⁻¹ • Measure.dirac y) =
      (2 : ℝ)⁻¹ * f x + (2 : ℝ)⁻¹ * f y := by
  rw [integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero))
      ((integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private lemma eq_dirac_of_compl_zero {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {Q : Measure X} [IsProbabilityMeasure Q] {a : X} (h0 : Q ({a}ᶜ : Set X) = 0) :
    Q = Measure.dirac a := by
  have ha1 : Q {a} = 1 := by
    have h := measure_add_measure_compl (μ := Q) (measurableSet_singleton a)
    rwa [h0, add_zero, measure_univ] at h
  ext s hs; by_cases ha : a ∈ s
  · rw [Measure.dirac_apply_of_mem ha]
    exact le_antisymm prob_le_one (ha1 ▸ measure_mono (Set.singleton_subset_iff.mpr ha))
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem ha]
    exact nonpos_iff_eq_zero.mp ((measure_mono (Set.subset_compl_singleton_iff.mpr ha)).trans_eq h0)

/-! ### Section 1: Repaired Global Dirac Optimality under Directional Sub-Gaussianity -/

section SubgaussianGlobalOptimality

/-- Directional sub-Gaussianity around `a` in a finite-dimensional real inner product space implies
`MemLp id 2 P`. -/
theorem memLp_id_two_of_subgaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {a : E} {v : ℝ≥0}
    (hSG : ∀ e : E, ‖e‖ = 1 → ProbabilityTheory.HasSubgaussianMGF (fun ξ ↦ ⟪e, ξ - a⟫_ℝ) v P) :
    MemLp id 2 P := by
  let b := stdOrthonormalBasis ℝ E
  have hcoord : ∀ i, Integrable (fun ξ : E ↦ ⟪b i, ξ - a⟫_ℝ ^ 2) P := fun i ↦ by
    have hmem : MemLp (fun ξ ↦ ⟪b i, ξ - a⟫_ℝ) 2 P := (hSG (b i) (b.orthonormal.1 i)).memLp 2
    exact ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).congr
      (ae_of_all P fun ξ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hsq : Integrable (fun ξ : E ↦ ‖ξ - a‖ ^ 2) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hcoord i).congr
      (ae_of_all P fun ξ ↦ b.sum_sq_inner_right (ξ - a))
  have heq : ((fun ξ : E ↦ ξ - a) + fun _ ↦ a) = id := funext fun ξ ↦ sub_add_cancel ξ a
  rw [← heq]; exact ((memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hsq).add (memLp_const a)

/-- Under directional sub-Gaussianity centered at `a`, the mean `∫ ξ, ξ ∂P` equals `a`. -/
theorem integral_eq_of_subgaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {a : E} {v : ℝ≥0}
    (hSG : ∀ e : E, ‖e‖ = 1 → ProbabilityTheory.HasSubgaussianMGF (fun ξ ↦ ⟪e, ξ - a⟫_ℝ) v P) :
    ∫ ξ, ξ ∂P = a := by
  have hid : Integrable (fun ξ : E ↦ ξ) P := (memLp_id_two_of_subgaussian hSG).integrable one_le_two
  have hsub : Integrable (fun ξ : E ↦ ξ - a) P := hid.sub (integrable_const a)
  let m : E := ∫ ξ, (ξ - a) ∂P; let b := stdOrthonormalBasis ℝ E
  have hm_sq : ‖m‖ ^ 2 = 0 := by
    rw [← b.sum_sq_inner_right m]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hc : ⟪b i, m⟫_ℝ = 0 := by
        dsimp only [m]; rw [← integral_inner hsub]
        exact (hSG (b i) (b.orthonormal.1 i)).integral_eq_zero
      simp [hc]
  have hm_zero : m = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hm_sq)
  rw [show m = ∫ ξ, ξ ∂P - a by dsimp only [m]; rw [integral_sub hid (integrable_const a),
    integral_const, probReal_univ, one_smul], sub_eq_zero] at hm_zero
  exact hm_zero

/-- Under directional sub-Gaussianity centered at `a`, `a` is the quadratic (`r = 2`) center of
`P`. -/
theorem isMeasureCenter_two_of_subgaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {a : E} {v : ℝ≥0}
    (hSG : ∀ e : E, ‖e‖ = 1 → ProbabilityTheory.HasSubgaussianMGF (fun ξ ↦ ⟪e, ξ - a⟫_ℝ) v P) :
    IsMeasureCenter P 2 a := by
  rw [isMeasureCenter_two_iff_integral_eq_inner (memLp_id_two_of_subgaussian hSG)]
  exact (integral_eq_of_subgaussian hSG).symm

private lemma smoothMinReal_dist_sq_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (Q : Measure E) [IsProbabilityMeasure Q] {lam : ℝ} (hlam : 0 < lam) (ξ : E) :
    0 ≤ smoothMinReal Q lam (fun η ↦ dist ξ η ^ (2 : ℝ)) := by
  rw [smoothMinReal_def]; refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam.le) ?_
  have hexp_int : Integrable (fun η : E ↦ Real.exp (-dist ξ η ^ (2 : ℝ) / lam)) Q :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all Q fun η ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg dist_nonneg _))
        hlam.le)
  have hle1 : ∫ η, Real.exp (-dist ξ η ^ (2 : ℝ) / lam) ∂Q ≤ 1 :=
    (integral_mono hexp_int (integrable_const 1) fun η ↦ Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg dist_nonneg _))
        hlam.le)).trans_eq (by simp)
  exact Real.log_nonpos (integral_exp_pos hexp_int).le hle1

/-- Repaired global Dirac optimality (`r = 2`): if `P` is directionally `v`-sub-Gaussian about `a`
and `lam > 2 * v` (`0 < lam`), then `Measure.dirac a` globally minimizes both
`freeMarginalQuantCost P · lam 2` and `fixedMarginalQuantCost P · lam 2` among all probability
measures `Q`, and strictly so whenever `Q ≠ Measure.dirac a`. -/
theorem subgaussian_dirac_global_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {a : E} {v : ℝ≥0}
    (hSG : ∀ e : E, ‖e‖ = 1 → ProbabilityTheory.HasSubgaussianMGF (fun ξ ↦ ⟪e, ξ - a⟫_ℝ) v P)
    {lam : ℝ} (hlam : 0 < lam) (hlam_v : 2 * (v : ℝ) < lam)
    (Q : Measure E) [IsProbabilityMeasure Q] :
    fixedMarginalQuantCost P (Measure.dirac a) lam 2 ≤ freeMarginalQuantCost P Q lam 2 ∧
      fixedMarginalQuantCost P (Measure.dirac a) lam 2 ≤ fixedMarginalQuantCost P Q lam 2 ∧
      (Q ≠ Measure.dirac a →
        fixedMarginalQuantCost P (Measure.dirac a) lam 2 < freeMarginalQuantCost P Q lam 2 ∧
          fixedMarginalQuantCost P (Measure.dirac a) lam 2 < fixedMarginalQuantCost P Q lam 2) := by
  have hP_sq : Integrable (fun ξ : E ↦ ‖ξ - a‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm
      ((memLp_id_two_of_subgaussian hSG).sub (memLp_const a)).aestronglyMeasurable).mp
      ((memLp_id_two_of_subgaussian hSG).sub (memLp_const a))
  let I₀ : ℝ := ∫ ξ, ‖ξ - a‖ ^ 2 ∂P
  have hdirac_val : fixedMarginalQuantCost P (Measure.dirac a) lam 2 = ENNReal.ofReal I₀ := by
    rw [fixedMarginalQuantCost_dirac_right P a hlam.le 2,
      ofReal_integral_eq_lintegral_ofReal hP_sq (ae_of_all P fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ξ ↦ by
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
        Real.rpow_two]
  suffices hmain :
      ENNReal.ofReal I₀ ≤
          ∫⁻ ξ, ENNReal.ofReal (smoothMinReal Q lam (fun η ↦ dist ξ η ^ (2 : ℝ))) ∂P ∧
        (Q ≠ Measure.dirac a → ENNReal.ofReal I₀ <
          ∫⁻ ξ, ENNReal.ofReal (smoothMinReal Q lam (fun η ↦ dist ξ η ^ (2 : ℝ))) ∂P) by
    have h1 : fixedMarginalQuantCost P (Measure.dirac a) lam 2 ≤
        freeMarginalQuantCost P Q lam 2 := by
      rw [hdirac_val, (prop_Best_1 P Q hlam zero_le_two).1]; exact hmain.1
    refine ⟨h1, h1.trans (freeMarginalQuantCost_le_fixedMarginalQuantCost P Q lam 2),
      fun hQ_ne ↦ ?_⟩
    have h1' : fixedMarginalQuantCost P (Measure.dirac a) lam 2 <
        freeMarginalQuantCost P Q lam 2 := by
      rw [hdirac_val, (prop_Best_1 P Q hlam zero_le_two).1]; exact hmain.2 hQ_ne
    exact ⟨h1', h1'.trans_le (freeMarginalQuantCost_le_fixedMarginalQuantCost P Q lam 2)⟩
  by_cases htop :
      ∫⁻ ξ, ENNReal.ofReal (smoothMinReal Q lam (fun η ↦ dist ξ η ^ (2 : ℝ))) ∂P = ⊤
  · rw [htop]; exact ⟨le_top, fun _ ↦ ENNReal.ofReal_lt_top⟩
  let K : E × E → ℝ := fun z ↦ Real.exp (-(‖z.2 - a‖ ^ 2 - 2 * ⟪z.2 - a, z.1 - a⟫_ℝ) / lam)
  have hsq_rel : ∀ ξ η : E,
      ‖ξ - η‖ ^ 2 = ‖ξ - a‖ ^ 2 + (‖η - a‖ ^ 2 - 2 * ⟪η - a, ξ - a⟫_ℝ) := fun ξ η ↦ by
    have h := norm_sub_sq_real (ξ - a) (η - a)
    rw [show (ξ - a) - (η - a) = ξ - η by abel] at h; linarith [h, real_inner_comm (η - a) (ξ - a)]
  have hK_int_Q : ∀ ξ, Integrable (fun η ↦ K (ξ, η)) Q := fun ξ ↦
    (integrable_const (Real.exp (‖ξ - a‖ ^ 2 / lam))).mono' (by fun_prop) (ae_of_all Q fun η ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by linarith [hsq_rel ξ η, sq_nonneg ‖ξ - η‖]) hlam.le))
  let g : E → ℝ := fun ξ ↦ ∫ η, K (ξ, η) ∂Q
  have hg_pos : ∀ ξ, 0 < g ξ := fun ξ ↦ integral_exp_pos (hK_int_Q ξ)
  have hg_meas : Measurable g :=
    ((by fun_prop : Continuous K).measurable.stronglyMeasurable.integral_prod_right').measurable
  have hsmin_split : ∀ ξ,
      smoothMinReal Q lam (fun η ↦ dist ξ η ^ (2 : ℝ)) = ‖ξ - a‖ ^ 2 - lam * Real.log (g ξ) := by
    intro ξ; rw [smoothMinReal_def, show (fun η : E ↦ Real.exp (-dist ξ η ^ (2 : ℝ) / lam)) =
        fun η ↦ Real.exp (-‖ξ - a‖ ^ 2 / lam) * K (ξ, η) from funext fun η ↦ by
          rw [← Real.exp_add]; congr 1; rw [dist_eq_norm, Real.rpow_two, hsq_rel ξ η]; ring,
      integral_const_mul, Real.log_mul (Real.exp_ne_zero _) (hg_pos ξ).ne', Real.log_exp]
    field_simp [hlam.ne']; ring
  let c : ℝ := (lam - 2 * (v : ℝ)) / lam ^ 2
  have hc_pos : 0 < c := div_pos (by linarith) (sq_pos_of_pos hlam)
  have hinner_P : ∀ η : E,
      ∫⁻ ξ, ENNReal.ofReal (K (ξ, η)) ∂P ≤ ENNReal.ofReal (Real.exp (-c * ‖η - a‖ ^ 2)) := by
    intro η; rcases eq_or_ne (η - a) 0 with h0 | hne0
    · rw [sub_eq_zero.mp h0]; simp [K]
    · let r : ℝ := ‖η - a‖; have hr_pos : 0 < r := norm_pos_iff.mpr hne0
      let e : E := r⁻¹ • (η - a); let t : ℝ := 2 * r / lam
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
      have hK_factor : (fun ξ : E ↦ K (ξ, η)) =
          fun ξ ↦ Real.exp (-r ^ 2 / lam) * Real.exp (t * ⟪e, ξ - a⟫_ℝ) := by
        ext ξ; dsimp [K, r, t, e]; rw [← Real.exp_add, real_inner_smul_left]; congr 1
        have hc : (2 * ‖η - a‖ / lam) * (‖η - a‖⁻¹ * ⟪η - a, ξ - a⟫_ℝ) =
            2 * ⟪η - a, ξ - a⟫_ℝ / lam := by field_simp [hr_pos.ne', hlam.ne']
        rw [show -(‖η - a‖ ^ 2 - 2 * ⟪η - a, ξ - a⟫_ℝ) / lam =
            -‖η - a‖ ^ 2 / lam + 2 * ⟪η - a, ξ - a⟫_ℝ / lam by ring, hc]
      rw [← ofReal_integral_eq_lintegral_ofReal (hK_factor ▸ ((hSG e he).integrable_exp_mul
          t).const_mul _) (ae_of_all P fun _ ↦ (Real.exp_pos _).le), hK_factor, integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc Real.exp (-r ^ 2 / lam) * mgf (fun ξ ↦ ⟪e, ξ - a⟫_ℝ) P t
          ≤ Real.exp (-r ^ 2 / lam) * Real.exp ((v : ℝ) * t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left ((hSG e he).mgf_le t) (Real.exp_pos _).le
        _ = Real.exp (-c * ‖η - a‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; dsimp [c, t, r]; field_simp [hlam.ne']; ring
  have htonelli :
      ∫⁻ ξ, ENNReal.ofReal (g ξ) ∂P ≤ ∫⁻ η, ENNReal.ofReal (Real.exp (-c * ‖η - a‖ ^ 2)) ∂Q := by
    dsimp only [g]
    simp_rw [fun ξ ↦ ofReal_integral_eq_lintegral_ofReal (hK_int_Q ξ)
      (ae_of_all Q fun _ ↦ (Real.exp_pos _).le)]
    rw [lintegral_lintegral_swap (f := fun ξ η ↦ ENNReal.ofReal (K (ξ, η)))
      (by fun_prop : Continuous K).measurable.ennreal_ofReal.aemeasurable]
    exact lintegral_mono hinner_P
  have hexp_int_Q : Integrable (fun η : E ↦ Real.exp (-c * ‖η - a‖ ^ 2)) Q :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all Q fun η ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_pos.le) (sq_nonneg _))
  have hexp_Q_le1 : ∫ η, Real.exp (-c * ‖η - a‖ ^ 2) ∂Q ≤ 1 :=
    (integral_mono hexp_int_Q (integrable_const 1) fun η ↦ Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_pos.le) (sq_nonneg _))).trans_eq (by simp)
  have hg_int_P : Integrable g P :=
    (lintegral_ofReal_ne_top_iff_integrable hg_meas.aestronglyMeasurable
      (ae_of_all P fun ξ ↦ (hg_pos ξ).le)).mp (ne_top_of_le_ne_top ENNReal.one_ne_top
      (htonelli.trans (by rw [← ofReal_integral_eq_lintegral_ofReal hexp_int_Q
        (ae_of_all Q fun _ ↦ (Real.exp_pos _).le)]; exact ENNReal.ofReal_le_one.mpr hexp_Q_le1)))
  have hg_int_le : ∫ ξ, g ξ ∂P ≤ ∫ η, Real.exp (-c * ‖η - a‖ ^ 2) ∂Q := by
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le),
      ofReal_integral_eq_lintegral_ofReal hg_int_P (ae_of_all P fun ξ ↦ (hg_pos ξ).le),
      ofReal_integral_eq_lintegral_ofReal hexp_int_Q (ae_of_all Q fun _ ↦ (Real.exp_pos _).le)]
    exact htonelli
  have hsmin_int : Integrable (fun ξ ↦ smoothMinReal Q lam (fun η ↦ dist ξ η ^ (2 : ℝ))) P := by
    refine (lintegral_ofReal_ne_top_iff_integrable ?_
      (ae_of_all P (smoothMinReal_dist_sq_nonneg Q hlam))).mp htop
    refine Measurable.aestronglyMeasurable ?_; simp_rw [hsmin_split]
    exact (((continuous_id.sub continuous_const).norm.pow 2).measurable.sub
      ((hg_meas.log).const_mul lam))
  have hlog_int : Integrable (fun ξ ↦ Real.log (g ξ)) P := by
    rw [show (fun ξ ↦ Real.log (g ξ)) =
      fun ξ ↦ lam⁻¹ * (‖ξ - a‖ ^ 2 - smoothMinReal Q lam (fun η ↦ dist ξ η ^ (2 : ℝ))) from
      funext fun ξ ↦ by rw [hsmin_split ξ]; field_simp [hlam.ne']; ring]
    exact (hP_sq.sub hsmin_int).const_mul _
  have hlog_int_le : ∫ ξ, Real.log (g ξ) ∂P ≤ (∫ ξ, g ξ ∂P) - 1 :=
    (integral_mono hlog_int (hg_int_P.sub (integrable_const 1)) fun ξ ↦
      Real.log_le_sub_one_of_pos (hg_pos ξ)).trans_eq (by
      simp only [Pi.sub_apply]
      rw [integral_sub hg_int_P (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
        one_mul])
  rw [← ofReal_integral_eq_lintegral_ofReal hsmin_int
      (ae_of_all P (smoothMinReal_dist_sq_nonneg Q hlam)),
    show ∫ ξ, smoothMinReal Q lam (fun η ↦ dist ξ η ^ (2 : ℝ)) ∂P =
        I₀ - lam * ∫ ξ, Real.log (g ξ) ∂P from by
      simp_rw [hsmin_split]; rw [integral_sub hP_sq (hlog_int.const_mul lam), integral_const_mul]]
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨ENNReal.ofReal_le_ofReal (by nlinarith), fun hQ_ne ↦ ?_⟩
  have hexp_Q_lt1 : ∫ η, Real.exp (-c * ‖η - a‖ ^ 2) ∂Q < 1 := by
    let f : E → ℝ := fun η ↦ 1 - Real.exp (-c * ‖η - a‖ ^ 2)
    have hf_supp : Function.support f = ({a}ᶜ : Set E) := by
      ext η; simp [f, sub_eq_zero, eq_comm (a := (1 : ℝ)), hc_pos.ne']
    have hf_pos : 0 < ∫ η, f η ∂Q :=
      (integral_pos_iff_support_of_nonneg_ae (ae_of_all Q fun η ↦ sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_pos.le)
          (sq_nonneg ‖η - a‖))) : (0 : E → ℝ) ≤ᵐ[Q] f)
        ((integrable_const 1).sub hexp_int_Q)).mpr
        (by rw [hf_supp]; exact pos_iff_ne_zero.mpr fun h0 ↦ hQ_ne (eq_dirac_of_compl_zero h0))
    have hf_val : ∫ η, f η ∂Q = 1 - ∫ η, Real.exp (-c * ‖η - a‖ ^ 2) ∂Q := by
      rw [integral_sub (integrable_const 1) hexp_int_Q, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    linarith
  have hstrict_real : I₀ < I₀ - lam * ∫ ξ, Real.log (g ξ) ∂P := by
    have h1 : ∫ ξ, Real.log (g ξ) ∂P < 0 := by linarith
    nlinarith
  exact (ENNReal.ofReal_lt_ofReal_iff (hI₀_nn.trans_lt hstrict_real)).mpr hstrict_real

/-- For `1 ≤ m` and `2 * (v : ℝ) < lam` (`0 < lam`), the soft quantization value of a
directionally `v`-sub-Gaussian measure centered at `a` equals the Dirac cost at `a`, and
`Measure.dirac a` is the unique probability measure achieving cost `≤ fixedMarginalQuantCost P
(Measure.dirac a) lam 2`. -/
theorem subgaussian_softQuantValue_eq_dirac {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {a : E} {v : ℝ≥0}
    (hSG : ∀ e : E, ‖e‖ = 1 → ProbabilityTheory.HasSubgaussianMGF (fun ξ ↦ ⟪e, ξ - a⟫_ℝ) v P)
    {lam : ℝ} (hlam : 0 < lam) (hlam_v : 2 * (v : ℝ) < lam) {m : ℕ} (hm : 1 ≤ m) :
    softQuantValue P m lam 2 = fixedMarginalQuantCost P (Measure.dirac a) lam 2 ∧
      ∀ (Q : Measure E) [IsProbabilityMeasure Q],
        fixedMarginalQuantCost P Q lam 2 ≤ fixedMarginalQuantCost P (Measure.dirac a) lam 2 →
          Q = Measure.dirac a := by
  refine ⟨le_antisymm (softQuantValue_le (isFinSupportedProb_dirac hm a) lam 2) ?_, ?_⟩
  · rw [softQuantValue_def]; refine le_iInf₂ fun Q hQ ↦ ?_
    have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
    exact (subgaussian_dirac_global_min hSG hlam hlam_v Q).2.1
  · intro Q _ hle; by_contra hne
    exact ((subgaussian_dirac_global_min hSG hlam hlam_v Q).2.2 hne).2.not_ge hle

/-- Bounded-support specialization of `subgaussian_dirac_global_min`: if `‖ξ - a‖ ≤ R` `P`-a.e.,
`∫ ξ, ξ ∂P = a`, and `2 * R ^ 2 < lam`, then `Measure.dirac a` strictly globally minimizes
`fixedMarginalQuantCost P · lam 2` and `freeMarginalQuantCost P · lam 2`. -/
theorem bounded_dirac_global_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] {a : E} {R : ℝ}
    (hR : ∀ᵐ ξ ∂P, ‖ξ - a‖ ≤ R) (hmean : ∫ ξ, ξ ∂P = a)
    {lam : ℝ} (hlam : 2 * R ^ 2 < lam)
    (Q : Measure E) [IsProbabilityMeasure Q] :
    fixedMarginalQuantCost P (Measure.dirac a) lam 2 ≤ freeMarginalQuantCost P Q lam 2 ∧
      fixedMarginalQuantCost P (Measure.dirac a) lam 2 ≤ fixedMarginalQuantCost P Q lam 2 ∧
      (Q ≠ Measure.dirac a →
        fixedMarginalQuantCost P (Measure.dirac a) lam 2 < freeMarginalQuantCost P Q lam 2 ∧
          fixedMarginalQuantCost P (Measure.dirac a) lam 2 < fixedMarginalQuantCost P Q lam 2) := by
  have hR_nn : 0 ≤ R := by obtain ⟨ξ₀, hξ₀⟩ := hR.exists; exact (norm_nonneg (ξ₀ - a)).trans hξ₀
  let Rnn : ℝ≥0 := ⟨R, hR_nn⟩; let v : ℝ≥0 := Rnn ^ 2
  have hv_lt : 2 * (v : ℝ) < lam := by rwa [show (v : ℝ) = R ^ 2 by dsimp [v, Rnn]; norm_cast]
  have hsub_int : Integrable (fun ξ : E ↦ ξ - a) P :=
    (integrable_const R).mono' (by fun_prop) (by filter_upwards [hR] with ξ hξ; exact hξ)
  have hSG : ∀ e : E, ‖e‖ = 1 →
      ProbabilityTheory.HasSubgaussianMGF (fun ξ ↦ ⟪e, ξ - a⟫_ℝ) v P := by
    intro e he
    have hae : ∀ᵐ ξ ∂P, ⟪e, ξ - a⟫_ℝ ∈ Set.Icc (-R) R := by
      filter_upwards [hR] with ξ hξ
      exact abs_le.mp ((abs_real_inner_le_norm e (ξ - a)).trans (by rw [he, one_mul]; exact hξ))
    have hzero : ∫ ξ, ⟪e, ξ - a⟫_ℝ ∂P = 0 := by
      rw [integral_inner hsub_int, integral_sub
          ((hsub_int.add (integrable_const a)).congr (ae_of_all P fun ξ ↦ sub_add_cancel ξ a))
          (integrable_const a),
        integral_const, probReal_univ, one_smul, hmean, sub_self, inner_zero_right]
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (by fun_prop) hae hzero
    rwa [show (‖R - (-R)‖₊ / 2) ^ 2 = v by
      ext; simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, v, Rnn]
      rw [show R - (-R) = 2 * R by ring, Real.norm_of_nonneg (by linarith),
        mul_div_cancel_left₀ R two_ne_zero]; rfl] at hsg
  exact subgaussian_dirac_global_min hSG (by nlinarith [sq_nonneg R]) hv_lt Q

end SubgaussianGlobalOptimality

/-! ### Section 2: Repaired Local Hessian at the Center Configuration -/

section LocalHessianAtCenter

private lemma exists_pos_weight_of_sum_eq_one {m : ℕ} {p : Fin m → ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) : ∃ j, 0 < p j := by
  by_contra! h
  linarith [Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ le_antisymm (h j) (hp_nonneg j)]

private lemma weightedSoftmin_const_eq_one {m : ℕ} {p : Fin m → ℝ}
    (hp_sum : ∑ j, p j = 1) (lam c : ℝ) (j : Fin m) :
    weightedSoftmin p lam (fun _ ↦ c) j = 1 := by
  rw [weightedSoftmin_apply, ← Finset.sum_mul, hp_sum, one_mul, div_self (Real.exp_pos _).ne']

/-- At `y₀ = fun _ ↦ a` (`a = ∫ ξ, ξ ∂P`), the expected gradient of `locationObj P p lam 2`
vanishes and `HasFDerivAt (locationObj P p lam 2) 0 (fun _ ↦ a)`. -/
theorem locationObj_fderiv_center_eq_zero {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure E} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    {p : Fin m → ℝ} (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1)
    {lam : ℝ} (hlam : 0 < lam) :
    let a : E := ∫ ξ, ξ ∂P
    (∫ ξ, locationPointwiseGradTwo p lam ξ (fun _ : Fin m ↦ a) ∂P) = 0 ∧
      HasFDerivAt (locationObj P p lam 2) (0 : (Fin m → E) →L[ℝ] ℝ) (fun _ : Fin m ↦ a) := by
  intro a
  have hp_pos := exists_pos_weight_of_sum_eq_one hp_nonneg hp_sum
  have hP_sq : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hP
  have hid_int : Integrable (fun ξ : E ↦ ξ) P := hP.integrable one_le_two
  have hgrad_zero : (∫ ξ, locationPointwiseGradTwo p lam ξ (fun _ : Fin m ↦ a) ∂P) = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [locationObj_fderiv_apply hp_nonneg hp_pos hP_sq (fun _ : Fin m ↦ a) v, zero_apply]
    have hpt : ∀ ξ : E, locationPointwiseGradTwo p lam ξ (fun _ : Fin m ↦ a) v =
        2 * ⟪a - ξ, ∑ j, p j • v j⟫_ℝ := fun ξ ↦ by
      rw [locationPointwiseGradTwo_apply]; simp only [weightedSoftmin_const_eq_one hp_sum, mul_one]
      simp_rw [show ∀ j : Fin m, p j * (2 * ⟪a - ξ, v j⟫_ℝ) = 2 * ⟪a - ξ, p j • v j⟫_ℝ from
        fun j ↦ by rw [real_inner_smul_right]; ring, ← Finset.mul_sum, ← inner_sum]
    simp_rw [hpt]
    have hsub : Integrable (fun ξ : E ↦ a - ξ) P := (integrable_const a).sub hid_int
    have hzero : ∫ ξ : E, (a - ξ) ∂P = 0 := by
      rw [integral_sub (integrable_const a) hid_int, integral_const, probReal_univ, one_smul,
        sub_self]
    rw [integral_const_mul, show (fun ξ : E ↦ ⟪a - ξ, ∑ j, p j • v j⟫_ℝ) =
        fun ξ ↦ ⟪∑ j, p j • v j, a - ξ⟫_ℝ from funext fun ξ ↦ real_inner_comm _ _,
      integral_inner hsub, hzero, inner_zero_right, mul_zero]
  refine ⟨hgrad_zero, ?_⟩; rw [← hgrad_zero]
  exact hasFDerivAt_locationObj_two hlam hp_nonneg hp_pos hP_sq (fun _ : Fin m ↦ a)

/-- Relating the directional derivative of `t ↦ locationObj P p lam 2 (y₀ + t • v)` to the
integral Fréchet derivative along the line. -/
theorem deriv_locationObj_line {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure E} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    {p : Fin m → ℝ} (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1)
    {lam : ℝ} (hlam : 0 < lam) (y₀ v : Fin m → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ locationObj P p lam 2 (y₀ + s • v))
        ((∫ ξ, locationPointwiseGradTwo p lam ξ (y₀ + t • v) ∂P) v) t ∧
      deriv (fun s : ℝ ↦ locationObj P p lam 2 (y₀ + s • v)) t =
        (∫ ξ, locationPointwiseGradTwo p lam ξ (y₀ + t • v) ∂P) v := by
  have hp_pos := exists_pos_weight_of_sum_eq_one hp_nonneg hp_sum
  have hP_sq : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hP
  have hline : HasDerivAt (fun s : ℝ ↦ y₀ + s • v) v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v |>.const_add y₀
  have hcomp :=
    (hasFDerivAt_locationObj_two hlam hp_nonneg hp_pos hP_sq (y₀ + t • v)).comp_hasDerivAt t hline
  exact ⟨hcomp, hcomp.deriv⟩

private noncomputable def lineW {m : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (p : Fin m → ℝ) (lam : ℝ) (a : E) (v : Fin m → E) (t : ℝ) (ξ : E) (j : Fin m) : ℝ :=
  p j * weightedSoftmin p lam (fun k ↦ ‖ξ - (a + t • v k)‖ ^ 2) j

private noncomputable def lineDx {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (v : Fin m → E) (t : ℝ) (ξ : E) (k : Fin m) : ℝ :=
  2 * ⟪a + t • v k - ξ, v k⟫_ℝ

private noncomputable def lineF' {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin m → ℝ) (lam : ℝ) (a : E) (v : Fin m → E) (t : ℝ) (ξ : E) : ℝ :=
  ∑ j, lineW p lam a v t ξ j * (2 * ‖v j‖ ^ 2) - (1 / lam) *
    ∑ j, lineW p lam a v t ξ j *
      (lineDx a v t ξ j - ∑ k, lineW p lam a v t ξ k * lineDx a v t ξ k) ^ 2

private lemma locationPointwiseGradTwo_line_deriv_and_bound {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : Fin m → ℝ} (hp_nonneg : ∀ j, 0 ≤ p j)
    (hp_sum : ∑ j, p j = 1) {lam : ℝ} (hlam : 0 < lam) (a : E) (v : Fin m → E) :
    let y₀ : Fin m → E := fun _ ↦ a; let Mv : ℝ := ∑ j, ‖v j‖
    (∀ ξ t, HasDerivAt (fun (s : ℝ) ↦ locationPointwiseGradTwo p lam ξ (y₀ + s • v) v)
        (lineF' p lam a v t ξ) t) ∧
      (∀ ξ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖lineF' p lam a v t ξ‖ ≤
          2 * Mv ^ 2 + (1 / lam) * (32 * Mv ^ 4 + 32 * Mv ^ 2 * ‖ξ - a‖ ^ 2)) ∧
      (∀ t : ℝ, Continuous (fun ξ ↦ locationPointwiseGradTwo p lam ξ (y₀ + t • v) v)) := by
  intro y₀ Mv
  have hp_pos := exists_pos_weight_of_sum_eq_one hp_nonneg hp_sum
  have hF_eq : ∀ (t : ℝ) (ξ : E), locationPointwiseGradTwo p lam ξ (y₀ + t • v) v =
      ∑ j, lineW p lam a v t ξ j * lineDx a v t ξ j := fun t ξ ↦ by
    rw [locationPointwiseGradTwo_apply]; simp [lineW, lineDx, y₀, Pi.add_apply, Pi.smul_apply]
  have hS_pos : ∀ (t : ℝ) (ξ : E), 0 < ∑ k, p k * Real.exp (-‖ξ - (a + t • v k)‖ ^ 2 / lam) :=
    fun t ξ ↦ sum_mul_exp_pos hp_nonneg hp_pos lam _
  have hw_nn : ∀ t ξ j, 0 ≤ lineW p lam a v t ξ j := fun t ξ j ↦
    mul_nonneg (hp_nonneg j) (weightedSoftmin_nonneg hp_nonneg lam _ j)
  have hw_sum : ∀ t ξ, ∑ j, lineW p lam a v t ξ j = 1 := fun t ξ ↦
    sum_mul_weightedSoftmin_eq_one (hS_pos t ξ)
  have hx_deriv : ∀ ξ k t, HasDerivAt (fun s ↦ ‖ξ - (a + s • v k)‖ ^ 2) (lineDx a v t ξ k) t :=
    fun ξ k t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (a - ξ) + s • v k) (v k) t := by
        simpa only [one_smul] using (hasDerivAt_id' t).smul_const (v k) |>.const_add (a - ξ)
      rw [show (fun s : ℝ ↦ ‖ξ - (a + s • v k)‖ ^ 2) = fun s ↦ ‖(a - ξ) + s • v k‖ ^ 2 from
        funext fun s ↦ by rw [norm_sub_rev, sub_add_eq_add_sub]]
      exact h1.norm_sq.congr_deriv (by
        dsimp only [lineDx]; rw [sub_add_eq_add_sub, real_inner_comm (v k)])
  have hdx_deriv : ∀ ξ k t, HasDerivAt (fun s ↦ lineDx a v s ξ k) (2 * ‖v k‖ ^ 2) t :=
    fun ξ k t ↦ by
      rw [show (fun s ↦ lineDx a v s ξ k) = fun s ↦ 2 * ⟪a - ξ, v k⟫_ℝ + (2 * ‖v k‖ ^ 2) * s from
        funext fun s ↦ by dsimp only [lineDx]; rw [show a + s • v k - ξ = (a - ξ) + s • v k by
          abel, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring]
      simpa using ((hasDerivAt_id' t).const_mul (2 * ‖v k‖ ^ 2)).const_add (2 * ⟪a - ξ, v k⟫_ℝ)
  have hw_deriv : ∀ ξ j t, HasDerivAt (fun s ↦ lineW p lam a v s ξ j)
      (-(1 / lam) * lineW p lam a v t ξ j *
        (lineDx a v t ξ j - ∑ k, lineW p lam a v t ξ k * lineDx a v t ξ k)) t := by
    intro ξ j t
    let u : ℝ → Fin m → ℝ := fun s k ↦ p k * Real.exp (-‖ξ - (a + s • v k)‖ ^ 2 / lam)
    let S : ℝ → ℝ := fun s ↦ ∑ k, u s k
    have hu_d : ∀ k, HasDerivAt (fun s ↦ u s k) ((-lam⁻¹) * u t k * lineDx a v t ξ k) t := fun k ↦
      (((hx_deriv ξ k t).neg.div_const lam).exp.const_mul (p k)).congr_deriv (by
        dsimp only [u]
        change p k * (Real.exp (-‖ξ - (a + t • v k)‖ ^ 2 / lam) * (-lineDx a v t ξ k / lam)) = _
        ring)
    rw [show (fun s ↦ lineW p lam a v s ξ j) = fun s ↦ u s j / S s from
      funext fun s ↦ by dsimp only [lineW, u, S]; rw [weightedSoftmin_apply]; ring]
    refine ((hu_d j).div (HasDerivAt.fun_sum fun k _ ↦ hu_d k) (hS_pos t ξ).ne').congr_deriv ?_
    dsimp only [lineW]
    simp_rw [show ∀ k, p k * weightedSoftmin p lam (fun r ↦ ‖ξ - (a + t • v r)‖ ^ 2) k =
        u t k / S t from fun k ↦ by rw [weightedSoftmin_apply]; dsimp only [u, S]; ring]
    have hS_ne : S t ≠ 0 := (hS_pos t ξ).ne'
    have hfact : ∑ k, -lam⁻¹ * u t k * lineDx a v t ξ k =
        -lam⁻¹ * ∑ k, u t k * lineDx a v t ξ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hrhs : ∑ k, (u t k / S t) * lineDx a v t ξ k =
        (∑ k, u t k * lineDx a v t ξ k) / S t := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hfact, hrhs, show (∑ i, u t i) = S t from rfl]
    field_simp [hS_ne, hlam.ne']; ring
  refine ⟨fun ξ t ↦ ?_, fun ξ t ht ↦ ?_, fun t ↦ ?_⟩
  · let μ := ∑ k, lineW p lam a v t ξ k * lineDx a v t ξ k
    rw [show (fun (s : ℝ) ↦ locationPointwiseGradTwo p lam ξ (y₀ + s • v) v) =
        fun s ↦ ∑ j, lineW p lam a v s ξ j * lineDx a v s ξ j from funext fun s ↦ hF_eq s ξ]
    refine (HasDerivAt.fun_sum fun j _ ↦ (hw_deriv ξ j t).mul (hdx_deriv ξ j t)).congr_deriv ?_
    have hcross : ∑ j, lineW p lam a v t ξ j * (lineDx a v t ξ j - μ) * μ = 0 := by
      rw [← Finset.sum_mul, show ∑ j, lineW p lam a v t ξ j * (lineDx a v t ξ j - μ) = 0 by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
        dsimp only [μ]; ring, zero_mul]
    have hdiff : ∑ j, lineW p lam a v t ξ j * (lineDx a v t ξ j - μ) * lineDx a v t ξ j =
        ∑ j, lineW p lam a v t ξ j * (lineDx a v t ξ j - μ) ^ 2 := by
      linarith [show ∑ j, lineW p lam a v t ξ j * (lineDx a v t ξ j - μ) * lineDx a v t ξ j -
        ∑ j, lineW p lam a v t ξ j * (lineDx a v t ξ j - μ) ^ 2 = 0 from by
          rw [← Finset.sum_sub_distrib]
          simpa only [← hcross] using Finset.sum_congr rfl fun j _ ↦ by ring]
    rw [Finset.sum_add_distrib, show ∑ j, -(1 / lam) * lineW p lam a v t ξ j *
        (lineDx a v t ξ j - μ) * lineDx a v t ξ j =
      -(1 / lam) * ∑ j, lineW p lam a v t ξ j * (lineDx a v t ξ j - μ) ^ 2 from by
      rw [← hdiff, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    dsimp only [lineF', μ]; ring
  · have hv_le : ∀ j, ‖v j‖ ≤ Mv := fun j ↦
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (v k)) (Finset.mem_univ j)
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    let B : ℝ := 2 * Mv ^ 2 + 2 * Mv * ‖ξ - a‖
    have hdx_bd : ∀ j, |lineDx a v t ξ j| ≤ B := fun j ↦ by
      dsimp only [lineDx, B]
      rw [show a + t • v j - ξ = t • v j - (ξ - a) by abel, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      calc |2 * (t * ‖v j‖ ^ 2 - ⟪ξ - a, v j⟫_ℝ)|
          ≤ 2 * (|t| * ‖v j‖ ^ 2 + |⟪ξ - a, v j⟫_ℝ|) := by
            rw [abs_mul, abs_of_pos two_pos]; gcongr
            exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v j‖)])
        _ ≤ 2 * (1 * Mv ^ 2 + ‖ξ - a‖ * Mv) := by
            gcongr; · exact hv_le j
            · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hv_le j)
                (norm_nonneg _))
        _ = 2 * Mv ^ 2 + 2 * Mv * ‖ξ - a‖ := by ring
    let μ := ∑ k, lineW p lam a v t ξ k * lineDx a v t ξ k
    have hμ_bd : |μ| ≤ B := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ show |lineW p lam a v t ξ k * lineDx a v t ξ k| ≤
        lineW p lam a v t ξ k * B from by
          rw [abs_mul, abs_of_nonneg (hw_nn t ξ k)]
          exact mul_le_mul_of_nonneg_left (hdx_bd k) (hw_nn t ξ k)).trans_eq
        (by rw [← Finset.sum_mul, hw_sum t ξ, one_mul]))
    have hvar_bd : 0 ≤ ∑ j, lineW p lam a v t ξ j * (lineDx a v t ξ j - μ) ^ 2 ∧
        ∑ j, lineW p lam a v t ξ j * (lineDx a v t ξ j - μ) ^ 2 ≤
          32 * Mv ^ 4 + 32 * Mv ^ 2 * ‖ξ - a‖ ^ 2 := by
      refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn t ξ j) (sq_nonneg _), ?_⟩
      have hterm : ∀ j, (lineDx a v t ξ j - μ) ^ 2 ≤ 32 * Mv ^ 4 + 32 * Mv ^ 2 * ‖ξ - a‖ ^ 2 :=
        fun j ↦ by
          have hab : |lineDx a v t ξ j - μ| ≤ 2 * B := (abs_sub _ _).trans (by
            linarith [hdx_bd j, hμ_bd])
          have hsq : (lineDx a v t ξ j - μ) ^ 2 ≤ (2 * B) ^ 2 := by
            rw [← sq_abs (lineDx a v t ξ j - μ)]
            exact sq_le_sq' (by linarith [abs_nonneg (lineDx a v t ξ j - μ), hab]) hab
          dsimp only [B] at hsq; nlinarith [sq_nonneg (2 * Mv ^ 2 - 2 * Mv * ‖ξ - a‖)]
      exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j)
        (hw_nn t ξ j)).trans_eq (by rw [← Finset.sum_mul, hw_sum t ξ, one_mul])
    have hfirst_bd : 0 ≤ ∑ j, lineW p lam a v t ξ j * (2 * ‖v j‖ ^ 2) ∧
        ∑ j, lineW p lam a v t ξ j * (2 * ‖v j‖ ^ 2) ≤ 2 * Mv ^ 2 :=
      ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn t ξ j) (by positivity),
        (Finset.sum_le_sum fun j _ ↦ show lineW p lam a v t ξ j * (2 * ‖v j‖ ^ 2) ≤
          lineW p lam a v t ξ j * (2 * Mv ^ 2) from
          mul_le_mul_of_nonneg_left (by gcongr; exact hv_le j) (hw_nn t ξ j)).trans_eq
          (by rw [← Finset.sum_mul, hw_sum t ξ, one_mul])⟩
    rw [Real.norm_eq_abs, abs_le]; dsimp only [lineF']
    have h1n := mul_le_mul_of_nonneg_left hvar_bd.2 (div_nonneg zero_le_one hlam.le)
    have h2nn := mul_nonneg (div_nonneg zero_le_one hlam.le) hvar_bd.1
    have hmv : 0 ≤ 2 * Mv ^ 2 := by positivity
    constructor <;> linarith [hfirst_bd.1, hfirst_bd.2]
  · rw [show (fun ξ ↦ locationPointwiseGradTwo p lam ξ (y₀ + t • v) v) =
        fun ξ ↦ ∑ j, lineW p lam a v t ξ j * lineDx a v t ξ j from funext fun ξ ↦ hF_eq t ξ]
    refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ (by simp only [lineDx]; fun_prop)
    exact continuous_const.mul (Continuous.div (Real.continuous_exp.comp (by fun_prop))
      (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
        (Real.continuous_exp.comp (by fun_prop))) fun ξ ↦ (hS_pos t ξ).ne')

/-- Exact second directional derivative at `y₀ = fun _ ↦ a` (`a = ∫ ξ, ξ ∂P`):
`t ↦ (∫ ξ, locationPointwiseGradTwo p lam ξ (y₀ + t • v) ∂P) v` has derivative at `0` equal to
`2 * ‖vbar‖^2 + 2 * ∑ j, p j * (‖v j - vbar‖^2 - (2 / lam) * cov(v j - vbar, v j - vbar))`,
where `vbar = ∑ j, p j • v j`. -/
theorem hasDerivAt_locationObj_directional_deriv {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure E} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    {p : Fin m → ℝ} (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1)
    {lam : ℝ} (hlam : 0 < lam) (v : Fin m → E) :
    let a : E := ∫ ξ, ξ ∂P; let y₀ : Fin m → E := fun _ ↦ a; let vbar : E := ∑ j, p j • v j
    HasDerivAt (fun t : ℝ ↦ (∫ ξ, locationPointwiseGradTwo p lam ξ (y₀ + t • v) ∂P) v)
      (2 * ‖vbar‖ ^ 2 + 2 * ∑ j, p j * (‖v j - vbar‖ ^ 2 -
        (2 / lam) * ProbabilityTheory.covarianceBilin P (v j - vbar) (v j - vbar))) 0 := by
  intro a y₀ vbar
  have hp_pos := exists_pos_weight_of_sum_eq_one hp_nonneg hp_sum
  have hP_sq : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hP
  obtain ⟨hF_deriv, hbound_le, hF_cont⟩ :=
    locationPointwiseGradTwo_line_deriv_and_bound hp_nonneg hp_sum hlam a v
  let Mv : ℝ := ∑ j, ‖v j‖
  have hP_sub_sq : Integrable (fun ξ : E ↦ ‖ξ - a‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hP.sub (memLp_const a)).aestronglyMeasurable).mp
      (hP.sub (memLp_const a))
  have hbound_int : Integrable (fun ξ ↦
      2 * Mv ^ 2 + (1 / lam) * (32 * Mv ^ 4 + 32 * Mv ^ 2 * ‖ξ - a‖ ^ 2)) P :=
    (integrable_const _).add (((integrable_const _).add (hP_sub_sq.const_mul _)).const_mul _)
  have hF'_cont : Continuous (lineF' p lam a v 0) := by
    unfold lineF' lineW lineDx
    simp only [zero_smul, add_zero, weightedSoftmin_const_eq_one hp_sum, mul_one]; fun_prop
  have hF0_int : Integrable (fun ξ ↦ locationPointwiseGradTwo p lam ξ (y₀ + (0 : ℝ) • v) v) P := by
    rw [show (fun ξ ↦ locationPointwiseGradTwo p lam ξ (y₀ + (0 : ℝ) • v) v) =
        fun ξ ↦ 2 * ⟪a - ξ, vbar⟫_ℝ from funext fun ξ ↦ by
      rw [locationPointwiseGradTwo_apply]
      simp_rw [show ∀ j, weightedSoftmin p lam (fun k ↦ ‖ξ - (y₀ + (0 : ℝ) • v) k‖ ^ 2) j = 1
        from fun j ↦ by simp [y₀, weightedSoftmin_const_eq_one hp_sum], mul_one,
        show ∀ j, p j * (2 * ⟪(y₀ + (0 : ℝ) • v) j - ξ, v j⟫_ℝ) = 2 * ⟪a - ξ, p j • v j⟫_ℝ
        from fun j ↦ by simp [y₀, real_inner_smul_right]; ring, ← Finset.mul_sum, ← inner_sum]
      rfl]
    exact (((integrable_const a).sub (hP.integrable one_le_two)).inner_const vbar).const_mul 2
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)
    (Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    hF0_int hF'_cont.aestronglyMeasurable (ae_of_all P hbound_le) hbound_int
    (ae_of_all P fun ξ t _ ↦ hF_deriv ξ t)
  have hF'0_eval : ∫ ξ, lineF' p lam a v 0 ξ ∂P =
      2 * ‖vbar‖ ^ 2 + 2 * ∑ j, p j * (‖v j - vbar‖ ^ 2 -
        (2 / lam) * ProbabilityTheory.covarianceBilin P (v j - vbar) (v j - vbar)) := by
    have hF'0_pt : ∀ ξ : E, lineF' p lam a v 0 ξ =
        (2 * ‖vbar‖ ^ 2 + 2 * ∑ j, p j * ‖v j - vbar‖ ^ 2) -
          2 * ∑ j, p j * ((2 / lam) * ⟪v j - vbar, ξ - a⟫_ℝ ^ 2) := fun ξ ↦ by
      have hw0 : ∀ j, lineW p lam a v 0 ξ j = p j := fun j ↦ by
        simp [lineW, weightedSoftmin_const_eq_one hp_sum]
      have hdx0 : ∀ j, lineDx a v 0 ξ j = -2 * ⟪ξ - a, v j⟫_ℝ := fun j ↦ by
        dsimp only [lineDx]; simp only [zero_smul, add_zero, ← neg_sub ξ a, inner_neg_left]; ring
      have hμ0 : ∑ k, lineW p lam a v 0 ξ k * lineDx a v 0 ξ k = -2 * ⟪ξ - a, vbar⟫_ℝ := by
        simp_rw [hw0, hdx0, show ∀ k, p k * (-2 * ⟪ξ - a, v k⟫_ℝ) = -2 * ⟪ξ - a, p k • v k⟫_ℝ
          from fun k ↦ by rw [real_inner_smul_right]; ring, ← Finset.mul_sum, ← inner_sum]; rfl
      have hnorm_sum : ∑ j, p j * ‖v j - vbar‖ ^ 2 = ∑ j, p j * ‖v j‖ ^ 2 - ‖vbar‖ ^ 2 := by
        simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          show ∀ j, p j * (2 * ⟪v j, vbar⟫_ℝ) = 2 * ⟪p j • v j, vbar⟫_ℝ from
            fun j ↦ by rw [real_inner_smul_left]; ring,
          ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul, ← sum_inner]
        change _ - 2 * ⟪vbar, vbar⟫_ℝ + ‖vbar‖ ^ 2 = _; rw [real_inner_self_eq_norm_sq]; ring
      have hfirst : ∑ j, lineW p lam a v 0 ξ j * (2 * ‖v j‖ ^ 2) =
          2 * ‖vbar‖ ^ 2 + 2 * ∑ j, p j * ‖v j - vbar‖ ^ 2 := by
        simp_rw [hw0, hnorm_sum, show ∀ j, p j * (2 * ‖v j‖ ^ 2) = 2 * (p j * ‖v j‖ ^ 2)
          from fun j ↦ by ring, ← Finset.mul_sum]; ring
      have hsecond : (1 / lam) * ∑ j, lineW p lam a v 0 ξ j *
          (lineDx a v 0 ξ j - ∑ k, lineW p lam a v 0 ξ k * lineDx a v 0 ξ k) ^ 2 =
          2 * ∑ j, p j * ((2 / lam) * ⟪v j - vbar, ξ - a⟫_ℝ ^ 2) := by
        rw [hμ0]; simp_rw [hw0, hdx0, show ∀ j, (-2 * ⟪ξ - a, v j⟫_ℝ - -2 * ⟪ξ - a, vbar⟫_ℝ) ^ 2 =
            4 * ⟪v j - vbar, ξ - a⟫_ℝ ^ 2 from fun j ↦ by
          rw [real_inner_comm (ξ - a) (v j - vbar), inner_sub_right]; ring, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp only [lineF']; rw [hfirst, hsecond]
    have hcov_int : ∀ j, Integrable (fun ξ : E ↦ p j * ((2 / lam) * ⟪v j - vbar, ξ - a⟫_ℝ ^ 2)) P :=
      fun j ↦ by
        have h1 : MemLp (fun ξ : E ↦ ⟪v j - vbar, ξ - a⟫_ℝ) 2 P :=
          (innerSL ℝ (v j - vbar)).comp_memLp' (hP.sub (memLp_const a))
        exact (((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1 |>.congr
          (ae_of_all P fun ξ ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs]) :
          Integrable (fun ξ : E ↦ ⟪v j - vbar, ξ - a⟫_ℝ ^ 2) P).const_mul (2 / lam)).const_mul _
    simp_rw [hF'0_pt]
    rw [integral_sub (integrable_const _)
        ((integrable_finsetSum _ fun j _ ↦ hcov_int j).const_mul 2),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hcov_int j]
    simp_rw [fun j ↦ show ∫ ξ : E, p j * ((2 / lam) * ⟪v j - vbar, ξ - a⟫_ℝ ^ 2) ∂P =
        p j * ((2 / lam) * ProbabilityTheory.covarianceBilin P (v j - vbar) (v j - vbar)) by
      rw [integral_const_mul, integral_const_mul,
        ProbabilityTheory.covarianceBilin_apply hP (v j - vbar) (v j - vbar)]
      dsimp only [a]; simp_rw [Function.id_def, sq], mul_sub, Finset.sum_sub_distrib]; ring
  rw [show (fun t : ℝ ↦ (∫ ξ, locationPointwiseGradTwo p lam ξ (y₀ + t • v) ∂P) v) =
      fun t ↦ ∫ ξ, locationPointwiseGradTwo p lam ξ (y₀ + t • v) v ∂P from funext fun t ↦
    locationObj_fderiv_apply hp_nonneg hp_pos hP_sq (y₀ + t • v) v, ← hF'0_eval]
  exact hderiv_int

/-- Second directional derivative of `t ↦ deriv (s ↦ locationObj P p lam 2 (y₀ + s • v)) t`
at `t = 0`. -/
theorem hasDerivAt_deriv_locationObj_line {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure E} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    {p : Fin m → ℝ} (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1)
    {lam : ℝ} (hlam : 0 < lam) (v : Fin m → E) :
    let a : E := ∫ ξ, ξ ∂P; let y₀ : Fin m → E := fun _ ↦ a; let vbar : E := ∑ j, p j • v j
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ locationObj P p lam 2 (y₀ + s • v)) t)
      (2 * ‖vbar‖ ^ 2 + 2 * ∑ j, p j * (‖v j - vbar‖ ^ 2 -
        (2 / lam) * ProbabilityTheory.covarianceBilin P (v j - vbar) (v j - vbar))) 0 := by
  intro a y₀ vbar
  rw [show (fun t : ℝ ↦ deriv (fun s : ℝ ↦ locationObj P p lam 2 (y₀ + s • v)) t) =
      fun t ↦ (∫ ξ, locationPointwiseGradTwo p lam ξ (y₀ + t • v) ∂P) v from
    funext fun t ↦ (deriv_locationObj_line hP hp_nonneg hp_sum hlam y₀ v t).2]
  exact hasDerivAt_locationObj_directional_deriv hP hp_nonneg hp_sum hlam v

/-- Strict positivity of the second directional derivative at `y₀ = fun _ ↦ a` whenever `0 < p j`
for all `j` and `2 * covarianceBilin P u u < lam * ‖u‖ ^ 2` for all `u ≠ 0`. -/
theorem hessian_pos_of_large_lambda {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} {p : Fin m → ℝ} (hp_pos : ∀ j, 0 < p j) {lam : ℝ} (hlam : 0 < lam)
    (hcov : ∀ u : E, u ≠ 0 → 2 * ProbabilityTheory.covarianceBilin P u u < lam * ‖u‖ ^ 2)
    {v : Fin m → E} (hv : v ≠ 0) :
    let vbar : E := ∑ j, p j • v j
    0 < 2 * ‖vbar‖ ^ 2 + 2 * ∑ j, p j * (‖v j - vbar‖ ^ 2 -
      (2 / lam) * ProbabilityTheory.covarianceBilin P (v j - vbar) (v j - vbar)) := by
  intro vbar
  have hterm_pos : ∀ u : E, u ≠ 0 →
      0 < ‖u‖ ^ 2 - (2 / lam) * ProbabilityTheory.covarianceBilin P u u := fun u hu ↦ by
    have hdiv : (2 / lam) * ProbabilityTheory.covarianceBilin P u u < ‖u‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hlam]; linarith [hcov u hu]
    linarith
  have hterm_nn : ∀ u : E, 0 ≤ ‖u‖ ^ 2 - (2 / lam) * ProbabilityTheory.covarianceBilin P u u :=
    fun u ↦ by
      rcases eq_or_ne u 0 with rfl | hu
      · simp
      · exact (hterm_pos u hu).le
  by_cases hvbar : vbar = 0
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀, v j₀ ≠ 0 := by by_contra! h0; exact hv (funext h0)
    have hsum_pos : 0 < ∑ j, p j * (‖v j - vbar‖ ^ 2 -
        (2 / lam) * ProbabilityTheory.covarianceBilin P (v j - vbar) (v j - vbar)) :=
      Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp_pos j).le (hterm_nn _))
        ⟨j₀, Finset.mem_univ j₀, mul_pos (hp_pos j₀) (hterm_pos _ (by simpa [hvbar] using hj₀))⟩
    linarith [sq_nonneg ‖vbar‖]
  · have hsum_nn : 0 ≤ ∑ j, p j * (‖v j - vbar‖ ^ 2 -
        (2 / lam) * ProbabilityTheory.covarianceBilin P (v j - vbar) (v j - vbar)) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_pos j).le (hterm_nn _)
    linarith [mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hvbar))]

/-- Explicit total-variance threshold `2 * ∫ ξ, ‖ξ - a‖ ^ 2 ∂P < lam` guaranteeing strict
positivity of the second directional derivative at `y₀ = fun _ ↦ a`. -/
theorem hessian_pos_of_two_mul_variance_lt {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    {p : Fin m → ℝ} (hp_pos : ∀ j, 0 < p j)
    {lam : ℝ} (hvar : 2 * ∫ ξ, ‖ξ - ∫ η, η ∂P‖ ^ 2 ∂P < lam)
    {v : Fin m → E} (hv : v ≠ 0) :
    let vbar : E := ∑ j, p j • v j
    0 < 2 * ‖vbar‖ ^ 2 + 2 * ∑ j, p j * (‖v j - vbar‖ ^ 2 -
      (2 / lam) * ProbabilityTheory.covarianceBilin P (v j - vbar) (v j - vbar)) := by
  have hvar_nn : 0 ≤ ∫ ξ, ‖ξ - ∫ η, η ∂P‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hP_sub_sq : Integrable (fun ξ : E ↦ ‖ξ - ∫ η, η ∂P‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hP.sub (memLp_const _)).aestronglyMeasurable).mp
      (hP.sub (memLp_const _))
  refine hessian_pos_of_large_lambda hp_pos (by linarith) (fun u hu ↦ ?_) hv
  rw [ProbabilityTheory.covarianceBilin_apply hP u u]; simp_rw [Function.id_def]
  have h1 : MemLp (fun ξ : E ↦ ⟪u, ξ - ∫ η, η ∂P⟫_ℝ) 2 P :=
    (innerSL ℝ u).comp_memLp' (hP.sub (memLp_const _))
  have hle_int : ∫ ξ, ⟪u, ξ - ∫ η, η ∂P⟫_ℝ * ⟪u, ξ - ∫ η, η ∂P⟫_ℝ ∂P ≤
      (∫ ξ, ‖ξ - ∫ η, η ∂P‖ ^ 2 ∂P) * ‖u‖ ^ 2 := by
    rw [← mul_comm (‖u‖ ^ 2), ← integral_const_mul]
    refine integral_mono (h1.integrable_mul h1) (hP_sub_sq.const_mul (‖u‖ ^ 2)) fun ξ ↦ ?_
    rw [← sq]; have hcs := abs_le.mp (abs_real_inner_le_norm u (ξ - ∫ η, η ∂P))
    calc ⟪u, ξ - ∫ η, η ∂P⟫_ℝ ^ 2 ≤ (‖u‖ * ‖ξ - ∫ η, η ∂P‖) ^ 2 := sq_le_sq' hcs.1 hcs.2
      _ = ‖u‖ ^ 2 * ‖ξ - ∫ η, η ∂P‖ ^ 2 := by ring
  linarith [mul_lt_mul_of_pos_right hvar (sq_pos_of_pos (norm_pos_iff.mpr hu))]

private lemma sum_fin_pair_erase {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin m → M)
    {i j : Fin m} (hij : i ≠ j) (h0 : ∀ k, k ≠ i → k ≠ j → f k = 0) : ∑ k, f k = f i + f j := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem, Finset.sum_eq_zero fun k hk ↦
      h0 k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1,
    add_zero]

/-- If `i ≠ j`, `0 < p i`, `0 < p j`, `∑ k, p k = 1`, and
`lam * ‖u‖ ^ 2 < 2 * covarianceBilin P u u`, then the anti-symmetric perturbation
`v = (0)[i ↦ p j • u][j ↦ (-p i) • u]` has strictly negative second derivative at
`y₀ = fun _ ↦ a`, so `y₀` is not a local minimum of `locationObj P p lam 2`. -/
theorem not_isLocalMin_center_of_small_lambda {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure E} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    {p : Fin m → ℝ} (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    {i j : Fin m} (hij : i ≠ j) (hpi : 0 < p i) (hpj : 0 < p j)
    {u : E} {lam : ℝ} (hlam : 0 < lam)
    (hsmall : lam * ‖u‖ ^ 2 < 2 * ProbabilityTheory.covarianceBilin P u u) :
    let y₀ : Fin m → E := fun _ ↦ ∫ ξ, ξ ∂P
    ¬ IsLocalMin (locationObj P p lam 2) y₀ := by
  intro y₀ hloc
  let v : Fin m → E :=
    Function.update (Function.update (0 : Fin m → E) i (p j • u)) j ((-p i) • u)
  have hvi : v i = p j • u := by dsimp [v]; rw [Function.update_of_ne hij, Function.update_self]
  have hvj : v j = (-p i) • u := by dsimp [v]; rw [Function.update_self]
  have hvk : ∀ k, k ≠ i → k ≠ j → v k = 0 := fun k hki hkj ↦ by
    dsimp [v]; rw [Function.update_of_ne hkj, Function.update_of_ne hki, Pi.zero_apply]
  have hvbar : ∑ k, p k • v k = 0 := by
    rw [sum_fin_pair_erase _ hij (fun k hki hkj ↦ by rw [hvk k hki hkj, smul_zero]), hvi, hvj,
      smul_smul, smul_smul, ← add_smul, show p i * p j + p j * -p i = 0 by ring, zero_smul]
  have hH_neg : 2 * ‖∑ k, p k • v k‖ ^ 2 + 2 * ∑ k, p k * (‖v k - ∑ r, p r • v r‖ ^ 2 -
      (2 / lam) * ProbabilityTheory.covarianceBilin P (v k - ∑ r, p r • v r)
        (v k - ∑ r, p r • v r)) < 0 := by
    simp only [hvbar, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, zero_add]
    rw [sum_fin_pair_erase _ hij (fun k hki hkj ↦ by simp [hvk k hki hkj]), hvi, hvj]
    simp only [norm_smul, Real.norm_of_nonneg hpj.le, Real.norm_eq_abs, abs_neg, abs_of_pos hpi,
      map_smul, smul_apply, smul_eq_mul, mul_pow]
    rw [show 2 * (p i * (p j ^ 2 * ‖u‖ ^ 2 -
          (2 / lam) * (p j * (p j * ProbabilityTheory.covarianceBilin P u u))) +
        p j * (p i ^ 2 * ‖u‖ ^ 2 -
          (2 / lam) * (-p i * (-p i * ProbabilityTheory.covarianceBilin P u u)))) =
      2 * p i * p j * (p i + p j) *
        (‖u‖ ^ 2 - (2 / lam) * ProbabilityTheory.covarianceBilin P u u) by ring]
    have hdiv : ‖u‖ ^ 2 < (2 / lam) * ProbabilityTheory.covarianceBilin P u u := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hlam]; linarith
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hdiv)
  let f : ℝ → ℝ := fun t ↦ locationObj P p lam 2 (y₀ + t • v)
  let g : ℝ → ℝ := fun t ↦ (∫ ξ, locationPointwiseGradTwo p lam ξ (y₀ + t • v) ∂P) v
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t ↦
    (deriv_locationObj_line hP hp_nonneg hp_sum hlam y₀ v t).1
  have hg_zero : g 0 = 0 := by
    dsimp [g, y₀]
    rw [zero_smul, add_zero, (locationObj_fderiv_center_eq_zero hP hp_nonneg hp_sum hlam).1,
      zero_apply]
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[≠] 0) (𝓝 _) :=
    (hasDerivAt_iff_tendsto_slope).mp
      (hasDerivAt_locationObj_directional_deriv hP hp_nonneg hp_sum hlam v) |>.congr fun t ↦ by
      rw [slope_def_field, sub_zero, div_eq_inv_mul]
  have hev_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    filter_upwards [((htend.mono_left (nhdsWithin_mono (0 : ℝ) (fun _ hx ↦ ne_of_gt hx :
      Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ))).eventually (gt_mem_nhds hH_neg)).and
      eventually_mem_nhdsWithin] with t ⟨hlt, ht_pos⟩
    rw [hg_zero, sub_zero] at hlt
    exact (mul_neg_iff.mp hlt).elim (fun h ↦ h.2) (fun h ↦ absurd (inv_pos.mpr ht_pos) h.1.not_gt)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_neg
  have hline_tend : Tendsto (fun t : ℝ ↦ y₀ + t • v) (𝓝[>] (0 : ℝ)) (𝓝 y₀) := by
    have h := (by fun_prop : Continuous (fun t : ℝ ↦ y₀ + t • v)).tendsto 0
    rw [zero_smul, add_zero] at h; exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht_ge, ⟨ht0, htδ⟩⟩ :=
    ((by filter_upwards [hline_tend.eventually hloc] with t ht; simpa [f] using ht :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 ≤ f t).and (Ioo_mem_nhdsGT hδ_pos)).exists
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g ht0
    (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hf_deriv s)
  have hc_neg : g c < 0 := hδ_sub ⟨hc.1, hc.2.trans htδ⟩
  rw [sub_zero, eq_div_iff ht0.ne'] at hslope; nlinarith

/-- Concrete small-regularization counterexample on `ℝ`: for `P = (1/2) δ_{-1} + (1/2) δ_1`,
`m = 2`, and `p = (1/2, 1/2)`, the center configuration `(0, 0)` is not a local minimum of
`locationObj P p lam 2` for any `lam ∈ (0, 2)`. -/
theorem center_not_localMin_small_lambda_counterexample :
    let P : Measure ℝ :=
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)
    let p : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
    ∀ lam ∈ Set.Ioo (0 : ℝ) 2, ¬ IsLocalMin (locationObj P p lam 2) 0 := by
  intro P p lam hlam
  have hp0 : ∀ k, 0 ≤ p k := fun _ ↦ by norm_num
  have hp1 : ∑ k, p k = 1 := by simp [p]
  have hP_eq : P = ∑ j : Fin 2, ENNReal.ofReal (p j) • Measure.dirac (![-1, 1] j) := by
    rw [Fin.sum_univ_two, show ENNReal.ofReal (2 : ℝ)⁻¹ = (2 : ℝ≥0∞)⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]; simp [P]
  have hP_prob : IsProbabilityMeasure P := hP_eq ▸ isProbabilityMeasure_finSumDirac hp0 hp1 ![-1, 1]
  have hP_mem : MemLp id 2 P := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    (integrable_half_dirac_add (-1) 1 (fun ξ : ℝ ↦ ‖ξ‖ ^ 2))
  have hmean : ∫ ξ : ℝ, ξ ∂P = 0 := by simp [P, integral_half_dirac_add]
  have hcov : ProbabilityTheory.covarianceBilin P (1 : ℝ) (1 : ℝ) = 1 := by
    rw [ProbabilityTheory.covarianceBilin_apply hP_mem 1 1]
    simp only [Function.id_def, hmean, sub_zero, RCLike.inner_apply, conj_trivial, mul_one]
    simp [P, integral_half_dirac_add]; norm_num
  have hnot := not_isLocalMin_center_of_small_lambda hP_mem hp0 hp1 (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (by decide) (by norm_num) (by norm_num) (u := (1 : ℝ)) hlam.1
    (by rw [hcov]; norm_num; exact hlam.2)
  simpa only [hmean, Pi.zero_def] using hnot

end LocalHessianAtCenter

end Papers.arxiv_2309_04428
