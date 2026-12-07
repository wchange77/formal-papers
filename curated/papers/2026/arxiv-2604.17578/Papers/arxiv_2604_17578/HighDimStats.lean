module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangzu Peng, Uday Kiran Reddy Tadipatri,
   Ziqing Xu, Eric Eaton, René Vidal, "Recovery Guarantees for Continual Learning of Dependent
   Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights", arXiv:2604.17578
   (v1), https://arxiv.org/abs/2604.17578. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17578.Defs
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import TauCeti.Probability.Moments.SubExponential
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import PaperLib.Probability.Moments.SubGaussianMoments
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# High-Dimensional Probability and Covering-Net Auxiliary Lemmas

Formalizes the high-dimensional probability, sub-Gaussian/sub-exponential concentration,
conditional noise tail bounds, covering-net size estimates, moment-finiteness criteria, and
layer-cake expectation identity from Appendix F (`section:basics`, `subsection:HDP`) of
`CL_AISTATS_2026.tex` (arXiv:2604.17578v1), together with the
conditional noise tail bound used in `prop:final_e_2_n` and `prop:Mf_t`.

## Main declarations

- `isSubGaussianCoordVec_iff_isSubgaussianVec`: equivalence between coordinate-wise sub-Gaussian
  vectors and `ProbabilityTheory.IsSubgaussianVec` (`eq:def-subG-vec`).
- `IsSubExponentialPaper`, `IsSubExponentialPaper.hasSubexponentialMGF`: sub-exponential random
  variable definition (`|t| ≤ s⁻¹`) and bridge to `TauCeti.Probability.HasSubexponentialMGF`.
- `subG_tail_bound`, `subG_tail_bound_lt`, `subG_second_moment_le`: repaired `lemma:subG-basic`.
- `isSubExponentialPaper_sq_sub_integral`: centered square of a `σ^2`-sub-Gaussian variable is
  sub-exponential with parameter `16 * σ^2` (`lemma:subG->subE`).
- `measureReal_sum_ge_le_of_isSubExponentialPaper`,
  `measureReal_abs_sum_ge_le_of_isSubExponentialPaper`: one-sided and repaired two-sided
  Bernstein inequalities (`lemma:Bernstein`).
- `prob_norm_sub_two_sigma_ge_le`, `prob_norm_gt_le_of_isSubGaussianCoordVec`: Euclidean norm
  concentration (`lemma:norm-concentration`).
- `prob_exists_norm_gt_le`, `prob_forall_norm_le_ge`, `prob_condNoise_norm_gt_le`,
  `prob_exists_mem_condNoise_norm_gt_le`, `prob_exists_all_condNoise_norm_gt_le`:
  union-bound radius estimates (`lemma:delta_X-radius`).
- `isCover_image_fParam`, `exists_finset_eps_net_functionClass`: parameter-to-function covering
  bounds (`lemma:|F|<|Theta|` and `lemma:epsilon-net-size`).
- `integral_eq_integral_Ioi_measureReal_gt`: tail integral identity (`lemma:E=P`).
- `bddAbove_secondMomentSet_of_assumptions`, `hasUniformMomentBounds_of_finite`: moment finiteness
  results (`lemma:finite-kappa-M2`).

## Source correspondence

Formalizes `eq:def-subG`, `eq:def-subG-vec`, `lemma:subG-basic`, `lemma:subG->subE`,
`lemma:Bernstein`, `lemma:norm-concentration`, `lemma:delta_X-radius`, `lemma:|F|<|Theta|`,
`lemma:epsilon-net-size`, `lemma:E=P`, and valid regimes of `lemma:finite-kappa-M2` from
`CL_AISTATS_2026.tex` (arXiv:2604.17578v1).

## Formalization notes

See `Papers/arxiv_2604_17578/README.md` (`## Formalization Notes`) for `lemma:subG-basic`
(`0 ≤ u` restriction), `lemma:Bernstein` (factor `2` in the two-sided bound; one-sided holds with
prefactor `1`), and `lemma:finite-kappa-M2` (`M_2 < ∞` holds under Assumptions 1, 2, 4, whereas
`κ < ∞` requires uniform moment control such as `HasUniformMomentBounds`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_17578

/-! ## 1. Sub-Gaussian Vector Characterization (`eq:def-subG-vec`) -/

section SubGaussianVecBridge

/-- A random vector with mutually independent coordinates has `σSq`-sub-Gaussian coordinates if and
only if it is a `σSq`-sub-Gaussian vector (`ProbabilityTheory.IsSubgaussianVec`, `eq:def-subG-vec`).
-/
lemma isSubGaussianCoordVec_iff_isSubgaussianVec {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (z : Ω → EuclideanSpace ℝ (Fin d)) (σSq : ℝ) (μ : Measure Ω) :
    IsSubGaussianCoordVec z σSq μ ↔
      0 ≤ σSq ∧ iIndepFun (fun j ω ↦ z ω j) μ ∧
        IsSubgaussianVec z (Real.toNNReal σSq) μ := by
  rw [isSubGaussianCoordVec_def]
  refine and_congr_right fun _ ↦ and_congr_right fun hindep ↦ ⟨fun hcoord ↦ ?_, fun hvec j ↦ ?_⟩
  · have h := isSubgaussianVec_euclideanSpace_of_iIndepFun hindep hcoord
    have heq : (fun ω ↦ WithLp.toLp 2 (fun j ↦ z ω j)) = z := by
      ext ω j; rfl
    rwa [heq] at h
  · exact hvec.hasSubgaussianMGF_coord_euclideanSpace j

/-- Euclidean squared-norm expectation bound `E[‖z‖_2^2] ≤ σ^2` for `IsSubGaussianCoordVec` with
proxy variance `σ^2 / d`. -/
lemma integral_norm_sq_le_of_isSubGaussianCoordVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {z : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hz : IsSubGaussianCoordVec z (σ ^ 2 / (d : ℝ)) μ) :
    ∫ ω, ‖z ω‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  rw [isSubGaussianCoordVec_def] at hz
  have hnorm_eq : (fun ω ↦ ‖z ω‖ ^ 2) = fun ω ↦ ∑ j : Fin d, (z ω j) ^ 2 := by
    ext ω
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hnorm_eq, integral_finsetSum _ fun j _ ↦ ((hz.2.2 j).memLp 2).integrable_sq]
  have hcoord : ∀ j : Fin d, ∫ ω, (z ω j) ^ 2 ∂μ ≤ σ ^ 2 / (d : ℝ) := fun j ↦ by
    have h := (hz.2.2 j).integral_sq_le
    rwa [Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ) (Nat.cast_nonneg d))] at h
  by_cases hd : d = 0
  · subst hd
    simp [sq_nonneg σ]
  · calc ∑ j : Fin d, ∫ ω, (z ω j) ^ 2 ∂μ
        ≤ ∑ _j : Fin d, (σ ^ 2 / (d : ℝ)) := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = σ ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd)]

end SubGaussianVecBridge

/-! ## 2. Sub-Exponential Random Variables, `lemma:subG-basic`, `lemma:E=P`, `lemma:subG->subE` -/

section SubExponential

/-- Sub-exponential random variable (`subsection:HDP`, Appendix F.2): centered (`E[X] = 0`)
with `E[exp (t * X)] ≤ exp (s^2 * t^2 / 2)` for all `|t| ≤ s⁻¹` and `0 < s`. -/
structure IsSubExponentialPaper {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (s : ℝ)
    (μ : Measure Ω) : Prop where
  s_pos : 0 < s
  integrable : Integrable X μ
  integral_eq_zero : ∫ ω, X ω ∂μ = 0
  integrable_exp_mul : ∀ t : ℝ, |t| ≤ s⁻¹ → Integrable (fun ω ↦ Real.exp (t * X ω)) μ
  mgf_le : ∀ t : ℝ, |t| ≤ s⁻¹ → mgf X μ t ≤ Real.exp (s ^ 2 * t ^ 2 / 2)

lemma isSubExponentialPaper_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (s : ℝ)
    (μ : Measure Ω) :
    IsSubExponentialPaper X s μ ↔
      0 < s ∧ Integrable X μ ∧ ∫ ω, X ω ∂μ = 0 ∧
        (∀ t : ℝ, |t| ≤ s⁻¹ → Integrable (fun ω ↦ Real.exp (t * X ω)) μ) ∧
        (∀ t : ℝ, |t| ≤ s⁻¹ → mgf X μ t ≤ Real.exp (s ^ 2 * t ^ 2 / 2)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Every `IsSubExponentialPaper X s μ` random variable satisfies
`TauCeti.Probability.HasSubexponentialMGF X s μ`. -/
lemma IsSubExponentialPaper.hasSubexponentialMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {s : ℝ}
    (hX : IsSubExponentialPaper X s μ) :
    TauCeti.Probability.HasSubexponentialMGF X s μ where
  parameter_pos := hX.s_pos
  integrable := hX.integrable
  integrable_exp_mul_centered t ht := by
    simpa [hX.integral_eq_zero] using hX.integrable_exp_mul t ht
  centered_mgf_le t ht := by
    have hcenter : (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) = X := by
      ext ω; simp [hX.integral_eq_zero]
    rw [hcenter]
    exact (hX.mgf_le t ht).trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s * t)]))

lemma IsSubExponentialPaper.neg {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {s : ℝ}
    {μ : Measure Ω} (hX : IsSubExponentialPaper X s μ) :
    IsSubExponentialPaper (-X) s μ where
  s_pos := hX.s_pos
  integrable := hX.integrable.neg
  integral_eq_zero := by simp [integral_neg, hX.integral_eq_zero]
  integrable_exp_mul t ht := by
    have h := hX.integrable_exp_mul (-t) (by simpa [abs_neg] using ht)
    simpa [neg_mul] using h
  mgf_le t ht := by
    rw [mgf_neg]
    simpa [neg_sq] using hX.mgf_le (-t) (by simpa [abs_neg] using ht)

/-- Repaired upper-tail bound of `lemma:subG-basic` for `0 ≤ u` (`u < 0` is false in general). -/
lemma subG_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → ℝ} {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hξ : HasSubgaussianMGF ξ (Real.toNNReal (σ ^ 2)) μ) :
    μ.real {ω | u ≤ ξ ω} ≤ Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by
  have hc : (0 : ℝ≥0) < Real.toNNReal (σ ^ 2) := Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)
  have h := hξ.measure_ge_le_of_pos hc hu
  rwa [Real.coe_toNNReal _ (sq_nonneg σ)] at h

/-- Strict-inequality variant of `subG_tail_bound` (`lemma:subG-basic`). -/
lemma subG_tail_bound_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ} {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hξ : HasSubgaussianMGF ξ (Real.toNNReal (σ ^ 2)) μ) :
    μ.real {ω | u < ξ ω} ≤ Real.exp (-u ^ 2 / (2 * σ ^ 2)) := by
  have hsub : {ω | u < ξ ω} ⊆ {ω | u ≤ ξ ω} := fun _ (hω : u < _) ↦ le_of_lt hω
  exact (measureReal_mono hsub).trans (subG_tail_bound hσ hu hξ)

/-- Second-moment bound of `lemma:subG-basic`: `E[ξ^2] ≤ 4 * σ^2` (in fact `≤ σ^2`). -/
lemma subG_second_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ} {σ : ℝ}
    (hξ : HasSubgaussianMGF ξ (Real.toNNReal (σ ^ 2)) μ) :
    ∫ ω, ξ ω ^ 2 ∂μ ≤ 4 * σ ^ 2 := by
  have h1 : ∫ ω, ξ ω ^ 2 ∂μ ≤ (Real.toNNReal (σ ^ 2) : ℝ) := hξ.integral_sq_le
  rw [Real.coe_toNNReal _ (sq_nonneg σ)] at h1
  linarith [sq_nonneg σ]

/-- Tail integral identity (`lemma:E=P`, Appendix F.2). -/
lemma integral_eq_integral_Ioi_measureReal_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → ℝ} (hξ_int : Integrable ξ μ) (hξ_nn : ∀ᵐ ω ∂μ, 0 ≤ ξ ω) :
    ∫ ω, ξ ω ∂μ = ∫ τ in Set.Ioi (0 : ℝ), μ.real {ω | τ < ξ ω} :=
  hξ_int.integral_eq_integral_meas_lt hξ_nn

private lemma exp_le_one_add_add_half_sq_mul_exp_abs (y : ℝ) :
    Real.exp y ≤ 1 + y + (y ^ 2 / 2) * Real.exp |y| := by
  by_cases hy : y ≤ 0
  · let a : ℝ := -y
    have ha : 0 ≤ a := neg_nonneg.mpr hy
    let φ : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hderiv : ∀ x : ℝ, HasDerivAt φ (-1 + x + Real.exp (-x)) x := fun x ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ 1 - z + z ^ 2 / 2) (-1 + x) x :=
        (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).add
          ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
      simpa [sub_neg_eq_add] using h1.fun_sub ((hasDerivAt_neg x).exp)
    have h0 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt)
      (fun x _ ↦ by linarith [Real.add_one_le_exp (-x)]) (Set.mem_Ici.mpr le_rfl) ha ha
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0] at h0; dsimp only [φ, a] at h0
    have h0' : Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
      rw [neg_neg, neg_sq] at h0; linarith
    have hexp_ge : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
    have hmul : y ^ 2 / 2 ≤ (y ^ 2 / 2) * Real.exp |y| :=
      le_mul_of_one_le_right (by positivity) hexp_ge
    linarith
  · have hy_pos : 0 ≤ y := le_of_not_ge hy
    rw [abs_of_nonneg hy_pos]
    let ψ : ℝ → ℝ := fun x ↦ 1 + x + (x ^ 2 / 2) * Real.exp x - Real.exp x
    let ψ' : ℝ → ℝ := fun x ↦ 1 + (x ^ 2 / 2 + x - 1) * Real.exp x
    have hd1 : ∀ x : ℝ, HasDerivAt ψ (ψ' x) x := fun x ↦ by
      have hpoly : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) x x :=
        ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
      have hprod : HasDerivAt (fun z : ℝ ↦ (z ^ 2 / 2) * Real.exp z)
          ((x + x ^ 2 / 2) * Real.exp x) x :=
        (hpoly.mul (Real.hasDerivAt_exp x)).congr_deriv (by ring)
      exact ((((hasDerivAt_const x 1).add (hasDerivAt_id x)).add hprod).sub
        (Real.hasDerivAt_exp x)).congr_deriv (by dsimp [ψ']; ring)
    have hd2 : ∀ x : ℝ, HasDerivAt ψ' ((x ^ 2 / 2 + 2 * x) * Real.exp x) x := fun x ↦ by
      have hpoly : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2 + z - 1) (x + 1) x :=
        ((((hasDerivAt_pow 2 x).div_const 2).add (hasDerivAt_id x)).sub
          (hasDerivAt_const x 1)).congr_deriv (by ring)
      exact ((hasDerivAt_const x 1).add (hpoly.mul (Real.hasDerivAt_exp x))).congr_deriv (by ring)
    have hψ'_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ ψ' x := fun x hx ↦ by
      have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun z _ ↦ (hd2 z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hd2 z).hasDerivWithinAt)
        (fun z hz ↦ mul_nonneg
          (by have hz0 : 0 ≤ z := interior_subset hz; nlinarith) (Real.exp_pos z).le)
        (Set.mem_Ici.mpr le_rfl) hx hx
      have h0 : ψ' 0 = 0 := by simp [ψ']
      rwa [h0] at hm
    have hψ_nn := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun z _ ↦ (hd1 z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd1 z).hasDerivWithinAt)
      (fun z hz ↦ hψ'_nn z (interior_subset hz))
      (Set.mem_Ici.mpr le_rfl) hy_pos hy_pos
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [h0] at hψ_nn; dsimp only [ψ] at hψ_nn; linarith

private lemma integral_two_div_one_add_sq :
    IntegrableOn (fun τ : ℝ ↦ 2 / (1 + τ) ^ 2) (Set.Ioi 0) volume ∧
      ∫ τ in Set.Ioi (0 : ℝ), 2 / (1 + τ) ^ 2 = 2 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun z : ℝ ↦ -2 / (1 + z)) (2 / (1 + x) ^ 2) x := fun x hx ↦ by
    have hpos : (1 : ℝ) + x ≠ 0 := by change 0 ≤ x at hx; linarith
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
    exact ((h1.inv hpos).const_mul (-2)).congr_deriv (by field_simp)
  have htend : Filter.Tendsto (fun z : ℝ ↦ -2 / (1 + z)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun z : ℝ ↦ (1 + z)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)
    simpa [div_eq_mul_inv] using h1.const_mul (-2)
  have hint : IntegrableOn (fun τ : ℝ ↦ 2 / (1 + τ) ^ 2) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ ↦ by positivity) htend
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  norm_num

private lemma integrable_and_integral_exp_sq_div_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hξ : HasSubgaussianMGF ξ (Real.toNNReal (σ ^ 2)) μ) :
    Integrable (fun ω ↦ Real.exp (ξ ω ^ 2 / (4 * σ ^ 2))) μ ∧
      ∫ ω, Real.exp (ξ ω ^ 2 / (4 * σ ^ 2)) ∂μ ≤ 3 := by
  let Y : Ω → ℝ := fun ω ↦ Real.exp (ξ ω ^ 2 / (4 * σ ^ 2)) - 1
  have hY_nn : 0 ≤ᵐ[μ] Y := .of_forall fun ω ↦
    sub_nonneg.mpr (Real.one_le_exp (div_nonneg (sq_nonneg _) (by positivity)))
  have hY_meas : AEMeasurable Y μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      ((hξ.aemeasurable.pow_const 2).div_const (4 * σ ^ 2))).sub_const 1
  have hc : (0 : ℝ≥0) < Real.toNNReal (σ ^ 2) := Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)
  have htail : ∀ τ : ℝ, 0 < τ → μ {ω | τ < Y ω} ≤ ENNReal.ofReal (2 / (1 + τ) ^ 2) :=
    fun τ hτ ↦ by
      let r : ℝ := Real.sqrt (4 * σ ^ 2 * Real.log (1 + τ))
      have h1τ : 0 < 1 + τ := by linarith
      have hlog_nn : 0 ≤ Real.log (1 + τ) := (Real.log_pos (by linarith)).le
      have hsub : {ω | τ < Y ω} ⊆ {ω | r ≤ |ξ ω|} := fun ω (hω : τ < Y ω) ↦ by
        have hexp : 1 + τ < Real.exp (ξ ω ^ 2 / (4 * σ ^ 2)) := by dsimp [Y] at hω; linarith
        have hlog : Real.log (1 + τ) < ξ ω ^ 2 / (4 * σ ^ 2) :=
          (Real.log_lt_iff_lt_exp h1τ).mpr hexp
        have hsq : 4 * σ ^ 2 * Real.log (1 + τ) ≤ |ξ ω| ^ 2 := by
          rw [sq_abs]
          linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * σ ^ 2)).mp hlog]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (abs_nonneg _))
      have hreal : μ.real {ω | τ < Y ω} ≤ 2 / (1 + τ) ^ 2 := by
        have h1 := (measureReal_mono hsub).trans (hξ.measure_abs_ge_le hc (Real.sqrt_nonneg _))
        rw [Real.coe_toNNReal _ (sq_nonneg σ)] at h1
        have hr2 : r ^ 2 = 4 * σ ^ 2 * Real.log (1 + τ) :=
          Real.sq_sqrt (mul_nonneg (by positivity) hlog_nn)
        have hexp_eq : Real.exp (-r ^ 2 / (2 * σ ^ 2)) = ((1 + τ) ^ 2)⁻¹ := by
          rw [hr2, show -(4 * σ ^ 2 * Real.log (1 + τ)) / (2 * σ ^ 2) =
              -Real.log ((1 + τ) ^ 2) by
              rw [Real.log_pow]; field_simp [hσ.ne']; ring,
            Real.exp_neg, Real.exp_log (sq_pos_of_pos h1τ)]
        rw [hexp_eq, ← div_eq_mul_inv] at h1
        exact h1
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | τ < Y ω})]
      exact ENNReal.ofReal_le_ofReal hreal
  obtain ⟨hint_dom, hint_val⟩ := integral_two_div_one_add_sq
  have hlint_dom : ∫⁻ τ in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 / (1 + τ) ^ 2) =
      ENNReal.ofReal 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_dom (.of_forall fun _ ↦ by positivity), hint_val]
  have hlint_Y : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ ≤ ENNReal.ofReal 2 := by
    rw [lintegral_eq_lintegral_meas_lt μ hY_nn hY_meas]
    refine (setLIntegral_mono' measurableSet_Ioi fun τ hτ ↦ htail τ hτ).trans_eq hlint_dom
  have hY_int : Integrable Y μ :=
    ⟨hY_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hY_nn).mpr (lt_of_le_of_lt hlint_Y ENNReal.ofReal_lt_top)⟩
  have hY_le : ∫ ω, Y ω ∂μ ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae hY_nn hY_int.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hlint_Y
  have hexp_eq : (fun ω ↦ Real.exp (ξ ω ^ 2 / (4 * σ ^ 2))) = fun ω ↦ Y ω + 1 := by
    ext ω; simp [Y]
  rw [hexp_eq]
  refine ⟨hY_int.add (integrable_const 1), ?_⟩
  rw [integral_add hY_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
    mul_one]
  linarith

/-- If `ξ` is sub-Gaussian with proxy variance `σ^2` (`0 < σ`), then `ξ^2 - E[ξ^2]` is
sub-exponential with parameter `16 * σ^2` (`lemma:subG->subE`). -/
lemma isSubExponentialPaper_sq_sub_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ξ : Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hξ : HasSubgaussianMGF ξ (Real.toNNReal (σ ^ 2)) μ) :
    IsSubExponentialPaper (fun ω ↦ ξ ω ^ 2 - ∫ ω', ξ ω' ^ 2 ∂μ) (16 * σ ^ 2) μ := by
  let m : ℝ := ∫ ω', ξ ω' ^ 2 ∂μ
  let X : Ω → ℝ := fun ω ↦ ξ ω ^ 2 - m
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ sq_nonneg _
  have hm_le : m ≤ σ ^ 2 := by
    have h := hξ.integral_sq_le
    rwa [Real.coe_toNNReal _ (sq_nonneg σ)] at h
  have hX_int : Integrable X μ := (hξ.memLp 2).integrable_sq.sub (integrable_const m)
  have hX_mean : ∫ ω, X ω ∂μ = 0 := by
    rw [integral_sub (hξ.memLp 2).integrable_sq (integrable_const m), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    exact sub_self m
  obtain ⟨hexp4_int, hexp4_le⟩ := integrable_and_integral_exp_sq_div_four hσ hξ
  have hexp_abs_bound : ∀ t : ℝ, |t| ≤ (16 * σ ^ 2)⁻¹ → ∀ ω : Ω,
      Real.exp (2 * |t| * |X ω|) ≤ 2 * Real.exp (ξ ω ^ 2 / (4 * σ ^ 2)) := fun t ht ω ↦ by
    have habs : |X ω| ≤ ξ ω ^ 2 + m := by
      dsimp [X]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hm_nn])
    have h2t : 2 * |t| ≤ 1 / (8 * σ ^ 2) := by
      have := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 2)
      rw [← one_div] at this
      exact this.trans_eq (by ring)
    have hprod : 2 * |t| * |X ω| ≤ ξ ω ^ 2 / (4 * σ ^ 2) + 1 / 8 := by
      calc 2 * |t| * |X ω| ≤ (1 / (8 * σ ^ 2)) * (ξ ω ^ 2 + m) :=
            mul_le_mul h2t habs (abs_nonneg _) (by positivity)
        _ = ξ ω ^ 2 / (8 * σ ^ 2) + m / (8 * σ ^ 2) := by ring
        _ ≤ ξ ω ^ 2 / (4 * σ ^ 2) + σ ^ 2 / (8 * σ ^ 2) := by
            refine add_le_add ?_ (div_le_div_of_nonneg_right hm_le (by positivity))
            have : 0 ≤ ξ ω ^ 2 / (8 * σ ^ 2) := by positivity
            linarith [show ξ ω ^ 2 / (4 * σ ^ 2) = 2 * (ξ ω ^ 2 / (8 * σ ^ 2)) by ring]
        _ = ξ ω ^ 2 / (4 * σ ^ 2) + 1 / 8 := by congr 1; field_simp [hσ.ne']
    have hexp18 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
      have h := Real.add_one_le_exp (-1 / 8 : ℝ)
      have hpos : 0 < Real.exp (-1 / 8 : ℝ) := Real.exp_pos _
      have hm1 : (7 / 8 : ℝ) * Real.exp (1 / 8 : ℝ) ≤ 1 := by
        calc (7 / 8 : ℝ) * Real.exp (1 / 8 : ℝ)
            ≤ Real.exp (-1 / 8 : ℝ) * Real.exp (1 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      linarith
    calc Real.exp (2 * |t| * |X ω|)
        ≤ Real.exp (ξ ω ^ 2 / (4 * σ ^ 2) + 1 / 8) := Real.exp_le_exp.mpr hprod
      _ = Real.exp (1 / 8 : ℝ) * Real.exp (ξ ω ^ 2 / (4 * σ ^ 2)) := by
          rw [Real.exp_add, mul_comm]
      _ ≤ 2 * Real.exp (ξ ω ^ 2 / (4 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp18 (Real.exp_pos _).le
  have hexp_int : ∀ t : ℝ, |t| ≤ (16 * σ ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (t * X ω)) μ := fun t ht ↦ by
    refine Integrable.mono' (hexp4_int.const_mul 2)
      (Real.continuous_exp.comp_aestronglyMeasurable (hX_int.aestronglyMeasurable.const_mul t))
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : t * X ω ≤ 2 * |t| * |X ω| := by
      have h1 : t * X ω ≤ |t * X ω| := le_abs_self _
      rw [abs_mul] at h1
      linarith [mul_nonneg (abs_nonneg t) (abs_nonneg (X ω))]
    exact (Real.exp_le_exp.mpr hle).trans (hexp_abs_bound t ht ω)
  refine ⟨by positivity, hX_int, hX_mean, hexp_int, fun t ht ↦ ?_⟩
  let A : Ω → ℝ := fun ω ↦ X ω ^ 2
  let B : Ω → ℝ := fun ω ↦ Real.exp (|t| * |X ω|)
  have hξ8_int : Integrable (fun ω ↦ ξ ω ^ 8) μ := by
    have hm8 : MemLp ξ 8 μ := hξ.memLp 8
    have h := hm8.integrable_norm_pow (by norm_num : (8 : ℕ) ≠ 0)
    simpa [Even.pow_abs (by decide : Even 8)] using h
  have hA2_le_pt : ∀ ω : Ω, A ω ^ 2 ≤ ξ ω ^ 8 + m ^ 4 := fun ω ↦ by
    dsimp [A, X]
    have heq4 : ((ξ ω ^ 2 - m) ^ 2) ^ 2 = (ξ ω ^ 2 - m) ^ 4 := by ring
    rw [heq4]
    by_cases hcmp : ξ ω ^ 2 ≤ m
    · have habs : |ξ ω ^ 2 - m| ≤ m := by
        rw [abs_of_nonpos (sub_nonpos.mpr hcmp)]; linarith [sq_nonneg (ξ ω)]
      have h4 : (ξ ω ^ 2 - m) ^ 4 ≤ m ^ 4 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 4
        rwa [Even.pow_abs (by decide : Even 4)] at hsq
      have h8_nn : 0 ≤ ξ ω ^ 8 := Even.pow_nonneg (by decide) (ξ ω)
      linarith
    · have habs : |ξ ω ^ 2 - m| ≤ ξ ω ^ 2 := by
        rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hcmp))]; linarith
      have h4 : (ξ ω ^ 2 - m) ^ 4 ≤ ξ ω ^ 8 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 4
        rw [Even.pow_abs (by decide : Even 4)] at hsq
        exact hsq.trans_eq (by ring)
      linarith [pow_nonneg hm_nn 4]
  have hA_meas : AEStronglyMeasurable A μ := hX_int.aestronglyMeasurable.pow 2
  have hA_mem : MemLp A 2 μ := by
    rw [memLp_two_iff_integrable_sq hA_meas]
    refine Integrable.mono' (hξ8_int.add (integrable_const (m ^ 4)))
      (hA_meas.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hA2_le_pt ω
  have hB_meas : AEStronglyMeasurable B μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (hX_int.aestronglyMeasurable.norm.const_mul |t|)
  have hB_mem : MemLp B 2 μ := by
    rw [memLp_two_iff_integrable_sq hB_meas]
    refine Integrable.mono' (hexp4_int.const_mul 2) (hB_meas.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), show B ω ^ 2 = Real.exp (2 * |t| * |X ω|) by
      dsimp [B]; rw [← Real.exp_nat_mul]; congr 1; ring]
    exact hexp_abs_bound t ht ω
  have hA2_int_le : ∫ ω, A ω ^ 2 ∂μ ≤ (28 * σ ^ 4) ^ 2 := by
    have h8 := hξ.integral_pow_two_mul_le (k := 4) (by decide)
    rw [Real.coe_toNNReal _ (sq_nonneg σ), show 2 * 4 = 8 by rfl] at h8
    have hm4 : m ^ 4 ≤ σ ^ 8 := by
      calc m ^ 4 ≤ (σ ^ 2) ^ 4 := pow_le_pow_left₀ hm_nn hm_le 4
        _ = σ ^ 8 := by ring
    have hmono := integral_mono hA_mem.integrable_sq
      (hξ8_int.add (integrable_const (m ^ 4))) hA2_le_pt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hξ8_int (integrable_const (m ^ 4)), integral_const, probReal_univ,
      smul_eq_mul, one_mul] at hmono
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac] at h8
    nlinarith [sq_nonneg (σ ^ 4)]
  have hB2_int_le : ∫ ω, B ω ^ 2 ∂μ ≤ 3 ^ 2 := by
    have hmono : ∫ ω, B ω ^ 2 ∂μ ≤ ∫ ω, 2 * Real.exp (ξ ω ^ 2 / (4 * σ ^ 2)) ∂μ := by
      refine integral_mono hB_mem.integrable_sq (hexp4_int.const_mul 2) fun ω ↦ ?_
      rw [show B ω ^ 2 = Real.exp (2 * |t| * |X ω|) by
        dsimp [B]; rw [← Real.exp_nat_mul]; congr 1; ring]
      exact hexp_abs_bound t ht ω
    rw [integral_const_mul] at hmono
    linarith
  have hAB_int : Integrable (fun ω ↦ A ω * B ω) μ := hA_mem.integrable_mul hB_mem
  have hAB_le : ∫ ω, A ω * B ω ∂μ ≤ 84 * σ ^ 4 := by
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hA_mem hB_mem
    have hnn : 0 ≤ ∫ ω, A ω * B ω ∂μ :=
      integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hprod : (∫ ω, A ω ^ 2 ∂μ) * (∫ ω, B ω ^ 2 ∂μ) ≤ (84 * σ ^ 4) ^ 2 := by
      calc (∫ ω, A ω ^ 2 ∂μ) * (∫ ω, B ω ^ 2 ∂μ)
          ≤ (28 * σ ^ 4) ^ 2 * 3 ^ 2 :=
            mul_le_mul hA2_int_le hB2_int_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ = (84 * σ ^ 4) ^ 2 := by ring
    nlinarith [sq_le_sq.mp (hcs.trans hprod), (by positivity : 0 ≤ 84 * σ ^ 4)]
  have hpt : ∀ ω : Ω, Real.exp (t * X ω) ≤ 1 + t * X ω + (t ^ 2 / 2) * (A ω * B ω) := fun ω ↦ by
    have h := exp_le_one_add_add_half_sq_mul_exp_abs (t * X ω)
    rwa [abs_mul, show (t * X ω) ^ 2 / 2 * Real.exp (|t| * |X ω|) =
      (t ^ 2 / 2) * (A ω * B ω) by dsimp [A, B]; ring] at h
  have hlin_int : Integrable (fun ω ↦ 1 + t * X ω) μ :=
    (integrable_const 1).add (hX_int.const_mul t)
  have hmgf1 : mgf X μ t ≤ 1 + (t ^ 2 / 2) * ∫ ω, A ω * B ω ∂μ := by
    rw [mgf]
    have hm := integral_mono (hexp_int t ht) (hlin_int.add (hAB_int.const_mul (t ^ 2 / 2))) hpt
    dsimp only [Pi.add_apply] at hm
    refine hm.trans_eq ?_
    rw [integral_add hlin_int (hAB_int.const_mul (t ^ 2 / 2)),
      integral_add (integrable_const 1) (hX_int.const_mul t), integral_const, probReal_univ,
      smul_eq_mul, mul_one, integral_const_mul, hX_mean, mul_zero, add_zero, integral_const_mul]
  have hmgf2 : 1 + (t ^ 2 / 2) * ∫ ω, A ω * B ω ∂μ ≤ 1 + (16 * σ ^ 2) ^ 2 * t ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hAB_le (by positivity : 0 ≤ t ^ 2 / 2)
    nlinarith [sq_nonneg (σ ^ 2 * t)]
  exact (hmgf1.trans hmgf2).trans
    ((add_comm _ _).trans_le (Real.add_one_le_exp ((16 * σ ^ 2) ^ 2 * t ^ 2 / 2)))

end SubExponential

/-! ## 3. Bernstein's Inequality and Euclidean Norm Concentration (`lemma:Bernstein`,
`lemma:norm-concentration`, `lemma:delta_X-radius`) -/

section Concentration

/-- One-sided Bernstein inequality for independent `IsSubExponentialPaper` random variables
(`lemma:Bernstein`, exact upper-tail form used in `lemma:norm-concentration`). -/
lemma measureReal_sum_ge_le_of_isSubExponentialPaper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {ξ : Fin d → Ω → ℝ} {s u : ℝ}
    (h_indep : iIndepFun ξ μ) (hξ : ∀ i, IsSubExponentialPaper (ξ i) s μ) (hu : 0 < u) :
    μ.real {ω | u ≤ ∑ i : Fin d, ξ i ω} ≤
      Real.exp (-(1 / 2 : ℝ) * min (u ^ 2 / (s ^ 2 * (d : ℝ))) (u / s)) := by
  by_cases hd : d = 0
  · subst hd
    have hempty : {ω : Ω | u ≤ ∑ i : Fin 0, ξ i ω} = ∅ := by
      ext ω; simp [not_le_of_gt hu]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hs : 0 < s := (hξ ⟨0, hd_pos⟩).s_pos
    let θ : ℝ := min (u / ((d : ℝ) * s ^ 2)) s⁻¹
    have hθ_pos : 0 < θ := lt_min (by positivity) (inv_pos.mpr hs)
    have hθ_abs : |θ| ≤ s⁻¹ := by rw [abs_of_pos hθ_pos]; exact min_le_right _ _
    have hint : Integrable (fun ω ↦ Real.exp (θ * ∑ i : Fin d, ξ i ω)) μ :=
      h_indep.integrable_exp_mul_sum_of_aemeasurable (s := Finset.univ)
        (fun i _ ↦ (hξ i).integrable.aemeasurable)
        (fun i _ ↦ (hξ i).integrable_exp_mul θ hθ_abs)
    have hmgf : mgf (fun ω ↦ ∑ i : Fin d, ξ i ω) μ θ ≤ Real.exp ((d : ℝ) * s ^ 2 * θ ^ 2 / 2) := by
      rw [h_indep.mgf_sum_of_aemeasurable (s := Finset.univ)
        fun i _ ↦ (hξ i).integrable.aemeasurable]
      calc ∏ i : Fin d, mgf (ξ i) μ θ
          ≤ ∏ _i : Fin d, Real.exp (s ^ 2 * θ ^ 2 / 2) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i _ ↦ (hξ i).mgf_le θ hθ_abs
        _ = Real.exp ((d : ℝ) * s ^ 2 * θ ^ 2 / 2) := by
            rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nat_mul]; congr 1; ring
    have hchern := (measure_ge_le_exp_mul_mgf u hθ_pos.le hint).trans
      (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
    rw [← Real.exp_add] at hchern
    refine hchern.trans (Real.exp_le_exp.mpr ?_)
    by_cases hcase : u ≤ (d : ℝ) * s
    · have hle : u / ((d : ℝ) * s ^ 2) ≤ s⁻¹ := by
        rw [← one_div, div_le_div_iff₀ (by positivity) hs]
        nlinarith
      have hθ_eq : θ = u / ((d : ℝ) * s ^ 2) := min_eq_left hle
      have hmin_eq : min (u ^ 2 / (s ^ 2 * (d : ℝ))) (u / s) = u ^ 2 / (s ^ 2 * (d : ℝ)) := by
        refine min_eq_left ?_
        rw [div_le_div_iff₀ (by positivity) hs]
        nlinarith [mul_nonneg (mul_pos hu hs).le (sub_nonneg.mpr hcase)]
      rw [hθ_eq, hmin_eq]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
      field_simp [hs.ne', hd_ne]; ring_nf; exact le_rfl
    · have hgt : (d : ℝ) * s < u := lt_of_not_ge hcase
      have hle : s⁻¹ ≤ u / ((d : ℝ) * s ^ 2) := by
        rw [← one_div, div_le_div_iff₀ hs (by positivity)]
        nlinarith
      have hθ_eq : θ = s⁻¹ := min_eq_right hle
      have hmin_eq : min (u ^ 2 / (s ^ 2 * (d : ℝ))) (u / s) = u / s := by
        refine min_eq_right ?_
        rw [div_le_div_iff₀ hs (by positivity)]
        nlinarith [mul_nonneg (mul_pos hu hs).le (sub_nonneg.mpr hgt.le)]
      rw [hθ_eq, hmin_eq]
      have hsimpl : -s⁻¹ * u + (d : ℝ) * s ^ 2 * (s⁻¹) ^ 2 / 2 = -(u / s) + (d : ℝ) / 2 := by
        field_simp [hs.ne']
      rw [hsimpl]
      have hdu : (d : ℝ) < u / s := (lt_div_iff₀ hs).mpr hgt
      linarith

/-- Repaired two-sided Bernstein inequality for independent `IsSubExponentialPaper` random variables
(`lemma:Bernstein`, restoring the missing factor `2`). -/
lemma measureReal_abs_sum_ge_le_of_isSubExponentialPaper {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {ξ : Fin d → Ω → ℝ} {s u : ℝ}
    (h_indep : iIndepFun ξ μ) (hξ : ∀ i, IsSubExponentialPaper (ξ i) s μ) (hu : 0 < u) :
    μ.real {ω | u ≤ |∑ i : Fin d, ξ i ω|} ≤
      2 * Real.exp (-(1 / 2 : ℝ) * min (u ^ 2 / (s ^ 2 * (d : ℝ))) (u / s)) := by
  have hup := measureReal_sum_ge_le_of_isSubExponentialPaper h_indep hξ hu
  have hlow_indep : iIndepFun (fun i ω ↦ -ξ i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hlow := measureReal_sum_ge_le_of_isSubExponentialPaper hlow_indep
    (fun i ↦ (hξ i).neg) hu
  have hsub : {ω | u ≤ |∑ i : Fin d, ξ i ω|} ⊆
      {ω | u ≤ ∑ i : Fin d, ξ i ω} ∪ {ω | u ≤ ∑ i : Fin d, -ξ i ω} := fun ω hω ↦ by
    change u ≤ |∑ i : Fin d, ξ i ω| at hω
    simp only [Set.mem_union, Set.mem_ofPred, Finset.sum_neg_distrib]
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  calc μ.real {ω | u ≤ |∑ i : Fin d, ξ i ω|}
      ≤ μ.real ({ω | u ≤ ∑ i : Fin d, ξ i ω} ∪ {ω | u ≤ ∑ i : Fin d, -ξ i ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | u ≤ ∑ i : Fin d, ξ i ω} + μ.real {ω | u ≤ ∑ i : Fin d, -ξ i ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * min (u ^ 2 / (s ^ 2 * (d : ℝ))) (u / s)) := by linarith

/-- Euclidean norm concentration for coordinate-wise sub-Gaussian vectors with proxy variance
`σ^2 / d` (`lemma:norm-concentration`). -/
lemma prob_norm_sub_two_sigma_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {z : Ω → EuclideanSpace ℝ (Fin d)} {σ u : ℝ}
    (hσ : 0 ≤ σ) (hu : 0 < u) (hz : IsSubGaussianCoordVec z (σ ^ 2 / (d : ℝ)) μ) :
    μ.real {ω | u ≤ ‖z ω‖ - 2 * σ} ≤ Real.exp (-(d : ℝ) * u ^ 2 / (128 * σ ^ 2)) := by
  by_cases hd : d = 0
  · subst hd
    have hempty : {ω : Ω | u ≤ ‖z ω‖ - 2 * σ} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      have h0 : z ω = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
      linarith
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · rw [isSubGaussianCoordVec_def] at hz
      have hzero : ∀ j : Fin d, (fun ω ↦ z ω j) =ᵐ[μ] 0 := fun j ↦ by
        have h := hz.2.2 j
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          Real.toNNReal_zero] at h
        exact h.ae_eq_zero_of_hasSubgaussianMGF_zero
      have hnorm0 : ∀ᵐ ω ∂μ, ‖z ω‖ = 0 := by
        filter_upwards [ae_all_iff.mpr hzero] with ω hω
        have hz0 : z ω = 0 := by ext j; exact hω j
        rw [hz0, norm_zero]
      have hmeas0 : μ {ω | u ≤ ‖z ω‖} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hnorm0] with ω hω
        simp [hω, not_le_of_gt hu]
      simp only [mul_zero, sub_zero, Measure.real_def, hmeas0, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
    · let σ_d : ℝ := σ / Real.sqrt (d : ℝ)
      have hσ_d_pos : 0 < σ_d := div_pos hσ_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos))
      have hσ_d_sq : σ_d ^ 2 = σ ^ 2 / (d : ℝ) := by
        dsimp [σ_d]
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      rw [isSubGaussianCoordVec_def] at hz
      let X : Fin d → Ω → ℝ := fun j ω ↦ (z ω j) ^ 2 - ∫ ω', (z ω' j) ^ 2 ∂μ
      have hX_subE : ∀ j : Fin d, IsSubExponentialPaper (X j) (16 * σ_d ^ 2) μ := fun j ↦ by
        have hsubG : HasSubgaussianMGF (fun ω ↦ z ω j) (Real.toNNReal (σ_d ^ 2)) μ := by
          rw [hσ_d_sq]; exact hz.2.2 j
        exact isSubExponentialPaper_sq_sub_integral hσ_d_pos hsubG
      have hX_indep : iIndepFun X μ :=
        hz.2.1.comp (fun j x ↦ x ^ 2 - ∫ ω', (z ω' j) ^ 2 ∂μ)
          (fun _ ↦ (measurable_id.pow_const 2).sub_const _)
      have hmean_sum : ∑ j : Fin d, ∫ ω', (z ω' j) ^ 2 ∂μ ≤ 4 * σ ^ 2 := by
        have hle := integral_norm_sq_le_of_isSubGaussianCoordVec
          (by rw [isSubGaussianCoordVec_def]; exact hz :
            IsSubGaussianCoordVec z (σ ^ 2 / (d : ℝ)) μ)
        rw [show (fun ω ↦ ‖z ω‖ ^ 2) = fun ω ↦ ∑ j : Fin d, (z ω j) ^ 2 by
          ext ω; rw [EuclideanSpace.real_norm_sq_eq],
          integral_finsetSum _ fun j _ ↦ ((hz.2.2 j).memLp 2).integrable_sq] at hle
        linarith [sq_nonneg σ]
      let w : ℝ := u / (2 * σ)
      have hw_pos : 0 < w := by positivity
      let v : ℝ := 4 * σ ^ 2 * max (w ^ 2) w
      have hv_pos : 0 < v := mul_pos (by positivity) (lt_max_of_lt_right hw_pos)
      have hsub : {ω | u ≤ ‖z ω‖ - 2 * σ} ⊆ {ω | v ≤ ∑ j : Fin d, X j ω} := fun ω hω ↦ by
        change u ≤ ‖z ω‖ - 2 * σ at hω
        change v ≤ ∑ j : Fin d, X j ω
        have hnorm_ge : 2 * σ + u ≤ ‖z ω‖ := by linarith
        have hsq_ge : (2 * σ + u) ^ 2 ≤ ‖z ω‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hnorm_ge 2
        have hv_le : v ≤ (2 * σ + u) ^ 2 - 4 * σ ^ 2 := by
          dsimp [v, w]
          rcases max_choice ((u / (2 * σ)) ^ 2) (u / (2 * σ)) with hm | hm <;> rw [hm]
          · have : 4 * σ ^ 2 * (u / (2 * σ)) ^ 2 = u ^ 2 := by field_simp [hσ_pos.ne']; ring
            nlinarith
          · have : 4 * σ ^ 2 * (u / (2 * σ)) = 2 * σ * u := by field_simp [hσ_pos.ne']; ring
            nlinarith [sq_nonneg u]
        have hsum_eq : ∑ j : Fin d, X j ω =
            ‖z ω‖ ^ 2 - ∑ j : Fin d, ∫ ω', (z ω' j) ^ 2 ∂μ := by
          dsimp [X]
          rw [Finset.sum_sub_distrib, EuclideanSpace.real_norm_sq_eq]
        rw [hsum_eq]
        linarith
      have hbern := (measureReal_mono hsub).trans
        (measureReal_sum_ge_le_of_isSubExponentialPaper hX_indep hX_subE hv_pos)
      refine hbern.trans (Real.exp_le_exp.mpr ?_)
      have hs_eq : 16 * σ_d ^ 2 = 16 * σ ^ 2 / (d : ℝ) := by rw [hσ_d_sq]; ring
      rw [hs_eq]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
      have hterm1 : (d : ℝ) * u ^ 2 / (64 * σ ^ 2) ≤
          v ^ 2 / ((16 * σ ^ 2 / (d : ℝ)) ^ 2 * (d : ℝ)) := by
        have hw_max : w ≤ max (w ^ 2) w := le_max_right _ _
        have hv_ge : 2 * σ * u ≤ v := by
          calc 2 * σ * u = 4 * σ ^ 2 * w := by dsimp [w]; field_simp [hσ_pos.ne']; ring
            _ ≤ 4 * σ ^ 2 * max (w ^ 2) w := mul_le_mul_of_nonneg_left hw_max (by positivity)
        have hv2 : (2 * σ * u) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (by positivity) hv_ge 2
        calc (d : ℝ) * u ^ 2 / (64 * σ ^ 2)
            = (2 * σ * u) ^ 2 / ((16 * σ ^ 2 / (d : ℝ)) ^ 2 * (d : ℝ)) := by
              field_simp [hσ_pos.ne', hd_ne]; ring
          _ ≤ v ^ 2 / ((16 * σ ^ 2 / (d : ℝ)) ^ 2 * (d : ℝ)) :=
              div_le_div_of_nonneg_right hv2 (by positivity)
      have hterm2 : (d : ℝ) * u ^ 2 / (64 * σ ^ 2) ≤ v / (16 * σ ^ 2 / (d : ℝ)) := by
        have hw2_max : w ^ 2 ≤ max (w ^ 2) w := le_max_left _ _
        have hv_ge : u ^ 2 ≤ v := by
          calc u ^ 2 = 4 * σ ^ 2 * w ^ 2 := by dsimp [w]; field_simp [hσ_pos.ne']; ring
            _ ≤ 4 * σ ^ 2 * max (w ^ 2) w := mul_le_mul_of_nonneg_left hw2_max (by positivity)
        calc (d : ℝ) * u ^ 2 / (64 * σ ^ 2)
            ≤ (d : ℝ) * u ^ 2 / (16 * σ ^ 2) := by
              have : 0 ≤ (d : ℝ) * u ^ 2 / (64 * σ ^ 2) := by positivity
              linarith [show (d : ℝ) * u ^ 2 / (16 * σ ^ 2) =
                4 * ((d : ℝ) * u ^ 2 / (64 * σ ^ 2)) by ring]
          _ = u ^ 2 / (16 * σ ^ 2 / (d : ℝ)) := by field_simp [hσ_pos.ne', hd_ne]
          _ ≤ v / (16 * σ ^ 2 / (d : ℝ)) := div_le_div_of_nonneg_right hv_ge (by positivity)
      have hmin_ge : (d : ℝ) * u ^ 2 / (64 * σ ^ 2) ≤
          min (v ^ 2 / ((16 * σ ^ 2 / (d : ℝ)) ^ 2 * (d : ℝ))) (v / (16 * σ ^ 2 / (d : ℝ))) :=
        le_min hterm1 hterm2
      have hrew : -(d : ℝ) * u ^ 2 / (128 * σ ^ 2) =
          -(1 / 2 : ℝ) * ((d : ℝ) * u ^ 2 / (64 * σ ^ 2)) := by ring
      rw [hrew]
      linarith

/-- Strict-radius tail bound `P(r < ‖z‖_2) ≤ exp (-d * (r - 2 * σ)^2 / (128 * σ^2))` for `2 * σ < r`
(`lemma:delta_X-radius`). -/
lemma prob_norm_gt_le_of_isSubGaussianCoordVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {z : Ω → EuclideanSpace ℝ (Fin d)} {σ r : ℝ}
    (hσ : 0 ≤ σ) (hr : 2 * σ < r) (hz : IsSubGaussianCoordVec z (σ ^ 2 / (d : ℝ)) μ) :
    μ.real {ω | r < ‖z ω‖} ≤ Real.exp (-(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2)) := by
  have hsub : {ω | r < ‖z ω‖} ⊆ {ω | r - 2 * σ ≤ ‖z ω‖ - 2 * σ} := fun ω hω ↦ by
    simp only [Set.mem_ofPred] at hω ⊢
    linarith
  exact (measureReal_mono hsub).trans (prob_norm_sub_two_sigma_ge_le hσ (sub_pos.mpr hr) hz)

/-- Union-bound radius estimate `P(∃ i, r < ‖z_i‖_2) ≤ n * exp (-d * (r - 2 * σ)^2 / (128 * σ^2))`
(`lemma:delta_X-radius`). -/
lemma prob_exists_norm_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d n : ℕ} {z : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {σ r : ℝ}
    (hσ : 0 ≤ σ) (hr : 2 * σ < r)
    (hz : ∀ i, IsSubGaussianCoordVec (z i) (σ ^ 2 / (d : ℝ)) μ) :
    μ.real {ω | ∃ i : Fin n, r < ‖z i ω‖} ≤
      (n : ℝ) * Real.exp (-(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2)) := by
  have hset : {ω | ∃ i : Fin n, r < ‖z i ω‖} = ⋃ i ∈ (Finset.univ : Finset (Fin n)),
      {ω | r < ‖z i ω‖} := by ext ω; simp
  rw [hset]
  calc μ.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), {ω | r < ‖z i ω‖})
      ≤ ∑ i : Fin n, μ.real {ω | r < ‖z i ω‖} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin n, Real.exp (-(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ prob_norm_gt_le_of_isSubGaussianCoordVec hσ hr (hz i)
    _ = (n : ℝ) * Real.exp (-(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Complementary all-bounded radius estimate `1 - n * exp (...) ≤ P(∀ i, ‖z_i‖_2 ≤ r)`
(`lemma:delta_X-radius`). -/
lemma prob_forall_norm_le_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d n : ℕ} {z : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {σ r : ℝ}
    (hσ : 0 ≤ σ) (hr : 2 * σ < r) (hz_meas : ∀ i, Measurable (z i))
    (hz : ∀ i, IsSubGaussianCoordVec (z i) (σ ^ 2 / (d : ℝ)) μ) :
    1 - (n : ℝ) * Real.exp (-(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2)) ≤
      μ.real {ω | ∀ i : Fin n, ‖z i ω‖ ≤ r} := by
  have hgood_meas : MeasurableSet {ω | ∀ i : Fin n, ‖z i ω‖ ≤ r} := by
    have heq : {ω | ∀ i : Fin n, ‖z i ω‖ ≤ r} = ⋂ i : Fin n, {ω | ‖z i ω‖ ≤ r} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hz_meas i).norm measurable_const
  have hcompl : ({ω | ∀ i : Fin n, ‖z i ω‖ ≤ r})ᶜ = {ω | ∃ i : Fin n, r < ‖z i ω‖} := by
    ext ω; simp
  have hprob : μ.real {ω | ∀ i : Fin n, ‖z i ω‖ ≤ r} =
      1 - μ.real {ω | ∃ i : Fin n, r < ‖z i ω‖} := by
    rw [← hcompl, probReal_compl_eq_one_sub hgood_meas]; ring
  rw [hprob]
  linarith [prob_exists_norm_gt_le hσ hr hz]

/-- Almost-everywhere fiber `IsSubGaussianCoordVec` property for the conditional noise vectors
`v t i` under `condExpKernel μ (inputSigmaAlg x₁)` (`assumption:data`). -/
lemma ae_isSubGaussianCoordVec_condExpKernel_noise {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {d_x d_y T m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)} {σ ν : ℝ}
    (hdm : IsDataModel μ g x₁ v σ ν) (t : Fin T) (i : Fin m) :
    ∀ᵐ ω' ∂(μ.trim (inputSigmaAlg_le hdm.x₁_meas)),
      IsSubGaussianCoordVec (v t i) (ν ^ 2)
        (condExpKernel μ (inputSigmaAlg x₁) ω') := by
  let hm := inputSigmaAlg_le hdm.x₁_meas
  let κ := condExpKernel μ (inputSigmaAlg x₁)
  have hsubG : ∀ j : Fin d_y, ∀ᵐ ω' ∂(μ.trim hm),
      HasSubgaussianMGF (fun ω ↦ v t i ω j) (Real.toNNReal (ν ^ 2)) (κ ω') := fun j ↦ by
    have hk : Kernel.HasSubgaussianMGF (fun ω ↦ v t i ω j) (Real.toNNReal (ν ^ 2)) κ (μ.trim hm) :=
      hdm.v_cond_subG t i j
    filter_upwards [hk.ae_forall_integrable_exp_mul, hk.mgf_le] with ω' hint hmgf
    exact ⟨hint, hmgf⟩
  filter_upwards [hdm.v_cond_indep, ae_all_iff.mpr hsubG] with ω' hindep hcoord
  rw [isSubGaussianCoordVec_def]
  refine ⟨sq_nonneg ν, ?_, hcoord⟩
  exact hindep.precomp (g := fun j : Fin d_y ↦ (t, i, j))
    (fun _ _ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2)

/-- Single-sample norm tail bound for conditionally `ν^2`-sub-Gaussian noise `v t i` when
`2 * ν * √d_y < r_v` (`prop:final_e_2_n`). -/
lemma prob_condNoise_norm_gt_le {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y T m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)} {σ ν r_v : ℝ}
    (hdm : IsDataModel μ g x₁ v σ ν) (hr : 2 * ν * Real.sqrt (d_y : ℝ) < r_v)
    (t : Fin T) (i : Fin m) :
    μ.real {ω | r_v < ‖v t i ω‖} ≤
      Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) := by
  by_cases hdy : d_y = 0
  · subst hdy
    have hempty : {ω : Ω | r_v < ‖v t i ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      have h0 : v t i ω = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
      simp only [CharP.cast_eq_zero, Real.sqrt_zero, mul_zero] at hr
      linarith
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  · have hdy_pos : (0 : ℝ) < (d_y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdy)
    let hm := inputSigmaAlg_le hdm.x₁_meas
    let κ := condExpKernel μ (inputSigmaAlg x₁)
    let S : Set Ω := {ω | r_v < ‖v t i ω‖}
    have hS : MeasurableSet S := measurableSet_lt measurable_const (hdm.v_meas t i).norm
    let B : ℝ := Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2))
    have hfiber : ∀ᵐ ω' ∂μ, (κ ω').real S ≤ B := by
      refine ae_of_ae_trim hm ?_
      filter_upwards [ae_isSubGaussianCoordVec_condExpKernel_noise hdm t i] with ω' hvec
      let σ_v : ℝ := ν * Real.sqrt (d_y : ℝ)
      have hσ_v_nn : 0 ≤ σ_v := mul_nonneg hdm.nu_nonneg (Real.sqrt_nonneg _)
      have hσ_v_sq : σ_v ^ 2 / (d_y : ℝ) = ν ^ 2 := by
        dsimp [σ_v]
        rw [mul_pow, Real.sq_sqrt hdy_pos.le, mul_div_cancel_right₀ _ hdy_pos.ne']
      have hvec' : IsSubGaussianCoordVec (v t i) (σ_v ^ 2 / (d_y : ℝ)) (κ ω') := by
        rwa [hσ_v_sq]
      have hlt : 2 * σ_v < r_v := by dsimp [σ_v]; linarith
      have hb := prob_norm_gt_le_of_isSubGaussianCoordVec hσ_v_nn hlt hvec'
      have hexp_eq : -(d_y : ℝ) * (r_v - 2 * σ_v) ^ 2 / (128 * σ_v ^ 2) =
          -(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2) := by
        dsimp [σ_v]
        rw [mul_pow, Real.sq_sqrt hdy_pos.le]
        by_cases hν0 : ν = 0
        · simp [hν0]
        · field_simp [hdy_pos.ne', hν0]
      rwa [hexp_eq] at hb
    have hint_eq : μ.real S = ∫ ω', (κ ω').real S ∂μ := by
      have hae := condExpKernel_ae_eq_condExp (μ := μ) hm hS
      rw [integral_congr_ae hae, integral_condExp hm, integral_indicator_const 1 hS, smul_eq_mul,
        mul_one]
    rw [hint_eq]
    calc ∫ ω', (κ ω').real S ∂μ
        ≤ ∫ _ω', B ∂μ := integral_mono_ae
          (integrable_toReal_condExpKernel (μ := μ) (m := inputSigmaAlg x₁) hS)
          (integrable_const B) hfiber
      _ = B := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Union-bound noise radius estimate over `M : Finset (Fin T × Fin m)` (`prop:final_e_2_n`). -/
lemma prob_exists_mem_condNoise_norm_gt_le {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y T m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m))
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)} {σ ν r_v : ℝ}
    (hdm : IsDataModel μ g x₁ v σ ν) (hr : 2 * ν * Real.sqrt (d_y : ℝ) < r_v) :
    μ.real {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖} ≤
      (M.card : ℝ) * Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) := by
  have hset : {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖} = ⋃ q ∈ M, {ω | r_v < ‖v q.1 q.2 ω‖} := by
    ext ω; simp
  rw [hset]
  calc μ.real (⋃ q ∈ M, {ω | r_v < ‖v q.1 q.2 ω‖})
      ≤ ∑ q ∈ M, μ.real {ω | r_v < ‖v q.1 q.2 ω‖} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ M, Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) :=
        Finset.sum_le_sum fun q _ ↦ prob_condNoise_norm_gt_le hdm hr q.1 q.2
    _ = (M.card : ℝ) * Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Union-bound noise radius estimate over all `(t, i) ∈ Fin T × Fin m` (`prop:Mf_t`). -/
lemma prob_exists_all_condNoise_norm_gt_le {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y T m : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)} {σ ν r_v : ℝ}
    (hdm : IsDataModel μ g x₁ v σ ν) (hr : 2 * ν * Real.sqrt (d_y : ℝ) < r_v) :
    μ.real {ω | ∃ (t : Fin T) (i : Fin m), r_v < ‖v t i ω‖} ≤
      ((T * m : ℕ) : ℝ) *
        Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) := by
  have heq : {ω | ∃ (t : Fin T) (i : Fin m), r_v < ‖v t i ω‖} =
      {ω | ∃ q ∈ (Finset.univ : Finset (Fin T × Fin m)), r_v < ‖v q.1 q.2 ω‖} := by
    ext ω; simp [Prod.exists]
  rw [heq]
  simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using
    prob_exists_mem_condNoise_norm_gt_le (Finset.univ : Finset (Fin T × Fin m)) hdm hr

end Concentration

/-! ## 4. Covering Nets (`lemma:|F|<|Theta|`, `lemma:epsilon-net-size`) and Moment Finiteness -/

section CoveringAndMoments

/-- Mapping an `ε`-cover of `Θ` through an `L_F`-Lipschitz parameterization produces an
`(L_F * ε)`-net of `functionClass Θ fParam` (`lemma:|F|<|Theta|`). -/
lemma isCover_image_fParam {d_x d_y p : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F : ℝ} (hL : 0 ≤ L_F) {ε : ℝ≥0}
    (hlip : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, normF (fParam θ - fParam θ') ≤ L_F * ‖θ - θ'‖)
    {N : Finset (EuclideanSpace ℝ (Fin p))} (hNsub : (N : Set _) ⊆ Θ)
    (hcover : Metric.IsCover ε Θ (N : Set _)) :
    ∀ f ∈ functionClass Θ fParam, ∃ θ' ∈ N, normF (f - fParam θ') ≤ L_F * (ε : ℝ) := by
  intro f hf
  rcases (mem_functionClass).mp hf with ⟨θ, hθ, rfl⟩
  obtain ⟨θ', hθ'_set, hed⟩ := hcover hθ
  have hdist : ‖θ - θ'‖ ≤ (ε : ℝ) := by
    rw [← dist_eq_norm]
    exact dist_le_coe.mpr (edist_le_coe.mp hed)
  exact ⟨θ', Finset.mem_coe.mp hθ'_set,
    (hlip θ hθ θ' (hNsub hθ'_set)).trans (mul_le_mul_of_nonneg_left hdist hL)⟩

private lemma exists_theta_cover_card_le {p : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hbdd : Bornology.IsBounded Θ) {θ₀ : EuclideanSpace ℝ (Fin p)} (hθ₀ : θ₀ ∈ Θ)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin p)),
      N.Nonempty ∧ (N : Set _) ⊆ Θ ∧
      Metric.IsCover (Real.toNNReal η) Θ (N : Set _) ∧
      (N.card : ℝ) ≤ (1 + 2 * Metric.diam Θ / η) ^ p := by
  let r : ℝ≥0 := Real.toNNReal (Metric.diam Θ)
  have hr : (r : ℝ) = Metric.diam Θ := Real.coe_toNNReal _ Metric.diam_nonneg
  have hsub : Θ ⊆ Metric.closedBall θ₀ r := fun θ hθ ↦ by
    rw [Metric.mem_closedBall, hr]
    exact Metric.dist_le_diam_of_mem hbdd hθ hθ₀
  have hη_ne : Real.toNNReal η ≠ 0 := (Real.toNNReal_pos.mpr hη).ne'
  obtain ⟨N, hNsub, hcover, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    hη_ne hsub
  have hne : N.Nonempty := Finset.coe_nonempty.mp (hcover.nonempty ⟨θ₀, hθ₀⟩)
  rw [hr, Real.coe_toNNReal _ hη.le, finrank_euclideanSpace_fin] at hcard
  exact ⟨N, hne, hNsub, hcover, hcard⟩

/-- Volumetric covering bound on a bounded nonempty parameter set `Θ ⊆ ℝ^p`
(`lemma:epsilon-net-size`). -/
lemma exists_finset_isCover_theta {p : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hbdd : Bornology.IsBounded Θ) (hne : Θ.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin p)),
      N.Nonempty ∧ (N : Set _) ⊆ Θ ∧
      Metric.IsCover (Real.toNNReal ε) Θ (N : Set _) ∧
      (N.card : ℝ) ≤ (1 + 2 * Metric.diam Θ / ε) ^ p := by
  obtain ⟨θ₀, hθ₀⟩ := hne
  exact exists_theta_cover_card_le hbdd hθ₀ hε

/-- Combined parameter-to-function `ε`-net existence and cardinality bound
`|F(ε)| ≤ (1 + 2 * L_F * diam(Θ) / ε)^p` (`lemma:|F|<|Theta|` and `lemma:epsilon-net-size`). -/
lemma exists_finset_eps_net_functionClass {d_x d_y p T : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G : ℝ} {K_G : ℝ → ℝ}
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N_F : Finset (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)),
      N_F.Nonempty ∧
      (N_F : Set _) ⊆ functionClass Θ fParam ∧
      (∀ f ∈ functionClass Θ fParam, ∃ f' ∈ N_F, normF (f - f') ≤ ε ∧ normF (f' - f) ≤ ε) ∧
      (N_F.card : ℝ) ≤ (1 + 2 * (L_F * Metric.diam Θ) / ε) ^ p := by
  classical
  obtain ⟨θStar, hθStar, _⟩ := hΘ.realizable
  have hη : 0 < ε / L_F := div_pos hε hlip.L_F_pos
  obtain ⟨N_Θ, hN_ne, hN_sub, hcover, hcard⟩ :=
    exists_theta_cover_card_le hΘ.theta_bounded hθStar hη
  let N_F : Finset (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) := N_Θ.image fParam
  refine ⟨N_F, hN_ne.image fParam, ?_, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hf) with ⟨θ, hθ, rfl⟩
    exact (mem_functionClass).mpr ⟨θ, hN_sub (Finset.mem_coe.mpr hθ), rfl⟩
  · intro f hf
    rcases (mem_functionClass).mp hf with ⟨θ, hθ, rfl⟩
    obtain ⟨θ', hθ'_set, hed⟩ := hcover hθ
    have hdist : ‖θ - θ'‖ ≤ ε / L_F := by
      rw [← dist_eq_norm, ← Real.coe_toNNReal (ε / L_F) hη.le]
      exact dist_le_coe.mpr (edist_le_coe.mp hed)
    have hθ'_in_Θ : θ' ∈ Θ := hN_sub hθ'_set
    have h1 : normF (fParam θ - fParam θ') ≤ ε := by
      calc normF (fParam θ - fParam θ')
          ≤ L_F * ‖θ - θ'‖ := hlip.fParam_lipschitz θ hθ θ' hθ'_in_Θ
        _ ≤ L_F * (ε / L_F) := mul_le_mul_of_nonneg_left hdist hlip.L_F_pos.le
        _ = ε := mul_div_cancel₀ ε hlip.L_F_pos.ne'
    have h2 : normF (fParam θ' - fParam θ) ≤ ε := by
      have heq : fParam θ' - fParam θ = -(fParam θ - fParam θ') := by abel
      rw [heq, hlip.normF_neg]
      exact h1
    exact ⟨fParam θ', Finset.mem_image_of_mem fParam (Finset.mem_coe.mp hθ'_set), h1, h2⟩
  · calc (N_F.card : ℝ) ≤ (N_Θ.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      _ ≤ (1 + 2 * Metric.diam Θ / (ε / L_F)) ^ p := hcard
      _ = (1 + 2 * (L_F * Metric.diam Θ) / ε) ^ p := by
          congr 2
          field_simp [hlip.L_F_pos.ne', hε.ne']

/-- Uniform finiteness of `M_2` (`BddAbove secondMomentSet`) follows unconditionally from
sub-Gaussian inputs, bounded realizable `Θ`, and `IsDirectDiffLipschitz`
(`lemma:finite-kappa-M2`). -/
lemma bddAbove_secondMomentSet_of_assumptions {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d_x d_y p T : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ : ℝ} {K_G : ℝ → ℝ} {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {w : Fin T → ℝ}
    (hx₁₀ : IsSubGaussianCoordVec x₁₀ (σ ^ 2 / (d_x : ℝ)) μ)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G) :
    BddAbove (secondMomentSet μ (functionClass Θ fParam) fStar g x₁₀ w) := by
  obtain ⟨θStar, hθStar, hfStar⟩ := hΘ.realizable
  let C₀ : ℝ := K_G 0 * (L_F * Metric.diam Θ)
  refine ⟨2 * L_G ^ 2 * σ ^ 2 + 2 * C₀ ^ 2, ?_⟩
  intro r hr
  rcases (mem_secondMomentSet).mp hr with ⟨f, hf, t, _, rfl⟩
  rcases (mem_functionClass).mp hf with ⟨θ, hθ, rfl⟩
  have hθ_mem : fParam θ ∈ functionClass Θ fParam := (mem_functionClass).mpr ⟨θ, hθ, rfl⟩
  have hstar_mem : fParam θStar ∈ functionClass Θ fParam :=
    (mem_functionClass).mpr ⟨θStar, hθStar, rfl⟩
  have h0_le : ‖directDiff (fParam θ) fStar g t 0‖ ≤ C₀ := by
    have hlip0 := hlip.directDiff_lipschitz_f 0 le_rfl (fParam θ) hθ_mem
      (fParam θStar) hstar_mem t 0 (by simp)
    rw [hfStar, directDiff_self, sub_zero] at hlip0
    have hθ_dist : ‖θ - θStar‖ ≤ Metric.diam Θ :=
      Metric.dist_le_diam_of_mem hΘ.theta_bounded hθ hθStar
    calc ‖directDiff (fParam θ) fStar g t 0‖
        ≤ K_G 0 * normF (fParam θ - fParam θStar) := by rwa [hfStar]
      _ ≤ K_G 0 * (L_F * ‖θ - θStar‖) := mul_le_mul_of_nonneg_left
          (hlip.fParam_lipschitz θ hθ θStar hθStar) (hlip.K_G_nonneg 0 le_rfl)
      _ ≤ C₀ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hθ_dist hlip.L_F_pos.le) (hlip.K_G_nonneg 0 le_rfl)
  have hpt : ∀ ω : Ω, ‖directDiff (fParam θ) fStar g t (x₁₀ ω)‖ ^ 2 ≤
      2 * L_G ^ 2 * ‖x₁₀ ω‖ ^ 2 + 2 * C₀ ^ 2 := fun ω ↦ by
    have htri : ‖directDiff (fParam θ) fStar g t (x₁₀ ω)‖ ≤ L_G * ‖x₁₀ ω‖ + C₀ := by
      calc ‖directDiff (fParam θ) fStar g t (x₁₀ ω)‖
          ≤ ‖directDiff (fParam θ) fStar g t (x₁₀ ω) - directDiff (fParam θ) fStar g t 0‖ +
              ‖directDiff (fParam θ) fStar g t 0‖ := norm_le_norm_sub_add _ _
        _ ≤ L_G * ‖x₁₀ ω‖ + C₀ := add_le_add
            (by simpa using hlip.directDiff_lipschitz_z (fParam θ) hθ_mem t (x₁₀ ω) 0) h0_le
    have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans h0_le
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (L_G * ‖x₁₀ ω‖ - C₀)]
  by_cases hint : Integrable (fun ω ↦ ‖directDiff (fParam θ) fStar g t (x₁₀ ω)‖ ^ 2) μ
  · have hnorm_int : Integrable (fun ω ↦ ‖x₁₀ ω‖ ^ 2) μ := by
      rw [isSubGaussianCoordVec_def] at hx₁₀
      rw [show (fun ω ↦ ‖x₁₀ ω‖ ^ 2) = fun ω ↦ ∑ j : Fin d_x, (x₁₀ ω j) ^ 2 by
        ext ω; rw [EuclideanSpace.real_norm_sq_eq]]
      exact integrable_finsetSum _ fun j _ ↦ ((hx₁₀.2.2 j).memLp 2).integrable_sq
    have hmono := integral_mono hint
      ((hnorm_int.const_mul (2 * L_G ^ 2)).add (integrable_const (2 * C₀ ^ 2))) hpt
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add (hnorm_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    have hx_sq := integral_norm_sq_le_of_isSubGaussianCoordVec hx₁₀
    nlinarith [mul_le_mul_of_nonneg_left hx_sq (by positivity : 0 ≤ 2 * L_G ^ 2)]
  · rw [integral_undef hint]
    positivity

/-- When the hypothesis class `F` is finite, both `M_2` and `κ` are bounded above
(`lemma:finite-kappa-M2` on finite classes). -/
lemma hasUniformMomentBounds_of_finite {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    (hF : F.Finite)
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) (w : Fin T → ℝ) :
    HasUniformMomentBounds μ F fStar g x₁₀ w := by
  have hprod : (F ×ˢ (Set.univ : Set (Fin T))).Finite := hF.prod Set.finite_univ
  refine ⟨?_, ?_⟩
  · refine (hprod.image fun p ↦ ∫ ω, ‖directDiff p.1 fStar g p.2 (x₁₀ ω)‖ ^ 2 ∂μ).bddAbove.mono ?_
    intro r hr
    rcases (mem_secondMomentSet).mp hr with ⟨f, hf, t, _, rfl⟩
    exact ⟨(f, t), ⟨hf, trivial⟩, rfl⟩
  · refine (hprod.image fun p ↦
      Real.sqrt (∫ ω, ‖directDiff p.1 fStar g p.2 (x₁₀ ω)‖ ^ 4 ∂μ) /
        (∫ ω, ‖directDiff p.1 fStar g p.2 (x₁₀ ω)‖ ^ 2 ∂μ)).bddAbove.mono ?_
    intro r hr
    rcases (mem_kurtosisRatioSet).mp hr with ⟨f, hf, _, t, _, rfl⟩
    exact ⟨(f, t), ⟨hf, trivial⟩, rfl⟩

end CoveringAndMoments

end Papers.arxiv_2604_17578
