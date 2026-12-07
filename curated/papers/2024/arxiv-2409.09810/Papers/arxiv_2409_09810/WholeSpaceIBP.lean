module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Flock, Shuigen Liu, Yiqiu Dong, Xin
   T. Tong, "Local MALA-within-Gibbs for Bayesian Image Deblurring with Total Variation Prior",
   arXiv:2409.09810, https://arxiv.org/abs/2409.09810, DOI: https://doi.org/10.1137/24m1694781.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.Convolution.HolderMollifier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Whole-Space Divergence and Boltzmann–Stein Integration by Parts

Whole-space Euclidean divergence integration, Boltzmann normalized density measures, Stein
integration by parts for `Δ u - ⟪∇ V, ∇ u⟫_ℝ`, bounded-gradient uniqueness up to an additive
constant, and a 1D non-uniqueness counterexample showing sharpness of the bounded-gradient
hypothesis.

## Main declarations

* `Papers.«arxiv-2409.09810».integral_sum_fderiv_single_eq_zero_of_integrable`,
  `Papers.«arxiv-2409.09810».integral_sum_fderiv_single_eq_zero`: whole-space vanishing of the
  Euclidean divergence `∑ α, ∂_α F_α` for integrable `C¹` vector fields with integrable divergence,
  and in particular under Gaussian tail decay.
* `Papers.«arxiv-2409.09810».isProbabilityMeasure_boltzmann`,
  `Papers.«arxiv-2409.09810».integrable_boltzmann_of_poly_growth`: probability normalization and
  polynomial-moment integrability for coercive Boltzmann measures
  `ProbabilityTheory.normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))`.
* `Papers.«arxiv-2409.09810».integral_laplacian_sub_inner_gradient_boltzmann_eq_zero`,
  `Papers.«arxiv-2409.09810».integral_laplacian_sub_inner_boltzmann_of_tendsto`: smooth and
  dominated-limit Stein integration by parts `∫ (Δ u - ⟪∇ V, ∇ u⟫_ℝ) dν_V = 0`.
* `Papers.«arxiv-2409.09810».stein_poisson_unique_up_to_const`: bounded-gradient uniqueness up to a
  constant for solutions of `Δ u - ⟪∇ V, ∇ u⟫_ℝ = Δ u₂ - ⟪∇ V, ∇ u₂⟫_ℝ`.
* `Papers.«arxiv-2409.09810».steinHomogeneous1DCounterexample`,
  `Papers.«arxiv-2409.09810».steinHomogeneous1DCounterexample_spec`: explicit non-constant `C²`
  solution of `Δ u - ⟪∇ V, ∇ u⟫_ℝ = 0` on `EuclideanSpace ℝ (Fin 1 × Fin 1)` with unbounded
  gradient.

## Source correspondence

* `arXiv:2409.09810v2` (`final.tex`), Appendix B.1 (`\label{eq:PoisEqn}`, `\label{eq:Pf_ctr1}`,
  lines 968–988) and Appendix B.1.1 (`\label{lem:PoisGrad}`, lines 1034–1053): Stein–Poisson
  operator `L u = Δ u - ⟪∇ V, ∇ u⟫_ℝ`, whole-space integration by parts against smooth and
  non-smooth coercive Boltzmann densities, and uniqueness of bounded-gradient Stein–Poisson
  solutions up to a constant.

## Formalization notes

* Uniqueness up to an additive constant in `\label{lem:PoisGrad}` requires a growth condition such
  as bounded gradient (the class satisfied by the Stein–Poisson solution itself in
  `\label{eq:PoisGrad}`); on `ℝ¹`, `u(x) = ∫_0^x exp(V(t)) dt` satisfies `Δ u - ⟪∇ V, ∇ u⟫ = 0`
  globally without being constant (`steinHomogeneous1DCounterexample_spec`).
-/

public section

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2409_09810

/-! ### Gaussian-decay domination and polynomial moments -/

/-- Algebraic domination `(1 + r ^ k) * exp (-c * r ^ 2) ≤ 2 + (c / (k + 1))⁻¹ ^ (k + 1)` for
`r ≥ 0` and `c > 0`. -/
private lemma one_add_pow_mul_exp_neg_sq_le {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (k : ℕ) :
    (1 + r ^ k) * Real.exp (-c * r ^ 2) ≤ 2 + (c / (k + 1 : ℝ))⁻¹ ^ (k + 1) := by
  set δ : ℝ := c / (k + 1 : ℝ)
  have hδ : 0 < δ := by positivity
  have hexp_le_one : Real.exp (-c * r ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  rcases le_or_gt r 1 with hr1 | hr1
  · have hprod : (1 + r ^ k) * Real.exp (-c * r ^ 2) ≤ 2 * 1 :=
      mul_le_mul (by linarith [pow_le_one₀ (n := k) hr hr1]) hexp_le_one (Real.exp_pos _).le
        (by norm_num)
    linarith [(by positivity : 0 ≤ δ⁻¹ ^ (k + 1))]
  · have hrk : r ^ k ≤ (r ^ 2) ^ (k + 1) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hr1.le (by omega)
    have hδr : δ * r ^ 2 ≤ Real.exp (δ * r ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (δ * r ^ 2))
    have hpow : (δ * r ^ 2) ^ (k + 1) ≤ Real.exp (c * r ^ 2) := by
      calc (δ * r ^ 2) ^ (k + 1)
          ≤ Real.exp (δ * r ^ 2) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hδr (k + 1)
        _ = Real.exp ((k + 1 : ℕ) * (δ * r ^ 2)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (c * r ^ 2) := by congr 1; simp only [δ]; push_cast; field_simp
    have hscale : (r ^ 2) ^ (k + 1) = δ⁻¹ ^ (k + 1) * (δ * r ^ 2) ^ (k + 1) := by
      rw [← mul_pow, inv_mul_cancel_left₀ hδ.ne']
    have hterm : r ^ k * Real.exp (-c * r ^ 2) ≤ δ⁻¹ ^ (k + 1) := by
      calc r ^ k * Real.exp (-c * r ^ 2)
          ≤ (r ^ 2) ^ (k + 1) * Real.exp (-c * r ^ 2) :=
            mul_le_mul_of_nonneg_right hrk (Real.exp_pos _).le
        _ = δ⁻¹ ^ (k + 1) * ((δ * r ^ 2) ^ (k + 1) * Real.exp (-c * r ^ 2)) := by
            rw [hscale, mul_assoc]
        _ ≤ δ⁻¹ ^ (k + 1) * (Real.exp (c * r ^ 2) * Real.exp (-c * r ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (by positivity)
        _ = δ⁻¹ ^ (k + 1) := by
            rw [← Real.exp_add, show c * r ^ 2 + -c * r ^ 2 = 0 by ring, Real.exp_zero, mul_one]
    linarith [add_mul (1 : ℝ) (r ^ k) (Real.exp (-c * r ^ 2))]

/-- Every polynomial-times-Gaussian radial profile `(1 + ‖x‖ ^ k) * exp (-γ * ‖x‖ ^ 2)` (`γ > 0`)
is Lebesgue integrable on `EuclideanSpace ℝ ι`. -/
theorem integrable_one_add_pow_norm_mul_exp_neg_sq {ι : Type*} [Fintype ι] {γ : ℝ} (hγ : 0 < γ)
    (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ (1 + ‖x‖ ^ k) * Real.exp (-γ * ‖x‖ ^ 2)) volume := by
  set c : ℝ := γ / 2
  have hc : 0 < c := half_pos hγ
  set M : ℝ := (2 + (c / (k + 1 : ℝ))⁻¹ ^ (k + 1)) * Real.exp c
  refine ((TauCeti.integrable_exp_neg_mul_norm volume hc).const_mul M).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  have hpoly := one_add_pow_mul_exp_neg_sq_le hc (norm_nonneg x) k
  have hexp_lin : Real.exp (-c * ‖x‖ ^ 2) ≤ Real.exp c * Real.exp (-(c * ‖x‖)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖x‖ - 1 / 2)])
  rw [Real.norm_of_nonneg (by positivity), show -γ * ‖x‖ ^ 2 = -c * ‖x‖ ^ 2 + -c * ‖x‖ ^ 2 by
    simp only [c]; ring, Real.exp_add, ← mul_assoc]
  exact (mul_le_mul hpoly hexp_lin (Real.exp_pos _).le (by positivity)).trans_eq
    (by simp only [M, mul_assoc])

private lemma integrable_of_norm_le_exp_neg {ι : Type*} [Fintype ι]
    {V : EuclideanSpace ℝ ι → ℝ} {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hV_low : ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V x) {F : Type*} [NormedAddCommGroup F]
    {g : EuclideanSpace ℝ ι → F} (hg_meas : AEStronglyMeasurable g volume)
    (M : ℝ) (k : ℕ) (hg : ∀ x, ‖g x‖ ≤ Real.exp (-V x) * (M * (1 + ‖x‖ ^ k))) :
    Integrable g volume := by
  refine ((integrable_one_add_pow_norm_mul_exp_neg_sq hc₀ k).const_mul
    (max M 0 * Real.exp C₀)).mono' hg_meas (Eventually.of_forall fun x ↦ ?_)
  have hexp : Real.exp (-V x) ≤ Real.exp C₀ * Real.exp (-c₀ * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hV_low x])
  have hM : M * (1 + ‖x‖ ^ k) ≤ max M 0 * (1 + ‖x‖ ^ k) :=
    mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity)
  have h1 : Real.exp (-V x) * (M * (1 + ‖x‖ ^ k)) ≤
      (Real.exp C₀ * Real.exp (-c₀ * ‖x‖ ^ 2)) * (max M 0 * (1 + ‖x‖ ^ k)) :=
    (mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hexp (by positivity))
  exact (hg x).trans (h1.trans_eq (by ring))

/-! ### Whole-space divergence theorem on `EuclideanSpace ℝ ι` -/

/-- Continuous linear trace functional `H ↦ ∑ α, (H (single α 1)).ofLp α` on endomorphisms of
`EuclideanSpace ℝ ι`. -/
private noncomputable def endomorphismTraceCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
  ∑ α : ι, (EuclideanSpace.proj (𝕜 := ℝ) α).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single α 1))

private lemma endomorphismTraceCLM_fderiv_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hF : DifferentiableAt ℝ F x) :
    endomorphismTraceCLM ι (fderiv ℝ F x) =
      ∑ α : ι, fderiv ℝ (fun y ↦ (F y).ofLp α) x (EuclideanSpace.single α 1) := by
  simp only [endomorphismTraceCLM, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, EuclideanSpace.coe_proj]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hcomp : (fun y ↦ (F y).ofLp α) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) α) ∘ F := rfl
  rw [hcomp, ((EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp x hF.hasFDerivAt).fderiv]
  rfl

/-- Whole-space divergence theorem for integrable `C¹` vector fields with integrable divergence on
`EuclideanSpace ℝ ι`. -/
theorem integral_sum_fderiv_single_eq_zero_of_integrable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : ContDiff ℝ 1 F)
    (hF_int : Integrable F volume)
    (hdiv_int : Integrable (fun x ↦
      ∑ α : ι, fderiv ℝ (fun y ↦ (F y).ofLp α) x (EuclideanSpace.single α 1)) volume) :
    ∫ x, (∑ α : ι, fderiv ℝ (fun y ↦ (F y).ofLp α) x (EuclideanSpace.single α 1)) ∂volume = 0 := by
  let divF (x : EuclideanSpace ℝ ι) : ℝ :=
    ∑ α : ι, fderiv ℝ (fun y ↦ (F y).ofLp α) x (EuclideanSpace.single α 1)
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  set c₀ : ℝ := (radialSmoothBump (0 : EuclideanSpace ℝ ι))⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr radialSmoothBump_pos_at_zero
  let η (x : EuclideanSpace ℝ ι) : ℝ := c₀ * radialSmoothBump x
  have hη0 : η 0 = 1 := inv_mul_cancel₀ radialSmoothBump_pos_at_zero.ne'
  have hη_c1 : ContDiff ℝ 1 η := contDiff_const.mul contDiff_radialSmoothBump
  have hη_diff : Differentiable ℝ η := hη_c1.differentiable one_ne_zero
  have hη_supp : ∀ z : EuclideanSpace ℝ ι, 1 ≤ ‖z‖ → η z = 0 := fun z hz ↦ by
    dsimp only [η]; rw [radialSmoothBump_eq_zero_of_one_le_norm hz, mul_zero]
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ ι) 1)
      fun x hx ↦ mem_closedBall_zero_iff.mpr (le_of_not_gt fun h ↦ hx (hη_supp x h.le))
  obtain ⟨M₀, hM₀⟩ := hη_c1.continuous.bddAbove_range_of_hasCompactSupport hη_cs
  have hη_le : ∀ z, |η z| ≤ max M₀ 1 := fun z ↦ by
    rw [abs_of_nonneg (mul_nonneg hc₀_pos.le (radialSmoothBump_nonneg z))]
    exact (hM₀ (mem_range_self z)).trans (le_max_left _ _)
  obtain ⟨M₁, hM₁⟩ := (hη_c1.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    (hη_cs.fderiv ℝ).norm
  have hfη_le : ∀ z, ‖fderiv ℝ η z‖ ≤ max M₁ 0 := fun z ↦
    (hM₁ (mem_range_self z)).trans (le_max_left _ _)
  set B₀ : ℝ := max M₀ 1
  set B₁ : ℝ := (Fintype.card ι : ℝ) * max M₁ 0
  let ηSeq (k : ℕ) (x : EuclideanSpace ℝ ι) : ℝ := η (((k : ℝ) + 1)⁻¹ • x)
  let FSeq (k : ℕ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := ηSeq k x • F x
  have hdiv_seq_zero : ∀ k : ℕ,
      ∫ x, endomorphismTraceCLM ι (fderiv ℝ (FSeq k) x) ∂volume = 0 := fun k ↦ by
    have hrk : 0 < (k : ℝ) + 1 := by positivity
    have hFk_c1 : ContDiff ℝ 1 (FSeq k) :=
      (hη_c1.comp (contDiff_const_smul ((k : ℝ) + 1)⁻¹)).smul hF
    have hFk_cs : HasCompactSupport (FSeq k) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ ι) ((k : ℝ) + 1)) fun x hx ↦ ?_
      rw [mem_closedBall_zero_iff]; by_contra! hlt
      have h1 : 1 ≤ ‖((k : ℝ) + 1)⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk.le)]
        exact (le_inv_mul_iff₀ hrk).mpr (by linarith)
      exact hx (by simp [FSeq, ηSeq, hη_supp _ h1])
    have hint_fderiv : Integrable (fun x ↦ fderiv ℝ (FSeq k) x) volume :=
      (hFk_c1.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hFk_cs.fderiv ℝ)
    rw [(endomorphismTraceCLM ι).integral_comp_comm hint_fderiv,
      hFk_cs.integral_fderiv_eq_zero hFk_c1, map_zero]
  have hFSeq_formula : ∀ (k : ℕ) (x : EuclideanSpace ℝ ι),
      endomorphismTraceCLM ι (fderiv ℝ (FSeq k) x) =
        ηSeq k x * divF x +
          ∑ α : ι, fderiv ℝ (ηSeq k) x (EuclideanSpace.single α 1) * (F x).ofLp α := fun k x ↦ by
    have hηk_diff : DifferentiableAt ℝ (ηSeq k) x :=
      (hη_diff _).comp x (differentiableAt_id.const_smul ((k : ℝ) + 1)⁻¹)
    rw [show FSeq k = fun y ↦ ηSeq k y • F y from rfl, fderiv_fun_smul hηk_diff (hF_diff x),
      map_add, map_smul, smul_eq_mul, endomorphismTraceCLM_fderiv_eq_sum (hF_diff x)]
    congr 1
    simp only [endomorphismTraceCLM, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
  have hfderiv_ηSeq : ∀ (k : ℕ) (x : EuclideanSpace ℝ ι),
      ‖fderiv ℝ (ηSeq k) x‖ ≤ ((k : ℝ) + 1)⁻¹ * max M₁ 0 := fun k x ↦ by
    have hrk : 0 < (k : ℝ) + 1 := by positivity
    let S : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)
    have hcomp : ηSeq k = η ∘ ⇑S := rfl
    rw [hcomp, ((hη_diff (S x)).hasFDerivAt.comp x S.hasFDerivAt).fderiv]
    have hS : ‖S‖ ≤ ((k : ℝ) + 1)⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk.le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hrk.le) ContinuousLinearMap.norm_id_le
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hfη_le (S x)) hS (norm_nonneg _) (le_max_right _ _)).trans_eq (mul_comm _ _))
  have hterm1_bound : ∀ (k : ℕ) (x : EuclideanSpace ℝ ι),
      |∑ α : ι, fderiv ℝ (ηSeq k) x (EuclideanSpace.single α 1) * (F x).ofLp α| ≤
        ((k : ℝ) + 1)⁻¹ * B₁ * ‖F x‖ := fun k x ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (((k : ℝ) + 1)⁻¹ * max M₁ 0) * ‖F x‖)
        fun α _ ↦ ?_).trans_eq ?_)
    · rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      have hnorm1 : ‖EuclideanSpace.single α (1 : ℝ)‖ = 1 := by
        rw [← EuclideanSpace.basisFun_apply]; exact (EuclideanSpace.basisFun ι ℝ).norm_eq_one α
      have h1 : ‖fderiv ℝ (ηSeq k) x (EuclideanSpace.single α 1)‖ ≤
          ((k : ℝ) + 1)⁻¹ * max M₁ 0 := by
        simpa only [hnorm1, mul_one] using
          (ContinuousLinearMap.le_opNorm (fderiv ℝ (ηSeq k) x) (EuclideanSpace.single α 1)).trans
            (mul_le_mul_of_nonneg_right (hfderiv_ηSeq k x) (norm_nonneg _))
      exact mul_le_mul h1 (PiLp.norm_apply_le (F x) α) (norm_nonneg _) (by positivity)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, B₁]; ring
  have hbound : ∀ k : ℕ, ∀ᵐ x ∂volume,
      ‖endomorphismTraceCLM ι (fderiv ℝ (FSeq k) x)‖ ≤ B₀ * ‖divF x‖ + B₁ * ‖F x‖ := fun k ↦
    Eventually.of_forall fun x ↦ by
      have hrk1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [hFSeq_formula k x, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, ← Real.norm_eq_abs (divF x)]
        exact mul_le_mul_of_nonneg_right (hη_le _) (norm_nonneg _)
      · exact (hterm1_bound k x).trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left (by positivity) hrk1) (norm_nonneg _))
  have hlim : ∀ᵐ x ∂volume,
      Tendsto (fun k : ℕ ↦ endomorphismTraceCLM ι (fderiv ℝ (FSeq k) x)) atTop (𝓝 (divF x)) :=
    Eventually.of_forall fun x ↦ by
      have hinv0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hη_lim : Tendsto (fun k : ℕ ↦ ηSeq k x) atTop (𝓝 1) := by
        rw [← hη0]
        exact (hη_c1.continuous.tendsto 0).comp
          (by simpa only [zero_smul] using hinv0.smul_const x)
      have h1_lim : Tendsto
          (fun k : ℕ ↦ ∑ α : ι, fderiv ℝ (ηSeq k) x (EuclideanSpace.single α 1) * (F x).ofLp α)
          atTop (𝓝 0) :=
        squeeze_zero_norm' (a := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ * B₁ * ‖F x‖)
          (Eventually.of_forall fun k ↦ by
            simpa only [Real.norm_eq_abs] using hterm1_bound k x)
          (by simpa using (hinv0.mul_const B₁).mul_const ‖F x‖)
      have htot := (hη_lim.mul_const (divF x)).add h1_lim
      simp only [one_mul, add_zero] at htot
      exact htot.congr fun k ↦ (hFSeq_formula k x).symm
  have hmaj : Integrable (fun x ↦ B₀ * ‖divF x‖ + B₁ * ‖F x‖) volume :=
    (hdiv_int.norm.const_mul B₀).add (hF_int.norm.const_mul B₁)
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun x ↦ endomorphismTraceCLM ι (fderiv ℝ (FSeq k) x)) volume := fun k ↦ by
    have hFk_c1 : ContDiff ℝ 1 (FSeq k) :=
      (hη_c1.comp (contDiff_const_smul ((k : ℝ) + 1)⁻¹)).smul hF
    exact ((endomorphismTraceCLM ι).continuous.comp
      (hFk_c1.continuous_fderiv one_ne_zero)).aestronglyMeasurable
  exact tendsto_nhds_unique
    ((tendsto_integral_of_dominated_convergence _ hmeas hmaj hbound hlim).congr hdiv_seq_zero)
    tendsto_const_nhds

/-- Whole-space divergence theorem on `EuclideanSpace ℝ ι` for `C¹` vector fields with Gaussian
decay of `F` and `DF`. -/
theorem integral_sum_fderiv_single_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : ContDiff ℝ 1 F)
    {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ)
    (hF_decay : ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖ ^ 2) * Real.exp (-γ * ‖x‖ ^ 2))
    (hDF_decay : ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖ ^ 3) * Real.exp (-γ * ‖x‖ ^ 2)) :
    ∫ x, (∑ α : ι, fderiv ℝ (fun y ↦ (F y).ofLp α) x (EuclideanSpace.single α 1)) ∂volume = 0 := by
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hC' : 0 ≤ ‖endomorphismTraceCLM ι‖ * C := mul_nonneg (norm_nonneg _) hC
  have hF_int : Integrable F volume :=
    ((integrable_one_add_pow_norm_mul_exp_neg_sq hγ 2).const_mul C).mono'
      hF.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa only [mul_assoc] using hF_decay x)
  have hdiv_int : Integrable (fun x ↦
      ∑ α : ι, fderiv ℝ (fun y ↦ (F y).ofLp α) x (EuclideanSpace.single α 1)) volume := by
    refine ((integrable_one_add_pow_norm_mul_exp_neg_sq hγ 3).const_mul
      (‖endomorphismTraceCLM ι‖ * C)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (((endomorphismTraceCLM ι).continuous.comp
        (hF.continuous_fderiv one_ne_zero)).aestronglyMeasurable).congr
        (Eventually.of_forall fun x ↦ endomorphismTraceCLM_fderiv_eq_sum (hF_diff x))
    · rw [← endomorphismTraceCLM_fderiv_eq_sum (hF_diff x)]
      calc ‖endomorphismTraceCLM ι (fderiv ℝ F x)‖
          ≤ ‖endomorphismTraceCLM ι‖ * ‖fderiv ℝ F x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖endomorphismTraceCLM ι‖ * (C * (1 + ‖x‖ ^ 3) * Real.exp (-γ * ‖x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hDF_decay x) (norm_nonneg _)
        _ ≤ (‖endomorphismTraceCLM ι‖ * C) * ((1 + ‖x‖ ^ 3) * Real.exp (-γ * ‖x‖ ^ 2)) := by
            linarith [hC']
  exact integral_sum_fderiv_single_eq_zero_of_integrable hF hF_int hdiv_int

/-! ### Smooth and dominated-limit Boltzmann–Stein integration by parts -/

/-- Pointwise divergence formula `div (f • ∇ u) = f * Δ u + ⟪∇ f, ∇ u⟫_ℝ` for `C¹` weight `f` and
`C²` scalar function `u` on `EuclideanSpace ℝ ι`. -/
private lemma sum_fderiv_smul_gradient_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f u : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f x) (hu : ContDiffAt ℝ 2 u x) :
    (∑ α : ι, fderiv ℝ (fun y ↦ (f y • ∇ u y).ofLp α) x (EuclideanSpace.single α 1)) =
      f x * Δ u x + ⟪∇ f x, ∇ u x⟫_ℝ := by
  have hu_fderiv : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := (1 : ℕ)) le_rfl).differentiableAt one_ne_zero
  have hterm : ∀ α : ι,
      fderiv ℝ (fun y ↦ (f y • ∇ u y).ofLp α) x (EuclideanSpace.single α 1) =
        f x * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x
            (EuclideanSpace.single α 1) +
          (∇ f x).ofLp α * (∇ u x).ofLp α := fun α ↦ by
    have hcoord_grad : ∀ y : EuclideanSpace ℝ ι,
        (∇ u y).ofLp α = fderiv ℝ u y (EuclideanSpace.single α 1) := fun y ↦ by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    have hfun : (fun y ↦ (f y • ∇ u y).ofLp α) =
        fun y ↦ f y * fderiv ℝ u y (EuclideanSpace.single α 1) := by
      ext y; simp [hcoord_grad y]
    have hg_diff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x :=
      hu_fderiv.clm_apply (differentiableAt_const _)
    have hf_coord : fderiv ℝ f x (EuclideanSpace.single α 1) = (∇ f x).ofLp α := by
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    rw [hfun, fderiv_fun_mul hf hg_diff, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hf_coord, ← hcoord_grad x]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun ι ℝ) hu_fderiv]
    simp [EuclideanSpace.basisFun_apply]
  · rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

private lemma gradient_exp_neg {ι : Type*} [Fintype ι] {V : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hV : DifferentiableAt ℝ V x) :
    ∇ (fun y ↦ Real.exp (-V y)) x = (-Real.exp (-V x)) • ∇ V x := by
  have hd : HasDerivAt (Real.exp ∘ Neg.neg) (-Real.exp (-V x)) (V x) := by
    simpa using (Real.hasDerivAt_exp (-V x)).comp (V x) (hasDerivAt_neg (V x))
  exact (hd.comp_hasGradientAt hV.hasGradientAt).gradient

private lemma abs_stein_le_quadratic {ι : Type*} [Fintype ι]
    {V u : EuclideanSpace ℝ ι → ℝ} {L₀ B₁ B₂ : ℝ} (hL₀ : 0 ≤ L₀)
    {x : EuclideanSpace ℝ ι} (hV_g : ‖∇ V x‖ ≤ L₀ * (1 + ‖x‖))
    (hu_g : ‖∇ u x‖ ≤ B₁) (hu_l : |Δ u x| ≤ B₂ * (1 + ‖x‖ ^ 2)) :
    |Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ| ≤
      (max B₂ 0 + 2 * L₀ * max B₁ 0) * (1 + ‖x‖ ^ 2) := by
  set M₁ : ℝ := max B₁ 0
  have h1x : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  have hinner : |⟪∇ V x, ∇ u x⟫_ℝ| ≤ 2 * L₀ * M₁ * (1 + ‖x‖ ^ 2) := by
    calc |⟪∇ V x, ∇ u x⟫_ℝ|
        ≤ ‖∇ V x‖ * ‖∇ u x‖ := abs_real_inner_le_norm _ _
      _ ≤ (L₀ * (1 + ‖x‖)) * M₁ :=
          mul_le_mul hV_g (hu_g.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      _ ≤ L₀ * (2 * (1 + ‖x‖ ^ 2)) * M₁ := by gcongr
      _ = 2 * L₀ * M₁ * (1 + ‖x‖ ^ 2) := by ring
  have hlap : |Δ u x| ≤ max B₂ 0 * (1 + ‖x‖ ^ 2) :=
    hu_l.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine (abs_sub _ _).trans ?_; linarith

/-- Positive finite normalizing constant `0 < ∫⁻ x, ofReal (exp (-V x)) < ⊤` for a measurable
potential `V` with quadratic lower bound `c₀ * ‖x‖ ^ 2 - C₀ ≤ V x`. -/
theorem lintegral_exp_neg_pos_and_ne_top {ι : Type*} [Fintype ι]
    {V : EuclideanSpace ℝ ι → ℝ} (hV_meas : Measurable V)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hV_low : ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V x) :
    (0 < ∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂volume) ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂volume) ≠ ⊤ := by
  let p : EuclideanSpace ℝ ι → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-V x))
  have hp_meas : Measurable p := (Real.continuous_exp.measurable.comp hV_meas.neg).ennreal_ofReal
  have hp_pos : 0 < ∫⁻ x, p x ∂volume := by
    rw [lintegral_pos_iff_support hp_meas]
    have hsupp : Function.support p = Set.univ := by ext x; simp [p, Real.exp_pos]
    rw [hsupp]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ ι) zero_lt_one)
      (measure_mono (subset_univ _))
  have hint : Integrable (fun x ↦ Real.exp (-V x)) volume :=
    integrable_of_norm_le_exp_neg hc₀ hV_low
      (Real.continuous_exp.measurable.comp hV_meas.neg).aestronglyMeasurable 1 0 fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero]
      linarith [Real.exp_pos (-V x)]
  have htop : (∫⁻ x, p x ∂volume) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  exact ⟨hp_pos, htop⟩

/-- The Boltzmann normalized density measure `ν_V ∝ exp (-V x) dx` is a probability measure on
`EuclideanSpace ℝ ι` whenever `V` is continuous and quadratically coercive. -/
theorem isProbabilityMeasure_boltzmann {ι : Type*} [Fintype ι]
    {V : EuclideanSpace ℝ ι → ℝ} (hV_cont : Continuous V)
    (hV_coercive : ∃ c₀ > 0, ∃ C₀, ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V x) :
    IsProbabilityMeasure
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) := by
  obtain ⟨c₀, hc₀, C₀, hV_low⟩ := hV_coercive
  obtain ⟨hpos, htop⟩ := lintegral_exp_neg_pos_and_ne_top hV_cont.measurable hc₀ hV_low
  exact isProbabilityMeasure_normalizedDensityMeasure hpos htop

/-- Any real-valued measurable function of at most polynomial growth is integrable under a
quadratically coercive Boltzmann measure `ν_V`. -/
theorem integrable_boltzmann_of_poly_growth {ι : Type*} [Fintype ι]
    {V : EuclideanSpace ℝ ι → ℝ} (hV_meas : Measurable V)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hV_low : ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V x)
    {g : EuclideanSpace ℝ ι → ℝ} (hg_meas : AEStronglyMeasurable g volume) {B : ℝ} {k : ℕ}
    (hg_growth : ∀ x, |g x| ≤ B * (1 + ‖x‖ ^ k)) :
    Integrable g (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) := by
  let p : EuclideanSpace ℝ ι → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-V x))
  have hp_meas : Measurable p := (Real.continuous_exp.measurable.comp hV_meas.neg).ennreal_ofReal
  obtain ⟨hpos, htop⟩ := lintegral_exp_neg_pos_and_ne_top hV_meas hc₀ hV_low
  rw [integrable_normalizedDensityMeasure_iff hp_meas hpos htop]
  have hmeas : AEStronglyMeasurable (fun x ↦ (p x).toReal * g x) volume :=
    ((((Real.continuous_exp.measurable.comp hV_meas.neg).aestronglyMeasurable).mul hg_meas)).congr
      (Eventually.of_forall fun x ↦ by simp [p, ENNReal.toReal_ofReal (Real.exp_pos _).le])
  exact integrable_of_norm_le_exp_neg hc₀ hV_low hmeas B k fun x ↦ by
    simp only [p, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hg_growth x) (Real.exp_pos _).le

private lemma integral_exp_neg_mul_stein_eq_zero {ι : Type*} [Fintype ι]
    {V u : EuclideanSpace ℝ ι → ℝ} (hV : ContDiff ℝ 2 V)
    {c₀ C₀ L₀ B₁ B₂ : ℝ} (hc₀ : 0 < c₀) (hL₀ : 0 ≤ L₀)
    (hV_low : ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V x) (hV_g : ∀ x, ‖∇ V x‖ ≤ L₀ * (1 + ‖x‖))
    (hu : ContDiff ℝ 2 u) (hu_g : ∀ x, ‖∇ u x‖ ≤ B₁)
    (hu_l : ∀ x, |Δ u x| ≤ B₂ * (1 + ‖x‖ ^ 2)) :
    ∫ x, Real.exp (-V x) * (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ) ∂volume = 0 := by
  classical
  let f (x : EuclideanSpace ℝ ι) : ℝ := Real.exp (-V x)
  let F (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := f x • ∇ u x
  have hf_c2 : ContDiff ℝ 2 f := Real.contDiff_exp.comp hV.neg
  have hF_c1 : ContDiff ℝ 1 F :=
    (hf_c2.of_le one_le_two).smul (hu.gradient_right (m := (1 : ℕ)) le_rfl)
  have hdiv_eq : ∀ x,
      (∑ α : ι, fderiv ℝ (fun y ↦ (F y).ofLp α) x (EuclideanSpace.single α 1)) =
        Real.exp (-V x) * (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ) := fun x ↦ by
    rw [sum_fderiv_smul_gradient_eq ((hf_c2.differentiable (by norm_num)) x) hu.contDiffAt,
      gradient_exp_neg ((hV.differentiable (by norm_num)) x), real_inner_smul_left]
    simp only [f]; ring
  have hF_int : Integrable F volume :=
    integrable_of_norm_le_exp_neg hc₀ hV_low hF_c1.continuous.aestronglyMeasurable
      (max B₁ 0) 0 fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero]
      have h1 := (hu_g x).trans (le_max_left B₁ 0)
      nlinarith [Real.exp_pos (-V x), le_max_right B₁ 0]
  have hdiv_cont : Continuous (fun x ↦ Real.exp (-V x) * (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ)) :=
    hf_c2.continuous.mul (hu.continuous_laplacian.sub
      ((hV.continuous_gradient (by norm_num)).inner (hu.continuous_gradient (by norm_num))))
  have hdiv_int : Integrable (fun x ↦ Real.exp (-V x) * (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ)) volume :=
    integrable_of_norm_le_exp_neg hc₀ hV_low hdiv_cont.aestronglyMeasurable
      (max B₂ 0 + 2 * L₀ * max B₁ 0) 2 fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (abs_stein_le_quadratic hL₀ (hV_g x) (hu_g x) (hu_l x)) (Real.exp_pos _).le
  rw [← integral_congr_ae (Eventually.of_forall hdiv_eq)]
  exact integral_sum_fderiv_single_eq_zero_of_integrable hF_c1 hF_int
    (hdiv_int.congr (Eventually.of_forall fun x ↦ (hdiv_eq x).symm))

private lemma boltzmann_integral_eq_zero {ι : Type*} [Fintype ι]
    {V h : EuclideanSpace ℝ ι → ℝ} (hV_meas : Measurable V)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hV_low : ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V x)
    (h0 : ∫ x, Real.exp (-V x) * h x ∂volume = 0) :
    ∫ x, h x ∂(normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) = 0 := by
  let p (x : EuclideanSpace ℝ ι) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-V x))
  have hp_meas : Measurable p := (Real.continuous_exp.measurable.comp hV_meas.neg).ennreal_ofReal
  obtain ⟨_, htop⟩ := lintegral_exp_neg_pos_and_ne_top hV_meas hc₀ hV_low
  rw [integral_normalizedDensityMeasure volume hp_meas htop, show (fun x ↦ (p x).toReal * h x) =
    fun x ↦ Real.exp (-V x) * h x by ext x; simp [p, ENNReal.toReal_ofReal (Real.exp_pos _).le],
    h0, zero_div]

/-- Smooth Boltzmann–Stein integration by parts: for a `C²` quadratically coercive potential `V`
with linearly bounded gradient and a `C²` test function `u` with bounded gradient and at most
quadratic-growth Laplacian, `∫ (Δ u - ⟪∇ V, ∇ u⟫_ℝ) dν_V = 0`. -/
theorem integral_laplacian_sub_inner_gradient_boltzmann_eq_zero {ι : Type*} [Fintype ι]
    {V u : EuclideanSpace ℝ ι → ℝ} (hV : ContDiff ℝ 2 V)
    (hV_coercive : ∃ c₀ > 0, ∃ C₀, ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V x)
    (hV_grad : ∃ L₀ ≥ 0, ∀ x, ‖∇ V x‖ ≤ L₀ * (1 + ‖x‖))
    (hu : ContDiff ℝ 2 u) (hu_grad : ∃ B₁, ∀ x, ‖∇ u x‖ ≤ B₁)
    (hu_lap : ∃ B₂, ∀ x, |Δ u x| ≤ B₂ * (1 + ‖x‖ ^ 2)) :
    ∫ x, (Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ)
      ∂(normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V x)))) = 0 := by
  obtain ⟨c₀, hc₀, C₀, hV_low⟩ := hV_coercive
  obtain ⟨L₀, hL₀, hV_g⟩ := hV_grad
  obtain ⟨B₁, hu_g⟩ := hu_grad
  obtain ⟨B₂, hu_l⟩ := hu_lap
  exact boltzmann_integral_eq_zero hV.continuous.measurable hc₀ hV_low
    (integral_exp_neg_mul_stein_eq_zero hV hc₀ hL₀ hV_low hV_g hu hu_g hu_l)

/-- Dominated-limit Boltzmann–Stein integration by parts for a limit potential `V₀` with a.e.
drift `g₀` approximated by smooth coercive potentials `V_seq`. -/
theorem integral_laplacian_sub_inner_boltzmann_of_tendsto {ι : Type*} [Fintype ι]
    {V₀ : EuclideanSpace ℝ ι → ℝ} {g₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V_seq : ℕ → EuclideanSpace ℝ ι → ℝ} (hV₀_meas : Measurable V₀)
    (hV_seq : ∀ k, ContDiff ℝ 2 (V_seq k)) {c₀ C₀ L₀ : ℝ} (hc₀ : 0 < c₀) (hL₀ : 0 ≤ L₀)
    (hV_low : ∀ k x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V_seq k x) (hV₀_low : ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V₀ x)
    (hV_grad : ∀ k x, ‖∇ (V_seq k) x‖ ≤ L₀ * (1 + ‖x‖))
    (hV_lim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ V_seq k x) atTop (𝓝 (V₀ x)))
    (hg_lim : ∀ᵐ x ∂volume, Tendsto (fun k ↦ ∇ (V_seq k) x) atTop (𝓝 (g₀ x)))
    {u : EuclideanSpace ℝ ι → ℝ} (hu : ContDiff ℝ 2 u) (hu_grad : ∃ B₁, ∀ x, ‖∇ u x‖ ≤ B₁)
    (hu_lap : ∃ B₂, ∀ x, |Δ u x| ≤ B₂ * (1 + ‖x‖ ^ 2)) :
    ∫ x, (Δ u x - ⟪g₀ x, ∇ u x⟫_ℝ)
      ∂(normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (Real.exp (-V₀ x)))) = 0 := by
  obtain ⟨B₁, hu_g⟩ := hu_grad
  obtain ⟨B₂, hu_l⟩ := hu_lap
  refine boltzmann_integral_eq_zero hV₀_meas hc₀ hV₀_low ?_
  set M₂ : ℝ := max B₂ 0 + 2 * L₀ * max B₁ 0
  have hbound : ∀ k : ℕ, ∀ᵐ x ∂volume,
      ‖Real.exp (-V_seq k x) * (Δ u x - ⟪∇ (V_seq k) x, ∇ u x⟫_ℝ)‖ ≤
        M₂ * Real.exp C₀ * ((1 + ‖x‖ ^ 2) * Real.exp (-c₀ * ‖x‖ ^ 2)) := fun k ↦
    Eventually.of_forall fun x ↦ by
      have hexp : Real.exp (-V_seq k x) ≤ Real.exp C₀ * Real.exp (-c₀ * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hV_low k x])
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hexp (abs_stein_le_quadratic hL₀ (hV_grad k x) (hu_g x) (hu_l x))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun x ↦ Real.exp (-V_seq k x) * (Δ u x - ⟪∇ (V_seq k) x, ∇ u x⟫_ℝ)) volume := fun k ↦
    ((Real.continuous_exp.comp (hV_seq k).continuous.neg).mul (hu.continuous_laplacian.sub
      (((hV_seq k).continuous_gradient (by norm_num)).inner
        (hu.continuous_gradient (by norm_num))))).aestronglyMeasurable
  have hlim : ∀ᵐ x ∂volume,
      Tendsto (fun k : ℕ ↦ Real.exp (-V_seq k x) * (Δ u x - ⟪∇ (V_seq k) x, ∇ u x⟫_ℝ))
        atTop (𝓝 (Real.exp (-V₀ x) * (Δ u x - ⟪g₀ x, ∇ u x⟫_ℝ))) := by
    filter_upwards [hV_lim, hg_lim] with x hxV hxg
    exact ((Real.continuous_exp.tendsto (-V₀ x)).comp hxV.neg).mul
      (tendsto_const_nhds.sub (hxg.inner tendsto_const_nhds))
  have hmaj : Integrable (fun x : EuclideanSpace ℝ ι ↦
      M₂ * Real.exp C₀ * ((1 + ‖x‖ ^ 2) * Real.exp (-c₀ * ‖x‖ ^ 2))) volume :=
    (integrable_one_add_pow_norm_mul_exp_neg_sq hc₀ 2).const_mul (M₂ * Real.exp C₀)
  exact tendsto_nhds_unique
    ((tendsto_integral_of_dominated_convergence _ hmeas hmaj hbound hlim).congr fun k ↦
      integral_exp_neg_mul_stein_eq_zero (hV_seq k) hc₀ hL₀ (hV_low k) (hV_grad k) hu hu_g hu_l)
    tendsto_const_nhds

/-! ### Bounded-gradient uniqueness up to a constant and 1D non-uniqueness counterexample -/

/-- Bounded-gradient uniqueness up to a constant for Stein–Poisson solutions: if `u₁, u₂` are `C²`
with bounded gradients and `Δ u₁ - ⟪∇ V, ∇ u₁⟫_ℝ = Δ u₂ - ⟪∇ V, ∇ u₂⟫_ℝ` everywhere for a `C²`
quadratically coercive potential `V`, then `u₁ - u₂` is constant. -/
theorem stein_poisson_unique_up_to_const {ι : Type*} [Fintype ι]
    {V u₁ u₂ : EuclideanSpace ℝ ι → ℝ} (hV : ContDiff ℝ 2 V)
    (hV_coercive : ∃ c₀ > 0, ∃ C₀, ∀ x, c₀ * ‖x‖ ^ 2 - C₀ ≤ V x)
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hu_grad : ∃ B, ∀ x, ‖∇ u₁ x‖ ≤ B ∧ ‖∇ u₂ x‖ ≤ B)
    (heq : ∀ x, Δ u₁ x - ⟪∇ V x, ∇ u₁ x⟫_ℝ = Δ u₂ x - ⟪∇ V x, ∇ u₂ x⟫_ℝ) :
    ∀ x, u₁ x - u₂ x = u₁ 0 - u₂ 0 := by
  classical
  obtain ⟨c₀, hc₀, C₀, hV_low⟩ := hV_coercive
  obtain ⟨B, hB⟩ := hu_grad
  let c_diff : EuclideanSpace ℝ ι → ℝ := fun _ ↦ u₁ 0 - u₂ 0
  let w : EuclideanSpace ℝ ι → ℝ := (u₁ - u₂) - c_diff
  have hw0 : w 0 = 0 := sub_self _
  have hw_c2 : ContDiff ℝ 2 w := (hu₁.sub hu₂).sub contDiff_const
  have hw_diff : Differentiable ℝ w := hw_c2.differentiable (by norm_num)
  have hw_grad_eq : ∀ x, ∇ w x = ∇ u₁ x - ∇ u₂ x := fun x ↦ by
    have h1 : DifferentiableAt ℝ u₁ x := hu₁.differentiable (by norm_num) x
    have h2 : DifferentiableAt ℝ u₂ x := hu₂.differentiable (by norm_num) x
    have hc0 : ∇ c_diff x = 0 := gradient_const x (u₁ 0 - u₂ 0)
    rw [show w = (u₁ - u₂) - c_diff from rfl,
      TauCeti.gradient_sub (h1.sub h2) (differentiableAt_const _),
      TauCeti.gradient_sub h1 h2, hc0, sub_zero]
  set M : ℝ := 2 * max B 0
  have hw_grad_le : ∀ x, ‖∇ w x‖ ≤ M := fun x ↦ by
    rw [hw_grad_eq x]
    have h1 := (hB x).1.trans (le_max_left B 0)
    have h2 := (hB x).2.trans (le_max_left B 0)
    exact (norm_sub_le _ _).trans (by simp only [M]; linarith)
  have hw_val_le : ∀ x, |w x| ≤ M * ‖x‖ := fun x ↦ by
    have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hw_diff z)
      (fun z _ ↦ by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hw_grad_le z)
      (mem_univ 0) (mem_univ x)
    simpa [hw0, Real.norm_eq_abs] using hlip
  have hw_pde : ∀ x, Δ w x = ⟪∇ V x, ∇ w x⟫_ℝ := fun x ↦ by
    have hΔ : Δ w x = Δ u₁ x - Δ u₂ x := by
      have h1 : Δ ((u₁ - u₂) - c_diff) x = Δ (u₁ - u₂) x - Δ c_diff x :=
        ((hu₁.sub hu₂).contDiffAt (x := x)).laplacian_sub (contDiffAt_const (c := u₁ 0 - u₂ 0))
      have h2 : Δ (u₁ - u₂) x = Δ u₁ x - Δ u₂ x :=
        (hu₁.contDiffAt (x := x)).laplacian_sub (hu₂.contDiffAt (x := x))
      have h0 : Δ c_diff x = 0 := by simp [c_diff]
      exact h1.trans (by rw [h2, h0, sub_zero])
    rw [hΔ, hw_grad_eq x, inner_sub_right]
    linarith [heq x]
  let f (x : EuclideanSpace ℝ ι) : ℝ := Real.exp (-V x) * w x
  let F (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := f x • ∇ w x
  have hf_c2 : ContDiff ℝ 2 f := (Real.contDiff_exp.comp hV.neg).mul hw_c2
  have hF_c1 : ContDiff ℝ 1 F :=
    (hf_c2.of_le one_le_two).smul (hw_c2.gradient_right (m := (1 : ℕ)) le_rfl)
  have hf_grad : ∀ x, ∇ f x = (-Real.exp (-V x) * w x) • ∇ V x + Real.exp (-V x) • ∇ w x :=
    fun x ↦ by
      let eV (y : EuclideanSpace ℝ ι) : ℝ := Real.exp (-V y)
      have heV_diff : DifferentiableAt ℝ eV x :=
        (Real.contDiff_exp.comp hV.neg).differentiable (by norm_num) x
      have hprod : HasGradientAt f (w x • ∇ eV x + eV x • ∇ w x) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (heV_diff.hasFDerivAt.mul (hw_diff x).hasFDerivAt).congr_fderiv ?_
        ext v
        simp only [add_apply, smul_apply, smul_eq_mul, toDual_apply_apply,
          inner_add_left, real_inner_smul_left, inner_gradient_left]
        ring
      rw [hprod.gradient, gradient_exp_neg ((hV.differentiable (by norm_num)) x), smul_smul,
        mul_comm (w x)]
  have hdiv_eq : ∀ x,
      (∑ α : ι, fderiv ℝ (fun y ↦ (F y).ofLp α) x (EuclideanSpace.single α 1)) =
        Real.exp (-V x) * ‖∇ w x‖ ^ 2 := fun x ↦ by
    rw [sum_fderiv_smul_gradient_eq ((hf_c2.differentiable (by norm_num)) x) hw_c2.contDiffAt,
      hf_grad x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hw_pde x]
    simp only [f]; ring
  have hF_int : Integrable F volume :=
    integrable_of_norm_le_exp_neg hc₀ hV_low hF_c1.continuous.aestronglyMeasurable
      (M ^ 2) 1 fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (mul_le_mul (hw_val_le x) (hw_grad_le x) (norm_nonneg _) (by positivity)).trans
        (by nlinarith [sq_nonneg M])
  have hdiv_cont : Continuous (fun x ↦ Real.exp (-V x) * ‖∇ w x‖ ^ 2) :=
    (Real.continuous_exp.comp hV.continuous.neg).mul
      ((hw_c2.continuous_gradient (by norm_num)).norm.pow 2)
  have hdiv_int : Integrable (fun x ↦ Real.exp (-V x) * ‖∇ w x‖ ^ 2) volume :=
    integrable_of_norm_le_exp_neg hc₀ hV_low hdiv_cont.aestronglyMeasurable
      (M ^ 2) 0 fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity), pow_zero]
      have hg2 : ‖∇ w x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw_grad_le x) 2
      nlinarith [Real.exp_pos (-V x), sq_nonneg M]
  have hint0 : ∫ x, Real.exp (-V x) * ‖∇ w x‖ ^ 2 ∂volume = 0 := by
    rw [← integral_congr_ae (Eventually.of_forall hdiv_eq)]
    exact integral_sum_fderiv_single_eq_zero_of_integrable hF_c1 hF_int
      (hdiv_int.congr (Eventually.of_forall fun x ↦ (hdiv_eq x).symm))
  have hae0 : (fun x ↦ Real.exp (-V x) * ‖∇ w x‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      hdiv_int).mp hint0
  have hall0 : ∀ x, Real.exp (-V x) * ‖∇ w x‖ ^ 2 = 0 :=
    congr_fun ((Continuous.ae_eq_iff_eq volume hdiv_cont continuous_const).mp hae0)
  have hfderiv0 : ∀ x, fderiv ℝ w x = 0 := fun x ↦ by
    have hsq : ‖∇ w x‖ ^ 2 = 0 := (mul_eq_zero.mp (hall0 x)).resolve_left (Real.exp_pos _).ne'
    exact TauCeti.gradient_eq_zero_iff.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  intro x
  have hwx := is_const_of_fderiv_eq_zero hw_diff hfderiv0 x 0
  rw [hw0] at hwx
  exact sub_eq_zero.mp hwx

/-- Explicit 1D unbounded-gradient homogeneous Stein–Poisson solution
`u(x) = ∫ t in 0..x_{0,0}, exp(V(t e_{0,0}))` on `EuclideanSpace ℝ (Fin 1 × Fin 1)`. -/
noncomputable def steinHomogeneous1DCounterexample
    (V : EuclideanSpace ℝ (Fin 1 × Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1 × Fin 1)) : ℝ :=
  ∫ t in (0 : ℝ)..(x.ofLp (0, 0)), Real.exp (V (EuclideanSpace.single (0, 0) t))

/-- Defining formula for `steinHomogeneous1DCounterexample`. -/
theorem steinHomogeneous1DCounterexample_def
    (V : EuclideanSpace ℝ (Fin 1 × Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1 × Fin 1)) :
    steinHomogeneous1DCounterexample V x =
      ∫ t in (0 : ℝ)..(x.ofLp (0, 0)), Real.exp (V (EuclideanSpace.single (0, 0) t)) := by rfl

@[simp, grind =] theorem steinHomogeneous1DCounterexample_zero
    (V : EuclideanSpace ℝ (Fin 1 × Fin 1) → ℝ) : steinHomogeneous1DCounterexample V 0 = 0 := by
  simp [steinHomogeneous1DCounterexample_def]

/-- For every `C²` potential `V` on `EuclideanSpace ℝ (Fin 1 × Fin 1)`,
`steinHomogeneous1DCounterexample V` is `C²`, solves the homogeneous Stein–Poisson equation
`Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ = 0` globally, and satisfies `u (single (0, 0) 1) ≠ u 0`, demonstrating
that bounded-gradient uniqueness fails without a gradient growth condition (including for the
standard quadratic `V x = (1 / 2) * ‖x‖ ^ 2`). -/
theorem steinHomogeneous1DCounterexample_spec
    {V : EuclideanSpace ℝ (Fin 1 × Fin 1) → ℝ} (hV : ContDiff ℝ 2 V) :
    ContDiff ℝ 2 (steinHomogeneous1DCounterexample V) ∧
      (∀ x, Δ (steinHomogeneous1DCounterexample V) x -
        ⟪∇ V x, ∇ (steinHomogeneous1DCounterexample V) x⟫_ℝ = 0) ∧
      steinHomogeneous1DCounterexample V (EuclideanSpace.single (0, 0) 1) ≠
        steinHomogeneous1DCounterexample V 0 := by
  let E₁ := EuclideanSpace ℝ (Fin 1 × Fin 1)
  let e₀ : E₁ := EuclideanSpace.single (0, 0) 1
  let π₀ : E₁ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0, 0)
  let ι₀ : ℝ →L[ℝ] E₁ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀
  have hι₀_apply : ∀ t : ℝ, ι₀ t = EuclideanSpace.single (0, 0) t := fun t ↦ by
    ext p; rw [Subsingleton.elim p (0, 0)]; dsimp [ι₀, e₀]
    rw [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]
    simp
  have hπ₀_apply : ∀ x : E₁, π₀ x = x.ofLp (0, 0) := fun _ ↦ rfl
  have h_id : ∀ x : E₁, ι₀ (π₀ x) = x := fun x ↦ by
    rw [hι₀_apply, hπ₀_apply]; ext p; rw [Subsingleton.elim p (0, 0)]; simp
  let g : ℝ → ℝ := fun t ↦ Real.exp (V (ι₀ t))
  have hg_c2 : ContDiff ℝ 2 g := Real.contDiff_exp.comp (hV.comp ι₀.contDiff)
  let U : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, g t
  have hU_deriv : ∀ s : ℝ, HasDerivAt U (g s) s := fun s ↦
    intervalIntegral.integral_hasStrictDerivAt_right (hg_c2.continuous.intervalIntegrable 0 s)
      (hg_c2.continuous.stronglyMeasurableAtFilter volume (𝓝 s))
      hg_c2.continuous.continuousAt |>.hasDerivAt
  have hU_c2 : ContDiff ℝ 2 U := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hU_deriv s).differentiableAt, by simp, ?_⟩
    rw [funext fun s ↦ (hU_deriv s).deriv]; exact hg_c2.of_le one_le_two
  have hu_eq : steinHomogeneous1DCounterexample V = U ∘ ⇑π₀ := by
    ext x; simp [steinHomogeneous1DCounterexample_def, U, g, hπ₀_apply, hι₀_apply]
  have hu_c2 : ContDiff ℝ 2 (steinHomogeneous1DCounterexample V) :=
    hu_eq ▸ hU_c2.comp π₀.contDiff
  have hu_fderiv : ∀ x : E₁, fderiv ℝ (steinHomogeneous1DCounterexample V) x = g (π₀ x) • π₀ :=
    fun x ↦ by rw [hu_eq]; exact ((hU_deriv (π₀ x)).comp_hasFDerivAt x π₀.hasFDerivAt).fderiv
  have hu_grad : ∀ x : E₁, ∇ (steinHomogeneous1DCounterexample V) x = g (π₀ x) • e₀ := fun x ↦ by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_gradient_left, hu_fderiv x, smul_apply, smul_eq_mul, real_inner_smul_left,
      EuclideanSpace.inner_single_left]; simp [π₀]
  refine ⟨hu_c2, fun x ↦ ?_, ?_⟩
  · have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (steinHomogeneous1DCounterexample V)) x :=
      (hu_c2.fderiv_right (m := (1 : ℕ)) le_rfl).differentiable one_ne_zero x
    have hV_at : DifferentiableAt ℝ V (ι₀ (π₀ x)) := (hV.differentiable (by norm_num)) (ι₀ (π₀ x))
    have hg_deriv : HasDerivAt g (g (π₀ x) * fderiv ℝ V x e₀) (π₀ x) := by
      have hv : HasDerivAt (fun t : ℝ ↦ V (ι₀ t)) (fderiv ℝ V (ι₀ (π₀ x)) (ι₀ 1)) (π₀ x) :=
        hV_at.hasFDerivAt.comp_hasDerivAt (π₀ x) (ι₀.hasDerivAt (x := π₀ x))
      have h1 := (Real.hasDerivAt_exp (V (ι₀ (π₀ x)))).comp (π₀ x) hv
      have hι1 : ι₀ 1 = e₀ := by simp [ι₀]
      change HasDerivAt g (Real.exp (V (ι₀ (π₀ x))) * fderiv ℝ V (ι₀ (π₀ x)) (ι₀ 1)) (π₀ x) at h1
      change HasDerivAt g (Real.exp (V (ι₀ (π₀ x))) * fderiv ℝ V x e₀) (π₀ x)
      rw [h_id x, hι1] at h1; rw [h_id x]; exact h1
    have hΔ : Δ (steinHomogeneous1DCounterexample V) x = g (π₀ x) * fderiv ℝ V x e₀ := by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
        (EuclideanSpace.basisFun (Fin 1 × Fin 1) ℝ) hfderiv_diff]
      have huniv : (Finset.univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} := by
        ext p; rw [Subsingleton.elim p (0, 0)]; simp
      have hb0 : EuclideanSpace.basisFun (Fin 1 × Fin 1) ℝ (0, 0) = e₀ := by
        simp [EuclideanSpace.basisFun_apply, e₀]
      have hdir : (fun y : E₁ ↦ fderiv ℝ (steinHomogeneous1DCounterexample V) y e₀) =
          g ∘ ⇑π₀ := by ext y; simp [hu_fderiv y, π₀, e₀]
      rw [huniv, Finset.sum_singleton, hb0, hdir,
        (hg_deriv.comp_hasFDerivAt x π₀.hasFDerivAt).fderiv]; simp [π₀, e₀]
    rw [hΔ, hu_grad x, real_inner_smul_right, inner_gradient_left]; ring
  · rw [steinHomogeneous1DCounterexample_zero, steinHomogeneous1DCounterexample_def]
    have h1 : (EuclideanSpace.single (0, 0) (1 : ℝ) : E₁).ofLp (0, 0) = 1 := by simp
    rw [h1]
    exact (intervalIntegral.integral_pos zero_lt_one
      (by simpa [g, hι₀_apply] using hg_c2.continuous.continuousOn) (fun _ _ ↦ (Real.exp_pos _).le)
      ⟨0, left_mem_Icc.mpr zero_le_one, Real.exp_pos _⟩).ne'

/-- Concrete specialization of `steinHomogeneous1DCounterexample_spec` to the standard Gaussian
potential `V x = (1 / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 1 × Fin 1)`. -/
theorem exists_nonconstant_homogeneous_stein_solution_1D :
    let V : EuclideanSpace ℝ (Fin 1 × Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ∃ u : EuclideanSpace ℝ (Fin 1 × Fin 1) → ℝ,
      ContDiff ℝ 2 u ∧
      (∀ x, Δ u x - ⟪∇ V x, ∇ u x⟫_ℝ = 0) ∧
      u (EuclideanSpace.single (0, 0) 1) ≠ u 0 := by
  intro V
  have hV : ContDiff ℝ 2 V := contDiff_const.mul (contDiff_norm_sq ℝ)
  exact ⟨steinHomogeneous1DCounterexample V, steinHomogeneous1DCounterexample_spec hV⟩

end Papers.arxiv_2409_09810
