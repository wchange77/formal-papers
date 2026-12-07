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

public import Papers.arxiv_2409_09810.BlockDominance
public import Papers.arxiv_2409_09810.BlockedMALA
public import Papers.arxiv_2409_09810.DiscreteULAContraction
public import Papers.arxiv_2409_09810.GridLocality
public import Papers.arxiv_2409_09810.Posterior
public import Papers.arxiv_2409_09810.SmoothedTVCalculus
public import Papers.arxiv_2409_09810.SmoothedTVHessian

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2409_09810.FiniteDifferences

/-!
# Dimension-Independent Block Acceptance Rates for Blocked MLwG

Exact trapezoidal MALA log-acceptance identities, dimension-independent block gradient and
Hessian bounds, and Proposition 4.1 (`1 - M √τ` expected block acceptance bound) for the
smoothed TV posterior.

## Main declarations

* `Papers.«arxiv-2409.09810».mlwgLogAcceptRatio_eq_sub_add_sq_diff`,
  `Papers.«arxiv-2409.09810».smoothedTVPotential_trapezoid_eq_integral`,
  `Papers.«arxiv-2409.09810».abs_smoothedTVPotential_trapezoid_le_sq`: exact MALA
  trapezoidal log-acceptance identity and `O(δ ε^{-1/2} ‖Δ‖²)` quadrature control.
* `Papers.«arxiv-2409.09810».integrable_mlwgAcceptProb_smoothedPosteriorPotential`,
  `Papers.«arxiv-2409.09810».exists_expected_acceptProb_ge_one_sub_mul_sqrt`: Proposition 4.1
  (`\label{prop:ac_rate_bound}`), dimension-independent `E[α^{k,i}] ≥ 1 - M √τ` bound.

## Source correspondence

* `arXiv:2409.09810` (`final.tex`), Section 4 (`\label{sec:dim_ind_acc_conv}`, lines 461–483):
  Proposition 4.1 (`\label{prop:ac_rate_bound}`, `\label{eq:ac_rate_lound}`).
-/

public section

open Filter Gradient InnerProductSpace MeasureTheory ProbabilityTheory Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

theorem le_sqrt_of_le_one {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) : τ ≤ Real.sqrt τ :=
  (Real.mul_self_sqrt hτ).symm.trans_le <| (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_one.mpr hτ1) (Real.sqrt_nonneg _)).trans_eq (mul_one _)

theorem mul_sqrt_le_self {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) : τ * Real.sqrt τ ≤ τ :=
  (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hτ1) hτ).trans_eq (mul_one _)

theorem sqrt_two_mul_le {τ : ℝ} (_hτ : 0 ≤ τ) : Real.sqrt (2 * τ) ≤ 2 * Real.sqrt τ := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (Real.sqrt_nonneg _)

theorem norm_neg_smul_add_sqrt_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 ≤ τ) (g ξ : E) :
    ‖(-τ) • g + Real.sqrt (2 * τ) • ξ‖ ≤ τ * ‖g‖ + Real.sqrt (2 * τ) * ‖ξ‖ :=
  (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hτ]) (by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]))

/-! ### Section 1: Exact Trapezoidal MALA Log-Acceptance Identity and Block Bounds -/

section TrapezoidalIdentityAndBlockBounds

theorem hasDerivAt_imageBlock_grad_line {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV : ContDiff ℝ 1 (∇ V)) (i : Fin (n / m) × Fin (n / m)) (u d : GridSpace n) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ imageBlock hm i (∇ V (u + s • d)))
        (imageBlock hm i (fderiv ℝ (∇ V) (u + t • d) d)) t) ∧
      Continuous (fun t : ℝ ↦ imageBlock hm i (fderiv ℝ (∇ V) (u + t • d) d)) :=
  ⟨fun t ↦ (imageBlock hm i).hasFDerivAt.comp_hasDerivAt t
      ((hV.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const d).const_add u)),
    (imageBlock hm i).continuous.comp <| (ContinuousLinearMap.apply ℝ _ d).continuous.comp <|
      (hV.continuous_fderiv one_ne_zero).comp
        (continuous_const.add (continuous_id.smul continuous_const))⟩

/-- Exact trapezoidal decomposition of `mlwgLogAcceptRatio` for any potential `V` and `0 < τ`. -/
theorem mlwgLogAcceptRatio_eq_sub_add_sq_diff {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    mlwgLogAcceptRatio hm V τ i x z =
      (V x - V (updateImageBlock hm i x z) +
        (1 / 2 : ℝ) * ⟪z - imageBlock hm i x,
          imageBlock hm i (∇ V x) + imageBlock hm i (∇ V (updateImageBlock hm i x z))⟫_ℝ) +
        (τ / 4) * (‖imageBlock hm i (∇ V x)‖ ^ 2 -
          ‖imageBlock hm i (∇ V (updateImageBlock hm i x z))‖ ^ 2) := by
  let Δ := z - imageBlock hm i x; let g₀ := imageBlock hm i (∇ V x)
  let g₁ := imageBlock hm i (∇ V (updateImageBlock hm i x z))
  have hn1 : ‖imageBlock hm i x - z + τ • g₁‖ ^ 2 =
      τ ^ 2 * ‖g₁‖ ^ 2 - 2 * τ * ⟪Δ, g₁⟫_ℝ + ‖Δ‖ ^ 2 := by
    rw [show imageBlock hm i x - z + τ • g₁ = τ • g₁ - Δ by simp [Δ]; abel, norm_sub_sq_real,
      norm_smul, Real.norm_of_nonneg hτ.le, mul_pow, real_inner_smul_left, real_inner_comm g₁ Δ]
    ring
  have hn2 : ‖Δ + τ • g₀‖ ^ 2 = ‖Δ‖ ^ 2 + 2 * τ * ⟪Δ, g₀⟫_ℝ + τ ^ 2 * ‖g₀‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow, real_inner_smul_right]
    ring
  rw [mlwgLogAcceptRatio_def]
  change V x - V (updateImageBlock hm i x z) -
    ‖imageBlock hm i x - z + τ • g₁‖ ^ 2 / (4 * τ) + ‖Δ + τ • g₀‖ ^ 2 / (4 * τ) = _
  rw [hn1, hn2, inner_add_right]; field_simp [hτ.ne']; ring

/-- The trapezoidal potential-gradient residual vanishes identically for `likelihoodPotential`. -/
theorem likelihoodPotential_trapezoid_eq_zero {n m : ℕ} (hm : m ∣ n) (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n)
    (i : Fin (n / m) × Fin (n / m)) (z : GridSpace m) :
    likelihoodPotential lam A y x - likelihoodPotential lam A y (updateImageBlock hm i x z) +
      (1 / 2 : ℝ) * ⟪z - imageBlock hm i x,
        imageBlock hm i (∇ (likelihoodPotential lam A y) x) +
          imageBlock hm i (∇ (likelihoodPotential lam A y) (updateImageBlock hm i x z))⟫_ℝ =
      0 := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A; let d := embedImageBlock hm i (z - imageBlock hm i x)
  have hin : ∀ w, ⟪z - imageBlock hm i x, imageBlock hm i (∇ (likelihoodPotential lam A y) w)⟫_ℝ =
      lam * ⟪L d, L w - y⟫_ℝ := fun w ↦ by
    rw [← inner_embedImageBlock_left, gradient_likelihoodPotential, inner_smul_right,
      show Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ = L.adjoint by
        rw [show Aᵀ = star A by ext; simp [Matrix.star_apply], map_star]; rfl,
      ContinuousLinearMap.adjoint_inner_right]
  rw [inner_add_right, hin x, hin (updateImageBlock hm i x z),
    show updateImageBlock hm i x z = x + d by simp [d, updateImageBlock_def],
    likelihoodPotential_def, likelihoodPotential_def, map_add]
  let r := y - L x
  rw [show y - (L x + L d) = r - L d by simp only [r]; abel,
    show L x + L d - y = L d - r by simp only [r]; abel,
    show L x - y = -r by simp only [r]; abel, norm_sub_sq_real r (L d), inner_neg_right,
    inner_sub_right (L d) (L d) r, real_inner_self_eq_norm_sq, real_inner_comm r (L d)]; ring

/-- Exact integral representation of the trapezoidal residual for `smoothedTVPotential δ ε`. -/
theorem smoothedTVPotential_trapezoid_eq_integral {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    smoothedTVPotential δ ε x - smoothedTVPotential δ ε (updateImageBlock hm i x z) +
      (1 / 2 : ℝ) * ⟪z - imageBlock hm i x,
        imageBlock hm i (∇ (smoothedTVPotential δ ε) x) +
          imageBlock hm i (∇ (smoothedTVPotential δ ε) (updateImageBlock hm i x z))⟫_ℝ =
      ∫ t in (0 : ℝ)..1,
        (t - 1 / 2) *
          ⟪hessianBlock hm (smoothedTVPotential δ ε)
              (x + t • embedImageBlock hm i (z - imageBlock hm i x)) i i
              (z - imageBlock hm i x),
            z - imageBlock hm i x⟫_ℝ := by
  let Δ := z - imageBlock hm i x; let d := embedImageBlock hm i Δ
  let φ : GridSpace n → ℝ := smoothedTVPotential δ ε
  have hφ : ContDiff ℝ 2 φ := (contDiff_smoothedTVPotential δ hε).of_le (by exact_mod_cast le_top)
  obtain ⟨hGd, hGc⟩ := hasDerivAt_imageBlock_grad_line hm (hφ.gradient_right (m := 1) le_rfl) i x d
  have hgd : ∀ t : ℝ, HasDerivAt (fun s ↦ ⟪imageBlock hm i (∇ φ (x + s • d)), Δ⟫_ℝ)
      ⟪hessianBlock hm φ (x + t • d) i i Δ, Δ⟫_ℝ t := fun t ↦
    ((hGd t).inner ℝ (hasDerivAt_const t Δ)).congr_deriv
      (by simp only [hessianBlock_apply, d, inner_zero_right, zero_add])
  have hφd : ∀ t : ℝ, HasDerivAt (fun s ↦ φ (x + s • d))
      ⟪imageBlock hm i (∇ φ (x + t • d)), Δ⟫_ℝ t := fun t ↦
    ((hφ.differentiable (by norm_num) _).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const d).const_add x)).congr_deriv
      (by simp only [InnerProductSpace.toDual_apply_apply, d, inner_embedImageBlock_right])
  have hf_d : ∀ t : ℝ, HasDerivAt
      (fun s ↦ (s - 1 / 2) * ⟪imageBlock hm i (∇ φ (x + s • d)), Δ⟫_ℝ - φ (x + s • d))
      ((t - 1 / 2) * ⟪hessianBlock hm φ (x + t • d) i i Δ, Δ⟫_ℝ) t := fun t ↦
    ((((hasDerivAt_id t).sub_const _).mul (hgd t)).sub (hφd t)).congr_deriv (by simp)
  have hcont : IntervalIntegrable
      (fun t : ℝ ↦ (t - 1 / 2) * ⟪hessianBlock hm φ (x + t • d) i i Δ, Δ⟫_ℝ) volume 0 1 :=
    ((continuous_id.sub continuous_const).mul
      ((hGc.inner (continuous_const (y := Δ))).congr fun _ ↦ by
        simp only [hessianBlock_apply, d])).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf_d t) hcont, zero_smul,
    add_zero, one_smul, show x + d = updateImageBlock hm i x z by
      simp [d, Δ, updateImageBlock_def], inner_add_right, real_inner_comm Δ, real_inner_comm Δ]
  change φ x - φ (updateImageBlock hm i x z) + _ = _; ring

theorem inner_hessianBlock_smoothedTVPotential_diag_eq {n m : ℕ} (hm : m ∣ n) (δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (x : GridSpace n) (i : Fin (n / m) × Fin (n / m)) (v w : GridSpace m) :
    ⟪v, hessianBlock hm (smoothedTVPotential δ ε) x i i w⟫_ℝ =
      δ * ∑ α ∈ blockActivePixels hm i, ⟪pixelDiffVec α (embedImageBlock hm i v),
        smoothNormHessianCLM ε (pixelDiffVec α x) (pixelDiffVec α (embedImageBlock hm i w))⟫_ℝ := by
  rw [hessianBlock_apply, ← inner_embedImageBlock_left, fderiv_gradient_smoothedTVPotential δ hε,
    smul_apply, sum_apply, inner_smul_right, inner_sum]
  exact congrArg (δ * ·) <| (Finset.sum_subset (Finset.subset_univ _) fun α _ hα ↦ by
    simp only [ContinuousLinearMap.comp_apply,
      pixelDiffCLM_embedImageBlock_eq_zero_of_notMem hm hα, map_zero, inner_zero_right]).symm.trans
    (Finset.sum_congr rfl fun α _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        ← pixelDiffVec_def])

private lemma inner_hess_tv_diag {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : GridSpace n) (i : Fin (n / m) × Fin (n / m)) (Δ : GridSpace m) :
    ⟪hessianBlock hm (smoothedTVPotential δ ε) u i i Δ, Δ⟫_ℝ =
      δ * ∑ α ∈ blockActivePixels hm i, ⟪pixelDiffVec α (embedImageBlock hm i Δ),
        smoothNormHessianCLM ε (pixelDiffVec α u) (pixelDiffVec α (embedImageBlock hm i Δ))⟫_ℝ :=
  (real_inner_comm _ _).trans (inner_hessianBlock_smoothedTVPotential_diag_eq hm δ hε u i Δ Δ)

private lemma cont_hessian_smoothedTV_line {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (Δ : GridSpace m) :
    Continuous fun t : ℝ ↦
      ⟪hessianBlock hm (smoothedTVPotential δ ε) (x + t • embedImageBlock hm i Δ) i i Δ, Δ⟫_ℝ :=
  let hG := (hasDerivAt_imageBlock_grad_line hm ((contDiff_smoothedTVPotential (n := n) δ hε).of_le
    (by exact_mod_cast le_top) |>.gradient_right (m := 1) le_rfl) i x (embedImageBlock hm i Δ)).2
  (hG.inner (continuous_const (y := Δ))).congr fun _ ↦ by simp only [hessianBlock_apply]

private lemma integral_sub_half (a b : ℝ) :
    ∫ t in a..b, (t - 1 / 2 : ℝ) = ((b - 1 / 2) ^ 2 - (a - 1 / 2) ^ 2) / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ (s - 1 / 2) ^ 2 / 2)
    (f' := fun t : ℝ ↦ t - 1 / 2)
    (fun t _ ↦ (((hasDerivAt_id t).sub_const _).pow 2 |>.div_const 2).congr_deriv (by simp))
    ((continuous_id.sub continuous_const).intervalIntegrable a b)]; ring

private lemma integral_sub_half_shift {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    ∫ t in (0 : ℝ)..1, (t - 1 / 2) * f t = ∫ t in (0 : ℝ)..1, (t - 1 / 2) * (f t - c) := by
  have h0 : ∫ t in (0 : ℝ)..1, (t - 1 / 2 : ℝ) * c = 0 := by
    rw [intervalIntegral.integral_mul_const, integral_sub_half 0 1]; norm_num
  rw [show (fun t : ℝ ↦ (t - 1 / 2) * (f t - c)) = fun t ↦ (t - 1 / 2) * f t - (t - 1 / 2) * c
      from funext fun _ ↦ by ring,
    intervalIntegral.integral_sub (f := fun t ↦ (t - 1 / 2) * f t) (g := fun t ↦ (t - 1 / 2) * c)
      (((continuous_id.sub continuous_const).mul hf).intervalIntegrable 0 1)
      (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable 0 1),
    h0, sub_zero]

theorem integral_abs_sub_half : ∫ t in (0 : ℝ)..1, |t - 1 / 2| = 1 / 4 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t - 1 / 2|) volume a b := fun a b ↦
    (continuous_id.sub continuous_const).abs.intervalIntegrable a b
  have h1 : ∫ t in (0 : ℝ)..(1 / 2), |t - 1 / 2| = -(∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht; exact abs_of_nonpos (by linarith [ht.2])
  have h2 : ∫ t in (1 / 2 : ℝ)..1, |t - 1 / 2| = ∫ t in (1 / 2 : ℝ)..1, (t - 1 / 2 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦
      abs_of_nonneg (by rw [uIcc_of_le (by norm_num)] at ht; linarith [ht.1])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1),
    h1, h2, integral_sub_half, integral_sub_half]; norm_num

/-- Global quadratic bound `(|δ| / √ε) * ‖Δ‖ ^ 2` on the smoothed TV trapezoidal residual. -/
theorem abs_smoothedTVPotential_trapezoid_le_sq {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    |smoothedTVPotential δ ε x - smoothedTVPotential δ ε (updateImageBlock hm i x z) +
      (1 / 2 : ℝ) * ⟪z - imageBlock hm i x,
        imageBlock hm i (∇ (smoothedTVPotential δ ε) x) +
          imageBlock hm i (∇ (smoothedTVPotential δ ε) (updateImageBlock hm i x z))⟫_ℝ| ≤
      (|δ| / Real.sqrt ε) * ‖z - imageBlock hm i x‖ ^ 2 := by
  let Δ := z - imageBlock hm i x; let d := embedImageBlock hm i Δ
  let B : ℝ := 8 * (Real.sqrt ε)⁻¹ * ‖Δ‖ ^ 2
  let f : ℝ → ℝ := fun t ↦ ⟪hessianBlock hm (smoothedTVPotential (1 : ℝ) ε) (x + t • d) i i Δ, Δ⟫_ℝ
  rw [smoothedTVPotential_trapezoid_eq_integral hm δ hε i x z,
    show (fun t : ℝ ↦ (t - 1 / 2) *
        ⟪hessianBlock hm (smoothedTVPotential δ ε) (x + t • d) i i Δ, Δ⟫_ℝ) =
      fun t ↦ δ * ((t - 1 / 2) * f t) from funext fun t ↦ by
        simp only [f, inner_hess_tv_diag hm _ hε, one_mul]; ring,
    intervalIntegral.integral_const_mul, abs_mul]
  have hbound : |∫ t in (0 : ℝ)..1, (t - 1 / 2) * f t| ≤ B / 8 := by
    rw [integral_sub_half_shift (cont_hessian_smoothedTV_line hm 1 hε i x Δ) (B / 2),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun t : ℝ ↦ |t - 1 / 2| * (B / 2)) zero_le_one (Eventually.of_forall fun t _ ↦ by
        have hlo : 0 ≤ f t := by
          dsimp only [f]; rw [real_inner_comm]
          exact inner_hessianBlock_smoothedTVPotential_diag_nonneg hm zero_le_one hε _ i Δ
        have hhi : f t ≤ B := by
          rw [show f t = ∑ α ∈ blockActivePixels hm i, ⟪pixelDiffVec α d,
              smoothNormHessianCLM ε (pixelDiffVec α (x + t • d)) (pixelDiffVec α d)⟫_ℝ by
            simp only [f, inner_hess_tv_diag hm _ hε, one_mul, d]]
          exact ((Finset.sum_le_sum fun α _ ↦ inner_smoothNormHessianCLM_le hε _ _).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)).trans <|
            ((Finset.mul_sum _ _ _).symm.le.trans <|
              mul_le_mul_of_nonneg_left (sum_norm_pixelDiffVec_sq_le d) (by positivity)).trans_eq
              (by simp only [B, d, norm_embedImageBlock]; ring)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _))
      (((continuous_id.sub continuous_const).abs.mul continuous_const).intervalIntegrable 0 1)
      ).trans_eq (by rw [intervalIntegral.integral_mul_const, integral_abs_sub_half]; ring)
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg δ)).trans_eq
    (by simp only [B, div_eq_mul_inv]; ring)

/-- Dimension- and block-size-independent cubic bound `(4 / 3) * (C₃ * |δ| / ε) * ‖Δ‖ ^ 3`. -/
theorem exists_abs_smoothedTVPotential_trapezoid_le_cube :
    ∃ C₃ ≥ 0, ∀ {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ}, 0 < ε →
      ∀ (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m),
        |smoothedTVPotential δ ε x - smoothedTVPotential δ ε (updateImageBlock hm i x z) +
          (1 / 2 : ℝ) * ⟪z - imageBlock hm i x,
            imageBlock hm i (∇ (smoothedTVPotential δ ε) x) +
              imageBlock hm i (∇ (smoothedTVPotential δ ε) (updateImageBlock hm i x z))⟫_ℝ| ≤
          (4 / 3 : ℝ) * (C₃ * |δ| / ε) * ‖z - imageBlock hm i x‖ ^ 3 := by
  obtain ⟨C₃, hC₃, hLip⟩ := exists_lipschitz_smoothNormHessianCLM
  refine ⟨C₃, hC₃, fun {n m} hm δ {ε} hε i x z ↦ ?_⟩
  let Δ := z - imageBlock hm i x; let d := embedImageBlock hm i Δ
  let h : ℝ → ℝ := fun t ↦ ⟪hessianBlock hm (smoothedTVPotential δ ε) (x + t • d) i i Δ, Δ⟫_ℝ
  rw [smoothedTVPotential_trapezoid_eq_integral hm δ hε i x z]
  have hsum3 : ∑ α ∈ blockActivePixels hm i, ‖pixelDiffVec α d‖ ^ 3 ≤ 16 * ‖Δ‖ ^ 3 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity).trans <|
      (Finset.sum_le_sum fun α _ ↦ by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_right (norm_pixelDiffVec_le α d) (sq_nonneg _)
        ).trans <| ((Finset.mul_sum _ _ _).symm.le.trans <|
          mul_le_mul_of_nonneg_left (sum_norm_pixelDiffVec_sq_le d) (by positivity)).trans_eq
          (by rw [norm_embedImageBlock]; ring)
  have hdiff_le : ∀ t : ℝ,
      |h t - h (1 / 2)| ≤ 16 * (C₃ * |δ| / ε) * |t - 1 / 2| * ‖Δ‖ ^ 3 := fun t ↦ by
    simp only [h, inner_hess_tv_diag hm δ hε, ← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ α ∈ blockActivePixels hm i,
        |⟪pixelDiffVec α d, smoothNormHessianCLM ε (pixelDiffVec α (x + t • d))
            (pixelDiffVec α d)⟫_ℝ -
          ⟪pixelDiffVec α d, smoothNormHessianCLM ε (pixelDiffVec α (x + (1 / 2 : ℝ) • d))
            (pixelDiffVec α d)⟫_ℝ| ≤ (C₃ / ε) * |t - 1 / 2| * ‖pixelDiffVec α d‖ ^ 3 :=
      fun α _ ↦ by
        rw [← inner_sub_right]
        have hT := hLip hε (pixelDiffVec α (x + t • d)) (pixelDiffVec α (x + (1 / 2 : ℝ) • d))
        rw [show pixelDiffVec α (x + t • d) - pixelDiffVec α (x + (1 / 2 : ℝ) • d) =
            (t - 1 / 2) • pixelDiffVec α d by
          simp only [pixelDiffVec_def, ← map_sub]
          rw [show (x + t • d) - (x + (1 / 2 : ℝ) • d) = (t - 1 / 2) • d by rw [sub_smul]; abel,
            map_smul], norm_smul, Real.norm_eq_abs] at hT
        exact ((abs_real_inner_le_norm _ _).trans <| mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum hterm)).trans_eq (by rw [← Finset.mul_sum])) (abs_nonneg δ)).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum3 (by positivity))
        (abs_nonneg δ)).trans_eq (by ring)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (t - 1 / 2 : ℝ) ^ 2) volume 0 1 :=
    ((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 1
  have hsq_int : ∫ t in (0 : ℝ)..1, (t - 1 / 2 : ℝ) ^ 2 = 1 / 12 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 3)
      (fun t _ ↦ ((((hasDerivAt_id t).sub_const _).pow 3).div_const 3).congr_deriv (by simp))
      hint2]; norm_num
  rw [integral_sub_half_shift (cont_hessian_smoothedTV_line hm δ hε i x Δ) (h (1 / 2)),
    ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun t : ℝ ↦ (16 * (C₃ * |δ| / ε) * ‖Δ‖ ^ 3) * (t - 1 / 2) ^ 2) zero_le_one
    (Eventually.of_forall fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hdiff_le t) (abs_nonneg _)).trans_eq
        (by rw [← sq_abs (t - 1 / 2)]; ring))
    (hint2.const_mul _)).trans_eq (by rw [intervalIntegral.integral_const_mul, hsq_int]; ring)

/-- Global linear bound `4 * √2 * (m + 2) * |δ| * ‖Δ‖` on the smoothed TV trapezoidal residual. -/
theorem abs_smoothedTVPotential_trapezoid_le_linear {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (z : GridSpace m) :
    |smoothedTVPotential δ ε x - smoothedTVPotential δ ε (updateImageBlock hm i x z) +
      (1 / 2 : ℝ) * ⟪z - imageBlock hm i x,
        imageBlock hm i (∇ (smoothedTVPotential δ ε) x) +
          imageBlock hm i (∇ (smoothedTVPotential δ ε) (updateImageBlock hm i x z))⟫_ℝ| ≤
      4 * Real.sqrt 2 * (m + 2 : ℝ) * |δ| * ‖z - imageBlock hm i x‖ := by
  let Δ := z - imageBlock hm i x; let G := 2 * Real.sqrt 2 * (m + 2 : ℝ) * |δ|
  have hφ_diff : Differentiable ℝ (smoothedTVPotential δ ε : GridSpace n → ℝ) :=
    (contDiff_smoothedTVPotential (n := n) δ hε).differentiable (by simp)
  have hdiff_le : |smoothedTVPotential δ ε x -
      smoothedTVPotential δ ε (updateImageBlock hm i x z)| ≤ G * ‖Δ‖ := by
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (f := blockPotential hm (smoothedTVPotential δ ε) i x)
      (fun w _ ↦ (hasGradientAt_blockPotential hm i x w (hφ_diff _)).differentiableAt)
      (fun w _ ↦ by
        rw [(hasGradientAt_blockPotential hm i x w (hφ_diff _)).hasFDerivAt.fderiv,
          LinearIsometryEquiv.norm_map]
        exact norm_imageBlock_gradient_smoothedTVPotential_le hm δ hε i _)
      (mem_univ z) (mem_univ (imageBlock hm i x))
    rw [Real.norm_eq_abs, norm_sub_rev] at hmv
    simpa only [blockPotential_apply, updateImageBlock_imageBlock_self] using hmv
  have hgrad_le : |(1 / 2 : ℝ) * ⟪Δ, imageBlock hm i (∇ (smoothedTVPotential δ ε) x) +
      imageBlock hm i (∇ (smoothedTVPotential δ ε) (updateImageBlock hm i x z))⟫_ℝ| ≤ G * ‖Δ‖ := by
    have hsum : ‖imageBlock hm i (∇ (smoothedTVPotential δ ε) x) +
        imageBlock hm i (∇ (smoothedTVPotential δ ε) (updateImageBlock hm i x z))‖ ≤ 2 * G :=
      (norm_add_le _ _).trans (by
        linarith [norm_imageBlock_gradient_smoothedTVPotential_le hm δ hε i x,
          norm_imageBlock_gradient_smoothedTVPotential_le hm δ hε i (updateImageBlock hm i x z)])
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ((mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (norm_nonneg Δ))
        (by norm_num))).trans_eq (by ring)
  exact (abs_add_le _ _).trans (by linarith)

/-- Dimension-independent block gradient bound `9 * |lam| * CA * R_res` for `likelihoodPotential`
under Moore block sparsity `HasMooreBlockSparsity hm A`. -/
theorem norm_imageBlock_gradient_likelihoodPotential_le {n m : ℕ} (hm : m ∣ n) (lam : ℝ)
    {CA R_res : ℝ} (hCA : 0 ≤ CA) (hR : 0 ≤ R_res)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {y x : GridSpace n}
    (hA : HasMooreBlockSparsity hm A)
    (hbound : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA)
    (hres : ∀ j, ‖imageBlock hm j (Matrix.toEuclideanCLM (𝕜 := ℝ) A x - y)‖ ≤ R_res)
    (i : Fin (n / m) × Fin (n / m)) :
    ‖imageBlock hm i (∇ (likelihoodPotential lam A y) x)‖ ≤ 9 * |lam| * CA * R_res := by
  let S := Finset.univ.filter (IsWithinChebyshevRadius 1 i)
  let r := Matrix.toEuclideanCLM (𝕜 := ℝ) A x - y
  have hsum : imageBlock hm i (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ r) =
      ∑ k ∈ S, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k i)ᵀ (imageBlock hm k r) := by
    rw [imageBlock_toEuclideanCLM_eq_sum hm]; simp_rw [matrixBlock_transpose]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
    rw [(hasMooreBlockSparsity_iff hm A).mp hA k i
      (fun h ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h.symm⟩)),
      Matrix.transpose_zero, map_zero, zero_apply]
  rw [gradient_likelihoodPotential, map_smul, norm_smul, Real.norm_eq_abs]
  change |lam| * ‖imageBlock hm i (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ r)‖ ≤ _
  rw [hsum]
  have hsum_le : ‖∑ k ∈ S, Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k i)ᵀ
      (imageBlock hm k r)‖ ≤ 9 * (CA * R_res) :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
      (ContinuousLinearMap.le_opNorm _ _).trans <| by
        rw [norm_toEuclideanCLM_transpose]
        exact mul_le_mul (hbound k i) (hres k) (norm_nonneg _) hCA)).trans <|
      (by simp : (∑ _k ∈ S, CA * R_res) = (S.card : ℝ) * (CA * R_res)).trans_le <|
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_isWithinChebyshevRadius_one_le i)
          (mul_nonneg hCA hR)
  exact (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg lam)).trans_eq (by ring)

/-- Dimension-independent block gradient bound for `smoothedPosteriorPotential lam δ ε A y`. -/
theorem norm_imageBlock_gradient_smoothedPosteriorPotential_le {n m : ℕ} (hm : m ∣ n)
    (lam δ : ℝ) {ε CA R_res : ℝ} (hε : 0 < ε) (hCA : 0 ≤ CA) (hR : 0 ≤ R_res)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {y x : GridSpace n}
    (hA : HasMooreBlockSparsity hm A)
    (hbound : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA)
    (hres : ∀ j, ‖imageBlock hm j (Matrix.toEuclideanCLM (𝕜 := ℝ) A x - y)‖ ≤ R_res)
    (i : Fin (n / m) × Fin (n / m)) :
    ‖imageBlock hm i (∇ (smoothedPosteriorPotential lam δ ε A y) x)‖ ≤
      9 * |lam| * CA * R_res + 2 * Real.sqrt 2 * (m + 2 : ℝ) * |δ| := by
  rw [gradient_smoothedPosteriorPotential lam δ hε A y x, map_add]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_imageBlock_gradient_likelihoodPotential_le hm lam hCA hR hA hbound hres i)
    (norm_imageBlock_gradient_smoothedTVPotential_le hm δ hε i x))

theorem hessianBlock_smoothedPosteriorPotential_eq_add {n m : ℕ} (hm : m ∣ n) (lam δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n)
    (i j : Fin (n / m) × Fin (n / m)) :
    hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) x i j =
      lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) i j) +
        hessianBlock hm (smoothedTVPotential δ ε) x i j := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [hessianBlock_apply, add_apply, smul_apply,
    fderiv_gradient_smoothedPosteriorPotential lam δ hε A y x, map_add, map_smul]
  congr 2
  rw [imageBlock_toEuclideanCLM_eq_sum hm, Finset.sum_eq_single j
    (fun k _ hkj ↦ by rw [imageBlock_embedImageBlock_of_ne hm hkj, map_zero])
    (fun hj ↦ absurd (Finset.mem_univ j) hj), imageBlock_embedImageBlock_same]

/-- Dimension-independent block Hessian bound `9 * |lam| * CA ^ 2 + 8 * |δ| / √ε`. -/
theorem opNorm_hessianBlock_smoothedPosteriorPotential_le {n m : ℕ} (hm : m ∣ n) (lam δ : ℝ)
    {ε CA : ℝ} (hε : 0 < ε) {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    (hA : HasMooreBlockSparsity hm A)
    (hbound : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA)
    (y x : GridSpace n) (i j : Fin (n / m) × Fin (n / m)) :
    ‖hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) x i j‖ ≤
      9 * |lam| * CA ^ 2 + 8 * |δ| / Real.sqrt ε := by
  rw [hessianBlock_smoothedPosteriorPotential_eq_add hm lam δ hε A y x i j]
  refine (norm_add_le _ _).trans
    (add_le_add ?_ (opNorm_hessianBlock_smoothedTVPotential_le hm δ hε x i j))
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hA.norm_matrixBlock_transpose_mul_self_le hm hbound i j)
    (abs_nonneg lam)).trans_eq (by ring)

end TrapezoidalIdentityAndBlockBounds

/-! ### Section 2: Proposition 4.1 — Dimension-Independent Expected Block Acceptance Rate -/

section Proposition41

theorem one_sub_min_one_exp_le_max_neg (r : ℝ) : 1 - min 1 (Real.exp r) ≤ max 0 (-r) := by
  by_cases hr : 0 ≤ r
  · rw [min_eq_left (Real.one_le_exp hr), sub_self]; exact le_max_left _ _
  · rw [min_eq_right (Real.exp_le_one_iff.mpr (le_of_not_ge hr))]
    exact (by linarith [Real.add_one_le_exp r] : 1 - Real.exp r ≤ -r).trans (le_max_right _ _)

theorem abs_min_one_exp_sub_le (a b : ℝ) :
    |min 1 (Real.exp a) - min 1 (Real.exp b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a (le_of_not_ge hab)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (min_le_min le_rfl (Real.exp_le_exp.mpr hab))),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  by_cases hb : 0 ≤ b
  · rw [min_eq_left (Real.one_le_exp hb)]
    by_cases ha : 0 ≤ a
    · rw [min_eq_left (Real.one_le_exp ha)]; linarith
    · rw [min_eq_right (Real.exp_le_one_iff.mpr (le_of_not_ge ha))]
      linarith [Real.add_one_le_exp a]
  · have ha : a < 0 := hab.trans_lt (lt_of_not_ge hb)
    rw [min_eq_right (Real.exp_le_one_iff.mpr (le_of_not_ge hb)),
      min_eq_right (Real.exp_le_one_iff.mpr ha.le),
      show Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]]
    nlinarith [Real.add_one_le_exp (a - b), Real.exp_le_one_iff.mpr (le_of_not_ge hb),
      Real.exp_pos b, sub_nonneg.mpr hab]

theorem smoothedPosteriorPotential_trapezoid_eq_tv {n m : ℕ} (hm : m ∣ n) (lam δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n)
    (i : Fin (n / m) × Fin (n / m)) (z : GridSpace m) :
    smoothedPosteriorPotential lam δ ε A y x -
      smoothedPosteriorPotential lam δ ε A y (updateImageBlock hm i x z) +
      (1 / 2 : ℝ) * ⟪z - imageBlock hm i x,
        imageBlock hm i (∇ (smoothedPosteriorPotential lam δ ε A y) x) +
          imageBlock hm i (∇ (smoothedPosteriorPotential lam δ ε A y)
            (updateImageBlock hm i x z))⟫_ℝ =
      smoothedTVPotential δ ε x - smoothedTVPotential δ ε (updateImageBlock hm i x z) +
        (1 / 2 : ℝ) * ⟪z - imageBlock hm i x,
          imageBlock hm i (∇ (smoothedTVPotential δ ε) x) +
            imageBlock hm i (∇ (smoothedTVPotential δ ε) (updateImageBlock hm i x z))⟫_ℝ := by
  have hL := likelihoodPotential_trapezoid_eq_zero hm lam A y x i z
  simp only [smoothedPosteriorPotential_apply, gradient_smoothedPosteriorPotential lam δ hε A y,
    map_add, inner_add_right] at hL ⊢; linarith

theorem norm_blockGrad_sub_le {n m : ℕ} (hm : m ∣ n) (lam δ : ℝ) {ε CA : ℝ} (hε : 0 < ε)
    {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} (hA : HasMooreBlockSparsity hm A)
    (hbound : ∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA)
    (y x : GridSpace n) (i : Fin (n / m) × Fin (n / m)) (z : GridSpace m) :
    ‖imageBlock hm i (∇ (smoothedPosteriorPotential lam δ ε A y) (updateImageBlock hm i x z)) -
        imageBlock hm i (∇ (smoothedPosteriorPotential lam δ ε A y) x)‖ ≤
      (9 * |lam| * CA ^ 2 + 8 * |δ| / Real.sqrt ε) * ‖z - imageBlock hm i x‖ := by
  let V := smoothedPosteriorPotential lam δ ε A y
  have hV_cd : ContDiff ℝ 2 V :=
    (contDiff_smoothedPosteriorPotential lam δ hε A y).of_le (by exact_mod_cast le_top)
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable (by norm_num)
  have hU_cd : ContDiff ℝ 2 (blockPotential hm V i x) :=
    (contDiff_blockPotential_smoothedPosteriorPotential hm lam δ hε A y x i).of_le
      (by exact_mod_cast le_top)
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := ∇ (blockPotential hm V i x))
    (fun w _ ↦ (hU_cd.gradient_right (m := 1) le_rfl).differentiable one_ne_zero w)
    (fun w _ ↦ (fderiv_gradient_blockPotential hm hV_cd i x w).symm ▸
      opNorm_hessianBlock_smoothedPosteriorPotential_le hm lam δ hε hA hbound y _ i i)
    (mem_univ (imageBlock hm i x)) (mem_univ z)
  rwa [gradient_blockPotential hm i x z (hV_diff _),
    gradient_blockPotential hm i x (imageBlock hm i x) (hV_diff _),
    updateImageBlock_imageBlock_self] at hmv

/-- Integrability of `ξ ↦ mlwgAcceptProb ... (mlwgProposal ... ξ)` under `stdGaussian`. -/
theorem integrable_mlwgAcceptProb_smoothedPosteriorPotential {n m : ℕ} (hm : m ∣ n)
    (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y x : GridSpace n) (i : Fin (n / m) × Fin (n / m)) (τ : ℝ) :
    Integrable (fun ξ : GridSpace m ↦
        mlwgAcceptProb hm (smoothedPosteriorPotential lam δ ε A y) τ i x
          (mlwgProposal hm (smoothedPosteriorPotential lam δ ε A y) τ i x ξ))
      (stdGaussian (GridSpace m)) :=
  Integrable.of_bound
    ((measurable_uncurry_mlwgAcceptProb hm (measurable_smoothedPosteriorPotential lam δ ε A y)
      ((contDiff_smoothedPosteriorPotential lam δ hε A y).gradient_right
        (m := 1) le_top).continuous.measurable τ i).comp
      (measurable_const.prodMk (measurable_mlwgProposal hm _ τ i x))).aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (mlwgAcceptProb_nonneg hm _ τ i x _)]
      exact mlwgAcceptProb_le_one hm _ τ i x _)

/-- Proposition 4.1 (`\label{prop:ac_rate_bound}`): dimension-independent lower bound
`1 - M * √τ ≤ E[α]` for the expected single-block MLwG acceptance rate on `π_ε`. -/
theorem exists_expected_acceptProb_ge_one_sub_mul_sqrt (m : ℕ) {lam CA δ ε R_res : ℝ}
    (hlam : 0 ≤ lam) (hCA : 0 ≤ CA) (hδ : 0 ≤ δ) (hε : 0 < ε) (hR : 0 ≤ R_res) :
    ∃ M ≥ 0, ∀ {n : ℕ} (hm : m ∣ n) (_hn : 0 < n)
      {A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ} {y x : GridSpace n},
      HasMooreBlockSparsity hm A →
      (∀ k l, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm A k l)‖ ≤ CA) →
      (∀ j, ‖imageBlock hm j (Matrix.toEuclideanCLM (𝕜 := ℝ) A x - y)‖ ≤ R_res) →
      ∀ (i : Fin (n / m) × Fin (n / m)) {τ : ℝ}, 0 < τ →
        1 - M * Real.sqrt τ ≤
          ∫ ξ : GridSpace m,
            mlwgAcceptProb hm (smoothedPosteriorPotential lam δ ε A y) τ i x
              (mlwgProposal hm (smoothedPosteriorPotential lam δ ε A y) τ i x ξ)
            ∂stdGaussian (GridSpace m) := by
  let G₀ : ℝ := 9 * lam * CA * R_res + 2 * Real.sqrt 2 * (m + 2 : ℝ) * δ
  let L₀ : ℝ := 9 * lam * CA ^ 2 + 8 * δ / Real.sqrt ε
  let B₀ : ℝ := (δ / Real.sqrt ε + L₀ ^ 2 / 4) * (2 * G₀ ^ 2) + (L₀ / 2) * G₀ ^ 2
  let B₁ : ℝ := (L₀ / 2) * G₀ * Real.sqrt 2; let B₂ : ℝ := (δ / Real.sqrt ε + L₀ ^ 2 / 4) * 4
  let I₁ : ℝ := ∫ ξ : GridSpace m, ‖ξ‖ ∂stdGaussian (GridSpace m)
  let I₂ : ℝ := ∫ ξ : GridSpace m, ‖ξ‖ ^ 2 ∂stdGaussian (GridSpace m)
  let M : ℝ := max 1 (B₀ + B₁ * I₁ + B₂ * I₂)
  refine ⟨M, by positivity, fun {n} hm _hn {A y x} hA hbound hres i {τ} hτ ↦ ?_⟩
  let V := smoothedPosteriorPotential lam δ ε A y
  by_cases hτ1 : τ ≤ 1
  · have hsqrt_le := le_sqrt_of_le_one hτ.le hτ1
    have hg₀_le : ‖imageBlock hm i (∇ V x)‖ ≤ G₀ := by
      simpa [G₀, abs_of_nonneg hlam, abs_of_nonneg hδ] using
        norm_imageBlock_gradient_smoothedPosteriorPotential_le hm lam δ hε hCA hR hA hbound hres i
    have hpw : ∀ ξ : GridSpace m,
        1 - mlwgAcceptProb hm V τ i x (mlwgProposal hm V τ i x ξ) ≤
          Real.sqrt τ * (B₀ + B₁ * ‖ξ‖ + B₂ * ‖ξ‖ ^ 2) := fun ξ ↦ by
      let z := mlwgProposal hm V τ i x ξ; let Δ := z - imageBlock hm i x
      let g₀ := imageBlock hm i (∇ V x); let g₁ := imageBlock hm i (∇ V (updateImageBlock hm i x z))
      have hΔ_le : ‖Δ‖ ≤ Real.sqrt τ * (G₀ + Real.sqrt 2 * ‖ξ‖) := by
        rw [show Δ = (-τ) • g₀ + Real.sqrt (2 * τ) • ξ by
          simp [Δ, z, mlwgProposal_def, g₀, neg_smul]; abel]
        refine (norm_neg_smul_add_sqrt_smul_le hτ.le g₀ ξ).trans ?_
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact (add_le_add (mul_le_mul hsqrt_le hg₀_le (norm_nonneg _) (Real.sqrt_nonneg _))
          le_rfl).trans_eq (by ring)
      have hΔ_sq : ‖Δ‖ ^ 2 ≤ Real.sqrt τ * (2 * G₀ ^ 2 + 4 * ‖ξ‖ ^ 2) := by
        have hsq1 := (sq_le_sq₀ (norm_nonneg Δ) (by positivity)).mpr hΔ_le
        rw [mul_pow, Real.sq_sqrt hτ.le] at hsq1
        have h2 : (Real.sqrt 2 * ‖ξ‖) ^ 2 = 2 * ‖ξ‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        exact hsq1.trans ((mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (G₀ - Real.sqrt 2 * ‖ξ‖)]) hτ.le).trans
          (mul_le_mul_of_nonneg_right hsqrt_le (by positivity)))
      have htrap_le : |V x - V (updateImageBlock hm i x z) + (1 / 2 : ℝ) * ⟪Δ, g₀ + g₁⟫_ℝ| ≤
          (δ / Real.sqrt ε) * ‖Δ‖ ^ 2 := by
        rw [smoothedPosteriorPotential_trapezoid_eq_tv hm lam δ hε A y x i z]
        simpa [abs_of_nonneg hδ] using abs_smoothedTVPotential_trapezoid_le_sq hm δ hε i x z
      have hgdiff : ‖g₁ - g₀‖ ≤ L₀ * ‖Δ‖ := by
        simpa [L₀, abs_of_nonneg hlam, abs_of_nonneg hδ] using
          norm_blockGrad_sub_le hm lam δ hε hA hbound y x i z
      have hquad_le : |(τ / 4) * (‖g₀‖ ^ 2 - ‖g₁‖ ^ 2)| ≤
          (L₀ / 2) * G₀ * ‖Δ‖ + (L₀ ^ 2 / 4) * ‖Δ‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ / 4)]
        have htri : ‖g₁‖ ≤ ‖g₁ - g₀‖ + ‖g₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (g₁ - g₀) g₀
        have hsqdiff : |‖g₀‖ ^ 2 - ‖g₁‖ ^ 2| ≤ ‖g₁ - g₀‖ * (2 * G₀ + ‖g₁ - g₀‖) := by
          rw [show ‖g₀‖ ^ 2 - ‖g₁‖ ^ 2 = (‖g₀‖ - ‖g₁‖) * (‖g₀‖ + ‖g₁‖) by ring, abs_mul,
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact mul_le_mul (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le g₁ g₀)
            (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        exact ((mul_le_mul_of_nonneg_right (by linarith : τ / 4 ≤ 1 / 4) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hsqdiff.trans (mul_le_mul hgdiff
            (add_le_add (le_refl (2 * G₀)) hgdiff) (by positivity) (by positivity)))
            (by norm_num))).trans_eq (by ring)
      rw [mlwgAcceptProb_def]
      refine ((one_sub_min_one_exp_le_max_neg _).trans (max_le (abs_nonneg _)
        (neg_le_abs _))).trans ?_
      rw [mlwgLogAcceptRatio_eq_sub_add_sq_diff hm V hτ i x z]
      have hsum : |(V x - V (updateImageBlock hm i x z) + (1 / 2 : ℝ) * ⟪Δ, g₀ + g₁⟫_ℝ) +
          (τ / 4) * (‖g₀‖ ^ 2 - ‖g₁‖ ^ 2)| ≤
          (δ / Real.sqrt ε + L₀ ^ 2 / 4) * ‖Δ‖ ^ 2 + (L₀ / 2) * G₀ * ‖Δ‖ :=
        (abs_add_le _ _).trans (by linarith)
      have h1 := mul_le_mul_of_nonneg_left hΔ_sq
        (show 0 ≤ δ / Real.sqrt ε + L₀ ^ 2 / 4 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hΔ_le (show 0 ≤ (L₀ / 2) * G₀ by positivity)
      have h3 : (δ / Real.sqrt ε + L₀ ^ 2 / 4) * (Real.sqrt τ * (2 * G₀ ^ 2 + 4 * ‖ξ‖ ^ 2)) +
          (L₀ / 2) * G₀ * (Real.sqrt τ * (G₀ + Real.sqrt 2 * ‖ξ‖)) =
          Real.sqrt τ * (B₀ + B₁ * ‖ξ‖ + B₂ * ‖ξ‖ ^ 2) := by dsimp only [B₀, B₁, B₂]; ring
      linarith
    have hint_acc := integrable_mlwgAcceptProb_smoothedPosteriorPotential hm lam δ hε A y x i τ
    have hint1 : Integrable (fun ξ : GridSpace m ↦ ‖ξ‖) (stdGaussian (GridSpace m)) := by
      simpa using integrable_norm_pow_stdGaussian (E := GridSpace m) 1
    have hint2 : Integrable (fun ξ : GridSpace m ↦ ‖ξ‖ ^ 2) (stdGaussian (GridSpace m)) :=
      integrable_norm_pow_stdGaussian (E := GridSpace m) 2
    have hint01 : Integrable (fun ξ : GridSpace m ↦ B₀ + B₁ * ‖ξ‖) (stdGaussian (GridSpace m)) :=
      (integrable_const B₀).add (hint1.const_mul B₁)
    have hmono := integral_mono ((integrable_const 1).sub hint_acc)
      ((hint01.add (hint2.const_mul B₂)).const_mul (Real.sqrt τ)) hpw
    simp only [Pi.sub_apply, Pi.add_apply] at hmono
    rw [integral_sub (integrable_const 1) hint_acc, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_add hint01 (hint2.const_mul B₂),
      integral_add (integrable_const B₀) (hint1.const_mul B₁), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul] at hmono
    nlinarith [le_max_right 1 (B₀ + B₁ * I₁ + B₂ * I₂), Real.sqrt_nonneg τ]
  · have hsqrt_ge : 1 ≤ Real.sqrt τ := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (not_le.mp hτ1).le
    have hnonneg : 0 ≤ ∫ ξ : GridSpace m,
        mlwgAcceptProb hm V τ i x (mlwgProposal hm V τ i x ξ) ∂stdGaussian (GridSpace m) :=
      integral_nonneg fun ξ ↦ mlwgAcceptProb_nonneg hm V τ i x _
    nlinarith [le_max_left 1 (B₀ + B₁ * I₁ + B₂ * I₂)]

end Proposition41

end Papers.arxiv_2409_09810
