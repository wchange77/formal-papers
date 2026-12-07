/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco
   Canini, Peter Richtárik, "Kimad: Adaptive Gradient Compression with Bandwidth Awareness",
   arXiv:2312.08053 (v1), https://arxiv.org/abs/2312.08053v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Cocoercive
public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.LayerSmooth
public import PaperLib.Optimization.Compression.RandK
public import PaperLib.Optimization.Compression.TopK
public import PaperLib.Optimization.Compression.Unbiased
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Notation

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Kimad: Distributed Empirical Risk, Meta-Algorithm, Bandwidth Model, and Kimad Iteration

Lean 4 formalization of the problem formulation, generic distributed training meta-algorithm,
bandwidth-adaptive compression budget model, and bidirectional error-feedback Kimad algorithm
from Jihao Xin, Ivan Ilin, Shunkang Zhang, Marco Canini, and Peter Richtárik,
*Kimad: Adaptive Gradient Compression with Bandwidth Awareness* (`arXiv:2312.08053v1`).

## Main declarations

- **Distributed empirical risk objective (Section 2.1, Eq. (1))**:
  `Papers.arxiv_2312_08053.distributedObjective`,
  `Papers.arxiv_2312_08053.distributedObjective_def`,
  `Papers.arxiv_2312_08053.distributedObjective_apply`,
  `Papers.arxiv_2312_08053.empiricalLoss`,
  `Papers.arxiv_2312_08053.empiricalLoss_def`,
  `Papers.arxiv_2312_08053.empiricalLoss_apply`,
  `Papers.arxiv_2312_08053.distributedObjective_empiricalLoss`,
  `Papers.arxiv_2312_08053.uniformWeights_sum_eq_one`,
  `Papers.arxiv_2312_08053.distributedObjective_uniform`,
  `Papers.arxiv_2312_08053.distributedObjective_uniform_apply`,
  `Papers.arxiv_2312_08053.distributedObjective_nonneg`,
  `Papers.arxiv_2312_08053.distributedObjective_ge_inf`,
  `Papers.arxiv_2312_08053.distributedObjective_ge_sum_inf`,
  `Papers.arxiv_2312_08053.hasFDerivAt_distributedObjective`,
  `Papers.arxiv_2312_08053.hasFDerivAt_distributedObjective_grad`,
  `Papers.arxiv_2312_08053.hasLipschitzGrad_distributedObjective`,
  `Papers.arxiv_2312_08053.isLayerSmooth_distributedObjective`.
- **Generic distributed training meta-algorithm (Appendix A, Algorithm 1)**:
  `Papers.arxiv_2312_08053.metaAlgorithmStep`,
  `Papers.arxiv_2312_08053.metaAlgorithmStep_def`,
  `Papers.arxiv_2312_08053.metaAlgorithmStep_apply`,
  `Papers.arxiv_2312_08053.metaAlgorithmIter`,
  `Papers.arxiv_2312_08053.metaAlgorithmIter_zero`,
  `Papers.arxiv_2312_08053.metaAlgorithmIter_succ`,
  `Papers.arxiv_2312_08053.metaAlgorithmStep_gd`,
  `Papers.arxiv_2312_08053.metaAlgorithm_minibatch_unbiased`,
  `Papers.arxiv_2312_08053.integral_metaAlgorithmStep_minibatch`.
- **Bandwidth and communication time model (Section 3.1, Eq. (2), and Section 4.2)**:
  `Papers.arxiv_2312_08053.uplinkCommTime`,
  `Papers.arxiv_2312_08053.uplinkCommTime_def`,
  `Papers.arxiv_2312_08053.downlinkCommTime`,
  `Papers.arxiv_2312_08053.downlinkCommTime_def`,
  `Papers.arxiv_2312_08053.roundStepTime`,
  `Papers.arxiv_2312_08053.roundStepTime_def`,
  `Papers.arxiv_2312_08053.asymCompressionBudget`,
  `Papers.arxiv_2312_08053.asymCompressionBudget_def`,
  `Papers.arxiv_2312_08053.compressionBudget`,
  `Papers.arxiv_2312_08053.compressionBudget_def`,
  `Papers.arxiv_2312_08053.compressionBudget_eq_asym`,
  `Papers.arxiv_2312_08053.roundStepTime_le_iff_le_asymCompressionBudget`,
  `Papers.arxiv_2312_08053.roundStepTime_le_iff_le_compressionBudget`,
  `Papers.arxiv_2312_08053.roundStepTime_asymCompressionBudget_eq`,
  `Papers.arxiv_2312_08053.roundStepTime_compressionBudget_eq`,
  `Papers.arxiv_2312_08053.compressionBudget_nonneg`,
  `Papers.arxiv_2312_08053.compressionBudget_mono_bandwidth`,
  `Papers.arxiv_2312_08053.compressionBudget_mono_time`,
  `Papers.arxiv_2312_08053.sinusoidalBandwidth`,
  `Papers.arxiv_2312_08053.sinusoidalBandwidth_def`,
  `Papers.arxiv_2312_08053.sinusoidalBandwidth_mem_Icc`.
- **Kimad and Detailed Kimad algorithms (Section 3, Algorithm 1 & Appendix B, Algorithm 2)**:
  `Papers.arxiv_2312_08053.KimadState`,
  `Papers.arxiv_2312_08053.KimadState.init`,
  `Papers.arxiv_2312_08053.KimadState.init_def`,
  `Papers.arxiv_2312_08053.KimadState.init_model`,
  `Papers.arxiv_2312_08053.KimadState.init_modelEstServer`,
  `Papers.arxiv_2312_08053.KimadState.init_modelEstWorker`,
  `Papers.arxiv_2312_08053.KimadState.init_updateEstServer`,
  `Papers.arxiv_2312_08053.KimadState.init_updateEstWorker`,
  `Papers.arxiv_2312_08053.kimadRound`,
  `Papers.arxiv_2312_08053.kimadRound_def`,
  `Papers.arxiv_2312_08053.kimadRound_model`,
  `Papers.arxiv_2312_08053.kimadRound_modelEstServer`,
  `Papers.arxiv_2312_08053.kimadRound_modelEstWorker`,
  `Papers.arxiv_2312_08053.kimadRound_updateEstServer`,
  `Papers.arxiv_2312_08053.kimadRound_updateEstWorker`,
  `Papers.arxiv_2312_08053.kimadIter`,
  `Papers.arxiv_2312_08053.kimadIter_zero`,
  `Papers.arxiv_2312_08053.kimadIter_succ`,
  `Papers.arxiv_2312_08053.kimadRound_estimator_sync`,
  `Papers.arxiv_2312_08053.kimadIter_estimator_sync`,
  `Papers.arxiv_2312_08053.kimadIter_eq_metaAlgorithmIter_of_id`,
  `Papers.arxiv_2312_08053.kimadIter_single_worker_ef21`,
  `Papers.arxiv_2312_08053.kimadIter_single_worker_ef21_three_point_bound`,
  `Papers.arxiv_2312_08053.kimad_topK_benchmark_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.08053v1`):
- Section 2.1, Eq. (1): `distributedObjective`, `empiricalLoss`, and smoothness/convex-weight
  properties (`distributedObjective_uniform`, `distributedObjective_nonneg`,
  `distributedObjective_ge_inf`, `hasFDerivAt_distributedObjective`,
  `hasLipschitzGrad_distributedObjective`, `isLayerSmooth_distributedObjective`).
- Appendix A: `metaAlgorithmStep`, `metaAlgorithmIter`, `metaAlgorithmStep_gd`, and
  `metaAlgorithm_minibatch_unbiased`.
- Section 3.1, Eq. (2), and Section 4.2: `uplinkCommTime`, `downlinkCommTime`, `roundStepTime`,
  `asymCompressionBudget`, `compressionBudget`, budget-time characterizations, and
  `sinusoidalBandwidth`.
- Section 3 and Appendix B: `KimadState`, `kimadRound`, `kimadIter`, estimator synchronization
  (`kimadIter_estimator_sync`), uncompressed meta-algorithm equivalence
  (`kimadIter_eq_metaAlgorithmIter_of_id`), and single-worker EF21 reduction
  (`kimadIter_single_worker_ef21`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2312_08053

/-! ### Distributed empirical risk objective -/

section DistributedObjective

/-- Weighted distributed empirical risk objective $f(x) = \sum_{m=1}^M w_m f_m(x)$ across
$M$ workers. -/
def distributedObjective {M : ℕ} {E : Type*} (w : Fin M → ℝ) (f : Fin M → E → ℝ) (x : E) : ℝ :=
  ∑ m : Fin M, w m * f m x

/-- Definitional unfolding of `distributedObjective`. -/
theorem distributedObjective_def {M : ℕ} {E : Type*} (w : Fin M → ℝ) (f : Fin M → E → ℝ)
    (x : E) :
    distributedObjective w f x = ∑ m : Fin M, w m * f m x :=
  rfl

/-- Evaluation rewrite for `distributedObjective`. -/
@[simp, grind =]
theorem distributedObjective_apply {M : ℕ} {E : Type*} (w : Fin M → ℝ) (f : Fin M → E → ℝ)
    (x : E) :
    distributedObjective w f x = ∑ m : Fin M, w m * f m x :=
  rfl

/-- Local empirical risk $f_m(x) = \mathbb{E}_{\xi \sim \mathcal{D}}[\ell(x, \xi)]$ of a model `x`
with respect to a data distribution `𝒟` and per-sample loss `ℓ`. -/
def empiricalLoss {E Ξ : Type*} [MeasurableSpace Ξ] (𝒟 : Measure Ξ) (ℓ : E → Ξ → ℝ) (x : E) :
    ℝ :=
  ∫ ξ, ℓ x ξ ∂𝒟

/-- Definitional unfolding of `empiricalLoss`. -/
theorem empiricalLoss_def {E Ξ : Type*} [MeasurableSpace Ξ] (𝒟 : Measure Ξ) (ℓ : E → Ξ → ℝ)
    (x : E) :
    empiricalLoss 𝒟 ℓ x = ∫ ξ, ℓ x ξ ∂𝒟 :=
  rfl

/-- Evaluation rewrite for `empiricalLoss`. -/
@[simp, grind =]
theorem empiricalLoss_apply {E Ξ : Type*} [MeasurableSpace Ξ] (𝒟 : Measure Ξ) (ℓ : E → Ξ → ℝ)
    (x : E) :
    empiricalLoss 𝒟 ℓ x = ∫ ξ, ℓ x ξ ∂𝒟 :=
  rfl

/-- Expansion of `distributedObjective` when each worker objective is `empiricalLoss (𝒟 m) ℓ`. -/
theorem distributedObjective_empiricalLoss {M : ℕ} {E Ξ : Type*} [MeasurableSpace Ξ]
    (w : Fin M → ℝ) (𝒟 : Fin M → Measure Ξ) (ℓ : E → Ξ → ℝ) (x : E) :
    distributedObjective w (fun m ↦ empiricalLoss (𝒟 m) ℓ) x =
      ∑ m : Fin M, w m * ∫ ξ, ℓ x ξ ∂(𝒟 m) :=
  rfl

/-- Uniform worker weights $w_m = M^{-1}$ sum to $1$ whenever $M \ge 1$. -/
theorem uniformWeights_sum_eq_one {M : ℕ} (hM : 1 ≤ M) :
    (∑ _m : Fin M, (M : ℝ)⁻¹) = 1 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [hM_ne]

/-- Under uniform weights $w_m = M^{-1}$, `distributedObjective` reduces to the arithmetic average
$M^{-1} \sum_{m=1}^M f_m(x)$. -/
theorem distributedObjective_uniform {M : ℕ} {E : Type*} {w : Fin M → ℝ}
    (hw : ∀ m : Fin M, w m = (M : ℝ)⁻¹) (f : Fin M → E → ℝ) (x : E) :
    distributedObjective w f x = (M : ℝ)⁻¹ * ∑ m : Fin M, f m x := by
  simp [hw, Finset.mul_sum]

/-- Evaluation of `distributedObjective` directly at the uniform weight vector `fun _ ↦ M⁻¹`. -/
theorem distributedObjective_uniform_apply {M : ℕ} {E : Type*} (f : Fin M → E → ℝ) (x : E) :
    distributedObjective (fun _ : Fin M ↦ (M : ℝ)⁻¹) f x =
      (M : ℝ)⁻¹ * ∑ m : Fin M, f m x :=
  distributedObjective_uniform (fun _ ↦ rfl) f x

/-- Nonnegativity of `distributedObjective` under nonnegative weights and local losses. -/
theorem distributedObjective_nonneg {M : ℕ} {E : Type*} {w : Fin M → ℝ}
    {f : Fin M → E → ℝ} {x : E} (hw : ∀ m : Fin M, 0 ≤ w m)
    (hf : ∀ m : Fin M, 0 ≤ f m x) :
    0 ≤ distributedObjective w f x := by
  rw [distributedObjective_def]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hw m) (hf m)

/-- Uniform lower bound: if $w_m \ge 0$, $\sum_{m=1}^M w_m = 1$, and $f_m(x) \ge f^{\inf}$ for all
$m$, then $f(x) \ge f^{\inf}$. -/
theorem distributedObjective_ge_inf {M : ℕ} {E : Type*} {w : Fin M → ℝ}
    {f : Fin M → E → ℝ} {fInf : ℝ} {x : E}
    (hw_nonneg : ∀ m : Fin M, 0 ≤ w m) (hw_sum : ∑ m : Fin M, w m = 1)
    (hf : ∀ m : Fin M, fInf ≤ f m x) :
    fInf ≤ distributedObjective w f x := by
  calc
    fInf = (∑ m : Fin M, w m) * fInf := by rw [hw_sum, one_mul]
    _ = ∑ m : Fin M, w m * fInf := Finset.sum_mul Finset.univ w fInf
    _ ≤ ∑ m : Fin M, w m * f m x :=
      Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hf m) (hw_nonneg m)
    _ = distributedObjective w f x := (distributedObjective_def w f x).symm

/-- Weighted lower bound: if $w_m \ge 0$ and $f_m(x) \ge f_m^{\inf}$ for all $m$, then
$f(x) \ge \sum_{m=1}^M w_m f_m^{\inf}$. -/
theorem distributedObjective_ge_sum_inf {M : ℕ} {E : Type*} {w : Fin M → ℝ}
    {f : Fin M → E → ℝ} {fInf : Fin M → ℝ} {x : E}
    (hw : ∀ m : Fin M, 0 ≤ w m) (hf : ∀ m : Fin M, fInf m ≤ f m x) :
    ∑ m : Fin M, w m * fInf m ≤ distributedObjective w f x := by
  rw [distributedObjective_def]
  exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hf m) (hw m)

/-- Fréchet differentiability of `distributedObjective` as the weighted sum of worker Fréchet
derivatives. -/
theorem hasFDerivAt_distributedObjective {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Fin M → ℝ}
    {f : Fin M → E → ℝ} {f' : Fin M → E →L[ℝ] ℝ} {x : E}
    (hf : ∀ m : Fin M, HasFDerivAt (f m) (f' m) x) :
    HasFDerivAt (distributedObjective w f) (∑ m : Fin M, w m • f' m) x := by
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin M)))
    fun m _ ↦ (hf m).const_smul (w m)
  convert hsum using 1
  ext y
  simp

/-- Riesz-gradient Fréchet differentiability of `distributedObjective` on a real inner product
space: the gradient of $f$ at $x$ is $\sum_{m=1}^M w_m g_m(x)$. -/
theorem hasFDerivAt_distributedObjective_grad {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w : Fin M → ℝ}
    {f : Fin M → E → ℝ} {g : Fin M → E → E} {x : E}
    (hf : ∀ m : Fin M, HasFDerivAt (f m) (innerSL ℝ (g m x)) x) :
    HasFDerivAt (distributedObjective w f)
      (innerSL ℝ (∑ m : Fin M, w m • g m x)) x := by
  refine (hasFDerivAt_distributedObjective hf).congr_fderiv ?_
  ext v
  simp

/-- Preservation of coordinate-free $L$-smoothness (`TauCeti.HasLipschitzGrad`) under nonnegative
weighted aggregation: if $w_m \ge 0$ and each $(f_m, g_m)$ is $L_m$-smooth, then
$(f, \sum_{m=1}^M w_m g_m)$ is $(\sum_{m=1}^M w_m L_m)$-smooth. -/
theorem hasLipschitzGrad_distributedObjective {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {w L : Fin M → ℝ}
    {f : Fin M → E → ℝ} {g : Fin M → E → E}
    (hw : ∀ m : Fin M, 0 ≤ w m)
    (h : ∀ m : Fin M, TauCeti.HasLipschitzGrad (L m) (f m) (g m)) :
    TauCeti.HasLipschitzGrad (∑ m : Fin M, w m * L m)
      (distributedObjective w f) (fun x : E ↦ ∑ m : Fin M, w m • g m x) := by
  refine ⟨Finset.sum_nonneg fun m _ ↦ mul_nonneg (hw m) (h m).nonneg,
    fun x ↦ hasFDerivAt_distributedObjective_grad fun m ↦ (h m).hasFDerivAt x,
    fun x y ↦ ?_⟩
  have hsub : (∑ m : Fin M, w m • g m x) - (∑ m : Fin M, w m • g m y) =
      ∑ m : Fin M, w m • (g m x - g m y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_sub]
  rw [hsub]
  calc
    ‖∑ m : Fin M, w m • (g m x - g m y)‖
      ≤ ∑ m : Fin M, ‖w m • (g m x - g m y)‖ := norm_sum_le _ _
    _ = ∑ m : Fin M, w m * ‖g m x - g m y‖ := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hw m)]
    _ ≤ ∑ m : Fin M, w m * (L m * ‖x - y‖) :=
      Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ((h m).lipschitz x y) (hw m)
    _ = (∑ m : Fin M, w m * L m) * ‖x - y‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring

/-- Preservation of layer-wise smoothness (`Optimization.IsLayerSmooth`) on `PiLp 2 H` under
nonnegative weighted aggregation across workers. -/
theorem isLayerSmooth_distributedObjective {M : ℕ} {ι : Type*} [Fintype ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {w : Fin M → ℝ} {L : Fin M → ι → ℝ}
    {f : Fin M → PiLp 2 H → ℝ} {g : Fin M → PiLp 2 H → PiLp 2 H}
    (hw : ∀ m : Fin M, 0 ≤ w m)
    (h : ∀ m : Fin M, Optimization.IsLayerSmooth (L m) (f m) (g m)) :
    Optimization.IsLayerSmooth (fun i : ι ↦ ∑ m : Fin M, w m * L m i)
      (distributedObjective w f) (fun x ↦ ∑ m : Fin M, w m • g m x) := by
  refine ⟨fun i ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (hw m) ((h m).nonneg i),
    fun x ↦ hasFDerivAt_distributedObjective_grad fun m ↦ (h m).hasFDerivAt x,
    fun x s ↦ ?_⟩
  have hsum : ∑ m : Fin M, w m * f m (x + s) ≤
      ∑ m : Fin M, w m * (f m x + ⟪g m x, s⟫_ℝ + (1 / 2 : ℝ) * ∑ i : ι, L m i * ‖s i‖ ^ 2) :=
    Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ((h m).apply_add_le x s) (hw m)
  have hgrad : ⟪∑ m : Fin M, w m • g m x, s⟫_ℝ = ∑ m : Fin M, w m * ⟪g m x, s⟫_ℝ := by
    simp [sum_inner, real_inner_smul_left]
  have hquad :
      ∑ m : Fin M, w m * ((1 / 2 : ℝ) * ∑ i : ι, L m i * ‖s i‖ ^ 2) =
        (1 / 2 : ℝ) * ∑ i : ι, (∑ m : Fin M, w m * L m i) * ‖s i‖ ^ 2 := by
    have hswap :
        ∑ m : Fin M, ∑ i : ι, w m * L m i * ‖s i‖ ^ 2 =
          ∑ i : ι, ∑ m : Fin M, w m * L m i * ‖s i‖ ^ 2 :=
      Finset.sum_comm (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset ι))
    calc
      ∑ m : Fin M, w m * ((1 / 2 : ℝ) * ∑ i : ι, L m i * ‖s i‖ ^ 2)
        = (1 / 2 : ℝ) * ∑ m : Fin M, ∑ i : ι, w m * L m i * ‖s i‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (1 / 2 : ℝ) * ∑ i : ι, ∑ m : Fin M, w m * L m i * ‖s i‖ ^ 2 := by rw [hswap]
      _ = (1 / 2 : ℝ) * ∑ i : ι, (∑ m : Fin M, w m * L m i) * ‖s i‖ ^ 2 := by
          refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [Finset.sum_mul]
  have hexp :
      ∑ m : Fin M, w m * (f m x + ⟪g m x, s⟫_ℝ + (1 / 2 : ℝ) * ∑ i : ι, L m i * ‖s i‖ ^ 2) =
        (∑ m : Fin M, w m * f m x) + (∑ m : Fin M, w m * ⟪g m x, s⟫_ℝ) +
          ∑ m : Fin M, w m * ((1 / 2 : ℝ) * ∑ i : ι, L m i * ‖s i‖ ^ 2) := by
    simp only [mul_add, Finset.sum_add_distrib]
  dsimp only
  rw [distributedObjective_def, distributedObjective_def]
  rw [hexp, ← hgrad, hquad] at hsum
  exact hsum

end DistributedObjective

/-! ### Generic distributed training meta-algorithm -/

section MetaAlgorithm

/-- Single step $x^{k+1} = x^k - \gamma^k \sum_{m=1}^M w_m A^{\mathrm{update}}(k, m, x^k)$ of the
generic distributed training meta-algorithm on a real normed space `E`. -/
def metaAlgorithmStep {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : ℕ → Fin M → E → E) (γ : ℝ) (k : ℕ) (x : E) : E :=
  x - γ • ∑ m : Fin M, w m • A_update k m x

/-- Definitional unfolding of `metaAlgorithmStep`. -/
theorem metaAlgorithmStep_def {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : ℕ → Fin M → E → E) (γ : ℝ) (k : ℕ) (x : E) :
    metaAlgorithmStep w A_update γ k x = x - γ • ∑ m : Fin M, w m • A_update k m x :=
  rfl

/-- Evaluation rewrite for `metaAlgorithmStep`. -/
@[simp, grind =]
theorem metaAlgorithmStep_apply {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : ℕ → Fin M → E → E) (γ : ℝ) (k : ℕ) (x : E) :
    metaAlgorithmStep w A_update γ k x = x - γ • ∑ m : Fin M, w m • A_update k m x :=
  rfl

/-- Iterate sequence $k \mapsto x^k$ of the generic distributed training meta-algorithm starting
from initial model `x₀`. -/
def metaAlgorithmIter {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : ℕ → Fin M → E → E) (γ : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => metaAlgorithmStep w A_update (γ k) k (metaAlgorithmIter w A_update γ x₀ k)

/-- Base case $k = 0$ of `metaAlgorithmIter`. -/
@[simp, grind =]
theorem metaAlgorithmIter_zero {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : ℕ → Fin M → E → E) (γ : ℕ → ℝ) (x₀ : E) :
    metaAlgorithmIter w A_update γ x₀ 0 = x₀ :=
  rfl

/-- Inductive step $k + 1$ of `metaAlgorithmIter`. -/
@[simp, grind =]
theorem metaAlgorithmIter_succ {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : ℕ → Fin M → E → E) (γ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    metaAlgorithmIter w A_update γ x₀ (k + 1) =
      metaAlgorithmStep w A_update (γ k) k (metaAlgorithmIter w A_update γ x₀ k) :=
  rfl

/-- Gradient descent specialization: when $A^{\mathrm{update}}(k, m, x) = \alpha^k g_m(x)$, the
meta-algorithm step reduces to $x^{k+1} = x^k - (\gamma^k \alpha^k) \sum_{m=1}^M w_m g_m(x^k)$. -/
theorem metaAlgorithmStep_gd {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : ℕ → Fin M → E → E) (g : Fin M → E → E)
    (γ α : ℕ → ℝ) (k : ℕ) (x : E)
    (hupd : ∀ m : Fin M, A_update k m x = α k • g m x) :
    metaAlgorithmStep w A_update (γ k) k x =
      x - (γ k * α k) • ∑ m : Fin M, w m • g m x := by
  rw [metaAlgorithmStep_def]
  have hsum : (∑ m : Fin M, w m • A_update k m x) =
      α k • ∑ m : Fin M, w m • g m x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hupd m, smul_comm]
  rw [hsum, smul_smul]

/-- Unbiasedness of the aggregated mini-batch stochastic gradient update: when each worker
$m \in [M]$ forms $u_m^k(\omega) = b^{-1} \sum_{j : \mathrm{Fin}\ b} g_\ell(x, \xi_{m,j}(\omega))$
($b \ge 1$) from integrable unbiased samples of $g_m(x)$, the expected aggregated update equals
$\sum_{m=1}^M w_m g_m(x)$. -/
theorem metaAlgorithm_minibatch_unbiased {M b : ℕ} {Ω Ξ E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (hb : 1 ≤ b) (w : Fin M → ℝ)
    (g_loss : E → Ξ → E) (g : Fin M → E → E) (ξ : Fin M → Fin b → Ω → Ξ) (x : E)
    (hint : ∀ (m : Fin M) (j : Fin b), Integrable (fun ω ↦ g_loss x (ξ m j ω)) P)
    (hunb : ∀ (m : Fin M) (j : Fin b), ∫ ω, g_loss x (ξ m j ω) ∂P = g m x) :
    ∫ ω, (∑ m : Fin M, w m • ((b : ℝ)⁻¹ • ∑ j : Fin b, g_loss x (ξ m j ω))) ∂P =
      ∑ m : Fin M, w m • g m x := by
  by_cases hE : CompleteSpace E
  · have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hint_worker : ∀ m : Fin M,
        Integrable (fun ω ↦ w m • ((b : ℝ)⁻¹ • ∑ j : Fin b, g_loss x (ξ m j ω))) P := by
      intro m
      exact ((integrable_finsetSum Finset.univ fun j _ ↦ hint m j).smul (b : ℝ)⁻¹).smul (w m)
    rw [integral_finsetSum Finset.univ fun m _ ↦ hint_worker m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_smul, integral_smul,
      integral_finsetSum Finset.univ fun j _ ↦ hint m j]
    simp_rw [hunb m]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ b, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hb_ne, mul_one]
  · rw [integral_of_not_completeSpace hE]
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hg0 : g m x = 0 := by
      rw [← hunb m ⟨0, hb⟩, integral_of_not_completeSpace hE]
    rw [hg0, smul_zero]

/-- Expectation of a full mini-batch SGD meta-algorithm step over a probability space `(Ω, P)`
equals the deterministic gradient step. -/
theorem integral_metaAlgorithmStep_minibatch {M b : ℕ} {Ω Ξ E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (hb : 1 ≤ b) (w : Fin M → ℝ)
    (g_loss : E → Ξ → E) (g : Fin M → E → E) (ξ : Fin M → Fin b → Ω → Ξ)
    (γ : ℝ) (k : ℕ) (x : E)
    (hint : ∀ (m : Fin M) (j : Fin b), Integrable (fun ω ↦ g_loss x (ξ m j ω)) P)
    (hunb : ∀ (m : Fin M) (j : Fin b), ∫ ω, g_loss x (ξ m j ω) ∂P = g m x) :
    ∫ ω, metaAlgorithmStep w
        (fun _ m y ↦ (b : ℝ)⁻¹ • ∑ j : Fin b, g_loss y (ξ m j ω)) γ k x ∂P =
      metaAlgorithmStep w (fun _ m y ↦ g m y) γ k x := by
  have hint_worker : ∀ m : Fin M,
      Integrable (fun ω ↦ w m • ((b : ℝ)⁻¹ • ∑ j : Fin b, g_loss x (ξ m j ω))) P := by
    intro m
    exact ((integrable_finsetSum Finset.univ fun j _ ↦ hint m j).smul (b : ℝ)⁻¹).smul (w m)
  have hint_agg : Integrable
      (fun ω ↦ γ • ∑ m : Fin M, w m • ((b : ℝ)⁻¹ • ∑ j : Fin b, g_loss x (ξ m j ω))) P :=
    (integrable_finsetSum Finset.univ fun m _ ↦ hint_worker m).smul γ
  simp only [metaAlgorithmStep_def]
  rw [integral_sub (integrable_const x) hint_agg, integral_const, probReal_univ, one_smul,
    integral_smul, metaAlgorithm_minibatch_unbiased P hb w g_loss g ξ x hint hunb]

end MetaAlgorithm

/-! ### Bandwidth and communication time model -/

section BandwidthModel

/-- Uplink communication time $T_{\mathrm{comm}}^u(c, B) = c / B$ to transmit a payload of size
`c` over a link with bandwidth `B`. -/
def uplinkCommTime (c B : ℝ) : ℝ :=
  c / B

/-- Definitional unfolding of `uplinkCommTime`. -/
theorem uplinkCommTime_def (c B : ℝ) : uplinkCommTime c B = c / B :=
  rfl

/-- Downlink communication time $T_{\mathrm{comm}}^d(c, B, \alpha) = \alpha (c / B)$ with
broadcasting congestion coefficient `α`. -/
def downlinkCommTime (c B α : ℝ) : ℝ :=
  α * (c / B)

/-- Definitional unfolding of `downlinkCommTime`. -/
theorem downlinkCommTime_def (c B α : ℝ) : downlinkCommTime c B α = α * (c / B) :=
  rfl

/-- Total per-round step time $T_{\mathrm{step}}(c, B, T_{\mathrm{comp}}, \alpha) =
c / B + T_{\mathrm{comp}} + \alpha (c / B)$ combining uplink communication, local computation,
and downlink broadcast. -/
def roundStepTime (c B Tcomp α : ℝ) : ℝ :=
  uplinkCommTime c B + Tcomp + downlinkCommTime c B α

/-- Definitional unfolding of `roundStepTime`. -/
theorem roundStepTime_def (c B Tcomp α : ℝ) :
    roundStepTime c B Tcomp α = uplinkCommTime c B + Tcomp + downlinkCommTime c B α :=
  rfl

/-- Asymmetric-congestion compression budget $c_{\alpha}(B, t, T_{\mathrm{comp}}) =
B \cdot \frac{t - T_{\mathrm{comp}}}{1 + \alpha}$ for round time limit `t`, compute time `Tcomp`,
bandwidth `B`, and congestion factor `α`. -/
def asymCompressionBudget (B t Tcomp α : ℝ) : ℝ :=
  B * ((t - Tcomp) / (1 + α))

/-- Definitional unfolding of `asymCompressionBudget`. -/
theorem asymCompressionBudget_def (B t Tcomp α : ℝ) :
    asymCompressionBudget B t Tcomp α = B * ((t - Tcomp) / (1 + α)) :=
  rfl

/-- Symmetric ($\alpha = 1$) Kimad compression budget $c = B \frac{t - T_{\mathrm{comp}}}{2}$. -/
def compressionBudget (B t Tcomp : ℝ) : ℝ :=
  B * ((t - Tcomp) / 2)

/-- Definitional unfolding of `compressionBudget`. -/
theorem compressionBudget_def (B t Tcomp : ℝ) :
    compressionBudget B t Tcomp = B * ((t - Tcomp) / 2) :=
  rfl

/-- `compressionBudget` coincides with `asymCompressionBudget` at congestion coefficient
$\alpha = 1$. -/
theorem compressionBudget_eq_asym (B t Tcomp : ℝ) :
    compressionBudget B t Tcomp = asymCompressionBudget B t Tcomp 1 := by
  rw [compressionBudget_def, asymCompressionBudget_def]
  norm_num

/-- For positive bandwidth $B > 0$ and $1 + \alpha > 0$, the round step time does not exceed the
time budget $t$ if and only if the payload size $c$ is at most `asymCompressionBudget`. -/
theorem roundStepTime_le_iff_le_asymCompressionBudget {c B t Tcomp α : ℝ}
    (hB : 0 < B) (hα : 0 < 1 + α) :
    roundStepTime c B Tcomp α ≤ t ↔ c ≤ asymCompressionBudget B t Tcomp α := by
  rw [roundStepTime_def, uplinkCommTime_def, downlinkCommTime_def, asymCompressionBudget_def]
  have h1 : c / B + Tcomp + α * (c / B) = c * ((1 + α) / B) + Tcomp := by ring
  have hrate : 0 < (1 + α) / B := div_pos hα hB
  rw [h1]
  constructor
  · intro hle
    have hsub : c * ((1 + α) / B) ≤ t - Tcomp := by linarith
    have hdiv := (le_div_iff₀ hrate).2 hsub
    have hrew : (t - Tcomp) / ((1 + α) / B) = B * ((t - Tcomp) / (1 + α)) := by
      field_simp [hB.ne', hα.ne']
    rwa [hrew] at hdiv
  · intro hc
    have hrew : B * ((t - Tcomp) / (1 + α)) = (t - Tcomp) / ((1 + α) / B) := by
      field_simp [hB.ne', hα.ne']
    rw [hrew] at hc
    have hmul := (le_div_iff₀ hrate).1 hc
    linarith

/-- For positive bandwidth $B > 0$ and $\alpha = 1$, the round step time meets the time budget $t$
if and only if $c \le \mathrm{compressionBudget}(B, t, T_{\mathrm{comp}})$. -/
theorem roundStepTime_le_iff_le_compressionBudget {c B t Tcomp : ℝ} (hB : 0 < B) :
    roundStepTime c B Tcomp 1 ≤ t ↔ c ≤ compressionBudget B t Tcomp := by
  have hα : (0 : ℝ) < 1 + 1 := by norm_num
  rw [compressionBudget_eq_asym]
  exact roundStepTime_le_iff_le_asymCompressionBudget hB hα

/-- Setting $c = \mathrm{asymCompressionBudget}(B, t, T_{\mathrm{comp}}, \alpha)$ achieves exact
round step time $t$ whenever $B \ne 0$ and $1 + \alpha \ne 0$. -/
theorem roundStepTime_asymCompressionBudget_eq {B t Tcomp α : ℝ}
    (hB : B ≠ 0) (hα : 1 + α ≠ 0) :
    roundStepTime (asymCompressionBudget B t Tcomp α) B Tcomp α = t := by
  rw [roundStepTime_def, uplinkCommTime_def, downlinkCommTime_def, asymCompressionBudget_def]
  field_simp [hB, hα]
  ring

/-- Setting $c = \mathrm{compressionBudget}(B, t, T_{\mathrm{comp}})$ achieves exact round step
time $t$ under symmetric broadcasting ($\alpha = 1$) whenever $B > 0$. -/
theorem roundStepTime_compressionBudget_eq {B t Tcomp : ℝ} (hB : 0 < B) :
    roundStepTime (compressionBudget B t Tcomp) B Tcomp 1 = t := by
  rw [compressionBudget_eq_asym]
  exact roundStepTime_asymCompressionBudget_eq hB.ne' (by norm_num)

/-- Nonnegativity of `compressionBudget` when bandwidth is nonnegative and
$T_{\mathrm{comp}} \le t$. -/
theorem compressionBudget_nonneg {B t Tcomp : ℝ} (hB : 0 ≤ B) (ht : Tcomp ≤ t) :
    0 ≤ compressionBudget B t Tcomp := by
  rw [compressionBudget_def]
  exact mul_nonneg hB (div_nonneg (sub_nonneg.2 ht) (by norm_num))

/-- Monotonicity of `compressionBudget` with respect to bandwidth when $T_{\mathrm{comp}} \le t$. -/
theorem compressionBudget_mono_bandwidth {B₁ B₂ t Tcomp : ℝ}
    (hB : B₁ ≤ B₂) (ht : Tcomp ≤ t) :
    compressionBudget B₁ t Tcomp ≤ compressionBudget B₂ t Tcomp := by
  rw [compressionBudget_def, compressionBudget_def]
  exact mul_le_mul_of_nonneg_right hB (div_nonneg (sub_nonneg.2 ht) (by norm_num))

/-- Monotonicity of `compressionBudget` with respect to the round time budget $t$ when $B \ge 0$. -/
theorem compressionBudget_mono_time {B t₁ t₂ Tcomp : ℝ}
    (hB : 0 ≤ B) (ht : t₁ ≤ t₂) :
    compressionBudget B t₁ Tcomp ≤ compressionBudget B t₂ Tcomp := by
  rw [compressionBudget_def, compressionBudget_def]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_sub_right ht Tcomp) (by norm_num)) hB

/-- Sinusoidal synthetic bandwidth trace $B(\tau) = \eta \sin^2(\theta \tau) + \delta$ with
amplitude $\eta$, frequency $\theta$, and baseline $\delta$. -/
def sinusoidalBandwidth (η θ δ τ : ℝ) : ℝ :=
  η * (Real.sin (θ * τ)) ^ 2 + δ

/-- Definitional unfolding of `sinusoidalBandwidth`. -/
theorem sinusoidalBandwidth_def (η θ δ τ : ℝ) :
    sinusoidalBandwidth η θ δ τ = η * (Real.sin (θ * τ)) ^ 2 + δ :=
  rfl

/-- For $\eta \ge 0$, `sinusoidalBandwidth η θ δ τ` remains within the closed interval
$[\delta, \delta + \eta]$ for all times $\tau$. -/
theorem sinusoidalBandwidth_mem_Icc {η : ℝ} (hη : 0 ≤ η) (θ δ τ : ℝ) :
    sinusoidalBandwidth η θ δ τ ∈ Set.Icc δ (δ + η) := by
  rw [sinusoidalBandwidth_def, Set.mem_Icc]
  have hsq_nonneg : 0 ≤ (Real.sin (θ * τ)) ^ 2 := sq_nonneg _
  have hsq_le_one : (Real.sin (θ * τ)) ^ 2 ≤ 1 := Real.sin_sq_le_one (θ * τ)
  constructor
  · linarith [mul_nonneg hη hsq_nonneg]
  · linarith [mul_le_mul_of_nonneg_left hsq_le_one hη]

end BandwidthModel

/-! ### Kimad and Detailed Kimad algorithms -/

section KimadAlgorithm

/-- Joint server-and-worker state of the bidirectional error-feedback Kimad algorithm across
$M$ workers on a real normed space `E`. -/
@[ext]
structure KimadState (M : ℕ) (E : Type*) where
  /-- Current global parameter vector $x^k$ stored on the server. -/
  model : E
  /-- Server-side model estimator $\hat{x}_{\mathrm{server}}^{k-1}$. -/
  modelEstServer : E
  /-- Worker-side model estimators $\hat{x}_m^{k-1}$ for $m \in [M]$. -/
  modelEstWorker : Fin M → E
  /-- Server-side update estimators $\hat{u}_{m,\mathrm{server}}^{k-1}$ for $m \in [M]$. -/
  updateEstServer : Fin M → E
  /-- Worker-side update estimators $\hat{u}_{m,\mathrm{worker}}^{k-1}$ for $m \in [M]$. -/
  updateEstWorker : Fin M → E

/-- Synchronized initial `KimadState` from initial model `x₀`, shared initial model estimator
`xHat₀`, and shared initial update estimators `uHat₀`. -/
def KimadState.init {M : ℕ} {E : Type*} (x₀ xHat₀ : E) (uHat₀ : Fin M → E) :
    KimadState M E where
  model := x₀
  modelEstServer := xHat₀
  modelEstWorker := fun _ ↦ xHat₀
  updateEstServer := uHat₀
  updateEstWorker := uHat₀

/-- Definitional unfolding of `KimadState.init`. -/
theorem KimadState.init_def {M : ℕ} {E : Type*} (x₀ xHat₀ : E) (uHat₀ : Fin M → E) :
    KimadState.init x₀ xHat₀ uHat₀ =
      { model := x₀
        modelEstServer := xHat₀
        modelEstWorker := fun _ ↦ xHat₀
        updateEstServer := uHat₀
        updateEstWorker := uHat₀ } :=
  rfl

/-- Initial model projection of `KimadState.init`. -/
@[simp, grind =]
theorem KimadState.init_model {M : ℕ} {E : Type*} (x₀ xHat₀ : E) (uHat₀ : Fin M → E) :
    (KimadState.init x₀ xHat₀ uHat₀).model = x₀ :=
  rfl

/-- Initial server model estimator projection of `KimadState.init`. -/
@[simp, grind =]
theorem KimadState.init_modelEstServer {M : ℕ} {E : Type*} (x₀ xHat₀ : E)
    (uHat₀ : Fin M → E) :
    (KimadState.init x₀ xHat₀ uHat₀).modelEstServer = xHat₀ :=
  rfl

/-- Initial worker model estimator projection of `KimadState.init`. -/
@[simp, grind =]
theorem KimadState.init_modelEstWorker {M : ℕ} {E : Type*} (x₀ xHat₀ : E)
    (uHat₀ : Fin M → E) (m : Fin M) :
    (KimadState.init x₀ xHat₀ uHat₀).modelEstWorker m = xHat₀ :=
  rfl

/-- Initial server update estimator projection of `KimadState.init`. -/
@[simp, grind =]
theorem KimadState.init_updateEstServer {M : ℕ} {E : Type*} (x₀ xHat₀ : E)
    (uHat₀ : Fin M → E) (m : Fin M) :
    (KimadState.init x₀ xHat₀ uHat₀).updateEstServer m = uHat₀ m :=
  rfl

/-- Initial worker update estimator projection of `KimadState.init`. -/
@[simp, grind =]
theorem KimadState.init_updateEstWorker {M : ℕ} {E : Type*} (x₀ xHat₀ : E)
    (uHat₀ : Fin M → E) (m : Fin M) :
    (KimadState.init x₀ xHat₀ uHat₀).updateEstWorker m = uHat₀ m :=
  rfl

/-- Single communication round $k$ of the Kimad algorithm (and Detailed Kimad algorithm):
1. Server selects
   $C^k = A^{\mathrm{compress}}(x^k, \hat{x}_{\mathrm{server}}^{k-1}, B_{\mathrm{down}}, t)$,
   updates
   $\hat{x}_{\mathrm{server}}^k = \hat{x}_{\mathrm{server}}^{k-1} +
     C^k(x^k - \hat{x}_{\mathrm{server}}^{k-1})$,
   and broadcasts $\Delta_{\mathrm{down}}^k = C^k(x^k - \hat{x}_{\mathrm{server}}^{k-1})$.
2. Each worker $m$ updates $\hat{x}_m^k = \hat{x}_m^{k-1} + \Delta_{\mathrm{down}}^k$, computes
   $u_m^k = A_m^{\mathrm{update}}(k, \hat{x}_m^k)$, selects
   $C_m^k = A^{\mathrm{compress}}(u_m^k, \hat{u}_{m,\mathrm{worker}}^{k-1}, B_m, t)$, updates
   $\hat{u}_{m,\mathrm{worker}}^k = \hat{u}_{m,\mathrm{worker}}^{k-1} +
     C_m^k(u_m^k - \hat{u}_{m,\mathrm{worker}}^{k-1})$,
   and uploads $\Delta_{m,\mathrm{up}}^k = C_m^k(u_m^k - \hat{u}_{m,\mathrm{worker}}^{k-1})$.
3. Server updates
   $\hat{u}_{m,\mathrm{server}}^k = \hat{u}_{m,\mathrm{server}}^{k-1} + \Delta_{m,\mathrm{up}}^k$
   and updates $x^{k+1} = x^k - \gamma \sum_{m=1}^M w_m \hat{u}_{m,\mathrm{server}}^k$. -/
def kimadRound {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℝ) (B_up : Fin M → ℝ) (t γ : ℝ) (k : ℕ)
    (s : KimadState M E) : KimadState M E :=
  let cDown := A_compress s.model s.modelEstServer B_down t
  let deltaDown := cDown (s.model - s.modelEstServer)
  let xHatServer := s.modelEstServer + deltaDown
  let xHatWorker : Fin M → E := fun m ↦ s.modelEstWorker m + deltaDown
  let u : Fin M → E := fun m ↦ A_update m k (xHatWorker m)
  let deltaUp : Fin M → E := fun m ↦
    let cUp := A_compress (u m) (s.updateEstWorker m) (B_up m) t
    cUp (u m - s.updateEstWorker m)
  let uHatWorker : Fin M → E := fun m ↦ s.updateEstWorker m + deltaUp m
  let uHatServer : Fin M → E := fun m ↦ s.updateEstServer m + deltaUp m
  { model := s.model - γ • ∑ m : Fin M, w m • uHatServer m
    modelEstServer := xHatServer
    modelEstWorker := xHatWorker
    updateEstServer := uHatServer
    updateEstWorker := uHatWorker }

/-- Definitional unfolding of `kimadRound`. -/
theorem kimadRound_def {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℝ) (B_up : Fin M → ℝ) (t γ : ℝ) (k : ℕ)
    (s : KimadState M E) :
    kimadRound w A_update A_compress B_down B_up t γ k s =
      let cDown := A_compress s.model s.modelEstServer B_down t
      let deltaDown := cDown (s.model - s.modelEstServer)
      let xHatServer := s.modelEstServer + deltaDown
      let xHatWorker : Fin M → E := fun m ↦ s.modelEstWorker m + deltaDown
      let u : Fin M → E := fun m ↦ A_update m k (xHatWorker m)
      let deltaUp : Fin M → E := fun m ↦
        let cUp := A_compress (u m) (s.updateEstWorker m) (B_up m) t
        cUp (u m - s.updateEstWorker m)
      let uHatWorker : Fin M → E := fun m ↦ s.updateEstWorker m + deltaUp m
      let uHatServer : Fin M → E := fun m ↦ s.updateEstServer m + deltaUp m
      { model := s.model - γ • ∑ m : Fin M, w m • uHatServer m
        modelEstServer := xHatServer
        modelEstWorker := xHatWorker
        updateEstServer := uHatServer
        updateEstWorker := uHatWorker } :=
  rfl

/-- Server model projection after one `kimadRound`. -/
@[simp, grind =]
theorem kimadRound_model {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℝ) (B_up : Fin M → ℝ) (t γ : ℝ) (k : ℕ)
    (s : KimadState M E) :
    (kimadRound w A_update A_compress B_down B_up t γ k s).model =
      s.model - γ • ∑ m : Fin M, w m • (s.updateEstServer m +
        A_compress (A_update m k (s.modelEstWorker m +
            A_compress s.model s.modelEstServer B_down t (s.model - s.modelEstServer)))
          (s.updateEstWorker m) (B_up m) t
          (A_update m k (s.modelEstWorker m +
              A_compress s.model s.modelEstServer B_down t (s.model - s.modelEstServer)) -
            s.updateEstWorker m)) :=
  rfl

/-- Server model estimator projection after one `kimadRound`. -/
@[simp, grind =]
theorem kimadRound_modelEstServer {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℝ) (B_up : Fin M → ℝ) (t γ : ℝ) (k : ℕ)
    (s : KimadState M E) :
    (kimadRound w A_update A_compress B_down B_up t γ k s).modelEstServer =
      s.modelEstServer +
        A_compress s.model s.modelEstServer B_down t (s.model - s.modelEstServer) :=
  rfl

/-- Worker model estimator projection after one `kimadRound`. -/
@[simp, grind =]
theorem kimadRound_modelEstWorker {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℝ) (B_up : Fin M → ℝ) (t γ : ℝ) (k : ℕ)
    (s : KimadState M E) (m : Fin M) :
    (kimadRound w A_update A_compress B_down B_up t γ k s).modelEstWorker m =
      s.modelEstWorker m +
        A_compress s.model s.modelEstServer B_down t (s.model - s.modelEstServer) :=
  rfl

/-- Server update estimator projection after one `kimadRound`. -/
@[simp, grind =]
theorem kimadRound_updateEstServer {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℝ) (B_up : Fin M → ℝ) (t γ : ℝ) (k : ℕ)
    (s : KimadState M E) (m : Fin M) :
    (kimadRound w A_update A_compress B_down B_up t γ k s).updateEstServer m =
      s.updateEstServer m +
        A_compress (A_update m k (s.modelEstWorker m +
            A_compress s.model s.modelEstServer B_down t (s.model - s.modelEstServer)))
          (s.updateEstWorker m) (B_up m) t
          (A_update m k (s.modelEstWorker m +
              A_compress s.model s.modelEstServer B_down t (s.model - s.modelEstServer)) -
            s.updateEstWorker m) :=
  rfl

/-- Worker update estimator projection after one `kimadRound`. -/
@[simp, grind =]
theorem kimadRound_updateEstWorker {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℝ) (B_up : Fin M → ℝ) (t γ : ℝ) (k : ℕ)
    (s : KimadState M E) (m : Fin M) :
    (kimadRound w A_update A_compress B_down B_up t γ k s).updateEstWorker m =
      s.updateEstWorker m +
        A_compress (A_update m k (s.modelEstWorker m +
            A_compress s.model s.modelEstServer B_down t (s.model - s.modelEstServer)))
          (s.updateEstWorker m) (B_up m) t
          (A_update m k (s.modelEstWorker m +
              A_compress s.model s.modelEstServer B_down t (s.model - s.modelEstServer)) -
            s.updateEstWorker m) :=
  rfl

/-- Multi-round trajectory $k \mapsto s_k$ of the Kimad algorithm starting from initial state
`s₀`. -/
def kimadIter {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℕ → ℝ) (B_up : ℕ → Fin M → ℝ) (t : ℝ) (γ : ℕ → ℝ)
    (s₀ : KimadState M E) : ℕ → KimadState M E
  | 0 => s₀
  | k + 1 =>
    kimadRound w A_update A_compress (B_down k) (B_up k) t (γ k) k
      (kimadIter w A_update A_compress B_down B_up t γ s₀ k)

/-- Base case $k = 0$ of `kimadIter`. -/
@[simp, grind =]
theorem kimadIter_zero {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℕ → ℝ) (B_up : ℕ → Fin M → ℝ) (t : ℝ) (γ : ℕ → ℝ)
    (s₀ : KimadState M E) :
    kimadIter w A_update A_compress B_down B_up t γ s₀ 0 = s₀ :=
  rfl

/-- Inductive step $k + 1$ of `kimadIter`. -/
@[simp, grind =]
theorem kimadIter_succ {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℕ → ℝ) (B_up : ℕ → Fin M → ℝ) (t : ℝ) (γ : ℕ → ℝ)
    (s₀ : KimadState M E) (k : ℕ) :
    kimadIter w A_update A_compress B_down B_up t γ s₀ (k + 1) =
      kimadRound w A_update A_compress (B_down k) (B_up k) t (γ k) k
        (kimadIter w A_update A_compress B_down B_up t γ s₀ k) :=
  rfl

/-- Single-round preservation of server–worker estimator synchronization. -/
theorem kimadRound_estimator_sync {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℝ) (B_up : Fin M → ℝ) (t γ : ℝ) (k : ℕ)
    (s : KimadState M E)
    (hx : ∀ m : Fin M, s.modelEstServer = s.modelEstWorker m)
    (hu : ∀ m : Fin M, s.updateEstServer m = s.updateEstWorker m)
    (m : Fin M) :
    (kimadRound w A_update A_compress B_down B_up t γ k s).modelEstServer =
      (kimadRound w A_update A_compress B_down B_up t γ k s).modelEstWorker m ∧
    (kimadRound w A_update A_compress B_down B_up t γ k s).updateEstServer m =
      (kimadRound w A_update A_compress B_down B_up t γ k s).updateEstWorker m := by
  simp only [kimadRound_modelEstServer, kimadRound_modelEstWorker,
    kimadRound_updateEstServer, kimadRound_updateEstWorker]
  exact ⟨by rw [hx m], by rw [hu m]⟩

/-- Estimator synchronization invariant: if initially
$\hat{x}_{\mathrm{server}}^{-1} = \hat{x}_m^{-1}$ and
$\hat{u}_{m,\mathrm{server}}^{-1} = \hat{u}_{m,\mathrm{worker}}^{-1}$ for all $m \in [M]$, then
for every round $k \ge 0$ and every worker $m$, server and worker estimators remain identical. -/
theorem kimadIter_estimator_sync {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℕ → ℝ) (B_up : ℕ → Fin M → ℝ) (t : ℝ) (γ : ℕ → ℝ)
    (s₀ : KimadState M E)
    (hx : ∀ m : Fin M, s₀.modelEstServer = s₀.modelEstWorker m)
    (hu : ∀ m : Fin M, s₀.updateEstServer m = s₀.updateEstWorker m)
    (k : ℕ) (m : Fin M) :
    (kimadIter w A_update A_compress B_down B_up t γ s₀ k).modelEstServer =
      (kimadIter w A_update A_compress B_down B_up t γ s₀ k).modelEstWorker m ∧
    (kimadIter w A_update A_compress B_down B_up t γ s₀ k).updateEstServer m =
      (kimadIter w A_update A_compress B_down B_up t γ s₀ k).updateEstWorker m := by
  induction k with
  | zero => exact ⟨hx m, hu m⟩
  | succ k ih =>
    have ihAll : ∀ m' : Fin M,
        (kimadIter w A_update A_compress B_down B_up t γ s₀ k).modelEstServer =
          (kimadIter w A_update A_compress B_down B_up t γ s₀ k).modelEstWorker m' ∧
        (kimadIter w A_update A_compress B_down B_up t γ s₀ k).updateEstServer m' =
          (kimadIter w A_update A_compress B_down B_up t γ s₀ k).updateEstWorker m' := by
      -- Induct over `k` universally in `m` so `ih` applies at all workers.
      clear ih m
      induction k with
      | zero => intro m'; exact ⟨hx m', hu m'⟩
      | succ k ih' =>
        intro m'
        exact kimadRound_estimator_sync w A_update A_compress (B_down k) (B_up k) t (γ k) k
          (kimadIter w A_update A_compress B_down B_up t γ s₀ k)
          (fun j ↦ (ih' j).1) (fun j ↦ (ih' j).2) m'
    exact kimadRound_estimator_sync w A_update A_compress (B_down k) (B_up k) t (γ k) k
      (kimadIter w A_update A_compress B_down B_up t γ s₀ k)
      (fun j ↦ (ihAll j).1) (fun j ↦ (ihAll j).2) m

/-- Uncompressed equivalence: when `A_compress` selects the identity map `id` everywhere and
initial estimators are synchronized, the Kimad model trajectory coincides identically with
`metaAlgorithmIter` for all $k \ge 0$. -/
theorem kimadIter_eq_metaAlgorithmIter_of_id {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin M → ℝ) (A_update : Fin M → ℕ → E → E)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℕ → ℝ) (B_up : ℕ → Fin M → ℝ) (t : ℝ) (γ : ℕ → ℝ)
    (s₀ : KimadState M E)
    (hx : ∀ m : Fin M, s₀.modelEstServer = s₀.modelEstWorker m)
    (hu : ∀ m : Fin M, s₀.updateEstServer m = s₀.updateEstWorker m)
    (hcomp : ∀ (v vHat : E) (B t' : ℝ), A_compress v vHat B t' = id)
    (k : ℕ) :
    (kimadIter w A_update A_compress B_down B_up t γ s₀ k).model =
      metaAlgorithmIter w (fun r m x ↦ A_update m r x) γ s₀.model k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    set s := kimadIter w A_update A_compress B_down B_up t γ s₀ k
    have hsync := kimadIter_estimator_sync w A_update A_compress B_down B_up t γ s₀ hx hu k
    rw [kimadIter_succ, kimadRound_model, metaAlgorithmIter_succ, metaAlgorithmStep_def, ← ih]
    simp only [hcomp, id_eq]
    have hsum :
        (∑ m : Fin M, w m • (s.updateEstServer m +
            (A_update m k (s.modelEstWorker m + (s.model - s.modelEstServer)) -
              s.updateEstWorker m))) =
          ∑ m : Fin M, w m • A_update m k s.model := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← (hsync m).1, add_sub_cancel, ← (hsync m).2, add_sub_cancel]
    rw [hsum]

/-- Single-worker EF21 reduction: when $M = 1$, $w_0 = 1$, downlink compression is `id`,
$A_0^{\mathrm{update}}(k, x) = g(x)$, and $\hat{u}_0^{-1} = u_{\mathrm{init}}$ (with synchronized
initial estimators), the model sequence $x^k = (\mathrm{kimadIter}\ \dots\ k).\mathrm{model}$ and
post-round gradient estimator
$\hat{u}^k = (\mathrm{kimadIter}\ \dots\ (k + 1)).\mathrm{updateEstServer}\ 0$
satisfy the exact EF21 recurrence
$x^{k+1} = x^k - \gamma^k \hat{u}^k$ and
$\hat{u}^{k+1} = \hat{u}^k + C_0^{k+1}(g(x^{k+1}) - \hat{u}^k)$. -/
theorem kimadIter_single_worker_ef21 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Fin 1 → ℝ) (hw : w 0 = 1)
    (A_update : Fin 1 → ℕ → E → E) (g : E → E)
    (hupd : ∀ (k : ℕ) (x : E), A_update 0 k x = g x)
    (A_compress : E → E → ℝ → ℝ → E → E)
    (B_down : ℕ → ℝ) (B_up : ℕ → Fin 1 → ℝ) (t : ℝ) (γ : ℕ → ℝ)
    (s₀ : KimadState 1 E) (u_init : E)
    (hx : s₀.modelEstServer = s₀.modelEstWorker 0)
    (hu : s₀.updateEstServer 0 = s₀.updateEstWorker 0)
    (hu_init : s₀.updateEstServer 0 = u_init)
    (hdown : ∀ (k : ℕ) (x xHat : E), A_compress x xHat (B_down k) t = id) :
    let s := kimadIter w A_update A_compress B_down B_up t γ s₀
    (s 0).updateEstServer 0 = u_init ∧
    (s 1).updateEstServer 0 =
      u_init + A_compress (g (s 0).model) u_init (B_up 0 0) t (g (s 0).model - u_init) ∧
    ∀ k : ℕ,
      (s (k + 1)).model = (s k).model - γ k • (s (k + 1)).updateEstServer 0 ∧
      (s (k + 2)).updateEstServer 0 =
        (s (k + 1)).updateEstServer 0 +
          A_compress (g (s (k + 1)).model) ((s (k + 1)).updateEstServer 0)
            (B_up (k + 1) 0) t (g (s (k + 1)).model - (s (k + 1)).updateEstServer 0) := by
  dsimp only
  set s := kimadIter w A_update A_compress B_down B_up t γ s₀
  have hxAll : ∀ m : Fin 1, s₀.modelEstServer = s₀.modelEstWorker m := by
    intro m; fin_cases m; exact hx
  have huAll : ∀ m : Fin 1, s₀.updateEstServer m = s₀.updateEstWorker m := by
    intro m; fin_cases m; exact hu
  have hstep_est : ∀ r : ℕ,
      (s (r + 1)).updateEstServer 0 =
        (s r).updateEstServer 0 +
          A_compress (g (s r).model) ((s r).updateEstServer 0) (B_up r 0) t
            (g (s r).model - (s r).updateEstServer 0) := by
    intro r
    have hsync := kimadIter_estimator_sync w A_update A_compress B_down B_up t γ s₀
      hxAll huAll r 0
    change (kimadRound w A_update A_compress (B_down r) (B_up r) t (γ r) r (s r)).updateEstServer
      0 = _
    rw [kimadRound_updateEstServer, hdown r, id_eq, ← hsync.1, add_sub_cancel, hupd r, ← hsync.2]
  have hstep_mod : ∀ r : ℕ,
      (s (r + 1)).model = (s r).model - γ r • (s (r + 1)).updateEstServer 0 := by
    intro r
    change (kimadRound w A_update A_compress (B_down r) (B_up r) t (γ r) r (s r)).model = _
    rw [kimadRound_model, Fin.sum_univ_one, hw, one_smul]
    rfl
  have hs0 : (s 0).updateEstServer 0 = u_init := hu_init
  refine ⟨hs0, ?_, fun k ↦ ⟨hstep_mod k, hstep_est (k + 1)⟩⟩
  rw [hstep_est 0, hs0]

/-- Three-point contraction (3PC) error bound for the single-worker EF21 trajectory induced by
Kimad when the uplink compressor at round $k + 1$ is $\alpha$-contractive
(`Optimization.IsDetContractiveCompressor`) and the gradient field $g$ is $L$-Lipschitz
(`TauCeti.HasLipschitzGrad`). -/
theorem kimadIter_single_worker_ef21_three_point_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : Fin 1 → ℝ) (hw : w 0 = 1)
    (A_update : Fin 1 → ℕ → H → H) (f : H → ℝ) (g : H → H) {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hupd : ∀ (k : ℕ) (x : H), A_update 0 k x = g x)
    (A_compress : H → H → ℝ → ℝ → H → H)
    (B_down : ℕ → ℝ) (B_up : ℕ → Fin 1 → ℝ) (t : ℝ) (γ : ℕ → ℝ)
    (s₀ : KimadState 1 H) (u_init : H)
    (hx : s₀.modelEstServer = s₀.modelEstWorker 0)
    (hu : s₀.updateEstServer 0 = s₀.updateEstWorker 0)
    (hu_init : s₀.updateEstServer 0 = u_init)
    (hdown : ∀ (k : ℕ) (x xHat : H), A_compress x xHat (B_down k) t = id)
    (k : ℕ) {α ζ : ℝ} (hα : α ≤ 1) (hζ : 0 < ζ)
    (hcontr :
      let s := kimadIter w A_update A_compress B_down B_up t γ s₀
      Optimization.IsDetContractiveCompressor
        (A_compress (g (s (k + 1)).model) ((s (k + 1)).updateEstServer 0) (B_up (k + 1) 0) t)
        α) :
    let s := kimadIter w A_update A_compress B_down B_up t γ s₀
    let θ := 1 - (1 - α) * (1 + ζ)
    let β := (1 - α) * (1 + ζ⁻¹)
    ‖(s (k + 2)).updateEstServer 0 - g (s (k + 1)).model‖ ^ 2 ≤
      (1 - θ) * ‖(s (k + 1)).updateEstServer 0 - g (s k).model‖ ^ 2 +
        β * L ^ 2 * ‖(s (k + 1)).model - (s k).model‖ ^ 2 := by
  dsimp only
  set s := kimadIter w A_update A_compress B_down B_up t γ s₀
  have hef := kimadIter_single_worker_ef21 w hw A_update g hupd A_compress
    B_down B_up t γ s₀ u_init hx hu hu_init hdown
  have hrec := (hef.2.2 k).2
  have h3pc := hcontr.three_point_bound hα hζ
    ((s (k + 1)).updateEstServer 0) (g (s k).model) (g (s (k + 1)).model)
  dsimp only at h3pc
  rw [hrec]
  have hlip : ‖g (s (k + 1)).model - g (s k).model‖ ^ 2 ≤
      L ^ 2 * ‖(s (k + 1)).model - (s k).model‖ ^ 2 := by
    have h1 := hsmooth.lipschitz (s (k + 1)).model (s k).model
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [mul_pow] at h2
  have hβ_nonneg : 0 ≤ (1 - α) * (1 + ζ⁻¹) :=
    mul_nonneg (sub_nonneg.2 hα) (by positivity)
  have hmul : (1 - α) * (1 + ζ⁻¹) * ‖g (s (k + 1)).model - g (s k).model‖ ^ 2 ≤
      (1 - α) * (1 + ζ⁻¹) * L ^ 2 * ‖(s (k + 1)).model - (s k).model‖ ^ 2 := by
    calc
      (1 - α) * (1 + ζ⁻¹) * ‖g (s (k + 1)).model - g (s k).model‖ ^ 2
        ≤ (1 - α) * (1 + ζ⁻¹) * (L ^ 2 * ‖(s (k + 1)).model - (s k).model‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlip hβ_nonneg
      _ = (1 - α) * (1 + ζ⁻¹) * L ^ 2 * ‖(s (k + 1)).model - (s k).model‖ ^ 2 := by ring
  linarith

/-- Non-vacuity benchmark witness on `EuclideanSpace ℝ (Fin 4)` combining the sinusoidal
bandwidth trace $B(\tau) = 300 \sin^2(\tau) + 30 \in [30, 330]$, the symmetric compression budget
for $t = 2$ and $T_{\mathrm{comp}} = 1$, and deterministic `Optimization.topKApply (Fin 4) 2`
compression inside `kimadIter`. -/
theorem kimad_topK_benchmark_witness :
    let B : ℝ → ℝ := fun τ ↦ sinusoidalBandwidth 300 1 30 τ
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![4, 3, 2, 1]
    let s₀ := KimadState.init x₀ 0 (fun _ : Fin 2 ↦ 0)
    (∀ τ : ℝ, B τ ∈ Set.Icc 30 330) ∧
    (∀ τ : ℝ, 15 ≤ compressionBudget (B τ) 2 1) ∧
    (∀ k : ℕ, ∀ m : Fin 2,
      (kimadIter (fun _ ↦ 2⁻¹) (fun _ _ x ↦ x)
        (fun _ _ _ _ ↦ Optimization.topKApply (Fin 4) 2)
        (fun k ↦ B k) (fun k _ ↦ B k) 2 1 s₀ k).modelEstServer =
      (kimadIter (fun _ ↦ 2⁻¹) (fun _ _ x ↦ x)
        (fun _ _ _ _ ↦ Optimization.topKApply (Fin 4) 2)
        (fun k ↦ B k) (fun k _ ↦ B k) 2 1 s₀ k).modelEstWorker m) := by
  dsimp only
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_, fun k m ↦ ?_⟩
  · convert sinusoidalBandwidth_mem_Icc (η := 300) (by norm_num) 1 30 τ using 2
    norm_num
  · have hmem := sinusoidalBandwidth_mem_Icc (η := 300) (by norm_num) 1 30 τ
    have hB : 30 ≤ sinusoidalBandwidth 300 1 30 τ := (Set.mem_Icc.1 hmem).1
    have hmon := compressionBudget_mono_bandwidth hB (by norm_num : (1 : ℝ) ≤ 2)
    have hval : compressionBudget 30 2 1 = 15 := by
      rw [compressionBudget_def]
      norm_num
    linarith
  · exact (kimadIter_estimator_sync (fun _ ↦ 2⁻¹) (fun _ _ x ↦ x)
      (fun _ _ _ _ ↦ Optimization.topKApply (Fin 4) 2)
      (fun k ↦ sinusoidalBandwidth 300 1 30 k)
      (fun k _ ↦ sinusoidalBandwidth 300 1 30 k)
      2 1 (KimadState.init (WithLp.toLp 2 ![4, 3, 2, 1]) 0 (fun _ : Fin 2 ↦ 0))
      (fun _ ↦ rfl) (fun _ ↦ rfl) k m).1

end KimadAlgorithm

end Papers.arxiv_2312_08053

end
