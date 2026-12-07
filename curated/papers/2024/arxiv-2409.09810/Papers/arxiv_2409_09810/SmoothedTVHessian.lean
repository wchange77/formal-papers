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

public import Papers.arxiv_2409_09810.BlockedMALA
public import Papers.arxiv_2409_09810.SmoothedTVCalculus

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Smoothed Total Variation Block Hessians and Higher-Order Derivative Bounds

Hessian blocks of `smoothedTVPotential` and `smoothedPosteriorPotential`, Moore sparsity,
dimension-independent `8 m δ / √ε` off-diagonal block bounds and `32 m δ / √ε` row-sum bounds,
global 3rd/4th Fréchet derivative bounds, and dimension-independent Lipschitz Hessian and 3rd
derivative estimates for single-block conditional potentials.

## Main declarations

* `Papers.«arxiv-2409.09810».hessianBlock`: `(j, k)`-th `m × m` Hessian block of a potential `V`
  on `GridSpace n`.
* `Papers.«arxiv-2409.09810».fderiv_gradient_smoothedTVPotential`,
  `Papers.«arxiv-2409.09810».fderiv_gradient_smoothedPosteriorPotential`: exact Hessian formulas,
  positive semidefiniteness, and global `8 |δ| / √ε` bound on `∇² φ_ε`.
* `Papers.«arxiv-2409.09810».hessianBlock_smoothedTVPotential_eq_zero_of_not_chebyshev_one`,
  `Papers.«arxiv-2409.09810».opNorm_hessianBlock_smoothedTVPotential_offdiag_le`,
  `sum_opNorm_hessianBlock_smoothedTVPotential_offdiag_le` (in `Papers.«arxiv-2409.09810»`):
  Moore sparsity, `8 m δ / √ε` off-diagonal block bound (`\label{eq:phi_Hess_bound}`), and
  `32 m δ / √ε` off-diagonal row-sum bound (`\label{eq:diag_dominant}`).
* `Papers.«arxiv-2409.09810».exists_norm_iteratedFDeriv_three_smoothedPosteriorPotential_le`,
  `Papers.«arxiv-2409.09810».exists_norm_iteratedFDeriv_four_smoothedPosteriorPotential_le`: global
  3rd/4th Fréchet derivative bounds on `smoothedPosteriorPotential`.
* Blockwise 2nd/3rd derivative bounds on `blockPotential`:
  `opNorm_fderiv_gradient_blockPotential_smoothedPosteriorPotential_le`,
  `exists_lipschitz_fderiv_gradient_blockPotential_smoothedPosteriorPotential`, and
  `exists_norm_iteratedFDeriv_three_blockPotential_smoothedPosteriorPotential_le`
  (all in `Papers.«arxiv-2409.09810»`).

## Source correspondence

* `arXiv:2409.09810v2` (`final.tex`), Appendix A.1.1 (`\label{eq:phi_Hess}`–
  `\label{eq:diag_dominant}`, lines 1054–1131): Hessian block formula, positive semidefiniteness,
  Moore sparsity, off-diagonal block bounds, and row-sum control.

## Formalization notes

* Diagonal Moore-neighbor blocks (`j ≠ k` with `¬ AreGridNeighbors j k` and
  `IsWithinChebyshevRadius 1 j k`) share up to `1` active corner pixel, giving total off-diagonal
  overlap `≤ 4m + 4 ≤ 8m` and preserving the `32 m δ / √ε` row-sum bound
  (`\label{eq:diag_dominant}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

private lemma norm_le_of_forall_abs_inner_le_hess {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} {B : ℝ} (hB : 0 ≤ B) (h : ∀ u : E, |⟪u, x⟫_ℝ| ≤ B * ‖u‖) :
    ‖x‖ ≤ B := by
  by_cases hx0 : x = 0
  · simp [hx0, hB]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hself := h x
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hself
    exact le_of_mul_le_mul_right hself hpos

private lemma opNorm_le_of_forall_abs_inner_le_hess {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {T : E →L[ℝ] F}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ u : F, ∀ v : E, |⟪u, T v⟫_ℝ| ≤ B * ‖u‖ * ‖v‖) : ‖T‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦
    norm_le_of_forall_abs_inner_le_hess (mul_nonneg hB (norm_nonneg v)) fun u ↦
      (h u v).trans_eq (by ring)

section HessianAndHigherDerivatives

/-- `(j, k)`-th `m × m` Hessian block `(imageBlock hm j) ∘ (D² V(x)) ∘ (embedImageBlock hm k)`. -/
noncomputable def hessianBlock {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (x : GridSpace n)
    (j k : Fin (n / m) × Fin (n / m)) : GridSpace m →L[ℝ] GridSpace m :=
  (imageBlock hm j).comp ((fderiv ℝ (∇ V) x).comp (embedImageBlock hm k))

/-- Unapplied defining formula for `hessianBlock`. -/
theorem hessianBlock_def {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ) (x : GridSpace n)
    (j k : Fin (n / m) × Fin (n / m)) :
    hessianBlock hm V x j k =
      (imageBlock hm j).comp ((fderiv ℝ (∇ V) x).comp (embedImageBlock hm k)) := by rfl

/-- Evaluation formula for `hessianBlock`. -/
@[simp, grind =] theorem hessianBlock_apply {n m : ℕ} (hm : m ∣ n) (V : GridSpace n → ℝ)
    (x : GridSpace n) (j k : Fin (n / m) × Fin (n / m)) (u : GridSpace m) :
    hessianBlock hm V x j k u = imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k u)) := by
  rfl

/-- Exact `HasFDerivAt` formula for `∇ (smoothedTVPotential δ ε)` (`0 < ε`). -/
theorem hasFDerivAt_gradient_smoothedTVPotential {n : ℕ} (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : GridSpace n) :
    HasFDerivAt (∇ (smoothedTVPotential δ ε))
      (δ • ∑ α : Fin n × Fin n,
        ((pixelDiffCLM α).adjoint.comp (smoothNormHessianCLM ε (pixelDiffVec α x))).comp
          (pixelDiffCLM α)) x := by
  have heq : ∇ (smoothedTVPotential δ ε) = fun z ↦ δ • ∑ α : Fin n × Fin n,
      (pixelDiffCLM α).adjoint (∇ (smoothNormKernel ε) (pixelDiffCLM α z)) := by
    ext z i
    simp [gradient_smoothedTVPotential δ hε z, gradient_smoothNormKernel hε,
      smoothNormKernel_apply, pixelDiffVec_def]
  rw [heq]
  have hterm : ∀ α : Fin n × Fin n,
      HasFDerivAt (fun z ↦ (pixelDiffCLM α).adjoint (∇ (smoothNormKernel ε) (pixelDiffCLM α z)))
        (((pixelDiffCLM α).adjoint.comp (smoothNormHessianCLM ε (pixelDiffVec α x))).comp
          (pixelDiffCLM α)) x := fun α ↦ by
    have hcomp := (hasFDerivAt_gradient_smoothNormKernel hε (pixelDiffCLM α x)).comp x
      (pixelDiffCLM α).hasFDerivAt
    exact ((pixelDiffCLM α).adjoint.hasFDerivAt.comp x hcomp).congr_fderiv
      (by ext v; simp [pixelDiffVec_def])
  exact (HasFDerivAt.fun_sum fun α _ ↦ hterm α).const_smul δ

/-- Exact Hessian formula for `smoothedTVPotential δ ε` (`0 < ε`). -/
theorem fderiv_gradient_smoothedTVPotential {n : ℕ} (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : GridSpace n) :
    fderiv ℝ (∇ (smoothedTVPotential δ ε)) x =
      δ • ∑ α : Fin n × Fin n,
        ((pixelDiffCLM α).adjoint.comp (smoothNormHessianCLM ε (pixelDiffVec α x))).comp
          (pixelDiffCLM α) :=
  (hasFDerivAt_gradient_smoothedTVPotential δ hε x).fderiv

/-- Exact Hessian formula for `smoothedPosteriorPotential lam δ ε A y` (`0 < ε`). -/
theorem fderiv_gradient_smoothedPosteriorPotential {n : ℕ} (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n) :
    fderiv ℝ (∇ (smoothedPosteriorPotential lam δ ε A y)) x =
      lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A) +
        fderiv ℝ (∇ (smoothedTVPotential δ ε)) x := by
  have heq : ∇ (smoothedPosteriorPotential lam δ ε A y) =
      fun z ↦ ∇ (likelihoodPotential lam A y) z + ∇ (smoothedTVPotential δ ε) z :=
    funext (gradient_smoothedPosteriorPotential lam δ hε A y)
  have hd1 := (hasFDerivAt_gradient_likelihoodPotential lam A y x).differentiableAt
  have hd2 := (hasFDerivAt_gradient_smoothedTVPotential δ hε x).differentiableAt
  rw [heq, fderiv_fun_add hd1 hd2, fderiv_gradient_likelihoodPotential]

/-- Positive semidefiniteness of `fderiv ℝ (∇ (smoothedTVPotential δ ε)) x` for `0 ≤ δ`, `0 < ε`.
-/
theorem inner_fderiv_gradient_smoothedTVPotential_nonneg {n : ℕ} {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hε : 0 < ε) (x v : GridSpace n) :
    0 ≤ ⟪v, fderiv ℝ (∇ (smoothedTVPotential δ ε)) x v⟫_ℝ := by
  rw [fderiv_gradient_smoothedTVPotential δ hε x, smul_apply, sum_apply, inner_smul_right,
    inner_sum]
  refine mul_nonneg hδ (Finset.sum_nonneg fun α _ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ← pixelDiffVec_def]
  exact inner_smoothNormHessianCLM_nonneg hε (pixelDiffVec α x) (pixelDiffVec α v)

/-- Positive semidefiniteness of diagonal blocks `hessianBlock hm (smoothedTVPotential δ ε) x j j`
for `0 ≤ δ`, `0 < ε`. -/
theorem inner_hessianBlock_smoothedTVPotential_diag_nonneg {n m : ℕ} (hm : m ∣ n) {δ ε : ℝ}
    (hδ : 0 ≤ δ) (hε : 0 < ε) (x : GridSpace n) (j : Fin (n / m) × Fin (n / m))
    (u : GridSpace m) :
    0 ≤ ⟪u, hessianBlock hm (smoothedTVPotential δ ε) x j j u⟫_ℝ := by
  rw [hessianBlock_apply, ← inner_embedImageBlock_left]
  exact inner_fderiv_gradient_smoothedTVPotential_nonneg hδ hε x (embedImageBlock hm j u)

private lemma inner_hessianBlock_smoothedTVPotential_eq {n m : ℕ} (hm : m ∣ n) (δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (x : GridSpace n) (j k : Fin (n / m) × Fin (n / m))
    (u₁ u₂ : GridSpace m) :
    ⟪u₁, hessianBlock hm (smoothedTVPotential δ ε) x j k u₂⟫_ℝ =
      δ * ∑ α ∈ blockActivePixels hm j ∩ blockActivePixels hm k,
        ⟪pixelDiffVec α (embedImageBlock hm j u₁),
          smoothNormHessianCLM ε (pixelDiffVec α x)
            (pixelDiffVec α (embedImageBlock hm k u₂))⟫_ℝ := by
  rw [hessianBlock_apply, fderiv_gradient_smoothedTVPotential δ hε x, smul_apply, sum_apply,
    map_smul, map_sum, inner_smul_right, inner_sum]
  congr 1
  have hsum : ∀ α : Fin n × Fin n,
      ⟪u₁, imageBlock hm j ((pixelDiffCLM α).adjoint
        (smoothNormHessianCLM ε (pixelDiffVec α x)
          (pixelDiffVec α (embedImageBlock hm k u₂))))⟫_ℝ =
      ⟪pixelDiffVec α (embedImageBlock hm j u₁),
        smoothNormHessianCLM ε (pixelDiffVec α x)
          (pixelDiffVec α (embedImageBlock hm k u₂))⟫_ℝ := fun α ↦ by
    rw [← inner_embedImageBlock_left, ContinuousLinearMap.adjoint_inner_right, ← pixelDiffVec_def]
  simp_rw [ContinuousLinearMap.comp_apply, ← pixelDiffVec_def, hsum]
  symm
  refine Finset.sum_subset (Finset.inter_subset_left.trans (Finset.subset_univ _))
    fun α _ hα ↦ ?_
  rw [Finset.mem_inter, not_and_or] at hα
  rcases hα with hnj | hnk
  · rw [pixelDiffVec_def, pixelDiffCLM_embedImageBlock_eq_zero_of_notMem hm hnj u₁, inner_zero_left]
  · rw [pixelDiffVec_def (α := α) (embedImageBlock hm k u₂),
      pixelDiffCLM_embedImageBlock_eq_zero_of_notMem hm hnk u₂, map_zero, inner_zero_right]

/-- Global operator norm bound `‖fderiv ℝ (∇ (smoothedTVPotential δ ε)) x‖ ≤ 8 * |δ| / √ε`
independent of `n` and `m` (`0 < ε`). -/
theorem opNorm_fderiv_gradient_smoothedTVPotential_le {n : ℕ} (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : GridSpace n) :
    ‖fderiv ℝ (∇ (smoothedTVPotential δ ε)) x‖ ≤ 8 * |δ| / Real.sqrt ε := by
  refine opNorm_le_of_forall_abs_inner_le_hess (by positivity) fun u v ↦ ?_
  rw [fderiv_gradient_smoothedTVPotential δ hε x, smul_apply, sum_apply, inner_smul_right,
    inner_sum, abs_mul]
  have hterm : ∀ α : Fin n × Fin n,
      |⟪u, ((pixelDiffCLM α).adjoint.comp (smoothNormHessianCLM ε (pixelDiffVec α x))).comp
          (pixelDiffCLM α) v⟫_ℝ| ≤
        (Real.sqrt ε)⁻¹ * (‖pixelDiffVec α u‖ * ‖pixelDiffVec α v‖) := fun α ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ← pixelDiffVec_def]
    have hH := (ContinuousLinearMap.le_opNorm (smoothNormHessianCLM ε (pixelDiffVec α x))
      (pixelDiffVec α v)).trans
      (mul_le_mul_of_nonneg_right (opNorm_smoothNormHessianCLM_le hε _) (norm_nonneg _))
    calc |⟪pixelDiffVec α u, smoothNormHessianCLM ε (pixelDiffVec α x) (pixelDiffVec α v)⟫_ℝ|
        ≤ ‖pixelDiffVec α u‖ *
            ‖smoothNormHessianCLM ε (pixelDiffVec α x) (pixelDiffVec α v)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖pixelDiffVec α u‖ * ((Real.sqrt ε)⁻¹ * ‖pixelDiffVec α v‖) :=
          mul_le_mul_of_nonneg_left hH (norm_nonneg _)
      _ = (Real.sqrt ε)⁻¹ * (‖pixelDiffVec α u‖ * ‖pixelDiffVec α v‖) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun α ↦ ‖pixelDiffVec α u‖) (fun α ↦ ‖pixelDiffVec α v‖)
  have hprod : ∑ α : Fin n × Fin n, ‖pixelDiffVec α u‖ * ‖pixelDiffVec α v‖ ≤
      8 * ‖u‖ * ‖v‖ := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp ?_
    calc (∑ α : Fin n × Fin n, ‖pixelDiffVec α u‖ * ‖pixelDiffVec α v‖) ^ 2
        ≤ (∑ α, ‖pixelDiffVec α u‖ ^ 2) * (∑ α, ‖pixelDiffVec α v‖ ^ 2) := hcs
      _ ≤ (8 * ‖u‖ ^ 2) * (8 * ‖v‖ ^ 2) :=
          mul_le_mul (sum_norm_pixelDiffVec_sq_le u) (sum_norm_pixelDiffVec_sq_le v)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (8 * ‖u‖ * ‖v‖) ^ 2 := by ring
  calc |δ| * |∑ α : Fin n × Fin n, _|
      ≤ |δ| * ∑ α : Fin n × Fin n,
          (Real.sqrt ε)⁻¹ * (‖pixelDiffVec α u‖ * ‖pixelDiffVec α v‖) :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ hterm α))
          (abs_nonneg δ)
    _ = |δ| * (Real.sqrt ε)⁻¹ * ∑ α : Fin n × Fin n, ‖pixelDiffVec α u‖ * ‖pixelDiffVec α v‖ := by
        rw [← Finset.mul_sum, mul_assoc]
    _ ≤ |δ| * (Real.sqrt ε)⁻¹ * (8 * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (8 * |δ| / Real.sqrt ε) * ‖u‖ * ‖v‖ := by rw [div_eq_mul_inv]; ring

/-- Uniform operator norm bound `‖hessianBlock hm (smoothedTVPotential δ ε) x j k‖ ≤ 8 * |δ| / √ε`
(`0 < ε`). -/
theorem opNorm_hessianBlock_smoothedTVPotential_le {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (x : GridSpace n) (j k : Fin (n / m) × Fin (n / m)) :
    ‖hessianBlock hm (smoothedTVPotential δ ε) x j k‖ ≤ 8 * |δ| / Real.sqrt ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  calc ‖hessianBlock hm (smoothedTVPotential δ ε) x j k u‖
      ≤ ‖fderiv ℝ (∇ (smoothedTVPotential δ ε)) x (embedImageBlock hm k u)‖ :=
        norm_imageBlock_le hm j _
    _ ≤ ‖fderiv ℝ (∇ (smoothedTVPotential δ ε)) x‖ * ‖embedImageBlock hm k u‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (8 * |δ| / Real.sqrt ε) * ‖u‖ := by
        rw [norm_embedImageBlock]
        exact mul_le_mul_of_nonneg_right (opNorm_fderiv_gradient_smoothedTVPotential_le δ hε x)
          (norm_nonneg u)

/-- Moore sparsity of TV Hessian blocks: if `¬ IsWithinChebyshevRadius 1 j k`, then
`hessianBlock hm (smoothedTVPotential δ ε) x j k = 0` (`0 < ε`). -/
theorem hessianBlock_smoothedTVPotential_eq_zero_of_not_chebyshev_one {n m : ℕ} (hm : m ∣ n)
    (δ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : GridSpace n) {j k : Fin (n / m) × Fin (n / m)}
    (hnot : ¬ IsWithinChebyshevRadius 1 j k) :
    hessianBlock hm (smoothedTVPotential δ ε) x j k = 0 := by
  ext u₁ i
  have hzero := inner_hessianBlock_smoothedTVPotential_eq hm δ hε x j k
    (EuclideanSpace.single i 1) u₁
  rw [blockActivePixels_inter_eq_empty_of_not_chebyshev_one hm hnot, Finset.sum_empty,
    mul_zero] at hzero
  have hcoord : ⟪EuclideanSpace.single i (1 : ℝ),
      hessianBlock hm (smoothedTVPotential δ ε) x j k u₁⟫_ℝ =
      (hessianBlock hm (smoothedTVPotential δ ε) x j k u₁).ofLp i := by
    simp [EuclideanSpace.inner_single_left]
  simp only [zero_apply, PiLp.zero_apply, ← hcoord, ← hzero]

/-- Active-overlap operator norm bound for TV Hessian blocks:
`‖hessianBlock hm (smoothedTVPotential δ ε) x j k‖ ≤
  4 * (blockActivePixels hm j ∩ blockActivePixels hm k).card * |δ| / Real.sqrt ε`. -/
theorem opNorm_hessianBlock_smoothedTVPotential_le_card {n m : ℕ} (hm : m ∣ n) (δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (x : GridSpace n) (j k : Fin (n / m) × Fin (n / m)) :
    ‖hessianBlock hm (smoothedTVPotential δ ε) x j k‖ ≤
      4 * ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) * |δ| / Real.sqrt ε := by
  refine opNorm_le_of_forall_abs_inner_le_hess (by positivity) fun u₁ u₂ ↦ ?_
  rw [inner_hessianBlock_smoothedTVPotential_eq hm δ hε x j k u₁ u₂, abs_mul]
  have hterm : ∀ α ∈ blockActivePixels hm j ∩ blockActivePixels hm k,
      |⟪pixelDiffVec α (embedImageBlock hm j u₁),
          smoothNormHessianCLM ε (pixelDiffVec α x)
            (pixelDiffVec α (embedImageBlock hm k u₂))⟫_ℝ| ≤
        4 * (Real.sqrt ε)⁻¹ * ‖u₁‖ * ‖u₂‖ := fun α _ ↦ by
    have h1 : ‖pixelDiffVec α (embedImageBlock hm j u₁)‖ ≤ 2 * ‖u₁‖ := by
      simpa [norm_embedImageBlock] using norm_pixelDiffVec_le α (embedImageBlock hm j u₁)
    have h2 : ‖pixelDiffVec α (embedImageBlock hm k u₂)‖ ≤ 2 * ‖u₂‖ := by
      simpa [norm_embedImageBlock] using norm_pixelDiffVec_le α (embedImageBlock hm k u₂)
    have hH := (ContinuousLinearMap.le_opNorm (smoothNormHessianCLM ε (pixelDiffVec α x))
      (pixelDiffVec α (embedImageBlock hm k u₂))).trans
      (mul_le_mul_of_nonneg_right (opNorm_smoothNormHessianCLM_le hε _) (norm_nonneg _))
    calc |⟪pixelDiffVec α (embedImageBlock hm j u₁), _⟫_ℝ|
        ≤ ‖pixelDiffVec α (embedImageBlock hm j u₁)‖ * ‖_‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * ‖u₁‖) * ((Real.sqrt ε)⁻¹ * (2 * ‖u₂‖)) :=
          mul_le_mul h1 (hH.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = 4 * (Real.sqrt ε)⁻¹ * ‖u₁‖ * ‖u₂‖ := by ring
  calc |δ| * |∑ α ∈ blockActivePixels hm j ∩ blockActivePixels hm k, _|
      ≤ |δ| * ∑ _α ∈ blockActivePixels hm j ∩ blockActivePixels hm k,
          4 * (Real.sqrt ε)⁻¹ * ‖u₁‖ * ‖u₂‖ :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (abs_nonneg δ)
    _ = (4 * ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) * |δ| /
          Real.sqrt ε) * ‖u₁‖ * ‖u₂‖ := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring

/-- Off-diagonal Hessian block bound (`\label{eq:phi_Hess_bound}`): for `j ≠ k`, `0 < m`, `0 ≤ δ`,
`0 < ε`, `‖hessianBlock hm (smoothedTVPotential δ ε) x j k‖ ≤ 8 * (m : ℝ) * δ / Real.sqrt ε`. -/
theorem opNorm_hessianBlock_smoothedTVPotential_offdiag_le {n m : ℕ} (hm : m ∣ n)
    (_hm_pos : 0 < m) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (x : GridSpace n)
    {j k : Fin (n / m) × Fin (n / m)} (hjk : j ≠ k) :
    ‖hessianBlock hm (smoothedTVPotential δ ε) x j k‖ ≤ 8 * (m : ℝ) * δ / Real.sqrt ε := by
  have hcard : ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) ≤ 2 * m := by
    by_cases hadj : AreGridNeighbors j k
    · exact_mod_cast (card_blockActivePixels_inter_le_of_areGridNeighbors hm hadj).trans (by omega)
    · exact_mod_cast
        (card_blockActivePixels_inter_le_one_of_not_areGridNeighbors hm hjk hadj).trans (by omega)
  calc ‖hessianBlock hm (smoothedTVPotential δ ε) x j k‖
      ≤ 4 * ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) * |δ| / Real.sqrt ε :=
        opNorm_hessianBlock_smoothedTVPotential_le_card hm δ hε x j k
    _ ≤ 4 * (2 * (m : ℝ)) * δ / Real.sqrt ε := by rw [abs_of_nonneg hδ]; gcongr
    _ = 8 * (m : ℝ) * δ / Real.sqrt ε := by ring

/-- Off-diagonal Hessian row sum bound (`\label{eq:diag_dominant}`): for `0 < m`, `0 ≤ δ`,
`0 < ε`, `∑ k ∈ Finset.univ.erase j, ‖hessianBlock hm (smoothedTVPotential δ ε) x j k‖ ≤
  32 * (m : ℝ) * δ / Real.sqrt ε`. -/
theorem sum_opNorm_hessianBlock_smoothedTVPotential_offdiag_le {n m : ℕ} (hm : m ∣ n)
    (hm_pos : 0 < m) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (x : GridSpace n)
    (j : Fin (n / m) × Fin (n / m)) :
    ∑ k ∈ Finset.univ.erase j, ‖hessianBlock hm (smoothedTVPotential δ ε) x j k‖ ≤
      32 * (m : ℝ) * δ / Real.sqrt ε := by
  calc ∑ k ∈ Finset.univ.erase j, ‖hessianBlock hm (smoothedTVPotential δ ε) x j k‖
      ≤ ∑ k ∈ Finset.univ.erase j,
          4 * ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) * |δ| / Real.sqrt ε :=
        Finset.sum_le_sum fun k _ ↦ opNorm_hessianBlock_smoothedTVPotential_le_card hm δ hε x j k
    _ = (4 * δ / Real.sqrt ε) *
          ∑ k ∈ Finset.univ.erase j,
            ((blockActivePixels hm j ∩ blockActivePixels hm k).card : ℝ) := by
        simp_rw [abs_of_nonneg hδ, div_eq_mul_inv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (4 * δ / Real.sqrt ε) * (8 * (m : ℝ)) := by
        gcongr
        exact_mod_cast sum_card_blockActivePixels_inter_le hm hm_pos j
    _ = 32 * (m : ℝ) * δ / Real.sqrt ε := by ring

private lemma norm_iteratedFDeriv_smoothedTVPotential_le_of_finset {n : ℕ} (δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) {k : ℕ} {S : Finset (Fin n × Fin n)} {B : ℝ} (hB : 0 ≤ B)
    (hkernel : ∀ w : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ k (smoothNormKernel ε) w‖ ≤ B)
    (x : GridSpace n) :
    ‖iteratedFDeriv ℝ k (fun z : GridSpace n ↦
        δ • ∑ α ∈ S, smoothNormKernel ε (pixelDiffCLM α z)) x‖ ≤
      |δ| * (S.card : ℝ) * B * 2 ^ k := by
  have hterm_cd : ∀ α ∈ S, ContDiff ℝ k
      (fun z : GridSpace n ↦ smoothNormKernel ε (pixelDiffCLM α z)) := fun α _ ↦
    ((contDiff_smoothNormKernel hε).of_le (by exact_mod_cast le_top)).comp (pixelDiffCLM α).contDiff
  rw [iteratedFDeriv_const_smul_apply' (ContDiff.sum hterm_cd).contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun α hα ↦ (hterm_cd α hα).contDiffAt), norm_smul,
    Real.norm_eq_abs]
  have hle_sum : ‖∑ α ∈ S, iteratedFDeriv ℝ k
        (fun z ↦ smoothNormKernel ε (pixelDiffCLM α z)) x‖ ≤
      (S.card : ℝ) * (B * 2 ^ k) := by
    calc ‖∑ α ∈ S, iteratedFDeriv ℝ k (fun z ↦ smoothNormKernel ε (pixelDiffCLM α z)) x‖
        ≤ ∑ α ∈ S, ‖iteratedFDeriv ℝ k (fun z ↦ smoothNormKernel ε (pixelDiffCLM α z)) x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _α ∈ S, B * 2 ^ k := Finset.sum_le_sum fun α _ ↦
          ((pixelDiffCLM α).norm_iteratedFDeriv_comp_right_le
            ((contDiff_smoothNormKernel hε).of_le (by exact_mod_cast le_top)) x le_rfl).trans
            (mul_le_mul (hkernel _)
              (pow_le_pow_left₀ (norm_nonneg _) (opNorm_pixelDiffCLM_le_two α) k)
              (by positivity) hB)
      _ = (S.card : ℝ) * (B * 2 ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
  calc |δ| * ‖∑ α ∈ S, _‖ ≤ |δ| * ((S.card : ℝ) * (B * 2 ^ k)) :=
        mul_le_mul_of_nonneg_left hle_sum (abs_nonneg δ)
    _ = |δ| * (S.card : ℝ) * B * 2 ^ k := by ring

private lemma norm_iteratedFDeriv_smoothedPosteriorPotential_le_of_kernel {n : ℕ} (lam δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n)
    {k : ℕ} (hk : k = 3 ∨ k = 4) {B : ℝ} (hB : 0 ≤ B)
    (hkernel : ∀ w : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ k (smoothNormKernel ε) w‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (smoothedPosteriorPotential lam δ ε A y) x‖ ≤
      |δ| * (n ^ 2 : ℝ) * B * 2 ^ k := by
  have hcd1 : ContDiffAt ℝ k (likelihoodPotential lam A y) x :=
    ((contDiff_likelihoodPotential lam A y).of_le (by exact_mod_cast le_top)).contDiffAt
  have hcd2 : ContDiffAt ℝ k (smoothedTVPotential δ ε) x :=
    ((contDiff_smoothedTVPotential δ hε).of_le (by exact_mod_cast le_top)).contDiffAt
  have hsum_fn : smoothedPosteriorPotential lam δ ε A y =
      likelihoodPotential lam A y + smoothedTVPotential δ ε :=
    funext (smoothedPosteriorPotential_apply lam δ ε A y)
  have hvanish : iteratedFDeriv ℝ k (likelihoodPotential lam A y) x = 0 := by
    rcases hk with rfl | rfl
    · exact iteratedFDeriv_three_likelihoodPotential lam A y x
    · exact iteratedFDeriv_four_likelihoodPotential lam A y x
  rw [hsum_fn, iteratedFDeriv_add_apply hcd1 hcd2, hvanish, zero_add]
  have htv_eq : (smoothedTVPotential δ ε : GridSpace n → ℝ) =
      fun z ↦ δ • ∑ α ∈ (Finset.univ : Finset (Fin n × Fin n)),
        smoothNormKernel ε (pixelDiffCLM α z) := by
    ext z; rw [smoothedTVPotential_def]; simp only [smul_eq_mul, smoothNormKernel_apply,
      pixelDiffVec_def]
  rw [htv_eq]
  have hcard : ((Finset.univ : Finset (Fin n × Fin n)).card : ℝ) = n ^ 2 := by simp [sq]
  simpa only [hcard] using
    norm_iteratedFDeriv_smoothedTVPotential_le_of_finset (S := Finset.univ) δ hε hB hkernel x

/-- Global 3rd Fréchet derivative bound for `smoothedPosteriorPotential lam δ ε A y` (`0 < ε`). -/
theorem exists_norm_iteratedFDeriv_three_smoothedPosteriorPotential_le {n : ℕ} (lam δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    ∃ B₃ ≥ 0, ∀ x : GridSpace n,
      ‖iteratedFDeriv ℝ 3 (smoothedPosteriorPotential lam δ ε A y) x‖ ≤ B₃ := by
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_iteratedFDeriv_three_smoothNormKernel_le
  exact ⟨|δ| * (n ^ 2 : ℝ) * (C₃ / ε) * 2 ^ 3, by positivity, fun x ↦
    norm_iteratedFDeriv_smoothedPosteriorPotential_le_of_kernel lam δ hε A y x (Or.inl rfl)
      (div_nonneg hC₃ hε.le) (h3 hε)⟩

/-- Global 4th Fréchet derivative bound for `smoothedPosteriorPotential lam δ ε A y` (`0 < ε`). -/
theorem exists_norm_iteratedFDeriv_four_smoothedPosteriorPotential_le {n : ℕ} (lam δ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y : GridSpace n) :
    ∃ B₄ ≥ 0, ∀ x : GridSpace n,
      ‖iteratedFDeriv ℝ 4 (smoothedPosteriorPotential lam δ ε A y) x‖ ≤ B₄ := by
  obtain ⟨C₄, hC₄, h4⟩ := exists_norm_iteratedFDeriv_four_smoothNormKernel_le
  exact ⟨|δ| * (n ^ 2 : ℝ) * (C₄ / (ε * Real.sqrt ε)) * 2 ^ 4, by positivity, fun x ↦
    norm_iteratedFDeriv_smoothedPosteriorPotential_le_of_kernel lam δ hε A y x (Or.inr rfl)
      (div_nonneg hC₄ (by positivity)) (h4 hε)⟩

private lemma updateImageBlock_eq_const_add {n m : ℕ} (hm : m ∣ n)
    (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) :
    updateImageBlock hm i x =
      fun z ↦ (x - embedImageBlock hm i (imageBlock hm i x)) + embedImageBlock hm i z := by
  ext z p; rw [updateImageBlock_def]; simp [map_sub]; ring

/-- Smoothness `ContDiff ℝ ⊤` of `blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x`
for `0 < ε`. -/
theorem contDiff_blockPotential_smoothedPosteriorPotential {n m : ℕ} (hm : m ∣ n)
    (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y x : GridSpace n) (i : Fin (n / m) × Fin (n / m)) :
    ContDiff ℝ ⊤ (blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x) := by
  have heq : blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x =
      fun w ↦ smoothedPosteriorPotential lam δ ε A y (updateImageBlock hm i x w) :=
    funext (blockPotential_apply hm _ i x)
  rw [heq, updateImageBlock_eq_const_add hm i x]
  exact (contDiff_smoothedPosteriorPotential lam δ hε A y).comp
    (contDiff_const.add (embedImageBlock hm i).contDiff)

/-- Exact Hessian formula for `blockPotential hm V i x` at `w`:
`fderiv ℝ (∇ (blockPotential hm V i x)) w = hessianBlock hm V (updateImageBlock hm i x w) i i`
whenever `V` is `C²`. -/
theorem fderiv_gradient_blockPotential {n m : ℕ} (hm : m ∣ n) {V : GridSpace n → ℝ}
    (hV_cd : ContDiff ℝ 2 V) (i : Fin (n / m) × Fin (n / m)) (x : GridSpace n) (w : GridSpace m) :
    fderiv ℝ (∇ (blockPotential hm V i x)) w =
      hessianBlock hm V (updateImageBlock hm i x w) i i := by
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable (by simp)
  have hgrad_eq : ∇ (blockPotential hm V i x) =
      fun z ↦ imageBlock hm i (∇ V (updateImageBlock hm i x z)) :=
    funext fun z ↦ gradient_blockPotential hm i x z (hV_diff _)
  have hupd_fderiv : HasFDerivAt (updateImageBlock hm i x) (embedImageBlock hm i) w := by
    rw [updateImageBlock_eq_const_add hm i x]
    simpa using ((embedImageBlock hm i).hasFDerivAt (x := w)).const_add
      (x - embedImageBlock hm i (imageBlock hm i x))
  have hgradV_diff : DifferentiableAt ℝ (∇ V) (updateImageBlock hm i x w) :=
    ((hV_cd.gradient_right (m := (1 : ℕ)) (by decide)).differentiable one_ne_zero) _
  have hinner : HasFDerivAt (fun z ↦ ∇ V (updateImageBlock hm i x z))
      ((fderiv ℝ (∇ V) (updateImageBlock hm i x w)).comp (embedImageBlock hm i)) w :=
    hgradV_diff.hasFDerivAt.comp w hupd_fderiv
  rw [hgrad_eq, hessianBlock_def]
  exact ((imageBlock hm i).hasFDerivAt.comp w hinner).fderiv

/-- Exact diagonal block Hessian formula for `likelihoodPotential lam A y`:
`hessianBlock hm (likelihoodPotential lam A y) x i i =
  lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) i i)`. -/
theorem hessianBlock_likelihoodPotential_same {n m : ℕ} (hm : m ∣ n) (lam : ℝ)
    (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n)
    (i : Fin (n / m) × Fin (n / m)) :
    hessianBlock hm (likelihoodPotential lam A y) x i i =
      lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) i i) := by
  ext u
  rw [hessianBlock_apply, fderiv_gradient_likelihoodPotential, smul_apply, map_smul,
    imageBlock_toEuclideanCLM_eq_sum hm,
    Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [imageBlock_embedImageBlock_of_ne hm hji, map_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    imageBlock_embedImageBlock_same]
  rfl

/-- Dimension-independent 2nd derivative bound on
`blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x`:
`‖fderiv ℝ (∇ (blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x)) w‖ ≤
  |lam| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) i i)‖ + 8 * |δ| / √ε`. -/
theorem opNorm_fderiv_gradient_blockPotential_smoothedPosteriorPotential_le {n m : ℕ} (hm : m ∣ n)
    (lam δ : ℝ) {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)
    (y x : GridSpace n) (i : Fin (n / m) × Fin (n / m)) (w : GridSpace m) :
    ‖fderiv ℝ (∇ (blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x)) w‖ ≤
      |lam| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) i i)‖ +
        8 * |δ| / Real.sqrt ε := by
  have hcd : ContDiff ℝ 2 (smoothedPosteriorPotential lam δ ε A y) :=
    (contDiff_smoothedPosteriorPotential lam δ hε A y).of_le (by exact_mod_cast le_top)
  rw [fderiv_gradient_blockPotential hm hcd i x w, hessianBlock_def,
    fderiv_gradient_smoothedPosteriorPotential lam δ hε A y _,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have hlike_eq : (imageBlock hm i).comp
      ((lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)).comp (embedImageBlock hm i)) =
      lam • Matrix.toEuclideanCLM (𝕜 := ℝ) (matrixBlock hm (Aᵀ * A) i i) := by
    rw [← fderiv_gradient_likelihoodPotential lam A y (updateImageBlock hm i x w),
      ← hessianBlock_def, hessianBlock_likelihoodPotential_same]
  rw [hlike_eq, ← hessianBlock_def]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
  · exact opNorm_hessianBlock_smoothedTVPotential_le hm δ hε _ i i

/-- Dimension-independent Lipschitz bound across ambient `z₁, z₂ : GridSpace n` on block `(j, k)`
of the smoothed posterior Hessian:
`‖hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) z₁ j k -
  hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) z₂ j k‖ ≤
  (4 * C₃ * |δ| / ε) * ∑ α ∈ blockActivePixels hm j ∩ blockActivePixels hm k,
    ‖pixelDiffVec α (z₁ - z₂)‖`. -/
theorem exists_norm_hessianBlock_smoothedPosteriorPotential_sub_le {n m : ℕ} (hm : m ∣ n) :
    ∃ C₃ ≥ 0, ∀ (lam δ : ℝ) {ε : ℝ}, 0 < ε →
      ∀ (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y z₁ z₂ : GridSpace n)
        (j k : Fin (n / m) × Fin (n / m)),
      ‖hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) z₁ j k -
        hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) z₂ j k‖ ≤
        (4 * C₃ * |δ| / ε) *
          ∑ α ∈ blockActivePixels hm j ∩ blockActivePixels hm k, ‖pixelDiffVec α (z₁ - z₂)‖ := by
  obtain ⟨C₃, hC₃, hLip⟩ := exists_lipschitz_smoothNormHessianCLM
  refine ⟨C₃, hC₃, fun lam δ {ε} hε A y z₁ z₂ j k ↦ ?_⟩
  have hdiff_eq :
      hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) z₁ j k -
        hessianBlock hm (smoothedPosteriorPotential lam δ ε A y) z₂ j k =
      hessianBlock hm (smoothedTVPotential δ ε) z₁ j k -
        hessianBlock hm (smoothedTVPotential δ ε) z₂ j k := by
    ext u
    simp only [sub_apply, hessianBlock_apply,
      fderiv_gradient_smoothedPosteriorPotential lam δ hε A y, add_apply, map_add]
    abel
  rw [hdiff_eq]
  refine opNorm_le_of_forall_abs_inner_le_hess (by positivity) fun u₁ u₂ ↦ ?_
  rw [sub_apply, inner_sub_right, inner_hessianBlock_smoothedTVPotential_eq hm δ hε z₁ j k u₁ u₂,
    inner_hessianBlock_smoothedTVPotential_eq hm δ hε z₂ j k u₁ u₂,
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  have hterm : ∀ α ∈ blockActivePixels hm j ∩ blockActivePixels hm k,
      |⟪pixelDiffVec α (embedImageBlock hm j u₁),
          smoothNormHessianCLM ε (pixelDiffVec α z₁)
            (pixelDiffVec α (embedImageBlock hm k u₂))⟫_ℝ -
        ⟪pixelDiffVec α (embedImageBlock hm j u₁),
          smoothNormHessianCLM ε (pixelDiffVec α z₂)
            (pixelDiffVec α (embedImageBlock hm k u₂))⟫_ℝ| ≤
        4 * (C₃ / ε) * ‖pixelDiffVec α (z₁ - z₂)‖ * ‖u₁‖ * ‖u₂‖ := fun α _ ↦ by
    rw [← inner_sub_right, ← sub_apply]
    have h1 : ‖pixelDiffVec α (embedImageBlock hm j u₁)‖ ≤ 2 * ‖u₁‖ := by
      simpa [norm_embedImageBlock] using norm_pixelDiffVec_le α (embedImageBlock hm j u₁)
    have h2 : ‖pixelDiffVec α (embedImageBlock hm k u₂)‖ ≤ 2 * ‖u₂‖ := by
      simpa [norm_embedImageBlock] using norm_pixelDiffVec_le α (embedImageBlock hm k u₂)
    have hH : ‖(smoothNormHessianCLM ε (pixelDiffVec α z₁) -
          smoothNormHessianCLM ε (pixelDiffVec α z₂))
          (pixelDiffVec α (embedImageBlock hm k u₂))‖ ≤
        (C₃ / ε) * ‖pixelDiffVec α (z₁ - z₂)‖ * (2 * ‖u₂‖) := by
      calc ‖(smoothNormHessianCLM ε (pixelDiffVec α z₁) -
              smoothNormHessianCLM ε (pixelDiffVec α z₂))
              (pixelDiffVec α (embedImageBlock hm k u₂))‖
          ≤ ‖smoothNormHessianCLM ε (pixelDiffVec α z₁) -
                smoothNormHessianCLM ε (pixelDiffVec α z₂)‖ *
              ‖pixelDiffVec α (embedImageBlock hm k u₂)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((C₃ / ε) * ‖pixelDiffVec α z₁ - pixelDiffVec α z₂‖) * (2 * ‖u₂‖) :=
            mul_le_mul (hLip hε _ _) h2 (norm_nonneg _) (by positivity)
        _ = (C₃ / ε) * ‖pixelDiffVec α (z₁ - z₂)‖ * (2 * ‖u₂‖) := by
            rw [pixelDiffVec_def, pixelDiffVec_def, pixelDiffVec_def, map_sub]
    calc |⟪pixelDiffVec α (embedImageBlock hm j u₁), _⟫_ℝ|
        ≤ ‖pixelDiffVec α (embedImageBlock hm j u₁)‖ * ‖_‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * ‖u₁‖) * ((C₃ / ε) * ‖pixelDiffVec α (z₁ - z₂)‖ * (2 * ‖u₂‖)) :=
          mul_le_mul h1 hH (norm_nonneg _) (by positivity)
      _ = 4 * (C₃ / ε) * ‖pixelDiffVec α (z₁ - z₂)‖ * ‖u₁‖ * ‖u₂‖ := by ring
  calc |δ| * |∑ α ∈ blockActivePixels hm j ∩ blockActivePixels hm k, _|
      ≤ |δ| * ∑ α ∈ blockActivePixels hm j ∩ blockActivePixels hm k,
          (4 * (C₃ / ε) * ‖pixelDiffVec α (z₁ - z₂)‖ * ‖u₁‖ * ‖u₂‖) :=
        mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)) (abs_nonneg δ)
    _ = ((4 * C₃ * |δ| / ε) *
          ∑ α ∈ blockActivePixels hm j ∩ blockActivePixels hm k,
            ‖pixelDiffVec α (z₁ - z₂)‖) * ‖u₁‖ * ‖u₂‖ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, div_eq_mul_inv]; ring

/-- Dimension-independent Lipschitz Hessian bound for
`blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x` in `w₁, w₂ : GridSpace m`, with
constant `L₃_block = 8 * C₃ * |δ| * (m + 2 : ℝ) ^ 2 / ε` independent of `n`, `b`, `A`, `y`,
`x`. -/
theorem exists_lipschitz_fderiv_gradient_blockPotential_smoothedPosteriorPotential {n m : ℕ}
    (hm : m ∣ n) :
    ∃ C₃ ≥ 0, ∀ (lam δ : ℝ) {ε : ℝ}, 0 < ε →
      ∀ (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n)
        (i : Fin (n / m) × Fin (n / m)) (w₁ w₂ : GridSpace m),
      ‖fderiv ℝ (∇ (blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x)) w₁ -
        fderiv ℝ (∇ (blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x)) w₂‖ ≤
        (8 * C₃ * |δ| * (m + 2 : ℝ) ^ 2 / ε) * ‖w₁ - w₂‖ := by
  obtain ⟨C₃, hC₃, hblk⟩ := exists_norm_hessianBlock_smoothedPosteriorPotential_sub_le hm
  refine ⟨C₃, hC₃, fun lam δ {ε} hε A y x i w₁ w₂ ↦ ?_⟩
  have hcd : ContDiff ℝ 2 (smoothedPosteriorPotential lam δ ε A y) :=
    (contDiff_smoothedPosteriorPotential lam δ hε A y).of_le (by exact_mod_cast le_top)
  rw [fderiv_gradient_blockPotential hm hcd i x w₁, fderiv_gradient_blockPotential hm hcd i x w₂]
  have hle := hblk lam δ hε A y (updateImageBlock hm i x w₁) (updateImageBlock hm i x w₂) i i
  rw [Finset.inter_self] at hle
  have hpw : ∀ α ∈ blockActivePixels hm i,
      ‖pixelDiffVec α (updateImageBlock hm i x w₁ - updateImageBlock hm i x w₂)‖ ≤
        2 * ‖w₁ - w₂‖ := fun α _ ↦ by
    rw [updateImageBlock_sub_updateImageBlock]
    calc ‖pixelDiffVec α (embedImageBlock hm i (w₁ - w₂))‖
        ≤ 2 * ‖embedImageBlock hm i (w₁ - w₂)‖ := norm_pixelDiffVec_le α _
      _ = 2 * ‖w₁ - w₂‖ := by rw [norm_embedImageBlock]
  have hcard : ((blockActivePixels hm i).card : ℝ) ≤ (m + 2 : ℝ) ^ 2 := by
    exact_mod_cast (card_blockActivePixels_le hm i).trans_eq (by ring)
  have hsum : ∑ α ∈ blockActivePixels hm i,
      ‖pixelDiffVec α (updateImageBlock hm i x w₁ - updateImageBlock hm i x w₂)‖ ≤
      2 * (m + 2 : ℝ) ^ 2 * ‖w₁ - w₂‖ := by
    calc ∑ α ∈ blockActivePixels hm i,
          ‖pixelDiffVec α (updateImageBlock hm i x w₁ - updateImageBlock hm i x w₂)‖
        ≤ ∑ _α ∈ blockActivePixels hm i, 2 * ‖w₁ - w₂‖ := Finset.sum_le_sum hpw
      _ = ((blockActivePixels hm i).card : ℝ) * (2 * ‖w₁ - w₂‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m + 2 : ℝ) ^ 2 * (2 * ‖w₁ - w₂‖) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (m + 2 : ℝ) ^ 2 * ‖w₁ - w₂‖ := by ring
  calc ‖hessianBlock hm (smoothedPosteriorPotential lam δ ε A y)
          (updateImageBlock hm i x w₁) i i -
        hessianBlock hm (smoothedPosteriorPotential lam δ ε A y)
          (updateImageBlock hm i x w₂) i i‖
      ≤ (4 * C₃ * |δ| / ε) * ∑ α ∈ blockActivePixels hm i,
          ‖pixelDiffVec α (updateImageBlock hm i x w₁ - updateImageBlock hm i x w₂)‖ := hle
    _ ≤ (4 * C₃ * |δ| / ε) * (2 * (m + 2 : ℝ) ^ 2 * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (8 * C₃ * |δ| * (m + 2 : ℝ) ^ 2 / ε) * ‖w₁ - w₂‖ := by ring

/-- Dimension-independent 3rd Fréchet derivative bound on
`blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x`:
`‖iteratedFDeriv ℝ 3 (blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x) w‖ ≤
  8 * C₃ * |δ| * (m + 2 : ℝ) ^ 2 / ε`. -/
theorem exists_norm_iteratedFDeriv_three_blockPotential_smoothedPosteriorPotential_le {n m : ℕ}
    (hm : m ∣ n) :
    ∃ C₃ ≥ 0, ∀ (lam δ : ℝ) {ε : ℝ}, 0 < ε →
      ∀ (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (y x : GridSpace n)
        (i : Fin (n / m) × Fin (n / m)) (w : GridSpace m),
      ‖iteratedFDeriv ℝ 3 (blockPotential hm (smoothedPosteriorPotential lam δ ε A y) i x) w‖ ≤
        8 * C₃ * |δ| * (m + 2 : ℝ) ^ 2 / ε := by
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_iteratedFDeriv_three_smoothNormKernel_le
  refine ⟨C₃, hC₃, fun lam δ {ε} hε A y x i w ↦ ?_⟩
  let V := smoothedPosteriorPotential lam δ ε A y
  let upd := updateImageBlock hm i x
  let c₀ := x - embedImageBlock hm i (imageBlock hm i x)
  have hupd_eq : upd = fun z ↦ c₀ + embedImageBlock hm i z :=
    updateImageBlock_eq_const_add hm i x
  have hupd_cd : ContDiff ℝ 3 upd := by
    rw [hupd_eq]; exact contDiff_const.add (embedImageBlock hm i).contDiff
  have hlike_vanish : iteratedFDeriv ℝ 3
      (fun z ↦ likelihoodPotential lam A y (upd z)) w = 0 := by
    have heq_f : (fun z ↦ likelihoodPotential lam A y (upd z)) =
        (fun z ↦ likelihoodPotential lam A y (c₀ + z)) ∘ embedImageBlock hm i := by
      ext z; simp [hupd_eq]
    have hshift_cd : ContDiff ℝ 3 (fun z ↦ likelihoodPotential lam A y (c₀ + z)) :=
      ((contDiff_likelihoodPotential lam A y).of_le (by exact_mod_cast le_top)).comp
        (contDiff_const.add contDiff_id)
    rw [heq_f, (embedImageBlock hm i).iteratedFDeriv_comp_right hshift_cd w le_rfl,
      iteratedFDeriv_comp_add_left 3 c₀ (embedImageBlock hm i w),
      iteratedFDeriv_three_likelihoodPotential]
    ext m; simp
  have hsplit : (blockPotential hm V i x : GridSpace m → ℝ) =
      (fun z ↦ likelihoodPotential lam A y (upd z)) +
        fun z ↦ smoothedTVPotential δ ε (upd z) := by
    ext z; simp [V, upd, blockPotential_apply, smoothedPosteriorPotential_apply]
  have hcd_like : ContDiffAt ℝ 3 (fun z ↦ likelihoodPotential lam A y (upd z)) w :=
    (((contDiff_likelihoodPotential lam A y).of_le (by exact_mod_cast le_top)).comp
      hupd_cd).contDiffAt
  have hcd_tv : ContDiffAt ℝ 3 (fun z ↦ smoothedTVPotential δ ε (upd z)) w :=
    (((contDiff_smoothedTVPotential δ hε).of_le (by exact_mod_cast le_top)).comp
      hupd_cd).contDiffAt
  rw [hsplit, iteratedFDeriv_add_apply hcd_like hcd_tv, hlike_vanish, zero_add]
  let c_tv := δ * ∑ α ∈ Finset.univ \ blockActivePixels hm i,
    smoothNormKernel ε (pixelDiffCLM α x)
  have htv_eq : (fun z ↦ smoothedTVPotential δ ε (upd z)) =
      (fun z ↦ δ • ∑ α ∈ blockActivePixels hm i,
          smoothNormKernel ε (pixelDiffCLM α (upd z))) + fun _ ↦ c_tv := by
    ext z
    rw [Pi.add_apply, smoothedTVPotential_def, smul_eq_mul,
      ← Finset.sum_sdiff (Finset.subset_univ (blockActivePixels hm i)), mul_add, add_comm]
    congr 1
    · simp only [smoothNormKernel_apply, pixelDiffVec_def]
    · simp only [c_tv, smoothNormKernel_apply, pixelDiffVec_def]
      congr 1
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hnot : α ∉ blockActivePixels hm i := (Finset.mem_sdiff.mp hα).2
      simp only [upd, updateImageBlock_def, map_add,
        pixelDiffCLM_embedImageBlock_eq_zero_of_notMem hm hnot, add_zero]
  have hsum_cd : ∀ α ∈ blockActivePixels hm i,
      ContDiff ℝ 3 (fun z : GridSpace m ↦ smoothNormKernel ε (pixelDiffCLM α (upd z))) :=
    fun α _ ↦ ((contDiff_smoothNormKernel hε).of_le (by exact_mod_cast le_top)).comp
      ((pixelDiffCLM α).contDiff.comp hupd_cd)
  have hcd_act : ContDiff ℝ 3 (fun z : GridSpace m ↦
      δ • ∑ α ∈ blockActivePixels hm i, smoothNormKernel ε (pixelDiffCLM α (upd z))) :=
    (ContDiff.sum hsum_cd).const_smul δ
  rw [htv_eq, iteratedFDeriv_add_apply hcd_act.contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne (by decide : (3 : ℕ) ≠ 0), Pi.zero_apply, add_zero,
    iteratedFDeriv_const_smul_apply' (ContDiff.sum hsum_cd).contDiffAt,
    iteratedFDeriv_fun_sum_apply (fun α hα ↦ (hsum_cd α hα).contDiffAt), norm_smul,
    Real.norm_eq_abs]
  have hterm : ∀ α ∈ blockActivePixels hm i,
      ‖iteratedFDeriv ℝ 3 (fun z : GridSpace m ↦ smoothNormKernel ε (pixelDiffCLM α (upd z))) w‖ ≤
        (C₃ / ε) * 2 ^ 3 := fun α _ ↦ by
    let T : GridSpace m →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (pixelDiffCLM α).comp (embedImageBlock hm i)
    have hT_eq : (fun z : GridSpace m ↦ smoothNormKernel ε (pixelDiffCLM α (upd z))) =
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ smoothNormKernel ε (pixelDiffCLM α c₀ + v)) ∘ T := by
      ext z; simp only [Function.comp_apply, T, hupd_eq, map_add, ContinuousLinearMap.comp_apply]
    have hT_norm : ‖T‖ ≤ 2 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hemb : ‖embedImageBlock hm i‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
          rw [norm_embedImageBlock, one_mul]
      calc ‖pixelDiffCLM α‖ * ‖embedImageBlock hm i‖
          ≤ 2 * 1 := mul_le_mul (opNorm_pixelDiffCLM_le_two α) hemb (norm_nonneg _) (by positivity)
        _ = 2 := mul_one 2
    have hshift_cd : ContDiff ℝ 3 (fun v : EuclideanSpace ℝ (Fin 2) ↦
        smoothNormKernel ε (pixelDiffCLM α c₀ + v)) :=
      ((contDiff_smoothNormKernel hε).of_le (by exact_mod_cast le_top)).comp
        (contDiff_const.add contDiff_id)
    rw [hT_eq]
    refine (T.norm_iteratedFDeriv_comp_right_le hshift_cd w le_rfl).trans ?_
    rw [iteratedFDeriv_comp_add_left 3 (pixelDiffCLM α c₀) (T w)]
    exact mul_le_mul (h3 hε _) (pow_le_pow_left₀ (norm_nonneg _) hT_norm 3) (by positivity)
      (div_nonneg hC₃ hε.le)
  have hcard : ((blockActivePixels hm i).card : ℝ) ≤ (m + 2 : ℝ) ^ 2 := by
    exact_mod_cast (card_blockActivePixels_le hm i).trans_eq (by ring)
  calc |δ| * ‖∑ α ∈ blockActivePixels hm i, _‖
      ≤ |δ| * ∑ _α ∈ blockActivePixels hm i, ((C₃ / ε) * 2 ^ 3) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
          (abs_nonneg δ)
    _ = |δ| * ((blockActivePixels hm i).card : ℝ) * ((C₃ / ε) * 2 ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ |δ| * (m + 2 : ℝ) ^ 2 * ((C₃ / ε) * 2 ^ 3) := by gcongr
    _ = 8 * C₃ * |δ| * (m + 2 : ℝ) ^ 2 / ε := by ring

end HessianAndHigherDerivatives

end Papers.arxiv_2409_09810
