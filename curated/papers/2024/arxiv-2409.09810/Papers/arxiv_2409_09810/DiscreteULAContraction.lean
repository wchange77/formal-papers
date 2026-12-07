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
public import Papers.arxiv_2409_09810.BlockPartition
public import Papers.arxiv_2409_09810.WholeSpaceIBP

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Discrete ULA Semigroup Differentiation and Higher-Derivative Contraction

Euler–ULA semigroup `ulaOp V h f x = ∫ f(x - h ∇V(x) + √(2h) ξ) dγ(ξ)` on `GridSpace n`,
Gaussian moment integrability, differentiation up to order `3` under the integral sign,
blockwise `ℓ₁`-comparison contraction on `imageBlock hm j (∇ (ulaOp V h f) x)`, and sharp
`D²`, `D³` propagation bounds under `HasUniformBlockHessianDominance`.

## Main declarations

* `Papers.«arxiv-2409.09810».ulaMap`, `Papers.«arxiv-2409.09810».ulaOp`: Euler–ULA transition
  map and Markov semigroup on `GridSpace n`.
* `Papers.«arxiv-2409.09810».ulaOp_contDiff_and_iteratedFDeriv`: `ContDiff ℝ 3 (ulaOp V h f)`
  and derivative exchange under the standard Gaussian integral up to order `3`.
* `Papers.«arxiv-2409.09810».ulaOp_block_grad_le`: single-step blockwise gradient contraction
  against the block comparison matrix `M`.
* `Papers.«arxiv-2409.09810».ulaOp_hess_norm_le`,
  `Papers.«arxiv-2409.09810».ulaOp_third_norm_le`: sharp `(1 - h * κ)` propagation bounds for the
  second and third Fréchet derivatives of `ulaOp V h f`.

## Source correspondence

* `arXiv:2409.09810v2` (`final.tex`), Appendix B.1.1 (`\label{lem:PoisGrad}`, lines 1054–1133):
  discrete ULA contraction and derivative bounds.

## Formalization notes

None.
-/

public section

open Filter Gradient InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_09810

local notation:max "GridSpace " k:max => EuclideanSpace ℝ (Fin k × Fin k)

/-! ### Section 1: Discrete ULA Map, Multilinear Bridge, and Composition Derivatives -/

theorem hasUniformBlockHessianDominance_data {n m : ℕ} {hm : m ∣ n}
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ}
    (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄) :
    ContDiff ℝ 4 V ∧ 0 < κ ∧ 0 ≤ L₂ ∧ 0 ≤ L₃ ∧ 0 ≤ L₄ ∧
      (∀ x, ‖fderiv ℝ (∇ V) x‖ ≤ L₂) ∧
      (∀ x, ‖iteratedFDeriv ℝ 3 V x‖ ≤ L₃) ∧
      (∀ x, ‖iteratedFDeriv ℝ 4 V x‖ ≤ L₄) := by
  rcases (hasUniformBlockHessianDominance_iff hm V κ L₂ L₃ L₄).mp hV with
    ⟨hcd, hκ, hL2, hL3, hL4, hh, h3, h4, _⟩
  exact ⟨hcd, hκ, hL2, hL3, hL4, hh, h3, h4⟩

/-- Discrete Euler–ULA update map `x - h • ∇ V x + √(2 * h) • ξ`. -/
noncomputable def ulaMap {n : ℕ} (V : GridSpace n → ℝ)
    (h : ℝ) (x ξ : GridSpace n) : GridSpace n :=
  x - h • ∇ V x + Real.sqrt (2 * h) • ξ

/-- Defining formula for `ulaMap`. -/
theorem ulaMap_def {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ) (x ξ : GridSpace n) :
    ulaMap V h x ξ = x - h • ∇ V x + Real.sqrt (2 * h) • ξ := by rfl

/-- Discrete Euler–ULA semigroup `P_h f(x) = ∫ f(x - h • ∇ V x + √(2h) • ξ) dγ(ξ)`. -/
noncomputable def ulaOp {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ)
    (f : GridSpace n → ℝ) (x : GridSpace n) : ℝ :=
  ∫ ξ : GridSpace n, f (ulaMap V h x ξ) ∂stdGaussian (GridSpace n)

/-- Defining formula for `ulaOp`. -/
theorem ulaOp_def {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ) (f : GridSpace n → ℝ)
    (x : GridSpace n) :
    ulaOp V h f x = ∫ ξ : GridSpace n, f (ulaMap V h x ξ) ∂stdGaussian (GridSpace n) := by rfl

theorem contDiff_ulaMap {n : ℕ} {V : GridSpace n → ℝ} (hV : ContDiff ℝ 4 V)
    (h : ℝ) (ξ : GridSpace n) : ContDiff ℝ 3 (fun x ↦ ulaMap V h x ξ) := by
  have hVg : ContDiff ℝ 3 (∇ V) := hV.gradient_right (m := (3 : ℕ)) (by norm_num)
  exact (contDiff_id.sub (hVg.const_smul h)).add contDiff_const

theorem fderiv_ulaMap {n : ℕ} {V : GridSpace n → ℝ} (hV : ContDiff ℝ 4 V)
    (h : ℝ) (x ξ : GridSpace n) :
    fderiv ℝ (fun y ↦ ulaMap V h y ξ) x =
      ContinuousLinearMap.id ℝ (GridSpace n) - h • fderiv ℝ (∇ V) x := by
  have hVg : DifferentiableAt ℝ (∇ V) x :=
    (hV.gradient_right (m := (3 : ℕ)) (by norm_num)).differentiable (by norm_num) x
  have h1 : HasFDerivAt (fun y ↦ y - h • ∇ V y)
      (ContinuousLinearMap.id ℝ _ - h • fderiv ℝ (∇ V) x) x :=
    (hasFDerivAt_id x).sub (hVg.hasFDerivAt.const_smul h)
  exact (h1.add_const (Real.sqrt (2 * h) • ξ)).fderiv

private lemma iteratedFDeriv_add_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (c : F) {k : ℕ} (hk : 1 ≤ k) :
    iteratedFDeriv ℝ k (fun y ↦ g y + c) = iteratedFDeriv ℝ k g := by
  induction k, hk using Nat.le_induction with
  | base =>
    ext x v; simp [iteratedFDeriv_one_apply, fderiv_add_const]
  | succ k _ ih =>
    ext x v
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp [ih]

private lemma iteratedFDeriv_sub_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (c : F) {k : ℕ} (hk : 1 ≤ k) :
    iteratedFDeriv ℝ k (fun y ↦ g y - c) = iteratedFDeriv ℝ k g := by
  simpa [sub_eq_add_neg] using iteratedFDeriv_add_const g (-c) hk

private lemma fderiv_ulaMap_eq_zero {n : ℕ} (V : GridSpace n → ℝ) (h : ℝ) (ξ : GridSpace n) :
    fderiv ℝ (fun y ↦ ulaMap V h y ξ) = fderiv ℝ (fun y ↦ ulaMap V h y 0) := by
  ext x v
  have hshift : (fun y ↦ ulaMap V h y ξ) =
      fun y ↦ ulaMap V h y 0 + Real.sqrt (2 * h) • ξ := by ext y; simp [ulaMap]
  rw [hshift, fderiv_add_const]

theorem iteratedFDeriv_ulaMap_higher_le {n m : ℕ} {hm : m ∣ n} {V : GridSpace n → ℝ}
    {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {h : ℝ} (hh0 : 0 ≤ h) (x ξ : GridSpace n) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ ulaMap V h y ξ) x‖ ≤ h * L₃ ∧
      ‖iteratedFDeriv ℝ 3 (fun y ↦ ulaMap V h y ξ) x‖ ≤ h * L₄ := by
  obtain ⟨hVcd, _, _, _, _, _, h3, h4⟩ := hasUniformBlockHessianDominance_data hV
  have hVg : ContDiff ℝ 3 (∇ V) := hVcd.gradient_right (m := (3 : ℕ)) (by norm_num)
  have hk_bd : ∀ j : ℕ, j = 2 ∨ j = 3 →
      ‖iteratedFDeriv ℝ j (fun y ↦ ulaMap V h y ξ) x‖ = h * ‖iteratedFDeriv ℝ j (∇ V) x‖ := by
    intro j hj
    have hshift : (fun y ↦ ulaMap V h y ξ) =
        (fun y ↦ (-h) • ∇ V y) + (fun y ↦ y + Real.sqrt (2 * h) • ξ) := by
      ext y; simp [ulaMap, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    have hcd1 : ContDiffAt ℝ j (fun y ↦ (-h) • ∇ V y) x :=
      ((hVg.of_le (by rcases hj with rfl | rfl <;> norm_num)).const_smul (-h)).contDiffAt
    have hcd2 : ContDiffAt ℝ j (fun y ↦ y + Real.sqrt (2 * h) • ξ) x :=
      (contDiff_id.add contDiff_const).contDiffAt
    have hlin : iteratedFDeriv ℝ j (fun y : GridSpace n ↦ y + Real.sqrt (2 * h) • ξ) x = 0 := by
      have hid : (fun y : GridSpace n ↦ y + Real.sqrt (2 * h) • ξ) =
          fun y ↦ (ContinuousLinearMap.id ℝ (GridSpace n)) (y + Real.sqrt (2 * h) • ξ) := rfl
      rw [hid, iteratedFDeriv_comp_add_right]
      rcases hj with rfl | rfl
      · exact ContinuousLinearMap.iteratedFDeriv_add_two (ContinuousLinearMap.id ℝ _) 0 _
      · exact ContinuousLinearMap.iteratedFDeriv_add_two (ContinuousLinearMap.id ℝ _) 1 _
    rw [hshift, iteratedFDeriv_add_apply hcd1 hcd2, hlin, add_zero,
      iteratedFDeriv_const_smul_apply'
        (hVg.of_le (by rcases hj with rfl | rfl <;> norm_num)).contDiffAt,
      norm_smul, norm_neg, Real.norm_of_nonneg hh0]
  have hgrad_le : ∀ j : ℕ, ‖iteratedFDeriv ℝ j (∇ V) x‖ = ‖iteratedFDeriv ℝ (j + 1) V x‖ := by
    intro j
    have heq : ∇ V = (toDual ℝ (GridSpace n)).symm ∘ fderiv ℝ V := by ext y i; rfl
    rw [heq, (toDual ℝ (GridSpace n)).symm.norm_iteratedFDeriv_comp_left,
      norm_iteratedFDeriv_fderiv]
  refine ⟨?_, ?_⟩
  · rw [hk_bd 2 (Or.inl rfl), hgrad_le 2]; exact mul_le_mul_of_nonneg_left (h3 x) hh0
  · rw [hk_bd 3 (Or.inr rfl), hgrad_le 3]; exact mul_le_mul_of_nonneg_left (h4 x) hh0

private lemma mul_kappa_le_one {n m : ℕ} {hm : m ∣ n} (hn : 0 < n)
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1) : h * κ ≤ 1 := by
  obtain ⟨hm_pos, _, _, _, _, hMd, _, _, _⟩ := kappa_le_compMat_diag_le_L2 hn hV
  have hq : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hm) hm_pos
  let j₀ : Fin (n / m) × Fin (n / m) := (⟨0, hq⟩, ⟨0, hq⟩)
  nlinarith [(hMd j₀).1.trans (hMd j₀).2]

theorem opNorm_fderiv_ulaMap_le {n m : ℕ} {hm : m ∣ n} (hn : 0 < n)
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1) (x ξ : GridSpace n) :
    ‖fderiv ℝ (fun y ↦ ulaMap V h y ξ) x‖ ≤ 1 - h * κ := by
  obtain ⟨hVcd, _, _, _, _, hhess, _, _⟩ := hasUniformBlockHessianDominance_data hV
  have hV2 : ContDiff ℝ 2 V := hVcd.of_le (by norm_num)
  have hT_sym : ((fderiv ℝ (fun y ↦ ulaMap V h y ξ) x : GridSpace n →L[ℝ] GridSpace n) :
      GridSpace n →ₗ[ℝ] GridSpace n).IsSymmetric := by
    rw [fderiv_ulaMap hVcd h x ξ]
    exact LinearMap.IsSymmetric.id.sub ((isSymmetric_fderiv_gradient hV2 x).smul (star_trivial h))
  have ha : ∀ v : GridSpace n, 0 * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (fun y ↦ ulaMap V h y ξ) x v, v⟫_ℝ := by
    intro v
    rw [fderiv_ulaMap hVcd h x ξ, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left, zero_mul, sub_nonneg]
    have hle : ⟪fderiv ℝ (∇ V) x v, v⟫_ℝ ≤ L₂ * ‖v‖ ^ 2 := by
      calc ⟪fderiv ℝ (∇ V) x v, v⟫_ℝ ≤ ‖fderiv ℝ (∇ V) x v‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (∇ V) x‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ ≤ (L₂ * ‖v‖) * ‖v‖ := by gcongr; exact hhess x
        _ = L₂ * ‖v‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖v‖]
  have hb : ∀ v : GridSpace n,
      ⟪fderiv ℝ (fun y ↦ ulaMap V h y ξ) x v, v⟫_ℝ ≤ (1 - h * κ) * ‖v‖ ^ 2 := by
    intro v
    rw [fderiv_ulaMap hVcd h x ξ, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hge := inner_fderiv_gradient_ge_of_blockDominance hV x v
    rw [real_inner_comm] at hge
    nlinarith
  have hκ_le : h * κ ≤ 1 := mul_kappa_le_one hn hV hh0 hhL
  have hmax : max |(0 : ℝ)| |1 - h * κ| = 1 - h * κ := by
    rw [abs_zero, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  simpa only [hmax] using opNorm_le_max_of_isSymmetric hT_sym ha hb

private lemma opNorm_diag_block_ulaMap_le {n m : ℕ} {hm : m ∣ n} {V : GridSpace n → ℝ}
    {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ}
    (hdiag : ∀ x j (u : GridSpace m),
      M j j * ‖u‖ ^ 2 ≤ ⟪u, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm j u))⟫_ℝ)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1) (x ξ : GridSpace n)
    (j : Fin (n / m) × Fin (n / m)) (hM_nn : 0 ≤ 1 - h * M j j) :
    ‖(imageBlock hm j).comp ((fderiv ℝ (fun y ↦ ulaMap V h y ξ) x).comp (embedImageBlock hm j))‖ ≤
      1 - h * M j j := by
  obtain ⟨hVcd, _, _, _, _, hhess, _, _⟩ := hasUniformBlockHessianDominance_data hV
  let T : GridSpace m →L[ℝ] GridSpace m :=
    (imageBlock hm j).comp ((fderiv ℝ (fun y ↦ ulaMap V h y ξ) x).comp (embedImageBlock hm j))
  have hV2 : ContDiff ℝ 2 V := hVcd.of_le (by norm_num)
  have hT_sym : (T : GridSpace m →ₗ[ℝ] GridSpace m).IsSymmetric := by
    intro u v
    change ⟪imageBlock hm j (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x (embedImageBlock hm j u)), v⟫_ℝ =
      ⟪u, imageBlock hm j (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x (embedImageBlock hm j v))⟫_ℝ
    rw [← inner_embedImageBlock_right hm j _ v, ← inner_embedImageBlock_left hm j u _,
      fderiv_ulaMap hVcd h x ξ]
    simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    have hs := isSymmetric_fderiv_gradient hV2 x (embedImageBlock hm j u) (embedImageBlock hm j v)
    change ⟪(fderiv ℝ (∇ V) x) (embedImageBlock hm j u), embedImageBlock hm j v⟫_ℝ =
      ⟪embedImageBlock hm j u, (fderiv ℝ (∇ V) x) (embedImageBlock hm j v)⟫_ℝ at hs
    rw [hs]
  have ha : ∀ u : GridSpace m, 0 * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ := by
    intro u
    change 0 * ‖u‖ ^ 2 ≤
      ⟪imageBlock hm j (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x (embedImageBlock hm j u)), u⟫_ℝ
    rw [← inner_embedImageBlock_right hm j _ u, fderiv_ulaMap hVcd h x ξ, sub_apply,
      ContinuousLinearMap.id_apply, smul_apply, inner_sub_left, real_inner_self_eq_norm_sq,
      norm_embedImageBlock, real_inner_smul_left, zero_mul, sub_nonneg]
    have hle : ⟪fderiv ℝ (∇ V) x (embedImageBlock hm j u), embedImageBlock hm j u⟫_ℝ ≤
        L₂ * ‖u‖ ^ 2 := by
      calc ⟪fderiv ℝ (∇ V) x (embedImageBlock hm j u), embedImageBlock hm j u⟫_ℝ
          ≤ ‖fderiv ℝ (∇ V) x (embedImageBlock hm j u)‖ * ‖embedImageBlock hm j u‖ :=
            real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (∇ V) x‖ * ‖embedImageBlock hm j u‖) * ‖embedImageBlock hm j u‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (L₂ * ‖u‖) * ‖u‖ := by rw [norm_embedImageBlock]; gcongr; exact hhess x
        _ = L₂ * ‖u‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖u‖]
  have hb : ∀ u : GridSpace m, ⟪T u, u⟫_ℝ ≤ (1 - h * M j j) * ‖u‖ ^ 2 := by
    intro u
    change ⟪imageBlock hm j (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x (embedImageBlock hm j u)), u⟫_ℝ ≤
      (1 - h * M j j) * ‖u‖ ^ 2
    rw [fderiv_ulaMap hVcd h x ξ, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub,
      map_smul, imageBlock_embedImageBlock_same, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_smul_left]
    have hd := hdiag x j u
    rw [real_inner_comm] at hd
    nlinarith
  have hmax : max |(0 : ℝ)| |1 - h * M j j| = 1 - h * M j j := by
    rw [abs_zero, abs_of_nonneg hM_nn, max_eq_right hM_nn]
  simpa only [hmax] using opNorm_le_max_of_isSymmetric hT_sym ha hb

private lemma opNorm_offdiag_block_ulaMap_le {n m : ℕ} {hm : m ∣ n} {V : GridSpace n → ℝ}
    {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ} (hMsym : M.IsSymm)
    (hoff : ∀ x k j, k ≠ j → ∀ (u : GridSpace m),
      ‖imageBlock hm k (fderiv ℝ (∇ V) x (embedImageBlock hm j u))‖ ≤ M k j * ‖u‖)
    {h : ℝ} (hh0 : 0 ≤ h) (x ξ : GridSpace n) {j k : Fin (n / m) × Fin (n / m)} (hkj : k ≠ j) :
    ‖(imageBlock hm k).comp ((fderiv ℝ (fun y ↦ ulaMap V h y ξ) x).comp (embedImageBlock hm j))‖ ≤
      h * M j k := by
  obtain ⟨hVcd, _⟩ := hasUniformBlockHessianDominance_data hV
  have hMkj : 0 ≤ M j k := by
    have hsym : M j k = M k j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hMsym k) j
    rw [hsym]; exact compMat_offdiag_nonneg hoff hkj
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hh0 hMkj) fun u ↦ ?_
  change ‖imageBlock hm k (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x (embedImageBlock hm j u))‖ ≤
    h * M j k * ‖u‖
  rw [fderiv_ulaMap hVcd h x ξ, sub_apply, ContinuousLinearMap.id_apply, smul_apply, map_sub,
    map_smul, imageBlock_embedImageBlock_of_ne hm hkj, zero_sub, norm_neg, norm_smul,
    Real.norm_of_nonneg hh0]
  have hsym : M j k = M k j := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hMsym k) j
  rw [hsym, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hoff x k j hkj u) hh0

private noncomputable def hessCLMToMultilinearApp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (H : E →L[ℝ] E →L[ℝ] F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) F :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ H (v 0) (v 1)
      map_update_add' := fun v i x y ↦ by fin_cases i <;> simp
      map_update_smul' := fun v i c x ↦ by fin_cases i <;> simp }
    ‖H‖
    (fun v ↦ by
      calc ‖H (v 0) (v 1)‖ ≤ ‖H (v 0)‖ * ‖v 1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H‖ * ‖v 0‖) * ‖v 1‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖H‖ * ∏ i : Fin 2, ‖v i‖ := by simp [Fin.prod_univ_two, mul_assoc])

private noncomputable def hessCLMToMultilinear {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E →L[ℝ] E →L[ℝ] F) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) F :=
  LinearMap.mkContinuous
    { toFun := hessCLMToMultilinearApp
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
    1
    (fun H ↦ by
      rw [one_mul]
      exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg H) fun v ↦ by
        change ‖H (v 0) (v 1)‖ ≤ ‖H‖ * ∏ i : Fin 2, ‖v i‖
        calc ‖H (v 0) (v 1)‖ ≤ ‖H (v 0)‖ * ‖v 1‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖H‖ * ‖v 0‖) * ‖v 1‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖H‖ * ∏ i : Fin 2, ‖v i‖ := by simp [Fin.prod_univ_two, mul_assoc])

private noncomputable def thirdCLMToMultilinearApp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) F :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ T (v 0) (v 1) (v 2)
      map_update_add' := fun v i x y ↦ by
        have h10 : (1 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by omega)
        have h20 : (2 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by omega)
        have h21 : (2 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
        rcases i with ⟨_ | _ | _ | k, hk⟩
        · change T (Function.update v 0 (x + y) 0) (Function.update v 0 (x + y) 1)
              (Function.update v 0 (x + y) 2) =
            T (Function.update v 0 x 0) (Function.update v 0 x 1) (Function.update v 0 x 2) +
            T (Function.update v 0 y 0) (Function.update v 0 y 1) (Function.update v 0 y 2)
          simp only [Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20,
            map_add, add_apply]
        · change T (Function.update v 1 (x + y) 0) (Function.update v 1 (x + y) 1)
              (Function.update v 1 (x + y) 2) =
            T (Function.update v 1 x 0) (Function.update v 1 x 1) (Function.update v 1 x 2) +
            T (Function.update v 1 y 0) (Function.update v 1 y 1) (Function.update v 1 y 2)
          simp only [Function.update_self, Function.update_of_ne h10.symm,
            Function.update_of_ne h21, map_add, add_apply]
        · change T (Function.update v 2 (x + y) 0) (Function.update v 2 (x + y) 1)
              (Function.update v 2 (x + y) 2) =
            T (Function.update v 2 x 0) (Function.update v 2 x 1) (Function.update v 2 x 2) +
            T (Function.update v 2 y 0) (Function.update v 2 y 1) (Function.update v 2 y 2)
          simp only [Function.update_self, Function.update_of_ne h20.symm,
            Function.update_of_ne h21.symm, map_add]
        · omega
      map_update_smul' := fun v i c x ↦ by
        have h10 : (1 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by omega)
        have h20 : (2 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by omega)
        have h21 : (2 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by omega)
        rcases i with ⟨_ | _ | _ | k, hk⟩
        · change T (Function.update v 0 (c • x) 0) (Function.update v 0 (c • x) 1)
              (Function.update v 0 (c • x) 2) =
            c • T (Function.update v 0 x 0) (Function.update v 0 x 1) (Function.update v 0 x 2)
          simp only [Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20,
            map_smul, smul_apply]
        · change T (Function.update v 1 (c • x) 0) (Function.update v 1 (c • x) 1)
              (Function.update v 1 (c • x) 2) =
            c • T (Function.update v 1 x 0) (Function.update v 1 x 1) (Function.update v 1 x 2)
          simp only [Function.update_self, Function.update_of_ne h10.symm,
            Function.update_of_ne h21, map_smul, smul_apply]
        · change T (Function.update v 2 (c • x) 0) (Function.update v 2 (c • x) 1)
              (Function.update v 2 (c • x) 2) =
            c • T (Function.update v 2 x 0) (Function.update v 2 x 1) (Function.update v 2 x 2)
          simp only [Function.update_self, Function.update_of_ne h20.symm,
            Function.update_of_ne h21.symm, map_smul]
        · omega }
    ‖T‖
    (fun v ↦ by
      calc ‖T (v 0) (v 1) (v 2)‖ ≤ ‖T (v 0) (v 1)‖ * ‖v 2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖T (v 0)‖ * ‖v 1‖) * ‖v 2‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((‖T‖ * ‖v 0‖) * ‖v 1‖) * ‖v 2‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖T‖ * ∏ i : Fin 3, ‖v i‖ := by simp [Fin.prod_univ_three, mul_assoc])

private noncomputable def thirdCLMToMultilinear {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) F :=
  LinearMap.mkContinuous
    { toFun := thirdCLMToMultilinearApp
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
    1
    (fun T ↦ by
      rw [one_mul]
      exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg T) fun v ↦ by
        change ‖T (v 0) (v 1) (v 2)‖ ≤ ‖T‖ * ∏ i : Fin 3, ‖v i‖
        calc ‖T (v 0) (v 1) (v 2)‖
            ≤ ‖T (v 0) (v 1)‖ * ‖v 2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖T (v 0)‖ * ‖v 1‖) * ‖v 2‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ((‖T‖ * ‖v 0‖) * ‖v 1‖) * ‖v 2‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = ‖T‖ * ∏ i : Fin 3, ‖v i‖ := by simp [Fin.prod_univ_three, mul_assoc])

private lemma iteratedFDeriv_two_eq_hessCLMToMultilinear {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (x : E) :
    iteratedFDeriv ℝ 2 g x = hessCLMToMultilinear (fderiv ℝ (fderiv ℝ g) x) := by
  ext v; exact iteratedFDeriv_two_apply g x v

private lemma iteratedFDeriv_three_eq_thirdCLMToMultilinear {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ 3 g) (x : E) :
    iteratedFDeriv ℝ 3 g x = thirdCLMToMultilinear (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x) := by
  have hg2 : ContDiff ℝ 2 (fderiv ℝ g) := ((contDiff_succ_iff_fderiv (n := 2)).mp hg).2.2
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) x :=
    (((contDiff_succ_iff_fderiv (n := 1)).mp hg2).2.2).differentiable one_ne_zero x
  ext v
  have h3 : (iteratedFDeriv ℝ 3 g x) v = (iteratedFDeriv ℝ (2 + 1) g x) v := rfl
  rw [h3, iteratedFDeriv_succ_apply_left]
  have heq : iteratedFDeriv ℝ 2 g = ⇑hessCLMToMultilinear ∘ fderiv ℝ (fderiv ℝ g) :=
    funext (iteratedFDeriv_two_eq_hessCLMToMultilinear g)
  rw [heq, (hessCLMToMultilinear.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

private lemma norm_fderiv_fderiv_eq_iteratedFDeriv_two {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ = ‖iteratedFDeriv ℝ 2 g x‖ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

theorem norm_fderiv_gradient_eq_iteratedFDeriv_two {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (∇ g) x‖ = ‖iteratedFDeriv ℝ 2 g x‖ := by
  let S : StrongDual ℝ (EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.mkContinuous
      { toFun := (toDual ℝ (EuclideanSpace ℝ ι)).symm
        map_add' := map_add _
        map_smul' := fun c f ↦ by simp }
      1
      (fun f ↦ by
        rw [one_mul]
        change ‖(toDual ℝ (EuclideanSpace ℝ ι)).symm f‖ ≤ ‖f‖
        exact (LinearIsometryEquiv.norm_map _ _).le)
  have heq : ∇ g = S ∘ fderiv ℝ g := by ext y i; rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2.differentiable one_ne_zero x
  have hcomp : HasFDerivAt (∇ g) (S.comp (fderiv ℝ (fderiv ℝ g) x)) x := by
    rw [heq]; exact S.hasFDerivAt.comp x hd.hasFDerivAt
  rw [hcomp.fderiv]
  have hnorm : ∀ T : EuclideanSpace ℝ ι →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ ι),
      ‖S.comp T‖ = ‖T‖ := fun T ↦ by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
      change ‖(toDual ℝ (EuclideanSpace ℝ ι)).symm (T v)‖ ≤ ‖T‖ * ‖v‖
      rw [(toDual ℝ (EuclideanSpace ℝ ι)).symm.norm_map]
      exact ContinuousLinearMap.le_opNorm T v
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      have hmap : ‖T v‖ = ‖(S.comp T) v‖ := by
        change ‖T v‖ = ‖(toDual ℝ (EuclideanSpace ℝ ι)).symm (T v)‖
        exact ((toDual ℝ (EuclideanSpace ℝ ι)).symm.norm_map (T v)).symm
      rw [hmap]
      exact ContinuousLinearMap.le_opNorm (S.comp T) v
  rw [hnorm, norm_fderiv_fderiv_eq_iteratedFDeriv_two]

theorem norm_fderiv_third_eq_iteratedFDeriv_three {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ 3 g) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ = ‖iteratedFDeriv ℝ 3 g x‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c ↦ ?_
    have heq := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ E) F ↦ T ![a, b, c])
      (iteratedFDeriv_three_eq_thirdCLMToMultilinear hg x)
    change iteratedFDeriv ℝ 3 g x ![a, b, c] =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x a b c at heq
    rw [← heq]
    calc ‖iteratedFDeriv ℝ 3 g x ![a, b, c]‖
        ≤ ‖iteratedFDeriv ℝ 3 g x‖ * ∏ i : Fin 3, ‖![a, b, c] i‖ :=
          (iteratedFDeriv ℝ 3 g x).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 3 g x‖ * ‖a‖ * ‖b‖ * ‖c‖ := by
          simp [Fin.prod_univ_three, mul_assoc]
  · rw [iteratedFDeriv_three_eq_thirdCLMToMultilinear hg x]
    exact ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ by
      change ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x (v 0) (v 1) (v 2)‖ ≤
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ * ∏ i : Fin 3, ‖v i‖
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x (v 0) (v 1) (v 2)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x (v 0) (v 1)‖ * ‖v 2‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x (v 0)‖ * ‖v 1‖) * ‖v 2‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ * ‖v 0‖) * ‖v 1‖) * ‖v 2‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ * ∏ i : Fin 3, ‖v i‖ := by
            simp [Fin.prod_univ_three, mul_assoc]

theorem integrable_norm_pow_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (k : ℕ) :
    Integrable (fun ξ : E ↦ ‖ξ‖ ^ k) (stdGaussian E) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (IsGaussian.memLp_id (stdGaussian E) k (ENNReal.natCast_ne_top k)).integrable_norm_pow
      hk.ne'

private noncomputable def hessCompEvalCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D₁ : E →L[ℝ] E) (D₂ : E →L[ℝ] E →L[ℝ] E) :
    ((E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦
        ((ContinuousLinearMap.compL ℝ E E ℝ) p.1).comp D₂ +
          (((ContinuousLinearMap.compL ℝ E E ℝ).flip) D₁).comp (p.2.comp D₁)
      map_add' := fun p₁ p₂ ↦ by ext a b; simp [add_comm, add_left_comm, add_assoc]
      map_smul' := fun c p ↦ by ext a b; simp }
    (‖D₂‖ + ‖D₁‖ ^ 2)
    (fun p ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
      change ‖p.1 (D₂ a b) + p.2 (D₁ a) (D₁ b)‖ ≤ (‖D₂‖ + ‖D₁‖ ^ 2) * ‖p‖ * ‖a‖ * ‖b‖
      have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      have hp2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
      have h1 : ‖p.1 (D₂ a b)‖ ≤ ‖D₂‖ * ‖p‖ * ‖a‖ * ‖b‖ := by
        calc ‖p.1 (D₂ a b)‖ ≤ ‖p.1‖ * ‖D₂ a b‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖p‖ * (‖D₂‖ * ‖a‖ * ‖b‖) :=
              mul_le_mul hp1 ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg b)))
                (norm_nonneg _) (norm_nonneg p)
          _ = ‖D₂‖ * ‖p‖ * ‖a‖ * ‖b‖ := by ring
      have h2 : ‖p.2 (D₁ a) (D₁ b)‖ ≤ ‖D₁‖ ^ 2 * ‖p‖ * ‖a‖ * ‖b‖ := by
        calc ‖p.2 (D₁ a) (D₁ b)‖ ≤ ‖p.2 (D₁ a)‖ * ‖D₁ b‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖p.2‖ * ‖D₁ a‖) * (‖D₁‖ * ‖b‖) :=
              mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
                (norm_nonneg _) (by positivity)
          _ ≤ (‖p‖ * (‖D₁‖ * ‖a‖)) * (‖D₁‖ * ‖b‖) := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = ‖D₁‖ ^ 2 * ‖p‖ * ‖a‖ * ‖b‖ := by ring
      exact (norm_add_le _ _).trans (by linarith))

private noncomputable def thirdCompFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D₁ : E →L[ℝ] E) (D₂ : E →L[ℝ] E →L[ℝ] E) (D₃ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (p : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let hc₁' := (ContinuousLinearMap.compL ℝ E E ℝ).comp (p.2.1.comp D₁)
  let ht₁ := ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ))
      ((ContinuousLinearMap.compL ℝ E E ℝ) p.1)).comp D₃ +
    (((ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ)).flip D₂)).comp hc₁'
  let hq₁' := ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) p.2.1).comp D₂ +
    (((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)).flip D₁)).comp (p.2.2.comp D₁)
  let hp₁' := ((ContinuousLinearMap.compL ℝ E E ℝ).flip).comp D₂
  let ht₂ := ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ))
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip D₁)).comp hq₁' +
    (((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)).flip
      (p.2.1.comp D₁))).comp hp₁'
  ht₁ + ht₂

private lemma thirdCompFun_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D₁ : E →L[ℝ] E) (D₂ : E →L[ℝ] E →L[ℝ] E) (D₃ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (p : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) (c a b : E) :
    thirdCompFun D₁ D₂ D₃ p c a b =
      p.1 (D₃ c a b) + p.2.1 (D₁ c) (D₂ a b) +
        (p.2.1 (D₁ a) (D₂ c b) + (p.2.1 (D₂ c a) (D₁ b) + p.2.2 (D₁ c) (D₁ a) (D₁ b))) := by
  simp only [thirdCompFun, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  ring

private noncomputable def thirdCompEvalCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D₁ : E →L[ℝ] E) (D₂ : E →L[ℝ] E →L[ℝ] E) (D₃ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :
    ((E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := thirdCompFun D₁ D₂ D₃
      map_add' := fun p₁ p₂ ↦ by
        ext c a b
        rw [add_apply, add_apply, add_apply, thirdCompFun_apply, thirdCompFun_apply,
          thirdCompFun_apply]
        simp only [Prod.fst_add, Prod.snd_add, add_apply]
        ring
      map_smul' := fun r p ↦ by
        ext c a b
        change thirdCompFun D₁ D₂ D₃ (r • p) c a b =
          r * thirdCompFun D₁ D₂ D₃ p c a b
        rw [thirdCompFun_apply, thirdCompFun_apply]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_apply, smul_eq_mul]
        ring }
    (‖D₃‖ + 3 * ‖D₁‖ * ‖D₂‖ + ‖D₁‖ ^ 3)
    (fun p ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
      change ‖thirdCompFun D₁ D₂ D₃ p c a b‖ ≤
        (‖D₃‖ + 3 * ‖D₁‖ * ‖D₂‖ + ‖D₁‖ ^ 3) * ‖p‖ * ‖c‖ * ‖a‖ * ‖b‖
      rw [thirdCompFun_apply]
      have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      have hp2 : ‖p.2.1‖ ≤ ‖p‖ := (le_max_left _ _).trans (le_max_right _ _)
      have hp3 : ‖p.2.2‖ ≤ ‖p‖ := (le_max_right _ _).trans (le_max_right _ _)
      have h_app1 : ∀ u, ‖D₁ u‖ ≤ ‖D₁‖ * ‖u‖ := ContinuousLinearMap.le_opNorm D₁
      have h_app2 : ∀ u v, ‖D₂ u v‖ ≤ ‖D₂‖ * ‖u‖ * ‖v‖ := fun u v ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm D₂ u) (norm_nonneg v))
      have h_app3 : ‖D₃ c a b‖ ≤ ‖D₃‖ * ‖c‖ * ‖a‖ * ‖b‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm D₃ c) (norm_nonneg a)))
            (norm_nonneg b))
      have ht1 : ‖p.1 (D₃ c a b)‖ ≤ ‖D₃‖ * ‖p‖ * ‖c‖ * ‖a‖ * ‖b‖ :=
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hp1 h_app3 (norm_nonneg _) (norm_nonneg p))).trans_eq (by ring)
      have hbilin : ∀ u v, ‖p.2.1 u v‖ ≤ ‖p‖ * ‖u‖ * ‖v‖ := fun u v ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hp2 (norm_nonneg u))) (norm_nonneg v))
      have ht2 : ‖p.2.1 (D₁ c) (D₂ a b)‖ ≤ ‖D₁‖ * ‖D₂‖ * ‖p‖ * ‖c‖ * ‖a‖ * ‖b‖ :=
        ((hbilin _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (h_app1 c) (norm_nonneg p))
          (h_app2 a b) (norm_nonneg _) (by positivity))).trans_eq (by ring)
      have ht3 : ‖p.2.1 (D₁ a) (D₂ c b)‖ ≤ ‖D₁‖ * ‖D₂‖ * ‖p‖ * ‖c‖ * ‖a‖ * ‖b‖ :=
        ((hbilin _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (h_app1 a) (norm_nonneg p))
          (h_app2 c b) (norm_nonneg _) (by positivity))).trans_eq (by ring)
      have ht4 : ‖p.2.1 (D₂ c a) (D₁ b)‖ ≤ ‖D₁‖ * ‖D₂‖ * ‖p‖ * ‖c‖ * ‖a‖ * ‖b‖ :=
        ((hbilin _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (h_app2 c a) (norm_nonneg p))
          (h_app1 b) (norm_nonneg _) (by positivity))).trans_eq (by ring)
      have ht5 : ‖p.2.2 (D₁ c) (D₁ a) (D₁ b)‖ ≤ ‖D₁‖ ^ 3 * ‖p‖ * ‖c‖ * ‖a‖ * ‖b‖ := by
        calc ‖p.2.2 (D₁ c) (D₁ a) (D₁ b)‖
            ≤ ‖p.2.2 (D₁ c) (D₁ a)‖ * ‖D₁ b‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖p.2.2 (D₁ c)‖ * ‖D₁ a‖) * (‖D₁‖ * ‖b‖) :=
              mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (h_app1 b) (norm_nonneg _)
                (by positivity)
          _ ≤ ((‖p‖ * (‖D₁‖ * ‖c‖)) * (‖D₁‖ * ‖a‖)) * (‖D₁‖ * ‖b‖) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (h_app1 a) (norm_nonneg _)
                (by positivity)) (by positivity)
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul hp3 (h_app1 c) (norm_nonneg _) (norm_nonneg p))
          _ = ‖D₁‖ ^ 3 * ‖p‖ * ‖c‖ * ‖a‖ * ‖b‖ := by ring
      have h_all : ‖p.1 (D₃ c a b) + p.2.1 (D₁ c) (D₂ a b) +
          (p.2.1 (D₁ a) (D₂ c b) + (p.2.1 (D₂ c a) (D₁ b) + p.2.2 (D₁ c) (D₁ a) (D₁ b)))‖ ≤
          ‖p.1 (D₃ c a b)‖ + ‖p.2.1 (D₁ c) (D₂ a b)‖ +
            (‖p.2.1 (D₁ a) (D₂ c b)‖ + (‖p.2.1 (D₂ c a) (D₁ b)‖ + ‖p.2.2 (D₁ c) (D₁ a) (D₁ b)‖)) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
          ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))))
      linarith [h_all, ht1, ht2, ht3, ht4, ht5, show (‖D₃‖ + 3 * ‖D₁‖ * ‖D₂‖ + ‖D₁‖ ^ 3) *
        ‖p‖ * ‖c‖ * ‖a‖ * ‖b‖ = ‖D₃‖ * ‖p‖ * ‖c‖ * ‖a‖ * ‖b‖ +
        3 * (‖D₁‖ * ‖D₂‖ * ‖p‖ * ‖c‖ * ‖a‖ * ‖b‖) + ‖D₁‖ ^ 3 * ‖p‖ * ‖c‖ * ‖a‖ * ‖b‖ by ring])

private lemma thirdCompEvalCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D₁ : E →L[ℝ] E) (D₂ : E →L[ℝ] E →L[ℝ] E) (D₃ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
    (p : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) (c a b : E) :
    thirdCompEvalCLM D₁ D₂ D₃ p c a b =
      p.1 (D₃ c a b) + p.2.1 (D₁ c) (D₂ a b) +
        (p.2.1 (D₁ a) (D₂ c b) + (p.2.1 (D₂ c a) (D₁ b) + p.2.2 (D₁ c) (D₁ a) (D₁ b))) :=
  thirdCompFun_apply D₁ D₂ D₃ p c a b

private lemma hasFDerivAt_fderiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {Φ : E → E} (hΦ : ContDiff ℝ 2 Φ) (x : E) :
    HasFDerivAt (fderiv ℝ (f ∘ Φ))
      (hessCompEvalCLM (fderiv ℝ Φ x) (fderiv ℝ (fderiv ℝ Φ) x)
        (fderiv ℝ f (Φ x), fderiv ℝ (fderiv ℝ f) (Φ x))) x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable one_ne_zero
  have hΦ1 : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hΦ2 : Differentiable ℝ (fderiv ℝ Φ) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hΦ).2.2.differentiable one_ne_zero
  have hfun : fderiv ℝ (f ∘ Φ) = fun y ↦ (fderiv ℝ f (Φ y)).comp (fderiv ℝ Φ y) :=
    funext fun y ↦ ((hf1 (Φ y)).hasFDerivAt.comp y (hΦ1 y).hasFDerivAt).fderiv
  rw [hfun]
  exact ((hf2 (Φ x)).hasFDerivAt.comp x (hΦ1 x).hasFDerivAt).clm_comp (hΦ2 x).hasFDerivAt

private lemma hasFDerivAt_fderiv_fderiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 3 f) {Φ : E → E} (hΦ : ContDiff ℝ 3 Φ) (x : E) :
    HasFDerivAt (fderiv ℝ (fderiv ℝ (f ∘ Φ)))
      (thirdCompEvalCLM (fderiv ℝ Φ x) (fderiv ℝ (fderiv ℝ Φ) x)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x)
        (fderiv ℝ f (Φ x), fderiv ℝ (fderiv ℝ f) (Φ x),
          fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (Φ x))) x := by
  have hf2 : ContDiff ℝ 2 (fderiv ℝ f) := ((contDiff_succ_iff_fderiv (n := 2)).mp hf).2.2
  have hf2d : Differentiable ℝ (fderiv ℝ f) := hf2.differentiable (by norm_num)
  have hf3d : Differentiable ℝ (fderiv ℝ (fderiv ℝ f)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hf2).2.2.differentiable one_ne_zero
  have hΦ1 : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hΦ2 : ContDiff ℝ 2 (fderiv ℝ Φ) := ((contDiff_succ_iff_fderiv (n := 2)).mp hΦ).2.2
  have hΦ2d : Differentiable ℝ (fderiv ℝ Φ) := hΦ2.differentiable (by norm_num)
  have hΦ3d : Differentiable ℝ (fderiv ℝ (fderiv ℝ Φ)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hΦ2).2.2.differentiable one_ne_zero
  have hfun : fderiv ℝ (fderiv ℝ (f ∘ Φ)) = fun y ↦
      ((ContinuousLinearMap.compL ℝ E E ℝ) (fderiv ℝ f (Φ y))).comp
          (fderiv ℝ (fderiv ℝ Φ) y) +
        (((ContinuousLinearMap.compL ℝ E E ℝ).flip) (fderiv ℝ Φ y)).comp
          ((fderiv ℝ (fderiv ℝ f) (Φ y)).comp (fderiv ℝ Φ y)) :=
    funext fun y ↦ (hasFDerivAt_fderiv_comp (hf.of_le (by norm_num))
      (hΦ.of_le (by norm_num)) y).fderiv
  rw [hfun]
  have hc₁ : HasFDerivAt (fun y ↦ (ContinuousLinearMap.compL ℝ E E ℝ) (fderiv ℝ f (Φ y)))
      ((ContinuousLinearMap.compL ℝ E E ℝ).comp ((fderiv ℝ (fderiv ℝ f) (Φ x)).comp (fderiv ℝ Φ x)))
      x :=
    (ContinuousLinearMap.compL ℝ E E ℝ).hasFDerivAt.comp x
      ((hf2d (Φ x)).hasFDerivAt.comp x (hΦ1 x).hasFDerivAt)
  have hd₁ : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ Φ) y)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ Φ)) x) x := (hΦ3d x).hasFDerivAt
  have hp₁ : HasFDerivAt (fun y ↦ (ContinuousLinearMap.compL ℝ E E ℝ).flip (fderiv ℝ Φ y))
      (((ContinuousLinearMap.compL ℝ E E ℝ).flip).comp (fderiv ℝ (fderiv ℝ Φ) x)) x :=
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip).hasFDerivAt.comp x (hΦ2d x).hasFDerivAt
  have hq₁ : HasFDerivAt (fun y ↦ (fderiv ℝ (fderiv ℝ f) (Φ y)).comp (fderiv ℝ Φ y))
      (((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) (fderiv ℝ (fderiv ℝ f) (Φ x))).comp
          (fderiv ℝ (fderiv ℝ Φ) x) +
        (((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)).flip (fderiv ℝ Φ x))).comp
          ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (Φ x)).comp (fderiv ℝ Φ x))) x :=
    ((hf3d (Φ x)).hasFDerivAt.comp x (hΦ1 x).hasFDerivAt).clm_comp (hΦ2d x).hasFDerivAt
  exact ((hc₁.clm_comp hd₁).add (hp₁.clm_comp hq₁)).congr_fderiv
    (by ext c a b; rfl)

/-! ### Section 2: `ulaOp` Derivatives Under the Integral and Contraction Bounds -/

private lemma norm_iteratedFDeriv_comp_ulaMap_le {n m : ℕ} {hm : m ∣ n} {V : GridSpace n → ℝ}
    {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1) (hn : 0 < n)
    {f : GridSpace n → ℝ} (hf : ContDiff ℝ 3 f) {B₁ B₂ B₃ : ℝ}
    (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁) (hf2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B₂)
    (hf3 : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ B₃) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3)
    (x ξ : GridSpace n) :
    ‖iteratedFDeriv ℝ i (fun y ↦ f (ulaMap V h y ξ)) x‖ ≤
      (i.factorial : ℝ) * max 0 (max B₁ (max B₂ B₃)) * (1 + h * L₃ + h * L₄) ^ i := by
  obtain ⟨hVcd, hκ, _, hL3, hL4, _, _, _⟩ := hasUniformBlockHessianDominance_data hV
  let Φ : GridSpace n → GridSpace n := fun y ↦ ulaMap V h y ξ
  let f₀ : GridSpace n → ℝ := fun y ↦ f y - f (Φ x)
  have hf₀ : ContDiff ℝ 3 f₀ := hf.sub contDiff_const
  have hΦ : ContDiff ℝ 3 Φ := contDiff_ulaMap hVcd h ξ
  have heq : iteratedFDeriv ℝ i (fun y ↦ f (Φ y)) x = iteratedFDeriv ℝ i (f₀ ∘ Φ) x := by
    have hfun : f₀ ∘ Φ = fun y ↦ f (Φ y) - f (Φ x) := by ext y; simp [f₀]
    rw [hfun, iteratedFDeriv_sub_const _ _ hi1]
  rw [heq]
  set C : ℝ := max 0 (max B₁ (max B₂ B₃))
  set D : ℝ := 1 + h * L₃ + h * L₄
  have hD1 : 1 ≤ D := by dsimp [D]; linarith [mul_nonneg hh0 hL3, mul_nonneg hh0 hL4]
  have hC : ∀ j, j ≤ i → ‖iteratedFDeriv ℝ j f₀ (Φ x)‖ ≤ C := fun j hj ↦ by
    rcases j with _ | _ | _ | _ | j
    · simp [C, f₀]
    · rw [iteratedFDeriv_sub_const _ _ le_rfl, norm_iteratedFDeriv_one]
      exact (hf1 _).trans (le_trans (le_max_left _ _) (le_max_right 0 _))
    · rw [iteratedFDeriv_sub_const _ _ (by norm_num)]
      exact (hf2 _).trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right 0 _))
    · rw [iteratedFDeriv_sub_const _ _ (by norm_num)]
      exact (hf3 _).trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_right 0 _))
    · omega
  have hD : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j Φ x‖ ≤ D ^ j := fun j hj1 hj ↦ by
    obtain ⟨h2, h3⟩ := iteratedFDeriv_ulaMap_higher_le hV hh0 x ξ
    have h1 : ‖fderiv ℝ Φ x‖ ≤ 1 - h * κ := opNorm_fderiv_ulaMap_le hn hV hh0 hhL x ξ
    rcases j with _ | _ | _ | _ | j
    · omega
    · rw [norm_iteratedFDeriv_one, pow_one]
      exact (h1.trans (by linarith [mul_nonneg hh0 hκ.le])).trans hD1
    · have hD2 : h * L₃ ≤ D := by dsimp [D]; linarith [mul_nonneg hh0 hL4]
      exact h2.trans (hD2.trans (le_self_pow₀ hD1 (by norm_num)))
    · have hD3 : h * L₄ ≤ D := by dsimp [D]; linarith [mul_nonneg hh0 hL3]
      exact h3.trans (hD3.trans (le_self_pow₀ hD1 (by norm_num)))
    · omega
  exact norm_iteratedFDeriv_comp_le hf₀ hΦ (by exact_mod_cast hi3) x hC hD

private lemma continuous_iteratedFDeriv_ulaMap_param {n : ℕ} {V : GridSpace n → ℝ}
    (hV : ContDiff ℝ 4 V) (h : ℝ) {f : GridSpace n → ℝ} (hf : ContDiff ℝ 3 f)
    {i : ℕ} (hi : i ≤ 3) (x : GridSpace n) :
    Continuous (fun ξ : GridSpace n ↦ iteratedFDeriv ℝ i (fun y ↦ f (ulaMap V h y ξ)) x) := by
  have hf1d : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2d : ContDiff ℝ 2 (fderiv ℝ f) := ((contDiff_succ_iff_fderiv (n := 2)).mp hf).2.2
  have hf3d : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hf2d).2.2
  have hf3c : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) :=
    ((contDiff_succ_iff_fderiv (n := 0)).mp hf3d).2.2.continuous
  have hu : Continuous (fun ξ : GridSpace n ↦ ulaMap V h x ξ) :=
    continuous_const.add (continuous_const_smul (Real.sqrt (2 * h)))
  rcases i with _ | _ | _ | _ | i
  · exact (continuousMultilinearCurryFin0 ℝ (GridSpace n) ℝ).symm.continuous.comp
      (hf.continuous.comp hu)
  · have heq : (fun ξ : GridSpace n ↦ iteratedFDeriv ℝ 1 (fun y ↦ f (ulaMap V h y ξ)) x) =
        fun ξ ↦ (continuousMultilinearCurryFin1 ℝ (GridSpace n) ℝ).symm
          ((fderiv ℝ f (ulaMap V h x ξ)).comp (fderiv ℝ (fun y ↦ ulaMap V h y 0) x)) := by
      ext ξ v
      rw [iteratedFDeriv_one_apply]
      have hd := ((contDiff_ulaMap hV h ξ).differentiable (by norm_num) x)
      rw [show (fun y ↦ f (ulaMap V h y ξ)) = f ∘ (fun y ↦ ulaMap V h y ξ) from rfl,
        ((hf1d _).hasFDerivAt.comp x hd.hasFDerivAt).fderiv, fderiv_ulaMap_eq_zero V h ξ]
      rfl
    rw [heq]
    exact (continuousMultilinearCurryFin1 ℝ (GridSpace n) ℝ).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ (GridSpace n) (GridSpace n) ℝ).flip
        (fderiv ℝ (fun y ↦ ulaMap V h y 0) x)).continuous.comp (hf2d.continuous.comp hu))
  · have heq : (fun ξ : GridSpace n ↦ iteratedFDeriv ℝ 2 (fun y ↦ f (ulaMap V h y ξ)) x) =
        fun ξ ↦ hessCLMToMultilinear
          (hessCompEvalCLM (fderiv ℝ (fun y ↦ ulaMap V h y 0) x)
            (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y 0)) x)
            (fderiv ℝ f (ulaMap V h x ξ), fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ))) := by
      ext ξ v
      rw [iteratedFDeriv_two_eq_hessCLMToMultilinear,
        show (fun y ↦ f (ulaMap V h y ξ)) = f ∘ (fun y ↦ ulaMap V h y ξ) from rfl,
        (hasFDerivAt_fderiv_comp (hf.of_le (by norm_num))
          ((contDiff_ulaMap hV h ξ).of_le (by norm_num)) x).fderiv,
        fderiv_ulaMap_eq_zero V h ξ]
    rw [heq]
    exact hessCLMToMultilinear.continuous.comp ((hessCompEvalCLM _ _).continuous.comp
      ((hf2d.continuous.comp hu).prodMk (hf3d.continuous.comp hu)))
  · have heq : (fun ξ : GridSpace n ↦ iteratedFDeriv ℝ 3 (fun y ↦ f (ulaMap V h y ξ)) x) =
        fun ξ ↦ thirdCLMToMultilinear
          (thirdCompEvalCLM (fderiv ℝ (fun y ↦ ulaMap V h y 0) x)
            (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y 0)) x)
            (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y 0))) x)
            (fderiv ℝ f (ulaMap V h x ξ), fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ),
              fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (ulaMap V h x ξ))) := by
      ext ξ v
      rw [show (fun y ↦ f (ulaMap V h y ξ)) = f ∘ (fun y ↦ ulaMap V h y ξ) from rfl,
        iteratedFDeriv_three_eq_thirdCLMToMultilinear (hf.comp (contDiff_ulaMap hV h ξ)) x,
        (hasFDerivAt_fderiv_fderiv_comp hf (contDiff_ulaMap hV h ξ) x).fderiv,
        fderiv_ulaMap_eq_zero V h ξ]
    rw [heq]
    exact thirdCLMToMultilinear.continuous.comp ((thirdCompEvalCLM _ _ _).continuous.comp
      ((hf2d.continuous.comp hu).prodMk ((hf3d.continuous.comp hu).prodMk (hf3c.comp hu))))
  · omega

/-- Smoothness `ContDiff ℝ 3 (ulaOp V h f)` and derivative commutation with the standard Gaussian
integral up to order `3`. -/
theorem ulaOp_contDiff_and_iteratedFDeriv {n m : ℕ} {hm : m ∣ n} {V : GridSpace n → ℝ}
    {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1) (hn : 0 < n)
    {f : GridSpace n → ℝ} (hf : ContDiff ℝ 3 f) {B₁ B₂ B₃ : ℝ}
    (hB1 : 0 ≤ B₁) (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁)
    (hf2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B₂)
    (hf3 : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ B₃) :
    ContDiff ℝ 3 (ulaOp V h f) ∧
      ∀ (i : ℕ), i ≤ 3 → ∀ x,
        iteratedFDeriv ℝ i (ulaOp V h f) x =
          ∫ ξ : GridSpace n, iteratedFDeriv ℝ i (fun y ↦ f (ulaMap V h y ξ)) x
            ∂stdGaussian (GridSpace n) := by
  obtain ⟨hVcd, _, hL2, hL3, hL4, _, _, _⟩ := hasUniformBlockHessianDominance_data hV
  have hf1d : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hTaylor : ∀ x₀ : GridSpace n,
      HasFTaylorSeriesUpToOn 3 (ulaOp V h f)
        (fun x i ↦ ∫ ξ : GridSpace n, iteratedFDeriv ℝ i (fun y ↦ f (ulaMap V h y ξ)) x
          ∂stdGaussian (GridSpace n))
        (ball x₀ 1) := by
    intro x₀
    let C₀ : ℝ := |f 0| + B₁ * (‖x₀‖ + 1 + h * (‖∇ V 0‖ + L₂ * (‖x₀‖ + 1)))
    let C₁ : ℝ := B₁ * Real.sqrt (2 * h)
    let C : ℝ := max 0 (max B₁ (max B₂ B₃))
    let D : ℝ := 1 + h * L₃ + h * L₄
    let bound : ℕ → GridSpace n → ℝ := fun i ξ ↦
      if i = 0 then C₀ + C₁ * ‖ξ‖ else (i.factorial : ℝ) * C * D ^ i
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := bound) isOpen_ball ?_ ?_ ?_ ?_
    · intro x _ i hi
      exact (continuous_iteratedFDeriv_ulaMap_param hVcd h hf
        (by exact_mod_cast hi) x).aestronglyMeasurable
    · refine Eventually.of_forall fun ξ x hx i hi ↦ ?_
      have hi3 : i ≤ 3 := by exact_mod_cast hi
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
          have := mem_ball.mp hx
          have htri := norm_le_norm_sub_add x x₀
          rw [dist_eq_norm] at this; linarith
        have hVgx : ‖∇ V x‖ ≤ ‖∇ V 0‖ + L₂ * (‖x₀‖ + 1) := by
          have := norm_gradient_le_linear_of_blockDominance hV x
          nlinarith
        have hula_norm : ‖ulaMap V h x ξ‖ ≤
            ‖x₀‖ + 1 + h * (‖∇ V 0‖ + L₂ * (‖x₀‖ + 1)) + Real.sqrt (2 * h) * ‖ξ‖ := by
          dsimp [ulaMap]
          calc ‖x - h • ∇ V x + Real.sqrt (2 * h) • ξ‖
              ≤ ‖x - h • ∇ V x‖ + ‖Real.sqrt (2 * h) • ξ‖ := norm_add_le _ _
            _ ≤ (‖x‖ + ‖h • ∇ V x‖) + ‖Real.sqrt (2 * h) • ξ‖ := by
                gcongr; exact norm_sub_le _ _
            _ = ‖x‖ + h * ‖∇ V x‖ + Real.sqrt (2 * h) * ‖ξ‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hh0,
                  Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            _ ≤ ‖x₀‖ + 1 + h * (‖∇ V 0‖ + L₂ * (‖x₀‖ + 1)) + Real.sqrt (2 * h) * ‖ξ‖ := by
                gcongr
        have hdiff : |f (ulaMap V h x ξ) - f 0| ≤ B₁ * ‖ulaMap V h x ξ‖ := by
          simpa [Real.norm_eq_abs, sub_zero] using
            convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf1d z)
              (fun z _ ↦ hf1 z) (mem_univ 0) (mem_univ (ulaMap V h x ξ))
        have htri : |f (ulaMap V h x ξ)| ≤ |f 0| + B₁ * ‖ulaMap V h x ξ‖ := by
          linarith [abs_sub_abs_le_abs_sub (f (ulaMap V h x ξ)) (f 0)]
        have hbd : |f (ulaMap V h x ξ)| ≤ C₀ + C₁ * ‖ξ‖ := by
          have : B₁ * ‖ulaMap V h x ξ‖ ≤
              B₁ * (‖x₀‖ + 1 + h * (‖∇ V 0‖ + L₂ * (‖x₀‖ + 1))) +
                B₁ * Real.sqrt (2 * h) * ‖ξ‖ := by
            nlinarith [mul_le_mul_of_nonneg_left hula_norm hB1]
          dsimp [C₀, C₁]; linarith
        simpa [bound] using hbd
      · simpa [bound, hi0] using norm_iteratedFDeriv_comp_ulaMap_le hV hh0 hhL hn hf hf1 hf2 hf3
          (Nat.pos_of_ne_zero hi0) hi3 x ξ
    · intro i _
      rcases eq_or_ne i 0 with rfl | hi0
      · simp only [bound, ↓reduceIte]
        exact (integrable_const C₀).add ((integrable_norm_pow_stdGaussian 1).const_mul C₁ |>.congr
          (Eventually.of_forall fun ξ ↦ by simp))
      · simp only [bound, hi0, ↓reduceIte]; exact integrable_const _
    · refine Eventually.of_forall fun ξ ↦ ?_
      exact ((hf.comp (contDiff_ulaMap hVcd h ξ)).ftaylorSeries).hasFTaylorSeriesUpToOn (ball x₀ 1)
  have hcd_loc : ∀ x₀, ContDiffOn ℝ 3 (ulaOp V h f) (ball x₀ 1) :=
    fun x₀ ↦ (hTaylor x₀).contDiffOn
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦
    (hcd_loc x).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)), fun i hi x ↦ ?_⟩
  have hEq := (hTaylor x).eq_iteratedFDerivWithin_of_uniqueDiffOn (mod_cast hi)
    isOpen_ball.uniqueDiffOn (mem_ball_self zero_lt_one)
  rw [iteratedFDerivWithin_of_isOpen i isOpen_ball (mem_ball_self zero_lt_one)] at hEq
  exact hEq.symm

private lemma ulaOp_fderiv_eq_integral {n m : ℕ} {hm : m ∣ n} {V : GridSpace n → ℝ}
    {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1) (hn : 0 < n)
    {f : GridSpace n → ℝ} (hf : ContDiff ℝ 3 f) {B₁ B₂ B₃ : ℝ}
    (hB1 : 0 ≤ B₁) (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁)
    (hf2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B₂) (hf3 : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ B₃)
    (x v : GridSpace n) :
    fderiv ℝ (ulaOp V h f) x v =
      ∫ ξ : GridSpace n, fderiv ℝ f (ulaMap V h x ξ) (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x v)
        ∂stdGaussian (GridSpace n) := by
  obtain ⟨hVcd, _⟩ := hasUniformBlockHessianDominance_data hV
  have hf1d : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨_, hderiv⟩ := ulaOp_contDiff_and_iteratedFDeriv hV hh0 hhL hn hf hB1 hf1 hf2 hf3
  have hint : Integrable (fun ξ : GridSpace n ↦ iteratedFDeriv ℝ 1 (fun y ↦ f (ulaMap V h y ξ)) x)
      (stdGaussian (GridSpace n)) :=
    Integrable.of_bound
      (continuous_iteratedFDeriv_ulaMap_param hVcd h hf (by norm_num) x).aestronglyMeasurable
      _ (Eventually.of_forall (norm_iteratedFDeriv_comp_ulaMap_le hV hh0 hhL hn hf hf1 hf2 hf3
        le_rfl (by norm_num) x))
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ GridSpace n) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ GridSpace n) ℝ ![v]
  have h1 : fderiv ℝ (ulaOp V h f) x v = ev (iteratedFDeriv ℝ 1 (ulaOp V h f) x) := by
    simp [ev, iteratedFDeriv_one_apply]
  rw [h1, hderiv 1 (by norm_num) x, ← ev.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have hd := ((contDiff_ulaMap hVcd h ξ).differentiable (by norm_num) x)
  change iteratedFDeriv ℝ 1 (fun y ↦ f (ulaMap V h y ξ)) x ![v] = _
  rw [iteratedFDeriv_one_apply,
    show (fun y ↦ f (ulaMap V h y ξ)) = f ∘ (fun y ↦ ulaMap V h y ξ) from rfl,
    ((hf1d _).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  rfl

/-- Single-step ULA blockwise gradient contraction bound against comparison matrix `M`. -/
theorem ulaOp_block_grad_le {n m : ℕ} {hm : m ∣ n} (hn : 0 < n)
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {M : Matrix (Fin (n / m) × Fin (n / m)) (Fin (n / m) × Fin (n / m)) ℝ} (hMsym : M.IsSymm)
    (hMdiag : ∀ j, κ ≤ M j j ∧ M j j ≤ L₂)
    (hdiag : ∀ x j (u : GridSpace m),
      M j j * ‖u‖ ^ 2 ≤ ⟪u, imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm j u))⟫_ℝ)
    (hoff : ∀ x j k, j ≠ k → ∀ (u : GridSpace m),
      ‖imageBlock hm j (fderiv ℝ (∇ V) x (embedImageBlock hm k u))‖ ≤ M j k * ‖u‖)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1)
    {f : GridSpace n → ℝ} (hf : ContDiff ℝ 3 f)
    {g : Fin (n / m) × Fin (n / m) → ℝ} (hg_nn : ∀ j, 0 ≤ g j)
    (hg_blk : ∀ x j, ‖imageBlock hm j (∇ f x)‖ ≤ g j)
    {B₂ B₃ : ℝ} (hf2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B₂)
    (hf3 : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ B₃)
    (x : GridSpace n) (j : Fin (n / m) × Fin (n / m)) :
    ‖imageBlock hm j (∇ (ulaOp V h f) x)‖ ≤
      (1 - h * M j j) * g j + ∑ k ∈ Finset.univ.erase j, h * M k j * g k := by
  have hG_nn : 0 ≤ ∑ k, g k := Finset.sum_nonneg fun k _ ↦ hg_nn k
  have hf1 : ∀ z, ‖fderiv ℝ f z‖ ≤ ∑ k, g k := fun z ↦ by
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]
    calc ‖∇ f z‖ = ‖∑ k, embedImageBlock hm k (imageBlock hm k (∇ f z))‖ := by
          rw [sum_embedImageBlock_imageBlock]
      _ ≤ ∑ k, ‖embedImageBlock hm k (imageBlock hm k (∇ f z))‖ := norm_sum_le _ _
      _ = ∑ k, ‖imageBlock hm k (∇ f z)‖ := by simp [norm_embedImageBlock]
      _ ≤ ∑ k, g k := Finset.sum_le_sum fun k _ ↦ hg_blk z k
  have hinner : ∀ u : GridSpace m,
      |⟪u, imageBlock hm j (∇ (ulaOp V h f) x)⟫_ℝ| ≤
        ((1 - h * M j j) * g j + ∑ k ∈ Finset.univ.erase j, h * M k j * g k) * ‖u‖ := by
    intro u
    rw [← inner_embedImageBlock_left hm j u, real_inner_comm, inner_gradient_left]
    rw [ulaOp_fderiv_eq_integral hV hh0 hhL hn hf hG_nn hf1 hf2 hf3 x (embedImageBlock hm j u)]
    have hM_nn : 0 ≤ 1 - h * M j j := by have := (hMdiag j).2; nlinarith
    have hint_bd : ∀ ξ : GridSpace n,
        |fderiv ℝ f (ulaMap V h x ξ)
          (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x (embedImageBlock hm j u))| ≤
        ((1 - h * M j j) * g j + ∑ k ∈ Finset.univ.erase j, h * M k j * g k) * ‖u‖ := fun ξ ↦ by
      let w : GridSpace n := fderiv ℝ (fun y ↦ ulaMap V h y ξ) x (embedImageBlock hm j u)
      have heq : fderiv ℝ f (ulaMap V h x ξ) w =
          ∑ k, ⟪imageBlock hm k (∇ f (ulaMap V h x ξ)), imageBlock hm k w⟫_ℝ := by
        rw [← inner_gradient_left, ← inner_eq_sum_inner_imageBlock hm]
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ k,
          |⟪imageBlock hm k (∇ f (ulaMap V h x ξ)), imageBlock hm k w⟫_ℝ| ≤
            (if k = j then (1 - h * M j j) * g j else h * M k j * g k) * ‖u‖ := fun k ↦ by
        refine (abs_real_inner_le_norm _ _).trans ?_
        by_cases hkj : k = j
        · subst hkj; simp only [↓reduceIte]
          have hblk := opNorm_diag_block_ulaMap_le hV hdiag hh0 hhL x ξ k hM_nn
          have hw : ‖imageBlock hm k w‖ ≤ (1 - h * M k k) * ‖u‖ :=
            (ContinuousLinearMap.le_opNorm ((imageBlock hm k).comp
              ((fderiv ℝ (fun y ↦ ulaMap V h y ξ) x).comp (embedImageBlock hm k))) u).trans
              (mul_le_mul_of_nonneg_right hblk (norm_nonneg _))
          calc ‖imageBlock hm k (∇ f (ulaMap V h x ξ))‖ * ‖imageBlock hm k w‖
              ≤ g k * ((1 - h * M k k) * ‖u‖) :=
                mul_le_mul (hg_blk _ k) hw (norm_nonneg _) (hg_nn k)
            _ = (1 - h * M k k) * g k * ‖u‖ := by ring
        · simp only [hkj, ↓reduceIte]
          have hblk := opNorm_offdiag_block_ulaMap_le hV hMsym hoff hh0 x ξ hkj
          have hsym : M j k = M k j := by
            simpa [Matrix.transpose_apply] using congr_fun (congr_fun hMsym k) j
          have hw : ‖imageBlock hm k w‖ ≤ h * M k j * ‖u‖ := by
            rw [← hsym]
            exact (ContinuousLinearMap.le_opNorm ((imageBlock hm k).comp
              ((fderiv ℝ (fun y ↦ ulaMap V h y ξ) x).comp (embedImageBlock hm j))) u).trans
              (mul_le_mul_of_nonneg_right hblk (norm_nonneg _))
          calc ‖imageBlock hm k (∇ f (ulaMap V h x ξ))‖ * ‖imageBlock hm k w‖
              ≤ g k * (h * M k j * ‖u‖) :=
                mul_le_mul (hg_blk _ k) hw (norm_nonneg _) (hg_nn k)
            _ = h * M k j * g k * ‖u‖ := by ring
      calc ∑ k, |⟪imageBlock hm k (∇ f (ulaMap V h x ξ)), imageBlock hm k w⟫_ℝ|
          ≤ ∑ k, (if k = j then (1 - h * M j j) * g j else h * M k j * g k) * ‖u‖ :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k, if k = j then (1 - h * M j j) * g j else h * M k j * g k) * ‖u‖ := by
            rw [← Finset.sum_mul]
        _ = ((1 - h * M j j) * g j + ∑ k ∈ Finset.univ.erase j, h * M k j * g k) * ‖u‖ := by
            congr 1; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [↓reduceIte]; congr 1
            exact Finset.sum_congr rfl fun k hk ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hk).1
    refine abs_integral_le_integral_abs.trans ?_
    have hint : Integrable (fun ξ : GridSpace n ↦ |fderiv ℝ f (ulaMap V h x ξ)
        (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x (embedImageBlock hm j u))|)
        (stdGaussian (GridSpace n)) := by
      have hf2c : Continuous (fderiv ℝ f) :=
        ((contDiff_succ_iff_fderiv (n := 2)).mp hf).2.2.continuous
      have hu : Continuous (fun ξ : GridSpace n ↦ ulaMap V h x ξ) :=
        continuous_const.add (continuous_const_smul (Real.sqrt (2 * h)))
      have hcont : Continuous (fun ξ : GridSpace n ↦ |fderiv ℝ f (ulaMap V h x ξ)
          (fderiv ℝ (fun y ↦ ulaMap V h y 0) x (embedImageBlock hm j u))|) :=
        (((ContinuousLinearMap.apply ℝ ℝ
          (fderiv ℝ (fun y ↦ ulaMap V h y 0) x (embedImageBlock hm j u))).continuous.comp
          (hf2c.comp hu)).abs)
      have heq_pt : ∀ ξ : GridSpace n,
          |fderiv ℝ f (ulaMap V h x ξ)
            (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x (embedImageBlock hm j u))| =
          |fderiv ℝ f (ulaMap V h x ξ)
            (fderiv ℝ (fun y ↦ ulaMap V h y 0) x (embedImageBlock hm j u))| := fun ξ ↦ by
        rw [fderiv_ulaMap_eq_zero V h ξ]
      rw [show (fun ξ : GridSpace n ↦ |fderiv ℝ f (ulaMap V h x ξ)
            (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x (embedImageBlock hm j u))|) =
          fun ξ ↦ |fderiv ℝ f (ulaMap V h x ξ)
            (fderiv ℝ (fun y ↦ ulaMap V h y 0) x (embedImageBlock hm j u))| from funext heq_pt]
      exact Integrable.of_bound hcont.aestronglyMeasurable _ (Eventually.of_forall fun ξ ↦ by
        rw [← heq_pt ξ, Real.norm_eq_abs, abs_abs]; exact hint_bd ξ)
    calc ∫ ξ : GridSpace n, |fderiv ℝ f (ulaMap V h x ξ)
          (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x (embedImageBlock hm j u))| ∂stdGaussian (GridSpace n)
        ≤ ∫ _ : GridSpace n,
            ((1 - h * M j j) * g j + ∑ k ∈ Finset.univ.erase j, h * M k j * g k) * ‖u‖
            ∂stdGaussian (GridSpace n) :=
          integral_mono hint (integrable_const _) hint_bd
      _ = ((1 - h * M j j) * g j + ∑ k ∈ Finset.univ.erase j, h * M k j * g k) * ‖u‖ := by simp
  have hB_nn : 0 ≤ (1 - h * M j j) * g j + ∑ k ∈ Finset.univ.erase j, h * M k j * g k := by
    have hM_nn : 0 ≤ 1 - h * M j j := by have := (hMdiag j).2; nlinarith
    refine add_nonneg (mul_nonneg hM_nn (hg_nn j)) (Finset.sum_nonneg fun k hk ↦ ?_)
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hsym : M j k = M k j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hMsym k) j
    have hMkj : 0 ≤ M k j := by rw [← hsym]; exact compMat_offdiag_nonneg hoff hkj.symm
    exact mul_nonneg (mul_nonneg hh0 hMkj) (hg_nn k)
  by_cases hz : imageBlock hm j (∇ (ulaOp V h f) x) = 0
  · rw [hz, norm_zero]; exact hB_nn
  · have hpos : 0 < ‖imageBlock hm j (∇ (ulaOp V h f) x)‖ := norm_pos_iff.mpr hz
    have hself := hinner (imageBlock hm j (∇ (ulaOp V h f) x))
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hself
    exact le_of_mul_le_mul_right hself hpos

/-- Sharp single-step second-derivative propagation bound under `ulaOp`. -/
theorem ulaOp_hess_norm_le {n m : ℕ} {hm : m ∣ n} (hn : 0 < n)
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1)
    {f : GridSpace n → ℝ} (hf : ContDiff ℝ 3 f)
    {B₁ B₂ B₃ : ℝ} (hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂)
    (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁) (hf2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B₂)
    (hf3 : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ B₃) (x : GridSpace n) :
    ‖iteratedFDeriv ℝ 2 (ulaOp V h f) x‖ ≤ (1 - h * κ) * B₂ + h * L₃ * B₁ := by
  obtain ⟨hVcd, hκ, _, _, _, _, _, _⟩ := hasUniformBlockHessianDominance_data hV
  obtain ⟨_, hderiv⟩ := ulaOp_contDiff_and_iteratedFDeriv hV hh0 hhL hn hf hB1 hf1 hf2 hf3
  rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two]
  have hκ_le : h * κ ≤ 1 := mul_kappa_le_one hn hV hh0 hhL
  have h1κ_nn : 0 ≤ 1 - h * κ := by linarith
  have hL3 : 0 ≤ L₃ := (hasUniformBlockHessianDominance_data hV).2.2.2.1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ GridSpace n) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ GridSpace n) ℝ ![a, b]
  have hint : Integrable (fun ξ : GridSpace n ↦ iteratedFDeriv ℝ 2 (fun y ↦ f (ulaMap V h y ξ)) x)
      (stdGaussian (GridSpace n)) :=
    Integrable.of_bound
      (continuous_iteratedFDeriv_ulaMap_param hVcd h hf (by norm_num) x).aestronglyMeasurable
      _ (Eventually.of_forall (norm_iteratedFDeriv_comp_ulaMap_le hV hh0 hhL hn hf hf1 hf2 hf3
        (by norm_num) (by norm_num) x))
  have h2eq : fderiv ℝ (fderiv ℝ (ulaOp V h f)) x a b =
      ∫ ξ : GridSpace n,
        (fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ)
            (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x a)
            (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b) +
          fderiv ℝ f (ulaMap V h x ξ)
            (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x a b))
        ∂stdGaussian (GridSpace n) := by
    have h1 : fderiv ℝ (fderiv ℝ (ulaOp V h f)) x a b =
        ev (iteratedFDeriv ℝ 2 (ulaOp V h f) x) := by
      simp [ev, iteratedFDeriv_two_apply]
    rw [h1, hderiv 2 (by norm_num) x, ← ev.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    change iteratedFDeriv ℝ 2 (fun y ↦ f (ulaMap V h y ξ)) x ![a, b] = _
    rw [iteratedFDeriv_two_apply,
      show (fun y ↦ f (ulaMap V h y ξ)) = f ∘ (fun y ↦ ulaMap V h y ξ) from rfl,
      (hasFDerivAt_fderiv_comp (hf.of_le (by norm_num))
        ((contDiff_ulaMap hVcd h ξ).of_le (by norm_num)) x).fderiv]
    change fderiv ℝ f (ulaMap V h x ξ) (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x a b) +
      fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ) (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x a)
        (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b) = _
    ring
  rw [h2eq]
  have hpt : ∀ ξ : GridSpace n,
      ‖fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ)
          (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x a)
          (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b) +
        fderiv ℝ f (ulaMap V h x ξ)
          (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x a b)‖ ≤
      ((1 - h * κ) * B₂ + h * L₃ * B₁) * ‖a‖ * ‖b‖ := fun ξ ↦ by
    have hD1 := opNorm_fderiv_ulaMap_le hn hV hh0 hhL x ξ
    have hD2 := (iteratedFDeriv_ulaMap_higher_le hV hh0 x ξ).1
    rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two] at hD2
    have hterm1 : ‖fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ)
        (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x a)
        (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b)‖ ≤
        (1 - h * κ) * B₂ * ‖a‖ * ‖b‖ := by
      have h1κ_le : 1 - h * κ ≤ 1 := by linarith [mul_nonneg hh0 hκ.le]
      calc ‖fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ) _ _‖
          ≤ ‖fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ) _‖ *
              ‖fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ)‖ *
              ‖fderiv ℝ (fun y ↦ ulaMap V h y ξ) x a‖) *
              ‖fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (B₂ * ((1 - h * κ) * ‖a‖)) * ((1 - h * κ) * ‖b‖) := by
            have h2 :=
              norm_fderiv_fderiv_eq_iteratedFDeriv_two f (ulaMap V h x ξ) ▸ hf2 (ulaMap V h x ξ)
            have ha := (ContinuousLinearMap.le_opNorm _ a).trans
              (mul_le_mul_of_nonneg_right hD1 (norm_nonneg a))
            have hb := (ContinuousLinearMap.le_opNorm _ b).trans
              (mul_le_mul_of_nonneg_right hD1 (norm_nonneg b))
            gcongr
        _ = (1 - h * κ) ^ 2 * B₂ * ‖a‖ * ‖b‖ := by ring
        _ ≤ (1 - h * κ) * B₂ * ‖a‖ * ‖b‖ := by
            have hsq : (1 - h * κ) ^ 2 ≤ 1 - h * κ := by nlinarith
            gcongr
    have hterm2 : ‖fderiv ℝ f (ulaMap V h x ξ)
        (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x a b)‖ ≤
        h * L₃ * B₁ * ‖a‖ * ‖b‖ := by
      calc ‖fderiv ℝ f (ulaMap V h x ξ) _‖
          ≤ ‖fderiv ℝ f (ulaMap V h x ξ)‖ *
              ‖fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x a b‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ B₁ * ((h * L₃ * ‖a‖) * ‖b‖) := by
            refine mul_le_mul (hf1 _) ?_ (norm_nonneg _) hB1
            calc ‖fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x a b‖
                ≤ ‖fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x a‖ * ‖b‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x‖ * ‖a‖) * ‖b‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ (h * L₃ * ‖a‖) * ‖b‖ := by gcongr
        _ = h * L₃ * B₁ * ‖a‖ * ‖b‖ := by ring
    exact (norm_add_le _ _).trans (by linarith)
  calc ‖∫ ξ : GridSpace n, _ ∂stdGaussian (GridSpace n)‖
      ≤ ∫ ξ : GridSpace n, ‖_‖ ∂stdGaussian (GridSpace n) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : GridSpace n, ((1 - h * κ) * B₂ + h * L₃ * B₁) * ‖a‖ * ‖b‖
          ∂stdGaussian (GridSpace n) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
          (Eventually.of_forall hpt)
    _ = ((1 - h * κ) * B₂ + h * L₃ * B₁) * ‖a‖ * ‖b‖ := by simp

/-- Sharp single-step third-derivative propagation bound under `ulaOp`. -/
theorem ulaOp_third_norm_le {n m : ℕ} {hm : m ∣ n} (hn : 0 < n)
    {V : GridSpace n → ℝ} {κ L₂ L₃ L₄ : ℝ} (hV : HasUniformBlockHessianDominance hm V κ L₂ L₃ L₄)
    {h : ℝ} (hh0 : 0 ≤ h) (hhL : h * L₂ ≤ 1)
    {f : GridSpace n → ℝ} (hf : ContDiff ℝ 3 f)
    {B₁ B₂ B₃ : ℝ} (hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂) (hB3 : 0 ≤ B₃)
    (hf1 : ∀ x, ‖fderiv ℝ f x‖ ≤ B₁) (hf2 : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ B₂)
    (hf3 : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ B₃) (x : GridSpace n) :
    ‖iteratedFDeriv ℝ 3 (ulaOp V h f) x‖ ≤
      (1 - h * κ) * B₃ + h * (3 * L₃ * B₂ + L₄ * B₁) := by
  obtain ⟨hVcd, hκ, _, hL3, hL4, _, _, _⟩ := hasUniformBlockHessianDominance_data hV
  obtain ⟨hcd, hderiv⟩ := ulaOp_contDiff_and_iteratedFDeriv hV hh0 hhL hn hf hB1 hf1 hf2 hf3
  rw [← norm_fderiv_third_eq_iteratedFDeriv_three hcd x]
  have hκ_le : h * κ ≤ 1 := mul_kappa_le_one hn hV hh0 hhL
  have h1κ_nn : 0 ≤ 1 - h * κ := by linarith
  have h1κ_le : 1 - h * κ ≤ 1 := by linarith [mul_nonneg hh0 hκ.le]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ ?_
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ GridSpace n) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ GridSpace n) ℝ ![c, a, b]
  have hint : Integrable (fun ξ : GridSpace n ↦ iteratedFDeriv ℝ 3 (fun y ↦ f (ulaMap V h y ξ)) x)
      (stdGaussian (GridSpace n)) :=
    Integrable.of_bound
      (continuous_iteratedFDeriv_ulaMap_param hVcd h hf le_rfl x).aestronglyMeasurable
      _ (Eventually.of_forall (norm_iteratedFDeriv_comp_ulaMap_le hV hh0 hhL hn hf hf1 hf2 hf3
        (by norm_num) le_rfl x))
  have h3eq : fderiv ℝ (fderiv ℝ (fderiv ℝ (ulaOp V h f))) x c a b =
      ∫ ξ : GridSpace n,
        thirdCompEvalCLM (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x)
          (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ))) x)
          (fderiv ℝ f (ulaMap V h x ξ), fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ),
            fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (ulaMap V h x ξ)) c a b
        ∂stdGaussian (GridSpace n) := by
    have h1 : fderiv ℝ (fderiv ℝ (fderiv ℝ (ulaOp V h f))) x c a b =
        ev (iteratedFDeriv ℝ 3 (ulaOp V h f) x) :=
      (congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ GridSpace n) ℝ ↦
        T ![c, a, b]) (iteratedFDeriv_three_eq_thirdCLMToMultilinear hcd x)).symm
    rw [h1, hderiv 3 le_rfl x, ← ev.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have heq := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ GridSpace n) ℝ ↦
      T ![c, a, b]) (iteratedFDeriv_three_eq_thirdCLMToMultilinear
      (hf.comp (contDiff_ulaMap hVcd h ξ)) x)
    change iteratedFDeriv ℝ 3 (fun y ↦ f (ulaMap V h y ξ)) x ![c, a, b] =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ f (ulaMap V h y ξ)))) x c a b at heq
    change iteratedFDeriv ℝ 3 (fun y ↦ f (ulaMap V h y ξ)) x ![c, a, b] = _
    rw [heq,
      show (fun y ↦ f (ulaMap V h y ξ)) = f ∘ (fun y ↦ ulaMap V h y ξ) from rfl,
      (hasFDerivAt_fderiv_fderiv_comp hf (contDiff_ulaMap hVcd h ξ) x).fderiv]
  rw [h3eq]
  have hpt : ∀ ξ : GridSpace n,
      ‖thirdCompEvalCLM (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x)
          (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ))) x)
          (fderiv ℝ f (ulaMap V h x ξ), fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ),
            fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (ulaMap V h x ξ)) c a b‖ ≤
        ((1 - h * κ) * B₃ + h * (3 * L₃ * B₂ + L₄ * B₁)) * ‖c‖ * ‖a‖ * ‖b‖ := fun ξ ↦ by
    have hD1 := opNorm_fderiv_ulaMap_le hn hV hh0 hhL x ξ
    obtain ⟨hD2, hD3⟩ := iteratedFDeriv_ulaMap_higher_le hV hh0 x ξ
    rw [← norm_fderiv_fderiv_eq_iteratedFDeriv_two] at hD2
    rw [← norm_fderiv_third_eq_iteratedFDeriv_three (contDiff_ulaMap hVcd h ξ) x] at hD3
    have hdf2 := norm_fderiv_fderiv_eq_iteratedFDeriv_two f (ulaMap V h x ξ) ▸ hf2 (ulaMap V h x ξ)
    have hdf3 :=
      norm_fderiv_third_eq_iteratedFDeriv_three hf (ulaMap V h x ξ) ▸ hf3 (ulaMap V h x ξ)
    have happ1 : ∀ u, ‖fderiv ℝ (fun y ↦ ulaMap V h y ξ) x u‖ ≤ (1 - h * κ) * ‖u‖ := fun u ↦
      (ContinuousLinearMap.le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hD1 (norm_nonneg u))
    have happ1_le : ∀ u, ‖fderiv ℝ (fun y ↦ ulaMap V h y ξ) x u‖ ≤ ‖u‖ := fun u ↦
      (happ1 u).trans (mul_le_of_le_one_left (norm_nonneg u) h1κ_le)
    have happ2 : ∀ u v, ‖fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x u v‖ ≤
        h * L₃ * ‖u‖ * ‖v‖ := fun u v ↦
      (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ u).trans
          (mul_le_mul_of_nonneg_right hD2 (norm_nonneg u))) (norm_nonneg v))
    have happ3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ))) x c a b‖ ≤
        h * L₄ * ‖c‖ * ‖a‖ * ‖b‖ :=
      (ContinuousLinearMap.le_opNorm _ b).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ a).trans
          (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ c).trans
            (mul_le_mul_of_nonneg_right hD3 (norm_nonneg c))) (norm_nonneg a))) (norm_nonneg b))
    rw [thirdCompEvalCLM_apply]
    have ht1 : ‖fderiv ℝ f (ulaMap V h x ξ)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ))) x c a b)‖ ≤
        h * L₄ * B₁ * ‖c‖ * ‖a‖ * ‖b‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hf1 _) happ3 (norm_nonneg _) hB1)).trans_eq (by ring)
    have ht2 : ‖fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ)
        (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x c)
        (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x a b)‖ ≤
        h * L₃ * B₂ * ‖c‖ * ‖a‖ * ‖b‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hdf2 (happ1_le c) (norm_nonneg _) hB2)) (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_left (happ2 a b) (by positivity)).trans_eq (by ring))
    have ht3 : ‖fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ)
        (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x a)
        (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x c b)‖ ≤
        h * L₃ * B₂ * ‖c‖ * ‖a‖ * ‖b‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hdf2 (happ1_le a) (norm_nonneg _) hB2)) (norm_nonneg _))).trans
        ((mul_le_mul_of_nonneg_left (happ2 c b) (by positivity)).trans_eq (by ring))
    have ht4 : ‖fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ)
        (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x c a)
        (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b)‖ ≤
        h * L₃ * B₂ * ‖c‖ * ‖a‖ * ‖b‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hdf2 (happ2 c a) (norm_nonneg _) hB2)) (happ1_le b)
            (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have ht5 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (ulaMap V h x ξ)
        (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x c)
        (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x a)
        (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b)‖ ≤
        (1 - h * κ) * B₃ * ‖c‖ * ‖a‖ * ‖b‖ := by
      have hc3 : (1 - h * κ) ^ 3 ≤ 1 - h * κ := by nlinarith [sq_nonneg (1 - h * κ)]
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (ulaMap V h x ξ) _ _ _‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (ulaMap V h x ξ) _ _‖ *
              ‖fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (ulaMap V h x ξ) _‖ *
              ‖fderiv ℝ (fun y ↦ ulaMap V h y ξ) x a‖) *
              ‖fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((B₃ * ((1 - h * κ) * ‖c‖)) * ((1 - h * κ) * ‖a‖)) * ((1 - h * κ) * ‖b‖) := by
            have h3a := happ1 a; have h3b := happ1 b; have h3c := happ1 c
            gcongr; exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hdf3 h3c (norm_nonneg _) hB3)
        _ = (1 - h * κ) ^ 3 * B₃ * ‖c‖ * ‖a‖ * ‖b‖ := by ring
        _ ≤ (1 - h * κ) * B₃ * ‖c‖ * ‖a‖ * ‖b‖ := by gcongr
    have h_all : ‖_ + _ + (_ + (_ + _))‖ ≤
        ‖fderiv ℝ f (ulaMap V h x ξ)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ))) x c a b)‖ +
        ‖fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ) (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x c)
          (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x a b)‖ +
        (‖fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ) (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x a)
          (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x c b)‖ +
        (‖fderiv ℝ (fderiv ℝ f) (ulaMap V h x ξ)
          (fderiv ℝ (fderiv ℝ (fun y ↦ ulaMap V h y ξ)) x c a)
          (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b)‖ +
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (ulaMap V h x ξ)
          (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x c)
          (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x a)
          (fderiv ℝ (fun y ↦ ulaMap V h y ξ) x b)‖)) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
        ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))))
    linarith [h_all, ht1, ht2, ht3, ht4, ht5]
  calc ‖∫ ξ : GridSpace n, _ ∂stdGaussian (GridSpace n)‖
      ≤ ∫ ξ : GridSpace n, ‖_‖ ∂stdGaussian (GridSpace n) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : GridSpace n,
          ((1 - h * κ) * B₃ + h * (3 * L₃ * B₂ + L₄ * B₁)) * ‖c‖ * ‖a‖ * ‖b‖
          ∂stdGaussian (GridSpace n) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
          (Eventually.of_forall hpt)
    _ = ((1 - h * κ) * B₃ + h * (3 * L₃ * B₂ + L₄ * B₁)) * ‖c‖ * ‖a‖ * ‖b‖ := by simp

end Papers.arxiv_2409_09810
