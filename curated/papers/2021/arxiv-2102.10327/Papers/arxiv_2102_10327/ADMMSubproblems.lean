module

/- Source paper attribution (adapted work):
Title: Graph Laplacian for image deblurring
Authors: Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
Source: arXiv:2102.10327 (v1), https://arxiv.org/abs/2102.10327
Copyright: Copyright (c) 2021 Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.LSQR
public import PaperLib.Optimization.ADMM.Basic
public import Papers.arxiv_2102_10327.TikhonovGCV

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Variational Deblurring Model, ADMM Subproblem Closed Forms, and LSQR Equivalence

Formalization of the nonnegatively constrained $\ell^2$-$\ell^1$ image deblurring model
(``), the four-variable splitting reformulation (``), the
closed-form ADMM subproblem minimizers via soft-thresholding and nonnegative orthant projection,
the stacked least-squares / LSQR equivalence (``, ``), and the
augmented Lagrangian multiplier-sign erratum from Section 3 (``) of Bianchi,
Buccini, Donatelli, and Randazzo, *Graph Laplacian for image deblurring* (`arXiv:2102.10327v1`).

## Main declarations

- **Primal $\ell^2$-$\ell^1$ variational model & existence**:
  `Papers.arxiv_2102_10327.l1NormVec`, `Papers.arxiv_2102_10327.l1NormVec_eq_norm`,
  `Papers.arxiv_2102_10327.euclidNormSq`, `Papers.arxiv_2102_10327.euclidNormSq_eq_norm_sq`,
  `Papers.arxiv_2102_10327.deblurModelObj`, `Papers.arxiv_2102_10327.nonnegCone`,
  `Papers.arxiv_2102_10327.IsDeblurModelMin`,
  `Papers.arxiv_2102_10327.convexOn_deblurModelObj`,
  `Papers.arxiv_2102_10327.exists_isDeblurModelMin`,
  `Papers.arxiv_2102_10327.exists_isDeblurModelMin_algo1`.
- **Variable splitting (``)**:
  `Papers.arxiv_2102_10327.nonnegConeIndicator`, `Papers.arxiv_2102_10327.splitObj`,
  `Papers.arxiv_2102_10327.IsSplitFeasible`, `Papers.arxiv_2102_10327.IsSplitMin`,
  `Papers.arxiv_2102_10327.isDeblurModelMin_iff_isSplitMin`.
- **Soft-thresholding & nonnegative projection**:
  `Papers.arxiv_2102_10327.realSign`, `Papers.arxiv_2102_10327.softThresholdScalar`,
  `Papers.arxiv_2102_10327.softThresholdScalar_eq_sign_mul_max`,
  `Papers.arxiv_2102_10327.softThreshold`,
  `Papers.arxiv_2102_10327.softThreshold_isUniqueMin`,
  `Papers.arxiv_2102_10327.nonnegProj`, `Papers.arxiv_2102_10327.nonnegProj_isUniqueMin`.
- **Closed-form ADMM updates & LSQR equivalence**:
  `Papers.arxiv_2102_10327.admmXMatrix`, `Papers.arxiv_2102_10327.posDef_admmXMatrix`,
  `Papers.arxiv_2102_10327.admmXUpdate`, `Papers.arxiv_2102_10327.admmXUpdate_isUniqueMin`,
  `Papers.arxiv_2102_10327.admmXUpdate_spectral_eq`,
  `Papers.arxiv_2102_10327.admmZUpdate`, `Papers.arxiv_2102_10327.admmZUpdate_isUniqueMin`,
  `Papers.arxiv_2102_10327.admmYMatrix`, `Papers.arxiv_2102_10327.posDef_admmYMatrix`,
  `Papers.arxiv_2102_10327.admmYUpdate`, `Papers.arxiv_2102_10327.admmYUpdate_isUniqueMin`,
  `Papers.arxiv_2102_10327.stackedLaplacianMatrix`, `Papers.arxiv_2102_10327.stackedLsqrRHS`,
  `Papers.arxiv_2102_10327.admmYUpdate_isUniqueLeastSquares`,
  `Papers.arxiv_2102_10327.lsqrYUpdate_krylov_and_finite_conv`,
  `Papers.arxiv_2102_10327.lsqrYUpdate_isLeast_krylov`,
  `Papers.arxiv_2102_10327.lsqrYUpdate_eq_cgIterate`,
  `Papers.arxiv_2102_10327.lsqrYUpdate_condNumber_bound`,
  `Papers.arxiv_2102_10327.admmWUpdate`, `Papers.arxiv_2102_10327.admmWUpdate_isUniqueMin`.
- **Augmented Lagrangian multiplier-sign disproof**:
  `Papers.arxiv_2102_10327.erratum3_negSignAugLagrangian_xMin_shift`.

## Source correspondence

`final_arxiv.tex` (`arXiv:2102.10327v1`, ``):
L449–451 (``), L454–481 (``), L482–563 (ADMM subproblem
closed forms via `softThreshold` and `nonnegProj`), and L565–585 (``,
``, and Krylov / LSQR equivalence).

## Formalization Notes

1. L484 and L543–546 write $-\langle \boldsymbol{\lambda}, r \rangle$ instead of
   $+\langle \boldsymbol{\lambda}, r \rangle$ in the augmented Lagrangian (along with $\rho_2$ in
   L544 and $L_\omega \mathbf{z}^{(k+1)} - \mathbf{y}$ in L545), which shifts the
   $\mathbf{x}$-subproblem RHS by $+2(\boldsymbol{\lambda}_1 + \boldsymbol{\lambda}_3)$ relative to
   L553 (`erratum3_negSignAugLagrangian_xMin_shift`).
-/

@[expose] public section

namespace Papers.arxiv_2102_10327

open scoped BigOperators Matrix InnerProductSpace

/-! ### 1. Primal Variational Model and Variable Splitting -/

section VariationalModel

/-- Entrywise `ℓ¹` norm `‖v‖₁ = ∑ i, |v i|` on `ι → ℝ`. -/
def l1NormVec {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i : ι, |v i|

@[simp, grind =]
lemma l1NormVec_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) : l1NormVec v = ∑ i : ι, |v i| := rfl

lemma l1NormVec_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ l1NormVec v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma l1NormVec_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) : l1NormVec v = 0 ↔ v = 0 := by
  rw [l1NormVec, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

/-- Equivalence between `l1NormVec v` and the `PiLp 1` norm `‖WithLp.toLp 1 v‖`. -/
theorem l1NormVec_eq_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    l1NormVec v = ‖WithLp.toLp 1 v‖ := by
  rw [PiLp.norm_eq_sum (p := 1) (by norm_num)]
  simp [l1NormVec, Real.norm_eq_abs]

/-- Squared Euclidean norm `‖v‖₂² = ∑ i, (v i)^2` on `ι → ℝ`. -/
def euclidNormSq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i : ι, (v i) ^ 2

@[simp, grind =]
lemma euclidNormSq_apply {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNormSq v = ∑ i : ι, (v i) ^ 2 := rfl

lemma euclidNormSq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNormSq v = dotProduct v v := by
  simp only [euclidNormSq, dotProduct, sq]

lemma euclidNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ euclidNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma euclidNormSq_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNormSq v = 0 ↔ v = 0 := by
  rw [euclidNormSq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h ↦ funext fun i ↦ sq_eq_zero_iff.mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

/-- Equivalence between `euclidNormSq v` and the squared `PiLp 2` norm `‖WithLp.toLp 2 v‖ ^ 2`. -/
theorem euclidNormSq_eq_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNormSq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [euclidNormSq, Real.norm_eq_abs, sq_abs]

/-- Nonnegative orthant `{x : Fin N → ℝ | ∀ i, 0 ≤ x i}`. -/
def nonnegCone (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ i : Fin N, 0 ≤ x i}

lemma zero_mem_nonnegCone (N : ℕ) : (0 : Fin N → ℝ) ∈ nonnegCone N := fun _ ↦ le_rfl

lemma convex_nonnegCone (N : ℕ) : Convex ℝ (nonnegCone N) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

lemma isClosed_nonnegCone (N : ℕ) : IsClosed (nonnegCone N) := by
  have heq : nonnegCone N = ⋂ i : Fin N, {x : Fin N → ℝ | 0 ≤ x i} := by
    ext x; simp [nonnegCone]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- Primal variational objective `(1 / 2) * ‖A x - b^δ‖₂² + μ * ‖L x‖₁` (``). -/
noncomputable def deblurModelObj {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (μ : ℝ) (x : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * euclidNormSq (A *ᵥ x - bDelta) + μ * l1NormVec (L *ᵥ x)

lemma deblurModelObj_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (μ : ℝ) (x : Fin N → ℝ) :
    deblurModelObj A bDelta L μ x =
      (1 / 2 : ℝ) * euclidNormSq (A *ᵥ x - bDelta) + μ * l1NormVec (L *ᵥ x) := rfl

/-- Global minimizer predicate for the constrained deblurring model (``). -/
def IsDeblurModelMin {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (μ : ℝ) (xStar : Fin N → ℝ) : Prop :=
  xStar ∈ nonnegCone N ∧
    ∀ x ∈ nonnegCone N, deblurModelObj A bDelta L μ xStar ≤ deblurModelObj A bDelta L μ x

/-- Convexity of `deblurModelObj A bDelta L μ` on `Set.univ` whenever `0 ≤ μ`. -/
theorem convexOn_deblurModelObj {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ Set.univ (deblurModelObj A bDelta L μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, deblurModelObj]
  have h1 : euclidNormSq (A *ᵥ (a • x + b • y) - bDelta) ≤
      a * euclidNormSq (A *ᵥ x - bDelta) + b * euclidNormSq (A *ᵥ y - bDelta) := by
    have hlin : A *ᵥ (a • x + b • y) - bDelta =
        a • (A *ᵥ x - bDelta) + b • (A *ᵥ y - bDelta) := by
      ext i; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      calc (a * (A *ᵥ x) i + b * (A *ᵥ y) i) - bDelta i
          = (a * (A *ᵥ x) i + b * (A *ᵥ y) i) - (a + b) * bDelta i := by rw [hab, one_mul]
        _ = a * ((A *ᵥ x) i - bDelta i) + b * ((A *ᵥ y) i - bDelta i) := by ring
    rw [hlin, euclidNormSq, euclidNormSq, euclidNormSq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : 0 ≤ a * b * ((A *ᵥ x - bDelta) i - (A *ᵥ y - bDelta) i) ^ 2 := by positivity
    calc (a * (A *ᵥ x - bDelta) i + b * (A *ᵥ y - bDelta) i) ^ 2
        ≤ (a * (A *ᵥ x - bDelta) i + b * (A *ᵥ y - bDelta) i) ^ 2 +
            a * b * ((A *ᵥ x - bDelta) i - (A *ᵥ y - bDelta) i) ^ 2 := by linarith
      _ = (a + b) * (a * (A *ᵥ x - bDelta) i ^ 2 + b * (A *ᵥ y - bDelta) i ^ 2) := by ring
      _ = a * (A *ᵥ x - bDelta) i ^ 2 + b * (A *ᵥ y - bDelta) i ^ 2 := by rw [hab, one_mul]
  have h2 : l1NormVec (L *ᵥ (a • x + b • y)) ≤
      a * l1NormVec (L *ᵥ x) + b * l1NormVec (L *ᵥ y) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, l1NormVec, l1NormVec, l1NormVec,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * (L *ᵥ x) i + b * (L *ᵥ y) i|
        ≤ |a * (L *ᵥ x) i| + |b * (L *ᵥ y) i| := abs_add_le _ _
      _ = a * |(L *ᵥ x) i| + b * |(L *ᵥ y) i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith

private lemma continuous_mulVec_fin {P Q : ℕ} (B : Matrix (Fin P) (Fin Q) ℝ) :
    Continuous (fun x : Fin Q → ℝ ↦ B *ᵥ x) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

private lemma continuous_deblurModelObj {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (bDelta : Fin M → ℝ) (L : Matrix (Fin N) (Fin N) ℝ) (μ : ℝ) :
    Continuous (deblurModelObj A bDelta L μ) := by
  have hA := continuous_mulVec_fin A
  have hL := continuous_mulVec_fin L
  unfold deblurModelObj euclidNormSq l1NormVec
  fun_prop

/-- Existence of a global minimizer for `deblurModelObj` over `nonnegCone N` whenever `0 < μ` and
`ker(A) ∩ ker(L) = {0}`. -/
theorem exists_isDeblurModelMin {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hker : ∀ x : Fin N → ℝ, A *ᵥ x = 0 → L *ᵥ x = 0 → x = 0) :
    ∃ xStar : Fin N → ℝ, IsDeblurModelMin A bDelta L μ xStar := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, zero_mem_nonnegCone 0, fun x _ ↦ by rw [Subsingleton.elim x 0]⟩
  · have : NeZero N := ⟨hN.ne'⟩
    let S : Set (Fin N → ℝ) := Metric.sphere (0 : Fin N → ℝ) 1
    let ψ : (Fin N → ℝ) → ℝ :=
      fun u ↦ (1 / 2 : ℝ) * euclidNormSq (A *ᵥ u) + μ * l1NormVec (L *ᵥ u)
    have hψ_cont : Continuous ψ := by
      have hA := continuous_mulVec_fin A
      have hL := continuous_mulVec_fin L
      unfold ψ euclidNormSq l1NormVec
      fun_prop
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hψ_cont.continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀S
    have hm_pos : 0 < ψ u₀ := by
      have ht1 : 0 ≤ (1 / 2 : ℝ) * euclidNormSq (A *ᵥ u₀) :=
        mul_nonneg (by positivity) (euclidNormSq_nonneg _)
      have ht2 : 0 ≤ μ * l1NormVec (L *ᵥ u₀) := mul_nonneg hμ.le (l1NormVec_nonneg _)
      have hnn : 0 ≤ ψ u₀ := add_nonneg ht1 ht2
      refine lt_of_le_of_ne hnn fun h0 ↦ ?_
      have h0' : (1 / 2 : ℝ) * euclidNormSq (A *ᵥ u₀) + μ * l1NormVec (L *ᵥ u₀) = 0 := h0.symm
      have hA0 : euclidNormSq (A *ᵥ u₀) = 0 := by linarith
      have hL0 : l1NormVec (L *ᵥ u₀) = 0 :=
        (mul_eq_zero.mp (by linarith)).resolve_left hμ.ne'
      have hu₀_zero := hker u₀ ((euclidNormSq_eq_zero_iff _).mp hA0)
        ((l1NormVec_eq_zero_iff _).mp hL0)
      rw [hu₀_zero, norm_zero] at hu₀_norm
      norm_num at hu₀_norm
    let m : ℝ := ψ u₀
    let c₀ : ℝ := deblurModelObj A bDelta L μ 0
    let R : ℝ := max 1 ((4 * c₀ + 2 * euclidNormSq bDelta + 4) / m + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let K : Set (Fin N → ℝ) := nonnegCone N ∩ Metric.closedBall 0 R
    have hK_comp : IsCompact K := (isCompact_closedBall 0 R).inter_left (isClosed_nonnegCone N)
    have h0K : (0 : Fin N → ℝ) ∈ K :=
      ⟨zero_mem_nonnegCone N, Metric.mem_closedBall.mpr (by simp [hR_pos.le])⟩
    obtain ⟨xStar, hxStarK, hxStar_min⟩ :=
      hK_comp.exists_isMinOn ⟨0, h0K⟩ (continuous_deblurModelObj A bDelta L μ).continuousOn
    refine ⟨xStar, hxStarK.1, fun x hx ↦ ?_⟩
    by_cases hxR : ‖x‖ ≤ R
    · exact hxStar_min ⟨hx, Metric.mem_closedBall.mpr (by simpa using hxR)⟩
    · push Not at hxR
      have hx_pos : 0 < ‖x‖ := hR_pos.trans hxR
      let u : Fin N → ℝ := ‖x‖⁻¹ • x
      have huS : u ∈ S := by
        dsimp only [S, u]
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hψ_ge : m ≤ ψ u := hu₀_min huS
      have hAu : A *ᵥ u = ‖x‖⁻¹ • (A *ᵥ x) := Matrix.mulVec_smul _ _ _
      have hLu : L *ᵥ u = ‖x‖⁻¹ • (L *ᵥ x) := Matrix.mulVec_smul _ _ _
      have hψ_scale : ψ x = ‖x‖ * (‖x‖ * ((1 / 2 : ℝ) * euclidNormSq (A *ᵥ u)) +
          μ * l1NormVec (L *ᵥ u)) := by
        have h1 : euclidNormSq (A *ᵥ x) = ‖x‖ ^ 2 * euclidNormSq (A *ᵥ u) := by
          rw [hAu, euclidNormSq, euclidNormSq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx_pos.ne', one_pow, one_mul]
        have h2 : l1NormVec (L *ᵥ x) = ‖x‖ * l1NormVec (L *ᵥ u) := by
          rw [hLu, l1NormVec, l1NormVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hx_pos),
            ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
        dsimp only [ψ]; rw [h1, h2]; ring
      have h1R : 1 ≤ ‖x‖ := (le_max_left 1 _).trans hxR.le
      have hψ_lb : ‖x‖ * m ≤ ψ x := by
        rw [hψ_scale]
        refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
        have hnn : 0 ≤ (1 / 2 : ℝ) * euclidNormSq (A *ᵥ u) :=
          mul_nonneg (by positivity) (euclidNormSq_nonneg _)
        have hm_le : m ≤ (1 / 2 : ℝ) * euclidNormSq (A *ᵥ u) + μ * l1NormVec (L *ᵥ u) := hψ_ge
        nlinarith
      have htri : euclidNormSq (A *ᵥ x) ≤
          2 * euclidNormSq (A *ᵥ x - bDelta) + 2 * euclidNormSq bDelta := by
        rw [euclidNormSq, euclidNormSq, euclidNormSq, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [Pi.sub_apply]
        nlinarith [sq_nonneg ((A *ᵥ x) i - 2 * bDelta i)]
      have hobj_ge : (1 / 4 : ℝ) * ψ x - (1 / 4 : ℝ) * euclidNormSq bDelta ≤
          deblurModelObj A bDelta L μ x := by
        have hl1_nn : 0 ≤ μ * l1NormVec (L *ᵥ x) := mul_nonneg hμ.le (l1NormVec_nonneg _)
        have hsq_nn : 0 ≤ euclidNormSq (A *ᵥ x - bDelta) := euclidNormSq_nonneg _
        dsimp only [ψ, deblurModelObj]
        linarith
      have hge_c0 : c₀ ≤ deblurModelObj A bDelta L μ x := by
        have hR2 : (4 * c₀ + 2 * euclidNormSq bDelta + 4) / m < ‖x‖ :=
          lt_of_le_of_lt ((lt_add_one _).le.trans (le_max_right 1 _)) hxR
        have hmul := (div_lt_iff₀ hm_pos).mp hR2
        have hxm : 4 * c₀ + 2 * euclidNormSq bDelta + 4 < ‖x‖ * m := by linarith
        have hb_nn : 0 ≤ euclidNormSq bDelta := euclidNormSq_nonneg _
        linarith
      exact (hxStar_min h0K).trans hge_c0

/-- Specialization of `exists_isDeblurModelMin` to the Algorithm 1 graph Laplacian
`algo1GraphLaplacian A bDelta μ₀ σ R` when `1 ≤ R`, `0 < μ`, and `(A *ᵥ 1) 0 ≠ 0`. -/
theorem exists_isDeblurModelMin_algo1 {n : ℕ} [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ} (hA1 : (A *ᵥ fun _ ↦ (1 : ℝ)) 0 ≠ 0)
    (bDelta : Fin (n * n) → ℝ) (μ₀ σ : ℝ) {R : ℕ} (hR : 1 ≤ R) {μ : ℝ} (hμ : 0 < μ) :
    ∃ xStar : Fin (n * n) → ℝ,
      IsDeblurModelMin A bDelta (algo1GraphLaplacian A bDelta μ₀ σ R) μ xStar := by
  refine exists_isDeblurModelMin A bDelta _ hμ fun x hAx hLx ↦ ?_
  have hconst := (algo1GraphLaplacian_mulVec_eq_zero_iff A bDelta μ₀ σ hR x).mp hLx
  have hx : x = (x 0) • (fun _ ↦ (1 : ℝ)) := funext fun i ↦ by simp [hconst i 0]
  rw [hx, Matrix.mulVec_smul] at hAx
  have h0 := congrFun hAx 0
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h0
  rw [hx, h0.resolve_right hA1, zero_smul]

/-- Extended-real indicator function `ι₀` of `nonnegCone N` (``). -/
noncomputable def nonnegConeIndicator {N : ℕ} (w : Fin N → ℝ) : EReal :=
  VariationalAnalysis.charIndicator (nonnegCone N) w

@[simp, grind =]
lemma nonnegConeIndicator_of_mem {N : ℕ} {w : Fin N → ℝ} (hw : w ∈ nonnegCone N) :
    nonnegConeIndicator w = 0 :=
  VariationalAnalysis.charIndicator_of_mem hw

@[simp, grind =]
lemma nonnegConeIndicator_of_notMem {N : ℕ} {w : Fin N → ℝ} (hw : w ∉ nonnegCone N) :
    nonnegConeIndicator w = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem hw

/-- Split objective `(1 / 2) * ‖A x - b^δ‖₂² + μ * ‖z‖₁ + ι₀(w)` (``). -/
noncomputable def splitObj {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (μ : ℝ) (x w z : Fin N → ℝ) : EReal :=
  (((1 / 2 : ℝ) * euclidNormSq (A *ᵥ x - bDelta) + μ * l1NormVec z : ℝ) : EReal) +
    nonnegConeIndicator w

/-- Linear coupling constraints `x = y`, `z = L y`, `x = w` in ``. -/
def IsSplitFeasible {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (x y w z : Fin N → ℝ) : Prop :=
  x = y ∧ z = L *ᵥ y ∧ x = w

/-- Global minimizer predicate for the variable-splitting formulation (``). -/
def IsSplitMin {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (μ : ℝ) (xStar yStar wStar zStar : Fin N → ℝ) : Prop :=
  IsSplitFeasible L xStar yStar wStar zStar ∧
    ∀ x y w z, IsSplitFeasible L x y w z →
      splitObj A bDelta μ xStar wStar zStar ≤ splitObj A bDelta μ x w z

/-- Exact equivalence between the constrained model (``) and the four-variable
splitting problem (``). -/
theorem isDeblurModelMin_iff_isSplitMin {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (bDelta : Fin M → ℝ) (L : Matrix (Fin N) (Fin N) ℝ) (μ : ℝ) (xStar : Fin N → ℝ) :
    IsDeblurModelMin A bDelta L μ xStar ↔
      IsSplitMin A bDelta L μ xStar xStar xStar (L *ᵥ xStar) := by
  constructor
  · rintro ⟨hxStar, hmin⟩
    refine ⟨⟨rfl, rfl, rfl⟩, fun x y w z ⟨hxy, hzy, hxw⟩ ↦ ?_⟩
    subst hxy; subst hzy; subst hxw
    rw [splitObj, splitObj, nonnegConeIndicator_of_mem hxStar, add_zero]
    by_cases hx : x ∈ nonnegCone N
    · rw [nonnegConeIndicator_of_mem hx, add_zero, EReal.coe_le_coe_iff]
      exact hmin x hx
    · rw [nonnegConeIndicator_of_notMem hx, EReal.coe_add_top]
      exact le_top
  · rintro ⟨_, hsplit⟩
    have h0 := hsplit xStar xStar xStar (L *ᵥ xStar) ⟨rfl, rfl, rfl⟩
    by_cases hxStar : xStar ∈ nonnegCone N
    · refine ⟨hxStar, fun x hx ↦ ?_⟩
      have hle := hsplit x x x (L *ᵥ x) ⟨rfl, rfl, rfl⟩
      rw [splitObj, splitObj, nonnegConeIndicator_of_mem hxStar, nonnegConeIndicator_of_mem hx,
        add_zero, add_zero, EReal.coe_le_coe_iff] at hle
      exact hle
    · have hle := hsplit 0 0 0 (L *ᵥ 0) ⟨rfl, rfl, rfl⟩
      rw [splitObj, splitObj, nonnegConeIndicator_of_notMem hxStar,
        nonnegConeIndicator_of_mem (zero_mem_nonnegCone N), EReal.coe_add_top, add_zero,
        top_le_iff] at hle
      exact absurd hle (EReal.coe_ne_top _)

end VariationalModel

/-! ### 2. Soft-Thresholding, Nonnegative Projection, and Closed-Form ADMM Updates -/

section SubproblemClosedForms

/-- Scalar sign function `sign(v) ∈ {-1, 0, 1}`. -/
noncomputable def realSign (v : ℝ) : ℝ :=
  if 0 < v then 1 else if v < 0 then -1 else 0

/-- Scalar soft-thresholding operator `S_τ(v) = sign(v) * max(|v| - τ, 0)`. -/
noncomputable def softThresholdScalar (τ v : ℝ) : ℝ :=
  if τ < v then v - τ else if v < -τ then v + τ else 0

/-- Equivalence `softThresholdScalar τ v = realSign v * max (|v| - τ) 0` for `0 ≤ τ`. -/
theorem softThresholdScalar_eq_sign_mul_max {τ : ℝ} (hτ : 0 ≤ τ) (v : ℝ) :
    softThresholdScalar τ v = realSign v * max (|v| - τ) 0 := by
  unfold softThresholdScalar realSign
  rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
  · have h1 : ¬ (τ < v) := not_lt.mpr (by linarith)
    have h2 : ¬ (0 < v) := not_lt.mpr hv_neg.le
    simp only [h1, h2, hv_neg, ↓reduceIte, abs_of_neg hv_neg, neg_one_mul]
    split_ifs with h3
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; ring
  · have h1 : ¬ (τ < 0) := not_lt.mpr hτ
    have h2 : ¬ ((0 : ℝ) < -τ) := not_lt.mpr (by linarith)
    simp [h1, h2]
  · have h1 : ¬ (v < -τ) := not_lt.mpr (by linarith)
    simp only [hv_pos, h1, ↓reduceIte, abs_of_pos hv_pos, one_mul]
    split_ifs with h2
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith)]

/-- Entrywise soft-thresholding operator `S_τ` on `Fin N → ℝ`. -/
noncomputable def softThreshold {N : ℕ} (τ : ℝ) (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ softThresholdScalar τ (v i)

@[simp, grind =]
lemma softThreshold_apply {N : ℕ} (τ : ℝ) (v : Fin N → ℝ) (i : Fin N) :
    softThreshold τ v i = softThresholdScalar τ (v i) := rfl

private lemma softThresholdScalar_isUniqueMin {μ ρ : ℝ} (hμ : 0 ≤ μ) (hρ : 0 < ρ) (v z : ℝ) :
    μ * |softThresholdScalar (μ / ρ) v| + (ρ / 2) * (softThresholdScalar (μ / ρ) v - v) ^ 2 ≤
      μ * |z| + (ρ / 2) * (z - v) ^ 2 ∧
      (μ * |z| + (ρ / 2) * (z - v) ^ 2 ≤
          μ * |softThresholdScalar (μ / ρ) v| + (ρ / 2) * (softThresholdScalar (μ / ρ) v - v) ^ 2 →
        z = softThresholdScalar (μ / ρ) v) := by
  let τ : ℝ := μ / ρ
  have hτ_nonneg : 0 ≤ τ := div_nonneg hμ hρ.le
  have hμ_eq : μ = ρ * τ := by dsimp only [τ]; field_simp [hρ.ne']
  unfold softThresholdScalar
  change μ * |if τ < v then v - τ else if v < -τ then v + τ else 0| +
      (ρ / 2) * ((if τ < v then v - τ else if v < -τ then v + τ else 0) - v) ^ 2 ≤ _ ∧ _
  split_ifs with h1 h2
  · have hvτ_pos : 0 < v - τ := sub_pos.mpr h1
    have hdiff : μ * |z| + (ρ / 2) * (z - v) ^ 2 -
        (μ * |v - τ| + (ρ / 2) * (v - τ - v) ^ 2) =
        ρ * τ * (|z| - z) + (ρ / 2) * (z - (v - τ)) ^ 2 := by
      rw [abs_of_pos hvτ_pos, hμ_eq]; ring
    have h1_nn : 0 ≤ ρ * τ * (|z| - z) :=
      mul_nonneg (mul_nonneg hρ.le hτ_nonneg) (sub_nonneg.mpr (le_abs_self z))
    have h2_nn : 0 ≤ (ρ / 2) * (z - (v - τ)) ^ 2 := by positivity
    refine ⟨by linarith, fun hle ↦ ?_⟩
    have hsq0 : (z - (v - τ)) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · have hvτ_neg : v + τ < 0 := by linarith
    have hdiff : μ * |z| + (ρ / 2) * (z - v) ^ 2 -
        (μ * |v + τ| + (ρ / 2) * (v + τ - v) ^ 2) =
        ρ * τ * (|z| + z) + (ρ / 2) * (z - (v + τ)) ^ 2 := by
      rw [abs_of_neg hvτ_neg, hμ_eq]; ring
    have h1_nn : 0 ≤ ρ * τ * (|z| + z) :=
      mul_nonneg (mul_nonneg hρ.le hτ_nonneg) (by linarith [neg_abs_le z])
    have h2_nn : 0 ≤ (ρ / 2) * (z - (v + τ)) ^ 2 := by positivity
    refine ⟨by linarith, fun hle ↦ ?_⟩
    have hsq0 : (z - (v + τ)) ^ 2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · push Not at h1 h2
    have hdiff : μ * |z| + (ρ / 2) * (z - v) ^ 2 -
        (μ * |(0 : ℝ)| + (ρ / 2) * ((0 : ℝ) - v) ^ 2) =
        ρ * (τ * |z| - v * z) + (ρ / 2) * z ^ 2 := by
      rw [abs_zero, hμ_eq]; ring
    have h1_nn : 0 ≤ ρ * (τ * |z| - v * z) := by
      refine mul_nonneg hρ.le ?_
      have hvz : v * z ≤ |v| * |z| := by rw [← abs_mul]; exact le_abs_self _
      have hv_abs : |v| ≤ τ := abs_le.mpr ⟨h2, h1⟩
      nlinarith [abs_nonneg z]
    have h2_nn : 0 ≤ (ρ / 2) * z ^ 2 := by positivity
    refine ⟨by linarith, fun hle ↦ ?_⟩
    have hsq0 : z ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hsq0

/-- `softThreshold (μ / ρ) v` is the unique global minimizer of
`z ↦ μ * ‖z‖₁ + (ρ / 2) * ‖z - v‖₂²` whenever `0 ≤ μ` and `0 < ρ`. -/
theorem softThreshold_isUniqueMin {N : ℕ} {μ ρ : ℝ} (hμ : 0 ≤ μ) (hρ : 0 < ρ)
    (v z : Fin N → ℝ) :
    μ * l1NormVec (softThreshold (μ / ρ) v) +
        (ρ / 2) * euclidNormSq (softThreshold (μ / ρ) v - v) ≤
      μ * l1NormVec z + (ρ / 2) * euclidNormSq (z - v) ∧
      (μ * l1NormVec z + (ρ / 2) * euclidNormSq (z - v) ≤
          μ * l1NormVec (softThreshold (μ / ρ) v) +
            (ρ / 2) * euclidNormSq (softThreshold (μ / ρ) v - v) →
        z = softThreshold (μ / ρ) v) := by
  let f : Fin N → ℝ → ℝ := fun i t ↦ μ * |t| + (ρ / 2) * (t - v i) ^ 2
  have hsum : ∀ u : Fin N → ℝ, μ * l1NormVec u + (ρ / 2) * euclidNormSq (u - v) =
      ∑ i : Fin N, f i (u i) := fun u ↦ by
    simp only [l1NormVec, euclidNormSq, f, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
  rw [hsum, hsum]
  refine ⟨Finset.sum_le_sum fun i _ ↦ (softThresholdScalar_isUniqueMin hμ hρ (v i) (z i)).1, ?_⟩
  intro hle
  ext i
  have heq_sum : ∑ j : Fin N, f j (z j) = ∑ j : Fin N, f j (softThreshold (μ / ρ) v j) :=
    le_antisymm hle
      (Finset.sum_le_sum fun j _ ↦ (softThresholdScalar_isUniqueMin hμ hρ (v j) (z j)).1)
  have hterm : f i (z i) = f i (softThreshold (μ / ρ) v i) := by
    by_contra hne
    have hlt : f i (softThreshold (μ / ρ) v i) < f i (z i) :=
      lt_of_le_of_ne (softThresholdScalar_isUniqueMin hμ hρ (v i) (z i)).1 (Ne.symm hne)
    have hsum_lt : ∑ j : Fin N, f j (softThreshold (μ / ρ) v j) < ∑ j : Fin N, f j (z j) :=
      Finset.sum_lt_sum (fun j _ ↦ (softThresholdScalar_isUniqueMin hμ hρ (v j) (z j)).1)
        ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  exact (softThresholdScalar_isUniqueMin hμ hρ (v i) (z i)).2 hterm.le

/-- Euclidean metric projection `(v)_+ = fun i ↦ max (v i) 0` onto `nonnegCone N`. -/
def nonnegProj {N : ℕ} (v : Fin N → ℝ) : Fin N → ℝ := fun i ↦ max (v i) 0

@[simp, grind =]
lemma nonnegProj_apply {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    nonnegProj v i = max (v i) 0 := rfl

lemma nonnegProj_mem_nonnegCone {N : ℕ} (v : Fin N → ℝ) : nonnegProj v ∈ nonnegCone N :=
  fun _ ↦ le_max_right _ _

/-- `nonnegProj v` is the unique global minimizer of
`w ↦ nonnegConeIndicator w + ((ρ / 2) * ‖w - v‖₂² : EReal)` whenever `0 < ρ`. -/
theorem nonnegProj_isUniqueMin {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (v w : Fin N → ℝ) :
    nonnegConeIndicator (nonnegProj v) +
        (((ρ / 2) * euclidNormSq (nonnegProj v - v) : ℝ) : EReal) ≤
      nonnegConeIndicator w + (((ρ / 2) * euclidNormSq (w - v) : ℝ) : EReal) ∧
      (nonnegConeIndicator w + (((ρ / 2) * euclidNormSq (w - v) : ℝ) : EReal) ≤
          nonnegConeIndicator (nonnegProj v) +
            (((ρ / 2) * euclidNormSq (nonnegProj v - v) : ℝ) : EReal) →
        w = nonnegProj v) := by
  rw [nonnegConeIndicator_of_mem (nonnegProj_mem_nonnegCone v), zero_add]
  by_cases hw : w ∈ nonnegCone N
  · rw [nonnegConeIndicator_of_mem hw, zero_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    have hcoord : ∀ i : Fin N, (nonnegProj v i - v i) ^ 2 ≤ (w i - v i) ^ 2 ∧
        (w i - nonnegProj v i) ^ 2 ≤ (w i - v i) ^ 2 - (nonnegProj v i - v i) ^ 2 := fun i ↦ by
      rcases le_total 0 (v i) with hv | hv
      · have hp : nonnegProj v i = v i := max_eq_left hv
        rw [hp, sub_self, zero_pow two_ne_zero]
        exact ⟨sq_nonneg _, by linarith⟩
      · have hp : nonnegProj v i = 0 := max_eq_right hv
        rw [hp, zero_sub, neg_sq]
        have hwi : 0 ≤ w i := hw i
        have h1 : 0 ≤ w i * (-v i) := mul_nonneg hwi (neg_nonneg.mpr hv)
        refine ⟨by nlinarith, by nlinarith⟩
    have hle_norm : euclidNormSq (nonnegProj v - v) ≤ euclidNormSq (w - v) :=
      Finset.sum_le_sum fun i _ ↦ (hcoord i).1
    refine ⟨mul_le_mul_of_nonneg_left hle_norm (by positivity), fun hle ↦ ?_⟩
    have heq_norm : euclidNormSq (w - v) = euclidNormSq (nonnegProj v - v) := by
      have h1 : (ρ / 2) * euclidNormSq (w - v) ≤ (ρ / 2) * euclidNormSq (nonnegProj v - v) := hle
      nlinarith
    have hdiff_zero : euclidNormSq (w - nonnegProj v) = 0 := by
      have hsum_le : euclidNormSq (w - nonnegProj v) ≤
          euclidNormSq (w - v) - euclidNormSq (nonnegProj v - v) := by
        rw [euclidNormSq, euclidNormSq, euclidNormSq, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ ↦ (hcoord i).2
      exact le_antisymm (by linarith) (euclidNormSq_nonneg _)
    exact sub_eq_zero.mp ((euclidNormSq_eq_zero_iff _).mp hdiff_zero)
  · rw [nonnegConeIndicator_of_notMem hw, EReal.top_add_coe]
    exact ⟨le_top, fun htop ↦ absurd (top_le_iff.mp htop) (EReal.coe_ne_top _)⟩

/-- `x`-subproblem system matrix `Aᵀ * A + (2 * ρ) • I` (L553). -/
noncomputable def admmXMatrix {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (ρ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Aᵀ * A + (2 * ρ) • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Unconditional positive definiteness of `Aᵀ * A + (2 * ρ) • I` for `0 < ρ`. -/
theorem posDef_admmXMatrix {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (admmXMatrix A ρ).PosDef := by
  have h1 : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have h2 : ((2 * ρ) • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (h1.isHermitian.add h2.isHermitian) fun x hx ↦ ?_
  have h1_nn := h1.dotProduct_mulVec_nonneg x
  have h2_pos := h2.dotProduct_mulVec_pos hx
  simp only [star_trivial, admmXMatrix, Matrix.add_mulVec, dotProduct_add] at h1_nn h2_pos ⊢
  linarith

/-- Closed-form `x`-subproblem update (L553):
`x^{(k+1)} = (Aᵀ A + 2ρ I)⁻¹ (Aᵀ b^δ + ρ y - λ₁ + ρ w - λ₃)`. -/
noncomputable def admmXUpdate {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    (ρ : ℝ) (y w lam1 lam3 : Fin N → ℝ) : Fin N → ℝ :=
  (admmXMatrix A ρ)⁻¹ *ᵥ (Aᵀ *ᵥ bDelta + ρ • y - lam1 + ρ • w - lam3)

/-- `admmXUpdate` is the unique global minimizer of the `x`-subproblem objective
`(1 / 2) * ‖A x - b^δ‖₂² + ⟨λ₁, x - y⟩ + ⟨λ₃, x - w⟩ + (ρ / 2) * (‖x - y‖₂² + ‖x - w‖₂²)`. -/
theorem admmXUpdate_isUniqueMin {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (bDelta : Fin M → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (y w lam1 lam3 x : Fin N → ℝ) :
    let obj : (Fin N → ℝ) → ℝ := fun u ↦
      (1 / 2 : ℝ) * euclidNormSq (A *ᵥ u - bDelta) +
        dotProduct lam1 (u - y) + dotProduct lam3 (u - w) +
        (ρ / 2) * (euclidNormSq (u - y) + euclidNormSq (u - w))
    let xStar := admmXUpdate A bDelta ρ y w lam1 lam3
    obj xStar ≤ obj x ∧ (obj x ≤ obj xStar → x = xStar) := by
  intro obj xStar
  have hpd := posDef_admmXMatrix A hρ
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hnormeq : admmXMatrix A ρ *ᵥ xStar = Aᵀ *ᵥ bDelta + ρ • y - lam1 + ρ • w - lam3 := by
    rw [show xStar = (admmXMatrix A ρ)⁻¹ *ᵥ (Aᵀ *ᵥ bDelta + ρ • y - lam1 + ρ • w - lam3) from rfl,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  set d : Fin N → ℝ := x - xStar
  have hx : x = xStar + d := (add_sub_cancel xStar x).symm
  have hdiff : obj x - obj xStar = (1 / 2 : ℝ) * dotProduct d (admmXMatrix A ρ *ᵥ d) := by
    have hA_exp : euclidNormSq (A *ᵥ x - bDelta) - euclidNormSq (A *ᵥ xStar - bDelta) =
        dotProduct d ((Aᵀ * A) *ᵥ d) +
          2 * (dotProduct d ((Aᵀ * A) *ᵥ xStar) - dotProduct d (Aᵀ *ᵥ bDelta)) := by
      rw [euclidNormSq_eq_dotProduct, euclidNormSq_eq_dotProduct, hx, Matrix.mulVec_add,
        add_sub_right_comm]
      simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
        dotProduct_comm (A *ᵥ xStar - bDelta) (A *ᵥ d), ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec d Aᵀ, Matrix.vecMul_transpose]; ring
    have hy_exp : euclidNormSq (x - y) - euclidNormSq (xStar - y) =
        dotProduct d d + 2 * (dotProduct d xStar - dotProduct d y) := by
      rw [euclidNormSq_eq_dotProduct, euclidNormSq_eq_dotProduct, hx, add_sub_right_comm]
      simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
        dotProduct_comm (xStar - y) d]; ring
    have hw_exp : euclidNormSq (x - w) - euclidNormSq (xStar - w) =
        dotProduct d d + 2 * (dotProduct d xStar - dotProduct d w) := by
      rw [euclidNormSq_eq_dotProduct, euclidNormSq_eq_dotProduct, hx, add_sub_right_comm]
      simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
        dotProduct_comm (xStar - w) d]; ring
    have hlin1 : dotProduct lam1 (x - y) - dotProduct lam1 (xStar - y) = dotProduct d lam1 := by
      rw [hx, add_sub_right_comm, dotProduct_add, dotProduct_comm lam1 d]; ring
    have hlin3 : dotProduct lam3 (x - w) - dotProduct lam3 (xStar - w) = dotProduct d lam3 := by
      rw [hx, add_sub_right_comm, dotProduct_add, dotProduct_comm lam3 d]; ring
    have hrhs : dotProduct d (admmXMatrix A ρ *ᵥ xStar) =
        dotProduct d (Aᵀ *ᵥ bDelta) + ρ * dotProduct d y - dotProduct d lam1 +
          ρ * dotProduct d w - dotProduct d lam3 := by
      rw [hnormeq]
      simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hlhs : dotProduct d (admmXMatrix A ρ *ᵥ xStar) =
        dotProduct d ((Aᵀ * A) *ᵥ xStar) + 2 * ρ * dotProduct d xStar := by
      simp only [admmXMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hd_quad : dotProduct d (admmXMatrix A ρ *ᵥ d) =
        dotProduct d ((Aᵀ * A) *ᵥ d) + 2 * ρ * dotProduct d d := by
      simp only [admmXMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
    calc obj x - obj xStar
        = (1 / 2 : ℝ) * (euclidNormSq (A *ᵥ x - bDelta) - euclidNormSq (A *ᵥ xStar - bDelta)) +
            (dotProduct lam1 (x - y) - dotProduct lam1 (xStar - y)) +
            (dotProduct lam3 (x - w) - dotProduct lam3 (xStar - w)) +
            (ρ / 2) * ((euclidNormSq (x - y) - euclidNormSq (xStar - y)) +
              (euclidNormSq (x - w) - euclidNormSq (xStar - w))) := by dsimp only [obj]; ring
      _ = (1 / 2 : ℝ) * dotProduct d (admmXMatrix A ρ *ᵥ d) := by
          rw [hA_exp, hy_exp, hw_exp, hlin1, hlin3, hd_quad]
          linarith
  refine ⟨?_, fun hle ↦ ?_⟩
  · have hnn := hpd.posSemidef.dotProduct_mulVec_nonneg d
    rw [star_trivial] at hnn; linarith
  · by_contra hne
    have hpos := hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial] at hpos
    linarith

/-- Spectral FFT closed form for `admmXUpdate` when `A` is BCCB under periodic boundary conditions
(L563): 2D DFT diagonalization
`x^{(k+1)} = Fᴴ (|σ|² + 2ρ I)⁻¹ F (Aᵀ b^δ + ρ y - λ₁ + ρ w - λ₃)`. -/
theorem admmXUpdate_spectral_eq {n : ℕ} [NeZero n] {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (bDelta : Fin (n * n) → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (y w lam1 lam3 : Fin (n * n) → ℝ) :
    let F := posDFT2DFlat n
    let sig := bccbEigFlat n (A.map Complex.ofReal)
    let rhs : Fin (n * n) → ℝ := Aᵀ *ᵥ bDelta + ρ • y - lam1 + ρ • w - lam3
    (fun i ↦ (admmXUpdate A bDelta ρ y w lam1 lam3 i : ℂ)) =
      Fᴴ *ᵥ (Matrix.diagonal (fun k ↦ (star (sig k) * sig k + (2 * ρ : ℂ))⁻¹) *ᵥ
        (F *ᵥ fun i ↦ (rhs i : ℂ))) := by
  intro F sig rhs
  have hF1 : F * Fᴴ = 1 := posDFT2DFlat_mul_conjTranspose n
  have hF2 : Fᴴ * F = 1 := conjTranspose_mul_posDFT2DFlat n
  have hAc : A.map Complex.ofReal = Fᴴ * Matrix.diagonal sig * F :=
    isBCCB2D_eq_conjTranspose_mul_diagonal_posDFT2DFlat (hA.map Complex.ofReal)
  have hAt : (Aᵀ).map Complex.ofReal = Fᴴ * (Matrix.diagonal sig)ᴴ * F := by
    have hconj : (Aᵀ).map Complex.ofReal = (A.map Complex.ofReal)ᴴ := by ext i j; simp
    rw [hconj, hAc, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hAtA : (Aᵀ * A).map Complex.ofReal =
    Fᴴ * Matrix.diagonal (fun k ↦ star (sig k) * sig k) * F := by
    have hmul : (Aᵀ * A).map Complex.ofReal = (Aᵀ).map Complex.ofReal * A.map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmul, hAt, hAc, Matrix.diagonal_conjTranspose]
    calc Fᴴ * Matrix.diagonal (star ∘ sig) * F * (Fᴴ * Matrix.diagonal sig * F)
        = Fᴴ * Matrix.diagonal (star ∘ sig) * (F * Fᴴ) * Matrix.diagonal sig * F := by
          simp only [Matrix.mul_assoc]
      _ = Fᴴ * (Matrix.diagonal (star ∘ sig) * Matrix.diagonal sig) * F := by
          rw [hF1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.diagonal_mul_diagonal]; rfl
  let den : Fin (n * n) → ℂ := fun k ↦ star (sig k) * sig k + (2 * ρ : ℂ)
  let Hc : Matrix (Fin (n * n)) (Fin (n * n)) ℂ := (admmXMatrix A ρ).map Complex.ofReal
  have hHc : Hc = Fᴴ * Matrix.diagonal den * F := by
    have hadd : Hc = (Aᵀ * A).map Complex.ofReal +
        (2 * ρ : ℂ) • (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [Hc, admmXMatrix, hij]
    have hdiag2 : (2 * ρ : ℂ) • (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℂ) =
        Fᴴ * Matrix.diagonal (fun _ ↦ (2 * ρ : ℂ)) * F := by
      have hd : Matrix.diagonal (fun _ : Fin (n * n) ↦ (2 * ρ : ℂ)) =
          (2 * ρ : ℂ) • (1 : Matrix (Fin (n * n)) (Fin (n * n)) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hF2]
    rw [hadd, hAtA, hdiag2, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  have hden_ne : ∀ k, den k ≠ 0 := fun k hk ↦ by
    have hre : (den k).re = ‖sig k‖ ^ 2 + 2 * ρ := by
      dsimp only [den]
      rw [Complex.add_re, Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re]
      simp
    have hpos : 0 < (den k).re := by rw [hre]; positivity
    exact hpos.ne' (by rw [hk]; rfl)
  have hdiag_inv : Matrix.diagonal den * Matrix.diagonal (fun k ↦ (den k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij; exact mul_inv_cancel₀ (hden_ne i)
    · rfl
  let rhsC : Fin (n * n) → ℂ := fun i ↦ (rhs i : ℂ)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_admmXMatrix A hρ).isUnit
  have hreal_mul : Hc *ᵥ (fun i ↦ (admmXUpdate A bDelta ρ y w lam1 lam3 i : ℂ)) = rhsC := by
    have hreal : admmXMatrix A ρ *ᵥ admmXUpdate A bDelta ρ y w lam1 lam3 = rhs := by
      rw [admmXUpdate, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    ext i
    simpa [Hc, rhsC, Matrix.mulVec, dotProduct] using
      congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun hreal i)
  have hspec_mul : Hc *ᵥ (Fᴴ *ᵥ (Matrix.diagonal (fun k ↦ (den k)⁻¹) *ᵥ (F *ᵥ rhsC))) = rhsC := by
    rw [hHc]
    calc (Fᴴ * Matrix.diagonal den * F) *ᵥ
          (Fᴴ *ᵥ (Matrix.diagonal (fun k ↦ (den k)⁻¹) *ᵥ (F *ᵥ rhsC)))
        = (Fᴴ * Matrix.diagonal den * (F * Fᴴ) * Matrix.diagonal (fun k ↦ (den k)⁻¹) * F) *ᵥ
            rhsC := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Fᴴ * (Matrix.diagonal den * Matrix.diagonal (fun k ↦ (den k)⁻¹)) * F) *ᵥ rhsC := by
          rw [hF1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = rhsC := by rw [hdiag_inv, Matrix.mul_one, hF2, Matrix.one_mulVec]
  have hinv : ((admmXMatrix A ρ)⁻¹).map Complex.ofReal * Hc = 1 := by
    ext i j
    have h1 := congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun₂ (Matrix.nonsing_inv_mul _ hu) i j)
    by_cases hij : i = j
    · subst hij
      simpa [Hc, Matrix.mul_apply, Matrix.one_apply] using h1
    · simpa [Hc, Matrix.mul_apply, Matrix.one_apply, hij] using h1
  have heq := congrArg (fun v ↦ ((admmXMatrix A ρ)⁻¹).map Complex.ofReal *ᵥ v)
    (hreal_mul.trans hspec_mul.symm)
  simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.one_mulVec]
    using heq

/-- Closed-form `z`-subproblem update (L554): `z^{(k+1)} = S_{μ/ρ}(L_ω y - λ₂ / ρ)`. -/
noncomputable def admmZUpdate {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (μ ρ : ℝ)
    (y lam2 : Fin N → ℝ) : Fin N → ℝ :=
  softThreshold (μ / ρ) (L *ᵥ y - ρ⁻¹ • lam2)

/-- `admmZUpdate` is the unique global minimizer of the `z`-subproblem objective
`μ * ‖z‖₁ + ⟨λ₂, z - L y⟩ + (ρ / 2) * ‖z - L y‖₂²` whenever `0 ≤ μ` and `0 < ρ`. -/
theorem admmZUpdate_isUniqueMin {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) {μ ρ : ℝ}
    (hμ : 0 ≤ μ) (hρ : 0 < ρ) (y lam2 z : Fin N → ℝ) :
    let obj : (Fin N → ℝ) → ℝ := fun u ↦
      μ * l1NormVec u + dotProduct lam2 (u - L *ᵥ y) + (ρ / 2) * euclidNormSq (u - L *ᵥ y)
    let zStar := admmZUpdate L μ ρ y lam2
    obj zStar ≤ obj z ∧ (obj z ≤ obj zStar → z = zStar) := by
  intro obj zStar
  let v : Fin N → ℝ := L *ᵥ y - ρ⁻¹ • lam2
  have hsq : ∀ u : Fin N → ℝ, obj u =
      (μ * l1NormVec u + (ρ / 2) * euclidNormSq (u - v)) -
        (1 / (2 * ρ)) * dotProduct lam2 lam2 := by
    intro u
    have huv : u - v = (u - L *ᵥ y) + ρ⁻¹ • lam2 := by simp only [v]; abel
    dsimp only [obj]
    rw [euclidNormSq_eq_dotProduct (u - L *ᵥ y), euclidNormSq_eq_dotProduct (u - v), huv]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (u - L *ᵥ y) lam2]
    field_simp [hρ.ne']
    ring
  obtain ⟨hle, huniq⟩ := softThreshold_isUniqueMin hμ hρ v z
  have hzStar_eq : zStar = softThreshold (μ / ρ) v := rfl
  rw [hsq zStar, hsq z, hzStar_eq]
  exact ⟨by linarith, fun h ↦ huniq (by linarith)⟩

/-- `y`-subproblem system matrix `Lᵀ * L + I` (L555). -/
def admmYMatrix {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Lᵀ * L + (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Unconditional positive definiteness of `Lᵀ * L + I`. -/
theorem posDef_admmYMatrix {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) :
    (admmYMatrix L).PosDef := by
  have h1 : (Lᵀ * L).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  have h2 : (1 : Matrix (Fin N) (Fin N) ℝ).PosDef := Matrix.PosDef.one
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (h1.isHermitian.add h2.isHermitian) fun x hx ↦ ?_
  have h1_nn := h1.dotProduct_mulVec_nonneg x
  have h2_pos := h2.dotProduct_mulVec_pos hx
  simp only [star_trivial, admmYMatrix, Matrix.add_mulVec, dotProduct_add] at h1_nn h2_pos ⊢
  linarith

/-- Closed-form `y`-subproblem update (L555):
`y^{(k+1)} = (L_ωᵀ L_ω + I)⁻¹ (L_ωᵀ (z + λ₂ / ρ) + x + λ₁ / ρ)`. -/
noncomputable def admmYUpdate {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ)
    (x z lam1 lam2 : Fin N → ℝ) : Fin N → ℝ :=
  (admmYMatrix L)⁻¹ *ᵥ (Lᵀ *ᵥ (z + ρ⁻¹ • lam2) + x + ρ⁻¹ • lam1)

/-- `admmYUpdate` is the unique global minimizer of the `y`-subproblem objective
`⟨λ₁, x - y⟩ + ⟨λ₂, z - L y⟩ + (ρ / 2) * (‖x - y‖₂² + ‖z - L y‖₂²)` whenever `0 < ρ`. -/
theorem admmYUpdate_isUniqueMin {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (x z lam1 lam2 y : Fin N → ℝ) :
    let obj : (Fin N → ℝ) → ℝ := fun u ↦
      dotProduct lam1 (x - u) + dotProduct lam2 (z - L *ᵥ u) +
        (ρ / 2) * (euclidNormSq (x - u) + euclidNormSq (z - L *ᵥ u))
    let yStar := admmYUpdate L ρ x z lam1 lam2
    obj yStar ≤ obj y ∧ (obj y ≤ obj yStar → y = yStar) := by
  intro obj yStar
  have hpd := posDef_admmYMatrix L
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hnormeq : admmYMatrix L *ᵥ yStar = Lᵀ *ᵥ (z + ρ⁻¹ • lam2) + x + ρ⁻¹ • lam1 := by
    rw [show yStar = (admmYMatrix L)⁻¹ *ᵥ (Lᵀ *ᵥ (z + ρ⁻¹ • lam2) + x + ρ⁻¹ • lam1) from rfl,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  set d : Fin N → ℝ := y - yStar
  have hy : y = yStar + d := (add_sub_cancel yStar y).symm
  have hdiff : obj y - obj yStar = (ρ / 2) * dotProduct d (admmYMatrix L *ᵥ d) := by
    have hx_exp : euclidNormSq (x - y) - euclidNormSq (x - yStar) =
        dotProduct d d + 2 * (dotProduct d yStar - dotProduct d x) := by
      rw [euclidNormSq_eq_dotProduct, euclidNormSq_eq_dotProduct, hy,
        show x - (yStar + d) = (x - yStar) - d by abel]
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm (x - yStar) d]; ring
    have hz_exp : euclidNormSq (z - L *ᵥ y) - euclidNormSq (z - L *ᵥ yStar) =
        dotProduct d ((Lᵀ * L) *ᵥ d) +
          2 * (dotProduct d ((Lᵀ * L) *ᵥ yStar) - dotProduct d (Lᵀ *ᵥ z)) := by
      rw [euclidNormSq_eq_dotProduct, euclidNormSq_eq_dotProduct, hy, Matrix.mulVec_add,
        show z - (L *ᵥ yStar + L *ᵥ d) = (z - L *ᵥ yStar) - L *ᵥ d by abel]
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm (z - L *ᵥ yStar) (L *ᵥ d),
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec d Lᵀ, Matrix.vecMul_transpose]; ring
    have hlin1 : dotProduct lam1 (x - y) - dotProduct lam1 (x - yStar) = -dotProduct d lam1 := by
      rw [hy, show x - (yStar + d) = (x - yStar) - d by abel, dotProduct_sub,
        dotProduct_comm lam1 d]; ring
    have hlin2 : dotProduct lam2 (z - L *ᵥ y) - dotProduct lam2 (z - L *ᵥ yStar) =
        -dotProduct d (Lᵀ *ᵥ lam2) := by
      rw [hy, Matrix.mulVec_add, show z - (L *ᵥ yStar + L *ᵥ d) = (z - L *ᵥ yStar) - L *ᵥ d by abel,
        dotProduct_sub, dotProduct_comm lam2 (L *ᵥ d), Matrix.dotProduct_mulVec d Lᵀ,
        Matrix.vecMul_transpose]; ring
    have hrhs : ρ * dotProduct d (admmYMatrix L *ᵥ yStar) =
        ρ * dotProduct d (Lᵀ *ᵥ z) + dotProduct d (Lᵀ *ᵥ lam2) +
          ρ * dotProduct d x + dotProduct d lam1 := by
      rw [hnormeq, Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      field_simp [hρ.ne']
    have hlhs : ρ * dotProduct d (admmYMatrix L *ᵥ yStar) =
        ρ * dotProduct d ((Lᵀ * L) *ᵥ yStar) + ρ * dotProduct d yStar := by
      simp only [admmYMatrix, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]; ring
    have hd_quad : dotProduct d (admmYMatrix L *ᵥ d) =
        dotProduct d ((Lᵀ * L) *ᵥ d) + dotProduct d d := by
      simp only [admmYMatrix, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    calc obj y - obj yStar
        = (dotProduct lam1 (x - y) - dotProduct lam1 (x - yStar)) +
            (dotProduct lam2 (z - L *ᵥ y) - dotProduct lam2 (z - L *ᵥ yStar)) +
            (ρ / 2) * ((euclidNormSq (x - y) - euclidNormSq (x - yStar)) +
              (euclidNormSq (z - L *ᵥ y) - euclidNormSq (z - L *ᵥ yStar))) := by
          dsimp only [obj]; ring
      _ = (ρ / 2) * dotProduct d (admmYMatrix L *ᵥ d) := by
          rw [hx_exp, hz_exp, hlin1, hlin2, hd_quad]
          linarith
  refine ⟨?_, fun hle ↦ ?_⟩
  · have hnn := hpd.posSemidef.dotProduct_mulVec_nonneg d
    rw [star_trivial] at hnn
    have hρ2 : 0 ≤ ρ / 2 := by positivity
    nlinarith
  · by_contra hne
    have hpos := hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial] at hpos
    have hρ2 : 0 < ρ / 2 := by positivity
    nlinarith

/-- Stacked least-squares matrix `L̂ = [L_ω ; I]` (``). -/
def stackedLaplacianMatrix {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N) ℝ :=
  Matrix.fromRows L (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Stacked least-squares right-hand side `v̂ = [z + λ₂ / ρ ; x + λ₁ / ρ]` (``). -/
noncomputable def stackedLsqrRHS {N : ℕ} (ρ : ℝ) (x z lam1 lam2 : Fin N → ℝ) :
    Fin N ⊕ Fin N → ℝ :=
  Sum.elim (z + ρ⁻¹ • lam2) (x + ρ⁻¹ • lam1)

/-- Normal matrix identity `L̂ᵀ L̂ = Lᵀ L + I = admmYMatrix L` (``). -/
theorem stackedLaplacianMatrix_transpose_mul_self {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) :
    (stackedLaplacianMatrix L)ᵀ * stackedLaplacianMatrix L = admmYMatrix L := by
  rw [stackedLaplacianMatrix, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_one, Matrix.one_mul, admmYMatrix]

/-- Normal RHS identity `L̂ᵀ v̂ = Lᵀ (z + λ₂ / ρ) + x + λ₁ / ρ` (``). -/
theorem stackedLaplacianMatrix_transpose_mulVec {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ)
    (x z lam1 lam2 : Fin N → ℝ) :
    (stackedLaplacianMatrix L)ᵀ *ᵥ stackedLsqrRHS ρ x z lam1 lam2 =
      Lᵀ *ᵥ (z + ρ⁻¹ • lam2) + x + ρ⁻¹ • lam1 := by
  rw [stackedLaplacianMatrix, stackedLsqrRHS, Matrix.transpose_fromRows, Matrix.fromCols_mulVec,
    Matrix.transpose_one, Matrix.one_mulVec, add_assoc]
  rfl

/-- `admmYUpdate` is the unique least-squares minimizer of `‖L̂ y - v̂‖₂²` (``). -/
theorem admmYUpdate_isUniqueLeastSquares {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ)
    (x z lam1 lam2 y : Fin N → ℝ) :
    let Lhat := stackedLaplacianMatrix L
    let vhat := stackedLsqrRHS ρ x z lam1 lam2
    let yStar := admmYUpdate L ρ x z lam1 lam2
    euclidNormSq (Lhat *ᵥ yStar - vhat) ≤ euclidNormSq (Lhat *ᵥ y - vhat) ∧
      (euclidNormSq (Lhat *ᵥ y - vhat) ≤ euclidNormSq (Lhat *ᵥ yStar - vhat) → y = yStar) := by
  intro Lhat vhat yStar
  have hpd := posDef_admmYMatrix L
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hnormeq : (Lhatᵀ * Lhat) *ᵥ yStar = Lhatᵀ *ᵥ vhat := by
    rw [stackedLaplacianMatrix_transpose_mul_self, stackedLaplacianMatrix_transpose_mulVec]
    exact (Matrix.mulVec_mulVec _ _ _).trans (by
      rw [Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec])
  set d : Fin N → ℝ := y - yStar
  have hy : y = yStar + d := (add_sub_cancel yStar y).symm
  have hdiff : euclidNormSq (Lhat *ᵥ y - vhat) - euclidNormSq (Lhat *ᵥ yStar - vhat) =
      dotProduct d ((Lhatᵀ * Lhat) *ᵥ d) := by
    rw [euclidNormSq_eq_dotProduct, euclidNormSq_eq_dotProduct, hy, Matrix.mulVec_add,
      add_sub_right_comm]
    simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct,
      dotProduct_comm (Lhat *ᵥ yStar - vhat) (Lhat *ᵥ d), ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec d Lhatᵀ, Matrix.vecMul_transpose]
    have h0 : dotProduct d ((Lhatᵀ * Lhat) *ᵥ yStar) - dotProduct d (Lhatᵀ *ᵥ vhat) = 0 := by
      rw [hnormeq, sub_self]
    have hc1 : dotProduct vhat (Lhat *ᵥ yStar) = dotProduct (Lhat *ᵥ yStar) vhat :=
      dotProduct_comm _ _
    have hc2 : dotProduct vhat (Lhat *ᵥ d) = dotProduct (Lhat *ᵥ d) vhat := dotProduct_comm _ _
    have hc3 : dotProduct (Lhat *ᵥ yStar) (Lhat *ᵥ d) = dotProduct (Lhat *ᵥ d) (Lhat *ᵥ yStar) :=
      dotProduct_comm _ _
    have hc4 : dotProduct (Lhat *ᵥ d) (Lhat *ᵥ yStar) = dotProduct d ((Lhatᵀ * Lhat) *ᵥ yStar) := by
      rw [dotProduct_comm (Lhat *ᵥ d), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.mulVec_mulVec, dotProduct_comm]
    have hc5 : dotProduct (Lhat *ᵥ d) vhat = dotProduct d (Lhatᵀ *ᵥ vhat) := by
      rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
    linarith
  have hpd_Lhat : (Lhatᵀ * Lhat).PosDef := by
    rw [stackedLaplacianMatrix_transpose_mul_self]
    exact hpd
  refine ⟨?_, fun hle ↦ ?_⟩
  · have hnn := hpd_Lhat.posSemidef.dotProduct_mulVec_nonneg d
    rw [star_trivial] at hnn; linarith
  · by_contra hne
    have hpos := hpd_Lhat.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial] at hpos; linarith

/-- LSQR Krylov subspace containment and finite termination at `admmYUpdate` in at most `N`
steps (L579–584), connecting `stackedLaplacianMatrix L` to `Matrix.lsqrIterate`. -/
theorem lsqrYUpdate_krylov_and_finite_conv {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ)
    (x z lam1 lam2 : Fin N → ℝ) (j : ℕ) :
    let Lhat := stackedLaplacianMatrix L
    let vEucl : EuclideanSpace ℝ (Fin N ⊕ Fin N) := WithLp.toLp 2 (stackedLsqrRHS ρ x z lam1 lam2)
    Lhat.lsqrIterate vEucl 0 j ∈
        Module.End.krylovSubspace (Lhatᴴ * Lhat).toEuclideanLin (Lhatᴴ.toEuclideanLin vEucl) j ∧
      (N ≤ j → WithLp.ofLp (Lhat.lsqrIterate vEucl 0 j) = admmYUpdate L ρ x z lam1 lam2) := by
  intro Lhat vEucl
  have hpd : (Lhatᴴ * Lhat).PosDef := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, stackedLaplacianMatrix_transpose_mul_self]
    exact posDef_admmYMatrix L
  refine ⟨?_, fun hj ↦ ?_⟩
  · have hmem := Matrix.lsqrIterate_sub_mem_krylovSubspace hpd vEucl 0 j
    simpa only [sub_zero, map_zero] using hmem
  · have hnorm := Matrix.normal_eq_lsqrIterate_of_card_le hpd vEucl 0 (by simpa using hj)
    have hmul : (Lhatᵀ * Lhat) *ᵥ WithLp.ofLp (Lhat.lsqrIterate vEucl 0 j) =
        Lhatᵀ *ᵥ stackedLsqrRHS ρ x z lam1 lam2 := congrArg (WithLp.ofLp (p := 2)) hnorm
    rw [stackedLaplacianMatrix_transpose_mul_self, stackedLaplacianMatrix_transpose_mulVec] at hmul
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_admmYMatrix L).isUnit
    calc WithLp.ofLp (Lhat.lsqrIterate vEucl 0 j)
        = ((admmYMatrix L)⁻¹ * admmYMatrix L) *ᵥ WithLp.ofLp (Lhat.lsqrIterate vEucl 0 j) := by
            rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
      _ = (admmYMatrix L)⁻¹ *ᵥ (admmYMatrix L *ᵥ WithLp.ofLp (Lhat.lsqrIterate vEucl 0 j)) := by
            rw [Matrix.mulVec_mulVec]
      _ = admmYUpdate L ρ x z lam1 lam2 := by rw [hmul]; rfl

/-- Least-squares Krylov subspace optimality of the `j`-th LSQR iterate for the stacked
Laplacian system (L579–583). -/
theorem lsqrYUpdate_isLeast_krylov {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ)
    (x z lam1 lam2 : Fin N → ℝ) (j : ℕ) :
    let Lhat := stackedLaplacianMatrix L
    let vEucl : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
      WithLp.toLp 2 (stackedLsqrRHS ρ x z lam1 lam2)
    let K := Module.End.krylovSubspace (Lhatᴴ * Lhat).toEuclideanLin (Lhatᴴ.toEuclideanLin vEucl) j
    ∀ u ∈ K, ‖vEucl - Lhat.toEuclideanLin (Lhat.lsqrIterate vEucl 0 j)‖ ≤
      ‖vEucl - Lhat.toEuclideanLin u‖ := by
  intro Lhat vEucl K u hu
  have hpd : (Lhatᴴ * Lhat).PosDef := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, stackedLaplacianMatrix_transpose_mul_self]
    exact posDef_admmYMatrix L
  have hleast := (Matrix.isLeast_norm_sub_lsqrIterate hpd vEucl 0 j).2
  refine hleast ⟨u, ?_, rfl⟩
  simpa only [sub_zero, map_zero] using hu

/-- Mathematical equivalence between LSQR on the stacked system `(Lhat, vhat)` and Conjugate
Gradients on the normal equations `(admmYMatrix L, Lᵀ (z + λ₂ / ρ) + x + λ₁ / ρ)` (L584). -/
theorem lsqrYUpdate_eq_cgIterate {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ)
    (x z lam1 lam2 : Fin N → ℝ) (j : ℕ) :
    let Lhat := stackedLaplacianMatrix L
    let vEucl : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
      WithLp.toLp 2 (stackedLsqrRHS ρ x z lam1 lam2)
    Lhat.lsqrIterate vEucl 0 j =
      (admmYMatrix L).cgIterate
        (WithLp.toLp 2 (Lᵀ *ᵥ (z + ρ⁻¹ • lam2) + x + ρ⁻¹ • lam1)) 0 j := by
  intro Lhat vEucl
  rw [Matrix.lsqrIterate_eq_cgIterate]
  have hmat : Lhatᴴ * Lhat = admmYMatrix L := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, stackedLaplacianMatrix_transpose_mul_self]
  have hrhs : Lhatᴴ.toEuclideanLin vEucl =
      WithLp.toLp 2 (Lᵀ *ᵥ (z + ρ⁻¹ • lam2) + x + ρ⁻¹ • lam1) := by
    rw [← stackedLaplacianMatrix_transpose_mulVec L ρ x z lam1 lam2]
    ext i
    simp [Lhat, vEucl, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hmat, hrhs]

/-- Spectral condition-number convergence bound for LSQR on the stacked system `(Lhat, vhat)`
starting from `0` (L584):
`‖Lhat (y_j - y_⋆)‖₂ ≤ 2 ((√κ - 1) / (√κ + 1))^j ‖Lhat y_⋆‖₂`, where `κ = κ₂(Lᵀ L + I)`. -/
theorem lsqrYUpdate_condNumber_bound {N : ℕ} [NeZero N] (L : Matrix (Fin N) (Fin N) ℝ) (ρ : ℝ)
    (x z lam1 lam2 : Fin N → ℝ) (j : ℕ) :
    let Lhat := stackedLaplacianMatrix L
    let vEucl : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
      WithLp.toLp 2 (stackedLsqrRHS ρ x z lam1 lam2)
    let yEucl : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (admmYUpdate L ρ x z lam1 lam2)
    let κ := (admmYMatrix L).l2CondNumber
    ‖Lhat.toEuclideanLin (Lhat.lsqrIterate vEucl 0 j - yEucl)‖ ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ j * ‖Lhat.toEuclideanLin yEucl‖ := by
  intro Lhat vEucl yEucl κ
  have hpd : (Lhatᴴ * Lhat).PosDef := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, stackedLaplacianMatrix_transpose_mul_self]
    exact posDef_admmYMatrix L
  have hmat : Lhatᴴ * Lhat = admmYMatrix L := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, stackedLaplacianMatrix_transpose_mul_self]
  have hpinv : Lhat.pinv.toEuclideanLin vEucl = yEucl := by
    have hcard : Lhat.lsqrIterate vEucl 0 N = Lhat.pinv.toEuclideanLin vEucl :=
      Matrix.lsqrIterate_eq_pinv_of_card_le hpd vEucl 0 (by simp)
    have hconv := (lsqrYUpdate_krylov_and_finite_conv L ρ x z lam1 lam2 N).2 le_rfl
    rw [← hcard]
    ext i
    exact congrFun hconv i
  have hbound := Matrix.norm_toEuclideanLin_lsqrIterate_sub_le_l2CondNumber hpd vEucl 0 j
  dsimp only at hbound
  rw [hpinv, hmat, zero_sub, map_neg, norm_neg] at hbound
  exact hbound

/-- Closed-form `w`-subproblem update (L556): `w^{(k+1)} = (x^{(k+1)} + λ₃ / ρ)_+`. -/
noncomputable def admmWUpdate {N : ℕ} (ρ : ℝ) (x lam3 : Fin N → ℝ) : Fin N → ℝ :=
  nonnegProj (x + ρ⁻¹ • lam3)

lemma admmWUpdate_mem_nonnegCone {N : ℕ} (ρ : ℝ) (x lam3 : Fin N → ℝ) :
    admmWUpdate ρ x lam3 ∈ nonnegCone N :=
  nonnegProj_mem_nonnegCone _

/-- `admmWUpdate` is the unique global minimizer of the `w`-subproblem objective
`ι₀(w) + ⟨λ₃, x - w⟩ + (ρ / 2) * ‖x - w‖₂²` whenever `0 < ρ`. -/
theorem admmWUpdate_isUniqueMin {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (x lam3 w : Fin N → ℝ) :
    let obj : (Fin N → ℝ) → EReal := fun u ↦
      nonnegConeIndicator u +
        ((dotProduct lam3 (x - u) + (ρ / 2) * euclidNormSq (x - u) : ℝ) : EReal)
    let wStar := admmWUpdate ρ x lam3
    obj wStar ≤ obj w ∧ (obj w ≤ obj wStar → w = wStar) := by
  intro obj wStar
  let v : Fin N → ℝ := x + ρ⁻¹ • lam3
  have hsq : ∀ u : Fin N → ℝ, obj u =
      (nonnegConeIndicator u + (((ρ / 2) * euclidNormSq (u - v) : ℝ) : EReal)) +
        (((-(1 / (2 * ρ)) * dotProduct lam3 lam3 : ℝ)) : EReal) := by
    intro u
    have huv : u - v = -((x - u) + ρ⁻¹ • lam3) := by simp only [v]; abel
    have hnorm : euclidNormSq (u - v) = euclidNormSq ((x - u) + ρ⁻¹ • lam3) := by
      rw [huv, euclidNormSq, euclidNormSq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hreal : dotProduct lam3 (x - u) + (ρ / 2) * euclidNormSq (x - u) =
        (ρ / 2) * euclidNormSq (u - v) + (-(1 / (2 * ρ)) * dotProduct lam3 lam3) := by
      rw [hnorm, euclidNormSq_eq_dotProduct ((x - u) + ρ⁻¹ • lam3),
        euclidNormSq_eq_dotProduct (x - u)]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_comm (x - u) lam3]
      field_simp [hρ.ne']
      ring
    dsimp only [obj]
    rw [hreal, EReal.coe_add, add_assoc]
  obtain ⟨hle, huniq⟩ := nonnegProj_isUniqueMin hρ v w
  have hwStar_eq : wStar = nonnegProj v := rfl
  rw [hsq wStar, hsq w, hwStar_eq]
  refine ⟨add_le_add hle le_rfl, fun h ↦ huniq ?_⟩
  let c : ℝ := -(1 / (2 * ρ)) * dotProduct lam3 lam3
  have hadd := add_le_add h (le_rfl : ((-c : ℝ) : EReal) ≤ _)
  rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
    add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at hadd

end SubproblemClosedForms

/-! ### 3. Augmented Lagrangian Multiplier-Sign Disproof (L484 / L543 vs L553) -/

section MultiplierSignErratum

/-- Disproof on `N = 1`: with the literal minus sign `-⟨λ, r⟩` written in L484/L543 instead of
`+⟨λ, r⟩`, minimizing the `x`-subproblem yields `(Aᵀ A + 2ρ I)⁻¹ (Aᵀ b^δ + ρ y + λ₁ + ρ w + λ₃)`,
which differs from L553 (`admmXUpdate`) whenever `λ₁ + λ₃ ≠ 0`. -/
theorem erratum3_negSignAugLagrangian_xMin_shift :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let bDelta : Fin 1 → ℝ := fun _ ↦ 0
    let y : Fin 1 → ℝ := fun _ ↦ 0
    let w : Fin 1 → ℝ := fun _ ↦ 0
    let lam1 : Fin 1 → ℝ := fun _ ↦ 1
    let lam3 : Fin 1 → ℝ := fun _ ↦ 0
    let ρ : ℝ := 1
    let literalNegObj : (Fin 1 → ℝ) → ℝ := fun u ↦
      (1 / 2 : ℝ) * euclidNormSq (A *ᵥ u - bDelta) -
        dotProduct lam1 (u - y) - dotProduct lam3 (u - w) +
        (ρ / 2) * (euclidNormSq (u - y) + euclidNormSq (u - w))
    let xLiteralMin : Fin 1 → ℝ := fun _ ↦ 1 / 3
    (∀ u : Fin 1 → ℝ, literalNegObj xLiteralMin ≤ literalNegObj u) ∧
      admmXUpdate A bDelta ρ y w lam1 lam3 = (fun _ ↦ -(1 / 3)) ∧
      xLiteralMin ≠ admmXUpdate A bDelta ρ y w lam1 lam3 := by
  intro A bDelta y w lam1 lam3 ρ literalNegObj xLiteralMin
  have hobj_eval : ∀ u : Fin 1 → ℝ, literalNegObj u = (3 / 2 : ℝ) * (u 0) ^ 2 - u 0 := fun u ↦ by
    simp only [literalNegObj, euclidNormSq, dotProduct, Fin.sum_univ_one, A, bDelta, y, w, lam1,
      lam3, ρ, Matrix.one_mulVec, Pi.sub_apply]
    ring
  have hmin : ∀ u : Fin 1 → ℝ, literalNegObj xLiteralMin ≤ literalNegObj u := fun u ↦ by
    rw [hobj_eval, hobj_eval]
    dsimp only [xLiteralMin]
    nlinarith [sq_nonneg (u 0 - 1 / 3)]
  have hupd : admmXUpdate A bDelta ρ y w lam1 lam3 = fun _ ↦ -(1 / 3) := by
    have hpd := posDef_admmXMatrix A (show (0 : ℝ) < ρ by norm_num)
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
    have hmul : admmXMatrix A ρ *ᵥ (fun _ : Fin 1 ↦ -(1 / 3 : ℝ)) =
        Aᵀ *ᵥ bDelta + ρ • y - lam1 + ρ • w - lam3 := by
      ext i; fin_cases i
      simp [admmXMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, A, bDelta, y, w, lam1, lam3, ρ]
      norm_num
    calc admmXUpdate A bDelta ρ y w lam1 lam3
        = (admmXMatrix A ρ)⁻¹ *ᵥ (admmXMatrix A ρ *ᵥ fun _ ↦ -(1 / 3 : ℝ)) := by rw [hmul]; rfl
      _ = ((admmXMatrix A ρ)⁻¹ * admmXMatrix A ρ) *ᵥ fun _ ↦ -(1 / 3 : ℝ) :=
            Matrix.mulVec_mulVec _ _ _
      _ = fun _ ↦ -(1 / 3 : ℝ) := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  refine ⟨hmin, hupd, fun h ↦ ?_⟩
  rw [hupd] at h
  have h0 := congrFun h 0
  dsimp only [xLiteralMin] at h0
  norm_num at h0

end MultiplierSignErratum

end Papers.arxiv_2102_10327
