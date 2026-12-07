module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Li, Wendi Yu, Yao Yao, Wei Tong,
   Yingbin Liang, Qihang Lin, Tianbao Yang, "A Retention-Centric Framework for Continual
   Learning with Guaranteed Model Developmental Safety", arXiv:2410.03955 (v1),
   https://arxiv.org/abs/2410.03955. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03955.ValueVariance

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Shared Batch Gradient Variance and Four-Term Young Decomposition Helpers

This module proves the reusable batch-subset variance, second-moment domination, four-term
Young decomposition, and value-tracking split bounds used by Lemmas 5 and 8 of
`arXiv:2410.03955v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.norm_four_term_young`,
  `Papers.arxiv_2410_03955.norm_finset_mean_sq_le`: four-term Hilbert-space Young inequality and
  finite-average Cauchy--Schwarz norm bound.
* `Papers.arxiv_2410_03955.integrable_and_integral_norm_sq_le`,
  `Papers.arxiv_2410_03955.batchGradEst_centered_bound`: uniform second-moment bound and
  centered without-replacement batch gradient estimator covariance/orthogonality bounds.
* `Papers.arxiv_2410_03955.fourTerm_batch_expectation_le`,
  `Papers.arxiv_2410_03955.val_err_split_expectation_le`: four-term batch conditional
  expectation decomposition and moving-average error-split bound.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Common Young, variance-decomposition, and tracking-error steps of Appendix B.3
    (`\label{eqn:lemma1}` and `\label{eqn:lemma3}`, lines 1677--2002).

-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

section BatchGradientHelpers

/-- Four-term Hilbert-space Young inequality for `0 < θ`, preserving exact cross-terms with the
centered noise vector `t₄`. -/
theorem norm_four_term_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : ℝ} (hθ : 0 < θ) (t₁ t₂ t₃ t₄ : E) :
    ‖t₁ + t₂ + t₃ + t₄‖ ^ 2 ≤
      (1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 +
        ((2 + 3 * θ) / θ) * ‖t₃‖ ^ 2 + 2 * ‖t₄‖ ^ 2 +
        2 * ⟪t₁, t₄⟫_ℝ + 2 * ⟪t₂, t₄⟫_ℝ := by
  have hy_pos : ∀ {c : ℝ} (hc : 0 < c) (u v : E),
      2 * ⟪u, v⟫_ℝ ≤ c * ‖u‖ ^ 2 + c⁻¹ * ‖v‖ ^ 2 := fun {c} hc u v ↦ by
    have h0 : 0 ≤ ‖Real.sqrt c • u - (Real.sqrt c)⁻¹ • v‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hc), abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hc)),
      mul_pow, mul_pow, inv_pow, Real.sq_sqrt hc.le, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← mul_assoc] at h0
    have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hmul : 2 * Real.sqrt c * (Real.sqrt c)⁻¹ = 2 := by field_simp
    rw [hmul] at h0; linarith
  have hb12 := hy_pos (half_pos hθ) t₁ t₂
  have hb13 := hy_pos (half_pos hθ) t₁ t₃
  have hb23 := hy_pos one_pos t₂ t₃
  have hb34 := hy_pos one_pos t₃ t₄
  have hinv_half : (θ / 2)⁻¹ = 2 * θ⁻¹ := by field_simp
  rw [hinv_half] at hb12 hb13; rw [inv_one, one_mul, one_mul] at hb23 hb34
  have hc1 : ‖t₁‖ ^ 2 + θ / 2 * ‖t₁‖ ^ 2 + θ / 2 * ‖t₁‖ ^ 2 = (1 + θ) * ‖t₁‖ ^ 2 := by ring
  have hc2 : ‖t₂‖ ^ 2 + 2 * θ⁻¹ * ‖t₂‖ ^ 2 + ‖t₂‖ ^ 2 = 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 := by ring
  have hc3 : ‖t₃‖ ^ 2 + 2 * θ⁻¹ * ‖t₃‖ ^ 2 + ‖t₃‖ ^ 2 + ‖t₃‖ ^ 2 =
      ((2 + 3 * θ) / θ) * ‖t₃‖ ^ 2 := by field_simp; ring
  have hn1 := norm_add_sq_real (t₁ + t₂ + t₃) t₄
  have hn2 := norm_add_sq_real (t₁ + t₂) t₃
  have hn3 := norm_add_sq_real t₁ t₂
  have hi1 := inner_add_left (𝕜 := ℝ) (E := E) (t₁ + t₂) t₃ t₄
  have hi2 := inner_add_left (𝕜 := ℝ) (E := E) t₁ t₂ t₄
  have hi3 := inner_add_left (𝕜 := ℝ) (E := E) t₁ t₂ t₃
  linarith

/-- Jensen's / Cauchy--Schwarz bound on the squared norm of a finite average over a `b`-subset. -/
theorem norm_finset_mean_sq_le {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) {b : ℕ} (hb : s.card = b) (hb1 : 1 ≤ b) (z : ι → E) :
    ‖(b : ℝ)⁻¹ • ∑ i ∈ s, z i‖ ^ 2 ≤ (b : ℝ)⁻¹ * ∑ i ∈ s, ‖z i‖ ^ 2 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hb1)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hbR), mul_pow]
  have hsum_sq : (∑ i ∈ s, ‖z i‖) ^ 2 ≤ (b : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
    have hsq : 2 * (∑ i ∈ s, ‖z i‖) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (2 * ‖z i‖ * ‖z j‖) := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hle : ∑ i ∈ s, ∑ j ∈ s, (2 * ‖z i‖ * ‖z j‖) ≤
        ∑ i ∈ s, ∑ j ∈ s, (‖z i‖ ^ 2 + ‖z j‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        nlinarith [sq_nonneg (‖z i‖ - ‖z j‖)]
    have hrhs : ∑ i ∈ s, ∑ j ∈ s, (‖z i‖ ^ 2 + ‖z j‖ ^ 2) =
        2 * (b : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, hb, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    linarith
  calc (b : ℝ)⁻¹ ^ 2 * ‖∑ i ∈ s, z i‖ ^ 2
      ≤ (b : ℝ)⁻¹ ^ 2 * ((b : ℝ) * ∑ i ∈ s, ‖z i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s z) 2).trans hsum_sq) (by positivity)
    _ = (b : ℝ)⁻¹ * ∑ i ∈ s, ‖z i‖ ^ 2 := by field_simp

/-- Second-moment integrability and bound $\mathbb{E}\|\hat{\nabla}\varphi(w)\|^2 \le
(\sigma_{\mathrm{grad}} + L_{\mathrm{grad}})^2$ under `EstimatorVarianceBound`. -/
theorem integrable_and_integral_norm_sq_le {W Ξ : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {σ_val σ_grad L_grad : ℝ} {b_in : ℕ}
    {φ : W → ℝ} {grad : W → W} {φHat : W → Ξ → ℝ} {gradHat : W → Ξ → W}
    (hest : EstimatorVarianceBound μ σ_val σ_grad b_in φ grad φHat gradHat)
    (w : W) (hng : ‖grad w‖ ≤ L_grad) (hL : 0 ≤ L_grad) :
    Integrable (fun ξ ↦ ‖gradHat w ξ‖ ^ 2) μ ∧
      ∫ ξ, ‖gradHat w ξ‖ ^ 2 ∂μ ≤ (σ_grad + L_grad) ^ 2 := by
  rcases estimatorVarianceBound_iff.mp hest with
    ⟨_, hσ_grad, hbin, _, _, _, _, hint_g, hint_gsq, hunb_g, hvar_g⟩
  have hexp : (fun ξ ↦ ‖gradHat w ξ‖ ^ 2) = fun ξ ↦
      ‖gradHat w ξ - grad w‖ ^ 2 + 2 * ⟪grad w, gradHat w ξ - grad w⟫_ℝ + ‖grad w‖ ^ 2 := by
    ext ξ; have h := norm_add_sq_real (gradHat w ξ - grad w) (grad w)
    rw [sub_add_cancel, real_inner_comm] at h; linarith
  have hint_sub : Integrable (fun ξ ↦ gradHat w ξ - grad w) μ :=
    (hint_g w).sub (integrable_const (grad w))
  have hint_in : Integrable (fun ξ ↦ 2 * ⟪grad w, gradHat w ξ - grad w⟫_ℝ) μ :=
    ((innerSL ℝ (grad w)).integrable_comp hint_sub).const_mul 2
  refine ⟨by rw [hexp]; exact ((hint_gsq w).add hint_in).add (integrable_const _), ?_⟩
  have hin0 : ∫ ξ, 2 * ⟪grad w, gradHat w ξ - grad w⟫_ℝ ∂μ = 0 := by
    rw [integral_const_mul]
    have hc := (innerSL ℝ (grad w)).integral_comp_comm hint_sub
    simp only [innerSL_apply_apply] at hc
    rw [hc, integral_sub (hint_g w) (integrable_const _), hunb_g w,
      integral_const, probReal_univ, one_smul, sub_self, inner_zero_right, mul_zero]
  rw [hexp, integral_add3 (hint_gsq w) hint_in (integrable_const _), hin0,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h1 : σ_grad ^ 2 / (b_in : ℝ) ≤ σ_grad ^ 2 :=
    div_le_self (sq_nonneg _) (Nat.one_le_cast.mpr hbin)
  nlinarith [hvar_g w, pow_le_pow_left₀ (norm_nonneg _) hng 2, mul_nonneg hσ_grad hL]

/-- Integrability, zero-mean orthogonality, and variance bound for a uniformly sampled weighted
without-replacement batch gradient estimator. -/
theorem batchGradEst_centered_bound {W Ξ : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {n b b_in : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {C_coef σ_grad L_grad : ℝ}
    (coef : Fin n → ℝ) (grad : Fin n → W) (gradHat : Fin n → Ξ → W)
    (hcoef : ∀ i, |coef i| ≤ C_coef) (hng : ∀ i, ‖grad i‖ ≤ L_grad)
    (hint_g : ∀ i, Integrable (gradHat i) μ)
    (hint_gsq : ∀ i, Integrable (fun ξ ↦ ‖gradHat i ξ - grad i‖ ^ 2) μ)
    (hunb : ∀ i, ∫ ξ, gradHat i ξ ∂μ = grad i)
    (hvar : ∀ i, ∫ ξ, ‖gradHat i ξ - grad i‖ ^ 2 ∂μ ≤ σ_grad ^ 2 / (b_in : ℝ)) :
    let ZHat : BatchSubsets n b → Ξ → W := fun B ξ ↦
      (b : ℝ)⁻¹ • ∑ i ∈ B.1, coef i • gradHat i ξ
    let ZBar : W := (n : ℝ)⁻¹ • ∑ i : Fin n, coef i • grad i
    (∀ B : BatchSubsets n b, Integrable (fun ξ ↦ ZHat B ξ - ZBar) μ) ∧
    (∀ B : BatchSubsets n b, Integrable (fun ξ ↦ ‖ZHat B ξ - ZBar‖ ^ 2) μ) ∧
    (∀ c : W, (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
      ∑ B : BatchSubsets n b, ∫ ξ, ⟪c, ZHat B ξ - ZBar⟫_ℝ ∂μ = 0) ∧
    ((Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
      ∑ B : BatchSubsets n b, ∫ ξ, ‖ZHat B ξ - ZBar‖ ^ 2 ∂μ ≤
        C_coef ^ 2 * (σ_grad ^ 2 / (b_in : ℝ) + L_grad ^ 2 / (b : ℝ))) := by
  intro ZHat ZBar
  have hn : 0 < n := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hb1) hbn
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hb1)
  have : Nonempty (BatchSubsets n b) := nonempty_batchSubsets hbn
  have hN : (Fintype.card (BatchSubsets n b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let ZB : BatchSubsets n b → W := fun B ↦ (b : ℝ)⁻¹ • ∑ i ∈ B.1, coef i • grad i
  have hint_ZHat : ∀ B, Integrable (ZHat B) μ := fun B ↦
    (integrable_finsetSum _ fun i _ ↦ (hint_g i).smul (coef i)).smul (b : ℝ)⁻¹
  have hint_sub : ∀ B, Integrable (fun ξ ↦ ZHat B ξ - ZBar) μ :=
    fun B ↦ (hint_ZHat B).sub (integrable_const _)
  have hint_ZB : ∀ B, ∫ ξ, ZHat B ξ ∂μ = ZB B := fun B ↦ by
    dsimp only [ZHat, ZB]
    have hs : ∫ ξ, ∑ i ∈ B.1, coef i • gradHat i ξ ∂μ = ∑ i ∈ B.1, coef i • grad i := by
      have hsum := integral_finsetSum B.1 (fun i _ ↦ (hint_g i).smul (coef i))
      refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      change ∫ ξ, coef i • gradHat i ξ ∂μ = coef i • grad i
      rw [integral_smul, hunb i]
    rw [integral_smul, hs]
  have hmean_ZB : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ • ∑ B, ZB B = ZBar := by
    dsimp only [ZB, ZBar]
    rw [← Finset.smul_sum, smul_comm, batchSubsets_mean_sum_eq hb1 hbn (fun i ↦ coef i • grad i),
      smul_smul]
    congr 1; field_simp
  have hint_diffZB : ∀ B, Integrable (fun ξ ↦ ‖ZHat B ξ - ZB B‖ ^ 2) μ := fun B ↦ by
    have hdom : Integrable
        (fun ξ ↦ (b : ℝ)⁻¹ * ∑ i ∈ B.1, coef i ^ 2 * ‖gradHat i ξ - grad i‖ ^ 2) μ :=
      (integrable_finsetSum _ fun i _ ↦ (hint_gsq i).const_mul _).const_mul _
    refine hdom.mono' (((hint_ZHat B).sub (integrable_const _)).aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have heq : ZHat B ξ - ZB B = (b : ℝ)⁻¹ • ∑ i ∈ B.1, coef i • (gradHat i ξ - grad i) := by
      dsimp only [ZHat, ZB]; rw [← smul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    rw [heq]; refine (norm_finset_mean_sq_le B.1 (batchSubsets_card B) hb1 _).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hexp_orth : ∀ B ξ, ‖ZHat B ξ - ZBar‖ ^ 2 =
      ‖ZHat B ξ - ZB B‖ ^ 2 + 2 * ⟪ZB B - ZBar, ZHat B ξ - ZB B⟫_ℝ + ‖ZB B - ZBar‖ ^ 2 :=
    fun B ξ ↦ by
      have h := norm_add_sq_real (ZHat B ξ - ZB B) (ZB B - ZBar)
      rw [sub_add_sub_cancel, real_inner_comm] at h; linarith
  have hint_in : ∀ B, Integrable (fun ξ ↦ 2 * ⟪ZB B - ZBar, ZHat B ξ - ZB B⟫_ℝ) μ := fun B ↦
    ((innerSL ℝ (ZB B - ZBar)).integrable_comp
      ((hint_ZHat B).sub (integrable_const _))).const_mul 2
  have hint_sq : ∀ B, Integrable (fun ξ ↦ ‖ZHat B ξ - ZBar‖ ^ 2) μ := fun B ↦ by
    simp_rw [hexp_orth B]; exact ((hint_diffZB B).add (hint_in B)).add (integrable_const _)
  refine ⟨hint_sub, hint_sq, fun c ↦ ?_, ?_⟩
  · have h1 : ∀ B, ∫ ξ, ⟪c, ZHat B ξ - ZBar⟫_ℝ ∂μ = ⟪c, ZB B - ZBar⟫_ℝ := fun B ↦ by
      have hc := (innerSL ℝ c).integral_comp_comm (hint_sub B)
      simp only [innerSL_apply_apply] at hc
      rw [hc, integral_sub (hint_ZHat B) (integrable_const _), hint_ZB B,
        integral_const, probReal_univ, one_smul]
    simp_rw [h1]; rw [← inner_sum, ← real_inner_smul_right, Finset.smul_sum]
    have hs : ∑ x, (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ • (ZB x - ZBar) =
        ((Fintype.card (BatchSubsets n b) : ℝ)⁻¹ • ∑ x, ZB x) - ZBar := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
        Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hN]
    rw [hs, hmean_ZB, sub_self, inner_zero_right]
  · have horth : ∀ B, ∫ ξ, ‖ZHat B ξ - ZBar‖ ^ 2 ∂μ =
        (∫ ξ, ‖ZHat B ξ - ZB B‖ ^ 2 ∂μ) + ‖ZB B - ZBar‖ ^ 2 := fun B ↦ by
      have hin0 : ∫ ξ, 2 * ⟪ZB B - ZBar, ZHat B ξ - ZB B⟫_ℝ ∂μ = 0 := by
        rw [integral_const_mul]
        have hc := (innerSL ℝ (ZB B - ZBar)).integral_comp_comm
          ((hint_ZHat B).sub (integrable_const (ZB B)))
        simp only [innerSL_apply_apply, Pi.sub_apply] at hc
        rw [hc, integral_sub (hint_ZHat B) (integrable_const (ZB B)), hint_ZB B,
          integral_const, probReal_univ, one_smul, sub_self, inner_zero_right, mul_zero]
      simp_rw [hexp_orth B]
      rw [integral_add3 (hint_diffZB B) (hint_in B) (integrable_const _), hin0, add_zero,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hinner : ∀ B, ∫ ξ, ‖ZHat B ξ - ZB B‖ ^ 2 ∂μ ≤ C_coef ^ 2 * (σ_grad ^ 2 / (b_in : ℝ)) :=
      fun B ↦ by
        have hdom : Integrable
            (fun ξ ↦ (b : ℝ)⁻¹ * ∑ i ∈ B.1, C_coef ^ 2 * ‖gradHat i ξ - grad i‖ ^ 2) μ :=
          (integrable_finsetSum _ fun i _ ↦ (hint_gsq i).const_mul _).const_mul _
        have hpt : ∀ ξ, ‖ZHat B ξ - ZB B‖ ^ 2 ≤
            (b : ℝ)⁻¹ * ∑ i ∈ B.1, C_coef ^ 2 * ‖gradHat i ξ - grad i‖ ^ 2 := fun ξ ↦ by
          have heq : ZHat B ξ - ZB B = (b : ℝ)⁻¹ • ∑ i ∈ B.1, coef i • (gradHat i ξ - grad i) := by
            dsimp only [ZHat, ZB]; rw [← smul_sub, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
          rw [heq]; refine (norm_finset_mean_sq_le B.1 (batchSubsets_card B) hb1 _).trans ?_
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_right
            (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoef i) 2) (sq_nonneg _)
        calc ∫ ξ, ‖ZHat B ξ - ZB B‖ ^ 2 ∂μ
            ≤ ∫ ξ, ((b : ℝ)⁻¹ * ∑ i ∈ B.1, C_coef ^ 2 * ‖gradHat i ξ - grad i‖ ^ 2) ∂μ :=
              integral_mono (hint_diffZB B) hdom hpt
          _ = (b : ℝ)⁻¹ * ∑ i ∈ B.1, C_coef ^ 2 * ∫ ξ, ‖gradHat i ξ - grad i‖ ^ 2 ∂μ := by
              have hsum := integral_finsetSum B.1 (fun i _ ↦ (hint_gsq i).const_mul (C_coef ^ 2))
              rw [integral_const_mul, hsum]
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
          _ ≤ (b : ℝ)⁻¹ * ∑ _ ∈ B.1, C_coef ^ 2 * (σ_grad ^ 2 / (b_in : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _)) (by positivity)
          _ = C_coef ^ 2 * (σ_grad ^ 2 / (b_in : ℝ)) := by
              rw [Finset.sum_const, batchSubsets_card B, nsmul_eq_mul, inv_mul_cancel_left₀ hbR.ne']
    have houter : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ * ∑ B, ‖ZB B - ZBar‖ ^ 2 ≤
        C_coef ^ 2 * (L_grad ^ 2 / (b : ℝ)) := by
      refine (batchSubsets_norm_mean_sub_sq_le hb1 hbn (fun i ↦ coef i • grad i)).trans ?_
      calc ((b : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n, ‖coef i • grad i‖ ^ 2
          ≤ ((b : ℝ) * (n : ℝ))⁻¹ * ∑ _ : Fin n, (C_coef ^ 2 * L_grad ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            rw [norm_smul, Real.norm_eq_abs, mul_pow]
            exact mul_le_mul
              (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoef i) 2)
              (pow_le_pow_left₀ (norm_nonneg _) (hng i) 2) (sq_nonneg _) (sq_nonneg _)
        _ = C_coef ^ 2 * (L_grad ^ 2 / (b : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    simp_rw [horth]; rw [Finset.sum_add_distrib, mul_add]
    have hin_avg : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
        ∑ B, ∫ ξ, ‖ZHat B ξ - ZB B‖ ^ 2 ∂μ ≤ C_coef ^ 2 * (σ_grad ^ 2 / (b_in : ℝ)) := by
      calc (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ * ∑ B, ∫ ξ, ‖ZHat B ξ - ZB B‖ ^ 2 ∂μ
          ≤ (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
              ∑ _ : BatchSubsets n b, C_coef ^ 2 * (σ_grad ^ 2 / (b_in : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B _ ↦ hinner B) (by positivity)
        _ = C_coef ^ 2 * (σ_grad ^ 2 / (b_in : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN]
    linarith

/-- Four-term batch conditional expectation bound combining smoothness contraction, Young cross
bounds, and orthogonality of `t₄`. -/
theorem fourTerm_batch_expectation_le {W Ξ : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {n b : ℕ} (hbn : b ≤ n) {θ L_tot step_sq : ℝ}
    (hθ0 : 0 < θ) (hθ3 : θ ≤ 1 / 3)
    (err_curr grad_diff : W) (t₃ t₄ : BatchSubsets n b → Ξ → W)
    (hlip : ‖grad_diff‖ ^ 2 ≤ L_tot ^ 2 * step_sq)
    (hint_t3 : ∀ B, Integrable (t₃ B) μ) (hint_t4 : ∀ B, Integrable (t₄ B) μ)
    (hint_t3_sq : ∀ B, Integrable (fun ξ ↦ ‖t₃ B ξ‖ ^ 2) μ)
    (hint_t4_sq : ∀ B, Integrable (fun ξ ↦ ‖t₄ B ξ‖ ^ 2) μ)
    (horth : ∀ c : W, (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
      ∑ B : BatchSubsets n b, ∫ ξ, ⟪c, t₄ B ξ⟫_ℝ ∂μ = 0) :
    let t₁ := (1 - θ) • err_curr
    let t₂ := (1 - θ) • grad_diff
    (∀ B, Integrable (fun ξ ↦ ‖t₁ + t₂ + t₃ B ξ + t₄ B ξ‖ ^ 2) μ) ∧
    ((Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
        ∑ B : BatchSubsets n b, ∫ ξ, ‖t₁ + t₂ + t₃ B ξ + t₄ B ξ‖ ^ 2 ∂μ ≤
      (1 - θ) * ‖err_curr‖ ^ 2 + (2 * L_tot ^ 2 / θ) * step_sq +
        ((2 + 3 * θ) / θ) * ((Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
          ∑ B : BatchSubsets n b, ∫ ξ, ‖t₃ B ξ‖ ^ 2 ∂μ) +
        2 * ((Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
          ∑ B : BatchSubsets n b, ∫ ξ, ‖t₄ B ξ‖ ^ 2 ∂μ)) := by
  intro t₁ t₂
  have : Nonempty (BatchSubsets n b) := nonempty_batchSubsets hbn
  have hN : (Fintype.card (BatchSubsets n b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hint_lhs : ∀ B, Integrable (fun ξ ↦ ‖t₁ + t₂ + t₃ B ξ + t₄ B ξ‖ ^ 2) μ := fun B ↦ by
    have hvec : Integrable (fun ξ ↦ t₁ + t₂ + t₃ B ξ + t₄ B ξ) μ :=
      ((integrable_const _).add (hint_t3 B)).add (hint_t4 B)
    have hdom : Integrable
        (fun ξ ↦ 2 * ‖t₁ + t₂‖ ^ 2 + 4 * ‖t₃ B ξ‖ ^ 2 + 4 * ‖t₄ B ξ‖ ^ 2) μ :=
      ((integrable_const _).add ((hint_t3_sq B).const_mul 4)).add ((hint_t4_sq B).const_mul 4)
    refine hdom.mono' (hvec.aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),
      show t₁ + t₂ + t₃ B ξ + t₄ B ξ = (t₁ + t₂) + (t₃ B ξ + t₄ B ξ) by abel]
    linarith [norm_add_sq_le_two (t₁ + t₂) (t₃ B ξ + t₄ B ξ), norm_add_sq_le_two (t₃ B ξ) (t₄ B ξ)]
  refine ⟨hint_lhs, ?_⟩
  have hB : ∀ B, ∫ ξ, ‖t₁ + t₂ + t₃ B ξ + t₄ B ξ‖ ^ 2 ∂μ ≤
      (1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 +
        ((2 + 3 * θ) / θ) * (∫ ξ, ‖t₃ B ξ‖ ^ 2 ∂μ) + 2 * (∫ ξ, ‖t₄ B ξ‖ ^ 2 ∂μ) +
        2 * (∫ ξ, ⟪t₁, t₄ B ξ⟫_ℝ ∂μ) + 2 * (∫ ξ, ⟪t₂, t₄ B ξ⟫_ℝ ∂μ) := fun B ↦ by
    have hi1 : Integrable (fun ξ ↦ 2 * ⟪t₁, t₄ B ξ⟫_ℝ) μ :=
      ((innerSL ℝ t₁).integrable_comp (hint_t4 B)).const_mul 2
    have hi2 : Integrable (fun ξ ↦ 2 * ⟪t₂, t₄ B ξ⟫_ℝ) μ :=
      ((innerSL ℝ t₂).integrable_comp (hint_t4 B)).const_mul 2
    have hp0 : Integrable (fun _ : Ξ ↦ (1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2) μ :=
      integrable_const _
    have hp1 := hp0.add ((hint_t3_sq B).const_mul ((2 + 3 * θ) / θ))
    have hp2 := hp1.add ((hint_t4_sq B).const_mul 2)
    have hp3 := hp2.add hi1
    have hm := integral_mono (hint_lhs B) (hp3.add hi2)
      (fun ξ ↦ norm_four_term_young hθ0 t₁ t₂ (t₃ B ξ) (t₄ B ξ))
    have ha1 : ∫ ξ, ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 +
          ((2 + 3 * θ) / θ) * ‖t₃ B ξ‖ ^ 2 + 2 * ‖t₄ B ξ‖ ^ 2 +
          2 * ⟪t₁, t₄ B ξ⟫_ℝ + 2 * ⟪t₂, t₄ B ξ⟫_ℝ) ∂μ =
        (∫ ξ, ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 +
            ((2 + 3 * θ) / θ) * ‖t₃ B ξ‖ ^ 2 + 2 * ‖t₄ B ξ‖ ^ 2 +
            2 * ⟪t₁, t₄ B ξ⟫_ℝ) ∂μ) + ∫ ξ, 2 * ⟪t₂, t₄ B ξ⟫_ℝ ∂μ := integral_add hp3 hi2
    have ha2 : ∫ ξ, ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 +
          ((2 + 3 * θ) / θ) * ‖t₃ B ξ‖ ^ 2 + 2 * ‖t₄ B ξ‖ ^ 2 +
          2 * ⟪t₁, t₄ B ξ⟫_ℝ) ∂μ =
        (∫ ξ, ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 +
            ((2 + 3 * θ) / θ) * ‖t₃ B ξ‖ ^ 2 + 2 * ‖t₄ B ξ‖ ^ 2) ∂μ) +
          ∫ ξ, 2 * ⟪t₁, t₄ B ξ⟫_ℝ ∂μ := integral_add hp2 hi1
    have ha3 : ∫ ξ, ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 +
          ((2 + 3 * θ) / θ) * ‖t₃ B ξ‖ ^ 2 + 2 * ‖t₄ B ξ‖ ^ 2) ∂μ =
        (∫ ξ, ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 +
            ((2 + 3 * θ) / θ) * ‖t₃ B ξ‖ ^ 2) ∂μ) +
          ∫ ξ, 2 * ‖t₄ B ξ‖ ^ 2 ∂μ := integral_add hp1 ((hint_t4_sq B).const_mul 2)
    have ha4 : ∫ ξ, ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 +
          ((2 + 3 * θ) / θ) * ‖t₃ B ξ‖ ^ 2) ∂μ =
        (∫ _ : Ξ, ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2) ∂μ) +
          ∫ ξ, ((2 + 3 * θ) / θ) * ‖t₃ B ξ‖ ^ 2 ∂μ :=
      integral_add hp0 ((hint_t3_sq B).const_mul ((2 + 3 * θ) / θ))
    have hcm3 : ∫ ξ, ((2 + 3 * θ) / θ) * ‖t₃ B ξ‖ ^ 2 ∂μ =
        ((2 + 3 * θ) / θ) * ∫ ξ, ‖t₃ B ξ‖ ^ 2 ∂μ := integral_const_mul _ _
    have hcm4 : ∫ ξ, 2 * ‖t₄ B ξ‖ ^ 2 ∂μ = 2 * ∫ ξ, ‖t₄ B ξ‖ ^ 2 ∂μ := integral_const_mul _ _
    have hcm5 : ∫ ξ, 2 * ⟪t₁, t₄ B ξ⟫_ℝ ∂μ = 2 * ∫ ξ, ⟪t₁, t₄ B ξ⟫_ℝ ∂μ := integral_const_mul _ _
    have hcm6 : ∫ ξ, 2 * ⟪t₂, t₄ B ξ⟫_ℝ ∂μ = 2 * ∫ ξ, ⟪t₂, t₄ B ξ⟫_ℝ ∂μ := integral_const_mul _ _
    have hcs : ∫ (_ : Ξ), (1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 ∂μ =
        (1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 := by simp [integral_const]
    dsimp only [Pi.add_apply] at hm
    linarith
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun B (_ : B ∈ Finset.univ) ↦ hB B)
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (BatchSubsets n b))))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hcross : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
      (2 * ∑ B, ∫ ξ, ⟪t₁, t₄ B ξ⟫_ℝ ∂μ + 2 * ∑ B, ∫ ξ, ⟪t₂, t₄ B ξ⟫_ℝ ∂μ) = 0 := by
    have hr : ∀ s₁ s₂ : ℝ, (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ * (2 * s₁ + 2 * s₂) =
        2 * ((Fintype.card (BatchSubsets n b) : ℝ)⁻¹ * s₁) +
          2 * ((Fintype.card (BatchSubsets n b) : ℝ)⁻¹ * s₂) := fun _ _ ↦ by ring
    rw [hr, horth t₁, horth t₂]; ring
  have hc_const : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
      ((Fintype.card (BatchSubsets n b) : ℝ) * ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2)) =
      (1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 := inv_mul_cancel_left₀ hN _
  have ht1 : (1 + θ) * ‖t₁‖ ^ 2 ≤ (1 - θ) * ‖err_curr‖ ^ 2 := by
    dsimp only [t₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg θ]) (sq_nonneg _)
  have ht2 : 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 ≤ (2 * L_tot ^ 2 / θ) * step_sq := by
    dsimp only [t₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_pow, ← mul_assoc]
    have hc : 2 * (1 + θ⁻¹) * (1 - θ) ^ 2 ≤ 2 / θ := by
      have he : 2 * (1 + θ⁻¹) * (1 - θ) ^ 2 = (2 / θ) * ((1 + θ) * (1 - θ) ^ 2) := by
        field_simp; ring
      rw [he]; exact mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg θ])
    exact (mul_le_mul hc hlip (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hdist : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
      ((Fintype.card (BatchSubsets n b) : ℝ) * ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2) +
        ((2 + 3 * θ) / θ) * ∑ B, ∫ ξ, ‖t₃ B ξ‖ ^ 2 ∂μ +
        2 * ∑ B, ∫ ξ, ‖t₄ B ξ‖ ^ 2 ∂μ +
        2 * ∑ B, ∫ ξ, ⟪t₁, t₄ B ξ⟫_ℝ ∂μ + 2 * ∑ B, ∫ ξ, ⟪t₂, t₄ B ξ⟫_ℝ ∂μ) =
      (1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 +
        ((2 + 3 * θ) / θ) * ((Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
          ∑ B, ∫ ξ, ‖t₃ B ξ‖ ^ 2 ∂μ) +
        2 * ((Fintype.card (BatchSubsets n b) : ℝ)⁻¹ * ∑ B, ∫ ξ, ‖t₄ B ξ‖ ^ 2 ∂μ) := by
    linear_combination hc_const + hcross
  have hrw : (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
      ∑ x, ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2 +
        (2 + 3 * θ) / θ * ∫ ξ, ‖t₃ x ξ‖ ^ 2 ∂μ + 2 * ∫ ξ, ‖t₄ x ξ‖ ^ 2 ∂μ +
        2 * ∫ ξ, ⟪t₁, t₄ x ξ⟫_ℝ ∂μ + 2 * ∫ ξ, ⟪t₂, t₄ x ξ⟫_ℝ ∂μ) =
      (Fintype.card (BatchSubsets n b) : ℝ)⁻¹ *
        ((Fintype.card (BatchSubsets n b) : ℝ) * ((1 + θ) * ‖t₁‖ ^ 2 + 2 * (1 + θ⁻¹) * ‖t₂‖ ^ 2) +
          ((2 + 3 * θ) / θ) * ∑ B, ∫ ξ, ‖t₃ B ξ‖ ^ 2 ∂μ +
          2 * ∑ B, ∫ ξ, ‖t₄ B ξ‖ ^ 2 ∂μ +
          2 * ∑ B, ∫ ξ, ⟪t₁, t₄ B ξ⟫_ℝ ∂μ + 2 * ∑ B, ∫ ξ, ⟪t₂, t₄ B ξ⟫_ℝ ∂μ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]; ring
  linarith [hsum, hrw, hdist, ht1, ht2]

/-- Moving-average value-error split bound converting current-iterate discrepancy into
updated-iterate discrepancy plus selected-batch update increments for `θ ≤ 1 / 3`. -/
theorem val_err_split_expectation_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {θ : ℝ} (hθ0 : 0 < θ) (hθ3 : θ ≤ 1 / 3)
    (u_curr g_val : Fin n → ℝ) (sel : Ω → Finset (Fin n)) (u_step : Ω → Fin n → ℝ)
    (hunchanged : ∀ d i, i ∉ sel d → u_step d i = u_curr i)
    (hint_val : Integrable (fun d ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (u_step d i - g_val i) ^ 2) ν)
    (hint_diff : Integrable (fun d ↦ (n : ℝ)⁻¹ * ∑ i ∈ sel d, (u_step d i - u_curr i) ^ 2) ν) :
    ((2 + 3 * θ) / θ) * θ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, (u_curr i - g_val i) ^ 2) ≤
      5 * θ * (∫ d, ((n : ℝ)⁻¹ * ∑ i : Fin n, (u_step d i - g_val i) ^ 2) ∂ν) +
        3 * ∫ d, ((n : ℝ)⁻¹ * ∑ i ∈ sel d, (u_step d i - u_curr i) ^ 2) ∂ν := by
  let δ₀ : ℝ := 3 * θ / 2
  have hδ₀ : 0 < δ₀ := by positivity
  have hpt : ∀ d : Ω, (n : ℝ)⁻¹ * ∑ i : Fin n, (u_curr i - g_val i) ^ 2 ≤
      (1 + δ₀) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (u_step d i - g_val i) ^ 2) +
        (1 + δ₀⁻¹) * ((n : ℝ)⁻¹ * ∑ i ∈ sel d, (u_step d i - u_curr i) ^ 2) := fun d ↦ by
    have hsum_B : ∑ i : Fin n, (u_step d i - u_curr i) ^ 2 =
        ∑ i ∈ sel d, (u_step d i - u_curr i) ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (sel d))]
      have h0 : ∑ i ∈ Finset.univ \ sel d, (u_step d i - u_curr i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hunchanged d i (Finset.mem_sdiff.mp hi).2]
      rw [h0, zero_add]
    have hc : ∀ i : Fin n, (u_curr i - g_val i) ^ 2 ≤
        (1 + δ₀) * (u_step d i - g_val i) ^ 2 + (1 + δ₀⁻¹) * (u_step d i - u_curr i) ^ 2 :=
      fun i ↦ by
        have hy := sq_add_le_young hδ₀ (u_step d i - g_val i) (u_curr i - u_step d i)
        have he : (u_step d i - g_val i) + (u_curr i - u_step d i) = u_curr i - g_val i := by ring
        have hs : (u_curr i - u_step d i) ^ 2 = (u_step d i - u_curr i) ^ 2 := by ring
        rw [he, hs] at hy; exact hy
    have hsum_le : ∑ i : Fin n, (u_curr i - g_val i) ^ 2 ≤
        ∑ i : Fin n, ((1 + δ₀) * (u_step d i - g_val i) ^ 2 +
          (1 + δ₀⁻¹) * (u_step d i - u_curr i) ^ 2) := Finset.sum_le_sum fun i _ ↦ hc i
    have hm := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_B] at hm
    linarith
  have hint := integral_mono (integrable_const _)
    ((hint_val.const_mul (1 + δ₀)).add (hint_diff.const_mul (1 + δ₀⁻¹))) hpt
  have hadd := integral_add (hint_val.const_mul (1 + δ₀)) (hint_diff.const_mul (1 + δ₀⁻¹))
  have hm1 : ∫ d, (1 + δ₀) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (u_step d i - g_val i) ^ 2) ∂ν =
      (1 + δ₀) * ∫ d, ((n : ℝ)⁻¹ * ∑ i : Fin n, (u_step d i - g_val i) ^ 2) ∂ν :=
    integral_const_mul _ _
  have hm2 : ∫ d, (1 + δ₀⁻¹) * ((n : ℝ)⁻¹ * ∑ i ∈ sel d, (u_step d i - u_curr i) ^ 2) ∂ν =
      (1 + δ₀⁻¹) * ∫ d, ((n : ℝ)⁻¹ * ∑ i ∈ sel d, (u_step d i - u_curr i) ^ 2) ∂ν :=
    integral_const_mul _ _
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  have hc1 : ((2 + 3 * θ) / θ) * θ ^ 2 * (1 + δ₀) ≤ 5 * θ := by
    have he : ((2 + 3 * θ) / θ) * θ ^ 2 * (1 + δ₀) = (2 + 3 * θ) * θ * (1 + 3 * θ / 2) := by
      dsimp only [δ₀]; field_simp
    rw [he]; nlinarith
  have hc2 : ((2 + 3 * θ) / θ) * θ ^ 2 * (1 + δ₀⁻¹) ≤ 3 := by
    have he : ((2 + 3 * θ) / θ) * θ ^ 2 * (1 + δ₀⁻¹) = (2 + 3 * θ) * (θ + 2 / 3) := by
      dsimp only [δ₀]; field_simp
    rw [he]; nlinarith
  have hval_nn : 0 ≤ ∫ d, ((n : ℝ)⁻¹ * ∑ i : Fin n, (u_step d i - g_val i) ^ 2) ∂ν :=
    integral_nonneg fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdiff_nn : 0 ≤ ∫ d, ((n : ℝ)⁻¹ * ∑ i ∈ sel d, (u_step d i - u_curr i) ^ 2) ∂ν :=
    integral_nonneg fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hint_rew : (n : ℝ)⁻¹ * ∑ i : Fin n, (u_curr i - g_val i) ^ 2 ≤
      (1 + δ₀) * ∫ d, ((n : ℝ)⁻¹ * ∑ i : Fin n, (u_step d i - g_val i) ^ 2) ∂ν +
        (1 + δ₀⁻¹) * ∫ d, ((n : ℝ)⁻¹ * ∑ i ∈ sel d, (u_step d i - u_curr i) ^ 2) ∂ν := by
    have hadd' : ∫ x, ((1 + δ₀) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (u_step x i - g_val i) ^ 2) +
          (1 + δ₀⁻¹) * ((n : ℝ)⁻¹ * ∑ i ∈ sel x, (u_step x i - u_curr i) ^ 2)) ∂ν =
        ∫ x, (1 + δ₀) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (u_step x i - g_val i) ^ 2) ∂ν +
          ∫ x, (1 + δ₀⁻¹) * ((n : ℝ)⁻¹ * ∑ i ∈ sel x, (u_step x i - u_curr i) ^ 2) ∂ν := hadd
    dsimp only [Pi.add_apply] at hint
    linarith [hint, hadd', hm1, hm2]
  have hcomb := mul_le_mul_of_nonneg_left hint_rew (by positivity : 0 ≤ ((2 + 3 * θ) / θ) * θ ^ 2)
  linarith [mul_le_mul_of_nonneg_right hc1 hval_nn, mul_le_mul_of_nonneg_right hc2 hdiff_nn]

end BatchGradientHelpers

end Papers.arxiv_2410_03955
