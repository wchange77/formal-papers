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

public import Papers.arxiv_2410_03955.BatchGradVariance

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Penalty Gradient Variance Recursion (Lemma 8)

This module formalizes the repaired one-step conditional expectation recursion for the quadratic
penalty gradient variance $\Delta_2^t = \|v_2^t - \nabla H(w^t)\|^2$ (Lemma 8) of
`arXiv:2410.03955v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.gradVarH_step_le`: repaired one-step conditional expectation recursion
  for $\Delta_2^t$ carrying the Young factor `2` on the mini-batch variance term.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Lemma 8 (`\label{eqn:lemma3}`, lines 1911--2002): `gradVarH_step_le`.

## Formalization notes

* The Young factor `2` on $\mathbb{E}_t\|\circled{4}\|^2$ gives coefficient `2` on the mini-batch
  variance term; see `Papers/arxiv_2410_03955/README.md`.
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

section PenaltyGradientVariance

/-- **Lemma 8 (One-Step Form)**: repaired conditional expectation recursion
for the penalty gradient variance $\Delta_2^t$. -/
theorem gradVarH_step_le {W Ξ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b_k : ℕ} (hb₀ : b₀ ≤ n₀) (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m)
    {τ β γ₁ γ₂ θ η L_h L_dh C_h σ_h σ_dh : ℝ}
    (hβ : 0 ≤ β) (hθ0 : 0 < θ) (hθ3 : θ ≤ 1 / 3)
    (gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ) (gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W)
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    (hreg : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    (hest : ∀ k : Fin m,
      EstimatorVarianceBound μ σ_h σ_dh b_k (h k) (gradH k) (hHat k) (gradHHat k))
    (st : PenaltyIter W n₀ m) :
    let step := penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st
    let C_dh := σ_dh + L_h
    let L_H := L_dh * C_h + L_h ^ 2
    ∫ d : StepDraw n₀ b₀ m bc Ξ, gradVarH β h gradH (step d) ∂stepMeasure n₀ b₀ m bc μ ≤
      (1 - θ) * gradVarH β h gradH st +
        (2 * β ^ 2 * L_H ^ 2 / θ) * ‖(st.w - η • (st.v₁ + st.v₂)) - st.w‖ ^ 2 +
        5 * θ * β ^ 2 * C_dh ^ 2 * ∫ d : StepDraw n₀ b₀ m bc Ξ,
          valVarH h (step d) ∂stepMeasure n₀ b₀ m bc μ +
        (3 * β ^ 2 * C_dh ^ 2 / (m : ℝ)) * ∫ d : StepDraw n₀ b₀ m bc Ξ,
          (∑ k ∈ d.2.1.1, ((step d).u k - st.u k) ^ 2) ∂stepMeasure n₀ b₀ m bc μ +
        2 * θ ^ 2 * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ) := by
  intro step C_dh L_H
  have hm : 0 < m := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hbc1) hbcm
  have hest' := fun k ↦ estimatorVarianceBound_iff.mp (hest k)
  have hbk : 1 ≤ b_k := (hest' ⟨0, hm⟩).2.2.1
  have hLH_sm := hasLipschitzGrad_quadPenaltyTerm hm hβ hreg
  rcases (constraintSmoothBounded_def _ _ _ _ _).mp hreg with ⟨hL_h, hC_h, hlip, hsm, hbdd⟩
  let wNext : W := st.w - η • (st.v₁ + st.v₂)
  let t₃ : BatchSubsets m bc → Ξ → W := fun Bc ξ ↦
    θ • ((bc : ℝ)⁻¹ • ∑ k ∈ Bc.1,
      (β * (max (st.u k) 0 - max (h k wNext) 0)) • gradHHat k wNext ξ)
  let ZHat : BatchSubsets m bc → Ξ → W := fun Bc ξ ↦
    (bc : ℝ)⁻¹ • ∑ k ∈ Bc.1, (β * max (h k wNext) 0) • gradHHat k wNext ξ
  let ZBar : W := (m : ℝ)⁻¹ • ∑ k : Fin m, (β * max (h k wNext) 0) • gradH k wNext
  let t₄ : BatchSubsets m bc → Ξ → W := fun Bc ξ ↦ θ • (ZHat Bc ξ - ZBar)
  have hng : ∀ k, ‖gradH k wNext‖ ≤ L_h := fun k ↦
    norm_grad_le_of_hasFDerivAt_lipschitz hL_h ((hsm k).hasFDerivAt wNext) (hlip k)
  have hcoef : ∀ k, |β * max (h k wNext) 0| ≤ β * C_h := fun k ↦ by
    rw [abs_of_nonneg (mul_nonneg hβ (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left (max_le ((le_abs_self _).trans (hbdd k wNext)) hC_h) hβ
  have hb_cen := batchGradEst_centered_bound hbc1 hbcm (b_in := b_k)
    (fun k ↦ β * max (h k wNext) 0) (fun k ↦ gradH k wNext) (fun k ξ ↦ gradHHat k wNext ξ)
    hcoef hng (fun k ↦ (hest' k).2.2.2.2.2.2.2.1 wNext)
    (fun k ↦ (hest' k).2.2.2.2.2.2.2.2.1 wNext)
    (fun k ↦ (hest' k).2.2.2.2.2.2.2.2.2.1 wNext)
    (fun k ↦ (hest' k).2.2.2.2.2.2.2.2.2.2 wNext)
  have hnsq := fun k ↦ integrable_and_integral_norm_sq_le (hest k) wNext (hng k) hL_h
  have hint_t3_vec : ∀ Bc, Integrable (t₃ Bc) μ := fun Bc ↦
    ((integrable_finsetSum _ fun k _ ↦
      ((hest' k).2.2.2.2.2.2.2.1 wNext).smul _).smul (bc : ℝ)⁻¹).smul θ
  have hint_t4_vec : ∀ Bc, Integrable (t₄ Bc) μ := fun Bc ↦ (hb_cen.1 Bc).smul θ
  have ht3_pt : ∀ (Bc : BatchSubsets m bc) (ξ : Ξ), ‖t₃ Bc ξ‖ ^ 2 ≤
      θ ^ 2 * (bc : ℝ)⁻¹ * ∑ k ∈ Bc.1,
        β ^ 2 * (st.u k - h k wNext) ^ 2 * ‖gradHHat k wNext ξ‖ ^ 2 := fun Bc ξ ↦ by
    dsimp only [t₃]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ0, mul_pow]
    have hm_sq := norm_finset_mean_sq_le Bc.1 (batchSubsets_card Bc) hbc1 (fun k ↦
      (β * (max (st.u k) 0 - max (h k wNext) 0)) • gradHHat k wNext ξ)
    have hs : ∑ k ∈ Bc.1, ‖(β * (max (st.u k) 0 - max (h k wNext) 0)) • gradHHat k wNext ξ‖ ^ 2 ≤
        ∑ k ∈ Bc.1, β ^ 2 * (st.u k - h k wNext) ^ 2 * ‖gradHHat k wNext ξ‖ ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
      have hd : (max (st.u k) 0 - max (h k wNext) 0) ^ 2 ≤ (st.u k - h k wNext) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (abs_max_zero_sub_le (st.u k) (h k wNext)) 2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (sq_nonneg β)) (sq_nonneg _)
    have hm' := mul_le_mul_of_nonneg_left
      (hm_sq.trans (mul_le_mul_of_nonneg_left hs (by positivity))) (sq_nonneg θ)
    linarith
  have hint_t3_dom : ∀ Bc : BatchSubsets m bc, Integrable (fun ξ ↦
      θ ^ 2 * (bc : ℝ)⁻¹ * ∑ k ∈ Bc.1,
        β ^ 2 * (st.u k - h k wNext) ^ 2 * ‖gradHHat k wNext ξ‖ ^ 2) μ := fun Bc ↦
    (integrable_finsetSum _ fun k _ ↦ (hnsq k).1.const_mul _).const_mul _
  have hint_t3_sq : ∀ Bc, Integrable (fun ξ ↦ ‖t₃ Bc ξ‖ ^ 2) μ := fun Bc ↦
    (hint_t3_dom Bc).mono' ((hint_t3_vec Bc).aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ht3_pt Bc ξ)
  have hint_t4_sq : ∀ Bc, Integrable (fun ξ ↦ ‖t₄ Bc ξ‖ ^ 2) μ := fun Bc ↦ by
    have heq : (fun ξ ↦ ‖t₄ Bc ξ‖ ^ 2) = fun ξ ↦ θ ^ 2 * ‖ZHat Bc ξ - ZBar‖ ^ 2 := by
      ext ξ; dsimp only [t₄]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ0, mul_pow]
    rw [heq]; exact (hb_cen.2.1 Bc).const_mul _
  have hlipH : ‖quadPenaltyGrad β h gradH st.w - quadPenaltyGrad β h gradH wNext‖ ^ 2 ≤
      (β * L_H) ^ 2 * ‖wNext - st.w‖ ^ 2 := by
    have hl := hLH_sm.lipschitz st.w wNext
    simpa [L_H, mul_pow, norm_sub_rev] using pow_le_pow_left₀ (norm_nonneg _) hl 2
  have horth : ∀ c : W, (Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ *
      ∑ Bc, ∫ ξ, ⟪c, t₄ Bc ξ⟫_ℝ ∂μ = 0 := fun c ↦ by
    have heq : ∀ Bc, ∫ ξ, ⟪c, t₄ Bc ξ⟫_ℝ ∂μ = θ * ∫ ξ, ⟪c, ZHat Bc ξ - ZBar⟫_ℝ ∂μ := fun Bc ↦ by
      have hf : (fun ξ ↦ ⟪c, t₄ Bc ξ⟫_ℝ) = fun ξ ↦ θ * ⟪c, ZHat Bc ξ - ZBar⟫_ℝ := by
        ext ξ; dsimp only [t₄]; rw [real_inner_smul_right]
      rw [hf, integral_const_mul]
    simp_rw [heq, ← Finset.mul_sum]
    have hr : (Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ *
        (θ * ∑ Bc, ∫ ξ, ⟪c, ZHat Bc ξ - ZBar⟫_ℝ ∂μ) =
        θ * ((Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ * ∑ Bc, ∫ ξ, ⟪c, ZHat Bc ξ - ZBar⟫_ℝ ∂μ) :=
      by ring
    rw [hr, hb_cen.2.2.1 c, mul_zero]
  have hfour := fourTerm_batch_expectation_le hbcm hθ0 hθ3
    (st.v₂ - quadPenaltyGrad β h gradH st.w)
    (quadPenaltyGrad β h gradH st.w - quadPenaltyGrad β h gradH wNext)
    t₃ t₄ hlipH hint_t3_vec hint_t4_vec hint_t3_sq hint_t4_sq horth
  have hZBar_eq : ZBar = quadPenaltyGrad β h gradH wNext := by
    dsimp only [ZBar]; rw [quadPenaltyGrad_apply, jacobianLinComb_apply, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; ring
  have hlhs_eq : ∫ d, gradVarH β h gradH (step d) ∂stepMeasure n₀ b₀ m bc μ =
      (Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ * ∑ Bc, ∫ ξ,
        ‖(1 - θ) • (st.v₂ - quadPenaltyGrad β h gradH st.w) +
          (1 - θ) • (quadPenaltyGrad β h gradH st.w - quadPenaltyGrad β h gradH wNext) +
          t₃ Bc ξ + t₄ Bc ξ‖ ^ 2 ∂μ := by
    have hf : (fun d : StepDraw n₀ b₀ m bc Ξ ↦ gradVarH β h gradH (step d)) =
        fun d ↦ ‖(1 - θ) • (st.v₂ - quadPenaltyGrad β h gradH st.w) +
          (1 - θ) • (quadPenaltyGrad β h gradH st.w - quadPenaltyGrad β h gradH wNext) +
          t₃ d.2.1 d.2.2 + t₄ d.2.1 d.2.2‖ ^ 2 := by
      ext d; rw [gradVarH_apply]; congr 1
      dsimp only [step, t₃, t₄, ZHat, wNext]
      rw [penaltyStep_v2, penaltyStep_w, ← hZBar_eq]
      have hsub :
          (∑ k ∈ d.2.1.1, (β * max (st.u k) 0) •
            gradHHat k (st.w - η • (st.v₁ + st.v₂)) d.2.2) =
          (∑ k ∈ d.2.1.1, (β * (max (st.u k) 0 - max (h k (st.w - η • (st.v₁ + st.v₂))) 0)) •
            gradHHat k (st.w - η • (st.v₁ + st.v₂)) d.2.2) +
          (∑ k ∈ d.2.1.1, (β * max (h k (st.w - η • (st.v₁ + st.v₂))) 0) •
            gradHHat k (st.w - η • (st.v₁ + st.v₂)) d.2.2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_sub, sub_smul, sub_add_cancel]
      rw [hsub, smul_add, smul_add]
      have h_st : (1 - θ) • st.v₂ +
          (θ • (bc : ℝ)⁻¹ • ∑ k ∈ d.2.1.1,
              (β * (max (st.u k) 0 - max (h k (st.w - η • (st.v₁ + st.v₂))) 0)) •
                gradHHat k (st.w - η • (st.v₁ + st.v₂)) d.2.2 +
            θ • (bc : ℝ)⁻¹ • ∑ k ∈ d.2.1.1,
              (β * max (h k (st.w - η • (st.v₁ + st.v₂))) 0) •
                gradHHat k (st.w - η • (st.v₁ + st.v₂)) d.2.2) - ZBar =
          (1 - θ) • (st.v₂ - quadPenaltyGrad β h gradH st.w) +
            (1 - θ) • (quadPenaltyGrad β h gradH st.w - ZBar) +
            θ • (bc : ℝ)⁻¹ • ∑ k ∈ d.2.1.1,
              (β * (max (st.u k) 0 - max (h k (st.w - η • (st.v₁ + st.v₂))) 0)) •
                gradHHat k (st.w - η • (st.v₁ + st.v₂)) d.2.2 +
            θ • ((bc : ℝ)⁻¹ • ∑ k ∈ d.2.1.1,
              (β * max (h k (st.w - η • (st.v₁ + st.v₂))) 0) •
                gradHHat k (st.w - η • (st.v₁ + st.v₂)) d.2.2 - ZBar) := by
        simp only [smul_sub, sub_smul, one_smul]; abel
      exact congr_arg Norm.norm h_st
    rw [hf, integral_stepMeasure_snd hb₀ hfour.1, smul_eq_mul]
  have ht3_avg : (Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ * ∑ Bc, ∫ ξ, ‖t₃ Bc ξ‖ ^ 2 ∂μ ≤
      θ ^ 2 * β ^ 2 * C_dh ^ 2 * ((m : ℝ)⁻¹ * ∑ k : Fin m, (st.u k - h k wNext) ^ 2) := by
    have hBc : ∀ Bc, ∫ ξ, ‖t₃ Bc ξ‖ ^ 2 ∂μ ≤ θ ^ 2 * β ^ 2 * C_dh ^ 2 *
        ((bc : ℝ)⁻¹ * ∑ k ∈ Bc.1, (st.u k - h k wNext) ^ 2) := fun Bc ↦ by
      have hm_int := integral_mono (hint_t3_sq Bc) (hint_t3_dom Bc) (ht3_pt Bc)
      have hsum_int := integral_finsetSum Bc.1 fun k _ ↦
        (hnsq k).1.const_mul (β ^ 2 * (st.u k - h k wNext) ^ 2)
      rw [integral_const_mul, hsum_int] at hm_int
      have hs : ∑ k ∈ Bc.1, ∫ ξ, β ^ 2 * (st.u k - h k wNext) ^ 2 * ‖gradHHat k wNext ξ‖ ^ 2 ∂μ ≤
          ∑ k ∈ Bc.1, β ^ 2 * C_dh ^ 2 * (st.u k - h k wNext) ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [integral_const_mul]
        linarith [mul_le_mul_of_nonneg_left (hnsq k).2
          (mul_nonneg (sq_nonneg β) (sq_nonneg (st.u k - h k wNext)))]
      have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ θ ^ 2 * (bc : ℝ)⁻¹)
      rw [← Finset.mul_sum] at hmul
      have hprod : θ ^ 2 * (bc : ℝ)⁻¹ *
            (β ^ 2 * C_dh ^ 2 * ∑ k ∈ Bc.1, (st.u k - h k wNext) ^ 2) =
          θ ^ 2 * β ^ 2 * C_dh ^ 2 * ((bc : ℝ)⁻¹ * ∑ k ∈ Bc.1, (st.u k - h k wNext) ^ 2) := by ring
      linarith
    have hm_mean := batchSubsets_mean_sum_eq hbc1 hbcm (fun k ↦ (st.u k - h k wNext) ^ 2)
    simp only [smul_eq_mul] at hm_mean
    have hbcR : (0 : ℝ) < (bc : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hbc1)
    calc (Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ * ∑ Bc, ∫ ξ, ‖t₃ Bc ξ‖ ^ 2 ∂μ
        ≤ (Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ * ∑ Bc,
            θ ^ 2 * β ^ 2 * C_dh ^ 2 * ((bc : ℝ)⁻¹ * ∑ k ∈ Bc.1, (st.u k - h k wNext) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Bc _ ↦ hBc Bc) (by positivity)
      _ = θ ^ 2 * β ^ 2 * C_dh ^ 2 * (bc : ℝ)⁻¹ *
            ((Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ * ∑ Bc : BatchSubsets m bc,
              ∑ k ∈ Bc.1, (st.u k - h k wNext) ^ 2) := by
          simp only [← Finset.mul_sum]; ring
      _ = θ ^ 2 * β ^ 2 * C_dh ^ 2 * ((m : ℝ)⁻¹ * ∑ k : Fin m, (st.u k - h k wNext) ^ 2) := by
          rw [hm_mean]; field_simp
  have hint_vv : Integrable (fun d ↦ valVarH h (step d)) (stepMeasure n₀ b₀ m bc μ) :=
    integrable_stepMeasure fun _ Bc ↦ by
      simp only [valVarH_apply]
      exact (integrable_finsetSum Finset.univ fun k _ ↦ by
        simp only [step, penaltyStep_u, penaltyStep_w]; split_ifs
        · exact integrable_affine_sq ((hest' k).2.2.2.1 wNext) ((hest' k).2.2.2.2.1 wNext)
            ((1 - γ₂) * st.u k) γ₂ (-h k wNext)
        · exact integrable_const _).const_mul _
  have hint_du : Integrable (fun d : StepDraw n₀ b₀ m bc Ξ ↦
      (m : ℝ)⁻¹ * ∑ k ∈ d.2.1.1, ((step d).u k - st.u k) ^ 2) (stepMeasure n₀ b₀ m bc μ) :=
    integrable_stepMeasure fun B Bc ↦ (integrable_finsetSum Bc.1 fun k hk ↦ by
      have heq : (fun ξ ↦ ((step (B, Bc, ξ)).u k - st.u k) ^ 2) =
          fun ξ ↦ ((1 - γ₂) * st.u k + γ₂ * hHat k wNext ξ - st.u k) ^ 2 := by
        ext ξ; dsimp only [step]
        rw [penaltyStep_u, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk))]
      rw [heq]; exact integrable_affine_sq ((hest' k).2.2.2.1 wNext) ((hest' k).2.2.2.2.1 wNext)
        ((1 - γ₂) * st.u k) γ₂ (-st.u k)).const_mul _
  have : IsProbabilityMeasure (stepMeasure n₀ b₀ m bc μ) :=
    isProbabilityMeasure_stepMeasure hb₀ hbcm μ
  have hint_vv' : Integrable (fun d : StepDraw n₀ b₀ m bc Ξ ↦
      (m : ℝ)⁻¹ * ∑ k : Fin m, ((step d).u k - h k wNext) ^ 2) (stepMeasure n₀ b₀ m bc μ) :=
    hint_vv.congr (Filter.Eventually.of_forall fun d ↦ by simp [valVarH_apply, step, wNext])
  have hv_split := val_err_split_expectation_le hθ0 hθ3 st.u (fun k ↦ h k wNext)
    (fun d ↦ d.2.1.1) (fun d k ↦ (step d).u k)
    (fun d k hk ↦ by simp [step, penaltyStep_u, hk]) hint_vv' hint_du
  have ht3_tot : ((2 + 3 * θ) / θ) * ((Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ *
        ∑ Bc, ∫ ξ, ‖t₃ Bc ξ‖ ^ 2 ∂μ) ≤
      5 * θ * β ^ 2 * C_dh ^ 2 * ∫ d, valVarH h (step d) ∂stepMeasure n₀ b₀ m bc μ +
        (3 * β ^ 2 * C_dh ^ 2 / (m : ℝ)) * ∫ d, (∑ k ∈ d.2.1.1, ((step d).u k - st.u k) ^ 2)
          ∂stepMeasure n₀ b₀ m bc μ := by
    have hm1 := mul_le_mul_of_nonneg_left ht3_avg (by positivity : 0 ≤ (2 + 3 * θ) / θ)
    have hv_sc := mul_le_mul_of_nonneg_left hv_split (mul_nonneg (sq_nonneg β) (sq_nonneg C_dh))
    have hv_int : ∫ d, ((m : ℝ)⁻¹ * ∑ k : Fin m, ((step d).u k - h k wNext) ^ 2)
        ∂stepMeasure n₀ b₀ m bc μ =
        ∫ d, valVarH h (step d) ∂stepMeasure n₀ b₀ m bc μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun d ↦ by simp [valVarH_apply, step, wNext])
    have hdu_int : ∫ d, ((m : ℝ)⁻¹ * ∑ k ∈ d.2.1.1, ((step d).u k - st.u k) ^ 2)
        ∂stepMeasure n₀ b₀ m bc μ =
        (m : ℝ)⁻¹ * ∫ d, (∑ k ∈ d.2.1.1, ((step d).u k - st.u k) ^ 2)
          ∂stepMeasure n₀ b₀ m bc μ := integral_const_mul _ _
    rw [hv_int, hdu_int] at hv_sc
    have hm1' : ((2 + 3 * θ) / θ) * ((Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ *
          ∑ Bc, ∫ ξ, ‖t₃ Bc ξ‖ ^ 2 ∂μ) ≤
        β ^ 2 * C_dh ^ 2 * (((2 + 3 * θ) / θ) * θ ^ 2 *
          ((m : ℝ)⁻¹ * ∑ k : Fin m, (st.u k - h k wNext) ^ 2)) := by
      linarith [show ((2 + 3 * θ) / θ) *
          (θ ^ 2 * β ^ 2 * C_dh ^ 2 * ((m : ℝ)⁻¹ * ∑ k : Fin m, (st.u k - h k wNext) ^ 2)) =
        β ^ 2 * C_dh ^ 2 * (((2 + 3 * θ) / θ) * θ ^ 2 *
          ((m : ℝ)⁻¹ * ∑ k : Fin m, (st.u k - h k wNext) ^ 2)) by ring]
    linarith [hm1', hv_sc,
      show β ^ 2 * C_dh ^ 2 * (3 * ((m : ℝ)⁻¹ *
          ∫ d, (∑ k ∈ d.2.1.1, ((step d).u k - st.u k) ^ 2) ∂stepMeasure n₀ b₀ m bc μ)) =
        (3 * β ^ 2 * C_dh ^ 2 / (m : ℝ)) *
          ∫ d, (∑ k ∈ d.2.1.1, ((step d).u k - st.u k) ^ 2) ∂stepMeasure n₀ b₀ m bc μ by ring,
      show β ^ 2 * C_dh ^ 2 * (5 * θ * ∫ d, valVarH h (step d) ∂stepMeasure n₀ b₀ m bc μ) =
        5 * θ * β ^ 2 * C_dh ^ 2 * ∫ d, valVarH h (step d) ∂stepMeasure n₀ b₀ m bc μ by ring]
  have ht4_tot : 2 * ((Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ * ∑ Bc, ∫ ξ, ‖t₄ Bc ξ‖ ^ 2 ∂μ) ≤
      2 * θ ^ 2 * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ) := by
    let bmin := Nat.min bc b_k
    have hbminR : (0 : ℝ) < (bmin : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_min hbc1 hbk))
    have heq : ∀ Bc, ∫ ξ, ‖t₄ Bc ξ‖ ^ 2 ∂μ = θ ^ 2 * ∫ ξ, ‖ZHat Bc ξ - ZBar‖ ^ 2 ∂μ := fun Bc ↦ by
      have hf : (fun ξ ↦ ‖t₄ Bc ξ‖ ^ 2) = fun ξ ↦ θ ^ 2 * ‖ZHat Bc ξ - ZBar‖ ^ 2 := by
        ext ξ; dsimp only [t₄]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ0, mul_pow]
      rw [hf, integral_const_mul]
    simp_rw [heq, ← Finset.mul_sum]
    have hc : σ_dh ^ 2 / (b_k : ℝ) + L_h ^ 2 / (bc : ℝ) ≤ (σ_dh ^ 2 + L_h ^ 2) / (bmin : ℝ) := by
      rw [add_div]
      exact add_le_add
        (div_le_div_of_nonneg_left (sq_nonneg _) hbminR (Nat.cast_le.mpr (Nat.min_le_right _ _)))
        (div_le_div_of_nonneg_left (sq_nonneg _) hbminR (Nat.cast_le.mpr (Nat.min_le_left _ _)))
    have hv := hb_cen.2.2.2.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg (β * C_h)))
    have hr : 2 * ((Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ *
        (θ ^ 2 * ∑ Bc, ∫ ξ, ‖ZHat Bc ξ - ZBar‖ ^ 2 ∂μ)) =
        2 * θ ^ 2 * ((Fintype.card (BatchSubsets m bc) : ℝ)⁻¹ *
          ∑ Bc, ∫ ξ, ‖ZHat Bc ξ - ZBar‖ ^ 2 ∂μ) := by ring
    rw [hr]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)
  rw [hlhs_eq, gradVarH_apply]
  have hL_eq : (2 * (β * L_H) ^ 2 / θ) * ‖wNext - st.w‖ ^ 2 =
      (2 * β ^ 2 * L_H ^ 2 / θ) * ‖wNext - st.w‖ ^ 2 := by ring
  linarith [hfour.2, hL_eq, ht3_tot, ht4_tot]

end PenaltyGradientVariance

end Papers.arxiv_2410_03955
