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
# Compositional Gradient Variance Recursion (Lemma 5)

This module formalizes the repaired one-step conditional expectation recursion for the target
compositional gradient variance $\Delta_1^t = \|v_1^t - \nabla F(w^t)\|^2$ (Lemma 5) of
`arXiv:2410.03955v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.gradVarF_step_le`: repaired one-step conditional expectation recursion
  for $\Delta_1^t$ with outer smoothness $L_{\nabla f} = \tau / c_g^2$ and Young constants
  `(10, 6, 8)`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Lemma 5 (`\label{eqn:lemma1}`, lines 1666--1758): `gradVarF_step_le`.

## Formalization notes

* Outer-derivative smoothness uses $L_{\nabla f} = \tau / c_g^2$ rather than $L_f = \tau / c_g$,
  and Young's inequality on two-term contrastive sums contributes a factor of `2` (`10`, `6`, and
  `8` in place of `5`, `3`, and `2`); see `Papers/arxiv_2410_03955/README.md`.
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

section CompositionalGradientVariance

/-- **Lemma 5 (One-Step Form)**: repaired conditional expectation recursion
for the target compositional gradient variance $\Delta_1^t$. -/
theorem gradVarF_step_le {W Ξ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ b₂ : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀) (hbc : bc ≤ m)
    {τ β γ₁ γ₂ θ η L_g L_dg c_g C_g σ_g σ_dg : ℝ}
    (hτ : 0 ≤ τ) (hθ0 : 0 < θ) (hθ3 : θ ≤ 1 / 3)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    (hHat : Fin m → W → Ξ → ℝ) (gradHHat : Fin m → W → Ξ → W)
    (hreg : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hest₁ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₁ (g₁ i) (gradG₁ i) (gHat₁ i) (gradGHat₁ i))
    (hest₂ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₂ (g₂ i) (gradG₂ i) (gHat₂ i) (gradGHat₂ i))
    (st : PenaltyIter W n₀ m) (hu₁ : ∀ i : Fin n₀, c_g ≤ st.u₁ i)
    (hu₂ : ∀ i : Fin n₀, c_g ≤ st.u₂ i) :
    let step := penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st
    let L_f := τ / c_g
    let L_df := τ / c_g ^ 2
    let C_dg := σ_dg + L_g
    let L_F := 2 * (L_dg * L_f + L_df * L_g ^ 2)
    ∫ d : StepDraw n₀ b₀ m bc Ξ,
        gradVarF τ g₁ g₂ gradG₁ gradG₂ (step d) ∂stepMeasure n₀ b₀ m bc μ ≤
      (1 - θ) * gradVarF τ g₁ g₂ gradG₁ gradG₂ st +
        (2 * L_F ^ 2 / θ) * ‖(st.w - η • (st.v₁ + st.v₂)) - st.w‖ ^ 2 +
        10 * θ * L_df ^ 2 * C_dg ^ 2 * ∫ d : StepDraw n₀ b₀ m bc Ξ,
          (valVarG1 g₁ (step d) + valVarG2 g₂ (step d)) ∂stepMeasure n₀ b₀ m bc μ +
        6 * L_df ^ 2 * C_dg ^ 2 * ∫ d : StepDraw n₀ b₀ m bc Ξ,
          ((n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1,
            (((step d).u₁ i - st.u₁ i) ^ 2 + ((step d).u₂ i - st.u₂ i) ^ 2))
          ∂stepMeasure n₀ b₀ m bc μ +
        8 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) /
          (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) := by
  intro step L_f L_df C_dg L_F
  have hn₀ : 0 < n₀ := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hb₀1) hb₀n
  have hest₁' := fun i ↦ estimatorVarianceBound_iff.mp (hest₁ i)
  have hest₂' := fun i ↦ estimatorVarianceBound_iff.mp (hest₂ i)
  have hb₁ : 1 ≤ b₁ := (hest₁' ⟨0, hn₀⟩).2.2.1
  have hb₂ : 1 ≤ b₂ := (hest₂' ⟨0, hn₀⟩).2.2.1
  have hLF_sm := hasLipschitzGrad_compositionalObj hn₀ hτ hreg
  rcases (scoreSmoothBounded_def _ _ _ _ _ _ _ _).mp hreg with
    ⟨hL_g, hc_g, _, hlip₁, hlip₂, hsm₁, hsm₂, hbdd₁, hbdd₂⟩
  let wNext : W := st.w - η • (st.v₁ + st.v₂)
  let t₃ : BatchSubsets n₀ b₀ → Ξ → W := fun B ξ ↦
    θ • ((b₀ : ℝ)⁻¹ • ∑ i ∈ B.1,
      ((τ / st.u₁ i - τ / g₁ i wNext) • gradGHat₁ i wNext ξ +
        (τ / st.u₂ i - τ / g₂ i wNext) • gradGHat₂ i wNext ξ))
  let ZHat₁ : BatchSubsets n₀ b₀ → Ξ → W := fun B ξ ↦
    (b₀ : ℝ)⁻¹ • ∑ i ∈ B.1, (τ / g₁ i wNext) • gradGHat₁ i wNext ξ
  let ZBar₁ : W := (n₀ : ℝ)⁻¹ • ∑ i : Fin n₀, (τ / g₁ i wNext) • gradG₁ i wNext
  let ZHat₂ : BatchSubsets n₀ b₀ → Ξ → W := fun B ξ ↦
    (b₀ : ℝ)⁻¹ • ∑ i ∈ B.1, (τ / g₂ i wNext) • gradGHat₂ i wNext ξ
  let ZBar₂ : W := (n₀ : ℝ)⁻¹ • ∑ i : Fin n₀, (τ / g₂ i wNext) • gradG₂ i wNext
  let t₄ : BatchSubsets n₀ b₀ → Ξ → W := fun B ξ ↦
    θ • ((ZHat₁ B ξ - ZBar₁) + (ZHat₂ B ξ - ZBar₂))
  have hng₁ : ∀ i, ‖gradG₁ i wNext‖ ≤ L_g := fun i ↦
    norm_grad_le_of_hasFDerivAt_lipschitz hL_g ((hsm₁ i).hasFDerivAt wNext) (hlip₁ i)
  have hng₂ : ∀ i, ‖gradG₂ i wNext‖ ≤ L_g := fun i ↦
    norm_grad_le_of_hasFDerivAt_lipschitz hL_g ((hsm₂ i).hasFDerivAt wNext) (hlip₂ i)
  have hc₁ : ∀ i, |τ / g₁ i wNext| ≤ L_f := fun i ↦ by
    rw [abs_of_nonneg (div_nonneg hτ (hc_g.trans_le (hbdd₁ i wNext).1).le)]
    exact div_le_div_of_nonneg_left hτ hc_g (hbdd₁ i wNext).1
  have hc₂ : ∀ i, |τ / g₂ i wNext| ≤ L_f := fun i ↦ by
    rw [abs_of_nonneg (div_nonneg hτ (hc_g.trans_le (hbdd₂ i wNext).1).le)]
    exact div_le_div_of_nonneg_left hτ hc_g (hbdd₂ i wNext).1
  have hb_cen₁ := batchGradEst_centered_bound hb₀1 hb₀n (b_in := b₁)
    (fun i ↦ τ / g₁ i wNext) (fun i ↦ gradG₁ i wNext) (fun i ξ ↦ gradGHat₁ i wNext ξ)
    hc₁ hng₁ (fun i ↦ (hest₁' i).2.2.2.2.2.2.2.1 wNext)
    (fun i ↦ (hest₁' i).2.2.2.2.2.2.2.2.1 wNext)
    (fun i ↦ (hest₁' i).2.2.2.2.2.2.2.2.2.1 wNext)
    (fun i ↦ (hest₁' i).2.2.2.2.2.2.2.2.2.2 wNext)
  have hb_cen₂ := batchGradEst_centered_bound hb₀1 hb₀n (b_in := b₂)
    (fun i ↦ τ / g₂ i wNext) (fun i ↦ gradG₂ i wNext) (fun i ξ ↦ gradGHat₂ i wNext ξ)
    hc₂ hng₂ (fun i ↦ (hest₂' i).2.2.2.2.2.2.2.1 wNext)
    (fun i ↦ (hest₂' i).2.2.2.2.2.2.2.2.1 wNext)
    (fun i ↦ (hest₂' i).2.2.2.2.2.2.2.2.2.1 wNext)
    (fun i ↦ (hest₂' i).2.2.2.2.2.2.2.2.2.2 wNext)
  have hnsq₁ := fun i ↦ integrable_and_integral_norm_sq_le (hest₁ i) wNext (hng₁ i) hL_g
  have hnsq₂ := fun i ↦ integrable_and_integral_norm_sq_le (hest₂ i) wNext (hng₂ i) hL_g
  have hint_t3_vec : ∀ B, Integrable (t₃ B) μ := fun B ↦
    ((integrable_finsetSum _ fun i _ ↦
      (((hest₁' i).2.2.2.2.2.2.2.1 wNext).smul _).add
      (((hest₂' i).2.2.2.2.2.2.2.1 wNext).smul _)).smul (b₀ : ℝ)⁻¹).smul θ
  have hint_t4_vec : ∀ B, Integrable (t₄ B) μ := fun B ↦ ((hb_cen₁.1 B).add (hb_cen₂.1 B)).smul θ
  have ht3_pt : ∀ (B : BatchSubsets n₀ b₀) (ξ : Ξ), ‖t₃ B ξ‖ ^ 2 ≤
      2 * θ ^ 2 * (b₀ : ℝ)⁻¹ * ∑ i ∈ B.1,
        (L_df ^ 2 * (st.u₁ i - g₁ i wNext) ^ 2 * ‖gradGHat₁ i wNext ξ‖ ^ 2 +
          L_df ^ 2 * (st.u₂ i - g₂ i wNext) ^ 2 * ‖gradGHat₂ i wNext ξ‖ ^ 2) := fun B ξ ↦ by
    dsimp only [t₃]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ0, mul_pow]
    have hm := norm_finset_mean_sq_le B.1 (batchSubsets_card B) hb₀1 (fun i ↦
      (τ / st.u₁ i - τ / g₁ i wNext) • gradGHat₁ i wNext ξ +
        (τ / st.u₂ i - τ / g₂ i wNext) • gradGHat₂ i wNext ξ)
    have hs : ∑ i ∈ B.1, ‖(τ / st.u₁ i - τ / g₁ i wNext) • gradGHat₁ i wNext ξ +
          (τ / st.u₂ i - τ / g₂ i wNext) • gradGHat₂ i wNext ξ‖ ^ 2 ≤
        ∑ i ∈ B.1, 2 * (L_df ^ 2 * (st.u₁ i - g₁ i wNext) ^ 2 * ‖gradGHat₁ i wNext ξ‖ ^ 2 +
          L_df ^ 2 * (st.u₂ i - g₂ i wNext) ^ 2 * ‖gradGHat₂ i wNext ξ‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hd1 : (τ / st.u₁ i - τ / g₁ i wNext) ^ 2 ≤ L_df ^ 2 * (st.u₁ i - g₁ i wNext) ^ 2 := by
        simpa [L_df, sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
          (abs_tau_div_sub_le hτ hc_g (hu₁ i) (hbdd₁ i wNext).1) 2
      have hd2 : (τ / st.u₂ i - τ / g₂ i wNext) ^ 2 ≤ L_df ^ 2 * (st.u₂ i - g₂ i wNext) ^ 2 := by
        simpa [L_df, sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
          (abs_tau_div_sub_le hτ hc_g (hu₂ i) (hbdd₂ i wNext).1) 2
      have h2 := norm_add_sq_le_two ((τ / st.u₁ i - τ / g₁ i wNext) • gradGHat₁ i wNext ξ)
        ((τ / st.u₂ i - τ / g₂ i wNext) • gradGHat₂ i wNext ξ)
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h2
      linarith [mul_le_mul_of_nonneg_right hd1 (sq_nonneg ‖gradGHat₁ i wNext ξ‖),
        mul_le_mul_of_nonneg_right hd2 (sq_nonneg ‖gradGHat₂ i wNext ξ‖)]
    have hm' := mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_left hs (by positivity))) (sq_nonneg θ)
    rw [← Finset.mul_sum] at hm'; linarith
  have hint_t3_dom : ∀ B : BatchSubsets n₀ b₀, Integrable (fun ξ ↦
      2 * θ ^ 2 * (b₀ : ℝ)⁻¹ * ∑ i ∈ B.1,
        (L_df ^ 2 * (st.u₁ i - g₁ i wNext) ^ 2 * ‖gradGHat₁ i wNext ξ‖ ^ 2 +
          L_df ^ 2 * (st.u₂ i - g₂ i wNext) ^ 2 * ‖gradGHat₂ i wNext ξ‖ ^ 2)) μ := fun B ↦
    (integrable_finsetSum _ fun i _ ↦
      (((hnsq₁ i).1.const_mul _).add ((hnsq₂ i).1.const_mul _))).const_mul _
  have hint_t3_sq : ∀ B, Integrable (fun ξ ↦ ‖t₃ B ξ‖ ^ 2) μ := fun B ↦
    (hint_t3_dom B).mono' ((hint_t3_vec B).aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ht3_pt B ξ)
  have ht4_pt : ∀ B ξ, ‖t₄ B ξ‖ ^ 2 ≤
      2 * θ ^ 2 * (‖ZHat₁ B ξ - ZBar₁‖ ^ 2 + ‖ZHat₂ B ξ - ZBar₂‖ ^ 2) := fun B ξ ↦ by
    dsimp only [t₄]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ0, mul_pow]
    nlinarith [norm_add_sq_le_two (ZHat₁ B ξ - ZBar₁) (ZHat₂ B ξ - ZBar₂)]
  have hint_t4_sq : ∀ B, Integrable (fun ξ ↦ ‖t₄ B ξ‖ ^ 2) μ := fun B ↦
    (((hb_cen₁.2.1 B).add (hb_cen₂.2.1 B)).const_mul (2 * θ ^ 2)).mono'
      ((hint_t4_vec B).aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ht4_pt B ξ)
  have hlipF : ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st.w -
      compositionalGrad τ g₁ g₂ gradG₁ gradG₂ wNext‖ ^ 2 ≤ L_F ^ 2 * ‖wNext - st.w‖ ^ 2 := by
    have h := hLF_sm.lipschitz st.w wNext
    rw [norm_sub_rev st.w wNext] at h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at hsq
    simpa only [L_F, L_f, L_df] using hsq
  have horth : ∀ c : W, (Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ *
      ∑ B, ∫ ξ, ⟪c, t₄ B ξ⟫_ℝ ∂μ = 0 := fun c ↦ by
    have heq : ∀ B, ∫ ξ, ⟪c, t₄ B ξ⟫_ℝ ∂μ =
        θ * (∫ ξ, ⟪c, ZHat₁ B ξ - ZBar₁⟫_ℝ ∂μ + ∫ ξ, ⟪c, ZHat₂ B ξ - ZBar₂⟫_ℝ ∂μ) := fun B ↦ by
      have hf : (fun ξ ↦ ⟪c, t₄ B ξ⟫_ℝ) =
          fun ξ ↦ θ * (⟪c, ZHat₁ B ξ - ZBar₁⟫_ℝ + ⟪c, ZHat₂ B ξ - ZBar₂⟫_ℝ) := by
        ext ξ; dsimp only [t₄]; rw [real_inner_smul_right, inner_add_right]
      have hadd := integral_add ((innerSL ℝ c).integrable_comp (hb_cen₁.1 B))
        ((innerSL ℝ c).integrable_comp (hb_cen₂.1 B))
      simp only [innerSL_apply_apply] at hadd
      dsimp only [ZHat₁, ZBar₁, ZHat₂, ZBar₂] at hf hadd ⊢
      rw [hf, integral_const_mul, hadd]
    simp_rw [heq, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hr : (Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ *
        (θ * (∑ B, ∫ ξ, ⟪c, ZHat₁ B ξ - ZBar₁⟫_ℝ ∂μ + ∑ B, ∫ ξ, ⟪c, ZHat₂ B ξ - ZBar₂⟫_ℝ ∂μ)) =
        θ * ((Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ * ∑ B, ∫ ξ, ⟪c, ZHat₁ B ξ - ZBar₁⟫_ℝ ∂μ +
          (Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ * ∑ B, ∫ ξ, ⟪c, ZHat₂ B ξ - ZBar₂⟫_ℝ ∂μ) :=
      by ring
    rw [hr, hb_cen₁.2.2.1 c, hb_cen₂.2.2.1 c]; ring
  have hfour := fourTerm_batch_expectation_le hb₀n hθ0 hθ3
    (st.v₁ - compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st.w)
    (compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st.w -
      compositionalGrad τ g₁ g₂ gradG₁ gradG₂ wNext)
    t₃ t₄ hlipF hint_t3_vec hint_t4_vec hint_t3_sq hint_t4_sq horth
  have hlhs_eq : ∫ d, gradVarF τ g₁ g₂ gradG₁ gradG₂ (step d) ∂stepMeasure n₀ b₀ m bc μ =
      (Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ * ∑ B, ∫ ξ,
        ‖(1 - θ) • (st.v₁ - compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st.w) +
          (1 - θ) • (compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st.w -
            compositionalGrad τ g₁ g₂ gradG₁ gradG₂ wNext) + t₃ B ξ + t₄ B ξ‖ ^ 2 ∂μ := by
    have hf : (fun d : StepDraw n₀ b₀ m bc Ξ ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (step d)) =
        fun d ↦ ‖(1 - θ) • (st.v₁ - compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st.w) +
          (1 - θ) • (compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st.w -
            compositionalGrad τ g₁ g₂ gradG₁ gradG₂ wNext) + t₃ d.1 d.2.2 + t₄ d.1 d.2.2‖ ^ 2 := by
      ext d; rw [gradVarF_apply]; congr 2
      dsimp only [step, t₃, t₄, ZHat₁, ZBar₁, ZHat₂, ZBar₂, wNext]
      rw [penaltyStep_v1, penaltyStep_w, compositionalGrad_apply]
      have hsub :
          (∑ i ∈ d.1.1, ((τ / st.u₁ i) • gradGHat₁ i (st.w - η • (st.v₁ + st.v₂)) d.2.2 +
            (τ / st.u₂ i) • gradGHat₂ i (st.w - η • (st.v₁ + st.v₂)) d.2.2)) =
          (∑ i ∈ d.1.1, ((τ / st.u₁ i - τ / g₁ i (st.w - η • (st.v₁ + st.v₂))) •
              gradGHat₁ i (st.w - η • (st.v₁ + st.v₂)) d.2.2 +
            (τ / st.u₂ i - τ / g₂ i (st.w - η • (st.v₁ + st.v₂))) •
              gradGHat₂ i (st.w - η • (st.v₁ + st.v₂)) d.2.2)) +
          (∑ i ∈ d.1.1, (τ / g₁ i (st.w - η • (st.v₁ + st.v₂))) •
            gradGHat₁ i (st.w - η • (st.v₁ + st.v₂)) d.2.2) +
          (∑ i ∈ d.1.1, (τ / g₂ i (st.w - η • (st.v₁ + st.v₂))) •
            gradGHat₂ i (st.w - η • (st.v₁ + st.v₂)) d.2.2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [sub_smul]; abel
      have hbar :
          (∑ i : Fin n₀, ((τ / g₁ i (st.w - η • (st.v₁ + st.v₂))) •
              gradG₁ i (st.w - η • (st.v₁ + st.v₂)) +
            (τ / g₂ i (st.w - η • (st.v₁ + st.v₂))) •
              gradG₂ i (st.w - η • (st.v₁ + st.v₂)))) =
          (∑ i : Fin n₀, (τ / g₁ i (st.w - η • (st.v₁ + st.v₂))) •
            gradG₁ i (st.w - η • (st.v₁ + st.v₂))) +
          (∑ i : Fin n₀, (τ / g₂ i (st.w - η • (st.v₁ + st.v₂))) •
            gradG₂ i (st.w - η • (st.v₁ + st.v₂))) := Finset.sum_add_distrib
      rw [hsub, hbar]
      module
    rw [hf, integral_stepMeasure_fst hbc hfour.1, smul_eq_mul]
  have ht3_avg : (Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ * ∑ B, ∫ ξ, ‖t₃ B ξ‖ ^ 2 ∂μ ≤
      2 * θ ^ 2 * L_df ^ 2 * C_dg ^ 2 * ((n₀ : ℝ)⁻¹ * ∑ i : Fin n₀,
        ((st.u₁ i - g₁ i wNext) ^ 2 + (st.u₂ i - g₂ i wNext) ^ 2)) := by
    have hB : ∀ B, ∫ ξ, ‖t₃ B ξ‖ ^ 2 ∂μ ≤ 2 * θ ^ 2 * L_df ^ 2 * C_dg ^ 2 *
        ((b₀ : ℝ)⁻¹ * ∑ i ∈ B.1, ((st.u₁ i - g₁ i wNext) ^ 2 + (st.u₂ i - g₂ i wNext) ^ 2)) :=
      fun B ↦ by
        have hm := integral_mono (hint_t3_sq B) (hint_t3_dom B) (ht3_pt B)
        have hsum_int := integral_finsetSum B.1 fun i _ ↦
          ((hnsq₁ i).1.const_mul (L_df ^ 2 * (st.u₁ i - g₁ i wNext) ^ 2)).add
          ((hnsq₂ i).1.const_mul (L_df ^ 2 * (st.u₂ i - g₂ i wNext) ^ 2))
        dsimp only [Pi.add_apply] at hsum_int
        rw [integral_const_mul, hsum_int] at hm
        have hs : ∑ i ∈ B.1, ∫ ξ,
            (L_df ^ 2 * (st.u₁ i - g₁ i wNext) ^ 2 * ‖gradGHat₁ i wNext ξ‖ ^ 2 +
              L_df ^ 2 * (st.u₂ i - g₂ i wNext) ^ 2 * ‖gradGHat₂ i wNext ξ‖ ^ 2) ∂μ ≤
            ∑ i ∈ B.1, L_df ^ 2 * C_dg ^ 2 *
              ((st.u₁ i - g₁ i wNext) ^ 2 + (st.u₂ i - g₂ i wNext) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [integral_add ((hnsq₁ i).1.const_mul _) ((hnsq₂ i).1.const_mul _),
            integral_const_mul, integral_const_mul]
          linarith [mul_le_mul_of_nonneg_left (hnsq₁ i).2
            (mul_nonneg (sq_nonneg L_df) (sq_nonneg (st.u₁ i - g₁ i wNext))),
            mul_le_mul_of_nonneg_left (hnsq₂ i).2
            (mul_nonneg (sq_nonneg L_df) (sq_nonneg (st.u₂ i - g₂ i wNext)))]
        have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * θ ^ 2 * (b₀ : ℝ)⁻¹)
        rw [← Finset.mul_sum] at hmul; linarith
    have hm := batchSubsets_mean_sum_eq hb₀1 hb₀n
      (fun i ↦ (st.u₁ i - g₁ i wNext) ^ 2 + (st.u₂ i - g₂ i wNext) ^ 2)
    simp only [smul_eq_mul] at hm
    have hb₀R : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hb₀1)
    calc (Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ * ∑ B, ∫ ξ, ‖t₃ B ξ‖ ^ 2 ∂μ
        ≤ (Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ * ∑ B,
            2 * θ ^ 2 * L_df ^ 2 * C_dg ^ 2 * ((b₀ : ℝ)⁻¹ * ∑ i ∈ B.1,
              ((st.u₁ i - g₁ i wNext) ^ 2 + (st.u₂ i - g₂ i wNext) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun B _ ↦ hB B) (by positivity)
      _ = 2 * θ ^ 2 * L_df ^ 2 * C_dg ^ 2 * (b₀ : ℝ)⁻¹ *
            ((Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ * ∑ B : BatchSubsets n₀ b₀,
              ∑ i ∈ B.1, ((st.u₁ i - g₁ i wNext) ^ 2 + (st.u₂ i - g₂ i wNext) ^ 2)) := by
          simp only [← Finset.mul_sum]; ring
      _ = 2 * θ ^ 2 * L_df ^ 2 * C_dg ^ 2 * ((n₀ : ℝ)⁻¹ * ∑ i : Fin n₀,
            ((st.u₁ i - g₁ i wNext) ^ 2 + (st.u₂ i - g₂ i wNext) ^ 2)) := by
          rw [hm]; field_simp
  have hint_vv1 : Integrable (fun d ↦ valVarG1 g₁ (step d)) (stepMeasure n₀ b₀ m bc μ) :=
    integrable_stepMeasure fun B _ ↦ by
      simp only [valVarG1_apply]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ by
        simp only [step, penaltyStep_u1, penaltyStep_w]; split_ifs
        · exact integrable_affine_sq ((hest₁' i).2.2.2.1 wNext) ((hest₁' i).2.2.2.2.1 wNext)
            ((1 - γ₁) * st.u₁ i) γ₁ (-g₁ i wNext)
        · exact integrable_const _).const_mul _
  have hint_vv2 : Integrable (fun d ↦ valVarG2 g₂ (step d)) (stepMeasure n₀ b₀ m bc μ) :=
    integrable_stepMeasure fun B _ ↦ by
      simp only [valVarG2_apply]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ by
        simp only [step, penaltyStep_u2, penaltyStep_w]; split_ifs
        · exact integrable_affine_sq ((hest₂' i).2.2.2.1 wNext) ((hest₂' i).2.2.2.2.1 wNext)
            ((1 - γ₁) * st.u₂ i) γ₁ (-g₂ i wNext)
        · exact integrable_const _).const_mul _
  have hint_du1 : Integrable (fun d : StepDraw n₀ b₀ m bc Ξ ↦
      (n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1, ((step d).u₁ i - st.u₁ i) ^ 2) (stepMeasure n₀ b₀ m bc μ) :=
    integrable_stepMeasure fun B Bc ↦ (integrable_finsetSum B.1 fun i hi ↦ by
      have heq : (fun ξ ↦ ((step (B, Bc, ξ)).u₁ i - st.u₁ i) ^ 2) =
          fun ξ ↦ ((1 - γ₁) * st.u₁ i + γ₁ * gHat₁ i wNext ξ - st.u₁ i) ^ 2 := by
        ext ξ; dsimp only [step]
        rw [penaltyStep_u1, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))]
      rw [heq]; exact integrable_affine_sq ((hest₁' i).2.2.2.1 wNext) ((hest₁' i).2.2.2.2.1 wNext)
        ((1 - γ₁) * st.u₁ i) γ₁ (-st.u₁ i)).const_mul _
  have hint_du2 : Integrable (fun d : StepDraw n₀ b₀ m bc Ξ ↦
      (n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1, ((step d).u₂ i - st.u₂ i) ^ 2) (stepMeasure n₀ b₀ m bc μ) :=
    integrable_stepMeasure fun B Bc ↦ (integrable_finsetSum B.1 fun i hi ↦ by
      have heq : (fun ξ ↦ ((step (B, Bc, ξ)).u₂ i - st.u₂ i) ^ 2) =
          fun ξ ↦ ((1 - γ₁) * st.u₂ i + γ₁ * gHat₂ i wNext ξ - st.u₂ i) ^ 2 := by
        ext ξ; dsimp only [step]
        rw [penaltyStep_u2, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi))]
      rw [heq]; exact integrable_affine_sq ((hest₂' i).2.2.2.1 wNext) ((hest₂' i).2.2.2.2.1 wNext)
        ((1 - γ₁) * st.u₂ i) γ₁ (-st.u₂ i)).const_mul _
  have : IsProbabilityMeasure (stepMeasure n₀ b₀ m bc μ) :=
    isProbabilityMeasure_stepMeasure hb₀n hbc μ
  have hint_vv1' : Integrable (fun d : StepDraw n₀ b₀ m bc Ξ ↦
      (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, ((step d).u₁ i - g₁ i wNext) ^ 2) (stepMeasure n₀ b₀ m bc μ) :=
    hint_vv1.congr (Filter.Eventually.of_forall fun d ↦ by simp [valVarG1_apply, step, wNext])
  have hint_vv2' : Integrable (fun d : StepDraw n₀ b₀ m bc Ξ ↦
      (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, ((step d).u₂ i - g₂ i wNext) ^ 2) (stepMeasure n₀ b₀ m bc μ) :=
    hint_vv2.congr (Filter.Eventually.of_forall fun d ↦ by simp [valVarG2_apply, step, wNext])
  have hv_split1 := val_err_split_expectation_le hθ0 hθ3 st.u₁ (fun i ↦ g₁ i wNext)
    (fun d ↦ d.1.1) (fun d i ↦ (step d).u₁ i)
    (fun d i hi ↦ by simp [step, penaltyStep_u1, hi]) hint_vv1' hint_du1
  have hv_split2 := val_err_split_expectation_le hθ0 hθ3 st.u₂ (fun i ↦ g₂ i wNext)
    (fun d ↦ d.1.1) (fun d i ↦ (step d).u₂ i)
    (fun d i hi ↦ by simp [step, penaltyStep_u2, hi]) hint_vv2' hint_du2
  have ht3_tot : ((2 + 3 * θ) / θ) * ((Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ *
        ∑ B, ∫ ξ, ‖t₃ B ξ‖ ^ 2 ∂μ) ≤
      10 * θ * L_df ^ 2 * C_dg ^ 2 * ∫ d, (valVarG1 g₁ (step d) + valVarG2 g₂ (step d))
          ∂stepMeasure n₀ b₀ m bc μ +
        6 * L_df ^ 2 * C_dg ^ 2 * ∫ d, ((n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1,
          (((step d).u₁ i - st.u₁ i) ^ 2 + ((step d).u₂ i - st.u₂ i) ^ 2))
          ∂stepMeasure n₀ b₀ m bc μ := by
    have hm1 := mul_le_mul_of_nonneg_left ht3_avg (by positivity : 0 ≤ (2 + 3 * θ) / θ)
    have hsum_eq : (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀,
        ((st.u₁ i - g₁ i wNext) ^ 2 + (st.u₂ i - g₂ i wNext) ^ 2) =
        ((n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₁ i - g₁ i wNext) ^ 2) +
          ((n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₂ i - g₂ i wNext) ^ 2) := by
      rw [Finset.sum_add_distrib, mul_add]
    have hdu_eq : (fun d : StepDraw n₀ b₀ m bc Ξ ↦ (n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1,
        (((step d).u₁ i - st.u₁ i) ^ 2 + ((step d).u₂ i - st.u₂ i) ^ 2)) =
        fun d ↦ ((n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1, ((step d).u₁ i - st.u₁ i) ^ 2) +
          ((n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1, ((step d).u₂ i - st.u₂ i) ^ 2) := by
      ext d; rw [Finset.sum_add_distrib, mul_add]
    rw [integral_add hint_vv1 hint_vv2, hdu_eq, integral_add hint_du1 hint_du2]
    have hv12 := mul_le_mul_of_nonneg_left (add_le_add hv_split1 hv_split2)
      (mul_nonneg (sq_nonneg L_df) (sq_nonneg C_dg))
    have hv1_int : ∫ d, ((n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, ((step d).u₁ i - g₁ i wNext) ^ 2)
        ∂stepMeasure n₀ b₀ m bc μ =
        ∫ d, valVarG1 g₁ (step d) ∂stepMeasure n₀ b₀ m bc μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun d ↦ by simp [valVarG1_apply, step, wNext])
    have hv2_int : ∫ d, ((n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, ((step d).u₂ i - g₂ i wNext) ^ 2)
        ∂stepMeasure n₀ b₀ m bc μ =
        ∫ d, valVarG2 g₂ (step d) ∂stepMeasure n₀ b₀ m bc μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun d ↦ by simp [valVarG2_apply, step, wNext])
    rw [hv1_int, hv2_int] at hv12
    rw [hsum_eq] at hm1
    have htwice : ((2 + 3 * θ) / θ) * (2 * θ ^ 2 * L_df ^ 2 * C_dg ^ 2 *
          (((n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₁ i - g₁ i wNext) ^ 2) +
            ((n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₂ i - g₂ i wNext) ^ 2))) =
        2 * (L_df ^ 2 * C_dg ^ 2 *
          (((2 + 3 * θ) / θ) * θ ^ 2 * ((n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₁ i - g₁ i wNext) ^ 2) +
            ((2 + 3 * θ) / θ) * θ ^ 2 *
              ((n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (st.u₂ i - g₂ i wNext) ^ 2))) := by
      ring
    have hv12_2 := mul_le_mul_of_nonneg_left hv12 zero_le_two
    have hrhs_eq : 2 * (L_df ^ 2 * C_dg ^ 2 *
        (5 * θ * ∫ d, valVarG1 g₁ (step d) ∂stepMeasure n₀ b₀ m bc μ +
          3 * ∫ d, ((n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1, ((step d).u₁ i - st.u₁ i) ^ 2)
            ∂stepMeasure n₀ b₀ m bc μ +
        (5 * θ * ∫ d, valVarG2 g₂ (step d) ∂stepMeasure n₀ b₀ m bc μ +
          3 * ∫ d, ((n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1, ((step d).u₂ i - st.u₂ i) ^ 2)
            ∂stepMeasure n₀ b₀ m bc μ))) =
        10 * θ * L_df ^ 2 * C_dg ^ 2 *
          (∫ d, valVarG1 g₁ (step d) ∂stepMeasure n₀ b₀ m bc μ +
            ∫ d, valVarG2 g₂ (step d) ∂stepMeasure n₀ b₀ m bc μ) +
        6 * L_df ^ 2 * C_dg ^ 2 *
          (∫ d, ((n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1, ((step d).u₁ i - st.u₁ i) ^ 2)
            ∂stepMeasure n₀ b₀ m bc μ +
           ∫ d, ((n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1, ((step d).u₂ i - st.u₂ i) ^ 2)
            ∂stepMeasure n₀ b₀ m bc μ) := by ring
    linarith [hm1, htwice, hv12_2, hrhs_eq]
  have ht4_tot : 2 * ((Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ * ∑ B, ∫ ξ, ‖t₄ B ξ‖ ^ 2 ∂μ) ≤
      8 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) := by
    let bmin := Nat.min b₀ (Nat.min b₁ b₂)
    have hbminR : (0 : ℝ) < (bmin : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_min hb₀1 (le_min hb₁ hb₂)))
    have hB : ∀ B, ∫ ξ, ‖t₄ B ξ‖ ^ 2 ∂μ ≤ 2 * θ ^ 2 *
        (∫ ξ, ‖ZHat₁ B ξ - ZBar₁‖ ^ 2 ∂μ + ∫ ξ, ‖ZHat₂ B ξ - ZBar₂‖ ^ 2 ∂μ) := fun B ↦ by
      have hm := integral_mono (hint_t4_sq B)
        (((hb_cen₁.2.1 B).add (hb_cen₂.2.1 B)).const_mul (2 * θ ^ 2)) (ht4_pt B)
      have ha := integral_add (hb_cen₁.2.1 B) (hb_cen₂.2.1 B)
      dsimp only [ZHat₁, ZBar₁, ZHat₂, ZBar₂, Pi.add_apply] at hm ha ⊢
      rw [integral_const_mul, ha] at hm; exact hm
    have havg := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun B (_ : B ∈ Finset.univ) ↦ hB B)
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (BatchSubsets n₀ b₀))))
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at havg
    have hc1 : σ_dg ^ 2 / (b₁ : ℝ) + L_g ^ 2 / (b₀ : ℝ) ≤ (σ_dg ^ 2 + L_g ^ 2) / (bmin : ℝ) := by
      rw [add_div]; exact add_le_add
        (div_le_div_of_nonneg_left (sq_nonneg _) hbminR
          (Nat.cast_le.mpr ((Nat.min_le_right _ _).trans (Nat.min_le_left _ _))))
        (div_le_div_of_nonneg_left (sq_nonneg _) hbminR (Nat.cast_le.mpr (Nat.min_le_left _ _)))
    have hc2 : σ_dg ^ 2 / (b₂ : ℝ) + L_g ^ 2 / (b₀ : ℝ) ≤ (σ_dg ^ 2 + L_g ^ 2) / (bmin : ℝ) := by
      rw [add_div]; exact add_le_add
        (div_le_div_of_nonneg_left (sq_nonneg _) hbminR
          (Nat.cast_le.mpr ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _))))
        (div_le_div_of_nonneg_left (sq_nonneg _) hbminR (Nat.cast_le.mpr (Nat.min_le_left _ _)))
    have hv1 := hb_cen₁.2.2.2.trans (mul_le_mul_of_nonneg_left hc1 (sq_nonneg L_f))
    have hv2 := hb_cen₂.2.2.2.trans (mul_le_mul_of_nonneg_left hc2 (sq_nonneg L_f))
    have hr : (Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ *
        (2 * θ ^ 2 * (∑ B, ∫ ξ, ‖ZHat₁ B ξ - ZBar₁‖ ^ 2 ∂μ +
          ∑ B, ∫ ξ, ‖ZHat₂ B ξ - ZBar₂‖ ^ 2 ∂μ)) =
        2 * θ ^ 2 * ((Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ *
            ∑ B, ∫ ξ, ‖ZHat₁ B ξ - ZBar₁‖ ^ 2 ∂μ +
          (Fintype.card (BatchSubsets n₀ b₀) : ℝ)⁻¹ *
            ∑ B, ∫ ξ, ‖ZHat₂ B ξ - ZBar₂‖ ^ 2 ∂μ) := by ring
    have h4 : 2 * (2 * θ ^ 2 * (L_f ^ 2 * ((σ_dg ^ 2 + L_g ^ 2) / (bmin : ℝ)) +
        L_f ^ 2 * ((σ_dg ^ 2 + L_g ^ 2) / (bmin : ℝ)))) =
        8 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / (bmin : ℝ) := by ring
    nlinarith [havg, hr, hv1, hv2, h4]
  rw [hlhs_eq, gradVarF_apply]
  linarith [hfour.2, ht3_tot, ht4_tot]

end CompositionalGradientVariance

end Papers.arxiv_2410_03955
