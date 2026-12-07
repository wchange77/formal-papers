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

public import Papers.arxiv_2410_03955.CompositionalGradVariance
public import Papers.arxiv_2410_03955.PenaltyGradVariance
public import Papers.arxiv_2410_03955.TrajectoryMeasurability

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Step Trajectory Integrability and Unconditional Variance Recursions

This module lifts the one-step stochastic variance bounds of `ValueVariance`,
`CompositionalGradVariance`, and `PenaltyGradVariance` (Lemmas 5--9 of `arXiv:2410.03955v1`) from
conditional expectations on `StepDraw` to full multi-step expectations over
`Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t` equipped with `histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) t`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.IntegrablePenaltyVariances`: joint integrability predicate for the
  five variance functionals $(\Delta_1, \Delta_2, \Xi_1, \Xi_2, \Gamma)$.
* `Papers.arxiv_2410_03955.integrable_step_w_sq`: integrability of the step squared displacement
  $\|w^{t+1} - w^t\|^2$ deduced from `MeasurablePenaltyIter` and `IntegrablePenaltyVariances`.
* `Papers.arxiv_2410_03955.penaltyRun_step_integrable_and_bounds`: unconditional full-trajectory
  one-step integrability and all five variance recursions for `penaltyRun` from step `t` to `t+1`.
* `Papers.arxiv_2410_03955.penaltyRun_integrablePenaltyVariances`: induction proving
  `IntegrablePenaltyVariances` at every horizon `t : ℕ`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Multi-step trajectory expectations in Lemmas 5--9 (`\label{eqn:lemma1}`, lines 1666--2081):
    `penaltyRun_step_integrable_and_bounds`, `penaltyRun_integrablePenaltyVariances`.

-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

/-! ### 1. Fiberwise Step Integrability under `stepMeasure` -/

section StepIntegrability

private lemma step_integrable_valVar {W Ξ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ b₂ b_k : ℕ} {τ β γ₁ γ₂ θ η σ_g σ_dg σ_h σ_dh : ℝ}
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    (hest₁ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₁ (g₁ i) (gradG₁ i) (gHat₁ i) (gradGHat₁ i))
    (hest₂ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₂ (g₂ i) (gradG₂ i) (gHat₂ i) (gradGHat₂ i))
    (hestH : ∀ k : Fin m,
      EstimatorVarianceBound μ σ_h σ_dh b_k (h k) (gradH k) (hHat k) (gradHHat k))
    (st : PenaltyIter W n₀ m) :
    let step := penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st
    let ν := stepMeasure n₀ b₀ m bc μ
    Integrable (fun d ↦ valVarG1 g₁ (step d)) ν ∧
    Integrable (fun d ↦ valVarG2 g₂ (step d)) ν ∧
    Integrable (fun d ↦ valVarH h (step d)) ν ∧
    Integrable (fun d ↦ ∑ i ∈ d.1.1, ((step d).u₁ i - st.u₁ i) ^ 2) ν ∧
    Integrable (fun d ↦ ∑ i ∈ d.1.1, ((step d).u₂ i - st.u₂ i) ^ 2) ν ∧
    Integrable (fun d ↦ ∑ k ∈ d.2.1.1, ((step d).u k - st.u k) ^ 2) ν := by
  intro step ν
  have hest₁' := fun i ↦ estimatorVarianceBound_iff.mp (hest₁ i)
  have hest₂' := fun i ↦ estimatorVarianceBound_iff.mp (hest₂ i)
  have hestH' := fun k ↦ estimatorVarianceBound_iff.mp (hestH k)
  let wNext := st.w - η • (st.v₁ + st.v₂)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine integrable_stepMeasure fun _ _ ↦ by
      simp only [valVarG1_apply]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ by
        simp only [step, penaltyStep_u1, penaltyStep_w]; split_ifs
        · exact integrable_affine_sq ((hest₁' i).2.2.2.1 wNext) ((hest₁' i).2.2.2.2.1 wNext)
            ((1 - γ₁) * st.u₁ i) γ₁ (-g₁ i wNext)
        · exact integrable_const _).const_mul _
  · refine integrable_stepMeasure fun _ _ ↦ by
      simp only [valVarG2_apply]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ by
        simp only [step, penaltyStep_u2, penaltyStep_w]; split_ifs
        · exact integrable_affine_sq ((hest₂' i).2.2.2.1 wNext) ((hest₂' i).2.2.2.2.1 wNext)
            ((1 - γ₁) * st.u₂ i) γ₁ (-g₂ i wNext)
        · exact integrable_const _).const_mul _
  · refine integrable_stepMeasure fun _ _ ↦ by
      simp only [valVarH_apply]
      exact (integrable_finsetSum Finset.univ fun k _ ↦ by
        simp only [step, penaltyStep_u, penaltyStep_w]; split_ifs
        · exact integrable_affine_sq ((hestH' k).2.2.2.1 wNext) ((hestH' k).2.2.2.2.1 wNext)
            ((1 - γ₂) * st.u k) γ₂ (-h k wNext)
        · exact integrable_const _).const_mul _
  · refine integrable_stepMeasure fun B Bc ↦ integrable_finsetSum B.1 fun i hi ↦ ?_
    have heq : (fun ξ ↦ ((step (B, Bc, ξ)).u₁ i - st.u₁ i) ^ 2) =
        fun ξ ↦ ((1 - γ₁) * st.u₁ i + γ₁ * gHat₁ i wNext ξ - st.u₁ i) ^ 2 := by
      ext ξ; simp only [step, penaltyStep_u1, hi, ↓reduceIte]; rfl
    rw [heq]
    exact integrable_affine_sq ((hest₁' i).2.2.2.1 wNext) ((hest₁' i).2.2.2.2.1 wNext)
      ((1 - γ₁) * st.u₁ i) γ₁ (-st.u₁ i)
  · refine integrable_stepMeasure fun B Bc ↦ integrable_finsetSum B.1 fun i hi ↦ ?_
    have heq : (fun ξ ↦ ((step (B, Bc, ξ)).u₂ i - st.u₂ i) ^ 2) =
        fun ξ ↦ ((1 - γ₁) * st.u₂ i + γ₁ * gHat₂ i wNext ξ - st.u₂ i) ^ 2 := by
      ext ξ; simp only [step, penaltyStep_u2, hi, ↓reduceIte]; rfl
    rw [heq]
    exact integrable_affine_sq ((hest₂' i).2.2.2.1 wNext) ((hest₂' i).2.2.2.2.1 wNext)
      ((1 - γ₁) * st.u₂ i) γ₁ (-st.u₂ i)
  · refine integrable_stepMeasure fun B Bc ↦ integrable_finsetSum Bc.1 fun k hk ↦ ?_
    have heq : (fun ξ ↦ ((step (B, Bc, ξ)).u k - st.u k) ^ 2) =
        fun ξ ↦ ((1 - γ₂) * st.u k + γ₂ * hHat k wNext ξ - st.u k) ^ 2 := by
      ext ξ; simp only [step, penaltyStep_u, hk, ↓reduceIte]; rfl
    rw [heq]
    exact integrable_affine_sq ((hestH' k).2.2.2.1 wNext) ((hestH' k).2.2.2.2.1 wNext)
      ((1 - γ₂) * st.u k) γ₂ (-st.u k)

private lemma step_integrable_gradVar {W Ξ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hbc1 : 1 ≤ bc)
    {τ β γ₁ γ₂ θ η L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh : ℝ}
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    (hest₁ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₁ (g₁ i) (gradG₁ i) (gHat₁ i) (gradGHat₁ i))
    (hest₂ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₂ (g₂ i) (gradG₂ i) (gHat₂ i) (gradGHat₂ i))
    (hestH : ∀ k : Fin m,
      EstimatorVarianceBound μ σ_h σ_dh b_k (h k) (gradH k) (hHat k) (gradHHat k))
    (st : PenaltyIter W n₀ m) :
    let step := penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st
    let ν := stepMeasure n₀ b₀ m bc μ
    Integrable (fun d ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (step d)) ν ∧
    Integrable (fun d ↦ gradVarH β h gradH (step d)) ν := by
  intro step ν
  rcases (scoreSmoothBounded_def _ _ _ _ _ _ _ _).mp hregG with
    ⟨hL_g, _, _, hlip₁, hlip₂, hsm₁, hsm₂, _, _⟩
  rcases (constraintSmoothBounded_def _ _ _ _ _).mp hregH with
    ⟨hL_h, _, hlipH, hsmH, _⟩
  have hest₁' := fun i ↦ estimatorVarianceBound_iff.mp (hest₁ i)
  have hest₂' := fun i ↦ estimatorVarianceBound_iff.mp (hest₂ i)
  have hestH' := fun k ↦ estimatorVarianceBound_iff.mp (hestH k)
  let wNext := st.w - η • (st.v₁ + st.v₂)
  constructor
  · refine integrable_stepMeasure fun B Bc ↦ ?_
    simp only [gradVarF_apply]
    have hw_step : ∀ ξ, (step (B, Bc, ξ)).w = wNext := fun ξ ↦
      penaltyStep_w τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st (B, Bc, ξ)
    simp_rw [hw_step]
    let gF := compositionalGrad τ g₁ g₂ gradG₁ gradG₂ wNext
    have hvec : Integrable (fun ξ ↦ (step (B, Bc, ξ)).v₁ - gF) μ := by
      simp only [step, penaltyStep_v1]
      exact ((integrable_const ((1 - θ) • st.v₁)).add
        (((integrable_finsetSum B.1 fun i _ ↦
          (((hest₁' i).2.2.2.2.2.2.2.1 wNext).smul (τ / st.u₁ i)).add
          (((hest₂' i).2.2.2.2.2.2.2.1 wNext).smul (τ / st.u₂ i))).smul (b₀ : ℝ)⁻¹).smul
          θ)).sub (integrable_const gF)
    have hnsq₁ := fun i ↦ integrable_and_integral_norm_sq_le (hest₁ i) wNext
      (norm_grad_le_of_hasFDerivAt_lipschitz hL_g ((hsm₁ i).hasFDerivAt wNext) (hlip₁ i)) hL_g
    have hnsq₂ := fun i ↦ integrable_and_integral_norm_sq_le (hest₂ i) wNext
      (norm_grad_le_of_hasFDerivAt_lipschitz hL_g ((hsm₂ i).hasFDerivAt wNext) (hlip₂ i)) hL_g
    have hdom : Integrable (fun ξ ↦ 2 * ‖(1 - θ) • st.v₁ - gF‖ ^ 2 +
        2 * θ ^ 2 * (b₀ : ℝ)⁻¹ * ∑ i ∈ B.1,
          (2 * (τ / st.u₁ i) ^ 2 * ‖gradGHat₁ i wNext ξ‖ ^ 2 +
            2 * (τ / st.u₂ i) ^ 2 * ‖gradGHat₂ i wNext ξ‖ ^ 2)) μ :=
      (integrable_const _).add ((integrable_finsetSum B.1 fun i _ ↦
        (((hnsq₁ i).1.const_mul _).add ((hnsq₂ i).1.const_mul _))).const_mul _)
    refine hdom.mono' (hvec.aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have heq : (step (B, Bc, ξ)).v₁ - gF = ((1 - θ) • st.v₁ - gF) +
        θ • ((b₀ : ℝ)⁻¹ • ∑ i ∈ B.1,
          ((τ / st.u₁ i) • gradGHat₁ i wNext ξ + (τ / st.u₂ i) • gradGHat₂ i wNext ξ)) := by
      simp only [step, penaltyStep_v1, wNext]; abel
    rw [heq]
    have h2 := norm_add_sq_le_two ((1 - θ) • st.v₁ - gF)
      (θ • ((b₀ : ℝ)⁻¹ • ∑ i ∈ B.1,
        ((τ / st.u₁ i) • gradGHat₁ i wNext ξ + (τ / st.u₂ i) • gradGHat₂ i wNext ξ)))
    have hbatch : ‖θ • ((b₀ : ℝ)⁻¹ • ∑ i ∈ B.1,
        ((τ / st.u₁ i) • gradGHat₁ i wNext ξ + (τ / st.u₂ i) • gradGHat₂ i wNext ξ))‖ ^ 2 ≤
        θ ^ 2 * (b₀ : ℝ)⁻¹ * ∑ i ∈ B.1,
          (2 * (τ / st.u₁ i) ^ 2 * ‖gradGHat₁ i wNext ξ‖ ^ 2 +
            2 * (τ / st.u₂ i) ^ 2 * ‖gradGHat₂ i wNext ξ‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc (θ ^ 2)]
      refine mul_le_mul_of_nonneg_left
        ((norm_finset_mean_sq_le B.1 (batchSubsets_card B) hb₀1 fun i ↦
            (τ / st.u₁ i) • gradGHat₁ i wNext ξ + (τ / st.u₂ i) • gradGHat₂ i wNext ξ).trans ?_)
        (sq_nonneg θ)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      have hi := norm_add_sq_le_two ((τ / st.u₁ i) • gradGHat₁ i wNext ξ)
        ((τ / st.u₂ i) • gradGHat₂ i wNext ξ)
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hi
      linarith
    linarith
  · refine integrable_stepMeasure fun B Bc ↦ ?_
    simp only [gradVarH_apply]
    have hw_step : ∀ ξ, (step (B, Bc, ξ)).w = wNext := fun ξ ↦
      penaltyStep_w τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat st (B, Bc, ξ)
    simp_rw [hw_step]
    let gH := quadPenaltyGrad β h gradH wNext
    have hvec : Integrable (fun ξ ↦ (step (B, Bc, ξ)).v₂ - gH) μ := by
      simp only [step, penaltyStep_v2]
      exact ((integrable_const ((1 - θ) • st.v₂)).add
        (((integrable_finsetSum Bc.1 fun k _ ↦
          ((hestH' k).2.2.2.2.2.2.2.1 wNext).smul (β * max (st.u k) 0)).smul
          (bc : ℝ)⁻¹).smul θ)).sub (integrable_const gH)
    have hnsq := fun k ↦ integrable_and_integral_norm_sq_le (hestH k) wNext
      (norm_grad_le_of_hasFDerivAt_lipschitz hL_h ((hsmH k).hasFDerivAt wNext) (hlipH k)) hL_h
    have hdom : Integrable (fun ξ ↦ 2 * ‖(1 - θ) • st.v₂ - gH‖ ^ 2 +
        2 * θ ^ 2 * (bc : ℝ)⁻¹ * ∑ k ∈ Bc.1,
          (β * max (st.u k) 0) ^ 2 * ‖gradHHat k wNext ξ‖ ^ 2) μ :=
      (integrable_const _).add ((integrable_finsetSum Bc.1 fun k _ ↦
        (hnsq k).1.const_mul _).const_mul _)
    refine hdom.mono' (hvec.aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have heq : (step (B, Bc, ξ)).v₂ - gH = ((1 - θ) • st.v₂ - gH) +
        θ • ((bc : ℝ)⁻¹ • ∑ k ∈ Bc.1, (β * max (st.u k) 0) • gradHHat k wNext ξ) := by
      simp only [step, penaltyStep_v2, wNext]; abel
    rw [heq]
    have h2 := norm_add_sq_le_two ((1 - θ) • st.v₂ - gH)
      (θ • ((bc : ℝ)⁻¹ • ∑ k ∈ Bc.1, (β * max (st.u k) 0) • gradHHat k wNext ξ))
    have hbatch : ‖θ • ((bc : ℝ)⁻¹ • ∑ k ∈ Bc.1,
        (β * max (st.u k) 0) • gradHHat k wNext ξ)‖ ^ 2 ≤
        θ ^ 2 * (bc : ℝ)⁻¹ * ∑ k ∈ Bc.1, (β * max (st.u k) 0) ^ 2 * ‖gradHHat k wNext ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc (θ ^ 2)]
      refine mul_le_mul_of_nonneg_left
        ((norm_finset_mean_sq_le Bc.1 (batchSubsets_card Bc) hbc1 fun k ↦
            (β * max (st.u k) 0) • gradHHat k wNext ξ).trans ?_)
        (sq_nonneg θ)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith

end StepIntegrability

/-! ### 2. Trajectory Variance Integrability and Unconditional Recursions -/

section TrajectoryRecursions

/-- Joint integrability predicate for the five variance functionals $(\Delta_1, \Delta_2, \Xi_1,
\Xi_2, \Gamma)$ on a probability space `Ω`. -/
def IntegrablePenaltyVariances {Ω W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {n₀ m : ℕ} (μ₀ : Measure Ω) (τ β : ℝ)
    (g₁ g₂ : Fin n₀ → W → ℝ) (gradG₁ gradG₂ : Fin n₀ → W → W)
    (h : Fin m → W → ℝ) (gradH : Fin m → W → W)
    (st : Ω → PenaltyIter W n₀ m) : Prop :=
  Integrable (fun ω ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω)) μ₀ ∧
  Integrable (fun ω ↦ gradVarH β h gradH (st ω)) μ₀ ∧
  Integrable (fun ω ↦ valVarG1 g₁ (st ω)) μ₀ ∧
  Integrable (fun ω ↦ valVarG2 g₂ (st ω)) μ₀ ∧
  Integrable (fun ω ↦ valVarH h (st ω)) μ₀

theorem integrablePenaltyVariances_def {Ω W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {n₀ m : ℕ} (μ₀ : Measure Ω) (τ β : ℝ)
    (g₁ g₂ : Fin n₀ → W → ℝ) (gradG₁ gradG₂ : Fin n₀ → W → W)
    (h : Fin m → W → ℝ) (gradH : Fin m → W → W)
    (st : Ω → PenaltyIter W n₀ m) :
    IntegrablePenaltyVariances μ₀ τ β g₁ g₂ gradG₁ gradG₂ h gradH st =
      (Integrable (fun ω ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω)) μ₀ ∧
      Integrable (fun ω ↦ gradVarH β h gradH (st ω)) μ₀ ∧
      Integrable (fun ω ↦ valVarG1 g₁ (st ω)) μ₀ ∧
      Integrable (fun ω ↦ valVarG2 g₂ (st ω)) μ₀ ∧
      Integrable (fun ω ↦ valVarH h (st ω)) μ₀) := by rfl

@[simp]
theorem integrablePenaltyVariances_iff {Ω W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {n₀ m : ℕ} {μ₀ : Measure Ω} {τ β : ℝ}
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    {st : Ω → PenaltyIter W n₀ m} :
    IntegrablePenaltyVariances μ₀ τ β g₁ g₂ gradG₁ gradG₂ h gradH st ↔
      Integrable (fun ω ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω)) μ₀ ∧
      Integrable (fun ω ↦ gradVarH β h gradH (st ω)) μ₀ ∧
      Integrable (fun ω ↦ valVarG1 g₁ (st ω)) μ₀ ∧
      Integrable (fun ω ↦ valVarG2 g₂ (st ω)) μ₀ ∧
      Integrable (fun ω ↦ valVarH h (st ω)) μ₀ := by rfl

/-- Step-displacement square integrability deduced from `MeasurablePenaltyIter` and
`IntegrablePenaltyVariances`. -/
theorem integrable_step_w_sq {W Ω : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n₀ m : ℕ} (hn₀ : 0 < n₀) (hm : 0 < m)
    {τ β η L_g L_dg c_g C_g L_h L_dh C_h : ℝ} (hτ : 0 ≤ τ) (hβ : 0 ≤ β)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    {st : Ω → PenaltyIter W n₀ m} (hm_st : MeasurablePenaltyIter st)
    (hi_st : IntegrablePenaltyVariances P τ β g₁ g₂ gradG₁ gradG₂ h gradH st) :
    Integrable (fun ω ↦ ‖((st ω).w - η • ((st ω).v₁ + (st ω).v₂)) - (st ω).w‖ ^ 2) P := by
  rcases measurablePenaltyIter_iff.mp hm_st with ⟨hw, hv₁, hv₂, _, _, _⟩
  rcases integrablePenaltyVariances_iff.mp hi_st with ⟨hi_df, hi_dh, _, _, _⟩
  let bF := 2 * (τ / c_g) * L_g
  let bH := β * C_h * L_h
  have hmeas : Measurable (fun ω ↦ ‖((st ω).w - η • ((st ω).v₁ + (st ω).v₂)) - (st ω).w‖ ^ 2) := by
    have hv12 : Measurable (fun ω ↦ (st ω).v₁ + (st ω).v₂) :=
      continuous_add.measurable.comp (hv₁.prodMk hv₂)
    have hsm : Measurable (fun ω ↦ η • ((st ω).v₁ + (st ω).v₂)) :=
      continuous_smul.measurable.comp (measurable_const.prodMk hv12)
    have hwN : Measurable (fun ω ↦ (st ω).w - η • ((st ω).v₁ + (st ω).v₂)) :=
      continuous_sub.measurable.comp (hw.prodMk hsm)
    exact ((continuous_norm.measurable.comp
      (continuous_sub.measurable.comp (hwN.prodMk hw))).pow_const 2)
  have hdom : Integrable (fun ω ↦
      4 * η ^ 2 * gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω) +
      4 * η ^ 2 * gradVarH β h gradH (st ω) +
      (4 * η ^ 2 * bF ^ 2 + 4 * η ^ 2 * bH ^ 2)) P :=
    (((hi_df.const_mul _).add (hi_dh.const_mul _)).add (integrable_const _))
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hdiff : ((st ω).w - η • ((st ω).v₁ + (st ω).v₂)) - (st ω).w =
      -η • ((st ω).v₁ + (st ω).v₂) := by rw [sub_sub_cancel_left, neg_smul]
  have hnorm_v1 : ‖(st ω).v₁‖ ^ 2 ≤ 2 * gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω) + 2 * bF ^ 2 := by
    have h2 := norm_add_sq_le_two ((st ω).v₁ - compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (st ω).w)
      (compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (st ω).w)
    have hbd := (compositionalObj_abs_and_grad_le hn₀ hτ hregG (st ω).w).2
    have hsq : ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (st ω).w‖ ^ 2 ≤ bF ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    rw [sub_add_cancel] at h2; rw [gradVarF_apply]; linarith
  have hnorm_v2 : ‖(st ω).v₂‖ ^ 2 ≤ 2 * gradVarH β h gradH (st ω) + 2 * bH ^ 2 := by
    have h2 := norm_add_sq_le_two ((st ω).v₂ - quadPenaltyGrad β h gradH (st ω).w)
      (quadPenaltyGrad β h gradH (st ω).w)
    have hbd := norm_quadPenaltyGrad_le hm hβ hregH (st ω).w
    have hsq : ‖quadPenaltyGrad β h gradH (st ω).w‖ ^ 2 ≤ bH ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd 2
    rw [sub_add_cancel] at h2; rw [gradVarH_apply]; linarith
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have h12 := norm_add_sq_le_two (st ω).v₁ (st ω).v₂
  nlinarith [sq_nonneg η]

private lemma integrable_nonneg_prod_step {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    {f : α × β → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ p, 0 ≤ f p)
    (hf_fib : ∀ x, Integrable (fun y ↦ f (x, y)) ν)
    {upper : α → ℝ} (hup_int : Integrable upper P)
    (hle : ∀ x, ∫ y, f (x, y) ∂ν ≤ upper x) :
    Integrable f (P.prod ν) := by
  have hb : Integrable (fun x ↦ ∫ y, ‖f (x, y)‖ ∂ν) P := by
    have heq : (fun x ↦ ∫ y, ‖f (x, y)‖ ∂ν) = fun x ↦ ∫ y, f (x, y) ∂ν := by
      ext x; congr 1 with y; exact Real.norm_of_nonneg (hf_nn (x, y))
    rw [heq]
    refine hup_int.mono' hf_meas.aestronglyMeasurable.integral_prod_right'
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ hf_nn (x, y))]
    exact hle x
  exact (integrable_prod_iff hf_meas.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall hf_fib, hb⟩

private lemma split_step_bound_and_diff {a s r N : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hN : 0 < N)
    (hle : a ≤ r - (1 / (4 * N)) * s) :
    a ≤ r ∧ s ≤ (4 * N) * r := by
  have h1 : (1 / (4 * N)) * s ≤ r := by linarith
  refine ⟨by have : 0 ≤ (1 / (4 * N)) * s := by positivity
             linarith, ?_⟩
  have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * N)
  have h4 : (4 * N) * ((1 / (4 * N)) * s) = s := by field_simp
  linarith

/-- Measurability of the five variance functionals on `Ω₀`. -/
private lemma step_measurables {W Ω₀ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] [MeasurableSpace Ω₀]
    {n₀ m : ℕ} {τ β L_g L_dg c_g C_g L_h L_dh C_h : ℝ}
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hn₀ : 0 < n₀) (hm : 0 < m) (hτ : 0 ≤ τ) (hβ : 0 ≤ β)
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    {st : Ω₀ → PenaltyIter W n₀ m} (hm_st : MeasurablePenaltyIter st) :
    Measurable (fun ω ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω)) ∧
    Measurable (fun ω ↦ gradVarH β h gradH (st ω)) ∧
    Measurable (fun ω ↦ valVarG1 g₁ (st ω)) ∧
    Measurable (fun ω ↦ valVarG2 g₂ (st ω)) ∧
    Measurable (fun ω ↦ valVarH h (st ω)) := by
  rcases measurablePenaltyIter_iff.mp hm_st with ⟨hw, hv₁, hv₂, hu₁, hu₂, hu⟩
  rcases continuous_score_grad hregG with ⟨hg₁c, hg₂c, _, _⟩
  rcases continuous_constraint_grad hregH with ⟨hhc, _⟩
  have hFc := continuous_compositionalGrad hn₀ hτ hregG
  have hHc := continuous_quadPenaltyGrad hm hβ hregH
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [gradVarF_apply]
    exact (continuous_norm.measurable.comp
      (continuous_sub.measurable.comp (hv₁.prodMk (hFc.measurable.comp hw)))).pow_const 2
  · simp_rw [gradVarH_apply]
    exact (continuous_norm.measurable.comp
      (continuous_sub.measurable.comp (hv₂.prodMk (hHc.measurable.comp hw)))).pow_const 2
  · simp_rw [valVarG1_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hu₁ i).sub ((hg₁c i).measurable.comp hw)).pow_const 2)
  · simp_rw [valVarG2_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hu₂ i).sub ((hg₂c i).measurable.comp hw)).pow_const 2)
  · simp_rw [valVarH_apply]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      ((hu k).sub ((hhc k).measurable.comp hw)).pow_const 2)

universe u v

/-- Combined one-step trajectory integrability and variance bounds from `t` to `t + 1`. -/
theorem penaltyRun_step_integrable_and_bounds {W : Type u} {Ω₀ Ξ : Type v} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀)
    (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m)
    {τ β γ₁ γ₂ θ η L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh : ℝ}
    (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hθ0 : 0 < θ) (hθ3 : θ ≤ 1 / 3)
    (hγ₁0 : 0 < γ₁) (hγ₁5 : γ₁ ≤ 1 / 5) (hγ₂0 : 0 < γ₂) (hγ₂5 : γ₂ ≤ 1 / 5)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    {init : Ω₀ → PenaltyIter W n₀ m}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    (hest₁ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₁ (g₁ i) (gradG₁ i) (gHat₁ i) (gradGHat₁ i))
    (hest₂ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₂ (g₂ i) (gradG₂ i) (gHat₂ i) (gradGHat₂ i))
    (hestH : ∀ k : Fin m,
      EstimatorVarianceBound μ σ_h σ_dh b_k (h k) (gradH k) (hHat k) (gradHHat k))
    (hmg₁ : ∀ i, Measurable (fun p : W × Ξ ↦ gHat₁ i p.1 p.2))
    (hmg₂ : ∀ i, Measurable (fun p : W × Ξ ↦ gHat₂ i p.1 p.2))
    (hmgg₁ : ∀ i, Measurable (fun p : W × Ξ ↦ gradGHat₁ i p.1 p.2))
    (hmgg₂ : ∀ i, Measurable (fun p : W × Ξ ↦ gradGHat₂ i p.1 p.2))
    (hmh : ∀ k, Measurable (fun p : W × Ξ ↦ hHat k p.1 p.2))
    (hmgh : ∀ k, Measurable (fun p : W × Ξ ↦ gradHHat k p.1 p.2))
    (hinit_u₁ : ∀ ω₀ i, (init ω₀).u₁ i ∈ Set.Icc c_g C_g)
    (hinit_u₂ : ∀ ω₀ i, (init ω₀).u₂ i ∈ Set.Icc c_g C_g)
    (hbdd_g₁ : ∀ i w ξ, gHat₁ i w ξ ∈ Set.Icc c_g C_g)
    (hbdd_g₂ : ∀ i w ξ, gHat₂ i w ξ ∈ Set.Icc c_g C_g)
    (hinit_m : MeasurablePenaltyIter init)
    {t : ℕ}
    (hi_t : IntegrablePenaltyVariances (histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) t)
      τ β g₁ g₂ gradG₁ gradG₂ h gradH
      (penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init t)) :
    let ν := stepMeasure n₀ b₀ m bc μ
    let run := penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init
    let Pt := histMeasure μ₀ ν t
    let Pt1 := histMeasure μ₀ ν (t + 1)
    let wStepSq : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t + 1) → ℝ :=
      fun p ↦ ‖(run (t + 1) p).w - (run t p.1).w‖ ^ 2
    let du1Sum : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t + 1) → ℝ :=
      fun p ↦ ∑ i ∈ p.2.1.1, ((run (t + 1) p).u₁ i - (run t p.1).u₁ i) ^ 2
    let du2Sum : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t + 1) → ℝ :=
      fun p ↦ ∑ i ∈ p.2.1.1, ((run (t + 1) p).u₂ i - (run t p.1).u₂ i) ^ 2
    let duSum : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t + 1) → ℝ :=
      fun p ↦ ∑ k ∈ p.2.2.1.1, ((run (t + 1) p).u k - (run t p.1).u k) ^ 2
    let L_f := τ / c_g
    let L_df := τ / c_g ^ 2
    let C_dg := σ_dg + L_g
    let L_F := 2 * (L_dg * L_f + L_df * L_g ^ 2)
    let C_dh := σ_dh + L_h
    let L_H := L_dh * C_h + L_h ^ 2
    IntegrablePenaltyVariances Pt1 τ β g₁ g₂ gradG₁ gradG₂ h gradH (run (t + 1)) ∧
    Integrable wStepSq Pt1 ∧
    Integrable du1Sum Pt1 ∧ Integrable du2Sum Pt1 ∧ Integrable duSum Pt1 ∧
    (∫ p, valVarG1 g₁ (run (t + 1) p) ∂Pt1 ≤
      (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ))) * (∫ ω, valVarG1 g₁ (run t ω) ∂Pt) +
        (5 * (n₀ : ℝ) * L_g ^ 2 / (γ₁ * (b₀ : ℝ))) * (∫ p, wStepSq p ∂Pt1) +
        (2 * γ₁ ^ 2 * σ_g ^ 2 * (b₀ : ℝ)) / ((n₀ : ℝ) * (b₁ : ℝ)) -
        (1 / (4 * (n₀ : ℝ))) * (∫ p, du1Sum p ∂Pt1)) ∧
    (∫ p, valVarG2 g₂ (run (t + 1) p) ∂Pt1 ≤
      (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ))) * (∫ ω, valVarG2 g₂ (run t ω) ∂Pt) +
        (5 * (n₀ : ℝ) * L_g ^ 2 / (γ₁ * (b₀ : ℝ))) * (∫ p, wStepSq p ∂Pt1) +
        (2 * γ₁ ^ 2 * σ_g ^ 2 * (b₀ : ℝ)) / ((n₀ : ℝ) * (b₂ : ℝ)) -
        (1 / (4 * (n₀ : ℝ))) * (∫ p, du2Sum p ∂Pt1)) ∧
    (∫ p, valVarH h (run (t + 1) p) ∂Pt1 ≤
      (1 - γ₂ * (bc : ℝ) / (4 * (m : ℝ))) * (∫ ω, valVarH h (run t ω) ∂Pt) +
        (5 * (m : ℝ) * L_h ^ 2 / (γ₂ * (bc : ℝ))) * (∫ p, wStepSq p ∂Pt1) +
        (2 * γ₂ ^ 2 * σ_h ^ 2 * (bc : ℝ)) / ((m : ℝ) * (b_k : ℝ)) -
        (1 / (4 * (m : ℝ))) * (∫ p, duSum p ∂Pt1)) ∧
    (∫ p, gradVarF τ g₁ g₂ gradG₁ gradG₂ (run (t + 1) p) ∂Pt1 ≤
      (1 - θ) * (∫ ω, gradVarF τ g₁ g₂ gradG₁ gradG₂ (run t ω) ∂Pt) +
        (2 * L_F ^ 2 / θ) * (∫ p, wStepSq p ∂Pt1) +
        10 * θ * L_df ^ 2 * C_dg ^ 2 *
          (∫ p, valVarG1 g₁ (run (t + 1) p) ∂Pt1 + ∫ p, valVarG2 g₂ (run (t + 1) p) ∂Pt1) +
        (6 * L_df ^ 2 * C_dg ^ 2 / (n₀ : ℝ)) * (∫ p, du1Sum p ∂Pt1 + ∫ p, du2Sum p ∂Pt1) +
        8 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / (Nat.min b₀ (Nat.min b₁ b₂) : ℝ)) ∧
    (∫ p, gradVarH β h gradH (run (t + 1) p) ∂Pt1 ≤
      (1 - θ) * (∫ ω, gradVarH β h gradH (run t ω) ∂Pt) +
        (2 * β ^ 2 * L_H ^ 2 / θ) * (∫ p, wStepSq p ∂Pt1) +
        5 * θ * β ^ 2 * C_dh ^ 2 * (∫ p, valVarH h (run (t + 1) p) ∂Pt1) +
        (3 * β ^ 2 * C_dh ^ 2 / (m : ℝ)) * (∫ p, duSum p ∂Pt1) +
        2 * θ ^ 2 * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ)) := by
  intro ν run Pt Pt1 wStepSq du1Sum du2Sum duSum L_f L_df C_dg L_F C_dh L_H
  have hn₀ : 0 < n₀ := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hb₀1) hb₀n
  have hm : 0 < m := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hbc1) hbcm
  have : IsProbabilityMeasure ν := isProbabilityMeasure_stepMeasure hb₀n hbcm μ
  have hm_run := fun k ↦
    penaltyRun_measurablePenaltyIter b₀ bc τ β γ₁ γ₂ θ η hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh hinit_m k
  have hm_t := hm_run t
  have hm_t1 := hm_run (t + 1)
  rcases measurablePenaltyIter_iff.mp hm_t with ⟨_, _, _, hu₁_t, hu₂_t, hu_t⟩
  rcases measurablePenaltyIter_iff.mp hm_t1 with ⟨_, _, _, hu₁_t1, hu₂_t1, hu_t1⟩
  rcases step_measurables hn₀ hm hτ hβ hregG hregH hm_t1 with
    ⟨hm_df1, hm_dh1, hm_vv1, hm_vv2, hm_vvh⟩
  rcases integrablePenaltyVariances_iff.mp hi_t with ⟨hi_df, hi_dh, hi_v1, hi_v2, hi_vh⟩
  have hdisp_int : Integrable (fun ω ↦
      ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2) Pt :=
    integrable_step_w_sq hn₀ hm hτ hβ hregG hregH hm_t hi_t
  have hwStep_eq : wStepSq = fun p ↦
      ‖((run t p.1).w - η • ((run t p.1).v₁ + (run t p.1).v₂)) - (run t p.1).w‖ ^ 2 := by
    ext ⟨ω, d⟩; simp [wStepSq, run, penaltyRun_succ, penaltyStep_w]
  have hi_wStep : Integrable wStepSq Pt1 := by
    dsimp only [Pt1]
    rw [hwStep_eq, histMeasure_succ]
    exact hdisp_int.comp_fst ν
  have hwStep_int : ∫ p, wStepSq p ∂Pt1 = ∫ ω,
      ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 ∂Pt := by
    have hEq : ∫ p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t + 1), wStepSq p ∂Pt1 =
        ∫ p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t × StepDraw n₀ b₀ m bc Ξ,
          ‖((run t p.1).w - η • ((run t p.1).v₁ + (run t p.1).v₂)) - (run t p.1).w‖ ^ 2
          ∂(Pt.prod ν) := by
      dsimp only [Pt1]; rw [hwStep_eq, histMeasure_succ]; rfl
    rw [hEq, integral_prod _ (hdisp_int.comp_fst ν)]
    simp [integral_const]
  have hfib := fun ω ↦ step_integrable_valVar (n₀ := n₀) (b₀ := b₀) (m := m) (bc := bc)
    (τ := τ) (β := β) (γ₁ := γ₁) (γ₂ := γ₂) (θ := θ) (η := η) hest₁ hest₂ hestH (run t ω)
  have hfibG := fun ω ↦ step_integrable_gradVar (n₀ := n₀) (b₀ := b₀) (m := m) (bc := bc)
    hb₀1 hbc1 (τ := τ) (β := β) (γ₁ := γ₁) (γ₂ := γ₂) (θ := θ) (η := η)
    hregG hregH hest₁ hest₂ hestH (run t ω)
  have hm_du1 : Measurable du1Sum := by
    have hr : du1Sum = fun p ↦ ∑ i : Fin n₀,
        if i ∈ p.2.1.1 then ((run (t + 1) p).u₁ i - (run t p.1).u₁ i) ^ 2 else 0 := by
      ext p; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    rw [hr]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ?_ ?_ measurable_const
    · exact ((MeasurableSet.of_discrete : MeasurableSet {B : BatchSubsets n₀ b₀ | i ∈ B.1}).preimage
        measurable_fst).preimage measurable_snd
    · exact ((hu₁_t1 i).sub ((hu₁_t i).comp measurable_fst)).pow_const 2
  have hm_du2 : Measurable du2Sum := by
    have hr : du2Sum = fun p ↦ ∑ i : Fin n₀,
        if i ∈ p.2.1.1 then ((run (t + 1) p).u₂ i - (run t p.1).u₂ i) ^ 2 else 0 := by
      ext p; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
    rw [hr]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ?_ ?_ measurable_const
    · exact ((MeasurableSet.of_discrete : MeasurableSet {B : BatchSubsets n₀ b₀ | i ∈ B.1}).preimage
        measurable_fst).preimage measurable_snd
    · exact ((hu₂_t1 i).sub ((hu₂_t i).comp measurable_fst)).pow_const 2
  have hm_du : Measurable duSum := by
    have hr : duSum = fun p ↦ ∑ k : Fin m,
        if k ∈ p.2.2.1.1 then ((run (t + 1) p).u k - (run t p.1).u k) ^ 2 else 0 := by
      ext p; rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl
    rw [hr]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite ?_ ?_ measurable_const
    · have hs : MeasurableSet {Bc : BatchSubsets m bc | k ∈ Bc.1} :=
        MeasurableSet.of_discrete
      exact (hs.preimage measurable_fst).preimage (measurable_snd.comp measurable_snd)
    · exact ((hu_t1 k).sub ((hu_t k).comp measurable_fst)).pow_const 2
  have hstep_vv1 := fun ω ↦ valVarG1_step_le hb₀1 hb₀n hbcm
    (τ := τ) (β := β) hγ₁0 hγ₁5 (γ₂ := γ₂) (θ := θ) (η := η)
    (gHat₂ := gHat₂) (gradGHat₂ := gradGHat₂) hHat gradHHat hregG hest₁ (run t ω)
  have hstep_vv2 := fun ω ↦ valVarG2_step_le hb₀1 hb₀n hbcm
    (τ := τ) (β := β) hγ₁0 hγ₁5 (γ₂ := γ₂) (θ := θ) (η := η)
    (gHat₁ := gHat₁) (gradGHat₁ := gradGHat₁) hHat gradHHat hregG hest₂ (run t ω)
  have hstep_vvh := fun ω ↦ valVarH_step_le hb₀n hbc1 hbcm
    (τ := τ) (β := β) hγ₂0 hγ₂5 (γ₁ := γ₁) (θ := θ) (η := η) gHat₁ gHat₂ gradGHat₁ gradGHat₂
    hregH hestH (run t ω)
  have hrun_step : ∀ (ω : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t) (d : StepDraw n₀ b₀ m bc Ξ),
      run (t + 1) (ω, d) =
        penaltyStep τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat (run t ω) d :=
    fun ω d ↦ penaltyRun_succ τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat
      init t ω d
  have h_vv1_du1 := fun ω ↦ split_step_bound_and_diff
    (integral_nonneg fun _ ↦ valVarG1_nonneg _ _)
    (integral_nonneg fun d ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_pos.mpr hn₀)
    (by simpa only [du1Sum, run, penaltyRun_succ] using hstep_vv1 ω)
  have h_vv2_du2 := fun ω ↦ split_step_bound_and_diff
    (integral_nonneg fun _ ↦ valVarG2_nonneg _ _)
    (integral_nonneg fun d ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_pos.mpr hn₀)
    (by simpa only [du2Sum, run, penaltyRun_succ] using hstep_vv2 ω)
  have h_vvh_du := fun ω ↦ split_step_bound_and_diff
    (integral_nonneg fun _ ↦ valVarH_nonneg _ _)
    (integral_nonneg fun d ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_pos.mpr hm)
    (by simpa only [duSum, run, penaltyRun_succ] using hstep_vvh ω)
  have hi_up1 : Integrable (fun ω ↦
      (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ))) * valVarG1 g₁ (run t ω) +
        (5 * (n₀ : ℝ) * L_g ^ 2 / (γ₁ * (b₀ : ℝ))) *
          ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 +
        (2 * γ₁ ^ 2 * σ_g ^ 2 * (b₀ : ℝ)) / ((n₀ : ℝ) * (b₁ : ℝ))) Pt :=
    ((hi_v1.const_mul _).add (hdisp_int.const_mul _)).add (integrable_const _)
  have hi_up2 : Integrable (fun ω ↦
      (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ))) * valVarG2 g₂ (run t ω) +
        (5 * (n₀ : ℝ) * L_g ^ 2 / (γ₁ * (b₀ : ℝ))) *
          ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 +
        (2 * γ₁ ^ 2 * σ_g ^ 2 * (b₀ : ℝ)) / ((n₀ : ℝ) * (b₂ : ℝ))) Pt :=
    ((hi_v2.const_mul _).add (hdisp_int.const_mul _)).add (integrable_const _)
  have hi_uph : Integrable (fun ω ↦
      (1 - γ₂ * (bc : ℝ) / (4 * (m : ℝ))) * valVarH h (run t ω) +
        (5 * (m : ℝ) * L_h ^ 2 / (γ₂ * (bc : ℝ))) *
          ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 +
        (2 * γ₂ ^ 2 * σ_h ^ 2 * (bc : ℝ)) / ((m : ℝ) * (b_k : ℝ))) Pt :=
    ((hi_vh.const_mul _).add (hdisp_int.const_mul _)).add (integrable_const _)
  have hm_vv1' : Measurable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t × StepDraw n₀ b₀ m bc Ξ ↦
      valVarG1 g₁ (run (t + 1) p)) := hm_vv1
  have hm_vv2' : Measurable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t × StepDraw n₀ b₀ m bc Ξ ↦
      valVarG2 g₂ (run (t + 1) p)) := hm_vv2
  have hm_vvh' : Measurable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t × StepDraw n₀ b₀ m bc Ξ ↦
      valVarH h (run (t + 1) p)) := hm_vvh
  have hm_du1' : Measurable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t × StepDraw n₀ b₀ m bc Ξ ↦
      du1Sum p) := hm_du1
  have hm_du2' : Measurable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t × StepDraw n₀ b₀ m bc Ξ ↦
      du2Sum p) := hm_du2
  have hm_du' : Measurable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t × StepDraw n₀ b₀ m bc Ξ ↦
      duSum p) := hm_du
  have hi_vv1_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
      StepDraw n₀ b₀ m bc Ξ ↦ valVarG1 g₁ (run (t + 1) p)) (Pt.prod ν) :=
    integrable_nonneg_prod_step hm_vv1' (fun _ ↦ valVarG1_nonneg _ _)
      (fun ω ↦ by simpa only [hrun_step] using (hfib ω).1) hi_up1
      (fun ω ↦ by simpa only [hrun_step] using (h_vv1_du1 ω).1)
  have hi_vv2_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
      StepDraw n₀ b₀ m bc Ξ ↦ valVarG2 g₂ (run (t + 1) p)) (Pt.prod ν) :=
    integrable_nonneg_prod_step hm_vv2' (fun _ ↦ valVarG2_nonneg _ _)
      (fun ω ↦ by simpa only [hrun_step] using (hfib ω).2.1) hi_up2
      (fun ω ↦ by simpa only [hrun_step] using (h_vv2_du2 ω).1)
  have hi_vvh_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
      StepDraw n₀ b₀ m bc Ξ ↦ valVarH h (run (t + 1) p)) (Pt.prod ν) :=
    integrable_nonneg_prod_step hm_vvh' (fun _ ↦ valVarH_nonneg _ _)
      (fun ω ↦ by simpa only [hrun_step] using (hfib ω).2.2.1) hi_uph
      (fun ω ↦ by simpa only [hrun_step] using (h_vvh_du ω).1)
  have hi_du1_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
      StepDraw n₀ b₀ m bc Ξ ↦ du1Sum p) (Pt.prod ν) :=
    integrable_nonneg_prod_step hm_du1' (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun ω ↦ by simpa only [du1Sum, hrun_step] using (hfib ω).2.2.2.1) (hi_up1.const_mul _)
      (fun ω ↦ by simpa only [du1Sum, hrun_step] using (h_vv1_du1 ω).2)
  have hi_du2_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
      StepDraw n₀ b₀ m bc Ξ ↦ du2Sum p) (Pt.prod ν) :=
    integrable_nonneg_prod_step hm_du2' (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun ω ↦ by simpa only [du2Sum, hrun_step] using (hfib ω).2.2.2.2.1) (hi_up2.const_mul _)
      (fun ω ↦ by simpa only [du2Sum, hrun_step] using (h_vv2_du2 ω).2)
  have hi_du_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
      StepDraw n₀ b₀ m bc Ξ ↦ duSum p) (Pt.prod ν) :=
    integrable_nonneg_prod_step hm_du' (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun ω ↦ by simpa only [duSum, hrun_step] using (hfib ω).2.2.2.2.2) (hi_uph.const_mul _)
      (fun ω ↦ by simpa only [duSum, hrun_step] using (h_vvh_du ω).2)
  have hi_vv1_p : Integrable (fun p ↦ valVarG1 g₁ (run (t + 1) p)) Pt1 := by
    dsimp only [Pt1]; rw [histMeasure_succ]; exact hi_vv1_prod
  have hi_vv2_p : Integrable (fun p ↦ valVarG2 g₂ (run (t + 1) p)) Pt1 := by
    dsimp only [Pt1]; rw [histMeasure_succ]; exact hi_vv2_prod
  have hi_vvh_p : Integrable (fun p ↦ valVarH h (run (t + 1) p)) Pt1 := by
    dsimp only [Pt1]; rw [histMeasure_succ]; exact hi_vvh_prod
  have hi_du1_p : Integrable du1Sum Pt1 := by
    dsimp only [Pt1]; rw [histMeasure_succ]; exact hi_du1_prod
  have hi_du2_p : Integrable du2Sum Pt1 := by
    dsimp only [Pt1]; rw [histMeasure_succ]; exact hi_du2_prod
  have hi_du_p : Integrable duSum Pt1 := by
    dsimp only [Pt1]; rw [histMeasure_succ]; exact hi_du_prod
  have hu₁_mem := penaltyRun_u1_mem_Icc (b₀ := b₀) (bc := bc) (hγ₁0.le) (by linarith) hinit_u₁
    hbdd_g₁ (τ := τ) (β := β) (γ₂ := γ₂) (θ := θ) (η := η) (gHat₂ := gHat₂)
    (gradGHat₁ := gradGHat₁) (gradGHat₂ := gradGHat₂) (hHat := hHat) (gradHHat := gradHHat)
  have hu₂_mem := penaltyRun_u2_mem_Icc (b₀ := b₀) (bc := bc) (hγ₁0.le) (by linarith) hinit_u₂
    hbdd_g₂ (τ := τ) (β := β) (γ₂ := γ₂) (θ := θ) (η := η) (gHat₁ := gHat₁)
    (gradGHat₁ := gradGHat₁) (gradGHat₂ := gradGHat₂) (hHat := hHat) (gradHHat := gradHHat)
  have hstep_df := fun ω ↦ gradVarF_step_le hb₀1 hb₀n hbcm (β := β) (γ₁ := γ₁) (γ₂ := γ₂)
    (η := η) hτ hθ0 hθ3 hHat gradHHat hregG hest₁ hest₂ (run t ω)
    (fun i ↦ (hu₁_mem t ω i).1) (fun i ↦ (hu₂_mem t ω i).1)
  have hstep_dh := fun ω ↦ gradVarH_step_le hb₀n hbc1 hbcm (τ := τ) (γ₁ := γ₁) (γ₂ := γ₂)
    (η := η) hβ hθ0 hθ3 gHat₁ gHat₂ gradGHat₁ gradGHat₂ hregH hestH (run t ω)
  have hi_du12_fib : ∀ ω, ∫ d, ((n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1,
        (((run (t + 1) (ω, d)).u₁ i - (run t ω).u₁ i) ^ 2 +
          ((run (t + 1) (ω, d)).u₂ i - (run t ω).u₂ i) ^ 2)) ∂ν =
      (n₀ : ℝ)⁻¹ * (∫ d, du1Sum (ω, d) ∂ν + ∫ d, du2Sum (ω, d) ∂ν) := fun ω ↦ by
    have hsplit : (fun d ↦ (n₀ : ℝ)⁻¹ * ∑ i ∈ d.1.1,
        (((run (t + 1) (ω, d)).u₁ i - (run t ω).u₁ i) ^ 2 +
          ((run (t + 1) (ω, d)).u₂ i - (run t ω).u₂ i) ^ 2)) =
        fun d ↦ (n₀ : ℝ)⁻¹ * (du1Sum (ω, d) + du2Sum (ω, d)) := by
      ext d; rw [Finset.sum_add_distrib]
    rw [hsplit, integral_const_mul]
    rw [integral_add
      (by simpa only [du1Sum, hrun_step] using (hfib ω).2.2.2.1)
      (by simpa only [du2Sum, hrun_step] using (hfib ω).2.2.2.2.1)]
  have hi_vv12_fib : ∀ ω, ∫ d,
      (valVarG1 g₁ (run (t + 1) (ω, d)) + valVarG2 g₂ (run (t + 1) (ω, d))) ∂ν =
      ∫ d, valVarG1 g₁ (run (t + 1) (ω, d)) ∂ν + ∫ d, valVarG2 g₂ (run (t + 1) (ω, d)) ∂ν :=
    fun ω ↦ integral_add
      (by simpa only [hrun_step] using (hfib ω).1)
      (by simpa only [hrun_step] using (hfib ω).2.1)
  have hi_upF : Integrable (fun ω ↦
      (1 - θ) * gradVarF τ g₁ g₂ gradG₁ gradG₂ (run t ω) +
        (2 * L_F ^ 2 / θ) *
          ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 +
        10 * θ * L_df ^ 2 * C_dg ^ 2 *
          (∫ d, valVarG1 g₁ (run (t + 1) (ω, d)) ∂ν + ∫ d, valVarG2 g₂ (run (t + 1) (ω, d)) ∂ν) +
        (6 * L_df ^ 2 * C_dg ^ 2 / (n₀ : ℝ)) *
          (∫ d, du1Sum (ω, d) ∂ν + ∫ d, du2Sum (ω, d) ∂ν) +
        8 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / (Nat.min b₀ (Nat.min b₁ b₂) : ℝ)) Pt :=
    ((((hi_df.const_mul _).add (hdisp_int.const_mul _)).add
      ((hi_vv1_prod.integral_prod_left.add hi_vv2_prod.integral_prod_left).const_mul _)).add
      ((hi_du1_prod.integral_prod_left.add hi_du2_prod.integral_prod_left).const_mul _)).add
      (integrable_const _)
  have hi_upH : Integrable (fun ω ↦
      (1 - θ) * gradVarH β h gradH (run t ω) +
        (2 * β ^ 2 * L_H ^ 2 / θ) *
          ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 +
        5 * θ * β ^ 2 * C_dh ^ 2 * (∫ d, valVarH h (run (t + 1) (ω, d)) ∂ν) +
        (3 * β ^ 2 * C_dh ^ 2 / (m : ℝ)) * (∫ d, duSum (ω, d) ∂ν) +
        2 * θ ^ 2 * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ)) Pt :=
    ((((hi_dh.const_mul _).add (hdisp_int.const_mul _)).add
      (hi_vvh_prod.integral_prod_left.const_mul _)).add
      (hi_du_prod.integral_prod_left.const_mul _)).add (integrable_const _)
  have hptF : ∀ ω, ∫ d, gradVarF τ g₁ g₂ gradG₁ gradG₂ (run (t + 1) (ω, d)) ∂ν ≤
      (1 - θ) * gradVarF τ g₁ g₂ gradG₁ gradG₂ (run t ω) +
        (2 * L_F ^ 2 / θ) *
          ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 +
        10 * θ * L_df ^ 2 * C_dg ^ 2 *
          (∫ d, valVarG1 g₁ (run (t + 1) (ω, d)) ∂ν + ∫ d, valVarG2 g₂ (run (t + 1) (ω, d)) ∂ν) +
        (6 * L_df ^ 2 * C_dg ^ 2 / (n₀ : ℝ)) *
          (∫ d, du1Sum (ω, d) ∂ν + ∫ d, du2Sum (ω, d) ∂ν) +
        8 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) := fun ω ↦ by
    have hs := hstep_df ω
    dsimp only at hs
    have hvv := hi_vv12_fib ω
    have hdu := hi_du12_fib ω
    dsimp only [ν] at hvv hdu
    simp_rw [hrun_step] at hvv hdu ⊢
    rw [hvv, hdu] at hs
    linarith [show 6 * L_df ^ 2 * C_dg ^ 2 * ((n₀ : ℝ)⁻¹ *
        (∫ d, du1Sum (ω, d) ∂stepMeasure n₀ b₀ m bc μ +
          ∫ d, du2Sum (ω, d) ∂stepMeasure n₀ b₀ m bc μ)) =
      (6 * L_df ^ 2 * C_dg ^ 2 / (n₀ : ℝ)) *
        (∫ d, du1Sum (ω, d) ∂stepMeasure n₀ b₀ m bc μ +
          ∫ d, du2Sum (ω, d) ∂stepMeasure n₀ b₀ m bc μ) by ring]
  have hptH : ∀ ω, ∫ d, gradVarH β h gradH (run (t + 1) (ω, d)) ∂ν ≤
      (1 - θ) * gradVarH β h gradH (run t ω) +
        (2 * β ^ 2 * L_H ^ 2 / θ) *
          ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 +
        5 * θ * β ^ 2 * C_dh ^ 2 * (∫ d, valVarH h (run (t + 1) (ω, d)) ∂ν) +
        (3 * β ^ 2 * C_dh ^ 2 / (m : ℝ)) * (∫ d, duSum (ω, d) ∂ν) +
        2 * θ ^ 2 * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ) := fun ω ↦ by
    simpa [duSum, hrun_step] using hstep_dh ω
  have hm_df1' : Measurable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t × StepDraw n₀ b₀ m bc Ξ ↦
      gradVarF τ g₁ g₂ gradG₁ gradG₂ (run (t + 1) p)) := hm_df1
  have hm_dh1' : Measurable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t × StepDraw n₀ b₀ m bc Ξ ↦
      gradVarH β h gradH (run (t + 1) p)) := hm_dh1
  have hi_df_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
      StepDraw n₀ b₀ m bc Ξ ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (run (t + 1) p)) (Pt.prod ν) :=
    integrable_nonneg_prod_step hm_df1' (fun _ ↦ gradVarF_nonneg _ _ _ _ _ _)
      (fun ω ↦ by simpa only [hrun_step] using (hfibG ω).1) hi_upF hptF
  have hi_dh_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
      StepDraw n₀ b₀ m bc Ξ ↦ gradVarH β h gradH (run (t + 1) p)) (Pt.prod ν) :=
    integrable_nonneg_prod_step hm_dh1' (fun _ ↦ gradVarH_nonneg _ _ _ _)
      (fun ω ↦ by simpa only [hrun_step] using (hfibG ω).2) hi_upH hptH
  have hi_df_p : Integrable (fun p ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (run (t + 1) p)) Pt1 := by
    dsimp only [Pt1]; rw [histMeasure_succ]; exact hi_df_prod
  have hi_dh_p : Integrable (fun p ↦ gradVarH β h gradH (run (t + 1) p)) Pt1 := by
    dsimp only [Pt1]; rw [histMeasure_succ]; exact hi_dh_prod
  have hint_add5 : ∀ {f₁ f₂ f₃ f₄ f₅ : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t → ℝ},
      Integrable f₁ Pt → Integrable f₂ Pt → Integrable f₃ Pt → Integrable f₄ Pt →
      Integrable f₅ Pt →
      ∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω) ∂Pt =
        ∫ ω, f₁ ω ∂Pt + ∫ ω, f₂ ω ∂Pt + ∫ ω, f₃ ω ∂Pt + ∫ ω, f₄ ω ∂Pt +
          ∫ ω, f₅ ω ∂Pt := fun {f₁ f₂ f₃ f₄ f₅} h₁ h₂ h₃ h₄ h₅ ↦ by
    have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) Pt := h₁.add h₂
    have h123 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) Pt := h12.add h₃
    have h1234 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω) Pt := h123.add h₄
    rw [integral_add h1234 h₅, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]
  refine ⟨integrablePenaltyVariances_iff.mpr ⟨hi_df_p, hi_dh_p, hi_vv1_p, hi_vv2_p, hi_vvh_p⟩,
    hi_wStep, hi_du1_p, hi_du2_p, hi_du_p, ?_, ?_, ?_, ?_, ?_⟩
  · have hm := integral_mono hi_vv1_prod.integral_prod_left
      (hi_up1.sub (hi_du1_prod.integral_prod_left.const_mul (1 / (4 * (n₀ : ℝ)))))
      (fun ω ↦ by simpa only [Pi.sub_apply, du1Sum, hrun_step] using hstep_vv1 ω)
    dsimp only [Pi.sub_apply] at hm
    rw [← integral_prod _ hi_vv1_prod,
      integral_sub hi_up1 (hi_du1_prod.integral_prod_left.const_mul _),
      integral_add3 (hi_v1.const_mul _) (hdisp_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      ← integral_prod _ hi_du1_prod, ← hwStep_int] at hm
    dsimp only [Pt] at hm
    rw [← histMeasure_succ] at hm
    exact hm
  · have hm := integral_mono hi_vv2_prod.integral_prod_left
      (hi_up2.sub (hi_du2_prod.integral_prod_left.const_mul (1 / (4 * (n₀ : ℝ)))))
      (fun ω ↦ by simpa only [Pi.sub_apply, du2Sum, hrun_step] using hstep_vv2 ω)
    dsimp only [Pi.sub_apply] at hm
    rw [← integral_prod _ hi_vv2_prod,
      integral_sub hi_up2 (hi_du2_prod.integral_prod_left.const_mul _),
      integral_add3 (hi_v2.const_mul _) (hdisp_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      ← integral_prod _ hi_du2_prod, ← hwStep_int] at hm
    dsimp only [Pt] at hm
    rw [← histMeasure_succ] at hm
    exact hm
  · have hm := integral_mono hi_vvh_prod.integral_prod_left
      (hi_uph.sub (hi_du_prod.integral_prod_left.const_mul (1 / (4 * (m : ℝ)))))
      (fun ω ↦ by simpa only [Pi.sub_apply, duSum, hrun_step] using hstep_vvh ω)
    dsimp only [Pi.sub_apply] at hm
    rw [← integral_prod _ hi_vvh_prod,
      integral_sub hi_uph (hi_du_prod.integral_prod_left.const_mul _),
      integral_add3 (hi_vh.const_mul _) (hdisp_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      ← integral_prod _ hi_du_prod, ← hwStep_int] at hm
    dsimp only [Pt] at hm
    rw [← histMeasure_succ] at hm
    exact hm
  · have hm := integral_mono hi_df_prod.integral_prod_left hi_upF hptF
    have hi3F : Integrable (fun ω ↦ 10 * θ * L_df ^ 2 * C_dg ^ 2 *
        (∫ d, valVarG1 g₁ (run (t + 1) (ω, d)) ∂ν +
          ∫ d, valVarG2 g₂ (run (t + 1) (ω, d)) ∂ν)) Pt :=
      (hi_vv1_prod.integral_prod_left.add hi_vv2_prod.integral_prod_left).const_mul _
    have hi4F : Integrable (fun ω ↦ (6 * L_df ^ 2 * C_dg ^ 2 / (n₀ : ℝ)) *
        (∫ d, du1Sum (ω, d) ∂ν + ∫ d, du2Sum (ω, d) ∂ν)) Pt :=
      (hi_du1_prod.integral_prod_left.add hi_du2_prod.integral_prod_left).const_mul _
    rw [← integral_prod _ hi_df_prod,
      hint_add5 (hi_df.const_mul _) (hdisp_int.const_mul _) hi3F hi4F (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add hi_vv1_prod.integral_prod_left hi_vv2_prod.integral_prod_left,
      integral_const_mul,
      integral_add hi_du1_prod.integral_prod_left hi_du2_prod.integral_prod_left,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      ← integral_prod _ hi_vv1_prod, ← integral_prod _ hi_vv2_prod,
      ← integral_prod _ hi_du1_prod, ← integral_prod _ hi_du2_prod, ← hwStep_int] at hm
    dsimp only [Pt] at hm
    rw [← histMeasure_succ] at hm
    exact hm
  · have hm := integral_mono hi_dh_prod.integral_prod_left hi_upH hptH
    rw [← integral_prod _ hi_dh_prod,
      hint_add5 (hi_dh.const_mul _) (hdisp_int.const_mul _)
        (hi_vvh_prod.integral_prod_left.const_mul _)
        (hi_du_prod.integral_prod_left.const_mul _)
        (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      ← integral_prod _ hi_vvh_prod, ← integral_prod _ hi_du_prod, ← hwStep_int] at hm
    dsimp only [Pt] at hm
    rw [← histMeasure_succ] at hm
    exact hm

/-- All five variance functionals remain integrable on `histMeasure μ₀ (stepMeasure ...) t` for
every horizon `t : ℕ`. -/
theorem penaltyRun_integrablePenaltyVariances {W : Type u} {Ω₀ Ξ : Type v} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀)
    (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m)
    {τ β γ₁ γ₂ θ η L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh : ℝ}
    (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hθ0 : 0 < θ) (hθ3 : θ ≤ 1 / 3)
    (hγ₁0 : 0 < γ₁) (hγ₁5 : γ₁ ≤ 1 / 5) (hγ₂0 : 0 < γ₂) (hγ₂5 : γ₂ ≤ 1 / 5)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {gHat₁ gHat₂ : Fin n₀ → W → Ξ → ℝ} {gradGHat₁ gradGHat₂ : Fin n₀ → W → Ξ → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    {hHat : Fin m → W → Ξ → ℝ} {gradHHat : Fin m → W → Ξ → W}
    {init : Ω₀ → PenaltyIter W n₀ m}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    (hest₁ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₁ (g₁ i) (gradG₁ i) (gHat₁ i) (gradGHat₁ i))
    (hest₂ : ∀ i : Fin n₀,
      EstimatorVarianceBound μ σ_g σ_dg b₂ (g₂ i) (gradG₂ i) (gHat₂ i) (gradGHat₂ i))
    (hestH : ∀ k : Fin m,
      EstimatorVarianceBound μ σ_h σ_dh b_k (h k) (gradH k) (hHat k) (gradHHat k))
    (hmg₁ : ∀ i, Measurable (fun p : W × Ξ ↦ gHat₁ i p.1 p.2))
    (hmg₂ : ∀ i, Measurable (fun p : W × Ξ ↦ gHat₂ i p.1 p.2))
    (hmgg₁ : ∀ i, Measurable (fun p : W × Ξ ↦ gradGHat₁ i p.1 p.2))
    (hmgg₂ : ∀ i, Measurable (fun p : W × Ξ ↦ gradGHat₂ i p.1 p.2))
    (hmh : ∀ k, Measurable (fun p : W × Ξ ↦ hHat k p.1 p.2))
    (hmgh : ∀ k, Measurable (fun p : W × Ξ ↦ gradHHat k p.1 p.2))
    (hinit_u₁ : ∀ ω₀ i, (init ω₀).u₁ i ∈ Set.Icc c_g C_g)
    (hinit_u₂ : ∀ ω₀ i, (init ω₀).u₂ i ∈ Set.Icc c_g C_g)
    (hbdd_g₁ : ∀ i w ξ, gHat₁ i w ξ ∈ Set.Icc c_g C_g)
    (hbdd_g₂ : ∀ i w ξ, gHat₂ i w ξ ∈ Set.Icc c_g C_g)
    (hinit_m : MeasurablePenaltyIter init)
    (hinit_int : IntegrablePenaltyVariances μ₀ τ β g₁ g₂ gradG₁ gradG₂ h gradH init) :
    ∀ t : ℕ, IntegrablePenaltyVariances (histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) t)
      τ β g₁ g₂ gradG₁ gradG₂ h gradH
      (penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init t)
  | 0 => by
      have h0 : penaltyRun (b₀ := b₀) (bc := bc)
          τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init 0 =
          init := funext fun ω₀ ↦
        penaltyRun_zero τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init ω₀
      rw [histMeasure_zero, h0]
      exact hinit_int
  | t + 1 =>
      (penaltyRun_step_integrable_and_bounds hb₀1 hb₀n hbc1 hbcm hτ hβ hθ0 hθ3 hγ₁0 hγ₁5 hγ₂0
        hγ₂5 hregG hregH hest₁ hest₂ hestH hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh hinit_u₁ hinit_u₂
        hbdd_g₁ hbdd_g₂ hinit_m
        (penaltyRun_integrablePenaltyVariances hb₀1 hb₀n hbc1 hbcm hτ hβ hθ0 hθ3 hγ₁0 hγ₁5 hγ₂0
          hγ₂5 hregG hregH hest₁ hest₂ hestH hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh hinit_u₁ hinit_u₂
          hbdd_g₁ hbdd_g₂ hinit_m hinit_int t)).1

end TrajectoryRecursions

end Papers.arxiv_2410_03955
