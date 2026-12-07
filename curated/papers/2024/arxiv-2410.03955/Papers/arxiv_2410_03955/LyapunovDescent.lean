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

public import Papers.arxiv_2410_03955.TrajectoryVariance

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lyapunov Potential, One-Step Descent, and Telescoping Gradient-Tracking Bounds

This module establishes the penalized-objective continuity and lower bound, probabilistic
Jensen/Cauchy--Schwarz and prefix-projection expectation helpers, the one-step descent inequality,
and the exact finite-horizon Lyapunov telescoping bound for `penaltyRun` from `arXiv:2410.03955v1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03955.cauchy_schwarz_prob_sq`,
  `Papers.arxiv_2410_03955.continuous_penalizedObjective`,
  `Papers.arxiv_2410_03955.penalizedObjective_lower_bound`,
  `Papers.arxiv_2410_03955.integrable_penalizedObjective`,
  `Papers.arxiv_2410_03955.integral_uniformFin_histPrefix`: probability-space expectation and
  objective regularity bounds.
* `Papers.arxiv_2410_03955.lyapunovValue`,
  `Papers.arxiv_2410_03955.lyapunovValue_ge`,
  `Papers.arxiv_2410_03955.lyapunovValue_step_le`,
  `Papers.arxiv_2410_03955.penaltyRun_avg_grad_step_le`: exact Lyapunov potential and
  finite-horizon telescoping inequality for $\eta^{-2}\|w^{t+1} - w^t\|^2 +
  \|\nabla \Phi(w^t) - v^t\|^2$.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Proof of Theorem 1 (`\label{proof_thm}`, lines 2096--2194): `lyapunovValue`,
    `lyapunovValue_step_le`, `penaltyRun_avg_grad_step_le`.

## Formalization notes

* Avoids the unsubstantiated cross-term orthogonality identity at line 2137 by canceling
  `4 * η * (gradVarF + gradVarH)` directly against `(4 * η / θ) * (1 - θ) * (gradVarF + gradVarH)`
  and uses the repaired Lemma 5 tracking coefficients (`10`, `6`, `8`, `L_df = τ / c_g ^ 2`).
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

/-! ### 1. Expectation, Objective Continuity, and Prefix-Projection Helpers -/

section ObjectiveAndProbabilityHelpers

/-- Second-moment Jensen / Cauchy--Schwarz bound `(∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P` on any
probability space. -/
theorem cauchy_schwarz_prob_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  let m : ℝ := ∫ ω, f ω ∂P
  have h12 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) P := hf2.sub (hf.const_mul (2 * m))
  have hnn : 0 ≤ ∫ ω, (f ω ^ 2 - 2 * m * f ω + m ^ 2) ∂P :=
    integral_nonneg fun ω ↦ by
      have : f ω ^ 2 - 2 * m * f ω + m ^ 2 = (f ω - m) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
  have hint_eq : ∫ ω, (f ω ^ 2 - 2 * m * f ω + m ^ 2) ∂P =
      (∫ ω, f ω ^ 2 ∂P) - 2 * m * (∫ ω, f ω ∂P) + m ^ 2 := by
    rw [integral_add h12 (integrable_const (m ^ 2)), integral_sub hf2 (hf.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hint_eq] at hnn
  have hm_eq : ∫ ω, f ω ∂P = m := rfl
  rw [hm_eq] at hnn
  linarith

/-- Continuity of `penalizedObjective` under `ScoreSmoothBounded` and
`ConstraintSmoothBounded`. -/
theorem continuous_penalizedObjective {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n₀ m : ℕ} {τ β L_g L_dg c_g C_g L_h L_dh C_h : ℝ}
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH) :
    Continuous (penalizedObjective τ β g₁ g₂ h) := by
  rcases (scoreSmoothBounded_def _ _ _ _ _ _ _ _).mp hregG with
    ⟨_, hc_g, _, _, _, _, _, hbdd₁, hbdd₂⟩
  rcases continuous_score_grad hregG with ⟨hg₁c, hg₂c, _, _⟩
  rcases continuous_constraint_grad hregH with ⟨hhc, _⟩
  have hcomp_cont : Continuous (compositionalObj τ g₁ g₂) := by
    have heq : compositionalObj τ g₁ g₂ = fun w ↦
        (n₀ : ℝ)⁻¹ * ∑ i : Fin n₀, (τ * Real.log (g₁ i w) + τ * Real.log (g₂ i w)) := by
      ext w; exact compositionalObj_apply τ g₁ g₂ w
    rw [heq]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
    exact (continuous_const.mul
        (Continuous.log (hg₁c i) fun w ↦ (hc_g.trans_le (hbdd₁ i w).1).ne')).add
      (continuous_const.mul
        (Continuous.log (hg₂c i) fun w ↦ (hc_g.trans_le (hbdd₂ i w).1).ne'))
  have hpen_cont : Continuous (quadPenaltyTerm β h) := by
    have heq : quadPenaltyTerm β h = fun w ↦
        (m : ℝ)⁻¹ * ∑ k : Fin m, (β / 2) * max (h k w) 0 ^ 2 := by
      ext w; exact quadPenaltyTerm_apply β h w
    rw [heq]
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
    exact continuous_const.mul (((hhc k).max continuous_const).pow 2)
  have heq_phi : penalizedObjective τ β g₁ g₂ h =
      fun w ↦ compositionalObj τ g₁ g₂ w + quadPenaltyTerm β h w := by
    ext w; exact penalizedObjective_apply τ β g₁ g₂ h w
  rw [heq_phi]
  exact hcomp_cont.add hpen_cont

/-- Uniform lower bound `-C_F ≤ penalizedObjective τ β g₁ g₂ h w` where
`C_F = max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|)`. -/
theorem penalizedObjective_lower_bound {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n₀ m : ℕ} (hn₀ : 0 < n₀) {τ β L_g L_dg c_g C_g : ℝ} (hτ : 0 ≤ τ) (hβ : 0 ≤ β)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W} (h : Fin m → W → ℝ)
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂) (w : W) :
    -max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) ≤
      penalizedObjective τ β g₁ g₂ h w := by
  have hf := (abs_le.mp (compositionalObj_abs_and_grad_le hn₀ hτ hregG w).1).1
  have hh := quadPenaltyTerm_nonneg hβ h w
  rw [penalizedObjective_apply]
  linarith

/-- Integrability of `fun ω ↦ penalizedObjective τ β g₁ g₂ h (st ω).w` on any finite measure
space under `MeasurablePenaltyIter st`. -/
theorem integrable_penalizedObjective {W Ω : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {n₀ m : ℕ} (hn₀ : 0 < n₀) (hm : 0 < m)
    {τ β L_g L_dg c_g C_g L_h L_dh C_h : ℝ} (hτ : 0 ≤ τ) (hβ : 0 ≤ β)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    {st : Ω → PenaltyIter W n₀ m} (hm_st : MeasurablePenaltyIter st) :
    Integrable (fun ω ↦ penalizedObjective τ β g₁ g₂ h (st ω).w) P := by
  rcases measurablePenaltyIter_iff.mp hm_st with ⟨hw, _, _, _, _, _⟩
  have hmeas : Measurable (fun ω ↦ penalizedObjective τ β g₁ g₂ h (st ω).w) :=
    (continuous_penalizedObjective hregG hregH).measurable.comp hw
  let B : ℝ := max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) + (β / 2) * C_h ^ 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable B (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hf : |compositionalObj τ g₁ g₂ (st ω).w| ≤
      max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) :=
    (compositionalObj_abs_and_grad_le hn₀ hτ hregG (st ω).w).1
  have hh0 : 0 ≤ quadPenaltyTerm β h (st ω).w := quadPenaltyTerm_nonneg hβ h (st ω).w
  have hh1 : quadPenaltyTerm β h (st ω).w ≤ (β / 2) * C_h ^ 2 :=
    quadPenaltyTerm_le hm hβ hregH (st ω).w
  rw [penalizedObjective_apply, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add hf (by rw [abs_of_nonneg hh0]; exact hh1))

universe v

/-- Uniform-iteration expectation identity lifting time-indexed prefix projections on
`Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T` to the time-averaged slice expectations on
`histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) (t.1 + 1)`. -/
theorem integral_uniformFin_histPrefix {Ω₀ Ξ : Type v}
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc T : ℕ} (hb₀n : b₀ ≤ n₀) (hbcm : bc ≤ m)
    (φ : ∀ t : Fin T, Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t.1 + 1) → ℝ)
    (hmφ : ∀ t : Fin T, Measurable (φ t))
    (hiφ : ∀ t : Fin T,
      Integrable (φ t) (histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) (t.1 + 1))) :
    ∫ q : Fin T × Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T,
        φ q.1 (histPrefix (Nat.succ_le_of_lt q.1.2) q.2)
        ∂((Measure.uniformOfFinset (Finset.univ : Finset (Fin T))).prod
          (histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) T)) =
      (T : ℝ)⁻¹ * ∑ t : Fin T,
        ∫ p, φ t p ∂(histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) (t.1 + 1)) := by
  let ν := stepMeasure n₀ b₀ m bc μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_stepMeasure hb₀n hbcm μ
  have hcomp : ∀ t : Fin T,
      ∫ ω : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T,
          φ t (histPrefix (Nat.succ_le_of_lt t.2) ω) ∂(histMeasure μ₀ ν T) =
        ∫ p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) (t.1 + 1),
          φ t p ∂(histMeasure μ₀ ν (t.1 + 1)) := fun t ↦ by
    have hmp := measurePreserving_histPrefix μ₀ ν (Nat.succ_le_of_lt t.2)
    have him := (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact (hmφ t).aestronglyMeasurable) :
        ∫ p, φ t p ∂(Measure.map (histPrefix (Nat.succ_le_of_lt t.2)) (histMeasure μ₀ ν T)) =
          ∫ ω, φ t (histPrefix (Nat.succ_le_of_lt t.2) ω) ∂(histMeasure μ₀ ν T))
    rw [hmp.map_eq] at him
    exact him.symm
  have hint_t : ∀ t : Fin T, Integrable
      (fun ω : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) T ↦
        φ t (histPrefix (Nat.succ_le_of_lt t.2) ω)) (histMeasure μ₀ ν T) := fun t ↦
    (measurePreserving_histPrefix μ₀ ν (Nat.succ_le_of_lt t.2)).integrable_comp_of_integrable
      (hiφ t)
  rw [integral_uniformOfFinset_univ_prod hint_t, Fintype.card_fin, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ hcomp t

end ObjectiveAndProbabilityHelpers

/-! ### 2. One-Step Descent, Lyapunov Potential, and Telescoping Bound -/

section LyapunovAndDescent

private lemma oneStep_descent_ineq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L_β η : ℝ} (hη : 0 < η) {Φ : W → ℝ} {gΦ : W → W}
    (hsm : TauCeti.HasLipschitzGrad L_β Φ gΦ)
    (w v₁ v₂ gF gH : W) (hg : gΦ w = gF + gH) :
    let wNext := w - η • (v₁ + v₂)
    Φ wNext + η * ‖gΦ w - (v₁ + v₂)‖ ^ 2 ≤
      Φ w - (1 / (4 * η) - L_β / 2) * ‖wNext - w‖ ^ 2 +
        4 * η * (‖v₁ - gF‖ ^ 2 + ‖v₂ - gH‖ ^ 2) := by
  intro wNext
  have hL := hsm.apply_le_add_inner_add_div_norm_sq w wNext
  have hdisp : wNext - w = -η • (v₁ + v₂) := by
    dsimp only [wNext]; rw [sub_sub_cancel_left, neg_smul]
  have hdisp_norm : ‖wNext - w‖ ^ 2 = η ^ 2 * ‖v₁ + v₂‖ ^ 2 := by
    rw [hdisp, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hη, mul_pow]
  have hinner_v : ⟪v₁ + v₂, wNext - w⟫_ℝ ≤ -(1 / (2 * η)) * ‖wNext - w‖ ^ 2 := by
    conv_lhs => rw [hdisp]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hdisp_norm]
    have hrew : -η * ‖v₁ + v₂‖ ^ 2 = -(1 / η) * (η ^ 2 * ‖v₁ + v₂‖ ^ 2) := by field_simp
    rw [hrew]
    have hnn : 0 ≤ η ^ 2 * ‖v₁ + v₂‖ ^ 2 := by positivity
    have hle : 1 / (2 * η) ≤ 1 / η := div_le_div_of_nonneg_left zero_le_one hη (by linarith)
    nlinarith
  have hyoung : ⟪gΦ w - (v₁ + v₂), wNext - w⟫_ℝ ≤
      η * ‖gΦ w - (v₁ + v₂)‖ ^ 2 + (1 / (4 * η)) * ‖wNext - w‖ ^ 2 := by
    have h0 : 0 ≤ ‖Real.sqrt η • (gΦ w - (v₁ + v₂)) -
        (2 * Real.sqrt η)⁻¹ • (wNext - w)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr hη),
      abs_of_pos (inv_pos.mpr (mul_pos zero_lt_two (Real.sqrt_pos.mpr hη))),
      mul_pow, mul_pow, inv_pow, mul_pow, Real.sq_sqrt hη.le,
      real_inner_smul_left, real_inner_smul_right] at h0
    have hsq2 : (2 : ℝ) ^ 2 * η = 4 * η := by ring
    have hne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hmul : 2 * Real.sqrt η * (2 * Real.sqrt η)⁻¹ = 1 := by field_simp
    have hmul' : 2 * √η * (2 * √η)⁻¹ * ⟪gΦ w - (v₁ + v₂), wNext - w⟫_ℝ =
        ⟪gΦ w - (v₁ + v₂), wNext - w⟫_ℝ := by
      rw [hmul, one_mul]
    rw [hsq2, ← mul_assoc, ← mul_assoc, hmul', ← one_div] at h0
    linarith
  have hsplit : ⟪gΦ w, wNext - w⟫_ℝ = ⟪v₁ + v₂, wNext - w⟫_ℝ + ⟪gΦ w - (v₁ + v₂), wNext - w⟫_ℝ := by
    rw [← inner_add_left, add_sub_cancel]
  have herr : ‖gΦ w - (v₁ + v₂)‖ ^ 2 ≤ 2 * (‖v₁ - gF‖ ^ 2 + ‖v₂ - gH‖ ^ 2) := by
    have heq : gΦ w - (v₁ + v₂) = (gF - v₁) + (gH - v₂) := by rw [hg]; abel
    rw [heq, norm_sub_rev v₁ gF, norm_sub_rev v₂ gH]
    linarith [norm_add_sq_le_two (gF - v₁) (gH - v₂)]
  have hstep1 : Φ wNext ≤ Φ w + (-(1 / (2 * η)) + 1 / (4 * η) + L_β / 2) * ‖wNext - w‖ ^ 2 +
      η * ‖gΦ w - (v₁ + v₂)‖ ^ 2 := by
    have hcoeff : (-(1 / (2 * η)) + 1 / (4 * η) + L_β / 2) * ‖wNext - w‖ ^ 2 =
        -(1 / (2 * η)) * ‖wNext - w‖ ^ 2 + (1 / (4 * η)) * ‖wNext - w‖ ^ 2 +
          (L_β / 2) * ‖wNext - w‖ ^ 2 := by ring
    linarith
  have hcoeff2 : -(1 / (2 * η)) + 1 / (4 * η) + L_β / 2 = -(1 / (4 * η) - L_β / 2) := by
    field_simp; ring
  have hstep2 : η * ‖gΦ w - (v₁ + v₂)‖ ^ 2 ≤
      -(η * ‖gΦ w - (v₁ + v₂)‖ ^ 2) + 4 * η * (‖v₁ - gF‖ ^ 2 + ‖v₂ - gH‖ ^ 2) := by
    have hm := (mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ 2 * η)).trans_eq
      (by ring : (2 * η) * (2 * (‖v₁ - gF‖ ^ 2 + ‖v₂ - gH‖ ^ 2)) =
        4 * η * (‖v₁ - gF‖ ^ 2 + ‖v₂ - gH‖ ^ 2))
    have h2 : (2 * η) * ‖gΦ w - (v₁ + v₂)‖ ^ 2 =
        η * ‖gΦ w - (v₁ + v₂)‖ ^ 2 + η * ‖gΦ w - (v₁ + v₂)‖ ^ 2 := by ring
    linarith
  rw [hcoeff2] at hstep1
  linarith

private lemma lyapunov_combine_F
    {n₀ b₀ b₁ b₂ γ₁ θ L_g σ_g σ_dg L_F L_f L_df C_dg : ℝ}
    {E_df0 E_df1 E_v1_0 E_v1_1 E_v2_0 E_v2_1 E_w E_du1 E_du2 : ℝ}
    (hn₀ : 0 < n₀) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hγ₁ : 0 < γ₁) (hθ : 0 < θ)
    (hdu_g_nn : 0 ≤ E_du1 + E_du2) (hγ₁_θ : γ₁ ≤ 5 * n₀ * θ / (3 * b₀))
    (hm₁₂ : 1 / b₁ + 1 / b₂ ≤ 2 / min b₁ b₂)
    (hb_df : E_df1 ≤ (1 - θ) * E_df0 + (2 * L_F ^ 2 / θ) * E_w +
      10 * θ * L_df ^ 2 * C_dg ^ 2 * (E_v1_1 + E_v2_1) +
      (6 * L_df ^ 2 * C_dg ^ 2 / n₀) * (E_du1 + E_du2) +
      8 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / min b₀ (min b₁ b₂))
    (hb_v1 : E_v1_1 ≤ (1 - γ₁ * b₀ / (4 * n₀)) * E_v1_0 +
      (5 * n₀ * L_g ^ 2 / (γ₁ * b₀)) * E_w +
      (2 * γ₁ ^ 2 * σ_g ^ 2 * b₀) / (n₀ * b₁) - (1 / (4 * n₀)) * E_du1)
    (hb_v2 : E_v2_1 ≤ (1 - γ₁ * b₀ / (4 * n₀)) * E_v2_0 +
      (5 * n₀ * L_g ^ 2 / (γ₁ * b₀)) * E_w +
      (2 * γ₁ ^ 2 * σ_g ^ 2 * b₀) / (n₀ * b₂) - (1 / (4 * n₀)) * E_du2) :
    let K₁ : ℝ := 40 * θ * L_df ^ 2 * C_dg ^ 2 * n₀ / (γ₁ * b₀)
    E_df1 + K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_1 + E_v2_1) ≤
      (1 - θ) * E_df0 + K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_0 + E_v2_0) +
        (2 * L_F ^ 2 / θ +
          400 * θ * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2)) * E_w +
        8 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / min b₀ (min b₁ b₂) +
        160 * θ * γ₁ * σ_g ^ 2 * L_df ^ 2 * C_dg ^ 2 / min b₁ b₂ := by
  intro K₁
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₁_alpha : K₁ * (γ₁ * b₀ / (4 * n₀)) = 10 * θ * L_df ^ 2 * C_dg ^ 2 := by
    dsimp only [K₁]; field_simp; ring
  have hdu_cancel : (6 * L_df ^ 2 * C_dg ^ 2 / n₀ - K₁ / (4 * n₀)) * (E_du1 + E_du2) ≤ 0 := by
    have hcoeff : 6 * L_df ^ 2 * C_dg ^ 2 / n₀ ≤ K₁ / (4 * n₀) := by
      dsimp only [K₁]
      rw [div_div, div_le_div_iff₀ hn₀ (by positivity)]
      have hmul : 6 * (γ₁ * b₀) ≤ 10 * n₀ * θ := by
        have h := mul_le_mul_of_nonneg_right hγ₁_θ (by positivity : 0 ≤ 3 * b₀)
        have h' : 5 * n₀ * θ / (3 * b₀) * (3 * b₀) = 5 * n₀ * θ := div_mul_cancel₀ _ (by positivity)
        linarith
      have hsub : 0 ≤ (L_df ^ 2 * C_dg ^ 2 * n₀) * (10 * n₀ * θ - 6 * (γ₁ * b₀)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hdu_g_nn
  have hnoise : K₁ * ((2 * γ₁ ^ 2 * σ_g ^ 2 * b₀) / (n₀ * b₁) +
      (2 * γ₁ ^ 2 * σ_g ^ 2 * b₀) / (n₀ * b₂)) ≤
      160 * θ * γ₁ * σ_g ^ 2 * L_df ^ 2 * C_dg ^ 2 / min b₁ b₂ := by
    have hsum_eq : (2 * γ₁ ^ 2 * σ_g ^ 2 * b₀) / (n₀ * b₁) +
        (2 * γ₁ ^ 2 * σ_g ^ 2 * b₀) / (n₀ * b₂) =
        (2 * γ₁ ^ 2 * σ_g ^ 2 * b₀ / n₀) * (1 / b₁ + 1 / b₂) := by ring
    rw [hsum_eq]
    have hle := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm₁₂ (by positivity : 0 ≤ 2 * γ₁ ^ 2 * σ_g ^ 2 * b₀ / n₀))
      hK₁_nn
    have hrew : K₁ * ((2 * γ₁ ^ 2 * σ_g ^ 2 * b₀ / n₀) * (2 / min b₁ b₂)) =
        160 * θ * γ₁ * σ_g ^ 2 * L_df ^ 2 * C_dg ^ 2 / min b₁ b₂ := by
      dsimp only [K₁]; field_simp; ring
    exact hle.trans_eq hrew
  have hK₁_w : K₁ * (5 * n₀ * L_g ^ 2 / (γ₁ * b₀) + 5 * n₀ * L_g ^ 2 / (γ₁ * b₀)) * E_w =
      (400 * θ * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2)) * E_w := by
    dsimp only [K₁]; field_simp; ring
  have hv12 := mul_le_mul_of_nonneg_left (add_le_add hb_v1 hb_v2) hK₁_nn
  have hcomb := add_le_add hb_df hv12
  have hlhs_eq : E_df1 + K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_1 + E_v2_1) =
      E_df1 + K₁ * (E_v1_1 + E_v2_1) - K₁ * (γ₁ * b₀ / (4 * n₀)) * (E_v1_1 + E_v2_1) := by ring
  have hlhs_eq2 : K₁ * (γ₁ * b₀ / (4 * n₀)) * (E_v1_1 + E_v2_1) =
      10 * θ * L_df ^ 2 * C_dg ^ 2 * (E_v1_1 + E_v2_1) := by rw [hK₁_alpha]
  have hrhs_expand :
      (1 - θ) * E_df0 + (2 * L_F ^ 2 / θ) * E_w +
          10 * θ * L_df ^ 2 * C_dg ^ 2 * (E_v1_1 + E_v2_1) +
          (6 * L_df ^ 2 * C_dg ^ 2 / n₀) * (E_du1 + E_du2) +
          8 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / min b₀ (min b₁ b₂) +
        K₁ * ((1 - γ₁ * b₀ / (4 * n₀)) * E_v1_0 + (5 * n₀ * L_g ^ 2 / (γ₁ * b₀)) * E_w +
          (2 * γ₁ ^ 2 * σ_g ^ 2 * b₀) / (n₀ * b₁) - (1 / (4 * n₀)) * E_du1 +
          ((1 - γ₁ * b₀ / (4 * n₀)) * E_v2_0 + (5 * n₀ * L_g ^ 2 / (γ₁ * b₀)) * E_w +
            (2 * γ₁ ^ 2 * σ_g ^ 2 * b₀) / (n₀ * b₂) - (1 / (4 * n₀)) * E_du2)) =
      (1 - θ) * E_df0 + K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_0 + E_v2_0) +
        (2 * L_F ^ 2 / θ) * E_w +
        K₁ * (5 * n₀ * L_g ^ 2 / (γ₁ * b₀) + 5 * n₀ * L_g ^ 2 / (γ₁ * b₀)) * E_w +
        10 * θ * L_df ^ 2 * C_dg ^ 2 * (E_v1_1 + E_v2_1) +
        (6 * L_df ^ 2 * C_dg ^ 2 / n₀ - K₁ / (4 * n₀)) * (E_du1 + E_du2) +
        8 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / min b₀ (min b₁ b₂) +
        K₁ * ((2 * γ₁ ^ 2 * σ_g ^ 2 * b₀) / (n₀ * b₁) +
          (2 * γ₁ ^ 2 * σ_g ^ 2 * b₀) / (n₀ * b₂)) := by ring
  have hrhs_w : (2 * L_F ^ 2 / θ) * E_w +
      (400 * θ * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2)) * E_w =
      (2 * L_F ^ 2 / θ +
        400 * θ * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2)) * E_w := by ring
  linarith

private lemma lyapunov_combine_H
    {m bc b_k β γ₂ θ L_h σ_h σ_dh L_H C_h C_dh : ℝ}
    {E_dh0 E_dh1 E_vh0 E_vh1 E_w E_du : ℝ}
    (hm : 0 < m) (hbc : 0 < bc) (hb_k : 0 < b_k) (hγ₂ : 0 < γ₂) (hθ : 0 < θ)
    (hdu_h_nn : 0 ≤ E_du) (hγ₂_θ : γ₂ ≤ 5 * m * θ / (3 * bc))
    (hb_dh : E_dh1 ≤ (1 - θ) * E_dh0 + (2 * β ^ 2 * L_H ^ 2 / θ) * E_w +
      5 * θ * β ^ 2 * C_dh ^ 2 * E_vh1 + (3 * β ^ 2 * C_dh ^ 2 / m) * E_du +
      2 * θ ^ 2 * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / min bc b_k)
    (hb_vh : E_vh1 ≤ (1 - γ₂ * bc / (4 * m)) * E_vh0 +
      (5 * m * L_h ^ 2 / (γ₂ * bc)) * E_w +
      (2 * γ₂ ^ 2 * σ_h ^ 2 * bc) / (m * b_k) - (1 / (4 * m)) * E_du) :
    let K₂ : ℝ := 20 * θ * β ^ 2 * C_dh ^ 2 * m / (γ₂ * bc)
    E_dh1 + K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh1 ≤
      (1 - θ) * E_dh0 + K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh0 +
        (2 * β ^ 2 * L_H ^ 2 / θ +
          100 * θ * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)) * E_w +
        2 * θ ^ 2 * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / min bc b_k +
        40 * θ * γ₂ * β ^ 2 * σ_h ^ 2 * C_dh ^ 2 / b_k := by
  intro K₂
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hK₂_alpha : K₂ * (γ₂ * bc / (4 * m)) = 5 * θ * β ^ 2 * C_dh ^ 2 := by
    dsimp only [K₂]; field_simp; ring
  have hdu_cancel : (3 * β ^ 2 * C_dh ^ 2 / m - K₂ / (4 * m)) * E_du ≤ 0 := by
    have hcoeff : 3 * β ^ 2 * C_dh ^ 2 / m ≤ K₂ / (4 * m) := by
      dsimp only [K₂]
      rw [div_div, div_le_div_iff₀ hm (by positivity)]
      have hmul : 3 * (γ₂ * bc) ≤ 5 * m * θ := by
        have h := mul_le_mul_of_nonneg_right hγ₂_θ (by positivity : 0 ≤ 3 * bc)
        have h' : 5 * m * θ / (3 * bc) * (3 * bc) = 5 * m * θ := div_mul_cancel₀ _ (by positivity)
        linarith
      have hsub : 0 ≤ (β ^ 2 * C_dh ^ 2 * m) * (5 * m * θ - 3 * (γ₂ * bc)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hdu_h_nn
  have hnoise : K₂ * ((2 * γ₂ ^ 2 * σ_h ^ 2 * bc) / (m * b_k)) =
      40 * θ * γ₂ * β ^ 2 * σ_h ^ 2 * C_dh ^ 2 / b_k := by
    dsimp only [K₂]; field_simp; ring
  have hK₂_w : K₂ * (5 * m * L_h ^ 2 / (γ₂ * bc)) * E_w =
      (100 * θ * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)) * E_w := by
    dsimp only [K₂]; field_simp; ring
  have hvh := mul_le_mul_of_nonneg_left hb_vh hK₂_nn
  have hcomb := add_le_add hb_dh hvh
  have hlhs_eq : E_dh1 + K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh1 =
      E_dh1 + K₂ * E_vh1 - K₂ * (γ₂ * bc / (4 * m)) * E_vh1 := by ring
  have hlhs_eq2 : K₂ * (γ₂ * bc / (4 * m)) * E_vh1 = 5 * θ * β ^ 2 * C_dh ^ 2 * E_vh1 := by
    rw [hK₂_alpha]
  have hrhs_expand :
      (1 - θ) * E_dh0 + (2 * β ^ 2 * L_H ^ 2 / θ) * E_w + 5 * θ * β ^ 2 * C_dh ^ 2 * E_vh1 +
          (3 * β ^ 2 * C_dh ^ 2 / m) * E_du +
          2 * θ ^ 2 * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / min bc b_k +
        K₂ * ((1 - γ₂ * bc / (4 * m)) * E_vh0 + (5 * m * L_h ^ 2 / (γ₂ * bc)) * E_w +
          (2 * γ₂ ^ 2 * σ_h ^ 2 * bc) / (m * b_k) - (1 / (4 * m)) * E_du) =
      (1 - θ) * E_dh0 + K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh0 +
        (2 * β ^ 2 * L_H ^ 2 / θ) * E_w + K₂ * (5 * m * L_h ^ 2 / (γ₂ * bc)) * E_w +
        5 * θ * β ^ 2 * C_dh ^ 2 * E_vh1 + (3 * β ^ 2 * C_dh ^ 2 / m - K₂ / (4 * m)) * E_du +
        2 * θ ^ 2 * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / min bc b_k +
        K₂ * ((2 * γ₂ ^ 2 * σ_h ^ 2 * bc) / (m * b_k)) := by ring
  have hrhs_w : (2 * β ^ 2 * L_H ^ 2 / θ) * E_w +
      (100 * θ * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)) * E_w =
      (2 * β ^ 2 * L_H ^ 2 / θ +
        100 * θ * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)) * E_w := by ring
  linarith

private lemma lyapunov_step_size_balance
    {n₀ b₀ m bc γ₁ γ₂ θ η β L_F L_H L_g L_df C_dg L_h C_dh : ℝ}
    (hη0 : 0 < η) (hθ0 : 0 < θ) (hγ₁0 : 0 < γ₁) (hγ₂0 : 0 < γ₂)
    (hb₀ : 0 < b₀) (hbc : 0 < bc) (hn₀ : 0 ≤ n₀) (hm : 0 ≤ m)
    (hβ : 0 ≤ β) (hL_F : 0 ≤ L_F) (hL_H : 0 ≤ L_H) (hL_g : 0 ≤ L_g) (hL_df : 0 ≤ L_df)
    (hC_dg : 0 ≤ C_dg) (hL_h : 0 ≤ L_h) (hC_dh : 0 ≤ C_dh)
    (hη_L : 12 * (L_F + β * L_H) * η ≤ 1)
    (hη_F : 8 * √3 * L_F * η ≤ θ) (hη_H : 8 * √3 * (β * L_H) * η ≤ θ)
    (hη_g : 80 * √6 * L_g * L_df * C_dg * n₀ * η ≤ γ₁ * b₀)
    (hη_h : 40 * √6 * β * L_h * C_dh * m * η ≤ γ₂ * bc) :
    1 / (24 * η) ≤ 1 / (4 * η) - (L_F + β * L_H) / 2 -
      (8 * η * L_F ^ 2 / θ ^ 2 +
        1600 * η * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2) +
        8 * η * β ^ 2 * L_H ^ 2 / θ ^ 2 +
        400 * η * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)) := by
  have hw_L : (L_F + β * L_H) / 2 ≤ 1 / (24 * η) := by
    have h := mul_le_mul_of_nonneg_right hη_L (inv_nonneg.mpr (by positivity : 0 ≤ 24 * η))
    have h1 : 12 * (L_F + β * L_H) * η * (24 * η)⁻¹ = (L_F + β * L_H) / 2 := by field_simp; ring
    have h2 : 1 * (24 * η)⁻¹ = 1 / (24 * η) := by ring
    linarith
  have hw_F : 8 * η * L_F ^ 2 / θ ^ 2 ≤ 1 / (24 * η) := by
    have hsq := pow_le_pow_left₀ (by positivity) hη_F 2
    have h3 : (8 * √3 * L_F * η) ^ 2 = 24 * (8 * L_F ^ 2 * η ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [h3] at hsq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hw_H : 8 * η * β ^ 2 * L_H ^ 2 / θ ^ 2 ≤ 1 / (24 * η) := by
    have hsq := pow_le_pow_left₀ (by positivity) hη_H 2
    have h3 : (8 * √3 * (β * L_H) * η) ^ 2 = 24 * (8 * β ^ 2 * L_H ^ 2 * η ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [h3] at hsq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hw_g : 1600 * η * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2) ≤
      1 / (24 * η) := by
    have hsq := pow_le_pow_left₀ (by positivity) hη_g 2
    have h6 : (80 * √6 * L_g * L_df * C_dg * n₀ * η) ^ 2 =
        24 * (1600 * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 * η ^ 2) := by
      simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      ring
    rw [h6] at hsq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pow γ₁ b₀ 2]
  have hw_h : 400 * η * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2) ≤
      1 / (24 * η) := by
    have hsq := pow_le_pow_left₀ (by positivity) hη_h 2
    have h6 : (40 * √6 * β * L_h * C_dh * m * η) ^ 2 =
        24 * (400 * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 * η ^ 2) := by
      simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      ring
    rw [h6] at hsq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pow γ₂ bc 2]
  have h14 : 1 / (4 * η) = 6 * (1 / (24 * η)) := by field_simp; ring
  linarith

/-- Lyapunov potential function $Y(st)$ combining the penalized objective $\Phi(w)$ with weighted
gradient and function-value tracking variances. -/
noncomputable def lyapunovValue {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n₀ m : ℕ} (b₀ bc : ℕ) (τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh : ℝ)
    (g₁ g₂ : Fin n₀ → W → ℝ) (gradG₁ gradG₂ : Fin n₀ → W → W)
    (h : Fin m → W → ℝ) (gradH : Fin m → W → W)
    (st : PenaltyIter W n₀ m) : ℝ :=
  let L_df := τ / c_g ^ 2
  let C_dg := σ_dg + L_g
  let C_dh := σ_dh + L_h
  penalizedObjective τ β g₁ g₂ h st.w +
    (4 * η / θ) * (gradVarF τ g₁ g₂ gradG₁ gradG₂ st + gradVarH β h gradH st) +
    (160 * η * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ) / (γ₁ * (b₀ : ℝ))) *
      (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ))) * (valVarG1 g₁ st + valVarG2 g₂ st) +
    (80 * η * β ^ 2 * C_dh ^ 2 * (m : ℝ) / (γ₂ * (bc : ℝ))) *
      (1 - γ₂ * (bc : ℝ) / (4 * (m : ℝ))) * valVarH h st

theorem lyapunovValue_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n₀ m : ℕ} (b₀ bc : ℕ) (τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh : ℝ)
    (g₁ g₂ : Fin n₀ → W → ℝ) (gradG₁ gradG₂ : Fin n₀ → W → W)
    (h : Fin m → W → ℝ) (gradH : Fin m → W → W) (st : PenaltyIter W n₀ m) :
    lyapunovValue b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh g₁ g₂ gradG₁ gradG₂ h gradH st =
      let L_df := τ / c_g ^ 2
      let C_dg := σ_dg + L_g
      let C_dh := σ_dh + L_h
      penalizedObjective τ β g₁ g₂ h st.w +
        (4 * η / θ) * (gradVarF τ g₁ g₂ gradG₁ gradG₂ st + gradVarH β h gradH st) +
        (160 * η * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ) / (γ₁ * (b₀ : ℝ))) *
          (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ))) * (valVarG1 g₁ st + valVarG2 g₂ st) +
        (80 * η * β ^ 2 * C_dh ^ 2 * (m : ℝ) / (γ₂ * (bc : ℝ))) *
          (1 - γ₂ * (bc : ℝ) / (4 * (m : ℝ))) * valVarH h st := by rfl

/-- Uniform lower bound `-C_F ≤ lyapunovValue ... st`. -/
theorem lyapunovValue_ge {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n₀ b₀ m bc : ℕ} (hn₀ : 0 < n₀) (hb₀n : b₀ ≤ n₀) (hbcm : bc ≤ m)
    {τ β γ₁ γ₂ θ η L_g L_dg c_g C_g L_h σ_dg σ_dh : ℝ}
    (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hθ0 : 0 < θ) (hη : 0 ≤ η)
    (hγ₁0 : 0 < γ₁) (hγ₁5 : γ₁ ≤ 1 / 5) (hγ₂0 : 0 < γ₂) (hγ₂5 : γ₂ ≤ 1 / 5)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (st : PenaltyIter W n₀ m) :
    -max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) ≤
      lyapunovValue b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh
        g₁ g₂ gradG₁ gradG₂ h gradH st := by
  rw [lyapunovValue_def]
  have hphi := penalizedObjective_lower_bound hn₀ hτ hβ h hregG st.w
  have h1m1 : 0 ≤ 1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ)) := by
    have hle : γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ)) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hb : (b₀ : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr hb₀n
      nlinarith [Nat.cast_nonneg (α := ℝ) b₀]
    linarith
  have h1m2 : 0 ≤ 1 - γ₂ * (bc : ℝ) / (4 * (m : ℝ)) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · simp only [Nat.le_zero.mp (hbcm.trans h0.le), CharP.cast_eq_zero, mul_zero,
        zero_div, sub_zero, zero_le_one]
    · have hle : γ₂ * (bc : ℝ) / (4 * (m : ℝ)) ≤ 1 / 20 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hb : (bc : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hbcm
        nlinarith [Nat.cast_nonneg (α := ℝ) bc]
      linarith
  have ht1 : 0 ≤ (4 * η / θ) * (gradVarF τ g₁ g₂ gradG₁ gradG₂ st + gradVarH β h gradH st) :=
    mul_nonneg (by positivity) (add_nonneg (gradVarF_nonneg _ _ _ _ _ _) (gradVarH_nonneg _ _ _ _))
  have ht2 : 0 ≤ (160 * η * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 * (n₀ : ℝ) / (γ₁ * (b₀ : ℝ))) *
      (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ))) * (valVarG1 g₁ st + valVarG2 g₂ st) :=
    mul_nonneg (mul_nonneg (by positivity) h1m1)
      (add_nonneg (valVarG1_nonneg _ _) (valVarG2_nonneg _ _))
  have ht3 : 0 ≤ (80 * η * β ^ 2 * (σ_dh + L_h) ^ 2 * (m : ℝ) / (γ₂ * (bc : ℝ))) *
      (1 - γ₂ * (bc : ℝ) / (4 * (m : ℝ))) * valVarH h st :=
    mul_nonneg (mul_nonneg (by positivity) h1m2) (valVarH_nonneg _ _)
  linarith

/-- Dropping `(1 - γ * b / (4 * n)) ≤ 1` yields a simplified upper bound on `lyapunovValue`. -/
theorem lyapunovValue_le_drop_contract {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n₀ b₀ m bc : ℕ} {τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh : ℝ}
    (hη : 0 ≤ η) (hγ₁0 : 0 ≤ γ₁) (hγ₂0 : 0 ≤ γ₂)
    (g₁ g₂ : Fin n₀ → W → ℝ) (gradG₁ gradG₂ : Fin n₀ → W → W)
    (h : Fin m → W → ℝ) (gradH : Fin m → W → W) (st : PenaltyIter W n₀ m) :
    lyapunovValue b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh
        g₁ g₂ gradG₁ gradG₂ h gradH st ≤
      penalizedObjective τ β g₁ g₂ h st.w +
        (4 * η / θ) * (gradVarF τ g₁ g₂ gradG₁ gradG₂ st + gradVarH β h gradH st) +
        (160 * η * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 * (n₀ : ℝ) / (γ₁ * (b₀ : ℝ))) *
          (valVarG1 g₁ st + valVarG2 g₂ st) +
        (80 * η * β ^ 2 * (σ_dh + L_h) ^ 2 * (m : ℝ) / (γ₂ * (bc : ℝ))) * valVarH h st := by
  rw [lyapunovValue_def]
  have hle1 : 1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ)) ≤ 1 := by
    have : 0 ≤ γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ)) := by positivity
    linarith
  have hle2 : 1 - γ₂ * (bc : ℝ) / (4 * (m : ℝ)) ≤ 1 := by
    have : 0 ≤ γ₂ * (bc : ℝ) / (4 * (m : ℝ)) := by positivity
    linarith
  have h1 : (160 * η * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 * (n₀ : ℝ) / (γ₁ * (b₀ : ℝ))) *
      (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ))) * (valVarG1 g₁ st + valVarG2 g₂ st) ≤
      (160 * η * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 * (n₀ : ℝ) / (γ₁ * (b₀ : ℝ))) *
        (valVarG1 g₁ st + valVarG2 g₂ st) :=
    mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hle1)
      (add_nonneg (valVarG1_nonneg g₁ st) (valVarG2_nonneg g₂ st))
  have h2 : (80 * η * β ^ 2 * (σ_dh + L_h) ^ 2 * (m : ℝ) / (γ₂ * (bc : ℝ))) *
      (1 - γ₂ * (bc : ℝ) / (4 * (m : ℝ))) * valVarH h st ≤
      (80 * η * β ^ 2 * (σ_dh + L_h) ^ 2 * (m : ℝ) / (γ₂ * (bc : ℝ))) * valVarH h st :=
    mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hle2)
      (valVarH_nonneg h st)
  linarith

/-- Integrability of `lyapunovValue` from `MeasurablePenaltyIter` and
`IntegrablePenaltyVariances`. -/
theorem integrable_lyapunovValue {W Ω : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {n₀ : ℕ} (b₀ bc : ℕ) {m : ℕ} (hn₀ : 0 < n₀) (hm : 0 < m)
    {τ β γ₁ γ₂ θ η L_g L_dg c_g C_g L_h L_dh C_h σ_dg σ_dh : ℝ}
    (hτ : 0 ≤ τ) (hβ : 0 ≤ β)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W}
    (hregG : ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂)
    (hregH : ConstraintSmoothBounded L_h L_dh C_h h gradH)
    {st : Ω → PenaltyIter W n₀ m} (hm_st : MeasurablePenaltyIter st)
    (hi_st : IntegrablePenaltyVariances P τ β g₁ g₂ gradG₁ gradG₂ h gradH st) :
    Integrable (fun ω ↦ lyapunovValue b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh
      g₁ g₂ gradG₁ gradG₂ h gradH (st ω)) P := by
  rcases integrablePenaltyVariances_iff.mp hi_st with ⟨hi_df, hi_dh, hi_v1, hi_v2, hi_vh⟩
  have hi_phi := integrable_penalizedObjective (P := P) hn₀ hm hτ hβ hregG hregH hm_st
  simp_rw [lyapunovValue_def]
  exact ((hi_phi.add ((hi_df.add hi_dh).const_mul _)).add
    ((hi_v1.add hi_v2).const_mul _)).add (hi_vh.const_mul _)

private lemma integral_lyapunovValue_eq {W Ω : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [MeasurableSpace Ω] {P : Measure Ω}
    {n₀ m : ℕ} (b₀ bc : ℕ) (τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh : ℝ)
    {g₁ g₂ : Fin n₀ → W → ℝ} {gradG₁ gradG₂ : Fin n₀ → W → W}
    {h : Fin m → W → ℝ} {gradH : Fin m → W → W} {st : Ω → PenaltyIter W n₀ m}
    (hi_phi : Integrable (fun ω ↦ penalizedObjective τ β g₁ g₂ h (st ω).w) P)
    (hi_df : Integrable (fun ω ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω)) P)
    (hi_dh : Integrable (fun ω ↦ gradVarH β h gradH (st ω)) P)
    (hi_v1 : Integrable (fun ω ↦ valVarG1 g₁ (st ω)) P)
    (hi_v2 : Integrable (fun ω ↦ valVarG2 g₂ (st ω)) P)
    (hi_vh : Integrable (fun ω ↦ valVarH h (st ω)) P) :
    let L_df := τ / c_g ^ 2
    let C_dg := σ_dg + L_g
    let C_dh := σ_dh + L_h
    ∫ ω, lyapunovValue b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh
        g₁ g₂ gradG₁ gradG₂ h gradH (st ω) ∂P =
      ∫ ω, penalizedObjective τ β g₁ g₂ h (st ω).w ∂P +
        (4 * η / θ) * (∫ ω, gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω) ∂P +
          ∫ ω, gradVarH β h gradH (st ω) ∂P) +
        (160 * η * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ) / (γ₁ * (b₀ : ℝ))) *
          (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ))) *
          (∫ ω, valVarG1 g₁ (st ω) ∂P + ∫ ω, valVarG2 g₂ (st ω) ∂P) +
        (80 * η * β ^ 2 * C_dh ^ 2 * (m : ℝ) / (γ₂ * (bc : ℝ))) *
          (1 - γ₂ * (bc : ℝ) / (4 * (m : ℝ))) * ∫ ω, valVarH h (st ω) ∂P := by
  intro L_df C_dg C_dh
  let c₁ : ℝ := 4 * η / θ
  let c₂ : ℝ := (160 * η * L_df ^ 2 * C_dg ^ 2 * (n₀ : ℝ) / (γ₁ * (b₀ : ℝ))) *
    (1 - γ₁ * (b₀ : ℝ) / (4 * (n₀ : ℝ)))
  let c₃ : ℝ := (80 * η * β ^ 2 * C_dh ^ 2 * (m : ℝ) / (γ₂ * (bc : ℝ))) *
    (1 - γ₂ * (bc : ℝ) / (4 * (m : ℝ)))
  have h1 : Integrable (fun ω ↦ c₁ * (gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω) +
      gradVarH β h gradH (st ω))) P := (hi_df.add hi_dh).const_mul c₁
  have h2 : Integrable (fun ω ↦ c₂ * (valVarG1 g₁ (st ω) + valVarG2 g₂ (st ω))) P :=
    (hi_v1.add hi_v2).const_mul c₂
  have h3 : Integrable (fun ω ↦ c₃ * valVarH h (st ω)) P := hi_vh.const_mul c₃
  have h01 : Integrable (fun ω ↦ penalizedObjective τ β g₁ g₂ h (st ω).w +
      c₁ * (gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω) + gradVarH β h gradH (st ω))) P := hi_phi.add h1
  have h012 : Integrable (fun ω ↦ penalizedObjective τ β g₁ g₂ h (st ω).w +
      c₁ * (gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω) + gradVarH β h gradH (st ω)) +
      c₂ * (valVarG1 g₁ (st ω) + valVarG2 g₂ (st ω))) P := h01.add h2
  have heq : (fun ω ↦ lyapunovValue b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh
        g₁ g₂ gradG₁ gradG₂ h gradH (st ω)) =
      fun ω ↦ penalizedObjective τ β g₁ g₂ h (st ω).w +
        c₁ * (gradVarF τ g₁ g₂ gradG₁ gradG₂ (st ω) + gradVarH β h gradH (st ω)) +
        c₂ * (valVarG1 g₁ (st ω) + valVarG2 g₂ (st ω)) +
        c₃ * valVarH h (st ω) := by
    ext ω; simp [lyapunovValue_def, c₁, c₂, c₃, L_df, C_dg, C_dh, mul_assoc]
  rw [heq, integral_add h012 h3, integral_add h01 h2, integral_add hi_phi h1,
    integral_const_mul, integral_add hi_df hi_dh,
    integral_const_mul, integral_add hi_v1 hi_v2, integral_const_mul]

private lemma lyapunov_final_algebra
    {θ η L_F L_H β L_g L_df C_dg L_h C_dh n₀ b₀ m bc γ₁ γ₂ K₁ K₂ : ℝ}
    {E_phi0 E_phi1 E_df0 E_df1 E_dh0 E_dh1 E_v1_0 E_v1_1 E_v2_0 E_v2_1 E_vh0 E_vh1 : ℝ}
    {E_w E_err noiseF noiseH noise EY0 EY1 : ℝ}
    (hθ0 : 0 < θ) (hη0 : 0 < η) (hγ₁0 : 0 < γ₁) (hγ₂0 : 0 < γ₂)
    (hn₀ : 0 < n₀) (hb₀ : 0 < b₀) (hm : 0 < m) (hbc : 0 < bc)
    (hE_w_nn : 0 ≤ E_w) (hE_err_nn : 0 ≤ E_err)
    (hK₁_eq : K₁ = 40 * θ * L_df ^ 2 * C_dg ^ 2 * n₀ / (γ₁ * b₀))
    (hK₂_eq : K₂ = 20 * θ * β ^ 2 * C_dh ^ 2 * m / (γ₂ * bc))
    (hdesc : E_phi1 + η * E_err ≤
      E_phi0 - (1 / (4 * η) - (L_F + β * L_H) / 2) * E_w + 4 * η * (E_df0 + E_dh0))
    (hcomb_F : E_df1 + K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_1 + E_v2_1) ≤
      (1 - θ) * E_df0 + K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_0 + E_v2_0) +
        (2 * L_F ^ 2 / θ +
          400 * θ * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2)) * E_w +
        noiseF)
    (hcomb_H : E_dh1 + K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh1 ≤
      (1 - θ) * E_dh0 + K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh0 +
        (2 * β ^ 2 * L_H ^ 2 / θ +
          100 * θ * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)) * E_w +
        noiseH)
    (hw_coef : 1 / (24 * η) ≤ 1 / (4 * η) - (L_F + β * L_H) / 2 -
      (8 * η * L_F ^ 2 / θ ^ 2 +
        1600 * η * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2) +
        8 * η * β ^ 2 * L_H ^ 2 / θ ^ 2 +
        400 * η * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)))
    (hY0_eq : EY0 = E_phi0 + (4 * η / θ) * (E_df0 + E_dh0) +
      (160 * η * L_df ^ 2 * C_dg ^ 2 * n₀ / (γ₁ * b₀)) * (1 - γ₁ * b₀ / (4 * n₀)) *
        (E_v1_0 + E_v2_0) +
      (80 * η * β ^ 2 * C_dh ^ 2 * m / (γ₂ * bc)) * (1 - γ₂ * bc / (4 * m)) * E_vh0)
    (hY1_eq : EY1 = E_phi1 + (4 * η / θ) * (E_df1 + E_dh1) +
      (160 * η * L_df ^ 2 * C_dg ^ 2 * n₀ / (γ₁ * b₀)) * (1 - γ₁ * b₀ / (4 * n₀)) *
        (E_v1_1 + E_v2_1) +
      (80 * η * β ^ 2 * C_dh ^ 2 * m / (γ₂ * bc)) * (1 - γ₂ * bc / (4 * m)) * E_vh1)
    (hnoise_eq : (4 * η / θ) * (noiseF + noiseH) = (η / 24) * noise) :
    (η / 24) * (η⁻¹ ^ 2 * E_w + E_err) ≤ EY0 - EY1 + (η / 24) * noise := by
  have hsum_FH := mul_le_mul_of_nonneg_left (add_le_add hcomb_F hcomb_H)
    (by positivity : 0 ≤ 4 * η / θ)
  have hcancel_v : 4 * η * (E_df0 + E_dh0) + (4 * η / θ) * ((1 - θ) * E_df0 + (1 - θ) * E_dh0) =
      (4 * η / θ) * (E_df0 + E_dh0) := by field_simp; ring
  have hdist_w : (4 * η / θ) * ((2 * L_F ^ 2 / θ +
          400 * θ * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2)) * E_w +
        (2 * β ^ 2 * L_H ^ 2 / θ +
          100 * θ * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)) * E_w) =
      (8 * η * L_F ^ 2 / θ ^ 2 +
        1600 * η * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2) +
        8 * η * β ^ 2 * L_H ^ 2 / θ ^ 2 +
        400 * η * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)) * E_w := by
    field_simp; ring
  have hc1_0 : (4 * η / θ) * (K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_0 + E_v2_0)) =
      (160 * η * L_df ^ 2 * C_dg ^ 2 * n₀ / (γ₁ * b₀)) * (1 - γ₁ * b₀ / (4 * n₀)) *
        (E_v1_0 + E_v2_0) := by rw [hK₁_eq]; field_simp; ring
  have hc1_1 : (4 * η / θ) * (K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_1 + E_v2_1)) =
      (160 * η * L_df ^ 2 * C_dg ^ 2 * n₀ / (γ₁ * b₀)) * (1 - γ₁ * b₀ / (4 * n₀)) *
        (E_v1_1 + E_v2_1) := by rw [hK₁_eq]; field_simp; ring
  have hc2_0 : (4 * η / θ) * (K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh0) =
      (80 * η * β ^ 2 * C_dh ^ 2 * m / (γ₂ * bc)) * (1 - γ₂ * bc / (4 * m)) * E_vh0 := by
    rw [hK₂_eq]; field_simp; ring
  have hc2_1 : (4 * η / θ) * (K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh1) =
      (80 * η * β ^ 2 * C_dh ^ 2 * m / (γ₂ * bc)) * (1 - γ₂ * bc / (4 * m)) * E_vh1 := by
    rw [hK₂_eq]; field_simp; ring
  have hFH_expand :
      (4 * η / θ) *
          (E_df1 + K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_1 + E_v2_1) +
            (E_dh1 + K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh1)) =
        (4 * η / θ) * (E_df1 + E_dh1) +
          (4 * η / θ) * (K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_1 + E_v2_1)) +
          (4 * η / θ) * (K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh1) := by ring
  have hFH_rhs :
      (4 * η / θ) *
          ((1 - θ) * E_df0 + K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_0 + E_v2_0) +
            (2 * L_F ^ 2 / θ +
              400 * θ * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2)) * E_w +
            noiseF +
            ((1 - θ) * E_dh0 + K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh0 +
              (2 * β ^ 2 * L_H ^ 2 / θ +
                100 * θ * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)) * E_w +
              noiseH)) =
        (4 * η / θ) * ((1 - θ) * E_df0 + (1 - θ) * E_dh0) +
          (4 * η / θ) * (K₁ * (1 - γ₁ * b₀ / (4 * n₀)) * (E_v1_0 + E_v2_0)) +
          (4 * η / θ) * (K₂ * (1 - γ₂ * bc / (4 * m)) * E_vh0) +
          (4 * η / θ) * ((2 * L_F ^ 2 / θ +
              400 * θ * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2)) * E_w +
            (2 * β ^ 2 * L_H ^ 2 / θ +
              100 * θ * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)) * E_w) +
          (4 * η / θ) * (noiseF + noiseH) := by ring
  have hdesc_sub :
      (1 / (4 * η) - (L_F + β * L_H) / 2) * E_w =
        ((1 / (4 * η) - (L_F + β * L_H) / 2 -
            (8 * η * L_F ^ 2 / θ ^ 2 +
              1600 * η * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2) +
              8 * η * β ^ 2 * L_H ^ 2 / θ ^ 2 +
              400 * η * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2))) * E_w) +
          (8 * η * L_F ^ 2 / θ ^ 2 +
            1600 * η * L_g ^ 2 * L_df ^ 2 * C_dg ^ 2 * n₀ ^ 2 / (γ₁ ^ 2 * b₀ ^ 2) +
            8 * η * β ^ 2 * L_H ^ 2 / θ ^ 2 +
            400 * η * β ^ 2 * L_h ^ 2 * C_dh ^ 2 * m ^ 2 / (γ₂ ^ 2 * bc ^ 2)) * E_w := by ring
  have hlhs_split : (η / 24) * (η⁻¹ ^ 2 * E_w + E_err) =
      (1 / (24 * η)) * E_w + (η / 24) * E_err := by field_simp
  have hlhs_err : (η / 24) * E_err ≤ η * E_err :=
    mul_le_mul_of_nonneg_right (by linarith) hE_err_nn
  have hw_lb := mul_le_mul_of_nonneg_right hw_coef hE_w_nn
  linarith

universe u v

/-- One-step unconditional Lyapunov descent inequality on `histMeasure μ₀ ν t`. -/
theorem lyapunovValue_step_le {W : Type u} {Ω₀ Ξ : Type v} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ b₂ b_k : ℕ} (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀)
    (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m)
    {τ β γ₁ γ₂ θ η L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh : ℝ}
    (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hθ0 : 0 < θ) (hθ3 : θ ≤ 1 / 3)
    (hγ₁0 : 0 < γ₁) (hγ₁5 : γ₁ ≤ 1 / 5) (hγ₂0 : 0 < γ₂) (hγ₂5 : γ₂ ≤ 1 / 5) (hη0 : 0 < η)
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
    (hγ₁_θ : γ₁ ≤ 5 * (n₀ : ℝ) * θ / (3 * (b₀ : ℝ)))
    (hγ₂_θ : γ₂ ≤ 5 * (m : ℝ) * θ / (3 * (bc : ℝ)))
    (hη_L : 12 * (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2) +
      β * (L_dh * C_h + L_h ^ 2)) * η ≤ 1)
    (hη_F : 8 * √3 * (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2)) * η ≤ θ)
    (hη_H : 8 * √3 * (β * (L_dh * C_h + L_h ^ 2)) * η ≤ θ)
    (hη_g : 80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) * η ≤ γ₁ * (b₀ : ℝ))
    (hη_h : 40 * √6 * β * L_h * (σ_dh + L_h) * (m : ℝ) * η ≤ γ₂ * (bc : ℝ))
    {t : ℕ}
    (hi_t : IntegrablePenaltyVariances (histMeasure μ₀ (stepMeasure n₀ b₀ m bc μ) t)
      τ β g₁ g₂ gradG₁ gradG₂ h gradH
      (penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init t)) :
    let ν := stepMeasure n₀ b₀ m bc μ
    let run := penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init
    let Pt := histMeasure μ₀ ν t
    let Pt1 := histMeasure μ₀ ν (t + 1)
    let L_f := τ / c_g
    let L_df := τ / c_g ^ 2
    let C_dg := σ_dg + L_g
    let C_dh := σ_dh + L_h
    let Y := fun st ↦ lyapunovValue b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh
      g₁ g₂ gradG₁ gradG₂ h gradH st
    Integrable (fun p ↦ Y (run (t + 1) p)) Pt1 ∧
    Integrable (fun p ↦ η⁻¹ ^ 2 * ‖(run (t + 1) p).w - (run t p.1).w‖ ^ 2) Pt1 ∧
    Integrable (fun ω ↦
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t ω).w -
        ((run t ω).v₁ + (run t ω).v₂)‖ ^ 2) Pt ∧
    (η / 24) * (η⁻¹ ^ 2 * (∫ p, ‖(run (t + 1) p).w - (run t p.1).w‖ ^ 2 ∂Pt1) +
        ∫ ω, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t ω).w -
          ((run t ω).v₁ + (run t ω).v₂)‖ ^ 2 ∂Pt) ≤
      ∫ ω, Y (run t ω) ∂Pt - ∫ p, Y (run (t + 1) p) ∂Pt1 +
        (η / 24) * (768 * θ * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) /
            (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) +
          15360 * γ₁ * σ_g ^ 2 * L_df ^ 2 * C_dg ^ 2 / (Nat.min b₁ b₂ : ℝ) +
          192 * θ * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ) +
          3840 * γ₂ * β ^ 2 * σ_h ^ 2 * C_dh ^ 2 / (b_k : ℝ)) := by
  intro ν run Pt Pt1 L_f L_df C_dg C_dh Y
  have : IsProbabilityMeasure ν := isProbabilityMeasure_stepMeasure hb₀n hbcm μ
  have hn₀ : 0 < n₀ := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hb₀1) hb₀n
  have hm : 0 < m := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hbc1) hbcm
  have hn₀R : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hb₀R : (0 : ℝ) < (b₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hb₀1)
  have hbcR : (0 : ℝ) < (bc : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hbc1)
  have hest₁' := estimatorVarianceBound_iff.mp (hest₁ ⟨0, hn₀⟩)
  have hest₂' := estimatorVarianceBound_iff.mp (hest₂ ⟨0, hn₀⟩)
  have hestH' := estimatorVarianceBound_iff.mp (hestH ⟨0, hm⟩)
  have hb₁ : 1 ≤ b₁ := hest₁'.2.2.1
  have hb₂ : 1 ≤ b₂ := hest₂'.2.2.1
  have hb_k : 1 ≤ b_k := hestH'.2.2.1
  have hb₁R : (0 : ℝ) < (b₁ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hb₁)
  have hb₂R : (0 : ℝ) < (b₂ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hb₂)
  have hbkR : (0 : ℝ) < (b_k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hb_k)
  have hc_g : 0 < c_g := (scoreSmoothBounded_def _ _ _ _ _ _ _ _ |>.mp hregG).2.1
  have hL_g : 0 ≤ L_g := (scoreSmoothBounded_def _ _ _ _ _ _ _ _ |>.mp hregG).1
  have hL_h : 0 ≤ L_h := (constraintSmoothBounded_def _ _ _ _ _ |>.mp hregH).1
  have hL_df : 0 ≤ L_df := div_nonneg hτ (sq_nonneg c_g)
  have hC_dg : 0 ≤ C_dg := add_nonneg hest₁'.2.1 hL_g
  have hC_dh : 0 ≤ C_dh := add_nonneg hestH'.2.1 hL_h
  let L_F := 2 * (L_dg * L_f + L_df * L_g ^ 2)
  let L_H := L_dh * C_h + L_h ^ 2
  have hsmΦ := hasLipschitzGrad_penalizedObjective hn₀ hm hτ hβ hregG hregH
  have hLF_nn : 0 ≤ L_F := (hasLipschitzGrad_compositionalObj hn₀ hτ hregG).nonneg
  have hLH_nn : 0 ≤ L_H := by
    have hsmH := hasLipschitzGrad_quadPenaltyTerm hm one_pos.le hregH
    simpa using hsmH.nonneg
  have hstep := penaltyRun_step_integrable_and_bounds hb₀1 hb₀n hbc1 hbcm hτ hβ hθ0 hθ3
    hγ₁0 hγ₁5 hγ₂0 hγ₂5 (η := η) hregG hregH hest₁ hest₂ hestH hmg₁ hmg₂ hmgg₁ hmgg₂
    hmh hmgh hinit_u₁ hinit_u₂ hbdd_g₁ hbdd_g₂ hinit_m hi_t
  rcases hstep with ⟨hi_t1, hi_wStep, _, _, _, hb_vv1, hb_vv2, hb_vvh, hb_df, hb_dh⟩
  have hm_run := fun k ↦
    penaltyRun_measurablePenaltyIter b₀ bc τ β γ₁ γ₂ θ η hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh hinit_m k
  have hi_Y1 : Integrable (fun p ↦ Y (run (t + 1) p)) Pt1 :=
    integrable_lyapunovValue b₀ bc hn₀ hm hτ hβ hregG hregH (hm_run (t + 1)) hi_t1
  have hi_wStep_scaled : Integrable (fun p ↦ η⁻¹ ^ 2 * ‖(run (t + 1) p).w - (run t p.1).w‖ ^ 2)
      Pt1 :=
    hi_wStep.const_mul _
  rcases measurablePenaltyIter_iff.mp (hm_run t) with ⟨hw_t, hv₁_t, hv₂_t, _, _, _⟩
  have hgradΦ_cont : Continuous (penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH) :=
    continuous_penalizedGrad hn₀ hm hτ hβ hregG hregH
  have hm_errΦ : Measurable (fun ω ↦
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t ω).w -
        ((run t ω).v₁ + (run t ω).v₂)‖ ^ 2) :=
    ((continuous_norm.measurable.comp (continuous_sub.measurable.comp
      ((hgradΦ_cont.measurable.comp hw_t).prodMk
        (continuous_add.measurable.comp (hv₁_t.prodMk hv₂_t))))).pow_const 2)
  rcases integrablePenaltyVariances_iff.mp hi_t with ⟨hi_df_t, hi_dh_t, hi_v1_t, hi_v2_t, hi_vh_t⟩
  have hi_errΦ : Integrable (fun ω ↦
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t ω).w -
        ((run t ω).v₁ + (run t ω).v₂)‖ ^ 2) Pt := by
    refine ((hi_df_t.add hi_dh_t).const_mul 2).mono' hm_errΦ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    change ‖‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t ω).w -
        ((run t ω).v₁ + (run t ω).v₂)‖ ^ 2‖ ≤
      2 * (gradVarF τ g₁ g₂ gradG₁ gradG₂ (run t ω) + gradVarH β h gradH (run t ω))
    rw [Real.norm_of_nonneg (sq_nonneg _), gradVarF_apply, gradVarH_apply, penalizedGrad_apply]
    have heq : (compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (run t ω).w +
        quadPenaltyGrad β h gradH (run t ω).w) - ((run t ω).v₁ + (run t ω).v₂) =
        (compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (run t ω).w - (run t ω).v₁) +
          (quadPenaltyGrad β h gradH (run t ω).w - (run t ω).v₂) := by abel
    rw [heq, norm_sub_rev (run t ω).v₁ _, norm_sub_rev (run t ω).v₂ _]
    linarith [norm_add_sq_le_two
      (compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (run t ω).w - (run t ω).v₁)
      (quadPenaltyGrad β h gradH (run t ω).w - (run t ω).v₂)]
  refine ⟨hi_Y1, hi_wStep_scaled, hi_errΦ, ?_⟩
  have hi_phi_t : Integrable (fun ω ↦ penalizedObjective τ β g₁ g₂ h (run t ω).w) Pt :=
    integrable_penalizedObjective hn₀ hm hτ hβ hregG hregH (hm_run t)
  have hi_phi_t1 : Integrable (fun p ↦ penalizedObjective τ β g₁ g₂ h (run (t + 1) p).w) Pt1 :=
    integrable_penalizedObjective hn₀ hm hτ hβ hregG hregH (hm_run (t + 1))
  have hPt1 : Pt1 = Pt.prod ν := histMeasure_succ μ₀ ν t
  have hphi_t1_prod :
      ∫ p, penalizedObjective τ β g₁ g₂ h (run (t + 1) p).w ∂Pt1 =
        ∫ ω, penalizedObjective τ β g₁ g₂ h
          ((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) ∂Pt := by
    have hi_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
        StepDraw n₀ b₀ m bc Ξ ↦ penalizedObjective τ β g₁ g₂ h (run (t + 1) p).w)
        (Pt.prod ν) := by
      rw [← hPt1]; exact hi_phi_t1
    have hprod := integral_prod (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
        StepDraw n₀ b₀ m bc Ξ ↦ penalizedObjective τ β g₁ g₂ h (run (t + 1) p).w) hi_prod
    have hrhs : (fun ω ↦ ∫ d : StepDraw n₀ b₀ m bc Ξ,
        penalizedObjective τ β g₁ g₂ h (run (t + 1) (ω, d)).w ∂ν) =
        fun ω ↦ penalizedObjective τ β g₁ g₂ h
          ((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) := by
      ext ω
      have hc : (fun d : StepDraw n₀ b₀ m bc Ξ ↦
          penalizedObjective τ β g₁ g₂ h (run (t + 1) (ω, d)).w) =
          fun _ ↦ penalizedObjective τ β g₁ g₂ h
            ((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) := by
        ext d; simp [run, penaltyRun_succ, penaltyStep_w]
      rw [hc, integral_const, probReal_univ, one_smul]
    rw [hrhs] at hprod
    dsimp only [Pt1, Pt]
    rw [histMeasure_succ]
    exact hprod
  have hwStep_prod :
      ∫ p, ‖(run (t + 1) p).w - (run t p.1).w‖ ^ 2 ∂Pt1 =
        ∫ ω, ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 ∂Pt := by
    have hi_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
        StepDraw n₀ b₀ m bc Ξ ↦ ‖(run (t + 1) p).w - (run t p.1).w‖ ^ 2) (Pt.prod ν) := by
      rw [← hPt1]; exact hi_wStep
    have hprod := integral_prod (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
        StepDraw n₀ b₀ m bc Ξ ↦ ‖(run (t + 1) p).w - (run t p.1).w‖ ^ 2) hi_prod
    have hrhs : (fun ω ↦ ∫ d : StepDraw n₀ b₀ m bc Ξ,
        ‖(run (t + 1) (ω, d)).w - (run t ω).w‖ ^ 2 ∂ν) =
        fun ω ↦ ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 := by
      ext ω
      have hc : (fun d : StepDraw n₀ b₀ m bc Ξ ↦
          ‖(run (t + 1) (ω, d)).w - (run t ω).w‖ ^ 2) =
          fun _ ↦ ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 := by
        ext d; simp [run, penaltyRun_succ, penaltyStep_w]
      rw [hc, integral_const, probReal_univ, one_smul]
    rw [hrhs] at hprod
    dsimp only [Pt1, Pt]
    rw [histMeasure_succ]
    exact hprod
  have hi_w_t : Integrable (fun ω ↦
      ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2) Pt :=
    integrable_step_w_sq hn₀ hm hτ hβ hregG hregH (hm_run t) hi_t
  have hi_phi_next : Integrable (fun ω ↦
      penalizedObjective τ β g₁ g₂ h ((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂))) Pt := by
    have hEq : (fun ω ↦ penalizedObjective τ β g₁ g₂ h
        ((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂))) =
        fun ω ↦ ∫ d : StepDraw n₀ b₀ m bc Ξ,
          penalizedObjective τ β g₁ g₂ h (run (t + 1) (ω, d)).w ∂ν := by
      ext ω
      have hconst : (fun d : StepDraw n₀ b₀ m bc Ξ ↦
          penalizedObjective τ β g₁ g₂ h (run (t + 1) (ω, d)).w) =
          fun _ ↦ penalizedObjective τ β g₁ g₂ h
            ((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) := by
        ext d; simp [run, penaltyRun_succ, penaltyStep_w]
      rw [hconst, integral_const, probReal_univ, one_smul]
    rw [hEq]
    have hi_prod : Integrable (fun p : Hist Ω₀ (StepDraw n₀ b₀ m bc Ξ) t ×
        StepDraw n₀ b₀ m bc Ξ ↦ penalizedObjective τ β g₁ g₂ h (run (t + 1) p).w)
        (Pt.prod ν) := by
      rw [← hPt1]; exact hi_phi_t1
    exact hi_prod.integral_prod_left
  have hdesc_pt : ∀ ω,
      penalizedObjective τ β g₁ g₂ h ((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) +
        η * ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t ω).w -
          ((run t ω).v₁ + (run t ω).v₂)‖ ^ 2 ≤
        penalizedObjective τ β g₁ g₂ h (run t ω).w -
          (1 / (4 * η) - (L_F + β * L_H) / 2) *
            ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2 +
          4 * η * (gradVarF τ g₁ g₂ gradG₁ gradG₂ (run t ω) +
            gradVarH β h gradH (run t ω)) := fun ω ↦ by
    simpa only [gradVarF_apply, gradVarH_apply] using
      oneStep_descent_ineq hη0 hsmΦ (run t ω).w (run t ω).v₁ (run t ω).v₂
        (compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (run t ω).w)
        (quadPenaltyGrad β h gradH (run t ω).w)
        (penalizedGrad_apply τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t ω).w)
  have hdesc_int :
      ∫ p, penalizedObjective τ β g₁ g₂ h (run (t + 1) p).w ∂Pt1 +
        η * ∫ ω, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t ω).w -
          ((run t ω).v₁ + (run t ω).v₂)‖ ^ 2 ∂Pt ≤
        ∫ ω, penalizedObjective τ β g₁ g₂ h (run t ω).w ∂Pt -
          (1 / (4 * η) - (L_F + β * L_H) / 2) *
            ∫ p, ‖(run (t + 1) p).w - (run t p.1).w‖ ^ 2 ∂Pt1 +
          4 * η * (∫ ω, gradVarF τ g₁ g₂ gradG₁ gradG₂ (run t ω) ∂Pt +
            ∫ ω, gradVarH β h gradH (run t ω) ∂Pt) := by
    have hi_lhs : Integrable (fun ω ↦
        penalizedObjective τ β g₁ g₂ h ((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) +
        η * ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t ω).w -
          ((run t ω).v₁ + (run t ω).v₂)‖ ^ 2) Pt := hi_phi_next.add (hi_errΦ.const_mul η)
    have hi_r1 : Integrable (fun ω ↦
        penalizedObjective τ β g₁ g₂ h (run t ω).w -
        (1 / (4 * η) - (L_F + β * L_H) / 2) *
          ‖((run t ω).w - η • ((run t ω).v₁ + (run t ω).v₂)) - (run t ω).w‖ ^ 2) Pt :=
      hi_phi_t.sub (hi_w_t.const_mul _)
    have hi_r2 : Integrable (fun ω ↦
        4 * η * (gradVarF τ g₁ g₂ gradG₁ gradG₂ (run t ω) +
          gradVarH β h gradH (run t ω))) Pt := (hi_df_t.add hi_dh_t).const_mul _
    have hm_int := integral_mono hi_lhs (hi_r1.add hi_r2) hdesc_pt
    dsimp only [Pi.add_apply] at hm_int
    rw [integral_add hi_phi_next (hi_errΦ.const_mul η),
      integral_add hi_r1 hi_r2,
      integral_sub hi_phi_t (hi_w_t.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add hi_df_t hi_dh_t] at hm_int
    rwa [hphi_t1_prod, hwStep_prod]
  have hm12_pos : (0 : ℝ) < (Nat.min b₁ b₂ : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_min hb₁ hb₂))
  have hmin12 : 1 / (b₁ : ℝ) + 1 / (b₂ : ℝ) ≤ 2 / (Nat.min b₁ b₂ : ℝ) := by
    rw [show (2 : ℝ) / (Nat.min b₁ b₂ : ℝ) = 1 / (Nat.min b₁ b₂ : ℝ) + 1 / (Nat.min b₁ b₂ : ℝ)
      by ring]
    exact add_le_add
      (div_le_div_of_nonneg_left zero_le_one hm12_pos (Nat.cast_le.mpr (Nat.min_le_left _ _)))
      (div_le_div_of_nonneg_left zero_le_one hm12_pos (Nat.cast_le.mpr (Nat.min_le_right _ _)))
  have hcomb_F := (lyapunov_combine_F hn₀R hb₀R hb₁R hb₂R hγ₁0 hθ0
    (add_nonneg (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    hγ₁_θ
    (by simpa only [Nat.cast_min] using hmin12)
    (by simpa only [Nat.cast_min] using hb_df) hb_vv1 hb_vv2).trans_eq (add_assoc _ _ _)
  have hcomb_H := (lyapunov_combine_H hmR hbcR hbkR hγ₂0 hθ0
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hγ₂_θ
    (by simpa only [Nat.cast_min] using hb_dh) hb_vvh).trans_eq (add_assoc _ _ _)
  have hY_t_eq := integral_lyapunovValue_eq b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh
    hi_phi_t hi_df_t hi_dh_t hi_v1_t hi_v2_t hi_vh_t
  rcases integrablePenaltyVariances_iff.mp hi_t1 with
    ⟨hi_df_1, hi_dh_1, hi_v1_1, hi_v2_1, hi_vh_1⟩
  have hY_t1_eq := integral_lyapunovValue_eq b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh
    hi_phi_t1 hi_df_1 hi_dh_1 hi_v1_1 hi_v2_1 hi_vh_1
  have hw_coef := lyapunov_step_size_balance hη0 hθ0 hγ₁0 hγ₂0 hb₀R hbcR hn₀R.le hmR.le hβ
    hLF_nn hLH_nn hL_g hL_df hC_dg hL_h hC_dh hη_L hη_F hη_H hη_g hη_h
  have hdist_noise : (4 * η / θ) *
      (8 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / min (b₀ : ℝ) (min (b₁ : ℝ) (b₂ : ℝ)) +
        160 * θ * γ₁ * σ_g ^ 2 * L_df ^ 2 * C_dg ^ 2 / min (b₁ : ℝ) (b₂ : ℝ) +
        (2 * θ ^ 2 * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / min (bc : ℝ) (b_k : ℝ) +
          40 * θ * γ₂ * β ^ 2 * σ_h ^ 2 * C_dh ^ 2 / (b_k : ℝ))) =
      (η / 24) * (768 * θ * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) /
          (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) +
        15360 * γ₁ * σ_g ^ 2 * L_df ^ 2 * C_dg ^ 2 / (Nat.min b₁ b₂ : ℝ) +
        192 * θ * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ) +
        3840 * γ₂ * β ^ 2 * σ_h ^ 2 * C_dh ^ 2 / (b_k : ℝ)) := by
    simp only [Nat.cast_min]; field_simp; ring
  exact lyapunov_final_algebra hθ0 hη0 hγ₁0 hγ₂0 hn₀R hb₀R hmR hbcR
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    rfl rfl hdesc_int hcomb_F hcomb_H hw_coef hY_t_eq hY_t1_eq hdist_noise

/-- Finite-horizon telescoping Lyapunov bound averaging $\eta^{-2} \mathbb{E}\|w^{t+1} - w^t\|^2 +
\mathbb{E}\|\nabla \Phi(w^t) - v^t\|^2$ over $t = 0, \dots, T - 1$ for $0 < T$. -/
theorem penaltyRun_avg_grad_step_le {W : Type u} {Ω₀ Ξ : Type v} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
    [SecondCountableTopology W] [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {n₀ b₀ m bc b₁ b₂ b_k T : ℕ} (hT : 0 < T) (hb₀1 : 1 ≤ b₀) (hb₀n : b₀ ≤ n₀)
    (hbc1 : 1 ≤ bc) (hbcm : bc ≤ m)
    {τ β γ₁ γ₂ θ η L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh : ℝ}
    (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hθ0 : 0 < θ) (hθ3 : θ ≤ 1 / 3)
    (hγ₁0 : 0 < γ₁) (hγ₁5 : γ₁ ≤ 1 / 5) (hγ₂0 : 0 < γ₂) (hγ₂5 : γ₂ ≤ 1 / 5) (hη0 : 0 < η)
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
    (hinit_int : IntegrablePenaltyVariances μ₀ τ β g₁ g₂ gradG₁ gradG₂ h gradH init)
    (hγ₁_θ : γ₁ ≤ 5 * (n₀ : ℝ) * θ / (3 * (b₀ : ℝ)))
    (hγ₂_θ : γ₂ ≤ 5 * (m : ℝ) * θ / (3 * (bc : ℝ)))
    (hη_L : 12 * (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2) +
      β * (L_dh * C_h + L_h ^ 2)) * η ≤ 1)
    (hη_F : 8 * √3 * (2 * (L_dg * (τ / c_g) + (τ / c_g ^ 2) * L_g ^ 2)) * η ≤ θ)
    (hη_H : 8 * √3 * (β * (L_dh * C_h + L_h ^ 2)) * η ≤ θ)
    (hη_g : 80 * √6 * L_g * (τ / c_g ^ 2) * (σ_dg + L_g) * (n₀ : ℝ) * η ≤ γ₁ * (b₀ : ℝ))
    (hη_h : 40 * √6 * β * L_h * (σ_dh + L_h) * (m : ℝ) * η ≤ γ₂ * (bc : ℝ)) :
    let ν := stepMeasure n₀ b₀ m bc μ
    let run := penaltyRun τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init
    let L_f := τ / c_g
    let L_df := τ / c_g ^ 2
    let C_dg := σ_dg + L_g
    let C_dh := σ_dh + L_h
    let C_F := max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|)
    let Y := fun st ↦ lyapunovValue b₀ bc τ β γ₁ γ₂ θ η L_g c_g L_h σ_dg σ_dh
      g₁ g₂ gradG₁ gradG₂ h gradH st
    (∀ t : ℕ, Integrable (fun p ↦ η⁻¹ ^ 2 * ‖(run (t + 1) p).w - (run t p.1).w‖ ^ 2)
        (histMeasure μ₀ ν (t + 1))) ∧
    (∀ t : ℕ, Integrable (fun ω ↦
      ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t ω).w -
        ((run t ω).v₁ + (run t ω).v₂)‖ ^ 2) (histMeasure μ₀ ν t)) ∧
    (T : ℝ)⁻¹ * ∑ t : Fin T,
        (η⁻¹ ^ 2 * ∫ p, ‖(run (t.1 + 1) p).w - (run t.1 p.1).w‖ ^ 2
            ∂(histMeasure μ₀ ν (t.1 + 1)) +
          ∫ ω, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t.1 ω).w -
            ((run t.1 ω).v₁ + (run t.1 ω).v₂)‖ ^ 2 ∂(histMeasure μ₀ ν t.1)) ≤
      (24 / (η * (T : ℝ))) * (∫ ω₀, Y (init ω₀) ∂μ₀ + C_F) +
        (768 * θ * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) +
          15360 * γ₁ * σ_g ^ 2 * L_df ^ 2 * C_dg ^ 2 / (Nat.min b₁ b₂ : ℝ) +
          192 * θ * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ) +
          3840 * γ₂ * β ^ 2 * σ_h ^ 2 * C_dh ^ 2 / (b_k : ℝ)) := by
  intro ν run L_f L_df C_dg C_dh C_F Y
  have hn₀ : 0 < n₀ := lt_of_lt_of_le (Nat.succ_pos 0 |>.trans_le hb₀1) hb₀n
  have : IsProbabilityMeasure ν := isProbabilityMeasure_stepMeasure hb₀n hbcm μ
  have hi_var : ∀ t : ℕ, IntegrablePenaltyVariances (histMeasure μ₀ ν t)
      τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t) :=
    penaltyRun_integrablePenaltyVariances hb₀1 hb₀n hbc1 hbcm hτ hβ hθ0 hθ3
      hγ₁0 hγ₁5 hγ₂0 hγ₂5 hregG hregH hest₁ hest₂ hestH hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh
      hinit_u₁ hinit_u₂ hbdd_g₁ hbdd_g₂ hinit_m hinit_int
  have hstep_all := fun t : ℕ ↦ lyapunovValue_step_le hb₀1 hb₀n hbc1 hbcm hτ hβ hθ0 hθ3
    hγ₁0 hγ₁5 hγ₂0 hγ₂5 hη0 hregG hregH hest₁ hest₂ hestH hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh
    hinit_u₁ hinit_u₂ hbdd_g₁ hbdd_g₂ hinit_m hγ₁_θ hγ₂_θ hη_L hη_F hη_H hη_g hη_h (hi_var t)
  refine ⟨fun t ↦ (hstep_all t).2.1, fun t ↦ (hstep_all t).2.2.1, ?_⟩
  let noise : ℝ :=
    768 * θ * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / (Nat.min b₀ (Nat.min b₁ b₂) : ℝ) +
      15360 * γ₁ * σ_g ^ 2 * L_df ^ 2 * C_dg ^ 2 / (Nat.min b₁ b₂ : ℝ) +
      192 * θ * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (Nat.min bc b_k : ℝ) +
      3840 * γ₂ * β ^ 2 * σ_h ^ 2 * C_dh ^ 2 / (b_k : ℝ)
  let EY : ℕ → ℝ := fun t ↦ ∫ ω, Y (run t ω) ∂(histMeasure μ₀ ν t)
  let R : ℕ → ℝ := fun t ↦
    η⁻¹ ^ 2 * (∫ p, ‖(run (t + 1) p).w - (run t p.1).w‖ ^ 2 ∂(histMeasure μ₀ ν (t + 1))) +
      ∫ ω, ‖penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH (run t ω).w -
        ((run t ω).v₁ + (run t ω).v₂)‖ ^ 2 ∂(histMeasure μ₀ ν t)
  have hsum_step : ∑ t ∈ Finset.range T, (η / 24) * R t ≤
      ∑ t ∈ Finset.range T, (EY t - EY (t + 1) + (η / 24) * noise) :=
    Finset.sum_le_sum fun t _ ↦ (hstep_all t).2.2.2
  have hlhs_sum : ∑ t ∈ Finset.range T, (η / 24) * R t =
      (η / 24) * ∑ t ∈ Finset.range T, R t := by rw [← Finset.mul_sum]
  have htelesc_all : ∀ N : ℕ, ∑ t ∈ Finset.range N, (EY t - EY (t + 1)) = EY 0 - EY N := by
    intro N
    induction N with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have htelesc : ∑ t ∈ Finset.range T, (EY t - EY (t + 1)) = EY 0 - EY T := htelesc_all T
  have hrhs_sum : ∑ t ∈ Finset.range T, (EY t - EY (t + 1) + (η / 24) * noise) =
      (EY 0 - EY T) + (T : ℝ) * ((η / 24) * noise) := by
    rw [Finset.sum_add_distrib, htelesc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hY0_eq : EY 0 = ∫ ω₀, Y (init ω₀) ∂μ₀ := by
    have h0 : run 0 = init := funext fun ω₀ ↦
      penaltyRun_zero τ β γ₁ γ₂ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init ω₀
    dsimp only [EY]
    rw [histMeasure_zero, h0]
    rfl
  have hYT_ge : -C_F ≤ EY T := by
    have hm_T := penaltyRun_measurablePenaltyIter b₀ bc τ β γ₁ γ₂ θ η
      hmg₁ hmg₂ hmgg₁ hmgg₂ hmh hmgh hinit_m T
    have hi_YT : Integrable (fun ω ↦ Y (run T ω)) (histMeasure μ₀ ν T) :=
      integrable_lyapunovValue b₀ bc hn₀ (lt_of_lt_of_le zero_lt_one (hbc1.trans hbcm))
        hτ hβ hregG hregH hm_T (hi_var T)
    have hm := integral_mono (integrable_const (-C_F)) hi_YT
      fun ω ↦ lyapunovValue_ge hn₀ hb₀n hbcm hτ hβ hθ0 hη0.le hγ₁0 hγ₁5 hγ₂0 hγ₂5 hregG
        (run T ω)
    simpa [EY] using hm
  have hbound_sum : (η / 24) * ∑ t ∈ Finset.range T, R t ≤
      (∫ ω₀, Y (init ω₀) ∂μ₀ + C_F) + (T : ℝ) * ((η / 24) * noise) := by
    linarith
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdiv := mul_le_mul_of_nonneg_left hbound_sum (by positivity : 0 ≤ 24 / (η * (T : ℝ)))
  have hlhs_rw : 24 / (η * (T : ℝ)) * ((η / 24) * ∑ t ∈ Finset.range T, R t) =
      (T : ℝ)⁻¹ * ∑ t : Fin T, R t.1 := by
    rw [Fin.sum_univ_eq_sum_range]
    field_simp
  have hrhs_rw : 24 / (η * (T : ℝ)) *
      ((∫ ω₀, Y (init ω₀) ∂μ₀ + C_F) + (T : ℝ) * ((η / 24) * noise)) =
      24 / (η * (T : ℝ)) * (∫ ω₀, Y (init ω₀) ∂μ₀ + C_F) + noise := by
    field_simp
  rw [hlhs_rw, hrhs_rw] at hdiv
  dsimp only [R, noise] at hdiv
  exact hdiv

end LyapunovAndDescent

end Papers.arxiv_2410_03955
