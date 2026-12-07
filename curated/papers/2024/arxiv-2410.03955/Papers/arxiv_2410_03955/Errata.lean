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

public import Papers.arxiv_2410_03955.Schedule

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Source Statement Discrepancy Counterexamples and Sharpness Witnesses

This module constructs self-contained, genuine-carrier counterexamples documenting three
quantitative statement discrepancies in `arXiv:2410.03955v1` under standard Lean axioms, verifying
that every repaired constant in the formalization is mathematically necessary.

## Main declarations

* `Papers.arxiv_2410_03955.unrepaired_lemma5_counterexample`: exhibits a smooth bounded
  compositional instance (`ScoreSmoothBounded`, `EstimatorVarianceBound`, $\theta = 1/3$,
  $\gamma_1 = 1/5$, $\Delta_1^0 = 0$) where one step of `penaltyStep` strictly violates the
  printed bound of `\label{eqn:lemma1}` that used $L_f^2 = (\tau / c_g)^2$ in place of
  $L_{\nabla f}^2 = (\tau / c_g^2)^2$ on the moving-average tracking terms.
* `Papers.arxiv_2410_03955.exists_clipCrossEntropyLoss_diff_gt_two`: exhibits unit-norm CLIP
  image and text encoders in `EuclideanSpace ℝ (Fin 2)` with $\tau_0 = 1/4$ where
  $|\ell_{\mathrm{ce}}(w) - \ell_{\mathrm{ce}}(w_{\mathrm{old}})| = 8 > 2$.
* `Papers.arxiv_2410_03955.not_exists_hasLipschitzGrad_quadPenaltyTerm_sin`: proves that a
  globally $2$-Lipschitz, $1$-smooth constraint $h(w) = w + \sin w$ without bounded positive part
  produces a `quadPenaltyTerm` whose gradient is not globally `HasLipschitzGrad L` for any $L$.
* `Papers.arxiv_2410_03955.unrepaired_lemma8_counterexample`: exhibits an unbiased
  bounded-variance constraint instance (`ConstraintSmoothBounded`, `EstimatorVarianceBound`,
  $\theta = 1/3$, $\gamma_2 = 1/5$, $\Delta_2^0 = 0$) where one step of `penaltyStep` strictly
  violates the printed bound of `\label{eqn:lemma3}` missing the Young factor $2$ on the
  mini-batch variance term.
* `Papers.arxiv_2410_03955.unrepaired_theorem3_unit_constant_counterexample`: exhibits a smooth
  bounded compositional-and-constraint problem satisfying all standing assumptions with
  $\varepsilon = 1/10$, $\delta = 1$, and $\beta = 1 / (\varepsilon \delta) = 10$ where:
  (1) for the proof's multiplier $\boldsymbol{\lambda}(w) = (\beta / m) [\mathbf{h}(w)]_+$,
  $\max(\|\nabla \Phi(w)\|, \|[\mathbf{h}(w)]_+\|) > 1/2 > \varepsilon$ at every $w \in \mathbb{R}$
  and no probability distribution over iterates can satisfy both expected residuals
  $\le \varepsilon$; and (2) at the exact stationary point $w^* = \tan(1/4) \in (0, 1)$ where
  $\nabla \Phi(w^*) = 0$, $\|[\mathbf{h}(w^*)]_+\| = 1 = 10 \varepsilon > \varepsilon$
  independently of any multiplier $\boldsymbol{\lambda}$.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * `\label{eqn:lemma1}` (lines 1666--1675, 1724--1736): `unrepaired_lemma5_counterexample`.
  * Lines 1654, `\label{eqn:lemma3}` (lines 1911--2000), and line 2157:
    `exists_clipCrossEntropyLoss_diff_gt_two`,
    `not_exists_hasLipschitzGrad_quadPenaltyTerm_sin`,
    `unrepaired_lemma8_counterexample`.
  * `\label{theorem}` (lines 826--834, 2084--2094, 2269--2279):
    `unrepaired_theorem3_unit_constant_counterexample` (the full Algorithm 1 trajectory
    counterexample `unrepaired_theorem3_unit_constant_penaltyRun_counterexample` lives in
    `PenaltyRunCounterexample.lean`).

## Formalization notes

* Documents the three repaired quantitative bounds recorded in `Papers/arxiv_2410_03955/README.md`
  (alongside `PenaltyRunCounterexample.lean`).
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

/-! ### Shared Real-Line Calculus Helpers -/

section Helpers

private lemma hasFDerivAt_real_of_hasDerivAt {φ : ℝ → ℝ} {d w : ℝ} (hd : HasDerivAt φ d w) :
    HasFDerivAt φ (innerSL ℝ d) w := by
  refine hd.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [mul_comm]

private lemma abs_sub_le_of_hasDerivAt_le {φ φ' : ℝ → ℝ} {L : ℝ}
    (hd : ∀ x : ℝ, HasDerivAt φ (φ' x) x) (hb : ∀ x : ℝ, |φ' x| ≤ L) (x y : ℝ) :
    |φ x - φ y| ≤ L * ‖x - y‖ := by
  have hdiff : ∀ z ∈ (Set.univ : Set ℝ),
      HasFDerivWithinAt φ (innerSL ℝ (φ' z)) Set.univ z :=
    fun z _ ↦ (hasFDerivAt_real_of_hasDerivAt (hd z)).hasFDerivWithinAt
  have hnorm : ∀ z ∈ (Set.univ : Set ℝ), ‖innerSL ℝ (φ' z)‖ ≤ L := fun z _ ↦ by
    rw [innerSL_apply_norm]
    simpa only [Real.norm_eq_abs] using hb z
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hnorm (Set.mem_univ y)
      (Set.mem_univ x)

private lemma mem_batchSubsets_one_one (B : BatchSubsets 1 1) : (0 : Fin 1) ∈ B.1 := by
  have hne : B.1.Nonempty := Finset.card_pos.mp (by rw [batchSubsets_card B]; exact zero_lt_one)
  obtain ⟨i, hi⟩ := hne
  simpa [Subsingleton.elim i 0] using hi

private lemma deterministic_estimatorVarianceBound {W Ξ : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [Fintype Ξ] [Nonempty Ξ] [MeasurableSpace Ξ]
    [DiscreteMeasurableSpace Ξ] {σ_val σ_grad : ℝ} (hσv : 0 ≤ σ_val) (hσg : 0 ≤ σ_grad)
    (b_inner : ℕ) (hb : 1 ≤ b_inner) (φ : W → ℝ) (grad : W → W) :
    EstimatorVarianceBound (Measure.uniformOfFinset (Finset.univ : Finset Ξ)) σ_val σ_grad b_inner
      φ grad (fun w _ ↦ φ w) (fun w _ ↦ grad w) := by
  rw [estimatorVarianceBound_iff]
  exact ⟨hσv, hσg, hb,
    fun _ ↦ integrable_uniformOfFinset_univ _,
    fun _ ↦ integrable_uniformOfFinset_univ _,
    fun _ ↦ by simp,
    fun _ ↦ by simp only [sub_self, zero_pow two_ne_zero, integral_zero]; positivity,
    fun _ ↦ integrable_uniformOfFinset_univ _,
    fun _ ↦ integrable_uniformOfFinset_univ _,
    fun _ ↦ by simp,
    fun _ ↦ by simp only [sub_self, norm_zero, zero_pow two_ne_zero, integral_zero]; positivity⟩

end Helpers

/-! ### 1. Discrepancy 1: Unrepaired Compositional Variance Bound -/

section DiscrepancyLemma5

private noncomputable def lemma5Score (w : ℝ) : ℝ :=
  6 / 100 + (1 / 20) * Real.sin w

private noncomputable def lemma5ScoreGrad (w : ℝ) : ℝ :=
  (1 / 20) * Real.cos w

private lemma scoreSmoothBounded_lemma5Score :
    ScoreSmoothBounded (1 / 20) (1 / 20) (1 / 100) (11 / 100)
      (fun _ : Fin 1 ↦ lemma5Score) (fun _ : Fin 1 ↦ lemma5Score)
      (fun _ : Fin 1 ↦ lemma5ScoreGrad) (fun _ : Fin 1 ↦ lemma5ScoreGrad) := by
  have hlip : ∀ w w' : ℝ, |lemma5Score w - lemma5Score w'| ≤ (1 / 20) * ‖w - w'‖ := fun w w' ↦ by
    have hsub : lemma5Score w - lemma5Score w' = (1 / 20) * (Real.sin w - Real.sin w') := by
      simp only [lemma5Score]; ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le w w') (by norm_num)
  have hsm : TauCeti.HasLipschitzGrad (1 / 20) lemma5Score lemma5ScoreGrad := by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun w ↦ ?_, fun w w' ↦ ?_⟩
    · have hd : HasDerivAt lemma5Score (lemma5ScoreGrad w) w :=
        ((Real.hasDerivAt_sin w).const_mul (1 / 20 : ℝ)).const_add (6 / 100 : ℝ)
      exact hasFDerivAt_real_of_hasDerivAt hd
    · have hsub : lemma5ScoreGrad w - lemma5ScoreGrad w' =
          (1 / 20) * (Real.cos w - Real.cos w') := by
        simp only [lemma5ScoreGrad]; ring
      rw [Real.norm_eq_abs, hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le w w') (by norm_num)
  have hbdd : ∀ w : ℝ, 1 / 100 ≤ lemma5Score w ∧ lemma5Score w ≤ 11 / 100 := fun w ↦ by
    simp only [lemma5Score]
    constructor <;> linarith [Real.neg_one_le_sin w, Real.sin_le_one w]
  rw [scoreSmoothBounded_def]
  exact ⟨by norm_num, by norm_num, by norm_num,
    fun _ ↦ hlip, fun _ ↦ hlip, fun _ ↦ hsm, fun _ ↦ hsm, fun _ ↦ hbdd, fun _ ↦ hbdd⟩

/-- **Counterexample to the unrepaired compositional variance bound**:
under `ScoreSmoothBounded`, exact deterministic estimators (`EstimatorVarianceBound` with
$\sigma_g = \sigma_{\nabla g} = 0$), $\theta = 1/3 \le 1/3$, $\gamma_1 = 1/5 \le 1/5$, in-range
initial moving averages $u_{1,0}^0 = u_{2,0}^0 = c_g$, and $\Delta_1^0 = 0$, the expected gradient
tracking error $\mathbb{E}[\Delta_1^1]$ after one step of `penaltyStep` equals $625 / 81$ and
strictly exceeds the printed right-hand side $10267 / 1800$ of equation (14) that used
$L_f^2 = (\tau / c_g)^2$ instead of $L_{\nabla f}^2 = (\tau / c_g^2)^2$. -/
theorem unrepaired_lemma5_counterexample :
    let τ : ℝ := 1
    let c_g : ℝ := 1 / 100
    let C_g : ℝ := 11 / 100
    let L_g : ℝ := 1 / 20
    let L_dg : ℝ := 1 / 20
    let σ_g : ℝ := 0
    let σ_dg : ℝ := 0
    let θ : ℝ := 1 / 3
    let γ₁ : ℝ := 1 / 5
    let η : ℝ := 0
    let L_f : ℝ := τ / c_g
    let L_df : ℝ := τ / c_g ^ 2
    let L_F : ℝ := 2 * (L_dg * L_f + L_df * L_g ^ 2)
    let C_tilde_dg : ℝ := σ_dg + L_g
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin 1))
    let ν := stepMeasure 1 1 1 1 μ
    ∃ (g₁ g₂ gradG₁ gradG₂ : Fin 1 → ℝ → ℝ) (st₀ : PenaltyIter ℝ 1 1),
      let step := fun draw ↦ penaltyStep τ 1 γ₁ (1 / 5) θ η
        (fun i w _ ↦ g₁ i w) (fun i w _ ↦ g₂ i w)
        (fun i w _ ↦ gradG₁ i w) (fun i w _ ↦ gradG₂ i w)
        (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) st₀ draw
      ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂ ∧
      (∀ i, EstimatorVarianceBound μ σ_g σ_dg 1 (g₁ i) (gradG₁ i)
        (fun w _ ↦ g₁ i w) (fun w _ ↦ gradG₁ i w)) ∧
      (∀ i, EstimatorVarianceBound μ σ_g σ_dg 1 (g₂ i) (gradG₂ i)
        (fun w _ ↦ g₂ i w) (fun w _ ↦ gradG₂ i w)) ∧
      θ ≤ 1 / 3 ∧ γ₁ ≤ 1 / 5 ∧
      (∀ i, st₀.u₁ i ∈ Set.Icc c_g C_g ∧ st₀.u₂ i ∈ Set.Icc c_g C_g) ∧
      ‖st₀.v₁ - compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st₀.w‖ ^ 2 = 0 ∧
      (1 - θ) * ‖st₀.v₁ - compositionalGrad τ g₁ g₂ gradG₁ gradG₂ st₀.w‖ ^ 2 +
          (2 * L_F ^ 2 / θ) * (∫ draw, ‖(step draw).w - st₀.w‖ ^ 2 ∂ν) +
          5 * θ * L_f ^ 2 * C_tilde_dg ^ 2 *
            (∫ draw, ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ‖(step draw).u₁ i - g₁ i (step draw).w‖ ^ 2 +
              (1 : ℝ)⁻¹ * ∑ i : Fin 1, ‖(step draw).u₂ i - g₂ i (step draw).w‖ ^ 2) ∂ν) +
          3 * L_f ^ 2 * C_tilde_dg ^ 2 *
            (∫ draw, (1 : ℝ)⁻¹ * ∑ i ∈ draw.1.1,
              (‖(step draw).u₁ i - st₀.u₁ i‖ ^ 2 + ‖(step draw).u₂ i - st₀.u₂ i‖ ^ 2) ∂ν) +
          2 * θ ^ 2 * L_f ^ 2 * (σ_dg ^ 2 + L_g ^ 2) / (1 : ℝ) <
        ∫ draw, ‖(step draw).v₁ - compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (step draw).w‖ ^ 2 ∂ν :=
  by
  let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin 1))
  let ν := stepMeasure 1 1 1 1 μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_stepMeasure le_rfl le_rfl μ
  let g₁ : Fin 1 → ℝ → ℝ := fun _ ↦ lemma5Score
  let g₂ : Fin 1 → ℝ → ℝ := fun _ ↦ lemma5Score
  let gradG₁ : Fin 1 → ℝ → ℝ := fun _ ↦ lemma5ScoreGrad
  let gradG₂ : Fin 1 → ℝ → ℝ := fun _ ↦ lemma5ScoreGrad
  let st₀ : PenaltyIter ℝ 1 1 :=
    { w := 0
      v₁ := compositionalGrad 1 g₁ g₂ gradG₁ gradG₂ 0
      v₂ := 0
      u₁ := fun _ ↦ 1 / 100
      u₂ := fun _ ↦ 1 / 100
      u := fun _ ↦ 0 }
  refine ⟨g₁, g₂, gradG₁, gradG₂, st₀, ?_⟩
  dsimp only
  set step := fun draw : StepDraw 1 1 1 1 (Fin 1) ↦
    penaltyStep 1 1 (1 / 5) (1 / 5) (1 / 3) 0
      (fun i w _ ↦ g₁ i w) (fun i w _ ↦ g₂ i w)
      (fun i w _ ↦ gradG₁ i w) (fun i w _ ↦ gradG₂ i w)
      (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) st₀ draw
  have hd0 : ‖st₀.v₁ - compositionalGrad 1 g₁ g₂ gradG₁ gradG₂ st₀.w‖ ^ 2 = 0 := by
    simp [st₀]
  refine ⟨scoreSmoothBounded_lemma5Score,
    fun _ ↦ deterministic_estimatorVarianceBound le_rfl le_rfl 1 le_rfl _ _,
    fun _ ↦ deterministic_estimatorVarianceBound le_rfl le_rfl 1 le_rfl _ _,
    le_rfl, le_rfl,
    fun _ ↦ ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩,
    hd0, ?_⟩
  have hg0 : lemma5Score 0 = 6 / 100 := by simp [lemma5Score]
  have hgp0 : lemma5ScoreGrad 0 = 1 / 20 := by simp [lemma5ScoreGrad]
  have hgradF0 : compositionalGrad 1 g₁ g₂ gradG₁ gradG₂ 0 = 5 / 3 := by
    simp [compositionalGrad_apply, g₁, g₂, gradG₁, gradG₂, hg0, hgp0]; norm_num
  have hw_eq : ∀ draw, (step draw).w = 0 := fun draw ↦ by simp [step, st₀]
  have hB_eq : ∀ draw : StepDraw 1 1 1 1 (Fin 1), draw.1.1 = {0} := fun draw ↦ by
    ext i; simp [Subsingleton.elim i 0, mem_batchSubsets_one_one draw.1]
  have hw0 : st₀.w - (0 : ℝ) • (st₀.v₁ + st₀.v₂) = 0 := by simp [st₀]
  have hu1_eq : ∀ draw, (step draw).u₁ 0 = 1 / 50 := fun draw ↦ by
    dsimp only [step]; rw [penaltyStep_u1, hw0]
    simp only [mem_batchSubsets_one_one draw.1, ↓reduceIte, st₀, g₁, hg0]; norm_num
  have hu2_eq : ∀ draw, (step draw).u₂ 0 = 1 / 50 := fun draw ↦ by
    dsimp only [step]; rw [penaltyStep_u2, hw0]
    simp only [mem_batchSubsets_one_one draw.1, ↓reduceIte, st₀, g₂, hg0]; norm_num
  have hv1_eq : ∀ draw, (step draw).v₁ = 40 / 9 := fun draw ↦ by
    dsimp only [step]; rw [penaltyStep_v1, hB_eq draw, hw0, show st₀.v₁ = 5 / 3 from hgradF0]
    simp only [Finset.sum_singleton, st₀, gradG₁, gradG₂, hgp0, smul_eq_mul]; norm_num
  have hint_w : (∫ draw, ‖(step draw).w - st₀.w‖ ^ 2 ∂ν) = 0 := by simp [hw_eq, st₀]
  have hint_xi : (∫ draw, ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ‖(step draw).u₁ i - g₁ i (step draw).w‖ ^ 2 +
      (1 : ℝ)⁻¹ * ∑ i : Fin 1, ‖(step draw).u₂ i - g₂ i (step draw).w‖ ^ 2) ∂ν) = 2 / 625 := by
    have hc : ∀ draw, ((1 : ℝ)⁻¹ * ∑ i : Fin 1, ‖(step draw).u₁ i - g₁ i (step draw).w‖ ^ 2 +
        (1 : ℝ)⁻¹ * ∑ i : Fin 1, ‖(step draw).u₂ i - g₂ i (step draw).w‖ ^ 2) = 2 / 625 :=
      fun draw ↦ by
        simp only [Fin.sum_univ_one, hw_eq draw, hu1_eq draw, hu2_eq draw, g₁, g₂, hg0,
          Real.norm_eq_abs, sq_abs]; norm_num
    simp_rw [hc]; simp
  have hint_du : (∫ draw, (1 : ℝ)⁻¹ * ∑ i ∈ draw.1.1,
      (‖(step draw).u₁ i - st₀.u₁ i‖ ^ 2 + ‖(step draw).u₂ i - st₀.u₂ i‖ ^ 2) ∂ν) = 1 / 5000 := by
    have hc : ∀ draw : StepDraw 1 1 1 1 (Fin 1), (1 : ℝ)⁻¹ * ∑ i ∈ draw.1.1,
        (‖(step draw).u₁ i - st₀.u₁ i‖ ^ 2 + ‖(step draw).u₂ i - st₀.u₂ i‖ ^ 2) = 1 / 5000 :=
      fun draw ↦ by
        rw [hB_eq draw]
        simp only [Finset.sum_singleton, hu1_eq draw, hu2_eq draw, st₀, Real.norm_eq_abs, sq_abs]
        norm_num
    simp_rw [hc]; simp
  have hint_lhs : (∫ draw,
      ‖(step draw).v₁ - compositionalGrad 1 g₁ g₂ gradG₁ gradG₂ (step draw).w‖ ^ 2 ∂ν) =
      625 / 81 := by
    have hc : ∀ draw,
        ‖(step draw).v₁ - compositionalGrad 1 g₁ g₂ gradG₁ gradG₂ (step draw).w‖ ^ 2 = 625 / 81 :=
      fun draw ↦ by rw [hw_eq draw, hv1_eq draw, hgradF0, Real.norm_eq_abs, sq_abs]; norm_num
    simp_rw [hc]; simp
  rw [hd0, hint_w, hint_xi, hint_du, hint_lhs]; norm_num

end DiscrepancyLemma5

/-! ### 2. Discrepancy 2: Cross-Entropy Range, Penalty Non-Smoothness, and Lemma 8 -/

section DiscrepancyLemma8

/-- **Cross-entropy range witness (`|h_k(w)| > 2`)**: on unit-norm encoders in
`EuclideanSpace ℝ (Fin 2)` with binary class set `Fin 2` and temperature $\tau_0 = 1/4 > 0$,
reversing image-prompt alignment between $w_{\mathrm{old}} = 0$ and $w = \pi$ yields
$|\ell_{\mathrm{ce}}(w) - \ell_{\mathrm{ce}}(w_{\mathrm{old}})| = 8 > 2$. -/
theorem exists_clipCrossEntropyLoss_diff_gt_two :
    ∃ (E₁ : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2))
      (E₂ : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ w x, ‖E₁ w x‖ = 1) ∧
      (∀ w c, ‖E₂ w c‖ = 1) ∧
      |clipCrossEntropyLoss E₁ E₂ id (1 / 4) Real.pi (0, 0) -
        clipCrossEntropyLoss E₁ E₂ id (1 / 4) 0 (0, 0)| = 8 ∧
      2 < |retentionConstraint (clipCrossEntropyLoss E₁ E₂ id (1 / 4))
        (fun _ : Fin 1 ↦ ((0 : Fin 1), (0 : Fin 2))) 0 Real.pi| := by
  let E₁ : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun w _ ↦ WithLp.toLp 2 ![Real.cos w, Real.sin w]
  let E₂ : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ c ↦ if c = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 (-1)
  have hE₁ : ∀ w x, ‖E₁ w x‖ = 1 := fun w _ ↦ by
    have hsq : ‖E₁ w 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [E₁, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq w
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (E₁ w 0)])
  have hE₂ : ∀ w c, ‖E₂ w c‖ = 1 := fun _ c ↦ by
    fin_cases c <;> simp [E₂]
  have hlogit_pi0 : clipLogit E₁ E₂ Real.pi 0 0 = -1 := by
    simp [clipLogit_apply, E₁, E₂, PiLp.inner_apply]
  have hlogit_pi1 : clipLogit E₁ E₂ Real.pi 0 1 = 1 := by
    simp [clipLogit_apply, E₁, E₂, PiLp.inner_apply]
  have hlogit_00 : clipLogit E₁ E₂ 0 0 0 = 1 := by
    simp [clipLogit_apply, E₁, E₂, PiLp.inner_apply]
  have hlogit_01 : clipLogit E₁ E₂ 0 0 1 = -1 := by
    simp [clipLogit_apply, E₁, E₂, PiLp.inner_apply]
  have hdiff : clipCrossEntropyLoss E₁ E₂ id (1 / 4) Real.pi (0, 0) -
      clipCrossEntropyLoss E₁ E₂ id (1 / 4) 0 (0, 0) = 8 := by
    simp only [clipCrossEntropyLoss_apply, id_eq, Fin.sum_univ_two,
      hlogit_pi0, hlogit_pi1, hlogit_00, hlogit_01]
    have hdiv1 : (-1 : ℝ) / (1 / 4) = -4 := by norm_num
    have hdiv2 : (1 : ℝ) / (1 / 4) = 4 := by norm_num
    rw [hdiv1, hdiv2]
    have hsum_pos : 0 < Real.exp (-4) + Real.exp 4 := by positivity
    have hsum_comm : Real.exp 4 + Real.exp (-4) = Real.exp (-4) + Real.exp 4 := add_comm _ _
    rw [hsum_comm, Real.log_div (Real.exp_pos _).ne' hsum_pos.ne',
      Real.log_div (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp, Real.log_exp]
    ring
  refine ⟨E₁, E₂, hE₁, hE₂, by rw [hdiff]; norm_num, ?_⟩
  rw [retentionConstraint_apply, empiricalTaskLoss_eq_sum, empiricalTaskLoss_eq_sum]
  simp only [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, hdiff]
  norm_num

private lemma sin_cos_two_pi_nat (k : ℕ) :
    Real.sin (2 * Real.pi * (k : ℝ)) = 0 ∧ Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      push_cast
      have harg : 2 * Real.pi * ((k : ℝ) + 1) = 2 * Real.pi * (k : ℝ) + 2 * Real.pi := by ring
      rw [harg, Real.sin_add_two_pi, Real.cos_add_two_pi]
      exact ih

/-- **Unbounded positive-part non-smoothness witness**: the scalar constraint
$h_0(w) = w + \sin w$ on $W = \mathbb{R}$ is globally $2$-Lipschitz and $1$-smooth
(`TauCeti.HasLipschitzGrad 1`), yet without a bound $C_h$ on $[h_0(w)]_+$ its quadratic penalty
`quadPenaltyTerm 2 h` fails `TauCeti.HasLipschitzGrad L` for every $L \in \mathbb{R}$. -/
theorem not_exists_hasLipschitzGrad_quadPenaltyTerm_sin :
    let h : Fin 1 → ℝ → ℝ := fun _ w ↦ w + Real.sin w
    let gradH : Fin 1 → ℝ → ℝ := fun _ w ↦ 1 + Real.cos w
    (∀ w w' : ℝ, |h 0 w - h 0 w'| ≤ 2 * ‖w - w'‖) ∧
    TauCeti.HasLipschitzGrad 1 (h 0) (gradH 0) ∧
    ¬ ∃ L : ℝ, TauCeti.HasLipschitzGrad L (quadPenaltyTerm 2 h) (quadPenaltyGrad 2 h gradH) := by
  dsimp only
  let h : Fin 1 → ℝ → ℝ := fun _ w ↦ w + Real.sin w
  let gradH : Fin 1 → ℝ → ℝ := fun _ w ↦ 1 + Real.cos w
  refine ⟨fun w w' ↦ ?_, ?_, ?_⟩
  · have hrew : (w + Real.sin w) - (w' + Real.sin w') =
        (w - w') + (Real.sin w - Real.sin w') := by ring
    rw [Real.norm_eq_abs, hrew]
    calc |(w - w') + (Real.sin w - Real.sin w')|
        ≤ |w - w'| + |Real.sin w - Real.sin w'| := abs_add_le _ _
      _ ≤ |w - w'| + |w - w'| := add_le_add_right (Real.abs_sin_sub_sin_le w w') _
      _ = 2 * |w - w'| := by ring
  · refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun w ↦ ?_, fun w w' ↦ ?_⟩
    · have hd : HasDerivAt (h 0) (gradH 0 w) w :=
        (hasDerivAt_id w).add (Real.hasDerivAt_sin w)
      exact hasFDerivAt_real_of_hasDerivAt hd
    · simpa [gradH, Real.norm_eq_abs] using Real.abs_cos_sub_cos_le w w'
  · rintro ⟨L, hLG⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (max L 1)
    have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_right L 1).trans hk.le)
    have hk_gt : L < 8 * (k : ℝ) := by linarith [le_max_left L 1]
    let x : ℝ := 2 * Real.pi * (k : ℝ)
    let y : ℝ := 2 * Real.pi * (k : ℝ) + Real.pi
    obtain ⟨hsin_x, hcos_x⟩ := sin_cos_two_pi_nat k
    have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
    have hgx : quadPenaltyGrad 2 h gradH x = 4 * x := by
      simp only [quadPenaltyGrad_apply, jacobianLinComb_apply, Fin.sum_univ_one, h, gradH,
        Nat.cast_one, div_one, smul_eq_mul]
      have hx_val : x + Real.sin x = x := by rw [hsin_x, add_zero]
      rw [hx_val, max_eq_left hx_nonneg, hcos_x]
      ring
    have hgy : quadPenaltyGrad 2 h gradH y = 0 := by
      simp only [quadPenaltyGrad_apply, jacobianLinComb_apply, Fin.sum_univ_one, h, gradH,
        Nat.cast_one, div_one, smul_eq_mul]
      have hcos_y : Real.cos y = -1 := by
        dsimp [y]
        rw [Real.cos_add_pi, hcos_x]
      rw [hcos_y]
      ring
    have hxy : ‖x - y‖ = Real.pi := by
      have hsub : x - y = -Real.pi := by dsimp [x, y]; ring
      rw [hsub, Real.norm_eq_abs, abs_neg, abs_of_pos Real.pi_pos]
    have hlip := hLG.lipschitz x y
    rw [hgx, hgy, sub_zero, hxy, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) hx_nonneg)] at hlip
    have hpi : 0 < Real.pi := Real.pi_pos
    have h4x : 4 * x = (8 * (k : ℝ)) * Real.pi := by dsimp [x]; ring
    rw [h4x] at hlip
    have hle : 8 * (k : ℝ) ≤ L := le_of_mul_le_mul_right hlip hpi
    linarith

/-- **Counterexample to the unrepaired constraint variance bound**:
for $m = 1$, $|\mathcal{B}_c| = |\mathcal{B}_k| = 1$, constant constraint $h_0(w) = 1$
(`ConstraintSmoothBounded 0 0 1`), unbiased Rademacher gradient estimator on `Bool`
(`EstimatorVarianceBound` with $\sigma_h = 0$, $\sigma_{\nabla h} = 1$), $\beta = 1$,
$\theta = 1/3$, $\gamma_2 = 1/5$, $\eta = 0$, $u_0^0 = 11/10$, and $\Delta_2^0 = 0$, one step of
`penaltyStep` gives $\mathbb{E}[\Delta_2^1] = 121 / 900 > 2767 / 22500$, refuting equation (17)
without the factor $2$ on the mini-batch variance term. -/
theorem unrepaired_lemma8_counterexample :
    let β : ℝ := 1
    let θ : ℝ := 1 / 3
    let γ₂ : ℝ := 1 / 5
    let η : ℝ := 0
    let L_h : ℝ := 0
    let L_dh : ℝ := 0
    let C_h : ℝ := 1
    let σ_h : ℝ := 0
    let σ_dh : ℝ := 1
    let L_H : ℝ := L_dh * C_h + L_h ^ 2
    let C_tilde_dh : ℝ := σ_dh + L_h
    let μ := Measure.uniformOfFinset (Finset.univ : Finset Bool)
    let ν := stepMeasure 1 1 1 1 μ
    ∃ (h gradH : Fin 1 → ℝ → ℝ) (hHat gradHHat : Fin 1 → ℝ → Bool → ℝ)
      (st₀ : PenaltyIter ℝ 1 1),
      let step := fun draw ↦ penaltyStep 1 β (1 / 5) γ₂ θ η
        (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        hHat gradHHat st₀ draw
      ConstraintSmoothBounded L_h L_dh C_h h gradH ∧
      (∀ k, EstimatorVarianceBound μ σ_h σ_dh 1 (h k) (gradH k) (hHat k) (gradHHat k)) ∧
      θ ≤ 1 / 3 ∧ γ₂ ≤ 1 / 5 ∧
      ‖st₀.v₂ - quadPenaltyGrad β h gradH st₀.w‖ ^ 2 = 0 ∧
      (1 - θ) * ‖st₀.v₂ - quadPenaltyGrad β h gradH st₀.w‖ ^ 2 +
          (2 * β ^ 2 * L_H ^ 2 / θ) * (∫ draw, ‖(step draw).w - st₀.w‖ ^ 2 ∂ν) +
          5 * θ * β ^ 2 * C_tilde_dh ^ 2 *
            (∫ draw, (1 : ℝ)⁻¹ * ∑ k : Fin 1, ‖(step draw).u k - h k (step draw).w‖ ^ 2 ∂ν) +
          (3 * β ^ 2 * C_tilde_dh ^ 2 / (1 : ℝ)) *
            (∫ draw, ∑ k ∈ draw.2.1.1, ‖(step draw).u k - st₀.u k‖ ^ 2 ∂ν) +
          θ ^ 2 * β ^ 2 * C_h ^ 2 * (σ_dh ^ 2 + L_h ^ 2) / (1 : ℝ) <
        ∫ draw, ‖(step draw).v₂ - quadPenaltyGrad β h gradH (step draw).w‖ ^ 2 ∂ν := by
  let μ := Measure.uniformOfFinset (Finset.univ : Finset Bool)
  let ν := stepMeasure 1 1 1 1 μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_stepMeasure le_rfl le_rfl μ
  let h : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
  let gradH : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  let hHat : Fin 1 → ℝ → Bool → ℝ := fun _ _ _ ↦ 1
  let gradHHat : Fin 1 → ℝ → Bool → ℝ := fun _ _ b ↦ if b then 1 else -1
  let st₀ : PenaltyIter ℝ 1 1 :=
    { w := 0
      v₁ := 0
      v₂ := quadPenaltyGrad 1 h gradH 0
      u₁ := fun _ ↦ 1
      u₂ := fun _ ↦ 1
      u := fun _ ↦ 11 / 10 }
  refine ⟨h, gradH, hHat, gradHHat, st₀, ?_⟩
  dsimp only
  set step := fun draw : StepDraw 1 1 1 1 Bool ↦
    penaltyStep 1 1 (1 / 5) (1 / 5) (1 / 3) 0
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
      hHat gradHHat st₀ draw
  have hcsb : ConstraintSmoothBounded 0 0 1 h gradH := by
    rw [constraintSmoothBounded_def]
    refine ⟨le_rfl, zero_le_one, fun _ _ _ ↦ by simp [h], fun _ ↦ ?_, fun _ _ ↦ by norm_num [h]⟩
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨le_rfl, fun w ↦ ?_, fun _ _ ↦ by simp [gradH]⟩
    exact hasFDerivAt_real_of_hasDerivAt (hasDerivAt_const w (1 : ℝ))
  have hevb : ∀ k : Fin 1, EstimatorVarianceBound μ 0 1 1 (h k) (gradH k) (hHat k)
      (gradHHat k) := fun _ ↦ by
    rw [estimatorVarianceBound_iff]
    refine ⟨le_rfl, zero_le_one, le_rfl,
      fun _ ↦ integrable_uniformOfFinset_univ _,
      fun _ ↦ integrable_uniformOfFinset_univ _,
      fun _ ↦ ?_, fun _ ↦ ?_,
      fun _ ↦ integrable_uniformOfFinset_univ _,
      fun _ ↦ integrable_uniformOfFinset_univ _,
      fun _ ↦ ?_, fun _ ↦ ?_⟩
    · dsimp only [μ]
      rw [integral_uniformOfFinset_univ]
      simp [h, hHat]
    · dsimp only [μ]
      rw [integral_uniformOfFinset_univ]
      simp [h, hHat]
    · dsimp only [μ]
      rw [integral_uniformOfFinset_univ]
      simp [gradH, gradHHat]
    · dsimp only [μ]
      rw [integral_uniformOfFinset_univ]
      simp [gradH, gradHHat]
  have hgradH0 : ∀ w : ℝ, quadPenaltyGrad 1 h gradH w = 0 := fun w ↦ by
    simp [quadPenaltyGrad_apply, jacobianLinComb_apply, gradH]
  have hd0 : ‖st₀.v₂ - quadPenaltyGrad 1 h gradH st₀.w‖ ^ 2 = 0 := by simp [st₀]
  refine ⟨hcsb, hevb, le_rfl, le_rfl, hd0, ?_⟩
  have hBc_eq : ∀ draw : StepDraw 1 1 1 1 Bool, draw.2.1.1 = {0} := fun draw ↦ by
    ext k
    simp [Subsingleton.elim k 0, mem_batchSubsets_one_one draw.2.1]
  have hw_eq : ∀ draw, (step draw).w = 0 := fun draw ↦ by simp [step, st₀]
  have hu_eq : ∀ draw, (step draw).u 0 = 27 / 25 := fun draw ↦ by
    dsimp only [step]
    rw [penaltyStep_u]
    simp only [mem_batchSubsets_one_one draw.2.1, ↓reduceIte, st₀, hHat]
    norm_num
  have hv2_sq : ∀ draw : StepDraw 1 1 1 1 Bool, ‖(step draw).v₂‖ ^ 2 = 121 / 900 := fun draw ↦ by
    dsimp only [step]
    rw [penaltyStep_v2, hBc_eq draw]
    have hv0 : st₀.v₂ = 0 := hgradH0 0
    rw [hv0]
    rcases draw.2.2 with _ | _ <;>
      · simp [st₀, gradHHat, Real.norm_eq_abs]
        norm_num
  have hint_w : (∫ draw, ‖(step draw).w - st₀.w‖ ^ 2 ∂ν) = 0 := by
    simp [hw_eq, st₀]
  have hint_gamma : (∫ draw, (1 : ℝ)⁻¹ * ∑ k : Fin 1, ‖(step draw).u k - h k (step draw).w‖ ^ 2
      ∂ν) = 4 / 625 := by
    have hc : ∀ draw, (1 : ℝ)⁻¹ * ∑ k : Fin 1, ‖(step draw).u k - h k (step draw).w‖ ^ 2 =
        4 / 625 := fun draw ↦ by
      simp only [Fin.sum_univ_one, hu_eq draw, h, Real.norm_eq_abs, sq_abs]
      norm_num
    simp_rw [hc]
    simp
  have hint_du : (∫ draw, ∑ k ∈ draw.2.1.1, ‖(step draw).u k - st₀.u k‖ ^ 2 ∂ν) = 1 / 2500 := by
    have hc : ∀ draw : StepDraw 1 1 1 1 Bool,
        (∑ k ∈ draw.2.1.1, ‖(step draw).u k - st₀.u k‖ ^ 2) = 1 / 2500 := fun draw ↦ by
      rw [hBc_eq draw]
      simp only [Finset.sum_singleton, hu_eq draw, st₀, Real.norm_eq_abs, sq_abs]
      norm_num
    simp_rw [hc]
    simp
  have hint_lhs : (∫ draw, ‖(step draw).v₂ - quadPenaltyGrad 1 h gradH (step draw).w‖ ^ 2 ∂ν) =
      121 / 900 := by
    have hc : ∀ draw, ‖(step draw).v₂ - quadPenaltyGrad 1 h gradH (step draw).w‖ ^ 2 =
        121 / 900 := fun draw ↦ by
      rw [hgradH0 (step draw).w, sub_zero]
      exact hv2_sq draw
    simp_rw [hc]
    simp
  rw [hd0, hint_w, hint_gamma, hint_du, hint_lhs]
  norm_num

end DiscrepancyLemma8

/-! ### 3. Discrepancy 3: Unscaled `β = 1 / (ε δ)` Unit-Constant `≤ ε` Claim -/

section DiscrepancyTheorem3

private noncomputable def thm3Score (w : ℝ) : ℝ :=
  Real.exp (-Real.arctan w)

private noncomputable def thm3ScoreGrad (w : ℝ) : ℝ :=
  -Real.exp (-Real.arctan w) * (1 + w ^ 2)⁻¹

private noncomputable def thm3Constraint (k : Fin 20) (w : ℝ) : ℝ :=
  if k.1 < 16 then Real.arctan w else -Real.arctan w

private noncomputable def thm3ConstraintGrad (k : Fin 20) (w : ℝ) : ℝ :=
  if k.1 < 16 then (1 + w ^ 2)⁻¹ else -(1 + w ^ 2)⁻¹

private lemma abs_arctan_le_two (w : ℝ) : |Real.arctan w| ≤ 2 := by
  rw [abs_le]
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan w],
    by linarith [Real.arctan_lt_pi_div_two w]⟩

private lemma hasDerivAt_thm3Score (w : ℝ) :
    HasDerivAt thm3Score (thm3ScoreGrad w) w :=
  (Real.hasDerivAt_arctan w).neg.exp.congr_deriv (by simp [thm3ScoreGrad, one_div])

private lemma inv_one_add_sq_lipschitz (x y : ℝ) :
    |(1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹| ≤ ‖x - y‖ := by
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hrew : (1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹ = (y - x) * (x + y) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
    field_simp
    ring
  rw [hrew, abs_div, abs_mul, abs_sub_comm, abs_of_pos (mul_pos hx hy), Real.norm_eq_abs,
    div_le_iff₀ (mul_pos hx hy)]
  have hpoly : |x + y| ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
    have h1 : |x + y| ≤ |x| + |y| := abs_add_le x y
    have h2 : |x| + |y| ≤ 1 + x ^ 2 + y ^ 2 := by
      nlinarith [sq_nonneg (|x| - 1 / 2), sq_nonneg (|y| - 1 / 2), sq_abs x, sq_abs y]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  nlinarith [abs_nonneg (x - y)]

private lemma scoreSmoothBounded_thm3Score :
    ScoreSmoothBounded (Real.exp 2) (2 * Real.exp 2) (Real.exp (-2)) (Real.exp 2)
      (fun _ : Fin 1 ↦ thm3Score) (fun _ : Fin 1 ↦ thm3Score)
      (fun _ : Fin 1 ↦ thm3ScoreGrad) (fun _ : Fin 1 ↦ thm3ScoreGrad) := by
  have hbdd : ∀ w : ℝ, Real.exp (-2) ≤ thm3Score w ∧ thm3Score w ≤ Real.exp 2 := fun w ↦ by
    have ha := abs_le.mp (abs_arctan_le_two w)
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  have hgrad_le : ∀ w : ℝ, |thm3ScoreGrad w| ≤ Real.exp 2 := fun w ↦ by
    have hinv : (1 + w ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg w])
    simp only [thm3ScoreGrad, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 1 + w ^ 2))]
    exact (mul_le_mul (hbdd w).2 hinv (by positivity) (Real.exp_pos _).le).trans_eq (mul_one _)
  have hlip := abs_sub_le_of_hasDerivAt_le hasDerivAt_thm3Score hgrad_le
  have hsm : TauCeti.HasLipschitzGrad (2 * Real.exp 2) thm3Score thm3ScoreGrad := by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by positivity,
      fun w ↦ hasFDerivAt_real_of_hasDerivAt (hasDerivAt_thm3Score w), fun x y ↦ ?_⟩
    have hsplit : thm3ScoreGrad x - thm3ScoreGrad y = -(thm3Score x - thm3Score y) *
        (1 + x ^ 2)⁻¹ - thm3Score y * ((1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹) := by
      simp only [thm3ScoreGrad, thm3Score]; ring
    have hinv_x : |(1 + x ^ 2)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
    rw [Real.norm_eq_abs, hsplit]
    calc |-(thm3Score x - thm3Score y) * (1 + x ^ 2)⁻¹ -
            thm3Score y * ((1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹)|
        ≤ |-(thm3Score x - thm3Score y) * (1 + x ^ 2)⁻¹| +
            |thm3Score y * ((1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹)| := abs_sub _ _
      _ = |thm3Score x - thm3Score y| * |(1 + x ^ 2)⁻¹| +
            |thm3Score y| * |(1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹| := by rw [abs_mul, abs_neg, abs_mul]
      _ ≤ (Real.exp 2 * ‖x - y‖) * 1 + Real.exp 2 * ‖x - y‖ := by
          refine add_le_add (mul_le_mul (hlip x y) hinv_x (abs_nonneg _) (by positivity)) ?_
          have hy_abs : |thm3Score y| = thm3Score y := abs_of_pos (Real.exp_pos (-Real.arctan y))
          rw [hy_abs]
          exact mul_le_mul (hbdd y).2 (inv_one_add_sq_lipschitz x y) (abs_nonneg _)
            (Real.exp_pos _).le
      _ = 2 * Real.exp 2 * ‖x - y‖ := by ring
  rw [scoreSmoothBounded_def]
  exact ⟨(Real.exp_pos _).le, Real.exp_pos _, Real.exp_le_exp.mpr (by norm_num),
    fun _ ↦ hlip, fun _ ↦ hlip, fun _ ↦ hsm, fun _ ↦ hsm, fun _ ↦ hbdd, fun _ ↦ hbdd⟩

private lemma constraintSmoothBounded_thm3Constraint :
    ConstraintSmoothBounded 1 1 2 thm3Constraint thm3ConstraintGrad := by
  have hatan_lip : ∀ x y : ℝ, |Real.arctan x - Real.arctan y| ≤ 1 * ‖x - y‖ :=
    abs_sub_le_of_hasDerivAt_le Real.hasDerivAt_arctan fun w ↦ by
      rw [one_div, abs_of_pos (inv_pos.mpr (by positivity : 0 < 1 + w ^ 2))]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg w])
  rw [constraintSmoothBounded_def]
  refine ⟨zero_le_one, by norm_num, fun k x y ↦ ?_, fun k ↦ ?_, fun k w ↦ ?_⟩
  · simp only [thm3Constraint]; split_ifs
    · exact hatan_lip x y
    · simpa only [neg_sub_neg, abs_sub_comm] using hatan_lip x y
  · refine TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
    · by_cases hk : k.1 < 16
      · rw [show thm3Constraint k = Real.arctan from funext fun z ↦ by simp [thm3Constraint, hk]]
        simp only [thm3ConstraintGrad, hk, ↓reduceIte]
        exact hasFDerivAt_real_of_hasDerivAt
          ((Real.hasDerivAt_arctan w).congr_deriv (by rw [one_div]))
      · rw [show thm3Constraint k = fun z ↦ -Real.arctan z from
          funext fun z ↦ by simp [thm3Constraint, hk]]
        simp only [thm3ConstraintGrad, hk, ↓reduceIte]
        exact hasFDerivAt_real_of_hasDerivAt
          ((Real.hasDerivAt_arctan w).neg.congr_deriv (by rw [one_div]))
    · simp only [thm3ConstraintGrad, Real.norm_eq_abs, one_mul]; split_ifs
      · simpa only [Real.norm_eq_abs] using inv_one_add_sq_lipschitz x y
      · simpa only [neg_sub_neg, abs_sub_comm, Real.norm_eq_abs] using inv_one_add_sq_lipschitz x y
  · simp only [thm3Constraint]; split_ifs
    · exact abs_arctan_le_two w
    · rw [abs_neg]; exact abs_arctan_le_two w

private lemma sum_fin20_lt16_ge16 (a b : ℝ) :
    (∑ k : Fin 20, if k.1 < 16 then a else b) = 16 * a + 4 * b := by
  have hc1 : (Finset.univ.filter (fun k : Fin 20 ↦ k.1 < 16)).card = 16 := by decide
  have hc2 : (Finset.univ.filter (fun k : Fin 20 ↦ ¬ k.1 < 16)).card = 4 := by decide
  have hs1 : ∑ k ∈ Finset.univ.filter (fun k : Fin 20 ↦ k.1 < 16),
      (if k.1 < 16 then a else b) = 16 * a := by
    rw [Finset.sum_congr rfl fun k hk ↦
      show (if k.1 < 16 then a else b) = a from by simp [(Finset.mem_filter.mp hk).2],
      Finset.sum_const, hc1, nsmul_eq_mul]; norm_num
  have hs2 : ∑ k ∈ Finset.univ.filter (fun k : Fin 20 ↦ ¬ k.1 < 16),
      (if k.1 < 16 then a else b) = 4 * b := by
    rw [Finset.sum_congr rfl fun k hk ↦
      show (if k.1 < 16 then a else b) = b from by simp [(Finset.mem_filter.mp hk).2],
      Finset.sum_const, hc2, nsmul_eq_mul]; norm_num
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 20 ↦ k.1 < 16), hs1, hs2]

private lemma thm3_norm_posPartVec (w : ℝ) :
    ‖posPartVec (fun k ↦ thm3Constraint k w)‖ =
      if 0 ≤ Real.arctan w then 4 * Real.arctan w else 2 * (-Real.arctan w) := by
  have hsq := norm_posPartVec_sq (fun k ↦ thm3Constraint k w)
  have hterm : ∀ k : Fin 20, max (thm3Constraint k w) 0 ^ 2 =
      if k.1 < 16 then max (Real.arctan w) 0 ^ 2 else max (-Real.arctan w) 0 ^ 2 := fun k ↦ by
    simp only [thm3Constraint]; split_ifs <;> rfl
  simp_rw [hterm] at hsq; rw [sum_fin20_lt16_ge16] at hsq
  by_cases ha : 0 ≤ Real.arctan w
  · simp only [ha, ↓reduceIte, max_eq_left ha, max_eq_right (by linarith : -Real.arctan w ≤ 0)]
      at hsq ⊢
    exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp (hsq.trans (by ring))
  · have ha_lt : Real.arctan w < 0 := not_le.mp ha
    simp only [ha, ↓reduceIte, max_eq_right ha_lt.le, max_eq_left (by linarith : 0 ≤
      -Real.arctan w)]
      at hsq ⊢
    exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp (hsq.trans (by ring))

private lemma thm3_jacobianLinComb_posPart (w : ℝ) :
    jacobianLinComb thm3ConstraintGrad w (fun k ↦ max (thm3Constraint k w) 0) =
      if 0 ≤ Real.arctan w then 16 * Real.arctan w * (1 + w ^ 2)⁻¹
      else 4 * Real.arctan w * (1 + w ^ 2)⁻¹ := by
  rw [jacobianLinComb_apply]
  have hterm : ∀ k : Fin 20, max (thm3Constraint k w) 0 • thm3ConstraintGrad k w =
      if k.1 < 16 then max (Real.arctan w) 0 * (1 + w ^ 2)⁻¹
      else -(max (-Real.arctan w) 0 * (1 + w ^ 2)⁻¹) := fun k ↦ by
    simp only [thm3Constraint, thm3ConstraintGrad, smul_eq_mul]; split_ifs <;> ring
  simp_rw [hterm]; rw [sum_fin20_lt16_ge16]
  by_cases ha : 0 ≤ Real.arctan w
  · simp only [ha, ↓reduceIte, max_eq_left ha, max_eq_right (by linarith : -Real.arctan w ≤
    0)]; ring
  · have ha_lt : Real.arctan w < 0 := not_le.mp ha
    simp only [ha, ↓reduceIte, max_eq_right ha_lt.le, max_eq_left (by linarith : 0 ≤
      -Real.arctan w)]
    ring

private lemma thm3_penalizedGrad_eq (w : ℝ) :
    penalizedGrad 1 10 (fun _ : Fin 1 ↦ thm3Score) (fun _ : Fin 1 ↦ thm3Score)
        (fun _ : Fin 1 ↦ thm3ScoreGrad) (fun _ : Fin 1 ↦ thm3ScoreGrad)
        thm3Constraint thm3ConstraintGrad w =
      if 0 ≤ Real.arctan w then (-2 + 8 * Real.arctan w) * (1 + w ^ 2)⁻¹
      else (-2 + 2 * Real.arctan w) * (1 + w ^ 2)⁻¹ := by
  have hcomp : compositionalGrad 1 (fun _ : Fin 1 ↦ thm3Score) (fun _ : Fin 1 ↦ thm3Score)
      (fun _ : Fin 1 ↦ thm3ScoreGrad) (fun _ : Fin 1 ↦ thm3ScoreGrad) w =
      -2 * (1 + w ^ 2)⁻¹ := by
    simp only [compositionalGrad_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, smul_eq_mul,
      thm3Score, thm3ScoreGrad]
    have hexp : Real.exp (-Real.arctan w) ≠ 0 := (Real.exp_pos _).ne'
    field_simp; ring
  rw [penalizedGrad_apply, hcomp, quadPenaltyGrad_apply, thm3_jacobianLinComb_posPart]
  simp only [Nat.cast_ofNat, smul_eq_mul]; split_ifs <;> ring

private lemma thm3_max_residual_gt_half (w : ℝ) :
    1 / 2 < max
      ‖penalizedGrad 1 10 (fun _ : Fin 1 ↦ thm3Score) (fun _ : Fin 1 ↦ thm3Score)
        (fun _ : Fin 1 ↦ thm3ScoreGrad) (fun _ : Fin 1 ↦ thm3ScoreGrad)
        thm3Constraint thm3ConstraintGrad w‖
      ‖posPartVec (fun k ↦ thm3Constraint k w)‖ := by
  by_cases hhi : 1 / 8 < Real.arctan w
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    rw [thm3_norm_posPartVec]; simp only [show 0 ≤ Real.arctan w by linarith, ↓reduceIte]; linarith
  · by_cases hlo : Real.arctan w < -1 / 4
    · refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rw [thm3_norm_posPartVec]; simp only [show ¬ 0 ≤
        Real.arctan w by linarith, ↓reduceIte]; linarith
    · push Not at hhi hlo
      have habs_atan : |Real.arctan w| < Real.arctan 1 := by
        rw [Real.arctan_one, abs_lt]; have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        exact ⟨by linarith, by linarith⟩
      have hw_lt1 : |w| < 1 := by
        rw [abs_lt] at habs_atan ⊢; rw [← Real.arctan_neg 1] at habs_atan
        exact ⟨Real.arctan_strictMono.lt_iff_lt.mp habs_atan.1,
          Real.arctan_strictMono.lt_iff_lt.mp habs_atan.2⟩
      have hw_sq : w ^ 2 < 1 := by simpa using sq_lt_sq.mpr (by simpa using hw_lt1 : |w| < |1|)
      have hpos_den : 0 < 1 + w ^ 2 := by positivity
      have hinv_gt : (1 / 2 : ℝ) < (1 + w ^ 2)⁻¹ := by
        rw [one_div]; exact inv_strictAnti₀ hpos_den (by linarith)
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      rw [thm3_penalizedGrad_eq, Real.norm_eq_abs]
      by_cases ha : 0 ≤ Real.arctan w
      · simp only [ha, ↓reduceIte]; rw [abs_mul, abs_of_pos (inv_pos.mpr hpos_den)]
        have hnum : 1 ≤ |-2 + 8 * Real.arctan w| := by rw [abs_of_nonpos (by linarith)]; linarith
        nlinarith
      · simp only [ha, ↓reduceIte]; rw [abs_mul, abs_of_pos (inv_pos.mpr hpos_den)]
        have hnum : 2 < |-2 + 2 * Real.arctan w| := by rw [abs_of_nonpos (by linarith)]; linarith
        nlinarith

/-- **Counterexample to the unscaled unit-constant `≤ ε` claim in Theorem 1**:
for $\varepsilon = 1/10$, $\delta = 1$, $\beta = 1 / (\varepsilon \delta) = 10$, $n_0 = 1$, and
$m = 20$:
1. `ScoreSmoothBounded`, `ConstraintSmoothBounded`, feasibility $h_k(0) = 0 \le 0$ at $w^0 = 0$,
   and `EstimatorVarianceBound` hold globally, and the Jacobian regularity condition holds with
   $\delta = 1$ on $[-1, 1]$.
2. With the proof's multiplier $\boldsymbol{\lambda}(w) = (\beta / m) [\mathbf{h}(w)]_+$, every
   $w \in \mathbb{R}$ satisfies $\max(\|\nabla F(w) + \nabla \mathbf{h}(w)
   \boldsymbol{\lambda}(w)\|, \|[\mathbf{h}(w)]_+\|) > 1/2 > \varepsilon$, so for every probability
   space $(\Omega, P)$ and measurable iterate $\hat{w} : \Omega \to \mathbb{R}$, the expected
   stationarity and feasibility residuals cannot both be $\le \varepsilon$.
3. At the exact stationary point $w^* = \tan(1/4) \in (0, 1)$ where $\nabla \Phi(w^*) = 0$, the
   feasibility violation equals $\|[\mathbf{h}(w^*)]_+\| = 1 = 10 \varepsilon > \varepsilon$
   independently of any multiplier $\boldsymbol{\lambda}$. -/
theorem unrepaired_theorem3_unit_constant_counterexample :
    let τ : ℝ := 1
    let ε : ℝ := 1 / 10
    let δ : ℝ := 1
    let β : ℝ := 1 / (ε * δ)
    let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin 1))
    let wStar : ℝ := Real.tan (1 / 4)
    ∃ (g₁ g₂ gradG₁ gradG₂ : Fin 1 → ℝ → ℝ) (h gradH : Fin 20 → ℝ → ℝ),
      let lamProof : ℝ → Fin 20 → ℝ := fun w k ↦ (β / (20 : ℝ)) * max (h k w) 0
      ScoreSmoothBounded (Real.exp 2) (2 * Real.exp 2) (Real.exp (-2)) (Real.exp 2)
        g₁ g₂ gradG₁ gradG₂ ∧
      ConstraintSmoothBounded 1 1 2 h gradH ∧
      (∀ k : Fin 20, h k 0 ≤ 0) ∧
      (∀ i, EstimatorVarianceBound μ 0 0 1 (g₁ i) (gradG₁ i)
        (fun w _ ↦ g₁ i w) (fun w _ ↦ gradG₁ i w)) ∧
      (∀ k, EstimatorVarianceBound μ 1 0 1 (h k) (gradH k)
        (fun w _ ↦ h k w) (fun w _ ↦ gradH k w)) ∧
      (∀ w : ℝ, |w| ≤ 1 →
        δ * ‖posPartVec (fun k ↦ h k w)‖ ≤
          ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖) ∧
      (∀ w : ℝ, ε < max
        ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ w +
          jacobianLinComb gradH w (lamProof w)‖
        ‖posPartVec (fun k ↦ h k w)‖) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (wHat : Ω → ℝ),
        Integrable (fun ω ↦ ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (wHat ω) +
          jacobianLinComb gradH (wHat ω) (lamProof (wHat ω))‖) P →
        Integrable (fun ω ↦ ‖posPartVec (fun k ↦ h k (wHat ω))‖) P →
        ¬ ((∫ ω, ‖compositionalGrad τ g₁ g₂ gradG₁ gradG₂ (wHat ω) +
              jacobianLinComb gradH (wHat ω) (lamProof (wHat ω))‖ ∂P ≤ ε) ∧
            (∫ ω, ‖posPartVec (fun k ↦ h k (wHat ω))‖ ∂P ≤ ε))) ∧
      (|wStar| ≤ 1 ∧
        penalizedGrad τ β g₁ g₂ gradG₁ gradG₂ h gradH wStar = 0 ∧
        ‖posPartVec (fun k ↦ h k wStar)‖ = 10 * ε) := by
  refine ⟨fun _ ↦ thm3Score, fun _ ↦ thm3Score,
    fun _ ↦ thm3ScoreGrad, fun _ ↦ thm3ScoreGrad,
    thm3Constraint, thm3ConstraintGrad, ?_⟩
  dsimp only
  have hβ_eq : (1 : ℝ) / ((1 / 10) * 1) = 10 := by norm_num
  have hlam_eq : ∀ w : ℝ,
      compositionalGrad 1 (fun _ : Fin 1 ↦ thm3Score) (fun _ : Fin 1 ↦ thm3Score)
          (fun _ : Fin 1 ↦ thm3ScoreGrad) (fun _ : Fin 1 ↦ thm3ScoreGrad) w +
        jacobianLinComb thm3ConstraintGrad w
          (fun k ↦ ((1 : ℝ) / ((1 / 10) * 1) / (20 : ℝ)) * max (thm3Constraint k w) 0) =
      penalizedGrad 1 10 (fun _ : Fin 1 ↦ thm3Score) (fun _ : Fin 1 ↦ thm3Score)
          (fun _ : Fin 1 ↦ thm3ScoreGrad) (fun _ : Fin 1 ↦ thm3ScoreGrad)
          thm3Constraint thm3ConstraintGrad w := fun w ↦ by
    rw [hβ_eq, penalizedGrad_apply, quadPenaltyGrad_apply, jacobianLinComb_apply,
      jacobianLinComb_apply, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  refine ⟨scoreSmoothBounded_thm3Score, constraintSmoothBounded_thm3Constraint,
    fun k ↦ by simp [thm3Constraint],
    fun _ ↦ deterministic_estimatorVarianceBound le_rfl le_rfl 1 le_rfl _ _,
    fun _ ↦ deterministic_estimatorVarianceBound zero_le_one le_rfl 1 le_rfl _ _,
    ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hw_sq : w ^ 2 ≤ 1 := by simpa using sq_le_sq.mpr (by simpa using hw : |w| ≤ |1|)
    have hinv_ge : (1 / 2 : ℝ) ≤ (1 + w ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity : 0 < 1 + w ^ 2) (by linarith)
    rw [thm3_norm_posPartVec, thm3_jacobianLinComb_posPart, Real.norm_eq_abs, one_mul]
    by_cases ha : 0 ≤ Real.arctan w
    · simp only [ha, ↓reduceIte]; rw [abs_of_nonneg (by positivity)]; nlinarith
    · simp only [ha, ↓reduceIte]
      have ha_lt : Real.arctan w < 0 := not_le.mp ha
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]; nlinarith
  · intro w; rw [hlam_eq w]
    exact (by norm_num : (1 / 10 : ℝ) < 1 / 2).trans (thm3_max_residual_gt_half w)
  · intro Ω _ P _ wHat hint₁ hint₂ ⟨hle₁, hle₂⟩
    let resF : Ω → ℝ := fun ω ↦
      ‖compositionalGrad 1 (fun _ : Fin 1 ↦ thm3Score) (fun _ : Fin 1 ↦ thm3Score)
          (fun _ : Fin 1 ↦ thm3ScoreGrad) (fun _ : Fin 1 ↦ thm3ScoreGrad) (wHat ω) +
        jacobianLinComb thm3ConstraintGrad (wHat ω)
          (fun k ↦ ((1 : ℝ) / ((1 / 10) * 1) / (20 : ℝ)) * max (thm3Constraint k (wHat ω)) 0)‖
    let resH : Ω → ℝ := fun ω ↦ ‖posPartVec (fun k ↦ thm3Constraint k (wHat ω))‖
    have hpt : ∀ ω : Ω, (1 / 2 : ℝ) ≤ resF ω + resH ω := fun ω ↦ by
      dsimp only [resF, resH]; rw [hlam_eq (wHat ω)]
      exact (thm3_max_residual_gt_half (wHat ω)).le.trans (max_le
        (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
    have hint_lo : (1 / 2 : ℝ) ≤ (∫ ω, resF ω ∂P) + (∫ ω, resH ω ∂P) := by
      rw [← integral_add hint₁ hint₂]
      calc (1 / 2 : ℝ) = ∫ _ : Ω, (1 / 2 : ℝ) ∂P := by simp
        _ ≤ ∫ ω : Ω, (resF ω + resH ω) ∂P :=
          integral_mono (integrable_const _) (hint₁.add hint₂) hpt
    dsimp only [resF, resH] at hint_lo; linarith
  · have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hatan_star : Real.arctan (Real.tan (1 / 4)) = 1 / 4 :=
      Real.arctan_tan (by linarith) (by linarith)
    have htan_nonneg : 0 ≤ Real.tan (1 / 4) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by norm_num) (by linarith)
    have htan_le1 : Real.tan (1 / 4) ≤ 1 :=
      (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by norm_num)
        (by linarith : Real.pi / 4 < Real.pi / 2)
        (by linarith : (1 / 4 : ℝ) < Real.pi / 4)).le.trans_eq Real.tan_pi_div_four
    refine ⟨abs_le.mpr ⟨by linarith, htan_le1⟩, ?_, ?_⟩
    · rw [hβ_eq, thm3_penalizedGrad_eq, hatan_star]; simp only [show (0 : ℝ) ≤ 1 / 4 by norm_num,
        ↓reduceIte]; ring
    · rw [thm3_norm_posPartVec, hatan_star]; simp only [show (0 : ℝ) ≤ 1 / 4 by norm_num,
        ↓reduceIte]; norm_num

end DiscrepancyTheorem3

end Papers.arxiv_2410_03955
