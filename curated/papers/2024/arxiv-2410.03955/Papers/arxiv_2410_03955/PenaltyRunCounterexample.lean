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

public import Papers.arxiv_2410_03955.Errata

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Algorithm-Level Counterexample to Unscaled Unit-Constant KKT Feasibility

This module constructs an Algorithm 1 (`penaltyRun`) trajectory counterexample under standard Lean
axioms showing that literal unit-constant penalty scaling $\beta = 1 / (\varepsilon \delta)$
(`paperBeta 1 ε δ`) with the Theorem 1 schedule (`paperTheta`, `paperGamma`, `paperEta`,
`paperIterations`) can satisfy Stationarity $\le \varepsilon$ while violating expected Feasibility
$\le \varepsilon$ along the entire trajectory.

## Main declarations

* `Papers.arxiv_2410_03955.unrepaired_theorem3_unit_constant_penaltyRun_counterexample`:
  exhibits a smooth bounded compositional-and-constraint problem satisfying `ScoreSmoothBounded`,
  `ConstraintSmoothBounded`, feasible initialization $h_k(w^0) \le 0$, exact deterministic
  `EstimatorVarianceBound` ($\sigma = 0$), and trajectory-wide Jacobian regularity with $\delta = 1$
  (satisfying $|w^t| \le 3/4 \le 1$ along every trajectory step) under `paperBeta 1 ε δ`
  ($\beta = 10$ at $\varepsilon = 1/10$, $\delta = 1$), whose uniformly time-averaged expected
  constraint violation strictly exceeds $\varepsilon$.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Theorem 1 (`\label{theorem}`, lines 826--834, 2084--2094) and Appendix B.3
    (`\label{proof_thm}`, lines 2269--2279):
    `unrepaired_theorem3_unit_constant_penaltyRun_counterexample`.

## Formalization notes

* Complements `unrepaired_theorem3_unit_constant_counterexample` in `Errata.lean` by verifying
  that the $O(\varepsilon)$ problem-constant feasibility prefactor is necessary not only at
  stationary points of $\Phi$ but also for the actual `penaltyRun` iterate distribution; see
  `Papers/arxiv_2410_03955/README.md`.
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

section PenaltyRunCounterexample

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

private lemma inv_one_add_sq_lipschitz (x y : ℝ) :
    |(1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹| ≤ ‖x - y‖ := by
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 < 1 + y ^ 2 := by positivity
  have hrew : (1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹ =
      (y - x) * (x + y) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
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

private lemma abs_arctan_le_two (w : ℝ) : |Real.arctan w| ≤ 2 := by
  rw [abs_le]
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan w],
    by linarith [Real.arctan_lt_pi_div_two w]⟩

private lemma mem_batchSubsets_one_one (B : BatchSubsets 1 1) : (0 : Fin 1) ∈ B.1 := by
  have hne : B.1.Nonempty := Finset.card_pos.mp (by rw [batchSubsets_card B]; exact zero_lt_one)
  obtain ⟨i, hi⟩ := hne
  simpa [Subsingleton.elim i 0] using hi

private lemma deterministic_estimatorVarianceBound {W Ξ : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [Fintype Ξ] [Nonempty Ξ] [MeasurableSpace Ξ]
    [DiscreteMeasurableSpace Ξ] {σ_val σ_grad : ℝ} (hσv : 0 ≤ σ_val) (hσg : 0 ≤ σ_grad)
    (b_inner : ℕ) (hb : 1 ≤ b_inner) (φ : W → ℝ) (grad : W → W) :
    EstimatorVarianceBound (Measure.uniformOfFinset (Finset.univ : Finset Ξ))
      σ_val σ_grad b_inner φ grad (fun w _ ↦ φ w) (fun w _ ↦ grad w) := by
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

private noncomputable def thm3RunScore (w : ℝ) : ℝ := 2 - (1 / 20) * Real.arctan w

private noncomputable def thm3RunScoreGrad (w : ℝ) : ℝ := -(1 / 20) * (1 + w ^ 2)⁻¹

private noncomputable def thm3RunG (_ : Fin 1) (w : ℝ) : ℝ := thm3RunScore w

private noncomputable def thm3RunGradG (_ : Fin 1) (w : ℝ) : ℝ := thm3RunScoreGrad w

private noncomputable def thm3RunConstraint (_ : Fin 1) (w : ℝ) : ℝ := 2 * Real.arctan w

private noncomputable def thm3RunConstraintGrad (_ : Fin 1) (w : ℝ) : ℝ := 2 * (1 + w ^ 2)⁻¹

private noncomputable def thm3RunInit : Unit → PenaltyIter ℝ 1 1 := fun _ ↦
  { w := 0
    v₁ := compositionalGrad 200 thm3RunG thm3RunG thm3RunGradG thm3RunGradG 0
    v₂ := 0
    u₁ := fun i ↦ thm3RunG i 0
    u₂ := fun i ↦ thm3RunG i 0
    u := fun k ↦ thm3RunConstraint k 0 }

private lemma hasDerivAt_arctan_affine (a b w : ℝ) :
    HasDerivAt (fun x ↦ a + b * Real.arctan x) (b * (1 + w ^ 2)⁻¹) w :=
  ((Real.hasDerivAt_arctan w).const_mul b).const_add a |>.congr_deriv (by rw [one_div])

private lemma scoreSmoothBounded_thm3RunScore :
    ScoreSmoothBounded (1 / 20) (1 / 20) (19 / 10) (21 / 10)
      thm3RunG thm3RunG thm3RunGradG thm3RunGradG := by
  have hd : ∀ w, HasDerivAt thm3RunScore (thm3RunScoreGrad w) w := fun w ↦ by
    rw [show thm3RunScore = fun x ↦ 2 + (-(1 / 20)) * Real.arctan x by
      ext x; simp [thm3RunScore]; ring]
    simpa [thm3RunScoreGrad] using hasDerivAt_arctan_affine 2 (-(1 / 20)) w
  have hgrad_le : ∀ w, |thm3RunScoreGrad w| ≤ 1 / 20 := fun w ↦ by
    have hinv : (1 + w ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg w])
    simp only [thm3RunScoreGrad, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20),
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 1 + w ^ 2))]; nlinarith
  have hlip := abs_sub_le_of_hasDerivAt_le hd hgrad_le
  have hsm : TauCeti.HasLipschitzGrad (1 / 20) thm3RunScore thm3RunScoreGrad :=
    TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun w ↦ hasFDerivAt_real_of_hasDerivAt (hd w),
      fun x y ↦ by
        rw [Real.norm_eq_abs, show thm3RunScoreGrad x - thm3RunScoreGrad y =
          -(1 / 20) * ((1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹) by simp [thm3RunScoreGrad]; ring,
          abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
        exact mul_le_mul_of_nonneg_left (inv_one_add_sq_lipschitz x y) (by norm_num)⟩
  have hbdd : ∀ w : ℝ, 19 / 10 ≤ thm3RunScore w ∧ thm3RunScore w ≤ 21 / 10 := fun w ↦ by
    have ha := abs_le.mp (abs_arctan_le_two w); simp only [thm3RunScore]; constructor <;> linarith
  rw [scoreSmoothBounded_def]
  exact ⟨by norm_num, by norm_num, by norm_num,
    fun _ ↦ hlip, fun _ ↦ hlip, fun _ ↦ hsm, fun _ ↦ hsm, fun _ ↦ hbdd, fun _ ↦ hbdd⟩

private lemma constraintSmoothBounded_thm3RunConstraint :
    ConstraintSmoothBounded 2 2 4 thm3RunConstraint thm3RunConstraintGrad := by
  have hd : ∀ k : Fin 1, ∀ w : ℝ, HasDerivAt (thm3RunConstraint k) (thm3RunConstraintGrad k w) w :=
    fun _ w ↦ by
      rw [show thm3RunConstraint _ = fun x ↦ 0 + 2 * Real.arctan x by
        ext x; simp [thm3RunConstraint]]
      simpa [thm3RunConstraintGrad] using hasDerivAt_arctan_affine 0 2 w
  have hgrad_le : ∀ k : Fin 1, ∀ w : ℝ, |thm3RunConstraintGrad k w| ≤ 2 := fun _ w ↦ by
    have hinv : (1 + w ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg w])
    simp only [thm3RunConstraintGrad, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 1 + w ^ 2))]; nlinarith
  have hlip := fun k ↦ abs_sub_le_of_hasDerivAt_le (hd k) (hgrad_le k)
  have hsm : ∀ k : Fin 1,
      TauCeti.HasLipschitzGrad 2 (thm3RunConstraint k) (thm3RunConstraintGrad k) := fun k ↦
    TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun w ↦ hasFDerivAt_real_of_hasDerivAt (hd k w),
      fun x y ↦ by
        rw [Real.norm_eq_abs, show thm3RunConstraintGrad k x - thm3RunConstraintGrad k y =
          2 * ((1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹) by simp [thm3RunConstraintGrad]; ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_left (inv_one_add_sq_lipschitz x y) (by norm_num)⟩
  have hbdd : ∀ k : Fin 1, ∀ w : ℝ, |thm3RunConstraint k w| ≤ 4 := fun _ w ↦ by
    simp only [thm3RunConstraint, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_arctan_le_two w]
  rw [constraintSmoothBounded_def]; exact ⟨by norm_num, by norm_num, hlip, hsm, hbdd⟩

private lemma thm3Run_arctan_ge_two_fifths {w : ℝ} (hw : 1 / 2 ≤ w) : 2 / 5 ≤ Real.arctan w := by
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ (1 + x ^ 2)⁻¹)
    (by norm_num : (0 : ℝ) < 1 / 2) Real.continuous_arctan.continuousOn
    (fun x _ ↦ (Real.hasDerivAt_arctan x).congr_deriv (by rw [one_div]))
  have hc_sq : c ^ 2 ≤ 1 / 4 := by nlinarith [hc.1, hc.2]
  have hslope : 4 / 5 ≤ (1 + c ^ 2)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  rw [hc_eq, Real.arctan_zero, sub_zero, sub_zero] at hslope
  exact (by linarith : 2 / 5 ≤ Real.arctan (1 / 2)).trans (Real.arctan_mono hw)

private lemma thm3Run_arctan_le_neg_one_twentyfourth {w : ℝ} (hw : w ≤ -1 / 12) :
    Real.arctan w ≤ -(1 / 24) := by
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ (1 + x ^ 2)⁻¹)
    (by norm_num : (-1 / 12 : ℝ) < 0) Real.continuous_arctan.continuousOn
    (fun x _ ↦ (Real.hasDerivAt_arctan x).congr_deriv (by rw [one_div]))
  have hc_sq : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
  have hslope : 1 / 2 ≤ (1 + c ^ 2)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  rw [hc_eq, Real.arctan_zero, zero_sub, zero_sub] at hslope
  exact (Real.arctan_mono hw).trans (by linarith)

private lemma thm3Run_norm_posPartVec (w : ℝ) :
    ‖posPartVec (fun k ↦ thm3RunConstraint k w)‖ = max (2 * Real.arctan w) 0 := by
  have hsq := norm_posPartVec_sq (fun k ↦ thm3RunConstraint k w)
  simp only [Fin.sum_univ_one, thm3RunConstraint] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (le_max_right _ _)).mp hsq

private lemma thm3Run_penalizedGrad_eq (w : ℝ) :
    penalizedGrad 200 10 thm3RunG thm3RunG thm3RunGradG thm3RunGradG
        thm3RunConstraint thm3RunConstraintGrad w =
      (-20 / (2 - (1 / 20) * Real.arctan w) + 40 * max (Real.arctan w) 0) * (1 + w ^ 2)⁻¹ := by
  rw [penalizedGrad_apply, compositionalGrad_apply, quadPenaltyGrad_apply, jacobianLinComb_apply]
  simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, div_one, smul_eq_mul,
    thm3RunG, thm3RunGradG, thm3RunScore, thm3RunScoreGrad, thm3RunConstraint,
      thm3RunConstraintGrad]
  rcases le_or_gt (Real.arctan w) 0 with ha | ha
  · rw [max_eq_right ha, max_eq_right (by linarith : 2 * Real.arctan w ≤ 0)]; ring
  · rw [max_eq_left ha.le, max_eq_left (by linarith : 0 ≤ 2 * Real.arctan w)]; ring

private lemma thm3Run_residual_sum_ge {w : ℝ} (hw : |w| ≤ 1) :
    9 / 20 ≤ ‖penalizedGrad 200 10 thm3RunG thm3RunG thm3RunGradG thm3RunGradG
        thm3RunConstraint thm3RunConstraintGrad w‖ +
      ‖posPartVec (fun k ↦ thm3RunConstraint k w)‖ := by
  have hw_sq : w ^ 2 ≤ 1 := by simpa using sq_le_sq.mpr (by simpa using hw : |w| ≤ |1|)
  have hpos_den : 0 < 1 + w ^ 2 := by positivity
  have hinv_ge : (1 / 2 : ℝ) ≤ (1 + w ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ hpos_den (by linarith)
  have ha_bd := abs_le.mp (abs_arctan_le_two w)
  have hden_pos : 0 < 2 - (1 / 20) * Real.arctan w := by linarith
  by_cases hhi : 9 / 40 < Real.arctan w
  · rw [thm3Run_norm_posPartVec]
    linarith [le_max_left (2 * Real.arctan w) 0, norm_nonneg (penalizedGrad 200 10 thm3RunG thm3RunG
      thm3RunGradG thm3RunGradG thm3RunConstraint thm3RunConstraintGrad w)]
  · push Not at hhi
    have hgrad_ge : 9 / 20 ≤ ‖penalizedGrad 200 10 thm3RunG thm3RunG thm3RunGradG thm3RunGradG
        thm3RunConstraint thm3RunConstraintGrad w‖ := by
      rw [thm3Run_penalizedGrad_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos_den)]
      by_cases ha : 0 ≤ Real.arctan w
      · have hfrac : 10 ≤ 20 / (2 - (1 / 20) * Real.arctan w) := by
          rw [le_div_iff₀ hden_pos]; linarith
        have hnum_le : -20 / (2 - (1 / 20) * Real.arctan w) + 40 * max (Real.arctan w) 0 ≤ -1 := by
          rw [max_eq_left ha, neg_div]; linarith
        rw [abs_of_nonpos (by linarith)]; nlinarith
      · have ha_lt : Real.arctan w < 0 := not_le.mp ha
        have hfrac : 200 / 21 ≤ 20 / (2 - (1 / 20) * Real.arctan w) := by
          rw [le_div_iff₀ hden_pos]; linarith
        have hnum_le : -20 / (2 - (1 / 20) * Real.arctan w) + 40 * max (Real.arctan w) 0 ≤
            -(200 / 21) := by rw [max_eq_right ha_lt.le, mul_zero, add_zero, neg_div]; linarith
        rw [abs_of_nonpos (by linarith)]; nlinarith
    linarith [norm_nonneg (posPartVec (fun k ↦ thm3RunConstraint k w))]

private lemma thm3Run_step_invariant {θ γ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 3)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 5) (hη0 : 0 < η) (hηθ : 960 * η ≤ θ) (hηγ : 3200 * η ≤ γ)
    {w v₁ v₂ u u₁ u₂ wNext v₁Next v₂Next uNext : ℝ}
    (hv1 : -200 / 19 ≤ v₁ ∧ v₁ ≤ 0) (hv2 : 0 ≤ v₂ ∧ v₂ ≤ 80)
    (hu_bd : |u| ≤ 4) (hu_err : |u - thm3RunConstraint 0 w| ≤ 1 / 20)
    (hz : -1 / 4 ≤ w - (η / θ) * (v₁ + v₂) ∧ w - (η / θ) * (v₁ + v₂) ≤ 2 / 3)
    (hu1_bd : u₁ ∈ Set.Icc (19 / 10 : ℝ) (21 / 10))
    (hu2_bd : u₂ ∈ Set.Icc (19 / 10 : ℝ) (21 / 10))
    (hwNext : wNext = w - η * (v₁ + v₂))
    (hv1Next : v₁Next = (1 - θ) * v₁ + θ *
      ((200 / u₁) * thm3RunGradG 0 wNext + (200 / u₂) * thm3RunGradG 0 wNext))
    (hv2Next : v₂Next = (1 - θ) * v₂ + θ * (10 * max u 0 * thm3RunConstraintGrad 0 wNext))
    (huNext : uNext = (1 - γ) * u + γ * thm3RunConstraint 0 wNext) :
    (-200 / 19 ≤ v₁Next ∧ v₁Next ≤ 0) ∧ (0 ≤ v₂Next ∧ v₂Next ≤ 80) ∧ |uNext| ≤ 4 ∧
      |uNext - thm3RunConstraint 0 wNext| ≤ 1 / 20 ∧
      (-1 / 4 ≤ wNext - (η / θ) * (v₁Next + v₂Next) ∧
        wNext - (η / θ) * (v₁Next + v₂Next) ≤ 2 / 3) ∧ |wNext| ≤ 3 / 4 := by
  let G₁ := (200 / u₁) * thm3RunGradG 0 wNext + (200 / u₂) * thm3RunGradG 0 wNext
  let G₂ := 10 * max u 0 * thm3RunConstraintGrad 0 wNext
  have hηθ_div : η / θ ≤ 1 / 960 := (div_le_iff₀ hθ0).mpr (by linarith)
  have hinv_pos : 0 < (1 + wNext ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hinv_le1 : (1 + wNext ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg wNext])
  have hG1_eq : G₁ = -(10 / u₁ + 10 / u₂) * (1 + wNext ^ 2)⁻¹ := by
    dsimp only [G₁, thm3RunGradG, thm3RunScoreGrad]; ring
  have hG1_lo_fac : -(200 / 19 : ℝ) * (1 + wNext ^ 2)⁻¹ ≤ G₁ := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 10) (by norm_num) hu1_bd.1
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 10) (by norm_num) hu2_bd.1
    rw [hG1_eq]; nlinarith only [h1, h2, hinv_pos]
  have hG1_lo : -(200 / 19 : ℝ) ≤ G₁ := by nlinarith only [hG1_lo_fac, hinv_le1]
  have hG1_neg : G₁ < 0 := by
    have : 0 < 10 / u₁ + 10 / u₂ := add_pos (div_pos (by norm_num) (by linarith [hu1_bd.1]))
      (div_pos (by norm_num) (by linarith [hu2_bd.1]))
    rw [hG1_eq]; nlinarith only [this, hinv_pos]
  have hG2_eq : G₂ = 20 * max u 0 * (1 + wNext ^ 2)⁻¹ := by
    dsimp only [G₂, thm3RunConstraintGrad]; ring
  have hG2_nn : 0 ≤ G₂ := by
    rw [hG2_eq]; exact mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hinv_pos.le
  have hmax_u_le : max u 0 ≤ 4 := max_le (le_trans (le_abs_self _) hu_bd) (by norm_num)
  have hG2_le : G₂ ≤ 80 := by
    rw [hG2_eq]; nlinarith only [le_max_right u 0, hmax_u_le, hinv_pos, hinv_le1]
  have hv1Next_bd : -200 / 19 ≤ v₁Next ∧ v₁Next ≤ 0 := by
    change v₁Next = (1 - θ) * v₁ + θ * G₁ at hv1Next; rw [hv1Next]
    exact ⟨by nlinarith only [hθ0, hθ1, hv1.1, hG1_lo], by nlinarith only [hθ0, hθ1, hv1.2,
      hG1_neg]⟩
  have hv2Next_bd : 0 ≤ v₂Next ∧ v₂Next ≤ 80 := by
    change v₂Next = (1 - θ) * v₂ + θ * G₂ at hv2Next; rw [hv2Next]
    exact ⟨by nlinarith only [hθ0, hθ1, hv2.1, hG2_nn], by nlinarith only [hθ0, hθ1, hv2.2, hG2_le]⟩
  have hv_abs : |v₁ + v₂| ≤ 80 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hvNext_abs : |v₁Next + v₂Next| ≤ 80 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hhNext_bd : |thm3RunConstraint 0 wNext| ≤ 4 := by
    simp only [thm3RunConstraint, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_arctan_le_two wNext]
  have huNext_bd : |uNext| ≤ 4 := by
    rw [huNext]
    calc |(1 - γ) * u + γ * thm3RunConstraint 0 wNext|
        ≤ (1 - γ) * |u| + γ * |thm3RunConstraint 0 wNext| := by
          simpa only [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - γ), abs_of_nonneg hγ0.le]
            using abs_add_le ((1 - γ) * u) (γ * thm3RunConstraint 0 wNext)
      _ ≤ 4 := by nlinarith only [hu_bd, hhNext_bd, hγ0, hγ1]
  have hstep_norm : |w - wNext| ≤ 80 * η := by
    rw [show w - wNext = η * (v₁ + v₂) by linarith, abs_mul, abs_of_pos hη0]
    exact (mul_le_mul_of_nonneg_left hv_abs hη0.le).trans_eq (mul_comm _ _)
  have hcon_lip : |thm3RunConstraint 0 w - thm3RunConstraint 0 wNext| ≤ (1 / 20 : ℝ) * γ := by
    rcases (constraintSmoothBounded_def _ _ _ _ _).mp constraintSmoothBounded_thm3RunConstraint
      with ⟨_, _, hlip, _, _⟩
    have h1 := hlip 0 w wNext; rw [Real.norm_eq_abs] at h1; nlinarith only [h1, hstep_norm, hηγ]
  have huNext_err : |uNext - thm3RunConstraint 0 wNext| ≤ 1 / 20 := by
    rw [show uNext - thm3RunConstraint 0 wNext = (1 - γ) * (u - thm3RunConstraint 0 wNext) by
      rw [huNext]; ring, abs_mul, abs_of_nonneg (by linarith)]
    have hle_sum : |u - thm3RunConstraint 0 wNext| ≤ 1 / 20 + (1 / 20) * γ := by
      linarith [abs_sub_le u (thm3RunConstraint 0 w) (thm3RunConstraint 0 wNext)]
    nlinarith only [mul_le_mul_of_nonneg_left hle_sum (by linarith : 0 ≤ 1 - γ), sq_nonneg γ]
  have hzNext_eq : wNext - (η / θ) * (v₁Next + v₂Next) =
      (w - (η / θ) * (v₁ + v₂)) - η * (G₁ + G₂) := by
    change v₁Next = (1 - θ) * v₁ + θ * G₁ at hv1Next
    change v₂Next = (1 - θ) * v₂ + θ * G₂ at hv2Next
    rw [hwNext, hv1Next, hv2Next]; field_simp; ring
  have hmom_bd : ∀ a : ℝ, |a| ≤ 80 → |(η / θ) * a| ≤ 1 / 12 := fun a ha ↦ by
    rw [abs_mul, abs_of_pos (div_pos hη0 hθ0)]
    exact (mul_le_mul hηθ_div ha (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rcases abs_le.mp (hmom_bd _ hv_abs) with ⟨hmom_lo, hmom_hi⟩
  have hzNext_hi : wNext - (η / θ) * (v₁Next + v₂Next) ≤ 2 / 3 := by
    rw [hzNext_eq]
    by_cases hz_mid : w - (η / θ) * (v₁ + v₂) ≤ 7 / 12
    · nlinarith only [hz_mid, hη0, hηθ, hθ1, hG1_lo, hG2_nn]
    · push Not at hz_mid
      have harctan_ge := thm3Run_arctan_ge_two_fifths (by linarith : 1 / 2 ≤ w)
      have hu_ge : 3 / 4 ≤ u := by
        have h1 := (abs_le.mp hu_err).1; simp only [thm3RunConstraint] at h1; linarith
      have hG2_ge : 15 * (1 + wNext ^ 2)⁻¹ ≤ G₂ := by
        rw [hG2_eq, max_eq_left (by linarith)]; nlinarith only [hu_ge, hinv_pos]
      nlinarith only [hz.2, hη0, hG1_lo_fac, hG2_ge, hinv_pos]
  have hzNext_lo : -1 / 4 ≤ wNext - (η / θ) * (v₁Next + v₂Next) := by
    rw [hzNext_eq]
    by_cases hz_mid : -1 / 6 ≤ w - (η / θ) * (v₁ + v₂)
    · nlinarith only [hz_mid, hη0, hηθ, hθ1, hG1_neg, hG2_le]
    · push Not at hz_mid
      have harctan_le := thm3Run_arctan_le_neg_one_twentyfourth (by linarith : w ≤ -1 / 12)
      have hu_le0 : u ≤ 0 := by
        have h1 := (abs_le.mp hu_err).2; simp only [thm3RunConstraint] at h1; linarith
      have hG2_zero : G₂ = 0 := by rw [hG2_eq, max_eq_right hu_le0, mul_zero, zero_mul]
      nlinarith only [hz.1, hη0, hG1_neg, hG2_zero]
  rcases abs_le.mp (hmom_bd _ hvNext_abs) with ⟨hmom_new_lo, hmom_new_hi⟩
  exact ⟨hv1Next_bd, hv2Next_bd, huNext_bd, huNext_err,
    ⟨hzNext_lo, hzNext_hi⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma thm3Run_trajectory_bounds {θ γ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 3)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 5) (hη0 : 0 < η) (hηθ : 960 * η ≤ θ) (hηγ : 3200 * η ≤ γ) :
    ∀ (t : ℕ) (hist : Hist Unit (StepDraw 1 1 1 1 Unit) t),
      let st := penaltyRun (b₀ := 1) (bc := 1) 200 10 γ γ θ η
        (fun i w _ ↦ thm3RunG i w) (fun i w _ ↦ thm3RunG i w)
        (fun i w _ ↦ thm3RunGradG i w) (fun i w _ ↦ thm3RunGradG i w)
        (fun k w _ ↦ thm3RunConstraint k w) (fun k w _ ↦ thm3RunConstraintGrad k w)
        thm3RunInit t hist
      (-200 / 19 ≤ st.v₁ ∧ st.v₁ ≤ 0) ∧ (0 ≤ st.v₂ ∧ st.v₂ ≤ 80) ∧ |st.u 0| ≤ 4 ∧
      |st.u 0 - thm3RunConstraint 0 st.w| ≤ 1 / 20 ∧
      (-1 / 4 ≤ st.w - (η / θ) * (st.v₁ + st.v₂) ∧
        st.w - (η / θ) * (st.v₁ + st.v₂) ≤ 2 / 3) ∧ |st.w| ≤ 3 / 4 := by
  have hg_mem : ∀ w : ℝ, thm3RunG 0 w ∈ Set.Icc (19 / 10 : ℝ) (21 / 10) := fun w ↦ by
    have ha := abs_le.mp (abs_arctan_le_two w); simp only [thm3RunG,
      thm3RunScore]; constructor <;> linarith
  have hu₁_mem := penaltyRun_u1_mem_Icc (Ω₀ := Unit) (Ξ := Unit) (b₀ := 1) (bc := 1) (τ := 200)
    (β := 10) (γ₁ := γ) (γ₂ := γ) (θ := θ) (η := η) (by linarith) (by linarith)
    (gHat₁ := fun i w _ ↦ thm3RunG i w) (gHat₂ := fun i w _ ↦ thm3RunG i w)
    (gradGHat₁ := fun i w _ ↦ thm3RunGradG i w) (gradGHat₂ := fun i w _ ↦ thm3RunGradG i w)
    (hHat := fun k w _ ↦ thm3RunConstraint k w) (gradHHat := fun k w _ ↦ thm3RunConstraintGrad k w)
    (init := thm3RunInit) (fun _ i ↦ by simpa [thm3RunInit, Subsingleton.elim i 0] using hg_mem 0)
    (fun i w _ ↦ by simpa [Subsingleton.elim i 0] using hg_mem w)
  have hu₂_mem := penaltyRun_u2_mem_Icc (Ω₀ := Unit) (Ξ := Unit) (b₀ := 1) (bc := 1) (τ := 200)
    (β := 10) (γ₁ := γ) (γ₂ := γ) (θ := θ) (η := η) (by linarith) (by linarith)
    (gHat₁ := fun i w _ ↦ thm3RunG i w) (gHat₂ := fun i w _ ↦ thm3RunG i w)
    (gradGHat₁ := fun i w _ ↦ thm3RunGradG i w) (gradGHat₂ := fun i w _ ↦ thm3RunGradG i w)
    (hHat := fun k w _ ↦ thm3RunConstraint k w) (gradHHat := fun k w _ ↦ thm3RunConstraintGrad k w)
    (init := thm3RunInit) (fun _ i ↦ by simpa [thm3RunInit, Subsingleton.elim i 0] using hg_mem 0)
    (fun i w _ ↦ by simpa [Subsingleton.elim i 0] using hg_mem w)
  have hηθ_div : η / θ ≤ 1 / 960 := (div_le_iff₀ hθ0).mpr (by linarith)
  intro t
  induction t with
  | zero =>
      intro ω₀; dsimp only; rw [penaltyRun_zero]
      have hv1_0 : thm3RunInit ω₀ =
          { w := 0, v₁ := -10, v₂ := 0, u₁ := fun _ ↦ 2, u₂ := fun _ ↦ 2, u := fun _ ↦ 0 } := by
        simp only [thm3RunInit, compositionalGrad_apply, Fin.sum_univ_one, Nat.cast_one, inv_one,
          smul_eq_mul, thm3RunG, thm3RunGradG, thm3RunScore, thm3RunScoreGrad, thm3RunConstraint,
          Real.arctan_zero]
        congr 1 <;> [norm_num; (funext _; norm_num); (funext _; norm_num); (funext _; norm_num)]
      rw [hv1_0]; simp only [thm3RunConstraint, Real.arctan_zero, mul_zero, sub_zero, abs_zero]
      rcases abs_le.mp (by rw [add_zero, abs_mul, abs_neg, abs_of_pos (div_pos hη0 hθ0),
        abs_of_pos (by norm_num)]; nlinarith : |(η / θ) * (-10 + 0)| ≤ 1 / 12) with ⟨hlo, hhi⟩
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩, by norm_num, by norm_num,
        ⟨by linarith, by linarith⟩, by norm_num⟩
  | succ t ih =>
      rintro ⟨hist, draw⟩; dsimp only
      set run := penaltyRun (b₀ := 1) (bc := 1) 200 10 γ γ θ η
        (fun i w _ ↦ thm3RunG i w) (fun i w _ ↦ thm3RunG i w)
        (fun i w _ ↦ thm3RunGradG i w) (fun i w _ ↦ thm3RunGradG i w)
        (fun k w _ ↦ thm3RunConstraint k w) (fun k w _ ↦ thm3RunConstraintGrad k w) thm3RunInit
      set st := run t hist; set stNext := run (t + 1) (hist, draw)
      rcases ih hist with ⟨hv1, hv2, hu_bd, hu_err, hz, _⟩
      have hB_eq : draw.1.1 = {0} := by
        ext i; simp [Subsingleton.elim i 0, mem_batchSubsets_one_one draw.1]
      have hBc_eq : draw.2.1.1 = {0} := by
        ext k; simp [Subsingleton.elim k 0, mem_batchSubsets_one_one draw.2.1]
      have hwNext_eq : stNext.w = st.w - η * (st.v₁ + st.v₂) := by
        dsimp only [stNext, run]; rw [penaltyRun_succ, penaltyStep_w]; rfl
      have hv1Next_eq : stNext.v₁ = (1 - θ) * st.v₁ + θ *
          ((200 / st.u₁ 0) * thm3RunGradG 0 stNext.w +
            (200 / st.u₂ 0) * thm3RunGradG 0 stNext.w) := by
        have hw' := hwNext_eq; dsimp only [st, run] at hw'
        dsimp only [stNext, run]; rw [penaltyRun_succ, penaltyStep_v1, hB_eq, penaltyStep_w]
        simp only [Finset.sum_singleton, Nat.cast_one, inv_one, smul_eq_mul, one_mul]
        rw [← hw']
      have hv2Next_eq : stNext.v₂ = (1 - θ) * st.v₂ + θ *
          (10 * max (st.u 0) 0 * thm3RunConstraintGrad 0 stNext.w) := by
        have hw' := hwNext_eq; dsimp only [st, run] at hw'
        dsimp only [stNext, run]; rw [penaltyRun_succ, penaltyStep_v2, hBc_eq, penaltyStep_w]
        simp only [Finset.sum_singleton, Nat.cast_one, inv_one, smul_eq_mul, one_mul, mul_assoc]
        rw [← hw']
      have huNext_eq : stNext.u 0 = (1 - γ) * st.u 0 + γ * thm3RunConstraint 0 stNext.w := by
        have hw' := hwNext_eq; dsimp only [st, run] at hw'
        dsimp only [stNext, run]; rw [penaltyRun_succ, penaltyStep_u, penaltyStep_w]
        simp only [mem_batchSubsets_one_one draw.2.1, ↓reduceIte, smul_eq_mul]
        rw [← hw']
      exact thm3Run_step_invariant hθ0 hθ1 hγ0 hγ1 hη0 hηθ hηγ hv1 hv2 hu_bd hu_err hz
        (hu₁_mem t hist 0) (hu₂_mem t hist 0) hwNext_eq hv1Next_eq hv2Next_eq huNext_eq

/-- **Algorithm-level counterexample to the unscaled unit-constant `≤ ε` claim in Theorem 1**:
for $\varepsilon = 1/10$, $\delta = 1$, and the literal unit-constant
penalty $\beta = 1 / (\varepsilon \delta) = 10$ (`paperBeta 1 ε δ`) together with the Theorem 1
hyperparameter schedule (`paperTheta`, `paperGamma`, `paperEta`, `paperIterations`), there exists
a smooth bounded problem satisfying `ScoreSmoothBounded`, `ConstraintSmoothBounded`, feasible
initialization $h_k(w^0) \le 0$, `EstimatorVarianceBound` ($\sigma = 0$), and trajectory-wide
Jacobian regularity $\delta \|[\mathbf{h}(w)]_+\| \le \|\nabla \mathbf{h}(w) [\mathbf{h}(w)]_+\|$
(in fact $|w^t| \le 3/4 \le 1$ along every trajectory), whose Algorithm 1 (`penaltyRun`) iterates
have uniformly time-averaged expected constraint violation strictly greater than $\varepsilon$. -/
theorem unrepaired_theorem3_unit_constant_penaltyRun_counterexample :
    let τ : ℝ := 200; let ε : ℝ := 1 / 10; let δ : ℝ := 1
    let L_g : ℝ := 1 / 20; let L_dg : ℝ := 1 / 20; let c_g : ℝ := 19 / 10; let C_g : ℝ := 21 / 10
    let L_h : ℝ := 2; let L_dh : ℝ := 2; let C_h : ℝ := 4
    let σ_g : ℝ := 0; let σ_dg : ℝ := 0; let σ_h : ℝ := 0; let σ_dh : ℝ := 0
    let μ₀ := Measure.uniformOfFinset (Finset.univ : Finset Unit)
    let μ := Measure.uniformOfFinset (Finset.univ : Finset Unit)
    let β := paperBeta 1 ε δ
    let θ := paperTheta 1 1 1 1 1 τ L_g c_g L_h C_h σ_dg σ_dh 1 ε δ
    let γ := paperGamma 1 1 1 1 1 1 1 τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh 1 ε δ
    let η := paperEta 1 1 1 1 1 1 1 τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh 1 ε δ
    ∃ (g₁ g₂ gradG₁ gradG₂ : Fin 1 → ℝ → ℝ) (h gradH : Fin 1 → ℝ → ℝ)
      (init : Unit → PenaltyIter ℝ 1 1),
      let gHat₁ : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ g₁ i w
      let gHat₂ : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ g₂ i w
      let gradGHat₁ : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ gradG₁ i w
      let gradGHat₂ : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ gradG₂ i w
      let hHat : Fin 1 → ℝ → Unit → ℝ := fun k w _ ↦ h k w
      let gradHHat : Fin 1 → ℝ → Unit → ℝ := fun k w _ ↦ gradH k w
      let initVarF := ∫ ω₀, gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀) ∂μ₀
      let T := paperIterations 1 1 1 1 1 1 1
        τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh 1 ε δ initVarF
      let ν := stepMeasure 1 1 1 1 μ
      let run := penaltyRun (b₀ := 1) (bc := 1)
        τ β γ γ θ η gHat₁ gHat₂ gradGHat₁ gradGHat₂ hHat gradHHat init
      β = 1 / (ε * δ) ∧
      ScoreSmoothBounded L_g L_dg c_g C_g g₁ g₂ gradG₁ gradG₂ ∧
      ConstraintSmoothBounded L_h L_dh C_h h gradH ∧
      (∀ ω₀ k, h k (init ω₀).w ≤ 0) ∧ (∀ ω₀, (init ω₀).v₂ = 0) ∧
      (∀ ω₀ k, (init ω₀).u k = h k (init ω₀).w) ∧
      (∀ ω₀ i, (init ω₀).u₁ i ∈ Set.Icc c_g C_g) ∧ (∀ ω₀ i, (init ω₀).u₂ i ∈ Set.Icc c_g C_g) ∧
      MeasurablePenaltyIter init ∧
      Integrable (fun ω₀ ↦ gradVarF τ g₁ g₂ gradG₁ gradG₂ (init ω₀)) μ₀ ∧
      (∀ i, EstimatorVarianceBound μ σ_g σ_dg 1 (g₁ i) (gradG₁ i) (gHat₁ i) (gradGHat₁ i)) ∧
      (∀ i, EstimatorVarianceBound μ σ_g σ_dg 1 (g₂ i) (gradG₂ i) (gHat₂ i) (gradGHat₂ i)) ∧
      (∀ k, EstimatorVarianceBound μ σ_h σ_dh 1 (h k) (gradH k) (hHat k) (gradHHat k)) ∧
      (∀ w : ℝ, |w| ≤ 1 →
        δ * ‖posPartVec (fun k ↦ h k w)‖ ≤ ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖) ∧
      (∀ (t : Fin T) (ω : Hist Unit (StepDraw 1 1 1 1 Unit) (t.1 + 1)),
        δ * ‖posPartVec (fun k ↦ h k (run (t.1 + 1) ω).w)‖ ≤
          ‖jacobianLinComb gradH (run (t.1 + 1) ω).w (fun k ↦ max (h k (run (t.1 + 1) ω).w) 0)‖) ∧
      0 < T ∧
      ε < (T : ℝ)⁻¹ * ∑ t : Fin T,
        ∫ hist, ‖posPartVec (fun k ↦ h k (run (t.1 + 1) hist).w)‖ ∂histMeasure μ₀ ν (t.1 + 1) := by
  refine ⟨thm3RunG, thm3RunG, thm3RunGradG, thm3RunGradG,
    thm3RunConstraint, thm3RunConstraintGrad, thm3RunInit, ?_⟩
  dsimp only
  set τ : ℝ := 200; set ε : ℝ := 1 / 10; set δ : ℝ := 1; set L_g : ℝ := 1 / 20
  set L_dg : ℝ := 1 / 20; set c_g : ℝ := 19 / 10; set C_g : ℝ := 21 / 10
  set L_h : ℝ := 2; set L_dh : ℝ := 2; set C_h : ℝ := 4
  set σ_g : ℝ := 0; set σ_dg : ℝ := 0; set σ_h : ℝ := 0; set σ_dh : ℝ := 0
  set μ₀ := Measure.uniformOfFinset (Finset.univ : Finset Unit)
  set μ := Measure.uniformOfFinset (Finset.univ : Finset Unit)
  set β := paperBeta 1 ε δ; set θ := paperTheta 1 1 1 1 1 τ L_g c_g L_h C_h σ_dg σ_dh 1 ε δ
  set γ := paperGamma 1 1 1 1 1 1 1 τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh 1 ε δ
  set η := paperEta 1 1 1 1 1 1 1 τ L_g L_dg c_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh 1 ε δ
  set initVarF := ∫ ω₀, gradVarF τ thm3RunG thm3RunG thm3RunGradG thm3RunGradG (thm3RunInit ω₀) ∂μ₀
  set T := paperIterations 1 1 1 1 1 1 1
    τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh 1 ε δ initVarF
  set ν := stepMeasure 1 1 1 1 μ
  set run := penaltyRun (b₀ := 1) (bc := 1) τ β γ γ θ η
    (fun i w _ ↦ thm3RunG i w) (fun i w _ ↦ thm3RunG i w)
    (fun i w _ ↦ thm3RunGradG i w) (fun i w _ ↦ thm3RunGradG i w)
    (fun k w _ ↦ thm3RunConstraint k w) (fun k w _ ↦ thm3RunConstraintGrad k w) thm3RunInit
  have hβ_eq : β = 10 := by dsimp only [β, ε, δ]; rw [paperBeta_def]; norm_num
  have hθ0 := paperTheta_pos (b₀ := 1) (b₁ := 1) (b₂ := 1) (bc := 1) (b_k := 1)
    le_rfl le_rfl le_rfl le_rfl le_rfl τ L_g c_g L_h C_h σ_dg σ_dh 1 ε δ (by norm_num) (by norm_num)
  have hθ1 := paperTheta_le_third 1 1 1 1 1 τ L_g c_g L_h C_h σ_dg σ_dh 1 ε δ
  have hγ0 := paperGamma_pos (n₀ := 1) (b₀ := 1) (m := 1) (bc := 1) (b₁ := 1) (b₂ := 1) (b_k := 1)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh 1 ε δ
    (by norm_num) (by norm_num)
  have hγ1 := paperGamma_le_fifth 1 1 1 1 1 1 1 τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh 1 ε δ
  have hη0 := paperEta_pos (n₀ := 1) (b₀ := 1) (m := 1) (bc := 1) (b₁ := 1) (b₂ := 1) (b_k := 1)
    (τ := τ) (L_g := L_g) (L_dg := L_dg) (c_g := c_g) (L_h := L_h) (L_dh := L_dh) (C_h := C_h)
    (σ_g := σ_g) (σ_dg := σ_dg) (σ_h := σ_h) (σ_dh := σ_dh) (c_β := 1) (ε := ε) (δ := δ)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    (by norm_num) (by norm_num)
  have hT_pos := paperIterations_pos 1 1 1 1 1 1 1
    τ L_g L_dg c_g C_g L_h L_dh C_h σ_g σ_dg σ_h σ_dh 1 ε δ initVarF
  obtain ⟨hη_L, hη_F, hη_H, hη_g, hη_h⟩ := paperEta_admissible (n₀ := 1) (b₀ := 1) (m := 1)
    (bc := 1) (b₁ := 1) (b₂ := 1) (b_k := 1) (τ := τ) (L_g := L_g) (L_dg := L_dg) (c_g := c_g)
    (L_h := L_h) (L_dh := L_dh) (C_h := C_h) (σ_g := σ_g) (σ_dg := σ_dg) (σ_h := σ_h)
    (σ_dh := σ_dh) (c_β := 1) (ε := ε) (δ := δ) le_rfl le_rfl le_rfl le_rfl le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsqrt3 : (1 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt6 : (2 : ℝ) ≤ √6 := Real.le_sqrt_of_sq_le (by norm_num)
  have hηθ : 960 * η ≤ θ := (by rw [hβ_eq]; dsimp only [L_dh, C_h, L_h]; nlinarith :
    960 * η ≤ 8 * √3 * (β * (L_dh * C_h + L_h ^ 2)) * η).trans hη_H
  have hηγ : 3200 * η ≤ γ := (by rw [hβ_eq]; dsimp only [L_h, σ_dh]; nlinarith :
    3200 * η ≤ 40 * √6 * β * L_h * (σ_dh + L_h) * (1 : ℝ) * η).trans (by simpa using hη_h)
  have htraj : ∀ t hist, |(run t hist).w| ≤ 3 / 4 := fun t hist ↦ by
    have hb := thm3Run_trajectory_bounds hθ0 hθ1 hγ0 hγ1 hη0 hηθ hηγ t hist
    dsimp only [run]; rw [hβ_eq]; exact hb.2.2.2.2.2
  have hinit_m : MeasurablePenaltyIter thm3RunInit := measurablePenaltyIter_iff.mpr
    ⟨measurable_const, measurable_const, measurable_const,
      fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩
  have hinit_v1 : Integrable (fun ω₀ ↦ gradVarF τ thm3RunG thm3RunG thm3RunGradG thm3RunGradG
      (thm3RunInit ω₀)) μ₀ := integrable_uniformOfFinset_univ _
  have hjac_Icc : ∀ w : ℝ, |w| ≤ 1 → δ * ‖posPartVec (fun k ↦ thm3RunConstraint k w)‖ ≤
        ‖jacobianLinComb thm3RunConstraintGrad w (fun k ↦ max (thm3RunConstraint k w) 0)‖ :=
      fun w hw ↦ by
    have hw_sq : w ^ 2 ≤ 1 := by simpa using sq_le_sq.mpr (by simpa using hw : |w| ≤ |1|)
    have hinv_ge : (1 : ℝ) ≤ 2 * (1 + w ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + w ^ 2)]; linarith
    rw [thm3Run_norm_posPartVec, jacobianLinComb_apply]
    simp only [Fin.sum_univ_one, thm3RunConstraint, thm3RunConstraintGrad, smul_eq_mul,
      Real.norm_eq_abs, δ, one_mul]
    rw [abs_mul, abs_of_nonneg (le_max_right _ _),
      abs_of_pos (mul_pos (by norm_num) (inv_pos.mpr (by positivity : 0 < 1 + w ^ 2)))]
    nlinarith [le_max_right (2 * Real.arctan w) 0]
  have hjac_run : ∀ (t : Fin T) (ω : Hist Unit (StepDraw 1 1 1 1 Unit) (t.1 + 1)),
      δ * ‖posPartVec (fun k ↦ thm3RunConstraint k (run (t.1 + 1) ω).w)‖ ≤
        ‖jacobianLinComb thm3RunConstraintGrad (run (t.1 + 1) ω).w
          (fun k ↦ max (thm3RunConstraint k (run (t.1 + 1) ω).w) 0)‖ :=
    fun t ω ↦ hjac_Icc _ ((htraj (t.1 + 1) ω).trans (by norm_num))
  rcases continuous_score_grad scoreSmoothBounded_thm3RunScore with ⟨hg1c, _, hgg1c, _⟩
  rcases continuous_constraint_grad constraintSmoothBounded_thm3RunConstraint with ⟨hhc, hghc⟩
  have hmg1 : ∀ i, Measurable (fun p : ℝ × Unit ↦ thm3RunG i p.1) :=
    fun i ↦ ((hg1c i).comp continuous_fst).measurable
  have hmgg1 : ∀ i, Measurable (fun p : ℝ × Unit ↦ thm3RunGradG i p.1) :=
    fun i ↦ ((hgg1c i).comp continuous_fst).measurable
  have hmh : ∀ k, Measurable (fun p : ℝ × Unit ↦ thm3RunConstraint k p.1) :=
    fun k ↦ ((hhc k).comp continuous_fst).measurable
  have hmgh : ∀ k, Measurable (fun p : ℝ × Unit ↦ thm3RunConstraintGrad k p.1) :=
    fun k ↦ ((hghc k).comp continuous_fst).measurable
  have hest1 : ∀ i : Fin 1, EstimatorVarianceBound μ σ_g σ_dg 1 (thm3RunG i) (thm3RunGradG i)
      (fun w _ ↦ thm3RunG i w) (fun w _ ↦ thm3RunGradG i w) :=
    fun _ ↦ deterministic_estimatorVarianceBound le_rfl le_rfl 1 le_rfl _ _
  have hestH : ∀ k : Fin 1, EstimatorVarianceBound μ σ_h σ_dh 1 (thm3RunConstraint k)
      (thm3RunConstraintGrad k) (fun w _ ↦ thm3RunConstraint k w)
      (fun w _ ↦ thm3RunConstraintGrad k w) :=
    fun _ ↦ deterministic_estimatorVarianceBound le_rfl le_rfl 1 le_rfl _ _
  have hw0 : ∀ k : Fin 1, thm3RunConstraint k 0 ≤ 0 := fun _ ↦ by simp [thm3RunConstraint]
  have hinit_u1 : ∀ ω₀ i, (thm3RunInit ω₀).u₁ i ∈ Set.Icc c_g C_g := fun _ _ ↦ by
    simp only [thm3RunInit, thm3RunG, thm3RunScore, Real.arctan_zero, mul_zero, sub_zero, c_g, C_g]
    constructor <;> norm_num
  have hbdd_g1 : ∀ i w (_ : Unit), thm3RunG i w ∈ Set.Icc c_g C_g := fun _ w _ ↦ by
    have ha := abs_le.mp (abs_arctan_le_two w); simp only [thm3RunG, thm3RunScore, c_g, C_g]
    constructor <;> linarith
  have hinit_nn : 0 ≤ initVarF := integral_nonneg fun ω₀ ↦
    gradVarF_nonneg τ thm3RunG thm3RunG thm3RunGradG thm3RunGradG (thm3RunInit ω₀)
  obtain ⟨hinit_int, hinit_le⟩ := integral_lyapunovValue_feasible_init_le (b₀ := 1) (bc := 1)
    (β := β) (θ := θ) (σ_dg := σ_dg) (σ_dh := σ_dh) one_pos one_pos one_pos (by norm_num)
    (by rw [hβ_eq]; norm_num) hη0.le hγ0 hγ0 scoreSmoothBounded_thm3RunScore
    constraintSmoothBounded_thm3RunConstraint hw0 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    hinit_u1 hinit_u1 hinit_m hinit_v1
  have hY0_le_I0 :
      ∫ ω₀, lyapunovValue 1 1 τ β γ γ θ η L_g c_g L_h σ_dg σ_dh thm3RunG thm3RunG thm3RunGradG
          thm3RunGradG thm3RunConstraint thm3RunConstraintGrad (thm3RunInit ω₀) ∂μ₀ +
        max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|) ≤
      paperInitLyapBound 1 1 τ L_g c_g C_g σ_dg initVarF := by
    have hη_θ_div : η / θ ≤ 1 :=
      (div_le_one hθ0).mpr (paperEta_le_theta _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    have hη_γ_div : η / γ ≤ 1 :=
      (div_le_one hγ0).mpr (paperEta_le_gamma _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    have h1 : (4 * η / θ) * initVarF ≤ 4 * initVarF := by
      rw [show 4 * η / θ =
        4 * (η / θ) by ring]; exact mul_le_mul_of_nonneg_right (by linarith) hinit_nn
    have h2 : (320 * (η / (γ * (1 : ℝ))) * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 * (1 : ℝ)) *
          (C_g - c_g) ^ 2 ≤
        (320 * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 * (1 : ℝ) / (1 : ℝ)) * (C_g - c_g) ^ 2 := by
      rw [show 320 * (η / (γ * (1 : ℝ))) * (τ / c_g ^ 2) ^ 2 * (σ_dg + L_g) ^ 2 * (1 : ℝ) =
        (η / γ) * (320 * (τ / c_g ^ 2) ^ 2 * (σ_dg +
          L_g) ^ 2 * (1 : ℝ) / (1 : ℝ)) by ring, mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hη_γ_div
    rw [paperInitLyapBound_def]; linarith [hinit_le, h1, h2]
  have hinit_term : (24 / (η * (T : ℝ))) *
      (∫ ω₀, lyapunovValue 1 1 τ β γ γ θ η L_g c_g L_h σ_dg σ_dh thm3RunG thm3RunG thm3RunGradG
          thm3RunGradG thm3RunConstraint thm3RunConstraintGrad (thm3RunInit ω₀) ∂μ₀ +
        max (τ * |Real.log (c_g ^ 2)|) (τ * |Real.log (C_g ^ 2)|)) ≤ ε ^ 2 / 30 := by
    let I₀ := paperInitLyapBound 1 1 τ L_g c_g C_g σ_dg initVarF
    have h720 : 720 * I₀ ≤ (T : ℝ) * (η * ε ^ 2) := (div_le_iff₀ (by positivity)).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr
        (by dsimp only [T]; rw [paperIterations_def]; exact le_max_right 1 _)))
    have hI_div : 24 * I₀ / (η * (T : ℝ)) ≤ ε ^ 2 / 30 := by
      rw [div_le_iff₀ (by positivity)]
      calc 24 * I₀ = 720 * I₀ / 30 := by ring
        _ ≤ (T : ℝ) * (η * ε ^ 2) / 30 := div_le_div_of_nonneg_right h720 (by norm_num)
        _ = ε ^ 2 / 30 * (η * (T : ℝ)) := by ring
    exact ((mul_le_mul_of_nonneg_left hY0_le_I0 (by positivity)).trans_eq (by ring)).trans hI_div
  have hnoise_term := paperNoise_le (n₀ := 1) (b₀ := 1) (m := 1) (bc := 1) (b₁ := 1) (b₂ := 1)
    (b_k := 1) (τ := τ) (L_g := L_g) (c_g := c_g) (L_h := L_h) (C_h := C_h) (σ_g := σ_g)
    (σ_dg := σ_dg) (σ_h := σ_h) (σ_dh := σ_dh) (c_β := 1) (ε := ε) (δ := δ) le_rfl le_rfl
    le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num)
  have hkkt := penaltyRun_kkt_convergence (W := ℝ) (Ω₀ := Unit) (Ξ := Unit) (μ₀ := μ₀) (μ := μ)
    (R_bound := ε ^ 2 / 6) hT_pos le_rfl le_rfl le_rfl le_rfl (by norm_num)
      (by rw [hβ_eq]; norm_num)
    (by norm_num) hθ0 hθ1 hγ0 hγ1 hγ0 hγ1 hη0 scoreSmoothBounded_thm3RunScore
    constraintSmoothBounded_thm3RunConstraint hest1 hest1 hestH hmg1 hmg1 hmgg1 hmgg1 hmh hmgh
    hinit_u1 hinit_u1 hbdd_g1 hbdd_g1 hinit_m hinit_int
    (paperGamma_le_theta_n0 1 1 1 1 1 1 1 τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh 1 ε δ)
    (paperGamma_le_theta_m 1 1 1 1 1 1 1 τ L_g c_g L_h C_h σ_g σ_dg σ_h σ_dh 1 ε δ)
    hη_L hη_F hη_H hη_g hη_h ((add_le_add hinit_term hnoise_term).trans_eq (by ring)) hjac_run
  rcases hkkt with ⟨_, hi_stat, hi_pos, _, _, hstat_le, _, _, _⟩
  refine ⟨paperBeta_def 1 ε δ, scoreSmoothBounded_thm3RunScore,
    constraintSmoothBounded_thm3RunConstraint,
    fun _ _ ↦ by simp [thm3RunInit, thm3RunConstraint, σ_g], fun _ ↦ rfl, fun _ _ ↦ rfl,
    hinit_u1, hinit_u1, hinit_m, hinit_v1, hest1, hest1, hestH, hjac_Icc, hjac_run, hT_pos, ?_⟩
  let P_out := (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))).prod
    (histMeasure μ₀ ν T)
  let wOut : Fin T × Hist Unit (StepDraw 1 1 1 1 Unit) T → ℝ :=
    fun q ↦ (run (q.1.1 + 1) (histPrefix (Nat.succ_le_of_lt q.1.2) q.2)).w
  have hpt_sum : ∀ q, (9 / 20 : ℝ) ≤
      ‖compositionalGrad τ thm3RunG thm3RunG thm3RunGradG thm3RunGradG (wOut q) +
        jacobianLinComb thm3RunConstraintGrad (wOut q)
          (penaltyMultiplier β thm3RunConstraint (wOut q))‖ +
      ‖posPartVec (fun k ↦ thm3RunConstraint k (wOut q))‖ := fun q ↦ by
    rw [compositionalGrad_add_jacobianLinComb_penaltyMultiplier, hβ_eq]
    exact thm3Run_residual_sum_ge
      ((htraj (q.1.1 + 1) (histPrefix (Nat.succ_le_of_lt q.1.2) q.2)).trans (by norm_num))
  have hint_sum : (9 / 20 : ℝ) ≤
      (∫ q, ‖compositionalGrad τ thm3RunG thm3RunG thm3RunGradG thm3RunGradG (wOut q) +
        jacobianLinComb thm3RunConstraintGrad (wOut q)
          (penaltyMultiplier β thm3RunConstraint (wOut q))‖ ∂P_out) +
      (∫ q, ‖posPartVec (fun k ↦ thm3RunConstraint k (wOut q))‖ ∂P_out) := by
    have : IsProbabilityMeasure ν := isProbabilityMeasure_stepMeasure le_rfl le_rfl μ
    have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT_pos
    have : IsProbabilityMeasure P_out := by dsimp only [P_out]; infer_instance
    rw [← integral_add hi_stat hi_pos]
    calc (9 / 20 : ℝ) = ∫ _ : Fin T × Hist Unit (StepDraw 1 1 1 1 Unit) T, (9 / 20 : ℝ) ∂P_out :=
          by simp
      _ ≤ ∫ q, _ ∂P_out := integral_mono (integrable_const _) (hi_stat.add hi_pos) hpt_sum
  have hstat_eps : ∫ q, ‖compositionalGrad τ thm3RunG thm3RunG thm3RunGradG thm3RunGradG (wOut q) +
      jacobianLinComb thm3RunConstraintGrad (wOut q)
        (penaltyMultiplier β thm3RunConstraint (wOut q))‖ ∂P_out ≤ ε :=
    hstat_le.trans_eq (by rw [show (6 : ℝ) * (ε ^ 2 / 6) = ε ^ 2 by ring,
      Real.sqrt_sq (by norm_num)])
  have hpos_gt : ε < ∫ q, ‖posPartVec (fun k ↦ thm3RunConstraint k (wOut q))‖ ∂P_out := by
    dsimp only [ε] at hstat_eps ⊢; linarith
  have hm_run := penaltyRun_measurablePenaltyIter (Ω₀ := Unit) (Ξ := Unit) (n₀ := 1) (m := 1)
    1 1 τ β γ γ θ η (gHat₁ := fun i w _ ↦ thm3RunG i w) (gHat₂ := fun i w _ ↦ thm3RunG i w)
    (gradGHat₁ := fun i w _ ↦ thm3RunGradG i w) (gradGHat₂ := fun i w _ ↦ thm3RunGradG i w)
    (hHat := fun k w _ ↦ thm3RunConstraint k w) (gradHHat := fun k w _ ↦ thm3RunConstraintGrad k w)
    hmg1 hmg1 hmgg1 hmgg1 hmh hmgh hinit_m
  let φ : ∀ t : Fin T, Hist Unit (StepDraw 1 1 1 1 Unit) (t.1 + 1) → ℝ := fun t hist ↦
    ‖posPartVec (fun k ↦ thm3RunConstraint k (run (t.1 + 1) hist).w)‖
  have hmφ : ∀ t : Fin T, Measurable (φ t) := fun t ↦ by
    rcases measurablePenaltyIter_iff.mp (hm_run (t.1 + 1)) with ⟨hw, _, _, _, _, _⟩
    exact continuous_norm.measurable.comp
      ((continuous_posPartVec_constraint constraintSmoothBounded_thm3RunConstraint).measurable.comp
        hw)
  have hiφ : ∀ t : Fin T, Integrable (φ t) (histMeasure μ₀ ν (t.1 + 1)) := fun t ↦ by
    have : IsProbabilityMeasure ν := isProbabilityMeasure_stepMeasure le_rfl le_rfl μ
    refine Integrable.of_bound (hmφ t).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun hist ↦ ?_)
    dsimp only [φ]; rw [Real.norm_of_nonneg (norm_nonneg _), thm3Run_norm_posPartVec]
    have ha := abs_le.mp (abs_arctan_le_two (run (t.1 + 1) hist).w)
    exact max_le (by linarith) (by norm_num)
  linarith [hpos_gt, integral_uniformFin_histPrefix (μ₀ := μ₀) (μ := μ) le_rfl le_rfl φ hmφ hiφ]

end PenaltyRunCounterexample

end Papers.arxiv_2410_03955
