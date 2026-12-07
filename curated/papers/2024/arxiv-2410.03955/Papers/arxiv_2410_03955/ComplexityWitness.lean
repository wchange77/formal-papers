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

public import Papers.arxiv_2410_03955.Complexity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Joint Non-Vacuity Witnesses for Theorem 1 Complexity Guarantees

This module constructs unconditional, non-degenerate joint instantiation witnesses under standard
Lean axioms showing simultaneous satisfiability of all hypotheses and KKT iteration-complexity
conclusions of `theorem3_retention_penalty_complexity` and `theorem3_unit_kkt_of_scaled_beta`
from `Complexity.lean`.

## Main declarations

* `Papers.arxiv_2410_03955.exists_theorem3_retention_penalty_complexity_witness`: unconditional
  joint non-vacuity witness for `theorem3_retention_penalty_complexity` on $W = \mathbb{R}$ with
  $n_0 = 1$, $m = 1$, $\varepsilon = 1/10$, $\delta = 1/20$, non-constant smooth bounded score
  $g(w) = 2 - \frac{1}{16}\sin(w/2)$, smooth retention constraint $h(w) = \arctan w$
  ($h_0(0) \le 0$, $h'_0(0) \neq 0$), strictly violated first iterate $h_0(w^1) > 0$ along
  `penaltyRun`, and trajectory-uniform Jacobian regularity.
* `Papers.arxiv_2410_03955.exists_theorem3_unit_kkt_witness`: unconditional joint non-vacuity
  witness for `theorem3_unit_kkt_of_scaled_beta` on the same smooth bounded compositional problem
  with scaled penalty factor $c_\beta = \mathrm{paperUnitBetaScale}\; 1\; 1\; 1\; 1\; (1/20)
  \ge 1$, witnessing literal $\le 1/10$ expected stationarity, feasibility, and complementarity
  residuals.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2410.03955v1`):
  * Theorem 1 (`\label{theorem}`, lines 826--834, 2084--2094) and Assumptions 1--4
    (`\label{assumption1}`--`\label{ass:full_rank}`, lines 801--814):
    `exists_theorem3_retention_penalty_complexity_witness`, `exists_theorem3_unit_kkt_witness`.
-/

public section

namespace Papers.arxiv_2410_03955

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal

section Witness

private noncomputable def witnessScore (w : ℝ) : ℝ :=
  2 - (1 / 16 : ℝ) * Real.sin (w / 2)

private noncomputable def witnessScoreGrad (w : ℝ) : ℝ :=
  -((1 / 32 : ℝ) * Real.cos (w / 2))

private noncomputable def witnessConstraint (w : ℝ) : ℝ :=
  Real.arctan w

private noncomputable def witnessConstraintGrad (w : ℝ) : ℝ :=
  (1 + w ^ 2)⁻¹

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

private lemma hasDerivAt_witnessScore (w : ℝ) :
    HasDerivAt witnessScore (witnessScoreGrad w) w := by
  have hhalf : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2 : ℝ) w :=
    (hasDerivAt_id w).div_const 2
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (x / 2)) (Real.cos (w / 2) * (1 / 2)) w :=
    hhalf.sin
  have hmul : HasDerivAt (fun x : ℝ ↦ (1 / 16 : ℝ) * Real.sin (x / 2))
      ((1 / 32 : ℝ) * Real.cos (w / 2)) w := by
    have hmul0 := hsin.const_mul (1 / 16 : ℝ)
    convert hmul0 using 1
    ring
  have hsub := hmul.const_sub (2 : ℝ)
  have hfn : (fun x : ℝ ↦ 2 - (1 / 16 : ℝ) * Real.sin (x / 2)) = witnessScore := rfl
  rw [hfn] at hsub
  simpa [witnessScoreGrad] using hsub

private lemma scoreSmoothBounded_witnessScore :
    ScoreSmoothBounded 1 1 1 3
      (fun _ : Fin 1 ↦ witnessScore) (fun _ : Fin 1 ↦ witnessScore)
      (fun _ : Fin 1 ↦ witnessScoreGrad) (fun _ : Fin 1 ↦ witnessScoreGrad) := by
  have hgrad_le : ∀ w : ℝ, |witnessScoreGrad w| ≤ 1 := fun w ↦ by
    rw [witnessScoreGrad, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
    linarith [Real.abs_cos_le_one (w / 2)]
  have hlip : ∀ w w' : ℝ, |witnessScore w - witnessScore w'| ≤ 1 * ‖w - w'‖ :=
    abs_sub_le_of_hasDerivAt_le hasDerivAt_witnessScore hgrad_le
  have hsm : TauCeti.HasLipschitzGrad 1 witnessScore witnessScoreGrad := by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one,
      fun w ↦ hasFDerivAt_real_of_hasDerivAt (hasDerivAt_witnessScore w), fun x y ↦ ?_⟩
    have hdiff : witnessScoreGrad x - witnessScoreGrad y =
        -(1 / 32 : ℝ) * (Real.cos (x / 2) - Real.cos (y / 2)) := by
      simp only [witnessScoreGrad]
      ring
    rw [Real.norm_eq_abs, hdiff, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
    have hcos : |Real.cos (x / 2) - Real.cos (y / 2)| ≤ |x / 2 - y / 2| :=
      Real.abs_cos_sub_cos_le (x / 2) (y / 2)
    have hhalf : |x / 2 - y / 2| = (1 / 2 : ℝ) * |x - y| := by
      rw [show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hhalf] at hcos
    rw [Real.norm_eq_abs]
    linarith [abs_nonneg (x - y)]
  have hbdd : ∀ w : ℝ, 1 ≤ witnessScore w ∧ witnessScore w ≤ 3 := fun w ↦ by
    simp only [witnessScore]
    exact ⟨by linarith [Real.sin_le_one (w / 2)], by linarith [Real.neg_one_le_sin (w / 2)]⟩
  rw [scoreSmoothBounded_def]
  exact ⟨zero_le_one, one_pos, by norm_num,
    fun _ ↦ hlip, fun _ ↦ hlip, fun _ ↦ hsm, fun _ ↦ hsm, fun _ ↦ hbdd, fun _ ↦ hbdd⟩

private lemma constraintSmoothBounded_witnessConstraint :
    ConstraintSmoothBounded 1 1 2
      (fun _ : Fin 1 ↦ witnessConstraint) (fun _ : Fin 1 ↦ witnessConstraintGrad) := by
  have hgrad_le : ∀ w : ℝ, |witnessConstraintGrad w| ≤ 1 := fun w ↦ by
    rw [witnessConstraintGrad, abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg w])
  have hlip : ∀ w w' : ℝ, |witnessConstraint w - witnessConstraint w'| ≤ 1 * ‖w - w'‖ :=
    abs_sub_le_of_hasDerivAt_le
      (fun w ↦ by
        have hd := Real.hasDerivAt_arctan w
        rwa [one_div] at hd) hgrad_le
  have hsm : TauCeti.HasLipschitzGrad 1 witnessConstraint witnessConstraintGrad := by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one,
      fun w ↦ hasFDerivAt_real_of_hasDerivAt (by
        have hd := Real.hasDerivAt_arctan w
        rwa [one_div] at hd),
      fun x y ↦ ?_⟩
    rw [Real.norm_eq_abs]
    simpa only [witnessConstraintGrad, one_mul] using inv_one_add_sq_lipschitz x y
  rw [constraintSmoothBounded_def]
  exact ⟨zero_le_one, by norm_num, fun _ ↦ hlip, fun _ ↦ hsm,
    fun _ w ↦ abs_arctan_le_two w⟩

private lemma witness_exact_estimatorVarianceBound (φ φ' : ℝ → ℝ) :
    EstimatorVarianceBound (Measure.dirac ()) 0 0 1 φ φ'
      (fun w _ ↦ φ w) (fun w _ ↦ φ' w) := by
  rw [estimatorVarianceBound_iff]
  refine ⟨le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro w
  · exact integrable_const (φ w)
  · exact integrable_const ((φ w - φ w) ^ 2)
  · simp
  · simp
  · exact integrable_const (φ' w)
  · exact integrable_const (‖φ' w - φ' w‖ ^ 2)
  · simp
  · simp

private lemma witness_measurable_const (f : ℝ → ℝ) (hf : Continuous f) :
    Measurable (fun p : ℝ × Unit ↦ f p.1) :=
  hf.measurable.comp measurable_fst

private noncomputable def witnessInit : Unit → PenaltyIter ℝ 1 1 := fun _ ↦
  { w := 0
    v₁ := -(1 / 32 : ℝ)
    v₂ := 0
    u₁ := fun _ ↦ 2
    u₂ := fun _ ↦ 2
    u := fun _ ↦ 0 }

private lemma witness_measurablePenaltyIter : MeasurablePenaltyIter witnessInit := by
  rw [measurablePenaltyIter_iff]
  exact ⟨measurable_const, measurable_const, measurable_const,
    fun _ ↦ measurable_const, fun _ ↦ measurable_const, fun _ ↦ measurable_const⟩

private lemma mem_batchSubsets_one_one (B : BatchSubsets 1 1) : (0 : Fin 1) ∈ B.1 := by
  have hne : B.1.Nonempty := Finset.card_pos.mp (by rw [batchSubsets_card B]; exact zero_lt_one)
  obtain ⟨i, hi⟩ := hne
  simpa [Subsingleton.elim i 0] using hi

private def WitnessInv (β θ γ η : ℝ) (st : PenaltyIter ℝ 1 1) : Prop :=
  -(2 : ℝ) ≤ st.w ∧ st.w ≤ 4 ∧
  -(1 / 16 : ℝ) ≤ st.v₁ ∧ st.v₁ ≤ 1 / 16 ∧
  0 ≤ st.v₂ ∧ st.v₂ ≤ 2 * β ∧
  1 ≤ st.u₁ 0 ∧ st.u₁ 0 ≤ 3 ∧
  1 ≤ st.u₂ 0 ∧ st.u₂ 0 ≤ 3 ∧
  -2 ≤ st.u 0 ∧ st.u 0 ≤ 2 ∧
  st.w - (η / θ) * st.v₁ ≤ 7 / 2 ∧
  -(1 : ℝ) ≤ st.w - (η / θ) * (st.v₁ + st.v₂) - (η * β / γ) * max (st.u 0) 0

private lemma witness_step_arith {β θ γ η w v₁ v₂ u₁ u₂ u G1 G2 sc con : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ0 : 0 < β) (hη0 : 0 < η)
    (hη_theta : η / θ ≤ 1) (hη_beta_theta : (η / θ) * (2 * β) ≤ 1 / 4)
    (hη_beta_gamma : (η * β / γ) * 2 ≤ 1 / 4)
    (hv1_lo : -(1 / 16 : ℝ) ≤ v₁) (hv1_hi : v₁ ≤ 1 / 16)
    (hv2_lo : 0 ≤ v₂) (hv2_hi : v₂ ≤ 2 * β)
    (hu1_lo : 1 ≤ u₁) (hu1_hi : u₁ ≤ 3) (hu2_lo : 1 ≤ u₂) (hu2_hi : u₂ ≤ 3)
    (hu_lo : -(2 : ℝ) ≤ u) (hu_hi : u ≤ 2) (hz_le : w - (η / θ) * v₁ ≤ 7 / 2)
    (hlyap_ge : -(1 : ℝ) ≤ w - (η / θ) * (v₁ + v₂) - (η * β / γ) * max u 0)
    (hG1_abs : |G1| ≤ 1 / 16) (hG2_bounds : 0 ≤ G2 ∧ G2 ≤ 2 * β ∧ G2 ≤ β * max u 0)
    (hsc : 1 ≤ sc ∧ sc ≤ 3) (hcon : -2 ≤ con ∧ con ≤ 2)
    (hG1_pi : Real.pi ≤ w - η * (v₁ + v₂) → 0 ≤ G1)
    (hG1_neg : -(2 : ℝ) ≤ w - η * (v₁ + v₂) → w - η * (v₁ + v₂) ≤ 0 → G1 ≤ 0)
    (hcon_neg : w - η * (v₁ + v₂) ≤ 0 → con ≤ 0) :
    let w' := w - η * (v₁ + v₂)
    let v₁' := (1 - θ) * v₁ + θ * G1
    let v₂' := (1 - θ) * v₂ + θ * G2
    let u₁' := (1 - γ) * u₁ + γ * sc
    let u₂' := (1 - γ) * u₂ + γ * sc
    let u' := (1 - γ) * u + γ * con
    (-(2 : ℝ) ≤ w' ∧ w' ≤ 4 ∧
    -(1 / 16 : ℝ) ≤ v₁' ∧ v₁' ≤ 1 / 16 ∧
    0 ≤ v₂' ∧ v₂' ≤ 2 * β ∧
    1 ≤ u₁' ∧ u₁' ≤ 3 ∧
    1 ≤ u₂' ∧ u₂' ≤ 3 ∧
    -2 ≤ u' ∧ u' ≤ 2 ∧
    w' - (η / θ) * v₁' ≤ 7 / 2 ∧
    -(1 : ℝ) ≤ w' - (η / θ) * (v₁' + v₂') - (η * β / γ) * max u' 0) := by
  intro w' v₁' v₂' u₁' u₂' u'
  have hpi_lt_315 : Real.pi < 3.15 := Real.pi_lt_d2
  have hη_div_θ_nn : 0 ≤ η / θ := div_nonneg hη0.le hθ0.le
  have hv1_next_lo : -(1 / 16 : ℝ) ≤ v₁' :=
    by nlinarith only [hθ0.le, hθ1, hv1_lo, (abs_le.mp hG1_abs).1]
  have hv1_next_hi : v₁' ≤ 1 / 16 :=
    by nlinarith only [hθ0.le, hθ1, hv1_hi, (abs_le.mp hG1_abs).2]
  have hv2_next_lo : 0 ≤ v₂' := by nlinarith only [hθ0.le, hθ1, hv2_lo, hG2_bounds.1]
  have hv2_next_hi : v₂' ≤ 2 * β := by nlinarith only [hθ0.le, hθ1, hv2_hi, hG2_bounds.2.1]
  have hconv : ∀ {a b lo hi : ℝ}, lo ≤ a → a ≤ hi → lo ≤ b → b ≤ hi →
      lo ≤ (1 - γ) * a + γ * b ∧ (1 - γ) * a + γ * b ≤ hi := fun ha0 ha1 hb0 hb1 ↦
    ⟨by nlinarith only [hγ0.le, hγ1, ha0, hb0], by nlinarith only [hγ0.le, hγ1, ha1, hb1]⟩
  have hu1_bnd := hconv hu1_lo hu1_hi hsc.1 hsc.2
  have hu2_bnd := hconv hu2_lo hu2_hi hsc.1 hsc.2
  have hu_bnd := hconv hu_lo hu_hi hcon.1 hcon.2
  have hz_tele : w' - (η / θ) * v₁' = (w - (η / θ) * v₁) - η * (v₂ + G1) := by
    dsimp [w', v₁']
    field_simp [hθ0.ne']
    ring
  have hz_next_le : w' - (η / θ) * v₁' ≤ 7 / 2 := by
    by_cases hpi : Real.pi ≤ w'
    · have hG1_nn : 0 ≤ G1 := hG1_pi hpi
      have hsub : 0 ≤ η * (v₂ + G1) := mul_nonneg hη0.le (add_nonneg hv2_lo hG1_nn)
      linarith only [hz_tele, hz_le, hsub]
    · have hw'_lt : w' < Real.pi := lt_of_not_ge hpi
      have hterm : -(η / θ) * v₁' ≤ 1 / 16 :=
        by nlinarith only [hv1_next_lo, hη_div_θ_nn, hη_theta]
      linarith only [hw'_lt, hpi_lt_315, hterm]
  have hwNext_hi : w' ≤ 4 := by
    have hterm : (η / θ) * v₁' ≤ 1 / 16 :=
      by nlinarith only [hv1_next_hi, hη_div_θ_nn, hη_theta]
    linarith only [hz_next_le, hterm]
  have hlyap_tele : w' - (η / θ) * (v₁' + v₂') - (η * β / γ) * max u' 0 =
      (w - (η / θ) * (v₁ + v₂) - (η * β / γ) * max u 0) - η * G1 - η * G2 +
        (η * β / γ) * (max u 0 - max u' 0) := by
    dsimp [w', v₁', v₂']
    field_simp [hθ0.ne', hγ0.ne']
    ring
  have hlyap_next_ge : -(1 : ℝ) ≤ w' - (η / θ) * (v₁' + v₂') - (η * β / γ) * max u' 0 := by
    by_cases hw_neg : w' ≤ 0
    · have hcon_max : max con 0 = 0 := max_eq_right (hcon_neg hw_neg)
      have hmax_step : max u' 0 ≤ (1 - γ) * max u 0 := by
        refine max_le ?_ (mul_nonneg (sub_nonneg.mpr hγ1) (le_max_right _ _))
        dsimp [u']
        have h1 : (1 - γ) * u + γ * con ≤ (1 - γ) * max u 0 + γ * max con 0 := by
          nlinarith only [hγ0.le, hγ1, le_max_left u 0, le_max_left con 0]
        rw [hcon_max, mul_zero, add_zero] at h1
        exact h1
      have hmax_diff : γ * max u 0 ≤ max u 0 - max u' 0 := by linarith only [hmax_step]
      have hgamma_cancel : η * β * max u 0 ≤ (η * β / γ) * (max u 0 - max u' 0) := by
        have hfac : (η * β / γ) * (γ * max u 0) = η * β * max u 0 := by
          field_simp [hγ0.ne']
        rw [← hfac]
        exact mul_le_mul_of_nonneg_left hmax_diff (by positivity)
      have hG2_cancel : η * G2 ≤ η * β * max u 0 :=
        (mul_le_mul_of_nonneg_left hG2_bounds.2.2 hη0.le).trans_eq (mul_assoc _ _ _).symm
      have hη_le1 : η ≤ 1 := ((div_le_one hθ0).mp hη_theta).trans hθ1
      have hη_v1 : η * v₁ ≤ 1 / 16 := by nlinarith only [hη0.le, hη_le1, hv1_hi]
      have hη_2β : η * (2 * β) ≤ 1 / 4 := by
        have hrew : η * (2 * β) = θ * ((η / θ) * (2 * β)) := by field_simp [hθ0.ne']
        nlinarith only [hrew, hθ0.le, hθ1, hη_beta_theta]
      have hη_v2 : η * v₂ ≤ 1 / 4 := by nlinarith only [hη0.le, hv2_hi, hη_2β]
      have hv1_t : -(1 / 16 : ℝ) ≤ (η / θ) * v₁ := by
        nlinarith only [hη_div_θ_nn, hη_theta, hv1_lo]
      have hv2_t : 0 ≤ (η / θ) * v₂ := mul_nonneg hη_div_θ_nn hv2_lo
      have hu_t : 0 ≤ (η * β / γ) * max u 0 := mul_nonneg (by positivity) (le_max_right _ _)
      have hw_ge_minus2 : -(2 : ℝ) ≤ w' := by
        dsimp [w']
        linarith only [hlyap_ge, hv1_t, hv2_t, hu_t, hη_v1, hη_v2]
      have hG1_nonpos : G1 ≤ 0 := hG1_neg hw_ge_minus2 hw_neg
      have hηG1_nonpos : η * G1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη0.le hG1_nonpos
      linarith only [hlyap_tele, hlyap_ge, hgamma_cancel, hG2_cancel, hηG1_nonpos]
    · have hwNext_pos : 0 < w' := lt_of_not_ge hw_neg
      have hmax_le2 : max u' 0 ≤ 2 := max_le hu_bnd.2 (by norm_num)
      have ht1 : (η / θ) * (v₁' + v₂') ≤ 1 / 16 + 1 / 4 := by
        nlinarith only [hη_div_θ_nn, hη_theta, hη_beta_theta, hv1_next_hi, hv2_next_hi]
      have ht2 : (η * β / γ) * max u' 0 ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left hmax_le2 (by positivity)).trans hη_beta_gamma
      linarith only [hwNext_pos, ht1, ht2]
  have hwNext_lo : -(2 : ℝ) ≤ w' := by
    have hterm1 : -(1 / 16 : ℝ) ≤ (η / θ) * v₁' :=
      by nlinarith only [hη_div_θ_nn, hη_theta, hv1_next_lo]
    have hterm2 : 0 ≤ (η / θ) * v₂' := mul_nonneg hη_div_θ_nn hv2_next_lo
    have hterm3 : 0 ≤ (η * β / γ) * max u' 0 := mul_nonneg (by positivity) (le_max_right _ _)
    have hsum : (η / θ) * (v₁' + v₂') = (η / θ) * v₁' + (η / θ) * v₂' := mul_add _ _ _
    linarith only [hlyap_next_ge, hsum, hterm1, hterm2, hterm3]
  exact ⟨hwNext_lo, hwNext_hi, hv1_next_lo, hv1_next_hi, hv2_next_lo, hv2_next_hi,
    hu1_bnd.1, hu1_bnd.2, hu2_bnd.1, hu2_bnd.2, hu_bnd.1, hu_bnd.2, hz_next_le, hlyap_next_ge⟩

private lemma witness_step_invariant {β θ γ η : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ0 : 0 < β) (hη0 : 0 < η)
    (hη_theta : η / θ ≤ 1) (hη_beta_theta : (η / θ) * (2 * β) ≤ 1 / 4)
    (hη_beta_gamma : (η * β / γ) * 2 ≤ 1 / 4) (hη_step16 : η * (1 / 16) ≤ 1 / 16)
    {st : PenaltyIter ℝ 1 1} (hst : WitnessInv β θ γ η st) (draw : StepDraw 1 1 1 1 Unit) :
    WitnessInv β θ γ η (penaltyStep (b₀ := 1) (bc := 1) 1 β γ γ θ η
      (fun _ w _ ↦ witnessScore w) (fun _ w _ ↦ witnessScore w)
      (fun _ w _ ↦ witnessScoreGrad w) (fun _ w _ ↦ witnessScoreGrad w)
      (fun _ w _ ↦ witnessConstraint w) (fun _ w _ ↦ witnessConstraintGrad w)
      st draw) := by
  rcases hst with ⟨_, hw1, hv1_lo, hv1_hi, hv2_lo, hv2_hi, hu1_lo, hu1_hi,
    hu2_lo, hu2_hi, hu_lo, hu_hi, hz_le, hlyap_ge⟩
  have hB : (0 : Fin 1) ∈ draw.1.1 := mem_batchSubsets_one_one draw.1
  have hBc : (0 : Fin 1) ∈ draw.2.1.1 := mem_batchSubsets_one_one draw.2.1
  have hB_sing : draw.1.1 = {0} := by
    ext i
    simp only [Finset.mem_singleton, Subsingleton.elim i 0, iff_true]
    exact hB
  have hBc_sing : draw.2.1.1 = {0} := by
    ext i
    simp only [Finset.mem_singleton, Subsingleton.elim i 0, iff_true]
    exact hBc
  set wNext : ℝ := st.w - η * (st.v₁ + st.v₂)
  set G1 : ℝ := (1 / st.u₁ 0 + 1 / st.u₂ 0) * witnessScoreGrad wNext
  set G2 : ℝ := (β * max (st.u 0) 0) * witnessConstraintGrad wNext
  have hG1_eq : (1 : ℝ)⁻¹ * ∑ i ∈ draw.1.1,
      ((1 / st.u₁ i) * witnessScoreGrad wNext + (1 / st.u₂ i) * witnessScoreGrad wNext) =
      G1 := by
    rw [hB_sing, Finset.sum_singleton]
    dsimp [G1]
    ring
  have hG2_eq : (1 : ℝ)⁻¹ * ∑ k ∈ draw.2.1.1,
      (β * max (st.u k) 0) * witnessConstraintGrad wNext = G2 := by
    rw [hBc_sing, Finset.sum_singleton]
    dsimp [G2]
    ring
  have hG1_abs : |G1| ≤ 1 / 16 := by
    have hinv1 : 1 / st.u₁ 0 ≤ 1 := div_le_one_of_le₀ hu1_lo (by positivity)
    have hinv2 : 1 / st.u₂ 0 ≤ 1 := div_le_one_of_le₀ hu2_lo (by positivity)
    have hinv_nn : 0 ≤ 1 / st.u₁ 0 + 1 / st.u₂ 0 := by positivity
    have hgrad : |witnessScoreGrad wNext| ≤ 1 / 32 := by
      rw [witnessScoreGrad, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)]
      linarith [Real.abs_cos_le_one (wNext / 2)]
    dsimp [G1]
    rw [abs_mul, abs_of_nonneg hinv_nn]
    nlinarith only [hinv1, hinv2, hinv_nn, hgrad, abs_nonneg (witnessScoreGrad wNext)]
  have hG2_bounds : 0 ≤ G2 ∧ G2 ≤ 2 * β ∧ G2 ≤ β * max (st.u 0) 0 := by
    have hcg_nn : 0 ≤ witnessConstraintGrad wNext := by rw [witnessConstraintGrad]; positivity
    have hcg_le1 : witnessConstraintGrad wNext ≤ 1 := by
      rw [witnessConstraintGrad]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg wNext])
    have hmax_nn : 0 ≤ max (st.u 0) 0 := le_max_right _ _
    have hmax_le2 : max (st.u 0) 0 ≤ 2 := max_le hu_hi (by norm_num)
    refine ⟨mul_nonneg (mul_nonneg hβ0.le hmax_nn) hcg_nn, ?_, ?_⟩
    · calc G2 ≤ (β * 2) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hmax_le2 hβ0.le)
            hcg_le1 hcg_nn (by positivity)
        _ = 2 * β := by ring
    · exact mul_le_of_le_one_right (by positivity) hcg_le1
  have hsc_range : 1 ≤ witnessScore wNext ∧ witnessScore wNext ≤ 3 := by
    simp only [witnessScore]
    exact ⟨by linarith [Real.sin_le_one (wNext / 2)],
      by linarith [Real.neg_one_le_sin (wNext / 2)]⟩
  have hcon_range : -2 ≤ witnessConstraint wNext ∧ witnessConstraint wNext ≤ 2 :=
    abs_le.mp (abs_arctan_le_two wNext)
  have hG1_pi : Real.pi ≤ wNext → 0 ≤ G1 := fun hpi ↦ by
    have hpi_gt_3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hw_ub : wNext ≤ st.w + η * (1 / 16) := by
      dsimp [wNext]
      nlinarith only [hv1_lo, hv2_lo, hη0.le]
    have hw2_lo : Real.pi / 2 ≤ wNext / 2 := by linarith only [hpi]
    have hw2_hi : wNext / 2 ≤ Real.pi + Real.pi / 2 := by
      linarith only [hw_ub, hw1, hη_step16, hpi_gt_3]
    have hcos_nonpos : Real.cos (wNext / 2) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hw2_lo hw2_hi
    have hsg_nn : 0 ≤ witnessScoreGrad wNext := by
      rw [witnessScoreGrad]
      linarith only [hcos_nonpos]
    dsimp [G1]
    exact mul_nonneg (by positivity) hsg_nn
  have hG1_neg : -(2 : ℝ) ≤ wNext → wNext ≤ 0 → G1 ≤ 0 := fun hw_lo hw_hi ↦ by
    have hpi_gt_3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hcos_nn : 0 ≤ Real.cos (wNext / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hw_lo, hpi_gt_3],
        by linarith only [hw_hi, hpi_gt_3]⟩
    have hsg_nonpos : witnessScoreGrad wNext ≤ 0 := by
      rw [witnessScoreGrad]
      linarith only [hcos_nn]
    dsimp [G1]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsg_nonpos
  have hcon_neg : wNext ≤ 0 → witnessConstraint wNext ≤ 0 := fun hw_neg ↦ by
    rw [witnessConstraint, ← Real.arctan_zero]
    exact Real.arctan_mono hw_neg
  have hw_eq : (penaltyStep (b₀ := 1) (bc := 1) 1 β γ γ θ η
      (fun _ w _ ↦ witnessScore w) (fun _ w _ ↦ witnessScore w)
      (fun _ w _ ↦ witnessScoreGrad w) (fun _ w _ ↦ witnessScoreGrad w)
      (fun _ w _ ↦ witnessConstraint w) (fun _ w _ ↦ witnessConstraintGrad w)
      st draw).w = wNext := by
    simp only [penaltyStep_w, smul_eq_mul, wNext]
  have hv1_eq : (penaltyStep (b₀ := 1) (bc := 1) 1 β γ γ θ η
      (fun _ w _ ↦ witnessScore w) (fun _ w _ ↦ witnessScore w)
      (fun _ w _ ↦ witnessScoreGrad w) (fun _ w _ ↦ witnessScoreGrad w)
      (fun _ w _ ↦ witnessConstraint w) (fun _ w _ ↦ witnessConstraintGrad w)
      st draw).v₁ = (1 - θ) * st.v₁ + θ * G1 := by
    simp only [penaltyStep_v1, Nat.cast_one, smul_eq_mul]
    congr 1
    simpa [wNext] using congrArg (fun x ↦ θ * x) hG1_eq
  have hv2_eq : (penaltyStep (b₀ := 1) (bc := 1) 1 β γ γ θ η
      (fun _ w _ ↦ witnessScore w) (fun _ w _ ↦ witnessScore w)
      (fun _ w _ ↦ witnessScoreGrad w) (fun _ w _ ↦ witnessScoreGrad w)
      (fun _ w _ ↦ witnessConstraint w) (fun _ w _ ↦ witnessConstraintGrad w)
      st draw).v₂ = (1 - θ) * st.v₂ + θ * G2 := by
    simp only [penaltyStep_v2, Nat.cast_one, smul_eq_mul]
    congr 1
    simpa [wNext] using congrArg (fun x ↦ θ * x) hG2_eq
  have hu1_eq : (penaltyStep (b₀ := 1) (bc := 1) 1 β γ γ θ η
      (fun _ w _ ↦ witnessScore w) (fun _ w _ ↦ witnessScore w)
      (fun _ w _ ↦ witnessScoreGrad w) (fun _ w _ ↦ witnessScoreGrad w)
      (fun _ w _ ↦ witnessConstraint w) (fun _ w _ ↦ witnessConstraintGrad w)
      st draw).u₁ 0 = (1 - γ) * st.u₁ 0 + γ * witnessScore wNext := by
    simp only [penaltyStep_u1, hB, ↓reduceIte]
    rfl
  have hu2_eq : (penaltyStep (b₀ := 1) (bc := 1) 1 β γ γ θ η
      (fun _ w _ ↦ witnessScore w) (fun _ w _ ↦ witnessScore w)
      (fun _ w _ ↦ witnessScoreGrad w) (fun _ w _ ↦ witnessScoreGrad w)
      (fun _ w _ ↦ witnessConstraint w) (fun _ w _ ↦ witnessConstraintGrad w)
      st draw).u₂ 0 = (1 - γ) * st.u₂ 0 + γ * witnessScore wNext := by
    simp only [penaltyStep_u2, hB, ↓reduceIte]
    rfl
  have hu_eq : (penaltyStep (b₀ := 1) (bc := 1) 1 β γ γ θ η
      (fun _ w _ ↦ witnessScore w) (fun _ w _ ↦ witnessScore w)
      (fun _ w _ ↦ witnessScoreGrad w) (fun _ w _ ↦ witnessScoreGrad w)
      (fun _ w _ ↦ witnessConstraint w) (fun _ w _ ↦ witnessConstraintGrad w)
      st draw).u 0 = (1 - γ) * st.u 0 + γ * witnessConstraint wNext := by
    simp only [penaltyStep_u, hBc, ↓reduceIte]
    rfl
  dsimp only [WitnessInv]
  rw [hw_eq, hv1_eq, hv2_eq, hu1_eq, hu2_eq, hu_eq]
  exact witness_step_arith hθ0 hθ1 hγ0 hγ1 hβ0 hη0 hη_theta hη_beta_theta hη_beta_gamma
    hv1_lo hv1_hi hv2_lo hv2_hi hu1_lo hu1_hi hu2_lo hu2_hi hu_lo hu_hi
    hz_le hlyap_ge hG1_abs hG2_bounds hsc_range hcon_range hG1_pi hG1_neg hcon_neg

private lemma witness_run_invariant (c_β : ℝ) (hcβ : 1 ≤ c_β) :
    let β := paperBeta c_β (1 / 10) (1 / 20)
    let θ := paperTheta 1 1 1 1 1 1 1 1 1 2 0 0 c_β (1 / 10) (1 / 20)
    let γ := paperGamma 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20)
    let η := paperEta 1 1 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20)
    ∀ (t : ℕ) (ω : Hist Unit (StepDraw 1 1 1 1 Unit) t),
      WitnessInv β θ γ η (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
        (fun _ w _ ↦ witnessScore w) (fun _ w _ ↦ witnessScore w)
        (fun _ w _ ↦ witnessScoreGrad w) (fun _ w _ ↦ witnessScoreGrad w)
        (fun _ w _ ↦ witnessConstraint w) (fun _ w _ ↦ witnessConstraintGrad w)
        witnessInit t ω) := by
  intro β θ γ η t
  have hθ0 : 0 < θ := paperTheta_pos le_rfl le_rfl le_rfl le_rfl le_rfl
    1 1 1 1 2 0 0 c_β (1 / 10) (1 / 20) (by norm_num) (by norm_num)
  have hθ1 : θ ≤ 1 := (paperTheta_le_third 1 1 1 1 1
    1 1 1 1 2 0 0 c_β (1 / 10) (1 / 20)).trans (by norm_num)
  have hγ0 : 0 < γ := paperGamma_pos le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    1 1 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20) (by norm_num) (by norm_num)
  have hγ1 : γ ≤ 1 := (paperGamma_le_fifth 1 1 1 1 1 1 1
    1 1 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20)).trans (by norm_num)
  have hβ0 : 0 < β := paperBeta_pos (lt_of_lt_of_le zero_lt_one hcβ) (by norm_num) (by norm_num)
  have hη0 : 0 < η := paperEta_pos le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    zero_le_one one_pos zero_le_one zero_le_one zero_le_one zero_le_one (by norm_num)
    le_rfl le_rfl (lt_of_lt_of_le zero_lt_one hcβ) (by norm_num) (by norm_num)
  obtain ⟨hadm1, _, hadm3, _, hadm5⟩ := paperEta_admissible (n₀ := 1) (m := 1)
    (b₀ := 1) (bc := 1) (b₁ := 1) (b₂ := 1) (b_k := 1)
    (τ := 1) (L_g := 1) (L_dg := 1) (c_g := 1) (L_h := 1) (L_dh := 1) (C_h := 2)
    (σ_g := 0) (σ_dg := 0) (σ_h := 0) (σ_dh := 0) (c_β := c_β) (ε := 1 / 10) (δ := 1 / 20)
    le_rfl le_rfl le_rfl le_rfl le_rfl zero_le_one one_pos zero_le_one zero_le_one
    zero_le_one zero_le_one (by norm_num) le_rfl le_rfl (lt_of_lt_of_le zero_lt_one hcβ)
    (by norm_num) (by norm_num)
  have hη_theta : η / θ ≤ 1 :=
    (div_le_one hθ0).mpr (paperEta_le_theta 1 1 1 1 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20))
  have hη_beta_theta : (η / θ) * (2 * β) ≤ 1 / 4 := by
    have hsq3 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.mpr (by norm_num)
    have h8 : 8 * (β * 3) * η ≤ θ := by
      have h1 : 8 * (β * 3) ≤ 8 * √3 * (β * (1 * 2 + 1 ^ 2)) := by nlinarith only [hβ0, hsq3]
      exact (mul_le_mul_of_nonneg_right h1 hη0.le).trans hadm3
    have hdiv : (η / θ) * (2 * β) ≤ 1 / 12 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hθ0]
      linarith only [h8]
    linarith only [hdiv]
  have hη_beta_gamma : (η * β / γ) * 2 ≤ 1 / 4 := by
    have hsq6 : (1 : ℝ) ≤ √6 := Real.one_le_sqrt.mpr (by norm_num)
    have h40 : 40 * β * η ≤ γ := by
      have h1 : 40 * β ≤ 40 * √6 * β * 1 * (0 + 1) * (1 : ℝ) := by nlinarith only [hβ0, hsq6]
      exact (mul_le_mul_of_nonneg_right h1 hη0.le).trans (by linarith only [hadm5])
    have hdiv : (η * β / γ) * 2 ≤ 1 / 20 := by
      rw [mul_comm, ← mul_div_assoc, div_le_iff₀ hγ0]
      linarith only [h40]
    linarith only [hdiv]
  have hη_step16 : η * (1 / 16) ≤ 1 / 16 := by
    have hη_le1 : η ≤ 1 := by
      have hc : 1 ≤ 12 * (2 * (1 * (1 / 1) + (1 / 1 ^ 2) * 1 ^ 2) +
          β * (1 * 2 + 1 ^ 2)) := by linarith only [hβ0]
      nlinarith only [hadm1, hc]
    linarith only [hη_le1]
  induction t with
  | zero =>
      intro ω₀
      simp only [penaltyRun_zero, WitnessInv, witnessInit]
      have hη_div_θ_nn : 0 ≤ η / θ := div_nonneg hη0.le hθ0.le
      have hz0 : (0 : ℝ) - (η / θ) * (-(1 / 32 : ℝ)) ≤ 7 / 2 := by
        nlinarith only [hη_div_θ_nn, hη_theta]
      have hz1 : -(1 : ℝ) ≤ (0 : ℝ) - (η / θ) * (-(1 / 32 : ℝ) + 0) -
          (η * β / γ) * max (0 : ℝ) 0 := by
        norm_num
        linarith only [hη_div_θ_nn]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, by positivity,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        hz0, hz1⟩
  | succ t ih =>
      rintro ⟨hist, draw⟩
      rw [penaltyRun_succ]
      exact witness_step_invariant hθ0 hθ1 hγ0 hγ1 hβ0 hη0 hη_theta hη_beta_theta
        hη_beta_gamma hη_step16 (ih hist) draw

private lemma witness_jacobian_reg {w : ℝ} (hw0 : -(2 : ℝ) ≤ w) (hw1 : w ≤ 4) :
    (1 / 20 : ℝ) * ‖posPartVec (fun _ : Fin 1 ↦ witnessConstraint w)‖ ≤
      ‖jacobianLinComb (fun _ : Fin 1 ↦ witnessConstraintGrad) w
        (fun _ ↦ max (witnessConstraint w) 0)‖ := by
  have hw_sq : w ^ 2 ≤ 16 := by
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ 4 - w by linarith only [hw1])
      (show (0 : ℝ) ≤ 4 + w by linarith only [hw0])]
  have hcg_lo : (1 / 20 : ℝ) ≤ witnessConstraintGrad w := by
    rw [witnessConstraintGrad]
    have h17 : 1 + w ^ 2 ≤ 20 := by linarith only [hw_sq]
    have h20 : (1 / 20 : ℝ) = (20 : ℝ)⁻¹ := by norm_num
    rw [h20]
    exact inv_anti₀ (by positivity) h17
  have hnorm_pos : ‖posPartVec (fun _ : Fin 1 ↦ witnessConstraint w)‖ =
      max (witnessConstraint w) 0 := by
    have hsq := norm_posPartVec_sq (fun _ : Fin 1 ↦ witnessConstraint w)
    rw [Fin.sum_univ_one] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (le_max_right _ _)).mp hsq
  have hjac_eq : ‖jacobianLinComb (fun _ : Fin 1 ↦ witnessConstraintGrad) w
        (fun _ ↦ max (witnessConstraint w) 0)‖ =
      max (witnessConstraint w) 0 * witnessConstraintGrad w := by
    rw [jacobianLinComb_apply, Fin.sum_univ_one, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (le_max_right _ _) (by rw [witnessConstraintGrad]; positivity))]
  rw [hnorm_pos, hjac_eq]
  exact (mul_le_mul_of_nonneg_right hcg_lo (le_max_right _ _)).trans_eq (mul_comm _ _)

private lemma witness_step1_violated (c_β : ℝ) (hcβ : 1 ≤ c_β)
    (ω : Hist Unit (StepDraw 1 1 1 1 Unit) 1) :
    let β := paperBeta c_β (1 / 10) (1 / 20)
    let θ := paperTheta 1 1 1 1 1 1 1 1 1 2 0 0 c_β (1 / 10) (1 / 20)
    let γ := paperGamma 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20)
    let η := paperEta 1 1 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20)
    let w₁ := (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
      (fun _ w _ ↦ witnessScore w) (fun _ w _ ↦ witnessScore w)
      (fun _ w _ ↦ witnessScoreGrad w) (fun _ w _ ↦ witnessScoreGrad w)
      (fun _ w _ ↦ witnessConstraint w) (fun _ w _ ↦ witnessConstraintGrad w)
      witnessInit 1 ω).w
    0 < witnessConstraint w₁ ∧ 0 < ‖posPartVec (fun _ : Fin 1 ↦ witnessConstraint w₁)‖ := by
  intro β θ γ η w₁
  have hη0 : 0 < η := paperEta_pos le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    zero_le_one one_pos zero_le_one zero_le_one zero_le_one zero_le_one (by norm_num)
    le_rfl le_rfl (lt_of_lt_of_le zero_lt_one hcβ) (by norm_num) (by norm_num)
  have hw₁_eq : w₁ = η * (1 / 32 : ℝ) := by
    rcases ω with ⟨ω₀, draw⟩
    dsimp [w₁]
    simp [penaltyRun_succ, penaltyRun_zero, penaltyStep_w, witnessInit, smul_eq_mul]
  have hw₁_pos : 0 < w₁ := by rw [hw₁_eq]; positivity
  have hcon_pos : 0 < witnessConstraint w₁ := by
    rw [witnessConstraint, Real.arctan_pos]
    exact hw₁_pos
  have hnorm_pos : ‖posPartVec (fun _ : Fin 1 ↦ witnessConstraint w₁)‖ =
      witnessConstraint w₁ := by
    have hsq := norm_posPartVec_sq (fun _ : Fin 1 ↦ witnessConstraint w₁)
    rw [Fin.sum_univ_one, max_eq_left hcon_pos.le] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) hcon_pos.le).mp hsq
  exact ⟨hcon_pos, by rwa [hnorm_pos]⟩

/-- Unconditional, non-degenerate joint non-vacuity witness for
`theorem3_retention_penalty_complexity`: on `W = ℝ` with `n₀ = 1`, `m = 1`, `ε = 1 / 10`,
`δ = 1 / 20`, non-constant bounded smooth score `g`, smooth retention constraint `h` (`h 0 0 ≤ 0`,
`gradH 0 0 ≠ 0`), and feasible initialization `w₀ = 0`, all regularity, variance, measurability,
range, and trajectory-Jacobian hypotheses hold simultaneously, `0 < T`, the first iterate `w¹`
strictly violates `h 0 w¹ > 0`, and all `theorem3_retention_penalty_complexity` KKT complexity
bounds are witnessed. -/
theorem exists_theorem3_retention_penalty_complexity_witness :
    ∃ (g gradG h gradH : Fin 1 → ℝ → ℝ) (init : Unit → PenaltyIter ℝ 1 1),
      let μ₀ : Measure Unit := Measure.dirac ()
      let μ : Measure Unit := Measure.dirac ()
      let gHat : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ g i w
      let gradGHat : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ gradG i w
      let hHat : Fin 1 → ℝ → Unit → ℝ := fun k w _ ↦ h k w
      let gradHHat : Fin 1 → ℝ → Unit → ℝ := fun k w _ ↦ gradH k w
      let β := paperBeta 1 (1 / 10) (1 / 20)
      let θ := paperTheta 1 1 1 1 1 1 1 1 1 2 0 0 1 (1 / 10) (1 / 20)
      let γ := paperGamma 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 1 (1 / 10) (1 / 20)
      let η := paperEta 1 1 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 1 (1 / 10) (1 / 20)
      let initVarF := ∫ ω₀, gradVarF 1 g g gradG gradG (init ω₀) ∂μ₀
      let T := paperIterations 1 1 1 1 1 1 1 1 1 1 1 3 1 1 2 0 0 0 0 1 (1 / 10) (1 / 20)
        initVarF
      let C := paperComplexityConst 1 1 1 1 1 1 1 1 1 1 1 3 1 1 2 0 0 0 0 initVarF
      let P_out :=
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))).prod
          (histMeasure μ₀ (stepMeasure 1 1 1 1 μ) T)
      let wOut : Fin T × Hist Unit (StepDraw 1 1 1 1 Unit) T → ℝ := fun q ↦
        (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
          gHat gHat gradGHat gradGHat hHat gradHHat init
          (q.1.1 + 1) (histPrefix (Nat.succ_le_of_lt q.1.2) q.2)).w
      let G_F : ℝ := 2 * (1 / 1) * 1
      g 0 0 ≠ g 0 1 ∧
      h 0 0 ≤ 0 ∧
      gradH 0 0 ≠ 0 ∧
      (∀ ω : Hist Unit (StepDraw 1 1 1 1 Unit) 1,
        0 < h 0 (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
          gHat gHat gradGHat gradGHat hHat gradHHat init 1 ω).w) ∧
      ScoreSmoothBounded 1 1 1 3 g g gradG gradG ∧
      ConstraintSmoothBounded 1 1 2 h gradH ∧
      (∀ i : Fin 1, EstimatorVarianceBound μ 0 0 1 (g i) (gradG i) (gHat i) (gradGHat i)) ∧
      (∀ k : Fin 1, EstimatorVarianceBound μ 0 0 1 (h k) (gradH k) (hHat k) (gradHHat k)) ∧
      (∀ ω₀, (init ω₀).w = 0) ∧
      (∀ ω₀, (init ω₀).v₂ = 0) ∧
      (∀ ω₀ k, (init ω₀).u k = h k 0) ∧
      (∀ ω₀ i, (init ω₀).u₁ i ∈ Set.Icc (1 : ℝ) 3) ∧
      (∀ ω₀ i, (init ω₀).u₂ i ∈ Set.Icc (1 : ℝ) 3) ∧
      MeasurablePenaltyIter init ∧
      Integrable (fun ω₀ ↦ gradVarF 1 g g gradG gradG (init ω₀)) μ₀ ∧
      (∀ i, Measurable (fun p : ℝ × Unit ↦ gHat i p.1 p.2)) ∧
      (∀ i, Measurable (fun p : ℝ × Unit ↦ gradGHat i p.1 p.2)) ∧
      (∀ k, Measurable (fun p : ℝ × Unit ↦ hHat k p.1 p.2)) ∧
      (∀ k, Measurable (fun p : ℝ × Unit ↦ gradHHat k p.1 p.2)) ∧
      (∀ i w ξ, gHat i w ξ ∈ Set.Icc (1 : ℝ) 3) ∧
      (∀ (t : Fin T) (ω : Hist Unit (StepDraw 1 1 1 1 Unit) (t.1 + 1)),
        let w := (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
          gHat gHat gradGHat gradGHat hHat gradHHat init (t.1 + 1) ω).w
        (1 / 20 : ℝ) * ‖posPartVec (fun k ↦ h k w)‖ ≤
          ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖) ∧
      0 < T ∧
      (T : ℝ) ≤ C * (1 / 10 : ℝ)⁻¹ ^ 7 * (1 / 20 : ℝ)⁻¹ ^ 3 + 1 ∧
      (∀ q k, 0 ≤ penaltyMultiplier β h (wOut q) k) ∧
      ∫ q, ‖compositionalGrad 1 g g gradG gradG (wOut q) +
          jacobianLinComb gradH (wOut q) (penaltyMultiplier β h (wOut q))‖ ∂P_out ≤ 1 / 10 ∧
      ∫ q, ‖posPartVec (fun k ↦ h k (wOut q))‖ ∂P_out ≤
        √(2 * (G_F ^ 2 + (1 / 10 : ℝ) ^ 2)) * (1 : ℝ) * (1 / 10 : ℝ) ∧
      ∫ q, (∑ k : Fin 1, penaltyMultiplier β h (wOut q) k * max (h k (wOut q)) 0) ∂P_out ≤
        (2 * (1 : ℝ) * (G_F ^ 2 + (1 / 10 : ℝ) ^ 2) / (1 / 20 : ℝ)) * (1 / 10 : ℝ) ∧
      ∫ q, (∑ k : Fin 1, |penaltyMultiplier β h (wOut q) k * h k (wOut q)|) ∂P_out ≤
        (2 * (1 : ℝ) * (G_F ^ 2 + (1 / 10 : ℝ) ^ 2) / (1 / 20 : ℝ)) * (1 / 10 : ℝ) := by
  let g : Fin 1 → ℝ → ℝ := fun _ ↦ witnessScore
  let gradG : Fin 1 → ℝ → ℝ := fun _ ↦ witnessScoreGrad
  let h : Fin 1 → ℝ → ℝ := fun _ ↦ witnessConstraint
  let gradH : Fin 1 → ℝ → ℝ := fun _ ↦ witnessConstraintGrad
  let μ₀ : Measure Unit := Measure.dirac ()
  let μ : Measure Unit := Measure.dirac ()
  let gHat : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ g i w
  let gradGHat : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ gradG i w
  let hHat : Fin 1 → ℝ → Unit → ℝ := fun k w _ ↦ h k w
  let gradHHat : Fin 1 → ℝ → Unit → ℝ := fun k w _ ↦ gradH k w
  let β := paperBeta 1 (1 / 10) (1 / 20)
  let θ := paperTheta 1 1 1 1 1 1 1 1 1 2 0 0 1 (1 / 10) (1 / 20)
  let γ := paperGamma 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 1 (1 / 10) (1 / 20)
  let η := paperEta 1 1 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 1 (1 / 10) (1 / 20)
  let initVarF := ∫ ω₀, gradVarF 1 g g gradG gradG (witnessInit ω₀) ∂μ₀
  let T := paperIterations 1 1 1 1 1 1 1 1 1 1 1 3 1 1 2 0 0 0 0 1 (1 / 10) (1 / 20) initVarF
  have hg_ne : g 0 0 ≠ g 0 1 := by
    change witnessScore 0 ≠ witnessScore 1
    simp only [witnessScore, zero_div, Real.sin_zero, mul_zero, sub_zero]
    have hsin_pos : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    linarith only [hsin_pos]
  have hw₀ : ∀ k : Fin 1, h k 0 ≤ 0 := fun _ ↦ by
    change witnessConstraint 0 ≤ 0
    simp [witnessConstraint]
  have hgradH_ne : gradH 0 0 ≠ 0 := by
    change witnessConstraintGrad 0 ≠ 0
    rw [witnessConstraintGrad]
    norm_num
  have hinit_w : ∀ ω₀, (witnessInit ω₀).w = 0 := fun _ ↦ rfl
  have hinit_v2 : ∀ ω₀, (witnessInit ω₀).v₂ = 0 := fun _ ↦ rfl
  have hinit_u : ∀ ω₀ k, (witnessInit ω₀).u k = h k 0 := fun _ _ ↦ by
    change 0 = witnessConstraint 0
    simp [witnessConstraint]
  have hinit_u₁ : ∀ ω₀ i, (witnessInit ω₀).u₁ i ∈ Set.Icc (1 : ℝ) 3 := fun _ _ ↦ by
    simp only [witnessInit, Set.mem_Icc]
    norm_num
  have hinit_u₂ : ∀ ω₀ i, (witnessInit ω₀).u₂ i ∈ Set.Icc (1 : ℝ) 3 := fun _ _ ↦ by
    simp only [witnessInit, Set.mem_Icc]
    norm_num
  have hinit_m : MeasurablePenaltyIter witnessInit := witness_measurablePenaltyIter
  have hinit_v1 : Integrable (fun ω₀ ↦ gradVarF 1 g g gradG gradG (witnessInit ω₀)) μ₀ :=
    (integrable_const (gradVarF 1 g g gradG gradG (witnessInit ()))).congr
      (Filter.Eventually.of_forall fun () ↦ rfl)
  have hest : ∀ i : Fin 1, EstimatorVarianceBound μ 0 0 1 (g i) (gradG i) (gHat i) (gradGHat i) :=
    fun _ ↦ witness_exact_estimatorVarianceBound witnessScore witnessScoreGrad
  have hestH : ∀ k : Fin 1, EstimatorVarianceBound μ 0 0 1 (h k) (gradH k) (hHat k) (gradHHat k) :=
    fun _ ↦ witness_exact_estimatorVarianceBound witnessConstraint witnessConstraintGrad
  obtain ⟨hg_cont, _, hgradG_cont, _⟩ := continuous_score_grad scoreSmoothBounded_witnessScore
  obtain ⟨hh_cont, hgradH_cont⟩ :=
    continuous_constraint_grad constraintSmoothBounded_witnessConstraint
  have hmg : ∀ i : Fin 1, Measurable (fun p : ℝ × Unit ↦ gHat i p.1 p.2) := fun i ↦
    (hg_cont i).measurable.comp measurable_fst
  have hmgg : ∀ i : Fin 1, Measurable (fun p : ℝ × Unit ↦ gradGHat i p.1 p.2) := fun i ↦
    (hgradG_cont i).measurable.comp measurable_fst
  have hmh : ∀ k : Fin 1, Measurable (fun p : ℝ × Unit ↦ hHat k p.1 p.2) := fun k ↦
    (hh_cont k).measurable.comp measurable_fst
  have hmgh : ∀ k : Fin 1, Measurable (fun p : ℝ × Unit ↦ gradHHat k p.1 p.2) := fun k ↦
    (hgradH_cont k).measurable.comp measurable_fst
  rcases (scoreSmoothBounded_def _ _ _ _ _ _ _ _).mp scoreSmoothBounded_witnessScore with
    ⟨_, _, _, _, _, _, _, hscore_Icc, _⟩
  have hbdd_g : ∀ i w ξ, gHat i w ξ ∈ Set.Icc (1 : ℝ) 3 := fun i w _ ↦ hscore_Icc i w
  have hjac :
      ∀ (t : Fin T) (ω : Hist Unit (StepDraw 1 1 1 1 Unit) (t.1 + 1)),
        let w := (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
          gHat gHat gradGHat gradGHat hHat gradHHat witnessInit (t.1 + 1) ω).w
        (1 / 20 : ℝ) * ‖posPartVec (fun k ↦ h k w)‖ ≤
          ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖ := fun t ω ↦ by
    have hinv := witness_run_invariant 1 le_rfl (t.1 + 1) ω
    exact witness_jacobian_reg hinv.1 hinv.2.1
  have hthm := theorem3_retention_penalty_complexity (W := ℝ) (Ω₀ := Unit) (Ξ := Unit)
    (μ₀ := μ₀) (μ := μ) (n₀ := 1) (b₀ := 1) (m := 1) (bc := 1) (b₁ := 1) (b₂ := 1) (b_k := 1)
    le_rfl le_rfl le_rfl le_rfl
    (τ := 1) (δ := 1 / 20) (L_g := 1) (L_dg := 1) (c_g := 1) (C_g := 3)
    (L_h := 1) (L_dh := 1) (C_h := 2) (σ_g := 0) (σ_dg := 0) (σ_h := 0) (σ_dh := 0)
    (ε := 1 / 10)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hw₀ hinit_w hinit_v2 hinit_u hinit_u₁ hinit_u₂ hinit_m hinit_v1
    scoreSmoothBounded_witnessScore constraintSmoothBounded_witnessConstraint
    hest hest hestH hmg hmg hmgg hmgg hmh hmgh hbdd_g hbdd_g hjac
  rcases hthm with
    ⟨hT_pos, hT_le, hlam_nn, _, _, _, _, hstat, hpos, hc1, hc2⟩
  rw [Nat.cast_one] at hpos hc1 hc2
  have hstep1 : ∀ ω : Hist Unit (StepDraw 1 1 1 1 Unit) 1,
      0 < h 0 (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
        gHat gHat gradGHat gradGHat hHat gradHHat witnessInit 1 ω).w := fun ω ↦
    (witness_step1_violated 1 le_rfl ω).1
  exact ⟨g, gradG, h, gradH, witnessInit, hg_ne, hw₀ 0, hgradH_ne, hstep1,
    scoreSmoothBounded_witnessScore, constraintSmoothBounded_witnessConstraint,
    hest, hestH, hinit_w, hinit_v2, hinit_u, hinit_u₁, hinit_u₂, hinit_m, hinit_v1,
    hmg, hmgg, hmh, hmgh, hbdd_g, hjac, hT_pos, hT_le, hlam_nn, hstat, hpos, hc1, hc2⟩

/-- Unconditional, non-degenerate joint non-vacuity witness for
`theorem3_unit_kkt_of_scaled_beta`: instantiating the same smooth bounded compositional problem
and constraint at `n₀ = 1`, `m = 1`, `ε = 1 / 10`, `δ = 1 / 20`, and scaled penalty factor
`c_β = paperUnitBetaScale 1 1 1 1 (1 / 20) ≥ 1`, proves simultaneous satisfiability of all
hypotheses of `theorem3_unit_kkt_of_scaled_beta` (including nontrivial score `g 0 0 ≠ g 0 1`,
feasible start `h 0 0 ≤ 0`, `gradH 0 0 ≠ 0`, strict intermediate constraint violation `0 < h 0 w¹`,
and trajectory-uniform Jacobian regularity) and delivers all literal `≤ 1 / 10` KKT residuals. -/
theorem exists_theorem3_unit_kkt_witness :
    ∃ (g gradG h gradH : Fin 1 → ℝ → ℝ) (init : Unit → PenaltyIter ℝ 1 1),
      let μ₀ : Measure Unit := Measure.dirac ()
      let μ : Measure Unit := Measure.dirac ()
      let gHat : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ g i w
      let gradGHat : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ gradG i w
      let hHat : Fin 1 → ℝ → Unit → ℝ := fun k w _ ↦ h k w
      let gradHHat : Fin 1 → ℝ → Unit → ℝ := fun k w _ ↦ gradH k w
      let c_β := paperUnitBetaScale 1 1 1 1 (1 / 20)
      let β := paperBeta c_β (1 / 10) (1 / 20)
      let θ := paperTheta 1 1 1 1 1 1 1 1 1 2 0 0 c_β (1 / 10) (1 / 20)
      let γ := paperGamma 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20)
      let η := paperEta 1 1 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20)
      let initVarF := ∫ ω₀, gradVarF 1 g g gradG gradG (init ω₀) ∂μ₀
      let T := paperIterations 1 1 1 1 1 1 1 1 1 1 1 3 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20)
        initVarF
      let C_unit := paperUnitComplexityConst 1 1 1 1 1 1 1 1 1 1 1 3 1 1 2 0 0 0 0 initVarF
      let P_out :=
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin T))).prod
          (histMeasure μ₀ (stepMeasure 1 1 1 1 μ) T)
      let wOut : Fin T × Hist Unit (StepDraw 1 1 1 1 Unit) T → ℝ := fun q ↦
        (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
          gHat gHat gradGHat gradGHat hHat gradHHat init
          (q.1.1 + 1) (histPrefix (Nat.succ_le_of_lt q.1.2) q.2)).w
      let lam : Fin T × Hist Unit (StepDraw 1 1 1 1 Unit) T → Fin 1 → ℝ :=
        fun q ↦ penaltyMultiplier β h (wOut q)
      g 0 0 ≠ g 0 1 ∧
      h 0 0 ≤ 0 ∧
      gradH 0 0 ≠ 0 ∧
      (∀ ω : Hist Unit (StepDraw 1 1 1 1 Unit) 1,
        0 < h 0 (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
          gHat gHat gradGHat gradGHat hHat gradHHat init 1 ω).w) ∧
      ScoreSmoothBounded 1 1 1 3 g g gradG gradG ∧
      ConstraintSmoothBounded 1 1 2 h gradH ∧
      (∀ i : Fin 1, EstimatorVarianceBound μ 0 0 1 (g i) (gradG i) (gHat i) (gradGHat i)) ∧
      (∀ k : Fin 1, EstimatorVarianceBound μ 0 0 1 (h k) (gradH k) (hHat k) (gradHHat k)) ∧
      (∀ ω₀, (init ω₀).w = 0) ∧
      (∀ ω₀, (init ω₀).v₂ = 0) ∧
      (∀ ω₀ k, (init ω₀).u k = h k 0) ∧
      (∀ ω₀ i, (init ω₀).u₁ i ∈ Set.Icc (1 : ℝ) 3) ∧
      (∀ ω₀ i, (init ω₀).u₂ i ∈ Set.Icc (1 : ℝ) 3) ∧
      MeasurablePenaltyIter init ∧
      Integrable (fun ω₀ ↦ gradVarF 1 g g gradG gradG (init ω₀)) μ₀ ∧
      (∀ i, Measurable (fun p : ℝ × Unit ↦ gHat i p.1 p.2)) ∧
      (∀ i, Measurable (fun p : ℝ × Unit ↦ gradGHat i p.1 p.2)) ∧
      (∀ k, Measurable (fun p : ℝ × Unit ↦ hHat k p.1 p.2)) ∧
      (∀ k, Measurable (fun p : ℝ × Unit ↦ gradHHat k p.1 p.2)) ∧
      (∀ i w ξ, gHat i w ξ ∈ Set.Icc (1 : ℝ) 3) ∧
      (∀ (t : Fin T) (ω : Hist Unit (StepDraw 1 1 1 1 Unit) (t.1 + 1)),
        let w := (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
          gHat gHat gradGHat gradGHat hHat gradHHat init (t.1 + 1) ω).w
        (1 / 20 : ℝ) * ‖posPartVec (fun k ↦ h k w)‖ ≤
          ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖) ∧
      0 < T ∧
      (T : ℝ) ≤ C_unit * (1 / 10 : ℝ)⁻¹ ^ 7 * (1 / 20 : ℝ)⁻¹ ^ 6 + 1 ∧
      (∀ q k, 0 ≤ lam q k) ∧
      ∫ q, ‖compositionalGrad 1 g g gradG gradG (wOut q) +
          jacobianLinComb gradH (wOut q) (lam q)‖ ∂P_out ≤ 1 / 10 ∧
      ∫ q, ‖posPartVec (fun k ↦ h k (wOut q))‖ ∂P_out ≤ 1 / 10 ∧
      ∫ q, (∑ k : Fin 1, lam q k * max (h k (wOut q)) 0) ∂P_out ≤ 1 / 10 ∧
      ∫ q, (∑ k : Fin 1, |lam q k * h k (wOut q)|) ∂P_out ≤ 1 / 10 := by
  let g : Fin 1 → ℝ → ℝ := fun _ ↦ witnessScore
  let gradG : Fin 1 → ℝ → ℝ := fun _ ↦ witnessScoreGrad
  let h : Fin 1 → ℝ → ℝ := fun _ ↦ witnessConstraint
  let gradH : Fin 1 → ℝ → ℝ := fun _ ↦ witnessConstraintGrad
  let μ₀ : Measure Unit := Measure.dirac ()
  let μ : Measure Unit := Measure.dirac ()
  let gHat : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ g i w
  let gradGHat : Fin 1 → ℝ → Unit → ℝ := fun i w _ ↦ gradG i w
  let hHat : Fin 1 → ℝ → Unit → ℝ := fun k w _ ↦ h k w
  let gradHHat : Fin 1 → ℝ → Unit → ℝ := fun k w _ ↦ gradH k w
  let c_β := paperUnitBetaScale 1 1 1 1 (1 / 20)
  let β := paperBeta c_β (1 / 10) (1 / 20)
  let θ := paperTheta 1 1 1 1 1 1 1 1 1 2 0 0 c_β (1 / 10) (1 / 20)
  let γ := paperGamma 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20)
  let η := paperEta 1 1 1 1 1 1 1 1 1 1 1 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20)
  let initVarF := ∫ ω₀, gradVarF 1 g g gradG gradG (witnessInit ω₀) ∂μ₀
  let T := paperIterations 1 1 1 1 1 1 1 1 1 1 1 3 1 1 2 0 0 0 0 c_β (1 / 10) (1 / 20)
    initVarF
  have hcβ1 : 1 ≤ c_β := one_le_paperUnitBetaScale 1 1 1 1 (1 / 20)
  have hg_ne : g 0 0 ≠ g 0 1 := by
    change witnessScore 0 ≠ witnessScore 1
    simp only [witnessScore, zero_div, Real.sin_zero, mul_zero, sub_zero]
    have hsin_pos : 0 < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
    linarith only [hsin_pos]
  have hw₀ : ∀ k : Fin 1, h k 0 ≤ 0 := fun _ ↦ by
    change witnessConstraint 0 ≤ 0
    simp [witnessConstraint]
  have hgradH_ne : gradH 0 0 ≠ 0 := by
    change witnessConstraintGrad 0 ≠ 0
    rw [witnessConstraintGrad]
    norm_num
  have hinit_w : ∀ ω₀, (witnessInit ω₀).w = 0 := fun _ ↦ rfl
  have hinit_v2 : ∀ ω₀, (witnessInit ω₀).v₂ = 0 := fun _ ↦ rfl
  have hinit_u : ∀ ω₀ k, (witnessInit ω₀).u k = h k 0 := fun _ _ ↦ by
    change 0 = witnessConstraint 0
    simp [witnessConstraint]
  have hinit_u₁ : ∀ ω₀ i, (witnessInit ω₀).u₁ i ∈ Set.Icc (1 : ℝ) 3 := fun _ _ ↦ by
    simp only [witnessInit, Set.mem_Icc]
    norm_num
  have hinit_u₂ : ∀ ω₀ i, (witnessInit ω₀).u₂ i ∈ Set.Icc (1 : ℝ) 3 := fun _ _ ↦ by
    simp only [witnessInit, Set.mem_Icc]
    norm_num
  have hinit_m : MeasurablePenaltyIter witnessInit := witness_measurablePenaltyIter
  have hinit_v1 : Integrable (fun ω₀ ↦ gradVarF 1 g g gradG gradG (witnessInit ω₀)) μ₀ :=
    (integrable_const (gradVarF 1 g g gradG gradG (witnessInit ()))).congr
      (Filter.Eventually.of_forall fun () ↦ rfl)
  have hest : ∀ i : Fin 1, EstimatorVarianceBound μ 0 0 1 (g i) (gradG i) (gHat i) (gradGHat i) :=
    fun _ ↦ witness_exact_estimatorVarianceBound witnessScore witnessScoreGrad
  have hestH : ∀ k : Fin 1, EstimatorVarianceBound μ 0 0 1 (h k) (gradH k) (hHat k) (gradHHat k) :=
    fun _ ↦ witness_exact_estimatorVarianceBound witnessConstraint witnessConstraintGrad
  obtain ⟨hg_cont, _, hgradG_cont, _⟩ := continuous_score_grad scoreSmoothBounded_witnessScore
  obtain ⟨hh_cont, hgradH_cont⟩ :=
    continuous_constraint_grad constraintSmoothBounded_witnessConstraint
  have hmg : ∀ i : Fin 1, Measurable (fun p : ℝ × Unit ↦ gHat i p.1 p.2) := fun i ↦
    (hg_cont i).measurable.comp measurable_fst
  have hmgg : ∀ i : Fin 1, Measurable (fun p : ℝ × Unit ↦ gradGHat i p.1 p.2) := fun i ↦
    (hgradG_cont i).measurable.comp measurable_fst
  have hmh : ∀ k : Fin 1, Measurable (fun p : ℝ × Unit ↦ hHat k p.1 p.2) := fun k ↦
    (hh_cont k).measurable.comp measurable_fst
  have hmgh : ∀ k : Fin 1, Measurable (fun p : ℝ × Unit ↦ gradHHat k p.1 p.2) := fun k ↦
    (hgradH_cont k).measurable.comp measurable_fst
  rcases (scoreSmoothBounded_def _ _ _ _ _ _ _ _).mp scoreSmoothBounded_witnessScore with
    ⟨_, _, _, _, _, _, _, hscore_Icc, _⟩
  have hbdd_g : ∀ i w ξ, gHat i w ξ ∈ Set.Icc (1 : ℝ) 3 := fun i w _ ↦ hscore_Icc i w
  have hjac :
      ∀ (t : Fin T) (ω : Hist Unit (StepDraw 1 1 1 1 Unit) (t.1 + 1)),
        let w := (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
          gHat gHat gradGHat gradGHat hHat gradHHat witnessInit (t.1 + 1) ω).w
        (1 / 20 : ℝ) * ‖posPartVec (fun k ↦ h k w)‖ ≤
          ‖jacobianLinComb gradH w (fun k ↦ max (h k w) 0)‖ := fun t ω ↦ by
    have hinv := witness_run_invariant c_β hcβ1 (t.1 + 1) ω
    exact witness_jacobian_reg hinv.1 hinv.2.1
  have hthm := theorem3_unit_kkt_of_scaled_beta (W := ℝ) (Ω₀ := Unit) (Ξ := Unit)
    (μ₀ := μ₀) (μ := μ) (n₀ := 1) (b₀ := 1) (m := 1) (bc := 1) (b₁ := 1) (b₂ := 1) (b_k := 1)
    le_rfl le_rfl le_rfl le_rfl
    (τ := 1) (δ := 1 / 20) (L_g := 1) (L_dg := 1) (c_g := 1) (C_g := 3)
    (L_h := 1) (L_dh := 1) (C_h := 2) (σ_g := 0) (σ_dg := 0) (σ_h := 0) (σ_dh := 0)
    (ε := 1 / 10)
    zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hw₀ hinit_w hinit_v2 hinit_u hinit_u₁ hinit_u₂ hinit_m hinit_v1
    scoreSmoothBounded_witnessScore constraintSmoothBounded_witnessConstraint
    hest hest hestH hmg hmg hmgg hmgg hmh hmgh hbdd_g hbdd_g hjac
  rcases hthm with
    ⟨hT_pos, hT_le, hlam_nn, _, _, _, _, hstat, hpos, hc1, hc2⟩
  have hstep1 : ∀ ω : Hist Unit (StepDraw 1 1 1 1 Unit) 1,
      0 < h 0 (penaltyRun (b₀ := 1) (bc := 1) 1 β γ γ θ η
        gHat gHat gradGHat gradGHat hHat gradHHat witnessInit 1 ω).w := fun ω ↦
    (witness_step1_violated c_β hcβ1 ω).1
  exact ⟨g, gradG, h, gradH, witnessInit, hg_ne, hw₀ 0, hgradH_ne, hstep1,
    scoreSmoothBounded_witnessScore, constraintSmoothBounded_witnessConstraint,
    hest, hestH, hinit_w, hinit_v2, hinit_u, hinit_u₁, hinit_u₂, hinit_m, hinit_v1,
    hmg, hmgg, hmh, hmgh, hbdd_g, hjac, hT_pos, hT_le, hlam_nn, hstat, hpos, hc1, hc2⟩

end Witness

end Papers.arxiv_2410_03955
