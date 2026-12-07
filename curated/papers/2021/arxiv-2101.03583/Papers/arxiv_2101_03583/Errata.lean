module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changxin Qiu, Aaron Bendickson, Joshua
   Kalyanapu, Jue Yan, "Accuracy and Architecture Studies of Residual Neural Network solving
   Ordinary Differential Equations", arXiv:2101.03583, https://arxiv.org/abs/2101.03583.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03583.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-!
# Genuine-Carrier Counterexamples for Section 3.1 Source Discrepancies

This module formalizes self-contained, smooth, globally Lipschitz autonomous ODE counterexamples
verifying the three mathematical discrepancies in Section 3.1 of Changxin Qiu, Aaron Bendickson,
Joshua Kalyanapu, and Jue Yan, *Accuracy and Architecture Studies of Residual Neural Network
solving Ordinary Differential Equations* (`arXiv:2101.03583v1`,
`Accuracy_and_architecture_studies_of_DNN.tex`), documented in
`README.md#formalization-notes`. Every counterexample satisfies all standing hypotheses of
the paper (`n ≥ 1`, globally Lipschitz `C^∞` autonomous vector fields on
`EuclideanSpace ℝ (Fin n)`, exact classical trajectory, and time step `Δ = 1 / 10` as in Section
3.2). All results in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Discrepancy 1 (vector weighted mean-value equalities fail for `n = 2`)**:
  `harmonicCenterField`, `harmonicCenterSol`, `lipschitzWith_harmonicCenterField`,
  `contDiff_harmonicCenterField`, `isAutonomousIVPSolution_harmonicCenterSol`,
  `norm_deriv_harmonicCenter_slope`, `norm_iteratedDeriv_two_harmonicCenter_slope`,
  `not_exists_eta_forwardEuler_mvt_eq`, `not_exists_eta_rk2_trapezoidal_mvt_eq`.
- **Discrepancy 2 (stage-difference vs initial-value increment identity fails at `y₁ = x(t₀)`)**:
  `scalarExpField`, `scalarExpSol`, `lipschitzWith_scalarExpField`,
  `contDiff_scalarExpField`, `isAutonomousIVPSolution_scalarExpSol`,
  `rk4_increment_self_sub_norm_eq_zero`, `rk4_stage_sub_exact_slopes_norm_pos`,
  `rk4_stage_diff_ne_increment_self_diff`.
- **Discrepancy 3 (`Δ`-independent `C Δ^{k+1}` bound on `(0, 1/10]` fails under positive
  round-off error `ε_mach > 0`)**:
  `zeroField2`, `zeroSol2`, `constBiasResNet2`, `hasRectArch_constBiasResNet2`,
  `norm_step_constBiasResNet2_sub_forwardEulerTarget`,
  `norm_localTruncationError_zeroField2`, `not_exists_const_resnet_error_of_pos_roundoff`,
  `not_exists_const_resnet_error_machine_eps`.

## Source correspondence

From `Accuracy_and_architecture_studies_of_DNN.tex`:

- Section 3.1, Case I (``, line 485) and Case II
  (``, line 516): `not_exists_eta_forwardEuler_mvt_eq`,
  `not_exists_eta_rk2_trapezoidal_mvt_eq`.
- Section 3.1, Case III (lines 542–543): `rk4_increment_self_sub_norm_eq_zero`,
  `rk4_stage_sub_exact_slopes_norm_pos`, `rk4_stage_diff_ne_increment_self_diff`.
- Section 3.1, Theorem 1 (``, ``, lines 561–568):
  `not_exists_const_resnet_error_of_pos_roundoff`, `not_exists_const_resnet_error_machine_eps`.

## Formalization Notes

See `README.md#formalization-notes` for full prose explanations and
`Papers.arxiv_2101_03583.ErrorEstimates` for the sharp repaired bounds.
-/

public section

namespace Papers.arxiv_2101_03583

/-! ### Discrepancy 1: Single-Point Vector Mean-Value Equalities Fail in Dimension `n = 2` -/

/-- Planar skew-symmetric harmonic center vector field `u ↦ (-u 1, u 0)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def harmonicCenterField (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-u 1, u 0]

theorem harmonicCenterField_def :
    harmonicCenterField = fun u : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-u 1, u 0] := by rfl

@[simp, grind =] theorem harmonicCenterField_apply (u : EuclideanSpace ℝ (Fin 2)) :
    harmonicCenterField u = WithLp.toLp 2 ![-u 1, u 0] := by rfl

/-- `harmonicCenterField` preserves the Euclidean norm (`‖F u‖ = ‖u‖`). -/
theorem norm_harmonicCenterField (u : EuclideanSpace ℝ (Fin 2)) :
    ‖harmonicCenterField u‖ = ‖u‖ := by
  have hsq : ‖harmonicCenterField u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [harmonicCenterField_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  nlinarith [norm_nonneg (harmonicCenterField u), norm_nonneg u]

/-- `harmonicCenterField` is globally `1`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_harmonicCenterField : LipschitzWith 1 harmonicCenterField := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun u v ↦ ?_
  have hsub : harmonicCenterField u - harmonicCenterField v = harmonicCenterField (u - v) := by
    ext i; fin_cases i <;> simp [harmonicCenterField_apply]
    ring
  rw [hsub, norm_harmonicCenterField, NNReal.coe_one, one_mul]

/-- `harmonicCenterField` is `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_harmonicCenterField : ContDiff ℝ (⊤ : WithTop ℕ∞) harmonicCenterField := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  have heq : harmonicCenterField = fun u ↦ e.symm ![-((e u) 1), (e u) 0] := by rfl
  rw [heq]
  refine e.symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      e.toContinuousLinearMap).contDiff).neg
  · exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp e.toContinuousLinearMap).contDiff

/-- Exact unit-circle solution `t ↦ (cos t, sin t)` of `x' = harmonicCenterField x`. -/
noncomputable def harmonicCenterSol (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

theorem harmonicCenterSol_def :
    harmonicCenterSol = fun t : ℝ ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t] := by rfl

@[simp, grind =] theorem harmonicCenterSol_apply (t : ℝ) :
    harmonicCenterSol t = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by rfl

/-- `harmonicCenterSol t` has unit Euclidean norm for every `t : ℝ`. -/
theorem norm_harmonicCenterSol (t : ℝ) : ‖harmonicCenterSol t‖ = 1 := by
  have hsq : ‖harmonicCenterSol t‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two]
    simp only [harmonicCenterSol_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (harmonicCenterSol t)]

private lemma hasDerivAt_toLp_two {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![d₀, d₁]) t := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hfn : (fun s ↦ (WithLp.toLp 2 ![f₀ s, f₁ s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ f₀ s • e₀ + f₁ s • e₁ := by
    ext s i; fin_cases i <;> simp [e₀, e₁]
  have hd : (WithLp.toLp 2 ![d₀, d₁] : EuclideanSpace ℝ (Fin 2)) = d₀ • e₀ + d₁ • e₁ := by
    ext i; fin_cases i <;> simp [e₀, e₁]
  rw [hfn, hd]
  exact (h0.smul_const e₀).add (h1.smul_const e₁)

/-- `harmonicCenterSol` satisfies `x'(t) = harmonicCenterField (x(t))` for every `t : ℝ`. -/
theorem hasDerivAt_harmonicCenterSol (t : ℝ) :
    HasDerivAt harmonicCenterSol (harmonicCenterField (harmonicCenterSol t)) t := by
  simpa [harmonicCenterSol_def, harmonicCenterField_apply] using
    hasDerivAt_toLp_two (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)

/-- `harmonicCenterSol` solves the autonomous IVP for `harmonicCenterField` at `t₀ = 0`. -/
theorem isAutonomousIVPSolution_harmonicCenterSol :
    IsAutonomousIVPSolution harmonicCenterField 0 (harmonicCenterSol 0) harmonicCenterSol :=
  isAutonomousIVPSolution_iff.mpr ⟨rfl, hasDerivAt_harmonicCenterSol⟩

private lemma hasDerivAt_harmonicCenter_slope (t : ℝ) :
    HasDerivAt (fun s ↦ harmonicCenterField (harmonicCenterSol s)) (-harmonicCenterSol t) t := by
  have hfn : (fun s ↦ harmonicCenterField (harmonicCenterSol s)) =
      fun s ↦ WithLp.toLp 2 ![-Real.sin s, Real.cos s] := by
    ext s i; fin_cases i <;> simp [harmonicCenterField_apply, harmonicCenterSol_apply]
  have hrhs : -harmonicCenterSol t = WithLp.toLp 2 ![-Real.cos t, -Real.sin t] := by
    ext i; fin_cases i <;> simp [harmonicCenterSol_apply]
  rw [hfn, hrhs]
  exact hasDerivAt_toLp_two (Real.hasDerivAt_sin t).neg (Real.hasDerivAt_cos t)

/-- Along `harmonicCenterSol`, the first time derivative of `t ↦ F(x(t))` has constant norm `1`
for every `η : ℝ`. -/
theorem norm_deriv_harmonicCenter_slope (η : ℝ) :
    ‖deriv (fun t ↦ harmonicCenterField (harmonicCenterSol t)) η‖ = 1 := by
  rw [(hasDerivAt_harmonicCenter_slope η).deriv, norm_neg, norm_harmonicCenterSol]

/-- Along `harmonicCenterSol`, the second time derivative of `t ↦ F(x(t))` has constant norm `1`
for every `η : ℝ`. -/
theorem norm_iteratedDeriv_two_harmonicCenter_slope (η : ℝ) :
    ‖iteratedDeriv 2 (fun t ↦ harmonicCenterField (harmonicCenterSol t)) η‖ = 1 := by
  have hd1 : deriv (fun t ↦ harmonicCenterField (harmonicCenterSol t)) =
      fun t ↦ -harmonicCenterSol t := funext fun t ↦ (hasDerivAt_harmonicCenter_slope t).deriv
  have hd2 : HasDerivAt (fun t ↦ -harmonicCenterSol t)
      (-harmonicCenterField (harmonicCenterSol η)) η := (hasDerivAt_harmonicCenterSol η).neg
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv, norm_neg, norm_harmonicCenterField,
    norm_harmonicCenterSol]

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0) (hnn : ∀ t, 0 ≤ t → 0 ≤ f' t) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ f h := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t).deriv]; exact hnn t (by rw [interior_Ici] at ht; exact ht.le))
  simpa [hf0] using hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hh hh

private lemma trig_taylor_bounds_of_nonneg {h : ℝ} (hh : 0 ≤ h) :
    Real.sin h ≤ h ∧
      h - h ^ 3 / 6 ≤ Real.sin h ∧
      Real.sin h ≤ h - h ^ 3 / 6 + h ^ 5 / 120 ∧
      1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720 ≤ Real.cos h ∧
      Real.cos h ≤ 1 - h ^ 2 / 2 + h ^ 4 / 24 := by
  have b1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := fun s ↦ s - Real.sin s)
      (fun s ↦ (hasDerivAt_id' s).sub (Real.hasDerivAt_sin s)) (by simp)
      (fun s _ ↦ sub_nonneg.mpr (Real.cos_le_one s)) ht
  have b2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := fun s ↦ Real.cos s - (1 - s ^ 2 / 2))
      (fun s ↦ (Real.hasDerivAt_cos s).sub
        ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)))
      (by simp) (fun s hs ↦ by linarith [b1 s hs]) ht
  have b3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := fun s ↦ Real.sin s - (s - s ^ 3 / 6))
      (fun s ↦ (Real.hasDerivAt_sin s).sub
        ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)))
      (by simp) (fun s hs ↦ by linarith [b2 s hs]) ht
  have b4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := fun s ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
      (fun s ↦ (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
        ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s))
      (by simp) (fun s hs ↦ by linarith [b3 s hs]) ht
  have b5 : ∀ t, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht ↦
    nonneg_of_hasDerivAt_nonneg (f := fun s ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
      (fun s ↦ (((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s))
      (by simp) (fun s hs ↦ by linarith [b4 s hs]) ht
  have b6 : 0 ≤ Real.cos h - (1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720) :=
    nonneg_of_hasDerivAt_nonneg
      (f := fun s ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
      (fun s ↦ (Real.hasDerivAt_cos s).sub
        ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)))
      (by simp) (fun s hs ↦ by linarith [b5 s hs]) hh
  exact ⟨by linarith [b1 h hh], by linarith [b3 h hh], by linarith [b5 h hh],
    by linarith [b6], by linarith [b4 h hh]⟩

/-- **Discrepancy 1a (Forward Euler vector weighted mean-value equality fails for `n = 2`)**: on
the planar harmonic center system at `t₀ = 0` and `Δ = 1 / 10`, there exists NO `η : ℝ` (and in
particular no `η ∈ [0, 1 / 10]`) satisfying
`‖forwardEulerTarget (toNonauto F) 0 (1 / 10) (x 0) - x (1 / 10)‖ = (1 / 10)^2 / 2 * ‖(F ∘ x)' η‖`.
-/
theorem not_exists_eta_forwardEuler_mvt_eq :
    ¬ ∃ η ∈ Set.Icc (0 : ℝ) (1 / 10),
      ‖forwardEulerTarget (toNonauto harmonicCenterField) 0 (1 / 10) (harmonicCenterSol 0) -
          harmonicCenterSol (0 + 1 / 10)‖ =
        (1 / 10 : ℝ) ^ 2 / 2 *
          ‖deriv (fun t ↦ harmonicCenterField (harmonicCenterSol t)) η‖ := by
  rintro ⟨η, -, hEq⟩
  rw [norm_deriv_harmonicCenter_slope η, mul_one, zero_add] at hEq
  have hsq : ‖forwardEulerTarget (toNonauto harmonicCenterField) 0 (1 / 10)
      (harmonicCenterSol 0) - harmonicCenterSol (1 / 10)‖ ^ 2 =
      (1 - Real.cos (1 / 10)) ^ 2 + (1 / 10 - Real.sin (1 / 10)) ^ 2 := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two]
    simp [forwardEulerTarget_apply, harmonicCenterField_apply, harmonicCenterSol_apply]
  obtain ⟨hsin_u1, hsin_l3, -, hcos_l6, hcos_u4⟩ :=
    trig_taylor_bounds_of_nonneg (h := (1 / 10 : ℝ)) (by norm_num)
  have hlt : (1 - Real.cos (1 / 10)) ^ 2 + (1 / 10 - Real.sin (1 / 10)) ^ 2 <
      ((1 / 10 : ℝ) ^ 2 / 2) ^ 2 := by
    have hc_nn : 0 ≤ 1 - Real.cos (1 / 10) := by nlinarith
    have hc_ub : 1 - Real.cos (1 / 10) ≤
        (1 / 10 : ℝ) ^ 2 / 2 - (1 / 10 : ℝ) ^ 4 / 24 + (1 / 10 : ℝ) ^ 6 / 720 := by linarith
    have hs_nn : 0 ≤ (1 / 10 : ℝ) - Real.sin (1 / 10) := by linarith
    have hs_ub : (1 / 10 : ℝ) - Real.sin (1 / 10) ≤ (1 / 10 : ℝ) ^ 3 / 6 := by linarith
    have hsq1 := pow_le_pow_left₀ hc_nn hc_ub 2
    have hsq2 := pow_le_pow_left₀ hs_nn hs_ub 2
    linarith [show ((1 / 10 : ℝ) ^ 2 / 2 - (1 / 10 : ℝ) ^ 4 / 24 + (1 / 10 : ℝ) ^ 6 / 720) ^ 2 +
        ((1 / 10 : ℝ) ^ 3 / 6) ^ 2 < ((1 / 10 : ℝ) ^ 2 / 2) ^ 2 by norm_num]
  nlinarith [hEq]

/-- **Discrepancy 1b (`RK2` trapezoidal vector Peano-kernel mean-value equality fails for
`n = 2`)**: on the planar harmonic center system at `t₀ = 0` and `Δ = 1 / 10`, there exists NO
`η : ℝ` (and in particular no `η ∈ [0, 1 / 10]`) satisfying
`‖(Δ / 2) • (F(x 0) + F(x Δ)) - ∫_0^Δ F(x t) dt‖ = Δ^3 / 12 * ‖(F ∘ x)'' η‖`. -/
theorem not_exists_eta_rk2_trapezoidal_mvt_eq :
    ¬ ∃ η ∈ Set.Icc (0 : ℝ) (1 / 10),
      ‖((1 / 10 : ℝ) / 2) •
          (harmonicCenterField (harmonicCenterSol 0) +
            harmonicCenterField (harmonicCenterSol (1 / 10))) -
          ∫ t in (0 : ℝ)..(1 / 10), harmonicCenterField (harmonicCenterSol t)‖ =
        (1 / 10 : ℝ) ^ 3 / 12 *
          ‖iteratedDeriv 2 (fun t ↦ harmonicCenterField (harmonicCenterSol t)) η‖ := by
  rintro ⟨η, -, hEq⟩
  rw [norm_iteratedDeriv_two_harmonicCenter_slope η, mul_one] at hEq
  have hint : (∫ t in (0 : ℝ)..(1 / 10), harmonicCenterField (harmonicCenterSol t)) =
      harmonicCenterSol (1 / 10) - harmonicCenterSol 0 := by
    simpa [zero_add] using
      (autonomous_ode_integral_eq lipschitzWith_harmonicCenterField.continuous
        isAutonomousIVPSolution_harmonicCenterSol (1 / 10)).symm
  rw [hint] at hEq
  have hsq : ‖((1 / 10 : ℝ) / 2) •
        (harmonicCenterField (harmonicCenterSol 0) +
          harmonicCenterField (harmonicCenterSol (1 / 10))) -
        (harmonicCenterSol (1 / 10) - harmonicCenterSol 0)‖ ^ 2 =
      (1 - Real.cos (1 / 10) - (1 / 20 : ℝ) * Real.sin (1 / 10)) ^ 2 +
        (Real.sin (1 / 10) - (1 / 20 : ℝ) * (1 + Real.cos (1 / 10))) ^ 2 := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two]
    simp only [harmonicCenterField_apply, harmonicCenterSol_apply, Real.cos_zero, Real.sin_zero,
      neg_zero, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  obtain ⟨-, hsin_l3, hsin_u5, hcos_l6, hcos_u4⟩ :=
    trig_taylor_bounds_of_nonneg (h := (1 / 10 : ℝ)) (by norm_num)
  set c0 : ℝ := 1 - Real.cos (1 / 10) - (1 / 20 : ℝ) * Real.sin (1 / 10)
  set c1 : ℝ := Real.sin (1 / 10) - (1 / 20 : ℝ) * (1 + Real.cos (1 / 10))
  have hc0_nn : 0 ≤ c0 := by dsimp only [c0]; linarith
  have hc0_ub : c0 ≤ (1 / 10 : ℝ) ^ 4 / 24 + (1 / 10 : ℝ) ^ 6 / 720 := by
    dsimp only [c0]; linarith
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; linarith
  have hc1_ub : c1 ≤
      (1 / 10 : ℝ) ^ 3 / 12 - (1 / 10 : ℝ) ^ 5 / 80 + (1 / 10 : ℝ) ^ 7 / 1440 := by
    dsimp only [c1]; linarith
  have hsq0 := pow_le_pow_left₀ hc0_nn hc0_ub 2
  have hsq1 := pow_le_pow_left₀ hc1_nn hc1_ub 2
  have hnum : ((1 / 10 : ℝ) ^ 4 / 24 + (1 / 10 : ℝ) ^ 6 / 720) ^ 2 +
      ((1 / 10 : ℝ) ^ 3 / 12 - (1 / 10 : ℝ) ^ 5 / 80 + (1 / 10 : ℝ) ^ 7 / 1440) ^ 2 <
      ((1 / 10 : ℝ) ^ 3 / 12) ^ 2 := by norm_num
  nlinarith [hEq]

/-! ### Discrepancy 2: `RK4` Stage-Difference vs Initial-Value Increment Difference at `y₁ = x 0` -/

/-- Scalar linear autonomous ODE vector field `u ↦ u` on `EuclideanSpace ℝ (Fin 1)`. -/
def scalarExpField (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := u

theorem scalarExpField_def : scalarExpField = (id : EuclideanSpace ℝ (Fin 1) → _) := by rfl

@[simp, grind =] theorem scalarExpField_apply (u : EuclideanSpace ℝ (Fin 1)) :
    scalarExpField u = u := by rfl

/-- `scalarExpField` is globally `1`-Lipschitz on `EuclideanSpace ℝ (Fin 1)`. -/
theorem lipschitzWith_scalarExpField : LipschitzWith 1 scalarExpField := LipschitzWith.id

/-- `scalarExpField` is `C^∞` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem contDiff_scalarExpField : ContDiff ℝ (⊤ : WithTop ℕ∞) scalarExpField := contDiff_id

/-- Exact exponential trajectory `t ↦ exp t • e₀` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def scalarExpSol (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  Real.exp t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem scalarExpSol_def :
    scalarExpSol = fun t : ℝ ↦ Real.exp t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by rfl

@[simp, grind =] theorem scalarExpSol_apply (t : ℝ) :
    scalarExpSol t = Real.exp t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by rfl

/-- `scalarExpSol` solves `x'(t) = scalarExpField (x(t))` starting at `scalarExpSol 0`. -/
theorem isAutonomousIVPSolution_scalarExpSol :
    IsAutonomousIVPSolution scalarExpField 0 (scalarExpSol 0) scalarExpSol := by
  rw [isAutonomousIVPSolution_iff]
  exact ⟨rfl, fun t ↦ (Real.hasDerivAt_exp t).smul_const _⟩

/-- At the unperturbed initial state `y₁ = scalarExpSol 0`, the right-hand side
`Δ * ‖Φ(t₀, y₁, Δ) - Φ(t₀, x(t₀), Δ)‖` vanishes identically. -/
theorem rk4_increment_self_sub_norm_eq_zero {y₁ : EuclideanSpace ℝ (Fin 1)}
    (hy₁ : y₁ = scalarExpSol 0) :
    (1 / 10 : ℝ) *
      ‖rk4Increment (toNonauto scalarExpField) 0 y₁ (1 / 10) -
        rk4Increment (toNonauto scalarExpField) 0 (scalarExpSol 0) (1 / 10)‖ = 0 := by
  subst hy₁; simp

/-- At `y₁ = scalarExpSol 0` and `Δ = 1 / 10`, the weighted `3/8`-rule `RK4` stage-vs-exact-slope
difference is strictly positive. -/
theorem rk4_stage_sub_exact_slopes_norm_pos {y₁ : EuclideanSpace ℝ (Fin 1)}
    (hy₁ : y₁ = scalarExpSol 0) :
    0 < ‖((1 / 10 : ℝ) / 8) •
      ((rk4Stage1 (toNonauto scalarExpField) 0 y₁ +
          (3 : ℝ) • rk4Stage2 (toNonauto scalarExpField) 0 (1 / 10) y₁ +
          (3 : ℝ) • rk4Stage3 (toNonauto scalarExpField) 0 (1 / 10) y₁ +
          rk4Stage4 (toNonauto scalarExpField) 0 (1 / 10) y₁) -
        (scalarExpField (scalarExpSol 0) +
          (3 : ℝ) • scalarExpField (scalarExpSol (1 / 30)) +
          (3 : ℝ) • scalarExpField (scalarExpSol (2 / 30)) +
          scalarExpField (scalarExpSol (1 / 10))))‖ := by
  subst hy₁
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  set cStage : ℝ := (1 / 10 : ℝ) + (1 / 10 : ℝ) ^ 2 / 2 + (1 / 10 : ℝ) ^ 3 / 6 +
    (1 / 10 : ℝ) ^ 4 / 24
  set cExact : ℝ := ((1 / 10 : ℝ) / 8) *
    (1 + 3 * Real.exp (1 / 30) + 3 * Real.exp (2 / 30) + Real.exp (1 / 10))
  have hvec : ((1 / 10 : ℝ) / 8) •
      ((rk4Stage1 (toNonauto scalarExpField) 0 (scalarExpSol 0) +
          (3 : ℝ) • rk4Stage2 (toNonauto scalarExpField) 0 (1 / 10) (scalarExpSol 0) +
          (3 : ℝ) • rk4Stage3 (toNonauto scalarExpField) 0 (1 / 10) (scalarExpSol 0) +
          rk4Stage4 (toNonauto scalarExpField) 0 (1 / 10) (scalarExpSol 0)) -
        (scalarExpField (scalarExpSol 0) +
          (3 : ℝ) • scalarExpField (scalarExpSol (1 / 30)) +
          (3 : ℝ) • scalarExpField (scalarExpSol (2 / 30)) +
          scalarExpField (scalarExpSol (1 / 10)))) = (cStage - cExact) • e₀ := by
    simp only [rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply,
      toNonauto_apply, scalarExpField_apply, scalarExpSol_apply, Real.exp_zero]
    dsimp only [e₀, cStage, cExact]
    module
  have he1 : 1 + (1 / 30 : ℝ) + (1 / 30 : ℝ) ^ 2 / 2 + (1 / 30 : ℝ) ^ 3 / 6 +
      (1 / 30 : ℝ) ^ 4 / 24 ≤ Real.exp (1 / 30) := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 / 30 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have he2 : 1 + (2 / 30 : ℝ) + (2 / 30 : ℝ) ^ 2 / 2 + (2 / 30 : ℝ) ^ 3 / 6 +
      (2 / 30 : ℝ) ^ 4 / 24 ≤ Real.exp (2 / 30) := by
    have h := Real.sum_le_exp_of_nonneg (x := (2 / 30 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have he3 : 1 + (1 / 10 : ℝ) + (1 / 10 : ℝ) ^ 2 / 2 + (1 / 10 : ℝ) ^ 3 / 6 +
      (1 / 10 : ℝ) ^ 4 / 24 ≤ Real.exp (1 / 10) := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 / 10 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hlt : cStage < cExact := by dsimp only [cStage, cExact]; linarith
  rw [hvec, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_pos]
  exact sub_ne_zero.mpr hlt.ne

/-- **Discrepancy 2 (`RK4` stage-difference vs initial-value increment difference disproof)**: at
`y₁ = scalarExpSol 0` and `Δ = 1 / 10`, the weighted `RK4` stage-vs-exact-slope difference does
not equal `Δ * ‖rk4Increment ... y₁ Δ - rk4Increment ... (x 0) Δ‖`. -/
theorem rk4_stage_diff_ne_increment_self_diff :
    ‖((1 / 10 : ℝ) / 8) •
      ((rk4Stage1 (toNonauto scalarExpField) 0 (scalarExpSol 0) +
          (3 : ℝ) • rk4Stage2 (toNonauto scalarExpField) 0 (1 / 10) (scalarExpSol 0) +
          (3 : ℝ) • rk4Stage3 (toNonauto scalarExpField) 0 (1 / 10) (scalarExpSol 0) +
          rk4Stage4 (toNonauto scalarExpField) 0 (1 / 10) (scalarExpSol 0)) -
        (scalarExpField (scalarExpSol 0) +
          (3 : ℝ) • scalarExpField (scalarExpSol (1 / 30)) +
          (3 : ℝ) • scalarExpField (scalarExpSol (2 / 30)) +
          scalarExpField (scalarExpSol (1 / 10))))‖ ≠
    (1 / 10 : ℝ) *
      ‖rk4Increment (toNonauto scalarExpField) 0 (scalarExpSol 0) (1 / 10) -
        rk4Increment (toNonauto scalarExpField) 0 (scalarExpSol 0) (1 / 10)‖ := by
  rw [rk4_increment_self_sub_norm_eq_zero rfl]
  exact (rk4_stage_sub_exact_slopes_norm_pos rfl).ne'

/-! ### Discrepancy 3: Positive Round-Off Precludes a `Δ`-Independent `C Δ²` Bound -/

/-- Zero autonomous vector field on `EuclideanSpace ℝ (Fin 2)`. -/
def zeroField2 (_u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := 0

theorem zeroField2_def : zeroField2 = fun _ : EuclideanSpace ℝ (Fin 2) ↦ 0 := by rfl

@[simp, grind =] theorem zeroField2_apply (u : EuclideanSpace ℝ (Fin 2)) : zeroField2 u = 0 := by
  rfl

/-- Constant zero trajectory on `EuclideanSpace ℝ (Fin 2)`. -/
def zeroSol2 (_t : ℝ) : EuclideanSpace ℝ (Fin 2) := 0

theorem zeroSol2_def : zeroSol2 = fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by rfl

@[simp, grind =] theorem zeroSol2_apply (t : ℝ) : zeroSol2 t = 0 := by rfl

/-- `zeroField2` is `0`-Lipschitz and `C^∞`, and `zeroSol2` solves its IVP at `t₀ = 0`. -/
theorem zeroField2_properties :
    LipschitzWith 0 zeroField2 ∧ ContDiff ℝ (⊤ : WithTop ℕ∞) zeroField2 ∧
      IsAutonomousIVPSolution zeroField2 0 (zeroSol2 0) zeroSol2 :=
  ⟨LipschitzWith.const 0, contDiff_const,
    isAutonomousIVPSolution_iff.mpr ⟨rfl, fun t ↦ hasDerivAt_const t 0⟩⟩

/-- Explicit `ResNet 2` with `1` hidden layer of `2` neurons (`3` total layers) whose output layer
carries constant bias `(ε_mach, 0)`. -/
def constBiasResNet2 (ε_mach : ℝ) : ResNet 2 where
  core := NeuralNetwork.ANN.mk 2 2
    (NeuralNetwork.ANNChain.cons (⟨0, 0⟩ : NeuralNetwork.AffineLayer 2 2)
      (NeuralNetwork.ANNChain.single (⟨0, ![ε_mach, 0]⟩ : NeuralNetwork.AffineLayer 2 2)))
  inDim_eq := rfl
  outDim_eq := rfl
  one_le_hiddenLength := by simp [NeuralNetwork.ANN.hiddenLength_def]

/-- `constBiasResNet2 ε_mach` has rectangular hidden architecture `(1, 2)`. -/
theorem hasRectArch_constBiasResNet2 (ε_mach : ℝ) :
    (constBiasResNet2 ε_mach).HasRectArch 1 2 := by
  simp [ResNet.hasRectArch_iff, constBiasResNet2]

private lemma step_constBiasResNet2_zero (ε_mach : ℝ) :
    (constBiasResNet2 ε_mach).step 0 = WithLp.toLp 2 ![ε_mach, 0] := by
  ext i
  fin_cases i <;>
    simp [constBiasResNet2, ResNet.step_apply, ResNet.evalResidual_apply,
      NeuralNetwork.ANN.realizeEuclidVec_apply]

/-- For `0 ≤ ε_mach` and every step size `Δ : ℝ`, `constBiasResNet2 ε_mach` achieves exact
training error `ε_mach` against the Forward Euler target on `zeroField2` at `zeroSol2 0`. -/
theorem norm_step_constBiasResNet2_sub_forwardEulerTarget {ε_mach : ℝ} (hε : 0 ≤ ε_mach)
    (Δ : ℝ) :
    ‖(constBiasResNet2 ε_mach).step (zeroSol2 0) -
        forwardEulerTarget (toNonauto zeroField2) 0 Δ (zeroSol2 0)‖ = ε_mach := by
  have hvec : (constBiasResNet2 ε_mach).step (zeroSol2 0) -
      forwardEulerTarget (toNonauto zeroField2) 0 Δ (zeroSol2 0) =
      WithLp.toLp 2 ![ε_mach, 0] := by
    rw [zeroSol2_apply, forwardEulerTarget_apply, toNonauto_apply, zeroField2_apply, smul_zero,
      add_zero, sub_zero, step_constBiasResNet2_zero]
  rw [hvec]
  have hsq : ‖(WithLp.toLp 2 ![ε_mach, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ε_mach ^ 2 := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 ![ε_mach, 0] : EuclideanSpace ℝ (Fin 2))]

/-- Forward Euler has identically zero local truncation error on `(zeroField2, zeroSol2)`. -/
theorem norm_localTruncationError_zeroField2 (Δ : ℝ) :
    ‖localTruncationError (forwardEulerIncrement (toNonauto zeroField2)) zeroSol2 0 Δ‖ = 0 := by
  simp [localTruncationError_apply, forwardEulerIncrement_apply]

/-- **Discrepancy 3 (Positive round-off error precludes a `Δ`-independent `C Δ²` bound on
`(0, 1 / 10]`)**: for every `ε_mach > 0`, `(constBiasResNet2 ε_mach)` has constant training error
`ε_mach` and zero Forward Euler local truncation error, yet no constant `C : ℝ` satisfies
`∀ Δ ∈ (0, 1 / 10], ‖Θ.step (x 0) - x Δ‖ ≤ C * Δ ^ 2`. -/
theorem not_exists_const_resnet_error_of_pos_roundoff {ε_mach : ℝ} (hε : 0 < ε_mach) :
    (∀ Δ : ℝ,
      ‖(constBiasResNet2 ε_mach).step (zeroSol2 0) -
          forwardEulerTarget (toNonauto zeroField2) 0 Δ (zeroSol2 0)‖ = ε_mach) ∧
    (∀ Δ : ℝ,
      ‖localTruncationError (forwardEulerIncrement (toNonauto zeroField2)) zeroSol2 0 Δ‖ = 0) ∧
    ¬ ∃ C : ℝ, ∀ Δ ∈ Set.Ioc (0 : ℝ) (1 / 10),
      ‖(constBiasResNet2 ε_mach).step (zeroSol2 0) - zeroSol2 (0 + Δ)‖ ≤ C * Δ ^ 2 := by
  refine ⟨norm_step_constBiasResNet2_sub_forwardEulerTarget hε.le,
    norm_localTruncationError_zeroField2, ?_⟩
  rintro ⟨C, hC⟩
  have herr : ∀ Δ : ℝ, ‖(constBiasResNet2 ε_mach).step (zeroSol2 0) - zeroSol2 (0 + Δ)‖ =
      ε_mach := fun Δ ↦ by
    have h0 := norm_step_constBiasResNet2_sub_forwardEulerTarget hε.le Δ
    have htarget : forwardEulerTarget (toNonauto zeroField2) 0 Δ (zeroSol2 0) =
        zeroSol2 (0 + Δ) := by simp [forwardEulerTarget_apply]
    rwa [htarget] at h0
  have h10 : ε_mach ≤ C * (1 / 10 : ℝ) ^ 2 := by
    rw [← herr (1 / 10)]; exact hC (1 / 10) ⟨by norm_num, le_rfl⟩
  have hCpos : 0 < C := by nlinarith
  let Δ_star : ℝ := min (1 / 10) (Real.sqrt (ε_mach / (2 * C)))
  have hsqrt_pos : 0 < Real.sqrt (ε_mach / (2 * C)) := Real.sqrt_pos.mpr (by positivity)
  have hΔ_pos : 0 < Δ_star := lt_min (by norm_num) hsqrt_pos
  have hΔ_mem : Δ_star ∈ Set.Ioc (0 : ℝ) (1 / 10) := ⟨hΔ_pos, min_le_left _ _⟩
  have hΔ_sq : Δ_star ^ 2 ≤ ε_mach / (2 * C) := by
    calc
      Δ_star ^ 2 ≤ Real.sqrt (ε_mach / (2 * C)) ^ 2 :=
        pow_le_pow_left₀ hΔ_pos.le (min_le_right _ _) 2
      _ = ε_mach / (2 * C) := Real.sq_sqrt (by positivity)
  have hbound : ε_mach ≤ C * Δ_star ^ 2 := by rw [← herr Δ_star]; exact hC Δ_star hΔ_mem
  have hlt : C * Δ_star ^ 2 ≤ ε_mach / 2 :=
    (mul_le_mul_of_nonneg_left hΔ_sq hCpos.le).trans_eq (by field_simp [hCpos.ne'])
  linarith

/-- Concrete IEEE-754 double-precision round-off instantiation (`ε_mach = 10⁻¹⁶`) of
`not_exists_const_resnet_error_of_pos_roundoff`. -/
theorem not_exists_const_resnet_error_machine_eps :
    ¬ ∃ C : ℝ, ∀ Δ ∈ Set.Ioc (0 : ℝ) (1 / 10),
      ‖(constBiasResNet2 ((10 : ℝ) ^ (-16 : ℤ))).step (zeroSol2 0) - zeroSol2 (0 + Δ)‖ ≤
        C * Δ ^ 2 :=
  (not_exists_const_resnet_error_of_pos_roundoff (by positivity)).2.2

end Papers.arxiv_2101_03583
