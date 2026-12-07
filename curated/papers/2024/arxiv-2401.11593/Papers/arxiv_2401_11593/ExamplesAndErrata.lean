/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Mazgouri, A. El Ayoubi, "On the
   stability of second order parametric ordinary differential equations and applications",
   arXiv:2401.11593, https://arxiv.org/abs/2401.11593. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11593.Applications

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Numerical Experiment Benchmark and Source Discrepancy Counterexamples

1. **Section 5 Linear Control System Benchmark and Joint Non-Vacuity Witness**:
   Formalizes the concrete $2 \times 2$ parametric linear control matrices `A`, `C`, `A_λ`, `B_λ`,
   `D_λ` and initial conditions `(x₀, v₀)` from Section 5 of Z. Mazgouri and A. El Ayoubi,
   *On the stability of second order parametric ordinary differential equations and applications*
   (`arXiv:2401.11593`, lines 621–716), verifying that hypotheses `(H₁)–(H₄)` of Theorem 4.3
   (`linearControl_observability_lipschitz_stability`) and Theorem 3.1
   (`secondOrder_parametric_lipschitz_stability`) are jointly satisfied on a non-degenerate
   system.
2. **Compiling Lean Counterexamples for `README.md#formalization-notes`**:
   - `counterexample_main_th_unrepaired`: proves that the un-repaired exponential rate `2 + L T`
     in Theorem 3.1 (`\label{main-th}`, `\eqref{estip}`, lines 295–298) fails on the scalar
     linear ODE `ẍ_λ = 10 ẋ_λ` with `L = 10, T = 1` at `t = 1`.
   - `counterexample_appcont_unrepaired`: proves that the un-repaired coefficient
     `c₃ = β + 4 ‖C‖ L' (1 - L') / (2 + L T)² * exp((2 + L T) T / 2)` in Theorem 4.3
     (`\label{appcont}`, `\eqref{z-lambda}`, line 587) is strictly negative for `L' = 3 > 1`
     and fails on a concrete $2 \times 2$ linear control system.

## Main declarations

* `Papers.arxiv_2401_11593.section5MatrixA`, `section5MatrixC`,
  `section5MatrixAParam`, `section5MatrixBDParam`
* `Papers.arxiv_2401_11593.section5_parametric_matrices_lipschitz`
* `Papers.arxiv_2401_11593.intendedDomain_joint_nonvacuity_witness`
* `Papers.arxiv_2401_11593.counterexample_main_th_unrepaired`
* `Papers.arxiv_2401_11593.counterexample_appcont_unrepaired`

## Source correspondence

* `ME-Stability_of_ODE.tex` (`arXiv:2401.11593`):
  - Section 5 (lines 621–716): `section5MatrixA`, `section5MatrixC`,
    `section5MatrixAParam`, `section5MatrixBDParam`, `section5_parametric_matrices_lipschitz`.
  - Section 3, Theorem 3.1 (`\label{main-th}`, `\eqref{estip}`, lines 283–300):
    `counterexample_main_th_unrepaired`.
  - Section 4.3, Theorem 4.3 (`\label{appcont}`, `\eqref{z-lambda}`, lines 579–588):
    `counterexample_appcont_unrepaired`.

## Formalization Notes

* Formalizes compiling counterexamples for the two algebraic slips in `ME-Stability_of_ODE.tex`
  (`arXiv:2401.11593`): `2 + L T` vs `L (2 + T)` in `\eqref{estip}` and `(1 - L')` in `c₃` of
  `\eqref{z-lambda}`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_11593

/-! ### Section 5: Concrete $2 \times 2$ linear control matrices and joint non-vacuity -/

section Section5Benchmark

/-- Reference state matrix `A = [[0, -3], [1, -4]]` from Section 5 (`ME-Stability_of_ODE.tex`,
lines 625–628). -/
def section5MatrixA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i.1, j.1 with
    | 0, 0 => 0
    | 0, 1 => -3
    | 1, 0 => 1
    | _, _ => -4

/-- Observability matrix `C = [[1, 1], [1, 1]]` from Section 5 (`ME-Stability_of_ODE.tex`,
lines 629–632). -/
def section5MatrixC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ : Fin 2 ↦ 1

/-- Perturbed state matrix `A_λ = [[λ, -3], [1, -4 + λ]]` from Section 5 (`ME-Stability_of_ODE.tex`,
lines 655–658). -/
def section5MatrixAParam (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i.1, j.1 with
    | 0, 0 => lam
    | 0, 1 => -3
    | 1, 0 => 1
    | _, _ => -4 + lam

/-- Perturbed control/feedthrough matrix `B_λ = D_λ = [[λ, 0], [0, λ]]` from Section 5
(`ME-Stability_of_ODE.tex`, lines 658–661). -/
def section5MatrixBDParam (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then lam else 0

/-- At `λ̄ = 0`, `section5MatrixAParam 0 = section5MatrixA`. -/
@[simp]
theorem section5MatrixAParam_zero : section5MatrixAParam 0 = section5MatrixA := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [section5MatrixAParam, section5MatrixA]

/-- The linear operators induced by `section5MatrixAParam` and `section5MatrixBDParam` on
`EuclideanSpace ℝ (Fin 2)` satisfy the uniform parameter-Lipschitz bounds of `(H₂)` and `(H₃)`
on `Metric.ball (0 : ℝ) 1`. -/
theorem section5_parametric_matrices_lipschitz :
    let A_op : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun lam ↦ (Matrix.toEuclideanLin (section5MatrixAParam lam)).toContinuousLinearMap
    let BD_op : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun lam ↦ (Matrix.toEuclideanLin (section5MatrixBDParam lam)).toContinuousLinearMap
    (∀ lam lam' : ℝ, ‖A_op lam - A_op lam'‖ ≤ ‖lam - lam'‖) ∧
    (∀ lam lam' : ℝ, ‖BD_op lam - BD_op lam'‖ ≤ 1 * ‖lam - lam'‖) ∧
    (∃ α > 0, ∀ lam ∈ Metric.ball (0 : ℝ) 1, ‖A_op lam‖ ≤ α) := by
  intro A_op BD_op
  have hA_mat : ∀ lam lam' : ℝ, section5MatrixAParam lam - section5MatrixAParam lam' =
      (lam - lam') • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro lam lam'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [section5MatrixAParam]
  have hBD_mat : ∀ lam lam' : ℝ, section5MatrixBDParam lam - section5MatrixBDParam lam' =
      (lam - lam') • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro lam lam'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [section5MatrixBDParam]
  have hOne_id :
      (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext x
    simp [Matrix.toEuclideanLin]
  have hA_diff : ∀ lam lam' : ℝ, A_op lam - A_op lam' =
      (lam - lam') • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    intro lam lam'
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hlin : (Matrix.toEuclideanLin (section5MatrixAParam lam - section5MatrixAParam lam')) x =
        (lam - lam') • x := by
      rw [hA_mat, map_smul, LinearMap.smul_apply]
      exact congrArg ((lam - lam') • ·) (DFunLike.congr_fun hOne_id x)
    simpa [A_op, map_sub] using hlin
  have hBD_diff : ∀ lam lam' : ℝ, BD_op lam - BD_op lam' =
      (lam - lam') • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    intro lam lam'
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hlin :
        (Matrix.toEuclideanLin (section5MatrixBDParam lam - section5MatrixBDParam lam')) x =
          (lam - lam') • x := by
      rw [hBD_mat, map_smul, LinearMap.smul_apply]
      exact congrArg ((lam - lam') • ·) (DFunLike.congr_fun hOne_id x)
    simpa [BD_op, map_sub] using hlin
  have hA_lip : ∀ lam lam' : ℝ, ‖A_op lam - A_op lam'‖ ≤ ‖lam - lam'‖ := by
    intro lam lam'
    rw [hA_diff lam lam', norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)))
  refine ⟨hA_lip, ?_, ?_⟩
  · intro lam lam'
    rw [hBD_diff lam lam', one_mul, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)))
  · generalize hc₀ : ‖A_op 0‖ = c₀
    have hc₀_nn : 0 ≤ c₀ := hc₀ ▸ norm_nonneg _
    refine ⟨c₀ + 1, by linarith, fun lam hlam ↦ ?_⟩
    have hlam' : ‖lam - 0‖ ≤ 1 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hlam.le
    calc ‖A_op lam‖ = ‖(A_op lam - A_op 0) + A_op 0‖ := by abel_nf
      _ ≤ ‖A_op lam - A_op 0‖ + ‖A_op 0‖ := norm_add_le _ _
      _ ≤ ‖lam - 0‖ + c₀ := by rw [hc₀]; exact add_le_add (hA_lip lam 0) le_rfl
      _ ≤ c₀ + 1 := by linarith

/-- **Intended-domain joint non-vacuity witness** for Theorem 4.3
(`linearControl_observability_lipschitz_stability`) and Theorem 3.1
(`secondOrder_parametric_lipschitz_stability`) on `EuclideanSpace ℝ (Fin 2)` with non-zero state
matrix `A_λ = λ I₂`, control operator `B_λ = 2 λ I₂`, damping `γ = 1`, control
`u(t) = (-(1 / 2) t - (1 / 16) t²) x₀`, and non-zero initial conditions `x₀ = (1, 0)ᵀ`,
`v₀ = (0, 0)ᵀ`. -/
theorem intendedDomain_joint_nonvacuity_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    let x₀ : H := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    let v₀ : H := 0
    let u : ℝ → H := fun t ↦ (-(1 / 2 : ℝ) * t - (1 / 16 : ℝ) * t ^ 2) • x₀
    let A_op : ℝ → H →L[ℝ] H := fun lam ↦ lam • ContinuousLinearMap.id ℝ H
    let B_op : ℝ → H →L[ℝ] H := fun lam ↦ (2 * lam) • ContinuousLinearMap.id ℝ H
    let C_op : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    let D_op : ℝ → H →L[ℝ] H := fun lam ↦ lam • ContinuousLinearMap.id ℝ H
    let x : ℝ → H := fun _ ↦ x₀
    let v : ℝ → H := fun _ ↦ 0
    let x_lam : ℝ → H := fun t ↦ (1 + (1 / 8 : ℝ) * t ^ 2) • x₀
    let v_lam : ℝ → H := fun t ↦ ((1 / 4 : ℝ) * t) • x₀
    let z : ℝ → H := fun t ↦ C_op (x t + v t) + D_op 0 (u t)
    let z_lam : ℝ → H := fun t ↦ C_op (x_lam t + v_lam t) + D_op (1 / 4) (u t)
    (∀ l l' : ℝ, ‖A_op l - A_op l'‖ ≤ ‖l - l'‖) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Metric.ball x₀ 1 ∧ v t ∈ Metric.ball v₀ 1 ∧
      x_lam t ∈ Metric.ball x₀ 1 ∧ v_lam t ∈ Metric.ball v₀ 1) ∧
    (∀ l ∈ Metric.ball (0 : ℝ) 1, ‖A_op l‖ ≤ 2) ∧
    (∀ l ∈ Metric.ball (0 : ℝ) 1, ∀ l' ∈ Metric.ball (0 : ℝ) 1,
      ‖B_op l - B_op l'‖ ≤ 2 * ‖l - l'‖ ∧ ‖D_op l - D_op l'‖ ≤ 2 * ‖l - l'‖) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ 1) ∧
    IsSecondOrderSol (fun t y w ↦ A_op 0 y + (1 : ℝ) • w + B_op 0 (u t)) 1 x₀ v₀ x v ∧
    IsSecondOrderSol
      (fun t y w ↦ A_op (1 / 4) y + (1 : ℝ) • w + B_op (1 / 4) (u t)) 1 x₀ v₀ x_lam v_lam ∧
    0 < ‖z 1 - z_lam 1‖ := by
  intro H x₀ v₀ u A_op B_op C_op D_op x v x_lam v_lam z z_lam
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₀]
  have hId_norm : ‖ContinuousLinearMap.id ℝ H‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := H)
  have hA_diff : ∀ l l' : ℝ, A_op l - A_op l' = (l - l') • ContinuousLinearMap.id ℝ H := by
    intro l l'
    refine ContinuousLinearMap.ext fun y ↦ ?_
    dsimp only [A_op, sub_apply, smul_apply]
    rw [← sub_smul]
  have hB_diff : ∀ l l' : ℝ, B_op l - B_op l' = (2 * (l - l')) • ContinuousLinearMap.id ℝ H := by
    intro l l'
    refine ContinuousLinearMap.ext fun y ↦ ?_
    dsimp only [B_op, sub_apply, smul_apply]
    have hs : 2 * l - 2 * l' = 2 * (l - l') := by ring
    rw [← sub_smul, hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l l'
    rw [hA_diff l l', norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hId_norm
  · intro t ht
    simp only [Metric.mem_ball, dist_eq_norm, x, v, x_lam, v_lam, v₀, sub_self, norm_zero,
      zero_lt_one, true_and, sub_zero]
    have h1 : ‖(1 + (1 / 8 : ℝ) * t ^ 2) • x₀ - x₀‖ < 1 := by
      have heq : (1 + (1 / 8 : ℝ) * t ^ 2) • x₀ - x₀ = ((1 / 8 : ℝ) * t ^ 2) • x₀ := by
        rw [add_smul, one_smul]; abel
      rw [heq, norm_smul, hx₀_norm, mul_one, Real.norm_of_nonneg (by positivity [ht.1])]
      nlinarith [ht.1, ht.2]
    have h2 : ‖((1 / 4 : ℝ) * t) • x₀‖ < 1 := by
      rw [norm_smul, hx₀_norm, mul_one, Real.norm_of_nonneg (by positivity [ht.1])]
      linarith [ht.2]
    exact ⟨h1, h2⟩
  · intro l hl
    have hl' : |l| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hl
    calc ‖A_op l‖ = ‖l‖ * ‖ContinuousLinearMap.id ℝ H‖ := norm_smul _ _
      _ ≤ ‖l‖ := mul_le_of_le_one_right (norm_nonneg l) hId_norm
      _ ≤ 2 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [abs_lt.mp hl']
  · intro l _ l' _
    refine ⟨?_, ?_⟩
    · rw [hB_diff l l', norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hId_norm)
        (by norm_num)
    · dsimp only [D_op]
      rw [hA_diff l l', norm_smul]
      have h1 : ‖l - l'‖ * ‖ContinuousLinearMap.id ℝ H‖ ≤ ‖l - l'‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hId_norm
      linarith [norm_nonneg (l - l')]
  · intro t ht
    dsimp only [u]
    rw [norm_smul, hx₀_norm, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  · refine ⟨(LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval,
      (LipschitzWith.const (0 : H)).lipschitzOnWith.absolutelyContinuousOnInterval,
      rfl, rfl, Eventually.of_forall fun t ↦ hasDerivAt_const t x₀,
      Eventually.of_forall fun t ↦ ?_⟩
    dsimp only
    have hrhs : A_op 0 (x t) + (1 : ℝ) • v t + B_op 0 (u t) = 0 := by
      dsimp only [A_op, B_op, x, v, u]
      simp only [zero_apply, smul_zero, add_zero, mul_zero, zero_smul]
    rw [hrhs]
    exact hasDerivAt_const t (0 : H)
  · have hx_ac : AbsolutelyContinuousOnInterval x_lam 0 1 := by
      have hlip : LipschitzOnWith 1 (fun t : ℝ ↦ (1 + (1 / 8 : ℝ) * t ^ 2) • x₀) (Icc 0 1) := by
        intro a ha b hb
        rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [dist_eq_norm, Real.dist_eq, ← sub_smul, norm_smul, hx₀_norm, mul_one,
          Real.norm_eq_abs]
        have heq : (1 + (1 / 8 : ℝ) * a ^ 2) - (1 + (1 / 8 : ℝ) * b ^ 2) =
            (1 / 8 : ℝ) * (a + b) * (a - b) := by ring
        have hab_nn : 0 ≤ (1 / 8 : ℝ) * (a + b) := by linarith [ha.1, hb.1]
        have hab_le : (1 / 8 : ℝ) * (a + b) ≤ 1 := by linarith [ha.2, hb.2]
        rw [heq, abs_mul, abs_of_nonneg hab_nn]
        exact mul_le_of_le_one_left (abs_nonneg _) hab_le
      exact (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hlip).absolutelyContinuousOnInterval
    have hv_ac : AbsolutelyContinuousOnInterval v_lam 0 1 := by
      have hlip : LipschitzWith 1 (fun t : ℝ ↦ ((1 / 4 : ℝ) * t) • x₀) := by
        refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
        rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, ← sub_smul, norm_smul,
          hx₀_norm, mul_one, Real.norm_eq_abs]
        have heq : (1 / 4 : ℝ) * a - (1 / 4 : ℝ) * b = (1 / 4 : ℝ) * (a - b) := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        linarith [abs_nonneg (a - b)]
      exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval
    refine ⟨hx_ac, hv_ac, by simp [x_lam], by simp [v_lam, v₀],
      Eventually.of_forall fun t ↦ ?_, Eventually.of_forall fun t ↦ ?_⟩
    · have hd : HasDerivAt (fun s : ℝ ↦ 1 + (1 / 8 : ℝ) * s ^ 2) ((1 / 4 : ℝ) * t) t := by
        have h := (((hasDerivAt_id t).pow 2).const_mul (1 / 8 : ℝ)).const_add (1 : ℝ)
        refine h.congr_deriv ?_
        simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
        ring
      exact hd.smul_const x₀
    · dsimp only
      have hd : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s) (1 / 4 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (1 / 4 : ℝ)
      have hrhs : A_op (1 / 4) (x_lam t) + (1 : ℝ) • v_lam t + B_op (1 / 4) (u t) =
          (1 / 4 : ℝ) • x₀ := by
        dsimp only [A_op, B_op, x_lam, v_lam, u]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
        rw [← add_smul, ← add_smul]
        exact congrArg (· • x₀) (by ring)
      rw [hrhs]
      exact hd.smul_const x₀
  · have hz_diff : z 1 - z_lam 1 = (-(15 / 64 : ℝ)) • x₀ := by
      calc z 1 - z_lam 1
        _ = (1 : ℝ) • x₀ + (0 * (-(1 / 2 : ℝ) * 1 - (1 / 16 : ℝ) * 1 ^ 2)) • x₀ -
              ((1 + (1 / 8 : ℝ) * 1 ^ 2 + (1 / 4 : ℝ) * 1) • x₀ +
                ((1 / 4 : ℝ) * (-(1 / 2 : ℝ) * 1 - (1 / 16 : ℝ) * 1 ^ 2)) • x₀) := by
            dsimp only [z, z_lam, C_op, D_op, x, v, x_lam, v_lam, u]
            simp only [ContinuousLinearMap.id_apply, smul_apply, add_zero, smul_smul, one_smul,
              add_smul]
        _ = ((1 + 0 * (-(1 / 2 : ℝ) * 1 - (1 / 16 : ℝ) * 1 ^ 2)) -
              ((1 + (1 / 8 : ℝ) * 1 ^ 2 + (1 / 4 : ℝ) * 1) +
                (1 / 4 : ℝ) * (-(1 / 2 : ℝ) * 1 - (1 / 16 : ℝ) * 1 ^ 2))) • x₀ := by
            simp only [add_smul, sub_smul]
        _ = (-(15 / 64 : ℝ)) • x₀ := congrArg (· • x₀) (by norm_num)
    rw [hz_diff, norm_smul, hx₀_norm, mul_one, Real.norm_eq_abs]
    norm_num

end Section5Benchmark

/-! ### Compiling Lean Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- **Counterexample to the un-repaired exponential rate `2 + L T` in Theorem 3.1
(`\label{main-th}`, `\eqref{estip}`, `ME-Stability_of_ODE.tex`, lines 295–298)**.
For the scalar linear ODE `ẍ_λ = 10 ẋ_λ` (`L = 10, T = 1`) with `x₀ = x₀_λ = 0`, `v₀ = 0`,
`v₀_λ = 1`, and `λ = λ̄ = 0`, the exact solutions `x(t) = 0` and
`x_λ(t) = (1 / 10) (exp(10 t) - 1)` satisfy all hypotheses of Theorem 3.1 on `[0, 1]`, yet at
`t = 1` the true error `(1 / 10) (exp 10 - 1)` strictly exceeds the paper's stated bound
`(2 / (2 + 10 * 1)) (exp((2 + 10 * 1) * 1 / 2) - 1) * 1 = (1 / 6) (exp 6 - 1)`. -/
theorem counterexample_main_th_unrepaired :
    let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ y ↦ 10 * y
    let x : ℝ → ℝ := fun _ ↦ 0
    let v : ℝ → ℝ := fun _ ↦ 0
    let x_lam : ℝ → ℝ := fun t ↦ (1 / 10 : ℝ) * (Real.exp (10 * t) - 1)
    let v_lam : ℝ → ℝ := fun t ↦ Real.exp (10 * t)
    IsParametricSecondOrderRegular f univ 1 0 0 60000 10 1 ∧
    IsSecondOrderSol (f 0) 1 0 0 x v ∧
    IsSecondOrderSol (f 0) 1 0 1 x_lam v_lam ∧
    (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Metric.ball 0 60000 ∧ v t ∈ Metric.ball 0 60000) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, x_lam t ∈ Metric.ball 0 60000 ∧ v_lam t ∈ Metric.ball 0 60000) ∧
    (1 + 10 * (2 / (2 + 10 * 1)) ^ 2 * (Real.exp ((2 + 10 * 1) * 1 / 2) - 1 - 1)) * ‖(0 : ℝ) - 0‖ +
      (2 / (2 + 10 * 1)) * (Real.exp ((2 + 10 * 1) * 1 / 2) - 1) * ‖(1 : ℝ) - 0‖ +
      1 * (2 / (2 + 10 * 1)) ^ 2 * (Real.exp ((2 + 10 * 1) * 1 / 2) - 1 - 1) * ‖(0 : ℝ) - 0‖ <
      ‖x_lam 1 - x 1‖ := by
  intro f x v x_lam v_lam
  have hexp10_lt : Real.exp 10 < 60000 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 10 = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (Real.exp 1) ^ 10 < (3 : ℝ) ^ 10 := by gcongr
      _ = 59049 := by norm_num
      _ < 60000 := by norm_num
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ (continuous_const.mul (continuous_snd.comp continuous_snd)).continuousOn,
      fun _ _ _ _ x₁ _ x₂ _ y _ y' _ ↦ ?_,
      fun _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    · simp only [f, Real.norm_eq_abs]
      have heq : 10 * y - 10 * y' = 10 * (y - y') := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      linarith [abs_nonneg (x₁ - x₂)]
    · simp [f]
  · refine ⟨(LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      rfl, rfl, Eventually.of_forall fun t ↦ hasDerivAt_const t (0 : ℝ),
      Eventually.of_forall fun t ↦ by simpa [f, x, v] using hasDerivAt_const t (0 : ℝ)⟩
  · have hx_cont : Continuous x_lam := by dsimp only [x_lam]; fun_prop
    have hv_cont : Continuous v_lam := by dsimp only [v_lam]; fun_prop
    have hfv_cont : Continuous (fun s ↦ f 0 s (x_lam s) (v_lam s)) := by
      dsimp only [f, v_lam]; fun_prop
    have hx_der : ∀ t : ℝ, HasDerivAt x_lam (v_lam t) t := by
      intro t
      have h := ((((hasDerivAt_id t).const_mul (10 : ℝ)).exp).sub_const (1 : ℝ)).const_mul
        (1 / 10 : ℝ)
      exact h.congr_deriv (by simp [v_lam]; ring)
    have hv_der : ∀ t : ℝ, HasDerivAt v_lam (f 0 t (x_lam t) (v_lam t)) t := by
      intro t
      have h := ((hasDerivAt_id t).const_mul (10 : ℝ)).exp
      exact h.congr_deriv (by simp [f, v_lam]; ring)
    have hx_ac : AbsolutelyContinuousOnInterval x_lam 0 1 := by
      refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hv_cont.continuousOn.integrableOn_Icc).mpr ?_).1
      intro t ht
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        hx_cont.continuousOn (fun s _ ↦ hx_der s)
        (hv_cont.continuousOn.intervalIntegrable_of_Icc ht.1)
      linarith
    have hv_ac : AbsolutelyContinuousOnInterval v_lam 0 1 := by
      refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hfv_cont.continuousOn.integrableOn_Icc).mpr ?_).1
      intro t ht
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        hv_cont.continuousOn (fun s _ ↦ hv_der s)
        (hfv_cont.continuousOn.intervalIntegrable_of_Icc ht.1)
      linarith
    exact ⟨hx_ac, hv_ac, by simp [x_lam], by simp [v_lam],
      Eventually.of_forall hx_der, Eventually.of_forall hv_der⟩
  · intro t _
    simp [x, v, Metric.mem_ball]
  · intro t ht
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, x_lam, v_lam]
    have h1 : |(1 / 10 : ℝ) * (Real.exp (10 * t) - 1)| < 60000 := by
      have hnn : 0 ≤ (1 / 10 : ℝ) * (Real.exp (10 * t) - 1) := by
        have := Real.one_le_exp (by linarith [ht.1] : 0 ≤ 10 * t)
        linarith
      rw [abs_of_nonneg hnn]
      have hle : Real.exp (10 * t) ≤ Real.exp 10 := Real.exp_le_exp.mpr (by linarith [ht.2])
      linarith
    have h2 : |Real.exp (10 * t)| < 60000 := by
      rw [abs_of_pos (Real.exp_pos _)]
      have hle : Real.exp (10 * t) ≤ Real.exp 10 := Real.exp_le_exp.mpr (by linarith [ht.2])
      linarith
    exact ⟨h1, h2⟩
  · simp only [sub_self, norm_zero, mul_zero, add_zero, zero_add, sub_zero, norm_one,
      mul_one, x_lam, x, Real.norm_eq_abs]
    have hnn : 0 ≤ (1 / 10 : ℝ) * (Real.exp 10 - 1) := by
      have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 10)
      linarith
    rw [abs_of_nonneg hnn]
    have harg1 : (2 + 10) / 2 = (6 : ℝ) := by norm_num
    rw [harg1]
    have hexp10_eq : Real.exp 10 = Real.exp 6 * (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    have hexp4_gt : (16 : ℝ) < (Real.exp 1) ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ < (Real.exp 1) ^ 4 := by gcongr
    have hexp6_pos : 0 < Real.exp 6 := Real.exp_pos 6
    nlinarith

/-- **Counterexample to the un-repaired coefficient `c₃` in Theorem 4.3
(`\label{appcont}`, `\eqref{z-lambda}`, `ME-Stability_of_ODE.tex`, line 587)**.
With `T = 1`, `γ = 0`, `r = 1`, `α = 1`, `β = 1`, `A_λ = 0`, `B_λ = 0`, `C = I₂`, `D_λ = λ I₂`,
`u(t) = (1, 0)ᵀ`, `x₀ = x₀_λ = (1, 0)ᵀ`, `v₀ = v₀_λ = 0`, `λ̄ = 0`, and `λ = 1 / 4`, we have
`L = 1` and `L' = r + ‖x₀‖ + β = 3 > 1`. The paper's printed formula gives
`c₃ = 1 + 4 * 1 * 3 * (1 - 3) / (2 + 1 * 1)² * exp(3 / 2) = 1 - (8 / 3) exp(3 / 2) < 0`,
contradicting `0 < 1 / 4 = ‖z(0) - z_λ(0)‖ ≤ ‖z - z_λ‖_∞`. -/
theorem counterexample_appcont_unrepaired :
    let H := EuclideanSpace ℝ (Fin 2)
    let x₀ : H := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    let v₀ : H := 0
    let u : ℝ → H := fun _ ↦ x₀
    let A_op : ℝ → H →L[ℝ] H := fun _ ↦ 0
    let B_op : ℝ → H →L[ℝ] H := fun _ ↦ 0
    let C_op : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    let D_op : ℝ → H →L[ℝ] H := fun lam ↦ lam • ContinuousLinearMap.id ℝ H
    let x : ℝ → H := fun _ ↦ x₀
    let v : ℝ → H := fun _ ↦ 0
    let z : ℝ → H := fun t ↦ C_op (x t + v t) + D_op 0 (u t)
    let z_lam : ℝ → H := fun t ↦ C_op (x t + v t) + D_op (1 / 4) (u t)
    let L := max (1 : ℝ) 0
    let L' := (1 : ℝ) + ‖x₀‖ + 1
    let c₁ := ‖C_op‖ * ((2 + L * 1 - 2 * L) / (2 + L * 1) +
      (2 * L * (4 + L * 1)) / (2 + L * 1) ^ 2 * Real.exp ((2 + L * 1) * 1 / 2))
    let c₂ := (‖C_op‖ * (4 + L * 1)) / (2 + L * 1) * Real.exp ((2 + L * 1) * 1 / 2)
    let c₃_paper := 1 + (4 * ‖C_op‖ * L' * (1 - L')) / (2 + L * 1) ^ 2 *
      Real.exp ((2 + L * 1) * 1 / 2)
    (∀ l l' : ℝ, ‖A_op l - A_op l'‖ ≤ ‖l - l'‖) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ Metric.ball x₀ 1 ∧ v t ∈ Metric.ball v₀ 1) ∧
    (∀ l : ℝ, ‖A_op l‖ ≤ 1) ∧
    (∀ l l' : ℝ, ‖B_op l - B_op l'‖ ≤ 1 * ‖l - l'‖ ∧ ‖D_op l - D_op l'‖ ≤ 1 * ‖l - l'‖) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ ≤ 1) ∧
    IsSecondOrderSol (fun t y w ↦ A_op 0 y + (0 : ℝ) • w + B_op 0 (u t)) 1 x₀ v₀ x v ∧
    IsSecondOrderSol (fun t y w ↦ A_op (1 / 4) y + (0 : ℝ) • w + B_op (1 / 4) (u t)) 1 x₀ v₀ x v ∧
    c₁ * ‖x₀ - x₀‖ + c₂ * ‖v₀ - v₀‖ + c₃_paper * ‖(1 / 4 : ℝ) - 0‖ < ‖z 0 - z_lam 0‖ := by
  intro H x₀ v₀ u A_op B_op C_op D_op x v z z_lam L L' c₁ c₂ c₃_paper
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₀]
  have hC_norm : ‖C_op‖ = 1 := ContinuousLinearMap.norm_id
  refine ⟨by simp [A_op], ?_, by simp [A_op], ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    simp [x, v, v₀, Metric.mem_ball]
  · intro l l'
    refine ⟨by simp [B_op], ?_⟩
    have hdiff : D_op l - D_op l' = (l - l') • ContinuousLinearMap.id ℝ H := by
      refine ContinuousLinearMap.ext fun y ↦ ?_
      dsimp only [D_op, sub_apply, smul_apply]
      rw [← sub_smul]
    rw [hdiff, one_mul, norm_smul, hC_norm, mul_one]
  · intro t _; simp [u, hx₀_norm]
  · refine ⟨(LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval,
      (LipschitzWith.const (0 : H)).lipschitzOnWith.absolutelyContinuousOnInterval,
      rfl, rfl, Eventually.of_forall fun t ↦ hasDerivAt_const t x₀,
      Eventually.of_forall fun t ↦ by simpa [A_op, B_op] using hasDerivAt_const t (0 : H)⟩
  · refine ⟨(LipschitzWith.const x₀).lipschitzOnWith.absolutelyContinuousOnInterval,
      (LipschitzWith.const (0 : H)).lipschitzOnWith.absolutelyContinuousOnInterval,
      rfl, rfl, Eventually.of_forall fun t ↦ hasDerivAt_const t x₀,
      Eventually.of_forall fun t ↦ by simpa [A_op, B_op] using hasDerivAt_const t (0 : H)⟩
  · have hz_diff : ‖z 0 - z_lam 0‖ = 1 / 4 := by
      have heq : z 0 - z_lam 0 = (-(1 / 4 : ℝ)) • x₀ := by
        ext i; simp [z, z_lam, C_op, D_op, x, v, u]
      rw [heq, norm_smul, hx₀_norm, mul_one, Real.norm_eq_abs]
      norm_num
    rw [hz_diff]
    simp only [sub_self, norm_zero, mul_zero, add_zero, zero_add, sub_zero]
    have hL_eq : L = 1 := by simp [L]
    have hL'_eq : L' = 3 := by dsimp only [L']; rw [hx₀_norm]; norm_num
    have hexp_ge : (1 : ℝ) ≤ Real.exp ((2 + 1 * 1) * 1 / 2) :=
      Real.one_le_exp (by norm_num)
    dsimp only [c₃_paper]
    rw [hC_norm, hL_eq, hL'_eq]
    have hnorm4 : ‖(1 / 4 : ℝ)‖ = 1 / 4 := by rw [Real.norm_eq_abs]; norm_num
    rw [hnorm4]
    nlinarith

end ErrataCounterexamples

end Papers.arxiv_2401_11593
