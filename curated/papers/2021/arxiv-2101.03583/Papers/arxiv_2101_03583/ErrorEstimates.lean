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
public import PaperLib.NumericalAnalysis.TimeIntegration.KuttaThreeEighths
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Module

/-!
# Target Error Estimates, Residual Network Error Bounds, and Rollout Stability

This module formalizes the one-step training target error analysis, quadrature-interpolation
decompositions for Forward Euler, second-order Runge–Kutta (`RK2`), and fourth-order `3/8`-rule
Runge–Kutta (`RK4`) targets, residual neural network solver error bounds, target-dominance
convergence of dataset `Mean(L_2)` error, and multi-step discrete trajectory rollout stability
from Sections 2.2, 3.1, and 3.2 of Changxin Qiu, Aaron Bendickson, Joshua Kalyanapu, and Jue
Yan, *Accuracy and Architecture Studies of Residual Neural Network solving Ordinary Differential
Equations* (`arXiv:2101.03583v1`,
`Accuracy_and_architecture_studies_of_DNN.tex`). All results in
this module are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `toTimeFirst` smoothness and `KuttaThreeEighths` bridges: `contDiff_uncurry_toTimeFirst_iff`,
  `rk4Increment_eq_kuttaThreeEighthsIncrement`, `rk4Target_eq_kuttaThreeEighthsStep`,
  `rk4Target_eq_explicitStepNonauto`, `rk4Target_toNonauto_eq_explicitStep`.
- General one-step target vs exact error: `norm_oneStepTarget_sub_exact_eq`,
  `norm_oneStepTarget_sub_exact_le_of_lipschitz`, `lemma1_oneStep_target_error_le`,
  `norm_localTruncationError_le_of_target_error_le`.
- Forward Euler `O(Δ²)` target error: `forwardEulerTarget_sub_exact_eq_integral`,
  `hasDerivAt_nonauto_along_solution`, `norm_localTruncationError_forwardEuler_le`,
  `norm_forwardEulerTarget_sub_exact_le`, `exists_forwardEulerTarget_error_le`,
  `exists_eta_forwardEulerTarget_scalar`.
- `RK2` `O(Δ³)` target error: `norm_rk2Target_sub_exact_le_quad_add_stage`,
  `integral_rk2_linear_interpolant_eq`, `norm_rk2_trapezoidal_quadrature_sub_integral_le`,
  `norm_rk2Stage2_sub_exact_le`, `norm_localTruncationError_rk2_le`,
  `norm_rk2Target_sub_exact_le`, `exists_rk2Target_error_le`.
- `3/8`-rule `RK4` `O(Δ⁵)` target error: `norm_rk4Target_sub_exact_le_quad_add_stage`,
  `integral_rk4_cubic_interpolant_eq`, `norm_rk4_simpson_quadrature_sub_integral_le`,
  `exists_rk4_stage_diff_le`, `exists_localTruncationError_rk4_le`, `exists_rk4Target_error_le`.
- `ResNet` solver error, `Mean(L_2)` convergence, and rollout bounds:
  `thm1_resnet_error_additive_le`, `thm1_resnet_error_le`, `thm1_resnet_error_of_roundoff_le`,
  `thm1_resnet_forwardEuler_error_le`, `thm1_resnet_rk2_error_le`, `thm1_resnet_rk4_error_le`,
  `abs_meanL2Error_sub_targetMeanL2Error_le_sqrt_meanSqLoss`,
  `tendsto_meanL2Error_targetMeanL2Error_of_tendsto_meanSqLoss`,
  `norm_resnet_trajectory_sub_exact_le`, `norm_resnet_trajectory_sub_flow_le`.

## Source correspondence

- Section 3.1, Lemma 1, Remark 1, Cases I–III, and Theorem 1 (``,
  ``, ``, ``,
  ``, ``, ``, lines 393–583).
- Section 2.2 (``, lines 372–380) and Section 3.2
  (``, ``, lines 611–623).

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2101_03583.Errata` for the three
Section 3.1 discrepancies and their smooth autonomous counterexamples, repaired here via sharp
supremum bounds, direct stage-quadrature discrepancy bounds, and explicit additive / proportional
/ `Δ ≥ Δ₀` bounds.
-/

public section

namespace Papers.arxiv_2101_03583

/-! ### Smoothness Equivalence for `toTimeFirst` and Bridges to `KuttaThreeEighths` -/

/-- Joint `C^k` regularity of `Function.uncurry (toTimeFirst F)` is equivalent to joint `C^k`
regularity of `Function.uncurry F` via coordinate swap on the product space. -/
theorem contDiff_uncurry_toTimeFirst_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ → E} {k : WithTop ℕ∞} :
    ContDiff ℝ k (Function.uncurry (toTimeFirst F)) ↔ ContDiff ℝ k (Function.uncurry F) := by
  have h1 : Function.uncurry (toTimeFirst F) =
      Function.uncurry F ∘ ContinuousLinearEquiv.prodComm ℝ ℝ E := by
    ext ⟨t, x⟩; simp [toTimeFirst_apply]
  have h2 : Function.uncurry F =
      Function.uncurry (toTimeFirst F) ∘ ContinuousLinearEquiv.prodComm ℝ E ℝ := by
    ext ⟨x, t⟩; simp [toTimeFirst_apply]
  exact ⟨fun h ↦ h2 ▸ h.comp (ContinuousLinearEquiv.prodComm ℝ E ℝ).contDiff,
    fun h ↦ h1 ▸ h.comp (ContinuousLinearEquiv.prodComm ℝ ℝ E).contDiff⟩

section KuttaBridges
variable {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))

private lemma rk4Stage1_eq_kutta (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Stage1 F t₀ y₁ = ButcherTableau.kuttaThreeEighthsStage1 (toTimeFirst F) t₀ y₁ := by
  rw [rk4Stage1_apply, ButcherTableau.kuttaThreeEighthsStage1_apply, toTimeFirst_apply]
private lemma rk4Stage2_eq_kutta (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Stage2 F t₀ Δ y₁ = ButcherTableau.kuttaThreeEighthsStage2 (toTimeFirst F) t₀ Δ y₁ := by
  rw [rk4Stage2_apply, ButcherTableau.kuttaThreeEighthsStage2_apply, rk4Stage1_eq_kutta,
    toTimeFirst_apply]
private lemma rk4Stage3_eq_kutta (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Stage3 F t₀ Δ y₁ = ButcherTableau.kuttaThreeEighthsStage3 (toTimeFirst F) t₀ Δ y₁ := by
  rw [rk4Stage3_apply, ButcherTableau.kuttaThreeEighthsStage3_apply, rk4Stage1_eq_kutta,
    rk4Stage2_eq_kutta, toTimeFirst_apply]
private lemma rk4Stage4_eq_kutta (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Stage4 F t₀ Δ y₁ = ButcherTableau.kuttaThreeEighthsStage4 (toTimeFirst F) t₀ Δ y₁ := by
  rw [rk4Stage4_apply, ButcherTableau.kuttaThreeEighthsStage4_apply, rk4Stage1_eq_kutta,
    rk4Stage2_eq_kutta, rk4Stage3_eq_kutta, toTimeFirst_apply]

/-- `rk4Increment` agrees with `ButcherTableau.kuttaThreeEighthsIncrement` on `toTimeFirst F`. -/
theorem rk4Increment_eq_kuttaThreeEighthsIncrement (t₀ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n))
    (Δ : ℝ) : rk4Increment F t₀ y₁ Δ =
      ButcherTableau.kuttaThreeEighthsIncrement (toTimeFirst F) t₀ Δ y₁ := by
  rw [rk4Increment_apply, ButcherTableau.kuttaThreeEighthsIncrement_apply, rk4Stage1_eq_kutta,
    rk4Stage2_eq_kutta, rk4Stage3_eq_kutta, rk4Stage4_eq_kutta]

/-- `rk4Target` agrees with `ButcherTableau.kuttaThreeEighthsStep` on `toTimeFirst F`. -/
theorem rk4Target_eq_kuttaThreeEighthsStep (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Target F t₀ Δ y₁ = ButcherTableau.kuttaThreeEighthsStep (toTimeFirst F) t₀ Δ y₁ := by
  rw [rk4Target_apply, rk4Increment_eq_kuttaThreeEighthsIncrement,
    ButcherTableau.kuttaThreeEighthsStep_apply]

/-- `rk4Target` agrees with the explicit non-autonomous Butcher step of `kuttaThreeEighths`. -/
theorem rk4Target_eq_explicitStepNonauto (t₀ Δ : ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Target F t₀ Δ y₁ =
      ButcherTableau.kuttaThreeEighths.explicitStepNonauto (toTimeFirst F) t₀ Δ y₁ := by
  rw [rk4Target_eq_kuttaThreeEighthsStep,
    ButcherTableau.kuttaThreeEighths_explicitStepNonauto_eq]

end KuttaBridges

/-- On an autonomous vector field `toNonauto F`, `rk4Target` reduces to
`ButcherTableau.kuttaThreeEighths.explicitStep F`. -/
theorem rk4Target_toNonauto_eq_explicitStep {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ Δ : ℝ)
    (y₁ : EuclideanSpace ℝ (Fin n)) :
    rk4Target (toNonauto F) t₀ Δ y₁ = ButcherTableau.kuttaThreeEighths.explicitStep F Δ y₁ := by
  rw [rk4Target_eq_explicitStepNonauto, toTimeFirst_toNonauto,
    ButcherTableau.explicitStepNonauto_const]

/-! ### General One-Step Target Error and Local Truncation Error -/

section OneStepError
variable {n : ℕ} (Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
  (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)

/-- Exact norm identity relating the one-step training target error at `y₁ = x t₀` to the local
truncation error scaled by `Δ > 0`. -/
theorem norm_oneStepTarget_sub_exact_eq {Δ : ℝ} (hΔ : 0 < Δ) {y₁ : EuclideanSpace ℝ (Fin n)}
    (hy₁ : y₁ = x t₀) :
    ‖oneStepTarget Φ t₀ Δ y₁ - x (t₀ + Δ)‖ = Δ * ‖localTruncationError Φ x t₀ Δ‖ := by
  subst hy₁
  rw [oneStepTarget_sub_exact_eq_neg_smul_localTruncationError Φ x t₀ hΔ.ne', norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_pos hΔ]

/-- Perturbed initial-state error bound for a one-step target whose increment map `Φ` is
`L`-Lipschitz in its state argument. -/
theorem norm_oneStepTarget_sub_exact_le_of_lipschitz {Δ L : ℝ} (hΔ : 0 < Δ)
    (hΦ : ∀ u v : EuclideanSpace ℝ (Fin n), ‖Φ t₀ u Δ - Φ t₀ v Δ‖ ≤ L * ‖u - v‖)
    (y₁ : EuclideanSpace ℝ (Fin n)) :
    ‖oneStepTarget Φ t₀ Δ y₁ - x (t₀ + Δ)‖ ≤
      (1 + Δ * L) * ‖y₁ - x t₀‖ + Δ * ‖localTruncationError Φ x t₀ Δ‖ := by
  have hsplit : oneStepTarget Φ t₀ Δ y₁ - x (t₀ + Δ) =
      (y₁ - x t₀) + Δ • (Φ t₀ y₁ Δ - Φ t₀ (x t₀) Δ) +
        (oneStepTarget Φ t₀ Δ (x t₀) - x (t₀ + Δ)) := by
    simp only [oneStepTarget_apply, smul_sub]; abel
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hΔ, norm_oneStepTarget_sub_exact_eq Φ x t₀ hΔ rfl]
  linarith [mul_le_mul_of_nonneg_left (hΦ y₁ (x t₀)) hΔ.le]

/-- One-step target error bound of order `k + 1` from a `k`-th order local truncation error
estimate `‖localTruncationError Φ x t₀ Δ‖ ≤ C * Δ ^ k` at `y₁ = x t₀`. -/
theorem lemma1_oneStep_target_error_le {Δ C : ℝ} {k : ℕ} (hΔ : 0 < Δ)
    {y₁ : EuclideanSpace ℝ (Fin n)} (hy₁ : y₁ = x t₀)
    (hτ : ‖localTruncationError Φ x t₀ Δ‖ ≤ C * Δ ^ k) :
    ‖oneStepTarget Φ t₀ Δ y₁ - x (t₀ + Δ)‖ ≤ C * Δ ^ (k + 1) := by
  rw [norm_oneStepTarget_sub_exact_eq Φ x t₀ hΔ hy₁]
  exact (mul_le_mul_of_nonneg_left hτ hΔ.le).trans_eq (by rw [pow_succ]; ring)

/-- Converse deduction of a `k`-th order local truncation error bound from a `(k + 1)`-th order
one-step target error bound for `Δ > 0`. -/
theorem norm_localTruncationError_le_of_target_error_le {Δ C : ℝ} {k : ℕ} (hΔ : 0 < Δ)
    (htarget : ‖oneStepTarget Φ t₀ Δ (x t₀) - x (t₀ + Δ)‖ ≤ C * Δ ^ (k + 1)) :
    ‖localTruncationError Φ x t₀ Δ‖ ≤ C * Δ ^ k := by
  rw [norm_oneStepTarget_sub_exact_eq Φ x t₀ hΔ rfl, pow_succ', ← mul_assoc,
    mul_comm C Δ, mul_assoc] at htarget
  exact le_of_mul_le_mul_left htarget hΔ

end OneStepError

/-! ### Shared Smoothness and Interpolatory Quadrature Helpers -/

private lemma exists_nonneg_upper_bound_on_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) {φ : X → ℝ} (hφ : ContinuousOn φ K) :
    ∃ M ≥ 0, ∀ x ∈ K, φ x ≤ M := by
  obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hne hφ
  exact ⟨max 0 (φ x₀), le_max_left 0 _, fun x hx ↦ (hmax hx).trans (le_max_right 0 _)⟩

private lemma contDiff_of_isNonautoIVPSolution {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ m (Function.uncurry F)) (hx : IsNonautoIVPSolution F t₀ x₀ x) :
    ContDiff ℝ (m + 1 : ℕ) x ∧ ContDiff ℝ m (fun t ↦ F (x t) t) := by
  have hy : ∀ t, HasDerivAt x (F (x t) t) t := (isNonautoIVPSolution_iff.mp hx).2
  have hdiff : Differentiable ℝ x := fun t ↦ (hy t).differentiableAt
  have hderiv : deriv x = fun t ↦ Function.uncurry F (x t, t) := funext fun t ↦ (hy t).deriv
  have hstep : ∀ k ≤ m, ContDiff ℝ (k : ℕ) x := by
    intro k hk; induction k with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        exact ⟨hdiff, by simp, hderiv ▸
          (hF.of_le (by exact_mod_cast (Nat.le_of_succ_le hk))).comp
            ((ih (Nat.le_of_succ_le hk)).prodMk contDiff_id)⟩
  have hx_m : ContDiff ℝ (m : ℕ) x := hstep m le_rfl
  refine ⟨?_, hF.comp (hx_m.prodMk contDiff_id)⟩
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  exact ⟨hdiff, by simp, hderiv ▸ hF.comp (hx_m.prodMk contDiff_id)⟩

private lemma integral_nodalReconstruct_eq_evalInterval {M : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (t₀ : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) (g : ℝ → E) :
    (∫ t in t₀..(t₀ + Δ),
      Lagrange.nodalReconstruct
        (fun j : Fin (M + 1) ↦ t₀ + Δ * Quadrature.equidistantUnitNodes M j)
        (fun j ↦ g (t₀ + Δ * Quadrature.equidistantUnitNodes M j)) t) =
      (Quadrature.closedNewtonCotesRule M).evalInterval t₀ Δ g := by
  have hrew : ∀ t : ℝ,
      Lagrange.nodalReconstruct
        (fun j : Fin (M + 1) ↦ t₀ + Δ * Quadrature.equidistantUnitNodes M j)
        (fun j ↦ g (t₀ + Δ * Quadrature.equidistantUnitNodes M j)) t =
      ∑ j : Fin (M + 1),
        (Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes M) j).eval
          (Δ⁻¹ * (t - t₀)) • g (t₀ + Δ * Quadrature.equidistantUnitNodes M j) := fun t ↦ by
    have ht : t = t₀ + Δ * (Δ⁻¹ * (t - t₀)) := by field_simp [hΔ]; ring
    conv_lhs => rw [ht]
    rw [Lagrange.nodalReconstruct_affine hΔ _ (Δ⁻¹ * (t - t₀)), Lagrange.nodalReconstruct_apply]
  simp_rw [hrew]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (M + 1))), IntervalIntegrable
      (fun t ↦ (Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes M) j).eval
        (Δ⁻¹ * (t - t₀)) • g (t₀ + Δ * Quadrature.equidistantUnitNodes M j))
      MeasureTheory.volume t₀ (t₀ + Δ) := fun j _ ↦ by
    have hcont0 : Continuous fun t : ℝ ↦
        (Lagrange.nodalReconstruct (Quadrature.equidistantUnitNodes M)
          (fun k : Fin (M + 1) ↦ if k = j then (1 : ℝ) else 0)) (Δ⁻¹ * (t - t₀)) :=
      (Lagrange.contDiff_nodalReconstruct (Quadrature.equidistantUnitNodes M)
        (fun k : Fin (M + 1) ↦ if k = j then (1 : ℝ) else 0) 0).continuous.comp
        (continuous_const.mul (continuous_id.sub continuous_const))
    have hcont : Continuous fun t : ℝ ↦
        (Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes M) j).eval
          (Δ⁻¹ * (t - t₀)) :=
      hcont0.congr fun t ↦ by
        simp [Lagrange.nodalReconstruct_apply, Finset.sum_ite_eq', Finset.mem_univ]
    exact (hcont.smul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint, Quadrature.closedNewtonCotesRule_def,
    Quadrature.UnitRule.evalInterval_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Quadrature.interpolatoryUnitRule_weights, Quadrature.interpolatoryUnitRule_nodes,
    intervalIntegral.integral_smul_const, smul_smul]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun s ↦ (Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes M) j).eval (Δ⁻¹ * s))
    t₀ (a := t₀) (b := t₀ + Δ)
  simp only [sub_self, add_sub_cancel_left] at hsub
  have hmul := intervalIntegral.integral_comp_mul_left
    (fun u ↦ (Lagrange.basis Finset.univ (Quadrature.equidistantUnitNodes M) j).eval u)
    (c := Δ⁻¹) (inv_ne_zero hΔ) (a := (0 : ℝ)) (b := Δ)
  simp only [mul_zero, inv_mul_cancel₀ hΔ, inv_inv, smul_eq_mul] at hmul
  exact hsub.trans hmul

/-! ### Forward Euler `O(Δ²)` Target Error and Scalar Weighted Mean-Value Identity -/

section ForwardEulerError
variable {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
  {x : ℝ → EuclideanSpace ℝ (Fin n)}

/-- Integral residual representation of the Forward Euler one-step target error. -/
theorem forwardEulerTarget_sub_exact_eq_integral {t₀ Δ : ℝ}
    (hx : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x)
    (hcont : ContinuousOn (fun t ↦ F (x t) t) (Set.uIcc t₀ (t₀ + Δ))) :
    forwardEulerTarget F t₀ Δ (x t₀) - x (t₀ + Δ) =
      ∫ t in t₀..(t₀ + Δ), (F (x t₀) t₀ - F (x t) t) := by
  have hode := nonauto_ode_integral_eq_on hx hcont
  rw [intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable,
    intervalIntegral.integral_const, add_sub_cancel_left, ← hode, forwardEulerTarget_apply]
  abel

/-- Complete time derivative of `s ↦ F (x s) s` along a differentiable trajectory solving
`x'(t) = F (x t) t`. -/
theorem hasDerivAt_nonauto_along_solution {t : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x t, t)) (hx : HasDerivAt x (F (x t) t) t) :
    HasDerivAt (fun s ↦ F (x s) s) ((fderiv ℝ (Function.uncurry F) (x t, t)) (F (x t) t, 1)) t :=
  hF.hasFDerivAt.comp_hasDerivAt_of_eq t (hx.prodMk (hasDerivAt_id' t)) rfl

/-- First-order local truncation error bound `‖τ(Δ)‖ ≤ M₁ / 2 * Δ ^ 1` for Forward Euler under
a supremum bound `M₁` on the complete time derivative of `t ↦ F (x t) t` on `[t₀, t₀ + Δ]`. -/
theorem norm_localTruncationError_forwardEuler_le {t₀ Δ M₁ : ℝ} (hΔ : 0 < Δ)
    (hx : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x)
    (hg : ContDiffOn ℝ 1 (fun t ↦ F (x t) t) (Set.Icc t₀ (t₀ + Δ)))
    (hM₁ : ∀ t ∈ Set.Icc t₀ (t₀ + Δ),
      ‖derivWithin (fun s ↦ F (x s) s) (Set.Icc t₀ (t₀ + Δ)) t‖ ≤ M₁) :
    ‖localTruncationError (forwardEulerIncrement F) x t₀ Δ‖ ≤ M₁ / 2 * Δ ^ 1 := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ F (x s) s; let s := Set.Icc t₀ (t₀ + Δ)
  have hab : t₀ < t₀ + Δ := by linarith
  have hdiff_on : DifferentiableOn ℝ g s := hg.differentiableOn one_ne_zero
  have hlip : ∀ t ∈ s, ‖g t₀ - g t‖ ≤ M₁ * (t - t₀) := fun t ht ↦ by
    rw [norm_sub_rev]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := derivWithin g s) (s := s) (C := M₁)
      (fun u hu ↦ (hdiff_on u hu).hasDerivWithinAt) hM₁ (convex_Icc _ _)
      (Set.left_mem_Icc.mpr hab.le) ht
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hmv
  have hlin_int : IntervalIntegrable (fun t ↦ M₁ * (t - t₀)) MeasureTheory.volume t₀ (t₀ + Δ) :=
    (by fun_prop : Continuous fun t ↦ M₁ * (t - t₀)).intervalIntegrable _ _
  have hint_le : ‖∫ t in t₀..(t₀ + Δ), (g t₀ - g t)‖ ≤ M₁ / 2 * Δ ^ 2 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hab.le
      (Filter.Eventually.of_forall fun t ht ↦ hlip t (Set.Ioc_subset_Icc_self ht))
      hlin_int).trans_eq ?_
    have hqd : ∀ t ∈ Set.uIcc t₀ (t₀ + Δ),
        HasDerivAt (fun u ↦ M₁ / 2 * (u - t₀) ^ 2) (M₁ * (t - t₀)) t := fun t _ ↦
      ((((hasDerivAt_id' t).sub_const t₀).pow 2).const_mul (M₁ / 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hqd hlin_int]; ring
  apply norm_localTruncationError_le_of_target_error_le (forwardEulerIncrement F) x t₀ hΔ
  rwa [← forwardEulerTarget_eq_oneStepTarget,
    forwardEulerTarget_sub_exact_eq_integral hx (Set.uIcc_of_le hab.le ▸ hg.continuousOn)]

/-- Sharp `O(Δ²)` Forward Euler one-step target error bound `≤ M₁ / 2 * Δ ^ 2`, deduced by
instantiating the general one-step target error lemma with `k = 1`. -/
theorem norm_forwardEulerTarget_sub_exact_le {t₀ Δ M₁ : ℝ} (hΔ : 0 < Δ)
    (hx : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x)
    (hg : ContDiffOn ℝ 1 (fun t ↦ F (x t) t) (Set.Icc t₀ (t₀ + Δ)))
    (hM₁ : ∀ t ∈ Set.Icc t₀ (t₀ + Δ),
      ‖derivWithin (fun s ↦ F (x s) s) (Set.Icc t₀ (t₀ + Δ)) t‖ ≤ M₁) :
    ‖forwardEulerTarget F t₀ Δ (x t₀) - x (t₀ + Δ)‖ ≤ M₁ / 2 * Δ ^ 2 := by
  rw [forwardEulerTarget_eq_oneStepTarget]
  exact lemma1_oneStep_target_error_le (forwardEulerIncrement F) x t₀ hΔ rfl
    (norm_localTruncationError_forwardEuler_le hΔ hx hg hM₁)

/-- Uniform `O(Δ²)` Forward Euler target error bound with constant `C = C(F) ≥ 0` on `[0, Δ₀]`
for any `C^1` vector field `F` and global solution `x`. -/
theorem exists_forwardEulerTarget_error_le {t₀ Δ₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (hx : IsNonautoIVPSolution F t₀ x₀ x)
    (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C ≥ 0, ∀ Δ ∈ Set.Icc 0 Δ₀,
      ‖forwardEulerTarget F t₀ Δ (x t₀) - x (t₀ + Δ)‖ ≤ C * Δ ^ 2 := by
  have hg : ContDiff ℝ 1 (fun t ↦ F (x t) t) := (contDiff_of_isNonautoIVPSolution (m := 1) hF hx).2
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_nonneg_upper_bound_on_compact isCompact_Icc
    (Set.nonempty_Icc.mpr (by linarith [hΔ₀] : t₀ ≤ t₀ + Δ₀))
    (continuous_norm.comp (hg.continuous_deriv le_rfl)).continuousOn
  refine ⟨M₁ / 2, by positivity, fun Δ hΔ ↦ ?_⟩
  rcases eq_or_lt_of_le hΔ.1 with rfl | hΔ_pos
  · simp [forwardEulerTarget_apply]
  · have hx_on : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x :=
      ((isNonautoIVPSolution_iff.mp hx).1.symm ▸ hx).isNonautoIVPSolutionOn Δ
    exact norm_forwardEulerTarget_sub_exact_le hΔ_pos hx_on hg.contDiffOn fun t ht ↦ by
      rw [(hg.differentiable one_ne_zero t).derivWithin (uniqueDiffOn_Icc (by linarith) t ht)]
      exact hM₁ t ⟨ht.1, by linarith [ht.2, hΔ.2]⟩

end ForwardEulerError

/-- In scalar dimension `n = 1`, for `0 < Δ` and `C^1` composite slope `g(t) = F (x t) t` on
`[t₀, t₀ + Δ]`, there exists an exact intermediate point `η ∈ [t₀, t₀ + Δ]` such that
`‖forwardEulerTarget F t₀ Δ (x t₀) - x (t₀ + Δ)‖ = Δ ^ 2 / 2 * ‖derivWithin g [t₀, t₀ + Δ] η‖`. -/
theorem exists_eta_forwardEulerTarget_scalar
    {F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1)} {t₀ Δ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 1)} (hΔ : 0 < Δ)
    (hx : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x)
    (hg : ContDiffOn ℝ 1 (fun t ↦ F (x t) t) (Set.Icc t₀ (t₀ + Δ))) :
    ∃ η ∈ Set.Icc t₀ (t₀ + Δ),
      ‖forwardEulerTarget F t₀ Δ (x t₀) - x (t₀ + Δ)‖ =
        Δ ^ 2 / 2 * ‖derivWithin (fun t ↦ F (x t) t) (Set.Icc t₀ (t₀ + Δ)) η‖ := by
  let s := Set.Icc t₀ (t₀ + Δ); let g : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ F (x t) t
  let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  have hnorm0 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |eval0 v| := fun v ↦ by
    have hsq : ‖v‖ ^ 2 = (eval0 v) ^ 2 := by rw [norm_sq_eq_sum, Fin.sum_univ_one]; rfl
    nlinarith [norm_nonneg v, abs_nonneg (eval0 v), sq_abs (eval0 v)]
  have hab : t₀ < t₀ + Δ := by linarith
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  let G : ℝ → ℝ := fun t ↦ eval0 (g t); let G' : ℝ → ℝ := derivWithin G s
  have hG_cd : ContDiffOn ℝ 1 G s := eval0.contDiff.comp_contDiffOn hg
  have hG'_cont : ContinuousOn G' s := hG_cd.continuousOn_derivWithin hu le_rfl
  have hG'_eq : ∀ t ∈ s, G' t = eval0 (derivWithin g s t) := fun t ht ↦
    (eval0.hasFDerivAt.comp_hasDerivWithinAt t
      (hg.differentiableOn one_ne_zero t ht).hasDerivWithinAt).derivWithin (hu t ht)
  let H : ℝ → ℝ := fun t ↦ (t₀ + Δ - t) * (G t - G t₀)
  have hH_cont : ContinuousOn H s :=
    (continuousOn_const.sub continuousOn_id).mul (hG_cd.continuousOn.sub continuousOn_const)
  have hH_deriv : ∀ t ∈ Set.Ioo t₀ (t₀ + Δ),
      HasDerivAt H ((G t₀ - G t) + (t₀ + Δ - t) * G' t) t := fun t ht ↦ by
    have hG_at := ((hG_cd.differentiableOn one_ne_zero t
      (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact ((by simpa using (hasDerivAt_id' t).const_sub (t₀ + Δ) :
      HasDerivAt (fun u ↦ t₀ + Δ - u) (-1) t).mul
        (hG_at.sub_const (G t₀))).congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun t ↦ G t₀ - G t) MeasureTheory.volume t₀ (t₀ + Δ) :=
    (continuousOn_const.sub (Set.uIcc_of_le hab.le ▸ hG_cd.continuousOn)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t ↦ (t₀ + Δ - t) * G' t) MeasureTheory.volume t₀
      (t₀ + Δ) := ((continuousOn_const.sub continuousOn_id).mul
        (Set.uIcc_of_le hab.le ▸ hG'_cont)).intervalIntegrable
  have hibp : ∫ t in t₀..(t₀ + Δ), (G t₀ - G t) =
      -(∫ t in t₀..(t₀ + Δ), (t₀ + Δ - t) * G' t) := by
    have h0 : ∫ t in t₀..(t₀ + Δ), ((G t₀ - G t) + (t₀ + Δ - t) * G' t) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hH_cont hH_deriv
        (hint1.add hint2)]; simp [H]
    rw [intervalIntegral.integral_add hint1 hint2] at h0; linarith
  have hw_int : ∫ t in t₀..(t₀ + Δ), (t₀ + Δ - t) = Δ ^ 2 / 2 := by
    have hwd : ∀ t ∈ Set.uIcc t₀ (t₀ + Δ),
        HasDerivAt (fun u ↦ -((t₀ + Δ - u) ^ 2 / 2)) (t₀ + Δ - t) t := fun t _ ↦
      ((((by simpa using (hasDerivAt_id' t).const_sub (t₀ + Δ) :
        HasDerivAt (fun u ↦ t₀ + Δ - u) (-1) t).pow 2).div_const 2).neg).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hwd
      ((by fun_prop : Continuous fun t ↦ t₀ + Δ - t).intervalIntegrable _ _)]; ring
  obtain ⟨tmin, htmin, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hG'_cont
  obtain ⟨tmax, htmax, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) hG'_cont
  have hlo : Δ ^ 2 / 2 * G' tmin ≤ ∫ t in t₀..(t₀ + Δ), (t₀ + Δ - t) * G' t := by
    have hm := intervalIntegral.integral_mono_on hab.le
      ((by fun_prop : Continuous fun t ↦ (t₀ + Δ - t) * G' tmin).intervalIntegrable _ _) hint2
      fun t ht ↦ mul_le_mul_of_nonneg_left (hmin ht) (by linarith [ht.2])
    rwa [intervalIntegral.integral_mul_const, hw_int] at hm
  have hhi : (∫ t in t₀..(t₀ + Δ), (t₀ + Δ - t) * G' t) ≤ Δ ^ 2 / 2 * G' tmax := by
    have hm := intervalIntegral.integral_mono_on hab.le hint2
      ((by fun_prop : Continuous fun t ↦ (t₀ + Δ - t) * G' tmax).intervalIntegrable _ _)
      fun t ht ↦ mul_le_mul_of_nonneg_left (hmax ht) (by linarith [ht.2])
    rwa [intervalIntegral.integral_mul_const, hw_int] at hm
  have hpos_w : 0 < Δ ^ 2 / 2 := by positivity
  obtain ⟨η, hη, hG'η⟩ := isPreconnected_Icc.intermediate_value htmin htmax hG'_cont
    ⟨(le_div_iff₀' hpos_w).mpr hlo, (div_le_iff₀' hpos_w).mpr hhi⟩
  refine ⟨η, hη, ?_⟩
  have hint_eq : ∫ t in t₀..(t₀ + Δ), (t₀ + Δ - t) * G' t = Δ ^ 2 / 2 * G' η := by
    field_simp [hpos_w.ne'] at hG'η; linarith
  have heval_int : eval0 (∫ t in t₀..(t₀ + Δ), (g t₀ - g t)) =
      ∫ t in t₀..(t₀ + Δ), (G t₀ - G t) := by
    simpa [G, map_sub] using (eval0.intervalIntegral_comp_comm
      (intervalIntegrable_const.sub
        (Set.uIcc_of_le hab.le ▸ hg.continuousOn).intervalIntegrable)).symm
  rw [forwardEulerTarget_sub_exact_eq_integral hx (Set.uIcc_of_le hab.le ▸ hg.continuousOn),
    hnorm0, heval_int, hibp, hint_eq, abs_neg, abs_mul, abs_of_pos hpos_w, hG'_eq η hη,
    ← hnorm0 (derivWithin g s η)]

/-! ### Second-Order Runge–Kutta (`RK2`) `O(Δ³)` Target Error -/

section RK2Error
variable {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
  {x : ℝ → EuclideanSpace ℝ (Fin n)}

/-- Triangle-inequality decomposition of the `RK2` one-step target error into its trapezoidal
quadrature residual and second-stage slope error. -/
theorem norm_rk2Target_sub_exact_le_quad_add_stage {t₀ Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hx : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x)
    (hcont : ContinuousOn (fun t ↦ F (x t) t) (Set.uIcc t₀ (t₀ + Δ))) :
    ‖rk2Target F t₀ Δ (x t₀) - x (t₀ + Δ)‖ ≤
      ‖(Δ / 2 : ℝ) • (F (x t₀) t₀ + F (x (t₀ + Δ)) (t₀ + Δ)) -
          ∫ t in t₀..(t₀ + Δ), F (x t) t‖ +
        (Δ / 2) * ‖rk2Stage2 F t₀ Δ (x t₀) - F (x (t₀ + Δ)) (t₀ + Δ)‖ := by
  have hode := nonauto_ode_integral_eq_on hx hcont
  have hsplit : rk2Target F t₀ Δ (x t₀) - x (t₀ + Δ) =
      ((Δ / 2 : ℝ) • (F (x t₀) t₀ + F (x (t₀ + Δ)) (t₀ + Δ)) - ∫ t in t₀..(t₀ + Δ), F (x t) t) +
      (Δ / 2 : ℝ) • (rk2Stage2 F t₀ Δ (x t₀) - F (x (t₀ + Δ)) (t₀ + Δ)) := by
    rw [rk2Target_eq_div_two, rk2Stage1_apply, ← hode, smul_add, smul_add, smul_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hΔ zero_le_two)]

/-- Exact identity between the two-point trapezoidal quadrature sum on `[t₀, t₀ + Δ]` (`Δ ≠ 0`)
and the integral of the linear Lagrange interpolant through `(t₀, g t₀)` and `(t₀ + Δ, g(t₀+Δ))`. -/
theorem integral_rk2_linear_interpolant_eq {t₀ Δ : ℝ} (hΔ : Δ ≠ 0)
    (g : ℝ → EuclideanSpace ℝ (Fin n)) :
    (Δ / 2 : ℝ) • (g t₀ + g (t₀ + Δ)) =
      ∫ t in t₀..(t₀ + Δ),
        Lagrange.nodalReconstruct (fun j : Fin 2 ↦ t₀ + Δ * (![(0 : ℝ), 1] j))
          ![g t₀, g (t₀ + Δ)] t := by
  have hnodes : Quadrature.equidistantUnitNodes 1 = ![(0 : ℝ), 1] := by
    ext j; fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]
  have hvals : (fun j : Fin 2 ↦ g (t₀ + Δ * Quadrature.equidistantUnitNodes 1 j)) =
      ![g t₀, g (t₀ + Δ)] := by
    ext j i; fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]
  have hint := integral_nodalReconstruct_eq_evalInterval (M := 1) t₀ hΔ g
  rw [hvals] at hint; simp_rw [hnodes] at hint
  rw [← hint.symm, Quadrature.closedNewtonCotesRule_one, Quadrature.UnitRule.evalInterval_apply,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one]; module

/-- Sharp `M₂ / 12 * Δ ^ 3` trapezoidal quadrature remainder bound via the Cauchy–Rolle linear
Lagrange interpolation error formula on `[t₀, t₀ + Δ]`. -/
theorem norm_rk2_trapezoidal_quadrature_sub_integral_le {t₀ Δ M₂ : ℝ} (hΔ : 0 < Δ)
    {g : ℝ → EuclideanSpace ℝ (Fin n)} (hg : ContDiffOn ℝ 2 g (Set.Icc t₀ (t₀ + Δ)))
    (hM₂ : ∀ s ∈ Set.Icc t₀ (t₀ + Δ),
      ‖iteratedDerivWithin 2 g (Set.Icc t₀ (t₀ + Δ)) s‖ ≤ M₂) :
    ‖(Δ / 2 : ℝ) • (g t₀ + g (t₀ + Δ)) - ∫ t in t₀..(t₀ + Δ), g t‖ ≤ M₂ / 12 * Δ ^ 3 := by
  have hab : t₀ < t₀ + Δ := by linarith
  let ξ : Fin 2 → ℝ := fun j ↦ t₀ + Δ * (![(0 : ℝ), 1] j)
  have hξ_inj : Function.Injective ξ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [ξ, hΔ.ne'] at hij ⊢
  have hξ_mem : ∀ j : Fin 2, ξ j ∈ Set.Icc t₀ (t₀ + Δ) := fun j ↦ by
    fin_cases j <;> simp [ξ, hΔ.le]
  have hvals : (fun j : Fin 2 ↦ g (ξ j)) = ![g t₀, g (t₀ + Δ)] := by
    ext j i; fin_cases j <;> simp [ξ]
  let G₁ : ℝ → EuclideanSpace ℝ (Fin n) := Lagrange.nodalReconstruct ξ (fun j ↦ g (ξ j))
  have hG₁_eq : (Δ / 2 : ℝ) • (g t₀ + g (t₀ + Δ)) - ∫ t in t₀..(t₀ + Δ), g t =
      ∫ t in t₀..(t₀ + Δ), (G₁ t - g t) := by
    rw [integral_rk2_linear_interpolant_eq hΔ.ne' g, ← hvals, intervalIntegral.integral_sub
      ((Lagrange.contDiff_nodalReconstruct ξ _ 0).continuous.intervalIntegrable _ _)
      (hg.continuousOn.intervalIntegrable_of_Icc hab.le)]
  have hpt : ∀ t ∈ Set.Icc t₀ (t₀ + Δ),
      ‖G₁ t - g t‖ ≤ M₂ / 2 * ((t - t₀) * (t₀ + Δ - t)) := fun t ht ↦ by
    rw [norm_sub_rev]
    have hb := Lagrange.norm_sub_nodalReconstruct_le (M := 1) hab hξ_inj hξ_mem hg hM₂ ht
    rw [Fin.prod_univ_two] at hb
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one,
      Nat.factorial] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_sub_comm t (t₀ + Δ),
      abs_of_nonneg (sub_nonneg.mpr ht.2)] at hb
    exact hb.trans_eq (by ring)
  have hpoly_int : IntervalIntegrable (fun t ↦ M₂ / 2 * ((t - t₀) * (t₀ + Δ - t)))
      MeasureTheory.volume t₀ (t₀ + Δ) :=
    (by fun_prop : Continuous fun t ↦ M₂ / 2 * ((t - t₀) * (t₀ + Δ - t))).intervalIntegrable _ _
  have hint_poly : ∫ t in t₀..(t₀ + Δ), M₂ / 2 * ((t - t₀) * (t₀ + Δ - t)) =
      M₂ / 12 * Δ ^ 3 := by
    let P : ℝ → ℝ := fun u ↦ M₂ / 2 * (Δ * (u - t₀) ^ 2 / 2 - (u - t₀) ^ 3 / 3)
    have hPd : ∀ t ∈ Set.uIcc t₀ (t₀ + Δ),
        HasDerivAt P (M₂ / 2 * ((t - t₀) * (t₀ + Δ - t))) t := fun t _ ↦ by
      have hd1 := (hasDerivAt_id' t).sub_const t₀
      exact ((((hd1.pow 2).const_mul Δ).div_const 2).sub
        ((hd1.pow 3).div_const 3)).const_mul (M₂ / 2) |>.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hPd hpoly_int]; dsimp only [P]; ring
  rw [hG₁_eq]
  exact (intervalIntegral.norm_integral_le_of_norm_le hab.le
    (Filter.Eventually.of_forall fun t ht ↦ hpt t (Set.Ioc_subset_Icc_self ht))
    hpoly_int).trans_eq hint_poly

/-- Second-stage slope approximation bound `‖k₂ - F(x(t₀ + Δ), t₀ + Δ)‖ ≤ L * (M₁ / 2 * Δ ^ 2)`
for `RK2`, combining spatial Lipschitz continuity of `F` with Forward Euler's `O(Δ²)` error. -/
theorem norm_rk2Stage2_sub_exact_le {t₀ Δ L M₁ : ℝ} (hΔ : 0 < Δ) (hL : 0 ≤ L)
    (hLip : ∀ u v : EuclideanSpace ℝ (Fin n), ‖F u (t₀ + Δ) - F v (t₀ + Δ)‖ ≤ L * ‖u - v‖)
    (hx : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x)
    (hg : ContDiffOn ℝ 1 (fun t ↦ F (x t) t) (Set.Icc t₀ (t₀ + Δ)))
    (hM₁ : ∀ t ∈ Set.Icc t₀ (t₀ + Δ),
      ‖derivWithin (fun s ↦ F (x s) s) (Set.Icc t₀ (t₀ + Δ)) t‖ ≤ M₁) :
    ‖rk2Stage2 F t₀ Δ (x t₀) - F (x (t₀ + Δ)) (t₀ + Δ)‖ ≤ L * (M₁ / 2 * Δ ^ 2) := by
  rw [rk2Stage2_apply, rk2Stage1_apply, ← forwardEulerTarget_apply]
  exact (hLip _ _).trans (mul_le_mul_of_nonneg_left
    (norm_forwardEulerTarget_sub_exact_le hΔ hx hg hM₁) hL)

/-- Second-order local truncation error bound
`‖localTruncationError (rk2Increment F) x t₀ Δ‖ ≤ (L * M₁ / 4 + M₂ / 12) * Δ ^ 2` for `RK2`. -/
theorem norm_localTruncationError_rk2_le {t₀ Δ L M₁ M₂ : ℝ} (hΔ : 0 < Δ) (hL : 0 ≤ L)
    (hLip : ∀ u v : EuclideanSpace ℝ (Fin n), ‖F u (t₀ + Δ) - F v (t₀ + Δ)‖ ≤ L * ‖u - v‖)
    (hx : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x)
    (hg : ContDiffOn ℝ 2 (fun t ↦ F (x t) t) (Set.Icc t₀ (t₀ + Δ)))
    (hM₁ : ∀ t ∈ Set.Icc t₀ (t₀ + Δ),
      ‖derivWithin (fun s ↦ F (x s) s) (Set.Icc t₀ (t₀ + Δ)) t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc t₀ (t₀ + Δ),
      ‖iteratedDerivWithin 2 (fun s ↦ F (x s) s) (Set.Icc t₀ (t₀ + Δ)) t‖ ≤ M₂) :
    ‖localTruncationError (rk2Increment F) x t₀ Δ‖ ≤ (L * M₁ / 4 + M₂ / 12) * Δ ^ 2 := by
  have hab : t₀ < t₀ + Δ := by linarith
  apply norm_localTruncationError_le_of_target_error_le (rk2Increment F) x t₀ hΔ
  rw [← rk2Target_eq_oneStepTarget]
  have hsplit := norm_rk2Target_sub_exact_le_quad_add_stage hΔ.le hx
    (Set.uIcc_of_le hab.le ▸ hg.continuousOn)
  have hquad := norm_rk2_trapezoidal_quadrature_sub_integral_le hΔ hg hM₂
  have hstage := mul_le_mul_of_nonneg_left
    (norm_rk2Stage2_sub_exact_le hΔ hL hLip hx (hg.of_le (by norm_num)) hM₁)
    (div_nonneg hΔ.le zero_le_two)
  exact (hsplit.trans (add_le_add hquad hstage)).trans_eq (by ring)

/-- Sharp `O(Δ³)` `RK2` one-step target error bound `≤ (L * M₁ / 4 + M₂ / 12) * Δ ^ 3`, deduced
by instantiating the general one-step target error lemma with `k = 2`. -/
theorem norm_rk2Target_sub_exact_le {t₀ Δ L M₁ M₂ : ℝ} (hΔ : 0 < Δ) (hL : 0 ≤ L)
    (hLip : ∀ u v : EuclideanSpace ℝ (Fin n), ‖F u (t₀ + Δ) - F v (t₀ + Δ)‖ ≤ L * ‖u - v‖)
    (hx : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x)
    (hg : ContDiffOn ℝ 2 (fun t ↦ F (x t) t) (Set.Icc t₀ (t₀ + Δ)))
    (hM₁ : ∀ t ∈ Set.Icc t₀ (t₀ + Δ),
      ‖derivWithin (fun s ↦ F (x s) s) (Set.Icc t₀ (t₀ + Δ)) t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Icc t₀ (t₀ + Δ),
      ‖iteratedDerivWithin 2 (fun s ↦ F (x s) s) (Set.Icc t₀ (t₀ + Δ)) t‖ ≤ M₂) :
    ‖rk2Target F t₀ Δ (x t₀) - x (t₀ + Δ)‖ ≤ (L * M₁ / 4 + M₂ / 12) * Δ ^ 3 := by
  rw [rk2Target_eq_oneStepTarget]
  exact lemma1_oneStep_target_error_le (rk2Increment F) x t₀ hΔ rfl
    (norm_localTruncationError_rk2_le hΔ hL hLip hx hg hM₁ hM₂)

/-- Uniform `O(Δ³)` `RK2` target error bound with constant `C = C(F) ≥ 0` on `[0, Δ₀]` for any
`C^2` vector field `F` and global solution `x`. -/
theorem exists_rk2Target_error_le {t₀ Δ₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (hx : IsNonautoIVPSolution F t₀ x₀ x)
    (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C ≥ 0, ∀ Δ ∈ Set.Icc 0 Δ₀,
      ‖rk2Target F t₀ Δ (x t₀) - x (t₀ + Δ)‖ ≤ C * Δ ^ 3 := by
  obtain ⟨hx_cd, hg⟩ := contDiff_of_isNonautoIVPSolution (m := 2) hF hx
  have hg1 : ContDiff ℝ 1 (fun t ↦ F (x t) t) := hg.of_le (by norm_num)
  have hne : (Set.Icc t₀ (t₀ + Δ₀)).Nonempty := Set.nonempty_Icc.mpr (by linarith [hΔ₀])
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_nonneg_upper_bound_on_compact isCompact_Icc hne
    (continuous_norm.comp (hg1.continuous_deriv le_rfl)).continuousOn
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_nonneg_upper_bound_on_compact isCompact_Icc hne
    (continuous_norm.comp (hg.continuous_iteratedDeriv 2 le_rfl)).continuousOn
  let uFE : ℝ → EuclideanSpace ℝ (Fin n) := fun Δ ↦ forwardEulerTarget F t₀ Δ (x t₀)
  have huFE_cont : Continuous uFE := by simp only [uFE, forwardEulerTarget_apply]; fun_prop
  have hx_cont : Continuous x := hx_cd.continuous
  have hF_c1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by norm_num)
  have hF_diff : Differentiable ℝ (Function.uncurry F) := hF_c1.differentiable one_ne_zero
  obtain ⟨L, hL0, hLb⟩ := exists_nonneg_upper_bound_on_compact (isCompact_Icc.prod isCompact_Icc)
    ⟨(0, 0), ⟨le_rfl, hΔ₀⟩, ⟨le_rfl, zero_le_one⟩⟩
    ((continuous_norm.comp (hF_c1.continuous_fderiv one_ne_zero)).comp
      (show Continuous fun q : ℝ × ℝ ↦
        (x (t₀ + q.1) + q.2 • (uFE q.1 - x (t₀ + q.1)), t₀ + q.1) by fun_prop)).continuousOn
  refine ⟨L * M₁ / 4 + M₂ / 12, by positivity, fun Δ hΔ ↦ ?_⟩
  rcases eq_or_lt_of_le hΔ.1 with rfl | hΔ_pos
  · simp [rk2Target_apply, rk2Increment_apply]
  · have hab : t₀ < t₀ + Δ := by linarith
    have hx_on : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x :=
      ((isNonautoIVPSolution_iff.mp hx).1.symm ▸ hx).isNonautoIVPSolutionOn Δ
    have hM₁_Δ : ∀ t ∈ Set.Icc t₀ (t₀ + Δ),
        ‖derivWithin (fun s ↦ F (x s) s) (Set.Icc t₀ (t₀ + Δ)) t‖ ≤ M₁ := fun t ht ↦ by
      rw [(hg1.differentiable one_ne_zero t).derivWithin (uniqueDiffOn_Icc hab t ht)]
      exact hM₁ t ⟨ht.1, by linarith [ht.2, hΔ.2]⟩
    have hM₂_Δ : ∀ t ∈ Set.Icc t₀ (t₀ + Δ),
        ‖iteratedDerivWithin 2 (fun s ↦ F (x s) s) (Set.Icc t₀ (t₀ + Δ)) t‖ ≤ M₂ := fun t ht ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hg.contDiffAt ht]
      exact hM₂ t ⟨ht.1, by linarith [ht.2, hΔ.2]⟩
    let δ : EuclideanSpace ℝ (Fin n) := uFE Δ - x (t₀ + Δ)
    have hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun θ ↦ Function.uncurry F (x (t₀ + Δ) + θ • δ, t₀ + Δ))
          ((fderiv ℝ (Function.uncurry F) (x (t₀ + Δ) + θ • δ, t₀ + Δ)) (δ, 0))
          (Set.Icc 0 1) θ := fun θ _ ↦
      (((hF_diff _).hasFDerivAt.comp θ
        ((((hasDerivAt_const θ (x (t₀ + Δ))).add ((hasDerivAt_id' θ).smul_const δ)).hasFDerivAt
          ).prodMk (hasDerivAt_const θ (t₀ + Δ)).hasFDerivAt)).hasDerivAt.congr_deriv
            (by simp)).hasDerivWithinAt
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.Icc (0 : ℝ) 1) (C := L * ‖δ‖) hseg
      (fun θ hθ ↦ ((fderiv ℝ (Function.uncurry F) _).le_opNorm (δ, 0)).trans
        (by rw [show ‖(δ, (0 : ℝ))‖ = ‖δ‖ by simp [Prod.norm_def]]
            exact mul_le_mul_of_nonneg_right (hLb (Δ, θ) ⟨hΔ, hθ⟩) (norm_nonneg δ)))
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [Function.uncurry_apply_pair, zero_smul, add_zero, one_smul, sub_zero,
      Real.norm_eq_abs, abs_one, mul_one] at hmv
    have hmv' : ‖F (uFE Δ) (t₀ + Δ) - F (x (t₀ + Δ)) (t₀ + Δ)‖ ≤ L * ‖δ‖ := by simpa [δ] using hmv
    have hstage : ‖rk2Stage2 F t₀ Δ (x t₀) - F (x (t₀ + Δ)) (t₀ + Δ)‖ ≤
        L * (M₁ / 2 * Δ ^ 2) := by
      rw [rk2Stage2_apply, rk2Stage1_apply, ← forwardEulerTarget_apply]
      exact hmv'.trans (mul_le_mul_of_nonneg_left
        (norm_forwardEulerTarget_sub_exact_le hΔ_pos hx_on hg1.contDiffOn hM₁_Δ) hL0)
    have hsplit := norm_rk2Target_sub_exact_le_quad_add_stage hΔ.1 hx_on hg.continuous.continuousOn
    have hquad := norm_rk2_trapezoidal_quadrature_sub_integral_le hΔ_pos hg.contDiffOn hM₂_Δ
    exact (hsplit.trans (add_le_add hquad
      (mul_le_mul_of_nonneg_left hstage (div_nonneg hΔ.1 zero_le_two)))).trans_eq (by ring)

end RK2Error

/-! ### Fourth-Order `3/8`-Rule Runge–Kutta (`RK4`) `O(Δ⁵)` Target Error -/

section RK4Error
variable {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
  {x : ℝ → EuclideanSpace ℝ (Fin n)}

/-- Triangle-inequality decomposition of the `3/8`-rule `RK4` one-step target error into its
Simpson `3/8` quadrature residual and Kutta `3/8` stage-vs-exact-slope difference. -/
theorem norm_rk4Target_sub_exact_le_quad_add_stage {t₀ Δ : ℝ}
    (hx : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x)
    (hcont : ContinuousOn (fun t ↦ F (x t) t) (Set.uIcc t₀ (t₀ + Δ))) :
    ‖rk4Target F t₀ Δ (x t₀) - x (t₀ + Δ)‖ ≤
      ‖(Δ / 8 : ℝ) • (F (x t₀) t₀ + (3 : ℝ) • F (x (t₀ + Δ / 3)) (t₀ + Δ / 3) +
          (3 : ℝ) • F (x (t₀ + 2 * Δ / 3)) (t₀ + 2 * Δ / 3) + F (x (t₀ + Δ)) (t₀ + Δ)) -
        ∫ t in t₀..(t₀ + Δ), F (x t) t‖ +
      ‖(Δ / 8 : ℝ) • (rk4Stage1 F t₀ (x t₀) + (3 : ℝ) • rk4Stage2 F t₀ Δ (x t₀) +
          (3 : ℝ) • rk4Stage3 F t₀ Δ (x t₀) + rk4Stage4 F t₀ Δ (x t₀)) -
        (Δ / 8 : ℝ) • (F (x t₀) t₀ + (3 : ℝ) • F (x (t₀ + Δ / 3)) (t₀ + Δ / 3) +
          (3 : ℝ) • F (x (t₀ + 2 * Δ / 3)) (t₀ + 2 * Δ / 3) + F (x (t₀ + Δ)) (t₀ + Δ))‖ := by
  have hode := nonauto_ode_integral_eq_on hx hcont
  have hsplit : rk4Target F t₀ Δ (x t₀) - x (t₀ + Δ) =
      ((Δ / 8 : ℝ) • (F (x t₀) t₀ + (3 : ℝ) • F (x (t₀ + Δ / 3)) (t₀ + Δ / 3) +
          (3 : ℝ) • F (x (t₀ + 2 * Δ / 3)) (t₀ + 2 * Δ / 3) + F (x (t₀ + Δ)) (t₀ + Δ)) -
        ∫ t in t₀..(t₀ + Δ), F (x t) t) +
      ((Δ / 8 : ℝ) • (rk4Stage1 F t₀ (x t₀) + (3 : ℝ) • rk4Stage2 F t₀ Δ (x t₀) +
          (3 : ℝ) • rk4Stage3 F t₀ Δ (x t₀) + rk4Stage4 F t₀ Δ (x t₀)) -
        (Δ / 8 : ℝ) • (F (x t₀) t₀ + (3 : ℝ) • F (x (t₀ + Δ / 3)) (t₀ + Δ / 3) +
          (3 : ℝ) • F (x (t₀ + 2 * Δ / 3)) (t₀ + 2 * Δ / 3) + F (x (t₀ + Δ)) (t₀ + Δ))) := by
    rw [rk4Target_eq_div_eight, ← hode]; abel
  rw [hsplit]; exact norm_add_le _ _

/-- Exact identity between the four-point Simpson `3/8` quadrature sum on `[t₀, t₀ + Δ]` (`Δ ≠ 0`)
and the integral of the cubic Lagrange interpolant at equidistant nodes. -/
theorem integral_rk4_cubic_interpolant_eq {t₀ Δ : ℝ} (hΔ : Δ ≠ 0)
    (g : ℝ → EuclideanSpace ℝ (Fin n)) :
    (Δ / 8 : ℝ) • (g t₀ + (3 : ℝ) • g (t₀ + Δ / 3) + (3 : ℝ) • g (t₀ + 2 * Δ / 3) +
        g (t₀ + Δ)) =
      ∫ t in t₀..(t₀ + Δ),
        Lagrange.nodalReconstruct
          (fun j : Fin 4 ↦ t₀ + Δ * Quadrature.equidistantUnitNodes 3 j)
          (fun j ↦ g (t₀ + Δ * Quadrature.equidistantUnitNodes 3 j)) t := by
  rw [integral_nodalReconstruct_eq_evalInterval (M := 3) t₀ hΔ g,
    Quadrature.evalInterval_closedNewtonCotesRule_three]

/-- Simpson `3/8` four-point quadrature remainder bound `≤ M₄ / 12 * Δ ^ 5` on `[t₀, t₀ + Δ]`. -/
theorem norm_rk4_simpson_quadrature_sub_integral_le {t₀ Δ M₄ : ℝ} (hΔ : 0 < Δ)
    {g : ℝ → EuclideanSpace ℝ (Fin n)} (hg : ContDiffOn ℝ 4 g (Set.Icc t₀ (t₀ + Δ)))
    (hM₄ : ∀ s ∈ Set.Icc t₀ (t₀ + Δ),
      ‖iteratedDerivWithin 4 g (Set.Icc t₀ (t₀ + Δ)) s‖ ≤ M₄) :
    ‖(Δ / 8 : ℝ) • (g t₀ + (3 : ℝ) • g (t₀ + Δ / 3) + (3 : ℝ) • g (t₀ + 2 * Δ / 3) +
        g (t₀ + Δ)) - ∫ t in t₀..(t₀ + Δ), g t‖ ≤ M₄ / 12 * Δ ^ 5 :=
  Quadrature.norm_simpsonThreeEighths_sub_integral_le hΔ hg hM₄

/-- Fifth-order `O(Δ⁵)` stage-vs-exact-slope difference bound for Kutta's `3/8`-rule `RK4` method
along any global solution of a `C^4` ODE system on `[0, Δ₀]`. -/
theorem exists_rk4_stage_diff_le {t₀ Δ₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 4 (Function.uncurry F)) (hx : IsNonautoIVPSolution F t₀ x₀ x)
    (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C ≥ 0, ∀ Δ ∈ Set.Icc 0 Δ₀,
      ‖(Δ / 8 : ℝ) • (rk4Stage1 F t₀ (x t₀) + (3 : ℝ) • rk4Stage2 F t₀ Δ (x t₀) +
          (3 : ℝ) • rk4Stage3 F t₀ Δ (x t₀) + rk4Stage4 F t₀ Δ (x t₀)) -
        (Δ / 8 : ℝ) • (F (x t₀) t₀ + (3 : ℝ) • F (x (t₀ + Δ / 3)) (t₀ + Δ / 3) +
          (3 : ℝ) • F (x (t₀ + 2 * Δ / 3)) (t₀ + 2 * Δ / 3) +
          F (x (t₀ + Δ)) (t₀ + Δ))‖ ≤ C * Δ ^ 5 := by
  have hy : ∀ t, HasDerivAt x (toTimeFirst F t (x t)) t :=
    fun t ↦ by simpa [toTimeFirst_apply] using (isNonautoIVPSolution_iff.mp hx).2 t
  obtain ⟨C, hC0, hC⟩ := ButcherTableau.exists_kuttaThreeEighths_stage_quad_diff_le
    (t₀ := t₀) (contDiff_uncurry_toTimeFirst_iff.mpr hF) hy hΔ₀
  refine ⟨C, hC0, fun Δ hΔ ↦ (hC Δ hΔ).trans_eq' ?_⟩
  congr 1
  rw [← rk4Increment_eq_kuttaThreeEighthsIncrement, rk4Increment_apply, smul_smul,
    show Δ * (1 / 8 : ℝ) = Δ / 8 by ring]
  simp only [toTimeFirst_apply]

/-- Fourth-order `O(Δ⁴)` local truncation error bound for Kutta's `3/8`-rule `RK4` method on
`(0, Δ₀]` for any `C^4` vector field `F` and global solution `x`. -/
theorem exists_localTruncationError_rk4_le {t₀ Δ₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 4 (Function.uncurry F)) (hx : IsNonautoIVPSolution F t₀ x₀ x)
    (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C ≥ 0, ∀ Δ ∈ Set.Ioc 0 Δ₀,
      ‖localTruncationError (rk4Increment F) x t₀ Δ‖ ≤ C * Δ ^ 4 := by
  obtain ⟨C_st, hCst0, hCst⟩ := exists_rk4_stage_diff_le hF hx hΔ₀
  have hg : ContDiff ℝ 4 (fun t ↦ F (x t) t) := (contDiff_of_isNonautoIVPSolution (m := 4) hF hx).2
  obtain ⟨M₄, hM₄0, hM₄⟩ := exists_nonneg_upper_bound_on_compact isCompact_Icc
    (Set.nonempty_Icc.mpr (by linarith [hΔ₀] : t₀ ≤ t₀ + Δ₀))
    (continuous_norm.comp (hg.continuous_iteratedDeriv 4 le_rfl)).continuousOn
  refine ⟨M₄ / 12 + C_st, by positivity, fun Δ hΔ ↦ ?_⟩
  have hab : t₀ < t₀ + Δ := by linarith [hΔ.1]
  have hx_on : IsNonautoIVPSolutionOn F t₀ Δ (x t₀) x :=
    ((isNonautoIVPSolution_iff.mp hx).1.symm ▸ hx).isNonautoIVPSolutionOn Δ
  apply norm_localTruncationError_le_of_target_error_le (rk4Increment F) x t₀ hΔ.1
  rw [← rk4Target_eq_oneStepTarget]
  have hsplit := norm_rk4Target_sub_exact_le_quad_add_stage hx_on hg.continuous.continuousOn
  have hquad := norm_rk4_simpson_quadrature_sub_integral_le hΔ.1 hg.contDiffOn fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hg.contDiffAt hs]
    exact hM₄ s ⟨hs.1, by linarith [hs.2, hΔ.2]⟩
  exact (hsplit.trans (add_le_add hquad (hCst Δ (Set.Ioc_subset_Icc_self hΔ)))).trans_eq (by ring)

/-- Uniform `O(Δ⁵)` `3/8`-rule `RK4` target error bound with constant `C = C(F) ≥ 0` on `[0, Δ₀]`
for any `C^4` vector field `F` and global solution `x`, instantiating the general one-step target
error lemma with `k = 4` for `Δ > 0`. -/
theorem exists_rk4Target_error_le {t₀ Δ₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 4 (Function.uncurry F)) (hx : IsNonautoIVPSolution F t₀ x₀ x)
    (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C ≥ 0, (∀ Δ ∈ Set.Icc 0 Δ₀, ‖rk4Target F t₀ Δ (x t₀) - x (t₀ + Δ)‖ ≤ C * Δ ^ 5) ∧
      (∀ Δ ∈ Set.Ioc 0 Δ₀, ‖localTruncationError (rk4Increment F) x t₀ Δ‖ ≤ C * Δ ^ 4) := by
  obtain ⟨C, hC0, hC_lte⟩ := exists_localTruncationError_rk4_le hF hx hΔ₀
  refine ⟨C, hC0, fun Δ hΔ ↦ ?_, hC_lte⟩
  rcases eq_or_lt_of_le hΔ.1 with rfl | hΔ_pos
  · simp [rk4Target_apply, rk4Increment_apply]
  · rw [rk4Target_eq_oneStepTarget]
    exact lemma1_oneStep_target_error_le (rk4Increment F) x t₀ hΔ_pos rfl
      (hC_lte Δ ⟨hΔ_pos, hΔ.2⟩)

end RK4Error

/-! ### Residual Network Solver Error Bounds, Target-Study Convergence, and Rollout Stability -/

section ResNetErrorAndRollout
variable {n : ℕ} (Θ : ResNet n)

/-- Additive decomposition of one-step `ResNet` solver error into training error
`‖Θ.step (x t₀) - y₂‖` plus `C * Δ ^ (k + 1)` target error from a `k`-th order one-step method. -/
theorem thm1_resnet_error_additive_le
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {Δ C : ℝ} {k : ℕ}
    {y₂ : EuclideanSpace ℝ (Fin n)} (hΔ : 0 < Δ) (hy₂ : y₂ = oneStepTarget Φ t₀ Δ (x t₀))
    (hτ : ‖localTruncationError Φ x t₀ Δ‖ ≤ C * Δ ^ k) :
    ‖Θ.step (x t₀) - x (t₀ + Δ)‖ ≤ ‖Θ.step (x t₀) - y₂‖ + C * Δ ^ (k + 1) := by
  subst hy₂
  exact (norm_sub_le_norm_sub_add_norm_sub (Θ.step (x t₀)) _ (x (t₀ + Δ))).trans
    (add_le_add le_rfl (lemma1_oneStep_target_error_le Φ x t₀ hΔ rfl hτ))

/-- Order-`(k + 1)` one-step `ResNet` solver error bound in the proportional training regime
`‖Θ.step (x t₀) - y₂‖ ≤ C_train * Δ ^ (k + 1)`. -/
theorem thm1_resnet_error_le
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {Δ C_train C_target : ℝ} {k : ℕ}
    {y₂ : EuclideanSpace ℝ (Fin n)} (hΔ : 0 < Δ) (hy₂ : y₂ = oneStepTarget Φ t₀ Δ (x t₀))
    (htrain : ‖Θ.step (x t₀) - y₂‖ ≤ C_train * Δ ^ (k + 1))
    (hτ : ‖localTruncationError Φ x t₀ Δ‖ ≤ C_target * Δ ^ k) :
    ‖Θ.step (x t₀) - x (t₀ + Δ)‖ ≤ (C_train + C_target) * Δ ^ (k + 1) :=
  ((thm1_resnet_error_additive_le Θ Φ x t₀ hΔ hy₂ hτ).trans
    (add_le_add htrain le_rfl)).trans_eq (by ring)

/-- Order-`(k + 1)` one-step `ResNet` solver error bound under fixed machine round-off tolerance
`‖Θ.step (x t₀) - y₂‖ ≤ ε_mach` on step sizes bounded away from zero (`0 < Δ₀ ≤ Δ`). -/
theorem thm1_resnet_error_of_roundoff_le
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {Δ₀ Δ ε_mach C_target : ℝ} {k : ℕ}
    {y₂ : EuclideanSpace ℝ (Fin n)} (hΔ₀ : 0 < Δ₀) (hΔ : Δ₀ ≤ Δ) (hε : 0 ≤ ε_mach)
    (hy₂ : y₂ = oneStepTarget Φ t₀ Δ (x t₀)) (htrain : ‖Θ.step (x t₀) - y₂‖ ≤ ε_mach)
    (hτ : ‖localTruncationError Φ x t₀ Δ‖ ≤ C_target * Δ ^ k) :
    ‖Θ.step (x t₀) - x (t₀ + Δ)‖ ≤ (ε_mach / Δ₀ ^ (k + 1) + C_target) * Δ ^ (k + 1) := by
  have hpow_pos : 0 < Δ₀ ^ (k + 1) := pow_pos hΔ₀ (k + 1)
  have hpow_le : Δ₀ ^ (k + 1) ≤ Δ ^ (k + 1) := pow_le_pow_left₀ hΔ₀.le hΔ (k + 1)
  have htrain' : ‖Θ.step (x t₀) - y₂‖ ≤ (ε_mach / Δ₀ ^ (k + 1)) * Δ ^ (k + 1) :=
    htrain.trans ((div_mul_cancel₀ ε_mach hpow_pos.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hpow_le (div_nonneg hε hpow_pos.le)))
  exact thm1_resnet_error_le Θ Φ x t₀ (hΔ₀.trans_le hΔ) hy₂ htrain' hτ

/-- Concrete `O(Δ²)` `ResNet` solver error bound when trained against Forward Euler targets. -/
theorem thm1_resnet_forwardEuler_error_le
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ Δ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (hx : IsNonautoIVPSolution F t₀ x₀ x)
    (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C ≥ 0, ∀ Δ ∈ Set.Icc 0 Δ₀, ‖Θ.step (x t₀) - x (t₀ + Δ)‖ ≤
      ‖Θ.step (x t₀) - forwardEulerTarget F t₀ Δ (x t₀)‖ + C * Δ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_forwardEulerTarget_error_le hF hx hΔ₀
  exact ⟨C, hC0, fun Δ hΔ ↦ (norm_sub_le_norm_sub_add_norm_sub (Θ.step (x t₀)) _ _).trans
    (add_le_add le_rfl (hC Δ hΔ))⟩

/-- Concrete `O(Δ³)` `ResNet` solver error bound when trained against `RK2` targets. -/
theorem thm1_resnet_rk2_error_le
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ Δ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (hx : IsNonautoIVPSolution F t₀ x₀ x)
    (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C ≥ 0, ∀ Δ ∈ Set.Icc 0 Δ₀, ‖Θ.step (x t₀) - x (t₀ + Δ)‖ ≤
      ‖Θ.step (x t₀) - rk2Target F t₀ Δ (x t₀)‖ + C * Δ ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := exists_rk2Target_error_le hF hx hΔ₀
  exact ⟨C, hC0, fun Δ hΔ ↦ (norm_sub_le_norm_sub_add_norm_sub (Θ.step (x t₀)) _ _).trans
    (add_le_add le_rfl (hC Δ hΔ))⟩

/-- Concrete `O(Δ⁵)` `ResNet` solver error bound when trained against `3/8`-rule `RK4` targets. -/
theorem thm1_resnet_rk4_error_le
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {t₀ Δ₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 4 (Function.uncurry F)) (hx : IsNonautoIVPSolution F t₀ x₀ x)
    (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C ≥ 0, ∀ Δ ∈ Set.Icc 0 Δ₀, ‖Θ.step (x t₀) - x (t₀ + Δ)‖ ≤
      ‖Θ.step (x t₀) - rk4Target F t₀ Δ (x t₀)‖ + C * Δ ^ 5 := by
  obtain ⟨C, hC0, hC, _⟩ := exists_rk4Target_error_le hF hx hΔ₀
  exact ⟨C, hC0, fun Δ hΔ ↦ (norm_sub_le_norm_sub_add_norm_sub (Θ.step (x t₀)) _ _).trans
    (add_le_add le_rfl (hC Δ hΔ))⟩

/-- Target-dominance inequality bounding `|meanL2Error Θ y₁ z₂ - targetMeanL2Error y₂ z₂|` by the
root mean squared training loss `Real.sqrt (Θ.meanSqLoss y₁ y₂)`. -/
theorem abs_meanL2Error_sub_targetMeanL2Error_le_sqrt_meanSqLoss {J : ℕ}
    (y₁ y₂ z₂ : Fin J → EuclideanSpace ℝ (Fin n)) :
    |meanL2Error Θ y₁ z₂ - targetMeanL2Error y₂ z₂| ≤ Real.sqrt (Θ.meanSqLoss y₁ y₂) := by
  rcases eq_or_ne J 0 with rfl | hJ
  · simp [meanL2Error_apply, targetMeanL2Error_apply, ResNet.meanSqLoss_apply]
  · have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ)
    let d : Fin J → ℝ := fun i ↦ ‖Θ.step (y₁ i) - y₂ i‖
    have hdiff_le : |meanL2Error Θ y₁ z₂ - targetMeanL2Error y₂ z₂| ≤
        (J : ℝ)⁻¹ * ∑ i : Fin J, d i := by
      rw [meanL2Error_apply, targetMeanL2Error_apply, ← mul_sub, ← Finset.sum_sub_distrib,
        abs_mul, abs_of_pos (inv_pos.mpr hJpos)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)) (inv_nonneg.mpr hJpos.le)
      exact (abs_norm_sub_norm_le _ _).trans_eq (by simp [d, sub_sub_sub_cancel_right])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    have hsq : ((J : ℝ)⁻¹ * ∑ i : Fin J, d i) ^ 2 ≤ Θ.meanSqLoss y₁ y₂ := by
      rw [ResNet.meanSqLoss_apply, mul_pow]
      have hsum_eq : (∑ j : Fin J, Θ.pairSqLoss (y₁ j) (y₂ j)) = ∑ i : Fin J, d i ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [ResNet.pairSqLoss_apply]
      rw [hsum_eq]
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by field_simp [hJpos.ne'])
    exact hdiff_le.trans (Real.le_sqrt_of_sq_le hsq)

end ResNetErrorAndRollout

/-- As the training mean squared loss `(Θseq k).meanSqLoss y₁ y₂` converges to `0`, the network
evaluation `meanL2Error` converges to `targetMeanL2Error y₂ z₂`. -/
theorem tendsto_meanL2Error_targetMeanL2Error_of_tendsto_meanSqLoss {n J : ℕ}
    (Θseq : ℕ → ResNet n) (y₁ y₂ z₂ : Fin J → EuclideanSpace ℝ (Fin n))
    (hloss : Filter.Tendsto (fun k ↦ (Θseq k).meanSqLoss y₁ y₂) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ meanL2Error (Θseq k) y₁ z₂) Filter.atTop
      (nhds (targetMeanL2Error y₂ z₂)) := by
  have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt ((Θseq k).meanSqLoss y₁ y₂))
      Filter.atTop (nhds 0) := by
    rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp hloss
  exact tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by
      rw [Real.norm_eq_abs]
      exact abs_meanL2Error_sub_targetMeanL2Error_le_sqrt_meanSqLoss (Θseq k) y₁ y₂ z₂)
    hsqrt

private lemma discrete_stability_sum_le {Λ ε : ℝ} {e : ℕ → ℝ} (hΛ : 0 ≤ Λ) (he0 : e 0 = 0)
    {N : ℕ} (hrec : ∀ m < N, e (m + 1) ≤ Λ * e m + ε) :
    e N ≤ (∑ m ∈ Finset.range N, Λ ^ m) * ε := by
  induction N with
  | zero => simp [he0]
  | succ N ih =>
      have hprev := ih fun m hm ↦ hrec m (Nat.lt_succ_of_lt hm)
      have hstep := hrec N (Nat.lt_succ_self N)
      have hsum : ∑ m ∈ Finset.range (N + 1), Λ ^ m = Λ * (∑ m ∈ Finset.range N, Λ ^ m) + 1 := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; simp_rw [pow_succ']
      rw [hsum, add_mul, one_mul, mul_assoc]
      linarith [mul_le_mul_of_nonneg_left hprev hΛ]

/-- Multi-step discrete stability bound for the `ResNet` rollout `Θ.trajectory (x t₀) N` against
any trajectory `x` when `Θ.step` is `L_net`-Lipschitz and has one-step error at most `ε_step`
along `{x (t₀ + m * Δ) | m < N}`. -/
theorem norm_resnet_trajectory_sub_exact_le {n : ℕ} (Θ : ResNet n) {L_net : NNReal}
    (hLip : LipschitzWith L_net Θ.step) (x : ℝ → EuclideanSpace ℝ (Fin n)) (t₀ Δ : ℝ)
    {ε_step : ℝ} {N : ℕ}
    (hstep : ∀ m < N,
      ‖Θ.step (x (t₀ + (m : ℝ) * Δ)) - x (t₀ + ((m + 1 : ℕ) : ℝ) * Δ)‖ ≤ ε_step) :
    ‖Θ.trajectory (x t₀) N - x (t₀ + (N : ℝ) * Δ)‖ ≤
      (∑ m ∈ Finset.range N, (L_net : ℝ) ^ m) * ε_step := by
  refine discrete_stability_sum_le (e := fun m ↦ ‖Θ.trajectory (x t₀) m - x (t₀ + (m : ℝ) * Δ)‖)
    L_net.coe_nonneg (by simp) fun m hm ↦ ?_
  rw [ResNet.trajectory_succ]
  exact (norm_sub_le_norm_sub_add_norm_sub (Θ.step (Θ.trajectory (x t₀) m))
    (Θ.step (x (t₀ + (m : ℝ) * Δ))) _).trans
    (add_le_add (lipschitzWith_iff_norm_sub_le.mp hLip _ _) (hstep m hm))

/-- Multi-step trajectory error bound for `Θ.trajectory x₀ N` along the exact solution `x` of a
`K`-Lipschitz autonomous ODE `x' = F(x)` when `Θ.step` approximates the `Δ`-lag flow within
`ε_step` at each visited state. -/
theorem norm_resnet_trajectory_sub_flow_le {n : ℕ} (Θ : ResNet n)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : NNReal}
    (hf : LipschitzWith K F) {t₀ Δ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsAutonomousIVPSolution F t₀ x₀ x)
    {ε_step : ℝ} {N : ℕ}
    (hstep : ∀ m < N,
      ‖Θ.step (Θ.trajectory x₀ m) -
          TauCeti.flowOfLipschitz F hf Δ (Θ.trajectory x₀ m)‖ ≤ ε_step) :
    ‖Θ.trajectory x₀ N - x (t₀ + (N : ℝ) * Δ)‖ ≤
      (∑ m ∈ Finset.range N, Real.exp ((K : ℝ) * |Δ|) ^ m) * ε_step := by
  let φ := TauCeti.flowOfLipschitz F hf
  have hx_flow : ∀ t : ℝ, x t = φ (t - t₀) x₀ := eq_shifted_flowOfLipschitz hf hx
  have hx0 : x t₀ = x₀ := (isAutonomousIVPSolution_iff.mp hx).1
  refine discrete_stability_sum_le (e := fun m ↦ ‖Θ.trajectory x₀ m - x (t₀ + (m : ℝ) * Δ)‖)
    (Real.exp_nonneg _) (by simp [hx0]) fun m hm ↦ ?_
  have hflow_succ : x (t₀ + ((m + 1 : ℕ) : ℝ) * Δ) = φ Δ (x (t₀ + (m : ℝ) * Δ)) := by
    rw [hx_flow, hx_flow, add_sub_cancel_left, add_sub_cancel_left, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm ((m : ℝ) * Δ) Δ, φ.map_add]
  rw [ResNet.trajectory_succ, hflow_succ]
  refine (norm_sub_le_norm_sub_add_norm_sub (Θ.step (Θ.trajectory x₀ m))
    (φ Δ (Θ.trajectory x₀ m)) (φ Δ (x (t₀ + (m : ℝ) * Δ)))).trans ?_
  have hφ_lip := lipschitzWith_iff_norm_sub_le.mp (TauCeti.lipschitzWith_flowOfLipschitz hf Δ)
    (Θ.trajectory x₀ m) (x (t₀ + (m : ℝ) * Δ))
  rw [Real.coe_toNNReal _ (Real.exp_nonneg _)] at hφ_lip
  linarith [hstep m hm]

end Papers.arxiv_2101_03583
