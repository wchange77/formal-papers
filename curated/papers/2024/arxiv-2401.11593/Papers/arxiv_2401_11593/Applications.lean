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

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Papers.arxiv_2401_11593.MainStability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Applications of Second-Order Parametric ODE Stability

Formalization of Section 4 of Z. Mazgouri and A. El Ayoubi, *On the stability of second order
parametric ordinary differential equations and applications* (`arXiv:2401.11593`):

1. **Second-order dynamical systems governed by cocoercive operators (Section 4.1)**:
   `existsUnique_cocoerciveSecondOrderSol`, `cocoerciveSecondOrder_lipschitz_stability`
   (`\label{thm-dyn-syst}`, `\eqref{estimate-sods}`), and
   `cocoerciveSecondOrder_lipschitz_stability_fixed_initial` (Remark 4.1(2)).
2. **Differential equation of an RLC circuit's current (Section 4.2)**:
   `rlcGreen` (`\eqref{ex3}`), `rlcODE_iff_integralEq` (`\eqref{ex1}`–`\eqref{ex2}`),
   `rlcCircuit_lipschitz_stability` (`\label{thm-stab-RLC}`, `\eqref{stab-RLC}`), and
   `seriesRLC_reduction` (Remark 4.2).
3. **Second-order linear control systems (Section 4.3)**:
   `linearControl_observability_lipschitz_stability` (`\label{appcont}`, `\eqref{z-lambda}`).

## Main declarations

* `Papers.arxiv_2401_11593.IsCocoerciveSecondOrderSol`
* `Papers.arxiv_2401_11593.existsUnique_cocoerciveSecondOrderSol`
* `Papers.arxiv_2401_11593.cocoerciveSecondOrder_lipschitz_stability`
* `Papers.arxiv_2401_11593.cocoerciveSecondOrder_lipschitz_stability_fixed_initial`
* `Papers.arxiv_2401_11593.rlcGreen`, `rlcGreen_def`, `rlcGreen_of_le`, `rlcGreen_of_gt`
* `Papers.arxiv_2401_11593.rlcODE_iff_integralEq`
* `Papers.arxiv_2401_11593.rlcCircuit_lipschitz_stability`
* `Papers.arxiv_2401_11593.seriesRLC_reduction`
* `Papers.arxiv_2401_11593.linearControl_observability_lipschitz_stability`

## Source correspondence

* `ME-Stability_of_ODE.tex` (`arXiv:2401.11593`, Section 4):
  - `\ref{init-syst}`, `\ref{coco-syst}`, `\eqref{estimate-sods}`
    (lines 357–416): `IsCocoerciveSecondOrderSol`, `existsUnique_cocoerciveSecondOrderSol`,
    `cocoerciveSecondOrder_lipschitz_stability`,
    `cocoerciveSecondOrder_lipschitz_stability_fixed_initial`.
  - `\eqref{ex1}`–`\eqref{ex3}`, `\eqref{pbb}`, `\eqref{stab-RLC}`,
    Remark 4.2 (lines 419–530): `rlcGreen`, `rlcODE_iff_integralEq`,
    `rlcCircuit_lipschitz_stability`, `seriesRLC_reduction`.
  - `\eqref{LCS}`, `\eqref{pert-lcs}`, `\eqref{z-lambda}`
    (lines 533–615): `linearControl_observability_lipschitz_stability`.

## Formalization Notes

* In Theorem 4.1 (`\label{thm-dyn-syst}`, lines 391–394) and Theorem 4.2 (`\label{thm-stab-RLC}`,
  lines 493–496), the repaired rate `M = L * (2 + T)` and time-integration factor
  `(2 / M) ((2 / M) (exp(M t / 2) - 1) - t)` from Theorem 3.1 replace `2 + L T` and
  `(2 / (2 + L T))² (exp((2 + L T) t / 2) - 1 - t)`.
* In Theorem 4.3 (`\label{appcont}`, line 587), the coefficient `c₃` was printed as
  `β + 4 ‖C‖ L' (1 - L') / (2 + L T)² * exp((2 + L T) T / 2)`, which becomes negative whenever
  `L' > 1` and contradicts `‖z - z_λ‖_∞` when `x₀_λ = x₀`, `ẋ₀_λ = ẋ₀`, and `D_λ ≠ D`.
  `linearControl_observability_lipschitz_stability` uses the exact positive coefficients derived
  from `‖x - x_λ‖_∞` and `‖ẋ - ẋ_λ‖_∞`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_11593

/-! ### Section 4.1: Second-order dynamical systems governed by cocoercive operators -/

section CocoerciveSystems

variable {Λ H : Type*} [NormedAddCommGroup Λ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strong solution `(x, v)` on `[0, T]` to the damped second-order dynamical system
`ẍ(t) + γ ẋ(t) + A(x(t)) = 0`, `x(0) = u₀`, `ẋ(0) = v₀` (`\ref{init-syst}` / `\ref{coco-syst}`). -/
def IsCocoerciveSecondOrderSol (A_op : H → H) (γ T : ℝ) (u₀ v₀ : H) (x v : ℝ → H) : Prop :=
  IsSecondOrderSol (fun _ u y ↦ -(A_op u + γ • y)) T u₀ v₀ x v

/-- Definitional unfolding of `IsCocoerciveSecondOrderSol`. -/
theorem isCocoerciveSecondOrderSol_def (A_op : H → H) (γ T : ℝ) (u₀ v₀ : H) (x v : ℝ → H) :
    IsCocoerciveSecondOrderSol A_op γ T u₀ v₀ x v =
      IsSecondOrderSol (fun _ u y ↦ -(A_op u + γ • y)) T u₀ v₀ x v :=
  rfl

/-- Characterization of `IsCocoerciveSecondOrderSol`. -/
@[simp, grind =]
theorem isCocoerciveSecondOrderSol_iff {A_op : H → H} {γ T : ℝ} {u₀ v₀ : H} {x v : ℝ → H} :
    IsCocoerciveSecondOrderSol A_op γ T u₀ v₀ x v ↔
      IsSecondOrderSol (fun _ u y ↦ -(A_op u + γ • y)) T u₀ v₀ x v :=
  Iff.rfl

private lemma norm_firstOrderLift_sub_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E → E} {t c₁ c₂ : ℝ}
    {u₁ u₂ : WithLp 2 (E × E)}
    (hf : ‖f t u₁.ofLp.1 u₁.ofLp.2 - f t u₂.ofLp.1 u₂.ofLp.2‖ ≤
      c₁ * ‖u₁.ofLp.1 - u₂.ofLp.1‖ + c₂ * ‖u₁.ofLp.2 - u₂.ofLp.2‖) :
    ‖firstOrderLift f t u₁ - firstOrderLift f t u₂‖ ≤
      Real.sqrt (1 + c₁ ^ 2 + c₂ ^ 2) * ‖u₁ - u₂‖ := by
  have hsq : ‖firstOrderLift f t u₁ - firstOrderLift f t u₂‖ ^ 2 ≤
      (Real.sqrt (1 + c₁ ^ 2 + c₂ ^ 2) * ‖u₁ - u₂‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity),
      WithLp.prod_norm_sq_eq_of_L2]
    have hfst : ‖(firstOrderLift f t u₁ - firstOrderLift f t u₂).fst‖ =
        ‖u₁.snd - u₂.snd‖ := rfl
    have hsnd : ‖(firstOrderLift f t u₁ - firstOrderLift f t u₂).snd‖ =
        ‖f t u₁.ofLp.1 u₁.ofLp.2 - f t u₂.ofLp.1 u₂.ofLp.2‖ := rfl
    rw [hfst, hsnd]
    have h2 : ‖f t u₁.ofLp.1 u₁.ofLp.2 - f t u₂.ofLp.1 u₂.ofLp.2‖ ^ 2 ≤
        (c₁ ^ 2 + c₂ ^ 2) * (‖u₁.fst - u₂.fst‖ ^ 2 + ‖u₁.snd - u₂.snd‖ ^ 2) := by
      have hcs : (c₁ * ‖u₁.ofLp.1 - u₂.ofLp.1‖ + c₂ * ‖u₁.ofLp.2 - u₂.ofLp.2‖) ^ 2 ≤
          (c₁ ^ 2 + c₂ ^ 2) * (‖u₁.fst - u₂.fst‖ ^ 2 + ‖u₁.snd - u₂.snd‖ ^ 2) := by
        change (c₁ * ‖u₁.fst - u₂.fst‖ + c₂ * ‖u₁.snd - u₂.snd‖) ^ 2 ≤ _
        nlinarith [sq_nonneg (c₁ * ‖u₁.snd - u₂.snd‖ - c₂ * ‖u₁.fst - u₂.fst‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hf 2).trans hcs
    change ‖u₁.snd - u₂.snd‖ ^ 2 + ‖f t u₁.ofLp.1 u₁.ofLp.2 - f t u₂.ofLp.1 u₂.ofLp.2‖ ^ 2 ≤
      (1 + c₁ ^ 2 + c₂ ^ 2) * (‖u₁.fst - u₂.fst‖ ^ 2 + ‖u₁.snd - u₂.snd‖ ^ 2)
    nlinarith [sq_nonneg ‖u₁.fst - u₂.fst‖, sq_nonneg ‖u₁.snd - u₂.snd‖]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

private lemma caratheodoryLipschitzOn_cocoerciveLift {A_op : H → H} {γ T α : ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hα : 0 < α) (hA : IsCocoercive α A_op) :
    ODE.IsCaratheodoryLipschitzOn
      (firstOrderLift (fun _ u y ↦ -(A_op u + γ • y))) 0 T
      (fun _ ↦ Real.sqrt (1 + α⁻¹ ^ 2 + γ ^ 2)) := by
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _,
    fun _ ↦ continuous_const.aestronglyMeasurable,
    continuous_const.integrableOn_Icc, Eventually.of_forall fun _ u₁ u₂ ↦ ?_⟩
  refine norm_firstOrderLift_sub_le ?_
  have heq : -(A_op u₁.ofLp.1 + γ • u₁.ofLp.2) - -(A_op u₂.ofLp.1 + γ • u₂.ofLp.2) =
      -(A_op u₁.ofLp.1 - A_op u₂.ofLp.1) - γ • (u₁.ofLp.2 - u₂.ofLp.2) := by
    rw [smul_sub]; abel
  rw [heq]
  calc ‖-(A_op u₁.ofLp.1 - A_op u₂.ofLp.1) - γ • (u₁.ofLp.2 - u₂.ofLp.2)‖
    _ ≤ ‖-(A_op u₁.ofLp.1 - A_op u₂.ofLp.1)‖ + ‖γ • (u₁.ofLp.2 - u₂.ofLp.2)‖ :=
        norm_sub_le _ _
    _ = ‖A_op u₁.ofLp.1 - A_op u₂.ofLp.1‖ + γ * ‖u₁.ofLp.2 - u₂.ofLp.2‖ := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ]
    _ ≤ α⁻¹ * ‖u₁.ofLp.1 - u₂.ofLp.1‖ + γ * ‖u₁.ofLp.2 - u₂.ofLp.2‖ :=
        add_le_add (hA.norm_sub_le hα u₁.ofLp.1 u₂.ofLp.1) le_rfl

/-- **Existence and uniqueness of strong solutions for cocoercive second-order dynamical systems**
(Theorem 4.1, first assertion, `ME-Stability_of_ODE.tex` line 388). -/
theorem existsUnique_cocoerciveSecondOrderSol [CompleteSpace H] {A_op : H → H} {γ T α : ℝ}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hα : 0 < α) (hA : IsCocoercive α A_op) (u₀ v₀ : H) :
    ∃ x v : ℝ → H, IsCocoerciveSecondOrderSol A_op γ T u₀ v₀ x v ∧
      ∀ x' v' : ℝ → H, IsCocoerciveSecondOrderSol A_op γ T u₀ v₀ x' v' →
        EqOn x' x (Icc 0 T) ∧ EqOn v' v (Icc 0 T) :=
  existsUnique_secondOrderCauchy_of_caratheodoryLipschitz
    (caratheodoryLipschitzOn_cocoerciveLift hT hγ hα hA) u₀ v₀

/-- **Theorem 4.1 (`\label{thm-dyn-syst}`, `\eqref{estimate-sods}` in `ME-Stability_of_ODE.tex`,
lines 387–404): Quantitative Lipschitz stability for second-order dynamical systems governed by
cocoercive operators**.
Under `(C₁)` (`A_λ` is `α_λ`-cocoercive with `α_λ⁻¹ < γ`) and `(C₂)` (`A_λ` is `L'`-Lipschitz
in `λ`), with `M = γ * (2 + T)`, the unique strong solutions `(x_λ, v_λ)` and `(x, v)` satisfy
`‖x_λ(t) - x(t)‖ ≤ (1 + γ (2 / M) ((2 / M) (exp(M t / 2) - 1) - t)) ‖u₀_λ - u₀‖ +`
`(2 / M) (exp(M t / 2) - 1) ‖v₀_λ - v₀‖ + L' (2 / M) ((2 / M) (exp(M t / 2) - 1) - t) ‖λ - λ̄‖`
for all `t ∈ [0, T]`. -/
theorem cocoerciveSecondOrder_lipschitz_stability [CompleteSpace H]
    {A : Λ → H → H} {V : Set Λ} {T γ L' : ℝ}
    {u₀ v₀ u₀_lam v₀_lam : H} {lamBar lam : Λ}
    (hT : 0 < T) (hγ : 0 < γ) (hL' : 0 < L')
    (hC1 : ∀ l ∈ V, ∃ α > 0, IsCocoercive α (A l) ∧ α⁻¹ < γ)
    (hC2 : ∀ l ∈ V, ∀ l' ∈ V, ∀ u : H, ‖A l u - A l' u‖ ≤ L' * ‖l - l'‖)
    (hlamBar : lamBar ∈ V) (hlam : lam ∈ V)
    {x v x_lam v_lam : ℝ → H}
    (hsol : IsCocoerciveSecondOrderSol (A lamBar) γ T u₀ v₀ x v)
    (hsol_lam : IsCocoerciveSecondOrderSol (A lam) γ T u₀_lam v₀_lam x_lam v_lam) :
    let M := γ * (2 + T)
    ∀ t ∈ Icc 0 T, ‖x_lam t - x t‖ ≤
      (1 + γ * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t)) * ‖u₀_lam - u₀‖ +
        (2 / M) * (Real.exp (M * t / 2) - 1) * ‖v₀_lam - v₀‖ +
        L' * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t) * ‖lam - lamBar‖ := by
  intro M t ht
  obtain ⟨Mx1, hMx1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsol.1.continuousOn'.sub continuousOn_const).norm
  obtain ⟨Mx2, hMx2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsol_lam.1.continuousOn'.sub continuousOn_const).norm
  obtain ⟨Mv1, hMv1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsol.2.1.continuousOn'.sub continuousOn_const).norm
  obtain ⟨Mv2, hMv2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsol_lam.2.1.continuousOn'.sub continuousOn_const).norm
  rw [min_eq_left hT.le, max_eq_right hT.le] at hMx1 hMx2 hMv1 hMv2
  simp only [Pi.sub_apply, norm_norm] at hMx1 hMx2 hMv1 hMv2
  let r : ℝ := max (max Mx1 Mx2) (max Mv1 Mv2) + 1
  have hr_pos : 0 < r := by
    have h0 : 0 ≤ Mx1 := (norm_nonneg _).trans (hMx1 0 (left_mem_Icc.mpr hT.le))
    have hle : Mx1 ≤ max (max Mx1 Mx2) (max Mv1 Mv2) :=
      (le_max_left Mx1 Mx2).trans (le_max_left _ _)
    dsimp only [r]; linarith
  have hx_ball : ∀ s ∈ Icc 0 T, x s ∈ Metric.ball u₀ r ∧ v s ∈ Metric.ball v₀ r := by
    intro s hs
    simp only [Metric.mem_ball, dist_eq_norm]
    have h1 : Mx1 ≤ max (max Mx1 Mx2) (max Mv1 Mv2) :=
      (le_max_left Mx1 Mx2).trans (le_max_left _ _)
    have h2 : Mv1 ≤ max (max Mx1 Mx2) (max Mv1 Mv2) :=
      (le_max_left Mv1 Mv2).trans (le_max_right _ _)
    refine ⟨(hMx1 s hs).trans_lt ?_, (hMv1 s hs).trans_lt ?_⟩
    · dsimp only [r]; linarith
    · dsimp only [r]; linarith
  have hxl_ball : ∀ s ∈ Icc 0 T, x_lam s ∈ Metric.ball u₀ r ∧ v_lam s ∈ Metric.ball v₀ r := by
    intro s hs
    simp only [Metric.mem_ball, dist_eq_norm]
    have h1 : Mx2 ≤ max (max Mx1 Mx2) (max Mv1 Mv2) :=
      (le_max_right Mx1 Mx2).trans (le_max_left _ _)
    have h2 : Mv2 ≤ max (max Mx1 Mx2) (max Mv1 Mv2) :=
      (le_max_right Mv1 Mv2).trans (le_max_right _ _)
    refine ⟨(hMx2 s hs).trans_lt ?_, (hMv2 s hs).trans_lt ?_⟩
    · dsimp only [r]; linarith
    · dsimp only [r]; linarith
  let f : Λ → ℝ → H → H → H := fun l _ u y ↦ -(A l u + γ • y)
  have hreg : IsParametricSecondOrderRegular f V T u₀ v₀ r γ L' := by
    refine ⟨fun l hl ↦ ?_, fun l hl s _ u _ u' _ y _ y' _ ↦ ?_,
      fun l hl l' hl' s _ u _ y _ ↦ ?_⟩
    · obtain ⟨α, hα_pos, hA_coc, _⟩ := hC1 l hl
      have hA_cont : Continuous (A l) := (hA_coc.lipschitzWith hα_pos).continuous
      exact ((hA_cont.comp (continuous_fst.comp continuous_snd)).add
        (continuous_const.smul (continuous_snd.comp continuous_snd))).neg.continuousOn
    · obtain ⟨α, hα_pos, hA_coc, hα_lt⟩ := hC1 l hl
      dsimp only [f]
      have heq : -(A l u + γ • y) - -(A l u' + γ • y') =
          -(A l u - A l u') - γ • (y - y') := by
        rw [smul_sub]; abel
      rw [heq]
      calc ‖-(A l u - A l u') - γ • (y - y')‖
        _ ≤ ‖-(A l u - A l u')‖ + ‖γ • (y - y')‖ := norm_sub_le _ _
        _ = ‖A l u - A l u'‖ + γ * ‖y - y'‖ := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ.le]
        _ ≤ α⁻¹ * ‖u - u'‖ + γ * ‖y - y'‖ :=
            add_le_add (hA_coc.norm_sub_le hα_pos u u') le_rfl
        _ ≤ γ * ‖u - u'‖ + γ * ‖y - y'‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hα_lt.le (norm_nonneg _)) le_rfl
        _ = γ * (‖u - u'‖ + ‖y - y'‖) := by ring
    · dsimp only [f]
      have heq : -(A l u + γ • y) - -(A l' u + γ • y) = -(A l u - A l' u) := by abel
      rw [heq, norm_neg]
      exact hC2 l hl l' hl' u
  exact secondOrder_parametric_lipschitz_stability hT hγ hL' hreg hlamBar hlam
    hsol hsol_lam hx_ball hxl_ball t ht

/-- **Remark 4.1(2) (`ME-Stability_of_ODE.tex`, lines 409–413)**:
Specialization of Theorem 4.1 when the initial conditions are unperturbed
(`u₀_λ = u₀`, `v₀_λ = v₀`). -/
theorem cocoerciveSecondOrder_lipschitz_stability_fixed_initial [CompleteSpace H]
    {A : Λ → H → H} {V : Set Λ} {T γ L' : ℝ}
    {u₀ v₀ : H} {lamBar lam : Λ}
    (hT : 0 < T) (hγ : 0 < γ) (hL' : 0 < L')
    (hC1 : ∀ l ∈ V, ∃ α > 0, IsCocoercive α (A l) ∧ α⁻¹ < γ)
    (hC2 : ∀ l ∈ V, ∀ l' ∈ V, ∀ u : H, ‖A l u - A l' u‖ ≤ L' * ‖l - l'‖)
    (hlamBar : lamBar ∈ V) (hlam : lam ∈ V)
    {x v x_lam v_lam : ℝ → H}
    (hsol : IsCocoerciveSecondOrderSol (A lamBar) γ T u₀ v₀ x v)
    (hsol_lam : IsCocoerciveSecondOrderSol (A lam) γ T u₀ v₀ x_lam v_lam) :
    let M := γ * (2 + T)
    ∀ t ∈ Icc 0 T, ‖x_lam t - x t‖ ≤
      L' * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t) * ‖lam - lamBar‖ := by
  intro M t ht
  have h := cocoerciveSecondOrder_lipschitz_stability hT hγ hL' hC1 hC2 hlamBar hlam
    hsol hsol_lam t ht
  simpa only [sub_self, norm_zero, mul_zero, add_zero, zero_add] using h

end CocoerciveSystems

/-! ### Section 4.2: Differential equation of RLC circuit's current -/

section RLCCircuit

/-- The Green's function `G(t, s)` (`\eqref{ex3}`, `ME-Stability_of_ODE.tex`, lines 450–454)
for the damped second-order RLC operator `d²x/dt² + τ dx/dt` with `x(0) = ẋ(0) = 0`. -/
noncomputable def rlcGreen (τ t s : ℝ) : ℝ :=
  if s ≤ t then (1 / τ) * (1 - Real.exp (τ * (s - t))) else 0

/-- Definitional unfolding of `rlcGreen`. -/
theorem rlcGreen_def (τ t s : ℝ) :
    rlcGreen τ t s = if s ≤ t then (1 / τ) * (1 - Real.exp (τ * (s - t))) else 0 :=
  rfl

/-- Evaluation of `rlcGreen` for `s ≤ t`. -/
@[simp, grind =]
theorem rlcGreen_of_le {τ t s : ℝ} (hst : s ≤ t) :
    rlcGreen τ t s = (1 / τ) * (1 - Real.exp (τ * (s - t))) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hst h

/-- Evaluation of `rlcGreen` for `t < s`. -/
@[simp, grind =]
theorem rlcGreen_of_gt {τ t s : ℝ} (hts : t < s) :
    rlcGreen τ t s = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hts)

/-- **Green's function integral equivalence (`\eqref{ex1}`–`\eqref{ex2}`, lines 424–447)**:
For `τ ≠ 0` and continuous `g : ℝ → ℝ → ℝ`, a curve `x : ℝ → ℝ` is a strong solution on `[0, 1]`
of `ẍ(t) + τ ẋ(t) = g(t, x(t))`, `x(0) = ẋ(0) = 0` iff `x` satisfies the Volterra–Fredholm
integral equation `x(t) = ∫ s in 0..1, rlcGreen τ t s * g s (x s)` for all `t ∈ [0, 1]`. -/
theorem rlcODE_iff_integralEq {τ : ℝ} (hτ : τ ≠ 0) {g : ℝ → ℝ → ℝ}
    (hg : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2)) {x : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 1)) :
    (∃ v : ℝ → ℝ, IsSecondOrderSol (fun t u y ↦ g t u - τ * y) 1 0 0 x v) ↔
      ∀ t ∈ Icc 0 1, x t = ∫ s in 0..1, rlcGreen τ t s * g s (x s) := by
  have hgx_cont : ContinuousOn (fun s ↦ g s (x s)) (Icc 0 1) :=
    hg.comp_continuousOn (continuousOn_id.prodMk hx)
  have hint_eq : ∀ t ∈ Icc 0 1,
      (∫ s in 0..1, rlcGreen τ t s * g s (x s)) =
        ∫ s in 0..t, (1 / τ) * (1 - Real.exp (τ * (s - t))) * g s (x s) := by
    intro t ht
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]
        refine ContinuousOn.congr ?_ fun s hs ↦ by rw [rlcGreen_of_le hs.2]
        exact (continuousOn_const.mul (continuousOn_const.sub
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (continuousOn_id.sub continuousOn_const))))).mul
          (hgx_cont.mono (Icc_subset_Icc_right ht.2)))))
      ((ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.2]
        refine ContinuousOn.congr
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc t 1)) fun s hs ↦ ?_
        by_cases hst : s = t
        · subst hst; simp [rlcGreen_of_le]
        · rw [rlcGreen_of_gt (lt_of_le_of_ne hs.1 (Ne.symm hst)), zero_mul])))]
    have hzero_tail : (∫ s in t..1, rlcGreen τ t s * g s (x s)) = 0 := by
      rw [← intervalIntegral.integral_zero (a := t) (b := 1)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le ht.2] at hs
      rw [rlcGreen_of_gt hs.1, zero_mul]
    rw [hzero_tail, add_zero]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [rlcGreen_of_le hs.2]
  constructor
  · rintro ⟨v, hv_sol⟩ t ht
    rw [hint_eq t ht]
    have hv_cont0 : ContinuousOn v (Icc 0 1) :=
      uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hv_sol.2.1.continuousOn'
    have hv_int : ∀ r ∈ Icc 0 1, v r = ∫ s in 0..r, (g s (x s) - τ * v s) := by
      have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one ((hgx_cont.sub (continuousOn_const.mul hv_cont0)).integrableOn_Icc)).mp
        ⟨hv_sol.2.1, hv_sol.2.2.2.2.2⟩
      dsimp only [Pi.sub_apply, Pi.mul_apply] at h
      intro r hr
      simpa only [hv_sol.2.2.2.1, zero_add] using h r hr
    have hx_int : ∀ r ∈ Icc 0 1, x r = ∫ s in 0..r, v s := by
      have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        zero_le_one hv_cont0.integrableOn_Icc).mp
        ⟨hv_sol.1, hv_sol.2.2.2.2.1⟩
      intro r hr
      simpa only [hv_sol.2.2.1, zero_add] using h r hr
    have hv_deriv_Ioo : ∀ s ∈ Ioo 0 1, HasDerivAt v (g s (x s) - τ * v s) s := by
      intro s hs
      have hcont_rhs : ContinuousOn (fun r ↦ g r (x r) - τ * v r) (Icc 0 1) :=
        hgx_cont.sub (continuousOn_const.mul hv_cont0)
      have hder := intervalIntegral.integral_hasDerivAt_right
        ((hcont_rhs.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one)
          (Ioo_subset_Icc_self hs))).intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hcont_rhs.mono Ioo_subset_Icc_self) s hs)
        ((hcont_rhs.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hs.1 hs.2))
      refine hder.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact hv_int r (Ioo_subset_Icc_self hr)
    have hv_formula : ∀ r ∈ Icc 0 1, v r = ∫ s in 0..r, Real.exp (τ * (s - r)) * g s (x s) := by
      intro r hr
      let E_v : ℝ → ℝ := fun s ↦ Real.exp (τ * s) * v s
      let E_g : ℝ → ℝ := fun s ↦ ∫ u in 0..s, Real.exp (τ * u) * g u (x u)
      have hEv_cont : ContinuousOn E_v (Icc 0 r) :=
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
          (hv_cont0.mono (Icc_subset_Icc_right hr.2))
      have hEg_integrand : ContinuousOn (fun u ↦ Real.exp (τ * u) * g u (x u)) (Icc 0 1) :=
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul continuousOn_id)).mul hgx_cont
      have hEg_cont : ContinuousOn E_g (Icc 0 r) := by
        have hprim : ContinuousOn E_g (uIcc 0 1) :=
          intervalIntegral.continuousOn_primitive_interval
            (by rw [uIcc_of_le zero_le_one]; exact hEg_integrand.integrableOn_Icc)
        rw [uIcc_of_le zero_le_one] at hprim
        exact ContinuousOn.mono hprim (Icc_subset_Icc_right hr.2)
      have hdiff_eq : ∀ s ∈ Icc 0 r, E_v s = E_g s := by
        intro s hs
        have hsub : Icc 0 s ⊆ Icc 0 r := Icc_subset_Icc_right hs.2
        have hder_zero : ∀ q ∈ Ioo 0 s, HasDerivAt (fun u ↦ E_v u - E_g u) 0 q := by
          intro q hq
          have hq_oo : q ∈ Ioo 0 1 := ⟨hq.1, (hq.2.trans_le hs.2).trans_le hr.2⟩
          have hd1 : HasDerivAt E_v (Real.exp (τ * q) * g q (x q)) q := by
            have hdexp : HasDerivAt (fun u ↦ Real.exp (τ * u)) (τ * Real.exp (τ * q)) q := by
              have h := ((hasDerivAt_id q).const_mul τ).exp
              simpa [mul_comm] using h
            exact (hdexp.mul (hv_deriv_Ioo q hq_oo)).congr_deriv (by ring)
          have hd2 : HasDerivAt E_g (Real.exp (τ * q) * g q (x q)) q :=
            intervalIntegral.integral_hasDerivAt_right
              ((hEg_integrand.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one)
                (Ioo_subset_Icc_self hq_oo))).intervalIntegrable)
              (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
                (hEg_integrand.mono Ioo_subset_Icc_self) q hq_oo)
              ((hEg_integrand.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hq_oo.1 hq_oo.2))
          exact (hd1.sub hd2).congr_deriv (sub_self _)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          ((ContinuousOn.mono hEv_cont hsub).sub (ContinuousOn.mono hEg_cont hsub))
          hder_zero intervalIntegrable_const
        rw [intervalIntegral.integral_zero] at hftc
        have h0 : (E_v - E_g) 0 = 0 := by simp [E_v, E_g, hv_sol.2.2.2.1]
        rw [Pi.sub_apply, h0, sub_zero] at hftc
        exact sub_eq_zero.mp hftc.symm
      have hEv_r := hdiff_eq r (right_mem_Icc.mpr hr.1)
      have hmul : Real.exp (-τ * r) * (Real.exp (τ * r) * v r) =
          Real.exp (-τ * r) * ∫ u in 0..r, Real.exp (τ * u) * g u (x u) :=
        congrArg (fun z ↦ Real.exp (-τ * r) * z) hEv_r
      rw [← mul_assoc, ← Real.exp_add, show -τ * r + τ * r = 0 by ring, Real.exp_zero, one_mul,
        ← intervalIntegral.integral_const_mul] at hmul
      rw [hmul]
      refine intervalIntegral.integral_congr (a := (0 : ℝ)) (b := r) fun s _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    let G_int : ℝ → ℝ := fun r ↦ ∫ s in 0..r, (1 / τ) * (1 - Real.exp (τ * (s - r))) * g s (x s)
    have hG_deriv : ∀ r ∈ Ioo 0 1, HasDerivAt G_int (v r) r := by
      intro r hr
      have hG_eq : ∀ q ∈ Icc 0 1, G_int q =
          (1 / τ) * (∫ s in 0..q, g s (x s)) -
            (1 / τ) * Real.exp (-τ * q) * (∫ s in 0..q, Real.exp (τ * s) * g s (x s)) := by
        intro q hq
        dsimp only [G_int]
        have hi1 : IntervalIntegrable (fun s ↦ (1 / τ) * g s (x s)) volume 0 q :=
          ((continuousOn_const.mul
            (hgx_cont.mono (Icc_subset_Icc_right hq.2))).intervalIntegrable_of_Icc hq.1)
        have hi2 : IntervalIntegrable (fun s ↦ (1 / τ) * Real.exp (τ * (s - q)) * g s (x s))
            volume 0 q :=
          (((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))).mul
            (hgx_cont.mono (Icc_subset_Icc_right hq.2))).intervalIntegrable_of_Icc hq.1)
        have hrew : (fun s ↦ (1 / τ) * (1 - Real.exp (τ * (s - q))) * g s (x s)) =
            fun s ↦ (1 / τ) * g s (x s) - (1 / τ) * Real.exp (τ * (s - q)) * g s (x s) := by
          funext s; ring
        rw [hrew, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hexp_s : Real.exp (τ * (s - q)) = Real.exp (-τ * q) * Real.exp (τ * s) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_s]; ring
      have hd1 : HasDerivAt (fun q ↦ ∫ s in 0..q, g s (x s)) (g r (x r)) r :=
        intervalIntegral.integral_hasDerivAt_right
          ((hgx_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one)
            (Ioo_subset_Icc_self hr))).intervalIntegrable)
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hgx_cont.mono Ioo_subset_Icc_self) r hr)
          ((hgx_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2))
      have hEg_cont_1 : ContinuousOn (fun s ↦ Real.exp (τ * s) * g s (x s)) (Icc 0 1) :=
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul continuousOn_id)).mul hgx_cont
      have hd2 : HasDerivAt (fun q ↦ ∫ s in 0..q, Real.exp (τ * s) * g s (x s))
          (Real.exp (τ * r) * g r (x r)) r :=
        intervalIntegral.integral_hasDerivAt_right
          ((hEg_cont_1.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one)
            (Ioo_subset_Icc_self hr))).intervalIntegrable)
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hEg_cont_1.mono Ioo_subset_Icc_self) r hr)
          ((hEg_cont_1.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr.1 hr.2))
      have hd_exp : HasDerivAt (fun q ↦ (1 / τ) * Real.exp (-τ * q))
          (-Real.exp (-τ * r)) r := by
        have h := ((hasDerivAt_id r).const_mul (-τ)).exp.const_mul (1 / τ)
        refine h.congr_deriv ?_
        simp only [id_eq]
        field_simp [hτ]
      have hd_comb := (hd1.const_mul (1 / τ)).sub (hd_exp.mul hd2)
      have hd_simp : HasDerivAt (fun q ↦ (1 / τ) * (∫ s in 0..q, g s (x s)) -
          (1 / τ) * Real.exp (-τ * q) * (∫ s in 0..q, Real.exp (τ * s) * g s (x s))) (v r) r := by
        refine hd_comb.congr_deriv ?_
        rw [hv_formula r (Ioo_subset_Icc_self hr)]
        have hcancel : (1 / τ) * g r (x r) -
            (-Real.exp (-τ * r) * (∫ s in 0..r, Real.exp (τ * s) * g s (x s)) +
              (1 / τ) * Real.exp (-τ * r) * (Real.exp (τ * r) * g r (x r))) =
            Real.exp (-τ * r) * (∫ s in 0..r, Real.exp (τ * s) * g s (x s)) := by
          have hexp0 : Real.exp (-τ * r) * Real.exp (τ * r) = 1 := by
            rw [← Real.exp_add, show -τ * r + τ * r = 0 by ring, Real.exp_zero]
          calc (1 / τ) * g r (x r) -
                (-Real.exp (-τ * r) * (∫ s in 0..r, Real.exp (τ * s) * g s (x s)) +
                  (1 / τ) * Real.exp (-τ * r) * (Real.exp (τ * r) * g r (x r)))
            _ = Real.exp (-τ * r) * (∫ s in 0..r, Real.exp (τ * s) * g s (x s)) +
                  ((1 / τ) * g r (x r) -
                    (1 / τ) * (Real.exp (-τ * r) * Real.exp (τ * r)) * g r (x r)) := by ring
            _ = Real.exp (-τ * r) * (∫ s in 0..r, Real.exp (τ * s) * g s (x s)) := by
                rw [hexp0]; ring
        rw [hcancel, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      refine hd_simp.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with q hq
      exact hG_eq q (Ioo_subset_Icc_self hq)
    have hG_cont : ContinuousOn G_int (Icc 0 1) := by
      have hG_eq : EqOn G_int (fun q ↦ (1 / τ) * (∫ s in 0..q, g s (x s)) -
          (1 / τ) * Real.exp (-τ * q) * (∫ s in 0..q, Real.exp (τ * s) * g s (x s))) (Icc 0 1) := by
        intro q hq
        dsimp only [G_int]
        have hi1 : IntervalIntegrable (fun s ↦ (1 / τ) * g s (x s)) volume 0 q :=
          ((continuousOn_const.mul
            (hgx_cont.mono (Icc_subset_Icc_right hq.2))).intervalIntegrable_of_Icc hq.1)
        have hi2 : IntervalIntegrable (fun s ↦ (1 / τ) * Real.exp (τ * (s - q)) * g s (x s))
            volume 0 q :=
          (((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))).mul
            (hgx_cont.mono (Icc_subset_Icc_right hq.2))).intervalIntegrable_of_Icc hq.1)
        have hrew : (fun s ↦ (1 / τ) * (1 - Real.exp (τ * (s - q))) * g s (x s)) =
            fun s ↦ (1 / τ) * g s (x s) - (1 / τ) * Real.exp (τ * (s - q)) * g s (x s) := by
          funext s; ring
        rw [hrew, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hexp_s : Real.exp (τ * (s - q)) = Real.exp (-τ * q) * Real.exp (τ * s) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_s]; ring
      have hEg_cont_1 : ContinuousOn (fun s ↦ Real.exp (τ * s) * g s (x s)) (Icc 0 1) :=
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul continuousOn_id)).mul hgx_cont
      refine ContinuousOn.congr ?_ hG_eq
      exact (continuousOn_const.mul (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
        intervalIntegral.continuousOn_primitive_interval
          (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hgx_cont.integrableOn_Icc))).sub
        ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul continuousOn_id))).mul
          (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ intervalIntegral.continuousOn_primitive_interval
            (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hEg_cont_1.integrableOn_Icc)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hG_cont.mono (Icc_subset_Icc_right ht.2))
      (fun r hr ↦ hG_deriv r ⟨hr.1, hr.2.trans_le ht.2⟩)
      ((hv_cont0.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hG0 : G_int 0 = 0 := by simp [G_int]
    rw [hG0, sub_zero] at hftc
    exact (hx_int t ht).trans hftc
  · intro hint
    let v : ℝ → ℝ := fun t ↦ ∫ s in 0..t, Real.exp (τ * (s - t)) * g s (x s)
    refine ⟨v, ?_⟩
    have hEg_cont : ContinuousOn (fun s ↦ Real.exp (τ * s) * g s (x s)) (Icc 0 1) :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul hgx_cont
    have hv_eq : ∀ t ∈ Icc 0 1, v t =
        Real.exp (-τ * t) * ∫ s in 0..t, Real.exp (τ * s) * g s (x s) := by
      intro t _
      dsimp only [v]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hv_deriv : ∀ t ∈ Ioo 0 1, HasDerivAt v (g t (x t) - τ * v t) t := by
      intro t ht
      have hd_exp : HasDerivAt (fun q ↦ Real.exp (-τ * q)) (-τ * Real.exp (-τ * t)) t := by
        have h := ((hasDerivAt_id t).const_mul (-τ)).exp
        simpa [mul_comm] using h
      have hd_int : HasDerivAt (fun q ↦ ∫ s in 0..q, Real.exp (τ * s) * g s (x s))
          (Real.exp (τ * t) * g t (x t)) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((hEg_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one)
            (Ioo_subset_Icc_self ht))).intervalIntegrable)
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hEg_cont.mono Ioo_subset_Icc_self) t ht)
          ((hEg_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds ht.1 ht.2))
      refine ((hd_exp.mul hd_int).congr_deriv ?_).congr_of_eventuallyEq ?_
      · rw [hv_eq t (Ioo_subset_Icc_self ht)]
        have hexp0 : Real.exp (-τ * t) * Real.exp (τ * t) = 1 := by
          rw [← Real.exp_add, show -τ * t + τ * t = 0 by ring, Real.exp_zero]
        calc -τ * Real.exp (-τ * t) * (∫ s in 0..t, Real.exp (τ * s) * g s (x s)) +
              Real.exp (-τ * t) * (Real.exp (τ * t) * g t (x t))
          _ = (Real.exp (-τ * t) * Real.exp (τ * t)) * g t (x t) -
                τ * (Real.exp (-τ * t) * ∫ s in 0..t, Real.exp (τ * s) * g s (x s)) := by ring
          _ = g t (x t) - τ * (Real.exp (-τ * t) * ∫ s in 0..t, Real.exp (τ * s) * g s (x s)) := by
              rw [hexp0, one_mul]
      · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with q hq
        exact hv_eq q (Ioo_subset_Icc_self hq)
    have hv_cont : ContinuousOn v (Icc 0 1) := by
      refine ContinuousOn.congr ?_ hv_eq
      exact (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id)).mul
        (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ intervalIntegral.continuousOn_primitive_interval
          (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hEg_cont.integrableOn_Icc))
    have hv_ac : AbsolutelyContinuousOnInterval v 0 1 := by
      have hvrhs_cont : ContinuousOn (fun s ↦ g s (x s) - τ * v s) (Icc 0 1) :=
        hgx_cont.sub (continuousOn_const.mul hv_cont)
      refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := v) zero_le_one hvrhs_cont.integrableOn_Icc).mpr fun t ht ↦ ?_).1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hv_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs ↦ hv_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
        ((hvrhs_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      linarith
    have hx_eq_int : ∀ t ∈ Icc 0 1, x t = ∫ r in 0..t, v r := by
      intro t ht
      have hxt_lhs : x t = ∫ s in 0..t, (1 / τ) * (1 - Real.exp (τ * (s - t))) * g s (x s) :=
        (hint t ht).trans (hint_eq t ht)
      rw [hxt_lhs]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hx.mono (Icc_subset_Icc_right ht.2)) ?_
        ((hv_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      · have hx0 : x 0 = 0 := by
          simpa [hint_eq 0 (left_mem_Icc.mpr zero_le_one)] using
            hint 0 (left_mem_Icc.mpr zero_le_one)
        rw [hx0, sub_zero] at hftc
        exact hxt_lhs.symm.trans hftc.symm
      · intro r hr
        have hr_oo : r ∈ Ioo 0 1 := ⟨hr.1, hr.2.trans_le ht.2⟩
        have hd1 : HasDerivAt (fun q ↦ ∫ s in 0..q, g s (x s)) (g r (x r)) r :=
          intervalIntegral.integral_hasDerivAt_right
            ((hgx_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one)
              (Ioo_subset_Icc_self hr_oo))).intervalIntegrable)
            (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
              (hgx_cont.mono Ioo_subset_Icc_self) r hr_oo)
            ((hgx_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr_oo.1 hr_oo.2))
        have hd2 : HasDerivAt (fun q ↦ ∫ s in 0..q, Real.exp (τ * s) * g s (x s))
            (Real.exp (τ * r) * g r (x r)) r :=
          intervalIntegral.integral_hasDerivAt_right
            ((hEg_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one)
              (Ioo_subset_Icc_self hr_oo))).intervalIntegrable)
            (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
              (hEg_cont.mono Ioo_subset_Icc_self) r hr_oo)
            ((hEg_cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hr_oo.1 hr_oo.2))
        have hd_exp : HasDerivAt (fun q ↦ (1 / τ) * Real.exp (-τ * q))
            (-Real.exp (-τ * r)) r := by
          have h := ((hasDerivAt_id r).const_mul (-τ)).exp.const_mul (1 / τ)
          refine h.congr_deriv ?_
          simp only [id_eq]
          field_simp [hτ]
        refine (((hd1.const_mul (1 / τ)).sub (hd_exp.mul hd2)).congr_deriv ?_).congr_of_eventuallyEq
          ?_
        · rw [hv_eq r (Ioo_subset_Icc_self hr_oo)]
          have hexp0 : Real.exp (-τ * r) * Real.exp (τ * r) = 1 := by
            rw [← Real.exp_add, show -τ * r + τ * r = 0 by ring, Real.exp_zero]
          calc (1 / τ) * g r (x r) -
                (-Real.exp (-τ * r) * (∫ s in 0..r, Real.exp (τ * s) * g s (x s)) +
                  (1 / τ) * Real.exp (-τ * r) * (Real.exp (τ * r) * g r (x r)))
            _ = Real.exp (-τ * r) * (∫ s in 0..r, Real.exp (τ * s) * g s (x s)) +
                  ((1 / τ) * g r (x r) -
                    (1 / τ) * (Real.exp (-τ * r) * Real.exp (τ * r)) * g r (x r)) := by ring
            _ = Real.exp (-τ * r) * (∫ s in 0..r, Real.exp (τ * s) * g s (x s)) := by
                rw [hexp0]; ring
        · filter_upwards [Ioo_mem_nhds hr_oo.1 hr_oo.2] with q hq
          rw [hint q (Ioo_subset_Icc_self hq), hint_eq q (Ioo_subset_Icc_self hq)]
          have hq_mem := Ioo_subset_Icc_self hq
          have hi1 : IntervalIntegrable (fun s ↦ (1 / τ) * g s (x s)) volume 0 q :=
            ((continuousOn_const.mul
              (hgx_cont.mono (Icc_subset_Icc_right hq_mem.2))).intervalIntegrable_of_Icc hq_mem.1)
          have hi2 : IntervalIntegrable (fun s ↦ (1 / τ) * Real.exp (τ * (s - q)) * g s (x s))
              volume 0 q :=
            (((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))).mul
              (hgx_cont.mono (Icc_subset_Icc_right hq_mem.2))).intervalIntegrable_of_Icc hq_mem.1)
          have hrew : (fun s ↦ (1 / τ) * (1 - Real.exp (τ * (s - q))) * g s (x s)) =
              fun s ↦ (1 / τ) * g s (x s) - (1 / τ) * Real.exp (τ * (s - q)) * g s (x s) := by
            funext s; ring
          rw [hrew, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
          dsimp only [Pi.sub_apply, Pi.mul_apply]
          congr 1
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have hexp_s : Real.exp (τ * (s - q)) = Real.exp (-τ * q) * Real.exp (τ * s) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_s]; ring
    have hx0 : x 0 = 0 := (hx_eq_int 0 (left_mem_Icc.mpr zero_le_one)).trans
      intervalIntegral.integral_same
    have hx_ac_ae :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        (x := x) zero_le_one (hv_cont.integrableOn_Icc)).mpr fun t ht ↦ by
        rw [hx0, zero_add]; exact hx_eq_int t ht
    refine ⟨hx_ac_ae.1, hv_ac, hx_eq_int 0 (left_mem_Icc.mpr zero_le_one) |>.trans
      intervalIntegral.integral_same, by simp [v], hx_ac_ae.2, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne0, hne1] with t ht0 ht1 ht
    exact hv_deriv t ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht1⟩

/-- **Theorem 4.2 (`\label{thm-stab-RLC}`, `\eqref{stab-RLC}` in `ME-Stability_of_ODE.tex`,
lines 480–507): Quantitative Lipschitz stability for the RLC parallel circuit current ODE**.
With `τ = R / L_ind > 0`, `L_lip = max β τ`, and `M = 3 * L_lip`, under hypotheses `(i)–(v)`,
the perturbed RLC system `\eqref{pbb}` admits a unique strong solution `(x_λ, v_λ)` on `[0, 1]`
satisfying
`|x_λ(t) - x(t)| ≤ (1 + L_lip (2 / M) ((2 / M) (exp(M t / 2) - 1) - t)) |x₀_λ| +`
`(2 / M) (exp(M t / 2) - 1) |v₀_λ| + L' (2 / M) ((2 / M) (exp(M t / 2) - 1) - t) ‖λ - λ̄‖`
for all `t ∈ [0, 1]`. -/
theorem rlcCircuit_lipschitz_stability
    {Λ : Type*} [NormedAddCommGroup Λ]
    {g : Λ → ℝ → ℝ → ℝ} {V : Set Λ} {R L_ind β L' x₀_lam v₀_lam : ℝ}
    {lamBar lam : Λ}
    (hR : 0 < R) (hL_ind : 0 < L_ind) (hβ : 0 < β) (hL' : 0 < L')
    (hg_cont : ∀ l ∈ V, Continuous (fun p : ℝ × ℝ ↦ g l p.1 p.2))
    (hg_lip_x : ∀ l ∈ V, ∀ t ∈ Icc 0 1, ∀ x x' : ℝ, |g l t x - g l t x'| ≤ β * |x - x'|)
    (hg_lip_lam : ∀ l ∈ V, ∀ l' ∈ V, ∀ t ∈ Icc 0 1, ∀ x : ℝ,
      |g l t x - g l' t x| ≤ L' * ‖l - l'‖)
    (hg_sublinear : ∃ w : ℝ → ℝ, ContinuousOn w (Icc 0 1) ∧ (∀ s ∈ Icc 0 1, 0 < w s) ∧
      (∃ α : ℝ, Real.exp 1 < α ∧ ∀ s ∈ Icc 0 1, w s ≤ Real.exp (-α)) ∧
      ∀ l ∈ V, ∀ s ∈ Icc 0 1, ∀ x : ℝ, |g l s x| ≤ ((R / L_ind) / 2) * w s * |x|)
    (hlamBar : lamBar ∈ V) (hlam : lam ∈ V) :
    let τ := R / L_ind
    let L_lip := max β τ
    let M := 3 * L_lip
    ∃ x v x_lam v_lam : ℝ → ℝ,
      IsSecondOrderSol (fun t u y ↦ g lamBar t u - τ * y) 1 0 0 x v ∧
      IsSecondOrderSol (fun t u y ↦ g lam t u - τ * y) 1 x₀_lam v₀_lam x_lam v_lam ∧
      ∀ t ∈ Icc 0 1, |x_lam t - x t| ≤
        (1 + L_lip * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t)) * |x₀_lam| +
          (2 / M) * (Real.exp (M * t / 2) - 1) * |v₀_lam| +
          L' * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t) * ‖lam - lamBar‖ := by
  intro τ L_lip M
  have hτ : 0 < τ := div_pos hR hL_ind
  have hL_lip : 0 < L_lip := lt_of_lt_of_le hβ (le_max_left β τ)
  let gExt : Λ → ℝ → ℝ → ℝ := fun l t x ↦ g l (Set.projIcc 0 1 zero_le_one t) x
  have hgExt_eq : ∀ l t x, t ∈ Icc 0 1 → gExt l t x = g l t x := fun l t x ht ↦ by
    simp [gExt, Set.projIcc_of_mem zero_le_one ht]
  obtain ⟨w, _, _, _, hg_sub⟩ := hg_sublinear
  have hg_zero : ∀ l ∈ V, ∀ s ∈ Icc 0 1, g l s 0 = 0 := by
    intro l hl s hs
    have h0 := hg_sub l hl s hs 0
    simp only [abs_zero, mul_zero, abs_nonpos_iff] at h0
    exact h0
  have hcar : ∀ l ∈ V, ODE.IsCaratheodoryLipschitzOn
      (firstOrderLift (fun t u y ↦ gExt l t u - τ * y)) 0 1
      (fun _ ↦ Real.sqrt (1 + β ^ 2 + τ ^ 2)) := by
    intro l hl
    let e : (ℝ × ℝ) ≃L[ℝ] WithLp 2 (ℝ × ℝ) := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
    refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _,
      fun u ↦ (e.continuous.comp ((continuous_const (y := u.ofLp.2)).prodMk
        (((hg_cont l hl).comp ((continuous_subtype_val.comp
          (continuous_projIcc (h := zero_le_one))).prodMk
          (continuous_const (y := u.ofLp.1)))).sub
          (continuous_const (y := τ * u.ofLp.2))))).aestronglyMeasurable,
      ?_, ?_⟩
    · have h0_eq : (fun t ↦ firstOrderLift (fun s u y ↦ gExt l s u - τ * y) t 0) =
          fun _ ↦ (0 : WithLp 2 (ℝ × ℝ)) := by
        funext t
        have hproj : (Set.projIcc 0 1 zero_le_one t : ℝ) ∈ Icc 0 1 :=
          (Set.projIcc 0 1 zero_le_one t).2
        apply WithLp.ofLp_injective 2
        ext <;> simp [firstOrderLift_def, gExt, hg_zero l hl _ hproj]
      rw [h0_eq]
      exact continuous_const.integrableOn_Icc
    · refine Eventually.of_forall fun t u₁ u₂ ↦ ?_
      have hproj : (Set.projIcc 0 1 zero_le_one t : ℝ) ∈ Icc 0 1 :=
        (Set.projIcc 0 1 zero_le_one t).2
      refine norm_firstOrderLift_sub_le ?_
      simp only [Real.norm_eq_abs, gExt]
      have heq : (g l (Set.projIcc 0 1 zero_le_one t) u₁.ofLp.1 - τ * u₁.ofLp.2) -
          (g l (Set.projIcc 0 1 zero_le_one t) u₂.ofLp.1 - τ * u₂.ofLp.2) =
          (g l (Set.projIcc 0 1 zero_le_one t) u₁.ofLp.1 -
            g l (Set.projIcc 0 1 zero_le_one t) u₂.ofLp.1) - τ * (u₁.ofLp.2 - u₂.ofLp.2) := by ring
      rw [heq]
      calc |(g l (Set.projIcc 0 1 zero_le_one t) u₁.ofLp.1 -
            g l (Set.projIcc 0 1 zero_le_one t) u₂.ofLp.1) - τ * (u₁.ofLp.2 - u₂.ofLp.2)|
        _ ≤ |g l (Set.projIcc 0 1 zero_le_one t) u₁.ofLp.1 -
              g l (Set.projIcc 0 1 zero_le_one t) u₂.ofLp.1| +
            |τ * (u₁.ofLp.2 - u₂.ofLp.2)| := abs_sub _ _
        _ = |g l (Set.projIcc 0 1 zero_le_one t) u₁.ofLp.1 -
              g l (Set.projIcc 0 1 zero_le_one t) u₂.ofLp.1| +
            τ * |u₁.ofLp.2 - u₂.ofLp.2| := by rw [abs_mul, abs_of_pos hτ]
        _ ≤ β * |u₁.ofLp.1 - u₂.ofLp.1| + τ * |u₁.ofLp.2 - u₂.ofLp.2| :=
            add_le_add (hg_lip_x l hl _ hproj u₁.ofLp.1 u₂.ofLp.1) le_rfl
  obtain ⟨x, v, hsol_ext, _⟩ :=
    existsUnique_secondOrderCauchy_of_caratheodoryLipschitz (hcar lamBar hlamBar) 0 0
  obtain ⟨x_lam, v_lam, hsol_lam_ext, _⟩ :=
    existsUnique_secondOrderCauchy_of_caratheodoryLipschitz (hcar lam hlam) x₀_lam v₀_lam
  have hsol : IsSecondOrderSol (fun t u y ↦ g lamBar t u - τ * y) 1 0 0 x v := by
    refine ⟨hsol_ext.1, hsol_ext.2.1, hsol_ext.2.2.1, hsol_ext.2.2.2.1, hsol_ext.2.2.2.2.1, ?_⟩
    filter_upwards [hsol_ext.2.2.2.2.2, ae_restrict_mem measurableSet_Icc] with t ht htm
    rwa [hgExt_eq lamBar t (x t) htm] at ht
  have hsol_lam : IsSecondOrderSol (fun t u y ↦ g lam t u - τ * y) 1 x₀_lam v₀_lam x_lam v_lam := by
    refine ⟨hsol_lam_ext.1, hsol_lam_ext.2.1, hsol_lam_ext.2.2.1, hsol_lam_ext.2.2.2.1,
      hsol_lam_ext.2.2.2.2.1, ?_⟩
    filter_upwards [hsol_lam_ext.2.2.2.2.2, ae_restrict_mem measurableSet_Icc] with t ht htm
    rwa [hgExt_eq lam t (x_lam t) htm] at ht
  refine ⟨x, v, x_lam, v_lam, hsol, hsol_lam, fun t ht ↦ ?_⟩
  obtain ⟨Mx1, hMx1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsol.1.continuousOn'.sub continuousOn_const).norm
  obtain ⟨Mx2, hMx2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsol_lam.1.continuousOn'.sub continuousOn_const).norm
  obtain ⟨Mv1, hMv1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsol.2.1.continuousOn'.sub continuousOn_const).norm
  obtain ⟨Mv2, hMv2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hsol_lam.2.1.continuousOn'.sub continuousOn_const).norm
  rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hMx1 hMx2 hMv1 hMv2
  simp only [Pi.sub_apply, norm_norm] at hMx1 hMx2 hMv1 hMv2
  let r : ℝ := max (max Mx1 Mx2) (max Mv1 Mv2) + 1
  have hr_pos : 0 < r := by
    have h0 : 0 ≤ Mx1 := (norm_nonneg _).trans (hMx1 0 (left_mem_Icc.mpr zero_le_one))
    have hle : Mx1 ≤ max (max Mx1 Mx2) (max Mv1 Mv2) :=
      (le_max_left Mx1 Mx2).trans (le_max_left _ _)
    dsimp only [r]; linarith
  have hx_ball : ∀ s ∈ Icc 0 1, x s ∈ Metric.ball 0 r ∧ v s ∈ Metric.ball 0 r := by
    intro s hs
    simp only [Metric.mem_ball, dist_eq_norm]
    have h1 : Mx1 ≤ max (max Mx1 Mx2) (max Mv1 Mv2) :=
      (le_max_left Mx1 Mx2).trans (le_max_left _ _)
    have h2 : Mv1 ≤ max (max Mx1 Mx2) (max Mv1 Mv2) :=
      (le_max_left Mv1 Mv2).trans (le_max_right _ _)
    refine ⟨(hMx1 s hs).trans_lt ?_, (hMv1 s hs).trans_lt ?_⟩
    · dsimp only [r]; linarith
    · dsimp only [r]; linarith
  have hxl_ball : ∀ s ∈ Icc 0 1, x_lam s ∈ Metric.ball 0 r ∧ v_lam s ∈ Metric.ball 0 r := by
    intro s hs
    simp only [Metric.mem_ball, dist_eq_norm]
    have h1 : Mx2 ≤ max (max Mx1 Mx2) (max Mv1 Mv2) :=
      (le_max_right Mx1 Mx2).trans (le_max_left _ _)
    have h2 : Mv2 ≤ max (max Mx1 Mx2) (max Mv1 Mv2) :=
      (le_max_right Mv1 Mv2).trans (le_max_right _ _)
    refine ⟨(hMx2 s hs).trans_lt ?_, (hMv2 s hs).trans_lt ?_⟩
    · dsimp only [r]; linarith
    · dsimp only [r]; linarith
  have hreg : IsParametricSecondOrderRegular
      (fun l s u y ↦ g l s u - τ * y) V 1 0 0 r L_lip L' := by
    refine ⟨fun l hl ↦ ?_, fun l hl s hs u _ u' _ y _ y' _ ↦ ?_,
      fun l hl l' hl' s hs u _ y _ ↦ ?_⟩
    · exact (((hg_cont l hl).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
        (continuous_const.mul (continuous_snd.comp continuous_snd))).continuousOn
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      have heq : (g l s u - τ * y) - (g l s u' - τ * y') =
          (g l s u - g l s u') - τ * (y - y') := by ring
      rw [heq]
      calc |(g l s u - g l s u') - τ * (y - y')|
        _ ≤ |g l s u - g l s u'| + |τ * (y - y')| := abs_sub _ _
        _ = |g l s u - g l s u'| + τ * |y - y'| := by rw [abs_mul, abs_of_pos hτ]
        _ ≤ β * |u - u'| + τ * |y - y'| :=
            add_le_add (hg_lip_x l hl s hs u u') le_rfl
        _ ≤ L_lip * |u - u'| + L_lip * |y - y'| :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left β τ) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right β τ) (abs_nonneg _))
        _ = L_lip * (|u - u'| + |y - y'|) := by ring
    · rw [Real.norm_eq_abs]
      have heq : (g l s u - τ * y) - (g l' s u - τ * y) = g l s u - g l' s u := by ring
      rw [heq]
      exact hg_lip_lam l hl l' hl' s hs u
  have hstab := secondOrder_parametric_lipschitz_stability zero_lt_one hL_lip hL' hreg
    hlamBar hlam hsol hsol_lam hx_ball hxl_ball t ht
  have hM_eq : L_lip * (2 + 1) = M := by dsimp only [M]; ring
  rw [hM_eq] at hstab
  simpa only [sub_zero, Real.norm_eq_abs] using hstab

/-- **Remark 4.2 (`ME-Stability_of_ODE.tex`, lines 510–530)**:
The series RLC circuit ODE `q̈(t) + (R / L) q̇(t) + (1 / (L C)) q(t) = (1 / L) V(t)` rewrites in
first-order-damped form `q̈(t) = g(t, q(t)) - (R / L) q̇(t)` with
`g(t, x) = (1 / L) V(t) - (1 / (L C)) x`. -/
theorem seriesRLC_reduction (R L_ind C_cap : ℝ) (V_src : ℝ → ℝ) (t q dq : ℝ) :
    (1 / L_ind) * V_src t - (R / L_ind) * dq - (1 / (L_ind * C_cap)) * q =
      ((1 / L_ind) * V_src t - (1 / (L_ind * C_cap)) * q) - (R / L_ind) * dq := by
  ring

end RLCCircuit

/-! ### Section 4.3: Second-order linear control systems -/

section LinearControlSystems

variable {Λ H : Type*} [NormedAddCommGroup Λ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 4.3 (`\label{appcont}`, `\eqref{z-lambda}` in `ME-Stability_of_ODE.tex`,
lines 579–615): Observability Lipschitz stability for second-order parametric linear control
systems**.
Under hypotheses `(H₁)–(H₄)`:
- `(H₁)` trajectories `(x, v)` and `(x_λ, v_λ)` remain in `B(x₀, r) × B(v₀, r)` on `[0, T]`,
- `(H₂)` `‖A_λ‖ ≤ α` (`α > 0`),
- `(H₃)` `B_λ` and `D_λ` are `β`-Lipschitz in `λ` (`β > 0`),
- `(H₄)` `‖u(t)‖ ≤ 1` on `[0, T]`,
with `L = max α γ`, `L' = r + ‖x₀‖ + β`, and `M = L * (2 + T)`, the observability outputs
`z(t) = C(x(t) + v(t)) + D_{λ̄} u(t)` and `z_λ(t) = C(x_λ(t) + v_λ(t)) + D_λ u(t)` satisfy
`‖z(t) - z_λ(t)‖ ≤ c₁ ‖x₀_λ - x₀‖ + c₂ ‖v₀_λ - v₀‖ + c₃ ‖λ - λ̄‖`
for all `t ∈ [0, T]`. -/
theorem linearControl_observability_lipschitz_stability
    {A_op B_op D_op : Λ → H →L[ℝ] H} {C_op : H →L[ℝ] H}
    {V : Set Λ} {T γ r α β : ℝ}
    {x₀ v₀ x₀_lam v₀_lam : H} {lamBar lam : Λ}
    {u x v x_lam v_lam z z_lam : ℝ → H}
    (hT : 0 < T) (hγ : 0 ≤ γ) (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β)
    (hA_lip : ∀ l ∈ V, ∀ l' ∈ V, ‖A_op l - A_op l'‖ ≤ ‖l - l'‖)
    (hH1 : ∀ t ∈ Icc 0 T, x t ∈ Metric.ball x₀ r ∧ v t ∈ Metric.ball v₀ r ∧
      x_lam t ∈ Metric.ball x₀ r ∧ v_lam t ∈ Metric.ball v₀ r)
    (hH2 : ∀ l ∈ V, ‖A_op l‖ ≤ α)
    (hH3 : ∀ l ∈ V, ∀ l' ∈ V,
      ‖B_op l - B_op l'‖ ≤ β * ‖l - l'‖ ∧ ‖D_op l - D_op l'‖ ≤ β * ‖l - l'‖)
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hH4 : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ 1)
    (hlamBar : lamBar ∈ V) (hlam : lam ∈ V)
    (hsol : IsSecondOrderSol (fun t y w ↦ A_op lamBar y + γ • w + B_op lamBar (u t)) T x₀ v₀ x v)
    (hsol_lam : IsSecondOrderSol
      (fun t y w ↦ A_op lam y + γ • w + B_op lam (u t)) T x₀_lam v₀_lam x_lam v_lam)
    (hz : ∀ t ∈ Icc 0 T, z t = C_op (x t + v t) + D_op lamBar (u t))
    (hz_lam : ∀ t ∈ Icc 0 T, z_lam t = C_op (x_lam t + v_lam t) + D_op lam (u t)) :
    let L := max α γ
    let L' := r + ‖x₀‖ + β
    let M := L * (2 + T)
    let c₁ := ‖C_op‖ * (1 + (2 * L / M) * (1 + 2 / M) * (Real.exp (M * T / 2) - 1))
    let c₂ := ‖C_op‖ * ((1 + 2 / M) * Real.exp (M * T / 2) - 2 / M)
    let c₃ := β + ‖C_op‖ * (2 * L' / M) * (1 + 2 / M) * (Real.exp (M * T / 2) - 1)
    ∀ t ∈ Icc 0 T, ‖z t - z_lam t‖ ≤
      c₁ * ‖x₀_lam - x₀‖ + c₂ * ‖v₀_lam - v₀‖ + c₃ * ‖lam - lamBar‖ := by
  intro L L' M c₁ c₂ c₃ t ht
  have hL : 0 < L := lt_of_lt_of_le hα (le_max_left α γ)
  have hL' : 0 < L' := by dsimp only [L']; linarith [norm_nonneg x₀]
  have hM : 0 < M := mul_pos hL (by linarith)
  let f : Λ → ℝ → H → H → H := fun l s y w ↦ A_op l y + γ • w + B_op l (u s)
  have hreg : IsParametricSecondOrderRegular f V T x₀ v₀ r L L' := by
    refine ⟨fun l hl ↦ ?_, fun l hl s _ y _ y' _ w _ w' _ ↦ ?_,
      fun l hl l' hl' s hs y hy w _ ↦ ?_⟩
    · have hc1 : ContinuousOn (fun p : ℝ × H × H ↦ A_op l p.2.1 + γ • p.2.2)
          (Icc 0 T ×ˢ Metric.ball x₀ r ×ˢ Metric.ball v₀ r) :=
        ((A_op l).continuous.comp (continuous_fst.comp continuous_snd)).add
          (continuous_const.smul (continuous_snd.comp continuous_snd)) |>.continuousOn
      have hc2 : ContinuousOn (fun p : ℝ × H × H ↦ B_op l (u p.1))
          (Icc 0 T ×ˢ Metric.ball x₀ r ×ˢ Metric.ball v₀ r) :=
        (B_op l).continuous.comp_continuousOn
          (hu_cont.comp continuousOn_fst fun p hp ↦ hp.1)
      exact hc1.add hc2
    · dsimp only [f]
      have heq : (A_op l y + γ • w + B_op l (u s)) - (A_op l y' + γ • w' + B_op l (u s)) =
          A_op l (y - y') + γ • (w - w') := by
        rw [map_sub, smul_sub]; abel
      rw [heq]
      calc ‖A_op l (y - y') + γ • (w - w')‖
        _ ≤ ‖A_op l (y - y')‖ + ‖γ • (w - w')‖ := norm_add_le _ _
        _ ≤ ‖A_op l‖ * ‖y - y'‖ + γ * ‖w - w'‖ :=
            add_le_add ((A_op l).le_opNorm _)
              (by rw [norm_smul, Real.norm_of_nonneg hγ])
        _ ≤ α * ‖y - y'‖ + γ * ‖w - w'‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hH2 l hl) (norm_nonneg _)) le_rfl
        _ ≤ L * ‖y - y'‖ + L * ‖w - w'‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left α γ) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right α γ) (norm_nonneg _))
        _ = L * (‖y - y'‖ + ‖w - w'‖) := by ring
    · dsimp only [f]
      have heq : (A_op l y + γ • w + B_op l (u s)) - (A_op l' y + γ • w + B_op l' (u s)) =
          (A_op l - A_op l') y + (B_op l - B_op l') (u s) := by
        simp only [sub_apply]; abel
      rw [heq]
      have hy_norm : ‖y‖ ≤ r + ‖x₀‖ := by
        have hy_ball : ‖y - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
          _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ r + ‖x₀‖ := add_le_add hy_ball.le le_rfl
      calc ‖(A_op l - A_op l') y + (B_op l - B_op l') (u s)‖
        _ ≤ ‖(A_op l - A_op l') y‖ + ‖(B_op l - B_op l') (u s)‖ := norm_add_le _ _
        _ ≤ ‖A_op l - A_op l'‖ * ‖y‖ + ‖B_op l - B_op l'‖ * ‖u s‖ :=
            add_le_add ((A_op l - A_op l').le_opNorm _) ((B_op l - B_op l').le_opNorm _)
        _ ≤ ‖l - l'‖ * (r + ‖x₀‖) + (β * ‖l - l'‖) * 1 :=
            add_le_add
              (mul_le_mul (hA_lip l hl l' hl') hy_norm (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul (hH3 l hl l' hl').1 (hH4 s hs) (norm_nonneg _)
                (mul_nonneg hβ.le (norm_nonneg _)))
        _ = L' * ‖l - l'‖ := by dsimp only [L']; ring
  have hpos := secondOrder_parametric_lipschitz_stability hT hL hL' hreg hlamBar hlam
    hsol hsol_lam (fun s hs ↦ ⟨(hH1 s hs).1, (hH1 s hs).2.1⟩)
    (fun s hs ↦ ⟨(hH1 s hs).2.2.1, (hH1 s hs).2.2.2⟩) t ht
  have hvel := velocity_parametric_lipschitz_stability hT hL hL' hreg hlamBar hlam
    hsol hsol_lam (fun s hs ↦ ⟨(hH1 s hs).1, (hH1 s hs).2.1⟩)
    (fun s hs ↦ ⟨(hH1 s hs).2.2.1, (hH1 s hs).2.2.2⟩) t ht
  change ‖x_lam t - x t‖ ≤
      (1 + L * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t)) * ‖x₀_lam - x₀‖ +
        (2 / M) * (Real.exp (M * t / 2) - 1) * ‖v₀_lam - v₀‖ +
        L' * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t) * ‖lam - lamBar‖ at hpos
  change ‖v_lam t - v t‖ ≤
      ‖v₀_lam - v₀‖ * Real.exp (M * t / 2) +
        (2 * (L * ‖x₀_lam - x₀‖ + L' * ‖lam - lamBar‖) / M) *
          (Real.exp (M * t / 2) - 1) at hvel
  have hexp_mono : Real.exp (M * t / 2) ≤ Real.exp (M * T / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hpos_T : ‖x_lam t - x t‖ ≤
      (1 + L * (2 / M) * ((2 / M) * (Real.exp (M * T / 2) - 1))) * ‖x₀_lam - x₀‖ +
        (2 / M) * (Real.exp (M * T / 2) - 1) * ‖v₀_lam - v₀‖ +
        L' * (2 / M) * ((2 / M) * (Real.exp (M * T / 2) - 1)) * ‖lam - lamBar‖ := by
    have h1 : 0 ≤ L * (2 / M) * ‖x₀_lam - x₀‖ := by positivity
    have h2 : 0 ≤ (2 / M) * ‖v₀_lam - v₀‖ := by positivity
    have h3 : 0 ≤ L' * (2 / M) * ‖lam - lamBar‖ := by positivity
    have hfactor_le : (2 / M) * (Real.exp (M * t / 2) - 1) - t ≤
        (2 / M) * (Real.exp (M * T / 2) - 1) := by
      have h2M : 0 ≤ 2 / M := by positivity
      have hexp_le : (2 / M) * (Real.exp (M * t / 2) - 1) ≤
          (2 / M) * (Real.exp (M * T / 2) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_mono 1) h2M
      linarith [ht.1]
    nlinarith [ht.1]
  have hvel_T : ‖v_lam t - v t‖ ≤
      ‖v₀_lam - v₀‖ * Real.exp (M * T / 2) +
        (2 * (L * ‖x₀_lam - x₀‖ + L' * ‖lam - lamBar‖) / M) *
          (Real.exp (M * T / 2) - 1) := by
    have h1 : 0 ≤ ‖v₀_lam - v₀‖ := norm_nonneg _
    have h2 : 0 ≤ 2 * (L * ‖x₀_lam - x₀‖ + L' * ‖lam - lamBar‖) / M := by positivity
    nlinarith
  have hz_bound : ‖z t - z_lam t‖ ≤
      ‖C_op‖ * (‖x_lam t - x t‖ + ‖v_lam t - v t‖) + β * ‖lam - lamBar‖ := by
    rw [hz t ht, hz_lam t ht]
    have heq : (C_op (x t + v t) + D_op lamBar (u t)) -
        (C_op (x_lam t + v_lam t) + D_op lam (u t)) =
        -C_op ((x_lam t - x t) + (v_lam t - v t)) - (D_op lam - D_op lamBar) (u t) := by
      simp only [map_add, map_sub, sub_apply]
      abel
    rw [heq]
    calc ‖-C_op ((x_lam t - x t) + (v_lam t - v t)) - (D_op lam - D_op lamBar) (u t)‖
      _ ≤ ‖-C_op ((x_lam t - x t) + (v_lam t - v t))‖ + ‖(D_op lam - D_op lamBar) (u t)‖ :=
          norm_sub_le _ _
      _ ≤ ‖C_op‖ * ‖(x_lam t - x t) + (v_lam t - v t)‖ +
            ‖D_op lam - D_op lamBar‖ * ‖u t‖ := by
          rw [norm_neg]
          exact add_le_add (C_op.le_opNorm _) ((D_op lam - D_op lamBar).le_opNorm _)
      _ ≤ ‖C_op‖ * (‖x_lam t - x t‖ + ‖v_lam t - v t‖) +
            (β * ‖lam - lamBar‖) * 1 :=
          add_le_add
            (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
            (mul_le_mul (hH3 lam hlam lamBar hlamBar).2 (hH4 t ht) (norm_nonneg _)
              (mul_nonneg hβ.le (norm_nonneg _)))
      _ = ‖C_op‖ * (‖x_lam t - x t‖ + ‖v_lam t - v t‖) + β * ‖lam - lamBar‖ := by ring
  have hsum_T : ‖x_lam t - x t‖ + ‖v_lam t - v t‖ ≤
      (1 + (2 * L / M) * (1 + 2 / M) * (Real.exp (M * T / 2) - 1)) * ‖x₀_lam - x₀‖ +
        ((1 + 2 / M) * Real.exp (M * T / 2) - 2 / M) * ‖v₀_lam - v₀‖ +
        (2 * L' / M) * (1 + 2 / M) * (Real.exp (M * T / 2) - 1) * ‖lam - lamBar‖ := by
    have halg : (1 + L * (2 / M) * ((2 / M) * (Real.exp (M * T / 2) - 1))) * ‖x₀_lam - x₀‖ +
        (2 / M) * (Real.exp (M * T / 2) - 1) * ‖v₀_lam - v₀‖ +
        L' * (2 / M) * ((2 / M) * (Real.exp (M * T / 2) - 1)) * ‖lam - lamBar‖ +
        (‖v₀_lam - v₀‖ * Real.exp (M * T / 2) +
          (2 * (L * ‖x₀_lam - x₀‖ + L' * ‖lam - lamBar‖) / M) * (Real.exp (M * T / 2) - 1)) =
        (1 + (2 * L / M) * (1 + 2 / M) * (Real.exp (M * T / 2) - 1)) * ‖x₀_lam - x₀‖ +
          ((1 + 2 / M) * Real.exp (M * T / 2) - 2 / M) * ‖v₀_lam - v₀‖ +
          (2 * L' / M) * (1 + 2 / M) * (Real.exp (M * T / 2) - 1) * ‖lam - lamBar‖ := by
      ring
    linarith
  have hC_mul := mul_le_mul_of_nonneg_left hsum_T (norm_nonneg C_op)
  dsimp only [c₁, c₂, c₃]
  linarith

end LinearControlSystems

end Papers.arxiv_2401_11593
