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

public import Papers.arxiv_2401_11593.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quantitative Lipschitz Stability for Second-Order Parametric ODEs

Formalization of Section 3 of Z. Mazgouri and A. El Ayoubi, *On the stability of second order
parametric ordinary differential equations and applications* (`arXiv:2401.11593`, Theorem 3.1):

1. **Velocity stability bound (`\eqref{xlambda'}`)**:
   `velocity_parametric_lipschitz_stability`, deriving the exponential-in-time bound on
   `‖ẋ_λ(t) - ẋ(t)‖` via the squared-velocity energy `φ_λ(t) = ‖ẋ_λ(t) - ẋ(t)‖²`, Lemma 2.1
   (`integral_norm_mul_norm_deriv_le`), and Perov's inequality (`perov_inequality`).
2. **Trajectory Lipschitz stability (`\label{main-th}`, `\eqref{estip}`)**:
   `secondOrder_parametric_lipschitz_stability` on any real Hilbert space `H` and its Euclidean
   specialization `secondOrder_parametric_lipschitz_stability_euclidean` on
   `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Papers.arxiv_2401_11593.IsParametricSecondOrderRegular`
* `Papers.arxiv_2401_11593.velocity_parametric_lipschitz_stability`
* `Papers.arxiv_2401_11593.secondOrder_parametric_lipschitz_stability`
* `Papers.arxiv_2401_11593.secondOrder_parametric_lipschitz_stability_euclidean`

## Source correspondence

* `ME-Stability_of_ODE.tex` (`arXiv:2401.11593`, Section 3):
  - `\eqref{14}` (line 319): position integral bound.
  - `\eqref{15}` (line 323): differential energy inequality for `φ_λ(t) = ‖ẋ_λ(t) - ẋ(t)‖²`.
  - `\eqref{xlambda'}` (line 341): `velocity_parametric_lipschitz_stability`.
  - `\label{main-th}` / `\eqref{estip}` (lines 283–352):
    `secondOrder_parametric_lipschitz_stability` and
    `secondOrder_parametric_lipschitz_stability_euclidean`.

## Formalization Notes

* In `ME-Stability_of_ODE.tex`, Theorem 3.1 (`\label{main-th}`, lines 295–298) and its proof
  (lines 323, 331–349) contain two algebraic slips:
  1. In line 323 (`\eqref{15}`), the factor `L` was omitted from the diagonal term `2 L φ_λ(t)`
     (written `2 φ_λ(t)`), propagating `2 + L T` instead of `M = L (2 + T) = 2 L + L T`.
  2. When integrating `(2 / M) (exp(M s / 2) - 1)` from `0` to `t` (lines 346–348), factoring out
     `2 / M` yields `(2 / M) ((2 / M) (exp(M t / 2) - 1) - t)` rather than
     `(2 / M)² (exp(M t / 2) - 1 - t)` (missing factor `M / 2` on `t`).
  Both constants are corrected in `velocity_parametric_lipschitz_stability` and
  `secondOrder_parametric_lipschitz_stability`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_11593

section ParametricRegularity

variable {Λ H : Type*} [NormedAddCommGroup Λ] [NormedAddCommGroup H]

/-- Standing continuity and uniform Lipschitz hypotheses (1)–(3) of Theorem 3.1 for a parametric
second-order vector field `f : Λ → ℝ → H → H → H` on
`[0, T] × B(x₀, r) × B(v₀, r)` over parameter neighborhood `V : Set Λ` with constants
`L, L' > 0`. -/
def IsParametricSecondOrderRegular (f : Λ → ℝ → H → H → H) (V : Set Λ)
    (T : ℝ) (x₀ v₀ : H) (r L L' : ℝ) : Prop :=
  (∀ lam ∈ V, ContinuousOn (fun p : ℝ × H × H ↦ f lam p.1 p.2.1 p.2.2)
    (Icc 0 T ×ˢ Metric.ball x₀ r ×ˢ Metric.ball v₀ r)) ∧
  (∀ lam ∈ V, ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.ball x₀ r, ∀ x' ∈ Metric.ball x₀ r,
    ∀ y ∈ Metric.ball v₀ r, ∀ y' ∈ Metric.ball v₀ r,
    ‖f lam t x y - f lam t x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖)) ∧
  (∀ lam ∈ V, ∀ lam' ∈ V, ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball v₀ r,
    ‖f lam t x y - f lam' t x y‖ ≤ L' * ‖lam - lam'‖)

/-- Definitional unfolding of `IsParametricSecondOrderRegular`. -/
theorem isParametricSecondOrderRegular_def (f : Λ → ℝ → H → H → H) (V : Set Λ)
    (T : ℝ) (x₀ v₀ : H) (r L L' : ℝ) :
    IsParametricSecondOrderRegular f V T x₀ v₀ r L L' =
      ((∀ lam ∈ V, ContinuousOn (fun p : ℝ × H × H ↦ f lam p.1 p.2.1 p.2.2)
        (Icc 0 T ×ˢ Metric.ball x₀ r ×ˢ Metric.ball v₀ r)) ∧
      (∀ lam ∈ V, ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.ball x₀ r, ∀ x' ∈ Metric.ball x₀ r,
        ∀ y ∈ Metric.ball v₀ r, ∀ y' ∈ Metric.ball v₀ r,
        ‖f lam t x y - f lam t x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖)) ∧
      (∀ lam ∈ V, ∀ lam' ∈ V, ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball v₀ r,
        ‖f lam t x y - f lam' t x y‖ ≤ L' * ‖lam - lam'‖)) :=
  rfl

/-- Characterization of `IsParametricSecondOrderRegular`. -/
@[simp, grind =]
theorem isParametricSecondOrderRegular_iff {f : Λ → ℝ → H → H → H} {V : Set Λ}
    {T : ℝ} {x₀ v₀ : H} {r L L' : ℝ} :
    IsParametricSecondOrderRegular f V T x₀ v₀ r L L' ↔
      (∀ lam ∈ V, ContinuousOn (fun p : ℝ × H × H ↦ f lam p.1 p.2.1 p.2.2)
        (Icc 0 T ×ˢ Metric.ball x₀ r ×ˢ Metric.ball v₀ r)) ∧
      (∀ lam ∈ V, ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.ball x₀ r, ∀ x' ∈ Metric.ball x₀ r,
        ∀ y ∈ Metric.ball v₀ r, ∀ y' ∈ Metric.ball v₀ r,
        ‖f lam t x y - f lam t x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖)) ∧
      (∀ lam ∈ V, ∀ lam' ∈ V, ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball v₀ r,
        ‖f lam t x y - f lam' t x y‖ ≤ L' * ‖lam - lam'‖) :=
  Iff.rfl

end ParametricRegularity

section ParametricStability

variable {Λ H : Type*} [NormedAddCommGroup Λ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma secondOrderSol_hasDerivAt_of_continuousOn {f : ℝ → H → H → H} {T : ℝ}
    {x₀ v₀ : H} {x v : ℝ → H} (hT : 0 < T)
    (hsol : IsSecondOrderSol f T x₀ v₀ x v)
    (hf_cont : ContinuousOn (fun t ↦ f t (x t) (v t)) (Icc 0 T)) :
    (∀ t ∈ Ioo 0 T, HasDerivAt x (v t) t) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt v (f t (x t) (v t)) t) := by
  have hv_c : ContinuousOn v (Icc 0 T) := uIcc_of_le hT.le ▸ hsol.2.1.continuousOn'
  have hx_int : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in 0..t, v s := by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT.le hv_c.integrableOn_Icc).mp ⟨hsol.1, hsol.2.2.2.2.1⟩
    intro t ht
    simpa only [hsol.2.2.1] using h t ht
  have hv_int : ∀ t ∈ Icc 0 T, v t = v₀ + ∫ s in 0..t, f s (x s) (v s) := by
    have h := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT.le hf_cont.integrableOn_Icc).mp ⟨hsol.2.1, hsol.2.2.2.2.2⟩
    intro t ht
    simpa only [hsol.2.2.2.1] using h t ht
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hsub : uIcc 0 t ⊆ Icc 0 T := uIcc_of_le ht.1.le ▸ Icc_subset_Icc_right ht.2.le
    have hint : IntervalIntegrable v volume 0 t := (hv_c.mono hsub).intervalIntegrable
    have hder : HasDerivAt (fun r ↦ x₀ + ∫ s in 0..r, v s) (v t) t :=
      (intervalIntegral.integral_hasDerivAt_right hint
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hv_c.mono Ioo_subset_Icc_self) t ht)
        ((hv_c.mono Ioo_subset_Icc_self).continuousAt
          (Ioo_mem_nhds ht.1 ht.2))).const_add x₀
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hx_int s (Ioo_subset_Icc_self hs)
  · have hsub : uIcc 0 t ⊆ Icc 0 T := uIcc_of_le ht.1.le ▸ Icc_subset_Icc_right ht.2.le
    have hint : IntervalIntegrable (fun s ↦ f s (x s) (v s)) volume 0 t :=
      (hf_cont.mono hsub).intervalIntegrable
    have hder : HasDerivAt (fun r ↦ v₀ + ∫ s in 0..r, f s (x s) (v s)) (f t (x t) (v t)) t :=
      (intervalIntegral.integral_hasDerivAt_right hint
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hf_cont.mono Ioo_subset_Icc_self) t ht)
        ((hf_cont.mono Ioo_subset_Icc_self).continuousAt
          (Ioo_mem_nhds ht.1 ht.2))).const_add v₀
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hv_int s (Ioo_subset_Icc_self hs)

private lemma integral_exp_mul_const {c a b : ℝ} (hc : c ≠ 0) :
    (∫ x in a..b, Real.exp (c * x)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (c * y) / c) (Real.exp (c * x)) x := fun x ↦
    (((hasDerivAt_id x).const_mul c).exp.div_const c).congr_deriv
      (by simp only [id_eq, mul_one]; field_simp [hc])
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans (sub_div _ _ _).symm

/-- **Velocity Lipschitz stability estimate** (`\eqref{xlambda'}` in `ME-Stability_of_ODE.tex`,
line 341, with corrected rate `M = L * (2 + T)`).
Under the hypotheses of Theorem 3.1, for every `t ∈ [0, T]`,
`‖v_λ(t) - v(t)‖ ≤`
`‖v₀_λ - v₀‖ * exp(M t / 2) + (2 (L ‖x₀_λ - x₀‖ + L' ‖λ - λ̄‖) / M) * (exp(M t / 2) - 1)`. -/
theorem velocity_parametric_lipschitz_stability
    {f : Λ → ℝ → H → H → H} {V : Set Λ} {T r L L' : ℝ}
    {x₀ v₀ x₀_lam v₀_lam : H} {lamBar lam : Λ}
    (hT : 0 < T) (hL : 0 < L) (hL' : 0 < L')
    (hreg : IsParametricSecondOrderRegular f V T x₀ v₀ r L L')
    (hlamBar : lamBar ∈ V) (hlam : lam ∈ V)
    {x v x_lam v_lam : ℝ → H}
    (hsol : IsSecondOrderSol (f lamBar) T x₀ v₀ x v)
    (hsol_lam : IsSecondOrderSol (f lam) T x₀_lam v₀_lam x_lam v_lam)
    (hx_ball : ∀ t ∈ Icc 0 T, x t ∈ Metric.ball x₀ r ∧ v t ∈ Metric.ball v₀ r)
    (hxl_ball : ∀ t ∈ Icc 0 T, x_lam t ∈ Metric.ball x₀ r ∧ v_lam t ∈ Metric.ball v₀ r) :
    let M := L * (2 + T)
    ∀ t ∈ Icc 0 T, ‖v_lam t - v t‖ ≤
      ‖v₀_lam - v₀‖ * Real.exp (M * t / 2) +
        (2 * (L * ‖x₀_lam - x₀‖ + L' * ‖lam - lamBar‖) / M) *
          (Real.exp (M * t / 2) - 1) := by
  intro M t ht
  have hM : 0 < M := mul_pos hL (by linarith)
  have hx_c : ContinuousOn x (Icc 0 T) := uIcc_of_le hT.le ▸ hsol.1.continuousOn'
  have hv_c : ContinuousOn v (Icc 0 T) := uIcc_of_le hT.le ▸ hsol.2.1.continuousOn'
  have hxl_c : ContinuousOn x_lam (Icc 0 T) := uIcc_of_le hT.le ▸ hsol_lam.1.continuousOn'
  have hvl_c : ContinuousOn v_lam (Icc 0 T) := uIcc_of_le hT.le ▸ hsol_lam.2.1.continuousOn'
  have hf_cont : ContinuousOn (fun s ↦ f lamBar s (x s) (v s)) (Icc 0 T) :=
    (hreg.1 lamBar hlamBar).comp
      (continuousOn_id.prodMk (hx_c.prodMk hv_c))
      (fun s hs ↦ ⟨hs, (hx_ball s hs).1, (hx_ball s hs).2⟩)
  have hfl_cont : ContinuousOn (fun s ↦ f lam s (x_lam s) (v_lam s)) (Icc 0 T) :=
    (hreg.1 lam hlam).comp
      (continuousOn_id.prodMk (hxl_c.prodMk hvl_c))
      (fun s hs ↦ ⟨hs, (hxl_ball s hs).1, (hxl_ball s hs).2⟩)
  obtain ⟨_, hv_der⟩ := secondOrderSol_hasDerivAt_of_continuousOn hT hsol hf_cont
  obtain ⟨_, hvl_der⟩ := secondOrderSol_hasDerivAt_of_continuousOn hT hsol_lam hfl_cont
  let w : ℝ → H := fun s ↦ x_lam s - x s
  let dw : ℝ → H := fun s ↦ v_lam s - v s
  let φ : ℝ → ℝ := fun s ↦ ‖dw s‖ ^ 2
  let B : ℝ := 2 * L * ‖x₀_lam - x₀‖ + 2 * L' * ‖lam - lamBar‖
  have hdw_cont : ContinuousOn dw (Icc 0 T) := hvl_c.sub hv_c
  have hφ_cont : ContinuousOn φ (Icc 0 T) := hdw_cont.norm.pow 2
  have hw_int_bound : ∀ s ∈ Icc 0 T, ‖w s‖ ≤ ‖x₀_lam - x₀‖ + ∫ u in 0..s, ‖dw u‖ := by
    intro s hs
    have hw_ac : AbsolutelyContinuousOnInterval w 0 T := hsol_lam.1.sub hsol.1
    have hdw_i : IntegrableOn dw (Icc 0 T) := hdw_cont.integrableOn_Icc
    have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT.le hdw_i).mp ⟨hw_ac, by
        filter_upwards [hsol_lam.2.2.2.2.1, hsol.2.2.2.2.1] with u hu1 hu2
        exact hu1.sub hu2⟩ s hs
    have hw0 : w 0 = x₀_lam - x₀ := by simp [w, hsol_lam.2.2.1, hsol.2.2.1]
    rw [hftc, hw0]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hs.1))
  have hφ_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt φ (2 * ⟪dw s, f lam s (x_lam s) (v_lam s) - f lamBar s (x s) (v s)⟫_ℝ) s := by
    intro s hs
    have hdw_d : HasDerivAt dw (f lam s (x_lam s) (v_lam s) - f lamBar s (x s) (v s)) s :=
      (hvl_der s hs).sub (hv_der s hs)
    have hinner := (hdw_d.inner ℝ hdw_d).congr_deriv (by
      rw [real_inner_comm (dw s) (f lam s (x_lam s) (v_lam s) - f lamBar s (x s) (v s)),
        ← two_mul])
    refine hinner.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    exact (real_inner_self_eq_norm_sq (dw u)).symm
  have hφ_deriv_bound : ∀ s ∈ Ioo 0 T,
      2 * ⟪dw s, f lam s (x_lam s) (v_lam s) - f lamBar s (x s) (v s)⟫_ℝ ≤
        2 * L * φ s + 2 * L * ‖dw s‖ * ‖w s‖ + 2 * L' * ‖lam - lamBar‖ * ‖dw s‖ := by
    intro s hs
    have hs_mem : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    have hcs := real_inner_le_norm (dw s)
      (f lam s (x_lam s) (v_lam s) - f lamBar s (x s) (v s))
    have htri : ‖f lam s (x_lam s) (v_lam s) - f lamBar s (x s) (v s)‖ ≤
        L * (‖w s‖ + ‖dw s‖) + L' * ‖lam - lamBar‖ := by
      calc ‖f lam s (x_lam s) (v_lam s) - f lamBar s (x s) (v s)‖
        _ = ‖(f lam s (x_lam s) (v_lam s) - f lam s (x s) (v s)) +
              (f lam s (x s) (v s) - f lamBar s (x s) (v s))‖ := by abel_nf
        _ ≤ ‖f lam s (x_lam s) (v_lam s) - f lam s (x s) (v s)‖ +
              ‖f lam s (x s) (v s) - f lamBar s (x s) (v s)‖ := norm_add_le _ _
        _ ≤ L * (‖w s‖ + ‖dw s‖) + L' * ‖lam - lamBar‖ :=
            add_le_add
              (hreg.2.1 lam hlam s hs_mem (x_lam s) (hxl_ball s hs_mem).1
                (x s) (hx_ball s hs_mem).1 (v_lam s) (hxl_ball s hs_mem).2
                (v s) (hx_ball s hs_mem).2)
              (hreg.2.2 lam hlam lamBar hlamBar s hs_mem
                (x s) (hx_ball s hs_mem).1 (v s) (hx_ball s hs_mem).2)
    have hmul : ⟪dw s, f lam s (x_lam s) (v_lam s) - f lamBar s (x s) (v s)⟫_ℝ ≤
        ‖dw s‖ * (L * (‖w s‖ + ‖dw s‖) + L' * ‖lam - lamBar‖) :=
      hcs.trans (mul_le_mul_of_nonneg_left htri (norm_nonneg _))
    dsimp only [φ]
    nlinarith [sq_nonneg ‖dw s‖, norm_nonneg (dw s)]
  let rhsDer : ℝ → ℝ := fun s ↦
    2 * L * φ s + 2 * L * ‖dw s‖ * (∫ u in 0..s, ‖dw u‖) + B * ‖dw s‖
  have hrhsDer_cont : ContinuousOn rhsDer (Icc 0 T) := by
    have hint_cont : ContinuousOn (fun s ↦ ∫ u in 0..s, ‖dw u‖) (Icc 0 T) :=
      uIcc_of_le hT.le ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le hT.le ▸ hdw_cont.norm.integrableOn_Icc)
    exact ((continuousOn_const.mul hφ_cont).add
      ((continuousOn_const.mul hdw_cont.norm).mul hint_cont)).add
      (continuousOn_const.mul hdw_cont.norm)
  have hφ_int_step1 : ∀ r ∈ Icc 0 T, φ r ≤ φ 0 + ∫ s in 0..r, rhsDer s := by
    intro r hr
    have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
    let Ψ : ℝ → ℝ := fun τ ↦ φ 0 + ∫ s in 0..τ, rhsDer s
    have hΨ_cont : ContinuousOn Ψ (Icc 0 r) :=
      (continuousOn_const (c := φ 0)).add
        (uIcc_of_le hr.1 ▸ intervalIntegral.continuousOn_primitive_interval
          (uIcc_of_le hr.1 ▸ (hrhsDer_cont.mono hsub).integrableOn_Icc))
    have hΨ_deriv : ∀ s ∈ Ioo 0 r, HasDerivAt Ψ (rhsDer s) s := by
      intro s hs
      have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le hr.2⟩
      exact (intervalIntegral.integral_hasDerivAt_right
        ((hrhsDer_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr hT.le)
          (Ioo_subset_Icc_self hs_oo))).intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hrhsDer_cont.mono Ioo_subset_Icc_self) s hs_oo)
        ((hrhsDer_cont.mono Ioo_subset_Icc_self).continuousAt
          (Ioo_mem_nhds hs_oo.1 hs_oo.2))).const_add (φ 0)
    have hdiff_anti : AntitoneOn (fun τ ↦ φ τ - Ψ τ) (Icc 0 r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
        ((hφ_cont.mono hsub).sub hΨ_cont) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact ((hφ_deriv s ⟨hs.1, hs.2.trans_le hr.2⟩).sub
          (hΨ_deriv s hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs_oo : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le hr.2⟩
        have hs_mem : s ∈ Icc 0 T := Ioo_subset_Icc_self hs_oo
        change deriv (φ - Ψ) s ≤ 0
        rw [((hφ_deriv s hs_oo).sub (hΨ_deriv s hs)).deriv]
        have hb1 := hφ_deriv_bound s hs_oo
        have hb2 := hw_int_bound s hs_mem
        have hb3 : 2 * L * ‖dw s‖ * ‖w s‖ ≤
            2 * L * ‖dw s‖ * (‖x₀_lam - x₀‖ + ∫ u in 0..s, ‖dw u‖) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
        dsimp only [rhsDer, B]
        linarith
    have hle0 := hdiff_anti (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1) hr.1
    simp only [Ψ, intervalIntegral.integral_same, add_zero, sub_self] at hle0
    linarith
  have hdouble_int : ∀ r ∈ Icc 0 T,
      (∫ s in 0..r, ‖dw s‖ * (∫ u in 0..s, ‖dw u‖)) ≤ (T / 2) * ∫ s in 0..r, φ s := by
    intro r hr
    let dwExt : ℝ → H := fun u ↦ dw (Set.projIcc 0 T hT.le u)
    have hdwExt_cont : Continuous dwExt :=
      hdw_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT.le)))
        fun u ↦ (Set.projIcc 0 T hT.le u).2
    have hdwExt_eq : ∀ u ∈ Icc 0 T, dwExt u = dw u := fun u hu ↦ by
      simp [dwExt, Set.projIcc_of_mem hT.le hu]
    let W : ℝ → ℝ := fun s ↦ ∫ u in 0..s, ‖dwExt u‖
    have hW_der : ∀ s : ℝ, HasDerivAt W ‖dwExt s‖ s := fun s ↦
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_norm.comp hdwExt_cont).intervalIntegrable _ _)
        ((continuous_norm.comp hdwExt_cont).stronglyMeasurableAtFilter _ _)
        ((continuous_norm.comp hdwExt_cont).continuousAt)
    have hW_c1 : ContDiffOn ℝ 1 W (Icc 0 T) :=
      (contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hW_der s).differentiableAt,
        (continuous_norm.comp hdwExt_cont).congr fun s ↦ ((hW_der s).deriv).symm⟩).contDiffOn
    have hW0 : W 0 = 0 := by simp [W]
    have hlem1 := integral_norm_mul_norm_deriv_le hW_c1 hW0 hr
    have hW_eq_Icc : ∀ s ∈ Icc 0 T, W s = ∫ u in 0..s, ‖dw u‖ := by
      intro s hs
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hs.1] at hu
      rw [hdwExt_eq u ⟨hu.1, hu.2.trans hs.2⟩]
    have hlhs_eq : (∫ s in 0..r, ‖W s‖ * ‖deriv W s‖) =
        ∫ s in 0..r, ‖dw s‖ * (∫ u in 0..s, ‖dw u‖) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      have hs_mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
      have hW_nn : 0 ≤ W s := by
        rw [hW_eq_Icc s hs_mem]
        exact intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ norm_nonneg _
      rw [(hW_der s).deriv, Real.norm_of_nonneg hW_nn, norm_norm, hdwExt_eq s hs_mem,
        hW_eq_Icc s hs_mem, mul_comm]
    have hrhs_eq : (∫ s in 0..r, ‖deriv W s‖ ^ 2) = ∫ s in 0..r, φ s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      have hs_mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
      rw [(hW_der s).deriv, norm_norm, hdwExt_eq s hs_mem]
    rw [hlhs_eq, hrhs_eq] at hlem1
    have hint_nn : 0 ≤ ∫ s in 0..r, φ s :=
      intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ sq_nonneg _
    exact hlem1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr.2 zero_le_two)
      hint_nn)
  have hperov_hyp : ∀ r ∈ Icc 0 T,
      φ r ≤ φ 0 + ∫ s in 0..r, (M * φ s + B * φ s ^ ((1 : ℝ) / 2)) := by
    intro r hr
    have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
    have hi1 : IntervalIntegrable (fun s ↦ 2 * L * φ s) volume 0 r :=
      ((continuousOn_const.mul (hφ_cont.mono hsub)).intervalIntegrable_of_Icc hr.1)
    have hint_cont : ContinuousOn (fun s ↦ ∫ u in 0..s, ‖dw u‖) (Icc 0 r) :=
      (uIcc_of_le hT.le ▸ intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le hT.le ▸ hdw_cont.norm.integrableOn_Icc)).mono hsub
    have hi2 : IntervalIntegrable (fun s ↦ 2 * L * ‖dw s‖ * (∫ u in 0..s, ‖dw u‖)) volume 0 r :=
      (((continuousOn_const.mul (hdw_cont.norm.mono hsub)).mul hint_cont).intervalIntegrable_of_Icc
        hr.1)
    have hi3 : IntervalIntegrable (fun s ↦ B * ‖dw s‖) volume 0 r :=
      ((continuousOn_const.mul (hdw_cont.norm.mono hsub)).intervalIntegrable_of_Icc hr.1)
    have hsplit : (∫ s in 0..r, rhsDer s) =
        2 * L * (∫ s in 0..r, φ s) +
          2 * L * (∫ s in 0..r, ‖dw s‖ * (∫ u in 0..s, ‖dw u‖)) +
          B * (∫ s in 0..r, ‖dw s‖) := by
      dsimp only [rhsDer]
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hmul_assoc : (∫ s in 0..r, 2 * L * ‖dw s‖ * (∫ u in 0..s, ‖dw u‖)) =
          2 * L * ∫ s in 0..r, ‖dw s‖ * (∫ u in 0..s, ‖dw u‖) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [hmul_assoc]
    have hi_a : IntervalIntegrable (fun s ↦ M * φ s) volume 0 r :=
      (continuousOn_const.mul (hφ_cont.mono hsub)).intervalIntegrable_of_Icc hr.1
    have hi_b : IntervalIntegrable (fun s ↦ B * φ s ^ ((1 : ℝ) / 2)) volume 0 r :=
      (continuousOn_const.mul
        ((hφ_cont.mono hsub).rpow_const fun _ _ ↦ Or.inr (by norm_num))).intervalIntegrable_of_Icc
        hr.1
    have hrhs_split : (∫ s in 0..r, (M * φ s + B * φ s ^ ((1 : ℝ) / 2))) =
        M * (∫ s in 0..r, φ s) + B * (∫ s in 0..r, ‖dw s‖) := by
      rw [intervalIntegral.integral_add hi_a hi_b,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      congr 2
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [φ]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
    have hstep := hφ_int_step1 r hr
    rw [hsplit] at hstep
    rw [hrhs_split]
    have hdbl := hdouble_int r hr
    have hM_eq : M * (∫ s in 0..r, φ s) =
        2 * L * (∫ s in 0..r, φ s) + 2 * L * ((T / 2) * ∫ s in 0..r, φ s) := by
      dsimp only [M]; ring
    nlinarith
  have hB_nn : ∀ s ∈ Icc 0 T, 0 ≤ B := fun _ _ ↦ by dsimp only [B]; positivity
  have hperov := perov_inequality hT.le (sq_nonneg _) (by norm_num) (by norm_num)
    hφ_cont (fun _ _ ↦ sq_nonneg _) continuousOn_const (fun _ _ ↦ hM.le)
    continuousOn_const hB_nn hperov_hyp t ht
  have h1α : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h1α_inv : ((1 : ℝ) - 1 / 2)⁻¹ = 2 := by norm_num
  rw [h1α_inv, h1α] at hperov
  have hφ0 : φ 0 ^ ((1 : ℝ) / 2) = ‖v₀_lam - v₀‖ := by
    dsimp only [φ, dw]
    rw [hsol_lam.2.2.2.1, hsol.2.2.2.1, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have hint_a : (∫ _ in (0 : ℝ)..t, M) = M * t := by simp [mul_comm]
  have hint_b : (∫ s in (0 : ℝ)..t, B * Real.exp ((1 / 2 : ℝ) * ∫ _ in s..t, M)) =
      (2 * B / M) * (Real.exp (M * t / 2) - 1) := by
    have heq : (fun s ↦ B * Real.exp ((1 / 2 : ℝ) * ∫ _ in s..t, M)) =
        fun s ↦ (B * Real.exp (M * t / 2)) * Real.exp (-(M / 2) * s) := by
      funext s
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      calc B * Real.exp (1 / 2 * ((t - s) * M))
        _ = B * Real.exp (M * t / 2 + (-(M / 2) * s)) := by congr 2; ring
        _ = (B * Real.exp (M * t / 2)) * Real.exp (-(M / 2) * s) := by
            rw [Real.exp_add, ← mul_assoc]
    rw [heq, intervalIntegral.integral_const_mul,
      integral_exp_mul_const (by linarith : -(M / 2) ≠ 0)]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hM.ne']
    have hexp_cancel : Real.exp (M * t / 2) * Real.exp (-(M * t / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc -(B * Real.exp (M * t / 2) * (Real.exp (-(M * t / 2)) - 1))
      _ = B * Real.exp (M * t / 2) - B * (Real.exp (M * t / 2) * Real.exp (-(M * t / 2))) := by
          ring
      _ = B * (Real.exp (M * t / 2) - 1) := by rw [hexp_cancel]; ring
  rw [hφ0, hint_a, hint_b] at hperov
  have hsqrt := Real.sqrt_le_sqrt hperov
  have hφt_sqrt : Real.sqrt (φ t) = ‖v_lam t - v t‖ :=
    Real.sqrt_sq (norm_nonneg _)
  have hbase_nn : 0 ≤ ‖v₀_lam - v₀‖ * Real.exp (M * t / 2) +
      (2 * (L * ‖x₀_lam - x₀‖ + L' * ‖lam - lamBar‖) / M) *
        (Real.exp (M * t / 2) - 1) := by
    have hexp1 : 1 ≤ Real.exp (M * t / 2) := Real.one_le_exp (by positivity [ht.1])
    have hcoeff_nn : 0 ≤ 2 * (L * ‖x₀_lam - x₀‖ + L' * ‖lam - lamBar‖) / M := by
      positivity
    nlinarith [norm_nonneg (v₀_lam - v₀), Real.exp_nonneg (M * t / 2)]
  have hbase_eq : ‖v₀_lam - v₀‖ * Real.exp (1 / 2 * (M * t)) + 1 / 2 *
      ((2 * B / M) * (Real.exp (M * t / 2) - 1)) =
      ‖v₀_lam - v₀‖ * Real.exp (M * t / 2) +
        (2 * (L * ‖x₀_lam - x₀‖ + L' * ‖lam - lamBar‖) / M) *
          (Real.exp (M * t / 2) - 1) := by
    dsimp only [B]
    have hexp_arg : 1 / 2 * (M * t) = M * t / 2 := by ring
    rw [hexp_arg]
    field_simp [hM.ne']
  rw [hφt_sqrt, hbase_eq, Real.rpow_two] at hsqrt
  exact hsqrt.trans_eq (Real.sqrt_sq hbase_nn)

/-- **Theorem 3.1 (`\label{main-th}`, `\eqref{estip}` in `ME-Stability_of_ODE.tex`, lines 283–300):
Quantitative Lipschitz stability for second-order parametric Cauchy problems**.
Under continuity and uniform Lipschitz conditions `(1)–(3)` on `[0, T] × B(x₀, r) × B(v₀, r)`
with constants `L, L' > 0` and `M = L * (2 + T)`, any strong solutions `(x_λ, v_λ)` and `(x, v)`
remaining in `B(x₀, r) × B(v₀, r)` on `[0, T]` satisfy, for every `t ∈ [0, T]`,
`‖x_λ(t) - x(t)‖ ≤`
`(1 + L (2 / M) ((2 / M) (exp(M t / 2) - 1) - t)) ‖x₀_λ - x₀‖ +`
`(2 / M) (exp(M t / 2) - 1) ‖v₀_λ - v₀‖ +`
`L' (2 / M) ((2 / M) (exp(M t / 2) - 1) - t) ‖λ - λ̄‖`. -/
theorem secondOrder_parametric_lipschitz_stability
    {f : Λ → ℝ → H → H → H} {V : Set Λ} {T r L L' : ℝ}
    {x₀ v₀ x₀_lam v₀_lam : H} {lamBar lam : Λ}
    (hT : 0 < T) (hL : 0 < L) (hL' : 0 < L')
    (hreg : IsParametricSecondOrderRegular f V T x₀ v₀ r L L')
    (hlamBar : lamBar ∈ V) (hlam : lam ∈ V)
    {x v x_lam v_lam : ℝ → H}
    (hsol : IsSecondOrderSol (f lamBar) T x₀ v₀ x v)
    (hsol_lam : IsSecondOrderSol (f lam) T x₀_lam v₀_lam x_lam v_lam)
    (hx_ball : ∀ t ∈ Icc 0 T, x t ∈ Metric.ball x₀ r ∧ v t ∈ Metric.ball v₀ r)
    (hxl_ball : ∀ t ∈ Icc 0 T, x_lam t ∈ Metric.ball x₀ r ∧ v_lam t ∈ Metric.ball v₀ r) :
    let M := L * (2 + T)
    ∀ t ∈ Icc 0 T, ‖x_lam t - x t‖ ≤
      (1 + L * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t)) * ‖x₀_lam - x₀‖ +
        (2 / M) * (Real.exp (M * t / 2) - 1) * ‖v₀_lam - v₀‖ +
        L' * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t) * ‖lam - lamBar‖ := by
  intro M t ht
  have hM : 0 < M := mul_pos hL (by linarith)
  have hvel := velocity_parametric_lipschitz_stability hT hL hL' hreg hlamBar hlam
    hsol hsol_lam hx_ball hxl_ball
  let w : ℝ → H := fun s ↦ x_lam s - x s
  let dw : ℝ → H := fun s ↦ v_lam s - v s
  have hdw_cont : ContinuousOn dw (Icc 0 T) :=
    (uIcc_of_le hT.le ▸ hsol_lam.2.1.continuousOn').sub
      (uIcc_of_le hT.le ▸ hsol.2.1.continuousOn')
  have hw_int_bound : ‖w t‖ ≤ ‖x₀_lam - x₀‖ + ∫ s in 0..t, ‖dw s‖ := by
    have hw_ac : AbsolutelyContinuousOnInterval w 0 T := hsol_lam.1.sub hsol.1
    have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT.le hdw_cont.integrableOn_Icc).mp ⟨hw_ac, by
        filter_upwards [hsol_lam.2.2.2.2.1, hsol.2.2.2.2.1] with u hu1 hu2
        exact hu1.sub hu2⟩ t ht
    have hw0 : w 0 = x₀_lam - x₀ := by simp [w, hsol_lam.2.2.1, hsol.2.2.1]
    rw [hftc, hw0]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm ht.1))
  let C₀ : ℝ := 2 * (L * ‖x₀_lam - x₀‖ + L' * ‖lam - lamBar‖) / M
  let rhsVel : ℝ → ℝ :=
    fun s ↦ ‖v₀_lam - v₀‖ * Real.exp (M * s / 2) + C₀ * (Real.exp (M * s / 2) - 1)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hint_mono : (∫ s in 0..t, ‖dw s‖) ≤ ∫ s in 0..t, rhsVel s := by
    refine intervalIntegral.integral_mono_on ht.1
      ((hdw_cont.norm.mono hsub).intervalIntegrable_of_Icc ht.1)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc ht.1) ?_
    intro s hs
    exact hvel s (hsub hs)
  have hint_exp : (∫ s in 0..t, Real.exp (M * s / 2)) = (2 / M) * (Real.exp (M * t / 2) - 1) := by
    have heq : (fun s ↦ Real.exp (M * s / 2)) = fun s ↦ Real.exp ((M / 2) * s) := by
      funext s; congr 1; ring
    rw [heq, integral_exp_mul_const (by linarith : M / 2 ≠ 0)]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hM.ne']
  have hint_rhs : (∫ s in 0..t, rhsVel s) =
      (2 / M) * (Real.exp (M * t / 2) - 1) * ‖v₀_lam - v₀‖ +
        C₀ * ((2 / M) * (Real.exp (M * t / 2) - 1) - t) := by
    dsimp only [rhsVel]
    have hi1 : IntervalIntegrable (fun s ↦ ‖v₀_lam - v₀‖ * Real.exp (M * s / 2)) volume 0 t :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc ht.1
    have hi2 : IntervalIntegrable (fun s ↦ C₀ * (Real.exp (M * s / 2) - 1)) volume 0 t :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc ht.1
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc ht.1)
        intervalIntegrable_const,
      hint_exp, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    ring
  have halg : ‖x₀_lam - x₀‖ + ((2 / M) * (Real.exp (M * t / 2) - 1) * ‖v₀_lam - v₀‖ +
      C₀ * ((2 / M) * (Real.exp (M * t / 2) - 1) - t)) =
      (1 + L * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t)) * ‖x₀_lam - x₀‖ +
        (2 / M) * (Real.exp (M * t / 2) - 1) * ‖v₀_lam - v₀‖ +
        L' * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t) * ‖lam - lamBar‖ := by
    dsimp only [C₀]
    ring
  linarith

/-- Specialization of Theorem 3.1 to finite-dimensional Euclidean spaces
`EuclideanSpace ℝ (Fin n)`. -/
theorem secondOrder_parametric_lipschitz_stability_euclidean {n : ℕ}
    {f : Λ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : Set Λ} {T r L L' : ℝ}
    {x₀ v₀ x₀_lam v₀_lam : EuclideanSpace ℝ (Fin n)} {lamBar lam : Λ}
    (hT : 0 < T) (hL : 0 < L) (hL' : 0 < L')
    (hreg : IsParametricSecondOrderRegular f V T x₀ v₀ r L L')
    (hlamBar : lamBar ∈ V) (hlam : lam ∈ V)
    {x v x_lam v_lam : ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsSecondOrderSol (f lamBar) T x₀ v₀ x v)
    (hsol_lam : IsSecondOrderSol (f lam) T x₀_lam v₀_lam x_lam v_lam)
    (hx_ball : ∀ t ∈ Icc 0 T, x t ∈ Metric.ball x₀ r ∧ v t ∈ Metric.ball v₀ r)
    (hxl_ball : ∀ t ∈ Icc 0 T, x_lam t ∈ Metric.ball x₀ r ∧ v_lam t ∈ Metric.ball v₀ r) :
    let M := L * (2 + T)
    ∀ t ∈ Icc 0 T, ‖x_lam t - x t‖ ≤
      (1 + L * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t)) * ‖x₀_lam - x₀‖ +
        (2 / M) * (Real.exp (M * t / 2) - 1) * ‖v₀_lam - v₀‖ +
        L' * (2 / M) * ((2 / M) * (Real.exp (M * t / 2) - 1) - t) * ‖lam - lamBar‖ :=
  secondOrder_parametric_lipschitz_stability hT hL hL' hreg hlamBar hlam
    hsol hsol_lam hx_ball hxl_ball

end ParametricStability

end Papers.arxiv_2401_11593
