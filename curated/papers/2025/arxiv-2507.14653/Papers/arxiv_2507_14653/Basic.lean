module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luan Yang, Jingdong Zhang, Qunxi Zhu, Wei
   Lin, "Neural Event-Triggered Control with Optimal Scheduling", arXiv:2507.14653,
   https://arxiv.org/abs/2507.14653. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.LyapunovComparison
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Background Dynamics, Lyapunov Stability, and Event-Triggered Decay

Foundational definitions and stability results from Sections 2 and 3 of Luan Yang, Jingdong Zhang,
Qunxi Zhu, and Wei Lin, *Neural Event-Triggered Control with Optimal Scheduling*
(`arXiv:2507.14653`), formalized under standard Lean axioms.

## Main declarations

* `controlledField`, `controlledField_lipschitzOnWith`, `controlledField_locallyLipschitzOn`
* `exp_decay_of_lyapunov_le`, `exp_decay_of_isGlobalForwardODESol`,
  `tendsto_zero_of_lyapunov_le`, `forall_ne_zero_of_locallyLipschitzOn`,
  `limsup_log_norm_div_le_of_lyapunov_le`, `limsup_log_norm_div_le_of_locallyLipschitz`,
  `not_strict_lyapunov_lt_at_origin`
* `errorState`, `augmentedError`, `etcStepField`, `etcSwitchTrajectory`
* `firstTriggerTime`, `firstTriggerTime_shift`, `IsTriggeredSchedule`, `HasMinInterEventTime`,
  `etcScheduleObjective`, `etcScheduleObjectiveOn`
* `eventFunc1`, `inner_gradient_le_one_sub_sigma_mul`, `lyapunov_exp_decay_etc_of_eventFunc1`,
  `exp_decay_etc_of_eventFunc1`, `tendsto_zero_etc_of_isClassK`, `tendsto_zero_etc_of_eventFunc1`,
  `etcSwitchTrajectory_exp_decay_of_eventFunc1`,
  `etcSwitchTrajectory_exp_decay_of_isTriggeredSchedule`
* `erratum1_counterexample_fin1`, `isTriggeredSchedule_linear_witness`,
  `etcSwitchTrajectory_eventFunc1_witness_fin2`

## Source correspondence

* Section 2.1, Eq. (1): `controlledField`.
* Section 2.1, Theorem 2.1: `exp_decay_of_lyapunov_le`, `tendsto_zero_of_lyapunov_le`,
  `limsup_log_norm_div_le_of_lyapunov_le`, `limsup_log_norm_div_le_of_locallyLipschitz`.
* Section 2.2, Event-triggered Control & Eq. (2): `firstTriggerTime`,
  `IsTriggeredSchedule`, `HasMinInterEventTime`, `etcScheduleObjective`,
  `etcScheduleObjectiveOn`.
* Section 3, Closed-loop controlled dynamics: `errorState`, `augmentedError`, `etcStepField`,
  `etcSwitchTrajectory`, `etcSwitchTrajectory_augmented_hasDerivWithinAt`.
* Section 3, Eqs. (3)–(4) & Section 3.1 time-shift
  invariance: `eventFunc1`, `firstTriggerTime_shift`, `inner_gradient_le_one_sub_sigma_mul`,
  `exp_decay_etc_of_eventFunc1`, `etcSwitchTrajectory_exp_decay_of_eventFunc1`.

## Formalization Notes

* Section 2.1: condition (iii) in the source preprint states the strict
  inequality $\mathcal{L}_{\mathbf{f}_{\mathbf{u}}} V < -\delta V$ on an open domain $\mathcal{D}$
  containing $\mathbf{0}$, together with $V(\mathbf{0}) = 0$ and
  $V(\mathbf{x}) \ge c \|\mathbf{x}\|^p$. Since $\mathbf{0}$ is a local minimum of $V$,
  $\nabla V(\mathbf{0}) = \mathbf{0}$, so both sides vanish at $\mathbf{0}$ and strict `<`
  cannot hold (`not_strict_lyapunov_lt_at_origin`, `erratum1_counterexample_fin1`). On a proper
  open set $\mathcal{D} \subsetneq \mathbb{R}^d$, exponential decay also requires the trajectory
  to remain in $\mathcal{D}$ for all $t \ge t_0$. The repaired statements use $\le$ and assume
  $x(t) \in \mathcal{D}$ for $t \ge t_0$.
-/

public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_14653

/-! ## 1. Closed-Loop Vector Field and Repaired Lyapunov Decay -/

section ControlledField

/-- Closed-loop feedback vector field `f_u(x) = f x (u x)`. -/
@[expose, nolint defsWithUnderscore]
def controlledField {E U : Type*} (f : E → U → E) (u : E → U) (x : E) : E := f x (u x)
lemma controlledField_def {E U : Type*} (f : E → U → E) (u : E → U) (x : E) :
    controlledField f u x = f x (u x) := rfl
@[simp, grind =]
theorem controlledField_apply {E U : Type*} (f : E → U → E) (u : E → U) (x : E) :
    controlledField f u x = f x (u x) := rfl

/-- If `f` is Lipschitz in `(x, u)` with constant `lf` and `u` is `lu`-Lipschitz on `D`, then
`controlledField f u` is `(lf * (1 + lu))`-Lipschitz on `D`. -/
theorem controlledField_lipschitzOnWith {E U : Type*} [PseudoMetricSpace E] [PseudoMetricSpace U]
    {f : E → U → E} {u : E → U} {D : Set E} {lf lu : ℝ≥0}
    (hf : ∀ x' u' x u_, dist (f x' u') (f x u_) ≤ lf * (dist x' x + dist u' u_))
    (hu : LipschitzOnWith lu u D) :
    LipschitzOnWith (lf * (1 + lu)) (controlledField f u) D := by
  refine LipschitzOnWith.of_dist_le_mul fun x' hx' x hx ↦ ?_
  have h1 := hf x' (u x') x (u x)
  have h2 : dist (u x') (u x) ≤ lu * dist x' x := hu.dist_le_mul x' hx' x hx
  push_cast
  calc dist (controlledField f u x') (controlledField f u x)
      = dist (f x' (u x')) (f x (u x)) := rfl
    _ ≤ (lf : ℝ) * (dist x' x + dist (u x') (u x)) := h1
    _ ≤ (lf : ℝ) * (dist x' x + (lu : ℝ) * dist x' x) := by gcongr
    _ = ((lf : ℝ) * (1 + (lu : ℝ))) * dist x' x := by ring

/-- If `f` is Lipschitz in `(x, u)` and `u` is locally Lipschitz on `D`, then
`controlledField f u` is locally Lipschitz on `D`. -/
theorem controlledField_locallyLipschitzOn {E U : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace U] {f : E → U → E} {u : E → U} {D : Set E} {lf : ℝ≥0}
    (hf : ∀ x' u' x u_, dist (f x' u') (f x u_) ≤ lf * (dist x' x + dist u' u_))
    (hu : LocallyLipschitzOn D u) :
    LocallyLipschitzOn D (controlledField f u) := fun _ hx ↦ by
  obtain ⟨K, t, ht, hlip⟩ := hu hx
  exact ⟨lf * (1 + K), t, ht, controlledField_lipschitzOnWith hf hlip⟩

end ControlledField

section LyapunovStability

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasDerivWithinAt_comp_gradient {V : E → ℝ} {x v : ℝ → E} {D : Set E}
    (hD : IsOpen D) (hV : DifferentiableOn ℝ V D) {t : ℝ} (hxD : x t ∈ D)
    (hx : HasDerivWithinAt x (v t) (Ici t) t) :
    HasDerivWithinAt (V ∘ x) ⟪gradient V (x t), v t⟫ (Ici t) t := by
  have hg : HasFDerivAt V (InnerProductSpace.toDual ℝ E (gradient V (x t))) (x t) :=
    (hV.differentiableAt (hD.mem_nhds hxD)).hasGradientAt.hasFDerivAt
  exact (hg.comp_hasDerivWithinAt t hx).congr_deriv InnerProductSpace.toDual_apply_apply

private lemma norm_le_of_pow_le_exp {E' : Type*} [SeminormedAddCommGroup E'] {z z₀ : E'}
    {V_z V_z₀ c p μ Δ : ℝ} (hc : 0 < c) (hp : 0 < p) (hlow : c * ‖z‖ ^ p ≤ V_z)
    (hlow₀ : c * ‖z₀‖ ^ p ≤ V_z₀) (hdec : V_z ≤ V_z₀ * Real.exp (-μ * Δ)) :
    ‖z‖ ≤ (V_z₀ / c) ^ ((1 : ℝ) / p) * Real.exp (-(μ / p) * Δ) := by
  have hV₀_nn : 0 ≤ V_z₀ :=
    le_trans (mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg _) _)) hlow₀
  have hpow_le : ‖z‖ ^ p ≤ (V_z₀ / c) * Real.exp (-μ * Δ) := by
    calc ‖z‖ ^ p = (c * ‖z‖ ^ p) / c := by field_simp [hc.ne']
      _ ≤ (V_z₀ * Real.exp (-μ * Δ)) / c := div_le_div_of_nonneg_right (hlow.trans hdec) hc.le
      _ = (V_z₀ / c) * Real.exp (-μ * Δ) := by ring
  have hrpow :=
    Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le (one_div_pos.mpr hp).le
  have hlhs : (‖z‖ ^ p) ^ ((1 : ℝ) / p) = ‖z‖ := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  have hrhs : ((V_z₀ / c) * Real.exp (-μ * Δ)) ^ ((1 : ℝ) / p) =
      (V_z₀ / c) ^ ((1 : ℝ) / p) * Real.exp (-(μ / p) * Δ) := by
    rw [Real.mul_rpow (div_nonneg hV₀_nn hc.le) (Real.exp_pos _).le,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 2; ring
  rw [hlhs, hrhs] at hrpow; exact hrpow

private lemma tendsto_mul_exp_neg_atTop (C r t₀ : ℝ) (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ C * Real.exp (-r * (t - t₀))) atTop (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + t₀, fun _ h ↦ by linarith⟩
  have harg : Tendsto (fun t : ℝ ↦ -r * (t - t₀)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) hsub
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul C

/-- **Repaired Lyapunov exponential decay theorem**: if `V` is differentiable on open `D`,
coercive via `c * ‖z‖ ^ p ≤ V z` (`0 < c`, `0 < p`), and satisfies `⟪∇V z, f z (u z)⟫ ≤ -δ * V z`
on `D`, then any continuous trajectory remaining in `D` for `t ≥ t₀` decays exponentially. -/
theorem exp_decay_of_lyapunov_le {D : Set E} (hD : IsOpen D) {f : E → U → E} {u : E → U}
    {V : E → ℝ} {c p δ t₀ : ℝ} (hc : 0 < c) (hp : 0 < p) (hV : DifferentiableOn ℝ V D)
    (hVlow : ∀ z ∈ D, c * ‖z‖ ^ p ≤ V z) (hVdec : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -δ * V z)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ t ≥ t₀, HasDerivWithinAt x (f (x t) (u (x t))) (Ici t) t) :
    ∀ t ≥ t₀, V (x t) ≤ V (x t₀) * Real.exp (-δ * (t - t₀)) ∧
      ‖x t‖ ≤ (V (x t₀) / c) ^ ((1 : ℝ) / p) * Real.exp (-(δ / p) * (t - t₀)) := by
  have hV_cont : ContinuousOn (V ∘ x) (Ici t₀) := hV.continuousOn.comp hx_cont fun t ht ↦ hxD t ht
  have hVd : ∀ s ∈ Ici t₀, HasDerivWithinAt (V ∘ x) ⟪gradient V (x s), f (x s) (u (x s))⟫
      (Ici s) s := fun s hs ↦
    hasDerivWithinAt_comp_gradient (v := fun r ↦ f (x r) (u (x r))) hD hV (hxD s hs) (hx s hs)
  intro t ht
  have hVt : V (x t) ≤ V (x t₀) * Real.exp (-δ * (t - t₀)) :=
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hVd
      (fun s hs ↦ hVdec (x s) (hxD s hs)) ht
  exact ⟨hVt, norm_le_of_pow_le_exp hc hp (hVlow (x t) (hxD t ht))
    (hVlow (x t₀) (hxD t₀ le_rfl)) hVt⟩

/-- Specialization of `exp_decay_of_lyapunov_le` to an `ODE.IsGlobalForwardODESol` at `t₀ = 0`. -/
theorem exp_decay_of_isGlobalForwardODESol {D : Set E} (hD : IsOpen D) {f : E → U → E}
    {u : E → U} {V : E → ℝ} {c p δ : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hV : DifferentiableOn ℝ V D) (hVlow : ∀ z ∈ D, c * ‖z‖ ^ p ≤ V z)
    (hVdec : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -δ * V z) {x₀ : E} {x : ℝ → E}
    (hx : ODE.IsGlobalForwardODESol (controlledField f u) D x₀ x) :
    ∀ t ≥ (0 : ℝ), V (x t) ≤ V x₀ * Real.exp (-δ * t) ∧
      ‖x t‖ ≤ (V x₀ / c) ^ ((1 : ℝ) / p) * Real.exp (-(δ / p) * t) := by
  have hdec := exp_decay_of_lyapunov_le hD hc hp hV hVlow hVdec hx.continuousOn
    (fun t ht ↦ hx.mem_domain ht) (fun t ht ↦ by
      simpa only [controlledField_apply] using hx.hasDerivWithinAt_Ici ht)
  intro t ht; simpa only [hx.apply_zero, sub_zero] using hdec t ht

/-- Asymptotic convergence `x t → 0` under `exp_decay_of_lyapunov_le` when `0 < δ`. -/
theorem tendsto_zero_of_lyapunov_le {D : Set E} (hD : IsOpen D) {f : E → U → E} {u : E → U}
    {V : E → ℝ} {c p δ t₀ : ℝ} (hc : 0 < c) (hp : 0 < p) (hδ : 0 < δ)
    (hV : DifferentiableOn ℝ V D) (hVlow : ∀ z ∈ D, c * ‖z‖ ^ p ≤ V z)
    (hVdec : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -δ * V z) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ t ≥ t₀, HasDerivWithinAt x (f (x t) (u (x t))) (Ici t) t) :
    Tendsto x atTop (𝓝 0) := by
  have hdec := exp_decay_of_lyapunov_le hD hc hp hV hVlow hVdec hx_cont hxD hx
  have hbound := tendsto_mul_exp_neg_atTop ((V (x t₀) / c) ^ ((1 : ℝ) / p)) (δ / p) t₀
    (div_pos hδ hp)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [eventually_ge_atTop t₀] with t ht; exact (hdec t ht).2

/-- **Trajectory nonvanishing from local Lipschitz uniqueness**: if `v` is locally Lipschitz on
`D` with `v 0 = 0`, and `x` solves `x' = v (x t)` on `[t₀, ∞)` inside `D` with `x t₀ ≠ 0`, then
`x t ≠ 0` for all `t ≥ t₀`. -/
theorem forall_ne_zero_of_locallyLipschitzOn {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {v : E' → E'} {D : Set E'} {x : ℝ → E'} {t₀ : ℝ}
    (hv : LocallyLipschitzOn D v) (hv0 : v 0 = 0) (hx0 : x t₀ ≠ 0)
    (hxD : ∀ t ≥ t₀, x t ∈ D) (hx : ∀ t ≥ t₀, HasDerivWithinAt x (v (x t)) (Ici t₀) t) :
    ∀ t ≥ t₀, x t ≠ 0 := by
  intro t ht hxt
  let K : Set E' := x '' Icc t₀ t
  have hx_cont : ContinuousOn x (Icc t₀ t) :=
    fun s hs ↦ (hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hK_sub : K ⊆ D := by rintro _ ⟨s, hs, rfl⟩; exact hxD s hs.1
  obtain ⟨L, hL⟩ := (hv.mono hK_sub).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hx_cont)
  have h0K : (0 : E') ∈ K := ⟨t, ⟨ht, le_rfl⟩, hxt⟩
  have hderiv : ∀ s ∈ Icc t₀ t, HasDerivWithinAt x (v (x s)) (Icc t₀ t) s :=
    fun s hs ↦ (hx s hs.1).mono Icc_subset_Ici_self
  have hbound : ∀ s ∈ Icc t₀ t, ‖v (x s)‖ ≤ (L : ℝ) * ‖x s‖ := fun s hs ↦ by
    simpa only [hv0, dist_zero_right] using hL.dist_le_mul (x s) ⟨s, hs, rfl⟩ 0 h0K
  exact hx0 (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hderiv hbound
    ⟨ht, le_rfl⟩ hxt t₀ ⟨le_rfl, ht⟩)

/-- **Lyapunov exponential stability rate (`limsup`)**: under `exp_decay_of_lyapunov_le` and
trajectory nonvanishing `∀ t ≥ t₀, x t ≠ 0` (guarding `Real.log 0 = 0`),
`limsup_{t → ∞} (log ‖x t‖ / t) ≤ -(δ / p)`. -/
theorem limsup_log_norm_div_le_of_lyapunov_le {D : Set E} (hD : IsOpen D) {f : E → U → E}
    {u : E → U} {V : E → ℝ} {c p δ t₀ : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hV : DifferentiableOn ℝ V D) (hVlow : ∀ z ∈ D, c * ‖z‖ ^ p ≤ V z)
    (hVdec : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -δ * V z) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ t ≥ t₀, HasDerivWithinAt x (f (x t) (u (x t))) (Ici t) t)
    (hne : ∀ t ≥ t₀, x t ≠ 0) :
    Filter.limsup (fun t : ℝ ↦ ((Real.log ‖x t‖ / t : ℝ) : EReal)) Filter.atTop ≤
      (-(δ / p) : EReal) := by
  have hdec := exp_decay_of_lyapunov_le hD hc hp hV hVlow hVdec hx_cont hxD hx
  have hV0_pos : 0 < V (x t₀) := lt_of_lt_of_le
    (mul_pos hc (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne t₀ le_rfl)) p))
    (hVlow (x t₀) (hxD t₀ le_rfl))
  let M : ℝ := (V (x t₀) / c) ^ ((1 : ℝ) / p)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (div_pos hV0_pos hc) _
  let A : ℝ := Real.log M + (δ / p) * t₀
  have hle_ev : (fun t : ℝ ↦ ((Real.log ‖x t‖ / t : ℝ) : EReal)) ≤ᶠ[atTop]
      fun t : ℝ ↦ ((A / t - δ / p : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop (max t₀ 1)] with t ht
    have ht₀ : t₀ ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
    have hlog_t : Real.log ‖x t‖ ≤ A - (δ / p) * t := by
      have h1 := Real.log_le_log (norm_pos_iff.mpr (hne t ht₀)) (hdec t ht₀).2
      rw [Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      dsimp only [A]; linarith
    have hdiv : Real.log ‖x t‖ / t ≤ A / t - δ / p := by
      have h2 : (A - (δ / p) * t) / t = A / t - δ / p := by
        rw [sub_div, mul_div_cancel_right₀ _ ht_pos.ne']
      exact (div_le_div_of_nonneg_right hlog_t ht_pos.le).trans_eq h2
    exact EReal.coe_le_coe_iff.mpr hdiv
  have htend_real : Tendsto (fun t : ℝ ↦ A / t - δ / p) atTop (𝓝 (-(δ / p))) := by
    simpa only [zero_sub, id_eq] using
      ((tendsto_const_nhds (x := A)).div_atTop (tendsto_id (α := ℝ))).sub tendsto_const_nhds
  have htend_ereal : Tendsto (fun t : ℝ ↦ ((A / t - δ / p : ℝ) : EReal)) atTop
      (𝓝 ((-(δ / p) : ℝ) : EReal)) := EReal.tendsto_coe.mpr htend_real
  have hls := Filter.limsup_le_limsup hle_ev
  rwa [htend_ereal.limsup_eq, EReal.coe_neg, EReal.coe_div] at hls

/-- **Lyapunov exponential stability rate for locally Lipschitz systems**: derives nonvanishing
`∀ t ≥ t₀, x t ≠ 0` from local Lipschitz continuity on `D`, `f 0 (u 0) = 0`, and `x t₀ ≠ 0`. -/
theorem limsup_log_norm_div_le_of_locallyLipschitz {D : Set E} (hD : IsOpen D) {f : E → U → E}
    {u : E → U} {V : E → ℝ} {c p δ t₀ : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hf_loc : LocallyLipschitzOn D (controlledField f u)) (hf0 : f 0 (u 0) = 0)
    (hV : DifferentiableOn ℝ V D) (hVlow : ∀ z ∈ D, c * ‖z‖ ^ p ≤ V z)
    (hVdec : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -δ * V z) {x : ℝ → E}
    (hx0 : x t₀ ≠ 0) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ t ≥ t₀, HasDerivWithinAt x (f (x t) (u (x t))) (Ici t₀) t) :
    Filter.limsup (fun t : ℝ ↦ ((Real.log ‖x t‖ / t : ℝ) : EReal)) Filter.atTop ≤
      (-(δ / p) : EReal) := by
  have hne : ∀ t ≥ t₀, x t ≠ 0 :=
    forall_ne_zero_of_locallyLipschitzOn hf_loc (by simpa using hf0) hx0 hxD
      (fun t ht ↦ by simpa only [controlledField_apply] using hx t ht)
  exact limsup_log_norm_div_le_of_lyapunov_le hD hc hp hV hVlow hVdec
    (fun t ht ↦ (hx t ht).continuousWithinAt) hxD
    (fun t ht ↦ (hx t ht).mono (Ici_subset_Ici.mpr ht)) hne

/-- **Source erratum witness theorem**: if `D` is open with `0 ∈ D`, `V` is differentiable on
`D` with `V 0 = 0` and `0 ≤ V z` on `D`, then `gradient V 0 = 0`, so no `(f, u)` can satisfy
`⟪gradient V z, f z (u z)⟫ < -δ * V z` everywhere on `D`. -/
theorem not_strict_lyapunov_lt_at_origin {D : Set E} (hD : IsOpen D) (h0D : (0 : E) ∈ D)
    {V : E → ℝ} (hV0 : V 0 = 0) (hV : DifferentiableOn ℝ V D) (hVnn : ∀ z ∈ D, 0 ≤ V z)
    (f : E → U → E) (u : E → U) (δ : ℝ) :
    ¬ ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ < -δ * V z := by
  have hmin : IsLocalMin V 0 := by
    filter_upwards [hD.mem_nhds h0D] with z hz; rw [hV0]; exact hVnn z hz
  have hfderiv : HasFDerivAt V (InnerProductSpace.toDual ℝ E (gradient V 0)) 0 :=
    (hV.differentiableAt (hD.mem_nhds h0D)).hasGradientAt.hasFDerivAt
  have hgrad0 : gradient V 0 = 0 :=
    (InnerProductSpace.toDual ℝ E).injective (by simpa using hmin.hasFDerivAt_eq_zero hfderiv)
  intro hlt
  have h0 := hlt 0 h0D
  rw [hgrad0, inner_zero_left, hV0, mul_zero] at h0
  exact lt_irrefl 0 h0

end LyapunovStability

/-! ## 2. Augmented Event-Triggered Dynamics and Switched Trajectories -/

section EventTriggeredDynamics

/-- Sample-and-hold measurement error `e_k(t) = x (ts k) - x t` on `[ts k, ts (k + 1))`. -/
@[expose, nolint defsWithUnderscore]
def errorState {E : Type*} [Sub E] (x : ℝ → E) (ts : ℕ → ℝ) (k : ℕ) (t : ℝ) : E :=
  x (ts k) - x t
lemma errorState_def {E : Type*} [Sub E] (x : ℝ → E) (ts : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    errorState x ts k t = x (ts k) - x t := rfl
@[simp, grind =]
theorem errorState_apply {E : Type*} [Sub E] (x : ℝ → E) (ts : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    errorState x ts k t = x (ts k) - x t := rfl

/-- `errorState` vanishes at its sample time `ts k`. -/
theorem errorState_self {E : Type*} [AddGroup E] (x : ℝ → E) (ts : ℕ → ℝ) (k : ℕ) :
    errorState x ts k (ts k) = 0 := by simp

/-- Reconstructing the sampled state via `x t + errorState x ts k t = x (ts k)`. -/
theorem add_errorState {E : Type*} [AddCommGroup E] (x : ℝ → E) (ts : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    x t + errorState x ts k t = x (ts k) := by simp

/-- Right-hand derivative of `errorState x ts k` is the negation of the derivative of `x`. -/
theorem hasDerivWithinAt_errorState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {d : E} {ts : ℕ → ℝ} {k : ℕ} {t : ℝ}
    (hx : HasDerivWithinAt x d (Ici t) t) :
    HasDerivWithinAt (errorState x ts k) (-d) (Ici t) t := by
  change HasDerivWithinAt (fun u ↦ x (ts k) - x u) (-d) (Ici t) t
  exact (hasDerivWithinAt_const t (Ici t) (x (ts k))).sub hx |>.congr_deriv (by simp)

/-- Piecewise sample-and-hold error `e(t) = x (ts (ODE.gluedSwitchIndex ts t)) - x t`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def augmentedError {E : Type*} [Sub E] (x : ℝ → E) (ts : ℕ → ℝ) (t : ℝ) : E :=
  x (ts (ODE.gluedSwitchIndex ts t)) - x t
lemma augmentedError_def {E : Type*} [Sub E] (x : ℝ → E) (ts : ℕ → ℝ) (t : ℝ) :
    augmentedError x ts t = x (ts (ODE.gluedSwitchIndex ts t)) - x t := rfl
@[simp, grind =]
theorem augmentedError_apply {E : Type*} [Sub E] (x : ℝ → E) (ts : ℕ → ℝ) (t : ℝ) :
    augmentedError x ts t = x (ts (ODE.gluedSwitchIndex ts t)) - x t := rfl

/-- On `[ts k, ts (k + 1))` of a strictly increasing schedule, `augmentedError` equals
`x (ts k) - x t`. -/
theorem augmentedError_eq_of_mem_Ico {E : Type*} [Sub E] (x : ℝ → E) {ts : ℕ → ℝ}
    (hts_mono : StrictMono ts) {k : ℕ} {t : ℝ} (ht : t ∈ Ico (ts k) (ts (k + 1))) :
    augmentedError x ts t = x (ts k) - x t := by
  rw [augmentedError_apply, ODE.gluedSwitchIndex_eq hts_mono ht.1 ht.2]

/-- At each switching instant `ts k` of a strictly increasing schedule, `augmentedError` resets
to zero. -/
theorem augmentedError_at_schedule {E : Type*} [AddGroup E] (x : ℝ → E) {ts : ℕ → ℝ}
    (hts_mono : StrictMono ts) (k : ℕ) : augmentedError x ts (ts k) = 0 := by
  rw [augmentedError_apply, ODE.gluedSwitchIndex_eq hts_mono le_rfl (hts_mono (Nat.lt_succ_self k)),
    sub_self]

/-- Reconstructing the sampled state from `augmentedError` on `[ts k, ts (k + 1))`. -/
theorem add_augmentedError_eq {E : Type*} [AddCommGroup E] (x : ℝ → E) {ts : ℕ → ℝ}
    (hts_mono : StrictMono ts) {k : ℕ} {t : ℝ} (ht : t ∈ Ico (ts k) (ts (k + 1))) :
    x t + augmentedError x ts t = x (ts k) := by
  rw [augmentedError_eq_of_mem_Ico x hts_mono ht, add_sub_cancel]

/-- Right-hand derivative of `augmentedError x ts` on `[ts k, ts (k + 1))`. -/
theorem hasDerivWithinAt_augmentedError {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ → E} {d : E} {ts : ℕ → ℝ} (hts_mono : StrictMono ts) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico (ts k) (ts (k + 1))) (hx : HasDerivWithinAt x d (Ici t) t) :
    HasDerivWithinAt (augmentedError x ts) (-d) (Ici t) t := by
  have hev : errorState x ts k =ᶠ[𝓝[Ici t] t] augmentedError x ts := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with u hu htu
    rw [errorState_apply, augmentedError_eq_of_mem_Ico x hts_mono ⟨ht.1.trans htu, hu⟩]
  have heq : errorState x ts k t = augmentedError x ts t := by
    rw [errorState_apply, augmentedError_eq_of_mem_Ico x hts_mono ht]
  exact (hasDerivWithinAt_errorState hx).congr_of_eventuallyEq hev.symm heq.symm

/-- Frozen-controller vector field `y ↦ f y (u xHold)` for sample-and-hold segments. -/
@[expose, nolint defsWithUnderscore]
def etcStepField {E U : Type*} (f : E → U → E) (u : E → U) (xHold : E) (y : E) : E :=
  f y (u xHold)
lemma etcStepField_def {E U : Type*} (f : E → U → E) (u : E → U) (xHold y : E) :
    etcStepField f u xHold y = f y (u xHold) := rfl
@[simp, grind =]
theorem etcStepField_apply {E U : Type*} (f : E → U → E) (u : E → U) (xHold y : E) :
    etcStepField f u xHold y = f y (u xHold) := rfl

/-- Uniform Lipschitz continuity in the state argument makes `etcStepField f u xHold` globally
Lipschitz for every held state `xHold`. -/
theorem etcStepField_lipschitzWith {E U : Type*} [PseudoMetricSpace E] (f : E → U → E)
    (u : E → U) {K : ℝ≥0} (hf : ∀ u' : U, LipschitzWith K (fun y ↦ f y u')) (xHold : E) :
    LipschitzWith K (etcStepField f u xHold) := hf (u xHold)

section SwitchTrajectory

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Event-triggered trajectory obtained by gluing `TauCeti.flowOfLipschitz` segments via
`ODE.gluedSwitchTrajectory` with held sample `x (ts k)` updated at each switching time. -/
@[expose, nolint defsWithUnderscore]
noncomputable def etcSwitchTrajectory (f : E → U → E) (u : E → U) (ts : ℕ → ℝ) {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) (x₀ : E) (t : ℝ) : E :=
  ODE.gluedSwitchTrajectory ts (etcStepField f u) hvf (fun _ xNext ↦ xNext) x₀ x₀ t
lemma etcSwitchTrajectory_def (f : E → U → E) (u : E → U) (ts : ℕ → ℝ) {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) (x₀ : E) (t : ℝ) :
    etcSwitchTrajectory f u ts hvf x₀ t =
      ODE.gluedSwitchTrajectory ts (etcStepField f u) hvf (fun _ xNext ↦ xNext) x₀ x₀ t := rfl
@[simp, grind =]
theorem etcSwitchTrajectory_zero {ts : ℕ → ℝ} (ht₀ : ts 0 = 0) (hts_mono : StrictMono ts)
    (f : E → U → E) (u : E → U) {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) (x₀ : E) :
    etcSwitchTrajectory f u ts hvf x₀ 0 = x₀ :=
  ODE.gluedSwitchTrajectory_zero ht₀ hts_mono _ hvf _ _ _

/-- The held parameter at switching step `k` equals `etcSwitchTrajectory ... (ts k)`. -/
theorem etcSwitchTrajectory_param_eq {ts : ℕ → ℝ} (hts_mono : StrictMono ts)
    (f : E → U → E) (u : E → U) {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) (x₀ : E) (k : ℕ) :
    ODE.gluedSwitchParam ts (etcStepField f u) hvf (fun _ xNext ↦ xNext) x₀ x₀ k =
      etcSwitchTrajectory f u ts hvf x₀ (ts k) := by
  cases k with
  | zero =>
      rw [ODE.gluedSwitchParam_zero, etcSwitchTrajectory_def,
        ODE.gluedSwitchTrajectory_at_schedule hts_mono, ODE.gluedSwitchAnchor_zero]
  | succ j => rw [ODE.gluedSwitchParam_succ hts_mono, etcSwitchTrajectory_def]

/-- On `[ts k, ts (k + 1)]`, `etcSwitchTrajectory` agrees with the Lipschitz flow of
`etcStepField f u (x (ts k))`. -/
theorem etcSwitchTrajectory_eq_flow_of_mem_Icc {ts : ℕ → ℝ} (hts_mono : StrictMono ts)
    (f : E → U → E) (u : E → U) {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) (x₀ : E) {k : ℕ} {t : ℝ}
    (ht : t ∈ Icc (ts k) (ts (k + 1))) :
    etcSwitchTrajectory f u ts hvf x₀ t =
      TauCeti.flowOfLipschitz
        (etcStepField f u (etcSwitchTrajectory f u ts hvf x₀ (ts k)))
        (hvf (etcSwitchTrajectory f u ts hvf x₀ (ts k)))
        (t - ts k) (etcSwitchTrajectory f u ts hvf x₀ (ts k)) := by
  rw [etcSwitchTrajectory_def,
    ODE.gluedSwitchTrajectory_eq_flow_of_mem_Icc hts_mono _ hvf _ _ _ ht,
    etcSwitchTrajectory_param_eq hts_mono f u hvf x₀ k]; rfl

/-- Global continuity of `etcSwitchTrajectory` on `ℝ`. -/
theorem etcSwitchTrajectory_continuous {ts : ℕ → ℝ} (ht₀ : ts 0 = 0)
    (hts_mono : StrictMono ts) (hts_top : Tendsto ts atTop atTop)
    (f : E → U → E) (u : E → U) {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) (x₀ : E) :
    Continuous (etcSwitchTrajectory f u ts hvf x₀) :=
  ODE.continuous_gluedSwitchTrajectory ht₀ hts_mono hts_top _ hvf _ _ _

/-- Right-hand ODE derivative of `etcSwitchTrajectory` on `[ts k, ts (k + 1))`. -/
theorem etcSwitchTrajectory_hasDerivWithinAt {ts : ℕ → ℝ} (hts_mono : StrictMono ts)
    (f : E → U → E) (u : E → U) {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) (x₀ : E) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico (ts k) (ts (k + 1))) :
    HasDerivWithinAt (etcSwitchTrajectory f u ts hvf x₀)
      (f (etcSwitchTrajectory f u ts hvf x₀ t)
        (u (etcSwitchTrajectory f u ts hvf x₀ (ts k)))) (Ici t) t := by
  have hd := ODE.hasDerivWithinAt_gluedSwitchTrajectory hts_mono (etcStepField f u) hvf
    (fun _ xNext ↦ xNext) x₀ x₀ ht
  rwa [etcSwitchTrajectory_param_eq hts_mono f u hvf x₀ k, etcStepField_apply] at hd

/-- Two-sided ODE derivative of `etcSwitchTrajectory` on `(ts k, ts (k + 1))`. -/
theorem etcSwitchTrajectory_hasDerivAt {ts : ℕ → ℝ} (hts_mono : StrictMono ts)
    (f : E → U → E) (u : E → U) {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) (x₀ : E) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (ts k) (ts (k + 1))) :
    HasDerivAt (etcSwitchTrajectory f u ts hvf x₀)
      (f (etcSwitchTrajectory f u ts hvf x₀ t)
        (u (etcSwitchTrajectory f u ts hvf x₀ (ts k)))) t := by
  have hd := ODE.hasDerivAt_gluedSwitchTrajectory hts_mono (etcStepField f u) hvf
    (fun _ xNext ↦ xNext) x₀ x₀ ht
  rwa [etcSwitchTrajectory_param_eq hts_mono f u hvf x₀ k, etcStepField_apply] at hd

/-- Closed-loop augmented ODE realization of `etcSwitchTrajectory` with `augmentedError`:
`x' = f x (u (x + e))` and `e' = -f x (u (x + e))` on every interval `[ts k, ts (k + 1))`. -/
theorem etcSwitchTrajectory_augmented_hasDerivWithinAt {ts : ℕ → ℝ} (hts_mono : StrictMono ts)
    (f : E → U → E) (u : E → U) {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) (x₀ : E) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico (ts k) (ts (k + 1))) :
    let x := etcSwitchTrajectory f u ts hvf x₀
    let e := augmentedError x ts
    HasDerivWithinAt x (f (x t) (u (x t + e t))) (Ici t) t ∧
      HasDerivWithinAt e (-f (x t) (u (x t + e t))) (Ici t) t := by
  dsimp only
  have hx := etcSwitchTrajectory_hasDerivWithinAt hts_mono f u hvf x₀ ht
  have heq : etcSwitchTrajectory f u ts hvf x₀ t +
      augmentedError (etcSwitchTrajectory f u ts hvf x₀) ts t =
      etcSwitchTrajectory f u ts hvf x₀ (ts k) :=
    add_augmentedError_eq (etcSwitchTrajectory f u ts hvf x₀) hts_mono ht
  rw [← heq] at hx
  exact ⟨hx, hasDerivWithinAt_augmentedError hts_mono ht hx⟩

end SwitchTrajectory

section TriggerScheduling

/-- First triggering time after `t₀` for event function `h(x, e)` along trajectory `x` with
error `e(t) = x t₀ - x t`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def firstTriggerTime {E : Type*} [Sub E] (h : E → E → ℝ) (x : ℝ → E) (t₀ : ℝ) :
    ℝ :=
  sInf {t : ℝ | t₀ < t ∧ h (x t) (x t₀ - x t) = 0}
lemma firstTriggerTime_def {E : Type*} [Sub E] (h : E → E → ℝ) (x : ℝ → E) (t₀ : ℝ) :
    firstTriggerTime h x t₀ = sInf {t : ℝ | t₀ < t ∧ h (x t) (x t₀ - x t) = 0} := rfl
@[simp, grind =]
theorem firstTriggerTime_apply {E : Type*} [Sub E] (h : E → E → ℝ) (x : ℝ → E) (t₀ : ℝ) :
    firstTriggerTime h x t₀ = sInf {t : ℝ | t₀ < t ∧ h (x t) (x t₀ - x t) = 0} := rfl

/-- Lower bound on `firstTriggerTime` when `h (x t) (x t₀ - x t) ≠ 0` on `(t₀, t₀ + τ)` and
the trigger set is nonempty. -/
theorem le_firstTriggerTime_of_forall_ne_zero {E : Type*} [Sub E] (h : E → E → ℝ) (x : ℝ → E)
    {t₀ τ : ℝ} (hS : {t : ℝ | t₀ < t ∧ h (x t) (x t₀ - x t) = 0}.Nonempty)
    (hne : ∀ t ∈ Ioo t₀ (t₀ + τ), h (x t) (x t₀ - x t) ≠ 0) :
    t₀ + τ ≤ firstTriggerTime h x t₀ := by
  rw [firstTriggerTime_def]
  refine le_csInf hS fun t ht ↦ ?_
  by_contra hlt; exact hne t ⟨ht.1, not_le.mp hlt⟩ ht.2

/-- Time-shift invariance of `firstTriggerTime`: shifting a trajectory by `t₀` subtracts `t₀`
from the first triggering instant (`t₁(x(t₀ + ·)) = t₁(x; t₀) - t₀`). -/
theorem firstTriggerTime_shift {E : Type*} [Sub E] (h : E → E → ℝ) (x : ℝ → E) {t₀ : ℝ}
    (hS : {t : ℝ | t₀ < t ∧ h (x t) (x t₀ - x t) = 0}.Nonempty) :
    firstTriggerTime h (fun s ↦ x (t₀ + s)) 0 = firstTriggerTime h x t₀ - t₀ := by
  let S : Set ℝ := {t : ℝ | t₀ < t ∧ h (x t) (x t₀ - x t) = 0}
  let S' : Set ℝ := {s : ℝ | 0 < s ∧ h (x (t₀ + s)) (x (t₀ + 0) - x (t₀ + s)) = 0}
  have hS'_ne : S'.Nonempty := by
    obtain ⟨t, ht1, ht2⟩ := hS
    refine ⟨t - t₀, sub_pos.mpr ht1, ?_⟩
    simpa only [add_zero, add_sub_cancel] using ht2
  have hS_bdd : BddBelow S := ⟨t₀, fun _ ht ↦ ht.1.le⟩
  have hS'_bdd : BddBelow S' := ⟨0, fun _ hs ↦ hs.1.le⟩
  rw [firstTriggerTime_def, firstTriggerTime_def]
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le']
    refine le_csInf hS fun t ht ↦ ?_
    have hmem : t - t₀ ∈ S' :=
      ⟨sub_pos.mpr ht.1, by simpa only [add_zero, add_sub_cancel] using ht.2⟩
    linarith [csInf_le hS'_bdd hmem]
  · refine le_csInf hS'_ne fun s hs ↦ ?_
    have hmem : t₀ + s ∈ S := ⟨by linarith [hs.1], by simpa only [add_zero] using hs.2⟩
    linarith [csInf_le hS_bdd hmem]

/-- If `t ↦ h (x t) (x t₀ - x t)` is continuous on `[t₀, t₁)`, negative at `t₀`, and nonzero on
`(t₀, t₁)`, then it remains negative on `[t₀, t₁)`. -/
theorem lt_zero_on_Ico_of_ne_zero {E : Type*} [Sub E] {h : E → E → ℝ} {x : ℝ → E}
    {t₀ t₁ : ℝ} (hcont : ContinuousOn (fun t ↦ h (x t) (x t₀ - x t)) (Ico t₀ t₁))
    (hinit : h (x t₀) (x t₀ - x t₀) < 0)
    (hne : ∀ t ∈ Ioo t₀ t₁, h (x t) (x t₀ - x t) ≠ 0) :
    ∀ t ∈ Ico t₀ t₁, h (x t) (x t₀ - x t) < 0 := by
  let g : ℝ → ℝ := fun t ↦ h (x t) (x t₀ - x t)
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hlt
  · exact hinit
  · by_contra hnot
    have hpos : 0 < g t := lt_of_le_of_ne (not_lt.mp hnot) (hne t ⟨hlt, ht.2⟩).symm
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hlt.le
      (hcont.mono fun u hu ↦ ⟨hu.1, hu.2.trans_lt ht.2⟩) ⟨hinit.le, hpos.le⟩
    rcases hs.1.eq_or_lt with rfl | hs_gt
    · exact hinit.ne hs0
    · exact hne s ⟨hs_gt, hs.2.trans_lt ht.2⟩ hs0

/-- Specialization of `lt_zero_on_Ico_of_ne_zero` to `t₁ = firstTriggerTime h x t₀`. -/
theorem lt_zero_on_Ico_of_firstTriggerTime {E : Type*} [Sub E] {h : E → E → ℝ} {x : ℝ → E}
    {t₀ : ℝ}
    (hcont : ContinuousOn (fun t ↦ h (x t) (x t₀ - x t)) (Ico t₀ (firstTriggerTime h x t₀)))
    (hinit : h (x t₀) (x t₀ - x t₀) < 0) :
    ∀ t ∈ Ico t₀ (firstTriggerTime h x t₀), h (x t) (x t₀ - x t) < 0 := by
  refine lt_zero_on_Ico_of_ne_zero hcont hinit fun t ht hzero ↦ ?_
  rw [firstTriggerTime_def] at ht
  exact not_le_of_gt ht.2 (csInf_le ⟨t₀, fun _ hmem ↦ hmem.1.le⟩ ⟨ht.1, hzero⟩)

/-- An event-triggered schedule `ts : ℕ → ℝ` generated by `h` along `x` from `t₀`. -/
@[expose, nolint defsWithUnderscore]
def IsTriggeredSchedule {E : Type*} [Sub E] (h : E → E → ℝ) (x : ℝ → E) (ts : ℕ → ℝ)
    (t₀ : ℝ) : Prop :=
  ts 0 = t₀ ∧ StrictMono ts ∧ Tendsto ts atTop atTop ∧
    ∀ k, {t : ℝ | ts k < t ∧ h (x t) (x (ts k) - x t) = 0}.Nonempty ∧
      ts (k + 1) = firstTriggerTime h x (ts k)
lemma isTriggeredSchedule_def {E : Type*} [Sub E] (h : E → E → ℝ) (x : ℝ → E) (ts : ℕ → ℝ)
    (t₀ : ℝ) :
    IsTriggeredSchedule h x ts t₀ =
      (ts 0 = t₀ ∧ StrictMono ts ∧ Tendsto ts atTop atTop ∧
        ∀ k, {t : ℝ | ts k < t ∧ h (x t) (x (ts k) - x t) = 0}.Nonempty ∧
          ts (k + 1) = firstTriggerTime h x (ts k)) := rfl
@[simp, grind =]
theorem isTriggeredSchedule_iff {E : Type*} [Sub E] {h : E → E → ℝ} {x : ℝ → E} {ts : ℕ → ℝ}
    {t₀ : ℝ} :
    IsTriggeredSchedule h x ts t₀ ↔
      ts 0 = t₀ ∧ StrictMono ts ∧ Tendsto ts atTop atTop ∧
        ∀ k, {t : ℝ | ts k < t ∧ h (x t) (x (ts k) - x t) = 0}.Nonempty ∧
          ts (k + 1) = firstTriggerTime h x (ts k) := Iff.rfl

/-- Uniform lower bound `τ` on inter-event durations `ts (k + 1) - ts k`. -/
@[expose, nolint defsWithUnderscore]
def HasMinInterEventTime (ts : ℕ → ℝ) (τ : ℝ) : Prop := ∀ k : ℕ, τ ≤ ts (k + 1) - ts k
lemma hasMinInterEventTime_def (ts : ℕ → ℝ) (τ : ℝ) :
    HasMinInterEventTime ts τ = (∀ k : ℕ, τ ≤ ts (k + 1) - ts k) := rfl
@[simp, grind =]
theorem hasMinInterEventTime_iff {ts : ℕ → ℝ} {τ : ℝ} :
    HasMinInterEventTime ts τ ↔ ∀ k : ℕ, τ ≤ ts (k + 1) - ts k := Iff.rfl

/-- Deriving a uniform inter-event time lower bound `τ` for a triggered schedule. -/
theorem IsTriggeredSchedule.hasMinInterEventTime {E : Type*} [Sub E] {h : E → E → ℝ} {x : ℝ → E}
    {ts : ℕ → ℝ} {t₀ τ : ℝ} (hts : IsTriggeredSchedule h x ts t₀)
    (hne : ∀ k, ∀ t ∈ Ioo (ts k) (ts k + τ), h (x t) (x (ts k) - x t) ≠ 0) :
    HasMinInterEventTime ts τ := fun k ↦ by
  obtain ⟨hS, heq⟩ := hts.2.2.2 k
  linarith [le_firstTriggerTime_of_forall_ne_zero h x hS (hne k)]

/-- Any schedule with a positive minimum inter-event time `τ > 0` diverges to `+∞`. -/
theorem tendsto_atTop_of_hasMinInterEventTime {ts : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hmin : HasMinInterEventTime ts τ) : Tendsto ts atTop atTop := by
  have hstep : ∀ k : ℕ, ts 0 + (k : ℝ) * τ ≤ ts k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => have hk := hmin k; push_cast; linarith
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - ts 0) / τ)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hM : M < ts 0 + (N : ℝ) * τ := by linarith [(div_lt_iff₀ hτ).mp hN]
  have hN_le : ts 0 + (N : ℝ) * τ ≤ ts 0 + (k : ℝ) * τ := by gcongr
  exact hM.le.trans (hN_le.trans (hstep k))

/-- Infinite-horizon optimal scheduling objective combining inverse minimal inter-event time and
the supremum norm of `u` over `D`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def etcScheduleObjective {E U : Type*} [Norm U] (u : E → U) (D : Set E)
    (ts : ℕ → ℝ) (lam1 : ℝ) : ℝ :=
  1 / sInf {Δ : ℝ | ∃ k : ℕ, Δ = ts (k + 1) - ts k} + lam1 * sSup ((fun x ↦ ‖u x‖) '' D)
lemma etcScheduleObjective_def {E U : Type*} [Norm U] (u : E → U) (D : Set E) (ts : ℕ → ℝ)
    (lam1 : ℝ) :
    etcScheduleObjective u D ts lam1 =
      1 / sInf {Δ : ℝ | ∃ k : ℕ, Δ = ts (k + 1) - ts k} + lam1 * sSup ((fun x ↦ ‖u x‖) '' D) :=
  rfl
@[simp, grind =]
theorem etcScheduleObjective_apply {E U : Type*} [Norm U] (u : E → U) (D : Set E)
    (ts : ℕ → ℝ) (lam1 : ℝ) :
    etcScheduleObjective u D ts lam1 =
      1 / sInf {Δ : ℝ | ∃ k : ℕ, Δ = ts (k + 1) - ts k} + lam1 * sSup ((fun x ↦ ‖u x‖) '' D) :=
  rfl

/-- Finite-horizon optimal scheduling objective restricted to triggering instants `ts k ≤ T`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def etcScheduleObjectiveOn {E U : Type*} [Norm U] (u : E → U) (D : Set E)
    (ts : ℕ → ℝ) (T lam1 : ℝ) : ℝ :=
  1 / sInf {Δ : ℝ | ∃ k : ℕ, ts k ≤ T ∧ Δ = ts (k + 1) - ts k} +
    lam1 * sSup ((fun x ↦ ‖u x‖) '' D)
lemma etcScheduleObjectiveOn_def {E U : Type*} [Norm U] (u : E → U) (D : Set E) (ts : ℕ → ℝ)
    (T lam1 : ℝ) :
    etcScheduleObjectiveOn u D ts T lam1 =
      1 / sInf {Δ : ℝ | ∃ k : ℕ, ts k ≤ T ∧ Δ = ts (k + 1) - ts k} +
        lam1 * sSup ((fun x ↦ ‖u x‖) '' D) := rfl
@[simp, grind =]
theorem etcScheduleObjectiveOn_apply {E U : Type*} [Norm U] (u : E → U) (D : Set E)
    (ts : ℕ → ℝ) (T lam1 : ℝ) :
    etcScheduleObjectiveOn u D ts T lam1 =
      1 / sInf {Δ : ℝ | ∃ k : ℕ, ts k ≤ T ∧ Δ = ts (k + 1) - ts k} +
        lam1 * sSup ((fun x ↦ ‖u x‖) '' D) := rfl

private lemma obj_bound_of_sInf {S : Set ℝ} {τ lam1 supVal M : ℝ} (hτ : 0 < τ) (hS_ne : S.Nonempty)
    (hS_lb : ∀ Δ ∈ S, τ ≤ Δ) (hlam1 : 0 ≤ lam1) (hsup_le : supVal ≤ M) :
    1 / sInf S + lam1 * supVal ≤ 1 / τ + lam1 * M :=
  add_le_add (one_div_le_one_div_of_le hτ (le_csInf hS_ne hS_lb))
    (mul_le_mul_of_nonneg_left hsup_le hlam1)

/-- Upper bound on `etcScheduleObjective` from `HasMinInterEventTime ts τ` (`τ > 0`) and
a controller norm bound `M` on nonempty `D`. -/
theorem etcScheduleObjective_le_of_hasMinInterEventTime {E U : Type*} [Norm U] (u : E → U)
    {D : Set E} (hD : D.Nonempty) {ts : ℕ → ℝ} {τ lam1 M : ℝ} (hτ : 0 < τ)
    (hmin : HasMinInterEventTime ts τ) (hlam1 : 0 ≤ lam1) (hM : ∀ x ∈ D, ‖u x‖ ≤ M) :
    etcScheduleObjective u D ts lam1 ≤ 1 / τ + lam1 * M := by
  rw [etcScheduleObjective_apply]
  refine obj_bound_of_sInf hτ ⟨ts 1 - ts 0, 0, rfl⟩ (by rintro _ ⟨k, rfl⟩; exact hmin k) hlam1 ?_
  exact csSup_le (hD.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

/-- Upper bound on `etcScheduleObjectiveOn` from `HasMinInterEventTime ts τ` (`τ > 0`),
`ts 0 ≤ T`, and a controller norm bound `M` on nonempty `D`. -/
theorem etcScheduleObjectiveOn_le_of_hasMinInterEventTime {E U : Type*} [Norm U] (u : E → U)
    {D : Set E} (hD : D.Nonempty) {ts : ℕ → ℝ} {T τ lam1 M : ℝ} (hT : ts 0 ≤ T) (hτ : 0 < τ)
    (hmin : HasMinInterEventTime ts τ) (hlam1 : 0 ≤ lam1) (hM : ∀ x ∈ D, ‖u x‖ ≤ M) :
    etcScheduleObjectiveOn u D ts T lam1 ≤ 1 / τ + lam1 * M := by
  rw [etcScheduleObjectiveOn_apply]
  refine obj_bound_of_sInf hτ ⟨ts 1 - ts 0, 0, hT, rfl⟩
    (by rintro _ ⟨k, _, rfl⟩; exact hmin k) hlam1 ?_
  exact csSup_le (hD.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hM x hx)

end TriggerScheduling

end EventTriggeredDynamics

/-! ## 3. Exponentially Stabilizing Event Function and `1 - σ` Decay -/

section EventFunctionDecay

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Event function for exponential stabilization with rate margin `σ`:
`h(x, e) = ⟪∇V x, f x (u (x + e)) - f x (u x)⟫ - σ * V x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eventFunc1 (V : E → ℝ) (f : E → U → E) (u : E → U) (σ : ℝ) (x e : E) : ℝ :=
  ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ - σ * V x
lemma eventFunc1_def (V : E → ℝ) (f : E → U → E) (u : E → U) (σ : ℝ) (x e : E) :
    eventFunc1 V f u σ x e = ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ - σ * V x := rfl
@[simp, grind =]
theorem eventFunc1_apply (V : E → ℝ) (f : E → U → E) (u : E → U) (σ : ℝ) (x e : E) :
    eventFunc1 V f u σ x e = ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ - σ * V x := rfl

/-- At zero measurement error `e = 0`, `eventFunc1` simplifies to `-(σ * V x)`. -/
theorem eventFunc1_zero_error (V : E → ℝ) (f : E → U → E) (u : E → U) (σ : ℝ) (x : E) :
    eventFunc1 V f u σ x 0 = -(σ * V x) := by simp

/-- Pointwise Lyapunov Lie-derivative bound under `eventFunc1 V f u σ x e ≤ 0`. -/
theorem inner_gradient_le_one_sub_sigma_mul {V : E → ℝ} {f : E → U → E} {u : E → U}
    {σ : ℝ} {x e : E} (hVstab : ⟪gradient V x, f x (u x)⟫ ≤ -V x)
    (hevent : eventFunc1 V f u σ x e ≤ 0) :
    ⟪gradient V x, f x (u (x + e))⟫ ≤ -(1 - σ) * V x := by
  rw [eventFunc1_apply, inner_sub_right] at hevent; linarith

/-- Piecewise exponential decay of `V` along any monotone divergent schedule `ts` (`ts 0 = t₀`)
whenever `eventFunc1 V f u σ (x t) (x (ts k) - x t) ≤ 0` on each `[ts k, ts (k + 1))`. -/
theorem lyapunov_exp_decay_etc_of_eventFunc1 {D : Set E} (hD : IsOpen D) {f : E → U → E}
    {u : E → U} {V : E → ℝ} {σ t₀ : ℝ} (hV : DifferentiableOn ℝ V D)
    (hVstab : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -V z) {ts : ℕ → ℝ}
    (ht_mono : Monotone ts) (ht_top : Tendsto ts atTop atTop) (ht₀ : ts 0 = t₀) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)), HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t)
    (hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc1 V f u σ (x t) (x (ts k) - x t) ≤ 0) :
    ∀ t ≥ t₀, V (x t) ≤ V (x t₀) * Real.exp (-(1 - σ) * (t - t₀)) := by
  classical
  have hV_cont : ContinuousOn (V ∘ x) (Ici t₀) := hV.continuousOn.comp hx_cont fun t ht ↦ hxD t ht
  let V' : ℝ → ℝ := fun s ↦
    if h : ∃ k : ℕ, s ∈ Ico (ts k) (ts (k + 1)) then
      ⟪gradient V (x s), f (x s) (u (x (ts h.choose)))⟫
    else 0
  have hchoose : ∀ {k : ℕ} {s : ℝ}, s ∈ Ico (ts k) (ts (k + 1)) →
      V' s = ⟪gradient V (x s), f (x s) (u (x (ts k)))⟫ := fun {k s} hs ↦ by
    have hex : ∃ j : ℕ, s ∈ Ico (ts j) (ts (j + 1)) := ⟨k, hs⟩
    dsimp only [V']; rw [dite_eq_left hex]
    have hk_eq : hex.choose = k := by
      have hmem := hex.choose_spec
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (not_le_of_gt hmem.2) ((ht_mono (Nat.succ_le_of_lt hlt)).trans hs.1)
      · exact (not_le_of_gt hs.2) ((ht_mono (Nat.succ_le_of_lt hgt)).trans hmem.1)
    rw [hk_eq]
  have hVd : ∀ k, ∀ s ∈ Ico (ts k) (ts (k + 1)), HasDerivWithinAt (V ∘ x) (V' s) (Ici s) s :=
    fun k s hs ↦ by
      rw [hchoose hs]
      exact hasDerivWithinAt_comp_gradient (v := fun r ↦ f (x r) (u (x (ts k)))) hD hV
        (hxD s ((ht₀ ▸ ht_mono (Nat.zero_le k)).trans hs.1)) (hx k s hs)
  have hle : ∀ k, ∀ s ∈ Ico (ts k) (ts (k + 1)), V' s ≤ -(1 - σ) * V (x s) :=
    fun k s hs ↦ by
      rw [hchoose hs]
      have hbound := inner_gradient_le_one_sub_sigma_mul
        (hVstab (x s) (hxD s ((ht₀ ▸ ht_mono (Nat.zero_le k)).trans hs.1))) (hevent k s hs)
      simpa only [add_sub_cancel] using hbound
  intro t ht
  simpa only [neg_mul, Function.comp_apply] using
    ODE.piecewise_le_mul_exp_of_hasDerivWithinAt ht_mono ht_top ht₀ hV_cont hVd hle ht

/-- **Event-triggered exponential decay of Lyapunov function and state norm** at rate `1 - σ`
(and `(1 - σ) / p` for the norm) under power lower bound `c * ‖z‖ ^ p ≤ V z`. -/
theorem exp_decay_etc_of_eventFunc1 {D : Set E} (hD : IsOpen D) {f : E → U → E} {u : E → U}
    {V : E → ℝ} {c p σ t₀ : ℝ} (hc : 0 < c) (hp : 0 < p) (hV : DifferentiableOn ℝ V D)
    (hVlow : ∀ z ∈ D, c * ‖z‖ ^ p ≤ V z)
    (hVstab : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -V z) {ts : ℕ → ℝ}
    (ht_mono : Monotone ts) (ht_top : Tendsto ts atTop atTop) (ht₀ : ts 0 = t₀) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)), HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t)
    (hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc1 V f u σ (x t) (x (ts k) - x t) ≤ 0) :
    ∀ t ≥ t₀, V (x t) ≤ V (x t₀) * Real.exp (-(1 - σ) * (t - t₀)) ∧
      ‖x t‖ ≤ (V (x t₀) / c) ^ ((1 : ℝ) / p) * Real.exp (-((1 - σ) / p) * (t - t₀)) := by
  have hVdec := lyapunov_exp_decay_etc_of_eventFunc1 hD hV hVstab ht_mono ht_top ht₀ hx_cont hxD
    hx hevent
  intro t ht
  exact ⟨hVdec t ht, norm_le_of_pow_le_exp hc hp (hVlow (x t) (hxD t ht))
    (hVlow (x t₀) (hxD t₀ le_rfl)) (hVdec t ht)⟩

/-- Asymptotic stabilization `x t → 0` under `eventFunc1 ≤ 0` with `σ < 1` and a class-$\mathcal{K}$
lower bound `α ‖z‖ ≤ V z` on `D`. -/
theorem tendsto_zero_etc_of_isClassK {D : Set E} (hD : IsOpen D) {f : E → U → E} {u : E → U}
    {V : E → ℝ} {α : ℝ → ℝ} {σ t₀ : ℝ} (hσ : σ < 1) (hα : ODE.IsClassK α)
    (hV : DifferentiableOn ℝ V D) (hVlow : ∀ z ∈ D, α ‖z‖ ≤ V z)
    (hVstab : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -V z) {ts : ℕ → ℝ}
    (ht_mono : Monotone ts) (ht_top : Tendsto ts atTop atTop) (ht₀ : ts 0 = t₀) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)), HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t)
    (hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc1 V f u σ (x t) (x (ts k) - x t) ≤ 0) :
    Tendsto x atTop (𝓝 0) := by
  have hVdec := lyapunov_exp_decay_etc_of_eventFunc1 hD hV hVstab ht_mono ht_top ht₀ hx_cont hxD
    hx hevent
  have hV_tend := tendsto_mul_exp_neg_atTop (V (x t₀)) (1 - σ) t₀ (sub_pos.mpr hσ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hV_tend.eventually (Iio_mem_nhds (hα.pos hε)))
  refine ⟨max t₀ T, fun t ht ↦ ?_⟩
  have ht₀' : t₀ ≤ t := (le_max_left _ _).trans ht
  have hlt_α : α ‖x t‖ < α ε := lt_of_le_of_lt (hVlow (x t) (hxD t ht₀'))
    ((hVdec t ht₀').trans_lt (hT t ((le_max_right _ _).trans ht)))
  simpa only [dist_zero_right] using hα.lt_of_apply_lt (norm_nonneg _) hε.le hlt_α

/-- Asymptotic stabilization `x t → 0` under `eventFunc1 ≤ 0` with `σ < 1` and power lower bound
`c * ‖z‖ ^ p ≤ V z`. -/
theorem tendsto_zero_etc_of_eventFunc1 {D : Set E} (hD : IsOpen D) {f : E → U → E} {u : E → U}
    {V : E → ℝ} {c p σ t₀ : ℝ} (hc : 0 < c) (hp : 0 < p) (hσ : σ < 1)
    (hV : DifferentiableOn ℝ V D) (hVlow : ∀ z ∈ D, c * ‖z‖ ^ p ≤ V z)
    (hVstab : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -V z) {ts : ℕ → ℝ}
    (ht_mono : Monotone ts) (ht_top : Tendsto ts atTop atTop) (ht₀ : ts 0 = t₀) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)), HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t)
    (hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc1 V f u σ (x t) (x (ts k) - x t) ≤ 0) :
    Tendsto x atTop (𝓝 0) := by
  have hdec := exp_decay_etc_of_eventFunc1 hD hc hp hV hVlow hVstab ht_mono ht_top ht₀ hx_cont hxD
    hx hevent
  have hbound_tend := tendsto_mul_exp_neg_atTop ((V (x t₀) / c) ^ ((1 : ℝ) / p))
    ((1 - σ) / p) t₀ (div_pos (sub_pos.mpr hσ) hp)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_tend
  filter_upwards [eventually_ge_atTop t₀] with t ht; exact (hdec t ht).2

/-- Event-triggered exponential decay realized directly on `etcSwitchTrajectory`. -/
theorem etcSwitchTrajectory_exp_decay_of_eventFunc1 {D : Set E} (hD : IsOpen D) {f : E → U → E}
    {u : E → U} {V : E → ℝ} {c p σ : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hV : DifferentiableOn ℝ V D) (hVlow : ∀ z ∈ D, c * ‖z‖ ^ p ≤ V z)
    (hVstab : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -V z) {ts : ℕ → ℝ} (ht₀ : ts 0 = 0)
    (hts_mono : StrictMono ts) (hts_top : Tendsto ts atTop atTop) {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) {x₀ : E}
    (hxD : ∀ t ≥ (0 : ℝ), etcSwitchTrajectory f u ts hvf x₀ t ∈ D)
    (hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc1 V f u σ (etcSwitchTrajectory f u ts hvf x₀ t)
        (etcSwitchTrajectory f u ts hvf x₀ (ts k) - etcSwitchTrajectory f u ts hvf x₀ t) ≤ 0) :
    ∀ t ≥ (0 : ℝ), V (etcSwitchTrajectory f u ts hvf x₀ t) ≤ V x₀ * Real.exp (-(1 - σ) * t) ∧
      ‖etcSwitchTrajectory f u ts hvf x₀ t‖ ≤
        (V x₀ / c) ^ ((1 : ℝ) / p) * Real.exp (-((1 - σ) / p) * t) := by
  let x := etcSwitchTrajectory f u ts hvf x₀
  have hdec := exp_decay_etc_of_eventFunc1 hD hc hp hV hVlow hVstab hts_mono.monotone hts_top ht₀
    (etcSwitchTrajectory_continuous ht₀ hts_mono hts_top f u hvf x₀).continuousOn hxD
    (fun _ _ ht ↦ etcSwitchTrajectory_hasDerivWithinAt hts_mono f u hvf x₀ ht) hevent
  intro t ht; simpa only [x, etcSwitchTrajectory_zero ht₀ hts_mono, sub_zero] using hdec t ht

/-- Exponential decay of `etcSwitchTrajectory` when `ts` is a triggered schedule for
`eventFunc1 V f u σ` (`0 < σ`), `t ↦ eventFunc1 ...` is continuous on each `[ts k, ts (k + 1))`,
and `x (ts k) ≠ 0`. -/
theorem etcSwitchTrajectory_exp_decay_of_isTriggeredSchedule {D : Set E} (hD : IsOpen D)
    {f : E → U → E} {u : E → U} {V : E → ℝ} {c p σ : ℝ} (hc : 0 < c) (hp : 0 < p) (hσ : 0 < σ)
    (hV : DifferentiableOn ℝ V D) (hVlow : ∀ z ∈ D, c * ‖z‖ ^ p ≤ V z)
    (hVstab : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -V z) {ts : ℕ → ℝ} {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) {x₀ : E}
    (hts : IsTriggeredSchedule (eventFunc1 V f u σ) (etcSwitchTrajectory f u ts hvf x₀) ts 0)
    (hxD : ∀ t ≥ (0 : ℝ), etcSwitchTrajectory f u ts hvf x₀ t ∈ D)
    (hcont_ev : ∀ k, ContinuousOn (fun t ↦ eventFunc1 V f u σ
      (etcSwitchTrajectory f u ts hvf x₀ t)
      (etcSwitchTrajectory f u ts hvf x₀ (ts k) - etcSwitchTrajectory f u ts hvf x₀ t))
      (Ico (ts k) (ts (k + 1))))
    (hne_k : ∀ k, etcSwitchTrajectory f u ts hvf x₀ (ts k) ≠ 0) :
    ∀ t ≥ (0 : ℝ), V (etcSwitchTrajectory f u ts hvf x₀ t) ≤ V x₀ * Real.exp (-(1 - σ) * t) ∧
      ‖etcSwitchTrajectory f u ts hvf x₀ t‖ ≤
        (V x₀ / c) ^ ((1 : ℝ) / p) * Real.exp (-((1 - σ) / p) * t) := by
  let x := etcSwitchTrajectory f u ts hvf x₀
  have hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc1 V f u σ (x t) (x (ts k) - x t) ≤ 0 := fun k t ht ↦ by
    obtain ⟨_, heq⟩ := hts.2.2.2 k
    have hk0 : 0 ≤ ts k := hts.1 ▸ hts.2.1.monotone (Nat.zero_le k)
    have hV_pos : 0 < V (x (ts k)) := lt_of_lt_of_le
      (mul_pos hc (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne_k k)) p))
      (hVlow (x (ts k)) (hxD (ts k) hk0))
    have hinit : eventFunc1 V f u σ (x (ts k)) (x (ts k) - x (ts k)) < 0 := by
      rw [sub_self, eventFunc1_zero_error]; exact neg_lt_zero.mpr (mul_pos hσ hV_pos)
    exact (lt_zero_on_Ico_of_firstTriggerTime (heq ▸ hcont_ev k) hinit t (heq ▸ ht)).le
  exact etcSwitchTrajectory_exp_decay_of_eventFunc1 hD hc hp hV hVlow hVstab hts.1 hts.2.1
    hts.2.2.1 hvf hxD hevent

end EventFunctionDecay

/-! ## 4. Concrete Witnesses -/

section Witnesses

private lemma gradient_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) :
    gradient (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  have hd : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (InnerProductSpace.toDual ℝ E ((2 : ℝ) • x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv (by ext dx; simp [two_smul])
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hd.hasGradientAt.gradient

/-- **Concrete Erratum 1 counterexample**: on `EuclideanSpace ℝ (Fin 1)`, the unstable plant
`f x u = x + u` with controller `u x = (-2 : ℝ) • x` and `V x = ‖x‖ ^ 2` satisfies the repaired
Lyapunov theorem (`c = 1`, `p = 2`, `δ = 2`) with `≤`, while strict `<` fails at `0`. -/
theorem erratum1_counterexample_fin1 :
    let E := EuclideanSpace ℝ (Fin 1)
    let f : E → E → E := fun x u ↦ x + u
    let u : E → E := fun x ↦ (-2 : ℝ) • x
    let V : E → ℝ := fun x ↦ ‖x‖ ^ 2
    f 0 0 = 0 ∧ u 0 = 0 ∧ V 0 = 0 ∧ DifferentiableOn ℝ V univ ∧ (∀ z : E, 1 * ‖z‖ ^ 2 ≤ V z) ∧
      (∀ z : E, ⟪gradient V z, f z (u z)⟫ ≤ -2 * V z) ∧
      ¬ ∀ z ∈ (univ : Set E), ⟪gradient V z, f z (u z)⟫ < -2 * V z := by
  dsimp only
  have hdiff : DifferentiableOn ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) univ :=
    differentiableOn_id.norm_sq ℝ
  refine ⟨by simp, by simp, by simp, hdiff, fun z ↦ by simp, fun z ↦ ?_,
    not_strict_lyapunov_lt_at_origin isOpen_univ (mem_univ _) (by simp) hdiff
      (fun z _ ↦ sq_nonneg _) _ _ 2⟩
  have hfz : z + (-2 : ℝ) • z = -z := by
    rw [show z + (-2 : ℝ) • z = (1 : ℝ) • z + (-2 : ℝ) • z by rw [one_smul], ← add_smul]
    norm_num
  rw [hfz, gradient_norm_sq, inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq]; simp

/-- **Schedule non-vacuity witness**: for `x t = t` and `h x e = 1 - ‖e‖`, `ts k = t₀ + k`
satisfies `IsTriggeredSchedule h x ts t₀`. -/
theorem isTriggeredSchedule_linear_witness (t₀ : ℝ) :
    IsTriggeredSchedule (fun _ e : ℝ ↦ 1 - ‖e‖) (fun t : ℝ ↦ t) (fun k : ℕ ↦ t₀ + k) t₀ := by
  refine ⟨by simp, fun a b hab ↦ by dsimp only; gcongr,
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop, fun k ↦ ?_⟩
  have hset : {t : ℝ | t₀ + (k : ℝ) < t ∧ 1 - ‖t₀ + (k : ℝ) - t‖ = 0} =
      {t₀ + ((k + 1 : ℕ) : ℝ)} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Real.norm_eq_abs, sub_eq_zero]
    constructor
    · rintro ⟨hlt, habs⟩
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at habs; push_cast; linarith
    · rintro rfl; push_cast; refine ⟨by linarith, ?_⟩; rw [abs_of_neg (by linarith)]; ring
  refine ⟨⟨t₀ + ((k + 1 : ℕ) : ℝ), hset ▸ Set.mem_singleton _⟩, ?_⟩
  rw [firstTriggerTime_def, hset, csInf_singleton]

/-- **Non-vacuous ETC exponential decay witness**: on `EuclideanSpace ℝ (Fin 2)` with unstable
plant `f x u = x + u`, controller `u x = -2 • x`, `V x = ‖x‖ ^ 2`, `σ = 1 / 2`, and `ts k = k / 4`,
`etcSwitchTrajectory` satisfies `eventFunc1 ≤ 0` and decays exponentially at rate `1 / 4`. -/
theorem etcSwitchTrajectory_eventFunc1_witness_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → E → E := fun x u ↦ x + u
    let u : E → E := fun x ↦ (-2 : ℝ) • x
    let V : E → ℝ := fun x ↦ ‖x‖ ^ 2
    let ts : ℕ → ℝ := fun k ↦ (k : ℝ) / 4
    let hvf : ∀ xHold : E, LipschitzWith 1 (etcStepField f u xHold) := fun xHold ↦
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by simp [etcStepField_apply, f, dist_eq_norm]
    let x₀ : E := WithLp.toLp 2 ![1, 0]
    let x := etcSwitchTrajectory f u ts hvf x₀
    x₀ ≠ 0 ∧ (∀ k, ∀ s ∈ Ico (ts k) (ts (k + 1)),
      eventFunc1 V f u (1 / 2) (x s) (x (ts k) - x s) ≤ 0) ∧
      (∀ t ≥ (0 : ℝ), ‖x t‖ ≤ ‖x₀‖ * Real.exp (-((1 : ℝ) / 4) * t)) := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 2)
  let f : E → E → E := fun x u ↦ x + u
  let u : E → E := fun x ↦ (-2 : ℝ) • x
  let V : E → ℝ := fun x ↦ ‖x‖ ^ 2
  let ts : ℕ → ℝ := fun k ↦ (k : ℝ) / 4
  let hvf : ∀ xHold : E, LipschitzWith 1 (etcStepField f u xHold) := fun xHold ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by simp [etcStepField_apply, f, dist_eq_norm]
  let x₀ : E := WithLp.toLp 2 ![1, 0]
  let x := etcSwitchTrajectory f u ts hvf x₀
  have hx0 : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : E ↦ v 0) h; simp [x₀] at h0
  have ht0 : ts 0 = 0 := by simp [ts]
  have hts_mono : StrictMono ts := fun a b hab ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)
  have hts_top : Tendsto ts atTop atTop :=
    tendsto_atTop_of_hasMinInterEventTime (τ := 1 / 4) (by norm_num) fun k ↦ by
      dsimp only [ts]; push_cast; linarith
  have hV_diff : DifferentiableOn ℝ V univ := differentiableOn_id.norm_sq ℝ
  have hVstab : ∀ z ∈ (univ : Set E), ⟪gradient V z, f z (u z)⟫ ≤ -V z := fun z _ ↦ by
    have hfz : f z (u z) = -z := by
      dsimp only [f, u]
      rw [show z + (-2 : ℝ) • z = (1 : ℝ) • z + (-2 : ℝ) • z by rw [one_smul], ← add_smul]
      norm_num
    rw [hfz, gradient_norm_sq, inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq]
    simp [V]; linarith [sq_nonneg ‖z‖]
  have hexp_quarter : Real.exp (1 / 4 : ℝ) < 2 := by
    have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 < (2 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
    by_contra hle; push Not at hle
    have : (2 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 := by gcongr
    linarith
  have hflow_eq : ∀ y₀ : E, ∀ s : ℝ,
      TauCeti.flowOfLipschitz (etcStepField f u y₀) (hvf y₀) s y₀ = (2 - Real.exp s) • y₀ := by
    intro y₀ s
    let γ : ℝ → E := fun r ↦ (2 - Real.exp r) • y₀
    have hγ : ∀ r : ℝ, HasDerivAt γ (etcStepField f u y₀ (γ r)) r := fun r ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ 2 - Real.exp r) (-Real.exp r) r := by
        simpa using (hasDerivAt_const r (2 : ℝ)).fun_sub (Real.hasDerivAt_exp r)
      refine (hd.smul_const y₀).congr_deriv ?_
      simp only [etcStepField_apply, f, u, γ, ← add_smul]; congr 1; ring
    have huniq := (TauCeti.eq_flowOfLipschitz (hvf y₀) hγ s).symm
    simpa only [γ, Real.exp_zero, show (2 : ℝ) - 1 = 1 by norm_num, one_smul] using huniq
  have hevent : ∀ k, ∀ s ∈ Ico (ts k) (ts (k + 1)),
      eventFunc1 V f u (1 / 2) (x s) (x (ts k) - x s) ≤ 0 := fun k s hs ↦ by
    have hxs : x s = (2 - Real.exp (s - ts k)) • x (ts k) := by
      rw [show x s = etcSwitchTrajectory f u ts hvf x₀ s from rfl,
        etcSwitchTrajectory_eq_flow_of_mem_Icc hts_mono f u hvf x₀ (Ico_subset_Icc_self hs)]
      exact hflow_eq (x (ts k)) (s - ts k)
    have hdiff_s : s - ts k ∈ Icc (0 : ℝ) (1 / 4) := by
      dsimp only [ts] at hs ⊢; push_cast at hs; exact ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    have hexp_ge : 1 ≤ Real.exp (s - ts k) := Real.one_le_exp hdiff_s.1
    have hexp_le : Real.exp (s - ts k) ≤ 2 :=
      (Real.exp_le_exp.mpr hdiff_s.2).trans hexp_quarter.le
    have hu_diff : f (x s) (u (x s + (x (ts k) - x s))) - f (x s) (u (x s)) =
        (-2 * (Real.exp (s - ts k) - 1)) • x (ts k) := by
      rw [add_sub_cancel, hxs]; dsimp only [f, u]
      rw [add_sub_add_left_eq_sub, smul_smul, ← sub_smul]; congr 1; ring
    rw [eventFunc1_apply, hu_diff, hxs, gradient_norm_sq, smul_smul, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
    have hprod : 2 * (2 - Real.exp (s - ts k)) * (-2 * (Real.exp (s - ts k) - 1)) ≤ 0 := by
      have h1 : 0 ≤ 2 - Real.exp (s - ts k) := sub_nonneg.mpr hexp_le
      have h2 : 0 ≤ Real.exp (s - ts k) - 1 := sub_nonneg.mpr hexp_ge
      nlinarith
    have hterm1 : 2 * (2 - Real.exp (s - ts k)) * (-2 * (Real.exp (s - ts k) - 1)) *
        ‖x (ts k)‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hprod (sq_nonneg _)
    have hterm2 : 0 ≤ (1 / 2 : ℝ) * V ((2 - Real.exp (s - ts k)) • x (ts k)) := by
      dsimp only [V]; positivity
    linarith
  refine ⟨hx0, hevent, fun t ht ↦ ?_⟩
  have hdec := (etcSwitchTrajectory_exp_decay_of_eventFunc1 isOpen_univ (c := 1) (p := 2)
    (σ := 1 / 2) zero_lt_one (by norm_num) hV_diff (fun z _ ↦ by simp [V]) hVstab ht0 hts_mono
    hts_top hvf (fun _ _ ↦ mem_univ _) hevent t ht).2
  have hpow : (V x₀ / 1) ^ ((1 : ℝ) / 2) = ‖x₀‖ := by
    dsimp only [V]
    rw [div_one, show (‖x₀‖ ^ 2) = ‖x₀‖ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hrate : -((1 - (1 / 2 : ℝ)) / 2) = -((1 : ℝ) / 4) := by norm_num
  simpa only [x, hpow, hrate] using hdec

end Witnesses

end Papers.arxiv_2507_14653
