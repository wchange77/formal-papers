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

public import Papers.arxiv_2507_14653.Basic

import Mathlib.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Inter-Event Time Lower Bounds and Event Function Splitting

Formalization of the inter-event time lower bounds, gradient-splitting event functions, and
stability/margin refinements from Section 3.2 and Appendices A.1.2--A.1.3 of Luan Yang, Jingdong
Zhang, Qunxi Zhu, and Wei Lin, *Neural Event-Triggered Control with Optimal Scheduling*
(`arXiv:2507.14653`), under standard Lean axioms.

## Main declarations

* `paperTau`, `riccatiThresholdTau_eq_paperTau`, `paperTau_pos`, `paperTau_strictAnti_lu`,
  `paperTau_strictAnti_P`, `paperTau_simplified_strictAnti_lu`, `tauTilde`, `tauTilde_pos`
* `eventFuncThm31`, `eventFuncThm31_zero_error`, `exists_classK_apply_eq`, `le_of_classK_inv`,
  `classK_inv_le_iff`, `interEvent_riccati_comparison`, `eventFuncThm31_pos_of_lt_paperTau`,
  `paperTau_le_firstTriggerTime_eventFuncThm31`, `hasMinInterEventTime_eventFuncThm31`,
  `etcSwitchTrajectory_hasMinInterEventTime_eventFuncThm31`,
  `lyapunov_le_zero_of_eventFuncThm31_nonneg`
* `eventFunc2`, `eventFunc2_zero_error`, `eventFunc2Sigma`, `eventFunc2Sigma_zero_error`,
  `eventFunc2Sigma_one`, `group1_group2_implies_lyapunov`,
  `inner_gradient_le_one_sub_sigma_mul_classK`, `eventFunc2_lt_zero_of_eventFuncThm31_pos`,
  `firstTriggerTime_eventFuncThm31_le_eventFunc2`, `exists_norm_gradient_le_of_isBounded`,
  `group1_of_norm_gradient_le`, `eventFunc2_neg_of_lt_tauTilde`,
  `eventFunc2_neg_on_Icc_of_mul_eq_zero`, `tauTilde_le_firstTriggerTime_eventFunc2`,
  `hasMinInterEventTime_eventFunc2`, `hasMinInterEventTime_eventFunc2_of_bddAbove`,
  `hasMinInterEventTime_eventFunc2_of_isBounded_of_lipschitz`,
  `hasMinInterEventTime_eventFunc2_of_isBounded`,
  `not_isTriggeredSchedule_eventFunc2_of_mul_eq_zero`,
  `etcSwitchTrajectory_hasMinInterEventTime_eventFunc2`, `lyapunov_antitone_of_eventFunc2`,
  `lyapunov_exp_decay_etc_of_eventFunc2Sigma`, `tendsto_zero_of_eventFunc2Sigma`,
  `tendsto_zero_of_eventFunc2`, `eventFunc2Sigma_neg_of_lt_tauTilde`,
  `tauTilde_sigma_le_firstTriggerTime_eventFunc2Sigma`, `hasMinInterEventTime_eventFunc2Sigma`,
  `etcSwitchTrajectory_hasMinInterEventTime_eventFunc2Sigma`, `thm31_witness_fin2`,
  `thm32_witness_fin2`

## Source correspondence

* Section 3.2 & Appendix: `paperTau`,
  `riccatiThresholdTau_eq_paperTau`, `paperTau_pos`, `paperTau_strictAnti_lu`,
  `paperTau_strictAnti_P`, `eventFuncThm31`, `interEvent_riccati_comparison`,
  `eventFuncThm31_pos_of_lt_paperTau`, `paperTau_le_firstTriggerTime_eventFuncThm31`,
  `hasMinInterEventTime_eventFuncThm31`, `lyapunov_le_zero_of_eventFuncThm31_nonneg`.
* Section 3.2 (Eqs. (7)–(9), Eq. (12)) & Appendix A.1.2–A.1.3: `eventFunc2`,
  `eventFunc2Sigma`, `group1_group2_implies_lyapunov`,
  `inner_gradient_le_one_sub_sigma_mul_classK`, `eventFunc2_lt_zero_of_eventFuncThm31_pos`,
  `firstTriggerTime_eventFuncThm31_le_eventFunc2`, `paperTau_simplified_strictAnti_lu`,
  `exists_norm_gradient_le_of_isBounded`, `group1_of_norm_gradient_le`, `tauTilde`,
  `eventFunc2_neg_of_lt_tauTilde`, `eventFunc2_neg_on_Icc_of_mul_eq_zero`,
  `not_isTriggeredSchedule_eventFunc2_of_mul_eq_zero`, `tauTilde_le_firstTriggerTime_eventFunc2`,
  `hasMinInterEventTime_eventFunc2`, `hasMinInterEventTime_eventFunc2_of_bddAbove`,
  `hasMinInterEventTime_eventFunc2_of_isBounded_of_lipschitz`,
  `hasMinInterEventTime_eventFunc2_of_isBounded`, `lyapunov_antitone_of_eventFunc2`,
  `lyapunov_exp_decay_etc_of_eventFunc2Sigma`, `tendsto_zero_of_eventFunc2Sigma`,
  `tendsto_zero_of_eventFunc2`, `eventFunc2Sigma_neg_of_lt_tauTilde`,
  `hasMinInterEventTime_eventFunc2Sigma`.

## Formalization Notes

* Section 3.2, Remark 3.4 & Eq. (12): multiplying $\alpha(\|\mathbf{x}\|)$ by $\sigma \in (0, 1)$
  yields asymptotic convergence $\mathbf{x}(t) \to \mathbf{0}$ for any class-$\mathcal{K}$
  function $\alpha$ (`tendsto_zero_of_eventFunc2Sigma`), but does not imply exponential decay of
  $V$ at rate $1 - \sigma$ without a lower comparison
  $\delta V(\mathbf{z}) \le \alpha(\|\mathbf{z}\|)$ (counterexample
  `remark34_exp_decay_counterexample_fin1` in `OptimalScheduling.lean`).
  `lyapunov_exp_decay_etc_of_eventFunc2Sigma` includes `δ * V z ≤ α ‖z‖` to obtain decay rate
  `(1 - σ) * δ` (recovering `1 - σ` at `δ = 1`).
* Section 3.2, Theorem 3.3 & Appendix A.1.3: on a bounded open set $\mathcal{D}$, continuous
  differentiability of $V$ on $\mathcal{D}$ alone does not bound $\|\nabla V\|$ on $\mathcal{D}$
  (counterexample `unbounded_gradient_on_bounded_open_interval` in `OptimalScheduling.lean`), so
  attaining a uniform bound $M$ requires boundedness of $\|\nabla V\|$ on $\mathcal{D}$ (via
  explicit $M$, `BddAbove` in `hasMinInterEventTime_eventFunc2_of_bddAbove`,
  `LipschitzOnWith L_g (gradient V) D` in
  `hasMinInterEventTime_eventFunc2_of_isBounded_of_lipschitz`, or
  `ContinuousOn (gradient V) (closure D)` in `hasMinInterEventTime_eventFunc2_of_isBounded`).
  Moreover, `tauTilde` requires $0 < l_u$ to avoid dividing by $0$, while in the degenerate case
  $M l_u = 0$ the event function stays strictly negative and never triggers
  (`eventFunc2_neg_on_Icc_of_mul_eq_zero`, `not_isTriggeredSchedule_eventFunc2_of_mul_eq_zero`).
-/

public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2507_14653

/-! ## 1. Dwell-Time Formula and Monotonicity -/

section PaperTau

/-- Inter-event dwell-time lower bound `(1 / lf) * log ((P + 1) / (P + lu / (1 + lu)))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def paperTau (lf lu P : ℝ) : ℝ :=
  (1 / lf) * Real.log ((P + 1) / (P + lu / (1 + lu)))
lemma paperTau_def (lf lu P : ℝ) :
    paperTau lf lu P = (1 / lf) * Real.log ((P + 1) / (P + lu / (1 + lu))) := rfl
@[simp, grind =] theorem paperTau_apply (lf lu P : ℝ) :
    paperTau lf lu P = (1 / lf) * Real.log ((P + 1) / (P + lu / (1 + lu))) := rfl

/-- Exact equivalence between the general Riccati threshold dwell time and `paperTau`. -/
theorem riccatiThresholdTau_eq_paperTau {lf lu P : ℝ} (hlf : 0 < lf) (hlu : 0 ≤ lu)
    (hP : 0 < P) : ODE.riccatiThresholdTau lf (lf * lu) (1 / P) = paperTau lf lu P := by
  rw [ODE.riccatiThresholdTau_def, paperTau_def, ← one_div lf]
  have h1 : (0 : ℝ) < 1 + lu := by positivity
  have h2 : (0 : ℝ) < lf + lf * lu * (1 + 1 / P) := by positivity
  have h3 : (0 : ℝ) < P + lu / (1 + lu) := add_pos_of_pos_of_nonneg hP (div_nonneg hlu h1.le)
  congr 2; field_simp [hlf.ne', hP.ne', h1.ne', h2.ne', h3.ne']; ring

/-- Positivity of `paperTau lf lu P` when `0 < lf`, `0 ≤ lu`, and `0 < P`. -/
theorem paperTau_pos {lf lu P : ℝ} (hlf : 0 < lf) (hlu : 0 ≤ lu) (hP : 0 < P) :
    0 < paperTau lf lu P := riccatiThresholdTau_eq_paperTau hlf hlu hP ▸
  ODE.riccatiThresholdTau_pos hlf (mul_nonneg hlf.le hlu) (one_div_pos.mpr hP)

/-- Strict antitonicity of `paperTau lf lu P` in the controller Lipschitz constant `lu ≥ 0`. -/
theorem paperTau_strictAnti_lu {lf P lu₁ lu₂ : ℝ} (hlf : 0 < lf) (hP : 0 < P)
    (hlu₁ : 0 ≤ lu₁) (hlu : lu₁ < lu₂) : paperTau lf lu₂ P < paperTau lf lu₁ P := by
  rw [paperTau_apply, paperTau_apply]
  have h1 : (0 : ℝ) < 1 + lu₁ := by positivity
  have h2 : (0 : ℝ) < 1 + lu₂ := by linarith
  have hq : lu₁ / (1 + lu₁) < lu₂ / (1 + lu₂) := by rw [div_lt_div_iff₀ h1 h2]; nlinarith
  have hd₁ : 0 < P + lu₁ / (1 + lu₁) := add_pos_of_pos_of_nonneg hP (div_nonneg hlu₁ h1.le)
  have hd₂ : 0 < P + lu₂ / (1 + lu₂) :=
    add_pos_of_pos_of_nonneg hP (div_nonneg (hlu₁.trans hlu.le) h2.le)
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos (by positivity) hd₂)
    (div_lt_div_of_pos_left (by positivity) hd₁ (by linarith))) (one_div_pos.mpr hlf)

/-- Strict antitonicity of `paperTau lf lu P` in the gain ratio `P > 0`. -/
theorem paperTau_strictAnti_P {lf lu P₁ P₂ : ℝ} (hlf : 0 < lf) (hlu : 0 ≤ lu)
    (hP₁ : 0 < P₁) (hP : P₁ < P₂) : paperTau lf lu P₂ < paperTau lf lu P₁ := by
  rw [paperTau_apply, paperTau_apply]
  have h1lu : (0 : ℝ) < 1 + lu := by positivity
  have hq_lt : lu / (1 + lu) < 1 := (div_lt_one h1lu).mpr (by linarith)
  have hd₁ : 0 < P₁ + lu / (1 + lu) := add_pos_of_pos_of_nonneg hP₁ (div_nonneg hlu h1lu.le)
  have hd₂ : 0 < P₂ + lu / (1 + lu) := by linarith
  have hsplit : ∀ P : ℝ, 0 < P →
      (P + 1) / (P + lu / (1 + lu)) = 1 + (1 - lu / (1 + lu)) / (P + lu / (1 + lu)) := by
    intro P hPp; have hd : 0 < P * (1 + lu) + lu := add_pos_of_pos_of_nonneg (mul_pos hPp h1lu) hlu
    have hd' : 0 < P + lu / (1 + lu) := add_pos_of_pos_of_nonneg hPp (div_nonneg hlu h1lu.le)
    field_simp [hd.ne', hd'.ne', h1lu.ne']; ring
  rw [hsplit P₁ hP₁, hsplit P₂ (hP₁.trans hP)]
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (add_pos zero_lt_one (div_pos (by linarith) hd₂)) (by gcongr))
    (one_div_pos.mpr hlf)

/-- Strict antitonicity of `paperTau lf lu (kappa * lu)` in `lu > 0` for fixed `kappa > 0`. -/
theorem paperTau_simplified_strictAnti_lu {lf kappa lu₁ lu₂ : ℝ} (hlf : 0 < lf)
    (hκ : 0 < kappa) (hlu₁ : 0 < lu₁) (hlu : lu₁ < lu₂) :
    paperTau lf lu₂ (kappa * lu₂) < paperTau lf lu₁ (kappa * lu₁) := by
  rw [paperTau_apply, paperTau_apply]
  have hid : ∀ l : ℝ, 0 < l → (kappa * l + 1) / (kappa * l + l / (1 + l)) =
      1 + 1 / (kappa * l ^ 2 + (kappa + 1) * l) := fun l hl ↦ by
    have h1 : (0 : ℝ) < 1 + l := by positivity
    have h2 : (0 : ℝ) < kappa * l + l / (1 + l) := by positivity
    have h3 : (0 : ℝ) < kappa * l ^ 2 + (kappa + 1) * l := by positivity
    field_simp [h1.ne', h2.ne', h3.ne']; ring
  have hlu₂ : 0 < lu₂ := hlu₁.trans hlu; rw [hid lu₁ hlu₁, hid lu₂ hlu₂]
  have hpoly : kappa * lu₁ ^ 2 + (kappa + 1) * lu₁ < kappa * lu₂ ^ 2 + (kappa + 1) * lu₂ := by
    have : lu₁ ^ 2 < lu₂ ^ 2 := by nlinarith
    nlinarith
  have hd₂ : 0 < kappa * lu₂ ^ 2 + (kappa + 1) * lu₂ := by positivity
  have hd₁ : 0 < kappa * lu₁ ^ 2 + (kappa + 1) * lu₁ := by positivity
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (add_pos zero_lt_one (one_div_pos.mpr hd₂)) (by gcongr))
    (one_div_pos.mpr hlf)

end PaperTau

/-! ## 2. Class-K Event Function and Riccati Inter-Event Lower Bound -/

section EventFuncThm31

/-- Class-$\mathcal{K}$ event function `h(x, e) = α ‖x‖ - γ ‖e‖`, positive before trigger. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eventFuncThm31 {E : Type*} [Norm E] (α γ : ℝ → ℝ) (x e : E) : ℝ := α ‖x‖ - γ ‖e‖
lemma eventFuncThm31_def {E : Type*} [Norm E] (α γ : ℝ → ℝ) (x e : E) :
    eventFuncThm31 α γ x e = α ‖x‖ - γ ‖e‖ := rfl
@[simp, grind =] theorem eventFuncThm31_apply {E : Type*} [Norm E] (α γ : ℝ → ℝ) (x e : E) :
    eventFuncThm31 α γ x e = α ‖x‖ - γ ‖e‖ := rfl

/-- At zero measurement error `e = 0`, `eventFuncThm31` equals `α ‖x‖` when `γ 0 = 0`. -/
theorem eventFuncThm31_zero_error {E : Type*} [SeminormedAddCommGroup E] {α γ : ℝ → ℝ}
    (hγ0 : γ 0 = 0) (x : E) : eventFuncThm31 α γ x 0 = α ‖x‖ := by simp [hγ0]

/-- Intermediate value existence and uniqueness for a class-$\mathcal{K}$ function on `[0, ∞)`. -/
theorem exists_classK_apply_eq {α : ℝ → ℝ} (hα : ODE.IsClassK α) {y : ℝ} (hy0 : 0 ≤ y)
    (hym : ∃ M ≥ (0 : ℝ), y ≤ α M) : ∃! r : ℝ, 0 ≤ r ∧ α r = y := by
  obtain ⟨M, hM0, hyM⟩ := hym
  obtain ⟨r, hr, hαr⟩ := intermediate_value_Icc hM0 (hα.continuousOn.mono fun _ hx ↦ hx.1)
    (⟨by rw [hα.map_zero]; exact hy0, hyM⟩ : y ∈ Icc (α 0) (α M))
  refine ⟨r, ⟨hr.1, hαr⟩, fun s ⟨hs0, hαs⟩ ↦ ?_⟩
  rcases lt_trichotomy s r with hlt | rfl | hgt
  · exact absurd (hα.strictMonoOn hs0 hr.1 hlt) (by rw [hαs, hαr]; exact lt_irrefl _)
  · rfl
  · exact absurd (hα.strictMonoOn hr.1 hs0 hgt) (by rw [hαs, hαr]; exact lt_irrefl _)

/-- Recovering `γ r ≤ α (P * r)` from `invFunOn α (Ici 0) (γ r) ≤ P * r` on the range of `α`. -/
theorem le_of_classK_inv {α γ : ℝ → ℝ} {P : ℝ} (hα : ODE.IsClassK α) (hP : 0 ≤ P)
    (hrange : ∀ r ≥ (0 : ℝ), ∃ s ≥ (0 : ℝ), α s = γ r)
    (hinv : ∀ r ≥ (0 : ℝ), Function.invFunOn α (Ici 0) (γ r) ≤ P * r) :
    ∀ r ≥ (0 : ℝ), γ r ≤ α (P * r) := fun r hr ↦ by
  have hex : ∃ s ∈ Ici (0 : ℝ), α s = γ r := hrange r hr
  exact (Function.invFunOn_eq hex) ▸
    hα.monotoneOn (Function.invFunOn_mem hex) (mul_nonneg hP hr) (hinv r hr)

/-- Equivalence between `∀ r ≥ 0, γ r ≤ α (P * r)` and well-definedness plus boundedness of
`Function.invFunOn α (Ici 0) (γ r) ≤ P * r`. -/
theorem classK_inv_le_iff {α γ : ℝ → ℝ} {P : ℝ} (hα : ODE.IsClassK α) (hγ : ODE.IsClassK γ)
    (hP : 0 ≤ P) : (∀ r ≥ (0 : ℝ), γ r ≤ α (P * r)) ↔
      (∀ r ≥ (0 : ℝ), ∃ s ≥ (0 : ℝ), α s = γ r) ∧
        (∀ r ≥ (0 : ℝ), Function.invFunOn α (Ici 0) (γ r) ≤ P * r) := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, hi⟩ ↦ le_of_classK_inv hα hP hr hi⟩
  have hrange : ∀ r ≥ (0 : ℝ), ∃ s ≥ (0 : ℝ), α s = γ r := fun r hr ↦ by
    obtain ⟨s, hs, _⟩ := exists_classK_apply_eq hα (hγ.nonneg hr) ⟨P * r, mul_nonneg hP hr, h r hr⟩
    exact ⟨s, hs⟩
  refine ⟨hrange, fun r hr ↦ ?_⟩
  have hex : ∃ s ∈ Ici (0 : ℝ), α s = γ r := hrange r hr
  exact hα.le_of_apply_le (Function.invFunOn_mem hex) (mul_nonneg hP hr)
    ((Function.invFunOn_eq hex).symm ▸ h r hr)

private lemma apply_firstTriggerTime_eq_zero {E : Type*} [Sub E] {h : E → E → ℝ} {x : ℝ → E}
    {t₀ : ℝ} (hS : {t : ℝ | t₀ < t ∧ h (x t) (x t₀ - x t) = 0}.Nonempty)
    (hcont : ContinuousWithinAt (fun t ↦ h (x t) (x t₀ - x t)) (Ici t₀)
      (firstTriggerTime h x t₀)) :
    h (x (firstTriggerTime h x t₀)) (x t₀ - x (firstTriggerTime h x t₀)) = 0 := by
  let S : Set ℝ := {t : ℝ | t₀ < t ∧ h (x t) (x t₀ - x t) = 0}
  let t₁ := firstTriggerTime h x t₀; have ht₁_eq : t₁ = sInf S := firstTriggerTime_def h x t₀
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hcont (isOpen_compl_singleton.mem_nhds hne))
  obtain ⟨t, htS, hlt⟩ := exists_lt_of_csInf_lt hS (ht₁_eq ▸ lt_add_of_pos_right t₁ hδ)
  have ht₁_le : t₁ ≤ t := ht₁_eq ▸ csInf_le ⟨t₀, fun _ hs ↦ hs.1.le⟩ htS
  have hmem : t ∈ Metric.ball t₁ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁_le)]; linarith
  exact hball ⟨hmem, htS.1.le⟩ htS.2

private lemma hasMinInterEventTime_of_firstTriggerTime {E : Type*} [Sub E] {h : E → E → ℝ}
    {x : ℝ → E} {ts : ℕ → ℝ} {t₀ τ : ℝ} (hts : IsTriggeredSchedule h x ts t₀)
    (hstep : ∀ k : ℕ, ts k + τ ≤ firstTriggerTime h x (ts k)) : HasMinInterEventTime ts τ :=
  fun k ↦ by linarith [(hts.2.2.2 k).2, hstep k]

private lemma continuousOn_eventFuncThm31 {E : Type*} [NormedAddCommGroup E] {α γ : ℝ → ℝ}
    {x : ℝ → E} {t₀ : ℝ} (hα : ODE.IsClassK α) (hγ : ODE.IsClassK γ)
    (hx_cont : ContinuousOn x (Ici t₀)) :
    ContinuousOn (fun t ↦ eventFuncThm31 α γ (x t) (x t₀ - x t)) (Ici t₀) := by
  have h1 : ContinuousOn (fun t ↦ α ‖x t‖) (Ici t₀) :=
    hα.continuousOn.comp hx_cont.norm fun _ _ ↦ norm_nonneg _
  have h2 : ContinuousOn (fun t ↦ γ ‖x t₀ - x t‖) (Ici t₀) :=
    hγ.continuousOn.comp ((continuousOn_const (c := x t₀)).sub hx_cont).norm
      fun _ _ ↦ norm_nonneg _
  simpa only [eventFuncThm31_apply] using h1.fun_sub h2

/-- Nonvanishing of `x (ts k)` at every switching instant along a continuous triggered schedule
for `eventFuncThm31`. -/
theorem forall_ne_zero_of_isTriggeredSchedule_eventFuncThm31 {E : Type*} [NormedAddCommGroup E]
    {α γ : ℝ → ℝ} {x : ℝ → E} {ts : ℕ → ℝ} {t₀ : ℝ} (hα : ODE.IsClassK α)
    (hγ : ODE.IsClassK γ) (hts : IsTriggeredSchedule (eventFuncThm31 α γ) x ts t₀)
    (hx_cont : ContinuousOn x (Ici t₀)) (hx₀ : x t₀ ≠ 0) : ∀ k : ℕ, x (ts k) ≠ 0 := fun k ↦ by
  induction k with
  | zero => simpa only [hts.1] using hx₀
  | succ k ih =>
      obtain ⟨hS, heq⟩ := hts.2.2.2 k
      have hk0 : t₀ ≤ ts k := hts.1 ▸ hts.2.1.monotone (Nat.zero_le k)
      have hcont_k := continuousOn_eventFuncThm31 hα hγ (hx_cont.mono (Ici_subset_Ici.mpr hk0))
      have hk1 : ts k ≤ firstTriggerTime (eventFuncThm31 α γ) x (ts k) := by
        rw [firstTriggerTime_def]; exact le_csInf hS fun _ ht ↦ ht.1.le
      have hzero : eventFuncThm31 α γ (x (ts (k + 1))) (x (ts k) - x (ts (k + 1))) = 0 :=
        heq ▸ apply_firstTriggerTime_eq_zero hS (hcont_k _ hk1)
      intro hx_eq
      rw [hx_eq, sub_zero, eventFuncThm31_apply, norm_zero, hα.map_zero, zero_sub] at hzero
      linarith [hγ.pos (norm_pos_iff.mpr ih)]

/-- Stability companion to `eventFuncThm31`: if `⟪∇V x, f x (u (x + e))⟫ ≤ -α ‖x‖ + γ ‖e‖` and
`0 ≤ eventFuncThm31 α γ x e`, then `⟪∇V x, f x (u (x + e))⟫ ≤ 0`. -/
theorem lyapunov_le_zero_of_eventFuncThm31_nonneg {E U : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V : E → ℝ} {f : E → U → E} {u : E → U}
    {α γ : ℝ → ℝ} {x e : E} (hlyap : ⟪gradient V x, f x (u (x + e))⟫ ≤ -α ‖x‖ + γ ‖e‖)
    (hevent : 0 ≤ eventFuncThm31 α γ x e) : ⟪gradient V x, f x (u (x + e))⟫ ≤ 0 := by
  rw [eventFuncThm31_apply] at hevent; linarith

section RiccatiThm31

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup U]
variable {D : Set E} {f : E → U → E} {u : E → U} {α γ : ℝ → ℝ}

/-- **Riccati inter-event comparison**: along any ZOH trajectory remaining in `D` on
`[t₀, t₀ + Δ]` with `0 ≤ Δ < paperTau lf lu P` and `x t₀ ≠ 0`, `‖x t‖ > 0` and
`‖x t₀ - x t‖ < (1 / P) * ‖x t‖` for all `t ∈ [t₀, t₀ + Δ]`. -/
theorem interEvent_riccati_comparison {lf lu P t₀ Δ : ℝ} {x : ℝ → E} (h0D : (0 : E) ∈ D)
    (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 ≤ lu) (hP : 0 < P)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ < paperTau lf lu P) (hx_cont : ContinuousOn x (Icc t₀ (t₀ + Δ)))
    (hxD : ∀ t ∈ Icc t₀ (t₀ + Δ), x t ∈ D) (hx₀ : x t₀ ≠ 0)
    (hx : ∀ t ∈ Ico t₀ (t₀ + Δ), HasDerivWithinAt x (f (x t) (u (x t₀))) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + Δ)) : 0 < ‖x t‖ ∧ ‖x t₀ - x t‖ < (1 / P) * ‖x t‖ := by
  have hΔ' : Δ < ODE.riccatiThresholdTau lf (lf * lu) (1 / P) :=
    (riccatiThresholdTau_eq_paperTau hlf hlu hP).symm ▸ hΔ
  refine ODE.norm_lt_mul_of_lt_riccatiThresholdTau hlf (mul_nonneg hlf.le hlu)
    (one_div_pos.mpr hP) hΔ0 hΔ' hx_cont (continuousOn_const.sub hx_cont) hx
    (fun s hs ↦ ((hasDerivWithinAt_const s (Ici s) (x t₀)).sub (hx s hs)).congr_deriv (by simp))
    (sub_self _) hx₀ (fun _ _ ↦ (NormedSpace.normTangentPos_le_norm _ _).trans_eq (norm_neg _))
    (fun s hs ↦ ?_) ht
  have hf_bd : ‖f (x s) (u (x t₀))‖ ≤ lf * (‖x s‖ + ‖u (x t₀) - u 0‖) := by
    simpa only [hu0, hf0, sub_zero] using hf (x s) (hxD s (Ico_subset_Icc_self hs)) 0 h0D _ (u 0)
  have hu_bd : ‖u (x t₀) - u 0‖ ≤ lu * (‖x s‖ + ‖x t₀ - x s‖) := by
    have h1 := hu (x t₀) (hxD t₀ ⟨le_rfl, by linarith⟩) 0 h0D; rw [sub_zero] at h1
    have htri : ‖x t₀‖ ≤ ‖x s‖ + ‖x t₀ - x s‖ := by
      simpa only [add_sub_cancel] using norm_add_le (x s) (x t₀ - x s)
    exact h1.trans (mul_le_mul_of_nonneg_left htri hlu)
  calc ‖f (x s) (u (x t₀))‖ ≤ lf * (‖x s‖ + ‖u (x t₀) - u 0‖) := hf_bd
    _ ≤ lf * (‖x s‖ + lu * (‖x s‖ + ‖x t₀ - x s‖)) := by gcongr
    _ = lf * ‖x s‖ + (lf * lu) * (‖x s‖ + ‖x t₀ - x s‖) := by ring

/-- Strict positivity of `eventFuncThm31` on `[t₀, t₀ + paperTau lf lu P)` along a ZOH solution. -/
theorem eventFuncThm31_pos_of_lt_paperTau {lf lu P t₀ : ℝ} {x : ℝ → E} (h0D : (0 : E) ∈ D)
    (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 ≤ lu) (hP_pos : 0 < P)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hγ : ODE.IsClassK γ) (hP : ∀ r ≥ (0 : ℝ), γ r ≤ α (P * r))
    (hx_cont : ContinuousOn x (Ico t₀ (t₀ + paperTau lf lu P)))
    (hxD : ∀ t ∈ Ico t₀ (t₀ + paperTau lf lu P), x t ∈ D) (hx₀ : x t₀ ≠ 0)
    (hx : ∀ t ∈ Ico t₀ (t₀ + paperTau lf lu P), HasDerivWithinAt x (f (x t) (u (x t₀))) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ico t₀ (t₀ + paperTau lf lu P)) :
    0 < eventFuncThm31 α γ (x t) (x t₀ - x t) := by
  rcases ht.1.eq_or_lt with rfl | hlt
  · rw [sub_self, eventFuncThm31_zero_error hγ.map_zero]; exact hα.pos (norm_pos_iff.mpr hx₀)
  · have hsub : Icc t₀ t ⊆ Ico t₀ (t₀ + paperTau lf lu P) := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hcomp := interEvent_riccati_comparison (D := D) (f := f) (u := u) (Δ := t - t₀) h0D hf0
      hu0 hlf hlu hP_pos hf hu (sub_nonneg.mpr hlt.le) (by linarith [ht.2])
      (by simpa only [add_sub_cancel] using hx_cont.mono hsub)
      (fun s hs ↦ hxD s (hsub (by simpa only [add_sub_cancel] using hs))) hx₀
      (fun s hs ↦ hx s (hsub (Ico_subset_Icc_self (by simpa only [add_sub_cancel] using hs))))
      (t := t) (by simpa only [add_sub_cancel] using ⟨hlt.le, le_rfl⟩)
    have hlt_norm : P * ‖x t₀ - x t‖ < ‖x t‖ := by
      have h1 := mul_lt_mul_of_pos_left hcomp.2 hP_pos
      simpa only [one_div, mul_inv_cancel_left₀ hP_pos.ne'] using h1
    have h1 := hα.strictMonoOn (mul_nonneg hP_pos.le (norm_nonneg _)) (norm_nonneg _) hlt_norm
    rw [eventFuncThm31_apply]; linarith [hP _ (norm_nonneg (x t₀ - x t))]

/-- Lower bound on the first triggering time of `eventFuncThm31` when `x` is continuous on `[t₀, ∞)`
and follows the held-control ODE up to `firstTriggerTime`. -/
theorem paperTau_le_firstTriggerTime_eventFuncThm31 {lf lu P t₀ : ℝ} {x : ℝ → E}
    (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 ≤ lu)
    (hP_pos : 0 < P)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hγ : ODE.IsClassK γ) (hP : ∀ r ≥ (0 : ℝ), γ r ≤ α (P * r))
    (hS : {t : ℝ | t₀ < t ∧ eventFuncThm31 α γ (x t) (x t₀ - x t) = 0}.Nonempty)
    (hx_cont : ContinuousOn x (Ici t₀))
    (hxD : ∀ t ∈ Icc t₀ (firstTriggerTime (eventFuncThm31 α γ) x t₀), x t ∈ D) (hx₀ : x t₀ ≠ 0)
    (hx : ∀ t ∈ Ico t₀ (firstTriggerTime (eventFuncThm31 α γ) x t₀),
      HasDerivWithinAt x (f (x t) (u (x t₀))) (Ici t) t) :
    t₀ + paperTau lf lu P ≤ firstTriggerTime (eventFuncThm31 α γ) x t₀ := by
  let t₁ := firstTriggerTime (eventFuncThm31 α γ) x t₀
  have ht₀_le : t₀ ≤ t₁ := by
    change t₀ ≤ firstTriggerTime (eventFuncThm31 α γ) x t₀
    rw [firstTriggerTime_def]; exact le_csInf hS fun _ ht ↦ ht.1.le
  have hzero :=
    apply_firstTriggerTime_eq_zero hS (continuousOn_eventFuncThm31 hα hγ hx_cont t₁ ht₀_le)
  by_contra hlt
  have hcomp := interEvent_riccati_comparison (D := D) (f := f) (u := u) (Δ := t₁ - t₀) h0D hf0
    hu0 hlf hlu hP_pos hf hu (sub_nonneg.mpr ht₀_le) (by linarith [not_le.mp hlt])
    (by simpa only [add_sub_cancel] using hx_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hxD s (by simpa only [add_sub_cancel] using hs)) hx₀
    (fun s hs ↦ hx s (by simpa only [add_sub_cancel] using hs))
    (t := t₁) (by simpa only [add_sub_cancel] using ⟨ht₀_le, le_rfl⟩)
  have hlt_norm : P * ‖x t₀ - x t₁‖ < ‖x t₁‖ := by
    have h1 := mul_lt_mul_of_pos_left hcomp.2 hP_pos
    simpa only [one_div, mul_inv_cancel_left₀ hP_pos.ne'] using h1
  have h1 := hα.strictMonoOn (mul_nonneg hP_pos.le (norm_nonneg _)) (norm_nonneg _) hlt_norm
  rw [eventFuncThm31_apply] at hzero; linarith [hP _ (norm_nonneg (x t₀ - x t₁))]

private lemma forall_ne_zero_of_isTriggeredSchedule_zero {lf t₀ : ℝ} {h : E → E → ℝ}
    {x : ℝ → E} {ts : ℕ → ℝ} (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0)
    (hh0 : h 0 0 = 0)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hts : IsTriggeredSchedule h x ts t₀) (hx_cont : ContinuousOn x (Ici t₀))
    (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t) :
    ∀ k : ℕ, x (ts k) ≠ 0 := fun k hxk ↦ by
  have hk_lt : ts k < ts (k + 1) := hts.2.1 (Nat.lt_succ_self k)
  have hk0 : t₀ ≤ ts k := hts.1 ▸ hts.2.1.monotone (Nat.zero_le k)
  let b := (ts k + ts (k + 1)) / 2
  have hkb : ts k < b := by dsimp only [b]; linarith
  have hb_lt : b < ts (k + 1) := by dsimp only [b]; linarith
  have hsub : Icc (ts k) b ⊆ Ici t₀ := fun _ hs ↦ hk0.trans hs.1
  have hnorm_cont : ContinuousOn (fun s ↦ ‖x s‖ ^ 2) (Icc (ts k) b) :=
    (hx_cont.mono hsub).norm.pow 2
  have hnorm_d : ∀ s ∈ Ico (ts k) b,
      HasDerivWithinAt (fun r ↦ ‖x r‖ ^ 2) (2 * ⟪x s, f (x s) 0⟫) (Ici s) s := fun s hs ↦ by
    have hxs := hx k s ⟨hs.1, hs.2.trans hb_lt⟩
    rw [hxk, hu0] at hxs
    exact ODE.hasDerivWithinAt_norm_sq hxs
  have hnorm_le : ∀ s ∈ Ico (ts k) b,
      2 * ⟪x s, f (x s) 0⟫ ≤ -(-(2 * lf)) * ‖x s‖ ^ 2 := fun s hs ↦ by
    have hsD : x s ∈ D := hxD s (hk0.trans hs.1)
    have hf_bd : ‖f (x s) 0‖ ≤ lf * ‖x s‖ := by
      simpa only [hf0, sub_zero, norm_zero, add_zero] using hf (x s) hsD 0 h0D 0 0
    have h1 : ⟪x s, f (x s) 0⟫ ≤ ‖x s‖ * ‖f (x s) 0‖ := real_inner_le_norm _ _
    have h2 : ‖x s‖ * ‖f (x s) 0‖ ≤ lf * ‖x s‖ ^ 2 := by
      calc ‖x s‖ * ‖f (x s) 0‖ ≤ ‖x s‖ * (lf * ‖x s‖) :=
            mul_le_mul_of_nonneg_left hf_bd (norm_nonneg _)
        _ = lf * ‖x s‖ ^ 2 := by ring
    linarith
  have hxb_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hnorm_cont hnorm_d hnorm_le
    ⟨hkb.le, le_rfl⟩
  rw [hxk, norm_zero, zero_pow two_ne_zero, zero_mul] at hxb_le
  have hxb : x b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hxb_le (sq_nonneg _)))
  have hev : h (x b) (x (ts k) - x b) = 0 := by rw [hxb, hxk, sub_zero, hh0]
  obtain ⟨_, heq⟩ := hts.2.2.2 k
  have hbdd : BddBelow {t : ℝ | ts k < t ∧ h (x t) (x (ts k) - x t) = 0} :=
    ⟨ts k, fun _ hm ↦ hm.1.le⟩
  have hle : ts (k + 1) ≤ b := by
    rw [heq, firstTriggerTime_def]; exact csInf_le hbdd ⟨hkb, hev⟩
  linarith

/-- Uniform minimum inter-event time `paperTau lf lu P` for any triggered schedule of
`eventFuncThm31 α γ` whose trajectory remains in `D`. -/
theorem hasMinInterEventTime_eventFuncThm31 {lf lu P t₀ : ℝ} {x : ℝ → E} {ts : ℕ → ℝ}
    (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 ≤ lu)
    (hP_pos : 0 < P)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hγ : ODE.IsClassK γ) (hP : ∀ r ≥ (0 : ℝ), γ r ≤ α (P * r))
    (hts : IsTriggeredSchedule (eventFuncThm31 α γ) x ts t₀) (hx_cont : ContinuousOn x (Ici t₀))
    (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t) :
    HasMinInterEventTime ts (paperTau lf lu P) := by
  have hne := forall_ne_zero_of_isTriggeredSchedule_zero h0D hf0 hu0
    (by simp [eventFuncThm31_apply, hα.map_zero, hγ.map_zero]) hf hts hx_cont hxD hx
  refine hasMinInterEventTime_of_firstTriggerTime hts fun k ↦ ?_
  obtain ⟨hS, heq⟩ := hts.2.2.2 k
  have hk0 : t₀ ≤ ts k := hts.1 ▸ hts.2.1.monotone (Nat.zero_le k)
  exact paperTau_le_firstTriggerTime_eventFuncThm31 h0D hf0 hu0 hlf hlu hP_pos hf hu hα hγ hP hS
    (hx_cont.mono (Ici_subset_Ici.mpr hk0)) (fun t ht ↦ hxD t (hk0.trans ht.1)) (hne k)
    (fun t ht ↦ hx k t (heq ▸ ht))

/-- Minimum inter-event time `paperTau lf lu P` realized on `etcSwitchTrajectory` under
`eventFuncThm31`. -/
theorem etcSwitchTrajectory_hasMinInterEventTime_eventFuncThm31 [CompleteSpace E] {lf lu P : ℝ}
    {ts : ℕ → ℝ} {K : ℝ≥0} (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold))
    {x₀ : E} (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 ≤ lu)
    (hP_pos : 0 < P)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hγ : ODE.IsClassK γ) (hP : ∀ r ≥ (0 : ℝ), γ r ≤ α (P * r))
    (hts : IsTriggeredSchedule (eventFuncThm31 α γ) (etcSwitchTrajectory f u ts hvf x₀) ts 0)
    (hxD : ∀ t ≥ (0 : ℝ), etcSwitchTrajectory f u ts hvf x₀ t ∈ D) :
    HasMinInterEventTime ts (paperTau lf lu P) :=
  hasMinInterEventTime_eventFuncThm31 h0D hf0 hu0 hlf hlu hP_pos hf hu hα hγ hP hts
    (etcSwitchTrajectory_continuous hts.1 hts.2.1 hts.2.2.1 f u hvf x₀).continuousOn hxD
    fun _ _ ht ↦ etcSwitchTrajectory_hasDerivWithinAt hts.2.1 f u hvf x₀ ht

end RiccatiThm31

end EventFuncThm31

/-! ## 3. Gradient-Splitting Event Function, Dwell Bounds, and `σ`-Margin Decay -/

section EventFunc2

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {D : Set E} {V : E → ℝ} {f : E → U → E} {u : E → U} {α : ℝ → ℝ}

/-- Gradient-splitting event function `h̃(x, e) = ⟪∇V x, f x (u (x + e)) - f x (u x)⟫ - α ‖x‖`,
negative before triggering. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eventFunc2 (V : E → ℝ) (f : E → U → E) (u : E → U) (α : ℝ → ℝ) (x e : E) : ℝ :=
  ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ - α ‖x‖
lemma eventFunc2_def (V : E → ℝ) (f : E → U → E) (u : E → U) (α : ℝ → ℝ) (x e : E) :
    eventFunc2 V f u α x e = ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ - α ‖x‖ := rfl
@[simp, grind =] theorem eventFunc2_apply (V : E → ℝ) (f : E → U → E) (u : E → U) (α : ℝ → ℝ)
    (x e : E) : eventFunc2 V f u α x e = ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ - α ‖x‖ := rfl

/-- At zero measurement error `e = 0`, `eventFunc2` simplifies to `-α ‖x‖`. -/
theorem eventFunc2_zero_error (V : E → ℝ) (f : E → U → E) (u : E → U) (α : ℝ → ℝ) (x : E) :
    eventFunc2 V f u α x 0 = -α ‖x‖ := by simp

/-- Margin-scaled gradient-splitting event function
`h̃_σ(x, e) = ⟪∇V x, f x (u (x + e)) - f x (u x)⟫ - σ * α ‖x‖`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eventFunc2Sigma (V : E → ℝ) (f : E → U → E) (u : E → U) (α : ℝ → ℝ) (σ : ℝ)
    (x e : E) : ℝ := ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ - σ * α ‖x‖
lemma eventFunc2Sigma_def (V : E → ℝ) (f : E → U → E) (u : E → U) (α : ℝ → ℝ) (σ : ℝ)
    (x e : E) : eventFunc2Sigma V f u α σ x e =
      ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ - σ * α ‖x‖ := rfl
@[simp, grind =] theorem eventFunc2Sigma_apply (V : E → ℝ) (f : E → U → E) (u : E → U)
    (α : ℝ → ℝ) (σ : ℝ) (x e : E) : eventFunc2Sigma V f u α σ x e =
      ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ - σ * α ‖x‖ := rfl

/-- At zero measurement error `e = 0`, `eventFunc2Sigma` equals `-(σ * α ‖x‖)`. -/
theorem eventFunc2Sigma_zero_error (V : E → ℝ) (f : E → U → E) (u : E → U) (α : ℝ → ℝ) (σ : ℝ)
    (x : E) : eventFunc2Sigma V f u α σ x 0 = -(σ * α ‖x‖) := by simp

/-- At `σ = 1`, `eventFunc2Sigma` coincides with `eventFunc2`. -/
theorem eventFunc2Sigma_one (V : E → ℝ) (f : E → U → E) (u : E → U) (α : ℝ → ℝ)
    (x e : E) : eventFunc2Sigma V f u α 1 x e = eventFunc2 V f u α x e := by simp

/-- Combining the splitting inequalities yields the coupled Lyapunov Lie-derivative bound. -/
theorem group1_group2_implies_lyapunov {γ : ℝ → ℝ} {x e : E}
    (hg1 : ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ ≤ γ ‖e‖)
    (hg2 : ⟪gradient V x, f x (u x)⟫ ≤ -α ‖x‖) :
    ⟪gradient V x, f x (u (x + e))⟫ ≤ -α ‖x‖ + γ ‖e‖ := by
  rw [inner_sub_right] at hg1; linarith

/-- Pointwise Lyapunov dissipation bound `⟪∇V x, f x (u (x + e))⟫ ≤ -(1 - σ) * α ‖x‖` under
`eventFunc2Sigma V f u α σ x e ≤ 0`. -/
theorem inner_gradient_le_one_sub_sigma_mul_classK {σ : ℝ} {x e : E}
    (hg2 : ⟪gradient V x, f x (u x)⟫ ≤ -α ‖x‖) (hevent : eventFunc2Sigma V f u α σ x e ≤ 0) :
    ⟪gradient V x, f x (u (x + e))⟫ ≤ -(1 - σ) * α ‖x‖ := by
  rw [eventFunc2Sigma_apply, inner_sub_right] at hevent; linarith

/-- Positivity of `eventFuncThm31` together with the gradient-splitting bound implies strict
negativity of `eventFunc2`. -/
theorem eventFunc2_lt_zero_of_eventFuncThm31_pos {γ : ℝ → ℝ} {x e : E}
    (hg1 : ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ ≤ γ ‖e‖)
    (hpos : 0 < eventFuncThm31 α γ x e) : eventFunc2 V f u α x e < 0 := by
  rw [eventFuncThm31_apply] at hpos; rw [eventFunc2_apply]; linarith

/-- Under the gradient-splitting inequality along `x`, the first trigger time of `eventFuncThm31`
cannot exceed the first trigger time of `eventFunc2`. -/
theorem firstTriggerTime_eventFuncThm31_le_eventFunc2 {γ : ℝ → ℝ} {x : ℝ → E} {t₀ : ℝ}
    (hS2 : {t : ℝ | t₀ < t ∧ eventFunc2 V f u α (x t) (x t₀ - x t) = 0}.Nonempty)
    (hcont1 : ContinuousOn (fun t ↦ eventFuncThm31 α γ (x t) (x t₀ - x t)) (Ici t₀))
    (hinit1 : 0 < eventFuncThm31 α γ (x t₀) (x t₀ - x t₀))
    (hg1 : ∀ t > t₀, ⟪gradient V (x t), f (x t) (u (x t₀)) - f (x t) (u (x t))⟫ ≤
      γ ‖x t₀ - x t‖) :
    firstTriggerTime (eventFuncThm31 α γ) x t₀ ≤ firstTriggerTime (eventFunc2 V f u α) x t₀ := by
  rw [firstTriggerTime_def, firstTriggerTime_def]
  refine le_csInf hS2 fun t₂ ht₂ ↦ ?_
  have hg1_t₂ : ⟪gradient V (x t₂), f (x t₂) (u (x t₂ + (x t₀ - x t₂))) - f (x t₂) (u (x t₂))⟫ ≤
      γ ‖x t₀ - x t₂‖ := by simpa only [add_sub_cancel] using hg1 t₂ ht₂.1
  have hle1 : eventFuncThm31 α γ (x t₂) (x t₀ - x t₂) ≤ 0 := by
    by_contra hpos
    linarith [eventFunc2_lt_zero_of_eventFuncThm31_pos hg1_t₂ (not_le.mp hpos), ht₂.2]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht₂.1.le (hcont1.mono fun _ hr ↦ hr.1)
    (⟨hle1, hinit1.le⟩ : (0 : ℝ) ∈ Icc _ _)
  have hbdd : BddBelow {t : ℝ | t₀ < t ∧ eventFuncThm31 α γ (x t) (x t₀ - x t) = 0} :=
    ⟨t₀, fun _ h ↦ h.1.le⟩
  exact (csInf_le hbdd ⟨lt_of_le_of_ne hs.1 fun h ↦ hinit1.ne (h ▸ hs0.symm), hs0⟩).trans hs.2

/-- On a proper inner product space, a bounded set `D` with `gradient V` continuous on `closure D`
admits a uniform nonnegative bound `‖gradient V z‖ ≤ M` on `D`. -/
theorem exists_norm_gradient_le_of_isBounded [ProperSpace E] (hD_bdd : Bornology.IsBounded D)
    (hgrad : ContinuousOn (gradient V) (closure D)) :
    ∃ M ≥ (0 : ℝ), ∀ z ∈ D, ‖gradient V z‖ ≤ M := by
  obtain ⟨C, hC⟩ := hD_bdd.isCompact_closure.exists_bound_of_continuousOn hgrad
  exact ⟨max C 0, le_max_right C 0, fun z hz ↦ (hC z (subset_closure hz)).trans (le_max_left C 0)⟩

/-- Inter-event dwell-time lower bound for `eventFunc2` with gradient bound `M` and inverse
Lipschitz bound `lainv`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def tauTilde (lf lu M lainv : ℝ) : ℝ := paperTau lf lu ((M * lf) * lainv * lu)
lemma tauTilde_def (lf lu M lainv : ℝ) :
    tauTilde lf lu M lainv = paperTau lf lu ((M * lf) * lainv * lu) := rfl
@[simp, grind =] theorem tauTilde_apply (lf lu M lainv : ℝ) :
    tauTilde lf lu M lainv = paperTau lf lu ((M * lf) * lainv * lu) := rfl

/-- Positivity of `tauTilde lf lu M lainv` when `0 < lf`, `0 < lu`, `0 < M`, and `0 < lainv`. -/
theorem tauTilde_pos {lf lu M lainv : ℝ} (hlf : 0 < lf) (hlu : 0 < lu) (hM : 0 < M)
    (hlainv : 0 < lainv) : 0 < tauTilde lf lu M lainv := by
  rw [tauTilde_apply]; exact paperTau_pos hlf hlu.le (by positivity)

private lemma classK_mul_le_of_invLip {lf lu M lainv : ℝ} (hα : ODE.IsClassK α)
    (hlf : 0 < lf) (hlu : 0 ≤ lu) (hM : 0 ≤ M) (hlainv_pos : 0 < lainv)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁)) :
    ∀ r ≥ (0 : ℝ), (M * lf * lu) * r ≤ α (((M * lf) * lainv * lu) * r) := fun r hr ↦ by
  let P : ℝ := (M * lf) * lainv * lu
  have h1 := hlainv 0 (P * r) le_rfl (mul_nonneg (by positivity) hr)
  rw [sub_zero, hα.map_zero, sub_zero] at h1
  have h2 := div_le_div_of_nonneg_right h1 hlainv_pos.le
  rw [mul_div_cancel_left₀ _ hlainv_pos.ne'] at h2
  have hdiv : (P * r) / lainv = (M * lf * lu) * r := by dsimp only [P]; field_simp [hlainv_pos.ne']
  exact hdiv ▸ h2

private lemma invLip_const_mul {lainv σ : ℝ} (hσ : 0 < σ)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁)) :
    ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ (σ⁻¹ * lainv) * (σ * α r₂ - σ * α r₁) :=
  fun r₁ r₂ hr₁ h12 ↦ by
    rw [show (σ⁻¹ * lainv) * (σ * α r₂ - σ * α r₁) = lainv * (α r₂ - α r₁) by field_simp [hσ.ne']]
    exact hlainv r₁ r₂ hr₁ h12

private lemma exists_mem_Ico_of_divergent {ts : ℕ → ℝ} (ht_top : Tendsto ts atTop atTop)
    {t₀ s : ℝ} (ht₀ : ts 0 = t₀) (hs : t₀ ≤ s) : ∃ k : ℕ, s ∈ Ico (ts k) (ts (k + 1)) := by
  classical
  have hex : ∃ n : ℕ, s < ts n := (ht_top.eventually_gt_atTop s).exists
  let m : ℕ := Nat.find hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    have hspec := Nat.find_spec hex; dsimp only [m] at hm0; rw [hm0, ht₀] at hspec; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hspec : s < ts m := Nat.find_spec hex; rw [hk] at hspec
  refine ⟨k, ?_, hspec⟩; by_contra hlt; exact Nat.find_min hex (show k < m by omega) (not_le.mp hlt)

private lemma piecewise_hasDerivWithinAt_of_zoh (hD : IsOpen D) {ts : ℕ → ℝ} {t₀ : ℝ}
    {x : ℝ → E} (ht_top : Tendsto ts atTop atTop) (ht₀ : ts 0 = t₀) (hV : DifferentiableOn ℝ V D)
    (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)), HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t)
    {c : ℝ} (hdec : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      ⟪gradient V (x t), f (x t) (u (x (ts k)))⟫ ≤ -c * α ‖x t‖) :
    ∃ V' : ℝ → ℝ, (∀ s ∈ Ici t₀, HasDerivWithinAt (V ∘ x) (V' s) (Ici s) s) ∧
      (∀ s ∈ Ici t₀, V' s ≤ -c * α ‖x s‖) := by
  classical
  let kOf (s : ℝ) (hs : t₀ ≤ s) : ℕ := Classical.choose (exists_mem_Ico_of_divergent ht_top ht₀ hs)
  have hkOf_spec (s : ℝ) (hs : t₀ ≤ s) : s ∈ Ico (ts (kOf s hs)) (ts (kOf s hs + 1)) :=
    Classical.choose_spec (exists_mem_Ico_of_divergent ht_top ht₀ hs)
  let V' : ℝ → ℝ := fun s ↦
    if hs : t₀ ≤ s then ⟪gradient V (x s), f (x s) (u (x (ts (kOf s hs))))⟫ else 0
  refine ⟨V', fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [show V' s = ⟪gradient V (x s), f (x s) (u (x (ts (kOf s hs))))⟫ from dite_eq_left hs]
    have hg := (hV.differentiableAt (hD.mem_nhds (hxD s hs))).hasGradientAt.hasFDerivAt
    exact (hg.comp_hasDerivWithinAt s (hx (kOf s hs) s (hkOf_spec s hs))).congr_deriv
      InnerProductSpace.toDual_apply_apply
  · rw [show V' s = ⟪gradient V (x s), f (x s) (u (x (ts (kOf s hs))))⟫ from dite_eq_left hs]
    exact hdec (kOf s hs) s (hkOf_spec s hs)

private lemma antitoneOn_of_rightDeriv_nonpos {g g' : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContinuousOn g (Ici t₀)) (hgd : ∀ s ∈ Ici t₀, HasDerivWithinAt g (g' s) (Ici s) s)
    (hg' : ∀ s ∈ Ici t₀, g' s ≤ 0) : AntitoneOn g (Ici t₀) := fun a ha _ _ hab ↦ by
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (hg.mono (Ici_subset_Ici.mpr ha)) (fun s hs ↦ hgd s (ha.trans hs))
    (fun s hs ↦ by simpa using hg' s (ha.trans hs)) hab

/-- Monotonicity (non-increasing Lyapunov value) along any monotone divergent schedule under
`eventFunc2 ≤ 0` and `⟪∇V z, f z (u z)⟫ ≤ -α ‖z‖`. -/
theorem lyapunov_antitone_of_eventFunc2 (hD : IsOpen D) {t₀ : ℝ} (hV : DifferentiableOn ℝ V D)
    (hVstab : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -α ‖z‖) {ts : ℕ → ℝ} (ht_mono : Monotone ts)
    (ht_top : Tendsto ts atTop atTop) (ht₀ : ts 0 = t₀) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)), HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t)
    (hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc2 V f u α (x t) (x (ts k) - x t) ≤ 0) : AntitoneOn (V ∘ x) (Ici t₀) := by
  obtain ⟨V', hVd, hV'le⟩ := piecewise_hasDerivWithinAt_of_zoh hD ht_top ht₀ hV hxD hx (c := 0)
    fun k t ht ↦ by
      have hk0 : t₀ ≤ t := (ht₀ ▸ ht_mono (Nat.zero_le k)).trans ht.1
      have h1 := inner_gradient_le_one_sub_sigma_mul_classK (σ := 1) (hVstab (x t) (hxD t hk0))
        (by simpa only [eventFunc2Sigma_one] using hevent k t ht)
      simpa only [add_sub_cancel, sub_self, neg_zero] using h1
  exact antitoneOn_of_rightDeriv_nonpos (hV.continuousOn.comp hx_cont fun t ht ↦ hxD t ht) hVd
    fun s hs ↦ by simpa using hV'le s hs

/-- Exponential decay of `V` along a monotone divergent schedule under `eventFunc2Sigma ≤ 0` when
`δ * V z ≤ α ‖z‖` on `D`. -/
theorem lyapunov_exp_decay_etc_of_eventFunc2Sigma (hD : IsOpen D) {σ δ t₀ : ℝ} (hσ : σ ≤ 1)
    (hV : DifferentiableOn ℝ V D) (hVstab : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -α ‖z‖)
    (hVα : ∀ z ∈ D, δ * V z ≤ α ‖z‖) {ts : ℕ → ℝ} (ht_mono : Monotone ts)
    (ht_top : Tendsto ts atTop atTop) (ht₀ : ts 0 = t₀) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)), HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t)
    (hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc2Sigma V f u α σ (x t) (x (ts k) - x t) ≤ 0) :
    ∀ t ≥ t₀, V (x t) ≤ V (x t₀) * Real.exp (-((1 - σ) * δ) * (t - t₀)) := by
  obtain ⟨V', hVd, hV'le⟩ := piecewise_hasDerivWithinAt_of_zoh hD ht_top ht₀ hV hxD hx (c := 1 - σ)
    fun k t ht ↦ by
      have hk0 : t₀ ≤ t := (ht₀ ▸ ht_mono (Nat.zero_le k)).trans ht.1
      simpa only [add_sub_cancel] using
        inner_gradient_le_one_sub_sigma_mul_classK (hVstab (x t) (hxD t hk0)) (hevent k t ht)
  have hV'le' : ∀ s ∈ Ici t₀, V' s ≤ -((1 - σ) * δ) * (V ∘ x) s := fun s hs ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hVα (x s) (hxD s hs)) (sub_nonneg.mpr hσ)
    change V' s ≤ -((1 - σ) * δ) * V (x s); linarith [hV'le s hs]
  intro t ht; exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (hV.continuousOn.comp hx_cont fun t ht ↦ hxD t ht) hVd hV'le' ht

private lemma tendsto_zero_of_piecewise_lyapunov_classK (hD : IsOpen D) {α_low : ℝ → ℝ}
    {c t₀ : ℝ} (hc : 0 < c) (hα : ODE.IsClassK α) (hα_low : ODE.IsClassK α_low)
    (hV : DifferentiableOn ℝ V D) (hVlow : ∀ z ∈ D, α_low ‖z‖ ≤ V z)
    (hV0 : Tendsto V (𝓝 0) (𝓝 0)) {ts : ℕ → ℝ} (ht_top : Tendsto ts atTop atTop)
    (ht₀ : ts 0 = t₀) {x : ℝ → E} (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)), HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t)
    (hdec : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      ⟪gradient V (x t), f (x t) (u (x (ts k)))⟫ ≤ -c * α ‖x t‖) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨V', hVd, hV'le⟩ := piecewise_hasDerivWithinAt_of_zoh hD ht_top ht₀ hV hxD hx hdec
  have hV_cont : ContinuousOn (V ∘ x) (Ici t₀) := hV.continuousOn.comp hx_cont fun t ht ↦ hxD t ht
  have hV_anti := antitoneOn_of_rightDeriv_nonpos hV_cont hVd fun s hs ↦ by
    linarith [hV'le s hs, mul_nonneg hc.le (hα.nonneg (norm_nonneg (x s)))]
  have hV_nn : ∀ t ≥ t₀, 0 ≤ V (x t) := fun t ht ↦
    (hα_low.nonneg (norm_nonneg _)).trans (hVlow (x t) (hxD t ht))
  have hV_tend : Tendsto (V ∘ x) atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhds_iff.mp (hV0 (Iio_mem_nhds hε))
    have hex_small : ∃ T ≥ t₀, V (x T) < ε := by
      by_contra hnot; push Not at hnot
      have hge_η : ∀ t ≥ t₀, η ≤ ‖x t‖ := fun t ht ↦ by
        by_contra hlt_η
        have hmem : x t ∈ Metric.ball (0 : E) η := by
          rw [Metric.mem_ball, dist_zero_right]; exact not_le.mp hlt_η
        linarith [show V (x t) < ε from hη_ball hmem, hnot t ht]
      let κ : ℝ := c * α η; have hκ : 0 < κ := mul_pos hc (hα.pos hη)
      let W : ℝ → ℝ := fun t ↦ V (x t) + κ * (t - t₀)
      have hW_anti := antitoneOn_of_rightDeriv_nonpos
        (hV_cont.add ((continuousOn_const (c := κ)).mul (continuousOn_id.sub continuousOn_const)))
        (fun s hs ↦ (hVd s hs).add (by simpa using ((hasDerivAt_id' s).sub_const t₀).const_mul κ :
          HasDerivAt (fun t : ℝ ↦ κ * (t - t₀)) κ s).hasDerivWithinAt)
        fun s hs ↦ by
          have := mul_le_mul_of_nonneg_left (hα.monotoneOn hη.le (norm_nonneg _) (hge_η s hs)) hc.le
          linarith [hV'le s hs]
      let T₁ : ℝ := max t₀ (t₀ + (V (x t₀) + 1) / κ); have hT₁ : t₀ ≤ T₁ := le_max_left _ _
      have hW_le : W T₁ ≤ W t₀ := hW_anti le_rfl hT₁ hT₁
      have hκT : V (x t₀) + 1 ≤ κ * (T₁ - t₀) :=
        (div_le_iff₀' hκ).mp (by linarith [le_max_right t₀ (t₀ + (V (x t₀) + 1) / κ)])
      dsimp only [W] at hW_le; linarith [hV_nn T₁ hT₁]
    obtain ⟨T, hT0, hVT⟩ := hex_small; refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, Function.comp_apply, abs_of_nonneg (hV_nn t (hT0.trans ht))]
    exact (hV_anti hT0 (hT0.trans ht) ht).trans_lt hVT
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hV_tend (α_low ε) (hα_low.pos hε)
  refine ⟨max t₀ T, fun t ht ↦ ?_⟩
  have ht₀' : t₀ ≤ t := (le_max_left _ _).trans ht
  have hVt : V (x t) < α_low ε := by
    have h1 := hT t ((le_max_right _ _).trans ht)
    rwa [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hV_nn t ht₀')] at h1
  rw [dist_zero_right]
  exact hα_low.lt_of_apply_lt (norm_nonneg _) hε.le ((hVlow (x t) (hxD t ht₀')).trans_lt hVt)

/-- Asymptotic stability `x t → 0` under `eventFunc2Sigma ≤ 0` with `σ < 1`, class-$\mathcal{K}$
lower bound `α_low ‖z‖ ≤ V z`, and `V z → 0` as `z → 0`. -/
theorem tendsto_zero_of_eventFunc2Sigma (hD : IsOpen D) {α_low : ℝ → ℝ} {σ t₀ : ℝ}
    (hσ : σ < 1) (hα : ODE.IsClassK α) (hα_low : ODE.IsClassK α_low)
    (hV : DifferentiableOn ℝ V D) (hVlow : ∀ z ∈ D, α_low ‖z‖ ≤ V z)
    (hV0 : Tendsto V (𝓝 0) (𝓝 0)) (hVstab : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -α ‖z‖)
    {ts : ℕ → ℝ} (ht_mono : Monotone ts) (ht_top : Tendsto ts atTop atTop) (ht₀ : ts 0 = t₀)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)), HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t)
    (hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc2Sigma V f u α σ (x t) (x (ts k) - x t) ≤ 0) : Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_piecewise_lyapunov_classK hD (sub_pos.mpr hσ) hα hα_low hV hVlow hV0
    ht_top ht₀ hx_cont hxD hx fun k t ht ↦ by
      have hk0 : t₀ ≤ t := (ht₀ ▸ ht_mono (Nat.zero_le k)).trans ht.1
      simpa only [add_sub_cancel] using
        inner_gradient_le_one_sub_sigma_mul_classK (hVstab (x t) (hxD t hk0)) (hevent k t ht)

/-- Asymptotic stability `x t → 0` under `eventFunc2 ≤ 0` when the feedback vector field satisfies
the strict margin `⟪∇V z, f z (u z)⟫ ≤ -(1 + c) * α ‖z‖` (`0 < c`). -/
theorem tendsto_zero_of_eventFunc2 (hD : IsOpen D) {α_low : ℝ → ℝ} {c t₀ : ℝ} (hc : 0 < c)
    (hα : ODE.IsClassK α) (hα_low : ODE.IsClassK α_low) (hV : DifferentiableOn ℝ V D)
    (hVlow : ∀ z ∈ D, α_low ‖z‖ ≤ V z) (hV0 : Tendsto V (𝓝 0) (𝓝 0))
    (hVstab : ∀ z ∈ D, ⟪gradient V z, f z (u z)⟫ ≤ -(1 + c) * α ‖z‖) {ts : ℕ → ℝ}
    (ht_mono : Monotone ts) (ht_top : Tendsto ts atTop atTop) (ht₀ : ts 0 = t₀) {x : ℝ → E}
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)), HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t)
    (hevent : ∀ k, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc2 V f u α (x t) (x (ts k) - x t) ≤ 0) : Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_piecewise_lyapunov_classK hD hc hα hα_low hV hVlow hV0
    ht_top ht₀ hx_cont hxD hx fun k t ht ↦ by
      have hk0 : t₀ ≤ t := (ht₀ ▸ ht_mono (Nat.zero_le k)).trans ht.1
      have h1 := hVstab (x t) (hxD t hk0); have h2 := hevent k t ht
      rw [eventFunc2_apply, add_sub_cancel, inner_sub_right] at h2; linarith

section LipschitzEventFunc2

variable [NormedAddCommGroup U]

/-- Deriving the gradient-splitting bound from `‖gradient V z‖ ≤ M` and Lipschitz continuity of
`f` and `u` on `D`. -/
theorem group1_of_norm_gradient_le {lf lu M : ℝ} (hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hlf : 0 ≤ lf)
    {x e : E} (hx : x ∈ D) (hxe : x + e ∈ D) :
    ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫ ≤ (M * lf * lu) * ‖e‖ := by
  have hu_bd : ‖u (x + e) - u x‖ ≤ lu * ‖e‖ := by
    simpa only [add_sub_cancel_left] using hu (x + e) hxe x hx
  have hf_bd : ‖f x (u (x + e)) - f x (u x)‖ ≤ lf * (lu * ‖e‖) := by
    have h1 := hf x hx x hx (u (x + e)) (u x); rw [sub_self, norm_zero, zero_add] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hu_bd hlf)
  calc ⟪gradient V x, f x (u (x + e)) - f x (u x)⟫
      ≤ ‖gradient V x‖ * ‖f x (u (x + e)) - f x (u x)‖ := real_inner_le_norm _ _
    _ ≤ M * (lf * (lu * ‖e‖)) :=
        mul_le_mul (hgrad x hx) hf_bd (norm_nonneg _) ((norm_nonneg _).trans (hgrad x hx))
    _ = (M * lf * lu) * ‖e‖ := by ring

private lemma continuousOn_eventFunc2 {S : Set E} {T : Set ℝ} {lf lu t₀ : ℝ} {x : ℝ → E}
    (hf : ∀ x' ∈ S, ∀ x ∈ S, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ S, ∀ x ∈ S, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hlf : 0 ≤ lf) (hlu : 0 ≤ lu)
    (hgrad_cont : ContinuousOn (gradient V) S) (hα : ODE.IsClassK α)
    (hx_cont : ContinuousOn x T) (hxS : ∀ t ∈ T, x t ∈ S) :
    ContinuousOn (fun t ↦ eventFunc2 V f u α (x t) (x t₀ - x t)) T := by
  have h1 : ContinuousOn (fun z ↦ f z (u (x t₀))) S :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal lf) fun z' hz' z hz ↦ by
      rw [Real.coe_toNNReal lf hlf, dist_eq_norm, dist_eq_norm]
      simpa only [sub_self, norm_zero, add_zero] using
        hf z' hz' z hz (u (x t₀)) (u (x t₀))).continuousOn
  have h2 : ContinuousOn (fun z ↦ f z (u z)) S :=
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (lf * (1 + lu))) fun z' hz' z hz ↦ by
      rw [Real.coe_toNNReal _ (mul_nonneg hlf (by linarith)), dist_eq_norm, dist_eq_norm]
      calc ‖f z' (u z') - f z (u z)‖ ≤ lf * (‖z' - z‖ + ‖u z' - u z‖) := hf z' hz' z hz _ _
        _ ≤ lf * (‖z' - z‖ + lu * ‖z' - z‖) := by gcongr; exact hu z' hz' z hz
        _ = (lf * (1 + lu)) * ‖z' - z‖ := by ring).continuousOn
  have hinner : ContinuousOn
      (fun t ↦ ⟪gradient V (x t), f (x t) (u (x t₀)) - f (x t) (u (x t))⟫) T :=
    continuous_inner.comp_continuousOn
      ((hgrad_cont.comp hx_cont hxS).prodMk ((h1.comp hx_cont hxS).sub (h2.comp hx_cont hxS)))
  rw [show (fun t ↦ eventFunc2 V f u α (x t) (x t₀ - x t)) =
      fun t ↦ ⟪gradient V (x t), f (x t) (u (x t₀)) - f (x t) (u (x t))⟫ - α ‖x t‖ from
    funext fun t ↦ by rw [eventFunc2_apply, add_sub_cancel]]
  exact hinner.fun_sub (hα.continuousOn.comp hx_cont.norm fun _ _ ↦ norm_nonneg _)

/-- Strict negativity of `eventFunc2` on `[t₀, t₀ + tauTilde lf lu M lainv)` along a ZOH
trajectory. -/
theorem eventFunc2_neg_of_lt_tauTilde {lf lu M lainv t₀ : ℝ} {x : ℝ → E} (h0D : (0 : E) ∈ D)
    (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 < lu) (hM : 0 < M)
    (hlainv_pos : 0 < lainv) (hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁))
    (hx_cont : ContinuousOn x (Ico t₀ (t₀ + tauTilde lf lu M lainv)))
    (hxD : ∀ t ∈ Ico t₀ (t₀ + tauTilde lf lu M lainv), x t ∈ D) (hx₀ : x t₀ ≠ 0)
    (hx : ∀ t ∈ Ico t₀ (t₀ + tauTilde lf lu M lainv),
      HasDerivWithinAt x (f (x t) (u (x t₀))) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ico t₀ (t₀ + tauTilde lf lu M lainv)) :
    eventFunc2 V f u α (x t) (x t₀ - x t) < 0 := by
  have hP := classK_mul_le_of_invLip hα hlf hlu.le hM.le hlainv_pos hlainv
  have hpos := eventFuncThm31_pos_of_lt_paperTau (P := (M * lf) * lainv * lu)
    h0D hf0 hu0 hlf hlu.le (by positivity) hf hu hα (ODE.isClassK_mul_left (by positivity)) hP
    (by simpa only [tauTilde_apply] using hx_cont) (by simpa only [tauTilde_apply] using hxD) hx₀
    (by simpa only [tauTilde_apply] using hx) (by simpa only [tauTilde_apply] using ht)
  have ht₀D : x t₀ ∈ D :=
    hxD t₀ ⟨le_rfl, lt_add_of_pos_right t₀ (tauTilde_pos hlf hlu hM hlainv_pos)⟩
  have hg1 := group1_of_norm_gradient_le (x := x t) (e := x t₀ - x t) hgrad hf hu hlf.le
    (hxD t ht) (by simpa only [add_sub_cancel] using ht₀D)
  exact eventFunc2_lt_zero_of_eventFuncThm31_pos hg1 hpos

/-- Degenerate case `M * lu = 0`: `eventFunc2` stays strictly negative on any interval `[t₀, t₁]`
where `x` remains in `D` and `x s ≠ 0`. -/
theorem eventFunc2_neg_on_Icc_of_mul_eq_zero {lf lu M t₀ t₁ : ℝ} {x : ℝ → E}
    (hlf : 0 ≤ lf) (hmul : M * lu = 0) (hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖)
    (hα : ODE.IsClassK α) (ht₀₁ : t₀ ≤ t₁) (hxD : ∀ s ∈ Icc t₀ t₁, x s ∈ D)
    (hne : ∀ s ∈ Icc t₀ t₁, x s ≠ 0) {s : ℝ} (hs : s ∈ Icc t₀ t₁) :
    eventFunc2 V f u α (x s) (x t₀ - x s) < 0 := by
  have hg1 := group1_of_norm_gradient_le (x := x s) (e := x t₀ - x s) hgrad hf hu hlf
    (hxD s hs) (by simpa only [add_sub_cancel] using hxD t₀ ⟨le_rfl, ht₀₁⟩)
  rw [show (M * lf * lu) * ‖x t₀ - x s‖ = 0 by
    calc (M * lf * lu) * ‖x t₀ - x s‖ = (M * lu) * (lf * ‖x t₀ - x s‖) := by ring
      _ = 0 := by rw [hmul, zero_mul]] at hg1
  rw [eventFunc2_apply]; linarith [hα.pos (norm_pos_iff.mpr (hne s hs))]

/-- Gradient-splitting lower bound on the first triggering time of `eventFunc2` with explicit
gradient norm bound `M > 0`. -/
theorem tauTilde_le_firstTriggerTime_eventFunc2 {lf lu M lainv t₀ : ℝ} {x : ℝ → E}
    (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 < lu)
    (hM : 0 < M) (hlainv_pos : 0 < lainv) (hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M)
    (hgrad_cont : ContinuousOn (gradient V) (D \ {0}))
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁))
    (hS : {t : ℝ | t₀ < t ∧ eventFunc2 V f u α (x t) (x t₀ - x t) = 0}.Nonempty)
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D) (hx₀ : x t₀ ≠ 0)
    (hx : ∀ t ∈ Ico t₀ (firstTriggerTime (eventFunc2 V f u α) x t₀),
      HasDerivWithinAt x (f (x t) (u (x t₀))) (Ici t) t) :
    t₀ + tauTilde lf lu M lainv ≤ firstTriggerTime (eventFunc2 V f u α) x t₀ := by
  let t₁ := firstTriggerTime (eventFunc2 V f u α) x t₀
  have ht₀_le : t₀ ≤ t₁ := by
    change t₀ ≤ firstTriggerTime (eventFunc2 V f u α) x t₀
    rw [firstTriggerTime_def]; exact le_csInf hS fun _ ht ↦ ht.1.le
  by_contra hlt
  have hΔ_lt : t₁ - t₀ < tauTilde lf lu M lainv := by linarith [not_le.mp hlt]
  let P : ℝ := (M * lf) * lainv * lu
  have hxD_sub : ∀ s ∈ Icc t₀ (t₀ + (t₁ - t₀)), x s ∈ D := fun s hs ↦
    hxD s ((by simpa only [add_sub_cancel] using hs : s ∈ Icc t₀ t₁).1)
  have hcomp := interEvent_riccati_comparison (P := P) (Δ := t₁ - t₀) h0D hf0 hu0 hlf hlu.le
    (by positivity) hf hu (sub_nonneg.mpr ht₀_le) (by simpa only [tauTilde_apply] using hΔ_lt)
    (by simpa only [add_sub_cancel] using hx_cont.mono Icc_subset_Ici_self) hxD_sub hx₀
    (fun s hs ↦ hx s (by simpa only [add_sub_cancel] using hs))
    (t := t₁) (by simpa only [add_sub_cancel] using ⟨ht₀_le, le_rfl⟩)
  obtain ⟨δ, hδ, hδ_ne⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hx_cont t₁ ht₀_le) (isOpen_compl_singleton.mem_nhds (norm_pos_iff.mp hcomp.1)))
  have hcont_J : ContinuousOn (fun t ↦ eventFunc2 V f u α (x t) (x t₀ - x t))
      (Ici t₀ ∩ Metric.ball t₁ δ) :=
    continuousOn_eventFunc2 (S := D \ {0}) (fun x' hx' x hx ↦ hf x' hx'.1 x hx.1)
      (fun x' hx' x hx ↦ hu x' hx'.1 x hx.1) hlf.le hlu.le hgrad_cont hα
      (hx_cont.mono inter_subset_left) fun t ht ↦ ⟨hxD t ht.1, hδ_ne ⟨ht.2, ht.1⟩⟩
  have hcont_t₁ : ContinuousWithinAt (fun t ↦ eventFunc2 V f u α (x t) (x t₀ - x t))
      (Ici t₀) t₁ := by
    have h1 := hcont_J t₁ ⟨ht₀_le, Metric.mem_ball_self hδ⟩
    rwa [ContinuousWithinAt,
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₁ hδ))] at h1
  have hzero := apply_firstTriggerTime_eq_zero hS hcont_t₁
  have hP_le := classK_mul_le_of_invLip hα hlf hlu.le hM.le hlainv_pos hlainv
  have hlt_norm : P * ‖x t₀ - x t₁‖ < ‖x t₁‖ := by
    simpa only [one_div, mul_inv_cancel_left₀ (by positivity : P ≠ 0)] using
      mul_lt_mul_of_pos_left hcomp.2 (by positivity : 0 < P)
  have hα_lt : (M * lf * lu) * ‖x t₀ - x t₁‖ < α ‖x t₁‖ := (hP_le _ (norm_nonneg _)).trans_lt
    (hα.strictMonoOn (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _) hlt_norm)
  have hg1 := group1_of_norm_gradient_le (x := x t₁) (e := x t₀ - x t₁) hgrad hf hu hlf.le
    (hxD t₁ ht₀_le) (by simpa only [add_sub_cancel] using hxD t₀ le_rfl)
  rw [eventFunc2_apply] at hzero; linarith

/-- Uniform minimum inter-event time `tauTilde lf lu M lainv` for any triggered schedule of
`eventFunc2` with explicit gradient norm bound `M > 0`. -/
theorem hasMinInterEventTime_eventFunc2 {lf lu M lainv t₀ : ℝ} {x : ℝ → E} {ts : ℕ → ℝ}
    (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 < lu)
    (hM : 0 < M) (hlainv_pos : 0 < lainv) (hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M)
    (hgrad_cont : ContinuousOn (gradient V) (D \ {0}))
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁))
    (hts : IsTriggeredSchedule (eventFunc2 V f u α) x ts t₀) (hx_cont : ContinuousOn x (Ici t₀))
    (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t) :
    HasMinInterEventTime ts (tauTilde lf lu M lainv) := by
  have hne := forall_ne_zero_of_isTriggeredSchedule_zero h0D hf0 hu0
    (by simp [eventFunc2_apply, hα.map_zero]) hf hts hx_cont hxD hx
  refine hasMinInterEventTime_of_firstTriggerTime hts fun k ↦ ?_
  obtain ⟨hS, heq⟩ := hts.2.2.2 k
  have hk0 : t₀ ≤ ts k := hts.1 ▸ hts.2.1.monotone (Nat.zero_le k)
  exact tauTilde_le_firstTriggerTime_eventFunc2 h0D hf0 hu0 hlf hlu hM hlainv_pos hgrad hgrad_cont
    hf hu hα hlainv hS (hx_cont.mono (Ici_subset_Ici.mpr hk0)) (fun t ht ↦ hxD t (hk0.trans ht))
    (hne k) (fun t ht ↦ hx k t (heq ▸ ht))

/-- Bounded-domain minimum inter-event time for `eventFunc2` on proper inner product spaces when
`gradient V` is continuous on `closure D`. -/
theorem hasMinInterEventTime_eventFunc2_of_isBounded [ProperSpace E] {lf lu lainv t₀ : ℝ}
    {x : ℝ → E} {ts : ℕ → ℝ} (h0D : (0 : E) ∈ D) (hD_bdd : Bornology.IsBounded D)
    (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 < lu) (hlainv_pos : 0 < lainv)
    (hgrad_cont : ContinuousOn (gradient V) (closure D))
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁))
    (hts : IsTriggeredSchedule (eventFunc2 V f u α) x ts t₀) (hx_cont : ContinuousOn x (Ici t₀))
    (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t) :
    ∃ M > (0 : ℝ), (∀ z ∈ D, ‖gradient V z‖ ≤ M) ∧
      HasMinInterEventTime ts (tauTilde lf lu M lainv) := by
  obtain ⟨M₀, -, hM₀⟩ := exists_norm_gradient_le_of_isBounded hD_bdd hgrad_cont
  let M : ℝ := max M₀ 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M := fun z hz ↦ (hM₀ z hz).trans (le_max_left M₀ 1)
  exact ⟨M, hM_pos, hgrad, hasMinInterEventTime_eventFunc2 h0D hf0 hu0 hlf hlu hM_pos hlainv_pos
    hgrad (hgrad_cont.mono (sdiff_subset.trans subset_closure)) hf hu hα hlainv hts hx_cont hxD hx⟩

/-- Minimum inter-event time for `eventFunc2` whenever `‖gradient V ·‖` is bounded above on `D`
and continuous on `D \ {0}` (requiring neither `ProperSpace E` nor `closure D`). -/
theorem hasMinInterEventTime_eventFunc2_of_bddAbove {lf lu lainv t₀ : ℝ} {x : ℝ → E}
    {ts : ℕ → ℝ} (h0D : (0 : E) ∈ D) (hgrad_bdd : BddAbove ((fun z ↦ ‖gradient V z‖) '' D))
    (hgrad_cont : ContinuousOn (gradient V) (D \ {0})) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0)
    (hlf : 0 < lf) (hlu : 0 < lu) (hlainv_pos : 0 < lainv)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁))
    (hts : IsTriggeredSchedule (eventFunc2 V f u α) x ts t₀) (hx_cont : ContinuousOn x (Ici t₀))
    (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t) :
    ∃ M > (0 : ℝ), (∀ z ∈ D, ‖gradient V z‖ ≤ M) ∧
      HasMinInterEventTime ts (tauTilde lf lu M lainv) := by
  let M : ℝ := max (sSup ((fun z ↦ ‖gradient V z‖) '' D)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M := fun z hz ↦
    (le_csSup hgrad_bdd ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  exact ⟨M, hM_pos, hgrad, hasMinInterEventTime_eventFunc2 h0D hf0 hu0 hlf hlu hM_pos hlainv_pos
    hgrad hgrad_cont hf hu hα hlainv hts hx_cont hxD hx⟩

/-- Bounded-domain minimum inter-event time for `eventFunc2` when `gradient V` is Lipschitz on `D`
(requiring neither `ProperSpace E` nor `closure D`). -/
theorem hasMinInterEventTime_eventFunc2_of_isBounded_of_lipschitz {L_g : ℝ≥0} {lf lu lainv t₀ : ℝ}
    {x : ℝ → E} {ts : ℕ → ℝ} (h0D : (0 : E) ∈ D) (hD_bdd : Bornology.IsBounded D)
    (hg : LipschitzOnWith L_g (gradient V) D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf)
    (hlu : 0 < lu) (hlainv_pos : 0 < lainv)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁))
    (hts : IsTriggeredSchedule (eventFunc2 V f u α) x ts t₀) (hx_cont : ContinuousOn x (Ici t₀))
    (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t) :
    ∃ M > (0 : ℝ), (∀ z ∈ D, ‖gradient V z‖ ≤ M) ∧
      HasMinInterEventTime ts (tauTilde lf lu M lainv) := by
  obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall (0 : E)
  have hgrad_bdd : BddAbove ((fun z ↦ ‖gradient V z‖) '' D) :=
    ⟨‖gradient V 0‖ + (L_g : ℝ) * max R 0, fun _ ⟨z, hz, hzx⟩ ↦ by
      dsimp only at hzx
      rw [← hzx]
      have hdist : ‖gradient V z - gradient V 0‖ ≤ (L_g : ℝ) * ‖z‖ := by
        simpa only [dist_eq_norm, sub_zero] using hg.dist_le_mul z hz 0 h0D
      have hzR : ‖z‖ ≤ max R 0 := by
        have hz_ball : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hz
        exact hz_ball.trans (le_max_left R 0)
      calc ‖gradient V z‖ = ‖gradient V 0 + (gradient V z - gradient V 0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖gradient V 0‖ + ‖gradient V z - gradient V 0‖ := norm_add_le _ _
        _ ≤ ‖gradient V 0‖ + (L_g : ℝ) * ‖z‖ := by linarith
        _ ≤ ‖gradient V 0‖ + (L_g : ℝ) * max R 0 := by gcongr⟩
  exact hasMinInterEventTime_eventFunc2_of_bddAbove h0D hgrad_bdd
    (hg.continuousOn.mono sdiff_subset) hf0 hu0 hlf hlu hlainv_pos hf hu hα hlainv hts hx_cont
    hxD hx

/-- Degenerate `M * lu = 0` impossibility: when `M * lu = 0` and `gradient V` is continuous on
`D \ {0}`, no trajectory staying in `D` can admit a triggered schedule for `eventFunc2` (the
event function never hits `0`). -/
theorem not_isTriggeredSchedule_eventFunc2_of_mul_eq_zero {lf lu M t₀ : ℝ} {x : ℝ → E}
    {ts : ℕ → ℝ} (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 ≤ lf)
    (hlu : 0 ≤ lu) (hmul : M * lu = 0) (hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M)
    (hgrad_cont : ContinuousOn (gradient V) (D \ {0}))
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hts : IsTriggeredSchedule (eventFunc2 V f u α) x ts t₀) (hx_cont : ContinuousOn x (Ici t₀))
    (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t) : False := by
  have hne := forall_ne_zero_of_isTriggeredSchedule_zero h0D hf0 hu0
    (by simp [eventFunc2_apply, hα.map_zero]) hf hts hx_cont hxD hx
  obtain ⟨hS, heq⟩ := hts.2.2.2 0
  have h01 : t₀ ≤ ts 1 := hts.1 ▸ (hts.2.1 (Nat.zero_lt_one)).le
  have ht1_eq : ts 1 = firstTriggerTime (eventFunc2 V f u α) x t₀ := by rw [← hts.1]; exact heq
  obtain ⟨δ, hδ, hδ_ne⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hx_cont (ts 1) h01) (isOpen_compl_singleton.mem_nhds (hne 1)))
  have hcont_J : ContinuousOn (fun t ↦ eventFunc2 V f u α (x t) (x t₀ - x t))
      (Ici t₀ ∩ Metric.ball (ts 1) δ) :=
    continuousOn_eventFunc2 (S := D \ {0}) (fun x' hx' x hx ↦ hf x' hx'.1 x hx.1)
      (fun x' hx' x hx ↦ hu x' hx'.1 x hx.1) hlf hlu hgrad_cont hα
      (hx_cont.mono inter_subset_left) fun t ht ↦ ⟨hxD t ht.1, hδ_ne ⟨ht.2, ht.1⟩⟩
  have hcont_t₁ : ContinuousWithinAt (fun t ↦ eventFunc2 V f u α (x t) (x t₀ - x t))
      (Ici t₀) (ts 1) := by
    have h1 := hcont_J (ts 1) ⟨h01, Metric.mem_ball_self hδ⟩
    rwa [ContinuousWithinAt,
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Metric.ball_mem_nhds (ts 1) hδ))] at h1
  have hzero := apply_firstTriggerTime_eq_zero (hts.1 ▸ hS) (ht1_eq ▸ hcont_t₁)
  rw [← ht1_eq] at hzero
  have hg1 := group1_of_norm_gradient_le (x := x (ts 1)) (e := x t₀ - x (ts 1)) hgrad hf hu hlf
    (hxD (ts 1) h01) (by simpa only [add_sub_cancel] using hxD t₀ le_rfl)
  rw [show (M * lf * lu) * ‖x t₀ - x (ts 1)‖ = 0 by
    calc (M * lf * lu) * ‖x t₀ - x (ts 1)‖ = (M * lu) * (lf * ‖x t₀ - x (ts 1)‖) := by ring
      _ = 0 := by rw [hmul, zero_mul]] at hg1
  rw [eventFunc2_apply] at hzero
  linarith [hα.pos (norm_pos_iff.mpr (hne 1))]

/-- Minimum inter-event time `tauTilde lf lu M lainv` realized on `etcSwitchTrajectory` under
`eventFunc2`. -/
theorem etcSwitchTrajectory_hasMinInterEventTime_eventFunc2 {lf lu M lainv : ℝ} {ts : ℕ → ℝ}
    {K : ℝ≥0} (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) {x₀ : E}
    (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 < lu)
    (hM : 0 < M) (hlainv_pos : 0 < lainv) (hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M)
    (hgrad_cont : ContinuousOn (gradient V) (D \ {0}))
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁))
    (hts : IsTriggeredSchedule (eventFunc2 V f u α) (etcSwitchTrajectory f u ts hvf x₀) ts 0)
    (hxD : ∀ t ≥ (0 : ℝ), etcSwitchTrajectory f u ts hvf x₀ t ∈ D) :
    HasMinInterEventTime ts (tauTilde lf lu M lainv) :=
  hasMinInterEventTime_eventFunc2 h0D hf0 hu0 hlf hlu hM hlainv_pos hgrad hgrad_cont hf hu hα
    hlainv hts (etcSwitchTrajectory_continuous hts.1 hts.2.1 hts.2.2.1 f u hvf x₀).continuousOn
    hxD fun _ _ ht ↦ etcSwitchTrajectory_hasDerivWithinAt hts.2.1 f u hvf x₀ ht

/-- Strict negativity of `eventFunc2Sigma` before
`paperTau lf lu ((M * lf) * (σ⁻¹ * lainv) * lu)`. -/
theorem eventFunc2Sigma_neg_of_lt_tauTilde {lf lu M lainv σ t₀ : ℝ} {x : ℝ → E}
    (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 < lu)
    (hM : 0 < M) (hlainv_pos : 0 < lainv) (hσ : 0 < σ) (hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M)
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁))
    (hx_cont : ContinuousOn x (Ico t₀ (t₀ + paperTau lf lu ((M * lf) * (σ⁻¹ * lainv) * lu))))
    (hxD : ∀ t ∈ Ico t₀ (t₀ + paperTau lf lu ((M * lf) * (σ⁻¹ * lainv) * lu)), x t ∈ D)
    (hx₀ : x t₀ ≠ 0)
    (hx : ∀ t ∈ Ico t₀ (t₀ + paperTau lf lu ((M * lf) * (σ⁻¹ * lainv) * lu)),
      HasDerivWithinAt x (f (x t) (u (x t₀))) (Ici t) t)
    {t : ℝ} (ht : t ∈ Ico t₀ (t₀ + paperTau lf lu ((M * lf) * (σ⁻¹ * lainv) * lu))) :
    eventFunc2Sigma V f u α σ (x t) (x t₀ - x t) < 0 := by
  simpa only [eventFunc2_apply, eventFunc2Sigma_apply] using
    eventFunc2_neg_of_lt_tauTilde (V := V) (f := f) (u := u) (α := fun r ↦ σ * α r)
      (lainv := σ⁻¹ * lainv) h0D hf0 hu0 hlf hlu hM (mul_pos (inv_pos.mpr hσ) hlainv_pos) hgrad
      hf hu (hα.const_mul hσ) (invLip_const_mul hσ hlainv)
      (by simpa only [tauTilde_apply] using hx_cont) (by simpa only [tauTilde_apply] using hxD)
      hx₀ (by simpa only [tauTilde_apply] using hx) (by simpa only [tauTilde_apply] using ht)

/-- Lower bound on the first triggering time of `eventFunc2Sigma` (scaling `l_{α⁻¹}` by `σ⁻¹`). -/
theorem tauTilde_sigma_le_firstTriggerTime_eventFunc2Sigma {lf lu M lainv σ t₀ : ℝ} {x : ℝ → E}
    (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 < lu)
    (hM : 0 < M) (hlainv_pos : 0 < lainv) (hσ : 0 < σ) (hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M)
    (hgrad_cont : ContinuousOn (gradient V) (D \ {0}))
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁))
    (hS : {t : ℝ | t₀ < t ∧ eventFunc2Sigma V f u α σ (x t) (x t₀ - x t) = 0}.Nonempty)
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D) (hx₀ : x t₀ ≠ 0)
    (hx : ∀ t ∈ Ico t₀ (firstTriggerTime (eventFunc2Sigma V f u α σ) x t₀),
      HasDerivWithinAt x (f (x t) (u (x t₀))) (Ici t) t) :
    t₀ + paperTau lf lu ((M * lf) * (σ⁻¹ * lainv) * lu) ≤
      firstTriggerTime (eventFunc2Sigma V f u α σ) x t₀ := by
  have hev : eventFunc2 V f u (fun r ↦ σ * α r) = eventFunc2Sigma V f u α σ := by
    ext z e; rw [eventFunc2_apply, eventFunc2Sigma_apply]
  rw [← tauTilde_apply, ← hev]
  exact tauTilde_le_firstTriggerTime_eventFunc2 h0D hf0 hu0 hlf hlu hM
    (mul_pos (inv_pos.mpr hσ) hlainv_pos) hgrad hgrad_cont hf hu (hα.const_mul hσ)
    (invLip_const_mul hσ hlainv) (by simpa only [hev] using hS) hx_cont hxD hx₀
    (by simpa only [hev] using hx)

/-- Uniform minimum inter-event time for `eventFunc2Sigma` (`σ > 0`). -/
theorem hasMinInterEventTime_eventFunc2Sigma {lf lu M lainv σ t₀ : ℝ} {x : ℝ → E} {ts : ℕ → ℝ}
    (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 < lu)
    (hM : 0 < M) (hlainv_pos : 0 < lainv) (hσ : 0 < σ) (hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M)
    (hgrad_cont : ContinuousOn (gradient V) (D \ {0}))
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁))
    (hts : IsTriggeredSchedule (eventFunc2Sigma V f u α σ) x ts t₀)
    (hx_cont : ContinuousOn x (Ici t₀)) (hxD : ∀ t ≥ t₀, x t ∈ D)
    (hx : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      HasDerivWithinAt x (f (x t) (u (x (ts k)))) (Ici t) t) :
    HasMinInterEventTime ts (paperTau lf lu ((M * lf) * (σ⁻¹ * lainv) * lu)) := by
  have hne := forall_ne_zero_of_isTriggeredSchedule_zero h0D hf0 hu0
    (by simp [eventFunc2Sigma_apply, hα.map_zero]) hf hts hx_cont hxD hx
  refine hasMinInterEventTime_of_firstTriggerTime hts fun k ↦ ?_
  obtain ⟨hS, heq⟩ := hts.2.2.2 k
  have hk0 : t₀ ≤ ts k := hts.1 ▸ hts.2.1.monotone (Nat.zero_le k)
  exact tauTilde_sigma_le_firstTriggerTime_eventFunc2Sigma h0D hf0 hu0 hlf hlu hM hlainv_pos hσ
    hgrad hgrad_cont hf hu hα hlainv hS (hx_cont.mono (Ici_subset_Ici.mpr hk0))
    (fun t ht ↦ hxD t (hk0.trans ht)) (hne k) (fun t ht ↦ hx k t (heq ▸ ht))

/-- Realization of the `eventFunc2Sigma` minimum inter-event bound on `etcSwitchTrajectory`. -/
theorem etcSwitchTrajectory_hasMinInterEventTime_eventFunc2Sigma {lf lu M lainv σ : ℝ}
    {ts : ℕ → ℝ} {K : ℝ≥0} (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold))
    {x₀ : E} (h0D : (0 : E) ∈ D) (hf0 : f 0 0 = 0) (hu0 : u 0 = 0) (hlf : 0 < lf) (hlu : 0 < lu)
    (hM : 0 < M) (hlainv_pos : 0 < lainv) (hσ : 0 < σ) (hgrad : ∀ z ∈ D, ‖gradient V z‖ ≤ M)
    (hgrad_cont : ContinuousOn (gradient V) (D \ {0}))
    (hf : ∀ x' ∈ D, ∀ x ∈ D, ∀ u' u_, ‖f x' u' - f x u_‖ ≤ lf * (‖x' - x‖ + ‖u' - u_‖))
    (hu : ∀ x' ∈ D, ∀ x ∈ D, ‖u x' - u x‖ ≤ lu * ‖x' - x‖) (hα : ODE.IsClassK α)
    (hlainv : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ - r₁ ≤ lainv * (α r₂ - α r₁))
    (hts : IsTriggeredSchedule (eventFunc2Sigma V f u α σ)
      (etcSwitchTrajectory f u ts hvf x₀) ts 0)
    (hxD : ∀ t ≥ (0 : ℝ), etcSwitchTrajectory f u ts hvf x₀ t ∈ D) :
    HasMinInterEventTime ts (paperTau lf lu ((M * lf) * (σ⁻¹ * lainv) * lu)) :=
  hasMinInterEventTime_eventFunc2Sigma h0D hf0 hu0 hlf hlu hM hlainv_pos hσ hgrad hgrad_cont hf hu
    hα hlainv hts
    (etcSwitchTrajectory_continuous hts.1 hts.2.1 hts.2.2.1 f u hvf x₀).continuousOn hxD
    fun _ _ ht ↦ etcSwitchTrajectory_hasDerivWithinAt hts.2.1 f u hvf x₀ ht

end LipschitzEventFunc2

end EventFunc2

/-! ## 4. Concrete `EuclideanSpace ℝ (Fin 2)` Non-Vacuity Witnesses -/

section Witnesses

private lemma gradient_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : gradient (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  have hd : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (InnerProductSpace.toDual ℝ E ((2 : ℝ) • x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv (by ext dx; simp [two_smul])
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hd.hasGradientAt.gradient

private lemma gradient_norm_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x : E} (hx : x ≠ 0) : gradient (fun y : E ↦ ‖y‖) x = ‖x‖⁻¹ • x := by
  have hd : HasFDerivAt (fun y : E ↦ ‖y‖) (InnerProductSpace.toDual ℝ E (‖x‖⁻¹ • x)) x :=
    (TauCeti.hasFDerivAt_norm_of_ne hx).congr_fderiv (by ext y; simp)
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hd.hasGradientAt.gradient

private lemma norm_gradient_norm_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] (x : E) : ‖gradient (fun y : E ↦ ‖y‖) x‖ ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; rw [gradient_eq_zero_of_not_differentiableAt (not_differentiableAt_norm_zero E)]; simp
  · rw [gradient_norm_of_ne hx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma isTriggeredSchedule_of_const_step {E : Type*} [Sub E] {h : E → E → ℝ} {x : ℝ → E}
    {τ : ℝ} (hτ : 0 < τ) (hzero : ∀ k : ℕ, h (x (((k + 1 : ℕ) : ℝ) * τ))
      (x ((k : ℝ) * τ) - x (((k + 1 : ℕ) : ℝ) * τ)) = 0)
    (hnonzero : ∀ k : ℕ, ∀ t ∈ Ioo ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ),
      h (x t) (x ((k : ℝ) * τ) - x t) ≠ 0) :
    IsTriggeredSchedule h x (fun k : ℕ ↦ (k : ℝ) * τ) 0 := by
  refine ⟨by simp, fun a b hab ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hτ,
    tendsto_atTop_of_hasMinInterEventTime hτ (fun k ↦ by push_cast; linarith), fun k ↦ ?_⟩
  have hk_lt : (k : ℝ) * τ < ((k + 1 : ℕ) : ℝ) * τ :=
    mul_lt_mul_of_pos_right (by norm_cast; omega) hτ
  have hS : {t : ℝ | (k : ℝ) * τ < t ∧ h (x t) (x ((k : ℝ) * τ) - x t) = 0}.Nonempty :=
    ⟨((k + 1 : ℕ) : ℝ) * τ, hk_lt, hzero k⟩
  have hbdd : BddBelow {t : ℝ | (k : ℝ) * τ < t ∧ h (x t) (x ((k : ℝ) * τ) - x t) = 0} :=
    ⟨(k : ℝ) * τ, fun _ hm ↦ hm.1.le⟩
  refine ⟨hS, ?_⟩; rw [firstTriggerTime_def]
  exact le_antisymm
    (le_csInf hS fun t ht ↦ by by_contra hlt; exact hnonzero k t ⟨ht.1, not_le.mp hlt⟩ ht.2)
    (show sInf {t : ℝ | (k : ℝ) * τ < t ∧ h (x t) (x ((k : ℝ) * τ) - x t) = 0} ≤
        ((k + 1 : ℕ) : ℝ) * τ from csInf_le hbdd ⟨hk_lt, hzero k⟩)

private lemma flow_zoh_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E → E} {u : E → E} {K : ℝ≥0}
    (hvf : ∀ xHold : E, LipschitzWith K (etcStepField f u xHold)) (φ : ℝ → ℝ) (hφ0 : φ 0 = 1)
    (y₀ : E) (hφ : ∀ r : ℝ, HasDerivAt (fun t ↦ φ t • y₀) (etcStepField f u y₀ (φ r • y₀)) r)
    (s : ℝ) : TauCeti.flowOfLipschitz (etcStepField f u y₀) (hvf y₀) s y₀ = φ s • y₀ := by
  simpa only [hφ0, one_smul] using (TauCeti.eq_flowOfLipschitz (hvf y₀) hφ s).symm

/-- **Non-vacuous class-$\mathcal{K}$ event-triggered witness**: on `EuclideanSpace ℝ (Fin 2)` with
`f x u = x + u`, `u x = (-2 : ℝ) • x`, `V x = ‖x‖ ^ 2`, `α r = r ^ 2`, `γ r = 4 * r ^ 2`, `P = 2`,
and `ts k = k * log (4 / 3)`, `etcSwitchTrajectory` forms a genuine
`IsTriggeredSchedule (eventFuncThm31 α γ)` with dwell time `paperTau 1 2 2` and nonpositive
Lyapunov derivative everywhere. -/
theorem thm31_witness_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → E → E := fun x u ↦ x + u; let u : E → E := fun x ↦ (-2 : ℝ) • x
    let V : E → ℝ := fun x ↦ ‖x‖ ^ 2; let α : ℝ → ℝ := fun r ↦ r ^ 2
    let γ : ℝ → ℝ := fun r ↦ 4 * r ^ 2; let ts : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.log (4 / 3)
    let hvf : ∀ xHold : E, LipschitzWith 1 (etcStepField f u xHold) := fun xHold ↦
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by simp [etcStepField_apply, f, dist_eq_norm]
    let x₀ : E := WithLp.toLp 2 ![1, 0]; let x := etcSwitchTrajectory f u ts hvf x₀
    IsTriggeredSchedule (eventFuncThm31 α γ) x ts 0 ∧ HasMinInterEventTime ts (paperTau 1 2 2) ∧
      (∀ z e : E, ⟪gradient V z, f z (u (z + e))⟫ ≤ -α ‖z‖ + γ ‖e‖) ∧
      (∀ t ≥ (0 : ℝ), eventFuncThm31 α γ (x t) (x (ts (ODE.gluedSwitchIndex ts t)) - x t) ≥ 0 ∧
        ⟪gradient V (x t), f (x t) (u (x (ts (ODE.gluedSwitchIndex ts t))))⟫ ≤ 0) := by
  set E := EuclideanSpace ℝ (Fin 2)
  let f : E → E → E := fun x u ↦ x + u; let u : E → E := fun x ↦ (-2 : ℝ) • x
  let V : E → ℝ := fun x ↦ ‖x‖ ^ 2; let α : ℝ → ℝ := fun r ↦ r ^ 2
  let γ : ℝ → ℝ := fun r ↦ 4 * r ^ 2; let τ_trig : ℝ := Real.log (4 / 3)
  let ts : ℕ → ℝ := fun k ↦ (k : ℝ) * τ_trig
  let hvf : ∀ xHold : E, LipschitzWith 1 (etcStepField f u xHold) := fun xHold ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by simp [etcStepField_apply, f, dist_eq_norm]
  let x₀ : E := WithLp.toLp 2 ![1, 0]; let x := etcSwitchTrajectory f u ts hvf x₀
  have hτ_pos : 0 < τ_trig := Real.log_pos (by norm_num)
  have hx0 : x₀ ≠ 0 := fun h ↦ by have h0 := congrArg (fun v : E ↦ v 0) h; simp [x₀] at h0
  have ht0 : ts 0 = 0 := by simp [ts]
  have hts_mono : StrictMono ts :=
    fun a b hab ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hτ_pos
  have hts_top : Tendsto ts atTop atTop :=
    tendsto_atTop_of_hasMinInterEventTime hτ_pos fun k ↦ by dsimp only [ts]; push_cast; linarith
  have hxt_seg : ∀ k : ℕ, ∀ t ∈ Icc (ts k) (ts (k + 1)),
      x t = (2 - Real.exp (t - ts k)) • x (ts k) := fun k t ht ↦ by
    rw [show x t = etcSwitchTrajectory f u ts hvf x₀ t from rfl,
      etcSwitchTrajectory_eq_flow_of_mem_Icc hts_mono f u hvf x₀ ht]
    refine flow_zoh_smul hvf (fun r ↦ 2 - Real.exp r) (by norm_num) (x (ts k)) (fun r ↦ ?_) _
    have hd := ((hasDerivAt_const r (2 : ℝ)).fun_sub (Real.hasDerivAt_exp r)).smul_const (x (ts k))
    refine hd.congr_deriv ?_; simp only [etcStepField_apply, f, u]; module
  have hxk_ne : ∀ k : ℕ, x (ts k) ≠ 0 := fun k ↦ by
    induction k with
    | zero => simpa only [x, ht0, etcSwitchTrajectory_zero ht0 hts_mono] using hx0
    | succ k ih =>
        have hstep := hxt_seg k (ts (k + 1)) ⟨(hts_mono (Nat.lt_succ_self k)).le, le_rfl⟩
        rw [hstep, show ts (k + 1) - ts k = τ_trig by dsimp only [ts]; push_cast; ring,
          Real.exp_log (by norm_num)]
        exact smul_ne_zero (by norm_num) ih
  have hev_eq : ∀ k : ℕ, ∀ t ∈ Icc (ts k) (ts (k + 1)),
      eventFuncThm31 α γ (x t) (x (ts k) - x t) =
        (4 - 3 * Real.exp (t - ts k)) * Real.exp (t - ts k) * ‖x (ts k)‖ ^ 2 := fun k t ht ↦ by
    have hxt := hxt_seg k t ht
    have herr : x (ts k) - x t = (Real.exp (t - ts k) - 1) • x (ts k) := by rw [hxt]; module
    rw [eventFuncThm31_apply, herr, hxt]; dsimp only [α, γ]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have hev_sign : ∀ k : ℕ, ∀ t ∈ Ioo (ts k) (ts (k + 1)),
      0 < eventFuncThm31 α γ (x t) (x (ts k) - x t) := fun k t ht ↦ by
    rw [hev_eq k t (Ioo_subset_Icc_self ht)]
    have hlt : t - ts k < τ_trig := by dsimp only [ts] at ht ⊢; push_cast at ht; linarith [ht.2]
    have hexp : Real.exp (t - ts k) < 4 / 3 := by
      simpa only [τ_trig, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)] using
        Real.exp_lt_exp.mpr hlt
    exact mul_pos (mul_pos (by linarith) (Real.exp_pos _))
      (sq_pos_of_pos (norm_pos_iff.mpr (hxk_ne k)))
  have hsched : IsTriggeredSchedule (eventFuncThm31 α γ) x ts 0 :=
    isTriggeredSchedule_of_const_step hτ_pos (fun k ↦ by
      rw [hev_eq k (ts (k + 1)) ⟨(hts_mono (Nat.lt_succ_self k)).le, le_rfl⟩,
        show ts (k + 1) - ts k = τ_trig by dsimp only [ts]; push_cast; ring,
        Real.exp_log (by norm_num)]; norm_num) fun k t ht ↦ (hev_sign k t ht).ne'
  have hmin := etcSwitchTrajectory_hasMinInterEventTime_eventFuncThm31 hvf (D := univ) (lf := 1)
    (lu := 2) (P := 2) (mem_univ 0) (by simp [f]) (by simp [u]) zero_lt_one (by norm_num)
    (by norm_num) (fun x' _ x _ u' u_ ↦ by
      calc ‖f x' u' - f x u_‖ = ‖(x' - x) + (u' - u_)‖ := by dsimp [f]; congr 1; abel
        _ ≤ 1 * (‖x' - x‖ + ‖u' - u_‖) := by rw [one_mul]; exact norm_add_le _ _)
    (fun x' _ x _ ↦ by dsimp [u]; rw [← smul_sub, norm_smul]; norm_num)
    (ODE.isClassK_pow two_ne_zero) ((ODE.isClassK_pow two_ne_zero).const_mul (by norm_num))
    (fun r _ ↦ by ring_nf; rfl) hsched (fun _ _ ↦ mem_univ _)
  have hlyap : ∀ z e : E, ⟪gradient V z, f z (u (z + e))⟫ ≤ -α ‖z‖ + γ ‖e‖ := fun z e ↦ by
    rw [show f z (u (z + e)) = -z + (-2 : ℝ) • e by dsimp only [f, u]; module, gradient_norm_sq,
      inner_add_right, inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq,
      inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial]; dsimp only [α, γ]
    have hcs : -4 * ⟪z, e⟫ ≤ 4 * (‖z‖ * ‖e‖) := by
      linarith [(abs_le.mp (abs_real_inner_le_norm z e)).1]
    have hsq : 4 * (‖z‖ * ‖e‖) ≤ ‖z‖ ^ 2 + 4 * ‖e‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 2 * ‖e‖)]
    linarith
  refine ⟨hsched, hmin, hlyap, fun t ht ↦ ?_⟩
  have hk_mem := ODE.mem_Ico_gluedSwitchIndex ht0 hts_mono hts_top ht
  let k := ODE.gluedSwitchIndex ts t
  have hev_t : 0 ≤ eventFuncThm31 α γ (x t) (x (ts k) - x t) := by
    rcases hk_mem.1.eq_or_lt with hleft | hgt
    · rw [← hleft, sub_self, eventFuncThm31_zero_error (by simp [γ])]; exact sq_nonneg _
    · exact (hev_sign k t ⟨hgt, hk_mem.2⟩).le
  exact ⟨hev_t, by simpa only [add_sub_cancel] using
    lyapunov_le_zero_of_eventFuncThm31_nonneg (hlyap (x t) (x (ts k) - x t)) hev_t⟩

/-- **Non-vacuous gradient-splitting and `σ`-margin witness**: on `EuclideanSpace ℝ (Fin 2)`
with `f x u = -2 • x + u`, `u x = x`, `V x = ‖x‖`, `α r = r`, `lainv = 1`, `M = 1`, `σ = 1 / 2`,
and `ts k = k * ((1 / 2) * log 3)`, `etcSwitchTrajectory` forms a genuine
`IsTriggeredSchedule (eventFunc2Sigma V f u α (1 / 2))`, stays inside `ball 0 2 \ {0}`, satisfies
`HasMinInterEventTime ts (paperTau 2 1 ((1 * 2) * ((1 / 2)⁻¹ * 1) * 1))`, and converges to `0`. -/
theorem thm32_witness_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → E → E := fun x u ↦ (-2 : ℝ) • x + u; let u : E → E := fun x ↦ x
    let V : E → ℝ := fun x ↦ ‖x‖; let α : ℝ → ℝ := fun r ↦ r
    let ts : ℕ → ℝ := fun k ↦ (k : ℝ) * ((1 / 2 : ℝ) * Real.log 3)
    let hvf : ∀ xHold : E, LipschitzWith 2 (etcStepField f u xHold) := fun xHold ↦
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        simp only [etcStepField_apply, f, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub,
          norm_smul]; norm_num
    let x₀ : E := WithLp.toLp 2 ![1, 0]; let x := etcSwitchTrajectory f u ts hvf x₀
    IsTriggeredSchedule (eventFunc2Sigma V f u α (1 / 2)) x ts 0 ∧
      HasMinInterEventTime ts (paperTau 2 1 ((1 * 2) * ((1 / 2 : ℝ)⁻¹ * 1) * 1)) ∧
      Tendsto x atTop (𝓝 0) := by
  set E := EuclideanSpace ℝ (Fin 2)
  let f : E → E → E := fun x u ↦ (-2 : ℝ) • x + u; let u : E → E := fun x ↦ x
  let V : E → ℝ := fun x ↦ ‖x‖; let α : ℝ → ℝ := fun r ↦ r
  let τ_trig : ℝ := (1 / 2 : ℝ) * Real.log 3; let ts : ℕ → ℝ := fun k ↦ (k : ℝ) * τ_trig
  let hvf : ∀ xHold : E, LipschitzWith 2 (etcStepField f u xHold) := fun xHold ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      simp only [etcStepField_apply, f, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub,
        norm_smul]; norm_num
  let x₀ : E := WithLp.toLp 2 ![1, 0]; let x := etcSwitchTrajectory f u ts hvf x₀
  have hτ_pos : 0 < τ_trig := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hx0_norm : ‖x₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [x₀]
  have hx0 : x₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hx0_norm]; exact one_ne_zero)
  have ht0 : ts 0 = 0 := by simp [ts]
  have hts_mono : StrictMono ts :=
    fun a b hab ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hτ_pos
  have hts_top : Tendsto ts atTop atTop :=
    tendsto_atTop_of_hasMinInterEventTime hτ_pos fun k ↦ by dsimp only [ts]; push_cast; linarith
  have hxt_seg : ∀ k : ℕ, ∀ t ∈ Icc (ts k) (ts (k + 1)),
      x t = ((1 + Real.exp (-2 * (t - ts k))) / 2) • x (ts k) := fun k t ht ↦ by
    rw [show x t = etcSwitchTrajectory f u ts hvf x₀ t from rfl,
      etcSwitchTrajectory_eq_flow_of_mem_Icc hts_mono f u hvf x₀ ht]
    refine flow_zoh_smul hvf (fun r ↦ (1 + Real.exp (-2 * r)) / 2) (by norm_num) (x (ts k))
      (fun r ↦ ?_) _
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-2 : ℝ)).exp
    have hd : HasDerivAt (fun r : ℝ ↦ (1 + Real.exp (-2 * r)) / 2) (-Real.exp (-2 * r)) r := by
      convert ((hasDerivAt_const r (1 : ℝ)).add he).div_const 2 using 1; ring
    refine (hd.smul_const (x (ts k))).congr_deriv ?_; simp only [etcStepField_apply, f, u]; module
  have hxk_norm : ∀ k : ℕ, x (ts k) ≠ 0 ∧ ‖x (ts k)‖ ≤ 1 := fun k ↦ by
    induction k with
    | zero =>
        simpa only [x, ht0, etcSwitchTrajectory_zero ht0 hts_mono, hx0_norm] using ⟨hx0, le_rfl⟩
    | succ k ih =>
        have hstep := hxt_seg k (ts (k + 1)) ⟨(hts_mono (Nat.lt_succ_self k)).le, le_rfl⟩
        rw [hstep, show -2 * (ts (k + 1) - ts k) = -Real.log 3 by
          dsimp only [ts, τ_trig]; push_cast; ring, Real.exp_neg, Real.exp_log (by norm_num)]
        refine ⟨smul_ne_zero (by norm_num) ih.1, ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [ih.2]
  have hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ Metric.ball (0 : E) 2 \ {0} := fun t ht ↦ by
    have hk := ODE.mem_Ico_gluedSwitchIndex ht0 hts_mono hts_top ht
    let k := ODE.gluedSwitchIndex ts t; have hxt := hxt_seg k t (Ico_subset_Icc_self hk)
    have hcoeff_pos : 0 < (1 + Real.exp (-2 * (t - ts k))) / 2 := by positivity
    have hcoeff_le : (1 + Real.exp (-2 * (t - ts k))) / 2 ≤ 1 := by
      linarith [Real.exp_le_one_iff.mpr (by linarith [hk.1] : -2 * (t - ts k) ≤ 0)]
    refine ⟨Metric.mem_ball.mpr (by
      rw [dist_zero_right, hxt, norm_smul, Real.norm_of_nonneg hcoeff_pos.le]
      have := mul_le_mul hcoeff_le (hxk_norm k).2 (norm_nonneg _) zero_le_one; linarith),
      by rw [hxt]; exact smul_ne_zero hcoeff_pos.ne' (hxk_norm k).1⟩
  have hev_eq : ∀ k : ℕ, ∀ t ∈ Icc (ts k) (ts (k + 1)),
      eventFunc2Sigma V f u α (1 / 2) (x t) (x (ts k) - x t) =
        ((1 - 3 * Real.exp (-2 * (t - ts k))) / 4) * ‖x (ts k)‖ := fun k t ht ↦ by
    have hxt := hxt_seg k t ht
    have hcoeff_pos : 0 < (1 + Real.exp (-2 * (t - ts k))) / 2 := by positivity
    have hne : x t ≠ 0 := by rw [hxt]; exact smul_ne_zero hcoeff_pos.ne' (hxk_norm k).1
    have hgrad_t : gradient V (x t) = ‖x (ts k)‖⁻¹ • x (ts k) := by
      rw [gradient_norm_of_ne hne, hxt, norm_smul, Real.norm_of_nonneg hcoeff_pos.le,
        mul_inv, smul_smul]; congr 1; field_simp [hcoeff_pos.ne']
    have hdiff_fu : f (x t) (u (x t + (x (ts k) - x t))) - f (x t) (u (x t)) =
        ((1 - Real.exp (-2 * (t - ts k))) / 2) • x (ts k) := by
      rw [add_sub_cancel]; dsimp only [f, u]; rw [add_sub_add_left_eq_sub, hxt]; module
    rw [eventFunc2Sigma_apply, hgrad_t, hdiff_fu, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hxt, norm_smul, Real.norm_of_nonneg hcoeff_pos.le]
    simp only [starRingEnd_apply, star_trivial]; dsimp only [α]
    have hxk_pos : ‖x (ts k)‖ ≠ 0 := norm_ne_zero_iff.mpr (hxk_norm k).1
    field_simp [hxk_pos]; ring
  have hev_neg : ∀ k : ℕ, ∀ t ∈ Ico (ts k) (ts (k + 1)),
      eventFunc2Sigma V f u α (1 / 2) (x t) (x (ts k) - x t) < 0 := fun k t ht ↦ by
    rw [hev_eq k t (Ico_subset_Icc_self ht)]
    have hlt : t - ts k < τ_trig := by dsimp only [ts] at ht ⊢; push_cast at ht; linarith [ht.2]
    have hexp : (3 : ℝ)⁻¹ < Real.exp (-2 * (t - ts k)) := by
      have h1 : -Real.log 3 < -2 * (t - ts k) := by dsimp only [τ_trig] at hlt; linarith
      simpa only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)] using
        Real.exp_lt_exp.mpr h1
    exact mul_neg_of_neg_of_pos (by linarith) (norm_pos_iff.mpr (hxk_norm k).1)
  have hsched : IsTriggeredSchedule (eventFunc2Sigma V f u α (1 / 2)) x ts 0 :=
    isTriggeredSchedule_of_const_step hτ_pos (fun k ↦ by
      rw [hev_eq k (ts (k + 1)) ⟨(hts_mono (Nat.lt_succ_self k)).le, le_rfl⟩,
        show -2 * (ts (k + 1) - ts k) = -Real.log 3 by dsimp only [ts, τ_trig]; push_cast; ring,
        Real.exp_neg, Real.exp_log (by norm_num)]; norm_num)
      fun k t ht ↦ (hev_neg k t (Ioo_subset_Ico_self ht)).ne
  have hgrad_cont : ContinuousOn (gradient V) (Metric.ball (0 : E) 2 \ {0}) := by
    let S : Set E := Metric.ball (0 : E) 2 \ {0}
    exact (((continuous_norm.continuousOn (s := S)).inv₀ fun y hy ↦ norm_ne_zero_iff.mpr hy.2).smul
      (continuousOn_id (s := S))).congr fun y hy ↦ gradient_norm_of_ne hy.2
  have hmin := etcSwitchTrajectory_hasMinInterEventTime_eventFunc2Sigma hvf (D := Metric.ball 0 2)
    (M := 1) (lf := 2) (lu := 1) (lainv := 1) (σ := 1 / 2)
    (Metric.mem_ball_self (by norm_num)) (by simp [f]) (by simp [u]) (by norm_num) zero_lt_one
    zero_lt_one zero_lt_one (by norm_num) (fun z _ ↦ norm_gradient_norm_le_one z) hgrad_cont
    (fun x' _ x _ u' u_ ↦ by
      calc ‖f x' u' - f x u_‖ = ‖(-2 : ℝ) • (x' - x) + (u' - u_)‖ := by
            dsimp [f]; congr 1; rw [smul_sub]; abel
        _ ≤ ‖(-2 : ℝ) • (x' - x)‖ + ‖u' - u_‖ := norm_add_le _ _
        _ = 2 * ‖x' - x‖ + ‖u' - u_‖ := by rw [norm_smul]; norm_num
        _ ≤ 2 * (‖x' - x‖ + ‖u' - u_‖) := by linarith [norm_nonneg (u' - u_)])
    (fun x' _ x _ ↦ by dsimp [u]; rw [one_mul]) ODE.isClassK_id
    (fun r₁ r₂ _ _ ↦ by dsimp [α]; rw [one_mul]) hsched (fun t ht ↦ (hx_mem t ht).1)
  have hVstab : ∀ z ∈ Metric.ball (0 : E) 2 \ {0}, ⟪gradient V z, f z (u z)⟫ ≤ -α ‖z‖ :=
    fun z hz ↦ by
      rw [gradient_norm_of_ne hz.2, show f z (u z) = -z by dsimp only [f, u]; module,
        inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq]
      simp only [starRingEnd_apply, star_trivial]; dsimp only [α]
      have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz.2; field_simp [hzn]; linarith
  have htend := tendsto_zero_of_eventFunc2Sigma (Metric.isOpen_ball.sdiff isClosed_singleton)
    (σ := 1 / 2) (by norm_num) ODE.isClassK_id ODE.isClassK_id
    (fun z hz ↦ (TauCeti.hasFDerivAt_norm_of_ne hz.2).differentiableAt.differentiableWithinAt)
    (fun _ _ ↦ le_rfl)
    (by simpa only [norm_zero] using (continuous_norm.continuousAt (x := (0 : E))).tendsto)
    hVstab hts_mono.monotone hts_top ht0
    (etcSwitchTrajectory_continuous ht0 hts_mono hts_top f u hvf x₀).continuousOn hx_mem
    (fun _ _ ht ↦ etcSwitchTrajectory_hasDerivWithinAt hts_mono f u hvf x₀ ht)
    fun k t ht ↦ (hev_neg k t ht).le
  exact ⟨hsched, hmin, htend⟩

end Witnesses

end Papers.arxiv_2507_14653
