module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Corbett, Dmitry Kangin, "Imbedding
   Deep Neural Networks", arXiv:2202.00113 (v1), https://arxiv.org/abs/2202.00113. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00113.CalculusAndBolza
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Forward Invariant Imbedding Theorem, Constructive Flows, and Imbedding Rules

This module formalizes (under standard Lean axioms) the forward invariant imbedding PDE for
state trajectories and parameter controls, constructive existence and joint differentiability of
nonautonomous Neural ODE flows via `ODE.nonautFlow`, specialization to control-independent
dynamics, derivation from Bellman's Principle of Optimality, and the composition and integral
imbedding rules for `arXiv:2202.00113v1` (*Imbedding Deep Neural Networks*, Andrew Corbett and
Dmitry Kangin).

## Main declarations

- `thm_forward`, `thm_forward_interior`, `thm_forward_matrix`, `thm_forward_interior_matrix`,
  `thm_forward_endpoint`, `thm_forward_endpoint_within`: forward invariant imbedding PDE
  `\nabla_p \mathbf{z}(t; p, \mathbf{x}) = -\nabla_{\mathbf{x}} \mathbf{z}(t; p, \mathbf{x})
  \cdot \mathbf{\Phi}(p, \mathbf{x})` in Fréchet and coordinate Jacobian matrix forms, both on
  `Icc p t` and at interior points, including the terminal endpoint specialization `t = q`.
- `control_invariant_imbedding`, `control_invariant_imbedding_interior`,
  `control_invariant_imbedding_matrix`, `control_invariant_imbedding_interior_matrix`: forward
  invariant imbedding PDE `\nabla_p \boldsymbol{\theta}(t; p, \mathbf{x}) =
  -\nabla_{\mathbf{x}} \boldsymbol{\theta}(t; p, \mathbf{x}) \cdot \mathbf{\Phi}(p, \mathbf{x})`
  for parameter controls.
- `exists_stateTrajectory_nonautFlow`, `contDiff_nonautFlow_state`, `contDiff_nonautFlow_diag`:
  constructive existence and `C^1` initial-state regularity of Neural ODE state trajectories
  via `ODE.nonautFlow`.
- `hasFDerivWithinAt_nonautFlow_prod`, `differentiableAt_nonautFlow_prod`,
  `hasDerivAt_nonautFlow_initTime`: joint initial-time and initial-state differentiability of
  `ODE.nonautFlow` on `Icc p₀ q ×ˢ univ` and at interior points `(p, x)`.
- `isFlowConsistent_of_control_indep`, `isStateTrajectory_of_control_indep`,
  `thm_forward_of_control_indep`: flow consistency, trajectory property, and full `HasDerivAt`
  forward invariant imbedding PDE for control-independent vector fields.
- `thm_forward_of_unique_optimal`, `control_invariant_imbedding_of_unique_optimal`: forward
  invariant imbedding PDEs for optimal trajectories and controls induced by unique Bolza
  minimizers via `bellman_optimality_of_unique_minimizer`.
- `imbedding_composition_rule`, `imbedding_control_composition_rule`,
  `imbedding_integral_rule`: semigroup composition and fundamental-theorem integral representations
  connecting imbedded intervals `[p₂, q]` and `[p₁, q]`.
- `linearControl_forwardImbedding_witness`: concrete benchmark witness instantiating the
  forward invariant imbedding PDE and integral rule on a linear-control Neural ODE.

## Source correspondence

Corresponds to `inimnet-camera-ready.tex`:
- Section 1: `thm_forward_endpoint`, `thm_forward_endpoint_within`.
- Section 2.2 and
  Appendix E.4: `thm_forward`,
  `thm_forward_interior`, `thm_forward_matrix`, `thm_forward_interior_matrix`,
  `control_invariant_imbedding`, `control_invariant_imbedding_interior`,
  `control_invariant_imbedding_matrix`, `control_invariant_imbedding_interior_matrix`.
- Appendix B:
  `imbedding_composition_rule` and `imbedding_integral_rule` (with the free index `y` in
  `\nabla_{\mathbf{x}} \mathbf{z}(t; p, y)` of  regularized to
  `\mathbf{x}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2202_00113

/-! ### Private invariant imbedding and Banach-flow differentiability helpers -/

section Helpers

/-- Core invariant imbedding identity on `Icc p t` (`p < t`) for any field `K` satisfying
`K t r (z r p x) = K t p x` along a state trajectory `IsStateTrajectory f z theta p q x`. -/
private lemma imbedding_derivWithin_of_comp {N M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {K : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → E}
    {p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hpt : p < t) (htq : t ≤ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hcomp : ∀ r ∈ Icc p t, K t r (z r p x) = K t p x)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ K t q'.1 q'.2)
      (Icc p t ×ˢ univ) (p, x)) :
    derivWithin (fun r ↦ K t r x) (Icc p t) p =
      -fderiv ℝ (fun y ↦ K t p y) x (inimDrift f theta p x) := by
  let H : ℝ × EuclideanSpace ℝ (Fin N) → E := fun q' ↦ K t q'.1 q'.2
  let g : ℝ → EuclideanSpace ℝ (Fin N) := fun r ↦ z r p x
  have hp_mem : p ∈ Icc p t := ⟨le_rfl, hpt.le⟩
  have hgp : g p = x := hz.init
  have hH : DifferentiableWithinAt ℝ H (Icc p t ×ˢ univ) (p, g p) := by
    simpa only [g, hgp] using hdiff
  have hg_pq : HasDerivWithinAt g (f p (z p p x) (theta p p x)) (Icc p q) p :=
    hz.hasDerivWithinAt ⟨le_rfl, hpt.le.trans htq⟩
  have hg_pt : HasDerivWithinAt g (inimDrift f theta p x) (Icc p t) p := by
    rw [hz.init, ← inimDrift_apply f theta p x] at hg_pq
    exact hg_pq.mono (Icc_subset_Icc_right htq)
  have hchain := hasDerivWithinAt_uncurry_comp hpt hp_mem hH hg_pt
  simp only [H, g, hgp] at hchain
  have hconst : HasDerivWithinAt (fun r ↦ K t r (z r p x)) 0 (Icc p t) p :=
    (hasDerivWithinAt_const p (Icc p t) (K t p x)).congr hcomp
      (hcomp p hp_mem)
  have hud : UniqueDiffWithinAt ℝ (Icc p t) p :=
    (uniqueDiffOn_Icc hpt).uniqueDiffWithinAt hp_mem
  have h1 := hchain.derivWithin hud
  have h2 := hconst.derivWithin hud
  rw [h2] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

/-- Interior `HasDerivAt` version of `imbedding_derivWithin_of_comp` when `(r', y) ↦ K t r' y`
is `DifferentiableAt ℝ` at `(p, x)`. -/
private lemma imbedding_hasDerivAt_of_comp {N M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {K : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → E}
    {p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hpt : p < t) (htq : t ≤ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hcomp : ∀ r ∈ Icc p t, K t r (z r p x) = K t p x)
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ K t q'.1 q'.2) (p, x)) :
    HasDerivAt (fun r ↦ K t r x)
      (-fderiv ℝ (fun y ↦ K t p y) x (inimDrift f theta p x)) p := by
  have hcurve : DifferentiableAt ℝ (fun r : ℝ ↦ (r, x)) p :=
    (differentiableAt_id : DifferentiableAt ℝ id p).prodMk (differentiableAt_const x)
  have hr_diff : DifferentiableAt ℝ (fun r : ℝ ↦ K t r x) p :=
    DifferentiableAt.comp (f := fun r : ℝ ↦ (r, x)) p hdiff hcurve
  have hud : UniqueDiffWithinAt ℝ (Icc p t) p :=
    (uniqueDiffOn_Icc hpt).uniqueDiffWithinAt ⟨le_rfl, hpt.le⟩
  have hdw : derivWithin (fun r ↦ K t r x) (Icc p t) p =
      deriv (fun r ↦ K t r x) p :=
    hr_diff.hasDerivAt.hasDerivWithinAt.derivWithin hud
  have hpde := imbedding_derivWithin_of_comp hpt htq hz hcomp hdiff.differentiableWithinAt
  have hd := hr_diff.hasDerivAt
  rw [← hdw, hpde] at hd
  exact hd

/-- Spatial Lipschitz bound on `Icc p₀ q` deduced from `C^1` regularity and a uniform operator
norm bound on `fderiv ℝ (F τ)`. -/
private lemma lipschitzOn_of_norm_fderiv_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {p₀ q K : ℝ}
    (hF_c1 : ∀ τ ∈ Icc p₀ q, ContDiff ℝ 1 (F τ))
    (hF_bound : ∀ τ ∈ Icc p₀ q, ∀ y, ‖fderiv ℝ (F τ) y‖ ≤ K) :
    ∀ τ ∈ Icc p₀ q, ∀ y₁ y₂, ‖F τ y₁ - F τ y₂‖ ≤ K * ‖y₁ - y₂‖ :=
  fun τ hτ y₁ y₂ ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hF_c1 τ hτ).differentiable (by simp) z)
      (fun z _ ↦ hF_bound τ hτ z) (mem_univ y₂) (mem_univ y₁)

/-- Continuity on `Icc p₀ q ×ˢ univ` of `iteratedFDeriv ℝ k` for `k ≤ 1` from continuity of
`uncurry F` and `(τ, y) ↦ fderiv ℝ (F τ) y`. -/
private lemma iteratedFDeriv_le_one_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {p₀ q : ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc p₀ q ×ˢ univ))
    (hF_fderiv : ContinuousOn (fun q' : ℝ × E ↦ fderiv ℝ (F q'.1) q'.2) (Icc p₀ q ×ˢ univ)) :
    ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn (fun q' : ℝ × E ↦ iteratedFDeriv ℝ k (F q'.1) q'.2) (Icc p₀ q ×ˢ univ) := by
  intro k hk
  have hk_le : k ≤ 1 := by exact_mod_cast hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl
  · have hfun : (fun q' : ℝ × E ↦ iteratedFDeriv ℝ 0 (F q'.1) q'.2) =
        (continuousMultilinearCurryFin0 ℝ E E).symm ∘ Function.uncurry F := by
      ext q' v
      simp [continuousMultilinearCurryFin0_symm_apply]
      rfl
    rw [hfun]
    exact (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp_continuousOn hF_cont
  · have hfun : (fun q' : ℝ × E ↦ iteratedFDeriv ℝ 1 (F q'.1) q'.2) =
        (continuousMultilinearCurryFin1 ℝ E E).symm ∘
          (fun q' : ℝ × E ↦ fderiv ℝ (F q'.1) q'.2) := by
      ext q' v
      simp [continuousMultilinearCurryFin1_symm_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ E E).symm.continuous.comp_continuousOn hF_fderiv

/-- Joint derivative of `(r, y) ↦ ODE.nonautFlow F p₀ q r y p` at `(p, x)` within
`Icc p₀ q ×ˢ univ`. -/
private lemma hasFDerivWithinAt_nonautFlow_init {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E} {p₀ q K p : ℝ} (x : E)
    (hp : p ∈ Icc p₀ q)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc p₀ q ×ˢ univ))
    (hF_lip : ∀ τ ∈ Icc p₀ q, ∀ y₁ y₂, ‖F τ y₁ - F τ y₂‖ ≤ K * ‖y₁ - y₂‖) :
    HasFDerivWithinAt
      (fun q' : ℝ × E ↦ ODE.nonautFlow F p₀ q q'.1 q'.2 p)
      (ContinuousLinearMap.snd ℝ ℝ E -
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (F p x))
      (Icc p₀ q ×ˢ univ) (p, x) := by
  set K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  have hF_lip' : ∀ τ ∈ Icc p₀ q, ∀ y₁ y₂, ‖F τ y₁ - F τ y₂‖ ≤ K' * ‖y₁ - y₂‖ :=
    fun τ hτ y₁ y₂ ↦ (hF_lip τ hτ y₁ y₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun τ ↦ F τ x)
    (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, mem_univ _⟩)
  obtain ⟨δ, hδ, hδ_bound⟩ :=
    Metric.continuousWithinAt_iff.mp (hF_cont (p, x) ⟨hp, mem_univ x⟩) c hc
  set E_exp : ℝ := Real.exp (K' * (q - p₀))
  have hE_pos : 0 < E_exp := Real.exp_pos _
  have hgr_tend : Tendsto (fun r : ℝ ↦ gronwallBound 0 K' (max C 0) |r - p|) (𝓝 p) (𝓝 0) := by
    have hcont : Continuous fun r : ℝ ↦ gronwallBound 0 K' (max C 0) |r - p| := by
      unfold gronwallBound
      split_ifs <;> fun_prop
    simpa only [sub_self, abs_zero, gronwallBound_x0] using (hcont.continuousAt (x := p)).tendsto
  have h_r1 : ∀ᶠ q' : ℝ × E in 𝓝 (p, x), |q'.1 - p| < δ :=
    (continuousAt_fst : ContinuousAt Prod.fst (p, x)).tendsto.eventually (Metric.ball_mem_nhds p hδ)
  have h_r2 : ∀ᶠ q' : ℝ × E in 𝓝 (p, x), gronwallBound 0 K' (max C 0) |q'.1 - p| < δ / 2 :=
    (hgr_tend.comp (continuousAt_fst : ContinuousAt Prod.fst (p, x)).tendsto).eventually
      (Iio_mem_nhds (half_pos hδ))
  have h_y : ∀ᶠ q' : ℝ × E in 𝓝 (p, x), ‖q'.2 - x‖ < δ / (2 * E_exp) := by
    have h_tend : Tendsto (fun q' : ℝ × E ↦ ‖q'.2 - x‖) (𝓝 (p, x)) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        ((continuousAt_snd : ContinuousAt Prod.snd (p, x)).sub_const x).norm
    exact h_tend.eventually (Iio_mem_nhds (div_pos hδ (by positivity)))
  have hnear : ∀ᶠ q' : ℝ × E in 𝓝[Icc p₀ q ×ˢ univ] (p, x),
      |q'.1 - p| < δ ∧ gronwallBound 0 K' (max C 0) |q'.1 - p| < δ / 2 ∧
        ‖q'.2 - x‖ < δ / (2 * E_exp) :=
    nhdsWithin_le_nhds (h_r1.and (h_r2.and h_y))
  filter_upwards [self_mem_nhdsWithin, hnear] with q' hq' ⟨hr_dist, hr_gr, hy_dist⟩
  rcases q' with ⟨r, y⟩
  have hr : r ∈ Icc p₀ q := hq'.1
  have hflow_int :
      IntervalIntegrable (fun s ↦ F s (ODE.nonautFlow F p₀ q r y s)) volume r p :=
    ((hF_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow hr hF_cont hF_lip y))
      fun s hs ↦ ⟨hs, mem_univ _⟩).mono (uIcc_subset_Icc hr hp)).intervalIntegrable
  rw [ODE.nonautFlow_init F hp x, ODE.nonautFlow_eq_integral hr hF_cont hF_lip y hp]
  have hlin_val :
      (ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight (F p x))
        ((r, y) - (p, x)) =
      (y - x) - (r - p) • F p x := rfl
  have hsmul : -((p - r) • F p x) = (r - p) • F p x := by rw [← neg_smul, neg_sub]
  have halg : y + (∫ s in r..p, F s (ODE.nonautFlow F p₀ q r y s)) - x -
      (y - x - (r - p) • F p x) =
      ∫ s in r..p, (F s (ODE.nonautFlow F p₀ q r y s) - F p x) := by
    rw [intervalIntegral.integral_sub hflow_int continuousOn_const.intervalIntegrable,
      intervalIntegral.integral_const, sub_eq_add_neg _ ((p - r) • F p x), hsmul]
    abel
  rw [hlin_val, halg]
  have hclose : ∀ s ∈ uIcc r p, ‖F s (ODE.nonautFlow F p₀ q r y s) - F p x‖ ≤ c := by
    intro s hs
    have hs_mem : s ∈ Icc p₀ q := uIcc_subset_Icc hr hp hs
    have hs_abs : |s - p| ≤ |r - p| ∧ |s - r| ≤ |r - p| := by
      rw [mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by rw [abs_le]; constructor <;> linarith [le_abs_self (r - p), neg_le_abs (r - p)],
               by rw [abs_le]; constructor <;> linarith [le_abs_self (r - p), neg_le_abs (r - p)]⟩
    have hgr_x : ‖ODE.nonautFlow F p₀ q r x s - x‖ ≤ gronwallBound 0 K' (max C 0) |s - r| := by
      refine TauCeti.norm_le_gronwallBound_of_norm_deriv_le
        (f := fun τ ↦ ODE.nonautFlow F p₀ q r x τ - x)
        (f' := fun τ ↦ F τ (ODE.nonautFlow F p₀ q r x τ))
        (δ := 0) (K := K') (ε := max C 0) hr
        ((ODE.continuousOn_nonautFlow hr hF_cont hF_lip x).sub continuousOn_const)
        (fun τ hτ ↦ (ODE.hasDerivAt_nonautFlow hr hF_cont hF_lip x hτ).sub_const x)
        (by simp [ODE.nonautFlow_init F hr]) (fun τ hτ ↦ ?_) s hs_mem
      rw [← sub_add_cancel (F τ (ODE.nonautFlow F p₀ q r x τ)) (F τ x)]
      exact (norm_add_le _ _).trans (add_le_add (hF_lip' τ (Ioo_subset_Icc_self hτ) _ _)
        ((hC τ (Ioo_subset_Icc_self hτ)).trans (le_max_left C 0)))
    have hlip_y : ‖ODE.nonautFlow F p₀ q r y s - ODE.nonautFlow F p₀ q r x s‖ ≤
        ‖y - x‖ * E_exp := by
      have hdist := ODE.dist_nonautFlow_self_le hr hs_mem hF_cont hF_lip' y x
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have hsr : |s - r| ≤ q - p₀ := by
        rw [abs_le]
        constructor <;> linarith [hs_mem.1, hs_mem.2, hr.1, hr.2]
      exact hdist.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsr hK')) (norm_nonneg _))
    have hstate_dist : ‖ODE.nonautFlow F p₀ q r y s - x‖ < δ := by
      calc ‖ODE.nonautFlow F p₀ q r y s - x‖
        _ = ‖(ODE.nonautFlow F p₀ q r y s - ODE.nonautFlow F p₀ q r x s) +
              (ODE.nonautFlow F p₀ q r x s - x)‖ := by
            congr 1; abel
        _ ≤ ‖ODE.nonautFlow F p₀ q r y s - ODE.nonautFlow F p₀ q r x s‖ +
              ‖ODE.nonautFlow F p₀ q r x s - x‖ := norm_add_le _ _
        _ < (δ / (2 * E_exp)) * E_exp + δ / 2 := by
            refine add_lt_add (lt_of_le_of_lt hlip_y ((mul_lt_mul_iff_left₀ hE_pos).mpr hy_dist)) ?_
            exact hgr_x.trans_lt
              ((gronwallBound_mono le_rfl (le_max_right C 0) hK' hs_abs.2).trans_lt hr_gr)
        _ = δ := by field_simp; ring
    have hpair : dist (s, ODE.nonautFlow F p₀ q r y s) (p, x) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      exact max_lt (hs_abs.1.trans_lt hr_dist) hstate_dist
    have hdist := hδ_bound ⟨hs_mem, mem_univ _⟩ hpair
    rw [dist_eq_norm] at hdist
    exact hdist.le
  have hint_le : ‖∫ s in r..p, (F s (ODE.nonautFlow F p₀ q r y s) - F p x)‖ ≤ c * |p - r| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs ↦ hclose s (uIoc_subset_uIcc hs))
  have hnorm_le : |p - r| ≤ ‖(r, y) - (p, x)‖ := by
    rw [abs_sub_comm]
    exact le_max_left |r - p| ‖y - x‖
  exact hint_le.trans (mul_le_mul_of_nonneg_left hnorm_le hc.le)

/-- Continuity on `Icc p₀ q ×ˢ univ` of `(s, w) ↦ f s w (u s)` from joint continuity of `f` and
continuity of `u` on `Icc p₀ q`. -/
private lemma continuousOn_uncurry_of_control {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin M)} {p₀ q : ℝ}
    (hf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 q'.2.1 q'.2.2)
      (Icc p₀ q ×ˢ univ ×ˢ univ))
    (hu_cont : ContinuousOn u (Icc p₀ q)) :
    ContinuousOn (Function.uncurry fun s w ↦ f s w (u s)) (Icc p₀ q ×ˢ univ) := by
  have hmap : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ (q'.1, q'.2, u q'.1))
      (Icc p₀ q ×ˢ univ) :=
    continuousOn_fst.prodMk
      (continuousOn_snd.prodMk (hu_cont.comp continuousOn_fst fun q' hq' ↦ hq'.1))
  exact hf_cont.comp hmap fun q' hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩

end Helpers

/-! ### Forward Invariant Imbedding Theorem for State Trajectories -/

section ForwardTheorem

/-- **Forward Invariant Imbedding Theorem** (within-interval Fréchet form): for `p₀ ≤ p < t ≤ q`,
if `z` and `theta` are flow-consistent on `[p₀, q]`, `s ↦ z s p x` is a state trajectory on
`[p, q]`, and `(r, y) ↦ z t r y` is jointly differentiable within `Icc p t ×ˢ univ` at `(p, x)`,
then the depth derivative at `p` satisfies `derivWithin (fun r ↦ z t r x) (Icc p t) p =
-fderiv ℝ (fun y ↦ z t p y) x (inimDrift f theta p x)`. -/
theorem thm_forward {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z t q'.1 q'.2)
      (Icc p t ×ˢ univ) (p, x)) :
    derivWithin (fun r ↦ z t r x) (Icc p t) p =
      -fderiv ℝ (fun y ↦ z t p y) x (inimDrift f theta p x) :=
  imbedding_derivWithin_of_comp hpt htq hz
    (fun _ hr ↦ hcons.state_comp hp₀ hr.1 (hr.2.trans htq) x hr.2 htq) hdiff

/-- **Forward Invariant Imbedding Theorem** (interior `HasDerivAt` Fréchet form): when
`(r, y) ↦ z t r y` is jointly `DifferentiableAt ℝ` at `(p, x)`, `r ↦ z t r x` has bilateral
derivative `-fderiv ℝ (fun y ↦ z t p y) x (inimDrift f theta p x)` at `p`. -/
theorem thm_forward_interior {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z t q'.1 q'.2) (p, x)) :
    HasDerivAt (fun r ↦ z t r x)
      (-fderiv ℝ (fun y ↦ z t p y) x (inimDrift f theta p x)) p :=
  imbedding_hasDerivAt_of_comp hpt htq hz
    (fun _ hr ↦ hcons.state_comp hp₀ hr.1 (hr.2.trans htq) x hr.2 htq) hdiff

/-- **Forward Invariant Imbedding Theorem** (within-interval coordinate Jacobian matrix form):
`derivWithin (fun r ↦ z t r x) (Icc p t) p =
-Matrix.toEuclideanLin (jacobian (fun y ↦ z t p y) x) (inimDrift f theta p x)`. -/
theorem thm_forward_matrix {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z t q'.1 q'.2)
      (Icc p t ×ˢ univ) (p, x)) :
    derivWithin (fun r ↦ z t r x) (Icc p t) p =
      -Matrix.toEuclideanLin (jacobian (fun y ↦ z t p y) x) (inimDrift f theta p x) := by
  rw [thm_forward hp₀ hpt htq hcons hz hdiff, toEuclideanLin_jacobian_apply]

/-- **Forward Invariant Imbedding Theorem** (interior `HasDerivAt` coordinate Jacobian matrix form):
`HasDerivAt (fun r ↦ z t r x)
(-Matrix.toEuclideanLin (jacobian (fun y ↦ z t p y) x) (inimDrift f theta p x)) p`. -/
theorem thm_forward_interior_matrix {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z t q'.1 q'.2) (p, x)) :
    HasDerivAt (fun r ↦ z t r x)
      (-Matrix.toEuclideanLin (jacobian (fun y ↦ z t p y) x) (inimDrift f theta p x)) p := by
  rw [toEuclideanLin_jacobian_apply]
  exact thm_forward_interior hp₀ hpt htq hcons hz hdiff

/-- **Terminal-Endpoint Forward Invariant Imbedding PDE** (interior `HasDerivAt` form at `t = q`):
`HasDerivAt (fun r ↦ z q r x)
(-Matrix.toEuclideanLin (jacobian (fun y ↦ z q p y) x) (inimDrift f theta p x)) p`. -/
theorem thm_forward_endpoint {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpq : p < q)
    (hcons : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z q q'.1 q'.2) (p, x)) :
    HasDerivAt (fun r ↦ z q r x)
      (-Matrix.toEuclideanLin (jacobian (fun y ↦ z q p y) x) (inimDrift f theta p x)) p :=
  thm_forward_interior_matrix hp₀ hpq le_rfl hcons hz hdiff

/-- **Terminal-Endpoint Forward Invariant Imbedding PDE** (within-interval form at `t = q`):
`derivWithin (fun r ↦ z q r x) (Icc p q) p =
-Matrix.toEuclideanLin (jacobian (fun y ↦ z q p y) x) (inimDrift f theta p x)`. -/
theorem thm_forward_endpoint_within {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p q : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpq : p < q)
    (hcons : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z q q'.1 q'.2)
      (Icc p q ×ˢ univ) (p, x)) :
    derivWithin (fun r ↦ z q r x) (Icc p q) p =
      -Matrix.toEuclideanLin (jacobian (fun y ↦ z q p y) x) (inimDrift f theta p x) :=
  thm_forward_matrix hp₀ hpq le_rfl hcons hz hdiff

end ForwardTheorem

/-! ### Control Invariant Imbedding Identity -/

section ControlImbedding

/-- **Control Invariant Imbedding Identity** (within-interval Fréchet form): under flow consistency
on `[p₀, q]`, state trajectory dynamics on `[p, q]`, and joint differentiability of `theta t · ·`
within `Icc p t ×ˢ univ` at `(p, x)`,
`derivWithin (fun r ↦ theta t r x) (Icc p t) p =
-fderiv ℝ (fun y ↦ theta t p y) x (inimDrift f theta p x)`. -/
theorem control_invariant_imbedding {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ theta t q'.1 q'.2)
      (Icc p t ×ˢ univ) (p, x)) :
    derivWithin (fun r ↦ theta t r x) (Icc p t) p =
      -fderiv ℝ (fun y ↦ theta t p y) x (inimDrift f theta p x) :=
  imbedding_derivWithin_of_comp hpt htq hz
    (fun _ hr ↦ hcons.control_comp hp₀ hr.1 (hr.2.trans htq) x hr.2 htq) hdiff

/-- **Control Invariant Imbedding Identity** (interior `HasDerivAt` Fréchet form): when
`(r, y) ↦ theta t r y` is jointly `DifferentiableAt ℝ` at `(p, x)`,
`HasDerivAt (fun r ↦ theta t r x) (-fderiv ℝ (fun y ↦ theta t p y) x (inimDrift f theta p x)) p`. -/
theorem control_invariant_imbedding_interior {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ theta t q'.1 q'.2) (p, x)) :
    HasDerivAt (fun r ↦ theta t r x)
      (-fderiv ℝ (fun y ↦ theta t p y) x (inimDrift f theta p x)) p :=
  imbedding_hasDerivAt_of_comp hpt htq hz
    (fun _ hr ↦ hcons.control_comp hp₀ hr.1 (hr.2.trans htq) x hr.2 htq) hdiff

/-- **Control Invariant Imbedding Identity** (within-interval coordinate Jacobian matrix form):
`derivWithin (fun r ↦ theta t r x) (Icc p t) p =
-Matrix.toEuclideanLin (jacobian (fun y ↦ theta t p y) x) (inimDrift f theta p x)`. -/
theorem control_invariant_imbedding_matrix {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hdiff : DifferentiableWithinAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ theta t q'.1 q'.2)
      (Icc p t ×ˢ univ) (p, x)) :
    derivWithin (fun r ↦ theta t r x) (Icc p t) p =
      -Matrix.toEuclideanLin (jacobian (fun y ↦ theta t p y) x) (inimDrift f theta p x) := by
  rw [control_invariant_imbedding hp₀ hpt htq hcons hz hdiff, toEuclideanLin_jacobian_apply]

/-- **Control Invariant Imbedding Identity** (interior `HasDerivAt` Jacobian matrix form):
`HasDerivAt (fun r ↦ theta t r x)
(-Matrix.toEuclideanLin (jacobian (fun y ↦ theta t p y) x) (inimDrift f theta p x)) p`. -/
theorem control_invariant_imbedding_interior_matrix {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q)
    (hz : IsStateTrajectory f z theta p q x)
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ theta t q'.1 q'.2) (p, x)) :
    HasDerivAt (fun r ↦ theta t r x)
      (-Matrix.toEuclideanLin (jacobian (fun y ↦ theta t p y) x) (inimDrift f theta p x)) p := by
  rw [toEuclideanLin_jacobian_apply]
  exact control_invariant_imbedding_interior hp₀ hpt htq hcons hz hdiff

end ControlImbedding

/-! ### Constructive Flow Existence, Joint Differentiability, and Specializations -/

section ConstructiveFlows

/-- **Constructive State Trajectory Existence via `ODE.nonautFlow`**: if `f` is jointly
continuous, `t ↦ theta t p x` is continuous on `[p, q]`, and `f t · (theta t p x)` is globally
`K`-Lipschitz on `[p, q]`, then `ODE.nonautFlow (fun t w ↦ f t w (theta t r y)) r q r y s`
satisfies `IsStateTrajectory f ... theta p q x`. -/
theorem exists_stateTrajectory_nonautFlow {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p q K : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hpq : p ≤ q)
    (hf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 q'.2.1 q'.2.2)
      (Icc p q ×ˢ univ ×ˢ univ))
    (htheta_cont : ContinuousOn (fun t ↦ theta t p x) (Icc p q))
    (hf_lip : ∀ t ∈ Icc p q, ∀ z₁ z₂,
      ‖f t z₁ (theta t p x) - f t z₂ (theta t p x)‖ ≤ K * ‖z₁ - z₂‖) :
    IsStateTrajectory f
      (fun s r y ↦ ODE.nonautFlow (fun t w ↦ f t w (theta t r y)) r q r y s)
      theta p q x := by
  let F : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun t w ↦ f t w (theta t p x)
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc p q ×ˢ univ) :=
    continuousOn_uncurry_of_control hf_cont htheta_cont
  rw [isStateTrajectory_iff]
  refine ⟨ODE.nonautFlow_init F ⟨le_rfl, hpq⟩ x, fun t ht ↦ ?_⟩
  exact ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hpq⟩ hF_cont hf_lip x ht

/-- **Initial-State `C^1` Smoothness for Fixed-Control `ODE.nonautFlow`**: when `f` has continuous
state derivative on `Icc p q ×ˢ univ ×ˢ univ`, `t ↦ theta t p x` is continuous on `Icc p q`, and
`f t · (theta t p x)` is globally `K`-Lipschitz on `Icc p q`, the flow map
`y ↦ ODE.nonautFlow (fun t w ↦ f t w (theta t p x)) p q p y s` is `ContDiff ℝ 1` for every
`s ∈ Icc p q`. -/
theorem contDiff_nonautFlow_state {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p q s K : ℝ} (x : EuclideanSpace ℝ (Fin N))
    (hpq : p ≤ q) (hs : s ∈ Icc p q)
    (hf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 q'.2.1 q'.2.2)
      (Icc p q ×ˢ univ ×ˢ univ))
    (htheta_cont : ContinuousOn (fun t ↦ theta t p x) (Icc p q))
    (hf_c1 : ∀ t ∈ Icc p q, ContDiff ℝ 1 (fun z ↦ f t z (theta t p x)))
    (hf_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun z ↦ f q'.1 z q'.2.2) q'.2.1)
      (Icc p q ×ˢ univ ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc p q, ∀ z₁ z₂,
      ‖f t z₁ (theta t p x) - f t z₂ (theta t p x)‖ ≤ K * ‖z₁ - z₂‖) :
    ContDiff ℝ 1
      (fun y : EuclideanSpace ℝ (Fin N) ↦
        ODE.nonautFlow (fun t w ↦ f t w (theta t p x)) p q p y s) := by
  let F : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun t w ↦ f t w (theta t p x)
  have hmap : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ (q'.1, q'.2, theta q'.1 p x))
      (Icc p q ×ˢ univ) :=
    continuousOn_fst.prodMk
      (continuousOn_snd.prodMk (htheta_cont.comp continuousOn_fst fun q' hq' ↦ hq'.1))
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc p q ×ˢ univ) :=
    hf_cont.comp hmap fun q' hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩
  have hF_fderiv : ContinuousOn (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (F q'.1) q'.2)
      (Icc p q ×ˢ univ) :=
    hf_fderiv.comp hmap fun q' hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩
  simpa using ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ⟨le_rfl, hpq⟩ hs
    (by simpa using hf_c1) (iteratedFDeriv_le_one_continuousOn hF_cont hF_fderiv) hf_lip

/-- **Diagonal `C^1` Smoothness in `x` for Control-Parameterized `ODE.nonautFlow`**: when `f` is
`C^1` in `(z, u)` with continuous `(t, z, u)`-derivative, `theta t p ·` is `C^1` in `x` with
continuous `(t, x)`-derivative, and the augmented vector field
`(z, ξ) ↦ (f t z (theta t p ξ), 0)` is globally `K`-Lipschitz on `Icc p q`, the diagonal map
`x ↦ ODE.nonautFlow (fun t w ↦ f t w (theta t p x)) p q p x s` is `ContDiff ℝ 1` for every
`s ∈ Icc p q`. -/
theorem contDiff_nonautFlow_diag {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p q s K : ℝ} (hpq : p ≤ q) (hs : s ∈ Icc p q)
    (hf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 q'.2.1 q'.2.2)
      (Icc p q ×ˢ univ ×ˢ univ))
    (hf_c1 : ∀ t ∈ Icc p q,
      ContDiff ℝ 1 (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f t zu.1 zu.2))
    (hf_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fun zu : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
          f q'.1 zu.1 zu.2) q'.2)
      (Icc p q ×ˢ univ ×ˢ univ))
    (htheta_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ theta q'.1 p q'.2) (Icc p q ×ˢ univ))
    (htheta_c1 : ∀ t ∈ Icc p q, ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin N) ↦ theta t p y))
    (htheta_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ theta q'.1 p y) q'.2)
      (Icc p q ×ˢ univ))
    (hf_lip : ∀ t ∈ Icc p q,
      ∀ p₁ p₂ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N),
        ‖f t p₁.1 (theta t p p₁.2) - f t p₂.1 (theta t p p₂.2)‖ ≤ K * ‖p₁ - p₂‖) :
    ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin N) ↦
        ODE.nonautFlow (fun t w ↦ f t w (theta t p x)) p q p x s) := by
  let E := EuclideanSpace ℝ (Fin N)
  let U := EuclideanSpace ℝ (Fin M)
  let F_aug : ℝ → E × E → E × E := fun t p' ↦ (f t p'.1 (theta t p p'.2), 0)
  have hF_aug_cont : ContinuousOn (Function.uncurry F_aug) (Icc p q ×ˢ univ) := by
    have hmap : ContinuousOn (fun q' : ℝ × (E × E) ↦ (q'.1, q'.2.1, theta q'.1 p q'.2.2))
        (Icc p q ×ˢ univ) :=
      continuousOn_fst.prodMk
        (continuousOn_snd.fst.prodMk
          (htheta_cont.comp (continuousOn_fst.prodMk continuousOn_snd.snd)
            fun q' hq' ↦ ⟨hq'.1, mem_univ _⟩))
    exact (hf_cont.comp hmap fun q' hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩).prodMk
      continuousOn_const
  have hF_aug_c1 : ∀ t ∈ Icc p q, ContDiff ℝ 1 (F_aug t) := by
    intro t ht
    exact ((hf_c1 t ht).comp (contDiff_fst.prodMk ((htheta_c1 t ht).comp contDiff_snd))).prodMk
      contDiff_const
  have hF_aug_fderiv :
      ContinuousOn (fun q' : ℝ × (E × E) ↦ fderiv ℝ (F_aug q'.1) q'.2) (Icc p q ×ˢ univ) := by
    have h_eq : EqOn (fun q' : ℝ × (E × E) ↦ fderiv ℝ (F_aug q'.1) q'.2)
        (fun q' : ℝ × (E × E) ↦
          (ContinuousLinearMap.inl ℝ E E).comp
            ((fderiv ℝ (fun zu : E × U ↦ f q'.1 zu.1 zu.2)
              (q'.2.1, theta q'.1 p q'.2.2)).comp
              ((ContinuousLinearMap.inl ℝ E U).comp (ContinuousLinearMap.fst ℝ E E) +
                (ContinuousLinearMap.inr ℝ E U).comp
                  ((fderiv ℝ (fun y : E ↦ theta q'.1 p y) q'.2.2).comp
                    (ContinuousLinearMap.snd ℝ E E)))))
        (Icc p q ×ˢ univ) := by
      intro q' hq'
      have hf_at : DifferentiableAt ℝ (fun zu : E × U ↦ f q'.1 zu.1 zu.2)
          (q'.2.1, theta q'.1 p q'.2.2) :=
        (hf_c1 q'.1 hq'.1).differentiable (by simp) _
      have hth_at : DifferentiableAt ℝ (fun y : E ↦ theta q'.1 p y) q'.2.2 :=
        (htheta_c1 q'.1 hq'.1).differentiable (by simp) _
      have hinner : HasFDerivAt (fun p' : E × E ↦ (p'.1, theta q'.1 p p'.2))
          ((ContinuousLinearMap.fst ℝ E E).prod
            ((fderiv ℝ (fun y : E ↦ theta q'.1 p y) q'.2.2).comp
              (ContinuousLinearMap.snd ℝ E E))) q'.2 :=
        (hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ E E) q'.2).prodMk
          (hth_at.hasFDerivAt.comp q'.2
            (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ E E) q'.2))
      have hcomp1 := hf_at.hasFDerivAt.comp q'.2 hinner
      have hfin := hcomp1.prodMk (hasFDerivAt_const (0 : E) q'.2)
      have hfn :
          (fun x ↦ (((fun zu : E × U ↦ f q'.1 zu.1 zu.2) ∘
            fun p' : E × E ↦ (p'.1, theta q'.1 p p'.2)) x, (0 : E))) = F_aug q'.1 := rfl
      rw [hfn] at hfin
      dsimp only
      rw [hfin.fderiv]
      apply ContinuousLinearMap.ext
      rintro ⟨v₁, v₂⟩
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, add_apply, zero_apply,
        Function.comp_apply, Prod.mk_add_mk, add_zero, zero_add]
    refine ContinuousOn.congr ?_ h_eq
    have hmap_f : ContinuousOn
        (fun q' : ℝ × (E × E) ↦ (q'.1, q'.2.1, theta q'.1 p q'.2.2))
        (Icc p q ×ˢ univ) :=
      continuousOn_fst.prodMk
        (continuousOn_snd.fst.prodMk
          (htheta_cont.comp (continuousOn_fst.prodMk continuousOn_snd.snd)
            fun q' hq' ↦ ⟨hq'.1, mem_univ _⟩))
    have hmap_th : ContinuousOn
        (fun q' : ℝ × (E × E) ↦ (q'.1, q'.2.2)) (Icc p q ×ˢ univ) :=
      continuousOn_fst.prodMk continuousOn_snd.snd
    have hA : ContinuousOn
        (fun q' : ℝ × (E × E) ↦
          fderiv ℝ (fun zu : E × U ↦ f q'.1 zu.1 zu.2) (q'.2.1, theta q'.1 p q'.2.2))
        (Icc p q ×ˢ univ) :=
      hf_fderiv.comp hmap_f fun q' hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩
    have hB : ContinuousOn
        (fun q' : ℝ × (E × E) ↦ fderiv ℝ (fun y : E ↦ theta q'.1 p y) q'.2.2)
        (Icc p q ×ˢ univ) :=
      htheta_fderiv.comp hmap_th fun q' hq' ↦ ⟨hq'.1, mem_univ _⟩
    have hcompL : Continuous (fun L : (E × E →L[ℝ] E) ↦ (ContinuousLinearMap.inl ℝ E E).comp L) :=
      (ContinuousLinearMap.compL ℝ (E × E) E (E × E) (ContinuousLinearMap.inl ℝ E E)).continuous
    have hcompInr :
        Continuous (fun L : (E × E →L[ℝ] U) ↦ (ContinuousLinearMap.inr ℝ E U).comp L) :=
      (ContinuousLinearMap.compL ℝ (E × E) U (E × U) (ContinuousLinearMap.inr ℝ E U)).continuous
    have hcompR : Continuous (fun L : (E →L[ℝ] U) ↦ L.comp (ContinuousLinearMap.snd ℝ E E)) :=
      ((ContinuousLinearMap.compL ℝ (E × E) E U).flip
        (ContinuousLinearMap.snd ℝ E E)).continuous
    have hcompB : Continuous
        (fun pAB : (E × U →L[ℝ] E) × (E × E →L[ℝ] E × U) ↦ pAB.1.comp pAB.2) :=
      (ContinuousLinearMap.compL ℝ (E × E) (E × U) E).continuous₂
    refine hcompL.comp_continuousOn (hcompB.comp_continuousOn (hA.prodMk ?_))
    exact continuousOn_const.add (hcompInr.comp_continuousOn (hcompR.comp_continuousOn hB))
  have hF_aug_lip : ∀ t ∈ Icc p q, ∀ p₁ p₂ : E × E,
      ‖F_aug t p₁ - F_aug t p₂‖ ≤ max K 0 * ‖p₁ - p₂‖ := by
    intro t ht p₁ p₂
    have h1 : ‖f t p₁.1 (theta t p p₁.2) - f t p₂.1 (theta t p p₂.2)‖ ≤
        max K 0 * ‖p₁ - p₂‖ :=
      (hf_lip t ht p₁ p₂).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
    have h2 : ‖(0 : E) - 0‖ ≤ max K 0 * ‖p₁ - p₂‖ := by
      rw [sub_self, norm_zero]
      exact mul_nonneg (le_max_right K 0) (norm_nonneg _)
    simpa [F_aug, Prod.norm_def] using max_le h1 h2
  have haug_smooth : ContDiff ℝ 1 (fun p' : E × E ↦ ODE.nonautFlow F_aug p q p p' s) := by
    simpa using ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) ⟨le_rfl, hpq⟩ hs
      (by simpa using hF_aug_c1) (iteratedFDeriv_le_one_continuousOn hF_aug_cont hF_aug_fderiv)
      hF_aug_lip
  have hdiag_smooth : ContDiff ℝ 1 (fun x : E ↦ (ODE.nonautFlow F_aug p q p (x, x) s).1) :=
    contDiff_fst.comp (haug_smooth.comp (contDiff_id.prodMk contDiff_id))
  refine contDiffOn_univ.mp (hdiag_smooth.contDiffOn.congr fun x _ ↦ ?_)
  let F_x : ℝ → E → E := fun t w ↦ f t w (theta t p x)
  have hFx_cont : ContinuousOn (Function.uncurry F_x) (Icc p q ×ˢ univ) := by
    have hmap : ContinuousOn (fun q' : ℝ × E ↦ (q'.1, q'.2, theta q'.1 p x)) (Icc p q ×ˢ univ) :=
      continuousOn_fst.prodMk (continuousOn_snd.prodMk
        (htheta_cont.comp (continuousOn_fst.prodMk continuousOn_const)
          fun q' hq' ↦ ⟨hq'.1, mem_univ _⟩))
    exact hf_cont.comp hmap fun q' hq' ↦ ⟨hq'.1, mem_univ _, mem_univ _⟩
  have hFx_lip : ∀ t ∈ Icc p q, ∀ z₁ z₂ : E, ‖F_x t z₁ - F_x t z₂‖ ≤ K * ‖z₁ - z₂‖ := by
    intro t ht z₁ z₂
    have h1 := hf_lip t ht (z₁, x) (z₂, x)
    have hnorm : ‖((z₁, x) : E × E) - (z₂, x)‖ = ‖z₁ - z₂‖ := by
      simp [Prod.norm_def]
    simpa [F_x, hnorm] using h1
  let γ : ℝ → E × E := fun τ ↦ (ODE.nonautFlow F_x p q p x τ, x)
  have hγ_eq := ODE.eq_nonautFlow_of_hasDerivWithinAt (F := F_aug) ⟨le_rfl, hpq⟩ hF_aug_cont
    hF_aug_lip (x₀ := (x, x)) (γ := γ)
    ((ODE.continuousOn_nonautFlow ⟨le_rfl, hpq⟩ hFx_cont hFx_lip x).prodMk continuousOn_const)
    (by simp [γ, ODE.nonautFlow_init F_x ⟨le_rfl, hpq⟩ x])
    (fun τ hτ ↦
      (ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, hpq⟩ hFx_cont hFx_lip x hτ).prodMk
        (hasDerivWithinAt_const τ (Icc p q) x))
  exact congrArg Prod.fst (hγ_eq hs)

/-- **Joint Initial-Time and Initial-State Derivative of `ODE.nonautFlow`**: on any Banach space
`E`, for `p, t ∈ Icc p₀ q`, `(r, y) ↦ ODE.nonautFlow F p₀ q r y t` has `HasFDerivWithinAt` on
`Icc p₀ q ×ˢ univ` at `(p, x)` with linear map
`(dr, dy) ↦ fderiv ℝ (fun y' ↦ ODE.nonautFlow F p₀ q p y' t) x (dy - dr • F p x)`. -/
theorem hasFDerivWithinAt_nonautFlow_prod {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E} {p₀ q K p t : ℝ} (x : E)
    (hp : p ∈ Icc p₀ q) (ht : t ∈ Icc p₀ q)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc p₀ q ×ˢ univ))
    (hF_c1 : ∀ τ ∈ Icc p₀ q, ContDiff ℝ 1 (F τ))
    (hF_fderiv : ContinuousOn (fun q' : ℝ × E ↦ fderiv ℝ (F q'.1) q'.2) (Icc p₀ q ×ˢ univ))
    (hF_bound : ∀ τ ∈ Icc p₀ q, ∀ y, ‖fderiv ℝ (F τ) y‖ ≤ K) :
    HasFDerivWithinAt
      (fun q' : ℝ × E ↦ ODE.nonautFlow F p₀ q q'.1 q'.2 t)
      ((fderiv ℝ (fun y' : E ↦ ODE.nonautFlow F p₀ q p y' t) x).comp
        (ContinuousLinearMap.snd ℝ ℝ E -
          (ContinuousLinearMap.fst ℝ ℝ E).smulRight (F p x)))
      (Icc p₀ q ×ˢ univ) (p, x) := by
  have hF_lip := lipschitzOn_of_norm_fderiv_le hF_c1 hF_bound
  have hinit := hasFDerivWithinAt_nonautFlow_init x hp hF_cont hF_lip
  have hg_c1 : ContDiff ℝ 1 (fun y' : E ↦ ODE.nonautFlow F p₀ q p y' t) := by
    simpa using ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) hp ht
      (by simpa using hF_c1) (iteratedFDeriv_le_one_continuousOn hF_cont hF_fderiv) hF_lip
  have hg_at : HasFDerivAt (fun y' : E ↦ ODE.nonautFlow F p₀ q p y' t)
      (fderiv ℝ (fun y' : E ↦ ODE.nonautFlow F p₀ q p y' t) x) (ODE.nonautFlow F p₀ q p x p) := by
    rw [ODE.nonautFlow_init F hp x]
    exact (hg_c1.differentiable (by simp) x).hasFDerivAt
  refine (hg_at.comp_hasFDerivWithinAt (p, x) hinit).congr ?_ ?_
  · rintro ⟨r, y⟩ ⟨hr, _⟩
    exact (ODE.nonautFlow_comp hr hp ht hF_cont hF_lip y).symm
  · exact (ODE.nonautFlow_comp hp hp ht hF_cont hF_lip x).symm

/-- **Joint Interior Differentiability of `ODE.nonautFlow`**: for interior `p ∈ Ioo p₀ q` and
`t ∈ Icc p₀ q`, `(r, y) ↦ ODE.nonautFlow F p₀ q r y t` is `DifferentiableAt ℝ` at `(p, x)`. -/
theorem differentiableAt_nonautFlow_prod {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E} {p₀ q K p t : ℝ} (x : E)
    (hp : p ∈ Ioo p₀ q) (ht : t ∈ Icc p₀ q)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc p₀ q ×ˢ univ))
    (hF_c1 : ∀ τ ∈ Icc p₀ q, ContDiff ℝ 1 (F τ))
    (hF_fderiv : ContinuousOn (fun q' : ℝ × E ↦ fderiv ℝ (F q'.1) q'.2) (Icc p₀ q ×ˢ univ))
    (hF_bound : ∀ τ ∈ Icc p₀ q, ∀ y, ‖fderiv ℝ (F τ) y‖ ≤ K) :
    DifferentiableAt ℝ (fun q' : ℝ × E ↦ ODE.nonautFlow F p₀ q q'.1 q'.2 t) (p, x) := by
  have hnhds : Icc p₀ q ×ˢ univ ∈ 𝓝 (p, x) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds hp.1 hp.2) Filter.univ_mem
  exact ((hasFDerivWithinAt_nonautFlow_prod x (Ioo_subset_Icc_self hp) ht
    hF_cont hF_c1 hF_fderiv hF_bound).hasFDerivAt hnhds).differentiableAt

/-- **Interior Initial-Time Derivative of `ODE.nonautFlow`**: for `p ∈ Ioo p₀ q` and
`t ∈ Icc p₀ q`, `r ↦ ODE.nonautFlow F p₀ q r x t` has bilateral derivative
`-fderiv ℝ (fun y ↦ ODE.nonautFlow F p₀ q p y t) x (F p x)` at `p`, deduced via
`ODE.hasDerivWithinAt_nonautFlow_initTime`. -/
theorem hasDerivAt_nonautFlow_initTime {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E} {p₀ q K p t : ℝ} (x : E)
    (hp : p ∈ Ioo p₀ q) (ht : t ∈ Icc p₀ q)
    (hF_cont : ContinuousOn (Function.uncurry F) (Icc p₀ q ×ˢ univ))
    (hF_c1 : ∀ τ ∈ Icc p₀ q, ContDiff ℝ 1 (F τ))
    (hF_fderiv : ContinuousOn (fun q' : ℝ × E ↦ fderiv ℝ (F q'.1) q'.2) (Icc p₀ q ×ˢ univ))
    (hF_bound : ∀ τ ∈ Icc p₀ q, ∀ y, ‖fderiv ℝ (F τ) y‖ ≤ K) :
    HasDerivAt (fun r : ℝ ↦ ODE.nonautFlow F p₀ q r x t)
      (-fderiv ℝ (fun y : E ↦ ODE.nonautFlow F p₀ q p y t) x (F p x)) p := by
  have hp_mem : p ∈ Icc p₀ q := Ioo_subset_Icc_self hp
  have hF_lip := lipschitzOn_of_norm_fderiv_le hF_c1 hF_bound
  have hg_c1 : ContDiff ℝ 1 (fun y : E ↦ ODE.nonautFlow F p₀ q p y t) := by
    simpa using ODE.contDiff_nonautFlow (n := (0 : ℕ∞)) hp_mem ht
      (by simpa using hF_c1) (iteratedFDeriv_le_one_continuousOn hF_cont hF_fderiv) hF_lip
  have hwithin := ODE.hasDerivWithinAt_nonautFlow_initTime hp_mem ht hF_cont hF_lip
    (hg_c1.differentiable (by simp) x)
  rw [map_neg] at hwithin
  exact hwithin.hasDerivAt (Icc_mem_nhds hp.1 hp.2)

/-- **Flow Consistency for Control-Independent Dynamics**: when `theta t p x = u t` depends only
on `t`, is continuous on `[p₀, q]`, and `f t · (u t)` is globally `K`-Lipschitz on `[p₀, q]`,
the canonical `ODE.nonautFlow` state family satisfies `IsFlowConsistent` on `[p₀, q]`. -/
theorem isFlowConsistent_of_control_indep {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin M)} {p₀ q K : ℝ}
    (hf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 q'.2.1 q'.2.2)
      (Icc p₀ q ×ˢ univ ×ˢ univ))
    (hu_cont : ContinuousOn u (Icc p₀ q))
    (hf_lip : ∀ t ∈ Icc p₀ q, ∀ z₁ z₂,
      ‖f t z₁ (u t) - f t z₂ (u t)‖ ≤ K * ‖z₁ - z₂‖) :
    IsFlowConsistent
      (fun t r y ↦ ODE.nonautFlow (fun s w ↦ f s w (u s)) p₀ q r y t)
      (fun t _ _ ↦ u t) p₀ q := by
  let F : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun s w ↦ f s w (u s)
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc p₀ q ×ˢ univ) :=
    continuousOn_uncurry_of_control hf_cont hu_cont
  rw [isFlowConsistent_iff]
  intro p r hp hpr hrq x t hrt htq
  refine ⟨?_, rfl⟩
  exact ODE.nonautFlow_comp ⟨hp, hpr.trans hrq⟩ ⟨hp.trans hpr, hrq⟩
    ⟨(hp.trans hpr).trans hrt, htq⟩ hF_cont hf_lip x

/-- **State Trajectory Property for Control-Independent Dynamics**: for `p₀ ≤ p ≤ q`, the
canonical `ODE.nonautFlow` state family with control `theta t r y = u t` satisfies
`IsStateTrajectory` on `[p, q]`. -/
theorem isStateTrajectory_of_control_indep {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin M)} {p₀ p q K : ℝ}
    (x : EuclideanSpace ℝ (Fin N))
    (hp₀ : p₀ ≤ p) (hpq : p ≤ q)
    (hf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 q'.2.1 q'.2.2)
      (Icc p₀ q ×ˢ univ ×ˢ univ))
    (hu_cont : ContinuousOn u (Icc p₀ q))
    (hf_lip : ∀ t ∈ Icc p₀ q, ∀ z₁ z₂,
      ‖f t z₁ (u t) - f t z₂ (u t)‖ ≤ K * ‖z₁ - z₂‖) :
    IsStateTrajectory f
      (fun t r y ↦ ODE.nonautFlow (fun s w ↦ f s w (u s)) p₀ q r y t)
      (fun t _ _ ↦ u t) p q x := by
  let F : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun s w ↦ f s w (u s)
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc p₀ q ×ˢ univ) :=
    continuousOn_uncurry_of_control hf_cont hu_cont
  have hp_mem : p ∈ Icc p₀ q := ⟨hp₀, hpq⟩
  rw [isStateTrajectory_iff]
  refine ⟨ODE.nonautFlow_init F hp_mem x, fun t ht ↦ ?_⟩
  exact (ODE.hasDerivWithinAt_nonautFlow hp_mem hF_cont hf_lip x
    (Icc_subset_Icc hp₀ le_rfl ht)).mono (Icc_subset_Icc hp₀ le_rfl)

/-- **Forward Invariant Imbedding Theorem for Control-Independent `ODE.nonautFlow`**: when
`theta t p x = u t` is independent of `(p, x)`, continuous on `[p₀, q]`, and `f` is `C^1` in
state with continuous `(t, z)`-derivative and uniform bound
`‖fderiv ℝ (fun z' ↦ f t z' (u t)) z‖ ≤ K`, the canonical `ODE.nonautFlow` state family
satisfies the full `HasDerivAt` forward invariant imbedding PDE for all `p ∈ Ioo p₀ q` and
`t ∈ Icc p q`. -/
theorem thm_forward_of_control_indep {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin M)} {p₀ p q t K : ℝ}
    (x : EuclideanSpace ℝ (Fin N))
    (hp : p ∈ Ioo p₀ q) (ht : t ∈ Icc p q)
    (hf_cont : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) ↦
        f q'.1 q'.2.1 q'.2.2)
      (Icc p₀ q ×ˢ univ ×ˢ univ))
    (hu_cont : ContinuousOn u (Icc p₀ q))
    (hf_c1 : ∀ τ ∈ Icc p₀ q, ContDiff ℝ 1 (fun z ↦ f τ z (u τ)))
    (hf_fderiv : ContinuousOn
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (fun z ↦ f q'.1 z (u q'.1)) q'.2)
      (Icc p₀ q ×ˢ univ))
    (hf_bound : ∀ τ ∈ Icc p₀ q, ∀ z,
      ‖fderiv ℝ (fun z' ↦ f τ z' (u τ)) z‖ ≤ K) :
    HasDerivAt
      (fun r ↦ ODE.nonautFlow (fun s w ↦ f s w (u s)) p₀ q r x t)
      (-Matrix.toEuclideanLin
        (jacobian
          (fun y ↦ ODE.nonautFlow (fun s w ↦ f s w (u s)) p₀ q p y t) x)
        (inimDrift f (fun s _ _ ↦ u s) p x))
      p := by
  have hF_cont : ContinuousOn (Function.uncurry fun s w ↦ f s w (u s)) (Icc p₀ q ×ˢ univ) :=
    continuousOn_uncurry_of_control hf_cont hu_cont
  have hF_lip := lipschitzOn_of_norm_fderiv_le hf_c1 hf_bound
  have hp_mem : p ∈ Icc p₀ q := Ioo_subset_Icc_self hp
  have ht_mem : t ∈ Icc p₀ q := ⟨hp_mem.1.trans ht.1, ht.2⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hpt
  · rw [toEuclideanLin_jacobian_apply, inimDrift_apply]
    exact hasDerivAt_nonautFlow_initTime x hp ht_mem hF_cont hf_c1 hf_fderiv hf_bound
  · have hcons := isFlowConsistent_of_control_indep hf_cont hu_cont hF_lip
    have hz := isStateTrajectory_of_control_indep x hp.1.le (hpt.le.trans ht.2)
      hf_cont hu_cont hF_lip
    have hdiff := differentiableAt_nonautFlow_prod x hp ht_mem hF_cont hf_c1 hf_fderiv hf_bound
    exact thm_forward_interior_matrix hp.1.le hpt ht.2 hcons hz hdiff

/-- **Forward Invariant Imbedding PDE under Unique Bolza Minimizers**: for a causal semigroup
trajectory operator `traj` and splice-closed admissible control class `Admissible`, if `uOpt r y`
uniquely minimizes the Bolza loss over `[r, q]` for all `(r, y)`, the resulting optimal state
field satisfies `IsStateTrajectory f ... p q x`, and `(r, y) ↦ traj r y (uOpt r y) t` is jointly
differentiable at `(p, x)`, then it satisfies the forward invariant imbedding PDE at `p`. -/
theorem thm_forward_of_unique_optimal {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {traj : ℝ → EuclideanSpace ℝ (Fin N) → (ℝ → EuclideanSpace ℝ (Fin M)) →
      ℝ → EuclideanSpace ℝ (Fin N)}
    {Admissible : (ℝ → EuclideanSpace ℝ (Fin M)) → Prop}
    {uOpt : ℝ → EuclideanSpace ℝ (Fin N) → (ℝ → EuclideanSpace ℝ (Fin M))}
    {p₀ p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    (h_causal : ∀ a b y u v, a ≤ b → (∀ s ∈ Ico a b, u s = v s) →
      ∀ s ∈ Icc a b, traj a y u s = traj a y v s)
    (h_semigroup : ∀ p₁ r q' y u, p₁ ≤ r → r ≤ q' →
      ∀ s ∈ Icc r q', traj p₁ y u s = traj r (traj p₁ y u r) u s)
    (h_splice : ∀ u₁ u₂ r, Admissible u₁ → Admissible u₂ →
      Admissible (fun s ↦ if s < r then u₁ s else u₂ s))
    (h_int : ∀ r ∈ Icc p₀ q, ∀ y u, Admissible u →
      IntervalIntegrable (fun s ↦ R s (traj r y u s) (u s)) volume r q)
    (h_adm : ∀ r ∈ Icc p₀ q, ∀ y, Admissible (uOpt r y))
    (h_min : ∀ r ∈ Icc p₀ q, ∀ y u, Admissible u →
      (∫ s in r..q, R s (traj r y (uOpt r y) s) (uOpt r y s)) + T (traj r y (uOpt r y) q) ≤
        (∫ s in r..q, R s (traj r y u s) (u s)) + T (traj r y u q))
    (h_uniq : ∀ r ∈ Icc p₀ q, ∀ y u, Admissible u →
      (∫ s in r..q, R s (traj r y u s) (u s)) + T (traj r y u q) =
        (∫ s in r..q, R s (traj r y (uOpt r y) s) (uOpt r y s)) + T (traj r y (uOpt r y) q) →
      ∀ s ∈ Icc r q, u s = uOpt r y s)
    (hz : IsStateTrajectory f
      (fun s r y ↦ traj r y (uOpt r y) s) (fun s r y ↦ uOpt r y s) p q x)
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ traj q'.1 q'.2 (uOpt q'.1 q'.2) t)
      (p, x)) :
    HasDerivAt (fun r ↦ traj r x (uOpt r x) t)
      (-Matrix.toEuclideanLin
        (jacobian (fun y ↦ traj p y (uOpt p y) t) x)
        (inimDrift f (fun s r y ↦ uOpt r y s) p x))
      p := by
  have hcons := bellman_optimality_of_unique_minimizer
    h_causal h_semigroup h_splice h_int h_adm h_min h_uniq
  exact thm_forward_interior_matrix hp₀ hpt htq hcons hz hdiff

/-- **Control Invariant Imbedding PDE under Unique Bolza Minimizers**: under the Bellman
optimality hypotheses of `thm_forward_of_unique_optimal`, if `(r, y) ↦ uOpt r y t` is jointly
differentiable at `(p, x)`, then `r ↦ uOpt r x t` satisfies the control invariant imbedding
PDE at `p`. -/
theorem control_invariant_imbedding_of_unique_optimal {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {R : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {T : EuclideanSpace ℝ (Fin N) → ℝ}
    {traj : ℝ → EuclideanSpace ℝ (Fin N) → (ℝ → EuclideanSpace ℝ (Fin M)) →
      ℝ → EuclideanSpace ℝ (Fin N)}
    {Admissible : (ℝ → EuclideanSpace ℝ (Fin M)) → Prop}
    {uOpt : ℝ → EuclideanSpace ℝ (Fin N) → (ℝ → EuclideanSpace ℝ (Fin M))}
    {p₀ p q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hp₀ : p₀ ≤ p) (hpt : p < t) (htq : t ≤ q)
    (h_causal : ∀ a b y u v, a ≤ b → (∀ s ∈ Ico a b, u s = v s) →
      ∀ s ∈ Icc a b, traj a y u s = traj a y v s)
    (h_semigroup : ∀ p₁ r q' y u, p₁ ≤ r → r ≤ q' →
      ∀ s ∈ Icc r q', traj p₁ y u s = traj r (traj p₁ y u r) u s)
    (h_splice : ∀ u₁ u₂ r, Admissible u₁ → Admissible u₂ →
      Admissible (fun s ↦ if s < r then u₁ s else u₂ s))
    (h_int : ∀ r ∈ Icc p₀ q, ∀ y u, Admissible u →
      IntervalIntegrable (fun s ↦ R s (traj r y u s) (u s)) volume r q)
    (h_adm : ∀ r ∈ Icc p₀ q, ∀ y, Admissible (uOpt r y))
    (h_min : ∀ r ∈ Icc p₀ q, ∀ y u, Admissible u →
      (∫ s in r..q, R s (traj r y (uOpt r y) s) (uOpt r y s)) + T (traj r y (uOpt r y) q) ≤
        (∫ s in r..q, R s (traj r y u s) (u s)) + T (traj r y u q))
    (h_uniq : ∀ r ∈ Icc p₀ q, ∀ y u, Admissible u →
      (∫ s in r..q, R s (traj r y u s) (u s)) + T (traj r y u q) =
        (∫ s in r..q, R s (traj r y (uOpt r y) s) (uOpt r y s)) + T (traj r y (uOpt r y) q) →
      ∀ s ∈ Icc r q, u s = uOpt r y s)
    (hz : IsStateTrajectory f
      (fun s r y ↦ traj r y (uOpt r y) s) (fun s r y ↦ uOpt r y s) p q x)
    (hdiff : DifferentiableAt ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ uOpt q'.1 q'.2 t)
      (p, x)) :
    HasDerivAt (fun r ↦ uOpt r x t)
      (-Matrix.toEuclideanLin
        (jacobian (fun y ↦ uOpt p y t) x)
        (inimDrift f (fun s r y ↦ uOpt r y s) p x))
      p := by
  have hcons := bellman_optimality_of_unique_minimizer
    h_causal h_semigroup h_splice h_int h_adm h_min h_uniq
  exact control_invariant_imbedding_interior_matrix hp₀ hpt htq hcons hz hdiff

end ConstructiveFlows

/-! ### Imbedding Composition and Integral Rules -/

section ImbeddingRules

/-- **Imbedding Composition Rule** for state trajectories: for `p₀ ≤ p₂ ≤ p₁ ≤ t ≤ q`, flow
consistency gives `z t p₂ x = z t p₁ (z p₁ p₂ x)`. -/
theorem imbedding_composition_rule {N M : ℕ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p₂ p₁ t q : ℝ} (x : EuclideanSpace ℝ (Fin N))
    (hp₀ : p₀ ≤ p₂) (hp₂₁ : p₂ ≤ p₁) (hp₁t : p₁ ≤ t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q) :
    z t p₂ x = z t p₁ (z p₁ p₂ x) :=
  (hcons.state_comp hp₀ hp₂₁ (hp₁t.trans htq) x hp₁t htq).symm

/-- **Imbedding Composition Rule** for parameter controls: for `p₀ ≤ p₂ ≤ p₁ ≤ t ≤ q`, flow
consistency gives `theta t p₂ x = theta t p₁ (z p₁ p₂ x)`. -/
theorem imbedding_control_composition_rule {N M : ℕ}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p₂ p₁ t q : ℝ} (x : EuclideanSpace ℝ (Fin N))
    (hp₀ : p₀ ≤ p₂) (hp₂₁ : p₂ ≤ p₁) (hp₁t : p₁ ≤ t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q) :
    theta t p₂ x = theta t p₁ (z p₁ p₂ x) :=
  (hcons.control_comp hp₀ hp₂₁ (hp₁t.trans htq) x hp₁t htq).symm

/-- **Imbedding Integral Rule**: for `p₀ ≤ p₂ ≤ p₁ < t ≤ q`, under flow consistency on `[p₀, q]`,
state trajectory dynamics on `[r, q]` for every `r ∈ Icc p₂ p₁`, joint differentiability of
`z t · ·` on `Icc p₂ p₁ ×ˢ univ`, and continuity of the imbedding integrand on `Icc p₂ p₁`,
`z t p₂ x = z t p₁ x -
∫ p in p₁..p₂, Matrix.toEuclideanLin (jacobian (fun y ↦ z t p y) x) (inimDrift f theta p x)`. -/
theorem imbedding_integral_rule {N M : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)}
    {z : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {theta : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {p₀ p₂ p₁ t q : ℝ} (x : EuclideanSpace ℝ (Fin N))
    (hp₀ : p₀ ≤ p₂) (hp₂₁ : p₂ ≤ p₁) (hp₁t : p₁ < t) (htq : t ≤ q)
    (hcons : IsFlowConsistent z theta p₀ q)
    (hz : ∀ r ∈ Icc p₂ p₁, IsStateTrajectory f z theta r q x)
    (hdiff : DifferentiableOn ℝ
      (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z t q'.1 q'.2)
      (Icc p₂ p₁ ×ˢ univ))
    (hint : ContinuousOn
      (fun r ↦ Matrix.toEuclideanLin (jacobian (fun y ↦ z t r y) x) (inimDrift f theta r x))
      (Icc p₂ p₁)) :
    z t p₂ x = z t p₁ x -
      ∫ p in p₁..p₂,
        Matrix.toEuclideanLin (jacobian (fun y ↦ z t p y) x) (inimDrift f theta p x) := by
  have hcont : ContinuousOn (fun r ↦ z t r x) (Icc p₂ p₁) :=
    hdiff.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun r hr ↦ ⟨hr, mem_univ x⟩
  have hderiv : ∀ r ∈ Ioo p₂ p₁,
      HasDerivAt (fun s ↦ z t s x)
        (-Matrix.toEuclideanLin (jacobian (fun y ↦ z t r y) x) (inimDrift f theta r x)) r := by
    intro r hr
    have hr_icc : r ∈ Icc p₂ p₁ := Ioo_subset_Icc_self hr
    have hnhds : Icc p₂ p₁ ×ˢ univ ∈ 𝓝 (r, x) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Icc_mem_nhds hr.1 hr.2) Filter.univ_mem
    have hdiff_at : DifferentiableAt ℝ
        (fun q' : ℝ × EuclideanSpace ℝ (Fin N) ↦ z t q'.1 q'.2) (r, x) :=
      (hdiff (r, x) ⟨hr_icc, mem_univ x⟩).differentiableAt hnhds
    exact thm_forward_interior_matrix (hp₀.trans hr.1.le) (hr.2.trans hp₁t) htq
      hcons (hz r hr_icc) hdiff_at
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp₂₁ hcont hderiv
    (hint.neg.intervalIntegrable_of_Icc hp₂₁)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm p₁ p₂, neg_neg] at hftc
  rw [hftc, sub_sub_cancel]

end ImbeddingRules

/-! ### Non-Vacuity Benchmark Witness on a Linear-Control Neural ODE -/

section BenchmarkWitness

/-- Concrete benchmark instantiation of `thm_forward_endpoint` and `imbedding_integral_rule`
for the autonomous linear-control system `\dot{z}(t) = z(t) + \theta(t)` on
`EuclideanSpace ℝ (Fin 2)` over `[0, 1]` with constant control `u₀`, verifying joint
satisfiability of all hypotheses with nonzero drift and nontrivial Jacobian. -/
theorem linearControl_forwardImbedding_witness
    (u₀ x : EuclideanSpace ℝ (Fin 2)) :
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) :=
      fun _ z u ↦ z + u
    let z : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t r y ↦ Real.exp (t - r) • y + (Real.exp (t - r) - 1) • u₀
    let theta : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ _ ↦ u₀
    IsFlowConsistent z theta 0 1 ∧
      IsStateTrajectory f z theta (1 / 2) 1 x ∧
      HasDerivAt (fun r ↦ z 1 r x)
        (-Matrix.toEuclideanLin (jacobian (fun y ↦ z 1 (1 / 2) y) x)
          (inimDrift f theta (1 / 2) x))
        (1 / 2) ∧
      z 1 0 x = z 1 (1 / 2) x -
        ∫ p in (1 / 2 : ℝ)..0,
          Matrix.toEuclideanLin (jacobian (fun y ↦ z 1 p y) x) (inimDrift f theta p x) := by
  intro f z theta
  have hcons : IsFlowConsistent z theta 0 1 := by
    rw [isFlowConsistent_iff]
    intro p r _ _ _ y t _ _
    refine ⟨?_, rfl⟩
    dsimp only [z]
    rw [smul_add, smul_smul, ← Real.exp_add, show t - r + (r - p) = t - p by ring]
    rw [smul_smul, mul_sub, mul_one, ← Real.exp_add, show t - r + (r - p) = t - p by ring]
    rw [sub_smul, sub_smul, sub_smul, one_smul]
    abel
  have htraj : ∀ r : ℝ, IsStateTrajectory f z theta r 1 x := by
    intro r
    rw [isStateTrajectory_iff]
    refine ⟨?_, fun t _ ↦ ?_⟩
    · simp [z]
    · have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (s - r)) (Real.exp (t - r)) t := by
        simpa using ((hasDerivAt_id t).sub_const r).exp
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s - r) • x) (Real.exp (t - r) • x) t :=
        hexp_d.smul_const x
      have h2 : HasDerivAt (fun s : ℝ ↦ (Real.exp (s - r) - 1) • u₀)
          (Real.exp (t - r) • u₀) t :=
        (hexp_d.sub_const 1).smul_const u₀
      have hsum := h1.add h2
      have hval : Real.exp (t - r) • x + Real.exp (t - r) • u₀ = f t (z t r x) (theta t r x) := by
        simp only [f, z, theta]
        module
      rw [hval] at hsum
      exact hsum.hasDerivWithinAt
  have hdiff_all : ∀ q' : ℝ × EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (fun q'' : ℝ × EuclideanSpace ℝ (Fin 2) ↦ z 1 q''.1 q''.2) q' := by
    intro q'
    have h1 : DifferentiableAt ℝ
        (fun q'' : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.exp (1 - q''.1) • q''.2) q' :=
      (((differentiableAt_const (1 : ℝ)).sub differentiableAt_fst).exp).smul differentiableAt_snd
    have h2 : DifferentiableAt ℝ
        (fun q'' : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (Real.exp (1 - q''.1) - 1) • u₀) q' :=
      ((((differentiableAt_const (1 : ℝ)).sub differentiableAt_fst).exp).sub_const 1).smul_const u₀
    exact h1.add h2
  have hint : ContinuousOn
      (fun r ↦ Matrix.toEuclideanLin (jacobian (fun y ↦ z 1 r y) x) (inimDrift f theta r x))
      (Icc 0 (1 / 2)) := by
    have h_eq :
        (fun r ↦ Matrix.toEuclideanLin (jacobian (fun y ↦ z 1 r y) x) (inimDrift f theta r x)) =
          fun r ↦ Real.exp (1 - r) • (x + u₀) := by
      ext r i
      rw [toEuclideanLin_jacobian_apply, inimDrift_apply]
      have hfderiv_y : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ z 1 r y)
          (Real.exp (1 - r) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
        ((hasFDerivAt_id x).const_smul (Real.exp (1 - r))).add_const
          ((Real.exp (1 - r) - 1) • u₀)
      rw [hfderiv_y.fderiv]
      simp [f, theta]
    rw [h_eq]
    exact ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).smul
      continuous_const).continuousOn
  exact ⟨hcons, htraj (1 / 2),
    thm_forward_endpoint (by norm_num) (by norm_num) hcons (htraj (1 / 2)) (hdiff_all (1 / 2, x)),
    imbedding_integral_rule x (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcons
      (fun r _ ↦ htraj r) (fun q' _ ↦ (hdiff_all q').differentiableWithinAt) hint⟩

end BenchmarkWitness

end Papers.arxiv_2202_00113

end
