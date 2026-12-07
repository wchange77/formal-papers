module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyank Srivastava, Guido Cavraro, Jorge
   Cortes, "Agent-Supervisor Coordination for Decentralized Event-Triggered Optimization",
   arXiv:2109.05356 (v1), https://arxiv.org/abs/2109.05356, DOI:
   https://doi.org/10.1109/LCSYS.2021.3135510. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Preliminaries: Event-Triggered ISS Control and Continuous Projected Dynamics

This module formalizes the background definitions, stability lemmas, continuous projected
dynamical system theory, and shared convex-analytic and differential-inequality tools used in the
decentralized event-triggered optimization framework:

1. **ISS event-triggered descent**: proves Lyapunov descent along sample-and-hold feedback
   trajectories under an input-to-state stability (ISS) dissipation inequality with class
   $\mathcal{K}_\infty$ gains `ODE.IsClassKInf` (from `PaperLib.Analysis.ODE.ControlBarrier`)
   and an event-triggering error bound (`iss_lyapunov_event_triggered_descent`,
   `iss_lyapunov_strict_descent_at_trigger`).
2. **Continuous projected dynamical systems**: defines `projGradField` via the Hilbert metric
   projection `GameTheory.hilbertProjection`, characterizes its equilibria as variational inequality
   solutions and constrained global minimizers (for convex objectives), and establishes Lipschitz
   and continuity properties.
3. **Invariance, stability, and convergence of continuous projected dynamics**: proves exponential
   convergence to the constraint set and forward invariance (`thm_invariant_part_i`,
   `thm_invariant_part_i_global`), proves the repaired global existence, uniqueness, Lyapunov
   stability, and asymptotic convergence theorem under convexity and existence of a constrained
   minimizer (`thm_invariant_part_ii` and `thm_invariant_part_ii_of_isCompact`), and constructs
   three explicit counterexamples showing that convexity of the objective and existence of a
   minimizer are indispensable.
4. **Shared convex-analytic and dynamical helpers**: provides first-order convexity inequalities,
   compactness and sublevel-neighborhood estimates for convex functions with a unique minimizer,
   local-to-compact Lipschitz extraction, $L^2$-integral dissipation estimates, and backward
   Grönwall interval bounds.

## Main declarations

- `hasDerivAt_comp_gradient`: chain rule for scalar differentiable functions composed with curves.
- `iss_lyapunov_event_triggered_descent`, `iss_lyapunov_strict_descent_at_trigger`:
  ISS Lyapunov descent under sample-and-hold control and event triggering.
- `projGradField`, `projGradField_def`, `projGradField_eq_zero_iff_vi`,
  `projGradField_eq_zero_iff_isMinOn`, `lipschitzOnWith_projGradField`,
  `lipschitzWith_projGradField`, `continuousOn_projGradField`, `continuous_projGradField`:
  continuous projected gradient vector field, equilibrium characterizations, and regularity.
- `inner_gradient_le_sub_of_convexOn`, `inner_gradient_nonneg_of_isMinOn`:
  first-order subgradient and optimality inequalities for differentiable convex functions.
- `thm_invariant_part_i`, `thm_invariant_part_i_global`, `thm_invariant_part_ii_existsUnique`,
  `thm_invariant_part_ii_stable`, `thm_invariant_part_ii_tendsto`, `thm_invariant_part_ii`,
  `thm_invariant_part_ii_of_isCompact`: exponential attraction and forward invariance of the
  feasible set, global well-posedness, Lyapunov stability of minimizers, and asymptotic
  convergence to an optimizer.
- `thm_invariant_counterexample_nonconvex`, `thm_invariant_counterexample_unbounded_linear`,
  `thm_invariant_counterexample_finite_time_blowup`: counterexamples demonstrating necessity of
  objective convexity and minimizer existence (including finite-time blowup with smooth gradient).
- `isCompact_sublevel_of_convex_unique_min`, `exists_sublevel_ball_of_convex_unique_min`:
  compactness and neighborhood properties of sublevel sets for convex functions with a unique
  minimizer.
- `locallyLipschitzOn_of_forall_ball`, `lipschitz_on_compact_of_locally_lipschitz`:
  extraction of uniform Lipschitz constants on compact sets from local Lipschitz bounds.
- `integral_norm_sq_le_of_hasDerivAt_on_Icc`: $L^2$-dissipation integral inequality.
- `abs_sub_le_integral_of_hasDerivAt`, `backward_gronwall_abs_bound`,
  `integral_exp_mul_sub_eq_of_ne_zero`, `integral_exp_mul_sub_eq_of_zero`:
  backward Grönwall estimates and exponential kernel evaluations for inter-event time bounds.

## Source correspondence

Anchored to `main.tex` (`arXiv:2109.05356v1`, Section II,
``):

- Footnote 1 (class $\mathcal{K}_\infty$): `ODE.IsClassKInf`.
- Equations (1)–(4) (``–``, ISS event-triggered
  control): `iss_lyapunov_event_triggered_descent`, `iss_lyapunov_strict_descent_at_trigger`.
- Equations (5)–(6) (``, ``, continuous projected
  dynamical system): `projGradField`, `projGradField_def`, `projGradField_eq_zero_iff_vi`,
  `projGradField_eq_zero_iff_isMinOn`, `lipschitzOnWith_projGradField`,
  `lipschitzWith_projGradField`, `continuousOn_projGradField`, `continuous_projGradField`.
- `` (forward invariance, stability, and convergence): `thm_invariant_part_i`,
  `thm_invariant_part_i_global`, `thm_invariant_part_ii_existsUnique`,
  `thm_invariant_part_ii_stable`, `thm_invariant_part_ii_tendsto`, `thm_invariant_part_ii`,
  `thm_invariant_part_ii_of_isCompact`.
- Counterexamples to unguarded statements of ``:
  `thm_invariant_counterexample_nonconvex`, `thm_invariant_counterexample_unbounded_linear`,
  `thm_invariant_counterexample_finite_time_blowup`.

## Formalization Notes

In `main.tex` (`arXiv:2109.05356v1`), ``(ii)
states that for every $\lambda > 0$, the projected dynamics $\dot{x} = \Pi_\Omega(x - \lambda
\nabla h(x)) - x$ is stable and every trajectory starting in $\Omega$ converges to a global
minimizer of $h$ over $\Omega$, assuming only convexity of $\Omega$ and local Lipschitz continuity
of $\nabla h$ on an open neighborhood of $\Omega$. Even with $C^\infty$ (and hence locally
Lipschitz) $\nabla h$ and closed convex (or compact convex) $\Omega$: without convexity of $h$,
non-optimal stationary points can be stable attractors (`thm_invariant_counterexample_nonconvex`);
without existence of a constrained minimizer, trajectories can diverge linearly to infinity
(`thm_invariant_counterexample_unbounded_linear`); and without both convexity and a minimizer,
trajectories can blow up in finite time (`thm_invariant_counterexample_finite_time_blowup`).
Adding closedness of $\Omega$, convexity of $h$ on $\Omega$, and existence of a minimizer in
$\Omega$ (automatic when $\Omega$ is compact) restores all conclusions (`thm_invariant_part_ii`,
`thm_invariant_part_ii_of_isCompact`).
-/

@[expose] public section

namespace Papers.arxiv_2109_05356

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section ClassKInfAndISS

/-- Chain rule for a scalar function admitting a gradient `g` composed with a curve. -/
theorem hasDerivAt_comp_gradient {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hh : HasGradientAt h g (x t)) (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ h (x s)) (inner ℝ g v) t := by
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hh.hasFDerivAt.comp_hasDerivAt t hx

/-- Event-triggered ISS Lyapunov descent: if a closed-loop system admits an ISS Lyapunov function
`V` with comparison functions `α` and `γ` (`ODE.IsClassKInf`), and the sample-and-hold error
`e = x - x(t_k)` satisfies `γ ‖x t - x t_k‖ ≤ σ * α ‖x t‖` with `σ < 1` on `[t_k, T]`, then the
time derivative of `V ∘ x` exists and is bounded above by `(σ - 1) * α ‖x t‖ ≤ 0` (and is strictly
negative whenever `x t ≠ 0`). -/
theorem iss_lyapunov_event_triggered_descent {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {α γ : ℝ → ℝ} {σ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t_k T : ℝ}
    (hσ : σ < 1) (hα : ODE.IsClassKInf α)
    (hV : ∀ y, HasGradientAt V (gradient V y) y)
    (hiss : ∀ y e, inner ℝ (gradient V y) (f y (k (y + e))) ≤ -α ‖y‖ + γ ‖e‖)
    (hx : ∀ t ∈ Icc t_k T, HasDerivAt x (f (x t) (k (x t_k))) t)
    (htrig : ∀ t ∈ Icc t_k T, γ ‖x t - x t_k‖ ≤ σ * α ‖x t‖) :
    ∀ t ∈ Icc t_k T,
      HasDerivAt (fun s ↦ V (x s)) (inner ℝ (gradient V (x t)) (f (x t) (k (x t_k)))) t ∧
      inner ℝ (gradient V (x t)) (f (x t) (k (x t_k))) ≤ (σ - 1) * α ‖x t‖ ∧
      inner ℝ (gradient V (x t)) (f (x t) (k (x t_k))) ≤ 0 ∧
      (x t ≠ 0 → inner ℝ (gradient V (x t)) (f (x t) (k (x t_k))) < 0) := by
  intro t ht
  have h1 := hiss (x t) (x t_k - x t)
  rw [add_sub_cancel, norm_sub_rev] at h1
  have h2 := htrig t ht
  have hα_nn : 0 ≤ α ‖x t‖ := hα.isClassK.nonneg (norm_nonneg (x t))
  have hle : inner ℝ (gradient V (x t)) (f (x t) (k (x t_k))) ≤ (σ - 1) * α ‖x t‖ := by linarith
  exact ⟨hasDerivAt_comp_gradient (hV (x t)) (hx t ht), hle, by nlinarith, fun hne ↦
    hle.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hσ) (hα.isClassK.pos (norm_pos_iff.mpr hne)))⟩

/-- At a triggering instant `t_k`, the sampling error vanishes (`e = 0`), so the ISS Lyapunov
Lie derivative is strictly negative whenever `x t_k ≠ 0`. -/
theorem iss_lyapunov_strict_descent_at_trigger {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {α γ : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t_k : ℝ}
    (hα : ODE.IsClassKInf α) (hγ : ODE.IsClassKInf γ)
    (hiss : ∀ y e, inner ℝ (gradient V y) (f y (k (y + e))) ≤ -α ‖y‖ + γ ‖e‖)
    (hx_ne : x t_k ≠ 0) :
    inner ℝ (gradient V (x t_k)) (f (x t_k) (k (x t_k))) < 0 := by
  have h1 := hiss (x t_k) 0
  simp only [add_zero, norm_zero, hγ.isClassK.map_zero] at h1
  linarith [hα.isClassK.pos (norm_pos_iff.mpr hx_ne)]

end ClassKInfAndISS

section ProjectedDynamicalSystem

/-- Continuous projected gradient vector field `x ↦ Π_Ω(x - lam • ∇h(x)) - x` associated with a
nonempty closed convex constraint set `Ω`, objective `h`, and step parameter `lam`. -/
noncomputable def projGradField {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv (x - lam • gradient h x) - x

/-- Definitional unfolding of `projGradField`. -/
lemma projGradField_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    projGradField Ω hne hclosed hconv h lam x =
      GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv
        (x - lam • gradient h x) - x :=
  rfl

/-- First-order convexity inequality: if `h` is convex on `Ω` and admits a gradient `g` at
`x ∈ Ω`, then `inner ℝ g (y - x) ≤ h y - h x` for all `y ∈ Ω`. -/
theorem inner_gradient_le_sub_of_convexOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {g x y : EuclideanSpace ℝ (Fin n)}
    (hh_conv : ConvexOn ℝ Ω h) (hh_grad : HasGradientAt h g x)
    (hx : x ∈ Ω) (hy : y ∈ Ω) :
    inner ℝ g (y - x) ≤ h y - h x := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  have hγ : HasDerivAt γ (y - x) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  refine le_of_tendsto (hasDerivAt_comp_gradient (x := γ) (t := 0)
    (by simpa [γ] using hh_grad) hγ).tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hcomb : γ (0 + t) = (1 - t) • x + t • y := by
    simp only [zero_add, γ, sub_smul, one_smul, smul_sub]; abel
  have hconv_t : h ((1 - t) • x + t • y) ≤ (1 - t) * h x + t * h y :=
    hh_conv.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hdiff : h (γ (0 + t)) - h (γ 0) ≤ t * (h y - h x) := by
    rw [hcomb]; simp only [γ, zero_smul, add_zero]; linarith
  rw [smul_eq_mul]
  calc t⁻¹ * (h (γ (0 + t)) - h (γ 0))
      ≤ t⁻¹ * (t * (h y - h x)) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.1.le)
    _ = h y - h x := inv_mul_cancel_left₀ ht.1.ne' _

/-- First-order necessary optimality condition on a convex set: if `x ∈ Ω` minimizes `h` over a
convex set `Ω` and `h` admits a gradient `g` at `x`, then `0 ≤ inner ℝ g (y - x)` for all
`y ∈ Ω`. -/
theorem inner_gradient_nonneg_of_isMinOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ Ω) {h : EuclideanSpace ℝ (Fin n) → ℝ} {g x : EuclideanSpace ℝ (Fin n)}
    (hh_grad : HasGradientAt h g x) (hx : x ∈ Ω) (hmin : IsMinOn h Ω x) :
    ∀ y ∈ Ω, 0 ≤ inner ℝ g (y - x) := by
  intro y hy
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  have hγ : HasDerivAt γ (y - x) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  refine ge_of_tendsto (hasDerivAt_comp_gradient (x := γ) (t := 0)
    (by simpa [γ] using hh_grad) hγ).tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hmem : γ (0 + t) ∈ Ω := by
    rw [show γ (0 + t) = (1 - t) • x + t • y by
      simp only [zero_add, γ, sub_smul, one_smul, smul_sub]; abel]
    exact hconv hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (by simpa [γ] using hmin hmem))

/-- For `0 < lam`, zeros of `projGradField` coincide with solutions of the Stampacchia
variational inequality `VI(Ω, ∇h)`. -/
theorem projGradField_eq_zero_iff_vi {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} :
    projGradField Ω hne hclosed hconv h lam x = 0 ↔
      x ∈ Ω ∧ ∀ y ∈ Ω, 0 ≤ inner ℝ (gradient h x) (y - x) := by
  rw [projGradField_def, sub_eq_zero,
    ← GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hclosed.isComplete
      hconv hlam,
    GameTheory.isVariationalInequalitySol_iff]

/-- For `0 < lam` and a differentiable convex objective `h` on `Ω`, zeros of `projGradField`
coincide with constrained global minimizers of `h` on `Ω`. -/
theorem projGradField_eq_zero_iff_isMinOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_grad : ∀ y, HasGradientAt h (gradient h y) y)
    (hh_conv : ConvexOn ℝ Ω h) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} :
    projGradField Ω hne hclosed hconv h lam x = 0 ↔ x ∈ Ω ∧ IsMinOn h Ω x := by
  rw [projGradField_eq_zero_iff_vi hne hclosed hconv hlam]
  refine and_congr_right fun hx ↦ ⟨fun hvi y hy ↦ ?_, fun hmin ↦ ?_⟩
  · exact sub_nonneg.mp ((hvi y hy).trans
      (inner_gradient_le_sub_of_convexOn hh_conv (hh_grad x) hx hy))
  · exact inner_gradient_nonneg_of_isMinOn hconv (hh_grad x) hx hmin

private lemma norm_proj_sub_smul_sub_le {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp_lip : ∀ u v, ‖p u - p v‖ ≤ ‖u - v‖)
    {g₁ g₂ v₁ v₂ y₁ y₂ : EuclideanSpace ℝ (Fin n)} {lam L : ℝ}
    (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hg : ‖g₁ - g₂‖ ≤ ‖y₁ - y₂‖)
    (hv : ‖v₁ - v₂‖ ≤ L * ‖g₁ - g₂‖) :
    ‖(p (g₁ - lam • v₁) - y₁) - (p (g₂ - lam • v₂) - y₂)‖ ≤ (2 + lam * L) * ‖y₁ - y₂‖ := by
  have harg : ‖(g₁ - lam • v₁) - (g₂ - lam • v₂)‖ ≤ (1 + lam * L) * ‖y₁ - y₂‖ := by
    rw [show (g₁ - lam • v₁) - (g₂ - lam • v₂) = (g₁ - g₂) - lam • (v₁ - v₂) by
      rw [smul_sub]; abel]
    calc ‖(g₁ - g₂) - lam • (v₁ - v₂)‖
        ≤ ‖g₁ - g₂‖ + ‖lam • (v₁ - v₂)‖ := norm_sub_le _ _
      _ = ‖g₁ - g₂‖ + lam * ‖v₁ - v₂‖ := by rw [norm_smul, Real.norm_of_nonneg hlam]
      _ ≤ ‖y₁ - y₂‖ + lam * (L * ‖y₁ - y₂‖) := by
          nlinarith [mul_le_mul_of_nonneg_left hg hL]
      _ = (1 + lam * L) * ‖y₁ - y₂‖ := by ring
  rw [show (p (g₁ - lam • v₁) - y₁) - (p (g₂ - lam • v₂) - y₂) =
      (p (g₁ - lam • v₁) - p (g₂ - lam • v₂)) - (y₁ - y₂) by abel]
  calc ‖(p (g₁ - lam • v₁) - p (g₂ - lam • v₂)) - (y₁ - y₂)‖
      ≤ ‖p (g₁ - lam • v₁) - p (g₂ - lam • v₂)‖ + ‖y₁ - y₂‖ := norm_sub_le _ _
    _ ≤ (1 + lam * L) * ‖y₁ - y₂‖ + ‖y₁ - y₂‖ := by
        linarith [hp_lip (g₁ - lam • v₁) (g₂ - lam • v₂)]
    _ = (2 + lam * L) * ‖y₁ - y₂‖ := by ring

/-- If `gradient h` is `L`-Lipschitz on `K` and `0 ≤ lam`, then `projGradField` is
`(2 + lam.toNNReal * L)`-Lipschitz on `K`. -/
theorem lipschitzOnWith_projGradField {n : ℕ} {Ω K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {L : ℝ≥0}
    (hgrad : LipschitzOnWith L (gradient h) K) :
    LipschitzOnWith (2 + lam.toNNReal * L) (projGradField Ω hne hclosed hconv h lam) K := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [projGradField_def, dist_eq_norm, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_mul,
    Real.coe_toNNReal lam hlam]
  exact norm_proj_sub_smul_sub_le
    (fun u v ↦ by simpa [dist_eq_norm] using (GameTheory.lipschitzWith_one_hilbertProjection Ω
      hne hclosed.isComplete hconv).dist_le_mul u v)
    hlam L.2 le_rfl (by simpa [dist_eq_norm] using hgrad.dist_le_mul x hx y hy)

/-- Global Lipschitz bound for `projGradField` when `gradient h` is globally `L`-Lipschitz and
`0 ≤ lam`. -/
theorem lipschitzWith_projGradField {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {L : ℝ≥0}
    (hgrad : LipschitzWith L (gradient h)) :
    LipschitzWith (2 + lam.toNNReal * L) (projGradField Ω hne hclosed hconv h lam) :=
  lipschitzOnWith_univ.mp
    (lipschitzOnWith_projGradField hne hclosed hconv hlam hgrad.lipschitzOnWith)

/-- Continuity of `projGradField` on a subset `K` when `gradient h` is continuous on `K`. -/
theorem continuousOn_projGradField {n : ℕ} {Ω K : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℝ)
    (hgrad : ContinuousOn (gradient h) K) :
    ContinuousOn (projGradField Ω hne hclosed hconv h lam) K :=
  ((GameTheory.continuous_hilbertProjection Ω hne hclosed.isComplete hconv).comp_continuousOn
    (continuousOn_id.sub (hgrad.const_smul lam))).sub continuousOn_id

/-- Global continuity of `projGradField` when `gradient h` is continuous. -/
theorem continuous_projGradField {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℝ)
    (hgrad : Continuous (gradient h)) :
    Continuous (projGradField Ω hne hclosed hconv h lam) :=
  ((GameTheory.continuous_hilbertProjection Ω hne hclosed.isComplete hconv).comp
    (continuous_id.sub (hgrad.const_smul lam))).sub continuous_id

end ProjectedDynamicalSystem

section InvarianceAndConvergence

private lemma norm_sub_hilbertProjection_eq_infDist {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y - GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv y‖ =
      Metric.infDist y Ω := by
  rw [GameTheory.norm_sub_hilbertProjection_eq_iInf, Metric.infDist_eq_iInf]; rfl

private lemma hasGradientAt_half_sq_dist_of_proj {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp_mem : ∀ z, p z ∈ Ω)
    (hp_inner : ∀ z, ∀ w ∈ Ω, inner ℝ (z - p z) (w - p z) ≤ 0)
    (hp_firm : ∀ z₁ z₂, ‖p z₁ - p z₂‖ ^ 2 ≤ inner ℝ (z₁ - z₂) (p z₁ - p z₂))
    (y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖z - p z‖ ^ 2) (y - p y) y := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc; rw [Metric.eventually_nhds_iff]
  refine ⟨2 * c, by positivity, fun z hz ↦ ?_⟩
  have h1 := hp_inner z (p y) (hp_mem y)
  have h2 := hp_inner y (p z) (hp_mem z)
  have hfirm := hp_firm z y
  have hcs : inner ℝ (z - y) (p z - p y) ≤ ‖z - y‖ ^ 2 := by
    have h := real_inner_le_norm (z - y) (p z - p y)
    nlinarith [norm_nonneg (z - y), norm_nonneg (p z - p y)]
  have hupper : (1 / 2 : ℝ) * ‖z - p z‖ ^ 2 - (1 / 2 : ℝ) * ‖y - p y‖ ^ 2 -
      inner ℝ (y - p y) (z - y) ≤ (1 / 2 : ℝ) * ‖z - y‖ ^ 2 := by
    have hnorm1 : ‖z - p z‖ ^ 2 ≤ ‖z - p y‖ ^ 2 := by
      have hexp : ‖z - p y‖ ^ 2 =
          ‖z - p z‖ ^ 2 - 2 * inner ℝ (z - p z) (p y - p z) + ‖p y - p z‖ ^ 2 := by
        rw [show z - p y = (z - p z) - (p y - p z) by abel, norm_sub_sq_real]
      nlinarith [sq_nonneg ‖p y - p z‖]
    have hexp2 : ‖z - p y‖ ^ 2 =
        ‖y - p y‖ ^ 2 + 2 * inner ℝ (y - p y) (z - y) + ‖z - y‖ ^ 2 := by
      rw [show z - p y = (y - p y) + (z - y) by abel, norm_add_sq_real]
    linarith
  have hlower : -((1 / 2 : ℝ) * ‖z - y‖ ^ 2) ≤ (1 / 2 : ℝ) * ‖z - p z‖ ^ 2 -
      (1 / 2 : ℝ) * ‖y - p y‖ ^ 2 - inner ℝ (y - p y) (z - y) := by
    have hnorm1 : ‖y - p y‖ ^ 2 ≤ ‖y - p z‖ ^ 2 := by
      have hexp : ‖y - p z‖ ^ 2 =
          ‖y - p y‖ ^ 2 - 2 * inner ℝ (y - p y) (p z - p y) + ‖p z - p y‖ ^ 2 := by
        rw [show y - p z = (y - p y) - (p z - p y) by abel, norm_sub_sq_real]
      nlinarith [sq_nonneg ‖p z - p y‖]
    have hexp2 : ‖y - p z‖ ^ 2 =
        ‖z - p z‖ ^ 2 - 2 * inner ℝ (z - p z) (z - y) + ‖z - y‖ ^ 2 := by
      rw [show y - p z = (z - p z) - (z - y) by abel, norm_sub_sq_real]
    have hinner3 : inner ℝ (z - p z) (z - y) =
        inner ℝ (y - p y) (z - y) + ‖z - y‖ ^ 2 - inner ℝ (z - y) (p z - p y) := by
      rw [show z - p z = (y - p y) + (z - y) - (p z - p y) by abel,
        inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq,
        real_inner_comm (p z - p y) (z - y)]
    linarith
  rw [Real.norm_eq_abs]; rw [dist_eq_norm] at hz
  calc |(1 / 2 : ℝ) * ‖z - p z‖ ^ 2 - (1 / 2 : ℝ) * ‖y - p y‖ ^ 2 - inner ℝ (y - p y) (z - y)|
      ≤ (1 / 2 : ℝ) * ‖z - y‖ ^ 2 := abs_le.mpr ⟨hlower, hupper⟩
    _ = ((1 / 2 : ℝ) * ‖z - y‖) * ‖z - y‖ := by ring
    _ ≤ c * ‖z - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma infDist_le_exp_of_hasDerivAt_sub_mem {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x q : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hq : ∀ t ∈ Icc 0 T, q t ∈ Ω) (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (q t - x t) t) :
    (∀ t ∈ Icc 0 T, Metric.infDist (x t) Ω ≤ Real.exp (-t) * Metric.infDist (x 0) Ω) ∧
    (x 0 ∈ Ω → ∀ t ∈ Icc 0 T, x t ∈ Ω) := by
  let p := GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv
  have hp_grad : ∀ y, HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖z - p z‖ ^ 2) (y - p y) y :=
    hasGradientAt_half_sq_dist_of_proj
      (fun z ↦ GameTheory.hilbertProjection_mem Ω hne hclosed.isComplete hconv z)
      (fun z _ hw ↦ GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv z hw)
      (fun z₁ z₂ ↦ GameTheory.norm_hilbertProjection_sub_sq_le_inner hne hclosed.isComplete
        hconv z₁ z₂)
  let D : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖x s - p (x s)‖ ^ 2
  have hD_deriv : ∀ t ∈ Icc 0 T, HasDerivAt D (inner ℝ (x t - p (x t)) (q t - x t)) t :=
    fun t ht ↦ hasDerivAt_comp_gradient (hp_grad (x t)) (hx t ht)
  have hD_le : ∀ t ∈ Icc 0 T, inner ℝ (x t - p (x t)) (q t - x t) ≤ -2 * D t := fun t ht ↦ by
    have hproj := GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv
      (x t) (hq t ht)
    rw [show q t - x t = (q t - p (x t)) - (x t - p (x t)) by abel,
      inner_sub_right, real_inner_self_eq_norm_sq]
    change inner ℝ (x t - p (x t)) (q t - p (x t)) - ‖x t - p (x t)‖ ^ 2 ≤
      -2 * ((1 / 2 : ℝ) * ‖x t - p (x t)‖ ^ 2)
    linarith
  have hdist : ∀ t ∈ Icc 0 T, Metric.infDist (x t) Ω ≤ Real.exp (-t) * Metric.infDist (x 0) Ω := by
    intro t ht
    have hgr := le_gronwallBound_of_liminf_deriv_right_le
      (f := D) (f' := fun s ↦ inner ℝ (x s - p (x s)) (q s - x s))
      (δ := D 0) (K := -2) (ε := 0) (a := 0) (b := t)
      (fun s hs ↦ (hD_deriv s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs r hr ↦
        (hD_deriv s ⟨hs.1, hs.2.le.trans ht.2⟩).hasDerivWithinAt.liminf_right_slope_le hr)
      le_rfl (fun s hs ↦ by linarith [hD_le s ⟨hs.1, hs.2.le.trans ht.2⟩]) t ⟨ht.1, le_rfl⟩
    simp only [gronwallBound_ε0, sub_zero] at hgr
    have hD_eq : ∀ s, D s = (1 / 2 : ℝ) * (Metric.infDist (x s) Ω) ^ 2 := fun s ↦ by
      simp only [D, p, norm_sub_hilbertProjection_eq_infDist]
    rw [hD_eq t, hD_eq 0] at hgr
    have hexp_sq : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hsq : (Metric.infDist (x t) Ω) ^ 2 ≤ (Real.exp (-t) * Metric.infDist (x 0) Ω) ^ 2 := by
      rw [mul_pow, ← hexp_sq]; linarith
    nlinarith [Metric.infDist_nonneg (x := x t) (s := Ω),
      mul_nonneg (Real.exp_pos (-t)).le (Metric.infDist_nonneg (x := x 0) (s := Ω))]
  refine ⟨hdist, fun hx₀ t ht ↦ ?_⟩
  rw [hclosed.mem_iff_infDist_zero hne] at hx₀ ⊢
  exact le_antisymm (by simpa [hx₀] using hdist t ht) Metric.infDist_nonneg

/-- Exponential convergence to `Ω` and forward invariance of `Ω` along trajectories of the
continuous projected gradient dynamics, valid for arbitrary step parameter `lam : ℝ`. -/
theorem thm_invariant_part_i {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℝ) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x t)) t) :
    (∀ t ∈ Icc 0 T, Metric.infDist (x t) Ω ≤ Real.exp (-t) * Metric.infDist (x 0) Ω) ∧
    (x 0 ∈ Ω → ∀ t ∈ Icc 0 T, x t ∈ Ω) :=
  infDist_le_exp_of_hasDerivAt_sub_mem hne hclosed hconv
    (q := fun t ↦ GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv
      (x t - lam • gradient h (x t)))
    (fun t _ ↦ GameTheory.hilbertProjection_mem Ω hne hclosed.isComplete hconv _)
    (fun t ht ↦ by simpa only [projGradField_def] using hx t ht)

/-- Global-horizon `[0, ∞)` corollary of `thm_invariant_part_i`: exponential convergence to `Ω`
and forward invariance `∀ t ≥ 0, x t ∈ Ω` along trajectories of `projGradField`. -/
theorem thm_invariant_part_i_global {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (lam : ℝ) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x t)) t) :
    (∀ t ≥ 0, Metric.infDist (x t) Ω ≤ Real.exp (-t) * Metric.infDist (x 0) Ω) ∧
    (x 0 ∈ Ω → ∀ t ≥ 0, x t ∈ Ω) :=
  ⟨fun t ht ↦ (thm_invariant_part_i hne hclosed hconv lam (T := t)
      (fun s hs ↦ hx s hs.1)).1 t ⟨ht, le_rfl⟩,
    fun hx₀ t ht ↦ (thm_invariant_part_i hne hclosed hconv lam (T := t)
      (fun s hs ↦ hx s hs.1)).2 hx₀ t ⟨ht, le_rfl⟩⟩

/-- Ball-neighborhood local Lipschitz continuity on a superset `U ⊇ Ω` implies Mathlib's
`LocallyLipschitzOn Ω g`. -/
lemma locallyLipschitzOn_of_forall_ball {α β : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {U Ω : Set α} {g : α → β} (hΩU : Ω ⊆ U)
    (hg : ∀ z ∈ U, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball z r)) :
    LocallyLipschitzOn Ω g := by
  intro z hz
  obtain ⟨r, hr, L, hL⟩ := hg z (hΩU hz)
  exact ⟨L, Metric.ball z r, nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr), hL⟩

/-- A map locally Lipschitz on an open set `U` is uniformly Lipschitz on any compact subset
`K ⊆ U`. -/
theorem lipschitz_on_compact_of_locally_lipschitz {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {U K : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → F}
    (hK_comp : IsCompact K) (hKU : K ⊆ U)
    (hg_lip : ∀ z ∈ U, ∃ r > 0, ∃ L : ℝ≥0,
      Metric.ball z r ⊆ U ∧ LipschitzOnWith L g (Metric.ball z r)) :
    ∃ L : ℝ≥0, LipschitzOnWith L g K :=
  (locallyLipschitzOn_of_forall_ball hKU fun z hz ↦
    let ⟨r, hr, L, _, hL⟩ := hg_lip z hz
    ⟨r, hr, L, hL⟩).exists_lipschitzOnWith_of_compact hK_comp

private lemma hasGradientAt_half_norm_sq_sub {n : ℕ} (c y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) (y - c) y := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε; rw [Metric.eventually_nhds_iff]
  refine ⟨2 * ε, by positivity, fun z hz ↦ ?_⟩
  rw [show (1 / 2 : ℝ) * ‖z - c‖ ^ 2 - (1 / 2 : ℝ) * ‖y - c‖ ^ 2 -
      inner ℝ (y - c) (z - y) = (1 / 2 : ℝ) * ‖z - y‖ ^ 2 by
      rw [show z - c = (y - c) + (z - y) by abel, norm_add_sq_real]; ring,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [dist_eq_norm] at hz
  calc (1 / 2 : ℝ) * ‖z - y‖ ^ 2 = ((1 / 2 : ℝ) * ‖z - y‖) * ‖z - y‖ := by ring
    _ ≤ ε * ‖z - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma xia_wang_lyapunov_deriv_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_grad : ∀ y, HasGradientAt h (gradient h y) y) (hh_conv : ConvexOn ℝ Ω h)
    {xMin : EuclideanSpace ℝ (Fin n)} (hxMin_mem : xMin ∈ Ω) (hxMin_min : IsMinOn h Ω xMin)
    {lam : ℝ} (hlam : 0 < lam) {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx_mem : x t ∈ Ω)
    (hx_deriv : HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x t)) t) :
    HasDerivAt (fun s ↦ lam * (h (x s) - h xMin) + (1 / 2 : ℝ) * ‖x s - xMin‖ ^ 2)
      (inner ℝ (lam • gradient h (x t) + (x t - xMin))
        (projGradField Ω hne hclosed hconv h lam (x t))) t ∧
    inner ℝ (lam • gradient h (x t) + (x t - xMin))
      (projGradField Ω hne hclosed hconv h lam (x t)) ≤
      -‖projGradField Ω hne hclosed hconv h lam (x t)‖ ^ 2 := by
  have h1 : HasDerivAt (fun s ↦ lam * (h (x s) - h xMin))
      (lam * inner ℝ (gradient h (x t)) (projGradField Ω hne hclosed hconv h lam (x t))) t := by
    simpa only [smul_eq_mul] using
      ((hasDerivAt_comp_gradient (hh_grad (x t)) hx_deriv).sub_const (h xMin)).const_mul lam
  have h2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖x s - xMin‖ ^ 2)
      (inner ℝ (x t - xMin) (projGradField Ω hne hclosed hconv h lam (x t))) t :=
    hasDerivAt_comp_gradient (hasGradientAt_half_norm_sq_sub xMin (x t)) hx_deriv
  refine ⟨(by rw [inner_add_left, real_inner_smul_left] :
    lam * inner ℝ (gradient h (x t)) (projGradField Ω hne hclosed hconv h lam (x t)) +
      inner ℝ (x t - xMin) (projGradField Ω hne hclosed hconv h lam (x t)) =
      inner ℝ (lam • gradient h (x t) + (x t - xMin))
        (projGradField Ω hne hclosed hconv h lam (x t))) ▸ h1.add h2, ?_⟩
  have hproj_raw := GameTheory.inner_hilbertProjection_le_zero hne hclosed.isComplete hconv
    (x t - lam • gradient h (x t)) hxMin_mem
  have hconv_ineq : inner ℝ (gradient h (x t)) (xMin - x t) ≤ 0 := by
    have hle := inner_gradient_le_sub_of_convexOn hh_conv (hh_grad (x t)) hx_mem hxMin_mem
    have hmin_le : h xMin ≤ h (x t) := hxMin_min hx_mem; linarith
  generalize hp : GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv
    (x t - lam • gradient h (x t)) = p
  rw [hp] at hproj_raw
  rw [show projGradField Ω hne hclosed hconv h lam (x t) = p - x t by rw [projGradField_def, hp]]
  set a := p - x t; set b := xMin - p
  have hproj' : -inner ℝ b a ≤ lam * inner ℝ (gradient h (x t)) b := by
    rw [show (x t - lam • gradient h (x t)) - p = -a - lam • gradient h (x t) by simp [a]; abel,
      inner_sub_left, inner_neg_left, real_inner_smul_left] at hproj_raw
    rw [real_inner_comm a b]; linarith
  rw [inner_add_left, real_inner_smul_left, show x t - xMin = -(a + b) by simp only [a, b]; abel,
    inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq]
  have hcomb : lam * inner ℝ (gradient h (x t)) a + lam * inner ℝ (gradient h (x t)) b =
      lam * inner ℝ (gradient h (x t)) (xMin - x t) := by
    rw [← mul_add, ← inner_add_right, ← show xMin - x t = a + b by simp only [a, b]; abel]
  linarith [mul_nonpos_of_nonneg_of_nonpos hlam.le hconv_ineq]

private lemma antitoneOn_of_hasDerivAt_nonpos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ D, HasDerivAt f (f' t) t) (hf'₀ : ∀ t ∈ D, f' t ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hf'₀ t (interior_subset ht))

private lemma norm_sub_le_sqrt_two_mul_lyapunov {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {xMin y : EuclideanSpace ℝ (Fin n)} {lam B : ℝ}
    (hlam : 0 < lam) (hxMin_min : IsMinOn h Ω xMin) (hy : y ∈ Ω)
    (hV : lam * (h y - h xMin) + (1 / 2 : ℝ) * ‖y - xMin‖ ^ 2 ≤ B) :
    ‖y - xMin‖ ≤ Real.sqrt (2 * B) := by
  have h1 : 0 ≤ lam * (h y - h xMin) := mul_nonneg hlam.le (sub_nonneg.mpr (hxMin_min hy))
  calc ‖y - xMin‖ = Real.sqrt (‖y - xMin‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * B) := Real.sqrt_le_sqrt (by linarith)

private lemma xia_wang_lyapunov_antitoneOn_on {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_grad : ∀ y, HasGradientAt h (gradient h y) y) (hh_conv : ConvexOn ℝ Ω h)
    {xMin : EuclideanSpace ℝ (Fin n)} (hxMin_mem : xMin ∈ Ω) (hxMin_min : IsMinOn h Ω xMin)
    {lam : ℝ} (hlam : 0 < lam) {x : ℝ → EuclideanSpace ℝ (Fin n)} {D : Set ℝ} (hD : Convex ℝ D)
    (hx_mem : ∀ s ∈ D, x s ∈ Ω)
    (hx_sol : ∀ s ∈ D, HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x s)) s) :
    AntitoneOn (fun s ↦ lam * (h (x s) - h xMin) + (1 / 2 : ℝ) * ‖x s - xMin‖ ^ 2) D :=
  antitoneOn_of_hasDerivAt_nonpos hD
    (fun s hs ↦ (xia_wang_lyapunov_deriv_le hne hclosed hconv hh_grad hh_conv
      hxMin_mem hxMin_min hlam (hx_mem s hs) (hx_sol s hs)).1)
    (fun s hs ↦ ((xia_wang_lyapunov_deriv_le hne hclosed hconv hh_grad hh_conv
      hxMin_mem hxMin_min hlam (hx_mem s hs) (hx_sol s hs)).2).trans
      (neg_nonpos.mpr (sq_nonneg _)))

private lemma xia_wang_lyapunov_antitoneOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_grad : ∀ y, HasGradientAt h (gradient h y) y) (hh_conv : ConvexOn ℝ Ω h)
    {xMin : EuclideanSpace ℝ (Fin n)} (hxMin_mem : xMin ∈ Ω) (hxMin_min : IsMinOn h Ω xMin)
    {lam : ℝ} (hlam : 0 < lam) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx₀ : x 0 ∈ Ω)
    (hx_sol : ∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x t)) t) :
    (∀ t ≥ 0, x t ∈ Ω) ∧
    AntitoneOn (fun s ↦ lam * (h (x s) - h xMin) + (1 / 2 : ℝ) * ‖x s - xMin‖ ^ 2) (Ici 0) :=
  have hx_mem : ∀ t ≥ 0, x t ∈ Ω := fun t ht ↦
    (thm_invariant_part_i hne hclosed hconv lam (T := t)
      (fun u hu ↦ hx_sol u hu.1)).2 hx₀ t ⟨ht, le_rfl⟩
  ⟨hx_mem, xia_wang_lyapunov_antitoneOn_on hne hclosed hconv hh_grad hh_conv
    hxMin_mem hxMin_min hlam (convex_Ici 0) hx_mem hx_sol⟩

/-- Global existence and uniqueness of trajectories starting in `Ω` for the continuous projected
gradient dynamics under convexity and existence of a constrained minimizer. -/
theorem thm_invariant_part_ii_existsUnique {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_grad : ∀ y, HasGradientAt h (gradient h y) y)
    (hh_lip : LocallyLipschitzOn Ω (gradient h)) (hh_conv : ConvexOn ℝ Ω h)
    (hmin_ex : ∃ xMin ∈ Ω, IsMinOn h Ω xMin) {lam : ℝ} (hlam : 0 < lam)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x t)) t) ∧
      (∀ t ≥ 0, x t ∈ Ω) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        y 0 = x₀ →
        (∀ t ≥ 0, HasDerivAt y (projGradField Ω hne hclosed hconv h lam (y t)) t) →
        ∀ t ≥ 0, y t = x t) := by
  obtain ⟨xMin, hxMin_mem, hxMin_min⟩ := hmin_ex
  let V : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ lam * (h y - h xMin) + (1 / 2 : ℝ) * ‖y - xMin‖ ^ 2
  let R₀ : ℝ := Real.sqrt (2 * V x₀); let R₁ : ℝ := R₀ + 1
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ Metric.closedBall xMin R₁
  have hx₀_K₁ : x₀ ∈ K₁ := ⟨hx₀, Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm]
    exact (norm_sub_le_sqrt_two_mul_lyapunov hlam hxMin_min hx₀ le_rfl).trans
      (by dsimp [R₁, R₀]; linarith))⟩
  have hK₁_ne : K₁.Nonempty := ⟨x₀, hx₀_K₁⟩
  have hK₁_comp : IsCompact K₁ := (isCompact_closedBall xMin R₁).inter_left hclosed
  have hK₁_conv : Convex ℝ K₁ := hconv.inter (convex_closedBall xMin R₁)
  obtain ⟨L₁, hL₁⟩ :=
    (hh_lip.mono Set.inter_subset_left).exists_lipschitzOnWith_of_compact hK₁_comp
  set p_K₁ := GameTheory.hilbertProjection K₁ hK₁_ne hK₁_comp.isComplete hK₁_conv
  set p_Ω := GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv
  let F_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ p_Ω (p_K₁ y - lam • gradient h (p_K₁ y)) - y
  have hF_lip : LipschitzWith (2 + lam.toNNReal * L₁) F_ext := by
    rw [lipschitzWith_iff_dist_le_mul]; intro y₁ y₂
    have hpK₁_mem : ∀ z, p_K₁ z ∈ K₁ :=
      fun z ↦ GameTheory.hilbertProjection_mem K₁ hK₁_ne hK₁_comp.isComplete hK₁_conv z
    have hL₁_xy : ‖gradient h (p_K₁ y₁) - gradient h (p_K₁ y₂)‖ ≤ L₁ * ‖p_K₁ y₁ - p_K₁ y₂‖ := by
      simpa [dist_eq_norm] using hL₁.dist_le_mul (p_K₁ y₁) (hpK₁_mem y₁) (p_K₁ y₂) (hpK₁_mem y₂)
    simp only [F_ext, dist_eq_norm, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_mul,
      Real.coe_toNNReal lam hlam.le]
    exact norm_proj_sub_smul_sub_le
      (fun u v ↦ by simpa [dist_eq_norm] using (GameTheory.lipschitzWith_one_hilbertProjection Ω
        hne hclosed.isComplete hconv).dist_le_mul u v)
      hlam.le L₁.2 (by simpa [dist_eq_norm] using (GameTheory.lipschitzWith_one_hilbertProjection
        K₁ hK₁_ne hK₁_comp.isComplete hK₁_conv).dist_le_mul y₁ y₂) hL₁_xy
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ TauCeti.flowOfLipschitz F_ext hF_lip t x₀
  have hx_init : x 0 = x₀ := Flow.map_zero_apply _ _
  have hx_flow : ∀ t, HasDerivAt x (F_ext (x t)) t :=
    fun t ↦ TauCeti.hasDerivAt_flowOfLipschitz hF_lip x₀ t
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_flow t).continuousAt
  have hx_mem_Ω : ∀ t ≥ 0, x t ∈ Ω := fun t ht ↦
    (infDist_le_exp_of_hasDerivAt_sub_mem hne hclosed hconv
      (q := fun s ↦ p_Ω (p_K₁ (x s) - lam • gradient h (p_K₁ (x s))))
      (fun s _ ↦ GameTheory.hilbertProjection_mem Ω hne hclosed.isComplete hconv _)
      (fun s _ ↦ hx_flow s)).2 (hx_init.symm ▸ hx₀) t ⟨ht, le_rfl⟩
  have hF_eq : ∀ s, x s ∈ K₁ → F_ext (x s) = projGradField Ω hne hclosed hconv h lam (x s) :=
    fun s hs ↦ by simp only [F_ext, projGradField_def, p_K₁, p_Ω,
      GameTheory.hilbertProjection_eq_self hK₁_ne hK₁_comp.isComplete hK₁_conv hs]
  have hx_mem_K₁ : ∀ t ≥ 0, x t ∈ K₁ := fun t ht ↦ by
    by_contra hnot
    have hgt : R₁ < ‖x t - xMin‖ := lt_of_not_ge fun hle ↦
      hnot ⟨hx_mem_Ω t ht, Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hle)⟩
    let φ : ℝ → ℝ := fun s ↦ ‖x s - xMin‖
    have hφ_cont : Continuous φ := (hx_cont.sub continuous_const).norm
    let S : Set ℝ := Icc 0 t ∩ φ ⁻¹' Ici (R₀ + 1 / 2)
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, show R₀ + 1 / 2 ≤ ‖x t - xMin‖ by
      have : R₁ = R₀ + 1 := rfl; linarith⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    set t₁ := sInf S
    have ht₁_mem : t₁ ∈ S :=
      (isClosed_Icc.inter (isClosed_Ici.preimage hφ_cont)).csInf_mem hS_ne hS_bdd
    have hφ0 : φ 0 ≤ R₀ := by
      simpa only [φ, hx_init] using norm_sub_le_sqrt_two_mul_lyapunov hlam hxMin_min hx₀ le_rfl
    have ht₁_pos : 0 < t₁ := ht₁_mem.1.1.eq_or_lt.elim (fun h0 ↦ by
      have hge : R₀ + 1 / 2 ≤ φ t₁ := ht₁_mem.2; rw [← h0] at hge; linarith) id
    have hlt_on : ∀ s ∈ Ico 0 t₁, φ s ≤ R₀ + 1 / 2 := fun s hs ↦ by
      by_contra hnot_le
      exact not_le_of_gt hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩,
        le_of_not_ge hnot_le⟩)
    have ht₁_le : φ t₁ ≤ R₀ + 1 / 2 := ContinuousWithinAt.closure_le
      (by rw [closure_Ico ht₁_pos.ne]; exact right_mem_Icc.mpr ht₁_pos.le)
      hφ_cont.continuousWithinAt continuousWithinAt_const hlt_on
    have hK₁_seg : ∀ s ∈ Icc 0 t₁, x s ∈ K₁ := fun s hs ↦ ⟨hx_mem_Ω s hs.1,
      Metric.mem_closedBall.mpr (by
        rw [dist_eq_norm]
        have hle : φ s ≤ R₀ + 1 / 2 :=
          hs.2.eq_or_lt.elim (fun h ↦ h ▸ ht₁_le) (fun h ↦ hlt_on s ⟨hs.1, h⟩)
        have hR₁_eq : R₁ = R₀ + 1 := rfl; change φ s ≤ R₁; linarith)⟩
    have hV_le : V (x t₁) ≤ V x₀ := by
      simpa only [hx_init] using (xia_wang_lyapunov_antitoneOn_on hne hclosed hconv hh_grad
        hh_conv hxMin_mem hxMin_min hlam (convex_Icc 0 t₁) (fun s hs ↦ hx_mem_Ω s hs.1)
        (fun s hs ↦ hF_eq s (hK₁_seg s hs) ▸ hx_flow s))
        (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos.le
    have hφ_t₁ : φ t₁ ≤ R₀ :=
      norm_sub_le_sqrt_two_mul_lyapunov hlam hxMin_min (hx_mem_Ω t₁ ht₁_pos.le) hV_le
    have hge : R₀ + 1 / 2 ≤ φ t₁ := ht₁_mem.2; linarith
  have hx_sol : ∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x t)) t :=
    fun t ht ↦ hF_eq t (hx_mem_K₁ t ht) ▸ hx_flow t
  refine ⟨x, hx_init, hx_sol, hx_mem_Ω, fun y hy_init hy_sol t ht ↦ ?_⟩
  obtain ⟨hy_mem_Ω, hy_V_anti⟩ := xia_wang_lyapunov_antitoneOn hne hclosed hconv hh_grad hh_conv
    hxMin_mem hxMin_min hlam (hy_init.symm ▸ hx₀) hy_sol
  have hy_mem_K₁ : ∀ s ≥ 0, y s ∈ K₁ := fun s hs ↦ ⟨hy_mem_Ω s hs, Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm]
    have hV_le : V (y s) ≤ V x₀ := by simpa only [hy_init] using hy_V_anti self_mem_Ici hs hs
    exact (norm_sub_le_sqrt_two_mul_lyapunov hlam hxMin_min (hy_mem_Ω s hs) hV_le).trans
      (by dsimp [R₁, R₀]; linarith))⟩
  have hG_lip := lipschitzOnWith_projGradField hne hclosed hconv hlam.le hL₁
  exact sub_eq_zero.mp <| TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    (f := fun s ↦ y s - x s) (f' := fun s ↦ projGradField Ω hne hclosed hconv h lam (y s) -
      projGradField Ω hne hclosed hconv h lam (x s))
    (K := (2 + lam.toNNReal * L₁ : ℝ)) (a := 0) (b := t) (c := 0)
    (fun s hs ↦ ((hy_sol s hs.1).sub (hx_sol s hs.1)).hasDerivWithinAt)
    (fun s hs ↦ by
      simpa [dist_eq_norm] using hG_lip.dist_le_mul
        (y s) (hy_mem_K₁ s hs.1) (x s) (hx_mem_K₁ s hs.1))
    (left_mem_Icc.mpr ht) (by simp [hy_init, hx_init]) t (right_mem_Icc.mpr ht)

/-- Lyapunov stability of every constrained minimizer `xStar ∈ Ω` under the continuous projected
gradient dynamics. -/
theorem thm_invariant_part_ii_stable {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_grad : ∀ y, HasGradientAt h (gradient h y) y) (hh_conv : ConvexOn ℝ Ω h)
    {lam : ℝ} (hlam : 0 < lam)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar_mem : xStar ∈ Ω) (hxStar_min : IsMinOn h Ω xStar) :
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Ω, ‖x₀ - xStar‖ < δ →
      ∀ x : ℝ → EuclideanSpace ℝ (Fin n), x 0 = x₀ →
        (∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x t)) t) →
        ∀ t ≥ 0, ‖x t - xStar‖ < ε := by
  intro ε hε
  let V : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ lam * (h y - h xStar) + (1 / 2 : ℝ) * ‖y - xStar‖ ^ 2
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun y ↦ (hh_grad y).continuousAt
  have hV_cont : Continuous V := (continuous_const.mul (hh_cont.sub continuous_const)).add
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hV_cont.continuousAt ((1 / 2 : ℝ) * ε ^ 2) (by positivity)
  refine ⟨δ, hδ_pos, fun x₀ hx₀ hdist x hx_init hx_sol t ht ↦ ?_⟩
  obtain ⟨hx_mem_Ω, hV_anti⟩ := xia_wang_lyapunov_antitoneOn hne hclosed hconv hh_grad hh_conv
    hxStar_mem hxStar_min hlam (hx_init.symm ▸ hx₀) hx_sol
  have hV₀ : V x₀ < (1 / 2 : ℝ) * ε ^ 2 := by
    have h1 := hδ (by simpa [dist_eq_norm] using hdist)
    rw [show V xStar = 0 by simp [V], Real.dist_eq, sub_zero] at h1
    exact (le_abs_self (V x₀)).trans_lt h1
  have hVt : V (x t) ≤ V x₀ := by simpa only [hx_init] using hV_anti self_mem_Ici ht ht
  have h1 : 0 ≤ lam * (h (x t) - h xStar) :=
    mul_nonneg hlam.le (sub_nonneg.mpr (hxStar_min (hx_mem_Ω t ht)))
  have habs : |‖x t - xStar‖| < |ε| := sq_lt_sq.mp (by
    change lam * (h (x t) - h xStar) + (1 / 2 : ℝ) * ‖x t - xStar‖ ^ 2 ≤ V x₀ at hVt; linarith)
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hε] at habs

/-- Helper bound: if `V` is continuous on `[a, b]` (`a ≤ b`) and `V' t ≤ -c * ‖w t‖ ^ 2` on
`(a, b)` with `w` continuous on `[a, b]`, then `c * ∫ t in a..b, ‖w t‖ ^ 2 ≤ V a - V b`. -/
theorem integral_norm_sq_le_of_hasDerivAt_on_Icc {n : ℕ}
    {V V' : ℝ → ℝ} {w : ℝ → EuclideanSpace ℝ (Fin n)} {a b c : ℝ}
    (hab : a ≤ b) (hV_cont : ContinuousOn V (Icc a b))
    (hV_deriv : ∀ t ∈ Ioo a b, HasDerivAt V (V' t) t)
    (hV_le : ∀ t ∈ Ioo a b, V' t ≤ -c * ‖w t‖ ^ 2)
    (hw_cont : ContinuousOn w (Icc a b)) :
    c * ∫ t in a..b, ‖w t‖ ^ 2 ≤ V a - V b := by
  let g : ℝ → ℝ := fun t ↦ ‖w t‖ ^ 2
  have hg_cont : ContinuousOn g (Icc a b) := hw_cont.norm.pow 2
  let F : ℝ → ℝ := fun t ↦ V t + c * ∫ s in a..t, g s
  have hprim_cont : ContinuousOn (fun t ↦ ∫ s in a..t, g s) (Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [uIcc_of_le hab]; exact hg_cont.integrableOn_Icc : IntegrableOn g (uIcc a b))
    rwa [uIcc_of_le hab] at h1
  have hF_deriv : ∀ t ∈ interior (Icc a b),
      HasDerivWithinAt F (V' t + c * g t) (interior (Icc a b)) t := by
    rw [interior_Icc]; intro t ht
    have hint_ab : IntervalIntegrable g volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg_cont.integrableOn_Icc
    have hint_at : IntervalIntegrable g volume a t := hint_ab.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)
    have hstr : StronglyMeasurableAtFilter g (𝓝 t) volume := by
      rw [← nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)]
      exact hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have hct : ContinuousAt g t :=
      (hg_cont t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact ((hV_deriv t ht).add
      ((intervalIntegral.integral_hasDerivAt_right hint_at hstr hct).const_mul c)).hasDerivWithinAt
  have hF_anti : AntitoneOn F (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (hV_cont.add (continuousOn_const.mul hprim_cont)) hF_deriv fun t ht ↦ by
        rw [interior_Icc] at ht; have h1 := hV_le t ht; dsimp only [g]; linarith
  have hFb : F b ≤ F a := hF_anti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  change V b + c * ∫ s in a..b, ‖w s‖ ^ 2 ≤ V a + c * ∫ s in a..a, ‖w s‖ ^ 2 at hFb
  rw [intervalIntegral.integral_same, mul_zero, add_zero] at hFb; linarith

/-- Asymptotic convergence of every trajectory starting in `Ω` to a constrained global minimizer
under convexity and existence of a minimizer. -/
theorem thm_invariant_part_ii_tendsto {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_grad : ∀ y, HasGradientAt h (gradient h y) y)
    (hh_lip : LocallyLipschitzOn Ω (gradient h)) (hh_conv : ConvexOn ℝ Ω h)
    (hmin_ex : ∃ xMin ∈ Ω, IsMinOn h Ω xMin) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx₀ : x 0 ∈ Ω)
    (hx_sol : ∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x t)) t) :
    ∃ xSol ∈ Ω, IsMinOn h Ω xSol ∧ Tendsto x atTop (nhds xSol) := by
  obtain ⟨xMin, hxMin_mem, hxMin_min⟩ := hmin_ex
  let V : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ lam * (h y - h xMin) + (1 / 2 : ℝ) * ‖y - xMin‖ ^ 2
  set G := projGradField Ω hne hclosed hconv h lam
  obtain ⟨hx_mem_Ω, hV_anti⟩ := xia_wang_lyapunov_antitoneOn hne hclosed hconv hh_grad hh_conv
    hxMin_mem hxMin_min hlam hx₀ hx_sol
  have hV_step : ∀ t ≥ 0, HasDerivAt (fun s ↦ V (x s))
      (inner ℝ (lam • gradient h (x t) + (x t - xMin)) (G (x t))) t ∧
      inner ℝ (lam • gradient h (x t) + (x t - xMin)) (G (x t)) ≤ -‖G (x t)‖ ^ 2 :=
    fun t ht ↦ xia_wang_lyapunov_deriv_le hne hclosed hconv hh_grad hh_conv
      hxMin_mem hxMin_min hlam (hx_mem_Ω t ht) (hx_sol t ht)
  have hV_nonneg : ∀ t ≥ 0, 0 ≤ V (x t) := fun t ht ↦ by
    have h1 : 0 ≤ lam * (h (x t) - h xMin) :=
      mul_nonneg hlam.le (sub_nonneg.mpr (hxMin_min (hx_mem_Ω t ht)))
    have h2 : 0 ≤ (1 / 2 : ℝ) * ‖x t - xMin‖ ^ 2 := by positivity
    dsimp only [V]; linarith
  let K₀ : Set (EuclideanSpace ℝ (Fin n)) := Ω ∩ Metric.closedBall xMin (Real.sqrt (2 * V (x 0)))
  have hK₀_comp : IsCompact K₀ := (isCompact_closedBall _ _).inter_left hclosed
  have hx_mem_K₀ : ∀ t ≥ 0, x t ∈ K₀ := fun t ht ↦ ⟨hx_mem_Ω t ht, Metric.mem_closedBall.mpr (by
    rw [dist_eq_norm]
    exact norm_sub_le_sqrt_two_mul_lyapunov hlam hxMin_min (hx_mem_Ω t ht)
      (hV_anti self_mem_Ici ht ht))⟩
  obtain ⟨L₀, hL₀⟩ :=
    (hh_lip.mono Set.inter_subset_left).exists_lipschitzOnWith_of_compact hK₀_comp
  have hG_lip : LipschitzOnWith (2 + lam.toNNReal * L₀) G K₀ :=
    lipschitzOnWith_projGradField hne hclosed hconv hlam.le hL₀
  obtain ⟨M_x, hM_x⟩ := hK₀_comp.bddAbove_image hG_lip.continuousOn.norm
  let M : ℝ := max M_x 0
  have hx_cont : ContinuousOn x (Ici 0) :=
    fun t ht ↦ (hx_sol t ht).continuousAt.continuousWithinAt
  have hGx_cont : ContinuousOn (fun t ↦ G (x t)) (Ici 0) :=
    hG_lip.continuousOn.comp hx_cont (fun t ht ↦ hx_mem_K₀ t ht)
  have hx_lip : LipschitzOnWith M.toNNReal x (Ici 0) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro r hr s hs
    wlog hrs : r ≤ s generalizing r s
    · rw [dist_comm, dist_comm r s]; exact this s hs r hr (le_of_not_ge hrs)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M (le_max_right M_x 0), norm_sub_rev]
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hx_sol u (hr.trans (uIcc_of_le hrs ▸ hu).1))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hrs).mpr
        ((hGx_cont.mono (fun u (hu : u ∈ Icc r s) ↦ hr.trans hu.1)).integrableOn_Icc))]
    have hbd : ∀ u ∈ uIoc r s, ‖G (x u)‖ ≤ M := by
      rw [uIoc_of_le hrs]
      exact fun u hu ↦ (hM_x (mem_image_of_mem _ (hx_mem_K₀ u (hr.trans hu.1.le)))).trans
        (le_max_left _ _)
    calc ‖∫ u in r..s, G (x u)‖ ≤ M * |s - r| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = M * ‖r - s‖ := by rw [Real.norm_eq_abs, abs_sub_comm]
  have hGx_lim : Tendsto (fun t ↦ G (x t)) atTop (nhds 0) := by
    let u : ℝ → ℝ := fun t ↦ ‖G (x t)‖ ^ 2
    have hu_int : IntegrableOn u (Ici 0) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (max (V (x 0)) 0) 0
        (b := fun k : ℕ ↦ (k : ℝ))
        (fun k ↦ ((hGx_cont.norm.pow 2).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self)
        tendsto_natCast_atTop_atTop (Eventually.of_forall fun k ↦ ?_)
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hint := integral_norm_sq_le_of_hasDerivAt_on_Icc (V := fun s ↦ V (x s))
        (V' := fun s ↦ inner ℝ (lam • gradient h (x s) + (x s - xMin)) (G (x s)))
        (w := fun s ↦ G (x s)) (c := 1) hk
        (fun s hs ↦ (hV_step s hs.1).1.continuousAt.continuousWithinAt)
        (fun s hs ↦ (hV_step s hs.1.le).1)
        (fun s hs ↦ by simpa using (hV_step s hs.1.le).2)
        (hGx_cont.mono Icc_subset_Ici_self)
      simp_rw [u, fun t ↦ Real.norm_of_nonneg (sq_nonneg ‖G (x t)‖)]
      have hVT := hV_nonneg (k : ℝ) hk
      exact (by linarith : ∫ t in (0 : ℝ)..(k : ℝ), ‖G (x t)‖ ^ 2 ≤ V (x 0)).trans (le_max_left _ _)
    have hGx_lip : LipschitzOnWith ((2 + lam.toNNReal * L₀) * M.toNNReal) (fun t ↦ G (x t))
        (Ici 0) := hG_lip.comp hx_lip (fun t ht ↦ hx_mem_K₀ t ht)
    have hu_uc : UniformContinuousOn u (Ici 0) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 2 * M.toNNReal *
          ((2 + lam.toNNReal * L₀) * M.toNNReal)) fun r hr s hs ↦ ?_).uniformContinuousOn
      have hGr : ‖G (x r)‖ ≤ M :=
        (hM_x (mem_image_of_mem _ (hx_mem_K₀ r hr))).trans (le_max_left _ _)
      have hGs : ‖G (x s)‖ ≤ M :=
        (hM_x (mem_image_of_mem _ (hx_mem_K₀ s hs))).trans (le_max_left _ _)
      have hlip_rs : ‖G (x r) - G (x s)‖ ≤
          ((2 + lam.toNNReal * L₀) * M.toNNReal : ℝ) * dist r s := by
        simpa [dist_eq_norm, NNReal.coe_mul] using hGx_lip.dist_le_mul r hr s hs
      have hsum_nn : 0 ≤ ‖G (x r)‖ + ‖G (x s)‖ := by positivity
      calc dist (u r) (u s) = |(‖G (x r)‖ - ‖G (x s)‖) * (‖G (x r)‖ + ‖G (x s)‖)| := by
            simp only [u, Real.dist_eq]; congr 1; ring
        _ = |‖G (x r)‖ - ‖G (x s)‖| * (‖G (x r)‖ + ‖G (x s)‖) := by
            rw [abs_mul, abs_of_nonneg hsum_nn]
        _ ≤ ‖G (x r) - G (x s)‖ * (2 * M) :=
            mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith) hsum_nn (norm_nonneg _)
        _ ≤ (((2 + lam.toNNReal * L₀) * M.toNNReal : ℝ) * dist r s) * (2 * M) :=
            mul_le_mul_of_nonneg_right hlip_rs (by positivity)
        _ = _ := by
            simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
              Real.coe_toNNReal M (le_max_right M_x 0)]
            ring
    have hu_lim : Tendsto u atTop (nhds 0) :=
      ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hu_int hu_uc
    rw [Metric.tendsto_atTop] at hu_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu_lim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun t ht ↦ ?_⟩
    have h1 := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  obtain ⟨xSol, hxSol_K₀, φ, hφ_mono, hφ_lim⟩ :=
    hK₀_comp.tendsto_subseq (fun k : ℕ ↦ hx_mem_K₀ (k : ℝ) (Nat.cast_nonneg k))
  have hG_xSol : Tendsto (fun k : ℕ ↦ G (x (φ k : ℝ))) atTop (nhds (G xSol)) :=
    (hG_lip.continuousOn xSol hxSol_K₀).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun k ↦ hx_mem_K₀ (φ k : ℝ) (Nat.cast_nonneg (φ k))))
  have hG_zero : G xSol = 0 := tendsto_nhds_unique hG_xSol
    (hGx_lim.comp (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
  obtain ⟨hxSol_mem, hxSol_min⟩ :=
    (projGradField_eq_zero_iff_isMinOn hne hclosed hconv hh_grad hh_conv hlam).mp hG_zero
  refine ⟨xSol, hxSol_mem, hxSol_min, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hstab⟩ := thm_invariant_part_ii_stable hne hclosed hconv hh_grad hh_conv
    hlam hxSol_mem hxSol_min ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hφ_lim δ hδ_pos
  refine ⟨(φ k : ℝ), fun t ht ↦ ?_⟩
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x ((φ k : ℝ) + s)
  have hy_deriv : ∀ s ≥ 0, HasDerivAt y (G (y s)) s := fun s hs ↦ by
    have hsum : 0 ≤ (φ k : ℝ) + s := add_nonneg (Nat.cast_nonneg (φ k)) hs
    have hd : HasDerivAt (fun r : ℝ ↦ (φ k : ℝ) + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add (φ k : ℝ)
    simpa [y, Function.comp_def] using (hx_sol ((φ k : ℝ) + s) hsum).scomp s hd
  have hy_t := hstab (x (φ k : ℝ)) (hx_mem_Ω (φ k : ℝ) (Nat.cast_nonneg (φ k)))
    (by simpa [dist_eq_norm] using hk k le_rfl) y (by simp [y]) hy_deriv
    (t - (φ k : ℝ)) (sub_nonneg.mpr ht)
  rw [show y (t - (φ k : ℝ)) = x t by simp [y, add_sub_cancel]] at hy_t
  rwa [dist_eq_norm]

/-- Repaired forward-invariance, global well-posedness, Lyapunov stability, and asymptotic
convergence theorem for the continuous projected gradient dynamics under convexity of `h` on `Ω`
and existence of a constrained minimizer. -/
theorem thm_invariant_part_ii {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_grad : ∀ y, HasGradientAt h (gradient h y) y)
    (hh_lip : LocallyLipschitzOn Ω (gradient h)) (hh_conv : ConvexOn ℝ Ω h)
    (hmin_ex : ∃ xMin ∈ Ω, IsMinOn h Ω xMin) {lam : ℝ} (hlam : 0 < lam) :
    (∀ x₀ ∈ Ω, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x t)) t) ∧
      (∀ t ≥ 0, x t ∈ Ω) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        y 0 = x₀ →
        (∀ t ≥ 0, HasDerivAt y (projGradField Ω hne hclosed hconv h lam (y t)) t) →
        ∀ t ≥ 0, y t = x t)) ∧
    (∀ xStar ∈ Ω, IsMinOn h Ω xStar →
      ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Ω, ‖x₀ - xStar‖ < δ →
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), x 0 = x₀ →
          (∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x t)) t) →
          ∀ t ≥ 0, ‖x t - xStar‖ < ε) ∧
    (∀ x : ℝ → EuclideanSpace ℝ (Fin n), x 0 ∈ Ω →
      (∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hclosed hconv h lam (x t)) t) →
      ∃ xSol ∈ Ω, IsMinOn h Ω xSol ∧ Tendsto x atTop (nhds xSol)) :=
  ⟨fun _ hx₀ ↦ thm_invariant_part_ii_existsUnique hne hclosed hconv hh_grad hh_lip hh_conv
      hmin_ex hlam hx₀,
    fun _ hxStar_mem hxStar_min ↦ thm_invariant_part_ii_stable hne hclosed hconv hh_grad hh_conv
      hlam hxStar_mem hxStar_min,
    fun _ hx₀ hx_sol ↦ thm_invariant_part_ii_tendsto hne hclosed hconv hh_grad hh_lip hh_conv
      hmin_ex hlam hx₀ hx_sol⟩

/-- Specialization of `thm_invariant_part_ii` to compact convex constraint sets `Ω`, where a
constrained global minimizer exists automatically by continuity. -/
theorem thm_invariant_part_ii_of_isCompact {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hne : Ω.Nonempty) (hcomp : IsCompact Ω)
    (hconv : Convex ℝ Ω) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_grad : ∀ y, HasGradientAt h (gradient h y) y)
    (hh_lip : LocallyLipschitzOn Ω (gradient h)) (hh_conv : ConvexOn ℝ Ω h)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ x₀ ∈ Ω, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧
      (∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hcomp.isClosed hconv h lam (x t)) t) ∧
      (∀ t ≥ 0, x t ∈ Ω) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        y 0 = x₀ →
        (∀ t ≥ 0, HasDerivAt y (projGradField Ω hne hcomp.isClosed hconv h lam (y t)) t) →
        ∀ t ≥ 0, y t = x t)) ∧
    (∀ xStar ∈ Ω, IsMinOn h Ω xStar →
      ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Ω, ‖x₀ - xStar‖ < δ →
        ∀ x : ℝ → EuclideanSpace ℝ (Fin n), x 0 = x₀ →
          (∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hcomp.isClosed hconv h lam (x t)) t) →
          ∀ t ≥ 0, ‖x t - xStar‖ < ε) ∧
    (∀ x : ℝ → EuclideanSpace ℝ (Fin n), x 0 ∈ Ω →
      (∀ t ≥ 0, HasDerivAt x (projGradField Ω hne hcomp.isClosed hconv h lam (x t)) t) →
      ∃ xSol ∈ Ω, IsMinOn h Ω xSol ∧ Tendsto x atTop (nhds xSol)) :=
  thm_invariant_part_ii hne hcomp.isClosed hconv hh_grad hh_lip hh_conv
    (hcomp.exists_isMinOn hne
      (continuous_iff_continuousAt.mpr fun y ↦ (hh_grad y).continuousAt).continuousOn) hlam

end InvarianceAndConvergence

section Counterexamples

private lemma hasGradientAt_coord_zero {φ : ℝ → ℝ} {d : ℝ → ℝ}
    (hφ : ∀ r, HasDerivAt φ (d r) r) (y : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z 0))
      (d (y 0) • EuclideanSpace.single 0 1) y := by
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
      (d (y 0) • EuclideanSpace.single 0 1) =
      d (y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
    ext w; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [hasGradientAt_iff_hasFDerivAt, hdual]
  exact (hφ (y 0)).comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

private lemma hasGradientAt_and_eq {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ y, HasGradientAt h (g y) y) :
    (∀ y, HasGradientAt h (gradient h y) y) ∧ (∀ y, gradient h y = g y) :=
  ⟨fun y ↦ by rw [(hg y).gradient]; exact hg y, fun y ↦ (hg y).gradient⟩

/-- Counterexample 1 (nonconvex objective): on `Ω = [-1, 1] ⊆ ℝ¹` with `h(x) = -‖x‖² / 2` and
`lam = 1`, `∇h` is globally `1`-Lipschitz, yet the constant trajectory `x(t) ≡ 0` starts in `Ω`
and converges to `0`, which is a local maximum rather than a constrained minimizer of `h`. -/
theorem thm_invariant_counterexample_nonconvex :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
      (hconv : Convex ℝ Ω) (h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsCompact Ω ∧
      (∀ y, HasGradientAt h (gradient h y) y) ∧
      LipschitzWith 1 (gradient h) ∧
      x 0 ∈ Ω ∧
      (∀ t, HasDerivAt x (projGradField Ω hne hclosed hconv h 1 (x t)) t) ∧
      Tendsto x atTop (nhds 0) ∧
      ¬ IsMinOn h Ω 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hne : Ω.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -(1 / 2 : ℝ) * ‖y‖ ^ 2
  obtain ⟨hh_grad, hgrad_eq⟩ := hasGradientAt_and_eq (h := h) (g := fun y ↦ -y) fun y ↦ by
    have h1 := (hasGradientAt_half_norm_sq_sub 0 y).hasFDerivAt.neg
    rw [show (-fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z - 0‖ ^ 2) = h by
      ext z; simp [h], ← map_neg] at h1
    simpa using h1.hasGradientAt
  have hgrad_lip : LipschitzWith 1 (gradient h) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro y₁ y₂
    simp only [hgrad_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    rw [show -y₁ - -y₂ = -(y₁ - y₂) by abel, norm_neg]
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hx₀ : x 0 ∈ Ω := Metric.mem_closedBall_self zero_le_one
  have hx_sol : ∀ t, HasDerivAt x (projGradField Ω hne Metric.isClosed_closedBall
      (convex_closedBall 0 1) h 1 (x t)) t := fun t ↦ by
    rw [show projGradField Ω hne Metric.isClosed_closedBall (convex_closedBall 0 1) h 1 (x t) = 0 by
      simp [x, projGradField_def, hgrad_eq,
        GameTheory.hilbertProjection_eq_self hne Metric.isClosed_closedBall.isComplete
          (convex_closedBall 0 1) hx₀]]
    exact hasDerivAt_const t 0
  refine ⟨Ω, hne, Metric.isClosed_closedBall, convex_closedBall 0 1, h, x,
    isCompact_closedBall 0 1, hh_grad, hgrad_lip, hx₀, hx_sol, tendsto_const_nhds, fun hmin ↦ ?_⟩
  have he₀_norm : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    simp [PiLp.norm_single]
  have hle := hmin (Metric.mem_closedBall.mpr (by rw [dist_zero_right, he₀_norm]))
  norm_num [h, he₀_norm] at hle

/-- Counterexample 2 (no constrained minimizer): on `Ω = ℝ¹` with convex linear objective
`h(x) = x₀` and `lam = 1`, `∇h` is constant (`0`-Lipschitz), yet the solution `x(t) = -t e₀`
diverges linearly to infinity and does not converge. -/
theorem thm_invariant_counterexample_unbounded_linear :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
      (hconv : Convex ℝ Ω) (h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 1)),
      ConvexOn ℝ Ω h ∧
      (∀ y, HasGradientAt h (gradient h y) y) ∧
      LipschitzWith 0 (gradient h) ∧
      x 0 ∈ Ω ∧
      (∀ t, HasDerivAt x (projGradField Ω hne hclosed hconv h 1 (x t)) t) ∧
      Tendsto (fun t ↦ ‖x t‖) atTop atTop ∧
      ¬ ∃ xSol, Tendsto x atTop (nhds xSol) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0
  obtain ⟨hh_grad, hgrad_eq⟩ := hasGradientAt_and_eq (h := h) (g := fun _ ↦ e₀) fun y ↦ by
    simpa [h, e₀] using hasGradientAt_coord_zero (φ := id) (d := fun _ ↦ 1)
      (fun r ↦ hasDerivAt_id r) y
  have hgrad_lip : LipschitzWith 0 (gradient h) := by
    rw [LipschitzWith.zero_iff]; intro y₁ y₂; simp [hgrad_eq]
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (-t) • e₀
  have hx_sol : ∀ t, HasDerivAt x (projGradField Set.univ Set.univ_nonempty isClosed_univ
      convex_univ h 1 (x t)) t := fun t ↦ by
    rw [show projGradField Set.univ Set.univ_nonempty isClosed_univ convex_univ h 1 (x t) =
      (-1 : ℝ) • e₀ by simp [projGradField_def, hgrad_eq]]
    exact ((hasDerivAt_id t).neg).smul_const e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hnorm_lim : Tendsto (fun t ↦ ‖x t‖) atTop atTop :=
    tendsto_id.congr' ((Eventually.of_forall fun _ ↦ rfl : (fun t : ℝ ↦ t) =ᶠ[atTop] id).mp
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          simp [x, norm_smul, he₀_norm, abs_of_nonneg ht]))
  refine ⟨Set.univ, Set.univ_nonempty, isClosed_univ, convex_univ, h, x,
    ⟨convex_univ, fun y _ z _ a b _ _ _ ↦ by simp [h]⟩, hh_grad, hgrad_lip, Set.mem_univ _,
    hx_sol, hnorm_lim, fun ⟨xSol, hxSol⟩ ↦
      not_tendsto_atTop_of_tendsto_nhds hxSol.norm hnorm_lim⟩

/-- Counterexample 3 (nonconvex objective without minimizer — finite-time blowup despite `C^∞`
locally Lipschitz gradient): on `Ω = ℝ¹` with `h(x) = -x₀³ / 3` and `lam = 1`, `h` is smooth and
`gradient h` is locally Lipschitz everywhere, yet the trajectory `x(t) = (1 - t)⁻¹ e₀` starting at
`x(0) = e₀` blows up at `t = 1` and admits no global extension on `[0, ∞)`. -/
theorem thm_invariant_counterexample_finite_time_blowup :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 1))) (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
      (hconv : Convex ℝ Ω) (h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 1)),
      (∀ y, HasGradientAt h (gradient h y) y) ∧
      LocallyLipschitzOn Set.univ (gradient h) ∧
      x 0 ∈ Ω ∧
      (∀ t ∈ Iio 1, HasDerivAt x (projGradField Ω hne hclosed hconv h 1 (x t)) t) ∧
      Tendsto (fun t ↦ ‖x t‖) (nhdsWithin 1 (Iio 1)) atTop ∧
      ¬ ∃ y : ℝ → EuclideanSpace ℝ (Fin 1), y 0 = x 0 ∧
        ∀ t ≥ 0, HasDerivAt y (projGradField Ω hne hclosed hconv h 1 (y t)) t := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -(1 / 3 : ℝ) * (y 0) ^ 3
  obtain ⟨hh_grad, hgrad_eq⟩ := hasGradientAt_and_eq (h := h)
    (g := fun y ↦ (-(y 0) ^ 2) • e₀) fun y ↦ hasGradientAt_coord_zero
      (φ := fun r : ℝ ↦ -(1 / 3 : ℝ) * r ^ 3) (d := fun r : ℝ ↦ -r ^ 2)
      (fun r ↦ by convert ((hasDerivAt_pow 3 r).const_mul (-(1 / 3 : ℝ))) using 1; ring) y
  have hgrad_lip : LocallyLipschitzOn Set.univ (gradient h) := by
    refine locallyLipschitzOn_of_forall_ball Subset.rfl fun z _ ↦
      ⟨1, zero_lt_one, (2 * (|z 0| + 1)).toNNReal,
        lipschitzOnWith_iff_dist_le_mul.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have hcoord_bd : ∀ y ∈ Metric.ball z 1, |y 0| ≤ |z 0| + 1 := fun y hy ↦ by
      have h1 : |y 0 - z 0| ≤ ‖y - z‖ := by simpa using PiLp.norm_apply_le (y - z) (0 : Fin 1)
      have h2 : ‖y - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have h3 := abs_sub_abs_le_abs_sub (y 0) (z 0)
      linarith
    simp only [dist_eq_norm, hgrad_eq, ← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
      Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * (|z 0| + 1))]
    have hdiff_coord : |y₁ 0 - y₂ 0| ≤ ‖y₁ - y₂‖ := by
      simpa using PiLp.norm_apply_le (y₁ - y₂) (0 : Fin 1)
    rw [show |-(y₁ 0) ^ 2 - -(y₂ 0) ^ 2| = |y₁ 0 + y₂ 0| * |y₁ 0 - y₂ 0| by
      rw [← abs_neg (-(y₁ 0) ^ 2 - -(y₂ 0) ^ 2), ← abs_mul]; congr 1; ring]
    exact (mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (by linarith [hcoord_bd y₁ hy₁, hcoord_bd y₂ hy₂]))
      (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hdiff_coord (by positivity))
  have hproj_eq : ∀ y, projGradField Set.univ Set.univ_nonempty isClosed_univ convex_univ h 1 y =
      ((y 0) ^ 2) • e₀ := fun y ↦ by simp [projGradField_def, hgrad_eq]
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (1 - t)⁻¹ • e₀
  have hx_sol : ∀ t ∈ Iio 1, HasDerivAt x (projGradField Set.univ Set.univ_nonempty isClosed_univ
      convex_univ h 1 (x t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (-(-1) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).inv (sub_ne_zero.mpr ht.ne')
    rw [hproj_eq (x t), show x t 0 = (1 - t)⁻¹ by simp [x, e₀]]
    exact (h1.congr_deriv (by field_simp)).smul_const e₀
  have hblow : Tendsto (fun t ↦ ‖x t‖) (nhdsWithin 1 (Iio 1)) atTop := by
    have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (nhdsWithin 1 (Iio 1)) (nhdsWithin 0 (Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ 1 - t) (nhdsWithin 1 (Iio 1)) (nhds (1 - 1)) :=
          tendsto_const_nhds.sub continuousWithinAt_id
        rwa [sub_self] at h0
      · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.mpr ht
    refine (tendsto_inv_nhdsGT_zero.comp hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, x, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_inv]
    rw [abs_of_pos (sub_pos.mpr ht)]
  refine ⟨Set.univ, Set.univ_nonempty, isClosed_univ, convex_univ, h, x, hh_grad, hgrad_lip,
    Set.mem_univ _, hx_sol, hblow, fun ⟨y, hy0, hy_sol⟩ ↦ ?_⟩
  have hy_cont : ContinuousOn y (Icc 0 1) :=
    fun t ht ↦ (hy_sol t ht.1).continuousAt.continuousWithinAt
  obtain ⟨M_y, hM_y⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hy_cont.norm
  let M : ℝ := max M_y 0
  have hagree : ∀ t ∈ Ico (0 : ℝ) 1, y t = x t := fun t ht ↦ by
    let B : ℝ := max M (1 - t)⁻¹
    refine sub_eq_zero.mp <| TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (f := fun u ↦ y u - x u)
      (f' := fun u ↦ projGradField Set.univ Set.univ_nonempty isClosed_univ convex_univ h 1 (y u) -
        projGradField Set.univ Set.univ_nonempty isClosed_univ convex_univ h 1 (x u))
      (K := 2 * B) (a := 0) (b := t) (c := 0)
      (fun u hu ↦ ((hy_sol u hu.1).sub (hx_sol u (hu.2.trans_lt ht.2))).hasDerivWithinAt)
      (fun u hu ↦ ?_) (left_mem_Icc.mpr ht.1) (by simp [hy0]) t (right_mem_Icc.mpr ht.1)
    rw [hproj_eq (y u), hproj_eq (x u), ← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    have hyu_bd : |y u 0| ≤ B :=
      (by simpa using PiLp.norm_apply_le (y u) (0 : Fin 1) : |y u 0| ≤ ‖y u‖).trans
        ((hM_y (mem_image_of_mem _ ⟨hu.1, hu.2.trans ht.2.le⟩)).trans
          ((le_max_left M_y 0).trans (le_max_left M _)))
    have hxu_bd : |x u 0| ≤ B := by
      rw [show x u 0 = (1 - u)⁻¹ by simp [x, e₀],
        abs_of_pos (inv_pos.mpr (by linarith [hu.2, ht.2]))]
      exact (inv_anti₀ (sub_pos.mpr ht.2) (by linarith [hu.2])).trans (le_max_right M _)
    have hdiff_coord : |y u 0 - x u 0| ≤ ‖y u - x u‖ := by
      simpa using PiLp.norm_apply_le (y u - x u) (0 : Fin 1)
    rw [show |(y u 0) ^ 2 - (x u 0) ^ 2| = |y u 0 + x u 0| * |y u 0 - x u 0| by
      rw [← abs_mul]; congr 1; ring]
    exact (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hdiff_coord
        (by linarith [le_max_right M_y 0, le_max_left M (1 - t)⁻¹]))
  have hy_lim : Tendsto (fun t ↦ ‖y t‖) (nhdsWithin 1 (Iio 1)) (nhds ‖y 1‖) :=
    ((hy_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT_of_mem ⟨zero_lt_one, le_rfl⟩))).norm
  have hcongr : (fun t ↦ ‖y t‖) =ᶠ[nhdsWithin 1 (Iio 1)] (fun t ↦ ‖x t‖) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht; rw [hagree t ⟨ht.1.le, ht.2⟩]
  exact not_tendsto_atTop_of_tendsto_nhds (hy_lim.congr' hcongr) hblow

end Counterexamples

section SharedHelpers

/-- Sublevel sets `{y | f y ≤ M}` of a continuous convex function `f` with a strict global
minimizer `xStar` on `EuclideanSpace ℝ (Fin n)` are compact. -/
theorem isCompact_sublevel_of_convex_unique_min {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hmin : ∀ y, y ≠ xStar → f xStar < f y) (M : ℝ) :
    IsCompact {y | f y ≤ M} := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨isClosed_le hf_cont continuous_const, ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere xStar 1
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have eq_star : ∀ w : EuclideanSpace ℝ (Fin n), w = xStar := fun w ↦ by_contra fun hne ↦ by
      have hu : xStar + ‖w - xStar‖⁻¹ • (w - xStar) ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).ne']
      rw [hS_empty] at hu; exact hu
    exact Metric.isBounded_iff.mpr ⟨0, fun y _ z _ ↦ by simp [eq_star y, eq_star z]⟩
  · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      (isCompact_sphere xStar 1).exists_isMinOn hS_ne hf_cont.continuousOn
    set δ := f z₀ - f xStar
    have hδ : 0 < δ := sub_pos.mpr (hmin z₀ fun heq ↦ by
      have hnorm : dist z₀ xStar = 1 := Metric.mem_sphere.mp hz₀_mem; simp [heq] at hnorm)
    refine (Metric.isBounded_closedBall (x := xStar) (r := max 1 ((M - f xStar) / δ))).subset
      fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_cases hle1 : ‖y - xStar‖ ≤ 1
    · exact hle1.trans (le_max_left _ _)
    · push Not at hle1
      have hr_pos : 0 < ‖y - xStar‖ := zero_lt_one.trans hle1
      let t : ℝ := ‖y - xStar‖⁻¹; have ht_pos : 0 < t := inv_pos.mpr hr_pos
      let u : EuclideanSpace ℝ (Fin n) := (1 - t) • xStar + t • y
      have hfz₀ : f z₀ ≤ f u := hz₀_min (by
        rw [Metric.mem_sphere, dist_eq_norm,
          show u - xStar = t • (y - xStar) by dsimp [u]; rw [sub_smul, one_smul, smul_sub]; abel,
          norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact inv_mul_cancel₀ hr_pos.ne')
      have hconv_u : f u ≤ (1 - t) * f xStar + t * f y :=
        hf_conv.2 (Set.mem_univ xStar) (Set.mem_univ y)
          (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hle1).le) ht_pos.le (sub_add_cancel 1 t)
      have hfy : f y ≤ M := hy
      have hδ_le : δ ≤ t * (M - f xStar) := by
        have h1 : f xStar + δ ≤ f xStar + t * (f y - f xStar) := by dsimp [δ]; linarith
        linarith [mul_le_mul_of_nonneg_left (by linarith : f y - f xStar ≤ M - f xStar) ht_pos.le]
      refine (le_div_iff₀ hδ |>.mpr ?_).trans (le_max_right _ _)
      calc ‖y - xStar‖ * δ ≤ ‖y - xStar‖ * (t * (M - f xStar)) :=
            mul_le_mul_of_nonneg_left hδ_le hr_pos.le
        _ = (‖y - xStar‖ * t) * (M - f xStar) := by ring
        _ = M - f xStar := by rw [mul_inv_cancel₀ hr_pos.ne', one_mul]

/-- For a continuous convex function `f` with a strict global minimizer `xStar`, every ball
around `xStar` contains a sublevel set `{z | f z ≤ f xStar + η}` (`η > 0`), which in turn
contains a smaller ball around `xStar`. -/
theorem exists_sublevel_ball_of_convex_unique_min {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hmin : ∀ y, y ≠ xStar → f xStar < f y) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ δ > 0,
      (∀ y, ‖y - xStar‖ < δ → f y < f xStar + η) ∧
      (∀ z, f z ≤ f xStar + η → ‖z - xStar‖ < ε) := by
  let C : Set (EuclideanSpace ℝ (Fin n)) := {y | f y ≤ f xStar + 1} ∩ {y | ε ≤ ‖y - xStar‖}
  have hC_comp : IsCompact C :=
    (isCompact_sublevel_of_convex_unique_min hf_cont hf_conv hmin (f xStar + 1)).of_isClosed_subset
      ((isClosed_le hf_cont continuous_const).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
      Set.inter_subset_left
  obtain ⟨η, hη_pos, hη_sub⟩ : ∃ η > 0, ∀ z, f z ≤ f xStar + η → ‖z - xStar‖ < ε := by
    rcases C.eq_empty_or_nonempty with hC_empty | hC_ne
    · refine ⟨1, zero_lt_one, fun z hz ↦ by_contra fun hnot ↦ ?_⟩
      have hzC : z ∈ C := ⟨hz, not_lt.mp hnot⟩; rw [hC_empty] at hzC; exact hzC
    · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hC_comp.exists_isMinOn hC_ne hf_cont.continuousOn
      have hlt : f xStar < f z₀ := hmin z₀ fun heq ↦ by
        have hge : ε ≤ ‖z₀ - xStar‖ := hz₀_mem.2; simp [heq] at hge; linarith
      refine ⟨min 1 ((f z₀ - f xStar) / 2), lt_min zero_lt_one (by linarith), fun z hz ↦
        by_contra fun hnot ↦ ?_⟩
      have hle : f z₀ ≤ f z := hz₀_min
        ⟨hz.trans (by linarith [min_le_left 1 ((f z₀ - f xStar) / 2)]), not_lt.mp hnot⟩
      linarith [min_le_right 1 ((f z₀ - f xStar) / 2)]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt η hη_pos
  refine ⟨η, hη_pos, δ, hδ_pos, fun y hy ↦ ?_, hη_sub⟩
  have h1 := hδ (by simpa [dist_eq_norm] using hy); rw [Real.dist_eq] at h1
  linarith [(le_abs_self (f y - f xStar)).trans_lt h1]

/-- Integral bound `|w s - w r| ≤ C * ∫ u in r..s, |w u|` for a real-valued function continuous
on `[a, b]` whose interior derivative satisfies `|w' u| ≤ C * |w u|`. -/
theorem abs_sub_le_integral_of_hasDerivAt {w w' : ℝ → ℝ} {a b C : ℝ}
    (hw_cont : ContinuousOn w (Icc a b))
    (hw_deriv : ∀ u ∈ Ioo a b, HasDerivAt w (w' u) u)
    (hw'_int : IntervalIntegrable w' volume a b)
    (hbound : ∀ u ∈ Ioo a b, |w' u| ≤ C * |w u|) :
    ∀ r s, a ≤ r → r ≤ s → s ≤ b → |w s - w r| ≤ C * ∫ u in r..s, |w u| := by
  intro r s har hrs hsb
  have hsub : Icc r s ⊆ Icc a b := fun u hu ↦ ⟨har.trans hu.1, hu.2.trans hsb⟩
  have hsub_oo : Ioo r s ⊆ Ioo a b := fun u hu ↦ ⟨har.trans_lt hu.1, hu.2.trans_le hsb⟩
  have hint_rs : IntervalIntegrable w' volume r s :=
    hw'_int.mono_set (by rwa [uIcc_of_le (har.trans (hrs.trans hsb)), uIcc_of_le hrs])
  calc |w s - w r| = |∫ u in r..s, w' u| := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs (hw_cont.mono hsub)
          (fun u hu ↦ hw_deriv u (hsub_oo hu)) hint_rs]
    _ ≤ ∫ u in r..s, |w' u| := intervalIntegral.abs_integral_le_integral_abs hrs
    _ ≤ ∫ u in r..s, C * |w u| := intervalIntegral.integral_mono_on_of_le_Ioo hrs hint_rs.abs
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hrs).mpr
          ((hw_cont.mono hsub).abs.const_mul C).integrableOn_Icc)
        (fun u hu ↦ hbound u (hsub_oo hu))
    _ = C * ∫ u in r..s, |w u| := intervalIntegral.integral_const_mul _ _

/-- Backward Grönwall inequality and integral estimates for a continuous scalar function `w` on
`[a, b]` satisfying `|w s - w r| ≤ C * ∫ u in r..s, |w u|` for all `a ≤ r ≤ s ≤ b`. -/
theorem backward_gronwall_abs_bound {w : ℝ → ℝ} {a b C : ℝ}
    (hw_cont : ContinuousOn w (Icc a b)) (hC : 0 ≤ C)
    (hstep : ∀ r s, a ≤ r → r ≤ s → s ≤ b → |w s - w r| ≤ C * ∫ u in r..s, |w u|) :
    (∀ r ∈ Icc a b, ∀ s ∈ Icc r b, |w r| ≤ |w s| * Real.exp (C * (s - r))) ∧
    (w a ≠ 0 → ∀ t ∈ Icc a b, w t ≠ 0) ∧
    (∀ t ∈ Icc a b, |∫ u in a..t, w u| ≤ |w t| * ∫ u in a..t, Real.exp (C * (t - u))) := by
  have hback : ∀ r ∈ Icc a b, ∀ s ∈ Icc r b, |w r| ≤ |w s| * Real.exp (C * (s - r)) := by
    intro r hr s hs
    have has : a ≤ s := hr.1.trans hs.1
    let φ : ℝ → ℝ := fun u ↦ |w (s - u)|
    have hφ_cont : ContinuousOn φ (Icc 0 (s - a)) :=
      (hw_cont.comp (continuous_const.sub continuous_id).continuousOn
        (fun u hu ↦ ⟨by dsimp; linarith [hu.2], by dsimp; linarith [hu.1, hs.2]⟩)).abs
    have hφ_int : ∀ u ∈ Icc 0 (s - a), φ u ≤ |w s| + C * ∫ τ in (0 : ℝ)..u, φ τ := by
      intro u hu
      have h1 : |w (s - u)| - |w s| ≤ |w s - w (s - u)| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (w (s - u)) (w s)
      have h2 := hstep (s - u) s (by linarith [hu.2]) (by linarith [hu.1]) hs.2
      rw [← show ∫ τ in (0 : ℝ)..u, φ τ = ∫ v in (s - u)..s, |w v| by
        simpa [φ] using intervalIntegral.integral_comp_sub_left (fun v ↦ |w v|) s
          (a := 0) (b := u)] at h2
      dsimp only [φ]; linarith
    simpa [φ] using TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hC hφ_int (s - r)
      ⟨sub_nonneg.mpr hs.1, sub_le_sub_left hr.1 s⟩
  refine ⟨hback, fun hwa t ht hwt ↦ hwa (abs_nonpos_iff.mp (by
    simpa [hwt] using hback a ⟨le_rfl, ht.1.trans ht.2⟩ t ⟨ht.1, ht.2⟩)), fun t ht ↦ ?_⟩
  calc |∫ u in a..t, w u| ≤ ∫ u in a..t, |w u| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ u in a..t, |w t| * Real.exp (C * (t - u)) := intervalIntegral.integral_mono_on ht.1
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (hw_cont.mono (Icc_subset_Icc_right ht.2)).abs.integrableOn_Icc)
          ((by fun_prop : Continuous fun u ↦ |w t| * Real.exp (C * (t - u))).intervalIntegrable a t)
          (fun u hu ↦ hback u ⟨hu.1, hu.2.trans ht.2⟩ t ⟨hu.2, ht.2⟩)
      _ = |w t| * ∫ u in a..t, Real.exp (C * (t - u)) := intervalIntegral.integral_const_mul _ _

/-- Closed-form evaluation `∫ u in a..t, Real.exp (C * (t - u)) = (Real.exp (C * (t - a)) - 1) / C`
for `C ≠ 0`. -/
theorem integral_exp_mul_sub_eq_of_ne_zero {C : ℝ} (hC : C ≠ 0) (a t : ℝ) :
    ∫ u in a..t, Real.exp (C * (t - u)) = (Real.exp (C * (t - a)) - 1) / C := by
  rw [show ∫ u in a..t, Real.exp (C * (t - u)) = ∫ r in (0 : ℝ)..(t - a), Real.exp (C * r) by
    simpa [sub_self] using intervalIntegral.integral_comp_sub_left (fun r ↦ Real.exp (C * r)) t
      (a := a) (b := t),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ Real.exp (C * s) / C)
      (fun r _ ↦ (((Real.hasDerivAt_exp (C * r)).comp r
        ((hasDerivAt_id r).const_mul C)).div_const C).congr_deriv (by field_simp))
      ((by fun_prop : Continuous fun r : ℝ ↦ Real.exp (C * r)).intervalIntegrable 0 (t - a))]
  simp [sub_div]

/-- Closed-form evaluation `∫ u in a..t, Real.exp (C * (t - u)) = t - a` when `C = 0`. -/
theorem integral_exp_mul_sub_eq_of_zero {C : ℝ} (hC : C = 0) (a t : ℝ) :
    ∫ u in a..t, Real.exp (C * (t - u)) = t - a := by
  subst hC; simp [intervalIntegral.integral_const]

end SharedHelpers

end Papers.arxiv_2109_05356
