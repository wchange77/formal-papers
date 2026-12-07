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

public import Papers.arxiv_2109_05356.Preliminaries
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall

/-!
# Event-Triggered Coordination for Unconstrained Problems

This module formalizes the unconstrained network optimization problem, standing convexity and
regularity assumptions, decentralized event-triggered gradient descent scheme, and repaired
non-Zeno convergence analysis (with constructive trajectory existence, Remark 3 self-triggered
equivalence, and the Proposition 4.2 MIET counterexample formalized in
`Papers.arxiv_2109_05356.UnconstrainedExistence`):

1. **Separable + coupling objective and standing assumptions**: defines `separableCost`,
   `separableGrad`, `sublevelSet`, and `UnconstrainedAssumptions`, proves gradient, convexity,
   and continuity properties of the separable cost, and extracts a uniform Lipschitz constant for
   `gradient g` on `sublevelSet f g x₀` (`exists_lipschitz_const_sublevel`).
2. **Unconstrained event-triggered dynamics and trigger schedule**: defines `stageActive`,
   `ValidTriggerSchedule`, and `IsUnconstrainedEventTriggeredTrajectory` supporting both infinite
   trigger sequences (`K = none`) and finite termination (`K = some K₀`).
3. **Decentralized trigger stability and forward invariance**: proves stagewise persistence of
   zero/nonzero local residuals, the decentralized and centralized triggering error bounds,
   forward invariance and nestedness of sublevel sets, nonincrease of the composite objective, and
   Lyapunov stability of the unique minimizer (`prop_trigger_stage`, `prop_trigger`,
   `prop_trigger_lyapunov_stable`).
4. **Repaired non-Zeno minimum inter-event time and asymptotic convergence**: defines
   `unconstrainedHessBound` and `sharpUnconstrainedMIET`, establishes the sharp MIET lower bound
   `log(σ L_f / L_g + 1) / (lam L_f)` for `L_f > 0` (and `σ / (lam L_g)` for `L_f = 0`) when
   `L_g > 0`, shows no triggers fire when `L_g = 0`, and proves asymptotic convergence to `xStar`
   (`prop_zeno_miet`, `prop_zeno_convergence`, `prop_zeno`).

## Main declarations

- `separableCost`, `separableCost_def`, `separableGrad`, `separableGrad_def`,
  `separableGrad_apply`, `hasGradientAt_separableCost`, `gradient_separableCost`,
  `convexOn_separableCost`, `continuous_separableGrad`: separable objective and its gradient.
- `sublevelSet`, `sublevelSet_def`, `mem_sublevelSet_iff`, `UnconstrainedAssumptions`,
  `unconstrainedAssumptions_def`, `unconstrainedAssumptions_iff`,
  `exists_lipschitz_const_sublevel`: sublevel sets, standing assumptions, and Lipschitz extraction.
- `stageActive`, `stageActive_def`, `stageActive_iff`, `ValidTriggerSchedule`,
  `validTriggerSchedule_def`, `validTriggerSchedule_iff`,
  `IsUnconstrainedEventTriggeredTrajectory`, `isUnconstrainedEventTriggeredTrajectory_def`,
  `isUnconstrainedEventTriggeredTrajectory_iff`: unconstrained event-triggered trajectories.
- `prop_trigger_stage`, `prop_trigger`, `prop_trigger_lyapunov_stable`: decentralized trigger
  bounds, forward invariance of sublevel sets, objective nonincrease, and Lyapunov stability.
- `unconstrainedHessBound`, `unconstrainedHessBound_def`, `unconstrainedHessBound_nonneg`,
  `le_unconstrainedHessBound`, `exists_unconstrainedHessBound_sublevel`,
  `sharpUnconstrainedMIET`, `sharpUnconstrainedMIET_def`, `sharpUnconstrainedMIET_pos`,
  `prop_zeno_miet`, `prop_zeno_convergence`, `prop_zeno`: sharp minimum inter-event time and
  asymptotic convergence to `xStar`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2109.05356v1`, Sections III–IV):

- Section III (``, eq (7), Assumption 1): `separableCost`, `separableGrad`,
  `sublevelSet`, `UnconstrainedAssumptions`, `exists_lipschitz_const_sublevel`.
- Section IV (``, eqs (8)–(10)): `stageActive`, `ValidTriggerSchedule`,
  `IsUnconstrainedEventTriggeredTrajectory`.
- `` (decentralized trigger and stability): `prop_trigger_stage`,
  `prop_trigger`, `prop_trigger_lyapunov_stable`.
- `` (non-Zeno MIET and convergence): `unconstrainedHessBound`,
  `sharpUnconstrainedMIET`, `prop_zeno_miet`, `prop_zeno_convergence`, `prop_zeno`.

## Formalization Notes

In `main.tex` (`arXiv:2109.05356v1`), `` states
that the minimum inter-event time is lower bounded by
$\tau_{\mathrm{paper}} = \frac{1}{\lambda H} \log(\sigma \lambda H / L_g + 1) > 0$. In the
proof (eq (13), ``), differentiating $|x_i - x_i^k| / |z_i|$ along
$\dot{x}_i = -\lambda z_i$ drops
the factor $\lambda$ in the leading term, yielding the comparison ODE $\dot{y} = 1 + \lambda H y$
instead of $\dot{y} = \lambda + \lambda H y$. Consequently, $\tau_{\mathrm{paper}}$ contains an
extra factor of $\lambda$ inside the logarithm and overestimates the true minimum inter-event time
when $\lambda > 1$ (e.g., at $n = 1$, $f_0(r) = \frac{1}{2} r^2$, $g(x) = \frac{1}{2} x_0^2$,
$\lambda = 10$, $\sigma = \frac{1}{2}$, $L_g = 1$, $H = 1$, $x_0 = 1$, the first trigger occurs
at $t_1 = \frac{1}{10} \log(3/2) < \frac{1}{10} \log 6 = \tau_{\mathrm{paper}}$, formalized in
`Papers.arxiv_2109_05356.UnconstrainedExistence.prop_zeno_paper_formula_counterexample`). In
addition, when $H = 0$ (affine local costs), the expression divides by zero and is replaced by its
$H \to 0^+$ limit $\sigma / (\lambda L_g)$, and when $L_g = 0$ (affine coupling cost), no trigger
ever fires (`K = some 0`). Replacing $\tau_{\mathrm{paper}}$ with `sharpUnconstrainedMIET`
restores both the sharp lower bound and asymptotic convergence (`prop_zeno_miet`, `prop_zeno`).
-/

@[expose] public section

namespace Papers.arxiv_2109_05356

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section ProblemAndAssumptions

/-- Separable local cost `f(x) = ∑_{i=1}^n f_i(x_i)` formed from agent cost functions `f_i`. -/
def separableCost {n : ℕ} (f : Fin n → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, f i (x i)

/-- Definitional unfolding of `separableCost`. -/
lemma separableCost_def {n : ℕ} (f : Fin n → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    separableCost f x = ∑ i : Fin n, f i (x i) :=
  rfl

/-- Coordinatewise gradient vector `∇f(x) = (f_1'(x_1), ..., f_n'(x_n))` of `separableCost f`. -/
noncomputable def separableGrad {n : ℕ} (f : Fin n → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ deriv (f i) (x i))

/-- Definitional unfolding of `separableGrad`. -/
lemma separableGrad_def {n : ℕ} (f : Fin n → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    separableGrad f x = WithLp.toLp 2 (fun i ↦ deriv (f i) (x i)) :=
  rfl

/-- Coordinate evaluation of `separableGrad`. -/
@[simp, grind =]
lemma separableGrad_apply {n : ℕ} (f : Fin n → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    separableGrad f x i = deriv (f i) (x i) :=
  rfl

/-- `separableCost f` admits `separableGrad f x` as its Hilbert-space gradient at `x` whenever
each coordinate function `f i` is differentiable at `x i`. -/
theorem hasGradientAt_separableCost {n : ℕ} {f : Fin n → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    HasGradientAt (separableCost f) (separableGrad f x) x := by
  have hfn : (∑ i ∈ Finset.univ, fun y : EuclideanSpace ℝ (Fin n) ↦ f i (y i)) =
      separableCost f := by ext y; simp [separableCost_def]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (separableGrad f x) =
      ∑ i : Fin n, deriv (f i) (x i) • EuclideanSpace.proj (𝕜 := ℝ) i := by
    ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]
  rw [hasGradientAt_iff_hasFDerivAt, hdual, ← hfn]
  exact HasFDerivAt.sum fun i _ ↦ by
    simpa [Function.comp_def, smul_eq_mul] using
      (hf i).hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- Gradient of `separableCost f` at `x` when each `f i` is differentiable at `x i`. -/
theorem gradient_separableCost {n : ℕ} {f : Fin n → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ i, DifferentiableAt ℝ (f i) (x i)) :
    gradient (separableCost f) x = separableGrad f x :=
  (hasGradientAt_separableCost hf).gradient

/-- Convexity of `separableCost f` on `Set.univ` when each local cost `f i` is convex. -/
theorem convexOn_separableCost {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) : ConvexOn ℝ Set.univ (separableCost f) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [separableCost_def, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hf i).2 (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha hb hab⟩

/-- Continuity of `separableGrad f` when each derivative `deriv (f i)` is continuous. -/
theorem continuous_separableGrad {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, Continuous (deriv (f i))) : Continuous (separableGrad f) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun i ↦ (hf i).comp (PiLp.continuous_apply 2 _ i))

/-- Sublevel set `ℱ(x₀) = {y ∈ ℝ^n | f(y) + g(y) ≤ f(x₀) + g(x₀)}` of the composite objective. -/
def sublevelSet {n : ℕ} (f : Fin n → ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | separableCost f y + g y ≤ separableCost f x₀ + g x₀}

/-- Definitional unfolding of `sublevelSet`. -/
lemma sublevelSet_def {n : ℕ} (f : Fin n → ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    sublevelSet f g x₀ = {y | separableCost f y + g y ≤ separableCost f x₀ + g x₀} :=
  rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp, grind =]
lemma mem_sublevelSet_iff {n : ℕ} {f : Fin n → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} :
    y ∈ sublevelSet f g x₀ ↔ separableCost f y + g y ≤ separableCost f x₀ + g x₀ :=
  Iff.rfl

/-- Standing assumptions for unconstrained event-triggered optimization: local costs `f_i` are
convex and `C^2`, the coupling cost `g` is convex and `C^1` with locally Lipschitz gradient, and
the composite objective `f + g` has a unique global minimizer `xStar`. -/
def UnconstrainedAssumptions {n : ℕ} (f : Fin n → ℝ → ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ ConvexOn ℝ Set.univ g ∧ (∀ i, ContDiff ℝ 2 (f i)) ∧
  ContDiff ℝ 1 g ∧
  (∀ z, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (gradient g) (Metric.ball z r)) ∧
  (∀ y, y ≠ xStar → separableCost f xStar + g xStar < separableCost f y + g y)

/-- Definitional unfolding of `UnconstrainedAssumptions`. -/
lemma unconstrainedAssumptions_def {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    UnconstrainedAssumptions f g xStar =
      ((∀ i, ConvexOn ℝ Set.univ (f i)) ∧ ConvexOn ℝ Set.univ g ∧ (∀ i, ContDiff ℝ 2 (f i)) ∧
       ContDiff ℝ 1 g ∧
       (∀ z, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (gradient g) (Metric.ball z r)) ∧
       (∀ y, y ≠ xStar → separableCost f xStar + g xStar < separableCost f y + g y)) :=
  rfl

/-- Logical equivalence unfolding `UnconstrainedAssumptions`. -/
@[simp, grind =]
lemma unconstrainedAssumptions_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    UnconstrainedAssumptions f g xStar ↔
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ ConvexOn ℝ Set.univ g ∧ (∀ i, ContDiff ℝ 2 (f i)) ∧
      ContDiff ℝ 1 g ∧
      (∀ z, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (gradient g) (Metric.ball z r)) ∧
      (∀ y, y ≠ xStar → separableCost f xStar + g xStar < separableCost f y + g y) :=
  Iff.rfl

private lemma differentiable_local_of_assumptions {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) (i : Fin n) : Differentiable ℝ (f i) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (hA.2.2.1 i)).1

private lemma continuous_deriv_local_of_assumptions {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) (i : Fin n) : Continuous (deriv (f i)) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (hA.2.2.1 i)).2.2.continuous

private lemma differentiable_deriv_local_of_assumptions {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) (i : Fin n) : Differentiable ℝ (deriv (f i)) :=
  ((contDiff_succ_iff_deriv (n := 0)).mp ((contDiff_succ_iff_deriv (n := 1)).mp (hA.2.2.1 i)).2.2).1

private lemma continuous_second_deriv_local_of_assumptions {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) (i : Fin n) : Continuous (deriv (deriv (f i))) :=
  contDiff_zero.mp ((contDiff_succ_iff_deriv (n := 0)).mp
    ((contDiff_succ_iff_deriv (n := 1)).mp (hA.2.2.1 i)).2.2).2.2

private lemma second_deriv_nonneg_of_convexOn_contDiff2 {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hC2 : ContDiff ℝ 2 φ) (r : ℝ) :
    0 ≤ deriv (deriv φ) r := by
  have h1 := (contDiff_succ_iff_deriv (n := 1)).mp hC2
  have h2 := (contDiff_succ_iff_deriv (n := 0)).mp h1.2.2
  have hmono := hconv.monotoneOn_deriv fun x _ ↦ h1.1 x
  refine ge_of_tendsto
    (by simpa [smul_eq_mul] using (h2.1 r).hasDerivAt.tendsto_slope_zero_right) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_nonneg (inv_nonneg.mpr ht.le)
    (sub_nonneg.mpr (hmono (Set.mem_univ r) (Set.mem_univ (r + t)) (le_add_of_nonneg_right ht.le)))

private lemma differentiable_coupling_of_assumptions {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) : Differentiable ℝ g :=
  hA.2.2.2.1.differentiable one_ne_zero

private lemma continuous_gradient_coupling_of_assumptions {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) : Continuous (gradient g) :=
  continuous_iff_continuousAt.mpr fun z ↦
    let ⟨_, hr, _, hL⟩ := hA.2.2.2.2.1 z
    (hL.continuousOn z (Metric.mem_ball_self hr)).continuousAt (Metric.ball_mem_nhds z hr)

private lemma convexOn_objective_of_assumptions {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ separableCost f y + g y) :=
  (convexOn_separableCost hA.1).add hA.2.1

private lemma hasGradientAt_objective_of_assumptions {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) (y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ separableCost f z + g z)
      (separableGrad f y + gradient g y) y := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact ((hasGradientAt_separableCost fun i ↦
    differentiable_local_of_assumptions hA i (y i)).hasFDerivAt).add
    (differentiable_coupling_of_assumptions hA y).hasGradientAt.hasFDerivAt

private lemma continuous_objective_of_assumptions {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) :
    Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ separableCost f y + g y) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasGradientAt_objective_of_assumptions hA y).continuousAt

private lemma isCompact_sublevelSet_of_assumptions {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsCompact (sublevelSet f g x₀) :=
  isCompact_sublevel_of_convex_unique_min (continuous_objective_of_assumptions hA)
    (convexOn_objective_of_assumptions hA) hA.2.2.2.2.2 (separableCost f x₀ + g x₀)

/-- Under `UnconstrainedAssumptions`, for any initial point `x₀`, the coupling gradient
`gradient g` is uniformly Lipschitz on `sublevelSet f g x₀` with some positive constant
`L_g > 0`. -/
theorem exists_lipschitz_const_sublevel {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ L_g : ℝ, 0 < L_g ∧ LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g x₀) := by
  obtain ⟨L₀, hL₀⟩ := lipschitz_on_compact_of_locally_lipschitz
    (isCompact_sublevelSet_of_assumptions hA x₀) (Set.subset_univ _)
    (fun z _ ↦ let ⟨r, hr, L, hL⟩ := hA.2.2.2.2.1 z; ⟨r, hr, L, Set.subset_univ _, hL⟩)
  exact ⟨(L₀ : ℝ) + 1, add_pos_of_nonneg_of_pos L₀.2 zero_lt_one, hL₀.weaken
    (by have : ((L₀ : ℝ) + 1).toNNReal = L₀ + 1 := by ext; simp
        rw [this]; exact le_self_add)⟩

end ProblemAndAssumptions

section UnconstrainedDynamics

/-- Whether event stage `k` has a subsequent trigger under trigger horizon `K : Option ℕ`
(`K = none` means infinitely many triggers; `K = some K₀` means triggers stop at `t K₀`). -/
def stageActive (K : Option ℕ) (k : ℕ) : Prop :=
  match K with | none => True | some K₀ => k < K₀

/-- Definitional unfolding of `stageActive`. -/
lemma stageActive_def (K : Option ℕ) (k : ℕ) :
    stageActive K k = match K with | none => True | some K₀ => k < K₀ :=
  rfl

/-- Logical equivalence unfolding `stageActive`. -/
@[simp, grind =]
lemma stageActive_iff {K : Option ℕ} {k : ℕ} :
    stageActive K k ↔ match K with | none => True | some K₀ => k < K₀ :=
  Iff.rfl

/-- A trigger schedule `(t, K)` starts at `t 0 = 0`, is strictly increasing across active stages,
and freezes at `t K₀` for all `k ≥ K₀` when the trigger sequence terminates at `K = some K₀`. -/
def ValidTriggerSchedule (t : ℕ → ℝ) (K : Option ℕ) : Prop :=
  t 0 = 0 ∧ (∀ k, stageActive K k → t k < t (k + 1)) ∧ (∀ K₀, K = some K₀ → ∀ k ≥ K₀, t k = t K₀)

/-- Definitional unfolding of `ValidTriggerSchedule`. -/
lemma validTriggerSchedule_def (t : ℕ → ℝ) (K : Option ℕ) :
    ValidTriggerSchedule t K =
      (t 0 = 0 ∧ (∀ k, stageActive K k → t k < t (k + 1)) ∧
       (∀ K₀, K = some K₀ → ∀ k ≥ K₀, t k = t K₀)) :=
  rfl

/-- Logical equivalence unfolding `ValidTriggerSchedule`. -/
@[simp, grind =]
lemma validTriggerSchedule_iff {t : ℕ → ℝ} {K : Option ℕ} :
    ValidTriggerSchedule t K ↔
      t 0 = 0 ∧ (∀ k, stageActive K k → t k < t (k + 1)) ∧
      (∀ K₀, K = some K₀ → ∀ k ≥ K₀, t k = t K₀) :=
  Iff.rfl

private lemma validTriggerSchedule_mono {t : ℕ → ℝ} {K : Option ℕ}
    (ht : ValidTriggerSchedule t K) : Monotone t :=
  monotone_nat_of_le_succ fun k ↦ by
    cases hK : K with
    | none => exact (ht.2.1 k (by simp [hK])).le
    | some K₀ =>
        by_cases hk : k < K₀
        · exact (ht.2.1 k (by simp [hK, hk])).le
        · have hge : K₀ ≤ k := not_lt.mp hk
          rw [ht.2.2 K₀ hK k hge, ht.2.2 K₀ hK (k + 1) (hge.trans (Nat.le_succ k))]

private lemma validTriggerSchedule_nonneg {t : ℕ → ℝ} {K : Option ℕ}
    (ht : ValidTriggerSchedule t K) (k : ℕ) : 0 ≤ t k :=
  ht.1 ▸ validTriggerSchedule_mono ht (Nat.zero_le k)

/-- An unconstrained event-triggered trajectory `(x, t, K)` with step size `lam`, trigger
parameter `σ`, and Lipschitz constant `L_g`: `x` is continuous on `[0, ∞)`, `(t, K)` is a valid
trigger schedule, `x` solves the sample-and-hold gradient dynamics on each open stage interval, no
agent meets the nonzero triggering equality strictly inside any stage, and at least one agent
triggers at each `t (k + 1)` for active `k`. -/
def IsUnconstrainedEventTriggeredTrajectory {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (lam σ L_g : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) (K : Option ℕ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ ValidTriggerSchedule t K ∧
  (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)),
    HasDerivAt x (-lam • (separableGrad f (x s) + gradient g (x (t k)))) s) ∧
  (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀),
    HasDerivAt x (-lam • (separableGrad f (x s) + gradient g (x (t K₀)))) s) ∧
  (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)), ∀ i : Fin n,
    ¬ (L_g * |x s i - x (t k) i| = σ * |deriv (f i) (x s i) + gradient g (x (t k)) i| ∧
       σ * |deriv (f i) (x s i) + gradient g (x (t k)) i| ≠ 0)) ∧
  (∀ k, stageActive K k → ∃ i : Fin n,
    L_g * |x (t (k + 1)) i - x (t k) i| =
      σ * |deriv (f i) (x (t (k + 1)) i) + gradient g (x (t k)) i| ∧
    σ * |deriv (f i) (x (t (k + 1)) i) + gradient g (x (t k)) i| ≠ 0) ∧
  (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀), ∀ i : Fin n,
    ¬ (L_g * |x s i - x (t K₀) i| = σ * |deriv (f i) (x s i) + gradient g (x (t K₀)) i| ∧
       σ * |deriv (f i) (x s i) + gradient g (x (t K₀)) i| ≠ 0))

/-- Definitional unfolding of `IsUnconstrainedEventTriggeredTrajectory`. -/
lemma isUnconstrainedEventTriggeredTrajectory_def {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (lam σ L_g : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) (K : Option ℕ) :
    IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K =
      (ContinuousOn x (Set.Ici 0) ∧ ValidTriggerSchedule t K ∧
       (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)),
         HasDerivAt x (-lam • (separableGrad f (x s) + gradient g (x (t k)))) s) ∧
       (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀),
         HasDerivAt x (-lam • (separableGrad f (x s) + gradient g (x (t K₀)))) s) ∧
       (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)), ∀ i : Fin n,
         ¬ (L_g * |x s i - x (t k) i| = σ * |deriv (f i) (x s i) + gradient g (x (t k)) i| ∧
            σ * |deriv (f i) (x s i) + gradient g (x (t k)) i| ≠ 0)) ∧
       (∀ k, stageActive K k → ∃ i : Fin n,
         L_g * |x (t (k + 1)) i - x (t k) i| =
           σ * |deriv (f i) (x (t (k + 1)) i) + gradient g (x (t k)) i| ∧
         σ * |deriv (f i) (x (t (k + 1)) i) + gradient g (x (t k)) i| ≠ 0) ∧
       (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀), ∀ i : Fin n,
         ¬ (L_g * |x s i - x (t K₀) i| = σ * |deriv (f i) (x s i) + gradient g (x (t K₀)) i| ∧
            σ * |deriv (f i) (x s i) + gradient g (x (t K₀)) i| ≠ 0))) :=
  rfl

/-- Logical equivalence unfolding `IsUnconstrainedEventTriggeredTrajectory`. -/
@[simp, grind =]
lemma isUnconstrainedEventTriggeredTrajectory_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {lam σ L_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ} :
    IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K ↔
      ContinuousOn x (Set.Ici 0) ∧ ValidTriggerSchedule t K ∧
      (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)),
        HasDerivAt x (-lam • (separableGrad f (x s) + gradient g (x (t k)))) s) ∧
      (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀),
        HasDerivAt x (-lam • (separableGrad f (x s) + gradient g (x (t K₀)))) s) ∧
      (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)), ∀ i : Fin n,
        ¬ (L_g * |x s i - x (t k) i| = σ * |deriv (f i) (x s i) + gradient g (x (t k)) i| ∧
           σ * |deriv (f i) (x s i) + gradient g (x (t k)) i| ≠ 0)) ∧
      (∀ k, stageActive K k → ∃ i : Fin n,
        L_g * |x (t (k + 1)) i - x (t k) i| =
          σ * |deriv (f i) (x (t (k + 1)) i) + gradient g (x (t k)) i| ∧
        σ * |deriv (f i) (x (t (k + 1)) i) + gradient g (x (t k)) i| ≠ 0) ∧
      (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀), ∀ i : Fin n,
        ¬ (L_g * |x s i - x (t K₀) i| = σ * |deriv (f i) (x s i) + gradient g (x (t K₀)) i| ∧
           σ * |deriv (f i) (x s i) + gradient g (x (t K₀)) i| ≠ 0)) :=
  Iff.rfl

end UnconstrainedDynamics

section DecentralizedTrigger

private lemma stage_coord_hasDerivAt {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {lam a b s : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x_ref : EuclideanSpace ℝ (Fin n)}
    (hx_ode : ∀ u ∈ Ioo a b, HasDerivAt x (-lam • (separableGrad f (x u) + gradient g x_ref)) u)
    (hs : s ∈ Ioo a b) (i : Fin n) :
    HasDerivAt (fun u ↦ x u i) (-lam * (deriv (f i) (x s i) + gradient g x_ref i)) s := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hx_ode s hs)
  exact h1.congr_deriv (by simp [separableGrad_apply, mul_add])

private lemma stage_resid_hasDerivAt {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam a b s : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x_ref : EuclideanSpace ℝ (Fin n)}
    (hx_ode : ∀ u ∈ Ioo a b, HasDerivAt x (-lam • (separableGrad f (x u) + gradient g x_ref)) u)
    (hs : s ∈ Ioo a b) (i : Fin n) :
    HasDerivAt (fun u ↦ deriv (f i) (x u i) + gradient g x_ref i)
      (-lam * deriv (deriv (f i)) (x s i) * (deriv (f i) (x s i) + gradient g x_ref i)) s := by
  have hd := (differentiable_deriv_local_of_assumptions hA i (x s i)).hasDerivAt
  simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using
    (hd.comp s (stage_coord_hasDerivAt hx_ode hs i)).add_const (gradient g x_ref i)

private lemma stage_exists_hess_bound {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {a b : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx_cont : ContinuousOn x (Icc a b)) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc a b, deriv (deriv (f i)) (x u i) ≤ C := by
  have hcont : ContinuousOn (fun u ↦ deriv (deriv (f i)) (x u i)) (Icc a b) :=
    (continuous_second_deriv_local_of_assumptions hA i).comp_continuousOn
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hx_cont)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max M 0, le_max_right M 0, fun u hu ↦ ?_⟩
  exact (hM (mem_image_of_mem _ hu)).trans (le_max_left M 0)

private lemma stage_resid_gronwall {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam a b C : ℝ} (hlam : 0 < lam)
    (hab : a ≤ b) (hC : 0 ≤ C)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x_ref : EuclideanSpace ℝ (Fin n)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_ode : ∀ u ∈ Ioo a b, HasDerivAt x (-lam • (separableGrad f (x u) + gradient g x_ref)) u)
    (i : Fin n) (hC_bd : ∀ u ∈ Ioo a b, deriv (deriv (f i)) (x u i) ≤ C) :
    (∀ r s, a ≤ r → r ≤ s → s ≤ b →
      |(deriv (f i) (x s i) + gradient g x_ref i) - (deriv (f i) (x r i) + gradient g x_ref i)| ≤
        (lam * C) * ∫ u in r..s, |deriv (f i) (x u i) + gradient g x_ref i|) ∧
    (∀ s ∈ Icc a b,
      |deriv (f i) (x s i) + gradient g x_ref i| ≤
        |deriv (f i) (x a i) + gradient g x_ref i| * Real.exp ((lam * C) * (s - a))) ∧
    (deriv (f i) (x a i) + gradient g x_ref i = 0 →
      ∀ s ∈ Icc a b, x s i = x a i ∧ deriv (f i) (x s i) + gradient g x_ref i = 0) ∧
    (deriv (f i) (x a i) + gradient g x_ref i ≠ 0 →
      ∀ s ∈ Icc a b, deriv (f i) (x s i) + gradient g x_ref i ≠ 0) ∧
    (∀ t ∈ Icc a b,
      |∫ u in a..t, (deriv (f i) (x u i) + gradient g x_ref i)| ≤
        |deriv (f i) (x t i) + gradient g x_ref i| *
          ∫ u in a..t, Real.exp ((lam * C) * (t - u))) := by
  let w : ℝ → ℝ := fun u ↦ deriv (f i) (x u i) + gradient g x_ref i
  have hw_cont : ContinuousOn w (Icc a b) :=
    ((continuous_deriv_local_of_assumptions hA i).comp_continuousOn
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hx_cont)).add continuousOn_const
  let w' : ℝ → ℝ := fun u ↦ -lam * deriv (deriv (f i)) (x u i) * w u
  have hw'_cont : ContinuousOn w' (Icc a b) :=
    (continuousOn_const.mul ((continuous_second_deriv_local_of_assumptions hA i).comp_continuousOn
      ((PiLp.continuous_apply 2 _ i).comp_continuousOn hx_cont))).mul hw_cont
  have hbound : ∀ u ∈ Ioo a b, |w' u| ≤ (lam * C) * |w u| := fun u hu ↦ by
    have h2_nn := second_deriv_nonneg_of_convexOn_contDiff2 (hA.1 i) (hA.2.2.1 i) (x u i)
    rw [show |w' u| = lam * deriv (deriv (f i)) (x u i) * |w u| by
      simp only [w', abs_mul, abs_neg, abs_of_pos hlam, abs_of_nonneg h2_nn]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC_bd u hu) hlam.le) (abs_nonneg _)
  have hstep := abs_sub_le_integral_of_hasDerivAt hw_cont
    (fun u hu ↦ stage_resid_hasDerivAt hA hx_ode hu i)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hw'_cont.integrableOn_Icc) hbound
  have hbg := backward_gronwall_abs_bound hw_cont (mul_nonneg hlam.le hC) hstep
  have hfwd : ∀ s ∈ Icc a b, |w s| ≤ |w a| * Real.exp ((lam * C) * (s - a)) := fun s hs ↦
    TauCeti.le_mul_exp_of_le_add_mul_integral
      (hw_cont.mono (Icc_subset_Icc_right hs.2)).abs (mul_nonneg hlam.le hC)
      (fun u hu ↦ by
        have := abs_sub_abs_le_abs_sub (w u) (w a)
        linarith [hstep a u le_rfl hu.1 (hu.2.trans hs.2)]) s ⟨hs.1, le_rfl⟩
  refine ⟨hstep, hfwd, fun hwa s hs ↦ ?_, hbg.2.1, hbg.2.2⟩
  change w a = 0 at hwa
  have hw0 : ∀ u ∈ Icc a b, w u = 0 := fun u hu ↦ abs_nonpos_iff.mp (by simpa [hwa] using hfwd u hu)
  refine ⟨?_, hw0 s hs⟩
  have hx_i_cont : ContinuousOn (fun u ↦ x u i) (Icc a s) :=
    (PiLp.continuous_apply 2 _ i).comp_continuousOn (hx_cont.mono (Icc_subset_Icc_right hs.2))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hx_i_cont
    (fun u hu ↦ by
      have hu_ab : u ∈ Ioo a b := ⟨hu.1, hu.2.trans_le hs.2⟩
      simpa [w, hw0 u (Ioo_subset_Icc_self hu_ab)] using stage_coord_hasDerivAt hx_ode hu_ab i)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint; linarith

private lemma stage_interval_ivt_bounds {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_g a b : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hLg : 0 ≤ L_g) (hab : a < b)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x_ref : EuclideanSpace ℝ (Fin n)}
    (hx_a : x a = x_ref) (hx_cont : ContinuousOn x (Icc a b))
    (hx_ode : ∀ u ∈ Ioo a b, HasDerivAt x (-lam • (separableGrad f (x u) + gradient g x_ref)) u)
    (hx_notrig : ∀ u ∈ Ioo a b, ∀ i : Fin n,
      ¬ (L_g * |x u i - x_ref i| = σ * |deriv (f i) (x u i) + gradient g x_ref i| ∧
         σ * |deriv (f i) (x u i) + gradient g x_ref i| ≠ 0)) :
    (∀ i : Fin n, deriv (f i) (x_ref i) + gradient g x_ref i = 0 →
      ∀ s ∈ Icc a b, x s i = x_ref i ∧ deriv (f i) (x s i) + gradient g x_ref i = 0) ∧
    (∀ i : Fin n, deriv (f i) (x_ref i) + gradient g x_ref i ≠ 0 →
      ∀ s ∈ Icc a b, deriv (f i) (x s i) + gradient g x_ref i ≠ 0) ∧
    (∀ s ∈ Icc a b, ∀ i : Fin n,
      L_g * |x s i - x_ref i| ≤ σ * |deriv (f i) (x s i) + gradient g x_ref i|) ∧
    (∀ s ∈ Icc a b,
      L_g * ‖x s - x_ref‖ ≤ σ * ‖separableGrad f (x s) + gradient g x_ref‖) := by
  have hgron : ∀ i : Fin n,
      (deriv (f i) (x_ref i) + gradient g x_ref i = 0 →
        ∀ s ∈ Icc a b, x s i = x_ref i ∧ deriv (f i) (x s i) + gradient g x_ref i = 0) ∧
      (deriv (f i) (x_ref i) + gradient g x_ref i ≠ 0 →
        ∀ s ∈ Icc a b, deriv (f i) (x s i) + gradient g x_ref i ≠ 0) := fun i ↦ by
    obtain ⟨C, hC_nn, hC_bd⟩ := stage_exists_hess_bound hA hx_cont i
    have hg := stage_resid_gronwall hA hlam hab.le hC_nn hx_cont hx_ode i
      (fun u hu ↦ hC_bd u (Ioo_subset_Icc_self hu))
    rw [hx_a] at hg; exact ⟨hg.2.2.1, hg.2.2.2.1⟩
  have hcoord_le : ∀ s ∈ Icc a b, ∀ i : Fin n,
      L_g * |x s i - x_ref i| ≤ σ * |deriv (f i) (x s i) + gradient g x_ref i| := fun s hs i ↦ by
    by_cases h0 : deriv (f i) (x_ref i) + gradient g x_ref i = 0
    · obtain ⟨hxi, hzi⟩ := (hgron i).1 h0 s hs; rw [hzi, hxi]; simp
    · let φ : ℝ → ℝ :=
        fun u ↦ L_g * |x u i - x_ref i| - σ * |deriv (f i) (x u i) + gradient g x_ref i|
      have hφ_cont : ContinuousOn φ (Icc a b) :=
        (continuousOn_const.mul (((PiLp.continuous_apply 2 _ i).comp_continuousOn hx_cont).sub
          continuousOn_const).abs).sub (continuousOn_const.mul
            (((continuous_deriv_local_of_assumptions hA i).comp_continuousOn
              ((PiLp.continuous_apply 2 _ i).comp_continuousOn hx_cont)).add
              continuousOn_const).abs)
      have hφ_a : φ a < 0 := by
        have := mul_pos hσ_pos (abs_pos.mpr h0)
        simp only [φ, hx_a, sub_self, abs_zero, mul_zero, zero_sub]; linarith
      by_contra hnot; push Not at hnot
      have has : a < s := hs.1.eq_or_lt.elim (fun h ↦ by subst h; linarith) id
      obtain ⟨u, hu_mem, hu_zero⟩ := intermediate_value_Icc has.le
        (hφ_cont.mono (Icc_subset_Icc_right hs.2)) ⟨hφ_a.le, (sub_pos.mpr hnot).le⟩
      have hu_oo : u ∈ Ioo a b := ⟨hu_mem.1.eq_or_lt.elim (fun h ↦ by subst h; linarith) id,
        (hu_mem.2.eq_or_lt.elim (fun h ↦ by subst h; linarith) id).trans_le hs.2⟩
      exact hx_notrig u hu_oo i ⟨sub_eq_zero.mp hu_zero,
        mul_ne_zero hσ_pos.ne' (abs_ne_zero.mpr ((hgron i).2 h0 u (Ioo_subset_Icc_self hu_oo)))⟩
  refine ⟨fun i ↦ (hgron i).1, fun i ↦ (hgron i).2, hcoord_le, fun s hs ↦ ?_⟩
  have hsq : (L_g * ‖x s - x_ref‖) ^ 2 ≤ (σ * ‖separableGrad f (x s) + gradient g x_ref‖) ^ 2 := by
    rw [mul_pow, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [mul_pow, sq_abs, separableGrad_apply] using
        pow_le_pow_left₀ (mul_nonneg hLg (abs_nonneg _)) (hcoord_le s hs i) 2
  exact le_of_sq_le_sq hsq (mul_nonneg hσ_pos.le (norm_nonneg _))

private lemma objective_deriv_le_of_error_bound {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {lam θ : ℝ} (hlam : 0 < lam)
    {y x_ref : EuclideanSpace ℝ (Fin n)}
    (herr : ‖gradient g y - gradient g x_ref‖ ≤ θ * ‖separableGrad f y + gradient g x_ref‖) :
    inner ℝ (separableGrad f y + gradient g y) (-lam • (separableGrad f y + gradient g x_ref)) ≤
      -lam * (1 - θ) * ‖separableGrad f y + gradient g x_ref‖ ^ 2 := by
  set z := separableGrad f y + gradient g x_ref
  have hsplit : separableGrad f y + gradient g y = z + (gradient g y - gradient g x_ref) := by
    simp only [z]; abel
  have hcs : -(θ * ‖z‖ ^ 2) ≤ inner ℝ (gradient g y - gradient g x_ref) z := by
    have habs := abs_real_inner_le_norm (gradient g y - gradient g x_ref) z
    have hmul : ‖gradient g y - gradient g x_ref‖ * ‖z‖ ≤ θ * ‖z‖ ^ 2 := by
      nlinarith [norm_nonneg z]
    linarith [(neg_le.mp (abs_le.mp habs).1)]
  rw [hsplit, inner_smul_right, inner_add_left, real_inner_self_eq_norm_sq]; nlinarith

private lemma antitoneOn_obj_add_linear {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam a d c : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {x_ref : EuclideanSpace ℝ (Fin n)}
    (hx_cont : ContinuousOn x (Icc a d))
    (hx_ode : ∀ u ∈ Ioo a d, HasDerivAt x (-lam • (separableGrad f (x u) + gradient g x_ref)) u)
    (hnonpos : ∀ u ∈ Ioo a d,
      inner ℝ (separableGrad f (x u) + gradient g (x u))
        (-lam • (separableGrad f (x u) + gradient g x_ref)) + c ≤ 0) :
    AntitoneOn (fun u ↦ (separableCost f (x u) + g (x u)) + c * u) (Icc a d) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a d)
    (((continuous_objective_of_assumptions hA).comp_continuousOn hx_cont).add
      (continuousOn_const.mul continuousOn_id))
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      exact ((hasDerivAt_comp_gradient (hasGradientAt_objective_of_assumptions hA (x u))
        (hx_ode u hu)).add (by simpa using (hasDerivAt_id u).const_mul c)).hasDerivWithinAt)
    (fun u hu ↦ by rw [interior_Icc] at hu; exact hnonpos u hu)

private lemma stage_interval_sublevel_and_antitone {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_g a b : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hLg : 0 ≤ L_g) (hab : a < b)
    {x₀ x_ref : EuclideanSpace ℝ (Fin n)}
    (hx_ref_sub : x_ref ∈ sublevelSet f g x₀)
    (hLg_lip : LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g x₀))
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_a : x a = x_ref) (hx_cont : ContinuousOn x (Icc a b))
    (hx_ode : ∀ u ∈ Ioo a b, HasDerivAt x (-lam • (separableGrad f (x u) + gradient g x_ref)) u)
    (hx_notrig : ∀ u ∈ Ioo a b, ∀ i : Fin n,
      ¬ (L_g * |x u i - x_ref i| = σ * |deriv (f i) (x u i) + gradient g x_ref i| ∧
         σ * |deriv (f i) (x u i) + gradient g x_ref i| ≠ 0)) :
    (∀ s ∈ Icc a b, x s ∈ sublevelSet f g x₀) ∧
    AntitoneOn (fun s ↦ separableCost f (x s) + g (x s)) (Icc a b) := by
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ separableCost f y + g y
  let z : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ separableGrad f (x u) + gradient g x_ref
  obtain ⟨hzero, hnonzero, _, hcent⟩ :=
    stage_interval_ivt_bounds hA hlam hσ_pos hLg hab hx_a hx_cont hx_ode hx_notrig
  by_cases hstar : x_ref = xStar
  · have hgrad_star : separableGrad f xStar + gradient g xStar = 0 := by
      have hneg := inner_gradient_nonneg_of_isMinOn convex_univ
        (hasGradientAt_objective_of_assumptions hA xStar) (Set.mem_univ xStar)
        (fun y _ ↦ if hy : y = xStar then hy ▸ le_rfl else (hA.2.2.2.2.2 y hy).le)
        (xStar - (separableGrad f xStar + gradient g xStar)) (Set.mem_univ _)
      rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq] at hneg
      exact norm_le_zero_iff.mp
        (by nlinarith [sq_nonneg ‖separableGrad f xStar + gradient g xStar‖])
    have hx_eq : ∀ s ∈ Icc a b, x s = x_ref := fun s hs ↦ by
      ext i; exact (hzero i (by
        have := congr_fun (congr_arg WithLp.ofLp hgrad_star) i
        simpa [hstar, separableGrad_apply] using this) s hs).1
    exact ⟨fun s hs ↦ by simpa [hx_eq s hs] using hx_ref_sub,
      fun r hr s hs _ ↦ by simp [hx_eq r hr, hx_eq s hs]⟩
  · have hex_i₀ : ∃ i₀ : Fin n, deriv (f i₀) (x_ref i₀) + gradient g x_ref i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hg_star := inner_gradient_le_sub_of_convexOn (convexOn_objective_of_assumptions hA)
        (hasGradientAt_objective_of_assumptions hA x_ref) (Set.mem_univ x_ref) (Set.mem_univ xStar)
      have hz0 : separableGrad f x_ref + gradient g x_ref = 0 := by
        ext i; simpa [separableGrad_apply] using hall i
      rw [hz0, inner_zero_left] at hg_star; linarith [hA.2.2.2.2.2 x_ref hstar]
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    have hz_pos : ∀ u ∈ Icc a b, 0 < ‖z u‖ := fun u hu ↦
      norm_pos_iff.mpr fun h0 ↦ hnonzero i₀ hi₀ u hu (by
        have := congr_fun (congr_arg WithLp.ofLp h0) i₀; simpa [z, separableGrad_apply] using this)
    have hz_cont : ContinuousOn z (Icc a b) :=
      ((continuous_separableGrad fun i ↦
        continuous_deriv_local_of_assumptions hA i).comp_continuousOn hx_cont).add
        continuousOn_const
    obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hz_cont.norm
    set z_min := ‖z u_min‖
    have hz_min_pos : 0 < z_min := hz_pos u_min hu_min_mem
    have hh_cont : ContinuousOn (fun u ↦ h (x u)) (Icc a b) :=
      (continuous_objective_of_assumptions hA).comp_continuousOn hx_cont
    let ψ : ℝ → ℝ := fun u ↦ ‖gradient g (x u) - gradient g x_ref‖ - (1 / 2) * ‖z u‖
    have hψ_cont : ContinuousOn ψ (Icc a b) :=
      (((continuous_gradient_coupling_of_assumptions hA).comp_continuousOn hx_cont).sub
        continuousOn_const).norm.sub (continuousOn_const.mul hz_cont.norm)
    have hψ_a : ψ a < 0 := by
      have := hz_pos a (left_mem_Icc.mpr hab.le)
      simp only [ψ, hx_a, sub_self, norm_zero, zero_sub]; linarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp
      (hψ_cont a (left_mem_Icc.mpr hab.le)) (-ψ a) (neg_pos.mpr hψ_a)
    let δ : ℝ := min ((b - a) / 2) (δ₁ / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (half_pos hδ₁_pos)
    have hδ_le_ba : a + δ ≤ b := by
      have := min_le_left ((b - a) / 2) (δ₁ / 2); dsimp only [δ]; linarith
    have hseg_strict : (∀ u ∈ Icc a (a + δ), h (x u) ≤ h x_ref) ∧ h (x (a + δ)) < h x_ref := by
      let c : ℝ := lam * (1 / 2) * z_min ^ 2
      have hc_pos : 0 < c := by positivity
      have hanti_c := antitoneOn_obj_add_linear hA (c := c)
        (hx_cont.mono (Icc_subset_Icc_right hδ_le_ba))
        (fun u hu ↦ hx_ode u ⟨hu.1, hu.2.trans_le hδ_le_ba⟩)
        (fun u hu ↦ by
          have hu_ab : u ∈ Ioo a b := ⟨hu.1, hu.2.trans_le hδ_le_ba⟩
          have hclose := hδ₁ (Ioo_subset_Icc_self hu_ab) (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
            have := min_le_right ((b - a) / 2) (δ₁ / 2); linarith [hu.2])
          rw [Real.dist_eq] at hclose
          have he_norm : ‖gradient g (x u) - gradient g x_ref‖ ≤ (1 / 2) * ‖z u‖ := by
            have := (abs_lt.mp hclose).2; dsimp only [ψ] at this; linarith
          have hderiv_le := objective_deriv_le_of_error_bound hlam he_norm
          have hzu_lb := pow_le_pow_left₀ hz_min_pos.le (hu_min (Ioo_subset_Icc_self hu_ab)) 2
          dsimp only [c, z]; nlinarith)
      exact ⟨fun u hu ↦ by
          have hle := hanti_c (left_mem_Icc.mpr (by linarith)) hu hu.1
          dsimp only at hle; rw [hx_a] at hle; nlinarith [hu.1],
        by have hle := hanti_c (left_mem_Icc.mpr (by linarith))
            (right_mem_Icc.mpr (by linarith)) (by linarith)
           dsimp only at hle; rw [hx_a] at hle; nlinarith⟩
    have hanti_sub : ∀ c : ℝ, c ≤ b → (∀ u ∈ Icc a c, x u ∈ sublevelSet f g x₀) →
        AntitoneOn (fun u ↦ h (x u)) (Icc a c) := fun c hcb hc_sub ↦ by
      simpa using antitoneOn_obj_add_linear hA (c := 0) (hx_cont.mono (Icc_subset_Icc_right hcb))
        (fun u hu ↦ hx_ode u ⟨hu.1, hu.2.trans_le hcb⟩)
        (fun u hu ↦ by
          have he_lip : ‖gradient g (x u) - gradient g x_ref‖ ≤ L_g * ‖x u - x_ref‖ := by
            simpa [dist_eq_norm, Real.coe_toNNReal L_g hLg] using
              hLg_lip.dist_le_mul (x u) (hc_sub u (Ioo_subset_Icc_self hu)) x_ref hx_ref_sub
          simpa using (objective_deriv_le_of_error_bound hlam
            (he_lip.trans (hcent u ⟨hu.1.le, hu.2.le.trans hcb⟩))).trans
            (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
              (sub_nonneg.mpr hσ_lt.le)) (sq_nonneg _)))
    have hx_sub_all : ∀ s ∈ Icc a b, x s ∈ sublevelSet f g x₀ := fun s hs ↦ by
      by_contra hnot
      have hgt : h x₀ < h (x s) := lt_of_not_ge hnot
      let S : Set ℝ := {u ∈ Icc a b | h x₀ < h (x u)}
      have hS_ne : S.Nonempty := ⟨s, ⟨hs, hgt⟩⟩
      have hS_bdd : BddBelow S := ⟨a, fun _ hu ↦ hu.1.1⟩
      set m := sInf S
      have hm_ge_δ : a + δ ≤ m := le_csInf hS_ne fun u hu ↦ by
        by_contra hlt_δ; push Not at hlt_δ
        exact not_lt_of_ge ((hseg_strict.1 u ⟨hu.1.1, hlt_δ.le⟩).trans hx_ref_sub) hu.2
      have hm_le_b : m ≤ b := (csInf_le hS_bdd (a := s) ⟨hs, hgt⟩).trans hs.2
      have hcont_m := Metric.continuousWithinAt_iff.mp (hh_cont m ⟨by linarith, hm_le_b⟩)
      have hm_le_x₀ : h (x m) ≤ h x₀ := by
        by_contra hm_gt; push Not at hm_gt
        obtain ⟨η, hη_pos, hη⟩ := hcont_m (h (x m) - h x₀) (sub_pos.mpr hm_gt)
        let u₀ := max a (m - η / 2)
        have hu₀_lt : u₀ < m := max_lt (by linarith) (by linarith)
        have hu₀_mem : u₀ ∈ Icc a b := ⟨le_max_left _ _, hu₀_lt.le.trans hm_le_b⟩
        have hc := hη hu₀_mem (by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu₀_lt.le)]
          linarith [le_max_right a (m - η / 2)])
        rw [Real.dist_eq] at hc
        exact not_lt_of_ge (csInf_le hS_bdd ⟨hu₀_mem, by linarith [(abs_lt.mp hc).1]⟩) hu₀_lt
      have hm_lt_x₀ : h (x m) < h x₀ :=
        (hanti_sub m hm_le_b (fun u hu ↦ hu.2.eq_or_lt.elim (fun heq ↦ heq ▸ hm_le_x₀)
          fun hlt_m ↦ by
            by_contra hu_not
            exact not_lt_of_ge
              (csInf_le hS_bdd ⟨⟨hu.1, hu.2.trans hm_le_b⟩, lt_of_not_ge hu_not⟩) hlt_m)
          ⟨by linarith, hm_ge_δ⟩ (right_mem_Icc.mpr (by linarith)) hm_ge_δ).trans_lt
          (hseg_strict.2.trans_le hx_ref_sub)
      obtain ⟨η, hη_pos, hη⟩ := hcont_m (h x₀ - h (x m)) (sub_pos.mpr hm_lt_x₀)
      obtain ⟨u₁, hu₁_S, hu₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : m < m + η / 2)
      have hc := hη hu₁_S.1 (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd hu₁_S))]; linarith)
      rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).2, hu₁_S.2]
    exact ⟨hx_sub_all, hanti_sub b le_rfl hx_sub_all⟩

/-- Single-segment sublevel invariance and decentralized triggering bounds for any curve `γ`
solving the sample-and-hold gradient dynamics on `(a, b)` without triggering. -/
theorem stage_segment_sublevel_invariant {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_g a b : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hLg : 0 ≤ L_g) (hab : a < b)
    {x₀ x_ref : EuclideanSpace ℝ (Fin n)}
    (hx_ref_sub : x_ref ∈ sublevelSet f g x₀)
    (hLg_lip : LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g x₀))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ_a : γ a = x_ref) (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_ode : ∀ u ∈ Ioo a b, HasDerivAt γ (-lam • (separableGrad f (γ u) + gradient g x_ref)) u)
    (hγ_notrig : ∀ u ∈ Ioo a b, ∀ i : Fin n,
      ¬ (L_g * |γ u i - x_ref i| = σ * |deriv (f i) (γ u i) + gradient g x_ref i| ∧
         σ * |deriv (f i) (γ u i) + gradient g x_ref i| ≠ 0)) :
    (∀ s ∈ Icc a b, γ s ∈ sublevelSet f g x₀) ∧
    (∀ s ∈ Icc a b, ∀ i : Fin n,
      L_g * |γ s i - x_ref i| ≤ σ * |deriv (f i) (γ s i) + gradient g x_ref i|) ∧
    (∀ i : Fin n, deriv (f i) (x_ref i) + gradient g x_ref i = 0 →
      ∀ s ∈ Icc a b, γ s i = x_ref i ∧ deriv (f i) (γ s i) + gradient g x_ref i = 0) ∧
    (∀ i : Fin n, deriv (f i) (x_ref i) + gradient g x_ref i ≠ 0 →
      ∀ s ∈ Icc a b, deriv (f i) (γ s i) + gradient g x_ref i ≠ 0) :=
  let ⟨hz, hnz, hcoord, _⟩ :=
    stage_interval_ivt_bounds hA hlam hσ_pos hLg hab hγ_a hγ_cont hγ_ode hγ_notrig
  let ⟨hsub, _⟩ :=
    stage_interval_sublevel_and_antitone hA hlam hσ_pos hσ_lt hLg hab hx_ref_sub hLg_lip
      hγ_a hγ_cont hγ_ode hγ_notrig
  ⟨hsub, hcoord, hz, hnz⟩

/-- Stagewise decentralized trigger analysis on an active stage `[t k, t (k + 1)]`: local
residuals equal to zero remain zero with constant coordinate `x s i = x (t k) i`, nonzero local
residuals remain nonzero throughout the stage, both the decentralized componentwise bound and the
centralized error bound hold on `[t k, t (k + 1)]`, and when `x (t k) ∈ sublevelSet f g (x 0)`,
the trajectory stays in `sublevelSet f g (x 0)` with nonincreasing objective `f + g`. -/
theorem prop_trigger_stage {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_g : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hLg : 0 ≤ L_g)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (htraj : IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K)
    {k : ℕ} (hk : stageActive K k) :
    (∀ i : Fin n, deriv (f i) (x (t k) i) + gradient g (x (t k)) i = 0 →
      ∀ s ∈ Icc (t k) (t (k + 1)),
        x s i = x (t k) i ∧ deriv (f i) (x s i) + gradient g (x (t k)) i = 0) ∧
    (∀ i : Fin n, deriv (f i) (x (t k) i) + gradient g (x (t k)) i ≠ 0 →
      ∀ s ∈ Icc (t k) (t (k + 1)),
        deriv (f i) (x s i) + gradient g (x (t k)) i ≠ 0) ∧
    (∀ s ∈ Icc (t k) (t (k + 1)), ∀ i : Fin n,
      L_g * |x s i - x (t k) i| ≤ σ * |deriv (f i) (x s i) + gradient g (x (t k)) i|) ∧
    (∀ s ∈ Icc (t k) (t (k + 1)),
      L_g * ‖x s - x (t k)‖ ≤ σ * ‖separableGrad f (x s) + gradient g (x (t k))‖) ∧
    (LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g (x 0)) →
      x (t k) ∈ sublevelSet f g (x 0) →
        (∀ s ∈ Icc (t k) (t (k + 1)), x s ∈ sublevelSet f g (x 0)) ∧
        sublevelSet f g (x (t (k + 1))) ⊆ sublevelSet f g (x (t k)) ∧
        AntitoneOn (fun s ↦ separableCost f (x s) + g (x s)) (Icc (t k) (t (k + 1)))) := by
  have htk_lt := htraj.2.1.2.1 k hk
  have hx_cont : ContinuousOn x (Icc (t k) (t (k + 1))) :=
    htraj.1.mono fun s hs ↦ (validTriggerSchedule_nonneg htraj.2.1 k).trans hs.1
  have hivt := stage_interval_ivt_bounds hA hlam hσ_pos hLg htk_lt rfl hx_cont
    (htraj.2.2.1 k hk) (htraj.2.2.2.2.1 k hk)
  refine ⟨hivt.1, hivt.2.1, hivt.2.2.1, hivt.2.2.2, fun hLg_lip hxk_sub ↦ ?_⟩
  obtain ⟨hsub, hanti⟩ := stage_interval_sublevel_and_antitone hA hlam hσ_pos hσ_lt hLg
    htk_lt hxk_sub hLg_lip rfl hx_cont (htraj.2.2.1 k hk) (htraj.2.2.2.2.1 k hk)
  exact ⟨hsub, fun y hy ↦ (mem_sublevelSet_iff.mp hy).trans
    (hanti (left_mem_Icc.mpr htk_lt.le) (right_mem_Icc.mpr htk_lt.le) htk_lt.le), hanti⟩

/-- Terminal-stage decentralized trigger analysis on `[t K₀, ∞)` when `K = some K₀`. -/
theorem prop_trigger_terminal_stage {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_g : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hLg : 0 ≤ L_g)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (htraj : IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K)
    {K₀ : ℕ} (hK : K = some K₀) :
    (∀ i : Fin n, deriv (f i) (x (t K₀) i) + gradient g (x (t K₀)) i = 0 →
      ∀ s ∈ Ici (t K₀),
        x s i = x (t K₀) i ∧ deriv (f i) (x s i) + gradient g (x (t K₀)) i = 0) ∧
    (∀ i : Fin n, deriv (f i) (x (t K₀) i) + gradient g (x (t K₀)) i ≠ 0 →
      ∀ s ∈ Ici (t K₀),
        deriv (f i) (x s i) + gradient g (x (t K₀)) i ≠ 0) ∧
    (∀ s ∈ Ici (t K₀), ∀ i : Fin n,
      L_g * |x s i - x (t K₀) i| ≤ σ * |deriv (f i) (x s i) + gradient g (x (t K₀)) i|) ∧
    (∀ s ∈ Ici (t K₀),
      L_g * ‖x s - x (t K₀)‖ ≤ σ * ‖separableGrad f (x s) + gradient g (x (t K₀))‖) ∧
    (LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g (x 0)) →
      x (t K₀) ∈ sublevelSet f g (x 0) →
        (∀ s ∈ Ici (t K₀), x s ∈ sublevelSet f g (x 0)) ∧
        AntitoneOn (fun s ↦ separableCost f (x s) + g (x s)) (Ici (t K₀))) := by
  have hcont (b : ℝ) : ContinuousOn x (Icc (t K₀) b) :=
    htraj.1.mono fun s hs ↦ (validTriggerSchedule_nonneg htraj.2.1 K₀).trans hs.1
  have hivt (s : ℝ) (_ : t K₀ ≤ s) := stage_interval_ivt_bounds hA hlam hσ_pos hLg
    (a := t K₀) (b := s + 1) (by linarith) rfl (hcont (s + 1))
    (fun u hu ↦ htraj.2.2.2.1 K₀ hK u hu.1) (fun u hu ↦ htraj.2.2.2.2.2.2 K₀ hK u hu.1)
  refine ⟨fun i hi s hs ↦ (hivt s hs).1 i hi s ⟨hs, by linarith⟩,
    fun i hi s hs ↦ (hivt s hs).2.1 i hi s ⟨hs, by linarith⟩,
    fun s hs i ↦ (hivt s hs).2.2.1 s ⟨hs, by linarith⟩ i,
    fun s hs ↦ (hivt s hs).2.2.2 s ⟨hs, by linarith⟩,
    fun hLg_lip hxk_sub ↦ ?_⟩
  have hsub_anti (s : ℝ) (hs : t K₀ ≤ s) :=
    stage_interval_sublevel_and_antitone hA hlam hσ_pos hσ_lt hLg (a := t K₀) (b := s + 1)
      (x₀ := x 0) (by linarith) hxk_sub hLg_lip rfl (hcont (s + 1))
      (fun u hu ↦ htraj.2.2.2.1 K₀ hK u hu.1) (fun u hu ↦ htraj.2.2.2.2.2.2 K₀ hK u hu.1)
  exact ⟨fun s hs ↦ (hsub_anti s hs).1 s ⟨hs, by linarith⟩,
    fun r hr s hs hrs ↦ (hsub_anti s hs).2 ⟨hr, hrs.trans (by linarith)⟩ ⟨hs, by linarith⟩ hrs⟩

private lemma antitoneOn_Ici_zero_of_stages {t : ℕ → ℝ} {K : Option ℕ}
    (ht : ValidTriggerSchedule t K) (φ : ℝ → ℝ)
    (hstage : ∀ k, stageActive K k → AntitoneOn φ (Icc (t k) (t (k + 1))))
    (htail : ∀ K₀, K = some K₀ → AntitoneOn φ (Ici (t K₀)))
    (hcov : ∀ s ≥ 0, (∃ k, stageActive K k ∧ s ∈ Icc (t k) (t (k + 1))) ∨
      (∃ K₀, K = some K₀ ∧ s ∈ Ici (t K₀))) :
    AntitoneOn φ (Ici 0) := by
  have htk : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → (∀ j < k₂, stageActive K j) → φ (t k₂) ≤ φ (t k₁) := by
    intro k₁ k₂ hle hact
    induction hle with
    | refl => exact le_rfl
    | @step m hm ih =>
        have hm_act := hact m (Nat.lt_succ_self m)
        exact ((hstage m hm_act) (left_mem_Icc.mpr (ht.2.1 m hm_act).le)
          (right_mem_Icc.mpr (ht.2.1 m hm_act).le) (ht.2.1 m hm_act).le).trans
          (ih fun j hj ↦ hact j (hj.trans (Nat.lt_succ_self m)))
  intro r hr s hs hrs
  rcases hcov s hs with ⟨k₂, hk₂, hs_mem⟩ | ⟨K₀, hK, hs_mem⟩
  · rcases hcov r hr with ⟨k₁, hk₁, hr_mem⟩ | ⟨K₀, hK, hr_mem⟩
    · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact ((hstage k₂ hk₂) (left_mem_Icc.mpr (ht.2.1 k₂ hk₂).le) hs_mem hs_mem.1).trans
          ((htk (k₁ + 1) k₂ hlt fun j hj ↦ by
            cases hK : K with
            | none => simp
            | some K₀ => simp only [stageActive_iff, hK] at hk₂ ⊢; omega).trans
            ((hstage k₁ hk₁) hr_mem (right_mem_Icc.mpr (ht.2.1 k₁ hk₁).le) hr_mem.2))
      · exact hstage k₁ hk₁ hr_mem hs_mem hrs
      · exact (le_antisymm hrs
          (hs_mem.2.trans ((validTriggerSchedule_mono ht hgt).trans hr_mem.1))) ▸ le_rfl
    · exact (le_antisymm hrs (hs_mem.2.trans ((validTriggerSchedule_mono ht
        (by simpa [stageActive_iff, hK] using hk₂ : k₂ < K₀)).trans hr_mem))) ▸ le_rfl
  · by_cases hr_ge : t K₀ ≤ r
    · exact htail K₀ hK hr_ge hs_mem hrs
    · push Not at hr_ge
      rcases hcov r hr with ⟨k₁, hk₁, hr_mem⟩ | ⟨K₁, hK₁, hr_mem⟩
      · exact ((htail K₀ hK) le_rfl hs_mem hs_mem).trans
          ((htk (k₁ + 1) K₀ (by simpa [stageActive_iff, hK] using hk₁)
            fun j hj ↦ by simp only [stageActive_iff, hK, hj]).trans
            ((hstage k₁ hk₁) hr_mem (right_mem_Icc.mpr (ht.2.1 k₁ hk₁).le) hr_mem.2))
      · rw [hK] at hK₁; injection hK₁ with hK_eq; subst hK_eq
        exact absurd (mem_Ici.mp hr_mem) hr_ge.not_ge

/-- Decentralized trigger stability theorem: for any unconstrained event-triggered trajectory,
the centralized triggering bound holds on every stage, `sublevelSet f g (x 0)` is forward
invariant and nested along trigger instants, `f + g` is nonincreasing along all stages (and
globally `AntitoneOn` on `[0, ∞)` whenever stages cover `[0, ∞)`), and `xStar` is Lyapunov
stable. -/
theorem prop_trigger {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_g : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hLg : 0 ≤ L_g)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hLg_lip : LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g (x 0)))
    (htraj : IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K) :
    (∀ k, stageActive K k → ∀ s ∈ Icc (t k) (t (k + 1)),
      L_g * ‖x s - x (t k)‖ ≤ σ * ‖separableGrad f (x s) + gradient g (x (t k))‖) ∧
    (∀ K₀, K = some K₀ → ∀ s ∈ Ici (t K₀),
      L_g * ‖x s - x (t K₀)‖ ≤ σ * ‖separableGrad f (x s) + gradient g (x (t K₀))‖) ∧
    (∀ k, x (t k) ∈ sublevelSet f g (x 0)) ∧
    (∀ k, sublevelSet f g (x (t (k + 1))) ⊆ sublevelSet f g (x (t k))) ∧
    (∀ k, stageActive K k →
      (∀ s ∈ Icc (t k) (t (k + 1)), x s ∈ sublevelSet f g (x 0)) ∧
      AntitoneOn (fun s ↦ separableCost f (x s) + g (x s)) (Icc (t k) (t (k + 1)))) ∧
    (∀ K₀, K = some K₀ →
      (∀ s ∈ Ici (t K₀), x s ∈ sublevelSet f g (x 0)) ∧
      AntitoneOn (fun s ↦ separableCost f (x s) + g (x s)) (Ici (t K₀))) ∧
    ((∀ s ≥ 0, (∃ k, stageActive K k ∧ s ∈ Icc (t k) (t (k + 1))) ∨
        (∃ K₀, K = some K₀ ∧ s ∈ Ici (t K₀))) →
      AntitoneOn (fun s ↦ separableCost f (x s) + g (x s)) (Ici 0)) ∧
    (∀ ε > 0, ∃ δ > 0, ‖x 0 - xStar‖ < δ →
      (∀ k, stageActive K k → ∀ s ∈ Icc (t k) (t (k + 1)), ‖x s - xStar‖ < ε) ∧
      (∀ K₀, K = some K₀ → ∀ s ∈ Ici (t K₀), ‖x s - xStar‖ < ε)) := by
  have hstep : ∀ k : ℕ, x (t k) ∈ sublevelSet f g (x 0) →
      x (t (k + 1)) ∈ sublevelSet f g (x 0) ∧
      sublevelSet f g (x (t (k + 1))) ⊆ sublevelSet f g (x (t k)) := fun k ih ↦ by
    by_cases hk : stageActive K k
    · obtain ⟨h1, h2, _⟩ :=
        (prop_trigger_stage hA hlam hσ_pos hσ_lt hLg htraj hk).2.2.2.2 hLg_lip ih
      exact ⟨h1 (t (k + 1)) (right_mem_Icc.mpr (htraj.2.1.2.1 k hk).le), h2⟩
    · cases hK : K with
      | none => simp [hK] at hk
      | some K₀ =>
          have hk_ge : K₀ ≤ k := by simp only [stageActive_iff, hK] at hk; omega
          rw [htraj.2.1.2.2 K₀ hK (k + 1) (hk_ge.trans (Nat.le_succ k)),
            ← htraj.2.1.2.2 K₀ hK k hk_ge]
          exact ⟨ih, Subset.rfl⟩
  have hx_tk_sub : ∀ k : ℕ, x (t k) ∈ sublevelSet f g (x 0) :=
    Nat.rec (by rw [htraj.2.1.1, mem_sublevelSet_iff]) (fun k ih ↦ (hstep k ih).1)
  have hact_props : ∀ k, stageActive K k →
      (∀ s ∈ Icc (t k) (t (k + 1)), x s ∈ sublevelSet f g (x 0)) ∧
      AntitoneOn (fun s ↦ separableCost f (x s) + g (x s)) (Icc (t k) (t (k + 1))) := fun k hk ↦
    let ⟨h1, _, h3⟩ :=
      (prop_trigger_stage hA hlam hσ_pos hσ_lt hLg htraj hk).2.2.2.2 hLg_lip (hx_tk_sub k)
    ⟨h1, h3⟩
  have htail_props : ∀ K₀, K = some K₀ →
      (∀ s ∈ Ici (t K₀), x s ∈ sublevelSet f g (x 0)) ∧
      AntitoneOn (fun s ↦ separableCost f (x s) + g (x s)) (Ici (t K₀)) := fun K₀ hK ↦
    (prop_trigger_terminal_stage hA hlam hσ_pos hσ_lt hLg htraj hK).2.2.2.2 hLg_lip (hx_tk_sub K₀)
  refine ⟨fun k hk ↦ (prop_trigger_stage hA hlam hσ_pos hσ_lt hLg htraj hk).2.2.2.1,
    fun K₀ hK ↦ (prop_trigger_terminal_stage hA hlam hσ_pos hσ_lt hLg htraj hK).2.2.2.1,
    hx_tk_sub, fun k ↦ (hstep k (hx_tk_sub k)).2, hact_props, htail_props,
    fun hcov ↦ antitoneOn_Ici_zero_of_stages htraj.2.1 _
      (fun k hk ↦ (hact_props k hk).2) (fun K₀ hK ↦ (htail_props K₀ hK).2) hcov, ?_⟩
  intro ε hε
  obtain ⟨η, _, δ, hδ_pos, hball_sub, hsub_ball⟩ := exists_sublevel_ball_of_convex_unique_min
    (continuous_objective_of_assumptions hA) (convexOn_objective_of_assumptions hA) hA.2.2.2.2.2 hε
  exact ⟨δ, hδ_pos, fun hx₀ ↦
    ⟨fun k hk s hs ↦ hsub_ball (x s) ((mem_sublevelSet_iff.mp ((hact_props k hk).1 s hs)).trans
      (hball_sub (x 0) hx₀).le),
     fun K₀ hK s hs ↦ hsub_ball (x s) ((mem_sublevelSet_iff.mp ((htail_props K₀ hK).1 s hs)).trans
      (hball_sub (x 0) hx₀).le)⟩⟩

/-- Uniform Lyapunov stability of the unique minimizer `xStar`: for every `ε > 0`, there exists
`δ > 0` (depending only on `f`, `g`, `xStar`, and `ε`) such that any unconstrained event-triggered
trajectory starting within `δ` of `xStar` remains within `ε` of `xStar` on all stages. -/
theorem prop_trigger_lyapunov_stable {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) :
    ∀ ε > 0, ∃ δ > 0, ∀ (lam σ L_g : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
      (t : ℕ → ℝ) (K : Option ℕ),
      0 < lam → 0 < σ → σ < 1 → 0 ≤ L_g →
      LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g (x 0)) →
      IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K →
      ‖x 0 - xStar‖ < δ →
      (∀ k, stageActive K k → ∀ s ∈ Icc (t k) (t (k + 1)), ‖x s - xStar‖ < ε) ∧
      (∀ K₀, K = some K₀ → ∀ s ∈ Ici (t K₀), ‖x s - xStar‖ < ε) := by
  intro ε hε
  obtain ⟨η, _, δ, hδ_pos, hball_sub, hsub_ball⟩ := exists_sublevel_ball_of_convex_unique_min
    (continuous_objective_of_assumptions hA) (convexOn_objective_of_assumptions hA)
    hA.2.2.2.2.2 hε
  exact ⟨δ, hδ_pos, fun lam σ L_g x t K hlam hσ_pos hσ_lt hLg hLg_lip htraj hx₀ ↦
    let ⟨_, _, _, _, hact, htail, _, _⟩ := prop_trigger hA hlam hσ_pos hσ_lt hLg hLg_lip htraj
    ⟨fun k hk s hs ↦ hsub_ball (x s) ((mem_sublevelSet_iff.mp ((hact k hk).1 s hs)).trans
      (hball_sub (x 0) hx₀).le),
     fun K₀ hK s hs ↦ hsub_ball (x s) ((mem_sublevelSet_iff.mp ((htail K₀ hK).1 s hs)).trans
      (hball_sub (x 0) hx₀).le)⟩⟩

end DecentralizedTrigger

section NonZeno

/-- Uniform upper bound `L_f ≥ 0` on local second derivatives `deriv (deriv (f i)) (y i)` over a
set `S`. -/
def unconstrainedHessBound {n : ℕ} (f : Fin n → ℝ → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (L_f : ℝ) : Prop :=
  0 ≤ L_f ∧ ∀ i : Fin n, ∀ y ∈ S, deriv (deriv (f i)) (y i) ≤ L_f

/-- Definitional unfolding of `unconstrainedHessBound`. -/
lemma unconstrainedHessBound_def {n : ℕ} (f : Fin n → ℝ → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (L_f : ℝ) :
    unconstrainedHessBound f S L_f =
      (0 ≤ L_f ∧ ∀ i : Fin n, ∀ y ∈ S, deriv (deriv (f i)) (y i) ≤ L_f) :=
  rfl

/-- Nonnegativity of a Hessian bound `unconstrainedHessBound`. -/
lemma unconstrainedHessBound_nonneg {n : ℕ} {f : Fin n → ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {L_f : ℝ} (h : unconstrainedHessBound f S L_f) :
    0 ≤ L_f :=
  h.1

/-- Pointwise coordinate second-derivative bound extracted from `unconstrainedHessBound`. -/
lemma le_unconstrainedHessBound {n : ℕ} {f : Fin n → ℝ → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {L_f : ℝ} (h : unconstrainedHessBound f S L_f)
    (i : Fin n) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ S) :
    deriv (deriv (f i)) (y i) ≤ L_f :=
  h.2 i y hy

/-- Existence of a finite uniform upper bound on `deriv (deriv (f i))` over `sublevelSet f g x₀`. -/
lemma exists_unconstrainedHessBound_sublevel {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ L_f : ℝ, unconstrainedHessBound f (sublevelSet f g x₀) L_f := by
  have hcomp := isCompact_sublevel_of_convex_unique_min
    (continuous_objective_of_assumptions hA) (convexOn_objective_of_assumptions hA)
    hA.2.2.2.2.2 (separableCost f x₀ + g x₀)
  have hbd : ∀ i : Fin n, ∃ M : ℝ, ∀ y ∈ sublevelSet f g x₀, deriv (deriv (f i)) (y i) ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := hcomp.bddAbove_image
      ((continuous_second_deriv_local_of_assumptions hA i).comp_continuousOn
        (PiLp.continuous_apply 2 _ i).continuousOn)
    exact ⟨M, fun y hy ↦ hM (mem_image_of_mem _ hy)⟩
  choose M hM using hbd
  refine ⟨∑ i : Fin n, max (M i) 0, Finset.sum_nonneg fun i _ ↦ le_max_right _ _,
    fun i y hy ↦ (hM i y hy).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (M j) 0) (Finset.mem_univ i)))⟩

/-- Sharp positive minimum inter-event time for unconstrained event-triggered gradient descent:
`log(1 + σ L_f / L_g) / (lam L_f)` when `L_g > 0` and `L_f > 0`, its continuous `L_f → 0⁺`
limit `σ / (lam L_g)` when `L_g > 0` and `L_f = 0`, and `1` when `L_g = 0` (where no trigger can
ever fire). -/
noncomputable def sharpUnconstrainedMIET (lam σ L_f L_g : ℝ) : ℝ :=
  if 0 < L_g then
    if 0 < L_f then (1 / (lam * L_f)) * Real.log (1 + σ * L_f / L_g)
    else σ / (lam * L_g)
  else 1

/-- Definitional unfolding of `sharpUnconstrainedMIET`. -/
lemma sharpUnconstrainedMIET_def (lam σ L_f L_g : ℝ) :
    sharpUnconstrainedMIET lam σ L_f L_g =
      if 0 < L_g then
        if 0 < L_f then (1 / (lam * L_f)) * Real.log (1 + σ * L_f / L_g)
        else σ / (lam * L_g)
      else 1 :=
  rfl

/-- Strict positivity of `sharpUnconstrainedMIET` for all `lam > 0` and `σ > 0`. -/
lemma sharpUnconstrainedMIET_pos {lam σ L_f L_g : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    0 < sharpUnconstrainedMIET lam σ L_f L_g := by
  simp only [sharpUnconstrainedMIET]
  split_ifs with hLg_pos hLf_pos
  · exact mul_pos (one_div_pos.mpr (mul_pos hlam hLf_pos))
      (Real.log_pos (by linarith [div_pos (mul_pos hσ hLf_pos) hLg_pos]))
  · exact div_pos hσ (mul_pos hlam hLg_pos)
  · exact zero_lt_one

/-- Single-segment minimum inter-event time lower bound: if a curve `γ` solves the sample-and-hold
gradient dynamics on `(a, b)` (`a < b`) inside a set `S` with Hessian bound `L_f` and satisfies
the nonzero triggering equality at `b`, then `sharpUnconstrainedMIET lam σ L_f L_g ≤ b - a`. -/
theorem stage_segment_miet {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_f L_g a b : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hLg : 0 ≤ L_g) (hab : a < b)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hLf : unconstrainedHessBound f S L_f)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {x_ref : EuclideanSpace ℝ (Fin n)}
    (hγ_a : γ a = x_ref) (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_sub : ∀ s ∈ Icc a b, γ s ∈ S)
    (hγ_ode : ∀ u ∈ Ioo a b, HasDerivAt γ (-lam • (separableGrad f (γ u) + gradient g x_ref)) u)
    {i₀ : Fin n}
    (htrig_eq : L_g * |γ b i₀ - x_ref i₀| = σ * |deriv (f i₀) (γ b i₀) + gradient g x_ref i₀|)
    (htrig_ne : σ * |deriv (f i₀) (γ b i₀) + gradient g x_ref i₀| ≠ 0) :
    sharpUnconstrainedMIET lam σ L_f L_g ≤ b - a := by
  have hLg_pos : 0 < L_g := lt_of_le_of_ne hLg fun h ↦
    htrig_ne (by rw [← h, zero_mul] at htrig_eq; exact htrig_eq.symm)
  have hbg := (stage_resid_gronwall hA hlam hab.le hLf.1 hγ_cont hγ_ode i₀
    (fun u hu ↦ hLf.2 i₀ (γ u) (hγ_sub u (Ioo_subset_Icc_self hu)))).2.2.2.2
    b (right_mem_Icc.mpr hab.le)
  let w : ℝ → ℝ := fun u ↦ deriv (f i₀) (γ u i₀) + gradient g x_ref i₀
  have hw_cont : ContinuousOn w (Icc a b) :=
    ((continuous_deriv_local_of_assumptions hA i₀).comp_continuousOn
      ((PiLp.continuous_apply 2 _ i₀).comp_continuousOn hγ_cont)).add continuousOn_const
  have hint_x := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    ((PiLp.continuous_apply 2 _ i₀).comp_continuousOn hγ_cont)
    (fun u hu ↦ stage_coord_hasDerivAt hγ_ode hu i₀)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      (continuousOn_const.mul hw_cont).integrableOn_Icc)
  have hx_abs : |γ b i₀ - x_ref i₀| = lam * |∫ u in a..b, w u| := by
    dsimp only [Function.comp_def] at hint_x
    rw [← hγ_a, ← hint_x, intervalIntegral.integral_const_mul (-lam) w,
      abs_mul, abs_neg, abs_of_pos hlam]
  have hw_pos : 0 < |w b| :=
    abs_pos.mpr fun h0 ↦ htrig_ne (by dsimp only [w] at h0; rw [h0, abs_zero, mul_zero])
  have hσ_le : σ ≤ L_g * lam * ∫ u in a..b, Real.exp ((lam * L_f) * (b - u)) :=
    le_of_mul_le_mul_right (by
      calc σ * |w b| = L_g * |γ b i₀ - x_ref i₀| := htrig_eq.symm
        _ = L_g * (lam * |∫ u in a..b, w u|) := by rw [hx_abs]
        _ ≤ L_g * (lam * (|w b| * ∫ u in a..b, Real.exp ((lam * L_f) * (b - u)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbg hlam.le) hLg_pos.le
        _ = _ := by ring) hw_pos
  simp only [sharpUnconstrainedMIET, hLg_pos, ↓reduceIte]
  split_ifs with hLf_pos
  · set α := lam * L_f
    have hα : 0 < α := mul_pos hlam hLf_pos
    have hd : ∀ u ∈ uIcc a b,
        HasDerivAt (fun v ↦ -(1 / α) * Real.exp (α * (b - v)))
          (Real.exp (α * (b - u))) u := fun u _ ↦
      (((hasDerivAt_id u).const_sub b).const_mul α).exp.const_mul (-(1 / α))
        |>.congr_deriv (by simp only [id_eq]; field_simp [hα.ne'])
    have hint_exp := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
        (by fun_prop : Continuous fun v ↦
          Real.exp (α * (b - v))).continuousOn.integrableOn_Icc)
    rw [hint_exp, sub_self, mul_zero, Real.exp_zero,
      show L_g * lam * (-(1 / α) * 1 - -(1 / α) * Real.exp (α * (b - a))) =
        (L_g / L_f) * (Real.exp (α * (b - a)) - 1) by
        dsimp only [α]; field_simp [hlam.ne', hLf_pos.ne']; ring] at hσ_le
    have h1 : σ * L_f / L_g ≤ Real.exp (α * (b - a)) - 1 := by
      calc σ * L_f / L_g = (L_f / L_g) * σ := by ring
        _ ≤ (L_f / L_g) * ((L_g / L_f) * (Real.exp (α * (b - a)) - 1)) :=
            mul_le_mul_of_nonneg_left hσ_le (by positivity)
        _ = Real.exp (α * (b - a)) - 1 := by field_simp [hLg_pos.ne', hLf_pos.ne']
    have hlog := Real.log_le_log (by positivity)
      (by linarith : 1 + σ * L_f / L_g ≤ Real.exp (α * (b - a)))
    rw [Real.log_exp] at hlog
    rw [one_div_mul_eq_div, div_le_iff₀ hα]; linarith
  · have hLf0 : L_f = 0 := le_antisymm (not_lt.mp hLf_pos) hLf.1
    rw [hLf0, mul_zero] at hσ_le
    simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one] at hσ_le
    rw [div_le_iff₀ (mul_pos hlam hLg_pos)]; linarith

/-- Sharp minimum inter-event time lower bound: on every active stage `[t k, t (k + 1)]`,
`t (k + 1) - t k ≥ sharpUnconstrainedMIET lam σ L_f L_g > 0` (and in particular, when `L_g = 0`,
no active stage exists). -/
theorem prop_zeno_miet {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_f L_g : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hLg : 0 ≤ L_g)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hLg_lip : LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g (x 0)))
    (hLf : unconstrainedHessBound f (sublevelSet f g (x 0)) L_f)
    (htraj : IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K)
    {k : ℕ} (hk : stageActive K k) :
    sharpUnconstrainedMIET lam σ L_f L_g ≤ t (k + 1) - t k := by
  obtain ⟨_, htrig_eq, htrig_ne⟩ := htraj.2.2.2.2.2.1 k hk
  exact stage_segment_miet hA hlam hσ_pos hLg (htraj.2.1.2.1 k hk) hLf rfl
    (htraj.1.mono fun s hs ↦ (validTriggerSchedule_nonneg htraj.2.1 k).trans hs.1)
    ((prop_trigger hA hlam hσ_pos hσ_lt hLg hLg_lip htraj).2.2.2.2.1 k hk).1
    (htraj.2.2.1 k hk) htrig_eq htrig_ne

private lemma prop_zeno_stages_cover {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_f L_g : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hLg : 0 ≤ L_g)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hLg_lip : LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g (x 0)))
    (hLf : unconstrainedHessBound f (sublevelSet f g (x 0)) L_f)
    (htraj : IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K) :
    ∀ s ≥ 0, (∃ k, stageActive K k ∧ s ∈ Icc (t k) (t (k + 1))) ∨
      (∃ K₀, K = some K₀ ∧ s ∈ Ici (t K₀)) := by
  classical
  set τ := sharpUnconstrainedMIET lam σ L_f L_g
  have hτ : 0 < τ := sharpUnconstrainedMIET_pos hlam hσ_pos
  have hfind : ∀ s ≥ 0, ∀ M : ℕ, s < t (M + 1) → ∃ k ≤ M, s ∈ Icc (t k) (t (k + 1)) :=
    fun s _ M hM ↦
      let hex : ∃ k : ℕ, s < t (k + 1) := ⟨M, hM⟩
      ⟨Nat.find hex, Nat.find_min' hex hM, by
        rcases hk_eq : Nat.find hex with _ | j
        · rwa [htraj.2.1.1]
        · exact not_lt.mp (Nat.find_min hex (hk_eq ▸ Nat.lt_succ_self j)), (Nat.find_spec hex).le⟩
  cases hK : K with
  | none =>
      have hk_ge : ∀ k : ℕ, (k : ℝ) * τ ≤ t k := Nat.rec (by simp [htraj.2.1.1]) fun k ih ↦ by
        have := prop_zeno_miet hA hlam hσ_pos hσ_lt hLg hLg_lip hLf htraj (k := k) (by simp [hK])
        push_cast; linarith
      intro s hs
      obtain ⟨N, hN⟩ := exists_nat_gt (s / τ)
      obtain ⟨k, _, hmem⟩ := hfind s hs N (((div_lt_iff₀ hτ).mp hN).trans_le
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ N) hτ.le).trans
          (hk_ge (N + 1))))
      exact Or.inl ⟨k, by simp, hmem⟩
  | some K₀ =>
      intro s hs
      by_cases hs_ge : t K₀ ≤ s
      · exact Or.inr ⟨K₀, rfl, hs_ge⟩
      · push Not at hs_ge
        have hK₀_pos : 0 < K₀ := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; linarith [htraj.2.1.1]
        obtain ⟨k, hk_le, hmem⟩ := hfind s hs (K₀ - 1) (by rwa [Nat.sub_add_cancel hK₀_pos])
        exact Or.inl ⟨k, by simp only [stageActive_iff]; omega, hmem⟩

/-- Asymptotic convergence to the unique minimizer: every unconstrained event-triggered trajectory
converges to `xStar` as `t → ∞`. -/
theorem prop_zeno_convergence {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_f L_g : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hLg : 0 ≤ L_g)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hLg_lip : LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g (x 0)))
    (hLf : unconstrainedHessBound f (sublevelSet f g (x 0)) L_f)
    (htraj : IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K) :
    Tendsto x atTop (nhds xStar) := by
  let V : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (separableCost f y + g y) - (separableCost f xStar + g xStar)
  have hV_nn : ∀ y, 0 ≤ V y := fun y ↦
    if hy : y = xStar then by simp [V, hy] else sub_nonneg.mpr (hA.2.2.2.2.2 y hy).le
  have hcov := prop_zeno_stages_cover hA hlam hσ_pos hσ_lt hLg hLg_lip hLf htraj
  obtain ⟨hcent_act, hcent_tail, _, _, hact_p, htail_p, hanti_glob, _⟩ :=
    prop_trigger hA hlam hσ_pos hσ_lt hLg hLg_lip htraj
  have hV_anti : AntitoneOn (fun s ↦ V (x s)) (Ici 0) :=
    fun r hr s hs hrs ↦ sub_le_sub_right (hanti_glob hcov hr hs hrs) _
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη_pos, _, _, _, hsub_ball⟩ := exists_sublevel_ball_of_convex_unique_min
    (continuous_objective_of_assumptions hA) (convexOn_objective_of_assumptions hA)
    hA.2.2.2.2.2 hε
  by_cases hex_small : ∃ s₀ ≥ 0, V (x s₀) < η
  · obtain ⟨s₀, hs₀_nn, hs₀_lt⟩ := hex_small
    exact ⟨s₀, fun s hs ↦ by
      rw [dist_eq_norm]; exact hsub_ball (x s) (by linarith [hV_anti hs₀_nn (hs₀_nn.trans hs) hs])⟩
  · push Not at hex_small
    let K_η : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ sublevelSet f g (x 0) | η ≤ V y}
    let gradObj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y ↦ separableGrad f y + gradient g y
    obtain ⟨y_min, hy_min_mem, hy_min⟩ :=
      ((isCompact_sublevelSet_of_assumptions hA (x 0)).inter_right
        (isClosed_le continuous_const ((continuous_objective_of_assumptions hA).sub
          continuous_const))).exists_isMinOn
        (s := K_η) ⟨x 0, mem_sublevelSet_iff.mpr le_rfl, hex_small 0 le_rfl⟩
        ((continuous_separableGrad fun i ↦ continuous_deriv_local_of_assumptions hA i).add
          (continuous_gradient_coupling_of_assumptions hA)).norm.continuousOn
    set g_min := ‖gradObj y_min‖
    have hg_min_pos : 0 < g_min := norm_pos_iff.mpr fun h0 ↦ by
      have hg_star := inner_gradient_le_sub_of_convexOn (convexOn_objective_of_assumptions hA)
        (hasGradientAt_objective_of_assumptions hA y_min) (Set.mem_univ y_min) (Set.mem_univ xStar)
      change inner ℝ (gradObj y_min) (xStar - y_min) ≤ _ at hg_star
      rw [h0, inner_zero_left] at hg_star
      have hη_le : η ≤ V y_min := hy_min_mem.2; linarith
    set c₀ := lam * (1 - σ) * (g_min / (1 + σ)) ^ 2
    have hc₀_pos : 0 < c₀ := by positivity
    have hseg_lin : ∀ a b : ℝ, 0 ≤ a →
        (∀ u ∈ Icc a b, x u ∈ sublevelSet f g (x 0)) →
        (∀ u ∈ Ioo a b, HasDerivAt x (-lam • (separableGrad f (x u) + gradient g (x a))) u) →
        (∀ u ∈ Ioo a b, L_g * ‖x u - x a‖ ≤ σ * ‖separableGrad f (x u) + gradient g (x a)‖) →
        AntitoneOn (fun u ↦ (separableCost f (x u) + g (x u)) + c₀ * u) (Icc a b) :=
      fun a b ha hx_sub hx_ode hcent ↦ antitoneOn_obj_add_linear hA (c := c₀)
        (htraj.1.mono fun s hs ↦ ha.trans hs.1) hx_ode (fun u hu ↦ by
          let z : ℝ → EuclideanSpace ℝ (Fin n) := fun v ↦ separableGrad f (x v) + gradient g (x a)
          have hu_cc := Ioo_subset_Icc_self hu
          have he_lip : ‖gradient g (x u) - gradient g (x a)‖ ≤ L_g * ‖x u - x a‖ := by
            simpa [dist_eq_norm, Real.coe_toNNReal L_g hLg] using
              hLg_lip.dist_le_mul (x u) (hx_sub u hu_cc) (x a)
                (hx_sub a ⟨le_rfl, hu.1.le.trans hu.2.le⟩)
          have hderiv := objective_deriv_le_of_error_bound hlam (he_lip.trans (hcent u hu))
          have htri : ‖gradObj (x u)‖ ≤ ‖z u‖ + ‖gradient g (x u) - gradient g (x a)‖ := by
            rw [show gradObj (x u) = z u + (gradient g (x u) - gradient g (x a)) by
              simp only [gradObj, z]; abel]; exact norm_add_le _ _
          have hmin_le : g_min ≤ ‖gradObj (x u)‖ :=
            hy_min ⟨hx_sub u hu_cc, hex_small u (ha.trans hu_cc.1)⟩
          have hz_lb : g_min / (1 + σ) ≤ ‖z u‖ := (div_le_iff₀ (by linarith)).mpr
            (by linarith [he_lip.trans (hcent u hu)] : g_min ≤ ‖z u‖ * (1 + σ))
          have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz_lb 2)
            (mul_nonneg hlam.le (sub_nonneg.mpr hσ_lt.le))
          dsimp only [c₀, z]; linarith)
    have hV_lin_anti := antitoneOn_Ici_zero_of_stages htraj.2.1
      (fun u ↦ (separableCost f (x u) + g (x u)) + c₀ * u)
      (fun k hk ↦ hseg_lin (t k) (t (k + 1)) (validTriggerSchedule_nonneg htraj.2.1 k)
        (hact_p k hk).1 (htraj.2.2.1 k hk) (fun u hu ↦ hcent_act k hk u (Ioo_subset_Icc_self hu)))
      (fun K₀ hK r hr s hs hrs ↦ hseg_lin (t K₀) (s + 1)
        (validTriggerSchedule_nonneg htraj.2.1 K₀) (fun u hu ↦ (htail_p K₀ hK).1 u hu.1)
        (fun u hu ↦ htraj.2.2.2.1 K₀ hK u hu.1) (fun u hu ↦ hcent_tail K₀ hK u hu.1.le)
        ⟨hr, hrs.trans (by linarith)⟩ ⟨hs, by linarith⟩ hrs) hcov
    let s_big := (V (x 0) + 1) / c₀
    have hs_big_nn : 0 ≤ s_big := div_nonneg (by linarith [hV_nn (x 0)]) hc₀_pos.le
    have hcontra := hV_lin_anti le_rfl hs_big_nn hs_big_nn
    have hc₀_mul : c₀ * s_big = V (x 0) + 1 := mul_div_cancel₀ _ hc₀_pos.ne'
    have hV_sbig := hV_nn (x s_big)
    dsimp only [V] at hV_sbig hc₀_mul; linarith

/-- Combined non-Zeno minimum inter-event time and asymptotic convergence theorem: every active
stage has duration at least `sharpUnconstrainedMIET lam σ L_f L_g > 0` and `x t → xStar` as
`t → ∞`. -/
theorem prop_zeno {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hA : UnconstrainedAssumptions f g xStar) {lam σ L_f L_g : ℝ}
    (hlam : 0 < lam) (hσ_pos : 0 < σ) (hσ_lt : σ < 1) (hLg : 0 ≤ L_g)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hLg_lip : LipschitzOnWith L_g.toNNReal (gradient g) (sublevelSet f g (x 0)))
    (hLf : unconstrainedHessBound f (sublevelSet f g (x 0)) L_f)
    (htraj : IsUnconstrainedEventTriggeredTrajectory f g lam σ L_g x t K) :
    0 < sharpUnconstrainedMIET lam σ L_f L_g ∧
    (∀ k, stageActive K k → sharpUnconstrainedMIET lam σ L_f L_g ≤ t (k + 1) - t k) ∧
    Tendsto x atTop (nhds xStar) :=
  ⟨sharpUnconstrainedMIET_pos hlam hσ_pos,
   fun _ hk ↦ prop_zeno_miet hA hlam hσ_pos hσ_lt hLg hLg_lip hLf htraj hk,
   prop_zeno_convergence hA hlam hσ_pos hσ_lt hLg hLg_lip hLf htraj⟩

end NonZeno

end Papers.arxiv_2109_05356
