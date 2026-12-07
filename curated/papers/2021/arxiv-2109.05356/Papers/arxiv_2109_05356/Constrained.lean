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

public import Papers.arxiv_2109_05356.Unconstrained
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall

/-!
# Event-Triggered Coordination for Constrained Network Optimization

This module formalizes the constrained decentralized event-triggered optimization framework and
its convergence and non-Zeno guarantees, built on canonical carriers `Optimization.productSet`,
`Optimization.metricProj`, and `Optimization.metricProj_productSet` from
`PaperLib.Optimization.TrustRegion.ProjectedGradient`, together with `separableCost`,
`separableGrad`, `stageActive`, and `ValidTriggerSchedule` from
`Papers.arxiv_2109_05356.Unconstrained`:

1. **Product constraint sets and standing assumptions**: defines `ConstrainedAssumptions` on
   `Optimization.productSet X_i` and `separableCost f`, proves compactness `productSet_isCompact`,
   and extracts a uniform Lipschitz constant for `gradient g` on `Optimization.productSet X_i`
   (`exists_lipschitz_const_productSet`).
2. **Constrained event-triggered projected dynamics**: defines the sample-and-hold projected vector
   field `constrainedStageField` and its coordinatewise counterpart `constrainedAgentStep` via
   proof-irrelevant `Optimization.metricProj`, proves coordinatewise decoupling
   `constrainedStageField_apply` via `Optimization.metricProj_productSet`, and defines the
   closed-loop trajectory predicate `IsConstrainedEventTriggeredTrajectory`.
3. **Anytime feasibility, trigger bounds, and stability**: establishes forward invariance of
   `Optimization.productSet X_i`, coordinatewise persistence of projected steps, decentralized and
   centralized triggering inequalities, variational-inequality Lyapunov descent, objective
   nonincrease, and Lyapunov stability of the constrained optimizer for every positive step size
   (`prop_trigger_constraints_stage`, `prop_trigger_constraints_stable`,
   `prop_trigger_constraints`).
4. **Minimum inter-event time and asymptotic convergence**: defines the uniform local Hessian bound
   `constrainedHessBound` and explicit minimum inter-event time `sharpConstrainedMIET`, proves
   the uniform lower bound on inter-event times and finite-trigger collapse when the coupling
   gradient is constant (`prop_zeno_constraints_miet`), proves global convergence under any
   covering trigger schedule (`constrained_convergence_of_cover`), and deduces convergence and
   non-Zeno behavior for `lam < 1 / constrainedHessBound f X_i`
   (`prop_zeno_constraints_convergence`, `prop_zeno_constraints`).

## Main declarations

- `ConstrainedAssumptions`, `constrainedAssumptions_def`, `constrainedAssumptions_iff`,
  `productSet_isCompact`, `exists_lipschitz_const_productSet`: standing assumptions, compactness,
  and coupling-gradient Lipschitz extraction on `Optimization.productSet X_i`.
- `constrainedStageField`, `constrainedStageField_def`, `constrainedAgentStep`,
  `constrainedAgentStep_def`, `constrainedStageField_apply`,
  `IsConstrainedEventTriggeredTrajectory`, `isConstrainedEventTriggeredTrajectory_def`,
  `isConstrainedEventTriggeredTrajectory_iff`: constrained sample-and-hold projected dynamics and
  event-triggering rules.
- `prop_trigger_constraints_stage`, `prop_trigger_constraints_stable`,
  `prop_trigger_constraints`: anytime feasibility, decentralized and centralized trigger bounds,
  Lyapunov descent, and stability.
- `constrainedHessBound`, `constrainedHessBound_def`, `constrainedHessBound_nonneg`,
  `second_deriv_le_constrainedHessBound`, `sharpConstrainedMIET`, `sharpConstrainedMIET_def`,
  `sharpConstrainedMIET_pos`, `prop_zeno_constraints_miet`, `constrained_convergence_of_cover`,
  `prop_zeno_constraints_convergence`, `prop_zeno_constraints`: minimum inter-event time lower
  bound and asymptotic convergence.

## Source correspondence

Anchored to `main.tex` (`arXiv:2109.05356v1`, Sections III and V):

- Section III (``, eq (7), Assumption 1): `ConstrainedAssumptions`,
  `productSet_isCompact`, `exists_lipschitz_const_productSet`.
- Section V (``, eqs (14)–(15), ``,
  ``): `constrainedStageField`, `constrainedAgentStep`,
  `constrainedStageField_apply`, `IsConstrainedEventTriggeredTrajectory`.
- ``: `prop_trigger_constraints_stage`,
  `prop_trigger_constraints_stable`, `prop_trigger_constraints`.
- ``: `constrainedHessBound`, `sharpConstrainedMIET`,
  `prop_zeno_constraints_miet`, `constrained_convergence_of_cover`,
  `prop_zeno_constraints_convergence`, `prop_zeno_constraints`.

## Formalization Notes

In `main.tex` (`arXiv:2109.05356v1`), ``
assumes `lam < barLam = 1 / barH` and omits the degenerate cases `barH = 0` (affine local costs,
where no upper bound on `lam` is needed) and `barL_g = 0` (affine coupling cost, where
`barTau = log(sigma / (lam * barL_g) + 1)` divides by zero and no trigger ever fires). Here
`prop_zeno_constraints_miet` replaces `lam < 1 / barH` with `lam * barH < 1`, handles
`barL_g = 0` via finite-trigger collapse `K = some 0`, and restricts `sharpConstrainedMIET_pos` to
`barL_g > 0`. In addition, `` cannot fire when `n = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2109_05356

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section ProductConstraintAndAssumptions

/-- Standing assumptions for constrained network optimization: global convexity and `C^2`
regularity of each `f i`, global convexity and `C^1` regularity of `g` with locally Lipschitz
gradient, nonempty compact convex local constraint sets `X_i i`, and a unique constrained global
minimizer `xStar ∈ Optimization.productSet X_i`. -/
def ConstrainedAssumptions {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (X_i : Fin n → Set ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ ConvexOn ℝ Set.univ g ∧
    (∀ i, ContDiff ℝ 2 (f i)) ∧ ContDiff ℝ 1 g ∧
    (∀ z, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (gradient g) (Metric.ball z r)) ∧
    (∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i)) ∧
    xStar ∈ Optimization.productSet X_i ∧
    (∀ y ∈ Optimization.productSet X_i, y ≠ xStar →
      separableCost f xStar + g xStar < separableCost f y + g y)

/-- Definitional unfolding of `ConstrainedAssumptions`. -/
lemma constrainedAssumptions_def {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (X_i : Fin n → Set ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ConstrainedAssumptions f g X_i xStar =
      ((∀ i, ConvexOn ℝ Set.univ (f i)) ∧ ConvexOn ℝ Set.univ g ∧
        (∀ i, ContDiff ℝ 2 (f i)) ∧ ContDiff ℝ 1 g ∧
        (∀ z, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (gradient g) (Metric.ball z r)) ∧
        (∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i)) ∧
        xStar ∈ Optimization.productSet X_i ∧
        (∀ y ∈ Optimization.productSet X_i, y ≠ xStar →
          separableCost f xStar + g xStar < separableCost f y + g y)) :=
  rfl

/-- Logical equivalence unfolding `ConstrainedAssumptions`. -/
@[simp, grind =]
lemma constrainedAssumptions_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    ConstrainedAssumptions f g X_i xStar ↔
      (∀ i, ConvexOn ℝ Set.univ (f i)) ∧ ConvexOn ℝ Set.univ g ∧
        (∀ i, ContDiff ℝ 2 (f i)) ∧ ContDiff ℝ 1 g ∧
        (∀ z, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (gradient g) (Metric.ball z r)) ∧
        (∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i)) ∧
        xStar ∈ Optimization.productSet X_i ∧
        (∀ y ∈ Optimization.productSet X_i, y ≠ xStar →
          separableCost f xStar + g xStar < separableCost f y + g y) :=
  Iff.rfl

/-- Compactness of the Cartesian product set `Optimization.productSet X_i` when each factor
`X_i i` is compact. -/
theorem productSet_isCompact {n : ℕ} {X_i : Fin n → Set ℝ} (hX : ∀ i, IsCompact (X_i i)) :
    IsCompact (Optimization.productSet X_i) := by
  have heq : Optimization.productSet X_i =
      (@WithLp.toLp 2 (∀ _ : Fin n, ℝ)) '' (Set.univ.pi X_i) := by
    ext x
    simp only [Optimization.mem_productSet_iff, Set.mem_image, Set.mem_pi,
      Set.mem_univ, true_implies]
    exact ⟨fun hx ↦ ⟨fun i ↦ x i, hx, rfl⟩, fun ⟨v, hv, h⟩ ↦ h ▸ hv⟩
  rw [heq]
  exact (isCompact_univ_pi hX).image (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))

/-- Existence of a strictly positive uniform Lipschitz constant `barL_g > 0` for `gradient g` on
the compact product constraint set `Optimization.productSet X_i`. -/
theorem exists_lipschitz_const_productSet {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {X_i : Fin n → Set ℝ} (hX : ∀ i, IsCompact (X_i i))
    (hg_lip : ∀ z, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L (gradient g) (Metric.ball z r)) :
    ∃ barL_g > (0 : ℝ),
      LipschitzOnWith barL_g.toNNReal (gradient g) (Optimization.productSet X_i) := by
  obtain ⟨L, hL⟩ := lipschitz_on_compact_of_locally_lipschitz (productSet_isCompact hX)
    (Set.subset_univ (Optimization.productSet X_i)) fun z _ ↦
      let ⟨r, hr, Lz, hLz⟩ := hg_lip z; ⟨r, hr, Lz, Set.subset_univ _, hLz⟩
  refine ⟨max (L : ℝ) 1, by positivity, hL.weaken ?_⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  exact le_max_left (L : ℝ) 1

end ProductConstraintAndAssumptions

section ConstrainedDynamicsAndTrigger

/-- Sample-and-hold projected gradient vector field on `Optimization.productSet X_i` with frozen
coupling gradient `gradient g xk`, defined using proof-irrelevant `Optimization.metricProj`. -/
noncomputable def constrainedStageField {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (X_i : Fin n → Set ℝ)
    (lam : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (Optimization.productSet X_i)
    (x - lam • (separableGrad f x + gradient g xk)) - x

/-- Definitional unfolding of `constrainedStageField`. -/
lemma constrainedStageField_def {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (X_i : Fin n → Set ℝ)
    (lam : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    constrainedStageField f g X_i lam xk x =
      Optimization.metricProj (Optimization.productSet X_i)
        (x - lam • (separableGrad f x + gradient g xk)) - x :=
  rfl

/-- Agent `i`'s local projected step `metricProj (X_i i) (r - lam * (f_i'(r) + (∇g(xk))_i)) - r`.
-/
noncomputable def constrainedAgentStep {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (X_i : Fin n → Set ℝ)
    (lam : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (i : Fin n) (r : ℝ) : ℝ :=
  Optimization.metricProj (X_i i) (r - lam * (deriv (f i) r + gradient g xk i)) - r

/-- Definitional unfolding of `constrainedAgentStep`. -/
lemma constrainedAgentStep_def {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (X_i : Fin n → Set ℝ)
    (lam : ℝ) (xk : EuclideanSpace ℝ (Fin n)) (i : Fin n) (r : ℝ) :
    constrainedAgentStep f g X_i lam xk i r =
      Optimization.metricProj (X_i i) (r - lam * (deriv (f i) r + gradient g xk i)) - r :=
  rfl

/-- Coordinate evaluation of `constrainedStageField` equals `constrainedAgentStep` whenever every
local constraint set `X_i j` is nonempty, closed, and convex. -/
theorem constrainedStageField_apply {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) {X_i : Fin n → Set ℝ}
    (hne : ∀ i, (X_i i).Nonempty) (hclosed : ∀ i, IsClosed (X_i i))
    (hconv : ∀ i, Convex ℝ (X_i i))
    (lam : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    constrainedStageField f g X_i lam xk x i =
      constrainedAgentStep f g X_i lam xk i (x i) := by
  rw [constrainedStageField_def, constrainedAgentStep_def, PiLp.sub_apply,
    Optimization.metricProj_productSet hne hclosed hconv]; rfl

/-- Closed-loop trajectory predicate for the constrained decentralized event-triggered projected
gradient dynamics: `x` is continuous on `[0, ∞)`, `(t, K)` is a `ValidTriggerSchedule`, `x` solves
the frozen-coupling projected ODE on each open stage interval `(t k, t (k + 1))` (and on
`(t K₀, ∞)` if `K = some K₀`), no agent satisfies the nonzero triggering equality in the interior
of any stage, and at every trigger time `t (k + 1)` some agent satisfies it. -/
def IsConstrainedEventTriggeredTrajectory {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (X_i : Fin n → Set ℝ)
    (lam σ barL_g : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℕ → ℝ) (K : Option ℕ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧ ValidTriggerSchedule t K ∧
    (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)),
      HasDerivAt x (constrainedStageField f g X_i lam (x (t k)) (x s)) s) ∧
    (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀),
      HasDerivAt x (constrainedStageField f g X_i lam (x (t K₀)) (x s)) s) ∧
    (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)), ∀ i : Fin n,
      ¬ (lam * barL_g * |x s i - x (t k) i| =
          σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x s i)| ∧
        σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x s i)| ≠ 0)) ∧
    (∀ k, stageActive K k → ∃ i : Fin n,
      lam * barL_g * |x (t (k + 1)) i - x (t k) i| =
        σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x (t (k + 1)) i)| ∧
      σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x (t (k + 1)) i)| ≠ 0) ∧
    (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀), ∀ i : Fin n,
      ¬ (lam * barL_g * |x s i - x (t K₀) i| =
          σ * |constrainedAgentStep f g X_i lam (x (t K₀)) i (x s i)| ∧
        σ * |constrainedAgentStep f g X_i lam (x (t K₀)) i (x s i)| ≠ 0))

/-- Definitional unfolding of `IsConstrainedEventTriggeredTrajectory`. -/
lemma isConstrainedEventTriggeredTrajectory_def {n : ℕ} (f : Fin n → ℝ → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (X_i : Fin n → Set ℝ)
    (lam σ barL_g : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℕ → ℝ) (K : Option ℕ) :
    IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K =
      (ContinuousOn x (Set.Ici 0) ∧ ValidTriggerSchedule t K ∧
        (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)),
          HasDerivAt x (constrainedStageField f g X_i lam (x (t k)) (x s)) s) ∧
        (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀),
          HasDerivAt x (constrainedStageField f g X_i lam (x (t K₀)) (x s)) s) ∧
        (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)), ∀ i : Fin n,
          ¬ (lam * barL_g * |x s i - x (t k) i| =
              σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x s i)| ∧
            σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x s i)| ≠ 0)) ∧
        (∀ k, stageActive K k → ∃ i : Fin n,
          lam * barL_g * |x (t (k + 1)) i - x (t k) i| =
            σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x (t (k + 1)) i)| ∧
          σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x (t (k + 1)) i)| ≠ 0) ∧
        (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀), ∀ i : Fin n,
          ¬ (lam * barL_g * |x s i - x (t K₀) i| =
              σ * |constrainedAgentStep f g X_i lam (x (t K₀)) i (x s i)| ∧
            σ * |constrainedAgentStep f g X_i lam (x (t K₀)) i (x s i)| ≠ 0))) :=
  rfl

/-- Logical equivalence unfolding `IsConstrainedEventTriggeredTrajectory`. -/
@[simp, grind =]
lemma isConstrainedEventTriggeredTrajectory_iff {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {lam σ barL_g : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {t : ℕ → ℝ} {K : Option ℕ} :
    IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K ↔
      ContinuousOn x (Set.Ici 0) ∧ ValidTriggerSchedule t K ∧
        (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)),
          HasDerivAt x (constrainedStageField f g X_i lam (x (t k)) (x s)) s) ∧
        (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀),
          HasDerivAt x (constrainedStageField f g X_i lam (x (t K₀)) (x s)) s) ∧
        (∀ k, stageActive K k → ∀ s ∈ Set.Ioo (t k) (t (k + 1)), ∀ i : Fin n,
          ¬ (lam * barL_g * |x s i - x (t k) i| =
              σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x s i)| ∧
            σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x s i)| ≠ 0)) ∧
        (∀ k, stageActive K k → ∃ i : Fin n,
          lam * barL_g * |x (t (k + 1)) i - x (t k) i| =
            σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x (t (k + 1)) i)| ∧
          σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x (t (k + 1)) i)| ≠ 0) ∧
        (∀ K₀, K = some K₀ → ∀ s ∈ Set.Ioi (t K₀), ∀ i : Fin n,
          ¬ (lam * barL_g * |x s i - x (t K₀) i| =
              σ * |constrainedAgentStep f g X_i lam (x (t K₀)) i (x s i)| ∧
            σ * |constrainedAgentStep f g X_i lam (x (t K₀)) i (x s i)| ≠ 0)) :=
  Iff.rfl

end ConstrainedDynamicsAndTrigger

section DecentralizedTriggerAnalysis

section Private

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}

private lemma hasGradientAt_add
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ} {g₁ g₂ x : EuclideanSpace ℝ (Fin n)}
    (hh₁ : HasGradientAt h₁ g₁ x) (hh₂ : HasGradientAt h₂ g₂ x) :
    HasGradientAt (fun y ↦ h₁ y + h₂ y) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hh₁.hasFDerivAt.add hh₂.hasFDerivAt

private lemma hasGradientAt_inner_const (c x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ inner ℝ c y) c x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (innerSL ℝ c : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) c := by
    ext y; simp [InnerProductSpace.toDual_apply_apply]
  rw [← heq]; exact (innerSL ℝ c).hasFDerivAt

private lemma projGradField_frozenObjective_eq
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_diff : ∀ i, Differentiable ℝ (f i)) (lam : ℝ) (xk x : EuclideanSpace ℝ (Fin n)) :
    projGradField (Optimization.productSet X_i)
        (Optimization.nonempty_productSet_iff.mpr fun i ↦ (hX i).1)
        (productSet_isCompact fun i ↦ (hX i).2.1).isClosed
        (Optimization.convex_productSet fun i ↦ (hX i).2.2)
        (fun y ↦ separableCost f y + inner ℝ (gradient g xk) y) lam x =
      constrainedStageField f g X_i lam xk x := by
  have hgrad : HasGradientAt
      (fun y ↦ separableCost f y + inner ℝ (gradient g xk) y)
      (separableGrad f x + gradient g xk) x :=
    hasGradientAt_add
      (hasGradientAt_separableCost fun i ↦ (hf_diff i).differentiableAt)
      (hasGradientAt_inner_const (gradient g xk) x)
  rw [projGradField_def, constrainedStageField_def, hgrad.gradient,
    Optimization.metricProj_eq_hilbertProjection
      (Optimization.nonempty_productSet_iff.mpr fun i ↦ (hX i).1)
      (productSet_isCompact fun i ↦ (hX i).2.1).isClosed
      (Optimization.convex_productSet fun i ↦ (hX i).2.2)]

private lemma lipschitzOnWith_deriv_of_contDiff_two {φ : ℝ → ℝ} {S : Set ℝ}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hφ : ContDiff ℝ 2 φ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (deriv φ) S := by
  have hd1 := ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨0, by simp⟩
  · obtain ⟨M, hM⟩ := hS_comp.bddAbove_image
      ((contDiff_succ_iff_deriv (n := 0)).mp hd1).2.2.continuous.norm.continuousOn
    exact ⟨⟨max M 0, le_max_right M 0⟩, hS_conv.lipschitzOnWith_of_nnNorm_deriv_le
      (fun r _ ↦ (hd1.differentiable one_ne_zero).differentiableAt)
      fun r hr ↦ (hM (mem_image_of_mem _ hr)).trans (le_max_left M 0)⟩

private lemma lipschitzOnWith_constrainedAgentStep
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) {lam : ℝ} (hlam : 0 ≤ lam)
    (xk : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∃ C : ℝ≥0, LipschitzOnWith C (constrainedAgentStep f g X_i lam xk i) (X_i i) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_deriv_of_contDiff_two (hX i).2.1 (hX i).2.2 (hf_c2 i)
  refine ⟨2 + lam.toNNReal * L, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
  simp only [constrainedAgentStep_def, Real.dist_eq, NNReal.coe_add, NNReal.coe_ofNat,
    NNReal.coe_mul, Real.coe_toNNReal lam hlam]
  set p := Optimization.metricProj (X_i i)
  set p_a := p (a - lam * (deriv (f i) a + gradient g xk i))
  set p_b := p (b - lam * (deriv (f i) b + gradient g xk i))
  have hp : |p_a - p_b| ≤ |(a - lam * (deriv (f i) a + gradient g xk i)) -
      (b - lam * (deriv (f i) b + gradient g xk i))| := by
    simpa [p_a, p_b, Real.dist_eq] using
      (Optimization.lipschitzWith_one_metricProj (X_i i)).dist_le_mul _ _
  have hd : |deriv (f i) a - deriv (f i) b| ≤ (L : ℝ) * |a - b| := by
    simpa [Real.dist_eq] using hL.dist_le_mul a ha b hb
  have harg : |(a - lam * (deriv (f i) a + gradient g xk i)) -
      (b - lam * (deriv (f i) b + gradient g xk i))| ≤ (1 + lam * (L : ℝ)) * |a - b| := by
    rw [show (a - lam * (deriv (f i) a + gradient g xk i)) -
        (b - lam * (deriv (f i) b + gradient g xk i)) =
      (a - b) - lam * (deriv (f i) a - deriv (f i) b) by ring]
    have htri := abs_sub (a - b) (lam * (deriv (f i) a - deriv (f i) b))
    rw [abs_mul, abs_of_nonneg hlam] at htri; nlinarith
  rw [show (p_a - a) - (p_b - b) = (p_a - p_b) - (a - b) by ring]
  have htri := abs_sub (p_a - p_b) (a - b); linarith

private lemma productSet_invariant_on_Icc
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_diff : ∀ i, Differentiable ℝ (f i))
    {lam a b : ℝ} (hab : a ≤ b) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_cont : ContinuousOn x (Icc a b)) (hxa : x a ∈ Optimization.productSet X_i)
    (hx_ode : ∀ s ∈ Ioo a b, HasDerivAt x (constrainedStageField f g X_i lam (x a) (x s)) s) :
    ∀ s ∈ Icc a b, x s ∈ Optimization.productSet X_i := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · intro s hs; rw [Icc_self, mem_singleton_iff] at hs; rwa [hs]
  · let Ω := Optimization.productSet X_i
    have hne : Ω.Nonempty := Optimization.nonempty_productSet_iff.mpr fun i ↦ (hX i).1
    have hclosed : IsClosed Ω := (productSet_isCompact fun i ↦ (hX i).2.1).isClosed
    have hconv : Convex ℝ Ω := Optimization.convex_productSet fun i ↦ (hX i).2.2
    let h_obj : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ separableCost f y + inner ℝ (gradient g (x a)) y
    have hoo : ∀ s ∈ Ioo a b, x s ∈ Ω := fun s hs ↦ by
      have hev : ∀ᶠ a' in 𝓝[>] a,
          Metric.infDist (x s) Ω ≤ Real.exp (-(s - a')) * Metric.infDist (x a') Ω := by
        filter_upwards [Ioo_mem_nhdsGT hs.1] with a' ha'
        have hz_ode : ∀ τ ∈ Icc 0 (s - a'),
            HasDerivAt (fun r ↦ x (a' + r)) (projGradField Ω hne hclosed hconv h_obj lam
              (x (a' + τ))) τ := fun τ hτ ↦ by
          have hc := (hx_ode (a' + τ) ⟨ha'.1.trans_le (by linarith [hτ.1]),
            (by linarith [hτ.2] : a' + τ ≤ s).trans_lt hs.2⟩).scomp τ
              (by simpa using (hasDerivAt_id τ).const_add a')
          rw [one_smul] at hc; rw [projGradField_frozenObjective_eq hX hf_diff]; exact hc
        simpa [add_sub_cancel] using (thm_invariant_part_i hne hclosed hconv lam
          (T := s - a') hz_ode).1 (s - a') ⟨sub_nonneg.mpr ha'.2.le, le_rfl⟩
      have hx_tend : Tendsto x (𝓝[>] a) (𝓝 (x a)) :=
        (hx_cont a (left_mem_Icc.mpr hab_lt.le)).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioo_mem_nhdsGT hs.1) fun u hu ↦ ⟨hu.1.le, hu.2.le.trans hs.2.le⟩)
      have hlim : Tendsto (fun a' ↦ Real.exp (-(s - a')) * Metric.infDist (x a') Ω)
          (𝓝[>] a) (𝓝 0) := by
        have hexp : Continuous (fun a' : ℝ ↦ Real.exp (-(s - a'))) := by fun_prop
        have hmul := ((hexp.tendsto a).mono_left nhdsWithin_le_nhds).mul
          (((Metric.continuous_infDist_pt Ω).tendsto (x a)).comp hx_tend)
        rwa [Metric.infDist_zero_of_mem hxa, mul_zero] at hmul
      exact (hclosed.mem_iff_infDist_zero hne).mpr
        (le_antisymm (ge_of_tendsto hlim hev) Metric.infDist_nonneg)
    have hxb : x b ∈ Ω := hclosed.mem_of_tendsto
      ((hx_cont b (right_mem_Icc.mpr hab_lt.le)).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioo_mem_nhdsLT hab_lt) fun u hu ↦ ⟨hu.1.le, hu.2.le⟩))
      (eventually_of_mem (Ioo_mem_nhdsLT hab_lt) hoo)
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hsa
    · exact hxa
    · rcases hs.2.eq_or_lt with rfl | hsb
      · exact hxb
      · exact hoo s ⟨hsa, hsb⟩

private lemma agent_step_gronwall_on_Icc
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    {lam a b : ℝ} (hab : a ≤ b) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_mem : ∀ s ∈ Icc a b, x s ∈ Optimization.productSet X_i)
    (hx_ode : ∀ s ∈ Ioo a b, HasDerivAt x (constrainedStageField f g X_i lam (x a) (x s)) s)
    (i : Fin n) {C : ℝ≥0}
    (hC_lip : LipschitzOnWith C (constrainedAgentStep f g X_i lam (x a) i) (X_i i)) :
    (constrainedAgentStep f g X_i lam (x a) i (x a i) = 0 →
      ∀ s ∈ Icc a b, x s i = x a i) ∧
    (constrainedAgentStep f g X_i lam (x a) i (x a i) ≠ 0 →
      (∀ s ∈ Icc a b, constrainedAgentStep f g X_i lam (x a) i (x s i) ≠ 0) ∧
      |x b i - x a i| ≤
        |constrainedAgentStep f g X_i lam (x a) i (x b i)| *
          ∫ u in a..b, Real.exp ((C : ℝ) * (b - u))) := by
  let φ : ℝ → ℝ := constrainedAgentStep f g X_i lam (x a) i
  have hx_i_cont : ContinuousOn (fun s ↦ x s i) (Icc a b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_cont
  have hx_i_ode : ∀ s ∈ Ioo a b, HasDerivAt (fun r ↦ x r i) (φ (x s i)) s := fun s hs ↦ by
    have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hx_ode s hs)
    dsimp only [φ]
    rw [← constrainedStageField_apply f g (fun j ↦ (hX j).1) (fun j ↦ (hX j).2.1.isClosed)
      (fun j ↦ (hX j).2.2) lam (x a) (x s) i]
    exact hd
  have hφ_cont : ContinuousOn (fun s ↦ φ (x s i)) (Icc a b) :=
    hC_lip.continuousOn.comp hx_i_cont (fun s hs ↦ hx_mem s hs i)
  have hint_ab : IntervalIntegrable (fun u ↦ φ (x u i)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hφ_cont.integrableOn_Icc
  refine ⟨fun h0 s hs ↦ ?_, fun hne ↦ ?_⟩
  · let u : ℝ → ℝ := fun r ↦ x r i - x a i
    have hu_cont : ContinuousOn u (Icc a b) := hx_i_cont.sub continuousOn_const
    have hstep := abs_sub_le_integral_of_hasDerivAt hu_cont
      (fun r hr ↦ (hx_i_ode r hr).sub_const (x a i)) hint_ab (fun r hr ↦ by
        simpa [Real.dist_eq, h0, u] using hC_lip.dist_le_mul (x r i)
          (hx_mem r (Ioo_subset_Icc_self hr) i) (x a i) (hx_mem a (left_mem_Icc.mpr hab) i))
    let ψ : ℝ → ℝ := fun τ ↦ |u (a + τ)|
    have hshift : ContinuousOn (fun τ : ℝ ↦ a + τ) (Icc 0 (b - a)) :=
      (continuous_const.add continuous_id).continuousOn
    have hψ_cont : ContinuousOn ψ (Icc 0 (b - a)) :=
      (hu_cont.comp hshift (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).abs
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (c := 0) hψ_cont C.2
      (fun τ hτ ↦ by
        have h1 := hstep a (a + τ) le_rfl (by linarith [hτ.1]) (by linarith [hτ.2])
        simp only [u, sub_self, sub_zero] at h1
        have hc := intervalIntegral.integral_comp_add_left (fun r ↦ |x r i - x a i|) a
          (a := 0) (b := τ)
        rw [add_zero] at hc; dsimp only [ψ, u]; rw [zero_add, hc]; exact h1)
      (s - a) ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 a⟩
    simp only [ψ, u, add_sub_cancel, zero_mul, abs_nonpos_iff] at hgr; exact sub_eq_zero.mp hgr
  · have hbg := backward_gronwall_abs_bound hφ_cont C.2 fun r s har hrs hsb ↦ by
      have hsub_rs : Icc r s ⊆ Icc a b := fun τ hτ ↦ ⟨har.trans hτ.1, hτ.2.trans hsb⟩
      have hftc : ∫ τ in r..s, φ (x τ i) = x s i - x r i :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrs (hx_i_cont.mono hsub_rs)
          (fun τ hτ ↦ hx_i_ode τ ⟨har.trans_lt hτ.1, hτ.2.trans_le hsb⟩)
          (hint_ab.mono_set (by rwa [uIcc_of_le hab, uIcc_of_le hrs]))
      have hlip := hC_lip.dist_le_mul (x s i) (hx_mem s (hsub_rs (right_mem_Icc.mpr hrs)) i)
        (x r i) (hx_mem r (hsub_rs (left_mem_Icc.mpr hrs)) i)
      simp only [Real.dist_eq] at hlip
      calc |φ (x s i) - φ (x r i)| ≤ (C : ℝ) * |x s i - x r i| := hlip
        _ = (C : ℝ) * |∫ τ in r..s, φ (x τ i)| := by rw [hftc]
        _ ≤ (C : ℝ) * ∫ τ in r..s, |φ (x τ i)| :=
            mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hrs) C.2
    have hftc_ab :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hx_i_cont hx_i_ode hint_ab
    exact ⟨hbg.2.1 hne, by simpa [hftc_ab] using hbg.2.2 b (right_mem_Icc.mpr hab)⟩

private lemma agent_coord_persist_and_nonzero_on_Icc
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) {lam a b : ℝ} (hlam : 0 ≤ lam) (hab : a ≤ b)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx_cont : ContinuousOn x (Icc a b))
    (hx_mem : ∀ s ∈ Icc a b, x s ∈ Optimization.productSet X_i)
    (hx_ode : ∀ s ∈ Ioo a b, HasDerivAt x (constrainedStageField f g X_i lam (x a) (x s)) s)
    (i : Fin n) :
    (constrainedAgentStep f g X_i lam (x a) i (x a i) = 0 →
      ∀ s ∈ Icc a b, x s i = x a i) ∧
    (constrainedAgentStep f g X_i lam (x a) i (x a i) ≠ 0 →
      ∀ s ∈ Icc a b, constrainedAgentStep f g X_i lam (x a) i (x s i) ≠ 0) := by
  obtain ⟨C, hC_lip⟩ := lipschitzOnWith_constrainedAgentStep hX hf_c2 hlam (x a) i
  have h := agent_step_gronwall_on_Icc hX hab hx_cont hx_mem hx_ode i hC_lip
  exact ⟨h.1, fun hne ↦ (h.2 hne).1⟩

private lemma trigger_bound_on_Icc
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i)) {lam σ barL_g a b : ℝ}
    (hlam : 0 < lam) (hσ : 0 < σ) (hbarL_nn : 0 ≤ barL_g)
    (hbarL_lip : LipschitzOnWith barL_g.toNNReal (gradient g) (Optimization.productSet X_i))
    (hab : a ≤ b) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx_cont : ContinuousOn x (Icc a b))
    (hx_mem : ∀ s ∈ Icc a b, x s ∈ Optimization.productSet X_i)
    (hx_ode : ∀ s ∈ Ioo a b, HasDerivAt x (constrainedStageField f g X_i lam (x a) (x s)) s)
    (h_notrig : ∀ s ∈ Ioo a b, ∀ i : Fin n,
      ¬ (lam * barL_g * |x s i - x a i| =
          σ * |constrainedAgentStep f g X_i lam (x a) i (x s i)| ∧
        σ * |constrainedAgentStep f g X_i lam (x a) i (x s i)| ≠ 0)) :
    (∀ s ∈ Icc a b, ∀ i : Fin n,
      lam * barL_g * |x s i - x a i| ≤
        σ * |constrainedAgentStep f g X_i lam (x a) i (x s i)|) ∧
    (∀ s ∈ Icc a b,
      lam * barL_g * ‖x s - x a‖ ≤
        σ * ‖constrainedStageField f g X_i lam (x a) (x s)‖) ∧
    (∀ s ∈ Icc a b,
      lam * ‖gradient g (x s) - gradient g (x a)‖ ≤
        σ * ‖constrainedStageField f g X_i lam (x a) (x s)‖) := by
  have hcoord : ∀ s ∈ Icc a b, ∀ i : Fin n,
      lam * barL_g * |x s i - x a i| ≤
        σ * |constrainedAgentStep f g X_i lam (x a) i (x s i)| := fun s hs i ↦ by
    let φ : ℝ → ℝ := constrainedAgentStep f g X_i lam (x a) i
    obtain ⟨hpers, hnz⟩ := agent_coord_persist_and_nonzero_on_Icc hX hf_c2 hlam.le hab
      hx_cont hx_mem hx_ode i
    by_cases h0 : φ (x a i) = 0
    · rw [hpers h0 s hs, sub_self, abs_zero, mul_zero]; exact mul_nonneg hσ.le (abs_nonneg _)
    · obtain ⟨_, hC_lip⟩ := lipschitzOnWith_constrainedAgentStep hX hf_c2 hlam.le (x a) i
      have hx_i_cont : ContinuousOn (fun r ↦ x r i) (Icc a b) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_cont
      let ψ : ℝ → ℝ := fun r ↦ lam * barL_g * |x r i - x a i| - σ * |φ (x r i)|
      have hψ_cont : ContinuousOn ψ (Icc a b) :=
        (continuousOn_const.mul (hx_i_cont.sub continuousOn_const).abs).sub
          (continuousOn_const.mul
            (hC_lip.continuousOn.comp hx_i_cont fun r hr ↦ hx_mem r hr i).abs)
      have hψ_a : ψ a < 0 := by
        simp only [ψ, sub_self, abs_zero, mul_zero, zero_sub, neg_lt_zero]
        exact mul_pos hσ (abs_pos.mpr h0)
      by_contra hgt; push Not at hgt
      have has : a < s := hs.1.eq_or_lt.elim (fun heq ↦ by
        have : 0 < ψ s := sub_pos.mpr hgt; rw [← heq] at this; linarith) id
      obtain ⟨s₁, hs₁_oo, hs₁_eq⟩ := intermediate_value_Ioo has.le
        (hψ_cont.mono (Icc_subset_Icc_right hs.2)) ⟨hψ_a, sub_pos.mpr hgt⟩
      have hs₁_ab : s₁ ∈ Ioo a b := ⟨hs₁_oo.1, hs₁_oo.2.trans_le hs.2⟩
      exact h_notrig s₁ hs₁_ab i ⟨sub_eq_zero.mp hs₁_eq,
        mul_ne_zero hσ.ne' (abs_ne_zero.mpr (hnz h0 s₁ (Ioo_subset_Icc_self hs₁_ab)))⟩
  have hcent : ∀ s ∈ Icc a b,
      lam * barL_g * ‖x s - x a‖ ≤
        σ * ‖constrainedStageField f g X_i lam (x a) (x s)‖ := fun s hs ↦ by
    set z := constrainedStageField f g X_i lam (x a) (x s)
    have hsq : (lam * barL_g * ‖x s - x a‖) ^ 2 ≤ (σ * ‖z‖) ^ 2 := by
      rw [mul_pow, mul_pow σ, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_pow, ← mul_pow,
        constrainedStageField_apply f g (fun j ↦ (hX j).1) (fun j ↦ (hX j).2.1.isClosed)
          (fun j ↦ (hX j).2.2)]
      exact pow_le_pow_left₀ (by positivity) (hcoord s hs i) 2
    have h_lhs_nn : 0 ≤ lam * barL_g * ‖x s - x a‖ := by positivity
    have h_rhs_nn : 0 ≤ σ * ‖z‖ := by positivity
    nlinarith
  refine ⟨hcoord, hcent, fun s hs ↦ ?_⟩
  have hlip := hbarL_lip.dist_le_mul (x s) (hx_mem s hs) (x a) (hx_mem a (left_mem_Icc.mpr hab))
  simp only [dist_eq_norm, Real.coe_toNNReal barL_g hbarL_nn] at hlip
  calc lam * ‖gradient g (x s) - gradient g (x a)‖
      ≤ lam * (barL_g * ‖x s - x a‖) := mul_le_mul_of_nonneg_left hlip hlam.le
    _ = lam * barL_g * ‖x s - x a‖ := by ring
    _ ≤ σ * ‖constrainedStageField f g X_i lam (x a) (x s)‖ := hcent s hs

private lemma vi_lyapunov_deriv_bound
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_diff : ∀ i, Differentiable ℝ (f i)) (hg_diff : Differentiable ℝ g)
    {lam σ : ℝ} (hlam : 0 < lam) (hσ_lt : σ < 1)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {a s : ℝ}
    (hxs : x s ∈ Optimization.productSet X_i)
    (hx_ode : HasDerivAt x (constrainedStageField f g X_i lam (x a) (x s)) s)
    (herr : lam * ‖gradient g (x s) - gradient g (x a)‖ ≤
      σ * ‖constrainedStageField f g X_i lam (x a) (x s)‖) :
    HasDerivAt (fun r ↦ separableCost f (x r) + g (x r))
      (inner ℝ (separableGrad f (x s) + gradient g (x s))
        (constrainedStageField f g X_i lam (x a) (x s))) s ∧
    inner ℝ (separableGrad f (x s) + gradient g (x s))
      (constrainedStageField f g X_i lam (x a) (x s)) ≤
      -((1 - σ) / lam) * ‖constrainedStageField f g X_i lam (x a) (x s)‖ ^ 2 ∧
    inner ℝ (separableGrad f (x s) + gradient g (x s))
      (constrainedStageField f g X_i lam (x a) (x s)) ≤ 0 := by
  have hderiv := hasDerivAt_comp_gradient (hasGradientAt_add
    (hasGradientAt_separableCost fun i ↦ (hf_diff i).differentiableAt)
    (hg_diff (x s)).hasGradientAt) hx_ode
  set z := constrainedStageField f g X_i lam (x a) (x s)
  set w := separableGrad f (x s) + gradient g (x a)
  set u := x s - lam • w
  set p := Optimization.metricProj (Optimization.productSet X_i) u
  have hproj' : lam * inner ℝ w z ≤ -‖z‖ ^ 2 := by
    have hproj := Optimization.inner_sub_metricProj_le_zero
      (Optimization.nonempty_productSet_iff.mpr fun i ↦ (hX i).1)
      (productSet_isCompact fun i ↦ (hX i).2.1).isClosed
      (Optimization.convex_productSet fun i ↦ (hX i).2.2) u hxs
    change inner ℝ (u - p) (x s - p) ≤ 0 at hproj
    rw [show u - p = -z - lam • w by simp only [u]; change _ = -(p - x s) - _; abel,
      show x s - p = -z by change _ = -(p - x s); abel, inner_sub_left, inner_neg_left,
      inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, inner_neg_right,
      real_inner_smul_left] at hproj; linarith
  have hlam_inner : lam * inner ℝ (separableGrad f (x s) + gradient g (x s)) z ≤
      -(1 - σ) * ‖z‖ ^ 2 := by
    rw [show separableGrad f (x s) + gradient g (x s) =
        w + (gradient g (x s) - gradient g (x a)) by simp only [w]; abel, inner_add_left, mul_add]
    have h1 := mul_le_mul_of_nonneg_left
      (real_inner_le_norm (gradient g (x s) - gradient g (x a)) z) hlam.le
    have h2 : (lam * ‖gradient g (x s) - gradient g (x a)‖) * ‖z‖ ≤ (σ * ‖z‖) * ‖z‖ :=
      mul_le_mul_of_nonneg_right herr (norm_nonneg z)
    nlinarith [show lam * (‖gradient g (x s) - gradient g (x a)‖ * ‖z‖) =
      (lam * ‖gradient g (x s) - gradient g (x a)‖) * ‖z‖ by ring]
  have hdiv : inner ℝ (separableGrad f (x s) + gradient g (x s)) z ≤
      -((1 - σ) / lam) * ‖z‖ ^ 2 := by
    have := div_le_div_of_nonneg_right hlam_inner hlam.le
    rw [mul_div_cancel_left₀ _ hlam.ne'] at this; convert this using 1; ring
  exact ⟨hderiv, hdiv, hdiv.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr hσ_lt.le) hlam.le)) (sq_nonneg _))⟩

private lemma schedule_nonneg {t : ℕ → ℝ} {K : Option ℕ}
    (ht : ValidTriggerSchedule t K) (k : ℕ) : 0 ≤ t k := by
  obtain ⟨ht0, ht_inc, ht_const⟩ := ht
  induction k with
  | zero => rw [ht0]
  | succ k ih =>
      cases hK : K with
      | none => exact ih.trans (ht_inc k (by rw [hK]; trivial)).le
      | some K₀ =>
          by_cases hlt : k < K₀
          · exact ih.trans (ht_inc k (by rw [hK, stageActive_iff]; exact hlt)).le
          · push Not at hlt
            rw [ht_const K₀ hK (k + 1) (Nat.le_succ_of_le hlt), ht_const K₀ hK k hlt] at *; exact ih

private lemma schedule_stage_cover {t : ℕ → ℝ} {K : Option ℕ}
    (ht : ValidTriggerSchedule t K)
    (hcov : (∃ K₀, K = some K₀) ∨ Tendsto t atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    (∃ k, stageActive K k ∧ s ∈ Icc (t k) (t (k + 1))) ∨
      (∃ K₀, K = some K₀ ∧ t K₀ ≤ s) := by
  have h_of_ex : (∃ m : ℕ, s < t m) →
      ∃ k, stageActive K k ∧ s ∈ Icc (t k) (t (k + 1)) := fun hex ↦ by
    classical
    let m₀ := Nat.find hex
    have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero fun h0 ↦ by
      have hspec : s < t m₀ := Nat.find_spec hex; rw [h0, ht.1] at hspec; linarith
    let k := m₀ - 1
    have htk_le : t k ≤ s := not_lt.mp (Nat.find_min hex (Nat.sub_lt hm₀_pos zero_lt_one))
    have htk1_gt : s < t (k + 1) := by rw [Nat.sub_add_cancel hm₀_pos]; exact Nat.find_spec hex
    refine ⟨k, ?_, htk_le, htk1_gt.le⟩
    cases hK : K with
    | none => trivial
    | some K₀ =>
        rw [stageActive_iff]; by_contra hnot; push Not at hnot
        have h1 := ht.2.2 K₀ hK k hnot
        have h2 := ht.2.2 K₀ hK (k + 1) (Nat.le_succ_of_le hnot)
        linarith
  rcases hcov with ⟨K₀, hK⟩ | ht_lim
  · rcases lt_or_ge s (t K₀) with hlt | hge
    · exact Or.inl (h_of_ex ⟨K₀, hlt⟩)
    · exact Or.inr ⟨K₀, hK, hge⟩
  · obtain ⟨m, hm⟩ := (tendsto_atTop.mp ht_lim (s + 1)).exists
    exact Or.inl (h_of_ex ⟨m, by linarith⟩)

private lemma antitoneOn_Ici_zero_of_stages {t : ℕ → ℝ} {K : Option ℕ}
    (ht : ValidTriggerSchedule t K)
    (hcov : (∃ K₀, K = some K₀) ∨ Tendsto t atTop atTop) (φ : ℝ → ℝ)
    (hstage : ∀ k, stageActive K k → AntitoneOn φ (Icc (t k) (t (k + 1))))
    (htail : ∀ K₀, K = some K₀ → AntitoneOn φ (Ici (t K₀))) :
    AntitoneOn φ (Ici 0) := by
  have ht_mono : Monotone t := monotone_nat_of_le_succ fun k ↦ by
    cases hK : K with
    | none => exact (ht.2.1 k (by rw [hK]; trivial)).le
    | some K₀ =>
        by_cases hk : k < K₀
        · exact (ht.2.1 k (by rw [hK, stageActive_iff]; exact hk)).le
        · have hge := not_lt.mp hk
          rw [ht.2.2 K₀ hK k hge, ht.2.2 K₀ hK (k + 1) (hge.trans (Nat.le_succ k))]
  have htk : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → (∀ j < k₂, stageActive K j) →
      φ (t k₂) ≤ φ (t k₁) := fun k₁ k₂ hle hact ↦ by
    induction hle with
    | refl => exact le_rfl
    | @step m hm ih =>
        have hm_act := hact m (Nat.lt_succ_self m)
        exact ((hstage m hm_act) (left_mem_Icc.mpr (ht.2.1 m hm_act).le)
          (right_mem_Icc.mpr (ht.2.1 m hm_act).le) (ht.2.1 m hm_act).le).trans
          (ih fun j hj ↦ hact j (hj.trans (Nat.lt_succ_self m)))
  intro r hr s hs hrs
  rcases schedule_stage_cover ht hcov hs with ⟨k₂, hk₂, hs_mem⟩ | ⟨K₀, hK, hs_mem⟩
  · rcases schedule_stage_cover ht hcov hr with ⟨k₁, hk₁, hr_mem⟩ | ⟨K₀, hK, hr_mem⟩
    · rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hact : ∀ j < k₂, stageActive K j := fun j hj ↦ by
          cases hK : K with
          | none => trivial
          | some K₀ =>
              rw [hK, stageActive_iff] at hk₂
              rw [stageActive_iff]; omega
        exact ((hstage k₂ hk₂) (left_mem_Icc.mpr (ht.2.1 k₂ hk₂).le) hs_mem hs_mem.1).trans
          ((htk (k₁ + 1) k₂ hlt hact).trans
            ((hstage k₁ hk₁) hr_mem (right_mem_Icc.mpr (ht.2.1 k₁ hk₁).le) hr_mem.2))
      · exact hstage k₁ hk₁ hr_mem hs_mem hrs
      · rw [le_antisymm hrs (hs_mem.2.trans ((ht_mono hgt).trans hr_mem.1))]
    · have hk₂_le : k₂ + 1 ≤ K₀ := by rw [hK, stageActive_iff] at hk₂; exact hk₂
      rw [le_antisymm hrs (hs_mem.2.trans ((ht_mono hk₂_le).trans hr_mem))]
  · rcases schedule_stage_cover ht hcov hr with ⟨k₁, hk₁, hr_mem⟩ | ⟨K₀', hK', hr_mem⟩
    · have hk₁_le : k₁ + 1 ≤ K₀ := by rw [hK, stageActive_iff] at hk₁; exact hk₁
      exact (htail K₀ hK self_mem_Ici hs_mem hs_mem).trans
        ((htk (k₁ + 1) K₀ hk₁_le fun j hj ↦ by rw [hK, stageActive_iff]; exact hj).trans
          ((hstage k₁ hk₁) hr_mem (right_mem_Icc.mpr (ht.2.1 k₁ hk₁).le) hr_mem.2))
    · rw [hK'] at hK; cases hK; exact htail K₀ hK' hr_mem hs_mem hrs

private lemma feasible_on_all_stages
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_diff : ∀ i, Differentiable ℝ (f i)) {lam σ barL_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hx₀ : x 0 ∈ Optimization.productSet X_i)
    (htraj : IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K) :
    (∀ k, stageActive K k → ∀ s ∈ Icc (t k) (t (k + 1)),
      x s ∈ Optimization.productSet X_i) ∧
    (∀ K₀, K = some K₀ → ∀ s ≥ t K₀, x s ∈ Optimization.productSet X_i) := by
  rcases htraj with ⟨hx_cont, ht, hode_stage, hode_tail, _, _, _⟩
  have hstage : ∀ k, stageActive K k →
      ∀ s ∈ Icc (t k) (t (k + 1)), x s ∈ Optimization.productSet X_i := fun k ↦ by
    induction k with
    | zero =>
        intro hk
        exact productSet_invariant_on_Icc hX hf_diff (ht.2.1 0 hk).le
          (hx_cont.mono fun s hs ↦ (schedule_nonneg ht 0).trans hs.1)
          (by simpa [ht.1] using hx₀) (hode_stage 0 hk)
    | succ k ih =>
        intro hk1
        have hk : stageActive K k := by
          cases hK : K with
          | none => trivial
          | some K₀ =>
              rw [hK, stageActive_iff] at hk1
              rw [stageActive_iff]; exact Nat.lt_of_succ_lt hk1
        exact productSet_invariant_on_Icc hX hf_diff (ht.2.1 (k + 1) hk1).le
          (hx_cont.mono fun s hs ↦ (schedule_nonneg ht (k + 1)).trans hs.1)
          (ih hk (t (k + 1)) (right_mem_Icc.mpr (ht.2.1 k hk).le)) (hode_stage (k + 1) hk1)
  refine ⟨hstage, fun K₀ hK s hs ↦ ?_⟩
  have hxtK₀ : x (t K₀) ∈ Optimization.productSet X_i := by
    cases K₀ with
    | zero => simpa [ht.1] using hx₀
    | succ m =>
        exact hstage m (by rw [hK, stageActive_iff]; exact Nat.lt_succ_self m)
          (t (m + 1)) (right_mem_Icc.mpr (ht.2.1 m
            (by rw [hK, stageActive_iff]; exact Nat.lt_succ_self m)).le)
  exact productSet_invariant_on_Icc hX hf_diff hs
    (hx_cont.mono fun u hu ↦ (schedule_nonneg ht K₀).trans hu.1) hxtK₀
    (fun u hu ↦ hode_tail K₀ hK u hu.1) s (right_mem_Icc.mpr hs)

private lemma feasible_global_of_cover
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_diff : ∀ i, Differentiable ℝ (f i)) {lam σ barL_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hx₀ : x 0 ∈ Optimization.productSet X_i)
    (htraj : IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K)
    (hcov : (∃ K₀, K = some K₀) ∨ Tendsto t atTop atTop) :
    ∀ s ≥ 0, x s ∈ Optimization.productSet X_i := fun s hs ↦ by
  obtain ⟨hstage, htail⟩ := feasible_on_all_stages hX hf_diff hx₀ htraj
  rcases schedule_stage_cover htraj.2.1 hcov hs with ⟨k, hk, hmem⟩ | ⟨K₀, hK, hge⟩
  · exact hstage k hk s hmem
  · exact htail K₀ hK s hge

private lemma continuous_totalCost
    (hf_diff : ∀ i, Differentiable ℝ (f i)) (hg_diff : Differentiable ℝ g) :
    Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ separableCost f y + g y) :=
  (continuous_iff_continuousAt.mpr fun _ ↦
    (hasGradientAt_separableCost fun i ↦ (hf_diff i).differentiableAt).continuousAt).add
    hg_diff.continuous

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s)
    (hf'_nonpos : ∀ s ∈ Ioo a b, f' s ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hf_cont
    (fun s hs ↦ by rw [interior_Icc] at hs; exact (hf_deriv s hs).hasDerivWithinAt)
    (fun s hs ↦ by rw [interior_Icc] at hs; exact hf'_nonpos s hs)

end Private

/-- Stage-level analysis for the constrained event-triggered projected dynamics: on any active
stage `[t k, t (k + 1)]`, the trajectory remains in `Optimization.productSet X_i`, each agent's
projected step persists (vanishing identically if zero at `t k` and remaining nonzero throughout if
nonzero at `t k`), both decentralized and centralized trigger bounds hold, the objective
derivative is bounded above by `-((1 - σ) / lam) * ‖zBar(s)‖ ^ 2 ≤ 0`, and the objective is
antitone. -/
theorem prop_trigger_constraints_stage {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam σ barL_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hass : ConstrainedAssumptions f g X_i xStar)
    (hbarL_nn : 0 ≤ barL_g)
    (hbarL_lip : LipschitzOnWith barL_g.toNNReal (gradient g) (Optimization.productSet X_i))
    (hlam : 0 < lam) (hσ : 0 < σ ∧ σ < 1) (hx₀ : x 0 ∈ Optimization.productSet X_i)
    (htraj : IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K)
    {k : ℕ} (hk : stageActive K k) :
    (∀ s ∈ Icc (t k) (t (k + 1)), x s ∈ Optimization.productSet X_i) ∧
    (∀ i : Fin n,
      constrainedAgentStep f g X_i lam (x (t k)) i (x (t k) i) = 0 →
        ∀ s ∈ Icc (t k) (t (k + 1)), x s i = x (t k) i) ∧
    (∀ i : Fin n,
      constrainedAgentStep f g X_i lam (x (t k)) i (x (t k) i) ≠ 0 →
        ∀ s ∈ Icc (t k) (t (k + 1)),
          constrainedAgentStep f g X_i lam (x (t k)) i (x s i) ≠ 0) ∧
    (∀ s ∈ Icc (t k) (t (k + 1)), ∀ i : Fin n,
      lam * barL_g * |x s i - x (t k) i| ≤
        σ * |constrainedAgentStep f g X_i lam (x (t k)) i (x s i)|) ∧
    (∀ s ∈ Icc (t k) (t (k + 1)),
      lam * barL_g * ‖x s - x (t k)‖ ≤
        σ * ‖constrainedStageField f g X_i lam (x (t k)) (x s)‖) ∧
    (∀ s ∈ Ioo (t k) (t (k + 1)),
      HasDerivAt (fun r ↦ separableCost f (x r) + g (x r))
        (inner ℝ (separableGrad f (x s) + gradient g (x s))
          (constrainedStageField f g X_i lam (x (t k)) (x s))) s ∧
      inner ℝ (separableGrad f (x s) + gradient g (x s))
        (constrainedStageField f g X_i lam (x (t k)) (x s)) ≤
        -((1 - σ) / lam) *
          ‖constrainedStageField f g X_i lam (x (t k)) (x s)‖ ^ 2 ∧
      inner ℝ (separableGrad f (x s) + gradient g (x s))
        (constrainedStageField f g X_i lam (x (t k)) (x s)) ≤ 0) ∧
    AntitoneOn (fun r ↦ separableCost f (x r) + g (x r)) (Icc (t k) (t (k + 1))) := by
  have hf_c2 := hass.2.2.1; have hX := hass.2.2.2.2.2.1
  have hf_diff : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hf_c2 i).differentiable two_ne_zero
  have hg_diff : Differentiable ℝ g := hass.2.2.2.1.differentiable_one
  have hab : t k ≤ t (k + 1) := (htraj.2.1.2.1 k hk).le
  have hsub : Icc (t k) (t (k + 1)) ⊆ Ici 0 := fun s hs ↦ (schedule_nonneg htraj.2.1 k).trans hs.1
  have hx_mem := (feasible_on_all_stages hX hf_diff hx₀ htraj).1 k hk
  have hpers_all := fun i ↦ agent_coord_persist_and_nonzero_on_Icc hX hf_c2 hlam.le hab
    (htraj.1.mono hsub) hx_mem (htraj.2.2.1 k hk) i
  obtain ⟨hcoord, hcent, herr⟩ := trigger_bound_on_Icc hX hf_c2 hlam hσ.1 hbarL_nn hbarL_lip
    hab (htraj.1.mono hsub) hx_mem (htraj.2.2.1 k hk) (htraj.2.2.2.2.1 k hk)
  have hlyap := fun s hs ↦ vi_lyapunov_deriv_bound hX hf_diff hg_diff hlam hσ.2
    (hx_mem s (Ioo_subset_Icc_self hs)) (htraj.2.2.1 k hk s hs) (herr s (Ioo_subset_Icc_self hs))
  exact ⟨hx_mem, fun i ↦ (hpers_all i).1, fun i ↦ (hpers_all i).2, hcoord, hcent, hlyap,
    antitoneOn_Icc_of_hasDerivAt_nonpos
      ((continuous_totalCost hf_diff hg_diff).comp_continuousOn (htraj.1.mono hsub))
      (fun s hs ↦ (hlyap s hs).1) (fun s hs ↦ (hlyap s hs).2.2)⟩

private lemma objective_antitoneOn_Ici {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam σ barL_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hass : ConstrainedAssumptions f g X_i xStar)
    (hbarL_nn : 0 ≤ barL_g)
    (hbarL_lip : LipschitzOnWith barL_g.toNNReal (gradient g) (Optimization.productSet X_i))
    (hlam : 0 < lam) (hσ : 0 < σ ∧ σ < 1) (hx₀ : x 0 ∈ Optimization.productSet X_i)
    (htraj : IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K)
    (hcov : (∃ K₀, K = some K₀) ∨ Tendsto t atTop atTop) :
    AntitoneOn (fun s ↦ separableCost f (x s) + g (x s)) (Ici 0) := by
  have hf_c2 := hass.2.2.1; have hX := hass.2.2.2.2.2.1
  have hf_diff : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hf_c2 i).differentiable two_ne_zero
  have hg_diff : Differentiable ℝ g := hass.2.2.2.1.differentiable_one
  have hfeas_tail := (feasible_on_all_stages hX hf_diff hx₀ htraj).2
  refine antitoneOn_Ici_zero_of_stages htraj.2.1 hcov _
    (fun k hk ↦
      (prop_trigger_constraints_stage hass hbarL_nn hbarL_lip hlam hσ hx₀ htraj hk).2.2.2.2.2.2)
    (fun K₀ hK r hr s hs hrs ↦ ?_)
  have hsub : Icc (t K₀) (s + 1) ⊆ Ici 0 := fun u hu ↦ (schedule_nonneg htraj.2.1 K₀).trans hu.1
  have htb := (trigger_bound_on_Icc hX hf_c2 hlam hσ.1 hbarL_nn hbarL_lip
    (by linarith [mem_Ici.mp hs] : t K₀ ≤ s + 1) (htraj.1.mono hsub)
    (fun u hu ↦ hfeas_tail K₀ hK u hu.1)
    (fun u hu ↦ htraj.2.2.2.1 K₀ hK u hu.1) (fun u hu ↦ htraj.2.2.2.2.2.2 K₀ hK u hu.1)).2.2
  have hvi := fun u (hu : u ∈ Ioo (t K₀) (s + 1)) ↦ vi_lyapunov_deriv_bound hX hf_diff hg_diff
    hlam hσ.2 (hfeas_tail K₀ hK u hu.1.le) (htraj.2.2.2.1 K₀ hK u hu.1)
    (htb u (Ioo_subset_Icc_self hu))
  exact antitoneOn_Icc_of_hasDerivAt_nonpos
    ((continuous_totalCost hf_diff hg_diff).comp_continuousOn (htraj.1.mono hsub))
    (fun u hu ↦ (hvi u hu).1) (fun u hu ↦ (hvi u hu).2.2)
    ⟨hr, hrs.trans (by linarith)⟩ ⟨hs, by linarith⟩ hrs

private lemma exists_sublevel_ball_on_productSet {n : ℕ} {X_i : Fin n → Set ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hF_cont : Continuous F) (hmin : ∀ y ∈ Optimization.productSet X_i, y ≠ xStar → F xStar < F y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z ∈ Optimization.productSet X_i, F z < F xStar + η → ‖z - xStar‖ < ε := by
  let C : Set (EuclideanSpace ℝ (Fin n)) :=
    Optimization.productSet X_i ∩ {y | ε ≤ ‖y - xStar‖}
  rcases C.eq_empty_or_nonempty with hC_empty | hC_ne
  · refine ⟨1, zero_lt_one, fun z hz _ ↦ by_contra fun hnot ↦ ?_⟩
    have hzC : z ∈ C := ⟨hz, not_lt.mp hnot⟩; rw [hC_empty] at hzC; exact hzC
  · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := ((productSet_isCompact fun i ↦ (hX i).2.1).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)).exists_isMinOn
      hC_ne hF_cont.continuousOn
    have hlt : 0 < F z₀ - F xStar := sub_pos.mpr (hmin z₀ hz₀_mem.1 fun heq ↦ by
      have hge : ε ≤ ‖z₀ - xStar‖ := hz₀_mem.2; simp [heq] at hge; linarith)
    exact ⟨F z₀ - F xStar, hlt, fun z hz hlt_z ↦ by_contra fun hnot ↦
      not_lt_of_ge (hz₀_min ⟨hz, not_lt.mp hnot⟩) (by linarith)⟩

/-- Lyapunov stability of the constrained optimizer `xStar` on `Optimization.productSet X_i` for
every positive step size `lam > 0` along all covered event-triggered trajectories. -/
theorem prop_trigger_constraints_stable {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam σ barL_g : ℝ}
    (hass : ConstrainedAssumptions f g X_i xStar)
    (hbarL_nn : 0 ≤ barL_g)
    (hbarL_lip : LipschitzOnWith barL_g.toNNReal (gradient g) (Optimization.productSet X_i))
    (hlam : 0 < lam) (hσ : 0 < σ ∧ σ < 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Optimization.productSet X_i, ‖x₀ - xStar‖ < δ →
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) (K : Option ℕ),
        x 0 = x₀ →
        IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K →
        ((∃ K₀, K = some K₀) ∨ Tendsto t atTop atTop) →
        ∀ s ≥ 0, ‖x s - xStar‖ < ε := by
  have hX := hass.2.2.2.2.2.1
  have hf_diff : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hass.2.2.1 i).differentiable two_ne_zero
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ separableCost f y + g y
  have hF_cont : Continuous F := continuous_totalCost hf_diff hass.2.2.2.1.differentiable_one
  intro ε hε
  obtain ⟨η, hη_pos, hη_sub⟩ := exists_sublevel_ball_on_productSet hX hF_cont hass.2.2.2.2.2.2.2 hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt η hη_pos
  refine ⟨δ, hδ_pos, fun x₀ hx₀ hdist x t K hx0 htraj hcov s hs ↦ ?_⟩
  have hx₀' : x 0 ∈ Optimization.productSet X_i := hx0 ▸ hx₀
  have hF_le : F (x s) ≤ F x₀ := by
    simpa [hx0] using
      objective_antitoneOn_Ici hass hbarL_nn hbarL_lip hlam hσ hx₀' htraj hcov self_mem_Ici hs hs
  have hF₀ : F x₀ < F xStar + η := by
    have h1 := hδ (by simpa [dist_eq_norm] using hdist); rw [Real.dist_eq] at h1
    linarith [(le_abs_self (F x₀ - F xStar)).trans_lt h1]
  exact hη_sub (x s) (feasible_global_of_cover hX hf_diff hx₀' htraj hcov s hs) (hF_le.trans_lt hF₀)

/-- Anytime feasibility, monotonic objective decrease, and Lyapunov stability of `xStar` for the
constrained event-triggered projected dynamics for every positive step size `lam > 0`. -/
theorem prop_trigger_constraints {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam σ barL_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hass : ConstrainedAssumptions f g X_i xStar)
    (hbarL_nn : 0 ≤ barL_g)
    (hbarL_lip : LipschitzOnWith barL_g.toNNReal (gradient g) (Optimization.productSet X_i))
    (hlam : 0 < lam) (hσ : 0 < σ ∧ σ < 1) (hx₀ : x 0 ∈ Optimization.productSet X_i)
    (htraj : IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K) :
    (∀ k, stageActive K k → ∀ s ∈ Icc (t k) (t (k + 1)),
      x s ∈ Optimization.productSet X_i) ∧
    (∀ K₀, K = some K₀ → ∀ s ≥ t K₀, x s ∈ Optimization.productSet X_i) ∧
    (((∃ K₀, K = some K₀) ∨ Tendsto t atTop atTop) →
      (∀ s ≥ 0, x s ∈ Optimization.productSet X_i) ∧
      AntitoneOn (fun s ↦ separableCost f (x s) + g (x s)) (Ici 0)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ Optimization.productSet X_i, ‖x₀ - xStar‖ < δ →
      ∀ (x' : ℝ → EuclideanSpace ℝ (Fin n)) (t' : ℕ → ℝ) (K' : Option ℕ),
        x' 0 = x₀ →
        IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x' t' K' →
        ((∃ K₀, K' = some K₀) ∨ Tendsto t' atTop atTop) →
        ∀ s ≥ 0, ‖x' s - xStar‖ < ε) :=
  let hf_diff := fun i ↦ (hass.2.2.1 i).differentiable two_ne_zero
  ⟨(feasible_on_all_stages hass.2.2.2.2.2.1 hf_diff hx₀ htraj).1,
   (feasible_on_all_stages hass.2.2.2.2.2.1 hf_diff hx₀ htraj).2,
   fun hcov ↦ ⟨feasible_global_of_cover hass.2.2.2.2.2.1 hf_diff hx₀ htraj hcov,
     objective_antitoneOn_Ici hass hbarL_nn hbarL_lip hlam hσ hx₀ htraj hcov⟩,
   prop_trigger_constraints_stable hass hbarL_nn hbarL_lip hlam hσ⟩

end DecentralizedTriggerAnalysis

section NonZenoAndConvergence

/-- Uniform upper bound `HBar = max_i max_{r ∈ X_i} f_i''(r)` on the second derivatives of the
local cost functions over the compact local constraint sets (`0` when `n = 0`). -/
noncomputable def constrainedHessBound {n : ℕ} (f : Fin n → ℝ → ℝ)
    (X_i : Fin n → Set ℝ) : ℝ :=
  if h : 0 < n then
    Finset.sup' Finset.univ ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun i ↦ sSup (Set.image (fun r ↦ deriv (deriv (f i)) r) (X_i i)))
  else 0

/-- Definitional unfolding of `constrainedHessBound`. -/
lemma constrainedHessBound_def {n : ℕ} (f : Fin n → ℝ → ℝ) (X_i : Fin n → Set ℝ) :
    constrainedHessBound f X_i =
      if h : 0 < n then
        Finset.sup' Finset.univ ⟨⟨0, h⟩, Finset.mem_univ _⟩
          (fun i ↦ sSup (Set.image (fun r ↦ deriv (deriv (f i)) r) (X_i i)))
      else 0 :=
  rfl

/-- Pointwise upper bound `f_i''(r) ≤ constrainedHessBound f X_i` for every `i` and `r ∈ X_i i`. -/
theorem second_deriv_le_constrainedHessBound {n : ℕ} {f : Fin n → ℝ → ℝ}
    {X_i : Fin n → Set ℝ}
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (i : Fin n) {r : ℝ} (hr : r ∈ X_i i) :
    deriv (deriv (f i)) r ≤ constrainedHessBound f X_i := by
  have hn : 0 < n := Fin.pos i
  rw [constrainedHessBound_def]; split_ifs
  have hd2_cont : Continuous (deriv (deriv (f i))) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp
      ((contDiff_succ_iff_deriv (n := 1)).mp (hf_c2 i)).2.2).2.2.continuous
  have hbdd := ((hX i).2.1.image hd2_cont).bddAbove
  exact (le_csSup hbdd (mem_image_of_mem _ hr)).trans
    (Finset.le_sup' (fun j ↦ sSup (Set.image (fun s ↦ deriv (deriv (f j)) s) (X_i j)))
      (Finset.mem_univ i))

/-- Nonnegativity of `constrainedHessBound` for convex `C^2` local costs on nonempty compact
constraint sets. -/
theorem constrainedHessBound_nonneg {n : ℕ} {f : Fin n → ℝ → ℝ} {X_i : Fin n → Set ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i)) :
    0 ≤ constrainedHessBound f X_i := by
  by_cases hn : 0 < n
  · obtain ⟨r₀, hr₀⟩ := (hX ⟨0, hn⟩).1
    have hmono : Monotone (deriv (f ⟨0, hn⟩)) := monotoneOn_univ.mp
      ((hf_conv ⟨0, hn⟩).monotoneOn_deriv fun r _ ↦ (hf_c2 ⟨0, hn⟩).differentiable two_ne_zero r)
    exact hmono.deriv_nonneg.trans (second_deriv_le_constrainedHessBound hf_c2 hX ⟨0, hn⟩ hr₀)
  · rw [constrainedHessBound_def, dite_eq_right fun h ↦ absurd h hn]

/-- Sharp minimum inter-event time `barTau = log(σ / (lam * barL_g) + 1)` for constrained
event-triggered coordination. -/
noncomputable def sharpConstrainedMIET (lam σ barL_g : ℝ) : ℝ :=
  Real.log (σ / (lam * barL_g) + 1)

/-- Definitional unfolding of `sharpConstrainedMIET`. -/
lemma sharpConstrainedMIET_def (lam σ barL_g : ℝ) :
    sharpConstrainedMIET lam σ barL_g = Real.log (σ / (lam * barL_g) + 1) :=
  rfl

/-- Strict positivity of `sharpConstrainedMIET` when `lam > 0`, `σ > 0`, and `barL_g > 0`. -/
theorem sharpConstrainedMIET_pos {lam σ barL_g : ℝ}
    (hlam : 0 < lam) (hσ : 0 < σ) (hbarL : 0 < barL_g) :
    0 < sharpConstrainedMIET lam σ barL_g := by
  rw [sharpConstrainedMIET_def]
  exact Real.log_pos (by linarith [div_pos hσ (mul_pos hlam hbarL)])

section Private

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}

private lemma lipschitzOnWith_one_constrainedAgentStep
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam * constrainedHessBound f X_i < 1)
    (xk : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    LipschitzOnWith 1 (constrainedAgentStep f g X_i lam xk i) (X_i i) := by
  have hf_diff : Differentiable ℝ (f i) := (hf_c2 i).differentiable two_ne_zero
  have hd1 := ((contDiff_succ_iff_deriv (n := 1)).mp (hf_c2 i)).2.2
  have hmono : Monotone (deriv (f i)) :=
    monotoneOn_univ.mp ((hf_conv i).monotoneOn_deriv fun r _ ↦ hf_diff r)
  have hd_lip : ∀ a ∈ X_i i, ∀ b ∈ X_i i,
      |deriv (f i) b - deriv (f i) a| ≤ constrainedHessBound f X_i * |b - a| := fun a ha b hb ↦ by
    simpa [Real.dist_eq] using (hX i).2.2.norm_image_sub_le_of_norm_deriv_le
      (fun r _ ↦ hd1.differentiable_one r) (fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg hmono.deriv_nonneg]
        exact second_deriv_le_constrainedHessBound hf_c2 hX i hr) ha hb
  have hordered : ∀ a ∈ X_i i, ∀ b ∈ X_i i, a ≤ b →
      |constrainedAgentStep f g X_i lam xk i b -
        constrainedAgentStep f g X_i lam xk i a| ≤ |b - a| := fun a ha b hb hab ↦ by
    let u : ℝ → ℝ := fun r ↦ r - lam * (deriv (f i) r + gradient g xk i)
    have hdu_le : u b - u a ≤ b - a := by
      have := mul_nonneg hlam_pos.le (sub_nonneg.mpr (hmono hab)); dsimp [u]; linarith
    have hdu_nn : 0 ≤ u b - u a := by
      have h1 : deriv (f i) b - deriv (f i) a ≤ constrainedHessBound f X_i * (b - a) := by
        have h := hd_lip a ha b hb; rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
        exact (le_abs_self _).trans h
      have := mul_le_mul_of_nonneg_left h1 hlam_pos.le
      have := mul_le_mul_of_nonneg_right hlam_lt.le (sub_nonneg.mpr hab); dsimp [u]
      linarith [show lam * (constrainedHessBound f X_i * (b - a)) =
        (lam * constrainedHessBound f X_i) * (b - a) by ring]
    set p_a := Optimization.metricProj (X_i i) (u a)
    set p_b := Optimization.metricProj (X_i i) (u b)
    have hfirm : (p_b - p_a) ^ 2 ≤ (u b - u a) * (p_b - p_a) := by
      simpa [p_a, p_b, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, mul_comm] using
        Optimization.norm_metricProj_sub_sq_le_inner (X_i i) (u b) (u a)
    have hdp_nn : 0 ≤ p_b - p_a := le_of_not_gt fun hneg ↦ by
      have : 0 < (p_b - p_a) ^ 2 := sq_pos_of_neg hneg
      have : (u b - u a) * (p_b - p_a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdu_nn hneg.le
      linarith
    have hdp_le : p_b - p_a ≤ b - a := (le_of_not_gt fun hgt ↦ by
      have : 0 < (p_b - p_a) * ((p_b - p_a) - (u b - u a)) :=
        mul_pos (hdu_nn.trans_lt hgt) (sub_pos.mpr hgt)
      nlinarith).trans hdu_le
    rw [constrainedAgentStep_def, constrainedAgentStep_def, abs_of_nonneg (sub_nonneg.mpr hab)]
    change |(p_b - b) - (p_a - a)| ≤ b - a
    rw [show (p_b - b) - (p_a - a) = (p_b - p_a) - (b - a) by ring, abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (constrainedAgentStep f g X_i lam xk i a), abs_sub_comm a b]
    exact hordered a ha b hb hab
  · exact hordered b hb a ha hba

private lemma miet_lower_bound_of_trigger_eq
    (hX : ∀ i, (X_i i).Nonempty ∧ IsCompact (X_i i) ∧ Convex ℝ (X_i i))
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hf_c2 : ∀ i, ContDiff ℝ 2 (f i))
    {lam σ barL_g a b : ℝ} (hbarL_nn : 0 ≤ barL_g)
    (hlam_pos : 0 < lam) (hlam_lt : lam * constrainedHessBound f X_i < 1) (hσ : 0 < σ)
    (hab : a ≤ b) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_cont : ContinuousOn x (Icc a b)) (hx_mem : ∀ s ∈ Icc a b, x s ∈ Optimization.productSet X_i)
    (hx_ode : ∀ s ∈ Ioo a b, HasDerivAt x (constrainedStageField f g X_i lam (x a) (x s)) s)
    (i : Fin n)
    (htrig_eq : lam * barL_g * |x b i - x a i| =
      σ * |constrainedAgentStep f g X_i lam (x a) i (x b i)|)
    (htrig_nz : σ * |constrainedAgentStep f g X_i lam (x a) i (x b i)| ≠ 0) :
    0 < barL_g ∧ sharpConstrainedMIET lam σ barL_g ≤ b - a := by
  let φ : ℝ → ℝ := constrainedAgentStep f g X_i lam (x a) i
  have hφ_b_nz : φ (x b i) ≠ 0 := abs_ne_zero.mp (right_ne_zero_of_mul htrig_nz)
  have hgr_all := agent_step_gronwall_on_Icc hX hab hx_cont hx_mem hx_ode i
    (lipschitzOnWith_one_constrainedAgentStep hX hf_conv hf_c2 hlam_pos hlam_lt (x a) i)
  have hgr := (hgr_all.2 fun h0 ↦ hφ_b_nz (by
    change constrainedAgentStep f g X_i lam (x a) i (x b i) = 0
    rwa [hgr_all.1 h0 b (right_mem_Icc.mpr hab)])).2
  rw [NNReal.coe_one, integral_exp_mul_sub_eq_of_ne_zero one_ne_zero a b, one_mul, div_one] at hgr
  have hmul := mul_le_mul_of_nonneg_left hgr (mul_nonneg hlam_pos.le hbarL_nn)
  rw [← mul_assoc, htrig_eq] at hmul
  have hineq : σ ≤ lam * barL_g * (Real.exp (b - a) - 1) := le_of_mul_le_mul_right (by
    linarith [show lam * barL_g * (|φ (x b i)| * (Real.exp (b - a) - 1)) =
      (lam * barL_g * (Real.exp (b - a) - 1)) * |φ (x b i)| by ring]) (abs_pos.mpr hφ_b_nz)
  have hbar_pos : 0 < barL_g := hbarL_nn.lt_of_ne' fun h0 ↦ by
    rw [h0, mul_zero, zero_mul] at hineq; linarith
  refine ⟨hbar_pos, ?_⟩
  rw [sharpConstrainedMIET_def, ← Real.log_exp (b - a)]
  exact Real.log_le_log (by positivity)
    (by linarith [(div_le_iff₀' (mul_pos hlam_pos hbar_pos)).mpr hineq])

end Private

/-- Minimum inter-event time lower bound and finite-trigger collapse for constrained event-triggered
coordination: when `0 < lam` and `lam * constrainedHessBound f X_i < 1`, if `barL_g = 0` then no
trigger occurs (`K = some 0`), and if `0 < barL_g` then `sharpConstrainedMIET lam σ barL_g > 0`
lower-bounds every inter-event interval `t (k + 1) - t k`. -/
theorem prop_zeno_constraints_miet {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam σ barL_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hass : ConstrainedAssumptions f g X_i xStar)
    (hbarL_nn : 0 ≤ barL_g)
    (hlam_pos : 0 < lam) (hlam_lt : lam * constrainedHessBound f X_i < 1)
    (hσ : 0 < σ) (hx₀ : x 0 ∈ Optimization.productSet X_i)
    (htraj : IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K) :
    (barL_g = 0 → K = some 0) ∧
    (0 < barL_g →
      0 < sharpConstrainedMIET lam σ barL_g ∧
      ∀ k, stageActive K k →
        sharpConstrainedMIET lam σ barL_g ≤ t (k + 1) - t k) := by
  have hX := hass.2.2.2.2.2.1
  have hfeas := (feasible_on_all_stages hX
    (fun i ↦ (hass.2.2.1 i).differentiable two_ne_zero) hx₀ htraj).1
  have hstage : ∀ k, stageActive K k →
      0 < barL_g ∧ sharpConstrainedMIET lam σ barL_g ≤ t (k + 1) - t k := fun k hk ↦ by
    obtain ⟨i, htrig_eq, htrig_nz⟩ := htraj.2.2.2.2.2.1 k hk
    exact miet_lower_bound_of_trigger_eq hX hass.1 hass.2.2.1 hbarL_nn hlam_pos hlam_lt hσ
      (htraj.2.1.2.1 k hk).le
      (htraj.1.mono fun s hs ↦ (schedule_nonneg htraj.2.1 k).trans hs.1)
      (hfeas k hk) (htraj.2.2.1 k hk) i htrig_eq htrig_nz
  refine ⟨fun hbar0 ↦ ?_, fun hbar_pos ↦
    ⟨sharpConstrainedMIET_pos hlam_pos hσ hbar_pos, fun k hk ↦ (hstage k hk).2⟩⟩
  cases hK : K with
  | none => linarith [(hstage 0 (by rw [hK]; trivial)).1]
  | some K₀ =>
      rcases Nat.eq_zero_or_pos K₀ with rfl | hpos
      · rfl
      · linarith [(hstage 0 (by rw [hK, stageActive_iff]; exact hpos)).1]

/-- Global anytime feasibility and asymptotic convergence `x(t) → xStar` for the constrained
event-triggered projected dynamics for any positive step size `lam > 0` and `0 < σ < 1` under a
covering trigger schedule `(∃ K₀, K = some K₀) ∨ Tendsto t atTop atTop`. -/
theorem constrained_convergence_of_cover {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam σ barL_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hass : ConstrainedAssumptions f g X_i xStar)
    (hbarL_nn : 0 ≤ barL_g)
    (hbarL_lip : LipschitzOnWith barL_g.toNNReal (gradient g) (Optimization.productSet X_i))
    (hlam_pos : 0 < lam) (hσ : 0 < σ ∧ σ < 1)
    (hx₀ : x 0 ∈ Optimization.productSet X_i)
    (htraj : IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K)
    (hcov : (∃ K₀, K = some K₀) ∨ Tendsto t atTop atTop) :
    (∀ s ≥ 0, x s ∈ Optimization.productSet X_i) ∧ Tendsto x atTop (nhds xStar) := by
  have hf_c2 := hass.2.2.1; have hX := hass.2.2.2.2.2.1
  have hxStar_mem := hass.2.2.2.2.2.2.1; have hmin := hass.2.2.2.2.2.2.2
  have hf_diff : ∀ i, Differentiable ℝ (f i) := fun i ↦ (hf_c2 i).differentiable two_ne_zero
  have hg_diff : Differentiable ℝ g := hass.2.2.2.1.differentiable_one
  have hx_feas := feasible_global_of_cover hX hf_diff hx₀ htraj hcov
  refine ⟨hx_feas, ?_⟩
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ separableCost f y + g y
  let V : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ F y - F xStar
  have hF_cont : Continuous F := continuous_totalCost hf_diff hg_diff
  have hV_cont : Continuous V := hF_cont.sub continuous_const
  have hV_nn : ∀ y ∈ Optimization.productSet X_i, 0 ≤ V y := fun y hy ↦ by
    rcases eq_or_ne y xStar with rfl | hne; · simp [V]
    exact sub_nonneg.mpr (hmin y hy hne).le
  have hV_anti := objective_antitoneOn_Ici hass hbarL_nn hbarL_lip hlam_pos hσ hx₀ htraj hcov
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη_pos, hη_sub⟩ := exists_sublevel_ball_on_productSet hX hF_cont hmin hε
  by_cases hex_small : ∃ s₀ ≥ 0, V (x s₀) < η
  · obtain ⟨s₀, hs₀_nn, hs₀_lt⟩ := hex_small
    exact ⟨s₀, fun s hs ↦ by
      rw [dist_eq_norm]; exact hη_sub (x s) (hx_feas s (hs₀_nn.trans hs))
        (by linarith [hV_anti hs₀_nn (hs₀_nn.trans hs) hs])⟩
  · push Not at hex_small
    have hne : (Optimization.productSet X_i).Nonempty :=
      Optimization.nonempty_productSet_iff.mpr fun i ↦ (hX i).1
    have hclosed : IsClosed (Optimization.productSet X_i) :=
      (productSet_isCompact fun i ↦ (hX i).2.1).isClosed
    have hconv : Convex ℝ (Optimization.productSet X_i) :=
      Optimization.convex_productSet fun i ↦ (hX i).2.2
    let G := projGradField (Optimization.productSet X_i) hne hclosed hconv F lam
    have hF_grad : ∀ y, HasGradientAt F (separableGrad f y + gradient g y) y :=
      fun y ↦ hasGradientAt_add
        (hasGradientAt_separableCost fun i ↦ (hf_diff i).differentiableAt)
        (hg_diff y).hasGradientAt
    have hG_eq : ∀ y, G y = constrainedStageField f g X_i lam y y := fun y ↦ by
      dsimp only [G]
      rw [projGradField_def, constrainedStageField_def, (hF_grad y).gradient,
        Optimization.metricProj_eq_hilbertProjection hne hclosed hconv]
    have hG_cont : Continuous G := by
      have hp := Optimization.continuous_metricProj (Optimization.productSet X_i)
      have hsep : Continuous (separableGrad f) :=
        continuous_separableGrad fun i ↦
          ((contDiff_succ_iff_deriv (n := 1)).mp (hf_c2 i)).2.2.continuous
      have hg_grad : Continuous (gradient g) := continuous_iff_continuousAt.mpr fun z ↦
        let ⟨_, hr, _, hL⟩ := hass.2.2.2.2.1 z
        (hL.continuousOn z (Metric.mem_ball_self hr)).continuousAt (Metric.ball_mem_nhds z hr)
      rw [show G = fun y ↦ Optimization.metricProj (Optimization.productSet X_i)
          (y - lam • (separableGrad f y + gradient g y)) - y from funext fun y ↦ hG_eq y]
      exact (hp.comp (continuous_id.sub ((hsep.add hg_grad).const_smul lam))).sub continuous_id
    obtain ⟨y_min, hy_min_mem, hy_min⟩ := ((productSet_isCompact fun i ↦ (hX i).2.1).inter_right
      (isClosed_le continuous_const hV_cont)).exists_isMinOn
      ⟨x 0, hx₀, hex_small 0 le_rfl⟩ hG_cont.norm.continuousOn
    set g_min := ‖G y_min‖
    have hg_min_pos : 0 < g_min := norm_pos_iff.mpr fun h0 ↦ not_lt_of_ge
      (((projGradField_eq_zero_iff_isMinOn hne hclosed hconv
        (fun y ↦ by have h := hF_grad y; rwa [← h.gradient] at h)
        (((convexOn_separableCost hass.1).add hass.2.1).subset (Set.subset_univ _)
          hconv) hlam_pos).mp h0).2 hxStar_mem)
      (hmin y_min hy_min_mem.1 fun heq ↦ by
        have h1 : η ≤ V y_min := hy_min_mem.2; simp [V, heq] at h1; linarith)
    set c₀ := ((1 - σ) / lam) * (g_min / (1 + σ)) ^ 2
    have h1σ : 0 < 1 + σ := by linarith [hσ.1]
    have hc₀_pos : 0 < c₀ := by
      have : 0 < 1 - σ := sub_pos.mpr hσ.2; dsimp only [c₀]; positivity
    have hseg_lin : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        (∀ u ∈ Ioo a b, HasDerivAt x (constrainedStageField f g X_i lam (x a) (x u)) u) →
        (∀ u ∈ Ioo a b, ∀ i : Fin n, ¬ (lam * barL_g * |x u i - x a i| =
          σ * |constrainedAgentStep f g X_i lam (x a) i (x u i)| ∧
          σ * |constrainedAgentStep f g X_i lam (x a) i (x u i)| ≠ 0)) →
        AntitoneOn (fun u ↦ V (x u) + c₀ * u) (Icc a b) := fun a b ha hab hx_ode hnt ↦ by
      have hx_ab : ContinuousOn x (Icc a b) := htraj.1.mono fun u hu ↦ ha.trans hu.1
      have hx_sub : ∀ u ∈ Icc a b, x u ∈ Optimization.productSet X_i :=
        fun u hu ↦ hx_feas u (ha.trans hu.1)
      have herr := (trigger_bound_on_Icc hX hf_c2 hlam_pos hσ.1 hbarL_nn hbarL_lip
        hab hx_ab hx_sub hx_ode hnt).2.2
      refine antitoneOn_Icc_of_hasDerivAt_nonpos
        ((hV_cont.comp_continuousOn hx_ab).add (continuousOn_const.mul continuousOn_id))
        (fun u hu ↦ ((vi_lyapunov_deriv_bound hX hf_diff hg_diff hlam_pos hσ.2
          (hx_sub u (Ioo_subset_Icc_self hu)) (hx_ode u hu)
          (herr u (Ioo_subset_Icc_self hu))).1.sub_const _).add
          (by simpa using (hasDerivAt_id u).const_mul c₀)) (fun u hu ↦ ?_)
      have hu_cc := Ioo_subset_Icc_self hu
      set w := constrainedStageField f g X_i lam (x a) (x u)
      have hvi := (vi_lyapunov_deriv_bound hX hf_diff hg_diff hlam_pos hσ.2
        (hx_sub u hu_cc) (hx_ode u hu) (herr u hu_cc)).2.1
      have hdiff : ‖G (x u) - w‖ ≤ σ * ‖w‖ := by
        dsimp only [w]
        rw [hG_eq (x u), constrainedStageField_def, constrainedStageField_def,
          sub_sub_sub_cancel_right]
        have hp := (Optimization.lipschitzWith_one_metricProj
          (Optimization.productSet X_i)).dist_le_mul
          (x u - lam • (separableGrad f (x u) + gradient g (x u)))
          (x u - lam • (separableGrad f (x u) + gradient g (x a)))
        simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hp
        refine hp.trans (le_trans (le_of_eq ?_) (herr u hu_cc))
        rw [show (x u - lam • (separableGrad f (x u) + gradient g (x u))) -
            (x u - lam • (separableGrad f (x u) + gradient g (x a))) =
            -(lam • (gradient g (x u) - gradient g (x a))) by
            rw [smul_add, smul_add, smul_sub]; abel,
          norm_neg, norm_smul, Real.norm_of_nonneg hlam_pos.le]
      have hg_le : g_min ≤ ‖G (x u)‖ := hy_min ⟨hx_sub u hu_cc, hex_small u (ha.trans hu_cc.1)⟩
      have hGu_bd : ‖G (x u)‖ ≤ (1 + σ) * ‖w‖ := by
        have htri := norm_add_le (G (x u) - w) w; rw [sub_add_cancel] at htri; linarith
      have hw_lb : g_min / (1 + σ) ≤ ‖w‖ := (div_le_iff₀ h1σ).mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw_lb 2)
        (div_nonneg (sub_nonneg.mpr hσ.2.le) hlam_pos.le)
      dsimp only [c₀]; linarith
    have hs_big_nn : 0 ≤ (V (x 0) + 1) / c₀ :=
      div_nonneg (by linarith [hV_nn (x 0) hx₀]) hc₀_pos.le
    have hcontra := antitoneOn_Ici_zero_of_stages htraj.2.1 hcov (fun u ↦ V (x u) + c₀ * u)
      (fun k hk ↦ hseg_lin (t k) (t (k + 1)) (schedule_nonneg htraj.2.1 k)
        (htraj.2.1.2.1 k hk).le (htraj.2.2.1 k hk) (htraj.2.2.2.2.1 k hk))
      (fun K₀ hK r hr s hs hrs ↦ hseg_lin (t K₀) (s + 1)
        (schedule_nonneg htraj.2.1 K₀) (by linarith [mem_Ici.mp hs])
        (fun u hu ↦ htraj.2.2.2.1 K₀ hK u hu.1) (fun u hu ↦ htraj.2.2.2.2.2.2 K₀ hK u hu.1)
        ⟨hr, hrs.trans (by linarith)⟩ ⟨hs, by linarith⟩ hrs) le_rfl hs_big_nn hs_big_nn
    dsimp only at hcontra; rw [mul_div_cancel₀ _ hc₀_pos.ne'] at hcontra
    linarith [hV_nn _ (hx_feas _ hs_big_nn)]

/-- Global anytime feasibility and asymptotic convergence `x(t) → xStar` for the constrained
event-triggered projected dynamics when `0 < lam < 1 / constrainedHessBound f X_i` and
`0 < σ < 1`. -/
theorem prop_zeno_constraints_convergence {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam σ barL_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hass : ConstrainedAssumptions f g X_i xStar)
    (hbarL_nn : 0 ≤ barL_g)
    (hbarL_lip : LipschitzOnWith barL_g.toNNReal (gradient g) (Optimization.productSet X_i))
    (hlam_pos : 0 < lam) (hlam_lt : lam * constrainedHessBound f X_i < 1)
    (hσ : 0 < σ ∧ σ < 1) (hx₀ : x 0 ∈ Optimization.productSet X_i)
    (htraj : IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K) :
    (∀ s ≥ 0, x s ∈ Optimization.productSet X_i) ∧ Tendsto x atTop (nhds xStar) := by
  obtain ⟨h0_col, hpos_miet⟩ := prop_zeno_constraints_miet hass hbarL_nn hlam_pos hlam_lt
    hσ.1 hx₀ htraj
  have hcov : (∃ K₀, K = some K₀) ∨ Tendsto t atTop atTop := by
    rcases hbarL_nn.eq_or_lt with hbar0 | hbar_pos
    · exact Or.inl ⟨0, h0_col hbar0.symm⟩
    · cases hK : K with
      | some K₀ => exact Or.inl ⟨K₀, rfl⟩
      | none =>
          right; obtain ⟨hτ_pos, hτ_lb⟩ := hpos_miet hbar_pos
          refine tendsto_atTop_mono (fun k ↦ ?_)
            (tendsto_natCast_atTop_atTop.atTop_mul_const hτ_pos)
          induction k with
          | zero => simp [htraj.2.1.1]
          | succ k ih =>
              have hstep := hτ_lb k (by rw [hK]; trivial); push_cast; linarith
  exact constrained_convergence_of_cover hass hbarL_nn hbarL_lip hlam_pos hσ hx₀ htraj hcov

/-- Minimum inter-event time lower bound, anytime feasibility, and asymptotic convergence to
`xStar` for the constrained event-triggered projected dynamics when `0 < lam < 1 / HBar` and
`0 < σ < 1`. -/
theorem prop_zeno_constraints {n : ℕ} {f : Fin n → ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {X_i : Fin n → Set ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {lam σ barL_g : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} {K : Option ℕ}
    (hass : ConstrainedAssumptions f g X_i xStar)
    (hbarL_nn : 0 ≤ barL_g)
    (hbarL_lip : LipschitzOnWith barL_g.toNNReal (gradient g) (Optimization.productSet X_i))
    (hlam_pos : 0 < lam) (hlam_lt : lam * constrainedHessBound f X_i < 1)
    (hσ : 0 < σ ∧ σ < 1) (hx₀ : x 0 ∈ Optimization.productSet X_i)
    (htraj : IsConstrainedEventTriggeredTrajectory f g X_i lam σ barL_g x t K) :
    (barL_g = 0 → K = some 0) ∧
    (0 < barL_g →
      0 < sharpConstrainedMIET lam σ barL_g ∧
      ∀ k, stageActive K k →
        sharpConstrainedMIET lam σ barL_g ≤ t (k + 1) - t k) ∧
    (∀ s ≥ 0, x s ∈ Optimization.productSet X_i) ∧
    Tendsto x atTop (nhds xStar) := by
  have hm := prop_zeno_constraints_miet hass hbarL_nn hlam_pos hlam_lt hσ.1 hx₀ htraj
  have hc := prop_zeno_constraints_convergence hass hbarL_nn hbarL_lip hlam_pos hlam_lt hσ hx₀ htraj
  exact ⟨hm.1, hm.2, hc.1, hc.2⟩

end NonZenoAndConvergence

end Papers.arxiv_2109_05356
