module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liliaokeawawa Cothren, Gianluca Bianchin,
   Sarah Dean, Emiliano Dall'Anese, "Perception-Based Sampled-Data Optimization of Dynamical
   Systems", arXiv:2211.10020 (v3), https://arxiv.org/abs/2211.10020. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10020.Defs
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

/-!
# Steady-State Optimization Problem and Perception-Based Sampled-Data Controller

This module formalizes Subsection 2.2 (`\label{SS:target-control-problem}`) and Section 3
(`\label{SS:optimal-regulation-with-perception-in-the-loop}`) of Cothren, Bianchin, Dean, and
Dall'Anese, *Perception-Based Sampled-Data Optimization of Dynamical Systems*
(`arXiv:2211.10020v3`, `main-corrected-2.tex`).

## Main declarations

- `Papers.arxiv_2211_10020.steadyStateObjective`,
  `Papers.arxiv_2211_10020.IsConstrainedSteadyStateOptimum`,
  `Papers.arxiv_2211_10020.IsReducedSteadyStateOptimum`,
  `Papers.arxiv_2211_10020.isConstrainedSteadyStateOptimum_iff_isReducedSteadyStateOptimum`:
  equivalence of the constrained time-varying steady-state optimization problem Eq. (2)
  (`\eqref{opt:objectiveproblem}`) and its reduced form Eq. (3)
  (`\eqref{opt:optimization-problem-ss}`).
- `Papers.arxiv_2211_10020.approxCompositeGrad`,
  `Papers.arxiv_2211_10020.trueCompositeGrad`,
  `Papers.arxiv_2211_10020.IsStronglyMonotoneCostPair`,
  `Papers.arxiv_2211_10020.compositeLipschitzConst`,
  `Papers.arxiv_2211_10020.norm_approxCompositeGrad_sub_right_le`,
  `Papers.arxiv_2211_10020.norm_trueCompositeGrad_sub_le`,
  `Papers.arxiv_2211_10020.existsUnique_variationalOptimizer`,
  `Papers.arxiv_2211_10020.isVariationalInequalitySol_iff_metricProj_eq`: Assumption 5
  (`\label{as:costFunctionAssumptions}`), composite Lipschitz constant
  `\ell := \ell_u + \ell_{h_u}^2 \ell_x` (see `README.md#formalization-notes`, Sections 6 and 10),
  and unique projected-gradient fixed-point optimizer.
- `Papers.arxiv_2211_10020.samplingTime`,
  `Papers.arxiv_2211_10020.samplingTimeSet`,
  `Papers.arxiv_2211_10020.sampledGradMap`,
  `Papers.arxiv_2211_10020.projectedGradStep`,
  `Papers.arxiv_2211_10020.IsIdealControllerSequence`: sampling instants `\mathbb{S}` and ideal
  full-state projected-gradient controller Eq. (4) (`\eqref{eq:ideal-controller}`).
- `Papers.arxiv_2211_10020.IsTrainingSetInDomain`,
  `Papers.arxiv_2211_10020.perceptionTrainingSet`,
  `Papers.arxiv_2211_10020.isCompact_closedThickenedEquilibriumSet`,
  `Papers.arxiv_2211_10020.isCompact_perceptionTrainingSet`,
  `Papers.arxiv_2211_10020.zohControl`,
  `Papers.arxiv_2211_10020.IsPerceptionClosedLoopTrajectory`: Assumption 6
  (`\label{as:trainingSet}`), compactness of the perception training domain `\mathcal{Q}`,
  zero-order hold control signal, and Algorithm 1
  (`\label{alg:perception_cost}`, Eq. (5), `\eqref{eq:closedloop_perception}`).

## Source correspondence

- `main-corrected-2.tex`, lines 337–510:
  `\label{SS:target-control-problem}`, Eq. (2) (`\label{opt:objectiveproblem}`),
  Eq. (3) (`\label{opt:optimization-problem-ss}`), `\label{rem:time-variance-in-costs}`,
  `\label{as:costFunctionAssumptions}`,
  `\label{SS:optimal-regulation-with-perception-in-the-loop}`,
  Eq. (4) (`\label{eq:ideal-controller}`), `\label{as:trainingSet}`,
  `\label{alg:perception_cost}`, Eq. (5) (`\label{eq:closedloop_perception}`).
-/

public section

open Set Filter Topology
open scoped Pointwise NNReal InnerProductSpace

namespace Papers.arxiv_2211_10020

/-! ### Section 2.3: Regulation to Solutions of an Optimization Problem
(`\label{SS:target-control-problem}`) -/

section TargetOptimizationProblem

variable {E_x E_u E_w : Type*}

/-- Reduced steady-state objective function
`\bar u \mapsto \phi(\bar u, t) + \psi(h(\bar u, w), t)` (`\eqref{opt:optimization-problem-ss}`,
line 336). -/
def steadyStateObjective (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ) (h : E_u → E_w → E_x)
    (w : E_w) (t : ℝ) (u : E_u) : ℝ :=
  ϕ u t + ψ (h u w) t

theorem steadyStateObjective_def (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ) (h : E_u → E_w → E_x)
    (w : E_w) (t : ℝ) (u : E_u) :
    steadyStateObjective ϕ ψ h w t u = ϕ u t + ψ (h u w) t := by
  rfl

@[simp] theorem steadyStateObjective_apply (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ)
    (h : E_u → E_w → E_x) (w : E_w) (t : ℝ) (u : E_u) :
    steadyStateObjective ϕ ψ h w t u = ϕ u t + ψ (h u w) t := by
  rfl

/-- Optimality of a state-input pair `(u^*(t), x^*(t))` for the constrained steady-state
optimization problem `\eqref{opt:objectiveproblem}` (lines 318–327):
`\min_{\bar u \in \mathcal{U}_c} \phi(\bar u, t) + \psi(\bar x, t)` subject to
`\bar x = h(\bar u, w(t))`. -/
def IsConstrainedSteadyStateOptimum (U_c : Set E_u) (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ)
    (h : E_u → E_w → E_x) (w : E_w) (t : ℝ) (u_star : E_u) (x_star : E_x) : Prop :=
  u_star ∈ U_c ∧ x_star = h u_star w ∧
    ∀ u ∈ U_c, ∀ x : E_x, x = h u w → ϕ u_star t + ψ x_star t ≤ ϕ u t + ψ x t

theorem isConstrainedSteadyStateOptimum_def (U_c : Set E_u) (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ)
    (h : E_u → E_w → E_x) (w : E_w) (t : ℝ) (u_star : E_u) (x_star : E_x) :
    IsConstrainedSteadyStateOptimum U_c ϕ ψ h w t u_star x_star =
      (u_star ∈ U_c ∧ x_star = h u_star w ∧
        ∀ u ∈ U_c, ∀ x : E_x, x = h u w → ϕ u_star t + ψ x_star t ≤ ϕ u t + ψ x t) := by
  rfl

@[simp] theorem isConstrainedSteadyStateOptimum_iff {U_c : Set E_u} {ϕ : E_u → ℝ → ℝ}
    {ψ : E_x → ℝ → ℝ} {h : E_u → E_w → E_x} {w : E_w} {t : ℝ} {u_star : E_u} {x_star : E_x} :
    IsConstrainedSteadyStateOptimum U_c ϕ ψ h w t u_star x_star ↔
      u_star ∈ U_c ∧ x_star = h u_star w ∧
        ∀ u ∈ U_c, ∀ x : E_x, x = h u w → ϕ u_star t + ψ x_star t ≤ ϕ u t + ψ x t :=
  Iff.rfl

/-- Optimality of `u^*(t) \in \mathcal{U}_c` for the reduced steady-state optimization problem
`\eqref{opt:optimization-problem-ss}` (line 336):
`u^*(t) \in \arg\min_{\bar u \in \mathcal{U}_c} \phi(\bar u, t) + \psi(h(\bar u, w(t)), t)`. -/
def IsReducedSteadyStateOptimum (U_c : Set E_u) (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ)
    (h : E_u → E_w → E_x) (w : E_w) (t : ℝ) (u_star : E_u) : Prop :=
  u_star ∈ U_c ∧
    ∀ u ∈ U_c, steadyStateObjective ϕ ψ h w t u_star ≤ steadyStateObjective ϕ ψ h w t u

theorem isReducedSteadyStateOptimum_def (U_c : Set E_u) (ϕ : E_u → ℝ → ℝ) (ψ : E_x → ℝ → ℝ)
    (h : E_u → E_w → E_x) (w : E_w) (t : ℝ) (u_star : E_u) :
    IsReducedSteadyStateOptimum U_c ϕ ψ h w t u_star =
      (u_star ∈ U_c ∧
        ∀ u ∈ U_c, steadyStateObjective ϕ ψ h w t u_star ≤ steadyStateObjective ϕ ψ h w t u) := by
  rfl

@[simp] theorem isReducedSteadyStateOptimum_iff {U_c : Set E_u} {ϕ : E_u → ℝ → ℝ}
    {ψ : E_x → ℝ → ℝ} {h : E_u → E_w → E_x} {w : E_w} {t : ℝ} {u_star : E_u} :
    IsReducedSteadyStateOptimum U_c ϕ ψ h w t u_star ↔
      u_star ∈ U_c ∧
        ∀ u ∈ U_c, steadyStateObjective ϕ ψ h w t u_star ≤ steadyStateObjective ϕ ψ h w t u :=
  Iff.rfl

/-- Equivalence of the constrained problem `\eqref{opt:objectiveproblem}` and the reduced problem
`\eqref{opt:optimization-problem-ss}` (`main-corrected-2.tex`, lines 342–357). -/
theorem isConstrainedSteadyStateOptimum_iff_isReducedSteadyStateOptimum
    {U_c : Set E_u} {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ} {h : E_u → E_w → E_x}
    {w : E_w} {t : ℝ} {u_star : E_u} {x_star : E_x} :
    IsConstrainedSteadyStateOptimum U_c ϕ ψ h w t u_star x_star ↔
      IsReducedSteadyStateOptimum U_c ϕ ψ h w t u_star ∧ x_star = h u_star w := by
  constructor
  · rintro ⟨hu, rfl, hmin⟩
    exact ⟨⟨hu, fun u hu' ↦ hmin u hu' (h u w) rfl⟩, rfl⟩
  · rintro ⟨⟨hu, hmin⟩, rfl⟩
    refine ⟨hu, rfl, ?_⟩
    rintro u hu' _ rfl
    exact hmin u hu'

variable [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u]

/-- Approximate composite gradient map
`\Psi(t, u, x) := \nabla \phi(u, t) + H(u)^\top \nabla \psi(x, t)` evaluated at control `u` and
state estimate `x`, where `H(u) : E_u →L[ℝ] E_x` is the Jacobian of the steady-state map `h_u` at
`u` and `(H u).adjoint : E_x →L[ℝ] E_u` is its Hilbert transpose (`main-corrected-2.tex`,
lines 408, 434). -/
noncomputable def approxCompositeGrad (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (t : ℝ) (u : E_u) (x : E_x) : E_u :=
  grad_ϕ t u + (H u).adjoint (grad_ψ t x)

theorem approxCompositeGrad_def (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (t : ℝ) (u : E_u) (x : E_x) :
    approxCompositeGrad grad_ϕ grad_ψ H t u x = grad_ϕ t u + (H u).adjoint (grad_ψ t x) := by
  rfl

@[simp] theorem approxCompositeGrad_apply (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (t : ℝ) (u : E_u) (x : E_x) :
    approxCompositeGrad grad_ϕ grad_ψ H t u x = grad_ϕ t u + (H u).adjoint (grad_ψ t x) := by
  rfl

/-- Exact steady-state composite gradient map
`u \mapsto \nabla \phi(u, t) + \partial_u h(u, w)^\top \nabla \psi(h(u, w), t)`
(`main-corrected-2.tex`, line 408). -/
noncomputable def trueCompositeGrad (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (h : E_u → E_w → E_x) (t : ℝ) (w : E_w) (u : E_u) : E_u :=
  approxCompositeGrad grad_ϕ grad_ψ H t u (h u w)

theorem trueCompositeGrad_def (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (h : E_u → E_w → E_x) (t : ℝ) (w : E_w) (u : E_u) :
    trueCompositeGrad grad_ϕ grad_ψ H h t w u =
      approxCompositeGrad grad_ϕ grad_ψ H t u (h u w) := by
  rfl

@[simp] theorem trueCompositeGrad_apply (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (h : E_u → E_w → E_x) (t : ℝ) (w : E_w) (u : E_u) :
    trueCompositeGrad grad_ϕ grad_ψ H h t w u =
      grad_ϕ t u + (H u).adjoint (grad_ψ t (h u w)) := by
  rfl

/-- **Assumption 5** (`\label{as:costFunctionAssumptions}`, lines 379–390):
- (i) `u \mapsto \nabla \phi(u, t)` is `\ell_u`-Lipschitz on `\mathcal{U}` for all `t`;
- (ii) `x \mapsto \nabla \psi(x, t)` is `\ell_x`-Lipschitz on `\mathcal{X}` for all `t`;
- (iii) `u \mapsto \nabla \phi(u, t) + \partial_u h(u, w)^\top \nabla \psi(h(u, w), t)` is
  `\mu`-strongly monotone on `\mathcal{U}` (`\mu > 0`) for all `t` and `w \in \mathcal{W}`;
- (iv) `\mathcal{U}_c \subseteq \mathcal{U}` is convex (and `\|H(u)\| \le \ell_{h_u}` on
  `\mathcal{U}`). -/
def IsStronglyMonotoneCostPair (U U_c : Set E_u) (X : Set E_x) (W : Set E_w)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (h : E_u → E_w → E_x)
    (ℓ_u ℓ_x ℓ_hu μ : ℝ) : Prop :=
  0 ≤ ℓ_u ∧ 0 ≤ ℓ_x ∧ 0 ≤ ℓ_hu ∧ 0 < μ ∧
    (∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖) ∧
    (∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖) ∧
    (∀ t, ∀ w ∈ W,
      GameTheory.IsStronglyMonotoneOperatorOn U μ (trueCompositeGrad grad_ϕ grad_ψ H h t w)) ∧
    U_c ⊆ U ∧ Convex ℝ U_c ∧
    ∀ u ∈ U, ‖H u‖ ≤ ℓ_hu

theorem isStronglyMonotoneCostPair_def (U U_c : Set E_u) (X : Set E_x) (W : Set E_w)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (h : E_u → E_w → E_x)
    (ℓ_u ℓ_x ℓ_hu μ : ℝ) :
    IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ =
      (0 ≤ ℓ_u ∧ 0 ≤ ℓ_x ∧ 0 ≤ ℓ_hu ∧ 0 < μ ∧
        (∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖) ∧
        (∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖) ∧
        (∀ t, ∀ w ∈ W,
          GameTheory.IsStronglyMonotoneOperatorOn U μ (trueCompositeGrad grad_ϕ grad_ψ H h t w)) ∧
        U_c ⊆ U ∧ Convex ℝ U_c ∧
        ∀ u ∈ U, ‖H u‖ ≤ ℓ_hu) := by
  rfl

@[simp] theorem isStronglyMonotoneCostPair_iff {U U_c : Set E_u} {X : Set E_x} {W : Set E_w}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {h : E_u → E_w → E_x}
    {ℓ_u ℓ_x ℓ_hu μ : ℝ} :
    IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ ↔
      0 ≤ ℓ_u ∧ 0 ≤ ℓ_x ∧ 0 ≤ ℓ_hu ∧ 0 < μ ∧
        (∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖) ∧
        (∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X, ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖) ∧
        (∀ t, ∀ w ∈ W,
          GameTheory.IsStronglyMonotoneOperatorOn U μ (trueCompositeGrad grad_ϕ grad_ψ H h t w)) ∧
        U_c ⊆ U ∧ Convex ℝ U_c ∧
        ∀ u ∈ U, ‖H u‖ ≤ ℓ_hu :=
  Iff.rfl

/-- Composite gradient Lipschitz constant `\ell := \ell_u + \ell_{h_u}^2 \ell_x`
(`main-corrected-2.tex`, line 408). -/
def compositeLipschitzConst (ℓ_u ℓ_hu ℓ_x : ℝ) : ℝ :=
  ℓ_u + ℓ_hu ^ 2 * ℓ_x

theorem compositeLipschitzConst_def (ℓ_u ℓ_hu ℓ_x : ℝ) :
    compositeLipschitzConst ℓ_u ℓ_hu ℓ_x = ℓ_u + ℓ_hu ^ 2 * ℓ_x := by
  rfl

@[simp] theorem compositeLipschitzConst_apply (ℓ_u ℓ_hu ℓ_x : ℝ) :
    compositeLipschitzConst ℓ_u ℓ_hu ℓ_x = ℓ_u + ℓ_hu ^ 2 * ℓ_x := by
  rfl

theorem compositeLipschitzConst_nonneg {ℓ_u ℓ_hu ℓ_x : ℝ}
    (hℓ_u : 0 ≤ ℓ_u) (hℓ_x : 0 ≤ ℓ_x) :
    0 ≤ compositeLipschitzConst ℓ_u ℓ_hu ℓ_x :=
  add_nonneg hℓ_u (mul_nonneg (sq_nonneg ℓ_hu) hℓ_x)

/-- Sensitivity of `\Psi(t, u, x)` with respect to the state argument `x` (`main-corrected-2.tex`,
Section 4 / Appendix A):
`\|\Psi(t, u, x₁) - \Psi(t, u, x₂)\| \le \ell_x \ell_{h_u} \|x₁ - x₂\|`. -/
theorem norm_approxCompositeGrad_sub_right_le
    {U U_c : Set E_u} {X : Set E_x} {W : Set E_w}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {h : E_u → E_w → E_x}
    {ℓ_u ℓ_x ℓ_hu μ : ℝ}
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ)
    (t : ℝ) {u : E_u} (hu : u ∈ U) {x₁ x₂ : E_x} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) :
    ‖approxCompositeGrad grad_ϕ grad_ψ H t u x₁ -
        approxCompositeGrad grad_ϕ grad_ψ H t u x₂‖ ≤
      ℓ_x * ℓ_hu * ‖x₁ - x₂‖ := by
  rcases hcost with ⟨_, hℓ_x, hℓ_hu, _, _, hlip_ψ, _, _, _, hH⟩
  have hsub : approxCompositeGrad grad_ϕ grad_ψ H t u x₁ -
      approxCompositeGrad grad_ϕ grad_ψ H t u x₂ =
        (H u).adjoint (grad_ψ t x₁ - grad_ψ t x₂) := by
    simp [approxCompositeGrad, map_sub]
  rw [hsub]
  have h1 : ‖(H u).adjoint (grad_ψ t x₁ - grad_ψ t x₂)‖ ≤
      ‖(H u).adjoint‖ * ‖grad_ψ t x₁ - grad_ψ t x₂‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖(H u).adjoint‖ = ‖H u‖ := LinearIsometryEquiv.norm_map _ _
  rw [h2] at h1
  calc ‖(H u).adjoint (grad_ψ t x₁ - grad_ψ t x₂)‖
      ≤ ‖H u‖ * ‖grad_ψ t x₁ - grad_ψ t x₂‖ := h1
    _ ≤ ℓ_hu * (ℓ_x * ‖x₁ - x₂‖) :=
        mul_le_mul (hH u hu) (hlip_ψ t x₁ hx₁ x₂ hx₂) (norm_nonneg _) hℓ_hu
    _ = ℓ_x * ℓ_hu * ‖x₁ - x₂‖ := by ring

/-- Under Assumption 1 and Assumption 5 with constant steady-state Jacobian `H` on `U`, the
composite gradient map
`u \mapsto \nabla \phi(u, t) + \partial_u h(u, w)^\top \nabla \psi(h(u, w), t)`
is `\ell`-Lipschitz continuous on `U` with constant `\ell := \ell_u + \ell_{h_u}^2 \ell_x`
(`main-corrected-2.tex`, line 408). -/
theorem norm_trueCompositeGrad_sub_le
    {U U_c : Set E_u} {X : Set E_x} {W : Set E_w}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {h : E_u → E_w → E_x}
    {ℓ_u ℓ_x ℓ_hu μ : ℝ}
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x ℓ_hu μ)
    (hH_const : ∀ u₁ ∈ U, ∀ u₂ ∈ U, H u₁ = H u₂)
    (hh_mem : ∀ u ∈ U, ∀ w ∈ W, h u w ∈ X)
    (hh_lip : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ w ∈ W, ‖h u₁ w - h u₂ w‖ ≤ ℓ_hu * ‖u₁ - u₂‖)
    (t : ℝ) {w : E_w} (hw : w ∈ W) {u₁ u₂ : E_u} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) :
    ‖trueCompositeGrad grad_ϕ grad_ψ H h t w u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w u₂‖ ≤
      compositeLipschitzConst ℓ_u ℓ_hu ℓ_x * ‖u₁ - u₂‖ := by
  have hcost' := hcost
  rcases hcost with ⟨_, hℓ_x, hℓ_hu, _, hlip_ϕ, _, _, _, _, _⟩
  have hrew : trueCompositeGrad grad_ϕ grad_ψ H h t w u₁ -
      trueCompositeGrad grad_ϕ grad_ψ H h t w u₂ =
        (grad_ϕ t u₁ - grad_ϕ t u₂) +
          (approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₁ w) -
            approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₂ w)) := by
    simp [trueCompositeGrad, approxCompositeGrad, hH_const u₁ hu₁ u₂ hu₂]
    abel
  rw [hrew]
  have h1 := hlip_ϕ t u₁ hu₁ u₂ hu₂
  have h2 := norm_approxCompositeGrad_sub_right_le hcost' t hu₁
    (hh_mem u₁ hu₁ w hw) (hh_mem u₂ hu₂ w hw)
  have h3 : ℓ_x * ℓ_hu * ‖h u₁ w - h u₂ w‖ ≤ ℓ_x * ℓ_hu * (ℓ_hu * ‖u₁ - u₂‖) :=
    mul_le_mul_of_nonneg_left (hh_lip u₁ hu₁ u₂ hu₂ w hw) (mul_nonneg hℓ_x hℓ_hu)
  calc ‖(grad_ϕ t u₁ - grad_ϕ t u₂) +
          (approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₁ w) -
            approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₂ w))‖
      ≤ ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ +
          ‖approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₁ w) -
            approxCompositeGrad grad_ϕ grad_ψ H t u₁ (h u₂ w)‖ := norm_add_le _ _
    _ ≤ ℓ_u * ‖u₁ - u₂‖ + ℓ_x * ℓ_hu * (ℓ_hu * ‖u₁ - u₂‖) := add_le_add h1 (le_trans h2 h3)
    _ = compositeLipschitzConst ℓ_u ℓ_hu ℓ_x * ‖u₁ - u₂‖ := by
        simp [compositeLipschitzConst]
        ring

omit [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x] in
/-- Existence and uniqueness of the steady-state variational optimizer `u^*(t) \in \mathcal{U}_c`
for a nonempty closed convex constraint set `\mathcal{U}_c \subseteq \mathcal{U}` when the
steady-state composite gradient is `\mu`-strongly monotone and `\ell`-Lipschitz on
`\mathcal{U}_c`. -/
theorem existsUnique_variationalOptimizer {U_c : Set E_u}
    (hne : U_c.Nonempty) (hclosed : IsClosed U_c) (hconv : Convex ℝ U_c)
    {G : E_u → E_u} {μ ℓ : ℝ} (hμ : 0 < μ) (hℓ : μ ≤ ℓ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn U_c μ G)
    (hlip : ∀ u₁ ∈ U_c, ∀ u₂ ∈ U_c, ‖G u₁ - G u₂‖ ≤ ℓ * ‖u₁ - u₂‖) :
    ∃! u_star, GameTheory.IsVariationalInequalitySol U_c G u_star :=
  GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hne hclosed.isComplete hconv hμ hℓ hstrong hlip

omit [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x] in
/-- Fixed-point characterization of a variational optimizer `u^* \in \mathcal{U}_c` via the
proof-irrelevant Euclidean projection `Optimization.metricProj`: for any step size `\eta > 0`,
`u^*` solves `VI(\mathcal{U}_c, G)` if and only if
`u^* = \Pi_{\mathcal{U}_c}(u^* - \eta G(u^*))` (`main-corrected-2.tex`, Section 2.2 / Appendix
A). -/
theorem isVariationalInequalitySol_iff_metricProj_eq {U_c : Set E_u}
    (hne : U_c.Nonempty) (hclosed : IsClosed U_c) (hconv : Convex ℝ U_c)
    {G : E_u → E_u} {η : ℝ} (hη : 0 < η) {u_star : E_u} :
    GameTheory.IsVariationalInequalitySol U_c G u_star ↔
      Optimization.metricProj U_c (u_star - η • G u_star) = u_star := by
  rw [Optimization.metricProj_eq_hilbertProjection hne hclosed hconv]
  exact GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    hne hclosed.isComplete hconv hη

end TargetOptimizationProblem

/-! ### Section 3: Perception-Based System Regulation
(`\label{SS:optimal-regulation-with-perception-in-the-loop}`) -/

section SampledDataRegulation

variable {E_x E_u E_w E_z : Type*}

/-- Sampling instant `t_k := k \tau` for sampling index `k \in \mathbb{N}` and period `\tau > 0`
(`main-corrected-2.tex`, line 417). -/
def samplingTime (τ : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * τ

theorem samplingTime_def (τ : ℝ) (k : ℕ) : samplingTime τ k = (k : ℝ) * τ := by
  rfl

@[simp] theorem samplingTime_zero (τ : ℝ) : samplingTime τ 0 = 0 := by
  simp [samplingTime]

@[simp] theorem samplingTime_succ (τ : ℝ) (k : ℕ) :
    samplingTime τ (k + 1) = samplingTime τ k + τ := by
  simp [samplingTime, add_mul]

/-- The discrete set of sampling instants `\mathbb{S} := \{k \tau : k \in \mathbb{N}\}`
(`main-corrected-2.tex`, lines 365, 417). -/
def samplingTimeSet (τ : ℝ) : Set ℝ :=
  Set.range (samplingTime τ)

theorem samplingTimeSet_def (τ : ℝ) : samplingTimeSet τ = Set.range (samplingTime τ) := by
  rfl

@[simp] theorem mem_samplingTimeSet_iff {τ : ℝ} {t : ℝ} :
    t ∈ samplingTimeSet τ ↔ ∃ k : ℕ, (k : ℝ) * τ = t :=
  Iff.rfl

/-- Zero-order hold piecewise-constant signal `u(t) := u_k` for `t \in [k \tau, (k + 1) \tau)`
(`main-corrected-2.tex`, lines 484, 505). -/
noncomputable def zohControl (τ : ℝ) (u_seq : ℕ → E_u) (t : ℝ) : E_u :=
  u_seq ⌊t / τ⌋₊

theorem zohControl_def (τ : ℝ) (u_seq : ℕ → E_u) (t : ℝ) :
    zohControl τ u_seq t = u_seq ⌊t / τ⌋₊ := by
  rfl

/-- On each sampling interval `[k \tau, (k + 1) \tau)` with `\tau > 0`, the zero-order hold signal
`zohControl τ u_seq` equals `u_seq k` (`\eqref{eq:closedloop_perception}`, line 476). -/
theorem zohControl_eq_of_mem_Ico {τ : ℝ} (hτ : 0 < τ) (u_seq : ℕ → E_u) {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico ((k : ℝ) * τ) (((k + 1 : ℕ) : ℝ) * τ)) :
    zohControl τ u_seq t = u_seq k := by
  rw [zohControl_def]
  congr 1
  have hk0 : 0 ≤ (k : ℝ) * τ := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hτ)
  have ht0 : 0 ≤ t := le_trans hk0 ht.1
  rw [Nat.floor_eq_iff (div_nonneg ht0 (le_of_lt hτ))]
  exact ⟨(le_div_iff₀ hτ).mpr ht.1, (div_lt_iff₀ hτ).mpr (by simpa [Nat.cast_add] using ht.2)⟩

@[simp] theorem zohControl_samplingTime {τ : ℝ} (hτ : 0 < τ) (u_seq : ℕ → E_u) (k : ℕ) :
    zohControl τ u_seq (samplingTime τ k) = u_seq k :=
  zohControl_eq_of_mem_Ico hτ u_seq
    ⟨le_rfl, by simp [samplingTime, add_mul, hτ]⟩

variable [NormedAddCommGroup E_x]

/-- **Assumption 6** (`\label{as:trainingSet}`, lines 438–440): the training points
`\{x^{(i)}\}_{i=1}^N` are drawn from the compact set
`\mathcal{X}_{\mathrm{tr}} := \mathcal{X}_{eq} + \mathcal{B}_n[r_{\mathrm{tr}}]` with
`0 < r₀ \le r_{\mathrm{tr}} \le r`. -/
def IsTrainingSetInDomain (h : E_u → E_w → E_x) (U_c : Set E_u) (W_c : Set E_w)
    (r₀ r_tr r : ℝ) {N : ℕ} (x_train : Fin N → E_x) : Prop :=
  0 < r₀ ∧ r₀ ≤ r_tr ∧ r_tr ≤ r ∧
    ∀ i : Fin N, x_train i ∈ closedThickenedEquilibriumSet h U_c W_c r_tr

theorem isTrainingSetInDomain_def (h : E_u → E_w → E_x) (U_c : Set E_u) (W_c : Set E_w)
    (r₀ r_tr r : ℝ) {N : ℕ} (x_train : Fin N → E_x) :
    IsTrainingSetInDomain h U_c W_c r₀ r_tr r x_train =
      (0 < r₀ ∧ r₀ ≤ r_tr ∧ r_tr ≤ r ∧
        ∀ i : Fin N, x_train i ∈ closedThickenedEquilibriumSet h U_c W_c r_tr) := by
  rfl

@[simp] theorem isTrainingSetInDomain_iff {h : E_u → E_w → E_x} {U_c : Set E_u} {W_c : Set E_w}
    {r₀ r_tr r : ℝ} {N : ℕ} {x_train : Fin N → E_x} :
    IsTrainingSetInDomain h U_c W_c r₀ r_tr r x_train ↔
      0 < r₀ ∧ r₀ ≤ r_tr ∧ r_tr ≤ r ∧
        ∀ i : Fin N, x_train i ∈ closedThickenedEquilibriumSet h U_c W_c r_tr :=
  Iff.rfl

/-- The perception training set `\mathcal{Q} := q(\mathcal{X}_{\mathrm{tr}})` associated with the
state training set `\mathcal{X}_{\mathrm{tr}} := \mathcal{X}_{eq} + \mathcal{B}_n[r_{\mathrm{tr}}]`
(`main-corrected-2.tex`, line 454). -/
def perceptionTrainingSet (q : E_x → E_z) (h : E_u → E_w → E_x)
    (U_c : Set E_u) (W_c : Set E_w) (r_tr : ℝ) : Set E_z :=
  q '' closedThickenedEquilibriumSet h U_c W_c r_tr

theorem perceptionTrainingSet_def (q : E_x → E_z) (h : E_u → E_w → E_x)
    (U_c : Set E_u) (W_c : Set E_w) (r_tr : ℝ) :
    perceptionTrainingSet q h U_c W_c r_tr =
      q '' closedThickenedEquilibriumSet h U_c W_c r_tr := by
  rfl

@[simp] theorem mem_perceptionTrainingSet_iff {q : E_x → E_z} {h : E_u → E_w → E_x}
    {U_c : Set E_u} {W_c : Set E_w} {r_tr : ℝ} {ζ : E_z} :
    ζ ∈ perceptionTrainingSet q h U_c W_c r_tr ↔
      ∃ x ∈ closedThickenedEquilibriumSet h U_c W_c r_tr, q x = ζ :=
  Iff.rfl

/-- In a proper normed space (such as `\mathbb{R}^{n_x}`), the training domain
`\mathcal{X}_{\mathrm{tr}} = \mathcal{X}_{eq} + \mathcal{B}_n[r_{\mathrm{tr}}]` is compact whenever
`\mathcal{X}_{eq}` is compact (`main-corrected-2.tex`, line 448). -/
theorem isCompact_closedThickenedEquilibriumSet [ProperSpace E_x]
    {h : E_u → E_w → E_x} {U_c : Set E_u} {W_c : Set E_w}
    (hXeq : IsCompact (equilibriumSet h U_c W_c)) (r_tr : ℝ) :
    IsCompact (closedThickenedEquilibriumSet h U_c W_c r_tr) := by
  rw [closedThickenedEquilibriumSet_def]
  exact hXeq.add (isCompact_closedBall (0 : E_x) r_tr)

/-- Under Assumption 4 and Assumption 6, the perception set
`\mathcal{Q} := q(\mathcal{X}_{\mathrm{tr}})` is compact (`main-corrected-2.tex`, line 454). -/
theorem isCompact_perceptionTrainingSet [ProperSpace E_x] [TopologicalSpace E_z]
    {X : Set E_x} {q : E_x → E_z} {p : E_z → E_x} {ε_bar : ℝ}
    (hp : IsPerceptionObservationPair X q p ε_bar)
    {h : E_u → E_w → E_x} {U_c : Set E_u} {W_c : Set E_w} {r_tr : ℝ}
    (hXeq : IsCompact (equilibriumSet h U_c W_c))
    (hsub : closedThickenedEquilibriumSet h U_c W_c r_tr ⊆ X) :
    IsCompact (perceptionTrainingSet q h U_c W_c r_tr) := by
  rw [perceptionTrainingSet_def]
  exact (isPerceptionObservationPair_iff.mp hp).2.1 _ hsub
    (isCompact_closedThickenedEquilibriumSet hXeq r_tr)

variable [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u]

/-- Sampled gradient map `\Psi_k(u, x) := \nabla \phi_k(u) + H(u)^\top \nabla \psi_k(x)` at
sampling time `k \tau` (`main-corrected-2.tex`, line 434). -/
noncomputable def sampledGradMap (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ : ℝ) (k : ℕ) (u : E_u) (x : E_x) : E_u :=
  approxCompositeGrad grad_ϕ grad_ψ H (samplingTime τ k) u x

theorem sampledGradMap_def (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ : ℝ) (k : ℕ) (u : E_u) (x : E_x) :
    sampledGradMap grad_ϕ grad_ψ H τ k u x =
      approxCompositeGrad grad_ϕ grad_ψ H (samplingTime τ k) u x := by
  rfl

@[simp] theorem sampledGradMap_apply (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ : ℝ) (k : ℕ) (u : E_u) (x : E_x) :
    sampledGradMap grad_ϕ grad_ψ H τ k u x =
      grad_ϕ ((k : ℝ) * τ) u + (H u).adjoint (grad_ψ ((k : ℝ) * τ) x) := by
  rfl

/-- Projected-gradient update map
`T_k(u, x) := \Pi_{\mathcal{U}_c}\{u - \eta \Psi_k(u, x)\}` used in both the ideal controller
`\eqref{eq:ideal-controller}` (line 418) and the perception-based controller
`\eqref{eq:closedloop_perception}` (lines 475, 702–704). -/
noncomputable def projectedGradStep (U_c : Set E_u)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (k : ℕ) (u : E_u) (x : E_x) : E_u :=
  Optimization.metricProj U_c (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x)

theorem projectedGradStep_def (U_c : Set E_u)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (k : ℕ) (u : E_u) (x : E_x) :
    projectedGradStep U_c grad_ϕ grad_ψ H τ η k u x =
      Optimization.metricProj U_c (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x) := by
  rfl

@[simp] theorem projectedGradStep_apply (U_c : Set E_u)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (k : ℕ) (u : E_u) (x : E_x) :
    projectedGradStep U_c grad_ϕ grad_ψ H τ η k u x =
      Optimization.metricProj U_c (u - η • sampledGradMap grad_ϕ grad_ψ H τ k u x) := by
  rfl

/-- Every iterate produced by `projectedGradStep` belongs to the nonempty closed convex control
constraint set `\mathcal{U}_c`. -/
theorem projectedGradStep_mem {U_c : Set E_u}
    (hne : U_c.Nonempty) (hclosed : IsClosed U_c) (hconv : Convex ℝ U_c)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (k : ℕ) (u : E_u) (x : E_x) :
    projectedGradStep U_c grad_ϕ grad_ψ H τ η k u x ∈ U_c :=
  Optimization.metricProj_mem hne hclosed hconv _

/-- Ideal full-state feedback projected-gradient controller recursion
`u_{k+1} = \Pi_{\mathcal{U}_c}\{u_k - \eta \Psi_{k+1}(u_k, x_{k+1})\}`
(`\eqref{eq:ideal-controller}`, line 418). -/
def IsIdealControllerSequence (U_c : Set E_u)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (x_seq : ℕ → E_x) (u_seq : ℕ → E_u) : Prop :=
  u_seq 0 ∈ U_c ∧
    ∀ k : ℕ, u_seq (k + 1) =
      projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (x_seq (k + 1))

theorem isIdealControllerSequence_def (U_c : Set E_u)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ) (x_seq : ℕ → E_x) (u_seq : ℕ → E_u) :
    IsIdealControllerSequence U_c grad_ϕ grad_ψ H τ η x_seq u_seq =
      (u_seq 0 ∈ U_c ∧
        ∀ k : ℕ, u_seq (k + 1) =
          projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (x_seq (k + 1))) := by
  rfl

@[simp] theorem isIdealControllerSequence_iff {U_c : Set E_u}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {τ η : ℝ} {x_seq : ℕ → E_x} {u_seq : ℕ → E_u} :
    IsIdealControllerSequence U_c grad_ϕ grad_ψ H τ η x_seq u_seq ↔
      u_seq 0 ∈ U_c ∧
        ∀ k : ℕ, u_seq (k + 1) =
          projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (x_seq (k + 1)) :=
  Iff.rfl

/-- **Algorithm 1** (`\label{alg:perception_cost}`, `\eqref{eq:closedloop_perception}`,
lines 451–479): closed-loop perception-based sampled-data dynamical system
- `x` is continuous on `[0, \infty)` and satisfies `\dot x(t) = f(x(t), u_k, w(t))` on every open
  sampling interval `(k \tau, (k + 1) \tau)` (where `u(t) = u_k` is held constant by the
  zero-order hold),
- `\zeta_k = q(x(k \tau))`,
- `u_{k+1} = \Pi_{\mathcal{U}_c}\{u_k - \eta \Psi_{k+1}(u_k, \hat p(\zeta_{k+1}))\}`,
- `u(t) = u_k` for `t \in [k \tau, (k + 1) \tau)`. -/
def IsPerceptionClosedLoopTrajectory (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U_c : Set E_u) (W : Set E_w)
    (q : E_x → E_z) (p_hat : E_z → E_x)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ)
    (w : ℝ → E_w) (x : ℝ → E_x) (u_seq : ℕ → E_u) (ζ_seq : ℕ → E_z) : Prop :=
  0 < τ ∧ 0 < η ∧ u_seq 0 ∈ U_c ∧
    ContinuousOn x (Ici 0) ∧
    (∀ t ≥ 0, x t ∈ X ∧ zohControl τ u_seq t ∈ U_c ∧ w t ∈ W) ∧
    (∀ k : ℕ, ∀ t ∈ Ioo (samplingTime τ k) (samplingTime τ (k + 1)),
      HasDerivAt x (f (x t) (zohControl τ u_seq t) (w t)) t) ∧
    (∀ k : ℕ, ζ_seq k = q (x (samplingTime τ k))) ∧
    ∀ k : ℕ, u_seq (k + 1) =
      projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (p_hat (ζ_seq (k + 1)))

theorem isPerceptionClosedLoopTrajectory_def (f : E_x → E_u → E_w → E_x)
    (X : Set E_x) (U_c : Set E_u) (W : Set E_w)
    (q : E_x → E_z) (p_hat : E_z → E_x)
    (grad_ϕ : ℝ → E_u → E_u) (grad_ψ : ℝ → E_x → E_x)
    (H : E_u → (E_u →L[ℝ] E_x)) (τ η : ℝ)
    (w : ℝ → E_w) (x : ℝ → E_x) (u_seq : ℕ → E_u) (ζ_seq : ℕ → E_z) :
    IsPerceptionClosedLoopTrajectory f X U_c W q p_hat grad_ϕ grad_ψ H τ η w x u_seq ζ_seq =
      (0 < τ ∧ 0 < η ∧ u_seq 0 ∈ U_c ∧
        ContinuousOn x (Ici 0) ∧
        (∀ t ≥ 0, x t ∈ X ∧ zohControl τ u_seq t ∈ U_c ∧ w t ∈ W) ∧
        (∀ k : ℕ, ∀ t ∈ Ioo (samplingTime τ k) (samplingTime τ (k + 1)),
          HasDerivAt x (f (x t) (zohControl τ u_seq t) (w t)) t) ∧
        (∀ k : ℕ, ζ_seq k = q (x (samplingTime τ k))) ∧
        ∀ k : ℕ, u_seq (k + 1) =
          projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (p_hat (ζ_seq (k + 1)))) := by
  rfl

@[simp] theorem isPerceptionClosedLoopTrajectory_iff {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U_c : Set E_u} {W : Set E_w}
    {q : E_x → E_z} {p_hat : E_z → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)} {τ η : ℝ}
    {w : ℝ → E_w} {x : ℝ → E_x} {u_seq : ℕ → E_u} {ζ_seq : ℕ → E_z} :
    IsPerceptionClosedLoopTrajectory f X U_c W q p_hat grad_ϕ grad_ψ H τ η w x u_seq ζ_seq ↔
      0 < τ ∧ 0 < η ∧ u_seq 0 ∈ U_c ∧
        ContinuousOn x (Ici 0) ∧
        (∀ t ≥ 0, x t ∈ X ∧ zohControl τ u_seq t ∈ U_c ∧ w t ∈ W) ∧
        (∀ k : ℕ, ∀ t ∈ Ioo (samplingTime τ k) (samplingTime τ (k + 1)),
          HasDerivAt x (f (x t) (zohControl τ u_seq t) (w t)) t) ∧
        (∀ k : ℕ, ζ_seq k = q (x (samplingTime τ k))) ∧
        ∀ k : ℕ, u_seq (k + 1) =
          projectedGradStep U_c grad_ϕ grad_ψ H τ η (k + 1) (u_seq k) (p_hat (ζ_seq (k + 1))) :=
  Iff.rfl

end SampledDataRegulation

end Papers.arxiv_2211_10020
