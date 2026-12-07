module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Lin, Erick Delage, and Timothy C. Y. Chan, "Conformal Inverse Optimization",
arXiv:2402.01489 (NeurIPS 2024 preprint), https://arxiv.org/abs/2402.01489.
Original paper copyright (c) 2024 Bo Lin, Erick Delage, and Timothy C. Y. Chan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Conformal Inverse Optimization

This module formalizes the foundational objects, evaluation metrics, geometric uncertainty sets,
robust forward optimization problem, and calibration problem for conformal inverse optimization.

## Main declarations

* `Papers.arxiv_2402_01489.ForwardProblem`: parametric forward optimization problem with
  linear-in-parameter objective (`ForwardProblem.obj`) and feasible region
  (`ForwardProblem.feasible`).
* `Papers.arxiv_2402_01489.ForwardProblem.lipschitzConst`, `ForwardProblem.obj_sub_le`,
  `ForwardProblem.abs_obj_sub_le`, `ForwardProblem.exists_lipschitzConst`: explicit $\ell_2$
  Lipschitz constant $\nu(x) = \sqrt{\sum_i f_i(x)^2}$ of the objective with respect to $\theta$.
* `Papers.arxiv_2402_01489.ForwardProblem.optSet` and `ForwardProblem.invFeasSet`: forward
  optimal solution set $\mathcal{X}^{\mathrm{OPT}}(\theta, u)$ and unit-sphere inverse feasible
  set $\Theta^{\mathrm{OPT}}(x, u)$, with closedness and compactness.
* `Papers.arxiv_2402_01489.ForwardProblem.HasBoundedInvFeasSet` and
  `Papers.arxiv_2402_01489.HasBoundedDivergence`: bounded inverse feasible set diameter and
  bounded parameter divergence assumptions.
* `Papers.arxiv_2402_01489.ForwardProblem.actualOptGap`, `ForwardProblem.perceivedOptGap`, and
  `ForwardProblem.subOptLoss`: actual optimality gap (AOG), perceived optimality gap (POG), and
  sub-optimality loss $\ell_{\mathrm{S}}$.
* `Papers.arxiv_2402_01489.sphericalCap`: unit-sphere angular uncertainty set
  $\mathcal{C}(\bar{\theta}, \alpha)$, together with closedness, compactness, monotonicity,
  endpoint characterizations, sharp Euclidean diameter bounds
  (`norm_sub_le_two_mul_sin_of_mem_sphericalCap`,
  `norm_sub_le_two_mul_sin_min_of_mem_sphericalCap`), and the trigonometric comparison
  `two_mul_sin_le_two_sub_two_mul_cos_two_mul`.
* `Papers.arxiv_2402_01489.ForwardProblem.robustObj` and `ForwardProblem.robustOptSet`: robust
  forward optimization objective and optimal solution set.
* `Papers.arxiv_2402_01489.ForwardProblem.CalibFeasible`, `ForwardProblem.IsCalibOptimal`,
  `ForwardProblem.conformityScore`, and `ForwardProblem.relaxedConformityScore`: calibration
  problem feasibility, optimality, and conformity score characterizations including exact
  equivalence with the unit-ball relaxation when the conformity score is nonnegative.

## Source correspondence

Formalizes `paper.tex` (`arXiv:2402.01489`):

* Section 2 (`sec:prelim`): forward problem Eq. (1), linear-in-parameter objective, Assumptions
  1–3 (`asm:iid`, `asm:bounded_inv_feas`, `asm:bnd_div`, Eq. (2)), Definitions 1–3 (`eq:aog`,
  `eq:pog`, `eq:sub_opt_loss`, Eqs. (3)–(4) and (6)), robust forward optimization and spherical
  cap uncertainty set (`def:cone`, Eqs. (8)–(9)).
* Section 3 (`sec:cio`): calibration problem (`prob:calib`, Eq. (10)), inline conformity scores
  $c_k$ in `thm:cali_reform_cone`, and Lemma 3 (`lemma:lipschiz`, proved in Appendix B.4,
  lines 1196–1213).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2402_01489

/-! ### Forward Optimization Problem and Objective Function -/

/-- A parametric forward optimization problem $\mathbf{FO}(\theta, u)$ whose objective is linear
in the parameter $\theta \in \mathbb{R}^d$ via basis functions `basis i : X → ℝ` and whose
feasible region is `feasible u ⊆ X`. -/
@[ext]
structure ForwardProblem (d : ℕ) (X U : Type*) where
  /-- The $d$ basis functions $f_i : X \to \mathbb{R}$ forming the linear-in-parameter objective. -/
  basis : Fin d → X → ℝ
  /-- The feasible region $\mathcal{X}(u) \subseteq X$ parameterized by exogenous $u \in U$. -/
  feasible : U → Set X

section ForwardProblem

variable {d : ℕ} {X U : Type*} (P : ForwardProblem d X U)

/-- The linear-in-parameter objective $f(\theta, x) = \sum_{i} \theta_i f_i(x)$. -/
def ForwardProblem.obj (θ : EuclideanSpace ℝ (Fin d)) (x : X) : ℝ :=
  ∑ i : Fin d, θ i * P.basis i x

lemma ForwardProblem.obj_def (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    P.obj θ x = ∑ i : Fin d, θ i * P.basis i x := rfl

/-- The objective equals the Euclidean inner product of $\theta$ with the basis vector at $x$. -/
lemma ForwardProblem.obj_eq_inner (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    P.obj θ x = inner ℝ θ (WithLp.toLp 2 (fun i ↦ P.basis i x)) := by
  rw [ForwardProblem.obj_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

@[simp, grind =]
lemma ForwardProblem.obj_zero (x : X) : P.obj 0 x = 0 := by
  simp [ForwardProblem.obj_def]

@[simp, grind =]
lemma ForwardProblem.obj_add (θ θ' : EuclideanSpace ℝ (Fin d)) (x : X) :
    P.obj (θ + θ') x = P.obj θ x + P.obj θ' x := by
  simp [ForwardProblem.obj_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
lemma ForwardProblem.obj_sub (θ θ' : EuclideanSpace ℝ (Fin d)) (x : X) :
    P.obj (θ - θ') x = P.obj θ x - P.obj θ' x := by
  simp [ForwardProblem.obj_def, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
lemma ForwardProblem.obj_neg (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    P.obj (-θ) x = -P.obj θ x := by
  simp [ForwardProblem.obj_def]

@[simp, grind =]
lemma ForwardProblem.obj_smul (c : ℝ) (θ : EuclideanSpace ℝ (Fin d)) (x : X) :
    P.obj (c • θ) x = c * P.obj θ x := by
  simp [ForwardProblem.obj_def, mul_assoc, Finset.mul_sum]

/-- For fixed decision $x$, the objective $\theta \mapsto f(\theta, x)$ is continuous. -/
lemma ForwardProblem.continuous_obj_param (x : X) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ P.obj θ x) := by
  have h : (fun θ : EuclideanSpace ℝ (Fin d) ↦ P.obj θ x) =
      fun θ ↦ inner ℝ θ (WithLp.toLp 2 (fun i ↦ P.basis i x)) :=
    funext fun θ ↦ P.obj_eq_inner θ x
  rw [h]
  exact continuous_id.inner continuous_const

/-- For fixed decision $x$, the objective $\theta \mapsto f(\theta, x)$ is measurable. -/
lemma ForwardProblem.measurable_obj_param (x : X) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ P.obj θ x) :=
  (P.continuous_obj_param x).measurable

/-! ### Lipschitz Continuity in the Parameter -/

/-- The $\ell_2$ Lipschitz constant $\nu(x) = \sqrt{\sum_i f_i(x)^2}$ of the objective in $\theta$
for a fixed decision $x$. -/
def ForwardProblem.lipschitzConst (x : X) : ℝ :=
  √(∑ i : Fin d, (P.basis i x) ^ 2)

lemma ForwardProblem.lipschitzConst_def (x : X) :
    P.lipschitzConst x = √(∑ i : Fin d, (P.basis i x) ^ 2) := rfl

lemma ForwardProblem.lipschitzConst_nonneg (x : X) : 0 ≤ P.lipschitzConst x :=
  Real.sqrt_nonneg _

/-- The Lipschitz constant $\nu(x)$ equals the Euclidean norm of the basis vector at $x$. -/
lemma ForwardProblem.lipschitzConst_eq_norm (x : X) :
    P.lipschitzConst x = ‖WithLp.toLp 2 (fun i ↦ P.basis i x)‖ := by
  rw [ForwardProblem.lipschitzConst_def, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Absolute $\ell_2$ Lipschitz bound on the objective with respect to $\theta$ for fixed $x$. -/
theorem ForwardProblem.abs_obj_sub_le (θ θ' : EuclideanSpace ℝ (Fin d)) (x : X) :
    |P.obj θ x - P.obj θ' x| ≤ P.lipschitzConst x * ‖θ - θ'‖ := by
  rw [← P.obj_sub, P.obj_eq_inner, P.lipschitzConst_eq_norm, mul_comm]
  exact abs_real_inner_le_norm (θ - θ') (WithLp.toLp 2 (fun i ↦ P.basis i x))

/-- One-sided $\ell_2$ Lipschitz bound on the objective with respect to $\theta$ for fixed $x$. -/
theorem ForwardProblem.obj_sub_le (θ θ' : EuclideanSpace ℝ (Fin d)) (x : X) :
    P.obj θ x - P.obj θ' x ≤ P.lipschitzConst x * ‖θ - θ'‖ :=
  (le_abs_self _).trans (P.abs_obj_sub_le θ θ' x)

/-- For every decision $x$, there exists a nonnegative constant $\nu$ such that
$f(\theta, x) - f(\theta', x) \le \nu \|\theta - \theta'\|_2$ for all $\theta, \theta'$. -/
theorem ForwardProblem.exists_lipschitzConst (x : X) :
    ∃ ν ≥ 0, ∀ θ θ' : EuclideanSpace ℝ (Fin d), P.obj θ x - P.obj θ' x ≤ ν * ‖θ - θ'‖ :=
  ⟨P.lipschitzConst x, P.lipschitzConst_nonneg x, fun θ θ' ↦ P.obj_sub_le θ θ' x⟩

/-! ### Forward Optimal Solutions and Inverse Feasible Set -/

/-- The set $\mathcal{X}^{\mathrm{OPT}}(\theta, u)$ of optimal solutions to
$\mathbf{FO}(\theta, u)$. -/
def ForwardProblem.optSet (θ : EuclideanSpace ℝ (Fin d)) (u : U) : Set X :=
  {x ∈ P.feasible u | ∀ y ∈ P.feasible u, P.obj θ x ≤ P.obj θ y}

lemma ForwardProblem.optSet_def (θ : EuclideanSpace ℝ (Fin d)) (u : U) :
    P.optSet θ u = {x ∈ P.feasible u | ∀ y ∈ P.feasible u, P.obj θ x ≤ P.obj θ y} := rfl

@[simp, grind =]
lemma ForwardProblem.mem_optSet_iff {θ : EuclideanSpace ℝ (Fin d)} {u : U} {x : X} :
    x ∈ P.optSet θ u ↔ x ∈ P.feasible u ∧ ∀ y ∈ P.feasible u, P.obj θ x ≤ P.obj θ y :=
  Iff.rfl

lemma ForwardProblem.optSet_subset_feasible (θ : EuclideanSpace ℝ (Fin d)) (u : U) :
    P.optSet θ u ⊆ P.feasible u :=
  fun _ hx ↦ hx.1

/-- Positive scaling of $\theta$ leaves the forward optimal solution set unchanged. -/
lemma ForwardProblem.optSet_smul_pos {β : ℝ} (hβ : 0 < β)
    (θ : EuclideanSpace ℝ (Fin d)) (u : U) :
    P.optSet (β • θ) u = P.optSet θ u := by
  ext x
  simp only [ForwardProblem.mem_optSet_iff, ForwardProblem.obj_smul, mul_le_mul_iff_right₀ hβ]

@[simp, grind =]
lemma ForwardProblem.optSet_zero (u : U) : P.optSet 0 u = P.feasible u := by
  ext x
  simp

/-- The unit-sphere inverse feasible set $\Theta^{\mathrm{OPT}}(x, u)$ of unit parameter vectors
making $x$ optimal for $\mathbf{FO}(\theta, u)$. -/
def ForwardProblem.invFeasSet (x : X) (u : U) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | x ∈ P.optSet θ u ∧ ‖θ‖ = 1}

lemma ForwardProblem.invFeasSet_def (x : X) (u : U) :
    P.invFeasSet x u = {θ | x ∈ P.optSet θ u ∧ ‖θ‖ = 1} := rfl

@[simp, grind =]
lemma ForwardProblem.mem_invFeasSet_iff {x : X} {u : U} {θ : EuclideanSpace ℝ (Fin d)} :
    θ ∈ P.invFeasSet x u ↔ x ∈ P.optSet θ u ∧ ‖θ‖ = 1 :=
  Iff.rfl

/-- The inverse feasible set $\Theta^{\mathrm{OPT}}(x, u)$ is closed. -/
theorem ForwardProblem.isClosed_invFeasSet (x : X) (u : U) :
    IsClosed (P.invFeasSet x u) := by
  by_cases hx : x ∈ P.feasible u
  · have hEq : P.invFeasSet x u =
        (⋂ y ∈ P.feasible u, {θ : EuclideanSpace ℝ (Fin d) | P.obj θ x ≤ P.obj θ y}) ∩
          {θ : EuclideanSpace ℝ (Fin d) | ‖θ‖ = 1} := by
      ext θ
      simp [hx]
    rw [hEq]
    refine IsClosed.inter ?_ (isClosed_eq continuous_norm continuous_const)
    exact isClosed_biInter fun y _ ↦
      isClosed_le (P.continuous_obj_param x) (P.continuous_obj_param y)
  · have hEq : P.invFeasSet x u = ∅ := by
      ext θ
      simp [hx]
    rw [hEq]
    exact isClosed_empty

/-- The inverse feasible set $\Theta^{\mathrm{OPT}}(x, u)$ is compact. -/
theorem ForwardProblem.isCompact_invFeasSet (x : X) (u : U) :
    IsCompact (P.invFeasSet x u) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
    (P.isClosed_invFeasSet x u) ?_
  intro θ hθ
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hθ.2.le

/-! ### Standing Assumptions -/

/-- Bounded inverse feasible set assumption: for every $u \in \mathcal{U}$ and feasible
$x \in \mathcal{X}(u)$, any two parameters in $\Theta^{\mathrm{OPT}}(x, u)$ are at Euclidean
distance at most $\eta$. -/
def ForwardProblem.HasBoundedInvFeasSet (𝒰 : Set U) (η : ℝ) : Prop :=
  ∀ u ∈ 𝒰, ∀ x ∈ P.feasible u, ∀ θ ∈ P.invFeasSet x u, ∀ θ' ∈ P.invFeasSet x u,
    ‖θ - θ'‖ ≤ η

lemma ForwardProblem.hasBoundedInvFeasSet_def (𝒰 : Set U) (η : ℝ) :
    P.HasBoundedInvFeasSet 𝒰 η =
      ∀ u ∈ 𝒰, ∀ x ∈ P.feasible u, ∀ θ ∈ P.invFeasSet x u, ∀ θ' ∈ P.invFeasSet x u,
        ‖θ - θ'‖ ≤ η := rfl

@[simp, grind =]
lemma ForwardProblem.hasBoundedInvFeasSet_iff (𝒰 : Set U) (η : ℝ) :
    P.HasBoundedInvFeasSet 𝒰 η ↔
      ∀ u ∈ 𝒰, ∀ x ∈ P.feasible u, ∀ θ ∈ P.invFeasSet x u, ∀ θ' ∈ P.invFeasSet x u,
        ‖θ - θ'‖ ≤ η :=
  Iff.rfl

end ForwardProblem

/-- Bounded divergence assumption: the Euclidean distance between the expected perceived parameter
$\mathbb{E}[\hat{\theta}]$ and the ground-truth parameter $\theta^*$ is at most $\sigma$. -/
def HasBoundedDivergence {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θHat : Ω → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : Prop :=
  ‖(∫ ω, θHat ω ∂μ) - θStar‖ ≤ σ

lemma hasBoundedDivergence_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θHat : Ω → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    HasBoundedDivergence μ θHat θStar σ = (‖(∫ ω, θHat ω ∂μ) - θStar‖ ≤ σ) := rfl

@[simp, grind =]
lemma hasBoundedDivergence_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θHat : Ω → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    HasBoundedDivergence μ θHat θStar σ ↔ ‖(∫ ω, θHat ω ∂μ) - θStar‖ ≤ σ :=
  Iff.rfl

/-! ### Evaluation Metrics: AOG, POG, and Sub-Optimality Loss -/

section Metrics

variable {d : ℕ} {X U : Type*} (P : ForwardProblem d X U)

/-- The actual optimality gap $\mathrm{AOG}(\bar{x}) =
\mathbb{E}[f(\theta^*, \bar{x}) - f(\theta^*, x^*)]$ with respect to ground-truth parameter
$\theta^*$ and reference optimal decision $x^*$. -/
def ForwardProblem.actualOptGap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θStar : EuclideanSpace ℝ (Fin d)) (xBar xOptStar : Ω → X) : ℝ :=
  ∫ ω, (P.obj θStar (xBar ω) - P.obj θStar (xOptStar ω)) ∂μ

lemma ForwardProblem.actualOptGap_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θStar : EuclideanSpace ℝ (Fin d)) (xBar xOptStar : Ω → X) :
    P.actualOptGap μ θStar xBar xOptStar =
      ∫ ω, (P.obj θStar (xBar ω) - P.obj θStar (xOptStar ω)) ∂μ := rfl

/-- The actual optimality gap is nonnegative whenever `xBar` is feasible and `xOptStar` is
optimal for $\theta^*$ pointwise. -/
lemma ForwardProblem.actualOptGap_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θStar : EuclideanSpace ℝ (Fin d)) (u : Ω → U) (xBar xOptStar : Ω → X)
    (hBar : ∀ ω, xBar ω ∈ P.feasible (u ω))
    (hOpt : ∀ ω, xOptStar ω ∈ P.optSet θStar (u ω)) :
    0 ≤ P.actualOptGap μ θStar xBar xOptStar := by
  rw [ForwardProblem.actualOptGap_def]
  exact integral_nonneg fun ω ↦ sub_nonneg.mpr ((hOpt ω).2 (xBar ω) (hBar ω))

/-- The perceived optimality gap $\mathrm{POG}(\bar{x}) =
\mathbb{E}[f(\hat{\theta}, \bar{x}) - f(\hat{\theta}, \hat{x})]$ with respect to perceived
parameters $\hat{\theta}$ and observed decisions $\hat{x}$. -/
def ForwardProblem.perceivedOptGap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θHat : Ω → EuclideanSpace ℝ (Fin d)) (xBar xHat : Ω → X) : ℝ :=
  ∫ ω, (P.obj (θHat ω) (xBar ω) - P.obj (θHat ω) (xHat ω)) ∂μ

lemma ForwardProblem.perceivedOptGap_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θHat : Ω → EuclideanSpace ℝ (Fin d)) (xBar xHat : Ω → X) :
    P.perceivedOptGap μ θHat xBar xHat =
      ∫ ω, (P.obj (θHat ω) (xBar ω) - P.obj (θHat ω) (xHat ω)) ∂μ := rfl

/-- The perceived optimality gap is nonnegative whenever `xBar` is feasible and `xHat` is optimal
for the perceived parameter $\hat{\theta}$ pointwise. -/
lemma ForwardProblem.perceivedOptGap_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (θHat : Ω → EuclideanSpace ℝ (Fin d)) (u : Ω → U) (xBar xHat : Ω → X)
    (hBar : ∀ ω, xBar ω ∈ P.feasible (u ω))
    (hHat : ∀ ω, xHat ω ∈ P.optSet (θHat ω) (u ω)) :
    0 ≤ P.perceivedOptGap μ θHat xBar xHat := by
  rw [ForwardProblem.perceivedOptGap_def]
  exact integral_nonneg fun ω ↦ sub_nonneg.mpr ((hHat ω).2 (xBar ω) (hBar ω))

/-- The sub-optimality loss $\ell_{\mathrm{S}}(\hat{x}, \mathcal{X}^{\mathrm{OPT}}(\theta, u))
= \sup_{x \in \mathcal{X}(u)} (f(\theta, \hat{x}) - f(\theta, x))$. -/
def ForwardProblem.subOptLoss (θ : EuclideanSpace ℝ (Fin d)) (u : U) (xHat : X) : ℝ :=
  sSup ((fun x ↦ P.obj θ xHat - P.obj θ x) '' P.feasible u)

lemma ForwardProblem.subOptLoss_def (θ : EuclideanSpace ℝ (Fin d)) (u : U) (xHat : X) :
    P.subOptLoss θ u xHat = sSup ((fun x ↦ P.obj θ xHat - P.obj θ x) '' P.feasible u) := rfl

private lemma ForwardProblem.bddAbove_subOptLoss_image {θ : EuclideanSpace ℝ (Fin d)} {u : U}
    {xHat : X} (hb : BddBelow (P.obj θ '' P.feasible u)) :
    BddAbove ((fun x ↦ P.obj θ xHat - P.obj θ x) '' P.feasible u) := by
  rcases hb with ⟨m, hm⟩
  refine ⟨P.obj θ xHat - m, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact sub_le_sub_left (hm ⟨x, hx, rfl⟩) _

/-- Every feasible decision $y \in \mathcal{X}(u)$ satisfies
$f(\theta, \hat{x}) - f(\theta, y) \le \ell_{\mathrm{S}}(\hat{x}, \theta, u)$ when the forward
objective is bounded below on $\mathcal{X}(u)$. -/
lemma ForwardProblem.sub_obj_le_subOptLoss {θ : EuclideanSpace ℝ (Fin d)} {u : U}
    (xHat : X) {y : X}
    (hb : BddBelow (P.obj θ '' P.feasible u)) (hy : y ∈ P.feasible u) :
    P.obj θ xHat - P.obj θ y ≤ P.subOptLoss θ u xHat := by
  rw [ForwardProblem.subOptLoss_def]
  exact le_csSup (P.bddAbove_subOptLoss_image hb) ⟨y, hy, rfl⟩

/-- The sub-optimality loss is nonnegative for any feasible $\hat{x}$ when the forward objective
is bounded below on $\mathcal{X}(u)$. -/
lemma ForwardProblem.subOptLoss_nonneg {θ : EuclideanSpace ℝ (Fin d)} {u : U} {xHat : X}
    (hx : xHat ∈ P.feasible u) (hb : BddBelow (P.obj θ '' P.feasible u)) :
    0 ≤ P.subOptLoss θ u xHat := by
  have h := P.sub_obj_le_subOptLoss xHat hb hx
  simpa using h

/-- For a feasible $\hat{x}$ with forward objective bounded below on $\mathcal{X}(u)$, the
sub-optimality loss vanishes if and only if $\hat{x} \in \mathcal{X}^{\mathrm{OPT}}(\theta, u)$. -/
theorem ForwardProblem.subOptLoss_eq_zero_iff {θ : EuclideanSpace ℝ (Fin d)} {u : U} {xHat : X}
    (hx : xHat ∈ P.feasible u) (hb : BddBelow (P.obj θ '' P.feasible u)) :
    P.subOptLoss θ u xHat = 0 ↔ xHat ∈ P.optSet θ u := by
  constructor
  · intro h0
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hle := P.sub_obj_le_subOptLoss xHat hb hy
    linarith
  · intro hopt
    refine le_antisymm ?_ (P.subOptLoss_nonneg hx hb)
    rw [ForwardProblem.subOptLoss_def]
    refine csSup_le ⟨0, ⟨xHat, hx, sub_self _⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact sub_nonpos.mpr (hopt.2 y hy)

end Metrics

/-! ### Spherical Cap Uncertainty Set and Diameter Bounds -/

section SphericalCap

variable {d : ℕ}

/-- The spherical cap uncertainty set
$\mathcal{C}(\bar{\theta}, \alpha) = \{\theta \in \mathbb{R}^d : \|\theta\|_2 = 1,\,
\langle \theta, \bar{\theta} \rangle \ge \cos \alpha\}$. -/
def sphericalCap (θBar : EuclideanSpace ℝ (Fin d)) (α : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | ‖θ‖ = 1 ∧ Real.cos α ≤ inner ℝ θ θBar}

lemma sphericalCap_def (θBar : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    sphericalCap θBar α = {θ | ‖θ‖ = 1 ∧ Real.cos α ≤ inner ℝ θ θBar} := rfl

@[simp, grind =]
lemma mem_sphericalCap_iff {θBar θ : EuclideanSpace ℝ (Fin d)} {α : ℝ} :
    θ ∈ sphericalCap θBar α ↔ ‖θ‖ = 1 ∧ Real.cos α ≤ inner ℝ θ θBar :=
  Iff.rfl

/-- Every spherical cap $\mathcal{C}(\bar{\theta}, \alpha)$ is closed. -/
theorem isClosed_sphericalCap (θBar : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    IsClosed (sphericalCap θBar α) := by
  have hEq : sphericalCap θBar α =
      {θ : EuclideanSpace ℝ (Fin d) | ‖θ‖ = 1} ∩
        {θ : EuclideanSpace ℝ (Fin d) | Real.cos α ≤ inner ℝ θ θBar} := rfl
  rw [hEq]
  exact (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le continuous_const (continuous_id.inner continuous_const))

/-- Every spherical cap $\mathcal{C}(\bar{\theta}, \alpha)$ is compact. -/
theorem isCompact_sphericalCap (θBar : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    IsCompact (sphericalCap θBar α) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).of_isClosed_subset
    (isClosed_sphericalCap θBar α) ?_
  intro θ hθ
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hθ.1.le

/-- Any unit vector $\bar{\theta}$ lies in every spherical cap centered at itself. -/
lemma mem_sphericalCap_self {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ = 1) (α : ℝ) :
    θBar ∈ sphericalCap θBar α := by
  refine ⟨hθBar, ?_⟩
  rw [real_inner_self_eq_norm_sq, hθBar]
  simpa using Real.cos_le_one α

/-- Spherical caps are monotone in the half-angle $\alpha \in [0, \pi]$. -/
lemma sphericalCap_mono {θBar : EuclideanSpace ℝ (Fin d)} {α₁ α₂ : ℝ}
    (h0 : 0 ≤ α₁) (h12 : α₁ ≤ α₂) (h2 : α₂ ≤ Real.pi) :
    sphericalCap θBar α₁ ⊆ sphericalCap θBar α₂ := by
  intro θ hθ
  refine ⟨hθ.1, ?_⟩
  exact (Real.strictAntiOn_cos.antitoneOn ⟨h0, h12.trans h2⟩ ⟨h0.trans h12, h2⟩ h12).trans hθ.2

/-- For a unit center $\bar{\theta}$, the cap of half-angle $\pi$ is the entire unit sphere. -/
lemma sphericalCap_pi {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ = 1) :
    sphericalCap θBar Real.pi = Metric.sphere 0 1 := by
  ext θ
  simp only [mem_sphericalCap_iff, Real.cos_pi, Metric.mem_sphere, dist_zero_right,
    and_iff_left_iff_imp]
  intro hθ
  have hcs := abs_real_inner_le_norm θ θBar
  rw [hθ, hθBar, mul_one] at hcs
  exact (abs_le.mp hcs).1

/-- For a unit center $\bar{\theta}$, the cap of half-angle $0$ is the singleton
$\{\bar{\theta}\}$. -/
lemma sphericalCap_zero {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ = 1) :
    sphericalCap θBar 0 = {θBar} := by
  ext θ
  simp only [mem_sphericalCap_iff, Real.cos_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hθ, hinner⟩
    have hsq : ‖θ - θBar‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hθ, hθBar]
      linarith
    have hnorm : ‖θ - θBar‖ = 0 := by nlinarith [norm_nonneg (θ - θBar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    simpa [mem_sphericalCap_iff] using mem_sphericalCap_self hθBar 0

/-- Sharp Euclidean diameter bound for a spherical cap of half-angle $\alpha \in [0, \pi/2]$:
any two points in $\mathcal{C}(\bar{\theta}, \alpha)$ satisfy
$\|\theta_1 - \theta_2\|_2 \le 2 \sin \alpha$. -/
theorem norm_sub_le_two_mul_sin_of_mem_sphericalCap {θBar θ₁ θ₂ : EuclideanSpace ℝ (Fin d)}
    {α : ℝ} (hθBar : ‖θBar‖ = 1) (h0 : 0 ≤ α) (hα : α ≤ Real.pi / 2)
    (h₁ : θ₁ ∈ sphericalCap θBar α) (h₂ : θ₂ ∈ sphericalCap θBar α) :
    ‖θ₁ - θ₂‖ ≤ 2 * Real.sin α := by
  set c₁ : ℝ := inner ℝ θ₁ θBar
  set c₂ : ℝ := inner ℝ θ₂ θBar
  set v₁ : EuclideanSpace ℝ (Fin d) := θ₁ - c₁ • θBar
  set v₂ : EuclideanSpace ℝ (Fin d) := θ₂ - c₂ • θBar
  have hv₁_orth : inner ℝ v₁ θBar = 0 := by
    simp [v₁, inner_sub_left, inner_smul_left, hθBar, c₁]
  have hv₂_orth : inner ℝ v₂ θBar = 0 := by
    simp [v₂, inner_sub_left, inner_smul_left, hθBar, c₂]
  have hv₁_sq : ‖v₁‖ ^ 2 = 1 - c₁ ^ 2 := by
    rw [show v₁ = θ₁ - c₁ • θBar from rfl, norm_sub_sq_real, h₁.1, norm_smul, hθBar,
      Real.norm_eq_abs, inner_smul_right]
    have hc₁ : inner ℝ θ₁ θBar = c₁ := rfl
    rw [hc₁, mul_one, sq_abs]
    ring
  have hv₂_sq : ‖v₂‖ ^ 2 = 1 - c₂ ^ 2 := by
    rw [show v₂ = θ₂ - c₂ • θBar from rfl, norm_sub_sq_real, h₂.1, norm_smul, hθBar,
      Real.norm_eq_abs, inner_smul_right]
    have hc₂ : inner ℝ θ₂ θBar = c₂ := rfl
    rw [hc₂, mul_one, sq_abs]
    ring
  have hdecomp : θ₁ - θ₂ = (c₁ - c₂) • θBar + (v₁ - v₂) := by
    simp [v₁, v₂, sub_smul]
    abel
  have horth : inner ℝ ((c₁ - c₂) • θBar) (v₁ - v₂) = 0 := by
    rw [inner_smul_left, real_inner_comm, inner_sub_left, hv₁_orth, hv₂_orth]
    simp
  have hnorm_sq : ‖θ₁ - θ₂‖ ^ 2 = (c₁ - c₂) ^ 2 + ‖v₁ - v₂‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, horth, norm_smul, hθBar, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have htri : ‖v₁ - v₂‖ ^ 2 ≤ (‖v₁‖ + ‖v₂‖) ^ 2 := by
    have hle : ‖v₁ - v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_sub_le v₁ v₂
    nlinarith [norm_nonneg (v₁ - v₂), norm_nonneg v₁, norm_nonneg v₂]
  have hcos_nonneg : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hα⟩
  have hsin_nonneg : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hc₁_ge : Real.cos α ≤ c₁ := h₁.2
  have hc₂_ge : Real.cos α ≤ c₂ := h₂.2
  have hc_prod : Real.cos α ^ 2 ≤ c₁ * c₂ := by nlinarith
  have hv₁_le : ‖v₁‖ ≤ Real.sin α := by
    have hsq : ‖v₁‖ ^ 2 ≤ Real.sin α ^ 2 := by
      rw [hv₁_sq]
      nlinarith [Real.sin_sq_add_cos_sq α]
    nlinarith [norm_nonneg v₁]
  have hv₂_le : ‖v₂‖ ≤ Real.sin α := by
    have hsq : ‖v₂‖ ^ 2 ≤ Real.sin α ^ 2 := by
      rw [hv₂_sq]
      nlinarith [Real.sin_sq_add_cos_sq α]
    nlinarith [norm_nonneg v₂]
  have hv_prod : ‖v₁‖ * ‖v₂‖ ≤ Real.sin α ^ 2 := by
    nlinarith [norm_nonneg v₁, norm_nonneg v₂]
  have htotal_sq : ‖θ₁ - θ₂‖ ^ 2 ≤ (2 * Real.sin α) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq α]
  nlinarith [norm_nonneg (θ₁ - θ₂)]

/-- Sharp Euclidean diameter bound for a spherical cap of nonnegative half-angle $\alpha \ge 0$:
any two points in $\mathcal{C}(\bar{\theta}, \alpha)$ satisfy
$\|\theta_1 - \theta_2\|_2 \le 2 \sin(\min(\alpha, \pi / 2))$. -/
theorem norm_sub_le_two_mul_sin_min_of_mem_sphericalCap {θBar θ₁ θ₂ : EuclideanSpace ℝ (Fin d)}
    {α : ℝ} (hθBar : ‖θBar‖ = 1) (h0 : 0 ≤ α)
    (h₁ : θ₁ ∈ sphericalCap θBar α) (h₂ : θ₂ ∈ sphericalCap θBar α) :
    ‖θ₁ - θ₂‖ ≤ 2 * Real.sin (min α (Real.pi / 2)) := by
  by_cases hle : α ≤ Real.pi / 2
  · rw [min_eq_left hle]
    exact norm_sub_le_two_mul_sin_of_mem_sphericalCap hθBar h0 hle h₁ h₂
  · push Not at hle
    rw [min_eq_right hle.le, Real.sin_pi_div_two, mul_one]
    calc
      ‖θ₁ - θ₂‖ ≤ ‖θ₁‖ + ‖θ₂‖ := norm_sub_le θ₁ θ₂
      _ = 2 := by rw [h₁.1, h₂.1]; norm_num

/-- For $\alpha \in [\pi/6, \pi/2]$, the sharp cap diameter $2 \sin \alpha$ is bounded above by
$2 - 2 \cos(2 \alpha) = 4 \sin^2 \alpha$. -/
theorem two_mul_sin_le_two_sub_two_mul_cos_two_mul {α : ℝ}
    (h₁ : Real.pi / 6 ≤ α) (h₂ : α ≤ Real.pi / 2) :
    2 * Real.sin α ≤ 2 - 2 * Real.cos (2 * α) := by
  have hsin_ge : (1 : ℝ) / 2 ≤ Real.sin α := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h₂ h₁
  have hcos2 : Real.cos (2 * α) = 1 - 2 * Real.sin α ^ 2 := by
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq α]
  rw [hcos2]
  nlinarith

end SphericalCap

/-! ### Robust Forward Optimization -/

section RobustForward

variable {d : ℕ} {X U : Type*} (P : ForwardProblem d X U)

/-- The worst-case objective $\sup_{\theta \in C} f(\theta, x)$ of the robust forward
optimization problem $\mathbf{RFO}(C, u)$. -/
def ForwardProblem.robustObj (C : Set (EuclideanSpace ℝ (Fin d))) (x : X) : ℝ :=
  sSup ((fun θ ↦ P.obj θ x) '' C)

lemma ForwardProblem.robustObj_def (C : Set (EuclideanSpace ℝ (Fin d))) (x : X) :
    P.robustObj C x = sSup ((fun θ ↦ P.obj θ x) '' C) := rfl

/-- The set of optimal solutions to the robust forward optimization problem $\mathbf{RFO}(C, u)$. -/
def ForwardProblem.robustOptSet (C : Set (EuclideanSpace ℝ (Fin d))) (u : U) : Set X :=
  {x ∈ P.feasible u | ∀ y ∈ P.feasible u, P.robustObj C x ≤ P.robustObj C y}

lemma ForwardProblem.robustOptSet_def (C : Set (EuclideanSpace ℝ (Fin d))) (u : U) :
    P.robustOptSet C u =
      {x ∈ P.feasible u | ∀ y ∈ P.feasible u, P.robustObj C x ≤ P.robustObj C y} := rfl

@[simp, grind =]
lemma ForwardProblem.mem_robustOptSet_iff {C : Set (EuclideanSpace ℝ (Fin d))} {u : U} {x : X} :
    x ∈ P.robustOptSet C u ↔
      x ∈ P.feasible u ∧ ∀ y ∈ P.feasible u, P.robustObj C x ≤ P.robustObj C y :=
  Iff.rfl

lemma ForwardProblem.robustOptSet_subset_feasible (C : Set (EuclideanSpace ℝ (Fin d))) (u : U) :
    P.robustOptSet C u ⊆ P.feasible u :=
  fun _ hx ↦ hx.1

/-- Pointwise bound by the robust objective when the parameter image is bounded above. -/
lemma ForwardProblem.obj_le_robustObj_of_bddAbove {C : Set (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin d)} {x : X}
    (hC : BddAbove ((fun θ ↦ P.obj θ x) '' C)) (hθ : θ ∈ C) :
    P.obj θ x ≤ P.robustObj C x := by
  rw [ForwardProblem.robustObj_def]
  exact le_csSup hC ⟨θ, hθ, rfl⟩

/-- Every parameter $\theta$ in a compact uncertainty set $C$ satisfies
$f(\theta, x) \le \sup_{\theta' \in C} f(\theta', x)$. -/
lemma ForwardProblem.obj_le_robustObj {C : Set (EuclideanSpace ℝ (Fin d))}
    {θ : EuclideanSpace ℝ (Fin d)} {x : X}
    (hC : IsCompact C) (hθ : θ ∈ C) :
    P.obj θ x ≤ P.robustObj C x :=
  P.obj_le_robustObj_of_bddAbove (hC.image (P.continuous_obj_param x)).bddAbove hθ

/-- Upper bound on the robust objective from a uniform bound over a nonempty uncertainty set. -/
lemma ForwardProblem.robustObj_le {C : Set (EuclideanSpace ℝ (Fin d))} {x : X} {M : ℝ}
    (hne : C.Nonempty) (hM : ∀ θ ∈ C, P.obj θ x ≤ M) :
    P.robustObj C x ≤ M := by
  rw [ForwardProblem.robustObj_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact hM θ hθ

/-- On a nonempty compact uncertainty set $C$, the worst-case objective is attained by some
$\theta \in C$. -/
theorem ForwardProblem.exists_mem_eq_robustObj {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsCompact C) (hne : C.Nonempty) (x : X) :
    ∃ θ ∈ C, P.obj θ x = P.robustObj C x := by
  obtain ⟨θ, hθ, hmax⟩ := hC.exists_isMaxOn hne (P.continuous_obj_param x).continuousOn
  refine ⟨θ, hθ, le_antisymm (P.obj_le_robustObj hC hθ) ?_⟩
  exact P.robustObj_le hne fun θ' hθ' ↦ hmax hθ'

end RobustForward

/-! ### Calibration Problem and Conformity Scores -/

section Calibration

variable {d : ℕ} {X U : Type*} (P : ForwardProblem d X U)

/-- Feasibility of half-angle $\alpha \in [0, \pi]$ for the calibration problem
$\mathbf{CP}(\bar{\theta}, \mathcal{D}_{\mathrm{val}}, \gamma)$: there exist inverse-feasible
unit parameters $\theta_k \in \Theta^{\mathrm{OPT}}(\hat{x}_k, u_k)$ such that at least
$\gamma (|\kappa| + 1)$ of them lie in $\mathcal{C}(\bar{\theta}, \alpha)$. -/
def ForwardProblem.CalibFeasible {κ : Type*} [Fintype κ]
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (γ : ℝ) (α : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ Real.pi ∧
    ∃ θ : κ → EuclideanSpace ℝ (Fin d),
      (∀ k, θ k ∈ P.invFeasSet (xHat k) (u k)) ∧
      γ * ((Fintype.card κ : ℝ) + 1) ≤
        (({k : κ | θ k ∈ sphericalCap θBar α} : Set κ).ncard : ℝ)

lemma ForwardProblem.calibFeasible_def {κ : Type*} [Fintype κ]
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (γ : ℝ) (α : ℝ) :
    P.CalibFeasible θBar xHat u γ α =
      (0 ≤ α ∧ α ≤ Real.pi ∧
        ∃ θ : κ → EuclideanSpace ℝ (Fin d),
          (∀ k, θ k ∈ P.invFeasSet (xHat k) (u k)) ∧
          γ * ((Fintype.card κ : ℝ) + 1) ≤
            (({k : κ | θ k ∈ sphericalCap θBar α} : Set κ).ncard : ℝ)) := rfl

@[simp, grind =]
lemma ForwardProblem.calibFeasible_iff {κ : Type*} [Fintype κ]
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (γ : ℝ) (α : ℝ) :
    P.CalibFeasible θBar xHat u γ α ↔
      0 ≤ α ∧ α ≤ Real.pi ∧
        ∃ θ : κ → EuclideanSpace ℝ (Fin d),
          (∀ k, θ k ∈ P.invFeasSet (xHat k) (u k)) ∧
          γ * ((Fintype.card κ : ℝ) + 1) ≤
            (({k : κ | θ k ∈ sphericalCap θBar α} : Set κ).ncard : ℝ) :=
  Iff.rfl

/-- Optimality of half-angle $\alpha$ for the calibration problem
$\mathbf{CP}(\bar{\theta}, \mathcal{D}_{\mathrm{val}}, \gamma)$. -/
def ForwardProblem.IsCalibOptimal {κ : Type*} [Fintype κ]
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (γ : ℝ) (α : ℝ) : Prop :=
  P.CalibFeasible θBar xHat u γ α ∧ ∀ α', P.CalibFeasible θBar xHat u γ α' → α ≤ α'

lemma ForwardProblem.isCalibOptimal_def {κ : Type*} [Fintype κ]
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (γ : ℝ) (α : ℝ) :
    P.IsCalibOptimal θBar xHat u γ α =
      (P.CalibFeasible θBar xHat u γ α ∧
        ∀ α', P.CalibFeasible θBar xHat u γ α' → α ≤ α') := rfl

@[simp, grind =]
lemma ForwardProblem.isCalibOptimal_iff {κ : Type*} [Fintype κ]
    (θBar : EuclideanSpace ℝ (Fin d)) (xHat : κ → X) (u : κ → U) (γ : ℝ) (α : ℝ) :
    P.IsCalibOptimal θBar xHat u γ α ↔
      P.CalibFeasible θBar xHat u γ α ∧
        ∀ α', P.CalibFeasible θBar xHat u γ α' → α ≤ α' :=
  Iff.rfl

/-- The unit-sphere conformity score
$\sup \{ \langle \theta, \bar{\theta} \rangle : \theta \in \Theta^{\mathrm{OPT}}(x, u) \}$. -/
def ForwardProblem.conformityScore (θBar : EuclideanSpace ℝ (Fin d)) (x : X) (u : U) : ℝ :=
  sSup ((fun θ ↦ inner ℝ θ θBar) '' P.invFeasSet x u)

lemma ForwardProblem.conformityScore_def (θBar : EuclideanSpace ℝ (Fin d)) (x : X) (u : U) :
    P.conformityScore θBar x u = sSup ((fun θ ↦ inner ℝ θ θBar) '' P.invFeasSet x u) := rfl

/-- The unit-ball relaxed conformity score
$\sup \{ \langle \theta, \bar{\theta} \rangle : x \in \mathcal{X}^{\mathrm{OPT}}(\theta, u),\,
\|\theta\|_2 \le 1 \}$. -/
def ForwardProblem.relaxedConformityScore (θBar : EuclideanSpace ℝ (Fin d)) (x : X) (u : U) : ℝ :=
  sSup ((fun θ ↦ inner ℝ θ θBar) '' {θ | x ∈ P.optSet θ u ∧ ‖θ‖ ≤ 1})

lemma ForwardProblem.relaxedConformityScore_def (θBar : EuclideanSpace ℝ (Fin d))
    (x : X) (u : U) :
    P.relaxedConformityScore θBar x u =
      sSup ((fun θ ↦ inner ℝ θ θBar) '' {θ | x ∈ P.optSet θ u ∧ ‖θ‖ ≤ 1}) := rfl

/-- Every parameter in $\Theta^{\mathrm{OPT}}(x, u)$ has inner product with $\bar{\theta}$ at most
the conformity score. -/
lemma ForwardProblem.inner_le_conformityScore {θBar θ : EuclideanSpace ℝ (Fin d)}
    {x : X} {u : U} (hθ : θ ∈ P.invFeasSet x u) :
    inner ℝ θ θBar ≤ P.conformityScore θBar x u := by
  rw [ForwardProblem.conformityScore_def]
  have hbdd : BddAbove ((fun θ ↦ inner ℝ θ θBar) '' P.invFeasSet x u) :=
    ((P.isCompact_invFeasSet x u).image (continuous_id.inner continuous_const)).bddAbove
  exact le_csSup hbdd ⟨θ, hθ, rfl⟩

/-- Upper bound on the conformity score from a uniform upper bound on
$\Theta^{\mathrm{OPT}}(x, u)$. -/
lemma ForwardProblem.conformityScore_le {θBar : EuclideanSpace ℝ (Fin d)} {x : X} {u : U} {M : ℝ}
    (hne : (P.invFeasSet x u).Nonempty) (hM : ∀ θ ∈ P.invFeasSet x u, inner ℝ θ θBar ≤ M) :
    P.conformityScore θBar x u ≤ M := by
  rw [ForwardProblem.conformityScore_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact hM θ hθ

/-- Whenever $\Theta^{\mathrm{OPT}}(x, u)$ is nonempty, the conformity score is attained by some
$\theta \in \Theta^{\mathrm{OPT}}(x, u)$. -/
theorem ForwardProblem.exists_mem_invFeasSet_eq_conformityScore
    {θBar : EuclideanSpace ℝ (Fin d)} {x : X} {u : U}
    (hne : (P.invFeasSet x u).Nonempty) :
    ∃ θ ∈ P.invFeasSet x u, inner ℝ θ θBar = P.conformityScore θBar x u := by
  obtain ⟨θ, hθ, hmax⟩ := (P.isCompact_invFeasSet x u).exists_isMaxOn hne
    (Continuous.inner (𝕜 := ℝ) continuous_id (continuous_const (y := θBar))).continuousOn
  refine ⟨θ, hθ, le_antisymm (P.inner_le_conformityScore hθ) ?_⟩
  exact P.conformityScore_le hne fun θ' hθ' ↦ hmax hθ'

/-- For a unit vector $\bar{\theta}$ and nonempty $\Theta^{\mathrm{OPT}}(x, u)$, the conformity
score lies in $[-1, 1]$. -/
theorem ForwardProblem.conformityScore_mem_Icc {θBar : EuclideanSpace ℝ (Fin d)} {x : X} {u : U}
    (hθBar : ‖θBar‖ = 1) (hne : (P.invFeasSet x u).Nonempty) :
    P.conformityScore θBar x u ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨θ, hθ, hEq⟩ := P.exists_mem_invFeasSet_eq_conformityScore (θBar := θBar) hne
  rw [← hEq]
  have hcs := abs_real_inner_le_norm θ θBar
  rw [hθ.2, hθBar, mul_one] at hcs
  exact abs_le.mp hcs

/-- For nonempty $\Theta^{\mathrm{OPT}}(x, u)$, the inverse feasible set intersects
$\mathcal{C}(\bar{\theta}, \alpha)$ if and only if $\cos \alpha$ is at most the conformity score. -/
theorem ForwardProblem.inter_sphericalCap_nonempty_iff_cos_le_conformityScore
    {θBar : EuclideanSpace ℝ (Fin d)} {x : X} {u : U} {α : ℝ}
    (hne : (P.invFeasSet x u).Nonempty) :
    (P.invFeasSet x u ∩ sphericalCap θBar α).Nonempty ↔
      Real.cos α ≤ P.conformityScore θBar x u := by
  constructor
  · rintro ⟨θ, hθ_inv, hθ_cap⟩
    exact hθ_cap.2.trans (P.inner_le_conformityScore hθ_inv)
  · intro hcos
    obtain ⟨θ, hθ, hEq⟩ := P.exists_mem_invFeasSet_eq_conformityScore (θBar := θBar) hne
    refine ⟨θ, hθ, hθ.2, ?_⟩
    rwa [hEq]

/-- When $\Theta^{\mathrm{OPT}}(x, u)$ is nonempty and the conformity score is nonnegative,
relaxing the unit-sphere constraint $\|\theta\|_2 = 1$ to the unit ball $\|\theta\|_2 \le 1$ does
not change the conformity score. -/
theorem ForwardProblem.relaxedConformityScore_eq_conformityScore_of_nonneg
    {θBar : EuclideanSpace ℝ (Fin d)} {x : X} {u : U}
    (hne : (P.invFeasSet x u).Nonempty) (hnonneg : 0 ≤ P.conformityScore θBar x u) :
    P.relaxedConformityScore θBar x u = P.conformityScore θBar x u := by
  set R : Set (EuclideanSpace ℝ (Fin d)) := {θ | x ∈ P.optSet θ u ∧ ‖θ‖ ≤ 1}
  have hsub : P.invFeasSet x u ⊆ R := fun θ hθ ↦ ⟨hθ.1, hθ.2.le⟩
  have hR_bdd : BddAbove ((fun θ ↦ inner ℝ θ θBar) '' R) := by
    refine ⟨‖θBar‖, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    calc
      inner ℝ θ θBar ≤ |inner ℝ θ θBar| := le_abs_self _
      _ ≤ ‖θ‖ * ‖θBar‖ := abs_real_inner_le_norm θ θBar
      _ ≤ 1 * ‖θBar‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg θBar)
      _ = ‖θBar‖ := one_mul _
  refine le_antisymm ?_ ?_
  · rw [ForwardProblem.relaxedConformityScore_def]
    refine csSup_le ((hne.mono hsub).image _) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    by_cases hθ0 : θ = 0
    · simp [hθ0, hnonneg]
    · have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ0
      have hinv_pos : 0 < ‖θ‖⁻¹ := inv_pos.mpr hnorm_pos
      set θ' : EuclideanSpace ℝ (Fin d) := ‖θ‖⁻¹ • θ
      have hθ'_norm : ‖θ'‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv_pos, inv_mul_cancel₀ hnorm_pos.ne']
      have hθ'_opt : x ∈ P.optSet θ' u := by
        rw [P.optSet_smul_pos hinv_pos]
        exact hθ.1
      have hθ'_mem : θ' ∈ P.invFeasSet x u := ⟨hθ'_opt, hθ'_norm⟩
      have hθ'_le : inner ℝ θ' θBar ≤ P.conformityScore θBar x u :=
        P.inner_le_conformityScore hθ'_mem
      have hinner_eq : inner ℝ θ θBar = ‖θ‖ * inner ℝ θ' θBar := by
        rw [inner_smul_left, RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne',
          one_mul]
      dsimp only
      rw [hinner_eq]
      by_cases hpos : 0 ≤ inner ℝ θ' θBar
      · calc
          ‖θ‖ * inner ℝ θ' θBar ≤ 1 * inner ℝ θ' θBar :=
            mul_le_mul_of_nonneg_right hθ.2 hpos
          _ = inner ℝ θ' θBar := one_mul _
          _ ≤ P.conformityScore θBar x u := hθ'_le
      · push Not at hpos
        have hmul_nonpos : ‖θ‖ * inner ℝ θ' θBar ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hnorm_pos.le hpos.le
        exact hmul_nonpos.trans hnonneg
  · rw [ForwardProblem.conformityScore_def, ForwardProblem.relaxedConformityScore_def]
    exact csSup_le_csSup hR_bdd (hne.image _) (Set.image_mono hsub)

end Calibration

end Papers.arxiv_2402_01489
