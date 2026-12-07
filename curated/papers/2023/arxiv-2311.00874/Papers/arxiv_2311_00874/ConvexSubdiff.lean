module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelia Nedich, Tatiana Tatarenko, "Huber
   Loss-Based Penalty Approach to Problems with Linear Constraints", arXiv:2311.00874 (v1),
   https://arxiv.org/abs/2311.00874. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.HoffmanBound
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Convex.MaxAffineEnvelope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen

/-!
# Linear Inequality Constraints, Euclidean Subdifferentials, Strong Convexity, and Averaging

Foundational convex-analytic and variational infrastructure on `EuclideanSpace ℝ (Fin n)` for
linearly constrained optimization via Huber-type penalties:

1. **Linear inequality constraints, optimal sets, and Euclidean metric projection**: halfspace
   constraint sets (`Optimization.halfspace`), polyhedral feasible sets
   (`Optimization.halfspaceInter`), minimum constraint normal norm, optimal sets and optimal values,
   Euclidean projection, distance identities, non-expansiveness, and convexity of
   `x ↦ Metric.infDist x Y`.
2. **Real-valued convex subdifferential calculus and constrained optimality**: Euclidean
   subdifferentials via `TauCeti.subdifferential`, continuity and nonemptiness on `ℝⁿ`, sum and
   gradient rules, constrained variational optimality, `-‖g*‖ dist(x, X) ≤ f x - f*`, and
   compact-ball subgradient norm suprema.
3. **Unified `μ ≥ 0` strong convexity, coercive/bounded sublevels, and Weierstrass attainment**:
   subgradient quadratic lower-bound equivalence, subgradient monotonicity, bounded sublevels,
   compact nonemptiness of optimal sets, quadratic growth, and unique attainment for `μ > 0`.
4. **Standing problem/algorithm assumptions and `1`-indexed weighted iterate averages**: convex
   bounded-sublevel objectives, linear subgradient growth, penalty-step schedules, and `ν`- and
   `s⁻¹`-weighted ergodic averages with Jensen and prefix-tail inequalities.

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to `final_revised2.tex` (`arXiv:2311.00874v1`):
- Problem formulation, constraint halfspaces `X_i`, feasible set `X`, projection `Π_Y`, and
  `α_min`: Section 2 (`\label{eq:problem}`, lines 263–272 and 390–395).
- Bounded lower-level sets, compact optimal sets, subdifferential calculus, unified `μ ≥ 0`
  strong convexity (`\label{eq-strconvex}`, `\label{eq-subgrad-strong}`), and compact-ball
  subgradient bound (`\label{eq:sgdbound}`): Section 3 (lines 407–414 and 502–547).
- Constrained optimality subgradient lower bound (`\label{eq:lowerbound}`): lines 789–798,
  1430–1437.
- Standing assumptions (`\label{asum:fconvex}`, `\label{assum-infty}`,
  `\label{assum-parameters}`): Section 4 (lines 716–726 and 934–938).
- Weighted and inverse-stepsize weighted iterate averages (Sections 4.3.1–4.3.2, lines
  1232–1251 and 1461–1490).
-/

public section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2311_00874

/-! ### Constraint sets, optimal sets, Euclidean projection, and minimum constraint norm -/

/-- Individual halfspace constraint set `Optimization.halfspace (a i) (b i) =
{x | ⟪a i, x⟫_ℝ - b i ≤ 0}` in `ℝⁿ`. -/
noncomputable def constraintSet {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (i : Fin m) : Set (EuclideanSpace ℝ (Fin n)) :=
  Optimization.halfspace (a i) (b i)
/-- Definitional unfolding of `constraintSet` in terms of `Optimization.halfspace`. -/
theorem constraintSet_eq_halfspace {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (i : Fin m) : constraintSet a b i = Optimization.halfspace (a i) (b i) := by
  rfl
/-- Explicit halfspace set description of `constraintSet`. -/
theorem constraintSet_def {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (i : Fin m) : constraintSet a b i = {x | ⟪a i, x⟫_ℝ - b i ≤ 0} := by
  rw [constraintSet_eq_halfspace, Optimization.halfspace_def]
/-- Membership characterization for `constraintSet`. -/
@[simp] theorem mem_constraintSet_iff {n m : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {b : Fin m → ℝ} {i : Fin m} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constraintSet a b i ↔ ⟪a i, x⟫_ℝ - b i ≤ 0 :=
  Optimization.mem_halfspace_iff
/-- Every halfspace `constraintSet a b i` is closed. -/
theorem isClosed_constraintSet {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (i : Fin m) : IsClosed (constraintSet a b i) :=
  Optimization.isClosed_halfspace (a i) (b i)
/-- Every halfspace `constraintSet a b i` is convex. -/
theorem convex_constraintSet {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (i : Fin m) : Convex ℝ (constraintSet a b i) :=
  Optimization.convex_halfspace (a i) (b i)

/-- Polyhedral feasible set `Optimization.halfspaceInter a b = ⋂ i, constraintSet a b i` for
linear inequality constraints. -/
noncomputable def feasibleSet {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Optimization.halfspaceInter a b
/-- Definitional unfolding of `feasibleSet` in terms of `Optimization.halfspaceInter`. -/
theorem feasibleSet_eq_halfspaceInter {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) : feasibleSet a b = Optimization.halfspaceInter a b := by
  rfl
/-- Intersection-of-halfspaces representation of `feasibleSet`. -/
theorem feasibleSet_def {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    feasibleSet a b = ⋂ i, constraintSet a b i := by
  rw [feasibleSet_eq_halfspaceInter, Optimization.halfspaceInter_def]; rfl
/-- Pointwise characterization of feasibility across all linear constraints. -/
@[simp] theorem mem_feasibleSet_iff {n m : ℕ} {a : Fin m → EuclideanSpace ℝ (Fin n)}
    {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleSet a b ↔ ∀ i, ⟪a i, x⟫_ℝ - b i ≤ 0 :=
  Optimization.mem_halfspaceInter_iff
/-- The feasible set is contained in each individual halfspace constraint set. -/
theorem subset_constraintSet {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (i : Fin m) : feasibleSet a b ⊆ constraintSet a b i := by
  rw [feasibleSet_def]; exact Set.iInter_subset _ i
/-- The polyhedral feasible set is closed. -/
theorem isClosed_feasibleSet {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    IsClosed (feasibleSet a b) :=
  Optimization.isClosed_halfspaceInter a b
/-- The polyhedral feasible set is convex. -/
theorem convex_feasibleSet {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    Convex ℝ (feasibleSet a b) :=
  Optimization.convex_halfspaceInter a b

/-- Minimum Euclidean norm `min_{i ∈ [m]} ‖a i‖` among a nonempty family of constraint normals. -/
noncomputable def minConstraintNorm {n m : ℕ} [NeZero m]
    (a : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖a i‖)
/-- Definitional unfolding of `minConstraintNorm`. -/
theorem minConstraintNorm_def {n m : ℕ} [NeZero m] (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    minConstraintNorm a = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ‖a i‖) := by rfl
/-- `minConstraintNorm a` bounds every individual normal norm `‖a i‖` from below. -/
theorem minConstraintNorm_le {n m : ℕ} [NeZero m] (a : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin m) : minConstraintNorm a ≤ ‖a i‖ := Finset.inf'_le _ (Finset.mem_univ i)
/-- `minConstraintNorm a` is strictly positive whenever all constraint normals are nonzero. -/
theorem minConstraintNorm_pos {n m : ℕ} [NeZero m] {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, a i ≠ 0) : 0 < minConstraintNorm a :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ norm_pos_iff.mpr (ha i)
/-- `minConstraintNorm a` is always nonnegative. -/
theorem minConstraintNorm_nonneg {n m : ℕ} [NeZero m] (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ minConstraintNorm a := (Finset.le_inf'_iff _ _).mpr fun j _ ↦ norm_nonneg (a j)

/-- Set of global minimizers of `f` over a constraint set `S ⊆ ℝⁿ`. -/
def optimalSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ S | ∀ y ∈ S, f x ≤ f y}
/-- Definitional unfolding of `optimalSet`. -/
theorem optimalSet_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    optimalSet f S = {x ∈ S | ∀ y ∈ S, f x ≤ f y} := by rfl
/-- Membership characterization for `optimalSet`. -/
@[simp] theorem mem_optimalSet_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ optimalSet f S ↔ x ∈ S ∧ ∀ y ∈ S, f x ≤ f y := by rfl
/-- Every element of `optimalSet f S` belongs to `S`. -/
theorem optimalSet_subset {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} : optimalSet f S ⊆ S := fun _ hx ↦ hx.1
/-- When `f` is convex on a convex set `S`, the solution set `optimalSet f S` is convex. -/
theorem convex_optimalSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hf : ConvexOn ℝ S f) : Convex ℝ (optimalSet f S) := by
  intro x hx y hy a b ha hb hab
  rw [mem_optimalSet_iff] at hx hy ⊢
  refine ⟨hf.1 hx.1 hy.1 ha hb hab, fun z hz ↦ ?_⟩
  calc f (a • x + b • y) ≤ a * f x + b * f y := hf.2 hx.1 hy.1 ha hb hab
    _ ≤ a * f z + b * f z := by gcongr; exacts [hx.2 z hz, hy.2 z hz]
    _ = f z := by rw [← add_mul, hab, one_mul]

/-- Optimal objective value `inf_{x ∈ S} f(x)` over `S ⊆ ℝⁿ`. -/
noncomputable def optimalValue {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ := sInf (f '' S)
/-- Definitional unfolding of `optimalValue`. -/
theorem optimalValue_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) : optimalValue f S = sInf (f '' S) := by rfl
/-- At any optimal point `xStar ∈ optimalSet f S`, `optimalValue f S` equals `f xStar`. -/
theorem optimalValue_eq_of_mem_optimalSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ optimalSet f S) : optimalValue f S = f xStar :=
  IsLeast.csInf_eq ⟨⟨xStar, hx.1, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hx.2 y hy⟩
/-- Whenever `optimalSet f S` is nonempty, `optimalValue f S` bounds `f y` from below on `S`. -/
theorem optimalValue_le_of_mem {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ optimalSet f S) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ S) :
    optimalValue f S ≤ f y := by rw [optimalValue_eq_of_mem_optimalSet hx]; exact hx.2 y hy

/-- Euclidean metric projection of `x ∈ ℝⁿ` onto a set `Y ⊆ ℝⁿ`. -/
noncomputable def euclideanProj {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := Optimization.metricProj Y x
/-- Definitional unfolding of `euclideanProj`. -/
theorem euclideanProj_def {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : euclideanProj Y x = Optimization.metricProj Y x := by rfl
/-- The Euclidean projection onto a nonempty closed convex set `Y` lies in `Y`. -/
theorem euclideanProj_mem {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))} (hne : Y.Nonempty)
    (hcl : IsClosed Y) (hconv : Convex ℝ Y) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanProj Y x ∈ Y := Optimization.metricProj_mem hne hcl hconv x
/-- Any point already in `Y` is fixed by `euclideanProj Y`. -/
@[simp] theorem euclideanProj_eq_self {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Y) : euclideanProj Y x = x :=
  Optimization.metricProj_eq_self hx
/-- Idempotence of `euclideanProj Y`. -/
@[simp] theorem euclideanProj_idem {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : euclideanProj Y (euclideanProj Y x) = euclideanProj Y x :=
  Optimization.metricProj_idem Y x
/-- Obtuse-angle variational inequality for `euclideanProj Y` on a nonempty closed convex set. -/
theorem inner_euclideanProj_le_zero {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y) (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Y) :
    ⟪x - euclideanProj Y x, y - euclideanProj Y x⟫_ℝ ≤ 0 :=
  Optimization.inner_sub_metricProj_le_zero hne hcl hconv x hy
/-- Distance to a nonempty closed convex set `Y` is attained by `‖x - euclideanProj Y x‖`. -/
theorem norm_sub_euclideanProj_eq_infDist {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - euclideanProj Y x‖ = Metric.infDist x Y := by
  set p := euclideanProj Y x
  have hp : p ∈ Y := euclideanProj_mem hne hcl hconv x
  refine le_antisymm ((Metric.le_infDist hne).mpr fun y hy ↦ ?_) ?_
  · rw [dist_eq_norm]
    have hvi : ⟪x - p, y - p⟫_ℝ ≤ 0 := inner_euclideanProj_le_zero hne hcl hconv x hy
    have hsplit : x - y = (x - p) + (p - y) := by abel
    have hpy : ⟪x - p, p - y⟫_ℝ = -⟪x - p, y - p⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real]; linarith [sq_nonneg ‖p - y‖]
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg (x - y))).2
  · simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hp
/-- Symmetric norm form `‖euclideanProj Y x - x‖ = Metric.infDist x Y`. -/
theorem norm_euclideanProj_sub_eq_infDist {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y) (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclideanProj Y x - x‖ = Metric.infDist x Y := by
  rw [norm_sub_rev, norm_sub_euclideanProj_eq_infDist hne hcl hconv x]
/-- Global `1`-Lipschitz non-expansiveness of `euclideanProj Y`. -/
theorem lipschitzWith_one_euclideanProj {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n))) :
    LipschitzWith 1 (euclideanProj Y) := Optimization.lipschitzWith_one_metricProj Y
/-- Norm non-expansiveness `‖euclideanProj Y x - euclideanProj Y y‖ ≤ ‖x - y‖`. -/
theorem norm_euclideanProj_sub_le {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n)))
    (x y : EuclideanSpace ℝ (Fin n)) : ‖euclideanProj Y x - euclideanProj Y y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_euclideanProj Y).dist_le_mul x y
/-- Global continuity of `euclideanProj Y`. -/
theorem continuous_euclideanProj {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n))) :
    Continuous (euclideanProj Y) := Optimization.continuous_metricProj Y

/-- The Euclidean distance function `x ↦ Metric.infDist x Y` to any convex set `Y` is convex on
`ℝⁿ`. -/
theorem convexOn_infDist {n : ℕ} {Y : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ Y) :
    ConvexOn ℝ Set.univ (fun x ↦ Metric.infDist x Y) := by
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simpa [Metric.infDist_empty] using convexOn_const (0 : ℝ) convex_univ
  · refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    obtain ⟨y₁, hy₁, h₁⟩ :=
      (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right (Metric.infDist x₁ Y) hε)
    obtain ⟨y₂, hy₂, h₂⟩ :=
      (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right (Metric.infDist x₂ Y) hε)
    have hcomb : (a • x₁ + b • x₂) - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) := by
      rw [smul_sub, smul_sub]; abel
    calc Metric.infDist (a • x₁ + b • x₂) Y
      _ ≤ dist (a • x₁ + b • x₂) (a • y₁ + b • y₂) :=
        Metric.infDist_le_dist_of_mem (hconv hy₁ hy₂ ha hb hab)
      _ ≤ ‖a • (x₁ - y₁)‖ + ‖b • (x₂ - y₂)‖ := by rw [dist_eq_norm, hcomb]; exact norm_add_le _ _
      _ = a * dist x₁ y₁ + b * dist x₂ y₂ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          dist_eq_norm, dist_eq_norm]
      _ ≤ a * (Metric.infDist x₁ Y + ε) + b * (Metric.infDist x₂ Y + ε) := by gcongr
      _ = a * Metric.infDist x₁ Y + b * Metric.infDist x₂ Y + ε := by
        linear_combination ε * hab

/-! ### Subdifferential, continuity, constrained optimality, and compact-ball bound -/

/-- Convex subdifferential `∂f(x)` of a real-valued function `f : ℝⁿ → ℝ`. -/
noncomputable def subdiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (f z : EReal)) x
/-- Definitional unfolding of `subdiff`. -/
theorem subdiff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    subdiff f x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (f z : EReal)) x := by
  rfl
/-- Subgradient inequality characterization of `g ∈ subdiff f x`. -/
@[simp] theorem mem_subdiff_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g : EuclideanSpace ℝ (Fin n)} :
    g ∈ subdiff f x ↔ ∀ y, f x + ⟪g, y - x⟫_ℝ ≤ f y := by
  rw [subdiff_def, TauCeti.mem_subdifferential_coe_iff]
  exact forall_congr' fun y ↦ by rw [innerₗ_apply_apply, real_inner_comm]
/-- Any real-valued function convex on all of `ℝⁿ` is globally continuous. -/
theorem continuous_of_convexOn_univ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Continuous f :=
  continuousOn_univ.mp (hf.continuousOn isOpen_univ)
/-- The subdifferential of a convex function `f : ℝⁿ → ℝ` is nonempty at every point `x ∈ ℝⁿ`. -/
theorem subdiff_nonempty {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : EuclideanSpace ℝ (Fin n)) : (subdiff f x).Nonempty :=
  TauCeti.nonempty_subdifferential_innerₗ_coe hf (continuous_of_convexOn_univ hf).continuousAt
/-- Sum rule for subgradients: `g₁ + g₂ ∈ subdiff (f₁ + f₂) x`. -/
theorem add_mem_subdiff {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x g₁ g₂ : EuclideanSpace ℝ (Fin n)} (h₁ : g₁ ∈ subdiff f₁ x) (h₂ : g₂ ∈ subdiff f₂ x) :
    g₁ + g₂ ∈ subdiff (fun z ↦ f₁ z + f₂ z) x := by
  rw [mem_subdiff_iff] at h₁ h₂ ⊢; intro y; rw [inner_add_left]; linarith [h₁ y, h₂ y]

/-- For a convex function `f : ℝⁿ → ℝ`, any gradient `g` at `x` belongs to `subdiff f x`. -/
theorem hasGradientAt_mem_subdiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {x g : EuclideanSpace ℝ (Fin n)}
    (hg : HasGradientAt f g x) : g ∈ subdiff f x := by
  rw [mem_subdiff_iff]
  intro y
  by_cases hyx : y = x
  · simp [hyx]
  · have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.tendsto_nhds_nhds.mp (hasGradientAt_iff_tendsto.mp hg) (ε / ‖y - x‖)
        (div_pos hε hnorm)
    let t : ℝ := min (1 / 2) (δ / (2 * ‖y - x‖))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ (by positivity))
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let x' := x + t • (y - x)
    have hdiff : x' - x = t • (y - x) := by simp [x']
    have hx'_norm : ‖x' - x‖ = t * ‖y - x‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hx'_lt : dist x' x < δ := by
      rw [dist_eq_norm, hx'_norm]
      have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (δ / (2 * ‖y - x‖))) hnorm.le
      have heq : δ / (2 * ‖y - x‖) * ‖y - x‖ = δ / 2 := by field_simp [hnorm.ne']
      linarith
    have hnear := hball hx'_lt
    rw [Real.dist_eq, sub_zero, hx'_norm, Real.norm_eq_abs, hdiff, inner_smul_right,
      abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ht_pos hnorm)), abs_abs] at hnear
    have herr : |f x' - f x - t * ⟪g, y - x⟫_ℝ| ≤ t * ε := by
      have hmul := mul_le_mul_of_nonneg_left hnear.le (mul_pos ht_pos hnorm).le
      have h1 : t * ‖y - x‖ * ((t * ‖y - x‖)⁻¹ * |f x' - f x - t * ⟪g, y - x⟫_ℝ|) =
          |f x' - f x - t * ⟪g, y - x⟫_ℝ| := by field_simp [ht_pos.ne', hnorm.ne']
      have h2 : t * ‖y - x‖ * (ε / ‖y - x‖) = t * ε := by field_simp [hnorm.ne']
      linarith
    have hpt : x' = (1 - t) • x + t • y := by simp only [x', sub_smul, one_smul, smul_sub]; abel
    have hconv := hf.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht_lt_one.le) ht_pos.le
      (sub_add_cancel 1 t)
    rw [← hpt] at hconv; simp only [smul_eq_mul] at hconv
    have ht_ineq : t * (f x + ⟪g, y - x⟫_ℝ) ≤ t * (f y + ε) := by linarith [(abs_le.mp herr).1]
    exact le_of_mul_le_mul_left ht_ineq ht_pos

/-- First-order constrained optimality condition: if `xStar` minimizes a convex function `f` over
a convex set `X`, there exists `gStar ∈ subdiff f xStar` satisfying `0 ≤ ⟪gStar, z - xStar⟫_ℝ` for
all `z ∈ X`. -/
theorem exists_mem_subdiff_optimal {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X)
    {xStar : EuclideanSpace ℝ (Fin n)} (hopt : xStar ∈ optimalSet f X) :
    ∃ gStar ∈ subdiff f xStar, ∀ z ∈ X, 0 ≤ ⟪gStar, z - xStar⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin n)
  let fE : E → EReal := fun z ↦ (f z : EReal)
  have hmemX : ∀ {p : E × ℝ}, Optimization.erealIndicator X p.1 ≤ p.2 → p.1 ∈ X := by
    intro p hp; by_contra hnot
    rw [Optimization.erealIndicator_of_notMem hnot, top_le_iff] at hp
    exact EReal.coe_ne_top p.2 hp
  have hι_epi : Convex ℝ {p : E × ℝ | Optimization.erealIndicator X p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    have hpX := hmemX hp; have hqX := hmemX hq
    have hp0 : 0 ≤ p.2 := by simpa [Optimization.erealIndicator_of_mem hpX] using hp
    have hq0 : 0 ≤ q.2 := by simpa [Optimization.erealIndicator_of_mem hqX] using hq
    change Optimization.erealIndicator X (a • p.1 + b • q.1) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    rw [Optimization.erealIndicator_of_mem (hX hpX hqX ha hb hab)]
    exact EReal.coe_nonneg.mpr (by positivity)
  have hf_epi : Convex ℝ {q : E × ℝ | fE q.1 ≤ q.2} := fun p hp q hq a b ha hb hab ↦
    EReal.coe_le_coe_iff.mpr ((hf.2 trivial trivial ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hp) ha)
        (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hq) hb)))
  have hqual : ∃ x₀ : E, Optimization.erealIndicator X x₀ ≠ ⊤ ∧ fE x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, fE w ≤ M := by
    refine ⟨xStar, ?_, EReal.coe_ne_top _, f xStar + 1, ?_⟩
    · rw [Optimization.erealIndicator_of_mem hopt.1]; exact EReal.coe_ne_top 0
    · filter_upwards [((continuous_of_convexOn_univ hf).continuousAt (x := xStar)).eventually
        (gt_mem_nhds (lt_add_one (f xStar)))] with w hw
      exact EReal.coe_le_coe_iff.mpr hw.le
  have hzero : (0 : E) ∈
      TauCeti.subdifferential (innerₗ E) (Optimization.erealIndicator X + fE) xStar := by
    rw [TauCeti.mem_subdifferential_iff]
    have hx0 : (Optimization.erealIndicator X + fE) xStar = (f xStar : EReal) := by
      simp [Pi.add_apply, fE, Optimization.erealIndicator_of_mem hopt.1]
    refine ⟨hx0 ▸ EReal.coe_ne_bot _, hx0 ▸ EReal.coe_ne_top _, fun y ↦ ?_⟩
    rw [hx0, map_zero, EReal.coe_zero, add_zero, Pi.add_apply]
    by_cases hy : y ∈ X
    · simp [fE, Optimization.erealIndicator_of_mem hy, hopt.2 y hy]
    · simp [fE, Optimization.erealIndicator_of_notMem hy]
  rw [TauCeti.subdifferential_innerₗ_add_eq hι_epi hf_epi
      (Optimization.erealIndicator_ne_bot X) (fun _ ↦ EReal.coe_ne_bot _) hqual xStar] at hzero
  rcases Set.mem_add.mp hzero with ⟨v, hv, gStar, hgStar, hvadd⟩
  rw [← Optimization.erealSubdifferential_def,
    Optimization.erealSubdifferential_erealIndicator_eq_normalCone,
    Optimization.mem_normalCone_iff] at hv
  refine ⟨gStar, hgStar, fun z hz ↦ ?_⟩
  have hle := hv.2 z hz
  rw [eq_neg_of_add_eq_zero_left hvadd, inner_neg_left] at hle; linarith

/-- Constrained subgradient lower bound `-‖gStar‖ * Metric.infDist x X ≤ f x - optimalValue f X`
for an optimality subgradient `gStar ∈ subdiff f xStar`. -/
theorem sub_optimalValue_ge_neg_norm_mul_infDist {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hne : X.Nonempty) (hcl : IsClosed X)
    (hconv : Convex ℝ X) {xStar gStar : EuclideanSpace ℝ (Fin n)} (hopt : xStar ∈ optimalSet f X)
    (hg : gStar ∈ subdiff f xStar) (hvi : ∀ z ∈ X, 0 ≤ ⟪gStar, z - xStar⟫_ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    -‖gStar‖ * Metric.infDist x X ≤ f x - optimalValue f X := by
  let px := euclideanProj X x
  have hvi_px : 0 ≤ ⟪gStar, px - xStar⟫_ℝ := hvi px (euclideanProj_mem hne hcl hconv x)
  have hsub : f xStar + ⟪gStar, x - xStar⟫_ℝ ≤ f x := mem_subdiff_iff.mp hg x
  have hsplit : ⟪gStar, x - xStar⟫_ℝ = ⟪gStar, x - px⟫_ℝ + ⟪gStar, px - xStar⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  have hcs : -(‖gStar‖ * ‖x - px‖) ≤ ⟪gStar, x - px⟫_ℝ :=
    neg_le_of_abs_le (abs_real_inner_le_norm gStar (x - px))
  rw [optimalValue_eq_of_mem_optimalSet hopt, ← norm_sub_euclideanProj_eq_infDist hne hcl hconv x]
  linarith

/-- Existential constrained subgradient lower bound at any `xStar ∈ optimalSet f X`. -/
theorem exists_mem_subdiff_sub_optimalValue_ge {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {X : Set (EuclideanSpace ℝ (Fin n))} (hne : X.Nonempty)
    (hcl : IsClosed X) (hconv : Convex ℝ X) {xStar : EuclideanSpace ℝ (Fin n)}
    (hopt : xStar ∈ optimalSet f X) :
    ∃ gStar ∈ subdiff f xStar, (∀ z ∈ X, 0 ≤ ⟪gStar, z - xStar⟫_ℝ) ∧
      ∀ x, -‖gStar‖ * Metric.infDist x X ≤ f x - optimalValue f X := by
  obtain ⟨gStar, hg, hvi⟩ := exists_mem_subdiff_optimal hf hconv hopt
  exact ⟨gStar, hg, hvi, sub_optimalValue_ge_neg_norm_mul_infDist hne hcl hconv hopt hg hvi⟩

/-- Supremum of subgradient norms `‖g‖` over all `x ∈ ℝⁿ` with `‖x‖ ≤ R` and `g ∈ subdiff f x`. -/
noncomputable def subgradNormSup {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R ∧ ∃ g ∈ subdiff f x, r = ‖g‖}
/-- Definitional unfolding of `subgradNormSup`. -/
theorem subgradNormSup_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) :
    subgradNormSup f R =
      sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R ∧ ∃ g ∈ subdiff f x, r = ‖g‖} := by
  rfl
/-- On any closed ball `{x | ‖x‖ ≤ R}` in `ℝⁿ`, the set of subgradient norms of a globally convex
function `f` is bounded above. -/
theorem bddAbove_subgradNorm_set {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (R : ℝ) :
    BddAbove {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R ∧ ∃ g ∈ subdiff f x, r = ‖g‖} := by
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0 + 1)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    (max R 0 + 1)).exists_bound_of_continuousOn (continuous_of_convexOn_univ hf).continuousOn
  refine ⟨max (2 * C) 0, ?_⟩
  rintro r ⟨x, hxR, g, hg, rfl⟩
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    let y : EuclideanSpace ℝ (Fin n) := x + ‖g‖⁻¹ • g
    have hxB : x ∈ B := by rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0]
    have hyB : y ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hunit : ‖‖g‖⁻¹ • g‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgnorm.le), inv_mul_cancel₀ hgnorm.ne']
      linarith [norm_add_le x (‖g‖⁻¹ • g), le_max_left R 0]
    have hfx : |f x| ≤ C := by simpa [Real.norm_eq_abs] using hC x hxB
    have hfy : |f y| ≤ C := by simpa [Real.norm_eq_abs] using hC y hyB
    have hsub := mem_subdiff_iff.mp hg y
    have hyx : y - x = ‖g‖⁻¹ • g := by simp [y]
    have hinner : ⟪g, y - x⟫_ℝ = ‖g‖ := by
      rw [hyx, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hgnorm.ne']
    linarith [abs_le.mp hfx, abs_le.mp hfy, le_max_left (2 * C) 0]
/-- Pointwise bound `‖g‖ ≤ subgradNormSup f R` for every `g ∈ subdiff f x` with `‖x‖ ≤ R`. -/
theorem norm_le_subgradNormSup {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {R : ℝ} {x g : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ R)
    (hg : g ∈ subdiff f x) : ‖g‖ ≤ subgradNormSup f R :=
  le_csSup (bddAbove_subgradNorm_set hf R) ⟨x, hx, g, hg, rfl⟩
/-- Nonnegativity of `subgradNormSup f R` for `0 ≤ R`. -/
theorem subgradNormSup_nonneg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ subgradNormSup f R := by
  obtain ⟨g, hg⟩ := subdiff_nonempty hf 0
  exact (norm_nonneg g).trans (norm_le_subgradNormSup hf (by simpa using hR) hg)

/-! ### Unified `μ ≥ 0` strong convexity, bounded sublevels, and Weierstrass attainment -/

/-- Any `μ`-strongly convex function on `ℝⁿ` with `0 ≤ μ` is convex on `ℝⁿ`. -/
theorem strongConvexOn_convexOn_univ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ) : ConvexOn ℝ Set.univ f :=
  strongConvexOn_zero.mp (hf.mono hμ)

/-- Subgradient quadratic lower bound for `μ`-strongly convex functions (`0 ≤ μ`). -/
theorem strongConvexOn_subgrad_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    {u v g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ subdiff f v) :
    f v + ⟪g, u - v⟫_ℝ + (μ / 2) * ‖u - v‖ ^ 2 ≤ f u := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set q : ℝ := (μ / 2) * ‖u - v‖ ^ 2
  have hq_nonneg : 0 ≤ q := by positivity
  have hdenom_pos : 0 < q + 1 := by linarith
  let t : ℝ := min (1 / 2) (ε / (q + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hdenom_pos)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_err : t * q ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (ε / (q + 1))) hq_nonneg
    have hfrac : ε / (q + 1) * q ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]; linarith
    exact hmul.trans hfrac
  have hsc := hf.2 (Set.mem_univ v) (Set.mem_univ u) (sub_nonneg.mpr ht_lt_one.le) ht_pos.le
    (sub_add_cancel 1 t)
  have hpt : (1 - t) • v + t • u = v + t • (u - v) := by rw [sub_smul, one_smul, smul_sub]; abel
  have hsub := mem_subdiff_iff.mp hg ((1 - t) • v + t • u)
  rw [hpt, add_sub_cancel_left, inner_smul_right] at hsub
  rw [hpt, norm_sub_rev v u] at hsc; simp only [smul_eq_mul] at hsc
  have hid₁ : (1 - t) * t * (μ / 2 * ‖u - v‖ ^ 2) = t * q - t * (t * q) := by dsimp [q]; ring
  have hid₂ : (1 - t) * f v = f v - t * f v := by ring
  have ht_step : t * (f v + ⟪g, u - v⟫_ℝ + q) ≤ t * (f u + t * q) := by linarith
  linarith [le_of_mul_le_mul_left ht_step ht_pos]

/-- Equivalence between `StrongConvexOn Set.univ μ f` and the subgradient quadratic lower bound
for convex functions `f : ℝⁿ → ℝ` with `0 ≤ μ`. -/
theorem strongConvexOn_univ_iff_subgrad {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hconv : ConvexOn ℝ Set.univ f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ u v g, g ∈ subdiff f v → f v + ⟪g, u - v⟫_ℝ + (μ / 2) * ‖u - v‖ ^ 2 ≤ f u := by
  refine ⟨fun hf u v g hg ↦ strongConvexOn_subgrad_le hf hμ hg, fun hsub ↦ ?_⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y
  obtain ⟨g, hg⟩ := subdiff_nonempty hconv z
  have hx := hsub x z g hg; have hy := hsub y z g hg
  have hxz : x - z = b • (x - y) := by
    have ha_eq : 1 - a = b := by linarith
    calc x - (a • x + b • y) = (1 - a) • x - b • y := by rw [sub_smul, one_smul]; abel
      _ = b • (x - y) := by rw [ha_eq, smul_sub]
  have hyz : y - z = -(a • (x - y)) := by
    have hb_eq : 1 - b = a := by linarith
    calc y - (a • x + b • y) = (1 - b) • y - a • x := by rw [sub_smul, one_smul]; abel
      _ = -(a • (x - y)) := by rw [hb_eq, smul_sub, neg_sub]
  rw [hxz, norm_smul, Real.norm_of_nonneg hb, mul_pow] at hx
  rw [hyz, norm_neg, norm_smul, Real.norm_of_nonneg ha, mul_pow] at hy
  have hcomb_inner : a * ⟪g, b • (x - y)⟫_ℝ + b * ⟪g, -(a • (x - y))⟫_ℝ = 0 := by
    rw [inner_neg_right, inner_smul_right, inner_smul_right]; ring
  simp only [smul_eq_mul]
  have hax := mul_le_mul_of_nonneg_left hx ha
  have hby := mul_le_mul_of_nonneg_left hy hb
  have hsum : (a + b) * f z + (a * ⟪g, b • (x - y)⟫_ℝ + b * ⟪g, -(a • (x - y))⟫_ℝ) +
      a * b * (a + b) * (μ / 2 * ‖x - y‖ ^ 2) ≤ a * f x + b * f y := by linarith
  rw [hab, one_mul, mul_one, hcomb_inner, add_zero] at hsum; dsimp [z] at hsum; linarith

/-- Strong monotonicity of the subdifferential `μ * ‖x - y‖ ^ 2 ≤ ⟪gx - gy, x - y⟫_ℝ`
(`0 ≤ μ`). -/
theorem strongConvexOn_inner_subgrad_sub {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    {x y gx gy : EuclideanSpace ℝ (Fin n)} (hgx : gx ∈ subdiff f x) (hgy : gy ∈ subdiff f y) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪gx - gy, x - y⟫_ℝ := by
  have h₁ := strongConvexOn_subgrad_le hf hμ (u := y) hgx
  have h₂ := strongConvexOn_subgrad_le hf hμ (u := x) hgy
  rw [norm_sub_rev y x] at h₁
  have hinner : ⟪gx - gy, x - y⟫_ℝ = -⟪gx, y - x⟫_ℝ - ⟪gy, x - y⟫_ℝ := by
    rw [inner_sub_left, ← inner_neg_right, neg_sub]
  linarith

/-- Property that every sublevel set `{x ∈ ℝⁿ | f x ≤ t}` is bounded. -/
def BoundedSublevels {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ t : ℝ, Bornology.IsBounded {x | f x ≤ t}
/-- Definitional unfolding of `BoundedSublevels`. -/
theorem boundedSublevels_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    BoundedSublevels f = ∀ t : ℝ, Bornology.IsBounded {x | f x ≤ t} := by rfl
/-- Pointwise equivalence for `BoundedSublevels`. -/
@[simp] theorem boundedSublevels_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    BoundedSublevels f ↔ ∀ t : ℝ, Bornology.IsBounded {x | f x ≤ t} := by rfl

/-- Weierstrass theorem for continuous functions with bounded sublevels on nonempty closed sets:
`optimalSet f S` is both compact and nonempty. -/
theorem isCompact_and_nonempty_optimalSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : Continuous f) (hbdd : BoundedSublevels f)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hne : S.Nonempty) (hcl : IsClosed S) :
    IsCompact (optimalSet f S) ∧ (optimalSet f S).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hne
  let K : Set (EuclideanSpace ℝ (Fin n)) := S ∩ {x | f x ≤ f x₀}
  have hK_ne : K.Nonempty := ⟨x₀, hx₀, le_refl (f x₀)⟩
  have hK_bdd : Bornology.IsBounded K := (hbdd (f x₀)).subset Set.inter_subset_right
  have hK_compact : IsCompact K :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hcl.inter (isClosed_le hcont continuous_const), hK_bdd⟩
  obtain ⟨xStar, hxStarK, hminK⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
  have hxStar_opt : xStar ∈ optimalSet f S :=
    ⟨hxStarK.1, fun y hy ↦
      if hy0 : f y ≤ f x₀ then hminK ⟨hy, hy0⟩ else hxStarK.2.trans (le_of_not_ge hy0)⟩
  have hopt_closed : IsClosed (optimalSet f S) := by
    have heq : optimalSet f S = S ∩ ⋂ y ∈ S, {x | f x ≤ f y} := by ext x; simp [optimalSet_def]
    exact heq ▸ hcl.inter (isClosed_biInter fun _ _ ↦ isClosed_le hcont continuous_const)
  exact ⟨Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨hopt_closed, hK_bdd.subset fun x hx ↦ ⟨hx.1, hx.2 x₀ hx₀⟩⟩, ⟨xStar, hxStar_opt⟩⟩

/-- Every `μ`-strongly convex function on `ℝⁿ` with `0 < μ` has bounded lower-level sets. -/
theorem strongConvexOn_boundedSublevels {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ) : BoundedSublevels f := by
  rw [boundedSublevels_iff]; intro t
  obtain ⟨g₀, hg₀⟩ := subdiff_nonempty (strongConvexOn_convexOn_univ hf hμ.le) 0
  let R : ℝ := (4 / μ ^ 2) * (μ * |t - f 0| + ‖g₀‖ ^ 2) + 1
  refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R) |>.subset ?_
  intro x (hx : f x ≤ t); rw [Metric.mem_closedBall, dist_zero_right]
  have hsc := strongConvexOn_subgrad_le hf hμ.le (u := x) hg₀; rw [sub_zero] at hsc
  have hcs : -(‖g₀‖ * ‖x‖) ≤ ⟪g₀, x⟫_ℝ := neg_le_of_abs_le (abs_real_inner_le_norm g₀ x)
  have hquad : (μ / 2) * ‖x‖ ^ 2 - ‖g₀‖ * ‖x‖ ≤ |t - f 0| := by linarith [le_abs_self (t - f 0)]
  have h₁ := mul_le_mul_of_nonneg_left hquad (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hμ.le)
  have h₂ : 0 ≤ (μ * ‖x‖ - 2 * ‖g₀‖) ^ 2 := sq_nonneg _
  have h₃ : 0 ≤ μ ^ 2 * (‖x‖ - 1 / 2) ^ 2 := mul_nonneg (sq_nonneg μ) (sq_nonneg _)
  have h₄ : 0 ≤ μ ^ 2 := sq_nonneg μ
  have hid : 4 * (μ * |t - f 0| + ‖g₀‖ ^ 2) + μ ^ 2 - μ ^ 2 * ‖x‖ =
      (4 * μ * |t - f 0| - 4 * μ * ((μ / 2) * ‖x‖ ^ 2 - ‖g₀‖ * ‖x‖)) +
        (μ * ‖x‖ - 2 * ‖g₀‖) ^ 2 + μ ^ 2 * (‖x‖ - 1 / 2) ^ 2 + (3 / 4) * μ ^ 2 := by ring
  have hmul : μ ^ 2 * ‖x‖ ≤ 4 * (μ * |t - f 0| + ‖g₀‖ ^ 2) + μ ^ 2 := by linarith
  have hR_eq : μ ^ 2 * R = 4 * (μ * |t - f 0| + ‖g₀‖ ^ 2) + μ ^ 2 := by
    dsimp [R]; field_simp [hμ.ne']
  exact le_of_mul_le_mul_left (hmul.trans_eq hR_eq.symm) (sq_pos_of_pos hμ)

/-- Quadratic growth around any constrained minimizer `xStar ∈ optimalSet f S` of a `μ`-strongly
convex function (`0 ≤ μ`) over a convex set `S`. -/
theorem strongConvexOn_optimal_quadratic_growth {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : ℝ} (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ S)
    {xStar : EuclideanSpace ℝ (Fin n)} (hopt : xStar ∈ optimalSet f S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    (μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  obtain ⟨gStar, hgStar, hvi⟩ :=
    exists_mem_subdiff_optimal (strongConvexOn_convexOn_univ hf hμ) hconv hopt
  linarith [strongConvexOn_subgrad_le hf hμ (u := x) hgStar, hvi x hx]

/-- Unique constrained minimizer attainment for a `μ`-strongly convex function (`0 < μ`) over any
nonempty closed convex set `S ⊆ ℝⁿ`. -/
theorem existsUnique_mem_optimalSet_of_strongConvexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : ℝ} (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hne : S.Nonempty) (hcl : IsClosed S)
    (hconv : Convex ℝ S) : ∃! xStar, xStar ∈ optimalSet f S := by
  have hcont := continuous_of_convexOn_univ (strongConvexOn_convexOn_univ hf hμ.le)
  obtain ⟨_, ⟨xStar, hxStar⟩⟩ :=
    isCompact_and_nonempty_optimalSet hcont (strongConvexOn_boundedSublevels hf hμ) hne hcl
  refine ⟨xStar, hxStar, fun y hy ↦ ?_⟩
  have hqg := strongConvexOn_optimal_quadratic_growth hf hμ.le hconv hxStar hy.1
  have hprod : (μ / 2) * ‖y - xStar‖ ^ 2 ≤ 0 := by linarith [hy.2 xStar hxStar.1]
  have hsq_zero : ‖y - xStar‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hprod (half_pos hμ)) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-! ### Standing assumptions and `1`-indexed weighted iterate averages -/

/-- Objective function convexity paired with bounded lower-level sets on `ℝⁿ`. -/
def ConvexBoundedSublevels {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ BoundedSublevels f
/-- Definitional unfolding of `ConvexBoundedSublevels`. -/
theorem convexBoundedSublevels_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ConvexBoundedSublevels f = (ConvexOn ℝ Set.univ f ∧ BoundedSublevels f) := by rfl
/-- Equivalence unpacking `ConvexBoundedSublevels`. -/
@[simp] theorem convexBoundedSublevels_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    ConvexBoundedSublevels f ↔ ConvexOn ℝ Set.univ f ∧ BoundedSublevels f := by rfl
/-- Any `μ`-strongly convex function on `ℝⁿ` with `0 < μ` satisfies `ConvexBoundedSublevels`. -/
theorem convexBoundedSublevels_of_strongConvexOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : ℝ} (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ) : ConvexBoundedSublevels f :=
  ⟨strongConvexOn_convexOn_univ hf hμ.le, strongConvexOn_boundedSublevels hf hμ⟩
/-- Any coercive convex function (`f(x) → +∞` as `‖x‖ → ∞`) satisfies `ConvexBoundedSublevels`. -/
theorem convexBoundedSublevels_of_coercive {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f)
    (hcoerc : Filter.Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) Filter.atTop) :
    ConvexBoundedSublevels f := by
  refine ⟨hf, fun t ↦ ?_⟩
  have hmem : f ⁻¹' Set.Ioi t ∈ Bornology.cobounded (EuclideanSpace ℝ (Fin n)) :=
    hcoerc (Filter.Ioi_mem_atTop t)
  exact (Bornology.isBounded_compl_iff.mpr hmem).subset fun _ hx hgt ↦ not_lt_of_ge hx hgt

/-- Linear subgradient norm growth `‖g‖ ≤ M₁ * ‖x‖ + M₂` with positive constants `M₁, M₂ > 0`. -/
def LinearSubgradGrowth {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (M₁ M₂ : ℝ) : Prop :=
  0 < M₁ ∧ 0 < M₂ ∧ ∀ x g : EuclideanSpace ℝ (Fin n), g ∈ subdiff f x → ‖g‖ ≤ M₁ * ‖x‖ + M₂
/-- Definitional unfolding of `LinearSubgradGrowth`. -/
theorem linearSubgradGrowth_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (M₁ M₂ : ℝ) :
    LinearSubgradGrowth f M₁ M₂ =
      (0 < M₁ ∧ 0 < M₂ ∧
        ∀ x g : EuclideanSpace ℝ (Fin n), g ∈ subdiff f x → ‖g‖ ≤ M₁ * ‖x‖ + M₂) := by rfl
/-- Equivalence unpacking `LinearSubgradGrowth`. -/
@[simp] theorem linearSubgradGrowth_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {M₁ M₂ : ℝ} :
    LinearSubgradGrowth f M₁ M₂ ↔
      0 < M₁ ∧ 0 < M₂ ∧
        ∀ x g : EuclideanSpace ℝ (Fin n), g ∈ subdiff f x → ‖g‖ ≤ M₁ * ‖x‖ + M₂ := by rfl

/-- Admissible `1`-indexed penalty and stepsize parameter schedule `(γ_k, δ_k, s_k)`. -/
def PenaltyStepSchedule (γ δ s : ℕ → ℝ) : Prop :=
  (∀ k, 1 ≤ k → 0 < γ k) ∧ (∀ k, 1 ≤ k → 0 < δ k) ∧ (∀ k, 1 ≤ k → 0 < s k) ∧
    Filter.Tendsto γ Filter.atTop Filter.atTop ∧ ¬ Summable (fun k : ℕ ↦ s (k + 1)) ∧
    Summable (fun k : ℕ ↦ s (k + 1) * γ (k + 1) * δ (k + 1)) ∧
    Summable (fun k : ℕ ↦ (s (k + 1)) ^ 2 * (γ (k + 1)) ^ 2)
/-- Definitional unfolding of `PenaltyStepSchedule`. -/
theorem penaltyStepSchedule_def (γ δ s : ℕ → ℝ) :
    PenaltyStepSchedule γ δ s =
      ((∀ k, 1 ≤ k → 0 < γ k) ∧ (∀ k, 1 ≤ k → 0 < δ k) ∧ (∀ k, 1 ≤ k → 0 < s k) ∧
        Filter.Tendsto γ Filter.atTop Filter.atTop ∧ ¬ Summable (fun k : ℕ ↦ s (k + 1)) ∧
        Summable (fun k : ℕ ↦ s (k + 1) * γ (k + 1) * δ (k + 1)) ∧
        Summable (fun k : ℕ ↦ (s (k + 1)) ^ 2 * (γ (k + 1)) ^ 2)) := by rfl
/-- Equivalence unpacking `PenaltyStepSchedule`. -/
@[simp] theorem penaltyStepSchedule_iff {γ δ s : ℕ → ℝ} :
    PenaltyStepSchedule γ δ s ↔
      (∀ k, 1 ≤ k → 0 < γ k) ∧ (∀ k, 1 ≤ k → 0 < δ k) ∧ (∀ k, 1 ≤ k → 0 < s k) ∧
        Filter.Tendsto γ Filter.atTop Filter.atTop ∧ ¬ Summable (fun k : ℕ ↦ s (k + 1)) ∧
        Summable (fun k : ℕ ↦ s (k + 1) * γ (k + 1) * δ (k + 1)) ∧
        Summable (fun k : ℕ ↦ (s (k + 1)) ^ 2 * (γ (k + 1)) ^ 2) := by rfl
/-- Under `PenaltyStepSchedule γ δ s`, `∑_{k=1}^∞ s_k² < ∞` follows from `γ_k → ∞` and
`∑_{k=1}^∞ s_k² γ_k² < ∞`. -/
theorem PenaltyStepSchedule.summable_sq_step {γ δ s : ℕ → ℝ} (h : PenaltyStepSchedule γ δ s) :
    Summable (fun k : ℕ ↦ (s (k + 1)) ^ 2) := by
  rcases penaltyStepSchedule_iff.mp h with ⟨_, _, _, hγ_top, _, _, hsum_sq⟩
  refine Summable.of_norm_bounded_eventually_nat hsum_sq ?_
  filter_upwards [(hγ_top.comp (Filter.tendsto_add_atTop_nat 1)).eventually
    (Filter.Ici_mem_atTop 1)] with k hk
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hk)

/-- Cumulative weight sum `S_t = ∑_{k=1}^t ν_k`. -/
noncomputable def weightSum (ν : ℕ → ℝ) (t : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 t, ν k
/-- Unapplied definitional unfolding of `weightSum`. -/
theorem weightSum_def (ν : ℕ → ℝ) : weightSum ν = fun t ↦ ∑ k ∈ Finset.Icc 1 t, ν k := by rfl
/-- Pointwise evaluation of `weightSum`. -/
@[simp] theorem weightSum_apply (ν : ℕ → ℝ) (t : ℕ) :
    weightSum ν t = ∑ k ∈ Finset.Icc 1 t, ν k := by rfl
/-- Positivity of `weightSum ν t` for positive weights `ν_k > 0` and `t ≥ 1`. -/
theorem weightSum_pos {ν : ℕ → ℝ} (hν : ∀ k, 1 ≤ k → 0 < ν k) {t : ℕ} (ht : 1 ≤ t) :
    0 < weightSum ν t :=
  Finset.sum_pos (fun k hk ↦ hν k (Finset.mem_Icc.mp hk).1) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
/-- Additive decomposition of `weightSum ν t` at an intermediate horizon `τ ≤ t`. -/
theorem weightSum_split (ν : ℕ → ℝ) {τ t : ℕ} (hτt : τ ≤ t) :
    weightSum ν t = weightSum ν τ + ∑ k ∈ Finset.Icc (τ + 1) t, ν k := by
  rw [weightSum_apply, weightSum_apply, ← Finset.sum_union]
  · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  · rw [Finset.disjoint_left]; intro k hk₁ hk₂; simp only [Finset.mem_Icc] at hk₁ hk₂; omega

/-- `1`-indexed `ν`-weighted ergodic iterate average `S_t⁻¹ • ∑_{k=1}^t ν_k • x_k`. -/
noncomputable def weightedAvg {n : ℕ} (ν : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (weightSum ν t)⁻¹ • ∑ k ∈ Finset.Icc 1 t, ν k • x k
/-- Unapplied definitional unfolding of `weightedAvg`. -/
theorem weightedAvg_def {n : ℕ} (ν : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    weightedAvg ν x = fun t ↦ (weightSum ν t)⁻¹ • ∑ k ∈ Finset.Icc 1 t, ν k • x k := by rfl
/-- Pointwise evaluation of `weightedAvg` in terms of `weightSum`. -/
theorem weightedAvg_eq {n : ℕ} (ν : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    weightedAvg ν x t = (weightSum ν t)⁻¹ • ∑ k ∈ Finset.Icc 1 t, ν k • x k := by rfl
/-- Pointwise evaluation of `weightedAvg`. -/
@[simp] theorem weightedAvg_apply {n : ℕ} (ν : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    weightedAvg ν x t = (∑ k ∈ Finset.Icc 1 t, ν k)⁻¹ • ∑ k ∈ Finset.Icc 1 t, ν k • x k := by rfl
/-- Rescaled identity `weightSum ν t • weightedAvg ν x t = ∑_{k=1}^t ν_k • x_k` for `t ≥ 1`. -/
theorem weightSum_smul_weightedAvg {n : ℕ} {ν : ℕ → ℝ} (hν : ∀ k, 1 ≤ k → 0 < ν k) {t : ℕ}
    (ht : 1 ≤ t) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    weightSum ν t • weightedAvg ν x t = ∑ k ∈ Finset.Icc 1 t, ν k • x k := by
  rw [weightedAvg_eq, smul_inv_smul₀ (weightSum_pos hν ht).ne']

/-- Jensen's inequality for `weightedAvg ν x t` under any globally convex `φ : ℝⁿ → ℝ`. -/
theorem convexOn_weightedAvg_le {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {ν : ℕ → ℝ} (hν : ∀ k, 1 ≤ k → 0 < ν k) {t : ℕ} (ht : 1 ≤ t)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    φ (weightedAvg ν x t) ≤ (weightSum ν t)⁻¹ * ∑ k ∈ Finset.Icc 1 t, ν k * φ (x k) := by
  have hS : 0 < weightSum ν t := weightSum_pos hν ht
  have hw0 : ∀ k ∈ Finset.Icc 1 t, 0 ≤ (weightSum ν t)⁻¹ * ν k := fun k hk ↦
    mul_nonneg (inv_nonneg.mpr hS.le) (hν k (Finset.mem_Icc.mp hk).1).le
  have hw1 : ∑ k ∈ Finset.Icc 1 t, (weightSum ν t)⁻¹ * ν k = 1 := by
    rw [← Finset.mul_sum, ← weightSum_apply, inv_mul_cancel₀ hS.ne']
  have hjensen := hφ.map_sum_le hw0 hw1 (fun k _ ↦ Set.mem_univ (x k))
  have hpt : ∑ k ∈ Finset.Icc 1 t, ((weightSum ν t)⁻¹ * ν k) • x k = weightedAvg ν x t := by
    rw [weightedAvg_eq, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
  have hrhs : ∑ k ∈ Finset.Icc 1 t, ((weightSum ν t)⁻¹ * ν k) • φ (x k) =
      (weightSum ν t)⁻¹ * ∑ k ∈ Finset.Icc 1 t, ν k * φ (x k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul, mul_assoc]
  rwa [hpt, hrhs] at hjensen

/-- Prefix-tail Jensen inequality splitting `weightedAvg ν x t` at `1 ≤ τ ≤ t`. -/
theorem weightSum_mul_convexOn_weightedAvg_le_split {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {ν : ℕ → ℝ} (hν : ∀ k, 1 ≤ k → 0 < ν k) {τ t : ℕ}
    (hτ : 1 ≤ τ) (hτt : τ ≤ t) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    weightSum ν t * φ (weightedAvg ν x t) ≤
      weightSum ν τ * φ (weightedAvg ν x τ) + ∑ k ∈ Finset.Icc (τ + 1) t, ν k * φ (x k) := by
  rcases eq_or_lt_of_le hτt with rfl | hlt
  · simp
  · let W₁ := weightSum ν τ
    let W₂ := ∑ k ∈ Finset.Icc (τ + 1) t, ν k
    let W := weightSum ν t
    have hW₁ : 0 < W₁ := weightSum_pos hν hτ
    have hW₂ : 0 < W₂ := Finset.sum_pos
      (fun k hk ↦ hν k (by linarith [(Finset.mem_Icc.mp hk).1]))
      ⟨τ + 1, Finset.mem_Icc.mpr ⟨le_rfl, hlt⟩⟩
    have hW_eq : W = W₁ + W₂ := weightSum_split ν hτt
    have hW : 0 < W := by linarith
    let z₂ : EuclideanSpace ℝ (Fin n) := W₂⁻¹ • ∑ k ∈ Finset.Icc (τ + 1) t, ν k • x k
    have hsum_vec : ∑ k ∈ Finset.Icc 1 t, ν k • x k =
        (∑ k ∈ Finset.Icc 1 τ, ν k • x k) + ∑ k ∈ Finset.Icc (τ + 1) t, ν k • x k := by
      rw [← Finset.sum_union]
      · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro k hk₁ hk₂; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    have havg_comb : weightedAvg ν x t = (W₁ / W) • weightedAvg ν x τ + (W₂ / W) • z₂ := by
      rw [weightedAvg_eq, weightedAvg_eq, hsum_vec, smul_add, div_eq_mul_inv, mul_comm W₁,
        mul_smul, smul_inv_smul₀ hW₁.ne', div_eq_mul_inv, mul_comm W₂, mul_smul,
        smul_inv_smul₀ hW₂.ne']
    have hconv_two := hφ.2 (Set.mem_univ (weightedAvg ν x τ)) (Set.mem_univ z₂)
      (by positivity : 0 ≤ W₁ / W) (by positivity : 0 ≤ W₂ / W)
      (by rw [← add_div, ← hW_eq, div_self hW.ne'])
    rw [← havg_comb] at hconv_two; simp only [smul_eq_mul] at hconv_two
    have hmulW := mul_le_mul_of_nonneg_left hconv_two hW.le
    have hW_rhs : W * (W₁ / W * φ (weightedAvg ν x τ) + W₂ / W * φ z₂) =
        W₁ * φ (weightedAvg ν x τ) + W₂ * φ z₂ := by field_simp [hW.ne']
    have hw0 : ∀ k ∈ Finset.Icc (τ + 1) t, 0 ≤ W₂⁻¹ * ν k := fun k hk ↦
      mul_nonneg (inv_nonneg.mpr hW₂.le) (hν k (by linarith [(Finset.mem_Icc.mp hk).1])).le
    have hw1 : ∑ k ∈ Finset.Icc (τ + 1) t, W₂⁻¹ * ν k = 1 := by
      rw [← Finset.mul_sum, inv_mul_cancel₀ hW₂.ne']
    have hj₂ := hφ.map_sum_le hw0 hw1 (fun k _ ↦ Set.mem_univ (x k))
    have hz₂_eq : ∑ k ∈ Finset.Icc (τ + 1) t, (W₂⁻¹ * ν k) • x k = z₂ := by
      dsimp only [z₂]; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
    have hrhs₂ : ∑ k ∈ Finset.Icc (τ + 1) t, (W₂⁻¹ * ν k) • φ (x k) =
        W₂⁻¹ * ∑ k ∈ Finset.Icc (τ + 1) t, ν k * φ (x k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul, mul_assoc]
    rw [hz₂_eq, hrhs₂] at hj₂
    have hmulW₂ := mul_le_mul_of_nonneg_left hj₂ hW₂.le
    rw [mul_inv_cancel_left₀ hW₂.ne'] at hmulW₂
    linarith

/-- Cumulative inverse-stepsize weight sum `S̄_t = ∑_{k=1}^t s_k⁻¹`. -/
noncomputable def invWeightSum (s : ℕ → ℝ) (t : ℕ) : ℝ := weightSum (fun k ↦ (s k)⁻¹) t
/-- Unapplied definitional unfolding of `invWeightSum`. -/
theorem invWeightSum_def (s : ℕ → ℝ) : invWeightSum s = weightSum (fun k ↦ (s k)⁻¹) := by rfl
/-- Pointwise evaluation of `invWeightSum`. -/
@[simp] theorem invWeightSum_apply (s : ℕ → ℝ) (t : ℕ) :
    invWeightSum s t = ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ := by rfl
/-- Positivity of `invWeightSum s t` for positive stepsizes `s_k > 0` and `t ≥ 1`. -/
theorem invWeightSum_pos {s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k) {t : ℕ} (ht : 1 ≤ t) :
    0 < invWeightSum s t := weightSum_pos (fun k hk ↦ inv_pos.mpr (hs k hk)) ht

/-- `1`-indexed inverse-stepsize weighted iterate average `S̄_t⁻¹ • ∑_{k=1}^t s_k⁻¹ • x_k`. -/
noncomputable def invWeightedAvg {n : ℕ} (s : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (t : ℕ) : EuclideanSpace ℝ (Fin n) := weightedAvg (fun k ↦ (s k)⁻¹) x t
/-- Unapplied definitional unfolding of `invWeightedAvg`. -/
theorem invWeightedAvg_def {n : ℕ} (s : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    invWeightedAvg s x = weightedAvg (fun k ↦ (s k)⁻¹) x := by rfl
/-- Pointwise evaluation of `invWeightedAvg` in terms of `invWeightSum`. -/
theorem invWeightedAvg_eq {n : ℕ} (s : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    invWeightedAvg s x t = (invWeightSum s t)⁻¹ • ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ • x k := by rfl
/-- Pointwise evaluation of `invWeightedAvg`. -/
@[simp] theorem invWeightedAvg_apply {n : ℕ} (s : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (t : ℕ) :
    invWeightedAvg s x t =
      (∑ k ∈ Finset.Icc 1 t, (s k)⁻¹)⁻¹ • ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ • x k := by rfl
/-- Jensen's inequality for `invWeightedAvg s x t` under any globally convex function `φ`. -/
theorem convexOn_invWeightedAvg_le {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k) {t : ℕ} (ht : 1 ≤ t)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    φ (invWeightedAvg s x t) ≤
      (invWeightSum s t)⁻¹ * ∑ k ∈ Finset.Icc 1 t, (s k)⁻¹ * φ (x k) :=
  convexOn_weightedAvg_le hφ (fun k hk ↦ inv_pos.mpr (hs k hk)) ht x
/-- Prefix-tail Jensen inequality for `invWeightedAvg s x t` at `1 ≤ τ ≤ t`. -/
theorem invWeightSum_mul_convexOn_invWeightedAvg_le_split {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {s : ℕ → ℝ}
    (hs : ∀ k, 1 ≤ k → 0 < s k) {τ t : ℕ} (hτ : 1 ≤ τ) (hτt : τ ≤ t)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    invWeightSum s t * φ (invWeightedAvg s x t) ≤
      invWeightSum s τ * φ (invWeightedAvg s x τ) +
        ∑ k ∈ Finset.Icc (τ + 1) t, (s k)⁻¹ * φ (x k) :=
  weightSum_mul_convexOn_weightedAvg_le_split hφ (fun k hk ↦ inv_pos.mpr (hs k hk)) hτ hτt x

end Papers.arxiv_2311_00874
