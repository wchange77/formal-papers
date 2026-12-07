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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2311_00874.ConvexSubdiff
public import Papers.arxiv_2311_00874.HuberPenalty

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Penalized Objective and Random Incremental Penalty Method

This module formalizes the penalized reformulation and the random incremental penalty subgradient
method on `EuclideanSpace ℝ (Fin n)` together with conditional expectation unbiasedness and
$L^2(\mathbb{P})$ moment propagation under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_00874.avgHuberPenalty`, `Papers.arxiv_2311_00874.penalizedObj`:
  average Huber constraint penalty $H_\delta(x)$ and penalized objective $F_{\gamma,\delta}(x)$.
- `Papers.arxiv_2311_00874.incrementalPenaltyStep`,
  `Papers.arxiv_2311_00874.incrementalPenaltyIter`,
  `Papers.arxiv_2311_00874.randIncrementalIter`: single update step and `1`-indexed iterate
  trajectories of the random incremental penalty method.
- `Papers.arxiv_2311_00874.IsUniformConstraintSampling`,
  `Papers.arxiv_2311_00874.condExp_uniform_fin`,
  `Papers.arxiv_2311_00874.condExp_incrementalPenaltyDir_ae_eq`,
  `Papers.arxiv_2311_00874.condExp_infDist_constraintSet_ge_hoffman`: uniform random constraint
  sampling, conditional unbiasedness of the stochastic penalty subgradient, and conditional Hoffman
  distance bound.

## Source correspondence

Corresponds to `final_revised2.tex` (`arXiv:2311.00874v1`):
- Penalized objective and average Huber penalty (Sections 2 and 3.1): `avgHuberPenalty`,
  `penalizedObj`, `avgHuberPenalty_le_of_mem_feasibleSet`, `infDist_div_le_avgHuberPenalty`,
  `infDist_div_hoffmanConst_le_avgHuberPenalty`.
- Random incremental penalty update and conditional unbiasedness (Section 4):
  `incrementalPenaltyStep`, `incrementalPenaltyIter`, `randIncrementalIter`,
  `IsUniformConstraintSampling`, `condExp_incrementalPenaltyDir_ae_eq`,
  `mem_subdiff_penalizedObj`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2311_00874

/-! ### 1. Average Huber penalty and penalized objective -/

/-- Average halfspace Huber penalty $H_\delta(x) = m^{-1} \sum_{i=1}^m h_\delta(x; a_i, b_i)$ over
$m$ linear inequality constraints. -/
noncomputable def avgHuberPenalty {n m : ℕ} (δ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, huberPenalty δ (a i) (b i) x

/-- Unapplied definitional unfolding of `avgHuberPenalty`. -/
theorem avgHuberPenalty_def {n m : ℕ} (δ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    avgHuberPenalty δ a b =
      fun x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, huberPenalty δ (a i) (b i) x := by rfl

@[simp]
theorem avgHuberPenalty_apply {n m : ℕ} (δ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    avgHuberPenalty δ a b x = (m : ℝ)⁻¹ * ∑ i : Fin m, huberPenalty δ (a i) (b i) x := by rfl

/-- For $\delta \ge 0$, the average Huber penalty $H_\delta(x)$ is everywhere nonnegative. -/
theorem avgHuberPenalty_nonneg {n m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ avgHuberPenalty δ a b x := by
  rw [avgHuberPenalty_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun i _ ↦ huberPenalty_nonneg hδ (a i) (b i) x)

/-- For $\delta \ge 0$, $H_\delta$ is continuous on $\mathbb{R}^n$. -/
theorem continuous_avgHuberPenalty {n m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    Continuous (avgHuberPenalty δ a b) := by
  rw [avgHuberPenalty_def]
  have hsum : ∀ s : Finset (Fin m),
      Continuous (fun x ↦ ∑ i ∈ s, huberPenalty δ (a i) (b i) x) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert j s hjs ih =>
      have hadd : Continuous (fun x ↦
          huberPenalty δ (a j) (b j) x + ∑ i ∈ s, huberPenalty δ (a i) (b i) x) :=
        Continuous.add (continuous_huberPenalty hδ (a j) (b j)) ih
      simpa only [Finset.sum_insert hjs] using hadd
  exact continuous_const.mul (hsum Finset.univ)

/-- For $\delta \ge 0$, $H_\delta$ is convex on $\mathbb{R}^n$. -/
theorem convexOn_avgHuberPenalty {n m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (avgHuberPenalty δ a b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [avgHuberPenalty_apply, smul_eq_mul]
  have hsum : ∑ i : Fin m, huberPenalty δ (a i) (b i) (u • x + v • y) ≤
      ∑ i : Fin m, (u * huberPenalty δ (a i) (b i) x + v * huberPenalty δ (a i) (b i) y) :=
    Finset.sum_le_sum fun i _ ↦ (convexOn_huberPenalty hδ (a i) (b i)).2 trivial trivial hu hv huv
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, huberPenalty δ (a i) (b i) (u • x + v • y)
    _ ≤ (m : ℝ)⁻¹ * ∑ i : Fin m,
          (u * huberPenalty δ (a i) (b i) x + v * huberPenalty δ (a i) (b i) y) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg m))
    _ = u * ((m : ℝ)⁻¹ * ∑ i : Fin m, huberPenalty δ (a i) (b i) x) +
          v * ((m : ℝ)⁻¹ * ∑ i : Fin m, huberPenalty δ (a i) (b i) y) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Upper bound $H_\delta(x) \le \delta / (4 \alpha_{\min})$ at any feasible point $x \in X$. -/
theorem avgHuberPenalty_le_of_mem_feasibleSet {n m : ℕ} [NeZero m] {δ : ℝ} (hδ : 0 ≤ δ)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ feasibleSet a b) :
    avgHuberPenalty δ a b x ≤ δ / (4 * minConstraintNorm a) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hα_pos : 0 < minConstraintNorm a := minConstraintNorm_pos ha
  rw [avgHuberPenalty_apply]
  have hterm : ∀ i : Fin m, huberPenalty δ (a i) (b i) x ≤ δ / (4 * minConstraintNorm a) := by
    intro i
    have hxi : ⟪a i, x⟫_ℝ ≤ b i := sub_nonpos.mp (mem_feasibleSet_iff.mp hx i)
    refine (huberPenalty_le_of_inner_le hδ hxi).trans ?_
    exact div_le_div_of_nonneg_left hδ (by positivity)
      (mul_le_mul_of_nonneg_left (minConstraintNorm_le a i) (by norm_num))
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, huberPenalty δ (a i) (b i) x
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (δ / (4 * minConstraintNorm a)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr hm_pos.le)
    _ = δ / (4 * minConstraintNorm a) := by simp [hm_pos.ne']

/-- Lower bound $\mathrm{dist}(x, X) / (m \beta) \le H_\delta(x)$ for any Hoffman constant
$\beta > 0$ of the halfspace family. -/
theorem infDist_div_le_avgHuberPenalty {n m : ℕ} [NeZero m] {δ β : ℝ} (hδ : 0 ≤ δ)
    (hβ_pos : 0 < β) {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) (b : Fin m → ℝ)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i))
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x (feasibleSet a b) / ((m : ℝ) * β) ≤ avgHuberPenalty δ a b x := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [div_le_iff₀ (mul_pos hm_pos hβ_pos), avgHuberPenalty_apply]
  have hsum_le : ∑ i : Fin m, Metric.infDist x (constraintSet a b i) ≤
      ∑ i : Fin m, huberPenalty δ (a i) (b i) x := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [constraintSet_def]
    exact infDist_halfspace_le_huberPenalty hδ (ha i) (b i) x
  calc Metric.infDist x (feasibleSet a b)
    _ ≤ β * ∑ i : Fin m, Metric.infDist x (constraintSet a b i) := hβ x
    _ ≤ β * ∑ i : Fin m, huberPenalty δ (a i) (b i) x :=
      mul_le_mul_of_nonneg_left hsum_le hβ_pos.le
    _ = ((m : ℝ)⁻¹ * ∑ i : Fin m, huberPenalty δ (a i) (b i) x) * ((m : ℝ) * β) := by
      field_simp [hm_pos.ne']

/-- Specialization of `infDist_div_le_avgHuberPenalty` to the canonical Hoffman constant
`Optimization.hoffmanConst a`. -/
theorem infDist_div_hoffmanConst_le_avgHuberPenalty {n m : ℕ} [NeZero m] {δ : ℝ} (hδ : 0 ≤ δ)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x (feasibleSet a b) / ((m : ℝ) * Optimization.hoffmanConst a) ≤
      avgHuberPenalty δ a b x := by
  have hne' : (Optimization.halfspaceInter a b).Nonempty := by
    rwa [← feasibleSet_eq_halfspaceInter]
  refine infDist_div_le_avgHuberPenalty hδ (Optimization.hoffmanConst_pos a) ha b (fun z ↦ ?_) x
  rw [feasibleSet_eq_halfspaceInter]
  simpa only [constraintSet_eq_halfspace] using
    Optimization.infDist_halfspaceInter_le_hoffmanConst_mul_sum a hne' z

/-- Penalized objective $F_{\gamma,\delta}(x) = f(x) + \gamma H_\delta(x)$ for the linearly
constrained problem. -/
noncomputable def penalizedObj {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ δ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + γ * avgHuberPenalty δ a b x

/-- Unapplied definitional unfolding of `penalizedObj`. -/
theorem penalizedObj_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ δ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    penalizedObj f γ δ a b = fun x ↦ f x + γ * avgHuberPenalty δ a b x := by
  rfl

@[simp]
theorem penalizedObj_apply {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ δ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    penalizedObj f γ δ a b x = f x + γ * avgHuberPenalty δ a b x := by
  rfl

/-- Explicit sum representation $F_{\gamma,\delta}(x) = f(x) + (\gamma / m) \sum_i h_\delta$. -/
theorem penalizedObj_eq_sum {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ δ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    penalizedObj f γ δ a b x =
      f x + (γ / (m : ℝ)) * ∑ i : Fin m, huberPenalty δ (a i) (b i) x := by
  rw [penalizedObj_apply, avgHuberPenalty_apply]; ring

/-- For $\gamma \ge 0$ and $\delta \ge 0$, $f(x) \le F_{\gamma,\delta}(x)$ for all $x$. -/
theorem le_penalizedObj {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    f x ≤ penalizedObj f γ δ a b x := by
  rw [penalizedObj_apply]
  linarith [mul_nonneg hγ (avgHuberPenalty_nonneg hδ a b x)]

/-- Continuity of $F_{\gamma,\delta}$ when $f$ is continuous and $\delta \ge 0$. -/
theorem continuous_penalizedObj {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (γ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    Continuous (penalizedObj f γ δ a b) := by
  rw [penalizedObj_def]
  exact hf.add (continuous_const.mul (continuous_avgHuberPenalty hδ a b))

/-- If $f$ has bounded lower-level sets and $\gamma, \delta \ge 0$, then $F_{\gamma,\delta}$ also
has bounded lower-level sets. -/
theorem boundedSublevels_penalizedObj {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : BoundedSublevels f) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    BoundedSublevels (penalizedObj f γ δ a b) := by
  rw [boundedSublevels_iff] at hbdd ⊢
  intro t
  exact (hbdd t).subset fun x hx ↦ (le_penalizedObj f hγ hδ a b x).trans hx

/-- If $f$ is $\mu$-strongly convex ($\mu \in \mathbb{R}$) and $\gamma, \delta \ge 0$, then
$F_{\gamma,\delta}$ is $\mu$-strongly convex with the same parameter $\mu$. -/
theorem strongConvexOn_penalizedObj {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ γ δ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    StrongConvexOn Set.univ μ (penalizedObj f γ δ a b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hf_ineq := hf.2 (x := x) trivial (y := y) trivial hu hv huv
  have hH_ineq := (convexOn_avgHuberPenalty hδ a b).2 (x := x) trivial (y := y) trivial hu hv huv
  simp only [penalizedObj_apply, smul_eq_mul] at hf_ineq hH_ineq ⊢
  linarith [mul_le_mul_of_nonneg_left hH_ineq hγ]

/-- If $f$ is convex on $\mathbb{R}^n$ and $\gamma, \delta \ge 0$, then $F_{\gamma,\delta}$ is
convex on $\mathbb{R}^n$. -/
theorem convexOn_penalizedObj {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (penalizedObj f γ δ a b) :=
  strongConvexOn_zero.mp (strongConvexOn_penalizedObj (strongConvexOn_zero.mpr hf) hγ hδ a b)

/-- Full penalized subgradient membership: for $\gamma \ge 0$, $\delta > 0$, and
$g_x \in \partial f(x)$, the vector
$g_x + (\gamma / m) \sum_{i=1}^m \nabla h_\delta(x; a_i, b_i)$ belongs to
$\partial F_{\gamma,\delta}(x)$. -/
theorem mem_subdiff_penalizedObj {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {x gx : EuclideanSpace ℝ (Fin n)} (hgx : gx ∈ subdiff f x) :
    gx + (γ * (m : ℝ)⁻¹) • ∑ i : Fin m, huberPenaltyGrad δ (a i) (b i) x ∈
      subdiff (penalizedObj f γ δ a b) x := by
  have hgrad_avg : HasGradientAt (fun z ↦ γ * avgHuberPenalty δ a b z)
      ((γ * (m : ℝ)⁻¹) • ∑ i : Fin m, huberPenaltyGrad δ (a i) (b i) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin m, huberPenalty δ (a i) (b i) z)
        (∑ i : Fin m, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (huberPenaltyGrad δ (a i) (b i) x)) x := by
      have h := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
        hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_huberPenalty hδ (a i) (b i) x)
      have hfn : (∑ i : Fin m, huberPenalty δ (a i) (b i)) =
          fun z ↦ ∑ i : Fin m, huberPenalty δ (a i) (b i) z := by ext z; simp
      rwa [hfn] at h
    have hmul := hsum.const_mul (γ * (m : ℝ)⁻¹)
    have hfun : (fun z ↦ (γ * (m : ℝ)⁻¹) * ∑ i : Fin m, huberPenalty δ (a i) (b i) z) =
        (fun z ↦ γ * avgHuberPenalty δ a b z) := by
      ext z; simp [avgHuberPenalty_apply, mul_assoc]
    rw [hfun] at hmul
    convert hmul using 1
    ext v
    simp [Finset.mul_sum]
  have hconv_pen : ConvexOn ℝ Set.univ (fun z ↦ γ * avgHuberPenalty δ a b z) :=
    (convexOn_avgHuberPenalty hδ.le a b).smul hγ
  exact add_mem_subdiff hgx (hasGradientAt_mem_subdiff hconv_pen hgrad_avg)

/-! ### 2. Random incremental penalty method and conditional expectation API -/

/-- Norm bound $\|\nabla h_\delta(x; a, b)\| \le 1$ valid for all $\delta \ge 0$ (extending
`norm_huberPenaltyGrad_le_one` across the $\delta = 0$ totalized boundary). -/
theorem norm_huberPenaltyGrad_le_one_of_nonneg {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖huberPenaltyGrad δ a b x‖ ≤ 1 := by
  rcases hδ.eq_or_lt with rfl | hpos
  · rw [huberPenaltyGrad_apply, scalarHuberDeriv_apply]
    by_cases hu : ⟪a, x⟫_ℝ - b > 0
    · simp only [hu, ↓reduceIte]
      by_cases ha : a = 0
      · simp [ha]
      · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_one, abs_norm,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ha)]
    · simp only [hu, ↓reduceIte]
      split_ifs <;> simp
  · exact norm_huberPenaltyGrad_le_one hpos a b x

/-- Single update step $x - s (g(x) + \gamma \nabla h_\delta(x; a_i, b_i))$ of the incremental
penalty subgradient method. -/
noncomputable def incrementalPenaltyStep {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  x - s • (g x + γ • huberPenaltyGrad δ (a i) (b i) x)

/-- Unapplied definitional unfolding of `incrementalPenaltyStep`. -/
theorem incrementalPenaltyStep_def {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    incrementalPenaltyStep g γ δ s a b =
      fun x i ↦ x - s • (g x + γ • huberPenaltyGrad δ (a i) (b i) x) := by rfl

@[simp]
theorem incrementalPenaltyStep_apply {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    incrementalPenaltyStep g γ δ s a b x i =
      x - s • (g x + γ • huberPenaltyGrad δ (a i) (b i) x) := by rfl

/-- `1`-indexed iterate trajectory of the incremental penalty method initialized at $x_1$ (with
index $0$ also set to $x_1$ for totalized indexing convenience) and driven by constraint index
sequence `idx : ℕ → Fin m`. -/
noncomputable def incrementalPenaltyIter {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℕ → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin m) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₁
  | k + 1 =>
      if k = 0 then x₁
      else incrementalPenaltyStep g (γ k) (δ k) (s k) a b
        (incrementalPenaltyIter g γ δ s a b x₁ idx k) (idx k)

@[simp]
theorem incrementalPenaltyIter_zero {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℕ → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin m) :
    incrementalPenaltyIter g γ δ s a b x₁ idx 0 = x₁ := by rfl

@[simp]
theorem incrementalPenaltyIter_one {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℕ → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin m) :
    incrementalPenaltyIter g γ δ s a b x₁ idx 1 = x₁ := by rfl

/-- Recurrence $x_{k+1} = x_k - s_k (g(x_k) + \gamma_k \nabla h_{\delta_k}(x_k; a_{i_k}, b_{i_k}))$
for all $k \ge 1$. -/
theorem incrementalPenaltyIter_succ {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℕ → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin m) {k : ℕ} (hk : 1 ≤ k) :
    incrementalPenaltyIter g γ δ s a b x₁ idx (k + 1) =
      incrementalPenaltyStep g (γ k) (δ k) (s k) a b
        (incrementalPenaltyIter g γ δ s a b x₁ idx k) (idx k) := by
  simp [incrementalPenaltyIter, Nat.pos_iff_ne_zero.mp hk]

/-- Stochastic `1`-indexed iterate process $\omega \mapsto x_k(\omega)$ generated from random
initial iterate $x_1 : \Omega \to \mathbb{R}^n$ and random constraint indices
`idx : ℕ → Ω → Fin m`. -/
noncomputable def randIncrementalIter {Ω : Type*} {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℕ → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x₁ : Ω → EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  incrementalPenaltyIter g γ δ s a b (x₁ ω) (fun j ↦ idx j ω) k

/-- Unapplied definitional unfolding of `randIncrementalIter`. -/
theorem randIncrementalIter_def {Ω : Type*} {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℕ → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x₁ : Ω → EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) :
    randIncrementalIter g γ δ s a b x₁ idx =
      fun k ω ↦ incrementalPenaltyIter g γ δ s a b (x₁ ω) (fun j ↦ idx j ω) k := by rfl

@[simp]
theorem randIncrementalIter_apply {Ω : Type*} {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℕ → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x₁ : Ω → EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) (k : ℕ) (ω : Ω) :
    randIncrementalIter g γ δ s a b x₁ idx k ω =
      incrementalPenaltyIter g γ δ s a b (x₁ ω) (fun j ↦ idx j ω) k := by rfl

@[simp]
theorem randIncrementalIter_zero {Ω : Type*} {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℕ → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x₁ : Ω → EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) :
    randIncrementalIter g γ δ s a b x₁ idx 0 = x₁ := by rfl

@[simp]
theorem randIncrementalIter_one {Ω : Type*} {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℕ → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x₁ : Ω → EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) :
    randIncrementalIter g γ δ s a b x₁ idx 1 = x₁ := by rfl

/-- Pointwise recurrence of `randIncrementalIter` for $k \ge 1$. -/
theorem randIncrementalIter_succ {Ω : Type*} {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ s : ℕ → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x₁ : Ω → EuclideanSpace ℝ (Fin n)) (idx : ℕ → Ω → Fin m) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    randIncrementalIter g γ δ s a b x₁ idx (k + 1) ω =
      incrementalPenaltyStep g (γ k) (δ k) (s k) a b
        (randIncrementalIter g γ δ s a b x₁ idx k ω) (idx k ω) :=
  incrementalPenaltyIter_succ g γ δ s a b (x₁ ω) (fun j ↦ idx j ω) hk

/-- Standing filtration and uniform random constraint-sampling specification:
$x_1$ is $\mathcal{F}_0$-strongly measurable, and for each step $k \ge 1$, the sampled constraint
index $i_k : \Omega \to \mathrm{Fin}\,m$ is $\mathcal{F}_{k+1}$-measurable, independent of
$\mathcal{F}_k$ under $P$, and uniformly distributed on $\mathrm{Fin}\,m$. -/
def IsUniformConstraintSampling {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    (ℱ : Filtration ℕ mΩ) (x₁ : Ω → EuclideanSpace ℝ (Fin n))
    (idx : ℕ → Ω → Fin m) (P : Measure Ω) : Prop :=
  StronglyMeasurable[ℱ 0] x₁ ∧
    (∀ k, 1 ≤ k → Measurable[ℱ (k + 1)] (idx k)) ∧
    (∀ k, 1 ≤ k → Indep (ℱ k) (MeasurableSpace.comap (idx k) inferInstance) P) ∧
    ∀ k, 1 ≤ k → ∀ i : Fin m, P (idx k ⁻¹' {i}) = (m : ℝ≥0∞)⁻¹

/-- Definitional unfolding of `IsUniformConstraintSampling`. -/
theorem isUniformConstraintSampling_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    (ℱ : Filtration ℕ mΩ) (x₁ : Ω → EuclideanSpace ℝ (Fin n))
    (idx : ℕ → Ω → Fin m) (P : Measure Ω) :
    IsUniformConstraintSampling ℱ x₁ idx P =
      (StronglyMeasurable[ℱ 0] x₁ ∧
        (∀ k, 1 ≤ k → Measurable[ℱ (k + 1)] (idx k)) ∧
        (∀ k, 1 ≤ k → Indep (ℱ k) (MeasurableSpace.comap (idx k) inferInstance) P) ∧
        ∀ k, 1 ≤ k → ∀ i : Fin m, P (idx k ⁻¹' {i}) = (m : ℝ≥0∞)⁻¹) := by rfl

@[simp]
theorem isUniformConstraintSampling_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)}
    {idx : ℕ → Ω → Fin m} {P : Measure Ω} :
    IsUniformConstraintSampling ℱ x₁ idx P ↔
      StronglyMeasurable[ℱ 0] x₁ ∧
        (∀ k, 1 ≤ k → Measurable[ℱ (k + 1)] (idx k)) ∧
        (∀ k, 1 ≤ k → Indep (ℱ k) (MeasurableSpace.comap (idx k) inferInstance) P) ∧
        ∀ k, 1 ≤ k → ∀ i : Fin m, P (idx k ⁻¹' {i}) = (m : ℝ≥0∞)⁻¹ := by rfl

private lemma measurable_scalarHuberDeriv (δ : ℝ) : Measurable (scalarHuberDeriv δ) := by
  rw [scalarHuberDeriv_def]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Ici ((measurable_id.add_const δ).div_const (2 * δ))
      measurable_const)

private lemma measurable_huberPenaltyGrad {n : ℕ} (δ : ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Measurable (huberPenaltyGrad δ a b) := by
  rw [huberPenaltyGrad_def]
  have hinner : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪a, x⟫_ℝ - b) :=
    (((InnerProductSpace.toDual ℝ _ a).continuous).sub continuous_const).measurable
  have hcoef : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      scalarHuberDeriv δ (⟪a, x⟫_ℝ - b) / ‖a‖) :=
    ((measurable_scalarHuberDeriv δ).comp hinner).div_const ‖a‖
  exact hcoef.smul_const a

private lemma measurable_incrementalPenaltyStep_uncurry {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : Measurable g)
    (γ δ s : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × Fin m ↦
      incrementalPenaltyStep g γ δ s a b p.1 p.2) := by
  have hgrad : Measurable (fun p : EuclideanSpace ℝ (Fin n) × Fin m ↦
      huberPenaltyGrad δ (a p.2) (b p.2) p.1) := by
    have hsum : (fun p : EuclideanSpace ℝ (Fin n) × Fin m ↦
        huberPenaltyGrad δ (a p.2) (b p.2) p.1) =
        fun p ↦ ∑ i : Fin m, ({i} : Set (Fin m)).indicator
          (fun _ ↦ huberPenaltyGrad δ (a i) (b i) p.1) p.2 := by
      ext p; simp
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × Fin m ↦
        ({i} : Set (Fin m)).indicator (fun _ ↦ (1 : ℝ)) p.2) :=
      (measurable_const.indicator (measurableSet_singleton i)).comp measurable_snd
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × Fin m ↦
        huberPenaltyGrad δ (a i) (b i) p.1) :=
      (measurable_huberPenaltyGrad δ (a i) (b i)).comp measurable_fst
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × Fin m ↦
        ({i} : Set (Fin m)).indicator (fun _ ↦ huberPenaltyGrad δ (a i) (b i) p.1) p.2) =
        fun p ↦ (({i} : Set (Fin m)).indicator (fun _ ↦ (1 : ℝ)) p.2) •
          huberPenaltyGrad δ (a i) (b i) p.1 := by
      ext p; by_cases hp : p.2 = i <;> simp [hp]
    rw [heq]; exact h1.smul h2
  exact measurable_fst.sub ((hg.comp measurable_fst).add (hgrad.const_smul γ) |>.const_smul s)

/-- Strong adaptation of `randIncrementalIter` to the filtration $\mathcal{F}$ whenever the
subgradient map $g$ is Borel measurable. -/
theorem stronglyAdapted_randIncrementalIter {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : Measurable g)
    (γ δ s : ℕ → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)}
    {idx : ℕ → Ω → Fin m} {P : Measure Ω}
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) :
    StronglyAdapted ℱ (randIncrementalIter g γ δ s a b x₁ idx) := by
  rcases hsamp with ⟨hx₁, hidx_meas, _, _⟩
  intro k
  induction k with
  | zero => exact hx₁
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact hx₁.mono (ℱ.mono (Nat.zero_le 1))
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have heq : randIncrementalIter g γ δ s a b x₁ idx (k + 1) =
          fun ω ↦ incrementalPenaltyStep g (γ k) (δ k) (s k) a b
            (randIncrementalIter g γ δ s a b x₁ idx k ω) (idx k ω) :=
        funext (randIncrementalIter_succ g γ δ s a b x₁ idx hk1)
      rw [heq]
      have hx_k : Measurable[ℱ (k + 1)] (randIncrementalIter g γ δ s a b x₁ idx k) :=
        (ih.mono (ℱ.mono (Nat.le_succ k))).measurable
      have hpair : Measurable[ℱ (k + 1)]
          (fun ω ↦ (randIncrementalIter g γ δ s a b x₁ idx k ω, idx k ω)) :=
        hx_k.prodMk (hidx_meas k hk1)
      exact ((measurable_incrementalPenaltyStep_uncurry hg (γ k) (δ k) (s k) a b).comp
        hpair).stronglyMeasurable

/-- Conditional expectation of a finite-index random family $Y(i_k(\omega), \omega)$ given
$\mathcal{F}_k$ when each branch $Y(i, \cdot)$ is $\mathcal{F}_k$-strongly measurable and
integrable, and $i_k$ is independent of $\mathcal{F}_k$ and uniformly distributed on
$\mathrm{Fin}\,m$. -/
theorem condExp_uniform_fin {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n m : ℕ} {ℱ : Filtration ℕ mΩ}
    {x₁ : Ω → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Ω → Fin m}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P)
    {k : ℕ} (hk : 1 ≤ k) (Y : Fin m → Ω → E)
    (hY_meas : ∀ i, StronglyMeasurable[ℱ k] (Y i))
    (hY_int : ∀ i, Integrable (Y i) P) :
    P[fun ω ↦ Y (idx k ω) ω | ℱ k] =ᵐ[P] fun ω ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, Y i ω := by
  rcases hsamp with ⟨_, hidx_meas, hindep, hunif⟩
  have hidx_mΩ : Measurable (idx k) := (hidx_meas k hk).mono (ℱ.le (k + 1)) le_rfl
  let χOf : Fin m → Ω → ℝ := fun i ↦ (idx k ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ))
  have hdecomp : (fun ω ↦ Y (idx k ω) ω) = ∑ i : Fin m, (χOf i • Y i) := by
    ext ω
    simp only [Finset.sum_apply, χOf]
    rw [Finset.sum_eq_single (idx k ω)]
    · simp [Set.indicator_of_mem]
    · intro i _ hi
      have hnot : ω ∉ idx k ⁻¹' {i} := fun h ↦ hi h.symm
      simp [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ (idx k ω)) h
  have hχ_meas : ∀ i : Fin m, MeasurableSet (idx k ⁻¹' {i}) :=
    fun i ↦ hidx_mΩ (measurableSet_singleton i)
  have hχ_cond : ∀ i : Fin m, P[χOf i | ℱ k] =ᵐ[P] fun _ : Ω ↦ (m : ℝ)⁻¹ := by
    intro i
    let A := idx k ⁻¹' {i}
    have hA_comap : MeasurableSet[MeasurableSpace.comap (idx k) inferInstance] A :=
      ⟨{i}, measurableSet_singleton i, rfl⟩
    have hχ_int : Integrable (χOf i) P := (integrable_const (1 : ℝ)).indicator (hχ_meas i)
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hχ_int
      (fun S _ _ ↦ (integrable_const ((m : ℝ)⁻¹)).integrableOn) (fun S hS _ ↦ ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    change ∫ ω in S, (m : ℝ)⁻¹ ∂P = ∫ ω in S, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P
    rw [setIntegral_indicator (hχ_meas i), setIntegral_const, setIntegral_const, smul_eq_mul,
      smul_eq_mul, mul_one]
    have hinter : P (S ∩ A) = P S * (m : ℝ≥0∞)⁻¹ := by
      rw [(Indep_iff _ _ P).mp (hindep k hk) S A hS hA_comap, hunif k hk i]
    rw [Measure.real_def, Measure.real_def, hinter, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hterm_int : ∀ i : Fin m, Integrable (χOf i • Y i) P := by
    intro i
    refine Integrable.smul_of_top_right (hY_int i) ?_
    refine memLp_top_of_bound (measurable_const.indicator (hχ_meas i)).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    by_cases hω : ω ∈ idx k ⁻¹' {i} <;> simp [χOf, hω]
  have hterm_cond : ∀ i : Fin m,
      P[χOf i • Y i | ℱ k] =ᵐ[P] fun ω ↦ (m : ℝ)⁻¹ • Y i ω := by
    intro i
    have hχ_int : Integrable (χOf i) P := (integrable_const (1 : ℝ)).indicator (hχ_meas i)
    have hpull := condExp_smul_of_aestronglyMeasurable_right hχ_int (hterm_int i)
      (hY_meas i).aestronglyMeasurable
    filter_upwards [hpull, hχ_cond i] with ω h1 h2
    rw [h1]
    change P[χOf i | ℱ k] ω • Y i ω = (m : ℝ)⁻¹ • Y i ω
    rw [h2]
  rw [hdecomp]
  have hsum_cond :
      ∀ s : Finset (Fin m),
        Integrable (∑ i ∈ s, (χOf i • Y i)) P ∧
          P[∑ i ∈ s, (χOf i • Y i) | ℱ k] =ᵐ[P] ∑ i ∈ s, fun ω ↦ (m : ℝ)⁻¹ • Y i ω := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, ?_⟩
      simp
    | insert j s hjs ih =>
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
      refine ⟨(hterm_int j).add ih.1, ?_⟩
      have hadd := condExp_add (hterm_int j) ih.1 (ℱ k)
      filter_upwards [hadd, hterm_cond j, ih.2] with ω h1 h2 h3
      simp only [Pi.add_apply] at h1 ⊢
      rw [h1, h2, h3]
  filter_upwards [(hsum_cond Finset.univ).2] with ω hω
  simpa [Finset.sum_apply, Finset.smul_sum] using hω

/-- Conditional unbiasedness `(eq-nobias)` of the stochastic penalty search direction: given
$\mathcal{F}_k$, the conditional expectation of
$g(x_k) + \gamma_k \nabla h_{\delta_k}(x_k; a_{i_k}, b_{i_k})$ equals the full penalized
subgradient $g(x_k) + (\gamma_k / m) \sum_{i=1}^m \nabla h_{\delta_k}(x_k; a_i, b_i)$. -/
theorem condExp_incrementalPenaltyDir_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} [NeZero m] {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) (γ δ s : ℕ → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)}
    {idx : ℕ → Ω → Fin m} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) {k : ℕ} (hk : 1 ≤ k)
    (hδ : 0 ≤ δ k)
    (hg_int : Integrable (fun ω ↦ g (randIncrementalIter g γ δ s a b x₁ idx k ω)) P) :
    let xk := randIncrementalIter g γ δ s a b x₁ idx k
    P[fun ω ↦ g (xk ω) + γ k • huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω) | ℱ k]
      =ᵐ[P] fun ω ↦ g (xk ω) +
        (γ k * (m : ℝ)⁻¹) • ∑ i : Fin m, huberPenaltyGrad (δ k) (a i) (b i) (xk ω) := by
  intro xk
  have hxk_meas : StronglyMeasurable[ℱ k] xk :=
    stronglyAdapted_randIncrementalIter hg_meas γ δ s a b hsamp k
  let Y : Fin m → Ω → EuclideanSpace ℝ (Fin n) :=
    fun i ω ↦ g (xk ω) + γ k • huberPenaltyGrad (δ k) (a i) (b i) (xk ω)
  have hY_meas : ∀ i, StronglyMeasurable[ℱ k] (Y i) := fun i ↦
    (hg_meas.comp hxk_meas.measurable).stronglyMeasurable.add
      (((measurable_huberPenaltyGrad (δ k) (a i) (b i)).comp
        hxk_meas.measurable).stronglyMeasurable.const_smul (γ k))
  have hY_int : ∀ i, Integrable (Y i) P := by
    intro i
    refine hg_int.add ?_
    have hgrad_meas : AEStronglyMeasurable
        (fun ω ↦ huberPenaltyGrad (δ k) (a i) (b i) (xk ω)) P :=
      (((measurable_huberPenaltyGrad (δ k) (a i) (b i)).comp
        (hxk_meas.mono (ℱ.le k)).measurable).stronglyMeasurable).aestronglyMeasurable
    refine (Integrable.of_bound hgrad_meas 1 ?_).smul (γ k)
    exact Filter.Eventually.of_forall fun ω ↦
      norm_huberPenaltyGrad_le_one_of_nonneg hδ (a i) (b i) (xk ω)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  filter_upwards [condExp_uniform_fin hsamp hk Y hY_meas hY_int] with ω hω
  rw [hω]
  simp only [Y, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_add, ← Finset.smul_sum, smul_smul]
  have h1 : (m : ℝ)⁻¹ • (m : ℕ) • g (xk ω) = g (xk ω) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  rw [h1, mul_comm (m : ℝ)⁻¹ (γ k)]

/-- Conditional expectation of the sampled constraint distance $\mathrm{dist}(x_k, X_{i_k})$ given
$\mathcal{F}_k$ equals the average constraint distance $m^{-1} \sum_{i=1}^m \mathrm{dist}(x_k, X_i)$
whenever $x_k \in L^1(P)$. -/
theorem condExp_infDist_constraintSet_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) (γ δ s : ℕ → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)}
    {idx : ℕ → Ω → Fin m} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) {k : ℕ} (hk : 1 ≤ k)
    (ha : ∀ i, a i ≠ 0)
    (hxk_int : Integrable (randIncrementalIter g γ δ s a b x₁ idx k) P) :
    let xk := randIncrementalIter g γ δ s a b x₁ idx k
    P[fun ω ↦ Metric.infDist (xk ω) (constraintSet a b (idx k ω)) | ℱ k] =ᵐ[P]
      fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, Metric.infDist (xk ω) (constraintSet a b i) := by
  intro xk
  have hxk_meas : StronglyMeasurable[ℱ k] xk :=
    stronglyAdapted_randIncrementalIter hg_meas γ δ s a b hsamp k
  let Y : Fin m → Ω → ℝ := fun i ω ↦ Metric.infDist (xk ω) (constraintSet a b i)
  have hY_meas : ∀ i, StronglyMeasurable[ℱ k] (Y i) := fun i ↦
    (Metric.continuous_infDist_pt (constraintSet a b i)).comp_stronglyMeasurable hxk_meas
  have hY_int : ∀ i, Integrable (Y i) P := by
    intro i
    obtain ⟨z₀, hz₀⟩ := Optimization.nonempty_halfspace (ha i) (b i)
    have hz₀_mem : z₀ ∈ constraintSet a b i := by rwa [constraintSet_eq_halfspace]
    refine (hxk_int.norm.add (integrable_const ‖z₀‖)).mono'
      ((hY_meas i).mono (ℱ.le k)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg Metric.infDist_nonneg]
    calc Metric.infDist (xk ω) (constraintSet a b i)
      _ ≤ dist (xk ω) z₀ := Metric.infDist_le_dist_of_mem hz₀_mem
      _ ≤ ‖xk ω‖ + ‖z₀‖ := dist_le_norm_add_norm (xk ω) z₀
  filter_upwards [condExp_uniform_fin hsamp hk Y hY_meas hY_int] with ω hω
  simpa [Y, smul_eq_mul] using hω

/-- Hoffman conditional lower bound: given $\mathcal{F}_k$,
$\mathrm{dist}(x_k, X) / (m \beta) \le \mathbb{E}[\mathrm{dist}(x_k, X_{i_k}) \mid \mathcal{F}_k]$
almost surely. -/
theorem condExp_infDist_constraintSet_ge_hoffman {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} [NeZero m] {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) (γ δ s : ℕ → ℝ)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) (b : Fin m → ℝ)
    {β : ℝ} (hβ_pos : 0 < β)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i))
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)}
    {idx : ℕ → Ω → Fin m} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) {k : ℕ} (hk : 1 ≤ k)
    (hxk_int : Integrable (randIncrementalIter g γ δ s a b x₁ idx k) P) :
    let xk := randIncrementalIter g γ δ s a b x₁ idx k
    (fun ω ↦ Metric.infDist (xk ω) (feasibleSet a b) / ((m : ℝ) * β)) ≤ᵐ[P]
      P[fun ω ↦ Metric.infDist (xk ω) (constraintSet a b (idx k ω)) | ℱ k] := by
  intro xk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  filter_upwards [condExp_infDist_constraintSet_ae_eq hg_meas γ δ s a b hsamp hk ha hxk_int]
    with ω hω
  rw [hω, div_le_iff₀ (mul_pos hm_pos hβ_pos)]
  calc Metric.infDist (xk ω) (feasibleSet a b)
    _ ≤ β * ∑ i : Fin m, Metric.infDist (xk ω) (constraintSet a b i) := hβ (xk ω)
    _ = ((m : ℝ)⁻¹ * ∑ i : Fin m, Metric.infDist (xk ω) (constraintSet a b i)) *
          ((m : ℝ) * β) := by field_simp [hm_pos.ne']

/-- $L^2(P)$ moment propagation along `randIncrementalIter` under linear subgradient growth
`LinearSubgradGrowth f M₁ M₂` and finite initial second moment `MemLp x₁ 2 P`. -/
theorem memLp_two_randIncrementalIter_of_linearGrowth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) (hg_sub : ∀ x, g x ∈ subdiff f x)
    {M₁ M₂ : ℝ} (hgrowth : LinearSubgradGrowth f M₁ M₂)
    {γ δ s : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 ≤ γ k) (hδ : ∀ k, 1 ≤ k → 0 ≤ δ k)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)}
    {idx : ℕ → Ω → Fin m} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) (hx₁_L2 : MemLp x₁ 2 P) (k : ℕ) :
    MemLp (randIncrementalIter g γ δ s a b x₁ idx k) 2 P := by
  rcases linearSubgradGrowth_iff.mp hgrowth with ⟨hM₁, hM₂, hlin⟩
  have hadp := stronglyAdapted_randIncrementalIter hg_meas γ δ s a b hsamp
  induction k with
  | zero => exact hx₁_L2
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact hx₁_L2
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let xk := randIncrementalIter g γ δ s a b x₁ idx k
      let xnext := randIncrementalIter g γ δ s a b x₁ idx (k + 1)
      have hxnext_meas : AEStronglyMeasurable xnext P :=
        ((hadp (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable
      let dom : Ω → ℝ := fun ω ↦ (1 + |s k| * M₁) * ‖xk ω‖ + |s k| * (M₂ + γ k)
      have hdom_L2 : MemLp dom 2 P :=
        (ih.norm.const_mul (1 + |s k| * M₁)).add (memLp_const (|s k| * (M₂ + γ k)))
      refine MemLp.of_le_mul hdom_L2 hxnext_meas (c := 1) ?_
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [one_mul, Real.norm_of_nonneg (by
        dsimp [dom]
        have := hγ k hk1
        positivity)]
      change ‖randIncrementalIter g γ δ s a b x₁ idx (k + 1) ω‖ ≤ dom ω
      rw [randIncrementalIter_succ g γ δ s a b x₁ idx hk1 ω, incrementalPenaltyStep_apply]
      have hgnorm : ‖g (xk ω)‖ ≤ M₁ * ‖xk ω‖ + M₂ := hlin (xk ω) (g (xk ω)) (hg_sub (xk ω))
      have hhnorm : ‖huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω)‖ ≤ 1 :=
        norm_huberPenaltyGrad_le_one_of_nonneg (hδ k hk1) _ _ _
      have hdir : ‖g (xk ω) + γ k • huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω)‖ ≤
          M₁ * ‖xk ω‖ + M₂ + γ k := by
        calc ‖g (xk ω) + γ k • huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω)‖
          _ ≤ ‖g (xk ω)‖ + ‖γ k • huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω)‖ :=
            norm_add_le _ _
          _ = ‖g (xk ω)‖ + γ k *
                ‖huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hγ k hk1)]
          _ ≤ (M₁ * ‖xk ω‖ + M₂) + γ k * 1 :=
            add_le_add hgnorm (mul_le_mul_of_nonneg_left hhnorm (hγ k hk1))
          _ = M₁ * ‖xk ω‖ + M₂ + γ k := by ring
      calc ‖xk ω - s k • (g (xk ω) +
            γ k • huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω))‖
        _ ≤ ‖xk ω‖ + |s k| *
              ‖g (xk ω) + γ k • huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖xk ω‖ + |s k| * (M₁ * ‖xk ω‖ + M₂ + γ k) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hdir (abs_nonneg _))
        _ = dom ω := by dsimp [dom]; ring

/-- $L^2(P)$ moment propagation along `randIncrementalIter` under almost-sure subgradient
boundedness `‖g (x_k ω)‖ ≤ M` and finite initial second moment `MemLp x₁ 2 P`. -/
theorem memLp_two_randIncrementalIter_of_ae_norm_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    {γ δ s : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 ≤ γ k) (hδ : ∀ k, 1 ≤ k → 0 ≤ δ k)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)}
    {idx : ℕ → Ω → Fin m} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) (hx₁_L2 : MemLp x₁ 2 P)
    (hbdd : ∀ k, 1 ≤ k → ∀ᵐ ω ∂P,
      ‖g (randIncrementalIter g γ δ s a b x₁ idx k ω)‖ ≤ M) (k : ℕ) :
    MemLp (randIncrementalIter g γ δ s a b x₁ idx k) 2 P := by
  have hadp := stronglyAdapted_randIncrementalIter hg_meas γ δ s a b hsamp
  induction k with
  | zero => exact hx₁_L2
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact hx₁_L2
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let xk := randIncrementalIter g γ δ s a b x₁ idx k
      let xnext := randIncrementalIter g γ δ s a b x₁ idx (k + 1)
      have hxnext_meas : AEStronglyMeasurable xnext P :=
        ((hadp (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable
      let dom : Ω → ℝ := fun ω ↦ ‖xk ω‖ + |s k| * (M + γ k)
      have hdom_L2 : MemLp dom 2 P := ih.norm.add (memLp_const (|s k| * (M + γ k)))
      refine MemLp.of_le_mul hdom_L2 hxnext_meas (c := 1) ?_
      filter_upwards [hbdd k hk1] with ω hgnorm
      rw [one_mul, Real.norm_of_nonneg (by
        dsimp [dom]; have := hγ k hk1; positivity)]
      change ‖randIncrementalIter g γ δ s a b x₁ idx (k + 1) ω‖ ≤ dom ω
      rw [randIncrementalIter_succ g γ δ s a b x₁ idx hk1 ω, incrementalPenaltyStep_apply]
      have hhnorm : ‖huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω)‖ ≤ 1 :=
        norm_huberPenaltyGrad_le_one_of_nonneg (hδ k hk1) _ _ _
      have hdir : ‖g (xk ω) + γ k • huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω)‖ ≤
          M + γ k := by
        calc ‖g (xk ω) + γ k • huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω)‖
          _ ≤ ‖g (xk ω)‖ + γ k *
                ‖huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω)‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (hγ k hk1)]
          _ ≤ M + γ k * 1 :=
            add_le_add hgnorm (mul_le_mul_of_nonneg_left hhnorm (hγ k hk1))
          _ = M + γ k := by ring
      calc ‖xk ω - s k • (g (xk ω) +
            γ k • huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω))‖
        _ ≤ ‖xk ω‖ + |s k| *
              ‖g (xk ω) + γ k • huberPenaltyGrad (δ k) (a (idx k ω)) (b (idx k ω)) (xk ω)‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ dom ω := add_le_add le_rfl (mul_le_mul_of_nonneg_left hdir (abs_nonneg _))

end Papers.arxiv_2311_00874
