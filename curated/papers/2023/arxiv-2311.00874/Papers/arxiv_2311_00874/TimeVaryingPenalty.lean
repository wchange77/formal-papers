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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2311_00874.Algorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-Varying Penalty Parameters and Optimal Set Asymptotics

Variational and asymptotic properties of optimal solution sets of the Huber-penalized problems
$\min_{x \in \mathbb{R}^n} F_{\gamma_k, \delta_k}(x)$ on `EuclideanSpace ℝ (Fin n)` under standard
Lean axioms:
1. Hoffman halfspace-intersection bound (`lem_hoffman`), penalized level-set threshold
   (`penalizedLevelThreshold`), sublevel inclusions (`cor_lset`), and compactness, nonemptiness,
   and uniform boundedness of $X_k^*$ (`lem_solsbded`).
2. Pointwise (`prop_distancetofeas`) and $O(\gamma_k^{-1} + \delta_k)$ asymptotic
   (`prop_distancetofeas_tendsto_and_isBigO`) feasibility bounds for continuous objectives with
   bounded lower-level sets.
3. Uniform solution, projection, and subgradient bounds (`rem_sgd_bound`), the sharp unified
   $\mu \ge 0$ penalized optimality inequality (`prop_sols_pointwise`, `prop_sols`), the improved
   $O(\delta_k)$ feasibility rate (`prop_sols_infDist_isBigO_delta`), the $O(\gamma_k \delta_k)$
   squared-norm convergence for $\mu > 0$ (`prop_sols_norm_sub_sq_isBigO`), and a $1$-dimensional
   strongly convex counterexample to the un-squared display (`prop_sols_verbatim_counterexample`).

## Main declarations

- `Papers.arxiv_2311_00874.lem_hoffman`, `Papers.arxiv_2311_00874.penalizedLevelThreshold`,
  `Papers.arxiv_2311_00874.cor_lset`: Hoffman distance bound and penalized sublevel inclusions.
- `Papers.arxiv_2311_00874.lem_solsbded`, `Papers.arxiv_2311_00874.rem_sgd_bound`: compactness,
  nonemptiness, and uniform boundedness of $X_k^*$, projections, and compact-ball subgradients.
- `Papers.arxiv_2311_00874.prop_distancetofeas`,
  `Papers.arxiv_2311_00874.prop_distancetofeas_tendsto_and_isBigO`: general feasibility bounds.
- `Papers.arxiv_2311_00874.prop_sols_pointwise`, `Papers.arxiv_2311_00874.prop_sols`,
  `Papers.arxiv_2311_00874.prop_sols_infDist_isBigO_delta`,
  `Papers.arxiv_2311_00874.prop_sols_norm_sub_sq_isBigO`,
  `Papers.arxiv_2311_00874.prop_sols_verbatim_counterexample`: unified $\mu \ge 0$ penalized
  optimality inequality, $O(\delta_k)$ and $O(\gamma_k \delta_k)$ rates, and counterexample.

## Source correspondence

Corresponds to `final_revised2.tex` (`arXiv:2311.00874v1`):
- Hoffman bound and level sets (Lemma 2 and Corollary 1): `lem_hoffman`,
  `penalizedLevelThreshold`, `cor_lset`.
- General feasibility distance (Proposition 1 and Appendix A): `prop_distancetofeas`,
  `prop_distancetofeas_tendsto_and_isBigO`.
- Uniform solution, projection, and subgradient bounds (Lemma 4, Appendix B, and Remark 1):
  `lem_solsbded`, `rem_sgd_bound`.
- Convex and $\mu$-strongly convex penalized optimality and rates (Proposition 2 and Appendix C):
  `prop_sols_pointwise`, `prop_sols`, `prop_sols_infDist_isBigO_delta`,
  `prop_sols_norm_sub_sq_isBigO`, `prop_sols_verbatim_counterexample`.

## Formalization notes

In `arXiv:2311.00874v1`, Appendix C derives
$(\mu / 2)\|x^* - x_k^*\|^2 + (\mu / 2)\|x^* - \Pi_X[x_k^*]\|^2 +
(\mu / 2)\|\Pi_X[x_k^*] - x_k^*\|^2 \le L\|\Pi_X[x_k^*] - x_k^*\| +
\gamma_k \delta_k / (4\alpha_{\min}) - (\gamma_k / (m\beta))\,\mathrm{dist}(x_k^*, X)$,
yielding $(\mu / 2)\,\mathrm{dist}(x_k^*, X)^2$. When grouping terms at the end of
Appendix C and in Proposition 2 (and the subsequent feasibility-distance rate display), the
exponent $2$ on $(\mu / 2)\,\mathrm{dist}(x_k^*, X)^2$ is omitted, writing
$(\mu / 2 + \gamma_k / (m\beta) - L)\,\mathrm{dist}(x_k^*, X)$ instead. Since
$(\mu / 2)\,\mathrm{dist}(x_k^*, X)^2 \ge 0$ for $\mu \ge 0$, the $O(\delta_k)$ feasibility bound
and $O(\gamma_k \delta_k)$ squared-distance bound for $\mu > 0$ remain valid. `prop_sols_pointwise`
and `prop_sols` retain $(\mu / 2)\,\mathrm{dist}(x_k^*, X)^2$, and
`prop_sols_verbatim_counterexample` refutes the un-squared display on `EuclideanSpace ℝ (Fin 1)`
for every Hoffman constant $\beta > 0$.
-/

public section

namespace Papers.arxiv_2311_00874

open Asymptotics Filter Finset
open scoped InnerProductSpace Topology

/-! ### 1. Hoffman bound, penalized level sets, and uniform boundedness of optimal sets -/

/-- Hoffman error bound for a nonempty polyhedral feasible set $X = \bigcap_{i=1}^m X_i$: there
exists $\beta > 0$ such that $\mathrm{dist}(x, X) \le \beta \sum_{i=1}^m \mathrm{dist}(x, X_i)$ for
all $x \in \mathbb{R}^n$. -/
theorem lem_hoffman {n m : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty) :
    ∃ β > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      Metric.infDist x (feasibleSet a b) ≤
        β * ∑ i : Fin m, Metric.infDist x (constraintSet a b i) := by
  have hne' : (Optimization.halfspaceInter a b).Nonempty := by rwa [← feasibleSet_eq_halfspaceInter]
  refine ⟨Optimization.hoffmanConst a, Optimization.hoffmanConst_pos a, fun x ↦ ?_⟩
  rw [feasibleSet_eq_halfspaceInter]
  simpa only [constraintSet_eq_halfspace] using
    Optimization.infDist_halfspaceInter_le_hoffmanConst_mul_sum a hne' x

/-- Level-set threshold $t_{\gamma,\delta}(\hat{x}) = f(\hat{x}) + \gamma\delta / (4\alpha_{\min})$
associated with a feasible point $\hat{x} \in X$. -/
noncomputable def penalizedLevelThreshold {n m : ℕ} [NeZero m]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ δ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (xHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f xHat + γ * δ / (4 * minConstraintNorm a)

/-- Unapplied definitional unfolding of `penalizedLevelThreshold`. -/
theorem penalizedLevelThreshold_def {n m : ℕ} [NeZero m]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ δ : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    penalizedLevelThreshold f γ δ a =
      fun xHat ↦ f xHat + γ * δ / (4 * minConstraintNorm a) := by rfl

@[simp]
theorem penalizedLevelThreshold_apply {n m : ℕ} [NeZero m]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ δ : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (xHat : EuclideanSpace ℝ (Fin n)) :
    penalizedLevelThreshold f γ δ a xHat = f xHat + γ * δ / (4 * minConstraintNorm a) := by rfl

/-- For $\gamma > 0$, $\delta \ge 0$, nonzero constraint normals $a_i \ne 0$, and any feasible
point $\hat{x} \in X$, the penalized sublevel set
$\{x \mid F_{\gamma,\delta}(x) \le t_{\gamma,\delta}(\hat{x})\}$ is nonempty (containing $\hat{x}$)
and contained in $\{x \mid f(x) \le t_{\gamma,\delta}(\hat{x})\}$, which also contains every global
minimizer of $F_{\gamma,\delta}$. -/
theorem cor_lset {n m : ℕ} [NeZero m] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 ≤ δ) {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ} {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : xHat ∈ feasibleSet a b) :
    {x | penalizedObj f γ δ a b x ≤ penalizedLevelThreshold f γ δ a xHat}.Nonempty ∧
      ({x | penalizedObj f γ δ a b x ≤ penalizedLevelThreshold f γ δ a xHat} ⊆
        {x | f x ≤ penalizedLevelThreshold f γ δ a xHat}) ∧
      optimalSet (penalizedObj f γ δ a b) Set.univ ⊆
        {x | f x ≤ penalizedLevelThreshold f γ δ a xHat} := by
  have hxHat_level : penalizedObj f γ δ a b xHat ≤ penalizedLevelThreshold f γ δ a xHat := by
    rw [penalizedObj_apply, penalizedLevelThreshold_apply]
    have hH := mul_le_mul_of_nonneg_left (avgHuberPenalty_le_of_mem_feasibleSet hδ ha hxHat) hγ.le
    rw [← mul_div_assoc] at hH; linarith
  have hsub : {x | penalizedObj f γ δ a b x ≤ penalizedLevelThreshold f γ δ a xHat} ⊆
      {x | f x ≤ penalizedLevelThreshold f γ δ a xHat} :=
    fun x hx ↦ (le_penalizedObj f hγ.le hδ a b x).trans hx
  exact ⟨⟨xHat, hxHat_level⟩, hsub,
    fun xStar hxStar ↦ hsub (((mem_optimalSet_iff.mp hxStar).2 xHat trivial).trans hxHat_level)⟩

/-- When $f$ is continuous with bounded lower-level sets and $\gamma_k > 0$, $\delta_k > 0$, and
$\gamma_k \delta_k \le c$ for all $k \ge 1$, each penalized optimal set $X_k^*$ is compact,
nonempty, and contained in $\{x \mid f(x) \le f(\hat{x}) + c / (4\alpha_{\min})\}$, so
$\bigcup_{k \ge 1} X_k^*$ is bounded. -/
theorem lem_solsbded {n m : ℕ} [NeZero m] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : Continuous f) (hbdd : BoundedSublevels f)
    {γ δ : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 < γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    {c : ℝ} (hγδ : ∀ k, 1 ≤ k → γ k * δ k ≤ c) {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ} {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : xHat ∈ feasibleSet a b) :
    let XStar := fun k ↦ optimalSet (penalizedObj f (γ k) (δ k) a b) Set.univ
    let tc := f xHat + c / (4 * minConstraintNorm a)
    (∀ k, 1 ≤ k → IsCompact (XStar k) ∧ (XStar k).Nonempty ∧ XStar k ⊆ {x | f x ≤ tc}) ∧
      Bornology.IsBounded (⋃ k ∈ Set.Ici 1, XStar k) := by
  intro XStar tc
  have hα_pos : 0 < 4 * minConstraintNorm a := mul_pos (by norm_num) (minConstraintNorm_pos ha)
  have hper : ∀ k, 1 ≤ k →
      IsCompact (XStar k) ∧ (XStar k).Nonempty ∧ XStar k ⊆ {x | f x ≤ tc} := by
    intro k hk
    obtain ⟨hcomp, hne⟩ := isCompact_and_nonempty_optimalSet
      (continuous_penalizedObj hcont (γ k) (hδ k hk).le a b)
      (boundedSublevels_penalizedObj hbdd (hγ k hk).le (hδ k hk).le a b)
      Set.univ_nonempty isClosed_univ
    refine ⟨hcomp, hne, fun x hx ↦ ?_⟩
    have hfx : f x ≤ penalizedLevelThreshold f (γ k) (δ k) a xHat :=
      (cor_lset f (hγ k hk) (hδ k hk).le ha hxHat).2.2 hx
    rw [penalizedLevelThreshold_apply] at hfx
    have hthresh := div_le_div_of_nonneg_right (hγδ k hk) hα_pos.le
    change f x ≤ f xHat + c / (4 * minConstraintNorm a); linarith
  exact ⟨hper, (boundedSublevels_iff.mp hbdd tc).subset
    (Set.iUnion₂_subset fun k hk ↦ (hper k hk).2.2)⟩

/-! ### 2. Feasibility distance bounds for general continuous objectives -/

/-- Pointwise upper bound on the distance from any penalized minimizer $x_k^* \in X_k^*$ to the
feasible set $X$: for $\gamma > 0$, $\delta \ge 0$, nonzero constraint normals $a_i \ne 0$,
$\hat{x} \in X$, and any Hoffman constant $\beta > 0$,
$\mathrm{dist}(x_k^*, X) \le (m\beta/\gamma)(f(\hat{x}) - f(x_k^*)) +
m\beta\delta / (4\alpha_{\min})$. -/
theorem prop_distancetofeas {n m : ℕ} [NeZero m] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 ≤ δ) {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ} {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : xHat ∈ feasibleSet a b) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i))
    {xkStar : EuclideanSpace ℝ (Fin n)}
    (hxkStar : xkStar ∈ optimalSet (penalizedObj f γ δ a b) Set.univ) :
    Metric.infDist xkStar (feasibleSet a b) ≤
      ((m : ℝ) * β / γ) * (f xHat - f xkStar) +
        (m : ℝ) * β * δ / (4 * minConstraintNorm a) := by
  have hmβ_pos : 0 < (m : ℝ) * β := mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) hβ_pos
  have hopt := (mem_optimalSet_iff.mp hxkStar).2 xHat trivial
  rw [penalizedObj_apply, penalizedObj_apply] at hopt
  have hH_low :=
    mul_le_mul_of_nonneg_left (infDist_div_le_avgHuberPenalty hδ hβ_pos ha b hβ xkStar) hγ.le
  have hH_upp := mul_le_mul_of_nonneg_left (avgHuberPenalty_le_of_mem_feasibleSet hδ ha hxHat) hγ.le
  have hcomb : γ * (Metric.infDist xkStar (feasibleSet a b) / ((m : ℝ) * β)) ≤
      (f xHat - f xkStar) + γ * (δ / (4 * minConstraintNorm a)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_pos hmβ_pos hγ).le
  have hleft :
      ((m : ℝ) * β / γ) * (γ * (Metric.infDist xkStar (feasibleSet a b) / ((m : ℝ) * β))) =
        Metric.infDist xkStar (feasibleSet a b) := by
    field_simp [hγ.ne', Nat.cast_ne_zero.mpr (NeZero.ne m), hβ_pos.ne']
  have hright :
      ((m : ℝ) * β / γ) * ((f xHat - f xkStar) + γ * (δ / (4 * minConstraintNorm a))) =
        ((m : ℝ) * β / γ) * (f xHat - f xkStar) +
          (m : ℝ) * β * δ / (4 * minConstraintNorm a) := by field_simp [hγ.ne']
  linarith

/-- Asymptotic feasibility convergence for continuous objectives with bounded lower-level sets:
when $\gamma_k > 0$, $\delta_k > 0$, $\gamma_k \delta_k \le c$ for $k \ge 1$,
$\gamma_k \to \infty$, and $\delta_k \to 0$, any sequence $x_k^* \in X_k^*$ ($k \ge 1$) satisfies
$\mathrm{dist}(x_k^*, X) \to 0$ at rate $\mathrm{dist}(x_k^*, X) = O(\gamma_k^{-1} + \delta_k)$. -/
theorem prop_distancetofeas_tendsto_and_isBigO {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcont : Continuous f) (hbdd : BoundedSublevels f)
    {γ δ : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 < γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    {c : ℝ} (hγδ : ∀ k, 1 ≤ k → γ k * δ k ≤ c)
    (hγ_top : Tendsto γ atTop atTop) (hδ_zero : Tendsto δ atTop (𝓝 0))
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty) {xkStar : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxkStar : ∀ k, 1 ≤ k → xkStar k ∈ optimalSet (penalizedObj f (γ k) (δ k) a b) Set.univ) :
    Tendsto (fun k ↦ Metric.infDist (xkStar k) (feasibleSet a b)) atTop (𝓝 0) ∧
      (fun k ↦ Metric.infDist (xkStar k) (feasibleSet a b)) =O[atTop]
        (fun k ↦ (γ k)⁻¹ + δ k) := by
  obtain ⟨xHat, hxHat⟩ := hne
  obtain ⟨β, hβ_pos, hβ⟩ := lem_hoffman a ⟨xHat, hxHat⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  obtain ⟨D, hD⟩ :=
    (lem_solsbded hcont hbdd hγ hδ hγδ ha hxHat).2.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) D).exists_bound_of_continuousOn
      (continuous_const.sub hcont).continuousOn
  let M₀ := max M 0
  let K := max ((m : ℝ) * β * M₀) ((m : ℝ) * β / (4 * minConstraintNorm a))
  have hbound : ∀ k, 1 ≤ k →
      Metric.infDist (xkStar k) (feasibleSet a b) ≤ K * ((γ k)⁻¹ + δ k) := by
    intro k hk
    have hnorm := hM (xkStar k) (hD (Set.mem_biUnion hk (hxkStar k hk)))
    rw [Real.norm_eq_abs] at hnorm
    have hdiff_le : f xHat - f (xkStar k) ≤ M₀ :=
      (le_abs_self _).trans (hnorm.trans (le_max_left M 0))
    have hpt := prop_distancetofeas f (hγ k hk) (hδ k hk).le ha hxHat hβ_pos hβ (hxkStar k hk)
    have h1 : ((m : ℝ) * β / γ k) * (f xHat - f (xkStar k)) ≤ K * (γ k)⁻¹ := by
      calc ((m : ℝ) * β / γ k) * (f xHat - f (xkStar k))
        _ ≤ ((m : ℝ) * β / γ k) * M₀ :=
          mul_le_mul_of_nonneg_left hdiff_le (div_pos (mul_pos hm_pos hβ_pos) (hγ k hk)).le
        _ = ((m : ℝ) * β * M₀) * (γ k)⁻¹ := by ring
        _ ≤ K * (γ k)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (hγ k hk).le)
    have h2 : (m : ℝ) * β * δ k / (4 * minConstraintNorm a) ≤ K * δ k := by
      calc (m : ℝ) * β * δ k / (4 * minConstraintNorm a)
        _ = ((m : ℝ) * β / (4 * minConstraintNorm a)) * δ k := by ring
        _ ≤ K * δ k := mul_le_mul_of_nonneg_right (le_max_right _ _) (hδ k hk).le
    linarith
  have hbigO : (fun k ↦ Metric.infDist (xkStar k) (feasibleSet a b)) =O[atTop]
      (fun k ↦ (γ k)⁻¹ + δ k) := by
    refine IsBigO.of_bound K ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_of_nonneg Metric.infDist_nonneg,
      Real.norm_of_nonneg (add_pos (inv_pos.mpr (hγ k hk)) (hδ k hk)).le]
    exact hbound k hk
  refine ⟨?_, hbigO⟩
  have hsum : Tendsto (fun k ↦ (γ k)⁻¹ + δ k) atTop (𝓝 (0 + 0)) :=
    (tendsto_inv_atTop_zero.comp hγ_top).add hδ_zero
  rw [add_zero] at hsum
  have hrhs_zero : Tendsto (fun k ↦ K * ((γ k)⁻¹ + δ k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsum.const_mul K
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_zero
    (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ((eventually_ge_atTop 1).mono hbound)

/-! ### 3. Convex and strongly convex objectives: bounds, optimality inequality, and rates -/

/-- For a globally convex objective $f$ with bounded lower-level sets and $\gamma_k > 0$,
$\delta_k > 0$, $\gamma_k \delta_k \le c$ ($k \ge 1$), there exist uniform radii $D > 0$ and
$R > 0$ bounding $\|x_k^*\|$ and $\|\Pi_X[x_k^*]\|$ over all $x_k^* \in X_k^*$ and $k \ge 1$, so
all subgradients of $f$ on $\{x \mid \|x\| \le R\}$ are bounded by `subgradNormSup f R`. -/
theorem rem_sgd_bound {n m : ℕ} [NeZero m] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hbdd : BoundedSublevels f)
    {γ δ : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 < γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    {c : ℝ} (hγδ : ∀ k, 1 ≤ k → γ k * δ k ≤ c) {a : Fin m → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ} {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : xHat ∈ feasibleSet a b) :
    ∃ D > 0, ∃ R > 0,
      (∀ k, 1 ≤ k → ∀ xkStar ∈ optimalSet (penalizedObj f (γ k) (δ k) a b) Set.univ,
        ‖xkStar‖ ≤ D ∧ ‖euclideanProj (feasibleSet a b) xkStar‖ ≤ R) ∧
      ∀ x gx : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R → gx ∈ subdiff f x →
        ‖gx‖ ≤ subgradNormSup f R := by
  let X := feasibleSet a b
  obtain ⟨D₀, hD₀⟩ :=
    (lem_solsbded (continuous_of_convexOn_univ hconv) hbdd hγ hδ hγδ ha hxHat).2.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin n))
  let D := max D₀ 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right D₀ 1)
  let R := D + 2 * ‖xHat‖
  have hR_pos : 0 < R := by dsimp only [R]; linarith [norm_nonneg xHat]
  refine ⟨D, hD_pos, R, hR_pos, ?_, fun x gx hx hgx ↦ norm_le_subgradNormSup hconv hx hgx⟩
  intro k hk xkStar hxkStar
  have hnorm_D : ‖xkStar‖ ≤ D :=
    (by simpa using hD₀ (Set.mem_biUnion hk hxkStar) : ‖xkStar‖ ≤ D₀).trans (le_max_left D₀ 1)
  have hfix : euclideanProj X xHat = xHat := euclideanProj_eq_self hxHat
  have hnonexp : ‖euclideanProj X xkStar - xHat‖ ≤ ‖xkStar - xHat‖ := by
    simpa only [hfix] using norm_euclideanProj_sub_le X xkStar xHat
  refine ⟨hnorm_D, ?_⟩
  calc ‖euclideanProj X xkStar‖
    _ = ‖(euclideanProj X xkStar - xHat) + xHat‖ := by rw [sub_add_cancel]
    _ ≤ ‖euclideanProj X xkStar - xHat‖ + ‖xHat‖ := norm_add_le _ _
    _ ≤ (‖xkStar‖ + ‖xHat‖) + ‖xHat‖ :=
      add_le_add (hnonexp.trans (norm_sub_le _ _)) le_rfl
    _ ≤ D + 2 * ‖xHat‖ := by linarith

/-- Pointwise sharp penalized optimality inequality for a $\mu$-strongly convex objective $f$
($\mu \ge 0$): given $x^* \in X^*$, $x_k^* \in X_k^*$ for parameters $\gamma, \delta \ge 0$, and
any radius $R$ with $\|\Pi_X[x_k^*]\| \le R$,
$(\mu/2)\|x^* - x_k^*\|^2 + (\mu/2)\|x^* - \Pi_X[x_k^*]\|^2 +
(\mu/2)\,\mathrm{dist}(x_k^*, X)^2 + (\gamma/(m\beta) - L)\,\mathrm{dist}(x_k^*, X) \le
\gamma\delta/(4\alpha_{\min})$, where $L = \mathrm{subgradNormSup}\,f\,R$. -/
theorem prop_sols_pointwise {n m : ℕ} [NeZero m] {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ) {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    {β : ℝ} (hβ_pos : 0 < β)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i))
    {xStar xkStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optimalSet f (feasibleSet a b))
    (hxkStar : xkStar ∈ optimalSet (penalizedObj f γ δ a b) Set.univ)
    {R : ℝ} (hR : ‖euclideanProj (feasibleSet a b) xkStar‖ ≤ R) :
    let X := feasibleSet a b
    (μ / 2) * ‖xStar - xkStar‖ ^ 2 + (μ / 2) * ‖xStar - euclideanProj X xkStar‖ ^ 2 +
        (μ / 2) * (Metric.infDist xkStar X) ^ 2 +
        (γ / ((m : ℝ) * β) - subgradNormSup f R) * Metric.infDist xkStar X ≤
      γ * δ / (4 * minConstraintNorm a) := by
  intro X
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn_univ hf hμ
  have hxStar_mem : xStar ∈ X := (mem_optimalSet_iff.mp hxStar).1
  have hne : X.Nonempty := ⟨xStar, hxStar_mem⟩
  have hcl : IsClosed X := isClosed_feasibleSet a b
  have hXconv : Convex ℝ X := convex_feasibleSet a b
  let pk := euclideanProj X xkStar
  have hqg_F : (μ / 2) * ‖xStar - xkStar‖ ^ 2 ≤
      f xStar - f xkStar + γ * avgHuberPenalty δ a b xStar -
        γ * avgHuberPenalty δ a b xkStar := by
    have hqg := strongConvexOn_optimal_quadratic_growth
      (strongConvexOn_penalizedObj hf hγ hδ a b) hμ convex_univ hxkStar (Set.mem_univ xStar)
    rw [penalizedObj_apply, penalizedObj_apply] at hqg; linarith
  obtain ⟨gStar, hgStar, hvi⟩ := exists_mem_subdiff_optimal hconv hXconv hxStar
  have hfxStar_pk : f xStar - f pk ≤ -(μ / 2) * ‖xStar - pk‖ ^ 2 := by
    have hsc := strongConvexOn_subgrad_le hf hμ (u := pk) hgStar
    rw [norm_sub_rev pk xStar] at hsc; linarith [hvi pk (euclideanProj_mem hne hcl hXconv xkStar)]
  obtain ⟨gpk, hgpk⟩ := subdiff_nonempty hconv pk
  have hfpk_xk : f pk - f xkStar ≤
      -(μ / 2) * ‖pk - xkStar‖ ^ 2 + subgradNormSup f R * ‖pk - xkStar‖ := by
    have hsc := strongConvexOn_subgrad_le hf hμ (u := xkStar) hgpk
    have hneg : ⟪gpk, xkStar - pk⟫_ℝ = -⟪gpk, pk - xkStar⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    rw [norm_sub_rev xkStar pk, hneg] at hsc
    have hcs : ⟪gpk, pk - xkStar⟫_ℝ ≤ subgradNormSup f R * ‖pk - xkStar‖ :=
      (real_inner_le_norm gpk (pk - xkStar)).trans
        (mul_le_mul_of_nonneg_right (norm_le_subgradNormSup hconv hR hgpk) (norm_nonneg _))
    linarith
  have hH_upp : γ * avgHuberPenalty δ a b xStar ≤ γ * δ / (4 * minConstraintNorm a) := by
    have h := mul_le_mul_of_nonneg_left
      (avgHuberPenalty_le_of_mem_feasibleSet hδ ha hxStar_mem) hγ
    rwa [← mul_div_assoc] at h
  have hH_low : (γ / ((m : ℝ) * β)) * Metric.infDist xkStar X ≤
      γ * avgHuberPenalty δ a b xkStar := by
    have h := mul_le_mul_of_nonneg_left
      (infDist_div_le_avgHuberPenalty hδ hβ_pos ha b hβ xkStar) hγ
    rwa [mul_div_assoc', mul_div_right_comm] at h
  rw [norm_euclideanProj_sub_eq_infDist hne hcl hXconv xkStar] at hfpk_xk
  change (μ / 2) * ‖xStar - xkStar‖ ^ 2 + (μ / 2) * ‖xStar - pk‖ ^ 2 +
      (μ / 2) * (Metric.infDist xkStar X) ^ 2 +
      (γ / ((m : ℝ) * β) - subgradNormSup f R) * Metric.infDist xkStar X ≤
    γ * δ / (4 * minConstraintNorm a)
  linarith

/-- Unified $\mu \ge 0$ penalized optimality relation along time-varying sequences $\gamma_k > 0$,
$\delta_k > 0$ with $\gamma_k \delta_k \le c$: assuming bounded lower-level sets when $\mu = 0$
(derived automatically when $\mu > 0$), both $X^*$ and every $X_k^*$ ($k \ge 1$) are nonempty, and
there exists a uniform projection radius $R > 0$ such that the sharp quadratic-distance inequality
holds with $L = \mathrm{subgradNormSup}\,f\,R$ for all $k \ge 1$, $x^* \in X^*$, and
$x_k^* \in X_k^*$. -/
theorem prop_sols {n m : ℕ} [NeZero m] {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ) (hμ0 : μ = 0 → BoundedSublevels f)
    {γ δ : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 < γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    {c : ℝ} (hγδ : ∀ k, 1 ≤ k → γ k * δ k ≤ c)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty) {β : ℝ} (hβ_pos : 0 < β)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i)) :
    let X := feasibleSet a b
    (optimalSet f X).Nonempty ∧
      (∀ k, 1 ≤ k → (optimalSet (penalizedObj f (γ k) (δ k) a b) Set.univ).Nonempty) ∧
      ∃ R > 0, ∀ k, 1 ≤ k → ∀ xStar ∈ optimalSet f X,
        ∀ xkStar ∈ optimalSet (penalizedObj f (γ k) (δ k) a b) Set.univ,
          ‖euclideanProj X xkStar‖ ≤ R ∧
            (μ / 2) * ‖xStar - xkStar‖ ^ 2 + (μ / 2) * ‖xStar - euclideanProj X xkStar‖ ^ 2 +
                (μ / 2) * (Metric.infDist xkStar X) ^ 2 +
                (γ k / ((m : ℝ) * β) - subgradNormSup f R) * Metric.infDist xkStar X ≤
              γ k * δ k / (4 * minConstraintNorm a) := by
  intro X
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn_univ hf hμ
  have hcont : Continuous f := continuous_of_convexOn_univ hconv
  have hbdd : BoundedSublevels f :=
    hμ.eq_or_lt.elim (fun hzero ↦ hμ0 hzero.symm) (strongConvexOn_boundedSublevels hf)
  obtain ⟨xHat, hxHat⟩ := hne
  obtain ⟨_, _, R, hR_pos, hproj, _⟩ := rem_sgd_bound hconv hbdd hγ hδ hγδ ha hxHat
  refine ⟨(isCompact_and_nonempty_optimalSet hcont hbdd ⟨xHat, hxHat⟩ (isClosed_feasibleSet a b)).2,
    fun k hk ↦ ((lem_solsbded hcont hbdd hγ hδ hγδ ha hxHat).1 k hk).2.1,
    R, hR_pos, fun k hk xStar hxStar xkStar hxkStar ↦ ?_⟩
  have hR_k : ‖euclideanProj X xkStar‖ ≤ R := (hproj k hk xkStar hxkStar).2
  exact ⟨hR_k, prop_sols_pointwise hf hμ (hγ k hk).le (hδ k hk).le ha hβ_pos hβ hxStar hxkStar hR_k⟩

/-- Improved $O(\delta_k)$ feasibility convergence rate for $\mu$-strongly convex ($\mu \ge 0$)
objectives when either $\gamma_k \to \infty$ or $\gamma_k$ is eventually equal to a fixed penalty
$\gamma_0$ satisfying $\mathrm{subgradNormSup}\,f\,R < \gamma_0 / (m\beta)$; if additionally
$\delta_k \to 0$, then $\mathrm{dist}(x_k^*, X) \to 0$. -/
theorem prop_sols_infDist_isBigO_delta {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    {γ δ : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 < γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    {β : ℝ} (hβ_pos : 0 < β)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optimalSet f (feasibleSet a b))
    {xkStar : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxkStar : ∀ k, 1 ≤ k → xkStar k ∈ optimalSet (penalizedObj f (γ k) (δ k) a b) Set.univ)
    {R : ℝ} (hR : ∀ k, 1 ≤ k → ‖euclideanProj (feasibleSet a b) (xkStar k)‖ ≤ R)
    (hγ_asymp : Tendsto γ atTop atTop ∨
      ∃ γ₀, (∀ᶠ k in atTop, γ k = γ₀) ∧ subgradNormSup f R < γ₀ / ((m : ℝ) * β)) :
    let X := feasibleSet a b
    (fun k ↦ Metric.infDist (xkStar k) X) =O[atTop] δ ∧
      (Tendsto δ atTop (𝓝 0) → Tendsto (fun k ↦ Metric.infDist (xkStar k) X) atTop (𝓝 0)) := by
  intro X
  have hmβ_pos : 0 < (m : ℝ) * β := mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) hβ_pos
  have hα_pos : 0 < minConstraintNorm a := minConstraintNorm_pos ha
  let L := subgradNormSup f R
  have hlin_bound : ∀ k, 1 ≤ k →
      (γ k / ((m : ℝ) * β) - L) * Metric.infDist (xkStar k) X ≤
        γ k * δ k / (4 * minConstraintNorm a) := by
    intro k hk
    have hpt := prop_sols_pointwise hf hμ (hγ k hk).le (hδ k hk).le ha hβ_pos hβ hxStar
      (hxkStar k hk) (hR k hk)
    have hq1 : 0 ≤ (μ / 2) * ‖xStar - xkStar k‖ ^ 2 := by positivity
    have hq2 : 0 ≤ (μ / 2) * ‖xStar - euclideanProj X (xkStar k)‖ ^ 2 := by positivity
    have hq3 : 0 ≤ (μ / 2) * (Metric.infDist (xkStar k) X) ^ 2 := by positivity
    linarith
  have hexists_C : ∃ C ≥ 0, ∀ᶠ k in atTop, Metric.infDist (xkStar k) X ≤ C * δ k := by
    rcases hγ_asymp with hγ_top | ⟨γ₀, hγ_eq, hL_lt⟩
    · refine ⟨(m : ℝ) * β / (2 * minConstraintNorm a), by positivity, ?_⟩
      filter_upwards [eventually_ge_atTop 1,
        hγ_top.eventually_ge_atTop (2 * ((m : ℝ) * β) * max L 0)] with k hk hlarge
      have hγk := hγ k hk
      have hL_le : L ≤ γ k / (2 * ((m : ℝ) * β)) := by
        rw [le_div_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_left (le_max_left L 0)
          (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) * β))
        linarith
      have hcoef : γ k / (2 * ((m : ℝ) * β)) ≤ γ k / ((m : ℝ) * β) - L := by
        have hhalf : γ k / ((m : ℝ) * β) - γ k / (2 * ((m : ℝ) * β)) =
            γ k / (2 * ((m : ℝ) * β)) := by ring
        linarith
      have hstep :=
        (mul_le_mul_of_nonneg_right hcoef Metric.infDist_nonneg).trans (hlin_bound k hk)
      have hmul := mul_le_mul_of_nonneg_left hstep
        (div_pos (by positivity : (0 : ℝ) < 2 * ((m : ℝ) * β)) hγk).le
      have hleft : (2 * ((m : ℝ) * β) / γ k) *
          ((γ k / (2 * ((m : ℝ) * β))) * Metric.infDist (xkStar k) X) =
          Metric.infDist (xkStar k) X := by
        field_simp [hγk.ne', Nat.cast_ne_zero.mpr (NeZero.ne m), hβ_pos.ne']
      have hright : (2 * ((m : ℝ) * β) / γ k) * (γ k * δ k / (4 * minConstraintNorm a)) =
          ((m : ℝ) * β / (2 * minConstraintNorm a)) * δ k := by
        field_simp [hγk.ne', hα_pos.ne']; ring
      linarith
    · let η := γ₀ / ((m : ℝ) * β) - L
      have hη_pos : 0 < η := sub_pos.mpr hL_lt
      obtain ⟨k₀, hk₀_ge, hk₀_eq⟩ := ((eventually_ge_atTop 1).and hγ_eq).exists
      have hγ₀_pos : 0 < γ₀ := hk₀_eq ▸ hγ k₀ hk₀_ge
      refine ⟨γ₀ / (4 * minConstraintNorm a * η), by positivity, ?_⟩
      filter_upwards [eventually_ge_atTop 1, hγ_eq] with k hk hkeq
      have hstep : η * Metric.infDist (xkStar k) X ≤ γ₀ * δ k / (4 * minConstraintNorm a) := by
        simpa only [hkeq, η] using hlin_bound k hk
      rw [← le_div_iff₀' hη_pos] at hstep
      exact hstep.trans_eq (by field_simp [hα_pos.ne', hη_pos.ne'])
  obtain ⟨C, _, hevC⟩ := hexists_C
  refine ⟨IsBigO.of_bound C ?_, fun hδ_zero ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hevC] with k hk hle
    rw [Real.norm_of_nonneg Metric.infDist_nonneg, Real.norm_of_nonneg (hδ k hk).le]; exact hle
  · have hrhs : Tendsto (fun k ↦ C * δ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ_zero.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) hevC

/-- Squared-distance bound and optimal-solution convergence for $\mu$-strongly convex objectives
with $\mu > 0$: if either $\gamma_k \to \infty$ or eventually
$\mathrm{subgradNormSup}\,f\,R \le \gamma_k / (m\beta)$, then eventually
$\|x^* - x_k^*\|^2 \le \gamma_k \delta_k / (2\mu\alpha_{\min})$, hence
$\|x^* - x_k^*\|^2 = O(\gamma_k \delta_k)$, and $\gamma_k \delta_k \to 0$ implies
$x_k^* \to x^*$. -/
theorem prop_sols_norm_sub_sq_isBigO {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ} (hf : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    {γ δ : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 < γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a i ≠ 0) {b : Fin m → ℝ}
    {β : ℝ} (hβ_pos : 0 < β)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optimalSet f (feasibleSet a b))
    {xkStar : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxkStar : ∀ k, 1 ≤ k → xkStar k ∈ optimalSet (penalizedObj f (γ k) (δ k) a b) Set.univ)
    {R : ℝ} (hR : ∀ k, 1 ≤ k → ‖euclideanProj (feasibleSet a b) (xkStar k)‖ ≤ R)
    (hγ_cond : Tendsto γ atTop atTop ∨
      ∀ᶠ k in atTop, subgradNormSup f R ≤ γ k / ((m : ℝ) * β)) :
    (∀ᶠ k in atTop, ‖xStar - xkStar k‖ ^ 2 ≤ (γ k * δ k) / (2 * μ * minConstraintNorm a)) ∧
      ((fun k ↦ ‖xStar - xkStar k‖ ^ 2) =O[atTop] (fun k ↦ γ k * δ k)) ∧
      (Tendsto (fun k ↦ γ k * δ k) atTop (𝓝 0) → Tendsto xkStar atTop (𝓝 xStar)) := by
  have hmβ_pos : 0 < (m : ℝ) * β := mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) hβ_pos
  have hα_pos : 0 < minConstraintNorm a := minConstraintNorm_pos ha
  have hev_ge : ∀ᶠ k in atTop, subgradNormSup f R ≤ γ k / ((m : ℝ) * β) := by
    rcases hγ_cond with hγ_top | hev
    · filter_upwards [hγ_top.eventually_ge_atTop (((m : ℝ) * β) * subgradNormSup f R)] with k hk
      rwa [le_div_iff₀ hmβ_pos, mul_comm]
    · exact hev
  have hev_sq : ∀ᶠ k in atTop,
      ‖xStar - xkStar k‖ ^ 2 ≤ (γ k * δ k) / (2 * μ * minConstraintNorm a) := by
    filter_upwards [eventually_ge_atTop 1, hev_ge] with k hk hge
    have hpt := prop_sols_pointwise hf hμ.le (hγ k hk).le (hδ k hk).le ha hβ_pos hβ hxStar
      (hxkStar k hk) (hR k hk)
    let X := feasibleSet a b
    have hq2 : 0 ≤ (μ / 2) * ‖xStar - euclideanProj X (xkStar k)‖ ^ 2 := by positivity
    have hq3 : 0 ≤ (μ / 2) * (Metric.infDist (xkStar k) X) ^ 2 := by positivity
    have hlin : 0 ≤ (γ k / ((m : ℝ) * β) - subgradNormSup f R) * Metric.infDist (xkStar k) X :=
      mul_nonneg (sub_nonneg.mpr hge) Metric.infDist_nonneg
    have hhalf_sq : (μ / 2) * ‖xStar - xkStar k‖ ^ 2 ≤ γ k * δ k / (4 * minConstraintNorm a) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf_sq (div_pos (by norm_num : (0 : ℝ) < 2) hμ).le
    have hleft : (2 / μ) * ((μ / 2) * ‖xStar - xkStar k‖ ^ 2) = ‖xStar - xkStar k‖ ^ 2 := by
      field_simp [hμ.ne']
    have hright : (2 / μ) * (γ k * δ k / (4 * minConstraintNorm a)) =
        (γ k * δ k) / (2 * μ * minConstraintNorm a) := by field_simp [hμ.ne', hα_pos.ne']; ring
    linarith
  have hbigO : (fun k ↦ ‖xStar - xkStar k‖ ^ 2) =O[atTop] (fun k ↦ γ k * δ k) := by
    refine IsBigO.of_bound ((2 * μ * minConstraintNorm a)⁻¹) ?_
    filter_upwards [eventually_ge_atTop 1, hev_sq] with k hk hsq
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_pos (hγ k hk) (hδ k hk)).le]
    simpa only [inv_mul_eq_div] using hsq
  refine ⟨hev_sq, hbigO, fun hprod_zero ↦ ?_⟩
  have hrhs : Tendsto (fun k ↦ (γ k * δ k) / (2 * μ * minConstraintNorm a)) atTop (𝓝 0) := by
    simpa only [zero_div] using hprod_zero.div_const (2 * μ * minConstraintNorm a)
  have hsq_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hev_sq
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖xStar - xkStar k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_iff_dist_tendsto_zero.mpr
    (hsqrt.congr fun k ↦ by rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev, dist_eq_norm])

/-! ### 4. Counterexample to the un-squared linear distance display -/

private lemma inner_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin1]; ring

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| :=
  (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp (by rw [norm_sq_fin1, sq_abs])

private lemma add_apply_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : (x + y) 0 = x 0 + y 0 := rfl
private lemma sub_apply_fin1 (x y : EuclideanSpace ℝ (Fin 1)) : (x - y) 0 = x 0 - y 0 := rfl
private lemma zero_apply_fin1 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
private lemma single_apply_fin1 (t : ℝ) :
    (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)) 0 = t := by simp

private lemma eq_of_apply_zero_eq {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

private lemma subgradNormSup_quad1d :
    subgradNormSup (fun x : EuclideanSpace ℝ (Fin 1) ↦ 5 * (x 0 - 1 / 4) ^ 2) (1 / 5) =
      9 / 2 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 5 * (x 0 - 1 / 4) ^ 2
  rw [subgradNormSup_def]
  apply IsGreatest.csSup_eq
  refine ⟨⟨EuclideanSpace.single 0 (-1 / 5), ?_, EuclideanSpace.single 0 (-9 / 2), ?_, ?_⟩, ?_⟩
  · rw [norm_fin1, single_apply_fin1]; norm_num
  · rw [mem_subdiff_iff]; intro y; dsimp only [f]
    rw [inner_fin1, sub_apply_fin1, single_apply_fin1, single_apply_fin1]
    nlinarith [sq_nonneg (y 0 + 1 / 5)]
  · rw [norm_fin1, single_apply_fin1]; norm_num
  · rintro r ⟨x, hx_norm, g, hg, rfl⟩
    rw [norm_fin1, abs_le] at hx_norm
    let d : ℝ := g 0 - 10 * (x 0 - 1 / 4)
    have hd_ineq := mem_subdiff_iff.mp hg (x + EuclideanSpace.single 0 (d / 10))
    rw [add_sub_cancel_left, inner_fin1, single_apply_fin1] at hd_ineq
    dsimp only [f] at hd_ineq; rw [add_apply_fin1, single_apply_fin1] at hd_ineq
    have hd_sq_le : d ^ 2 ≤ 0 := by
      have hg_split : g 0 = d + 10 * (x 0 - 1 / 4) := by dsimp only [d]; ring
      rw [hg_split] at hd_ineq
      have hid : 5 * (x 0 + d / 10 - 1 / 4) ^ 2 -
          (5 * (x 0 - 1 / 4) ^ 2 + (d + 10 * (x 0 - 1 / 4)) * (d / 10)) = -(d ^ 2) / 20 := by ring
      linarith
    have hg0 : g 0 = 10 * (x 0 - 1 / 4) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hd_sq_le (sq_nonneg d)))
    rw [norm_fin1, hg0, abs_le]
    exact ⟨by linarith [hx_norm.1], by linarith [hx_norm.2]⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` ($n = 1$, $m = 1$) showing that the un-squared
linear term $(\mu / 2)\,\mathrm{dist}(x_k^*, X)$ in the displayed inequality of `\label{prop-sols}`
is false under all standing and local assumptions: for $a_0 = e_0$, $b_0 = 0$,
$f(x) = 5(x_0 - 1/4)^2$ ($\mu = 10 > 0$), $\gamma_k = 1$, $\delta_k = 1/100$, $c = 1/100$, and
$R = 1/5$, we have $x^* = 0$, $X_k^* = \{3/20\}$, $\Pi_X[x_k^*] = 0$,
$\mathrm{subgradNormSup}\,f\,(1/5) = 9/2$, and $\mathrm{dist}(x_k^*, X) = 3/20$, while for every
Hoffman constant $\beta > 0$ on $(a, b)$ the un-repaired left-hand side exceeds $3/16 > 1/400 =
\gamma_k \delta_k / (4\alpha_{\min})$. -/
theorem prop_sols_verbatim_counterexample :
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let b : Fin 1 → ℝ := fun _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 5 * (x 0 - 1 / 4) ^ 2
    let γ : ℕ → ℝ := fun _ ↦ 1
    let δ : ℕ → ℝ := fun _ ↦ 1 / 100
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let xkStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (3 / 20)
    let X := feasibleSet a b
    StrongConvexOn Set.univ 10 f ∧
      (∀ i, a i ≠ 0) ∧ minConstraintNorm a = 1 ∧
      (∀ k, 1 ≤ k → 0 < γ k ∧ 0 < δ k ∧ γ k * δ k ≤ 1 / 100) ∧
      xStar ∈ optimalSet f X ∧
      xkStar ∈ optimalSet (penalizedObj f 1 (1 / 100) a b) Set.univ ∧
      (∀ z ∈ optimalSet (penalizedObj f 1 (1 / 100) a b) Set.univ,
        ‖z‖ ≤ 1 / 5 ∧ ‖euclideanProj X z‖ ≤ 1 / 5) ∧
      euclideanProj X xkStar = 0 ∧ subgradNormSup f (1 / 5) = 9 / 2 ∧
      Metric.infDist xkStar X = 3 / 20 ∧
      ∀ β > 0,
        (∀ z, Metric.infDist z X ≤ β * ∑ i : Fin 1, Metric.infDist z (constraintSet a b i)) →
        1 ≤ β ∧
          (3 / 16 : ℝ) <
            (10 / 2) * ‖xStar - xkStar‖ ^ 2 + (10 / 2) * ‖xStar - euclideanProj X xkStar‖ ^ 2 +
              (10 / 2 + 1 / ((1 : ℝ) * β) - subgradNormSup f (1 / 5)) * Metric.infDist xkStar X ∧
          ¬ ((10 / 2) * ‖xStar - xkStar‖ ^ 2 + (10 / 2) * ‖xStar - euclideanProj X xkStar‖ ^ 2 +
              (10 / 2 + 1 / ((1 : ℝ) * β) - subgradNormSup f (1 / 5)) * Metric.infDist xkStar X ≤
            γ 1 * δ 1 / (4 * minConstraintNorm a)) := by
  intro a b f γ δ xStar xkStar X
  have ha0_apply : (a 0) 0 = 1 := single_apply_fin1 1
  have ha0_norm : ‖a 0‖ = 1 := by rw [norm_fin1, ha0_apply]; norm_num
  have ha_ne : ∀ i : Fin 1, a i ≠ 0 := fun i ↦ by
    fin_cases i; intro h0; rw [h0, norm_zero] at ha0_norm; norm_num at ha0_norm
  have hmin_norm : minConstraintNorm a = 1 := le_antisymm
    ((minConstraintNorm_le a 0).trans_eq ha0_norm)
    ((minConstraintNorm_def a).symm ▸ (Finset.le_inf'_iff _ _).mpr fun i _ ↦ by
      fin_cases i; exact ha0_norm.ge)
  have hX_mem : ∀ z : EuclideanSpace ℝ (Fin 1), z ∈ X ↔ z 0 ≤ 0 := fun z ↦ by
    rw [mem_feasibleSet_iff, Fin.forall_fin_one, inner_fin1, ha0_apply]; simp [b]
  have hsc : StrongConvexOn Set.univ 10 f := by
    refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
    have hxy : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 := by rw [norm_sq_fin1, sub_apply_fin1]
    have hcomb : (u • x + v • y) 0 = u * x 0 + v * y 0 := by simp
    simp only [f, hcomb, hxy, smul_eq_mul]
    have hid : u * (5 * (x 0 - 1 / 4) ^ 2) + v * (5 * (y 0 - 1 / 4) ^ 2) -
        u * v * (10 / 2 * (x 0 - y 0) ^ 2) -
        5 * (u * x 0 + v * y 0 - (u + v) * (1 / 4)) ^ 2 =
        5 * (1 - (u + v)) * (u * (x 0 - 1 / 4) ^ 2 + v * (y 0 - 1 / 4) ^ 2) := by ring
    rw [huv] at hid; linarith
  have hxStar_mem : xStar ∈ X := (hX_mem xStar).mpr le_rfl
  have hxStar_opt : xStar ∈ optimalSet f X := mem_optimalSet_iff.mpr ⟨hxStar_mem, fun y hy ↦ by
    have hy0 : y 0 ≤ 0 := (hX_mem y).mp hy
    change 5 * ((0 : ℝ) - 1 / 4) ^ 2 ≤ 5 * (y 0 - 1 / 4) ^ 2; nlinarith⟩
  have hxk_apply : xkStar 0 = 3 / 20 := single_apply_fin1 (3 / 20)
  have hFk_xk : penalizedObj f 1 (1 / 100) a b xkStar = 1 / 5 := by
    rw [penalizedObj_apply, avgHuberPenalty_apply, Fin.sum_univ_one, huberPenalty_eq_scalarHuber,
      inner_fin1, ha0_apply, hxk_apply, ha0_norm,
      scalarHuber_of_gt (by norm_num) (by simp [b]; norm_num)]
    simp only [f, hxk_apply, b]; norm_num
  have hFk_lower : ∀ y : EuclideanSpace ℝ (Fin 1),
      5 * (y 0 - 3 / 20) ^ 2 + 1 / 5 ≤ penalizedObj f 1 (1 / 100) a b y := fun y ↦ by
    rw [penalizedObj_apply, avgHuberPenalty_apply, Fin.sum_univ_one, huberPenalty_eq_scalarHuber,
      inner_fin1, ha0_apply, ha0_norm]
    have hsh := le_scalarHuber (by norm_num : (0 : ℝ) ≤ 1 / 100) (1 * y 0 - b 0)
    simp only [f, b] at hsh ⊢; linarith [sq_nonneg (y 0 - 3 / 20)]
  have hxk_opt : xkStar ∈ optimalSet (penalizedObj f 1 (1 / 100) a b) Set.univ :=
    mem_optimalSet_iff.mpr ⟨trivial, fun y _ ↦ by
      rw [hFk_xk]; linarith [hFk_lower y, sq_nonneg (y 0 - 3 / 20)]⟩
  have hXk_eq : ∀ z ∈ optimalSet (penalizedObj f 1 (1 / 100) a b) Set.univ, z = xkStar := by
    intro z hz
    have hle := ((mem_optimalSet_iff.mp hz).2 xkStar trivial).trans_eq hFk_xk
    have hsq : (z 0 - 3 / 20) ^ 2 ≤ 0 := by linarith [hFk_lower z]
    apply eq_of_apply_zero_eq
    rw [hxk_apply]; linarith [sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))]
  have hX_eq_half : X = Optimization.halfspace (a 0) 0 := by
    ext z; rw [hX_mem, Optimization.mem_halfspace_iff, inner_fin1, ha0_apply]; ring_nf
  have hdist_xk : Metric.infDist xkStar X = 3 / 20 := by
    rw [hX_eq_half, Optimization.infDist_halfspace_eq (ha_ne 0) 0 xkStar, inner_fin1, ha0_apply,
      hxk_apply, ha0_norm]; norm_num
  have hproj_xk : euclideanProj X xkStar = 0 := by
    let p := euclideanProj X xkStar
    have hp0_le : p 0 ≤ 0 := (hX_mem p).mp
      (euclideanProj_mem ⟨xStar, hxStar_mem⟩ (isClosed_feasibleSet a b) (convex_feasibleSet a b)
        xkStar)
    have hnorm_eq : ‖xkStar - p‖ = 3 / 20 :=
      (norm_sub_euclideanProj_eq_infDist ⟨xStar, hxStar_mem⟩ (isClosed_feasibleSet a b)
        (convex_feasibleSet a b) xkStar).trans hdist_xk
    rw [norm_fin1, sub_apply_fin1, hxk_apply, abs_of_pos (by linarith)] at hnorm_eq
    apply eq_of_apply_zero_eq; rw [zero_apply_fin1]; linarith
  have hXk_bounds : ∀ z ∈ optimalSet (penalizedObj f 1 (1 / 100) a b) Set.univ,
      ‖z‖ ≤ 1 / 5 ∧ ‖euclideanProj X z‖ ≤ 1 / 5 := fun z hz ↦ by
    rw [hXk_eq z hz, hproj_xk, norm_fin1, hxk_apply, norm_zero]; exact ⟨by norm_num, by norm_num⟩
  have hL_eq : subgradNormSup f (1 / 5) = 9 / 2 := subgradNormSup_quad1d
  refine ⟨hsc, ha_ne, hmin_norm, fun _ _ ↦ by dsimp only [γ, δ]; norm_num, hxStar_opt, hxk_opt,
    hXk_bounds, hproj_xk, hL_eq, hdist_xk, fun β hβ_pos hβ_bound ↦ ?_⟩
  have hβ_ge_one : 1 ≤ β := by
    have hb_xk := hβ_bound xkStar
    rw [Fin.sum_univ_one, constraintSet_eq_halfspace, ← hX_eq_half, hdist_xk] at hb_xk; linarith
  have hnorm_diff : ‖xStar - xkStar‖ ^ 2 = 9 / 400 := by
    rw [norm_sq_fin1, sub_apply_fin1]; dsimp only [xStar]; rw [zero_apply_fin1, hxk_apply]; norm_num
  have hnorm_proj : ‖xStar - euclideanProj X xkStar‖ ^ 2 = 0 := by rw [hproj_xk]; simp [xStar]
  have hlhs_gt : (3 / 16 : ℝ) <
      (10 / 2) * ‖xStar - xkStar‖ ^ 2 + (10 / 2) * ‖xStar - euclideanProj X xkStar‖ ^ 2 +
        (10 / 2 + 1 / ((1 : ℝ) * β) - subgradNormSup f (1 / 5)) * Metric.infDist xkStar X := by
    rw [hnorm_diff, hnorm_proj, hL_eq, hdist_xk]
    have hinv_pos : 0 < 1 / ((1 : ℝ) * β) := by positivity
    linarith
  have hrhs_eq : γ 1 * δ 1 / (4 * minConstraintNorm a) = 1 / 400 := by
    rw [hmin_norm]; simp [γ, δ]; norm_num
  exact ⟨hβ_ge_one, hlhs_gt, by rw [hrhs_eq]; linarith⟩

end Papers.arxiv_2311_00874
