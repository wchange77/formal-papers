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

public import Papers.arxiv_2311_00874.Algorithm

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Preliminary Iterate and Conditional Expectation Lyapunov Bounds

This module establishes the deterministic and conditional expectation iterate bounds for the random
incremental penalty subgradient method on `EuclideanSpace ℝ (Fin n)` under standard Lean axioms:

1. **Basic deterministic iterate inequality** (`lem_basic_iter_step`, `lem_basic_iter`):
   one-step and trajectory Lyapunov estimates for $\mu$-strongly convex objectives ($\mu \ge 0$).
2. **Linear-growth optimal-distance recursion** (`exists_optimalSet_subgrad_bound`, `lem_key`):
   common norm bound $B > 0$ over $X^*$ and $\partial f(X^*)$, and the $\rho$-blended deterministic
   iterate inequality under `ConvexBoundedSublevels` and `LinearSubgradGrowth`.
3. **Bounded-subgradient projection sandwich and conditional expectation Lyapunov bound**
   (`BoundedIterSubgrad`, `sub_proj_fvalues_bounds`, `lem_basic_iter_fvalues`,
   `lem_key_improved`): almost-sure objective-value bounds between $x_k$ and $\Pi_X[x_k]$ and the
   $\eta$-blended conditional expectation recursion.

## Main declarations

- `Papers.arxiv_2311_00874.lem_basic_iter_step`, `Papers.arxiv_2311_00874.lem_basic_iter`:
  basic deterministic iterate bound.
- `Papers.arxiv_2311_00874.exists_optimalSet_subgrad_bound`, `Papers.arxiv_2311_00874.lem_key`:
  optimal-set subgradient bound and $\rho$-blended deterministic iterate inequality.
- `Papers.arxiv_2311_00874.BoundedIterSubgrad`,
  `Papers.arxiv_2311_00874.lem_basic_iter_fvalues`,
  `Papers.arxiv_2311_00874.lem_key_improved`: iterate/projection subgradient norm condition,
  projection objective-value sandwich, and conditional expectation Lyapunov inequality.

## Source correspondence

Corresponds to `final_revised2.tex` (`arXiv:2311.00874v1`):
- Preliminary deterministic iterate bounds (Lemma 5 and Lemma 6):
  `lem_basic_iter_step`, `lem_basic_iter`, `exists_optimalSet_subgrad_bound`, `lem_key`.
- Subgradient bound condition and conditional expectation Lyapunov estimates
  (Section 4.3, Lemma 10, and Lemma 11):
  `BoundedIterSubgrad`, `sub_proj_fvalues_bounds`, `lem_basic_iter_fvalues`, `lem_key_improved`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2311_00874

/-- One-step deterministic inequality underlying `lem-basic-iter`: for any $\mu$-strongly convex
$f$ ($\mu \ge 0$), $\gamma \ge 0$, $\delta > 0$, $s \ge 0$, nonzero constraint normals $a_i \ne 0$,
and feasible point $y \in X$,
$\|x^+ - y\|^2 \le (1 - \mu s)\|x - y\|^2 + 2 s (f(y) - f(x)) +
s \gamma \delta / (2 \alpha_{\min}) - 2 s \gamma \mathrm{dist}(x, X_i) +
s^2 (\|g_x\| + \gamma)^2$. -/
theorem lem_basic_iter_step {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ∀ z, g z ∈ subdiff f z)
    {γ δ s : ℝ} (hγ : 0 ≤ γ) (hδ : 0 < δ) (hs : 0 ≤ s)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ j, a j ≠ 0) {b : Fin m → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ feasibleSet a b)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ‖incrementalPenaltyStep g γ δ s a b x i - y‖ ^ 2 ≤
      (1 - μ * s) * ‖x - y‖ ^ 2 + 2 * s * (f y - f x) +
        (s * γ * δ) / (2 * minConstraintNorm a) -
        2 * s * γ * Metric.infDist x (constraintSet a b i) +
        s ^ 2 * (‖g x‖ + γ) ^ 2 := by
  let dir := g x + γ • huberPenaltyGrad δ (a i) (b i) x
  have hdiff : incrementalPenaltyStep g γ δ s a b x i - y = (x - y) - s • dir := by
    rw [incrementalPenaltyStep_apply]; abel
  have hnorm_sq : ‖(x - y) - s • dir‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * s * ⟪dir, x - y⟫_ℝ + s ^ 2 * ‖dir‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs, mul_pow, inner_smul_right,
      real_inner_comm (x - y) dir]; ring
  have hinner_split : ⟪dir, x - y⟫_ℝ =
      ⟪g x, x - y⟫_ℝ + γ * ⟪huberPenaltyGrad δ (a i) (b i) x, x - y⟫_ℝ := by
    simp only [dir, inner_add_left, real_inner_smul_left]
  have hsc : f x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y :=
    strongConvexOn_subgrad_le hf hμ (hg x)
  have hsc' : -⟪g x, x - y⟫_ℝ ≤ f y - f x - (μ / 2) * ‖x - y‖ ^ 2 := by
    have hneg : ⟪g x, y - x⟫_ℝ = -⟪g x, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    rw [norm_sub_rev y x, hneg] at hsc; linarith
  have hh_conv : -⟪huberPenaltyGrad δ (a i) (b i) x, x - y⟫_ℝ ≤
      huberPenalty δ (a i) (b i) y - huberPenalty δ (a i) (b i) x := by
    linarith [huberPenalty_sub_le_inner_grad hδ (a i) (b i) x y]
  have hy_le : ⟪a i, y⟫_ℝ ≤ b i := sub_nonpos.mp (mem_feasibleSet_iff.mp hy i)
  have hhy : huberPenalty δ (a i) (b i) y ≤ δ / (4 * minConstraintNorm a) :=
    (huberPenalty_le_of_inner_le hδ.le hy_le).trans
      (div_le_div_of_nonneg_left hδ.le (mul_pos (by norm_num) (minConstraintNorm_pos ha))
        (mul_le_mul_of_nonneg_left (minConstraintNorm_le a i) (by norm_num)))
  have hhx : Metric.infDist x (constraintSet a b i) ≤ huberPenalty δ (a i) (b i) x := by
    rw [constraintSet_def]
    exact infDist_halfspace_le_huberPenalty hδ.le (ha i) (b i) x
  have hdir_norm : ‖dir‖ ≤ ‖g x‖ + γ := by
    calc ‖g x + γ • huberPenaltyGrad δ (a i) (b i) x‖
      _ ≤ ‖g x‖ + ‖γ • huberPenaltyGrad δ (a i) (b i) x‖ := norm_add_le _ _
      _ = ‖g x‖ + γ * ‖huberPenaltyGrad δ (a i) (b i) x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hγ]
      _ ≤ ‖g x‖ + γ * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_huberPenaltyGrad_le_one hδ _ _ _) hγ)
      _ = ‖g x‖ + γ := by ring
  have hdir_sq : ‖dir‖ ^ 2 ≤ (‖g x‖ + γ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg dir) hdir_norm 2
  have hterm_f := mul_le_mul_of_nonneg_left hsc' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs)
  have hterm_h := mul_le_mul_of_nonneg_left
    (by linarith : -⟪huberPenaltyGrad δ (a i) (b i) x, x - y⟫_ℝ ≤
      δ / (4 * minConstraintNorm a) - Metric.infDist x (constraintSet a b i))
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs) hγ)
  have hterm_sq := mul_le_mul_of_nonneg_left hdir_sq (sq_nonneg s)
  have halg : 2 * s * γ * (δ / (4 * minConstraintNorm a)) =
      (s * γ * δ) / (2 * minConstraintNorm a) := by ring
  rw [hdiff, hnorm_sq, hinner_split]
  linarith

/-- Deterministic sequence form of `lem-basic-iter` along `incrementalPenaltyIter` for all
$k \ge 1$ and $y \in X$. -/
theorem lem_basic_iter {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ∀ z, g z ∈ subdiff f z)
    {γ δ s : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 ≤ γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    (hs : ∀ k, 1 ≤ k → 0 ≤ s k)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ j, a j ≠ 0) {b : Fin m → ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin m)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ feasibleSet a b) {k : ℕ} (hk : 1 ≤ k) :
    let x := incrementalPenaltyIter g γ δ s a b x₁ idx
    ‖x (k + 1) - y‖ ^ 2 ≤
      (1 - μ * s k) * ‖x k - y‖ ^ 2 + 2 * s k * (f y - f (x k)) +
        (s k * γ k * δ k) / (2 * minConstraintNorm a) -
        2 * s k * γ k * Metric.infDist (x k) (constraintSet a b (idx k)) +
        (s k) ^ 2 * (‖g (x k)‖ + γ k) ^ 2 := by
  intro x
  rw [show x (k + 1) = incrementalPenaltyStep g (γ k) (δ k) (s k) a b (x k) (idx k) from
    incrementalPenaltyIter_succ g γ δ s a b x₁ idx hk]
  exact lem_basic_iter_step hf hμ hg (hγ k hk) (hδ k hk) (hs k hk) ha hy (x k) (idx k)

/-- Under `ConvexBoundedSublevels f` and `LinearSubgradGrowth f M₁ M₂` on a nonempty feasible set
$X$, the optimal set $X^*$ is nonempty and admits a common finite positive bound $B > 0$ on both
$\|x^*\|$ and $\|g^*\|$ across all $x^* \in X^*$ and $g^* \in \partial f(x^*)$. -/
theorem exists_optimalSet_subgrad_bound {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexBoundedSublevels f) {M₁ M₂ : ℝ} (hgrowth : LinearSubgradGrowth f M₁ M₂)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty) :
    (optimalSet f (feasibleSet a b)).Nonempty ∧
      ∃ B > 0, (∀ xStar ∈ optimalSet f (feasibleSet a b), ‖xStar‖ ≤ B) ∧
        ∀ xStar ∈ optimalSet f (feasibleSet a b), ∀ gStar ∈ subdiff f xStar, ‖gStar‖ ≤ B := by
  rcases convexBoundedSublevels_iff.mp hf with ⟨hconv, hbdd⟩
  rcases linearSubgradGrowth_iff.mp hgrowth with ⟨hM₁, hM₂, hlin⟩
  obtain ⟨hcomp, hopt_ne⟩ := isCompact_and_nonempty_optimalSet
    (continuous_of_convexOn_univ hconv) hbdd hne (isClosed_feasibleSet a b)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R₀ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let B := max R₀ (M₁ * R₀ + M₂)
  refine ⟨hopt_ne, B, lt_of_lt_of_le hR₀_pos (le_max_left _ _), ?_, ?_⟩
  · intro xStar hxStar
    have hxR : ‖xStar‖ ≤ R := by simpa using hR hxStar
    exact hxR.trans ((le_max_left R 1).trans (le_max_left R₀ _))
  · intro xStar hxStar gStar hgStar
    have hxR₀ : ‖xStar‖ ≤ R₀ := (by simpa using hR hxStar : ‖xStar‖ ≤ R).trans (le_max_left R 1)
    calc ‖gStar‖ ≤ M₁ * ‖xStar‖ + M₂ := hlin xStar gStar hgStar
      _ ≤ M₁ * R₀ + M₂ := add_le_add_left (mul_le_mul_of_nonneg_left hxR₀ hM₁.le) M₂
      _ ≤ B := le_max_right R₀ _

private lemma sq_sum_four_le (u₁ u₂ u₃ u₄ : ℝ) :
    (u₁ + u₂ + u₃ + u₄) ^ 2 ≤ 4 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2) := by
  nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg (u₁ - u₃), sq_nonneg (u₁ - u₄),
    sq_nonneg (u₂ - u₃), sq_nonneg (u₂ - u₄), sq_nonneg (u₃ - u₄)]

/-- Key deterministic iterate inequality (`lem-key`): under `ConvexBoundedSublevels f` and
`LinearSubgradGrowth f M₁ M₂`, for every $x^* \in X^*$, $\rho \in [0, 1]$, and $k \ge 1$,
$\|x_{k+1} - x^*\|^2$ satisfies the convex-combination feasibility/optimality recursion with norm
bound $B$. -/
theorem lem_key {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexBoundedSublevels f)
    {M₁ M₂ : ℝ} (hgrowth : LinearSubgradGrowth f M₁ M₂)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ∀ z, g z ∈ subdiff f z)
    {γ δ s : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 < γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    (hs : ∀ k, 1 ≤ k → 0 < s k)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ j, a j ≠ 0) {b : Fin m → ℝ}
    {B : ℝ} (hB_opt : ∀ z ∈ optimalSet f (feasibleSet a b), ‖z‖ ≤ B)
    (hB_sub : ∀ z ∈ optimalSet f (feasibleSet a b), ∀ gz ∈ subdiff f z, ‖gz‖ ≤ B)
    (x₁ : EuclideanSpace ℝ (Fin n)) (idx : ℕ → Fin m)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ optimalSet f (feasibleSet a b))
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    let x := incrementalPenaltyIter g γ δ s a b x₁ idx
    let X := feasibleSet a b
    ‖x (k + 1) - xStar‖ ^ 2 ≤
      (1 + 4 * (s k) ^ 2 * M₁ ^ 2) * ‖x k - xStar‖ ^ 2 +
        2 * s k * ((1 - ρ) * B + ρ * (M₁ * B + M₂)) * Metric.infDist (x k) X +
        2 * s k * ρ * (optimalValue f X - f (euclideanProj X (x k))) +
        2 * s k * ρ * M₁ * ‖x k - xStar‖ * Metric.infDist (x k) X +
        (s k * γ k * δ k) / (2 * minConstraintNorm a) -
        2 * s k * γ k * Metric.infDist (x k) (constraintSet a b (idx k)) +
        4 * (s k) ^ 2 * (M₁ ^ 2 * B ^ 2 + M₂ ^ 2 + (γ k) ^ 2) := by
  intro x X
  rcases convexBoundedSublevels_iff.mp hf with ⟨hconv, _⟩
  rcases linearSubgradGrowth_iff.mp hgrowth with ⟨hM₁, hM₂, hlin⟩
  have hxStar_feas : xStar ∈ X := (mem_optimalSet_iff.mp hxStar).1
  have hne : X.Nonempty := ⟨xStar, hxStar_feas⟩
  have hcl : IsClosed X := isClosed_feasibleSet a b
  have hXconv : Convex ℝ X := convex_feasibleSet a b
  have hB_nonneg : 0 ≤ B := (norm_nonneg xStar).trans (hB_opt xStar hxStar)
  have hbase := lem_basic_iter (strongConvexOn_zero.mpr hconv) le_rfl hg
    (fun j hj ↦ (hγ j hj).le) hδ (fun j hj ↦ (hs j hj).le) ha x₁ idx hxStar_feas hk
  dsimp only [x] at hbase
  rw [zero_mul, sub_zero, one_mul, ← optimalValue_eq_of_mem_optimalSet hxStar] at hbase
  have hgnorm : ‖g (x k)‖ + γ k ≤ M₁ * ‖x k - xStar‖ + M₁ * B + M₂ + γ k := by
    have h1 := hlin (x k) (g (x k)) (hg (x k))
    have h2 : ‖x k‖ ≤ ‖x k - xStar‖ + B := calc
      ‖x k‖ = ‖(x k - xStar) + xStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖x k - xStar‖ + ‖xStar‖ := norm_add_le _ _
      _ ≤ ‖x k - xStar‖ + B := add_le_add le_rfl (hB_opt xStar hxStar)
    linarith [mul_le_mul_of_nonneg_left h2 hM₁.le]
  have hsq_term : (‖g (x k)‖ + γ k) ^ 2 ≤
      4 * M₁ ^ 2 * ‖x k - xStar‖ ^ 2 + 4 * (M₁ ^ 2 * B ^ 2 + M₂ ^ 2 + (γ k) ^ 2) := by
    have h1 : (‖g (x k)‖ + γ k) ^ 2 ≤ (M₁ * ‖x k - xStar‖ + M₁ * B + M₂ + γ k) ^ 2 :=
      pow_le_pow_left₀ (by linarith [norm_nonneg (g (x k)), hγ k hk]) hgnorm 2
    have h2 := sq_sum_four_le (M₁ * ‖x k - xStar‖) (M₁ * B) M₂ (γ k)
    linarith
  obtain ⟨gStar, hgStar, _, hlow⟩ :=
    exists_mem_subdiff_sub_optimalValue_ge hconv hne hcl hXconv hxStar
  have hway1 : optimalValue f X - f (x k) ≤ B * Metric.infDist (x k) X := by
    have h1 : optimalValue f X - f (x k) ≤ ‖gStar‖ * Metric.infDist (x k) X := by
      linarith [hlow (x k)]
    exact h1.trans (mul_le_mul_of_nonneg_right (hB_sub xStar hxStar gStar hgStar)
      Metric.infDist_nonneg)
  let px := euclideanProj X (x k)
  obtain ⟨gp, hgp⟩ := subdiff_nonempty hconv px
  have hway2 : optimalValue f X - f (x k) ≤
      (optimalValue f X - f px) + (M₁ * ‖x k - xStar‖ + M₁ * B + M₂) * Metric.infDist (x k) X := by
    have hsub : f px - f (x k) ≤ ‖gp‖ * Metric.infDist (x k) X := by
      have h1 := mem_subdiff_iff.mp hgp (x k)
      have hcs : ⟪gp, px - x k⟫_ℝ ≤ ‖gp‖ * ‖px - x k‖ := real_inner_le_norm gp (px - x k)
      have hneg : ⟪gp, x k - px⟫_ℝ = -⟪gp, px - x k⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      rw [hneg] at h1
      rw [norm_euclideanProj_sub_eq_infDist hne hcl hXconv (x k)] at hcs
      linarith
    have hgp_norm : ‖gp‖ ≤ M₁ * ‖x k - xStar‖ + M₁ * B + M₂ := by
      have h1 := hlin px gp hgp
      have hpx_norm : ‖px‖ ≤ ‖px - xStar‖ + B := calc
        ‖px‖ = ‖(px - xStar) + xStar‖ := by rw [sub_add_cancel]
        _ ≤ ‖px - xStar‖ + ‖xStar‖ := norm_add_le _ _
        _ ≤ ‖px - xStar‖ + B := add_le_add le_rfl (hB_opt xStar hxStar)
      have hnonexp : ‖px - xStar‖ ≤ ‖x k - xStar‖ := by
        have hp_fix : euclideanProj X xStar = xStar := euclideanProj_eq_self hxStar_feas
        simpa [px, hp_fix] using norm_euclideanProj_sub_le X (x k) xStar
      linarith [mul_le_mul_of_nonneg_left (hpx_norm.trans (add_le_add hnonexp le_rfl)) hM₁.le]
    have hmul := mul_le_mul_of_nonneg_right hgp_norm (Metric.infDist_nonneg (x := x k) (s := X))
    linarith
  have hcomb : optimalValue f X - f (x k) ≤
      ((1 - ρ) * B + ρ * (M₁ * B + M₂)) * Metric.infDist (x k) X +
        ρ * (optimalValue f X - f px) + ρ * M₁ * ‖x k - xStar‖ * Metric.infDist (x k) X := by
    have h1 := mul_le_mul_of_nonneg_left hway1 (sub_nonneg.mpr hρ.2)
    have h2 := mul_le_mul_of_nonneg_left hway2 hρ.1
    linarith
  have hsk_nonneg : 0 ≤ 2 * s k := by linarith [hs k hk]
  have hcomb_s := mul_le_mul_of_nonneg_left hcomb hsk_nonneg
  have hsq_s := mul_le_mul_of_nonneg_left hsq_term (sq_nonneg (s k))
  linarith

/-- Almost-sure uniform subgradient norm bound `(eq:gradBound)` along both the iterate sequence
$x_k$ and its feasible-set projections $\Pi_X[x_k]$ for all $k \ge 1$. -/
def BoundedIterSubgrad {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M : ℝ) (P : Measure Ω) : Prop :=
  0 < M ∧ ∀ k, 1 ≤ k → ∀ᵐ ω ∂P, ‖g (x k ω)‖ ≤ M ∧ ‖g (euclideanProj X (x k ω))‖ ≤ M

/-- Definitional unfolding of `BoundedIterSubgrad`. -/
theorem boundedIterSubgrad_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (M : ℝ) (P : Measure Ω) :
    BoundedIterSubgrad g X x M P =
      (0 < M ∧ ∀ k, 1 ≤ k → ∀ᵐ ω ∂P, ‖g (x k ω)‖ ≤ M ∧ ‖g (euclideanProj X (x k ω))‖ ≤ M) := by
  rfl

@[simp]
theorem boundedIterSubgrad_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {M : ℝ} {P : Measure Ω} :
    BoundedIterSubgrad g X x M P ↔
      0 < M ∧ ∀ k, 1 ≤ k → ∀ᵐ ω ∂P, ‖g (x k ω)‖ ≤ M ∧ ‖g (euclideanProj X (x k ω))‖ ≤ M := by
  rfl

/-- Deterministic pointwise projection objective-value sandwich bounds underlying
`lem-basic-iter-fvalues`. -/
theorem sub_proj_fvalues_bounds {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ M : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    {X : Set (EuclideanSpace ℝ (Fin n))} (hne : X.Nonempty) (hcl : IsClosed X)
    (hXconv : Convex ℝ X)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ∀ z, g z ∈ subdiff f z)
    {x : EuclideanSpace ℝ (Fin n)} (hgx : ‖g x‖ ≤ M) (hgp : ‖g (euclideanProj X x)‖ ≤ M) :
    f (euclideanProj X x) - f x ≤
        M * Metric.infDist x X - (μ / 2) * (Metric.infDist x X) ^ 2 ∧
      -M * Metric.infDist x X + (μ / 2) * (Metric.infDist x X) ^ 2 ≤
        f (euclideanProj X x) - f x := by
  let px := euclideanProj X x
  have hdist_px : ‖px - x‖ = Metric.infDist x X :=
    norm_euclideanProj_sub_eq_infDist hne hcl hXconv x
  have hdist_xp : ‖x - px‖ = Metric.infDist x X :=
    norm_sub_euclideanProj_eq_infDist hne hcl hXconv x
  constructor
  · have hsc := strongConvexOn_subgrad_le hf hμ (u := x) (hg px)
    have hcs : ⟪g px, px - x⟫_ℝ ≤ M * Metric.infDist x X := calc
      ⟪g px, px - x⟫_ℝ ≤ ‖g px‖ * ‖px - x‖ := real_inner_le_norm (g px) (px - x)
      _ ≤ M * Metric.infDist x X := by
        rw [hdist_px]; exact mul_le_mul_of_nonneg_right hgp Metric.infDist_nonneg
    have hneg : ⟪g px, x - px⟫_ℝ = -⟪g px, px - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    rw [hdist_xp, hneg] at hsc
    linarith
  · have hsc := strongConvexOn_subgrad_le hf hμ (u := px) (hg x)
    have hcs : -M * Metric.infDist x X ≤ ⟪g x, px - x⟫_ℝ := by
      have h1 : -(‖g x‖ * ‖px - x‖) ≤ ⟪g x, px - x⟫_ℝ :=
        neg_le_of_abs_le (abs_real_inner_le_norm (g x) (px - x))
      have h2 : ‖g x‖ * ‖px - x‖ ≤ M * Metric.infDist x X := by
        rw [hdist_px]; exact mul_le_mul_of_nonneg_right hgx Metric.infDist_nonneg
      linarith
    rw [hdist_px] at hsc
    linarith

/-- Almost-sure objective-value sandwich bounds between $x_k$ and $\Pi_X[x_k]$
(`lem-basic-iter-fvalues`, parts (a) and (b)). -/
theorem lem_basic_iter_fvalues {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ M : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ∀ z, g z ∈ subdiff f z)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty)
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hbdd : BoundedIterSubgrad g (feasibleSet a b) x M P) {k : ℕ} (hk : 1 ≤ k) :
    let X := feasibleSet a b
    ∀ᵐ ω ∂P,
      f (euclideanProj X (x k ω)) - f (x k ω) ≤
          M * Metric.infDist (x k ω) X - (μ / 2) * (Metric.infDist (x k ω) X) ^ 2 ∧
        -M * Metric.infDist (x k ω) X + (μ / 2) * (Metric.infDist (x k ω) X) ^ 2 ≤
          f (euclideanProj X (x k ω)) - f (x k ω) := by
  intro X
  filter_upwards [(boundedIterSubgrad_iff.mp hbdd).2 k hk] with ω hω
  exact sub_proj_fvalues_bounds hf hμ hne (isClosed_feasibleSet a b) (convex_feasibleSet a b)
    hg hω.1 hω.2

/-- Improved conditional expectation Lyapunov bound (`lem-key-improved`): under $\mu$-strong
convexity ($\mu \ge 0$), uniform random constraint sampling, finite initial second moment
$\mathbb{E}[\|x_1\|^2] < \infty$, and `BoundedIterSubgrad`, the iterates satisfy the $\eta$-blended
conditional expectation inequality for every $y \in X$, $\eta \in [0, 1]$, and $k \ge 1$. -/
theorem lem_key_improved {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ} [NeZero m]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ M β : ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_meas : Measurable g) (hg_sub : ∀ z, g z ∈ subdiff f z)
    {γ δ s : ℕ → ℝ} (hγ : ∀ k, 1 ≤ k → 0 < γ k) (hδ : ∀ k, 1 ≤ k → 0 < δ k)
    (hs : ∀ k, 1 ≤ k → 0 < s k)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (ha : ∀ j, a j ≠ 0) {b : Fin m → ℝ}
    (hne : (feasibleSet a b).Nonempty)
    (hβ_pos : 0 < β)
    (hβ : ∀ z, Metric.infDist z (feasibleSet a b) ≤
      β * ∑ i : Fin m, Metric.infDist z (constraintSet a b i))
    {ℱ : Filtration ℕ mΩ} {x₁ : Ω → EuclideanSpace ℝ (Fin n)}
    {idx : ℕ → Ω → Fin m} {P : Measure Ω} [IsProbabilityMeasure P]
    (hsamp : IsUniformConstraintSampling ℱ x₁ idx P) (hx₁_L2 : MemLp x₁ 2 P)
    (hbdd : BoundedIterSubgrad g (feasibleSet a b)
      (randIncrementalIter g γ δ s a b x₁ idx) M P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ feasibleSet a b)
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    let x := randIncrementalIter g γ δ s a b x₁ idx
    let X := feasibleSet a b
    P[fun ω ↦ ‖x (k + 1) ω - y‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ (1 - μ * s k) * ‖x k ω - y‖ ^ 2 +
        2 * s k * (1 - η) * (f y - f (x k ω)) +
        2 * s k * η * (f y - f (euclideanProj X (x k ω))) +
        (s k * γ k * δ k) / (2 * minConstraintNorm a) -
        2 * s k * (γ k / ((m : ℝ) * β) - η * M) * Metric.infDist (x k ω) X -
        η * μ * s k * (Metric.infDist (x k ω) X) ^ 2 +
        2 * (s k) ^ 2 * (M ^ 2 + (γ k) ^ 2) := by
  intro x X
  rcases boundedIterSubgrad_iff.mp hbdd with ⟨hM_pos, hbdd_k⟩
  have hconv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn_univ hf hμ
  have hadp := stronglyAdapted_randIncrementalIter hg_meas γ δ s a b hsamp
  have hxk_L2 : MemLp (x k) 2 P :=
    memLp_two_randIncrementalIter_of_ae_norm_le hg_meas hM_pos.le
      (fun j hj ↦ (hγ j hj).le) (fun j hj ↦ (hδ j hj).le) a b hsamp hx₁_L2
      (fun j hj ↦ (hbdd_k j hj).mono fun _ h ↦ h.1) k
  have hxnext_L2 : MemLp (x (k + 1)) 2 P :=
    memLp_two_randIncrementalIter_of_ae_norm_le hg_meas hM_pos.le
      (fun j hj ↦ (hγ j hj).le) (fun j hj ↦ (hδ j hj).le) a b hsamp hx₁_L2
      (fun j hj ↦ (hbdd_k j hj).mono fun _ h ↦ h.1) (k + 1)
  have hxk_int : Integrable (x k) P := hxk_L2.integrable one_le_two
  have hlhs_int : Integrable (fun ω ↦ ‖x (k + 1) ω - y‖ ^ 2) P :=
    (hxnext_L2.sub (memLp_const y)).norm.integrable_sq
  have hfk_int : Integrable (fun ω ↦ f (x k ω)) P := by
    obtain ⟨g₀, hg₀⟩ := subdiff_nonempty hconv 0
    have hf_meas : AEStronglyMeasurable (fun ω ↦ f (x k ω)) P :=
      ((continuous_of_convexOn_univ hconv).comp_stronglyMeasurable
        ((hadp k).mono (ℱ.le k))).aestronglyMeasurable
    refine ((hxk_int.norm.const_mul (M + ‖g₀‖)).add (integrable_const |f 0|)).mono' hf_meas ?_
    filter_upwards [hbdd_k k hk] with ω hω
    have hlow := mem_subdiff_iff.mp hg₀ (x k ω)
    have hup := mem_subdiff_iff.mp (hg_sub (x k ω)) 0
    rw [sub_zero] at hlow
    rw [zero_sub] at hup
    have hcs₁ : -(‖g₀‖ * ‖x k ω‖) ≤ ⟪g₀, x k ω⟫_ℝ :=
      neg_le_of_abs_le (abs_real_inner_le_norm g₀ (x k ω))
    have hcs₂ : -(M * ‖x k ω‖) ≤ ⟪g (x k ω), -x k ω⟫_ℝ := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm (g (x k ω)) (-x k ω))
      rw [norm_neg] at h1
      have h2 : ‖g (x k ω)‖ * ‖x k ω‖ ≤ M * ‖x k ω‖ :=
        mul_le_mul_of_nonneg_right hω.1 (norm_nonneg (x k ω))
      linarith
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
    have hexpand : (M + ‖g₀‖) * ‖x k ω‖ = M * ‖x k ω‖ + ‖g₀‖ * ‖x k ω‖ := add_mul _ _ _
    have hM_nn : 0 ≤ M * ‖x k ω‖ := mul_nonneg hM_pos.le (norm_nonneg _)
    have hg₀_nn : 0 ≤ ‖g₀‖ * ‖x k ω‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    refine ⟨?_, ?_⟩ <;> linarith [le_abs_self (f 0), neg_le_abs (f 0)]
  let detPart : Ω → ℝ := fun ω ↦
    (1 - μ * s k) * ‖x k ω - y‖ ^ 2 + 2 * s k * (f y - f (x k ω)) +
      (s k * γ k * δ k) / (2 * minConstraintNorm a) + 2 * (s k) ^ 2 * (M ^ 2 + (γ k) ^ 2)
  let randDist : Ω → ℝ := fun ω ↦
    2 * s k * γ k * Metric.infDist (x k ω) (constraintSet a b (idx k ω))
  have hdet_meas : StronglyMeasurable[ℱ k] detPart := by
    have h1 : StronglyMeasurable[ℱ k] (fun ω ↦ ‖x k ω - y‖ ^ 2) :=
      (((hadp k).sub stronglyMeasurable_const).norm).pow 2
    have h2 : StronglyMeasurable[ℱ k] (fun ω ↦ f (x k ω)) :=
      (continuous_of_convexOn_univ hconv).comp_stronglyMeasurable (hadp k)
    exact (((h1.const_mul (1 - μ * s k)).add
      ((stronglyMeasurable_const.sub h2).const_mul (2 * s k))).add
      stronglyMeasurable_const).add stronglyMeasurable_const
  have hdet_int : Integrable detPart P := by
    have h1 : Integrable (fun ω ↦ ‖x k ω - y‖ ^ 2) P :=
      (hxk_L2.sub (memLp_const y)).norm.integrable_sq
    exact (((h1.const_mul (1 - μ * s k)).add
      (((integrable_const (f y)).sub hfk_int).const_mul (2 * s k))).add
      (integrable_const _)).add (integrable_const _)
  have hdist_int : Integrable (fun ω ↦ Metric.infDist (x k ω) (constraintSet a b (idx k ω))) P := by
    have hidx_mΩ : Measurable (idx k) :=
      ((isUniformConstraintSampling_iff.mp hsamp).2.1 k hk).mono (ℱ.le (k + 1)) le_rfl
    have hsum_meas : AEStronglyMeasurable
        (fun ω ↦ Metric.infDist (x k ω) (constraintSet a b (idx k ω))) P := by
      have heq : (fun ω ↦ Metric.infDist (x k ω) (constraintSet a b (idx k ω))) =
          ∑ i : Fin m, (idx k ⁻¹' {i}).indicator
            (fun ω' ↦ Metric.infDist (x k ω') (constraintSet a b i)) := by
        ext ω
        simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single (idx k ω)]
        · simp [Set.indicator_of_mem]
        · intro i _ hi
          have hnot : ω ∉ idx k ⁻¹' {i} := fun h ↦ hi h.symm
          simp [Set.indicator_of_notMem hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [heq]
      refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
      exact (((Metric.continuous_infDist_pt (constraintSet a b i)).comp_stronglyMeasurable
        ((hadp k).mono (ℱ.le k))).indicator
        (hidx_mΩ (measurableSet_singleton i))).aestronglyMeasurable
    let zOf : Fin m → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ (Optimization.nonempty_halfspace (ha i) (b i)).some
    let C₀ : ℝ := ∑ i : Fin m, ‖zOf i‖
    refine (hxk_int.norm.add (integrable_const C₀)).mono' hsum_meas ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg Metric.infDist_nonneg]
    let z_i := zOf (idx k ω)
    have hz_i : z_i ∈ constraintSet a b (idx k ω) := by
      rw [constraintSet_eq_halfspace]
      exact (Optimization.nonempty_halfspace (ha (idx k ω)) (b (idx k ω))).some_mem
    have hz_le : ‖z_i‖ ≤ C₀ :=
      Finset.single_le_sum (f := fun i ↦ ‖zOf i‖) (fun i _ ↦ norm_nonneg _)
        (Finset.mem_univ (idx k ω))
    calc Metric.infDist (x k ω) (constraintSet a b (idx k ω))
      _ ≤ dist (x k ω) z_i := Metric.infDist_le_dist_of_mem hz_i
      _ ≤ ‖x k ω‖ + ‖z_i‖ := dist_le_norm_add_norm (x k ω) z_i
      _ ≤ ‖x k ω‖ + C₀ := add_le_add le_rfl hz_le
  have hrand_int : Integrable randDist P := hdist_int.const_mul (2 * s k * γ k)
  have hpt : (fun ω ↦ ‖x (k + 1) ω - y‖ ^ 2) ≤ᵐ[P] detPart - randDist := by
    filter_upwards [hbdd_k k hk] with ω hω
    have hstep := lem_basic_iter hf hμ hg_sub (fun j hj ↦ (hγ j hj).le) hδ
      (fun j hj ↦ (hs j hj).le) ha (x₁ ω) (fun j ↦ idx j ω) hy hk
    have hsq : (‖g (x k ω)‖ + γ k) ^ 2 ≤ 2 * (M ^ 2 + (γ k) ^ 2) := by
      have h1 : (‖g (x k ω)‖ + γ k) ^ 2 ≤ (M + γ k) ^ 2 :=
        pow_le_pow_left₀ (by linarith [norm_nonneg (g (x k ω)), hγ k hk]) (by linarith [hω.1]) 2
      nlinarith [sq_nonneg (M - γ k)]
    have hsq_s := mul_le_mul_of_nonneg_left hsq (sq_nonneg (s k))
    have hring : (s k) ^ 2 * (2 * (M ^ 2 + (γ k) ^ 2)) = 2 * (s k) ^ 2 * (M ^ 2 + (γ k) ^ 2) := by
      ring
    simp only [Pi.sub_apply]
    dsimp [detPart, randDist, x] at hstep hsq_s ⊢
    simp only [randIncrementalIter_apply] at hsq_s ⊢
    linarith
  have hcond_mono := condExp_mono (m := ℱ k) hlhs_int (hdet_int.sub hrand_int) hpt
  have hcond_sub := condExp_sub hdet_int hrand_int (ℱ k)
  have hcond_det : P[detPart | ℱ k] = detPart :=
    condExp_of_stronglyMeasurable (ℱ.le k) hdet_meas hdet_int
  have hcond_rand : P[randDist | ℱ k] =ᵐ[P]
      (2 * s k * γ k) • P[fun ω ↦ Metric.infDist (x k ω) (constraintSet a b (idx k ω)) | ℱ k] :=
    condExp_smul (2 * s k * γ k) _ (ℱ k)
  have hhoff := condExp_infDist_constraintSet_ge_hoffman hg_meas γ δ s ha b hβ_pos hβ
    hsamp hk hxk_int
  have hfval := lem_basic_iter_fvalues hf hμ hg_sub hne hbdd hk
  filter_upwards [hcond_mono, hcond_sub, hcond_rand, hhoff, hfval] with ω h1 h2 h3 h4 h5
  have h1' : P[fun ω' ↦ ‖x (k + 1) ω' - y‖ ^ 2 | ℱ k] ω ≤
      detPart ω - P[randDist | ℱ k] ω := by
    rw [h2, Pi.sub_apply, hcond_det] at h1
    exact h1
  have h3' : P[randDist | ℱ k] ω =
      (2 * s k * γ k) *
        P[fun ω' ↦ Metric.infDist (x k ω') (constraintSet a b (idx k ω')) | ℱ k] ω := by
    simpa only [Pi.smul_apply, smul_eq_mul] using h3
  rw [h3'] at h1'
  have hsk_pos : 0 < s k := hs k hk
  have hγk_pos : 0 < γ k := hγ k hk
  have hmul_hoff : 2 * s k * (γ k / ((m : ℝ) * β)) * Metric.infDist (x k ω) X ≤
      2 * s k * γ k *
        P[fun ω' ↦ Metric.infDist (x k ω') (constraintSet a b (idx k ω')) | ℱ k] ω := by
    have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * s k * γ k)
    have hid : 2 * s k * γ k * (Metric.infDist (x k ω) X / ((m : ℝ) * β)) =
        2 * s k * (γ k / ((m : ℝ) * β)) * Metric.infDist (x k ω) X := by ring
    linarith
  have hblend : 2 * s k * (f y - f (x k ω)) ≤
      2 * s k * (1 - η) * (f y - f (x k ω)) +
        2 * s k * η * (f y - f (euclideanProj X (x k ω))) +
        2 * s k * η * M * Metric.infDist (x k ω) X -
        η * μ * s k * (Metric.infDist (x k ω) X) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h5.1 (mul_nonneg (by positivity : 0 ≤ 2 * s k) hη.1)
    have hid : 2 * s k * η * (M * Metric.infDist (x k ω) X -
          (μ / 2) * (Metric.infDist (x k ω) X) ^ 2) =
        2 * s k * η * M * Metric.infDist (x k ω) X -
          η * μ * s k * (Metric.infDist (x k ω) X) ^ 2 := by ring
    have hid2 : 2 * s k * (f y - f (x k ω)) =
        2 * s k * (1 - η) * (f y - f (x k ω)) + 2 * s k * η * (f y - f (x k ω)) := by ring
    have hid3 : 2 * s k * η * (f y - f (x k ω)) =
        2 * s k * η * (f y - f (euclideanProj X (x k ω))) +
          2 * s k * η * (f (euclideanProj X (x k ω)) - f (x k ω)) := by ring
    linarith
  have hdist_alg :
      2 * s k * η * M * Metric.infDist (x k ω) X -
        2 * s k * (γ k / ((m : ℝ) * β)) * Metric.infDist (x k ω) X =
        -(2 * s k * (γ k / ((m : ℝ) * β) - η * M) * Metric.infDist (x k ω) X) := by ring
  dsimp [detPart] at h1'
  linarith

end Papers.arxiv_2311_00874
