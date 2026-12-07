module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Zhang, Lu Liu, Haibo Ji, Xinghu Wang,
   "Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems Over Weight-Unbalanced
   Directed Networks", arXiv:2111.08471 (v1), https://arxiv.org/abs/2111.08471, DOI:
   https://doi.org/10.1109/TCYB.2022.3191938. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08471.Defs

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.Compact

/-!
# Global Optimization Equivalence, Regulator Equations, and Nominal Equilibrium

Formalization under standard Lean axioms of the global optimization analysis, regulator matrix
equation solvability, and nominal auxiliary equilibrium characterization for Jin Zhang, Lu Liu,
Haibo Ji, and Xinghu Wang, *Optimal Output Consensus of Heterogeneous Linear Multi-Agent Systems
Over Weight-Unbalanced Directed Networks* (`arXiv:2111.08471v1`):

1. **Global cost convexity, smoothness, and unique minimizer**: Under Assumption 1 (`AssumpCost`),
   `globalCost f` is continuously differentiable, strongly convex with modulus `∑ i, m i > 0`, and
   has globally `(∑ i, M i)`-Lipschitz gradient `y ↦ ∑ i, gradient (f i) y`, guaranteeing a
   unique global minimizer `yStar` characterized by `∑ i, gradient (f i) yStar = 0`.
2. **Equivalence of optimization problems `(3)` and `(4)`**: Under Assumption 2 (`AssumpGraph`),
   the consensus subspace `consensusSet A q = ker (L ⊗ I_q)` equals the range of `replicateOut N`,
   and `Y` minimizes `liftCost f` over `consensusSet A q` if and only if
   `Y = replicateOut N (yStar f hCost).ofLp`.
3. **Solvability of regulator equations (Lemma 5)**: Under Assumption 3 (`AssumpRegulator`),
   the linear matrix equations `(5)` admit solution triplets `(Υ_i, Φ_i, Ψ_i)` for every agent,
   yielding nonemptiness of `StateFeedbackParams` and (under detectability) `OutputFeedbackParams`.
4. **Nominal equilibrium point and optimality (Lemma 6)**: For any positive left zero-eigenvector
   `r` of `A.outLaplacian`, any equilibrium `(x̄, ρ̄, v̄)` of the nominal subsystem `(9)`
   satisfying `∑ i, r i • v̄ i = 0` achieves `C_i x̄_i = y*` for every agent (hence `C x̄` solves
   problem `(4)`) and equals the unique explicit equilibrium `(eqXBar, eqRhoBar, eqVBar)`.

## Main declarations

* `strongConvexOn_globalCost`, `gradient_globalCost`, `hasLipschitzGrad_globalCost`,
  `existsUnique_isMinOn_globalCost`, `yStar`, `sum_gradient_yStar`,
  `eq_yStar_iff_sum_gradient_eq_zero`: Global objective properties and unique optimizer.
* `mem_consensusSet_iff_exists_replicateOut`, `isMinOn_liftCost_consensusSet_iff_replicateOut`,
  `isMinOn_liftCost_consensusSet_iff_eq_yStar`: Equivalence between the unconstrained global
  problem and the Laplacian-constrained lifted problem.
* `lemma5_regulator_triplets`, `exists_stateFeedbackParams`, `exists_outputFeedbackParams`:
  Existence of regulator triplets and stabilizing controller/observer gains.
* `IsNominalEquilibrium`, `lemma6_equilibrium_optimality`, `eqXBar`, `eqRhoBar`, `eqVBar`,
  `isNominalEquilibrium_iff_eqPoint`: Equilibrium characterization, optimality, and existence.

## Source correspondence

* Section II (`arXiv.tex:167-224`): Problems `(3)`–`(4)`, Assumptions 1–3, and Lemma 5
  (``).
* Section III-A (`arXiv.tex:297-323`): Nominal subsystem `(9)`, equilibrium equations `(10)`,
  and Lemma 6 (``).

## Formalization Notes

* None in these results.
-/

public section

open scoped Kronecker Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_08471

section GlobalOptimization

private lemma hasGradientAt_iff_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {v x : E} :
    HasGradientAt f v x ↔ HasFDerivAt f (innerSL ℝ v) x := by
  have hdual : InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
    ext w
    simp
  rw [hasGradientAt_iff_hasFDerivAt, hdual]

/-- Each local cost function `f i` has Fréchet gradient `gradient (f i) y` everywhere. -/
theorem hasGradientAt_localCost {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) (i : Fin N)
    (y : EuclideanSpace ℝ (Fin q)) :
    HasGradientAt (f i) (gradient (f i) y) y :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hCost.lipschitzGrad i).hasFDerivAt y)

/-- Quadratic tangent lower bound for each strongly convex smooth local cost `f i`. -/
theorem localCost_tangent_le {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) (i : Fin N)
    (y z : EuclideanSpace ℝ (Fin q)) :
    f i y + ⟪gradient (f i) y, z - y⟫ + m i / 2 * ‖z - y‖ ^ 2 ≤ f i z :=
  (hCost.strongConvex i).add_inner_add_half_le_of_hasFDerivAt
    ((hCost.lipschitzGrad i).hasFDerivAt y) z

/-- Strong monotonicity of each local gradient `∇ f_i`. -/
theorem localCost_strongMonotone {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) (i : Fin N)
    (y z : EuclideanSpace ℝ (Fin q)) :
    m i * ‖y - z‖ ^ 2 ≤ ⟪gradient (f i) y - gradient (f i) z, y - z⟫ := by
  have h1 := localCost_tangent_le hCost i y z
  have h2 := localCost_tangent_le hCost i z y
  have hnorm : ‖z - y‖ ^ 2 = ‖y - z‖ ^ 2 := by rw [norm_sub_rev]
  rw [hnorm] at h1
  have hinner : ⟪gradient (f i) y - gradient (f i) z, y - z⟫ =
      -(⟪gradient (f i) y, z - y⟫ + ⟪gradient (f i) z, y - z⟫) := by
    rw [inner_sub_left, show z - y = -(y - z) by abel, inner_neg_right]
    ring
  linarith

/-- Global Lipschitz bound for each local gradient `∇ f_i`. -/
theorem localCost_grad_lipschitz {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) (i : Fin N)
    (y z : EuclideanSpace ℝ (Fin q)) :
    ‖gradient (f i) y - gradient (f i) z‖ ≤ M i * ‖y - z‖ :=
  (hCost.lipschitzGrad i).lipschitz y z

/-- For a nonempty set of agents, the aggregate strong convexity modulus `∑ i, m i` is positive. -/
theorem sum_m_pos {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)] :
    0 < ∑ i : Fin N, m i :=
  Finset.sum_pos (fun i _ ↦ hCost.m_pos i) Finset.univ_nonempty

/-- The aggregate gradient Lipschitz constant `∑ i, M i` is nonnegative. -/
theorem sum_M_nonneg {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) :
    0 ≤ ∑ i : Fin N, M i :=
  Finset.sum_nonneg fun i _ ↦ (hCost.M_pos i).le

/-- The global cost function `globalCost f` is continuously differentiable (`C^1`). -/
theorem contDiff_globalCost {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) :
    ContDiff ℝ 1 (globalCost f) := by
  rw [globalCost_def]
  exact ContDiff.sum fun i _ ↦ hCost.contDiff i

/-- The global cost function `globalCost f` is strongly convex on `Set.univ` with parameter
`∑ i, m i`. -/
theorem strongConvexOn_globalCost {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) :
    StrongConvexOn Set.univ (∑ i : Fin N, m i) (globalCost f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ ↦ by
    simpa only [smul_eq_mul] using
      (hCost.strongConvex i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [globalCost_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div, div_mul_eq_mul_div,
    mul_div_assoc'] at hsum ⊢
  exact hsum

/-- `globalCost f` has Fréchet gradient `∑ i, gradient (f i) y` at every `y`. -/
theorem hasGradientAt_globalCost {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) (y : EuclideanSpace ℝ (Fin q)) :
    HasGradientAt (globalCost f) (∑ i : Fin N, gradient (f i) y) y := by
  have hfd : HasFDerivAt (∑ i : Fin N, f i)
      (∑ i : Fin N, innerSL ℝ (gradient (f i) y)) y :=
    HasFDerivAt.sum fun i _ ↦ (hCost.lipschitzGrad i).hasFDerivAt y
  have hsum_fn : (∑ i : Fin N, f i) = globalCost f := by
    ext x
    simp [globalCost_apply]
  have hclm : (∑ i : Fin N, innerSL ℝ (gradient (f i) y)) =
      innerSL ℝ (∑ i : Fin N, gradient (f i) y) := by
    ext v
    simp
  rw [hsum_fn, hclm] at hfd
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd

/-- The gradient of `globalCost f` at `y` equals `∑ i, gradient (f i) y`. -/
theorem gradient_globalCost {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) (y : EuclideanSpace ℝ (Fin q)) :
    gradient (globalCost f) y = ∑ i : Fin N, gradient (f i) y :=
  (hasGradientAt_globalCost hCost y).gradient

/-- `globalCost f` has globally `(∑ i, M i)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_globalCost {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) :
    TauCeti.HasLipschitzGrad (∑ i : Fin N, M i) (globalCost f) (gradient (globalCost f)) := by
  refine ⟨sum_M_nonneg hCost, fun y ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_globalCost hCost y]
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_globalCost hCost y)
  · rw [gradient_globalCost hCost x, gradient_globalCost hCost y, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ ↦ localCost_grad_lipschitz hCost i x y)

/-- First-order optimality condition for `globalCost f`: `y` is a global minimizer if and only if
the sum of local gradients vanishes at `y`. -/
theorem isMinOn_globalCost_iff_sum_gradient_eq_zero {N q : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (y : EuclideanSpace ℝ (Fin q)) :
    IsMinOn (globalCost f) Set.univ y ↔ ∑ i : Fin N, gradient (f i) y = 0 := by
  have hsmooth := hasLipschitzGrad_globalCost hCost
  refine ⟨fun hmin ↦ ?_, fun hgrad z _ ↦ ?_⟩
  · have hg0 := hsmooth.grad_eq_zero_of_isMin hmin
    rwa [gradient_globalCost hCost y] at hg0
  · have htan := (strongConvexOn_globalCost hCost).add_inner_add_half_le_of_hasFDerivAt
      (hsmooth.hasFDerivAt y) z
    rw [gradient_globalCost hCost y, hgrad, inner_zero_left, add_zero] at htan
    have hμ : 0 ≤ ∑ i : Fin N, m i := Finset.sum_nonneg fun i _ ↦ (hCost.m_pos i).le
    have hquad : 0 ≤ (∑ i : Fin N, m i) / 2 * ‖z - y‖ ^ 2 := by positivity
    exact le_trans (le_add_of_nonneg_right hquad) htan

/-- Existence and uniqueness of the global minimizer of `globalCost f` on `ℝ^q`. -/
theorem existsUnique_isMinOn_globalCost {N q : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) [Nonempty (Fin N)] :
    ∃! yStar : EuclideanSpace ℝ (Fin q), IsMinOn (globalCost f) Set.univ yStar := by
  have hsc := strongConvexOn_globalCost hCost
  have hsm := hasLipschitzGrad_globalCost hCost
  set μ : ℝ := ∑ i : Fin N, m i
  have hμ : 0 < μ := sum_m_pos hCost
  set R : ℝ := max 1 (2 * (‖gradient (globalCost f) 0‖ + 1) / μ)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨y₀, _, hy₀_min⟩ := hcomp.exists_isMinOn
    (Metric.nonempty_closedBall.mpr hR_pos.le) hsm.continuous.continuousOn
  have hy₀_univ : IsMinOn (globalCost f) Set.univ y₀ := by
    intro z _
    dsimp only [Set.mem_ofPred_eq]
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) R
    · exact hy₀_min hz
    · have hy₀_le_zero : globalCost f y₀ ≤ globalCost f 0 :=
        hy₀_min (Metric.mem_closedBall_self hR_pos.le)
      have hz_gt : R < ‖z‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have htan := hsc.add_inner_add_half_le_of_hasFDerivAt (hsm.hasFDerivAt 0) z
      simp only [sub_zero] at htan
      have hcs : -(‖gradient (globalCost f) 0‖ * ‖z‖) ≤ ⟪gradient (globalCost f) 0, z⟫ :=
        neg_le_of_abs_le (abs_real_inner_le_norm _ _)
      have hR_bound : 2 * (‖gradient (globalCost f) 0‖ + 1) / μ ≤ R := le_max_right _ _
      have hmul : ‖gradient (globalCost f) 0‖ + 1 ≤ μ / 2 * ‖z‖ := by
        have h1 : 2 * (‖gradient (globalCost f) 0‖ + 1) ≤ μ * R := (div_le_iff₀' hμ).mp hR_bound
        have h2 : μ * R ≤ μ * ‖z‖ := mul_le_mul_of_nonneg_left hz_gt.le hμ.le
        linarith
      have hquad_pos : 0 ≤ (μ / 2 * ‖z‖ - ‖gradient (globalCost f) 0‖) * ‖z‖ :=
        mul_nonneg (by linarith) (norm_nonneg z)
      have hrewrite :
          (μ / 2 * ‖z‖ - ‖gradient (globalCost f) 0‖) * ‖z‖ =
            μ / 2 * ‖z‖ ^ 2 - ‖gradient (globalCost f) 0‖ * ‖z‖ := by
        ring
      linarith
  refine ⟨y₀, hy₀_univ, fun y₁ hy₁ ↦ ?_⟩
  have hquad := hsc.half_mul_norm_sub_sq_le_of_isMin hy₀_univ y₁
  have hle : globalCost f y₁ ≤ globalCost f y₀ := hy₁ (Set.mem_univ y₀)
  have hnsq : ‖y₁ - y₀‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) (half_pos hμ)
  have hn0 : ‖y₁ - y₀‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hnsq (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

/-- The unique global minimizer `y* ∈ ℝ^q` of `globalCost f`. -/
noncomputable def yStar {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)] :
    EuclideanSpace ℝ (Fin q) :=
  Classical.choose (existsUnique_isMinOn_globalCost hCost)

/-- `yStar f hCost` minimizes `globalCost f` on `Set.univ`. -/
theorem isMinOn_yStar {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)] :
    IsMinOn (globalCost f) Set.univ (yStar f hCost) :=
  (Classical.choose_spec (existsUnique_isMinOn_globalCost hCost)).1

/-- First-order optimality at `yStar`: `∑ i, gradient (f i) (yStar f hCost) = 0`. -/
theorem sum_gradient_yStar {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)] :
    ∑ i : Fin N, gradient (f i) (yStar f hCost) = 0 :=
  (isMinOn_globalCost_iff_sum_gradient_eq_zero hCost (yStar f hCost)).mp (isMinOn_yStar hCost)

/-- The gradient of `globalCost f` vanishes at `yStar f hCost`. -/
theorem gradient_globalCost_yStar {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)] :
    gradient (globalCost f) (yStar f hCost) = 0 := by
  rw [gradient_globalCost hCost, sum_gradient_yStar hCost]

/-- Any global minimizer of `globalCost f` equals `yStar f hCost`. -/
theorem eq_yStar_of_isMinOn {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)]
    {y : EuclideanSpace ℝ (Fin q)} (hy : IsMinOn (globalCost f) Set.univ y) :
    y = yStar f hCost :=
  (Classical.choose_spec (existsUnique_isMinOn_globalCost hCost)).2 y hy

/-- Any point where `∑ i, gradient (f i) y = 0` equals `yStar f hCost`. -/
theorem eq_yStar_of_sum_gradient_eq_zero {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)]
    {y : EuclideanSpace ℝ (Fin q)} (hy : ∑ i : Fin N, gradient (f i) y = 0) :
    y = yStar f hCost :=
  eq_yStar_of_isMinOn hCost ((isMinOn_globalCost_iff_sum_gradient_eq_zero hCost y).mpr hy)

/-- Characterization of `yStar f hCost` via vanishing of the summed local gradients. -/
theorem eq_yStar_iff_sum_gradient_eq_zero {N q : ℕ} {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ}
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)]
    (y : EuclideanSpace ℝ (Fin q)) :
    y = yStar f hCost ↔ ∑ i : Fin N, gradient (f i) y = 0 :=
  ⟨fun h ↦ h ▸ sum_gradient_yStar hCost, eq_yStar_of_sum_gradient_eq_zero hCost⟩

end GlobalOptimization

section ProblemEquivalence

/-- Entrywise action of `A.outLaplacian ⊗ₖ I_q` on stacked output vectors `Fin N × Fin q → ℝ`. -/
theorem outLaplacian_kronecker_one_mulVec_apply {N q : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (Y : Fin N × Fin q → ℝ) (i : Fin N) (k : Fin q) :
    ((A.outLaplacian ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) *ᵥ Y) (i, k) =
      (A.outLaplacian *ᵥ fun j ↦ Y (j, k)) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    simp [Ne.symm hlk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Replicated vectors `replicateOut N y` always belong to `consensusSet A q`. -/
theorem replicateOut_mem_consensusSet {N q : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (y : Fin q → ℝ) :
    replicateOut N y ∈ consensusSet A q := by
  rw [mem_consensusSet_iff]
  ext ⟨i, k⟩
  rw [outLaplacian_kronecker_one_mulVec_apply, Pi.zero_apply]
  have hconst : (fun j : Fin N ↦ replicateOut N y (j, k)) = fun _ ↦ y k :=
    funext fun j ↦ replicateOut_apply N y j k
  rw [hconst]
  exact congrFun (Matrix.outLaplacian_mulVec_const A (y k)) i

/-- When `N ≥ 1`, `replicateOut N` is injective. -/
theorem replicateOut_injective (N : ℕ) {q : ℕ} [Nonempty (Fin N)] :
    Function.Injective (replicateOut N (q := q)) := by
  intro y₁ y₂ h
  ext k
  obtain ⟨i₀⟩ := ‹Nonempty (Fin N)›
  simpa only [replicateOut_apply] using congrFun h (i₀, k)

/-- Under `AssumpGraph A`, `consensusSet A q` consists precisely of replicated vectors
`replicateOut N y` (`1_N ⊗ y`). -/
theorem mem_consensusSet_iff_exists_replicateOut {N q : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hG : AssumpGraph A) (Y : Fin N × Fin q → ℝ) :
    Y ∈ consensusSet A q ↔ ∃ y : Fin q → ℝ, Y = replicateOut N y := by
  refine ⟨fun hY ↦ ?_, ?_⟩
  · have hker : ∀ k : Fin q, A.outLaplacian *ᵥ (fun j ↦ Y (j, k)) = 0 := fun k ↦ by
      ext i
      have h0 := congrFun ((mem_consensusSet_iff A Y).mp hY) (i, k)
      rwa [outLaplacian_kronecker_one_mulVec_apply, Pi.zero_apply] at h0
    have hall : ∀ (k : Fin q) (i j : Fin N), Y (i, k) = Y (j, k) := fun k ↦
      (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hG.nonneg hG.stronglyConnected).mp (hker k)
    obtain ⟨i₀⟩ := hG.nonempty_agents
    refine ⟨fun k ↦ Y (i₀, k), ?_⟩
    ext ⟨i, k⟩
    simpa only [replicateOut_apply] using hall k i i₀
  · rintro ⟨y, rfl⟩
    exact replicateOut_mem_consensusSet A y

/-- Equivalence between constrained minimization of `liftCost f` over `consensusSet A q` and
unconstrained minimization of `globalCost f` over `ℝ^q`. -/
theorem isMinOn_liftCost_consensusSet_iff_replicateOut {N q : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hG : AssumpGraph A)
    (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) (Y : Fin N × Fin q → ℝ) :
    (Y ∈ consensusSet A q ∧ IsMinOn (liftCost f) (consensusSet A q) Y) ↔
      ∃ y : EuclideanSpace ℝ (Fin q), Y = replicateOut N y.ofLp ∧
        IsMinOn (globalCost f) Set.univ y := by
  constructor
  · rintro ⟨hY_mem, hY_min⟩
    obtain ⟨y₀, rfl⟩ := (mem_consensusSet_iff_exists_replicateOut hG Y).mp hY_mem
    refine ⟨WithLp.toLp 2 y₀, by simp, fun z _ ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    have hz_mem : replicateOut N z.ofLp ∈ consensusSet A q := replicateOut_mem_consensusSet A _
    have hle : liftCost f (replicateOut N y₀) ≤ liftCost f (replicateOut N z.ofLp) :=
      hY_min hz_mem
    have hy₀_eq : replicateOut N (WithLp.toLp 2 y₀).ofLp = replicateOut N y₀ := by simp
    rw [← liftCost_replicateOut f (WithLp.toLp 2 y₀), hy₀_eq,
      ← liftCost_replicateOut f z]
    exact hle
  · rintro ⟨y, rfl, hy_min⟩
    refine ⟨replicateOut_mem_consensusSet A y.ofLp, fun Z hZ_mem ↦ ?_⟩
    obtain ⟨z₀, rfl⟩ := (mem_consensusSet_iff_exists_replicateOut hG Z).mp hZ_mem
    dsimp only [Set.mem_ofPred_eq]
    have hle : globalCost f y ≤ globalCost f (WithLp.toLp 2 z₀) :=
      hy_min (Set.mem_univ (WithLp.toLp 2 z₀))
    have hz₀_eq : replicateOut N (WithLp.toLp 2 z₀).ofLp = replicateOut N z₀ := by simp
    rw [liftCost_replicateOut, ← hz₀_eq, liftCost_replicateOut]
    exact hle

/-- Under `AssumpCost` and `AssumpGraph`, `replicateOut N (yStar f hCost).ofLp` is the unique
optimal solution of `liftCost f` on `consensusSet A q`. -/
theorem isMinOn_liftCost_consensusSet_iff_eq_yStar {N q : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hG : AssumpGraph A)
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (Y : Fin N × Fin q → ℝ) :
    have := hG.nonempty_agents
    (Y ∈ consensusSet A q ∧ IsMinOn (liftCost f) (consensusSet A q) Y) ↔
      Y = replicateOut N (yStar f hCost).ofLp := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  rw [isMinOn_liftCost_consensusSet_iff_replicateOut hG f Y]
  refine ⟨?_, fun h ↦ ⟨yStar f hCost, h, isMinOn_yStar hCost⟩⟩
  rintro ⟨y, rfl, hy⟩
  rw [eq_yStar_of_isMinOn hCost hy]

/-- `replicateOut N (yStar f hCost).ofLp` belongs to `consensusSet A q` and minimizes `liftCost f`
on `consensusSet A q`. -/
theorem replicateOut_yStar_isMinOn_liftCost {N q : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hG : AssumpGraph A)
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) :
    have := hG.nonempty_agents
    replicateOut N (yStar f hCost).ofLp ∈ consensusSet A q ∧
      IsMinOn (liftCost f) (consensusSet A q) (replicateOut N (yStar f hCost).ofLp) := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  exact (isMinOn_liftCost_consensusSet_iff_eq_yStar hG hCost _).mpr rfl

end ProblemEquivalence

section RegulatorEquations

/-- Existence of solution triplets `(Υ_i, Φ_i, Ψ_i)` to the linear regulator matrix equations
under `AssumpRegulator sys`. -/
theorem lemma5_regulator_triplets {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (hReg : AssumpRegulator sys) :
    ∃ (Ups Phi : ∀ i : Fin N, Matrix (Fin (p i)) (Fin q) ℝ)
      (Psi : ∀ i : Fin N, Matrix (Fin (n i)) (Fin q) ℝ),
      IsRegulatorTriplet sys Ups Phi Psi := by
  have hagent : ∀ i : Fin N,
      ∃ (U F : Matrix (Fin (p i)) (Fin q) ℝ) (P : Matrix (Fin (n i)) (Fin q) ℝ),
        sys.C i * P = 1 ∧ sys.B i * F = sys.A i * P ∧ sys.B i * U = P := by
    intro i
    let M : Matrix (Fin q ⊕ Fin (n i)) (Fin (p i) ⊕ Fin (p i)) ℝ :=
      Matrix.fromBlocks (sys.C i * sys.B i) 0 (-(sys.A i * sys.B i)) (sys.B i)
    have hrank : M.rank = Fintype.card (Fin q ⊕ Fin (n i)) := by
      rw [hReg.fullRank i, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_comm]
    have hsurj : Function.Surjective M.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank
    obtain ⟨R, hMR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hsurj
    have hblocks :
        Matrix.fromBlocks (sys.C i * sys.B i) 0 (-(sys.A i * sys.B i)) (sys.B i) *
          Matrix.fromBlocks R.toBlocks₁₁ R.toBlocks₁₂ R.toBlocks₂₁ R.toBlocks₂₂ =
            Matrix.fromBlocks (1 : Matrix (Fin q) (Fin q) ℝ) 0 0
              (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ) := by
      simpa only [M, Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_one] using hMR
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hblocks
    obtain ⟨h11, _, h21, _⟩ := hblocks
    simp only [Matrix.zero_mul, add_zero, Matrix.mul_assoc] at h11
    simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_eq_zero] at h21
    exact ⟨R.toBlocks₁₁, R.toBlocks₂₁, sys.B i * R.toBlocks₁₁, h11, h21.symm, rfl⟩
  choose Ups Phi Psi hspec using hagent
  exact ⟨Ups, Phi, Psi,
    ⟨fun i ↦ (hspec i).1, fun i ↦ (hspec i).2.1, fun i ↦ (hspec i).2.2⟩⟩

/-- Existence of admissible state-feedback parameters for any positive gains `γ₁, γ₂` under
`AssumpRegulator sys`. -/
theorem exists_stateFeedbackParams {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (hReg : AssumpRegulator sys)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    ∃ P : StateFeedbackParams sys, P.γ₁ = γ₁ ∧ P.γ₂ = γ₂ := by
  obtain ⟨Ups, Phi, Psi, hTrip⟩ := lemma5_regulator_triplets hReg
  have hK : ∀ i : Fin N, ∃ K_i : Matrix (Fin (p i)) (Fin (n i)) ℝ,
      (sys.A i - sys.B i * K_i).IsHurwitzStable := fun i ↦ by
    obtain ⟨K₀, hK₀⟩ := Matrix.isContinuousStabilizable_iff.mp (hReg.stabilizable i)
    refine ⟨-K₀, ?_⟩
    simpa only [Matrix.mul_neg, sub_neg_eq_add] using hK₀
  choose K hK_hurwitz using hK
  exact ⟨⟨Ups, Phi, Psi, K, γ₁, γ₂, hTrip, hK_hurwitz, hγ₁, hγ₂⟩, rfl, rfl⟩

/-- Existence of admissible observer-based output-feedback parameters under `AssumpRegulator sys`
and agentwise detectability. -/
theorem exists_outputFeedbackParams {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (hReg : AssumpRegulator sys)
    (hDet : ∀ i : Fin N, Matrix.IsContinuousDetectable (sys.A i) (sys.C i))
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    ∃ P : OutputFeedbackParams sys, P.γ₁ = γ₁ ∧ P.γ₂ = γ₂ := by
  obtain ⟨P₀, h1, h2⟩ := exists_stateFeedbackParams hReg hγ₁ hγ₂
  have hH : ∀ i : Fin N, ∃ H_i : Matrix (Fin (n i)) (Fin q) ℝ,
      (sys.A i - H_i * sys.C i).IsHurwitzStable := fun i ↦ by
    obtain ⟨H₀, hH₀⟩ := Matrix.isContinuousDetectable_iff.mp (hDet i)
    refine ⟨-H₀, ?_⟩
    simpa only [Matrix.neg_mul, sub_neg_eq_add] using hH₀
  choose H hH_hurwitz using hH
  exact ⟨⟨P₀, H, hH_hurwitz⟩, h1, h2⟩

end RegulatorEquations

section NominalEquilibrium

/-- Equilibrium condition for the nominal auxiliary closed-loop system parameterized by a
positive left zero-eigenvector `r : Fin N → ℝ` of `A.outLaplacian`. -/
structure IsNominalEquilibrium {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    (sys : HeteroMAS N p n q) (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) (P : StateFeedbackParams sys)
    (r : Fin N → ℝ)
    (xBar : ∀ i : Fin N, Fin (n i) → ℝ)
    (ρBar vBar : Fin N → Fin q → ℝ) : Prop where
  /-- State equilibrium condition `(A_i - B_i K_i)(x̄_i - Ψ_i ρ̄_i) = 0`. -/
  state_eq : ∀ i : Fin N,
    (sys.A i - sys.B i * P.K i) *ᵥ (xBar i - P.Psi i *ᵥ ρBar i) = 0
  /-- Auxiliary variable equilibrium condition `-(r_i)⁻¹ ∇ f_i(C_i x̄_i) - γ_2 v̄_i = 0`. -/
  rho_eq : ∀ i : Fin N,
    -((r i)⁻¹ • (gradient (f i) (WithLp.toLp 2 (sys.C i *ᵥ xBar i))).ofLp) -
      P.γ₂ • vBar i = 0
  /-- Integrator equilibrium condition `γ_1 ∑_j a_{ij} (C_i x̄_i - C_j x̄_j) = 0`. -/
  v_eq : ∀ i : Fin N,
    P.γ₁ • (∑ j : Fin N, A i j • (sys.C i *ᵥ xBar i - sys.C j *ᵥ xBar j)) = 0

/-- Explicit equilibrium state vector `x̄_i = Ψ_i y*`. -/
noncomputable def eqXBar {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)]
    (P : StateFeedbackParams sys) (i : Fin N) : Fin (n i) → ℝ :=
  P.Psi i *ᵥ (yStar f hCost).ofLp

/-- Explicit equilibrium auxiliary vector `ρ̄_i = y*`. -/
noncomputable def eqRhoBar {N q : ℕ} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)]
    (_i : Fin N) : Fin q → ℝ :=
  (yStar f hCost).ofLp

/-- Explicit equilibrium integral vector `v̄_i = -(γ_2⁻¹ r_i⁻¹) ∇ f_i(y*)`. -/
noncomputable def eqVBar {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)]
    (P : StateFeedbackParams sys) (r : Fin N → ℝ) (i : Fin N) : Fin q → ℝ :=
  -(P.γ₂⁻¹ * (r i)⁻¹) • (gradient (f i) (yStar f hCost)).ofLp

/-- At the explicit equilibrium `eqXBar`, every agent output equals `y*`. -/
theorem output_eqXBar {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)]
    (P : StateFeedbackParams sys) (i : Fin N) :
    sys.C i *ᵥ eqXBar f hCost P i = (yStar f hCost).ofLp := by
  rw [eqXBar, Matrix.mulVec_mulVec, P.triplet_valid.outputEq i, Matrix.one_mulVec]

/-- The explicit point `(eqXBar, eqRhoBar, eqVBar)` satisfies `IsNominalEquilibrium`. -/
theorem isNominalEquilibrium_eqPoint {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (A : Matrix (Fin N) (Fin N) ℝ)
    (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ) {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) [Nonempty (Fin N)]
    (P : StateFeedbackParams sys) (r : Fin N → ℝ) :
    IsNominalEquilibrium sys A f P r
      (eqXBar f hCost P) (eqRhoBar f hCost) (eqVBar f hCost P r) where
  state_eq i := by
    simp [eqXBar, eqRhoBar]
  rho_eq i := by
    rw [output_eqXBar, WithLp.toLp_ofLp, eqVBar, neg_smul, smul_neg, smul_smul,
      ← mul_assoc, mul_inv_cancel₀ P.γ₂_pos.ne', one_mul, sub_neg_eq_add, neg_add_cancel]
  v_eq i := by
    simp [output_eqXBar]

/-- The explicit equilibrium `eqVBar` satisfies the weighted zero-sum invariant
`∑ i, r i • eqVBar f hCost P r i = 0`. -/
theorem sum_smul_eqVBar {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} (f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ)
    {m M : Fin N → ℝ} (hCost : AssumpCost f m M) [Nonempty (Fin N)]
    (P : StateFeedbackParams sys) {r : Fin N → ℝ} (hr_pos : ∀ i : Fin N, 0 < r i) :
    ∑ i : Fin N, r i • eqVBar f hCost P r i = 0 := by
  have hterm : ∀ i : Fin N,
      r i • eqVBar f hCost P r i = -(P.γ₂⁻¹ • (gradient (f i) (yStar f hCost)).ofLp) := by
    intro i
    rw [eqVBar, neg_smul, smul_neg, smul_smul, mul_comm (r i), mul_assoc,
      inv_mul_cancel₀ (hr_pos i).ne', mul_one]
  simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.smul_sum]
  have hsum_ofLp : ∑ i : Fin N, (gradient (f i) (yStar f hCost)).ofLp = 0 := by
    ext k
    have hk := congrFun (congrArg WithLp.ofLp (sum_gradient_yStar hCost)) k
    simpa only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_zero, Pi.zero_apply] using hk
  rw [hsum_ofLp, smul_zero, neg_zero]

/-- Optimality and uniqueness characterization for any equilibrium `(x̄, ρ̄, v̄)` of the nominal
subsystem satisfying `∑ i, r i • v̄ i = 0` (`arXiv.tex:304-322`; along closed-loop trajectories
with `v(0) = 0`, `r ᵥ* A.outLaplacian = 0` gives `∑ i, r i • v̄ i = 0`): every agent output
`C_i x̄_i` equals `y*`, `C x̄` is the optimal solution of the lifted problem, and `(x̄, ρ̄, v̄)`
coincides with `(eqXBar, eqRhoBar, eqVBar)`. -/
theorem lemma6_equilibrium_optimality {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A)
    (P : StateFeedbackParams sys) {r : Fin N → ℝ}
    (hr_pos : ∀ i : Fin N, 0 < r i)
    {xBar : ∀ i : Fin N, Fin (n i) → ℝ} {ρBar vBar : Fin N → Fin q → ℝ}
    (hEq : IsNominalEquilibrium sys A f P r xBar ρBar vBar)
    (hv_sum : ∑ i : Fin N, r i • vBar i = 0) :
    have := hG.nonempty_agents
    (∀ i : Fin N, sys.C i *ᵥ xBar i = (yStar f hCost).ofLp) ∧
      (agentOutput sys xBar ∈ consensusSet A q ∧
        IsMinOn (liftCost f) (consensusSet A q) (agentOutput sys xBar)) ∧
      xBar = eqXBar f hCost P ∧
      ρBar = eqRhoBar f hCost ∧
      vBar = eqVBar f hCost P r := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  have hcons : agentOutput sys xBar ∈ consensusSet A q := by
    rw [mem_consensusSet_iff]
    ext ⟨i, k⟩
    rw [outLaplacian_kronecker_one_mulVec_apply, Matrix.outLaplacian_mulVec_apply, Pi.zero_apply]
    have hveq := congrFun (hEq.v_eq i) k
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply, Pi.zero_apply,
      mul_eq_zero, P.γ₁_pos.ne', false_or] at hveq
    simpa only [agentOutput_apply] using hveq
  obtain ⟨τ, hτ⟩ := (mem_consensusSet_iff_exists_replicateOut hG (agentOutput sys xBar)).mp hcons
  have hCi : ∀ i : Fin N, sys.C i *ᵥ xBar i = τ := fun i ↦ by
    ext k
    have hik := congrFun hτ (i, k)
    simpa only [agentOutput_apply, replicateOut_apply] using hik
  have hgrad_i : ∀ i : Fin N,
      (gradient (f i) (WithLp.toLp 2 τ)).ofLp = -(P.γ₂ • (r i • vBar i)) := by
    intro i
    have hrho := hEq.rho_eq i
    rw [hCi i, sub_eq_zero, neg_eq_iff_eq_neg] at hrho
    have hsmul := congrArg (r i • ·) hrho
    rw [smul_smul, mul_inv_cancel₀ (hr_pos i).ne', one_smul, smul_neg,
      smul_comm (r i) P.γ₂] at hsmul
    exact hsmul
  have hsum_grad : ∑ i : Fin N, gradient (f i) (WithLp.toLp 2 τ) = 0 := by
    ext k
    have hsum_k :
        ∑ i : Fin N, (gradient (f i) (WithLp.toLp 2 τ)).ofLp k = 0 := by
      simp_rw [fun i ↦ congrFun (hgrad_i i) k, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hvk := congrFun hv_sum k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hvk
      rw [hvk, mul_zero, neg_zero]
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] using hsum_k
  have hτ_eq : τ = (yStar f hCost).ofLp := by
    have hE := eq_yStar_of_sum_gradient_eq_zero hCost hsum_grad
    simpa only [WithLp.ofLp_toLp] using congrArg WithLp.ofLp hE
  have hCy : ∀ i : Fin N, sys.C i *ᵥ xBar i = (yStar f hCost).ofLp := fun i ↦
    (hCi i).trans hτ_eq
  have hOut_eq : agentOutput sys xBar = replicateOut N (yStar f hCost).ofLp := by
    ext ⟨i, k⟩
    simp only [agentOutput_apply, replicateOut_apply, hCy i]
  have hOut_opt :
      agentOutput sys xBar ∈ consensusSet A q ∧
        IsMinOn (liftCost f) (consensusSet A q) (agentOutput sys xBar) :=
    (isMinOn_liftCost_consensusSet_iff_eq_yStar hG hCost (agentOutput sys xBar)).mpr hOut_eq
  have hx_diff : ∀ i : Fin N, xBar i = P.Psi i *ᵥ ρBar i := fun i ↦
    sub_eq_zero.mp ((P.hurwitz_K i).mulVec_bijective.1
      (by rw [hEq.state_eq i, Matrix.mulVec_zero]))
  have hρ_eq : ρBar = eqRhoBar f hCost := by
    ext i : 1
    have h1 := congrArg (sys.C i *ᵥ ·) (hx_diff i)
    rw [hCy i, Matrix.mulVec_mulVec, P.triplet_valid.outputEq i, Matrix.one_mulVec] at h1
    exact h1.symm
  have hx_eq : xBar = eqXBar f hCost P := by
    ext i : 1
    rw [hx_diff i, hρ_eq, eqRhoBar, eqXBar]
  have hv_eq : vBar = eqVBar f hCost P r := by
    ext i : 1
    have hrho := hEq.rho_eq i
    rw [hCy i, WithLp.toLp_ofLp, sub_eq_zero, neg_eq_iff_eq_neg] at hrho
    have hsmul := congrArg (P.γ₂⁻¹ • ·) hrho
    rw [smul_smul, smul_neg, smul_smul, inv_mul_cancel₀ P.γ₂_pos.ne', one_smul] at hsmul
    rw [eqVBar, neg_smul, hsmul, neg_neg]
  exact ⟨hCy, hOut_opt, hx_eq, hρ_eq, hv_eq⟩

/-- Complete existence and uniqueness characterization of the nominal equilibrium satisfying the
weighted zero-sum invariant `∑ i, r i • v̄ i = 0`. -/
theorem isNominalEquilibrium_iff_eqPoint {N : ℕ} {p n : Fin N → ℕ} {q : ℕ}
    {sys : HeteroMAS N p n q} {A : Matrix (Fin N) (Fin N) ℝ}
    {f : Fin N → EuclideanSpace ℝ (Fin q) → ℝ} {m M : Fin N → ℝ}
    (hCost : AssumpCost f m M) (hG : AssumpGraph A)
    (P : StateFeedbackParams sys) {r : Fin N → ℝ}
    (hr_pos : ∀ i : Fin N, 0 < r i)
    (xBar : ∀ i : Fin N, Fin (n i) → ℝ) (ρBar vBar : Fin N → Fin q → ℝ) :
    have := hG.nonempty_agents
    (IsNominalEquilibrium sys A f P r xBar ρBar vBar ∧ ∑ i : Fin N, r i • vBar i = 0) ↔
      xBar = eqXBar f hCost P ∧ ρBar = eqRhoBar f hCost ∧ vBar = eqVBar f hCost P r := by
  have : Nonempty (Fin N) := hG.nonempty_agents
  refine ⟨fun ⟨hEq, hv⟩ ↦ ?_, ?_⟩
  · obtain ⟨_, _, hx, hρ, hv'⟩ :=
      lemma6_equilibrium_optimality hCost hG P hr_pos hEq hv
    exact ⟨hx, hρ, hv'⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨isNominalEquilibrium_eqPoint A f hCost P r, sum_smul_eqVBar f hCost P hr_pos⟩

end NominalEquilibrium

end Papers.arxiv_2111_08471
