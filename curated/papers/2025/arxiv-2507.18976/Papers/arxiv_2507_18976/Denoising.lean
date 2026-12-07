module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costanza Conti, Sergio López-Ureña,
   Dionisio F. Yáñez, "Weighted least squares subdivision schemes for noisy data on triangular
   meshes", arXiv:2507.18976, https://arxiv.org/abs/2507.18976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.VarianceSumBounds
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2507_18976.Approximation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.HasLawExists

/-!
# Denoising Capability, Variance Contraction, and Noisy-Data MSE Bounds

This module formalizes Section 4.5 (noise variance reduction, contraction factor $\theta$,
regional strict contraction under positive weights and multi-point stencils, convex-hull boundary
analysis, and combined signal-plus-noise MSE bounds) together with non-degenerate probability and
triangulation witnesses for Conti, López-Ureña, and Yáñez, *Weighted least squares subdivision
schemes for noisy data on triangular meshes* (`arXiv:2507.18976`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_18976.thetaFiniteOn`, `thetaFinite`, `thetaUniform`: level-$0$ noise
  contraction factors on subsets of level-$1$ vertices, finite triangulations, and uniform grids.
* `Papers.arxiv_2507_18976.sum_lBallAlpha_sq_lt_one`, `thetaFiniteOn_nonneg`,
  `thetaFiniteOn_le_one`, `thetaFiniteOn_lt_one`, `thetaFinite_nonneg`, `thetaFinite_le_one`,
  `thetaFinite_eq_one_of_nonneg`, `not_forall_lBallAlpha_pos`, `thetaUniform_pos`,
  `thetaUniform_lt_one`: bounds on $\theta$, regional strict contraction $\theta_S < 1$, universal
  hull-vertex identity $\theta = 1$ under global nonnegativity on finite triangulations, and
  unconditional strict contraction $\theta < 1$ on uniform grids.
* `Papers.arxiv_2507_18976.denoising_linear_split_finite`, `denoising_mean_zero_finite`,
  `denoising_variance_le_level_one_on`, `denoising_variance_le_finite`,
  `denoising_mse_bound_finite`: signal-plus-noise linearity, unbiasedness, regional level-$1$ and
  iterated variance contraction, and combined $O(h^4) + \theta \sigma^2$ MSE bound.
* `Papers.arxiv_2507_18976.denoising_linear_split_uniform`, `denoising_mean_zero_uniform`,
  `denoising_variance_le_uniform`, `denoising_mse_bound_uniform`: unconditional uniform-grid
  denoising and mean squared error bounds.
* `Papers.arxiv_2507_18976.rademacherBoolMeasure`, `rademacherMeasure`, `rademacherNoise`,
  `rademacherNoise_props`, `equilateralGrid_denoising_witness`, `rectGrid_denoising_witness`,
  `hexagonTriangulation`, `hexagonTriangulation_interior_theta_lt_one`,
  `unitRightTriangulation_corner_theta_eq_one`, `unitRightTriangulation_denoising_mse_witness`:
  concrete non-vacuity and boundary-sharpness witnesses under i.i.d. Rademacher noise.

## Source correspondence

* Section 4.5 (Proposition and Remark on noise reduction):
  `thetaFiniteOn`, `thetaFinite`, `thetaUniform`, `sum_lBallAlpha_sq_lt_one`,
  `thetaFiniteOn_lt_one`, `thetaFinite_le_one`, `thetaFinite_eq_one_of_nonneg`,
  `thetaUniform_lt_one`, `denoising_linear_split_finite`, `denoising_variance_le_level_one_on`,
  `denoising_variance_le_finite`, `denoising_linear_split_uniform`,
  `denoising_variance_le_uniform`.
* Sections 4.4 and 4.5 combined signal-plus-noise error:
  `denoising_mse_bound_finite`, `denoising_mse_bound_uniform`.

## Formalization Notes

* In the Remark at the end of Section 4.5 (`arXiv:2507.18976`), strict noise contraction
  $\theta < 1$ is deduced from $|\mathcal{B}^{1,\ell}| > 1$ and $\alpha^{1,\ell}_i > 0$ for all
  level-$1$ indices $\ell$ and stencil vertices $i$. On any `FiniteTriangulation` $T$ with
  `T.meshDiam < L` and $W > 0$ on $[0, 1)$, however, every vertex $v_{\max} \in V^0$ maximizing
  $\|v\|^2$ persists in $V^1$, and affine reproduction together with $\alpha \ge 0$ forces
  $\alpha_{v_{\max}} = 1$ and $\alpha_v = 0$ for all $v \ne v_{\max}$, so global strict
  positivity cannot hold across all of $V^1$ and `thetaFinite T W L = 1` whenever level-$0$
  weights are nonnegative (`thetaFinite_eq_one_of_nonneg`, `not_forall_lBallAlpha_pos`; see
  `README.md#formalization-notes`). Pointwise and regional strict contraction
  (`sum_lBallAlpha_sq_lt_one`, `thetaFiniteOn_lt_one`, `denoising_variance_le_level_one_on`) hold
  on every nonempty interior subset $S \subseteq V^1$ with multi-point stencils and positive
  weights (witnessed on `hexagonTriangulation` with $\theta_{\{0\}} = 1 / 7 < 1$ in
  `hexagonTriangulation_interior_theta_lt_one`), and unconditionally on uniform grids
  (`thetaUniform_lt_one`).
-/

public section

namespace Papers.arxiv_2507_18976

open scoped BigOperators ProbabilityTheory
open MeasureTheory ProbabilityTheory

/-! ### Contraction factors, regional strict contraction, and hull analysis -/

/-- Level-$0$ noise variance contraction factor $\theta_S$ over a nonempty vertex subset
`S : Finset R2` of a finite triangulation. -/
noncomputable def thetaFiniteOn (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ)
    (S : Finset R2) (hS : S.Nonempty) : ℝ :=
  S.sup' hS fun vHat ↦
    ∑ v ∈ lBallStencil T.vertices L 0 vHat, (lBallAlpha T.vertices W L 0 vHat v) ^ 2

/-- Definitional unfolding of `thetaFiniteOn`. -/
theorem thetaFiniteOn_def (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ)
    (S : Finset R2) (hS : S.Nonempty) :
    thetaFiniteOn T W L S hS = S.sup' hS fun vHat ↦
      ∑ v ∈ lBallStencil T.vertices L 0 vHat, (lBallAlpha T.vertices W L 0 vHat v) ^ 2 := by rfl

/-- Level-$0$ noise variance contraction factor $\theta$ on a finite triangulation. -/
noncomputable def thetaFinite (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) : ℝ :=
  ((iterRefine T 1).vertices).sup' (iterRefine_vertices_nonempty T 1) fun vHat ↦
    ∑ v ∈ lBallStencil T.vertices L 0 vHat, (lBallAlpha T.vertices W L 0 vHat v) ^ 2

/-- Definitional unfolding of `thetaFinite`. -/
theorem thetaFinite_def (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) :
    thetaFinite T W L = ((iterRefine T 1).vertices).sup' (iterRefine_vertices_nonempty T 1)
      fun vHat ↦ ∑ v ∈ lBallStencil T.vertices L 0 vHat,
        (lBallAlpha T.vertices W L 0 vHat v) ^ 2 := by rfl

/-- `thetaFinite` agrees with `thetaFiniteOn` evaluated on `(iterRefine T 1).vertices`. -/
theorem thetaFinite_eq_thetaFiniteOn (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) :
    thetaFinite T W L =
      thetaFiniteOn T W L (iterRefine T 1).vertices (iterRefine_vertices_nonempty T 1) := by rfl

/-- Level-$0$ noise variance contraction factor $\theta$ on a uniform grid, computed as the
maximum over the four parity classes $\{0, 1\}^2$. -/
noncomputable def thetaUniform (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) : ℝ :=
  (({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)).sup' ⟨(0, 0), by simp⟩ fun r ↦
    ∑ i ∈ uniformStencil G L 0 r, (uniformAlpha G W L 0 r i) ^ 2

/-- Definitional unfolding of `thetaUniform`. -/
theorem thetaUniform_def (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) :
    thetaUniform G W L = (({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)).sup' ⟨(0, 0), by simp⟩
      fun r ↦ ∑ i ∈ uniformStencil G L 0 r, (uniformAlpha G W L 0 r i) ^ 2 := by rfl

/-- `thetaFiniteOn` is always nonnegative. -/
theorem thetaFiniteOn_nonneg (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ)
    (S : Finset R2) (hS : S.Nonempty) : 0 ≤ thetaFiniteOn T W L S hS := by
  rw [thetaFiniteOn_def]
  obtain ⟨vHat, hvHat⟩ := hS
  exact (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (Finset.le_sup'
    (fun u ↦ ∑ v ∈ lBallStencil T.vertices L 0 u, (lBallAlpha T.vertices W L 0 u v) ^ 2) hvHat)

/-- `thetaFinite` is always nonnegative. -/
theorem thetaFinite_nonneg (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) :
    0 ≤ thetaFinite T W L := by
  rw [thetaFinite_eq_thetaFiniteOn]; exact thetaFiniteOn_nonneg T W L _ _

/-- Under well-posedness (`T.meshDiam < L`, `W > 0` on `[0, 1)`) and nonnegative level-$0$
weights on `S ⊆ (iterRefine T 1).vertices`, `thetaFiniteOn T W L S hS ≤ 1`. -/
theorem thetaFiniteOn_le_one (T : FiniteTriangulation) {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    {S : Finset R2} (hS : S.Nonempty) (hsub : S ⊆ (iterRefine T 1).vertices)
    (hnonneg : ∀ vHat ∈ S,
      ∀ v ∈ lBallStencil T.vertices L 0 vHat, 0 ≤ lBallAlpha T.vertices W L 0 vHat v) :
    thetaFiniteOn T W L S hS ≤ 1 := by
  rw [thetaFiniteOn_def]
  refine Finset.sup'_le _ _ fun vHat hvHat ↦ ?_
  have hsum1 := sum_lBallAlpha_eq_one hL hW 0 (hsub hvHat)
  rw [iterRefine_zero] at hsum1
  calc
    ∑ v ∈ lBallStencil T.vertices L 0 vHat, (lBallAlpha T.vertices W L 0 vHat v) ^ 2
        ≤ ∑ v ∈ lBallStencil T.vertices L 0 vHat, lBallAlpha T.vertices W L 0 vHat v := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have h0 := hnonneg vHat hvHat v hv
          have h1 : lBallAlpha T.vertices W L 0 vHat v ≤ 1 := by
            rw [← hsum1]; exact Finset.single_le_sum (fun u hu ↦ hnonneg vHat hvHat u hu) hv
          nlinarith
    _ = 1 := hsum1

/-- Under well-posedness (`T.meshDiam < L`, `W > 0` on `[0, 1)`) and nonnegative level-$0$
weights, `thetaFinite T W L ≤ 1`. -/
theorem thetaFinite_le_one (T : FiniteTriangulation) {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    (hnonneg : ∀ vHat ∈ (iterRefine T 1).vertices,
      ∀ v ∈ lBallStencil T.vertices L 0 vHat, 0 ≤ lBallAlpha T.vertices W L 0 vHat v) :
    thetaFinite T W L ≤ 1 := by
  rw [thetaFinite_eq_thetaFiniteOn]; exact thetaFiniteOn_le_one T hL hW _ Finset.Subset.rfl hnonneg

private lemma sum_sq_lt_one_of_sum_eq_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (hcard : 1 < s.card) (hpos : ∀ x ∈ s, 0 < f x) (hsum : ∑ x ∈ s, f x = 1) :
    ∑ x ∈ s, (f x) ^ 2 < 1 := by
  classical
  have hlt1 : ∀ x ∈ s, f x < 1 := fun x hx ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ s, y ≠ x :=
      if hax : a = x then ⟨b, hb, fun h ↦ hab (hax.trans h.symm)⟩ else ⟨a, ha, hax⟩
    have hpair : f x + f y ≤ 1 := by
      rw [← hsum, ← Finset.sum_pair hyx.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption) (fun z hz _ ↦ (hpos z hz).le)
    linarith [hpos y hy]
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (lt_trans zero_lt_one hcard)
  calc
    ∑ x ∈ s, (f x) ^ 2 < ∑ x ∈ s, f x :=
      Finset.sum_lt_sum (fun x hx ↦ by nlinarith [(hpos x hx).le, (hlt1 x hx).le])
        ⟨x₀, hx₀, by nlinarith [hpos x₀ hx₀, hlt1 x₀ hx₀]⟩
    _ = 1 := hsum

/-- Pointwise strict contraction: at any level-$1$ vertex `vHat` whose level-$0$ stencil has more
than one vertex and strictly positive subdivision weights, the sum of squared weights is strictly
less than `1`. -/
theorem sum_lBallAlpha_sq_lt_one (T : FiniteTriangulation) {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    {vHat : R2} (hvHat : vHat ∈ (iterRefine T 1).vertices)
    (hcard : 1 < (lBallStencil T.vertices L 0 vHat).card)
    (hpos : ∀ v ∈ lBallStencil T.vertices L 0 vHat, 0 < lBallAlpha T.vertices W L 0 vHat v) :
    ∑ v ∈ lBallStencil T.vertices L 0 vHat, (lBallAlpha T.vertices W L 0 vHat v) ^ 2 < 1 := by
  have hsum1 := sum_lBallAlpha_eq_one hL hW 0 hvHat; rw [iterRefine_zero] at hsum1
  exact sum_sq_lt_one_of_sum_eq_one hcard hpos hsum1

/-- Regional strict contraction: on any nonempty subset `S ⊆ (iterRefine T 1).vertices` where
every vertex has a multi-point stencil and strictly positive level-$0$ weights,
`thetaFiniteOn T W L S hS < 1`. -/
theorem thetaFiniteOn_lt_one (T : FiniteTriangulation) {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    {S : Finset R2} (hS : S.Nonempty) (hsub : S ⊆ (iterRefine T 1).vertices)
    (hcard : ∀ vHat ∈ S, 1 < (lBallStencil T.vertices L 0 vHat).card)
    (hpos : ∀ vHat ∈ S,
      ∀ v ∈ lBallStencil T.vertices L 0 vHat, 0 < lBallAlpha T.vertices W L 0 vHat v) :
    thetaFiniteOn T W L S hS < 1 := by
  rw [thetaFiniteOn_def]
  exact (Finset.sup'_lt_iff hS).mpr fun vHat hvHat ↦
    sum_lBallAlpha_sq_lt_one T hL hW (hsub hvHat) (hcard vHat hvHat) (hpos vHat hvHat)

/-- Extreme-hull obstruction on finite triangulations: whenever `T.meshDiam < L`, `W > 0` on
`[0, 1)`, and all level-$0$ weights on `(iterRefine T 1).vertices` are nonnegative, maximizing
`v ↦ v 0 ^ 2 + v 1 ^ 2` over `T.vertices` forces `lBallAlpha = 1` at that extreme vertex and `0`
elsewhere, so `thetaFinite T W L = 1`. -/
theorem thetaFinite_eq_one_of_nonneg (T : FiniteTriangulation) {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    (hnonneg : ∀ vHat ∈ (iterRefine T 1).vertices,
      ∀ v ∈ lBallStencil T.vertices L 0 vHat, 0 ≤ lBallAlpha T.vertices W L 0 vHat v) :
    thetaFinite T W L = 1 := by
  refine le_antisymm (thetaFinite_le_one T hL hW hnonneg) ?_
  let q : R2 → ℝ := fun v ↦ v 0 ^ 2 + v 1 ^ 2
  obtain ⟨vMax, hvMax0, hvMax_le⟩ :=
    Finset.exists_max_image T.vertices q (iterRefine_vertices_nonempty T 0)
  have hvMax1 : vMax ∈ (iterRefine T 1).vertices := vertices_subset_refineMesh T hvMax0
  have hvMax_sten : vMax ∈ lBallStencil T.vertices L 0 vMax :=
    (mem_lBallStencil_iff _ _ _ _ _).mpr ⟨hvMax0, by simp [lt_trans T.meshDiam_pos hL]⟩
  let p : Fin 3 → ℝ := ![0, vMax 0, vMax 1]
  have hrep := subdivStep_affine_reproduction hL hW p 0 (z := affinePolyEval p) (fun _ _ ↦ rfl)
    hvMax1
  rw [subdivStep_def, iterRefine_zero] at hrep
  have hp_val : ∀ u : R2, affinePolyEval p u = vMax 0 * u 0 + vMax 1 * u 1 := fun u ↦ by
    simp [p, affinePolyEval_def]
  have hsum1 := sum_lBallAlpha_eq_one hL hW 0 hvMax1; rw [iterRefine_zero] at hsum1
  have hzero_sum : ∑ v ∈ lBallStencil T.vertices L 0 vMax,
      lBallAlpha T.vertices W L 0 vMax v * (q vMax - affinePolyEval p v) = 0 := by
    have hsplit : ∑ v ∈ lBallStencil T.vertices L 0 vMax,
        lBallAlpha T.vertices W L 0 vMax v * (q vMax - affinePolyEval p v) =
        (∑ v ∈ lBallStencil T.vertices L 0 vMax, lBallAlpha T.vertices W L 0 vMax v) * q vMax -
          ∑ v ∈ lBallStencil T.vertices L 0 vMax,
            lBallAlpha T.vertices W L 0 vMax v * affinePolyEval p v := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hsum1, one_mul, hrep, hp_val]; dsimp [q]; ring
  have hterm_nonneg : ∀ v ∈ lBallStencil T.vertices L 0 vMax,
      0 ≤ lBallAlpha T.vertices W L 0 vMax v * (q vMax - affinePolyEval p v) := fun v hv ↦ by
    refine mul_nonneg (hnonneg vMax hvMax1 v hv) ?_
    have hqv : q v ≤ q vMax := hvMax_le v ((mem_lBallStencil_iff _ L 0 vMax v).mp hv).1
    rw [hp_val]; dsimp [q] at hqv ⊢; nlinarith [sq_nonneg (v 0 - vMax 0), sq_nonneg (v 1 - vMax 1)]
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hzero_sum
  have hother_zero : ∀ v ∈ lBallStencil T.vertices L 0 vMax, v ≠ vMax →
      lBallAlpha T.vertices W L 0 vMax v = 0 := fun v hv hne ↦ by
    have hqv : q v ≤ q vMax := hvMax_le v ((mem_lBallStencil_iff _ L 0 vMax v).mp hv).1
    have hcoord : v 0 ≠ vMax 0 ∨ v 1 ≠ vMax 1 := by
      by_contra hnot; push Not at hnot; apply hne
      ext i; fin_cases i <;> [exact hnot.1; exact hnot.2]
    have hdist_pos : 0 < (v 0 - vMax 0) ^ 2 + (v 1 - vMax 1) ^ 2 :=
      hcoord.elim
        (fun h0 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h0)) (sq_nonneg _))
        (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)))
    have hgap_pos : 0 < q vMax - affinePolyEval p v := by rw [hp_val]; dsimp [q] at hqv ⊢; linarith
    exact (mul_eq_zero.mp (hall_zero v hv)).resolve_right hgap_pos.ne'
  have halpha_max : lBallAlpha T.vertices W L 0 vMax vMax = 1 := by
    rw [← hsum1, Finset.sum_eq_single vMax (fun v hv hne ↦ hother_zero v hv hne)
      (fun hnot ↦ absurd hvMax_sten hnot)]
  have hsq_ge : 1 ≤ ∑ v ∈ lBallStencil T.vertices L 0 vMax,
      (lBallAlpha T.vertices W L 0 vMax v) ^ 2 := by
    rw [show (1 : ℝ) = (lBallAlpha T.vertices W L 0 vMax vMax) ^ 2 by rw [halpha_max, one_pow]]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hvMax_sten
  rw [thetaFinite_def]
  exact hsq_ge.trans (Finset.le_sup' (fun u ↦
    ∑ v ∈ lBallStencil T.vertices L 0 u, (lBallAlpha T.vertices W L 0 u v) ^ 2) hvMax1)

/-- Mutual inconsistency of global strict weight positivity on finite triangulations: whenever
`T.meshDiam < L` and `W > 0` on `[0, 1)`, level-$0$ subdivision weights cannot be strictly
positive across all vertices of `(iterRefine T 1).vertices`. -/
theorem not_forall_lBallAlpha_pos (T : FiniteTriangulation) {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t) :
    ¬ (∀ vHat ∈ (iterRefine T 1).vertices,
        ∀ v ∈ lBallStencil T.vertices L 0 vHat, 0 < lBallAlpha T.vertices W L 0 vHat v) := by
  intro hpos
  have heq1 := thetaFinite_eq_one_of_nonneg T hL hW
    (fun vHat hvHat v hv ↦ (hpos vHat hvHat v hv).le)
  have hcard : ∀ vHat ∈ (iterRefine T 1).vertices,
      1 < (lBallStencil T.vertices L 0 vHat).card := fun vHat hvHat ↦ by
    obtain ⟨a, ha, b, hb, _, _, hdet⟩ := three_noncollinear_in_lBallStencil_of_diam_lt hL 0 hvHat
    rw [iterRefine_zero] at ha hb
    exact Finset.one_lt_card.mpr ⟨a, ha, b, hb, fun h ↦ hdet (by rw [h, det3Pts_self_left])⟩
  have hlt1 := thetaFiniteOn_lt_one T hL hW (iterRefine_vertices_nonempty T 1)
    Finset.Subset.rfl hcard hpos
  rw [← thetaFinite_eq_thetaFiniteOn, heq1] at hlt1
  exact lt_irrefl 1 hlt1

private lemma parity_split (l : ℤ × ℤ) :
    l = (2 * (l.1 / 2) + l.1 % 2, 2 * (l.2 / 2) + l.2 % 2) ∧
      l.1 % 2 ∈ ({0, 1} : Set ℤ) ∧ l.2 % 2 ∈ ({0, 1} : Set ℤ) :=
  ⟨Prod.ext (by omega) (by omega),
    by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega,
    by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega⟩

/-- For any refinement level `k` and index `l : ℤ × ℤ`, the sum of squared uniform-grid weights
equals the level-`0` sum at the parity representative `(l.1 % 2, l.2 % 2)`. -/
theorem sum_uniformAlpha_sq_eq_parity (G : UniformGrid) {W : ℝ → ℝ} {L : ℝ}
    (hL : G.diam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t) (k : ℕ) (l : ℤ × ℤ) :
    ∑ i ∈ uniformStencil G L k l, (uniformAlpha G W L k l i) ^ 2 =
      ∑ j ∈ uniformStencil G L 0 (l.1 % 2, l.2 % 2),
        (uniformAlpha G W L 0 (l.1 % 2, l.2 % 2) j) ^ 2 := by
  obtain ⟨hl, _, _⟩ := parity_split l
  rw [uniformStencil_eq_image_parity G L k l (l.1 / 2, l.2 / 2) (l.1 % 2, l.2 % 2) hl,
    Finset.sum_image]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [uniformAlpha_parity G hL hW k l (j + (l.1 / 2, l.2 / 2))
      (l.1 / 2, l.2 / 2) (l.1 % 2, l.2 % 2) hl,
      show j + (l.1 / 2, l.2 / 2) - (l.1 / 2, l.2 / 2) = j by ext <;> simp]
  · intro a _ b _ hab
    have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2; ext <;> omega

/-- Every uniform-grid sum of squared weights is bounded above by `thetaUniform G W L`. -/
theorem sum_uniformAlpha_sq_le_thetaUniform (G : UniformGrid) {W : ℝ → ℝ} {L : ℝ}
    (hL : G.diam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t) (k : ℕ) (l : ℤ × ℤ) :
    ∑ i ∈ uniformStencil G L k l, (uniformAlpha G W L k l i) ^ 2 ≤ thetaUniform G W L := by
  rw [sum_uniformAlpha_sq_eq_parity G hL hW k l, thetaUniform_def]
  obtain ⟨_, hr1, hr2⟩ := parity_split l
  have hmem : (l.1 % 2, l.2 % 2) ∈ ({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ) := by
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1 hr2; exact ⟨hr1, hr2⟩
  exact Finset.le_sup' (fun r ↦ ∑ i ∈ uniformStencil G L 0 r, (uniformAlpha G W L 0 r i) ^ 2) hmem

/-- On a uniform grid with `G.diam < L` and `W > 0` on `[0, 1)`, `0 < thetaUniform G W L`. -/
theorem thetaUniform_pos (G : UniformGrid) {W : ℝ → ℝ} {L : ℝ}
    (hL : G.diam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t) :
    0 < thetaUniform G W L := by
  have h00 : (0, 0) ∈ uniformStencil G L 0 (0, 0) :=
    (tmh_uniform G hL hW).1 (0, 0) (by simp) (by simp) |>.1
  have hpos : 0 < ∑ i ∈ uniformStencil G L 0 (0, 0), (uniformAlpha G W L 0 (0, 0) i) ^ 2 :=
    Finset.sum_pos (fun i hi ↦ sq_pos_of_pos (uniformAlpha_pos G hL hW hi)) ⟨(0, 0), h00⟩
  exact hpos.trans_le (sum_uniformAlpha_sq_le_thetaUniform G hL hW 0 (0, 0))

/-- On a uniform grid with `G.diam < L` and `W > 0` on `[0, 1)`, `thetaUniform G W L < 1`. -/
theorem thetaUniform_lt_one (G : UniformGrid) {W : ℝ → ℝ} {L : ℝ}
    (hL : G.diam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t) :
    thetaUniform G W L < 1 := by
  rw [thetaUniform_def]
  refine (Finset.sup'_lt_iff _).mpr fun r hr ↦ ?_
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hr
  have hsub := ((tmh_uniform G hL hW).1 r hr.1 hr.2).2.2
  have hcard : 1 < (uniformStencil G L 0 r).card :=
    Finset.one_lt_card.mpr ⟨(0, 0), hsub (by simp), (1, 0), hsub (by simp), by decide⟩
  exact sum_sq_lt_one_of_sum_eq_one hcard (fun i hi ↦ uniformAlpha_pos G hL hW hi)
    (sum_uniformAlpha_eq_one G hL hW 0 r)

/-! ### Linearity, unbiasedness, and variance contraction on finite triangulations -/

/-- Linearity of `subdivIter`: noisy initial data `f + ε` split additively into smoothed signal
`subdivIter T W L k f` plus filtered noise `subdivIter T W L k ε`. -/
theorem denoising_linear_split_finite (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ) :
    ∀ (k : ℕ) (f ε : R2 → ℝ) (v : R2),
      subdivIter T W L k (fun u ↦ f u + ε u) v = subdivIter T W L k f v + subdivIter T W L k ε v
  | 0, _, _, _ => by simp
  | k + 1, f, ε, v => by
    have hfun : subdivIter T W L k (fun u ↦ f u + ε u) =
        fun u ↦ subdivIter T W L k f u + subdivIter T W L k ε u :=
      funext (denoising_linear_split_finite T W L k f ε)
    rw [subdivIter_succ, subdivIter_succ, subdivIter_succ, hfun, subdivStep_def, subdivStep_def,
      subdivStep_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring

private lemma subdivIter_memLp_finite (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ε₀ : R2 → Ω → ℝ} (hmem : ∀ v ∈ T.vertices, MemLp (ε₀ v) 2 P) :
    ∀ (k : ℕ) (v : R2), v ∈ (iterRefine T k).vertices →
      MemLp (fun ω ↦ subdivIter T W L k (fun u ↦ ε₀ u ω) v) 2 P
  | 0, v, hv => hmem v hv
  | k + 1, vHat, _ => by
    have hsum : (fun ω ↦ subdivIter T W L (k + 1) (fun u ↦ ε₀ u ω) vHat) =
        ∑ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
          fun ω ↦ lBallAlpha (iterRefine T k).vertices W L k vHat v *
            subdivIter T W L k (fun u ↦ ε₀ u ω) v := by
      ext ω; simp [subdivIter_succ, subdivStep_def]
    rw [hsum]
    exact memLp_finsetSum' _ fun v hv ↦
      (subdivIter_memLp_finite T W L hmem k v
        ((mem_lBallStencil_iff _ L k vHat v).mp hv).1).const_mul _

/-- Mean-zero noise remains mean-zero under every iteration of `subdivIter`. -/
theorem denoising_mean_zero_finite (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ε₀ : R2 → Ω → ℝ} (hint : ∀ v ∈ T.vertices, Integrable (ε₀ v) P)
    (hmean : ∀ v ∈ T.vertices, ∫ ω, ε₀ v ω ∂P = 0) :
    ∀ (k : ℕ) (v : R2), v ∈ (iterRefine T k).vertices →
      Integrable (fun ω ↦ subdivIter T W L k (fun u ↦ ε₀ u ω) v) P ∧
        ∫ ω, subdivIter T W L k (fun u ↦ ε₀ u ω) v ∂P = 0
  | 0, v, hv => ⟨hint v hv, hmean v hv⟩
  | k + 1, vHat, _ => by
    have hsub : ∀ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
        Integrable (fun ω ↦ lBallAlpha (iterRefine T k).vertices W L k vHat v *
          subdivIter T W L k (fun u ↦ ε₀ u ω) v) P ∧
        ∫ ω, lBallAlpha (iterRefine T k).vertices W L k vHat v *
          subdivIter T W L k (fun u ↦ ε₀ u ω) v ∂P = 0 := fun v hv ↦ by
      obtain ⟨hi, hm⟩ := denoising_mean_zero_finite T W L hint hmean k v
        ((mem_lBallStencil_iff _ L k vHat v).mp hv).1
      exact ⟨hi.const_mul _, by rw [integral_const_mul, hm, mul_zero]⟩
    have heq : (fun ω ↦ subdivIter T W L (k + 1) (fun u ↦ ε₀ u ω) vHat) =
        fun ω ↦ ∑ v ∈ lBallStencil (iterRefine T k).vertices L k vHat,
          lBallAlpha (iterRefine T k).vertices W L k vHat v *
            subdivIter T W L k (fun u ↦ ε₀ u ω) v := by
      ext ω; rw [subdivIter_succ, subdivStep_def]
    rw [heq]; refine ⟨integrable_finsetSum _ fun v hv ↦ (hsub v hv).1, ?_⟩
    rw [integral_finsetSum _ fun v hv ↦ (hsub v hv).1]; exact Finset.sum_eq_zero fun v hv ↦
      (hsub v hv).2

/-- Regional level-$1$ variance contraction: for pairwise independent square-integrable noise on
`T.vertices` with variance `≤ σ2` (`0 ≤ σ2`), at every vertex `vHat ∈ S` the level-$1$ denoised
variance satisfies `Var[subdivIter T W L 1 ε₀ vHat; P] ≤ thetaFiniteOn T W L S hS * σ2`. -/
theorem denoising_variance_le_level_one_on (T : FiniteTriangulation) (W : ℝ → ℝ) (L : ℝ)
    (S : Finset R2) (hS : S.Nonempty) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε₀ : R2 → Ω → ℝ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (hmem : ∀ v ∈ T.vertices, MemLp (ε₀ v) 2 P)
    (hindep : (T.vertices : Set R2).Pairwise fun u v ↦ IndepFun (ε₀ u) (ε₀ v) P)
    (hvar : ∀ v ∈ T.vertices, Var[ε₀ v; P] ≤ σ2) {vHat : R2} (hvHat : vHat ∈ S) :
    Var[fun ω ↦ subdivIter T W L 1 (fun u ↦ ε₀ u ω) vHat; P] ≤
      thetaFiniteOn T W L S hS * σ2 := by
  have heq : (fun ω ↦ subdivIter T W L 1 (fun u ↦ ε₀ u ω) vHat) =
      ∑ v ∈ lBallStencil T.vertices L 0 vHat,
        fun ω ↦ lBallAlpha T.vertices W L 0 vHat v * ε₀ v ω := by
    ext ω; simp [subdivIter_succ, subdivStep_def]
  rw [heq, IndepFun.variance_sum]
  · have hterm : ∑ v ∈ lBallStencil T.vertices L 0 vHat,
        Var[fun ω ↦ lBallAlpha T.vertices W L 0 vHat v * ε₀ v ω; P] ≤
        (∑ v ∈ lBallStencil T.vertices L 0 vHat, (lBallAlpha T.vertices W L 0 vHat v) ^ 2) *
          σ2 := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [variance_const_mul]
      exact mul_le_mul_of_nonneg_left (hvar v ((mem_lBallStencil_iff _ L 0 vHat v).mp hv).1)
        (sq_nonneg _)
    rw [thetaFiniteOn_def]
    exact hterm.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' (fun u ↦
      ∑ v ∈ lBallStencil T.vertices L 0 u, (lBallAlpha T.vertices W L 0 u v) ^ 2) hvHat) hσ)
  · exact fun v hv ↦ (hmem v ((mem_lBallStencil_iff _ L 0 vHat v).mp hv).1).const_mul _
  · intro u hu v hv huv
    exact (hindep ((mem_lBallStencil_iff _ L 0 vHat u).mp hu).1
      ((mem_lBallStencil_iff _ L 0 vHat v).mp hv).1 huv).comp (by fun_prop) (by fun_prop)

/-- Noise variance contraction on a finite triangulation: if initial noise variables on
`T.vertices` are pairwise independent, square-integrable, and have variance `≤ σ2` (`0 ≤ σ2`),
and the subdivision weights through level `m` are nonnegative, then for every `vHat` at level
`m + 1`, `Var[subdivIter T W L (m + 1) ε₀ vHat; P] ≤ thetaFinite T W L * σ2`. -/
theorem denoising_variance_le_finite (T : FiniteTriangulation) {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε₀ : R2 → Ω → ℝ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (hmem : ∀ v ∈ T.vertices, MemLp (ε₀ v) 2 P)
    (hindep : (T.vertices : Set R2).Pairwise fun u v ↦ IndepFun (ε₀ u) (ε₀ v) P)
    (hvar : ∀ v ∈ T.vertices, Var[ε₀ v; P] ≤ σ2) :
    ∀ (m : ℕ),
      (∀ j ≤ m, ∀ vHat ∈ (iterRefine T (j + 1)).vertices,
        ∀ v ∈ lBallStencil (iterRefine T j).vertices L j vHat,
          0 ≤ lBallAlpha (iterRefine T j).vertices W L j vHat v) →
      ∀ vHat ∈ (iterRefine T (m + 1)).vertices,
        MemLp (fun ω ↦ subdivIter T W L (m + 1) (fun u ↦ ε₀ u ω) vHat) 2 P ∧
        Var[fun ω ↦ subdivIter T W L (m + 1) (fun u ↦ ε₀ u ω) vHat; P] ≤
          thetaFinite T W L * σ2
  | 0, _, vHat, hvHat => by
    refine ⟨subdivIter_memLp_finite T W L hmem 1 vHat hvHat, ?_⟩
    rw [thetaFinite_eq_thetaFiniteOn]
    exact denoising_variance_le_level_one_on T W L (iterRefine T 1).vertices
      (iterRefine_vertices_nonempty T 1) hσ hmem hindep hvar hvHat
  | m + 1, hnonneg, vHat, hvHat => by
    refine ⟨subdivIter_memLp_finite T W L hmem (m + 2) vHat hvHat, ?_⟩
    have ih := denoising_variance_le_finite T hL hW hσ hmem hindep hvar m
      (fun j hj ↦ hnonneg j (hj.trans (Nat.le_succ m)))
    have hsplit : (fun ω ↦ subdivIter T W L (m + 2) (fun u ↦ ε₀ u ω) vHat) =
        fun ω ↦ ∑ v ∈ lBallStencil (iterRefine T (m + 1)).vertices L (m + 1) vHat,
          lBallAlpha (iterRefine T (m + 1)).vertices W L (m + 1) vHat v *
            subdivIter T W L (m + 1) (fun u ↦ ε₀ u ω) v := by
      ext ω; rw [subdivIter_succ, subdivStep_def]
    rw [hsplit]
    have hbd := ProbabilityTheory.variance_sum_mul_le_of_le
      (s := lBallStencil (iterRefine T (m + 1)).vertices L (m + 1) vHat)
      (α := fun v ↦ lBallAlpha (iterRefine T (m + 1)).vertices W L (m + 1) vHat v)
      (X := fun v ω ↦ subdivIter T W L (m + 1) (fun u ↦ ε₀ u ω) v)
      (mul_nonneg (thetaFinite_nonneg T W L) hσ)
      (fun v hv ↦ (ih v ((mem_lBallStencil_iff _ L (m + 1) vHat v).mp hv).1).1)
      (fun v hv ↦ (ih v ((mem_lBallStencil_iff _ L (m + 1) vHat v).mp hv).1).2)
    have hsum_abs : ∑ v ∈ lBallStencil (iterRefine T (m + 1)).vertices L (m + 1) vHat,
        |lBallAlpha (iterRefine T (m + 1)).vertices W L (m + 1) vHat v| = 1 := by
      rw [Finset.sum_congr rfl fun v hv ↦ abs_of_nonneg (hnonneg (m + 1) le_rfl vHat hvHat v hv)]
      exact sum_lBallAlpha_eq_one hL hW (m + 1) hvHat
    rwa [hsum_abs, one_pow, mul_one] at hbd

private lemma noisy_mse_le_of_bias_and_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z E : Ω → ℝ} {cHat c B V : ℝ}
    (hsplit : Z = fun ω ↦ cHat + E ω) (hbias : |cHat - c| ≤ B) (hE_mem : MemLp E 2 P)
    (hE_mean : ∫ ω, E ω ∂P = 0) (hE_var : Var[E; P] ≤ V) :
    ∫ ω, (Z ω - c) ^ 2 ∂P ≤ B ^ 2 + V := by
  have hZ_mem : MemLp Z 2 P := by rw [hsplit]; exact (memLp_const _).add hE_mem
  have hZ_mean : P[Z] = cHat := by
    rw [hsplit, integral_add (integrable_const _) (hE_mem.integrable one_le_two), integral_const,
      probReal_univ, one_smul, hE_mean, add_zero]
  have hZ_var : Var[Z; P] = Var[E; P] := by
    rw [hsplit, show (fun ω ↦ cHat + E ω) = fun ω ↦ E ω + cHat by ext ω; ring]
    exact variance_add_const hE_mem.aestronglyMeasurable _
  rw [ProbabilityTheory.integral_sub_sq_eq_sub_sq_add_variance hZ_mem c, hZ_mean, hZ_var,
    ← sq_abs]
  exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hbias 2) hE_var

/-- Combined signal-plus-noise mean squared error bound on a finite triangulation: when noisy
initial data `u ↦ F (h • u) + ε₀ u ω` combine a $C^2$ function `F` (with bounded second
derivative and uniformly convergent scheme on `T`) and mean-zero pairwise independent noise with
variance `≤ σ2`, the MSE at every level-`(m + 1)` vertex is bounded by
`C₁ ^ 2 * h ^ 4 + thetaFinite T W L * σ2`. -/
theorem denoising_mse_bound_finite (T : FiniteTriangulation) {W : ℝ → ℝ} {L : ℝ}
    (hL : T.meshDiam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    (hconv : ∀ z0 : R2 → ℝ, ∃ F_lim : R2 → ℝ, Continuous F_lim ∧
      ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ v ∈ (iterRefine T k).vertices,
        |subdivIter T W L k z0 v - F_lim v| < ε)
    {F : R2 → ℝ} (hF : ContDiff ℝ 2 F) (hM : ∃ M₂ : ℝ, ∀ x : R2, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M₂)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε₀ : R2 → Ω → ℝ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (hmem : ∀ v ∈ T.vertices, MemLp (ε₀ v) 2 P)
    (hindep : (T.vertices : Set R2).Pairwise fun u v ↦ IndepFun (ε₀ u) (ε₀ v) P)
    (hmean : ∀ v ∈ T.vertices, ∫ ω, ε₀ v ω ∂P = 0)
    (hvar : ∀ v ∈ T.vertices, Var[ε₀ v; P] ≤ σ2) :
    ∃ C₁ > 0, ∀ (h : ℝ), 0 < h → ∀ (m : ℕ),
      (∀ j ≤ m, ∀ vHat ∈ (iterRefine T (j + 1)).vertices,
        ∀ v ∈ lBallStencil (iterRefine T j).vertices L j vHat,
          0 ≤ lBallAlpha (iterRefine T j).vertices W L j vHat v) →
      ∀ v ∈ (iterRefine T (m + 1)).vertices,
        ∫ ω, (subdivIter T W L (m + 1) (fun u ↦ F (h • u) + ε₀ u ω) v - F (h • v)) ^ 2 ∂P ≤
          C₁ ^ 2 * h ^ 4 + thetaFinite T W L * σ2 := by
  obtain ⟨C₁, hC₁_pos, happrox⟩ := approximation_order_finite T hL hW hconv hF hM
  refine ⟨C₁, hC₁_pos, fun h hh m hnonneg v hv ↦ ?_⟩
  obtain ⟨hE_mem, hE_var⟩ := denoising_variance_le_finite T hL hW hσ hmem hindep hvar m hnonneg v hv
  obtain ⟨_, hE_mean⟩ := denoising_mean_zero_finite T W L
    (fun u hu ↦ (hmem u hu).integrable one_le_two) hmean (m + 1) v hv
  have hf_bd := happrox h hh m v hv; rw [subdivIter_scale_invariant] at hf_bd
  have hmse := noisy_mse_le_of_bias_and_var
    (funext fun ω ↦ denoising_linear_split_finite T W L (m + 1) (fun u ↦ F (h • u))
      (fun u ↦ ε₀ u ω) v) hf_bd hE_mem hE_mean hE_var
  rwa [show (C₁ * h ^ 2) ^ 2 = C₁ ^ 2 * h ^ 4 by ring] at hmse

/-! ### Uniform-grid denoising and MSE bounds -/

/-- Linearity of `uniformSubdivIter`: noisy data `f + ε` split additively into smoothed signal
plus filtered noise. -/
theorem denoising_linear_split_uniform (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ) :
    ∀ (k : ℕ) (f ε : ℤ × ℤ → ℝ) (l : ℤ × ℤ),
      uniformSubdivIter G W L k (fun j ↦ f j + ε j) l =
        uniformSubdivIter G W L k f l + uniformSubdivIter G W L k ε l
  | 0, _, _, _ => by simp
  | k + 1, f, ε, l => by
    have hfun : uniformSubdivIter G W L k (fun j ↦ f j + ε j) =
        fun j ↦ uniformSubdivIter G W L k f j + uniformSubdivIter G W L k ε j :=
      funext (denoising_linear_split_uniform G W L k f ε)
    rw [uniformSubdivIter_succ, uniformSubdivIter_succ, uniformSubdivIter_succ, hfun,
      uniformSubdivStep_def, uniformSubdivStep_def, uniformSubdivStep_def,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma uniformSubdivIter_memLp (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ε₀ : ℤ × ℤ → Ω → ℝ} (hmem : ∀ j, MemLp (ε₀ j) 2 P) :
    ∀ (k : ℕ) (l : ℤ × ℤ),
      MemLp (fun ω ↦ uniformSubdivIter G W L k (fun j ↦ ε₀ j ω) l) 2 P
  | 0, l => hmem l
  | k + 1, l => by
    have hsum : (fun ω ↦ uniformSubdivIter G W L (k + 1) (fun j ↦ ε₀ j ω) l) =
        ∑ i ∈ uniformStencil G L k l,
          fun ω ↦ uniformAlpha G W L k l i * uniformSubdivIter G W L k (fun j ↦ ε₀ j ω) i := by
      ext ω; simp [uniformSubdivIter_succ, uniformSubdivStep_def]
    rw [hsum]
    exact memLp_finsetSum' _ fun i _ ↦ (uniformSubdivIter_memLp G W L hmem k i).const_mul _

/-- Mean-zero noise remains mean-zero under every iteration of `uniformSubdivIter`. -/
theorem denoising_mean_zero_uniform (G : UniformGrid) (W : ℝ → ℝ) (L : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ε₀ : ℤ × ℤ → Ω → ℝ} (hint : ∀ j, Integrable (ε₀ j) P)
    (hmean : ∀ j, ∫ ω, ε₀ j ω ∂P = 0) :
    ∀ (k : ℕ) (l : ℤ × ℤ),
      Integrable (fun ω ↦ uniformSubdivIter G W L k (fun j ↦ ε₀ j ω) l) P ∧
        ∫ ω, uniformSubdivIter G W L k (fun j ↦ ε₀ j ω) l ∂P = 0
  | 0, l => ⟨hint l, hmean l⟩
  | k + 1, l => by
    have hsub : ∀ i ∈ uniformStencil G L k l,
        Integrable (fun ω ↦ uniformAlpha G W L k l i *
          uniformSubdivIter G W L k (fun j ↦ ε₀ j ω) i) P ∧
        ∫ ω, uniformAlpha G W L k l i *
          uniformSubdivIter G W L k (fun j ↦ ε₀ j ω) i ∂P = 0 := fun i _ ↦ by
      obtain ⟨hi, hm⟩ := denoising_mean_zero_uniform G W L hint hmean k i
      exact ⟨hi.const_mul _, by rw [integral_const_mul, hm, mul_zero]⟩
    have heq : (fun ω ↦ uniformSubdivIter G W L (k + 1) (fun j ↦ ε₀ j ω) l) =
        fun ω ↦ ∑ i ∈ uniformStencil G L k l,
          uniformAlpha G W L k l i * uniformSubdivIter G W L k (fun j ↦ ε₀ j ω) i := by
      ext ω; rw [uniformSubdivIter_succ, uniformSubdivStep_def]
    rw [heq]; refine ⟨integrable_finsetSum _ fun i hi ↦ (hsub i hi).1, ?_⟩
    rw [integral_finsetSum _ fun i hi ↦ (hsub i hi).1]; exact Finset.sum_eq_zero fun i hi ↦
      (hsub i hi).2

/-- Unconditional noise variance contraction on a uniform grid: whenever `G.diam < L` and
`W > 0` on `[0, 1)`, pairwise independent `L²` noise with variance `≤ σ2` satisfies
`Var[uniformSubdivIter G W L (m + 1) ε₀ l; P] ≤ thetaUniform G W L * σ2` for all `m : ℕ`
and `l : ℤ × ℤ`, with `thetaUniform G W L < 1`. -/
theorem denoising_variance_le_uniform (G : UniformGrid) {W : ℝ → ℝ} {L : ℝ}
    (hL : G.diam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε₀ : ℤ × ℤ → Ω → ℝ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (hmem : ∀ j, MemLp (ε₀ j) 2 P)
    (hindep : Pairwise fun i j ↦ IndepFun (ε₀ i) (ε₀ j) P)
    (hvar : ∀ j, Var[ε₀ j; P] ≤ σ2) :
    ∀ (m : ℕ) (l : ℤ × ℤ),
      MemLp (fun ω ↦ uniformSubdivIter G W L (m + 1) (fun j ↦ ε₀ j ω) l) 2 P ∧
      Var[fun ω ↦ uniformSubdivIter G W L (m + 1) (fun j ↦ ε₀ j ω) l; P] ≤
        thetaUniform G W L * σ2
  | 0, l => by
    refine ⟨uniformSubdivIter_memLp G W L hmem 1 l, ?_⟩
    have heq : (fun ω ↦ uniformSubdivIter G W L 1 (fun j ↦ ε₀ j ω) l) =
        ∑ i ∈ uniformStencil G L 0 l,
          fun ω ↦ uniformAlpha G W L 0 l i * ε₀ i ω := by
      ext ω; simp [uniformSubdivIter_succ, uniformSubdivStep_def]
    rw [heq, IndepFun.variance_sum]
    · have hterm : ∑ i ∈ uniformStencil G L 0 l,
          Var[fun ω ↦ uniformAlpha G W L 0 l i * ε₀ i ω; P] ≤
          (∑ i ∈ uniformStencil G L 0 l, (uniformAlpha G W L 0 l i) ^ 2) * σ2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [variance_const_mul]
        exact mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _)
      exact hterm.trans (mul_le_mul_of_nonneg_right
        (sum_uniformAlpha_sq_le_thetaUniform G hL hW 0 l) hσ)
    · exact fun i _ ↦ (hmem i).const_mul _
    · exact fun i _ j _ hij ↦ (hindep hij).comp (by fun_prop) (by fun_prop)
  | m + 1, l => by
    refine ⟨uniformSubdivIter_memLp G W L hmem (m + 2) l, ?_⟩
    have ih := denoising_variance_le_uniform G hL hW hσ hmem hindep hvar m
    have hsplit : (fun ω ↦ uniformSubdivIter G W L (m + 2) (fun j ↦ ε₀ j ω) l) =
        fun ω ↦ ∑ i ∈ uniformStencil G L (m + 1) l,
          uniformAlpha G W L (m + 1) l i *
            uniformSubdivIter G W L (m + 1) (fun j ↦ ε₀ j ω) i := by
      ext ω; rw [uniformSubdivIter_succ, uniformSubdivStep_def]
    rw [hsplit]
    have hbd := ProbabilityTheory.variance_sum_mul_le_of_le
      (s := uniformStencil G L (m + 1) l)
      (α := fun i ↦ uniformAlpha G W L (m + 1) l i)
      (X := fun i ω ↦ uniformSubdivIter G W L (m + 1) (fun j ↦ ε₀ j ω) i)
      (mul_nonneg (thetaUniform_pos G hL hW).le hσ)
      (fun i _ ↦ (ih i).1) (fun i _ ↦ (ih i).2)
    have hsum_abs :
        ∑ i ∈ uniformStencil G L (m + 1) l, |uniformAlpha G W L (m + 1) l i| = 1 := by
      rw [Finset.sum_congr rfl fun i hi ↦ abs_of_pos (uniformAlpha_pos G hL hW hi)]
      exact sum_uniformAlpha_eq_one G hL hW (m + 1) l
    rwa [hsum_abs, one_pow, mul_one] at hbd

/-- Combined signal-plus-noise mean squared error bound on a uniform grid:
for `G.diam < L`, `W > 0` on `[0, 1)`, $C^2$ function `F` with bounded second derivative, and
mean-zero pairwise independent noise with variance `≤ σ2`, there exists `C₁ > 0` such that
the MSE at every `(m + 1)`-level grid point is bounded by
`C₁ ^ 2 * h ^ 4 + thetaUniform G W L * σ2`. -/
theorem denoising_mse_bound_uniform (G : UniformGrid) {W : ℝ → ℝ} {L : ℝ}
    (hL : G.diam < L) (hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < W t)
    {F : R2 → ℝ} (hF : ContDiff ℝ 2 F) (hM : ∃ M₂ : ℝ, ∀ x : R2, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M₂)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε₀ : ℤ × ℤ → Ω → ℝ} {σ2 : ℝ} (hσ : 0 ≤ σ2)
    (hmem : ∀ j, MemLp (ε₀ j) 2 P)
    (hindep : Pairwise fun i j ↦ IndepFun (ε₀ i) (ε₀ j) P)
    (hmean : ∀ j, ∫ ω, ε₀ j ω ∂P = 0)
    (hvar : ∀ j, Var[ε₀ j; P] ≤ σ2) :
    ∃ C₁ > 0, ∀ (h : ℝ), 0 < h → ∀ (m : ℕ) (l : ℤ × ℤ),
      ∫ ω, (uniformSubdivIter G W L (m + 1) (fun j ↦ F (h • G.vertex 0 j) + ε₀ j ω) l -
        F (h • G.vertex (m + 1) l)) ^ 2 ∂P ≤
        C₁ ^ 2 * h ^ 4 + thetaUniform G W L * σ2 := by
  obtain ⟨C₁, hC₁_pos, happrox⟩ := approximation_order_uniform G hL hW hF hM
  refine ⟨C₁, hC₁_pos, fun h hh m l ↦ ?_⟩
  obtain ⟨hE_mem, hE_var⟩ := denoising_variance_le_uniform G hL hW hσ hmem hindep hvar m l
  obtain ⟨_, hE_mean⟩ := denoising_mean_zero_uniform G W L
    (fun j ↦ (hmem j).integrable one_le_two) hmean (m + 1) l
  have hmse := noisy_mse_le_of_bias_and_var
    (funext fun ω ↦ denoising_linear_split_uniform G W L (m + 1)
      (fun j ↦ F (h • G.vertex 0 j)) (fun j ↦ ε₀ j ω) l)
    (happrox h hh m l) hE_mem hE_mean hE_var
  rwa [show (C₁ * h ^ 2) ^ 2 = C₁ ^ 2 * h ^ 4 by ring] at hmse

/-! ### Canonical Rademacher IID noise process and uniform-grid witnesses -/

/-- Symmetric Rademacher law `((1 / 2) • δ_true + (1 / 2) • δ_false)` on `Bool`. -/
noncomputable def rademacherBoolMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

/-- Definitional unfolding of `rademacherBoolMeasure`. -/
theorem rademacherBoolMeasure_def :
    rademacherBoolMeasure =
      (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false := by rfl

/-- `rademacherBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureRademacherBoolMeasure :
    IsProbabilityMeasure rademacherBoolMeasure where
  measure_univ := by
    rw [rademacherBoolMeasure_def]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1

/-- Infinite product probability measure of i.i.d. Rademacher coin flips indexed by `ι`. -/
noncomputable def rademacherMeasure (ι : Type*) : Measure (ι → Bool) :=
  Measure.infinitePi fun _ ↦ rademacherBoolMeasure

/-- Definitional unfolding of `rademacherMeasure`. -/
theorem rademacherMeasure_def (ι : Type*) :
    rademacherMeasure ι = Measure.infinitePi fun _ ↦ rademacherBoolMeasure := by rfl

/-- `rademacherMeasure ι` is a probability measure on `ι → Bool`. -/
instance instIsProbabilityMeasureRademacherMeasure (ι : Type*) :
    IsProbabilityMeasure (rademacherMeasure ι) := by
  rw [rademacherMeasure_def]; infer_instance

/-- Rademacher random variable taking values `±1` at index `i : ι`. -/
def rademacherNoise (ι : Type*) (i : ι) (ω : ι → Bool) : ℝ :=
  if ω i then 1 else -1

/-- Definitional unfolding of `rademacherNoise`. -/
theorem rademacherNoise_def (ι : Type*) :
    rademacherNoise ι = fun i ω ↦ if ω i then 1 else -1 := by rfl

/-- Coordinate evaluation of `rademacherNoise`. -/
@[simp, grind =]
theorem rademacherNoise_apply (ι : Type*) (i : ι) (ω : ι → Bool) :
    rademacherNoise ι i ω = if ω i then 1 else -1 := by rfl

private lemma integral_rademacherBool (f : Bool → ℝ) :
    ∫ b, f b ∂rademacherBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have hi1 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
    Integrable.smul_measure (integrable_dirac (by norm_num)) (by norm_num)
  have hi2 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
    Integrable.smul_measure (integrable_dirac (by norm_num)) (by norm_num)
  rw [rademacherBoolMeasure_def, integral_add_measure hi1 hi2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]

/-- Basic moment and independence properties of `rademacherNoise`: `L²`, pairwise independent,
mean `0`, and variance `1`. -/
theorem rademacherNoise_props (ι : Type*) :
    (∀ i, MemLp (rademacherNoise ι i) 2 (rademacherMeasure ι)) ∧
      (Pairwise fun i j ↦ IndepFun (rademacherNoise ι i) (rademacherNoise ι j)
        (rademacherMeasure ι)) ∧
      (∀ i, ∫ ω, rademacherNoise ι i ω ∂(rademacherMeasure ι) = 0) ∧
      (∀ i, Var[rademacherNoise ι i; rademacherMeasure ι] = 1) := by
  have hg : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) := Measurable.of_discrete
  have hm : ∀ i : ι, Measurable (rademacherNoise ι i) := fun i ↦ hg.comp (measurable_pi_apply i)
  have hmem : ∀ i, MemLp (rademacherNoise ι i) 2 (rademacherMeasure ι) := fun i ↦
    MemLp.of_bound (hm i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [rademacherNoise_apply]; split_ifs <;> norm_num)
  have hind_coord : iIndepFun (fun (i : ι) (ω : ι → Bool) ↦ ω i) (rademacherMeasure ι) := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_pi_apply i)]
    change (rademacherMeasure ι).map id =
      Measure.infinitePi fun i ↦ (rademacherMeasure ι).map (fun ω : ι → Bool ↦ ω i)
    rw [Measure.map_id, rademacherMeasure_def]; congr 1; funext i
    exact ((measurePreserving_eval_infinitePi (fun _ ↦ rademacherBoolMeasure) i).map_eq).symm
  have hind : Pairwise fun i j ↦
      IndepFun (rademacherNoise ι i) (rademacherNoise ι j) (rademacherMeasure ι) :=
    fun _ _ hij ↦ (hind_coord.comp (fun _ b ↦ if b then (1 : ℝ) else -1) (fun _ ↦ hg)).indepFun hij
  have hmean : ∀ i, ∫ ω, rademacherNoise ι i ω ∂(rademacherMeasure ι) = 0 := fun i ↦ by
    have hmap : Measure.map (fun ω : ι → Bool ↦ ω i) (rademacherMeasure ι) =
        rademacherBoolMeasure := by
      rw [rademacherMeasure_def]
      exact (measurePreserving_eval_infinitePi (fun _ ↦ rademacherBoolMeasure) i).map_eq
    have hint := integral_map (measurable_pi_apply i).aemeasurable
      (f := fun b : Bool ↦ if b then (1 : ℝ) else -1) (by rw [hmap]; exact hg.aestronglyMeasurable)
    rw [hmap, integral_rademacherBool] at hint
    simpa [rademacherNoise_apply] using hint.symm
  have hvar : ∀ i, Var[rademacherNoise ι i; rademacherMeasure ι] = 1 := fun i ↦ by
    rw [variance_eq_sub (hmem i), hmean i]
    have hsq : (rademacherNoise ι i) ^ 2 = fun _ ↦ (1 : ℝ) := by
      ext ω; simp only [Pi.pow_apply, rademacherNoise_apply]; split_ifs <;> norm_num
    rw [hsq, integral_const, probReal_univ, one_smul]; norm_num
  exact ⟨hmem, hind, hmean, hvar⟩

/-- Non-vacuous denoising witness on `equilateralGrid` with `weightConst` and `L = 8 / 5`:
`equilateralGrid.diam < 8 / 5`, `0 < thetaUniform < 1`, and for all `m : ℕ` and `l : ℤ × ℤ`,
variance contracts strictly below `1` under i.i.d. Rademacher noise. -/
theorem equilateralGrid_denoising_witness :
    equilateralGrid.diam < (8 / 5 : ℝ) ∧
      0 < thetaUniform equilateralGrid weightConst (8 / 5) ∧
      thetaUniform equilateralGrid weightConst (8 / 5) < 1 ∧
      ∀ (m : ℕ) (l : ℤ × ℤ),
        Var[fun ω ↦ uniformSubdivIter equilateralGrid weightConst (8 / 5) (m + 1)
          (fun j ↦ rademacherNoise (ℤ × ℤ) j ω) l; rademacherMeasure (ℤ × ℤ)] ≤
          thetaUniform equilateralGrid weightConst (8 / 5) := by
  have hdiam : equilateralGrid.diam = 1 := by
    rw [UniformGrid.diam_def]
    have hn1 : ‖equilateralGrid.e1‖ = 1 := by
      rw [equilateralGrid_e1, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
    have hn2 : ‖equilateralGrid.e2‖ = 1 := by
      rw [equilateralGrid_e2, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        mkR2_apply_zero, mkR2_apply_one]
      simp only [Real.norm_eq_abs, sq_abs, div_pow]; norm_num
    have hn12 : ‖equilateralGrid.e1 - equilateralGrid.e2‖ = 1 := by
      rw [equilateralGrid_e1, equilateralGrid_e2, mkR2_sub, EuclideanSpace.norm_eq,
        Fin.sum_univ_two, mkR2_apply_zero, mkR2_apply_one]
      simp only [Real.norm_eq_abs, sq_abs, zero_sub, neg_sq, div_pow]; norm_num
    rw [hn1, hn2, hn12]; norm_num
  have hL : equilateralGrid.diam < (8 / 5 : ℝ) := by rw [hdiam]; norm_num
  have hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < weightConst t := weightConst_pos_on_Ico
  obtain ⟨hmem, hind, _, hvar⟩ := rademacherNoise_props (ℤ × ℤ)
  refine ⟨hL, thetaUniform_pos equilateralGrid hL hW, thetaUniform_lt_one equilateralGrid hL hW,
    fun m l ↦ ?_⟩
  have hbd := (denoising_variance_le_uniform equilateralGrid hL hW (σ2 := 1) zero_le_one
    hmem hind (fun j ↦ (hvar j).le) m l).2
  rwa [mul_one] at hbd

/-- Non-vacuous denoising witness on `rectGrid` with `weightHat` and `L = 8 / 5` (`√2 < 8 / 5`):
strictly contracting variance `Var[...] ≤ thetaUniform < 1` for all `m` and `l` under i.i.d.
Rademacher noise. -/
theorem rectGrid_denoising_witness :
    rectGrid.diam < (8 / 5 : ℝ) ∧
      0 < thetaUniform rectGrid weightHat (8 / 5) ∧
      thetaUniform rectGrid weightHat (8 / 5) < 1 ∧
      ∀ (m : ℕ) (l : ℤ × ℤ),
        Var[fun ω ↦ uniformSubdivIter rectGrid weightHat (8 / 5) (m + 1)
          (fun j ↦ rademacherNoise (ℤ × ℤ) j ω) l; rademacherMeasure (ℤ × ℤ)] ≤
          thetaUniform rectGrid weightHat (8 / 5) := by
  have hdiam : rectGrid.diam = Real.sqrt 2 := by
    rw [UniformGrid.diam_def]
    have hn1 : ‖rectGrid.e1‖ = 1 := by
      rw [rectGrid_e1, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
    have hn2 : ‖rectGrid.e2‖ = 1 := by
      rw [rectGrid_e2, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
    have hn12 : ‖rectGrid.e1 - rectGrid.e2‖ = Real.sqrt 2 := by
      rw [rectGrid_e1, rectGrid_e2, mkR2_sub, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        mkR2_apply_zero, mkR2_apply_one]; simp only [Real.norm_eq_abs, sq_abs]; norm_num
    have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [hn1, hn2, hn12, max_eq_right h12, max_eq_right h12]
  have hL : rectGrid.diam < (8 / 5 : ℝ) := by
    rw [hdiam, Real.sqrt_lt' (by norm_num)]; norm_num
  have hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < weightHat t := weightHat_pos_on_Ico
  obtain ⟨hmem, hind, _, hvar⟩ := rademacherNoise_props (ℤ × ℤ)
  refine ⟨hL, thetaUniform_pos rectGrid hL hW, thetaUniform_lt_one rectGrid hL hW, fun m l ↦ ?_⟩
  have hbd := (denoising_variance_le_uniform rectGrid hL hW (σ2 := 1) zero_le_one
    hmem hind (fun j ↦ (hvar j).le) m l).2
  rwa [mul_one] at hbd

/-! ### Interior strict-contraction witness on a 6-triangle regular hexagon -/

private lemma mkR2_zero_eq : mkR2 0 0 = (0 : R2) := by ext i; fin_cases i <;> simp

private lemma distinct_of_det3Pts_ne {a b c : R2} (hdet : det3Pts a b c ≠ 0) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨fun h ↦ hdet (h ▸ det3Pts_self_left a c),
   fun h ↦ hdet (h ▸ det3Pts_self_mid a b),
   fun h ↦ hdet (h ▸ det3Pts_self_right a b)⟩

private lemma card_three_of_det3Pts_ne {a b c : R2} (hdet : det3Pts a b c ≠ 0) :
    ({a, b, c} : Finset R2).card = 3 := by
  obtain ⟨hab, hac, hbc⟩ := distinct_of_det3Pts_ne hdet
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma affineIndependent_triple_of_det3Pts_ne {a b c : R2}
    (hdet : det3Pts a b c ≠ 0) :
    AffineIndependent ℝ (fun v : ({a, b, c} : Finset R2) ↦ (v : R2)) := by
  classical
  have haff : AffineIndependent ℝ ![a, b, c] :=
    (affineIndependent_iff_det3Pts_ne_zero a b c).mpr hdet
  let f : ({a, b, c} : Finset R2) → Fin 3 := fun v ↦
    if (v : R2) = a then 0 else if (v : R2) = b then 1 else 2
  have hf_val : ∀ v : ({a, b, c} : Finset R2), ![a, b, c] (f v) = (v : R2) := by
    rintro ⟨v, hv⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    dsimp [f]; obtain ⟨hab, hac, hbc⟩ := distinct_of_det3Pts_ne hdet
    rcases hv with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm]
  have hf_inj : Function.Injective f := fun v₁ v₂ h ↦
    Subtype.ext (by rw [← hf_val v₁, ← hf_val v₂, h])
  simpa [Function.comp_def, hf_val] using haff.comp_embedding ⟨f, hf_inj⟩

/-- The six unit-circle vertices of the regular hexagon centered at the origin. -/
noncomputable def hexVert : Fin 6 → R2
  | 0 => mkR2 1 0
  | 1 => mkR2 (1 / 2) (Real.sqrt 3 / 2)
  | 2 => mkR2 (-1 / 2) (Real.sqrt 3 / 2)
  | 3 => mkR2 (-1) 0
  | 4 => mkR2 (-1 / 2) (-Real.sqrt 3 / 2)
  | 5 => mkR2 (1 / 2) (-Real.sqrt 3 / 2)

/-- The `i`-th triangular sector `{mkR2 0 0, hexVert i, hexVert (i + 1)}` of the regular
hexagon. -/
noncomputable def hexFace (i : Fin 6) : Finset R2 :=
  {mkR2 0 0, hexVert i, hexVert (i + 1)}

/-- Definitional unfolding of `hexFace`. -/
theorem hexFace_def (i : Fin 6) : hexFace i = {mkR2 0 0, hexVert i, hexVert (i + 1)} := by rfl

private lemma hexVert_add_two (i : Fin 6) :
    hexVert (i + 2) = hexVert (i + 1) - hexVert i := by
  fin_cases i <;> (ext k; fin_cases k <;> simp [hexVert] <;> ring)

private lemma hexVert_norm (i : Fin 6) : ‖hexVert i‖ = 1 := by
  fin_cases i <;>
    (rw [EuclideanSpace.norm_eq, Fin.sum_univ_two];
     simp only [hexVert, mkR2_apply_zero, mkR2_apply_one, Real.norm_eq_abs, sq_abs,
       div_pow, neg_sq]; norm_num)

private lemma det2Pts_hexVert_succ (i : Fin 6) :
    det2Pts (hexVert i) (hexVert (i + 1)) = Real.sqrt 3 / 2 := by
  fin_cases i <;> simp [hexVert, det2Pts_def] <;> ring

private lemma det3Pts_hexFace_ne_zero (i : Fin 6) :
    det3Pts (mkR2 0 0) (hexVert i) (hexVert (i + 1)) ≠ 0 := by
  rw [mkR2_zero_eq, ← det2Pts_sub_eq, sub_zero, sub_zero, det2Pts_hexVert_succ]; positivity

private lemma basis_coeff_unique {a b : R2} (hdet : det2Pts a b ≠ 0)
    {α₁ β₁ α₂ β₂ : ℝ} (heq : α₁ • a + β₁ • b = α₂ • a + β₂ • b) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  have h0 := congrArg (fun p : R2 ↦ p 0) heq; have h1 := congrArg (fun p : R2 ↦ p 1) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have ha : (α₁ - α₂) * det2Pts a b = 0 := by
    rw [det2Pts_def]; linear_combination b 1 * h0 - b 0 * h1
  have hb : (β₁ - β₂) * det2Pts a b = 0 := by
    rw [det2Pts_def]; linear_combination a 0 * h1 - a 1 * h0
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hdet),
    sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hdet)⟩

private lemma mem_convexHull_origin_cone {a b p : R2} (hdet : det3Pts (mkR2 0 0) a b ≠ 0)
    (hp : p ∈ convexHull ℝ (({mkR2 0 0, a, b} : Finset R2) : Set R2)) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ p = α • a + β • b := by
  obtain ⟨h0a, h0b, hab⟩ := distinct_of_det3Pts_ne hdet
  rw [Finset.mem_convexHull'] at hp; obtain ⟨w, hw0, hw1, rfl⟩ := hp
  refine ⟨w a, w b, hw0 a (by simp), hw0 b (by simp), ?_, ?_⟩
  · rw [Finset.sum_insert (by simp [h0a, h0b]), Finset.sum_insert (by simp [hab]),
      Finset.sum_singleton] at hw1; linarith [hw0 (mkR2 0 0) (by simp)]
  · rw [Finset.sum_insert (by simp [h0a, h0b]), Finset.sum_insert (by simp [hab]),
      Finset.sum_singleton, mkR2_zero_eq, smul_zero, zero_add]

private lemma smul_mem_convexHull_ray {s : Finset R2} {u : R2} (h0 : mkR2 0 0 ∈ s)
    (hu : u ∈ s) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α • u ∈ convexHull ℝ (s : Set R2) := by
  rw [show α • u = (1 - α) • mkR2 0 0 + α • u by rw [mkR2_zero_eq, smul_zero, zero_add]]
  exact (convex_convexHull ℝ (s : Set R2))
    (subset_convexHull ℝ _ h0) (subset_convexHull ℝ _ hu) (by linarith) hα0 (by linarith)

/-- Six-triangle regular hexagon triangulation centered at `mkR2 0 0`, providing an interior
vertex at level `0` surrounded symmetrically by six unit-circle vertices. -/
noncomputable def hexagonTriangulation : FiniteTriangulation where
  faces := Finset.univ.image hexFace
  nonempty_faces := ⟨hexFace 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  card_eq_three := fun _ ht ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact card_three_of_det3Pts_ne (det3Pts_hexFace_ne_zero i)
  affineIndependent := fun _ ht ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact affineIndependent_triple_of_det3Pts_ne (det3Pts_hexFace_ne_zero i)
  inter_convexHull := by
    classical
    intro t₁ ht₁ t₂ ht₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht₂
    refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Finset.inter_subset_left)
      (convexHull_mono Finset.inter_subset_right))
    intro p ⟨hp1, hp2⟩
    let a := hexVert i; let b := hexVert (i + 1)
    have hdet2 : det2Pts a b ≠ 0 := by dsimp [a, b]; rw [det2Pts_hexVert_succ]; positivity
    have hv2 : hexVert (i + 2) = b - a := hexVert_add_two i
    have hv3 : hexVert (i + 3) = -a := by
      fin_cases i <;> (ext k; fin_cases k <;> simp [a, hexVert] <;> ring)
    have hv4 : hexVert (i + 4) = -b := by
      fin_cases i <;> (ext k; fin_cases k <;> simp [b, hexVert] <;> ring)
    have hv5 : hexVert (i + 5) = a - b := by
      fin_cases i <;> (ext k; fin_cases k <;> simp [a, b, hexVert] <;> ring)
    obtain ⟨α, β, hα0, hβ0, hαβ1, hpa⟩ :=
      mem_convexHull_origin_cone (det3Pts_hexFace_ne_zero i) hp1
    generalize hd : j - i = d
    rw [show j = i + d by rw [← hd, add_sub_cancel]] at hp2 ⊢; clear hd
    have h0_inter : mkR2 0 0 ∈ hexFace i ∩ hexFace (i + d) := by simp [hexFace]
    obtain ⟨γ, δ, hγ0, hδ0, _, hpb⟩ :=
      mem_convexHull_origin_cone (det3Pts_hexFace_ne_zero (i + d)) hp2
    fin_cases d <;> dsimp only at h0_inter hpb ⊢
    · rw [show (⟨0, by decide⟩ : Fin 6) = 0 from rfl, add_zero, Finset.inter_self]; exact hp1
    · have hd1 : γ • hexVert (i + 1) + δ • hexVert (i + 1 + 1) = (-δ) • a + (γ + δ) • b := by
        rw [show i + 1 + 1 = i + 2 by rw [add_assoc]; rfl, hv2]
        ext k; simp only [a, b, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      obtain ⟨h1, _⟩ := basis_coeff_unique hdet2 (hpa.symm.trans (hpb.trans hd1))
      rw [hpa, show α = 0 by linarith, zero_smul, zero_add]
      exact smul_mem_convexHull_ray h0_inter (by simp [hexFace]) hβ0 (by linarith)
    · have hd2 : γ • hexVert (i + 2) + δ • hexVert (i + 2 + 1) = (-(γ + δ)) • a + γ • b := by
        rw [show i + 2 + 1 = i + 3 by rw [add_assoc]; rfl, hv2, hv3]
        ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      obtain ⟨h1, h2⟩ := basis_coeff_unique hdet2 (hpa.symm.trans (hpb.trans hd2))
      rw [hpa, show α = 0 by linarith, show β = 0 by linarith,
        zero_smul, zero_smul, add_zero, ← mkR2_zero_eq]; exact subset_convexHull ℝ _ h0_inter
    · have hd3 : γ • hexVert (i + 3) + δ • hexVert (i + 3 + 1) = (-γ) • a + (-δ) • b := by
        rw [show i + 3 + 1 = i + 4 by rw [add_assoc]; rfl, hv3, hv4]
        ext k; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
      obtain ⟨h1, h2⟩ := basis_coeff_unique hdet2 (hpa.symm.trans (hpb.trans hd3))
      rw [hpa, show α = 0 by linarith, show β = 0 by linarith,
        zero_smul, zero_smul, add_zero, ← mkR2_zero_eq]; exact subset_convexHull ℝ _ h0_inter
    · have hd4 : γ • hexVert (i + 4) + δ • hexVert (i + 4 + 1) = δ • a + (-(γ + δ)) • b := by
        rw [show i + 4 + 1 = i + 5 by rw [add_assoc]; rfl, hv4, hv5]
        ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      obtain ⟨h1, h2⟩ := basis_coeff_unique hdet2 (hpa.symm.trans (hpb.trans hd4))
      rw [hpa, show α = 0 by linarith, show β = 0 by linarith,
        zero_smul, zero_smul, add_zero, ← mkR2_zero_eq]; exact subset_convexHull ℝ _ h0_inter
    · have hi51 : i + 5 + 1 = i := by rw [add_assoc]; exact add_zero i
      have hd5 : γ • hexVert (i + 5) + δ • hexVert (i + 5 + 1) = (γ + δ) • a + (-γ) • b := by
        rw [hi51, hv5]
        ext k; simp only [a, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      obtain ⟨_, h2⟩ := basis_coeff_unique hdet2 (hpa.symm.trans (hpb.trans hd5))
      rw [hpa, show β = 0 by linarith, zero_smul, add_zero]
      exact smul_mem_convexHull_ray h0_inter (by simp [hexFace, hi51]) hα0 (by linarith)

/-- Faces of `hexagonTriangulation` are the six sector triangles `hexFace i`. -/
@[simp]
theorem hexagonTriangulation_faces :
    hexagonTriangulation.faces = Finset.univ.image hexFace := by rfl

private lemma hexVert_injective : Function.Injective hexVert := by
  intro i j hij
  have h0 := congrArg (fun p : R2 ↦ p 0) hij; have h1 := congrArg (fun p : R2 ↦ p 1) hij
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp only [hexVert, mkR2_apply_zero, mkR2_apply_one] at h0 h1 <;> first | rfl | linarith

private lemma hexVert_ne_zero (i : Fin 6) : hexVert i ≠ mkR2 0 0 := fun h ↦ by
  have hn := hexVert_norm i; rw [h, mkR2_zero_eq, norm_zero] at hn; norm_num at hn

private lemma hexagonTriangulation_vertices :
    hexagonTriangulation.vertices = insert (mkR2 0 0) (Finset.univ.image hexVert) := by
  ext v
  simp only [FiniteTriangulation.mem_vertices_iff, hexagonTriangulation_faces, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_insert, hexFace]
  refine ⟨fun ⟨_, ⟨i, rfl⟩, hv⟩ ↦ ?_, fun h ↦ h.elim
    (fun hv ↦ ⟨hexFace 0, ⟨0, rfl⟩, hv ▸ by simp [hexFace]⟩)
    (fun ⟨i, hv⟩ ↦ ⟨hexFace i, ⟨i, rfl⟩, hv ▸ by simp [hexFace]⟩)⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inr ⟨i + 1, rfl⟩

/-- Genuine interior strict-contraction witness on `hexagonTriangulation` with `weightConst` and
`L = 3 / 2`: `hexagonTriangulation.meshDiam = 1 < 3 / 2`, at the interior vertex `mkR2 0 0` the
level-$0$ stencil has all `7` vertices with equal positive weights `1 / 7`,
`thetaFiniteOn hexagonTriangulation weightConst (3 / 2) {mkR2 0 0} ... = 1 / 7 < 1`, and level-$1$
Rademacher noise variance at `mkR2 0 0` contracts to at most `1 / 7`. -/
theorem hexagonTriangulation_interior_theta_lt_one :
    hexagonTriangulation.meshDiam = 1 ∧
      mkR2 0 0 ∈ (iterRefine hexagonTriangulation 1).vertices ∧
      (lBallStencil hexagonTriangulation.vertices (3 / 2) 0 (mkR2 0 0)).card = 7 ∧
      (∀ v ∈ lBallStencil hexagonTriangulation.vertices (3 / 2) 0 (mkR2 0 0),
        lBallAlpha hexagonTriangulation.vertices weightConst (3 / 2) 0 (mkR2 0 0) v = 1 / 7) ∧
      thetaFiniteOn hexagonTriangulation weightConst (3 / 2) {mkR2 0 0}
        (Finset.singleton_nonempty _) = 1 / 7 ∧
      Var[fun ω ↦ subdivIter hexagonTriangulation weightConst (3 / 2) 1
        (fun u ↦ rademacherNoise R2 u ω) (mkR2 0 0); rademacherMeasure R2] ≤ 1 / 7 := by
  have hdiam_le : hexagonTriangulation.meshDiam ≤ 1 := by
    rw [FiniteTriangulation.meshDiam_le_iff]; intro t ht u hu v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hexagonTriangulation_faces ▸ ht)
    have hd0 : ∀ k : Fin 6, dist (mkR2 0 0) (hexVert k) = 1 ∧ dist (hexVert k) (mkR2 0 0) = 1 :=
      fun k ↦ ⟨by rw [mkR2_zero_eq, dist_zero_left, hexVert_norm],
        by rw [mkR2_zero_eq, dist_zero_right, hexVert_norm]⟩
    have hdab : dist (hexVert i) (hexVert (i + 1)) = 1 := by
      rw [dist_eq_norm, show hexVert i - hexVert (i + 1) = -hexVert (i + 2) by
        rw [hexVert_add_two]; abel, norm_neg, hexVert_norm]
    have hdba : dist (hexVert (i + 1)) (hexVert i) = 1 := by rw [dist_comm, hdab]
    simp only [hexFace, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp [(hd0 i).1, (hd0 i).2, (hd0 (i + 1)).1, (hd0 (i + 1)).2, hdab, hdba]
  have hdiam_ge : 1 ≤ hexagonTriangulation.meshDiam := by
    have hf0 : hexFace 0 ∈ hexagonTriangulation.faces := by
      rw [hexagonTriangulation_faces]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    have hd := hexagonTriangulation.dist_le_meshDiam_of_mem hf0
      (show mkR2 0 0 ∈ hexFace 0 by simp [hexFace]) (show hexVert 0 ∈ hexFace 0 by simp [hexFace])
    rwa [mkR2_zero_eq, dist_zero_left, hexVert_norm] at hd
  have hdiam : hexagonTriangulation.meshDiam = 1 := le_antisymm hdiam_le hdiam_ge
  have hL : hexagonTriangulation.meshDiam < (3 / 2 : ℝ) := by rw [hdiam]; norm_num
  have h0_v1 : mkR2 0 0 ∈ (iterRefine hexagonTriangulation 1).vertices :=
    vertices_subset_refineMesh hexagonTriangulation (by rw [hexagonTriangulation_vertices]; simp)
  have hsten : lBallStencil hexagonTriangulation.vertices (3 / 2) 0 (mkR2 0 0) =
      hexagonTriangulation.vertices := by
    refine Finset.Subset.antisymm
      (fun v hv ↦ ((mem_lBallStencil_iff _ _ _ _ _).mp hv).1) (fun v hv ↦ ?_)
    rw [mem_lBallStencil_iff]; refine ⟨hv, ?_⟩
    rw [hexagonTriangulation_vertices, Finset.mem_insert, Finset.mem_image] at hv
    rcases hv with rfl | ⟨i, _, rfl⟩
    · simp
    · rw [mkR2_zero_eq, dist_zero_right, hexVert_norm]; norm_num
  have h0_not_img : mkR2 0 0 ∉ Finset.univ.image hexVert := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨i, hi⟩ ↦ hexVert_ne_zero i hi
  have hcard : (lBallStencil hexagonTriangulation.vertices (3 / 2) 0 (mkR2 0 0)).card = 7 := by
    rw [hsten, hexagonTriangulation_vertices, Finset.card_insert_of_notMem h0_not_img,
      Finset.card_image_of_injective _ hexVert_injective, Finset.card_univ, Fintype.card_fin]
  have hdiff0 : ∑ u ∈ lBallStencil hexagonTriangulation.vertices (3 / 2) 0 (mkR2 0 0),
      lBallWeight weightConst (3 / 2) 0 (mkR2 0 0) u • (u - mkR2 0 0) = 0 := by
    have hsimp : ∀ u : R2,
        lBallWeight weightConst (3 / 2) 0 (mkR2 0 0) u • (u - mkR2 0 0) = u := fun u ↦ by
      rw [lBallWeight_def, weightConst_def, one_smul, mkR2_zero_eq, sub_zero]
    simp only [hsimp]; rw [hsten, hexagonTriangulation_vertices, Finset.sum_insert h0_not_img,
      Finset.sum_image (fun _ _ _ _ hab ↦ hexVert_injective hab), mkR2_zero_eq, zero_add,
      Fin.sum_univ_six]; ext k; fin_cases k <;> simp [hexVert] <;> ring
  have hden := (wlsDenom_lBallStencil_pos hL weightConst_pos_on_Ico 0 h0_v1).ne'
  rw [iterRefine_zero] at hden
  have halpha : ∀ v ∈ lBallStencil hexagonTriangulation.vertices (3 / 2) 0 (mkR2 0 0),
      lBallAlpha hexagonTriangulation.vertices weightConst (3 / 2) 0 (mkR2 0 0) v = 1 / 7 := by
    intro v _; rw [lBallAlpha_eq_div_sum_of_weighted_diff_zero _ _ _ 0 (mkR2 0 0) hdiff0 hden v]
    have hw1 : ∀ u : R2, lBallWeight weightConst (3 / 2) 0 (mkR2 0 0) u = 1 := fun _ ↦ by
      rw [lBallWeight_def, weightConst_def]
    simp only [hw1, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  have htheta : thetaFiniteOn hexagonTriangulation weightConst (3 / 2) {mkR2 0 0}
      (Finset.singleton_nonempty _) = 1 / 7 := by
    rw [thetaFiniteOn_def, Finset.sup'_singleton,
      Finset.sum_congr rfl fun v hv ↦ by rw [halpha v hv], Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  obtain ⟨hmem, hind, _, hvar⟩ := rademacherNoise_props R2
  have hvar_bd := denoising_variance_le_level_one_on hexagonTriangulation weightConst (3 / 2)
    {mkR2 0 0} (Finset.singleton_nonempty _) (σ2 := 1) zero_le_one
    (fun v _ ↦ hmem v) (fun _ _ _ _ huv ↦ hind huv) (fun v _ ↦ (hvar v).le)
    (Finset.mem_singleton_self _)
  rw [htheta, mul_one] at hvar_bd
  exact ⟨hdiam, h0_v1, hcard, halpha, htheta, hvar_bd⟩

/-! ### Boundary sharpness and finite-triangulation MSE witness on `unitRightTriangulation` -/

private lemma wlsAlpha_triple_coeff {s : Finset R2} {w : R2 → ℝ} {a b c x₀ : R2}
    (hs : s = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdet : det3Pts a b c ≠ 0) (hw : ∀ u ∈ s, 0 < w u) :
    wlsAlpha s (fun x ↦ x - x₀) w a = det3Pts x₀ b c / det3Pts a b c := by
  let p : Fin 3 → ℝ :=
    ![((b 0 * c 1 - c 0 * b 1) / det3Pts a b c),
      ((b 1 - c 1) / det3Pts a b c),
      ((c 0 - b 0) / det3Pts a b c)]
  have hp_eval : ∀ x : R2, affinePolyEval p x = det3Pts x b c / det3Pts a b c := fun x ↦ by
    simp only [p, affinePolyEval_def, det3Pts_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hdet]; ring
  have hnc : ∃ u ∈ s, ∃ v ∈ s, ∃ q ∈ s, det3Pts u v q ≠ 0 :=
    ⟨a, hs ▸ by simp, b, hs ▸ by simp, c, hs ▸ by simp, hdet⟩
  have hden_pos := det_normalMatrix_pos_of_noncollinear (s := s) (v := id) hw hnc
  have hreprod := wlsEval_affine_reproduction (s := s) (v := id) (w := w)
    (z := fun u ↦ affinePolyEval p u) (fun u hu ↦ (hw u hu).le) hden_pos.ne' p
    (fun _ _ ↦ rfl) x₀
  rw [wlsEval_def] at hreprod; dsimp only [id_eq] at hreprod
  have hsum : ∑ u ∈ s, wlsAlpha s (fun x ↦ x - x₀) w u * affinePolyEval p u =
      wlsAlpha s (fun x ↦ x - x₀) w a := by
    rw [hs, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, hp_eval a, div_self hdet, hp_eval b, det3Pts_self_left, zero_div,
      hp_eval c, det3Pts_self_mid, zero_div]
    ring
  rwa [hsum, hp_eval] at hreprod

private lemma wlsAlpha_triple_first_nonneg {s : Finset R2} {w : R2 → ℝ} {a b c x₀ : R2}
    (hs : s = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdet : det3Pts a b c ≠ 0) (hw : ∀ y ∈ s, 0 < w y)
    (hx : x₀ ∈ convexHull ℝ (s : Set R2)) :
    0 ≤ wlsAlpha s (fun x ↦ x - x₀) w a := by
  rw [hs, Finset.mem_convexHull'] at hx; obtain ⟨cb, hc0, hc1, hcx⟩ := hx
  have hsum : x₀ = cb a • a + cb b • b + cb c • c := by
    rw [← hcx, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]; abel
  have h1 : cb a + cb b + cb c = 1 := by
    rw [← hc1, Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]; ring
  rw [wlsAlpha_triple_coeff hs hab hac hbc hdet hw, hsum]
  have hlin : det3Pts (cb a • a + cb b • b + cb c • c) b c = cb a * det3Pts a b c := by
    rw [show cb c = 1 - cb a - cb b by linarith]
    simp only [det3Pts_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hlin, mul_div_cancel_right₀ _ hdet]; exact hc0 a (by simp)

private lemma wlsAlpha_triple_id_nonneg {s : Finset R2} {w : R2 → ℝ} {a b c x₀ : R2}
    (hs : s = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdet : det3Pts a b c ≠ 0) (hw : ∀ y ∈ s, 0 < w y)
    (hx : x₀ ∈ convexHull ℝ (s : Set R2)) {u : R2} (hu : u ∈ s) :
    0 ≤ wlsAlpha s (fun x ↦ x - x₀) w u := by
  have hu' : u = a ∨ u = b ∨ u = c := by
    rw [hs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
  rcases hu' with ha | hb | hc
  · rw [ha]; exact wlsAlpha_triple_first_nonneg hs hab hac hbc hdet hw hx
  · rw [hb]
    refine wlsAlpha_triple_first_nonneg (by rw [hs]; ext q; simp; tauto) hab.symm hbc hac ?_ hw hx
    rw [show det3Pts b a c = -det3Pts a b c by simp only [det3Pts_eq]; ring]
    exact neg_ne_zero.mpr hdet
  · rw [hc]
    exact wlsAlpha_triple_first_nonneg (by rw [hs]; ext q; simp; tauto) hac.symm hbc.symm hab
      (by rwa [det3Pts_cycle c a b]) hw hx

private lemma unitRightTriangulation_level_zero_props :
    unitRightTriangulation.vertices = {mkR2 0 0, mkR2 1 0, mkR2 0 1} ∧
      unitRightTriangulation.meshDiam < (3 / 2 : ℝ) ∧
      (∀ vHat ∈ (iterRefine unitRightTriangulation 1).vertices,
        lBallStencil unitRightTriangulation.vertices (3 / 2) 0 vHat =
          {mkR2 0 0, mkR2 1 0, mkR2 0 1}) ∧
      (∀ vHat ∈ (iterRefine unitRightTriangulation 1).vertices,
        ∀ v ∈ lBallStencil unitRightTriangulation.vertices (3 / 2) 0 vHat,
          0 ≤ lBallAlpha unitRightTriangulation.vertices weightConst (3 / 2) 0 vHat v) := by
  have hfaces : unitRightTriangulation.faces =
      {({mkR2 0 0, mkR2 1 0, mkR2 0 1} : Finset R2)} := rfl
  have hverts : unitRightTriangulation.vertices = {mkR2 0 0, mkR2 1 0, mkR2 0 1} := by
    ext x; simp [FiniteTriangulation.mem_vertices_iff, hfaces]
  have hdiam_le : unitRightTriangulation.meshDiam ≤ Real.sqrt 2 := by
    rw [FiniteTriangulation.meshDiam_le_iff]; intro t ht u hu v hv
    rw [hfaces, Finset.mem_singleton] at ht; subst ht
    have hd01 : dist (mkR2 0 0) (mkR2 1 0) = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp
    have hd02 : dist (mkR2 0 0) (mkR2 0 1) = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp
    have hd12 : dist (mkR2 1 0) (mkR2 0 1) = Real.sqrt 2 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, mkR2_apply_zero, mkR2_apply_one,
        mkR2_apply_zero, mkR2_apply_one]; norm_num
    have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp [hd01, hd02, hd12, dist_comm (mkR2 1 0) (mkR2 0 0),
        dist_comm (mkR2 0 1) (mkR2 0 0), dist_comm (mkR2 0 1) (mkR2 1 0), h12]
  have hL : unitRightTriangulation.meshDiam < (3 / 2 : ℝ) :=
    hdiam_le.trans_lt (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
  have hsten_all : ∀ vHat ∈ (iterRefine unitRightTriangulation 1).vertices,
      lBallStencil unitRightTriangulation.vertices (3 / 2) 0 vHat =
        {mkR2 0 0, mkR2 1 0, mkR2 0 1} := fun vHat hvHat ↦ by
    rw [← hverts]
    refine Finset.Subset.antisymm
      (fun v hv ↦ ((mem_lBallStencil_iff _ _ _ _ _).mp hv).1) (fun v hv ↦ ?_)
    rw [mem_lBallStencil_iff]; refine ⟨hv, ?_⟩
    have hv_hull := iterRefine_vertices_subset_convexHull unitRightTriangulation 1 hvHat
    have hdist_le : dist v vHat ≤ unitRightTriangulation.meshDiam := by
      rw [Finset.mem_convexHull'] at hv_hull; obtain ⟨w, hw0, hw1, rfl⟩ := hv_hull
      rw [dist_eq_norm, show v = ∑ u ∈ unitRightTriangulation.vertices, w u • v by
        rw [← Finset.sum_smul, hw1, one_smul], ← Finset.sum_sub_distrib]
      calc
        ‖∑ u ∈ unitRightTriangulation.vertices, (w u • v - w u • u)‖
            ≤ ∑ u ∈ unitRightTriangulation.vertices, ‖w u • v - w u • u‖ := norm_sum_le _ _
        _ = ∑ u ∈ unitRightTriangulation.vertices, w u * dist v u :=
            Finset.sum_congr rfl fun u hu ↦ by
              rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw0 u hu), ← dist_eq_norm]
        _ ≤ ∑ u ∈ unitRightTriangulation.vertices, w u * unitRightTriangulation.meshDiam := by
            refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_ (hw0 u hu)
            rw [hverts] at hv hu
            exact unitRightTriangulation.dist_le_meshDiam_of_mem
              (hfaces ▸ Finset.mem_singleton_self _) hv hu
        _ = unitRightTriangulation.meshDiam := by rw [← Finset.sum_mul, hw1, one_mul]
    simpa using hdist_le.trans_lt hL
  have h01 : mkR2 0 0 ≠ mkR2 1 0 := fun h ↦ by simpa using congrArg (fun p : R2 ↦ p 0) h
  have h02 : mkR2 0 0 ≠ mkR2 0 1 := fun h ↦ by simpa using congrArg (fun p : R2 ↦ p 1) h
  have h12 : mkR2 1 0 ≠ mkR2 0 1 := fun h ↦ by simpa using congrArg (fun p : R2 ↦ p 0) h
  have hdet012 : det3Pts (mkR2 0 0) (mkR2 1 0) (mkR2 0 1) = 1 := by rw [det3Pts_eq]; simp
  have hnonneg : ∀ vHat ∈ (iterRefine unitRightTriangulation 1).vertices,
      ∀ v ∈ lBallStencil unitRightTriangulation.vertices (3 / 2) 0 vHat,
        0 ≤ lBallAlpha unitRightTriangulation.vertices weightConst (3 / 2) 0 vHat v := by
    intro vHat hvHat v hv
    have hs := hsten_all vHat hvHat
    have hv_hull := iterRefine_vertices_subset_convexHull unitRightTriangulation 1 hvHat
    rw [hverts, ← hs] at hv_hull
    have hw_pos : ∀ u ∈ lBallStencil unitRightTriangulation.vertices (3 / 2) 0 vHat,
        0 < lBallWeight weightConst (3 / 2) 0 vHat u := fun _ _ ↦ by
      simp [lBallWeight_def, weightConst_def]
    rw [lBallAlpha_def]
    exact wlsAlpha_triple_id_nonneg hs h01 h02 h12 (by rw [hdet012]; norm_num) hw_pos hv_hull hv
  exact ⟨hverts, hL, hsten_all, hnonneg⟩

/-- Boundary sharpness on `unitRightTriangulation` at `L = 3 / 2` with `weightConst`:
every level-$1$ stencil has size $3 > 1$ and nonnegative weights, yet
`thetaFinite unitRightTriangulation weightConst (3 / 2) = 1`, illustrating
`thetaFinite_eq_one_of_nonneg` and showing that `1 < card` alone does not yield `θ < 1` without
strict positivity `0 < α`. -/
theorem unitRightTriangulation_corner_theta_eq_one :
    unitRightTriangulation.meshDiam < (3 / 2 : ℝ) ∧
      (∀ vHat ∈ (iterRefine unitRightTriangulation 1).vertices,
        1 < (lBallStencil unitRightTriangulation.vertices (3 / 2) 0 vHat).card) ∧
      thetaFinite unitRightTriangulation weightConst (3 / 2) = 1 := by
  obtain ⟨_, hL, hsten_all, hnonneg⟩ := unitRightTriangulation_level_zero_props
  have h01 : mkR2 0 0 ≠ mkR2 1 0 := fun h ↦ by simpa using congrArg (fun p : R2 ↦ p 0) h
  have h02 : mkR2 0 0 ≠ mkR2 0 1 := fun h ↦ by simpa using congrArg (fun p : R2 ↦ p 1) h
  have h12 : mkR2 1 0 ≠ mkR2 0 1 := fun h ↦ by simpa using congrArg (fun p : R2 ↦ p 0) h
  refine ⟨hL, fun vHat hvHat ↦ ?_,
    thetaFinite_eq_one_of_nonneg unitRightTriangulation hL weightConst_pos_on_Ico hnonneg⟩
  rw [hsten_all vHat hvHat, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]; norm_num

/-- Non-vacuity witness for `denoising_mse_bound_finite` on `unitRightTriangulation` with
`weightConst`, `L = 3 / 2`, the genuinely quadratic $C^2$ signal `fun x : R2 ↦ (x 0) ^ 2`
(nonzero constant second derivative), and i.i.d. Rademacher noise: all hypotheses hold jointly
and yield the $O(h^4) + \sigma^2$ mean squared error bound at level $1$. -/
theorem unitRightTriangulation_denoising_mse_witness :
    let F : R2 → ℝ := fun x ↦ (x 0) ^ 2
    ContDiff ℝ 2 F ∧
      (∃ M₂ : ℝ, ∀ x : R2, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M₂) ∧
      (∃ C₁ > 0, ∀ (h : ℝ), 0 < h →
        ∀ v ∈ (iterRefine unitRightTriangulation 1).vertices,
          ∫ ω, (subdivIter unitRightTriangulation weightConst (3 / 2) 1
            (fun u ↦ F (h • u) + rademacherNoise R2 u ω) v - F (h • v)) ^ 2
            ∂(rademacherMeasure R2) ≤ C₁ ^ 2 * h ^ 4 + 1) := by
  intro F
  obtain ⟨hverts, hL, _, hnonneg0⟩ := unitRightTriangulation_level_zero_props
  have hW : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < weightConst t := weightConst_pos_on_Ico
  have hconv : ∀ z0 : R2 → ℝ, ∃ F_lim : R2 → ℝ, Continuous F_lim ∧
      ∀ ε > 0, ∃ K, ∀ k ≥ K, ∀ v ∈ (iterRefine unitRightTriangulation k).vertices,
        |subdivIter unitRightTriangulation weightConst (3 / 2) k z0 v - F_lim v| < ε := fun z0 ↦ by
    let p : Fin 3 → ℝ :=
      ![z0 (mkR2 0 0), z0 (mkR2 1 0) - z0 (mkR2 0 0), z0 (mkR2 0 1) - z0 (mkR2 0 0)]
    have hp0 : ∀ v ∈ unitRightTriangulation.vertices, z0 v = affinePolyEval p v := fun v hv ↦ by
      rw [hverts] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        (simp only [p, affinePolyEval_mkR2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; ring)
    have hiter : ∀ (k : ℕ) (v : R2), v ∈ (iterRefine unitRightTriangulation k).vertices →
        subdivIter unitRightTriangulation weightConst (3 / 2) k z0 v = affinePolyEval p v := by
      intro k; induction k with
      | zero => exact hp0
      | succ k ih =>
        intro v hv; rw [subdivIter_succ]; exact subdivStep_affine_reproduction hL hW p k ih hv
    refine ⟨affinePolyEval p, by rw [funext (affinePolyEval_def p)]; fun_prop,
      fun ε hε ↦ ⟨0, fun k _ v hv ↦ by rw [hiter k v hv, sub_self, abs_zero]; exact hε⟩⟩
  let L₀ : R2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hF_mul : F = ⇑L₀ * ⇑L₀ := by ext x; simp [F, L₀, sq]
  have hF_cd : ContDiff ℝ 2 F := by
    rw [hF_mul]; exact (L₀.contDiff (n := 2)).mul (L₀.contDiff (n := 2))
  let A : R2 →L[ℝ] (R2 →L[ℝ] ℝ) := (2 : ℝ) • L₀.smulRight L₀
  have hfderiv1 : fderiv ℝ F = A := by
    ext x y
    have hd : HasFDerivAt F (L₀ x • L₀ + L₀ x • L₀) x := by
      rw [hF_mul]; exact L₀.hasFDerivAt.mul L₀.hasFDerivAt
    rw [hd.fderiv]
    simp only [A, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
  have hM : ∃ M₂ : ℝ, ∀ x : R2, ‖iteratedFDeriv ℝ 2 F x‖ ≤ M₂ :=
    ⟨‖A‖, fun x ↦ by
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hfderiv1, A.fderiv]⟩
  obtain ⟨hmem, hind, hmean, hvar⟩ := rademacherNoise_props R2
  obtain ⟨C₁, hC₁_pos, hmse⟩ := denoising_mse_bound_finite unitRightTriangulation hL hW hconv
    hF_cd hM (σ2 := 1) zero_le_one (fun v _ ↦ hmem v) (fun _ _ _ _ huv ↦ hind huv)
    (fun v _ ↦ hmean v) (fun v _ ↦ (hvar v).le)
  have htheta1 := thetaFinite_eq_one_of_nonneg unitRightTriangulation hL hW hnonneg0
  refine ⟨hF_cd, hM, C₁, hC₁_pos, fun h hh v hv ↦ ?_⟩
  have hbd := hmse h hh 0 (fun j hj ↦ by
    obtain rfl : j = 0 := Nat.le_zero.mp hj; rwa [iterRefine_zero]) v hv
  rwa [htheta1, mul_one] at hbd

end Papers.arxiv_2507_18976
