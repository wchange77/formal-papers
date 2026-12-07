module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, and Volkan Cevher,
"Efficient Continual Finite-Sum Minimization", arXiv:2406.04731 (v1),
https://arxiv.org/abs/2406.04731v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2406_04731.Defs

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Indicator Proximal Step, Projected Mirror Descent, and `FUM` Telescoping Bounds

Formalizes the proximal-projection equivalence, Allen-Zhu's one-step projected mirror-descent
inequality, the Frequent Update Method (`FUM`) step-size and iterate-averaging schedule, and the
single-stage telescoping suboptimality bound from `arXiv:2406.04731v1` in a complete real inner
product space `H`:

1. **Indicator proximal step and metric projection**: equivalence between minimizing the composite
   proximal model `y ↦ 1 / (2 * η) * ‖y - x‖ ^ 2 + ⟪gTil, y⟫_ℝ` over `D` (or globally with
   `erealIndicator D`) and evaluating `metricProj D (x - η • gTil)`.
2. **One-step projected mirror-descent inequality**: deterministic pointwise regret-descent bound
   for `xNext = metricProj D (x - η • gTil)` under `IsContinualComponent D μ L G g` and `η * L < 1`,
   together with finite-uniform, general `L²` Bochner-integral, and discrete finite probability
   expectation bounds under orthogonality `∫ ω, ⟪gradient g (x ω) - gTil ω, x ω - u⟫_ℝ ∂P = 0`.
3. **`FUM` step-size, averaging weights, and normalization**: `fumBeta`,
   `fumKappa`, `fumGamma`, `fumWeight`,
   `fumWeightSum`, and the unadjusted normalization `fumWeightSumRaw`,
   along with step-size smoothness bounds `fumGamma L μ t * L ≤ 1 / 18`,
   `1 / (2 * (1 - fumGamma L μ t * L)) ≤ 9 / 16`, `9 * L ^ 2 * fumGamma L μ t ≤ μ / 2`, and
   quadratic weight-sum lower bounds.
4. **Multi-step `FUM` telescoping convergence**: the one-step `FUM` bound
   `fum_classic_step_bound` at `xStar = constrainedMinimizer D g`, convex-combination
   feasibility of the `FUM` output, the `T`-step telescoping bound
   `fum_weighted_avg_sub_le`, the variance-algebra bridge
   `nine_div_four_mul_variance_eq`, the stage-inductive corollary
   `fum_converge_bound`, and a multi-step stochastic ridge-regression witness on
   `unitHypercube`.

## Main declarations

* **Proximal-projection equivalence**:
  `isMinOn_proximal_indicator_iff_eq_metricProj`,
  `isMinOn_univ_proximal_erealIndicator_iff_eq_metricProj`.
* **One-step projected mirror descent**:
  `projected_mirror_step_pointwise_le`,
  `projected_mirror_step_avg_le`,
  `projected_mirror_step_integral_le`,
  `projected_mirror_step_finite_integral_le`.
* **`FUM` step-size and weight schedule**:
  `fumBeta`, `fumKappa`, `fumBeta_eq_two_mul_fumKappa_sq`,
  `fumGamma`, `fumWeight`, `fumWeightSum`,
  `fumWeightSumRaw`, `fumWeightSumRaw_eq_add`,
  `seventy_two_le_fumBeta`, `fumWeight_pos`,
  `sum_fumWeight_eq`, `fumWeightSum_pos`,
  `half_sq_le_fumWeightSum`, `quarter_sq_le_fumWeightSum`,
  `fumGamma_mul_smooth_le`, `one_div_two_mul_one_sub_fumGamma_mul_le`,
  `nine_mul_sq_mul_fumGamma_le`, `nine_div_four_mul_variance_eq`.
* **Single-stage `FUM` convergence bounds**:
  `fum_classic_step_bound`, `fum_weighted_avg_mem`,
  `fum_seq_weighted_avg_mem`, `fum_weighted_avg_sub_le`,
  `fum_converge_bound`, `fum_unitHypercube_ridgeLoss_sub_le`.

## Source correspondence

Read against compiled files in `arXiv:2406.04731v1`:

* `sections_updated/Algorithm.tex` (`\label{alg:frequent}`, lines 45–67):
  `fumBeta`, `fumGamma`, `fumWeight`,
  `fumWeightSum`, `fumWeightSumRaw`.
* `appendix_updated/ConvergenceBound.tex` (`\label{lemm:convergebound}`, lines 1–85):
  `fumKappa`, `nine_mul_sq_mul_fumGamma_le`,
  `sum_fumWeight_eq`, `fum_classic_step_bound`,
  `fum_weighted_avg_sub_le`, `nine_div_four_mul_variance_eq`,
  `fum_converge_bound`.
* `appendix_updated/ConvergenceBound.tex` (`\label{app:classic-bound}`, lines 88–123):
  `isMinOn_proximal_indicator_iff_eq_metricProj`,
  `isMinOn_univ_proximal_erealIndicator_iff_eq_metricProj`,
  `projected_mirror_step_pointwise_le`,
  `projected_mirror_step_avg_le`,
  `projected_mirror_step_integral_le`,
  `projected_mirror_step_finite_integral_le`,
  `fumGamma_mul_smooth_le`,
  `one_div_two_mul_one_sub_fumGamma_mul_le`.

## Formalization Notes

In `arXiv:2406.04731v1`:

1. `sections_updated/Algorithm.tex` (`\label{alg:frequent}`, line 50) and
   `appendix_updated/ConvergenceBound.tex` (`\label{lemm:convergebound}`, line 10) write
   `Z = T_i (T_i - 1) / 2 + (T_i + 1) (β - 1)` (`fumWeightSumRaw`), whereas line 78 of
   `appendix_updated/ConvergenceBound.tex` evaluates the actual weight sum
   `∑_{t = 0}^{T_i - 1} (t + β - 1) = T_i (T_i - 1) / 2 + T_i (β - 1)`
   (`fumWeightSum`, `sum_fumWeight_eq`) required for Jensen's inequality
   on the convex combination `Z⁻¹ ∑_{t = 0}^{T_i - 1} (t + β - 1) x_i^{t + 1}` (line 65 of
   `sections_updated/Algorithm.tex` also writes `x_i^{t + 1}` inside a sum indexed by `s`). The two
   normalizations differ by `β - 1` (`fumWeightSumRaw_eq_add`). (Note also that lines 58–64 of
   `appendix_updated/ConvergenceBound.tex` drop a factor `4` on `κ^2 G^2 α^2 / μ` when combining
   `l:bounded_variance`, so for abstract variance bounds `fum_converge_bound` retains
   `4 κ^2 G^2 α^2 / μ`, whereas for `CSVRG` tightening `Variance.tex`'s variance bound by `1 / 4`
   recovers the factor-`1` coefficient in `CsvrgConvergence.csvrg_stage_converge_bound`.)
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2406_04731

open Optimization

/-! ### Equivalence of indicator proximal minimization and metric projection -/

section ProximalModelShift
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma proximal_model_eq_shifted_norm_sq {η : ℝ} (hη : 0 < η) (x gTil y : H) :
    1 / (2 * η) * ‖y - x‖ ^ 2 + ⟪gTil, y⟫_ℝ =
      1 / (2 * η) * ‖(x - η • gTil) - y‖ ^ 2 + ⟪gTil, x⟫_ℝ - η / 2 * ‖gTil‖ ^ 2 := by
  have hnorm : ‖(x - η • gTil) - y‖ ^ 2 =
      ‖y - x‖ ^ 2 + 2 * η * ⟪gTil, y - x⟫_ℝ + η ^ 2 * ‖gTil‖ ^ 2 := by
    rw [norm_sub_rev, show y - (x - η • gTil) = (y - x) + η • gTil by abel, norm_add_sq_real,
      norm_smul, Real.norm_of_nonneg hη.le, mul_pow, real_inner_smul_right, real_inner_comm]
    ring
  rw [hnorm, inner_sub_right]
  field_simp [hη.ne']
  ring
end ProximalModelShift

section ProximalIndicator
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isMinOn_norm_sub_sq_iff_eq_metricProj {D : Set H}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {z w : H} :
    (w ∈ D ∧ IsMinOn (fun y ↦ ‖z - y‖ ^ 2) D w) ↔ w = metricProj D z := by
  rw [eq_metricProj_iff hD_ne hD_closed hD_conv, isMinOn_iff]
  refine and_congr_right fun hw ↦ ⟨fun hmin y hy ↦ ?_, fun hvi y hy ↦ ?_⟩
  · by_contra hpos
    push Not at hpos
    have hyw_ne : y - w ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    have hb_pos : 0 < ‖y - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyw_ne)
    set a := ⟪z - w, y - w⟫_ℝ
    set b := ‖y - w‖ ^ 2
    set t := min (1 / 2 : ℝ) (a / b)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hpos hb_pos)
    have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have htb_le : t * b ≤ a := by
      calc t * b ≤ a / b * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb_pos.le
        _ = a := div_mul_cancel₀ a hb_pos.ne'
    have hmem : (1 - t) • w + t • y ∈ D :=
      hD_conv hw hy (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    have hle : ‖z - w‖ ^ 2 ≤ ‖z - ((1 - t) • w + t • y)‖ ^ 2 := hmin _ hmem
    have hexp : ‖z - ((1 - t) • w + t • y)‖ ^ 2 = ‖z - w‖ ^ 2 - 2 * t * a + t ^ 2 * b := by
      rw [show z - ((1 - t) • w + t • y) = (z - w) - t • (y - w) by module, norm_sub_sq_real,
        norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, real_inner_smul_right]
      ring
    rw [hexp] at hle
    have hta : 2 * a ≤ t * b := le_of_mul_le_mul_left (by nlinarith) ht_pos
    linarith
  · have hexp : ‖z - y‖ ^ 2 = ‖z - w‖ ^ 2 - 2 * ⟪z - w, y - w⟫_ℝ + ‖y - w‖ ^ 2 := by
      rw [show z - y = (z - w) - (y - w) by abel, norm_sub_sq_real]
    nlinarith [hvi y hy, sq_nonneg ‖y - w‖]

/-- Equivalence between constrained proximal minimization of
`y ↦ 1 / (2 * η) * ‖y - x‖ ^ 2 + ⟪gTil, y⟫_ℝ` over a nonempty closed convex set `D` (`0 < η`) and
Euclidean metric projection `metricProj D (x - η • gTil)`. -/
theorem isMinOn_proximal_indicator_iff_eq_metricProj {D : Set H}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {η : ℝ} (hη : 0 < η) {x gTil w : H} :
    (w ∈ D ∧ IsMinOn (fun y ↦ 1 / (2 * η) * ‖y - x‖ ^ 2 + ⟪gTil, y⟫_ℝ) D w) ↔
      w = metricProj D (x - η • gTil) := by
  rw [← isMinOn_norm_sub_sq_iff_eq_metricProj hD_ne hD_closed hD_conv]
  refine and_congr_right fun _ ↦ ?_
  simp only [isMinOn_iff, proximal_model_eq_shifted_norm_sq hη x gTil]
  have hc_pos : 0 < 1 / (2 * η) := by positivity
  refine forall₂_congr fun y _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact le_of_mul_le_mul_left (by linarith) hc_pos
  · linarith [mul_le_mul_of_nonneg_left h hc_pos.le]

/-- Global proximal-indicator characterization: minimizing
`y ↦ ((1 / (2 * η) * ‖y - x‖ ^ 2 + ⟪gTil, y⟫_ℝ : ℝ) : EReal) + erealIndicator D y` over `univ`
(`0 < η`) on a nonempty closed convex set `D` is equivalent to `w = metricProj D (x - η • gTil)`. -/
theorem isMinOn_univ_proximal_erealIndicator_iff_eq_metricProj {D : Set H}
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {η : ℝ} (hη : 0 < η) {x gTil w : H} :
    IsMinOn (fun y : H ↦
        ((1 / (2 * η) * ‖y - x‖ ^ 2 + ⟪gTil, y⟫_ℝ : ℝ) : EReal) + erealIndicator D y)
      univ w ↔ w = metricProj D (x - η • gTil) := by
  rw [← isMinOn_proximal_indicator_iff_eq_metricProj hD_ne hD_closed hD_conv hη]
  simp only [isMinOn_iff, mem_univ, forall_true_left]
  refine ⟨fun hmin ↦ ?_, fun ⟨hw, hmin⟩ y ↦ ?_⟩
  · have hw : w ∈ D := by
      by_contra hw_not
      obtain ⟨y₀, hy₀⟩ := hD_ne
      have hy₀_le := hmin y₀
      rw [erealIndicator_of_notMem hw_not, EReal.coe_add_top, erealIndicator_of_mem hy₀,
        add_zero] at hy₀_le
      exact EReal.coe_ne_top _ (top_le_iff.mp hy₀_le)
    refine ⟨hw, fun y hy ↦ ?_⟩
    have hy_le := hmin y
    rw [erealIndicator_of_mem hw, erealIndicator_of_mem hy, add_zero, add_zero] at hy_le
    exact EReal.coe_le_coe_iff.mp hy_le
  · by_cases hy : y ∈ D
    · rw [erealIndicator_of_mem hw, erealIndicator_of_mem hy, add_zero, add_zero]
      exact EReal.coe_le_coe_iff.mpr (hmin y hy)
    · rw [erealIndicator_of_notMem hy, EReal.coe_add_top]
      exact le_top
end ProximalIndicator

/-! ### Allen-Zhu's one-step projected mirror-descent inequality -/

section ProjectedMirrorStep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Deterministic pointwise one-step projected mirror-descent inequality: for a closed domain `D`,
`IsContinualComponent D μ L G g`, step size `0 < η` with `η * L < 1`, points `x, u ∈ D`, and any
gradient direction `gTil : H`, the projected iterate `xNext = metricProj D (x - η • gTil)` satisfies
`g xNext - g u ≤ η / (2 * (1 - η * L)) * ‖gTil - gradient g x‖ ^ 2 +
(1 - μ * η) / (2 * η) * ‖u - x‖ ^ 2 - 1 / (2 * η) * ‖u - xNext‖ ^ 2 +
⟪gradient g x - gTil, x - u⟫_ℝ`. -/
theorem projected_mirror_step_pointwise_le {D : Set H} {μ L G : ℝ} {g : H → ℝ}
    (hD_closed : IsClosed D) (hg : IsContinualComponent D μ L G g)
    {η : ℝ} (hη : 0 < η) (hηL : η * L < 1) {x u : H} (hx : x ∈ D) (hu : u ∈ D) (gTil : H) :
    g (metricProj D (x - η • gTil)) - g u ≤
      η / (2 * (1 - η * L)) * ‖gTil - gradient g x‖ ^ 2 +
        (1 - μ * η) / (2 * η) * ‖u - x‖ ^ 2 -
        1 / (2 * η) * ‖u - metricProj D (x - η • gTil)‖ ^ 2 +
        ⟪gradient g x - gTil, x - u⟫_ℝ := by
  set xNext := metricProj D (x - η • gTil)
  have hD_ne : D.Nonempty := ⟨x, hx⟩
  have hD_conv : Convex ℝ D := hg.convex_domain
  have hxNext : xNext ∈ D := metricProj_mem hD_ne hD_closed hD_conv _
  have hdesc := hg.apply_le_add_inner_add_half hx hxNext
  have hsc := hg.add_inner_add_half_le hu hx
  have hinner_decomp : ⟪gradient g x, xNext - x⟫_ℝ - ⟪gradient g x, u - x⟫_ℝ =
      ⟪gTil, xNext - u⟫_ℝ + ⟪gradient g x - gTil, xNext - x⟫_ℝ +
        ⟪gradient g x - gTil, x - u⟫_ℝ := by
    calc ⟪gradient g x, xNext - x⟫_ℝ - ⟪gradient g x, u - x⟫_ℝ
        = ⟪gradient g x, xNext - u⟫_ℝ := by
          rw [← inner_sub_right, show (xNext - x) - (u - x) = xNext - u by abel]
      _ = ⟪gTil + (gradient g x - gTil), xNext - u⟫_ℝ := by rw [add_sub_cancel]
      _ = ⟪gTil, xNext - u⟫_ℝ + ⟪gradient g x - gTil, (xNext - x) + (x - u)⟫_ℝ := by
          rw [inner_add_left, sub_add_sub_cancel]
      _ = ⟪gTil, xNext - u⟫_ℝ + ⟪gradient g x - gTil, xNext - x⟫_ℝ +
            ⟪gradient g x - gTil, x - u⟫_ℝ := by
          rw [inner_add_right]; ring
  have hvi : ⟪(x - η • gTil) - xNext, u - xNext⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero hD_ne hD_closed hD_conv (x - η • gTil) hu
  have hproj_inner : η * ⟪gTil, xNext - u⟫_ℝ ≤ ⟪x - xNext, xNext - u⟫_ℝ := by
    rw [show (x - η • gTil) - xNext = (x - xNext) - η • gTil by abel,
      show u - xNext = -(xNext - u) by abel, inner_sub_left, real_inner_smul_left,
      inner_neg_right, inner_neg_right] at hvi
    linarith
  have h3pt : 2 * ⟪x - xNext, xNext - u⟫_ℝ =
      ‖u - x‖ ^ 2 - ‖xNext - x‖ ^ 2 - ‖u - xNext‖ ^ 2 := by
    have h := norm_add_sq_real (x - xNext) (xNext - u)
    rw [sub_add_sub_cancel, norm_sub_rev x u, norm_sub_rev x xNext, norm_sub_rev xNext u] at h
    linarith
  have hgTil_le : ⟪gTil, xNext - u⟫_ℝ ≤
      1 / (2 * η) * ‖u - x‖ ^ 2 - 1 / (2 * η) * ‖xNext - x‖ ^ 2 -
        1 / (2 * η) * ‖u - xNext‖ ^ 2 := by
    have hdiv := mul_le_mul_of_nonneg_left (by linarith [hproj_inner, h3pt] :
      2 * η * ⟪gTil, xNext - u⟫_ℝ ≤ ‖u - x‖ ^ 2 - ‖xNext - x‖ ^ 2 - ‖u - xNext‖ ^ 2)
      (by positivity : 0 ≤ 1 / (2 * η))
    have hlhs : 1 / (2 * η) * (2 * η * ⟪gTil, xNext - u⟫_ℝ) = ⟪gTil, xNext - u⟫_ℝ := by
      field_simp [hη.ne']
    rw [hlhs] at hdiv
    linarith
  have h1m : 0 < 1 - η * L := sub_pos.mpr hηL
  set c := (1 - η * L) / η
  have hc_pos : 0 < c := div_pos h1m hη
  have hyoung : ⟪gradient g x - gTil, xNext - x⟫_ℝ - c / 2 * ‖xNext - x‖ ^ 2 ≤
      η / (2 * (1 - η * L)) * ‖gTil - gradient g x‖ ^ 2 := by
    have hsq : 0 ≤ 1 / (2 * c) * ‖(gradient g x - gTil) - c • (xNext - x)‖ ^ 2 := by positivity
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow,
      real_inner_smul_right, norm_sub_rev (gradient g x) gTil] at hsq
    have hc1 : 1 / (2 * c) * ‖gTil - gradient g x‖ ^ 2 =
        η / (2 * (1 - η * L)) * ‖gTil - gradient g x‖ ^ 2 := by
      dsimp only [c]; field_simp [hη.ne', h1m.ne']
    have hc2 : 1 / (2 * c) * (2 * (c * ⟪gradient g x - gTil, xNext - x⟫_ℝ)) =
        ⟪gradient g x - gTil, xNext - x⟫_ℝ := by
      field_simp [hc_pos.ne']
    have hc3 : 1 / (2 * c) * (c ^ 2 * ‖xNext - x‖ ^ 2) = c / 2 * ‖xNext - x‖ ^ 2 := by
      field_simp [hc_pos.ne']
    linarith
  have hc_step : 1 / (2 * η) - L / 2 = c / 2 := by dsimp only [c]; field_simp [hη.ne']
  have hc_mu : 1 / (2 * η) - μ / 2 = (1 - μ * η) / (2 * η) := by field_simp [hη.ne']
  have hstep_comb : L / 2 * ‖xNext - x‖ ^ 2 - 1 / (2 * η) * ‖xNext - x‖ ^ 2 =
      -(c / 2 * ‖xNext - x‖ ^ 2) := by rw [← hc_step]; ring
  have hmu_comb : 1 / (2 * η) * ‖u - x‖ ^ 2 - μ / 2 * ‖u - x‖ ^ 2 =
      (1 - μ * η) / (2 * η) * ‖u - x‖ ^ 2 := by rw [← hc_mu]; ring
  linarith

/-- Finite-uniform conditional expectation specialization of
`projected_mirror_step_pointwise_le` over a nonempty finite index type `ι` when
`(Fintype.card ι : ℝ)⁻¹ • ∑ k : ι, gTil k = gradient g x`. -/
theorem projected_mirror_step_avg_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : Set H} {μ L G : ℝ} {g : H → ℝ}
    (hD_closed : IsClosed D) (hg : IsContinualComponent D μ L G g)
    {η : ℝ} (hη : 0 < η) (hηL : η * L < 1) {x u : H} (hx : x ∈ D) (hu : u ∈ D)
    {gTil : ι → H} (hunb : (Fintype.card ι : ℝ)⁻¹ • ∑ k : ι, gTil k = gradient g x) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, (g (metricProj D (x - η • gTil k)) - g u) ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι,
        (η / (2 * (1 - η * L)) * ‖gTil k - gradient g x‖ ^ 2 +
          (1 - μ * η) / (2 * η) * ‖u - x‖ ^ 2 -
          1 / (2 * η) * ‖u - metricProj D (x - η • gTil k)‖ ^ 2) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    projected_mirror_step_pointwise_le hD_closed hg hη hηL hx hu (gTil k)
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
  rw [Finset.sum_add_distrib, mul_add] at hmul
  have hzero : (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, ⟪gradient g x - gTil k, x - u⟫_ℝ = 0 := by
    rw [← sum_inner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, ← real_inner_smul_left, smul_sub, smul_smul,
      inv_mul_cancel₀ hcard_pos.ne', one_smul, hunb, sub_self, inner_zero_left]
  linarith

/-- General probability-space expectation form of `projected_mirror_step_pointwise_le`:
for compact `D`, `IsContinualComponent D μ L G g`, `0 < η` with `η * L < 1`, a strongly
`P`-measurable random iterate `x : Ω → H` valued in `D`, a square-integrable gradient estimator
`gTil : Ω → H` (`MemLp gTil 2 P`), a reference point `u ∈ D`, and
`∫ ω, ⟪gradient g (x ω) - gTil ω, x ω - u⟫_ℝ ∂P = 0`, the expected suboptimality of
`xNext ω = metricProj D (x ω - η • gTil ω)` satisfies the one-step mirror-descent bound. -/
theorem projected_mirror_step_integral_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {D : Set H} {μ L G : ℝ} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g)
    {η : ℝ} (hη : 0 < η) (hηL : η * L < 1) {x gTil : Ω → H} {u : H}
    (hx : ∀ ω, x ω ∈ D) (hx_meas : AEStronglyMeasurable x P)
    (hu : u ∈ D) (hgTil : MemLp gTil 2 P)
    (hunb : ∫ ω, ⟪gradient g (x ω) - gTil ω, x ω - u⟫_ℝ ∂P = 0) :
    ∫ ω, (g (metricProj D (x ω - η • gTil ω)) - g u) ∂P ≤
      ∫ ω, (η / (2 * (1 - η * L)) * ‖gTil ω - gradient g (x ω)‖ ^ 2 +
        (1 - μ * η) / (2 * η) * ‖u - x ω‖ ^ 2 -
        1 / (2 * η) * ‖u - metricProj D (x ω - η • gTil ω)‖ ^ 2) ∂P := by
  set xNext : Ω → H := fun ω ↦ metricProj D (x ω - η • gTil ω)
  have hD_closed : IsClosed D := hD_comp.isClosed
  have hD_conv : Convex ℝ D := hg.convex_domain
  have hxNext : ∀ ω, xNext ω ∈ D := fun ω ↦ metricProj_mem ⟨u, hu⟩ hD_closed hD_conv _
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hD_comp.isBounded
  set C₀ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right C 0
  have hnorm_D : ∀ z ∈ D, ‖z‖ ≤ C₀ := fun z hz ↦ (hC z hz).trans (le_max_left C 0)
  have hx_lp : MemLp x 2 P :=
    MemLp.of_bound hx_meas C₀ (Eventually.of_forall fun ω ↦ hnorm_D (x ω) (hx ω))
  have hgTil_meas : AEStronglyMeasurable gTil P := hgTil.aestronglyMeasurable
  have hxNext_meas : AEStronglyMeasurable xNext P :=
    (continuous_metricProj D).comp_aestronglyMeasurable (hx_meas.sub (hgTil_meas.const_smul η))
  have hxNext_lp : MemLp xNext 2 P :=
    MemLp.of_bound hxNext_meas C₀ (Eventually.of_forall fun ω ↦ hnorm_D (xNext ω) (hxNext ω))
  have hgrad_cont : ContinuousOn (gradient g) D := by
    rw [Metric.continuousOn_iff]
    intro y hy ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith [hg.smooth_nonneg]), fun z hz hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    calc ‖gradient g z - gradient g y‖
        ≤ L * ‖z - y‖ := hg.norm_gradient_sub_le hz hy
      _ ≤ (L + 1) * ‖z - y‖ := by nlinarith [norm_nonneg (z - y)]
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by linarith [hg.smooth_nonneg])
      _ = ε := mul_div_cancel₀ ε (by linarith [hg.smooth_nonneg])
  let xSub : Ω → D := fun ω ↦ ⟨x ω, hx ω⟩
  have hxSub_meas : AEStronglyMeasurable xSub P :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp hx_meas
  have hgrad_meas : AEStronglyMeasurable (fun ω ↦ gradient g (x ω)) P :=
    hgrad_cont.domRestrict.comp_aestronglyMeasurable hxSub_meas
  have hgrad_lp : MemLp (fun ω ↦ gradient g (x ω)) 2 P :=
    MemLp.of_bound hgrad_meas G (Eventually.of_forall fun ω ↦ hg.norm_gradient_le (hx ω))
  have hlhs_int : Integrable (fun ω ↦ g (xNext ω) - g u) P := by
    refine (MemLp.of_bound (p := 1)
      ((hg.continuous.comp_aestronglyMeasurable hxNext_meas).sub aestronglyMeasurable_const)
      (G * (2 * C₀)) (Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
    rw [Real.norm_eq_abs]
    calc |g (xNext ω) - g u|
        ≤ G * ‖xNext ω - u‖ := hg.abs_sub_le (hxNext ω) hu
      _ ≤ G * (‖xNext ω‖ + ‖u‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hg.lip_nonneg
      _ ≤ G * (2 * C₀) := mul_le_mul_of_nonneg_left
          (by linarith [hnorm_D (xNext ω) (hxNext ω), hnorm_D u hu]) hg.lip_nonneg
  have ht1_int : Integrable (fun ω ↦
      η / (2 * (1 - η * L)) * ‖gTil ω - gradient g (x ω)‖ ^ 2) P :=
    ((hgTil.sub hgrad_lp).integrable_norm_pow' (p := 2)).const_mul _
  have ht2_int : Integrable (fun ω ↦ (1 - μ * η) / (2 * η) * ‖u - x ω‖ ^ 2) P :=
    (((memLp_const u).sub hx_lp).integrable_norm_pow' (p := 2)).const_mul _
  have ht3_int : Integrable (fun ω ↦ 1 / (2 * η) * ‖u - xNext ω‖ ^ 2) P :=
    (((memLp_const u).sub hxNext_lp).integrable_norm_pow' (p := 2)).const_mul _
  have hrhs1_int : Integrable (fun ω ↦
      η / (2 * (1 - η * L)) * ‖gTil ω - gradient g (x ω)‖ ^ 2 +
        (1 - μ * η) / (2 * η) * ‖u - x ω‖ ^ 2 -
        1 / (2 * η) * ‖u - xNext ω‖ ^ 2) P := (ht1_int.add ht2_int).sub ht3_int
  have hunb_int : Integrable (fun ω ↦ ⟪gradient g (x ω) - gTil ω, x ω - u⟫_ℝ) P := by
    have hdiff_int : Integrable (fun ω ↦ gradient g (x ω) - gTil ω) P :=
      (hgrad_lp.sub hgTil).integrable one_le_two
    refine Integrable.mono' (hdiff_int.norm.mul_const (2 * C₀))
      (continuous_inner.comp_aestronglyMeasurable
        ((hgrad_meas.sub hgTil_meas).prodMk (hx_meas.sub aestronglyMeasurable_const)))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪gradient g (x ω) - gTil ω, x ω - u⟫_ℝ|
        ≤ ‖gradient g (x ω) - gTil ω‖ * ‖x ω - u‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖gradient g (x ω) - gTil ω‖ * (2 * C₀) := mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (by linarith [hnorm_D (x ω) (hx ω), hnorm_D u hu]))
          (norm_nonneg _)
  have hmono : ∫ ω, (g (xNext ω) - g u) ∂P ≤
      ∫ ω, ((η / (2 * (1 - η * L)) * ‖gTil ω - gradient g (x ω)‖ ^ 2 +
          (1 - μ * η) / (2 * η) * ‖u - x ω‖ ^ 2 -
          1 / (2 * η) * ‖u - xNext ω‖ ^ 2) +
        ⟪gradient g (x ω) - gTil ω, x ω - u⟫_ℝ) ∂P :=
    integral_mono hlhs_int (hrhs1_int.add hunb_int) fun ω ↦
      projected_mirror_step_pointwise_le hD_closed hg hη hηL (hx ω) hu (gTil ω)
  rw [integral_add hrhs1_int hunb_int, hunb, add_zero] at hmono
  exact hmono

/-- Discrete finite probability-space specialization of
`projected_mirror_step_pointwise_le` requiring no measurability or moment hypotheses
beyond `[IsProbabilityMeasure P]` and `∫ ω, ⟪gradient g (x ω) - gTil ω, x ω - u⟫_ℝ ∂P = 0`. -/
theorem projected_mirror_step_finite_integral_le
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {D : Set H} {μ L G : ℝ} {g : H → ℝ}
    (hD_closed : IsClosed D) (hg : IsContinualComponent D μ L G g)
    {η : ℝ} (hη : 0 < η) (hηL : η * L < 1) {x gTil : Ω → H} {u : H}
    (hx : ∀ ω, x ω ∈ D) (hu : u ∈ D)
    (hunb : ∫ ω, ⟪gradient g (x ω) - gTil ω, x ω - u⟫_ℝ ∂P = 0) :
    ∫ ω, (g (metricProj D (x ω - η • gTil ω)) - g u) ∂P ≤
      ∫ ω, (η / (2 * (1 - η * L)) * ‖gTil ω - gradient g (x ω)‖ ^ 2 +
        (1 - μ * η) / (2 * η) * ‖u - x ω‖ ^ 2 -
        1 / (2 * η) * ‖u - metricProj D (x ω - η • gTil ω)‖ ^ 2) ∂P := by
  have hmono : ∫ ω, (g (metricProj D (x ω - η • gTil ω)) - g u) ∂P ≤
      ∫ ω, ((η / (2 * (1 - η * L)) * ‖gTil ω - gradient g (x ω)‖ ^ 2 +
          (1 - μ * η) / (2 * η) * ‖u - x ω‖ ^ 2 -
          1 / (2 * η) * ‖u - metricProj D (x ω - η • gTil ω)‖ ^ 2) +
        ⟪gradient g (x ω) - gTil ω, x ω - u⟫_ℝ) ∂P :=
    integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
      projected_mirror_step_pointwise_le hD_closed hg hη hηL (hx ω) hu (gTil ω)
  rw [integral_add Integrable.of_finite Integrable.of_finite, hunb, add_zero] at hmono
  exact hmono
end ProjectedMirrorStep

/-! ### `FUM` step-size, weight, and normalization schedule -/

section FumParameters

/-- Squared-condition shift parameter `β = 72 * L ^ 2 / μ ^ 2` of the Frequent Update Method. -/
noncomputable def fumBeta (L μ : ℝ) : ℝ := 72 * L ^ 2 / μ ^ 2
/-- Definitional unfolding of `fumBeta`. -/
theorem fumBeta_def (L μ : ℝ) : fumBeta L μ = 72 * L ^ 2 / μ ^ 2 := rfl
/-- Scaled condition ratio `κ = 6 * L / μ` associated with `FUM`. -/
noncomputable def fumKappa (L μ : ℝ) : ℝ := 6 * L / μ
/-- Definitional unfolding of `fumKappa`. -/
theorem fumKappa_def (L μ : ℝ) : fumKappa L μ = 6 * L / μ := rfl
/-- Algebraic relation `fumBeta L μ = 2 * (fumKappa L μ) ^ 2` for all `L μ : ℝ`. -/
theorem fumBeta_eq_two_mul_fumKappa_sq (L μ : ℝ) : fumBeta L μ = 2 * (fumKappa L μ) ^ 2 := by
  rw [fumBeta_def, fumKappa_def, div_pow]; ring

/-- Iteration-`t` step size `γ_t = 4 / (μ * (t + β))` of `FUM`. -/
noncomputable def fumGamma (L μ : ℝ) (t : ℕ) : ℝ := 4 / (μ * ((t : ℝ) + fumBeta L μ))
/-- Definitional unfolding of `fumGamma`. -/
theorem fumGamma_def (L μ : ℝ) (t : ℕ) :
    fumGamma L μ t = 4 / (μ * ((t : ℝ) + fumBeta L μ)) := rfl
/-- Iteration-`t` averaging weight `w_t = t + β - 1` of `FUM`. -/
noncomputable def fumWeight (L μ : ℝ) (t : ℕ) : ℝ := (t : ℝ) + fumBeta L μ - 1
/-- Definitional unfolding of `fumWeight`. -/
theorem fumWeight_def (L μ : ℝ) (t : ℕ) : fumWeight L μ t = (t : ℝ) + fumBeta L μ - 1 := rfl

/-- Exact `T`-round normalizing weight sum `Z = T * (T - 1) / 2 + T * (β - 1)` equal to
`∑_{t < T} (t + β - 1)`. -/
noncomputable def fumWeightSum (L μ : ℝ) (T : ℕ) : ℝ :=
  (T : ℝ) * ((T : ℝ) - 1) / 2 + (T : ℝ) * (fumBeta L μ - 1)
/-- Definitional unfolding of `fumWeightSum`. -/
theorem fumWeightSum_def (L μ : ℝ) (T : ℕ) :
    fumWeightSum L μ T = (T : ℝ) * ((T : ℝ) - 1) / 2 + (T : ℝ) * (fumBeta L μ - 1) := rfl
/-- Unadjusted normalization `T * (T - 1) / 2 + (T + 1) * (β - 1)` containing one extra `β - 1`
term beyond `∑_{t < T} (t + β - 1)`. -/
noncomputable def fumWeightSumRaw (L μ : ℝ) (T : ℕ) : ℝ :=
  (T : ℝ) * ((T : ℝ) - 1) / 2 + ((T : ℝ) + 1) * (fumBeta L μ - 1)
/-- Definitional unfolding of `fumWeightSumRaw`. -/
theorem fumWeightSumRaw_def (L μ : ℝ) (T : ℕ) :
    fumWeightSumRaw L μ T = (T : ℝ) * ((T : ℝ) - 1) / 2 + ((T : ℝ) + 1) * (fumBeta L μ - 1) := rfl
/-- Exact additive discrepancy `fumWeightSumRaw L μ T = fumWeightSum L μ T + (fumBeta L μ - 1)`. -/
theorem fumWeightSumRaw_eq_add (L μ : ℝ) (T : ℕ) :
    fumWeightSumRaw L μ T = fumWeightSum L μ T + (fumBeta L μ - 1) := by
  rw [fumWeightSumRaw_def, fumWeightSum_def]; ring

/-- Lower bound `72 ≤ fumBeta L μ` whenever `0 < μ` and `μ ≤ L`. -/
theorem seventy_two_le_fumBeta {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) : 72 ≤ fumBeta L μ := by
  have hsq : 1 ≤ L ^ 2 / μ ^ 2 := by rw [← div_pow]; exact one_le_pow₀ ((one_le_div hμ).mpr hμL)
  rw [fumBeta_def, show 72 * L ^ 2 / μ ^ 2 = 72 * (L ^ 2 / μ ^ 2) by ring]; linarith
/-- Strict positivity `0 < fumBeta L μ` whenever `0 < μ` and `μ ≤ L`. -/
theorem fumBeta_pos {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) : 0 < fumBeta L μ :=
  lt_of_lt_of_le (by norm_num) (seventy_two_le_fumBeta hμ hμL)
/-- Strict positivity `0 < fumWeight L μ t` for all `t : ℕ` whenever `0 < μ` and `μ ≤ L`. -/
theorem fumWeight_pos {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (t : ℕ) : 0 < fumWeight L μ t := by
  rw [fumWeight_def]; linarith [seventy_two_le_fumBeta hμ hμL, Nat.cast_nonneg (α := ℝ) t]
/-- Strict positivity `0 < fumGamma L μ t` for all `t : ℕ` whenever `0 < μ` and `μ ≤ L`. -/
theorem fumGamma_pos {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (t : ℕ) : 0 < fumGamma L μ t := by
  have hβ : 0 < (t : ℝ) + fumBeta L μ := by
    linarith [seventy_two_le_fumBeta hμ hμL, Nat.cast_nonneg (α := ℝ) t]
  rw [fumGamma_def]; positivity

/-- Closed-form summation identity `∑ t ∈ Finset.range T, fumWeight L μ t = fumWeightSum L μ T`. -/
theorem sum_fumWeight_eq (L μ : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, fumWeight L μ t = fumWeightSum L μ T := by
  induction T with
  | zero => simp [fumWeightSum_def]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, fumWeight_def, fumWeightSum_def, fumWeightSum_def, Nat.cast_add,
      Nat.cast_one]; ring
/-- Strict positivity `0 < fumWeightSum L μ T` whenever `0 < μ`, `μ ≤ L`, and `1 ≤ T`. -/
theorem fumWeightSum_pos {L μ : ℝ} {T : ℕ} (hμ : 0 < μ) (hμL : μ ≤ L) (hT : 1 ≤ T) :
    0 < fumWeightSum L μ T := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hβ : 71 ≤ fumBeta L μ - 1 := by linarith [seventy_two_le_fumBeta hμ hμL]
  have hterm1 : 0 ≤ (T : ℝ) * ((T : ℝ) - 1) / 2 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two
  rw [fumWeightSum_def]; nlinarith
/-- Quadratic lower bound `(T : ℝ) ^ 2 / 2 ≤ fumWeightSum L μ T` whenever `0 < μ` and `μ ≤ L`. -/
theorem half_sq_le_fumWeightSum {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (T : ℕ) :
    (T : ℝ) ^ 2 / 2 ≤ fumWeightSum L μ T := by
  rw [fumWeightSum_def]; nlinarith [seventy_two_le_fumBeta hμ hμL, Nat.cast_nonneg (α := ℝ) T]
/-- Quarter-square lower bound `(T : ℝ) ^ 2 / 4 ≤ fumWeightSum L μ T` whenever `0 < μ` and
`μ ≤ L`. -/
theorem quarter_sq_le_fumWeightSum {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (T : ℕ) :
    (T : ℝ) ^ 2 / 4 ≤ fumWeightSum L μ T := by
  linarith [half_sq_le_fumWeightSum hμ hμL T, sq_nonneg (T : ℝ)]

/-- Step-size smoothness product bound `fumGamma L μ t * L ≤ 1 / 18` whenever `0 < μ` and
`μ ≤ L`. -/
theorem fumGamma_mul_smooth_le {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (t : ℕ) :
    fumGamma L μ t * L ≤ 1 / 18 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hden_ge : 72 * L ^ 2 / μ ≤ μ * ((t : ℝ) + fumBeta L μ) := by
    have heq : μ * fumBeta L μ = 72 * L ^ 2 / μ := by rw [fumBeta_def]; field_simp [hμ.ne']
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  calc fumGamma L μ t * L
      = 4 * L / (μ * ((t : ℝ) + fumBeta L μ)) := by rw [fumGamma_def, div_mul_eq_mul_div]
    _ ≤ 4 * L / (72 * L ^ 2 / μ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 1 / 18 * (μ / L) := by field_simp [hμ.ne', hL.ne']; ring
    _ ≤ 1 / 18 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hL).mpr hμL) (by norm_num)
    _ = 1 / 18 := mul_one _
/-- Variance-prefactor upper bound `1 / (2 * (1 - fumGamma L μ t * L)) ≤ 9 / 16` whenever `0 < μ`
and `μ ≤ L`. -/
theorem one_div_two_mul_one_sub_fumGamma_mul_le {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (t : ℕ) :
    1 / (2 * (1 - fumGamma L μ t * L)) ≤ 9 / 16 := by
  have hγL := fumGamma_mul_smooth_le hμ hμL t
  calc 1 / (2 * (1 - fumGamma L μ t * L))
      ≤ 1 / (17 / 9 : ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
    _ ≤ 9 / 16 := by norm_num
/-- Scaled step-size variance prefactor bound
`fumGamma L μ t / (2 * (1 - fumGamma L μ t * L)) ≤ 9 / 16 * fumGamma L μ t` whenever `0 < μ` and
`μ ≤ L`. -/
theorem fumGamma_div_two_mul_one_sub_le {L μ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (t : ℕ) :
    fumGamma L μ t / (2 * (1 - fumGamma L μ t * L)) ≤ 9 / 16 * fumGamma L μ t := by
  rw [div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right (one_div_two_mul_one_sub_fumGamma_mul_le hμ hμL t)
    (fumGamma_pos hμ hμL t).le
/-- Smoothness-contraction inequality `9 * L ^ 2 * fumGamma L μ t ≤ μ / 2` whenever `0 < μ`. -/
theorem nine_mul_sq_mul_fumGamma_le {L μ : ℝ} (hμ : 0 < μ) (t : ℕ) :
    9 * L ^ 2 * fumGamma L μ t ≤ μ / 2 := by
  rcases eq_or_ne L 0 with rfl | hL
  · rw [zero_pow two_ne_zero, mul_zero, zero_mul]; positivity
  · have hL2 : 0 < L ^ 2 := sq_pos_of_ne_zero hL
    have hden_ge : 72 * L ^ 2 / μ ≤ μ * ((t : ℝ) + fumBeta L μ) := by
      have heq : μ * fumBeta L μ = 72 * L ^ 2 / μ := by rw [fumBeta_def]; field_simp [hμ.ne']
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    calc 9 * L ^ 2 * fumGamma L μ t
        = 36 * L ^ 2 / (μ * ((t : ℝ) + fumBeta L μ)) := by rw [fumGamma_def]; ring
      _ ≤ 36 * L ^ 2 / (72 * L ^ 2 / μ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = μ / 2 := by field_simp [hμ.ne', hL2.ne']; ring
/-- Exact variance-constant simplification: for `σSq = 64 * L ^ 2 * G ^ 2 / μ ^ 2 * m +
32 * L ^ 2 * ε / μ`, multiplying by `9 / (4 * μ)` yields
`4 * (fumKappa L μ) ^ 2 * G ^ 2 * m / μ + 2 * (fumKappa L μ) ^ 2 * ε`. -/
theorem nine_div_four_mul_variance_eq (L μ G m ε : ℝ) :
    9 / (4 * μ) * (64 * L ^ 2 * G ^ 2 / μ ^ 2 * m + 32 * L ^ 2 * ε / μ) =
      4 * (fumKappa L μ) ^ 2 * G ^ 2 * m / μ + 2 * (fumKappa L μ) ^ 2 * ε := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp [fumKappa_def]
  · rw [fumKappa_def]; field_simp [hμ]; ring
end FumParameters

/-! ### Single-step and multi-step telescoping `FUM` convergence bounds -/

section FumFeasibility
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Convex-combination feasibility of the `FUM` weighted average
`(fumWeightSum L μ T)⁻¹ • ∑ t ∈ Finset.range T, fumWeight L μ t • xSeq (t + 1)` in a convex set `D`
when `0 < μ`, `μ ≤ L`, `1 ≤ T`, and `xSeq (t + 1) ∈ D` for every `t < T`. -/
theorem fum_weighted_avg_mem {D : Set H} (hD_conv : Convex ℝ D)
    {L μ : ℝ} {T : ℕ} (hμ : 0 < μ) (hμL : μ ≤ L) (hT : 1 ≤ T)
    {xSeq : ℕ → H} (hx : ∀ t < T, xSeq (t + 1) ∈ D) :
    (fumWeightSum L μ T)⁻¹ • ∑ t ∈ Finset.range T, fumWeight L μ t • xSeq (t + 1) ∈ D := by
  have hZ_pos : 0 < fumWeightSum L μ T := fumWeightSum_pos hμ hμL hT
  rw [Finset.smul_sum]
  have hrew : ∑ t ∈ Finset.range T, (fumWeightSum L μ T)⁻¹ • (fumWeight L μ t • xSeq (t + 1)) =
      ∑ t ∈ Finset.range T, ((fumWeightSum L μ T)⁻¹ * fumWeight L μ t) • xSeq (t + 1) :=
    Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
  rw [hrew]
  refine hD_conv.sum_mem (fun t _ ↦ mul_nonneg (inv_nonneg.mpr hZ_pos.le)
    (fumWeight_pos hμ hμL t).le) ?_ (fun t ht ↦ hx t (Finset.mem_range.mp ht))
  rw [← Finset.mul_sum, sum_fumWeight_eq, inv_mul_cancel₀ hZ_pos.ne']
end FumFeasibility

section FumConvergence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One-step expected suboptimality bound for `FUM` at step size `fumGamma L μ t` over a discrete
finite probability space `(Ω, P)`: if `D` is compact, `g` satisfies `IsContinualComponent D μ L G g`
with `μ ≤ L`, `∀ ω, x ω ∈ D`, and
`∫ ω, ⟪gradient g (x ω) - gTil ω, x ω - constrainedMinimizer D g⟫_ℝ ∂P = 0`, then for
`xNext ω = metricProj D (x ω - fumGamma L μ t • gTil ω)` and `xStar = constrainedMinimizer D g`,
`∫ ω, (g (xNext ω) - g xStar) ∂P ≤ ∫ ω, (9 / 16 * fumGamma L μ t * ‖gTil ω - gradient g (x ω)‖ ^ 2 +
(1 - μ * fumGamma L μ t) / (2 * fumGamma L μ t) * ‖xStar - x ω‖ ^ 2 -
1 / (2 * fumGamma L μ t) * ‖xStar - xNext ω‖ ^ 2) ∂P`. -/
theorem fum_classic_step_bound
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {D : Set H} {μ L G : ℝ} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g) (hμL : μ ≤ L)
    (t : ℕ) {x gTil : Ω → H} (hx : ∀ ω, x ω ∈ D)
    (hunb : ∫ ω, ⟪gradient g (x ω) - gTil ω, x ω - constrainedMinimizer D g⟫_ℝ ∂P = 0) :
    ∫ ω, (g (metricProj D (x ω - fumGamma L μ t • gTil ω)) -
        g (constrainedMinimizer D g)) ∂P ≤
      ∫ ω, (9 / 16 * fumGamma L μ t * ‖gTil ω - gradient g (x ω)‖ ^ 2 +
        (1 - μ * fumGamma L μ t) / (2 * fumGamma L μ t) *
          ‖constrainedMinimizer D g - x ω‖ ^ 2 -
        1 / (2 * fumGamma L μ t) *
          ‖constrainedMinimizer D g -
            metricProj D (x ω - fumGamma L μ t • gTil ω)‖ ^ 2) ∂P := by
  have hΩ_ne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have huniv : P univ = 0 := by simp [eq_empty_of_isEmpty (univ : Set Ω)]
    exact one_ne_zero ((measure_univ (μ := P)).symm.trans huniv)
  obtain ⟨ω₀⟩ := hΩ_ne
  have hxStar : constrainedMinimizer D g ∈ D :=
    constrainedMinimizer_mem ⟨x ω₀, hx ω₀⟩ hD_comp hg.continuousOn
  have hμ : 0 < μ := hg.mu_pos
  have hγ_pos : 0 < fumGamma L μ t := fumGamma_pos hμ hμL t
  have hγL_lt : fumGamma L μ t * L < 1 :=
    (fumGamma_mul_smooth_le hμ hμL t).trans_lt (by norm_num)
  have hbase := projected_mirror_step_finite_integral_le P hD_comp.isClosed hg hγ_pos hγL_lt hx
    hxStar hunb
  refine hbase.trans (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_)
  have hpref := mul_le_mul_of_nonneg_right (fumGamma_div_two_mul_one_sub_le hμ hμL t)
    (sq_nonneg ‖gTil ω - gradient g (x ω)‖)
  linarith

/-- Pointwise feasibility `∀ ω, xHat ω ∈ D` for any `T`-round `FUM` trajectory generated by
projected steps `xSeq (t + 1) ω = metricProj D (xSeq t ω - fumGamma L μ t • gTilSeq t ω)` starting
from `xSeq 0 ω ∈ D` on a closed convex set `D` (`0 < μ ≤ L`, `1 ≤ T`). -/
theorem fum_seq_weighted_avg_mem {Ω : Type*} {D : Set H}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {L μ : ℝ} {T : ℕ} (hμ : 0 < μ) (hμL : μ ≤ L) (hT : 1 ≤ T)
    {xSeq gTilSeq : ℕ → Ω → H} (hx0 : ∀ ω, xSeq 0 ω ∈ D)
    (hstep : ∀ t < T, ∀ ω,
      xSeq (t + 1) ω = metricProj D (xSeq t ω - fumGamma L μ t • gTilSeq t ω)) :
    ∀ ω, (fumWeightSum L μ T)⁻¹ •
      ∑ t ∈ Finset.range T, fumWeight L μ t • xSeq (t + 1) ω ∈ D := by
  intro ω
  refine fum_weighted_avg_mem hD_conv hμ hμL hT (xSeq := fun k ↦ xSeq k ω) fun t ht ↦ ?_
  rw [hstep t ht ω]
  exact metricProj_mem ⟨xSeq 0 ω, hx0 ω⟩ hD_closed hD_conv _

private lemma fum_seq_mem_of_le {Ω : Type*} {D : Set H}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {L μ : ℝ} {T : ℕ}
    {xSeq gTilSeq : ℕ → Ω → H} (hx0 : ∀ ω, xSeq 0 ω ∈ D)
    (hstep : ∀ t < T, ∀ ω,
      xSeq (t + 1) ω = metricProj D (xSeq t ω - fumGamma L μ t • gTilSeq t ω)) :
    ∀ t ≤ T, ∀ ω, xSeq t ω ∈ D
  | 0, _, ω => hx0 ω
  | t + 1, ht, ω => by
      rw [hstep t (Nat.lt_of_succ_le ht) ω]
      exact metricProj_mem ⟨xSeq 0 ω, hx0 ω⟩ hD_closed hD_conv _

private lemma integral_sum_range_eq {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℕ) (φ : ℕ → Ω → ℝ) :
    ∫ ω, (∑ t ∈ Finset.range T, φ t ω) ∂P = ∑ t ∈ Finset.range T, ∫ ω, φ t ω ∂P := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma fum_weighted_step_le
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {D : Set H} {μ L G σSq : ℝ} {g : H → ℝ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g)
    (hμL : μ ≤ L) (hσ : 0 ≤ σSq) (t : ℕ)
    {x xNext gTil : Ω → H} (hx : ∀ ω, x ω ∈ D)
    (hstep : ∀ ω, xNext ω = metricProj D (x ω - fumGamma L μ t • gTil ω))
    (hunb : ∫ ω, ⟪gradient g (x ω) - gTil ω, x ω - constrainedMinimizer D g⟫_ℝ ∂P = 0)
    (hvar : ∫ ω, ‖gTil ω - gradient g (x ω)‖ ^ 2 ∂P ≤
      8 * L ^ 2 * (∫ ω, ‖x ω - constrainedMinimizer D g‖ ^ 2 ∂P) + σSq) :
    let β := fumBeta L μ
    let xStar := constrainedMinimizer D g
    fumWeight L μ t * (∫ ω, (g (xNext ω) - g xStar) ∂P) ≤
      μ / 8 * ((t : ℝ) + β - 1) * ((t : ℝ) + β - 2) * (∫ ω, ‖x ω - xStar‖ ^ 2 ∂P) -
        μ / 8 * (((t : ℝ) + 1) + β - 1) * (((t : ℝ) + 1) + β - 2) *
          (∫ ω, ‖xNext ω - xStar‖ ^ 2 ∂P) +
        9 / (4 * μ) * σSq := by
  set β := fumBeta L μ
  set xStar := constrainedMinimizer D g
  set γ := fumGamma L μ t
  have hμ : 0 < μ := hg.mu_pos
  have hβ_ge : 72 ≤ β := seventy_two_le_fumBeta hμ hμL
  have htβ_pos : 0 < (t : ℝ) + β := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hw_pos : 0 < fumWeight L μ t := fumWeight_pos hμ hμL t
  have hγ_pos : 0 < γ := fumGamma_pos hμ hμL t
  have hclassic : ∫ ω, (g (xNext ω) - g xStar) ∂P ≤
      ∫ ω, (9 / 16 * γ * ‖gTil ω - gradient g (x ω)‖ ^ 2 +
        (1 - μ * γ) / (2 * γ) * ‖xStar - x ω‖ ^ 2 -
        1 / (2 * γ) * ‖xStar - xNext ω‖ ^ 2) ∂P := by
    have hb := fum_classic_step_bound P hD_comp hg hμL t hx hunb
    simpa only [γ, xStar, ← hstep] using hb
  have hrhs_split : ∫ ω, (9 / 16 * γ * ‖gTil ω - gradient g (x ω)‖ ^ 2 +
        (1 - μ * γ) / (2 * γ) * ‖xStar - x ω‖ ^ 2 -
        1 / (2 * γ) * ‖xStar - xNext ω‖ ^ 2) ∂P =
      9 / 16 * γ * (∫ ω, ‖gTil ω - gradient g (x ω)‖ ^ 2 ∂P) +
        (1 - μ * γ) / (2 * γ) * (∫ ω, ‖x ω - xStar‖ ^ 2 ∂P) -
        1 / (2 * γ) * (∫ ω, ‖xNext ω - xStar‖ ^ 2 ∂P) := by
    have h1 : (fun ω ↦ ‖xStar - x ω‖ ^ 2) = (fun ω ↦ ‖x ω - xStar‖ ^ 2) :=
      funext fun ω ↦ by rw [norm_sub_rev]
    have h2 : (fun ω ↦ ‖xStar - xNext ω‖ ^ 2) = (fun ω ↦ ‖xNext ω - xStar‖ ^ 2) :=
      funext fun ω ↦ by rw [norm_sub_rev]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul, integral_const_mul, h1, h2]
  rw [hrhs_split] at hclassic
  have h9L : 9 * L ^ 2 * γ ≤ μ / 2 := nine_mul_sq_mul_fumGamma_le hμ t
  have hdist_nn : 0 ≤ ∫ ω, ‖x ω - xStar‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hstep_unweighted : ∫ ω, (g (xNext ω) - g xStar) ∂P ≤
      (1 / (2 * γ) - μ / 4) * (∫ ω, ‖x ω - xStar‖ ^ 2 ∂P) -
        1 / (2 * γ) * (∫ ω, ‖xNext ω - xStar‖ ^ 2 ∂P) + 9 / 16 * γ * σSq := by
    have hvar_mul := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ 9 / 16 * γ)
    have hcoeff : 9 / 16 * γ * (8 * L ^ 2) + (1 - μ * γ) / (2 * γ) ≤ 1 / (2 * γ) - μ / 4 := by
      have hsplit : (1 - μ * γ) / (2 * γ) = 1 / (2 * γ) - μ / 2 := by field_simp [hγ_pos.ne']
      rw [hsplit]; linarith
    linarith [mul_le_mul_of_nonneg_right hcoeff hdist_nn]
  have hscaled := mul_le_mul_of_nonneg_left hstep_unweighted hw_pos.le
  have hγ_inv : 1 / (2 * γ) = μ * ((t : ℝ) + β) / 8 := by
    dsimp only [γ, β]; rw [fumGamma_def]; field_simp [hμ.ne', htβ_pos.ne']; ring
  have hc1 : fumWeight L μ t * (1 / (2 * γ) - μ / 4) =
      μ / 8 * ((t : ℝ) + β - 1) * ((t : ℝ) + β - 2) := by
    rw [fumWeight_def, hγ_inv]; dsimp only [β]; ring
  have hc2 : fumWeight L μ t * (1 / (2 * γ)) =
      μ / 8 * (((t : ℝ) + 1) + β - 1) * (((t : ℝ) + 1) + β - 2) := by
    rw [fumWeight_def, hγ_inv]; dsimp only [β]; ring
  have hc3 : fumWeight L μ t * (9 / 16 * γ * σSq) ≤ 9 / (4 * μ) * σSq := by
    have hratio : ((t : ℝ) + β - 1) / ((t : ℝ) + β) ≤ 1 :=
      (div_le_one htβ_pos).mpr (by linarith)
    have heq : fumWeight L μ t * (9 / 16 * γ * σSq) =
        9 / (4 * μ) * σSq * (((t : ℝ) + β - 1) / ((t : ℝ) + β)) := by
      rw [fumWeight_def]; dsimp only [γ, β]; rw [fumGamma_def]
      field_simp [hμ.ne', htβ_pos.ne']; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ 9 / (4 * μ) * σSq)).trans_eq
      (mul_one _)
  rw [mul_add, mul_sub, ← mul_assoc, ← mul_assoc, hc1, hc2] at hscaled
  linarith

/-- Multi-step telescoping suboptimality bound for `T` iterations (`1 ≤ T`) of `FUM` on a compact
domain `D` over a discrete finite probability space `(Ω, P)`: if `g` satisfies
`IsContinualComponent D μ L G g` with `μ ≤ L`, `xSeq` evolves from `xSeq 0 ω ∈ D` via
`xSeq (t + 1) ω = metricProj D (xSeq t ω - fumGamma L μ t • gTilSeq t ω)`, `gTilSeq` satisfies
orthogonality `∫ ω, ⟪gradient g (xSeq t ω) - gTilSeq t ω, xSeq t ω - xStar⟫_ℝ ∂P = 0` and variance
growth `∫ ω, ‖gTilSeq t ω - gradient g (xSeq t ω)‖ ^ 2 ∂P ≤`
`8 * L ^ 2 * ∫ ω, ‖xSeq t ω - xStar‖ ^ 2 ∂P + σSq` (`0 ≤ σSq`) for all `t < T`, then the weighted
iterate average `xHat` satisfies `∫ ω, (g (xHat ω) - g xStar) ∂P ≤ (fumWeightSum L μ T)⁻¹ *
(μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) * ∫ ω, ‖xSeq 0 ω - xStar‖ ^ 2 ∂P +
9 / (4 * μ) * σSq * T)`. -/
theorem fum_weighted_avg_sub_le
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {D : Set H} {μ L G σSq : ℝ} {g : H → ℝ} {T : ℕ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g)
    (hμL : μ ≤ L) (hT : 1 ≤ T) (hσ : 0 ≤ σSq)
    {xSeq gTilSeq : ℕ → Ω → H} (hx0 : ∀ ω, xSeq 0 ω ∈ D)
    (hstep : ∀ t < T, ∀ ω,
      xSeq (t + 1) ω = metricProj D (xSeq t ω - fumGamma L μ t • gTilSeq t ω))
    (hunb : ∀ t < T,
      ∫ ω, ⟪gradient g (xSeq t ω) - gTilSeq t ω,
        xSeq t ω - constrainedMinimizer D g⟫_ℝ ∂P = 0)
    (hvar : ∀ t < T,
      ∫ ω, ‖gTilSeq t ω - gradient g (xSeq t ω)‖ ^ 2 ∂P ≤
        8 * L ^ 2 * (∫ ω, ‖xSeq t ω - constrainedMinimizer D g‖ ^ 2 ∂P) + σSq) :
    ∫ ω, (g ((fumWeightSum L μ T)⁻¹ •
        ∑ t ∈ Finset.range T, fumWeight L μ t • xSeq (t + 1) ω) -
      g (constrainedMinimizer D g)) ∂P ≤
      (fumWeightSum L μ T)⁻¹ *
        (μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) *
            (∫ ω, ‖xSeq 0 ω - constrainedMinimizer D g‖ ^ 2 ∂P) +
          9 / (4 * μ) * σSq * (T : ℝ)) := by
  set β := fumBeta L μ
  set xStar := constrainedMinimizer D g
  set Z := fumWeightSum L μ T
  set xHat : Ω → H := fun ω ↦ Z⁻¹ • ∑ t ∈ Finset.range T, fumWeight L μ t • xSeq (t + 1) ω
  have hμ : 0 < μ := hg.mu_pos
  have hZ_pos : 0 < Z := fumWeightSum_pos hμ hμL hT
  have hx_mem : ∀ t ≤ T, ∀ ω, xSeq t ω ∈ D :=
    fum_seq_mem_of_le hD_comp.isClosed hg.convex_domain hx0 hstep
  let Φ : ℕ → ℝ := fun t ↦
    μ / 8 * ((t : ℝ) + β - 1) * ((t : ℝ) + β - 2) * (∫ ω, ‖xSeq t ω - xStar‖ ^ 2 ∂P)
  have hsum_steps : ∑ t ∈ Finset.range T,
      fumWeight L μ t * (∫ ω, (g (xSeq (t + 1) ω) - g xStar) ∂P) ≤
      ∑ t ∈ Finset.range T, (Φ t - Φ (t + 1) + 9 / (4 * μ) * σSq) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hst := fum_weighted_step_le P hD_comp hg hμL hσ t (hx_mem t ht_lt.le) (hstep t ht_lt)
      (hunb t ht_lt) (hvar t ht_lt)
    simpa only [Φ, Nat.cast_add, Nat.cast_one] using hst
  have htele : ∑ t ∈ Finset.range T, (Φ t - Φ (t + 1) + 9 / (4 * μ) * σSq) =
      Φ 0 - Φ T + 9 / (4 * μ) * σSq * (T : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_range_sub', Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have hΦT_nn : 0 ≤ Φ T := by
    dsimp only [Φ]
    have hβ := seventy_two_le_fumBeta hμ hμL
    have hT1 : 0 ≤ (T : ℝ) + β - 1 := by linarith [Nat.cast_nonneg (α := ℝ) T]
    have hT2 : 0 ≤ (T : ℝ) + β - 2 := by linarith [Nat.cast_nonneg (α := ℝ) T]
    have hint_nn : 0 ≤ ∫ ω, ‖xSeq T ω - xStar‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  have hΦ0 : Φ 0 = μ / 8 * (β - 1) * (β - 2) * (∫ ω, ‖xSeq 0 ω - xStar‖ ^ 2 ∂P) := by
    simp only [Φ, Nat.cast_zero, zero_add]
  have hjensen_pt : ∀ ω, g (xHat ω) - g xStar ≤
      Z⁻¹ * ∑ t ∈ Finset.range T, fumWeight L μ t * (g (xSeq (t + 1) ω) - g xStar) := by
    intro ω
    have hrew : xHat ω = ∑ t ∈ Finset.range T, (Z⁻¹ * fumWeight L μ t) • xSeq (t + 1) ω := by
      dsimp only [xHat]; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
    have hw_sum : ∑ t ∈ Finset.range T, (Z⁻¹ * fumWeight L μ t) = 1 := by
      rw [← Finset.mul_sum, sum_fumWeight_eq, inv_mul_cancel₀ hZ_pos.ne']
    have hj := hg.convexOn.map_sum_le
      (fun t _ ↦ mul_nonneg (inv_nonneg.mpr hZ_pos.le) (fumWeight_pos hμ hμL t).le)
      hw_sum (fun t ht ↦ hx_mem (t + 1) (Finset.mem_range.mp ht) ω)
    rw [← hrew] at hj
    have hconst : g xStar = ∑ t ∈ Finset.range T, (Z⁻¹ * fumWeight L μ t) * g xStar := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    have hrhs_eq : ∑ t ∈ Finset.range T, (Z⁻¹ * fumWeight L μ t) • g (xSeq (t + 1) ω) - g xStar =
        Z⁻¹ * ∑ t ∈ Finset.range T, fumWeight L μ t * (g (xSeq (t + 1) ω) - g xStar) := by
      nth_rw 1 [hconst]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul]; ring
    linarith
  have hjensen_int : ∫ ω, (g (xHat ω) - g xStar) ∂P ≤
      Z⁻¹ * ∑ t ∈ Finset.range T, fumWeight L μ t * (∫ ω, (g (xSeq (t + 1) ω) - g xStar) ∂P) := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite hjensen_pt).trans_eq ?_
    rw [integral_const_mul, integral_sum_range_eq P T]
    exact congrArg (Z⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _)
  exact hjensen_int.trans (mul_le_mul_of_nonneg_left
    (by linarith [hsum_steps, htele, hΦT_nn, hΦ0] :
      ∑ t ∈ Finset.range T, fumWeight L μ t * (∫ ω, (g (xSeq (t + 1) ω) - g xStar) ∂P) ≤
        μ / 8 * (β - 1) * (β - 2) * (∫ ω, ‖xSeq 0 ω - xStar‖ ^ 2 ∂P) +
          9 / (4 * μ) * σSq * (T : ℝ))
    (inv_nonneg.mpr hZ_pos.le))

/-- Stage-inductive `FUM` convergence bound combining `fum_weighted_avg_sub_le`,
quadratic growth at a prior stage objective `gPrev`, and
`nine_div_four_mul_variance_eq`: if
`∫ ω, (gPrev (xHatPrev ω) - gPrev (constrainedMinimizer D gPrev)) ∂P ≤ ε` for feasible
`xHatPrev : Ω → H` and the estimator variance satisfies
`∫ ω, ‖gTilSeq t ω - gradient g (xSeq t ω)‖ ^ 2 ∂P ≤ 8 * L ^ 2 * ∫ ω, ‖xSeq t ω - xStar‖ ^ 2 ∂P +
64 * L ^ 2 * G ^ 2 / μ ^ 2 * m + 16 * L ^ 2 * ∫ ω, ‖xPrevStar - xHatPrev ω‖ ^ 2 ∂P` (`0 ≤ m`),
then the `FUM` output `xHat` satisfies
`∫ ω, (g (xHat ω) - g xStar) ∂P ≤ (fumWeightSum L μ T)⁻¹ *
(μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) * ∫ ω, ‖xSeq 0 ω - xStar‖ ^ 2 ∂P +
(4 * (fumKappa L μ) ^ 2 * G ^ 2 * m / μ + 2 * (fumKappa L μ) ^ 2 * ε) * T)`. -/
theorem fum_converge_bound
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {D : Set H} {μ L G LPrev GPrev m ε : ℝ} {g gPrev : H → ℝ} {T : ℕ}
    (hD_comp : IsCompact D) (hg : IsContinualComponent D μ L G g)
    (hgPrev : IsContinualComponent D μ LPrev GPrev gPrev)
    (hμL : μ ≤ L) (hT : 1 ≤ T) (hm : 0 ≤ m)
    {xHatPrev : Ω → H} (hxPrev : ∀ ω, xHatPrev ω ∈ D)
    (hPrev_eps : ∫ ω, (gPrev (xHatPrev ω) - gPrev (constrainedMinimizer D gPrev)) ∂P ≤ ε)
    {xSeq gTilSeq : ℕ → Ω → H} (hx0 : ∀ ω, xSeq 0 ω ∈ D)
    (hstep : ∀ t < T, ∀ ω,
      xSeq (t + 1) ω = metricProj D (xSeq t ω - fumGamma L μ t • gTilSeq t ω))
    (hunb : ∀ t < T,
      ∫ ω, ⟪gradient g (xSeq t ω) - gTilSeq t ω,
        xSeq t ω - constrainedMinimizer D g⟫_ℝ ∂P = 0)
    (hvar : ∀ t < T,
      ∫ ω, ‖gTilSeq t ω - gradient g (xSeq t ω)‖ ^ 2 ∂P ≤
        8 * L ^ 2 * (∫ ω, ‖xSeq t ω - constrainedMinimizer D g‖ ^ 2 ∂P) +
          64 * L ^ 2 * G ^ 2 / μ ^ 2 * m +
          16 * L ^ 2 * (∫ ω, ‖constrainedMinimizer D gPrev - xHatPrev ω‖ ^ 2 ∂P)) :
    ∫ ω, (g ((fumWeightSum L μ T)⁻¹ •
        ∑ t ∈ Finset.range T, fumWeight L μ t • xSeq (t + 1) ω) -
      g (constrainedMinimizer D g)) ∂P ≤
      (fumWeightSum L μ T)⁻¹ *
        (μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) *
            (∫ ω, ‖xSeq 0 ω - constrainedMinimizer D g‖ ^ 2 ∂P) +
          (4 * (fumKappa L μ) ^ 2 * G ^ 2 * m / μ + 2 * (fumKappa L μ) ^ 2 * ε) * (T : ℝ)) := by
  have hμ : 0 < μ := hg.mu_pos
  set xPrevStar := constrainedMinimizer D gPrev
  have hqg_int : μ / 2 * (∫ ω, ‖xPrevStar - xHatPrev ω‖ ^ 2 ∂P) ≤
      ∫ ω, (gPrev (xHatPrev ω) - gPrev xPrevStar) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_
    rw [norm_sub_rev]
    exact half_mul_norm_sub_constrainedMinimizer_sq_le hD_comp hgPrev (hxPrev ω)
  have hprev_dist_nn : 0 ≤ ∫ ω, ‖xPrevStar - xHatPrev ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hε_nn : 0 ≤ ε := by linarith [mul_nonneg (by positivity : 0 ≤ μ / 2) hprev_dist_nn]
  have hprev_dist_le : ∫ ω, ‖xPrevStar - xHatPrev ω‖ ^ 2 ∂P ≤ 2 * ε / μ :=
    (le_div_iff₀ hμ).mpr (by linarith)
  set σSq := 64 * L ^ 2 * G ^ 2 / μ ^ 2 * m + 32 * L ^ 2 * ε / μ
  have hvar' : ∀ t < T,
      ∫ ω, ‖gTilSeq t ω - gradient g (xSeq t ω)‖ ^ 2 ∂P ≤
        8 * L ^ 2 * (∫ ω, ‖xSeq t ω - constrainedMinimizer D g‖ ^ 2 ∂P) + σSq := fun t ht ↦ by
    have h16 := mul_le_mul_of_nonneg_left hprev_dist_le (by positivity : 0 ≤ 16 * L ^ 2)
    have h16_eq : 16 * L ^ 2 * (2 * ε / μ) = 32 * L ^ 2 * ε / μ := by ring
    linarith [hvar t ht]
  have hmain := fum_weighted_avg_sub_le P hD_comp hg hμL hT (by positivity) hx0 hstep hunb hvar'
  rwa [nine_div_four_mul_variance_eq] at hmain
end FumConvergence

/-! ### Intended-domain non-vacuity witness on `unitHypercube` and ridge regression -/

section BenchmarkNonVacuity

private def rademacherFlip {T : ℕ} (j : Fin T) : (Fin T → Bool) ≃ (Fin T → Bool) where
  toFun ω s := if s = j then !ω s else ω s
  invFun ω s := if s = j then !ω s else ω s
  left_inv ω := funext fun s ↦ by by_cases h : s = j <;> simp [h]
  right_inv ω := funext fun s ↦ by by_cases h : s = j <;> simp [h]

/-- Concrete multi-step stochastic non-vacuity witness for `fum_weighted_avg_sub_le`
on the nontrivial compact domain `unitHypercube d` (`0 < d`) and nontrivial Rademacher tape space
`Fin T → Bool` (`1 ≤ T`) under uniform product measure, optimizing `ridgeLoss a b lam` (`0 < lam`)
with independent zero-mean noise of variance `‖v‖ ^ 2`. -/
theorem fum_unitHypercube_ridgeLoss_sub_le {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T)
    (a v : EuclideanSpace ℝ (Fin d)) (b : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ unitHypercube d) :
    let P : Measure (Fin T → Bool) := ((Fintype.card (Fin T → Bool) : ℝ≥0∞))⁻¹ • Measure.count
    let μ := 2 * lam
    let L := 2 * ‖a‖ ^ 2 + 2 * lam
    let g := ridgeLoss a b lam
    let noise : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin d) :=
      fun t ω ↦ if ht : t < T then (if ω ⟨t, ht⟩ then v else -v) else 0
    let xSeq : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin d) :=
      Nat.rec (fun _ ↦ x₀) fun k xk ω ↦
        metricProj (unitHypercube d) (xk ω - fumGamma L μ k • (gradient g (xk ω) + noise k ω))
    let xHat : (Fin T → Bool) → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (fumWeightSum L μ T)⁻¹ • ∑ t ∈ Finset.range T, fumWeight L μ t • xSeq (t + 1) ω
    (unitHypercube d).Nontrivial ∧ Nontrivial (Fin T → Bool) ∧ IsProbabilityMeasure P ∧
      (∀ ω, xHat ω ∈ unitHypercube d) ∧
      ∫ ω, (g (xHat ω) - g (constrainedMinimizer (unitHypercube d) g)) ∂P ≤
        (fumWeightSum L μ T)⁻¹ * (μ / 8 * (fumBeta L μ - 1) * (fumBeta L μ - 2) *
          ‖x₀ - constrainedMinimizer (unitHypercube d) g‖ ^ 2 +
          9 / (4 * μ) * ‖v‖ ^ 2 * (T : ℝ)) := by
  set P : Measure (Fin T → Bool) := ((Fintype.card (Fin T → Bool) : ℝ≥0∞))⁻¹ • Measure.count
  set μ := 2 * lam
  set L := 2 * ‖a‖ ^ 2 + 2 * lam
  set g := ridgeLoss a b lam
  set noise : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ if ht : t < T then (if ω ⟨t, ht⟩ then v else -v) else 0
  set xSeq : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin d) :=
    Nat.rec (fun _ ↦ x₀) fun k xk ω ↦
      metricProj (unitHypercube d) (xk ω - fumGamma L μ k • (gradient g (xk ω) + noise k ω))
  set gTilSeq : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ gradient g (xSeq t ω) + noise t ω
  set xHat : (Fin T → Bool) → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (fumWeightSum L μ T)⁻¹ • ∑ t ∈ Finset.range T, fumWeight L μ t • xSeq (t + 1) ω
  have hΩ_nt : Nontrivial (Fin T → Bool) :=
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h ⟨0, hT⟩)⟩
  have hcard_pos : 0 < Fintype.card (Fin T → Bool) := Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard_pos.ne') (ENNReal.natCast_ne_top _)
  have hg := isContinualComponent_unitHypercube_ridgeLoss d a b hlam
  have hμ : 0 < μ := by positivity
  have hμL : μ ≤ L := hg.le_smooth_of_nontrivial (nontrivial_unitHypercube hd)
  have hstep : ∀ t < T, ∀ ω,
      xSeq (t + 1) ω = metricProj (unitHypercube d) (xSeq t ω - fumGamma L μ t • gTilSeq t ω) :=
    fun _ _ _ ↦ rfl
  have hxHat_mem : ∀ ω, xHat ω ∈ unitHypercube d :=
    fum_seq_weighted_avg_mem (isClosed_unitHypercube d) (convex_unitHypercube d) hμ hμL hT
      (fun _ ↦ hx₀) hstep
  have hflip_inv : ∀ (j : Fin T) (k : ℕ), k ≤ j.1 →
      ∀ ω, xSeq k (rademacherFlip j ω) = xSeq k ω := by
    intro j k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk ω
      have hk_lt_j : k < j.1 := Nat.lt_of_succ_le hk
      have hk_lt_T : k < T := hk_lt_j.trans j.2
      have hne : (⟨k, hk_lt_T⟩ : Fin T) ≠ j := Fin.ne_of_lt hk_lt_j
      have hnoise : noise k (rademacherFlip j ω) = noise k ω := by
        simp [noise, hk_lt_T, rademacherFlip, hne]
      change metricProj (unitHypercube d)
          (xSeq k (rademacherFlip j ω) - fumGamma L μ k •
            (gradient g (xSeq k (rademacherFlip j ω)) + noise k (rademacherFlip j ω))) =
        metricProj (unitHypercube d)
          (xSeq k ω - fumGamma L μ k • (gradient g (xSeq k ω) + noise k ω))
      rw [ih hk_lt_j.le ω, hnoise]
  set xStar := constrainedMinimizer (unitHypercube d) g
  have hunb : ∀ t < T, ∫ ω, ⟪gradient g (xSeq t ω) - gTilSeq t ω, xSeq t ω - xStar⟫_ℝ ∂P = 0 := by
    intro t ht
    let j : Fin T := ⟨t, ht⟩
    let φ : (Fin T → Bool) → ℝ := fun ω ↦ ⟪gradient g (xSeq t ω) - gTilSeq t ω, xSeq t ω - xStar⟫_ℝ
    have hφ_flip : ∀ ω, φ (rademacherFlip j ω) = -φ ω := fun ω ↦ by
      have hx_eq : xSeq t (rademacherFlip j ω) = xSeq t ω := hflip_inv j t le_rfl ω
      have hn_eq : noise t (rademacherFlip j ω) = -noise t ω := by
        have hfj : rademacherFlip j ω ⟨t, ht⟩ = !ω ⟨t, ht⟩ := by simp [rademacherFlip, j]
        dsimp only [noise]; rw [dite_eq_left ht, dite_eq_left ht, hfj]
        cases ω ⟨t, ht⟩ <;> simp
      dsimp only [φ, gTilSeq]
      rw [sub_add_cancel_left, sub_add_cancel_left, hx_eq, hn_eq, neg_neg, inner_neg_left, neg_neg]
    have hsum_neg : ∑ ω : Fin T → Bool, φ ω = -(∑ ω : Fin T → Bool, φ ω) := by
      calc ∑ ω : Fin T → Bool, φ ω
          = ∑ ω : Fin T → Bool, φ (rademacherFlip j ω) :=
            (Equiv.sum_comp (rademacherFlip j) φ).symm
        _ = ∑ ω : Fin T → Bool, -φ ω := Finset.sum_congr rfl fun ω _ ↦ hφ_flip ω
        _ = -(∑ ω : Fin T → Bool, φ ω) := Finset.sum_neg_distrib φ
    have hsum0 : ∑ ω : Fin T → Bool, φ ω = 0 := by linarith
    change ∫ ω, φ ω ∂P = 0
    rw [show P = ((Fintype.card (Fin T → Bool) : ℝ≥0∞))⁻¹ • Measure.count from rfl,
      integral_smul_measure, integral_count, smul_eq_mul, hsum0, mul_zero]
  have hvar : ∀ t < T, ∫ ω, ‖gTilSeq t ω - gradient g (xSeq t ω)‖ ^ 2 ∂P ≤
      8 * L ^ 2 * (∫ ω, ‖xSeq t ω - xStar‖ ^ 2 ∂P) + ‖v‖ ^ 2 := by
    intro t ht
    have hpt : ∀ ω, ‖gTilSeq t ω - gradient g (xSeq t ω)‖ ^ 2 = ‖v‖ ^ 2 := fun ω ↦ by
      dsimp only [gTilSeq, noise]; rw [add_sub_cancel_left, dite_eq_left ht]
      cases ω ⟨t, ht⟩ <;> simp
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
    have hint_nn : 0 ≤ ∫ ω, ‖xSeq t ω - xStar‖ ^ 2 ∂P :=
      integral_nonneg fun ω ↦ sq_nonneg ‖xSeq t ω - xStar‖
    linarith [mul_nonneg (by positivity : 0 ≤ 8 * L ^ 2) hint_nn]
  have hsub := fum_weighted_avg_sub_le P (isCompact_unitHypercube d) hg hμL hT (sq_nonneg ‖v‖)
    (fun _ ↦ hx₀) hstep hunb hvar
  have hx0_int : ∫ ω, ‖xSeq 0 ω - xStar‖ ^ 2 ∂P = ‖x₀ - xStar‖ ^ 2 := by
    change ∫ _ : Fin T → Bool, ‖x₀ - xStar‖ ^ 2 ∂P = ‖x₀ - xStar‖ ^ 2
    rw [integral_const, probReal_univ, one_smul]
  rw [hx0_int] at hsub
  exact ⟨nontrivial_unitHypercube hd, hΩ_nt, hP_prob, hxHat_mem, hsub⟩
end BenchmarkNonVacuity

end Papers.arxiv_2406_04731
