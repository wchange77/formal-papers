module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhou Hu, Harpreet S. Dhillon, R. Michael
   Buehrer, "Foundations of Vision-Based Localization: A New Approach to Localizability Analysis
   Using Stochastic Geometry", arXiv:2409.09525 (v1), https://arxiv.org/abs/2409.09525. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09525.Comparisons

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2409.09525v1`)

This module verifies that the hypothesis bundles and custom predicates/sets across `Model`,
`RadialLaw`, `RangeVectors`, `RelativeLocations`, `RangeSets`, and `Comparisons` are jointly
consistent and witnessed on genuine, non-degenerate planar Poisson point process, visibility disk,
multi-landmark configuration, and separated candidate-grid objects (avoiding degenerate `lam = 0`,
`dv = 0`, or empty-pattern realizations):

- `nonvacuity_model_and_count`: positive intensity `lam = 1`, `dv = 1`, separated candidate
  `!₂[2, 0]`, strict `(0, 1 - exp (-2 * m))` count-based localizability, and a 3-point
  `PointConfig PlanarPoint` producing distinct non-singleton visible patterns at `0` (`card = 2`)
  and `!₂[2, 0]` (`card = 1`).
- `nonvacuity_rangeVector`: genuine `(lam = 1/4, dv = 1, ε = 1/4, x = !₂[2, 0])` range-vector
  localizability strictly inside `(0, 1 - exp (-2 * m))`, plus three 2-point patterns in
  `Metric.ball 0 1` witnessing both `rangeVectorOverlap (1 / 4)` / `noisyRangeSet` membership and
  non-overlap `¬ rangeVectorOverlap (1 / 4)` for separated ranges.
- `nonvacuity_relativeLocations`: interior 2-point pattern `s = {!₂[0, 1/2], !₂[1/4, 0]}` in
  `Metric.ball 0 1` satisfying `∀ p ∈ s, ‖p‖ + 1 / 4 ≤ 1` (`prob_relLocOverlap_ge_of_interior`)
  with strictly positive `(0, 1)` bounds for repaired `the2`.
- `nonvacuity_rangeSets`: interior 2-point pattern and strictly positive `(0, 1)` bounds for
  repaired `the3` (`localizabilityProb_rangeSet_ge_repaired` and
  `localizabilityProb_rangeSet_le_repaired`).
- `nonvacuity_modality_separation_and_noisy_sets`: concrete 2-landmark patterns witnessing
  `noisyRangeSet`, `noisyRelLocSet`, `noisyRangePermSet`, `orderedRangeOverlap`, and strict
  pointwise separation (`rangeSetOverlap` holding with matching distance `0` on swapped axes while
  both `rangeVectorOverlap` and `relLocOverlap` fail).
- `nonvacuity_comparisons_and_candidates`: strict Table I `α` ordering (`0 < diskBallOverlapFrac <
  (ε / dv)^2 < rangeOverlapFrac < 1`), `n = 4` separated planar candidates `![!₂[2, 0],
  !₂[0, 2], !₂[-2, 0]]`, and `n = 100` separated planar candidates `(i + 1) • !₂[2, 0]`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal Real

namespace Papers.arxiv_2409_09525

private lemma norm_east_nv {r : ℝ} (hr : 0 ≤ r) : ‖(!₂[r, (0 : ℝ)] : PlanarPoint)‖ = r := by
  have hsq : ‖(!₂[r, (0 : ℝ)] : PlanarPoint)‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg (!₂[r, (0 : ℝ)] : PlanarPoint)]

private lemma norm_north_nv {r : ℝ} (hr : 0 ≤ r) : ‖(!₂[(0 : ℝ), r] : PlanarPoint)‖ = r := by
  have hsq : ‖(!₂[(0 : ℝ), r] : PlanarPoint)‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two]
  nlinarith [norm_nonneg (!₂[(0 : ℝ), r] : PlanarPoint)]

private lemma besselI_zero_gt_one {z : ℝ} (hz : 0 < z) : 1 < Real.besselI 0 z := by
  have hsum := by simpa only [Nat.cast_zero, add_zero] using Real.hasSum_besselI_natCast 0 z
  have hle := (hsum.summable.sum_le_tsum (Finset.range 2) fun _ _ ↦ by
    rw [pow_mul]
    positivity).trans_eq hsum.tsum_eq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, pow_zero,
    Nat.factorial_zero, Nat.cast_one, mul_one, div_one, Nat.factorial_one] at hle
  have hz2 : 0 < (z / 2) ^ 2 := by positivity
  linarith

private lemma pt_ne_of_first {a b c d : ℝ} (h : a ≠ c) :
    (!₂[a, b] : PlanarPoint) ≠ (!₂[c, d] : PlanarPoint) := by
  intro heq
  exact h (by simpa using congrArg (fun p : PlanarPoint ↦ p 0) heq)

private lemma clockwiseAngle_north_pos {r : ℝ} (hr : 0 < r) :
    clockwiseAngle (!₂[(0 : ℝ), r] : PlanarPoint) = 0 := by
  have heq : (!₂[(0 : ℝ), r] : PlanarPoint) = r • (!₂[(0 : ℝ), 1] : PlanarPoint) := by
    ext i
    fin_cases i
    · simp
    · simp
  rw [heq, clockwiseAngle_smul_of_pos hr, clockwiseAngle_north]

private lemma clockwiseAngle_east_pos {r : ℝ} (hr : 0 < r) :
    clockwiseAngle (!₂[r, (0 : ℝ)] : PlanarPoint) = π / 2 := by
  have heq : (!₂[r, (0 : ℝ)] : PlanarPoint) = r • (!₂[(1 : ℝ), 0] : PlanarPoint) := by
    ext i
    fin_cases i
    · simp
    · simp
  rw [heq, clockwiseAngle_smul_of_pos hr, clockwiseAngle_east]

private lemma clockSortedPoints_north_east {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    clockSortedPoints ({!₂[(0 : ℝ), r₁], !₂[r₂, (0 : ℝ)]} : Finset PlanarPoint) =
      [!₂[(0 : ℝ), r₁], !₂[r₂, (0 : ℝ)]] := by
  refine (eq_clockSortedPoints_of_perm_of_pairwise ?_ ?_).symm
  · have hne : (!₂[(0 : ℝ), r₁] : PlanarPoint) ∉ [(!₂[r₂, (0 : ℝ)] : PlanarPoint)] := by
      simp [pt_ne_of_first hr₂.ne]
    exact (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨hne, List.nodup_singleton _⟩)
      (Finset.nodup_toList _)).mpr fun z ↦ by simp
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil, and_true]
    rw [polarSortKey_def, polarSortKey_def, Prod.Lex.toLex_le_toLex]
    refine ⟨Or.inl ?_, fun _ h ↦ by simp at h⟩
    rw [clockwiseAngle_north_pos hr₁, clockwiseAngle_east_pos hr₂]
    positivity

private lemma localizabilityProb_count_pos_nv {lam : ℝ≥0} (hlam : 0 < lam) {dv : ℝ}
    (hdv : 0 < dv) {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    0 < localizabilityProb lam dv x Finset.card (· = ·) := by
  have hm_pos : 0 < meanVisibleCount lam dv := meanVisibleCount_pos hlam hdv
  rw [localizabilityProb_count_eq lam hdv.le hx]
  have hbes := besselI_zero_lt_exp_div_sqrt_one_add_two_mul (x := 2 * meanVisibleCount lam dv)
    (by positivity)
  have hsqrt : 1 < √(1 + 2 * (2 * meanVisibleCount lam dv)) := by
    rw [Real.lt_sqrt zero_le_one]
    linarith
  have hexp0 : 0 < Real.exp (-2 * meanVisibleCount lam dv) := Real.exp_pos _
  have h1 := mul_lt_mul_of_pos_left hbes hexp0
  have hprod : Real.exp (-2 * meanVisibleCount lam dv) *
      (Real.exp (2 * meanVisibleCount lam dv) / √(1 + 2 * (2 * meanVisibleCount lam dv))) =
      1 / √(1 + 2 * (2 * meanVisibleCount lam dv)) := by
    rw [← mul_div_assoc, ← Real.exp_add,
      show -2 * meanVisibleCount lam dv + 2 * meanVisibleCount lam dv = 0 by ring, Real.exp_zero]
  have hlt1 : 1 / √(1 + 2 * (2 * meanVisibleCount lam dv)) < 1 :=
    (div_lt_one (by linarith)).mpr hsqrt
  linarith

/-- Joint intended-domain non-vacuity for Section II–III (`Model.lean`): positive intensity,
separated visibility disks, strict `(0, 1 - exp (-2 * m))` count localizability, and an explicit
3-landmark configuration with distinct non-singleton visible patterns (`card = 2` vs `card = 1`). -/
theorem nonvacuity_model_and_count :
    let lam : ℝ≥0 := 1
    let dv : ℝ := 1
    let x : PlanarPoint := !₂[(2 : ℝ), 0]
    let p₁ : PlanarPoint := !₂[(1 / 4 : ℝ), 0]
    let p₂ : PlanarPoint := !₂[(0 : ℝ), 1 / 2]
    let p₃ : PlanarPoint := !₂[(2 : ℝ), 1 / 4]
    let ω₀ : PointConfig PlanarPoint := PointConfig.ofFinset {p₁, p₂, p₃}
    0 < lam ∧ 0 < dv ∧ 2 * dv ≤ ‖x‖ ∧ 0 < meanVisibleCount lam dv ∧
      0 < localizabilityProb lam dv x Finset.card (· = ·) ∧
      localizabilityProb lam dv x Finset.card (· = ·) <
        1 - Real.exp (-2 * meanVisibleCount lam dv) ∧
      visibleCount dv 0 ω₀ = 2 ∧ visibleCount dv x ω₀ = 1 := by
  intro lam dv x p₁ p₂ p₃ ω₀
  have hx : 2 * dv ≤ ‖x‖ := by
    rw [norm_east_nv (by norm_num)]
    norm_num
  have hm_pos : 0 < meanVisibleCount lam dv := meanVisibleCount_pos one_pos one_pos
  have hcount : localizabilityProb lam dv x Finset.card (· = ·) =
      1 - Real.exp (-2 * meanVisibleCount lam dv) * Real.besselI 0 (2 * meanVisibleCount lam dv) :=
    localizabilityProb_count_eq lam one_pos.le hx
  have hloc_pos : 0 < localizabilityProb lam dv x Finset.card (· = ·) :=
    localizabilityProb_count_pos_nv one_pos one_pos hx
  have hloc_lt : localizabilityProb lam dv x Finset.card (· = ·) <
      1 - Real.exp (-2 * meanVisibleCount lam dv) := by
    rw [hcount]
    have hbes1 : 1 < Real.besselI 0 (2 * meanVisibleCount lam dv) :=
      besselI_zero_gt_one (by positivity)
    nlinarith [Real.exp_pos (-2 * meanVisibleCount lam dv)]
  have hp1_0 : p₁ ∈ ball (0 : PlanarPoint) dv := by
    rw [mem_ball, dist_zero_right, norm_east_nv (by norm_num)]
    norm_num
  have hp2_0 : p₂ ∈ ball (0 : PlanarPoint) dv := by
    rw [mem_ball, dist_zero_right, norm_north_nv (by norm_num)]
    norm_num
  have hp3_0 : p₃ ∉ ball (0 : PlanarPoint) dv := by
    rw [mem_ball, dist_zero_right, not_lt]
    have hsq : ‖p₃‖ ^ 2 = 2 ^ 2 + (1 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simp [p₃, Fin.sum_univ_two]
    nlinarith [norm_nonneg p₃]
  have hp1_x : p₁ ∉ ball x dv := by
    rw [mem_ball, dist_eq_norm, not_lt]
    have hs : p₁ - x = !₂[-(7 / 4 : ℝ), 0] := by
      ext i
      fin_cases i
      · simp [p₁, x]
        norm_num
      · simp [p₁, x]
    have hsq : ‖p₁ - x‖ ^ 2 = (7 / 4 : ℝ) ^ 2 := by
      rw [hs, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (p₁ - x)]
  have hp2_x : p₂ ∉ ball x dv := by
    rw [mem_ball, dist_eq_norm, not_lt]
    have hs : p₂ - x = !₂[-(2 : ℝ), 1 / 2] := by
      ext i
      fin_cases i
      · simp [p₂, x]
      · simp [p₂, x]
    have hsq : ‖p₂ - x‖ ^ 2 = (-2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 := by
      rw [hs, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (p₂ - x)]
  have hp3_x : p₃ ∈ ball x dv := by
    rw [mem_ball, dist_eq_norm]
    have hs : p₃ - x = !₂[(0 : ℝ), 1 / 4] := by
      ext i
      fin_cases i
      · simp [p₃, x]
      · simp [p₃, x]
    rw [hs, norm_north_nv (by norm_num)]
    norm_num
  have hwin0 : ω₀.windowFinset (isBounded_ball (x := (0 : PlanarPoint)) (r := dv)) = {p₁, p₂} := by
    ext q
    simp only [PointConfig.mem_windowFinset, ω₀, PointConfig.pts_ofFinset, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hq⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hq hp3_0
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hp1_0⟩
      · exact ⟨Or.inr (Or.inl rfl), hp2_0⟩
  have hwinx : ω₀.windowFinset (isBounded_ball (x := x) (r := dv)) = {p₃} := by
    ext q
    simp only [PointConfig.mem_windowFinset, ω₀, PointConfig.pts_ofFinset, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hq⟩
      · exact absurd hq hp1_x
      · exact absurd hq hp2_x
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl), hp3_x⟩
  have hv0 : visibleCount dv 0 ω₀ = 2 := by
    rw [visibleCount_def, landmarkPattern_def,
      Finset.card_image_of_injective _ (sub_left_injective (b := (0 : PlanarPoint))), hwin0,
      Finset.card_pair (pt_ne_of_first (by norm_num))]
  have hvx : visibleCount dv x ω₀ = 1 := by
    rw [visibleCount_def, landmarkPattern_def,
      Finset.card_image_of_injective _ (sub_left_injective (b := x)), hwinx, Finset.card_singleton]
  exact ⟨one_pos, one_pos, hx, hm_pos, hloc_pos, hloc_lt, hv0, hvx⟩

/-- Joint intended-domain non-vacuity for Section IV (`RadialLaw`, `RangeVectors`): positive
parameters `(lam = 1/4, dv = 1, ε = 1/4, x = !₂[2, 0])` strictly inside `(0, 1 - exp (-2m))`
plus concrete 2-point patterns in `ball 0 1` witnessing both `rangeVectorOverlap (1 / 4)`
(`rangeVector s₂ ∈ noisyRangeSet ε (rangeVector s₁)`) and non-overlap
`¬ rangeVectorOverlap (1 / 4)` for separated ranges `s₃`. -/
theorem nonvacuity_rangeVector :
    let lam : ℝ≥0 := 1 / 4
    let dv : ℝ := 1
    let ε : ℝ := 1 / 4
    let x : PlanarPoint := !₂[(2 : ℝ), 0]
    let s₁ : Finset PlanarPoint := {!₂[(0 : ℝ), 1 / 2], !₂[(1 / 4 : ℝ), 0]}
    let s₂ : Finset PlanarPoint := {!₂[(0 : ℝ), 3 / 5], !₂[(3 / 10 : ℝ), 0]}
    let s₃ : Finset PlanarPoint := {!₂[(0 : ℝ), 9 / 10], !₂[(3 / 10 : ℝ), 0]}
    0 < lam ∧ 0 < dv ∧ 0 < ε ∧ ε < dv / 2 ∧ 2 * dv ≤ ‖x‖ ∧
      0 < rangeOverlapFrac dv ε ∧ rangeOverlapFrac dv ε < 1 ∧
      0 < localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) ∧
      localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) <
        1 - Real.exp (-2 * meanVisibleCount lam dv) ∧
      s₁.card = 2 ∧ s₂.card = 2 ∧ s₃.card = 2 ∧
      (∀ p ∈ s₁, p ∈ ball (0 : PlanarPoint) dv) ∧
      (∀ p ∈ s₂, p ∈ ball (0 : PlanarPoint) dv) ∧
      (∀ p ∈ s₃, p ∈ ball (0 : PlanarPoint) dv) ∧
      rangeVector s₂ ∈ noisyRangeSet ε (rangeVector s₁) ∧
      rangeVectorOverlap ε (rangeVector s₁) (rangeVector s₂) ∧
      ¬ rangeVectorOverlap ε (rangeVector s₁) (rangeVector s₃) := by
  intro lam dv ε x s₁ s₂ s₃
  have hx : 2 * dv ≤ ‖x‖ := by
    rw [norm_east_nv (by norm_num)]
    norm_num
  have hα_chain := tableOne_alpha_strict_chain (dv := dv) (ε := ε) (by norm_num) (by norm_num)
  have hα_pos : 0 < rangeOverlapFrac dv ε := by
    rw [rangeOverlapFrac_of_lt one_pos (by norm_num) (by norm_num)]
    norm_num
  have hα_lt : rangeOverlapFrac dv ε < 1 := hα_chain.2.2
  have hthe1 := localizabilityProb_rangeVector_eq lam one_pos (by norm_num : 0 ≤ ε) hx
  have hm_pos : 0 < meanVisibleCount lam dv := meanVisibleCount_pos (by norm_num) one_pos
  have hloc_pos : 0 < localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) := by
    have hcount := localizabilityProb_count_le_rangeSet lam dv ε x
    have hrv := localizabilityProb_rangeSet_le_rangeVector lam dv ε x
    have h0 := localizabilityProb_count_pos_nv (by norm_num : 0 < lam) one_pos hx
    linarith
  have hloc_lt : localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) <
      1 - Real.exp (-2 * meanVisibleCount lam dv) := by
    rw [hthe1]
    have hbes1 : 1 < Real.besselI 0 (2 * meanVisibleCount lam dv * √(rangeOverlapFrac dv ε)) :=
      besselI_zero_gt_one (by positivity)
    nlinarith [Real.exp_pos (-2 * meanVisibleCount lam dv)]
  have hs1_card : s₁.card = 2 := Finset.card_pair (pt_ne_of_first (by norm_num))
  have hs2_card : s₂.card = 2 := Finset.card_pair (pt_ne_of_first (by norm_num))
  have hs3_card : s₃.card = 2 := Finset.card_pair (pt_ne_of_first (by norm_num))
  have hs1_ball : ∀ p ∈ s₁, p ∈ ball (0 : PlanarPoint) dv := by
    intro p hp
    simp only [s₁, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [mem_ball, dist_zero_right, norm_north_nv (by norm_num)]
      norm_num
    · rw [mem_ball, dist_zero_right, norm_east_nv (by norm_num)]
      norm_num
  have hs2_ball : ∀ p ∈ s₂, p ∈ ball (0 : PlanarPoint) dv := by
    intro p hp
    simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [mem_ball, dist_zero_right, norm_north_nv (by norm_num)]
      norm_num
    · rw [mem_ball, dist_zero_right, norm_east_nv (by norm_num)]
      norm_num
  have hs3_ball : ∀ p ∈ s₃, p ∈ ball (0 : PlanarPoint) dv := by
    intro p hp
    simp only [s₃, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [mem_ball, dist_zero_right, norm_north_nv (by norm_num)]
      norm_num
    · rw [mem_ball, dist_zero_right, norm_east_nv (by norm_num)]
      norm_num
  have h_sort1 : clockSortedPoints s₁ = [!₂[(0 : ℝ), 1 / 2], !₂[(1 / 4 : ℝ), 0]] :=
    clockSortedPoints_north_east (by norm_num) (by norm_num)
  have h_sort2 : clockSortedPoints s₂ = [!₂[(0 : ℝ), 3 / 5], !₂[(3 / 10 : ℝ), 0]] :=
    clockSortedPoints_north_east (by norm_num) (by norm_num)
  have h_sort3 : clockSortedPoints s₃ = [!₂[(0 : ℝ), 9 / 10], !₂[(3 / 10 : ℝ), 0]] :=
    clockSortedPoints_north_east (by norm_num) (by norm_num)
  have hrv1 : rangeVector s₁ = [1 / 2, 1 / 4] := by
    rw [rangeVector_def, clockSortedNorms_def, h_sort1]
    simp only [List.map_cons, List.map_nil]
    rw [norm_north_nv (by norm_num), norm_east_nv (by norm_num)]
  have hrv2 : rangeVector s₂ = [3 / 5, 3 / 10] := by
    rw [rangeVector_def, clockSortedNorms_def, h_sort2]
    simp only [List.map_cons, List.map_nil]
    rw [norm_north_nv (by norm_num), norm_east_nv (by norm_num)]
  have hrv3 : rangeVector s₃ = [9 / 10, 3 / 10] := by
    rw [rangeVector_def, clockSortedNorms_def, h_sort3]
    simp only [List.map_cons, List.map_nil]
    rw [norm_north_nv (by norm_num), norm_east_nv (by norm_num)]
  have hover : rangeVectorOverlap ε (rangeVector s₁) (rangeVector s₂) := by
    rw [rangeVectorOverlap_def, hrv1, hrv2]
    refine ⟨rfl, ?_⟩
    rw [paddedChebyshevDist_le_iff]
    refine ⟨by norm_num, fun i hi ↦ ?_⟩
    simp only [List.length_cons, List.length_nil, max_self] at hi
    interval_cases i
    · simp [padRange_def]
      norm_num
    · simp [padRange_def]
      norm_num
  have hnoisy : rangeVector s₂ ∈ noisyRangeSet ε (rangeVector s₁) := by
    rw [mem_noisyRangeSet_iff_exists_add (by norm_num : 0 ≤ ε), hrv1, hrv2]
    refine ⟨[1 / 10, 1 / 20], rfl, ?_, by norm_num⟩
    rintro ⟨idx, hidx⟩
    simp only [List.length_cons, List.length_nil] at hidx
    interval_cases idx
    · simp only [List.getElem_cons_zero]
      norm_num [ε]
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      norm_num [ε]
  have hnover : ¬ rangeVectorOverlap ε (rangeVector s₁) (rangeVector s₃) := by
    rw [rangeVectorOverlap_def, hrv1, hrv3, paddedChebyshevDist_le_iff]
    rintro ⟨_, _, hcoord⟩
    have h0 := hcoord 0 (by simp)
    simp only [padRange_def] at h0
    norm_num [ε] at h0
  exact ⟨by norm_num, one_pos, by norm_num, by norm_num, hx, hα_pos, hα_lt, hloc_pos, hloc_lt,
    hs1_card, hs2_card, hs3_card, hs1_ball, hs2_ball, hs3_ball, hnoisy, hover, hnover⟩

/-- Joint intended-domain non-vacuity for Section V (`RelativeLocations`): interior 2-point pattern
`s` satisfying `prob_relLocOverlap_ge_of_interior`, strict bounds `0 < lb < localizabilityProb < 1`
for repaired Theorem 2, and strictly positive `diskBallOverlapFrac 1 (1 / 4) < (1 / 4) ^ 2`. -/
theorem nonvacuity_relativeLocations :
    let lam : ℝ≥0 := 1 / 4
    let dv : ℝ := 1
    let ε : ℝ := 1 / 4
    let x : PlanarPoint := !₂[(2 : ℝ), 0]
    let s : Finset PlanarPoint := {!₂[(0 : ℝ), 1 / 2], !₂[(1 / 4 : ℝ), 0]}
    0 < lam ∧ 0 < dv ∧ 0 < ε ∧ 2 * dv ≤ ‖x‖ ∧ s.card = 2 ∧
      (∀ p ∈ s, ‖p‖ + ε ≤ dv) ∧
      0 < (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
        (s.card.factorial : ℝ)) * (ε ^ 2 / dv ^ 2) ^ s.card ∧
      (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
        (s.card.factorial : ℝ)) * (ε ^ 2 / dv ^ 2) ^ s.card ≤
        (landmarkPPP lam).real {ω | relLocOverlap ε (landmarkPattern dv 0 ω) s} ∧
      0 < diskBallOverlapFrac dv ε ∧ diskBallOverlapFrac dv ε < (ε / dv) ^ 2 ∧
      0 < 1 - Real.exp (meanVisibleCount lam dv ^ 2 * ε ^ 2 / dv ^ 2 -
        2 * meanVisibleCount lam dv) ∧
      1 - Real.exp (meanVisibleCount lam dv ^ 2 * ε ^ 2 / dv ^ 2 -
        2 * meanVisibleCount lam dv) ≤ localizabilityProb lam dv x id (relLocOverlap ε) ∧
      localizabilityProb lam dv x id (relLocOverlap ε) ≤
        1 - Real.exp (-2 * meanVisibleCount lam dv) *
          Real.besselI 0 (2 * meanVisibleCount lam dv * Real.sqrt (diskBallOverlapFrac dv ε)) ∧
      1 - Real.exp (-2 * meanVisibleCount lam dv) *
          Real.besselI 0 (2 * meanVisibleCount lam dv * Real.sqrt (diskBallOverlapFrac dv ε)) <
        1 := by
  intro lam dv ε x s
  have hx : 2 * dv ≤ ‖x‖ := by
    rw [norm_east_nv (by norm_num)]
    norm_num
  have hm_pos : 0 < meanVisibleCount lam dv := meanVisibleCount_pos (by norm_num) one_pos
  have hm_lt : meanVisibleCount lam dv < 1 := by
    rw [meanVisibleCount_def]
    norm_num
    linarith [Real.pi_lt_four]
  have hs_card : s.card = 2 := Finset.card_pair (pt_ne_of_first (by norm_num))
  have hs_int : ∀ p ∈ s, ‖p‖ + ε ≤ dv := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [norm_north_nv (by norm_num)]
      norm_num
    · rw [norm_east_nv (by norm_num)]
      norm_num
  have hlem7_pos : 0 < (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
      (s.card.factorial : ℝ)) * (ε ^ 2 / dv ^ 2) ^ s.card := by positivity
  have hlem7_ge := prob_relLocOverlap_ge_of_interior lam one_pos (by norm_num : (0 : ℝ) ≤ ε) hs_int
  have hdof_pos : 0 < diskBallOverlapFrac dv ε := by
    have := isProbabilityMeasure_uniformDisk one_pos.le
    let dodFn : PlanarPoint → ℝ := fun z ↦
      volume.real (closedBall z ε ∩ ball (0 : PlanarPoint) dv) / (π * dv ^ 2)
    let S : Set (PlanarPoint × PlanarPoint) :=
      (fun p : PlanarPoint × PlanarPoint ↦ (p.2 - p.1, p.2)) ⁻¹'
        (closedBall 0 ε ×ˢ ball (0 : PlanarPoint) dv)
    have heq : (fun z : PlanarPoint ↦
          (volume : Measure PlanarPoint) (closedBall z ε ∩ ball (0 : PlanarPoint) dv)) =
        fun z ↦ ∫⁻ y, S.indicator 1 (z, y) ∂(volume : Measure PlanarPoint) := funext fun z ↦ by
      rw [← lintegral_indicator_one (measurableSet_closedBall.inter measurableSet_ball)]
      refine lintegral_congr fun y ↦ ?_
      have hmem : (z, y) ∈ S ↔ y ∈ closedBall z ε ∩ ball (0 : PlanarPoint) dv := by
        simp [S, mem_closedBall, mem_ball, dist_eq_norm]
      by_cases hy : y ∈ closedBall z ε ∩ ball (0 : PlanarPoint) dv
      · simp [hmem, hy]
      · simp [hmem, hy]
    have hm_dod : Measurable dodFn :=
      ((heq ▸ Measurable.lintegral_prod_right' (measurable_one.indicator
        ((measurableSet_closedBall.prod measurableSet_ball).preimage
          (by fun_prop)))).ennreal_toReal.div_const _)
    have hint_dod : Integrable dodFn (uniformDisk dv) := by
      refine Integrable.of_bound hm_dod.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (div_nonneg measureReal_nonneg (by positivity)),
        div_le_one (by positivity), ← volume_real_planarBall 0 one_pos.le]
      exact measureReal_mono inter_subset_right measure_ball_lt_top.ne
    let g : PlanarPoint → ℝ := (ball (0 : PlanarPoint) (1 / 2)).indicator fun _ ↦ (1 / 16 : ℝ)
    have hint_g : Integrable g (uniformDisk dv) :=
      (integrable_const (1 / 16 : ℝ)).indicator measurableSet_ball
    have hpt : ∀ z, g z ≤ dodFn z := fun z ↦ by
      dsimp only [g]
      by_cases hz : z ∈ ball (0 : PlanarPoint) (1 / 2)
      · rw [indicator_of_mem hz]
        have hsub : ball z (1 / 4 : ℝ) ⊆ closedBall z ε ∩ ball (0 : PlanarPoint) dv :=
          fun y hy ↦ ⟨ball_subset_closedBall hy, mem_ball.mpr (by
            linarith [dist_triangle y z 0, mem_ball.mp hy, mem_ball.mp hz])⟩
        have hvol : π * (1 / 4 : ℝ) ^ 2 ≤
            volume.real (closedBall z ε ∩ ball (0 : PlanarPoint) dv) := by
          rw [← volume_real_planarBall z (by norm_num)]
          exact measureReal_mono hsub ((measure_mono inter_subset_right).trans_lt
            measure_ball_lt_top).ne
        have hdiv : (1 / 16 : ℝ) ≤ dodFn z := by
          dsimp only [dodFn]
          have h1 : π * (1 / 4 : ℝ) ^ 2 / (π * dv ^ 2) = 1 / 16 := by
            dsimp [dv]
            field_simp [Real.pi_pos.ne']
            ring
          rw [← h1]
          exact div_le_div_of_nonneg_right hvol (by positivity)
        exact hdiv
      · rw [indicator_of_notMem hz]
        exact div_nonneg measureReal_nonneg (by positivity)
    have hmono : ∫ z, g z ∂uniformDisk dv ≤ diskBallOverlapFrac dv ε := by
      rw [diskBallOverlapFrac_def]
      exact integral_mono hint_g hint_dod hpt
    have hg_val : ∫ z, g z ∂uniformDisk dv = 1 / 64 := by
      have hreal : (uniformDisk dv).real (ball (0 : PlanarPoint) (1 / 2)) = 1 / 4 := by
        rw [measureReal_def, uniformDisk_def, uniformBallMeasure_apply one_pos.ne' (ball 0 (1 / 2)),
          ENNReal.toReal_div, inter_comm,
          inter_eq_left.mpr (Metric.ball_subset_ball (by norm_num)), ← measureReal_def,
          ← measureReal_def, volume_real_planarBall 0 (by norm_num),
          volume_real_planarBall 0 one_pos.le]
        field_simp [Real.pi_pos.ne']
        ring
      rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, hreal]
      norm_num
    linarith
  have hdof_lt : diskBallOverlapFrac dv ε < (ε / dv) ^ 2 :=
    diskBallOverlapFrac_lt_sq_div one_pos (by norm_num)
  have hlb_pos : 0 < 1 - Real.exp (meanVisibleCount lam dv ^ 2 * ε ^ 2 / dv ^ 2 -
      2 * meanVisibleCount lam dv) := by
    have hexp_arg : meanVisibleCount lam dv ^ 2 * ε ^ 2 / dv ^ 2 -
        2 * meanVisibleCount lam dv < 0 := by
      dsimp [dv, ε]
      nlinarith
    linarith [Real.exp_lt_one_iff.mpr hexp_arg]
  have hthe2_ge := localizabilityProb_relLoc_ge lam one_pos (by norm_num : (0 : ℝ) ≤ ε) hx
  have hthe2_le := localizabilityProb_relLoc_le_repaired lam one_pos (by norm_num : (0 : ℝ) ≤ ε) hx
  have hub_lt : 1 - Real.exp (-2 * meanVisibleCount lam dv) *
      Real.besselI 0 (2 * meanVisibleCount lam dv * Real.sqrt (diskBallOverlapFrac dv ε)) < 1 := by
    have hmul : 0 < Real.exp (-2 * meanVisibleCount lam dv) *
        Real.besselI 0 (2 * meanVisibleCount lam dv * Real.sqrt (diskBallOverlapFrac dv ε)) :=
      mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)
    linarith
  exact ⟨by norm_num, one_pos, by norm_num, hx, hs_card, hs_int, hlem7_pos, hlem7_ge, hdof_pos,
    hdof_lt, hlb_pos, hthe2_ge, hthe2_le, hub_lt⟩

/-- Joint intended-domain non-vacuity for Section VI (`RangeSets`): interior 2-point pattern `s`
satisfying literal Lemma 10 (`prob_rangeSetOverlap_ge_literal_of_interior`) and strict `(0, 1)`
bounds for repaired Theorem 3 (`localizabilityProb_rangeSet_{ge,le}_repaired`). -/
theorem nonvacuity_rangeSets :
    let lam : ℝ≥0 := 1 / 4
    let dv : ℝ := 1
    let ε : ℝ := 1 / 4
    let x : PlanarPoint := !₂[(2 : ℝ), 0]
    let s : Finset PlanarPoint := {!₂[(0 : ℝ), 1 / 2], !₂[(1 / 4 : ℝ), 0]}
    0 < lam ∧ 0 < dv ∧ 0 < ε ∧ ε ≤ dv ∧ 2 * dv ≤ ‖x‖ ∧ s.card = 2 ∧
      (∀ p ∈ s, ‖p‖ + ε ≤ dv) ∧
      0 < (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
        (s.card.factorial : ℝ)) *
        (∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε) / (π * dv ^ 2))) ∧
      (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
        (s.card.factorial : ℝ)) *
        (∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε) / (π * dv ^ 2))) ≤
        (landmarkPPP lam).real {ω | rangeSetOverlap ε (landmarkPattern dv 0 ω) s} ∧
      0 < rangeOverlapFrac dv ε ∧ rangeOverlapFrac dv ε < 1 ∧
      0 < 1 - Real.exp (meanVisibleCount lam dv ^ 2 * rangeOverlapFrac dv ε -
        2 * meanVisibleCount lam dv) ∧
      1 - Real.exp (meanVisibleCount lam dv ^ 2 * rangeOverlapFrac dv ε -
        2 * meanVisibleCount lam dv) ≤ localizabilityProb lam dv x id (rangeSetOverlap ε) ∧
      localizabilityProb lam dv x id (rangeSetOverlap ε) ≤
        1 - Real.exp (-2 * meanVisibleCount lam dv) *
          Real.besselI 0 (2 * meanVisibleCount lam dv * Real.sqrt (rangeOverlapFrac dv ε)) ∧
      1 - Real.exp (-2 * meanVisibleCount lam dv) *
          Real.besselI 0 (2 * meanVisibleCount lam dv * Real.sqrt (rangeOverlapFrac dv ε)) <
        1 := by
  intro lam dv ε x s
  have hx : 2 * dv ≤ ‖x‖ := by
    rw [norm_east_nv (by norm_num)]
    norm_num
  have hm_pos : 0 < meanVisibleCount lam dv := meanVisibleCount_pos (by norm_num) one_pos
  have hm_lt : meanVisibleCount lam dv < 1 := by
    rw [meanVisibleCount_def]
    norm_num
    linarith [Real.pi_lt_four]
  have hs_card : s.card = 2 := Finset.card_pair (pt_ne_of_first (by norm_num))
  have hs_int : ∀ p ∈ s, ‖p‖ + ε ≤ dv := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [norm_north_nv (by norm_num)]
      norm_num
    · rw [norm_east_nv (by norm_num)]
      norm_num
  have hprod_pos : 0 < ∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε) / (π * dv ^ 2)) := by
    have hne : (!₂[(0 : ℝ), 1 / 2] : PlanarPoint) ∉ ({(!₂[(1 / 4 : ℝ), 0] : PlanarPoint)} :
        Finset PlanarPoint) := by
      simp
    rw [show s = insert (!₂[(0 : ℝ), 1 / 2]) {(!₂[(1 / 4 : ℝ), 0])} from rfl,
      Finset.prod_insert hne, Finset.prod_singleton]
    have hv1 : 0 < volume.real (planarAnnulus ‖(!₂[(0 : ℝ), 1 / 2] : PlanarPoint)‖ ε) := by
      rw [volume_real_planarAnnulus (norm_nonneg _) (by norm_num), norm_north_nv (by norm_num),
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2 - 1 / 4)]
      dsimp [ε]
      nlinarith [Real.pi_pos]
    have hv2 : 0 < volume.real (planarAnnulus ‖(!₂[(1 / 4 : ℝ), 0] : PlanarPoint)‖ ε) := by
      rw [volume_real_planarAnnulus (norm_nonneg _) (by norm_num), norm_east_nv (by norm_num),
        max_eq_right (by norm_num : (1 / 4 : ℝ) - 1 / 4 ≤ 0)]
      dsimp [ε]
      nlinarith [Real.pi_pos]
    exact mul_pos (div_pos hv1 (by positivity)) (div_pos hv2 (by positivity))
  have hlem10_pos : 0 < (Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ s.card /
      (s.card.factorial : ℝ)) *
      (∏ p ∈ s, (volume.real (planarAnnulus ‖p‖ ε) / (π * dv ^ 2))) :=
    mul_pos (by positivity) hprod_pos
  have hlem10_ge := prob_rangeSetOverlap_ge_literal_of_interior lam one_pos
    (by norm_num : (0 : ℝ) ≤ ε) hs_int
  have hα_chain := tableOne_alpha_strict_chain (dv := dv) (ε := ε) (by norm_num) (by norm_num)
  have hα_pos : 0 < rangeOverlapFrac dv ε := by
    rw [rangeOverlapFrac_of_lt one_pos (by norm_num) (by norm_num)]
    norm_num
  have hα_lt : rangeOverlapFrac dv ε < 1 := hα_chain.2.2
  have hlb_pos : 0 < 1 - Real.exp (meanVisibleCount lam dv ^ 2 * rangeOverlapFrac dv ε -
      2 * meanVisibleCount lam dv) := by
    have hexp_arg : meanVisibleCount lam dv ^ 2 * rangeOverlapFrac dv ε -
        2 * meanVisibleCount lam dv < 0 := by nlinarith
    linarith [Real.exp_lt_one_iff.mpr hexp_arg]
  have hthe3_ge :=
    localizabilityProb_rangeSet_ge_repaired lam one_pos (by norm_num : (0 : ℝ) ≤ ε) hx
  have hthe3_le :=
    localizabilityProb_rangeSet_le_repaired lam one_pos (by norm_num : (0 : ℝ) ≤ ε) hx
  have hub_lt : 1 - Real.exp (-2 * meanVisibleCount lam dv) *
      Real.besselI 0 (2 * meanVisibleCount lam dv * Real.sqrt (rangeOverlapFrac dv ε)) < 1 := by
    have hmul : 0 < Real.exp (-2 * meanVisibleCount lam dv) *
        Real.besselI 0 (2 * meanVisibleCount lam dv * Real.sqrt (rangeOverlapFrac dv ε)) :=
      mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos _)
    linarith
  exact ⟨by norm_num, one_pos, by norm_num, by norm_num, hx, hs_card, hs_int, hlem10_pos,
    hlem10_ge, hα_pos, hα_lt, hlb_pos, hthe3_ge, hthe3_le, hub_lt⟩

/-- Concrete witness for noisy set constructions (`noisyRangeSet`, `noisyRelLocSet`,
`noisyRangePermSet`, `permPointsSet`, `permRangeSet`, `orderedRangeOverlap`) and strict modality
separation: for `s₁ = {!₂[0, 1/2], !₂[1/4, 0]}`, `s₂ = {!₂[0, 9/16], !₂[5/16, 0]}`, and
`s_swap = {!₂[0, 1/4], !₂[1/2, 0]}` at tolerance `ε = 1 / 8`, `s₁` and `s₂` overlap in all
modalities, whereas `s₁` and `s_swap` satisfy `rangeSetOverlap ε s₁ s_swap` (identical range set
`{1/2, 1/4}`) while failing both `orderedRangeOverlap` / `rangeVectorOverlap` and
`relLocOverlap`. -/
theorem nonvacuity_modality_separation_and_noisy_sets :
    let ε : ℝ := 1 / 8
    let s₁ : Finset PlanarPoint := {!₂[(0 : ℝ), 1 / 2], !₂[(1 / 4 : ℝ), 0]}
    let s₂ : Finset PlanarPoint := {!₂[(0 : ℝ), 9 / 16], !₂[(5 / 16 : ℝ), 0]}
    let s_swap : Finset PlanarPoint := {!₂[(0 : ℝ), 1 / 4], !₂[(1 / 2 : ℝ), 0]}
    (permPointsSet s₁).ncard = 2 ∧
      (permRangeSet s₁).ncard = 2 ∧
      orderedRangeOverlap ε (clockSortedNorms s₁) (clockSortedNorms s₂) ∧
      clockSortedPoints s₂ ∈ noisyRelLocSet ε s₁ ∧
      relLocOverlap ε s₁ s₂ ∧
      clockSortedNorms s_swap ∈ permRangeSet s₁ ∧
      clockSortedNorms s_swap ∈ noisyRangePermSet ε s₁ ∧
      rangeSetOverlap ε s₁ s_swap ∧
      ¬ orderedRangeOverlap ε (clockSortedNorms s₁) (clockSortedNorms s_swap) ∧
      ¬ rangeVectorOverlap ε (rangeVector s₁) (rangeVector s_swap) ∧
      ¬ relLocOverlap ε s₁ s_swap := by
  intro ε s₁ s₂ s_swap
  have hs1_card : s₁.card = 2 := Finset.card_pair (pt_ne_of_first (by norm_num))
  have hs2_card : s₂.card = 2 := Finset.card_pair (pt_ne_of_first (by norm_num))
  have hss_card : s_swap.card = 2 := Finset.card_pair (pt_ne_of_first (by norm_num))
  have h_sort1 : clockSortedPoints s₁ = [!₂[(0 : ℝ), 1 / 2], !₂[(1 / 4 : ℝ), 0]] :=
    clockSortedPoints_north_east (by norm_num) (by norm_num)
  have h_sort2 : clockSortedPoints s₂ = [!₂[(0 : ℝ), 9 / 16], !₂[(5 / 16 : ℝ), 0]] :=
    clockSortedPoints_north_east (by norm_num) (by norm_num)
  have h_sorts : clockSortedPoints s_swap = [!₂[(0 : ℝ), 1 / 4], !₂[(1 / 2 : ℝ), 0]] :=
    clockSortedPoints_north_east (by norm_num) (by norm_num)
  have h_norm1 : clockSortedNorms s₁ = [1 / 2, 1 / 4] := by
    rw [clockSortedNorms_def, h_sort1]
    simp only [List.map_cons, List.map_nil]
    rw [norm_north_nv (by norm_num), norm_east_nv (by norm_num)]
  have h_norm2 : clockSortedNorms s₂ = [9 / 16, 5 / 16] := by
    rw [clockSortedNorms_def, h_sort2]
    simp only [List.map_cons, List.map_nil]
    rw [norm_north_nv (by norm_num), norm_east_nv (by norm_num)]
  have h_norms : clockSortedNorms s_swap = [1 / 4, 1 / 2] := by
    rw [clockSortedNorms_def, h_sorts]
    simp only [List.map_cons, List.map_nil]
    rw [norm_north_nv (by norm_num), norm_east_nv (by norm_num)]
  have hncard_pts : (permPointsSet s₁).ncard = 2 := by
    rw [ncard_permPointsSet, hs1_card]
    rfl
  have hinj_norm1 : Set.InjOn (fun p : PlanarPoint ↦ ‖p‖) (s₁ : Set PlanarPoint) := by
    intro p hp q hq hpq
    dsimp only at hpq
    simp only [s₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl
    · rcases hq with rfl | rfl
      · rfl
      · rw [norm_north_nv (by norm_num), norm_east_nv (by norm_num)] at hpq
        norm_num at hpq
    · rcases hq with rfl | rfl
      · rw [norm_east_nv (by norm_num), norm_north_nv (by norm_num)] at hpq
        norm_num at hpq
      · rfl
  have hncard_rng : (permRangeSet s₁).ncard = 2 := by
    rw [ncard_permRangeSet_of_injOn hinj_norm1, hs1_card]
    rfl
  have hrv_12 : rangeVectorOverlap ε (rangeVector s₁) (rangeVector s₂) := by
    rw [rangeVectorOverlap_def, rangeVector_def, rangeVector_def, h_norm1, h_norm2]
    refine ⟨rfl, ?_⟩
    rw [paddedChebyshevDist_le_iff]
    refine ⟨by norm_num, fun i hi ↦ ?_⟩
    simp only [List.length_cons, List.length_nil, max_self] at hi
    interval_cases i
    · simp [padRange_def]
      norm_num
    · simp [padRange_def]
      norm_num
  have hord_12 : orderedRangeOverlap ε (clockSortedNorms s₁) (clockSortedNorms s₂) :=
    (rangeVectorOverlap_iff_orderedRangeOverlap ε s₁ s₂).mp hrv_12
  have hrel_12 : relLocOverlap ε s₁ s₂ := by
    rw [relLocOverlap_def, hs1_card, hs2_card]
    refine ⟨rfl, ?_⟩
    have hlen : (clockSortedPoints s₁).length = (clockSortedPoints s₂).length := by
      simp [length_clockSortedPoints, hs1_card, hs2_card]
    rw [relLocMatchingDist_le_iff hlen]
    refine ⟨by norm_num, Equiv.refl _, ?_⟩
    rintro ⟨idx, hidx⟩
    have hi : idx < 2 := by simpa [h_sort1] using hidx
    interval_cases idx
    · have hsub : (!₂[(0 : ℝ), 1 / 2] : PlanarPoint) - !₂[(0 : ℝ), 9 / 16] =
          -!₂[(0 : ℝ), 1 / 16] := by
        ext j
        fin_cases j
        · simp
        · simp
          ring
      simp only [Equiv.refl_apply, h_sort1, h_sort2, List.getElem_cons_zero, hsub, norm_neg,
        norm_north_nv (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      norm_num [ε]
    · have hsub : (!₂[(1 / 4 : ℝ), 0] : PlanarPoint) - !₂[(5 / 16 : ℝ), 0] =
          -!₂[(1 / 16 : ℝ), 0] := by
        ext j
        fin_cases j
        · simp
          ring
        · simp
      simp only [Equiv.refl_apply, h_sort1, h_sort2, List.getElem_cons_succ,
        List.getElem_cons_zero, hsub, norm_neg, norm_east_nv (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      norm_num [ε]
  have hnoisy_rel : clockSortedPoints s₂ ∈ noisyRelLocSet ε s₁ := by
    rw [mem_noisyRelLocSet_iff_exists_add (by norm_num : 0 ≤ ε)]
    refine ⟨clockSortedPoints s₁, mem_permPointsSet.mpr List.Perm.rfl,
      [!₂[(0 : ℝ), 1 / 16], !₂[(1 / 16 : ℝ), 0]], ?_, ?_, ?_⟩
    · simp [h_sort1]
    · rintro ⟨idx, hidx⟩
      simp only [List.length_cons, List.length_nil] at hidx
      interval_cases idx
      · simp only [List.getElem_cons_zero, norm_north_nv (by norm_num : (0 : ℝ) ≤ 1 / 16)]
        norm_num [ε]
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero,
          norm_east_nv (by norm_num : (0 : ℝ) ≤ 1 / 16)]
        norm_num [ε]
    · simp only [h_sort1, h_sort2, List.zipWith_cons_cons, List.zipWith_nil_right]
      congr 1
      · ext j
        fin_cases j
        · simp
        · simp
          ring
      · congr 1
        ext j
        fin_cases j
        · simp
          ring
        · simp
  have hperm_swap : clockSortedNorms s_swap ∈ permRangeSet s₁ := by
    rw [mem_permRangeSet, h_norm1, h_norms]
    exact List.Perm.swap (1 / 2) (1 / 4) []
  have hnoisy_rng : clockSortedNorms s_swap ∈ noisyRangePermSet ε s₁ := by
    rw [mem_noisyRangePermSet_iff_exists_add (by norm_num : 0 ≤ ε)]
    refine ⟨clockSortedNorms s_swap, hperm_swap, [0, 0], ?_, ?_, ?_⟩
    · simp [h_norms]
    · rintro ⟨idx, hidx⟩
      simp only [List.length_cons, List.length_nil] at hidx
      interval_cases idx
      · simp only [List.getElem_cons_zero, abs_zero]
        positivity
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero, abs_zero]
        positivity
    · simp [h_norms]
  have hrset_swap : rangeSetOverlap ε s₁ s_swap := by
    rw [← nonempty_inter_noisyRangePermSet_iff ε s₁ s_swap]
    refine ⟨clockSortedNorms s_swap, hnoisy_rng, ?_⟩
    rw [mem_noisyRangePermSet_iff_exists_add (by norm_num : 0 ≤ ε)]
    refine ⟨clockSortedNorms s_swap, mem_permRangeSet.mpr List.Perm.rfl, [0, 0], ?_, ?_, ?_⟩
    · simp [h_norms]
    · rintro ⟨idx, hidx⟩
      simp only [List.length_cons, List.length_nil] at hidx
      interval_cases idx
      · simp only [List.getElem_cons_zero, abs_zero]
        positivity
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero, abs_zero]
        positivity
    · simp [h_norms]
  have hnot_rv : ¬ rangeVectorOverlap ε (rangeVector s₁) (rangeVector s_swap) := by
    rw [rangeVectorOverlap_def, rangeVector_def, rangeVector_def, h_norm1, h_norms,
      paddedChebyshevDist_le_iff]
    rintro ⟨_, _, hcoord⟩
    have h0 := hcoord 0 (by simp)
    simp only [padRange_def] at h0
    norm_num [ε] at h0
  have hnot_ord : ¬ orderedRangeOverlap ε (clockSortedNorms s₁) (clockSortedNorms s_swap) :=
    fun h ↦ hnot_rv ((rangeVectorOverlap_iff_orderedRangeOverlap ε s₁ s_swap).mpr h)
  have hnot_rel : ¬ relLocOverlap ε s₁ s_swap := by
    rw [relLocOverlap_def]
    rintro ⟨_, hdist⟩
    have hlen : (clockSortedPoints s₁).length = (clockSortedPoints s_swap).length := by
      simp [length_clockSortedPoints, hs1_card, hss_card]
    rcases (relLocMatchingDist_le_iff hlen).mp hdist with ⟨_, σ, hσ⟩
    have h0 := hσ ⟨0, by simp [h_sort1]⟩
    generalize hσ0 : σ ⟨0, by simp [h_sort1]⟩ = k at h0
    rcases k with ⟨idx, hidx⟩
    have hlt : idx < 2 := by simpa [h_sort1] using hidx
    interval_cases idx
    · have hsub : (!₂[(0 : ℝ), 1 / 2] : PlanarPoint) - !₂[(0 : ℝ), 1 / 4] =
          !₂[(0 : ℝ), 1 / 4] := by
        ext j
        fin_cases j
        · simp
        · simp
          ring
      simp only [h_sort1, h_sorts, List.getElem_cons_zero, hsub,
        norm_north_nv (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h0
      norm_num [ε] at h0
    · have hsq : ‖(!₂[(0 : ℝ), 1 / 2] : PlanarPoint) - !₂[(1 / 2 : ℝ), 0]‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp [Fin.sum_univ_two]
        norm_num
      simp only [h_sort1, h_sorts, List.getElem_cons_zero, List.getElem_cons_succ] at h0
      have hnn := norm_nonneg ((!₂[(0 : ℝ), 1 / 2] : PlanarPoint) - !₂[(1 / 2 : ℝ), 0])
      dsimp [ε] at h0
      nlinarith
  exact ⟨hncard_pts, hncard_rng, hord_12, hnoisy_rel, hrel_12, hperm_swap, hnoisy_rng,
    hrset_swap, hnot_ord, hnot_rv, hnot_rel⟩

/-- Joint intended-domain non-vacuity for Section VII (`Comparisons`): strict Table I `α`
ordering, cross-modality probability inequalities on positive probabilities, `n = 4` separated
planar candidates `![!₂[2, 0], !₂[0, 2], !₂[-2, 0]]`, and `n = 100` separated planar candidates
`fun i : Fin 99 ↦ ((i.1 + 1 : ℝ) * 2) • !₂[1, 0]` witnessing the pairwise `2 * dv`-separation
geometry of `map_uniqueness_example_n100`. -/
theorem nonvacuity_comparisons_and_candidates :
    let lam : ℝ≥0 := 1 / 4
    let dv : ℝ := 1
    let ε : ℝ := 1 / 4
    let x : PlanarPoint := !₂[(2 : ℝ), 0]
    let n : ℕ := 4
    let c : Fin (n - 1) → PlanarPoint := ![!₂[(2 : ℝ), 0], !₂[(0 : ℝ), 2], !₂[-(2 : ℝ), 0]]
    let c100 : Fin (100 - 1) → PlanarPoint := fun i ↦ !₂[2 * ((i.1 : ℝ) + 1), 0]
    0 < diskBallOverlapFrac dv ε ∧ diskBallOverlapFrac dv ε < (ε / dv) ^ 2 ∧
      (ε / dv) ^ 2 < rangeOverlapFrac dv ε ∧ rangeOverlapFrac dv ε < 1 ∧
      0 < localizabilityProb lam dv x Finset.card (· = ·) ∧
      localizabilityProb lam dv x Finset.card (· = ·) ≤
        localizabilityProb lam dv x id (rangeSetOverlap ε) ∧
      localizabilityProb lam dv x id (rangeSetOverlap ε) ≤
        localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) ∧
      localizabilityProb lam dv x id (rangeSetOverlap ε) ≤
        localizabilityProb lam dv x id (relLocOverlap ε) ∧
      (∀ i : Fin (n - 1), 2 * dv ≤ ‖c i‖) ∧
      (Pairwise fun i j : Fin (n - 1) ↦ 2 * dv ≤ ‖c i - c j‖) ∧
      (∀ i : Fin (100 - 1), 2 * dv ≤ ‖c100 i‖) ∧
      (Pairwise fun i j : Fin (100 - 1) ↦ 2 * dv ≤ ‖c100 i - c100 j‖) ∧
      0 < localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) ^ (n - 1) ∧
      localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) ^ (n - 1) ≤
        (landmarkPPP lam).real {ω | ∀ i : Fin (n - 1),
          ¬ rangeVectorOverlap ε (rangeVector (landmarkPattern dv 0 ω))
            (rangeVector (landmarkPattern dv (c i) ω))} ∧
      0 < localizabilityProb lam dv x id (relLocOverlap ε) ^ (n - 1) ∧
      localizabilityProb lam dv x id (relLocOverlap ε) ^ (n - 1) ≤
        (landmarkPPP lam).real {ω | ∀ i : Fin (n - 1),
          ¬ relLocOverlap ε (landmarkPattern dv 0 ω) (landmarkPattern dv (c i) ω)} ∧
      0 < localizabilityProb lam dv x id (rangeSetOverlap ε) ^ (n - 1) ∧
      localizabilityProb lam dv x id (rangeSetOverlap ε) ^ (n - 1) ≤
        (landmarkPPP lam).real {ω | ∀ i : Fin (n - 1),
          ¬ rangeSetOverlap ε (landmarkPattern dv 0 ω) (landmarkPattern dv (c i) ω)} := by
  intro lam dv ε x n c c100
  have hx : 2 * dv ≤ ‖x‖ := by
    rw [norm_east_nv (by norm_num)]
    norm_num
  have hα := tableOne_alpha_strict_chain (dv := dv) (ε := ε) (by norm_num) (by norm_num)
  have hrel := nonvacuity_relativeLocations
  have hdof_pos : 0 < diskBallOverlapFrac dv ε := hrel.2.2.2.2.2.2.2.2.1
  have hcount_pos : 0 < localizabilityProb lam dv x Finset.card (· = ·) :=
    localizabilityProb_count_pos_nv (by norm_num) one_pos hx
  have hcr := localizabilityProb_count_le_rangeSet lam dv ε x
  have hrv := localizabilityProb_rangeSet_le_rangeVector lam dv ε x
  have hrl := localizabilityProb_rangeSet_le_relLoc lam dv ε x
  have hc0 : ∀ i : Fin (n - 1), 2 * dv ≤ ‖c i‖ := by
    intro i
    have hsq : 2 ^ 2 ≤ ‖c i‖ ^ 2 := by
      fin_cases i
      · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp [c, Fin.sum_univ_two]
      · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp [c, Fin.sum_univ_two]
      · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp [c, Fin.sum_univ_two]
    dsimp [dv]
    nlinarith [norm_nonneg (c i)]
  have hcp : Pairwise fun i j : Fin (n - 1) ↦ 2 * dv ≤ ‖c i - c j‖ := by
    intro i j hij
    have hsq : 2 ^ 2 ≤ ‖c i - c j‖ ^ 2 := by
      fin_cases i
      · fin_cases j
        · exact absurd rfl hij
        · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
          simp [c, Fin.sum_univ_two]
        · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
          simp [c, Fin.sum_univ_two]
          norm_num
      · fin_cases j
        · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
          simp [c, Fin.sum_univ_two]
        · exact absurd rfl hij
        · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
          simp [c, Fin.sum_univ_two]
      · fin_cases j
        · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
          simp [c, Fin.sum_univ_two]
          norm_num
        · rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
          simp [c, Fin.sum_univ_two]
        · exact absurd rfl hij
    dsimp [dv]
    nlinarith [norm_nonneg (c i - c j)]
  have hc100_0 : ∀ i : Fin (100 - 1), 2 * dv ≤ ‖c100 i‖ := by
    intro i
    dsimp [c100, dv]
    rw [norm_east_nv (by positivity)]
    have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := i.1.cast_nonneg
    linarith
  have hc100_p : Pairwise fun i j : Fin (100 - 1) ↦ 2 * dv ≤ ‖c100 i - c100 j‖ := by
    intro i j hij
    have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hge1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hij_val with hlt | hgt
      · have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hsq : ‖c100 i - c100 j‖ ^ 2 = (2 * |(i.1 : ℝ) - (j.1 : ℝ)|) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simp only [c100, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
        sub_zero, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    dsimp [dv]
    nlinarith [norm_nonneg (c100 i - c100 j)]
  have hrset_pos : 0 < localizabilityProb lam dv x id (rangeSetOverlap ε) := by linarith
  have hrv_pos : 0 < localizabilityProb lam dv x rangeVector (rangeVectorOverlap ε) := by linarith
  have hrl_pos : 0 < localizabilityProb lam dv x id (relLocOverlap ε) := by linarith
  exact ⟨hdof_pos, hα.1, hα.2.1, hα.2.2, hcount_pos, hcr, hrv, hrl, hc0, hcp, hc100_0, hc100_p,
    pow_pos hrv_pos (n - 1),
    localizabilityProb_rangeVector_pow_sub_one_le_prob_unique n lam dv ε hx c hc0 hcp,
    pow_pos hrl_pos (n - 1),
    localizabilityProb_relLoc_pow_sub_one_le_prob_unique n lam dv ε hx c hc0 hcp,
    pow_pos hrset_pos (n - 1),
    localizabilityProb_rangeSet_pow_sub_one_le_prob_unique n lam dv ε hx c hc0 hcp⟩

end Papers.arxiv_2409_09525
