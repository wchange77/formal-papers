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

public import Papers.arxiv_2409_09525.ClockwiseOrdering

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Point-Configuration Measurability of Clockwise-Ordered Patterns (`arXiv:2409.09525v1`)

This module proves that the clockwise-ordered visible landmark list
`clockSortedPoints (landmarkPattern dv x ω)` and the clockwise-ordered range list
`clockSortedNorms (landmarkPattern dv x ω)` are Borel-measurable functions of the point
configuration `ω : PointConfig PlanarPoint`, via pointwise convergence of dyadic polar-grid
approximations.

## Main declarations

- `measurable_clockSortedPoints_landmarkPattern`: measurability of
  `ω ↦ clockSortedPoints (landmarkPattern dv x ω)`.
- `measurable_clockSortedNorms_landmarkPattern`: measurability of
  `ω ↦ clockSortedNorms (landmarkPattern dv x ω)`.

## Source correspondence

- `IEEE-2024_Final.tex` (`arXiv:2409.09525v1`):
  - Measurability of clockwise-ordered landmark observations (`\label{sec:model_prob}`,
    `\label{sec:case1}`, `\label{sec:case2}`, `\label{sec:case3}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2409_09525

/-! ### Dyadic Polar-Grid Approximation on `Metric.ball 0 dv` -/

/-- Dyadic polar cell `C_{m, a, b} ⊆ ball 0 dv` with angular bin `a ∈ Fin (2 ^ m)` and radial bin
`b ∈ Fin (2 ^ m)`. -/
private def polarCell (dv : ℝ) (m : ℕ) (ab : Fin (2 ^ m) × Fin (2 ^ m)) : Set PlanarPoint :=
  let dθ := 2 * π / (2 ^ m : ℝ)
  let dr := dv / (2 ^ m : ℝ)
  {p : PlanarPoint |
    (ab.1 : ℝ) * dθ ≤ clockwiseAngle p ∧ clockwiseAngle p < ((ab.1 : ℝ) + 1) * dθ ∧
      (ab.2 : ℝ) * dr ≤ ‖p‖ ∧ ‖p‖ < ((ab.2 : ℝ) + 1) * dr}

private lemma measurableSet_polarCell (dv : ℝ) (m : ℕ) (ab : Fin (2 ^ m) × Fin (2 ^ m)) :
    MeasurableSet (polarCell dv m ab) := by
  let dθ := 2 * π / (2 ^ m : ℝ)
  let dr := dv / (2 ^ m : ℝ)
  have heq : polarCell dv m ab =
      ({p : PlanarPoint | (ab.1 : ℝ) * dθ ≤ clockwiseAngle p} ∩
        {p | clockwiseAngle p < ((ab.1 : ℝ) + 1) * dθ}) ∩
      ({p | (ab.2 : ℝ) * dr ≤ ‖p‖} ∩
        {p | ‖p‖ < ((ab.2 : ℝ) + 1) * dr}) := by
    ext p
    simp only [polarCell, dθ, dr, mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [heq]
  exact ((measurableSet_le measurable_const measurable_clockwiseAngle).inter
    (measurableSet_lt measurable_clockwiseAngle measurable_const)).inter
    ((measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const))

private lemma polarCell_subset_ball {dv : ℝ} (hdv : 0 < dv) (m : ℕ)
    (ab : Fin (2 ^ m) × Fin (2 ^ m)) :
    polarCell dv m ab ⊆ Metric.ball (0 : PlanarPoint) dv := by
  intro p hp
  rw [Metric.mem_ball, dist_zero_right]
  have hle : ((ab.2 : ℝ) + 1) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ab.2.isLt
  have hlt : ‖p‖ < ((ab.2 : ℝ) + 1) * (dv / (2 ^ m : ℝ)) := hp.2.2.2
  calc
    ‖p‖ < ((ab.2 : ℝ) + 1) * (dv / (2 ^ m : ℝ)) := hlt
    _ ≤ (2 ^ m : ℝ) * (dv / (2 ^ m : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (div_nonneg hdv.le (by positivity))
    _ = dv := mul_div_cancel₀ dv (by positivity)

private lemma isBounded_polarCell {dv : ℝ} (hdv : 0 < dv) (m : ℕ)
    (ab : Fin (2 ^ m) × Fin (2 ^ m)) :
    Bornology.IsBounded (polarCell dv m ab) :=
  Metric.isBounded_ball.subset (polarCell_subset_ball hdv m ab)

/-- Deterministic representative point for dyadic polar cell `ab`. -/
private def polarCellRep (dv : ℝ) (m : ℕ) (ab : Fin (2 ^ m) × Fin (2 ^ m)) : PlanarPoint :=
  let θ := (ab.1 : ℝ) * (2 * π / (2 ^ m : ℝ))
  let r := (ab.2 : ℝ) * (dv / (2 ^ m : ℝ))
  !₂[r * Real.sin θ, r * Real.cos θ]

private lemma norm_sub_polarCellRep_le {dv : ℝ} (hdv : 0 < dv) (m : ℕ)
    {ab : Fin (2 ^ m) × Fin (2 ^ m)} {p : PlanarPoint} (hp : p ∈ polarCell dv m ab) :
    ‖p - polarCellRep dv m ab‖ ≤ dv * (1 + 4 * π) / (2 ^ m : ℝ) := by
  have hp_coords :
      p = !₂[‖p‖ * Real.sin (clockwiseAngle p), ‖p‖ * Real.cos (clockwiseAngle p)] := by
    have hcw : Real.sin (clockwiseAngle p) = Real.sin (Complex.arg (northComplex p)) ∧
        Real.cos (clockwiseAngle p) = Real.cos (Complex.arg (northComplex p)) := by
      rw [clockwiseAngle_def]
      dsimp only
      split_ifs with h
      · exact ⟨rfl, rfl⟩
      · exact ⟨Real.sin_add_two_pi _, Real.cos_add_two_pi _⟩
    ext i
    fin_cases i
    · change p 0 = ‖p‖ * Real.sin (clockwiseAngle p)
      rw [hcw.1, ← norm_northComplex, Complex.norm_mul_sin_arg, northComplex_im]
    · change p 1 = ‖p‖ * Real.cos (clockwiseAngle p)
      rw [hcw.2, ← norm_northComplex, Complex.norm_mul_cos_arg, northComplex_re]
  let θ₀ := (ab.1 : ℝ) * (2 * π / (2 ^ m : ℝ))
  let r₀ := (ab.2 : ℝ) * (dv / (2 ^ m : ℝ))
  let up : PlanarPoint := !₂[Real.sin (clockwiseAngle p), Real.cos (clockwiseAngle p)]
  let u₀ : PlanarPoint := !₂[Real.sin θ₀, Real.cos θ₀]
  have hup_norm : ‖up‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [up, Fin.sum_univ_two, Real.sin_sq_add_cos_sq]
  have hp_smul : p = ‖p‖ • up := by
    ext i
    fin_cases i
    · change p 0 = ‖p‖ * up 0
      exact congrArg (fun v : PlanarPoint ↦ v 0) hp_coords
    · change p 1 = ‖p‖ * up 1
      exact congrArg (fun v : PlanarPoint ↦ v 1) hp_coords
  have hrep_smul : polarCellRep dv m ab = r₀ • u₀ := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have hr_diff : |‖p‖ - r₀| ≤ dv / (2 ^ m : ℝ) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [hp.2.2.1, show (0 : ℝ) ≤ dv / (2 ^ m : ℝ) by positivity]
    · linarith [hp.2.2.2]
  have hθ_diff : |clockwiseAngle p - θ₀| ≤ 2 * π / (2 ^ m : ℝ) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [hp.1, show (0 : ℝ) ≤ 2 * π / (2 ^ m : ℝ) by positivity]
    · linarith [hp.2.1]
  have hu_diff : ‖up - u₀‖ ≤ 2 * |clockwiseAngle p - θ₀| := by
    have hsq : ‖up - u₀‖ ^ 2 ≤ (2 * |clockwiseAngle p - θ₀|) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, up, u₀, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hsin := Real.abs_sin_sub_sin_le (clockwiseAngle p) θ₀
      have hcos := Real.abs_cos_sub_cos_le (clockwiseAngle p) θ₀
      have hsin2 : (Real.sin (clockwiseAngle p) - Real.sin θ₀) ^ 2 ≤
          |clockwiseAngle p - θ₀| ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
      have hcos2 : (Real.cos (clockwiseAngle p) - Real.cos θ₀) ^ 2 ≤
          |clockwiseAngle p - θ₀| ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcos 2
      linarith [sq_nonneg |clockwiseAngle p - θ₀|]
    nlinarith [norm_nonneg (up - u₀), abs_nonneg (clockwiseAngle p - θ₀)]
  have hr₀_le : r₀ ≤ dv := by
    have hle : (ab.2 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast le_of_lt ab.2.isLt
    calc
      r₀ = (ab.2 : ℝ) * (dv / (2 ^ m : ℝ)) := rfl
      _ ≤ (2 ^ m : ℝ) * (dv / (2 ^ m : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg hdv.le (by positivity))
      _ = dv := mul_div_cancel₀ dv (by positivity)
  have hdecomp : p - polarCellRep dv m ab = (‖p‖ - r₀) • up + r₀ • (up - u₀) := by
    conv_lhs => rw [hp_smul, hrep_smul]
    rw [sub_smul, smul_sub]
    abel
  calc
    ‖p - polarCellRep dv m ab‖ = ‖(‖p‖ - r₀) • up + r₀ • (up - u₀)‖ := by rw [hdecomp]
    _ ≤ ‖(‖p‖ - r₀) • up‖ + ‖r₀ • (up - u₀)‖ := norm_add_le _ _
    _ = |‖p‖ - r₀| + r₀ * ‖up - u₀‖ := by
        rw [norm_smul, Real.norm_eq_abs, hup_norm, mul_one, norm_smul,
          Real.norm_of_nonneg (by positivity)]
    _ ≤ dv / (2 ^ m : ℝ) + dv * (2 * (2 * π / (2 ^ m : ℝ))) := by
        gcongr
        exact hu_diff.trans (mul_le_mul_of_nonneg_left hθ_diff (by positivity))
    _ = dv * (1 + 4 * π) / (2 ^ m : ℝ) := by ring

/-- Lexicographic list of all `(2 ^ m) × (2 ^ m)` dyadic polar-cell indices `(a, b)`. -/
private def polarGridIndices (m : ℕ) : List (Fin (2 ^ m) × Fin (2 ^ m)) :=
  (List.finRange (2 ^ m)).flatMap fun a ↦ (List.finRange (2 ^ m)).map fun b ↦ (a, b)

private lemma polarCell_disjoint {dv : ℝ} {m : ℕ} {ab₁ ab₂ : Fin (2 ^ m) × Fin (2 ^ m)}
    (hne : ab₁ ≠ ab₂) : Disjoint (polarCell dv m ab₁) (polarCell dv m ab₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  apply hne
  ext
  · by_contra ha
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · have hle : ((ab₁.1 : ℝ) + 1) ≤ (ab₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ 2 * π / (2 ^ m : ℝ) by positivity)
      linarith [hp₁.2.1, hp₂.1]
    · have hle : ((ab₂.1 : ℝ) + 1) ≤ (ab₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ 2 * π / (2 ^ m : ℝ) by positivity)
      linarith [hp₂.2.1, hp₁.1]
  · by_contra hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · have hle : ((ab₁.2 : ℝ) + 1) ≤ (ab₂.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hnn : (0 : ℝ) ≤ dv / (2 ^ m : ℝ) := by
        have hlt_r := hp₁.2.2.1.trans_lt hp₁.2.2.2
        have : (0 : ℝ) < (((ab₁.2 : ℝ) + 1) - (ab₁.2 : ℝ)) * (dv / (2 ^ m : ℝ)) := by linarith
        linarith
      have := mul_le_mul_of_nonneg_right hle hnn
      linarith [hp₁.2.2.2, hp₂.2.2.1]
    · have hle : ((ab₂.2 : ℝ) + 1) ≤ (ab₁.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hnn : (0 : ℝ) ≤ dv / (2 ^ m : ℝ) := by
        have hlt_r := hp₂.2.2.1.trans_lt hp₂.2.2.2
        have : (0 : ℝ) < (((ab₁.2 : ℝ) + 1) - (ab₁.2 : ℝ)) * (dv / (2 ^ m : ℝ)) := by linarith
        linarith
      have := mul_le_mul_of_nonneg_right hle hnn
      linarith [hp₂.2.2.2, hp₁.2.2.1]

/-- Unique dyadic cell index containing `p ∈ Metric.ball 0 dv` (`0 < dv`). -/
private def polarCellOf {dv : ℝ} (hdv : 0 < dv) (m : ℕ) {p : PlanarPoint}
    (hp : p ∈ Metric.ball (0 : PlanarPoint) dv) : Fin (2 ^ m) × Fin (2 ^ m) := by
  have hθ_nn : 0 ≤ clockwiseAngle p / (2 * π / (2 ^ m : ℝ)) :=
    div_nonneg (clockwiseAngle_nonneg p) (by positivity)
  have hθ_lt : clockwiseAngle p / (2 * π / (2 ^ m : ℝ)) < ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    rw [div_lt_iff₀ (by positivity), mul_div_cancel₀ _ (by positivity)]
    exact clockwiseAngle_lt_two_pi p
  have hr_nn : 0 ≤ ‖p‖ / (dv / (2 ^ m : ℝ)) :=
    div_nonneg (norm_nonneg p) (by positivity)
  have hr_lt : ‖p‖ / (dv / (2 ^ m : ℝ)) < ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    rw [div_lt_iff₀ (by positivity), mul_div_cancel₀ _ (by positivity)]
    simpa [Metric.mem_ball, dist_zero_right] using hp
  exact (⟨⌊clockwiseAngle p / (2 * π / (2 ^ m : ℝ))⌋₊,
      (Nat.floor_lt hθ_nn).mpr hθ_lt⟩,
    ⟨⌊‖p‖ / (dv / (2 ^ m : ℝ))⌋₊, (Nat.floor_lt hr_nn).mpr hr_lt⟩)

private lemma mem_polarCellOf {dv : ℝ} (hdv : 0 < dv) (m : ℕ) {p : PlanarPoint}
    (hp : p ∈ Metric.ball (0 : PlanarPoint) dv) :
    p ∈ polarCell dv m (polarCellOf hdv m hp) := by
  have hθ_nn : 0 ≤ clockwiseAngle p / (2 * π / (2 ^ m : ℝ)) :=
    div_nonneg (clockwiseAngle_nonneg p) (by positivity)
  have hr_nn : 0 ≤ ‖p‖ / (dv / (2 ^ m : ℝ)) :=
    div_nonneg (norm_nonneg p) (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le hθ_nn)
  · exact (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  · exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le hr_nn)
  · exact (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)

/-- For any pair of points `p₁, p₂ ∈ ball 0 dv` with `polarSortKey p₁ < polarSortKey p₂`, for all
sufficiently fine dyadic levels `m`, `polarCellOf hdv m hp₁` strictly precedes
`polarCellOf hdv m hp₂` in lexicographic order. -/
private lemma eventually_polarCellOf_lt {dv : ℝ} (hdv : 0 < dv) {p₁ p₂ : PlanarPoint}
    (hp₁ : p₁ ∈ Metric.ball (0 : PlanarPoint) dv) (hp₂ : p₂ ∈ Metric.ball (0 : PlanarPoint) dv)
    (hlt : polarSortKey p₁ < polarSortKey p₂) :
    ∀ᶠ m : ℕ in atTop, toLex (polarCellOf hdv m hp₁) < toLex (polarCellOf hdv m hp₂) := by
  rw [polarSortKey_def, polarSortKey_def, Prod.Lex.toLex_lt_toLex] at hlt
  dsimp only at hlt
  rcases hlt with hθ | ⟨hθ_eq, hr⟩
  · have hlim : Tendsto (fun m : ℕ ↦ 2 * π / (2 ^ m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr hθ))] with m hm
    rw [Prod.Lex.toLex_lt_toLex]
    left
    by_contra! hge
    have hc₁ := mem_polarCellOf hdv m hp₁
    have hc₂ := mem_polarCellOf hdv m hp₂
    have hle : ((polarCellOf hdv m hp₂).1 : ℝ) ≤ ((polarCellOf hdv m hp₁).1 : ℝ) :=
      Nat.cast_le.mpr hge
    have hmul := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ 2 * π / (2 ^ m : ℝ) by positivity)
    linarith [hc₁.1, hc₂.2.1]
  · have hlim : Tendsto (fun m : ℕ ↦ dv / (2 ^ m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr hr))] with m hm
    rw [Prod.Lex.toLex_lt_toLex]
    right
    refine ⟨?_, ?_⟩
    · ext
      change ⌊clockwiseAngle p₁ / (2 * π / (2 ^ m : ℝ))⌋₊ =
        ⌊clockwiseAngle p₂ / (2 * π / (2 ^ m : ℝ))⌋₊
      rw [hθ_eq]
    · by_contra! hge
      have hc₁ := mem_polarCellOf hdv m hp₁
      have hc₂ := mem_polarCellOf hdv m hp₂
      have hle : ((polarCellOf hdv m hp₂).2 : ℝ) ≤ ((polarCellOf hdv m hp₁).2 : ℝ) :=
        Nat.cast_le.mpr hge
      have hmul := mul_le_mul_of_nonneg_right hle (show (0 : ℝ) ≤ dv / (2 ^ m : ℝ) by positivity)
      linarith [hc₁.2.2.1, hc₂.2.2.2]

private lemma mem_polarGridIndices (m : ℕ) (ab : Fin (2 ^ m) × Fin (2 ^ m)) :
    ab ∈ polarGridIndices m := by
  simp [polarGridIndices, List.mem_flatMap, List.mem_finRange]

private lemma pairwise_lt_polarGridIndices (m : ℕ) :
    (polarGridIndices m).Pairwise (fun ab₁ ab₂ ↦ toLex ab₁ < toLex ab₂) := by
  unfold polarGridIndices
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ ↦ ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.Pairwise.imp
      (R := fun b₁ b₂ : Fin (2 ^ m) ↦ b₁ < b₂)
      (S := fun b₁ b₂ : Fin (2 ^ m) ↦ toLex (a, b₁) < toLex (a, b₂))
      (fun hlt ↦ Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hlt⟩))
      (List.pairwise_lt_finRange (2 ^ m))
  · refine (List.pairwise_lt_finRange (2 ^ m)).imp fun hlt ab₁ hab₁ ab₂ hab₂ ↦ ?_
    rcases List.mem_map.mp hab₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hab₂ with ⟨_, _, rfl⟩
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)

/-- Dyadic polar-grid approximation list at level `m` for `ω : PointConfig PlanarPoint`. -/
private def polarGridApproxList (dv : ℝ) (m : ℕ) (ω : PointConfig PlanarPoint) :
    List PlanarPoint :=
  (polarGridIndices m).flatMap fun ab ↦
    List.replicate (windowCount (polarCell dv m ab) ω) (polarCellRep dv m ab)

private lemma measurable_polarGridApproxList_getD {dv : ℝ} (hdv : 0 < dv) (m i : ℕ) :
    Measurable fun ω : PointConfig PlanarPoint ↦ (polarGridApproxList dv m ω).getD i 0 := by
  let cntMap : PointConfig PlanarPoint → (Fin (2 ^ m) × Fin (2 ^ m) → ℕ) :=
    fun ω ab ↦ windowCount (polarCell dv m ab) ω
  have hcnt : Measurable cntMap :=
    measurable_pi_iff.mpr fun ab ↦
      measurable_windowCount_of_isBounded (isBounded_polarCell hdv m ab)
        (measurableSet_polarCell dv m ab)
  let buildGetD : (Fin (2 ^ m) × Fin (2 ^ m) → ℕ) → PlanarPoint := fun c ↦
    ((polarGridIndices m).flatMap fun ab ↦ List.replicate (c ab) (polarCellRep dv m ab)).getD i 0
  exact (Measurable.of_discrete (f := buildGetD)).comp hcnt

private lemma sublist_of_pairwise_lt_of_subset {α : Type*} (r : α → α → Prop)
    [IsStrictTotalOrder α r] :
    ∀ (idx vals : List α),
      idx.Pairwise r → vals.Pairwise r → (∀ x ∈ vals, x ∈ idx) → vals.Sublist idx
  | idx, [], _, _, _ => List.nil_sublist idx
  | [], v :: _, _, _, hsub => absurd (hsub v List.mem_cons_self) List.not_mem_nil
  | a :: idx, v :: vals, hidx, hvals, hsub => by
      rcases List.pairwise_cons.mp hidx with ⟨ha_idx, hidx'⟩
      rcases List.pairwise_cons.mp hvals with ⟨hv_vals, hvals'⟩
      by_cases hav : a = v
      · subst hav
        refine List.Sublist.cons_cons a
          (sublist_of_pairwise_lt_of_subset r idx vals hidx' hvals' ?_)
        intro x hx
        rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with rfl | hmem
        · exact absurd (hv_vals x hx) (irrefl_of r x)
        · exact hmem
      · refine List.Sublist.cons a
          (sublist_of_pairwise_lt_of_subset r idx (v :: vals) hidx' hvals ?_)
        intro x hx
        rcases List.mem_cons.mp (hsub x hx) with rfl | hmem
        · rcases List.mem_cons.mp hx with rfl | hxv
          · exact absurd rfl hav
          · rcases List.mem_cons.mp (hsub v List.mem_cons_self) with rfl | hv_idx
            · exact absurd rfl hav
            · exact absurd (hv_vals x hxv) (asymm_of r (ha_idx v hv_idx))
        · exact hmem

private lemma flatMap_replicate_eq_map_of_subseq {α β : Type*} [DecidableEq α]
    (f : α → β) :
    ∀ (idx : List α) (vals : List α),
      idx.Nodup → vals.Sublist idx →
      (idx.flatMap fun a ↦ List.replicate (if a ∈ vals then 1 else 0) (f a)) = vals.map f
  | [], [], _, _ => rfl
  | a :: idx, vals, hnodup, hsub => by
      rcases List.nodup_cons.mp hnodup with ⟨ha_not_mem, hidx_nodup⟩
      cases hsub with
      | cons _ hsub' =>
          have ha_not_vals : a ∉ vals := fun h ↦ ha_not_mem (hsub'.subset h)
          simp [ha_not_vals, flatMap_replicate_eq_map_of_subseq f idx vals hidx_nodup hsub']
      | cons_cons _ hsub' =>
          rename_i vals'
          have htail : (idx.flatMap fun x ↦
              List.replicate (if x = a ∨ x ∈ vals' then 1 else 0) (f x)) =
              (idx.flatMap fun x ↦ List.replicate (if x ∈ vals' then 1 else 0) (f x)) := by
            refine List.flatMap_congr fun x hx ↦ ?_
            have hxa : x ≠ a := fun h ↦ ha_not_mem (h ▸ hx)
            simp [hxa]
          simp [htail, flatMap_replicate_eq_map_of_subseq f idx vals' hidx_nodup hsub']

private def polarCellOf_total (dv : ℝ) (m : ℕ) (p : PlanarPoint) :
    Fin (2 ^ m) × Fin (2 ^ m) := by
  classical
  exact if hdv : 0 < dv then
    if hp : p ∈ Metric.ball (0 : PlanarPoint) dv then polarCellOf hdv m hp
    else (⟨0, by positivity⟩, ⟨0, by positivity⟩)
  else (⟨0, by positivity⟩, ⟨0, by positivity⟩)

/-! ### Main Measurability Theorems on `PointConfig PlanarPoint` -/

/-- **Measurability of `clockSortedPoints (landmarkPattern dv x ω)`**: the clockwise-sorted list of
visible relative landmark locations is measurable on `PointConfig PlanarPoint`. -/
@[fun_prop]
theorem measurable_clockSortedPoints_landmarkPattern (dv : ℝ) (x : PlanarPoint) :
    Measurable fun ω : PointConfig PlanarPoint ↦ clockSortedPoints (landmarkPattern dv x ω) := by
  suffices h0 : Measurable fun ω : PointConfig PlanarPoint ↦
      clockSortedPoints (landmarkPattern dv 0 ω) by
    have heq : (fun ω : PointConfig PlanarPoint ↦ clockSortedPoints (landmarkPattern dv x ω)) =
        (fun ω ↦ clockSortedPoints (landmarkPattern dv 0 ω)) ∘ PointConfig.shift x := by
      funext ω
      simp [landmarkPattern_zero_shift]
    rw [heq]
    exact h0.comp (PointConfig.measurable_shift x)
  rcases le_or_gt dv 0 with hdv | hdv
  · have heq : (fun ω : PointConfig PlanarPoint ↦ clockSortedPoints (landmarkPattern dv 0 ω)) =
        fun _ ↦ [] := by
      funext ω
      have hemp : landmarkPattern dv 0 ω = ∅ := by
        ext z
        simp only [mem_landmarkPattern, Finset.notMem_empty, iff_false, not_and]
        intro _ hz
        linarith [norm_nonneg z]
      simp [hemp]
    rw [heq]
    exact measurable_const
  · refine (measurable_to_list_iff 0).mpr ⟨?_, fun i ↦ ?_⟩
    · have hlen : (fun ω : PointConfig PlanarPoint ↦
          (clockSortedPoints (landmarkPattern dv 0 ω)).length) = visibleCount dv 0 := by
        funext ω
        rw [length_clockSortedPoints, visibleCount_def]
      rw [hlen]
      exact measurable_visibleCount dv 0
    · refine measurable_of_tendsto_metrizable
        (fun m ↦ measurable_polarGridApproxList_getD hdv m i) ?_
      refine tendsto_pi_nhds.mpr fun ω ↦ ?_
      let pts := clockSortedPoints (landmarkPattern dv 0 ω)
      have hpts_ball : ∀ p ∈ pts, p ∈ Metric.ball (0 : PlanarPoint) dv := by
        intro p hp
        rw [mem_clockSortedPoints, mem_landmarkPattern] at hp
        simpa [Metric.mem_ball, dist_zero_right] using hp.2
      have hpair : pts.Pairwise (fun p₁ p₂ ↦ polarSortKey p₁ < polarSortKey p₂) :=
        pairwise_lt_clockSortedPoints _
      have hev_sep : ∀ᶠ m : ℕ in atTop,
          (pts.map (polarCellOf_total dv m)).Pairwise (fun ab₁ ab₂ ↦ toLex ab₁ < toLex ab₂) := by
        have haux : ∀ (l : List PlanarPoint),
            (∀ p ∈ l, p ∈ Metric.ball (0 : PlanarPoint) dv) →
            l.Pairwise (fun p₁ p₂ ↦ polarSortKey p₁ < polarSortKey p₂) →
            ∀ᶠ m : ℕ in atTop,
              (l.map (polarCellOf_total dv m)).Pairwise
                (fun ab₁ ab₂ ↦ toLex ab₁ < toLex ab₂) := by
          intro l hl_ball hl_pair
          induction l with
          | nil => simp
          | cons p ps ih =>
              rcases List.pairwise_cons.mp hl_pair with ⟨hp_ps, hps_pair⟩
              have hp_ball : p ∈ Metric.ball (0 : PlanarPoint) dv :=
                hl_ball p List.mem_cons_self
              have hps_ball : ∀ q ∈ ps, q ∈ Metric.ball (0 : PlanarPoint) dv :=
                fun q hq ↦ hl_ball q (List.mem_cons_of_mem p hq)
              have hev_head : ∀ᶠ m : ℕ in atTop, ∀ q ∈ ps,
                  toLex (polarCellOf_total dv m p) < toLex (polarCellOf_total dv m q) := by
                clear ih hps_pair hl_ball hl_pair
                induction ps with
                | nil => simp
                | cons q qs ihq =>
                    have hq_ball := hps_ball q List.mem_cons_self
                    have hlt_pq := hp_ps q List.mem_cons_self
                    have hev_pq := eventually_polarCellOf_lt hdv hp_ball hq_ball hlt_pq
                    have hev_qs := ihq (fun r hr ↦ hp_ps r (List.mem_cons_of_mem q hr))
                      (fun r hr ↦ hps_ball r (List.mem_cons_of_mem q hr))
                    filter_upwards [hev_pq, hev_qs] with m hm₁ hm₂ r hr
                    rcases List.mem_cons.mp hr with rfl | hr'
                    · simpa [polarCellOf_total, hdv, hp_ball, hq_ball] using hm₁
                    · exact hm₂ r hr'
              filter_upwards [hev_head, ih hps_ball hps_pair] with m hm_head hm_tail
              rw [List.map_cons, List.pairwise_cons]
              refine ⟨fun ab hab ↦ ?_, hm_tail⟩
              rcases List.mem_map.mp hab with ⟨q, hq, rfl⟩
              exact hm_head q hq
        exact haux pts hpts_ball hpair
      have hev_list : ∀ᶠ m : ℕ in atTop,
          polarGridApproxList dv m ω = pts.map (polarCellRep dv m ∘ polarCellOf_total dv m) := by
        filter_upwards [hev_sep] with m hm_pair
        let vals := pts.map (polarCellOf_total dv m)
        have hvals_nodup : vals.Nodup :=
          hm_pair.imp fun hlt heq ↦ absurd (heq ▸ hlt) (lt_irrefl _)
        have hsub : vals.Sublist (polarGridIndices m) := by
          let r : (Fin (2 ^ m) × Fin (2 ^ m)) → (Fin (2 ^ m) × Fin (2 ^ m)) → Prop :=
            fun ab₁ ab₂ ↦ toLex ab₁ < toLex ab₂
          have : IsStrictTotalOrder (Fin (2 ^ m) × Fin (2 ^ m)) r :=
            { trichotomous := fun a b hnab hnba ↦ by
                rcases lt_trichotomy (toLex a) (toLex b) with hlt | heq | hgt
                · exact absurd hlt hnab
                · exact toLex.injective heq
                · exact absurd hgt hnba
              irrefl := fun a ↦ lt_irrefl (toLex a)
              trans := fun _ _ _ ↦ lt_trans }
          exact sublist_of_pairwise_lt_of_subset r (polarGridIndices m) vals
            (pairwise_lt_polarGridIndices m) hm_pair (fun ab _ ↦ mem_polarGridIndices m ab)
        have hidx_nodup : (polarGridIndices m).Nodup :=
          (pairwise_lt_polarGridIndices m).imp fun hlt heq ↦ absurd (heq ▸ hlt) (lt_irrefl _)
        have hcnt_eq : ∀ ab : Fin (2 ^ m) × Fin (2 ^ m),
            windowCount (polarCell dv m ab) ω = if ab ∈ vals then 1 else 0 := by
          classical
          intro ab
          rw [windowCount_apply, ← ω.card_windowFinset_eq_ncard (isBounded_polarCell hdv m ab)]
          have hsub_pat : ω.windowFinset (isBounded_polarCell hdv m ab) =
              (landmarkPattern dv 0 ω).filter (· ∈ polarCell dv m ab) := by
            ext z
            simp only [PointConfig.mem_windowFinset, Finset.mem_filter, mem_landmarkPattern,
              add_zero]
            refine ⟨fun ⟨hz_pts, hz_cell⟩ ↦ ⟨⟨hz_pts, ?_⟩, hz_cell⟩,
              fun ⟨⟨hz_pts, _⟩, hz_cell⟩ ↦ ⟨hz_pts, hz_cell⟩⟩
            have hball := polarCell_subset_ball hdv m ab hz_cell
            simpa [Metric.mem_ball, dist_zero_right] using hball
          rw [hsub_pat]
          by_cases hab : ab ∈ vals
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h]
            rcases List.mem_map.mp hab with ⟨p, hp_pts, hp_cell⟩
            have hp_ball := hpts_ball p hp_pts
            have hp_in_cell : p ∈ polarCell dv m ab := by
              have hcell_eq : polarCellOf hdv m hp_ball = ab := by
                simpa [polarCellOf_total, hdv, hp_ball] using hp_cell
              rw [← hcell_eq]
              exact mem_polarCellOf hdv m hp_ball
            have hsingle : (landmarkPattern dv 0 ω).filter (· ∈ polarCell dv m ab) = {p} := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_singleton]
              refine ⟨fun ⟨hq_pat, hq_cell⟩ ↦ ?_, fun hqp ↦ ?_⟩
              · have hq_pts : q ∈ pts := mem_clockSortedPoints.mpr hq_pat
                have hq_ball := hpts_ball q hq_pts
                have hq_cell_eq : polarCellOf_total dv m q = ab := by
                  have hq_own := mem_polarCellOf hdv m hq_ball
                  by_contra hne
                  have hne' : polarCellOf hdv m hq_ball ≠ ab := by
                    simpa [polarCellOf_total, hdv, hq_ball] using hne
                  exact Set.disjoint_left.mp (polarCell_disjoint hne') hq_own hq_cell
                have hinj_pts : ∀ x ∈ pts, ∀ y ∈ pts,
                    polarCellOf_total dv m x = polarCellOf_total dv m y → x = y := by
                  have hnd := nodup_clockSortedPoints (landmarkPattern dv 0 ω)
                  exact (List.nodup_map_iff_inj_on hnd).mp hvals_nodup
                exact hinj_pts q hq_pts p hp_pts (hq_cell_eq.trans hp_cell.symm)
              · subst hqp
                exact ⟨mem_clockSortedPoints.mp hp_pts, hp_in_cell⟩
            rw [hsingle, Finset.card_singleton]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff]
            intro q hq_pat hq_cell
            apply hab
            have hq_pts : q ∈ pts := mem_clockSortedPoints.mpr hq_pat
            have hq_ball := hpts_ball q hq_pts
            have hq_own := mem_polarCellOf hdv m hq_ball
            have heq_ab : polarCellOf hdv m hq_ball = ab := by
              by_contra hne
              exact Set.disjoint_left.mp (polarCell_disjoint hne) hq_own hq_cell
            refine List.mem_map.mpr ⟨q, hq_pts, ?_⟩
            simpa [polarCellOf_total, hdv, hq_ball] using heq_ab
        unfold polarGridApproxList
        simp_rw [hcnt_eq]
        rw [flatMap_replicate_eq_map_of_subseq (polarCellRep dv m) (polarGridIndices m) vals
          hidx_nodup hsub, List.map_map]
      by_cases hi : i < pts.length
      · have hlim_err : Tendsto (fun m : ℕ ↦ dv * (1 + 4 * π) / (2 ^ m : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hev_list, hlim_err.eventually (gt_mem_nhds hε)] with m hm_eq hm_err
        rw [hm_eq, List.getD_eq_getElem _ 0 (by simpa using hi),
          List.getD_eq_getElem pts 0 hi, List.getElem_map]
        have hp_pts : pts[i] ∈ pts := List.getElem_mem hi
        have hp_ball := hpts_ball pts[i] hp_pts
        have hp_cell : pts[i] ∈ polarCell dv m (polarCellOf_total dv m pts[i]) := by
          simpa [polarCellOf_total, hdv, hp_ball] using mem_polarCellOf hdv m hp_ball
        rw [dist_eq_norm, norm_sub_rev]
        exact (norm_sub_polarCellRep_le hdv m hp_cell).trans_lt hm_err
      · have hev_zero : ∀ᶠ m : ℕ in atTop, (polarGridApproxList dv m ω).getD i 0 = 0 := by
          filter_upwards [hev_list] with m hm_eq
          rw [hm_eq, List.getD_eq_default _ 0 (by simpa using Nat.le_of_not_gt hi)]
        rw [List.getD_eq_default pts 0 (Nat.le_of_not_gt hi)]
        exact tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)

/-- **Measurability of `clockSortedNorms (landmarkPattern dv x ω)`**: the clockwise-sorted range
vector is measurable on `PointConfig PlanarPoint`. -/
@[fun_prop]
theorem measurable_clockSortedNorms_landmarkPattern (dv : ℝ) (x : PlanarPoint) :
    Measurable fun ω : PointConfig PlanarPoint ↦ clockSortedNorms (landmarkPattern dv x ω) := by
  have hmap : Measurable (List.map (‖·‖ : PlanarPoint → ℝ)) := by
    refine measurable_from_list_iff.mpr fun n ↦ ?_
    refine (measurable_to_list_iff 0).mpr ⟨?_, fun i ↦ ?_⟩
    · simp [measurable_const]
    · by_cases hi : i < n
      · have heq : (fun g : Fin n → PlanarPoint ↦ ((List.ofFn g).map (‖·‖)).getD i 0) =
            fun g ↦ ‖g ⟨i, hi⟩‖ := by
          funext g
          simp [hi]
        rw [heq]
        exact measurable_norm.comp (measurable_pi_apply (⟨i, hi⟩ : Fin n))
      · have heq : (fun g : Fin n → PlanarPoint ↦ ((List.ofFn g).map (‖·‖)).getD i 0) =
            fun _ ↦ 0 := by
          funext g
          simp [hi]
        rw [heq]
        exact measurable_const
  have heq : (fun ω : PointConfig PlanarPoint ↦ clockSortedNorms (landmarkPattern dv x ω)) =
      List.map (‖·‖ : PlanarPoint → ℝ) ∘
        fun ω ↦ clockSortedPoints (landmarkPattern dv x ω) := by
    funext ω
    exact clockSortedNorms_def _
  rw [heq]
  exact hmap.comp (measurable_clockSortedPoints_landmarkPattern dv x)

end Papers.arxiv_2409_09525
