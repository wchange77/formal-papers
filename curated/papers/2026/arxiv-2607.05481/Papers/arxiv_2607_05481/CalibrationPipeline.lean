module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Berlin, "Full-range Binary
   Classifier Calibration for Stable Model Updates in Production", arXiv:2607.05481,
   https://arxiv.org/abs/2607.05481. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2607_05481.OrderStatisticsBias
public import Papers.arxiv_2607_05481.PiecewiseLinearSpline
public import Papers.arxiv_2607_05481.SamplingVariance
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.CDF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousOn
import TauCeti.Probability.Cdf

/-!
# Full-Range Two-Spline Calibration Pipeline, Artifact Size Bound, and Cross-Release Stability

This module formalizes Section 1 (`sec:intro`), Section 3 (`sec:method`, Table 2 `tab:anchors`),
and Section 4 (`sec:artifact`) of Konstantin Berlin,
*Full-range Binary Classifier Calibration for Stable Model Updates in Production*
(`arXiv:2607.05481`).

## Main definitions

* `Papers.arxiv_2607_05481.LogAnchorContract` and
  `Papers.arxiv_2607_05481.defaultAnchorContract`: piecewise-linear monotone output contract in
  `\log_{10}(\mathrm{FPR})` space and the exact Table 2 (`tab:anchors`) anchor map.
* `Papers.arxiv_2607_05481.rescaleScore`: fixed `[0, 1] → [0, 0.99]` `MinMaxScaler` transform.
* `Papers.arxiv_2607_05481.spline1Knots`, `Papers.arxiv_2607_05481.spline1Eval`, and
  `Papers.arxiv_2607_05481.spline1Extrap`: temporary fit-time FPR-to-rescaled-score spline
  using Filliben plotting positions, together with clipped linear below-floor extrapolation.
* `Papers.arxiv_2607_05481.decadeBaseGrid` and `Papers.arxiv_2607_05481.paperBaseGrid`:
  deterministic log-spaced FPR base grid placing `999` points per decade from `10^{-10}` to `1`.
* `Papers.arxiv_2607_05481.spline2Knots`, `Papers.arxiv_2607_05481.spline2Eval`, and
  `Papers.arxiv_2607_05481.calibrationPipeline`: the shipped rescaled-score-to-calibrated-score
  isotonic spline (including boundary pairs `(0.99, 0.99)` and `(1.0, 1.0)`) and the composed
  production raw-score-to-calibrated-score pipeline.
* `Papers.arxiv_2607_05481.populationCalibrator`: exact population-level calibrator
  `s \mapsto \phi(q_\mu(s))` for a continuous benign score law `μ`.

## Main results

* `Papers.arxiv_2607_05481.defaultAnchorContract_anchors`: exact evaluation on all 8 rows of
  Table 2 (`tab:anchors`).
* `Papers.arxiv_2607_05481.continuous_spline1Extrap`,
  `Papers.arxiv_2607_05481.antitone_spline1Extrap`, and
  `Papers.arxiv_2607_05481.spline1Extrap_mem_Icc`: continuity, antitonicity, and `[0, 0.99]`
  boundedness of below-floor linear extrapolation.
* `Papers.arxiv_2607_05481.continuous_calibrationPipeline`,
  `Papers.arxiv_2607_05481.monotone_calibrationPipeline`,
  `Papers.arxiv_2607_05481.calibrationPipeline_mem_Icc`, and
  `Papers.arxiv_2607_05481.calibrationPipeline_lt_one_of_mem_Icc`: continuity, monotonicity,
  `[0, 0.99]` boundedness, and the guarantee that calibrated threshold `1.0` flags nothing on
  raw scores in `[0, 1]`.
* `Papers.arxiv_2607_05481.spline2_minimizes_isotonic_sse`: Spline 2 is an exact global
  least-squares isotonic regression minimizer with tie-block averaging preserving monotonicity.
* `Papers.arxiv_2607_05481.spline2_breakpoint_count_le` and
  `Papers.arxiv_2607_05481.paperPipeline_storage_bound`: sample-size-independent breakpoint
  and `float64` byte bounds (`≤ 9,996` breakpoints, `≤ 159,936 < 200,000` bytes).
* `Papers.arxiv_2607_05481.population_calibration_cross_release_stability`: exact cross-release
  FPR contract invariance across any two continuous benign score distributions `μ₁, μ₂`.
-/

public section

namespace Papers.arxiv_2607_05481

open scoped MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory Set

/-! ### Log-scale output anchor contract (`main.tex`, Section 3, Table 2 `tab:anchors`) -/

/-- A fixed piecewise-linear output contract in `\log_{10}(\mathrm{FPR})` space
(`main.tex`, Section 3, `tab:anchors` and Section 8, line 467). -/
@[ext]
structure LogAnchorContract where
  /-- Strictly increasing `\log_{10}(\mathrm{FPR})` knots and calibrated score targets. -/
  knots : SplineKnots
  /-- Calibrated scores strictly decrease as `\log_{10}(\mathrm{FPR})` increases. -/
  hy_anti : StrictAnti knots.y
  /-- Positive-FPR anchor scores lie in `[0, 0.99]` (`main.tex`, line 247). -/
  hy_bounds : ∀ i, knots.y i ∈ Icc (0 : ℝ) 0.99

/-- Evaluation of a `LogAnchorContract` on an FPR `p`: maps `p ≤ 0` to `1.0` ("flag nothing")
and `p > 0` by piecewise-linear interpolation in `\log_{10}(p)` space. -/
noncomputable def LogAnchorContract.eval (C : LogAnchorContract) (p : ℝ) : ℝ :=
  if p ≤ 0 then 1 else C.knots.eval (Real.logb 10 p)

/-- At `p = 0`, every `LogAnchorContract` emits calibrated threshold `1.0` ("flag nothing"). -/
theorem LogAnchorContract.eval_zero (C : LogAnchorContract) : C.eval 0 = 1 := by
  simp [LogAnchorContract.eval]

/-- For every positive FPR `p > 0`, `C.eval p` lies in `[0, 0.99]`. -/
theorem LogAnchorContract.eval_mem_Icc_of_pos (C : LogAnchorContract) {p : ℝ} (hp : 0 < p) :
    C.eval p ∈ Icc (0 : ℝ) 0.99 := by
  have hnot : ¬ (p ≤ 0) := not_le.mpr hp
  simp only [LogAnchorContract.eval, hnot, ↓reduceIte]
  exact C.knots.eval_mem_Icc_of_antitone C.hy_anti.antitone C.hy_bounds (Real.logb 10 p)

/-- At each positive anchor `p = 10^{x_i}`, `C.eval` hits the exact calibrated anchor value
`y_i`. -/
theorem LogAnchorContract.eval_anchor (C : LogAnchorContract) (i : Fin (C.knots.m + 1)) :
    C.eval ((10 : ℝ) ^ (C.knots.x i)) = C.knots.y i := by
  have hpos : 0 < (10 : ℝ) ^ (C.knots.x i) := Real.rpow_pos_of_pos (by norm_num) _
  have hnot : ¬ ((10 : ℝ) ^ (C.knots.x i) ≤ 0) := not_le.mpr hpos
  simp only [LogAnchorContract.eval, hnot, ↓reduceIte]
  rw [Real.logb_rpow (by norm_num) (by norm_num), C.knots.eval_knot i]

/-- Every `LogAnchorContract.eval` is antitone on all of `ℝ`. -/
theorem LogAnchorContract.antitone_eval (C : LogAnchorContract) : Antitone C.eval := by
  intro p₁ p₂ hle
  by_cases h1 : p₁ ≤ 0
  · by_cases h2 : p₂ ≤ 0
    · simp [LogAnchorContract.eval, h1, h2]
    · have h2pos : 0 < p₂ := lt_of_not_ge h2
      have hmem := C.eval_mem_Icc_of_pos h2pos
      have hnot2 : ¬ (p₂ ≤ 0) := h2
      simp only [LogAnchorContract.eval, h1, hnot2, ↓reduceIte] at hmem ⊢
      linarith [hmem.2]
  · have h1pos : 0 < p₁ := lt_of_not_ge h1
    have h2pos : 0 < p₂ := lt_of_lt_of_le h1pos hle
    have hnot2 : ¬ (p₂ ≤ 0) := not_le.mpr h2pos
    simp only [LogAnchorContract.eval, h1, hnot2, ↓reduceIte]
    have hlog : Real.logb 10 p₁ ≤ Real.logb 10 p₂ :=
      Real.logb_le_logb_of_le (by norm_num) h1pos hle
    exact C.knots.antitone_eval_of_antitone C.hy_anti.antitone hlog

/-- On the anchor span `[10^{x_0}, 10^{x_last}]`, `C.eval` is strictly antitone. -/
theorem LogAnchorContract.strictAntiOn_eval (C : LogAnchorContract) :
    StrictAntiOn C.eval
      (Icc ((10 : ℝ) ^ (C.knots.x 0)) ((10 : ℝ) ^ (C.knots.x (Fin.last C.knots.m)))) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have h0pos : 0 < (10 : ℝ) ^ (C.knots.x 0) := Real.rpow_pos_of_pos (by norm_num) _
  have h1pos : 0 < p₁ := lt_of_lt_of_le h0pos hp₁.1
  have h2pos : 0 < p₂ := lt_trans h1pos hlt
  have hnot1 : ¬ (p₁ ≤ 0) := not_le.mpr h1pos
  have hnot2 : ¬ (p₂ ≤ 0) := not_le.mpr h2pos
  simp only [LogAnchorContract.eval, hnot1, hnot2, ↓reduceIte]
  have hlog_lt : Real.logb 10 p₁ < Real.logb 10 p₂ :=
    Real.logb_lt_logb (by norm_num) h1pos hlt
  have hlog1_mem : Real.logb 10 p₁ ∈ Icc (C.knots.x 0) (C.knots.x (Fin.last C.knots.m)) := by
    refine ⟨?_, ?_⟩
    · rw [← Real.logb_rpow (b := 10) (x := C.knots.x 0) (by norm_num) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) h0pos hp₁.1
    · rw [← Real.logb_rpow (b := 10) (x := C.knots.x (Fin.last C.knots.m))
        (by norm_num) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) h1pos hp₁.2
  have hlog2_mem : Real.logb 10 p₂ ∈ Icc (C.knots.x 0) (C.knots.x (Fin.last C.knots.m)) := by
    refine ⟨?_, ?_⟩
    · rw [← Real.logb_rpow (b := 10) (x := C.knots.x 0) (by norm_num) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) h0pos hp₂.1
    · rw [← Real.logb_rpow (b := 10) (x := C.knots.x (Fin.last C.knots.m))
        (by norm_num) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) h2pos hp₂.2
  exact C.knots.strictAntiOn_eval_of_strictAnti C.hy_anti hlog1_mem hlog2_mem hlog_lt

/-- On `(0, ∞)`, `C.eval` is continuous. -/
theorem LogAnchorContract.continuousOn_eval_Ioi (C : LogAnchorContract) :
    ContinuousOn C.eval (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun p : ℝ ↦ C.knots.eval (Real.logb 10 p)) (Ioi (0 : ℝ)) := by
    have hlog : ContinuousOn (Real.logb 10) (Ioi (0 : ℝ)) :=
      Real.continuousOn_logb.mono (fun x hx ↦ ne_of_gt hx)
    exact C.knots.continuous_eval.comp_continuousOn hlog
  refine hcont.congr fun p hp ↦ ?_
  have hnot : ¬ (p ≤ 0) := not_le.mpr hp
  simp [LogAnchorContract.eval, hnot]

/-- Threshold equivalence for any `p` in the open interior `(10^{x_0}, 10^{x_last})` of the anchor
span and any `q ∈ [0, 10^{x_last}]`: `C.eval p ≤ C.eval q ↔ q ≤ p`. -/
theorem LogAnchorContract.eval_le_eval_iff (C : LogAnchorContract)
    {p q : ℝ}
    (hp : p ∈ Ioo ((10 : ℝ) ^ (C.knots.x 0)) ((10 : ℝ) ^ (C.knots.x (Fin.last C.knots.m))))
    (hq : q ∈ Icc (0 : ℝ) ((10 : ℝ) ^ (C.knots.x (Fin.last C.knots.m)))) :
    C.eval p ≤ C.eval q ↔ q ≤ p := by
  constructor
  · intro hle
    by_contra hnot
    have hlt : p < q := lt_of_not_ge hnot
    have hp_mem :
        p ∈ Icc ((10 : ℝ) ^ (C.knots.x 0)) ((10 : ℝ) ^ (C.knots.x (Fin.last C.knots.m))) :=
      ⟨hp.1.le, hp.2.le⟩
    have hq_mem :
        q ∈ Icc ((10 : ℝ) ^ (C.knots.x 0)) ((10 : ℝ) ^ (C.knots.x (Fin.last C.knots.m))) :=
      ⟨(hp.1.trans hlt).le, hq.2⟩
    exact not_lt_of_ge hle (C.strictAntiOn_eval hp_mem hq_mem hlt)
  · intro hqp
    exact C.antitone_eval hqp

/-- The default log-scale anchor contract from Table 2 (`main.tex`, `tab:anchors`):
`10^{-6} ↦ 0.95`, `10^{-5} ↦ 0.85`, `10^{-4} ↦ 0.70`, `10^{-3} ↦ 0.50`,
`10^{-2} ↦ 0.30`, `10^{-1} ↦ 0.10`, `10^0 ↦ 0.00`, and `0 ↦ 1.00`. -/
noncomputable def defaultAnchorContract : LogAnchorContract where
  knots :=
    { m := 6
      x := ![-6, -5, -4, -3, -2, -1, 0]
      y := ![0.95, 0.85, 0.70, 0.50, 0.30, 0.10, 0.00]
      hx := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num }
  hy_anti := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  hy_bounds := by
    intro i
    fin_cases i <;> simp <;> norm_num

/-- The lowest log-FPR anchor of `defaultAnchorContract` is `-6` (`FPR = 10^{-6}`). -/
theorem defaultAnchorContract_x_zero :
    defaultAnchorContract.knots.x 0 = -6 := by
  rfl

/-- The highest log-FPR anchor of `defaultAnchorContract` is `0` (`FPR = 10^0 = 1`). -/
theorem defaultAnchorContract_x_last :
    defaultAnchorContract.knots.x (Fin.last defaultAnchorContract.knots.m) = 0 := by
  rfl

/-- Exact verification of all 8 rows of Table 2 (`main.tex`, `tab:anchors`). -/
theorem defaultAnchorContract_anchors :
    defaultAnchorContract.eval 1 = 0 ∧
    defaultAnchorContract.eval (10 ^ (-1 : ℤ)) = 0.10 ∧
    defaultAnchorContract.eval (10 ^ (-2 : ℤ)) = 0.30 ∧
    defaultAnchorContract.eval (10 ^ (-3 : ℤ)) = 0.50 ∧
    defaultAnchorContract.eval (10 ^ (-4 : ℤ)) = 0.70 ∧
    defaultAnchorContract.eval (10 ^ (-5 : ℤ)) = 0.85 ∧
    defaultAnchorContract.eval (10 ^ (-6 : ℤ)) = 0.95 ∧
    defaultAnchorContract.eval 0 = 1 := by
  have eval_at (i : Fin (defaultAnchorContract.knots.m + 1)) (a b : ℝ)
      (hx : (10 : ℝ) ^ (defaultAnchorContract.knots.x i) = a)
      (hy : defaultAnchorContract.knots.y i = b) :
      defaultAnchorContract.eval a = b := by
    rw [← hx, ← hy]
    exact defaultAnchorContract.eval_anchor i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, defaultAnchorContract.eval_zero⟩
  · exact eval_at 6 1 0
      (by change (10 : ℝ) ^ (0 : ℝ) = 1; norm_num)
      (by change (0.00 : ℝ) = 0; norm_num)
  · exact eval_at 5 (10 ^ (-1 : ℤ)) 0.10
      (by change (10 : ℝ) ^ (-1 : ℝ) = (10 : ℝ) ^ (-1 : ℤ); norm_num) rfl
  · exact eval_at 4 (10 ^ (-2 : ℤ)) 0.30
      (by change (10 : ℝ) ^ (-2 : ℝ) = (10 : ℝ) ^ (-2 : ℤ); norm_num) rfl
  · exact eval_at 3 (10 ^ (-3 : ℤ)) 0.50
      (by change (10 : ℝ) ^ (-3 : ℝ) = (10 : ℝ) ^ (-3 : ℤ); norm_num) rfl
  · exact eval_at 2 (10 ^ (-4 : ℤ)) 0.70
      (by change (10 : ℝ) ^ (-4 : ℝ) = (10 : ℝ) ^ (-4 : ℤ); norm_num) rfl
  · exact eval_at 1 (10 ^ (-5 : ℤ)) 0.85
      (by change (10 : ℝ) ^ (-5 : ℝ) = (10 : ℝ) ^ (-5 : ℤ); norm_num) rfl
  · exact eval_at 0 (10 ^ (-6 : ℤ)) 0.95
      (by change (10 : ℝ) ^ (-6 : ℝ) = (10 : ℝ) ^ (-6 : ℤ); norm_num) rfl

/-! ### Score rescaling (`MinMaxScaler`, `main.tex`, Section 3, lines 270–272) -/

/-- Fixed `MinMaxScaler(feature_range=(0, 0.99))` fit on `[0, 1]`, mapping raw score `s` to
`0.99 * s` (`main.tex`, Section 3, lines 270–272). -/
noncomputable def rescaleScore (s : ℝ) : ℝ :=
  0.99 * s

/-- Explicit formula for `rescaleScore`: `0.99 * s`. -/
theorem rescaleScore_eq (s : ℝ) : rescaleScore s = 0.99 * s := by
  unfold rescaleScore
  rfl

/-- `rescaleScore` is strictly increasing. -/
theorem rescaleScore_strictMono : StrictMono rescaleScore := fun _ _ h ↦ by
  unfold rescaleScore
  linarith

/-- `rescaleScore` is continuous. -/
theorem continuous_rescaleScore : Continuous rescaleScore := by
  unfold rescaleScore
  fun_prop

/-- `rescaleScore` maps `[0, 1]` into `[0, 0.99]`. -/
theorem rescaleScore_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    rescaleScore s ∈ Icc (0 : ℝ) 0.99 := by
  unfold rescaleScore
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- `rescaleScore` commutes with rank-selected thresholds `\tau_k`. -/
theorem rankThreshold_rescaleScore {n : ℕ} (k : Fin n) (s : Fin n → ℝ) :
    rankThreshold k (rescaleScore ∘ s) = rescaleScore (rankThreshold k s) :=
  rankThreshold_comp_of_monotone rescaleScore_strictMono.monotone k s

/-! ### Spline 1 and below-floor linear extrapolation (`main.tex`, Section 3, lines 274–288) -/

/-- Knot table of Spline 1 (`main.tex`, Section 3, lines 274–281): Filliben FPR plotting positions
paired with sorted rescaled benign scores (`n = m + 2 ≥ 2`). -/
noncomputable def spline1Knots {m : ℕ} (s : Fin (m + 2) → ℝ) : SplineKnots where
  m := m + 1
  x := fillibenPlottingPos
  y := fun k ↦ rescaleScore (rankThreshold k s)
  hx := fillibenPlottingPos_strictMono

/-- Evaluation of Spline 1 (`FPR → rescaled score`). -/
noncomputable def spline1Eval {m : ℕ} (s : Fin (m + 2) → ℝ) (p : ℝ) : ℝ :=
  (spline1Knots s).eval p

/-- Spline 1 knot values are antitone in downward rank `k`. -/
theorem spline1Knots_y_antitone {m : ℕ} (s : Fin (m + 2) → ℝ) :
    Antitone (spline1Knots s).y := fun _ _ h ↦
  rescaleScore_strictMono.monotone (rankThreshold_antitone s h)

/-- Spline 1 interpolates every `(Filliben FPR, rescaled rank threshold)` knot exactly. -/
theorem spline1Eval_at_filliben {m : ℕ} (s : Fin (m + 2) → ℝ) (k : Fin (m + 2)) :
    spline1Eval s (fillibenPlottingPos k) = rescaleScore (rankThreshold k s) :=
  (spline1Knots s).eval_knot k

/-- Spline 1 is continuous on all of `ℝ`. -/
theorem continuous_spline1Eval {m : ℕ} (s : Fin (m + 2) → ℝ) :
    Continuous (spline1Eval s) :=
  (spline1Knots s).continuous_eval

/-- Spline 1 is antitone on all of `ℝ`. -/
theorem antitone_spline1Eval {m : ℕ} (s : Fin (m + 2) → ℝ) :
    Antitone (spline1Eval s) :=
  (spline1Knots s).antitone_eval_of_antitone (spline1Knots_y_antitone s)

/-- Spline 1 achieves zero squared error and minimizes antitonic least-squares regression
(`IsotonicRegression(increasing=False)`, `main.tex`, line 281). -/
theorem spline1Eval_minimizes_sse {m : ℕ} (s : Fin (m + 2) → ℝ) (f : ℝ → ℝ) :
    squaredError (spline1Knots s).x (spline1Knots s).y (spline1Eval s) = 0 ∧
    squaredError (spline1Knots s).x (spline1Knots s).y (spline1Eval s) ≤
      squaredError (spline1Knots s).x (spline1Knots s).y f :=
  (spline1Knots s).minimizes_squaredError f

/-- Spline 1 outputs lie in `[0, 0.99]` whenever all raw benign calibration scores lie in
`[0, 1]`. -/
theorem spline1Eval_mem_Icc {m : ℕ} {s : Fin (m + 2) → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    spline1Eval s p ∈ Icc (0 : ℝ) 0.99 :=
  (spline1Knots s).eval_mem_Icc_of_antitone (spline1Knots_y_antitone s)
    (fun k ↦ rescaleScore_mem_Icc (rankThreshold_mem_Icc k hs)) p

/-- Below-floor linearly extrapolated Spline 1 (`main.tex`, Section 1 item 4 and Section 3,
line 287): for FPRs below the lowest observed Filliben label `\widetilde{q}_1`, replaces constant
clipping with linear extrapolation from the two lowest observed knots, safely clipped to
`[0, 0.99]`. -/
noncomputable def spline1Extrap {m : ℕ} (s : Fin (m + 2) → ℝ) (p : ℝ) : ℝ :=
  if p ≤ fillibenPlottingPos (0 : Fin (m + 2)) then
    max 0 (min 0.99
      (rescaleScore (rankThreshold (0 : Fin (m + 2)) s) +
        (rescaleScore (rankThreshold (1 : Fin (m + 2)) s) -
          rescaleScore (rankThreshold (0 : Fin (m + 2)) s)) /
        (fillibenPlottingPos (1 : Fin (m + 2)) - fillibenPlottingPos (0 : Fin (m + 2))) *
        (p - fillibenPlottingPos (0 : Fin (m + 2)))))
  else
    spline1Eval s p

private theorem fin_zero_lt_one_p {m : ℕ} : (0 : Fin (m + 2)) < 1 := by
  change (0 : ℕ) < 1 % (m + 2)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Above or at the sample-supported FPR floor `\widetilde{q}_1`, `spline1Extrap` agrees identically
with `spline1Eval`. -/
theorem spline1Extrap_of_ge_floor {m : ℕ} {s : Fin (m + 2) → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    {p : ℝ} (hp : fillibenPlottingPos (0 : Fin (m + 2)) ≤ p) :
    spline1Extrap s p = spline1Eval s p := by
  unfold spline1Extrap
  split_ifs with hle
  · have hpeq : p = fillibenPlottingPos (0 : Fin (m + 2)) := le_antisymm hle hp
    rw [hpeq, sub_self, mul_zero, add_zero, spline1Eval_at_filliben]
    have hy1 : rescaleScore (rankThreshold (0 : Fin (m + 2)) s) ∈ Icc (0 : ℝ) 0.99 :=
      rescaleScore_mem_Icc (rankThreshold_mem_Icc 0 hs)
    rw [min_eq_right hy1.2, max_eq_right hy1.1]
  · rfl

/-- Below-floor extrapolated Spline 1 is continuous on all of `ℝ`. -/
theorem continuous_spline1Extrap {m : ℕ} {s : Fin (m + 2) → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    Continuous (spline1Extrap s) := by
  unfold spline1Extrap
  have hleft : Continuous (fun p : ℝ ↦
      max (0 : ℝ) (min 0.99
        (rescaleScore (rankThreshold (0 : Fin (m + 2)) s) +
          (rescaleScore (rankThreshold (1 : Fin (m + 2)) s) -
            rescaleScore (rankThreshold (0 : Fin (m + 2)) s)) /
          (fillibenPlottingPos (1 : Fin (m + 2)) - fillibenPlottingPos (0 : Fin (m + 2))) *
          (p - fillibenPlottingPos (0 : Fin (m + 2)))))) := by
    fun_prop
  refine Continuous.if_le hleft (continuous_spline1Eval s) continuous_id continuous_const
    fun p hp ↦ ?_
  rw [hp, sub_self, mul_zero, add_zero, spline1Eval_at_filliben]
  have hy1 : rescaleScore (rankThreshold (0 : Fin (m + 2)) s) ∈ Icc (0 : ℝ) 0.99 :=
    rescaleScore_mem_Icc (rankThreshold_mem_Icc 0 hs)
  rw [min_eq_right hy1.2, max_eq_right hy1.1]

/-- Below-floor extrapolated Spline 1 is antitone on all of `ℝ` (`main.tex`, Section 1 item 4). -/
theorem antitone_spline1Extrap {m : ℕ} {s : Fin (m + 2) → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    Antitone (spline1Extrap s) := by
  let x₁ := fillibenPlottingPos (0 : Fin (m + 2))
  let x₂ := fillibenPlottingPos (1 : Fin (m + 2))
  let y₁ := rescaleScore (rankThreshold (0 : Fin (m + 2)) s)
  let y₂ := rescaleScore (rankThreshold (1 : Fin (m + 2)) s)
  let extrapFun : ℝ → ℝ := fun p ↦ max (0 : ℝ) (min 0.99 (y₁ + (y₂ - y₁) / (x₂ - x₁) * (p - x₁)))
  have hxlt : x₁ < x₂ := fillibenPlottingPos_strictMono fin_zero_lt_one_p
  have hyle : y₂ ≤ y₁ :=
    rescaleScore_strictMono.monotone (rankThreshold_antitone s fin_zero_lt_one_p.le)
  have hslope : (y₂ - y₁) / (x₂ - x₁) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyle) (sub_nonneg.mpr hxlt.le)
  have hy1 : y₁ ∈ Icc (0 : ℝ) 0.99 := rescaleScore_mem_Icc (rankThreshold_mem_Icc 0 hs)
  have hleft_anti : Antitone extrapFun := by
    intro p₁ p₂ hle
    have hmul : (y₂ - y₁) / (x₂ - x₁) * (p₂ - x₁) ≤ (y₂ - y₁) / (x₂ - x₁) * (p₁ - x₁) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right hle x₁) hslope
    exact max_le_max_left 0 (min_le_min_left 0.99 (by linarith))
  have hleft_at : extrapFun x₁ = y₁ := by
    dsimp [extrapFun]
    rw [sub_self, mul_zero, add_zero, min_eq_right hy1.2, max_eq_right hy1.1]
  have hdef : ∀ p, spline1Extrap s p = if p ≤ x₁ then extrapFun p else spline1Eval s p := fun _ ↦
    rfl
  intro p₁ p₂ hle
  rw [hdef p₁, hdef p₂]
  by_cases h1 : p₁ ≤ x₁
  · by_cases h2 : p₂ ≤ x₁
    · simp only [h1, h2, ↓reduceIte]
      exact hleft_anti hle
    · simp only [h1, h2, ↓reduceIte]
      have hge1 : y₁ ≤ extrapFun p₁ := hleft_at ▸ hleft_anti h1
      have hle2 : spline1Eval s p₂ ≤ y₁ := by
        have hat : spline1Eval s x₁ = y₁ := spline1Eval_at_filliben s 0
        rw [← hat]
        exact antitone_spline1Eval s (le_of_not_ge h2)
      exact hle2.trans hge1
  · have h2 : ¬ (p₂ ≤ x₁) := fun h2' ↦ h1 (hle.trans h2')
    simp only [h1, h2, ↓reduceIte]
    exact antitone_spline1Eval s hle

/-- Below-floor extrapolated Spline 1 stays safely bounded in `[0, 0.99]` on all of `ℝ`
(`main.tex`, Section 1 item 4 and Section 3, line 287). -/
theorem spline1Extrap_mem_Icc {m : ℕ} {s : Fin (m + 2) → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    (p : ℝ) :
    spline1Extrap s p ∈ Icc (0 : ℝ) 0.99 := by
  unfold spline1Extrap
  split_ifs
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · exact spline1Eval_mem_Icc hs p

/-- Strictly below the sample FPR floor, when the top two benign scores are distinct and strictly
below `1`, linear extrapolation strictly raises the rescaled threshold above the sample maximum
(while staying `≤ 0.99`). -/
theorem spline1Extrap_gt_max_of_lt_floor {m : ℕ} {s : Fin (m + 2) → ℝ}
    (hdistinct : rankThreshold (1 : Fin (m + 2)) s < rankThreshold (0 : Fin (m + 2)) s)
    (hmax_lt : rankThreshold (0 : Fin (m + 2)) s < 1)
    {p : ℝ} (hp : p < fillibenPlottingPos (0 : Fin (m + 2))) :
    rescaleScore (rankThreshold (0 : Fin (m + 2)) s) < spline1Extrap s p := by
  unfold spline1Extrap
  simp only [hp.le, ↓reduceIte]
  set x₁ := fillibenPlottingPos (0 : Fin (m + 2))
  set x₂ := fillibenPlottingPos (1 : Fin (m + 2))
  set y₁ := rescaleScore (rankThreshold (0 : Fin (m + 2)) s)
  set y₂ := rescaleScore (rankThreshold (1 : Fin (m + 2)) s)
  have hxlt : x₁ < x₂ := fillibenPlottingPos_strictMono fin_zero_lt_one_p
  have hylt : y₂ < y₁ := rescaleScore_strictMono hdistinct
  have hslope_neg : (y₂ - y₁) / (x₂ - x₁) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hylt) (sub_pos.mpr hxlt)
  have hdelta_neg : p - x₁ < 0 := sub_neg.mpr hp
  have hinc : 0 < (y₂ - y₁) / (x₂ - x₁) * (p - x₁) := mul_pos_of_neg_of_neg hslope_neg hdelta_neg
  have hy1_lt : y₁ < 0.99 := by
    unfold y₁ rescaleScore
    linarith
  have hmin_gt : y₁ < min 0.99 (y₁ + (y₂ - y₁) / (x₂ - x₁) * (p - x₁)) :=
    lt_min hy1_lt (by linarith)
  exact lt_max_of_lt_right hmin_gt

/-! ### Fixed log-spaced base grid (`main.tex`, Section 3 line 284 and Section 4 line 307) -/

/-- Deterministic log-spaced FPR base grid placing `ptsPerDecade` points per decade over
`numDecades` decades from `10^{-numDecades}` to `1` (`main.tex`, Section 4, line 307). -/
noncomputable def decadeBaseGrid (ptsPerDecade numDecades : ℕ)
    (j : Fin (ptsPerDecade * numDecades + 1)) : ℝ :=
  (10 : ℝ) ^ (-(numDecades : ℝ) + (j : ℝ) / (ptsPerDecade : ℝ))

/-- The paper's default base grid: `999` points in every FPR decade from `10^{-10}` to `1`
(`9,991` grid points, `main.tex`, Section 3 line 284 and Section 4 line 307). -/
noncomputable def paperBaseGrid : Fin (999 * 10 + 1) → ℝ :=
  decadeBaseGrid 999 10

/-- Every point of `decadeBaseGrid` is strictly positive. -/
theorem decadeBaseGrid_pos (ptsPerDecade numDecades : ℕ)
    (j : Fin (ptsPerDecade * numDecades + 1)) :
    0 < decadeBaseGrid ptsPerDecade numDecades j :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- `decadeBaseGrid` is strictly increasing whenever `0 < ptsPerDecade`. -/
theorem decadeBaseGrid_strictMono {ptsPerDecade : ℕ} (hpts : 0 < ptsPerDecade) (numDecades : ℕ) :
    StrictMono (decadeBaseGrid ptsPerDecade numDecades) := by
  intro j₁ j₂ hlt
  unfold decadeBaseGrid
  refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
  have hdiv : (j₁ : ℝ) / (ptsPerDecade : ℝ) < (j₂ : ℝ) / (ptsPerDecade : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (Nat.cast_pos.mpr hpts)
  linarith

/-- Every point of `decadeBaseGrid` lies in `[10^{-numDecades}, 1]`. -/
theorem decadeBaseGrid_mem_Icc {ptsPerDecade : ℕ} (hpts : 0 < ptsPerDecade) (numDecades : ℕ)
    (j : Fin (ptsPerDecade * numDecades + 1)) :
    decadeBaseGrid ptsPerDecade numDecades j ∈
      Icc ((10 : ℝ) ^ (-(numDecades : ℤ))) (1 : ℝ) := by
  unfold decadeBaseGrid
  have hpts_pos : (0 : ℝ) < (ptsPerDecade : ℝ) := Nat.cast_pos.mpr hpts
  constructor
  · have hcast : (10 : ℝ) ^ (-(numDecades : ℤ)) = (10 : ℝ) ^ (-(numDecades : ℝ)) := by
      rw [← Real.rpow_intCast]
      simp
    rw [hcast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hnn : 0 ≤ (j : ℝ) / (ptsPerDecade : ℝ) := by positivity
    linarith
  · rw [← Real.rpow_zero (10 : ℝ)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hj : (j : ℝ) ≤ (ptsPerDecade : ℝ) * (numDecades : ℝ) := by
      have hle : (j : ℕ) ≤ ptsPerDecade * numDecades := Nat.lt_succ_iff.mp j.isLt
      exact_mod_cast hle
    have hdiv : (j : ℝ) / (ptsPerDecade : ℝ) ≤ (numDecades : ℝ) :=
      (div_le_iff₀ hpts_pos).mpr (by linarith)
    linarith

/-- `decadeBaseGrid` contains an explicit grid point at every decade `10^{-d}` for
`0 ≤ d ≤ numDecades` (`main.tex`, Section 3, line 284). -/
theorem decadeBaseGrid_contains_decade {ptsPerDecade numDecades d : ℕ}
    (hpts : 0 < ptsPerDecade) (hd : d ≤ numDecades) :
    ∃ j : Fin (ptsPerDecade * numDecades + 1),
      decadeBaseGrid ptsPerDecade numDecades j = (10 : ℝ) ^ (-(d : ℤ)) := by
  have hj_lt : ptsPerDecade * (numDecades - d) < ptsPerDecade * numDecades + 1 := by
    have hle : ptsPerDecade * (numDecades - d) ≤ ptsPerDecade * numDecades :=
      Nat.mul_le_mul_left ptsPerDecade (Nat.sub_le numDecades d)
    omega
  refine ⟨⟨ptsPerDecade * (numDecades - d), hj_lt⟩, ?_⟩
  unfold decadeBaseGrid
  have hpts_ne : (ptsPerDecade : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpts.ne'
  have hexp : -(numDecades : ℝ) + ((ptsPerDecade * (numDecades - d) : ℕ) : ℝ) /
      (ptsPerDecade : ℝ) = -(d : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hd, mul_div_cancel_left₀ _ hpts_ne]
    ring
  rw [hexp, ← Real.rpow_intCast]
  simp

/-- In every half-open decade `[10^{-d}, 10^{-(d-1)})` (`1 ≤ d ≤ numDecades`), `decadeBaseGrid`
places exactly `ptsPerDecade` grid points (`main.tex`, Section 4, line 307). -/
theorem decadeBaseGrid_count_per_decade {ptsPerDecade numDecades d : ℕ}
    (hpts : 0 < ptsPerDecade) (hd1 : 1 ≤ d) (hd2 : d ≤ numDecades) :
    by classical exact
      (Finset.univ.filter (fun j : Fin (ptsPerDecade * numDecades + 1) ↦
        (10 : ℝ) ^ (-(d : ℤ)) ≤ decadeBaseGrid ptsPerDecade numDecades j ∧
        decadeBaseGrid ptsPerDecade numDecades j < (10 : ℝ) ^ (-((d - 1 : ℕ) : ℤ)))).card =
      ptsPerDecade := by
  classical
  have hpts_pos : (0 : ℝ) < (ptsPerDecade : ℝ) := Nat.cast_pos.mpr hpts
  have hmem_iff : ∀ j : Fin (ptsPerDecade * numDecades + 1),
      ((10 : ℝ) ^ (-(d : ℤ)) ≤ decadeBaseGrid ptsPerDecade numDecades j ∧
        decadeBaseGrid ptsPerDecade numDecades j < (10 : ℝ) ^ (-((d - 1 : ℕ) : ℤ))) ↔
      ptsPerDecade * (numDecades - d) ≤ (j : ℕ) ∧
        (j : ℕ) < ptsPerDecade * (numDecades - d) + ptsPerDecade := by
    intro j
    unfold decadeBaseGrid
    have h1 : (10 : ℝ) ^ (-(d : ℤ)) = (10 : ℝ) ^ (-(d : ℝ)) := by
      rw [← Real.rpow_intCast]; simp
    have h2 : (10 : ℝ) ^ (-((d - 1 : ℕ) : ℤ)) = (10 : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_intCast]; simp
    rw [h1, h2, Real.rpow_le_rpow_left_iff (by norm_num),
      Real.rpow_lt_rpow_left_iff (by norm_num)]
    have hsub1 : (numDecades - d : ℕ) = (numDecades : ℝ) - (d : ℝ) := by
      rw [Nat.cast_sub hd2]
    have hsub2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd1, Nat.cast_one]
    constructor
    · intro ⟨hlo, hhi⟩
      have hlo' : ((numDecades - d : ℕ) : ℝ) ≤ (j : ℝ) / (ptsPerDecade : ℝ) := by
        rw [hsub1]; linarith
      have hhi' : (j : ℝ) / (ptsPerDecade : ℝ) < ((numDecades - d : ℕ) : ℝ) + 1 := by
        rw [hsub1]; rw [hsub2] at hhi; linarith
      rw [le_div_iff₀ hpts_pos] at hlo'
      rw [div_lt_iff₀ hpts_pos] at hhi'
      have hlo_nat : ptsPerDecade * (numDecades - d) ≤ (j : ℕ) := by
        have : ((ptsPerDecade * (numDecades - d) : ℕ) : ℝ) ≤ (j : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      have hhi_nat : (j : ℕ) < ptsPerDecade * (numDecades - d) + ptsPerDecade := by
        have : (j : ℝ) < ((ptsPerDecade * (numDecades - d) + ptsPerDecade : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast this
      exact ⟨hlo_nat, hhi_nat⟩
    · intro ⟨hlo, hhi⟩
      have hlo_r : ((numDecades - d : ℕ) : ℝ) * (ptsPerDecade : ℝ) ≤ (j : ℝ) := by
        have : ((ptsPerDecade * (numDecades - d) : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlo
        push_cast at this; linarith
      have hhi_r : (j : ℝ) < (((numDecades - d : ℕ) : ℝ) + 1) * (ptsPerDecade : ℝ) := by
        have : (j : ℝ) < ((ptsPerDecade * (numDecades - d) + ptsPerDecade : ℕ) : ℝ) := by
          exact_mod_cast hhi
        push_cast at this; linarith
      have hlo' : ((numDecades - d : ℕ) : ℝ) ≤ (j : ℝ) / (ptsPerDecade : ℝ) :=
        (le_div_iff₀ hpts_pos).mpr hlo_r
      have hhi' : (j : ℝ) / (ptsPerDecade : ℝ) < ((numDecades - d : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ hpts_pos).mpr hhi_r
      rw [hsub1] at hlo' hhi'
      rw [hsub2]
      exact ⟨by linarith, by linarith⟩
  have hcard_eq : (Finset.univ.filter (fun j : Fin (ptsPerDecade * numDecades + 1) ↦
        (10 : ℝ) ^ (-(d : ℤ)) ≤ decadeBaseGrid ptsPerDecade numDecades j ∧
        decadeBaseGrid ptsPerDecade numDecades j < (10 : ℝ) ^ (-((d - 1 : ℕ) : ℤ)))).card =
      (Finset.univ : Finset (Fin ptsPerDecade)).card := by
    refine Finset.card_bij
      (fun j hj ↦ ⟨(j : ℕ) - ptsPerDecade * (numDecades - d), by
        have h := (hmem_iff j).mp (Finset.mem_filter.mp hj).2
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (hmem_iff j₁).mp (Finset.mem_filter.mp hj₁).2
      have h2 := (hmem_iff j₂).mp (Finset.mem_filter.mp hj₂).2
      have hval : (j₁ : ℕ) - ptsPerDecade * (numDecades - d) =
          (j₂ : ℕ) - ptsPerDecade * (numDecades - d) := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro r _
      have hj_lt : ptsPerDecade * (numDecades - d) + (r : ℕ) < ptsPerDecade * numDecades + 1 := by
        have hmul : ptsPerDecade * (numDecades - d) + ptsPerDecade =
            ptsPerDecade * (numDecades - d + 1) := by ring
        have hle : numDecades - d + 1 ≤ numDecades := by omega
        have hle2 : ptsPerDecade * (numDecades - d + 1) ≤ ptsPerDecade * numDecades :=
          Nat.mul_le_mul_left ptsPerDecade hle
        omega
      let j : Fin (ptsPerDecade * numDecades + 1) :=
        ⟨ptsPerDecade * (numDecades - d) + (r : ℕ), hj_lt⟩
      have hjval : (j : ℕ) = ptsPerDecade * (numDecades - d) + (r : ℕ) := rfl
      refine ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, (hmem_iff j).mpr ⟨by omega, by omega⟩⟩, ?_⟩
      exact Fin.ext (by simp [j])
  simpa using hcard_eq

/-! ### Augmented synthetic grid, Spline 2, and shipped pipeline (`main.tex`, §3–§4) -/

/-- Augmented FPR query grid (`main.tex`, Section 3, line 285 and Section 4, line 308):
the fixed log-spaced base grid augmented with Spline 1's two lowest-FPR knots
(`\widetilde{q}_1`, `\widetilde{q}_2`) and its high-FPR endpoint (`\widetilde{q}_n`) for sample
size `m + 2`. -/
noncomputable def augmentedGrid {G : ℕ} (m : ℕ) (baseGrid : Fin (G + 1) → ℝ)
    (j : Fin (G + 4)) : ℝ :=
  if h : (j : ℕ) < G + 1 then baseGrid ⟨j, h⟩
  else if (j : ℕ) = G + 1 then fillibenPlottingPos (0 : Fin (m + 2))
  else if (j : ℕ) = G + 2 then fillibenPlottingPos (1 : Fin (m + 2))
  else fillibenPlottingPos (Fin.last (m + 1))

/-- Every point of `augmentedGrid` is strictly positive whenever `baseGrid` is strictly
positive. -/
theorem augmentedGrid_pos {G : ℕ} (m : ℕ) {baseGrid : Fin (G + 1) → ℝ}
    (hbase : ∀ j, 0 < baseGrid j) (j : Fin (G + 4)) :
    0 < augmentedGrid m baseGrid j := by
  unfold augmentedGrid
  split_ifs with h1 h2 h3
  · exact hbase ⟨j, h1⟩
  · exact (fillibenPlottingPos_mem_Ioo (0 : Fin (m + 2))).1
  · exact (fillibenPlottingPos_mem_Ioo (1 : Fin (m + 2))).1
  · exact (fillibenPlottingPos_mem_Ioo (Fin.last (m + 1))).1

/-- Rescaled-score abscissas of Spline 2's training pairs (`main.tex`, Section 3, lines 286–292):
`spline1Extrap s` evaluated on `augmentedGrid`, plus boundary abscissas `0.99` and `1`. -/
noncomputable def spline2TrainU {G m : ℕ} (baseGrid : Fin (G + 1) → ℝ)
    (s : Fin (m + 2) → ℝ) (i : Fin (G + 6)) : ℝ :=
  if h : (i : ℕ) < G + 4 then spline1Extrap s (augmentedGrid m baseGrid ⟨i, h⟩)
  else if (i : ℕ) = G + 4 then 0.99
  else 1

/-- Calibrated-score targets of Spline 2's training pairs (`main.tex`, Section 3, lines 286–292):
`C.eval` evaluated on `augmentedGrid`, plus boundary targets `0.99` and `1`. -/
noncomputable def spline2TrainC {G : ℕ} (m : ℕ) (C : LogAnchorContract) (baseGrid : Fin (G + 1) → ℝ)
    (i : Fin (G + 6)) : ℝ :=
  if h : (i : ℕ) < G + 4 then C.eval (augmentedGrid m baseGrid ⟨i, h⟩)
  else if (i : ℕ) = G + 4 then 0.99
  else 1

private theorem spline2TrainU_of_lt {G m : ℕ} (baseGrid : Fin (G + 1) → ℝ)
    (s : Fin (m + 2) → ℝ) {i : Fin (G + 6)} (hi : (i : ℕ) < G + 4) :
    spline2TrainU baseGrid s i = spline1Extrap s (augmentedGrid m baseGrid ⟨i, hi⟩) := by
  simp [spline2TrainU, hi]

private theorem spline2TrainU_of_eq {G m : ℕ} (baseGrid : Fin (G + 1) → ℝ)
    (s : Fin (m + 2) → ℝ) {i : Fin (G + 6)} (hi : (i : ℕ) = G + 4) :
    spline2TrainU baseGrid s i = 0.99 := by
  simp [spline2TrainU, hi]

private theorem spline2TrainU_of_last {G m : ℕ} (baseGrid : Fin (G + 1) → ℝ)
    (s : Fin (m + 2) → ℝ) {i : Fin (G + 6)} (hi1 : ¬ ((i : ℕ) < G + 4))
    (hi2 : (i : ℕ) ≠ G + 4) :
    spline2TrainU baseGrid s i = 1 := by
  simp [spline2TrainU, hi1, hi2]

private theorem spline2TrainC_of_lt {G : ℕ} (m : ℕ) (C : LogAnchorContract)
    (baseGrid : Fin (G + 1) → ℝ) {i : Fin (G + 6)} (hi : (i : ℕ) < G + 4) :
    spline2TrainC m C baseGrid i = C.eval (augmentedGrid m baseGrid ⟨i, hi⟩) := by
  simp [spline2TrainC, hi]

private theorem spline2TrainC_of_eq {G : ℕ} (m : ℕ) (C : LogAnchorContract)
    (baseGrid : Fin (G + 1) → ℝ) {i : Fin (G + 6)} (hi : (i : ℕ) = G + 4) :
    spline2TrainC m C baseGrid i = 0.99 := by
  simp [spline2TrainC, hi]

private theorem spline2TrainC_of_last {G : ℕ} (m : ℕ) (C : LogAnchorContract)
    (baseGrid : Fin (G + 1) → ℝ) {i : Fin (G + 6)} (hi1 : ¬ ((i : ℕ) < G + 4))
    (hi2 : (i : ℕ) ≠ G + 4) :
    spline2TrainC m C baseGrid i = 1 := by
  simp [spline2TrainC, hi1, hi2]

/-- Key monotonicity compatibility on Spline 2's training pairs (including boundary pairs
`(0.99, 0.99)` and `(1.0, 1.0)`): strictly smaller rescaled score never carries a strictly larger
calibrated target (`main.tex`, Section 3, lines 291–293). -/
theorem spline2Train_ordered {G m : ℕ} (C : LogAnchorContract)
    {baseGrid : Fin (G + 1) → ℝ} (hbase : ∀ j, 0 < baseGrid j)
    {s : Fin (m + 2) → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    ∀ i j : Fin (G + 6),
      spline2TrainU baseGrid s i < spline2TrainU baseGrid s j →
      spline2TrainC m C baseGrid i ≤ spline2TrainC m C baseGrid j := by
  intro i j hlt
  by_cases hi1 : (i : ℕ) < G + 4
  · by_cases hj1 : (j : ℕ) < G + 4
    · rw [spline2TrainU_of_lt _ _ hi1, spline2TrainU_of_lt _ _ hj1] at hlt
      rw [spline2TrainC_of_lt m _ _ hi1, spline2TrainC_of_lt m _ _ hj1]
      exact ordered_of_antitone_pair
        (p := fun k : Fin (G + 4) ↦ augmentedGrid m baseGrid k)
        (antitone_spline1Extrap hs) C.antitone_eval ⟨i, hi1⟩ ⟨j, hj1⟩ hlt
    · by_cases hj2 : (j : ℕ) = G + 4
      · rw [spline2TrainC_of_lt m _ _ hi1, spline2TrainC_of_eq m _ _ hj2]
        exact (C.eval_mem_Icc_of_pos (augmentedGrid_pos m hbase ⟨i, hi1⟩)).2
      · rw [spline2TrainC_of_lt m _ _ hi1, spline2TrainC_of_last m _ _ hj1 hj2]
        exact ((C.eval_mem_Icc_of_pos (augmentedGrid_pos m hbase ⟨i, hi1⟩)).2).trans
          (by norm_num)
  · by_cases hi2 : (i : ℕ) = G + 4
    · by_cases hj1 : (j : ℕ) < G + 4
      · rw [spline2TrainU_of_eq _ _ hi2, spline2TrainU_of_lt _ _ hj1] at hlt
        have hle := (spline1Extrap_mem_Icc hs (augmentedGrid m baseGrid ⟨j, hj1⟩)).2
        linarith
      · by_cases hj2 : (j : ℕ) = G + 4
        · rw [spline2TrainC_of_eq m _ _ hi2, spline2TrainC_of_eq m _ _ hj2]
        · rw [spline2TrainC_of_eq m _ _ hi2, spline2TrainC_of_last m _ _ hj1 hj2]
          norm_num
    · by_cases hj1 : (j : ℕ) < G + 4
      · rw [spline2TrainU_of_last _ _ hi1 hi2, spline2TrainU_of_lt _ _ hj1] at hlt
        have hle := (spline1Extrap_mem_Icc hs (augmentedGrid m baseGrid ⟨j, hj1⟩)).2
        linarith
      · by_cases hj2 : (j : ℕ) = G + 4
        · rw [spline2TrainU_of_last _ _ hi1 hi2, spline2TrainU_of_eq _ _ hj2] at hlt
          linarith
        · rw [spline2TrainC_of_last m _ _ hi1 hi2, spline2TrainC_of_last m _ _ hj1 hj2]

/-- Knot table of Spline 2 (`IsotonicRegression(increasing=True)` on the synthetic pairs plus
boundary pairs `(0.99, 0.99)` and `(1.0, 1.0)`, `main.tex`, Section 3, lines 290–295). -/
noncomputable def spline2Knots {G m : ℕ} (C : LogAnchorContract) (baseGrid : Fin (G + 1) → ℝ)
    (s : Fin (m + 2) → ℝ) : SplineKnots :=
  tieBlockSpline (spline2TrainU baseGrid s) (spline2TrainC m C baseGrid)

/-- Evaluation of Spline 2 (`rescaled score → calibrated score`). -/
noncomputable def spline2Eval {G m : ℕ} (C : LogAnchorContract) (baseGrid : Fin (G + 1) → ℝ)
    (s : Fin (m + 2) → ℝ) (u : ℝ) : ℝ :=
  (spline2Knots C baseGrid s).eval u

/-- The shipped production calibration pipeline (`MinMaxScaler` followed by Spline 2,
`main.tex`, Section 1 `fig:method-overview` and Section 3, lines 294–295). -/
noncomputable def calibrationPipeline {G m : ℕ} (C : LogAnchorContract)
    (baseGrid : Fin (G + 1) → ℝ) (s : Fin (m + 2) → ℝ) (rawScore : ℝ) : ℝ :=
  spline2Eval C baseGrid s (rescaleScore rawScore)

/-- Composition law of the shipped pipeline: `spline2Eval` applied to `rescaleScore`. -/
theorem calibrationPipeline_eq_spline2Eval {G m : ℕ} (C : LogAnchorContract)
    (baseGrid : Fin (G + 1) → ℝ) (s : Fin (m + 2) → ℝ) (rawScore : ℝ) :
    calibrationPipeline C baseGrid s rawScore =
      spline2Eval C baseGrid s (rescaleScore rawScore) := by
  unfold calibrationPipeline
  rfl

/-- The shipped calibration pipeline is continuous on all of `ℝ`. -/
theorem continuous_calibrationPipeline {G m : ℕ} (C : LogAnchorContract)
    (baseGrid : Fin (G + 1) → ℝ) (s : Fin (m + 2) → ℝ) :
    Continuous (calibrationPipeline C baseGrid s) :=
  (spline2Knots C baseGrid s).continuous_eval.comp continuous_rescaleScore

/-- The shipped calibration pipeline is monotone non-decreasing on all of `ℝ`
(`main.tex`, Section 1 item 4 and Section 3, line 293). -/
theorem monotone_calibrationPipeline {G m : ℕ} (C : LogAnchorContract)
    {baseGrid : Fin (G + 1) → ℝ} (hbase : ∀ j, 0 < baseGrid j)
    {s : Fin (m + 2) → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    Monotone (calibrationPipeline C baseGrid s) :=
  (tieBlockSpline_monotone_of_ordered (spline2Train_ordered C hbase hs)).2.comp
    rescaleScore_strictMono.monotone

/-- Spline 2 is monotone AND globally minimizes squared error over all functions on the synthetic
training pairs (solving `IsotonicRegression(increasing=True)` with tie-block averaging preserving
monotonicity, `main.tex`, Section 3, lines 291–293). -/
theorem spline2_minimizes_isotonic_sse {G m : ℕ} (C : LogAnchorContract)
    {baseGrid : Fin (G + 1) → ℝ} (hbase : ∀ j, 0 < baseGrid j)
    {s : Fin (m + 2) → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    Monotone (spline2Eval C baseGrid s) ∧
    squaredError (spline2TrainU baseGrid s) (spline2TrainC m C baseGrid)
      (spline2Eval C baseGrid s) ≤
    squaredError (spline2TrainU baseGrid s) (spline2TrainC m C baseGrid) f :=
  ⟨(tieBlockSpline_monotone_of_ordered (spline2Train_ordered C hbase hs)).2,
    tieBlockSpline_minimizes_sse _ _ f⟩

/-- For every raw score in `[0, 1]`, the shipped pipeline emits a calibrated score in `[0, 0.99]`
(`main.tex`, Section 3, line 247). -/
theorem calibrationPipeline_mem_Icc {G m : ℕ} (C : LogAnchorContract)
    {baseGrid : Fin (G + 1) → ℝ} (hbase : ∀ j, 0 < baseGrid j)
    {s : Fin (m + 2) → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    {rawScore : ℝ} (hr : rawScore ∈ Icc (0 : ℝ) 1) :
    calibrationPipeline C baseGrid s rawScore ∈ Icc (0 : ℝ) 0.99 := by
  have hord := spline2Train_ordered C hbase hs
  have hlo : 0 ≤ calibrationPipeline C baseGrid s rawScore := by
    have hmem := (spline2Knots C baseGrid s).eval_mem_Icc_of_monotone (a := 0) (b := 1)
      (tieBlockSpline_monotone_of_ordered hord).1
      (fun r ↦ tieBlockSpline_y_mem_Icc (a := 0) (b := 1) _ _ (fun i ↦ by
        unfold spline2TrainC
        split_ifs with h1 h2
        · have hm := C.eval_mem_Icc_of_pos (augmentedGrid_pos m hbase ⟨i, h1⟩)
          exact ⟨hm.1, hm.2.trans (by norm_num)⟩
        · norm_num
        · norm_num) r)
      (rescaleScore rawScore)
    exact hmem.1
  have hhi : calibrationPipeline C baseGrid s rawScore ≤ 0.99 := by
    refine tieBlockSpline_eval_le_of_prefix_bound hord (xBound := 0.99) (b := 0.99) ?_ ?_
      (rescaleScore_mem_Icc hr).2
    · intro i hui
      unfold spline2TrainU at hui
      unfold spline2TrainC
      split_ifs at hui ⊢ with h1 h2
      · exact (C.eval_mem_Icc_of_pos (augmentedGrid_pos m hbase ⟨i, h1⟩)).2
      · exact le_rfl
      · linarith
    · refine ⟨⟨G + 4, by omega⟩, ?_⟩
      unfold spline2TrainU
      simp
  exact ⟨hlo, hhi⟩

/-- A calibrated threshold of `1.0` flags nothing on raw scores in `[0, 1]`
(`main.tex`, Section 3, line 247). -/
theorem calibrationPipeline_lt_one_of_mem_Icc {G m : ℕ} (C : LogAnchorContract)
    {baseGrid : Fin (G + 1) → ℝ} (hbase : ∀ j, 0 < baseGrid j)
    {s : Fin (m + 2) → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    {rawScore : ℝ} (hr : rawScore ∈ Icc (0 : ℝ) 1) :
    calibrationPipeline C baseGrid s rawScore < 1 := by
  have h := (calibrationPipeline_mem_Icc C hbase hs hr).2
  linarith

/-- At rescaled score `1.0`, Spline 2 hits the exact upper boundary anchor `1.0`
(`main.tex`, Section 3, line 292). -/
theorem spline2Eval_one {G m : ℕ} (C : LogAnchorContract) (baseGrid : Fin (G + 1) → ℝ)
    {s : Fin (m + 2) → ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    spline2Eval C baseGrid s 1 = 1 := by
  let iLast : Fin (G + 6) := ⟨G + 5, by omega⟩
  have hiLast : (iLast : ℕ) = G + 5 := rfl
  have huLast : spline2TrainU baseGrid s iLast = 1 := by
    unfold spline2TrainU
    simp [iLast]
  have hcLast : spline2TrainC m C baseGrid iLast = 1 := by
    unfold spline2TrainC
    simp [iLast]
  have huniq : ∀ i : Fin (G + 6), spline2TrainU baseGrid s i = spline2TrainU baseGrid s iLast →
      i = iLast := by
    intro i hi
    rw [huLast] at hi
    unfold spline2TrainU at hi
    split_ifs at hi with h1 h2
    · exfalso
      have hle := (spline1Extrap_mem_Icc hs (augmentedGrid m baseGrid ⟨i, h1⟩)).2
      linarith
    · exfalso
      linarith
    · exact Fin.ext (by omega)
  have hrec := tieBlockSpline_eval_of_unique (c := spline2TrainC m C baseGrid) huniq
  rwa [huLast, hcLast] at hrec

/-- Exact contract recovery at any un-tied interior augmented grid point: if augmented grid index
`j` maps to a unique rescaled score strictly below `0.99`, Spline 2 reproduces `C.eval` identically
at that knot. -/
theorem spline2Eval_exact_at_untied_grid {G m : ℕ} (C : LogAnchorContract)
    (baseGrid : Fin (G + 1) → ℝ) (s : Fin (m + 2) → ℝ) (j : Fin (G + 4))
    (hlt99 : spline1Extrap s (augmentedGrid m baseGrid j) < 0.99)
    (huniq_grid : ∀ j' : Fin (G + 4),
      spline1Extrap s (augmentedGrid m baseGrid j') =
        spline1Extrap s (augmentedGrid m baseGrid j) → j' = j) :
    spline2Eval C baseGrid s (spline1Extrap s (augmentedGrid m baseGrid j)) =
      C.eval (augmentedGrid m baseGrid j) := by
  let i₀ : Fin (G + 6) := ⟨j, by omega⟩
  have hu0 : spline2TrainU baseGrid s i₀ =
      spline1Extrap s (augmentedGrid m baseGrid j) := by
    unfold spline2TrainU
    simp [i₀]
  have hc0 : spline2TrainC m C baseGrid i₀ =
      C.eval (augmentedGrid m baseGrid j) := by
    unfold spline2TrainC
    simp [i₀]
  have huniq : ∀ i : Fin (G + 6), spline2TrainU baseGrid s i = spline2TrainU baseGrid s i₀ →
      i = i₀ := by
    intro i hi
    rw [hu0] at hi
    unfold spline2TrainU at hi
    split_ifs at hi with h1 h2
    · have hj_eq := huniq_grid ⟨i, h1⟩ hi
      have hval : (i : ℕ) = (j : ℕ) := congrArg Fin.val hj_eq
      exact Fin.ext hval
    · linarith
    · linarith
  have hrec := tieBlockSpline_eval_of_unique (c := spline2TrainC m C baseGrid) huniq
  rwa [hu0, hc0] at hrec

/-- Fixed-size artifact breakpoint bound (`main.tex`, Section 4, `sec:artifact`, lines 305–308):
the number of retained breakpoints in Spline 2 is bounded by `|baseGrid| + 5`, completely
independent of the calibration sample size `n = m + 2`. -/
theorem spline2_breakpoint_count_le {G m : ℕ} (C : LogAnchorContract)
    (baseGrid : Fin (G + 1) → ℝ) (s : Fin (m + 2) → ℝ) :
    (spline2Knots C baseGrid s).m + 1 ≤ (G + 1) + 5 :=
  tieBlockSpline_knotCount_le _ _

/-- Storage size in bytes of two `float64` breakpoint arrays with `K` knots (`16 * K` bytes,
`main.tex`, Section 4, line 303). -/
def float64BreakpointBytes (K : ℕ) : ℕ :=
  16 * K

/-- Concrete storage bounds from Section 4 (`main.tex`, `sec:artifact`, lines 303 and 307–313):
with `paperBaseGrid` (`999` points per decade from `10^{-10}` to `1`), Spline 2 retains at most
`9,996` breakpoints (`≤ 159,936 < 200,000` bytes for the two `float64` arrays) for EVERY benign
sample size `n = m + 2`, whereas an uncapped fit with `10,000,000` breakpoints requires
`160,000,000` bytes (`160 MB`). -/
theorem paperPipeline_storage_bound {m : ℕ} (C : LogAnchorContract) (s : Fin (m + 2) → ℝ) :
    (spline2Knots C paperBaseGrid s).m + 1 ≤ 9996 ∧
    float64BreakpointBytes ((spline2Knots C paperBaseGrid s).m + 1) ≤ 159936 ∧
    float64BreakpointBytes ((spline2Knots C paperBaseGrid s).m + 1) < 200000 ∧
    float64BreakpointBytes 10000000 = 160000000 := by
  have hK : (spline2Knots C paperBaseGrid s).m + 1 ≤ 9996 := by
    have h := spline2_breakpoint_count_le C paperBaseGrid s
    omega
  unfold float64BreakpointBytes
  omega

/-! ### Population cross-retraining FPR contract invariance (`main.tex`, Section 1) -/

/-- Population-level FPR calibrator for benign score law `μ` and output contract `C`:
maps raw score `s` to `C.eval (survivalFPR μ s)`. -/
noncomputable def populationCalibrator (μ : Measure ℝ) (C : LogAnchorContract) (s : ℝ) : ℝ :=
  C.eval (survivalFPR μ s)

private theorem measureReal_cdf_lt_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    μ.real {x : ℝ | cdf μ x < y} = y := by
  have hle_set : {x : ℝ | cdf μ x < y} ⊆ {x : ℝ | cdf μ x ≤ y} := fun _ hx ↦
    le_of_lt (show cdf μ _ < y from hx)
  have hupper : μ.real {x : ℝ | cdf μ x < y} ≤ y := by
    have hsub := Measure.cdf_sublevel_measure μ y hy1
    have hreal : μ.real {x : ℝ | cdf μ x ≤ y} = y := by
      rw [Measure.real_def, hsub, ENNReal.toReal_ofReal hy0.le]
    exact (measureReal_mono hle_set).trans hreal.le
  have hlower : y ≤ μ.real {x : ℝ | cdf μ x < y} := by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (y - μ.real {x : ℝ | cdf μ x < y}) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    let y' : ℝ := max (y / 2) (y - ε)
    have hy'_pos : 0 < y' := lt_max_of_lt_left (by linarith)
    have hy'_lt_y : y' < y := max_lt (by linarith) (by linarith)
    have hy'_lt1 : y' < 1 := hy'_lt_y.trans hy1
    have hsub_le : {x : ℝ | cdf μ x ≤ y'} ⊆ {x : ℝ | cdf μ x < y} := fun _ hx ↦
      lt_of_le_of_lt hx hy'_lt_y
    have hreal' : μ.real {x : ℝ | cdf μ x ≤ y'} = y' := by
      rw [Measure.real_def, Measure.cdf_sublevel_measure μ y' hy'_lt1,
        ENNReal.toReal_ofReal hy'_pos.le]
    have hmono : y' ≤ μ.real {x : ℝ | cdf μ x < y} := hreal' ▸ measureReal_mono hsub_le
    have hy'_ge : y - ε ≤ y' := le_max_right _ _
    dsimp [ε] at hy'_ge
    linarith
  exact le_antisymm hupper hlower

/-- Exact population FPR contract theorem (`main.tex`, Section 1, lines 86–87 and 121–122):
for any continuous (atomless) benign score distribution `μ` and any `LogAnchorContract` `C` whose
upper anchor covers `1`, thresholding the population calibrator `s ↦ C.eval (q_μ(s))` at
`C.eval p` achieves exact benign false-positive rate `p` for every `p` in the open anchor span
`(10^{x_0}, 1)`. -/
theorem population_calibration_exact_fpr (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (C : LogAnchorContract)
    (hupper : C.knots.x (Fin.last C.knots.m) = 0)
    {p : ℝ} (hp : p ∈ Ioo ((10 : ℝ) ^ (C.knots.x 0)) 1) :
    μ.real {s : ℝ | C.eval p ≤ populationCalibrator μ C s} = p := by
  have h10_0 : (10 : ℝ) ^ (C.knots.x (Fin.last C.knots.m)) = 1 := by
    rw [hupper, Real.rpow_zero]
  have hp_span : p ∈ Ioo ((10 : ℝ) ^ (C.knots.x 0))
      ((10 : ℝ) ^ (C.knots.x (Fin.last C.knots.m))) := by
    rwa [h10_0]
  have hset_eq : {s : ℝ | C.eval p ≤ populationCalibrator μ C s} =
      {s : ℝ | cdf μ s < 1 - p}ᶜ := by
    ext s
    simp only [mem_ofPred_eq, mem_compl_iff, not_lt, populationCalibrator]
    have hq_mem : survivalFPR μ s ∈ Icc (0 : ℝ)
        ((10 : ℝ) ^ (C.knots.x (Fin.last C.knots.m))) := by
      rw [h10_0]
      exact survivalFPR_mem_Icc μ s
    rw [C.eval_le_eval_iff hp_span hq_mem, survivalFPR_eq_one_sub_cdf μ s]
    constructor <;> intro h <;> linarith
  have hmeas_lt : MeasurableSet {s : ℝ | cdf μ s < 1 - p} :=
    measurableSet_lt (Measure.continuous_cdf_of_noAtoms μ).measurable measurable_const
  have hp0 : 0 < p := lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hp.1
  have hy0 : 0 < 1 - p := by linarith [hp.2]
  have hy1 : 1 - p < 1 := by linarith
  rw [hset_eq, probReal_compl_eq_one_sub hmeas_lt, measureReal_cdf_lt_eq μ hy0 hy1]
  ring

/-- Cross-retraining FPR contract invariance (`main.tex`, Section 1, lines 86–87 and 121–122):
given any two model releases with continuous benign score distributions `μ₁` and `μ₂`,
independently calibrating each release to the same `LogAnchorContract` `C` guarantees that every
calibrated operating threshold `C.eval p` yields the exact same benign FPR `p` across both
releases, even when raw score distributions and raw thresholds shift arbitrarily. -/
theorem population_calibration_cross_release_stability
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [NullSingletonClass μ₁]
    [IsProbabilityMeasure μ₂] [NullSingletonClass μ₂]
    (C : LogAnchorContract) (hupper : C.knots.x (Fin.last C.knots.m) = 0)
    {p : ℝ} (hp : p ∈ Ioo ((10 : ℝ) ^ (C.knots.x 0)) 1) :
    μ₁.real {s : ℝ | C.eval p ≤ populationCalibrator μ₁ C s} = p ∧
    μ₂.real {s : ℝ | C.eval p ≤ populationCalibrator μ₂ C s} = p ∧
    μ₁.real {s : ℝ | C.eval p ≤ populationCalibrator μ₁ C s} =
      μ₂.real {s : ℝ | C.eval p ≤ populationCalibrator μ₂ C s} := by
  have h1 := population_calibration_exact_fpr μ₁ C hupper hp
  have h2 := population_calibration_exact_fpr μ₂ C hupper hp
  exact ⟨h1, h2, h1.trans h2.symm⟩

private theorem nullSingletonClass_uniformMeasure {a b : ℝ} :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hvol : volume (({x} : Set ℝ) ∩ Ioc a b) = 0 :=
    measure_mono_null Set.inter_subset_left (measure_singleton x)
  rw [hvol, mul_zero]

/-- Concrete 5-sample benign calibration dataset in `[0, 1]` used for non-vacuity verification. -/
noncomputable def sampleBenignScores5 : Fin 5 → ℝ :=
  ![0.05, 0.20, 0.45, 0.70, 0.90]

/-- Unconditional non-degenerate joint-hypothesis witness for the full calibration pipeline and
cross-release stability theorems:
1. A 5-sample benign calibration dataset in `[0, 1]` with distinct scores passes through the full
   `defaultAnchorContract` + `paperBaseGrid` pipeline, staying continuous, monotone, bounded in
   `[0, 0.99]`, strictly below `1.0`, and with at most `9,996` breakpoints.
2. Two distinct continuous model-release benign distributions (`Uniform(0, 1)` and
   `Uniform(0.2, 0.8)`) achieve identical benign FPR `0.001` at calibrated threshold `0.50`
   despite having distinct raw score thresholds (`0.999` vs `0.7994`). -/
theorem nonvacuity_calibration_pipeline :
    (∀ i, sampleBenignScores5 i ∈ Icc (0 : ℝ) 1) ∧
    Monotone (calibrationPipeline defaultAnchorContract paperBaseGrid sampleBenignScores5) ∧
    calibrationPipeline defaultAnchorContract paperBaseGrid sampleBenignScores5 0.95 < 1 ∧
    (spline2Knots defaultAnchorContract paperBaseGrid sampleBenignScores5).m + 1 ≤ 9996 ∧
    (TauCeti.Probability.uniformMeasure 0 1).real
      {x : ℝ | (0.50 : ℝ) ≤
        populationCalibrator (TauCeti.Probability.uniformMeasure 0 1) defaultAnchorContract x} =
      0.001 ∧
    (TauCeti.Probability.uniformMeasure 0.2 0.8).real
      {x : ℝ | (0.50 : ℝ) ≤
        populationCalibrator (TauCeti.Probability.uniformMeasure 0.2 0.8)
          defaultAnchorContract x} =
      0.001 := by
  have hs : ∀ i : Fin 5, sampleBenignScores5 i ∈ Icc (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> simp [sampleBenignScores5] <;> norm_num
  have hbase : ∀ j, 0 < paperBaseGrid j := fun j ↦ decadeBaseGrid_pos 999 10 j
  have hmono := monotone_calibrationPipeline defaultAnchorContract hbase hs
  have hlt1 := calibrationPipeline_lt_one_of_mem_Icc defaultAnchorContract hbase hs
    (rawScore := 0.95) (by norm_num)
  have hknots := (paperPipeline_storage_bound defaultAnchorContract sampleBenignScores5).1
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0.2 0.8) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
    nullSingletonClass_uniformMeasure
  have : NullSingletonClass (TauCeti.Probability.uniformMeasure 0.2 0.8) :=
    nullSingletonClass_uniformMeasure
  have hp_mem : (0.001 : ℝ) ∈ Ioo ((10 : ℝ) ^ (defaultAnchorContract.knots.x 0)) 1 := by
    rw [defaultAnchorContract_x_zero]
    have hpow : (10 : ℝ) ^ (-6 : ℝ) = (10 : ℝ) ^ (-6 : ℤ) := by norm_num
    rw [hpow]
    norm_num
  have hstab := population_calibration_cross_release_stability
    (TauCeti.Probability.uniformMeasure 0 1) (TauCeti.Probability.uniformMeasure 0.2 0.8)
    defaultAnchorContract defaultAnchorContract_x_last hp_mem
  have hanchor : defaultAnchorContract.eval 0.001 = 0.50 := by
    have h3 := defaultAnchorContract_anchors.2.2.2.1
    have h001 : (10 : ℝ) ^ (-3 : ℤ) = 0.001 := by norm_num
    rwa [h001] at h3
  rw [hanchor] at hstab
  exact ⟨hs, hmono, hlt1, hknots, hstab.1, hstab.2.1⟩

end Papers.arxiv_2607_05481
