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

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.PointProcess.StationaryPalm.PalmMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Stochastic Geometry Model and Visible Landmark Count Localizability (`arXiv:2409.09525v1`)

This module formalizes the stochastic geometry framework of Sections II and III of
Haozhou Hu, Harpreet S. Dhillon, and R. Michael Buehrer, *"Foundations of Vision-Based
Localization: A New Approach to Localizability Analysis Using Stochastic Geometry"*
(`arXiv:2409.09525v1`):

- **Planar Poisson landmark process**: `PlanarPoint := EuclideanSpace ℝ (Fin 2)` equipped with
  homogeneous Poisson point process `landmarkPPP lam := poissonConfigMeasure lam volume`, mean
  visible landmark count `meanVisibleCount lam dv = lam * π * dv ^ 2`, and relative landmark
  pattern `landmarkPattern dv x ω` within visibility radius `dv`.
- **Slivnyak Palm conditioning, candidate-proportion identity, & two-location localizability**:
  conditional localizability probability `condLocalizabilityProb` (justified via
  `palmMeasure_landmarkPPP_eq`, stationarity `prob_not_overlap_eq_condLocalizabilityProb`, and
  the Campbell expected candidate-proportion identity
  `candidate_proportion_eq_condLocalizabilityProb`), two-location localizability
  `localizabilityProb` and non-localizability `nonLocalizabilityProb`, and equivalence between
  disjoint visibility disks (`2 * dv ≤ ‖x‖`) on a single Poisson process and two independent
  realizations (`localizabilityProbIndep`).
- **Section III (Number of Visible Landmarks)**: exact closed-form expression
  `localizabilityProb_count_eq` (`P_Loc = 1 - exp (-2 * m) * I_0 (2 * m)`) and universal upper
  bound `localizabilityProb_count_le` (`P_Loc ≤ 1 - exp (-2 * m)`).

## Main declarations

- `PlanarPoint`, `meanVisibleCount`, `landmarkPPP`, `landmarkPattern`: planar PPP model and
  visibility-disk relative landmark pattern.
- `measurable_shift_uncurry`: joint measurability of `(x, ω) ↦ ω.shift x` on
  `PlanarPoint × PointConfig PlanarPoint`.
- `palmMeasure_landmarkPPP_eq`, `prob_not_overlap_eq_condLocalizabilityProb`,
  `candidate_proportion_eq_condLocalizabilityProb`: Slivnyak's theorem, translation invariance of
  conditional localizability, and spatial candidate-proportion expectation formula.
- `condLocalizabilityProb`, `localizabilityProb`, `nonLocalizabilityProb`,
  `localizabilityProbIndep`, `nonLocalizabilityProbIndep`: localizability and non-localizability
  probabilities.
- `localizabilityProb_count_eq`, `localizabilityProbIndep_count_eq`,
  `localizabilityProb_count_le`, `localizabilityProb_le_one_sub_exp`: Section III count-based
  localizability formula and upper bound.

## Source correspondence

- `IEEE-2024_Final.tex` (`arXiv:2409.09525v1`):
  - Section II (`\label{sec:model_prob}`): `\label{eqdef:lmk-pattern}`, Eqs. (2)–(5),
    `\label{eqdef:Ploc}`, `\label{eqdef:nPloc}`, `\label{rem:localizability}`.
  - Section III (`\label{sec:num_lmk}`): `\label{lem1}`, `\label{lem1-lb}`,
    `\label{remark}`, `\label{ub}`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Pointwise Real Topology

namespace Papers.arxiv_2409_09525

/-! ### Planar Poisson Point Process and Landmark Patterns -/

/-- Ambient two-dimensional Euclidean plane `ℝ²` carrying landmark and target locations. -/
abbrev PlanarPoint : Type := EuclideanSpace ℝ (Fin 2)

/-- Homogeneous Poisson point process law on `PointConfig PlanarPoint` with intensity
`lam : ℝ≥0`. -/
def landmarkPPP (lam : ℝ≥0) : Measure (PointConfig PlanarPoint) :=
  poissonConfigMeasure lam (volume : Measure PlanarPoint)

/-- Defining equation for `landmarkPPP`. -/
theorem landmarkPPP_def (lam : ℝ≥0) :
    landmarkPPP lam = poissonConfigMeasure lam (volume : Measure PlanarPoint) := by
  unfold landmarkPPP
  rfl

instance instIsProbabilityMeasureLandmarkPPP (lam : ℝ≥0) :
    IsProbabilityMeasure (landmarkPPP lam) := by
  rw [landmarkPPP_def]
  infer_instance

/-- Mean number of visible landmarks `m = lam * π * dv ^ 2` inside a planar disk of radius
`dv`. -/
def meanVisibleCount (lam : ℝ≥0) (dv : ℝ) : ℝ :=
  (lam : ℝ) * π * dv ^ 2

/-- Defining equation for `meanVisibleCount`. -/
theorem meanVisibleCount_def (lam : ℝ≥0) (dv : ℝ) :
    meanVisibleCount lam dv = (lam : ℝ) * π * dv ^ 2 := by
  unfold meanVisibleCount
  rfl

/-- Nonnegativity of `meanVisibleCount`. -/
theorem meanVisibleCount_nonneg (lam : ℝ≥0) (dv : ℝ) : 0 ≤ meanVisibleCount lam dv := by
  rw [meanVisibleCount_def]
  positivity

/-- Positivity of `meanVisibleCount` for positive intensity `0 < lam` and positive visibility
radius `0 < dv`. -/
theorem meanVisibleCount_pos {lam : ℝ≥0} (hlam : 0 < lam) {dv : ℝ} (hdv : 0 < dv) :
    0 < meanVisibleCount lam dv := by
  rw [meanVisibleCount_def]
  positivity

/-- Nonnegative real version `mNN` of the mean visible landmark count `lam * π * dv ^ 2`. -/
def meanVisibleCountNN (lam : ℝ≥0) (dv : ℝ) : ℝ≥0 :=
  lam * Real.toNNReal (π * dv ^ 2)

/-- Coercion of `meanVisibleCountNN` to `ℝ` equals `meanVisibleCount`. -/
@[simp, grind =]
theorem coe_meanVisibleCountNN (lam : ℝ≥0) (dv : ℝ) :
    (meanVisibleCountNN lam dv : ℝ) = meanVisibleCount lam dv := by
  unfold meanVisibleCountNN
  rw [meanVisibleCount_def, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  ring

/-- Exact Lebesgue volume of the planar open ball `Metric.ball x dv`:
`volume (Metric.ball x dv) = ENNReal.ofReal (π * dv ^ 2)` for `0 ≤ dv`. -/
theorem volume_planarBall (x : PlanarPoint) {dv : ℝ} (hdv : 0 ≤ dv) :
    volume (Metric.ball x dv) = ENNReal.ofReal (π * dv ^ 2) := by
  rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hdv,
    ← ENNReal.ofReal_mul (pow_nonneg hdv 2), mul_comm (dv ^ 2) π]

/-- Real Lebesgue measure of `Metric.ball x dv` is `π * dv ^ 2` for `0 ≤ dv`. -/
theorem volume_real_planarBall (x : PlanarPoint) {dv : ℝ} (hdv : 0 ≤ dv) :
    volume.real (Metric.ball x dv) = π * dv ^ 2 := by
  rw [measureReal_def, volume_planarBall x hdv, ENNReal.toReal_ofReal (by positivity)]

/-- Expected intensity mass of `Metric.ball x dv` under `(lam : ℝ≥0∞) • volume` equals
`ENNReal.ofReal (meanVisibleCount lam dv)` for `0 ≤ dv`. -/
theorem smul_volume_planarBall (lam : ℝ≥0) (x : PlanarPoint) {dv : ℝ} (hdv : 0 ≤ dv) :
    ((lam : ℝ≥0∞) • (volume : Measure PlanarPoint)) (Metric.ball x dv) =
      ENNReal.ofReal (meanVisibleCount lam dv) := by
  rw [smul_apply, smul_eq_mul, volume_planarBall x hdv,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg lam),
    meanVisibleCount_def, mul_assoc]

/-- Coercion of `meanVisibleCountNN lam dv` to `ℝ≥0∞` matches the intensity measure of
`Metric.ball x dv` for `0 ≤ dv`. -/
theorem coe_meanVisibleCountNN_eq_smul_volume (lam : ℝ≥0) (x : PlanarPoint) {dv : ℝ}
    (hdv : 0 ≤ dv) :
    (meanVisibleCountNN lam dv : ℝ≥0∞) =
      ((lam : ℝ≥0∞) • (volume : Measure PlanarPoint)) (Metric.ball x dv) := by
  rw [smul_volume_planarBall lam x hdv, ← coe_meanVisibleCountNN, ENNReal.ofReal_coe_nnreal]

/-- The **landmark pattern** `g(x)` at target location `x : PlanarPoint` with visibility radius
`dv : ℝ` for configuration `ω : PointConfig PlanarPoint`: the finite set of relative locations
`y - x` for all landmarks `y ∈ ω.pts ∩ Metric.ball x dv`. -/
def landmarkPattern (dv : ℝ) (x : PlanarPoint) (ω : PointConfig PlanarPoint) :
    Finset PlanarPoint :=
  (ω.windowFinset (Metric.isBounded_ball (x := x) (r := dv))).image (· - x)

/-- Defining equation for `landmarkPattern`. -/
theorem landmarkPattern_def (dv : ℝ) (x : PlanarPoint) (ω : PointConfig PlanarPoint) :
    landmarkPattern dv x ω =
      (ω.windowFinset (Metric.isBounded_ball (x := x) (r := dv))).image (· - x) := by
  unfold landmarkPattern
  rfl

/-- Membership characterization for `landmarkPattern dv x ω`. -/
@[simp, grind =]
theorem mem_landmarkPattern {dv : ℝ} {x z : PlanarPoint} {ω : PointConfig PlanarPoint} :
    z ∈ landmarkPattern dv x ω ↔ z + x ∈ ω.pts ∧ ‖z‖ < dv := by
  rw [landmarkPattern_def, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [ω.mem_windowFinset Metric.isBounded_ball, Metric.mem_ball, dist_eq_norm] at hy
    simpa [sub_add_cancel] using hy
  · rintro ⟨hx, hnorm⟩
    refine ⟨z + x, ?_, add_sub_cancel_right z x⟩
    rw [ω.mem_windowFinset Metric.isBounded_ball, Metric.mem_ball, dist_eq_norm,
      add_sub_cancel_right]
    exact ⟨hx, hnorm⟩

/-- `landmarkPattern dv x ω` coincides with the window finset at the origin of the shifted
configuration `ω.shift x`. -/
theorem landmarkPattern_eq_windowFinset_shift (dv : ℝ) (x : PlanarPoint)
    (ω : PointConfig PlanarPoint) :
    landmarkPattern dv x ω =
      (ω.shift x).windowFinset (Metric.isBounded_ball (x := (0 : PlanarPoint)) (r := dv)) := by
  ext z
  simp only [mem_landmarkPattern, PointConfig.mem_windowFinset, PointConfig.mem_pts_shift,
    Metric.mem_ball, dist_zero_right]

/-- `landmarkPattern dv x ω` depends only on the windowed configuration
`ω.window (Metric.ball x dv)`. -/
theorem landmarkPattern_window_ball (dv : ℝ) (x : PlanarPoint) (ω : PointConfig PlanarPoint) :
    landmarkPattern dv x (ω.window (Metric.ball x dv)) = landmarkPattern dv x ω := by
  ext z
  simp only [mem_landmarkPattern, PointConfig.pts_window, mem_inter_iff, Metric.mem_ball,
    dist_eq_norm, add_sub_cancel_right]
  tauto

/-- Shifting a configuration by `x` maps `landmarkPattern dv x ω` to `landmarkPattern dv 0`. -/
theorem landmarkPattern_zero_shift (dv : ℝ) (x : PlanarPoint) (ω : PointConfig PlanarPoint) :
    landmarkPattern dv 0 (ω.shift x) = landmarkPattern dv x ω := by
  ext z
  simp only [mem_landmarkPattern, PointConfig.mem_pts_shift, add_zero]

/-- Finiteness of candidate locations near the origin `Metric.ball 0 (2 * dv)` in any point
configuration (`\label{rem:localizability}`). -/
theorem finite_pts_inter_near_origin (dv : ℝ) (ω : PointConfig PlanarPoint) :
    (ω.pts ∩ Metric.ball (0 : PlanarPoint) (2 * dv)).Finite :=
  ω.finite_inter Metric.isBounded_ball

/-- Joint Borel measurability of `(x, ω) ↦ ω.shift x` on `PlanarPoint × PointConfig PlanarPoint`.
-/
@[fun_prop]
theorem measurable_shift_uncurry :
    Measurable fun p : PlanarPoint × PointConfig PlanarPoint ↦ p.2.shift p.1 := by
  let E : ℕ → Set PlanarPoint := fun n ↦ Metric.ball (0 : PlanarPoint) ((n : ℝ) + 1)
  have hEm : ∀ n, MeasurableSet (E n) := fun _ ↦ measurableSet_ball
  have hEcov : ⋃ n, E n = univ := by
    ext y
    simp only [E, mem_iUnion, Metric.mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
    exact ⟨n, hn.trans (by linarith)⟩
  have hfin (ω : PointConfig PlanarPoint) (n : ℕ) : ω.toMeasure (E n) < ∞ := by
    have hf : (ω.pts ∩ E n).Finite := ω.finite_inter Metric.isBounded_ball
    rw [PointConfig.toMeasure_apply _ (hEm n), ← hf.cast_ncard_eq, ENat.toENNReal_coe]
    exact ENNReal.natCast_lt_top _
  have heq :
      (PointConfig.toMeasure ∘
          fun p : PlanarPoint × PointConfig PlanarPoint ↦ p.2.shift p.1) =
        (fun p : PlanarPoint × Measure PlanarPoint ↦
            {q : PlanarPoint × Measure PlanarPoint | ∀ n, q.2 (E n) < ∞}.indicator
              (fun q ↦ q.2.shift q.1) p) ∘
          Prod.map id PointConfig.toMeasure := by
    funext p
    have hmem : (p.1, p.2.toMeasure) ∈
        {q : PlanarPoint × Measure PlanarPoint | ∀ n, q.2 (E n) < ∞} := hfin p.2
    change (p.2.shift p.1).toMeasure =
      {q : PlanarPoint × Measure PlanarPoint | ∀ n, q.2 (E n) < ∞}.indicator
        (fun q ↦ q.2.shift q.1) (p.1, p.2.toMeasure)
    rw [PointConfig.toMeasure_shift, indicator_of_mem hmem]
  have hmeas :
      @Measurable (PlanarPoint × PointConfig PlanarPoint) (PointConfig PlanarPoint)
        inferInstance (MeasurableSpace.comap PointConfig.toMeasure inferInstance)
        (fun p ↦ p.2.shift p.1) := by
    rw [measurable_comap_iff, heq]
    exact (Measure.measurable_indicator_forall_lt_top_shift hEm hEcov).comp
      (measurable_id.prodMap PointConfig.measurable_toMeasure)
  rwa [← eq_comap_toMeasure_instMeasurableSpacePointConfig] at hmeas

/-- Number of visible landmarks `N(B_x) = |g(x)|` inside `Metric.ball x dv`. -/
def visibleCount (dv : ℝ) (x : PlanarPoint) (ω : PointConfig PlanarPoint) : ℕ :=
  (landmarkPattern dv x ω).card

/-- Defining equation for `visibleCount`. -/
theorem visibleCount_def (dv : ℝ) (x : PlanarPoint) (ω : PointConfig PlanarPoint) :
    visibleCount dv x ω = (landmarkPattern dv x ω).card := by
  unfold visibleCount
  rfl

/-- `visibleCount dv x ω` equals `windowCount (Metric.ball x dv) ω`. -/
@[simp, grind =]
theorem visibleCount_eq_windowCount (dv : ℝ) (x : PlanarPoint) (ω : PointConfig PlanarPoint) :
    visibleCount dv x ω = windowCount (Metric.ball x dv) ω := by
  rw [visibleCount_def, landmarkPattern_def,
    Finset.card_image_of_injective _ (sub_left_injective (b := x)),
    PointConfig.card_windowFinset_eq_ncard, windowCount_apply]

/-- `visibleCount dv x` is invariant under translation to the origin via `PointConfig.shift x`. -/
theorem visibleCount_zero_shift (dv : ℝ) (x : PlanarPoint) (ω : PointConfig PlanarPoint) :
    visibleCount dv 0 (ω.shift x) = visibleCount dv x ω := by
  rw [visibleCount_def, visibleCount_def, landmarkPattern_zero_shift]

/-- Measurability of `visibleCount dv x` on `PointConfig PlanarPoint`. -/
@[fun_prop]
theorem measurable_visibleCount (dv : ℝ) (x : PlanarPoint) :
    Measurable (visibleCount dv x) := by
  have heq : visibleCount dv x = windowCount (Metric.ball x dv) := by
    ext ω
    exact visibleCount_eq_windowCount dv x ω
  rw [heq]
  exact measurable_windowCount_of_isBounded Metric.isBounded_ball measurableSet_ball

/-- Distribution of `visibleCount dv x` under `landmarkPPP lam`: for `0 ≤ dv`, `visibleCount dv x`
has law `poissonMeasure (meanVisibleCountNN lam dv)`. -/
theorem hasLaw_visibleCount (lam : ℝ≥0) (x : PlanarPoint) {dv : ℝ} (hdv : 0 ≤ dv) :
    HasLaw (visibleCount dv x) (poissonMeasure (meanVisibleCountNN lam dv)) (landmarkPPP lam) := by
  have hprm : IsPoissonRandomMeasure (poissonConfigMeasure lam (volume : Measure PlanarPoint))
      PointConfig.toMeasure ((lam : ℝ≥0∞) • (volume : Measure PlanarPoint)) := by
    simpa [NNReal.smul_def] using
      isPoissonRandomMeasure_toMeasure_poissonConfigMeasure lam (volume : Measure PlanarPoint)
  have hfin : ((lam : ℝ≥0∞) • (volume : Measure PlanarPoint)) (Metric.ball x dv) < ∞ := by
    rw [smul_volume_planarBall lam x hdv]
    exact ENNReal.ofReal_lt_top
  have hfloor := hprm.hasLaw_natFloor measurableSet_ball hfin
  have hrate : (((lam : ℝ≥0∞) • (volume : Measure PlanarPoint)) (Metric.ball x dv)).toNNReal =
      meanVisibleCountNN lam dv := by
    rw [← coe_meanVisibleCountNN_eq_smul_volume lam x hdv, ENNReal.toNNReal_coe]
  rw [hrate] at hfloor
  rw [landmarkPPP_def]
  refine hfloor.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hfin_ball : (ω.pts ∩ Metric.ball x dv).Finite := ω.finite_inter Metric.isBounded_ball
  dsimp only
  rw [PointConfig.toMeasure_apply _ measurableSet_ball, ← hfin_ball.cast_ncard_eq,
    ENat.toENNReal_coe, ENNReal.toNNReal_natCast, Nat.floor_natCast, visibleCount_eq_windowCount,
    windowCount_apply]

/-- Point-mass probability `P[N(B_x) = k] = exp (-m) * m ^ k / k!` for `0 ≤ dv`. -/
theorem prob_visibleCount_eq (lam : ℝ≥0) (x : PlanarPoint) {dv : ℝ} (hdv : 0 ≤ dv) (k : ℕ) :
    (landmarkPPP lam).real {ω | visibleCount dv x ω = k} =
      Real.exp (-meanVisibleCount lam dv) * meanVisibleCount lam dv ^ k / (k.factorial : ℝ) := by
  have hlaw := hasLaw_visibleCount lam x hdv
  have hmeas : MeasurableSet ({k} : Set ℕ) := measurableSet_singleton k
  have hpre : visibleCount dv x ⁻¹' ({k} : Set ℕ) = {ω | visibleCount dv x ω = k} := rfl
  rw [measureReal_def, ← hpre, ← Measure.map_apply (measurable_visibleCount dv x) hmeas,
    hlaw.map_eq, ← measureReal_def, poissonMeasure_real_singleton, coe_meanVisibleCountNN]

private lemma pairwise_disjoint_ball_pair {dv : ℝ} {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    Pairwise (Disjoint on fun i : Fin 2 ↦
      if i = 0 then Metric.ball (0 : PlanarPoint) dv else Metric.ball x dv) := by
  have hdisj : Disjoint (Metric.ball (0 : PlanarPoint) dv) (Metric.ball x dv) := by
    apply Metric.ball_disjoint_ball
    rw [dist_zero_left]
    linarith
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact absurd rfl hij
    · exact hdisj
  · fin_cases j
    · exact hdisj.symm
    · exact absurd rfl hij

private lemma measurableSet_ball_pair (dv : ℝ) (x : PlanarPoint) (i : Fin 2) :
    MeasurableSet (if i = 0 then Metric.ball (0 : PlanarPoint) dv else Metric.ball x dv) := by
  fin_cases i
  · exact measurableSet_ball
  · exact measurableSet_ball

/-- When `2 * dv ≤ ‖x‖`, the visibility balls `Metric.ball 0 dv` and `Metric.ball x dv` are
disjoint, so `visibleCount dv 0` and `visibleCount dv x` are independent under a single
`landmarkPPP lam`. -/
theorem indepFun_visibleCount_of_two_mul_le_norm (lam : ℝ≥0) {dv : ℝ} {x : PlanarPoint}
    (hx : 2 * dv ≤ ‖x‖) :
    IndepFun (visibleCount dv 0) (visibleCount dv x) (landmarkPPP lam) := by
  have hind := (iIndepFun_window_poissonConfigMeasure lam (volume : Measure PlanarPoint)
    (measurableSet_ball_pair dv x) (pairwise_disjoint_ball_pair hx)).indepFun
    (by decide : (0 : Fin 2) ≠ 1)
  have hcomp : IndepFun
      ((fun ω : PointConfig PlanarPoint ↦ visibleCount dv 0 ω) ∘
        PointConfig.window (Metric.ball 0 dv))
      ((fun ω : PointConfig PlanarPoint ↦ visibleCount dv x ω) ∘
        PointConfig.window (Metric.ball x dv))
      (landmarkPPP lam) := by
    rw [landmarkPPP_def]
    exact hind.comp (measurable_visibleCount dv 0) (measurable_visibleCount dv x)
  refine hcomp.congr ?_ ?_
  · exact Filter.Eventually.of_forall fun ω ↦ by
      simp only [Function.comp_apply, visibleCount_def, landmarkPattern_window_ball]
  · exact Filter.Eventually.of_forall fun ω ↦ by
      simp only [Function.comp_apply, visibleCount_def, landmarkPattern_window_ball]

/-! ### Stationarity, Slivnyak's Theorem, and General Localizability Probabilities -/

/-- Stationarity of `landmarkPPP lam`: shifting configurations by `v` preserves `landmarkPPP lam`.
-/
theorem map_shift_landmarkPPP (lam : ℝ≥0) (v : PlanarPoint) :
    (landmarkPPP lam).map (PointConfig.shift v) = landmarkPPP lam := by
  have hstat := isStationaryConfigLaw_poissonConfigMeasure_volume 2 lam
  rw [isStationaryConfigLaw_iff] at hstat
  rw [landmarkPPP_def]
  exact hstat v

/-- Windowed-ball stationarity: `ω.window (Metric.ball x dv)` pushed forward by `shift x` has the
same distribution under `landmarkPPP lam` as `ω.window (Metric.ball 0 dv)`. -/
theorem map_shift_window_ball_landmarkPPP (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint) :
    (landmarkPPP lam).map (fun ω ↦ (ω.window (Metric.ball x dv)).shift x) =
      (landmarkPPP lam).map (PointConfig.window (Metric.ball (0 : PlanarPoint) dv)) := by
  have hmeas_win : Measurable (PointConfig.window (Metric.ball (0 : PlanarPoint) dv)) :=
    measurable_window_of_measurableSet measurableSet_ball
  have hmeas_sh :
      Measurable (PointConfig.shift x : PointConfig PlanarPoint → PointConfig PlanarPoint) :=
    PointConfig.measurable_shift x
  have hball_eq : ((-x) +ᵥ Metric.ball x dv : Set PlanarPoint) = Metric.ball 0 dv := by
    ext z
    simp only [Set.mem_vadd_set, vadd_eq_add, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [add_comm (-x) y, sub_eq_add_neg] using hy
    · intro hz
      refine ⟨x + z, by simpa [add_sub_cancel_left] using hz, by abel⟩
  have hcomp : (fun ω : PointConfig PlanarPoint ↦ (ω.window (Metric.ball x dv)).shift x) =
      PointConfig.window (Metric.ball (0 : PlanarPoint) dv) ∘ PointConfig.shift x := by
    ext ω z
    simp only [Function.comp_apply, PointConfig.shift_window, hball_eq]
  rw [hcomp, ← Measure.map_map hmeas_win hmeas_sh, map_shift_landmarkPPP]

/-- **Slivnyak's theorem** for the homogeneous planar Poisson process `landmarkPPP lam`:
for any measurable set `B ⊆ PlanarPoint` with `0 < volume B < ∞` (such as `Metric.ball 0 dv` for
`0 < dv`), the Matthes–Mecke Palm measure of `(landmarkPPP lam).map PointConfig.toMeasure` on `B`
equals `lam` times the pushforward of `((lam : ℝ≥0∞) • volume).poissonLaw` under adding a point
at the origin `0`. -/
theorem palmMeasure_landmarkPPP_eq (lam : ℝ≥0) {B : Set PlanarPoint} (hBm : MeasurableSet B)
    (hB0 : 0 < volume B) (hBtop : volume B ≠ ∞) :
    palmMeasure ((landmarkPPP lam).map PointConfig.toMeasure) id volume B =
      (lam : ℝ≥0∞) • (((lam : ℝ≥0∞) • (volume : Measure PlanarPoint)).poissonLaw.map
        (fun ν ↦ ν + Measure.dirac 0)) := by
  have hprm : IsPoissonRandomMeasure ((landmarkPPP lam).map PointConfig.toMeasure) id
      ((lam : ℝ≥0∞) • (volume : Measure PlanarPoint)) := by
    rw [landmarkPPP_def, map_toMeasure_poissonConfigMeasure]
    simpa [NNReal.smul_def] using
      isPoissonRandomMeasure_poissonLaw (lam • (volume : Measure PlanarPoint))
  exact hprm.palmMeasure_smul_eq hBm hB0 hBtop

/-- **Conditional localizability probability** `P_{C, Loc}` given a target signature `f₀`:
the probability under `landmarkPPP lam` that the noisy measurement set at the origin does not
overlap with the noisy measurement set associated to `f₀`. -/
def condLocalizabilityProb {α : Type*} (lam : ℝ≥0) (dv : ℝ)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) (f₀ : α) : ℝ :=
  (landmarkPPP lam).real {ω | ¬ overlap (meas (landmarkPattern dv 0 ω)) f₀}

/-- Defining equation for `condLocalizabilityProb`. -/
theorem condLocalizabilityProb_def {α : Type*} (lam : ℝ≥0) (dv : ℝ)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) (f₀ : α) :
    condLocalizabilityProb lam dv meas overlap f₀ =
      (landmarkPPP lam).real {ω | ¬ overlap (meas (landmarkPattern dv 0 ω)) f₀} := by
  unfold condLocalizabilityProb
  rfl

/-- **Stationarity of conditional localizability** (Section II-C, Eqs. (3) and (5)): for every
location `x₀ : PlanarPoint`, the probability under `landmarkPPP lam` that the measurement at `x₀`
does not overlap `f₀` equals `condLocalizabilityProb lam dv meas overlap f₀`. -/
theorem prob_not_overlap_eq_condLocalizabilityProb {α : Type*} (lam : ℝ≥0) (dv : ℝ)
    (x₀ : PlanarPoint) (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) (f₀ : α)
    (hm : MeasurableSet
      {ω : PointConfig PlanarPoint | overlap (meas (landmarkPattern dv 0 ω)) f₀}) :
    (landmarkPPP lam).real {ω | ¬ overlap (meas (landmarkPattern dv x₀ ω)) f₀} =
      condLocalizabilityProb lam dv meas overlap f₀ := by
  have hm_not :
      MeasurableSet {ω : PointConfig PlanarPoint | ¬ overlap (meas (landmarkPattern dv 0 ω)) f₀} :=
    hm.compl
  have hpre :
      PointConfig.shift x₀ ⁻¹' {ω | ¬ overlap (meas (landmarkPattern dv 0 ω)) f₀} =
        {ω | ¬ overlap (meas (landmarkPattern dv x₀ ω)) f₀} := by
    ext ω
    simp [landmarkPattern_zero_shift]
  rw [condLocalizabilityProb_def, measureReal_def, measureReal_def, ← hpre,
    ← Measure.map_apply (PointConfig.measurable_shift x₀) hm_not, map_shift_landmarkPPP]

/-- **Campbell–Palm spatial candidate-proportion identity** (Section II-C, Eq. (4)): for an
independent candidate-location PPP `landmarkPPP lam_cand` (`0 < lam_cand`) and any bounded
measurable region `B ⊆ PlanarPoint` with `0 < volume B`, the normalized expected count of candidate
points `x ∈ Ψ ∩ B` whose landmark measurement does not overlap `f₀` equals
`condLocalizabilityProb lam dv meas overlap f₀`. -/
theorem candidate_proportion_eq_condLocalizabilityProb {α : Type*} (lam : ℝ≥0)
    {lam_cand : ℝ≥0} (hlam_cand : 0 < lam_cand) (dv : ℝ)
    {B : Set PlanarPoint} (hBb : Bornology.IsBounded B) (hBm : MeasurableSet B)
    (hB0 : 0 < volume B) (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) (f₀ : α)
    [DecidablePred fun f ↦ overlap f f₀]
    (hm : MeasurableSet
      {ω : PointConfig PlanarPoint | overlap (meas (landmarkPattern dv 0 ω)) f₀}) :
    (1 / ((lam_cand : ℝ) * volume.real B)) *
        ∫ p : PointConfig PlanarPoint × PointConfig PlanarPoint,
          (((p.2.windowFinset hBb).filter
            (fun x ↦ ¬ overlap (meas (landmarkPattern dv x p.1)) f₀)).card : ℝ)
          ∂((landmarkPPP lam).prod (landmarkPPP lam_cand)) =
      condLocalizabilityProb lam dv meas overlap f₀ := by
  have hBtop : volume B < ∞ := hBb.measure_lt_top
  let S : Set (PlanarPoint × PointConfig PlanarPoint) :=
    {q | ¬ overlap (meas (landmarkPattern dv q.1 q.2)) f₀}
  have hSm : MeasurableSet S := by
    have hpre : (fun q : PlanarPoint × PointConfig PlanarPoint ↦ q.2.shift q.1) ⁻¹'
        {ω : PointConfig PlanarPoint | ¬ overlap (meas (landmarkPattern dv 0 ω)) f₀} = S := by
      ext ⟨x, ω⟩
      simp [S, landmarkPattern_zero_shift]
    rw [← hpre]
    exact hm.compl.preimage measurable_shift_uncurry
  let cnt : PointConfig PlanarPoint × PointConfig PlanarPoint → ℕ := fun p ↦
    ((p.2.windowFinset hBb).filter
      (fun x ↦ ¬ overlap (meas (landmarkPattern dv x p.1)) f₀)).card
  have hcnt_enn (p : PointConfig PlanarPoint × PointConfig PlanarPoint) :
      (cnt p : ℝ≥0∞) = ∫⁻ x, (B ∩ {x | (x, p.1) ∈ S}).indicator 1 x ∂p.2.toMeasure := by
    have hm_sec : MeasurableSet (B ∩ {x | (x, p.1) ∈ S}) :=
      hBm.inter (measurable_prodMk_right hSm)
    rw [lintegral_indicator_one hm_sec, PointConfig.toMeasure_apply _ hm_sec]
    have hset : p.2.pts ∩ (B ∩ {x | (x, p.1) ∈ S}) =
        (((p.2.windowFinset hBb).filter
          (fun x ↦ ¬ overlap (meas (landmarkPattern dv x p.1)) f₀) : Finset PlanarPoint) :
            Set PlanarPoint) := by
      ext x
      simp [S, PointConfig.mem_windowFinset]
      tauto
    rw [hset, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  have hcnt_meas : Measurable fun p ↦ (cnt p : ℝ≥0∞) := by
    let g : PointConfig PlanarPoint × PlanarPoint × Measure PlanarPoint → ℝ≥0∞ :=
      fun r ↦ B.indicator 1 r.2.1 * S.indicator 1 (r.2.1, r.1)
    have hg : Measurable g :=
      ((measurable_one.indicator hBm).comp (measurable_fst.comp measurable_snd)).mul
        ((measurable_one.indicator hSm).comp
          ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
    have htr := Measure.measurable_indicator_lt_top_setLIntegral_param
      (α := PointConfig PlanarPoint) hBm hg
    have heq : (fun p : PointConfig PlanarPoint × PointConfig PlanarPoint ↦ (cnt p : ℝ≥0∞)) =
        fun p ↦
          {q : PointConfig PlanarPoint × Measure PlanarPoint | q.2 B < ∞}.indicator
            (fun q ↦ ∫⁻ x in B, g (q.1, x, q.2) ∂q.2) (p.1, p.2.toMeasure) := by
      ext p
      have hfin_B : p.2.toMeasure B < ∞ := by
        have hf : (p.2.pts ∩ B).Finite := p.2.finite_inter hBb
        rw [PointConfig.toMeasure_apply _ hBm, ← hf.cast_ncard_eq, ENat.toENNReal_coe]
        exact ENNReal.natCast_lt_top _
      have hmem : (p.1, p.2.toMeasure) ∈
          {q : PointConfig PlanarPoint × Measure PlanarPoint | q.2 B < ∞} := hfin_B
      rw [indicator_of_mem hmem, hcnt_enn p, ← lintegral_indicator hBm]
      refine lintegral_congr fun x ↦ ?_
      by_cases hxB : x ∈ B
      · by_cases hxS : (x, p.1) ∈ S
        · simp [g, hxB, hxS]
        · simp [g, hxB, hxS]
      · simp [g, hxB]
    rw [heq]
    exact htr.comp (measurable_fst.prodMk (PointConfig.measurable_toMeasure.comp measurable_snd))
  have hprm : IsPoissonRandomMeasure (landmarkPPP lam_cand) PointConfig.toMeasure
      ((lam_cand : ℝ≥0∞) • (volume : Measure PlanarPoint)) := by
    rw [landmarkPPP_def]
    simpa [NNReal.smul_def] using
      isPoissonRandomMeasure_toMeasure_poissonConfigMeasure lam_cand (volume : Measure PlanarPoint)
  have hlin : ∫⁻ p, (cnt p : ℝ≥0∞) ∂((landmarkPPP lam).prod (landmarkPPP lam_cand)) =
      (lam_cand : ℝ≥0∞) * volume B *
        ENNReal.ofReal (condLocalizabilityProb lam dv meas overlap f₀) := by
    rw [lintegral_prod _ hcnt_meas.aemeasurable]
    have hinner (ω : PointConfig PlanarPoint) :
        ∫⁻ ψ, (cnt (ω, ψ) : ℝ≥0∞) ∂(landmarkPPP lam_cand) =
          (lam_cand : ℝ≥0∞) *
            ∫⁻ x in B, S.indicator 1 (x, ω) ∂(volume : Measure PlanarPoint) := by
      simp_rw [hcnt_enn]
      have hm_sec : MeasurableSet (B ∩ {x | (x, ω) ∈ S}) :=
        hBm.inter (measurable_prodMk_right hSm)
      rw [hprm.lintegral_lintegral_eq (measurable_one.indicator hm_sec),
        lintegral_indicator_one hm_sec, smul_apply, smul_eq_mul]
      congr 1
      rw [← lintegral_indicator_one hm_sec, ← lintegral_indicator hBm]
      refine lintegral_congr fun x ↦ ?_
      by_cases hxB : x ∈ B
      · by_cases hxS : (x, ω) ∈ S
        · simp [hxB, hxS]
        · simp [hxB, hxS]
      · simp [hxB]
    simp_rw [hinner]
    have hmeas_B : Measurable fun q : PointConfig PlanarPoint × PlanarPoint ↦
        S.indicator (1 : PlanarPoint × PointConfig PlanarPoint → ℝ≥0∞) (q.2, q.1) :=
      (measurable_one.indicator hSm).comp (measurable_snd.prodMk measurable_fst)
    rw [lintegral_const_mul _ hmeas_B.lintegral_prod_right',
      lintegral_lintegral_swap hmeas_B.aemeasurable]
    have hx_eval (x : PlanarPoint) :
        ∫⁻ ω, S.indicator 1 (x, ω) ∂(landmarkPPP lam) =
          ENNReal.ofReal (condLocalizabilityProb lam dv meas overlap f₀) := by
      have hm_x : MeasurableSet {ω | (x, ω) ∈ S} := measurable_prodMk_left hSm
      have h1 : (fun ω ↦ S.indicator (1 : PlanarPoint × PointConfig PlanarPoint → ℝ≥0∞) (x, ω)) =
          {ω | (x, ω) ∈ S}.indicator 1 := by
        ext ω
        by_cases hω : (x, ω) ∈ S
        · simp [hω]
        · simp [hω]
      rw [h1, lintegral_indicator_one hm_x, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
        ← measureReal_def]
      exact congrArg ENNReal.ofReal
        (prob_not_overlap_eq_condLocalizabilityProb lam dv x meas overlap f₀ hm)
    simp_rw [hx_eval, setLIntegral_const]
    ring
  have hreal_meas : Measurable fun p ↦ (cnt p : ℝ) := by
    have heq_toReal : (fun p ↦ (cnt p : ℝ)) = fun p ↦ ((cnt p : ℝ≥0∞)).toReal := by
      ext p
      simp
    rw [heq_toReal]
    exact hcnt_meas.ennreal_toReal
  have hint_eq : ∫ p, (cnt p : ℝ) ∂((landmarkPPP lam).prod (landmarkPPP lam_cand)) =
      (lam_cand : ℝ) * volume.real B * condLocalizabilityProb lam dv meas overlap f₀ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
        hreal_meas.aestronglyMeasurable]
    have hofReal : (fun p ↦ ENNReal.ofReal (cnt p : ℝ)) = fun p ↦ (cnt p : ℝ≥0∞) := by
      ext p
      simp
    have hc_nn : 0 ≤ condLocalizabilityProb lam dv meas overlap f₀ := by
      rw [condLocalizabilityProb_def]
      exact measureReal_nonneg
    rw [hofReal, hlin, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ← measureReal_def, ENNReal.toReal_ofReal hc_nn]
  have hvol_pos : 0 < volume.real B :=
    ENNReal.toReal_pos hB0.ne' hBtop.ne
  have hden_ne : (lam_cand : ℝ) * volume.real B ≠ 0 := by
    have hlc : (0 : ℝ) < lam_cand := NNReal.coe_pos.mpr hlam_cand
    positivity
  change (1 / ((lam_cand : ℝ) * volume.real B)) *
      ∫ p, (cnt p : ℝ) ∂((landmarkPPP lam).prod (landmarkPPP lam_cand)) = _
  rw [hint_eq]
  field_simp [hden_ne]

/-- **Localizability probability** `P_Loc` under a single homogeneous Poisson point process
`landmarkPPP lam` between the origin `0` and candidate location `x : PlanarPoint`. -/
def localizabilityProb {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) : ℝ :=
  (landmarkPPP lam).real {ω | ¬ overlap (meas (landmarkPattern dv 0 ω))
    (meas (landmarkPattern dv x ω))}

/-- Defining equation for `localizabilityProb`. -/
theorem localizabilityProb_def {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) :
    localizabilityProb lam dv x meas overlap =
      (landmarkPPP lam).real {ω | ¬ overlap (meas (landmarkPattern dv 0 ω))
        (meas (landmarkPattern dv x ω))} := by
  unfold localizabilityProb
  rfl

/-- **Non-localizability probability** `P_{N-Loc}` under a single homogeneous Poisson point process
`landmarkPPP lam` between the origin `0` and candidate location `x : PlanarPoint`. -/
def nonLocalizabilityProb {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) : ℝ :=
  (landmarkPPP lam).real {ω | overlap (meas (landmarkPattern dv 0 ω))
    (meas (landmarkPattern dv x ω))}

/-- Defining equation for `nonLocalizabilityProb`. -/
theorem nonLocalizabilityProb_def {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) :
    nonLocalizabilityProb lam dv x meas overlap =
      (landmarkPPP lam).real {ω | overlap (meas (landmarkPattern dv 0 ω))
        (meas (landmarkPattern dv x ω))} := by
  unfold nonLocalizabilityProb
  rfl

/-- Nonnegativity of `localizabilityProb`. -/
theorem localizabilityProb_nonneg {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) :
    0 ≤ localizabilityProb lam dv x meas overlap := by
  rw [localizabilityProb_def]
  exact measureReal_nonneg

/-- Upper bound `localizabilityProb ≤ 1`. -/
theorem localizabilityProb_le_one {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) :
    localizabilityProb lam dv x meas overlap ≤ 1 := by
  rw [localizabilityProb_def]
  exact measureReal_le_one

/-- Measurability of `x ↦ localizabilityProb lam dv x meas overlap` whenever the product overlap
event at the origin is measurable. -/
theorem measurable_localizabilityProb {α : Type*} (lam : ℝ≥0) (dv : ℝ)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop)
    (hm : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))}) :
    Measurable fun x : PlanarPoint ↦ localizabilityProb lam dv x meas overlap := by
  let E : Set (PlanarPoint × PointConfig PlanarPoint) :=
    (fun q : PlanarPoint × PointConfig PlanarPoint ↦ (q.2, q.2.shift q.1)) ⁻¹'
      {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
        ¬ overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))}
  have hEm : MeasurableSet E :=
    hm.compl.preimage (measurable_snd.prodMk measurable_shift_uncurry)
  have hmeas_enn : Measurable fun x : PlanarPoint ↦
      (landmarkPPP lam) {ω | ¬ overlap (meas (landmarkPattern dv 0 ω))
        (meas (landmarkPattern dv x ω))} := by
    have h := Measurable.lintegral_prod_right' (ν := landmarkPPP lam)
      (measurable_one.indicator hEm)
    convert h using 1
    ext x
    have hsec : Prod.mk x ⁻¹' E =
        {ω | ¬ overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv x ω))} := by
      ext ω
      simp [E, landmarkPattern_zero_shift]
    rw [← hsec]
    exact (lintegral_indicator_one (measurable_prodMk_left hEm)).symm
  exact hmeas_enn.ennreal_toReal

/-- Complementary relation `P_Loc = 1 - P_{N-Loc}` whenever the overlap event is measurable. -/
theorem localizabilityProb_eq_one_sub_nonLocalizabilityProb {α : Type*} (lam : ℝ≥0) (dv : ℝ)
    (x : PlanarPoint) (meas : Finset PlanarPoint → α) (overlap : α → α → Prop)
    (hm : MeasurableSet {ω : PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv x ω))}) :
    localizabilityProb lam dv x meas overlap =
      1 - nonLocalizabilityProb lam dv x meas overlap := by
  rw [localizabilityProb, nonLocalizabilityProb, measureReal_def, measureReal_def]
  have hcompl : {ω : PointConfig PlanarPoint |
      ¬ overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv x ω))} =
      {ω : PointConfig PlanarPoint |
        overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv x ω))}ᶜ := by
    ext ω
    simp
  rw [hcompl, prob_compl_eq_one_sub hm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- Two-independent-realizations localizability probability `P_Loc` evaluated on independent
landmark realizations `(landmarkPPP lam).prod (landmarkPPP lam)` at `0` and `x`. -/
def localizabilityProbIndep {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) : ℝ :=
  ((landmarkPPP lam).prod (landmarkPPP lam)).real
    {p | ¬ overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))}

/-- Defining equation for `localizabilityProbIndep`. -/
theorem localizabilityProbIndep_def {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) :
    localizabilityProbIndep lam dv x meas overlap =
      ((landmarkPPP lam).prod (landmarkPPP lam)).real
        {p | ¬ overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))} := by
  unfold localizabilityProbIndep
  rfl

/-- Two-independent-realizations non-localizability probability `P_{N-Loc}`. -/
def nonLocalizabilityProbIndep {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) : ℝ :=
  ((landmarkPPP lam).prod (landmarkPPP lam)).real
    {p | overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))}

/-- Defining equation for `nonLocalizabilityProbIndep`. -/
theorem nonLocalizabilityProbIndep_def {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop) :
    nonLocalizabilityProbIndep lam dv x meas overlap =
      ((landmarkPPP lam).prod (landmarkPPP lam)).real
        {p | overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))} := by
  unfold nonLocalizabilityProbIndep
  rfl

/-- Complementary relation `P_Loc = 1 - P_{N-Loc}` for two independent realizations. -/
theorem localizabilityProbIndep_eq_one_sub {α : Type*} (lam : ℝ≥0) (dv : ℝ)
    (x : PlanarPoint) (meas : Finset PlanarPoint → α) (overlap : α → α → Prop)
    (hm : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))}) :
    localizabilityProbIndep lam dv x meas overlap =
      1 - nonLocalizabilityProbIndep lam dv x meas overlap := by
  rw [localizabilityProbIndep, nonLocalizabilityProbIndep, measureReal_def, measureReal_def]
  have hcompl : {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      ¬ overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))} =
      {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
        overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))}ᶜ := by
    ext p
    simp
  rw [hcompl, prob_compl_eq_one_sub hm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- When `2 * dv ≤ ‖x‖`, the single-PPP localizability probability equals the
two-independent-realizations localizability probability. -/
theorem localizabilityProb_eq_localizabilityProbIndep {α : Type*} (lam : ℝ≥0) {dv : ℝ}
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) (meas : Finset PlanarPoint → α)
    (overlap : α → α → Prop)
    (hm : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))}) :
    localizabilityProb lam dv x meas overlap =
      localizabilityProbIndep lam dv x meas overlap := by
  have hind := (iIndepFun_window_poissonConfigMeasure lam (volume : Measure PlanarPoint)
    (measurableSet_ball_pair dv x) (pairwise_disjoint_ball_pair hx)).indepFun
    (by decide : (0 : Fin 2) ≠ 1)
  have hm0 : Measurable (PointConfig.window (Metric.ball (0 : PlanarPoint) dv)) :=
    measurable_window_of_measurableSet measurableSet_ball
  have hmx : Measurable (PointConfig.window (Metric.ball x dv)) :=
    measurable_window_of_measurableSet measurableSet_ball
  have hmap_prod :
      (landmarkPPP lam).map (fun ω ↦ (ω.window (Metric.ball 0 dv), ω.window (Metric.ball x dv))) =
        ((landmarkPPP lam).map (PointConfig.window (Metric.ball 0 dv))).prod
          ((landmarkPPP lam).map (PointConfig.window (Metric.ball x dv))) :=
    hind.map_prod_eq_prod_map_map hm0.aemeasurable hmx.aemeasurable
  let S : Set (PointConfig PlanarPoint × PointConfig PlanarPoint) :=
    {p | ¬ overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))}
  have hS : MeasurableSet S := hm.compl
  have hpre1 : (fun ω ↦ (ω.window (Metric.ball 0 dv), ω.window (Metric.ball x dv))) ⁻¹' S =
      {ω | ¬ overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv x ω))} := by
    ext ω
    simp [S, landmarkPattern_window_ball]
  have hpre2 : (Prod.map (PointConfig.window (Metric.ball (0 : PlanarPoint) dv))
      (PointConfig.window (Metric.ball x dv))) ⁻¹' S = S := by
    ext p
    simp [S, landmarkPattern_window_ball]
  have hprod_map :
      ((landmarkPPP lam).prod (landmarkPPP lam)).map
          (Prod.map (PointConfig.window (Metric.ball 0 dv))
            (PointConfig.window (Metric.ball x dv))) =
        ((landmarkPPP lam).map (PointConfig.window (Metric.ball 0 dv))).prod
          ((landmarkPPP lam).map (PointConfig.window (Metric.ball x dv))) :=
    (Measure.map_prod_map (landmarkPPP lam) (landmarkPPP lam) hm0 hmx).symm
  have hLHS : landmarkPPP lam
      {ω | ¬ overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv x ω))} =
      (((landmarkPPP lam).map (PointConfig.window (Metric.ball 0 dv))).prod
        ((landmarkPPP lam).map (PointConfig.window (Metric.ball x dv)))) S := by
    rw [← hpre1, ← Measure.map_apply (hm0.prodMk hmx) hS, hmap_prod]
  have hRHS : ((landmarkPPP lam).prod (landmarkPPP lam)) S =
      (((landmarkPPP lam).map (PointConfig.window (Metric.ball 0 dv))).prod
        ((landmarkPPP lam).map (PointConfig.window (Metric.ball x dv)))) S := by
    rw [← hprod_map, Measure.map_apply (hm0.prodMap hmx) hS, hpre2]
  rw [localizabilityProb, localizabilityProbIndep, measureReal_def, measureReal_def, hLHS, ← hRHS]

/-- Same equivalence for `nonLocalizabilityProb` when `2 * dv ≤ ‖x‖`. -/
theorem nonLocalizabilityProb_eq_nonLocalizabilityProbIndep {α : Type*} (lam : ℝ≥0) {dv : ℝ}
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) (meas : Finset PlanarPoint → α)
    (overlap : α → α → Prop)
    (hm : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))}) :
    nonLocalizabilityProb lam dv x meas overlap =
      nonLocalizabilityProbIndep lam dv x meas overlap := by
  have hm1 : MeasurableSet {ω : PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv x ω))} :=
    hm.preimage (measurable_id.prodMk measurable_id)
  have h1 := localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x meas overlap hm1
  have h2 := localizabilityProbIndep_eq_one_sub lam dv x meas overlap hm
  have h3 := localizabilityProb_eq_localizabilityProbIndep lam hx meas overlap hm
  linarith

/-- Translation invariance of `nonLocalizabilityProbIndep`: replacing `landmarkPattern dv x p.2`
by `landmarkPattern dv 0 p.2` leaves `nonLocalizabilityProbIndep` unchanged. -/
theorem nonLocalizabilityProbIndep_eq_origin {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop)
    (hm : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))}) :
    nonLocalizabilityProbIndep lam dv x meas overlap =
      ((landmarkPPP lam).prod (landmarkPPP lam)).real
        {p | overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))} := by
  have hmap : ((landmarkPPP lam).prod (landmarkPPP lam)).map
      (Prod.map id (PointConfig.shift x)) = (landmarkPPP lam).prod (landmarkPPP lam) := by
    rw [← Measure.map_prod_map _ _ measurable_id (PointConfig.measurable_shift x),
      Measure.map_id, map_shift_landmarkPPP]
  have hpre : (Prod.map id (PointConfig.shift x)) ⁻¹'
      {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
        overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))} =
      {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
        overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))} := by
    ext ⟨ω₁, ω₂⟩
    simp [landmarkPattern_zero_shift]
  rw [nonLocalizabilityProbIndep, measureReal_def, ← hpre,
    ← Measure.map_apply (measurable_id.prodMap (PointConfig.measurable_shift x)) hm, hmap,
    ← measureReal_def]

/-- Translation invariance of `localizabilityProbIndep`: `localizabilityProbIndep lam dv x` equals
`localizabilityProbIndep lam dv 0`. -/
theorem localizabilityProbIndep_eq_origin {α : Type*} (lam : ℝ≥0) (dv : ℝ) (x : PlanarPoint)
    (meas : Finset PlanarPoint → α) (overlap : α → α → Prop)
    (hm : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))}) :
    localizabilityProbIndep lam dv x meas overlap =
      localizabilityProbIndep lam dv 0 meas overlap := by
  have hm_x : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))} := by
    have hpre : (Prod.map id (PointConfig.shift x)) ⁻¹'
        {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
          overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv 0 p.2))} =
        {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
          overlap (meas (landmarkPattern dv 0 p.1)) (meas (landmarkPattern dv x p.2))} := by
      ext ⟨ω₁, ω₂⟩
      simp [landmarkPattern_zero_shift]
    rw [← hpre]
    exact hm.preimage (measurable_id.prodMap (PointConfig.measurable_shift x))
  rw [localizabilityProbIndep_eq_one_sub lam dv x meas overlap hm_x,
    localizabilityProbIndep_eq_one_sub lam dv 0 meas overlap hm,
    nonLocalizabilityProbIndep_eq_origin lam dv x meas overlap hm,
    nonLocalizabilityProbIndep]

/-! ### Section III: Localizability Based on Number of Visible Landmarks -/

/-- **Lemma 1** (Section III, `\label{lem1}`, `\label{lem1-lb}`): Under independent realizations
(or disjoint visibility disks `2 * dv ≤ ‖x‖`), the localizability probability based on the number
of visible landmarks equals `1 - exp (-2 * m) * I_0 (2 * m)`, where `m = lam * π * dv ^ 2`. -/
theorem localizabilityProbIndep_count_eq (lam : ℝ≥0) {dv : ℝ} (hdv : 0 ≤ dv)
    (x : PlanarPoint) :
    localizabilityProbIndep lam dv x Finset.card (· = ·) =
      1 - Real.exp (-2 * meanVisibleCount lam dv) *
        Real.besselI 0 (2 * meanVisibleCount lam dv) := by
  have hm_count : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      (landmarkPattern dv 0 p.1).card = (landmarkPattern dv x p.2).card} := by
    have h1 : Measurable fun p : PointConfig PlanarPoint × PointConfig PlanarPoint ↦
        visibleCount dv 0 p.1 := (measurable_visibleCount dv 0).comp measurable_fst
    have h2 : Measurable fun p : PointConfig PlanarPoint × PointConfig PlanarPoint ↦
        visibleCount dv x p.2 := (measurable_visibleCount dv x).comp measurable_snd
    exact measurableSet_eq_fun h1 h2
  rw [localizabilityProbIndep_eq_one_sub lam dv x Finset.card (· = ·) hm_count]
  congr 1
  let P := (landmarkPPP lam).prod (landmarkPPP lam)
  let M₀ : PointConfig PlanarPoint × PointConfig PlanarPoint → ℕ := fun p ↦ visibleCount dv 0 p.1
  let Mx : PointConfig PlanarPoint × PointConfig PlanarPoint → ℕ := fun p ↦ visibleCount dv x p.2
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ {p | M₀ p = k ∧ Mx p = k}) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro p hpi hpj
    exact hij (hpi.1.symm.trans hpj.1)
  have hmeas_k (k : ℕ) : MeasurableSet {p | M₀ p = k ∧ Mx p = k} :=
    (measurableSet_eq_fun ((measurable_visibleCount dv 0).comp measurable_fst)
      measurable_const).inter
      (measurableSet_eq_fun ((measurable_visibleCount dv x).comp measurable_snd) measurable_const)
  have hsum_enn : P {p | M₀ p = Mx p} = ∑' k : ℕ, P {p | M₀ p = k ∧ Mx p = k} := by
    have heq : {p | M₀ p = Mx p} = ⋃ k : ℕ, {p | M₀ p = k ∧ Mx p = k} := by
      ext p
      simp [eq_comm]
    rw [heq, measure_iUnion hdisj hmeas_k]
  have hterm_real (k : ℕ) : P.real {p | M₀ p = k ∧ Mx p = k} =
      (Real.exp (-meanVisibleCount lam dv) *
        meanVisibleCount lam dv ^ k / (k.factorial : ℝ)) ^ 2 := by
    have hset : {p : PointConfig PlanarPoint × PointConfig PlanarPoint | M₀ p = k ∧ Mx p = k} =
        {ω | visibleCount dv 0 ω = k} ×ˢ {ω | visibleCount dv x ω = k} := by
      ext ⟨ω₁, ω₂⟩
      rfl
    rw [measureReal_def, hset, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, prob_visibleCount_eq lam 0 hdv k,
      prob_visibleCount_eq lam x hdv k, sq]
  let m : ℝ := meanVisibleCount lam dv
  have hterm_eq (k : ℕ) :
      (Real.exp (-m) * m ^ k / (k.factorial : ℝ)) ^ 2 =
        Real.exp (-2 * m) *
          ((2 * m / 2) ^ (2 * k + (0 : ℕ)) /
            ((k.factorial : ℝ) * ((k + 0).factorial : ℝ))) := by
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [Nat.add_zero]
    rw [mul_div_cancel_left₀ _ two_ne_zero, show (-2 * m) = -m + -m by ring,
      Real.exp_add, mul_comm 2 k, pow_mul]
    field_simp [hkf]
  have hhasSum : HasSum (fun k : ℕ ↦ P.real {p | M₀ p = k ∧ Mx p = k})
      (Real.exp (-2 * m) * Real.besselI 0 (2 * m)) := by
    have h0 : HasSum (fun k : ℕ ↦ Real.exp (-2 * m) *
        ((2 * m / 2) ^ (2 * k + (0 : ℕ)) / ((k.factorial : ℝ) * ((k + 0).factorial : ℝ))))
        (Real.exp (-2 * m) * Real.besselI 0 (2 * m)) := by
      simpa only [Nat.cast_zero] using
        (Real.hasSum_besselI_natCast 0 (2 * m)).mul_left (Real.exp (-2 * m))
    exact h0.congr_fun fun k ↦ (hterm_real k).trans (hterm_eq k)
  have htsum_enn : P {p | M₀ p = Mx p} =
      ENNReal.ofReal (Real.exp (-2 * m) * Real.besselI 0 (2 * m)) := by
    rw [hsum_enn]
    have htsum_eq : ∀ k : ℕ, P {p | M₀ p = k ∧ Mx p = k} =
        ENNReal.ofReal (P.real {p | M₀ p = k ∧ Mx p = k}) := fun k ↦ by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    simp_rw [htsum_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ measureReal_nonneg) hhasSum.summable,
      hhasSum.tsum_eq]
  rw [nonLocalizabilityProbIndep, measureReal_def]
  have hev : {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      (landmarkPattern dv 0 p.1).card = (landmarkPattern dv x p.2).card} = {p | M₀ p = Mx p} := rfl
  rw [hev, htsum_enn, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le
    (zero_le_one.trans (Real.one_le_besselI_zero_left _)))]

/-- **Lemma 1** (Section III, `\label{lem1}`, `\label{lem1-lb}`): Under a single homogeneous
Poisson point process `landmarkPPP lam`, when `2 * dv ≤ ‖x‖` (with `0 ≤ dv`), the count-based
localizability probability equals `1 - exp (-2 * m) * I_0 (2 * m)`. -/
theorem localizabilityProb_count_eq (lam : ℝ≥0) {dv : ℝ} (hdv : 0 ≤ dv)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x Finset.card (· = ·) =
      1 - Real.exp (-2 * meanVisibleCount lam dv) *
        Real.besselI 0 (2 * meanVisibleCount lam dv) := by
  have hm_count : MeasurableSet {p : PointConfig PlanarPoint × PointConfig PlanarPoint |
      (landmarkPattern dv 0 p.1).card = (landmarkPattern dv x p.2).card} :=
    measurableSet_eq_fun ((measurable_visibleCount dv 0).comp measurable_fst)
      ((measurable_visibleCount dv x).comp measurable_snd)
  rw [localizabilityProb_eq_localizabilityProbIndep lam hx Finset.card (· = ·) hm_count,
    localizabilityProbIndep_count_eq lam hdv x]

/-- **Remark** (Section III, `\label{remark}`, `\label{ub}`): The count-based localizability
probability is bounded above by `1 - exp (-2 * m)` (`k = 0` term lower bound on `P_{N-Loc}`). -/
theorem localizabilityProb_count_le (lam : ℝ≥0) {dv : ℝ} (hdv : 0 ≤ dv)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) :
    localizabilityProb lam dv x Finset.card (· = ·) ≤
      1 - Real.exp (-2 * meanVisibleCount lam dv) := by
  rw [localizabilityProb_count_eq lam hdv hx]
  have hI0 : 1 ≤ Real.besselI 0 (2 * meanVisibleCount lam dv) :=
    Real.one_le_besselI_zero_left _
  have hexp : 0 ≤ Real.exp (-2 * meanVisibleCount lam dv) := (Real.exp_pos _).le
  nlinarith

/-- General upper bound `\label{ub}`: for ANY measurement `meas` and ANY overlap relation
satisfying `overlap (meas ∅) (meas ∅)` (so zero-landmark emptiness triggers overlap whenever `0`
landmarks are seen at both `0` and `x`), `P_Loc ≤ 1 - exp (-2 * m)` whenever `2 * dv ≤ ‖x‖` and
`0 ≤ dv`. -/
theorem localizabilityProb_le_one_sub_exp {α : Type*} (lam : ℝ≥0) {dv : ℝ} (hdv : 0 ≤ dv)
    {x : PlanarPoint} (hx : 2 * dv ≤ ‖x‖) (meas : Finset PlanarPoint → α)
    (overlap : α → α → Prop)
    (hover_refl : overlap (meas ∅) (meas ∅))
    (hm : MeasurableSet {ω : PointConfig PlanarPoint |
      overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv x ω))}) :
    localizabilityProb lam dv x meas overlap ≤
      1 - Real.exp (-2 * meanVisibleCount lam dv) := by
  rw [localizabilityProb_eq_one_sub_nonLocalizabilityProb lam dv x meas overlap hm]
  have hsub : {ω : PointConfig PlanarPoint | visibleCount dv 0 ω = 0 ∧ visibleCount dv x ω = 0} ⊆
      {ω : PointConfig PlanarPoint |
        overlap (meas (landmarkPattern dv 0 ω)) (meas (landmarkPattern dv x ω))} := by
    intro ω ⟨h0, hx0⟩
    have hp0 : landmarkPattern dv 0 ω = ∅ :=
      Finset.card_eq_zero.mp (by rwa [← visibleCount_def])
    have hpx : landmarkPattern dv x ω = ∅ :=
      Finset.card_eq_zero.mp (by rwa [← visibleCount_def])
    simpa [hp0, hpx] using hover_refl
  have hprob_ge : Real.exp (-2 * meanVisibleCount lam dv) ≤
      nonLocalizabilityProb lam dv x meas overlap := by
    have hind := indepFun_visibleCount_of_two_mul_le_norm lam hx
    have hinter : {ω : PointConfig PlanarPoint |
        visibleCount dv 0 ω = 0 ∧ visibleCount dv x ω = 0} =
        visibleCount dv 0 ⁻¹' {0} ∩ visibleCount dv x ⁻¹' {0} := rfl
    have hmul := hind.measure_inter_preimage_eq_mul (s := {0}) (t := {0})
      (measurableSet_singleton 0) (measurableSet_singleton 0)
    have h0 : (landmarkPPP lam).real {ω | visibleCount dv 0 ω = 0} =
        Real.exp (-meanVisibleCount lam dv) := by
      simpa using prob_visibleCount_eq lam 0 hdv 0
    have hx_prob : (landmarkPPP lam).real {ω | visibleCount dv x ω = 0} =
        Real.exp (-meanVisibleCount lam dv) := by
      simpa using prob_visibleCount_eq lam x hdv 0
    have hprod_eq : (landmarkPPP lam).real
        {ω : PointConfig PlanarPoint | visibleCount dv 0 ω = 0 ∧ visibleCount dv x ω = 0} =
        Real.exp (-2 * meanVisibleCount lam dv) := by
      rw [measureReal_def, hinter, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      change (landmarkPPP lam).real {ω | visibleCount dv 0 ω = 0} *
        (landmarkPPP lam).real {ω | visibleCount dv x ω = 0} = _
      rw [h0, hx_prob, show -2 * meanVisibleCount lam dv =
        -meanVisibleCount lam dv + -meanVisibleCount lam dv by ring, Real.exp_add]
    rw [← hprod_eq]
    exact measureReal_mono hsub
  linarith

end Papers.arxiv_2409_09525
