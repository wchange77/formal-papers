module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ao Xiao, Fangfang Zhou, and Qiteng Guo, "Time-Efficient Active Bearing-Only Localization with
Reception and Coverage Guarantees", arXiv:2610.07893v1, https://arxiv.org/abs/2610.07893.
Original paper copyright (c) 2026 Ao Xiao, Fangfang Zhou, and Qiteng Guo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2610_07893.Benchmarks
public import Papers.arxiv_2610_07893.ContinuationGeometry
public import Papers.arxiv_2610_07893.TrajectoryAndSampling

/-!
# Active Continuation Policy, Completion Guarantee, and Hard-Constrained Time Objective

This module formalizes the complete reception-constrained active bearing-only continuation policy,
its deterministic finite-time completion and terminal-coverage guarantee, the hard-constrained
expected mission-time optimization objective, and concrete benchmark certifications for
Ao Xiao, Fangfang Zhou, and Qiteng Guo, *Time-Efficient Active Bearing-Only Localization with
Reception and Coverage Guarantees* (`arXiv:2610.07893v1`, Section IV and Section V-B/E):

1. **Localization parameter and mission-scenario carriers**:
   pure-data parameter configuration `BearingLocalization.LocalizationParams`, standing physical and
   geometric assumptions `BearingLocalization.SensingAssumptions` (instantiated on
   `BearingLocalization.benchmarkParams`), mission scenario `BearingLocalization.MissionScenario`
   with its canonical product measurable space, and scenario consistency
   `BearingLocalization.ConsistentScenario` with a first normal bearing reading.
2. **Heuristic continuation selection, bounded normal sensing loop, and serpentine fallback**:
   admissibility test `BearingLocalization.admissibleCandidate` and usable-reception theorem
   `BearingLocalization.admissibleCandidate_usable`, deterministic list minimizer
   `BearingLocalization.minByKey` and continuation selector
   `BearingLocalization.selectNextCandidate`, sequential close-range fallback scan
   `BearingLocalization.runFallback`, bounded eight-reading continuation loop
   `BearingLocalization.runNormalLoop`, and complete policy execution
   `BearingLocalization.runPolicy`.
3. **Policy completion guarantee and hard-constrained expected-time objective**:
   inductive normal-loop invariant `BearingLocalization.runNormalLoop_spec`, planning-polygon
   completion theorem `BearingLocalization.policy_completion_guarantee_of_polygon`, consistent
   scenario completion theorem `BearingLocalization.policy_completion_guarantee`, expected mission
   time `BearingLocalization.expectedMissionTime`, and exact coincidence
   `BearingLocalization.threeDiskSafeRegion_eq_hardFeasibleSet` of the hard-constrained feasible
   region with the three-disk safe region.
4. **Concrete intended-domain benchmark certification**:
   explicit benchmark mission scenarios `BearingLocalization.benchmarkScenarioC1` through
   `BearingLocalization.benchmarkScenarioC5`, consistency proofs, and certified policy completion
   for `BearingLocalization.geomC1` through `BearingLocalization.geomC5` and prescribed comparison
   designs.

## Main declarations

- **Parameters and consistent mission scenarios**:
  - `BearingLocalization.LocalizationParams`, `BearingLocalization.SensingAssumptions`,
    `BearingLocalization.benchmarkParams`, `BearingLocalization.benchmarkParams_sensingAssumptions`.
  - `BearingLocalization.MissionScenario`, `BearingLocalization.ConsistentScenario`,
    `BearingLocalization.consistentScenario_iff_exists_observe_normal`,
    `BearingLocalization.ConsistentScenario.dist_le_recvRadius`,
    `BearingLocalization.ConsistentScenario.mem_priorSourceSet`,
    `BearingLocalization.exists_consistentScenario_iff_mem_priorSourceSet`,
    `BearingLocalization.ConsistentScenario.mem_bearingWedge`,
    `BearingLocalization.ConsistentScenario.mem_initialPlanningPolygon`.
- **Continuation candidate admissibility, selection, fallback, and policy execution**:
  - `BearingLocalization.admissibleCandidate`, `BearingLocalization.admissibleCandidate_usable`.
  - `BearingLocalization.minByKey`, `BearingLocalization.selectNextCandidate`,
    `BearingLocalization.selectNextCandidate_mem`, `BearingLocalization.selectNextCandidate_min`.
  - `BearingLocalization.IsCertifiedStop`, `BearingLocalization.runFallback`,
    `BearingLocalization.runFallback_closeRange`, `BearingLocalization.runNormalLoop`,
    `BearingLocalization.runPolicy`.
- **Completion guarantees and conditional time optimization**:
  - `BearingLocalization.length_serpentineLattice_mono`,
    `BearingLocalization.runNormalLoop_spec`,
    `BearingLocalization.policy_completion_guarantee_of_polygon`,
    `BearingLocalization.policy_completion_guarantee`.
  - `BearingLocalization.expectedMissionTime`,
    `BearingLocalization.le_expectedMissionTime_of_isProbabilityMeasure`,
    `BearingLocalization.hardFeasibleSet`,
    `BearingLocalization.threeDiskSafeRegion_eq_hardFeasibleSet`,
    `BearingLocalization.isMinOn_expectedMissionTime_hardFeasibleSet_iff`.
- **Concrete benchmark instantiations**:
  - `BearingLocalization.benchmarkScenarioC2`,
    `BearingLocalization.consistentScenario_benchmarkScenarioC2`,
    `BearingLocalization.policy_completion_benchmarkC2`,
    `BearingLocalization.policy_completion_benchmarkC1` through
    `BearingLocalization.policy_completion_benchmarkC5`,
    `BearingLocalization.policy_completion_benchmarkC5_wrap`.

## Source correspondence

Source preprint: `arXiv:2610.07893v1` (`main.tex`).

- Section II-A (`lines 39–54`, , ) and Section IV-A
  (`lines 175–197`, , ):
  `BearingLocalization.LocalizationParams`, `BearingLocalization.SensingAssumptions`,
  `BearingLocalization.MissionScenario`, `BearingLocalization.ConsistentScenario`,
  `BearingLocalization.expectedMissionTime`, `BearingLocalization.hardFeasibleSet`,
  `BearingLocalization.threeDiskSafeRegion_eq_hardFeasibleSet`,
  `BearingLocalization.isMinOn_expectedMissionTime_hardFeasibleSet_iff`.
- Section IV-C (`lines 213–234`, , ) and Algorithm 1
  (`lines 245–268`, ):
  `BearingLocalization.admissibleCandidate`, `BearingLocalization.admissibleCandidate_usable`,
  `BearingLocalization.selectNextCandidate`, `BearingLocalization.selectNextCandidate_mem`,
  `BearingLocalization.selectNextCandidate_min`, `BearingLocalization.IsCertifiedStop`,
  `BearingLocalization.runFallback`, `BearingLocalization.runFallback_closeRange`,
  `BearingLocalization.runNormalLoop`, `BearingLocalization.runPolicy`.
- Section IV-D, Proposition 2 (`lines 236–241`):
  `BearingLocalization.runNormalLoop_spec`,
  `BearingLocalization.policy_completion_guarantee_of_polygon`,
  `BearingLocalization.policy_completion_guarantee`.
- Section V-A, V-B, V-C, and V-E (`lines 271–291`, `327–337`, `350–369`):
  `BearingLocalization.benchmarkParams`, `BearingLocalization.benchmarkParams_sensingAssumptions`,
  `BearingLocalization.benchmarkScenarioC2`,
  `BearingLocalization.consistentScenario_benchmarkScenarioC2`,
  `BearingLocalization.policy_completion_benchmarkC2`,
  `BearingLocalization.policy_completion_benchmarkC1` through
  `BearingLocalization.policy_completion_benchmarkC5`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set

namespace BearingLocalization

/-! ### 1. Pure-Data Localization Parameters and Consistent Mission Scenarios -/

/-- Physical, geometric, and timing parameters governing active bearing-only localization,
enclosing-circle stopping, and serpentine fallback scanning. -/
@[ext]
structure LocalizationParams where
  /-- Radius `a` of the circular source domain `𝒟 = B(0, a)`. -/
  a : ℝ
  /-- Close-range detection threshold `rNear` permitting immediate terminal service. -/
  rNear : ℝ
  /-- Known lower bound `rMin` on the unknown omnidirectional reception radius `R`. -/
  rMin : ℝ
  /-- Known upper bound `rMax` on the unknown omnidirectional reception radius `R`. -/
  rMax : ℝ
  /-- Required terminal service coverage radius `ρ`. -/
  ρ : ℝ
  /-- Safety margin `δ` subtracted from `ρ` in the stopping criterion `r_n ≤ ρ - δ`. -/
  δ : ℝ
  /-- Maximum angular bearing error bound `α` (in radians). -/
  α : ℝ
  /-- Constant unobstructed sensor travel speed `vM`. -/
  vM : ℝ
  /-- Duration `τM` of each attempted bearing reading. -/
  τM : ℝ
  /-- Duration `τT` of terminal inspection and source removal. -/
  τT : ℝ
  /-- Square lattice spacing `h` used by the serpentine fallback scan. -/
  h : ℝ

/-- Standing geometric, motion, reception, and fallback-lattice assumptions on a localization
parameter configuration `p`. -/
def SensingAssumptions (p : LocalizationParams) : Prop :=
  0 < p.vM ∧ 0 < p.rNear ∧ p.rNear ≤ p.ρ ∧ 0 < p.rMin ∧ p.rMin ≤ p.rMax ∧
    0 < p.α ∧ p.α < Real.pi / 2 ∧ 0 ≤ p.δ ∧ p.δ ≤ p.ρ ∧
    0 < p.h ∧ p.h * Real.sqrt 2 / 2 ≤ p.rNear

/-- Unfolding equation for `SensingAssumptions`. -/
theorem sensingAssumptions_def (p : LocalizationParams) :
    SensingAssumptions p =
      (0 < p.vM ∧ 0 < p.rNear ∧ p.rNear ≤ p.ρ ∧ 0 < p.rMin ∧ p.rMin ≤ p.rMax ∧
        0 < p.α ∧ p.α < Real.pi / 2 ∧ 0 ≤ p.δ ∧ p.δ ≤ p.ρ ∧
        0 < p.h ∧ p.h * Real.sqrt 2 / 2 ≤ p.rNear) := by
  rfl

/-- Logical characterization of `SensingAssumptions`. -/
@[simp, grind =]
theorem sensingAssumptions_iff {p : LocalizationParams} :
    SensingAssumptions p ↔
      0 < p.vM ∧ 0 < p.rNear ∧ p.rNear ≤ p.ρ ∧ 0 < p.rMin ∧ p.rMin ≤ p.rMax ∧
        0 < p.α ∧ p.α < Real.pi / 2 ∧ 0 ≤ p.δ ∧ p.δ ≤ p.ρ ∧
        0 < p.h ∧ p.h * Real.sqrt 2 / 2 ≤ p.rNear := by
  rfl

namespace SensingAssumptions

/-- Positive sensor travel speed `0 < p.vM` under `SensingAssumptions p`. -/
theorem vM_pos {p : LocalizationParams} (hp : SensingAssumptions p) : 0 < p.vM :=
  hp.1

/-- Positive close-range threshold `0 < p.rNear` under `SensingAssumptions p`. -/
theorem rNear_pos {p : LocalizationParams} (hp : SensingAssumptions p) : 0 < p.rNear :=
  hp.2.1

/-- Nonnegative close-range threshold `0 ≤ p.rNear` under `SensingAssumptions p`. -/
theorem rNear_nonneg {p : LocalizationParams} (hp : SensingAssumptions p) : 0 ≤ p.rNear :=
  hp.rNear_pos.le

/-- Close-range service bound `p.rNear ≤ p.ρ` under `SensingAssumptions p`. -/
theorem rNear_le_ρ {p : LocalizationParams} (hp : SensingAssumptions p) : p.rNear ≤ p.ρ :=
  hp.2.2.1

/-- Positive lower reception-radius bound `0 < p.rMin` under `SensingAssumptions p`. -/
theorem rMin_pos {p : LocalizationParams} (hp : SensingAssumptions p) : 0 < p.rMin :=
  hp.2.2.2.1

/-- Reception-radius interval ordering `p.rMin ≤ p.rMax` under `SensingAssumptions p`. -/
theorem rMin_le_rMax {p : LocalizationParams} (hp : SensingAssumptions p) : p.rMin ≤ p.rMax :=
  hp.2.2.2.2.1

/-- Positive bearing error bound `0 < p.α` under `SensingAssumptions p`. -/
theorem α_pos {p : LocalizationParams} (hp : SensingAssumptions p) : 0 < p.α :=
  hp.2.2.2.2.2.1

/-- Acute bearing error bound `p.α < π / 2` under `SensingAssumptions p`. -/
theorem α_lt_pi_div_two {p : LocalizationParams} (hp : SensingAssumptions p) :
    p.α < Real.pi / 2 :=
  hp.2.2.2.2.2.2.1

/-- Nonnegative stopping margin `0 ≤ p.δ` under `SensingAssumptions p`. -/
theorem δ_nonneg {p : LocalizationParams} (hp : SensingAssumptions p) : 0 ≤ p.δ :=
  hp.2.2.2.2.2.2.2.1

/-- Stopping margin bound `p.δ ≤ p.ρ` under `SensingAssumptions p`. -/
theorem δ_le_ρ {p : LocalizationParams} (hp : SensingAssumptions p) : p.δ ≤ p.ρ :=
  hp.2.2.2.2.2.2.2.2.1

/-- Positive fallback lattice spacing `0 < p.h` under `SensingAssumptions p`. -/
theorem h_pos {p : LocalizationParams} (hp : SensingAssumptions p) : 0 < p.h :=
  hp.2.2.2.2.2.2.2.2.2.1

/-- Fallback square-lattice half-diagonal bound `p.h * √2 / 2 ≤ p.rNear` under
`SensingAssumptions p`. -/
theorem half_diag_le_rNear {p : LocalizationParams} (hp : SensingAssumptions p) :
    p.h * Real.sqrt 2 / 2 ≤ p.rNear :=
  hp.2.2.2.2.2.2.2.2.2.2

end SensingAssumptions

/-- Benchmark simulation parameter bundle (`a = 1800`, `rNear = 5`, `rMin = 1000`, `rMax = 1500`,
`ρ = 20`, `δ = 0.01`, `α = π / 180`, `vM = 5`, `τM = 5`, `τT = 5`, `h = 3`). -/
noncomputable def benchmarkParams : LocalizationParams where
  a := benchmarkDomainRadius
  rNear := benchmarkRNear
  rMin := benchmarkRMin
  rMax := benchmarkRMax
  ρ := benchmarkRho
  δ := benchmarkDelta
  α := benchmarkAlpha
  vM := benchmarkSpeed
  τM := benchmarkReadingTime
  τT := benchmarkTerminalTime
  h := benchmarkLatticeSpacing

/-- Unfolding equation for `benchmarkParams`. -/
theorem benchmarkParams_def :
    benchmarkParams =
      ⟨benchmarkDomainRadius, benchmarkRNear, benchmarkRMin, benchmarkRMax, benchmarkRho,
        benchmarkDelta, benchmarkAlpha, benchmarkSpeed, benchmarkReadingTime,
        benchmarkTerminalTime, benchmarkLatticeSpacing⟩ := by
  rfl

/-- Source-domain radius field of `benchmarkParams`. -/
@[simp, grind =] theorem benchmarkParams_a : benchmarkParams.a = benchmarkDomainRadius := by rfl
/-- Close-range threshold field of `benchmarkParams`. -/
@[simp, grind =] theorem benchmarkParams_rNear : benchmarkParams.rNear = benchmarkRNear := by rfl
/-- Lower reception-radius field of `benchmarkParams`. -/
@[simp, grind =] theorem benchmarkParams_rMin : benchmarkParams.rMin = benchmarkRMin := by rfl
/-- Upper reception-radius field of `benchmarkParams`. -/
@[simp, grind =] theorem benchmarkParams_rMax : benchmarkParams.rMax = benchmarkRMax := by rfl
/-- Terminal service radius field of `benchmarkParams`. -/
@[simp, grind =] theorem benchmarkParams_ρ : benchmarkParams.ρ = benchmarkRho := by rfl
/-- Stopping margin field of `benchmarkParams`. -/
@[simp, grind =] theorem benchmarkParams_δ : benchmarkParams.δ = benchmarkDelta := by rfl
/-- Bearing error bound field of `benchmarkParams`. -/
@[simp, grind =] theorem benchmarkParams_α : benchmarkParams.α = benchmarkAlpha := by rfl
/-- Sensor travel speed field of `benchmarkParams`. -/
@[simp, grind =] theorem benchmarkParams_vM : benchmarkParams.vM = benchmarkSpeed := by rfl
/-- Reading duration field of `benchmarkParams`. -/
@[simp, grind =] theorem benchmarkParams_τM :
    benchmarkParams.τM = benchmarkReadingTime := by rfl
/-- Terminal service duration field of `benchmarkParams`. -/
@[simp, grind =] theorem benchmarkParams_τT :
    benchmarkParams.τT = benchmarkTerminalTime := by rfl
/-- Serpentine lattice spacing field of `benchmarkParams`. -/
@[simp, grind =] theorem benchmarkParams_h :
    benchmarkParams.h = benchmarkLatticeSpacing := by rfl

/-- The numerical benchmark parameter bundle `benchmarkParams` satisfies all standing assumptions
`SensingAssumptions`. -/
theorem benchmarkParams_sensingAssumptions : SensingAssumptions benchmarkParams := by
  rw [sensingAssumptions_iff]
  simp only [benchmarkParams_vM, benchmarkParams_rNear, benchmarkParams_ρ, benchmarkParams_rMin,
    benchmarkParams_rMax, benchmarkParams_α, benchmarkParams_δ, benchmarkParams_h]
  exact ⟨benchmarkSpeed_pos, benchmarkRNear_pos, benchmarkRNear_le_rho, benchmarkRMin_pos,
    benchmarkRMin_le_rMax, benchmarkAlpha_pos, benchmarkAlpha_lt_pi_div_two,
    benchmarkDelta_pos.le, by linarith [benchmarkDelta_lt_rho], benchmarkLatticeSpacing_pos,
    benchmarkLatticeSpacing_half_diag_le_rNear⟩

/-- Nonnegativity of the benchmark reading duration `benchmarkParams.τM`. -/
theorem benchmarkParams_τM_nonneg : 0 ≤ benchmarkParams.τM := by
  rw [benchmarkParams_τM]
  exact benchmarkReadingTime_pos.le

/-- Nonnegativity of the benchmark terminal service duration `benchmarkParams.τT`. -/
theorem benchmarkParams_τT_nonneg : 0 ≤ benchmarkParams.τT := by
  rw [benchmarkParams_τT]
  exact benchmarkTerminalTime_pos.le

/-- A mission scenario `ξ ∈ Ξ` consisting of the true source location `G`, unknown reception
radius `R`, initial bearing error `ε₁`, and subsequent bearing error sequence `ε₂, ε₃, ...`. -/
@[ext]
structure MissionScenario where
  /-- Stationary planar source position `G`. -/
  source : EuclideanSpace ℝ (Fin 2)
  /-- True omnidirectional reception radius `R`. -/
  recvRadius : ℝ
  /-- Additive bearing error `ε₁` on the initial normal reading at `A₁`. -/
  firstError : ℝ
  /-- Sequence `k ↦ ε_{k+2}` of bearing errors for subsequent observation attempts. -/
  errSeq : ℕ → ℝ

/-- Canonical Borel product measurable space on `MissionScenario` induced by its four data
projections `(source, recvRadius, firstError, errSeq)`. -/
instance instMeasurableSpaceMissionScenario : MeasurableSpace MissionScenario :=
  MeasurableSpace.comap
    (fun ξ : MissionScenario ↦ (ξ.source, ξ.recvRadius, ξ.firstError, ξ.errSeq))
    inferInstance

/-- Consistency of a mission scenario `ξ` with parameter bundle `p` and initial normal observation
`(A₁, θ₁)` modulo `2π`: `ξ.source` lies in `sourceDomain p.a`, `ξ.recvRadius ∈ [p.rMin, p.rMax]`,
`|ε₁| ≤ p.α`, `p.rNear < ‖ξ.source - A₁‖ ≤ ξ.recvRadius`, the noisy first bearing
`atan2 (G_y - A₁_y, G_x - A₁_x) + ε₁` is congruent to `θ₁` in `Real.Angle` (modulo `2π`), and all
subsequent errors satisfy `|ξ.errSeq k| ≤ p.α`. -/
def ConsistentScenario (p : LocalizationParams) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (ξ : MissionScenario) : Prop :=
  ξ.source ∈ sourceDomain p.a ∧
    ξ.recvRadius ∈ Set.Icc p.rMin p.rMax ∧
    |ξ.firstError| ≤ p.α ∧
    p.rNear < ‖ξ.source - A₁‖ ∧
    ‖ξ.source - A₁‖ ≤ ξ.recvRadius ∧
    (θ₁ : Real.Angle) =
      ((atan2 (ξ.source 1 - A₁ 1) (ξ.source 0 - A₁ 0) + ξ.firstError : ℝ) : Real.Angle) ∧
    ∀ k, |ξ.errSeq k| ≤ p.α

/-- Unfolding equation for `ConsistentScenario`. -/
theorem consistentScenario_def (p : LocalizationParams) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (ξ : MissionScenario) :
    ConsistentScenario p A₁ θ₁ ξ =
      (ξ.source ∈ sourceDomain p.a ∧
        ξ.recvRadius ∈ Set.Icc p.rMin p.rMax ∧
        |ξ.firstError| ≤ p.α ∧
        p.rNear < ‖ξ.source - A₁‖ ∧
        ‖ξ.source - A₁‖ ≤ ξ.recvRadius ∧
        (θ₁ : Real.Angle) =
          ((atan2 (ξ.source 1 - A₁ 1) (ξ.source 0 - A₁ 0) + ξ.firstError : ℝ) : Real.Angle) ∧
        ∀ k, |ξ.errSeq k| ≤ p.α) := by
  rfl

/-- Logical characterization of `ConsistentScenario`. -/
@[simp, grind =]
theorem consistentScenario_iff {p : LocalizationParams} {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ}
    {ξ : MissionScenario} :
    ConsistentScenario p A₁ θ₁ ξ ↔
      ξ.source ∈ sourceDomain p.a ∧
        ξ.recvRadius ∈ Set.Icc p.rMin p.rMax ∧
        |ξ.firstError| ≤ p.α ∧
        p.rNear < ‖ξ.source - A₁‖ ∧
        ‖ξ.source - A₁‖ ≤ ξ.recvRadius ∧
        (θ₁ : Real.Angle) =
          ((atan2 (ξ.source 1 - A₁ 1) (ξ.source 0 - A₁ 0) + ξ.firstError : ℝ) : Real.Angle) ∧
        ∀ k, |ξ.errSeq k| ≤ p.α := by
  rfl

/-- Equivalence of `ConsistentScenario` with `observe` producing a `.normal θ₁'` reading congruent
to `θ₁` modulo `2π` (`Real.Angle`). -/
theorem consistentScenario_iff_exists_observe_normal {p : LocalizationParams}
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ} {ξ : MissionScenario} :
    ConsistentScenario p A₁ θ₁ ξ ↔
      ξ.source ∈ sourceDomain p.a ∧
        ξ.recvRadius ∈ Set.Icc p.rMin p.rMax ∧
        |ξ.firstError| ≤ p.α ∧
        (∃ θ₁' : ℝ,
          observe p.rNear ξ.recvRadius ξ.source A₁ ξ.firstError = .normal θ₁' ∧
          (θ₁' : Real.Angle) = (θ₁ : Real.Angle)) ∧
        ∀ k, |ξ.errSeq k| ≤ p.α := by
  rw [consistentScenario_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hr, hR, hang, herr⟩
    exact ⟨⟨atan2 (ξ.source 1 - A₁ 1) (ξ.source 0 - A₁ 0) + ξ.firstError,
      observe_eq_normal_iff.mpr ⟨hr, hR, rfl⟩, hang.symm⟩, herr⟩
  · rintro ⟨⟨θ₁', hobs, hang⟩, herr⟩
    obtain ⟨hr, hR, hθ⟩ := observe_eq_normal_iff.mp hobs
    exact ⟨hr, hR, by rw [← hang, ← hθ], herr⟩

/-- In any consistent scenario `ξ`, the initial source-sensor distance satisfies
`‖ξ.source - A₁‖ ≤ ξ.recvRadius`. -/
theorem ConsistentScenario.dist_le_recvRadius {p : LocalizationParams}
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ} {ξ : MissionScenario}
    (hξ : ConsistentScenario p A₁ θ₁ ξ) :
    ‖ξ.source - A₁‖ ≤ ξ.recvRadius :=
  hξ.2.2.2.2.1

/-- In any consistent scenario `ξ`, every subsequent error in `ξ.errSeq` is bounded by `p.α`. -/
theorem ConsistentScenario.errSeq_abs_le {p : LocalizationParams}
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ} {ξ : MissionScenario}
    (hξ : ConsistentScenario p A₁ θ₁ ξ) (k : ℕ) :
    |ξ.errSeq k| ≤ p.α :=
  hξ.2.2.2.2.2.2 k

/-- Under `SensingAssumptions p`, every `ConsistentScenario p A₁ θ₁ ξ` has
`ξ.source ∈ priorSourceSet p.a p.rNear A₁ θ₁ p.α p.rMax`. -/
theorem ConsistentScenario.mem_priorSourceSet {p : LocalizationParams}
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ} {ξ : MissionScenario}
    (hp : SensingAssumptions p) (hξ : ConsistentScenario p A₁ θ₁ ξ) :
    ξ.source ∈ priorSourceSet p.a p.rNear A₁ θ₁ p.α p.rMax := by
  obtain ⟨hdom, hR, hε₁, hrNear, hdist, hang, -⟩ := consistentScenario_iff.mp hξ
  have hGA : ξ.source ≠ A₁ := norm_sub_pos_iff.mp (hp.rNear_pos.trans hrNear)
  have hcons : IsConsistentBearing ξ.source A₁ θ₁ p.α :=
    isConsistentBearing_def _ _ _ _ |>.mpr ⟨ξ.firstError, abs_le.mp hε₁, hang⟩
  have hW : ξ.source ∈ bearingWedge A₁ θ₁ p.α :=
    (mem_bearingWedge_iff_isConsistentBearing hGA hp.α_pos hp.α_lt_pi_div_two).mpr hcons
  exact mem_priorSourceSet_iff.mpr ⟨hdom, hW, hrNear, hdist.trans hR.2⟩

/-- Exact projection identity between `ConsistentScenario` and `priorSourceSet`: under
`SensingAssumptions p`, a planar point `G` admits a compatible `(R, ε₁, errSeq)` forming a
`ConsistentScenario p A₁ θ₁ ⟨G, R, ε₁, errSeq⟩` if and only if
`G ∈ priorSourceSet p.a p.rNear A₁ θ₁ p.α p.rMax`. -/
theorem exists_consistentScenario_iff_mem_priorSourceSet {p : LocalizationParams}
    (hp : SensingAssumptions p) {A₁ G : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ} :
    (∃ R ε₁ errSeq, ConsistentScenario p A₁ θ₁ ⟨G, R, ε₁, errSeq⟩) ↔
      G ∈ priorSourceSet p.a p.rNear A₁ θ₁ p.α p.rMax := by
  constructor
  · rintro ⟨R, ε₁, errSeq, hξ⟩
    exact hξ.mem_priorSourceSet hp
  · intro hG
    obtain ⟨hdom, hW, hrNear, hrMax⟩ := mem_priorSourceSet_iff.mp hG
    have hGA : G ≠ A₁ := norm_sub_pos_iff.mp (hp.rNear_pos.trans hrNear)
    obtain ⟨ε₁, hε₁, hang⟩ := (isConsistentBearing_def _ _ _ _).mp
      ((mem_bearingWedge_iff_isConsistentBearing hGA hp.α_pos hp.α_lt_pi_div_two).mp hW)
    refine ⟨max p.rMin ‖G - A₁‖, ε₁, fun _ ↦ 0, ?_⟩
    rw [consistentScenario_iff]
    exact ⟨hdom, ⟨le_max_left _ _, max_le hp.rMin_le_rMax hrMax⟩, abs_le.mpr hε₁,
      hrNear, le_max_right _ _, hang, fun _ ↦ by simpa only [abs_zero] using hp.α_pos.le⟩

/-- Under `SensingAssumptions p`, every `ConsistentScenario p A₁ θ₁ ξ` satisfies
`ξ.source ∈ bearingWedge A₁ θ₁ p.α`. -/
theorem ConsistentScenario.mem_bearingWedge {p : LocalizationParams}
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ} {ξ : MissionScenario}
    (hp : SensingAssumptions p) (hξ : ConsistentScenario p A₁ θ₁ ξ) :
    ξ.source ∈ bearingWedge A₁ θ₁ p.α :=
  (mem_priorSourceSet_iff.mp (hξ.mem_priorSourceSet hp)).2.1

/-- Under `SensingAssumptions p`, every `ConsistentScenario p A₁ θ₁ ξ` places the true source
inside the initial outer-tangent planning polygon
`initialPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax`. -/
theorem ConsistentScenario.mem_initialPlanningPolygon {p : LocalizationParams}
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ} {ξ : MissionScenario}
    (hp : SensingAssumptions p) (hξ : ConsistentScenario p A₁ θ₁ ξ) :
    ξ.source ∈ initialPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax := by
  have hprior := mem_priorSourceSet_iff.mp (hξ.mem_priorSourceSet hp)
  exact mem_initialPlanningPolygon_of_source hprior.1 hprior.2.1 hp.rNear_nonneg
    hprior.2.2.1 hprior.2.2.2 hp.α_pos hp.α_lt_pi_div_two

/-! ### 2. Continuation Candidate Admissibility, Selection, Fallback, and Policy Execution -/

/-- Continuation candidate admissibility test: `q` has not been previously observed and either lies
in the three-disk safe region of a retained normal reading or lies within `rMin` of every extreme
vertex of the current planning polygon. -/
def admissibleCandidate (rMin α : ℝ)
    (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ))
    (verts : Finset (EuclideanSpace ℝ (Fin 2)))
    (observed : List (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  q ∉ observed ∧
    ((∃ r ∈ readings, q ∈ threeDiskSafeRegion r.1 r.2 rMin α) ∨
      ∀ v ∈ verts, ‖v - q‖ ≤ rMin)

/-- Unfolding equation for `admissibleCandidate`. -/
theorem admissibleCandidate_def (rMin α : ℝ)
    (readings : List (EuclideanSpace ℝ (Fin 2) × ℝ))
    (verts : Finset (EuclideanSpace ℝ (Fin 2)))
    (observed : List (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 2)) :
    admissibleCandidate rMin α readings verts observed q =
      (q ∉ observed ∧
        ((∃ r ∈ readings, q ∈ threeDiskSafeRegion r.1 r.2 rMin α) ∨
          ∀ v ∈ verts, ‖v - q‖ ≤ rMin)) := by
  rfl

/-- Logical characterization of `admissibleCandidate`. -/
@[simp, grind =]
theorem admissibleCandidate_iff {rMin α : ℝ}
    {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {verts : Finset (EuclideanSpace ℝ (Fin 2))}
    {observed : List (EuclideanSpace ℝ (Fin 2))}
    {q : EuclideanSpace ℝ (Fin 2)} :
    admissibleCandidate rMin α readings verts observed q ↔
      q ∉ observed ∧
        ((∃ r ∈ readings, q ∈ threeDiskSafeRegion r.1 r.2 rMin α) ∨
          ∀ v ∈ verts, ‖v - q‖ ≤ rMin) := by
  rfl

/-- Both branches of `admissibleCandidate` guarantee that `G` lies within reception range `R` of
`q` and that `observe rNear R G q ε` returns usable feedback for every angular error `ε`. -/
theorem admissibleCandidate_usable {rNear rMin R α : ℝ}
    {readings : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {verts : Finset (EuclideanSpace ℝ (Fin 2))}
    {observed : List (EuclideanSpace ℝ (Fin 2))}
    {poly : Set (EuclideanSpace ℝ (Fin 2))}
    {G q : EuclideanSpace ℝ (Fin 2)}
    (hadm : admissibleCandidate rMin α readings verts observed q)
    (hrMin : 0 < rMin) (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hR : rMin ≤ R)
    (hG_poly : G ∈ poly)
    (hverts : (verts : Set (EuclideanSpace ℝ (Fin 2))) = poly.extremePoints ℝ)
    (hcomp : IsCompact poly) (hconv : Convex ℝ poly)
    (hreadings : ∀ r ∈ readings, G ∈ bearingWedge r.1 r.2 α ∧ ‖G - r.1‖ ≤ R) :
    ‖G - q‖ ≤ R ∧ ∀ ε, (observe rNear R G q ε).isUsable := by
  rcases hadm.2 with ⟨r, hr_mem, hq_safe⟩ | hvert_le
  · obtain ⟨hGW, hGr⟩ := hreadings r hr_mem
    have hG_sec : G ∈ enlargedSector r.1 r.2 α R := by
      rw [enlargedSector_eq_bearingWedge_inter_closedBall hα₀ hα₁]
      exact ⟨hGW, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
    have hus :=
      usable_observe_of_mem_threeDiskSafeRegion (rNear := rNear) hrMin hα₀ hα₁
        hG_sec ⟨hR, le_rfl⟩ hGr hq_safe
    exact ⟨hus.2.1, hus.2.2⟩
  · have hsub : poly.extremePoints ℝ ⊆ Metric.closedBall q rMin := by
      rw [← hverts]
      intro v hv
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hvert_le v hv
    have hG_ball : G ∈ Metric.closedBall q rMin :=
      subset_closedBall_of_extremePoints_subset hcomp hconv hsub hG_poly
    have hGq : ‖G - q‖ ≤ R := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hG_ball
      exact hG_ball.trans hR
    exact ⟨hGq, fun ε ↦ isUsable_observe_iff.mpr (hGq.trans (le_max_right rNear R))⟩

/-- Select the first element of a list `l` minimizing `score`, or `none` when `l = []`. -/
def minByKey {α β : Type*} [LinearOrder β] (score : α → β) : List α → Option α
  | [] => none
  | x :: xs =>
      match minByKey score xs with
      | none => some x
      | some y => if score x ≤ score y then some x else some y

/-- On the empty list, `minByKey` returns `none`. -/
@[simp, grind =]
theorem minByKey_nil {α β : Type*} [LinearOrder β] (score : α → β) :
    minByKey score [] = none := by
  rfl

/-- Recursive step equation for `minByKey` on `x :: xs`. -/
theorem minByKey_cons {α β : Type*} [LinearOrder β] (score : α → β) (x : α) (xs : List α) :
    minByKey score (x :: xs) =
      match minByKey score xs with
      | none => some x
      | some y => if score x ≤ score y then some x else some y := by
  rfl

/-- `minByKey score l` returns `none` if and only if `l` is empty. -/
@[simp, grind =]
theorem minByKey_eq_none_iff {α β : Type*} [LinearOrder β] {score : α → β} {l : List α} :
    minByKey score l = none ↔ l = [] := by
  cases l with
  | nil => simp
  | cons x xs =>
      rw [minByKey_cons]
      cases minByKey score xs with
      | none => simp
      | some y =>
          dsimp only
          split_ifs <;> simp

/-- Every element returned by `minByKey score l` belongs to `l`. -/
theorem minByKey_mem {α β : Type*} [LinearOrder β] {score : α → β} {l : List α} {a : α}
    (h : minByKey score l = some a) : a ∈ l := by
  induction l generalizing a with
  | nil => simp at h
  | cons x xs ih =>
      rw [minByKey_cons] at h
      cases hxs : minByKey score xs with
      | none =>
          rw [hxs] at h
          simp only [Option.some.injEq] at h
          exact h ▸ List.mem_cons_self
      | some y =>
          rw [hxs] at h
          dsimp only at h
          split_ifs at h with hle
          · simp only [Option.some.injEq] at h
            exact h ▸ List.mem_cons_self
          · simp only [Option.some.injEq] at h
            exact List.mem_cons_of_mem x (ih (h ▸ hxs))

/-- Optimality of `minByKey`: if `minByKey score l = some a`, then `score a ≤ score z` for every
`z ∈ l`. -/
theorem minByKey_le {α β : Type*} [LinearOrder β] {score : α → β} {l : List α} {a : α}
    (h : minByKey score l = some a) {z : α} (hz : z ∈ l) :
    score a ≤ score z := by
  induction l generalizing a with
  | nil => simp at h
  | cons x xs ih =>
      rw [minByKey_cons] at h
      cases hxs : minByKey score xs with
      | none =>
          rw [hxs] at h
          simp only [Option.some.injEq] at h
          have hnil : xs = [] := minByKey_eq_none_iff.mp hxs
          subst hnil h
          simp only [List.mem_singleton] at hz
          exact hz ▸ le_rfl
      | some y =>
          rw [hxs] at h
          dsimp only at h
          split_ifs at h with hle
          · simp only [Option.some.injEq] at h
            subst h
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact le_rfl
            · exact hle.trans (ih hxs hmem)
          · simp only [Option.some.injEq] at h
            subst h
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact (lt_of_not_ge hle).le
            · exact ih hxs hmem

/-- Select the next continuation observation candidate from the six lateral offsets around the
planning-polygon enclosing center `cHat`, filtering by `admissibleCandidate` and minimizing
`heuristicScore` (returning `none` if the planning polygon is empty or no offset is admissible). -/
noncomputable def selectNextCandidate (p : LocalizationParams)
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (Acurr : EuclideanSpace ℝ (Fin 2))
    (readings extra : List (EuclideanSpace ℝ (Fin 2) × ℝ))
    (observed : List (EuclideanSpace ℝ (Fin 2))) :
    Option (EuclideanSpace ℝ (Fin 2)) :=
  let poly := clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
  @dite (Option (EuclideanSpace ℝ (Fin 2))) poly.Nonempty (Classical.propDecidable _)
    (fun hne ↦
      let hbdd := isBounded_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
      let cHat := enclosingCenter poly hne hbdd
      let verts :=
        (finite_extremePoints_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra).toFinset
      let reps := representativeSources A₁ θ₁ cHat verts
      let admList :=
        (continuationOffsets cHat θ₁).filter fun q ↦
          @decide (admissibleCandidate p.rMin p.α readings verts observed q)
            (Classical.propDecidable _)
      minByKey (heuristicScore p.ρ p.δ p.vM p.α readings reps Acurr cHat) admList)
    (fun _ ↦ none)

/-- Unfolding equation for `selectNextCandidate`. -/
theorem selectNextCandidate_def (p : LocalizationParams)
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (Acurr : EuclideanSpace ℝ (Fin 2))
    (readings extra : List (EuclideanSpace ℝ (Fin 2) × ℝ))
    (observed : List (EuclideanSpace ℝ (Fin 2))) :
    selectNextCandidate p A₁ θ₁ Acurr readings extra observed =
      let poly := clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
      @dite (Option (EuclideanSpace ℝ (Fin 2))) poly.Nonempty (Classical.propDecidable _)
        (fun hne ↦
          let hbdd := isBounded_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
          let cHat := enclosingCenter poly hne hbdd
          let verts :=
            (finite_extremePoints_clippedPlanningPolygon
              p.a p.rNear A₁ θ₁ p.α p.rMax extra).toFinset
          let reps := representativeSources A₁ θ₁ cHat verts
          let admList :=
            (continuationOffsets cHat θ₁).filter fun q ↦
              @decide (admissibleCandidate p.rMin p.α readings verts observed q)
                (Classical.propDecidable _)
          minByKey (heuristicScore p.ρ p.δ p.vM p.α readings reps Acurr cHat) admList)
        (fun _ ↦ none) := by
  rfl

/-- Every candidate `q` returned by `selectNextCandidate` arises from a nonempty planning polygon,
belongs to `continuationOffsets cHat θ₁`, and satisfies `admissibleCandidate`. -/
theorem selectNextCandidate_mem {p : LocalizationParams}
    {A₁ Acurr q : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ}
    {readings extra : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {observed : List (EuclideanSpace ℝ (Fin 2))}
    (hsel : selectNextCandidate p A₁ θ₁ Acurr readings extra observed = some q) :
    ∃ hne : (clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra).Nonempty,
      let hbdd := isBounded_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
      let cHat :=
        enclosingCenter (clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra) hne hbdd
      let verts :=
        (finite_extremePoints_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra).toFinset
      q ∈ continuationOffsets cHat θ₁ ∧
        admissibleCandidate p.rMin p.α readings verts observed q := by
  rw [selectNextCandidate_def] at hsel
  by_cases hne : (clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra).Nonempty
  · rw [dite_eq_left hne] at hsel
    have hmem := minByKey_mem hsel
    rw [List.mem_filter] at hmem
    refine ⟨hne, hmem.1, ?_⟩
    exact @of_decide_eq_true _ (Classical.propDecidable _) hmem.2
  · rw [dite_eq_right hne] at hsel
    simp at hsel

/-- Optimality of `selectNextCandidate`: whenever `selectNextCandidate` returns `some q`, `q`
minimizes `heuristicScore` among all admissible offsets in `continuationOffsets cHat θ₁`. -/
theorem selectNextCandidate_min {p : LocalizationParams}
    {A₁ Acurr q q' : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ}
    {readings extra : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {observed : List (EuclideanSpace ℝ (Fin 2))}
    (hsel : selectNextCandidate p A₁ θ₁ Acurr readings extra observed = some q)
    (hne : (clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra).Nonempty)
    (hq'_off :
      q' ∈ continuationOffsets
        (enclosingCenter (clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra) hne
          (isBounded_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra)) θ₁)
    (hq'_adm :
      admissibleCandidate p.rMin p.α readings
        (finite_extremePoints_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra).toFinset
        observed q') :
    let hbdd := isBounded_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
    let cHat :=
      enclosingCenter (clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra) hne hbdd
    let verts :=
      (finite_extremePoints_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra).toFinset
    let reps := representativeSources A₁ θ₁ cHat verts
    heuristicScore p.ρ p.δ p.vM p.α readings reps Acurr cHat q ≤
      heuristicScore p.ρ p.δ p.vM p.α readings reps Acurr cHat q' := by
  rw [selectNextCandidate_def, dite_eq_left hne] at hsel
  refine minByKey_le hsel ?_
  rw [List.mem_filter]
  exact ⟨hq'_off, @decide_eq_true _ (Classical.propDecidable _) hq'_adm⟩

/-- Certified stopping condition on a retained bearing-wedge intersection `Ω`: `Ω` is nonempty,
metrically bounded, and has minimum enclosing radius at most `ρ - δ`. -/
def IsCertifiedStop (ρ δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ enclosingRadius Ω ≤ ρ - δ

/-- Unfolding equation for `IsCertifiedStop`. -/
theorem isCertifiedStop_def (ρ δ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCertifiedStop ρ δ Ω =
      (Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ enclosingRadius Ω ≤ ρ - δ) := by
  rfl

/-- Logical characterization of `IsCertifiedStop`. -/
@[simp, grind =]
theorem isCertifiedStop_iff {ρ δ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} :
    IsCertifiedStop ρ δ Ω ↔
      Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ enclosingRadius Ω ≤ ρ - δ := by
  rfl

/-- Sequential fallback scan walking `scanPts` from `initPt` with accumulated subsequent readings
`acc`: each lattice point is visited and charged, stopping with immediate terminal service upon the
first close-range detection (`observe p.rNear ξ.recvRadius ξ.source pt 0 = .closeRange`). -/
noncomputable def runFallback (p : LocalizationParams) (ξ : MissionScenario)
    (initPt : EuclideanSpace ℝ (Fin 2)) (acc : List (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) → MissionTrace
  | [] => ⟨initPt, acc, acc.getLast?.getD initPt⟩
  | pt :: rest =>
      match observe p.rNear ξ.recvRadius ξ.source pt 0 with
      | .closeRange => ⟨initPt, acc ++ [pt], pt⟩
      | _ => runFallback p ξ initPt (acc ++ [pt]) rest

/-- Base equation for `runFallback` on an empty scan list. -/
@[simp, grind =]
theorem runFallback_nil (p : LocalizationParams) (ξ : MissionScenario)
    (initPt : EuclideanSpace ℝ (Fin 2)) (acc : List (EuclideanSpace ℝ (Fin 2))) :
    runFallback p ξ initPt acc [] = ⟨initPt, acc, acc.getLast?.getD initPt⟩ := by
  rfl

/-- Step equation for `runFallback` on `pt :: rest` in terms of `‖ξ.source - pt‖ ≤ p.rNear`. -/
theorem runFallback_cons (p : LocalizationParams) (ξ : MissionScenario)
    (initPt : EuclideanSpace ℝ (Fin 2)) (acc : List (EuclideanSpace ℝ (Fin 2)))
    (pt : EuclideanSpace ℝ (Fin 2)) (rest : List (EuclideanSpace ℝ (Fin 2))) :
    runFallback p ξ initPt acc (pt :: rest) =
      @ite MissionTrace (‖ξ.source - pt‖ ≤ p.rNear) (Classical.propDecidable _)
        (MissionTrace.mk initPt (acc ++ [pt]) pt)
        (runFallback p ξ initPt (acc ++ [pt]) rest) := by
  change (match observe p.rNear ξ.recvRadius ξ.source pt 0 with
    | .closeRange => MissionTrace.mk initPt (acc ++ [pt]) pt
    | _ => runFallback p ξ initPt (acc ++ [pt]) rest) = _
  by_cases hle : ‖ξ.source - pt‖ ≤ p.rNear
  · rw [ite_eq_left hle, observe_eq_closeRange_iff.mpr hle]
  · rw [ite_eq_right hle]
    have hne : observe p.rNear ξ.recvRadius ξ.source pt 0 ≠ .closeRange :=
      mt observe_eq_closeRange_iff.mp hle
    cases hobs : observe p.rNear ξ.recvRadius ξ.source pt 0 with
    | closeRange => exact absurd hobs hne
    | normal _ => rfl
    | noSignal => rfl

/-- `runFallback` preserves the initial observation position `initPt`. -/
@[simp, grind =]
theorem runFallback_initialPoint (p : LocalizationParams) (ξ : MissionScenario)
    (initPt : EuclideanSpace ℝ (Fin 2)) (acc scanPts : List (EuclideanSpace ℝ (Fin 2))) :
    (runFallback p ξ initPt acc scanPts).initialPoint = initPt := by
  induction scanPts generalizing acc with
  | nil => rfl
  | cons pt rest ih =>
      rw [runFallback_cons]
      by_cases hle : ‖ξ.source - pt‖ ≤ p.rNear
      · rw [ite_eq_left hle]
      · rw [ite_eq_right hle, ih]

/-- `runFallback` performs at most `scanPts.length` additional readings beyond `acc`. -/
theorem runFallback_length_le (p : LocalizationParams) (ξ : MissionScenario)
    (initPt : EuclideanSpace ℝ (Fin 2)) (acc scanPts : List (EuclideanSpace ℝ (Fin 2))) :
    (runFallback p ξ initPt acc scanPts).subsequentPoints.length ≤
      acc.length + scanPts.length := by
  induction scanPts generalizing acc with
  | nil => simp
  | cons pt rest ih =>
      rw [runFallback_cons]
      by_cases hle : ‖ξ.source - pt‖ ≤ p.rNear
      · rw [ite_eq_left hle]
        dsimp only
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · rw [ite_eq_right hle]
        refine (ih (acc ++ [pt])).trans ?_
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega

/-- Whenever `scanPts` contains a point within `p.rNear` of `ξ.source`, `runFallback` terminates at
a close-range point within `p.rNear` of `ξ.source` using at most `acc.length + scanPts.length`
subsequent readings. -/
theorem runFallback_closeRange {p : LocalizationParams} {ξ : MissionScenario}
    {initPt : EuclideanSpace ℝ (Fin 2)} {acc scanPts : List (EuclideanSpace ℝ (Fin 2))}
    (hex : ∃ pt ∈ scanPts, ‖ξ.source - pt‖ ≤ p.rNear) :
    ‖ξ.source - (runFallback p ξ initPt acc scanPts).terminalPoint‖ ≤ p.rNear ∧
      (runFallback p ξ initPt acc scanPts).subsequentPoints.length ≤
        acc.length + scanPts.length := by
  refine ⟨?_, runFallback_length_le p ξ initPt acc scanPts⟩
  induction scanPts generalizing acc with
  | nil =>
      obtain ⟨_, hmem, _⟩ := hex
      exact False.elim (List.not_mem_nil hmem)
  | cons pt rest ih =>
      rw [runFallback_cons]
      by_cases hle : ‖ξ.source - pt‖ ≤ p.rNear
      · rw [ite_eq_left hle]
        exact hle
      · rw [ite_eq_right hle]
        obtain ⟨q, hq_mem, hq_le⟩ := hex
        rcases List.mem_cons.mp hq_mem with rfl | hq_rest
        · exact absurd hq_le hle
        · exact ih ⟨q, hq_rest, hq_le⟩

/-- Bounded normal continuation loop executing at most `rem` follow-up readings after the current
state, checking the enclosing-circle stopping rule `IsCertifiedStop` before each move and entering
`runFallback` on `serpentineLattice` if `rem = 0` or no admissible continuation offset remains. -/
noncomputable def runNormalLoop (p : LocalizationParams) (ξ : MissionScenario)
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin 2) →
      List (EuclideanSpace ℝ (Fin 2) × ℝ) →
      List (EuclideanSpace ℝ (Fin 2) × ℝ) →
      List (EuclideanSpace ℝ (Fin 2)) → MissionTrace
  | rem, stepIdx, Acurr, readings, extra, accSubseq =>
      let Ω := wedgeIntersection p.α readings
      let poly := clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
      @dite MissionTrace (IsCertifiedStop p.ρ p.δ Ω) (Classical.propDecidable _)
        (fun hstop ↦ ⟨A₁, accSubseq, enclosingCenter Ω hstop.1 hstop.2.1⟩)
        (fun _ ↦
          match rem with
          | 0 => runFallback p ξ A₁ accSubseq (serpentineLattice poly p.h)
          | rem' + 1 =>
              match selectNextCandidate p A₁ θ₁ Acurr readings extra (A₁ :: accSubseq) with
              | none => runFallback p ξ A₁ accSubseq (serpentineLattice poly p.h)
              | some qNext =>
                  match observe p.rNear ξ.recvRadius ξ.source qNext (ξ.errSeq stepIdx) with
                  | .closeRange => ⟨A₁, accSubseq ++ [qNext], qNext⟩
                  | .normal θNext =>
                      runNormalLoop p ξ A₁ θ₁ rem' (stepIdx + 1) qNext
                        ((qNext, θNext) :: readings) ((qNext, θNext) :: extra)
                        (accSubseq ++ [qNext])
                  | .noSignal =>
                      runFallback p ξ A₁ (accSubseq ++ [qNext]) (serpentineLattice poly p.h))

/-- Complete localization continuation policy starting from initial reading `(A₁, θ₁)` and chosen
second observation point `q`: moves to `q`, executes immediate service on `.closeRange`, enters
`runNormalLoop` with `rem = 7` follow-up readings (at most `8` readings after `A₁`) on `.normal`,
or falls back to `serpentineLattice` on `.noSignal`. -/
noncomputable def runPolicy (p : LocalizationParams)
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (ξ : MissionScenario) : MissionTrace :=
  match observe p.rNear ξ.recvRadius ξ.source q (ξ.errSeq 0) with
  | .closeRange => ⟨A₁, [q], q⟩
  | .normal θ₂ =>
      runNormalLoop p ξ A₁ θ₁ 7 1 q [(q, θ₂), (A₁, θ₁)] [(q, θ₂)] [q]
  | .noSignal =>
      runFallback p ξ A₁ [q]
        (serpentineLattice (initialPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax) p.h)

/-- Unfolding equation for `runPolicy`. -/
theorem runPolicy_def (p : LocalizationParams) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (ξ : MissionScenario) :
    runPolicy p A₁ θ₁ q ξ =
      match observe p.rNear ξ.recvRadius ξ.source q (ξ.errSeq 0) with
      | .closeRange => ⟨A₁, [q], q⟩
      | .normal θ₂ =>
          runNormalLoop p ξ A₁ θ₁ 7 1 q [(q, θ₂), (A₁, θ₁)] [(q, θ₂)] [q]
      | .noSignal =>
          runFallback p ξ A₁ [q]
            (serpentineLattice (initialPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax) p.h) := by
  rfl

/-! ### 3. Policy Completion Guarantee and Hard-Constrained Time Optimization -/

private lemma bddBelow_coord_image_of_isBounded {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded P) (idx : Fin 2) :
    BddBelow ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x idx) '' P) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine ⟨-R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hnorm : ‖x‖ ≤ R := by simpa using Metric.mem_closedBall.mp (hR hx)
  have hcoord : |x idx| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x idx
  linarith [neg_abs_le (x idx)]

private lemma bddAbove_coord_image_of_isBounded {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded P) (idx : Fin 2) :
    BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x idx) '' P) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine ⟨R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hnorm : ‖x‖ ≤ R := by simpa using Metric.mem_closedBall.mp (hR hx)
  have hcoord : |x idx| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x idx
  linarith [le_abs_self (x idx)]

private lemma length_serpentineLattice_eq (P : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) :
    (serpentineLattice P h).length =
      ((latticeMaxJ P h - latticeMinJ P h).toNat + 1) *
        ((latticeMaxI P h - latticeMinI P h).toNat + 1) := by
  rw [serpentineLattice_def, List.length_flatMap]
  set nJ := (latticeMaxJ P h - latticeMinJ P h).toNat + 1
  set nI := (latticeMaxI P h - latticeMinI P h).toNat + 1
  set iAsc := (List.range nI).map fun m : ℕ ↦ latticeMinI P h + (m : ℤ)
  have hiAsc : iAsc.length = nI := by simp [iAsc]
  have hmap :
      List.map
        (fun k : ℕ ↦
          ((if k % 2 = 0 then iAsc else iAsc.reverse).map fun i : ℤ ↦
            pt2 ((i : ℝ) * h) (((latticeMinJ P h + (k : ℤ) : ℤ) : ℝ) * h)).length)
        (List.range nJ) =
      List.replicate nJ nI := by
    refine List.ext_getElem (by simp) fun idx h₁ h₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_replicate, List.length_map]
    split_ifs
    · exact hiAsc
    · rw [List.length_reverse, hiAsc]
  rw [hmap, List.sum_replicate_nat]

/-- Monotonicity of serpentine fallback lattice size: if `P₁ ⊆ P₂` with `P₁` nonempty, `P₂`
metrically bounded, and `0 < h`, then `serpentineLattice P₁ h` has at most as many grid points as
`serpentineLattice P₂ h`. -/
theorem length_serpentineLattice_mono {P₁ P₂ : Set (EuclideanSpace ℝ (Fin 2))} {h : ℝ}
    (hsub : P₁ ⊆ P₂) (hne : P₁.Nonempty) (hbdd : Bornology.IsBounded P₂) (hh : 0 < h) :
    (serpentineLattice P₁ h).length ≤ (serpentineLattice P₂ h).length := by
  have hminX : rectMinX P₂ ≤ rectMinX P₁ := by
    rw [rectMinX_def, rectMinX_def]
    exact csInf_le_csInf (bddBelow_coord_image_of_isBounded hbdd 0) (hne.image _)
      (Set.image_mono hsub)
  have hmaxX : rectMaxX P₁ ≤ rectMaxX P₂ := by
    rw [rectMaxX_def, rectMaxX_def]
    exact csSup_le_csSup (bddAbove_coord_image_of_isBounded hbdd 0) (hne.image _)
      (Set.image_mono hsub)
  have hminY : rectMinY P₂ ≤ rectMinY P₁ := by
    rw [rectMinY_def, rectMinY_def]
    exact csInf_le_csInf (bddBelow_coord_image_of_isBounded hbdd 1) (hne.image _)
      (Set.image_mono hsub)
  have hmaxY : rectMaxY P₁ ≤ rectMaxY P₂ := by
    rw [rectMaxY_def, rectMaxY_def]
    exact csSup_le_csSup (bddAbove_coord_image_of_isBounded hbdd 1) (hne.image _)
      (Set.image_mono hsub)
  have hiMin : latticeMinI P₂ h ≤ latticeMinI P₁ h := by
    rw [latticeMinI_def, latticeMinI_def]
    exact sub_le_sub_right (Int.floor_mono (div_le_div_of_nonneg_right hminX hh.le)) 1
  have hiMax : latticeMaxI P₁ h ≤ latticeMaxI P₂ h := by
    rw [latticeMaxI_def, latticeMaxI_def]
    have hceil := Int.ceil_mono (div_le_div_of_nonneg_right hmaxX hh.le)
    omega
  have hjMin : latticeMinJ P₂ h ≤ latticeMinJ P₁ h := by
    rw [latticeMinJ_def, latticeMinJ_def]
    exact sub_le_sub_right (Int.floor_mono (div_le_div_of_nonneg_right hminY hh.le)) 1
  have hjMax : latticeMaxJ P₁ h ≤ latticeMaxJ P₂ h := by
    rw [latticeMaxJ_def, latticeMaxJ_def]
    have hceil := Int.ceil_mono (div_le_div_of_nonneg_right hmaxY hh.le)
    omega
  have hI :
      (latticeMaxI P₁ h - latticeMinI P₁ h).toNat ≤
        (latticeMaxI P₂ h - latticeMinI P₂ h).toNat :=
    Int.toNat_le_toNat (by omega)
  have hJ :
      (latticeMaxJ P₁ h - latticeMinJ P₁ h).toNat ≤
        (latticeMaxJ P₂ h - latticeMinJ P₂ h).toNat :=
    Int.toNat_le_toNat (by omega)
  rw [length_serpentineLattice_eq, length_serpentineLattice_eq]
  exact Nat.mul_le_mul (Nat.add_le_add_right hJ 1) (Nat.add_le_add_right hI 1)

/-- Inductive soundness and finite-step bound for `runNormalLoop`: whenever `ξ.source` belongs to
the current clipped planning polygon and every retained reading `(r.1, r.2) ∈ readings` contains
`ξ.source` in its bearing wedge within distance `ξ.recvRadius`, `runNormalLoop` never encounters
`.noSignal` during normal sensing, terminates within `p.ρ` of `ξ.source`, and performs at most
`rem` normal readings plus one serpentine fallback scan. -/
theorem runNormalLoop_spec {p : LocalizationParams} {ξ : MissionScenario}
    {A₁ Acurr : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ}
    {rem stepIdx : ℕ}
    {readings extra : List (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {accSubseq : List (EuclideanSpace ℝ (Fin 2))}
    (hp : SensingAssumptions p)
    (hG_poly : ξ.source ∈ clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra)
    (hreadings : ∀ r ∈ readings,
      ξ.source ∈ bearingWedge r.1 r.2 p.α ∧ ‖ξ.source - r.1‖ ≤ ξ.recvRadius)
    (hR : p.rMin ≤ ξ.recvRadius)
    (herr : ∀ k, |ξ.errSeq k| ≤ p.α) :
    let tr := runNormalLoop p ξ A₁ θ₁ rem stepIdx Acurr readings extra accSubseq
    tr.initialPoint = A₁ ∧
      ‖ξ.source - tr.terminalPoint‖ ≤ p.ρ ∧
      successIndicator p.ρ tr ξ.source = 1 ∧
      tr.subsequentPoints.length ≤
        accSubseq.length + rem +
          (serpentineLattice
            (clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra) p.h).length := by
  induction rem generalizing stepIdx Acurr readings extra accSubseq with
  | zero =>
      unfold runNormalLoop
      set Ω := wedgeIntersection p.α readings
      set poly := clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
      by_cases hstop : IsCertifiedStop p.ρ p.δ Ω
      · rw [dite_eq_left hstop]
        have hG_Ω : ξ.source ∈ Ω := mem_wedgeIntersection_iff.mpr fun r hr ↦ (hreadings r hr).1
        have hdist : ‖ξ.source - enclosingCenter Ω hstop.1 hstop.2.1‖ ≤ p.ρ := by
          have hle := norm_sub_enclosingCenter_le hstop.1 hstop.2.1 hG_Ω
          linarith [hstop.2.2, hp.δ_nonneg]
        refine ⟨rfl, hdist, successIndicator_eq_one_iff.mpr hdist, ?_⟩
        dsimp only
        omega
      · rw [dite_eq_right hstop]
        dsimp only
        have hbdd_poly := isBounded_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
        obtain ⟨pt, hpt_mem, hpt_le, -⟩ :=
          exists_mem_serpentineLattice_observe_closeRange hG_poly hbdd_poly hp.h_pos
            hp.half_diag_le_rNear
        obtain ⟨hfb_dist, hfb_len⟩ :=
          runFallback_closeRange (p := p) (ξ := ξ) (initPt := A₁) (acc := accSubseq)
            ⟨pt, hpt_mem, hpt_le⟩
        have hρ : ‖ξ.source -
            (runFallback p ξ A₁ accSubseq (serpentineLattice poly p.h)).terminalPoint‖ ≤ p.ρ :=
          hfb_dist.trans hp.rNear_le_ρ
        refine ⟨runFallback_initialPoint _ _ _ _ _, hρ, successIndicator_eq_one_iff.mpr hρ, ?_⟩
        omega
  | succ rem' ih =>
      rw [runNormalLoop]
      set Ω := wedgeIntersection p.α readings
      set poly := clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
      have hbdd_poly := isBounded_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
      by_cases hstop : IsCertifiedStop p.ρ p.δ Ω
      · rw [dite_eq_left hstop]
        have hG_Ω : ξ.source ∈ Ω := mem_wedgeIntersection_iff.mpr fun r hr ↦ (hreadings r hr).1
        have hdist : ‖ξ.source - enclosingCenter Ω hstop.1 hstop.2.1‖ ≤ p.ρ := by
          have hle := norm_sub_enclosingCenter_le hstop.1 hstop.2.1 hG_Ω
          linarith [hstop.2.2, hp.δ_nonneg]
        refine ⟨rfl, hdist, successIndicator_eq_one_iff.mpr hdist, ?_⟩
        dsimp only
        omega
      · rw [dite_eq_right hstop]
        dsimp only
        cases hsel : selectNextCandidate p A₁ θ₁ Acurr readings extra (A₁ :: accSubseq) with
        | none =>
            dsimp only
            obtain ⟨pt, hpt_mem, hpt_le, -⟩ :=
              exists_mem_serpentineLattice_observe_closeRange hG_poly hbdd_poly hp.h_pos
                hp.half_diag_le_rNear
            obtain ⟨hfb_dist, hfb_len⟩ :=
              runFallback_closeRange (p := p) (ξ := ξ) (initPt := A₁) (acc := accSubseq)
                ⟨pt, hpt_mem, hpt_le⟩
            have hρ : ‖ξ.source -
                (runFallback p ξ A₁ accSubseq (serpentineLattice poly p.h)).terminalPoint‖ ≤ p.ρ :=
              hfb_dist.trans hp.rNear_le_ρ
            refine ⟨runFallback_initialPoint _ _ _ _ _, hρ, successIndicator_eq_one_iff.mpr hρ, ?_⟩
            omega
        | some qNext =>
            dsimp only
            obtain ⟨_, _, hadm⟩ := selectNextCandidate_mem hsel
            have hcomp_poly : IsCompact poly :=
              Metric.isCompact_of_isClosed_isBounded
                (isClosed_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra) hbdd_poly
            have hconv_poly : Convex ℝ poly :=
              convex_clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax extra
            have hverts_eq :
                ((finite_extremePoints_clippedPlanningPolygon
                  p.a p.rNear A₁ θ₁ p.α p.rMax extra).toFinset :
                  Set (EuclideanSpace ℝ (Fin 2))) = poly.extremePoints ℝ :=
              Set.Finite.coe_toFinset _
            obtain ⟨hq_dist, hq_usable⟩ :=
              admissibleCandidate_usable (rNear := p.rNear) hadm hp.rMin_pos hp.α_pos
                hp.α_lt_pi_div_two hR hG_poly hverts_eq hcomp_poly hconv_poly hreadings
            have hus_step := hq_usable (ξ.errSeq stepIdx)
            cases hobs : observe p.rNear ξ.recvRadius ξ.source qNext (ξ.errSeq stepIdx) with
            | closeRange =>
                dsimp only
                have hclose : ‖ξ.source - qNext‖ ≤ p.rNear := observe_eq_closeRange_iff.mp hobs
                have hρ : ‖ξ.source - qNext‖ ≤ p.ρ := hclose.trans hp.rNear_le_ρ
                refine ⟨rfl, hρ, successIndicator_eq_one_iff.mpr hρ, ?_⟩
                simp only [List.length_append, List.length_singleton]
                omega
            | normal θNext =>
                dsimp only
                obtain ⟨-, hGq_R, hGW_next, -⟩ :=
                  observe_normal_spec hobs hp.rNear_nonneg (herr stepIdx) hp.α_pos
                    hp.α_lt_pi_div_two
                have hG_poly' :
                    ξ.source ∈ clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax
                      ((qNext, θNext) :: extra) := by
                  rw [clippedPlanningPolygon_cons]
                  exact ⟨hG_poly, hGW_next⟩
                have hreadings' : ∀ r ∈ (qNext, θNext) :: readings,
                    ξ.source ∈ bearingWedge r.1 r.2 p.α ∧ ‖ξ.source - r.1‖ ≤ ξ.recvRadius := by
                  intro r hr
                  rcases List.mem_cons.mp hr with rfl | hr_old
                  · exact ⟨hGW_next, hGq_R⟩
                  · exact hreadings r hr_old
                obtain ⟨hinit', hρ', hsucc', hlen'⟩ :=
                  ih (stepIdx := stepIdx + 1) (Acurr := qNext) (accSubseq := accSubseq ++ [qNext])
                    hG_poly' hreadings'
                have hsub_poly :
                    clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax
                      ((qNext, θNext) :: extra) ⊆ poly := by
                  rw [clippedPlanningPolygon_cons]
                  exact Set.inter_subset_left
                have hlat_le :
                    (serpentineLattice
                      (clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax
                        ((qNext, θNext) :: extra)) p.h).length ≤
                      (serpentineLattice poly p.h).length :=
                  length_serpentineLattice_mono hsub_poly ⟨ξ.source, hG_poly'⟩ hbdd_poly hp.h_pos
                refine ⟨hinit', hρ', hsucc', ?_⟩
                simp only [List.length_append, List.length_singleton] at hlen'
                omega
            | noSignal =>
                rw [hobs] at hus_step
                exact False.elim (ObsFeedback.not_isUsable_noSignal hus_step)

/-- Planning-polygon completion guarantee: under `SensingAssumptions p`, if the initial planning
polygon contains `ξ.source`, `p.rMin ≤ ξ.recvRadius`, `‖ξ.source - A₁‖ ≤ ξ.recvRadius`, all
subsequent bearing errors are bounded by `p.α`, and `q` belongs to `threeDiskSafeRegion`, then
`runPolicy p A₁ θ₁ q ξ` terminates within `p.ρ` of `ξ.source` (`S_π(q; ξ) = 1`) in finitely many
readings. -/
theorem policy_completion_guarantee_of_polygon {p : LocalizationParams}
    {A₁ q : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ} {ξ : MissionScenario}
    (hp : SensingAssumptions p)
    (hG_poly : ξ.source ∈ initialPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax)
    (hR : p.rMin ≤ ξ.recvRadius)
    (hGA₁ : ‖ξ.source - A₁‖ ≤ ξ.recvRadius)
    (herr : ∀ k, |ξ.errSeq k| ≤ p.α)
    (hq : q ∈ threeDiskSafeRegion A₁ θ₁ p.rMin p.α) :
    let tr := runPolicy p A₁ θ₁ q ξ
    tr.initialPoint = A₁ ∧
      ‖ξ.source - tr.terminalPoint‖ ≤ p.ρ ∧
      successIndicator p.ρ tr ξ.source = 1 ∧
      tr.additionalReadings ≤
        8 +
          (serpentineLattice
            (initialPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax) p.h).length := by
  have hGW₁ : ξ.source ∈ bearingWedge A₁ θ₁ p.α := (mem_initialPlanningPolygon_iff.mp hG_poly).1
  have hG_sec : ξ.source ∈ enlargedSector A₁ θ₁ p.α ξ.recvRadius := by
    rw [enlargedSector_eq_bearingWedge_inter_closedBall hp.α_pos hp.α_lt_pi_div_two]
    exact ⟨hGW₁, Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  have hq_usable : (observe p.rNear ξ.recvRadius ξ.source q (ξ.errSeq 0)).isUsable :=
    (usable_observe_of_mem_threeDiskSafeRegion hp.rMin_pos hp.α_pos hp.α_lt_pi_div_two
      hG_sec ⟨hR, le_rfl⟩ hGA₁ hq).2.2 (ξ.errSeq 0)
  rw [runPolicy_def]
  cases hobs : observe p.rNear ξ.recvRadius ξ.source q (ξ.errSeq 0) with
  | closeRange =>
      dsimp only
      have hclose : ‖ξ.source - q‖ ≤ p.rNear := observe_eq_closeRange_iff.mp hobs
      have hρ : ‖ξ.source - q‖ ≤ p.ρ := hclose.trans hp.rNear_le_ρ
      refine ⟨rfl, hρ, successIndicator_eq_one_iff.mpr hρ, ?_⟩
      rw [MissionTrace.additionalReadings_def]
      simp only [List.length_singleton]
      omega
  | normal θ₂ =>
      dsimp only
      obtain ⟨-, hGq_R, hGW₂, -⟩ :=
        observe_normal_spec hobs hp.rNear_nonneg (herr 0) hp.α_pos hp.α_lt_pi_div_two
      have hG_clip :
          ξ.source ∈ clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax [(q, θ₂)] :=
        mem_clippedPlanningPolygon_of_source hG_poly fun r hr ↦ by
          rw [List.mem_singleton] at hr
          exact hr ▸ hGW₂
      have hreadings : ∀ r ∈ [(q, θ₂), (A₁, θ₁)],
          ξ.source ∈ bearingWedge r.1 r.2 p.α ∧ ‖ξ.source - r.1‖ ≤ ξ.recvRadius := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨hGW₂, hGq_R⟩
        · exact ⟨hGW₁, hGA₁⟩
      obtain ⟨hinit, hρ, hsucc, hlen⟩ :=
        runNormalLoop_spec (rem := 7) (stepIdx := 1) (Acurr := q) (accSubseq := [q])
          hp hG_clip hreadings hR herr
      have hlat_le :
          (serpentineLattice
            (clippedPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax [(q, θ₂)]) p.h).length ≤
            (serpentineLattice
              (initialPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax) p.h).length := by
        refine length_serpentineLattice_mono ?_ ⟨ξ.source, hG_clip⟩
          (isBounded_initialPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax) hp.h_pos
        rw [clippedPlanningPolygon_def]
        exact Set.inter_subset_left
      refine ⟨hinit, hρ, hsucc, ?_⟩
      rw [MissionTrace.additionalReadings_def]
      simp only [List.length_singleton] at hlen
      omega
  | noSignal =>
      rw [hobs] at hq_usable
      exact False.elim (ObsFeedback.not_isUsable_noSignal hq_usable)

/-- Complete policy completion guarantee: under `SensingAssumptions p`, for every reception-safe
second observation point `q ∈ threeDiskSafeRegion A₁ θ₁ p.rMin p.α` and every consistent scenario
`ξ` (`ConsistentScenario p A₁ θ₁ ξ`), `runPolicy p A₁ θ₁ q ξ` achieves terminal service within
radius `p.ρ` of `ξ.source` (`S_π(q; ξ) = 1`) in finitely many readings with nonnegative mission
time whenever `0 ≤ p.τM` and `0 ≤ p.τT`. -/
theorem policy_completion_guarantee {p : LocalizationParams}
    {A₁ q : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ} {ξ : MissionScenario}
    (hp : SensingAssumptions p)
    (hξ : ConsistentScenario p A₁ θ₁ ξ)
    (hq : q ∈ threeDiskSafeRegion A₁ θ₁ p.rMin p.α) :
    let tr := runPolicy p A₁ θ₁ q ξ
    successIndicator p.ρ tr ξ.source = 1 ∧
      ‖ξ.source - tr.terminalPoint‖ ≤ p.ρ ∧
      tr.additionalReadings ≤
        8 + (serpentineLattice (initialPlanningPolygon p.a p.rNear A₁ θ₁ p.α p.rMax) p.h).length ∧
      (0 ≤ p.τM → 0 ≤ p.τT → 0 ≤ tr.missionTime p.vM p.τM p.τT) := by
  obtain ⟨-, hρ, hsucc, hlen⟩ :=
    policy_completion_guarantee_of_polygon hp (hξ.mem_initialPlanningPolygon hp)
      hξ.2.1.1 hξ.dist_le_recvRadius hξ.errSeq_abs_le hq
  exact ⟨hsucc, hρ, hlen, fun hτM hτT ↦
    MissionTrace.missionTime_nonneg _ hp.vM_pos hτM hτT⟩

/-- Expected remaining mission time `f_π(q) = ∫ ξ, T_π(q; ξ) ∂μ` of candidate second observation
point `q` under fixed continuation policy `runPolicy` and scenario distribution `μ`. -/
noncomputable def expectedMissionTime (p : LocalizationParams)
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (μ : Measure MissionScenario) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ ξ, (runPolicy p A₁ θ₁ q ξ).missionTime p.vM p.τM p.τT ∂μ

/-- Unfolding equation for `expectedMissionTime`. -/
theorem expectedMissionTime_def (p : LocalizationParams)
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (μ : Measure MissionScenario) (q : EuclideanSpace ℝ (Fin 2)) :
    expectedMissionTime p A₁ θ₁ μ q =
      ∫ ξ, (runPolicy p A₁ θ₁ q ξ).missionTime p.vM p.τM p.τT ∂μ := by
  rfl

/-- Under a probability measure `μ`, positive speed `0 < p.vM`, nonnegative reading duration
`0 ≤ p.τM`, and integrability of mission completion time, `expectedMissionTime` is bounded below by
the terminal service duration `p.τT`. -/
theorem le_expectedMissionTime_of_isProbabilityMeasure {p : LocalizationParams}
    {A₁ q : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ} {μ : Measure MissionScenario}
    [IsProbabilityMeasure μ] (hv : 0 < p.vM) (hτM : 0 ≤ p.τM)
    (hint : Integrable (fun ξ ↦ (runPolicy p A₁ θ₁ q ξ).missionTime p.vM p.τM p.τT) μ) :
    p.τT ≤ expectedMissionTime p A₁ θ₁ μ q := by
  rw [expectedMissionTime_def]
  have hconst : ∫ _ : MissionScenario, p.τT ∂μ = p.τT := by simp
  refine hconst.symm.trans_le ?_
  refine integral_mono (integrable_const p.τT) hint fun ξ ↦ ?_
  rw [MissionTrace.missionTime_def]
  have hpath : 0 ≤ (runPolicy p A₁ θ₁ q ξ).pathLength / p.vM :=
    div_nonneg (MissionTrace.pathLength_nonneg _) hv.le
  have hread : 0 ≤ p.τM * ((runPolicy p A₁ θ₁ q ξ).additionalReadings : ℝ) :=
    mul_nonneg hτM (Nat.cast_nonneg _)
  linarith

/-- Hard-constrained feasible set of reception-safe second observation candidates `q ∈ 𝒞_safe`
satisfying `S_π(q; ξ) = 1` across every consistent scenario `ξ`. -/
def hardFeasibleSet (p : LocalizationParams) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {q ∈ threeDiskSafeRegion A₁ θ₁ p.rMin p.α |
    ∀ ξ, ConsistentScenario p A₁ θ₁ ξ →
      successIndicator p.ρ (runPolicy p A₁ θ₁ q ξ) ξ.source = 1}

/-- Unfolding equation for `hardFeasibleSet`. -/
theorem hardFeasibleSet_def (p : LocalizationParams) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    hardFeasibleSet p A₁ θ₁ =
      {q ∈ threeDiskSafeRegion A₁ θ₁ p.rMin p.α |
        ∀ ξ, ConsistentScenario p A₁ θ₁ ξ →
          successIndicator p.ρ (runPolicy p A₁ θ₁ q ξ) ξ.source = 1} := by
  rfl

/-- Membership characterization for `hardFeasibleSet`. -/
@[simp, grind =]
theorem mem_hardFeasibleSet_iff {p : LocalizationParams} {A₁ q : EuclideanSpace ℝ (Fin 2)}
    {θ₁ : ℝ} :
    q ∈ hardFeasibleSet p A₁ θ₁ ↔
      q ∈ threeDiskSafeRegion A₁ θ₁ p.rMin p.α ∧
        ∀ ξ, ConsistentScenario p A₁ θ₁ ξ →
          successIndicator p.ρ (runPolicy p A₁ θ₁ q ξ) ξ.source = 1 := by
  rfl

/-- Under `SensingAssumptions p`, the hard success constraint `∀ ξ ∈ Ξ, S_π(q; ξ) = 1` is
automatically satisfied on `threeDiskSafeRegion`, so `hardFeasibleSet` coincides with
`threeDiskSafeRegion`. -/
theorem threeDiskSafeRegion_eq_hardFeasibleSet {p : LocalizationParams}
    (hp : SensingAssumptions p) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    hardFeasibleSet p A₁ θ₁ = threeDiskSafeRegion A₁ θ₁ p.rMin p.α := by
  ext q
  rw [mem_hardFeasibleSet_iff]
  exact ⟨fun h ↦ h.1, fun hq ↦ ⟨hq, fun ξ hξ ↦ (policy_completion_guarantee hp hξ hq).1⟩⟩

/-- Equivalence of hard-constrained and safe-region conditional time minimization: under
`SensingAssumptions p`, `q*` minimizes `expectedMissionTime` over `hardFeasibleSet` if and only if
`q*` minimizes `expectedMissionTime` over `threeDiskSafeRegion`. -/
theorem isMinOn_expectedMissionTime_hardFeasibleSet_iff {p : LocalizationParams}
    (hp : SensingAssumptions p) (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ)
    (μ : Measure MissionScenario) (qStar : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (expectedMissionTime p A₁ θ₁ μ) (hardFeasibleSet p A₁ θ₁) qStar ↔
      IsMinOn (expectedMissionTime p A₁ θ₁ μ) (threeDiskSafeRegion A₁ θ₁ p.rMin p.α) qStar := by
  rw [threeDiskSafeRegion_eq_hardFeasibleSet hp A₁ θ₁]

/-! ### 4. Concrete Benchmark Intended-Domain Instantiations (`C1`–`C5`) -/

/-- Explicit noiseless mission scenario in geometry `C1` at `witnessSourceC1` with reception radius
`benchmarkRMin`. -/
noncomputable def benchmarkScenarioC1 : MissionScenario :=
  ⟨witnessSourceC1, benchmarkRMin, 0, fun _ ↦ 0⟩

/-- Explicit noiseless mission scenario in reference geometry `C2` at `witnessSourceC2` with
reception radius `benchmarkRMin`. -/
noncomputable def benchmarkScenarioC2 : MissionScenario :=
  ⟨witnessSourceC2, benchmarkRMin, 0, fun _ ↦ 0⟩

/-- Explicit noiseless mission scenario in geometry `C3` at `witnessSourceC3` with reception radius
`benchmarkRMin`. -/
noncomputable def benchmarkScenarioC3 : MissionScenario :=
  ⟨witnessSourceC3, benchmarkRMin, 0, fun _ ↦ 0⟩

/-- Explicit noiseless mission scenario in geometry `C4` at `witnessSourceC4` with reception radius
`benchmarkRMin`. -/
noncomputable def benchmarkScenarioC4 : MissionScenario :=
  ⟨witnessSourceC4, benchmarkRMin, 0, fun _ ↦ 0⟩

/-- Explicit noiseless mission scenario in geometry `C5` at `witnessSourceC5` with reception radius
`benchmarkRMin`. -/
noncomputable def benchmarkScenarioC5 : MissionScenario :=
  ⟨witnessSourceC5, benchmarkRMin, 0, fun _ ↦ 0⟩

/-- Unfolding equation for `benchmarkScenarioC2`. -/
theorem benchmarkScenarioC2_def :
    benchmarkScenarioC2 = ⟨witnessSourceC2, benchmarkRMin, 0, fun _ ↦ 0⟩ := by
  rfl

private lemma consistentScenario_benchmark_noiseless
    {G A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ : ℝ}
    (hprior : G ∈ priorSourceSet benchmarkDomainRadius benchmarkRNear A₁ θ₁
      benchmarkAlpha benchmarkRMax)
    (hobs : observe benchmarkRNear benchmarkRMin G A₁ 0 = .normal θ₁) :
    ConsistentScenario benchmarkParams A₁ θ₁ ⟨G, benchmarkRMin, 0, fun _ ↦ 0⟩ := by
  rw [consistentScenario_iff_exists_observe_normal]
  refine ⟨(mem_priorSourceSet_iff.mp hprior).1, ⟨le_rfl, benchmarkRMin_le_rMax⟩,
    ?_, ⟨θ₁, hobs, rfl⟩, fun _ ↦ ?_⟩
  · simpa only [abs_zero, benchmarkParams_α] using benchmarkAlpha_pos.le
  · simpa only [abs_zero, benchmarkParams_α] using benchmarkAlpha_pos.le

/-- `benchmarkScenarioC1` is a consistent scenario in geometry `C1`. -/
theorem consistentScenario_benchmarkScenarioC1 :
    ConsistentScenario benchmarkParams geomC1.obsPos geomC1.firstBearing benchmarkScenarioC1 :=
  consistentScenario_benchmark_noiseless witnessSourceC1_mem_priorSourceSet
    (observe_witnessSourceC1_eq_normal ⟨le_rfl, benchmarkRMin_le_rMax⟩)

/-- `benchmarkScenarioC2` is a consistent scenario in reference geometry `C2`. -/
theorem consistentScenario_benchmarkScenarioC2 :
    ConsistentScenario benchmarkParams geomC2.obsPos geomC2.firstBearing benchmarkScenarioC2 :=
  consistentScenario_benchmark_noiseless witnessSourceC2_mem_priorSourceSet
    (observe_witnessSourceC2_eq_normal ⟨le_rfl, benchmarkRMin_le_rMax⟩)

/-- `benchmarkScenarioC3` is a consistent scenario in geometry `C3`. -/
theorem consistentScenario_benchmarkScenarioC3 :
    ConsistentScenario benchmarkParams geomC3.obsPos geomC3.firstBearing benchmarkScenarioC3 :=
  consistentScenario_benchmark_noiseless witnessSourceC3_mem_priorSourceSet
    (observe_witnessSourceC3_eq_normal ⟨le_rfl, benchmarkRMin_le_rMax⟩)

/-- `benchmarkScenarioC4` is a consistent scenario in geometry `C4`. -/
theorem consistentScenario_benchmarkScenarioC4 :
    ConsistentScenario benchmarkParams geomC4.obsPos geomC4.firstBearing benchmarkScenarioC4 :=
  consistentScenario_benchmark_noiseless witnessSourceC4_mem_priorSourceSet
    (observe_witnessSourceC4_eq_normal ⟨le_rfl, benchmarkRMin_le_rMax⟩)

/-- `benchmarkScenarioC5` is a consistent scenario in geometry `C5`. -/
theorem consistentScenario_benchmarkScenarioC5 :
    ConsistentScenario benchmarkParams geomC5.obsPos geomC5.firstBearing benchmarkScenarioC5 :=
  consistentScenario_benchmark_noiseless witnessSourceC5_mem_priorSourceSet
    (observe_witnessSourceC5_eq_normal ⟨le_rfl, benchmarkRMin_le_rMax⟩)

/-- Certified policy completion (`S_π = 1`) for the selected point in geometry `C1` on
`benchmarkScenarioC1`. -/
theorem policy_completion_benchmarkC1 :
    successIndicator benchmarkRho
      (runPolicy benchmarkParams geomC1.obsPos geomC1.firstBearing
        geomC1.selectedPoint benchmarkScenarioC1)
      witnessSourceC1 = 1 :=
  (policy_completion_guarantee benchmarkParams_sensingAssumptions
    consistentScenario_benchmarkScenarioC1 geomC1_selectedPoint_mem_threeDiskSafeRegion).1

/-- Certified policy completion (`S_π = 1`) for the selected point in reference geometry `C2` on
`benchmarkScenarioC2`. -/
theorem policy_completion_benchmarkC2 :
    successIndicator benchmarkRho
      (runPolicy benchmarkParams geomC2.obsPos geomC2.firstBearing
        geomC2.selectedPoint benchmarkScenarioC2)
      witnessSourceC2 = 1 :=
  (policy_completion_guarantee benchmarkParams_sensingAssumptions
    consistentScenario_benchmarkScenarioC2 geomC2_selectedPoint_mem_threeDiskSafeRegion).1

/-- Certified policy completion (`S_π = 1`) for the selected point in geometry `C3` on
`benchmarkScenarioC3`. -/
theorem policy_completion_benchmarkC3 :
    successIndicator benchmarkRho
      (runPolicy benchmarkParams geomC3.obsPos geomC3.firstBearing
        geomC3.selectedPoint benchmarkScenarioC3)
      witnessSourceC3 = 1 :=
  (policy_completion_guarantee benchmarkParams_sensingAssumptions
    consistentScenario_benchmarkScenarioC3 geomC3_selectedPoint_mem_threeDiskSafeRegion).1

/-- Certified policy completion (`S_π = 1`) for the selected point in geometry `C4` on
`benchmarkScenarioC4`. -/
theorem policy_completion_benchmarkC4 :
    successIndicator benchmarkRho
      (runPolicy benchmarkParams geomC4.obsPos geomC4.firstBearing
        geomC4.selectedPoint benchmarkScenarioC4)
      witnessSourceC4 = 1 :=
  (policy_completion_guarantee benchmarkParams_sensingAssumptions
    consistentScenario_benchmarkScenarioC4 geomC4_selectedPoint_mem_threeDiskSafeRegion).1

/-- Certified policy completion (`S_π = 1`) for the selected point in geometry `C5` on
`benchmarkScenarioC5`. -/
theorem policy_completion_benchmarkC5 :
    successIndicator benchmarkRho
      (runPolicy benchmarkParams geomC5.obsPos geomC5.firstBearing
        geomC5.selectedPoint benchmarkScenarioC5)
      witnessSourceC5 = 1 :=
  (policy_completion_guarantee benchmarkParams_sensingAssumptions
    consistentScenario_benchmarkScenarioC5 geomC5_selectedPoint_mem_threeDiskSafeRegion).1

/-- Certified modulo-`2π` branch-cut completion in geometry `C5` (`θ₁ = π`): the lower-half-plane
source `G_wrap = A₁ + 200 • e(π + π / 360)` (`G_wrap_y < 0`, where `atan2 ∈ (-π, 0)`) belongs to
`priorSourceSet`, admits a modulo-`2π` `ConsistentScenario`, and completes with `S_π = 1` under
`runPolicy`. -/
theorem policy_completion_benchmarkC5_wrap :
    let GWrap := geomC5.obsPos + (200 : ℝ) • unitDir (Real.pi + Real.pi / 360)
    GWrap 1 < 0 ∧
      GWrap ∈ priorSourceSet benchmarkDomainRadius benchmarkRNear
        geomC5.obsPos geomC5.firstBearing benchmarkAlpha benchmarkRMax ∧
      ∃ R ε₁ errSeq,
        ConsistentScenario benchmarkParams geomC5.obsPos geomC5.firstBearing
          ⟨GWrap, R, ε₁, errSeq⟩ ∧
        successIndicator benchmarkRho
          (runPolicy benchmarkParams geomC5.obsPos geomC5.firstBearing
            geomC5.selectedPoint ⟨GWrap, R, ε₁, errSeq⟩)
          GWrap = 1 := by
  intro GWrap
  have hy : GWrap 1 < 0 := by
    have hsin_pos : 0 < Real.sin (Real.pi / 360) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hy_eq : GWrap 1 = -200 * Real.sin (Real.pi / 360) := by
      simp [GWrap, geomC5_obsPos, unitDir_apply_one, Real.sin_add, Real.sin_pi, Real.cos_pi]
    linarith
  have hW : GWrap ∈ bearingWedge geomC5.obsPos geomC5.firstBearing benchmarkAlpha := by
    rw [mem_bearingWedge_iff_exists_polar benchmarkAlpha_pos benchmarkAlpha_lt_pi_div_two]
    refine ⟨200, by norm_num, Real.pi / 360, ?_, by simp [GWrap, geomC5_firstBearing]⟩
    rw [benchmarkAlpha_def]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hdist : ‖GWrap - geomC5.obsPos‖ = 200 := by
    simp [GWrap, norm_smul, norm_unitDir]
  have hdom : GWrap ∈ sourceDomain benchmarkDomainRadius := by
    rw [mem_sourceDomain_iff, benchmarkDomainRadius_def]
    calc
      ‖GWrap‖ ≤ ‖geomC5.obsPos‖ + ‖(200 : ℝ) • unitDir (Real.pi + Real.pi / 360)‖ :=
        norm_add_le _ _
      _ = 1500 + 200 := by
        rw [geomC5_obsPos, norm_pt2, zero_pow two_ne_zero, add_zero,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1500), norm_smul, norm_unitDir]
        norm_num
      _ ≤ 1800 := by norm_num
  have hprior : GWrap ∈ priorSourceSet benchmarkDomainRadius benchmarkRNear
      geomC5.obsPos geomC5.firstBearing benchmarkAlpha benchmarkRMax := by
    rw [mem_priorSourceSet_iff, hdist, benchmarkRNear_def, benchmarkRMax_def]
    exact ⟨hdom, hW, by norm_num, by norm_num⟩
  obtain ⟨R, ε₁, errSeq, hξ⟩ :=
    (exists_consistentScenario_iff_mem_priorSourceSet benchmarkParams_sensingAssumptions).mpr hprior
  exact ⟨hy, hprior, R, ε₁, errSeq, hξ,
    (policy_completion_guarantee benchmarkParams_sensingAssumptions hξ
      geomC5_selectedPoint_mem_threeDiskSafeRegion).1⟩

end BearingLocalization

end
