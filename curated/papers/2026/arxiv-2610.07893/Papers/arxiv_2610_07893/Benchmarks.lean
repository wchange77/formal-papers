module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ao Xiao, Fangfang Zhou, and Qiteng Guo, "Time-Efficient Active Bearing-Only Localization with
Reception and Coverage Guarantees", arXiv:2610.07893v1, https://arxiv.org/abs/2610.07893.
Original paper copyright (c) 2026 Ao Xiao, Fangfang Zhou, and Qiteng Guo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_07893.Reception

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical Benchmark Parameters, Initial Geometries, and Reception Certification

Numerical simulation parameters, trigonometric safe-filter bounds at one-degree bearing error,
certified candidate and selected second-observation locations across all five initial geometries
`C1`–`C5` and three prescribed alternatives, intended-domain non-vacuity of the first-observation
possible source set, and exact first-bearing ray extents for
Ao Xiao, Fangfang Zhou, and Qiteng Guo, *Time-Efficient Active Bearing-Only Localization with
Reception and Coverage Guarantees* (`arXiv:2610.07893v1`, Section V).

## Main declarations

- **Benchmark sensing, terminal, and fallback parameters**:
  - `BearingLocalization.benchmarkDomainRadius`, `BearingLocalization.benchmarkRNear`,
    `BearingLocalization.benchmarkRMin`, `BearingLocalization.benchmarkRMax`,
    `BearingLocalization.benchmarkRho`, `BearingLocalization.benchmarkDelta`,
    `BearingLocalization.benchmarkAlpha`, `BearingLocalization.benchmarkSpeed`,
    `BearingLocalization.benchmarkReadingTime`, `BearingLocalization.benchmarkTerminalTime`,
    `BearingLocalization.benchmarkLatticeSpacing`.
  - Standing positivity, ordering, angular, and fallback-lattice covering bounds:
    `BearingLocalization.benchmarkRNear_le_rho`,
    `BearingLocalization.benchmarkRMin_le_rMax`,
    `BearingLocalization.benchmarkDelta_lt_rho`,
    `BearingLocalization.benchmarkAlpha_pos`,
    `BearingLocalization.benchmarkAlpha_lt_pi_div_two`,
    `BearingLocalization.benchmarkLatticeSpacing_half_diag_le_rNear`.
- **Trigonometric bounds at `α = π / 180` and rational safe-filter criterion**:
  - `BearingLocalization.sin_benchmarkAlpha_lt`, `BearingLocalization.cos_benchmarkAlpha_gt`,
    `BearingLocalization.twoIneqFilter_benchmark_of_rat`,
    `BearingLocalization.fromLocalCoords_mem_benchmarkThreeDiskSafeRegion_iff`,
    `BearingLocalization.benchmarkThreeDiskSafeRegion_subset_exactRecvRegion`.
- **Initial geometries `C1`–`C5` and prescribed comparison alternatives**:
  - `BearingLocalization.BenchmarkGeometry`, `BearingLocalization.BenchmarkGeometry.selectedPoint`,
    `BearingLocalization.geomC1`, `BearingLocalization.geomC2`, `BearingLocalization.geomC3`,
    `BearingLocalization.geomC4`, `BearingLocalization.geomC5`.
  - Reference-case initial move length and global coordinates:
    `BearingLocalization.norm_geomC2_selectedPoint_sub_obsPos`,
    `BearingLocalization.norm_geomC2_selectedPoint_sub_obsPos_bounds`,
    `BearingLocalization.geomC2_selectedPoint_coords_bounds`,
    `BearingLocalization.geomC2_selectedPoint_mem_candidatePointsFromGrid`.
  - Safe-region and exact conditional reception certification for `C1`–`C5`:
    `BearingLocalization.geomC1_selectedPoint_mem_threeDiskSafeRegion` through
    `BearingLocalization.geomC5_selectedPoint_mem_threeDiskSafeRegion`,
    `BearingLocalization.geomC1_selectedPoint_mem_exactRecvRegion` through
    `BearingLocalization.geomC5_selectedPoint_mem_exactRecvRegion`.
  - Prescribed comparison coordinates (`Lateral`, `Distant`, `Short`):
    `BearingLocalization.prescribedLateralCoords`, `BearingLocalization.prescribedDistantCoords`,
    `BearingLocalization.prescribedShortCoords`,
    `BearingLocalization.twoIneqFilter_prescribedLateral`,
    `BearingLocalization.twoIneqFilter_prescribedDistant`,
    `BearingLocalization.twoIneqFilter_prescribedShort`,
    `BearingLocalization.prescribedLateral_mem_threeDiskSafeRegion`,
    `BearingLocalization.prescribedDistant_mem_threeDiskSafeRegion`,
    `BearingLocalization.prescribedShort_mem_threeDiskSafeRegion`.
- **Intended-domain inhabitation and exact first-bearing ray extents (`C1`–`C5`)**:
  - `BearingLocalization.add_smul_unitDir_mem_priorSourceSet_iff`.
  - `BearingLocalization.witnessSourceC1` through `BearingLocalization.witnessSourceC5`,
    `BearingLocalization.witnessSourceC1_mem_priorSourceSet` through
    `BearingLocalization.witnessSourceC5_mem_priorSourceSet`,
    `BearingLocalization.priorSourceSet_geomC1_nonempty` through
    `BearingLocalization.priorSourceSet_geomC5_nonempty`,
    `BearingLocalization.observe_witnessSourceC1_eq_normal` through
    `BearingLocalization.observe_witnessSourceC5_eq_normal`.
  - Exact ray-extent characterizations along `unitDir g.firstBearing`:
    `BearingLocalization.geomC1_ray_mem_priorSourceSet_iff`,
    `BearingLocalization.geomC2RayExtent`, `BearingLocalization.geomC2RayExtent_bounds`,
    `BearingLocalization.geomC2_ray_mem_priorSourceSet_iff`,
    `BearingLocalization.geomC3_ray_mem_priorSourceSet_iff`,
    `BearingLocalization.sqrt_990000_bounds`,
    `BearingLocalization.geomC4_ray_mem_priorSourceSet_iff`,
    `BearingLocalization.geomC5_ray_mem_priorSourceSet_iff`.

## Source correspondence

- `main.tex` (`arXiv:2610.07893v1`), Section IV-C (`line 233`),
  Section IV-D (`line 237`), and Section V-A (`lines 271–291`, ):
  - Simulation constants $a = 1800\ \mathrm{m}$, $r_{\mathrm{near}} = 5\ \mathrm{m}$,
    $R_{\min} = 1000\ \mathrm{m}$, $R_{\max} = 1500\ \mathrm{m}$, $\rho = 20\ \mathrm{m}$,
    $\delta = 0.01\ \mathrm{m}$, $\alpha = 1^\circ$, $v_{\mathrm{m}} = 5\ \mathrm{m/s}$,
    $\tau_m = 5\ \mathrm{s}$, $\tau_t = 5\ \mathrm{s}$, and fallback lattice spacing
    $h = 3\ \mathrm{m}$ (`h\sqrt{2}/2 \le r_{\mathrm{near}}`):
    `BearingLocalization.benchmarkDomainRadius` through
    `BearingLocalization.benchmarkLatticeSpacing_half_diag_le_rNear`.
- Section V-B (`lines 327–331`):
  - Reference geometry `C2` ($A_1 = (1500, 0)$, $\theta_1 = 0.4^\circ$), selected local coordinates
    $(106, -34)\ \mathrm{m}$, global location $A_2^* \approx (1606.235, -33.259)\ \mathrm{m}$, and
    initial move distance $\sqrt{106^2 + (-34)^2} = \sqrt{12392} \approx 111.32\ \mathrm{m}$:
    `BearingLocalization.geomC2`, `BearingLocalization.norm_geomC2_selectedPoint_sub_obsPos`,
    `BearingLocalization.norm_geomC2_selectedPoint_sub_obsPos_bounds`,
    `BearingLocalization.geomC2_selectedPoint_coords_bounds`,
    `BearingLocalization.geomC2_selectedPoint_mem_candidatePointsFromGrid`.
- Section V-C (`lines 333–337`):
  - Prescribed comparison designs in local coordinates — lateral $(100, 120)\ \mathrm{m}$, distant
    $(300, 300)\ \mathrm{m}$, and short $(100, 20)\ \mathrm{m}$ — and their reception-safe
    admissibility: `BearingLocalization.prescribedLateralCoords`,
    `BearingLocalization.prescribedDistantCoords`, `BearingLocalization.prescribedShortCoords`,
    `BearingLocalization.prescribedLateral_mem_threeDiskSafeRegion`,
    `BearingLocalization.prescribedDistant_mem_threeDiskSafeRegion`,
    `BearingLocalization.prescribedShort_mem_threeDiskSafeRegion`.
- Section V-E (`lines 350–369`, ):
  - Five initial geometries `C1`–`C5`, safe-region and exact conditional reception membership of
    every selected point, explicit non-degenerate feasible source witnesses in $\mathcal{F}_1$, and
    exact first-bearing ray extents (`100`, `≈ 300`, `800`, `√990000 ≈ 995`, and `1500` m):
    `BearingLocalization.geomC1` through `BearingLocalization.geomC5`,
    `BearingLocalization.geomC1_selectedPoint_mem_exactRecvRegion` through
    `BearingLocalization.geomC5_selectedPoint_mem_exactRecvRegion`,
    `BearingLocalization.witnessSourceC1_mem_priorSourceSet` through
    `BearingLocalization.witnessSourceC5_mem_priorSourceSet`,
    `BearingLocalization.geomC1_ray_mem_priorSourceSet_iff` through
    `BearingLocalization.geomC5_ray_mem_priorSourceSet_iff`.

## Formalization Notes

None.
-/

public section

namespace BearingLocalization

/-! ### 1. Benchmark sensing, terminal, and fallback parameters -/

/-- Radius `a = 1800` (in meters) of the circular source domain `𝒟 = B(0, a)`. -/
def benchmarkDomainRadius : ℝ := 1800

/-- Close-range detection threshold `rNear = 5` (in meters). -/
def benchmarkRNear : ℝ := 5

/-- Known lower bound `RMin = 1000` (in meters) on the unknown reception radius `R`. -/
def benchmarkRMin : ℝ := 1000

/-- Known upper bound `RMax = 1500` (in meters) on the unknown reception radius `R`. -/
def benchmarkRMax : ℝ := 1500

/-- Required terminal service coverage radius `ρ = 20` (in meters). -/
def benchmarkRho : ℝ := 20

/-- Numerical stopping margin `δ = 1 / 100` (`0.01` meters) subtracted from `ρ`. -/
noncomputable def benchmarkDelta : ℝ := 1 / 100

/-- Maximum bearing measurement error `α = π / 180` (`1°` in radians). -/
noncomputable def benchmarkAlpha : ℝ := Real.pi / 180

/-- Constant sensor travel speed `v_m = 5` (in meters per second). -/
def benchmarkSpeed : ℝ := 5

/-- Duration `τ_m = 5` (in seconds) of each bearing reading attempt. -/
def benchmarkReadingTime : ℝ := 5

/-- Duration `τ_t = 5` (in seconds) of terminal inspection and source removal. -/
def benchmarkTerminalTime : ℝ := 5

/-- Square lattice spacing `h = 3` (in meters) used by the serpentine fallback scan. -/
def benchmarkLatticeSpacing : ℝ := 3

/-- Unfolding equation for `benchmarkDomainRadius`. -/
theorem benchmarkDomainRadius_def : benchmarkDomainRadius = 1800 := by rfl

/-- Unfolding equation for `benchmarkRNear`. -/
theorem benchmarkRNear_def : benchmarkRNear = 5 := by rfl

/-- Unfolding equation for `benchmarkRMin`. -/
theorem benchmarkRMin_def : benchmarkRMin = 1000 := by rfl

/-- Unfolding equation for `benchmarkRMax`. -/
theorem benchmarkRMax_def : benchmarkRMax = 1500 := by rfl

/-- Unfolding equation for `benchmarkRho`. -/
theorem benchmarkRho_def : benchmarkRho = 20 := by rfl

/-- Unfolding equation for `benchmarkDelta`. -/
theorem benchmarkDelta_def : benchmarkDelta = 1 / 100 := by rfl

/-- Unfolding equation for `benchmarkAlpha`. -/
theorem benchmarkAlpha_def : benchmarkAlpha = Real.pi / 180 := by rfl

/-- Unfolding equation for `benchmarkSpeed`. -/
theorem benchmarkSpeed_def : benchmarkSpeed = 5 := by rfl

/-- Unfolding equation for `benchmarkReadingTime`. -/
theorem benchmarkReadingTime_def : benchmarkReadingTime = 5 := by rfl

/-- Unfolding equation for `benchmarkTerminalTime`. -/
theorem benchmarkTerminalTime_def : benchmarkTerminalTime = 5 := by rfl

/-- Unfolding equation for `benchmarkLatticeSpacing`. -/
theorem benchmarkLatticeSpacing_def : benchmarkLatticeSpacing = 3 := by rfl

/-- Positivity of the circular source-domain radius `benchmarkDomainRadius`. -/
theorem benchmarkDomainRadius_pos : 0 < benchmarkDomainRadius := by
  rw [benchmarkDomainRadius_def]; norm_num

/-- Positivity of the close-range threshold `benchmarkRNear`. -/
theorem benchmarkRNear_pos : 0 < benchmarkRNear := by
  rw [benchmarkRNear_def]; norm_num

/-- Nonnegativity of the close-range threshold `benchmarkRNear`. -/
theorem benchmarkRNear_nonneg : 0 ≤ benchmarkRNear := benchmarkRNear_pos.le

/-- Positivity of the minimum reception radius `benchmarkRMin`. -/
theorem benchmarkRMin_pos : 0 < benchmarkRMin := by
  rw [benchmarkRMin_def]; norm_num

/-- Nonnegativity of the minimum reception radius `benchmarkRMin`. -/
theorem benchmarkRMin_nonneg : 0 ≤ benchmarkRMin := benchmarkRMin_pos.le

/-- Positivity of the maximum reception radius `benchmarkRMax`. -/
theorem benchmarkRMax_pos : 0 < benchmarkRMax := by
  rw [benchmarkRMax_def]; norm_num

/-- Positivity of the terminal coverage radius `benchmarkRho`. -/
theorem benchmarkRho_pos : 0 < benchmarkRho := by
  rw [benchmarkRho_def]; norm_num

/-- Positivity of the numerical stopping margin `benchmarkDelta`. -/
theorem benchmarkDelta_pos : 0 < benchmarkDelta := by
  rw [benchmarkDelta_def]; norm_num

/-- Positivity of the constant sensor speed `benchmarkSpeed`. -/
theorem benchmarkSpeed_pos : 0 < benchmarkSpeed := by
  rw [benchmarkSpeed_def]; norm_num

/-- Positivity of the reading duration `benchmarkReadingTime`. -/
theorem benchmarkReadingTime_pos : 0 < benchmarkReadingTime := by
  rw [benchmarkReadingTime_def]; norm_num

/-- Positivity of the terminal service duration `benchmarkTerminalTime`. -/
theorem benchmarkTerminalTime_pos : 0 < benchmarkTerminalTime := by
  rw [benchmarkTerminalTime_def]; norm_num

/-- Positivity of the fallback square-lattice spacing `benchmarkLatticeSpacing`. -/
theorem benchmarkLatticeSpacing_pos : 0 < benchmarkLatticeSpacing := by
  rw [benchmarkLatticeSpacing_def]; norm_num

/-- The close-range detection threshold does not exceed the terminal service radius
(`benchmarkRNear ≤ benchmarkRho`). -/
theorem benchmarkRNear_le_rho : benchmarkRNear ≤ benchmarkRho := by
  rw [benchmarkRNear_def, benchmarkRho_def]; norm_num

/-- Strict ordering `benchmarkRNear < benchmarkRMin`. -/
theorem benchmarkRNear_lt_rMin : benchmarkRNear < benchmarkRMin := by
  rw [benchmarkRNear_def, benchmarkRMin_def]; norm_num

/-- Ordering `benchmarkRMin ≤ benchmarkRMax` between reception-radius bounds. -/
theorem benchmarkRMin_le_rMax : benchmarkRMin ≤ benchmarkRMax := by
  rw [benchmarkRMin_def, benchmarkRMax_def]; norm_num

/-- Strict ordering `benchmarkRMin < benchmarkRMax` between reception-radius bounds. -/
theorem benchmarkRMin_lt_rMax : benchmarkRMin < benchmarkRMax := by
  rw [benchmarkRMin_def, benchmarkRMax_def]; norm_num

/-- Strict ordering `benchmarkRMax < benchmarkDomainRadius`. -/
theorem benchmarkRMax_lt_domainRadius : benchmarkRMax < benchmarkDomainRadius := by
  rw [benchmarkRMax_def, benchmarkDomainRadius_def]; norm_num

/-- Positivity of the inflated stopping threshold `benchmarkRho - benchmarkDelta = 19.99`. -/
theorem benchmarkDelta_lt_rho : 0 < benchmarkRho - benchmarkDelta := by
  rw [benchmarkRho_def, benchmarkDelta_def]; norm_num

/-- Positivity of the bearing error bound `benchmarkAlpha = π / 180`. -/
theorem benchmarkAlpha_pos : 0 < benchmarkAlpha := by
  rw [benchmarkAlpha_def]; positivity

/-- The bearing error bound `benchmarkAlpha = π / 180` is strictly acute (`< π / 2`). -/
theorem benchmarkAlpha_lt_pi_div_two : benchmarkAlpha < Real.pi / 2 := by
  rw [benchmarkAlpha_def]; linarith [Real.pi_pos]

/-- Fallback covering condition `h * √2 / 2 ≤ rNear` ensuring that a `3` m square lattice covers
every point within Euclidean distance `5` m of its nearest lattice site. -/
theorem benchmarkLatticeSpacing_half_diag_le_rNear :
    benchmarkLatticeSpacing * √2 / 2 ≤ benchmarkRNear := by
  rw [benchmarkLatticeSpacing_def, benchmarkRNear_def]
  have hsq : (3 * √2 / 2) ^ 2 ≤ (5 : ℝ) ^ 2 := by
    calc
      (3 * √2 / 2) ^ 2 = 9 * (√2) ^ 2 / 4 := by ring
      _ = 9 * 2 / 4 := by rw [Real.sq_sqrt (by norm_num)]
      _ ≤ 5 ^ 2 := by norm_num
  exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq

/-! ### 2. Trigonometric bounds for `α = 1°` and rational safe-filter criterion -/

/-- Positivity of `sin benchmarkAlpha`. -/
theorem sin_benchmarkAlpha_pos : 0 < Real.sin benchmarkAlpha :=
  Real.sin_pos_of_pos_of_lt_pi benchmarkAlpha_pos
    (by linarith [benchmarkAlpha_lt_pi_div_two, Real.pi_pos])

/-- Positivity of `cos benchmarkAlpha`. -/
theorem cos_benchmarkAlpha_pos : 0 < Real.cos benchmarkAlpha :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [benchmarkAlpha_pos, Real.pi_pos], benchmarkAlpha_lt_pi_div_two⟩

/-- Rational upper bound `sin (π / 180) < 1 / 45` certified from `sin x ≤ x` and `π < 4`. -/
theorem sin_benchmarkAlpha_lt : Real.sin benchmarkAlpha < 1 / 45 := by
  rw [benchmarkAlpha_def]
  calc
    Real.sin (Real.pi / 180) ≤ Real.pi / 180 := Real.sin_le (by positivity)
    _ < 4 / 180 := by linarith [Real.pi_lt_four]
    _ = 1 / 45 := by norm_num

/-- Rational lower bound `4049 / 4050 < cos (π / 180)` certified from `1 - x ^ 2 / 2 ≤ cos x` and
`π < 4`. -/
theorem cos_benchmarkAlpha_gt : 4049 / 4050 < Real.cos benchmarkAlpha := by
  rw [benchmarkAlpha_def]
  have hpi : (Real.pi / 180) ^ 2 < (1 / 45 : ℝ) ^ 2 := by
    have hlt : Real.pi / 180 < 1 / 45 := by linarith [Real.pi_lt_four]
    nlinarith [Real.pi_pos]
  calc
    (4049 / 4050 : ℝ) = 1 - (1 / 45 : ℝ) ^ 2 / 2 := by norm_num
    _ < 1 - (Real.pi / 180) ^ 2 / 2 := by linarith
    _ ≤ Real.cos (Real.pi / 180) := Real.one_sub_sq_div_two_le_cos

/-- Rational sufficient condition for the benchmark two-inequality safe filter: if `0 ≤ u`,
`u ^ 2 + v ^ 2 ≤ 1000000`, and `u ^ 2 + v ^ 2 ≤ 2000 * (u * (4049 / 4050) - |v| * (1 / 45))`,
then `twoIneqFilter benchmarkRMin benchmarkAlpha u v` holds. -/
theorem twoIneqFilter_benchmark_of_rat {u v : ℝ} (hu : 0 ≤ u)
    (h₁ : u ^ 2 + v ^ 2 ≤ 1000000)
    (h₂ : u ^ 2 + v ^ 2 ≤ 2000 * (u * (4049 / 4050) - |v| * (1 / 45))) :
    twoIneqFilter benchmarkRMin benchmarkAlpha u v := by
  rw [twoIneqFilter_iff, benchmarkRMin_def]
  refine ⟨by linarith, ?_⟩
  have hcos : u * (4049 / 4050) ≤ u * Real.cos benchmarkAlpha :=
    mul_le_mul_of_nonneg_left cos_benchmarkAlpha_gt.le hu
  have hsin : |v| * Real.sin benchmarkAlpha ≤ |v| * (1 / 45) :=
    mul_le_mul_of_nonneg_left sin_benchmarkAlpha_lt.le (abs_nonneg v)
  linarith

/-- Equivalence between `threeDiskSafeRegion` membership and `twoIneqFilter` specialized to the
benchmark parameters `benchmarkRMin` and `benchmarkAlpha`. -/
theorem fromLocalCoords_mem_benchmarkThreeDiskSafeRegion_iff
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ u v : ℝ} :
    fromLocalCoords A₁ θ₁ u v ∈ threeDiskSafeRegion A₁ θ₁ benchmarkRMin benchmarkAlpha ↔
      twoIneqFilter benchmarkRMin benchmarkAlpha u v :=
  fromLocalCoords_mem_threeDiskSafeRegion_iff_twoIneqFilter
    benchmarkRMin_nonneg benchmarkAlpha_pos benchmarkAlpha_lt_pi_div_two

/-- Inclusion of the benchmark three-disk safe region inside the exact conditional reception region
for any initial observation `(A₁, θ₁)`. -/
theorem benchmarkThreeDiskSafeRegion_subset_exactRecvRegion
    (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    threeDiskSafeRegion A₁ θ₁ benchmarkRMin benchmarkAlpha ⊆
      exactRecvRegion benchmarkDomainRadius benchmarkRNear A₁ θ₁
        benchmarkRMin benchmarkRMax benchmarkAlpha :=
  threeDiskSafeRegion_subset_exactRecvRegion
    benchmarkRMin_pos benchmarkRMin_le_rMax benchmarkAlpha_pos benchmarkAlpha_lt_pi_div_two

/-! ### 3. Initial geometries `C1`–`C5` and prescribed comparison alternatives -/

/-- Initial observation geometry `(A₁, θ₁)` paired with a selected second-observation displacement
`(u*, v*)` in the first-bearing local orthonormal frame. -/
@[ext]
structure BenchmarkGeometry where
  /-- Initial sensor position `A₁` in global planar coordinates. -/
  obsPos : EuclideanSpace ℝ (Fin 2)
  /-- First measured bearing angle `θ₁` in radians relative to the global `+x` axis. -/
  firstBearing : ℝ
  /-- Selected longitudinal coordinate `u*` (in meters) along `unitDir firstBearing`. -/
  selU : ℝ
  /-- Selected lateral coordinate `v*` (in meters) along `unitNormal firstBearing`. -/
  selV : ℝ

/-- Global planar position `fromLocalCoords g.obsPos g.firstBearing g.selU g.selV` of the selected
second observation point in geometry `g`. -/
noncomputable def BenchmarkGeometry.selectedPoint (g : BenchmarkGeometry) :
    EuclideanSpace ℝ (Fin 2) :=
  fromLocalCoords g.obsPos g.firstBearing g.selU g.selV

/-- Unfolding equation for `BenchmarkGeometry.selectedPoint`. -/
theorem BenchmarkGeometry.selectedPoint_def (g : BenchmarkGeometry) :
    g.selectedPoint = fromLocalCoords g.obsPos g.firstBearing g.selU g.selV := by
  rfl

/-- Longitudinal coordinate of `g.selectedPoint` in the frame `(g.obsPos, g.firstBearing)`. -/
@[simp, grind =]
theorem BenchmarkGeometry.localCoordS_selectedPoint (g : BenchmarkGeometry) :
    localCoordS g.obsPos g.firstBearing g.selectedPoint = g.selU := by
  rw [BenchmarkGeometry.selectedPoint_def, localCoordS_fromLocalCoords]

/-- Lateral coordinate of `g.selectedPoint` in the frame `(g.obsPos, g.firstBearing)`. -/
@[simp, grind =]
theorem BenchmarkGeometry.localCoordT_selectedPoint (g : BenchmarkGeometry) :
    localCoordT g.obsPos g.firstBearing g.selectedPoint = g.selV := by
  rw [BenchmarkGeometry.selectedPoint_def, localCoordT_fromLocalCoords]

/-- Squared Euclidean initial move distance `‖g.selectedPoint - g.obsPos‖ ^ 2 = u* ^ 2 + v* ^ 2`. -/
theorem BenchmarkGeometry.norm_selectedPoint_sub_obsPos_sq (g : BenchmarkGeometry) :
    ‖g.selectedPoint - g.obsPos‖ ^ 2 = g.selU ^ 2 + g.selV ^ 2 := by
  rw [BenchmarkGeometry.selectedPoint_def, norm_fromLocalCoords_sub_sq]

/-- Euclidean initial move distance `‖g.selectedPoint - g.obsPos‖ = √(u* ^ 2 + v* ^ 2)`. -/
theorem BenchmarkGeometry.norm_selectedPoint_sub_obsPos (g : BenchmarkGeometry) :
    ‖g.selectedPoint - g.obsPos‖ = √(g.selU ^ 2 + g.selV ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), g.norm_selectedPoint_sub_obsPos_sq]

/-- Initial geometry `C1`: `A₁ = (1700, 0)`, `θ₁ = 0`, and `(u*, v*) = (34, 12)`. -/
noncomputable def geomC1 : BenchmarkGeometry where
  obsPos := pt2 1700 0
  firstBearing := 0
  selU := 34
  selV := 12

/-- Reference initial geometry `C2`: `A₁ = (1500, 0)`, `θ₁ = 0.4° = 0.4 * π / 180`, and
`(u*, v*) = (106, -34)`. -/
noncomputable def geomC2 : BenchmarkGeometry where
  obsPos := pt2 1500 0
  firstBearing := (0.4 : ℝ) * Real.pi / 180
  selU := 106
  selV := -34

/-- Initial geometry `C3`: `A₁ = (1000, 0)`, `θ₁ = 0`, and `(u*, v*) = (212, 54)`. -/
noncomputable def geomC3 : BenchmarkGeometry where
  obsPos := pt2 1000 0
  firstBearing := 0
  selU := 212
  selV := 54

/-- Initial geometry `C4`: `A₁ = (1500, 0)`, `θ₁ = 90° = π / 2`, and `(u*, v*) = (292, 74)`. -/
noncomputable def geomC4 : BenchmarkGeometry where
  obsPos := pt2 1500 0
  firstBearing := Real.pi / 2
  selU := 292
  selV := 74

/-- Initial geometry `C5`: `A₁ = (1500, 0)`, `θ₁ = 180° = π`, and `(u*, v*) = (436, -116)`. -/
noncomputable def geomC5 : BenchmarkGeometry where
  obsPos := pt2 1500 0
  firstBearing := Real.pi
  selU := 436
  selV := -116

/-- Unfolding equation for `geomC1`. -/
theorem geomC1_def : geomC1 = ⟨pt2 1700 0, 0, 34, 12⟩ := by rfl

/-- Unfolding equation for `geomC2`. -/
theorem geomC2_def : geomC2 = ⟨pt2 1500 0, (0.4 : ℝ) * Real.pi / 180, 106, -34⟩ := by rfl

/-- Unfolding equation for `geomC3`. -/
theorem geomC3_def : geomC3 = ⟨pt2 1000 0, 0, 212, 54⟩ := by rfl

/-- Unfolding equation for `geomC4`. -/
theorem geomC4_def : geomC4 = ⟨pt2 1500 0, Real.pi / 2, 292, 74⟩ := by rfl

/-- Unfolding equation for `geomC5`. -/
theorem geomC5_def : geomC5 = ⟨pt2 1500 0, Real.pi, 436, -116⟩ := by rfl

/-- Initial sensor position of `geomC1`. -/
@[simp, grind =] theorem geomC1_obsPos : geomC1.obsPos = pt2 1700 0 := by rfl
/-- First bearing angle of `geomC1`. -/
@[simp, grind =] theorem geomC1_firstBearing : geomC1.firstBearing = 0 := by rfl
/-- Selected longitudinal coordinate of `geomC1`. -/
@[simp, grind =] theorem geomC1_selU : geomC1.selU = 34 := by rfl
/-- Selected lateral coordinate of `geomC1`. -/
@[simp, grind =] theorem geomC1_selV : geomC1.selV = 12 := by rfl

/-- Initial sensor position of `geomC2`. -/
@[simp, grind =] theorem geomC2_obsPos : geomC2.obsPos = pt2 1500 0 := by rfl
/-- First bearing angle of `geomC2`. -/
@[simp, grind =] theorem geomC2_firstBearing :
    geomC2.firstBearing = (0.4 : ℝ) * Real.pi / 180 := by rfl
/-- Selected longitudinal coordinate of `geomC2`. -/
@[simp, grind =] theorem geomC2_selU : geomC2.selU = 106 := by rfl
/-- Selected lateral coordinate of `geomC2`. -/
@[simp, grind =] theorem geomC2_selV : geomC2.selV = -34 := by rfl

/-- Initial sensor position of `geomC3`. -/
@[simp, grind =] theorem geomC3_obsPos : geomC3.obsPos = pt2 1000 0 := by rfl
/-- First bearing angle of `geomC3`. -/
@[simp, grind =] theorem geomC3_firstBearing : geomC3.firstBearing = 0 := by rfl
/-- Selected longitudinal coordinate of `geomC3`. -/
@[simp, grind =] theorem geomC3_selU : geomC3.selU = 212 := by rfl
/-- Selected lateral coordinate of `geomC3`. -/
@[simp, grind =] theorem geomC3_selV : geomC3.selV = 54 := by rfl

/-- Initial sensor position of `geomC4`. -/
@[simp, grind =] theorem geomC4_obsPos : geomC4.obsPos = pt2 1500 0 := by rfl
/-- First bearing angle of `geomC4`. -/
@[simp, grind =] theorem geomC4_firstBearing : geomC4.firstBearing = Real.pi / 2 := by rfl
/-- Selected longitudinal coordinate of `geomC4`. -/
@[simp, grind =] theorem geomC4_selU : geomC4.selU = 292 := by rfl
/-- Selected lateral coordinate of `geomC4`. -/
@[simp, grind =] theorem geomC4_selV : geomC4.selV = 74 := by rfl

/-- Initial sensor position of `geomC5`. -/
@[simp, grind =] theorem geomC5_obsPos : geomC5.obsPos = pt2 1500 0 := by rfl
/-- First bearing angle of `geomC5`. -/
@[simp, grind =] theorem geomC5_firstBearing : geomC5.firstBearing = Real.pi := by rfl
/-- Selected longitudinal coordinate of `geomC5`. -/
@[simp, grind =] theorem geomC5_selU : geomC5.selU = 436 := by rfl
/-- Selected lateral coordinate of `geomC5`. -/
@[simp, grind =] theorem geomC5_selV : geomC5.selV = -116 := by rfl

/-- Exact Euclidean length `√12392` of the initial move from `geomC2.obsPos` to
`geomC2.selectedPoint`. -/
theorem norm_geomC2_selectedPoint_sub_obsPos :
    ‖geomC2.selectedPoint - geomC2.obsPos‖ = √12392 := by
  rw [geomC2.norm_selectedPoint_sub_obsPos, geomC2_selU, geomC2_selV]
  norm_num

/-- Tight three-decimal enclosure `111.319 < ‖geomC2.selectedPoint - geomC2.obsPos‖ < 111.320`
certifying the `111.32` m initial move in reference geometry `C2`. -/
theorem norm_geomC2_selectedPoint_sub_obsPos_bounds :
    111.319 < ‖geomC2.selectedPoint - geomC2.obsPos‖ ∧
      ‖geomC2.selectedPoint - geomC2.obsPos‖ < 111.320 := by
  rw [norm_geomC2_selectedPoint_sub_obsPos]
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 111.319)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 111.320)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma cos_le_one_sub_sq_div_two_add_pow_four {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 2) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hsq_le : (x / 2) ^ 2 ≤ 1 := by nlinarith
  have hsub : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by
    have hcube : (x / 2) ^ 3 = (x / 2) * (x / 2) ^ 2 := by ring
    rw [hcube]
    nlinarith
  have hsin : x / 2 - (x / 2) ^ 3 / 6 ≤ Real.sin (x / 2) := Real.sin_ge_sub_cube (by positivity)
  have hsq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
    pow_le_pow_left₀ hsub hsin 2
  have hid : Real.sin (x / 2) ^ 2 = 1 / 2 - Real.cos (2 * (x / 2)) / 2 :=
    Real.sin_sq_eq_half_sub (x / 2)
  rw [mul_div_cancel₀ x two_ne_zero] at hid
  have h6 : 0 ≤ (x / 2) ^ 6 := by positivity
  linarith [show 1 - 2 * (x / 2 - (x / 2) ^ 3 / 6) ^ 2 =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - (x / 2) ^ 6 / 18 by ring]

/-- Three-decimal enclosure `1606.234 < A₂*₀ < 1606.235` and `-33.260 < A₂*₁ < -33.259` for the
global coordinates of the selected point `geomC2.selectedPoint` (`(1606.235, -33.259)` m). -/
theorem geomC2_selectedPoint_coords_bounds :
    (1606.234 < geomC2.selectedPoint 0 ∧ geomC2.selectedPoint 0 < 1606.235) ∧
      (-33.260 < geomC2.selectedPoint 1 ∧ geomC2.selectedPoint 1 < -33.259) := by
  have hθ_lo : 3.141592 / 450 < (0.4 : ℝ) * Real.pi / 180 := by linarith [Real.pi_gt_d6]
  have hθ_hi : (0.4 : ℝ) * Real.pi / 180 < 3.141593 / 450 := by linarith [Real.pi_lt_d6]
  set θ := (0.4 : ℝ) * Real.pi / 180
  have hθ_pos : 0 ≤ θ := by linarith
  have hcos_lo : 1 - (3.141593 / 450 : ℝ) ^ 2 / 2 < Real.cos θ := by
    have hsq : θ ^ 2 < (3.141593 / 450 : ℝ) ^ 2 := by nlinarith
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hcos_hi :
      Real.cos θ < 1 - (3.141592 / 450 : ℝ) ^ 2 / 2 + (3.141593 / 450 : ℝ) ^ 4 / 24 := by
    have hsq : (3.141592 / 450 : ℝ) ^ 2 < θ ^ 2 := by nlinarith
    have h4 : θ ^ 4 < (3.141593 / 450 : ℝ) ^ 4 := by
      have h2 : θ ^ 2 < (3.141593 / 450 : ℝ) ^ 2 := by nlinarith
      have hpow : θ ^ 4 = (θ ^ 2) ^ 2 := by ring
      rw [hpow]
      nlinarith
    linarith [cos_le_one_sub_sq_div_two_add_pow_four hθ_pos (by linarith)]
  have hsin_lo : 3.141592 / 450 - (3.141593 / 450 : ℝ) ^ 3 / 6 < Real.sin θ := by
    have h3 : θ ^ 3 < (3.141593 / 450 : ℝ) ^ 3 := by
      have h2 : θ ^ 2 < (3.141593 / 450 : ℝ) ^ 2 := by nlinarith
      have hpow : θ ^ 3 = θ * θ ^ 2 := by ring
      rw [hpow]
      nlinarith
    linarith [Real.sin_ge_sub_cube hθ_pos]
  have hsin_hi : Real.sin θ < 3.141593 / 450 :=
    (Real.sin_le hθ_pos).trans_lt hθ_hi
  have hx : geomC2.selectedPoint 0 = 1500 + 106 * Real.cos θ + 34 * Real.sin θ := by
    simp only [BenchmarkGeometry.selectedPoint_def, fromLocalCoords_def, geomC2_obsPos,
      geomC2_firstBearing, geomC2_selU, geomC2_selV, unitDir_def, unitNormal_def, pt2_smul,
      pt2_add, pt2_apply_zero]
    ring
  have hy : geomC2.selectedPoint 1 = 106 * Real.sin θ - 34 * Real.cos θ := by
    simp only [BenchmarkGeometry.selectedPoint_def, fromLocalCoords_def, geomC2_obsPos,
      geomC2_firstBearing, geomC2_selU, geomC2_selV, unitDir_def, unitNormal_def, pt2_smul,
      pt2_add, pt2_apply_one]
    ring
  rw [hx, hy]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Selected local coordinates `(34, 12)` in `geomC1` satisfy `twoIneqFilter`. -/
theorem twoIneqFilter_geomC1 :
    twoIneqFilter benchmarkRMin benchmarkAlpha geomC1.selU geomC1.selV := by
  rw [geomC1_selU, geomC1_selV]
  exact twoIneqFilter_benchmark_of_rat (by norm_num) (by norm_num) (by norm_num)

/-- Selected local coordinates `(106, -34)` in `geomC2` satisfy `twoIneqFilter`. -/
theorem twoIneqFilter_geomC2 :
    twoIneqFilter benchmarkRMin benchmarkAlpha geomC2.selU geomC2.selV := by
  rw [geomC2_selU, geomC2_selV]
  exact twoIneqFilter_benchmark_of_rat (by norm_num) (by norm_num) (by norm_num)

/-- Selected local coordinates `(212, 54)` in `geomC3` satisfy `twoIneqFilter`. -/
theorem twoIneqFilter_geomC3 :
    twoIneqFilter benchmarkRMin benchmarkAlpha geomC3.selU geomC3.selV := by
  rw [geomC3_selU, geomC3_selV]
  exact twoIneqFilter_benchmark_of_rat (by norm_num) (by norm_num) (by norm_num)

/-- Selected local coordinates `(292, 74)` in `geomC4` satisfy `twoIneqFilter`. -/
theorem twoIneqFilter_geomC4 :
    twoIneqFilter benchmarkRMin benchmarkAlpha geomC4.selU geomC4.selV := by
  rw [geomC4_selU, geomC4_selV]
  exact twoIneqFilter_benchmark_of_rat (by norm_num) (by norm_num) (by norm_num)

/-- Selected local coordinates `(436, -116)` in `geomC5` satisfy `twoIneqFilter`. -/
theorem twoIneqFilter_geomC5 :
    twoIneqFilter benchmarkRMin benchmarkAlpha geomC5.selU geomC5.selV := by
  rw [geomC5_selU, geomC5_selV]
  exact twoIneqFilter_benchmark_of_rat (by norm_num) (by norm_num) (by norm_num)

/-- The reference selected point `geomC2.selectedPoint` belongs to the finite two-stage candidate
set refined around the coarse point `(100, -40)`. -/
theorem geomC2_selectedPoint_mem_candidatePointsFromGrid :
    geomC2.selectedPoint ∈
      candidatePointsFromGrid geomC2.obsPos geomC2.firstBearing
        benchmarkRMin benchmarkAlpha 100 (-40) := by
  rw [mem_candidatePointsFromGrid_iff]
  refine ⟨(106, -34), Finset.mem_union_right _ ?_, ?_⟩
  · rw [mem_filteredRefinementGrid_iff, mem_refinementNeighborhood_iff]
    refine ⟨⟨3, by simp, 3, by simp, Or.inl (by decide)⟩, ?_⟩
    simpa using twoIneqFilter_geomC2
  · simp [BenchmarkGeometry.selectedPoint_def]

/-- The selected second sensor point in `geomC1` lies in `threeDiskSafeRegion`. -/
theorem geomC1_selectedPoint_mem_threeDiskSafeRegion :
    geomC1.selectedPoint ∈
      threeDiskSafeRegion geomC1.obsPos geomC1.firstBearing benchmarkRMin benchmarkAlpha := by
  rw [BenchmarkGeometry.selectedPoint_def]
  exact fromLocalCoords_mem_benchmarkThreeDiskSafeRegion_iff.mpr twoIneqFilter_geomC1

/-- The selected second sensor point in `geomC2` lies in `threeDiskSafeRegion`. -/
theorem geomC2_selectedPoint_mem_threeDiskSafeRegion :
    geomC2.selectedPoint ∈
      threeDiskSafeRegion geomC2.obsPos geomC2.firstBearing benchmarkRMin benchmarkAlpha := by
  rw [BenchmarkGeometry.selectedPoint_def]
  exact fromLocalCoords_mem_benchmarkThreeDiskSafeRegion_iff.mpr twoIneqFilter_geomC2

/-- The selected second sensor point in `geomC3` lies in `threeDiskSafeRegion`. -/
theorem geomC3_selectedPoint_mem_threeDiskSafeRegion :
    geomC3.selectedPoint ∈
      threeDiskSafeRegion geomC3.obsPos geomC3.firstBearing benchmarkRMin benchmarkAlpha := by
  rw [BenchmarkGeometry.selectedPoint_def]
  exact fromLocalCoords_mem_benchmarkThreeDiskSafeRegion_iff.mpr twoIneqFilter_geomC3

/-- The selected second sensor point in `geomC4` lies in `threeDiskSafeRegion`. -/
theorem geomC4_selectedPoint_mem_threeDiskSafeRegion :
    geomC4.selectedPoint ∈
      threeDiskSafeRegion geomC4.obsPos geomC4.firstBearing benchmarkRMin benchmarkAlpha := by
  rw [BenchmarkGeometry.selectedPoint_def]
  exact fromLocalCoords_mem_benchmarkThreeDiskSafeRegion_iff.mpr twoIneqFilter_geomC4

/-- The selected second sensor point in `geomC5` lies in `threeDiskSafeRegion`. -/
theorem geomC5_selectedPoint_mem_threeDiskSafeRegion :
    geomC5.selectedPoint ∈
      threeDiskSafeRegion geomC5.obsPos geomC5.firstBearing benchmarkRMin benchmarkAlpha := by
  rw [BenchmarkGeometry.selectedPoint_def]
  exact fromLocalCoords_mem_benchmarkThreeDiskSafeRegion_iff.mpr twoIneqFilter_geomC5

/-- The selected second sensor point in `geomC1` lies in `exactRecvRegion`. -/
theorem geomC1_selectedPoint_mem_exactRecvRegion :
    geomC1.selectedPoint ∈
      exactRecvRegion benchmarkDomainRadius benchmarkRNear geomC1.obsPos geomC1.firstBearing
        benchmarkRMin benchmarkRMax benchmarkAlpha :=
  benchmarkThreeDiskSafeRegion_subset_exactRecvRegion _ _
    geomC1_selectedPoint_mem_threeDiskSafeRegion

/-- The selected second sensor point in `geomC2` lies in `exactRecvRegion`. -/
theorem geomC2_selectedPoint_mem_exactRecvRegion :
    geomC2.selectedPoint ∈
      exactRecvRegion benchmarkDomainRadius benchmarkRNear geomC2.obsPos geomC2.firstBearing
        benchmarkRMin benchmarkRMax benchmarkAlpha :=
  benchmarkThreeDiskSafeRegion_subset_exactRecvRegion _ _
    geomC2_selectedPoint_mem_threeDiskSafeRegion

/-- The selected second sensor point in `geomC3` lies in `exactRecvRegion`. -/
theorem geomC3_selectedPoint_mem_exactRecvRegion :
    geomC3.selectedPoint ∈
      exactRecvRegion benchmarkDomainRadius benchmarkRNear geomC3.obsPos geomC3.firstBearing
        benchmarkRMin benchmarkRMax benchmarkAlpha :=
  benchmarkThreeDiskSafeRegion_subset_exactRecvRegion _ _
    geomC3_selectedPoint_mem_threeDiskSafeRegion

/-- The selected second sensor point in `geomC4` lies in `exactRecvRegion`. -/
theorem geomC4_selectedPoint_mem_exactRecvRegion :
    geomC4.selectedPoint ∈
      exactRecvRegion benchmarkDomainRadius benchmarkRNear geomC4.obsPos geomC4.firstBearing
        benchmarkRMin benchmarkRMax benchmarkAlpha :=
  benchmarkThreeDiskSafeRegion_subset_exactRecvRegion _ _
    geomC4_selectedPoint_mem_threeDiskSafeRegion

/-- The selected second sensor point in `geomC5` lies in `exactRecvRegion`. -/
theorem geomC5_selectedPoint_mem_exactRecvRegion :
    geomC5.selectedPoint ∈
      exactRecvRegion benchmarkDomainRadius benchmarkRNear geomC5.obsPos geomC5.firstBearing
        benchmarkRMin benchmarkRMax benchmarkAlpha :=
  benchmarkThreeDiskSafeRegion_subset_exactRecvRegion _ _
    geomC5_selectedPoint_mem_threeDiskSafeRegion

/-- Prescribed lateral comparison coordinates `(100, 120)` (in meters) in the first-bearing
local frame. -/
def prescribedLateralCoords : ℝ × ℝ := (100, 120)

/-- Prescribed distant comparison coordinates `(300, 300)` (in meters) in the first-bearing
local frame. -/
def prescribedDistantCoords : ℝ × ℝ := (300, 300)

/-- Prescribed short-travel comparison coordinates `(100, 20)` (in meters) in the first-bearing
local frame. -/
def prescribedShortCoords : ℝ × ℝ := (100, 20)

/-- Unfolding equation for `prescribedLateralCoords`. -/
theorem prescribedLateralCoords_def : prescribedLateralCoords = (100, 120) := by rfl

/-- Unfolding equation for `prescribedDistantCoords`. -/
theorem prescribedDistantCoords_def : prescribedDistantCoords = (300, 300) := by rfl

/-- Unfolding equation for `prescribedShortCoords`. -/
theorem prescribedShortCoords_def : prescribedShortCoords = (100, 20) := by rfl

/-- Longitudinal coordinate of `prescribedLateralCoords`. -/
@[simp, grind =] theorem prescribedLateralCoords_fst : prescribedLateralCoords.1 = 100 := by rfl
/-- Lateral coordinate of `prescribedLateralCoords`. -/
@[simp, grind =] theorem prescribedLateralCoords_snd : prescribedLateralCoords.2 = 120 := by rfl
/-- Longitudinal coordinate of `prescribedDistantCoords`. -/
@[simp, grind =] theorem prescribedDistantCoords_fst : prescribedDistantCoords.1 = 300 := by rfl
/-- Lateral coordinate of `prescribedDistantCoords`. -/
@[simp, grind =] theorem prescribedDistantCoords_snd : prescribedDistantCoords.2 = 300 := by rfl
/-- Longitudinal coordinate of `prescribedShortCoords`. -/
@[simp, grind =] theorem prescribedShortCoords_fst : prescribedShortCoords.1 = 100 := by rfl
/-- Lateral coordinate of `prescribedShortCoords`. -/
@[simp, grind =] theorem prescribedShortCoords_snd : prescribedShortCoords.2 = 20 := by rfl

/-- The prescribed lateral local coordinates `(100, 120)` satisfy `twoIneqFilter` under the
benchmark parameters. -/
theorem twoIneqFilter_prescribedLateral :
    twoIneqFilter benchmarkRMin benchmarkAlpha
      prescribedLateralCoords.1 prescribedLateralCoords.2 := by
  rw [prescribedLateralCoords_fst, prescribedLateralCoords_snd]
  exact twoIneqFilter_benchmark_of_rat (by norm_num) (by norm_num) (by norm_num)

/-- The prescribed distant local coordinates `(300, 300)` satisfy `twoIneqFilter` under the
benchmark parameters. -/
theorem twoIneqFilter_prescribedDistant :
    twoIneqFilter benchmarkRMin benchmarkAlpha
      prescribedDistantCoords.1 prescribedDistantCoords.2 := by
  rw [prescribedDistantCoords_fst, prescribedDistantCoords_snd]
  exact twoIneqFilter_benchmark_of_rat (by norm_num) (by norm_num) (by norm_num)

/-- The prescribed short-travel local coordinates `(100, 20)` satisfy `twoIneqFilter` under the
benchmark parameters. -/
theorem twoIneqFilter_prescribedShort :
    twoIneqFilter benchmarkRMin benchmarkAlpha
      prescribedShortCoords.1 prescribedShortCoords.2 := by
  rw [prescribedShortCoords_fst, prescribedShortCoords_snd]
  exact twoIneqFilter_benchmark_of_rat (by norm_num) (by norm_num) (by norm_num)

/-- The integer pair `(100, 120)` belongs to `coarseLocalGrid benchmarkRMin benchmarkAlpha`. -/
theorem prescribedLateral_mem_coarseLocalGrid :
    (100, 120) ∈ coarseLocalGrid benchmarkRMin benchmarkAlpha := by
  rw [mem_coarseLocalGrid_iff]
  exact ⟨⟨5, by simp, 6, by simp, by decide⟩, by simpa using twoIneqFilter_prescribedLateral⟩

/-- The integer pair `(300, 300)` belongs to `coarseLocalGrid benchmarkRMin benchmarkAlpha`. -/
theorem prescribedDistant_mem_coarseLocalGrid :
    (300, 300) ∈ coarseLocalGrid benchmarkRMin benchmarkAlpha := by
  rw [mem_coarseLocalGrid_iff]
  exact ⟨⟨15, by simp, 15, by simp, by decide⟩, by simpa using twoIneqFilter_prescribedDistant⟩

/-- The integer pair `(100, 20)` belongs to `coarseLocalGrid benchmarkRMin benchmarkAlpha`. -/
theorem prescribedShort_mem_coarseLocalGrid :
    (100, 20) ∈ coarseLocalGrid benchmarkRMin benchmarkAlpha := by
  rw [mem_coarseLocalGrid_iff]
  exact ⟨⟨5, by simp, 1, by simp, by decide⟩, by simpa using twoIneqFilter_prescribedShort⟩

/-- For every initial sensor frame `(A₁, θ₁)`, the prescribed lateral point `(100, 120)` lies in
`threeDiskSafeRegion A₁ θ₁ benchmarkRMin benchmarkAlpha`. -/
theorem prescribedLateral_mem_threeDiskSafeRegion (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    fromLocalCoords A₁ θ₁ prescribedLateralCoords.1 prescribedLateralCoords.2 ∈
      threeDiskSafeRegion A₁ θ₁ benchmarkRMin benchmarkAlpha :=
  fromLocalCoords_mem_benchmarkThreeDiskSafeRegion_iff.mpr twoIneqFilter_prescribedLateral

/-- For every initial sensor frame `(A₁, θ₁)`, the prescribed distant point `(300, 300)` lies in
`threeDiskSafeRegion A₁ θ₁ benchmarkRMin benchmarkAlpha`. -/
theorem prescribedDistant_mem_threeDiskSafeRegion (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    fromLocalCoords A₁ θ₁ prescribedDistantCoords.1 prescribedDistantCoords.2 ∈
      threeDiskSafeRegion A₁ θ₁ benchmarkRMin benchmarkAlpha :=
  fromLocalCoords_mem_benchmarkThreeDiskSafeRegion_iff.mpr twoIneqFilter_prescribedDistant

/-- For every initial sensor frame `(A₁, θ₁)`, the prescribed short-travel point `(100, 20)` lies
in `threeDiskSafeRegion A₁ θ₁ benchmarkRMin benchmarkAlpha`. -/
theorem prescribedShort_mem_threeDiskSafeRegion (A₁ : EuclideanSpace ℝ (Fin 2)) (θ₁ : ℝ) :
    fromLocalCoords A₁ θ₁ prescribedShortCoords.1 prescribedShortCoords.2 ∈
      threeDiskSafeRegion A₁ θ₁ benchmarkRMin benchmarkAlpha :=
  fromLocalCoords_mem_benchmarkThreeDiskSafeRegion_iff.mpr twoIneqFilter_prescribedShort

/-- All three local coordinate pairs `(80, -60)`, `(80, 0)`, and `(160, 120)` used in
`exists_ablation_time_strictly_better` belong to the benchmark `20` m coarse candidate grid
`coarseLocalGrid benchmarkRMin benchmarkAlpha`. -/
theorem ablation_coords_mem_coarseLocalGrid :
    (80, -60) ∈ coarseLocalGrid benchmarkRMin benchmarkAlpha ∧
      (80, 0) ∈ coarseLocalGrid benchmarkRMin benchmarkAlpha ∧
      (160, 120) ∈ coarseLocalGrid benchmarkRMin benchmarkAlpha := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_coarseLocalGrid_iff]
    exact ⟨⟨4, by simp, -3, by simp, by decide⟩,
      twoIneqFilter_benchmark_of_rat (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [mem_coarseLocalGrid_iff]
    exact ⟨⟨4, by simp, 0, by simp, by decide⟩,
      twoIneqFilter_benchmark_of_rat (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [mem_coarseLocalGrid_iff]
    exact ⟨⟨8, by simp, 6, by simp, by decide⟩,
      twoIneqFilter_benchmark_of_rat (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### 4. Intended-domain inhabitation of `ℱ₁` and exact first-bearing ray extents -/

/-- Exact membership characterization along the central first-bearing line `A₁ + r • unitDir θ₁`
for `0 ≤ rNear` and `0 ≤ α < π / 2`: a point at signed displacement `r` lies in
`priorSourceSet a rNear A₁ θ₁ α RMax` if and only if `rNear < r ≤ RMax` and
`‖A₁ + r • unitDir θ₁‖ ≤ a`. -/
theorem add_smul_unitDir_mem_priorSourceSet_iff {a rNear : ℝ}
    {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ α RMax r : ℝ}
    (hrNear : 0 ≤ rNear) (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) :
    A₁ + r • unitDir θ₁ ∈ priorSourceSet a rNear A₁ θ₁ α RMax ↔
      rNear < r ∧ r ≤ RMax ∧ ‖A₁ + r • unitDir θ₁‖ ≤ a := by
  have hs : localCoordS A₁ θ₁ (A₁ + r • unitDir θ₁) = r := by
    simpa using localCoordS_add_smul_unitDir_add A₁ θ₁ r 0
  have ht : localCoordT A₁ θ₁ (A₁ + r • unitDir θ₁) = 0 := by
    simpa using localCoordT_add_smul_unitDir_add A₁ θ₁ r 0
  have hnorm : ∀ hr : 0 ≤ r, ‖(A₁ + r • unitDir θ₁) - A₁‖ = r := by
    intro hr
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_unitDir, mul_one]
  rw [mem_priorSourceSet_iff, mem_sourceDomain_iff, mem_bearingWedge_iff, hs, ht, abs_zero]
  constructor
  · rintro ⟨ha, ⟨hr₀, -⟩, hr_gt, hr_le⟩
    rw [hnorm hr₀] at hr_gt hr_le
    exact ⟨hr_gt, hr_le, ha⟩
  · rintro ⟨hr_gt, hr_le, ha⟩
    have hr₀ : 0 ≤ r := hrNear.trans hr_gt.le
    have htan : 0 ≤ Real.tan α := by
      rcases hα₀.eq_or_lt with rfl | hα_pos
      · simp
      · exact (Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα).le
    rw [hnorm hr₀]
    exact ⟨ha, ⟨hr₀, mul_nonneg hr₀ htan⟩, hr_gt, hr_le⟩

/-- Explicit feasible source witness at range `50` m along the first bearing in geometry `C1`. -/
noncomputable def witnessSourceC1 : EuclideanSpace ℝ (Fin 2) :=
  geomC1.obsPos + (50 : ℝ) • unitDir geomC1.firstBearing

/-- Explicit feasible source witness at range `100` m along the first bearing in geometry `C2`. -/
noncomputable def witnessSourceC2 : EuclideanSpace ℝ (Fin 2) :=
  geomC2.obsPos + (100 : ℝ) • unitDir geomC2.firstBearing

/-- Explicit feasible source witness at range `500` m along the first bearing in geometry `C3`. -/
noncomputable def witnessSourceC3 : EuclideanSpace ℝ (Fin 2) :=
  geomC3.obsPos + (500 : ℝ) • unitDir geomC3.firstBearing

/-- Explicit feasible source witness at range `500` m along the first bearing in geometry `C4`. -/
noncomputable def witnessSourceC4 : EuclideanSpace ℝ (Fin 2) :=
  geomC4.obsPos + (500 : ℝ) • unitDir geomC4.firstBearing

/-- Explicit feasible source witness at range `1000` m along the first bearing in geometry `C5`. -/
noncomputable def witnessSourceC5 : EuclideanSpace ℝ (Fin 2) :=
  geomC5.obsPos + (1000 : ℝ) • unitDir geomC5.firstBearing

/-- Unfolding equation for `witnessSourceC1`. -/
theorem witnessSourceC1_def :
    witnessSourceC1 = geomC1.obsPos + (50 : ℝ) • unitDir geomC1.firstBearing := by rfl

/-- Unfolding equation for `witnessSourceC2`. -/
theorem witnessSourceC2_def :
    witnessSourceC2 = geomC2.obsPos + (100 : ℝ) • unitDir geomC2.firstBearing := by rfl

/-- Unfolding equation for `witnessSourceC3`. -/
theorem witnessSourceC3_def :
    witnessSourceC3 = geomC3.obsPos + (500 : ℝ) • unitDir geomC3.firstBearing := by rfl

/-- Unfolding equation for `witnessSourceC4`. -/
theorem witnessSourceC4_def :
    witnessSourceC4 = geomC4.obsPos + (500 : ℝ) • unitDir geomC4.firstBearing := by rfl

/-- Unfolding equation for `witnessSourceC5`. -/
theorem witnessSourceC5_def :
    witnessSourceC5 = geomC5.obsPos + (1000 : ℝ) • unitDir geomC5.firstBearing := by rfl

/-- Exact first-bearing ray extent in `geomC1` (`A₁ = (1700, 0)`, `θ₁ = 0`): a point
`pt2 1700 0 + r • unitDir 0` belongs to `priorSourceSet` if and only if `5 < r ≤ 100`. -/
theorem geomC1_ray_mem_priorSourceSet_iff {r : ℝ} :
    pt2 1700 0 + r • unitDir 0 ∈
        priorSourceSet benchmarkDomainRadius benchmarkRNear
          geomC1.obsPos geomC1.firstBearing benchmarkAlpha benchmarkRMax ↔
      5 < r ∧ r ≤ 100 := by
  rw [geomC1_obsPos, geomC1_firstBearing,
    add_smul_unitDir_mem_priorSourceSet_iff benchmarkRNear_nonneg benchmarkAlpha_pos.le
      benchmarkAlpha_lt_pi_div_two,
    benchmarkRNear_def, benchmarkRMax_def, benchmarkDomainRadius_def]
  have hpt : pt2 1700 0 + r • unitDir 0 = pt2 (1700 + r) 0 := by
    rw [unitDir_def, Real.cos_zero, Real.sin_zero, pt2_smul, pt2_add]
    simp
  rw [hpt, norm_pt2]
  constructor
  · rintro ⟨hr₅, _, hnorm⟩
    have hpos : 0 ≤ 1700 + r := by linarith
    have hsq : 1700 + r = √((1700 + r) ^ 2 + 0 ^ 2) := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos]
    exact ⟨hr₅, by linarith⟩
  · rintro ⟨hr₅, hr₁₀₀⟩
    have hpos : 0 ≤ 1700 + r := by linarith
    refine ⟨hr₅, by linarith, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos]
    linarith

/-- Exact maximum range `√(990000 + (1500 * cos (0.4°)) ^ 2) - 1500 * cos (0.4°)` (`≈ 300.015` m)
of feasible sources along the first bearing `θ₁ = 0.4°` in reference geometry `C2`. -/
noncomputable def geomC2RayExtent : ℝ :=
  √(990000 + (1500 * Real.cos geomC2.firstBearing) ^ 2) - 1500 * Real.cos geomC2.firstBearing

/-- Unfolding equation for `geomC2RayExtent`. -/
theorem geomC2RayExtent_def :
    geomC2RayExtent =
      √(990000 + (1500 * Real.cos geomC2.firstBearing) ^ 2) -
        1500 * Real.cos geomC2.firstBearing := by
  rfl

/-- Tight enclosure `300 < geomC2RayExtent < 300.02` certifying the `≈ 300` m first-bearing ray
extent in reference geometry `C2`. -/
theorem geomC2RayExtent_bounds : 300 < geomC2RayExtent ∧ geomC2RayExtent < 300.02 := by
  rw [geomC2RayExtent_def, geomC2_firstBearing]
  have hθ_pos : 0 < (0.4 : ℝ) * Real.pi / 180 := by positivity
  have hθ_lt_pi2 : (0.4 : ℝ) * Real.pi / 180 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hθ_lt_pi : (0.4 : ℝ) * Real.pi / 180 < Real.pi := by linarith [Real.pi_pos]
  have hlt_rat : (0.4 : ℝ) * Real.pi / 180 < 2 / 225 := by linarith [Real.pi_lt_four]
  set θ := (0.4 : ℝ) * Real.pi / 180
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt_pi2⟩
  have hcos_lt_one : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_lt_pi.le⟩ hθ_pos
  have hcos_gt : 50623 / 50625 < Real.cos θ := by
    have hsq : θ ^ 2 < (2 / 225 : ℝ) ^ 2 := by nlinarith
    calc
      (50623 / 50625 : ℝ) = 1 - (2 / 225 : ℝ) ^ 2 / 2 := by norm_num
      _ < 1 - θ ^ 2 / 2 := by linarith
      _ ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  constructor
  · have hlt_sq : (300 + 1500 * Real.cos θ) ^ 2 < 990000 + (1500 * Real.cos θ) ^ 2 := by
      nlinarith
    have hlt : 300 + 1500 * Real.cos θ < √(990000 + (1500 * Real.cos θ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 300 + 1500 * Real.cos θ)]
      exact Real.sqrt_lt_sqrt (by positivity) hlt_sq
    linarith
  · have hgt_sq : 990000 + (1500 * Real.cos θ) ^ 2 < (300.02 + 1500 * Real.cos θ) ^ 2 := by
      nlinarith
    have hgt : √(990000 + (1500 * Real.cos θ) ^ 2) < 300.02 + 1500 * Real.cos θ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 300.02 + 1500 * Real.cos θ)]
      exact Real.sqrt_lt_sqrt (by positivity) hgt_sq
    linarith

/-- Exact first-bearing ray extent in `geomC2` (`A₁ = (1500, 0)`, `θ₁ = 0.4°`): a point
`geomC2.obsPos + r • unitDir geomC2.firstBearing` belongs to `priorSourceSet` if and only if
`5 < r ≤ geomC2RayExtent`. -/
theorem geomC2_ray_mem_priorSourceSet_iff {r : ℝ} :
    geomC2.obsPos + r • unitDir geomC2.firstBearing ∈
        priorSourceSet benchmarkDomainRadius benchmarkRNear
          geomC2.obsPos geomC2.firstBearing benchmarkAlpha benchmarkRMax ↔
      5 < r ∧ r ≤ geomC2RayExtent := by
  have hcos_pos : 0 < Real.cos geomC2.firstBearing := by
    rw [geomC2_firstBearing]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2_bound : geomC2RayExtent < 300.02 := geomC2RayExtent_bounds.2
  rw [geomC2RayExtent_def] at h2_bound
  set θ := geomC2.firstBearing
  have hnorm_sq : ‖pt2 1500 0 + r • unitDir θ‖ ^ 2 =
      (r + 1500 * Real.cos θ) ^ 2 + (2250000 - (1500 * Real.cos θ) ^ 2) := by
    rw [unitDir_def, pt2_smul, pt2_add, norm_pt2_sq]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [add_smul_unitDir_mem_priorSourceSet_iff benchmarkRNear_nonneg benchmarkAlpha_pos.le
      benchmarkAlpha_lt_pi_div_two,
    geomC2_obsPos, benchmarkRNear_def, benchmarkRMax_def, benchmarkDomainRadius_def,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1800), hnorm_sq, geomC2RayExtent_def]
  constructor
  · rintro ⟨hr₅, _, hsq⟩
    have hsq' : (r + 1500 * Real.cos θ) ^ 2 ≤ 990000 + (1500 * Real.cos θ) ^ 2 := by linarith
    have hle : r + 1500 * Real.cos θ ≤ √(990000 + (1500 * Real.cos θ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ r + 1500 * Real.cos θ)]
      exact Real.sqrt_le_sqrt hsq'
    exact ⟨hr₅, by linarith⟩
  · rintro ⟨hr₅, hr_hi⟩
    have hr_le_1500 : r ≤ 1500 := by linarith
    have hle : r + 1500 * Real.cos θ ≤ √(990000 + (1500 * Real.cos θ) ^ 2) := by linarith
    have hsq' : (r + 1500 * Real.cos θ) ^ 2 ≤ 990000 + (1500 * Real.cos θ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hle 2
      rwa [Real.sq_sqrt (by positivity)] at h
    exact ⟨hr₅, hr_le_1500, by linarith⟩

/-- Exact first-bearing ray extent in `geomC3` (`A₁ = (1000, 0)`, `θ₁ = 0`): a point
`pt2 1000 0 + r • unitDir 0` belongs to `priorSourceSet` if and only if `5 < r ≤ 800`. -/
theorem geomC3_ray_mem_priorSourceSet_iff {r : ℝ} :
    pt2 1000 0 + r • unitDir 0 ∈
        priorSourceSet benchmarkDomainRadius benchmarkRNear
          geomC3.obsPos geomC3.firstBearing benchmarkAlpha benchmarkRMax ↔
      5 < r ∧ r ≤ 800 := by
  rw [geomC3_obsPos, geomC3_firstBearing,
    add_smul_unitDir_mem_priorSourceSet_iff benchmarkRNear_nonneg benchmarkAlpha_pos.le
      benchmarkAlpha_lt_pi_div_two,
    benchmarkRNear_def, benchmarkRMax_def, benchmarkDomainRadius_def]
  have hpt : pt2 1000 0 + r • unitDir 0 = pt2 (1000 + r) 0 := by
    rw [unitDir_def, Real.cos_zero, Real.sin_zero, pt2_smul, pt2_add]
    simp
  rw [hpt, norm_pt2]
  constructor
  · rintro ⟨hr₅, _, hnorm⟩
    have hpos : 0 ≤ 1000 + r := by linarith
    have hsq : 1000 + r = √((1000 + r) ^ 2 + 0 ^ 2) := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos]
    exact ⟨hr₅, by linarith⟩
  · rintro ⟨hr₅, hr₈₀₀⟩
    have hpos : 0 ≤ 1000 + r := by linarith
    refine ⟨hr₅, by linarith, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos]
    linarith

/-- Tight two-decimal enclosure `994.98 < √990000 < 994.99` certifying the `≈ 995` m first-bearing
ray extent in geometry `C4`. -/
theorem sqrt_990000_bounds : 994.98 < √(990000 : ℝ) ∧ √(990000 : ℝ) < 994.99 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 994.98)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 994.99)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Exact first-bearing ray extent in `geomC4` (`A₁ = (1500, 0)`, `θ₁ = π / 2`): a point
`pt2 1500 0 + r • unitDir (π / 2)` belongs to `priorSourceSet` if and only if
`5 < r ≤ √990000`. -/
theorem geomC4_ray_mem_priorSourceSet_iff {r : ℝ} :
    pt2 1500 0 + r • unitDir (Real.pi / 2) ∈
        priorSourceSet benchmarkDomainRadius benchmarkRNear
          geomC4.obsPos geomC4.firstBearing benchmarkAlpha benchmarkRMax ↔
      5 < r ∧ r ≤ √990000 := by
  rw [geomC4_obsPos, geomC4_firstBearing,
    add_smul_unitDir_mem_priorSourceSet_iff benchmarkRNear_nonneg benchmarkAlpha_pos.le
      benchmarkAlpha_lt_pi_div_two,
    benchmarkRNear_def, benchmarkRMax_def, benchmarkDomainRadius_def,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1800)]
  have hpt : pt2 1500 0 + r • unitDir (Real.pi / 2) = pt2 1500 r := by
    rw [unitDir_def, Real.cos_pi_div_two, Real.sin_pi_div_two, pt2_smul, pt2_add]
    simp
  rw [hpt, norm_pt2_sq]
  constructor
  · rintro ⟨hr₅, _, hsq⟩
    have hr_sq : r ^ 2 ≤ 990000 := by linarith
    have hr_le : r ≤ √990000 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ r)]
      exact Real.sqrt_le_sqrt hr_sq
    exact ⟨hr₅, hr_le⟩
  · rintro ⟨hr₅, hr_le⟩
    have hr_1500 : r ≤ 1500 := by linarith [sqrt_990000_bounds.2]
    have hr_sq : r ^ 2 ≤ 990000 := by
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ r) hr_le 2
      rwa [Real.sq_sqrt (by norm_num)] at h
    exact ⟨hr₅, hr_1500, by linarith⟩

/-- Exact first-bearing ray extent in `geomC5` (`A₁ = (1500, 0)`, `θ₁ = π`): a point
`pt2 1500 0 + r • unitDir π` belongs to `priorSourceSet` if and only if `5 < r ≤ 1500`. -/
theorem geomC5_ray_mem_priorSourceSet_iff {r : ℝ} :
    pt2 1500 0 + r • unitDir Real.pi ∈
        priorSourceSet benchmarkDomainRadius benchmarkRNear
          geomC5.obsPos geomC5.firstBearing benchmarkAlpha benchmarkRMax ↔
      5 < r ∧ r ≤ 1500 := by
  rw [geomC5_obsPos, geomC5_firstBearing,
    add_smul_unitDir_mem_priorSourceSet_iff benchmarkRNear_nonneg benchmarkAlpha_pos.le
      benchmarkAlpha_lt_pi_div_two,
    benchmarkRNear_def, benchmarkRMax_def, benchmarkDomainRadius_def]
  have hpt : pt2 1500 0 + r • unitDir Real.pi = pt2 (1500 - r) 0 := by
    rw [unitDir_def, Real.cos_pi, Real.sin_pi, pt2_smul, pt2_add, pt2_ext_iff]
    constructor <;> ring
  rw [hpt, norm_pt2]
  constructor
  · rintro ⟨hr₅, hr₁₅₀₀, -⟩
    exact ⟨hr₅, hr₁₅₀₀⟩
  · rintro ⟨hr₅, hr₁₅₀₀⟩
    have hpos : 0 ≤ 1500 - r := by linarith
    refine ⟨hr₅, hr₁₅₀₀, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos]
    linarith

/-- The explicit source `witnessSourceC1` belongs to `priorSourceSet` in geometry `C1`. -/
theorem witnessSourceC1_mem_priorSourceSet :
    witnessSourceC1 ∈
      priorSourceSet benchmarkDomainRadius benchmarkRNear
        geomC1.obsPos geomC1.firstBearing benchmarkAlpha benchmarkRMax := by
  rw [witnessSourceC1_def, geomC1_obsPos, geomC1_firstBearing]
  exact geomC1_ray_mem_priorSourceSet_iff.mpr ⟨by norm_num, by norm_num⟩

/-- The explicit source `witnessSourceC2` belongs to `priorSourceSet` in geometry `C2`
(certified directly via the triangle inequality `‖(1500, 0) + 100 • e(θ₁)‖ ≤ 1600 ≤ 1800`). -/
theorem witnessSourceC2_mem_priorSourceSet :
    witnessSourceC2 ∈
      priorSourceSet benchmarkDomainRadius benchmarkRNear
        geomC2.obsPos geomC2.firstBearing benchmarkAlpha benchmarkRMax := by
  rw [witnessSourceC2_def,
    add_smul_unitDir_mem_priorSourceSet_iff benchmarkRNear_nonneg benchmarkAlpha_pos.le
      benchmarkAlpha_lt_pi_div_two,
    benchmarkRNear_def, benchmarkRMax_def, benchmarkDomainRadius_def]
  refine ⟨by norm_num, by norm_num, ?_⟩
  calc
    ‖geomC2.obsPos + (100 : ℝ) • unitDir geomC2.firstBearing‖
        ≤ ‖geomC2.obsPos‖ + ‖(100 : ℝ) • unitDir geomC2.firstBearing‖ := norm_add_le _ _
    _ = 1500 + 100 := by
        rw [geomC2_obsPos, norm_pt2, zero_pow two_ne_zero, add_zero,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1500), norm_smul, norm_unitDir]
        norm_num
    _ ≤ 1800 := by norm_num

/-- The explicit source `witnessSourceC3` belongs to `priorSourceSet` in geometry `C3`. -/
theorem witnessSourceC3_mem_priorSourceSet :
    witnessSourceC3 ∈
      priorSourceSet benchmarkDomainRadius benchmarkRNear
        geomC3.obsPos geomC3.firstBearing benchmarkAlpha benchmarkRMax := by
  rw [witnessSourceC3_def, geomC3_obsPos, geomC3_firstBearing]
  exact geomC3_ray_mem_priorSourceSet_iff.mpr ⟨by norm_num, by norm_num⟩

/-- The explicit source `witnessSourceC4` belongs to `priorSourceSet` in geometry `C4`. -/
theorem witnessSourceC4_mem_priorSourceSet :
    witnessSourceC4 ∈
      priorSourceSet benchmarkDomainRadius benchmarkRNear
        geomC4.obsPos geomC4.firstBearing benchmarkAlpha benchmarkRMax := by
  rw [witnessSourceC4_def, geomC4_obsPos, geomC4_firstBearing]
  exact geomC4_ray_mem_priorSourceSet_iff.mpr
    ⟨by norm_num, by linarith [sqrt_990000_bounds.1]⟩

/-- The explicit source `witnessSourceC5` belongs to `priorSourceSet` in geometry `C5`. -/
theorem witnessSourceC5_mem_priorSourceSet :
    witnessSourceC5 ∈
      priorSourceSet benchmarkDomainRadius benchmarkRNear
        geomC5.obsPos geomC5.firstBearing benchmarkAlpha benchmarkRMax := by
  rw [witnessSourceC5_def, geomC5_obsPos, geomC5_firstBearing]
  exact geomC5_ray_mem_priorSourceSet_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Nonemptiness of the first-observation possible source set `ℱ₁` in geometry `C1`. -/
theorem priorSourceSet_geomC1_nonempty :
    (priorSourceSet benchmarkDomainRadius benchmarkRNear
      geomC1.obsPos geomC1.firstBearing benchmarkAlpha benchmarkRMax).Nonempty :=
  ⟨witnessSourceC1, witnessSourceC1_mem_priorSourceSet⟩

/-- Nonemptiness of the first-observation possible source set `ℱ₁` in geometry `C2`. -/
theorem priorSourceSet_geomC2_nonempty :
    (priorSourceSet benchmarkDomainRadius benchmarkRNear
      geomC2.obsPos geomC2.firstBearing benchmarkAlpha benchmarkRMax).Nonempty :=
  ⟨witnessSourceC2, witnessSourceC2_mem_priorSourceSet⟩

/-- Nonemptiness of the first-observation possible source set `ℱ₁` in geometry `C3`. -/
theorem priorSourceSet_geomC3_nonempty :
    (priorSourceSet benchmarkDomainRadius benchmarkRNear
      geomC3.obsPos geomC3.firstBearing benchmarkAlpha benchmarkRMax).Nonempty :=
  ⟨witnessSourceC3, witnessSourceC3_mem_priorSourceSet⟩

/-- Nonemptiness of the first-observation possible source set `ℱ₁` in geometry `C4`. -/
theorem priorSourceSet_geomC4_nonempty :
    (priorSourceSet benchmarkDomainRadius benchmarkRNear
      geomC4.obsPos geomC4.firstBearing benchmarkAlpha benchmarkRMax).Nonempty :=
  ⟨witnessSourceC4, witnessSourceC4_mem_priorSourceSet⟩

/-- Nonemptiness of the first-observation possible source set `ℱ₁` in geometry `C5`. -/
theorem priorSourceSet_geomC5_nonempty :
    (priorSourceSet benchmarkDomainRadius benchmarkRNear
      geomC5.obsPos geomC5.firstBearing benchmarkAlpha benchmarkRMax).Nonempty :=
  ⟨witnessSourceC5, witnessSourceC5_mem_priorSourceSet⟩

private lemma observe_ray_eq_normal {A₁ : EuclideanSpace ℝ (Fin 2)} {θ₁ r R : ℝ}
    (hr : benchmarkRNear < r) (hrR : r ≤ R) (hθ₁ : θ₁ ∈ Set.Ioc (-Real.pi) Real.pi) :
    observe benchmarkRNear R (A₁ + r • unitDir θ₁) A₁ 0 = .normal θ₁ := by
  have hr_pos : 0 < r := benchmarkRNear_pos.trans hr
  have hnorm : ‖(A₁ + r • unitDir θ₁) - A₁‖ = r := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_unitDir, mul_one]
  have hdx : (A₁ + r • unitDir θ₁) 0 - A₁ 0 = r * Real.cos θ₁ := by
    simp [unitDir_def, pt2_smul]
  have hdy : (A₁ + r • unitDir θ₁) 1 - A₁ 1 = r * Real.sin θ₁ := by
    simp [unitDir_def, pt2_smul]
  have hcpx : (⟨r * Real.cos θ₁, r * Real.sin θ₁⟩ : ℂ) =
      (r : ℂ) * (Complex.cos θ₁ + Complex.sin θ₁ * Complex.I) := by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hatan : atan2 (r * Real.sin θ₁) (r * Real.cos θ₁) = θ₁ := by
    rw [atan2_def, hcpx, Complex.arg_mul_cos_add_sin_mul_I hr_pos hθ₁]
  rw [observe_eq_normal_iff, hnorm, hdx, hdy, hatan, add_zero]
  exact ⟨hr, hrR, rfl⟩

/-- Under any valid reception radius `R ∈ [benchmarkRMin, benchmarkRMax]`, a noiseless initial
observation of `witnessSourceC1` at `geomC1.obsPos` produces `.normal geomC1.firstBearing`. -/
theorem observe_witnessSourceC1_eq_normal {R : ℝ}
    (hR : R ∈ Set.Icc benchmarkRMin benchmarkRMax) :
    observe benchmarkRNear R witnessSourceC1 geomC1.obsPos 0 = .normal geomC1.firstBearing := by
  rw [witnessSourceC1_def]
  refine observe_ray_eq_normal (by rw [benchmarkRNear_def]; norm_num) ?_ ?_
  · linarith [hR.1, benchmarkRMin_def]
  · rw [geomC1_firstBearing]
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

/-- Under any valid reception radius `R ∈ [benchmarkRMin, benchmarkRMax]`, a noiseless initial
observation of `witnessSourceC2` at `geomC2.obsPos` produces `.normal geomC2.firstBearing`. -/
theorem observe_witnessSourceC2_eq_normal {R : ℝ}
    (hR : R ∈ Set.Icc benchmarkRMin benchmarkRMax) :
    observe benchmarkRNear R witnessSourceC2 geomC2.obsPos 0 = .normal geomC2.firstBearing := by
  rw [witnessSourceC2_def]
  refine observe_ray_eq_normal (by rw [benchmarkRNear_def]; norm_num) ?_ ?_
  · linarith [hR.1, benchmarkRMin_def]
  · rw [geomC2_firstBearing]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Under any valid reception radius `R ∈ [benchmarkRMin, benchmarkRMax]`, a noiseless initial
observation of `witnessSourceC3` at `geomC3.obsPos` produces `.normal geomC3.firstBearing`. -/
theorem observe_witnessSourceC3_eq_normal {R : ℝ}
    (hR : R ∈ Set.Icc benchmarkRMin benchmarkRMax) :
    observe benchmarkRNear R witnessSourceC3 geomC3.obsPos 0 = .normal geomC3.firstBearing := by
  rw [witnessSourceC3_def]
  refine observe_ray_eq_normal (by rw [benchmarkRNear_def]; norm_num) ?_ ?_
  · linarith [hR.1, benchmarkRMin_def]
  · rw [geomC3_firstBearing]
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

/-- Under any valid reception radius `R ∈ [benchmarkRMin, benchmarkRMax]`, a noiseless initial
observation of `witnessSourceC4` at `geomC4.obsPos` produces `.normal geomC4.firstBearing`. -/
theorem observe_witnessSourceC4_eq_normal {R : ℝ}
    (hR : R ∈ Set.Icc benchmarkRMin benchmarkRMax) :
    observe benchmarkRNear R witnessSourceC4 geomC4.obsPos 0 = .normal geomC4.firstBearing := by
  rw [witnessSourceC4_def]
  refine observe_ray_eq_normal (by rw [benchmarkRNear_def]; norm_num) ?_ ?_
  · linarith [hR.1, benchmarkRMin_def]
  · rw [geomC4_firstBearing]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Under any valid reception radius `R ∈ [benchmarkRMin, benchmarkRMax]`, a noiseless initial
observation of `witnessSourceC5` at `geomC5.obsPos` produces `.normal geomC5.firstBearing`. -/
theorem observe_witnessSourceC5_eq_normal {R : ℝ}
    (hR : R ∈ Set.Icc benchmarkRMin benchmarkRMax) :
    observe benchmarkRNear R witnessSourceC5 geomC5.obsPos 0 = .normal geomC5.firstBearing := by
  rw [witnessSourceC5_def]
  refine observe_ray_eq_normal (by rw [benchmarkRNear_def]; norm_num) ?_ ?_
  · linarith [hR.1, benchmarkRMin_def]
  · rw [geomC5_firstBearing]
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩

end BearingLocalization

end
