module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanat Biswas, Li Qiao, Andrew Dempster, "A
   Novel a priori State Computation Strategy for the Unscented Kalman Filter to Improve
   Computational Efficiency", arXiv:1608.05497 (v1), https://arxiv.org/abs/1608.05497, DOI:
   https://doi.org/10.1109/TAC.2016.2599291. Original paper copyright (c) 2016 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1608_05497.ComplexityAnalysis
public import Papers.arxiv_1608_05497.ExactErrorDecomposition
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Benchmark Models, Smoothness Guarantees, and Source Discrepancy Counterexamples

Formalization of the two nonlinear estimation benchmarks analyzed in the paper—the three-state
atmospheric re-entry vehicle tracking problem and the eight-state low Earth orbit (LEO) satellite
navigation model with GPS/Galileo pseudorange measurements—together with formal counterexamples
for two typographical/algebraic discrepancies in the source equations.

## Main declarations

* `Papers.arxiv_1608_05497.reentryDrift`, `Papers.arxiv_1608_05497.radarRange`,
  `Papers.arxiv_1608_05497.reentryInitCov_posDef`,
  `Papers.arxiv_1608_05497.reentryProcessCov_posDef`,
  `Papers.arxiv_1608_05497.contDiff_reentryDrift`,
  `Papers.arxiv_1608_05497.contDiffAt_radarRange`:
  three-dimensional re-entry vehicle dynamics, radar range measurement, positive definiteness of
  the benchmark covariance matrices, and real-analytic smoothness guarantees.
* `Papers.arxiv_1608_05497.leoPos`, `Papers.arxiv_1608_05497.leoVel`,
  `Papers.arxiv_1608_05497.leoSatelliteDrift`, `Papers.arxiv_1608_05497.gnssPseudorange`,
  `Papers.arxiv_1608_05497.gnssPseudorangeGal`,
  `Papers.arxiv_1608_05497.contDiff_leoSatelliteDrift`,
  `Papers.arxiv_1608_05497.contDiffAt_gnssPseudorange`:
  eight-dimensional LEO satellite orbital and dual-constellation receiver clock dynamics, GNSS
  pseudorange measurement models, and smoothness away from emitter-receiver coincidence.
* `Papers.arxiv_1608_05497.erratum_eq_K_KSP_rhs`,
  `Papers.arxiv_1608_05497.erratum_eq_K_KSP_counterexample`,
  `Papers.arxiv_1608_05497.erratum_eq_C_ESP_rhs`,
  `Papers.arxiv_1608_05497.erratum_eq_C_ESP_counterexample`:
  concrete counterexamples disproving the printed Kalman-gain perturbation formula (eq. (36))
  and the typographical parameter substitution in the ESPUKF percentage efficiency formula
  (eq. (68)).

## Source correspondence

* Section V (`Representative_case_study.tex`, `arXiv:1608.05497v1`): eqs. (69)–(71), eq. (72),
  and benchmark parameters.
* Section VI (`satnav.tex`): eqs. (73)–(76).
* Section III-A-2 (`Proposed_Strategy.tex`, eq. (36)) and Section IV-B (`complexity.tex`,
  eq. (68)).

## Formalization notes

* Section III-A-2, eq. (36) in `Proposed_Strategy.tex` prints the Kalman gain perturbation using
  $\widetilde{\bm{S}}^{-1}\bm{S}_e(\bm{S}_e + \bm{S}_e\widetilde{\bm{S}}^{-1}\bm{S}_e)\bm{S}_e
  \widetilde{\bm{S}}^{-1}$ instead of $\widetilde{\bm{S}}^{-1}\bm{S}_e(\widetilde{\bm{S}} +
  \bm{S}_e)^{-1}$; `erratum_eq_K_KSP_counterexample` exhibits a scalar counterexample (`1/2 ≠ -1`).
* Section IV-B, eq. (68) in `complexity.tex` prints an undefined symbol `k` in place of `j` in the
  numerator of $C_{ESP}$; `erratum_eq_C_ESP_counterexample` shows that at `(n, h, j, k) =
  (1, 1, 2, 1)` the printed expression evaluates to `0` whereas the true percentage efficiency
  reduction is `50 / 13`.
-/

public section

namespace Papers.arxiv_1608_05497

noncomputable section

open Matrix PaperLib.Quadrature
open scoped ContDiff

/-! ### 1. Re-Entry Vehicle Benchmark Model -/

section ReentryVehicle

/-- Deterministic continuous-time drift vector field for the three-state atmospheric re-entry
vehicle model (eqs. (69)–(71)): altitude `x 0`, downward velocity `x 1`, and constant
ballistic coefficient `x 2`. -/
@[expose] def reentryDrift (lam : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-x 1, -Real.exp (-lam * x 0) * x 1 ^ 2 * x 2, 0]

/-- Definitional unfolding of `reentryDrift`. -/
lemma reentryDrift_def (lam : ℝ) :
    reentryDrift lam = fun x ↦ ![-x 1, -Real.exp (-lam * x 0) * x 1 ^ 2 * x 2, 0] := rfl

@[simp] lemma reentryDrift_zero (lam : ℝ) (x : Fin 3 → ℝ) :
    reentryDrift lam x 0 = -x 1 := rfl

@[simp] lemma reentryDrift_one (lam : ℝ) (x : Fin 3 → ℝ) :
    reentryDrift lam x 1 = -Real.exp (-lam * x 0) * x 1 ^ 2 * x 2 := rfl

@[simp] lemma reentryDrift_two (lam : ℝ) (x : Fin 3 → ℝ) :
    reentryDrift lam x 2 = 0 := rfl

/-- Slant-range radar measurement function $\sqrt{M^2 + (x_1 - H)^2}$
(eq. (72)). -/
@[expose] def radarRange (M H : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (M ^ 2 + (x 0 - H) ^ 2)

/-- Definitional unfolding of `radarRange`. -/
lemma radarRange_def (M H : ℝ) :
    radarRange M H = fun x ↦ Real.sqrt (M ^ 2 + (x 0 - H) ^ 2) := rfl

@[simp] lemma radarRange_apply (M H : ℝ) (x : Fin 3 → ℝ) :
    radarRange M H x = Real.sqrt (M ^ 2 + (x 0 - H) ^ 2) := rfl

/-- Radar altitude parameter $H = 100000\text{ ft}$ in the re-entry benchmark. -/
@[expose] def reentryRadarAlt : ℝ := 100000

/-- Horizontal distance $M = 100000\text{ ft}$ between the radar and the re-entry trajectory. -/
@[expose] def reentryRadarHoriz : ℝ := 100000

/-- Atmospheric density decay constant $\lambda = 5 \times 10^{-5}$ in the re-entry benchmark. -/
@[expose] def reentryAirDensityConst : ℝ := 5e-5

/-- True initial state vector $[30000, 20000, 10^{-3}]^\top$ in the re-entry benchmark. -/
@[expose] def reentryTrueInit : Fin 3 → ℝ := ![30000, 20000, 1e-3]

/-- Definitional unfolding of `reentryTrueInit`. -/
lemma reentryTrueInit_def : reentryTrueInit = ![30000, 20000, 1e-3] := rfl

@[simp] lemma reentryTrueInit_zero : reentryTrueInit 0 = 30000 := rfl
@[simp] lemma reentryTrueInit_one : reentryTrueInit 1 = 20000 := rfl
@[simp] lemma reentryTrueInit_two : reentryTrueInit 2 = 1e-3 := rfl

/-- Filter initial state estimate $[300000, 20000, 3 \times 10^{-5}]^\top$ in the re-entry
benchmark. -/
@[expose] def reentryEstInit : Fin 3 → ℝ := ![300000, 20000, 3e-5]

/-- Definitional unfolding of `reentryEstInit`. -/
lemma reentryEstInit_def : reentryEstInit = ![300000, 20000, 3e-5] := rfl

@[simp] lemma reentryEstInit_zero : reentryEstInit 0 = 300000 := rfl
@[simp] lemma reentryEstInit_one : reentryEstInit 1 = 20000 := rfl
@[simp] lemma reentryEstInit_two : reentryEstInit 2 = 3e-5 := rfl

/-- Initial filter error covariance $\bm{P}(0) = \mathrm{diag}(10^6, 4\times 10^6,
10^{-4})$ in the re-entry benchmark. -/
@[expose] def reentryInitCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![10 ^ 6, 4 * 10 ^ 6, 10 ^ (-4 : ℤ)]

/-- Definitional unfolding of `reentryInitCov`. -/
lemma reentryInitCov_def :
    reentryInitCov = Matrix.diagonal ![10 ^ 6, 4 * 10 ^ 6, 10 ^ (-4 : ℤ)] := rfl

/-- Discrete-time process noise covariance $\bm{Q} = \mathrm{diag}(10^{-30}, 10^{-30},
10^{-30})$ in the re-entry benchmark. -/
@[expose] def reentryProcessCov : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![10 ^ (-30 : ℤ), 10 ^ (-30 : ℤ), 10 ^ (-30 : ℤ)]

/-- Definitional unfolding of `reentryProcessCov`. -/
lemma reentryProcessCov_def :
    reentryProcessCov = Matrix.diagonal ![10 ^ (-30 : ℤ), 10 ^ (-30 : ℤ), 10 ^ (-30 : ℤ)] := rfl

/-- Radar range measurement noise variance $R = 10^4$ in the re-entry benchmark. -/
@[expose] def reentryMeasVar : ℝ := 10 ^ 4

/-- The re-entry benchmark initial covariance `reentryInitCov` is strictly positive definite. -/
theorem reentryInitCov_posDef : reentryInitCov.PosDef := by
  rw [reentryInitCov_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- The re-entry benchmark process noise covariance `reentryProcessCov` is strictly positive
definite. -/
theorem reentryProcessCov_posDef : reentryProcessCov.PosDef := by
  rw [reentryProcessCov_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Non-degenerate instantiation of `ukfSigmaPoint` on the re-entry benchmark initial state and
covariance: the weighted mean with $\kappa = 0$ recovers `reentryEstInit`. -/
theorem reentry_ukf_weightedMean_eq :
    ∑ i : SigmaPointIdx 3,
      ukfWeight 3 0 i •
        ukfSigmaPoint 0 reentryEstInit reentryInitCov_posDef.posSemidef (by norm_num) i =
      reentryEstInit :=
  ukf_weightedMean_eq 0 reentryEstInit reentryInitCov_posDef.posSemidef (by norm_num)

/-- Non-degenerate instantiation of `ukfSigmaPoint` on the re-entry benchmark initial state and
covariance: the weighted covariance with $\kappa = 0$ recovers `reentryInitCov`. -/
theorem reentry_ukf_weightedCov_eq :
    ∑ i : SigmaPointIdx 3,
      ukfWeight 3 0 i •
        vecMulVec
          (ukfSigmaPoint 0 reentryEstInit reentryInitCov_posDef.posSemidef (by norm_num) i -
            reentryEstInit)
          (ukfSigmaPoint 0 reentryEstInit reentryInitCov_posDef.posSemidef (by norm_num) i -
            reentryEstInit) =
      reentryInitCov :=
  ukf_weightedCov_eq 0 reentryEstInit reentryInitCov_posDef.posSemidef (by norm_num)

private lemma contDiff_coord {m : ℕ} (i : Fin m) :
    ContDiff ℝ ω (fun x : Fin m → ℝ ↦ x i) :=
  contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin m ↦ ℝ) (i := i)

/-- The re-entry vehicle drift vector field `reentryDrift lam` is real-analytic (`ContDiff ℝ ω`) on
all of $\mathbb{R}^3$. -/
theorem contDiff_reentryDrift (lam : ℝ) : ContDiff ℝ ω (reentryDrift lam) := by
  refine contDiff_pi' fun i ↦ ?_
  fin_cases i
  · exact (contDiff_coord (1 : Fin 3)).neg
  · have h0 : ContDiff ℝ ω (fun x : Fin 3 → ℝ ↦ x 0) := contDiff_coord 0
    have h1 : ContDiff ℝ ω (fun x : Fin 3 → ℝ ↦ x 1) := contDiff_coord 1
    have h2 : ContDiff ℝ ω (fun x : Fin 3 → ℝ ↦ x 2) := contDiff_coord 2
    have hexp : ContDiff ℝ ω (fun x : Fin 3 → ℝ ↦ Real.exp (-lam * x 0)) :=
      (contDiff_const.mul h0).exp
    exact (hexp.neg.mul (h1.pow 2)).mul h2
  · exact contDiff_const

/-- The radar range measurement `radarRange M H` is real-analytic (`ContDiffAt ℝ ω`) at every state
`x : Fin 3 → ℝ` whenever the horizontal offset `M ≠ 0`. -/
theorem contDiffAt_radarRange {M H : ℝ} (hM : M ≠ 0) (x : Fin 3 → ℝ) :
    ContDiffAt ℝ ω (radarRange M H) x := by
  have h0 : ContDiff ℝ ω (fun y : Fin 3 → ℝ ↦ y 0) := contDiff_coord 0
  have hpoly : ContDiff ℝ ω (fun y : Fin 3 → ℝ ↦ M ^ 2 + (y 0 - H) ^ 2) :=
    contDiff_const.add ((h0.sub contDiff_const).pow 2)
  have hpos : 0 < M ^ 2 + (x 0 - H) ^ 2 := by
    have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
    have hx2 : 0 ≤ (x 0 - H) ^ 2 := sq_nonneg _
    linarith
  exact hpoly.contDiffAt.sqrt hpos.ne'

/-- Global real-analytic smoothness `ContDiff ℝ ω (radarRange M H)` whenever `M ≠ 0`. -/
theorem contDiff_radarRange {M H : ℝ} (hM : M ≠ 0) : ContDiff ℝ ω (radarRange M H) :=
  contDiff_iff_contDiffAt.mpr (contDiffAt_radarRange hM)

end ReentryVehicle

/-! ### 2. LEO Satellite & GNSS Pseudorange Model -/

section SatelliteNavigation

/-- ECI position vector $\bm{r} = [x, y, z]^\top$ extracted from the eight-dimensional LEO
satellite state vector (eq. (73)). -/
@[expose] def leoPos (x : Fin 8 → ℝ) : Fin 3 → ℝ := ![x 0, x 1, x 2]

/-- Definitional unfolding of `leoPos`. -/
lemma leoPos_def : leoPos = fun x ↦ ![x 0, x 1, x 2] := rfl

@[simp] lemma leoPos_zero (x : Fin 8 → ℝ) : leoPos x 0 = x 0 := rfl
@[simp] lemma leoPos_one (x : Fin 8 → ℝ) : leoPos x 1 = x 1 := rfl
@[simp] lemma leoPos_two (x : Fin 8 → ℝ) : leoPos x 2 = x 2 := rfl

/-- ECI velocity vector $\bm{v} = [v_x, v_y, v_z]^\top$ extracted from the eight-dimensional LEO
satellite state vector (eq. (73)). -/
@[expose] def leoVel (x : Fin 8 → ℝ) : Fin 3 → ℝ := ![x 3, x 4, x 5]

/-- Definitional unfolding of `leoVel`. -/
lemma leoVel_def : leoVel = fun x ↦ ![x 3, x 4, x 5] := rfl

@[simp] lemma leoVel_zero (x : Fin 8 → ℝ) : leoVel x 0 = x 3 := rfl
@[simp] lemma leoVel_one (x : Fin 8 → ℝ) : leoVel x 1 = x 4 := rfl
@[simp] lemma leoVel_two (x : Fin 8 → ℝ) : leoVel x 2 = x 5 := rfl

/-- GPS receiver clock bias state $\delta t_{GPS}$ (`x 6`) in the eight-dimensional LEO state
vector. -/
@[expose] def leoClockBiasGPS (x : Fin 8 → ℝ) : ℝ := x 6

@[simp] lemma leoClockBiasGPS_apply (x : Fin 8 → ℝ) : leoClockBiasGPS x = x 6 := rfl

/-- Galileo receiver clock bias state $\delta t_{GAL}$ (`x 7`) in the eight-dimensional LEO state
vector. -/
@[expose] def leoClockBiasGal (x : Fin 8 → ℝ) : ℝ := x 7

@[simp] lemma leoClockBiasGal_apply (x : Fin 8 → ℝ) : leoClockBiasGal x = x 7 := rfl

/-- Deterministic continuous-time drift vector field for the eight-dimensional LEO satellite
orbital and receiver-clock model (eqs. (73)–(75)),
parameterized by the gravitational acceleration field `accel : (Fin 3 → ℝ) → (Fin 3 → ℝ)`. -/
@[expose] def leoSatelliteDrift (accel : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![x 3, x 4, x 5, accel (leoPos x) 0, accel (leoPos x) 1, accel (leoPos x) 2, 0, 0]

/-- Definitional unfolding of `leoSatelliteDrift`. -/
lemma leoSatelliteDrift_def (accel : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    leoSatelliteDrift accel = fun x ↦
      ![x 3, x 4, x 5, accel (leoPos x) 0, accel (leoPos x) 1, accel (leoPos x) 2, 0, 0] := rfl

@[simp] lemma leoSatelliteDrift_zero (accel : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 8 → ℝ) :
    leoSatelliteDrift accel x 0 = x 3 := rfl
@[simp] lemma leoSatelliteDrift_one (accel : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 8 → ℝ) :
    leoSatelliteDrift accel x 1 = x 4 := rfl
@[simp] lemma leoSatelliteDrift_two (accel : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 8 → ℝ) :
    leoSatelliteDrift accel x 2 = x 5 := rfl
@[simp] lemma leoSatelliteDrift_three (accel : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 8 → ℝ) :
    leoSatelliteDrift accel x 3 = accel (leoPos x) 0 := rfl
@[simp] lemma leoSatelliteDrift_four (accel : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 8 → ℝ) :
    leoSatelliteDrift accel x 4 = accel (leoPos x) 1 := rfl
@[simp] lemma leoSatelliteDrift_five (accel : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 8 → ℝ) :
    leoSatelliteDrift accel x 5 = accel (leoPos x) 2 := rfl
@[simp] lemma leoSatelliteDrift_six (accel : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 8 → ℝ) :
    leoSatelliteDrift accel x 6 = 0 := rfl
@[simp] lemma leoSatelliteDrift_seven (accel : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 8 → ℝ) :
    leoSatelliteDrift accel x 7 = 0 := rfl

/-- If the gravitational acceleration field `accel` is real-analytic (`ContDiff ℝ ω`), then the
eight-state LEO satellite drift `leoSatelliteDrift accel` is real-analytic on $\mathbb{R}^8$. -/
theorem contDiff_leoSatelliteDrift {accel : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (haccel : ContDiff ℝ ω accel) :
    ContDiff ℝ ω (leoSatelliteDrift accel) := by
  have hpos : ContDiff ℝ ω leoPos := by
    refine contDiff_pi' fun i ↦ ?_
    fin_cases i
    · exact contDiff_coord (0 : Fin 8)
    · exact contDiff_coord (1 : Fin 8)
    · exact contDiff_coord (2 : Fin 8)
  have hcomp : ContDiff ℝ ω (fun x ↦ accel (leoPos x)) := haccel.comp hpos
  refine contDiff_pi' fun i ↦ ?_
  fin_cases i
  · exact contDiff_coord (3 : Fin 8)
  · exact contDiff_coord (4 : Fin 8)
  · exact contDiff_coord (5 : Fin 8)
  · exact (contDiff_coord (0 : Fin 3)).comp hcomp
  · exact (contDiff_coord (1 : Fin 3)).comp hcomp
  · exact (contDiff_coord (2 : Fin 3)).comp hcomp
  · exact contDiff_const
  · exact contDiff_const

/-- Euclidean geometric range $\|\bm{r} - \bm{r}_{sat}\|_2$ in $\mathbb{R}^3$. -/
@[expose] def geometricRange3D (rSat r : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((r 0 - rSat 0) ^ 2 + (r 1 - rSat 1) ^ 2 + (r 2 - rSat 2) ^ 2)

/-- Definitional unfolding of `geometricRange3D`. -/
lemma geometricRange3D_def (rSat r : Fin 3 → ℝ) :
    geometricRange3D rSat r =
      Real.sqrt ((r 0 - rSat 0) ^ 2 + (r 1 - rSat 1) ^ 2 + (r 2 - rSat 2) ^ 2) := rfl

@[simp] lemma geometricRange3D_apply (rSat r : Fin 3 → ℝ) :
    geometricRange3D rSat r =
      Real.sqrt ((r 0 - rSat 0) ^ 2 + (r 1 - rSat 1) ^ 2 + (r 2 - rSat 2) ^ 2) := rfl

/-- GPS pseudorange observation model (eq. (76)) using the GPS receiver clock bias
$\delta t_{GPS} = x_6$. -/
@[expose] def gnssPseudorange (rSat : Fin 3 → ℝ) (c dtSat dtIono : ℝ)
    (x : Fin 8 → ℝ) : ℝ :=
  geometricRange3D rSat (leoPos x) + c * (leoClockBiasGPS x - dtSat) + dtIono

/-- Definitional unfolding of `gnssPseudorange`. -/
lemma gnssPseudorange_def (rSat : Fin 3 → ℝ) (c dtSat dtIono : ℝ) :
    gnssPseudorange rSat c dtSat dtIono = fun x ↦
      geometricRange3D rSat (leoPos x) + c * (leoClockBiasGPS x - dtSat) + dtIono := rfl

@[simp] lemma gnssPseudorange_apply (rSat : Fin 3 → ℝ) (c dtSat dtIono : ℝ)
    (x : Fin 8 → ℝ) :
    gnssPseudorange rSat c dtSat dtIono x =
      geometricRange3D rSat (leoPos x) + c * (leoClockBiasGPS x - dtSat) + dtIono := rfl

/-- Galileo pseudorange observation model (eq. (76)) using the Galileo receiver clock bias
$\delta t_{GAL} = x_7$. -/
@[expose] def gnssPseudorangeGal (rSat : Fin 3 → ℝ) (c dtSat dtIono : ℝ)
    (x : Fin 8 → ℝ) : ℝ :=
  geometricRange3D rSat (leoPos x) + c * (leoClockBiasGal x - dtSat) + dtIono

/-- Definitional unfolding of `gnssPseudorangeGal`. -/
lemma gnssPseudorangeGal_def (rSat : Fin 3 → ℝ) (c dtSat dtIono : ℝ) :
    gnssPseudorangeGal rSat c dtSat dtIono = fun x ↦
      geometricRange3D rSat (leoPos x) + c * (leoClockBiasGal x - dtSat) + dtIono := rfl

@[simp] lemma gnssPseudorangeGal_apply (rSat : Fin 3 → ℝ) (c dtSat dtIono : ℝ)
    (x : Fin 8 → ℝ) :
    gnssPseudorangeGal rSat c dtSat dtIono x =
      geometricRange3D rSat (leoPos x) + c * (leoClockBiasGal x - dtSat) + dtIono := rfl

private lemma sq_sum_pos_of_ne {r rSat : Fin 3 → ℝ} (hne : r ≠ rSat) :
    0 < (r 0 - rSat 0) ^ 2 + (r 1 - rSat 1) ^ 2 + (r 2 - rSat 2) ^ 2 := by
  have h0 : 0 ≤ (r 0 - rSat 0) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (r 1 - rSat 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (r 2 - rSat 2) ^ 2 := sq_nonneg _
  by_contra hle; push Not at hle
  have h0' : r 0 - rSat 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h1' : r 1 - rSat 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h2' : r 2 - rSat 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  apply hne
  ext i
  fin_cases i
  · exact sub_eq_zero.mp h0'
  · exact sub_eq_zero.mp h1'
  · exact sub_eq_zero.mp h2'

private lemma contDiffAt_geometricRange3D_leoPos {rSat : Fin 3 → ℝ} {x : Fin 8 → ℝ}
    (hne : leoPos x ≠ rSat) :
    ContDiffAt ℝ ω (fun y : Fin 8 → ℝ ↦ geometricRange3D rSat (leoPos y)) x := by
  have h0 : ContDiff ℝ ω (fun y : Fin 8 → ℝ ↦ y 0) := contDiff_coord (0 : Fin 8)
  have h1 : ContDiff ℝ ω (fun y : Fin 8 → ℝ ↦ y 1) := contDiff_coord (1 : Fin 8)
  have h2 : ContDiff ℝ ω (fun y : Fin 8 → ℝ ↦ y 2) := contDiff_coord (2 : Fin 8)
  have hpoly : ContDiff ℝ ω (fun y : Fin 8 → ℝ ↦
      (y 0 - rSat 0) ^ 2 + (y 1 - rSat 1) ^ 2 + (y 2 - rSat 2) ^ 2) :=
    (((h0.sub contDiff_const).pow 2).add ((h1.sub contDiff_const).pow 2)).add
      ((h2.sub contDiff_const).pow 2)
  exact hpoly.contDiffAt.sqrt (sq_sum_pos_of_ne hne).ne'

/-- The GPS pseudorange observation function `gnssPseudorange` is real-analytic (`ContDiffAt ℝ ω`)
at every state `x : Fin 8 → ℝ` where the LEO satellite does not coincide with `rSat`. -/
theorem contDiffAt_gnssPseudorange {rSat : Fin 3 → ℝ} {c dtSat dtIono : ℝ}
    {x : Fin 8 → ℝ} (hne : leoPos x ≠ rSat) :
    ContDiffAt ℝ ω (gnssPseudorange rSat c dtSat dtIono) x := by
  have hclk : ContDiff ℝ ω (fun y : Fin 8 → ℝ ↦ c * (y 6 - dtSat)) :=
    contDiff_const.mul ((contDiff_coord (6 : Fin 8)).sub contDiff_const)
  exact ((contDiffAt_geometricRange3D_leoPos hne).add hclk.contDiffAt).add contDiffAt_const

/-- The Galileo pseudorange observation function `gnssPseudorangeGal` is real-analytic
(`ContDiffAt ℝ ω`) at every state `x : Fin 8 → ℝ` where `leoPos x ≠ rSat`. -/
theorem contDiffAt_gnssPseudorangeGal {rSat : Fin 3 → ℝ} {c dtSat dtIono : ℝ}
    {x : Fin 8 → ℝ} (hne : leoPos x ≠ rSat) :
    ContDiffAt ℝ ω (gnssPseudorangeGal rSat c dtSat dtIono) x := by
  have hclk : ContDiff ℝ ω (fun y : Fin 8 → ℝ ↦ c * (y 7 - dtSat)) :=
    contDiff_const.mul ((contDiff_coord (7 : Fin 8)).sub contDiff_const)
  exact ((contDiffAt_geometricRange3D_leoPos hne).add hclk.contDiffAt).add contDiffAt_const

end SatelliteNavigation

/-! ### 3. Compiling Source Discrepancy Counterexamples -/

section SourceErrata

/-- Right-hand side of the Kalman gain perturbation formula as printed in `Proposed_Strategy.tex`
eq. (36). -/
@[expose] def erratum_eq_K_KSP_rhs {n m : ℕ}
    (P_tilde P_e : Matrix (Fin n) (Fin m) ℝ)
    (S_tilde S_e : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  P_tilde * S_tilde⁻¹ + P_e * S_tilde⁻¹ -
    (P_tilde + P_e) * (S_tilde⁻¹ * S_e * (S_e + S_e * S_tilde⁻¹ * S_e) * S_e * S_tilde⁻¹)

/-- Definitional unfolding of `erratum_eq_K_KSP_rhs`. -/
lemma erratum_eq_K_KSP_rhs_def {n m : ℕ}
    (P_tilde P_e : Matrix (Fin n) (Fin m) ℝ)
    (S_tilde S_e : Matrix (Fin m) (Fin m) ℝ) :
    erratum_eq_K_KSP_rhs P_tilde P_e S_tilde S_e =
      P_tilde * S_tilde⁻¹ + P_e * S_tilde⁻¹ -
        (P_tilde + P_e) * (S_tilde⁻¹ * S_e * (S_e + S_e * S_tilde⁻¹ * S_e) * S_e * S_tilde⁻¹) := rfl

/-- Counterexample to eq. (36) in `Proposed_Strategy.tex`: for $n = m = 1$,
$\widetilde{P} = 1$, $P_e = 0$, $\widetilde{S} = 1$, and $S_e = 1$, the true Kalman gain
$\bm{K} = (\widetilde{\bm{P}} + \bm{P}_e)(\widetilde{\bm{S}} + \bm{S}_e)^{-1}$ equals `1 / 2`
whereas the printed expression `erratum_eq_K_KSP_rhs` evaluates to `-1`. -/
theorem erratum_eq_K_KSP_counterexample :
    (utKalmanGain ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 0)
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1)) 0 0 = 1 / 2 ∧
    (erratum_eq_K_KSP_rhs (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1) 0 0 = -1 ∧
    utKalmanGain ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 0)
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1) ≠
      erratum_eq_K_KSP_rhs (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 := by
  have htrue :
      (utKalmanGain ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 0)
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1)) 0 0 = 1 / 2 := by
    have hinv :
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1)⁻¹ =
          ((2 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [utKalmanGain_def, add_zero, Matrix.one_mul, hinv]
    simp
  have herr :
      (erratum_eq_K_KSP_rhs (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1) 0 0 = -1 := by
    simp [erratum_eq_K_KSP_rhs_def]
  refine ⟨htrue, herr, fun hmat ↦ ?_⟩
  have hentry := congr_fun (congr_fun hmat 0) 0
  rw [htrue, herr] at hentry
  norm_num at hentry

/-- Printed formula for the worst-case percentage computation time reduction $C_{ESP}$ in
`complexity.tex` eq. (68), retaining the typographical parameter `k` in the
numerator while `j` appears in the denominator. -/
@[expose] def erratum_eq_C_ESP_rhs (x : ℝ) (h j k : ℕ) : ℝ :=
  ((26 * (h : ℝ) - 2 * (k : ℝ) - 18) * x ^ 2 +
    (8 * (h : ℝ) * (k : ℝ) + 10 * (h : ℝ) - 3 * (k : ℝ) - 4) * x -
    6 * x ^ 4 - 11 * x ^ 3) / maxTimeUKF x h j * 100

/-- Definitional unfolding of `erratum_eq_C_ESP_rhs`. -/
lemma erratum_eq_C_ESP_rhs_def (x : ℝ) (h j k : ℕ) :
    erratum_eq_C_ESP_rhs x h j k =
      ((26 * (h : ℝ) - 2 * (k : ℝ) - 18) * x ^ 2 +
        (8 * (h : ℝ) * (k : ℝ) + 10 * (h : ℝ) - 3 * (k : ℝ) - 4) * x -
        6 * x ^ 4 - 11 * x ^ 3) / maxTimeUKF x h j * 100 := rfl

/-- Counterexample to eq. (68) in `complexity.tex`: for `n = 1`, `h = 1`, `j = 2`,
and `k = 1`, the printed formula `erratum_eq_C_ESP_rhs` evaluates to `0` whereas the true
percentage reduction `efficiencyReduction (maxTimeUKF 1 1 2) (maxTimeESP 1 1 2)` equals
`50 / 13`. -/
theorem erratum_eq_C_ESP_counterexample :
    erratum_eq_C_ESP_rhs 1 1 2 1 = 0 ∧
    efficiencyReduction (maxTimeUKF 1 1 2) (maxTimeESP 1 1 2) = 50 / 13 ∧
    erratum_eq_C_ESP_rhs 1 1 2 1 ≠
      efficiencyReduction (maxTimeUKF 1 1 2) (maxTimeESP 1 1 2) := by
  have herr : erratum_eq_C_ESP_rhs 1 1 2 1 = 0 := by
    simp [erratum_eq_C_ESP_rhs_def, maxTimeUKF_apply]
    norm_num
  have htrue : efficiencyReduction (maxTimeUKF 1 1 2) (maxTimeESP 1 1 2) = 50 / 13 := by
    simp [efficiencyReduction_apply, maxTimeUKF_apply, maxTimeESP_apply]
    norm_num
  refine ⟨herr, htrue, ?_⟩
  rw [herr, htrue]
  norm_num

end SourceErrata

end

end Papers.arxiv_1608_05497
