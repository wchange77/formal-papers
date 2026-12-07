module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Gelsleichter Probst Curtarelli,
   Stephan Paul, and Anderson Wedderhoff Spengler, "Direction-of-Arrival and Noise Covariance
   Matrix joint estimation for beamforming", arXiv:2511.10639 (v1),
   https://arxiv.org/abs/2511.10639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2511_10639.Filtering

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Simulation Geometries, Benchmark DoA Estimators, and Beamforming Metrics

Formalizes Section 5 of Curtarelli, Paul, and Spengler, *"Direction-of-Arrival and Noise
Covariance Matrix joint estimation for beamforming"* (`arXiv:2511.10639v1`), together with exact
bridges to the array geometries (`SignalModel.lean`) and optimal beamformers (`Filtering.lean`),
proved under standard Lean axioms:

1. **Simulation geometries and parameter grids**:
   the `8 × 2` eccentric uniform rectangular array `ura8x2Array` with its planarity and Cartesian
   grid coordinates `ura8x2Array_euclideanPos`, the `8`-source unit-circle correlated-source layout
   `correlatedCirclePos`, and exact parameter-grid cardinalities `1458 = 6 * 3^5` and
   `288 = 6 * 3 * 2^4`.
2. **Broadband MUSIC and wMUSIC phasor averaging**:
   `musicBroadbandAngle` and `wmusicBroadbandAngle`, range bounds `(-π, π]`, positive-scaling
   invariance, and exact constant-angle recovery.
3. **Angular error metric**:
   `angularError` and `planarAngularError`, symmetry, range `[0, π]`, zero-error characterization
   via `unitDirection`, and horizontal-plane reduction `|θ₁ - θ₂|`.
4. **Signal enhancement and theoretical noise-field metrics**:
   `gSNR`, `gSIR`, `isrf`, `dsrf`, guarded reduction-factor identities, `directivityFactor`,
   `whiteNoiseGain`, distortionless `dsrf = 1`, global `gSNR` maximality of `mvdrBeamformer` over
   all distortionless filters, exact LCMV interferer nulling, the Cauchy–Schwarz upper bound
   `whiteNoiseGain ≤ M` with delay-and-sum equality, and a non-vacuity verification on the `4 × 4`
   uniform rectangular array setup.

## Main declarations

- `Papers.arxiv_2511_10639.ura8x2Array`,
  `Papers.arxiv_2511_10639.isPlanar_ura8x2Array`,
  `Papers.arxiv_2511_10639.ura8x2Array_euclideanPos`,
  `Papers.arxiv_2511_10639.correlatedCirclePos`,
  `Papers.arxiv_2511_10639.norm_correlatedCirclePos`,
  `Papers.arxiv_2511_10639.simFullGridCard`,
  `Papers.arxiv_2511_10639.simSubGridCard`.
- `Papers.arxiv_2511_10639.musicBroadbandAngle`,
  `Papers.arxiv_2511_10639.wmusicBroadbandAngle`,
  `Papers.arxiv_2511_10639.musicBroadbandAngle_const`,
  `Papers.arxiv_2511_10639.wmusicBroadbandAngle_const`.
- `Papers.arxiv_2511_10639.angularError`,
  `Papers.arxiv_2511_10639.planarAngularError`,
  `Papers.arxiv_2511_10639.angularError_eq_zero_iff`,
  `Papers.arxiv_2511_10639.planarAngularError_eq_abs_sub`.
- `Papers.arxiv_2511_10639.gSNR`, `Papers.arxiv_2511_10639.gSIR`,
  `Papers.arxiv_2511_10639.isrf`, `Papers.arxiv_2511_10639.dsrf`,
  `Papers.arxiv_2511_10639.gSNR_eq_noise_ratio_div_dsrf`,
  `Papers.arxiv_2511_10639.gSIR_eq_interf_ratio_div_dsrf`,
  `Papers.arxiv_2511_10639.directivityFactor`,
  `Papers.arxiv_2511_10639.whiteNoiseGain`,
  `Papers.arxiv_2511_10639.dsrf_eq_one_of_distortionless`,
  `Papers.arxiv_2511_10639.gSNR_le_mvdrBeamformer_of_distortionless`,
  `Papers.arxiv_2511_10639.mvdr_gSNR_ge_lcmv_gSNR`,
  `Papers.arxiv_2511_10639.whiteNoiseGain_le_of_distortionless`,
  `Papers.arxiv_2511_10639.whiteNoiseGain_delayAndSum_eq`,
  `Papers.arxiv_2511_10639.ura4x4_simulation_instance_valid`.

## Source correspondence

- `parts/5.Simulations.tex` (`arXiv:2511.10639v1`): `4 × 4` uniform rectangular array, `8`-source
  correlated circle, and `1458 = 6 * 3^5` parameter sweep (lines 8–19;
  `input/figures/fig_room_layout.tex` lines 2–59;
  `input/tables/table_parameters_simulations.tex` lines 1–16), broadband MUSIC and wMUSIC phasor
  averaging (lines 28–35), angular error metric (lines 45–47), `8 × 2` eccentric array and `288`
  sub-grid sweep (line 76), signal enhancement metrics `gSNR`, `gSIR`, `ISRF`, `DSRF` (lines
  88–99), broadband `DF` and `WNG` (lines 104–107), and reduction-factor relations (line 138).
-/

public section

open Complex Matrix
open scoped BigOperators ComplexOrder

namespace Papers.arxiv_2511_10639

/-! ### 1. Simulation geometries (`8 × 2` URA, correlated circle, parameter grids) -/

/-- `8 × 2` eccentric uniform rectangular array (`16` sensors) with grid spacing `δ`, indexed
relative to sensor `0` at `(0, 0)`. -/
noncomputable def ura8x2Array (δ : ℝ) : SensorArray 16 where
  sensors m :=
    let ix : ℝ := (m.1 / 2 : ℕ)
    let iy : ℝ := (m.1 % 2 : ℕ)
    let x : ℝ := ix * δ
    let y : ℝ := iy * δ
    ⟨Real.sqrt (x ^ 2 + y ^ 2), Complex.arg (x + y * Complex.I), 0⟩

@[simp]
theorem ura8x2Array_sensors (δ : ℝ) (m : Fin 16) :
    (ura8x2Array δ).sensors m =
      ⟨Real.sqrt ((((m.1 / 2 : ℕ) : ℝ) * δ) ^ 2 + (((m.1 % 2 : ℕ) : ℝ) * δ) ^ 2),
        Complex.arg ((((m.1 / 2 : ℕ) : ℝ) * δ : ℝ) +
          (((m.1 % 2 : ℕ) : ℝ) * δ : ℝ) * Complex.I),
        0⟩ := by
  rfl

/-- The `8 × 2` eccentric uniform rectangular array lies in the horizontal plane (`λ_m = 0`). -/
theorem isPlanar_ura8x2Array (δ : ℝ) : (ura8x2Array δ).IsPlanar := by
  rw [SensorArray.isPlanar_iff]
  intro _
  rfl

/-- Cartesian grid coordinates `((m / 2) δ, (m % 2) δ, 0)` of sensor `m` in `ura8x2Array δ`. -/
theorem ura8x2Array_euclideanPos (δ : ℝ) (m : Fin 16) :
    (ura8x2Array δ).euclideanPos m =
      WithLp.toLp 2 ![(((m.1 / 2 : ℕ) : ℝ) * δ), (((m.1 % 2 : ℕ) : ℝ) * δ), 0] := by
  set x : ℝ := ((m.1 / 2 : ℕ) : ℝ) * δ
  set y : ℝ := ((m.1 % 2 : ℕ) : ℝ) * δ
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hz_norm : Real.sqrt (x ^ 2 + y ^ 2) = ‖z‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hz_re, hz_im]
  rw [SensorArray.euclideanPos_def, ura8x2Array_sensors, SphericalCoord.toEuclideanPos_def]
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  change WithLp.toLp 2 ![Real.sqrt (x ^ 2 + y ^ 2) * Real.cos z.arg,
      Real.sqrt (x ^ 2 + y ^ 2) * Real.sin z.arg, 0] =
    WithLp.toLp 2 ![x, y, 0]
  rw [hz_norm, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, hz_re, hz_im]

/-- Positions of `8` correlated sources placed at unit distance from the array origin at azimuths
`π / 8 + (π / 4) * j` in the horizontal plane. -/
noncomputable def correlatedCirclePos (j : Fin 8) : EuclideanSpace ℝ (Fin 3) :=
  (⟨1, Real.pi / 8 + Real.pi / 4 * (j : ℝ), 0⟩ : SphericalCoord).toEuclideanPos

theorem correlatedCirclePos_def (j : Fin 8) :
    correlatedCirclePos j =
      (⟨1, Real.pi / 8 + Real.pi / 4 * (j : ℝ), 0⟩ : SphericalCoord).toEuclideanPos := by
  rfl

/-- All `8` correlated circle positions lie in the horizontal `z = 0` plane. -/
@[simp]
theorem correlatedCirclePos_two (j : Fin 8) : correlatedCirclePos j 2 = 0 := by
  simp [correlatedCirclePos_def]

/-- All `8` correlated circle positions have unit Euclidean distance from the origin. -/
theorem norm_correlatedCirclePos (j : Fin 8) : ‖correlatedCirclePos j‖ = 1 := by
  have hsq : ‖correlatedCirclePos j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, correlatedCirclePos_def,
      SphericalCoord.toEuclideanPos_zero, SphericalCoord.toEuclideanPos_one,
      SphericalCoord.toEuclideanPos_two, one_mul, Real.cos_zero, mul_one, Real.sin_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (correlatedCirclePos j)]

/-- Cardinality `1458 = 6 * 3^5` of the six-factor full simulation parameter grid. -/
theorem simFullGridCard :
    Fintype.card (Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 6) = 1458 := by
  simp

/-- Cardinality `288 = 6 * 3 * 2^4` of the reduced six-factor simulation parameter grid. -/
theorem simSubGridCard :
    Fintype.card (Fin 3 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 6) = 288 := by
  simp

/-! ### 2. Broadband MUSIC and wMUSIC phasor averaging -/

/-- Unweighted broadband MUSIC angle estimate `arg (∑_k exp (i θ[k]))`. -/
noncomputable def musicBroadbandAngle {K : ℕ} (θ : Fin K → ℝ) : ℝ :=
  Complex.arg (∑ k : Fin K, Complex.exp ((θ k : ℂ) * Complex.I))

theorem musicBroadbandAngle_def {K : ℕ} (θ : Fin K → ℝ) :
    musicBroadbandAngle θ = Complex.arg (∑ k : Fin K, Complex.exp ((θ k : ℂ) * Complex.I)) := by
  rfl

/-- Spectrum-weighted broadband MUSIC angle estimate `arg (∑_k p[k] exp (i θ[k]))`. -/
noncomputable def wmusicBroadbandAngle {K : ℕ} (p θ : Fin K → ℝ) : ℝ :=
  Complex.arg (∑ k : Fin K, (p k : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I))

theorem wmusicBroadbandAngle_def {K : ℕ} (p θ : Fin K → ℝ) :
    wmusicBroadbandAngle p θ =
      Complex.arg (∑ k : Fin K, (p k : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I)) := by
  rfl

/-- Unweighted `musicBroadbandAngle` coincides with `wmusicBroadbandAngle` at unit weights. -/
theorem musicBroadbandAngle_eq_wmusicBroadbandAngle_one {K : ℕ} (θ : Fin K → ℝ) :
    musicBroadbandAngle θ = wmusicBroadbandAngle (fun _ ↦ 1) θ := by
  simp [musicBroadbandAngle_def, wmusicBroadbandAngle_def]

/-- `musicBroadbandAngle` lies in `(-π, π]`. -/
theorem musicBroadbandAngle_mem_Ioc {K : ℕ} (θ : Fin K → ℝ) :
    musicBroadbandAngle θ ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [musicBroadbandAngle_def]
  exact Complex.arg_mem_Ioc _

/-- `wmusicBroadbandAngle` lies in `(-π, π]`. -/
theorem wmusicBroadbandAngle_mem_Ioc {K : ℕ} (p θ : Fin K → ℝ) :
    wmusicBroadbandAngle p θ ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [wmusicBroadbandAngle_def]
  exact Complex.arg_mem_Ioc _

/-- Scaling all weights by a positive scalar `0 < c` preserves `wmusicBroadbandAngle`. -/
theorem wmusicBroadbandAngle_smul_pos {K : ℕ} {c : ℝ} (hc : 0 < c) (p θ : Fin K → ℝ) :
    wmusicBroadbandAngle (fun k ↦ c * p k) θ = wmusicBroadbandAngle p θ := by
  rw [wmusicBroadbandAngle_def, wmusicBroadbandAngle_def]
  have hsum : (∑ k : Fin K, ((c * p k : ℝ) : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I)) =
      (c : ℂ) * ∑ k : Fin K, (p k : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_mul, mul_assoc]
  rw [hsum, Complex.arg_real_mul _ hc]

/-- Weighted phasor averaging recovers any constant angle `θ₀ ∈ (-π, π]` whenever the total
weight is strictly positive. -/
theorem wmusicBroadbandAngle_const {K : ℕ} {p θ : Fin K → ℝ} {θ₀ : ℝ}
    (hconst : ∀ k, θ k = θ₀) (hp : 0 < ∑ k : Fin K, p k)
    (hlo : -Real.pi < θ₀) (hhi : θ₀ ≤ Real.pi) :
    wmusicBroadbandAngle p θ = θ₀ := by
  rw [wmusicBroadbandAngle_def]
  have hsum : (∑ k : Fin K, (p k : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I)) =
      ((∑ k : Fin K, p k : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    simp_rw [hconst, ← Finset.sum_mul, Complex.ofReal_sum]
  rw [hsum, Complex.arg_real_mul _ hp, Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hlo, by linarith⟩

/-- Unweighted phasor averaging recovers any constant angle `θ₀ ∈ (-π, π]` when `0 < K`. -/
theorem musicBroadbandAngle_const {K : ℕ} (hK : 0 < K) {θ : Fin K → ℝ} {θ₀ : ℝ}
    (hconst : ∀ k, θ k = θ₀) (hlo : -Real.pi < θ₀) (hhi : θ₀ ≤ Real.pi) :
    musicBroadbandAngle θ = θ₀ := by
  rw [musicBroadbandAngle_eq_wmusicBroadbandAngle_one]
  refine wmusicBroadbandAngle_const hconst ?_ hlo hhi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact Nat.cast_pos.mpr hK

/-! ### 3. Angular error metric -/

/-- Great-circle angular error `arccos ⟪unitDirection θ₁ φ₁, unitDirection θ₂ φ₂⟫` between two 3D
unit arrival directions. -/
noncomputable def angularError (θ₁ φ₁ θ₂ φ₂ : ℝ) : ℝ :=
  Real.arccos (@inner ℝ _ _ (unitDirection θ₁ φ₁) (unitDirection θ₂ φ₂))

theorem angularError_def (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    angularError θ₁ φ₁ θ₂ φ₂ =
      Real.arccos (@inner ℝ _ _ (unitDirection θ₁ φ₁) (unitDirection θ₂ φ₂)) := by
  rfl

/-- Horizontal-plane angular error at zero elevation `φ₁ = φ₂ = 0`. -/
noncomputable def planarAngularError (θ₁ θ₂ : ℝ) : ℝ :=
  angularError θ₁ 0 θ₂ 0

theorem planarAngularError_def (θ₁ θ₂ : ℝ) :
    planarAngularError θ₁ θ₂ = angularError θ₁ 0 θ₂ 0 := by
  rfl

/-- Exact trigonometric formula for the inner product of two 3D unit arrival directions. -/
theorem inner_unitDirection_eq (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    @inner ℝ _ _ (unitDirection θ₁ φ₁) (unitDirection θ₂ φ₂) =
      Real.cos (θ₁ - θ₂) * Real.cos φ₁ * Real.cos φ₂ + Real.sin φ₁ * Real.sin φ₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  simp only [unitDirection_zero, unitDirection_one, unitDirection_two]
  rw [Real.cos_sub]
  ring

/-- The inner product of two `unitDirection` vectors always lies in `[-1, 1]`. -/
theorem abs_inner_unitDirection_le_one (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    |@inner ℝ _ _ (unitDirection θ₁ φ₁) (unitDirection θ₂ φ₂)| ≤ 1 := by
  simpa using abs_real_inner_le_norm (unitDirection θ₁ φ₁) (unitDirection θ₂ φ₂)

/-- `angularError` takes values in `[0, π]`. -/
theorem angularError_mem_Icc (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    angularError θ₁ φ₁ θ₂ φ₂ ∈ Set.Icc 0 Real.pi := by
  rw [angularError_def]
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- `angularError` is symmetric in the two directions. -/
theorem angularError_comm (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    angularError θ₁ φ₁ θ₂ φ₂ = angularError θ₂ φ₂ θ₁ φ₁ := by
  rw [angularError_def, angularError_def, real_inner_comm]

/-- Identical directions have zero angular error. -/
@[simp]
theorem angularError_self (θ φ : ℝ) : angularError θ φ θ φ = 0 := by
  rw [angularError_def, real_inner_self_eq_norm_sq, norm_unitDirection_sq, Real.arccos_one]

/-- Zero `angularError` characterizes exact equality of the 3D unit arrival directions. -/
theorem angularError_eq_zero_iff (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    angularError θ₁ φ₁ θ₂ φ₂ = 0 ↔ unitDirection θ₁ φ₁ = unitDirection θ₂ φ₂ := by
  have hle : @inner ℝ _ _ (unitDirection θ₁ φ₁) (unitDirection θ₂ φ₂) ≤ 1 :=
    (abs_le.mp (abs_inner_unitDirection_le_one θ₁ φ₁ θ₂ φ₂)).2
  rw [angularError_def, Real.arccos_eq_zero]
  constructor
  · intro hge
    have heq : @inner ℝ _ _ (unitDirection θ₁ φ₁) (unitDirection θ₂ φ₂) = 1 :=
      le_antisymm hle hge
    have hdiff0 : ‖unitDirection θ₁ φ₁ - unitDirection θ₂ φ₂‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_unitDirection_sq, norm_unitDirection_sq, heq]
      ring
    have hnorm0 : ‖unitDirection θ₁ φ₁ - unitDirection θ₂ φ₂‖ = 0 := by
      nlinarith [norm_nonneg (unitDirection θ₁ φ₁ - unitDirection θ₂ φ₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · intro heq
    rw [heq, real_inner_self_eq_norm_sq, norm_unitDirection_sq]

/-- Closed-form reduction of `planarAngularError` to `arccos (cos (θ₁ - θ₂))`. -/
theorem planarAngularError_eq_arccos_cos (θ₁ θ₂ : ℝ) :
    planarAngularError θ₁ θ₂ = Real.arccos (Real.cos (θ₁ - θ₂)) := by
  rw [planarAngularError_def, angularError_def, inner_unitDirection_eq]
  simp

/-- When `|θ₁ - θ₂| ≤ π`, `planarAngularError` equals `|θ₁ - θ₂|`. -/
theorem planarAngularError_eq_abs_sub {θ₁ θ₂ : ℝ} (hle : |θ₁ - θ₂| ≤ Real.pi) :
    planarAngularError θ₁ θ₂ = |θ₁ - θ₂| := by
  rw [planarAngularError_eq_arccos_cos, ← Real.cos_abs (θ₁ - θ₂)]
  exact Real.arccos_cos (abs_nonneg _) hle

/-! ### 4. Signal enhancement metrics, directivity factor, and WNG -/

/-- Global signal-to-noise ratio gain `(σx_f / ση_f) * (ση₁ / σx₁)`. -/
noncomputable def gSNR (σx_f ση_f ση₁ σx₁ : ℝ) : ℝ :=
  (σx_f / ση_f) * (ση₁ / σx₁)

theorem gSNR_def (σx_f ση_f ση₁ σx₁ : ℝ) :
    gSNR σx_f ση_f ση₁ σx₁ = (σx_f / ση_f) * (ση₁ / σx₁) := by
  rfl

/-- Global signal-to-interference ratio gain `(σx_f / σn_f) * (σn₁ / σx₁)`. -/
noncomputable def gSIR (σx_f σn_f σn₁ σx₁ : ℝ) : ℝ :=
  (σx_f / σn_f) * (σn₁ / σx₁)

theorem gSIR_def (σx_f σn_f σn₁ σx₁ : ℝ) :
    gSIR σx_f σn_f σn₁ σx₁ = (σx_f / σn_f) * (σn₁ / σx₁) := by
  rfl

/-- Interfering signal direct-path reduction factor `σp₁ / σp_f`. -/
noncomputable def isrf (σp₁ σp_f : ℝ) : ℝ :=
  σp₁ / σp_f

theorem isrf_def (σp₁ σp_f : ℝ) : isrf σp₁ σp_f = σp₁ / σp_f := by
  rfl

/-- Desired signal direct-path reduction factor `σx₁ / σx_f`. -/
noncomputable def dsrf (σx₁ σx_f : ℝ) : ℝ :=
  σx₁ / σx_f

theorem dsrf_def (σx₁ σx_f : ℝ) : dsrf σx₁ σx_f = σx₁ / σx_f := by
  rfl

/-- Reduction-factor decomposition of global SNR gain: for nonzero variances `σx_f`, `ση_f`, and
`σx₁`, `gSNR σx_f ση_f ση₁ σx₁ = (ση₁ / ση_f) / dsrf σx₁ σx_f`. -/
theorem gSNR_eq_noise_ratio_div_dsrf {σx_f ση_f ση₁ σx₁ : ℝ}
    (hx_f : σx_f ≠ 0) (hη_f : ση_f ≠ 0) (hx₁ : σx₁ ≠ 0) :
    gSNR σx_f ση_f ση₁ σx₁ = (ση₁ / ση_f) / dsrf σx₁ σx_f := by
  rw [gSNR_def, dsrf_def, eq_div_iff (div_ne_zero hx₁ hx_f)]
  refine mul_right_cancel₀ hη_f ?_
  calc (σx_f / ση_f) * (ση₁ / σx₁) * (σx₁ / σx_f) * ση_f
      = (σx_f / ση_f * ση_f) * (ση₁ / σx₁ * σx₁) / σx_f := by ring
    _ = (σx_f * ση₁) / σx_f := by rw [div_mul_cancel₀ _ hη_f, div_mul_cancel₀ _ hx₁]
    _ = ση₁ := mul_div_cancel_left₀ ση₁ hx_f
    _ = (ση₁ / ση_f) * ση_f := (div_mul_cancel₀ ση₁ hη_f).symm

/-- Reduction-factor decomposition of global SIR gain: for nonzero variances `σx_f`, `σn_f`, and
`σx₁`, `gSIR σx_f σn_f σn₁ σx₁ = (σn₁ / σn_f) / dsrf σx₁ σx_f`. -/
theorem gSIR_eq_interf_ratio_div_dsrf {σx_f σn_f σn₁ σx₁ : ℝ}
    (hx_f : σx_f ≠ 0) (hn_f : σn_f ≠ 0) (hx₁ : σx₁ ≠ 0) :
    gSIR σx_f σn_f σn₁ σx₁ = (σn₁ / σn_f) / dsrf σx₁ σx_f := by
  rw [gSIR_def, dsrf_def, eq_div_iff (div_ne_zero hx₁ hx_f)]
  refine mul_right_cancel₀ hn_f ?_
  calc (σx_f / σn_f) * (σn₁ / σx₁) * (σx₁ / σx_f) * σn_f
      = (σx_f / σn_f * σn_f) * (σn₁ / σx₁ * σx₁) / σx_f := by ring
    _ = (σx_f * σn₁) / σx_f := by rw [div_mul_cancel₀ _ hn_f, div_mul_cancel₀ _ hx₁]
    _ = σn₁ := mul_div_cancel_left₀ σn₁ hx_f
    _ = (σn₁ / σn_f) * σn_f := (div_mul_cancel₀ σn₁ hn_f).symm

/-- Broadband directivity factor `K / ∑_{k : Fin K} h[k]ᴴ R̄_γ[k] h[k]` over `K` frequency bins. -/
noncomputable def directivityFactor {M K : ℕ}
    (barRγ : Fin K → Matrix (Fin M) (Fin M) ℂ) (h : Fin K → Fin M → ℂ) : ℝ :=
  (K : ℝ) / ∑ k : Fin K, beamPowerReal (barRγ k) (h k)

theorem directivityFactor_def {M K : ℕ}
    (barRγ : Fin K → Matrix (Fin M) (Fin M) ℂ) (h : Fin K → Fin M → ℂ) :
    directivityFactor barRγ h = (K : ℝ) / ∑ k : Fin K, beamPowerReal (barRγ k) (h k) := by
  rfl

/-- Broadband white-noise gain `K / ∑_{k : Fin K} h[k]ᴴ h[k]` over `K` frequency bins. -/
noncomputable def whiteNoiseGain {M K : ℕ} (h : Fin K → Fin M → ℂ) : ℝ :=
  (K : ℝ) / ∑ k : Fin K, beamPowerReal (1 : Matrix (Fin M) (Fin M) ℂ) (h k)

theorem whiteNoiseGain_def {M K : ℕ} (h : Fin K → Fin M → ℂ) :
    whiteNoiseGain h =
      (K : ℝ) / ∑ k : Fin K, beamPowerReal (1 : Matrix (Fin M) (Fin M) ℂ) (h k) := by
  rfl

/-- Squared Euclidean norm expression `beamPowerReal 1 u = ∑ m, ‖u m‖ ^ 2`. -/
theorem beamPowerReal_one_eq_sum_normSq {M : ℕ} (u : Fin M → ℂ) :
    beamPowerReal (1 : Matrix (Fin M) (Fin M) ℂ) u = ∑ m : Fin M, ‖u m‖ ^ 2 := by
  rw [beamPowerReal_def, beamPower_def, Matrix.one_mulVec, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- Direct-path desired signal output power of any distortionless filter `star h ⬝ᵥ d = 1` equals
`σx`. -/
theorem beamPowerReal_smul_outerSelf_of_distortionless {M : ℕ} {d h : Fin M → ℂ}
    (σx : ℝ) (hh : star h ⬝ᵥ d = 1) :
    beamPowerReal ((σx : ℂ) • outerSelf d) h = σx := by
  have hd_star : star d ⬝ᵥ h = 1 := by
    have hs := congrArg star hh
    simpa [dotProduct, mul_comm] using hs
  have hmul : outerSelf d *ᵥ h = d := by
    ext m
    simp only [mulVec, dotProduct, outerSelf_apply, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ i, star (d i) * h i = star d ⬝ᵥ h from rfl, hd_star, mul_one]
  rw [beamPowerReal_def, beamPower_def, smul_mulVec, dotProduct_smul, hmul, hh, smul_eq_mul,
    mul_one, Complex.ofReal_re]

/-- Any distortionless filter `hᴴ d = 1` achieves exact direct-path desired signal power `σx`
and hence unit desired-signal reduction factor `dsrf = 1` whenever `σx ≠ 0`. -/
theorem dsrf_eq_one_of_distortionless {M : ℕ} {d h : Fin M → ℂ} {σx : ℝ}
    (hσx : σx ≠ 0) (hh : star h ⬝ᵥ d = 1) :
    dsrf σx (beamPowerReal ((σx : ℂ) • outerSelf d) h) = 1 := by
  rw [dsrf_def, beamPowerReal_smul_outerSelf_of_distortionless σx hh, div_self hσx]

/-- The LCMV beamformer achieves exact zero residual direct-path interferer power
`beamPowerReal ((σp : ℂ) • outerSelf b) (lcmvBeamformer R_eta d b) = 0`. -/
theorem beamPowerReal_outerSelf_lcmvBeamformer_eq_zero {M : ℕ}
    {R_eta : Matrix (Fin M) (Fin M) ℂ} {d b : Fin M → ℂ}
    (hR : R_eta.PosDef) (hC : Function.Injective (constraintPair d b).mulVec) (σp : ℝ) :
    beamPowerReal ((σp : ℂ) • outerSelf b) (lcmvBeamformer R_eta d b) = 0 := by
  have hnull := lcmvBeamformer_null hR hC
  have hnull_star : star b ⬝ᵥ lcmvBeamformer R_eta d b = 0 := by
    have hs := congrArg star hnull
    simpa [dotProduct, mul_comm] using hs
  have hmul : outerSelf b *ᵥ lcmvBeamformer R_eta d b = 0 := by
    ext m
    simp only [mulVec, dotProduct, outerSelf_apply, mul_assoc, ← Finset.mul_sum, Pi.zero_apply]
    rw [show ∑ i, star (b i) * lcmvBeamformer R_eta d b i =
      star b ⬝ᵥ lcmvBeamformer R_eta d b from rfl, hnull_star, mul_zero]
  rw [beamPowerReal_def, beamPower_def, smul_mulVec, hmul, smul_zero, dotProduct_zero,
    Complex.zero_re]

/-- Under `0 < M`, any distortionless filter `hᴴ d = 1` with unit-modulus steering entries
satisfies the Cauchy–Schwarz lower bound `1 / M ≤ hᴴ h`. -/
theorem inv_le_beamPowerReal_one_of_distortionless {M : ℕ} (hM : 0 < M)
    {d h : Fin M → ℂ} (hd : ∀ m, ‖d m‖ = 1) (hh : star h ⬝ᵥ d = 1) :
    (M : ℝ)⁻¹ ≤ beamPowerReal (1 : Matrix (Fin M) (Fin M) ℂ) h := by
  have hnorm1 : (1 : ℝ) ≤ ∑ m : Fin M, ‖h m‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖star h ⬝ᵥ d‖ := by rw [hh]
      _ ≤ ∑ m : Fin M, ‖star (h m) * d m‖ := norm_sum_le Finset.univ _
      _ = ∑ m : Fin M, ‖h m‖ := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [norm_mul, norm_star, hd m, mul_one]
  have hcs : (∑ m : Fin M, ‖h m‖) ^ 2 ≤ (M : ℝ) * ∑ m : Fin M, ‖h m‖ ^ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
        (fun _ ↦ (1 : ℝ)) (fun m ↦ ‖h m‖)
  have hsq1 : (1 : ℝ) ≤ (∑ m : Fin M, ‖h m‖) ^ 2 := by nlinarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [beamPowerReal_one_eq_sum_normSq, inv_le_iff_one_le_mul₀ hMpos]
  linarith [hsq1, hcs]

/-- Cauchy–Schwarz upper bound on broadband white-noise gain: any filter satisfying
`h[k]ᴴ d[k] = 1` for unit-modulus steering vectors (`‖d[k]_m‖ = 1`) satisfies
`0 < whiteNoiseGain h ≤ M`. -/
theorem whiteNoiseGain_le_of_distortionless {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    {d h : Fin K → Fin M → ℂ} (hd : ∀ k m, ‖d k m‖ = 1)
    (hh : ∀ k, star (h k) ⬝ᵥ d k = 1) :
    0 < whiteNoiseGain h ∧ whiteNoiseGain h ≤ (M : ℝ) := by
  have hterm : ∀ k : Fin K,
      (M : ℝ)⁻¹ ≤ beamPowerReal (1 : Matrix (Fin M) (Fin M) ℂ) (h k) :=
    fun k ↦ inv_le_beamPowerReal_one_of_distortionless hM (hd k) (hh k)
  have hsum_ge : (K : ℝ) * (M : ℝ)⁻¹ ≤
      ∑ k : Fin K, beamPowerReal (1 : Matrix (Fin M) (Fin M) ℂ) (h k) := by
    calc (K : ℝ) * (M : ℝ)⁻¹
        = ∑ _ : Fin K, (M : ℝ)⁻¹ := by simp
      _ ≤ ∑ k : Fin K, beamPowerReal (1 : Matrix (Fin M) (Fin M) ℂ) (h k) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hdenom_pos : 0 < ∑ k : Fin K, beamPowerReal (1 : Matrix (Fin M) (Fin M) ℂ) (h k) :=
    lt_of_lt_of_le (mul_pos hKpos (inv_pos.mpr hMpos)) hsum_ge
  rw [whiteNoiseGain_def]
  refine ⟨div_pos hKpos hdenom_pos, ?_⟩
  rw [div_le_iff₀ hdenom_pos]
  calc (K : ℝ) = (M : ℝ) * ((K : ℝ) * (M : ℝ)⁻¹) := by field_simp [hMpos.ne']
    _ ≤ (M : ℝ) * ∑ k : Fin K, beamPowerReal (1 : Matrix (Fin M) (Fin M) ℂ) (h k) :=
        mul_le_mul_of_nonneg_left hsum_ge hMpos.le

/-- Delay-and-sum (`h[k] = (1 / M) d[k]`) attains the maximum white-noise gain
`whiteNoiseGain = M` for unit-modulus steering vectors. -/
theorem whiteNoiseGain_delayAndSum_eq {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    {d : Fin K → Fin M → ℂ} (hd : ∀ k m, ‖d k m‖ = 1) :
    whiteNoiseGain (fun k ↦ (((M : ℝ)⁻¹ : ℝ) : ℂ) • d k) = (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hterm : ∀ k : Fin K,
      beamPowerReal (1 : Matrix (Fin M) (Fin M) ℂ)
        ((((M : ℝ)⁻¹ : ℝ) : ℂ) • d k) = (M : ℝ)⁻¹ := fun k ↦ by
    rw [beamPowerReal_one_eq_sum_normSq]
    have hnorm : ∀ m : Fin M, ‖((((M : ℝ)⁻¹ : ℝ) : ℂ) • d k) m‖ ^ 2 = ((M : ℝ) ^ 2)⁻¹ :=
      fun m ↦ by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (inv_nonneg.mpr hMpos.le), hd k m, mul_one, inv_pow]
    simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hMpos.ne']
  rw [whiteNoiseGain_def]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hMpos.ne', hKpos.ne']

/-- When `0 < K`, `(barRγ k).PosDef`, and `h k ≠ 0`, `directivityFactor` is strictly positive. -/
theorem directivityFactor_pos_of_posDef {M K : ℕ} (hK : 0 < K)
    {barRγ : Fin K → Matrix (Fin M) (Fin M) ℂ} (hγ : ∀ k, (barRγ k).PosDef)
    {h : Fin K → Fin M → ℂ} (hh : ∀ k, h k ≠ 0) :
    0 < directivityFactor barRγ h := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hpos_sum : 0 < ∑ k : Fin K, beamPowerReal (barRγ k) (h k) := by
    let k₀ : Fin K := ⟨0, hK⟩
    exact Finset.sum_pos' (fun k _ ↦ beamPowerReal_nonneg_of_posSemidef (hγ k).posSemidef (h k))
      ⟨k₀, Finset.mem_univ k₀, beamPowerReal_pos_of_posDef (hγ k₀) (hh k₀)⟩
  rw [directivityFactor_def]
  exact div_pos hKpos hpos_sum

/-- Among all distortionless filters `star h ⬝ᵥ d = 1`, `mvdrBeamformer R_eta d` maximizes the
global SNR gain `gSNR`. -/
theorem gSNR_le_mvdrBeamformer_of_distortionless {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    {d h : Fin M → ℂ} (hR : R_eta.PosDef) (hd : d ≠ 0)
    {σx ση₁ σx₁ : ℝ} (hσx : 0 < σx) (hη₁ : 0 < ση₁) (hx₁ : 0 < σx₁)
    (hh : star h ⬝ᵥ d = 1) :
    gSNR (beamPowerReal ((σx : ℂ) • outerSelf d) h) (beamPowerReal R_eta h) ση₁ σx₁ ≤
      gSNR (beamPowerReal ((σx : ℂ) • outerSelf d) (mvdrBeamformer R_eta d))
        (beamPowerReal R_eta (mvdrBeamformer R_eta d)) ση₁ σx₁ := by
  have hmvdr_dist : star (mvdrBeamformer R_eta d) ⬝ᵥ d = 1 :=
    mvdrBeamformer_distortionless hR hd
  have hmvdr_ne : mvdrBeamformer R_eta d ≠ 0 := by
    intro h0
    simp [h0] at hmvdr_dist
  have hpos_mvdr : 0 < beamPowerReal R_eta (mvdrBeamformer R_eta d) :=
    beamPowerReal_pos_of_posDef hR hmvdr_ne
  have hle : beamPowerReal R_eta (mvdrBeamformer R_eta d) ≤ beamPowerReal R_eta h :=
    beamPowerReal_mvdrBeamformer_le hR hd hh
  rw [beamPowerReal_smul_outerSelf_of_distortionless σx hh,
    beamPowerReal_smul_outerSelf_of_distortionless σx hmvdr_dist, gSNR_def, gSNR_def]
  have hdiv : σx / beamPowerReal R_eta h ≤
      σx / beamPowerReal R_eta (mvdrBeamformer R_eta d) :=
    div_le_div_of_nonneg_left hσx.le hpos_mvdr hle
  exact mul_le_mul_of_nonneg_right hdiv (div_nonneg hη₁.le hx₁.le)

/-- For `R_eta.PosDef` and linearly independent steering vectors `(d, b)`, MVDR attains at least
as large a single-bin SNR gain as LCMV. -/
theorem mvdr_gSNR_ge_lcmv_gSNR {M : ℕ} {R_eta : Matrix (Fin M) (Fin M) ℂ}
    {d b : Fin M → ℂ} (hR : R_eta.PosDef) (hC : Function.Injective (constraintPair d b).mulVec)
    {σx ση₁ σx₁ : ℝ} (hσx : 0 < σx) (hη₁ : 0 < ση₁) (hx₁ : 0 < σx₁) :
    gSNR σx (beamPowerReal R_eta (lcmvBeamformer R_eta d b)) ση₁ σx₁ ≤
      gSNR σx (beamPowerReal R_eta (mvdrBeamformer R_eta d)) ση₁ σx₁ := by
  have hd : d ≠ 0 := by
    intro hd0
    have hli := (injective_mulVec_constraintPair_iff d b).mp hC 1 0 (by simp [hd0])
    exact one_ne_zero hli.1
  have hlcmv_dist : star (lcmvBeamformer R_eta d b) ⬝ᵥ d = 1 :=
    lcmvBeamformer_distortionless hR hC
  have hmvdr_dist : star (mvdrBeamformer R_eta d) ⬝ᵥ d = 1 :=
    mvdrBeamformer_distortionless hR hd
  have h := gSNR_le_mvdrBeamformer_of_distortionless hR hd hσx hη₁ hx₁ hlcmv_dist
  rwa [beamPowerReal_smul_outerSelf_of_distortionless σx hlcmv_dist,
    beamPowerReal_smul_outerSelf_of_distortionless σx hmvdr_dist] at h

/-- Intended-domain non-vacuity verification on the `4 × 4` uniform rectangular array (`δ = 2 cm`,
`f₀ = 16 kHz`, `K = 64`, `c = 343 m/s`, `k = 1`, `θ_d = 0`, `θ_b = π / 6`, `ε = 0.0001`):
the desired and interfering steering vectors `d` and `b` are linearly independent, the modeled
noise covariance matrix `R_eta` is strictly positive definite, `lcmvBeamformer` and
`mvdrBeamformer` are both distortionless (`dsrf = 1`), and `lcmvBeamformer` places an exact null
on `b`. -/
theorem ura4x4_simulation_instance_valid :
    let arr := ura4x4Array (1 / 50 : ℝ)
    let d := binSteeringVec arr 1 16000 64 343 0 0
    let b := binSteeringVec arr 1 16000 64 343 (Real.pi / 6) 0
    let R_eta := modeledNCM (outerSelf b) 1 1 1 (1 / 10) (1 / 10000)
    R_eta.PosDef ∧
      Function.Injective (constraintPair d b).mulVec ∧
      dsrf 1 (beamPowerReal ((1 : ℂ) • outerSelf d) (lcmvBeamformer R_eta d b)) = 1 ∧
      dsrf 1 (beamPowerReal ((1 : ℂ) • outerSelf d) (mvdrBeamformer R_eta d)) = 1 ∧
      beamPowerReal ((1 : ℂ) • outerSelf b) (lcmvBeamformer R_eta d b) = 0 := by
  let arr := ura4x4Array (1 / 50 : ℝ)
  let d := binSteeringVec arr 1 16000 64 343 0 0
  let b := binSteeringVec arr 1 16000 64 343 (Real.pi / 6) 0
  let R_eta := modeledNCM (outerSelf b) 1 1 1 (1 / 10) (1 / 10000)
  have hR : R_eta.PosDef :=
    posDef_modeledNCM (posSemidef_outerSelf b) Matrix.PosSemidef.one
      zero_le_one zero_le_one (by norm_num) (by norm_num)
  have hα_pos : 0 < waveNumberBin 1 16000 64 343 := by
    rw [waveNumberBin_def]
    positivity
  have hα_lt : waveNumberBin 1 16000 64 343 * (1 / 50 : ℝ) < Real.pi := by
    rw [waveNumberBin_def]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    norm_num
    nlinarith
  have hd0 : d 0 = 1 := by
    simp [d, binSteeringVec_def, steeringVec_def, arr, ura4x4Array_sensors]
  have hb0 : b 0 = 1 := by
    simp [b, binSteeringVec_def, steeringVec_def, arr, ura4x4Array_sensors]
  have hs1 : (arr.sensors 1).radius = 1 / 50 ∧ (arr.sensors 1).azimuth = Real.pi / 2 ∧
      (arr.sensors 1).elevation = 0 := by
    simp only [arr, ura4x4Array_sensors]
    refine ⟨?_, ?_, trivial⟩
    · rw [show ((((1 : Fin 16).1 / 4 : ℕ) : ℝ) * (1 / 50)) ^ 2 +
          ((((1 : Fin 16).1 % 4 : ℕ) : ℝ) * (1 / 50)) ^ 2 = (1 / 50 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    · rw [show ((((1 : Fin 16).1 / 4 : ℕ) : ℝ) * (1 / 50) : ℝ) = 0 by norm_num,
        show ((((1 : Fin 16).1 % 4 : ℕ) : ℝ) * (1 / 50) : ℝ) = 1 / 50 by norm_num]
      simp only [Complex.ofReal_zero, zero_add]
      rw [show ((1 / 50 : ℝ) : ℂ) * Complex.I = Complex.I * ((1 / 50 : ℝ) : ℂ) by ring,
        Complex.arg_mul_real (by norm_num : (0 : ℝ) < 1 / 50), Complex.arg_I]
  have hd1 : d 1 = 1 := by
    simp only [d, binSteeringVec_def, steeringVec_def, hs1.1, hs1.2.1, hs1.2.2, sub_zero,
      Real.cos_zero, mul_one, zero_sub, Real.cos_neg, Real.cos_pi_div_two, mul_zero,
      Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
  have hb1 : b 1 =
      Complex.exp (-((waveNumberBin 1 16000 64 343 * (1 / 50 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.I) := by
    have hcos : Real.cos (Real.pi / 6 - Real.pi / 2) = 1 / 2 := by
      rw [show Real.pi / 6 - Real.pi / 2 = -(Real.pi / 3) by ring, Real.cos_neg,
        Real.cos_pi_div_three]
    simp only [b, binSteeringVec_def, steeringVec_def, hs1.1, hs1.2.1, hs1.2.2, sub_zero,
      Real.cos_zero, mul_one, hcos]
  have hne1 : d 1 ≠ b 1 := by
    rw [hd1, hb1]
    intro heq
    have him := congrArg Complex.im heq
    set φ₁ : ℝ := waveNumberBin 1 16000 64 343 * (1 / 50 : ℝ) * (1 / 2 : ℝ)
    have hφ_pos : 0 < φ₁ := by dsimp [φ₁]; positivity
    have hφ_lt : φ₁ < Real.pi := by dsimp [φ₁]; linarith
    have hexp : Complex.exp (-(φ₁ : ℂ) * Complex.I) =
        Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [Complex.one_im, hexp, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
    have hsin : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
    linarith
  have hC : Function.Injective (constraintPair d b).mulVec := by
    rw [injective_mulVec_constraintPair_iff]
    intro c₀ c₁ hsum
    have h0 := congrFun hsum 0
    have h1 := congrFun hsum 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hd0, hb0, hd1, mul_one]
      at h0 h1
    have hc₀ : c₀ = -c₁ := eq_neg_of_add_eq_zero_left h0
    have hfac : c₁ * (b 1 - 1) = 0 := by
      rw [hc₀] at h1
      linear_combination h1
    have hb1_ne : b 1 - 1 ≠ 0 := sub_ne_zero.mpr (by rw [← hd1]; exact hne1.symm)
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp hfac).resolve_right hb1_ne
    refine ⟨by rw [hc₀, hc₁, neg_zero], hc₁⟩
  have hd_ne : d ≠ 0 := by
    intro h0
    rw [h0, Pi.zero_apply] at hd0
    exact zero_ne_one hd0
  refine ⟨hR, hC, ?_, ?_, ?_⟩
  · exact dsrf_eq_one_of_distortionless one_ne_zero (lcmvBeamformer_distortionless hR hC)
  · exact dsrf_eq_one_of_distortionless one_ne_zero (mvdrBeamformer_distortionless hR hd_ne)
  · exact beamPowerReal_outerSelf_lcmvBeamformer_eq_zero hR hC 1

end Papers.arxiv_2511_10639
