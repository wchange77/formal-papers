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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Core Sensor-Array, Covariance, and Variational Cost Definitions

Defines the core geometric, signal-covariance, and Frobenius cost structures for Curtarelli, Paul,
and Spengler, *"Direction-of-Arrival and Noise Covariance Matrix joint estimation for beamforming"*
(`arXiv:2511.10639v1`), proved under standard Lean axioms:

1. **Sensor-array spherical and Cartesian geometry**:
   `SphericalCoord`, `SensorArray`, `SensorArray.IsPlanar`, `SensorArray.IsLinear`,
   `SensorArray.euclideanPos`, `unitDirection`, `waveNumberBin`, `steeringVec`, `binSteeringVec`,
   `euclideanSteeringVec`, and concrete arrays `ula3Array` and `ura4x4Array`.
2. **Rank-one steering products, diffuse isotropic noise, and modeled covariance matrices**:
   `outerSelf`, `sphericalIsotropicCov`, `modeledNCMWith`, `modeledNCM`, `modeledCMWith`, and
   `modeledCM` (paired upstream with `TauCeti.sampleSecondMoment` and `TauCeti.finiteMean` for
   window-averaged sample moments).
3. **Four-source covariance model and broadband Frobenius cost/Lagrangian**:
   `SourceTag`, `sourceMatrices`, `shiftedObsCov`, `modelResidual`, `freqCost`, `broadbandCost`,
   and `lagrangian`.

## Main declarations

- `Papers.arxiv_2511_10639.SphericalCoord`, `Papers.arxiv_2511_10639.SensorArray`,
  `Papers.arxiv_2511_10639.SensorArray.IsPlanar`,
  `Papers.arxiv_2511_10639.SensorArray.IsLinear`,
  `Papers.arxiv_2511_10639.unitDirection`, `Papers.arxiv_2511_10639.waveNumberBin`,
  `Papers.arxiv_2511_10639.steeringVec`, `Papers.arxiv_2511_10639.binSteeringVec`,
  `Papers.arxiv_2511_10639.euclideanSteeringVec`, `Papers.arxiv_2511_10639.ula3Array`,
  `Papers.arxiv_2511_10639.ura4x4Array`.
- `Papers.arxiv_2511_10639.outerSelf`, `Papers.arxiv_2511_10639.sphericalIsotropicCov`,
  `Papers.arxiv_2511_10639.modeledNCMWith`, `Papers.arxiv_2511_10639.modeledNCM`,
  `Papers.arxiv_2511_10639.modeledCMWith`, `Papers.arxiv_2511_10639.modeledCM`.
- `Papers.arxiv_2511_10639.SourceTag`, `Papers.arxiv_2511_10639.sourceMatrices`,
  `Papers.arxiv_2511_10639.shiftedObsCov`, `Papers.arxiv_2511_10639.modelResidual`,
  `Papers.arxiv_2511_10639.freqCost`, `Papers.arxiv_2511_10639.broadbandCost`,
  `Papers.arxiv_2511_10639.lagrangian`.

## Source correspondence

- `parts/2.SignalModel.tex`: relative frequency response steering vectors
  (`\label{eq:sec2:definition_steering-vector_dmk}`, lines 39–43), modeled observed covariance
  matrix (`\label{eq:sec2:modeled_CM_Rbvyh}`, line 69), spherical isotropic diffuse noise
  covariance (lines 79–81), and modeled global noise covariance matrix
  (`\label{eq:sec2:def_NCM_Corr-bveta}`, line 94).
- `parts/3.DoaEstimation.tex`: four-source index set `\sigs = {x, p, γ, v}` (line 16), Frobenius
  bin cost (`\label{eq:sec3:cost_function}`, lines 8–15),
  broadband cost (`\label{eq:sec3:cost_function_broadband}`, line 33), and slack-variable
  Lagrangian (`\label{eq:sec3:lagrangian_function}`, line 42).
- `parts/5.Simulations.tex`: `4 × 4` uniform rectangular array geometry (lines 8–9).

## Formalization Notes

None in the definitions of this module; statement discrepancies in downstream identities and
theorems are documented in `README.md#formalization-notes`.
-/

public section

open Complex Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2511_10639

/-! ### 1. Spherical sensor array geometry and unit arrival directions -/

/-- Spherical coordinates `(radius, azimuth, elevation)` of a sensor relative to the reference
sensor at the origin. -/
@[ext]
structure SphericalCoord where
  /-- Distance `r_m` from the reference sensor. -/
  radius : ℝ
  /-- Azimuth angle `ψ_m` in radians. -/
  azimuth : ℝ
  /-- Elevation angle `λ_m` in radians. -/
  elevation : ℝ

/-- An `M`-element omnidirectional sensor array parameterized by spherical coordinates relative to
the reference sensor. -/
@[ext]
structure SensorArray (M : ℕ) where
  /-- Spherical coordinate of each sensor `m : Fin M`. -/
  sensors : Fin M → SphericalCoord

/-- A sensor array is planar (in the horizontal `z = 0` plane) when every sensor has zero
elevation. -/
def SensorArray.IsPlanar {M : ℕ} (arr : SensorArray M) : Prop :=
  ∀ m : Fin M, (arr.sensors m).elevation = 0

@[simp]
theorem SensorArray.isPlanar_iff {M : ℕ} (arr : SensorArray M) :
    arr.IsPlanar ↔ ∀ m : Fin M, (arr.sensors m).elevation = 0 :=
  by rfl

theorem SensorArray.isPlanar_def {M : ℕ} (arr : SensorArray M) :
    arr.IsPlanar ↔ ∀ m : Fin M, (arr.sensors m).elevation = 0 :=
  by rfl

/-- A sensor array is linear (along the `x`-axis) when every sensor has zero azimuth and zero
elevation. -/
def SensorArray.IsLinear {M : ℕ} (arr : SensorArray M) : Prop :=
  ∀ m : Fin M, (arr.sensors m).azimuth = 0 ∧ (arr.sensors m).elevation = 0

@[simp]
theorem SensorArray.isLinear_iff {M : ℕ} (arr : SensorArray M) :
    arr.IsLinear ↔ ∀ m : Fin M, (arr.sensors m).azimuth = 0 ∧ (arr.sensors m).elevation = 0 :=
  by rfl

theorem SensorArray.isLinear_def {M : ℕ} (arr : SensorArray M) :
    arr.IsLinear ↔ ∀ m : Fin M, (arr.sensors m).azimuth = 0 ∧ (arr.sensors m).elevation = 0 :=
  by rfl

/-- Every linear array along the `x`-axis is planar. -/
theorem SensorArray.IsLinear.isPlanar {M : ℕ} {arr : SensorArray M} (hlin : arr.IsLinear) :
    arr.IsPlanar :=
  by intro m; exact (hlin m).2

/-- 3D Cartesian position in `EuclideanSpace ℝ (Fin 3)` corresponding to `SphericalCoord`. -/
noncomputable def SphericalCoord.toEuclideanPos (s : SphericalCoord) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    s.radius * Real.cos s.azimuth * Real.cos s.elevation,
    s.radius * Real.sin s.azimuth * Real.cos s.elevation,
    s.radius * Real.sin s.elevation]

theorem SphericalCoord.toEuclideanPos_def (s : SphericalCoord) :
    s.toEuclideanPos = WithLp.toLp 2 ![
      s.radius * Real.cos s.azimuth * Real.cos s.elevation,
      s.radius * Real.sin s.azimuth * Real.cos s.elevation,
      s.radius * Real.sin s.elevation] := by
  rfl

@[simp]
theorem SphericalCoord.toEuclideanPos_zero (s : SphericalCoord) :
    s.toEuclideanPos 0 = s.radius * Real.cos s.azimuth * Real.cos s.elevation := by
  rfl

@[simp]
theorem SphericalCoord.toEuclideanPos_one (s : SphericalCoord) :
    s.toEuclideanPos 1 = s.radius * Real.sin s.azimuth * Real.cos s.elevation := by
  rfl

@[simp]
theorem SphericalCoord.toEuclideanPos_two (s : SphericalCoord) :
    s.toEuclideanPos 2 = s.radius * Real.sin s.elevation := by
  rfl

/-- 3D Cartesian position of the `m`-th sensor in `arr`. -/
noncomputable def SensorArray.euclideanPos {M : ℕ} (arr : SensorArray M) (m : Fin M) :
    EuclideanSpace ℝ (Fin 3) :=
  (arr.sensors m).toEuclideanPos

theorem SensorArray.euclideanPos_def {M : ℕ} (arr : SensorArray M) (m : Fin M) :
    arr.euclideanPos m = (arr.sensors m).toEuclideanPos := by
  rfl

@[simp]
theorem SensorArray.euclideanPos_apply {M : ℕ} (arr : SensorArray M) (m : Fin M) (i : Fin 3) :
    arr.euclideanPos m i = (arr.sensors m).toEuclideanPos i := by
  rfl

/-- 3D unit arrival-direction vector for azimuth `θ` and elevation `φ`. -/
noncomputable def unitDirection (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.sin θ * Real.cos φ, Real.sin φ]

theorem unitDirection_def (θ φ : ℝ) :
    unitDirection θ φ =
      WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.sin θ * Real.cos φ, Real.sin φ] := by
  rfl

@[simp]
theorem unitDirection_zero (θ φ : ℝ) : unitDirection θ φ 0 = Real.cos θ * Real.cos φ := by rfl

@[simp]
theorem unitDirection_one (θ φ : ℝ) : unitDirection θ φ 1 = Real.sin θ * Real.cos φ := by rfl

@[simp]
theorem unitDirection_two (θ φ : ℝ) : unitDirection θ φ 2 = Real.sin φ := by rfl

/-! ### 2. Steering vectors and concrete planar/linear arrays -/

/-- Wavenumber factor `2π (k f₀ / (K c))` for frequency bin `k`, sampling frequency `f₀`, total
bin count `K`, and propagation speed `c`. -/
noncomputable def waveNumberBin (k : ℕ) (f₀ : ℝ) (K : ℕ) (c : ℝ) : ℝ :=
  2 * Real.pi * ((k : ℝ) * f₀ / ((K : ℝ) * c))

theorem waveNumberBin_def (k : ℕ) (f₀ : ℝ) (K : ℕ) (c : ℝ) :
    waveNumberBin k f₀ K c = 2 * Real.pi * ((k : ℝ) * f₀ / ((K : ℝ) * c)) := by
  rfl

@[simp]
theorem waveNumberBin_zero (f₀ : ℝ) (K : ℕ) (c : ℝ) : waveNumberBin 0 f₀ K c = 0 := by
  simp [waveNumberBin]

/-- Relative frequency response steering vector with `m`-th entry
`exp (-i α r_m cos (θ - ψ_m) cos (φ - λ_m))`. -/
noncomputable def steeringVec {M : ℕ} (arr : SensorArray M) (α θ φ : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (-((α * (arr.sensors m).radius * Real.cos (θ - (arr.sensors m).azimuth) *
    Real.cos (φ - (arr.sensors m).elevation) : ℝ) : ℂ) * Complex.I)

theorem steeringVec_def {M : ℕ} (arr : SensorArray M) (α θ φ : ℝ) (m : Fin M) :
    steeringVec arr α θ φ m = Complex.exp (-((α * (arr.sensors m).radius *
      Real.cos (θ - (arr.sensors m).azimuth) *
      Real.cos (φ - (arr.sensors m).elevation) : ℝ) : ℂ) * Complex.I) := by
  rfl

@[simp]
theorem steeringVec_zero_alpha {M : ℕ} (arr : SensorArray M) (θ φ : ℝ) :
    steeringVec arr 0 θ φ = fun _ ↦ 1 := by
  ext m
  simp [steeringVec_def]

/-- Bin-indexed steering vector at frequency bin `k`. -/
noncomputable def binSteeringVec {M : ℕ} (arr : SensorArray M) (k : ℕ) (f₀ : ℝ) (K : ℕ)
    (c θ φ : ℝ) : Fin M → ℂ :=
  steeringVec arr (waveNumberBin k f₀ K c) θ φ

theorem binSteeringVec_def {M : ℕ} (arr : SensorArray M) (k : ℕ) (f₀ : ℝ) (K : ℕ)
    (c θ φ : ℝ) :
    binSteeringVec arr k f₀ K c θ φ = steeringVec arr (waveNumberBin k f₀ K c) θ φ := by
  rfl

@[simp]
theorem binSteeringVec_apply {M : ℕ} (arr : SensorArray M) (k : ℕ) (f₀ : ℝ) (K : ℕ)
    (c θ φ : ℝ) (m : Fin M) :
    binSteeringVec arr k f₀ K c θ φ m = steeringVec arr (waveNumberBin k f₀ K c) θ φ m := by
  rfl

@[simp]
theorem binSteeringVec_zero {M : ℕ} (arr : SensorArray M) (f₀ : ℝ) (K : ℕ) (c θ φ : ℝ) :
    binSteeringVec arr 0 f₀ K c θ φ = fun _ ↦ 1 := by
  simp [binSteeringVec_def]

/-- Exact 3D Euclidean plane-wave steering vector `exp (-i α ⟪unitDirection θ φ, pos_m⟫)`. -/
noncomputable def euclideanSteeringVec {M : ℕ} (arr : SensorArray M) (α θ φ : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp
    (-((α * @inner ℝ _ _ (unitDirection θ φ) (arr.euclideanPos m) : ℝ) : ℂ) * Complex.I)

theorem euclideanSteeringVec_def {M : ℕ} (arr : SensorArray M) (α θ φ : ℝ) (m : Fin M) :
    euclideanSteeringVec arr α θ φ m = Complex.exp
      (-((α * @inner ℝ _ _ (unitDirection θ φ) (arr.euclideanPos m) : ℝ) : ℂ) * Complex.I) := by
  rfl

/-- `3`-sensor uniform linear array along the `x`-axis with intersensor spacing `δ`. -/
def ula3Array (δ : ℝ) : SensorArray 3 where
  sensors m := ⟨(m : ℝ) * δ, 0, 0⟩

@[simp]
theorem ula3Array_sensors (δ : ℝ) (m : Fin 3) :
    (ula3Array δ).sensors m = ⟨(m : ℝ) * δ, 0, 0⟩ := by
  rfl

/-- `ula3Array δ` is linear along the `x`-axis. -/
theorem isLinear_ula3Array (δ : ℝ) : (ula3Array δ).IsLinear :=
  by intro _; exact ⟨rfl, rfl⟩

/-- `4 × 4` uniform rectangular array (`16` sensors) with grid spacing `δ`, indexed relative to
sensor `0` at `(0, 0)`. -/
noncomputable def ura4x4Array (δ : ℝ) : SensorArray 16 where
  sensors m :=
    let ix : ℝ := (m.1 / 4 : ℕ)
    let iy : ℝ := (m.1 % 4 : ℕ)
    let x : ℝ := ix * δ
    let y : ℝ := iy * δ
    ⟨Real.sqrt (x ^ 2 + y ^ 2), Complex.arg (x + y * Complex.I), 0⟩

@[simp]
theorem ura4x4Array_sensors (δ : ℝ) (m : Fin 16) :
    (ura4x4Array δ).sensors m =
      ⟨Real.sqrt ((((m.1 / 4 : ℕ) : ℝ) * δ) ^ 2 + (((m.1 % 4 : ℕ) : ℝ) * δ) ^ 2),
        Complex.arg ((((m.1 / 4 : ℕ) : ℝ) * δ : ℝ) + (((m.1 % 4 : ℕ) : ℝ) * δ : ℝ) * Complex.I),
        0⟩ := by
  rfl

/-- The `4 × 4` uniform rectangular array lies in the horizontal plane (`λ_m = 0`). -/
theorem isPlanar_ura4x4Array (δ : ℝ) : (ura4x4Array δ).IsPlanar :=
  by intro _; rfl

/-! ### 3. Rank-one outer products, empirical moments, and modeled covariances -/

/-- Rank-one Hermitian outer product `u uᴴ` of a complex vector `u`. -/
def outerSelf {M : ℕ} (u : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.vecMulVec u (star u)

theorem outerSelf_def {M : ℕ} (u : Fin M → ℂ) :
    outerSelf u = Matrix.vecMulVec u (star u) := by
  rfl

@[simp]
theorem outerSelf_apply {M : ℕ} (u : Fin M → ℂ) (i j : Fin M) :
    outerSelf u i j = u i * star (u j) := by
  rfl

/-- Every rank-one outer product `u uᴴ` is positive semidefinite. -/
theorem posSemidef_outerSelf {M : ℕ} (u : Fin M → ℂ) : (outerSelf u).PosSemidef :=
  by exact Matrix.posSemidef_vecMulVec_self_star u

/-- Every rank-one outer product `u uᴴ` is Hermitian. -/
theorem isHermitian_outerSelf {M : ℕ} (u : Fin M → ℂ) : (outerSelf u).IsHermitian :=
  (posSemidef_outerSelf u).isHermitian

/-- Exact planar relative-position formula for `outerSelf (steeringVec arr α θ φ)`: when
`arr.IsPlanar` and `(r_rel, ψ_rel)` are the 2D polar coordinates of `pos_i - pos_j`, the `(i, j)`
entry equals `exp (-i α r_rel cos (θ - ψ_rel) cos φ)`. -/
theorem outerSelf_steeringVec_eq_rel_of_planar {M : ℕ} {arr : SensorArray M}
    (hpl : arr.IsPlanar) (α θ φ : ℝ) {i j : Fin M} {r_rel ψ_rel : ℝ}
    (hdx : (arr.sensors i).radius * Real.cos (arr.sensors i).azimuth -
        (arr.sensors j).radius * Real.cos (arr.sensors j).azimuth = r_rel * Real.cos ψ_rel)
    (hdy : (arr.sensors i).radius * Real.sin (arr.sensors i).azimuth -
        (arr.sensors j).radius * Real.sin (arr.sensors j).azimuth = r_rel * Real.sin ψ_rel) :
    outerSelf (steeringVec arr α θ φ) i j =
      Complex.exp (-((α * r_rel * Real.cos (θ - ψ_rel) * Real.cos φ : ℝ) : ℂ) * Complex.I) := by
  rw [outerSelf_apply, steeringVec_def, steeringVec_def, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, neg_neg]
  rw [← Complex.exp_add]
  congr 1
  have hphase : -(α * (arr.sensors i).radius * Real.cos (θ - (arr.sensors i).azimuth) *
        Real.cos (φ - (arr.sensors i).elevation)) +
      α * (arr.sensors j).radius * Real.cos (θ - (arr.sensors j).azimuth) *
        Real.cos (φ - (arr.sensors j).elevation) =
      -(α * r_rel * Real.cos (θ - ψ_rel) * Real.cos φ) := by
    rw [hpl i, hpl j, sub_zero, Real.cos_sub, Real.cos_sub, Real.cos_sub]
    calc -(α * (arr.sensors i).radius *
          (Real.cos θ * Real.cos (arr.sensors i).azimuth +
            Real.sin θ * Real.sin (arr.sensors i).azimuth) * Real.cos φ) +
        α * (arr.sensors j).radius *
          (Real.cos θ * Real.cos (arr.sensors j).azimuth +
            Real.sin θ * Real.sin (arr.sensors j).azimuth) * Real.cos φ
        = -(α * Real.cos φ * (Real.cos θ *
            ((arr.sensors i).radius * Real.cos (arr.sensors i).azimuth -
              (arr.sensors j).radius * Real.cos (arr.sensors j).azimuth) +
            Real.sin θ * ((arr.sensors i).radius * Real.sin (arr.sensors i).azimuth -
              (arr.sensors j).radius * Real.sin (arr.sensors j).azimuth))) := by ring
      _ = -(α * Real.cos φ * (Real.cos θ * (r_rel * Real.cos ψ_rel) +
            Real.sin θ * (r_rel * Real.sin ψ_rel))) := by rw [hdx, hdy]
      _ = -(α * r_rel * (Real.cos θ * Real.cos ψ_rel + Real.sin θ * Real.sin ψ_rel) *
            Real.cos φ) := by ring
  have hphaseC := congrArg (fun x : ℝ ↦ (x : ℂ) * Complex.I) hphase
  simp only [Complex.ofReal_add, Complex.ofReal_neg, add_mul, neg_mul] at hphaseC
  exact hphaseC

/-- Spherical isotropic diffuse noise normalized covariance matrix with `(i, j)` entry
`sinc (α ‖pos_i - pos_j‖)`. -/
noncomputable def sphericalIsotropicCov {M : ℕ} (arr : SensorArray M) (α : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ ((Real.sinc (α * ‖arr.euclideanPos i - arr.euclideanPos j‖) : ℝ) : ℂ)

theorem sphericalIsotropicCov_def {M : ℕ} (arr : SensorArray M) (α : ℝ) (i j : Fin M) :
    sphericalIsotropicCov arr α i j =
      ((Real.sinc (α * ‖arr.euclideanPos i - arr.euclideanPos j‖) : ℝ) : ℂ) := by
  rfl

@[simp]
theorem sphericalIsotropicCov_apply {M : ℕ} (arr : SensorArray M) (α : ℝ) (i j : Fin M) :
    sphericalIsotropicCov arr α i j =
      ((Real.sinc (α * ‖arr.euclideanPos i - arr.euclideanPos j‖) : ℝ) : ℂ) := by
  rfl

/-- At zero wavenumber `α = 0`, `sphericalIsotropicCov` equals the all-ones rank-one outer product
`outerSelf (fun _ ↦ 1)`. -/
@[simp]
theorem sphericalIsotropicCov_zero {M : ℕ} (arr : SensorArray M) :
    sphericalIsotropicCov arr 0 = outerSelf (fun _ : Fin M ↦ (1 : ℂ)) := by
  ext i j; simp

/-- `sphericalIsotropicCov` is Hermitian for any array geometry and wavenumber `α`. -/
theorem isHermitian_sphericalIsotropicCov {M : ℕ} (arr : SensorArray M) (α : ℝ) :
    (sphericalIsotropicCov arr α).IsHermitian := by
  ext i j; simp [norm_sub_rev]

/-- Modeled global noise covariance matrix with explicit white-noise matrix `barRv`:
`σ_p R̄_p + σ_γ R̄_γ + σ_v R̄_v + ε I`. -/
def modeledNCMWith {M : ℕ} (barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (σp σγ σv ε : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (σp : ℂ) • barRp + (σγ : ℂ) • barRγ + (σv : ℂ) • barRv +
    (ε : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

theorem modeledNCMWith_def {M : ℕ} (barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (σp σγ σv ε : ℝ) :
    modeledNCMWith barRp barRγ barRv σp σγ σv ε =
      (σp : ℂ) • barRp + (σγ : ℂ) • barRγ + (σv : ℂ) • barRv +
        (ε : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  rfl

/-- Modeled global noise covariance matrix under white-noise normalization `R̄_v = I`:
`σ_p R̄_p + σ_γ R̄_γ + σ_v I + ε I`. -/
def modeledNCM {M : ℕ} (barRp barRγ : Matrix (Fin M) (Fin M) ℂ) (σp σγ σv ε : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  modeledNCMWith barRp barRγ 1 σp σγ σv ε

theorem modeledNCM_def {M : ℕ} (barRp barRγ : Matrix (Fin M) (Fin M) ℂ) (σp σγ σv ε : ℝ) :
    modeledNCM barRp barRγ σp σγ σv ε = modeledNCMWith barRp barRγ 1 σp σγ σv ε := by
  rfl

/-- Modeled observed signal covariance matrix with explicit `barRv`:
`σ_x R̄_x + R_{η̃}`. -/
def modeledCMWith {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (σx σp σγ σv ε : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (σx : ℂ) • barRx + modeledNCMWith barRp barRγ barRv σp σγ σv ε

theorem modeledCMWith_def {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (σx σp σγ σv ε : ℝ) :
    modeledCMWith barRx barRp barRγ barRv σx σp σγ σv ε =
      (σx : ℂ) • barRx + modeledNCMWith barRp barRγ barRv σp σγ σv ε := by
  rfl

/-- Modeled observed signal covariance matrix under `R̄_v = I`:
`σ_x R̄_x + R_{η̃}`. -/
def modeledCM {M : ℕ} (barRx barRp barRγ : Matrix (Fin M) (Fin M) ℂ)
    (σx σp σγ σv ε : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (σx : ℂ) • barRx + modeledNCM barRp barRγ σp σγ σv ε

theorem modeledCM_def {M : ℕ} (barRx barRp barRγ : Matrix (Fin M) (Fin M) ℂ)
    (σx σp σγ σv ε : ℝ) :
    modeledCM barRx barRp barRγ σx σp σγ σv ε =
      (σx : ℂ) • barRx + modeledNCM barRp barRγ σp σγ σv ε := by
  rfl

@[simp]
theorem modeledCMWith_one {M : ℕ} (barRx barRp barRγ : Matrix (Fin M) (Fin M) ℂ)
    (σx σp σγ σv ε : ℝ) :
    modeledCMWith barRx barRp barRγ 1 σx σp σγ σv ε =
      modeledCM barRx barRp barRγ σx σp σγ σv ε := by
  rfl

/-! ### 4. Four-source index tags, Frobenius cost functions, and Lagrangian -/

/-- Index tag for the four variance components `{desired, interferer, isotropic, white}` in the
acoustic covariance model. -/
inductive SourceTag where
  /-- Desired direct-path signal component `x`. -/
  | desired
  /-- Dominant interfering direct-path signal component `p`. -/
  | interferer
  /-- Spherically isotropic reverberant/contaminating component `γ`. -/
  | isotropic
  /-- Uncorrelated sensor thermal white-noise component `v`. -/
  | white
  deriving DecidableEq, Repr

/-- Equivalence between `SourceTag` and `Fin 4` in order
`(desired, interferer, isotropic, white)`. -/
def sourceTagEquivFin4 : SourceTag ≃ Fin 4 where
  toFun
    | .desired => 0
    | .interferer => 1
    | .isotropic => 2
    | .white => 3
  invFun i := match i with
    | 0 => .desired
    | 1 => .interferer
    | 2 => .isotropic
    | 3 => .white
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `SourceTag` induced by `sourceTagEquivFin4`. -/
instance instFintypeSourceTag : Fintype SourceTag :=
  Fintype.ofEquiv (Fin 4) sourceTagEquivFin4.symm

@[simp]
theorem fintype_card_sourceTag : Fintype.card SourceTag = 4 := by
  simpa using Fintype.card_congr sourceTagEquivFin4

/-- Explicit four-term expansion of any finite sum indexed by `SourceTag`. -/
theorem sum_sourceTag {α : Type*} [AddCommMonoid α] (f : SourceTag → α) :
    ∑ z : SourceTag, f z = f .desired + f .interferer + f .isotropic + f .white := by
  have huniv : (Finset.univ : Finset SourceTag) =
      {.desired, .interferer, .isotropic, .white} := by
    ext z
    cases z <;> simp
  rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton, ← add_assoc, ← add_assoc]

/-- Four-tuple of normalized covariance matrices `z ↦ R̄_z[k]` indexed by `SourceTag`. -/
def sourceMatrices {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) :
    SourceTag → Matrix (Fin M) (Fin M) ℂ
  | .desired => barRx
  | .interferer => barRp
  | .isotropic => barRγ
  | .white => barRv

@[simp]
theorem sourceMatrices_desired {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) :
    sourceMatrices barRx barRp barRγ barRv .desired = barRx := by rfl

@[simp]
theorem sourceMatrices_interferer {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) :
    sourceMatrices barRx barRp barRγ barRv .interferer = barRp := by rfl

@[simp]
theorem sourceMatrices_isotropic {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) :
    sourceMatrices barRx barRp barRγ barRv .isotropic = barRγ := by rfl

@[simp]
theorem sourceMatrices_white {M : ℕ} (barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) :
    sourceMatrices barRx barRp barRγ barRv .white = barRv := by rfl

/-- Regularization-shifted observed covariance matrix `R_{y,ε} = R_y - ε I`. -/
def shiftedObsCov {M : ℕ} (Ry : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Ry - (ε : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

theorem shiftedObsCov_def {M : ℕ} (Ry : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) :
    shiftedObsCov Ry ε = Ry - (ε : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by rfl

@[simp]
theorem shiftedObsCov_apply {M : ℕ} (Ry : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (i j : Fin M) :
    shiftedObsCov Ry ε i j = Ry i j - (ε : ℂ) * (1 : Matrix (Fin M) (Fin M) ℂ) i j := by
  simp [shiftedObsCov_def]

/-- Linear residual covariance matrix `∑ z, σ_z R̄_z - R_{y,ε} = R_{ỹ} - R_y`. -/
def modelResidual {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σ : SourceTag → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (∑ z : SourceTag, (σ z : ℂ) • sourceMatrices barRx barRp barRγ barRv z) -
    shiftedObsCov Ry ε

theorem modelResidual_def {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (σ : SourceTag → ℝ) :
    modelResidual Ry barRx barRp barRγ barRv ε σ =
      (∑ z : SourceTag, (σ z : ℂ) • sourceMatrices barRx barRp barRγ barRv z) -
        shiftedObsCov Ry ε := by rfl

/-- Exact algebraic equivalence `modelResidual = modeledCMWith ... - Ry`. -/
theorem modelResidual_eq_modeledCMWith_sub {M : ℕ}
    (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (ε : ℝ) (σ : SourceTag → ℝ) :
    modelResidual Ry barRx barRp barRγ barRv ε σ =
      modeledCMWith barRx barRp barRγ barRv
        (σ .desired) (σ .interferer) (σ .isotropic) (σ .white) ε - Ry := by
  rw [modelResidual_def, shiftedObsCov_def, modeledCMWith_def, modeledNCMWith_def]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [sum_sourceTag]
  simp only [sourceMatrices_desired, sourceMatrices_interferer, sourceMatrices_isotropic,
    sourceMatrices_white]
  ring

/-- Single-bin squared Frobenius residual cost `‖R_{ỹ}[k] - R_y[k]‖_F^2`. -/
noncomputable def freqCost {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (σ : SourceTag → ℝ) : ℝ :=
  ‖modelResidual Ry barRx barRp barRγ barRv ε σ‖ ^ 2

theorem freqCost_def {M : ℕ} (Ry barRx barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ)
    (ε : ℝ) (σ : SourceTag → ℝ) :
    freqCost Ry barRx barRp barRγ barRv ε σ =
      ‖modelResidual Ry barRx barRp barRγ barRv ε σ‖ ^ 2 := by rfl

/-- Broadband cost function summing `freqCost` across all `K` frequency bins. -/
noncomputable def broadbandCost {M K : ℕ}
    (Ry barRx barRp barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σs : Fin K → SourceTag → ℝ) : ℝ :=
  ∑ k : Fin K, freqCost (Ry k) (barRx k) (barRp k) (barRγ k) (barRv k) ε (σs k)

theorem broadbandCost_def {M K : ℕ}
    (Ry barRx barRp barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σs : Fin K → SourceTag → ℝ) :
    broadbandCost Ry barRx barRp barRγ barRv ε σs =
      ∑ k : Fin K, freqCost (Ry k) (barRx k) (barRp k) (barRγ k) (barRv k) ε (σs k) := by rfl

/-- Broadband slack-variable Lagrangian `ℱ(Σ, Θ_b) - ∑_k ∑_z ζ_z[k] (σ_z[k] - μ_z[k]^2)`. -/
noncomputable def lagrangian {M K : ℕ}
    (Ry barRx barRp barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σs ζ μ : Fin K → SourceTag → ℝ) : ℝ :=
  broadbandCost Ry barRx barRp barRγ barRv ε σs -
    ∑ k : Fin K, ∑ z : SourceTag, ζ k z * (σs k z - (μ k z) ^ 2)

theorem lagrangian_def {M K : ℕ}
    (Ry barRx barRp barRγ barRv : Fin K → Matrix (Fin M) (Fin M) ℂ) (ε : ℝ)
    (σs ζ μ : Fin K → SourceTag → ℝ) :
    lagrangian Ry barRx barRp barRγ barRv ε σs ζ μ =
      broadbandCost Ry barRx barRp barRγ barRv ε σs -
        ∑ k : Fin K, ∑ z : SourceTag, ζ k z * (σs k z - (μ k z) ^ 2) := by rfl

end Papers.arxiv_2511_10639
