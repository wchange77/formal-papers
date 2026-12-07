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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2511_10639.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Acoustic Sensor Array Signal and Covariance Model

Formalizes Section 2 of Curtarelli, Paul, and Spengler, *"Direction-of-Arrival and Noise
Covariance Matrix joint estimation for beamforming"* (`arXiv:2511.10639v1`), together with the
planar/linear array geometry and covariance expansion results used across the paper, proved under
standard Lean axioms:

1. **Euclidean sensor geometry and steering-vector properties**:
   unit Euclidean norm of `unitDirection`, exact 3D inner product with spherical sensor positions
   (`inner_unitDirection_toEuclideanPos`), planar equivalence between `steeringVec` and
   `euclideanSteeringVec`, unit-modulus entries, linear-array cylindrical symmetry, and Cartesian
   grid coordinates of `ula3Array` and `ura4x4Array`.
2. **Time-domain and STFT planar-wave signal decomposition**:
   `observedTimeSignal`, `stftDecompSignal`, `contaminatingSignal`, `modeledGlobalNoise`,
   `modeledObservedVec`, and the direct-path reduction `stftDecompSignal_eq_modeled`.
3. **Empirical window-covariance expansions and positive definiteness**:
   trace and Frobenius norm of rank-one steering outer products, exact window-averaged covariance
   expansions connecting `TauCeti.sampleSecondMoment` and `TauCeti.finiteMean` to `modeledNCMWith`
   and `modeledCMWith` under window uncorrelation, positive semidefiniteness and strict positive
   definiteness (`0 < ε`) of the modeled covariance matrices, and a physical 3D non-planar
   counterexample to the relative-angle phase formula.

## Main declarations

- `Papers.arxiv_2511_10639.norm_unitDirection_sq`,
  `Papers.arxiv_2511_10639.norm_unitDirection`,
  `Papers.arxiv_2511_10639.inner_unitDirection_toEuclideanPos`,
  `Papers.arxiv_2511_10639.steeringVec_eq_euclideanSteeringVec_of_planar`,
  `Papers.arxiv_2511_10639.star_mul_self_steeringVec_apply`,
  `Papers.arxiv_2511_10639.norm_steeringVec_apply`,
  `Papers.arxiv_2511_10639.steeringVec_linear_cylindrical_symmetry`,
  `Papers.arxiv_2511_10639.ula3Array_euclideanPos`,
  `Papers.arxiv_2511_10639.ura4x4Array_euclideanPos`.
- `Papers.arxiv_2511_10639.observedTimeSignal`,
  `Papers.arxiv_2511_10639.stftDecompSignal`,
  `Papers.arxiv_2511_10639.contaminatingSignal`,
  `Papers.arxiv_2511_10639.modeledGlobalNoise`,
  `Papers.arxiv_2511_10639.modeledObservedVec`,
  `Papers.arxiv_2511_10639.stftDecompSignal_eq_modeled`.
- `Papers.arxiv_2511_10639.diag_outerSelf_steeringVec`,
  `Papers.arxiv_2511_10639.trace_outerSelf_steeringVec`,
  `Papers.arxiv_2511_10639.frobenius_norm_sq_outerSelf_steeringVec`,
  `Papers.arxiv_2511_10639.sampleSecondMoment_smul_vec`,
  `Papers.arxiv_2511_10639.sampleSecondMoment_add_of_uncorrelated`,
  `Papers.arxiv_2511_10639.sampleSecondMoment_modeledGlobalNoise_add_reg`,
  `Papers.arxiv_2511_10639.sampleSecondMoment_modeledObservedVec_add_reg`,
  `Papers.arxiv_2511_10639.posSemidef_modeledNCMWith`,
  `Papers.arxiv_2511_10639.posSemidef_modeledNCM`,
  `Papers.arxiv_2511_10639.posDef_modeledNCM`,
  `Papers.arxiv_2511_10639.posDef_modeledCM`,
  `Papers.arxiv_2511_10639.exists_nonPlanar_relSteering_ne`.

## Source correspondence

- `parts/2.SignalModel.tex` (`arXiv:2511.10639v1`): time-domain observed signal
  (`\label{eq:sec2:definition_observed-signal_time-domain}`, line 9), STFT planar-wave
  decomposition (`\label{eq:sec2:model_hat-y_mlk}`, lines 14–19), contaminating signal `γ_m[l,k]`
  (line 35), relative frequency response steering vectors
  (`\label{eq:sec2:definition_steering-vector_dmk}`, lines 39–43), modeled global noise and
  observed vectors (`\label{eqs:sec2:modeled_vector_bvyh_with_bveta:eq1}`, lines 47–55),
  empirical window covariance (line 65),
  modeled observed covariance matrix (`\label{eq:sec2:modeled_CM_Rbvyh}`, line 69), white-noise
  assumption `\bar{R}_v = I` (line 78), and modeled global noise covariance matrix
  (`\label{eq:sec2:def_NCM_Corr-bveta}`, line 94).
- `parts/3.DoaEstimation.tex` (`arXiv:2511.10639v1`): planar and linear array symmetries
  (`\label{subsubsec:planar_arrays}`, lines 190–203).
- `parts/5.Simulations.tex` (`arXiv:2511.10639v1`): `4 × 4` uniform rectangular array geometry
  (lines 8–9).

## Formalization Notes

- For general non-planar 3D sensor arrays (`λ_m ≠ 0`, `φ ≠ 0`), replacing 3D Euclidean inner
  products by the relative spherical product `cos(θ - ψ_rel) cos(φ - λ_rel)` in `(b bᴴ)_{ij}`
  (`parts/2.SignalModel.tex` lines 39–42; `parts/3.DoaEstimation.tex` lines 133, 154–160) neither
  agrees with `outerSelf (steeringVec arr α θ φ)` nor preserves Hermitian conjugation under
  `(r_rel, ψ_rel + π, -λ_rel)`, as witnessed by `exists_nonPlanar_relSteering_ne`. On any planar
  array (`arr.IsPlanar`), `steeringVec_eq_euclideanSteeringVec_of_planar` and
  `outerSelf_steeringVec_eq_rel_of_planar` hold identically. See
  `README.md#formalization-notes`.
-/

public section

open Complex Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2511_10639

/-! ### 1. Euclidean sensor geometry, steering vectors, and concrete arrays -/

/-- Squared Euclidean norm of `unitDirection θ φ` equals `1`. -/
theorem norm_unitDirection_sq (θ φ : ℝ) : ‖unitDirection θ φ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, unitDirection_zero, unitDirection_one, unitDirection_two]
  have h1 : (Real.cos θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.cos φ) ^ 2 =
      Real.cos φ ^ 2 := by
    calc (Real.cos θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.cos φ) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * Real.cos φ ^ 2 := by ring
      _ = 1 * Real.cos φ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = Real.cos φ ^ 2 := one_mul _
  rw [h1, Real.cos_sq_add_sin_sq]

/-- Euclidean norm of `unitDirection θ φ` equals `1`. -/
@[simp]
theorem norm_unitDirection (θ φ : ℝ) : ‖unitDirection θ φ‖ = 1 := by
  nlinarith [norm_nonneg (unitDirection θ φ), norm_unitDirection_sq θ φ]

/-- Exact 3D Euclidean inner product between `unitDirection θ φ` and `s.toEuclideanPos`. -/
theorem inner_unitDirection_toEuclideanPos (θ φ : ℝ) (s : SphericalCoord) :
    @inner ℝ _ _ (unitDirection θ φ) s.toEuclideanPos =
      s.radius * (Real.cos (θ - s.azimuth) * Real.cos φ * Real.cos s.elevation +
        Real.sin φ * Real.sin s.elevation) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  simp only [SphericalCoord.toEuclideanPos_zero, SphericalCoord.toEuclideanPos_one,
    SphericalCoord.toEuclideanPos_two, unitDirection_zero, unitDirection_one, unitDirection_two]
  rw [Real.cos_sub]
  ring

/-- On any planar array (`λ_m = 0`), the relative frequency response steering vector coincides
identically with the exact 3D Euclidean plane-wave steering vector. -/
theorem steeringVec_eq_euclideanSteeringVec_of_planar {M : ℕ} {arr : SensorArray M}
    (hpl : arr.IsPlanar) (α θ φ : ℝ) :
    steeringVec arr α θ φ = euclideanSteeringVec arr α θ φ := by
  ext m
  have hm : (arr.sensors m).elevation = 0 := (SensorArray.isPlanar_iff arr).mp hpl m
  simp only [steeringVec_def, euclideanSteeringVec_def, SensorArray.euclideanPos_def,
    inner_unitDirection_toEuclideanPos, hm, sub_zero, Real.cos_zero, Real.sin_zero,
    mul_one, mul_zero, add_zero]
  ring_nf

/-- Every entry of `steeringVec` satisfies `star z * z = 1` in `ℂ`. -/
theorem star_mul_self_steeringVec_apply {M : ℕ} (arr : SensorArray M) (α θ φ : ℝ) (m : Fin M) :
    star (steeringVec arr α θ φ m) * steeringVec arr α θ φ m = 1 := by
  rw [steeringVec_def]
  set p : ℝ := α * (arr.sensors m).radius * Real.cos (θ - (arr.sensors m).azimuth) *
    Real.cos (φ - (arr.sensors m).elevation)
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [← Complex.exp_add]
  have hzero : -(-(p : ℂ) * Complex.I) + -(p : ℂ) * Complex.I = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- Every entry of `steeringVec` has unit complex norm. -/
@[simp]
theorem norm_steeringVec_apply {M : ℕ} (arr : SensorArray M) (α θ φ : ℝ) (m : Fin M) :
    ‖steeringVec arr α θ φ m‖ = 1 := by
  have h : ‖steeringVec arr α θ φ m‖ ^ 2 = 1 := by
    have hmul := congrArg Complex.re (star_mul_self_steeringVec_apply arr α θ φ m)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] using hmul
  nlinarith [norm_nonneg (steeringVec arr α θ φ m)]

/-- Every entry of `binSteeringVec` has unit complex norm. -/
theorem norm_binSteeringVec_apply {M : ℕ} (arr : SensorArray M) (k : ℕ) (f₀ : ℝ) (K : ℕ)
    (c θ φ : ℝ) (m : Fin M) :
    ‖binSteeringVec arr k f₀ K c θ φ m‖ = 1 := by
  simp [binSteeringVec_apply]

/-- Cylindrical symmetry for linear arrays along the `x`-axis: the steering vector at `(θ, φ)`
coincides with the horizontal steering vector at `(arccos (cos θ * cos φ), 0)`. -/
theorem steeringVec_linear_cylindrical_symmetry {M : ℕ} {arr : SensorArray M}
    (hlin : arr.IsLinear) (α θ φ : ℝ) :
    steeringVec arr α (Real.arccos (Real.cos θ * Real.cos φ)) 0 = steeringVec arr α θ φ := by
  have hbound : |Real.cos θ * Real.cos φ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one θ) (Real.abs_cos_le_one φ) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hcos : Real.cos (Real.arccos (Real.cos θ * Real.cos φ)) = Real.cos θ * Real.cos φ :=
    Real.cos_arccos (abs_le.mp hbound).1 (abs_le.mp hbound).2
  ext m
  have hm := (SensorArray.isLinear_iff arr).mp hlin m
  simp only [steeringVec_def, hm.1, hm.2, sub_zero, Real.cos_zero, mul_one, hcos]
  ring_nf

/-- Cartesian position `(m δ, 0, 0)` of sensor `m` in the `3`-element uniform linear array
`ula3Array δ`. -/
theorem ula3Array_euclideanPos (δ : ℝ) (m : Fin 3) :
    (ula3Array δ).euclideanPos m = WithLp.toLp 2 ![(m : ℝ) * δ, 0, 0] := by
  ext i
  change (ula3Array δ).euclideanPos m i = (WithLp.toLp 2 ![(m : ℝ) * δ, 0, 0]) i
  fin_cases i <;>
    simp [SensorArray.euclideanPos_apply, ula3Array_sensors]

/-- Cartesian grid coordinates `((m / 4) δ, (m % 4) δ, 0)` of sensor `m` in the `4 × 4` uniform
rectangular array `ura4x4Array δ`. -/
theorem ura4x4Array_euclideanPos (δ : ℝ) (m : Fin 16) :
    (ura4x4Array δ).euclideanPos m =
      WithLp.toLp 2 ![(((m.1 / 4 : ℕ) : ℝ) * δ), (((m.1 % 4 : ℕ) : ℝ) * δ), 0] := by
  set x : ℝ := ((m.1 / 4 : ℕ) : ℝ) * δ
  set y : ℝ := ((m.1 % 4 : ℕ) : ℝ) * δ
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hz_norm : Real.sqrt (x ^ 2 + y ^ 2) = ‖z‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hz_re, hz_im]
  rw [SensorArray.euclideanPos_def, ura4x4Array_sensors, SphericalCoord.toEuclideanPos_def]
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  change WithLp.toLp 2 ![Real.sqrt (x ^ 2 + y ^ 2) * Real.cos z.arg,
      Real.sqrt (x ^ 2 + y ^ 2) * Real.sin z.arg, 0] =
    WithLp.toLp 2 ![x, y, 0]
  rw [hz_norm, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, hz_re, hz_im]

/-! ### 2. Time-domain and STFT planar-wave signal decomposition -/

/-- Observed time-domain signal at sensor `m` and time `t`:
`y_m(t) = s_m(t) + n_m(t) + ∑_i w_{m,i}(t) + v_m(t)`. -/
def observedTimeSignal {M I : ℕ} (s n v : Fin M → ℝ → ℝ) (w : Fin M → Fin I → ℝ → ℝ)
    (m : Fin M) (t : ℝ) : ℝ :=
  s m t + n m t + (∑ i : Fin I, w m i t) + v m t

theorem observedTimeSignal_def {M I : ℕ} (s n v : Fin M → ℝ → ℝ) (w : Fin M → Fin I → ℝ → ℝ)
    (m : Fin M) (t : ℝ) :
    observedTimeSignal s n v w m t = s m t + n m t + (∑ i : Fin I, w m i t) + v m t := by
  rfl

@[simp]
theorem observedTimeSignal_apply {M I : ℕ} (s n v : Fin M → ℝ → ℝ) (w : Fin M → Fin I → ℝ → ℝ)
    (m : Fin M) (t : ℝ) :
    observedTimeSignal s n v w m t = s m t + n m t + (∑ i : Fin I, w m i t) + v m t := by
  rfl

/-- STFT planar-wave signal decomposition across `M` sensors:
`∑_{j_s} s_{m,j_s} + ∑_{j_p} n_{m,j_p} + ∑_i w_{m,i} + v_m`. -/
def stftDecompSignal {M Js Jp I : ℕ} (s : Fin M → Fin Js → ℂ) (n : Fin M → Fin Jp → ℂ)
    (w : Fin M → Fin I → ℂ) (v : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ (∑ js : Fin Js, s m js) + (∑ jp : Fin Jp, n m jp) + (∑ i : Fin I, w m i) + v m

theorem stftDecompSignal_def {M Js Jp I : ℕ} (s : Fin M → Fin Js → ℂ) (n : Fin M → Fin Jp → ℂ)
    (w : Fin M → Fin I → ℂ) (v : Fin M → ℂ) (m : Fin M) :
    stftDecompSignal s n w v m =
      (∑ js : Fin Js, s m js) + (∑ jp : Fin Jp, n m jp) + (∑ i : Fin I, w m i) + v m := by
  rfl

@[simp]
theorem stftDecompSignal_apply {M Js Jp I : ℕ} (s : Fin M → Fin Js → ℂ) (n : Fin M → Fin Jp → ℂ)
    (w : Fin M → Fin I → ℂ) (v : Fin M → ℂ) (m : Fin M) :
    stftDecompSignal s n w v m =
      (∑ js : Fin Js, s m js) + (∑ jp : Fin Jp, n m jp) + (∑ i : Fin I, w m i) + v m := by
  rfl

/-- Contaminating reverberant and non-dominant signal vector `γ` collecting reflected desired
waves (`j_s ≥ 1`), reflected interfering waves (`j_p ≥ 1`), and background sources `w_{m,i}`. -/
def contaminatingSignal {M Js Jp I : ℕ} (s : Fin M → Fin (Js + 1) → ℂ)
    (n : Fin M → Fin (Jp + 1) → ℂ) (w : Fin M → Fin I → ℂ) : Fin M → ℂ :=
  fun m ↦ (∑ js : Fin Js, s m js.succ) + (∑ jp : Fin Jp, n m jp.succ) + (∑ i : Fin I, w m i)

theorem contaminatingSignal_def {M Js Jp I : ℕ} (s : Fin M → Fin (Js + 1) → ℂ)
    (n : Fin M → Fin (Jp + 1) → ℂ) (w : Fin M → Fin I → ℂ) (m : Fin M) :
    contaminatingSignal s n w m =
      (∑ js : Fin Js, s m js.succ) + (∑ jp : Fin Jp, n m jp.succ) + (∑ i : Fin I, w m i) := by
  rfl

@[simp]
theorem contaminatingSignal_apply {M Js Jp I : ℕ} (s : Fin M → Fin (Js + 1) → ℂ)
    (n : Fin M → Fin (Jp + 1) → ℂ) (w : Fin M → Fin I → ℂ) (m : Fin M) :
    contaminatingSignal s n w m =
      (∑ js : Fin Js, s m js.succ) + (∑ jp : Fin Jp, n m jp.succ) + (∑ i : Fin I, w m i) := by
  rfl

/-- Modeled global noise vector `η̃ = p₁ • b + γ + v`. -/
def modeledGlobalNoise {M : ℕ} (b γ v : Fin M → ℂ) (p₁ : ℂ) : Fin M → ℂ :=
  p₁ • b + γ + v

theorem modeledGlobalNoise_def {M : ℕ} (b γ v : Fin M → ℂ) (p₁ : ℂ) :
    modeledGlobalNoise b γ v p₁ = p₁ • b + γ + v := by
  rfl

@[simp]
theorem modeledGlobalNoise_apply {M : ℕ} (b γ v : Fin M → ℂ) (p₁ : ℂ) (m : Fin M) :
    modeledGlobalNoise b γ v p₁ m = p₁ * b m + γ m + v m := by
  rfl

/-- Modeled observed signal vector `ỹ = x₁ • d + η̃ = x₁ • d + p₁ • b + γ + v`. -/
def modeledObservedVec {M : ℕ} (d b γ v : Fin M → ℂ) (x₁ p₁ : ℂ) : Fin M → ℂ :=
  x₁ • d + modeledGlobalNoise b γ v p₁

theorem modeledObservedVec_def {M : ℕ} (d b γ v : Fin M → ℂ) (x₁ p₁ : ℂ) :
    modeledObservedVec d b γ v x₁ p₁ = x₁ • d + modeledGlobalNoise b γ v p₁ := by
  rfl

@[simp]
theorem modeledObservedVec_apply {M : ℕ} (d b γ v : Fin M → ℂ) (x₁ p₁ : ℂ) (m : Fin M) :
    modeledObservedVec d b γ v x₁ p₁ m = x₁ * d m + (p₁ * b m + γ m + v m) := by
  rfl

/-- Four-component expansion `modeledObservedVec d b γ v x₁ p₁ = x₁ • d + p₁ • b + γ + v`. -/
theorem modeledObservedVec_eq_add {M : ℕ} (d b γ v : Fin M → ℂ) (x₁ p₁ : ℂ) :
    modeledObservedVec d b γ v x₁ p₁ = x₁ • d + p₁ • b + γ + v := by
  ext m
  simp [add_assoc]

/-- Under the direct-path relative frequency response assumptions `s_{m,0} = x₁ d_m` and
`n_{m,0} = p₁ b_m`, the full planar-wave STFT decomposition reduces to `modeledObservedVec`. -/
theorem stftDecompSignal_eq_modeled {M Js Jp I : ℕ}
    (s : Fin M → Fin (Js + 1) → ℂ) (n : Fin M → Fin (Jp + 1) → ℂ) (w : Fin M → Fin I → ℂ)
    (v d b : Fin M → ℂ) (x₁ p₁ : ℂ)
    (hs : ∀ m, s m 0 = x₁ * d m) (hn : ∀ m, n m 0 = p₁ * b m) :
    stftDecompSignal s n w v = modeledObservedVec d b (contaminatingSignal s n w) v x₁ p₁ := by
  ext m
  simp only [stftDecompSignal_apply, modeledObservedVec_apply, contaminatingSignal_apply,
    Fin.sum_univ_succ, hs m, hn m]
  ring

/-! ### 3. Steering outer-product norms, empirical window covariances, and modeled NCM/CM -/

/-- Diagonal entries of `outerSelf (steeringVec arr α θ φ)` equal `1`. -/
theorem diag_outerSelf_steeringVec {M : ℕ} (arr : SensorArray M) (α θ φ : ℝ) (m : Fin M) :
    outerSelf (steeringVec arr α θ φ) m m = 1 := by
  rw [outerSelf_apply, mul_comm]
  exact star_mul_self_steeringVec_apply arr α θ φ m

/-- Trace of `outerSelf (steeringVec arr α θ φ)` equals `M`. -/
theorem trace_outerSelf_steeringVec {M : ℕ} (arr : SensorArray M) (α θ φ : ℝ) :
    (outerSelf (steeringVec arr α θ φ)).trace = (M : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [diag_outerSelf_steeringVec]
  simp

/-- Squared Frobenius norm of `outerSelf (steeringVec arr α θ φ)` equals `M ^ 2`. -/
theorem frobenius_norm_sq_outerSelf_steeringVec {M : ℕ} (arr : SensorArray M) (α θ φ : ℝ) :
    ‖outerSelf (steeringVec arr α θ φ)‖ ^ 2 = (M : ℝ) ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hterm : ∀ i j : Fin M,
      Complex.normSq (outerSelf (steeringVec arr α θ φ) i j) = 1 := fun i j ↦ by
    rw [outerSelf_apply, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      norm_steeringVec_apply, norm_steeringVec_apply]
    ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- Empirical second-moment matrix of a rank-one modulated plane wave `l ↦ z[l] • u` factors into
`((TauCeti.finiteMean ℝ (fun l ↦ Complex.normSq (z l)) : ℝ) : ℂ) • outerSelf u`. -/
theorem sampleSecondMoment_smul_vec {M L : ℕ} (z : Fin L → ℂ) (u : Fin M → ℂ) :
    TauCeti.sampleSecondMoment (fun l ↦ z l • u) =
      ((TauCeti.finiteMean ℝ (fun l ↦ Complex.normSq (z l)) : ℝ) : ℂ) • outerSelf u := by
  ext i j
  rw [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
    TauCeti.finiteMean_eq_inv_smul_sum, Matrix.smul_apply, outerSelf_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hzz : z l * star (z l) = (Complex.normSq (z l) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  rw [← hzz]
  ring

/-- Empirical second-moment matrix of `u + w` splits additively whenever the window cross-product
sum `∑_l u[l] w[l]ᴴ` vanishes. -/
theorem sampleSecondMoment_add_of_uncorrelated {M L : ℕ} (u w : Fin L → Fin M → ℂ)
    (huw : ∑ l : Fin L, Matrix.vecMulVec (u l) (star (w l)) = 0) :
    TauCeti.sampleSecondMoment (fun l ↦ u l + w l) =
      TauCeti.sampleSecondMoment u + TauCeti.sampleSecondMoment w := by
  have hwu : ∑ l : Fin L, Matrix.vecMulVec (w l) (star (u l)) = 0 := by
    ext i j
    have hji := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ star (A j i)) huw
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply,
      star_sum, star_mul', star_star, star_zero] at hji
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm] using hji
  have hsum : (∑ l : Fin L, Matrix.vecMulVec (u l + w l) (star (u l + w l))) =
      (∑ l : Fin L, Matrix.vecMulVec (u l) (star (u l))) +
        (∑ l : Fin L, Matrix.vecMulVec (w l) (star (w l))) := by
    have hexpand : ∀ l : Fin L, Matrix.vecMulVec (u l + w l) (star (u l + w l)) =
        Matrix.vecMulVec (u l) (star (u l)) + Matrix.vecMulVec (w l) (star (w l)) +
          Matrix.vecMulVec (u l) (star (w l)) + Matrix.vecMulVec (w l) (star (u l)) := by
      intro l
      ext i j
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply, Pi.star_apply, star_add]
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, huw, hwu, add_zero]
  rw [TauCeti.sampleSecondMoment_def, TauCeti.sampleSecondMoment_def,
    TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum,
    TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum, hsum, smul_add]

/-- Window-averaged covariance expansion for the modeled global noise
`η̃[l] = p₁[l] • b + γ[l] + v[l]`: under pairwise empirical uncorrelation across `l : Fin L` and
normalized covariance factorizations for `γ` and `v`, adding diagonal regularization `ε I` yields
`modeledNCMWith`. -/
theorem sampleSecondMoment_modeledGlobalNoise_add_reg {M L : ℕ}
    (b : Fin M → ℂ) (p₁ : Fin L → ℂ) (γ v : Fin L → Fin M → ℂ)
    (barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (σγ σv ε : ℝ)
    (hpγ : ∑ l : Fin L, Matrix.vecMulVec (p₁ l • b) (star (γ l)) = 0)
    (hpv : ∑ l : Fin L, Matrix.vecMulVec (p₁ l • b) (star (v l)) = 0)
    (hγv : ∑ l : Fin L, Matrix.vecMulVec (γ l) (star (v l)) = 0)
    (hγ : TauCeti.sampleSecondMoment γ = (σγ : ℂ) • barRγ)
    (hv : TauCeti.sampleSecondMoment v = (σv : ℂ) • barRv) :
    TauCeti.sampleSecondMoment (fun l ↦ modeledGlobalNoise b (γ l) (v l) (p₁ l)) +
        (ε : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
      modeledNCMWith (outerSelf b) barRγ barRv
        (TauCeti.finiteMean ℝ (fun l ↦ Complex.normSq (p₁ l))) σγ σv ε := by
  have hpγ_v : ∑ l : Fin L, Matrix.vecMulVec (p₁ l • b + γ l) (star (v l)) = 0 := by
    have hadd : ∀ l : Fin L, Matrix.vecMulVec (p₁ l • b + γ l) (star (v l)) =
        Matrix.vecMulVec (p₁ l • b) (star (v l)) + Matrix.vecMulVec (γ l) (star (v l)) := by
      intro l
      ext i j
      simp [Matrix.vecMulVec_apply, add_mul, mul_assoc]
    simp_rw [hadd, Finset.sum_add_distrib, hpv, hγv, add_zero]
  have h1 : TauCeti.sampleSecondMoment (fun l ↦ modeledGlobalNoise b (γ l) (v l) (p₁ l)) =
      TauCeti.sampleSecondMoment (fun l ↦ p₁ l • b + γ l) + TauCeti.sampleSecondMoment v := by
    simp_rw [modeledGlobalNoise_def]
    exact sampleSecondMoment_add_of_uncorrelated (fun l ↦ p₁ l • b + γ l) v hpγ_v
  have h2 : TauCeti.sampleSecondMoment (fun l ↦ p₁ l • b + γ l) =
      TauCeti.sampleSecondMoment (fun l ↦ p₁ l • b) + TauCeti.sampleSecondMoment γ :=
    sampleSecondMoment_add_of_uncorrelated (fun l ↦ p₁ l • b) γ hpγ
  rw [h1, h2, sampleSecondMoment_smul_vec, hγ, hv, modeledNCMWith_def]

/-- Window-averaged covariance expansion for the modeled observed signal
`ỹ[l] = x₁[l] • d + η̃[l]`: under empirical uncorrelation across `l : Fin L`, adding diagonal
regularization `ε I` yields `modeledCMWith`. -/
theorem sampleSecondMoment_modeledObservedVec_add_reg {M L : ℕ}
    (d b : Fin M → ℂ) (x₁ p₁ : Fin L → ℂ) (γ v : Fin L → Fin M → ℂ)
    (barRγ barRv : Matrix (Fin M) (Fin M) ℂ) (σγ σv ε : ℝ)
    (hxη : ∑ l : Fin L,
      Matrix.vecMulVec (x₁ l • d) (star (modeledGlobalNoise b (γ l) (v l) (p₁ l))) = 0)
    (hpγ : ∑ l : Fin L, Matrix.vecMulVec (p₁ l • b) (star (γ l)) = 0)
    (hpv : ∑ l : Fin L, Matrix.vecMulVec (p₁ l • b) (star (v l)) = 0)
    (hγv : ∑ l : Fin L, Matrix.vecMulVec (γ l) (star (v l)) = 0)
    (hγ : TauCeti.sampleSecondMoment γ = (σγ : ℂ) • barRγ)
    (hv : TauCeti.sampleSecondMoment v = (σv : ℂ) • barRv) :
    TauCeti.sampleSecondMoment (fun l ↦ modeledObservedVec d b (γ l) (v l) (x₁ l) (p₁ l)) +
        (ε : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
      modeledCMWith (outerSelf d) (outerSelf b) barRγ barRv
        (TauCeti.finiteMean ℝ (fun l ↦ Complex.normSq (x₁ l)))
        (TauCeti.finiteMean ℝ (fun l ↦ Complex.normSq (p₁ l))) σγ σv ε := by
  have hx : TauCeti.sampleSecondMoment (fun l ↦ modeledObservedVec d b (γ l) (v l) (x₁ l) (p₁ l)) =
      TauCeti.sampleSecondMoment (fun l ↦ x₁ l • d) +
        TauCeti.sampleSecondMoment (fun l ↦ modeledGlobalNoise b (γ l) (v l) (p₁ l)) := by
    simp_rw [modeledObservedVec_def]
    exact sampleSecondMoment_add_of_uncorrelated
      (fun l ↦ x₁ l • d) (fun l ↦ modeledGlobalNoise b (γ l) (v l) (p₁ l)) hxη
  rw [hx, add_assoc, sampleSecondMoment_smul_vec,
    sampleSecondMoment_modeledGlobalNoise_add_reg b p₁ γ v barRγ barRv σγ σv ε hpγ hpv hγv hγ hv,
    modeledCMWith_def]

/-- Under nonnegative variances, nonnegative regularization `ε`, and positive-semidefinite
component matrices, `modeledNCMWith` is positive semidefinite. -/
theorem posSemidef_modeledNCMWith {M : ℕ} {barRp barRγ barRv : Matrix (Fin M) (Fin M) ℂ}
    (hp : barRp.PosSemidef) (hγ : barRγ.PosSemidef) (hv : barRv.PosSemidef)
    {σp σγ σv ε : ℝ} (hσp : 0 ≤ σp) (hσγ : 0 ≤ σγ) (hσv : 0 ≤ σv) (hε : 0 ≤ ε) :
    (modeledNCMWith barRp barRγ barRv σp σγ σv ε).PosSemidef := by
  rw [modeledNCMWith_def]
  exact (((hp.smul (Complex.zero_le_real.mpr hσp)).add
    (hγ.smul (Complex.zero_le_real.mpr hσγ))).add
    (hv.smul (Complex.zero_le_real.mpr hσv))).add
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hε))

/-- Under nonnegative variances and nonnegative regularization `ε`, `modeledNCM` is positive
semidefinite. -/
theorem posSemidef_modeledNCM {M : ℕ} {barRp barRγ : Matrix (Fin M) (Fin M) ℂ}
    (hp : barRp.PosSemidef) (hγ : barRγ.PosSemidef)
    {σp σγ σv ε : ℝ} (hσp : 0 ≤ σp) (hσγ : 0 ≤ σγ) (hσv : 0 ≤ σv) (hε : 0 ≤ ε) :
    (modeledNCM barRp barRγ σp σγ σv ε).PosSemidef := by
  rw [modeledNCM_def]
  exact posSemidef_modeledNCMWith hp hγ Matrix.PosSemidef.one hσp hσγ hσv hε

/-- Under nonnegative variances, `0 < ε`, and positive-semidefinite component matrices,
`modeledNCM` is strictly positive definite (and hence invertible). -/
theorem posDef_modeledNCM {M : ℕ} {barRp barRγ : Matrix (Fin M) (Fin M) ℂ}
    (hp : barRp.PosSemidef) (hγ : barRγ.PosSemidef)
    {σp σγ σv ε : ℝ} (hσp : 0 ≤ σp) (hσγ : 0 ≤ σγ) (hσv : 0 ≤ σv) (hε : 0 < ε) :
    (modeledNCM barRp barRγ σp σγ σv ε).PosDef := by
  rw [modeledNCM_def, modeledNCMWith_def]
  have hcore : ((σp : ℂ) • barRp + (σγ : ℂ) • barRγ +
      (σv : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    ((hp.smul (Complex.zero_le_real.mpr hσp)).add
      (hγ.smul (Complex.zero_le_real.mpr hσγ))).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hσv))
  exact Matrix.PosDef.posSemidef_add hcore
    (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hε))

/-- Under nonnegative variances and `0 < ε`, `modeledCM` is strictly positive definite. -/
theorem posDef_modeledCM {M : ℕ} {barRx barRp barRγ : Matrix (Fin M) (Fin M) ℂ}
    (hx : barRx.PosSemidef) (hp : barRp.PosSemidef) (hγ : barRγ.PosSemidef)
    {σx σp σγ σv ε : ℝ} (hσx : 0 ≤ σx) (hσp : 0 ≤ σp) (hσγ : 0 ≤ σγ) (hσv : 0 ≤ σv)
    (hε : 0 < ε) :
    (modeledCM barRx barRp barRγ σx σp σγ σv ε).PosDef := by
  rw [modeledCM_def]
  exact Matrix.PosDef.posSemidef_add (hx.smul (Complex.zero_le_real.mpr hσx))
    (posDef_modeledNCM hp hγ hσp hσγ hσv hε)

/-- Physical non-planar 3D sensor-array counterexample satisfying the reference-origin convention
`arr.sensors 0 = ⟨0, 0, 0⟩`, nonnegative radii, positive inter-sensor distance `0 < r_rel`, and
positive physical bin wavenumber `α = waveNumberBin k f₀ K c > 0` (`0 < k < K`, `0 < f₀`, `0 < c`):
when sensor elevations and arrival elevations are both nonzero, the relative spherical phase
`exp (-i α r_rel cos(θ - ψ_rel) cos(φ - λ_rel))` disagrees with `outerSelf (steeringVec arr α θ φ)`
and fails to conjugate under `(r_rel, ψ_rel + π, -λ_rel)`. -/
theorem exists_nonPlanar_relSteering_ne :
    ∃ (arr : SensorArray 2) (k K : ℕ) (f₀ c α θ φ r_rel ψ_rel lam_rel : ℝ),
      arr.sensors 0 = ⟨0, 0, 0⟩ ∧
      (∀ m : Fin 2, 0 ≤ (arr.sensors m).radius) ∧
      0 < k ∧ k < K ∧ 0 < f₀ ∧ 0 < K ∧ 0 < c ∧
      α = waveNumberBin k f₀ K c ∧ 0 < α ∧ 0 < r_rel ∧
      arr.euclideanPos 0 - arr.euclideanPos 1 =
        (⟨r_rel, ψ_rel, lam_rel⟩ : SphericalCoord).toEuclideanPos ∧
      outerSelf (steeringVec arr α θ φ) 0 1 ≠
        Complex.exp (-((α * r_rel * Real.cos (θ - ψ_rel) *
          Real.cos (φ - lam_rel) : ℝ) : ℂ) * Complex.I) ∧
      Complex.exp (-((α * r_rel * Real.cos (θ - (ψ_rel + Real.pi)) *
          Real.cos (φ - (-lam_rel)) : ℝ) : ℂ) * Complex.I) ≠
        star (Complex.exp (-((α * r_rel * Real.cos (θ - ψ_rel) *
          Real.cos (φ - lam_rel) : ℝ) : ℂ) * Complex.I)) := by
  let arr : SensorArray 2 := ⟨![⟨0, 0, 0⟩, ⟨1, 0, Real.pi / 4⟩]⟩
  have hα : waveNumberBin 1 343 4 343 = Real.pi / 2 := by
    rw [waveNumberBin_def]; norm_num; ring
  refine ⟨arr, 1, 4, 343, 343, Real.pi / 2, 0, Real.pi / 4, 1, Real.pi, -(Real.pi / 4),
    rfl, fun m ↦ by fin_cases m <;> norm_num [arr], by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hα.symm, by positivity, zero_lt_one, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [SensorArray.euclideanPos_def, SphericalCoord.toEuclideanPos_def, arr]
  · have hlhs : outerSelf (steeringVec arr (Real.pi / 2) 0 (Real.pi / 4)) 0 1 = Complex.I := by
      simp only [outerSelf_apply, steeringVec_def, arr, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero,
        one_mul, sub_self, Real.cos_zero, mul_one, neg_mul, Complex.star_def, ← Complex.exp_conj,
        map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
      rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hrhs : Complex.exp (-((Real.pi / 2 * 1 * Real.cos (0 - Real.pi) *
          Real.cos (Real.pi / 4 - -(Real.pi / 4)) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      simp
    rw [hlhs, hrhs]
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  · have hlhs : Complex.exp (-((Real.pi / 2 * 1 * Real.cos (0 - (Real.pi + Real.pi)) *
          Real.cos (Real.pi / 4 - - -(Real.pi / 4)) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [show (0 - (Real.pi + Real.pi) : ℝ) = -(2 * Real.pi) by ring, Real.cos_neg,
        Real.cos_two_pi, show (Real.pi / 4 - - -(Real.pi / 4) : ℝ) = 0 by ring, Real.cos_zero]
      simp only [mul_one, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg,
        Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hrhs : star (Complex.exp (-((Real.pi / 2 * 1 * Real.cos (0 - Real.pi) *
          Real.cos (Real.pi / 4 - -(Real.pi / 4)) : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [show Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      simp
    rw [hlhs, hrhs]
    intro h
    have him := congrArg Complex.im h
    norm_num at him

end Papers.arxiv_2511_10639
