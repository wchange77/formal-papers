module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyu Li, Xin Sun, Tianwei Hou, Anna Li,
   Yuanwei Liu, Arumugam Nallanathan, "Rate Maximization for Multi-Waveguide PASS: A
   Hierarchical User Scheduling and Joint Optimization Framework", arXiv:2605.29627 (v1),
   https://arxiv.org/abs/2605.29627v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multi-Waveguide PASS Physical & Channel Model

This module formalizes the three-dimensional geometric layout, spherical-wave line-of-sight
channel model, dissipative dielectric waveguide propagation model, and coupled-mode directional
coupler model for multi-waveguide pinching-antenna systems (PASS).

## Main declarations
- `PassGeometry`: Geometric, electromagnetic, and deployment parameters of a multi-waveguide PASS.
- `feedPoint`, `userPos`, `paPos`, `userPaDist`, `userWaveguideDist`: 3D coordinates and
  Euclidean distances for feed points, users, pinching antennas (PAs), and waveguide segments.
- `losChannelVec`: Spherical-wave line-of-sight channel vector between a waveguide's PAs and a user.
- `propConst`, `attenuationConst`, `phaseConst`, `highFreqAtten`, `highFreqPhase`: Complex
  propagation constant, dielectric attenuation constant, phase constant, and high-frequency limits.
- `coupledModeCg`, `coupledModeCp`, `coupledMode_ivp_unique`: General coupled-mode solution for
  waveguide and PA mode amplitudes and uniqueness of the associated initial-value problem.
- `erratum1_literal_eq9b_counterexample`: Counterexample showing the sign error in the exponential
  factor of the second coupled-mode differential equation in the source preprint.
- `paOpenEndField`, `residualWaveguideField`: Radiated field at the open end of a PA and residual
  field remaining in the dielectric waveguide after coupling.

## Source correspondence
Formalizes Sections II-A and II-B of Guangyu Li, Xin Sun, Tianwei Hou, Anna Li, Yuanwei Liu, and
Arumugam Nallanathan, *Rate Maximization for Multi-Waveguide PASS: A Hierarchical User Scheduling
and Joint Optimization Framework* (`arXiv:2605.29627v1`).
-/

@[expose] public section

namespace Papers.arxiv_2605_29627

/-! ### Geometric and Physical System Parameters -/

/-- Geometric, deployment, and electromagnetic parameters of a multi-waveguide pinching-antenna
system (PASS). -/
@[ext]
structure PassGeometry where
  /-- Number of dielectric waveguides `M`. -/
  M : ℕ
  /-- Number of pinching antennas (PAs) per waveguide `N`. -/
  N : ℕ
  /-- Number of users paired per waveguide (and TDMA time slots) `T`. -/
  T : ℕ
  /-- Positivity of the waveguide count `M`. -/
  hM : 0 < M
  /-- Positivity of the PA count per waveguide `N`. -/
  hN : 0 < N
  /-- Positivity of the per-waveguide user count `T`. -/
  hT : 0 < T
  /-- Rectangular service region extent `d₁` along the `x`-axis (meters). -/
  d1 : ℝ
  /-- Rectangular service region extent `d₂` along the `y`-axis (meters). -/
  d2 : ℝ
  /-- Elevation height `h` of the dielectric waveguides above the `x`-`y` plane (meters). -/
  h : ℝ
  /-- Uniform inter-waveguide spacing `D_{\mathrm{wg}}` along the `y`-axis (meters). -/
  Dwg : ℝ
  /-- Length `D` of each dielectric waveguide along the `x`-axis (meters). -/
  D : ℝ
  /-- Positivity of `d₁`. -/
  hd1 : 0 < d1
  /-- Positivity of `d₂`. -/
  hd2 : 0 < d2
  /-- Positivity of waveguide height `h`. -/
  hh : 0 < h
  /-- Positivity of inter-waveguide spacing `D_{\mathrm{wg}}`. -/
  hDwg : 0 < Dwg
  /-- Positivity of waveguide length `D`. -/
  hD : 0 < D
  /-- Coupling length `L_{m,n}` of the `(m, n)`-th PA (meters). -/
  paLength : Fin M → Fin N → ℝ
  /-- Positivity of every PA coupling length `L_{m,n}`. -/
  hpaLength : ∀ m n, 0 < paLength m n
  /-- Carrier frequency `f` (Hz). -/
  freq : ℝ
  /-- Positivity of carrier frequency `f`. -/
  hfreq : 0 < freq
  /-- Speed of light `c` in free space (m/s). -/
  cLight : ℝ
  /-- Positivity of speed of light `c`. -/
  hcLight : 0 < cLight
  /-- Relative permittivity `\varepsilon_c` of the dielectric waveguide. -/
  epsC : ℝ
  /-- Positivity of relative permittivity `\varepsilon_c`. -/
  hepsC : 0 < epsC
  /-- Dielectric loss tangent `\tan \delta` of the waveguide material. -/
  tanDelta : ℝ
  /-- Nonnegativity of dielectric loss tangent `\tan \delta`. -/
  htanDelta : 0 ≤ tanDelta
  /-- Mode coupling coefficient `\chi` of the directional coupler. -/
  chi : ℝ

namespace PassGeometry

/-- Total number of served users `K = T \cdot M`. -/
def numUsers (g : PassGeometry) : ℕ := g.T * g.M

@[simp]
theorem numUsers_def (g : PassGeometry) : g.numUsers = g.T * g.M := rfl

/-- Free-space carrier wavelength `\lambda_0 = c / f`. -/
noncomputable def wavelength (g : PassGeometry) : ℝ := g.cLight / g.freq

@[simp]
theorem wavelength_def (g : PassGeometry) : g.wavelength = g.cLight / g.freq := rfl

/-- Free-space path-loss constant `\eta = c / (4 \pi f)`. -/
noncomputable def pathLossConst (g : PassGeometry) : ℝ := g.cLight / (4 * Real.pi * g.freq)

@[simp]
theorem pathLossConst_def (g : PassGeometry) :
    g.pathLossConst = g.cLight / (4 * Real.pi * g.freq) := rfl

/-- Lateral `y`-coordinate `((2(m + 1) - 1) D_{\mathrm{wg}}) / 2` of the `m`-th waveguide
(for `0`-indexed `m : Fin g.M`). -/
noncomputable def waveguideY (g : PassGeometry) (m : Fin g.M) : ℝ :=
  ((2 * ((m : ℝ) + 1) - 1) * g.Dwg) / 2

@[simp]
theorem waveguideY_def (g : PassGeometry) (m : Fin g.M) :
    g.waveguideY m = ((2 * ((m : ℝ) + 1) - 1) * g.Dwg) / 2 := rfl

/-- Positivity of the free-space wavelength `\lambda_0`. -/
theorem wavelength_pos (g : PassGeometry) : 0 < g.wavelength :=
  div_pos g.hcLight g.hfreq

/-- Positivity of the free-space path-loss constant `\eta`. -/
theorem pathLossConst_pos (g : PassGeometry) : 0 < g.pathLossConst :=
  div_pos g.hcLight (mul_pos (mul_pos (by norm_num) Real.pi_pos) g.hfreq)

/-- Positivity of the total user count `K = T \cdot M`. -/
theorem numUsers_pos (g : PassGeometry) : 0 < g.numUsers :=
  Nat.mul_pos g.hT g.hM

end PassGeometry

export PassGeometry (numUsers numUsers_def wavelength wavelength_def pathLossConst
  pathLossConst_def waveguideY waveguideY_def wavelength_pos pathLossConst_pos numUsers_pos)

/-- Canonical non-degenerate multi-waveguide PASS configuration from the simulation setup
(`M = 3` waveguides, `N = 5` PAs per waveguide, `T = 3` users per waveguide, `f = 28` GHz). -/
def benchmarkPassGeometry : PassGeometry where
  M := 3
  N := 5
  T := 3
  hM := by norm_num
  hN := by norm_num
  hT := by norm_num
  d1 := 10
  d2 := 30
  h := 3
  Dwg := 10
  D := 10
  hd1 := by norm_num
  hd2 := by norm_num
  hh := by norm_num
  hDwg := by norm_num
  hD := by norm_num
  paLength := fun _ _ => 0.05
  hpaLength := fun _ _ => by norm_num
  freq := 28e9
  hfreq := by norm_num
  cLight := 3e8
  hcLight := by norm_num
  epsC := 2.08
  hepsC := by norm_num
  tanDelta := 0.0004
  htanDelta := by norm_num
  chi := 1

/-! ### 3D Euclidean Geometry and Line-of-Sight Channel Model -/

/-- Three-dimensional position `[0, y_m, h]` of the BS feed point of the `m`-th waveguide. -/
noncomputable def feedPoint (g : PassGeometry) (m : Fin g.M) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, g.waveguideY m, g.h]

/-- Three-dimensional position `[x_u, y_u, 0]` of a ground user on the `x`-`y` plane. -/
noncomputable def userPos (x_u y_u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x_u, y_u, 0]

/-- Three-dimensional position `[x_{m,n}, y_m, h]` of the right endpoint of a PA on the
`m`-th waveguide. -/
noncomputable def paPos (g : PassGeometry) (m : Fin g.M) (x_mn : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x_mn, g.waveguideY m, g.h]

/-- Left endpoint `r_{m,n} = x_{m,n} - L_{m,n}` of a PA along the waveguide. -/
def paLeftEndpoint (x_mn L_mn : ℝ) : ℝ := x_mn - L_mn

@[simp]
theorem paLeftEndpoint_def (x_mn L_mn : ℝ) : paLeftEndpoint x_mn L_mn = x_mn - L_mn := rfl

/-- Relation `r_{m,n} + L_{m,n} = x_{m,n}` between left endpoint, coupling length, and right
endpoint of a PA. -/
theorem paLeftEndpoint_add_length (x_mn L_mn : ℝ) :
    paLeftEndpoint x_mn L_mn + L_mn = x_mn := by
  simp [sub_add_cancel]

/-- Three-dimensional Euclidean distance between user `(x_u, y_u, 0)` and a PA at
`x_{m,n}` on the `m`-th waveguide. -/
noncomputable def userPaDist (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M) (x_mn : ℝ) : ℝ :=
  dist (userPos x_u y_u) (paPos g m x_mn)

/-- Minimum Euclidean distance from user `(x_u, y_u, 0)` to the `m`-th dielectric waveguide
segment `[0, D] \times \{y_m\} \times \{h\}`. -/
noncomputable def userWaveguideDist (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M) : ℝ :=
  Real.sqrt ((max 0 (max (-x_u) (x_u - g.D))) ^ 2 + (y_u - g.waveguideY m) ^ 2 + g.h ^ 2)

/-- Definitional unfolding of `userWaveguideDist`. -/
theorem userWaveguideDist_def (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M) :
    userWaveguideDist g x_u y_u m =
      Real.sqrt ((max 0 (max (-x_u) (x_u - g.D))) ^ 2 + (y_u - g.waveguideY m) ^ 2 + g.h ^ 2) :=
  rfl

/-- Closed-form Euclidean distance formula between user `(x_u, y_u, 0)` and a PA at
`x_{m,n}` on the `m`-th waveguide. -/
theorem userPaDist_eq_sqrt (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M) (x_mn : ℝ) :
    userPaDist g x_u y_u m x_mn =
      Real.sqrt ((x_u - x_mn) ^ 2 + (y_u - g.waveguideY m) ^ 2 + g.h ^ 2) := by
  unfold userPaDist userPos paPos
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

/-- The waveguide height `h` lower-bounds every user-to-PA Euclidean distance. -/
theorem h_le_userPaDist (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M) (x_mn : ℝ) :
    g.h ≤ userPaDist g x_u y_u m x_mn := by
  rw [userPaDist_eq_sqrt]
  have hsq : g.h ^ 2 ≤ (x_u - x_mn) ^ 2 + (y_u - g.waveguideY m) ^ 2 + g.h ^ 2 := by
    nlinarith [sq_nonneg (x_u - x_mn), sq_nonneg (y_u - g.waveguideY m)]
  calc
    g.h = Real.sqrt (g.h ^ 2) := (Real.sqrt_sq g.hh.le).symm
    _ ≤ Real.sqrt ((x_u - x_mn) ^ 2 + (y_u - g.waveguideY m) ^ 2 + g.h ^ 2) :=
      Real.sqrt_le_sqrt hsq

/-- Every user-to-PA Euclidean distance is strictly positive. -/
theorem userPaDist_pos (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M) (x_mn : ℝ) :
    0 < userPaDist g x_u y_u m x_mn :=
  lt_of_lt_of_le g.hh (h_le_userPaDist g x_u y_u m x_mn)

/-- The user-to-waveguide segment distance lower-bounds the user-to-PA distance for any PA
positioned on `[0, D]`. -/
theorem userWaveguideDist_le_userPaDist (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M)
    {x_mn : ℝ} (hx : x_mn ∈ Set.Icc 0 g.D) :
    userWaveguideDist g x_u y_u m ≤ userPaDist g x_u y_u m x_mn := by
  rw [userWaveguideDist, userPaDist_eq_sqrt]
  apply Real.sqrt_le_sqrt
  have hx0 : 0 ≤ x_mn := hx.1
  have hxD : x_mn ≤ g.D := hx.2
  have hseg : (max 0 (max (-x_u) (x_u - g.D))) ^ 2 ≤ (x_u - x_mn) ^ 2 := by
    rcases le_total x_u 0 with hle0 | hge0
    · have h1 : -x_u ≥ 0 := neg_nonneg.mpr hle0
      have h2 : x_u - g.D ≤ -x_u := by linarith [g.hD]
      rw [max_eq_left h2, max_eq_right h1]
      nlinarith
    · rcases le_total x_u g.D with hleD | hgeD
      · have h1 : -x_u ≤ 0 := neg_nonpos.mpr hge0
        have h2 : x_u - g.D ≤ 0 := sub_nonpos.mpr hleD
        rw [max_eq_left (max_le h1 h2)]
        nlinarith [sq_nonneg (x_u - x_mn)]
      · have h1 : 0 ≤ x_u - g.D := sub_nonneg.mpr hgeD
        have h2 : -x_u ≤ x_u - g.D := by linarith [g.hD]
        rw [max_eq_right h2, max_eq_right h1]
        nlinarith
  linarith

/-- The minimum distance `userWaveguideDist` is attained at the clamped `x`-coordinate
`\min(D, \max(0, x_u)) \in [0, D]` along the waveguide. -/
theorem exists_paPos_dist_eq_userWaveguideDist (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M) :
    ∃ x_mn ∈ Set.Icc 0 g.D, userPaDist g x_u y_u m x_mn = userWaveguideDist g x_u y_u m := by
  refine ⟨min g.D (max 0 x_u), ⟨le_min g.hD.le (le_max_left 0 x_u), min_le_left _ _⟩, ?_⟩
  rw [userPaDist_eq_sqrt, userWaveguideDist]
  congr 2
  rcases le_total x_u 0 with hle0 | hge0
  · have hmax0 : max 0 x_u = 0 := max_eq_left hle0
    have hmin : min g.D 0 = 0 := min_eq_right g.hD.le
    have h1 : 0 ≤ -x_u := neg_nonneg.mpr hle0
    have h2 : x_u - g.D ≤ -x_u := by linarith [g.hD]
    rw [hmax0, hmin, max_eq_left h2, max_eq_right h1]
    ring
  · rcases le_total x_u g.D with hleD | hgeD
    · have hmax0 : max 0 x_u = x_u := max_eq_right hge0
      have hmin : min g.D x_u = x_u := min_eq_right hleD
      have h1 : -x_u ≤ 0 := neg_nonpos.mpr hge0
      have h2 : x_u - g.D ≤ 0 := sub_nonpos.mpr hleD
      rw [hmax0, hmin, max_eq_left (max_le h1 h2)]
      ring
    · have hmax0 : max 0 x_u = x_u := max_eq_right hge0
      have hmin : min g.D x_u = g.D := min_eq_left hgeD
      have h1 : 0 ≤ x_u - g.D := sub_nonneg.mpr hgeD
      have h2 : -x_u ≤ x_u - g.D := by linarith [g.hD]
      rw [hmax0, hmin, max_eq_right h2, max_eq_right h1]

/-- Spherical-wave line-of-sight channel vector between all PAs on the `m`-th waveguide
(with right-endpoint `x`-coordinates `x_m`) and user `(x_u, y_u, 0)`. -/
noncomputable def losChannelVec (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M)
    (x_m : Fin g.N → ℝ) : Fin g.N → ℂ :=
  fun n =>
    ((g.pathLossConst / userPaDist g x_u y_u m (x_m n) : ℝ) : ℂ) *
      Complex.exp
        (-Complex.I * ((2 * Real.pi / g.wavelength : ℝ) : ℂ) *
          (userPaDist g x_u y_u m (x_m n) : ℂ))

@[simp]
theorem losChannelVec_apply (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M)
    (x_m : Fin g.N → ℝ) (n : Fin g.N) :
    losChannelVec g x_u y_u m x_m n =
      ((g.pathLossConst / userPaDist g x_u y_u m (x_m n) : ℝ) : ℂ) *
        Complex.exp
          (-Complex.I * ((2 * Real.pi / g.wavelength : ℝ) : ℂ) *
            (userPaDist g x_u y_u m (x_m n) : ℂ)) := rfl

/-- Squared magnitude of each entry of the line-of-sight channel vector equals
`\eta^2 / d_{k,m,n}^2`. -/
theorem normSq_losChannelVec_entry (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M)
    (x_m : Fin g.N → ℝ) (n : Fin g.N) :
    ‖losChannelVec g x_u y_u m x_m n‖ ^ 2 =
      g.pathLossConst ^ 2 / userPaDist g x_u y_u m (x_m n) ^ 2 := by
  rw [losChannelVec_apply, norm_mul]
  set d := userPaDist g x_u y_u m (x_m n)
  have hexp :
      ‖Complex.exp (-Complex.I * ((2 * Real.pi / g.wavelength : ℝ) : ℂ) * (d : ℂ))‖ = 1 := by
    have harg :
        -Complex.I * ((2 * Real.pi / g.wavelength : ℝ) : ℂ) * (d : ℂ) =
          (((-(2 * Real.pi / g.wavelength * d) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]

/-- Total squared channel norm `\sum_n \|h_{m,k,n}\|^2` across all PAs on waveguide `m`
is strictly positive. -/
theorem sum_normSq_losChannelVec_pos (g : PassGeometry) (x_u y_u : ℝ) (m : Fin g.M)
    (x_m : Fin g.N → ℝ) :
    0 < ∑ n : Fin g.N, ‖losChannelVec g x_u y_u m x_m n‖ ^ 2 := by
  have hne : (Finset.univ : Finset (Fin g.N)).Nonempty := ⟨⟨0, g.hN⟩, Finset.mem_univ _⟩
  apply Finset.sum_pos _ hne
  intro n _
  rw [normSq_losChannelVec_entry]
  exact div_pos (sq_pos_of_pos g.pathLossConst_pos) (sq_pos_of_pos (userPaDist_pos g x_u y_u m _))

/-! ### Waveguide Propagation and Coupled-Mode Theory -/

/-- Complex waveguide propagation constant `\gamma_g = \alpha_g + j \beta_g`. -/
def propConst (α β : ℝ) : ℂ := ⟨α, β⟩

@[simp]
theorem propConst_def (α β : ℝ) : propConst α β = ⟨α, β⟩ := rfl

/-- Dielectric attenuation constant
`\alpha_g = \kappa^2 \tan\delta / (2 \sqrt{\kappa^2 - \kappa_c^2})`. -/
noncomputable def attenuationConst (κ κ_c tanδ : ℝ) : ℝ :=
  κ ^ 2 * tanδ / (2 * Real.sqrt (κ ^ 2 - κ_c ^ 2))

@[simp]
theorem attenuationConst_def (κ κ_c tanδ : ℝ) :
    attenuationConst κ κ_c tanδ = κ ^ 2 * tanδ / (2 * Real.sqrt (κ ^ 2 - κ_c ^ 2)) := rfl

/-- Waveguide phase constant `\beta_g = \sqrt{\kappa^2 - \kappa_c^2}`. -/
noncomputable def phaseConst (κ κ_c : ℝ) : ℝ :=
  Real.sqrt (κ ^ 2 - κ_c ^ 2)

@[simp]
theorem phaseConst_def (κ κ_c : ℝ) : phaseConst κ κ_c = Real.sqrt (κ ^ 2 - κ_c ^ 2) := rfl

/-- High-frequency asymptotic attenuation constant
`\pi \sqrt{\varepsilon_c} \tan\delta / \lambda_0`. -/
noncomputable def PassGeometry.highFreqAtten (g : PassGeometry) : ℝ :=
  Real.pi * Real.sqrt g.epsC * g.tanDelta / g.wavelength

@[simp]
theorem PassGeometry.highFreqAtten_def (g : PassGeometry) :
    g.highFreqAtten = Real.pi * Real.sqrt g.epsC * g.tanDelta / g.wavelength := rfl

/-- High-frequency asymptotic phase constant `2 \pi \sqrt{\varepsilon_c} / \lambda_0`. -/
noncomputable def PassGeometry.highFreqPhase (g : PassGeometry) : ℝ :=
  2 * Real.pi * Real.sqrt g.epsC / g.wavelength

@[simp]
theorem PassGeometry.highFreqPhase_def (g : PassGeometry) :
    g.highFreqPhase = 2 * Real.pi * Real.sqrt g.epsC / g.wavelength := rfl

export PassGeometry (highFreqAtten highFreqAtten_def highFreqPhase highFreqPhase_def)

/-- In the lossless regime (`\tan\delta = 0`), the purely imaginary propagation constant
`j \beta_g` satisfies `(j \beta_g)^2 = \kappa_c^2 - \kappa^2` for `0 \le \kappa_c \le \kappa`. -/
theorem lossless_propConst_sq {κ κ_c : ℝ} (hκc : 0 ≤ κ_c) (hκ : κ_c ≤ κ) :
    (Complex.I * (phaseConst κ κ_c : ℂ)) ^ 2 = (κ_c : ℂ) ^ 2 - (κ : ℂ) ^ 2 := by
  have hsq : κ_c ^ 2 ≤ κ ^ 2 := by nlinarith
  have hreal : (phaseConst κ κ_c) ^ 2 = κ ^ 2 - κ_c ^ 2 := by
    rw [phaseConst_def, Real.sq_sqrt (sub_nonneg.mpr hsq)]
  calc
    (Complex.I * (phaseConst κ κ_c : ℂ)) ^ 2
        = Complex.I ^ 2 * ((phaseConst κ κ_c : ℝ) : ℂ) ^ 2 := by ring
    _ = (-1 : ℂ) * (((phaseConst κ κ_c) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.I_sq]
        push_cast
        ring
    _ = (-1 : ℂ) * ((κ ^ 2 - κ_c ^ 2 : ℝ) : ℂ) := by rw [hreal]
    _ = (κ_c : ℂ) ^ 2 - (κ : ℂ) ^ 2 := by
        push_cast
        ring

/-- High-frequency limit (`\kappa_c \to 0` for `\kappa > 0`): the phase constant converges to
`\kappa` and the attenuation constant converges to `\kappa \tan\delta / 2`. -/
theorem highFreq_limit {κ : ℝ} (hκ : 0 < κ) (tanδ : ℝ) :
    Filter.Tendsto (fun κ_c => phaseConst κ κ_c) (nhds 0) (nhds κ) ∧
    Filter.Tendsto (fun κ_c => attenuationConst κ κ_c tanδ) (nhds 0)
      (nhds (κ * tanδ / 2)) := by
  have hinner :
      Filter.Tendsto (fun κ_c : ℝ => κ ^ 2 - κ_c ^ 2) (nhds 0) (nhds (κ ^ 2)) := by
    have h0 : Filter.Tendsto (fun κ_c : ℝ => κ ^ 2 - κ_c ^ 2) (nhds 0) (nhds (κ ^ 2 - 0 ^ 2)) :=
      tendsto_const_nhds.sub (continuous_id.pow 2).continuousAt
    simpa using h0
  have hphase : Filter.Tendsto (fun κ_c => phaseConst κ κ_c) (nhds 0) (nhds κ) := by
    have hsqrt :
        Filter.Tendsto (fun κ_c => Real.sqrt (κ ^ 2 - κ_c ^ 2)) (nhds 0)
          (nhds (Real.sqrt (κ ^ 2))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hinner
    simpa [phaseConst_def, Real.sqrt_sq hκ.le] using hsqrt
  have hden :
      Filter.Tendsto (fun κ_c => 2 * Real.sqrt (κ ^ 2 - κ_c ^ 2)) (nhds 0) (nhds (2 * κ)) :=
    tendsto_const_nhds.mul hphase
  have hden_ne : (2 * κ : ℝ) ≠ 0 := by positivity
  have hatten :
      Filter.Tendsto (fun κ_c => attenuationConst κ κ_c tanδ) (nhds 0)
        (nhds (κ * tanδ / 2)) := by
    have hdiv :
        Filter.Tendsto (fun κ_c => κ ^ 2 * tanδ / (2 * Real.sqrt (κ ^ 2 - κ_c ^ 2))) (nhds 0)
          (nhds (κ ^ 2 * tanδ / (2 * κ))) :=
      tendsto_const_nhds.div hden hden_ne
    have heq : κ ^ 2 * tanδ / (2 * κ) = κ * tanδ / 2 := by
      field_simp [hκ.ne']
    simpa [attenuationConst_def, heq] using hdiv
  exact ⟨hphase, hatten⟩

/-- Positivity of the high-frequency asymptotic phase constant `\beta_g` for any `PassGeometry`. -/
theorem highFreqPhase_pos (g : PassGeometry) : 0 < g.highFreqPhase := by
  rw [PassGeometry.highFreqPhase_def]
  exact div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr g.hepsC))
    g.wavelength_pos

/-- High-frequency limit specialized to `g : PassGeometry`: as `\kappa_c \to 0` with
`\kappa = g.\mathrm{highFreqPhase}`, the phase and attenuation constants converge to
`g.\mathrm{highFreqPhase}` and `g.\mathrm{highFreqAtten}`. -/
theorem highFreq_limit_geom (g : PassGeometry) :
    Filter.Tendsto (fun κ_c => phaseConst g.highFreqPhase κ_c) (nhds 0)
      (nhds g.highFreqPhase) ∧
    Filter.Tendsto (fun κ_c => attenuationConst g.highFreqPhase κ_c g.tanDelta) (nhds 0)
      (nhds g.highFreqAtten) := by
  have hlim := highFreq_limit (highFreqPhase_pos g) g.tanDelta
  have heq : g.highFreqPhase * g.tanDelta / 2 = g.highFreqAtten := by
    rw [PassGeometry.highFreqPhase_def, PassGeometry.highFreqAtten_def]
    ring
  rw [heq] at hlim
  exact hlim

/-- Propagated waveguide signal `s_g(x) = e^{-\gamma_g x} s_0` at longitudinal coordinate `x`. -/
noncomputable def waveguideSignal (γ_g x : ℂ) (s₀ : ℂ) : ℂ :=
  Complex.exp (-γ_g * x) * s₀

@[simp]
theorem waveguideSignal_def (γ_g x s₀ : ℂ) :
    waveguideSignal γ_g x s₀ = Complex.exp (-γ_g * x) * s₀ := rfl

/-- Complex derivative of the waveguide signal `x \mapsto e^{-\gamma_g x} s_0`. -/
theorem hasDerivAt_waveguideSignal (γ_g x s₀ : ℂ) :
    HasDerivAt (fun z => waveguideSignal γ_g z s₀) (-γ_g * waveguideSignal γ_g x s₀) x := by
  have hlin : HasDerivAt (fun z : ℂ => -γ_g * z) (-γ_g) x := by
    simpa using (hasDerivAt_id x).const_mul (-γ_g)
  have hexp : HasDerivAt (fun z : ℂ => Complex.exp (-γ_g * z))
      (Complex.exp (-γ_g * x) * (-γ_g)) x := hlin.cexp
  have hmul : HasDerivAt (fun z : ℂ => Complex.exp (-γ_g * z) * s₀)
      (Complex.exp (-γ_g * x) * (-γ_g) * s₀) x := hexp.mul_const s₀
  have hEq : Complex.exp (-γ_g * x) * (-γ_g) * s₀ = -γ_g * waveguideSignal γ_g x s₀ := by
    simp only [waveguideSignal_def]
    ring
  exact hEq ▸ hmul

/-- General coupled-mode waveguide amplitude coefficient `c_g(L)`. -/
noncomputable def coupledModeCg (_χ Δγ φ L : ℂ) : ℂ :=
  (Complex.cos (φ * L / 2) + (Δγ / φ) * Complex.sin (φ * L / 2)) *
    Complex.exp (-Δγ * L / 2)

/-- General coupled-mode PA amplitude coefficient `c_p(L)`. -/
noncomputable def coupledModeCp (χ Δγ φ L : ℂ) : ℂ :=
  -Complex.I * (2 * χ / φ) * Complex.sin (φ * L / 2) * Complex.exp (Δγ * L / 2)

/-- Initial condition `c_g(0) = 1` for the coupled-mode waveguide amplitude. -/
@[simp]
theorem coupledModeCg_zero (χ Δγ φ : ℂ) : coupledModeCg χ Δγ φ 0 = 1 := by
  simp [coupledModeCg, Complex.cos_zero, Complex.sin_zero, Complex.exp_zero]

/-- Initial condition `c_p(0) = 0` for the coupled-mode PA amplitude. -/
@[simp]
theorem coupledModeCp_zero (χ Δγ φ : ℂ) : coupledModeCp χ Δγ φ 0 = 0 := by
  simp [coupledModeCp, Complex.sin_zero, Complex.exp_zero]

/-- First coupled-mode differential equation `c_g'(L) = -j \chi c_p(L) e^{-\Delta\gamma L}`
satisfied by the closed-form solution whenever `\varphi \neq 0` and
`\varphi^2 = 4\chi^2 - \Delta\gamma^2`. -/
theorem hasDerivAt_coupledModeCg (χ Δγ φ L : ℂ) (hφ : φ ≠ 0)
    (hφ2 : φ ^ 2 = 4 * χ ^ 2 - Δγ ^ 2) :
    HasDerivAt (coupledModeCg χ Δγ φ)
      (-Complex.I * χ * coupledModeCp χ Δγ φ L * Complex.exp (-Δγ * L)) L := by
  have harg : HasDerivAt (fun z : ℂ => φ * z / 2) (φ / 2) L := by
    have h1 : HasDerivAt (fun z : ℂ => (φ / 2) * z) (φ / 2) L := by
      simpa using (hasDerivAt_id L).const_mul (φ / 2)
    convert h1 using 1
    ext z
    ring
  have hcos : HasDerivAt (fun z : ℂ => Complex.cos (φ * z / 2))
      (-Complex.sin (φ * L / 2) * (φ / 2)) L := harg.ccos
  have hsin : HasDerivAt (fun z : ℂ => Complex.sin (φ * z / 2))
      (Complex.cos (φ * L / 2) * (φ / 2)) L := harg.csin
  have hpre : HasDerivAt
      (fun z : ℂ => Complex.cos (φ * z / 2) + (Δγ / φ) * Complex.sin (φ * z / 2))
      (-Complex.sin (φ * L / 2) * (φ / 2) + (Δγ / φ) * (Complex.cos (φ * L / 2) * (φ / 2))) L :=
    hcos.add (hsin.const_mul (Δγ / φ))
  have hexpArg : HasDerivAt (fun z : ℂ => -Δγ * z / 2) (-Δγ / 2) L := by
    have h1 : HasDerivAt (fun z : ℂ => (-Δγ / 2) * z) (-Δγ / 2) L := by
      simpa using (hasDerivAt_id L).const_mul (-Δγ / 2)
    convert h1 using 1
    ext z
    ring
  have hexp : HasDerivAt (fun z : ℂ => Complex.exp (-Δγ * z / 2))
      (Complex.exp (-Δγ * L / 2) * (-Δγ / 2)) L := hexpArg.cexp
  have hprod := hpre.mul hexp
  suffices hEq :
      (-Complex.sin (φ * L / 2) * (φ / 2) + (Δγ / φ) * (Complex.cos (φ * L / 2) * (φ / 2))) *
        Complex.exp (-Δγ * L / 2) +
        (Complex.cos (φ * L / 2) + (Δγ / φ) * Complex.sin (φ * L / 2)) *
        (Complex.exp (-Δγ * L / 2) * (-Δγ / 2)) =
      -Complex.I * χ * coupledModeCp χ Δγ φ L * Complex.exp (-Δγ * L) by
    exact hEq ▸ hprod
  simp only [coupledModeCp]
  have hexpMul : Complex.exp (Δγ * L / 2) * Complex.exp (-Δγ * L) = Complex.exp (-Δγ * L / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    (-Complex.sin (φ * L / 2) * (φ / 2) + (Δγ / φ) * (Complex.cos (φ * L / 2) * (φ / 2))) *
        Complex.exp (-Δγ * L / 2) +
        (Complex.cos (φ * L / 2) + (Δγ / φ) * Complex.sin (φ * L / 2)) *
        (Complex.exp (-Δγ * L / 2) * (-Δγ / 2))
        = ((-Complex.sin (φ * L / 2) * (φ / 2) +
            (Δγ / φ) * (Complex.cos (φ * L / 2) * (φ / 2))) +
            (Complex.cos (φ * L / 2) + (Δγ / φ) * Complex.sin (φ * L / 2)) * (-Δγ / 2)) *
            Complex.exp (-Δγ * L / 2) := by ring
    _ = ((-1 : ℂ) * (2 * χ ^ 2 / φ) * Complex.sin (φ * L / 2)) *
          Complex.exp (-Δγ * L / 2) := by
          congr 1
          field_simp
          calc
            φ * (-(φ * Complex.sin (φ * L / 2)) + Δγ * Complex.cos (φ * L / 2)) +
                -(Δγ * (φ * Complex.cos (φ * L / 2) + Complex.sin (φ * L / 2) * Δγ))
                = -(φ ^ 2 + Δγ ^ 2) * Complex.sin (φ * L / 2) := by ring
            _ = -(2 ^ 2 * Complex.sin (φ * L / 2) * χ ^ 2) := by
              rw [hφ2]
              ring
    _ = (Complex.I ^ 2) * (2 * χ ^ 2 / φ) * Complex.sin (φ * L / 2) *
          (Complex.exp (Δγ * L / 2) * Complex.exp (-Δγ * L)) := by
        rw [Complex.I_sq, hexpMul]
    _ = -Complex.I * χ *
          (-Complex.I * (2 * χ / φ) * Complex.sin (φ * L / 2) * Complex.exp (Δγ * L / 2)) *
          Complex.exp (-Δγ * L) := by ring

/-- Second coupled-mode differential equation `c_p'(L) = -j \chi c_g(L) e^{+\Delta\gamma L}`
satisfied by the closed-form solution whenever `\varphi \neq 0`. -/
theorem hasDerivAt_coupledModeCp (χ Δγ φ L : ℂ) (hφ : φ ≠ 0) :
    HasDerivAt (coupledModeCp χ Δγ φ)
      (-Complex.I * χ * coupledModeCg χ Δγ φ L * Complex.exp (Δγ * L)) L := by
  have harg : HasDerivAt (fun z : ℂ => φ * z / 2) (φ / 2) L := by
    have h1 : HasDerivAt (fun z : ℂ => (φ / 2) * z) (φ / 2) L := by
      simpa using (hasDerivAt_id L).const_mul (φ / 2)
    convert h1 using 1
    ext z
    ring
  have hsin : HasDerivAt (fun z : ℂ => Complex.sin (φ * z / 2))
      (Complex.cos (φ * L / 2) * (φ / 2)) L := harg.csin
  have hpre : HasDerivAt
      (fun z : ℂ => -Complex.I * (2 * χ / φ) * Complex.sin (φ * z / 2))
      (-Complex.I * (2 * χ / φ) * (Complex.cos (φ * L / 2) * (φ / 2))) L :=
    hsin.const_mul (-Complex.I * (2 * χ / φ))
  have hexpArg : HasDerivAt (fun z : ℂ => Δγ * z / 2) (Δγ / 2) L := by
    have h1 : HasDerivAt (fun z : ℂ => (Δγ / 2) * z) (Δγ / 2) L := by
      simpa using (hasDerivAt_id L).const_mul (Δγ / 2)
    convert h1 using 1
    ext z
    ring
  have hexp : HasDerivAt (fun z : ℂ => Complex.exp (Δγ * z / 2))
      (Complex.exp (Δγ * L / 2) * (Δγ / 2)) L := hexpArg.cexp
  have hprod := hpre.mul hexp
  suffices hEq :
      -Complex.I * (2 * χ / φ) * (Complex.cos (φ * L / 2) * (φ / 2)) *
        Complex.exp (Δγ * L / 2) +
        -Complex.I * (2 * χ / φ) * Complex.sin (φ * L / 2) *
        (Complex.exp (Δγ * L / 2) * (Δγ / 2)) =
      -Complex.I * χ * coupledModeCg χ Δγ φ L * Complex.exp (Δγ * L) by
    exact hEq ▸ hprod
  simp only [coupledModeCg]
  have hexpMul : Complex.exp (-Δγ * L / 2) * Complex.exp (Δγ * L) = Complex.exp (Δγ * L / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    -Complex.I * (2 * χ / φ) * (Complex.cos (φ * L / 2) * (φ / 2)) *
        Complex.exp (Δγ * L / 2) +
        -Complex.I * (2 * χ / φ) * Complex.sin (φ * L / 2) *
        (Complex.exp (Δγ * L / 2) * (Δγ / 2))
        = -Complex.I * χ * (Complex.cos (φ * L / 2) + (Δγ / φ) * Complex.sin (φ * L / 2)) *
            Complex.exp (Δγ * L / 2) := by
          field_simp
          ring
    _ = -Complex.I * χ * (Complex.cos (φ * L / 2) + (Δγ / φ) * Complex.sin (φ * L / 2)) *
          (Complex.exp (-Δγ * L / 2) * Complex.exp (Δγ * L)) := by rw [hexpMul]
    _ = -Complex.I * χ *
          ((Complex.cos (φ * L / 2) + (Δγ / φ) * Complex.sin (φ * L / 2)) *
            Complex.exp (-Δγ * L / 2)) * Complex.exp (Δγ * L) := by ring

/-- Uniqueness of the initial-value problem for the coupled-mode system on `\mathbb{C}`:
any complex-differentiable pair `(c_g, c_p)` satisfying `c_g(0) = 1`, `c_p(0) = 0`, and the
coupled-mode ODEs everywhere coincides with `(coupledModeCg \chi \Delta\gamma \varphi,
coupledModeCp \chi \Delta\gamma \varphi)`. -/
theorem coupledMode_ivp_unique (χ Δγ φ : ℂ) (hφ : φ ≠ 0)
    (hφ2 : φ ^ 2 = 4 * χ ^ 2 - Δγ ^ 2)
    (cg cp : ℂ → ℂ)
    (hcg0 : cg 0 = 1) (hcp0 : cp 0 = 0)
    (hcg' : ∀ L, HasDerivAt cg (-Complex.I * χ * cp L * Complex.exp (-Δγ * L)) L)
    (hcp' : ∀ L, HasDerivAt cp (-Complex.I * χ * cg L * Complex.exp (Δγ * L)) L) :
    ∀ L, cg L = coupledModeCg χ Δγ φ L ∧ cp L = coupledModeCp χ Δγ φ L := by
  let cg0 : ℂ → ℂ := coupledModeCg χ Δγ φ
  let cp0 : ℂ → ℂ := coupledModeCp χ Δγ φ
  let dg0 : ℂ → ℂ := coupledModeCp χ (-Δγ) φ
  let dp0 : ℂ → ℂ := coupledModeCg χ (-Δγ) φ
  have hφ2' : φ ^ 2 = 4 * χ ^ 2 - (-Δγ) ^ 2 := by
    rw [neg_sq]
    exact hφ2
  have hdg0' : ∀ L, HasDerivAt dg0 (-Complex.I * χ * dp0 L * Complex.exp (-Δγ * L)) L := by
    intro L
    exact hasDerivAt_coupledModeCp χ (-Δγ) φ L hφ
  have hdp0' : ∀ L, HasDerivAt dp0 (-Complex.I * χ * dg0 L * Complex.exp (Δγ * L)) L := by
    intro L
    have h := hasDerivAt_coupledModeCg χ (-Δγ) φ L hφ hφ2'
    have hneg : -(-Δγ) * L = Δγ * L := by ring
    rw [hneg] at h
    exact h
  let u : ℂ → ℂ := fun L => cg L - cg0 L
  let v : ℂ → ℂ := fun L => cp L - cp0 L
  have hu0 : u 0 = 0 := by simp [u, cg0, hcg0]
  have hv0 : v 0 = 0 := by simp [v, cp0, hcp0]
  have hu' : ∀ L, HasDerivAt u (-Complex.I * χ * v L * Complex.exp (-Δγ * L)) L := by
    intro L
    have h := (hcg' L).sub (hasDerivAt_coupledModeCg χ Δγ φ L hφ hφ2)
    convert h using 1
    ring
  have hv' : ∀ L, HasDerivAt v (-Complex.I * χ * u L * Complex.exp (Δγ * L)) L := by
    intro L
    have h := (hcp' L).sub (hasDerivAt_coupledModeCp χ Δγ φ L hφ)
    convert h using 1
    ring
  let w1 : ℂ → ℂ := fun L => u L * dp0 L - v L * dg0 L
  let w2 : ℂ → ℂ := fun L => v L * cg0 L - u L * cp0 L
  have hw1' : ∀ L, HasDerivAt w1 0 L := by
    intro L
    have h := ((hu' L).mul (hdp0' L)).sub ((hv' L).mul (hdg0' L))
    convert h using 1
    ring
  have hw2' : ∀ L, HasDerivAt w2 0 L := by
    intro L
    have h := ((hv' L).mul (hasDerivAt_coupledModeCg χ Δγ φ L hφ hφ2)).sub
      ((hu' L).mul (hasDerivAt_coupledModeCp χ Δγ φ L hφ))
    convert h using 1
    ring
  have hw1_zero : ∀ L, w1 L = 0 := by
    intro L
    have hconst := is_const_of_deriv_eq_zero
      (fun z => (hw1' z).differentiableAt) (fun z => (hw1' z).deriv) L 0
    have h0 : w1 0 = 0 := by simp [w1, hu0, hv0]
    rw [hconst, h0]
  have hw2_zero : ∀ L, w2 L = 0 := by
    intro L
    have hconst := is_const_of_deriv_eq_zero
      (fun z => (hw2' z).differentiableAt) (fun z => (hw2' z).deriv) L 0
    have h0 : w2 0 = 0 := by simp [w2, hu0, hv0]
    rw [hconst, h0]
  have hdet : ∀ L, cg0 L * dp0 L - cp0 L * dg0 L = 1 := by
    intro L
    simp only [cg0, cp0, dg0, dp0, coupledModeCg, coupledModeCp]
    have hexp1 :
        Complex.exp (-Δγ * L / 2) * Complex.exp (-(-Δγ) * L / 2) = 1 := by
      rw [← Complex.exp_add]
      have harg : -Δγ * L / 2 + -(-Δγ) * L / 2 = 0 := by ring
      rw [harg, Complex.exp_zero]
    have hexp2 :
        Complex.exp (Δγ * L / 2) * Complex.exp ((-Δγ) * L / 2) = 1 := by
      rw [← Complex.exp_add]
      have harg : Δγ * L / 2 + (-Δγ) * L / 2 = 0 := by ring
      rw [harg, Complex.exp_zero]
    have htrig := Complex.cos_sq_add_sin_sq (φ * L / 2)
    have halg :
        (Complex.cos (φ * L / 2) + (Δγ / φ) * Complex.sin (φ * L / 2)) *
          Complex.exp (-Δγ * L / 2) *
          ((Complex.cos (φ * L / 2) + (-Δγ / φ) * Complex.sin (φ * L / 2)) *
            Complex.exp (-(-Δγ) * L / 2)) -
        (-Complex.I * (2 * χ / φ) * Complex.sin (φ * L / 2) * Complex.exp (Δγ * L / 2)) *
          (-Complex.I * (2 * χ / φ) * Complex.sin (φ * L / 2) * Complex.exp ((-Δγ) * L / 2))
        = (Complex.cos (φ * L / 2) ^ 2 +
            ((4 * χ ^ 2 - Δγ ^ 2) / φ ^ 2) * Complex.sin (φ * L / 2) ^ 2) := by
      calc
        _ = (Complex.cos (φ * L / 2) + (Δγ / φ) * Complex.sin (φ * L / 2)) *
              (Complex.cos (φ * L / 2) + (-Δγ / φ) * Complex.sin (φ * L / 2)) *
              (Complex.exp (-Δγ * L / 2) * Complex.exp (-(-Δγ) * L / 2)) -
            (Complex.I ^ 2) * (4 * χ ^ 2 / φ ^ 2) * Complex.sin (φ * L / 2) ^ 2 *
              (Complex.exp (Δγ * L / 2) * Complex.exp ((-Δγ) * L / 2)) := by ring
        _ = (Complex.cos (φ * L / 2) + (Δγ / φ) * Complex.sin (φ * L / 2)) *
              (Complex.cos (φ * L / 2) + (-Δγ / φ) * Complex.sin (φ * L / 2)) -
            (-1 : ℂ) * (4 * χ ^ 2 / φ ^ 2) * Complex.sin (φ * L / 2) ^ 2 := by
          rw [hexp1, hexp2, Complex.I_sq]
          ring
        _ = Complex.cos (φ * L / 2) ^ 2 +
              ((4 * χ ^ 2 - Δγ ^ 2) / φ ^ 2) * Complex.sin (φ * L / 2) ^ 2 := by
          field_simp
          ring
    rw [halg, ← hφ2, div_self (pow_ne_zero 2 hφ), one_mul, htrig]
  intro L
  have huL : u L = 0 := by
    calc
      u L = (cg0 L * dp0 L - cp0 L * dg0 L) * u L := by rw [hdet L, one_mul]
      _ = cg0 L * w1 L + dg0 L * w2 L := by
          simp only [w1, w2]
          ring
      _ = 0 := by rw [hw1_zero L, hw2_zero L]; ring
  have hvL : v L = 0 := by
    calc
      v L = (cg0 L * dp0 L - cp0 L * dg0 L) * v L := by rw [hdet L, one_mul]
      _ = cp0 L * w1 L + dp0 L * w2 L := by
          simp only [w1, w2]
          ring
      _ = 0 := by rw [hw1_zero L, hw2_zero L]; ring
  exact ⟨sub_eq_zero.mp huL, sub_eq_zero.mp hvL⟩

/-- Counterexample showing that the coupled-mode amplitude `c_p(L)` does not satisfy
`c_p'(L) = -j \chi c_g(L) e^{-\Delta\gamma L}` with a negative exponent in the exponential
factor: at `\chi = 1`, `\Delta\gamma = 1`, `\varphi = \sqrt{3}`, and `L = 1`, the derivative
of `c_p` differs from `-j \chi c_g(1) e^{-\Delta\gamma \cdot 1}` (the sign of `\Delta\gamma L`
in the second coupled-mode equation must be positive). -/
theorem erratum1_literal_eq9b_counterexample :
    deriv (coupledModeCp 1 1 (Real.sqrt 3)) 1 ≠
      -Complex.I * 1 * coupledModeCg 1 1 (Real.sqrt 3) 1 * Complex.exp (-1 * 1) := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hφ : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hderiv :
      deriv (coupledModeCp 1 1 (Real.sqrt 3)) 1 =
        -Complex.I * 1 * coupledModeCg 1 1 (Real.sqrt 3) 1 * Complex.exp (1 * 1) :=
    (hasDerivAt_coupledModeCp 1 1 (Real.sqrt 3) 1 hφ).deriv
  rw [hderiv]
  have hcg_ne : coupledModeCg 1 1 (Real.sqrt 3) 1 ≠ 0 := by
    simp only [coupledModeCg]
    have hlt2 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hθ_pos : 0 < Real.sqrt 3 / 2 := div_pos hsqrt_pos (by norm_num)
    have hθ_lt_pi2 : Real.sqrt 3 / 2 < Real.pi / 2 := by
      linarith [Real.pi_gt_three]
    have hθ_lt_pi : Real.sqrt 3 / 2 < Real.pi := by linarith [Real.pi_gt_three]
    have hcos_pos : 0 < Real.cos (Real.sqrt 3 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt_pi2⟩
    have hsin_pos : 0 < Real.sin (Real.sqrt 3 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
    have hreal_pos :
        0 < (Real.cos (Real.sqrt 3 / 2) + (1 / Real.sqrt 3) * Real.sin (Real.sqrt 3 / 2)) *
          Real.exp (-1 / 2) := by
      positivity
    have hcast :
        (Complex.cos (((Real.sqrt 3 : ℝ) : ℂ) * 1 / 2) +
            (1 / ((Real.sqrt 3 : ℝ) : ℂ)) * Complex.sin (((Real.sqrt 3 : ℝ) : ℂ) * 1 / 2)) *
          Complex.exp (-1 * 1 / 2) =
          (((Real.cos (Real.sqrt 3 / 2) + (1 / Real.sqrt 3) * Real.sin (Real.sqrt 3 / 2)) *
            Real.exp (-1 / 2) : ℝ) : ℂ) := by
      push_cast
      ring_nf
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hreal_pos.ne'
  have hexp_ne : Complex.exp (1 * 1 : ℂ) ≠ Complex.exp (-1 * 1 : ℂ) := by
    have hcast1 : Complex.exp (1 * 1 : ℂ) = ((Real.exp 1 : ℝ) : ℂ) := by
      push_cast
      ring_nf
    have hcast2 : Complex.exp (-1 * 1 : ℂ) = ((Real.exp (-1) : ℝ) : ℂ) := by
      push_cast
      ring_nf
    rw [hcast1, hcast2]
    intro heq
    have hre := Complex.ofReal_injective heq
    have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have h2 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  intro heq
  apply hexp_ne
  have hpre_ne : -Complex.I * 1 * coupledModeCg 1 1 (Real.sqrt 3) 1 ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) one_ne_zero) hcg_ne
  exact mul_left_cancel₀ hpre_ne heq

/-- Phase-matched waveguide amplitude (`\Delta\gamma = 0`, `\varphi = 2\chi`):
`c_g(L) = \cos(\chi L)`. -/
theorem coupledModeCg_phaseMatched (χ L : ℂ) :
    coupledModeCg χ 0 (2 * χ) L = Complex.cos (χ * L) := by
  simp only [coupledModeCg, zero_div, zero_mul, add_zero, neg_zero, Complex.exp_zero, mul_one]
  congr 1
  ring

/-- Phase-matched PA amplitude (`\Delta\gamma = 0`, `\varphi = 2\chi`):
`c_p(L) = -j \sin(\chi L)`. -/
theorem coupledModeCp_phaseMatched (χ L : ℂ) (hχ : χ ≠ 0) :
    coupledModeCp χ 0 (2 * χ) L = -Complex.I * Complex.sin (χ * L) := by
  simp only [coupledModeCp, zero_mul, zero_div, Complex.exp_zero, mul_one]
  have h2χ : 2 * χ ≠ 0 := mul_ne_zero (by norm_num) hχ
  rw [div_self h2χ, mul_one]
  congr 2
  ring

/-- Power conservation `|c_g(L)|^2 + |c_p(L)|^2 = 1` in the lossless phase-matched regime
for real coupling coefficient `\chi` and coupling length `L`. -/
theorem normSq_coupledMode_phaseMatched (χ L : ℝ) (hχ : χ ≠ 0) :
    ‖coupledModeCg χ 0 (2 * χ) L‖ ^ 2 + ‖coupledModeCp χ 0 (2 * χ) L‖ ^ 2 = 1 := by
  have hχC : (χ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ
  rw [coupledModeCg_phaseMatched, coupledModeCp_phaseMatched (χ : ℂ) (L : ℂ) hχC]
  have hcos : Complex.cos ((χ : ℂ) * (L : ℂ)) = ((Real.cos (χ * L) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hsin : Complex.sin ((χ : ℂ) * (L : ℂ)) = ((Real.sin (χ * L) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcos, hsin, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq (χ * L)

/-- Incident electric field `\mathbf{E}_g(x, y, z) = e^{-\gamma_g x} \mathbf{D}_g(y, z) s_0`
inside the dielectric waveguide. -/
noncomputable def waveguideField (γ_g : ℂ) (D_g : Fin 3 → ℂ) (x s₀ : ℂ) : Fin 3 → ℂ :=
  fun i => waveguideSignal γ_g x s₀ * D_g i

@[simp]
theorem waveguideField_apply (γ_g : ℂ) (D_g : Fin 3 → ℂ) (x s₀ : ℂ) (i : Fin 3) :
    waveguideField γ_g D_g x s₀ i = waveguideSignal γ_g x s₀ * D_g i := rfl

/-- Total coupled electromagnetic field `\mathbf{E} = c_g(L) \mathbf{E}_g + c_p(L) \mathbf{E}_p`
expressed as the coupled-mode superposition of the waveguide and PA fields. -/
noncomputable def coupledTotalField (χ Δγ φ L : ℂ) (E_g E_p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => coupledModeCg χ Δγ φ L * E_g i + coupledModeCp χ Δγ φ L * E_p i

@[simp]
theorem coupledTotalField_apply (χ Δγ φ L : ℂ) (E_g E_p : Fin 3 → ℂ) (i : Fin 3) :
    coupledTotalField χ Δγ φ L E_g E_p i =
      coupledModeCg χ Δγ φ L * E_g i + coupledModeCp χ Δγ φ L * E_p i := rfl

/-- Radiated electric field `\mathbf{E}_s(y, z)` at the open end of a PA with left endpoint `r`
and coupling length `L` under phase-matched waveguide-PA coupling. -/
noncomputable def paOpenEndField (γ_g χ : ℂ) (D_g : Fin 3 → ℂ) (r L s₀ : ℂ) : Fin 3 → ℂ :=
  fun i =>
    waveguideField γ_g D_g r s₀ i * coupledModeCp χ 0 (2 * χ) L * Complex.exp (-γ_g * L)

@[simp]
theorem paOpenEndField_apply (γ_g χ : ℂ) (D_g : Fin 3 → ℂ) (r L s₀ : ℂ) (i : Fin 3) :
    paOpenEndField γ_g χ D_g r L s₀ i =
      waveguideField γ_g D_g r s₀ i * coupledModeCp χ 0 (2 * χ) L * Complex.exp (-γ_g * L) := rfl

/-- Closed-form expression `\mathbf{E}_s(y, z) = -j \mathbf{D}_g(y, z) \sin(\chi L)
e^{-\gamma_g (r + L)} s_0` for the electric field at the open end of a PA. -/
theorem paOpenEndField_eq (γ_g χ : ℂ) (D_g : Fin 3 → ℂ) (r L s₀ : ℂ) (hχ : χ ≠ 0) :
    paOpenEndField γ_g χ D_g r L s₀ =
      fun i => -Complex.I * D_g i * Complex.sin (χ * L) * Complex.exp (-γ_g * (r + L)) * s₀ := by
  ext i
  rw [paOpenEndField_apply, waveguideField_apply, waveguideSignal_def,
    coupledModeCp_phaseMatched χ L hχ]
  have hexp :
      Complex.exp (-γ_g * r) * Complex.exp (-γ_g * L) = Complex.exp (-γ_g * (r + L)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    Complex.exp (-γ_g * r) * s₀ * D_g i * (-Complex.I * Complex.sin (χ * L)) *
        Complex.exp (-γ_g * L)
        = -Complex.I * D_g i * Complex.sin (χ * L) *
            (Complex.exp (-γ_g * r) * Complex.exp (-γ_g * L)) * s₀ := by ring
    _ = -Complex.I * D_g i * Complex.sin (χ * L) * Complex.exp (-γ_g * (r + L)) * s₀ := by
        rw [hexp]

/-- Residual electric field `\mathbf{E}_g'(x, y, z) = \mathbf{D}_g(y, z) \cos(\chi L)
e^{-\gamma_g x} s_0` remaining inside the waveguide after coupling across a PA of length `L`. -/
noncomputable def residualWaveguideField (γ_g χ : ℂ) (D_g : Fin 3 → ℂ) (x L s₀ : ℂ) :
    Fin 3 → ℂ :=
  fun i => coupledModeCg χ 0 (2 * χ) L * waveguideField γ_g D_g x s₀ i

@[simp]
theorem residualWaveguideField_apply (γ_g χ : ℂ) (D_g : Fin 3 → ℂ) (x L s₀ : ℂ) (i : Fin 3) :
    residualWaveguideField γ_g χ D_g x L s₀ i =
      coupledModeCg χ 0 (2 * χ) L * waveguideField γ_g D_g x s₀ i := rfl

/-- Closed-form expression `\mathbf{E}_g'(x, y, z) = \mathbf{D}_g(y, z) \cos(\chi L)
e^{-\gamma_g x} s_0` for the residual waveguide electric field. -/
theorem residualWaveguideField_eq (γ_g χ : ℂ) (D_g : Fin 3 → ℂ) (x L s₀ : ℂ) :
    residualWaveguideField γ_g χ D_g x L s₀ =
      fun i => D_g i * Complex.cos (χ * L) * Complex.exp (-γ_g * x) * s₀ := by
  ext i
  rw [residualWaveguideField_apply, waveguideField_apply, waveguideSignal_def,
    coupledModeCg_phaseMatched]
  ring

/-- Componentwise power conservation between the PA open-end field and the residual waveguide
field for real coupling coefficient `\chi` and coupling length `L`. -/
theorem normSq_paOpenEndField_add_residualWaveguideField (γ_g : ℂ) (χ : ℝ) (D_g : Fin 3 → ℂ)
    (r L : ℝ) (s₀ : ℂ) (hχ : χ ≠ 0) (i : Fin 3) :
    ‖paOpenEndField γ_g χ D_g r L s₀ i‖ ^ 2 +
      ‖residualWaveguideField γ_g χ D_g (r + L) L s₀ i‖ ^ 2 =
      ‖waveguideField γ_g D_g (r + L) s₀ i‖ ^ 2 := by
  have hopen :
      paOpenEndField γ_g χ D_g r L s₀ i =
        coupledModeCp χ 0 (2 * χ) L * waveguideField γ_g D_g (r + L) s₀ i := by
    rw [paOpenEndField_apply, waveguideField_apply, waveguideField_apply, waveguideSignal_def,
      waveguideSignal_def]
    have hexp :
        Complex.exp (-γ_g * r) * Complex.exp (-γ_g * L) =
          Complex.exp (-γ_g * ((r : ℂ) + (L : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      Complex.exp (-γ_g * r) * s₀ * D_g i * coupledModeCp χ 0 (2 * χ) L *
          Complex.exp (-γ_g * L)
          = coupledModeCp χ 0 (2 * χ) L *
              ((Complex.exp (-γ_g * r) * Complex.exp (-γ_g * L)) * s₀ * D_g i) := by ring
      _ = coupledModeCp χ 0 (2 * χ) L *
            (Complex.exp (-γ_g * ((r : ℂ) + (L : ℂ))) * s₀ * D_g i) := by rw [hexp]
  have hres :
      residualWaveguideField γ_g χ D_g (r + L) L s₀ i =
        coupledModeCg χ 0 (2 * χ) L * waveguideField γ_g D_g (r + L) s₀ i := by
    rw [residualWaveguideField_apply]
  rw [hopen, hres, norm_mul, norm_mul, mul_pow, mul_pow]
  have hcons := normSq_coupledMode_phaseMatched χ L hχ
  calc
    ‖coupledModeCp χ 0 (2 * χ) L‖ ^ 2 * ‖waveguideField γ_g D_g (r + L) s₀ i‖ ^ 2 +
      ‖coupledModeCg χ 0 (2 * χ) L‖ ^ 2 * ‖waveguideField γ_g D_g (r + L) s₀ i‖ ^ 2
        = (‖coupledModeCg χ 0 (2 * χ) L‖ ^ 2 + ‖coupledModeCp χ 0 (2 * χ) L‖ ^ 2) *
            ‖waveguideField γ_g D_g (r + L) s₀ i‖ ^ 2 := by ring
    _ = 1 * ‖waveguideField γ_g D_g (r + L) s₀ i‖ ^ 2 := by rw [hcons]
    _ = ‖waveguideField γ_g D_g (r + L) s₀ i‖ ^ 2 := one_mul _

end Papers.arxiv_2605_29627
