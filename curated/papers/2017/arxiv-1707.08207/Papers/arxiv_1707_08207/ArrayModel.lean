module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Lan, Wei Liu, "A Fully
   Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays", arXiv:1707.08207 (v1),
   https://arxiv.org/abs/1707.08207. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import PaperLib.Analysis.Quaternion.AxialSphere

/-!
# Full Quaternion-Valued Crossed-Dipole Array Model

Formalizes Section II (Eqs. (1)–(9)) and the distortionless signal-of-interest output identity
of Section III.A (Eqs. (10)–(11)) from Xiang Lan and Wei Liu,
*A Fully Quaternion-Valued Capon Beamformer Based on Crossed-Dipole Arrays* (`arXiv:1707.08207v1`).

## Main declarations

* `Papers.arxiv_1707_08207.jSlice`: Embedding of `ℂ` into `ℍ` along the `j` imaginary unit.
* `Papers.arxiv_1707_08207.quatFromComplexPair`: Cayley–Dickson assembly `c₁ + i * c₂` of a
  quaternion from two `j`-complex components (Section II, Eq. (3) and line 130).
* `Papers.arxiv_1707_08207.crossedDipolePolX`, `Papers.arxiv_1707_08207.crossedDipolePolY`:
  Polarization responses of an `x`- and `y`-oriented crossed dipole (Eq. (5)).
* `Papers.arxiv_1707_08207.ulaSteeringVec`: Uniform linear array complex steering vector along
  the `y`-axis (Eq. (6)).
* `Papers.arxiv_1707_08207.compositeQuatSteering`: Composite quaternion steering vector
  `b_{mr} = a_{mr} * p_{xmr} + i * a_{mr} * p_{ymr}` (Eqs. (7)–(8)).
* `Papers.arxiv_1707_08207.receivedQuatSnapshot`: Total received quaternion snapshot vector
  `q(t)` across `M + 1` quaternion sources plus noise (Eq. (9)).
* `Papers.arxiv_1707_08207.caponConstraintMat`, `Papers.arxiv_1707_08207.caponResponseVec`:
  Constraint matrix `C = [b_{01} b_{02}]` and distortionless response vector `f = [1 i]`
  (Eq. (10)).
* `Papers.arxiv_1707_08207.beamformerOutput_eq_of_constraint`: Distortionless signal-of-interest
  recovery identity `wᴴ * q(t) = s_0(t) + wᴴ * n_q(t) + ∑_{m=1}^M ...` (Eq. (11)).

## Source correspondence

* Section II, Eqs. (1)–(2), basis rules and conjugation: `basis_i_sq`, `basis_j_sq`, `basis_k_sq`,
  `basis_ijk`, `basis_ij`, `basis_jk`, `basis_ki`.
* Section II, Eq. (3) and line 130, `q = c₁ + i c₂` decomposition: `quatFromComplexPair`,
  `quatFromComplexPair_components`, `existsUnique_quatFromComplexPair`.
* Section II, Eqs. (4)–(8), polarization response and steering vectors: `crossedDipolePolX`,
  `crossedDipolePolY`, `crossedDipolePolX_pi_div_two`, `crossedDipolePolY_pi_div_two`,
  `ulaSteeringVec`, `compositeQuatSteering`, `compositeQuatSteering_mul_subSignal`.
* Section II, Eq. (9), total received signal vector: `receivedQuatSnapshot`.
* Section III.A, Eqs. (10)–(11): `caponConstraintMat`, `caponResponseVec`,
  `beamformerOutput_eq_of_constraint`.

## Formalization notes

* In Section II, Eq. (6) (lines 164–167), the inter-element spacing `d` is omitted from the phase
  exponent `-j n 2π d sin θ_m sin φ_m / λ` (stated on line 132 as `d = λ / 2`, which yields
  `-j n π sin θ_m sin φ_m`). `ulaSteeringVec` includes the physical spacing ratio
  `dOverLambda : ℝ` and proves the half-wavelength specialization `ulaSteeringVec_halfWavelength`.
* In Section II, Eqs. (7)–(8) (lines 173–174), factoring `a_{m1}(p_{xm1} + i p_{ym1})` with
  `a_{m1}` on the left does not equal
  `x(t) + i y(t) = a_{m1} p_{xm1} s_{m1}(t) + i a_{m1} p_{ym1} s_{m1}(t)` when `a_{m1}` has
  non-zero `j`-imaginary part, because `i * j = -j * i`. `compositeQuatSteering` uses
  `a_{mr} * p_{xmr} + i * a_{mr} * p_{ymr}`, for which `compositeQuatSteering_mul_subSignal`
  holds identically.
-/

@[expose] public section

namespace Papers.arxiv_1707_08207

open Quaternion Matrix

/-- The first quaternion imaginary unit `i = (0, 1, 0, 0)`. -/
def unitI : ℍ := ⟨0, 1, 0, 0⟩

/-- The second quaternion imaginary unit `j = (0, 0, 1, 0)`. -/
def unitJ : ℍ := ⟨0, 0, 1, 0⟩

/-- The third quaternion imaginary unit `k = (0, 0, 0, 1)`. -/
def unitK : ℍ := ⟨0, 0, 0, 1⟩

@[simp] theorem unitI_def : unitI = ⟨0, 1, 0, 0⟩ := rfl
@[simp] theorem unitJ_def : unitJ = ⟨0, 0, 1, 0⟩ := rfl
@[simp] theorem unitK_def : unitK = ⟨0, 0, 0, 1⟩ := rfl

theorem basis_i_sq : unitI ^ 2 = -1 := by
  ext <;> simp [sq]

theorem basis_j_sq : unitJ ^ 2 = -1 := by
  ext <;> simp [sq]

theorem basis_k_sq : unitK ^ 2 = -1 := by
  ext <;> simp [sq]

theorem basis_ijk : unitI * unitJ * unitK = -1 := by
  ext <;> simp

theorem basis_ij : unitI * unitJ = unitK ∧ unitJ * unitI = -unitK := by
  constructor <;> ext <;> simp

theorem basis_ki : unitK * unitI = unitJ ∧ unitI * unitK = -unitJ := by
  constructor <;> ext <;> simp

theorem basis_jk : unitJ * unitK = unitI ∧ unitK * unitJ = -unitI := by
  constructor <;> ext <;> simp

/-- Embed a complex number `z = x + y * Complex.I` into `ℍ` along the `j` imaginary axis
(`z ↦ x + j * y`), matching the convention `c₁ = q_a + j q_c`, `c₂ = q_b + j q_d` of Section II. -/
noncomputable def jSlice (z : ℂ) : ℍ :=
  Quaternion.sliceEmbed unitJ z

theorem jSlice_def (z : ℂ) : jSlice z = Quaternion.sliceEmbed unitJ z := rfl

@[simp] theorem jSlice_zero : jSlice 0 = 0 :=
  Quaternion.sliceEmbed_zero unitJ

@[simp] theorem jSlice_one : jSlice 1 = 1 :=
  Quaternion.sliceEmbed_one unitJ

@[simp] theorem jSlice_coe_real (r : ℝ) : jSlice r = (r : ℍ) :=
  Quaternion.sliceEmbed_coe_real unitJ r

@[simp] theorem jSlice_I : jSlice Complex.I = unitJ :=
  Quaternion.sliceEmbed_I unitJ

@[simp] theorem jSlice_add (z w : ℂ) : jSlice (z + w) = jSlice z + jSlice w :=
  Quaternion.sliceEmbed_add unitJ z w

@[simp] theorem jSlice_sub (z w : ℂ) : jSlice (z - w) = jSlice z - jSlice w :=
  Quaternion.sliceEmbed_sub unitJ z w

@[simp] theorem jSlice_neg (z : ℂ) : jSlice (-z) = -jSlice z :=
  Quaternion.sliceEmbed_neg unitJ z

@[simp] theorem jSlice_mul (z w : ℂ) : jSlice (z * w) = jSlice z * jSlice w :=
  Quaternion.sliceEmbed_mul Quaternion.imJ_mem_imaginaryUnitSphere z w

@[simp] theorem star_jSlice (z : ℂ) : star (jSlice z) = jSlice (star z) :=
  Quaternion.star_sliceEmbed Quaternion.imJ_mem_imaginaryUnitSphere z

theorem jSlice_components (z : ℂ) : jSlice z = ⟨z.re, 0, z.im, 0⟩ := by
  ext <;> simp [jSlice, Quaternion.sliceEmbed_def]

theorem jSlice_comm (z w : ℂ) : jSlice z * jSlice w = jSlice w * jSlice z := by
  rw [← jSlice_mul, mul_comm, jSlice_mul]

/-- Assemble a quaternion `q = c₁ + i * c₂` from two complex sub-components embedded along `j`,
matching Section II (`q = c₁ + i c₂`, `c₁ = q_a + j q_c`, `c₂ = q_b + j q_d`). -/
noncomputable def quatFromComplexPair (c₁ c₂ : ℂ) : ℍ :=
  jSlice c₁ + unitI * jSlice c₂

theorem quatFromComplexPair_def (c₁ c₂ : ℂ) :
    quatFromComplexPair c₁ c₂ = jSlice c₁ + unitI * jSlice c₂ := rfl

theorem quatFromComplexPair_components (c₁ c₂ : ℂ) :
    quatFromComplexPair c₁ c₂ = ⟨c₁.re, c₂.re, c₁.im, c₂.im⟩ := by
  ext <;> simp [quatFromComplexPair, jSlice_components]

theorem quatFromComplexPair_eq_self (q : ℍ) :
    quatFromComplexPair ⟨q.re, q.imJ⟩ ⟨q.imI, q.imK⟩ = q := by
  ext <;> simp [quatFromComplexPair_components]

theorem quatFromComplexPair_injective :
    Function.Injective (fun p : ℂ × ℂ ↦ quatFromComplexPair p.1 p.2) := by
  intro ⟨c₁, c₂⟩ ⟨d₁, d₂⟩ h
  have h' : (⟨c₁.re, c₂.re, c₁.im, c₂.im⟩ : ℍ) = ⟨d₁.re, d₂.re, d₁.im, d₂.im⟩ := by
    simpa [quatFromComplexPair_components] using h
  have h1 : c₁.re = d₁.re := congrArg QuaternionAlgebra.re h'
  have h2 : c₂.re = d₂.re := congrArg QuaternionAlgebra.imI h'
  have h3 : c₁.im = d₁.im := congrArg QuaternionAlgebra.imJ h'
  have h4 : c₂.im = d₂.im := congrArg QuaternionAlgebra.imK h'
  exact Prod.ext (Complex.ext h1 h3) (Complex.ext h2 h4)

theorem existsUnique_quatFromComplexPair (q : ℍ) :
    ∃! p : ℂ × ℂ, quatFromComplexPair p.1 p.2 = q := by
  refine ⟨(⟨q.re, q.imJ⟩, ⟨q.imI, q.imK⟩), quatFromComplexPair_eq_self q, ?_⟩
  intro p hp
  exact quatFromComplexPair_injective (hp.trans (quatFromComplexPair_eq_self q).symm)

/-- Complex polarization response of the `x`-oriented dipole for direction `(θ, φ)` and
elliptical polarization angles `(γ, η)`. At `θ = π / 2`, this simplifies to `-cos γ`. -/
noncomputable def crossedDipolePolX (θ φ γ η : ℝ) : ℂ :=
  (Real.sin γ * Real.cos θ * Real.cos φ : ℂ) * Complex.exp (η * Complex.I) -
    (Real.cos γ * Real.sin θ : ℂ)

/-- Complex polarization response of the `y`-oriented dipole for direction `(θ, φ)` and
elliptical polarization angles `(γ, η)`. At `θ = π / 2`, this simplifies to
`cos φ * sin γ * exp(j η)`. -/
noncomputable def crossedDipolePolY (θ φ γ η : ℝ) : ℂ :=
  (Real.sin γ * Real.sin θ * Real.cos φ : ℂ) * Complex.exp (η * Complex.I) +
    (Real.cos γ * Real.cos θ : ℂ)

theorem crossedDipolePolX_def (θ φ γ η : ℝ) :
    crossedDipolePolX θ φ γ η =
      (Real.sin γ * Real.cos θ * Real.cos φ : ℂ) * Complex.exp (η * Complex.I) -
        (Real.cos γ * Real.sin θ : ℂ) := rfl

theorem crossedDipolePolY_def (θ φ γ η : ℝ) :
    crossedDipolePolY θ φ γ η =
      (Real.sin γ * Real.sin θ * Real.cos φ : ℂ) * Complex.exp (η * Complex.I) +
        (Real.cos γ * Real.cos θ : ℂ) := rfl

/-- Equation (5) (`x`-component) at `θ = π / 2`: `p_x = -cos γ`. -/
@[simp] theorem crossedDipolePolX_pi_div_two (φ γ η : ℝ) :
    crossedDipolePolX (Real.pi / 2) φ γ η = -(Real.cos γ : ℂ) := by
  simp [crossedDipolePolX]

/-- Equation (5) (`y`-component) at `θ = π / 2`: `p_y = cos φ * sin γ * exp(j η)`. -/
@[simp] theorem crossedDipolePolY_pi_div_two (φ γ η : ℝ) :
    crossedDipolePolY (Real.pi / 2) φ γ η =
      (Real.cos φ * Real.sin γ : ℂ) * Complex.exp (η * Complex.I) := by
  simp [crossedDipolePolY, mul_comm]

/-- Spatial steering vector along a uniform linear array on the `y`-axis with `N` sensors
and spacing-to-wavelength ratio `dOverLambda` (`d / λ`), whose `n`-th entry is
`exp(-j * n * 2π * (d / λ) * sin θ * sin φ)`. -/
noncomputable def ulaSteeringVec (N : ℕ) (dOverLambda θ φ : ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp ((-(n : ℝ) * 2 * Real.pi * dOverLambda *
    Real.sin θ * Real.sin φ : ℝ) * Complex.I)

theorem ulaSteeringVec_apply (N : ℕ) (dOverLambda θ φ : ℝ) (n : Fin N) :
    ulaSteeringVec N dOverLambda θ φ n =
      Complex.exp ((-(n : ℝ) * 2 * Real.pi * dOverLambda *
        Real.sin θ * Real.sin φ : ℝ) * Complex.I) := rfl

@[simp] theorem ulaSteeringVec_zero (N : ℕ) [NeZero N] (dOverLambda θ φ : ℝ) :
    ulaSteeringVec N dOverLambda θ φ 0 = 1 := by
  simp [ulaSteeringVec]

/-- Half-wavelength spacing (`d / λ = 1 / 2`) specialization of `ulaSteeringVec`. -/
theorem ulaSteeringVec_halfWavelength (N : ℕ) (θ φ : ℝ) (n : Fin N) :
    ulaSteeringVec N (1 / 2) θ φ n =
      Complex.exp ((-(n : ℝ) * Real.pi * Real.sin θ * Real.sin φ : ℝ) * Complex.I) := by
  simp only [ulaSteeringVec_apply]
  congr 2
  ring

/-- Composite quaternion steering column vector `b_{mr} ∈ ℍ^{N × 1}` for a sub-signal with
complex steering vector `a` and crossed-dipole polarization `(p_x, p_y)`, defined entrywise by
`b_n = a_n * p_x + i * a_n * p_y` so that `x + i * y = b * s` holds for all complex sub-signals
`s`. -/
noncomputable def compositeQuatSteering {N : ℕ} (a : Fin N → ℂ) (pX pY : ℂ) :
    Matrix (Fin N) (Fin 1) ℍ :=
  Matrix.of fun n _ ↦ jSlice (a n * pX) + unitI * jSlice (a n * pY)

theorem compositeQuatSteering_apply {N : ℕ} (a : Fin N → ℂ) (pX pY : ℂ) (n : Fin N) :
    compositeQuatSteering a pX pY n 0 = jSlice (a n * pX) + unitI * jSlice (a n * pY) := rfl

/-- Exact algebraic equivalence between the `(x, y)` sub-array model (Eq. (4)) and the composite
quaternion steering vector (Eqs. (7)–(8)) for any complex sub-signal `s`. -/
theorem compositeQuatSteering_mul_subSignal {N : ℕ} (a : Fin N → ℂ) (pX pY s : ℂ) (n : Fin N) :
    compositeQuatSteering a pX pY n 0 * jSlice s =
      jSlice (a n * pX * s) + unitI * jSlice (a n * pY * s) := by
  simp [compositeQuatSteering_apply, add_mul, mul_assoc]

/-- `1 × 1` quaternion scalar matrix embedding. -/
def quatScalarMat (q : ℍ) : Matrix (Fin 1) (Fin 1) ℍ :=
  Matrix.of fun _ _ ↦ q

@[simp] theorem quatScalarMat_apply (q : ℍ) (i j : Fin 1) :
    quatScalarMat q i j = q := rfl

/-- Received quaternion signal vector for a single quaternion source `s = s₁ + i s₂` (Eq. (8)). -/
noncomputable def sourceQuatResponse {N : ℕ} (b₁ b₂ : Matrix (Fin N) (Fin 1) ℍ)
    (s₁ s₂ : ℂ) : Matrix (Fin N) (Fin 1) ℍ :=
  b₁ * quatScalarMat (jSlice s₁) + b₂ * quatScalarMat (jSlice s₂)

theorem sourceQuatResponse_apply {N : ℕ} (b₁ b₂ : Matrix (Fin N) (Fin 1) ℍ)
    (s₁ s₂ : ℂ) (n : Fin N) :
    sourceQuatResponse b₁ b₂ s₁ s₂ n 0 = b₁ n 0 * jSlice s₁ + b₂ n 0 * jSlice s₂ := by
  simp [sourceQuatResponse, Matrix.mul_apply]

/-- Total received quaternion snapshot vector `q(t)` for a signal of interest (`m = 0`), `M`
interfering sources (`m = 1, ..., M`), and quaternion noise vector `n_q` (Eq. (9)). -/
noncomputable def receivedQuatSnapshot {N M : ℕ}
    (b₁ b₂ : Fin (M + 1) → Matrix (Fin N) (Fin 1) ℍ)
    (s₁ s₂ : Fin (M + 1) → ℂ) (nq : Matrix (Fin N) (Fin 1) ℍ) : Matrix (Fin N) (Fin 1) ℍ :=
  ∑ m : Fin (M + 1), sourceQuatResponse (b₁ m) (b₂ m) (s₁ m) (s₂ m) + nq

theorem receivedQuatSnapshot_def {N M : ℕ}
    (b₁ b₂ : Fin (M + 1) → Matrix (Fin N) (Fin 1) ℍ)
    (s₁ s₂ : Fin (M + 1) → ℂ) (nq : Matrix (Fin N) (Fin 1) ℍ) :
    receivedQuatSnapshot b₁ b₂ s₁ s₂ nq =
      ∑ m : Fin (M + 1), sourceQuatResponse (b₁ m) (b₂ m) (s₁ m) (s₂ m) + nq := rfl

/-- Constraint matrix `C = [b_{01}  b_{02}] ∈ ℍ^{N × 2}` for the full Q-Capon beamformer
(Eq. (10)). -/
def caponConstraintMat {N : ℕ} (b₀₁ b₀₂ : Matrix (Fin N) (Fin 1) ℍ) :
    Matrix (Fin N) (Fin 2) ℍ :=
  Matrix.of fun n k ↦ if k = 0 then b₀₁ n 0 else b₀₂ n 0

@[simp] theorem caponConstraintMat_apply_zero {N : ℕ} (b₀₁ b₀₂ : Matrix (Fin N) (Fin 1) ℍ)
    (n : Fin N) : caponConstraintMat b₀₁ b₀₂ n 0 = b₀₁ n 0 := rfl

@[simp] theorem caponConstraintMat_apply_one {N : ℕ} (b₀₁ b₀₂ : Matrix (Fin N) (Fin 1) ℍ)
    (n : Fin N) : caponConstraintMat b₀₁ b₀₂ n 1 = b₀₂ n 0 := rfl

/-- Desired distortionless response row vector `f = [1  i] ∈ ℍ^{1 × 2}` (Eq. (10)). -/
def caponResponseVec : Matrix (Fin 1) (Fin 2) ℍ :=
  Matrix.of fun _ k ↦ if k = 0 then 1 else unitI

@[simp] theorem caponResponseVec_apply_zero : caponResponseVec 0 0 = 1 := rfl

@[simp] theorem caponResponseVec_apply_one : caponResponseVec 0 1 = unitI := rfl

/-- Componentwise characterization of the linear distortionless constraint `wᴴ * C = f`
(Eq. (10)). -/
theorem conjTranspose_mul_caponConstraintMat_eq_iff {N : ℕ}
    (w b₀₁ b₀₂ : Matrix (Fin N) (Fin 1) ℍ) :
    wᴴ * caponConstraintMat b₀₁ b₀₂ = caponResponseVec ↔
      wᴴ * b₀₁ = 1 ∧ wᴴ * b₀₂ = quatScalarMat unitI := by
  constructor
  · intro h
    constructor
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i; fin_cases j
      have h0 := congr_fun (congr_fun h 0) 0
      simpa [Matrix.mul_apply] using h0
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i; fin_cases j
      have h1 := congr_fun (congr_fun h 0) 1
      simpa [Matrix.mul_apply] using h1
  · rintro ⟨h₁, h₂⟩
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    · have h0 := congr_fun (congr_fun h₁ 0) 0
      simpa [Matrix.mul_apply] using h0
    · have h1 := congr_fun (congr_fun h₂ 0) 0
      simpa [Matrix.mul_apply] using h1

/-- **Distortionless Signal-of-Interest Recovery Identity** (Eq. (11) in Section III.A):
for any quaternion weight vector `w ∈ ℍ^{N × 1}` satisfying `wᴴ * C = f`, the scalar quaternion
beamformer output `z(t) = (wᴴ * q(t))_{0,0}` recovers the full quaternion signal of interest
`s_0(t) = s_{01}(t) + i s_{02}(t)` undistorted, plus filtered noise and residual interference. -/
theorem beamformerOutput_eq_of_constraint {N M : ℕ}
    (b₁ b₂ : Fin (M + 1) → Matrix (Fin N) (Fin 1) ℍ)
    (s₁ s₂ : Fin (M + 1) → ℂ) (nq w : Matrix (Fin N) (Fin 1) ℍ)
    (hw : wᴴ * caponConstraintMat (b₁ 0) (b₂ 0) = caponResponseVec) :
    (wᴴ * receivedQuatSnapshot b₁ b₂ s₁ s₂ nq) 0 0 =
      quatFromComplexPair (s₁ 0) (s₂ 0) + (wᴴ * nq) 0 0 +
        ∑ m : Fin M, (wᴴ * sourceQuatResponse (b₁ m.succ) (b₂ m.succ)
          (s₁ m.succ) (s₂ m.succ)) 0 0 := by
  obtain ⟨hw₁, hw₂⟩ := (conjTranspose_mul_caponConstraintMat_eq_iff w (b₁ 0) (b₂ 0)).mp hw
  have hsum : (∑ m : Fin (M + 1), sourceQuatResponse (b₁ m) (b₂ m) (s₁ m) (s₂ m)) =
      sourceQuatResponse (b₁ 0) (b₂ 0) (s₁ 0) (s₂ 0) +
        ∑ m : Fin M, sourceQuatResponse (b₁ m.succ) (b₂ m.succ) (s₁ m.succ) (s₂ m.succ) :=
    Fin.sum_univ_succ _
  have hmul : wᴴ * receivedQuatSnapshot b₁ b₂ s₁ s₂ nq =
      wᴴ * sourceQuatResponse (b₁ 0) (b₂ 0) (s₁ 0) (s₂ 0) +
        wᴴ * (∑ m : Fin M, sourceQuatResponse (b₁ m.succ) (b₂ m.succ) (s₁ m.succ) (s₂ m.succ)) +
        wᴴ * nq := by
    rw [receivedQuatSnapshot_def, hsum, Matrix.mul_add, Matrix.mul_add]
  have hsoi : (wᴴ * sourceQuatResponse (b₁ 0) (b₂ 0) (s₁ 0) (s₂ 0)) 0 0 =
      quatFromComplexPair (s₁ 0) (s₂ 0) := by
    have h1' : ∑ j, star (w j 0) * b₁ 0 j 0 = 1 := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hw₁ 0) 0
    have h2' : ∑ j, star (w j 0) * b₂ 0 j 0 = unitI := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hw₂ 0) 0
    calc
      (wᴴ * sourceQuatResponse (b₁ 0) (b₂ 0) (s₁ 0) (s₂ 0)) 0 0
          = ∑ j, star (w j 0) * (b₁ 0 j 0 * jSlice (s₁ 0) + b₂ 0 j 0 * jSlice (s₂ 0)) := by
            simp [Matrix.mul_apply, sourceQuatResponse_apply]
      _ = (∑ j, star (w j 0) * b₁ 0 j 0) * jSlice (s₁ 0) +
            (∑ j, star (w j 0) * b₂ 0 j 0) * jSlice (s₂ 0) := by
            simp [mul_add, mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
      _ = quatFromComplexPair (s₁ 0) (s₂ 0) := by
            rw [h1', h2', one_mul, quatFromComplexPair_def]
  rw [hmul]
  simp only [Matrix.add_apply, Matrix.mul_sum, Matrix.sum_apply, hsoi]
  abel

end Papers.arxiv_1707_08207
