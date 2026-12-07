module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan R. Pote, Bhaskar D. Rao, "Maximum
   Likelihood-based Gridless DoA Estimation Using Structured Covariance Matrix Recovery and SBL
   with Grid Refinement", arXiv:2210.03266 (v1), https://arxiv.org/abs/2210.03266v1, DOI:
   https://doi.org/10.1109/TSP.2023.3254919. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ComplexLogDet
public import PaperLib.Analysis.Toeplitz.VandermondeDecomposition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Parametric Array Manifold, SBL Objective, and Structured Array Covariance

This module defines the shared array-processing and Gaussian maximum-likelihood carriers for
gridless direction-of-arrival (DoA) estimation in `arXiv:2210.03266v1`:

- **Parametric data model, angle-direction bijection, and sample covariance**:
  `angleDirEquiv`, `steeringVec`, `ulaPositions`, `dictionaryMatrix`, `parametricDict`,
  `parametricDict_eq_dictionaryMatrix_angleDirEquiv`, `parametricMeasurement`, `mmvGridMeasurement`,
  `sampleCov`, `posSemidef_sampleCov`, `isHermitian_sampleCov`.
- **SBL covariance and Gaussian negative log-likelihood**: `sblCov`, `isHermitian_sblCov`,
  `posSemidef_sblCov`, `posDef_sblCov`, `gaussNegLogLik`, `sblCost`.
- **Uniform-grid arrays, structured covariance operator, and `StructCovMLE` cost**:
  `UniformGridArray`, `ulaGridArray`, `realPositions`, `structCovMat`,
  `structCovMat_ulaGridArray`, `structCovMat_eq_submatrix_toeplitzFromFirstRow`,
  `posSemidef_structCovMat_of_posSemidef_toeplitzFromFirstRow`, `structCovMat_steering_sum_eq`,
  `structCovMLECost`, `StructCovFeasible`, `structCovFeasible_of_pos`.

## Source correspondence

- `main.tex` Section I and Section II.A: parametric and grid-based multi-snapshot models,
  angle-to-direction
  bijection `u = sin θ` on `[-π / 2, π / 2) ↔ [-1, 1)`, steering vectors, sample covariance, and
  SBL objective.
- `main.tex` Section II.C and Section III.B: missing-sensor uniform-grid arrays, structured
  covariance operator `T(v)` on canonical `Matrix.toeplitzFromFirstRow`, and structured covariance
  maximum-likelihood objective.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2210_03266

/-! ### 1. Parametric Array Manifold, Angle-to-Direction Bijection & Sample Covariance -/

section ArrayManifold

private lemma sin_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)) :
    Real.sin θ ∈ Set.Ico (-1 : ℝ) 1 := by
  refine ⟨Real.neg_one_le_sin θ, ?_⟩
  rw [← Real.arcsin_lt_pi_div_two, Real.arcsin_sin (by linarith [hθ.1]) hθ.2.le]
  exact hθ.2

private lemma arcsin_mem_Ico {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) :
    Real.arcsin u ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2) := by
  refine ⟨?_, Real.arcsin_lt_pi_div_two.mpr hu.2⟩
  rw [neg_div]
  exact Real.neg_pi_div_two_le_arcsin u

/-- Bijection `u = sin θ` between physical arrival angles `[-π / 2, π / 2)` and directional cosines
`[-1, 1)` (`main.tex` Section II.A). -/
def angleDirEquiv : Set.Ico (-Real.pi / 2) (Real.pi / 2) ≃ Set.Ico (-1 : ℝ) 1 where
  toFun θ := ⟨Real.sin θ.1, sin_mem_Ico θ.2⟩
  invFun u := ⟨Real.arcsin u.1, arcsin_mem_Ico u.2⟩
  left_inv θ := Subtype.ext (Real.arcsin_sin (by linarith [θ.2.1]) θ.2.2.le)
  right_inv u := Subtype.ext (Real.sin_arcsin u.2.1 u.2.2.le)

/-- Forward evaluation of `angleDirEquiv`. -/
@[simp, grind =]
theorem coe_angleDirEquiv (θ : Set.Ico (-Real.pi / 2) (Real.pi / 2)) :
    (angleDirEquiv θ : ℝ) = Real.sin θ.1 := by
  rfl

/-- Inverse evaluation of `angleDirEquiv`. -/
@[simp, grind =]
theorem coe_angleDirEquiv_symm (u : Set.Ico (-1 : ℝ) 1) :
    (angleDirEquiv.symm u : ℝ) = Real.arcsin u.1 := by
  rfl

/-- Narrowband linear array steering vector at normalized sensor positions `p : Fin M → ℝ` and
directional cosine `u : ℝ`. -/
def steeringVec {M : ℕ} (p : Fin M → ℝ) (u : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (-(p m : ℂ) * Real.pi * Complex.I * u)

/-- Definitional expansion of `steeringVec`. -/
theorem steeringVec_def {M : ℕ} (p : Fin M → ℝ) (u : ℝ) :
    steeringVec p u = fun m ↦ Complex.exp (-(p m : ℂ) * Real.pi * Complex.I * u) := by
  rfl

/-- Entrywise evaluation of `steeringVec`. -/
@[simp, grind =]
theorem steeringVec_apply {M : ℕ} (p : Fin M → ℝ) (u : ℝ) (m : Fin M) :
    steeringVec p u m = Complex.exp (-(p m : ℂ) * Real.pi * Complex.I * u) := by
  rfl

/-- Every entry of `steeringVec` has unit modulus. -/
theorem norm_steeringVec_apply {M : ℕ} (p : Fin M → ℝ) (u : ℝ) (m : Fin M) :
    ‖steeringVec p u m‖ = 1 := by
  rw [steeringVec_apply, show -(p m : ℂ) * Real.pi * Complex.I * u =
    ((-p m * Real.pi * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-p m * Real.pi * u)

/-- On a nonempty array (`NeZero M`), `steeringVec p u` is nonzero. -/
theorem steeringVec_ne_zero {M : ℕ} [NeZero M] (p : Fin M → ℝ) (u : ℝ) :
    steeringVec p u ≠ 0 := by
  intro h0
  have h1 := norm_steeringVec_apply p u 0
  rw [h0, Pi.zero_apply, norm_zero] at h1
  exact zero_ne_one h1

/-- Half-wavelength normalized sensor positions `(0, 1, ..., M - 1)` of an `M`-element uniform
linear array (ULA). -/
def ulaPositions (M : ℕ) : Fin M → ℝ := fun m : Fin M ↦ (m : ℝ)

/-- Definitional expansion of `ulaPositions`. -/
theorem ulaPositions_def (M : ℕ) : ulaPositions M = fun m : Fin M ↦ (m : ℝ) := by rfl

/-- Entrywise evaluation of `ulaPositions`. -/
@[simp, grind =]
theorem ulaPositions_apply (M : ℕ) (m : Fin M) : ulaPositions M m = (m : ℝ) := by rfl

/-- On a uniform linear array, `steeringVec (ulaPositions M) u` coincides with the Vandermonde
steering vector `Matrix.toeplitzSteeringVec M (exp (-u * π * I))`. -/
theorem steeringVec_ulaPositions_eq_toeplitzSteeringVec (M : ℕ) (u : ℝ) :
    steeringVec (ulaPositions M) u =
      Matrix.toeplitzSteeringVec M (Complex.exp (-(u : ℂ) * Real.pi * Complex.I)) := by
  ext m
  rw [steeringVec_apply, ulaPositions_apply, Matrix.toeplitzSteeringVec_apply,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Overcomplete array manifold dictionary matrix whose `g`-th column is `steeringVec p (u g)`. -/
def dictionaryMatrix {M G : ℕ} (p : Fin M → ℝ) (u : Fin G → ℝ) : Matrix (Fin M) (Fin G) ℂ :=
  Matrix.of fun m g ↦ steeringVec p (u g) m

/-- Definitional expansion of `dictionaryMatrix`. -/
theorem dictionaryMatrix_def {M G : ℕ} (p : Fin M → ℝ) (u : Fin G → ℝ) :
    dictionaryMatrix p u = Matrix.of fun m g ↦ steeringVec p (u g) m := by
  rfl

/-- Entrywise evaluation of `dictionaryMatrix`. -/
@[simp, grind =]
theorem dictionaryMatrix_apply {M G : ℕ} (p : Fin M → ℝ) (u : Fin G → ℝ) (m : Fin M) (g : Fin G) :
    dictionaryMatrix p u m g = steeringVec p (u g) m := by
  rfl

/-- Parametric array manifold matrix `Φ_θ` evaluated at physical arrival angles `θ : Fin K → ℝ` via
`u_k = sin θ_k` (`main.tex` `\label{eq:parmodl}`). -/
def parametricDict {M K : ℕ} (p : Fin M → ℝ) (θ : Fin K → ℝ) : Matrix (Fin M) (Fin K) ℂ :=
  dictionaryMatrix p (fun k ↦ Real.sin (θ k))

/-- Definitional expansion of `parametricDict`. -/
theorem parametricDict_def {M K : ℕ} (p : Fin M → ℝ) (θ : Fin K → ℝ) :
    parametricDict p θ = dictionaryMatrix p (fun k ↦ Real.sin (θ k)) := by
  rfl

/-- Entrywise evaluation of `parametricDict`. -/
@[simp, grind =]
theorem parametricDict_apply {M K : ℕ} (p : Fin M → ℝ) (θ : Fin K → ℝ) (m : Fin M) (k : Fin K) :
    parametricDict p θ m k = steeringVec p (Real.sin (θ k)) m := by
  rfl

/-- Compatibility of `parametricDict` with the angle-direction bijection `angleDirEquiv`. -/
theorem parametricDict_eq_dictionaryMatrix_angleDirEquiv {M K : ℕ} (p : Fin M → ℝ)
    (θ : Fin K → Set.Ico (-Real.pi / 2) (Real.pi / 2)) :
    parametricDict p (fun k ↦ (θ k).1) =
      dictionaryMatrix p (fun k ↦ (angleDirEquiv (θ k)).1) := by
  rfl

/-- Parametric multi-snapshot measurement model `y_l = Φ_θ x_l + n_l` (`0 ≤ l < L`). -/
def parametricMeasurement {M K L : ℕ} (p : Fin M → ℝ) (θ : Fin K → ℝ)
    (x : Fin L → Fin K → ℂ) (noise : Fin L → Fin M → ℂ) : Fin L → Fin M → ℂ :=
  fun l ↦ parametricDict p θ *ᵥ x l + noise l

/-- Definitional expansion of `parametricMeasurement`. -/
theorem parametricMeasurement_def {M K L : ℕ} (p : Fin M → ℝ) (θ : Fin K → ℝ)
    (x : Fin L → Fin K → ℂ) (noise : Fin L → Fin M → ℂ) :
    parametricMeasurement p θ x noise = fun l ↦ parametricDict p θ *ᵥ x l + noise l := by
  rfl

/-- Snapshot evaluation of `parametricMeasurement`. -/
@[simp, grind =]
theorem parametricMeasurement_apply {M K L : ℕ} (p : Fin M → ℝ) (θ : Fin K → ℝ)
    (x : Fin L → Fin K → ℂ) (noise : Fin L → Fin M → ℂ) (l : Fin L) :
    parametricMeasurement p θ x noise l = parametricDict p θ *ᵥ x l + noise l := by
  rfl

/-- Grid-discretized multiple-measurement-vector (MMV) model `y_l = Φ x̄_l + n̄_l`. -/
def mmvGridMeasurement {M G L : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (xBar : Fin L → Fin G → ℂ) (noiseBar : Fin L → Fin M → ℂ) : Fin L → Fin M → ℂ :=
  fun l ↦ Φ *ᵥ xBar l + noiseBar l

/-- Definitional expansion of `mmvGridMeasurement`. -/
theorem mmvGridMeasurement_def {M G L : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (xBar : Fin L → Fin G → ℂ) (noiseBar : Fin L → Fin M → ℂ) :
    mmvGridMeasurement Φ xBar noiseBar = fun l ↦ Φ *ᵥ xBar l + noiseBar l := by
  rfl

/-- Snapshot evaluation of `mmvGridMeasurement`. -/
@[simp, grind =]
theorem mmvGridMeasurement_apply {M G L : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ)
    (xBar : Fin L → Fin G → ℂ) (noiseBar : Fin L → Fin M → ℂ) (l : Fin L) :
    mmvGridMeasurement Φ xBar noiseBar l = Φ *ᵥ xBar l + noiseBar l := by
  rfl

/-- Sample covariance matrix `(1 / L) ∑_{l < L} y_l y_l^H` of `L` snapshots in `ℂ^M`. -/
def sampleCov {M L : ℕ} (Y : Fin L → Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ((1 / (L : ℝ) : ℝ) : ℂ) • ∑ l : Fin L, Matrix.vecMulVec (Y l) (star (Y l))

/-- Definitional expansion of `sampleCov`. -/
theorem sampleCov_def {M L : ℕ} (Y : Fin L → Fin M → ℂ) :
    sampleCov Y = ((1 / (L : ℝ) : ℝ) : ℂ) • ∑ l : Fin L, Matrix.vecMulVec (Y l) (star (Y l)) := by
  rfl

/-- Every sample covariance matrix `sampleCov Y` is positive semidefinite. -/
theorem posSemidef_sampleCov {M L : ℕ} (Y : Fin L → Fin M → ℂ) : (sampleCov Y).PosSemidef := by
  rw [sampleCov_def]
  have hsum : (∑ l : Fin L, Matrix.vecMulVec (Y l) (star (Y l))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun l _ ↦ Matrix.posSemidef_vecMulVec_self_star (Y l)
  exact hsum.smul (Complex.zero_le_real.mpr (by positivity))

/-- Every sample covariance matrix `sampleCov Y` is Hermitian. -/
theorem isHermitian_sampleCov {M L : ℕ} (Y : Fin L → Fin M → ℂ) : (sampleCov Y).IsHermitian :=
  (posSemidef_sampleCov Y).isHermitian

end ArrayManifold

/-! ### 2. SBL Covariance Model & Gaussian Negative Log-Likelihood -/

section SBLModel

/-- Parameterized SBL measurement covariance model `Φ diag(γ) Φ^H + λ I`. -/
def sblCov {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (γ : Fin G → ℝ) (lam : ℝ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Φ * Matrix.diagonal (fun g ↦ (γ g : ℂ)) * Φᴴ + (lam : ℂ) • 1

/-- Definitional expansion of `sblCov`. -/
theorem sblCov_def {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (γ : Fin G → ℝ) (lam : ℝ) :
    sblCov Φ γ lam = Φ * Matrix.diagonal (fun g ↦ (γ g : ℂ)) * Φᴴ + (lam : ℂ) • 1 := by
  rfl

/-- `sblCov Φ γ lam` is Hermitian for all real vectors `γ` and real scalars `lam`. -/
theorem isHermitian_sblCov {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (γ : Fin G → ℝ) (lam : ℝ) :
    (sblCov Φ γ lam).IsHermitian := by
  rw [sblCov_def]
  have hD : (Matrix.diagonal (fun g ↦ (γ g : ℂ))).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hI : (((lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  exact (Matrix.isHermitian_mul_mul_conjTranspose Φ hD).add hI

/-- When `∀ g, 0 ≤ γ g` and `0 ≤ lam`, `sblCov Φ γ lam` is positive semidefinite. -/
theorem posSemidef_sblCov {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) {γ : Fin G → ℝ}
    (hγ : ∀ g, 0 ≤ γ g) {lam : ℝ} (hlam : 0 ≤ lam) : (sblCov Φ γ lam).PosSemidef := by
  rw [sblCov_def]
  have hD : (Matrix.diagonal (fun g ↦ (γ g : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun g ↦ Complex.zero_le_real.mpr (hγ g)
  have hsig : (Φ * Matrix.diagonal (fun g ↦ (γ g : ℂ)) * Φᴴ).PosSemidef :=
    hD.mul_mul_conjTranspose_same Φ
  have hnoise : ((lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hlam)
  exact hsig.add hnoise

/-- When `∀ g, 0 ≤ γ g` and `0 < lam`, `sblCov Φ γ lam` is positive definite. -/
theorem posDef_sblCov {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) {γ : Fin G → ℝ}
    (hγ : ∀ g, 0 ≤ γ g) {lam : ℝ} (hlam : 0 < lam) : (sblCov Φ γ lam).PosDef := by
  rw [sblCov_def, add_comm]
  have hD : (Matrix.diagonal (fun g ↦ (γ g : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun g ↦ Complex.zero_le_real.mpr (hγ g)
  have hsig : (Φ * Matrix.diagonal (fun g ↦ (γ g : ℂ)) * Φᴴ).PosSemidef :=
    hD.mul_mul_conjTranspose_same Φ
  have hnoise : ((lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
    simpa [Complex.real_smul] using (Matrix.PosDef.one (n := Fin M) (R := ℂ)).smul hlam
  exact hnoise.add_posSemidef hsig

/-- Gaussian negative log-likelihood objective `log Re det(C) + Re tr(C⁻¹ R)`. -/
def gaussNegLogLik {M : ℕ} (C R : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Real.log (Complex.re C.det) + Complex.re (C⁻¹ * R).trace

/-- Definitional expansion of `gaussNegLogLik`. -/
theorem gaussNegLogLik_def {M : ℕ} (C R : Matrix (Fin M) (Fin M) ℂ) :
    gaussNegLogLik C R = Real.log (Complex.re C.det) + Complex.re (C⁻¹ * R).trace := by
  rfl

/-- Sparse Bayesian learning (SBL) negative log-likelihood objective in `(γ, lam)`. -/
def sblCost {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (R : Matrix (Fin M) (Fin M) ℂ)
    (γ : Fin G → ℝ) (lam : ℝ) : ℝ :=
  gaussNegLogLik (sblCov Φ γ lam) R

/-- Definitional expansion of `sblCost`. -/
theorem sblCost_def {M G : ℕ} (Φ : Matrix (Fin M) (Fin G) ℂ) (R : Matrix (Fin M) (Fin M) ℂ)
    (γ : Fin G → ℝ) (lam : ℝ) :
    sblCost Φ R γ lam = gaussNegLogLik (sblCov Φ γ lam) R := by
  rfl

end SBLModel

/-! ### 3. Structured Linear Array Operator & StructCovMLE Objective -/

section StructuredArrayOperator

/-- Non-uniform linear array of `M` sensors placed at strictly increasing nonnegative integer
multiples of the half-wavelength unit spacing starting at `0`, with aperture
`M_apt = pos (M - 1) + 1`. -/
@[ext]
structure UniformGridArray (M : ℕ) : Type where
  /-- Integer aperture `M_apt` of the array. -/
  aperture : ℕ
  /-- Positivity of `aperture`. -/
  aperture_pos : 0 < aperture
  /-- Strictly increasing normalized integer sensor positions. -/
  pos : Fin M → ℕ
  /-- Reference sensor at index `0` sits at position `0` when `0 < M`. -/
  pos_zero : ∀ h : 0 < M, pos ⟨0, h⟩ = 0
  /-- Strict monotonicity of sensor positions. -/
  strictMono : StrictMono pos
  /-- Aperture bound `pos i < aperture` for every sensor `i`. -/
  pos_lt : ∀ i, pos i < aperture
  /-- Exact aperture identity `pos (M - 1) + 1 = aperture` when `0 < M`. -/
  pos_last : ∀ h : 0 < M, pos ⟨M - 1, Nat.sub_lt h zero_lt_one⟩ + 1 = aperture

/-- Canonical uniform linear array (ULA) of `M > 0` sensors at positions `0, 1, ..., M - 1`. -/
@[expose]
def ulaGridArray (M : ℕ) (hM : 0 < M) : UniformGridArray M where
  aperture := M
  aperture_pos := hM
  pos := fun i ↦ i.1
  pos_zero := fun _ ↦ rfl
  strictMono := fun _ _ h ↦ h
  pos_lt := fun i ↦ i.isLt
  pos_last := fun h ↦ Nat.sub_add_cancel h

@[simp, grind =]
theorem ulaGridArray_aperture (M : ℕ) (hM : 0 < M) : (ulaGridArray M hM).aperture = M := rfl

@[simp, grind =]
theorem ulaGridArray_pos (M : ℕ) (hM : 0 < M) (i : Fin M) : (ulaGridArray M hM).pos i = i.1 := rfl

/-- Real-valued sensor positions `i ↦ (A.pos i : ℝ)` associated with `A : UniformGridArray M`. -/
def realPositions {M : ℕ} (A : UniformGridArray M) : Fin M → ℝ :=
  fun i ↦ (A.pos i : ℝ)

/-- Definitional expansion of `realPositions`. -/
theorem realPositions_def {M : ℕ} (A : UniformGridArray M) :
    realPositions A = fun i ↦ (A.pos i : ℝ) := by
  rfl

/-- Entrywise evaluation of `realPositions`. -/
@[simp, grind =]
theorem realPositions_apply {M : ℕ} (A : UniformGridArray M) (i : Fin M) :
    realPositions A i = (A.pos i : ℝ) := by
  rfl

/-- For `ulaGridArray M hM`, `realPositions` agrees with `ulaPositions M`. -/
theorem realPositions_ulaGridArray (M : ℕ) (hM : 0 < M) :
    realPositions (ulaGridArray M hM) = ulaPositions M := by
  rfl

/-- Structured covariance matrix `T(v) : Matrix (Fin M) (Fin M) ℂ` associated with a uniform-grid
array `A : UniformGridArray M` and coarray lag vector `v : Fin A.aperture → ℂ`. -/
def structCovMat {M : ℕ} (A : UniformGridArray M) (v : Fin A.aperture → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦
    if i ≤ j then
      v ⟨Int.natAbs ((A.pos i : ℤ) - A.pos j),
        by have := A.pos_lt i; have := A.pos_lt j; omega⟩
    else
      star (v ⟨Int.natAbs ((A.pos i : ℤ) - A.pos j),
        by have := A.pos_lt i; have := A.pos_lt j; omega⟩)

/-- Definitional expansion of `structCovMat`. -/
theorem structCovMat_def {M : ℕ} (A : UniformGridArray M) (v : Fin A.aperture → ℂ) :
    structCovMat A v = Matrix.of fun i j ↦
      if i ≤ j then
        v ⟨Int.natAbs ((A.pos i : ℤ) - A.pos j),
          by have := A.pos_lt i; have := A.pos_lt j; omega⟩
      else
        star (v ⟨Int.natAbs ((A.pos i : ℤ) - A.pos j),
          by have := A.pos_lt i; have := A.pos_lt j; omega⟩) := by
  rfl

/-- Upper-triangular and diagonal entry formula for `structCovMat`. -/
@[simp, grind =]
theorem structCovMat_apply_le {M : ℕ} (A : UniformGridArray M) (v : Fin A.aperture → ℂ)
    {i j : Fin M} (hij : i ≤ j) :
    structCovMat A v i j = v ⟨A.pos j - A.pos i, by have := A.pos_lt j; omega⟩ := by
  rw [structCovMat_def, Matrix.of_apply]
  split_ifs
  have hle : A.pos i ≤ A.pos j := A.strictMono.monotone hij
  congr 1
  exact Fin.ext (by dsimp; omega)

/-- Strict lower-triangular entry formula for `structCovMat`. -/
@[simp, grind =]
theorem structCovMat_apply_lt {M : ℕ} (A : UniformGridArray M) (v : Fin A.aperture → ℂ)
    {i j : Fin M} (hij : j < i) :
    structCovMat A v i j = star (v ⟨A.pos i - A.pos j, by have := A.pos_lt i; omega⟩) := by
  rw [structCovMat_def, Matrix.of_apply]
  split_ifs with hle
  · exact absurd hle (not_le.mpr hij)
  · have hlt : A.pos j < A.pos i := A.strictMono hij
    congr 2
    exact Fin.ext (by dsimp; omega)

/-- Diagonal entry formula for `structCovMat`. -/
theorem structCovMat_diag {M : ℕ} (A : UniformGridArray M) (v : Fin A.aperture → ℂ) (i : Fin M) :
    structCovMat A v i i = v ⟨0, A.aperture_pos⟩ := by
  rw [structCovMat_apply_le A v le_rfl]
  congr 1
  exact Fin.ext (Nat.sub_self (A.pos i))

/-- On a full ULA with no missing sensors, `structCovMat` reduces to `Matrix.toeplitzFromFirstRow`.
-/
theorem structCovMat_ulaGridArray {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ) :
    structCovMat (ulaGridArray M hM) v = Matrix.toeplitzFromFirstRow M v := by
  ext i j
  by_cases hij : i ≤ j
  · rw [structCovMat_apply_le (ulaGridArray M hM) v hij,
      Matrix.toeplitzFromFirstRow_apply_le v hij]
    rfl
  · have hlt : j < i := lt_of_not_ge hij
    rw [structCovMat_apply_lt (ulaGridArray M hM) v hlt,
      Matrix.toeplitzFromFirstRow_apply_lt v hlt]
    rfl

/-- `structCovMat A v` is the principal submatrix of `Matrix.toeplitzFromFirstRow A.aperture v`
indexed by `i ↦ ⟨A.pos i, A.pos_lt i⟩`. -/
theorem structCovMat_eq_submatrix_toeplitzFromFirstRow {M : ℕ} (A : UniformGridArray M)
    (v : Fin A.aperture → ℂ) :
    structCovMat A v =
      (Matrix.toeplitzFromFirstRow A.aperture v).submatrix (fun i ↦ ⟨A.pos i, A.pos_lt i⟩)
        (fun i ↦ ⟨A.pos i, A.pos_lt i⟩) := by
  ext i j
  rw [Matrix.submatrix_apply]
  by_cases hij : i ≤ j
  · have hij' : (⟨A.pos i, A.pos_lt i⟩ : Fin A.aperture) ≤ ⟨A.pos j, A.pos_lt j⟩ :=
      Fin.le_def.mpr (A.strictMono.monotone hij)
    rw [structCovMat_apply_le A v hij, Matrix.toeplitzFromFirstRow_apply_le v hij']
  · have hlt : j < i := lt_of_not_ge hij
    have hlt' : (⟨A.pos j, A.pos_lt j⟩ : Fin A.aperture) < ⟨A.pos i, A.pos_lt i⟩ :=
      Fin.lt_def.mpr (A.strictMono hlt)
    rw [structCovMat_apply_lt A v hlt, Matrix.toeplitzFromFirstRow_apply_lt v hlt']

@[simp, grind =]
theorem structCovMat_zero {M : ℕ} (A : UniformGridArray M) : structCovMat A 0 = 0 := by
  ext i j
  by_cases hij : i ≤ j
  · simp [structCovMat_apply_le A 0 hij]
  · simp [structCovMat_apply_lt A 0 (lt_of_not_ge hij)]

/-- Additivity of `structCovMat` in the coarray lag vector `v`. -/
theorem structCovMat_add {M : ℕ} (A : UniformGridArray M) (v w : Fin A.aperture → ℂ) :
    structCovMat A (v + w) = structCovMat A v + structCovMat A w := by
  ext i j
  by_cases hij : i ≤ j
  · simp [structCovMat_apply_le A _ hij]
  · simp [structCovMat_apply_lt A _ (lt_of_not_ge hij)]

/-- Subtraction linearity of `structCovMat` in the coarray lag vector `v`. -/
theorem structCovMat_sub {M : ℕ} (A : UniformGridArray M) (v w : Fin A.aperture → ℂ) :
    structCovMat A (v - w) = structCovMat A v - structCovMat A w := by
  ext i j
  by_cases hij : i ≤ j
  · simp [structCovMat_apply_le A _ hij]
  · simp [structCovMat_apply_lt A _ (lt_of_not_ge hij)]

/-- Real-scalar homogeneity of `structCovMat` in the coarray lag vector `v`. -/
theorem structCovMat_real_smul {M : ℕ} (A : UniformGridArray M) (c : ℝ) (v : Fin A.aperture → ℂ) :
    structCovMat A ((c : ℂ) • v) = (c : ℂ) • structCovMat A v := by
  ext i j
  by_cases hij : i ≤ j
  · simp [structCovMat_apply_le A _ hij]
  · simp [structCovMat_apply_lt A _ (lt_of_not_ge hij)]

/-- Positive semidefiniteness of the aperture-level Toeplitz matrix
`Matrix.toeplitzFromFirstRow A.aperture v` implies positive semidefiniteness of `structCovMat A v`.
-/
theorem posSemidef_structCovMat_of_posSemidef_toeplitzFromFirstRow {M : ℕ} (A : UniformGridArray M)
    {v : Fin A.aperture → ℂ} (hv : (Matrix.toeplitzFromFirstRow A.aperture v).PosSemidef) :
    (structCovMat A v).PosSemidef := by
  rw [structCovMat_eq_submatrix_toeplitzFromFirstRow]
  exact Matrix.PosSemidef.submatrix hv _

/-- Positive semidefiniteness of `Matrix.toeplitzFromFirstRow A.aperture v` implies
`structCovMat A v` is Hermitian. -/
theorem isHermitian_structCovMat_of_posSemidef_toeplitzFromFirstRow {M : ℕ}
    (A : UniformGridArray M) {v : Fin A.aperture → ℂ}
    (hv : (Matrix.toeplitzFromFirstRow A.aperture v).PosSemidef) :
    (structCovMat A v).IsHermitian :=
  (posSemidef_structCovMat_of_posSemidef_toeplitzFromFirstRow A hv).isHermitian

/-- **Structured steering-sum identity**: for any `K` sources at directional cosines `u : Fin K → ℝ`
with powers `p : Fin K → ℝ`, the array signal covariance `Φ diag(p) Φ^H` on `A` equals
`structCovMat A v` where `v d = ∑ k, p k * exp (d * π * I * u k)`. -/
theorem structCovMat_steering_sum_eq {M K : ℕ} (A : UniformGridArray M)
    (u : Fin K → ℝ) (p : Fin K → ℝ) :
    let Φ := dictionaryMatrix (realPositions A) u
    let v : Fin A.aperture → ℂ :=
      fun d ↦ ∑ k : Fin K, (p k : ℂ) * Complex.exp ((d : ℂ) * Real.pi * Complex.I * u k)
    Φ * Matrix.diagonal (fun k ↦ (p k : ℂ)) * Φᴴ = structCovMat A v := by
  intro Φ v
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Φ, dictionaryMatrix_apply, steeringVec_apply, realPositions_apply, Complex.ofReal_natCast]
  have hterm : ∀ k : Fin K,
      Complex.exp (-(A.pos i : ℂ) * Real.pi * Complex.I * u k) * (p k : ℂ) *
        star (Complex.exp (-(A.pos j : ℂ) * Real.pi * Complex.I * u k)) =
      (p k : ℂ) * Complex.exp (((A.pos j : ℂ) - A.pos i) * Real.pi * Complex.I * u k) := by
    intro k
    have hstar : star (Complex.exp (-(A.pos j : ℂ) * Real.pi * Complex.I * u k)) =
        Complex.exp ((A.pos j : ℂ) * Real.pi * Complex.I * u k) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hstar, mul_comm _ (p k : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  by_cases hij : i ≤ j
  · rw [structCovMat_apply_le A v hij]
    have hle : A.pos i ≤ A.pos j := A.strictMono.monotone hij
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    rw [Nat.cast_sub hle]
  · have hlt : j < i := lt_of_not_ge hij
    rw [structCovMat_apply_lt A v hlt]
    have hlt' : A.pos j < A.pos i := A.strictMono hlt
    simp only [v, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm _ (p k : ℂ)]
    congr 1
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I]
    rw [Nat.cast_sub hlt'.le]
    ring

/-- Structured covariance maximum-likelihood negative log-likelihood objective in `(v, lam)`. -/
def structCovMLECost {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (v : Fin A.aperture → ℂ) (lam : ℝ) : ℝ :=
  gaussNegLogLik (structCovMat A v + (lam : ℂ) • 1) R

/-- Definitional expansion of `structCovMLECost`. -/
theorem structCovMLECost_def {M : ℕ} (A : UniformGridArray M) (R : Matrix (Fin M) (Fin M) ℂ)
    (v : Fin A.aperture → ℂ) (lam : ℝ) :
    structCovMLECost A R v lam = gaussNegLogLik (structCovMat A v + (lam : ℂ) • 1) R := by
  rfl

/-- Feasibility predicate for the structured covariance MLE problem:
`Matrix.toeplitzFromFirstRow A.aperture v` is positive semidefinite, `0 ≤ lam`, and
`structCovMat A v + lam • 1` is positive definite. -/
def StructCovFeasible {M : ℕ} (A : UniformGridArray M) (v : Fin A.aperture → ℂ) (lam : ℝ) : Prop :=
  (Matrix.toeplitzFromFirstRow A.aperture v).PosSemidef ∧ 0 ≤ lam ∧
    (structCovMat A v + (lam : ℂ) • 1).PosDef

/-- Definitional expansion of `StructCovFeasible`. -/
theorem structCovFeasible_def {M : ℕ} (A : UniformGridArray M) (v : Fin A.aperture → ℂ) (lam : ℝ) :
    StructCovFeasible A v lam ↔
      (Matrix.toeplitzFromFirstRow A.aperture v).PosSemidef ∧ 0 ≤ lam ∧
        (structCovMat A v + (lam : ℂ) • 1).PosDef :=
  Iff.rfl

/-- Whenever `(Matrix.toeplitzFromFirstRow A.aperture v).PosSemidef` and `0 < lam`,
`StructCovFeasible A v lam` holds. -/
theorem structCovFeasible_of_pos {M : ℕ} (A : UniformGridArray M) {v : Fin A.aperture → ℂ}
    (hv : (Matrix.toeplitzFromFirstRow A.aperture v).PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    StructCovFeasible A v lam := by
  refine ⟨hv, hlam.le, ?_⟩
  have hT : (structCovMat A v).PosSemidef :=
    posSemidef_structCovMat_of_posSemidef_toeplitzFromFirstRow A hv
  have hnoise : ((lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := by
    simpa [Complex.real_smul] using (Matrix.PosDef.one (n := Fin M) (R := ℂ)).smul hlam
  rw [add_comm]
  exact hnoise.add_posSemidef hT

end StructuredArrayOperator

end Papers.arxiv_2210_03266
