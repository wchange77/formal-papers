module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Ashiqur Rahman, Raymond A. Yeh, "Group
   Downsampling with Equivariant Anti-aliasing", arXiv:2504.17258 (v1),
   https://arxiv.org/abs/2504.17258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17258.FourierSampling
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Basic.Real.Basic

/-!
# Equivariant Anti-Aliasing, Reynolds Operator, and Group-Equivariant Convolutions

This module formalizes the equivariant anti-aliasing framework from Section 4.2, Section 5, and
Appendices A.1.3 and A.4 of Rahman and Yeh, *Group Downsampling with Equivariant Anti-aliasing*
(`arXiv:2504.17258v1`), under standard Lean axioms.

## Main definitions

* `IsMatrixEquivariant`, `regularMatrix`, `conjMatrixRep`, `fourierRegularMatrix`, `spectralProj`:
  matrix equivariance, left-regular matrix representations, conjugated representations, and
  spectral anti-aliasing projectors.
* `vecRow`, `matrixRep`, `reynoldsLinearOp`, `tensorConjRep`, `reynoldsTensorMatrix`,
  `equivarianceObjective`: row-major vectorization, the Reynolds projection operator on linear
  maps and its Kronecker matrix realization, and the squared equivariance penalty.
* `cayleySimpleGraph`, `cayleyLaplacian`, `smoothSelectionObjective`, `antiAliasingObjective`:
  Cayley graph Laplacian, smoothness penalty, and full anti-aliasing objective.
* `semidirectAct`, `liftingConv`, `groupConv`, `IsRealRegularEquivariant`, `fiberAntiAlias`,
  `equivarianceError`: semidirect product lifting and group convolutions, fiberwise anti-aliasing
  on group feature maps, and empirical equivariance error.

## Main statements

* `isMatrixEquivariant_conj_iff`, `isMatrixEquivariant_signalProj_iff_spectral`,
  `isMatrixEquivariant_signalBandProj_iff_fourierBandProj`: equivalence between signal-domain and
  Fourier-domain equivariance of the anti-aliasing projector.
* `vecRow_mul_conj_eq_kronecker_mulVec`, `reynoldsTensorMatrix_mulVec_eq_vecRow_reynoldsLinearOp`,
  `isMatrixEquivariant_iff_reynoldsTensorMatrix_mulVec`, `equivarianceObjective_eq_zero_iff`:
  Kronecker vectorization, identification with `Representation.averageMap` on
  `Representation.linHom`, and characterization of equivariance as the `1`-eigenspace of the
  Reynolds operator.
* `cayleyLaplacian_quadratic_nonneg`, `smoothSelectionObjective_nonneg`,
  `antiAliasingObjective_nonneg`, `exists_feasible_antiAliasingMap`,
  `equivarianceObjective_fourierBandProj_top_eq_zero`: PSD quadratic forms, nonnegativity,
  existence of feasible perfect-reconstruction maps, and exact zero-equivariance-error witness on
  the full subgroup.
* `liftingConv_equivariant`, `groupConv_equivariant`, `fiberAntiAlias_semidirect_equivariant`,
  `equivarianceError_eq_zero_iff`: left-translation equivariance of lifting, group convolution, and
  fiberwise anti-aliasing, and zero-error characterization.
-/

public section

namespace Papers.arxiv_2504_17258

open MeasureTheory TauCeti
open scoped Matrix Kronecker

private lemma sum_mulVec {ι m n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    (s : Finset ι) (A : ι → Matrix m n R) (x : n → R) :
    (∑ i ∈ s, A i) *ᵥ x = ∑ i ∈ s, A i *ᵥ x := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-! ### 1. Spectral equivariance and regular matrix representations -/

section SpectralEquivariance

/-- A matrix `W : Matrix m n ℂ` is equivariant with respect to matrix representations `ρU` on
the domain and `ρU'` on the codomain if `W * ρU g = ρU' g * W` for every `g : G`. -/
def IsMatrixEquivariant {G m n : Type*} [Group G] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) : Prop :=
  ∀ g : G, W * ρU g = ρU' g * W

/-- Definitional unfolding of `IsMatrixEquivariant`. -/
theorem isMatrixEquivariant_def {G m n : Type*} [Group G] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) :
    IsMatrixEquivariant ρU' ρU W ↔ ∀ g : G, W * ρU g = ρU' g * W :=
  (Iff.rfl)

/-- Equivariance characterization of `IsMatrixEquivariant`. -/
@[simp]
theorem isMatrixEquivariant_iff {G m n : Type*} [Group G] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {ρU' : G →* Matrix m m ℂ} {ρU : G →* Matrix n n ℂ} {W : Matrix m n ℂ} :
    IsMatrixEquivariant ρU' ρU W ↔ ∀ g : G, W * ρU g = ρU' g * W :=
  (Iff.rfl)

/-- Matrix equivariance is equivalent to intertwining matrix-vector multiplication on all
vectors. -/
theorem isMatrixEquivariant_mulVec_iff {G m n : Type*} [Group G] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {ρU' : G →* Matrix m m ℂ} {ρU : G →* Matrix n n ℂ} {W : Matrix m n ℂ} :
    IsMatrixEquivariant ρU' ρU W ↔
      ∀ (g : G) (v : n → ℂ), W *ᵥ (ρU g *ᵥ v) = ρU' g *ᵥ (W *ᵥ v) := by
  constructor
  · intro hW g v
    rw [Matrix.mulVec_mulVec, hW g, ← Matrix.mulVec_mulVec]
  · intro hW g
    ext i j
    have h := congrFun (hW g (Pi.single j (1 : ℂ))) i
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.col_apply] at h

/-- The left regular matrix representation `G →* Matrix G G ℂ`, whose matrix-vector action on
signals `G → ℂ` sends `x` to `u ↦ x (g⁻¹ * u)`. -/
def regularMatrix (G : Type*) [Group G] [Fintype G] [DecidableEq G] : G →* Matrix G G ℂ where
  toFun g := Matrix.of fun u v ↦ if g⁻¹ * u = v then 1 else 0
  map_one' := by ext u v; simp [Matrix.one_apply]
  map_mul' g h := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (g⁻¹ * u)]
    · simp [mul_assoc]
    · intro w _ hne; simp [Ne.symm hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Definitional unfolding of `regularMatrix`. -/
theorem regularMatrix_def (G : Type*) [Group G] [Fintype G] [DecidableEq G] (g : G) :
    regularMatrix G g = Matrix.of fun u v ↦ if g⁻¹ * u = v then 1 else 0 :=
  (rfl)

/-- Entrywise formula for `regularMatrix`. -/
@[simp]
theorem regularMatrix_apply (G : Type*) [Group G] [Fintype G] [DecidableEq G] (g u v : G) :
    regularMatrix G g u v = if g⁻¹ * u = v then 1 else 0 :=
  (rfl)

/-- Applying `regularMatrix G g` to a signal coincides with `regularRep G g`. -/
theorem regularMatrix_mulVec_eq_regularRep (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (g : G) (x : G → ℂ) :
    regularMatrix G g *ᵥ x = regularRep G g x := by
  ext u
  rw [Matrix.mulVec, dotProduct, regularRep_apply]
  simp [regularMatrix_apply]

/-- Conjugation of a matrix representation `ρ : G →* Matrix n n ℂ` by mutually inverse matrices
`FG : Matrix m n ℂ` and `FG_inv : Matrix n m ℂ`. -/
def conjMatrixRep {G n m : Type*} [Group G] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {FG : Matrix m n ℂ} {FG_inv : Matrix n m ℂ}
    (hFG : FG * FG_inv = 1) (hFG' : FG_inv * FG = 1) (ρ : G →* Matrix n n ℂ) :
    G →* Matrix m m ℂ where
  toFun g := FG * ρ g * FG_inv
  map_one' := by simp [hFG]
  map_mul' g h := by
    calc
      FG * ρ (g * h) * FG_inv
        = FG * (ρ g * (1 : Matrix n n ℂ) * ρ h) * FG_inv := by rw [map_mul, Matrix.mul_one]
      _ = FG * (ρ g * (FG_inv * FG) * ρ h) * FG_inv := by rw [hFG']
      _ = (FG * ρ g * FG_inv) * (FG * ρ h * FG_inv) := by simp only [Matrix.mul_assoc]

/-- Definitional unfolding of `conjMatrixRep`. -/
theorem conjMatrixRep_def {G n m : Type*} [Group G] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {FG : Matrix m n ℂ} {FG_inv : Matrix n m ℂ}
    (hFG : FG * FG_inv = 1) (hFG' : FG_inv * FG = 1) (ρ : G →* Matrix n n ℂ) (g : G) :
    conjMatrixRep hFG hFG' ρ g = FG * ρ g * FG_inv :=
  (rfl)

/-- Formula for `conjMatrixRep` applied to a group element. -/
@[simp]
theorem conjMatrixRep_apply {G n m : Type*} [Group G] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {FG : Matrix m n ℂ} {FG_inv : Matrix n m ℂ}
    (hFG : FG * FG_inv = 1) (hFG' : FG_inv * FG = 1) (ρ : G →* Matrix n n ℂ) (g : G) :
    conjMatrixRep hFG hFG' ρ g = FG * ρ g * FG_inv :=
  (rfl)

/-- The Fourier-domain left regular representation `g ↦ ℱ_G * regularMatrix G g * ℱ_G⁻¹`. -/
noncomputable def fourierRegularMatrix (G : Type*) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq G]
    [Fintype (IrrepClass ℂ G)] [DecidableEq (IrrepIndex G)] :
    G →* Matrix (IrrepIndex G) (IrrepIndex G) ℂ :=
  conjMatrixRep (fourierMatrix_mul_invFourierMatrix G) (invFourierMatrix_mul_fourierMatrix G)
    (regularMatrix G)

/-- Definitional unfolding of `fourierRegularMatrix`. -/
theorem fourierRegularMatrix_def (G : Type*) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq G]
    [Fintype (IrrepClass ℂ G)] [DecidableEq (IrrepIndex G)] (g : G) :
    fourierRegularMatrix G g = fourierMatrix G * regularMatrix G g * invFourierMatrix G :=
  (rfl)

/-- Formula for `fourierRegularMatrix` at a group element. -/
@[simp]
theorem fourierRegularMatrix_apply (G : Type*) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq G]
    [Fintype (IrrepClass ℂ G)] [DecidableEq (IrrepIndex G)] (g : G) :
    fourierRegularMatrix G g = fourierMatrix G * regularMatrix G g * invFourierMatrix G :=
  (rfl)

/-- The Fourier transform intertwines `regularMatrix G` and `fourierRegularMatrix G`. -/
theorem fourierMatrix_mulVec_regularMatrix (G : Type*) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq G]
    [Fintype (IrrepClass ℂ G)] [DecidableEq (IrrepIndex G)] (g : G) (x : G → ℂ) :
    fourierMatrix G *ᵥ (regularMatrix G g *ᵥ x) =
      fourierRegularMatrix G g *ᵥ (fourierMatrix G *ᵥ x) := by
  simp only [fourierRegularMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    invFourierMatrix_mul_fourierMatrix, Matrix.mul_one]

/-- Spectral conjugate `ℱ_G * P * ℱ_G⁻¹` of a spatial matrix `P`. -/
def spectralProj {G ιG : Type*} [Fintype G]
    (FG : Matrix ιG G ℂ) (P : Matrix G G ℂ) (FG_inv : Matrix G ιG ℂ) : Matrix ιG ιG ℂ :=
  FG * P * FG_inv

/-- Definitional unfolding of `spectralProj`. -/
theorem spectralProj_def {G ιG : Type*} [Fintype G]
    (FG : Matrix ιG G ℂ) (P : Matrix G G ℂ) (FG_inv : Matrix G ιG ℂ) :
    spectralProj FG P FG_inv = FG * P * FG_inv :=
  (rfl)

/-- Entrywise formula for `spectralProj`. -/
@[simp]
theorem spectralProj_apply {G ιG : Type*} [Fintype G]
    (FG : Matrix ιG G ℂ) (P : Matrix G G ℂ) (FG_inv : Matrix G ιG ℂ) (i j : ιG) :
    spectralProj FG P FG_inv i j = (FG * P * FG_inv) i j :=
  (rfl)

/-- General conjugation equivalence for matrix equivariance: `P` is equivariant with respect to
`ρ` if and only if `FG * P * FG_inv` is equivariant with respect to the conjugated
representation. -/
theorem isMatrixEquivariant_conj_iff {G n m : Type*} [Group G] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {FG : Matrix m n ℂ} {FG_inv : Matrix n m ℂ}
    (hFG : FG * FG_inv = 1) (hFG' : FG_inv * FG = 1) (ρ : G →* Matrix n n ℂ)
    (P : Matrix n n ℂ) :
    IsMatrixEquivariant ρ ρ P ↔
      IsMatrixEquivariant (conjMatrixRep hFG hFG' ρ) (conjMatrixRep hFG hFG' ρ)
        (spectralProj FG P FG_inv) := by
  rw [isMatrixEquivariant_iff, isMatrixEquivariant_iff]
  constructor
  · intro hP g
    rw [spectralProj_def, conjMatrixRep_apply]
    calc
      (FG * P * FG_inv) * (FG * ρ g * FG_inv)
        = FG * P * (FG_inv * FG) * ρ g * FG_inv := by simp only [Matrix.mul_assoc]
      _ = FG * (P * ρ g) * FG_inv := by
          rw [hFG', Matrix.mul_one, Matrix.mul_assoc FG P (ρ g)]
      _ = FG * (ρ g * P) * FG_inv := by rw [hP g]
      _ = FG * ρ g * (FG_inv * FG) * P * FG_inv := by
          rw [hFG', Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (FG * ρ g * FG_inv) * (FG * P * FG_inv) := by simp only [Matrix.mul_assoc]
  · intro hP g
    have hg := congrArg (fun A ↦ FG_inv * A * FG) (hP g)
    rw [spectralProj_def, conjMatrixRep_apply] at hg
    calc
      P * ρ g
        = (FG_inv * FG) * P * (FG_inv * FG) * ρ g * (FG_inv * FG) := by
          rw [hFG']; simp
      _ = FG_inv * ((FG * P * FG_inv) * (FG * ρ g * FG_inv)) * FG := by
          simp only [Matrix.mul_assoc]
      _ = FG_inv * ((FG * ρ g * FG_inv) * (FG * P * FG_inv)) * FG := hg
      _ = (FG_inv * FG) * ρ g * (FG_inv * FG) * P * (FG_inv * FG) := by
          simp only [Matrix.mul_assoc]
      _ = ρ g * P := by rw [hFG']; simp

/-- Signal-domain equivariance of an anti-aliasing projector `signalBandProj B` is equivalent to
Fourier-domain equivariance of `spectralProj (fourierMatrix G) (signalBandProj B)
(invFourierMatrix G)` under `fourierRegularMatrix G`. -/
theorem isMatrixEquivariant_signalProj_iff_spectral (G : Type*) {ιH : Type*}
    [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G]
    [BorelSpace G] [DecidableEq G] [Fintype (IrrepClass ℂ G)] [DecidableEq (IrrepIndex G)]
    [Fintype ιH] [DecidableEq ιH] (B : Matrix G ιH ℂ) :
    IsMatrixEquivariant (regularMatrix G) (regularMatrix G) (signalBandProj B) ↔
      IsMatrixEquivariant (fourierRegularMatrix G) (fourierRegularMatrix G)
        (spectralProj (fourierMatrix G) (signalBandProj B) (invFourierMatrix G)) :=
  isMatrixEquivariant_conj_iff (fourierMatrix_mul_invFourierMatrix G)
    (invFourierMatrix_mul_fourierMatrix G) (regularMatrix G) (signalBandProj B)

/-- Signal-domain equivariance of `signalBandProj (bandlimitedBasis (invFourierMatrix G) M)` is
equivalent to Fourier-domain equivariance of `fourierBandProj M`. -/
theorem isMatrixEquivariant_signalBandProj_iff_fourierBandProj (G : Type*) {ιH : Type*}
    [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G]
    [BorelSpace G] [DecidableEq G] [Fintype (IrrepClass ℂ G)] [DecidableEq (IrrepIndex G)]
    [Fintype ιH] [DecidableEq ιH] (M : Matrix (IrrepIndex G) ιH ℂ) :
    IsMatrixEquivariant (regularMatrix G) (regularMatrix G)
        (signalBandProj (bandlimitedBasis (invFourierMatrix G) M)) ↔
      IsMatrixEquivariant (fourierRegularMatrix G) (fourierRegularMatrix G)
        (fourierBandProj M) := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hspec :
      spectralProj (fourierMatrix G) (signalBandProj (bandlimitedBasis (invFourierMatrix G) M))
          (invFourierMatrix G) = fourierBandProj M := by
    rw [spectralProj_def]
    exact mul_signalBandProj_mul_of_conjTranspose hc (fourierMatrix_mul_invFourierMatrix G)
      (conjTranspose_invFourierMatrix G)
  rw [← hspec]
  exact isMatrixEquivariant_signalProj_iff_spectral G
    (bandlimitedBasis (invFourierMatrix G) M)

end SpectralEquivariance

/-! ### 2. Reynolds operator and Kronecker tensor equivariance -/

section ReynoldsKronecker

/-- Row-major vectorization of a matrix `W : Matrix m n R`, satisfying `vecRow W (i, j) = W i j`. -/
def vecRow {m n R : Type*} (W : Matrix m n R) : m × n → R :=
  Matrix.vec Wᵀ

/-- Definitional unfolding of `vecRow`. -/
theorem vecRow_def {m n R : Type*} (W : Matrix m n R) :
    vecRow W = Matrix.vec Wᵀ :=
  (rfl)

/-- Entrywise evaluation of `vecRow`. -/
@[simp]
theorem vecRow_apply {m n R : Type*} (W : Matrix m n R) (ij : m × n) :
    vecRow W ij = W ij.1 ij.2 :=
  (rfl)

/-- Injectivity of `vecRow`. -/
theorem vecRow_inj {m n R : Type*} {W₁ W₂ : Matrix m n R} :
    vecRow W₁ = vecRow W₂ ↔ W₁ = W₂ := by
  rw [vecRow_def, vecRow_def, Matrix.vec_inj, Matrix.transpose_inj]

/-- Additivity of `vecRow`. -/
@[simp]
theorem vecRow_add {m n R : Type*} [Add R] (W₁ W₂ : Matrix m n R) :
    vecRow (W₁ + W₂) = vecRow W₁ + vecRow W₂ :=
  (rfl)

/-- Subtractivity of `vecRow`. -/
@[simp]
theorem vecRow_sub {m n R : Type*} [Sub R] (W₁ W₂ : Matrix m n R) :
    vecRow (W₁ - W₂) = vecRow W₁ - vecRow W₂ :=
  (rfl)

/-- Scalar multiplication commutes with `vecRow`. -/
@[simp]
theorem vecRow_smul {m n R α : Type*} [SMul α R] (c : α) (W : Matrix m n R) :
    vecRow (c • W) = c • vecRow W :=
  (rfl)

/-- Finite sums commute with `vecRow`. -/
theorem vecRow_sum {ι m n R : Type*} [AddCommMonoid R] (s : Finset ι) (W : ι → Matrix m n R) :
    vecRow (∑ i ∈ s, W i) = ∑ i ∈ s, vecRow (W i) := by
  ext ij; simp [Finset.sum_apply, Matrix.sum_apply]

/-- Kronecker-product identity for row-major vectorization:
`vecRow (A * W * B) = (A ⊗ₖ Bᵀ) *ᵥ vecRow W`. -/
theorem vecRow_mul_conj_eq_kronecker_mulVec {l m n p R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] (A : Matrix l m R) (W : Matrix m n R) (B : Matrix n p R) :
    vecRow (A * W * B) = (A ⊗ₖ Bᵀ) *ᵥ vecRow W := by
  rw [vecRow_def, vecRow_def, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc,
    ← Matrix.kronecker_mulVec_vec]

/-- View a matrix group representation `ρ : G →* Matrix m m ℂ` as a linear `Representation` on
`m → ℂ`. -/
noncomputable def matrixRep {G m : Type*} [Group G] [Fintype m] [DecidableEq m]
    (ρ : G →* Matrix m m ℂ) : Representation ℂ G (m → ℂ) where
  toFun g := Matrix.toLin' (ρ g)
  map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [map_mul, Matrix.toLin'_mul]; rfl

/-- Definitional unfolding of `matrixRep`. -/
theorem matrixRep_def {G m : Type*} [Group G] [Fintype m] [DecidableEq m]
    (ρ : G →* Matrix m m ℂ) (g : G) :
    matrixRep ρ g = Matrix.toLin' (ρ g) :=
  (rfl)

/-- Action of `matrixRep` on vectors is matrix-vector multiplication. -/
@[simp]
theorem matrixRep_apply {G m : Type*} [Group G] [Fintype m] [DecidableEq m]
    (ρ : G →* Matrix m m ℂ) (g : G) (v : m → ℂ) :
    matrixRep ρ g v = ρ g *ᵥ v :=
  (rfl)

/-- The Reynolds projection operator `Representation.averageMap` applied to `Representation.linHom`
between `matrixRep ρU` and `matrixRep ρU'`. -/
noncomputable def reynoldsLinearOp (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Invertible (Fintype.card G : ℂ)] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) :
    ((n → ℂ) →ₗ[ℂ] (m → ℂ)) →ₗ[ℂ] ((n → ℂ) →ₗ[ℂ] (m → ℂ)) :=
  Representation.averageMap (Representation.linHom (matrixRep ρU) (matrixRep ρU'))

/-- Definitional unfolding of `reynoldsLinearOp`. -/
theorem reynoldsLinearOp_def (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Invertible (Fintype.card G : ℂ)] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) :
    reynoldsLinearOp G ρU' ρU =
      Representation.averageMap (Representation.linHom (matrixRep ρU) (matrixRep ρU')) :=
  (rfl)

/-- Explicit formula for `reynoldsLinearOp` acting on a matrix linear map `Matrix.toLin' W`. -/
theorem reynoldsLinearOp_apply (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Invertible (Fintype.card G : ℂ)] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) :
    reynoldsLinearOp G ρU' ρU (Matrix.toLin' W) =
      Matrix.toLin' ((Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρU' g * W * ρU g⁻¹) := by
  rw [reynoldsLinearOp_def, Representation.averageMap, GroupAlgebra.average,
    map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, invOf_eq_inv,
    map_smul, map_sum]
  congr 2
  ext g
  simp [Representation.linHom_apply, matrixRep_def, Matrix.toLin'_mul, LinearMap.comp_assoc]

/-- The matrix of `reynoldsLinearOp G ρU' ρU (Matrix.toLin' W)` is equivariant. -/
theorem isMatrixEquivariant_toMatrix_reynoldsLinearOp (G : Type*) {m n : Type*} [Group G]
    [Fintype G] [Invertible (Fintype.card G : ℂ)] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) :
    IsMatrixEquivariant ρU' ρU
      (LinearMap.toMatrix' (reynoldsLinearOp G ρU' ρU (Matrix.toLin' W))) := by
  have hinv :=
    Representation.averageMap_invariant (Representation.linHom (matrixRep ρU) (matrixRep ρU'))
      (Matrix.toLin' W)
  rw [Representation.mem_invariants] at hinv
  rw [isMatrixEquivariant_mulVec_iff]
  intro g v
  have h := LinearMap.congr_fun (hinv g) (ρU g *ᵥ v)
  rw [reynoldsLinearOp_def]
  simp only [Representation.linHom_apply, LinearMap.comp_apply, matrixRep_apply,
    ← Matrix.toLin'_apply (LinearMap.toMatrix' _), Matrix.toLin'_toMatrix'] at h ⊢
  rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec] at h
  exact h.symm

/-- `reynoldsLinearOp` fixes `Matrix.toLin' W` when `W` is equivariant. -/
theorem reynoldsLinearOp_eq_self_of_isMatrixEquivariant (G : Type*) {m n : Type*} [Group G]
    [Fintype G] [Invertible (Fintype.card G : ℂ)] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) {W : Matrix m n ℂ}
    (hW : IsMatrixEquivariant ρU' ρU W) :
    reynoldsLinearOp G ρU' ρU (Matrix.toLin' W) = Matrix.toLin' W := by
  rw [reynoldsLinearOp_def]
  refine Representation.averageMap_id _ _ ?_
  rw [Representation.mem_invariants]
  intro g
  ext v
  simp only [Representation.linHom_apply, LinearMap.comp_apply, matrixRep_apply,
    Matrix.toLin'_apply]
  rw [Matrix.mulVec_mulVec, ← isMatrixEquivariant_iff.mp hW g, ← Matrix.mulVec_mulVec]
  refine congrFun (congrArg W.mulVec ?_) _
  rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]

/-- The Kronecker tensor conjugation representation `g ↦ ρU' g ⊗ₖ (ρU g⁻¹)ᵀ` acting on vectorized
matrices `vecRow W : m × n → ℂ`. -/
def tensorConjRep {G m n : Type*} [Group G] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) :
    G →* Matrix (m × n) (m × n) ℂ where
  toFun g := ρU' g ⊗ₖ (ρU g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, mul_inv_rev, map_mul, Matrix.transpose_mul, Matrix.mul_kronecker_mul]

/-- Definitional unfolding of `tensorConjRep`. -/
theorem tensorConjRep_def {G m n : Type*} [Group G] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (g : G) :
    tensorConjRep ρU' ρU g = ρU' g ⊗ₖ (ρU g⁻¹)ᵀ :=
  (rfl)

/-- Formula for `tensorConjRep` at a group element. -/
@[simp]
theorem tensorConjRep_apply {G m n : Type*} [Group G] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (g : G) :
    tensorConjRep ρU' ρU g = ρU' g ⊗ₖ (ρU g⁻¹)ᵀ :=
  (rfl)

/-- Matrix form of the Reynolds operator on `m × n → ℂ`, defined by
`|G|⁻¹ • ∑ g : G, ρU' g ⊗ₖ (ρU g⁻¹)ᵀ`. -/
noncomputable def reynoldsTensorMatrix (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρU' g ⊗ₖ (ρU g⁻¹)ᵀ

/-- Definitional unfolding of `reynoldsTensorMatrix`. -/
theorem reynoldsTensorMatrix_def (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) :
    reynoldsTensorMatrix G ρU' ρU = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρU' g ⊗ₖ (ρU g⁻¹)ᵀ :=
  (rfl)

/-- Action of `reynoldsTensorMatrix` on `vecRow W`. -/
theorem reynoldsTensorMatrix_mulVec_vecRow (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) :
    reynoldsTensorMatrix G ρU' ρU *ᵥ vecRow W =
      vecRow ((Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρU' g * W * ρU g⁻¹) := by
  rw [reynoldsTensorMatrix_def, Matrix.smul_mulVec, sum_mulVec]
  simp_rw [← vecRow_mul_conj_eq_kronecker_mulVec, ← vecRow_sum, ← vecRow_smul]

/-- Agreement between `reynoldsTensorMatrix` on `vecRow W` and the matrix of
`reynoldsLinearOp G ρU' ρU (Matrix.toLin' W)`. -/
theorem reynoldsTensorMatrix_mulVec_eq_vecRow_reynoldsLinearOp (G : Type*) {m n : Type*} [Group G]
    [Fintype G] [Invertible (Fintype.card G : ℂ)] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) :
    reynoldsTensorMatrix G ρU' ρU *ᵥ vecRow W =
      vecRow (LinearMap.toMatrix' (reynoldsLinearOp G ρU' ρU (Matrix.toLin' W))) := by
  rw [reynoldsTensorMatrix_mulVec_vecRow, reynoldsLinearOp_apply, LinearMap.toMatrix'_toLin']

/-- Left invariance of `reynoldsTensorMatrix` under `tensorConjRep`. -/
theorem tensorConjRep_mul_reynoldsTensorMatrix (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (h : G) :
    tensorConjRep ρU' ρU h * reynoldsTensorMatrix G ρU' ρU = reynoldsTensorMatrix G ρU' ρU := by
  rw [reynoldsTensorMatrix_def, Matrix.mul_smul, Matrix.mul_sum]
  have hsum :
      (∑ g : G, tensorConjRep ρU' ρU h * (ρU' g ⊗ₖ (ρU g⁻¹)ᵀ)) =
        ∑ g : G, ρU' g ⊗ₖ (ρU g⁻¹)ᵀ := by
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
    rw [Equiv.coe_mulLeft, ← tensorConjRep_apply, ← map_mul, tensorConjRep_apply]
  rw [hsum]

/-- Right invariance of `reynoldsTensorMatrix` under `tensorConjRep`. -/
theorem reynoldsTensorMatrix_mul_tensorConjRep (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (h : G) :
    reynoldsTensorMatrix G ρU' ρU * tensorConjRep ρU' ρU h = reynoldsTensorMatrix G ρU' ρU := by
  rw [reynoldsTensorMatrix_def, Matrix.smul_mul, Matrix.sum_mul]
  have hsum :
      (∑ g : G, (ρU' g ⊗ₖ (ρU g⁻¹)ᵀ) * tensorConjRep ρU' ρU h) =
        ∑ g : G, ρU' g ⊗ₖ (ρU g⁻¹)ᵀ := by
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
    rw [Equiv.coe_mulRight, ← tensorConjRep_apply, ← map_mul, tensorConjRep_apply]
  rw [hsum]

/-- Idempotence of the Reynolds matrix `reynoldsTensorMatrix`. -/
theorem reynoldsTensorMatrix_mul_self (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) :
    reynoldsTensorMatrix G ρU' ρU * reynoldsTensorMatrix G ρU' ρU =
      reynoldsTensorMatrix G ρU' ρU := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  nth_rw 1 [reynoldsTensorMatrix_def]
  rw [Matrix.smul_mul, Matrix.sum_mul]
  have hterm :
      (∑ g : G, (ρU' g ⊗ₖ (ρU g⁻¹)ᵀ) * reynoldsTensorMatrix G ρU' ρU) =
        (Fintype.card G : ℂ) • reynoldsTensorMatrix G ρU' ρU := by
    simp_rw [← tensorConjRep_apply, tensorConjRep_mul_reynoldsTensorMatrix, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hterm, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- Matrix equivariance is equivalent to `vecRow W` being fixed by `(ρU' g ⊗ₖ (ρU g⁻¹)ᵀ)` for
every `g : G`. -/
theorem isMatrixEquivariant_iff_forall_tensorConjRep_mulVec {G m n : Type*} [Group G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) :
    IsMatrixEquivariant ρU' ρU W ↔ ∀ g : G, (ρU' g ⊗ₖ (ρU g⁻¹)ᵀ) *ᵥ vecRow W = vecRow W := by
  rw [isMatrixEquivariant_iff]
  constructor
  · intro hW g
    rw [← vecRow_mul_conj_eq_kronecker_mulVec, ← hW g, Matrix.mul_assoc, ← map_mul,
      mul_inv_cancel, map_one, Matrix.mul_one]
  · intro hW g
    have hg := vecRow_inj.mp ((vecRow_mul_conj_eq_kronecker_mulVec (ρU' g) W (ρU g⁻¹)).trans (hW g))
    calc
      W * ρU g = (ρU' g * W * ρU g⁻¹) * ρU g := by rw [hg]
      _ = ρU' g * W * (ρU g⁻¹ * ρU g) := by simp only [Matrix.mul_assoc]
      _ = ρU' g * W := by rw [← map_mul, inv_mul_cancel, map_one, Matrix.mul_one]

/-- Matrix equivariance is equivalent to `vecRow W` lying in the `1`-eigenspace of the Reynolds
operator `reynoldsTensorMatrix G ρU' ρU`. -/
theorem isMatrixEquivariant_iff_reynoldsTensorMatrix_mulVec (G : Type*) {m n : Type*} [Group G]
    [Fintype G] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) :
    IsMatrixEquivariant ρU' ρU W ↔ reynoldsTensorMatrix G ρU' ρU *ᵥ vecRow W = vecRow W := by
  constructor
  · intro hW
    have hall := (isMatrixEquivariant_iff_forall_tensorConjRep_mulVec ρU' ρU W).mp hW
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [reynoldsTensorMatrix_def, Matrix.smul_mulVec, sum_mulVec]
    simp_rw [hall, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro hR
    let _ : Invertible (Fintype.card G : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [reynoldsTensorMatrix_mulVec_eq_vecRow_reynoldsLinearOp, vecRow_inj] at hR
    have heq := isMatrixEquivariant_toMatrix_reynoldsLinearOp G ρU' ρU W
    rwa [hR] at heq

/-- Squared Frobenius norm of the deviation from the `1`-eigenspace of the Reynolds operator:
`‖vecRow W - reynoldsTensorMatrix G ρU' ρU *ᵥ vecRow W‖_2^2`. -/
noncomputable def equivarianceObjective (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) : ℝ :=
  ∑ ij : m × n, ‖vecRow W ij - (reynoldsTensorMatrix G ρU' ρU *ᵥ vecRow W) ij‖ ^ 2

/-- Definitional unfolding of `equivarianceObjective`. -/
theorem equivarianceObjective_def (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) :
    equivarianceObjective G ρU' ρU W =
      ∑ ij : m × n, ‖vecRow W ij - (reynoldsTensorMatrix G ρU' ρU *ᵥ vecRow W) ij‖ ^ 2 :=
  (rfl)

/-- Nonnegativity of `equivarianceObjective`. -/
theorem equivarianceObjective_nonneg (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) :
    0 ≤ equivarianceObjective G ρU' ρU W :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `equivarianceObjective` vanishes if and only if `W` is matrix-equivariant. -/
theorem equivarianceObjective_eq_zero_iff (G : Type*) {m n : Type*} [Group G] [Fintype G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ρU' : G →* Matrix m m ℂ) (ρU : G →* Matrix n n ℂ) (W : Matrix m n ℂ) :
    equivarianceObjective G ρU' ρU W = 0 ↔ IsMatrixEquivariant ρU' ρU W := by
  rw [equivarianceObjective_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    isMatrixEquivariant_iff_reynoldsTensorMatrix_mulVec]
  constructor
  · intro h
    ext ij
    have h0 := h ij (Finset.mem_univ ij)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0.symm
  · intro h ij _
    rw [h, sub_self, norm_zero, sq, mul_zero]

end ReynoldsKronecker

/-! ### 3. Cayley graph Laplacian smoothness and anti-aliasing optimization objective -/

section CayleySmoothness

/-- The undirected Cayley graph `SimpleGraph.mulCayley S` on a group `G` with generating set `S`. -/
abbrev cayleySimpleGraph (G : Type*) [Group G] (S : Set G) : SimpleGraph G :=
  SimpleGraph.mulCayley S

/-- Definitional unfolding of `cayleySimpleGraph`. -/
theorem cayleySimpleGraph_def (G : Type*) [Group G] (S : Set G) :
    cayleySimpleGraph G S = SimpleGraph.mulCayley S :=
  (rfl)

/-- Adjacency characterization for `cayleySimpleGraph`. -/
@[simp]
theorem cayleySimpleGraph_adj (G : Type*) [Group G] (S : Set G) (u v : G) :
    (cayleySimpleGraph G S).Adj u v ↔ u ≠ v ∧ (u⁻¹ * v ∈ S ∨ v⁻¹ * u ∈ S) :=
  SimpleGraph.mulCayley_adj S u v

/-- The real graph Laplacian matrix of `cayleySimpleGraph G S`. -/
def cayleyLaplacian (G : Type*) [Group G] [Fintype G] [DecidableEq G] (S : Set G)
    [DecidablePred (· ∈ S)] : Matrix G G ℝ :=
  (cayleySimpleGraph G S).lapMatrix ℝ

/-- Definitional unfolding of `cayleyLaplacian`. -/
theorem cayleyLaplacian_def (G : Type*) [Group G] [Fintype G] [DecidableEq G] (S : Set G)
    [DecidablePred (· ∈ S)] :
    cayleyLaplacian G S = (cayleySimpleGraph G S).lapMatrix ℝ :=
  (rfl)

/-- Symmetry of the Cayley graph Laplacian matrix. -/
theorem cayleyLaplacian_isSymm (G : Type*) [Group G] [Fintype G] [DecidableEq G] (S : Set G)
    [DecidablePred (· ∈ S)] :
    (cayleyLaplacian G S).IsSymm :=
  (cayleySimpleGraph G S).isSymm_lapMatrix ℝ

/-- Exact edge-difference formula for the Cayley Laplacian quadratic form on real signals:
`f ⬝ᵥ (cayleyLaplacian G S *ᵥ f) = (∑ u, ∑ v, if Adj u v then (f u - f v) ^ 2 else 0) / 2`. -/
theorem cayleyLaplacian_quadratic_eq (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) [DecidablePred (· ∈ S)] (f : G → ℝ) :
    f ⬝ᵥ (cayleyLaplacian G S *ᵥ f) =
      (∑ u : G, ∑ v : G, if (cayleySimpleGraph G S).Adj u v then (f u - f v) ^ 2 else 0) / 2 := by
  rw [cayleyLaplacian_def, ← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']

/-- Positive semidefiniteness of the Cayley Laplacian quadratic form on real signals. -/
theorem cayleyLaplacian_quadratic_nonneg (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) [DecidablePred (· ∈ S)] (f : G → ℝ) :
    0 ≤ f ⬝ᵥ (cayleyLaplacian G S *ᵥ f) := by
  simpa [cayleyLaplacian_def] using
    (SimpleGraph.posSemidef_lapMatrix ℝ (cayleySimpleGraph G S)).dotProduct_mulVec_nonneg f

private lemma cayleyLaplacian_hermitianForm_eq (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) [DecidablePred (· ∈ S)] (z : G → ℂ) :
    star z ⬝ᵥ ((cayleyLaplacian G S).map Complex.ofReal *ᵥ z) =
      (((∑ u : G, ∑ v : G,
        if (cayleySimpleGraph G S).Adj u v then ‖z u - z v‖ ^ 2 else 0) / 2 : ℝ) : ℂ) := by
  let L := cayleyLaplacian G S
  let f : G → ℝ := fun u ↦ (z u).re
  let g : G → ℝ := fun u ↦ (z u).im
  have hsymm : ∀ u v : G, L u v = L v u := fun u v ↦ (cayleyLaplacian_isSymm G S).apply v u
  have hcross : (∑ u : G, ∑ v : G, L u v * (f u * g v - g u * f v)) = 0 := by
    have hswap : (∑ u : G, ∑ v : G, L u v * (f u * g v)) =
        ∑ u : G, ∑ v : G, L u v * (g u * f v) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hsymm v u]
      ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
  have hstar : ∀ w : ℂ, star w = (w.re : ℂ) - (w.im : ℂ) * Complex.I := fun w ↦ by
    apply Complex.ext <;> simp
  have hform :
      star z ⬝ᵥ (L.map Complex.ofReal *ᵥ z) = ((f ⬝ᵥ (L *ᵥ f) + g ⬝ᵥ (L *ᵥ g) : ℝ) : ℂ) := by
    calc
      star z ⬝ᵥ (L.map Complex.ofReal *ᵥ z)
        = ∑ u : G, ∑ v : G,
            (((L u v * (f u * f v + g u * g v) : ℝ) : ℂ) +
              ((L u v * (f u * g v - g u * f v) : ℝ) : ℂ) * Complex.I) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hstar (z u)]
          nth_rw 1 [← Complex.re_add_im (z v)]
          simp only [f, g]
          push_cast
          ring_nf
          simp [Complex.I_sq]
      _ = ((∑ u : G, ∑ v : G, L u v * (f u * f v + g u * g v) : ℝ) : ℂ) +
            ((∑ u : G, ∑ v : G, L u v * (f u * g v - g u * f v) : ℝ) : ℂ) * Complex.I := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, Complex.ofReal_sum]
      _ = ((f ⬝ᵥ (L *ᵥ f) + g ⬝ᵥ (L *ᵥ g) : ℝ) : ℂ) := by
          rw [hcross, Complex.ofReal_zero, zero_mul, add_zero]
          congr 1
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hform, cayleyLaplacian_quadratic_eq G S f, cayleyLaplacian_quadratic_eq G S g]
  congr 1
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs
  · have hn : ‖z u - z v‖ ^ 2 = (f u - f v) ^ 2 + (g u - g v) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      simp [f, g, sq]
    linarith
  · simp

/-- Exact formula for each diagonal entry of `FG_invᴴ * L * FG_inv` as half the sum of squared
edge differences along the Cayley graph `cayleySimpleGraph G S`. -/
theorem conjTranspose_mul_cayleyLaplacian_mul_diag_eq {G ιG : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Set G) [DecidablePred (· ∈ S)]
    (FG_inv : Matrix G ιG ℂ) (i : ιG) :
    (FG_invᴴ * (cayleyLaplacian G S).map Complex.ofReal * FG_inv) i i =
      (((∑ u : G, ∑ v : G,
        if (cayleySimpleGraph G S).Adj u v then ‖FG_inv u i - FG_inv v i‖ ^ 2 else 0) / 2 : ℝ) :
          ℂ) := by
  have hdot :
      (FG_invᴴ * (cayleyLaplacian G S).map Complex.ofReal * FG_inv) i i =
        star (fun g ↦ FG_inv g i) ⬝ᵥ
          ((cayleyLaplacian G S).map Complex.ofReal *ᵥ fun g ↦ FG_inv g i) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Matrix.map_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hdot]
  exact cayleyLaplacian_hermitianForm_eq G S fun g ↦ FG_inv g i

/-- Each diagonal entry of `FG_invᴴ * L * FG_inv` has nonnegative real part. -/
theorem conjTranspose_mul_cayleyLaplacian_mul_diag_re_nonneg {G ιG : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Set G) [DecidablePred (· ∈ S)]
    (FG_inv : Matrix G ιG ℂ) (i : ιG) :
    0 ≤ ((FG_invᴴ * (cayleyLaplacian G S).map Complex.ofReal * FG_inv) i i).re := by
  rw [conjTranspose_mul_cayleyLaplacian_mul_diag_eq, Complex.ofReal_re]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity) (by norm_num)

/-- Each diagonal entry of `FG_invᴴ * L * FG_inv` has zero imaginary part. -/
theorem conjTranspose_mul_cayleyLaplacian_mul_diag_im_eq_zero {G ιG : Type*} [Group G] [Fintype G]
    [DecidableEq G] (S : Set G) [DecidablePred (· ∈ S)]
    (FG_inv : Matrix G ιG ℂ) (i : ιG) :
    ((FG_invᴴ * (cayleyLaplacian G S).map Complex.ofReal * FG_inv) i i).im = 0 := by
  rw [conjTranspose_mul_cayleyLaplacian_mul_diag_eq, Complex.ofReal_im]

/-- Smooth selection objective `1ᵀ (Diag(FG_invᴴ * L * FG_inv) * M^{|.|})ᵀ`, measuring the
Laplacian quadratic smoothness of the chosen Fourier basis columns weighted by `‖M i j‖`. -/
noncomputable def smoothSelectionObjective {G ιG ιH : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype ιG] [Fintype ιH] (S : Set G) [DecidablePred (· ∈ S)]
    (FG_inv : Matrix G ιG ℂ) (M : Matrix ιG ιH ℂ) : ℝ :=
  ∑ j : ιH, ∑ i : ιG,
    ((FG_invᴴ * (cayleyLaplacian G S).map Complex.ofReal * FG_inv) i i).re * ‖M i j‖

/-- Definitional unfolding of `smoothSelectionObjective`. -/
theorem smoothSelectionObjective_def {G ιG ιH : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype ιG] [Fintype ιH] (S : Set G) [DecidablePred (· ∈ S)]
    (FG_inv : Matrix G ιG ℂ) (M : Matrix ιG ιH ℂ) :
    smoothSelectionObjective S FG_inv M =
      ∑ j : ιH, ∑ i : ιG,
        ((FG_invᴴ * (cayleyLaplacian G S).map Complex.ofReal * FG_inv) i i).re * ‖M i j‖ :=
  (rfl)

/-- Nonnegativity of `smoothSelectionObjective`. -/
theorem smoothSelectionObjective_nonneg {G ιG ιH : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype ιG] [Fintype ιH] (S : Set G) [DecidablePred (· ∈ S)]
    (FG_inv : Matrix G ιG ℂ) (M : Matrix ιG ιH ℂ) :
    0 ≤ smoothSelectionObjective S FG_inv M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (conjTranspose_mul_cayleyLaplacian_mul_diag_re_nonneg S FG_inv i) (norm_nonneg _)

/-- Combined equivariant anti-aliasing optimization objective balancing spectral equivariance of
`spectralProj FG (signalBandProj (bandlimitedBasis FG_inv M)) FG_inv` and smooth basis
selection `lam * smoothSelectionObjective S FG_inv M`. -/
noncomputable def antiAliasingObjective {G ιG ιH : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype ιG] [Fintype ιH] [DecidableEq ιG] [DecidableEq ιH]
    (S : Set G) [DecidablePred (· ∈ S)] (FG : Matrix ιG G ℂ) (FG_inv : Matrix G ιG ℂ)
    (fourierRegMat : G →* Matrix ιG ιG ℂ) (lam : ℝ) (M : Matrix ιG ιH ℂ) : ℝ :=
  equivarianceObjective G fourierRegMat fourierRegMat
      (spectralProj FG (signalBandProj (bandlimitedBasis FG_inv M)) FG_inv) +
    lam * smoothSelectionObjective S FG_inv M

/-- Definitional unfolding of `antiAliasingObjective`. -/
theorem antiAliasingObjective_def {G ιG ιH : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype ιG] [Fintype ιH] [DecidableEq ιG] [DecidableEq ιH]
    (S : Set G) [DecidablePred (· ∈ S)] (FG : Matrix ιG G ℂ) (FG_inv : Matrix G ιG ℂ)
    (fourierRegMat : G →* Matrix ιG ιG ℂ) (lam : ℝ) (M : Matrix ιG ιH ℂ) :
    antiAliasingObjective S FG FG_inv fourierRegMat lam M =
      equivarianceObjective G fourierRegMat fourierRegMat
          (spectralProj FG (signalBandProj (bandlimitedBasis FG_inv M)) FG_inv) +
        lam * smoothSelectionObjective S FG_inv M :=
  (rfl)

/-- Rewriting `antiAliasingObjective` in terms of `fourierBandProj M` for the canonical group
Fourier matrices. -/
theorem antiAliasingObjective_eq_fourierBandProj (G : Type*) {ιH : Type*} [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq G]
    [Fintype (IrrepClass ℂ G)] [DecidableEq (IrrepIndex G)] [Fintype ιH] [DecidableEq ιH]
    (S : Set G) [DecidablePred (· ∈ S)] (lam : ℝ) (M : Matrix (IrrepIndex G) ιH ℂ) :
    antiAliasingObjective S (fourierMatrix G) (invFourierMatrix G) (fourierRegularMatrix G)
        lam M =
      equivarianceObjective G (fourierRegularMatrix G) (fourierRegularMatrix G)
          (fourierBandProj M) +
        lam * smoothSelectionObjective S (invFourierMatrix G) M := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [antiAliasingObjective_def, spectralProj_def,
    mul_signalBandProj_mul_of_conjTranspose hc (fourierMatrix_mul_invFourierMatrix G)
      (conjTranspose_invFourierMatrix G)]

/-- Nonnegativity of `antiAliasingObjective` whenever `0 ≤ lam`. -/
theorem antiAliasingObjective_nonneg {G ιG ιH : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype ιG] [Fintype ιH] [DecidableEq ιG] [DecidableEq ιH]
    (S : Set G) [DecidablePred (· ∈ S)] (FG : Matrix ιG G ℂ) (FG_inv : Matrix G ιG ℂ)
    (fourierRegMat : G →* Matrix ιG ιG ℂ) {lam : ℝ} (hlam : 0 ≤ lam) (M : Matrix ιG ιH ℂ) :
    0 ≤ antiAliasingObjective S FG FG_inv fourierRegMat lam M :=
  add_nonneg (equivarianceObjective_nonneg G _ _ _)
    (mul_nonneg hlam (smoothSelectionObjective_nonneg S FG_inv M))

/-- Existence of a feasible perfect-reconstruction transfer matrix `M` achieving a nonnegative
value of `antiAliasingObjective` for any finite group `G` and subgroup `H`. -/
theorem exists_feasible_antiAliasingMap (G : Type*) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq G]
    [Fintype (IrrepClass ℂ G)] [DecidableEq (IrrepIndex G)]
    (H : Subgroup G) [Fintype H] [Fintype (IrrepClass ℂ H)] [DecidableEq (IrrepIndex H)]
    (S : Set G) [DecidablePred (· ∈ S)] {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ M : Matrix (IrrepIndex G) (IrrepIndex H) ℂ,
      IsPerfectSubsamplingMap (subsamplingMatrix G H) (invFourierMatrix G)
          (invFourierMatrix H) M ∧
        0 ≤ antiAliasingObjective S (fourierMatrix G) (invFourierMatrix G)
          (fourierRegularMatrix G) lam M := by
  obtain ⟨M, hM⟩ := exists_isPerfectSubsamplingMap G H
  exact ⟨M, hM, antiAliasingObjective_nonneg S _ _ _ hlam M⟩

/-- On the full subgroup `H = ⊤`, the canonical transfer map `M` gives `signalBandProj = 1`. -/
theorem signalBandProj_top_eq_one (G : Type*) [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq G]
    [Fintype (IrrepClass ℂ G)] {H : Subgroup G} [Fintype H]
    [Fintype (IrrepClass ℂ H)] [DecidableEq (IrrepIndex H)] (hH : H = ⊤) :
    let S := subsamplingMatrix G H
    let M := (fourierMatrix G * Sᴴ) * invFourierMatrix H
    signalBandProj (bandlimitedBasis (invFourierMatrix G) M) = 1 := by
  dsimp only
  set S := subsamplingMatrix G H
  set FH_inv := invFourierMatrix H
  set M := (fourierMatrix G * Sᴴ) * FH_inv
  have hmem : ∀ g : G, g ∈ H := fun g ↦ hH ▸ Subgroup.mem_top g
  have hS_conj : Sᴴ * S = 1 := by
    ext g₁ g₂
    rw [Matrix.mul_apply, Matrix.one_apply,
      Finset.sum_eq_single (⟨g₁, hmem g₁⟩ : H)]
    · simp [S, Matrix.conjTranspose_apply, subsamplingMatrix_apply]
    · intro h _ hne
      have hneq : (h : G) ≠ g₁ := fun hcoe ↦ hne (Subtype.ext hcoe)
      simp [S, Matrix.conjTranspose_apply, subsamplingMatrix_apply, hneq]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hS_mul : S * Sᴴ = 1 := subsamplingMatrix_mul_conjTranspose G H
  have hB : bandlimitedBasis (invFourierMatrix G) M = Sᴴ * FH_inv := by
    rw [bandlimitedBasis_def, ← Matrix.mul_assoc (invFourierMatrix G),
      ← Matrix.mul_assoc (invFourierMatrix G), invFourierMatrix_mul_fourierMatrix G,
      Matrix.one_mul]
  have hc : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hgram : (Sᴴ * FH_inv)ᴴ * (Sᴴ * FH_inv) = (Fintype.card H : ℂ) • 1 := by
    calc
      (Sᴴ * FH_inv)ᴴ * (Sᴴ * FH_inv)
        = FH_invᴴ * ((S * Sᴴ) * FH_inv) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Fintype.card H : ℂ) • (fourierMatrix H * FH_inv) := by
          rw [hS_mul, Matrix.one_mul, conjTranspose_invFourierMatrix H, Matrix.smul_mul]
      _ = (Fintype.card H : ℂ) • 1 := by rw [fourierMatrix_mul_invFourierMatrix H]
  have hdual : (Sᴴ * FH_inv) * (Sᴴ * FH_inv)ᴴ = (Fintype.card H : ℂ) • 1 := by
    calc
      (Sᴴ * FH_inv) * (Sᴴ * FH_inv)ᴴ
        = Sᴴ * (FH_inv * FH_invᴴ) * S := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Sᴴ * ((Fintype.card H : ℂ) • (FH_inv * fourierMatrix H)) * S := by
          rw [conjTranspose_invFourierMatrix H, Matrix.mul_smul]
      _ = (Fintype.card H : ℂ) • (Sᴴ * S) := by
          rw [invFourierMatrix_mul_fourierMatrix H, Matrix.mul_smul, Matrix.mul_one,
            Matrix.smul_mul]
      _ = (Fintype.card H : ℂ) • 1 := by rw [hS_conj]
  have hinv_smul :
      ((Fintype.card H : ℂ) • (1 : Matrix (IrrepIndex H) (IrrepIndex H) ℂ))⁻¹ =
        (Fintype.card H : ℂ)⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, Matrix.mul_one]
  rw [signalBandProj_def, hB, hgram, hinv_smul]
  calc
    (Sᴴ * FH_inv) * ((Fintype.card H : ℂ)⁻¹ • (1 : Matrix _ _ ℂ)) * (Sᴴ * FH_inv)ᴴ
      = (Fintype.card H : ℂ)⁻¹ • ((Sᴴ * FH_inv) * (Sᴴ * FH_inv)ᴴ) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = ((Fintype.card H : ℂ)⁻¹ * (Fintype.card H : ℂ)) • 1 := by rw [hdual, smul_smul]
    _ = 1 := by rw [inv_mul_cancel₀ hc, one_smul]

/-- Exact zero-equivariance-error witness on the full subgroup `H = ⊤`: the canonical transfer map
`M` gives `fourierBandProj M = 1`, which is `G`-equivariant with `equivarianceObjective = 0`. -/
theorem equivarianceObjective_fourierBandProj_top_eq_zero (G : Type*) [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] [DecidableEq G]
    [Fintype (IrrepClass ℂ G)] [DecidableEq (IrrepIndex G)] {H : Subgroup G} [Fintype H]
    [Fintype (IrrepClass ℂ H)] [DecidableEq (IrrepIndex H)] (hH : H = ⊤) :
    let M := (fourierMatrix G * (subsamplingMatrix G H)ᴴ) * invFourierMatrix H
    IsPerfectSubsamplingMap (subsamplingMatrix G H) (invFourierMatrix G)
        (invFourierMatrix H) M ∧
      equivarianceObjective G (fourierRegularMatrix G) (fourierRegularMatrix G)
        (fourierBandProj M) = 0 := by
  dsimp only
  set S := subsamplingMatrix G H
  set M := (fourierMatrix G * Sᴴ) * invFourierMatrix H
  refine ⟨?_, ?_⟩
  · rw [isPerfectSubsamplingMap_iff]
    calc
      invFourierMatrix H
        = (1 : Matrix H H ℂ) * invFourierMatrix H := (Matrix.one_mul _).symm
      _ = (S * Sᴴ) * invFourierMatrix H := by rw [subsamplingMatrix_mul_conjTranspose]
      _ = S * ((1 : Matrix G G ℂ) * (Sᴴ * invFourierMatrix H)) := by
          rw [Matrix.one_mul, Matrix.mul_assoc]
      _ = S * ((invFourierMatrix G * fourierMatrix G) * (Sᴴ * invFourierMatrix H)) := by
          rw [invFourierMatrix_mul_fourierMatrix]
      _ = S * (invFourierMatrix G * M) := by simp only [M, Matrix.mul_assoc]
  · have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hproj1 : fourierBandProj M = 1 := by
      rw [← mul_signalBandProj_mul_of_conjTranspose hc (fourierMatrix_mul_invFourierMatrix G)
        (conjTranspose_invFourierMatrix G), signalBandProj_top_eq_one G hH, Matrix.mul_one,
        fourierMatrix_mul_invFourierMatrix G]
    rw [equivarianceObjective_eq_zero_iff, hproj1, isMatrixEquivariant_iff]
    intro g
    rw [Matrix.one_mul, Matrix.mul_one]

end CayleySmoothness

/-! ### 4. Semidirect product lifting, group convolution, fiberwise anti-aliasing, and error -/

section SemidirectAndConv

/-- Left action of the semidirect product `N ⋊[φ] G` on `N`, defined by
`g • z = g.left * φ g.right z`. -/
def semidirectAct {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)
    (g : N ⋊[φ] G) (z : N) : N :=
  g.left * φ g.right z

/-- Definitional unfolding of `semidirectAct`. -/
theorem semidirectAct_def {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N) :
    semidirectAct φ = fun g z ↦ g.left * φ g.right z :=
  (rfl)

/-- Evaluation formula for `semidirectAct`. -/
@[simp]
theorem semidirectAct_apply {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)
    (g : N ⋊[φ] G) (z : N) :
    semidirectAct φ g z = g.left * φ g.right z :=
  (rfl)

/-- The identity element of `N ⋊[φ] G` acts trivially on `N`. -/
theorem semidirectAct_one {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N) (z : N) :
    semidirectAct φ 1 z = z := by
  simp [semidirectAct_apply]

/-- Multiplicativity of `semidirectAct`. -/
theorem semidirectAct_mul {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)
    (g₁ g₂ : N ⋊[φ] G) (z : N) :
    semidirectAct φ (g₁ * g₂) z = semidirectAct φ g₁ (semidirectAct φ g₂ z) := by
  simp [semidirectAct_apply, mul_assoc]

/-- Left-inverse cancellation for `semidirectAct`. -/
theorem semidirectAct_inv_mul {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)
    (g : N ⋊[φ] G) (z : N) :
    semidirectAct φ g⁻¹ (semidirectAct φ g z) = z := by
  rw [← semidirectAct_mul, inv_mul_cancel, semidirectAct_one]

/-- Right-inverse cancellation for `semidirectAct`. -/
theorem semidirectAct_mul_inv {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)
    (g : N ⋊[φ] G) (z : N) :
    semidirectAct φ g (semidirectAct φ g⁻¹ z) = z := by
  rw [← semidirectAct_mul, mul_inv_cancel, semidirectAct_one]

/-- Permutation of `N` induced by `semidirectAct φ g`. -/
def semidirectActEquiv {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)
    (g : N ⋊[φ] G) : N ≃ N where
  toFun := semidirectAct φ g
  invFun := semidirectAct φ g⁻¹
  left_inv := semidirectAct_inv_mul φ g
  right_inv := semidirectAct_mul_inv φ g

/-- Lifting convolution from `C`-channel signals `f : Fin C → N → ℝ` with kernel `ψ` to a
real-valued signal on `N ⋊[φ] G`, defined by
`[f ⋆ ψ](g) = ∑' z : N, ∑ k : Fin C, f k z * ψ k (semidirectAct φ g⁻¹ z)`. -/
noncomputable def liftingConv {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} {C : ℕ}
    (f ψ : Fin C → N → ℝ) (g : N ⋊[φ] G) : ℝ :=
  ∑' z : N, ∑ k : Fin C, f k z * ψ k (semidirectAct φ g⁻¹ z)

/-- Definitional unfolding of `liftingConv`. -/
theorem liftingConv_def {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} {C : ℕ}
    (f ψ : Fin C → N → ℝ) (g : N ⋊[φ] G) :
    liftingConv (φ := φ) f ψ g = ∑' z : N, ∑ k : Fin C, f k z * ψ k (semidirectAct φ g⁻¹ z) :=
  (rfl)

/-- On a finite translation group `N`, `liftingConv` reduces to a finite sum. -/
theorem liftingConv_eq_sum {N G : Type*} [Group N] [Fintype N] [Group G] {φ : G →* MulAut N}
    {C : ℕ} (f ψ : Fin C → N → ℝ) (g : N ⋊[φ] G) :
    liftingConv (φ := φ) f ψ g = ∑ z : N, ∑ k : Fin C, f k z * ψ k (semidirectAct φ g⁻¹ z) :=
  tsum_eq_sum fun _ hmem ↦ (hmem (Finset.mem_univ _)).elim

/-- Left-translation equivariance of `liftingConv` under `N ⋊[φ] G`. -/
theorem liftingConv_equivariant {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} {C : ℕ}
    (f ψ : Fin C → N → ℝ) (h g : N ⋊[φ] G) :
    liftingConv (φ := φ) (fun k z ↦ f k (semidirectAct φ h⁻¹ z)) ψ g =
      liftingConv (φ := φ) f ψ (h⁻¹ * g) := by
  rw [liftingConv_def, liftingConv_def, ← (semidirectActEquiv φ h).tsum_eq]
  refine congr_arg tsum (funext fun w ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  dsimp only [semidirectActEquiv, Equiv.coe_fn_mk]
  rw [semidirectAct_inv_mul, ← semidirectAct_mul, mul_inv_rev, inv_inv]

/-- Group convolution on `N ⋊[φ] G`, defined by
`[E ⋆ κ](g) = ∑' h : N ⋊[φ] G, E h * κ (g⁻¹ * h)`. -/
noncomputable def groupConv {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (E κ : (N ⋊[φ] G) → ℝ) (g : N ⋊[φ] G) : ℝ :=
  ∑' h : N ⋊[φ] G, E h * κ (g⁻¹ * h)

/-- Definitional unfolding of `groupConv`. -/
theorem groupConv_def {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (E κ : (N ⋊[φ] G) → ℝ) (g : N ⋊[φ] G) :
    groupConv E κ g = ∑' h : N ⋊[φ] G, E h * κ (g⁻¹ * h) :=
  (rfl)

/-- On finite `N` and `G`, `groupConv` reduces to a finite sum over `N × G`. -/
theorem groupConv_eq_sum {N G : Type*} [Group N] [Fintype N] [Group G] [Fintype G]
    {φ : G →* MulAut N} (E κ : (N ⋊[φ] G) → ℝ) (g : N ⋊[φ] G) :
    groupConv E κ g = ∑ p : N × G, E ⟨p.1, p.2⟩ * κ (g⁻¹ * ⟨p.1, p.2⟩) := by
  rw [groupConv_def, ← (SemidirectProduct.equivProd (N := N) (G := G) (φ := φ)).symm.tsum_eq]
  exact tsum_eq_sum fun _ hmem ↦ (hmem (Finset.mem_univ _)).elim

/-- Left-translation equivariance of `groupConv` under `N ⋊[φ] G`. -/
theorem groupConv_equivariant {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (E κ : (N ⋊[φ] G) → ℝ) (l g : N ⋊[φ] G) :
    groupConv (fun h ↦ E (l⁻¹ * h)) κ g = groupConv E κ (l⁻¹ * g) := by
  rw [groupConv_def, groupConv_def, ← (Equiv.mulLeft l).tsum_eq]
  refine congr_arg tsum (funext fun u ↦ ?_)
  rw [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_inv_rev, inv_inv, mul_assoc]

/-- Real regular-representation equivariance of a matrix `P : Matrix G G ℝ`:
`P d (g * l) = P (g⁻¹ * d) l` for all `g d l : G`. -/
def IsRealRegularEquivariant (G : Type*) [Group G] (P : Matrix G G ℝ) : Prop :=
  ∀ g d l : G, P d (g * l) = P (g⁻¹ * d) l

/-- Definitional unfolding of `IsRealRegularEquivariant`. -/
theorem isRealRegularEquivariant_def (G : Type*) [Group G] (P : Matrix G G ℝ) :
    IsRealRegularEquivariant G P ↔ ∀ g d l : G, P d (g * l) = P (g⁻¹ * d) l :=
  (Iff.rfl)

/-- Simplification characterization of `IsRealRegularEquivariant`. -/
@[simp]
theorem isRealRegularEquivariant_iff (G : Type*) [Group G] {P : Matrix G G ℝ} :
    IsRealRegularEquivariant G P ↔ ∀ g d l : G, P d (g * l) = P (g⁻¹ * d) l :=
  (Iff.rfl)

/-- Equivalence between `IsRealRegularEquivariant G P` and complex regular-matrix equivariance
`IsMatrixEquivariant (regularMatrix G) (regularMatrix G) (P.map Complex.ofReal)`. -/
theorem isRealRegularEquivariant_iff_isMatrixEquivariant (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] (P : Matrix G G ℝ) :
    IsRealRegularEquivariant G P ↔
      IsMatrixEquivariant (regularMatrix G) (regularMatrix G) (P.map Complex.ofReal) := by
  rw [isRealRegularEquivariant_iff, isMatrixEquivariant_iff]
  constructor
  · intro hP g
    ext d l
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL :
        (∑ u : G, (P.map Complex.ofReal) d u * regularMatrix G g u l) = (P d (g * l) : ℂ) := by
      simp [regularMatrix_apply, inv_mul_eq_iff_eq_mul]
    have hR :
        (∑ u : G, regularMatrix G g d u * (P.map Complex.ofReal) u l) = (P (g⁻¹ * d) l : ℂ) := by
      simp [regularMatrix_apply]
    rw [hL, hR, hP g d l]
  · intro hP g d l
    have h := congrFun (congrFun (hP g) d) l
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    have hL :
        (∑ u : G, (P.map Complex.ofReal) d u * regularMatrix G g u l) = (P d (g * l) : ℂ) := by
      simp [regularMatrix_apply, inv_mul_eq_iff_eq_mul]
    have hR :
        (∑ u : G, regularMatrix G g d u * (P.map Complex.ofReal) u l) = (P (g⁻¹ * d) l : ℂ) := by
      simp [regularMatrix_apply]
    rw [hL, hR] at h
    exact Complex.ofReal_injective h

/-- Fiberwise anti-aliasing along the group dimension `G` of a feature map `E : N × G → ℝ` using
a matrix `P : Matrix G G ℝ`: `∑ l : G, E (z, l) * P d l`. -/
def fiberAntiAlias {N G : Type*} [Fintype G] (E : N × G → ℝ) (P : Matrix G G ℝ)
    (z : N) (d : G) : ℝ :=
  ∑ l : G, E (z, l) * P d l

/-- Definitional unfolding of `fiberAntiAlias`. -/
theorem fiberAntiAlias_def {N G : Type*} [Fintype G] (E : N × G → ℝ) (P : Matrix G G ℝ)
    (z : N) (d : G) :
    fiberAntiAlias E P z d = ∑ l : G, E (z, l) * P d l :=
  (rfl)

/-- Matrix-vector form of fiberwise anti-aliasing:
`fiberAntiAlias E P z = P *ᵥ (fun l ↦ E (z, l))`. -/
theorem fiberAntiAlias_eq_mulVec {N G : Type*} [Fintype G] (E : N × G → ℝ) (P : Matrix G G ℝ)
    (z : N) :
    fiberAntiAlias E P z = P *ᵥ (fun l ↦ E (z, l)) := by
  ext d
  simp [fiberAntiAlias_def, Matrix.mulVec, dotProduct, mul_comm]

/-- Pure fiberwise `G`-equivariance of `fiberAntiAlias` when `P` is `G`-equivariant. -/
theorem fiberAntiAlias_equivariant {N G : Type*} [Group G] [Fintype G] (E : N × G → ℝ)
    {P : Matrix G G ℝ} (hP : IsRealRegularEquivariant G P) (g : G) (z : N) (d : G) :
    fiberAntiAlias (fun p ↦ E (p.1, g⁻¹ * p.2)) P z d = fiberAntiAlias E P z (g⁻¹ * d) := by
  rw [fiberAntiAlias_def, fiberAntiAlias_def]
  refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun l ↦ ?_).symm
  dsimp only
  rw [Equiv.coe_mulLeft, inv_mul_cancel_left, hP g d l]

/-- Full semidirect-product `(N ⋊[φ] G)`-equivariance of fiberwise anti-aliasing `fiberAntiAlias`
when `P` is `G`-equivariant. -/
theorem fiberAntiAlias_semidirect_equivariant {N G : Type*} [Group N] [Group G] [Fintype G]
    {φ : G →* MulAut N} (E : N × G → ℝ) {P : Matrix G G ℝ} (hP : IsRealRegularEquivariant G P)
    (h : N ⋊[φ] G) (z : N) (d : G) :
    fiberAntiAlias (fun p ↦ E ((h⁻¹ * ⟨p.1, p.2⟩).left, (h⁻¹ * ⟨p.1, p.2⟩).right)) P z d =
      fiberAntiAlias E P (h⁻¹ * ⟨z, d⟩).left (h⁻¹ * ⟨z, d⟩).right := by
  have h1 := fiberAntiAlias_equivariant
    (fun p ↦ E (semidirectAct φ h⁻¹ p.1, p.2)) hP h.right z d
  simpa [fiberAntiAlias_def, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    semidirectAct_apply] using h1

/-- Normalized empirical equivariance error of a map `H : X → Y` at input `x` with respect to
input action `ρIn` and output action `ρOut`:
`|G|⁻¹ * ∑ g : G, ‖H (ρIn g x) - ρOut g (H x)‖ ^ 2 / ‖H x‖ ^ 2`. -/
noncomputable def equivarianceError {G X Y : Type*} [Fintype G]
    [NormedAddCommGroup Y] (H : X → Y) (ρIn : G → X → X) (ρOut : G → Y → Y) (x : X) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖H (ρIn g x) - ρOut g (H x)‖ ^ 2 / ‖H x‖ ^ 2

/-- Definitional unfolding of `equivarianceError`. -/
theorem equivarianceError_def {G X Y : Type*} [Fintype G]
    [NormedAddCommGroup Y] (H : X → Y) (ρIn : G → X → X) (ρOut : G → Y → Y) (x : X) :
    equivarianceError H ρIn ρOut x =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖H (ρIn g x) - ρOut g (H x)‖ ^ 2 / ‖H x‖ ^ 2 :=
  (rfl)

/-- Nonnegativity of `equivarianceError`. -/
theorem equivarianceError_nonneg {G X Y : Type*} [Fintype G]
    [NormedAddCommGroup Y] (H : X → Y) (ρIn : G → X → X) (ρOut : G → Y → Y) (x : X) :
    0 ≤ equivarianceError H ρIn ρOut x := by
  rw [equivarianceError_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- On nonzero outputs `H x ≠ 0`, `equivarianceError` vanishes if and only if `H` is
equivariant at `x` for all `g : G`. -/
theorem equivarianceError_eq_zero_iff {G X Y : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup Y] (H : X → Y) (ρIn : G → X → X) (ρOut : G → Y → Y)
    {x : X} (hx : H x ≠ 0) :
    equivarianceError H ρIn ρOut x = 0 ↔ ∀ g : G, H (ρIn g x) = ρOut g (H x) := by
  have hcard_inv : (Fintype.card G : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hnorm_sq : ‖H x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [equivarianceError_def, mul_eq_zero, or_iff_right_of_imp (fun h ↦ (hcard_inv h).elim),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))]
  constructor
  · intro h g
    have hg := h g (Finset.mem_univ g)
    rw [div_eq_zero_iff, or_iff_left hnorm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hg
    exact hg
  · intro h g _
    rw [h g, sub_self, norm_zero, sq, mul_zero, zero_div]

end SemidirectAndConv

end Papers.arxiv_2504_17258
