module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clauson Carvalho da Silva, Christian
   Lessig, "Variational symplectic diagonally implicit Runge-Kutta methods for isospectral
   systems", arXiv:2112.13721v1, https://arxiv.org/abs/2112.13721v1, DOI:
   https://doi.org/10.1007/s10543-022-00932-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.ScaledCayley
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Momentum Maps, Continuous Lie--Poisson Reduction, and Cayley Inverse Calculus (`arXiv:2112.13721`)

Formalization of Lie--Poisson reconstruction and retraction inverse calculus from Section 2.2
(`preliminaries.tex`), Appendix A
(`right_invariance.tex`), and variational retraction perturbations:

1. **Momentum maps**: `leftMomentumMap` ($g^\dagger p$), `rightMomentumMap` ($p g^\dagger$), and
   left/right cotangent-lift invariance and equivariance.
2. **Frobenius duals, gradients & continuous Lie--Poisson equivalence**:
   `frobeniusRealDualCLM`, `hasFDerivAt_quadraticForm`, `hasGradientAt_quadraticForm`,
   `hamLeftVecField`, `hamRightVecField`, continuous Lie--Poisson equivalence, and shared flow
   invariance lemmas.
3. **Cayley inverse calculus**: `scaledCayleyInv`, right/left inverse identities, Fr\'echet
   differentiability, and `twoStep_scaledCayley_variation` for discrete variations.

## Main declarations

* **Momentum maps**: `leftMomentumMap`, `leftMomentumMap_def`, `rightMomentumMap`,
  `rightMomentumMap_def`, `leftMomentumMap_leftAction`, `leftMomentumMap_rightAction`,
  `rightMomentumMap_rightAction`, `rightMomentumMap_leftAction`.
* **Frobenius duals, gradients & Lie--Poisson**: `frobeniusRealDualCLM`,
  `frobeniusRealDualCLM_def`, `frobeniusRealDualCLM_apply`, `frobeniusRealDualCLM_injective`,
  `frobeniusRealDualCLM_lie_eq_coadjointStarProj`, `hasFDerivAt_quadraticForm`,
  `hasGradientAt_quadraticForm`, `hamLeftVecField`, `hamLeftVecField_def`, `hamRightVecField`,
  `hamRightVecField_def`, `hasDerivAt_leftMomentumMap_liePoisson`,
  `hasDerivAt_leftMomentumMap_of_hamLeftVecField`, `liePoissonRHS_eq_coadjointStarProj`,
  `hasDerivAt_leftMomentumMap_coadjointStarProj`, `hasDerivAt_rightMomentumMap_liePoisson`,
  `hasDerivAt_rightMomentumMap_of_hamRightVecField`.
* **Flow & Cayley inverse helpers**: `conjTransposeRealEqTranspose`, `frobInnerSmulLeft`,
  `frobInnerSmulRight`, `inner_lie_conjTranspose_self`, `isUnit_of_mul_eq_one`,
  `hasDerivAt_norm_sq_eq_zero_of_skewHermitian_flow`, `skewHermitian_const_along_flow`,
  `scaledCayleyInv`, `scaledCayleyInv_def`, `scaledCayley_scaledCayleyInv`,
  `one_add_scaledCayley_eq`, `isUnit_one_add_scaledCayley`, `scaledCayleyInv_scaledCayley`,
  `differentiableAt_scaledCayleyInv`, `twoStep_scaledCayley_variation`.

## Source correspondence

* `preliminaries.tex`: lines 10--13, 59--94.
* `right_invariance.tex`: lines 5--13.

## Formalization notes

* `preliminaries.tex:71-72`: claims reductivity of $\mathfrak{g}$ implies
  $[\mathfrak{g}^\dagger, \mathfrak{g}] \subseteq \mathfrak{g}$; the true sufficient condition is
  conjugate-transpose closure (`Matrix.IsConjTransposeClosed`, used in
  `liePoissonRHS_eq_coadjointStarProj`).
* `right_invariance.tex:5`: writes $h \cdot (g, p) = (hg, (h^\dagger)^{-1})$, omitting $p$ in
  the second factor; the cotangent lift is $h \cdot (g, p) = (hg, (h^\dagger)^{-1} p)$
  (`rightMomentumMap_leftAction`).
* `right_invariance.tex:9-10`: evaluates $\nabla H$ and $B$ at $g^\dagger p$ instead of
  $p g^\dagger$; for the right-invariant Hamiltonian $\tilde{H}(g,p) = H(p g^\dagger)$, the
  equations are $\dot{g} = B(p g^\dagger)^\dagger g$ and $\dot{p} = -B(p g^\dagger) p$, yielding
  $\dot{\mu} = -[B(\mu), \mu]$ (`hasDerivAt_rightMomentumMap_liePoisson`).
-/

public section

namespace Papers.arxiv_2112_13721

open Filter Matrix Topology
open scoped Matrix Matrix.Norms.Frobenius

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Real Matrix Conjugate-Transpose and Frobenius Helpers -/

section SharedHelpers

/-- Conjugate transpose of a real matrix equals its transpose. -/
theorem conjTransposeRealEqTranspose {m n : Type*} (A : Matrix m n ℝ) : Aᴴ = Aᵀ :=
  Matrix.conjTranspose_eq_transpose_of_trivial A

private lemma conjTranspose_real_smul_lp {n 𝕜 : Type*} [RCLike 𝕜] (r : ℝ)
    (A : Matrix n n 𝕜) : (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply]
  exact star_smul r (A j i)

/-- Real scalar multiplication pulls out on the left of the real Frobenius inner product. -/
theorem frobInnerSmulLeft {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] (r : ℝ)
    (A B : Matrix n n 𝕜) : inner ℝ (r • A) B = r * inner ℝ A B := by
  rw [Matrix.frobeniusRealInner_eq_trace, Matrix.frobeniusRealInner_eq_trace,
    conjTranspose_real_smul_lp, Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re]

/-- Real scalar multiplication pulls out on the right of the real Frobenius inner product. -/
theorem frobInnerSmulRight {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] (r : ℝ)
    (A B : Matrix n n 𝕜) : inner ℝ A (r • B) = r * inner ℝ A B := by
  rw [real_inner_comm, frobInnerSmulLeft, real_inner_comm]

/-- Orthogonality of `A` against `[Aᴴ, W]` in the real Frobenius inner product. -/
theorem inner_lie_conjTranspose_self {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (A W : Matrix n n 𝕜) : inner ℝ A ⁅Aᴴ, W⁆ = 0 := by
  rw [real_inner_comm, Matrix.frobeniusRealInner_lie_left, Matrix.conjTranspose_conjTranspose]
  change inner ℝ W (A * A - A * A) = 0
  simp

/-- Orthogonality of `W` against `[B, W]` when `B` is skew-Hermitian. -/
theorem inner_self_lie_of_skewHermitian {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {B : Matrix n n 𝕜} (hB : Bᴴ = -B) (W : Matrix n n 𝕜) : inner ℝ W ⁅B, W⁆ = 0 := by
  have h1 : inner ℝ ⁅B, W⁆ W = inner ℝ W ⁅Bᴴ, W⁆ := Matrix.frobeniusRealInner_lie_left B W W
  have h2 : ⁅Bᴴ, W⁆ = -⁅B, W⁆ := by
    change Bᴴ * W - W * Bᴴ = -(B * W - W * B)
    rw [hB]
    noncomm_ring
  rw [h2, inner_neg_right, real_inner_comm] at h1
  linarith

/-- Right-inverse witness implies matrix invertibility over a field. -/
theorem isUnit_of_mul_eq_one {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    {A B : Matrix n n 𝕜} (h : A * B = 1) : IsUnit A := by
  have hba : B.det * A.det = 1 := by
    rw [mul_comm, ← Matrix.det_mul, h, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det A).mpr
    ⟨⟨A.det, B.det, by rw [← Matrix.det_mul, h, Matrix.det_one], hba⟩, rfl⟩

end SharedHelpers

/-! ### Momentum Maps (`preliminaries.tex:83-85`, `right_invariance.tex:5`) -/

section MomentumMaps

variable {n R : Type*} [Fintype n]

/-- Left-invariant momentum map `J_L(g, p) = gᴴ * p` on `M_n(R) × M_n(R)`. -/
def leftMomentumMap [Mul R] [AddCommMonoid R] [Star R] (g p : Matrix n n R) : Matrix n n R :=
  gᴴ * p

/-- Definitional unfolding of `leftMomentumMap`. -/
theorem leftMomentumMap_def [Mul R] [AddCommMonoid R] [Star R] (g p : Matrix n n R) :
    leftMomentumMap g p = gᴴ * p := by rfl

/-- Right-invariant momentum map `J_R(g, p) = p * gᴴ` on `M_n(R) × M_n(R)`. -/
def rightMomentumMap [Mul R] [AddCommMonoid R] [Star R] (g p : Matrix n n R) : Matrix n n R :=
  p * gᴴ

/-- Definitional unfolding of `rightMomentumMap`. -/
theorem rightMomentumMap_def [Mul R] [AddCommMonoid R] [Star R] (g p : Matrix n n R) :
    rightMomentumMap g p = p * gᴴ := by rfl

section MomentumZero

variable [NonUnitalSemiring R] [StarRing R]

@[simp, grind =]
theorem leftMomentumMap_zero_left (p : Matrix n n R) :
    leftMomentumMap (0 : Matrix n n R) p = 0 := by
  simp [leftMomentumMap_def]

@[simp, grind =]
theorem leftMomentumMap_zero_right (g : Matrix n n R) :
    leftMomentumMap g (0 : Matrix n n R) = 0 := by
  simp [leftMomentumMap_def]

@[simp, grind =]
theorem rightMomentumMap_zero_left (g : Matrix n n R) :
    rightMomentumMap g (0 : Matrix n n R) = 0 := by
  simp [rightMomentumMap_def]

@[simp, grind =]
theorem rightMomentumMap_zero_right (p : Matrix n n R) :
    rightMomentumMap (0 : Matrix n n R) p = 0 := by
  simp [rightMomentumMap_def]

end MomentumZero

section MomentumEquivariance

variable [DecidableEq n] [CommRing R] [StarRing R]

@[simp, grind =]
theorem leftMomentumMap_one_left (p : Matrix n n R) :
    leftMomentumMap (1 : Matrix n n R) p = p := by
  simp [leftMomentumMap_def]

@[simp, grind =]
theorem rightMomentumMap_one_left (p : Matrix n n R) :
    rightMomentumMap (1 : Matrix n n R) p = p := by
  simp [rightMomentumMap_def]

/-- Left invariance of `leftMomentumMap` under the cotangent-lifted left action
`h · (g, p) = (h * g, (hᴴ)⁻¹ * p)`. -/
theorem leftMomentumMap_leftAction {h g p : Matrix n n R} (hh : IsUnit h) :
    leftMomentumMap (h * g) ((hᴴ)⁻¹ * p) = leftMomentumMap g p := by
  have hhd : IsUnit (hᴴ).det := by
    rw [det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hh).star
  rw [leftMomentumMap_def, leftMomentumMap_def, conjTranspose_mul]
  calc (gᴴ * hᴴ) * ((hᴴ)⁻¹ * p)
      = gᴴ * (hᴴ * (hᴴ)⁻¹) * p := by simp only [Matrix.mul_assoc]
    _ = gᴴ * p := by rw [mul_nonsing_inv _ hhd, Matrix.mul_one]

/-- Adjoint equivariance of `leftMomentumMap` under the cotangent-lifted right action
`(g, p) · h = (g * h, p * (hᴴ)⁻¹)`. -/
theorem leftMomentumMap_rightAction (g p h : Matrix n n R) :
    leftMomentumMap (g * h) (p * (hᴴ)⁻¹) = hᴴ * leftMomentumMap g p * (hᴴ)⁻¹ := by
  rw [leftMomentumMap_def, leftMomentumMap_def, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Right invariance of `rightMomentumMap` under the cotangent-lifted right action
`(g, p) · h = (g * h, p * (hᴴ)⁻¹)`. -/
theorem rightMomentumMap_rightAction {g p h : Matrix n n R} (hh : IsUnit h) :
    rightMomentumMap (g * h) (p * (hᴴ)⁻¹) = rightMomentumMap g p := by
  have hhd : IsUnit (hᴴ).det := by
    rw [det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hh).star
  rw [rightMomentumMap_def, rightMomentumMap_def, conjTranspose_mul]
  calc (p * (hᴴ)⁻¹) * (hᴴ * gᴴ)
      = p * ((hᴴ)⁻¹ * hᴴ) * gᴴ := by simp only [Matrix.mul_assoc]
    _ = p * gᴴ := by rw [nonsing_inv_mul _ hhd, Matrix.mul_one]

/-- Adjoint equivariance of `rightMomentumMap` under the cotangent-lifted left action
`h · (g, p) = (h * g, (hᴴ)⁻¹ * p)`. -/
theorem rightMomentumMap_leftAction (h g p : Matrix n n R) :
    rightMomentumMap (h * g) ((hᴴ)⁻¹ * p) = (hᴴ)⁻¹ * rightMomentumMap g p * hᴴ := by
  rw [rightMomentumMap_def, rightMomentumMap_def, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end MomentumEquivariance

end MomentumMaps

/-! ### Frobenius Duals, Gradients, and Continuous Lie--Poisson Equivalence -/

section FrobeniusAnalysis

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- Continuous `ℝ`-linear functional `η ↦ ⟪μ, η⟫_ℝ = Re tr(μᴴ η)` representing `μ` in the
Frobenius dual `(M_n(𝕜))*`. -/
noncomputable def frobeniusRealDualCLM (μ : Matrix n n 𝕜) : Matrix n n 𝕜 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun η ↦ inner ℝ μ η
       map_add' := fun η₁ η₂ ↦ inner_add_right μ η₁ η₂
       map_smul' := fun r η ↦ by
         rw [frobeniusRealInner_eq_trace, frobeniusRealInner_eq_trace, Matrix.mul_smul,
           Matrix.trace_smul, RCLike.smul_re, RingHom.id_apply, smul_eq_mul] } :
      Matrix n n 𝕜 →ₗ[ℝ] ℝ)

/-- Definitional unfolding of `frobeniusRealDualCLM`. -/
theorem frobeniusRealDualCLM_def (μ : Matrix n n 𝕜) :
    frobeniusRealDualCLM μ =
      LinearMap.toContinuousLinearMap
        ({ toFun := fun η ↦ inner ℝ μ η
           map_add' := fun η₁ η₂ ↦ inner_add_right μ η₁ η₂
           map_smul' := fun r η ↦ by
             rw [frobeniusRealInner_eq_trace, frobeniusRealInner_eq_trace, Matrix.mul_smul,
               Matrix.trace_smul, RCLike.smul_re, RingHom.id_apply, smul_eq_mul] } :
          Matrix n n 𝕜 →ₗ[ℝ] ℝ) := by rfl

/-- Evaluation of `frobeniusRealDualCLM`. -/
@[simp, grind =]
theorem frobeniusRealDualCLM_apply (μ η : Matrix n n 𝕜) :
    frobeniusRealDualCLM μ η = inner ℝ μ η := by rfl

/-- The Frobenius real dual map `μ ↦ frobeniusRealDualCLM μ` is injective. -/
theorem frobeniusRealDualCLM_injective :
    Function.Injective (frobeniusRealDualCLM (n := n) (𝕜 := 𝕜)) := by
  intro μ₁ μ₂ h
  refine ext_inner_right ℝ fun η ↦ ?_
  simpa only [frobeniusRealDualCLM_apply] using ContinuousLinearMap.ext_iff.mp h η

/-- Duality between `ad_ξ(η) = [ξ, η]` and `Matrix.coadjointStarProj g ξ μ` under
`frobeniusRealDualCLM`. -/
theorem frobeniusRealDualCLM_lie_eq_coadjointStarProj [DecidableEq n]
    (g : LieSubalgebra ℝ (Matrix n n 𝕜)) (ξ : Matrix n n 𝕜) {η : Matrix n n 𝕜} (hη : η ∈ g)
    (μ : Matrix n n 𝕜) :
    frobeniusRealDualCLM μ ⁅ξ, η⁆ = frobeniusRealDualCLM (coadjointStarProj g ξ μ) η := by
  rw [frobeniusRealDualCLM_apply, frobeniusRealDualCLM_apply, real_inner_comm,
    frobeniusRealInner_lie_eq_coadjointStarProj g ξ hη μ, real_inner_comm]

/-- Fr\'echet derivative of a kinetic-type quadratic form `X ↦ (1 / 2 : ℝ) * ⟪M X, X⟫_ℝ` for a
self-adjoint continuous `ℝ`-linear map `M : M_n(𝕜) →L[ℝ] M_n(𝕜)`. -/
theorem hasFDerivAt_quadraticForm (M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
    (hM : ∀ X Y, inner ℝ (M X) Y = inner ℝ X (M Y)) (X : Matrix n n 𝕜) :
    HasFDerivAt (fun Y ↦ (1 / 2 : ℝ) * inner ℝ (M Y) Y) (frobeniusRealDualCLM (M X)) X := by
  have hinner : HasFDerivAt (fun Y ↦ inner ℝ (M Y) Y)
      ((fderivInnerCLM ℝ (M X, X)).comp (M.prod (ContinuousLinearMap.id ℝ (Matrix n n 𝕜)))) X :=
    M.hasFDerivAt.inner ℝ (hasFDerivAt_id X)
  have hhalf := hinner.const_mul (1 / 2 : ℝ)
  refine hhalf.congr_fderiv (ContinuousLinearMap.ext fun η ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    frobeniusRealDualCLM_apply, smul_eq_mul]
  rw [hM η X, real_inner_comm η (M X)]
  ring

/-- Frobenius gradient of a kinetic-type quadratic form `X ↦ (1 / 2 : ℝ) * ⟪M X, X⟫_ℝ` for a
self-adjoint continuous `ℝ`-linear map `M : M_n(𝕜) →L[ℝ] M_n(𝕜)`. -/
theorem hasGradientAt_quadraticForm (M : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜)
    (hM : ∀ X Y, inner ℝ (M X) Y = inner ℝ X (M Y)) (X : Matrix n n 𝕜) :
    HasGradientAt (fun Y ↦ (1 / 2 : ℝ) * inner ℝ (M Y) Y) (M X) X := by
  rw [hasGradientAt_iff_isLittleO]
  have hlo := hasFDerivAt_iff_isLittleO.mp (hasFDerivAt_quadraticForm M hM X)
  simpa only [frobeniusRealDualCLM_apply] using hlo

private noncomputable def conjTransposeCLM : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := Matrix.conjTranspose
       map_add' := Matrix.conjTranspose_add
       map_smul' := fun r A ↦ conjTranspose_real_smul_lp r A } :
      Matrix n n 𝕜 →ₗ[ℝ] Matrix n n 𝕜)

/-- Canonical left-invariant Hamiltonian vector field on `M_n(𝕜) × M_n(𝕜)` associated to
`B = (∇H)ᴴ`: `(g, p) ↦ (g * (B (gᴴ * p))ᴴ, -(p * B (gᴴ * p)))`. -/
def hamLeftVecField (B : Matrix n n 𝕜 → Matrix n n 𝕜) (gp : Matrix n n 𝕜 × Matrix n n 𝕜) :
    Matrix n n 𝕜 × Matrix n n 𝕜 :=
  (gp.1 * (B (leftMomentumMap gp.1 gp.2))ᴴ, -(gp.2 * B (leftMomentumMap gp.1 gp.2)))

/-- Definitional unfolding of `hamLeftVecField`. -/
theorem hamLeftVecField_def (B : Matrix n n 𝕜 → Matrix n n 𝕜)
    (gp : Matrix n n 𝕜 × Matrix n n 𝕜) :
    hamLeftVecField B gp =
      (gp.1 * (B (leftMomentumMap gp.1 gp.2))ᴴ, -(gp.2 * B (leftMomentumMap gp.1 gp.2))) := by rfl

/-- First component of `hamLeftVecField`. -/
@[simp, grind =]
theorem hamLeftVecField_fst (B : Matrix n n 𝕜 → Matrix n n 𝕜)
    (gp : Matrix n n 𝕜 × Matrix n n 𝕜) :
    (hamLeftVecField B gp).1 = gp.1 * (B (leftMomentumMap gp.1 gp.2))ᴴ := by rfl

/-- Second component of `hamLeftVecField`. -/
@[simp, grind =]
theorem hamLeftVecField_snd (B : Matrix n n 𝕜 → Matrix n n 𝕜)
    (gp : Matrix n n 𝕜 × Matrix n n 𝕜) :
    (hamLeftVecField B gp).2 = -(gp.2 * B (leftMomentumMap gp.1 gp.2)) := by rfl

/-- Canonical right-invariant Hamiltonian vector field on `M_n(𝕜) × M_n(𝕜)` associated to
`B = (∇H)ᴴ`: `(g, p) ↦ ((B (p * gᴴ))ᴴ * g, -(B (p * gᴴ) * p))`. -/
def hamRightVecField (B : Matrix n n 𝕜 → Matrix n n 𝕜) (gp : Matrix n n 𝕜 × Matrix n n 𝕜) :
    Matrix n n 𝕜 × Matrix n n 𝕜 :=
  ((B (rightMomentumMap gp.1 gp.2))ᴴ * gp.1, -(B (rightMomentumMap gp.1 gp.2) * gp.2))

/-- Definitional unfolding of `hamRightVecField`. -/
theorem hamRightVecField_def (B : Matrix n n 𝕜 → Matrix n n 𝕜)
    (gp : Matrix n n 𝕜 × Matrix n n 𝕜) :
    hamRightVecField B gp =
      ((B (rightMomentumMap gp.1 gp.2))ᴴ * gp.1, -(B (rightMomentumMap gp.1 gp.2) * gp.2)) := by rfl

/-- First component of `hamRightVecField`. -/
@[simp, grind =]
theorem hamRightVecField_fst (B : Matrix n n 𝕜 → Matrix n n 𝕜)
    (gp : Matrix n n 𝕜 × Matrix n n 𝕜) :
    (hamRightVecField B gp).1 = (B (rightMomentumMap gp.1 gp.2))ᴴ * gp.1 := by rfl

/-- Second component of `hamRightVecField`. -/
@[simp, grind =]
theorem hamRightVecField_snd (B : Matrix n n 𝕜 → Matrix n n 𝕜)
    (gp : Matrix n n 𝕜 × Matrix n n 𝕜) :
    (hamRightVecField B gp).2 = -(B (rightMomentumMap gp.1 gp.2) * gp.2) := by rfl

/-- Continuous Lie--Poisson reduction for left-invariant Hamiltonian reconstruction: if `(g, p)`
solves `g'(t) = g(t) * (B μ)ᴴ` and `p'(t) = -(p(t) * B μ)` where `μ = leftMomentumMap (g t) (p t)`,
then `d/dt (leftMomentumMap (g t) (p t)) = [B μ, μ]`. -/
theorem hasDerivAt_leftMomentumMap_liePoisson {g p : ℝ → Matrix n n 𝕜}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {t : ℝ}
    (hg : HasDerivAt g (g t * (B (leftMomentumMap (g t) (p t)))ᴴ) t)
    (hp : HasDerivAt p (-(p t * B (leftMomentumMap (g t) (p t)))) t) :
    HasDerivAt (fun s ↦ leftMomentumMap (g s) (p s))
      ⁅B (leftMomentumMap (g t) (p t)), leftMomentumMap (g t) (p t)⁆ t := by
  classical
  have hg_conj : HasDerivAt (fun s ↦ (g s)ᴴ)
      ((g t * (B (leftMomentumMap (g t) (p t)))ᴴ)ᴴ) t :=
    ((conjTransposeCLM (n := n) (𝕜 := 𝕜)).hasFDerivAt.comp_hasDerivAt t hg).congr_deriv rfl
  have hprod := hg_conj.mul hp
  have heq : (fun s ↦ leftMomentumMap (g s) (p s)) = fun s ↦ (g s)ᴴ * p s :=
    funext fun s ↦ leftMomentumMap_def (g s) (p s)
  rw [heq]
  refine hprod.congr_deriv ?_
  have hbr : ∀ X Y : Matrix n n 𝕜, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
  rw [leftMomentumMap_def, hbr, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_neg,
    Matrix.mul_assoc, ← Matrix.mul_assoc (g t)ᴴ (p t), ← sub_eq_add_neg]

/-- Continuous Lie--Poisson reduction phrased directly on `hamLeftVecField`:
a solution `(g, p)` to `(g, p)'(t) = hamLeftVecField B (g t, p t)` satisfies
`d/dt (leftMomentumMap (g t) (p t)) = [B μ, μ]`. -/
theorem hasDerivAt_leftMomentumMap_of_hamLeftVecField {g p : ℝ → Matrix n n 𝕜}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {t : ℝ}
    (hgp : HasDerivAt (fun s ↦ (g s, p s)) (hamLeftVecField B (g t, p t)) t) :
    HasDerivAt (fun s ↦ leftMomentumMap (g s) (p s))
      ⁅B (leftMomentumMap (g t) (p t)), leftMomentumMap (g t) (p t)⁆ t :=
  hasDerivAt_leftMomentumMap_liePoisson hgp.fst hgp.snd

/-- On a `†`-closed Lie subalgebra `g_alg`, the Lie--Poisson right-hand side `[B μ, μ]` for a
Hamiltonian `H` with Frobenius gradient `gμ` (`HasGradientAt H gμ μ`, `B μ = gμᴴ`) equals
the projected coadjoint action `coadjointStarProj g_alg gμ μ`. -/
theorem liePoissonRHS_eq_coadjointStarProj [DecidableEq n]
    {g_alg : LieSubalgebra ℝ (Matrix n n 𝕜)}
    (hg : IsConjTransposeClosed (g_alg : Set (Matrix n n 𝕜)))
    {H : Matrix n n 𝕜 → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜} {gμ μ : Matrix n n 𝕜}
    (hH : HasGradientAt H gμ μ) (hB : B μ = gμᴴ) (hgμ : gμ ∈ g_alg) (hμ : μ ∈ g_alg) :
    coadjointStarProj g_alg (gradient H μ) μ = ⁅B μ, μ⁆ ∧
      coadjointStarProj g_alg gμ μ = ⁅gμᴴ, μ⁆ ∧ ⁅B μ, μ⁆ ∈ g_alg := by
  have hgrad : gradient H μ = gμ := hH.gradient
  obtain ⟨hmem, heq⟩ := coadjointStarProj_eq_lie_of_isConjTransposeClosed g_alg hg hgμ hμ
  rw [hgrad, hB]
  exact ⟨heq, heq, hB ▸ hmem⟩

/-- Full continuous Lie--Poisson equivalence for a left-invariant Hamiltonian system. -/
theorem hasDerivAt_leftMomentumMap_coadjointStarProj [DecidableEq n]
    {g_alg : LieSubalgebra ℝ (Matrix n n 𝕜)}
    (hg_closed : IsConjTransposeClosed (g_alg : Set (Matrix n n 𝕜)))
    {H : Matrix n n 𝕜 → ℝ} {B : Matrix n n 𝕜 → Matrix n n 𝕜}
    {g p : ℝ → Matrix n n 𝕜} {gμ : Matrix n n 𝕜} {t : ℝ}
    (hgp : HasDerivAt (fun s ↦ (g s, p s)) (hamLeftVecField B (g t, p t)) t)
    (hH : HasGradientAt H gμ (leftMomentumMap (g t) (p t)))
    (hB : B (leftMomentumMap (g t) (p t)) = gμᴴ)
    (hgμ : gμ ∈ g_alg) (hμ : leftMomentumMap (g t) (p t) ∈ g_alg) :
    HasDerivAt (fun s ↦ leftMomentumMap (g s) (p s))
      (coadjointStarProj g_alg (gradient H (leftMomentumMap (g t) (p t)))
        (leftMomentumMap (g t) (p t))) t := by
  have hderiv := hasDerivAt_leftMomentumMap_of_hamLeftVecField hgp
  have hrhs := (liePoissonRHS_eq_coadjointStarProj hg_closed hH hB hgμ hμ).1
  rwa [← hrhs] at hderiv

/-- Continuous Lie--Poisson reduction for right-invariant Hamiltonian reconstruction: if `(g, p)`
solves `g'(t) = (B μ)ᴴ * g(t)` and `p'(t) = -(B μ * p(t))` where
`μ = rightMomentumMap (g t) (p t)`, then `d/dt (rightMomentumMap (g t) (p t)) = -[B μ, μ]`. -/
theorem hasDerivAt_rightMomentumMap_liePoisson {g p : ℝ → Matrix n n 𝕜}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {t : ℝ}
    (hg : HasDerivAt g ((B (rightMomentumMap (g t) (p t)))ᴴ * g t) t)
    (hp : HasDerivAt p (-(B (rightMomentumMap (g t) (p t)) * p t)) t) :
    HasDerivAt (fun s ↦ rightMomentumMap (g s) (p s))
      (-⁅B (rightMomentumMap (g t) (p t)), rightMomentumMap (g t) (p t)⁆) t := by
  classical
  have hg_conj : HasDerivAt (fun s ↦ (g s)ᴴ)
      (((B (rightMomentumMap (g t) (p t)))ᴴ * g t)ᴴ) t :=
    ((conjTransposeCLM (n := n) (𝕜 := 𝕜)).hasFDerivAt.comp_hasDerivAt t hg).congr_deriv rfl
  have hprod := hp.mul hg_conj
  have heq : (fun s ↦ rightMomentumMap (g s) (p s)) = fun s ↦ p s * (g s)ᴴ :=
    funext fun s ↦ rightMomentumMap_def (g s) (p s)
  rw [heq]
  refine hprod.congr_deriv ?_
  have hbr : ∀ X Y : Matrix n n 𝕜, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
  rw [rightMomentumMap_def, hbr, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.neg_mul,
    ← Matrix.mul_assoc (p t), Matrix.mul_assoc (B (p t * (g t)ᴴ))]
  noncomm_ring

/-- Continuous Lie--Poisson reduction phrased directly on `hamRightVecField`. -/
theorem hasDerivAt_rightMomentumMap_of_hamRightVecField {g p : ℝ → Matrix n n 𝕜}
    {B : Matrix n n 𝕜 → Matrix n n 𝕜} {t : ℝ}
    (hgp : HasDerivAt (fun s ↦ (g s, p s)) (hamRightVecField B (g t, p t)) t) :
    HasDerivAt (fun s ↦ rightMomentumMap (g s) (p s))
      (-⁅B (rightMomentumMap (g t) (p t)), rightMomentumMap (g t) (p t)⁆) t :=
  hasDerivAt_rightMomentumMap_liePoisson hgp.fst hgp.snd

/-- Continuous squared-norm conservation along a skew-Hermitian Lax flow `W'(t) = [B, W t]`. -/
theorem hasDerivAt_norm_sq_eq_zero_of_skewHermitian_flow
    {W : ℝ → Matrix n n 𝕜} {B : Matrix n n 𝕜} {t : ℝ}
    (hB : Bᴴ = -B) (hW : HasDerivAt W ⁅B, W t⁆ t) :
    HasDerivAt (fun s ↦ ‖W s‖ ^ 2) 0 t := by
  have hfn : (fun s ↦ ‖W s‖ ^ 2) = fun s ↦ inner ℝ (W s) (W s) :=
    funext fun s ↦ (real_inner_self_eq_norm_sq (W s)).symm
  rw [hfn]
  refine (hW.inner ℝ hW).congr_deriv ?_
  have h0 : inner ℝ (W t) ⁅B, W t⁆ = 0 := inner_self_lie_of_skewHermitian hB (W t)
  have h0' : inner ℝ ⁅B, W t⁆ (W t) = 0 := by rw [real_inner_comm, h0]
  rw [h0, h0', add_zero]

/-- Skew-Hermiticity is preserved globally along any Lax flow with skew-Hermitian generator. -/
theorem skewHermitian_const_along_flow
    {W : ℝ → Matrix n n 𝕜} (B : ℝ → Matrix n n 𝕜) (hB : ∀ s, (B s)ᴴ = -B s)
    (hW : ∀ s, HasDerivAt W ⁅B s, W s⁆ s) {t₀ : ℝ} (ht₀ : (W t₀)ᴴ = -W t₀) (t : ℝ) :
    (W t)ᴴ = -W t := by
  let G : ℝ → Matrix n n 𝕜 := fun s ↦ (W s)ᴴ + W s
  have hG_deriv : ∀ s, HasDerivAt G ⁅B s, G s⁆ s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ (W r)ᴴ) (⁅B s, W s⁆ᴴ) s :=
      ((conjTransposeCLM (n := n) (𝕜 := 𝕜)).hasFDerivAt.comp_hasDerivAt s (hW s)).congr_deriv rfl
    refine (h1.add (hW s)).congr_deriv ?_
    have hbr : ∀ X Y : Matrix n n 𝕜, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
    change ⁅B s, W s⁆ᴴ + ⁅B s, W s⁆ = ⁅B s, (W s)ᴴ + W s⁆
    rw [hbr, hbr, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hB s]
    noncomm_ring
  have hnorm_deriv : ∀ s, HasDerivAt (fun r ↦ ‖G r‖ ^ 2) 0 s := fun s ↦
    hasDerivAt_norm_sq_eq_zero_of_skewHermitian_flow (hB s) (hG_deriv s)
  have hconst : ‖G t‖ ^ 2 = ‖G t₀‖ ^ 2 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hnorm_deriv s).differentiableAt)
      (fun s ↦ (hnorm_deriv s).deriv) t t₀
  have hG0 : ‖G t‖ ^ 2 = 0 := by simpa [G, ht₀] using hconst
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hG0))

end FrobeniusAnalysis

/-! ### Scaled Cayley Inverse and Two-Step Discrete Variations -/

section CayleyInverse

attribute [local instance 1050] Matrix.frobeniusTopologicalSpace

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Explicit inverse `scaledCayleyInv Q = 2 • ((1 + Q)⁻¹ * (Q - 1))` of `Matrix.scaledCayley` on
matrices where `1 + Q` is invertible. -/
noncomputable def scaledCayleyInv (Q : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  (2 : ℝ) • ((1 + Q)⁻¹ * (Q - 1))

/-- Definitional unfolding of `scaledCayleyInv`. -/
theorem scaledCayleyInv_def (Q : Matrix n n 𝕜) :
    scaledCayleyInv Q = (2 : ℝ) • ((1 + Q)⁻¹ * (Q - 1)) := by rfl

/-- Right inverse identity `Matrix.scaledCayley (scaledCayleyInv Q) = Q` when `1 + Q` is a unit. -/
@[simp]
theorem scaledCayley_scaledCayleyInv {Q : Matrix n n 𝕜} (hQ : IsUnit (1 + Q)) :
    scaledCayley (scaledCayleyInv Q) = Q := by
  have hdQ : IsUnit (1 + Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hhalf : (1 / 2 : ℝ) • scaledCayleyInv Q = (1 + Q)⁻¹ * (Q - 1) := by
    rw [scaledCayleyInv_def, smul_smul]; norm_num
  have hsub : 1 - (1 / 2 : ℝ) • scaledCayleyInv Q = (2 : ℝ) • (1 + Q)⁻¹ := by
    rw [hhalf]
    calc (1 : Matrix n n 𝕜) - (1 + Q)⁻¹ * (Q - 1)
        = (1 + Q)⁻¹ * (1 + Q) - (1 + Q)⁻¹ * (Q - 1) := by rw [nonsing_inv_mul _ hdQ]
      _ = (2 : ℝ) • (1 + Q)⁻¹ := by
          rw [← Matrix.mul_sub, show (1 + Q) - (Q - 1) = (2 : ℝ) • (1 : Matrix n n 𝕜) by
            rw [two_smul]; abel, Matrix.mul_smul, Matrix.mul_one]
  have hadd : 1 + (1 / 2 : ℝ) • scaledCayleyInv Q = (2 : ℝ) • ((1 + Q)⁻¹ * Q) := by
    rw [hhalf]
    calc (1 : Matrix n n 𝕜) + (1 + Q)⁻¹ * (Q - 1)
        = (1 + Q)⁻¹ * (1 + Q) + (1 + Q)⁻¹ * (Q - 1) := by rw [nonsing_inv_mul _ hdQ]
      _ = (2 : ℝ) • ((1 + Q)⁻¹ * Q) := by
          rw [← Matrix.mul_add, show (1 + Q) + (Q - 1) = (2 : ℝ) • Q by rw [two_smul]; abel,
            Matrix.mul_smul]
  have hinv_sub : ((2 : ℝ) • (1 + Q)⁻¹)⁻¹ = (1 / 2 : ℝ) • (1 + Q) := by
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ hdQ, smul_smul]; norm_num
  rw [scaledCayley_def, hsub, hadd, hinv_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  norm_num
  rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdQ, Matrix.one_mul]

/-- Identity `1 + scaledCayley X = 2 • (1 - (1 / 2) • X)⁻¹` when `1 - (1 / 2) • X` is a unit. -/
theorem one_add_scaledCayley_eq {X : Matrix n n 𝕜} (hsub : IsUnit (1 - (1 / 2 : ℝ) • X)) :
    1 + scaledCayley X = (2 : ℝ) • (1 - (1 / 2 : ℝ) • X)⁻¹ := by
  have hdsub : IsUnit (1 - (1 / 2 : ℝ) • X).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  rw [scaledCayley_def]
  calc (1 : Matrix n n 𝕜) + (1 - (1 / 2 : ℝ) • X)⁻¹ * (1 + (1 / 2 : ℝ) • X)
      = (1 - (1 / 2 : ℝ) • X)⁻¹ * (1 - (1 / 2 : ℝ) • X) +
          (1 - (1 / 2 : ℝ) • X)⁻¹ * (1 + (1 / 2 : ℝ) • X) := by rw [nonsing_inv_mul _ hdsub]
    _ = (2 : ℝ) • (1 - (1 / 2 : ℝ) • X)⁻¹ := by
        rw [← Matrix.mul_add, show (1 - (1 / 2 : ℝ) • X) + (1 + (1 / 2 : ℝ) • X) =
          (2 : ℝ) • (1 : Matrix n n 𝕜) by rw [two_smul]; abel, Matrix.mul_smul, Matrix.mul_one]

/-- Invertibility of `1 + scaledCayley X` whenever `1 - (1 / 2) • X` is a unit. -/
theorem isUnit_one_add_scaledCayley {X : Matrix n n 𝕜} (hsub : IsUnit (1 - (1 / 2 : ℝ) • X)) :
    IsUnit (1 + scaledCayley X) := by
  have hdsub : IsUnit (1 - (1 / 2 : ℝ) • X).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  rw [one_add_scaledCayley_eq hsub]
  refine isUnit_of_mul_eq_one (B := (1 / 2 : ℝ) • (1 - (1 / 2 : ℝ) • X)) ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ hdsub, smul_smul]; norm_num

/-- Left inverse identity `scaledCayleyInv (scaledCayley X) = X` when `1 - (1 / 2) • X` is a unit.
-/
theorem scaledCayleyInv_scaledCayley {X : Matrix n n 𝕜} (hsub : IsUnit (1 - (1 / 2 : ℝ) • X)) :
    scaledCayleyInv (scaledCayley X) = X := by
  have hdsub : IsUnit (1 - (1 / 2 : ℝ) • X).det := (Matrix.isUnit_iff_isUnit_det _).mp hsub
  have h1m : scaledCayley X - 1 = (1 - (1 / 2 : ℝ) • X)⁻¹ * X := by
    rw [scaledCayley_def]
    calc (1 - (1 / 2 : ℝ) • X)⁻¹ * (1 + (1 / 2 : ℝ) • X) - 1
        = (1 - (1 / 2 : ℝ) • X)⁻¹ * (1 + (1 / 2 : ℝ) • X) -
            (1 - (1 / 2 : ℝ) • X)⁻¹ * (1 - (1 / 2 : ℝ) • X) := by
          rw [nonsing_inv_mul _ hdsub]
      _ = (1 - (1 / 2 : ℝ) • X)⁻¹ * X := by
          rw [← Matrix.mul_sub, show (1 + (1 / 2 : ℝ) • X) - (1 - (1 / 2 : ℝ) • X) = X by module]
  have hinv : (1 + scaledCayley X)⁻¹ = (1 / 2 : ℝ) • (1 - (1 / 2 : ℝ) • X) := by
    rw [one_add_scaledCayley_eq hsub]
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ hdsub, smul_smul]; norm_num
  rw [scaledCayleyInv_def, hinv, h1m, Matrix.smul_mul, smul_smul]; norm_num
  rw [← Matrix.mul_assoc, mul_nonsing_inv _ hdsub, Matrix.one_mul]

/-- Differentiability of `scaledCayleyInv` at any matrix `Q` where `1 + Q` is a unit. -/
theorem differentiableAt_scaledCayleyInv {Q : Matrix n n 𝕜} (hQ : IsUnit (1 + Q)) :
    DifferentiableAt ℝ (scaledCayleyInv : Matrix n n 𝕜 → Matrix n n 𝕜) Q :=
  ((((hasFDerivAt_inv hQ).comp Q ((hasFDerivAt_id Q).const_add 1)).mul'
    ((hasFDerivAt_id Q).sub_const 1)).const_smul (2 : ℝ)).differentiableAt

/-- Derivative of induced algebra steps `ξ₀_var, ξ₁_var` across a single-node group variation
`g₁_var ε` between `g₀` and `g₂` under left-invariant Cayley updates. -/
theorem twoStep_scaledCayley_variation
    {g₀ g₁ g₂ ξ₀ ξ₁ : Matrix n n 𝕜} {h₀ h₁ : ℝ} (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0) (hu₀ : IsUnit g₀)
    (hsub₀ : IsUnit (1 - (1 / 2 : ℝ) • (h₀ • ξ₀)))
    (hadd₀ : IsUnit (1 + (1 / 2 : ℝ) • (h₀ • ξ₀)))
    (hsub₁ : IsUnit (1 - (1 / 2 : ℝ) • (h₁ • ξ₁)))
    (hadd₁ : IsUnit (1 + (1 / 2 : ℝ) • (h₁ • ξ₁)))
    (hg₁ : g₁ = g₀ * scaledCayley (h₀ • ξ₀))
    (hg₂ : g₂ = g₁ * scaledCayley (h₁ • ξ₁))
    {g₁_var : ℝ → Matrix n n 𝕜} {δg₁ : Matrix n n 𝕜}
    (hg₁_0 : g₁_var 0 = g₁) (hg₁_deriv : HasDerivAt g₁_var δg₁ 0) :
    let ξ₀_var : ℝ → Matrix n n 𝕜 := fun ε ↦ h₀⁻¹ • scaledCayleyInv (g₀⁻¹ * g₁_var ε)
    let ξ₁_var : ℝ → Matrix n n 𝕜 := fun ε ↦ h₁⁻¹ • scaledCayleyInv ((g₁_var ε)⁻¹ * g₂)
    (∀ᶠ ε in 𝓝 (0 : ℝ),
      g₁_var ε = g₀ * scaledCayley (h₀ • ξ₀_var ε) ∧
      g₂ = g₁_var ε * scaledCayley (h₁ • ξ₁_var ε)) ∧
    ξ₀_var 0 = ξ₀ ∧ ξ₁_var 0 = ξ₁ ∧
    HasDerivAt ξ₀_var (h₀⁻¹ • dScaledCayleyInv (-h₀ • ξ₀) (g₁⁻¹ * δg₁)) 0 ∧
    HasDerivAt ξ₁_var (h₁⁻¹ • (-dScaledCayleyInv (h₁ • ξ₁) (g₁⁻¹ * δg₁))) 0 := by
  intro ξ₀_var ξ₁_var
  have hd₀ : IsUnit g₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hu₀
  have hu_cay₀ : IsUnit (scaledCayley (h₀ • ξ₀)) := isUnit_scaledCayley hsub₀ hadd₀
  have hu_cay₁ : IsUnit (scaledCayley (h₁ • ξ₁)) := isUnit_scaledCayley hsub₁ hadd₁
  have hu₁ : IsUnit g₁ := hg₁ ▸ hu₀.mul hu_cay₀
  have hd₁ : IsUnit g₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hu₁
  have hinv_cont : ContinuousAt (fun ε ↦ (g₁_var ε)⁻¹) 0 :=
    (hasDerivAt_inv_apply hg₁_deriv (hg₁_0 ▸ hu₁)).continuousAt
  have hq₀_unit : IsUnit (1 + g₀⁻¹ * g₁_var 0) := by
    have heq : g₀⁻¹ * g₁_var 0 = scaledCayley (h₀ • ξ₀) := by
      rw [hg₁_0, hg₁, ← Matrix.mul_assoc, nonsing_inv_mul _ hd₀, Matrix.one_mul]
    simpa [heq] using isUnit_one_add_scaledCayley hsub₀
  have hq₁_unit : IsUnit (1 + (g₁_var 0)⁻¹ * g₂) := by
    have heq : (g₁_var 0)⁻¹ * g₂ = scaledCayley (h₁ • ξ₁) := by
      rw [hg₁_0, hg₂, ← Matrix.mul_assoc, nonsing_inv_mul _ hd₁, Matrix.one_mul]
    simpa [heq] using isUnit_one_add_scaledCayley hsub₁
  have det_ev : ∀ {f : ℝ → Matrix n n 𝕜}, ContinuousAt f 0 → IsUnit (f 0) →
      ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (f ε) := fun {f} hf hu ↦ by
    have hd : (f 0).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    exact ((continuous_id.matrix_det.continuousAt.comp hf).eventually_ne hd).mono fun ε h ↦
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hev_g1 : ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (g₁_var ε) :=
    det_ev hg₁_deriv.continuousAt (hg₁_0 ▸ hu₁)
  have hev_q0 : ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (1 + g₀⁻¹ * g₁_var ε) :=
    det_ev (continuousAt_const.add (continuousAt_const.mul hg₁_deriv.continuousAt)) hq₀_unit
  have hev_q1 : ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (1 + (g₁_var ε)⁻¹ * g₂) :=
    det_ev (continuousAt_const.add (hinv_cont.mul continuousAt_const)) hq₁_unit
  have hev_rel : ∀ᶠ ε in 𝓝 (0 : ℝ),
      g₁_var ε = g₀ * scaledCayley (h₀ • ξ₀_var ε) ∧
      g₂ = g₁_var ε * scaledCayley (h₁ • ξ₁_var ε) := by
    filter_upwards [hev_g1, hev_q0, hev_q1] with ε hε_u hε_q0 hε_q1
    have hdg : IsUnit (g₁_var ε).det := (Matrix.isUnit_iff_isUnit_det _).mp hε_u
    refine ⟨?_, ?_⟩
    · dsimp only [ξ₀_var]
      rw [smul_smul, mul_inv_cancel₀ hh₀, one_smul, scaledCayley_scaledCayleyInv hε_q0,
        ← Matrix.mul_assoc, mul_nonsing_inv _ hd₀, Matrix.one_mul]
    · dsimp only [ξ₁_var]
      rw [smul_smul, mul_inv_cancel₀ hh₁, one_smul, scaledCayley_scaledCayleyInv hε_q1,
        ← Matrix.mul_assoc, mul_nonsing_inv _ hdg, Matrix.one_mul]
  have hξ₀_0 : ξ₀_var 0 = ξ₀ := by
    dsimp only [ξ₀_var]
    rw [hg₁_0, hg₁, ← Matrix.mul_assoc, nonsing_inv_mul _ hd₀, Matrix.one_mul,
      scaledCayleyInv_scaledCayley hsub₀, smul_smul, inv_mul_cancel₀ hh₀, one_smul]
  have hξ₁_0 : ξ₁_var 0 = ξ₁ := by
    dsimp only [ξ₁_var]
    rw [hg₁_0, hg₂, ← Matrix.mul_assoc, nonsing_inv_mul _ hd₁, Matrix.one_mul,
      scaledCayleyInv_scaledCayley hsub₁, smul_smul, inv_mul_cancel₀ hh₁, one_smul]
  have hξ₀_diff : DifferentiableAt ℝ ξ₀_var 0 :=
    ((differentiableAt_scaledCayleyInv hq₀_unit).comp (g := scaledCayleyInv)
      (f := fun ε ↦ g₀⁻¹ * g₁_var ε) (0 : ℝ)
      (hg₁_deriv.differentiableAt.const_mul g₀⁻¹)).const_smul h₀⁻¹
  have hξ₁_diff : DifferentiableAt ℝ ξ₁_var 0 :=
    ((differentiableAt_scaledCayleyInv hq₁_unit).comp (g := scaledCayleyInv)
      (f := fun ε ↦ (g₁_var ε)⁻¹ * g₂) (0 : ℝ)
      ((hasDerivAt_inv_apply hg₁_deriv (hg₁_0 ▸ hu₁)).differentiableAt.mul_const
        g₂)).const_smul h₁⁻¹
  have hpos₀ : HasFDerivAt scaledCayley
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip
        (scaledCayley (h₀ • ξ₀_var 0)) ∘L dScaledCayleyCLM (h₀ • ξ₀_var 0))
      (h₀ • ξ₀_var 0) := by
    rw [hξ₀_0]; exact hasFDerivAt_scaledCayley_rightTriv hsub₀ hadd₀
  have hpos₁ : HasFDerivAt scaledCayley
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip
        (scaledCayley (h₁ • ξ₁_var 0)) ∘L dScaledCayleyCLM (h₁ • ξ₁_var 0))
      (h₁ • ξ₁_var 0) := by
    rw [hξ₁_0]; exact hasFDerivAt_scaledCayley_rightTriv hsub₁ hadd₁
  have hvar0 := left_retraction_variation_eq (τ := scaledCayley)
    (dτ_pos := dScaledCayleyCLM (h₀ • ξ₀_var 0))
    (dτInv_pos := dScaledCayleyInvCLM (h₀ • ξ₀_var 0))
    (dτInv_neg := dScaledCayleyInvCLM (-(h₀ • ξ₀_var 0))) (g₀ := fun _ ↦ g₀)
    (g₁ := g₁_var) (ξc := ξ₀_var) (h := h₀) hh₀ (hasDerivAt_const 0 g₀) hg₁_deriv
    hξ₀_diff.hasDerivAt hu₀ (by simpa [hξ₀_0] using hu_cay₀)
    (by filter_upwards [hev_rel] with ε hε; exact hε.1) hpos₀
    (fun v ↦ by simpa [hξ₀_0] using dScaledCayleyInv_dScaledCayley hsub₀ hadd₀ v)
    (fun w ↦ by simpa [hξ₀_0] using dScaledCayleyInv_conj_scaledCayley hsub₀ hadd₀ w)
  have hvar1 := left_retraction_variation_eq (τ := scaledCayley)
    (dτ_pos := dScaledCayleyCLM (h₁ • ξ₁_var 0))
    (dτInv_pos := dScaledCayleyInvCLM (h₁ • ξ₁_var 0))
    (dτInv_neg := dScaledCayleyInvCLM (-(h₁ • ξ₁_var 0))) (g₀ := g₁_var)
    (g₁ := fun _ ↦ g₂) (ξc := ξ₁_var) (h := h₁) hh₁ hg₁_deriv (hasDerivAt_const 0 g₂)
    hξ₁_diff.hasDerivAt (hg₁_0 ▸ hu₁) (by simpa [hξ₁_0] using hu_cay₁)
    (by filter_upwards [hev_rel] with ε hε; exact hε.2) hpos₁
    (fun v ↦ by simpa [hξ₁_0] using dScaledCayleyInv_dScaledCayley hsub₁ hadd₁ v)
    (fun w ↦ by simpa [hξ₁_0] using dScaledCayleyInv_conj_scaledCayley hsub₁ hadd₁ w)
  rw [hg₁_0, hξ₀_0, Matrix.mul_zero, map_zero, neg_zero, zero_add,
    dScaledCayleyInvCLM_apply, ← neg_smul] at hvar0
  rw [hg₁_0, hξ₁_0, Matrix.mul_zero, map_zero, add_zero,
    dScaledCayleyInvCLM_apply] at hvar1
  exact ⟨hev_rel, hξ₀_0, hξ₁_0, hvar0 ▸ hξ₀_diff.hasDerivAt, hvar1 ▸ hξ₁_diff.hasDerivAt⟩

end CayleyInverse

end Papers.arxiv_2112_13721

end
