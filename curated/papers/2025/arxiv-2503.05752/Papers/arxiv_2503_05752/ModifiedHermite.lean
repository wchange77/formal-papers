module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Fashamiha, David Salac, "A
   Modified Hermite Radial Basis Function for Accurate Interpolation", arXiv:2503.05752,
   https://arxiv.org/abs/2503.05752. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2503_05752.Hermite
public import Papers.arxiv_2503_05752.Kernels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Modified Hermite Radial Basis Functions and Block Systems

Formalization of the Modified Hermite Radial Basis Function (MHRBF) method, Hadamard-product
block system, derivative-order sufficiency, and linear-system equivalence from Section 2.3 of
Fashamiha and Salac (arXiv:2503.05752):

1. General $d$-D/2D MHRBF interpolants (`mhrbfInterpolant`, `mhrbf2dInterpolant`, linearity).
2. 2D Hadamard block system (`hadamard`, `mhrbfM`/`N`/`Q`/`Mx`/`My`/`Nx`/`Qy`, `gauss2dAxMatrix`/
   `gauss2dAyMatrix`, `polyDxMatrix`/`polyDyMatrix`, `mhrbf2dNoPolyGaussianMatrix`,
   `mhrbf2dGaussianMatrix`, `mhrbfHermitePolyConstraint`).
3. First-derivative sufficiency (`hasDerivAt_mhrbf2dInterpolant_x`/`_y`,
   `mhrbf2dGaussianMatrix_mulVec_iff`, `abs_deriv_gaussianProfile_norm_x_le`,
   `deriv_deriv_gaussianProfile_norm_x`).

Structural singularity theorems and 3-node nonsingularity witnesses are formalized in
`Papers.arxiv_2503_05752.ModifiedHermiteNonsingularity`.

## Source correspondence (`ANM.tex`)
* Section 2.3: interpolants, Hadamard system,
  partial derivatives, and linear-system equivalence.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped Matrix

namespace Papers.arxiv_2503_05752

/-! ### 1. General $d$-Dimensional and 2D MHRBF Interpolants -/

section Interpolants

/-- The general $d$-dimensional MHRBF interpolant with monomial degree $n$, radial profile $\phi$,
nodes $x_i$, scalar weights $w_i$, gradient weights $b_i$, and polynomial multipliers $\lambda$. -/
noncomputable def mhrbfInterpolant {d l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (b : ι → Fin d → ℝ)
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, (w i * ∏ j : Fin d, (z j - x i j) ^ n +
      ∑ j : Fin d, (z j - x i j) ^ (2 * n) * b i j) * φ ‖z - x i‖ +
    ∑ α : MvPolynomial.PrincipalLattice d l, lam α * RadialBasis.euclideanMonomial d α.1 z

/-- Definitional formula for `mhrbfInterpolant`. -/
theorem mhrbfInterpolant_def {d l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (b : ι → Fin d → ℝ)
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    mhrbfInterpolant n φ x w b lam z = ∑ i, (w i * ∏ j : Fin d, (z j - x i j) ^ n +
      ∑ j : Fin d, (z j - x i j) ^ (2 * n) * b i j) * φ ‖z - x i‖ +
      ∑ α : MvPolynomial.PrincipalLattice d l, lam α * RadialBasis.euclideanMonomial d α.1 z := rfl

/-- Zero weights and zero polynomial multipliers give the zero MHRBF interpolant. -/
@[simp, grind =]
theorem mhrbfInterpolant_zero {d l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ)
    (φ : ℝ → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    mhrbfInterpolant n φ x 0 0 (0 : MvPolynomial.PrincipalLattice d l → ℝ) z = 0 := by
  simp [mhrbfInterpolant_def]

/-- Additivity of `mhrbfInterpolant` in its weight vectors and polynomial multipliers. -/
theorem mhrbfInterpolant_add {d l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w₁ w₂ : ι → ℝ) (b₁ b₂ : ι → Fin d → ℝ)
    (lam₁ lam₂ : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    mhrbfInterpolant n φ x (w₁ + w₂) (b₁ + b₂) (lam₁ + lam₂) z =
      mhrbfInterpolant n φ x w₁ b₁ lam₁ z + mhrbfInterpolant n φ x w₂ b₂ lam₂ z := by
  simp only [mhrbfInterpolant_def, Pi.add_apply]
  have h1 : ∀ i : ι, ((w₁ i + w₂ i) * ∏ j : Fin d, (z j - x i j) ^ n +
        ∑ j : Fin d, (z j - x i j) ^ (2 * n) * (b₁ i j + b₂ i j)) * φ ‖z - x i‖ =
      (w₁ i * ∏ j : Fin d, (z j - x i j) ^ n + ∑ j : Fin d, (z j - x i j) ^ (2 * n) * b₁ i j) *
        φ ‖z - x i‖ + (w₂ i * ∏ j : Fin d, (z j - x i j) ^ n +
        ∑ j : Fin d, (z j - x i j) ^ (2 * n) * b₂ i j) * φ ‖z - x i‖ := fun i ↦ by
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  simp_rw [h1, add_mul, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `mhrbfInterpolant` in its weight vectors and polynomial multipliers. -/
theorem mhrbfInterpolant_smul {d l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (c : ℝ) (w : ι → ℝ) (b : ι → Fin d → ℝ)
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    mhrbfInterpolant n φ x (c • w) (c • b) (c • lam) z = c * mhrbfInterpolant n φ x w b lam z := by
  simp only [mhrbfInterpolant_def, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hb : (∑ j : Fin d, c * ((z j - x i j) ^ (2 * n) * b i j)) =
        ∑ j : Fin d, (z j - x i j) ^ (2 * n) * (c * b i j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← Finset.mul_sum] at hb
    rw [← hb]
    ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The 2D MHRBF interpolant with monomial degree $n$, radial profile $\phi$, nodes $x_i$,
weights $(w, \alpha, \beta)$, and augmenting degree-$l$ polynomial multipliers $\lambda$. -/
noncomputable def mhrbf2dInterpolant {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i, ((z 0 - x i 0) ^ n * (z 1 - x i 1) ^ n * w i +
      (z 0 - x i 0) ^ (2 * n) * α i + (z 1 - x i 1) ^ (2 * n) * β i) * φ ‖z - x i‖ +
    ∑ γ : MvPolynomial.PrincipalLattice 2 l, lam γ * RadialBasis.euclideanMonomial 2 γ.1 z

/-- Definitional formula for `mhrbf2dInterpolant`. -/
theorem mhrbf2dInterpolant_def {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    mhrbf2dInterpolant n φ x w α β lam z = ∑ i, ((z 0 - x i 0) ^ n * (z 1 - x i 1) ^ n * w i +
      (z 0 - x i 0) ^ (2 * n) * α i + (z 1 - x i 1) ^ (2 * n) * β i) * φ ‖z - x i‖ +
      ∑ γ : MvPolynomial.PrincipalLattice 2 l, lam γ * RadialBasis.euclideanMonomial 2 γ.1 z := rfl

/-- Exact equality between `mhrbfInterpolant` specialized to $d = 2$ and `mhrbf2dInterpolant`. -/
theorem mhrbfInterpolant_two_eq {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w : ι → ℝ) (b : ι → Fin 2 → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    mhrbfInterpolant n φ x w b lam z =
      mhrbf2dInterpolant n φ x w (fun i ↦ b i 0) (fun i ↦ b i 1) lam z := by
  rw [mhrbfInterpolant_def, mhrbf2dInterpolant_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_two, Fin.sum_univ_two]
  ring

/-- Zero weights and zero polynomial multipliers give the zero 2D MHRBF interpolant. -/
@[simp, grind =]
theorem mhrbf2dInterpolant_zero {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ)
    (φ : ℝ → ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) :
    mhrbf2dInterpolant n φ x 0 0 0 (0 : MvPolynomial.PrincipalLattice 2 l → ℝ) z = 0 := by
  simp [mhrbf2dInterpolant_def]

end Interpolants

/-! ### 2. Hadamard Product, Scaling Matrices, and 2D MHRBF Linear System -/

section Matrices

/-- Entrywise Hadamard product $(A \circ B)_{p, i} = A_{p, i} B_{p, i}$ of two real matrices. -/
def hadamard {ι κ : Type*} (A B : Matrix ι κ ℝ) : Matrix ι κ ℝ := Matrix.of fun p i ↦ A p i * B p i

/-- Definitional formula for `hadamard`. -/
theorem hadamard_def {ι κ : Type*} (A B : Matrix ι κ ℝ) :
    hadamard A B = Matrix.of fun p i ↦ A p i * B p i := rfl

/-- Entry formula for `hadamard`. -/
@[simp, grind =]
theorem hadamard_apply {ι κ : Type*} (A B : Matrix ι κ ℝ) (p : ι) (i : κ) :
    hadamard A B p i = A p i * B p i := rfl

/-- Mixed-monomial scaling matrix $M_{p, i} = (x_{p, 0} - x_{i, 0})^n (x_{p, 1} - x_{i, 1})^n$. -/
def mhrbfM (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) : Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ (x p 0 - x i 0) ^ n * (x p 1 - x i 1) ^ n

/-- Definitional formula for `mhrbfM`. -/
theorem mhrbfM_def (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    mhrbfM n x = Matrix.of fun p i ↦ (x p 0 - x i 0) ^ n * (x p 1 - x i 1) ^ n := rfl

/-- Entry formula for `mhrbfM`. -/
@[simp, grind =]
theorem mhrbfM_apply (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (p i : ι) : mhrbfM n x p i = (x p 0 - x i 0) ^ n * (x p 1 - x i 1) ^ n := rfl

/-- The $x$-monomial scaling matrix $N_{p, i} = (x_{p, 0} - x_{i, 0})^{2n}$. -/
def mhrbfN (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) : Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ (x p 0 - x i 0) ^ (2 * n)

/-- Definitional formula for `mhrbfN`. -/
theorem mhrbfN_def (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    mhrbfN n x = Matrix.of fun p i ↦ (x p 0 - x i 0) ^ (2 * n) := rfl

/-- Entry formula for `mhrbfN`. -/
@[simp, grind =]
theorem mhrbfN_apply (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (p i : ι) : mhrbfN n x p i = (x p 0 - x i 0) ^ (2 * n) := rfl

/-- The $y$-monomial scaling matrix $Q_{p, i} = (x_{p, 1} - x_{i, 1})^{2n}$. -/
def mhrbfQ (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) : Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ (x p 1 - x i 1) ^ (2 * n)

/-- Definitional formula for `mhrbfQ`. -/
theorem mhrbfQ_def (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    mhrbfQ n x = Matrix.of fun p i ↦ (x p 1 - x i 1) ^ (2 * n) := rfl

/-- Entry formula for `mhrbfQ`. -/
@[simp, grind =]
theorem mhrbfQ_apply (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (p i : ι) : mhrbfQ n x p i = (x p 1 - x i 1) ^ (2 * n) := rfl

/-- The $x$-partial derivative matrix $(M_x)_{p, i}$. -/
def mhrbfMx (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) : Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ (n : ℝ) * (x p 0 - x i 0) ^ (n - 1) * (x p 1 - x i 1) ^ n

/-- Definitional formula for `mhrbfMx`. -/
theorem mhrbfMx_def (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) : mhrbfMx n x =
    Matrix.of fun p i ↦ (n : ℝ) * (x p 0 - x i 0) ^ (n - 1) * (x p 1 - x i 1) ^ n := rfl

/-- Entry formula for `mhrbfMx`. -/
@[simp, grind =]
theorem mhrbfMx_apply (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (p i : ι) : mhrbfMx n x p i = (n : ℝ) * (x p 0 - x i 0) ^ (n - 1) * (x p 1 - x i 1) ^ n := rfl

/-- The $y$-partial derivative matrix $(M_y)_{p, i}$. -/
def mhrbfMy (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) : Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ (n : ℝ) * (x p 0 - x i 0) ^ n * (x p 1 - x i 1) ^ (n - 1)

/-- Definitional formula for `mhrbfMy`. -/
theorem mhrbfMy_def (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) : mhrbfMy n x =
    Matrix.of fun p i ↦ (n : ℝ) * (x p 0 - x i 0) ^ n * (x p 1 - x i 1) ^ (n - 1) := rfl

/-- Entry formula for `mhrbfMy`. -/
@[simp, grind =]
theorem mhrbfMy_apply (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (p i : ι) : mhrbfMy n x p i = (n : ℝ) * (x p 0 - x i 0) ^ n * (x p 1 - x i 1) ^ (n - 1) := rfl

/-- The $x$-partial derivative matrix $(N_x)_{p, i} = 2n (x_{p, 0} - x_{i, 0})^{2n - 1}$. -/
def mhrbfNx (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) : Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ (2 * (n : ℝ)) * (x p 0 - x i 0) ^ (2 * n - 1)

/-- Definitional formula for `mhrbfNx`. -/
theorem mhrbfNx_def (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    mhrbfNx n x = Matrix.of fun p i ↦ (2 * (n : ℝ)) * (x p 0 - x i 0) ^ (2 * n - 1) := rfl

/-- Entry formula for `mhrbfNx`. -/
@[simp, grind =]
theorem mhrbfNx_apply (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (p i : ι) : mhrbfNx n x p i = (2 * (n : ℝ)) * (x p 0 - x i 0) ^ (2 * n - 1) := rfl

/-- The $y$-partial derivative matrix $(Q_y)_{p, i} = 2n (x_{p, 1} - x_{i, 1})^{2n - 1}$. -/
def mhrbfQy (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) : Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ (2 * (n : ℝ)) * (x p 1 - x i 1) ^ (2 * n - 1)

/-- Definitional formula for `mhrbfQy`. -/
theorem mhrbfQy_def (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    mhrbfQy n x = Matrix.of fun p i ↦ (2 * (n : ℝ)) * (x p 1 - x i 1) ^ (2 * n - 1) := rfl

/-- Entry formula for `mhrbfQy`. -/
@[simp, grind =]
theorem mhrbfQy_apply (n : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (p i : ι) : mhrbfQy n x p i = (2 * (n : ℝ)) * (x p 1 - x i 1) ^ (2 * n - 1) := rfl

/-- The $3N \times 3N$ unaugmented 2D Gaussian MHRBF collocation matrix over `ι ⊕ ι ⊕ ι`. -/
noncomputable def mhrbf2dNoPolyGaussianMatrix (n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) : Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) ℝ :=
  let A := rbfMatrix (gaussianProfile ε) x
  let Ax := gauss2dAxMatrix ε x
  let Ay := gauss2dAyMatrix ε x
  Matrix.fromBlocks (hadamard (mhrbfM n x) A)
    (Matrix.fromCols (hadamard (mhrbfN n x) A) (hadamard (mhrbfQ n x) A))
    (Matrix.fromRows (hadamard (mhrbfMx n x) A + hadamard (mhrbfM n x) Ax)
      (hadamard (mhrbfMy n x) A + hadamard (mhrbfM n x) Ay))
    (Matrix.fromBlocks (hadamard (mhrbfNx n x) A + hadamard (mhrbfN n x) Ax)
      (hadamard (mhrbfQ n x) Ax) (hadamard (mhrbfN n x) Ay)
      (hadamard (mhrbfQy n x) A + hadamard (mhrbfQ n x) Ay))

/-- Definitional formula for `mhrbf2dNoPolyGaussianMatrix`. -/
theorem mhrbf2dNoPolyGaussianMatrix_def (n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) : mhrbf2dNoPolyGaussianMatrix n ε x =
      let A := rbfMatrix (gaussianProfile ε) x
      let Ax := gauss2dAxMatrix ε x
      let Ay := gauss2dAyMatrix ε x
      Matrix.fromBlocks (hadamard (mhrbfM n x) A)
        (Matrix.fromCols (hadamard (mhrbfN n x) A) (hadamard (mhrbfQ n x) A))
        (Matrix.fromRows (hadamard (mhrbfMx n x) A + hadamard (mhrbfM n x) Ax)
          (hadamard (mhrbfMy n x) A + hadamard (mhrbfM n x) Ay))
        (Matrix.fromBlocks (hadamard (mhrbfNx n x) A + hadamard (mhrbfN n x) Ax)
          (hadamard (mhrbfQ n x) Ax) (hadamard (mhrbfN n x) Ay)
          (hadamard (mhrbfQy n x) A + hadamard (mhrbfQ n x) Ay)) := rfl

/-- Entry `(Sum.inl p, Sum.inl i)` of `mhrbf2dNoPolyGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dNoPolyGaussianMatrix_inl_inl (n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    mhrbf2dNoPolyGaussianMatrix n ε x (Sum.inl p) (Sum.inl i) =
      mhrbfM n x p i * gaussianProfile ε ‖x p - x i‖ := by
  simp [mhrbf2dNoPolyGaussianMatrix_def]

/-- Entry `(Sum.inl p, Sum.inr (Sum.inl i))` of `mhrbf2dNoPolyGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dNoPolyGaussianMatrix_inl_inr_inl (n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    mhrbf2dNoPolyGaussianMatrix n ε x (Sum.inl p) (Sum.inr (Sum.inl i)) =
      mhrbfN n x p i * gaussianProfile ε ‖x p - x i‖ := by
  simp [mhrbf2dNoPolyGaussianMatrix_def]

/-- Entry `(Sum.inl p, Sum.inr (Sum.inr i))` of `mhrbf2dNoPolyGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dNoPolyGaussianMatrix_inl_inr_inr (n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    mhrbf2dNoPolyGaussianMatrix n ε x (Sum.inl p) (Sum.inr (Sum.inr i)) =
      mhrbfQ n x p i * gaussianProfile ε ‖x p - x i‖ := by
  simp [mhrbf2dNoPolyGaussianMatrix_def]

/-- Entry `(Sum.inr (Sum.inl p), Sum.inl i)` of `mhrbf2dNoPolyGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dNoPolyGaussianMatrix_inr_inl_inl (n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    mhrbf2dNoPolyGaussianMatrix n ε x (Sum.inr (Sum.inl p)) (Sum.inl i) =
      mhrbfMx n x p i * gaussianProfile ε ‖x p - x i‖ +
        mhrbfM n x p i * gauss2dDx ε (x p) (x i) := by
  simp [mhrbf2dNoPolyGaussianMatrix_def]

/-- Entry `(Sum.inr (Sum.inl p), Sum.inr (Sum.inl i))` of `mhrbf2dNoPolyGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dNoPolyGaussianMatrix_inr_inl_inr_inl (n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    mhrbf2dNoPolyGaussianMatrix n ε x (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl i)) =
      mhrbfNx n x p i * gaussianProfile ε ‖x p - x i‖ +
        mhrbfN n x p i * gauss2dDx ε (x p) (x i) := by
  simp [mhrbf2dNoPolyGaussianMatrix_def]

/-- Entry `(Sum.inr (Sum.inl p), Sum.inr (Sum.inr i))` of `mhrbf2dNoPolyGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dNoPolyGaussianMatrix_inr_inl_inr_inr (n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    mhrbf2dNoPolyGaussianMatrix n ε x (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr i)) =
      mhrbfQ n x p i * gauss2dDx ε (x p) (x i) := by
  simp [mhrbf2dNoPolyGaussianMatrix_def]

/-- Entry `(Sum.inr (Sum.inr p), Sum.inl i)` of `mhrbf2dNoPolyGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dNoPolyGaussianMatrix_inr_inr_inl (n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    mhrbf2dNoPolyGaussianMatrix n ε x (Sum.inr (Sum.inr p)) (Sum.inl i) =
      mhrbfMy n x p i * gaussianProfile ε ‖x p - x i‖ +
        mhrbfM n x p i * gauss2dDy ε (x p) (x i) := by
  simp [mhrbf2dNoPolyGaussianMatrix_def]

/-- Entry `(Sum.inr (Sum.inr p), Sum.inr (Sum.inl i))` of `mhrbf2dNoPolyGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dNoPolyGaussianMatrix_inr_inr_inr_inl (n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    mhrbf2dNoPolyGaussianMatrix n ε x (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inl i)) =
      mhrbfN n x p i * gauss2dDy ε (x p) (x i) := by
  simp [mhrbf2dNoPolyGaussianMatrix_def]

/-- Entry `(Sum.inr (Sum.inr p), Sum.inr (Sum.inr i))` of `mhrbf2dNoPolyGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dNoPolyGaussianMatrix_inr_inr_inr_inr (n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    mhrbf2dNoPolyGaussianMatrix n ε x (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inr i)) =
      mhrbfQy n x p i * gaussianProfile ε ‖x p - x i‖ +
        mhrbfQ n x p i * gauss2dDy ε (x p) (x i) := by
  simp [mhrbf2dNoPolyGaussianMatrix_def]

/-- The full $4 \times 4$ block matrix over `(ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l`. -/
noncomputable def mhrbf2dGaussianMatrix (l n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l)
      ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l) ℝ :=
  let Pblock := Matrix.fromRows (RadialBasis.polyEvalMatrix 2 l x)
    (Matrix.fromRows (polyDxMatrix l x) (polyDyMatrix l x))
  Matrix.fromBlocks (mhrbf2dNoPolyGaussianMatrix n ε x) Pblock Pblockᵀ 0

/-- Definitional formula for `mhrbf2dGaussianMatrix`. -/
theorem mhrbf2dGaussianMatrix_def (l n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) : mhrbf2dGaussianMatrix l n ε x =
      let Pblock := Matrix.fromRows (RadialBasis.polyEvalMatrix 2 l x)
        (Matrix.fromRows (polyDxMatrix l x) (polyDyMatrix l x))
      Matrix.fromBlocks (mhrbf2dNoPolyGaussianMatrix n ε x) Pblock Pblockᵀ 0 := rfl

/-- Top-left block entry of `mhrbf2dGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dGaussianMatrix_inl_inl (l n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (a b : ι ⊕ ι ⊕ ι) :
    mhrbf2dGaussianMatrix l n ε x (Sum.inl a) (Sum.inl b) =
      mhrbf2dNoPolyGaussianMatrix n ε x a b := by
  simp [mhrbf2dGaussianMatrix_def]

/-- Top-right block entry of `mhrbf2dGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dGaussianMatrix_inl_inr (l n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (a : ι ⊕ ι ⊕ ι) (γ : MvPolynomial.PrincipalLattice 2 l) :
    mhrbf2dGaussianMatrix l n ε x (Sum.inl a) (Sum.inr γ) =
      Matrix.fromRows (RadialBasis.polyEvalMatrix 2 l x)
        (Matrix.fromRows (polyDxMatrix l x) (polyDyMatrix l x)) a γ := by
  simp [mhrbf2dGaussianMatrix_def]

/-- Bottom-left block entry of `mhrbf2dGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dGaussianMatrix_inr_inl (l n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (γ : MvPolynomial.PrincipalLattice 2 l) (b : ι ⊕ ι ⊕ ι) :
    mhrbf2dGaussianMatrix l n ε x (Sum.inr γ) (Sum.inl b) =
      Matrix.fromRows (RadialBasis.polyEvalMatrix 2 l x)
        (Matrix.fromRows (polyDxMatrix l x) (polyDyMatrix l x)) b γ := by
  simp [mhrbf2dGaussianMatrix_def]

/-- Bottom-right zero block entry of `mhrbf2dGaussianMatrix`. -/
@[simp, grind =]
theorem mhrbf2dGaussianMatrix_inr_inr (l n : ℕ) (ε : ℝ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin 2)) (γ₁ γ₂ : MvPolynomial.PrincipalLattice 2 l) :
    mhrbf2dGaussianMatrix l n ε x (Sum.inr γ₁) (Sum.inr γ₂) = 0 := by
  simp [mhrbf2dGaussianMatrix_def]

/-- The 2D Hermite polynomial orthogonality constraint
$P^\top w + P_x^\top \alpha + P_y^\top \beta = 0$ on degree-$l$ monomials. -/
def mhrbfHermitePolyConstraint (l : ℕ) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ) : Prop :=
  ∀ γ : MvPolynomial.PrincipalLattice 2 l,
    ∑ i, (w i * RadialBasis.euclideanMonomial 2 γ.1 (x i) +
      α i * polyDxMatrix l x i γ + β i * polyDyMatrix l x i γ) = 0

/-- Definitional formula for `mhrbfHermitePolyConstraint`. -/
theorem mhrbfHermitePolyConstraint_def (l : ℕ) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ) :
    mhrbfHermitePolyConstraint l x w α β = (∀ γ : MvPolynomial.PrincipalLattice 2 l,
      ∑ i, (w i * RadialBasis.euclideanMonomial 2 γ.1 (x i) +
        α i * polyDxMatrix l x i γ + β i * polyDyMatrix l x i γ) = 0) := rfl

/-- Characterization of `mhrbfHermitePolyConstraint`. -/
@[simp, grind =]
theorem mhrbfHermitePolyConstraint_iff (l : ℕ) {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin 2)} {w α β : ι → ℝ} :
    mhrbfHermitePolyConstraint l x w α β ↔ ∀ γ : MvPolynomial.PrincipalLattice 2 l,
      ∑ i, (w i * RadialBasis.euclideanMonomial 2 γ.1 (x i) +
        α i * polyDxMatrix l x i γ + β i * polyDyMatrix l x i γ) = 0 := Iff.rfl

/-- Equivalence between `mhrbfHermitePolyConstraint` and `hrbfHermitePolyConstraint`. -/
theorem mhrbfHermitePolyConstraint_iff_hrbf (l : ℕ) {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin 2)} {w α β : ι → ℝ} :
    mhrbfHermitePolyConstraint l x w α β ↔ hrbfHermitePolyConstraint l x w α β := by
  rw [mhrbfHermitePolyConstraint_iff, hrbfHermitePolyConstraint_iff]
  simp only [polyDxMatrix_apply, polyDyMatrix_apply]

/-- Matrix-transpose characterization $P^\top w + P_x^\top \alpha + P_y^\top \beta = 0$. -/
theorem mhrbfHermitePolyConstraint_iff_transpose (l : ℕ) {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin 2)} {w α β : ι → ℝ} :
    mhrbfHermitePolyConstraint l x w α β ↔ (RadialBasis.polyEvalMatrix 2 l x)ᵀ *ᵥ w +
      (polyDxMatrix l x)ᵀ *ᵥ α + (polyDyMatrix l x)ᵀ *ᵥ β = 0 := by
  rw [funext_iff, mhrbfHermitePolyConstraint_iff]
  refine forall_congr' fun γ ↦ ?_
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    RadialBasis.polyEvalMatrix_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Eq.congr_left (Finset.sum_congr rfl fun _ _ ↦ by ring)

end Matrices

/-! ### 3. Analytic Partial Derivatives and Linear-System Equivalence -/

section Calculus

private lemma coord_add_single_zero (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = z 0 + t ∧
      (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = z 1 := by
  simp [PiLp.add_apply, PiLp.smul_apply]

private lemma coord_add_single_one (z : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = z 0 ∧
      (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = z 1 + t := by
  simp [PiLp.add_apply, PiLp.smul_apply]

private lemma euclidean_fin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma gaussianProfile_norm_sub_add_single_zero (ε : ℝ)
    (z c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    gaussianProfile ε ‖(z + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - c‖ =
      Real.exp (-(ε ^ 2 * ((z 0 + s - c 0) ^ 2 + (z 1 - c 1) ^ 2))) := by
  rw [gaussianProfile_def, mul_pow, euclidean_fin2_norm_sq]
  have h := coord_add_single_zero z s
  simp [PiLp.sub_apply, h.1, h.2]

private lemma gaussianProfile_norm_sub_add_single_one (ε : ℝ)
    (z c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    gaussianProfile ε ‖(z + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) - c‖ =
      Real.exp (-(ε ^ 2 * ((z 0 - c 0) ^ 2 + (z 1 + s - c 1) ^ 2))) := by
  rw [gaussianProfile_def, mul_pow, euclidean_fin2_norm_sq]
  have h := coord_add_single_one z s
  simp [PiLp.sub_apply, h.1, h.2]

/-- Exact $x$-partial derivative of the 2D Gaussian radial kernel at offset $t$. -/
theorem hasDerivAt_gaussianProfile_norm_x_at (ε : ℝ) (z c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ gaussianProfile ε ‖(z + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - c‖)
      (-2 * ε ^ 2 * ((z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 - c 0) *
        gaussianProfile ε ‖(z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - c‖) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ z 0 + s - c 0) 1 t := by
    simpa using ((hasDerivAt_id' t).const_add (z 0)).sub_const (c 0)
  have harg := (((h0.fun_pow 2).add_const ((z 1 - c 1) ^ 2)).const_mul (ε ^ 2)).fun_neg.congr_deriv
    (by ring : -(ε ^ 2 * (2 * (z 0 + t - c 0) ^ (2 - 1) * 1)) = -2 * ε ^ 2 * (z 0 + t - c 0))
  refine (harg.exp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (gaussianProfile_norm_sub_add_single_zero ε z c))).congr_deriv ?_
  rw [gaussianProfile_norm_sub_add_single_zero, (coord_add_single_zero z t).1]
  ring

/-- Exact $x$-partial derivative of $z \mapsto e^{-(\varepsilon \|z - c\|)^2}$ at $z$. -/
theorem hasDerivAt_gaussianProfile_norm_x (ε : ℝ) (z c : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt
      (fun t : ℝ ↦ gaussianProfile ε ‖(z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - c‖)
      (-2 * ε ^ 2 * (z 0 - c 0) * gaussianProfile ε ‖z - c‖) 0 := by
  simpa using hasDerivAt_gaussianProfile_norm_x_at ε z c 0

/-- Exact $y$-partial derivative of the 2D Gaussian radial kernel at offset $t$. -/
theorem hasDerivAt_gaussianProfile_norm_y_at (ε : ℝ) (z c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ gaussianProfile ε ‖(z + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) - c‖)
      (-2 * ε ^ 2 * ((z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 - c 1) *
        gaussianProfile ε ‖(z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) - c‖) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ z 1 + s - c 1) 1 t := by
    simpa using ((hasDerivAt_id' t).const_add (z 1)).sub_const (c 1)
  have harg := (((h1.fun_pow 2).const_add ((z 0 - c 0) ^ 2)).const_mul (ε ^ 2)).fun_neg.congr_deriv
    (by ring : -(ε ^ 2 * (2 * (z 1 + t - c 1) ^ (2 - 1) * 1)) = -2 * ε ^ 2 * (z 1 + t - c 1))
  refine (harg.exp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (gaussianProfile_norm_sub_add_single_one ε z c))).congr_deriv ?_
  rw [gaussianProfile_norm_sub_add_single_one, (coord_add_single_one z t).2]
  ring

/-- Exact $y$-partial derivative of $z \mapsto e^{-(\varepsilon \|z - c\|)^2}$ at $z$. -/
theorem hasDerivAt_gaussianProfile_norm_y (ε : ℝ) (z c : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt
      (fun t : ℝ ↦ gaussianProfile ε ‖(z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) - c‖)
      (-2 * ε ^ 2 * (z 1 - c 1) * gaussianProfile ε ‖z - c‖) 0 := by
  simpa using hasDerivAt_gaussianProfile_norm_y_at ε z c 0

private lemma abs_two_eps_sq_coord_mul_le (ε : ℝ) (z c : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |-2 * ε ^ 2 * (z j - c j) * gaussianProfile ε ‖z - c‖| ≤
      2 * ε ^ 2 * ‖z - c‖ * gaussianProfile ε ‖z - c‖ := by
  have hpos := gaussianProfile_pos ε ‖z - c‖
  have habs : |z j - c j| ≤ ‖z - c‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z - c) j
  rw [abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg,
    abs_of_nonneg (sq_nonneg ε), abs_of_pos hpos]
  gcongr

/-- First-derivative scaling bound in the $x$-direction for the 2D Gaussian radial kernel. -/
theorem abs_deriv_gaussianProfile_norm_x_le (ε : ℝ) (z c : EuclideanSpace ℝ (Fin 2)) :
    |deriv (fun t : ℝ ↦ gaussianProfile ε
        ‖(z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - c‖) 0| ≤
      2 * ε ^ 2 * ‖z - c‖ * gaussianProfile ε ‖z - c‖ := by
  rw [(hasDerivAt_gaussianProfile_norm_x ε z c).deriv]
  exact abs_two_eps_sq_coord_mul_le ε z c 0

/-- First-derivative scaling bound in the $y$-direction for the 2D Gaussian radial kernel. -/
theorem abs_deriv_gaussianProfile_norm_y_le (ε : ℝ) (z c : EuclideanSpace ℝ (Fin 2)) :
    |deriv (fun t : ℝ ↦ gaussianProfile ε
        ‖(z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) - c‖) 0| ≤
      2 * ε ^ 2 * ‖z - c‖ * gaussianProfile ε ‖z - c‖ := by
  rw [(hasDerivAt_gaussianProfile_norm_y ε z c).deriv]
  exact abs_two_eps_sq_coord_mul_le ε z c 1

/-- Exact second $x$-partial derivative (`HasDerivAt`) for the 2D Gaussian radial kernel. -/
theorem hasDerivAt_deriv_gaussianProfile_norm_x (ε : ℝ) (z c : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (deriv (fun t : ℝ ↦
        gaussianProfile ε ‖(z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - c‖))
      ((-2 * ε ^ 2 + 4 * ε ^ 4 * (z 0 - c 0) ^ 2) * gaussianProfile ε ‖z - c‖) 0 := by
  have hfun : deriv (fun t : ℝ ↦
        gaussianProfile ε ‖(z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - c‖) =
      fun t : ℝ ↦ (-2 * ε ^ 2) * (z 0 + t - c 0) *
        gaussianProfile ε ‖(z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - c‖ := by
    ext t
    rw [(hasDerivAt_gaussianProfile_norm_x_at ε z c t).deriv, (coord_add_single_zero z t).1]
  rw [hfun]
  have hsub : HasDerivAt (fun t : ℝ ↦ z 0 + t - c 0) 1 0 := by
    simpa using ((hasDerivAt_id' 0).const_add (z 0)).sub_const (c 0)
  refine ((hsub.const_mul (-2 * ε ^ 2)).fun_mul
    (hasDerivAt_gaussianProfile_norm_x ε z c)).congr_deriv ?_
  simp only [zero_smul, add_zero]
  ring

/-- Closed-form second $x$-partial derivative of the 2D Gaussian radial kernel. -/
theorem deriv_deriv_gaussianProfile_norm_x (ε : ℝ) (z c : EuclideanSpace ℝ (Fin 2)) :
    deriv (deriv (fun t : ℝ ↦
        gaussianProfile ε ‖(z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - c‖)) 0 =
      (-2 * ε ^ 2 + 4 * ε ^ 4 * (z 0 - c 0) ^ 2) * gaussianProfile ε ‖z - c‖ :=
  (hasDerivAt_deriv_gaussianProfile_norm_x ε z c).deriv

/-- Exact $x$-partial derivative of a 2D Euclidean monomial at $z$. -/
theorem hasDerivAt_euclideanMonomial_2d_x (γ : Fin 2 → ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ RadialBasis.euclideanMonomial 2 γ
        (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      ((γ 0 : ℝ) * (z 0) ^ (γ 0 - 1) * (z 1) ^ (γ 1)) 0 := by
  have hc : (fun t : ℝ ↦ RadialBasis.euclideanMonomial 2 γ
        (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      fun t : ℝ ↦ (z 0 + t) ^ (γ 0) * (z 1) ^ (γ 1) := funext fun t ↦ by
    have h := coord_add_single_zero z t
    rw [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, h.1, h.2]
  rw [hc]
  have h0 : HasDerivAt (fun t : ℝ ↦ z 0 + t) 1 0 := by
    simpa using (hasDerivAt_id' 0).const_add (z 0)
  exact ((h0.fun_pow (γ 0)).mul_const ((z 1) ^ (γ 1))).congr_deriv (by simp [add_zero])

/-- Exact $y$-partial derivative of a 2D Euclidean monomial at $z$. -/
theorem hasDerivAt_euclideanMonomial_2d_y (γ : Fin 2 → ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ RadialBasis.euclideanMonomial 2 γ
        (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      ((z 0) ^ (γ 0) * ((γ 1 : ℝ) * (z 1) ^ (γ 1 - 1))) 0 := by
  have hc : (fun t : ℝ ↦ RadialBasis.euclideanMonomial 2 γ
        (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
      fun t : ℝ ↦ (z 0) ^ (γ 0) * (z 1 + t) ^ (γ 1) := funext fun t ↦ by
    have h := coord_add_single_one z t
    rw [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, h.1, h.2]
  rw [hc]
  have h1 : HasDerivAt (fun t : ℝ ↦ z 1 + t) 1 0 := by
    simpa using (hasDerivAt_id' 0).const_add (z 1)
  exact ((h1.fun_pow (γ 1)).const_mul ((z 0) ^ (γ 0))).congr_deriv (by simp [add_zero])

/-- Exact $x$-partial derivative formula for the 2D Gaussian MHRBF interpolant (first-order). -/
noncomputable def mhrbf2dInterpolantDx {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i, ((((n : ℝ) * (z 0 - x i 0) ^ (n - 1) * (z 1 - x i 1) ^ n * w i +
        (2 * (n : ℝ)) * (z 0 - x i 0) ^ (2 * n - 1) * α i) * gaussianProfile ε ‖z - x i‖) +
      ((z 0 - x i 0) ^ n * (z 1 - x i 1) ^ n * w i + (z 0 - x i 0) ^ (2 * n) * α i +
        (z 1 - x i 1) ^ (2 * n) * β i) *
        (-2 * ε ^ 2 * (z 0 - x i 0) * gaussianProfile ε ‖z - x i‖)) +
    ∑ γ : MvPolynomial.PrincipalLattice 2 l,
      lam γ * ((γ.1 0 : ℝ) * (z 0) ^ (γ.1 0 - 1) * (z 1) ^ (γ.1 1))

/-- Definitional formula for `mhrbf2dInterpolantDx`. -/
theorem mhrbf2dInterpolantDx_def {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    mhrbf2dInterpolantDx n ε x w α β lam z =
      ∑ i, ((((n : ℝ) * (z 0 - x i 0) ^ (n - 1) * (z 1 - x i 1) ^ n * w i +
            (2 * (n : ℝ)) * (z 0 - x i 0) ^ (2 * n - 1) * α i) * gaussianProfile ε ‖z - x i‖) +
          ((z 0 - x i 0) ^ n * (z 1 - x i 1) ^ n * w i + (z 0 - x i 0) ^ (2 * n) * α i +
            (z 1 - x i 1) ^ (2 * n) * β i) *
            (-2 * ε ^ 2 * (z 0 - x i 0) * gaussianProfile ε ‖z - x i‖)) +
        ∑ γ : MvPolynomial.PrincipalLattice 2 l,
          lam γ * ((γ.1 0 : ℝ) * (z 0) ^ (γ.1 0 - 1) * (z 1) ^ (γ.1 1)) := rfl

/-- Exact $y$-partial derivative formula for the 2D Gaussian MHRBF interpolant (first-order). -/
noncomputable def mhrbf2dInterpolantDy {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i, ((((n : ℝ) * (z 0 - x i 0) ^ n * (z 1 - x i 1) ^ (n - 1) * w i +
        (2 * (n : ℝ)) * (z 1 - x i 1) ^ (2 * n - 1) * β i) * gaussianProfile ε ‖z - x i‖) +
      ((z 0 - x i 0) ^ n * (z 1 - x i 1) ^ n * w i + (z 0 - x i 0) ^ (2 * n) * α i +
        (z 1 - x i 1) ^ (2 * n) * β i) *
        (-2 * ε ^ 2 * (z 1 - x i 1) * gaussianProfile ε ‖z - x i‖)) +
    ∑ γ : MvPolynomial.PrincipalLattice 2 l,
      lam γ * ((z 0) ^ (γ.1 0) * ((γ.1 1 : ℝ) * (z 1) ^ (γ.1 1 - 1)))

/-- Definitional formula for `mhrbf2dInterpolantDy`. -/
theorem mhrbf2dInterpolantDy_def {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    mhrbf2dInterpolantDy n ε x w α β lam z =
      ∑ i, ((((n : ℝ) * (z 0 - x i 0) ^ n * (z 1 - x i 1) ^ (n - 1) * w i +
            (2 * (n : ℝ)) * (z 1 - x i 1) ^ (2 * n - 1) * β i) * gaussianProfile ε ‖z - x i‖) +
          ((z 0 - x i 0) ^ n * (z 1 - x i 1) ^ n * w i + (z 0 - x i 0) ^ (2 * n) * α i +
            (z 1 - x i 1) ^ (2 * n) * β i) *
            (-2 * ε ^ 2 * (z 1 - x i 1) * gaussianProfile ε ‖z - x i‖)) +
        ∑ γ : MvPolynomial.PrincipalLattice 2 l,
          lam γ * ((z 0) ^ (γ.1 0) * ((γ.1 1 : ℝ) * (z 1) ^ (γ.1 1 - 1))) := rfl

/-- **First-derivative sufficiency ($x$-direction)**: `mhrbf2dInterpolant` with Gaussian profile
has exact $x$-partial derivative `mhrbf2dInterpolantDx` (first-order kernel derivatives only). -/
theorem hasDerivAt_mhrbf2dInterpolant_x {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam
        (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (mhrbf2dInterpolantDx n ε x w α β lam z) 0 := by
  have hterm : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ ((z 0 + t - x i 0) ^ n * (z 1 - x i 1) ^ n * w i +
          (z 0 + t - x i 0) ^ (2 * n) * α i + (z 1 - x i 1) ^ (2 * n) * β i) *
          gaussianProfile ε ‖(z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - x i‖)
      ((((n : ℝ) * (z 0 - x i 0) ^ (n - 1) * (z 1 - x i 1) ^ n * w i +
          (2 * (n : ℝ)) * (z 0 - x i 0) ^ (2 * n - 1) * α i) * gaussianProfile ε ‖z - x i‖) +
        ((z 0 - x i 0) ^ n * (z 1 - x i 1) ^ n * w i +
          (z 0 - x i 0) ^ (2 * n) * α i + (z 1 - x i 1) ^ (2 * n) * β i) *
          (-2 * ε ^ 2 * (z 0 - x i 0) * gaussianProfile ε ‖z - x i‖)) 0 := fun i ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ z 0 + t - x i 0) 1 0 := by
      simpa using ((hasDerivAt_id' 0).const_add (z 0)).sub_const (x i 0)
    have hp : HasDerivAt (fun t : ℝ ↦ (z 0 + t - x i 0) ^ n * (z 1 - x i 1) ^ n * w i +
          (z 0 + t - x i 0) ^ (2 * n) * α i + (z 1 - x i 1) ^ (2 * n) * β i)
        ((n : ℝ) * (z 0 - x i 0) ^ (n - 1) * (z 1 - x i 1) ^ n * w i +
          (2 * (n : ℝ)) * (z 0 - x i 0) ^ (2 * n - 1) * α i) 0 := by
      refine (((((hl.fun_pow n).mul_const ((z 1 - x i 1) ^ n)).mul_const (w i)).add
        ((hl.fun_pow (2 * n)).mul_const (α i))).add_const _).congr_deriv ?_
      simp [add_zero]
    refine (hp.fun_mul (hasDerivAt_gaussianProfile_norm_x ε z (x i))).congr_deriv ?_
    simp only [zero_smul, add_zero]
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun γ _ ↦
      (hasDerivAt_euclideanMonomial_2d_x γ.1 z).const_mul (lam γ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [mhrbf2dInterpolant_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := coord_add_single_zero z t
  rw [hc.1, hc.2]

/-- Exact $x$-partial derivative (`deriv`) of the 2D Gaussian MHRBF interpolant. -/
theorem deriv_mhrbf2dInterpolant_x {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun t : ℝ ↦ mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam
        (z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 =
      mhrbf2dInterpolantDx n ε x w α β lam z :=
  (hasDerivAt_mhrbf2dInterpolant_x n ε x w α β lam z).deriv

/-- **First-derivative sufficiency ($y$-direction)**: `mhrbf2dInterpolant` with Gaussian profile
has exact $y$-partial derivative `mhrbf2dInterpolantDy` (first-order kernel derivatives only). -/
theorem hasDerivAt_mhrbf2dInterpolant_y {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam
        (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (mhrbf2dInterpolantDy n ε x w α β lam z) 0 := by
  have hterm : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ ((z 0 - x i 0) ^ n * (z 1 + t - x i 1) ^ n * w i +
          (z 0 - x i 0) ^ (2 * n) * α i + (z 1 + t - x i 1) ^ (2 * n) * β i) *
          gaussianProfile ε ‖(z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) - x i‖)
      ((((n : ℝ) * (z 0 - x i 0) ^ n * (z 1 - x i 1) ^ (n - 1) * w i +
          (2 * (n : ℝ)) * (z 1 - x i 1) ^ (2 * n - 1) * β i) * gaussianProfile ε ‖z - x i‖) +
        ((z 0 - x i 0) ^ n * (z 1 - x i 1) ^ n * w i +
          (z 0 - x i 0) ^ (2 * n) * α i + (z 1 - x i 1) ^ (2 * n) * β i) *
          (-2 * ε ^ 2 * (z 1 - x i 1) * gaussianProfile ε ‖z - x i‖)) 0 := fun i ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ z 1 + t - x i 1) 1 0 := by
      simpa using ((hasDerivAt_id' 0).const_add (z 1)).sub_const (x i 1)
    have hp : HasDerivAt (fun t : ℝ ↦ (z 0 - x i 0) ^ n * (z 1 + t - x i 1) ^ n * w i +
          (z 0 - x i 0) ^ (2 * n) * α i + (z 1 + t - x i 1) ^ (2 * n) * β i)
        ((n : ℝ) * (z 0 - x i 0) ^ n * (z 1 - x i 1) ^ (n - 1) * w i +
          (2 * (n : ℝ)) * (z 1 - x i 1) ^ (2 * n - 1) * β i) 0 := by
      refine (((((hl.fun_pow n).const_mul ((z 0 - x i 0) ^ n)).mul_const (w i)).add_const _).add
        ((hl.fun_pow (2 * n)).mul_const (β i))).congr_deriv ?_
      simp only [add_zero, mul_one]
      push_cast
      ring
    refine (hp.fun_mul (hasDerivAt_gaussianProfile_norm_y ε z (x i))).congr_deriv ?_
    simp only [zero_smul, add_zero]
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun γ _ ↦
      (hasDerivAt_euclideanMonomial_2d_y γ.1 z).const_mul (lam γ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [mhrbf2dInterpolant_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc := coord_add_single_one z t
  rw [hc.1, hc.2]

/-- Exact $y$-partial derivative (`deriv`) of the 2D Gaussian MHRBF interpolant. -/
theorem deriv_mhrbf2dInterpolant_y {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun t : ℝ ↦ mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam
        (z + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 =
      mhrbf2dInterpolantDy n ε x w α β lam z :=
  (hasDerivAt_mhrbf2dInterpolant_y n ε x w α β lam z).deriv

/-- Characterization of `mhrbfHermitePolyConstraint` over all polynomials
$p \in \Pi_l(\mathbb{R}^2)$ and their coordinate partial derivatives. -/
theorem mhrbfHermitePolyConstraint_iff_forall_mem (l : ℕ) {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin 2)} {w α β : ι → ℝ} :
    mhrbfHermitePolyConstraint l x w α β ↔
      ∀ p ∈ RadialBasis.euclideanPolySubspace 2 l,
        ∑ i, (w i * p (x i) +
          α i * deriv (fun t : ℝ ↦ p (x i + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 +
          β i * deriv (fun t : ℝ ↦ p (x i + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0) =
          0 := by
  let dx : (EuclideanSpace ℝ (Fin 2) → ℝ) → ι → ℝ := fun f i ↦
    deriv (fun t : ℝ ↦ f (x i + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0
  let dy : (EuclideanSpace ℝ (Fin 2) → ℝ) → ι → ℝ := fun f i ↦
    deriv (fun t : ℝ ↦ f (x i + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0
  have hmon : ∀ (γ : MvPolynomial.PrincipalLattice 2 l) (i : ι),
      dx (RadialBasis.euclideanMonomial 2 γ.1) i = polyDxMatrix l x i γ ∧
      dy (RadialBasis.euclideanMonomial 2 γ.1) i = polyDyMatrix l x i γ := fun γ i ↦
    ⟨(hasDerivAt_euclideanMonomial_two_coordX γ.1 (x i)).deriv,
      (hasDerivAt_euclideanMonomial_two_coordY γ.1 (x i)).deriv⟩
  have hdiff : ∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ), u ∈ RadialBasis.euclideanPolySubspace 2 l →
      ∀ (i : ι) (j : Fin 2),
      DifferentiableAt ℝ (fun t : ℝ ↦ u (x i + t • EuclideanSpace.single j (1 : ℝ))) (0 : ℝ) :=
    fun u hu i j ↦ ((RadialBasis.contDiff_of_mem_euclideanPolySubspace hu 1).differentiable
      one_ne_zero).differentiableAt.comp (0 : ℝ)
      (((hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add
        (x i)).differentiableAt
  change mhrbfHermitePolyConstraint l x w α β ↔
    ∀ p ∈ RadialBasis.euclideanPolySubspace 2 l,
      ∑ i, (w i * p (x i) + α i * dx p i + β i * dy p i) = 0
  constructor
  · intro hw p hp
    induction hp using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨γ, rfl⟩ := hu
      simpa only [(hmon γ _).1, (hmon γ _).2] using hw γ
    | zero =>
      dsimp only [dx, dy]
      simp only [Pi.zero_apply, deriv_const', mul_zero, add_zero, Finset.sum_const_zero]
    | add u v hum hvm hu hv =>
      have hterm : ∀ i, w i * (u + v) (x i) + α i * dx (u + v) i + β i * dy (u + v) i =
          (w i * u (x i) + α i * dx u i + β i * dy u i) +
          (w i * v (x i) + α i * dx v i + β i * dy v i) := fun i ↦ by
        have hd0 : dx (u + v) i = dx u i + dx v i :=
          ((hdiff u hum i 0).hasDerivAt.fun_add (hdiff v hvm i 0).hasDerivAt).deriv
        have hd1 : dy (u + v) i = dy u i + dy v i :=
          ((hdiff u hum i 1).hasDerivAt.fun_add (hdiff v hvm i 1).hasDerivAt).deriv
        simp only [Pi.add_apply] at hd0 hd1 ⊢
        rw [hd0, hd1]
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, hu, hv, add_zero]
    | smul c u hum hu =>
      have hterm : ∀ i, w i * (c • u) (x i) + α i * dx (c • u) i + β i * dy (c • u) i =
          c * (w i * u (x i) + α i * dx u i + β i * dy u i) := fun i ↦ by
        have hd0 : dx (c • u) i = c * dx u i := ((hdiff u hum i 0).hasDerivAt.const_mul c).deriv
        have hd1 : dy (c • u) i = c * dy u i := ((hdiff u hum i 1).hasDerivAt.const_mul c).deriv
        simp only [Pi.smul_apply, smul_eq_mul] at hd0 hd1 ⊢
        rw [hd0, hd1]
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, hu, mul_zero]
  · intro hp γ
    have h1 := fun i ↦ (hmon γ i).1
    have h2 := fun i ↦ (hmon γ i).2
    simpa only [h1, h2] using hp _ (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace γ.2)

private lemma mhrbf2dNoPoly_row0 {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (p : ι) :
    (mhrbf2dNoPolyGaussianMatrix n ε x *ᵥ Sum.elim w (Sum.elim α β)) (Sum.inl p) +
        ∑ γ, (RadialBasis.polyEvalMatrix 2 l x) p γ * lam γ =
      mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam (x p) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mhrbf2dNoPolyGaussianMatrix_inl_inl, mhrbf2dNoPolyGaussianMatrix_inl_inr_inl,
    mhrbf2dNoPolyGaussianMatrix_inl_inr_inr, RadialBasis.polyEvalMatrix_apply,
    mhrbf2dInterpolant_def, mhrbfM_apply, mhrbfN_apply, mhrbfQ_apply]
  congr 1
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma mhrbf2dNoPoly_row1 {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (p : ι) :
    (mhrbf2dNoPolyGaussianMatrix n ε x *ᵥ Sum.elim w (Sum.elim α β)) (Sum.inr (Sum.inl p)) +
        ∑ γ, (polyDxMatrix l x) p γ * lam γ =
      deriv (fun t : ℝ ↦ mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam
        (x p + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 := by
  rw [deriv_mhrbf2dInterpolant_x, mhrbf2dInterpolantDx_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mhrbf2dNoPolyGaussianMatrix_inr_inl_inl, mhrbf2dNoPolyGaussianMatrix_inr_inl_inr_inl,
    mhrbf2dNoPolyGaussianMatrix_inr_inl_inr_inr, mhrbfM_apply, mhrbfN_apply, mhrbfQ_apply,
    mhrbfMx_apply, mhrbfNx_apply, gauss2dDx_def, polyDxMatrix_apply, poly2dDx_def, ptX_def,
    ptY_def]
  congr 1
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma mhrbf2dNoPoly_row2 {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (p : ι) :
    (mhrbf2dNoPolyGaussianMatrix n ε x *ᵥ Sum.elim w (Sum.elim α β)) (Sum.inr (Sum.inr p)) +
        ∑ γ, (polyDyMatrix l x) p γ * lam γ =
      deriv (fun t : ℝ ↦ mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam
        (x p + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 := by
  rw [deriv_mhrbf2dInterpolant_y, mhrbf2dInterpolantDy_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    mhrbf2dNoPolyGaussianMatrix_inr_inr_inl, mhrbf2dNoPolyGaussianMatrix_inr_inr_inr_inl,
    mhrbf2dNoPolyGaussianMatrix_inr_inr_inr_inr, mhrbfM_apply, mhrbfN_apply, mhrbfQ_apply,
    mhrbfMy_apply, mhrbfQy_apply, gauss2dDy_def, polyDyMatrix_apply, poly2dDy_def, ptX_def,
    ptY_def]
  congr 1
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Block-system equivalence for the unaugmented $3N \times 3N$ 2D Gaussian MHRBF matrix. -/
theorem mhrbf2dNoPolyGaussianMatrix_mulVec_iff {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β f fx fy : ι → ℝ) :
    mhrbf2dNoPolyGaussianMatrix n ε x *ᵥ Sum.elim w (Sum.elim α β) =
        Sum.elim f (Sum.elim fx fy) ↔
      (∀ p, mhrbf2dInterpolant (l := 0) n (gaussianProfile ε) x w α β 0 (x p) = f p) ∧
        (∀ p, deriv (fun t : ℝ ↦ mhrbf2dInterpolant (l := 0) n (gaussianProfile ε) x w α β 0
          (x p + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 = fx p) ∧
        (∀ p, deriv (fun t : ℝ ↦ mhrbf2dInterpolant (l := 0) n (gaussianProfile ε) x w α β 0
          (x p + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 = fy p) := by
  have h0 := fun p ↦ by simpa using mhrbf2dNoPoly_row0 (l := 0) n ε x w α β 0 p
  have h1 := fun p ↦ by simpa using mhrbf2dNoPoly_row1 (l := 0) n ε x w α β 0 p
  have h2 := fun p ↦ by simpa using mhrbf2dNoPoly_row2 (l := 0) n ε x w α β 0 p
  refine ⟨fun h ↦ ⟨fun p ↦ (h0 p).symm.trans (congrFun h (Sum.inl p)),
      fun p ↦ (h1 p).symm.trans (congrFun h (Sum.inr (Sum.inl p))),
      fun p ↦ (h2 p).symm.trans (congrFun h (Sum.inr (Sum.inr p)))⟩, fun ⟨hf, hfx, hfy⟩ ↦ by
    ext k
    rcases k with p | p | p
    · exact (h0 p).trans (hf p)
    · exact (h1 p).trans (hfx p)
    · exact (h2 p).trans (hfy p)⟩

/-- **Block-system equivalence for the polynomial-augmented 2D Gaussian MHRBF matrix**. -/
theorem mhrbf2dGaussianMatrix_mulVec_iff {l : ℕ} {ι : Type*} [Fintype ι] (n : ℕ) (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (f fx fy : ι → ℝ) :
    mhrbf2dGaussianMatrix l n ε x *ᵥ Sum.elim (Sum.elim w (Sum.elim α β)) lam =
        Sum.elim (Sum.elim f (Sum.elim fx fy)) 0 ↔
      (∀ p, mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam (x p) = f p) ∧
        (∀ p, deriv (fun t : ℝ ↦ mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam
          (x p + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 = fx p) ∧
        (∀ p, deriv (fun t : ℝ ↦ mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam
          (x p + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 = fy p) ∧
        mhrbfHermitePolyConstraint l x w α β := by
  have hrow0 : ∀ p, (mhrbf2dGaussianMatrix l n ε x *ᵥ
        Sum.elim (Sum.elim w (Sum.elim α β)) lam) (Sum.inl (Sum.inl p)) =
      mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam (x p) := fun p ↦ by
    rw [← mhrbf2dNoPoly_row0 n ε x w α β lam p]
    simp [Matrix.mulVec, dotProduct]
  have hrow1 : ∀ p, (mhrbf2dGaussianMatrix l n ε x *ᵥ
        Sum.elim (Sum.elim w (Sum.elim α β)) lam) (Sum.inl (Sum.inr (Sum.inl p))) =
      deriv (fun t : ℝ ↦ mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam
        (x p + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 := fun p ↦ by
    rw [← mhrbf2dNoPoly_row1 n ε x w α β lam p]
    simp [Matrix.mulVec, dotProduct]
  have hrow2 : ∀ p, (mhrbf2dGaussianMatrix l n ε x *ᵥ
        Sum.elim (Sum.elim w (Sum.elim α β)) lam) (Sum.inl (Sum.inr (Sum.inr p))) =
      deriv (fun t : ℝ ↦ mhrbf2dInterpolant n (gaussianProfile ε) x w α β lam
        (x p + t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 := fun p ↦ by
    rw [← mhrbf2dNoPoly_row2 n ε x w α β lam p]
    simp [Matrix.mulVec, dotProduct]
  have hrow3 : ∀ γ : MvPolynomial.PrincipalLattice 2 l,
      (mhrbf2dGaussianMatrix l n ε x *ᵥ Sum.elim (Sum.elim w (Sum.elim α β)) lam) (Sum.inr γ) =
        ∑ i, (w i * RadialBasis.euclideanMonomial 2 γ.1 (x i) +
          α i * polyDxMatrix l x i γ + β i * polyDyMatrix l x i γ) := fun γ ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      mhrbf2dGaussianMatrix_inr_inl, mhrbf2dGaussianMatrix_inr_inr, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, RadialBasis.polyEvalMatrix_apply, polyDxMatrix_apply,
      polyDyMatrix_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨fun h ↦ ⟨fun p ↦ (hrow0 p).symm.trans (congrFun h (Sum.inl (Sum.inl p))),
      fun p ↦ (hrow1 p).symm.trans (congrFun h (Sum.inl (Sum.inr (Sum.inl p)))),
      fun p ↦ (hrow2 p).symm.trans (congrFun h (Sum.inl (Sum.inr (Sum.inr p)))),
      fun γ ↦ (hrow3 γ).symm.trans (congrFun h (Sum.inr γ))⟩, fun ⟨h0, h1, h2, h3⟩ ↦ by
    ext k
    rcases k with (p | p | p) | γ
    · exact (hrow0 p).trans (h0 p)
    · exact (hrow1 p).trans (h1 p)
    · exact (hrow2 p).trans (h2 p)
    · exact (hrow3 γ).trans (h3 γ)⟩

end Calculus

end Papers.arxiv_2503_05752
