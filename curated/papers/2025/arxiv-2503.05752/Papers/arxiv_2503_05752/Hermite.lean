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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2503_05752.Kernels

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Hermite Radial Basis Function (HRBF) Interpolants and 2D Block Linear Systems

This module formalizes the HRBF interpolant, Gaussian and monomial partial derivatives, and 2D
collocation linear system from Section 2.2 of Fashamiha and Salac, *A Modified Hermite Radial Basis
Function for Accurate Interpolation* (arXiv:2503.05752):

1. **General $d$-dimensional HRBF interpolant**: `hrbfInterpolant`, reduction to
   `polyAugRbfInterpolant` at zero gradient weights, Fréchet derivative equivalence, and the
   closed-form Fréchet derivative and gradient of $z \mapsto \phi_\varepsilon(\|z - x_0\|)$.
2. **2D HRBF derivatives and linear system**: explicit 2D Gaussian partial derivatives
   `gauss2dDx`, `gauss2dDy`, `gauss2dDxx`, `gauss2dDxy`, `gauss2dDyy` and polynomial partial
   derivative matrices `polyDxMatrix`, `polyDyMatrix` proved equal to exact `fderiv` and 1D
   `HasDerivAt` slice derivatives, `hrbf2dGaussianGramMatrix`, `hrbf2dGaussianMatrix`,
   `hrbfHermitePolyConstraint`, `hrbf2dGaussianMatrix_mulVec_iff`, and the literal
   `(2,3)`-block discrepancy `hrbf2dLiteralEq7_ne_hrbf2dGaussian`.

Nonsingularity of Wu's symmetric Gaussian HRBF saddle-point system, sign repair, and singularity
counterexamples are formalized in `Papers.arxiv_2503_05752.HermiteNonsingularity`.

## Main declarations

* `hrbfInterpolant`, `hrbfInterpolant_zero_grad_weights`, `hrbfInterpolant_eq_fderiv`,
  `hasFDerivAt_gaussianProfile_norm`, `hasGradientAt_gaussianProfile_norm`,
  `gradient_gaussianProfile_norm`, `hrbfInterpolant_gaussian_apply`.
* `ptX`, `ptY`, `gauss2dDx`, `gauss2dDy`, `gauss2dDxx`, `gauss2dDxy`, `gauss2dDyy`, `poly2dDx`,
  `poly2dDy`, `polyDxMatrix`, `polyDyMatrix`.
* `gauss2dAMatrix`, `gauss2dAxMatrix`, `gauss2dAyMatrix`, `gauss2dAxxMatrix`, `gauss2dAxyMatrix`,
  `gauss2dAyyMatrix`, `hrbf2dPolyCol`, `hrbf2dGaussianGramMatrix`, `hrbf2dGaussianMatrix`,
  `hrbf2dLiteralEq7GaussianMatrix`, `hrbfHermitePolyConstraint`, `hrbf2dGaussianMatrix_mulVec_iff`,
  `hrbf2dLiteralEq7_ne_hrbf2dGaussian`.

## Source correspondence

`ANM.tex`, Section 2.2.

## Formalization Notes

In `ANM.tex` Section 2.2, block `(2,3)` is printed as `\vec{A}_{yy}`
rather than `\vec{A}_{xy}` (`hrbf2dLiteralEq7_ne_hrbf2dGaussian`). See
`Papers/arxiv_2503_05752/HermiteNonsingularity.lean` and `README.md#formalization-notes` for
sign-consistency and Hermite-unisolvency counterexamples.
-/

@[expose] public section

open Matrix Set
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2503_05752

/-! ### 1. General d-Dimensional HRBF Interpolant and Gaussian Gradient -/

section GeneralHRBF

/-- The general $d$-dimensional Hermite radial basis function (HRBF) interpolant
$s(z) = \sum_{i} \bigl(w_i \phi(\|z - x_i\|) +
\langle b_i, \nabla \phi(\|\cdot - x_i\|)(z) \rangle\bigr) +
\sum_{\alpha} \lambda_\alpha z^\alpha$. -/
noncomputable def hrbfInterpolant {d l : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (b : ι → EuclideanSpace ℝ (Fin d))
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, (w i * φ ‖z - x i‖ + ⟪b i, gradient (fun y ↦ φ ‖y - x i‖) z⟫_ℝ) +
    ∑ α : MvPolynomial.PrincipalLattice d l, lam α * RadialBasis.euclideanMonomial d α.1 z

/-- Definitional formula for `hrbfInterpolant`. -/
theorem hrbfInterpolant_def {d l : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (b : ι → EuclideanSpace ℝ (Fin d))
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    hrbfInterpolant φ x w b lam z =
      ∑ i, (w i * φ ‖z - x i‖ + ⟪b i, gradient (fun y ↦ φ ‖y - x i‖) z⟫_ℝ) +
        ∑ α : MvPolynomial.PrincipalLattice d l,
          lam α * RadialBasis.euclideanMonomial d α.1 z := rfl

/-- When gradient weights `b = 0`, `hrbfInterpolant` reduces to `polyAugRbfInterpolant`. -/
@[simp, grind =]
theorem hrbfInterpolant_zero_grad_weights {d l : ℕ} {ι : Type*} [Fintype ι]
    (φ : ℝ → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    hrbfInterpolant φ x w 0 lam z = polyAugRbfInterpolant φ x w lam z := by
  simp [hrbfInterpolant_def, polyAugRbfInterpolant_def]

/-- Zero weights and zero polynomial coefficients produce the zero HRBF interpolant. -/
theorem hrbfInterpolant_zero {d l : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    hrbfInterpolant φ x 0 (0 : ι → EuclideanSpace ℝ (Fin d))
      (0 : MvPolynomial.PrincipalLattice d l → ℝ) z = 0 := by
  simp

/-- Equivalent expression of `hrbfInterpolant` using `fderiv ℝ (fun y ↦ φ ‖y - x i‖) z (b i)`.
-/
theorem hrbfInterpolant_eq_fderiv {d l : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (b : ι → EuclideanSpace ℝ (Fin d))
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    hrbfInterpolant φ x w b lam z =
      ∑ i, (w i * φ ‖z - x i‖ + fderiv ℝ (fun y ↦ φ ‖y - x i‖) z (b i)) +
        ∑ α : MvPolynomial.PrincipalLattice d l,
          lam α * RadialBasis.euclideanMonomial d α.1 z := by
  simp only [hrbfInterpolant_def, inner_gradient_right, starRingEnd_apply, star_trivial]

/-- Exact Fréchet derivative of $y \mapsto \phi_\varepsilon(\|y - x_0\|)$ on
`EuclideanSpace ℝ (Fin d)`. -/
theorem hasFDerivAt_gaussianProfile_norm {d : ℕ} (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ gaussianProfile ε ‖y - x₀‖)
      ((-2 * ε ^ 2 * gaussianProfile ε ‖z - x₀‖) • innerSL ℝ (z - x₀)) z := by
  have hexp := ((((hasFDerivAt_id z).sub_const x₀).norm_sq).const_mul (-(ε ^ 2))).exp
  convert hexp using 1
  · ext y
    simp [gaussianProfile_def]
    ring_nf
  · ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id',
      id_eq, innerSL_apply_apply, smul_eq_mul, gaussianProfile_def]
    rw [show -(ε * ‖z - x₀‖) ^ 2 = -(ε ^ 2) * ‖z - x₀‖ ^ 2 by ring]
    ring

/-- Closed-form directional Fréchet derivative of $y \mapsto \phi_\varepsilon(\|y - x_0\|)$. -/
theorem fderiv_gaussianProfile_norm_apply {d : ℕ} (ε : ℝ) (x₀ z v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ gaussianProfile ε ‖y - x₀‖) z v =
      -2 * ε ^ 2 * ⟪z - x₀, v⟫_ℝ * gaussianProfile ε ‖z - x₀‖ := by
  rw [(hasFDerivAt_gaussianProfile_norm ε x₀ z).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- Exact gradient relation for $y \mapsto \phi_\varepsilon(\|y - x_0\|)$. -/
theorem hasGradientAt_gaussianProfile_norm {d : ℕ} (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y ↦ gaussianProfile ε ‖y - x₀‖)
      ((-2 * ε ^ 2 * gaussianProfile ε ‖z - x₀‖) • (z - x₀)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_gaussianProfile_norm ε x₀ z using 1
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

/-- Closed-form gradient of $y \mapsto \phi_\varepsilon(\|y - x_0\|)$:
$-2\varepsilon^2 \phi_\varepsilon(\|z - x_0\|)(z - x_0)$. -/
theorem gradient_gaussianProfile_norm {d : ℕ} (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ gaussianProfile ε ‖y - x₀‖) z =
      (-2 * ε ^ 2 * gaussianProfile ε ‖z - x₀‖) • (z - x₀) :=
  (hasGradientAt_gaussianProfile_norm ε x₀ z).gradient

/-- Closed-form evaluation of `hrbfInterpolant (gaussianProfile ε)`. -/
theorem hrbfInterpolant_gaussian_apply {d l : ℕ} {ι : Type*} [Fintype ι] (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (b : ι → EuclideanSpace ℝ (Fin d))
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    hrbfInterpolant (gaussianProfile ε) x w b lam z =
      ∑ i, (w i * gaussianProfile ε ‖z - x i‖ -
          2 * ε ^ 2 * ⟪z - x i, b i⟫_ℝ * gaussianProfile ε ‖z - x i‖) +
        ∑ α : MvPolynomial.PrincipalLattice d l,
          lam α * RadialBasis.euclideanMonomial d α.1 z := by
  rw [hrbfInterpolant_eq_fderiv]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [fderiv_gaussianProfile_norm_apply]
    ring

end GeneralHRBF

/-! ### 2. 2D HRBF Derivatives and Augmented Linear System -/

section TwoDimDerivatives

/-- First coordinate ($x$-coordinate) of a point in $\mathbb{R}^2$. -/
def ptX (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0

/-- Definitional formula for `ptX`. -/
@[simp, grind =]
theorem ptX_def (p : EuclideanSpace ℝ (Fin 2)) : ptX p = p 0 := rfl

/-- Second coordinate ($y$-coordinate) of a point in $\mathbb{R}^2$. -/
def ptY (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 1

/-- Definitional formula for `ptY`. -/
@[simp, grind =]
theorem ptY_def (p : EuclideanSpace ℝ (Fin 2)) : ptY p = p 1 := rfl

/-- First-order $x$-partial derivative of the 2D Gaussian kernel. -/
noncomputable def gauss2dDx (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * ε ^ 2 * (ptX z - ptX x₀) * gaussianProfile ε ‖z - x₀‖

/-- Definitional formula for `gauss2dDx`. -/
theorem gauss2dDx_def (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) :
    gauss2dDx ε z x₀ = -2 * ε ^ 2 * (ptX z - ptX x₀) * gaussianProfile ε ‖z - x₀‖ := rfl

/-- First-order $y$-partial derivative of the 2D Gaussian kernel. -/
noncomputable def gauss2dDy (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * ε ^ 2 * (ptY z - ptY x₀) * gaussianProfile ε ‖z - x₀‖

/-- Definitional formula for `gauss2dDy`. -/
theorem gauss2dDy_def (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) :
    gauss2dDy ε z x₀ = -2 * ε ^ 2 * (ptY z - ptY x₀) * gaussianProfile ε ‖z - x₀‖ := rfl

/-- Second-order $xx$-partial derivative of the 2D Gaussian kernel. -/
noncomputable def gauss2dDxx (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * ε ^ 4 * (ptX z - ptX x₀) ^ 2 - 2 * ε ^ 2) * gaussianProfile ε ‖z - x₀‖

/-- Definitional formula for `gauss2dDxx`. -/
theorem gauss2dDxx_def (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) :
    gauss2dDxx ε z x₀ =
      (4 * ε ^ 4 * (ptX z - ptX x₀) ^ 2 - 2 * ε ^ 2) * gaussianProfile ε ‖z - x₀‖ := rfl

/-- Second-order $xy$-partial derivative of the 2D Gaussian kernel. -/
noncomputable def gauss2dDxy (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * ε ^ 4 * (ptX z - ptX x₀) * (ptY z - ptY x₀) * gaussianProfile ε ‖z - x₀‖

/-- Definitional formula for `gauss2dDxy`. -/
theorem gauss2dDxy_def (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) :
    gauss2dDxy ε z x₀ =
      4 * ε ^ 4 * (ptX z - ptX x₀) * (ptY z - ptY x₀) * gaussianProfile ε ‖z - x₀‖ := rfl

/-- Second-order $yy$-partial derivative of the 2D Gaussian kernel. -/
noncomputable def gauss2dDyy (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (4 * ε ^ 4 * (ptY z - ptY x₀) ^ 2 - 2 * ε ^ 2) * gaussianProfile ε ‖z - x₀‖

/-- Definitional formula for `gauss2dDyy`. -/
theorem gauss2dDyy_def (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) :
    gauss2dDyy ε z x₀ =
      (4 * ε ^ 4 * (ptY z - ptY x₀) ^ 2 - 2 * ε ^ 2) * gaussianProfile ε ‖z - x₀‖ := rfl

/-- Antisymmetry of `gauss2dDx` under swapping evaluation and center points. -/
theorem gauss2dDx_swap (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) :
    gauss2dDx ε x₀ z = -gauss2dDx ε z x₀ := by
  simp only [gauss2dDx_def, norm_sub_rev]
  ring

/-- Antisymmetry of `gauss2dDy` under swapping evaluation and center points. -/
theorem gauss2dDy_swap (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) :
    gauss2dDy ε x₀ z = -gauss2dDy ε z x₀ := by
  simp only [gauss2dDy_def, norm_sub_rev]
  ring

/-- Symmetry of `gauss2dDxx` under swapping evaluation and center points. -/
theorem gauss2dDxx_swap (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) :
    gauss2dDxx ε x₀ z = gauss2dDxx ε z x₀ := by
  simp only [gauss2dDxx_def, norm_sub_rev]
  ring_nf

/-- Symmetry of `gauss2dDxy` under swapping evaluation and center points. -/
theorem gauss2dDxy_swap (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) :
    gauss2dDxy ε x₀ z = gauss2dDxy ε z x₀ := by
  simp only [gauss2dDxy_def, norm_sub_rev]
  ring

/-- Symmetry of `gauss2dDyy` under swapping evaluation and center points. -/
theorem gauss2dDyy_swap (ε : ℝ) (z x₀ : EuclideanSpace ℝ (Fin 2)) :
    gauss2dDyy ε x₀ z = gauss2dDyy ε z x₀ := by
  simp only [gauss2dDyy_def, norm_sub_rev]
  ring_nf

private lemma hasDerivAt_coord_of_hasFDerivAt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {f' : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))} {z : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f f' z) (k : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ f (z + t • EuclideanSpace.single k 1))
      (f' (EuclideanSpace.single k 1)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add z
  have hf' : HasFDerivAt f f' (z + (0 : ℝ) • EuclideanSpace.single k 1) := by simpa using hf
  convert hf'.comp_hasDerivAt 0 hline using 1
  rfl

private lemma hasDerivAt_coord_of_fderiv {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} {k : Fin 2} {val : ℝ} (hfd : DifferentiableAt ℝ f z)
    (heq : fderiv ℝ f z (EuclideanSpace.single k 1) = val) :
    HasDerivAt (fun t : ℝ ↦ f (z + t • EuclideanSpace.single k 1)) val 0 :=
  heq ▸ hasDerivAt_coord_of_hasFDerivAt hfd.hasFDerivAt k

/-- Exact $x$-partial derivative of $z \mapsto \phi_\varepsilon(\|z - x_0\|)$. -/
theorem fderiv_gaussianProfile_norm_coordX (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ gaussianProfile ε ‖y - x₀‖) z (EuclideanSpace.single 0 1) =
      gauss2dDx ε z x₀ := by
  rw [fderiv_gaussianProfile_norm_apply, EuclideanSpace.inner_single_right, one_mul]
  rfl

/-- Exact $y$-partial derivative of $z \mapsto \phi_\varepsilon(\|z - x_0\|)$. -/
theorem fderiv_gaussianProfile_norm_coordY (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ gaussianProfile ε ‖y - x₀‖) z (EuclideanSpace.single 1 1) =
      gauss2dDy ε z x₀ := by
  rw [fderiv_gaussianProfile_norm_apply, EuclideanSpace.inner_single_right, one_mul]
  rfl

/-- Exact 1D slice $x$-derivative of $t \mapsto \phi_\varepsilon(\|z + t e_0 - x_0\|)$ at $t = 0$.
-/
theorem hasDerivAt_gaussianProfile_norm_coordX (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ gaussianProfile ε ‖z + t • EuclideanSpace.single 0 1 - x₀‖)
      (gauss2dDx ε z x₀) 0 :=
  hasDerivAt_coord_of_fderiv
    (hasFDerivAt_gaussianProfile_norm ε x₀ z).differentiableAt
    (fderiv_gaussianProfile_norm_coordX ε x₀ z)

/-- Exact 1D slice $y$-derivative of $t \mapsto \phi_\varepsilon(\|z + t e_1 - x_0\|)$ at $t = 0$.
-/
theorem hasDerivAt_gaussianProfile_norm_coordY (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ gaussianProfile ε ‖z + t • EuclideanSpace.single 1 1 - x₀‖)
      (gauss2dDy ε z x₀) 0 :=
  hasDerivAt_coord_of_fderiv
    (hasFDerivAt_gaussianProfile_norm ε x₀ z).differentiableAt
    (fderiv_gaussianProfile_norm_coordY ε x₀ z)

private lemma hasFDerivAt_gauss2d_coord (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    HasFDerivAt (fun y ↦ -2 * ε ^ 2 * (y k - x₀ k) * gaussianProfile ε ‖y - x₀‖)
      ((-2 * ε ^ 2 * gaussianProfile ε ‖z - x₀‖) • EuclideanSpace.proj (𝕜 := ℝ) k +
        (-2 * ε ^ 2 * (z k - x₀ k)) •
          ((-2 * ε ^ 2 * gaussianProfile ε ‖z - x₀‖) • innerSL ℝ (z - x₀))) z := by
  have hc := (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := z)).sub_const
    (x₀ k)).const_mul (-2 * ε ^ 2)
  convert hc.mul (hasFDerivAt_gaussianProfile_norm ε x₀ z) using 1
  · ext y
    simp
  · ext v
    simp
    ring

/-- Exact Fréchet derivative of $y \mapsto \mathrm{gauss2dDx}\,\varepsilon\,y\,x_0$. -/
theorem hasFDerivAt_gauss2dDx (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ gauss2dDx ε y x₀)
      ((-2 * ε ^ 2 * gaussianProfile ε ‖z - x₀‖) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (-2 * ε ^ 2 * (ptX z - ptX x₀)) • ((-2 * ε ^ 2 * gaussianProfile ε ‖z - x₀‖) •
          innerSL ℝ (z - x₀))) z :=
  hasFDerivAt_gauss2d_coord ε x₀ z 0

/-- Exact Fréchet derivative of $y \mapsto \mathrm{gauss2dDy}\,\varepsilon\,y\,x_0$. -/
theorem hasFDerivAt_gauss2dDy (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ gauss2dDy ε y x₀)
      ((-2 * ε ^ 2 * gaussianProfile ε ‖z - x₀‖) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        (-2 * ε ^ 2 * (ptY z - ptY x₀)) • ((-2 * ε ^ 2 * gaussianProfile ε ‖z - x₀‖) •
          innerSL ℝ (z - x₀))) z :=
  hasFDerivAt_gauss2d_coord ε x₀ z 1

/-- Exact $x$-partial derivative of `gauss2dDx` equals `gauss2dDxx`. -/
theorem fderiv_gauss2dDx_coordX (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ gauss2dDx ε y x₀) z (EuclideanSpace.single 0 1) = gauss2dDxx ε z x₀ := by
  rw [(hasFDerivAt_gauss2dDx ε x₀ z).fderiv]
  simp [EuclideanSpace.inner_single_right, gauss2dDxx_def]
  ring

/-- Exact $y$-partial derivative of `gauss2dDx` equals `gauss2dDxy`. -/
theorem fderiv_gauss2dDx_coordY (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ gauss2dDx ε y x₀) z (EuclideanSpace.single 1 1) = gauss2dDxy ε z x₀ := by
  rw [(hasFDerivAt_gauss2dDx ε x₀ z).fderiv]
  simp [EuclideanSpace.inner_single_right, gauss2dDxy_def]
  ring

/-- Exact $x$-partial derivative of `gauss2dDy` equals `gauss2dDxy`. -/
theorem fderiv_gauss2dDy_coordX (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ gauss2dDy ε y x₀) z (EuclideanSpace.single 0 1) = gauss2dDxy ε z x₀ := by
  rw [(hasFDerivAt_gauss2dDy ε x₀ z).fderiv]
  simp [EuclideanSpace.inner_single_right, gauss2dDxy_def]
  ring

/-- Exact $y$-partial derivative of `gauss2dDy` equals `gauss2dDyy`. -/
theorem fderiv_gauss2dDy_coordY (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ gauss2dDy ε y x₀) z (EuclideanSpace.single 1 1) = gauss2dDyy ε z x₀ := by
  rw [(hasFDerivAt_gauss2dDy ε x₀ z).fderiv]
  simp [EuclideanSpace.inner_single_right, gauss2dDyy_def]
  ring

/-- Exact 1D slice $x$-derivative of `gauss2dDx` at $t = 0$. -/
theorem hasDerivAt_gauss2dDx_coordX (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ gauss2dDx ε (z + t • EuclideanSpace.single 0 1) x₀)
      (gauss2dDxx ε z x₀) 0 :=
  hasDerivAt_coord_of_fderiv
    (hasFDerivAt_gauss2dDx ε x₀ z).differentiableAt (fderiv_gauss2dDx_coordX ε x₀ z)

/-- Exact 1D slice $y$-derivative of `gauss2dDx` at $t = 0$. -/
theorem hasDerivAt_gauss2dDx_coordY (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ gauss2dDx ε (z + t • EuclideanSpace.single 1 1) x₀)
      (gauss2dDxy ε z x₀) 0 :=
  hasDerivAt_coord_of_fderiv
    (hasFDerivAt_gauss2dDx ε x₀ z).differentiableAt (fderiv_gauss2dDx_coordY ε x₀ z)

/-- Exact 1D slice $x$-derivative of `gauss2dDy` at $t = 0$. -/
theorem hasDerivAt_gauss2dDy_coordX (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ gauss2dDy ε (z + t • EuclideanSpace.single 0 1) x₀)
      (gauss2dDxy ε z x₀) 0 :=
  hasDerivAt_coord_of_fderiv
    (hasFDerivAt_gauss2dDy ε x₀ z).differentiableAt (fderiv_gauss2dDy_coordX ε x₀ z)

/-- Exact 1D slice $y$-derivative of `gauss2dDy` at $t = 0$. -/
theorem hasDerivAt_gauss2dDy_coordY (ε : ℝ) (x₀ z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ gauss2dDy ε (z + t • EuclideanSpace.single 1 1) x₀)
      (gauss2dDyy ε z x₀) 0 :=
  hasDerivAt_coord_of_fderiv
    (hasFDerivAt_gauss2dDy ε x₀ z).differentiableAt (fderiv_gauss2dDy_coordY ε x₀ z)

/-- Exact $x$-partial derivative of the 2D monomial $z^\alpha = z_0^{\alpha_0} z_1^{\alpha_1}$. -/
def poly2dDx (α : Fin 2 → ℕ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (α 0 : ℝ) * (ptX z) ^ (α 0 - 1) * (ptY z) ^ (α 1)

/-- Definitional formula for `poly2dDx`. -/
theorem poly2dDx_def (α : Fin 2 → ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    poly2dDx α z = (α 0 : ℝ) * (ptX z) ^ (α 0 - 1) * (ptY z) ^ (α 1) := rfl

/-- Exact $y$-partial derivative of the 2D monomial $z^\alpha = z_0^{\alpha_0} z_1^{\alpha_1}$. -/
def poly2dDy (α : Fin 2 → ℕ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (α 1 : ℝ) * (ptX z) ^ (α 0) * (ptY z) ^ (α 1 - 1)

/-- Definitional formula for `poly2dDy`. -/
theorem poly2dDy_def (α : Fin 2 → ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    poly2dDy α z = (α 1 : ℝ) * (ptX z) ^ (α 0) * (ptY z) ^ (α 1 - 1) := rfl

/-- Exact Fréchet derivative of the 2D Euclidean monomial `RadialBasis.euclideanMonomial 2 α`. -/
theorem hasFDerivAt_euclideanMonomial_two (α : Fin 2 → ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (RadialBasis.euclideanMonomial 2 α) ((poly2dDx α z) •
      EuclideanSpace.proj (𝕜 := ℝ) 0 + (poly2dDy α z) • EuclideanSpace.proj (𝕜 := ℝ) 1) z := by
  have hcoord (k : Fin 2) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y k) ^ (α k))
      (((α k : ℝ) * (z k) ^ (α k - 1)) • EuclideanSpace.proj (𝕜 := ℝ) k) z := by
    convert (hasDerivAt_pow (α k) (z k)).comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt using 1
    ext v
    simp
  convert (hcoord 0).mul (hcoord 1) using 1
  · ext y
    simp [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two]
  · ext v
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      poly2dDx_def, poly2dDy_def, ptX_def, ptY_def]
    ring

/-- Exact $x$-partial derivative of `RadialBasis.euclideanMonomial 2 α`. -/
theorem fderiv_euclideanMonomial_two_coordX (α : Fin 2 → ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (RadialBasis.euclideanMonomial 2 α) z (EuclideanSpace.single 0 1) = poly2dDx α z := by
  rw [(hasFDerivAt_euclideanMonomial_two α z).fderiv]
  simp

/-- Exact $y$-partial derivative of `RadialBasis.euclideanMonomial 2 α`. -/
theorem fderiv_euclideanMonomial_two_coordY (α : Fin 2 → ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (RadialBasis.euclideanMonomial 2 α) z (EuclideanSpace.single 1 1) = poly2dDy α z := by
  rw [(hasFDerivAt_euclideanMonomial_two α z).fderiv]
  simp

/-- Exact 1D slice $x$-derivative of `RadialBasis.euclideanMonomial 2 α`. -/
theorem hasDerivAt_euclideanMonomial_two_coordX (α : Fin 2 → ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ RadialBasis.euclideanMonomial 2 α (z + t • EuclideanSpace.single 0 1))
      (poly2dDx α z) 0 :=
  hasDerivAt_coord_of_fderiv
    (hasFDerivAt_euclideanMonomial_two α z).differentiableAt
    (fderiv_euclideanMonomial_two_coordX α z)

/-- Exact 1D slice $y$-derivative of `RadialBasis.euclideanMonomial 2 α`. -/
theorem hasDerivAt_euclideanMonomial_two_coordY (α : Fin 2 → ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ RadialBasis.euclideanMonomial 2 α (z + t • EuclideanSpace.single 1 1))
      (poly2dDy α z) 0 :=
  hasDerivAt_coord_of_fderiv
    (hasFDerivAt_euclideanMonomial_two α z).differentiableAt
    (fderiv_euclideanMonomial_two_coordY α z)

/-- The 2D polynomial $x$-derivative collocation matrix $(P_x)_{i, \alpha} = \partial_x x_i^\alpha$.
-/
def polyDxMatrix (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ι (MvPolynomial.PrincipalLattice 2 l) ℝ :=
  Matrix.of fun i α ↦ poly2dDx α.1 (x i)

/-- Definitional formula for `polyDxMatrix`. -/
theorem polyDxMatrix_def (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    polyDxMatrix l x = Matrix.of fun i α ↦ poly2dDx α.1 (x i) := rfl

/-- Entry formula for `polyDxMatrix`. -/
@[simp, grind =]
theorem polyDxMatrix_apply (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (i : ι) (α : MvPolynomial.PrincipalLattice 2 l) :
    polyDxMatrix l x i α = poly2dDx α.1 (x i) := rfl

/-- The 2D polynomial $y$-derivative collocation matrix $(P_y)_{i, \alpha} = \partial_y x_i^\alpha$.
-/
def polyDyMatrix (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ι (MvPolynomial.PrincipalLattice 2 l) ℝ :=
  Matrix.of fun i α ↦ poly2dDy α.1 (x i)

/-- Definitional formula for `polyDyMatrix`. -/
theorem polyDyMatrix_def (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    polyDyMatrix l x = Matrix.of fun i α ↦ poly2dDy α.1 (x i) := rfl

/-- Entry formula for `polyDyMatrix`. -/
@[simp, grind =]
theorem polyDyMatrix_apply (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (i : ι) (α : MvPolynomial.PrincipalLattice 2 l) :
    polyDyMatrix l x i α = poly2dDy α.1 (x i) := rfl

/-- For degree $l = 0$, `polyDxMatrix` vanishes identically. -/
@[simp, grind =]
theorem polyDxMatrix_zero {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    polyDxMatrix 0 x = 0 := by
  ext i α
  simp [poly2dDx_def, Nat.eq_zero_of_le_zero (by simpa using α.apply_le 0)]

/-- For degree $l = 0$, `polyDyMatrix` vanishes identically. -/
@[simp, grind =]
theorem polyDyMatrix_zero {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    polyDyMatrix 0 x = 0 := by
  ext i α
  simp [poly2dDy_def, Nat.eq_zero_of_le_zero (by simpa using α.apply_le 1)]

/-- Exact evaluation of the 2D Gaussian HRBF interpolant with gradient weights `!₂[α i, β i]`. -/
theorem hrbfInterpolant_gaussian_2d_apply {l : ℕ} {ι : Type*} [Fintype ι] (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    hrbfInterpolant (gaussianProfile ε) x w (fun i ↦ !₂[α i, β i]) lam z =
      ∑ i, (w i * gaussianProfile ε ‖z - x i‖ + α i * gauss2dDx ε z (x i) +
          β i * gauss2dDy ε z (x i)) +
        ∑ a : MvPolynomial.PrincipalLattice 2 l, lam a * RadialBasis.euclideanMonomial 2 a.1 z := by
  rw [hrbfInterpolant_gaussian_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ⟪z - x i, (!₂[α i, β i] : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
      (ptX z - ptX (x i)) * α i + (ptY z - ptY (x i)) * β i by
      simp [PiLp.inner_apply, Fin.sum_univ_two]
      ring,
    gauss2dDx_def, gauss2dDy_def]
  ring

private lemma fderiv_hrbfInterpolant_gaussian_2d_coord {l : ℕ} {ι : Type*} [Fintype ι] (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    fderiv ℝ (hrbfInterpolant (gaussianProfile ε) x w (fun i ↦ !₂[α i, β i]) lam) z
        (EuclideanSpace.single k 1) =
      ∑ i, (w i * fderiv ℝ (fun y ↦ gaussianProfile ε ‖y - x i‖) z (EuclideanSpace.single k 1) +
          α i * fderiv ℝ (fun y ↦ gauss2dDx ε y (x i)) z (EuclideanSpace.single k 1) +
          β i * fderiv ℝ (fun y ↦ gauss2dDy ε y (x i)) z (EuclideanSpace.single k 1)) +
        ∑ a : MvPolynomial.PrincipalLattice 2 l,
          lam a * fderiv ℝ (RadialBasis.euclideanMonomial 2 a.1) z (EuclideanSpace.single k 1) := by
  rw [show hrbfInterpolant (gaussianProfile ε) x w (fun i ↦ !₂[α i, β i]) lam = fun y ↦ ∑ i,
      (w i * gaussianProfile ε ‖y - x i‖ + α i * gauss2dDx ε y (x i) +
        β i * gauss2dDy ε y (x i)) + ∑ a : MvPolynomial.PrincipalLattice 2 l,
      lam a * RadialBasis.euclideanMonomial 2 a.1 y from
      funext (hrbfInterpolant_gaussian_2d_apply ε x w α β lam)]
  have h1 := fun i ↦ (hasFDerivAt_gaussianProfile_norm ε (x i) z).differentiableAt
  have h2 := fun i ↦ (hasFDerivAt_gauss2dDx ε (x i) z).differentiableAt
  have h3 := fun i ↦ (hasFDerivAt_gauss2dDy ε (x i) z).differentiableAt
  have hR := fun i ↦ (((h1 i).const_mul (w i)).fun_add ((h2 i).const_mul (α i))).fun_add
    ((h3 i).const_mul (β i))
  have hP := fun a : MvPolynomial.PrincipalLattice 2 l ↦
    (hasFDerivAt_euclideanMonomial_two a.1 z).differentiableAt.const_mul (lam a)
  rw [fderiv_fun_add (DifferentiableAt.fun_sum fun i _ ↦ hR i)
      (DifferentiableAt.fun_sum fun a _ ↦ hP a), add_apply,
    fderiv_fun_sum fun i _ ↦ hR i, fderiv_fun_sum fun a _ ↦ hP a, sum_apply, sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_fun_add (((h1 i).const_mul _).fun_add ((h2 i).const_mul _)) ((h3 i).const_mul _),
      add_apply, fderiv_fun_add ((h1 i).const_mul _) ((h2 i).const_mul _), add_apply,
      fderiv_const_mul (h1 i), fderiv_const_mul (h2 i), fderiv_const_mul (h3 i),
      smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fderiv_const_mul (hasFDerivAt_euclideanMonomial_two a.1 z).differentiableAt,
      smul_apply, smul_eq_mul]

/-- Exact $x$-partial derivative of the 2D Gaussian HRBF interpolant. -/
theorem fderiv_hrbfInterpolant_gaussian_2d_coordX {l : ℕ} {ι : Type*} [Fintype ι] (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (hrbfInterpolant (gaussianProfile ε) x w (fun i ↦ !₂[α i, β i]) lam) z
        (EuclideanSpace.single 0 1) =
      ∑ i, (w i * gauss2dDx ε z (x i) + α i * gauss2dDxx ε z (x i) +
          β i * gauss2dDxy ε z (x i)) +
        ∑ a : MvPolynomial.PrincipalLattice 2 l, lam a * poly2dDx a.1 z := by
  simp_rw [fderiv_hrbfInterpolant_gaussian_2d_coord, fderiv_gaussianProfile_norm_coordX,
    fderiv_gauss2dDx_coordX, fderiv_gauss2dDy_coordX, fderiv_euclideanMonomial_two_coordX]

/-- Exact $y$-partial derivative of the 2D Gaussian HRBF interpolant. -/
theorem fderiv_hrbfInterpolant_gaussian_2d_coordY {l : ℕ} {ι : Type*} [Fintype ι] (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (hrbfInterpolant (gaussianProfile ε) x w (fun i ↦ !₂[α i, β i]) lam) z
        (EuclideanSpace.single 1 1) =
      ∑ i, (w i * gauss2dDy ε z (x i) + α i * gauss2dDxy ε z (x i) +
          β i * gauss2dDyy ε z (x i)) +
        ∑ a : MvPolynomial.PrincipalLattice 2 l, lam a * poly2dDy a.1 z := by
  simp_rw [fderiv_hrbfInterpolant_gaussian_2d_coord, fderiv_gaussianProfile_norm_coordY,
    fderiv_gauss2dDx_coordY, fderiv_gauss2dDy_coordY, fderiv_euclideanMonomial_two_coordY]

/-- The 2D Gaussian kernel matrix $A_{p,i} = \phi_\varepsilon(\|x_p - x_i\|)$. -/
noncomputable def gauss2dAMatrix {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ι ι ℝ :=
  rbfMatrix (gaussianProfile ε) x

/-- Definitional formula for `gauss2dAMatrix`. -/
theorem gauss2dAMatrix_def {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    gauss2dAMatrix ε x = rbfMatrix (gaussianProfile ε) x := rfl

/-- Entry formula for `gauss2dAMatrix`. -/
@[simp, grind =]
theorem gauss2dAMatrix_apply {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    gauss2dAMatrix ε x p i = gaussianProfile ε ‖x p - x i‖ := by
  rw [gauss2dAMatrix_def, rbfMatrix_apply]

/-- The 2D Gaussian $x$-derivative matrix. -/
noncomputable def gauss2dAxMatrix {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ gauss2dDx ε (x p) (x i)

/-- Definitional formula for `gauss2dAxMatrix`. -/
theorem gauss2dAxMatrix_def {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    gauss2dAxMatrix ε x = Matrix.of fun p i ↦ gauss2dDx ε (x p) (x i) := rfl

/-- Entry formula for `gauss2dAxMatrix`. -/
@[simp, grind =]
theorem gauss2dAxMatrix_apply {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    gauss2dAxMatrix ε x p i = gauss2dDx ε (x p) (x i) := rfl

/-- The 2D Gaussian $y$-derivative matrix. -/
noncomputable def gauss2dAyMatrix {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ gauss2dDy ε (x p) (x i)

/-- Definitional formula for `gauss2dAyMatrix`. -/
theorem gauss2dAyMatrix_def {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    gauss2dAyMatrix ε x = Matrix.of fun p i ↦ gauss2dDy ε (x p) (x i) := rfl

/-- Entry formula for `gauss2dAyMatrix`. -/
@[simp, grind =]
theorem gauss2dAyMatrix_apply {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    gauss2dAyMatrix ε x p i = gauss2dDy ε (x p) (x i) := rfl

/-- The 2D Gaussian $xx$-derivative matrix. -/
noncomputable def gauss2dAxxMatrix {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ gauss2dDxx ε (x p) (x i)

/-- Definitional formula for `gauss2dAxxMatrix`. -/
theorem gauss2dAxxMatrix_def {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    gauss2dAxxMatrix ε x = Matrix.of fun p i ↦ gauss2dDxx ε (x p) (x i) := rfl

/-- Entry formula for `gauss2dAxxMatrix`. -/
@[simp, grind =]
theorem gauss2dAxxMatrix_apply {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    gauss2dAxxMatrix ε x p i = gauss2dDxx ε (x p) (x i) := rfl

/-- The 2D Gaussian $xy$-derivative matrix. -/
noncomputable def gauss2dAxyMatrix {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ gauss2dDxy ε (x p) (x i)

/-- Definitional formula for `gauss2dAxyMatrix`. -/
theorem gauss2dAxyMatrix_def {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    gauss2dAxyMatrix ε x = Matrix.of fun p i ↦ gauss2dDxy ε (x p) (x i) := rfl

/-- Entry formula for `gauss2dAxyMatrix`. -/
@[simp, grind =]
theorem gauss2dAxyMatrix_apply {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    gauss2dAxyMatrix ε x p i = gauss2dDxy ε (x p) (x i) := rfl

/-- The 2D Gaussian $yy$-derivative matrix. -/
noncomputable def gauss2dAyyMatrix {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ gauss2dDyy ε (x p) (x i)

/-- Definitional formula for `gauss2dAyyMatrix`. -/
theorem gauss2dAyyMatrix_def {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    gauss2dAyyMatrix ε x = Matrix.of fun p i ↦ gauss2dDyy ε (x p) (x i) := rfl

/-- Entry formula for `gauss2dAyyMatrix`. -/
@[simp, grind =]
theorem gauss2dAyyMatrix_apply {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    gauss2dAyyMatrix ε x p i = gauss2dDyy ε (x p) (x i) := rfl

/-- Vertical polynomial block $[P; P_x; P_y]$ for 2D Hermite interpolation of degree `l`. -/
def hrbf2dPolyCol (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix (ι ⊕ ι ⊕ ι) (MvPolynomial.PrincipalLattice 2 l) ℝ :=
  Matrix.fromRows (RadialBasis.polyEvalMatrix 2 l x)
    (Matrix.fromRows (polyDxMatrix l x) (polyDyMatrix l x))

/-- Definitional formula for `hrbf2dPolyCol`. -/
theorem hrbf2dPolyCol_def (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2)) :
    hrbf2dPolyCol l x =
      Matrix.fromRows (RadialBasis.polyEvalMatrix 2 l x)
        (Matrix.fromRows (polyDxMatrix l x) (polyDyMatrix l x)) := rfl

/-- Top block entry of `hrbf2dPolyCol`. -/
@[simp, grind =]
theorem hrbf2dPolyCol_inl (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (i : ι) (α : MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dPolyCol l x (Sum.inl i) α = RadialBasis.euclideanMonomial 2 α.1 (x i) := by
  simp [hrbf2dPolyCol_def]

/-- Middle block entry of `hrbf2dPolyCol`. -/
@[simp, grind =]
theorem hrbf2dPolyCol_inr_inl (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (i : ι) (α : MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dPolyCol l x (Sum.inr (Sum.inl i)) α = poly2dDx α.1 (x i) := by
  simp [hrbf2dPolyCol_def]

/-- Bottom block entry of `hrbf2dPolyCol`. -/
@[simp, grind =]
theorem hrbf2dPolyCol_inr_inr (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (i : ι) (α : MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dPolyCol l x (Sum.inr (Sum.inr i)) α = poly2dDy α.1 (x i) := by
  simp [hrbf2dPolyCol_def]

/-- For degree $l = 0$, the $x$-derivative block of `hrbf2dPolyCol` vanishes. -/
theorem hrbf2dPolyCol_zero_inr_inl {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (i : ι) (α : MvPolynomial.PrincipalLattice 2 0) :
    hrbf2dPolyCol 0 x (Sum.inr (Sum.inl i)) α = 0 := by
  have h0 : α.1 0 = 0 := Nat.eq_zero_of_le_zero (by simpa using α.apply_le 0)
  simp [poly2dDx_def, h0]

/-- For degree $l = 0$, the $y$-derivative block of `hrbf2dPolyCol` vanishes. -/
theorem hrbf2dPolyCol_zero_inr_inr {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (i : ι) (α : MvPolynomial.PrincipalLattice 2 0) :
    hrbf2dPolyCol 0 x (Sum.inr (Sum.inr i)) α = 0 := by
  have h1 : α.1 1 = 0 := Nat.eq_zero_of_le_zero (by simpa using α.apply_le 1)
  simp [poly2dDy_def, h1]

/-- Block action of `hrbf2dPolyCol l x` on a polynomial multiplier vector `lam`. -/
theorem hrbf2dPolyCol_mulVec (l : ℕ) {ι : Type*} (x : ι → EuclideanSpace ℝ (Fin 2))
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) :
    hrbf2dPolyCol l x *ᵥ lam =
      Sum.elim (RadialBasis.polyEvalMatrix 2 l x *ᵥ lam)
        (Sum.elim (polyDxMatrix l x *ᵥ lam) (polyDyMatrix l x *ᵥ lam)) := by
  ext r
  rcases r with i | (i | i) <;> rfl

/-- Block action of `(hrbf2dPolyCol l x)ᵀ` on `Sum.elim w (Sum.elim α β)`. -/
theorem hrbf2dPolyCol_transpose_mulVec (l : ℕ) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ) :
    (hrbf2dPolyCol l x)ᵀ *ᵥ Sum.elim w (Sum.elim α β) =
      (RadialBasis.polyEvalMatrix 2 l x)ᵀ *ᵥ w + (polyDxMatrix l x)ᵀ *ᵥ α +
        (polyDyMatrix l x)ᵀ *ᵥ β := by
  ext a
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]

/-- Upper-left $3 \times 3$ block of the corrected 2D Gaussian HRBF linear system. -/
noncomputable def hrbf2dGaussianGramMatrix {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) : Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (gauss2dAMatrix ε x)
    (Matrix.fromCols (gauss2dAxMatrix ε x) (gauss2dAyMatrix ε x))
    (Matrix.fromRows (gauss2dAxMatrix ε x) (gauss2dAyMatrix ε x))
    (Matrix.fromBlocks (gauss2dAxxMatrix ε x) (gauss2dAxyMatrix ε x)
      (gauss2dAxyMatrix ε x) (gauss2dAyyMatrix ε x))

/-- Definitional formula for `hrbf2dGaussianGramMatrix`. -/
theorem hrbf2dGaussianGramMatrix_def {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    hrbf2dGaussianGramMatrix ε x =
      Matrix.fromBlocks (gauss2dAMatrix ε x)
        (Matrix.fromCols (gauss2dAxMatrix ε x) (gauss2dAyMatrix ε x))
        (Matrix.fromRows (gauss2dAxMatrix ε x) (gauss2dAyMatrix ε x))
        (Matrix.fromBlocks (gauss2dAxxMatrix ε x) (gauss2dAxyMatrix ε x)
          (gauss2dAxyMatrix ε x) (gauss2dAyyMatrix ε x)) := rfl

/-- Entry `(Sum.inl p, Sum.inl i)` of `hrbf2dGaussianGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianGramMatrix_inl_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianGramMatrix ε x (Sum.inl p) (Sum.inl i) =
      gaussianProfile ε ‖x p - x i‖ := by
  simp [hrbf2dGaussianGramMatrix_def]

/-- Entry `(Sum.inl p, Sum.inr (Sum.inl i))` of `hrbf2dGaussianGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianGramMatrix_inl_inr_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianGramMatrix ε x (Sum.inl p) (Sum.inr (Sum.inl i)) =
      gauss2dDx ε (x p) (x i) := by
  simp [hrbf2dGaussianGramMatrix_def]

/-- Entry `(Sum.inl p, Sum.inr (Sum.inr i))` of `hrbf2dGaussianGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianGramMatrix_inl_inr_inr {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianGramMatrix ε x (Sum.inl p) (Sum.inr (Sum.inr i)) =
      gauss2dDy ε (x p) (x i) := by
  simp [hrbf2dGaussianGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inl p), Sum.inl i)` of `hrbf2dGaussianGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianGramMatrix_inr_inl_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianGramMatrix ε x (Sum.inr (Sum.inl p)) (Sum.inl i) =
      gauss2dDx ε (x p) (x i) := by
  simp [hrbf2dGaussianGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inl p), Sum.inr (Sum.inl i))` of `hrbf2dGaussianGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianGramMatrix_inr_inl_inr_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianGramMatrix ε x (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl i)) =
      gauss2dDxx ε (x p) (x i) := by
  simp [hrbf2dGaussianGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inl p), Sum.inr (Sum.inr i))` of `hrbf2dGaussianGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianGramMatrix_inr_inl_inr_inr {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianGramMatrix ε x (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr i)) =
      gauss2dDxy ε (x p) (x i) := by
  simp [hrbf2dGaussianGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inr p), Sum.inl i)` of `hrbf2dGaussianGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianGramMatrix_inr_inr_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianGramMatrix ε x (Sum.inr (Sum.inr p)) (Sum.inl i) =
      gauss2dDy ε (x p) (x i) := by
  simp [hrbf2dGaussianGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inr p), Sum.inr (Sum.inl i))` of `hrbf2dGaussianGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianGramMatrix_inr_inr_inr_inl {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianGramMatrix ε x (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inl i)) =
      gauss2dDxy ε (x p) (x i) := by
  simp [hrbf2dGaussianGramMatrix_def]

/-- Entry `(Sum.inr (Sum.inr p), Sum.inr (Sum.inr i))` of `hrbf2dGaussianGramMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianGramMatrix_inr_inr_inr_inr {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dGaussianGramMatrix ε x (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inr i)) =
      gauss2dDyy ε (x p) (x i) := by
  simp [hrbf2dGaussianGramMatrix_def]

/-- Block action of `hrbf2dGaussianGramMatrix ε x` on `Sum.elim w (Sum.elim α β)`. -/
theorem hrbf2dGaussianGramMatrix_mulVec {ι : Type*} [Fintype ι] (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ) :
    hrbf2dGaussianGramMatrix ε x *ᵥ Sum.elim w (Sum.elim α β) =
      Sum.elim
        (gauss2dAMatrix ε x *ᵥ w + gauss2dAxMatrix ε x *ᵥ α + gauss2dAyMatrix ε x *ᵥ β)
        (Sum.elim
          (gauss2dAxMatrix ε x *ᵥ w + gauss2dAxxMatrix ε x *ᵥ α + gauss2dAxyMatrix ε x *ᵥ β)
          (gauss2dAyMatrix ε x *ᵥ w + gauss2dAxyMatrix ε x *ᵥ α + gauss2dAyyMatrix ε x *ᵥ β)) := by
  ext r
  rcases r with p | (p | p) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]

/-- The 2D Gaussian HRBF linear system matrix with `(2,3)` block corrected to `A_{xy}`. -/
noncomputable def hrbf2dGaussianMatrix (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l)
      ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l) ℝ :=
  Matrix.fromBlocks (hrbf2dGaussianGramMatrix ε x) (hrbf2dPolyCol l x) (hrbf2dPolyCol l x)ᵀ 0

/-- Definitional formula for `hrbf2dGaussianMatrix`. -/
theorem hrbf2dGaussianMatrix_def (l : ℕ) {ι : Type*} (ε : ℝ) (x : ι → EuclideanSpace ℝ (Fin 2)) :
    hrbf2dGaussianMatrix l ε x =
      Matrix.fromBlocks (hrbf2dGaussianGramMatrix ε x)
        (hrbf2dPolyCol l x) (hrbf2dPolyCol l x)ᵀ 0 := rfl

/-- Top-left block entry of `hrbf2dGaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianMatrix_inl_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (a b : ι ⊕ ι ⊕ ι) :
    hrbf2dGaussianMatrix l ε x (Sum.inl a) (Sum.inl b) =
      hrbf2dGaussianGramMatrix ε x a b := by
  simp [hrbf2dGaussianMatrix_def]

/-- Top-right block entry of `hrbf2dGaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianMatrix_inl_inr (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (a : ι ⊕ ι ⊕ ι)
    (α : MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dGaussianMatrix l ε x (Sum.inl a) (Sum.inr α) = hrbf2dPolyCol l x a α := by
  simp [hrbf2dGaussianMatrix_def]

/-- Bottom-left block entry of `hrbf2dGaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianMatrix_inr_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (α : MvPolynomial.PrincipalLattice 2 l)
    (b : ι ⊕ ι ⊕ ι) :
    hrbf2dGaussianMatrix l ε x (Sum.inr α) (Sum.inl b) = hrbf2dPolyCol l x b α := by
  simp [hrbf2dGaussianMatrix_def]

/-- Bottom-right zero block entry of `hrbf2dGaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dGaussianMatrix_inr_inr (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (α β : MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dGaussianMatrix l ε x (Sum.inr α) (Sum.inr β) = 0 := by
  simp [hrbf2dGaussianMatrix_def]

/-- The literal 2D Gaussian HRBF matrix from the paper with `(2,3)` block `A_{yy}`. -/
noncomputable def hrbf2dLiteralEq7GaussianMatrix (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l)
      ((ι ⊕ ι ⊕ ι) ⊕ MvPolynomial.PrincipalLattice 2 l) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (gauss2dAMatrix ε x)
      (Matrix.fromCols (gauss2dAxMatrix ε x) (gauss2dAyMatrix ε x))
      (Matrix.fromRows (gauss2dAxMatrix ε x) (gauss2dAyMatrix ε x))
      (Matrix.fromBlocks (gauss2dAxxMatrix ε x) (gauss2dAyyMatrix ε x)
        (gauss2dAxyMatrix ε x) (gauss2dAyyMatrix ε x)))
    (hrbf2dPolyCol l x) (hrbf2dPolyCol l x)ᵀ 0

/-- Definitional formula for `hrbf2dLiteralEq7GaussianMatrix`. -/
theorem hrbf2dLiteralEq7GaussianMatrix_def (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) :
    hrbf2dLiteralEq7GaussianMatrix l ε x =
      Matrix.fromBlocks
        (Matrix.fromBlocks (gauss2dAMatrix ε x)
          (Matrix.fromCols (gauss2dAxMatrix ε x) (gauss2dAyMatrix ε x))
          (Matrix.fromRows (gauss2dAxMatrix ε x) (gauss2dAyMatrix ε x))
          (Matrix.fromBlocks (gauss2dAxxMatrix ε x) (gauss2dAyyMatrix ε x)
            (gauss2dAxyMatrix ε x) (gauss2dAyyMatrix ε x)))
        (hrbf2dPolyCol l x) (hrbf2dPolyCol l x)ᵀ 0 := rfl

/-- Block `(1,1)` entry of `hrbf2dLiteralEq7GaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inl_inl_inl_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dLiteralEq7GaussianMatrix l ε x (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inl i)) =
      gaussianProfile ε ‖x p - x i‖ := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Block `(1,2)` entry of `hrbf2dLiteralEq7GaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inl_inl_inl_inr_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dLiteralEq7GaussianMatrix l ε x (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inr (Sum.inl i))) =
      gauss2dDx ε (x p) (x i) := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Block `(1,3)` entry of `hrbf2dLiteralEq7GaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inl_inl_inl_inr_inr (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dLiteralEq7GaussianMatrix l ε x (Sum.inl (Sum.inl p)) (Sum.inl (Sum.inr (Sum.inr i))) =
      gauss2dDy ε (x p) (x i) := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Block `(2,1)` entry of `hrbf2dLiteralEq7GaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inl_inr_inl_inl_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dLiteralEq7GaussianMatrix l ε x (Sum.inl (Sum.inr (Sum.inl p))) (Sum.inl (Sum.inl i)) =
      gauss2dDx ε (x p) (x i) := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Block `(2,2)` entry of `hrbf2dLiteralEq7GaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inl_inr_inl_inl_inr_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dLiteralEq7GaussianMatrix l ε x
        (Sum.inl (Sum.inr (Sum.inl p))) (Sum.inl (Sum.inr (Sum.inl i))) =
      gauss2dDxx ε (x p) (x i) := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Block `(2,3)` entry of `hrbf2dLiteralEq7GaussianMatrix`, literally printed as `A_{yy}`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inl_inr_inl_inl_inr_inr (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dLiteralEq7GaussianMatrix l ε x
        (Sum.inl (Sum.inr (Sum.inl p))) (Sum.inl (Sum.inr (Sum.inr i))) =
      gauss2dDyy ε (x p) (x i) := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Block `(3,1)` entry of `hrbf2dLiteralEq7GaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inl_inr_inr_inl_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dLiteralEq7GaussianMatrix l ε x (Sum.inl (Sum.inr (Sum.inr p))) (Sum.inl (Sum.inl i)) =
      gauss2dDy ε (x p) (x i) := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Block `(3,2)` entry of `hrbf2dLiteralEq7GaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inl_inr_inr_inl_inr_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dLiteralEq7GaussianMatrix l ε x
        (Sum.inl (Sum.inr (Sum.inr p))) (Sum.inl (Sum.inr (Sum.inl i))) =
      gauss2dDxy ε (x p) (x i) := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Block `(3,3)` entry of `hrbf2dLiteralEq7GaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inl_inr_inr_inl_inr_inr (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (p i : ι) :
    hrbf2dLiteralEq7GaussianMatrix l ε x
        (Sum.inl (Sum.inr (Sum.inr p))) (Sum.inl (Sum.inr (Sum.inr i))) =
      gauss2dDyy ε (x p) (x i) := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Top-right polynomial block entry of `hrbf2dLiteralEq7GaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inl_inr (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (a : ι ⊕ ι ⊕ ι)
    (α : MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dLiteralEq7GaussianMatrix l ε x (Sum.inl a) (Sum.inr α) =
      hrbf2dPolyCol l x a α := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Bottom-left polynomial block entry of `hrbf2dLiteralEq7GaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inr_inl (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (α : MvPolynomial.PrincipalLattice 2 l)
    (b : ι ⊕ ι ⊕ ι) :
    hrbf2dLiteralEq7GaussianMatrix l ε x (Sum.inr α) (Sum.inl b) =
      hrbf2dPolyCol l x b α := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Bottom-right zero block entry of `hrbf2dLiteralEq7GaussianMatrix`. -/
@[simp, grind =]
theorem hrbf2dLiteralEq7GaussianMatrix_inr_inr (l : ℕ) {ι : Type*} (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (α β : MvPolynomial.PrincipalLattice 2 l) :
    hrbf2dLiteralEq7GaussianMatrix l ε x (Sum.inr α) (Sum.inr β) = 0 := by
  simp [hrbf2dLiteralEq7GaussianMatrix_def]

/-- Hermite polynomial orthogonality constraint $P^\top w + P_x^\top \alpha + P_y^\top \beta = 0$.
-/
def hrbfHermitePolyConstraint (l : ℕ) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ) : Prop :=
  ∀ a : MvPolynomial.PrincipalLattice 2 l,
    ∑ i, (w i * RadialBasis.euclideanMonomial 2 a.1 (x i) +
      α i * poly2dDx a.1 (x i) + β i * poly2dDy a.1 (x i)) = 0

/-- Definitional formula for `hrbfHermitePolyConstraint`. -/
theorem hrbfHermitePolyConstraint_def (l : ℕ) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β : ι → ℝ) :
    hrbfHermitePolyConstraint l x w α β =
      (∀ a : MvPolynomial.PrincipalLattice 2 l,
        ∑ i, (w i * RadialBasis.euclideanMonomial 2 a.1 (x i) +
          α i * poly2dDx a.1 (x i) + β i * poly2dDy a.1 (x i)) = 0) := rfl

/-- Characterization of `hrbfHermitePolyConstraint`. -/
@[simp, grind =]
theorem hrbfHermitePolyConstraint_iff (l : ℕ) {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin 2)} {w α β : ι → ℝ} :
    hrbfHermitePolyConstraint l x w α β ↔
      ∀ a : MvPolynomial.PrincipalLattice 2 l,
        ∑ i, (w i * RadialBasis.euclideanMonomial 2 a.1 (x i) +
          α i * poly2dDx a.1 (x i) + β i * poly2dDy a.1 (x i)) = 0 := Iff.rfl

private lemma mulVec_row3_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (M₁ M₂ M₃ : Matrix ι ι ℝ)
    (P : Matrix ι κ ℝ) (w α β : ι → ℝ) (lam : κ → ℝ) (p : ι) :
    (M₁ *ᵥ w + M₂ *ᵥ α + M₃ *ᵥ β + P *ᵥ lam) p =
      ∑ i, (w i * M₁ p i + α i * M₂ p i + β i * M₃ p i) + ∑ a, lam a * P p a := by
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **2D HRBF linear-system equivalence**. -/
theorem hrbf2dGaussianMatrix_mulVec_iff {l : ℕ} {ι : Type*} [Fintype ι] (ε : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (w α β f fx fy : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice 2 l → ℝ) :
    hrbf2dGaussianMatrix l ε x *ᵥ Sum.elim (Sum.elim w (Sum.elim α β)) lam =
        Sum.elim (Sum.elim f (Sum.elim fx fy)) 0 ↔
      (∀ p, hrbfInterpolant (gaussianProfile ε) x w (fun i ↦ !₂[α i, β i]) lam (x p) = f p) ∧
        (∀ p, fderiv ℝ (hrbfInterpolant (gaussianProfile ε) x w (fun i ↦ !₂[α i, β i]) lam)
            (x p) (EuclideanSpace.single 0 1) = fx p) ∧
        (∀ p, fderiv ℝ (hrbfInterpolant (gaussianProfile ε) x w (fun i ↦ !₂[α i, β i]) lam)
            (x p) (EuclideanSpace.single 1 1) = fy p) ∧
        hrbfHermitePolyConstraint l x w α β := by
  rw [hrbf2dGaussianMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    show (Sum.elim (Sum.elim w (Sum.elim α β)) lam) ∘ Sum.inl = Sum.elim w (Sum.elim α β) from rfl,
    show (Sum.elim (Sum.elim w (Sum.elim α β)) lam) ∘ Sum.inr = lam from rfl,
    hrbf2dGaussianGramMatrix_mulVec, hrbf2dPolyCol_mulVec, hrbf2dPolyCol_transpose_mulVec]
  have h1 (p) : (gauss2dAMatrix ε x *ᵥ w + gauss2dAxMatrix ε x *ᵥ α + gauss2dAyMatrix ε x *ᵥ β +
      RadialBasis.polyEvalMatrix 2 l x *ᵥ lam) p =
      hrbfInterpolant (gaussianProfile ε) x w (fun i ↦ !₂[α i, β i]) lam (x p) := by
    rw [mulVec_row3_sum, hrbfInterpolant_gaussian_2d_apply]
    simp
  have h2 (p) : (gauss2dAxMatrix ε x *ᵥ w + gauss2dAxxMatrix ε x *ᵥ α +
      gauss2dAxyMatrix ε x *ᵥ β + polyDxMatrix l x *ᵥ lam) p =
      fderiv ℝ (hrbfInterpolant (gaussianProfile ε) x w (fun i ↦ !₂[α i, β i]) lam)
        (x p) (EuclideanSpace.single 0 1) := by
    rw [mulVec_row3_sum, fderiv_hrbfInterpolant_gaussian_2d_coordX]
    simp
  have h3 (p) : (gauss2dAyMatrix ε x *ᵥ w + gauss2dAxyMatrix ε x *ᵥ α +
      gauss2dAyyMatrix ε x *ᵥ β + polyDyMatrix l x *ᵥ lam) p =
      fderiv ℝ (hrbfInterpolant (gaussianProfile ε) x w (fun i ↦ !₂[α i, β i]) lam)
        (x p) (EuclideanSpace.single 1 1) := by
    rw [mulVec_row3_sum, fderiv_hrbfInterpolant_gaussian_2d_coordY]
    simp
  have h4 : (∀ a, ((RadialBasis.polyEvalMatrix 2 l x)ᵀ *ᵥ w + (polyDxMatrix l x)ᵀ *ᵥ α +
      (polyDyMatrix l x)ᵀ *ᵥ β) a = 0) ↔ hrbfHermitePolyConstraint l x w α β := by
    rw [hrbfHermitePolyConstraint_iff]
    refine forall_congr' fun a ↦ ?_
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      RadialBasis.polyEvalMatrix_apply, polyDxMatrix_apply, polyDyMatrix_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Eq.congr_left (Finset.sum_congr rfl fun _ _ ↦ by ring)
  constructor
  · intro heq
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun p ↦ by simpa [← h1 p] using congrFun heq (Sum.inl (Sum.inl p))
    · exact fun p ↦ by simpa [← h2 p] using congrFun heq (Sum.inl (Sum.inr (Sum.inl p)))
    · exact fun p ↦ by simpa [← h3 p] using congrFun heq (Sum.inl (Sum.inr (Sum.inr p)))
    · exact h4.mp fun a ↦ by simpa using congrFun heq (Sum.inr a)
  · rintro ⟨hf, hfx, hfy, hcon⟩
    ext k
    rcases k with (p | (p | p)) | a
    · exact (h1 p).trans (hf p)
    · exact (h2 p).trans (hfx p)
    · exact (h3 p).trans (hfy p)
    · simpa using h4.mpr hcon a

/-- **Discrepancy of the literal `(2,3)` block**: at $\varepsilon = 1$, $x_0 = (0,0)$,
$x_1 = (1,1)$, $l = 0$, entry `(0,1)` of the `(2,3)` block is $2 e^{-2}$ instead of $4 e^{-2}$.
-/
theorem hrbf2dLiteralEq7_ne_hrbf2dGaussian :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 1]]
    let r : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ⊕ MvPolynomial.PrincipalLattice 2 0 :=
      Sum.inl (Sum.inr (Sum.inl 0))
    let c : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ⊕ MvPolynomial.PrincipalLattice 2 0 :=
      Sum.inl (Sum.inr (Sum.inr 1))
    let β : Fin 2 → ℝ := ![0, 1]
    let v : (Fin 2 ⊕ Fin 2 ⊕ Fin 2) ⊕ MvPolynomial.PrincipalLattice 2 0 → ℝ :=
      Sum.elim (Sum.elim 0 (Sum.elim 0 β)) 0
    hrbf2dLiteralEq7GaussianMatrix 0 1 x r c ≠ hrbf2dGaussianMatrix 0 1 x r c ∧
      (hrbf2dLiteralEq7GaussianMatrix 0 1 x *ᵥ v) r ≠
        fderiv ℝ (hrbfInterpolant (gaussianProfile 1) x 0 (fun i ↦ !₂[0, β i])
            (0 : MvPolynomial.PrincipalLattice 2 0 → ℝ)) (x 0) (EuclideanSpace.single 0 1) := by
  intro x r c β v
  have hphi : gaussianProfile 1 ‖x 0 - x 1‖ = Real.exp (-2) := by
    rw [gaussianProfile_def]
    congr 1
    rw [one_mul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [x]
    norm_num
  have hdyy : gauss2dDyy 1 (x 0) (x 1) = 2 * Real.exp (-2) := by
    rw [gauss2dDyy_def, hphi]
    simp [x, ptY_def]
    norm_num
  have hdxy : gauss2dDxy 1 (x 0) (x 1) = 4 * Real.exp (-2) := by
    rw [gauss2dDxy_def, hphi]
    simp [x, ptX_def, ptY_def]
  refine ⟨by simp [r, c, hdyy, hdxy], ?_⟩
  rw [show (hrbf2dLiteralEq7GaussianMatrix 0 1 x *ᵥ v) r = 2 * Real.exp (-2) by
      simp [r, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, β, hdyy],
    show fderiv ℝ (hrbfInterpolant (gaussianProfile 1) x 0 (fun i ↦ !₂[0, β i])
        (0 : MvPolynomial.PrincipalLattice 2 0 → ℝ)) (x 0) (EuclideanSpace.single 0 1) =
        4 * Real.exp (-2) by
      rw [fderiv_hrbfInterpolant_gaussian_2d_coordX]
      simp [Fin.sum_univ_two, β, hdxy]]
  linarith [Real.exp_pos (-2)]

end TwoDimDerivatives

end Papers.arxiv_2503_05752
