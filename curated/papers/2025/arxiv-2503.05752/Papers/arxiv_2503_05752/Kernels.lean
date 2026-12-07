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

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Standard, Polynomial-Augmented, and Modified 1D RBF Kernels

This module formalizes the radial basis function (RBF) kernels, standard and polynomial-augmented
RBF interpolation systems, and 1D monomial-scaled Gaussian kernel analysis from Sections 2, 2.1,
3, and 3.1 of Fashamiha and Salac, *A Modified Hermite Radial Basis Function for Accurate
Interpolation* (arXiv:2503.05752):

1. **Radial basis function profiles (Table 1)**: Gaussian, odd and logarithmic polyharmonic
   splines, multiquadric, inverse multiquadric, inverse quadric, and Bessel profiles, together with
   bridges to `PaperLib`'s `RadialBasis` profiles and kernels.
2. **Standard RBF interpolation (Section 2)**: `rbfInterpolant`, the symmetric collocation matrix
   `rbfMatrix`, nodal linear-system equivalence, positive definiteness and invertibility of the
   Gaussian collocation matrix at distinct nodes, and unique solvability.
3. **Polynomial-augmented RBF interpolation (Section 2.1)**: polynomial basis dimension
   `polyBasisDim`, augmented interpolant `polyAugRbfInterpolant`, orthogonality constraint
   `polyAugConstraint` (both on monomials and the full degree-`l` polynomial subspace), symmetric
   saddle-point block matrix `polyAugSaddleMatrix`, and unique solvability / invertibility for
   Gaussian kernels on unisolvent node sets via `Matrix.existsUnique_cpdSaddlePoint`.
4. **1D Gaussian and monomial-scaled modified Gaussian kernels (Sections 3 and 3.1)**:
   `gaussian1d`, `modifiedGaussian1d`, reflection symmetries, even-degree nonnegativity, exact
   first derivative, peak radius `peakRadius`, peak amplitude `peakAmplitude`, strict monotonicity
   and anti-monotonicity around the peak, global peak maximum, outward peak-radius shift, unit
   shape-parameter peak-amplitude growth, and concrete interval bounds at $n = 8$ and $n = 10$.

## Main declarations

* Table 1 profiles: `gaussianProfile`, `phsOddProfile`, `phsLogProfile`, `multiquadricProfile`,
  `invMultiquadricProfile`, `invQuadricProfile`, `besselProfile`.
* Section 2 interpolation: `rbfInterpolant`, `rbfMatrix`, `rbfInterpolant_nodes_eq_iff`,
  `posDef_rbfMatrix_gaussian`, `isUnit_rbfMatrix_gaussian`, `existsUnique_rbfInterpolant_gaussian`.
* Section 2.1 polynomial augmentation: `polyBasisDim`, `polyBasisDim_eq_finrank`,
  `polyBasisDim_eq_card`, `polyAugRbfInterpolant`, `polyAugConstraint`,
  `polyAugConstraint_iff_forall_mem`, `polyAugSaddleMatrix`, `polyAugSaddleMatrix_mulVec_iff`,
  `existsUnique_polyAugSaddlePoint_gaussian`, `isUnit_polyAugSaddleMatrix_gaussian`.
* Sections 3 and 3.1 1D analysis: `gaussian1d`, `modifiedGaussian1d`,
  `hasDerivAt_modifiedGaussian1d`, `peakRadius`, `peakAmplitude`,
  `strictMonoOn_modifiedGaussian1d_Icc`, `strictAntiOn_modifiedGaussian1d_Ici`,
  `modifiedGaussian1d_at_peak`, `modifiedGaussian1d_le_peak`, `peakRadius_strictMono`,
  `peakAmplitude_unit_strictMono`, `peakAmplitude_eight_unit_bounds`,
  `peakAmplitude_ten_unit_bounds`.

## Source correspondence

`ANM.tex`:
* Table 1: `gaussianProfile`, `phsOddProfile`, `phsLogProfile`,
  `multiquadricProfile`, `invMultiquadricProfile`, `invQuadricProfile`, `besselProfile`.
* Section 2: `rbfInterpolant`, `rbfMatrix`,
  `rbfInterpolant_nodes_eq_iff`, `posDef_rbfMatrix_gaussian`, `isUnit_rbfMatrix_gaussian`,
  `existsUnique_rbfInterpolant_gaussian`.
* Section 2.1:
  `polyBasisDim`, `polyAugRbfInterpolant`, `polyAugConstraint`, `polyAugSaddleMatrix`,
  `polyAugSaddleMatrix_mulVec_iff`, `existsUnique_polyAugSaddlePoint_gaussian`,
  `isUnit_polyAugSaddleMatrix_gaussian`.
* Sections 3 and 3.1: `gaussian1d`,
  `modifiedGaussian1d`, `hasDerivAt_modifiedGaussian1d`, `peakRadius`, `peakAmplitude`,
  `strictMonoOn_modifiedGaussian1d_Icc`, `strictAntiOn_modifiedGaussian1d_Ici`,
  `modifiedGaussian1d_at_peak`, `modifiedGaussian1d_le_peak`, `peakRadius_strictMono`,
  `peakAmplitude_unit_strictMono`, `peakAmplitude_eight_unit_bounds`,
  `peakAmplitude_ten_unit_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped Matrix

namespace Papers.arxiv_2503_05752

/-! ### 1. Radial Basis Function Profiles (Table 1) -/

section Profiles

/-- The Gaussian (GA) radial basis profile $\phi(r) = e^{-(\varepsilon r)^2}$ with shape
parameter $\varepsilon \in \mathbb{R}$. -/
noncomputable def gaussianProfile (ε r : ℝ) : ℝ :=
  Real.exp (-(ε * r) ^ 2)

/-- Definitional formula for `gaussianProfile`. -/
theorem gaussianProfile_def (ε r : ℝ) :
    gaussianProfile ε r = Real.exp (-(ε * r) ^ 2) := rfl

/-- Evaluation of `gaussianProfile` at $r = 0$. -/
@[simp, grind =]
theorem gaussianProfile_zero_right (ε : ℝ) : gaussianProfile ε 0 = 1 := by
  simp [gaussianProfile_def]

/-- Evaluation of `gaussianProfile` at shape parameter $\varepsilon = 0$. -/
@[simp, grind =]
theorem gaussianProfile_zero_left (r : ℝ) : gaussianProfile 0 r = 1 := by
  simp [gaussianProfile_def]

/-- Symmetry of `gaussianProfile` in the radial distance $r$. -/
@[simp, grind =]
theorem gaussianProfile_neg_right (ε r : ℝ) :
    gaussianProfile ε (-r) = gaussianProfile ε r := by
  simp [gaussianProfile_def]

/-- Symmetry of `gaussianProfile` in the shape parameter $\varepsilon$. -/
@[simp, grind =]
theorem gaussianProfile_neg_left (ε r : ℝ) :
    gaussianProfile (-ε) r = gaussianProfile ε r := by
  simp [gaussianProfile_def]

/-- Strict positivity of `gaussianProfile`. -/
theorem gaussianProfile_pos (ε r : ℝ) : 0 < gaussianProfile ε r :=
  Real.exp_pos _

/-- Upper bound `gaussianProfile ε r ≤ 1`. -/
theorem gaussianProfile_le_one (ε r : ℝ) : gaussianProfile ε r ≤ 1 := by
  rw [gaussianProfile_def, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- Identification of the Euclidean distance evaluation `gaussianProfile ε ‖x - y‖` with
`RadialBasis.gaussianKernel (ε ^ 2) x y`. -/
theorem gaussianProfile_norm_eq_gaussianKernel {E : Type*} [SeminormedAddCommGroup E]
    (ε : ℝ) (x y : E) :
    gaussianProfile ε ‖x - y‖ = RadialBasis.gaussianKernel (ε ^ 2) x y := by
  rw [gaussianProfile_def, RadialBasis.gaussianKernel_def]
  congr 1
  ring

/-- The odd-degree polyharmonic spline (PHS) radial profile $\phi(r) = r^{2k - 1}$. -/
def phsOddProfile (k : ℕ) (r : ℝ) : ℝ :=
  r ^ (2 * k - 1)

/-- Definitional formula for `phsOddProfile`. -/
theorem phsOddProfile_def (k : ℕ) (r : ℝ) : phsOddProfile k r = r ^ (2 * k - 1) := rfl

/-- Evaluation of `phsOddProfile` at $k = 1$: $\phi(r) = r$. -/
@[simp, grind =]
theorem phsOddProfile_one (r : ℝ) : phsOddProfile 1 r = r := by
  simp [phsOddProfile_def]

/-- Vanishing of `phsOddProfile` at $r = 0$ for every $k \ge 1$. -/
@[simp, grind =]
theorem phsOddProfile_zero_right {k : ℕ} (hk : 1 ≤ k) : phsOddProfile k 0 = 0 := by
  rw [phsOddProfile_def, zero_pow (by omega)]

/-- Identification of `phsOddProfile k r` ($k \ge 1$) with
`RadialBasis.polyharmonicProfile (2 * k - 1) r`. -/
theorem phsOddProfile_eq_polyharmonicProfile {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    phsOddProfile k r = RadialBasis.polyharmonicProfile (2 * k - 1) r := by
  have hodd : Odd (2 * k - 1) := by
    refine ⟨k - 1, ?_⟩
    omega
  rw [phsOddProfile_def, RadialBasis.polyharmonicProfile_of_odd hodd]

/-- The logarithmic polyharmonic spline (PHS) radial profile $\phi(r) = r^{2k} \log r$. -/
noncomputable def phsLogProfile (k : ℕ) (r : ℝ) : ℝ :=
  r ^ (2 * k) * Real.log r

/-- Definitional formula for `phsLogProfile`. -/
theorem phsLogProfile_def (k : ℕ) (r : ℝ) :
    phsLogProfile k r = r ^ (2 * k) * Real.log r := rfl

/-- Vanishing of `phsLogProfile` at $r = 0$ for every $k \ge 1$. -/
@[simp, grind =]
theorem phsLogProfile_zero_right {k : ℕ} (hk : 1 ≤ k) : phsLogProfile k 0 = 0 := by
  rw [phsLogProfile_def, zero_pow (by omega), zero_mul]

/-- Identification of `phsLogProfile k r` with `RadialBasis.polyharmonicProfile (2 * k) r`. -/
theorem phsLogProfile_eq_polyharmonicProfile (k : ℕ) (r : ℝ) :
    phsLogProfile k r = RadialBasis.polyharmonicProfile (2 * k) r := by
  rw [phsLogProfile_def, RadialBasis.polyharmonicProfile_of_even (even_two_mul k)]

/-- The multiquadric (MQ) radial profile $\phi(r) = \sqrt{1 + (\varepsilon r)^2}$. -/
noncomputable def multiquadricProfile (ε r : ℝ) : ℝ :=
  Real.sqrt (1 + (ε * r) ^ 2)

/-- Definitional formula for `multiquadricProfile`. -/
theorem multiquadricProfile_def (ε r : ℝ) :
    multiquadricProfile ε r = Real.sqrt (1 + (ε * r) ^ 2) := rfl

/-- Evaluation of `multiquadricProfile` at $r = 0$. -/
@[simp, grind =]
theorem multiquadricProfile_zero_right (ε : ℝ) : multiquadricProfile ε 0 = 1 := by
  simp [multiquadricProfile_def]

/-- Evaluation of `multiquadricProfile` at $\varepsilon = 0$. -/
@[simp, grind =]
theorem multiquadricProfile_zero_left (r : ℝ) : multiquadricProfile 0 r = 1 := by
  simp [multiquadricProfile_def]

/-- Symmetry of `multiquadricProfile` in $r$. -/
@[simp, grind =]
theorem multiquadricProfile_neg_right (ε r : ℝ) :
    multiquadricProfile ε (-r) = multiquadricProfile ε r := by
  simp [multiquadricProfile_def]

/-- Symmetry of `multiquadricProfile` in $\varepsilon$. -/
@[simp, grind =]
theorem multiquadricProfile_neg_left (ε r : ℝ) :
    multiquadricProfile (-ε) r = multiquadricProfile ε r := by
  simp [multiquadricProfile_def]

/-- Lower bound `1 ≤ multiquadricProfile ε r`. -/
theorem one_le_multiquadricProfile (ε r : ℝ) : 1 ≤ multiquadricProfile ε r := by
  rw [multiquadricProfile_def]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg (ε * r)])

/-- Strict positivity of `multiquadricProfile`. -/
theorem multiquadricProfile_pos (ε r : ℝ) : 0 < multiquadricProfile ε r :=
  lt_of_lt_of_le zero_lt_one (one_le_multiquadricProfile ε r)

/-- Bridge between `multiquadricProfile` and `RadialBasis.unnormalizedMultiquadric`. -/
theorem multiquadricProfile_eq_unnormalizedMultiquadric (ε r : ℝ) :
    multiquadricProfile ε r = RadialBasis.unnormalizedMultiquadric 1 1 (ε * r) := by
  rw [multiquadricProfile_def, RadialBasis.unnormalizedMultiquadric_one, one_pow]

/-- The inverse multiquadric (IMQ) radial profile
$\phi(r) = (\sqrt{1 + (\varepsilon r)^2})^{-1}$. -/
noncomputable def invMultiquadricProfile (ε r : ℝ) : ℝ :=
  (Real.sqrt (1 + (ε * r) ^ 2))⁻¹

/-- Definitional formula for `invMultiquadricProfile`. -/
theorem invMultiquadricProfile_def (ε r : ℝ) :
    invMultiquadricProfile ε r = (Real.sqrt (1 + (ε * r) ^ 2))⁻¹ := rfl

/-- Evaluation of `invMultiquadricProfile` at $r = 0$. -/
@[simp, grind =]
theorem invMultiquadricProfile_zero_right (ε : ℝ) : invMultiquadricProfile ε 0 = 1 := by
  simp [invMultiquadricProfile_def]

/-- Evaluation of `invMultiquadricProfile` at $\varepsilon = 0$. -/
@[simp, grind =]
theorem invMultiquadricProfile_zero_left (r : ℝ) : invMultiquadricProfile 0 r = 1 := by
  simp [invMultiquadricProfile_def]

/-- Symmetry of `invMultiquadricProfile` in $r$. -/
@[simp, grind =]
theorem invMultiquadricProfile_neg_right (ε r : ℝ) :
    invMultiquadricProfile ε (-r) = invMultiquadricProfile ε r := by
  simp [invMultiquadricProfile_def]

/-- Symmetry of `invMultiquadricProfile` in $\varepsilon$. -/
@[simp, grind =]
theorem invMultiquadricProfile_neg_left (ε r : ℝ) :
    invMultiquadricProfile (-ε) r = invMultiquadricProfile ε r := by
  simp [invMultiquadricProfile_def]

/-- Relation `invMultiquadricProfile ε r = (multiquadricProfile ε r)⁻¹`. -/
theorem invMultiquadricProfile_eq_inv_multiquadricProfile (ε r : ℝ) :
    invMultiquadricProfile ε r = (multiquadricProfile ε r)⁻¹ := rfl

/-- Strict positivity of `invMultiquadricProfile`. -/
theorem invMultiquadricProfile_pos (ε r : ℝ) : 0 < invMultiquadricProfile ε r :=
  inv_pos.mpr (multiquadricProfile_pos ε r)

/-- Upper bound `invMultiquadricProfile ε r ≤ 1`. -/
theorem invMultiquadricProfile_le_one (ε r : ℝ) : invMultiquadricProfile ε r ≤ 1 := by
  rw [invMultiquadricProfile_eq_inv_multiquadricProfile]
  exact inv_le_one_of_one_le₀ (one_le_multiquadricProfile ε r)

/-- Bridge between `invMultiquadricProfile` and `RadialBasis.inverseMultiquadric`. -/
theorem invMultiquadricProfile_eq_inverseMultiquadric (ε r : ℝ) :
    invMultiquadricProfile ε r = RadialBasis.inverseMultiquadric 1 (ε * r) := by
  rw [invMultiquadricProfile_def, RadialBasis.inverseMultiquadric_eq_inv_sqrt, one_pow]

/-- The inverse quadric (IQ) radial profile $\phi(r) = (1 + (\varepsilon r)^2)^{-1}$. -/
noncomputable def invQuadricProfile (ε r : ℝ) : ℝ :=
  (1 + (ε * r) ^ 2)⁻¹

/-- Definitional formula for `invQuadricProfile`. -/
theorem invQuadricProfile_def (ε r : ℝ) :
    invQuadricProfile ε r = (1 + (ε * r) ^ 2)⁻¹ := rfl

/-- Evaluation of `invQuadricProfile` at $r = 0$. -/
@[simp, grind =]
theorem invQuadricProfile_zero_right (ε : ℝ) : invQuadricProfile ε 0 = 1 := by
  simp [invQuadricProfile_def]

/-- Evaluation of `invQuadricProfile` at $\varepsilon = 0$. -/
@[simp, grind =]
theorem invQuadricProfile_zero_left (r : ℝ) : invQuadricProfile 0 r = 1 := by
  simp [invQuadricProfile_def]

/-- Symmetry of `invQuadricProfile` in $r$. -/
@[simp, grind =]
theorem invQuadricProfile_neg_right (ε r : ℝ) :
    invQuadricProfile ε (-r) = invQuadricProfile ε r := by
  simp [invQuadricProfile_def]

/-- Symmetry of `invQuadricProfile` in $\varepsilon$. -/
@[simp, grind =]
theorem invQuadricProfile_neg_left (ε r : ℝ) :
    invQuadricProfile (-ε) r = invQuadricProfile ε r := by
  simp [invQuadricProfile_def]

/-- Strict positivity of `invQuadricProfile`. -/
theorem invQuadricProfile_pos (ε r : ℝ) : 0 < invQuadricProfile ε r := by
  rw [invQuadricProfile_def]
  positivity

/-- Upper bound `invQuadricProfile ε r ≤ 1`. -/
theorem invQuadricProfile_le_one (ε r : ℝ) : invQuadricProfile ε r ≤ 1 := by
  rw [invQuadricProfile_def]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (ε * r)])

/-- Relation `invQuadricProfile ε r = (invMultiquadricProfile ε r) ^ 2`. -/
theorem invQuadricProfile_eq_invMultiquadricProfile_sq (ε r : ℝ) :
    invQuadricProfile ε r = (invMultiquadricProfile ε r) ^ 2 := by
  rw [invQuadricProfile_def, invMultiquadricProfile_def, inv_pow,
    Real.sq_sqrt (by positivity)]

/-- Bridge between `invQuadricProfile` and `RadialBasis.unnormalizedMultiquadric`. -/
theorem invQuadricProfile_eq_unnormalizedMultiquadric (ε r : ℝ) :
    invQuadricProfile ε r = RadialBasis.unnormalizedMultiquadric (-2) 1 (ε * r) := by
  rw [invQuadricProfile_def, RadialBasis.unnormalizedMultiquadric_def, one_pow,
    show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

/-- The Bessel (BE) radial profile
$\phi(r) = J_{p/2 - 1}(\varepsilon r) / (\varepsilon r)^{p/2 - 1}$. -/
noncomputable def besselProfile (p ε r : ℝ) : ℝ :=
  Real.besselJ (p / 2 - 1) (ε * r) / (ε * r) ^ (p / 2 - 1)

/-- Definitional formula for `besselProfile`. -/
theorem besselProfile_def (p ε r : ℝ) :
    besselProfile p ε r = Real.besselJ (p / 2 - 1) (ε * r) / (ε * r) ^ (p / 2 - 1) := rfl

/-- At $p = 2$, `besselProfile 2 ε r` reduces to `Real.besselJ 0 (ε * r)`. -/
@[simp, grind =]
theorem besselProfile_two (ε r : ℝ) : besselProfile 2 ε r = Real.besselJ 0 (ε * r) := by
  simp [besselProfile_def]

/-- Evaluation of `besselProfile 2` at $r = 0$. -/
theorem besselProfile_two_zero_right (ε : ℝ) : besselProfile 2 ε 0 = 1 := by
  simp

/-- Evaluation of `besselProfile 2` at $\varepsilon = 0$. -/
theorem besselProfile_two_zero_left (r : ℝ) : besselProfile 2 0 r = 1 := by
  simp

/-- Symmetry of `besselProfile` at $p = 2$ in $r$. -/
theorem besselProfile_two_neg_right (ε r : ℝ) :
    besselProfile 2 ε (-r) = besselProfile 2 ε r := by
  simpa [besselProfile_two] using Real.even_besselJ_zero (ε * r)

/-- Symmetry of `besselProfile` in $r$ for even integer orders $p = 2n + 2$. -/
theorem besselProfile_neg_right_of_nat (n : ℕ) (ε r : ℝ) :
    besselProfile (2 * (n : ℝ) + 2) ε (-r) = besselProfile (2 * (n : ℝ) + 2) ε r := by
  have hord : (2 * (n : ℝ) + 2) / 2 - 1 = (n : ℝ) := by ring
  rw [besselProfile_def, besselProfile_def, hord, mul_neg, Real.besselJ_natCast_neg,
    Real.rpow_natCast, Real.rpow_natCast, neg_pow (ε * r) n,
    mul_div_mul_left _ _ (pow_ne_zero n (by norm_num))]

end Profiles

/-! ### 2. Standard RBF Interpolation and Collocation System (Section 2) -/

section StandardRBF

/-- The standard radial basis function interpolant
$s(z) = \sum_{i \in \iota} w_i \phi(\|z - x_i\|)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rbfInterpolant {d : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, w i * φ ‖z - x i‖

/-- Definitional formula for `rbfInterpolant`. -/
theorem rbfInterpolant_def {d : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    rbfInterpolant φ x w z = ∑ i, w i * φ ‖z - x i‖ := rfl

/-- Zero weights give the zero RBF interpolant. -/
@[simp, grind =]
theorem rbfInterpolant_zero_weights {d : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    rbfInterpolant φ x 0 z = 0 := by
  simp [rbfInterpolant_def]

/-- Additivity of `rbfInterpolant` in the weight vector. -/
theorem rbfInterpolant_add_weights {d : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w₁ w₂ : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    rbfInterpolant φ x (w₁ + w₂) z = rbfInterpolant φ x w₁ z + rbfInterpolant φ x w₂ z := by
  simp [rbfInterpolant_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `rbfInterpolant` in the weight vector. -/
theorem rbfInterpolant_smul_weights {d : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (c : ℝ) (w : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    rbfInterpolant φ x (c • w) z = c * rbfInterpolant φ x w z := by
  simp [rbfInterpolant_def, mul_assoc, Finset.mul_sum]

/-- The standard RBF collocation matrix $A_{p, i} = \phi(\|x_p - x_i\|)$. -/
noncomputable def rbfMatrix {d : ℕ} {ι : Type*} (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) : Matrix ι ι ℝ :=
  Matrix.of fun p i ↦ φ ‖x p - x i‖

/-- Definitional formula for `rbfMatrix`. -/
theorem rbfMatrix_def {d : ℕ} {ι : Type*} (φ : ℝ → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    rbfMatrix φ x = Matrix.of fun p i ↦ φ ‖x p - x i‖ := rfl

/-- Entry formula for `rbfMatrix`. -/
@[simp, grind =]
theorem rbfMatrix_apply {d : ℕ} {ι : Type*} (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (p i : ι) :
    rbfMatrix φ x p i = φ ‖x p - x i‖ := rfl

/-- Symmetry of the RBF collocation matrix `rbfMatrix φ x` for any radial profile `φ`. -/
theorem isSymm_rbfMatrix {d : ℕ} {ι : Type*} (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    (rbfMatrix φ x).IsSymm := by
  ext p i
  simp [norm_sub_rev]

/-- Equivalence between nodal interpolation $s(x_p) = f_p$ for all $p$ and the linear system
`rbfMatrix φ x *ᵥ w = f`. -/
theorem rbfInterpolant_nodes_eq_iff {d : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w f : ι → ℝ) :
    (∀ p, rbfInterpolant φ x w (x p) = f p) ↔ rbfMatrix φ x *ᵥ w = f := by
  rw [funext_iff]
  refine forall_congr' fun p ↦ ?_
  simp only [rbfInterpolant_def, Matrix.mulVec, dotProduct, rbfMatrix_apply]
  exact Eq.congr_left (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

/-- **Positive definiteness of the Gaussian RBF collocation matrix**: for every nonzero shape
parameter $\varepsilon \neq 0$ and pairwise distinct nodes `x`, `rbfMatrix (gaussianProfile ε) x`
is positive definite. -/
theorem posDef_rbfMatrix_gaussian {d : ℕ} {ι : Type*} {ε : ℝ} (hε : ε ≠ 0)
    {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    (rbfMatrix (gaussianProfile ε) x).PosDef := by
  have hspd := RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := EuclideanSpace ℝ (Fin d))
    (sq_pos_of_ne_zero hε)
  have hmat : rbfMatrix (gaussianProfile ε) x =
      Matrix.of fun p i ↦ RadialBasis.gaussianKernel (ε ^ 2) (x p) (x i) := by
    ext p i
    exact gaussianProfile_norm_eq_gaussianKernel ε (x p) (x i)
  rw [hmat]
  exact hspd.posDef_of_injective hx

/-- **Invertibility of the Gaussian RBF collocation matrix**: for $\varepsilon \neq 0$ and pairwise
distinct finite nodes `x`, `rbfMatrix (gaussianProfile ε) x` is a unit. -/
theorem isUnit_rbfMatrix_gaussian {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : ε ≠ 0) {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    IsUnit (rbfMatrix (gaussianProfile ε) x) :=
  (posDef_rbfMatrix_gaussian hε hx).isUnit

/-- **Unique solvability of Gaussian RBF interpolation**: for $\varepsilon \neq 0$, pairwise
distinct finite nodes `x`, and nodal data `f`, there exists a unique weight vector `w` satisfying
`rbfInterpolant (gaussianProfile ε) x w (x p) = f p` for all `p`. -/
theorem existsUnique_rbfInterpolant_gaussian {d : ℕ} {ι : Type*} [Fintype ι]
    {ε : ℝ} (hε : ε ≠ 0) {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (f : ι → ℝ) :
    ∃! w : ι → ℝ, ∀ p, rbfInterpolant (gaussianProfile ε) x w (x p) = f p := by
  classical
  have hunit : IsUnit (rbfMatrix (gaussianProfile ε) x) := isUnit_rbfMatrix_gaussian hε hx
  refine ⟨(rbfMatrix (gaussianProfile ε) x)⁻¹ *ᵥ f, ?_, fun w hw ↦ ?_⟩
  · dsimp only
    rw [rbfInterpolant_nodes_eq_iff, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  · dsimp only at hw
    rw [rbfInterpolant_nodes_eq_iff] at hw
    rw [← hw, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

end StandardRBF

/-! ### 3. Polynomial-Augmented RBF Saddle-Point System (Section 2.1) -/

section PolyAugmentedRBF

/-- Dimension $M = \binom{l + d}{d}$ of the space of $d$-variate polynomials of total degree at
most $l$. -/
def polyBasisDim (d l : ℕ) : ℕ :=
  (l + d).choose d

/-- Definitional formula for `polyBasisDim`. -/
theorem polyBasisDim_def (d l : ℕ) : polyBasisDim d l = (l + d).choose d := rfl

/-- Equality of `polyBasisDim d l` with the cardinality of `MvPolynomial.PrincipalLattice d l`. -/
theorem polyBasisDim_eq_card (d l : ℕ) :
    polyBasisDim d l = Fintype.card (MvPolynomial.PrincipalLattice d l) := by
  rw [polyBasisDim_def, MvPolynomial.card_principalLattice, Nat.add_comm l d]
  have h := (Nat.choose_symm (Nat.le_add_right d l)).symm
  rwa [Nat.add_sub_cancel_left] at h

/-- Equality of `polyBasisDim d l` with the vector-space dimension of
`RadialBasis.euclideanPolySubspace d l`. -/
theorem polyBasisDim_eq_finrank (d l : ℕ) :
    polyBasisDim d l = Module.finrank ℝ (RadialBasis.euclideanPolySubspace d l) := by
  rw [polyBasisDim_def, RadialBasis.finrank_euclideanPolySubspace, Nat.add_comm l d]
  have h := (Nat.choose_symm (Nat.le_add_right d l)).symm
  rwa [Nat.add_sub_cancel_left] at h

/-- The polynomial-augmented RBF interpolant
$s(z) = \sum_{i \in \iota} w_i \phi(\|z - x_i\|) + \sum_{\alpha} \lambda_\alpha z^\alpha$
for polynomials of total degree at most $l$ in $d$ dimensions. -/
noncomputable def polyAugRbfInterpolant {d l : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, w i * φ ‖z - x i‖ +
    ∑ α : MvPolynomial.PrincipalLattice d l, lam α * RadialBasis.euclideanMonomial d α.1 z

/-- Definitional formula for `polyAugRbfInterpolant`. -/
theorem polyAugRbfInterpolant_def {d l : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    polyAugRbfInterpolant φ x w lam z =
      ∑ i, w i * φ ‖z - x i‖ +
        ∑ α : MvPolynomial.PrincipalLattice d l, lam α * RadialBasis.euclideanMonomial d α.1 z :=
  rfl

/-- Decomposition of `polyAugRbfInterpolant` into `rbfInterpolant` plus the polynomial sum. -/
theorem polyAugRbfInterpolant_eq_rbfInterpolant_add {d l : ℕ} {ι : Type*} [Fintype ι]
    (φ : ℝ → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    polyAugRbfInterpolant φ x w lam z =
      rbfInterpolant φ x w z +
        ∑ α : MvPolynomial.PrincipalLattice d l, lam α * RadialBasis.euclideanMonomial d α.1 z :=
  rfl

/-- With zero polynomial multipliers `lam = 0`, `polyAugRbfInterpolant` reduces to
`rbfInterpolant`. -/
@[simp, grind =]
theorem polyAugRbfInterpolant_zero_poly {d l : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    polyAugRbfInterpolant φ x w (0 : MvPolynomial.PrincipalLattice d l → ℝ) z =
      rbfInterpolant φ x w z := by
  simp [polyAugRbfInterpolant_eq_rbfInterpolant_add]

/-- Zero radial weights and zero polynomial multipliers give the zero augmented interpolant. -/
theorem polyAugRbfInterpolant_zero {d l : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    polyAugRbfInterpolant φ x (0 : ι → ℝ)
      (0 : MvPolynomial.PrincipalLattice d l → ℝ) z = 0 := by
  simp

/-- The polynomial augmentation orthogonality constraint
$\sum_{i \in \iota} w_i x_i^\alpha = 0$ for every monomial multi-index $\alpha$ of total degree
at most $l$. -/
def polyAugConstraint (d l : ℕ) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) : Prop :=
  ∀ α : MvPolynomial.PrincipalLattice d l,
    ∑ i, w i * RadialBasis.euclideanMonomial d α.1 (x i) = 0

/-- Definitional formula for `polyAugConstraint`. -/
theorem polyAugConstraint_def (d l : ℕ) {ι : Type*} [Fintype ι]
    (x : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) :
    polyAugConstraint d l x w =
      (∀ α : MvPolynomial.PrincipalLattice d l,
        ∑ i, w i * RadialBasis.euclideanMonomial d α.1 (x i) = 0) := rfl

/-- Characterization of `polyAugConstraint`. -/
@[simp, grind =]
theorem polyAugConstraint_iff {d l : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ} :
    polyAugConstraint d l x w ↔
      ∀ α : MvPolynomial.PrincipalLattice d l,
        ∑ i, w i * RadialBasis.euclideanMonomial d α.1 (x i) = 0 := Iff.rfl

/-- Equivalence between `polyAugConstraint d l x w` and vanishing of $\sum_i w_i p(x_i)$ for all
polynomials $p \in \Pi_l(\mathbb{R}^d)$. -/
theorem polyAugConstraint_iff_forall_mem {d l : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {w : ι → ℝ} :
    polyAugConstraint d l x w ↔
      ∀ p ∈ RadialBasis.euclideanPolySubspace d l, ∑ i, w i * p (x i) = 0 := by
  refine ⟨fun hw p hp ↦ ?_, fun hp α ↦
    hp _ (RadialBasis.euclideanMonomial_mem_euclideanPolySubspace α.2)⟩
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    exact hw α
  | zero => simp
  | add u v _ _ hu hv =>
    simp [mul_add, Finset.sum_add_distrib, hu, hv]
  | smul c u _ hu =>
    have hpull : (∑ i, w i * (c • u) (x i)) = c * ∑ i, w i * u (x i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hpull, hu, mul_zero]

/-- The symmetric polynomial-augmented RBF saddle-point block matrix
$\begin{pmatrix} A & P \\ P^\top & 0 \end{pmatrix}$. -/
noncomputable def polyAugSaddleMatrix (d l : ℕ) {ι : Type*} (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix (ι ⊕ MvPolynomial.PrincipalLattice d l)
      (ι ⊕ MvPolynomial.PrincipalLattice d l) ℝ :=
  Matrix.fromBlocks (rbfMatrix φ x) (RadialBasis.polyEvalMatrix d l x)
    (RadialBasis.polyEvalMatrix d l x)ᵀ 0

/-- Definitional formula for `polyAugSaddleMatrix`. -/
theorem polyAugSaddleMatrix_def (d l : ℕ) {ι : Type*} (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    polyAugSaddleMatrix d l φ x =
      Matrix.fromBlocks (rbfMatrix φ x) (RadialBasis.polyEvalMatrix d l x)
        (RadialBasis.polyEvalMatrix d l x)ᵀ 0 := rfl

/-- Symmetry of the polynomial-augmented RBF saddle-point matrix `polyAugSaddleMatrix`. -/
theorem isSymm_polyAugSaddleMatrix (d l : ℕ) {ι : Type*} (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    (polyAugSaddleMatrix d l φ x).IsSymm := by
  rw [polyAugSaddleMatrix_def]
  exact Matrix.IsSymm.fromBlocks (isSymm_rbfMatrix φ x) rfl Matrix.isSymm_zero

/-- Block-system equivalence between `polyAugSaddleMatrix d l φ x *ᵥ Sum.elim w lam = Sum.elim f 0`
and nodal interpolation together with the polynomial orthogonality constraint. -/
theorem polyAugSaddleMatrix_mulVec_iff {d l : ℕ} {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (w f : ι → ℝ)
    (lam : MvPolynomial.PrincipalLattice d l → ℝ) :
    polyAugSaddleMatrix d l φ x *ᵥ Sum.elim w lam = Sum.elim f 0 ↔
      (∀ p, polyAugRbfInterpolant φ x w lam (x p) = f p) ∧ polyAugConstraint d l x w := by
  rw [polyAugSaddleMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
  have hL : (Sum.elim w lam) ∘ Sum.inl = w := funext fun _ ↦ rfl
  have hR : (Sum.elim w lam) ∘ Sum.inr = lam := funext fun _ ↦ rfl
  rw [hL, hR]
  constructor
  · intro h
    refine ⟨fun p ↦ ?_, fun α ↦ ?_⟩
    · have hp := congrFun h (Sum.inl p)
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct, rbfMatrix_apply,
        RadialBasis.polyEvalMatrix_apply] at hp
      rw [polyAugRbfInterpolant_def]
      convert hp using 2 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · have hα := congrFun h (Sum.inr α)
      simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        RadialBasis.polyEvalMatrix_apply] at hα
      convert hα using 1
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · rintro ⟨h1, h2⟩
    ext k
    cases k with
    | inl p =>
      simp only [Sum.elim_inl, Pi.add_apply, Matrix.mulVec, dotProduct, rbfMatrix_apply,
        RadialBasis.polyEvalMatrix_apply]
      have hp := h1 p
      rw [polyAugRbfInterpolant_def] at hp
      convert hp using 2 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    | inr α =>
      simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        RadialBasis.polyEvalMatrix_apply]
      convert h2 α using 1
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Unique solvability of the polynomial-augmented Gaussian RBF saddle-point system**: for
$\varepsilon \neq 0$, pairwise distinct nodes `x`, and `RadialBasis.IsPolyUnisolventOn d l x`, the
augmented interpolation problem with nodal values `f` and polynomial orthogonality constraints has
a unique solution `(w, lam)`. -/
theorem existsUnique_polyAugSaddlePoint_gaussian {d l : ℕ} {ι : Type*} [Fintype ι]
    {ε : ℝ} (hε : ε ≠ 0) {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (huni : RadialBasis.IsPolyUnisolventOn d l x) (f : ι → ℝ) :
    ∃! wlam : (ι → ℝ) × (MvPolynomial.PrincipalLattice d l → ℝ),
      (∀ p, polyAugRbfInterpolant (gaussianProfile ε) x wlam.1 wlam.2 (x p) = f p) ∧
        polyAugConstraint d l x wlam.1 := by
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eQ : Fin (Fintype.card (MvPolynomial.PrincipalLattice d l)) ≃
      MvPolynomial.PrincipalLattice d l :=
    (Fintype.equivFin (MvPolynomial.PrincipalLattice d l)).symm
  let bFin : Module.Basis (Fin (Fintype.card (MvPolynomial.PrincipalLattice d l))) ℝ
      (RadialBasis.euclideanPolySubspace d l) :=
    (RadialBasis.euclideanPolyBasis d l).reindex eQ.symm
  have hCPD : Matrix.IsStrictlyCPD (RadialBasis.euclideanPolySubspace d l)
      (RadialBasis.gaussianKernel (ε ^ 2) (E := EuclideanSpace ℝ (Fin d))) :=
    (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := EuclideanSpace ℝ (Fin d))
      (sq_pos_of_ne_zero hε)).isStrictlyCPD (RadialBasis.euclideanPolySubspace d l)
  have hx' : Function.Injective (x ∘ eι) := hx.comp eι.injective
  have huni' : ∀ p ∈ RadialBasis.euclideanPolySubspace d l,
      (∀ k, p ((x ∘ eι) k) = 0) → p = 0 :=
    (RadialBasis.isPolyUnisolventOn_congr_equiv eι).mpr huni
  obtain ⟨cd, hcd, huniq⟩ := Matrix.existsUnique_cpdSaddlePoint hCPD bFin hx' huni' (f ∘ eι)
  have hbridge : ∀ (w' : ι → ℝ) (lam' : MvPolynomial.PrincipalLattice d l → ℝ),
      ((∀ p, polyAugRbfInterpolant (gaussianProfile ε) x w' lam' (x p) = f p) ∧
          polyAugConstraint d l x w') ↔
        ((∀ k, ∑ j, (w' ∘ eι) j *
            RadialBasis.gaussianKernel (ε ^ 2) ((x ∘ eι) k) ((x ∘ eι) j) +
            ∑ m, (lam' ∘ eQ) m * (bFin m : EuclideanSpace ℝ (Fin d) → ℝ) ((x ∘ eι) k) =
            (f ∘ eι) k) ∧
          (∀ m, ∑ j, (w' ∘ eι) j *
            (bFin m : EuclideanSpace ℝ (Fin d) → ℝ) ((x ∘ eι) j) = 0)) := by
    intro w' lam'
    have hsum1 : ∀ p : ι,
        ∑ j, w' (eι j) * RadialBasis.gaussianKernel (ε ^ 2) (x p) (x (eι j)) =
          ∑ i : ι, w' i * gaussianProfile ε ‖x p - x i‖ := fun p ↦ by
      rw [Fintype.sum_equiv eι _ (fun i ↦ w' i * gaussianProfile ε ‖x p - x i‖)]
      intro j
      simp [gaussianProfile_norm_eq_gaussianKernel]
    have hsum2 : ∀ p : ι,
        ∑ m, lam' (eQ m) * (bFin m : EuclideanSpace ℝ (Fin d) → ℝ) (x p) =
          ∑ α : MvPolynomial.PrincipalLattice d l,
            lam' α * RadialBasis.euclideanMonomial d α.1 (x p) := fun p ↦ by
      rw [Fintype.sum_equiv eQ _
        (fun α ↦ lam' α * RadialBasis.euclideanMonomial d α.1 (x p))]
      intro m
      simp [bFin, Module.Basis.reindex_apply, RadialBasis.coe_euclideanPolyBasis]
    have hsum3 : ∀ m,
        ∑ j, w' (eι j) * (bFin m : EuclideanSpace ℝ (Fin d) → ℝ) (x (eι j)) =
          ∑ i : ι, w' i * RadialBasis.euclideanMonomial d (eQ m).1 (x i) := fun m ↦ by
      rw [Fintype.sum_equiv eι _
        (fun i ↦ w' i * RadialBasis.euclideanMonomial d (eQ m).1 (x i))]
      intro j
      simp [bFin, Module.Basis.reindex_apply, RadialBasis.coe_euclideanPolyBasis]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun k ↦ ?_, fun m ↦ ?_⟩
      · dsimp only [Function.comp_apply]
        rw [hsum1 (eι k), hsum2 (eι k), ← polyAugRbfInterpolant_def]
        exact h1 (eι k)
      · dsimp only [Function.comp_apply]
        rw [hsum3 m]
        exact h2 (eQ m)
    · rintro ⟨h1, h2⟩
      refine ⟨fun p ↦ ?_, fun α ↦ ?_⟩
      · have hk := h1 (eι.symm p)
        dsimp only [Function.comp_apply] at hk
        rw [Equiv.apply_symm_apply, hsum1 p, hsum2 p, ← polyAugRbfInterpolant_def] at hk
        exact hk
      · have hm := h2 (eQ.symm α)
        dsimp only [Function.comp_apply] at hm
        rw [hsum3 (eQ.symm α), Equiv.apply_symm_apply] at hm
        exact hm
  refine ⟨(cd.1 ∘ eι.symm, cd.2 ∘ eQ.symm), ?_, fun wlam' hwlam' ↦ ?_⟩
  · refine (hbridge (cd.1 ∘ eι.symm) (cd.2 ∘ eQ.symm)).mpr ?_
    simpa [Function.comp_def, Equiv.symm_apply_apply] using hcd
  · have hpair := huniq (wlam'.1 ∘ eι, wlam'.2 ∘ eQ) ((hbridge wlam'.1 wlam'.2).mp hwlam')
    ext k
    · simpa [Function.comp_apply] using congrFun (congrArg Prod.fst hpair) (eι.symm k)
    · simpa [Function.comp_apply] using congrFun (congrArg Prod.snd hpair) (eQ.symm k)

/-- **Invertibility of the polynomial-augmented Gaussian RBF saddle-point matrix**: for
$\varepsilon \neq 0$, pairwise distinct finite nodes `x`, and
`RadialBasis.IsPolyUnisolventOn d l x`, `polyAugSaddleMatrix d l (gaussianProfile ε) x` is a
unit. -/
theorem isUnit_polyAugSaddleMatrix_gaussian {d l : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : ε ≠ 0) {x : ι → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    (huni : RadialBasis.IsPolyUnisolventOn d l x) :
    IsUnit (polyAugSaddleMatrix d l (gaussianProfile ε) x) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (LinearMap.ker_eq_bot
    (f := Matrix.mulVecLin (polyAugSaddleMatrix d l (gaussianProfile ε) x))).mp ?_
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hv0 : polyAugSaddleMatrix d l (gaussianProfile ε) x *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  let w : ι → ℝ := fun i ↦ v (Sum.inl i)
  let lam : MvPolynomial.PrincipalLattice d l → ℝ := fun α ↦ v (Sum.inr α)
  have hv_elim : v = Sum.elim w lam := by ext k; cases k <;> rfl
  rw [hv_elim, show (0 : ι ⊕ MvPolynomial.PrincipalLattice d l → ℝ) =
      Sum.elim (0 : ι → ℝ) (0 : MvPolynomial.PrincipalLattice d l → ℝ) from
    by ext k; cases k <;> rfl, polyAugSaddleMatrix_mulVec_iff] at hv0
  have hzero : (∀ p, polyAugRbfInterpolant (gaussianProfile ε) x
        (0 : ι → ℝ) (0 : MvPolynomial.PrincipalLattice d l → ℝ) (x p) = (0 : ι → ℝ) p) ∧
      polyAugConstraint d l x (0 : ι → ℝ) :=
    ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  have heq : (w, lam) = (0, 0) :=
    (existsUnique_polyAugSaddlePoint_gaussian hε hx huni 0).unique hv0 hzero
  have hw0 : w = 0 := congrArg Prod.fst heq
  have hlam0 : lam = 0 := congrArg Prod.snd heq
  rw [hv_elim, hw0, hlam0]
  ext k
  cases k <;> rfl

/-- Non-vacuity benchmark: for $d = 1$, $l = 0$, and $\varepsilon = 1$, the single-node
polynomial-augmented Gaussian saddle-point matrix is invertible. -/
theorem isUnit_polyAugSaddleMatrix_gaussian_witness :
    IsUnit (polyAugSaddleMatrix 1 0 (gaussianProfile 1)
      (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)))) :=
  isUnit_polyAugSaddleMatrix_gaussian one_ne_zero (fun i j _ ↦ Subsingleton.elim i j)
    RadialBasis.isPolyUnisolventOn_fin_one_zero

end PolyAugmentedRBF

/-! ### 4. 1D Gaussian and Monomial-Scaled Modified Gaussian Kernels (Sections 3 and 3.1) -/

section ModifiedGaussian1D

/-- The 1D Gaussian radial basis function $\phi(x) = e^{-(\varepsilon (x - x_0))^2}$ centered at
$x_0 \in \mathbb{R}$ with shape parameter $\varepsilon \in \mathbb{R}$. -/
noncomputable def gaussian1d (ε x₀ x : ℝ) : ℝ :=
  Real.exp (-(ε * (x - x₀)) ^ 2)

/-- Definitional formula for `gaussian1d`. -/
theorem gaussian1d_def (ε x₀ x : ℝ) :
    gaussian1d ε x₀ x = Real.exp (-(ε * (x - x₀)) ^ 2) := rfl

/-- Identification of `gaussian1d ε x₀ x` with `gaussianProfile ε (x - x₀)`. -/
theorem gaussian1d_eq_gaussianProfile (ε x₀ x : ℝ) :
    gaussian1d ε x₀ x = gaussianProfile ε (x - x₀) := rfl

/-- Evaluation of `gaussian1d` at its center $x_0$: $\phi(x_0) = 1$. -/
@[simp, grind =]
theorem gaussian1d_self (ε x₀ : ℝ) : gaussian1d ε x₀ x₀ = 1 := by
  simp [gaussian1d_def]

/-- Evaluation of `gaussian1d` at shape parameter $\varepsilon = 0$: $\phi(x) = 1$. -/
@[simp, grind =]
theorem gaussian1d_zero_left (x₀ x : ℝ) : gaussian1d 0 x₀ x = 1 := by
  simp [gaussian1d_def]

/-- Symmetry of `gaussian1d` in the shape parameter $\varepsilon$. -/
@[simp, grind =]
theorem gaussian1d_neg_param (ε x₀ x : ℝ) : gaussian1d (-ε) x₀ x = gaussian1d ε x₀ x := by
  simp [gaussian1d_def]

/-- Strict positivity of `gaussian1d`. -/
theorem gaussian1d_pos (ε x₀ x : ℝ) : 0 < gaussian1d ε x₀ x :=
  Real.exp_pos _

/-- Upper bound `gaussian1d ε x₀ x ≤ 1`. -/
theorem gaussian1d_le_one (ε x₀ x : ℝ) : gaussian1d ε x₀ x ≤ 1 :=
  gaussianProfile_le_one ε (x - x₀)

/-- Evaluation of `gaussian1d` at $x_0 + t$. -/
theorem gaussian1d_add (ε x₀ t : ℝ) :
    gaussian1d ε x₀ (x₀ + t) = Real.exp (-(ε * t) ^ 2) := by
  simp [gaussian1d_def]

/-- Evaluation of `gaussian1d` at $x_0 - t$. -/
theorem gaussian1d_sub (ε x₀ t : ℝ) :
    gaussian1d ε x₀ (x₀ - t) = Real.exp (-(ε * t) ^ 2) := by
  simp [gaussian1d_def]

/-- Exact derivative of `gaussian1d ε x₀`:
$\frac{d}{dx} e^{-(\varepsilon(x - x_0))^2} =
-2\varepsilon^2 (x - x_0) e^{-(\varepsilon(x - x_0))^2}$. -/
theorem hasDerivAt_gaussian1d (ε x₀ x : ℝ) :
    HasDerivAt (gaussian1d ε x₀) (-2 * ε ^ 2 * (x - x₀) * gaussian1d ε x₀ x) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - x₀) 1 x := (hasDerivAt_id' x).sub_const x₀
  have hlin : HasDerivAt (fun y : ℝ ↦ ε * (y - x₀)) ε x := by
    simpa using hsub.const_mul ε
  have hsq : HasDerivAt (fun y : ℝ ↦ -(ε * (y - x₀)) ^ 2) (-2 * ε ^ 2 * (x - x₀)) x := by
    refine ((hlin.fun_pow 2).fun_neg).congr_deriv ?_
    ring
  refine (hsq.exp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · rfl
  · rw [gaussian1d_def]
    ring

/-- The 1D monomial-scaled modified Gaussian kernel
$\phi^*(x) = (x - x_0)^n e^{-(\varepsilon(x - x_0))^2}$. -/
noncomputable def modifiedGaussian1d (n : ℕ) (ε x₀ x : ℝ) : ℝ :=
  (x - x₀) ^ n * gaussian1d ε x₀ x

/-- Definitional formula for `modifiedGaussian1d`. -/
theorem modifiedGaussian1d_def (n : ℕ) (ε x₀ x : ℝ) :
    modifiedGaussian1d n ε x₀ x = (x - x₀) ^ n * gaussian1d ε x₀ x := rfl

/-- At monomial degree $n = 0$, `modifiedGaussian1d 0` reduces to `gaussian1d`. -/
@[simp, grind =]
theorem modifiedGaussian1d_zero (ε x₀ x : ℝ) :
    modifiedGaussian1d 0 ε x₀ x = gaussian1d ε x₀ x := by
  simp [modifiedGaussian1d_def]

/-- Vanishing of `modifiedGaussian1d n ε x₀` at the center $x_0$ for every $n \ge 1$. -/
@[simp, grind =]
theorem modifiedGaussian1d_self {n : ℕ} (hn : 1 ≤ n) (ε x₀ : ℝ) :
    modifiedGaussian1d n ε x₀ x₀ = 0 := by
  rw [modifiedGaussian1d_def, sub_self, zero_pow (by omega), zero_mul]

/-- Evaluation of `modifiedGaussian1d` at $x_0 + t$. -/
theorem modifiedGaussian1d_add (n : ℕ) (ε x₀ t : ℝ) :
    modifiedGaussian1d n ε x₀ (x₀ + t) = t ^ n * Real.exp (-(ε * t) ^ 2) := by
  simp [modifiedGaussian1d_def, gaussian1d_add]

/-- Evaluation of `modifiedGaussian1d` at $x_0 - t$. -/
theorem modifiedGaussian1d_sub (n : ℕ) (ε x₀ t : ℝ) :
    modifiedGaussian1d n ε x₀ (x₀ - t) = (-t) ^ n * Real.exp (-(ε * t) ^ 2) := by
  simp [modifiedGaussian1d_def, gaussian1d_sub]

/-- Reflection identity around $x_0$:
$\phi^*(x_0 - t) = (-1)^n \phi^*(x_0 + t)$. -/
theorem modifiedGaussian1d_reflect (n : ℕ) (ε x₀ t : ℝ) :
    modifiedGaussian1d n ε x₀ (x₀ - t) = (-1 : ℝ) ^ n * modifiedGaussian1d n ε x₀ (x₀ + t) := by
  rw [modifiedGaussian1d_sub, modifiedGaussian1d_add, neg_pow, mul_assoc]

/-- Even symmetry around $x_0$ when $n$ is even: $\phi^*(x_0 - t) = \phi^*(x_0 + t)$. -/
theorem modifiedGaussian1d_even_reflect {n : ℕ} (hn : Even n) (ε x₀ t : ℝ) :
    modifiedGaussian1d n ε x₀ (x₀ - t) = modifiedGaussian1d n ε x₀ (x₀ + t) := by
  rw [modifiedGaussian1d_reflect, hn.neg_one_pow, one_mul]

/-- Odd antisymmetry around $x_0$ when $n$ is odd: $\phi^*(x_0 - t) = -\phi^*(x_0 + t)$. -/
theorem modifiedGaussian1d_odd_reflect {n : ℕ} (hn : Odd n) (ε x₀ t : ℝ) :
    modifiedGaussian1d n ε x₀ (x₀ - t) = -modifiedGaussian1d n ε x₀ (x₀ + t) := by
  rw [modifiedGaussian1d_reflect, hn.neg_one_pow, neg_one_mul]

/-- Pointwise reflection symmetry for even degree $2k$:
$\phi^*(2 x_0 - x) = \phi^*(x)$. -/
theorem modifiedGaussian1d_even_symm (k : ℕ) (ε x₀ x : ℝ) :
    modifiedGaussian1d (2 * k) ε x₀ (2 * x₀ - x) = modifiedGaussian1d (2 * k) ε x₀ x := by
  have h1 : 2 * x₀ - x = x₀ - (x - x₀) := by ring
  have h2 : x = x₀ + (x - x₀) := by ring
  rw [h1, modifiedGaussian1d_even_reflect (even_two_mul k), ← h2]

/-- Nonnegativity of `modifiedGaussian1d` for every even monomial degree $n$. -/
theorem modifiedGaussian1d_nonneg_of_even {n : ℕ} (hn : Even n) (ε x₀ x : ℝ) :
    0 ≤ modifiedGaussian1d n ε x₀ x := by
  rw [modifiedGaussian1d_def]
  exact mul_nonneg (hn.pow_nonneg _) (gaussian1d_pos ε x₀ x).le

/-- Strict positivity of `modifiedGaussian1d` for even $n$ whenever $n = 0$ or $x \neq x_0$. -/
theorem modifiedGaussian1d_pos_of_even {n : ℕ} (hn : Even n) {ε x₀ x : ℝ}
    (hx : n = 0 ∨ x ≠ x₀) :
    0 < modifiedGaussian1d n ε x₀ x := by
  rw [modifiedGaussian1d_def]
  rcases hx with rfl | hne
  · simpa using gaussian1d_pos ε x₀ x
  · exact mul_pos (hn.pow_pos (sub_ne_zero.mpr hne)) (gaussian1d_pos ε x₀ x)

/-- Continuity of `modifiedGaussian1d n ε x₀` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_modifiedGaussian1d (n : ℕ) (ε x₀ : ℝ) :
    Continuous (modifiedGaussian1d n ε x₀) := by
  unfold modifiedGaussian1d gaussian1d
  fun_prop

/-- Infinite differentiability ($C^m$ for every $m$) of `modifiedGaussian1d n ε x₀` on
$\mathbb{R}$. -/
theorem contDiff_modifiedGaussian1d (n : ℕ) (ε x₀ : ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (modifiedGaussian1d n ε x₀) := by
  unfold modifiedGaussian1d gaussian1d
  fun_prop

/-- Exact derivative of `modifiedGaussian1d n ε x₀` for $n \ge 1$:
$\frac{d}{dx}\bigl((x - x_0)^n e^{-(\varepsilon(x - x_0))^2}\bigr) =
(x - x_0)^{n - 1} e^{-(\varepsilon(x - x_0))^2} \bigl(n - 2\varepsilon^2 (x - x_0)^2\bigr)$. -/
theorem hasDerivAt_modifiedGaussian1d {n : ℕ} (hn : 1 ≤ n) (ε x₀ x : ℝ) :
    HasDerivAt (modifiedGaussian1d n ε x₀)
      ((x - x₀) ^ (n - 1) * gaussian1d ε x₀ x * (n - 2 * ε ^ 2 * (x - x₀) ^ 2)) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ (y - x₀) ^ n) ((n : ℝ) * (x - x₀) ^ (n - 1)) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - x₀) 1 x := (hasDerivAt_id' x).sub_const x₀
    simpa using hsub.fun_pow n
  have hprod := hpow.fun_mul (hasDerivAt_gaussian1d ε x₀ x)
  change HasDerivAt (modifiedGaussian1d n ε x₀) _ x at hprod
  refine hprod.congr_deriv ?_
  have hn1 : (x - x₀) ^ n = (x - x₀) ^ (n - 1) * (x - x₀) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hn1]
  ring

/-- The peak radial offset $r_{\mathrm{peak}}(n, \varepsilon) = \frac{\sqrt{n / 2}}{\varepsilon}$
from $x_0$ at which the 1D modified Gaussian kernel attains its extremum. -/
noncomputable def peakRadius (n : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt ((n : ℝ) / 2) / ε

/-- Definitional formula for `peakRadius`. -/
theorem peakRadius_def (n : ℕ) (ε : ℝ) :
    peakRadius n ε = Real.sqrt ((n : ℝ) / 2) / ε := rfl

/-- At $n = 0$, the peak radial offset is $0$. -/
@[simp, grind =]
theorem peakRadius_zero_left (ε : ℝ) : peakRadius 0 ε = 0 := by
  simp [peakRadius_def]

/-- Simplification of `peakRadius` at an even degree $2k$:
$r_{\mathrm{peak}}(2k, \varepsilon) = \sqrt{k} / \varepsilon$. -/
theorem peakRadius_two_mul (k : ℕ) (ε : ℝ) :
    peakRadius (2 * k) ε = Real.sqrt (k : ℝ) / ε := by
  rw [peakRadius_def]
  push_cast
  rw [mul_div_cancel_left₀ _ two_ne_zero]

/-- Positivity of `peakRadius n ε` for $n \ge 1$ and $\varepsilon > 0$. -/
theorem peakRadius_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    0 < peakRadius n ε := by
  rw [peakRadius_def]
  exact div_pos (Real.sqrt_pos.mpr (div_pos (by exact_mod_cast hn) zero_lt_two)) hε

/-- Strict monotonicity of $n \mapsto \mathrm{peakRadius}(n, \varepsilon)$ for $\varepsilon > 0$:
increasing the monomial degree shifts the kernel peak outward. -/
theorem peakRadius_strictMono {ε : ℝ} (hε : 0 < ε) :
    StrictMono (fun n : ℕ ↦ peakRadius n ε) := by
  intro m n hmn
  dsimp only
  rw [peakRadius_def, peakRadius_def]
  refine div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by positivity) ?_) hε
  gcongr

/-- The theoretical peak amplitude
$A_{\mathrm{peak}}(n, \varepsilon) = \left(\frac{n}{2 e \varepsilon^2}\right)^{n/2}$
of the 1D modified Gaussian kernel. -/
noncomputable def peakAmplitude (n : ℕ) (ε : ℝ) : ℝ :=
  ((n : ℝ) / (2 * Real.exp 1 * ε ^ 2)) ^ ((n : ℝ) / 2)

/-- Definitional formula for `peakAmplitude`. -/
theorem peakAmplitude_def (n : ℕ) (ε : ℝ) :
    peakAmplitude n ε = ((n : ℝ) / (2 * Real.exp 1 * ε ^ 2)) ^ ((n : ℝ) / 2) := rfl

/-- At $n = 0$, `peakAmplitude 0 ε = 1`. -/
@[simp, grind =]
theorem peakAmplitude_zero_left (ε : ℝ) : peakAmplitude 0 ε = 1 := by
  simp [peakAmplitude_def]

/-- Closed form of `peakAmplitude` at an even degree $2k$:
$A_{\mathrm{peak}}(2k, \varepsilon) = \left(\frac{k}{e \varepsilon^2}\right)^k$. -/
theorem peakAmplitude_two_mul (k : ℕ) (ε : ℝ) :
    peakAmplitude (2 * k) ε = ((k : ℝ) / (Real.exp 1 * ε ^ 2)) ^ k := by
  rw [peakAmplitude_def]
  push_cast
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
  congr 1
  field_simp

/-- **Strict monotonicity on the inner peak interval**: for even degree $2k$ ($k \ge 1$) and
$\varepsilon > 0$, `modifiedGaussian1d (2 * k) ε x₀` is strictly increasing on
$[x_0, x_0 + r_{\mathrm{peak}}(2k, \varepsilon)]$. -/
theorem strictMonoOn_modifiedGaussian1d_Icc {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (x₀ : ℝ) :
    StrictMonoOn (modifiedGaussian1d (2 * k) ε x₀)
      (Icc x₀ (x₀ + peakRadius (2 * k) ε)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_modifiedGaussian1d (2 * k) ε x₀).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hderiv := hasDerivAt_modifiedGaussian1d (by omega : 1 ≤ 2 * k) ε x₀ x
  rw [hderiv.deriv]
  have hdx_pos : 0 < x - x₀ := sub_pos.mpr hx.1
  have hdx_lt : x - x₀ < Real.sqrt (k : ℝ) / ε := by
    rw [← peakRadius_two_mul]
    linarith [hx.2]
  have hsq_lt : (x - x₀) ^ 2 < (k : ℝ) / ε ^ 2 := by
    have hlt_sq := sq_lt_sq' (by linarith) hdx_lt
    rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg k)] at hlt_sq
  have hfac_pos : 0 < (2 * k : ℕ) - 2 * ε ^ 2 * (x - x₀) ^ 2 := by
    have hmul : 2 * ε ^ 2 * (x - x₀) ^ 2 < 2 * ε ^ 2 * ((k : ℝ) / ε ^ 2) :=
      mul_lt_mul_of_pos_left hsq_lt (by positivity)
    have hsimp : 2 * ε ^ 2 * ((k : ℝ) / ε ^ 2) = 2 * (k : ℝ) := by
      field_simp [hε.ne']
    push_cast
    linarith
  exact mul_pos (mul_pos (pow_pos hdx_pos _) (gaussian1d_pos ε x₀ x)) hfac_pos

/-- **Strict anti-monotonicity on the outer tail**: for even degree $2k$ ($k \ge 1$) and
$\varepsilon > 0$, `modifiedGaussian1d (2 * k) ε x₀` is strictly decreasing on
$[x_0 + r_{\mathrm{peak}}(2k, \varepsilon), \infty)$. -/
theorem strictAntiOn_modifiedGaussian1d_Ici {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (x₀ : ℝ) :
    StrictAntiOn (modifiedGaussian1d (2 * k) ε x₀)
      (Ici (x₀ + peakRadius (2 * k) ε)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuous_modifiedGaussian1d (2 * k) ε x₀).continuousOn fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  have hderiv := hasDerivAt_modifiedGaussian1d (by omega : 1 ≤ 2 * k) ε x₀ x
  rw [hderiv.deriv]
  have hr_pos : 0 < peakRadius (2 * k) ε := peakRadius_pos (by omega) hε
  have hdx_gt : Real.sqrt (k : ℝ) / ε < x - x₀ := by
    rw [← peakRadius_two_mul]
    linarith
  have hdx_pos : 0 < x - x₀ := lt_trans (by rwa [← peakRadius_two_mul]) hdx_gt
  have hsq_gt : (k : ℝ) / ε ^ 2 < (x - x₀) ^ 2 := by
    have hgt_sq := sq_lt_sq'
      (lt_trans (neg_lt_zero.mpr (by positivity)) (by positivity : 0 < Real.sqrt (k : ℝ) / ε))
      hdx_gt
    rwa [div_pow, Real.sq_sqrt (Nat.cast_nonneg k)] at hgt_sq
  have hfac_neg : (2 * k : ℕ) - 2 * ε ^ 2 * (x - x₀) ^ 2 < 0 := by
    have hmul : 2 * ε ^ 2 * ((k : ℝ) / ε ^ 2) < 2 * ε ^ 2 * (x - x₀) ^ 2 :=
      mul_lt_mul_of_pos_left hsq_gt (by positivity)
    have hsimp : 2 * ε ^ 2 * ((k : ℝ) / ε ^ 2) = 2 * (k : ℝ) := by
      field_simp [hε.ne']
    push_cast
    linarith
  exact mul_neg_of_pos_of_neg
    (mul_pos (pow_pos hdx_pos _) (gaussian1d_pos ε x₀ x)) hfac_neg

/-- **Strict anti-monotonicity to the left of the center**: for even degree $2k$ ($k \ge 1$) and
$\varepsilon > 0$, `modifiedGaussian1d (2 * k) ε x₀` is strictly decreasing on
$[x_0 - r_{\mathrm{peak}}(2k, \varepsilon), x_0]$. -/
theorem strictAntiOn_modifiedGaussian1d_Icc_left {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (x₀ : ℝ) :
    StrictAntiOn (modifiedGaussian1d (2 * k) ε x₀)
      (Icc (x₀ - peakRadius (2 * k) ε) x₀) := by
  intro a ha b hb hab
  rw [← modifiedGaussian1d_even_symm k ε x₀ a, ← modifiedGaussian1d_even_symm k ε x₀ b]
  refine strictMonoOn_modifiedGaussian1d_Icc hk hε x₀ ?_ ?_ (by linarith)
  · exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  · exact ⟨by linarith [ha.2], by linarith [ha.1]⟩

/-- **Strict monotonicity on the left outer tail**: for even degree $2k$ ($k \ge 1$) and
$\varepsilon > 0$, `modifiedGaussian1d (2 * k) ε x₀` is strictly increasing on
$(-\infty, x_0 - r_{\mathrm{peak}}(2k, \varepsilon)]$. -/
theorem strictMonoOn_modifiedGaussian1d_Iic_left {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (x₀ : ℝ) :
    StrictMonoOn (modifiedGaussian1d (2 * k) ε x₀)
      (Iic (x₀ - peakRadius (2 * k) ε)) := by
  intro a ha b hb hab
  rw [← modifiedGaussian1d_even_symm k ε x₀ a, ← modifiedGaussian1d_even_symm k ε x₀ b]
  refine strictAntiOn_modifiedGaussian1d_Ici hk hε x₀ ?_ ?_ (by linarith)
  · exact mem_Ici.mpr (by linarith [mem_Iic.mp hb])
  · exact mem_Ici.mpr (by linarith [mem_Iic.mp ha])

/-- Value of `modifiedGaussian1d (2 * k) ε x₀` at the right peak $x_0 + r_{\mathrm{peak}}$. -/
theorem modifiedGaussian1d_add_peakRadius (k : ℕ) {ε : ℝ} (hε : 0 < ε) (x₀ : ℝ) :
    modifiedGaussian1d (2 * k) ε x₀ (x₀ + peakRadius (2 * k) ε) =
      ((k : ℝ) / (Real.exp 1 * ε ^ 2)) ^ k := by
  rw [modifiedGaussian1d_add, peakRadius_two_mul]
  have hsq : (Real.sqrt (k : ℝ) / ε) ^ 2 = (k : ℝ) / ε ^ 2 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hexp_arg : -(ε * (Real.sqrt (k : ℝ) / ε)) ^ 2 = -(k : ℝ) := by
    rw [mul_div_cancel₀ _ hε.ne', Real.sq_sqrt (Nat.cast_nonneg k)]
  rw [pow_mul, hsq, hexp_arg, show -(k : ℝ) = (k : ℕ) * (-1 : ℝ) by ring, Real.exp_nat_mul,
    Real.exp_neg, ← mul_pow, ← div_eq_mul_inv, div_div, mul_comm (ε ^ 2) (Real.exp 1)]

/-- Value of `modifiedGaussian1d (2 * k) ε x₀` at the left peak $x_0 - r_{\mathrm{peak}}$. -/
theorem modifiedGaussian1d_sub_peakRadius (k : ℕ) {ε : ℝ} (hε : 0 < ε) (x₀ : ℝ) :
    modifiedGaussian1d (2 * k) ε x₀ (x₀ - peakRadius (2 * k) ε) =
      ((k : ℝ) / (Real.exp 1 * ε ^ 2)) ^ k := by
  rw [modifiedGaussian1d_even_reflect (even_two_mul k)]
  exact modifiedGaussian1d_add_peakRadius k hε x₀

/-- **Peak value identity**: at both symmetric peak points $x_0 \pm r_{\mathrm{peak}}(2k,
\varepsilon)$, the even-degree 1D modified Gaussian kernel attains
$(k / (e \varepsilon^2))^k$. -/
theorem modifiedGaussian1d_at_peak (k : ℕ) {ε : ℝ} (hε : 0 < ε) (x₀ : ℝ) :
    modifiedGaussian1d (2 * k) ε x₀ (x₀ + peakRadius (2 * k) ε) =
        ((k : ℝ) / (Real.exp 1 * ε ^ 2)) ^ k ∧
      modifiedGaussian1d (2 * k) ε x₀ (x₀ - peakRadius (2 * k) ε) =
        ((k : ℝ) / (Real.exp 1 * ε ^ 2)) ^ k :=
  ⟨modifiedGaussian1d_add_peakRadius k hε x₀, modifiedGaussian1d_sub_peakRadius k hε x₀⟩

/-- **Global maximum bound**: for every even degree $2k$ ($k \ge 1$) and $\varepsilon > 0$,
`modifiedGaussian1d (2 * k) ε x₀ x` is globally bounded above by $(k / (e \varepsilon^2))^k$. -/
theorem modifiedGaussian1d_le_peak {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (x₀ x : ℝ) :
    modifiedGaussian1d (2 * k) ε x₀ x ≤ ((k : ℝ) / (Real.exp 1 * ε ^ 2)) ^ k := by
  have hr : 0 < peakRadius (2 * k) ε := peakRadius_pos (by omega) hε
  have hle_right : ∀ y : ℝ, x₀ ≤ y →
      modifiedGaussian1d (2 * k) ε x₀ y ≤ ((k : ℝ) / (Real.exp 1 * ε ^ 2)) ^ k := by
    intro y hy
    rw [← modifiedGaussian1d_add_peakRadius k hε x₀]
    rcases le_or_gt y (x₀ + peakRadius (2 * k) ε) with hle | hgt
    · exact (strictMonoOn_modifiedGaussian1d_Icc hk hε x₀).monotoneOn
        ⟨hy, hle⟩ ⟨by linarith, le_rfl⟩ hle
    · exact (strictAntiOn_modifiedGaussian1d_Ici hk hε x₀).antitoneOn
        le_rfl hgt.le hgt.le
  rcases le_or_gt x₀ x with hx | hx
  · exact hle_right x hx
  · rw [← modifiedGaussian1d_even_symm k ε x₀ x]
    exact hle_right (2 * x₀ - x) (by linarith)

/-- Global maximum bound expressed via `peakAmplitude (2 * k) ε`. -/
theorem modifiedGaussian1d_le_peakAmplitude {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    (x₀ x : ℝ) :
    modifiedGaussian1d (2 * k) ε x₀ x ≤ peakAmplitude (2 * k) ε := by
  rw [peakAmplitude_two_mul]
  exact modifiedGaussian1d_le_peak hk hε x₀ x

/-- **Uniqueness of the two symmetric global peaks**: for even degree $2k$ ($k \ge 1$) and
$\varepsilon > 0$, `modifiedGaussian1d (2 * k) ε x₀ x` achieves its global maximum
$(k / (e \varepsilon^2))^k$ if and only if $x = x_0 \pm r_{\mathrm{peak}}(2k, \varepsilon)$. -/
theorem modifiedGaussian1d_eq_peak_iff {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (x₀ x : ℝ) :
    modifiedGaussian1d (2 * k) ε x₀ x = ((k : ℝ) / (Real.exp 1 * ε ^ 2)) ^ k ↔
      x = x₀ + peakRadius (2 * k) ε ∨ x = x₀ - peakRadius (2 * k) ε := by
  have hr : 0 < peakRadius (2 * k) ε := peakRadius_pos (by omega) hε
  have hright : ∀ y : ℝ, x₀ ≤ y →
      (modifiedGaussian1d (2 * k) ε x₀ y = ((k : ℝ) / (Real.exp 1 * ε ^ 2)) ^ k ↔
        y = x₀ + peakRadius (2 * k) ε) := by
    intro y hy
    refine ⟨fun heq ↦ ?_, fun hy_eq ↦ hy_eq ▸ modifiedGaussian1d_add_peakRadius k hε x₀⟩
    rw [← modifiedGaussian1d_add_peakRadius k hε x₀] at heq
    rcases lt_trichotomy y (x₀ + peakRadius (2 * k) ε) with hlt | rfl | hgt
    · exact ((strictMonoOn_modifiedGaussian1d_Icc hk hε x₀ ⟨hy, hlt.le⟩
        ⟨by linarith, le_rfl⟩ hlt).ne heq).elim
    · rfl
    · exact ((strictAntiOn_modifiedGaussian1d_Ici hk hε x₀ le_rfl hgt.le hgt).ne heq).elim
  rcases le_or_gt x₀ x with hx | hx
  · rw [hright x hx]
    refine ⟨Or.inl, fun h ↦ h.elim id fun hsub ↦ ?_⟩
    exfalso
    linarith
  · have heq_symm : modifiedGaussian1d (2 * k) ε x₀ x =
        modifiedGaussian1d (2 * k) ε x₀ (2 * x₀ - x) :=
      (modifiedGaussian1d_even_symm k ε x₀ x).symm
    rw [heq_symm, hright (2 * x₀ - x) (by linarith)]
    constructor
    · intro h
      right
      linarith
    · rintro (hadd | hsub)
      · exfalso
        linarith
      · linarith

/-- **Unit shape-parameter peak-amplitude growth**: for $\varepsilon = 1$ and $1 \le k_1 < k_2$,
the even-degree peak amplitude satisfies $(k_1 / e)^{k_1} < (k_2 / e)^{k_2}$. -/
theorem peakAmplitude_unit_strictMono {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    ((k₁ : ℝ) / Real.exp 1) ^ k₁ < ((k₂ : ℝ) / Real.exp 1) ^ k₂ := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) / Real.exp 1) ^ k < (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
    intro k hk
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_three (by norm_num)
      have hlhs : ((1 : ℕ) : ℝ) / Real.exp 1 = Real.exp 1 / (Real.exp 1) ^ 2 := by
        push_cast
        field_simp [hexp_pos.ne']
      have hrhs : (((1 + 1 : ℕ) : ℝ) / Real.exp 1) ^ (1 + 1) = 4 / (Real.exp 1) ^ 2 := by
        push_cast
        ring
      rw [pow_one, hlhs, hrhs]
      exact div_lt_div_of_pos_right hexp_lt (sq_pos_of_pos hexp_pos)
    · have hk2' : 2 ≤ k := hk2
      have hbase_lt : (k : ℝ) / Real.exp 1 < ((k + 1 : ℕ) : ℝ) / Real.exp 1 := by
        refine div_lt_div_of_pos_right ?_ hexp_pos
        push_cast
        linarith
      have hpow_lt : ((k : ℝ) / Real.exp 1) ^ k < (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k :=
        pow_lt_pow_left₀ hbase_lt (div_nonneg (Nat.cast_nonneg k) hexp_pos.le) (by omega)
      have hratio_gt : 1 < ((k + 1 : ℕ) : ℝ) / Real.exp 1 := by
        rw [one_lt_div hexp_pos]
        have hk3 : (3 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 1)
        exact lt_of_lt_of_le Real.exp_one_lt_three hk3
      have hpow_pos : 0 < (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k :=
        pow_pos (div_pos (by positivity) hexp_pos) k
      calc ((k : ℝ) / Real.exp 1) ^ k
          < (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k := hpow_lt
        _ = (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k * 1 := (mul_one _).symm
        _ < (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k * (((k + 1 : ℕ) : ℝ) / Real.exp 1) :=
          mul_lt_mul_of_pos_left hratio_gt hpow_pos
        _ = (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := (pow_succ _ k).symm
  induction k₂ with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hk_lt | rfl
    · exact lt_trans (ih hk_lt) (hstep k (by omega))
    · exact hstep k₁ hk₁

/-- Reformulation of `peakAmplitude_unit_strictMono` in terms of `peakAmplitude (2 * k) 1`. -/
theorem peakAmplitude_two_mul_unit_strictMono {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    peakAmplitude (2 * k₁) 1 < peakAmplitude (2 * k₂) 1 := by
  simpa [peakAmplitude_two_mul] using peakAmplitude_unit_strictMono hk₁ hlt

/-- Numerical peak amplitude interval at $n = 8$ ($k = 4$) and $\varepsilon = 1$:
$4.68 < (4 / e)^4 < 4.70$. -/
theorem peakAmplitude_eight_unit_bounds :
    (4.68 : ℝ) < (4 / Real.exp 1) ^ 4 ∧ (4 / Real.exp 1) ^ 4 < 4.70 := by
  have hlo : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hhi : Real.exp 1 < 2.71829 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · have hq : (4 : ℝ) / 2.71829 < 4 / Real.exp 1 :=
      div_lt_div_of_pos_left (by norm_num) hexp_pos hhi
    have hpow : ((4 : ℝ) / 2.71829) ^ 4 < (4 / Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ hq (by norm_num) (by norm_num)
    exact lt_trans (by norm_num) hpow
  · have hq : (4 : ℝ) / Real.exp 1 < 4 / 2.71828 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hlo
    have hpow : (4 / Real.exp 1) ^ 4 < ((4 : ℝ) / 2.71828) ^ 4 :=
      pow_lt_pow_left₀ hq (div_nonneg (by norm_num) hexp_pos.le) (by norm_num)
    exact lt_trans hpow (by norm_num)

/-- Numerical peak bounds for `modifiedGaussian1d 8 1 x₀` at its right peak
$x_0 + r_{\mathrm{peak}}(8, 1)$. -/
theorem modifiedGaussian1d_eight_at_peak_bounds (x₀ : ℝ) :
    (4.68 : ℝ) < modifiedGaussian1d 8 1 x₀ (x₀ + peakRadius 8 1) ∧
      modifiedGaussian1d 8 1 x₀ (x₀ + peakRadius 8 1) < 4.70 := by
  simpa [modifiedGaussian1d_add_peakRadius 4 zero_lt_one x₀] using peakAmplitude_eight_unit_bounds

/-- Numerical peak amplitude interval at $n = 10$ ($k = 5$) and $\varepsilon = 1$:
$21.05 < (5 / e)^5 < 21.07$. -/
theorem peakAmplitude_ten_unit_bounds :
    (21.05 : ℝ) < (5 / Real.exp 1) ^ 5 ∧ (5 / Real.exp 1) ^ 5 < 21.07 := by
  have hlo : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hhi : Real.exp 1 < 2.71829 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · have hq : (5 : ℝ) / 2.71829 < 5 / Real.exp 1 :=
      div_lt_div_of_pos_left (by norm_num) hexp_pos hhi
    have hpow : ((5 : ℝ) / 2.71829) ^ 5 < (5 / Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ hq (by norm_num) (by norm_num)
    exact lt_trans (by norm_num) hpow
  · have hq : (5 : ℝ) / Real.exp 1 < 5 / 2.71828 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hlo
    have hpow : (5 / Real.exp 1) ^ 5 < ((5 : ℝ) / 2.71828) ^ 5 :=
      pow_lt_pow_left₀ hq (div_nonneg (by norm_num) hexp_pos.le) (by norm_num)
    exact lt_trans hpow (by norm_num)

/-- Numerical peak bounds for `modifiedGaussian1d 10 1 x₀` at its right peak
$x_0 + r_{\mathrm{peak}}(10, 1)$. -/
theorem modifiedGaussian1d_ten_at_peak_bounds (x₀ : ℝ) :
    (21.05 : ℝ) < modifiedGaussian1d 10 1 x₀ (x₀ + peakRadius 10 1) ∧
      modifiedGaussian1d 10 1 x₀ (x₀ + peakRadius 10 1) < 21.07 := by
  simpa [modifiedGaussian1d_add_peakRadius 5 zero_lt_one x₀] using peakAmplitude_ten_unit_bounds

end ModifiedGaussian1D

end Papers.arxiv_2503_05752
