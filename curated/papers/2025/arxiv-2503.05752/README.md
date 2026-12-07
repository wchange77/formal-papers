# Formalization of *A Modified Hermite Radial Basis Function for Accurate Interpolation*

Lean 4 formalization of the mathematical definitions, linear systems, nonsingularity and
derivative-order results, 1D modified Gaussian kernel analysis, structural degeneracy theorems, and
benchmark models from Amirhossein Fashamiha and David Salac, *A Modified Hermite Radial Basis
Function for Accurate Interpolation* (`arXiv:2503.05752`).

## Formalization Notes

All discrepancies below refer to *A Modified Hermite Radial Basis Function for Accurate
Interpolation* by Amirhossein Fashamiha and David Salac (`arXiv:2503.05752`). Each item includes a
compiling Lean counterexample on genuine Euclidean carriers satisfying the paper's standing
assumptions, together with the amended theorem in
`Papers/arxiv_2503_05752/Hermite.lean` and
`Papers/arxiv_2503_05752/HermiteNonsingularity.lean`.

### 1. Block `(2,3)` entry of the 2D HRBF linear system (Section 2.2, Eq. (7))

- **Source text (Section 2.2, Eq. (7))**: In Eq. (7), row 2 of the 2D HRBF matrix (corresponding to
  the $x$-derivative collocation equation $\partial_x s(\vec{x}_p) = (f_x)_p$) prints
  $\vec{A}_{yy}$ in the $(2,3)$ position:
  $[\vec{A}_x, \vec{A}_{xx}, \vec{A}_{yy}, \vec{P}_x]$.
- **Note**: Differentiating the 2D HRBF interpolant from Eq. (6) with respect to $x$ yields the
  mixed partial derivative $\partial_x \partial_y \phi(\|\vec{x} - \vec{x}_i\|) = (\vec{A}_{xy})_{p,i}$
  multiplying the $y$-gradient weights $\beta_i$, rather than $(\vec{A}_{yy})_{p,i}$. The printed
  `(2,3)` entry also breaks the symmetry with the `(3,2)` block $\vec{A}_{xy}$ in row 3.
- **Lean counterexample**: `Papers.arxiv_2503_05752.hrbf2dLiteralEq7_ne_hrbf2dGaussian` (in
  `Hermite.lean`) shows that for the two distinct nodes $x_0 = (0,0)$, $x_1 = (1,1)$ in
  `EuclideanSpace ℝ (Fin 2)` with $\varepsilon = 1$, $l = 0$, and $\beta = (0, 1)$, the `(2,3)`
  block entry $(0,1)$ of `hrbf2dLiteralEq7GaussianMatrix` equals $2 e^{-2}$ whereas the true mixed
  derivative is $4 e^{-2}$, so `(hrbf2dLiteralEq7GaussianMatrix 0 1 x *ᵥ v) r ≠ ∂_x s(x_0)`.
- **Formalized statement**: `hrbf2dGaussianMatrix` sets block `(2,3)` to `gauss2dAxyMatrix ε x`
  ($\vec{A}_{xy}$), proved equivalent to the collocation equations in
  `hrbf2dGaussianMatrix_mulVec_iff` (`Hermite.lean`).

### 2. Sign inconsistency between kernel-gradient columns and the polynomial constraint row (Section 2.2, Eqs. (6)–(7))

- **Source text (Section 2.2, Eqs. (6)–(7))**: Even after correcting block `(2,3)` to
  $\vec{A}_{xy}$, Eq. (6) writes $+\vec{b}_i \cdot \nabla \phi(\|\vec{x} - \vec{x}_i\|)$
  (differentiating with respect to the evaluation point $\vec{x}$), giving columns
  $+\vec{A}_x, +\vec{A}_y$ and $+\vec{A}_{xx}, +\vec{A}_{xy}, +\vec{A}_{yy}$ in rows 1–3 of
  Eq. (7), while row 4 keeps positive signs $[\vec{P}^T, \vec{P}_x^T, \vec{P}_y^T, \vec{0}]$. The
  paragraph immediately following Eq. (7) states that this matrix is nonsingular when distinct
  nodes are used.
- **Note**: In Wu's symmetric Hermite–Birkhoff formulation (Wu, 1992), the functional applied to
  the kernel's second argument $\vec{x}_i$ introduces a minus sign ($-\vec{A}_x, -\vec{A}_y$ and
  negated second derivatives $-\vec{A}_{xx}, -\vec{A}_{xy}, -\vec{A}_{yy}$ in columns 2–3),
  matching differentiating $p(\vec{x}_i)$ with `+` signs in row 4. Keeping $+\nabla \phi$ with
  $[\vec{P}^T, +\vec{P}_x^T, +\vec{P}_y^T, \vec{0}]$ flips the signs of columns 2–3 without
  flipping rows 2–3 relative to row 4, destroying the saddle-point symmetry needed for positive
  definiteness of the Gram block on the constraint kernel when $l \ge 1$. While
  `hrbf2dGaussianMatrix` remains nonsingular at degree $l = 0$ (where $P_x = P_y = 0$, proved in
  `isUnit_hrbf2dGaussianMatrix_zero`), it can be singular for $l = 1$ on injective,
  Hermite-unisolvent nodes.
- **Lean counterexample**: `Papers.arxiv_2503_05752.not_isUnit_hrbf2dGaussianMatrix_one` (in
  `HermiteNonsingularity.lean`) constructs $a \in (1, 2)$ (by the Intermediate Value Theorem on
  $g(a) = 2 - a^2 + e^{-a^2}(2a^4 - a^2 - 2)$) for which `x = ![!₂[0, 0], !₂[a, 0]]` is injective
  and satisfies `IsHermiteUnisolvent2d 1 x`, yet `hrbf2dGaussianMatrix 1 1 x` has a nontrivial null
  vector and is singular (`¬ IsUnit (hrbf2dGaussianMatrix 1 1 x)`).
- **Amended formulations** (in `HermiteNonsingularity.lean`):
  - Keeping $+\nabla \phi$ in Eq. (6) and negating the derivative constraint blocks in row 4 to
    $[\vec{P}^T, -\vec{P}_x^T, -\vec{P}_y^T, \vec{0}]$ gives `hrbf2dGaussianSignRepairedMatrix`,
    proved invertible for all $\varepsilon \neq 0$ on injective Hermite-unisolvent nodes in
    `isUnit_hrbf2dGaussianSignRepairedMatrix`.
  - Equivalently, negating columns 2–3 yields Wu's symmetric matrix
    `hrbf2dGaussianSymSaddleMatrix`, whose upper-left block `hrbf2dGaussianSymGramMatrix` is
    positive definite (`posDef_hrbf2dGaussianSymGramMatrix`) and whose invertibility is proved in
    `isUnit_hrbf2dGaussianSymSaddleMatrix_iff`.

### 3. Hermite unisolvency hypothesis omitted from the nonsingularity claim (Section 2.2, Eq. (7))

- **Source text (Section 2.2, following Eq. (7))**: "Micchelli's Theorem guarantees that the
  interpolation matrix in Eq. (7) is non-singular for various classes of RBFs when distinct nodes
  are used in the dataset."
- **Note**: For polynomial augmentation degree $l = 0$ (constant polynomials), distinctness
  with at least one node guarantees unisolvency (`isHermiteUnisolvent2d_zero_of_nonempty` and
  `isUnit_hrbf2dGaussianMatrix_zero`). For $l \ge 1$, distinct nodes alone do not prevent a
  nonzero polynomial $p \in \Pi_l(\mathbb{R}^2)$ from vanishing together with $\partial_x p$ and
  $\partial_y p$ at every node; any such $p$ produces a nontrivial null vector $(0, \lambda)$ in
  both Wu's repaired symmetric saddle-point system and the sign-repaired or literal matrices.
- **Lean counterexample**:
  `Papers.arxiv_2503_05752.not_isUnit_hrbf2dGaussianSymSaddleMatrix_collinear_two` (in
  `HermiteNonsingularity.lean`) exhibits three pairwise distinct collinear nodes
  `x = fun i ↦ !₂[(i : ℝ), 0]` ($i \in \mathrm{Fin}\,3$) with $l = 2$ and $\varepsilon = 1$, where
  $p(x, y) = y^2 \in \Pi_2(\mathbb{R}^2)$ vanishes along with $\nabla p$ on $y = 0$, so
  `Function.Injective x` holds while `¬ IsHermiteUnisolvent2d 2 x` and
  `¬ IsUnit (hrbf2dGaussianSymSaddleMatrix 2 1 x)`.
- **Formalized statement**: `isUnit_hrbf2dGaussianSymSaddleMatrix_iff` (`HermiteNonsingularity.lean`)
  proves that for any $\varepsilon \neq 0$ and any finite injective node family `x`, Wu's symmetric
  saddle-point matrix `hrbf2dGaussianSymSaddleMatrix l ε x` is invertible if and only if
  `IsHermiteUnisolvent2d l x`.

## Source & Attribution

- **Title**: *A Modified Hermite Radial Basis Function for Accurate Interpolation*
- **Author(s)**: Amirhossein Fashamiha, David Salac
- **Copyright**: Copyright © 2025 Amirhossein Fashamiha, David Salac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05752 (`arXiv:2503.05752`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Unformalized empirical numerical studies**: Sections 3.2, 4, and 5 of the paper report
  double-precision Matlab numerical experiments and plots comparing interpolation errors, condition
  numbers, and unknown counts on minimum-energy and Halton point sets across shape parameters and
  domain radii. Those floating-point experiments are outside the formal mathematical statements and
  are not simulated in Lean; the corresponding analytical objects (test functions, exact partial
  derivatives, polynomial subspace membership, discrete $L_\infty$ error, unknown count $3N + M$,
  and node-count admissibility $M \le N$) are formalized in `Benchmarks.lean`.
- **Source discrepancies**: Three statement discrepancies in Section 2.2 (Eqs. (6)–(7)) are
  documented with compiling Lean counterexamples and adjusted formulations in
  `## Formalization Notes`.

## Module Map

| Module / File | Paper Sections & Equations | Contents |
|:--- |:--- |:--- |
| [`Kernels.lean`](Papers/arxiv_2503_05752/Kernels.lean) | Secs. 2, 2.1, 3, 3.1 (Eqs. (1)–(5), (11)–(12), Table 1) | Table 1 radial profiles (`gaussianProfile`, `phsOddProfile`, `phsLogProfile`, `multiquadricProfile`, `invMultiquadricProfile`, `invQuadricProfile`, `besselProfile`); standard and polynomial-augmented RBF systems and Gaussian unique solvability (`posDef_rbfMatrix_gaussian`, `existsUnique_polyAugSaddlePoint_gaussian`); exact 1D modified Gaussian derivative, monotonicity/anti-monotonicity around symmetric peaks $x_0 \pm \sqrt{k}/\varepsilon$, global maximum $(k/(e\varepsilon^2))^k$, peak-shift and unit-amplitude growth, and $n = 8, 10$ bounds (`peakAmplitude_eight_unit_bounds`, `peakAmplitude_ten_unit_bounds`). |
| [`Hermite.lean`](Papers/arxiv_2503_05752/Hermite.lean) | Sec. 2.2 (Eqs. (6)–(7)) | General $d$-D HRBF interpolant and Gaussian Fréchet derivative/gradient (`hrbfInterpolant`, `hasGradientAt_gaussianProfile_norm`); 2D Gaussian and polynomial partial-derivative matrices and linear-system equivalence (`hrbf2dGaussianMatrix_mulVec_iff`); literal `(2,3)`-block discrepancy (`hrbf2dLiteralEq7_ne_hrbf2dGaussian`). |
| [`HermiteNonsingularity.lean`](Papers/arxiv_2503_05752/HermiteNonsingularity.lean) | Sec. 2.2 (Eqs. (6)–(7), nonsingularity claim) | Fourier-IBP proof of positive definiteness for Wu's symmetric Gram matrix (`posDef_hrbf2dGaussianSymGramMatrix`); exact Hermite-unisolvency characterization (`isUnit_hrbf2dGaussianSymSaddleMatrix_iff`); sign-repaired and $l = 0$ invertibility (`isUnit_hrbf2dGaussianSignRepairedMatrix`, `isUnit_hrbf2dGaussianMatrix_zero`); counterexamples (`not_isUnit_hrbf2dGaussianMatrix_one`, `not_isUnit_hrbf2dGaussianSymSaddleMatrix_collinear_two`). |
| [`ModifiedHermite.lean`](Papers/arxiv_2503_05752/ModifiedHermite.lean) | Sec. 2.3 (Eqs. (8)–(10)) | General $d$-D and 2D MHRBF interpolants (`mhrbfInterpolant`, `mhrbf2dInterpolant`); Hadamard-product block system (`hadamard`, `mhrbfM`/`N`/`Q`/`Mx`/`My`/`Nx`/`Qy`, `mhrbf2dNoPolyGaussianMatrix`, `mhrbf2dGaussianMatrix`, `mhrbfHermitePolyConstraint`); first-derivative sufficiency and linear-system equivalence (`hasDerivAt_mhrbf2dInterpolant_x`/`_y`, `mhrbf2dGaussianMatrix_mulVec_iff`, `abs_deriv_gaussianProfile_norm_x_le`, `deriv_deriv_gaussianProfile_norm_x`). |
| [`ModifiedHermiteNonsingularity.lean`](Papers/arxiv_2503_05752/ModifiedHermiteNonsingularity.lean) | Sec. 2.3 (Eqs. (8)–(10)) | Structural singularities (1-node zero, 2-node Euler homogeneity, axis-aligned) and 3-node $n = 4, \varepsilon = 1$ invertibility witnesses (`isUnit_mhrbf2dNoPolyGaussianMatrix_three_witness`, `existsUnique_mhrbf2dNoPoly_three_witness`, `isUnit_mhrbf2dGaussianMatrix_zero_three_witness`). |
| [`Benchmarks.lean`](Papers/arxiv_2503_05752/Benchmarks.lean) | Secs. 3.2, 5.1, 5.3 (Eqs. (13)–(14)) | Oscillatory trigonometric and Six-Hump Camelback benchmark functions with exact partial derivatives (`trigTestFun`, `sixHumpCamelback`, `hasDerivAt_trigTestFun_x`/`_y`, `hasDerivAt_sixHumpCamelback_x`/`_y`), polynomial-subspace membership (`sixHumpCamelback_mem_euclideanPolySubspace`), discrete $L_\infty$ error (`discreteLInfError`), unknown count (`mhrbfUnknownCount`), and admissibility (`IsAdmissibleNodeCount`). |
| [`../arxiv_2503_05752.lean`](Papers/arxiv_2503_05752/) | Umbrella module | Re-exports `Kernels`, `Hermite`, `HermiteNonsingularity`, `ModifiedHermite`, `ModifiedHermiteNonsingularity`, and `Benchmarks`. |

## Verification

Built and checked with scoped `lake build`,
`lake exe runLinter --no-build`,
`lake exe module-system Papers.arxiv_2503_05752`, and
`lake exe axioms --module Papers.arxiv_2503_05752` (using only standard Lean axioms: `propext`,
`Classical.choice`, and `Quot.sound`).
