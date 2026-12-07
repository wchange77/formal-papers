# Weighted Least Squares Subdivision Schemes for Noisy Data on Triangular Meshes

Lean 4 formalization of Costanza Conti, Sergio López-Ureña, and Dionisio F. Yáñez,
*Weighted least squares subdivision schemes for noisy data on triangular meshes*
(`arXiv:2507.18976v2`, dated 2026-02-02).

## Formalization Notes

The notes below record mathematical discrepancies identified in the LaTeX source
`BivariateforNoisy_arxiv.tex` of Costanza Conti, Sergio López-Ureña, and
Dionisio F. Yáñez, *Weighted least squares subdivision schemes for noisy data on triangular meshes*,
`arXiv:2507.18976v2` (dated 2026-02-02), together with their
verified Lean 4 counterexamples on paper carriers and amended theorems under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Unscaled Stencil Radius in Section 4.2

- **Source location**: Section 4.2, the uniform-grid stencil display and Lemma 4.1 (`BivariateforNoisy_arxiv.tex`).
- **Statement in source**: The displayed uniform-grid stencil definition in Section 4.2 writes
  $$\mathcal{B}^{k+1,\boldsymbol{\ell}} := \{ \mathbf{i} \in \mathbb{Z}^2 : \|\mathbf{v}^{k+1}_{\boldsymbol{\ell}} - \mathbf{v}^k_{\mathbf{i}}\| < L \}, \qquad w^{k+1,\boldsymbol{\ell}}_{\mathbf{i}} = W\!\left(\frac{\|\mathbf{v}^{k+1}_{\boldsymbol{\ell}} - \mathbf{v}^k_{\mathbf{i}}\|}{2^{-k} L}\right),$$
  omitting the dyadic factor $2^{-k}$ from the stencil radius while retaining $2^{-k} L$ in the
  denominator of $w^{k+1,\boldsymbol{\ell}}_{\mathbf{i}}$ (compare Section 3.2, where the $L$-ball
  stencil definition uses $2^{-k} L$). Similarly, the displayed vertex-difference identity in
  Lemma 4.1 writes
  $\mathbf{v}^{k+1}_{\boldsymbol{\ell}} - \mathbf{v}^k_{\mathbf{i}} = \mathbf{v}^{k+1}_{\bar{\boldsymbol{\ell}}} - \mathbf{v}^k_{\mathbf{i} - \dot{\boldsymbol{\ell}}}$,
  whereas scaling to level $0$ introduces a factor $2^{-k}$ as used in the proof of Theorem 4.1.
- **Discrepancy and counterexample**: Under the literal unscaled condition
  $\|\mathbf{v}^{k+1}_{\boldsymbol{\ell}} - \mathbf{v}^k_{\mathbf{i}}\| < L$, the index stencil
  expands by a factor of $2^k$ at each subdivision step rather than remaining level-independent,
  and $w^{k+1,\boldsymbol{\ell}}_{\mathbf{i}}$ evaluates $W$ at arguments $\ge 1$ outside $[0, 1)$.
  On the triangular-rectangular grid `rectGrid` (whose diameter is $\sqrt{2}$) with bandwidth
  $L = \frac{8}{5} > \sqrt{2}$, the index $(2, 0)$ satisfies
  $\|\mathbf{v}^2_{(0,0)} - \mathbf{v}^1_{(2,0)}\| = 1 < \frac{8}{5}$ at level $k = 1$ (giving
  weight argument $\frac{1}{2^{-1} \cdot 8/5} = \frac{5}{4} \notin [0, 1)$), whereas at level
  $k = 0$ one has $\|\mathbf{v}^1_{(0,0)} - \mathbf{v}^0_{(2,0)}\| = 2 > \frac{8}{5}$.
  This is proved in `Papers.arxiv_2507_18976.erratum_unscaled_stencil_disproof`
  (`Papers/arxiv_2507_18976/ErrataStencilMasks.lean`).
- **Formalization**: `Papers.arxiv_2507_18976.uniformStencil`
  (`Papers/arxiv_2507_18976/UniformConvergence.lean`) uses the scaled radius $2^{-k} L$ matching
  Section 3.2, under which `vertex_sub_eq_parity`, `lem_parity`, `uniformStencil_eq_image_parity`,
  and Theorem 4.1 (`tmh_uniform`) hold unconditionally.

---

### 2. Intermediate Multistep Operator Bound in Section 4.4

- **Source location**: Section 4.4, Proof of Proposition 4.2, the displayed intermediate multistep
  operator bound (`BivariateforNoisy_arxiv.tex`).
- **Statement in source**: From linearity and uniform convergence of the subdivision scheme for
  arbitrary initial data attached to $T^0$, the proof asserts that there exists $D \ge 1$ such that
  $$\left\| \left(\prod_{l=k-k_1}^k S_l\right) F_{k-k_1} \right\|_\infty \le D \|F_{k-k_1}\|_\infty \qquad \forall\, 0 \le k_1 \le k.$$
- **Discrepancy and counterexample**: Convergence for arbitrary initial data on the coarse mesh
  $V^0$ bounds only the full products $\prod_{l=0}^k S_l$ starting at level $0$ ($k_1 = k$), whose
  intermediate states lie in the finite-dimensional subspace $\bigl(\prod_{l=0}^{m-1} S_l\bigr)(\mathbb{R}^{V^0}) \subseteq \mathbb{R}^{V^m}$.
  For $k_1 < k$ (starting at level $m = k - k_1 \ge 1$), the operator $\prod_{l=m}^k S_l$ acts on
  data $F_m$ outside that subspace and need not be uniformly bounded. On `unitRightTriangulation`
  ($V^0 = \{(0,0), (1,0), (0,1)\}$, diameter $\sqrt{2}$) with continuous positive weight
  `counterexW` on $[0, 1)$ and bandwidth $L = \frac{31}{20} > \sqrt{2}$:
  1. Every initial datum $z_0$ on $V^0$ is interpolated by a unique affine polynomial, so the
     scheme converges identically from $k = 0$ for all data on $V^0$
     (`Papers.arxiv_2507_18976.unitRightTriangulation_converges_all_data`).
  2. Yet for the $C^\infty$ bounded-derivative function
     `counterexF` ($F(x, y) = \frac{(x - y)(6 - 7(x + y))}{1 + x^2 + y^2}$, proved $C^2$ with
     globally bounded derivatives up to order $2$ in `counterexF_contDiff_and_bounded`), the
     iterates starting at level $k_1 = 1$ satisfy global scale-invariant negative-weight
     recurrences at $(2^{-m}, 0)$ and $(2 \cdot 2^{-m}, 0)$ with spectral growth exceeding
     $(\frac{13}{10})^{m-1}$, disproving the intermediate multistep bound both at $h = 1$ and at
     every scale $h \in (0, 1]$ (`Papers.arxiv_2507_18976.erratum_boundS_disproof` in
     `Papers/arxiv_2507_18976/ErrataBoundS.lean`).
- **Formalization**: Proposition 4.2 itself holds as stated without additional hypotheses
  (`Papers.arxiv_2507_18976.approximation_order_finite` in
  `Papers/arxiv_2507_18976/Approximation.lean`): by linear reproduction
  (`subdivIter_affine_reproduction`), subtracting the first-order Taylor polynomial of $F$ around
  each target vertex reduces the global error directly to the level-$0$ uniform operator bound
  (`exists_uniform_sup_bound_of_converges`, i.e., the $k_1 = k$ case of the multistep bound)
  applied to the quadratic Taylor remainder on $V^0$.

---

### 3. Convex-Hull Boundary Obstruction to Global Strict Contraction in Section 4.6

- **Source location**: Section 4.6 (*Denoising capability*), Remark 4.1 (`BivariateforNoisy_arxiv.tex`).
- **Statement in source**: Remark 4.1 observes that if $|\mathcal{B}^{1,\ell}| > 1$ for all $\ell$
  and $\alpha^{1,\ell}_i > 0$ for all $i, \ell$, then
  $\theta = \max_\ell \sum_{i \in \mathcal{B}^{1,\ell}} (\alpha^{1,\ell}_i)^2 < 1$, concluding
  that *"the noise reduction is guaranteed, provided that $L$ is large enough to have
  $|\mathcal{B}^{1,\ell}| > 1$ $\forall \ell$"*.
- **Discrepancy and counterexample**: On unbounded uniform grids, central symmetry makes every
  stencil weight strictly positive and $\theta < 1$ holds globally (`thetaUniform_lt_one` in
  `Papers/arxiv_2507_18976/Denoising.lean`). On any *finite* triangulation $T$ satisfying the
  standing well-posedness conditions $d(T^0) < L$ and $W > 0$ on $[0, 1)$, however, let
  $\mathbf{v}_{\max} \in V^0 \subseteq V^1$ maximize $\|\mathbf{v}\|^2$ over the finite vertex set
  $V^0$. Degree-$1$ polynomial reproduction forces $\sum_{i \in \mathcal{B}^{1,\mathbf{v}_{\max}}} \alpha_i = 1$
  and $\sum_{i \in \mathcal{B}^{1,\mathbf{v}_{\max}}} \alpha_i \mathbf{v}_i = \mathbf{v}_{\max}$.
  Whenever the level-$0$ subdivision weights are nonnegative, this extreme-point identity forces
  $\alpha_{\mathbf{v}_{\max}} = 1$ and $\alpha_i = 0$ for every $\mathbf{v}_i \neq \mathbf{v}_{\max}$
  in $\mathcal{B}^{1,\mathbf{v}_{\max}}$ (which contains at least three non-collinear vertices),
  so global strict positivity across all $\ell \in V^1$ cannot occur on any finite mesh and the
  global maximum over $V^1$ satisfies $\theta = 1$. This is proved for every finite triangulation
  in `Papers.arxiv_2507_18976.thetaFinite_eq_one_of_nonneg` and
  `Papers.arxiv_2507_18976.not_forall_lBallAlpha_pos`, and instantiated on
  `unitRightTriangulation` at $L = \frac{3}{2}$ in `unitRightTriangulation_corner_theta_eq_one`
  (`Papers/arxiv_2507_18976/Denoising.lean`).
- **Formalization**: `Papers.arxiv_2507_18976.sum_lBallAlpha_sq_lt_one`,
  `Papers.arxiv_2507_18976.thetaFiniteOn_lt_one`, and
  `Papers.arxiv_2507_18976.denoising_variance_le_level_one_on` establish strict variance
  contraction $\theta_S < 1$ over any nonempty subset $S \subseteq V^1$ of interior vertices with
  multi-point stencils and strictly positive weights, witnessed on the $6$-triangle regular hexagon
  mesh `hexagonTriangulation` at its interior center $(0, 0)$ where $\theta_{\{(0,0)\}} = \frac{1}{7} < 1$
  (`hexagonTriangulation_interior_theta_lt_one`), alongside global $\theta < 1$ on uniform grids
  (`thetaUniform_lt_one`).

---

### 4. Bandwidth Lower Bound and Missing $\frac{1}{72}$ Prefactor in Section 5.2

- **Source location**: Section 5.2 (*Triangular-rectangular grid*, `BivariateforNoisy_arxiv.tex`).
- **Statement in source**: Section 5.2 sets $\frac{3}{2} < L < \frac{\sqrt{13}}{2}$ for the
  $7 \times 7$ triangular-rectangular masks under $W(\cdot) = 1$ and $W(\cdot) = 1 - \cdot$, and
  displays the hat-weight mask $\mathbf{a}$ with entries $a, \dots, h$ without an overall
  $\frac{1}{72}$ prefactor while stating that all coefficients are positive for
  $\frac{3}{2} < L < \frac{\sqrt{13}}{2}$.
- **Discrepancy and counterexample**:
  1. At diagonal-insertion sites (parity $(1, 1)$, refined vertex $(\frac{1}{2}, \frac{1}{2})$),
     the eight outer stencil points $(2, 0), (2, 1), (-1, 0), (-1, 1), (0, 2), (1, 2), (0, -1), (1, -1)$
     lie at Euclidean distance $\sqrt{(3/2)^2 + (1/2)^2} = \frac{\sqrt{10}}{2} \approx 1.5811 > \frac{3}{2}$.
     For any $\frac{3}{2} < L \le \frac{\sqrt{10}}{2}$ (such as $L = \frac{31}{20}$), those eight
     points drop out of the $L$-ball stencil, leaving only the four unit-square corners with
     weights $\frac{1}{4} \neq \frac{6}{72}$, and the displayed formula
     $a = -\frac{18(2L - \sqrt{10})}{\sqrt{2} - 6L + 2\sqrt{10}}$ becomes strictly negative
     (`rectHatRawA (31 / 20) < 0`).
  2. On the valid range $\frac{\sqrt{10}}{2} < L < \frac{\sqrt{13}}{2}$ (for example $L = \frac{7}{4}$),
     the unnormalized entries $a, \dots, h$ in Section 5.2 sum on each of the four parity
     sub-masks to $72$ rather than $1$, differing from `uniformAlpha` by the omitted factor
     $\frac{1}{72}$.
  Both facts are proved in `Papers.arxiv_2507_18976.erratum_rect_range_and_norm_disproof`
  (`Papers/arxiv_2507_18976/ErrataStencilMasks.lean`) as well as
  `rect_range_erratum_const_counterexample`, `rect_range_erratum_hat_counterexample`, and
  `rect_hat_unnormalized_sum_erratum` (`Papers/arxiv_2507_18976/RegularMasks.lean`).
- **Formalization**: `Papers.arxiv_2507_18976.rect_const_mask_eq`,
  `Papers.arxiv_2507_18976.rect_hat_mask_eq`, and `Papers.arxiv_2507_18976.rect_hat_mask_pos`
  (`Papers/arxiv_2507_18976/RegularMasks.lean`) establish the exact $7 \times 7$ mask formulas and
  strict coefficient positivity on the sharp bandwidth interval
  $\frac{\sqrt{10}}{2} < L < \frac{\sqrt{13}}{2}$ with the $\frac{1}{72}$ factor included in
  `rectHatCoeffs`.

## Source & Attribution

- **Title**: *Weighted least squares subdivision schemes for noisy data on triangular meshes*
- **Author(s)**: Costanza Conti, Sergio López-Ureña, Dionisio F. Yáñez
- **Copyright**: Copyright © 2026 Costanza Conti, Sergio López-Ureña, Dionisio F. Yáñez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18976v2 (`arXiv:2507.18976v2`, dated 2026-02-02); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations reside in `namespace Papers.arxiv_2507_18976` and are exported through `Papers/arxiv_2507_18976.lean`.
- **Coverage boundary**: Sections 2–5 and the mathematical formulations, reproduction properties, least-squares existence/uniqueness theorems, discrete error metrics, and 3D local-frame surface subdivision rules of Sections 6.1–6.3 are formalized in full, including explicit rational mask parameter verifications ($L = \frac{16}{10}$ on `equilateralGrid` and $L = \frac{7}{4}$ on `rectGrid`) and Figure 4 (negative-weight stencil configuration). Empirical floating-point benchmark tables, timing comparisons, and rendered mesh plots in Section 6 are numerical experiments rather than mathematical theorems.

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2507_18976/WLS.lean` | Section 3.1, Figure 4 | Degree-$1$ bivariate WLS objective (`wlsObjective`), $3 \times 3$ normal equations (`normalMatrix`), Cauchy–Binet multilinearity expansions (`muCoeff_eq_sum_lt_det`, `det_normalMatrix_eq_sum_lt_lt`), non-collinear positivity (`det_normalMatrix_pos_of_noncollinear`), unique minimizer and affine reproduction (`existsUnique_isMinimizer_wlsObjective`, `wlsEval_affine_reproduction`), balanced first-moment Shepard formula (`wlsAlpha_eq_div_sum_of_firstMoment_zero`), $0$-homogeneity (`wlsAlpha_homog_scale`), and negative-weight witness (`negative_weights_witness`). |
| `Papers/arxiv_2507_18976/Triangulation.lean` | Sections 2, 3.2, 3.3, 4.3 | Planar finite triangulations (`FiniteTriangulation`), $1$-to-$4$ dyadic midpoint refinement (`refineMesh`, `iterRefine`), diameter halving (`meshDiam_iterRefine`), $L$-ball stencils (`lBallStencil`), positive denominators when $d(T^0) < L$ (`wlsDenom_lBallStencil_pos`), scale invariance (`subdivIter_scale_invariant`), stepwise and iterated $\Pi_1$ reproduction (`subdivStep_affine_reproduction`, `subdivIter_affine_reproduction`), and radial weight families (`weightConst`, `weightHat`, `weightGauss`). |
| `Papers/arxiv_2507_18976/UniformConvergence.lean` | Section 4.2 | Uniform triangular lattices (`UniformGrid`, `rectGrid`, `equilateralGrid`), parity shift invariance (`lem_parity`, `uniformStencil_eq_image_parity`), central-symmetry first-moment cancellation (`lem_sum_weights`), positive Shepard weights (`tmh_uniform`), and unconditional $C^0$ uniform convergence on bounded data and on compact sets (`uniformSubdivIter_converges_bounded`, `uniformSubdivIter_converges_compact`). |
| `Papers/arxiv_2507_18976/Approximation.lean` | Section 4.4 | Uniform $\ell^1$ weight bound (`exists_l1_bound_lBallAlpha`), $O((2^{-k} h)^2)$ stepwise approximation (`step_approximation_finite`, `step_approximation_uniform`), uniform operator boundedness from level-$0$ convergence (`exists_uniform_sup_bound_of_converges`), and $O(h^2)$ second-order approximation (`approximation_order_finite`, `approximation_order_uniform`). |
| `Papers/arxiv_2507_18976/Denoising.lean` | Section 4.6 | Signal-plus-noise linearity, mean-zero preservation, variance contraction factors (`thetaFinite`, `thetaFiniteOn`, `thetaUniform`), iterated variance contraction (`denoising_variance_le_finite`, `denoising_variance_le_uniform`), combined $O(h^4) + \theta \sigma^2$ MSE bounds (`denoising_mse_bound_finite`, `denoising_mse_bound_uniform`), convex-hull boundary analysis (`thetaFinite_eq_one_of_nonneg`), and Rademacher i.i.d. witnesses (`hexagonTriangulation_interior_theta_lt_one`, `equilateralGrid_denoising_witness`, `rectGrid_denoising_witness`). |
| `Papers/arxiv_2507_18976/RegularMasks.lean` | Section 5 | $7 \times 7$ subdivision mask matrices (`subdivMaskMatrix`), closed-form constant-weight and hat-weight masks on `equilateralGrid` ($3/2 < L < \sqrt{3}$) and `rectGrid` ($\sqrt{10}/2 < L < \sqrt{13}/2$), strict positivity, non-separability (`equilateral_not_separable`, `rect_not_separable`), and benchmark verifications (`equilateral_benchmark_L_16_10`, `rect_benchmark_L_7_4`). |
| `Papers/arxiv_2507_18976/ComparisonMethods.lean` | Sections 6.1–6.3 | Moving least squares / LLR (`mlsApprox_isMinimizer`, `mlsApprox_affine_reproduction`), generalized Shepard (`shepardApprox_eq_argmin_const`), least-squares RBF and tensor-product B-splines (`existsUnique_rbfLeastSquares_of_fullRank`, `existsUnique_tpbsLeastSquares_of_fullRank`), discrete error norms (`errL2_le_errLInf`), and 3D local-frame surface subdivision (`LocalFrame3D`, `surfaceSubdivStep_plane_reproduction`). |
| `Papers/arxiv_2507_18976/ErrataStencilMasks.lean` | Sections 4.2, 5.2 | Counterexamples for the unscaled uniform-grid stencil display in Section 4.2 (`erratum_unscaled_stencil_disproof`) and the Section 5.2 bandwidth lower bound / missing $\frac{1}{72}$ hat-mask prefactor (`erratum_rect_range_and_norm_disproof`). |
| `Papers/arxiv_2507_18976/ErrataBoundS.lean` | Section 4.4 | Counterexample on `unitRightTriangulation` disproving the intermediate multistep operator bound in the proof of Proposition 4.2 for $k_1 < k$ (`erratum_boundS_disproof`), while Proposition 4.2 holds in full (`approximation_order_finite`). |
