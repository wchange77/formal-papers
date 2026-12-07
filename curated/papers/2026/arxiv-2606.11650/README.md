# Structure-Preserving Neural Surrogates with Tractable Uncertainty Quantification (`arXiv:2606.11650v1`)

Lean 4 formalization of *Structure-Preserving Neural Surrogates with Tractable Uncertainty Quantification* by Handi Zhang, Adrienne M. Propp, Brooks Kinch, Houman Owhadi, and Nathaniel Trask (`arXiv:2606.11650v1`).

## Formalization Notes

The notes below record two statement discrepancies in the compiled source of `arXiv:2606.11650v1` (*Structure-Preserving Neural Surrogates with Tractable Uncertainty Quantification* by Handi Zhang, Adrienne M. Propp, Brooks Kinch, Houman Owhadi, and Nathaniel Trask), together with the corresponding Lean 4 repairs and compiling genuine-carrier counterexamples.

### 1. Proposition 3.5 (Section 3.3, `arXiv:2606.11650v1`)

- **Compiled statement and proof**: Equation (3.10) asserts the unprojected subspace inclusion
  $$\nabla \cdot \mathcal{W}^1 \subseteq \mathcal{W}^0$$
  for the coarse flux space $\mathcal{W}^1 = \mathrm{span}\{\psi_a^1\}_{a=1}^{N_1}$ (Proposition 3.2) and coarse scalar space $\mathcal{W}^0 = \mathrm{span}\{\psi_i^0\}_{i=1}^{N_0}$ (Proposition 3.1), followed by surjectivity of the coarse divergence onto $\mathcal{W}^0$ under the boundary rank condition (Proposition 3.4). The proof expands $\psi_{ij}^1 = \sum_{a,b} W_{ia} W_{jb} \phi_{ab}^{\mathrm{RT}_0}$ over all ordered cell pairs $(a, b)$ using $\nabla \cdot \phi_{ab}^{\mathrm{RT}_0} = \phi_b^{P_0} - \phi_a^{P_0}$ to obtain $m_i \psi_j^0 - m_j \psi_i^0 \in \mathcal{W}^0$, and then proves Galerkin $L^2$-projected surjectivity $(\nabla \cdot v, \psi_k^0)_\Omega = (q, \psi_k^0)_\Omega$ (Eq. (3.17)) whenever $\mathrm{rank}(D) = N_0$.
- **Discrepancy on sparse simplicial meshes**: As defined in Proposition 3.2 (Eqs. (3.6)–(3.7)) and noted in Remark 3.3, mesh $\mathrm{RT}_0$ basis functions exist only across adjacent fine mesh facets $e \in \mathcal{E}_{\mathrm{int}}$ (so $\phi_{ab}^{\mathrm{RT}_0} = 0$ when cells $a$ and $b$ do not share an interior facet), and boundary coarse 1-forms $\psi_{i,\gamma}^{1,\mathrm{bc}} = \sum_{e \in \mathcal{E}_\gamma} W_{i, K(e)} \phi_e^1$ weight only boundary-adjacent fine cells. When $N_{\mathrm{cell}} > N_0$, the missing non-adjacent cell pairs break the algebraic factorization into $\mathrm{span}\{\psi_i^0\}$, so unprojected $\nabla \cdot \mathcal{W}^1 \subseteq \mathcal{W}^0$ does not hold in general, whereas Galerkin $L^2$-projected surjectivity (Eq. (3.17)) holds unconditionally under $\mathrm{rank}(D) = N_0$.
- **Compiling counterexample on genuine carriers**: `Papers.arxiv_2606_11650.threeCell_joint_surjectivity_and_counterexample` (with `not_div_coarseInteriorPairForm_threeCell_mem` and `not_div_coarseBoundaryOneForm_threeCell_mem` in `Papers/arxiv_2606_11650/DivergenceSurjectivity.lean`) constructs the three-cell 1D `SobolevDiv.HDiv` / $dgP_0$ mesh on $\Omega = (0, 3)$ with strictly positive PoU weight matrix
  $$W = \begin{bmatrix} 3/4 & 1/3 & 1/4 \\ 1/4 & 2/3 & 3/4 \end{bmatrix},$$
  verifies all standing assumptions simultaneously (`IsPoUWeightMatrix`, $\sum_a \phi_a^{P_0} = 1$, boundary divergence localization, outward orientation $\beta_e^\gamma = 1 > 0$, positive-definite aggregate boundary Gram matrix $G_\partial = \begin{bmatrix} 5/8 & 3/8 \\ 3/8 & 5/8 \end{bmatrix} \succ 0$, $\mathrm{rank}(D) = 2$, and $M_0 \succ 0$), and proves that neither $\nabla \cdot \psi_{0,1}^{1,\mathrm{int}}$ (under either fine interior edge orientation convention) nor $\nabla \cdot \psi_{0,0}^{1,\mathrm{bc}}$ belongs to $\mathcal{W}^0$.
- **Formalized repairs (`Papers/arxiv_2606_11650/DivergenceSurjectivity.lean`)**:
  1. Fine-scale inclusion $\nabla \cdot \mathcal{W}^1 \subseteq Q_h^f$ (`div_mem_fineScalarSpace_of_mem_coarseFluxSpace`);
  2. Dense all-pairs Whitney identity $\nabla \cdot \sum_{a,b} W_{ia} W_{jb} \phi_{ab}^{\mathrm{RT}_0} = m_i \psi_j^0 - m_j \psi_i^0 \in \mathcal{W}^0$ (`div_double_sum_allPairs_eq`, `div_double_sum_allPairs_mem_coarseScalarSpace`);
  3. Unconditional Galerkin $L^2$-projected coarse divergence surjectivity (Eq. (3.17)) from $\mathrm{rank}(D) = N_0$ or $G_\partial \succ 0$ (`exists_coarseFlux_weak_div_eq_of_surjective`, `exists_coarseFlux_weak_div_eq_of_posDef_sum_boundary`);
  4. Strong $L^2(\Omega)$ surjectivity $\nabla \cdot v = q$ whenever $\nabla \cdot \mathcal{W}^1 \subseteq \mathcal{W}^0$ holds (`exists_coarseFlux_div_eq_of_surjective`).

### 2. Proposition 4.2: Coarse $\mathrm{RT}_0$ Element Integral (Section 4.3, `arXiv:2606.11650v1`)

- **Compiled statement**: Proposition 4.2 in Section 4.3 states that for each interior fine edge $e$ shared by adjacent cells $K_L(e)$ and $K_R(e)$, the $\mathrm{RT}_0$ basis function satisfies the vector identity
  $$\int_{K_L(e) \cup K_R(e)} \varphi_e^{\mathrm{RT}_0}(x)\,dx = c_e\,\hat{n}_e\,|e|,$$
  where $\hat{n}_e$ is the unit normal vector to $e$ and $|e|$ is the edge length. (In the same proposition, the coarse expansion shorthand $W_{k K(e)}$ also stands for $W_{i, K(e)}$ on boundary coarse 1-forms and for the antisymmetric Whitney edge weights $W_{i, K_L(e)} W_{j, K_R(e)} - W_{j, K_L(e)} W_{i, K_R(e)}$ on interior coarse 1-forms, formalized separately in `coarseFluxGeomEmbedding_inr` and `coarseFluxGeomEmbedding_inl`.)
- **Discrepancy on non-symmetric conformal triangulations**: On two adjacent $d$-simplices $K_L, K_R$ sharing a $(d-1)$-facet $e$ with opposite vertices $v_L$ and $v_R$, the exact integral of the unit-flux $\mathrm{RT}_0$ basis function $\varphi_{K,j}^{\mathrm{RT}_0}(x) = \frac{1}{d|K|}(x - v_j)$ is $\frac{1}{d+1}(v_R - v_L)$. While its normal component along $\hat{n}_e$ always equals $c_e |e|$, on sheared or non-symmetric planar triangles $v_R - v_L$ has a nonzero tangential component along $e$ and is not parallel to $\hat{n}_e$.
- **Compiling counterexample on genuine carriers**: `Papers.arxiv_2606_11650.not_exists_smul_oppositeUnitOutwardNormal_shearedRectTriangulation` (in `Papers/arxiv_2606_11650/GeometricEmbedding.lean`) constructs the conformal two-triangle triangulation `shearedRectTriangulation` of $[0, 2] \times [0, 1]$ split along the interior diagonal $e = [(0, 0), (2, 1)]$ (`isConformalTriangulation_shearedRectTriangulation`, `isInteriorEdge_shearedRectDiagEdge`, `oppositeEdgeLength_shearedRectTriangulation`), and proves that $\int_{T_0 \cup T_1} \varphi_e^{\mathrm{RT}_0}(x)\,dx = \frac{1}{3}(-2, 1)$ is not a scalar multiple of `(c_e * |e|) • oppositeUnitOutwardNormal T₀ 1` for any $c_e \in \mathbb{R}$.
- **Formalized repairs (`Papers/arxiv_2606_11650/GeometricEmbedding.lean`)**:
  1. Exact $d$-simplex two-cell integral $\int_{K_L \cup K_R} \varphi_e^{\mathrm{RT}_0}(x)\,dx = \frac{1}{d+1}(v_R - v_L)$ (`setIntegral_interiorEdgeSimplexRT0`);
  2. Unconditional normal-projection identity $\langle \int_{K_L \cup K_R} \varphi_e^{\mathrm{RT}_0}, \hat{n}_e \rangle = c_e |e|$ (`inner_setIntegral_interiorEdgeSimplexRT0`);
  3. Exact collinearity equivalence (`setIntegral_interiorEdgeSimplexRT0_eq_smul_iff`, `setIntegral_interiorEdgeSimplexRT0_eq_smul_of_collinear`), unconditional $d = 1$ vector identity (`setIntegral_interiorEdgeSimplexRT0_dim_one`), and planar symmetric-mesh instantiation on `SimplexSpline.stdSquareTriangulation` (`setIntegral_interiorEdgeSimplexRT0_stdSquareTriangulation`).

## Source & Attribution

- **Title**: *Structure-Preserving Neural Surrogates with Tractable Uncertainty Quantification*
- **Author(s)**: Handi Zhang, Adrienne M. Propp, Brooks Kinch, Houman Owhadi, Nathaniel Trask
- **Copyright**: Copyright © 2026 Handi Zhang, Adrienne M. Propp, Brooks Kinch, Houman Owhadi, Nathaniel Trask (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11650 (`arXiv:2606.11650v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All Lean 4 theorems in `Papers/arxiv_2606_11650/` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture or preprint hypotheses.

- **Formalized mathematical scope**:
  - **Mixed $H(\mathrm{div})$--$L^2$ and $\mathrm{RT}_0$ preliminaries (Sections 2.1–2.2)** on canonical `SobolevDiv.HDiv volume Ω`, `MeasureTheory.Lp`, and `FiniteElement.localRTSpace` carriers, together with **Gaussian process conditioning and RKHS regularized optimal recovery / Representer optimality (Section 2.3)** on `RKHS ℝ H X ℝ` and `ProbabilityTheory.multivariateGaussian`.
  - **Partition-of-unity Whitney coarse 0-forms and interior/boundary coarse 1-forms (Section 3.1, Propositions 3.1–3.2, Remark 3.3)**, **coarse Galerkin mass and divergence operators and the boundary rank condition (Section 3.2 & Appendix A, Propositions 3.3–3.4)**, **coarse divergence surjectivity and discrete flux conservation (Section 3.3, Proposition 3.5)**, and **graph cochain calculus and FEEC incidence bridges (Section 3.4)**.
  - **Constrained GP optimal recovery, RBF and ARD Matérn $\nu = 3/2$ covariance kernels, KKT saddle-point Schur-complement solvability, and strict constrained global optimality (Sections 4.1–4.2)**, **coarse $P_0$ and $\mathrm{RT}_0$ geometric embeddings and $d$-simplex $\mathrm{RT}_0$ integrals (Section 4.3, Propositions 4.1–4.2)**, and **RKHS posterior covariance and diagonal standard-deviation mean-squared error bounds for weighted boundary flux functionals (Section 4.4, Proposition 4.3 & Theorem 4.4)**.
  - **Analytical PDE benchmarks, 2D advection-diffusion flux divergence, cross-sectional $p$–$n$ diode current conservation, and end-to-end joint pipeline synthesis (Section 5)**.
- **Empirical / numerical boundaries and formalization notes**:
  - Iterative neural-network optimizer updates (Adam / Shampoo loops in Algorithm 4.1), unstructured Liberty Bell finite-element training/inference plots (Section 5.3), and numerical Charon TCAD simulation curves (Section 5.4) are empirical computational demonstrations rather than theorem statements; the exact inner KKT Schur-complement solve, outer normal equations, PDE analytical solutions, advective flux formulation, and cross-sectional current conservation law are formalized.
  - Two statement discrepancies in `arXiv:2606.11650v1` (unprojected $\nabla \cdot \mathcal{W}^1 \subseteq \mathcal{W}^0$ on sparse meshes in Proposition 3.5, and vector collinearity of interior-edge $\mathrm{RT}_0$ integrals on non-symmetric planar conformal triangulations in Proposition 4.2, Section 4.3) are documented with compiling genuine-carrier counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2606_11650.lean` — Top-level umbrella module exporting the formalization.
- `Papers/arxiv_2606_11650/Defs.lean` — Mixed $H(\mathrm{div})$--$L^2$ weak formulation, local $\mathrm{RT}_0$ affine characterization, PoU weight matrices, coarse 0-forms (Proposition 3.1), interior/boundary coarse 1-forms (Proposition 3.2), and Whitney double-sum equivalence (Remark 3.3).
- `Papers/arxiv_2606_11650/CoarseOperators.lean` — Coarse Galerkin mass and divergence matrices (Proposition 3.3), boundary congruence factorization $D_\gamma = W_\gamma B_\gamma W_\gamma^\top$, and full row rank $\mathrm{rank}(D) = N_0$ (Proposition 3.4 & Appendix A).
- `Papers/arxiv_2606_11650/DivergenceSurjectivity.lean` — Fine-scale divergence inclusion, dense all-pairs Whitney divergence identity, discrete global flux conservation, Galerkin and strong coarse divergence surjectivity (Proposition 3.5), and the three-cell 1D `HDiv` mesh counterexample.
- `Papers/arxiv_2606_11650/GraphOptimalRecovery.lean` — Graph cochains, signed incidence matrix, FEEC-to-graph bridge, RBF and ARD Matérn $\nu = 3/2$ kernels, mixed FEEC elimination, KKT Schur-complement uniqueness, and constrained global optimality (Sections 3.4, 4.1–4.2).
- `Papers/arxiv_2606_11650/GeometricEmbedding.lean` — Coarse $P_0$ scalar and $\mathrm{RT}_0$ vector geometric embeddings, $d$-simplex barycenter and $\mathrm{RT}_0$ integrals, normal projection, collinearity characterization, and planar conformal mesh instantiations (Section 4.3, Propositions 4.1–4.2).
- `Papers/arxiv_2606_11650/PosteriorErrorBound.lean` — GP conditional mean/covariance, RKHS regularized optimal recovery and Representer theorem, boundary flux functionals (Proposition 4.3), and Gaussian posterior covariance / diagonal MSE bounds (Theorem 4.4).
- `Papers/arxiv_2606_11650/AnalyticExamples.lean` — 1D linear Poisson mixed BVP, 1D piecewise-nonlinear manufactured diffusion PDE, 2D advective flux divergence, 2D-to-1D $p$–$n$ diode cross-sectional current conservation, and end-to-end joint pipeline synthesis (Section 5).
