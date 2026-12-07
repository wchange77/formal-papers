# An Image Segmentation Model with Transformed Total Variation (`arXiv:2406.00571v1`)

Lean 4 formalization of the mathematical models, variational regularizers, closed-form proximal and
simplex projection operators, spectral Helmholtz solvers, and Alternating Direction Method of
Multipliers (ADMM) subproblem theory from `arXiv:2406.00571v1`, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Formalization Notes

No formalization notes in theorem or lemma statements were encountered in
`conference_101719.tex` (`arXiv:2406.00571v1`).

For completeness, we note two self-disambiguated display-index conventions in Section 2:

1. **Discrete fuzzy simplex display (`conference_101719.tex`, line 133)**:
   The unnumbered display for $\mathcal{S}$ omits the phase subscript $k$ on $u_k$ and writes
   $\sum_{i=1}^m \sum_{j=1}^n u_{i,j} = 1$. As defined in Eq. (1) (, lines 100–102)
   and used in the pixelwise Chen–Ye simplex projection of the $U$-subproblem (lines 158–164 and
   Algorithm 1 line 232), $\mathcal{S}$ is the pixelwise $N$-phase probability simplex
   `fuzzySimplex N m n` (`SimplexProjection.lean`), requiring $(u_1, \dots, u_N)_{i,j}$ to belong
   to `Optimization.stdSimplex (Fin N)` at every pixel $(i, j)$.

2. **Phase-mean $c_k$-subproblem display (`conference_101719.tex`, line 155)**:
   The ADMM iteration display writes $c_k^{t+1} \in \operatorname*{arg\,min}_{c_k} \sum_{j=1}^N
   (f - c_k)^2 u_k^{t+1}$ without pixel subscripts. As given by the Augmented Lagrangian inner
   product $\langle (f - c_k)^2, u_k \rangle$ on line 146 and the closed-form weighted pixel
   average on lines 218–220 and Algorithm 1 line 237, the objective sums over all grid pixels
   $(i, j) \in \{1, \dots, m\} \times \{1, \dots, n\}$, formalized by `fidelityInner` and
   `cUpdate` (`SegmentationModel.lean`).

## Source & Attribution

- **Title**: *An Image Segmentation Model with Transformed Total Variation*
- **Author(s)**: Elisha Dayag, Kevin Bui, Fredrick Park, Jack Xin
- **Copyright**: Copyright © 2024 Elisha Dayag, Kevin Bui, Fredrick Park, Jack Xin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00571 (`arXiv:2406.00571v1`); arXiv cs.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, variational formulations, closed-form updates, and lemma/optimality
derivations in Sections 1 and 2 of `conference_101719.tex` (`arXiv:2406.00571v1`) are formalized
inside `namespace Papers.arxiv_2406_00571` under standard Lean axioms:

1. **Continuous Background and Transformed $\ell_1$ Penalty (`Penalty.lean`)**:
   - Extended-nonnegative-real continuous planar Mumford–Shah functional (`mumfordShahFunctional`)
     on open sets $\Omega \subset \mathbb{R}^2$ using 1-dimensional Hausdorff measure
     $\mathcal{H}^1(C)$ and Fréchet derivatives with guarded real Bochner-integral bridge
     (`mumfordShahFunctional_toReal`), continuous $N$-phase fuzzy membership functions bridged to
     `Optimization.stdSimplex` (`IsFuzzyMembership`, `isFuzzyMembership_iff_mem_stdSimplex`), and
     the continuous $N$-phase fuzzy region functional (`continuousFuzzyRegionFunctional`,
     `continuousFuzzyRegionFunctional_toReal`).
   - Scalar and finite-indexed transformed $\ell_1$ (TL1) penalty
     $\rho_a(t) = \frac{(a+1)\lvert t\rvert}{a + \lvert t\rvert}$ and
     $\lVert x\rVert_{\mathrm{TL1}(a)} = \sum_i \rho_a(x_i)$ (`tl1Penalty`, `tl1Norm`), together
     with nonnegativity, strict monotonicity on $[0, \infty)$, subadditivity / triangle inequality,
     reverse triangle inequality, continuity, $\ell_1$ limit as $a \to \infty$
     (`tendsto_tl1Norm_atTop`), and $\ell_0$ support-count limit as $a \to 0^+$
     (`tendsto_tl1Norm_nhdsWithin_zero`).
2. **Closed-Form TL1 Proximal Operator (`ProximalTL1.lean`)**:
   - Threshold $\tau(a, \lambda)$ (`tl1Threshold`), Cardano angle $\phi_{a,\lambda}(t)$
     (`tl1Angle`) with strict $(-1, 1)$ domain verification (`tl1Angle_arg_mem_Ioo`), cubic branch
     $g_{a,\lambda}(t)$ (`tl1Branch`, `tl1Branch_cubic`), and scalar/vector proximal operators
     $\mathcal{T}_{a,\lambda}$ (`tl1ScalarProx`, `tl1VecProx`).
   - Complete proof under standard Lean axioms of the Zhang–Xin closed-form TL1 proximal lemma:
     global optimality (`isMinOn_tl1ScalarProx`, `isMinOn_tl1VecProx`) and strict uniqueness away
     from the nonconvex jump threshold (`tl1ProxObj_lt_of_ne`, `tl1VecProxObj_lt_of_ne`).
3. **Discrete Differential Operators and Spectral 2D DFT Solver (`DiscreteOperators.lean`)**:
   - Discrete Euclidean image space $X = \mathbb{R}^{m \times n}$ (`ImageSpace`) and gradient space
     $Y = X \times X$ (`GradSpace`), periodic forward difference operators $\nabla_x, \nabla_y$
     (`diffX`, `diffY`), discrete gradient $\nabla$ (`discreteGrad`), discrete gradient adjoint
     $\nabla^\top$ (`discreteGradAdjoint`), and five-point periodic Laplacian
     $\Delta = -\nabla^\top \nabla$ (`discreteLaplacian`, `discreteLaplacian_eq_neg_adjoint_grad`).
   - Summation by parts (`inner_discreteGrad_eq_inner_discreteGradAdjoint`), self-adjointness,
     coercivity, and linear-equivalence invertibility of the Helmholtz operator
     $\beta_1 I - \beta_2 \Delta$ (`helmholtzOp`, `inner_helmholtzOp_eq_comm`,
     `inner_helmholtzOp_self_ge`, `helmholtzOpEquiv`).
   - Unitary 2D Discrete Fourier Transform $\mathcal{F}$ and inverse $\mathcal{F}^{-1}$ (`dft2D`,
     `idft2D`, backed by `Matrix.unitaryDFT2D`), Fourier shift theorems (`dft2D_shiftX`,
     `dft2D_shiftY`), spectral diagonalization
     $\mathcal{F}(\Delta u)(\xi) = \lambda(\xi)\mathcal{F}(u)(\xi)$ (`laplacianMultiplier`,
     `dft2D_discreteLaplacian`), and exact closed-form Fourier inversion of
     $(\beta_1 I - \beta_2 \Delta) v = r$ (`helmholtzFourierSolve`, `helmholtzOp_helmholtzFourierSolve`,
     `helmholtzFourierSolve_eq_symm`).
4. **Fuzzy Membership Simplex and Simplex Projection (`SimplexProjection.lean`)**:
   - Discrete pixelwise fuzzy membership simplex $\mathcal{S}$ (`fuzzySimplex`, defined via
     `Optimization.stdSimplex`), convexity, closedness, and compactness (`convex_fuzzySimplex`,
     `isClosed_fuzzySimplex`, `isCompact_fuzzySimplex`).
   - Pixelwise Euclidean simplex projection (`fuzzySimplexProj`, defined via
     `Optimization.projSimplex`), global Euclidean optimality and uniqueness
     (`isMinOn_norm_sq_fuzzySimplexProj`, `eq_fuzzySimplexProj_of_isMinOn`), and exact finite
     sorting-and-thresholding Chen–Ye evaluation (`simplexProjActiveIndex`, `simplexProjThreshold`,
     `projSimplex_apply_eq_max_threshold`, `fuzzySimplexProj_apply_eq_max_threshold`).
5. **Discrete TV and TTV Segmentation Models (`SegmentationModel.lean`)**:
   - Discrete quadratic fidelity `fidelityInner`, isotropic TV energy `tvSegmentationEnergy`, and
     proposed TTV segmentation energy `ttvSegmentationEnergy` (`\eqref{eq:TTV_segment}`).
   - Closed-form weighted pixel average `cUpdate` (`cUpdate_of_sum_ne_zero`,
     `cUpdate_of_sum_eq_zero`) with global optimality (`fidelityInner_cUpdate_le`,
     `fidelityInner_cUpdate_lt`, `fidelityInner_cUpdate_le_of_nonneg`) and existence of global
     minimizers $(U^\star, c^\star) \in \mathcal{S} \times \mathbb{R}^N$ for the nonconvex TTV
     segmentation energy (`exists_isMinOn_ttvSegmentationEnergy`).
6. **Augmented Lagrangian, `U`-/`D`-Subproblems, and ADMM Algorithm (`AugmentedLagrangian.lean`,
   `ADMM.lean`)**:
   - Extended-real Augmented Lagrangian $\mathcal{L}(U, D, V, p, q, c)$ (`ttvAugLagrangian`,
     using `VariationalAnalysis.charIndicator`), splitting consistency on $V = U$, $D = \nabla U$
     (`ttvAugLagrangian_eq_energy_of_eq`), and exact completing-the-square / variational
     reductions for the $U$-, $D$-, $V$-, and $c$-subproblems (`uUpdate`, `dUpdate`, `vUpdate`,
     `cVecUpdate`, `cVecUpdate_apply_of_sum_ne_zero`, `isMin_vSubproblemObj_iff_helmholtzOp_eq`).
   - Full ADMM iteration and bounded-iteration stopping procedure (`admmStep`, `admmIterate`,
     `admmIterate_subproblems_optimal`, `admmFrobNorm`, `admmFrobNorm_pos_of_mem_fuzzySimplex`,
     `admmRelDiff`, `admmStopIter`, `admmStopIter_spec`, `admmRun`, `admmRun_mem_fuzzySimplex`,
     `admmRun_stopping_spec`) corresponding to Algorithm 1, together with a
     concrete non-degenerate $2 \times 2$, $2$-phase witness
     (`exists_nontrivial_ttv_admm_step_witness`).

Section 3 of `arXiv:2406.00571v1` consists solely of numerical experiments and empirical tables on
retinal vessel (DRIVE) and brain MRI (BrainWeb) test images and contains no additional mathematical
theorems or propositions. Formalization notes on two minor self-disambiguated display-index typos in
Section 2 are recorded in `## Formalization Notes`.

## File Structure

- `Papers/arxiv_2406_00571.lean`: top-level module importing all formalization components.
- `Papers/arxiv_2406_00571/Penalty.lean`: continuous Mumford–Shah / fuzzy segmentation background
  and scalar/vector TL1 penalty properties and limits.
- `Papers/arxiv_2406_00571/ProximalTL1.lean`: closed-form scalar and vector TL1 proximal operator,
  cubic root analysis, and global optimality/uniqueness.
- `Papers/arxiv_2406_00571/DiscreteOperators.lean`: discrete image/gradient spaces, periodic finite
  differences, Helmholtz coercivity/invertibility, and 2D DFT spectral solver.
- `Papers/arxiv_2406_00571/SimplexProjection.lean`: fuzzy membership simplex, pixelwise simplex
  projection via `Optimization.projSimplex`, optimality/uniqueness, and Chen–Ye threshold formula.
- `Papers/arxiv_2406_00571/SegmentationModel.lean`: discrete TV and TTV segmentation models,
  `c_k`-subproblem optimality, and global minimizer existence.
- `Papers/arxiv_2406_00571/AugmentedLagrangian.lean`: extended-real Augmented Lagrangian and
  `U`-/`D`-subproblem closed-form reductions and optimality.
- `Papers/arxiv_2406_00571/ADMM.lean`: `V`-subproblem Helmholtz optimality equivalence, 2D DFT
  update, Algorithm 1, stopping specification, and non-degenerate witness.
- `## Formalization Notes`: formalization notes on `arXiv:2406.00571v1`.
