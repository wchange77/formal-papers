# Graph Laplacian for image deblurring (`arXiv:2102.10327v1`)

Lean 4 formalization of *Graph Laplacian for image deblurring* by Davide Bianchi, Alessandro Buccini, Marco Donatelli, and Emma Randazzo (`arXiv:2102.10327v1`).

## Formalization Notes

The notes below record four minor mathematical and notational discrepancies identified in the compiled LaTeX source `final_arxiv.tex` (`arXiv:2102.10327v1`) during formalization, together with the amended statements and compiling counterexample theorems verified under standard Lean axioms.

### 1. Degree Matrix vs. Adjacency Frobenius Norm Inequalities (Section 2, L322)

- **Compiled source**: Line 322 states $\|D\|_1 \leq \|\Omega\|_F \leq \|D\|_2$ for the degree diagonal matrix $D = \operatorname{diag}(\deg)$ and weighted adjacency matrix $\Omega$.
- **Note**: Neither inequality holds universally across standard matrix norms:
  - On the 2-vertex unit-weight graph $K_2$ (`k2Weight` on `Fin 2`), $D = I_2$ and $\|\Omega\|_F = \sqrt{2}$, so $\|D\|_{2 \to 2} = 1 < \sqrt{2} = \|\Omega\|_F$ (disproving $\|\Omega\|_F \leq \|D\|_{2 \to 2}$) and $\|\Omega\|_F = \sqrt{2} < 2 = \|D\|_{\ell_1}$ (disproving $\|D\|_{\ell_1} \leq \|\Omega\|_F$).
  - On the 3-leaf star graph $K_{1,3}$ (`star3Weight` on `Fin 4`), $\|D\|_{1 \to 1} = 3 > \sqrt{6} = \|\Omega\|_F$ (disproving $\|D\|_{1 \to 1} \leq \|\Omega\|_F$).
- **Amended formulation & counterexamples**: `Papers/arxiv_2102_10327/GraphLaplacian.lean` proves the sharp true comparisons $\|\Omega\|_F \leq \|D\|_F$ (`frobNorm_adjacencyMatrix_le_frobNorm_degreeMatrix`), $\|D\|_F \leq \operatorname{trace}(D)$ (`frobNorm_degreeMatrix_le_trace`), and $\|\Omega\|_F \leq \sqrt{|\mathcal{V}|}\,\|D\|_{2 \to 2}$ (`frobNorm_adjacencyMatrix_le_sqrt_card_mul_l2OpNorm_degreeMatrix`), alongside explicit counterexamples `erratum1_k2_frobNorm_gt_l2OpNorm_degreeMatrix`, `erratum1_k2_entryL1Norm_degreeMatrix_gt_frobNorm`, and `erratum1_star3_l1OpNorm_degreeMatrix_gt_frobNorm`.

### 2. Unnormalized 2D DFT Normalization and Block Slice Indexing (Section 2, L359 & L423–424)

- **Compiled source**: Line 359 defines $(F_1)_{j,k} = \mathrm{e}^{2\pi\iota(j-1)(k-1)/n}$ without the $n^{-1/2}$ unitary scaling factor, while writing $F^* F = I$, $A = F^* \Sigma F$ with $\Sigma = \operatorname{diag}(F\mathbf{a}_1)$, and Algorithm 1 lines 423–424 write column slices $(L_{\mathrm{TV}})_{(:,1:N)}$ and $(L_{\mathrm{TV}})_{(:,N+1:2N)}$.
- **Note**: Without the $n^{-1/2}$ scaling in $F_1$ (hence $N^{-1/2} = n^{-1}$ in $F = F_1 \otimes F_1$), $F^* F = N I$ rather than $I$, so $F^* \operatorname{diag}(F\mathbf{a}_1) F = N A$ and the unnormalized Tikhonov formula scales $\mathbf{x}_\mu$ by $N = n^2$ when $A = I$ and $\mathbf{b}^\delta = \mathbf{1}$. In addition, $L_{\mathrm{TV}} \in \mathbb{R}^{2N \times N}$ has $N$ columns and two $N \times N$ row blocks $L_1 \otimes I_n$ and $I_n \otimes L_1$, so the eigenvalues $\Lambda_x, \Lambda_y$ arise from the first columns of the upper and lower $N \times N$ row blocks.
- **Amended formulation & counterexamples**: `Papers/arxiv_2102_10327/FourierTV.lean` and `Papers/arxiv_2102_10327/TikhonovGCV.lean` use the unitary DFT `posDFT1D`/`posDFT2DFlat` with explicit $\sqrt{N}$ eigenvalue scaling (`bccbEigFlat`) and row-block first columns (`tvOperator_firstCol_blocks`), while `erratum2_rawPosDFT2DFlat_spectral_disproof` and `erratum2_rawPosDFT2DFlat_tikhonov_disproof` verify the factor-$4$ discrepancy on $n = 2$ ($N = 4$).

### 3. Augmented Lagrangian Multiplier Sign Convention (Section 3, L484 & L543–546)

- **Compiled source**: Line 484 writes the augmented Lagrangian with $-\langle \boldsymbol{\lambda}, r \rangle + \frac{\rho}{2}\|r\|_2^2$ (and L543–546 repeat the minus sign, along with $\rho_2\|\mathbf{z} - L_\omega\mathbf{y}^{(k)}\|$ in L544 and $L_\omega\mathbf{z}^{(k+1)} - \mathbf{y}$ in L545), followed by dual ascent $\boldsymbol{\lambda}^{(k+1)} = \boldsymbol{\lambda}^{(k)} + \rho r^{(k+1)}$ (L522–535) and closed-form updates (L553–556) with $-\boldsymbol{\lambda}_1^{(k)} - \boldsymbol{\lambda}_3^{(k)}$ in the $\mathbf{x}$-update and $-\boldsymbol{\lambda}_2^{(k)}/\rho$ in the $\mathbf{z}$-update.
- **Note**: Minimizing $-\langle \boldsymbol{\lambda}, r \rangle + \frac{\rho}{2}\|r\|_2^2$ with respect to $\mathbf{x}$ yields $+\boldsymbol{\lambda}_1^{(k)} + \boldsymbol{\lambda}_3^{(k)}$ on the right-hand side, shifting the $\mathbf{x}$-minimizer by $2(A^T A + 2\rho I)^{-1}(\boldsymbol{\lambda}_1^{(k)} + \boldsymbol{\lambda}_3^{(k)})$ relative to L553. The closed-form updates (L553–556), Algorithm 2 (L596–602), and Theorem 3.1 (L612–632) all correspond to the standard augmented Lagrangian $+\langle \boldsymbol{\lambda}, r \rangle + \frac{\rho}{2}\|r\|_2^2$.
- **Amended formulation & counterexample**: `Papers/arxiv_2102_10327/ADMMSubproblems.lean` and `Papers/arxiv_2102_10327/ADMMConvergence.lean` use the standard $+\langle \boldsymbol{\lambda}, r \rangle + \frac{\rho}{2}\|r\|_2^2$ convention matching L553–561 and Algorithm 2, while `erratum3_negSignAugLagrangian_xMin_shift` exhibits the $N = 1$ discrepancy ($1/3$ vs. $-1/3$) for the literal minus-sign objective.

### 4. PSNR Denominator and Pixel-Count Scaling (Section 4, L650)

- **Compiled source**: Line 650 prints $\mathrm{PSNR}(\mathbf{x}) = 20\log_{10}(Nm / \|\mathbf{x}_{\mathrm{true}}\|_2)$, where $m$ is the maximum achievable pixel value.
- **Note**: The printed expression omits $\mathbf{x}$ altogether (writing $\|\mathbf{x}_{\mathrm{true}}\|_2$ instead of $\|\mathbf{x} - \mathbf{x}_{\mathrm{true}}\|_2$ and $N$ instead of $\sqrt{N}$). Both the text at L717 (*"both in terms of RRE (and, therefore of PSNR)"*) and the numerical entries of Table 2 (``, L851–866) satisfy $\mathrm{PSNR}(\mathbf{x}) = 20\log_{10}(\sqrt{N}\,m / \|\mathbf{x} - \mathbf{x}_{\mathrm{true}}\|_2) = 20\log_{10}(\sqrt{N}\,m / \|\mathbf{x}_{\mathrm{true}}\|_2) - 20\log_{10}(\mathrm{RRE}(\mathbf{x}))$.
- **Amended formulation & counterexample**: `Papers/arxiv_2102_10327/ADMMConvergence.lean` defines `psnrStd` and proves `psnrStd_eq_sub_logb_rre`, while `erratum4_psnrLiteral_const_in_x` proves that the literal L650 formula `psnrLiteral` is independent of $\mathbf{x}$ and differs from `psnrStd` on $N = 1$.

## Source & Attribution

- **Title**: *Graph Laplacian for image deblurring*
- **Author(s)**: Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
- **Copyright**: Copyright © 2021 Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.10327 (`arXiv:2102.10327v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, algorithm specification, theorem, and formalization note disproof in `final_arxiv.tex` (`arXiv:2102.10327v1`) is formalized in `Papers/arxiv_2102_10327.lean` and `Papers/arxiv_2102_10327/*.lean` with zero `sorry`s under standard Lean axioms only. Empirical CPU runtimes, visual colormap renderings, and numerical benchmark tables on the four test images (`satellite`, `hubble`, `saturn`, `grain`) in Section 4 lie outside formal proof scope.

## Module Structure

- [`Papers/arxiv_2102_10327.lean`](Papers/arxiv_2102_10327/) — top-level entry-point module re-exporting all submodules.
- [`Papers/arxiv_2102_10327/GraphLaplacian.lean`](Papers/arxiv_2102_10327/GraphLaplacian.lean) — measure-weighted graph Laplacian, Frobenius normalization, sharp norm bounds, Note 1 counterexamples, and lexicographic pixel-similarity graph (Section 2).
- [`Papers/arxiv_2102_10327/FourierTV.lean`](Papers/arxiv_2102_10327/FourierTV.lean) — 2D periodic total-variation operator, nullspace intersection criteria, and unitary positive-phase 2D DFT diagonalization of BCCB matrices (Section 2).
- [`Papers/arxiv_2102_10327/TikhonovGCV.lean`](Papers/arxiv_2102_10327/TikhonovGCV.lean) — Tikhonov-TV normal equations, spectral closed forms, Generalized Cross Validation (GCV) continuity and compact-interval minimizer existence, Algorithm 1 soundness, Note 2 counterexamples, and a non-degenerate `2 × 2` BCCB witness (Section 2).
- [`Papers/arxiv_2102_10327/ADMMSubproblems.lean`](Papers/arxiv_2102_10327/ADMMSubproblems.lean) — constrained $\ell^2$-$\ell^1$ variational model, coercivity existence, four-variable splitting equivalence, closed-form ADMM subproblem minimizers (including BCCB FFT diagonalization of the `x`-update, soft-thresholding, and nonnegative projection), LSQR Krylov optimality, CG equivalence, finite convergence, condition-number bound, and Note 3 counterexample (Section 3).
- [`Papers/arxiv_2102_10327/ADMMDuality.lean`](Papers/arxiv_2102_10327/ADMMDuality.lean) — unconditional convex KKT / Lagrange multiplier existence at any global minimizer of the constrained $\ell^2$-$\ell^1$ model via Hahn–Banach separation (Section 3).
- [`Papers/arxiv_2102_10327/ADMMConvergence.lean`](Papers/arxiv_2102_10327/ADMMConvergence.lean) — Hilbert-space two-block ADMM embedding, saddle-point construction from KKT multipliers, Algorithm 2 iteration and stopping specification, unconditional Theorem 3.1 pointwise primal/objective/dual convergence (`admmDeblur_convergence` and `algo1Algo2Deblur_convergence`), an end-to-end non-degenerate `2 × 2` witness, Section 4 restoration quality metrics, and Note 4 counterexample (Sections 3–4).
- `## Formalization Notes` — collegial notes and compiling counterexamples for four compiled-source discrepancies in `arXiv:2102.10327v1`.
