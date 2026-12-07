# Certified and Accurate Computation of Function Space Norms of Deep Neural Networks (`arXiv:2603.06431v2`)

Lean 4 formalization of *Certified and accurate computation of function space norms of deep neural networks* (`arXiv:2603.06431v2`, 2026-04-17, superseding `v1` of 2026-04-16) by Johannes Gründler, Moritz Maibaum, and Philipp Petersen.

## Scope

- All mathematical definitions, constructions, lemmas, propositions, theorems, remarks, and corollaries in Sections 2–4.4 of `main.tex` (`arXiv:2603.06431v2`) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external axiomatic pillars (`megatheorem`s).
- **Compiled statement clarifications and repairs**: Three compiled statements in `main.tex` (`arXiv:2603.06431v2`) differ in their stated norm, parameter range, or target expression from what holds in general (`eq: matrix width inequality` at `main.tex:425–427`, `corr:mainW1p` at `main.tex:1390`, and `corr:mainEnergy` at `main.tex:1618`). All three are shown not to hold literally as written via explicit counterexample theorems under standard Lean axioms and are proved in sharp amended form; see `## Formalization Notes`. (The explicit Hölder constant issue in `v1` Proposition `prop: fval hölder` was resolved by the authors in `v2` `main.tex:1122–1139`, and is formalized directly in `isBoxHolder_fvalPre_exists` alongside the sharp constant `fvalHolderConst`.)
- **Numerical experiments**: Section 4.5 (`sec:numerical_experiments`, `main.tex:1627–1959`) and the illustrative/heatmap figures present empirical PyTorch training and Monte Carlo experiments rather than mathematical theorems; the theoretical convergence, local Lipschitz, and activation-region exactness guarantees referenced in Section 4.5 (§3.1, §4.1–§4.4) are proved in full, and joint non-vacuity witnesses on a non-constant 2-layer `Real.tanh` network (`witnessANN` on `[0, 1]`) are verified for all four main convergence corollaries.

## Formalization Notes

The following three compiled statement discrepancies in *Certified and accurate computation of function space norms of deep neural networks* (`arXiv:2603.06431v2`, `2026-04-17`) were identified, shown not to hold as stated via counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and proved in sharp amended form inside `Papers.arxiv_2603_06431`, together with remark-level clarifications.

### 1. Interval Matrix Product Width Inequality (`eq: matrix width inequality`, `main.tex:425–427`)

- **Compiled source statement**: In Section 2.3 (`main.tex:419–433`), Proposition 2.16 asserts
  $$w(AB) \le \|A\| w(B) + \|B\| w(A)$$
  for all interval matrices $A \in \mathbb{IR}^{M \times N}$ and $B \in \mathbb{IR}^{N \times O}$, where $\|\cdot\|$ is the interval maximum row-sum norm (`def: interval matrix norm`, `main.tex:408–414`).
- **Note**: For $M = N = O = 2$, taking
  $$A = \begin{pmatrix} [0,1] & [0,1] \\ [0,0] & [0,0] \end{pmatrix}, \qquad B = \begin{pmatrix} [1,1] & [0,0] \\ [1,1] & [0,0] \end{pmatrix}$$
  gives $\|A\| = 2$, $w(A) = 1$, $\|B\| = 1$, and $w(B) = 0$, so $\|A\|w(B) + \|B\|w(A) = 1$, whereas $(AB)_{0,0} = [0,2]$ yields $w(AB) = 2 > 1$. The derivation conflates the maximum row-sum norm $\|B\|$ with the maximum column-sum norm $\|B^\top\|$.
- **Lean counterexample**: `Papers.arxiv_2603_06431.matrixWidthInequality_counterexample` (`Papers/arxiv-2603.06431/SobolevAndBoxes.lean`).
- **Formalization**: `Papers.arxiv_2603_06431.matrixWidthInequality_repaired` proves both sharp bounds
  $$w(AB) \le \|A\| w(B) + \|B^\top\| w(A) \qquad\text{and}\qquad w(AB) \le \|A\| w(B) + N \|B\| w(A).$$
  The same structural dependence applies in the Jacobian and Hessian Hölder bounds (`main.tex:1367–1377, 1536–1545`), where left- and right-multiplication by weight matrices is handled cleanly via both row-sum and column-sum norms in `JacobianBounds.lean` and `HessianBounds.lean`.

### 2. Exponent Range $1 < p \le \infty$ in $W^{1,p}$ Convergence (`corr:mainW1p`, `main.tex:1389–1402`)

- **Compiled source statement**: `corr:mainW1p` (`main.tex:1390`) states "Let $1 < p \le \infty$" while formulating the quadrature pair $P_{1,p} = (f_{\Phi,1,p}, F_{\Phi,1,p}, \Omega)$ and the error bound $|\,\|\Phi\|_{W^{1,p}(\Omega;\mathbb{R}^{d_{L+1}})} - \mathrm{Q}_n^{1/p}| \le \eta_n^{1/p}$ (`main.tex:1397`).
- **Note**: At $p = \infty$, the Sobolev norm $\|\Phi\|_{W^{1,\infty}}$ is an essential supremum norm, whereas the quadrature integral $\int_\Omega f_{\Phi,1,p}(x)\,dx$ integrates $p$-th powers and does not recover the $W^{1,\infty}$ norm (the preceding sentence at `main.tex:1387` and `def:lebesgueSob` at `main.tex:243` restrict to $1 \le p < \infty$). For the constant 2-layer network $\Phi(x) = 3$ ($L = 1$ hidden layer, $\sigma = \mathrm{id}$, $\sigma' = 1$) on $\Omega = [0, 1]$, $\|\Phi\|_{L^\infty(\Omega)} = 3$ and $\|D\Phi\|_{L^\infty(\Omega)} = 0$, while $\int_\Omega f_{\Phi,1,p}(x)\,dx = 3^p \to \infty$ as $p \to \infty$.
- **Lean counterexample**: `Papers.arxiv_2603_06431.w1p_p_infty_counterexample` (`Papers/arxiv-2603.06431/JacobianBounds.lean`).
- **Formalization**: `Papers.arxiv_2603_06431.w1p_convergence` proves `corr:mainW1p` for all $1 \le p < \infty$.

### 3. Target $L^p$ Norm Expression in PDE Residual Bounds (`corr:mainEnergy`, `main.tex:1609–1624`)

- **Compiled source statement**: In Section 4.4, defining $r_{\Phi,p} = |\mathcal{D}\Phi - g|^p$ (`main.tex:1606`, `main.tex:867`), Corollary `corr:mainEnergy` (`main.tex:1618`) writes
  $$|\, \|r_{\Phi,p}\|_{L^p(\Omega;\mathbb{R})} - \mathrm{Q}_n^{1/p}| \le \eta_n^{1/p}.$$
  (In addition, `main.tex:1614` prints $\mathrm{Hess}_{\Phi,1,0,\Sigma',\Sigma''}$ omitting $\Sigma$, and `main.tex:1610` writes $1 < p < \infty$ while Proposition `prop: energy integrand` at `main.tex:865` and Proposition `prop: hölder energy` at `main.tex:917` cover $1 \le p < \infty$.)
- **Note**: Because $\mathrm{AdaQuad}$ integrates $r_{\Phi,p}(x) = |\mathcal{D}\Phi(x) - g(x)|^p$ over $\Omega$, Proposition `prop: energy integrand` (`main.tex:871`) shows that $(\int_\Omega r_{\Phi,p}(x)\,dx)^{1/p} = \|\mathcal{D}\Phi - g\|_{L^p(\Omega;\mathbb{R})}$, so $\mathrm{Q}_n^{1/p}$ approximates $\|\mathcal{D}\Phi - g\|_{L^p(\Omega;\mathbb{R})}$, whereas $\|r_{\Phi,p}\|_{L^p(\Omega;\mathbb{R})} = (\int_\Omega |\mathcal{D}\Phi - g|^{p^2}\,dx)^{1/p} = \|\mathcal{D}\Phi - g\|_{L^{p^2}(\Omega;\mathbb{R})}^p$. On $d = 1$, $\Omega = [0, 1]$, $p = 2$, the zero 2-layer $\tanh$ network $\Phi \equiv 0$ ($L = 1$ hidden layer), $a = b = c = 0$, $g \equiv 2$, midpoint quadrature, and $\theta = \rho = 1/2$, every hypothesis of `corr:mainEnergy` holds, yet $\|r_{\Phi,2}\|_{L^2(\Omega;\mathbb{R})} = 4$, $\mathrm{Q}_n^{1/2} = 2$, and $\eta_n^{1/2} = 0 < |4 - 2|$ for every iterate $n \in \mathbb{N}$.
- **Lean counterexample**: `Papers.arxiv_2603_06431.energy_residual_vs_l2_counterexample` (`Papers/arxiv-2603.06431/ResidualAndWitnesses.lean`).
- **Formalization**: `Papers.arxiv_2603_06431.energy_convergence` (`ResidualAndWitnesses.lean`) proves
  $$|\, \|\mathcal{D}\Phi - g\|_{L^p(\Omega;\mathbb{R})} - \mathrm{Q}_n^{1/p}| \le \eta_n^{1/p}$$
  using `hessBox` with $(\Sigma, \Sigma', \Sigma'')$ for all $1 \le p < \infty$.

### 4. Remark-Level Clarifications

- **Exact quadrature on ReLU activation pieces for $|\Phi|^{\tilde{p}}$ (`rem:ExactIntegration`, `main.tex:1220–1222`, and `main.tex:1158`)**: When $\Phi$ lies in a single activation piece on $K$, $\Phi$ is affine on $K$ (`exists_affine_on_boxSet_of_boxVertices_singleton`), so $\sum_i |\Phi_i|^{\tilde{p}}$ integrates exactly for any quadrature rule of degree $\ge \tilde{p}$ provided either $\tilde{p}$ is even or each $\Phi_i$ has constant sign on $K$ (`exact_quadrature_sum_abs_pow_relu_on_boxSet`, `exact_quadrature_sum_abs_pow_relu_on_boxSet_of_vertices`). When $\tilde{p}$ is odd and $\Phi$ changes sign across $K$, $|\Phi|^{\tilde{p}}$ is not a polynomial on $K$: `exactIntegration_abs_pow_odd_signChange_counterexample` (`ReLUPieceIntegration.lean`) exhibits $\tilde{p} = 1$ on $K = [-1, 1]$ where the 3-point Simpson rule (`simpsonQuadratureRule1D`) is positive-weight, constant-exact, and has degree of exactness $3 > \tilde{p}$ yet evaluates to $2/3 \ne 1 = \int_{-1}^1 |\Phi(x)|\,dx$.

## Source & Attribution

- **Title**: *Certified and accurate computation of function space norms of deep neural networks*
- **Author(s)**: Johannes Gründler, Moritz Maibaum, Philipp Petersen
- **Copyright**: Copyright © 2026 Johannes Gründler, Moritz Maibaum, Philipp Petersen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.06431 (`arXiv:2603.06431v2`, `2026-04-17`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- Root export: `Papers/arxiv-2603.06431.lean` (`Papers.arxiv_2603_06431`).
- Shared canonical library carriers imported directly:
  - `PaperLib.Analysis.IntervalCalculus.BoxEnclosure` (box intervals, box widths, interval matrix norms, interval arithmetic enclosures and width bounds)
  - `PaperLib.NumericalAnalysis.NeuralNetwork.ActivationRegions` (feedforward neural networks `NeuralNetwork.ANN`, tail networks, activation patterns, activation pieces, convex hulls of box vertices, and piecewise-affine characterization on activation pieces)
  - `PaperLib.Analysis.StokesOseenExterior.SpatialOperators` and `PaperLib.Data.Finset.MultiIndex` (weak Euclidean multi-index derivatives)
- Paper modules (`Papers/arxiv-2603.06431/`):
  1. `SobolevAndBoxes.lean` — §2.1–§2.3 preliminaries, weak derivative bridges, `exists_boxIntervalEnclosure_not_extension`, and Note 1 (`matrixWidthInequality_counterexample`, `matrixWidthInequality_repaired`).
  2. `BoxPartitionAndQuadrature.lean` — Box partitions (`BoxPartition`), `QuadratureRule`, constant-exactness, `midpointQuadratureRule`, and degree-1 exactness.
  3. `AdaptiveQuadrature.lean` — §3–§3.1 `ProblemInstance`, `QuadIterate`, `AlgorithmInstance`, `initIterate`, `stepIterate`, `adaQuad`, `certificate_bound` (`prop: certificate`), and `convergence_bound` (`prop: convergence`).
  4. `IntegrandEnclosures.lean` — §3.2–§3.3 `sobolevIntegrand`, `sobolevIntervalEnclosure`, `diffOpNonDiv`, `diffOpIntervalEnclosure`, `energyResidual`, `integrableOn_energyResidual`, `integral_energyResidual_rpow`, `energyResidualIntervalEnclosure`, `isBoxIntervalEnclosure₁_energyResidualIntervalEnclosure`, and Hölder enclosure theorems.
  5. `RefinementStrategies.lean` — §4 `dorflerMark`, `holderRefine`, `adaQuad_error_and_convergence_of_holder` (`thm: main conv`), and `rem:HalfRefinement` (`halfRefine_not_localErrorReduction`, `halfRefine_not_localErrorReduction_forall_rho`).
  6. `FvalBounds.lean` — §4.1 `fvalPre`/`fvalAct`/`fvalOut`, `fvalHolderConst`, `fvalPre_boxWidth_le_sharp`, `isBoxHolder_fvalPre_exists` (`prop: fval hölder`), and $L^p$ convergence `lp_convergence` (`corr:LpNormsconvergenceOfQuadratureRule`).
  7. `ReLUPieceIntegration.lean` — §4.1 ReLU activation checks (`image_activationPattern_boxVertices_eq_singleton_iff`, `activationPattern_boxSet_singleton_iff_boxVertices`, `exists_affine_on_boxSet_of_boxVertices_singleton`), exact quadrature (`exact_quadrature_abs_pow_relu_on_boxSet`, `exact_quadrature_sum_abs_pow_relu_on_boxSet`, `exact_quadrature_sum_abs_pow_relu_on_boxSet_of_vertices`, `simpsonQuadratureRule1D`, `exactIntegration_abs_pow_odd_signChange_counterexample`, `exact_quadrature_sum_abs_pow_relu_nonvacuous`), and $\mathrm{ReLU}^k$ extension (`exact_quadrature_reluPow_on_boxSet`, `exact_quadrature_reluPow_nonvacuous`).
  8. `EnclosureHelpers.lean` — `ContDiff` helpers and matrix/vector box-Hölder propagation lemmas.
  9. `TanhEnclosures.lean` — Verified global Hölder-continuous interval enclosures (`tanhIntervalMap`, `tanhDerivIntervalMap`, `tanhSecondDerivIntervalMap`) and box enclosures (`constBoxEnclosure`, `coordBoxEnclosure`).
  10. `JacobianBounds.lean` — §4.2 `nnTailJacobian`, `jacBox`, `jacLocalLipschitz` (`rem: local lipschitz from jac`, `abs_realize_sub_le_jacLocalLipschitz`, `norm_realize_sub_le_jacLocalLipschitz`), Note 2 (`w1p_p_infty_counterexample`), and repaired $W^{1,p}$ convergence `w1p_convergence` (`corr:mainW1p`).
  11. `HessianBounds.lean` — §4.3 `nnTailHessian`, `hessBox`, and $W^{2,p}$ convergence `w2p_convergence` (`corr:mainW2p`).
  12. `ResidualAndWitnesses.lean` — §4.4 `continuousOn_of_boxHolder_enclosure`, `energyDerivEncl`, `energyEnclosure`, Note 3 (`energy_residual_vs_l2_counterexample`), repaired `energy_convergence` (`corr:mainEnergy`), and joint non-vacuity witnesses (`witnessANN_nonconstant`, `lp_convergence_nonvacuous`, `w1p_convergence_nonvacuous`, `w2p_convergence_nonvacuous`, `energy_convergence_nonvacuous`).

## Paper-to-Lean Result Map

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2603_06431.*`) | Notes |
|:--- |:--- |:--- |
| §2.1 `def:lebesgueSob` (`243–260`) | `lebesgueNorm`, `HasMultiIndexWeakDerivOn`, `sobolevNorm`, `IsInSobolev`, `sobolevNorm_zero_eq_lebesgueNorm`, `hasMultiIndexWeakDerivOn_of_contDiff` | Weak derivatives on Euclidean boxes via `TauCeti.PDE.HasEuclideanMultiIndexWeakDeriv` |
| §2.2 `def: neural network`–`def:ReLUActivationFunction` (`267–317`) | `NeuralNetwork.ANN`, `NeuralNetwork.ANN.tailANN`, `diagDerivMatrix`, `relu_eq_max_zero` | `PaperLib` NN carrier + diagonal derivative matrices |
| §2.3 Interval arithmetic (`324–414`) | `interval_add_endpoints`, `interval_sub_endpoints`, `interval_mul_endpoints`, `interval_div_endpoints`, `NonemptyInterval.absRpowInterval`, `NonemptyInterval.matRowSumNorm` | Reuses `BoxEnclosure` interval primitives |
| §2.3 `eq: width subadditivity`–`eq: matrix magnitude inequality` (`419–433`) | `NonemptyInterval.matWidth_add_le`, `matrixWidthInequality_counterexample`, `matrixWidthInequality_repaired`, `NonemptyInterval.matRowSumNorm_mul_le` | **Note 1**: row-sum product width inequality counterexample + adjusted formulation |
| §2.3 Extensions, enclosures, `thm: fund thm of IA`, `rem: hölder continuity` (`438–508`) | `NonemptyInterval.IsBoxIntervalEnclosure`, `NonemptyInterval.IsBoxIntervalExtension`, `NonemptyInterval.isBoxIntervalEnclosure_of_extension_of_mono`, `exists_boxIntervalEnclosure_not_extension`, `isBoxHolder_range_of_classical_holder` | Fundamental Theorem of Interval Analysis, non-extension remark, and Hölder transfer |
| §3 `def: quadrature rule`, `alg: initialize`–`alg: adaptive integration` (`527–681`) | `BoxPartition`, `QuadratureRule`, `midpointQuadratureRule`, `midpointQuadratureRule_hasDegreeOfExactness_one`, `ProblemInstance`, `QuadIterate`, `AlgorithmInstance`, `initIterate`, `stepIterate`, `adaQuad` | Non-degenerate box guard (`0 < d`, `(Ω i).fst < (Ω i).snd`) for degree-1 midpoint exactness |
| §3.1 `prop: certificate`, `prop: convergence` (`693–761`) | `IsCertifiablePair`, `certificate_bound`, `IsConvergingPair`, `convergence_step`, `convergence_bound` | Geometric decay $q = 1 - \theta(1 - \rho) \in (0, 1)$ |
| §3.2 `prop: lebesgue sobolev integrand`, `prop: lebesgue sobolev interval enclosure`, `prop: hölder lebesgue sobolev interval enclosure` (`771–845`) | `sobolevIntegrand`, `continuousOn_sobolevIntegrand`, `sobolevIntervalEnclosure`, `isBoxIntervalEnclosure₁_sobolevIntervalEnclosure`, `isBoxHolder₁_sobolevIntervalEnclosure` | Certified Sobolev norm enclosures |
| §3.3 `prop: energy integrand`, `prop: energy interval enclosure`, `prop:DiffOpIntervalEnclosure`, `prop: hölder energy` (`864–927`) | `integrableOn_energyResidual`, `integral_energyResidual_rpow`, `diffOpNonDiv`, `diffOpIntervalEnclosure`, `isBoxIntervalEnclosure₁_diffOpIntervalEnclosure`, `isBoxHolder₁_diffOpIntervalEnclosure`, `energyResidual`, `energyResidualIntervalEnclosure`, `isBoxIntervalEnclosure₁_energyResidualIntervalEnclosure`, `isBoxIntervalEnclosure₁_and_holder_energyResidual` | Nondivergence second-order PDE residual identity and enclosures |
| §4 `alg: dörfler strategy`, `alg: hölder strategy`, `thm: main conv`, `rem:HalfRefinement` (`942–1037`) | `dorflerMark_subset`, `dorflerMark_bulk`, `holderRefine_local_reduction`, `mainAlgorithmInstance`, `certifiable_and_converging_of_holder`, `adaQuad_error_and_convergence_of_holder`, `halfRefine_not_localErrorReduction`, `halfRefine_not_localErrorReduction_forall_rho` | Main convergence theorem + uniform halving non-reduction witnesses |
| §4.1 `alg: nn fval bounds`, `prop: fval interval extension`, `prop: fval inclusion isotonic`, `cor: fval int encl`, `prop: fval hölder` (`1050–1139`) | `fvalPre`, `fvalAct`, `fvalOut`, `isBoxIntervalExtension_fvalOut`, `isBoxInclusionMonotonicOn_fvalOut`, `isBoxIntervalEnclosure_fvalOut`, `fvalHolderConst`, `fvalPre_boxWidth_le_sharp`, `isBoxHolder_fvalPre_exists`, `isBoxHolder_fvalOut` | Layerwise forward value enclosure & sharp/existential Hölder regularity |
| §4.1 `corr:LpNormsconvergenceOfQuadratureRule` (`1143–1156`) | `lpProblemInstance`, `lp_convergence`, `lp_convergence_nonvacuous` | Certified $L^p$ norm quadrature convergence |
| §4.1 `def:ActiPattern`, `def:ActiPiece`, `prop:ActiPieceCheck`, `prop:AffLinPieceCheck`, `rem:ExactIntegration`, `rem:higher-orderReLU` (`1161–1225`) | `image_activationPattern_boxVertices_eq_singleton_iff`, `activationPattern_boxSet_singleton_iff_boxVertices`, `exists_affine_on_boxSet_of_boxVertices_singleton`, `exact_quadrature_abs_pow_relu_on_boxSet`, `exact_quadrature_sum_abs_pow_relu_on_boxSet`, `exact_quadrature_sum_abs_pow_relu_on_boxSet_of_vertices`, `exactIntegration_abs_pow_odd_signChange_counterexample`, `exact_quadrature_sum_abs_pow_relu_nonvacuous`, `exact_quadrature_reluPow_on_boxSet`, `exact_quadrature_reluPow_nonvacuous` | Exact polynomial integration on activation pieces, non-vacuity witnesses, and $\mathrm{ReLU}^k$ extension |
| §4.2 `alg: nn jac bounds`, `prop: jac interval extension`, `prop: jac inclusion isotonic`, `cor: jac int encl`, `rem: local lipschitz from jac`, `prop: jac hölder` (`1256–1384`) | `nnTailJacobian`, `jacBox`, `isBoxMatExtension_jacBox`, `isBoxMatInclusionMonotonicOn_jacBox`, `isBoxMatEnclosure_jacBox`, `jacLocalLipschitz`, `abs_realize_sub_le_jacLocalLipschitz`, `norm_realize_sub_le_jacLocalLipschitz`, `isBoxMatHolder_jacBox` | Backward Jacobian enclosure, certified local Lipschitz bound, & Hölder regularity |
| §4.2 `corr:mainW1p` (`1389–1402`) | `w1p_p_infty_counterexample`, `w1pProblemInstance`, `w1p_convergence`, `w1p_convergence_nonvacuous` | **Note 2**: $p = \infty$ divergence counterexample + repaired convergence for $1 \le p < \infty$ |
| §4.3 `alg: nn hess bounds`, `prop: hess interval extension`, `prop: hess inclusion isotonic`, `cor: hess int encl`, `prop: hess hölder`, `corr:mainW2p` (`1441–1595`) | `nnTailHessian`, `hessBox`, `isBoxMatExtension_hessBox`, `isBoxMatInclusionMonotonicOn_hessBox`, `isBoxMatEnclosure_hessBox`, `isBoxMatHolder_hessBox`, `w2pProblemInstance`, `w2p_convergence`, `w2p_convergence_nonvacuous` | Backward Hessian interval enclosure & certified $W^{2,p}$ convergence |
| §4.4 `corr:mainEnergy` (`1609–1624`) | `continuousOn_of_boxHolder_enclosure`, `energyDerivEncl`, `energyEnclosure`, `energyProblemInstance`, `energy_residual_vs_l2_counterexample`, `energy_convergence`, `energy_convergence_nonvacuous` | **Note 3**: $L^p$ residual vs. $r_{\Phi,p}$ counterexample + repaired convergence |
