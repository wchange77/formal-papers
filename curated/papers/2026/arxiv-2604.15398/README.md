# Lean 4 Formalization of `arXiv:2604.15398v1` (DVF-CRVPINN)

This directory contains a Lean 4 formalization of the discrete variational calculus, mesh-uniform discrete Babuška–Aziz inf-sup theory, first-order discrete Stokes well-posedness, robust variational residual loss bounds, and analytical PDE benchmarks from:

> Tomasz Służalec, Marcin Łoś, Askold Vilkha, and Maciej Paszyński, *Python library supporting Discrete Variational Formulations and training solutions with Collocation-based Robust Variational Physics Informed Neural Networks (DVF-CRVPINN)*, `arXiv:2604.15398v1` (2026).

## Source & Attribution

- **Title**: *Python library supporting Discrete Variational Formulations and training solutions with Collocation-based Robust Variational Physics Informed Neural Networks (DVF-CRVPINN)*
- **Author(s)**: Tomasz Służalec, Marcin Łoś, Askold Vilkha, Maciej Paszyński
- **Copyright**: Copyright © 2026 Tomasz Służalec, Marcin Łoś, Askold Vilkha, Maciej Paszyński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15398 (`arXiv:2604.15398v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions and theorems are formalized inside `namespace Papers.arxiv_2604_15398` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms, building on `Mathlib` and `PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D`.
- All formal mathematical results in Sections 1–5 of `arXiv:2604.15398v1` are formalized:
  - **Section 2 (Discrete Grid Calculus & Poincaré Inequality)**: uniform collocation grid $\Omega_h$, weighted discrete $L_2$ space $D_h$, homogeneous Dirichlet subspace $D_{0,h}$, shift adjointness (`lem:shifts-are-adjoin`), gradient polarity flip (`lem:shift-flips-gradient-polarity`), discrete product rule (`lem:discrete-product-rule`), zero gradient integral (`lem:zero-gradient-integral`), discrete integration by parts (`lem:discrete-by-parts`), and the mesh-uniform discrete Poincaré inequality $\|u\|_h \le 2 \|u\|_{\nabla,h}$ (`thm:discrete-poincare`).
  - **Section 3 (Discrete Stokes Well-Posedness)**: discrete velocity, stress, and pressure spaces $V_h = D_{0,h}^2$, $S_h = D_h^4$, $P_h = D_h^p$; exact characterization $\mathrm{range}(\mathrm{div}_h) = D_h^p$ via an explicit linear right inverse (`lem:divh-image`); mesh-uniform discrete Babuška–Aziz inf-sup inequality (`lem:babuska-aziz`) and bounded divergence lifting (`lem:div-bound`); adjoint isomorphism (`lem:adjoint-isomorphism`); mesh-uniform adjoint lower bound (`lem:adjoin-bound`, Claims 1–3); and the repaired mesh-uniform discrete Stokes inf-sup well-posedness theorem (`thm:stokes-well-posed`, together with an $N = 2$ counterexample refuting the literal equality form in Eq. (33); see `## Formalization Notes` below).
  - **Sections 1, 4 & 5 (Robust Loss, Laplace Formulation & Analytical Benchmarks)**: Riesz representative $R_u$, robust variational residual loss $\mathcal{L}(u) = \|A u - f\|_{V^*}^2$ with two-sided error bounds, and its Fréchet derivative / gradient identity $\mathrm{D}\mathcal{L}(u)(h) = 2 (A h)(R_u)$ (Eqs. (1)–(2), (62)–(63)); discrete weak Dirichlet Laplace formulation with $\alpha = \mu = 1$ and manufactured solution $u_{\mathrm{exact}}(x, y) = \sin(\pi x)\sin(3\pi y)$ (Section 4.1, Eq. (61)); explicit graph-adjoint test inner product formula (Section 4.2, Eq. (66)); 2D Stokes manufactured solution verification (Section 5.1, Eq. (67)); and lid-driven cavity flow boundary datum with non-homogeneous Dirichlet shift invariance (Section 5.2, Eq. (68)).
- Software API listings (Python/NumPy/SciPy/PyTorch `Grid`, `GridFunction`, `autograd.Function` code snippets in Section 4) and empirical neural-network training plots (Adamax epoch histories in Section 5) are programming/empirical illustrations outside the formal theorem scope.

## Formalization Notes

### Inf-Sup Inequality vs. Equality in `thm:stokes-well-posed` (`paper.tex:610`, `arXiv:2604.15398v1`)

- **Compiled source location**: Section 3, `paper.tex` lines 601–612 (equation at line 610).
- **Discrepancy**: The printed statement writes an equality sign `=` in place of the inf-sup lower bound $\ge$:
  $$\sup_{\substack{v_h \in \mathcal{V}_h \\ v_h \neq 0}} \frac{a(u_h, v_h)}{\|v_h\|_{\mathcal{V}_h}} = \gamma \|u_h\|_{\mathcal{U}_h} \quad \forall u_h \in \mathcal{U}_h.$$
- **Mathematical explanation**: The left-hand side is the dual norm $\|A u_h\|_{\mathcal{V}_h'}$. The proof (`paper.tex:972-994`) establishes $\|A' v_h\|_{\mathcal{U}_h'} \ge \frac{\alpha}{\sqrt{1 + \alpha^2}} \|v_h\|_{\mathcal{V}_h}$ and deduces the Babuška–Nečas lower bound $\|A u_h\|_{\mathcal{V}_h'} \ge \gamma \|u_h\|_{\mathcal{U}_h}$ with $\gamma = \alpha / \sqrt{1 + \alpha^2} > 0$. For $N \ge 2$, $\dim \mathcal{U}_h \ge 2$ and $A : \mathcal{U}_h \to \mathcal{V}_h'$ is not a scalar multiple of an isometry, so the ratio $\|A u_h\|_{\mathcal{V}_h'} / \|u_h\|_{\mathcal{U}_h}$ varies with $u_h \neq 0$ and cannot equal a single constant $\gamma > 0$.
- **Counterexample & repair**:
  - **Counterexample**: `Papers.arxiv_2604_15398.stokes_well_posed_equality_counterexample` (`StokesWellPosedness.lean`) constructs two nonzero elements $u_1, u_2 \in \mathcal{U}_h$ on the $N = 2$ grid with $\sup_{v_h \neq 0} a(u_1, v_h) / \|v_h\|_{\mathcal{V}_h} \le \sqrt{1/2}\,\|u_1\|_{\mathcal{U}_h}$ and $\sup_{v_h \neq 0} a(u_2, v_h) / \|v_h\|_{\mathcal{V}_h} \ge \sqrt{2/3}\,\|u_2\|_{\mathcal{U}_h}$, refuting equality for any $\gamma > 0$.
  - **Repaired theorem**: `Papers.arxiv_2604_15398.exists_stokes_well_posed_infSup` (`StokesWellPosedness.lean`) proves the intended mesh-uniform Babuška–Nečas inf-sup lower bound $\exists \gamma > 0,\ \forall N \ge 1,\ \forall u_h \in \mathcal{U}_h,\ \sup_{v_h \neq 0} a(u_h, v_h) / \|v_h\|_{\mathcal{V}_h} \ge \gamma \|u_h\|_{\mathcal{U}_h}$.

## Module Map

| File | Summary |
| :--- | :--- |
| [`../arxiv-2604.15398.lean`](Papers/arxiv_2604_15398/) | Top-level umbrella module re-exporting the main formalization modules. |
| [`DiscreteGridCalculus.lean`](Papers/arxiv_2604_15398/DiscreteGridCalculus.lean) | Uniform collocation grid $\Omega_h$, weighted $D_h$, Dirichlet subspace $D_{0,h}$, shift/difference calculus, discrete integration by parts, and discrete Poincaré inequality (`thm:discrete-poincare`). |
| [`DiscreteStokesSpaces.lean`](Papers/arxiv_2604_15398/DiscreteStokesSpaces.lean) | Discrete velocity $V_h = D_{0,h}^2$, stress $S_h = D_h^4$, pressure $P_h = D_h^p$, vector/tensor finite-difference operators, and integration by parts identities. |
| [`DiscreteDivImage.lean`](Papers/arxiv_2604_15398/DiscreteDivImage.lean) | Explicit linear right inverse $\mathrm{div}_h^\dagger : P_h \to V_h$ and proof of $\mathrm{range}(\mathrm{div}_h) = D_h^p$ (`lem:divh-image`). |
| [`DiscreteBoundaryLifting.lean`](Papers/arxiv_2604_15398/DiscreteBoundaryLifting.lean) | Single-layer boundary-edge divergence lifting `edgeLift` and exact low-mesh right inverses for $N = 2$ and $N = 3$. |
| [`DiscreteDoubleEdgeLifting.lean`](Papers/arxiv_2604_15398/DiscreteDoubleEdgeLifting.lean) | Two-layer outer boundary lifting `doubleEdgeLift` for $N \ge 4$ with mesh-uniform $H^1_0$ and $L_2^h$ bounds. |
| [`DiscreteSpectralBasis.lean`](Papers/arxiv_2604_15398/DiscreteSpectralBasis.lean) | Discrete cosine/sine orthogonal spectral bases on the $(N - 1) \times (N - 1)$ interior grid and Parseval identities. |
| [`DiscretePoissonPotential.lean`](Papers/arxiv_2604_15398/DiscretePoissonPotential.lean) | Spectral discrete Neumann-to-Dirichlet Poisson potential lifting and uniform gradient/boundary-trace bounds for interior-supported pressures. |
| [`DiscreteHardyAndLayerProfile.lean`](Papers/arxiv_2604_15398/DiscreteHardyAndLayerProfile.lean) | Discrete 1D Hardy inequality and exponential boundary-layer profile estimates. |
| [`DiscreteBoundaryCutoff.lean`](Papers/arxiv_2604_15398/DiscreteBoundaryCutoff.lean) | Smooth discrete wedge cutoff function and first-difference bounds near the boundary corners. |
| [`DiscreteBoundaryLayerField.lean`](Papers/arxiv_2604_15398/DiscreteBoundaryLayerField.lean) | Discrete streamfunction curl field `curlVel` and base boundary-layer potential construction. |
| [`DiscreteBoundaryLayerHardyX.lean`](Papers/arxiv_2604_15398/DiscreteBoundaryLayerHardyX.lean) | Horizontal discrete Hardy and difference-energy bounds for the base boundary-layer velocity field. |
| [`DiscreteBoundaryLayerHardyY.lean`](Papers/arxiv_2604_15398/DiscreteBoundaryLayerHardyY.lean) | Vertical discrete Hardy and difference-energy bounds for the base boundary-layer velocity field. |
| [`DiscreteBoundaryLayerCut.lean`](Papers/arxiv_2604_15398/DiscreteBoundaryLayerCut.lean) | Truncated boundary-layer velocity field `wCutVh` and horizontal-component $H^1_0$ energy bounds. |
| [`DiscreteBoundaryLayerCutY.lean`](Papers/arxiv_2604_15398/DiscreteBoundaryLayerCutY.lean) | Vertical-component $H^1_0$ energy bounds for the truncated boundary-layer velocity field `wCutVh`. |
| [`DiscreteBoundaryLayerAssembly.lean`](Papers/arxiv_2604_15398/DiscreteBoundaryLayerAssembly.lean) | Four-side divergence-free boundary-layer curl correction assembly turning the Poisson potential into a $V_h$ right inverse for $N \ge 4$. |
| [`DiscreteBabuskaAziz.lean`](Papers/arxiv_2604_15398/DiscreteBabuskaAziz.lean) | Interior discrete Dirichlet Poisson potential lifting, boundary streamfunction curl correction, mesh-uniform discrete Babuška–Aziz inequality (`lem:babuska-aziz`), and bounded divergence lifting (`lem:div-bound`). |
| [`RobustLossAndLaplace.lean`](Papers/arxiv_2604_15398/RobustLossAndLaplace.lean) | Robust variational residual loss $\mathcal{L}(u)$, two-sided error bounds, discrete weak Laplace formulation ($\alpha = \mu = 1$), and analytical manufactured/cavity solutions. |
| [`StokesWellPosedness.lean`](Papers/arxiv_2604_15398/StokesWellPosedness.lean) | First-order discrete Stokes operator $A$ and adjoint $A'$, graph-adjoint test space $\mathcal{V}_h$, `lem:adjoint-isomorphism`, `lem:adjoin-bound` (Claims 1–3), repaired `thm:stokes-well-posed`, $N = 2$ equality counterexample, and Dirichlet shift invariance. |
