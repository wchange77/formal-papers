# Formalisation of *A PDE-based Method for Shape Registration* (`arXiv:2103.16537`)

## Source & Attribution

- **Title**: *A PDE-based Method for Shape Registration*
- **Author(s)**: Esten Nicolai Wøien, Markus Grasmair
- **Copyright**: Copyright © 2021 Esten Nicolai Wøien, Markus Grasmair (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.16537 (`arXiv:2103.16537`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axiom profile**: Every theorem across all modules is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external `megatheorem` axioms, and zero open-conjecture axioms. All declarations live in `namespace Papers.arxiv_2103_16537` on canonical `Mathlib` (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory`, `BoundedContinuousFunction.arzela_ascoli`), `TauCeti` (gradients and absolutely continuous substitutions), and `PaperLib` (`PaperLib.Analysis.Viscosity.Semijet`) carriers.
- **Mathematical coverage**: All definitions, variational reformulations, existence theorems, dynamic programming principles, HJB viscosity existence/uniqueness/comparison results, monotone $Du$ and $D(u^2)$ schemes (including closed-form $\mathrm{U}_1, \mathrm{U}_\infty, \mathrm{V}_1, \mathrm{V}_\infty$ and `(DDP)`), filtered and central-difference schemes, backtracking discrete geodesic reconstruction, finite-difference SRVT approximations (Appendix A), `(DDP)` convergence (Appendix B), and analytical Section 7 constructions (Test problem C Möbius benchmark, landmark total value function $u_{\mathrm{tot}}$, $\arccos u_h(\bm 1)$ shape distance convergence, and unit-sphere geodesic bounds) of `arXiv:2103.16537` are formalised.
- **Source discrepancies & repairs**: Where statements in `arXiv:2103.16537` require additional hypotheses or corrections relative to their literal wording—including unbounded direction sets in Theorem 2, non-causal stencils in Assumption 2, typographical errors in Section 5 closed-form updates and central-difference schemes, `(0, 0)` membership and the `‖f‖_∞` stability bound in `(DDP)`, pointwise-norm assumptions in pre-shape geodesics, raw maximiser coincidence between $J$ and $J_c$, Möbius distance notation ($d(c_1, c_2) = 1$ vs. $\mathrm{dist}^{\mathcal{S}} = 0$), Section 7.4 slerp geodesic bounds, Lipschitz regularity of $u^2$, Calder footnote 1 viscosity equivalence, `ShapeSpace` pseudometric structure, and Appendix A finite-difference normalisation—both explicit counterexample theorems and sharp repaired theorems are formalised and documented in [Formalization Notes](#formalization-notes).
- **Non-theorem content**: Section 7 numerical experiment plots, Python/NumPy empirical timing benchmarks, and narrative discussion (Section 8) are empirical/prose rather than mathematical theorems; all analytical formulas and bounds appearing in Section 7 (Test problem C, $u_{\mathrm{tot}}$, $\arccos u_h(\bm 1)$, and Section 7.4 geodesic estimates) are formalised.

## Module Architecture

Root umbrella: [`Papers/arxiv_2103_16537.lean`](Papers/arxiv_2103_16537/) (re-exports all 23 submodules in `Papers/arxiv_2103_16537/`).

| Module | Source Section(s) | Main Contents |
| :--- | :--- | :--- |
| `Defs.lean` | Sec. 2–5, App. B | Ambient domains, `IsC1Immersion`, `srvt`, `invSrvt`, `IsPosDiffeo01`, `IsAdmissibleReparam`, `valueFunction`, direction sets `lpDirectionSphere`, HJB operators, grid discretisations, `IsValidInterpFamily`, `IsCausalInterpFamily`, `duSchemeOp`, `duSqSchemeRhs`, `ddpSchemeOp`, `ConvergesOnGrid`. |
| `SRVTPreShape.lean` | Sec. 2 | Scaled SRVT regularity & unit-$L^2$-sphere normalisation, `invSrvt` round-trip, `PreShapeSpace` `MetricSpace`, pre-shape geodesics under `NonnegNoncollinearOn01`, counterexample `exists_preShapeGeodesicCurve_not_immersion`. |
| `SRVTShapeSpace.lean` | Sec. 2 | Group structure of $\mathrm{Diff}_+(I)$, SRVT equivariance, simultaneous reparametrisation invariance, single-$\varphi$ shape distance reduction, `ShapeSpace` `PseudoMetricSpace`, `shapeGeodesicCurve`. |
| `OptimalReparamChainRule.lean` | Sec. 2 (Lemma 1) | Relaxed space $\Phi$, a.e. chain rule for $Q(c \circ \varphi)$, smooth density of $\mathrm{Diff}_+(I)$ in $\Phi$, equality of infima over $\mathrm{Diff}_+(I)$ and $\Phi^2$, functional reformulation via `srvObjective`. |
| `ValueFunctionPaths.lean` | Sec. 3, 3.1 | Compactness of $[0, 1]^2$, straight-line trajectories, Cauchy–Schwarz action bounds, affine rescaling, time-independence $u(t, x) = u(1, x)$. |
| `ValueFunctionMaximizer.lean` | Sec. 3.1 | Action-preserving $3$-Lipschitz and constant-$L^1$-speed path reparametrisations, dyadic Riemann-sum USC, Arzelà–Ascoli maximiser attainment `exists_maximizer_valueFunction`. |
| `ValueFunctionProperties.lean` | Sec. 3.1, Sec. 7.1 | Inflow boundary vanishing, Dynamic Programming Principle (`valueFunction_dpp`), trajectory ODEs, monotonicity, zero-locus iff, $1/2$-Hölder continuity of $u$, Lipschitz continuity of $u^2$, landmark `totalValueFunction` decomposition and flatness. |
| `OptimalReparamExistence.lean` | Sec. 2 (Lemma 1), Sec. 7 (Test problem C) | Bridge from $J_c$ to `valueFunction`, L-shaped surgery $\sup_{\Phi^2} J = \sup_{\Phi^2} J_c$, Bruveris attainment in $\Phi^2$, `shapeDistCurves_eq_arccos_valueFunction`, `J` vs. `J_c` maximiser sharpness witness, analytical Möbius benchmark Test problem C. |
| `SchemeFrameworkCore.lean` | Sec. 4 (Theorems 3–4) | Cartesian grid $[0, 1]_{1/N}^2$, finite/inflow partition, Barles–Souganidis half-relaxed limits `upperHalfRelaxed`/`lowerHalfRelaxed`, discrete-maximum touching transfer, Taylor finite-difference convergence. |
| `SchemeFrameworkDu.lean` | Sec. 3.2, 4.1 (Theorem 3) | Compactness of $A_r(1)$ ($1 \le r \le \infty$), causal DAG uniqueness and Knaster–Tarski large-$N$ existence for $Du$ schemes, $L^\infty$ stability, inflow boundary attainment, half-relaxed viscosity consistency. |
| `SchemeFrameworkQuad.lean` | Sec. 4.2 (Theorem 4) | Quadratic residual factorisation `duSqSchemeOp_eq_zero_iff`, `quadSqrtInterp` pullback, causal DAG existence/uniqueness, domination $u_{\mathrm{sq}} \ge u_{\mathrm{du}}$, zero-region exactness, and inflow boundary vanishing. |
| `ViscosityHJBEquiv.lean` | Sec. 3.2 (Assumption 1, Theorem 2) | Degeneracy on $\mathbb{R}_{\ge 0}^2$, unbounded sets $A_{\mathrm{hyp}}$ and $A_{\mathrm{vert}}$, Theorem 2 non-compact disproof `counterexample_thm_hjb_verticalDirectionSet`, conic sign equivalence and Calder Hamiltonian equivalence. |
| `ViscosityHJB.lean` | Sec. 3.2 (Theorem 2) | Viscosity existence `valueFunction_isHJBViscositySolution`, semicontinuous comparison principles (including positive-locus subsolutions), repaired Theorem 2 uniqueness for compact and hyperbolic direction sets. |
| `ProposedSchemesPart1.lean` | Sec. 5.1 ($\mathrm{U}_1$, $\mathrm{U}_\infty$) | Linear cell interpolation `linCellInterp`, exact monotonicity characterisation, causal validity on $A_r(1)$, Jensen bound under `quadSqrtInterp`, closed-form $\mathrm{U}_1$ and $\mathrm{U}_\infty$ solutions and ($\mathrm{U}_1$)/($\mathrm{U}_\infty$) formula corrections. |
| `ProposedSchemes.lean` | Sec. 5.2 ($\mathrm{V}_1$, $\mathrm{V}_\infty$) | Explicit $D(u^2)$ schemes $\mathrm{V}_1$ and $\mathrm{V}_\infty$, quadratic equality reduction, optimal direction attainment, and counterexamples to published ($\mathrm{V}_1$) and ($\mathrm{V}_\infty$) expressions. |
| `FilteredAndCentralSchemes.lean` | Sec. 5.3 | Filtered operator `filteredSchemeOp` stability and fallback, $A$-independent second-order central-difference schemes, optimal-direction attainment, and Section 5.3 central-difference formula corrections. |
| `BacktrackingAndApprox.lean` | Sec. 6, Sec. 7.4 | Ray-cell exit backtracking, `CoordLe` comparability, $\le 2N$ termination, $\Delta t$-independence of discrete objective and inverse SRVT, Section 7.4 geodesic bounds, slerp counterexamples and sharp `sec` repair. |
| `FDApprox.lean` | App. A | Backward finite-difference SRVT (`fdSrvt`, `fdSrvtStep`) and forcing (`fdForcing`, `fdForcingStep`), scaling laws, and uniform convergence on compact subsets of $(0, 1]$ and $(0, 1]^2$. |
| `SchemeConvergenceQuad.lean` | Sec. 4.1–4.2 (Theorems 3–4) | Barles–Souganidis uniform grid convergence for causal and non-causal $Du$ schemes (Theorem 3), causal $u$- and $v = u^2$-interpolated $D(u^2)$ schemes (Theorem 4), including $\mathrm{U}_1, \mathrm{U}_\infty, \mathrm{V}_1, \mathrm{V}_\infty$, and exact zero-region correspondence. |
| `DdpSchemeConvergence.lean` | Sec. 5.4 (`DDP`), App. B (Theorem 5) | DAG existence/uniqueness for `(DDP)`, sharp overshoot bound (`ddpScheme_le_sharp_bound`) + `‖f‖_∞` counterexample (`ddpScheme_exceeds_sup_norm`), `discreteConeBall` (`(0,0)` adjustment), and Theorem 5 for exact and perturbed forcings. |
| `PerturbedForcingDu.lean` | Sec. 4.1 | Causal forcing comparisons and perturbed-forcing Barles–Souganidis convergence for causal $Du$ schemes ($\mathrm{U}_1$, $\mathrm{U}_\infty$, general $\ell^r$). |
| `PerturbedForcingQuad.lean` | Sec. 4.2, 5.2 | Positive-locus viscosity consistency and perturbed-forcing Barles–Souganidis convergence for $u$- and $v = u^2$-interpolated $D(u^2)$ schemes ($\mathrm{V}_1$, $\mathrm{V}_\infty$, general $\ell^r$). |
| `EndToEndConvergence.lean` | Sec. 4.1 (Assumption 2), Sec. 7.3, App. A | Non-causal `IsValidInterpFamily` witness (`futMixInterp`), uniform grid bounds & local uniform convergence of `fdForcing`, `valueFunction_smul`, and end-to-end $\arccos(u_N(1, 1)) \to \mathrm{dist}^{\mathcal{S}}$ convergence across $\mathrm{U}_1, \mathrm{U}_\infty, \mathrm{V}_1, \mathrm{V}_\infty$, and `(DDP)`. |

## Formalization Notes

Formal audit of compiled mathematical claims in Esten Nicolai Wøien and Markus Grasmair, *"A PDE-based Method for Shape Registration"* (`arXiv:2103.16537`). All counterexamples and sharp repaired theorems below are formally proved in `Papers/arxiv_2103_16537/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 2 (Section 3.2): Omitted Compactness of the Direction Set

- **Source statement**: Theorem 2 (Section 3.2) assumes only Assumption 1a ($A \subset \mathbb{R}_{\ge 0}^2$, $\overline{\mathrm{cone}}(A) = \mathbb{R}_{\ge 0}^2$, $\inf_A |\bm\alpha| > 0$) and lists the unbounded sets $A_{\mathrm{hyp}} = \{\bm\alpha \in \mathbb{R}_{\ge 0}^2 : \alpha_1 \alpha_2 = \mathrm{const.}\}$ and $A_{\mathrm{vert}} = \{\bm\alpha \in \mathbb{R}_{\ge 0}^2 : \alpha_1 = \mathrm{const.}\}$ as satisfying Assumption 1a.
- **Counterexample**: For the unbounded admissible set `verticalDirectionSet 1` ($A_{\mathrm{vert}}$ with $\alpha_1 = 1$) and $f(x_1, x_2) = \max\{0, \frac{1}{2} - x_2\}$, `valueFunction f` fails to be a viscosity subsolution because `verticalDirectionSet 1` omits the vertical direction $(0, 1)$, making the supremum Hamiltonian strictly negative ($\le -1/\sqrt{48} < 0$) at the smooth upper contact point:
  - `Papers.arxiv_2103_16537.counterexample_thm_hjb_verticalDirectionSet` (`ViscosityHJBEquiv.lean`).
- **Sharp repair**: Assuming `IsCompactDirectionSet A` (Assumption 1b in addition to Assumption 1a) ensures existence and uniqueness of `valueFunction f` as the unique viscosity solution (`Papers.arxiv_2103_16537.valueFunction_isHJBViscositySolution`, `Papers.arxiv_2103_16537.valueFunction_unique_viscositySolution` in `ViscosityHJB.lean`), while $A_{\mathrm{hyp}}$ admits a separate Calder sign-equivalence uniqueness repair (`Papers.arxiv_2103_16537.valueFunction_unique_viscositySolution_hyperbolic` in `ViscosityHJB.lean`, via `hamiltonianEReal_hyperbolic_sign_equiv` in `ViscosityHJBEquiv.lean`).

### 2. Assumption 2 and Theorem 3 (Section 4.1): Non-Causal Stencils

- **Source statement**: Assumption 2b (Section 4.1) requires only localisation to the symmetric ball $B_{Ch}(\bm x)$, yet the proof of Theorem 3 (Section 4.1) restricts estimates to the causal past $B_{Ch}^-(\bm x) := \{\bm y \in I \cap B_{Ch}(\bm x) : \bm y \le \bm x\}$ and treats the grid $[0, 1]_h^2$ as a directed acyclic graph for finite-$N$ existence and stability.
- **Counterexample**: `Papers.arxiv_2103_16537.futMixInterp` satisfies every axiom of `IsValidInterpFamily` on $A_1(1)$ (`futMixInterp_isValidInterpFamily`), yet `Papers.arxiv_2103_16537.futMixInterp_exceeds_causal_max_and_no_solution_N1` (`EndToEndConvergence.lean`) proves that at $N = 2$ it exceeds $\max_{B_{Ch}^-(x)} u$ by $1/2$, and at $N = 1$ with $f \equiv 1$ it admits no grid solution $u$.
- **Sharp repair**:
  - Under the causal assumption `IsCausalInterpFamily A g` (localisation on $B_{Ch}^-(x) \setminus \{x\}$), DAG existence, uniqueness, and finite-$N$ comparison hold for all $N \ge 1$ (`exists_unique_duSchemeSolution_of_causal` in `SchemeFrameworkDu.lean`, `duScheme_convergesOnGrid_of_causal` in `SchemeConvergenceQuad.lean`, `duScheme_convergesOnGrid_of_perturbedForcing` in `PerturbedForcingDu.lean`).
  - Under the paper's non-causal `IsValidInterpFamily A g`, Knaster–Tarski fixed-point existence holds for all sufficiently large $N$ (`exists_duSchemeSolution_eventually_of_valid` in `SchemeFrameworkDu.lean`); `exists_duSchemeSolution_convergesOnGrid_of_valid` (`SchemeConvergenceQuad.lean`) establishes the existence of a uniformly bounded sequence of grid solutions (for sufficiently large $N$) converging uniformly to `valueFunction f`, whereas `duScheme_convergesOnGrid` (`SchemeConvergenceQuad.lean`) proves uniform convergence to `valueFunction f` for any uniformly bounded grid-solution sequence.

### 3. Section 5 Analytical Formulas and Central-Difference Schemes

Several closed-form expressions in Section 5 contain algebraic or index typos relative to the stated residual operators:

- **Scheme ($\mathrm{U}_1$) (Section 5.1)**:
  - `Papers.arxiv_2103_16537.u1ResidualPaper_ne` (`ProposedSchemesPart1.lean`): the published $h S_h$ relation has an overall sign reversal ($u_1^1 - u_{\mathrm{step}}$ instead of $u_{\mathrm{step}} - u_1^1$) relative to `gridStep N * duSchemeOp`, and `u1AlphaPaper_not_optimal` refutes the published $\bm\alpha^*$ (missing square root on the denominator norm).
  - Repaired by `u1StepVal`, `u1AlphaOpt`, and `duSchemeRhs_linCell_lp1` (which bundles optimal-direction attainment in `ProposedSchemesPart1.lean`).
- **Scheme ($\mathrm{U}_\infty$) (Section 5.1)**:
  - `Papers.arxiv_2103_16537.uInfResidualPaper_ne` and `uInfAlphaPaper_not_optimal` (`ProposedSchemesPart1.lean`) refute the published residual and $\bm\alpha^*$ expressions.
  - Repaired by `uInfStepVal`, `uInfAlphaOpt`, and `duSchemeRhs_linCell_lpTop` (which bundles optimal-direction attainment in `ProposedSchemesPart1.lean`).
- **Scheme ($\mathrm{V}_1$) (Section 5.2)**:
  - `Papers.arxiv_2103_16537.v1StepValPaper_erratum`, `v1ResidualPaper_ne`, and `v1AlphaPaper_not_optimal` (`ProposedSchemes.lean`) refute the published $v_1^1$, $2h\sqrt{v_1^1}S_h$, and $\bm\alpha^*$ formulas (including $v_0^1 - v_1^0$ vs. $v_0^1 + v_1^0$ under the radical and the $u_1^0$ index typo in $\bm\alpha^*$).
  - Repaired by `v1StepVal`, `v1AlphaOpt`, `duSqSchemeRhs_quadLinCell_lp1`, and `duSqSchemeOp_quadLinCell_lp1` (`ProposedSchemes.lean`).
- **Scheme ($\mathrm{V}_\infty$) (Section 5.2)**:
  - `Papers.arxiv_2103_16537.vInfStepValPaper_cond_erratum`, `vInfStepValPaper_boundary_erratum`, and `vInfAlphaPaper_not_optimal` (`ProposedSchemes.lean`) refute the published $v_1^1$ switching condition, the $u_0^0 + h f_1^1$ boundary branch (instead of $(h f_1^1 + \sqrt{(h f_1^1)^2 + v_0^0})^2$, with boundary residual missing the $2\sqrt{v_1^1}$ factor and reversing sign), and $\bm\alpha^*$.
  - Repaired by `vInfStepVal`, `vInfAlphaOpt`, `duSqSchemeRhs_quadLinCell_lpTop`, and `duSqSchemeOp_quadLinCell_lpTop` (`ProposedSchemes.lean`).
- **Central-difference schemes (Section 5.3)**:
  - `Papers.arxiv_2103_16537.centralDiffDu_alphaPaper_not_optimal`, `centralDiff2nd_centerApprox_erratum`, and `centralDiff2nd_alphaPaper_not_optimal` (`FilteredAndCentralSchemes.lean`) refute the published $\bm\alpha^*$ formulas (missing denominator square root in the $Du$ central-difference scheme and $u_1^0$ typo in the $D(u^2)$ central-difference scheme) as well as the $2u(\bm x) \approx u_0^1 + u_1^0$ center approximation in the $D(u^2)$ central-difference scheme.
  - Repaired by `centralDiffDuResidual_lp1_opt`, `centralDiff2ndQuad_identity`, and `centralDiffVResidual_lp1_opt` (`FilteredAndCentralSchemes.lean`).

### 4. Section 5.4 and Appendix B: Fully Discretised `(DDP)` Direction Set and Stability Bound

- **Unpunctured cone ball (Section 5.4)**: The example set $A_h = \{\bm\alpha \in \mathbb{N}_0^2 : |\bm\alpha| \le k h^{-r}\}$ omits the exclusion $\setminus \{\bm 0\}$ required by Assumption 3a. `Papers.arxiv_2103_16537.zero_mem_discreteConeBallPaper` (`DdpSchemeConvergence.lean`) shows $(0, 0) \in A_h$, violating `IsDiscreteDirectionFamily`. Excluding $(0, 0)$ yields `discreteConeBall` and `isDiscreteDirectionFamily_discreteConeBall`.
- **Stability bound $0 \le u(\bm x) \le \|f\|_\infty$ (Appendix B)**: The proof of Theorem 5 omits grid boundary clamping and claims $0 \le u(\bm x) \le \|f\|_\infty$. `Papers.arxiv_2103_16537.ddpScheme_exceeds_sup_norm` (`DdpSchemeConvergence.lean`) constructs an admissible family (`discreteConeBall 2 (1 / 2)`) with $f \equiv 1$ at $N = 3$ whose unique solution satisfies $u(1, 1) \ge 4/3 > 1 = \|f\|_\infty$.
  - **Sharp repair**: `Papers.arxiv_2103_16537.ddpScheme_le_amgm_barrier` and `ddpScheme_le_sharp_bound` establish $0 \le u_h(\bm x) \le \|f\|_\infty (\frac{x_1 + x_2}{2} + \eta_h)$ where $\eta_h = \max_{\bm\alpha \in A_h} h|\bm\alpha| \to 0$, which suffices for Theorem 5 (`ddpScheme_convergesOnGrid`, `DdpSchemeConvergence.lean`). (In addition, the displayed equation immediately preceding `(DDP)` in Section 5.4 omits the step size factor $h$ in the forcing term, which is present in `(DDP)` itself.)

### 5. Section 2: Pre-Shape Geodesic Immersion Condition and $J$ vs. $J_c$ Maximisers

- **Pre-shape geodesics (Section 2)**: The hypothesis $q_1(t) \neq -q_2(t)$ for all $t \in I$ ensures nowhere-vanishing geodesic velocity only when $|q_1(t)| = |q_2(t)|$, whereas SRVTs are normalised in $L^2(I)$. `Papers.arxiv_2103_16537.exists_preShapeGeodesicCurve_not_immersion` (`SRVTPreShape.lean`) exhibits immersions with $q_1(t) \neq -q_2(t)$ everywhere and $q_2(t_0) = -\alpha q_1(t_0)$ ($\alpha > 0, \alpha \neq 1$) whose interpolant `preShapeGeodesicCurve` vanishes at an interior $\tau_0 \in (0, 1)$.
  - **Sharp repair**: Requiring non-negative non-collinearity `NonnegNoncollinearOn01 (srvt c₁) (srvt c₂)` guarantees all geodesic interpolants are $C^1$ immersions (`isC1Immersion_preShapeGeodesicCurve`, `SRVTPreShape.lean`).
- **Convex relaxation $J$ vs. $J_c$ (Section 2)**: Replacing $J$ by $J_c$ is stated not to affect the maximisers. `Papers.arxiv_2103_16537.exists_maximizer_srvConvexObjective_not_srvObjective` (`OptimalReparamExistence.lean`) shows that when $\sup_{\Phi^2} J_c = 0$, $J_c$ admits maximisers (such as $(\mathrm{id}, \mathrm{id})$ with negative inner product) that do not maximise $J$.
  - **Sharp repair**: L-shaped reparametrisation surgery (`exists_admissibleReparam_srvObjective_eq_srvConvexObjective`) proves $\sup_{\Phi^2} J = \sup_{\Phi^2} J_c$ and gives simultaneous attainment (`exists_admissibleReparam_maximizer_srvObjective`), with exact maximiser equivalence in `maximizer_srvObjective_iff_ae_zero_of_maximizer_srvConvexObjective` (`OptimalReparamExistence.lean`).

### 6. Section 7: Möbius Distance Notation and Slerp Geodesic Bounds

- **Möbius test problem (Section 7)**: In Test problem C, the opening description writes $d(c_1, c_2) = 1$ while the later discussion writes $\mathrm{dist}^{\mathcal{S}} = 0$. Formalisation (`OptimalReparamExistence.lean`) confirms similarity `valueFunction_mobiusTestProblem = 1` and geodesic distance `shapeDistCurves_mobiusTestProblem = 0`.
- **Slerp geodesic difference bounds (Section 7.4)**: The displayed derivation claims $\max_{\tau \in [0, 1]} \|\gamma_h(\tau) - \gamma_\epsilon(\tau)\|_{L^2} = \max\{\|q_{1,h} - q_{1,\epsilon}\|_{L^2}, \|q_{2,h} - q_{2,\epsilon}\|_{L^2}\}$ and the corresponding $\pi$-times-endpoint upper bound for $\max_\tau \arccos \langle \gamma_h(\tau), \gamma_\epsilon(\tau)\rangle_{L^2}$. Both relations already fail even when $\theta_h = \theta_\epsilon = \theta \in (0, \pi)$ (equal weights $w_h(\tau) = w_\epsilon(\tau) = w_\theta(\tau)$) because slerp weights are non-convex ($w_\theta(\tau) + w_\theta(1-\tau) > 1$ for $\tau \in (0, 1)$, e.g. $w_\theta(1/2) + w_\theta(1/2) = \sec(\theta/2) > 1$), while differing $\theta_h \neq \theta_\epsilon$ adds additional weight-drift terms:
  - `Papers.arxiv_2103_16537.experiments_geodesic_max_equality_false` and `Papers.arxiv_2103_16537.experiments_geodesic_arccos_bound_false` (`BacktrackingAndApprox.lean`).
  - **Sharp repair**: `linear_geodesic_max_l2_eq` proves the exact maximum equality for linear interpolations, and `slerp_geodesic_l2_bound` establishes the quantitative slerp bound incorporating $\sec(\cdot)$ and weight-drift terms (`slerpWeight_add_le_inv_cos`, `BacktrackingAndApprox.lean`).

### 7. Section 3.1: Lipschitz Regularity of $v = u^2$

- **Source context**: Section 3 assumes only that $f : [0, 1]^2 \to \mathbb{R}_{\ge 0}$ is continuous, while Section 3.1 states that $u$ is $1/2$-Hölder continuous and $v := u^2$ is Lipschitz continuous, citing Calder (2017), Lemma 9.
- **Formalisation adjustment**: `Papers.arxiv_2103_16537.valueFunction_holder_half` (`ValueFunctionProperties.lean`) requires only `ContinuousOn f box01`, whereas `Papers.arxiv_2103_16537.lipschitzOnWith_valueFunction_sq` (`ValueFunctionProperties.lean`) additionally assumes `LipschitzOnWith K f box01`, matching the hypothesis of Calder (2017), Lemma 9.

### 8. Section 3.2 (Footnote 1): Calder Hamiltonian Viscosity Equivalence

- **Source context**: Footnote 1 in Section 3.2 remarks that the Hamiltonian $H(\bm x, \bm p) = -\sqrt{\max\{p_1, 0\} \max\{p_2, 0\}} + \frac{1}{2} f(\bm x)$ and Calder's squared Hamiltonian $-\max\{p_1, 0\} \max\{p_2, 0\} + \frac{1}{4} f(\bm x)^2$ always have the same sign and are therefore equivalent in the viscosity sense.
- **Formalisation adjustment**: When $f(\bm x) = 0$ and $\bm p \notin \mathbb{R}_{\ge 0}^2$, the conic Hamiltonian and Calder's Hamiltonian can differ in sign. Accordingly, exact viscosity equivalence in `ViscosityHJBEquiv.lean` is proved under positivity $f > 0$ on $(0, 1]^2$ (`Papers.arxiv_2103_16537.isHJBViscositySolution_iff_calder_of_pos`), or under coordinatewise monotonicity of $u$ for viscosity supersolutions (`Papers.arxiv_2103_16537.isHJBSupersolution_iff_calderSqrtH_of_monotone`).

### 9. Section 2: Shape Space `PseudoMetricSpace` Structure

- **Source context**: Section 2 describes $\mathrm{dist}^{\mathcal{S}}$ as a metric on the shape space quotient $\mathrm{Imm}(I, \mathbb{R}^d) / (\mathrm{Diff}_+(I) \times G)$.
- **Formalisation adjustment**: Because $\mathrm{Imm}(I, \mathbb{R}^d)$ consists of $C^1$ immersions while $\mathrm{Diff}_+(I)$ consists of $C^\infty$ orientation-preserving diffeomorphisms, two curves at zero infimal distance over $\mathrm{Diff}_+(I)$ need not be related by a $C^\infty$ diffeomorphism. Accordingly, `ShapeSpace` is formalised as a `PseudoMetricSpace` (`Papers.arxiv_2103_16537.instPseudoMetricSpaceShapeSpace` in `SRVTShapeSpace.lean`) rather than a `MetricSpace`.

### 10. Appendix A: Finite-Difference SRVT Normalisation and `(DDP)` Coupling

- **Source context**: Appendix A defines the backward finite-difference SRVT approximation $(c_i(t) - c_i(t - h)) / \sqrt{h |c_i(t) - c_i(t - h)|}$ without the $1 / \sqrt{\mathrm{Length}(c_i)}$ normalisation factor from Section 2, and also introduces a $(k, l)$-step finite-difference forcing for `(DDP)`.
- **Formalisation adjustment**:
  - Because the $1 / \sqrt{\mathrm{Length}(c_i)}$ factor is omitted in Appendix A, `fdForcing c₁ c₂ h` converges to $\sqrt{\mathrm{Length}(c_1)\,\mathrm{Length}(c_2)}\,f$ (`Papers.arxiv_2103_16537.tendsto_fdForcing`, `uniform_fdForcing` in `FDApprox.lean`), recovering $f$ directly when both curves have unit length (`tendsto_fdForcing_of_curveLength_eq_one`, `duScheme_fdForcing_arccos_tendsto_shapeDistCurves_of_unitLength`, `duSqScheme_quadInterp_fdForcing_arccos_tendsto_shapeDistCurves_of_unitLength`, `ddpScheme_fdForcing_arccos_tendsto_shapeDistCurves_of_unitLength`) or after rescaling $u_N(1, 1)$ by $1 / \sqrt{\mathrm{Length}(c_1)\,\mathrm{Length}(c_2)}$.
  - While pointwise consistency of the $(k, l)$-step approximation `fdForcingStep` is proved in `Papers.arxiv_2103_16537.tendsto_fdForcingStep` (`FDApprox.lean`), the end-to-end `(DDP)` grid convergence theorem `Papers.arxiv_2103_16537.ddpScheme_fdForcing_convergesOnGrid` (`EndToEndConvergence.lean`) couples the 1-step `fdForcing` rather than the $(k, l)$-step `fdForcingStep`.
