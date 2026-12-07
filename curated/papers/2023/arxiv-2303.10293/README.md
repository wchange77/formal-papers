# Covariance Steering for Systems Subject to Unknown Parameters (`arXiv:2303.10293v1`)

Lean 4 formalization of the mathematical theory, moment-pyramid propagation equations, sequential
convex programming (SCP) formulation, fixed-point stationarity and stochastic feasibility guarantees,
and analytical robotics models of **Jacob Knaup and Panagiotis Tsiotras**, *"Covariance Steering for
Systems Subject to Unknown Parameters"* (`arXiv:2303.10293v1`).

## Formalization Notes

### Statement and Formulation Notes for `arXiv:2303.10293v1`

This section records minor regularity hypotheses and typographical adjustments encountered while
formalizing `single_column.tex` (`arXiv:2303.10293v1`, Jacob Knaup
and Panagiotis Tsiotras, *"Covariance Steering for Systems Subject to Unknown Parameters"*). Each
substantive mathematical adjustment is paired with a self-contained, machine-checked counterexample
on a regular covariance steering problem in `Papers/arxiv_2303_10293/ErrataCounterexamples.lean`.

---

### 1. Proximal Trust-Region Regularization Smoothness at the Fixed Point

- **Source location (`arXiv:2303.10293v1`)**: Section 3.2, Equation (20) and inline definition of
  $\Delta_C$ (`single_column.tex`, lines 267–271), Problem (21) / Eq. (21a) (lines 275–278), and
  Theorem 1 (`single_column.tex`, lines 325–332).
- **Observation**: Line 271 defines the proximal trust-region penalty in the convexified objective
  as the unsquared Euclidean norm sum
  $$\Delta_C = \Delta_R \|v_k - \hat{v}_k\|_2 + \Delta_R \|\mathtt{vec}(L_k - \hat{L}_k)\|_2$$
  with $\Delta_R > 0$. Because the unsquared $\ell_2$ norm has a non-smooth cone kink at the origin,
  the literal objective (`convexCostUnsquared`) is not Fréchet differentiable at the fixed point
  $(L_k, v_k) = (\hat{L}_k, \hat{v}_k)$. Consequently, standard smooth gradient-based KKT
  stationarity (`Optimization.NonlinearProgram.IsKKTPoint`) cannot hold at the fixed point, and
  even in the subdifferential sense a non-stationary point of Problem (16) with nonzero gradient
  bounded by $\Delta_R$ can minimize the unsquared-penalty subproblem.
- **Formalization & counterexample**:
  - `Linearization.lean` defines both the literal unsquared penalty `stageProxPenaltyUnsquared` /
    `convexCostUnsquared` and the smooth squared-norm proximal penalty
    `stageProxPenaltySq` ($\Delta_R(\|v_k - \hat{v}_k\|_2^2 + \|L_k - \hat{L}_k\|_F^2)$) /
    `convexCost`, which has vanishing value and vanishing Fréchet derivative at $(L, v) = (\hat{L}, \hat{v})$.
  - `SequentialConvexProgramming.lean` defines both the literal unsquared Problem (21)
    `convexSubproblemUnsquared` (built with `convexCostUnsquared`) and the repaired subproblem
    `convexSubproblem` (built with `convexCost`), and proves Theorem 1
    (`scp_fixedPoint_stationary_and_stochasticFeasible`) for `convexSubproblem`.
  - `ErrataCounterexamples.lean` proves `erratum_unsquared_penalty_not_differentiable` (exhibiting
    a regular problem and reference pair with $\Delta_R = 1 > 0$ at which `convexCostUnsquared`
    fails `DifferentiableAt ℝ` at `packDecision polHat pyrHat`) and
    `erratum_unsquared_min_not_deterministic_kkt` (exhibiting a regular problem, well-posed
    ensemble, strictly positive state and input chance-constraint reference variances, and
    $\Delta_R = 10 > 0$ at which `packDecision polHat pyrHat` is a feasible global minimizer fixed
    point of `convexSubproblemUnsquared` while failing KKT stationarity for `deterministicNLP`).

---

### 2. Positive Reference Variances in Linearized Chance Constraints

- **Source location (`arXiv:2303.10293v1`)**: Section 3.2, Eqs. (18)–(19) (`single_column.tex`,
  lines 259–265), Problem (21) Eqs. (21g)–(21h) (lines 291–294), and Theorem 1
  (`single_column.tex`, lines 325–332).
- **Observation**: The concave square-root terms in the Cantelli chance constraints (16g)–(16h) are
  majorized by their first-order tangents around $\lambda_{x, i_x, k} = \alpha_{x, i_x}^\top
  \hat{\Sigma}[x_k, x_k] \alpha_{x, i_x}$ and $\lambda_{u, i_u, k} = \alpha_{u, i_u}^\top \hat{L}_k
  \hat{\Sigma}[x_k, x_k] \hat{L}_k^\top \alpha_{u, i_u}$, which divide by $2\sqrt{\lambda_{x, i_x, k}}$
  and $2\sqrt{\lambda_{u, i_u, k}}$. Because $\Sigma_0 \succeq 0$ and $\hat{L}_k$ need not have full
  row rank, $\lambda_{x, i_x, k} = 0$ or $\lambda_{u, i_u, k} = 0$ can occur on regular problems
  even with $\alpha_{x, i_x} \neq 0$, $\alpha_{u, i_u} \neq 0$, and $\hat{L}_k \neq 0$; at zero
  variance the square-root function is non-differentiable and the denominator $2\sqrt{\lambda}$
  vanishes.
- **Formalization & counterexamples**:
  - `Linearization.lean` proves global upper-majorization `stateChanceCon_le_stateChanceConLin`
    under `0 < stateChanceRefVar`, and `SequentialConvexProgramming.lean` states the explicit
    positivity conditions `0 < stateChanceRefVar` and `0 < inputChanceRefVar` in
    `isStochasticFeasible_of_convexSubproblem_fixedPoint`,
    `isKKTPoint_convexSubproblem_iff_deterministicNLP`, and
    `scp_fixedPoint_stationary_and_stochasticFeasible`. Notice that when `Nx = 0` or `Nu = 0`
    (as in Section 4), these universally quantified conditions over `Fin 0` hold vacuously.
  - `ErrataCounterexamples.lean` proves `erratum_zero_ref_variance_singularity` and
    `erratum_zero_input_ref_variance_singularity` on a regular two-stage problem
    (`singularityProb`, `N = 2`) paired with a well-posed ensemble (`singularityEns`), showing that
    when `stateChanceRefVar = 0` or `inputChanceRefVar = 0` on a propagated moment pyramid (even
    with nonzero feedback gain $\hat{L}_1 \neq 0$), `stateChanceCon` / `inputChanceCon` fails
    differentiability, `FirstOrderAgree` fails at the reference point, and the linearized formula
    diverges to $+\infty$ along positive-variance ray perturbations as the reference variance
    tends to $0^+$.

---

### 3. Linearization Reference Point in Appendix C Mean Recursion

- **Source location (`arXiv:2303.10293v1`)**: Appendix C, Eq. (C.20) — the first display system
  of Appendix C (`single_column.tex`, lines 939–948, specifically lines 946–947).
- **Observation**: In the summation over $j_{\ell_j + 1} = 1, \dots, n_p$ defining the linearized
  mean operator $\bar{f}$, line 947 writes
  $$(L_{k-\ell_j} - \hat{L}_{k-\ell_j})\,\mu[x_{k-\ell_j} p_{j_1} \ldots p_{j_{\ell_j+1}}]$$
  with an unhatted decision variable $\mu[\dots]$ instead of the reference value
  $\hat{\mu}[x_{k-\ell_j} p_{j_1} \ldots p_{j_{\ell_j+1}}]$ (compare line 943, where the nominal
  $\bar{B}$ term properly writes $(L_{k-\ell_j} - \hat{L}_{k-\ell_j})\hat{\mu}[\dots]$). Retained
  literally, the product $(L - \hat{L})\mu$ is bilinear rather than affine whenever
  $\tilde{B}_{j_{\ell_j+1}} \neq 0$.
- **Formalization & counterexample**:
  - `Linearization.lean` defines `meanStepLin` using `linBilinear (· *ᵥ ·) LHat (muExtHat j') L (muExt j')`,
    which uses $\hat{\mu}$ in $(L - \hat{L})\hat{\mu}$ and satisfies both `IsContinuousAffine` and
    `FirstOrderAgree` (`ConvexSubproblemCalculus.lean`).
  - `ErrataCounterexamples.lean` proves `erratum_appendixC_eqC1_not_affine` (referring to Eq. (C.20),
    the first display system of Appendix C, whose compiled LaTeX equation counter does not reset
    after Appendices A–B), showing that the literal expression with unhatted $\mu$ fails
    `IsContinuousAffine` and disagrees with `meanStepLin`.

---

### 4. Missing Matrix Transpose in Appendix C State-Covariance Linearization

- **Source location (`arXiv:2303.10293v1`)**: Appendix C, Eq. (C.22) — the third display system
  of Appendix C (`single_column.tex`, lines 964–997, specifically lines 975 and 994).
- **Observation**: In the expansion of $\bar{g}$ linearizing Eq. (B.17), the first term on
  line 975 reads
  $$\bar{B}\,\mathrm{lin}(v_{k-\ell_k}, \Sigma[p_{i_{\ell_i}}, x_{k-\ell_k} p_{j_{\ell_j}}])\,\bar{A}$$
  omitting the transpose on $\bar{A}^\top$ present in the nonlinear term
  $\bar{B} v_{k-\ell_k} \Sigma[p_{i_1}\dots p_{i_{\ell_i}}, x_{k-\ell_k} p_{j_1}\dots p_{j_{\ell_j}}]
  \bar{A}^\top$ of Eq. (B.17) (line 899; compare line 989, which includes $\bar{A}^\top$).
  Similarly, line 994 omits a transpose symbol in $(v_{k-\ell_k}^\top - \hat{v}_{k-\ell_k})$
  for $(v_{k-\ell_k}^\top - \hat{v}_{k-\ell_k}^\top)$.
- **Formalization & counterexample**:
  - `Linearization.lean` defines `quadCovBlockLin` and `stateCovStepLin` with the transposed right
    factors `A₁ᵀ` and `vHatᵀ`, preserving symmetry at diagonal blocks and exact collapse
    `stateCovStepLin_self` to `stateCovStep` at the linearization point.
  - `ErrataCounterexamples.lean` proves `erratum_appendixC_eqC3_missing_transpose` (referring to
    Eq. (C.22), the third display system of Appendix C, whose compiled LaTeX equation counter does
    not reset after Appendices A–B), showing that for a non-symmetric nominal state matrix $\bar{A}$
    the untransposed term disagrees with the transposed block even at the linearization point itself.

---

### 5. Minor Notational and Modeling Notes

- **Constant reference-curvature drift in Section 4.2 (`arXiv:2303.10293v1`, Equations 25–26,
  `single_column.tex`, lines 624–657)**: The discretized kinematic bicycle system includes the
  known deterministic affine offset $[0, -\bar{\dot{\psi}}_{\mathrm{ref}} \Delta t, 0]^\top$, whereas
  Section 2 Equation (1) states homogeneous linear dynamics $x_{k+1} = A x_k + B u_k + D w_k$.
  `Defs.lean` and `Examples.lean` model the full affine bicycle system directly via
  `AffineParametricDynamics` (`bicycleDynamics`) and prove via
  `AffineParametricDynamics.toAugmentedLinear_openLoopStep` (`bicycleDynamics_augmented_openLoopStep`)
  that standard homogeneous state augmentation $\tilde{x}_k = [x_k^\top, 1]^\top \in \mathbb{R}^{n_x + 1}$
  embeds the affine dynamics identically into `LinearParametricDynamics`. `bicycleProblem` forms
  the resulting 4D augmented `CovarianceSteeringProblem` over $\mathbb{R}^4$ (preserving the
  homogeneous coordinate `1` and nonzero drift `dConst` via `bicycleProblem_closedLoopState_last`),
  while `bicycleTerminalCov_posDef` and `bicycleProblem_sigmaF_castSucc` show that its terminal
  covariance restricts on the physical 3D coordinates to $\Sigma_F \succ 0$.
- **Intermediate derivation subscripts and Appendix C index shorthand (`arXiv:2303.10293v1`,
  `single_column.tex`, lines 287/290, 702, 821, 838, 847, 959–960, 998)**: In Problem (21),
  the TeX source labels for Eqs. (21e) and (21f) have swapped names (`eq:convex_p_cov` on the
  $\bar{g}$ state-covariance equation (21e) and `eq:convex_x_cov` on the $\bar{h}$ state–parameter
  cross-covariance equation (21f)); in Appendix B's motivating low-order expansions (lines 821 and
  838), $\tilde{B}_{j_2}^\top$ appears once for $\tilde{B}_{j_3}^\top$, and line 847 writes $x_k$
  for $x_{k+1}$ on the first intermediate display equality. In Appendix C Eq. (C.21) (lines
  959–960), lines 959–960 abbreviate the extended word $p_{i_1}\dots p_{i_{\ell_i}} p_{i_{\ell_i+1}}$
  as $p_{i_{\ell_i+1}}$ (dropping the preceding $p_{i_{\ell_i}}$ abbreviation used on line 958) and
  omit a closing parenthesis `)` at the end of line 960; line 998 similarly writes
  $p_{i_1}\dots p_{j_{\ell_j}}$ for $p_{j_1}\dots p_{j_{\ell_j}}$. Because `\setcounter{equation}{0}`
  appears once at line 702 before Appendix A without resetting per appendix, Eqs. (C.20), (C.21),
  and (C.22) are the first, second, and third display systems of Appendix C (with Eqs. (C.20) and
  (C.22) named using `eqC1`/`eqC3` in `ErrataCounterexamples.lean`). The general recurrence
  equations Eq. (B.17) (lines 891–912) and Eq. (B.19) (lines 923–929), and the formalizations in
  `MomentOperators.lean`, `MomentIdentities.lean`, and `Linearization.lean`, carry the full
  unshortened parameter-word indexing.

## Source & Attribution

- **Title**: *Covariance Steering for Systems Subject to Unknown Parameters*
- **Author(s)**: Jacob Knaup, Panagiotis Tsiotras
- **Copyright**: Copyright © 2023 Jacob Knaup, Panagiotis Tsiotras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.10293 (`arXiv:2303.10293v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2303_10293` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproved
conjecture hypotheses.

- **Formalized analytical content (`arXiv:2303.10293v1`, `single_column.tex`)**:
  - **Section 2 (Equations 1–9, Problem 10)**: discrete-time linear and affine systems with
    time-invariant random parameters $(p_1, \dots, p_{n_p})$ and additive stage disturbances $w_k$,
    mutual independence and orthogonality relations, initial state-parameter moment factorizations,
    linear chance constraints, expected quadratic stage cost, and stochastic covariance steering
    feasibility (`Defs.lean`, `MomentOperators.lean`, `Filtration.lean`).
  - **Section 3.1 & Appendices A–B (Equations 11–15, Problem 16, Appendices A and B)**: closed-loop
    dynamics under affine state feedback $u_k = L_k x_k + v_k$, recursive pyramid propagation
    operators $(f, g, h)$ for state-parameter monomials up to degree $N - t$ at stage $t$, inductive
    identification with true closed-loop expectations and covariances, exact equality of stochastic
    and deterministic quadratic costs, and conservative satisfaction of state/control chance
    constraints via one-sided Cantelli ambiguity bounds (`MomentPyramid.lean`,
    `MomentIdentities.lean`, `MomentPropagation.lean`).
  - **Section 3.2 & Appendix C (Equations 17–20, Problem 21, Algorithm 1, Theorem 1, Appendix C)**:
    bilinear and trilinear Taylor linearizations $\mathrm{lin}(\cdot)$, linearized propagation maps
    $(\bar{f}, \bar{g}, \bar{h})$, linearized chance constraints and Cantelli majorization,
    KKT optimality and polyhedral multiplier existence (without requiring LICQ), outer SCP
    iteration (`scpPolicyStepDiff`, `IsSCPStep`, `IsSCPIterateSequence`, `scpStep`, `scpIterate`),
    and Theorem 1 proving that any fixed-point KKT solution, local/global subproblem minimizer, or
    Algorithm 1 step/iterate fixed point is both a KKT stationary point of the nonconvex
    deterministic moment program and stochastically feasible for the original covariance steering
    problem (`Linearization.lean`, `StationarityCalculus.lean`, `ConvexSubproblemCalculus.lean`,
    `SequentialConvexProgramming.lean`).
  - **Section 4 (Equations 22–26)**: planar holonomic spacecraft dynamics, three uncertainty
    configurations, and a closed-loop relaxed stochastic feasibility witness on scenario 0 under
    the terminal covariance LMI $\Sigma[x_N, x_N] \preceq \Sigma_F$ (`spacecraft_scenario0_relaxed_feasible`),
    path-following linearized kinematic bicycle dynamics together with its full 4D homogeneous
    state-augmented problem `bicycleProblem` (preserving constant reference-heading drift via
    `bicycleDynamics_augmented_openLoopStep` and `bicycleProblem_closedLoopState_last`, with
    strictly positive-definite 3D physical target covariance `bicycleTerminalCov_posDef` and
    closed-loop feasibility transfer `bicycleProblem_stochasticFeasible_of_deterministicFeasible`,
    `Examples.lean`), and an explicit closed-loop multi-stage witness exhibiting nonzero
    state-parameter correlation $\mathbb{E}[x_1 p_1] \neq \mathbb{E}[x_1]\mathbb{E}[p_1]$,
    strictly positive chance-constraint reference variances, global subproblem optimality, KKT
    stationarity, Algorithm 1 `scpStep`/`scpIterate` fixed-point invariance, and stochastic
    feasibility (`StationarityWitness.lean`).
- **Formulation adjustments & empirical scope**:
  - Four minor statement/formula topics (accompanied by six machine-checked counterexample
    theorems) in Section 3.2 and Appendix C, plus minor notational notes, are documented in
    `## Formalization Notes` and `ErrataCounterexamples.lean`.
  - Numerical Monte Carlo trajectory plots and external SDP/ellipsoidal solver benchmark curves in
    Section 4 (Figures 1–3 and 5) are empirical simulation illustrations rather than analytical
    theorems.

## Shared Mathematical Foundations

The formalization states probability, chance-constraint, and nonlinear-programming objects directly
on shared upstream types:

- `PaperLib.Optimization.MomentChance.MeanCovariance`:
  `ChanceConstrained.meanCovAmbiguitySet`, `ChanceConstrained.cantelliReliabilityIndex`, and
  distributionally robust halfspace chance-constraint duality.
- `PaperLib.Probability.LinearQuadraticGaussian.Basic`:
  `ProbabilityTheory.vecMean`, `ProbabilityTheory.vecCov`, `ProbabilityTheory.secondMomentMatrix`,
  and trace-expectation identities for quadratic forms.
- `PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker`:
  `Optimization.NonlinearProgram`, `IsFeasible`, `feasibleSet`, and Fréchet `IsKKTPoint`.
- `PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality`:
  `VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron` for constraint-qualification-free
  KKT multiplier existence over polyhedral feasible sets.

## Module Guide

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | `LinearParametricDynamics`, `AffineParametricDynamics` (`toAugmentedLinear`), `AffineFeedbackPolicy`, `LinearChanceConstraints`, `QuadraticStageCost`, `CovarianceSteeringProblem`, `StochasticSteeringEnsemble`, `IsStochasticFeasible` |
| `MomentOperators.lean` | Parameter monomial products `paramWordProd`, raw moments, cross-covariances, initial moment maps, and single-step operators `meanStep` ($f$), `paramCovStep` ($h$), `stateCovStep` ($g$) |
| `MomentPyramid.lean` | Truncated moment pyramid `MomentPyramid`, recursive evaluator `propagateMoments`, `deterministicCost`, `stateChanceCon`, `inputChanceCon`, and deterministic feasibility predicates |
| `Filtration.lean` | Stage filtration `stageSigma`, adaptedness, noise-stage independence, $L^m$ integrability of closed-loop trajectories and parameter words, and pairwise orthogonality |
| `MomentIdentities.lean` | Exact initial ($t = 0$) and single-step ($t \mapsto t + 1$) stochastic moment and cross-covariance recurrences (Appendices A and B) |
| `MomentPropagation.lean` | `propagateMoments_eq_stochasticMoments`, `stochasticCost_closedLoop_eq_deterministicCost`, Cantelli chance-constraint bounds, and `stochasticFeasible_of_deterministicFeasible` |
| `Linearization.lean` | `linBilinear`, `linTrilinear`, linearized moment operators `meanStepLin` ($\bar{f}$), `paramCovStepLin` ($\bar{h}$), `stateCovStepLin` ($\bar{g}$), `stateChanceConLin`, `inputChanceConLin`, `convexCost`, and `convexCostUnsquared` |
| `StationarityCalculus.lean` | Unified Euclidean decision space `DecisionVec`, `IsContinuousAffine`, and Fréchet `FirstOrderAgree` calculus |
| `ConvexSubproblemCalculus.lean` | Continuous affinity, convexity (`convexOn_convexCost`), and linearization-point `FirstOrderAgree` theorems for all subproblem constraints and objective terms |
| `SequentialConvexProgramming.lean` | `deterministicNLP`, `convexSubproblemUnsquared`, `convexSubproblem`, `convex_feasibleSet_convexSubproblem`, `exists_isKKTPoint_of_isLocalMinOn`, Algorithm 1 (`scpPolicyStepDiff`, `IsSCPStep`, `IsSCPIterateSequence`, `scpStep`, `scpIterate`), and Theorem 1 (`scp_fixedPoint_stationary_and_stochasticFeasible`, `scp_fixedPoint_of_isLocalMinOn`, `scp_fixedPoint_of_isMinOn`, `scp_fixedPoint_of_isSCPStep`, `scp_fixedPoint_of_isSCPIterateSequence`, `scp_fixedPoint_of_scpStep`) |
| `Examples.lean` | Section 4.1 spacecraft (`spacecraftDynamics`, `spacecraftProblem`, `spacecraft_scenario0_relaxed_feasible`) and Section 4.2 4D state-augmented kinematic bicycle (`bicycleDynamics`, `bicycleDynamics_augmented_openLoopStep`, `bicycleTerminalCov_posDef`, `bicycleProblem`, `bicycleProblem_closedLoopState_last`, `bicycleProblem_stochasticFeasible_of_deterministicFeasible`) |
| `StationarityWitness.lean` | Explicit two-stage joint KKT fixed-point, Algorithm 1 invariance, nonzero state-parameter correlation, and `IsStochasticFeasible` witness `exists_stationary_fixedPoint_and_stochasticFeasible` |
| `ErrataCounterexamples.lean` | Six machine-checked counterexamples accompanying the formulation notes in `## Formalization Notes` |
