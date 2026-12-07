# Inexact Scaled Gradient Projection Method (`arXiv:2106.04786v1`)

Lean 4 formalization of the mathematical theory in O. P. Ferreira, M. V. Lemes, and L. F.
Prudente, *"On the inexact scaled gradient projection method"* (`arXiv:2106.04786v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the mathematical statement discrepancies found when formalizing O. P. Ferreira,
M. V. Lemes, and L. F. Prudente, *"On the inexact scaled gradient projection method"*
(`arXiv:2106.04786v1`, `SGPMNonMon4Junho2021.tex`). Each item is
backed by a compiling counterexample on genuine carriers satisfying all standing assumptions of the
paper in [`ProjectionCounterexamples.lean`](Papers/arxiv_2106_04786/ProjectionCounterexamples.lean),
[`ConvergenceCounterexamples.lean`](Papers/arxiv_2106_04786/ConvergenceCounterexamples.lean), or
[`ComplexityCounterexamples.lean`](Papers/arxiv_2106_04786/ComplexityCounterexamples.lean), together with the sharp
repaired positive theorem proved under standard Lean axioms.

---

### 1. Missing $\sqrt{\mu}$ Factor in Lemma 7 (Section 2.1, `SGPMNonMon4Junho2021.tex:269–317`)

- **Source location**: Lemma 7, Eq. (10) (`SGPMNonMon4Junho2021.tex:271–273`) and proof
  step at `SGPMNonMon4Junho2021.tex:290` (`arXiv:2106.04786v1`).
- **Note**: Eq. (10) bounds $\varepsilon$ from above by
  $$\frac{\gamma \|u - \mathcal{P}_C^D(v)\|_D^2}{1 - \gamma + \|v - \mathcal{P}_C^D(v)\|_D + 2\gamma\|u - \mathcal{P}_C^D(v)\|_D + \mathrm{diam}\,C},$$
  using the unweighted Euclidean diameter $\mathrm{diam}\,C$. However, line 290 of the proof
  requires $\|z - \mathcal{P}_C^D(v)\|_D \le \mathrm{diam}\,C$ for $z \in C$, which does not hold
  when $D \in \mathcal{D}_\mu$ has $\mu > 1$: by Eq. (4) (`SGPMNonMon4Junho2021.tex:126`),
  $\|z - \mathcal{P}_C^D(v)\|_D \le \sqrt{\mu}\,\|z - \mathcal{P}_C^D(v)\| \le
  \sqrt{\mu}\,\mathrm{diam}\,C$.
- **Counterexample**: `Papers.arxiv_2106_04786.counterexample_le_epsi` in
  [`ProjectionCounterexamples.lean`](Papers/arxiv_2106_04786/ProjectionCounterexamples.lean) constructs $n = 2$,
  $\mu = 10000$, $D = 10000\,I_2 \in \mathcal{D}_\mu$, $C = \{0\} \times [-1/100, 1/100]$,
  $u = (0, 1/100)$, $v = (-1/10000, 0)$, $\gamma = 1/4$, $\varepsilon = 19/100$, and
  $w = (0, 19/10000) \in C$, satisfying the printed Eq. (10) and
  $\|w - \mathcal{P}_C^D(v)\|_D \le \varepsilon$ while $w \notin \mathcal{R}_{C,\gamma}^D(u, v)$.
- **Formalized statement**: `Papers.arxiv_2106_04786.ball_subset_inexactProjR_of_bounded` in
  [`ProjectionContainment.lean`](Papers/arxiv_2106_04786/ProjectionContainment.lean) replaces $\mathrm{diam}\,C$ with
  $\sqrt{\mu}\,\mathrm{diam}\,C$ (with no upper bound $\varepsilon < 1$ needed).

---

### 2. Lower-Bound Stopping Criterion Eq. (14) and Metric Weighting in Algorithm 1 (Section 2.1.1, `SGPMNonMon4Junho2021.tex:360–398`)

- **Source location**: Termination argument for Eq. (14) (`SGPMNonMon4Junho2021.tex:364–371`) and
  Frank–Wolfe Algorithm 1 (`SGPMNonMon4Junho2021.tex:375–398`, Eqs. (15)–(16))
  (`arXiv:2106.04786v1`).
- **Note**:
  1. `SGPMNonMon4Junho2021.tex:364` asserts that $v \notin C$ implies $\|\mathcal{P}_C^D(v) - v\|_D^2 - \|u - v\|_D^2 < 0$.
     When $u = \mathcal{P}_C^D(v) \in C$ and $v \notin C$, this difference is $0$, so the strict
     inequality Eq. (14) never holds (for example, $c_\ell \equiv \|u - v\|_D^2$ and
     $w^\ell \equiv u$). The sharp condition is $u \neq \mathcal{P}_C^D(v)$.
  2. Algorithm 1 (`SGPMNonMon4Junho2021.tex:377–395`) accepts an arbitrary matrix $D \in \mathcal{D}_\mu$ (line 379)
     and stops when $-s_\ell^* \le \gamma \|w^\ell - u\|_D^2$ (line 385), yet defines the
     objective $\psi(z) := \|z - v\|^2 / 2$ (line 375), the linear-optimization oracle
     Eq. (15) ($s_\ell^* = \langle w^\ell - v, z^\ell - w^\ell \rangle$, line 383),
     and the step size Eq. (16) in the unweighted Euclidean norm rather than the
     $D$-weighted inner product and norm $\langle D(w^\ell - v), z^\ell - w^\ell \rangle$ and
     $\|z^\ell - w^\ell\|_D^2$. When $D$ is not a scalar multiple of $I$, the unweighted oracle can
     satisfy the stopping test at $\ell = 0$ even when $w^0 \notin \mathcal{R}_{C,\gamma}^D(u, v)$.
  3. Moreover, finite termination of the $D$-weighted stopping test $-s_\ell^* \le \gamma \|w^\ell - u\|_D^2$ requires $u \neq \mathcal{P}_C^D(v)$ or $w^0 = u$ (assumed explicitly as `hu_init : u ≠ exactProj C D v ∨ run.w 0 = u` in `exists_frankWolfeWeighted_stop`), since if $u = \mathcal{P}_C^D(v)$ and $w^\ell \neq \mathcal{P}_C^D(v)$ for all $\ell$ (for instance on a polytope when $\mathcal{P}_C^D(v)$ lies in the relative interior of a face and $\gamma < 1/2$), strong convexity gives $-s_\ell^* \ge \frac{1}{2}\|w^\ell - u\|_D^2 > \gamma \|w^\ell - u\|_D^2$ at every step.
- **Counterexamples**:
  - `Papers.arxiv_2106_04786.counterexample_def_clsc_v_not_mem`
    ([`ProjectionCounterexamples.lean`](Papers/arxiv_2106_04786/ProjectionCounterexamples.lean)):
    $n = 1$, $D = 1$, $C = [0, 1]$, $v = -1 \notin C$, $u = 0 = \mathcal{P}_C^D(v)$,
    $\zeta = 1/2$, $c_\ell \equiv 1$, $w^\ell \equiv 0$.
  - `Papers.arxiv_2106_04786.counterexample_alg_condG_unweighted`
    ([`ProjectionCounterexamples.lean`](Papers/arxiv_2106_04786/ProjectionCounterexamples.lean)):
    $n = 2$, $\mu = 2$, $D = \mathrm{diag}(1, 2) \in \mathcal{D}_2$, simplex
    $C = \{(x_0, x_1) \ge 0 : x_0 + x_1 = 1\}$, $v = (0, 0)$, $u = w^0 = (1/2, 1/2)$,
    $\gamma = 1/4$, where $-s_0^* = 0 \le \gamma \|w^0 - u\|_D^2$ yet $w^0 \notin
    \mathcal{R}_{C,\gamma}^D(u, v)$.
- **Amended statements**: `Papers.arxiv_2106_04786.exists_lowerBound_criterion`,
  `Papers.arxiv_2106_04786.mem_inexactProjR_of_frankWolfe_stop`,
  `Papers.arxiv_2106_04786.mem_inexactProjR_one_of_frankWolfe_stop`,
  `Papers.arxiv_2106_04786.FrankWolfeWeightedRun`,
  `Papers.arxiv_2106_04786.frankWolfeWeighted_tendsto`, and
  `Papers.arxiv_2106_04786.exists_frankWolfeWeighted_stop` in
  [`PracticalProjections.lean`](Papers/arxiv_2106_04786/PracticalProjections.lean).

---

### 3. Forcing Parameter Interval in Algorithm 2 (Section 3, `SGPMNonMon4Junho2021.tex:412,441`)

- **Source location**: Algorithm 2, Step 1, Eq. (17) (`SGPMNonMon4Junho2021.tex:412`) and prose description (`SGPMNonMon4Junho2021.tex:441`) (`arXiv:2106.04786v1`).
- **Note**: Eq. (17) writes $\zeta_{\min} < \zeta_k \le 1$, whereas `SGPMNonMon4Junho2021.tex:441` writes $\zeta_{\min} \le \zeta_k < 1$. `InexProjSGPTrajectory.IsStep1` in [`Algorithm.lean`](Papers/arxiv_2106_04786/Algorithm.lean) adopts the inclusive interval $\zeta_{\min} \le \zeta_k \le 1$, which subsumes both readings while preserving $0 < \zeta_{\min} \le \zeta_k$.

---

### 4. Unconstrained Metric Variation Across Iterations in Section 5.1 (`SGPMNonMon4Junho2021.tex:682–716`)

- **Source location**: Corollary 15 (`SGPMNonMon4Junho2021.tex:682–684`), Theorem 16 (`SGPMNonMon4Junho2021.tex:697–699`),
  Corollary 17 (`SGPMNonMon4Junho2021.tex:704–706`), and Theorem 18 (`SGPMNonMon4Junho2021.tex:711–713`) (`arXiv:2106.04786v1`).
- **Note**: Lemma 14 (Eq. (35), `SGPMNonMon4Junho2021.tex:638–643`) bounds
  $\|x^{k+1} - x\|_{D_k}^2$ in terms of $\|x^k - x\|_{D_k}^2$ (both in the $D_k$-metric), whereas
  variable-metric quasi-Fejér convergence (Definition 1, `SGPMNonMon4Junho2021.tex:130–132`) requires bounding
  $\|x^{k+1} - x\|_{D_{k+1}}^2$ in terms of $\|x^k - x\|_{D_k}^2$. The proof of
  Corollary 15 (`SGPMNonMon4Junho2021.tex:690`) substitutes $\|x^{k+1} - x\|_{D_k}^2$ directly into Definition 1
  without controlling the change from $D_k$ to $D_{k+1}$. Under the standing assumptions
  $D_k \in \mathcal{D}_\mu$, **A1**, and **A2** alone (even with strict $\zeta_{\min} < \zeta_k < 1$
  and $\mathcal{R}_{C,(1-\zeta_k)/2}^{D_k}$ projections), an infinite trajectory can diverge to
  $+\infty$ when $\Omega^* = U \neq \varnothing$ (counterexample to Corollary 15, Theorem 16, and
  Theorem 18), or remain bounded and have multiple cluster points while failing to converge
  (counterexample to Corollary 17).
- **Counterexamples**:
  - `Papers.arxiv_2106_04786.counterexample_section5_unbounded_divergent`
    ([`ConvergenceCounterexamples.lean`](Papers/arxiv_2106_04786/ConvergenceCounterexamples.lean)):
    on $C = \mathbb{R}^2$ and $f(x_0, x_1) = \frac{1}{2} x_1^2$ ($\Omega^* = U = \mathbb{R} \times
    \{0\}$), varying $D_k \in \mathcal{D}_4$ produce an admissible `IsAlgRun` satisfying **A1**,
    summable **A2**, and $\zeta_{\min} < \zeta_k < 1$ with
    $x_0^k = \sum_{j=0}^{k-1} \frac{2}{j+2} \to +\infty$ and no cluster points.
  - `Papers.arxiv_2106_04786.counterexample_section5_bounded_nonconvergent`
    ([`ConvergenceCounterexamples.lean`](Papers/arxiv_2106_04786/ConvergenceCounterexamples.lean)):
    reversing the off-diagonal sign of $D_k$ keeps $(x^k)$ bounded with cluster points, yet $(x^k)$
    oscillates across $[0, 1] \times \{0\}$ and fails to converge.
- **Amended statements**: `Papers.arxiv_2106_04786.isQuasiFejerConvergent_auxiliaryLevelSet`,
  `Papers.arxiv_2106_04786.tendsto_stationary_of_auxiliaryLevelSet_nonempty`,
  `Papers.arxiv_2106_04786.no_clusterPt_properties`,
  `Papers.arxiv_2106_04786.tendsto_stationary_of_mapClusterPt`, and
  `Papers.arxiv_2106_04786.tendsto_solutionSet_of_solutionSet_nonempty` in
  [`FullConvergence.lean`](Papers/arxiv_2106_04786/FullConvergence.lean), proved under the Combettes–Vũ summable
  metric-growth hypothesis $D_{k+1} \le (1 + \eta_k) D_k$ ($\eta_k \ge 0$,
  $\sum_{k=0}^\infty \eta_k < \infty$), together with Loewner-antitone specializations
  $D_{k+1} \le D_k$.

---

### 5. Unconstrained Metric Variation in Convex Complexity Bounds Theorem 21 and Theorem 24 (Section 5.2, `SGPMNonMon4Junho2021.tex:793–848`)

- **Source location**: Theorem 21 (`SGPMNonMon4Junho2021.tex:793–798`, proof line 803) and Theorem 24 (`SGPMNonMon4Junho2021.tex:841–845`) (`arXiv:2106.04786v1`).
- **Note**: The proof of Theorem 21 (`SGPMNonMon4Junho2021.tex:803`) replaces $\|x^{k+1} - x^*\|_{D_k}^2$ from
  Lemma 14 with $\|x^{k+1} - x^*\|_{D_{k+1}}^2$ in order to telescope the sum over
  $k = 0, \ldots, N - 1$. Without controlling metric growth between $D_k$ and $D_{k+1}$, both the
  $\mathcal{O}(1/N)$ bound of Theorem 21 and the $\mathcal{O}(1/\varepsilon)$ evaluation bound of
  Theorem 24 fail for trajectories with $D_k \in \mathcal{D}_\mu$.
- **Counterexample**: `Papers.arxiv_2106_04786.counterexample_th_ccconv`
  ([`ComplexityCounterexamples.lean`](Papers/arxiv_2106_04786/ComplexityCounterexamples.lean)):
  on $C = \mathbb{R}$, $f(x) = \frac{1}{2} L x^2$ ($L = 10^{-5}$, $\Omega^* = \{0\}$),
  $\mu = 10^4$, $D_0 = 10^{-4} I_1$, $D_k = 10^4 I_1$ ($k \ge 1$), $\zeta_k \equiv 3/4 \in
  (\zeta_{\min}, 1)$, and $\nu_k \equiv 0$, every iterate $k < 30$ has
  $f(x^k) - f^* > 4 \times 10^{-6}$ while the unscaled Theorem 21 bound at $N = 30$ is
  $< 4 \times 10^{-6}$, and Theorem 24 yields $< 18$ evaluations for
  $\varepsilon = 4 \times 10^{-6}$ whereas at least $32$ evaluations are required.
- **Amended statements**: `Papers.arxiv_2106_04786.min_obj_sub_optimalValue_le_metricGrowth` and
  `Papers.arxiv_2106_04786.min_obj_sub_optimalValue_le` in
  [`IterationComplexity.lean`](Papers/arxiv_2106_04786/IterationComplexity.lean), and
  `Papers.arxiv_2106_04786.exists_eps_optimal_evalCount_le_metricGrowth` and
  `Papers.arxiv_2106_04786.exists_eps_optimal_evalCount_le` in
  [`EvaluationComplexity.lean`](Papers/arxiv_2106_04786/EvaluationComplexity.lean) (proved under summable metric growth
  $D_{k+1} \le (1 + \eta_k) D_k$ with factor $\exp(\sum_{j=0}^\infty \eta_j)$, and recovering the
  paper's exact constants when $D_{k+1} \le D_k$).

## Source & Attribution

- **Title**: *On the inexact scaled gradient projection method*
- **Author(s)**: Orizon P. Ferreira, Max V. Lemes, Leandro F. Prudente
- **Copyright**: Copyright © 2021 Orizon P. Ferreira, Max V. Lemes, Leandro F. Prudente (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04786 (`arXiv:2106.04786v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint, including repaired formulations and compiling counterexamples for the statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**:
  - Sections 1–5 are formalized across `Preliminaries.lean`, `ExactProjection.lean`, `InexactProjections.lean`, `ProjectionContainment.lean`, `PracticalProjections.lean`, `Algorithm.lean`, `LineSearchInstances.lean`, `PartialConvergence.lean`, `MaxTypeConvergence.lean`, `FullConvergence.lean`, `IterationComplexity.lean`, and `EvaluationComplexity.lean`.
  - Four statements in Sections 2.1, 2.1.1, 5.1, and 5.2 exhibit mathematical discrepancies in the printed preprint; `ProjectionContainment.lean`, `PracticalProjections.lean`, `FullConvergence.lean`, `IterationComplexity.lean`, and `EvaluationComplexity.lean` prove the sharp amended theorems, while `ProjectionCounterexamples.lean`, `ConvergenceCounterexamples.lean`, and `ComplexityCounterexamples.lean` provide compiling counterexamples on genuine carriers satisfying all standing assumptions of the paper (see `## Formalization Notes`).
  - Section 6 (`NumericalExperiments.lean`, `VectorizedExperiments.lean`) formalizes the least-squares + Rosenbrock matrix objective (Eq. (42)), Problem I ($SDD^+ \cap [L, U]$), Problem II (unit-trace spectrahedron), spectral Barzilai–Borwein steplengths and entrywise maximum-norm stopping criterion, the isometric symmetric vectorization pullback to $\mathbb{R}^{n(n+1)/2}$, and a joint non-degenerate `IsAlgRun` trajectory witness. Empirical MATLAB experiments, CPU-time tables, performance profiles, and Dykstra / top-$p$ eigenpair inner heuristics are out of mathematical scope.

## Module Map

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2106_04786/Preliminaries.lean) | Sections 1–2 | Problem data (`optimalValue`, `solutionSet`), smoothness descent (Lemma 1), stationarity (Eq. (2)), $\mathcal{D}_\mu$ (`scaledMatrixSet`), variable-metric quasi-Fejér convergence (Definition 1, Theorem 2) |
| [`ExactProjection.lean`](Papers/arxiv_2106_04786/ExactProjection.lean) | Section 2.1 | Exact weighted metric projection (`exactProj`, Eq. (5), Lemma 3, Remark 1) |
| [`InexactProjections.lean`](Papers/arxiv_2106_04786/InexactProjections.lean) | Section 2.1 | Relative feasible inexact projections $\mathcal{P}_{C,\zeta}^D$ (`inexactProjP`, Definition 2, Lemma 4) and $\mathcal{R}_{C,\gamma}^D$ (`inexactProjR`, Definition 3, Lemmas 5–6, Remark 5) |
| [`ProjectionContainment.lean`](Papers/arxiv_2106_04786/ProjectionContainment.lean) | Section 2.1 | Repaired neighborhood inclusion (`ball_subset_inexactProjR_of_bounded`, Lemma 7), containment (Proposition 8), descent & stationarity (Lemma 9) |
| [`PracticalProjections.lean`](Papers/arxiv_2106_04786/PracticalProjections.lean) | Section 2.1.1 | Lower-bound stopping criterion (Eqs. (13)–(14)) and $D$-weighted Frank–Wolfe convergence & finite termination (Algorithm 1) |
| [`Algorithm.lean`](Papers/arxiv_2106_04786/Algorithm.lean) | Section 3 | `InexProjSGPParameters`, Step 2 backtracking termination, `InexProjSGPTrajectory.IsAlgRun` & `IsFiniteStop` (Algorithm 2) |
| [`LineSearchInstances.lean`](Papers/arxiv_2106_04786/LineSearchInstances.lean) | Section 3 | Armijo, Grippo–Lampariello–Lucidi Max-type (Eqs. (22)–(23)), and Zhang–Hager Average-type (Eqs. (24)–(25)) line-search instances |
| [`PartialConvergence.lean`](Papers/arxiv_2106_04786/PartialConvergence.lean) | Section 4 | Non-monotone descent (Lemma 10), summability (Corollary 12), partial asymptotic convergence to stationary points (Proposition 11) |
| [`MaxTypeConvergence.lean`](Papers/arxiv_2106_04786/MaxTypeConvergence.lean) | Section 4 | Vanishing non-monotonicity and partial convergence for Max-type line search on bounded sublevel sets (Proposition 13, Remark 7) |
| [`FullConvergence.lean`](Papers/arxiv_2106_04786/FullConvergence.lean) | Section 5.1 | Quadratic inequality (Lemma 14), repaired full convergence under Combettes–Vũ summable metric growth and Loewner antitonicity (Corollaries 15 & 17, Theorems 16 & 18) |
| [`IterationComplexity.lean`](Papers/arxiv_2106_04786/IterationComplexity.lean) | Section 5.2 | Stepsize lower bound (Lemma 19), $\mathcal{O}(1/\sqrt{N})$ stationarity complexity (Theorem 20), repaired $\mathcal{O}(1/N)$ convex optimality complexity (Theorem 21) |
| [`EvaluationComplexity.lean`](Papers/arxiv_2106_04786/EvaluationComplexity.lean) | Section 5.2 | Function evaluation bound (Lemma 22), $\mathcal{O}(1/\varepsilon^2)$ stationarity evaluation complexity (Theorem 23), repaired $\mathcal{O}(1/\varepsilon)$ convex evaluation complexity (Theorem 24) |
| [`NumericalExperiments.lean`](Papers/arxiv_2106_04786/NumericalExperiments.lean) | Section 6 | Matrix objective (`expObjFun`, Eq. (42)), Problem I (`problemISet` on $SDD^+ \cap [L, U]$), Problem II (`unitTraceSpectrahedron`), spectral BB steplengths, `entryMaxStop` |
| [`VectorizedExperiments.lean`](Papers/arxiv_2106_04786/VectorizedExperiments.lean) | Section 6 | Isometric symmetric vectorization (`svecEuclideanEquiv`) pullback to $\mathbb{R}^{n(n+1)/2}$, `Fin 2` Problem II witness, joint non-degenerate `IsAlgRun` witness |
| [`ProjectionCounterexamples.lean`](Papers/arxiv_2106_04786/ProjectionCounterexamples.lean) | Sections 2.1, 2.1.1 | Compiling counterexamples `counterexample_le_epsi`, `counterexample_def_clsc_v_not_mem`, `counterexample_alg_condG_unweighted` |
| [`ConvergenceCounterexamples.lean`](Papers/arxiv_2106_04786/ConvergenceCounterexamples.lean) | Section 5.1 | Compiling counterexamples `counterexample_section5_unbounded_divergent` and `counterexample_section5_bounded_nonconvergent` |
| [`ComplexityCounterexamples.lean`](Papers/arxiv_2106_04786/ComplexityCounterexamples.lean) | Section 5.2 | Compiling counterexample `counterexample_th_ccconv` |
