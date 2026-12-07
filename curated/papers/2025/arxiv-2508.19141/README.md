# Formalization of *A Theory of Goal-Oriented Medium Access: Protocol Design and Distributed Bandit Learning*

Lean 4 formalization of Federico Chiariotti and Andrea Zanella, *A Theory of Goal-Oriented Medium Access: Protocol Design and Distributed Bandit Learning* (`arXiv:2508.19141v1`), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below concern compiled text in `paper.tex` (`arXiv:2508.19141v1`). Each discrepancy is accompanied by a compiling formal counterexample in the Lean 4 modules.

### 1. Pull-Based Action Rule Omitting Transmission Cost (Section II-A, Equation 2)

- **Location**: Section II-A, Equation (2) (`paper.tex`, line 208).
- **Note**: Equation (1) (`paper.tex`, line 204) defines the instantaneous pull-based reward as $R^{\mathrm{pull}}(a^{\mathrm{pull}}) = \max\{0, V_{a^{\mathrm{pull}}} - \psi\}$, whose expectation is $\mathbb{E}[V_n \mid V_n > \psi]\Pr[V_n > \psi] - \psi \Pr[V_n > \psi]$. Equation (2) omits the $-\psi \Pr[V_n > \psi]$ transmission-cost term and writes $a^{\mathrm{pull}} = \arg\max_{n \in \mathcal{N}} \mathbb{E}[V_n \mid V_n > \psi]\Pr[V_n > \psi]$. When $\psi > 0$, maximizing only the unadjusted tail expectation $\sum_{v > \psi} v p_{n,v}$ can select a node with strictly lower true expected pull reward $\sum_{v \in \mathcal{V}} p_{n,v} \max\{0, v - \psi\}$.
- **Formalization**: `expectedPullReward` uses the exact expectation $\sum_{v \in V} p_{n,v} \max\{0, v - \psi\}$, `expectedPullReward_eq_weightedTailExpectation_sub` records the exact identity relating the two quantities, and `exists_weightedTailExpectation_suboptimal_pull` (`Papers/arxiv_2508_19141/Defs.lean`) exhibits a two-node counterexample at $\psi = 1$.

### 2. Prose Characterization of $\varepsilon$-Nash Equilibrium in Theorem 1 (Section III, Theorem 1)

- **Location**: Section III, Theorem 1 (`paper.tex`, line 285).
- **Note**: Theorem 1 glosses an $\varepsilon$-Nash equilibrium as "a solution with an expected reward within $\varepsilon$ from that of an NE." Under the standard game-theoretic definition of unilateral $\varepsilon$-Nash equilibrium (`GameTheory.IsEpsNashEquilibriumOn`, where no single player can improve its payoff by more than $\varepsilon$ via a unilateral deviation), this equivalence does not hold: an $\varepsilon$-Nash equilibrium can have expected reward strictly lower than every exact Nash equilibrium by more than $\varepsilon$.
- **Formalization**: `exists_epsNashEquilibriumOn_of_maximal_ibrPath` (`Papers/arxiv_2508_19141/PotentialAndEquilibria.lean`) proves that $\varepsilon$-improving iterated best-response paths terminate in at most $\lfloor 2 |\mathcal{N}| (V_{\max} + |\psi|) / \varepsilon \rfloor$ steps at a constrained unilateral $\varepsilon$-Nash equilibrium (`GameTheory.IsEpsNashEquilibriumOn`), while `exists_epsNashEquilibrium_far_reward_from_ne` constructs a concrete 4-node network with $\mathcal{V} = \{1\}$, $\psi = 1/100$, and $\varepsilon = 1/50$ where the symmetric strategy $x_{n,1} = 99/100$ is an $\varepsilon$-Nash equilibrium yet lags every exact Nash equilibrium in expected reward by more than $\varepsilon$.

### 3. Threshold Grid Restriction in Problem (P3) Without a Lower Threshold (Section III-A, Corollary 2.1)

- **Location**: Section III-A, Corollary 2.1 and Problem (P3) (`paper.tex`, lines 340–347).
- **Note**: Corollary 2.1 restricts the threshold optimization problem (P3) to $\boldsymbol{\theta} \in \mathcal{V}^{|\mathcal{N}|}$ under the strict convention $x_{n,v} = \mathbf{1}_{v > \theta_n}$. Unless $\mathcal{V}$ includes a threshold permitting full transmission when optimal (for instance, $0 \in \mathcal{V}$ when $\mathcal{V} \subseteq [0, \infty)$ and $\psi \ge 0$, or adjoining any sub-minimum threshold $\theta_{\bot} < \min \mathcal{V}$), every $\theta_n \in \mathcal{V}$ forces $x_{n, \min \mathcal{V}} = 0$, so Problem (P3) over $\mathcal{V}^{|\mathcal{N}|}$ need not admit any Nash equilibrium of (P1).
- **Formalization**: `isNashEquilibriumOn_of_isMaxOn_finset_grid` recovers the exact $\mathcal{V}^{|\mathcal{N}|}$ statement under $0 \in \mathcal{V}$, $\mathcal{V} \subseteq [0, \infty)$, and $\psi \ge 0$, `isNashEquilibriumOn_of_isMaxOn_insert_below` proves Corollary 2.1 unconditionally over $(\{\theta_{\bot}\} \cup \mathcal{V})^{|\mathcal{N}|}$ whenever $\forall v \in \mathcal{V},\, \theta_{\bot} < v$, and `exists_cor21_counterexample_without_zero` (`Papers/arxiv_2508_19141/BestResponse.lean`) verifies that on $\mathcal{V} = \{1, 2\}$ with $N = 2$, $\psi = 0$, $p_{\cdot, 1} = 9/10$, and $p_{\cdot, 2} = 1/10$, no profile in $\mathcal{V}^2$ is a Nash equilibrium of (P1).

### 4. Typographical Indices in Continuous Best-Response Threshold (Section III-B, Equation 15)

- **Location**: Section III-B, Theorem 3, Equation (15) (`paper.tex`, line 374).
- **Note**: Equation (15) prints $\psi / \theta_n$ in place of $\psi / \zeta_n$ and $Q_n(p)$ in place of $Q_m(p)$ inside the sum over $m \neq n$, whereas Equation (17) (`paper.tex`, line 385) gives the intended formula $P_n\big(\psi / \zeta_n + \sum_{m \neq n} \frac{\int_0^1 Q_m(p) x_m(p)\,dp}{1 - \bar{x}_m}\big)$.
- **Formalization**: `contBestResponseValue` and `contBestResponseQuantile` formalize Equation (17), and `exists_eq15_typo_mismatch` (`Papers/arxiv_2508_19141/ContinuousDomain.lean`) exhibits a two-node counterexample at $\psi = 0$ where the literal Equation (15) expression fails to be a best response.

### 5. Optimal Symmetric Threshold for Pareto Distributions (Section IV-B, Table I) and Algorithm 1 Loop Sentinel

- **Location**: Section IV-B, Table I (`paper.tex`, line 452) and Algorithm 1 (`paper.tex`, line 477).
- **Note**: For $N$ i.i.d. nodes with $\mathrm{Pareto}(z, \alpha)$ Value of Information ($\alpha > 1$, $z > 0$) and $\psi = 0$, the symmetric equal-value expected reward for $v_{\mathrm{eq}} \ge z$ is
  $$\mathbb{E}[R \mid v_{\mathrm{eq}}] = N \cdot \frac{\alpha z^\alpha}{\alpha - 1} v_{\mathrm{eq}}^{1 - \alpha} \left(1 - \left(\frac{z}{v_{\mathrm{eq}}}\right)^\alpha\right)^{N - 1}.$$
  Setting $u = (z / v_{\mathrm{eq}})^\alpha \in (0, 1]$ reduces maximization to $u^{1 - 1/\alpha}(1 - u)^{N - 1}$, whose unique stationary point on $(0, 1]$ is $u^* = \frac{\alpha - 1}{\alpha N - 1}$, giving $v_{\mathrm{eq}}^* = z \left(\frac{\alpha - 1}{\alpha N - 1}\right)^{-1/\alpha}$. Table I prints $\alpha(N - 1)$ in place of $\alpha - 1$ in the numerator ($z \left(\frac{\alpha(N - 1)}{\alpha N - 1}\right)^{-1/\alpha}$), which is undefined at $N = 1$ and strictly suboptimal for $N \ge 2$. Separately, Algorithm 1 line 2 (`paper.tex:477`) sets $\boldsymbol{\theta}^{(1)} \gets \mathbf{0}$ before `while` $\boldsymbol{\theta}^{(i)} \neq \boldsymbol{\theta}^{(i-1)}$, which would exit before executing a best-response sweep when $\boldsymbol{\theta}^{(0)} = \mathbf{0}$.
- **Formalization**: `pareto_optimal_equalValue_maximizes` proves global optimality of $z \left(\frac{\alpha - 1}{\alpha N - 1}\right)^{-1/\alpha}$ on $[z, \infty)$ for all $N \ge 1$ and $\alpha > 1$, and `exists_pareto_table1_mismatch` (`Papers/arxiv_2508_19141/EqualValueTable.lean`) verifies strict suboptimality of the printed formula at $N = 2, z = 1, \alpha = 2$. In `Papers/arxiv_2508_19141/LibraProtocol.lean`, `libraAlgorithmRun` iterates `libraRound` from `libraEqualValueInit` and tests the fixed-point condition $\boldsymbol{\theta}^{(k+1)} = \boldsymbol{\theta}^{(k)}$ (`exists_libraAlgorithm_fixedPoint_isNashEquilibriumOn`).

### 6. Collision-Count Denominator in Section V Prose Proof (Section V-B)

- **Location**: Section V-B, proof of Theorem 4 (`paper.tex`, lines 591–593).
- **Note**: When node $n$ is silent and a collision occurs (meaning at least two other nodes transmitted, an event of probability $\alpha_n(i) - \beta_n(i)$), the prose proof writes $N_c = (\bar{\rho}(i) - \rho_n(i) - \beta_n(i))\alpha_n(i)^{-1}$ (and prints $\rho_n(i)$ twice in line 593 where the first occurrence denotes $\bar{\rho}(i)$), whereas Algorithm 2 (`paper.tex`, line 546) divides by $\alpha_n(i) - \beta_n(i)$. Dividing by $\alpha_n(i)$ instead of $\alpha_n(i) - \beta_n(i)$ introduces a strict positive bias whenever $\psi > 0$, $\beta_n(i) > 0$, and $\alpha_n(i) - \beta_n(i) > 0$.
- **Formalization**: `semiBanditEstimate` implements Algorithm 2 with denominator $\alpha_n - \beta_n$, `expected_semiBanditEstimate_eq_thresholdExpectedReward` (`Papers/arxiv_2508_19141/BanditLearning.lean`) and `integral_semiBanditProfileEstimate_eq` (`Papers/arxiv_2508_19141/BanditGeneralMeasure.lean`) prove exact unbiasedness, and `prose_nc_bias_of_silent` / `exists_prose_nc_bias_mismatch` (`Papers/arxiv_2508_19141/BanditLearning.lean`) quantify the bias and exhibit a concrete three-node counterexample.

## Source & Attribution

- **Title**: *A Theory of Goal-Oriented Medium Access: Protocol Design and Distributed Bandit Learning*
- **Author(s)**: Federico Chiariotti, Andrea Zanella
- **Copyright**: Copyright © 2025 Federico Chiariotti, Andrea Zanella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.19141 (`arXiv:2508.19141v1`); arXiv cs.NI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algorithms, lemmas, propositions, theorems, and corollaries in the compiled source of `arXiv:2508.19141v1` (`paper.tex`), proven under standard Lean axioms:

- **System Model (Section II)**: Pull-based reward and weighted tail expectation (Equations 1–2), push-based collision-channel expected reward and constrained optimization problem (P1) (Equations 3–5), and the symmetric binary anomaly example comparing `expectedReward` against `cdnsStrategy` for general $N \ge 2$ (`p < 1/N`) and $N = 2$ (Section II-C).
- **Non-Convexity & Potential Game Analysis (Section III)**: Hessian indefiniteness and non-convexity of the discrete GoMA minimization objective (Lemma 1.1, Equations 6–8), exact and ordinal potential game structure, existence of constrained pure Nash equilibria, $O(1/\varepsilon)$ bound on iterated best-response (`IBRStepOn` / `IsIBRPathOn`) and $\varepsilon$-improvement paths terminating at constrained `GameTheory.IsEpsNashEquilibriumOn` points, and finite best-response property on discrete threshold grids (Theorem 1).
- **Best-Response Threshold Characterization (Section III-A)**: Closed-form optimal best-response thresholds and optimality of deterministic threshold policies for both general mixed strategies and threshold profiles (Theorem 2, Problem P2, Equation 9, Corollary 2.1, Problem P3, Equation 13), both over `V` (under $0 \in V$, $V \subseteq [0, \infty)$, $\psi \ge 0$) and unconditionally over `insert θ_bot V` (`∀ v ∈ V, θ_bot < v`).
- **Continuous Value Domains (Section III-B)**: Probability integral transform and quantile-space expected reward (Equation 14), measurable quantile best-response threshold optimality including the $\zeta_n = 0$ boundary (Theorem 3, Problem P4, Equations 15–18), and the continuous extension of Corollary 2.1 over `[0, 1]^N`.
- **LIBRA Protocol & Symmetric Equal-Value Analysis (Section IV)**: Canonical Dominant Node Strategy (cDNS) equilibrium analysis at $\psi = 0$ and instability for $\psi > 0$, discrete and continuous equal-value strategies (Equations 19–20), closed-form conditional expectations and optimal symmetric thresholds for Uniform, Exponential, Gaussian, and Pareto distributions (Table I), and finite convergence of the LIBRA sequential best-response algorithm initialized at `optimalEqualValueDiscrete` (Algorithm 1) to a constrained pure Nash equilibrium.
- **Distributed Semi-Bandit Learning (Section V)**: $\varepsilon$-Hedge softmax action selection and Robbins–Monro reward estimate updates (Equations 21–23), counterfactual semi-bandit reward estimation (Algorithm 2), and exact conditional/unconditional unbiasedness and finite variance (Theorem 4) both on finite discrete supports `V : Finset ℝ` (with explicit variance bounds guarding all $\alpha_n$ and $\alpha_n - \beta_n$ regimes) and on arbitrary independent finite-variance probability measures `μ : ι → Measure ℝ` (`MemLp id 2 (μ m)` over `Measure.pi μ`).
- **Fairness & Energy Metrics (Section VI)**: Aggregate transmission rate $E = \sum_n \bar{x}_n$ and the Jain Fairness Index $\mathcal{J}$ (Equation 24), including $[0, 1]$ bounds, unit fairness for equal rates, and $1/N$ fairness under cDNS.

Monte Carlo simulation curves and empirical evaluation figures in Section VI are numerical experiments rather than mathematical theorem statements and are outside the formalized theorem inventory; the polynomial-time convergence citation to external work in Section III (`Theorem 1` prose reference to Sun et al.) is formalized via the explicit $O(1/\varepsilon)$ step bound `ibrPath_length_le_explicit` / `exists_epsNashEquilibriumOn_of_maximal_ibrPath` on unilateral $\varepsilon$-IBR paths. Statement discrepancies identified in the source preprint are documented with formal Lean counterexamples in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2508_19141.lean`: Root module importing and exporting all paper modules.
- `Papers/arxiv_2508_19141/Defs.lean`: Pull-based and push-based GoMA definitions, strategy boxes, threshold strategies, cDNS strategies, expected reward decompositions, and the Section II-C binary toy comparison.
- `Papers/arxiv_2508_19141/PotentialAndEquilibria.lean`: Lemma 1.1 (Hessian indefiniteness and non-convexity) and Theorem 1 (identical-interest potential game, pure Nash equilibrium existence, $O(1/\varepsilon)$ iterated best-response / $\varepsilon$-improvement bounds, finite threshold-grid best-response convergence, and $\varepsilon$-NE reward-gap counterexample).
- `Papers/arxiv_2508_19141/BestResponse.lean`: Theorem 2 (closed-form discrete best-response threshold) and Corollary 2.1 (reduction to threshold grids over `V` and `insert θ_bot V`, plus `0 ∉ V` counterexample).
- `Papers/arxiv_2508_19141/ContinuousDomain.lean`: Continuous-VoI quantile formulation, Theorem 3 (quantile-space threshold best-response optimality including $\zeta_n = 0$), and the continuous extension of Corollary 2.1.
- `Papers/arxiv_2508_19141/EqualValueTable.lean`: Discrete and continuous equal-value strategies (Equations 19–20), closed-form Table I conditional expectations and optimal thresholds (Uniform, Exponential, Gaussian, Pareto), and the Pareto Table I counterexample.
- `Papers/arxiv_2508_19141/LibraProtocol.lean`: Section IV cDNS equilibrium analysis, Algorithm 1 (LIBRA) finite convergence from `optimalEqualValueDiscrete` to a constrained pure Nash equilibrium, and the Section VI energy and Jain Fairness Index metrics.
- `Papers/arxiv_2508_19141/BanditLearning.lean`: Section V $\varepsilon$-Hedge dynamics, Algorithm 2 counterfactual semi-bandit estimator, discrete Theorem 4 (unbiasedness and guarded finite-variance bounds), and the Section V prose collision-count bias counterexample.
- `Papers/arxiv_2508_19141/BanditGeneralMeasure.lean`: Measure-theoretic Theorem 4 proving unconditional unbiasedness (`∫ v, ... ∂(Measure.pi μ)`) and finite variance (`MemLp ... 2 (Measure.pi μ)` and `evariance < ⊤`) for arbitrary independent finite-variance VoI distributions.
