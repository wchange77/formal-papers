# Formalization of *A Control-Theoretic Approach for Resource-Aware Consensus in Multi-Agent AI* (`arXiv:2608.25099v1`)

## Formalization Notes

The notes below record statement discrepancies identified while formalizing the compiled LaTeX
source of James Flagg and Esteban A. Hernandez-Vargas, *A Control-Theoretic Approach for
Resource-Aware Consensus in Multi-Agent AI* (`arXiv:2608.25099v1`,
`main.tex`). Each item below arises on genuine symmetric
row-circulant doubly stochastic communication matrices satisfying all standing assumptions of the
paper, and is accompanied by a compiling Lean 4 counterexample together with the corresponding
amended theorem in `Papers.arxiv_2608_25099.Certificates`.

---

### 1. Cost Upper Bound, Mode-Cost Ordering, and Threshold Regime in Theorem 1(4) and Theorem 2

* **Compiled source location (`arXiv:2608.25099v1`)**:
  * Section IV, Theorem 1 (item 4) and its proof.
  * Section IV, Definition 11 and Theorem 2.
* **Mathematical note**:
  1. *Early switching before round $K_1$*: Theorem 1(4) writes the $K^*$-round communication cost as
     $B^* = K_1 c_1 + K_2 c_2$, and the proof of Theorem 2 writes $b_{K^*} = b_0 - B^*(D(\mathbf{X}_0))$.
     Because the contraction inequality $D(k+1) \le \lambda_{\sigma_k} D(k)$ is an inequality when
     $W_1$ has multiple singular values on $\mathbf{1}^\perp$, an initial belief state $\mathbf{X}_0$
     aligned with a faster eigenspace of $W_1$ can reach $D(m_1) \le \eta$ at some round
     $m_1 < K_1$. Norm-threshold switching (Definition 8) then activates Mode 2 for the
     remaining $(K_1 - m_1) + K_2$ rounds, so the $K^*$-round expenditure is
     $m_1 c_1 + (K^* - m_1) c_2 = B^* - (K_1 - m_1)(c_1 - c_2)$. Under the paper's intended cost
     ordering $c_2 \le c_1$ (where dense Mode 1 is costlier than sparse Mode 2), $B^*$ is a valid
     **upper bound** on the $K^*$-round token expenditure ($b_0 - b_{K^*} \le B^*$, hence
     $b_0 - B^* \le b_{K^*}$), rather than an exact equality unless $D(k) > \eta$ for all
     $0 \le k < K_1$.
  2. *Implicit cost ordering $c_2 \le c_1$*: While Section II.A and Algorithm 1
     take Mode 1 to be costlier than Mode 2, Definition 7
     requires only $c_\sigma > 0$, and $c_2 \le c_1$ is not repeated as an explicit
     hypothesis in Theorem 1 or Theorem 2 (unlike Corollary 1). Making $c_2 \le c_1$
     explicit is mathematically necessary: if $0 < c_1 < c_2$ and early switching occurs ($m_1 < K_1$),
     then $m_1 c_1 + (K^* - m_1) c_2 > B^*$, so an initial state $(\mathbf{X}_0, b_0) \in \Omega_{\mathrm{cert}}$
     with $b_0 = B^*(D(\mathbf{X}_0)) > 0$ finishes round $K^*$ with $b_{K^*} < 0$, exiting $\Omega_\varepsilon$.
  3. *Implicit high-disagreement regime $D(\mathbf{X}_0) > \eta > \varepsilon > 0$ in Theorem 2*:
     Theorem 2 states that $(\mathbf{X}_0, b_0) \in \Omega_{\mathrm{cert}}$ implies reachability of
     $\Omega_\varepsilon$ without restating Theorem 1's regime assumption
     $D(\mathbf{X}_0) > \eta > \varepsilon > 0$. When $0 < \varepsilon < D(\mathbf{X}_0) < \eta$,
     $\log(\eta / D(\mathbf{X}_0)) > 0$ while $\log \lambda_1 < 0$, so the unclamped integer ceiling
     $\lceil \log(\eta / D(\mathbf{X}_0)) / \log \lambda_1 \rceil$ in Definition 11 can be negative
     enough to make $B^*(D(\mathbf{X}_0)) < 0 < b_0$. Then $(\mathbf{X}_0, b_0) \in \Omega_{\mathrm{cert}}$
     can hold for a positive budget $0 < b_0 < c_2$ even though $D(\mathbf{X}_0) > \varepsilon$ at
     $k = 0$ and $b_k < 0$ for every $k \ge 1$.
* **Lean counterexamples** (`namespace Papers.arxiv_2608_25099`):
  * `errata_early_switch_cost_strict_lt` (`Papers/arxiv_2608_25099/Certificates.lean`): on
    `Fin 4 × Fin 1` with symmetric row-circulant doubly stochastic matrices
    $W_1 = \mathrm{rowCirculant}\,[11/20, 1/20, 7/20, 1/20]$ ($\lambda_1 = 4/5$, fast eigenvalue
    $1/5$ on $[1, 1, -1, -1]^\top$) and $W_2 = \mathrm{rowCirculant}\,[37/40, 1/40, 1/40, 1/40]$
    ($\lambda_2 = 9/10$), $c_1 = 600 > c_2 = 100 > 0$, $D(\mathbf{X}_0) = 1 > \eta = 1/4 > \varepsilon = 1/10 > 0$,
    proves $b_0 - b_{K^*} < B^*$ ($b_{K^*} \ne b_0 - B^*$).
  * `errata_inverted_cost_budget_fail` (`Papers/arxiv_2608_25099/Certificates.lean`): on the
    same symmetric row-circulant doubly stochastic system with $c_1 = 100$, $c_2 = 600$, and
    $b_0 = B^*(D(\mathbf{X}_0)) > 0$, proves $(\mathbf{X}_0, b_0) \in \Omega_{\mathrm{cert}}$ and
    $b_{K^*} < 0$ ($(\mathbf{X}_{K^*}, b_{K^*}) \notin \Omega_\varepsilon$).
  * `errata_subthreshold_cert_vacuous` (`Papers/arxiv_2608_25099/Certificates.lean`): on
    `Fin 5 × Fin 6` with symmetric row-circulant doubly stochastic matrices ($\lambda_1 = 1/4$,
    $\lambda_2 = 1/2$), $c_1 = 600 > c_2 = 100 > 0$, $b_0 = 50 > 0$, $\eta = 1/2$, $\varepsilon = 1/10$,
    and $D(\mathbf{X}_0) = 1/9 \in (\varepsilon, \eta)$, proves $(\mathbf{X}_0, 50) \in \Omega_{\mathrm{cert}}$
    while $(\mathbf{X}_k, b_k) \notin \Omega_\varepsilon$ for all $k \in \mathbb{N}$.
* **Amended statements** (`namespace Papers.arxiv_2608_25099`):
  * `normThresholdBudget_totalConsensusSteps`,
    `normThresholdBudget_sub_le_adaptiveCostBound`,
    `normThresholdBudget_sub_eq_adaptiveCostBound_of_forall_gt`, and
    `resource_aware_consensus` prove the unconditional bound
    $b_0 - b_{K^*} \le K_1 \max(c_1, c_2) + K_2 c_2$, the upper bound $b_0 - b_{K^*} \le B^*$ under
    $c_2 \le c_1$, and exact equality $b_0 - b_{K^*} = B^*$ whenever $D(k) > \eta$ for all
    $0 \le k < K_1$.
  * `consensus_budget_certificate` proves $(\mathbf{X}_{K^*}, b_{K^*}) \in \Omega_\varepsilon$
    (and $b_k \ge 0$ for all $0 \le k \le K^*$) under $0 < \varepsilon < \eta < D(\mathbf{X}_0)$ and
    $0 < c_2 \le c_1$; `exists_mem_epsConsensusSafeSet_of_mem_clampedCertRegion` extends
    finite-time safety certification to arbitrary initial states $\mathbf{X}_0$ via the clamped
    region `clampedCertRegion`.

---

### 2. Ceiling Rounding in Corollary 1 (Topology Trade-Off)

* **Compiled source location (`arXiv:2608.25099v1`)**:
  * Section IV, Corollary 1.
* **Mathematical note**:
  Under $D(0) > \eta > \varepsilon > 0$ and $0 < \lambda_1 < \lambda_2 < 1$, the unrounded
  logarithmic quantities $\kappa_1 = \log(\eta / D(0)) / \log \lambda_1$,
  $\kappa_2 = \log(\varepsilon / \eta) / \log \lambda_2$, $\kappa^* = \kappa_1 + \kappa_2$,
  $\kappa_{\mathrm{cmpl}} = \log(\varepsilon / D(0)) / \log \lambda_1$,
  $\kappa_{\mathrm{ring}} = \log(\varepsilon / D(0)) / \log \lambda_2$, and
  $\beta^* = \kappa_1 c_1 + \kappa_2 c_2$ satisfy $\kappa_{\mathrm{cmpl}} < \kappa^* < \kappa_{\mathrm{ring}}$
  and (when $c_1 / c_2 \ge \log \lambda_1 / \log \lambda_2$, $c_1, c_2 > 0$)
  $\kappa_{\mathrm{ring}} c_2 \le \beta^* \le \kappa_{\mathrm{cmpl}} c_1$.
  When discrete ceilings are applied separately to $K_1 = \lceil \kappa_1 \rceil$ and
  $K_2 = \lceil \kappa_2 \rceil$ in $K^* = K_1 + K_2$ and $B^* = K_1 c_1 + K_2 c_2$, the lower round
  bound $K_{\mathrm{cmpl}} \le K^*$ still holds unconditionally by subadditivity and monotonicity of
  $\lceil \cdot \rceil$, whereas $K^* \le K_{\mathrm{ring}}$, $B^* \le K_{\mathrm{cmpl}} c_1$, and
  $K_{\mathrm{ring}} c_2 \le B^*$ can each be exceeded by rounding slack of at most one round.
* **Lean counterexamples** (`namespace Papers.arxiv_2608_25099`):
  * `errata_tradeoff_ring_and_cmpl_ceiling` (`Papers/arxiv_2608_25099/Certificates.lean`): on
    `Fin 5 × Fin 6` with symmetric row-circulant doubly stochastic matrices ($\lambda_1 = 1/4$,
    $\lambda_2 = 1/2$), $c_1 = 600$, $c_2 = 100$ ($c_1 / c_2 = 6 > 2 = \log \lambda_1 / \log \lambda_2$),
    $D(\mathbf{X}_0) = 1$, $\eta = 9/10$, and $\varepsilon = 3/5$, proves $K_1 = K_2 = K_{\mathrm{cmpl}} = K_{\mathrm{ring}} = 1$,
    so $K^* = 2 > 1 = K_{\mathrm{ring}}$ and $B^* = 700 > 600 = K_{\mathrm{cmpl}} c_1$.
  * `errata_tradeoff_ring_cost_ceiling` (`Papers/arxiv_2608_25099/Certificates.lean`): on
    `Fin 5 × Fin 6` with symmetric row-circulant doubly stochastic matrices ($\lambda_1 = 1/8$,
    $\lambda_2 = 1/4$), $c_1 = 160$, $c_2 = 100$ ($c_1 / c_2 = 8/5 > 3/2 = \log \lambda_1 / \log \lambda_2$),
    $D(\mathbf{X}_0) = 1$, $\eta = 1/8$, and $\varepsilon = 1/24$, proves $K_1 = K_2 = 1$ ($B^* = 260$)
    while $K_{\mathrm{ring}} = 3$ ($K_{\mathrm{ring}} c_2 = 300 > 260 = B^*$).
* **Amended statements** (`namespace Papers.arxiv_2608_25099`):
  * *Unconditional discrete bounds*: `completeRounds_le_totalConsensusSteps` ($K_{\mathrm{cmpl}} \le K^*$),
    `totalConsensusSteps_le_ringRounds_succ` ($K^* \le K_{\mathrm{ring}} + 1$),
    `ringRounds_mul_lt_adaptiveCostBound_add` ($K_{\mathrm{ring}} c_2 < B^* + c_2$), and
    `adaptiveCostBound_lt_completeRounds_mul_add` ($B^* < K_{\mathrm{cmpl}} c_1 + c_1 + c_2$).
  * *Exact continuous trade-off*: `unroundedCompleteRounds_lt_unroundedTotalSteps`,
    `unroundedTotalSteps_lt_unroundedRingRounds`,
    `unroundedRingRounds_mul_le_unroundedAdaptiveCost`, and
    `unroundedAdaptiveCost_le_unroundedCompleteRounds_mul`.
  * *Sufficient slack conditions & Section V benchmark*: `totalConsensusSteps_le_ringRounds_of_slack`,
    `ringRounds_mul_le_adaptiveCostBound_of_slack`, and
    `adaptiveCostBound_le_completeRounds_mul_of_slack` establish explicit slack conditions for
    the exact discrete inequalities, and `benchmark5_topology_tradeoff`
    (`Papers/arxiv_2608_25099/BenchmarkVerification.lean`) verifies all four literal inequalities
    ($2 \le 5 \le 8$ and $800 \le 1000 \le 1200$) on the paper's five-agent `K₅`/`C₅` benchmark.

---

### 3. Section V Benchmark Numerical Rounding and Mode-Index Labeling (Tables III–VI)

* **Compiled source location (`arXiv:2608.25099v1`)**:
  * Section V.A–V.B, Tables III, IV, V, and VI.
* **Notes**:
  1. *Table IV vs. Table V initial disagreement*: For the two-decimal rounded $5 \times 6$ initial
     belief matrix printed in Table IV (formalized verbatim as `table3InitialBelief` in
     `Papers/arxiv_2608_25099/BenchmarkTopologies.lean`), the exact squared aggregate disagreement is
     $D(\mathbf{X}_0)^2 = 26938 / 250000 = 0.107752$ (`0.328 < D(X₀) < 0.329`, proved in
     `disagreementLevel_sq_table3InitialBelief` and `disagreementLevel_table3InitialBelief_bounds`),
     whereas Section V.A prose reports $D(0) \approx 0.30$ ($0.3009$ in Table V, likely evaluated on
     unrounded floating-point samples prior to two-decimal table display). All certified round and
     cost bounds ($K_1 = 1$, $K_2 = 4$, $K^* = 5$, $B^* = 1000$, $K_{\mathrm{cmpl}} = 2$,
     $K_{\mathrm{ring}} = 8$) and qualitative execution outcomes hold identically for the printed
     Table IV matrix (`Papers/arxiv_2608_25099/BenchmarkVerification.lean`).
  2. *Mode-label swap in Table V and Section V.A–V.B prose*: Table III and Algorithm 1 assign
     Mode $1$ to complete $K_5$ ($\lambda_1 = 0.25$, $c_1 = 600$, active when $D(k) > \eta$) and
     Mode $2$ to ring $C_5$ ($\lambda_2 = (5 + \sqrt{5})/10 \approx 0.7236$, $c_2 = 100$, active
     when $D(k) \le \eta$). In Table V and the surrounding Section V.A–V.B commentary, the printed
     mode index labels $\sigma_k \in \{1, 2\}$ (as well as the printed labels $K_1, K_2$ and $W_1, W_2$)
     are momentarily swapped while the actual graphs, contraction rates, and costs follow Table III.
     The formalization uses the consistent Table III / Algorithm 1 indexing throughout.

## Source & Attribution

- **Title**: *A Control-Theoretic Approach for Resource-Aware Consensus in Multi-Agent AI*
- **Authors**: James Flagg and Esteban A. Hernandez-Vargas
- **Source**: https://arxiv.org/abs/2608.25099 (`arXiv:2608.25099v1`, `math.OC`, 2026)
- **Copyright**: Copyright © 2026 James Flagg and Esteban A. Hernandez-Vargas, retained under the source license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`, the source work is provided as-is and without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2608_25099*` together with `README.md` constitute an AI-generated formalization adapted from `arXiv:2608.25099v1`.
- **Non-Endorsement Notice**: Nothing in this adaptation implies endorsement by the original authors or licensors.

---

## Scope

This directory formalizes the mathematical framework, theorems, corollaries, spectral identities,
and algebraic benchmark simulations of `arXiv:2608.25099v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), using zero custom axioms and zero external
megatheorems:

- **Formalized in full**:
  - Section II (*Preliminaries and Problem Formulation*) and Section III (*Multi-agent Systems
    Consensus Framework*, Definitions 1–10, Equations (1)–(10), and Remarks 1–2 invariance/contraction
    derivations).
  - Section IV (*Consensus and Budget Certificates*, Theorem 1, Corollary 1, Definition 11,
    Theorem 2, and Remark 6 spectral and Discrete Fourier Transform eigenvalue formulas).
  - Sections V.A–V.B (*Numerical Results*: complete-graph $K_5$ and ring $C_5$ weight matrices from
    Table III with exact closed-form contraction rates $\lambda_1 = 1/4$ and
    $\lambda_2 = (5 + \sqrt{5})/10 \approx 0.7236$, executable Algorithm 1, Table IV initial
    $5 \times 6$ belief state, certified well-funded adaptive, complete-only, and ring-only
    convergence, and tight-budget exhaustion).
- **Outside formal mathematical scope**:
  - Section V.C (*AI Platform Implementation*) reports empirical live deployments of commercial LLM
    platforms (`GPT-5.4-Mini`, `Gemini 2.5-Flash`, `Claude Opus-4.8`) orchestrated via LangGraph
    text prompts, where contraction rates and per-round token counts vary empirically rather than
    following a fixed algebraic transition operator.

---

## Mathematical Overview

A team of $N$ agents holds collective belief matrix $\mathbf{X}_k \in \mathbb{R}^{N \times d}$ at
communication round $k \in \mathbb{Z}_{\ge 0}$. Each communication mode $\sigma$ specifies a doubly
stochastic matrix $W_\sigma \in \mathbb{R}^{N \times N}$ with subspace spectral contraction rate
$$\lambda_\sigma := \left\| W_\sigma \big|_{\mathbf{1}^\perp} \right\|_2$$
on the zero-sum disagreement subspace $\mathbf{1}^\perp \subset \mathbb{R}^N$ and per-round token
cost $c_\sigma > 0$. Aggregate disagreement is measured via the centering projection
$P = I - \frac{1}{N}\mathbf{1}\mathbf{1}^\top$ and Frobenius norm as
$$D(\mathbf{X}_k) = \frac{1}{\sqrt{N}} \| P \mathbf{X}_k \|_F.$$

Under norm-threshold switching ($\sigma_k = 1$ when $D(\mathbf{X}_k) > \eta$ and $\sigma_k = 2$ when
$D(\mathbf{X}_k) \le \eta$), Theorem 1 bounds disagreement decay across the high- and
low-disagreement phases and shows that $\varepsilon$-consensus ($D(\mathbf{X}_k) \le \varepsilon$)
is achieved within $K^* = K_1 + K_2$ rounds at token expenditure bounded above by
$B^* = K_1 c_1 + K_2 c_2$ (when $c_2 \le c_1$). Theorem 2 certifies that initial augmented states in
$\Omega_{\mathrm{cert}} = \{(\mathbf{X}, b) : b \ge B^*(D(\mathbf{X}))\}$ reach the safe set
$\Omega_\varepsilon = \{(\mathbf{X}, b) : D(\mathbf{X}) \le \varepsilon,\; b \ge 0\}$ without
budget exhaustion.

---

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2608_25099`:

| Paper Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2608_25099.*`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2608_25099.lean` | Re-exports all four paper modules |
| Sections II–III (Definitions 1–10, Eqs. (1)–(10), Remarks 1–2) | `Papers/arxiv_2608_25099/ConsensusFramework.lean` | `commEdges`, `consensusManifold`, `avgMatrix`, `disagreementSubspace`, `disagreementLevel`, `consensusContractionRate`, `IsConsensusContracting`, `disagreementLevel_mul_le`, `normThresholdBelief`, `normThresholdBudget`, `normThresholdState`, `epsConsensusSafeSet` |
| Section IV, Remark 6 (Symmetric & Circulant DFT Rates) | `Papers/arxiv_2608_25099/ConsensusFramework.lean` | `consensusContractionRate_eq_of_bound_and_eigenvector`, `exists_eigenvector_mem_disagreementSubspace_abs_eq_consensusContractionRate`, `dftRoot`, `dftModeVec`, `rowCirculant_dftModeVec_mulVec`, `isGreatest_norm_dftMatrix_mulVec_consensusContractionRate`, `isGreatest_abs_cos_sum_consensusContractionRate` |
| Section IV (Theorem 1, Corollary 1, Definition 11, Theorem 2) | `Papers/arxiv_2608_25099/Certificates.lean` | `highPhaseSteps`, `lowPhaseSteps`, `totalConsensusSteps`, `adaptiveCostBound`, `resource_aware_consensus`, `completeRounds`, `ringRounds`, `consensusBudgetCertRegion`, `consensus_budget_certificate`, `clampedCertRegion`, `exists_mem_epsConsensusSafeSet_of_mem_clampedCertRegion` |
| Section V (Table III $K_5$/$C_5$, Algorithm 1, Table IV $\mathbf{X}_0$) | `Papers/arxiv_2608_25099/BenchmarkTopologies.lean` | `uniformMixMatrix`, `completeWeightMatrix5`, `consensusContractionRate_completeWeightMatrix5`, `ringWeightMatrix5`, `consensusContractionRate_ringWeightMatrix5`, `AdaptiveConsensusResult`, `runAdaptiveConsensus`, `table3InitialBelief` |
| Sections V.A–V.B (Algorithm Soundness & Tables V–VI Runs) | `Papers/arxiv_2608_25099/BenchmarkVerification.lean` | `runAdaptiveConsensus_sound_of_mem_consensusBudgetCertRegion`, `benchmark5_totalConsensusSteps`, `benchmark5_adaptiveCostBound`, `benchmark5_topology_tradeoff`, `benchmark5_wellFunded_certified_consensus`, `benchmark5_wellFunded_exact_run`, `benchmark5_completeOnly_exact_run`, `benchmark5_ringOnly_exact_run`, `benchmark5_tightBudget_triggers_budgetFail` |

---
