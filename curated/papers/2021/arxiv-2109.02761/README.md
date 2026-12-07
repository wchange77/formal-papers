# Analysis of the Feedback Particle Filter with Diffusion Map Based Approximation of the Gain

Lean 4 formalization of Sahani Pathiraja and Wilhelm Stannat, *Analysis of the feedback particle
filter with diffusion map based approximation of the gain* (`arXiv:2109.02761v1`).

## Source & Attribution

- **Title**: *Analysis of the feedback particle filter with diffusion map based approximation of the gain*
- **Author(s)**: Sahani Pathiraja, Wilhelm Stannat
- **Copyright**: Copyright © 2021 Sahani Pathiraja, Wilhelm Stannat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.02761 (`arXiv:2109.02761v1`); DOI: https://doi.org/10.3934/fods.2021023; Foundations of Data Science, 3(3), p. 615 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, analytic estimates, lemmas, and main theorems (Theorem 1.1
and Theorem 1.2) of `Pathiraja_DMFPF_ARXIV_FINAL.tex`
(`arXiv:2109.02761v1`). Every declaration in `Papers/arxiv_2109_02761/` lives strictly inside
`namespace Papers.arxiv_2109_02761` and is proved with zero `sorry`s under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no external axioms or megatheorems are
used.

Six compiled-source discrepancies discovered during formalization (the Gaussian kernel Lipschitz
constant in Eq. (A.1), the strict inequality in Lemma 3.1 when `h` is constant, the unadjusted
stationary distribution formula in Section 1.1, the vanishing of the Section 4 stopping time
`τ_δ^N` for `N > 1 / δ²`, the `ε`-scaling in Lemma 4.1, and the divergent series step in
Appendix D) are each accompanied by a formal counterexample theorem on genuine carriers and a
repaired statement from which all downstream results—including Theorem 1.1 and Theorem 1.2—are proved
in full. See [Formalization Notes](#formalization-notes) for details.

## Module Structure

The formalization is organized into the following modules under `Papers/arxiv_2109_02761/`:

| Module | Contents & Paper Correspondence |
|---|---|
| `Defs.lean` | Gaussian kernels `gaussKernel`, `normGaussKernel`, mean-field diffusion map operator `diffMapOp`, stationary measure `piEps`, fixed point `IsMeanFieldFixedPoint`, `meanFieldGain`, measure-valued variants (`*Meas`), finite-`N` Markov matrix `markovMat`, reversible `statDist`, iterates `phiIter`/`phiInf`, `rIter`/`rInf`, empirical gain `empGainIter`/`empGainInf`, and drift definitions (Section 1.1). |
| `AnalyticEstimates.lean` | Appendix A kernel and moment bounds, sharp Gaussian Lipschitz constant `gaussLipConst ε = (√(2 e ε))⁻¹` (`abs_gaussKernel_sub_le`, `gaussLipConst_sharp`), counterexamples to `K_g = 2 d ε exp(-1)` (Eq. (A.1)), Lemma A.1 (`K_f`), and universal ratio/L² bounds (`MeasureRatioBounds`). |
| `MeanFieldKernel.lean` | Generalized Brascamp–Lieb covariance inequality (`generalized_brascampLieb_covariance`, `uniform_convex_brascampLieb_covariance`, Lemma G.1), strong log-concavity of the transition kernel (`lemma_logconc_hessian`, `lemma_logconc_strongConvexOn`, Lemma 2.1), and invariance of `π_ε` (`piEps_isProbability_and_invariant`). |
| `MeanFieldGain.lean` | Neumann series solution of the mean-field fixed-point equation (`neumannPhi_contDiff_and_fixedPoint`) and uniform bounds on `‖K̄_ε(x, μ)‖` and the Frobenius norm `‖∇_x K̄_ε(x, μ)‖_F` (`lemma_boundKbar_norm`, `lemma_boundKbar_fderiv_frobenius`, Lemma 2.2). |
| `FiniteNWellPosedness.lean` | Linear growth of the `L`-iterate finite-`N` gain (`lemma_K_linear_growth`, `lemma_K_linear_growth_strict`, `counterexample_K_linear_growth_strict_const`, Lemma 3.1), strong existence and pathwise uniqueness for the finite-`N` FPF SDE (`theorem_wellposed_finiteN`, Theorem 1.1), and Wiener-space witness (`exists_finiteNFPF_wiener_witness`). |
| `Section4Errata.lean` | Formal counterexamples on genuine carriers for Section 1.1 (`counterexample_paperStatDist_not_stationary`), Section 4 stopping time (`paperStoppingTime_eq_zero_of_gt_inv_sq`, `twoCluster_rescaled_unbounded_phiInf_and_gain`), Lemma 4.1 (`counterexample_lem_lipT`), and Appendix D (`counterexample_appendixD_markovMat_pow_diff_not_tendsto_zero`). |
| `EmpiricalGainStability.lean` | Repaired Section 4 stability bounds on `closedBall 0 R` under Dobrushin contraction: Lemma 4.1 (`abs_markovMat_sub_le_on_ball`, `sum_abs_markovMat_sub_sq_le_on_ball`, `sum_norm_markovMat_smul_sub_sq_le_on_ball`), Lemma 4.2 (`abs_rInf_sub_le_on_ball`, `abs_rInf_sub_le_lip_on_ball`), Lemma 4.3 (`abs_rInf_double_diff_le_on_ball`, `sum_sq_rInf_double_diff_le_on_ball`), and Lemma 4.4 (`norm_empGainInf_le_on_ball`, `avg_norm_sq_empGainInf_sub_le_on_ball`). |
| `EmpiricalSLLNCore.lean` | Core i.i.d. variance cancellation, second-moment density/degree ratio estimates, and mean-field transition bounds on `closedBall 0 R`. |
| `EmpiricalSLLN.lean` | Repaired Lemma 4.5: `O(N⁻¹)` empirical-to-mean-field gain convergence (`lemma_slln_empGain_on_ball`, `lemma_slln_empGain_on_ball_prod`) and empirical observation-mean convergence (`lemma_slln_empMeanUnif_prod`). |
| `CompactBallStopping.lean` | Compact-ball exit stopping time `ballExitTime` and `compactBallStopTime` (`ζ_R^N`), stopping-time measurability (`isStoppingTime_compactBallStopTime`), pathwise ball control, exact finite-`N` (`SolvesExactFiniteNFPF`) and coupled mean-field (`SolvesCoupledMeanFieldFPF`) SDE predicates, and explicit `N`-independent Grönwall constants (`pocBoundConst`). |
| `PropagationOfChaos.lean` | Trajectorial propagation of chaos at rate `O(N⁻¹)` up to a stopping time (`theorem_propagation_of_chaos_of_stoppingTime`) and up to `ζ_R^N` (`theorem_propagation_of_chaos`, Theorem 1.2). |
| `PropagationOfChaosWitness.lean` | Non-degenerate canonical Wiener-space witness (`exists_propagation_of_chaos_wiener_witness`) verifying all hypotheses of `theorem_propagation_of_chaos` jointly with positive stopping time `ζ_R^N = 1 > 0`. |

## Reusable Library Foundations Added

Two paper-independent foundational modules were added under standard Lean axioms:

- `PaperLib/MeasureTheory/Integral/StrongLogConcave/BrascampLiebExt.lean`: Generalized
  Brascamp–Lieb covariance inequality for strongly log-concave measures on `EuclideanSpace ℝ (Fin d)`
  via Helffer–Sjöstrand / Bakry–Émery–Poincaré estimates.
- `PaperLib/Probability/StochasticDifferentialEquation/GlobalLipschitzPicard.lean`: Vector-valued
  Itô stochastic integrals (`itoIntegralVec`), Doob maximal and stopped-integral inequalities,
  integral Grönwall inequality (`gronwall_integral_le_of_monotoneOn`), and strong existence and
  pathwise uniqueness of globally Lipschitz Itô SDEs via Picard iteration
  (`existsUnique_solvesItoSDE_of_lipschitz_of_ae_continuous`).

## Formalization Notes

This section records verified mathematical discrepancies found in the compiled LaTeX source
`Pathiraja_DMFPF_ARXIV_FINAL.tex` (`arXiv:2109.02761v1`), together
with formal counterexample theorems and repaired statements proved under standard Lean axioms in
`namespace Papers.arxiv_2109_02761`.

---

### 1. Lipschitz constant of the Gaussian kernel `g_ε` (Eq. (A.1))

- **Source location**: `Pathiraja_DMFPF_ARXIV_FINAL.tex:814-817` (Appendix A, Eq. (A.1)).
- **Compiled claim**: For $g_\epsilon(x, y) = \exp(-\frac{1}{4\epsilon}\|x - y\|^2)$,
  $$|g_\epsilon(x_1, y_1) - g_\epsilon(x_2, y_2)| \le K_g \|x_1 - y_1 - x_2 + y_2\| \quad\text{with } K_g := 2 d \epsilon \exp(-1).$$
- **Discrepancy**: The derivative of $t \mapsto \exp(-t^2/(4\epsilon))$ attains its maximum
  magnitude at $t = \sqrt{2\epsilon}$, where $|g'(t)| = (2e\epsilon)^{-1/2}$. Because the true
  Lipschitz constant scales as $\epsilon^{-1/2}$ whereas $K_g = 2 d \epsilon e^{-1}$ scales as
  $\epsilon$, the stated inequality fails for every dimension $d \ge 1$ and all sufficiently small
  $\epsilon > 0$.
- **Formal counterexamples**:
  - `Papers.arxiv_2109_02761.counterexample_eq_lipg_of_paperKg_lt` (`AnalyticEstimates.lean`):
    whenever `paperKg d ε < gaussLipConst ε`, there exist $x_1, y_1, x_2, y_2 \in \mathbb{R}^d$
    violating Eq. (A.1).
  - `Papers.arxiv_2109_02761.counterexample_eq_lipg_of_small_eps` (`AnalyticEstimates.lean`):
    explicit finite-difference witness $(0, 0)$ and $(\sqrt{2\epsilon} e_0, 0)$ whenever
    $\epsilon^{3/2} < (1 - e^{-1/2}) / (2\sqrt{2}\, d\, e^{-1})$.
- **Repair**: The sharp global Lipschitz constant is `gaussLipConst ε = (√(2 e ε))⁻¹`, proved in
  `Papers.arxiv_2109_02761.abs_gaussKernel_sub_le` and shown sharp in
  `Papers.arxiv_2109_02761.gaussLipConst_sharp`.

---

### 2. Strict inequality in linear growth of the `L`-iterate gain (Lemma 3.1)

- **Source location**: `Pathiraja_DMFPF_ARXIV_FINAL.tex:485-495` (Section 3, Lemma 3.1,
  Eq. (3.2)).
- **Compiled claim**: Under the assumptions that $h : \mathbb{R}^d \to \mathbb{R}$ is globally
  Lipschitz and uniformly bounded and the fixed-point equation is solved for $L$ iterates,
  $$\|\mathcal{K}_\epsilon(\mathbf{X})\| < C_k (1 + \|\mathbf{X}\|), \qquad C_k = N^6 d^{3/2} \sqrt{\epsilon}(1 \vee \epsilon)(L_h + L \|h\|_\infty).$$
- **Discrepancy**: When $h$ is constant (so $L_h = 0$) and either $L = 0$ or $h \equiv 0$, both
  sides vanish ($\|\mathcal{K}_\epsilon(\mathbf{X})\| = 0$ and $C_k = 0$), so the strict inequality
  $0 < 0$ fails.
- **Formal counterexample**:
  - `Papers.arxiv_2109_02761.counterexample_K_linear_growth_strict_const`
    (`FiniteNWellPosedness.lean`): for any $N \ge 1$, $d \ge 1$, $L \in \mathbb{N}$, $\epsilon > 0$,
    and $h \equiv 0$, both sides equal $0$ for every $\mathbf{X}$.
- **Repair**: The non-strict bound `≤` holds unconditionally
  (`Papers.arxiv_2109_02761.lemma_K_linear_growth`), and the strict bound `<` holds whenever
  `0 < L_h + L * M_h` (`Papers.arxiv_2109_02761.lemma_K_linear_growth_strict`). Theorem 1.1
  (`theorem_wellposed_finiteN`) holds unconditionally using the non-strict linear growth bound.

---

### 3. Unadjusted stationary distribution formula in Section 1.1

- **Source location**: `Pathiraja_DMFPF_ARXIV_FINAL.tex:213-232` (Section 1.1).
- **Compiled claim**: For the Markov matrix $T_{ij} = \tilde{q}_\epsilon(X^i, X^j) / s_\epsilon^i$
  where $\tilde{q}_\epsilon(X^i, X^j) = g_\epsilon(X^i, X^j) / \sqrt{d_\epsilon(X^j)}$ and
  $d_\epsilon(X^j) = \sum_l g_\epsilon(X^j, X^l)$, line 232 states that
  $\pi_i = s_\epsilon^i / \sum_j s_\epsilon^j$ is the stationary distribution of $T$.
- **Discrepancy**: Because $\tilde{q}_\epsilon(X^i, X^j)$ is not symmetric in $(i, j)$, the
  symmetric kernel underlying $T_{ij} = k_\epsilon^N(X^i, X^j) / \sum_l k_\epsilon^N(X^i, X^l)$ is
  $$k_\epsilon^N(X^i, X^j) = \frac{g_\epsilon(X^i, X^j)}{\sqrt{d_\epsilon(X^i)}\sqrt{d_\epsilon(X^j)}} = \frac{\tilde{q}_\epsilon(X^i, X^j)}{\sqrt{d_\epsilon(X^i)}},$$
  whose $i$-th row sum is $s_\epsilon^i / \sqrt{d_\epsilon(X^i)}$. Consequently, the exact
  reversible stationary distribution of $T$ is
  $$\pi_i = \frac{s_\epsilon^i / \sqrt{d_\epsilon(X^i)}}{\sum_j s_\epsilon^j / \sqrt{d_\epsilon(X^j)}}$$
  (`statDist` in `Defs.lean`). The unadjusted formula `paperStatDist` satisfies detailed balance
  if and only if all particles have the same empirical degree $d_\epsilon(X^i)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2109_02761.paperStatDist_detailed_balance_iff` and
    `Papers.arxiv_2109_02761.paperStatDist_not_detailed_balance_of_empDegree_ne`
    (`Section4Errata.lean`).
  - `Papers.arxiv_2109_02761.counterexample_paperStatDist_not_stationary`
    (`Section4Errata.lean`): explicit 3-particle configuration in $\mathbb{R}^1$ at $\epsilon = 1$
    where $\sum_i \pi_i^{\mathrm{paper}} T_{i,2} \ne \pi_2^{\mathrm{paper}}$.
- **Repair**: All finite-$N$ results use the exact reversible stationary distribution
  `Papers.arxiv_2109_02761.statDist` (`statDist_mul_markovMat_symm`,
  `sum_statDist_mul_markovMat` in `Defs.lean`).

---

### 4. Stopping time `τ_δ^N` vanishes identically for `N > 1 / δ²` (Section 4)

- **Source location**: `Pathiraja_DMFPF_ARXIV_FINAL.tex:564-578, 601-607` (Section 4, stopping
  times $\tau_\delta^N, \bar{\tau}_\delta^N$, Eq. (4.1), and Assumption 4.1).
- **Compiled claim**: Section 4 defines
  $$\tau_\delta^N := \inf\left\{t \ge 0 : \min_{1 \le i \le N} \frac{1}{N} \sum_{k=1}^N \tilde{q}_\epsilon(X_t^i, X_t^k) < \delta\right\}$$
  with $0 < \delta < 1$, and considers $N > \frac{1}{4\delta^3}$ (Assumption 4.1),
  assuming $s_\epsilon^i \ge \delta N$ for all $i$ on $t < \zeta_\delta^N$.
- **Discrepancy**: Because $g_\epsilon(x, y) \le 1$, summing over $i$ gives the exact identity
  $$\sum_{i=1}^N s_\epsilon^i = \sum_{k=1}^N \sqrt{d_\epsilon(X^k)} \le N \sqrt{N}$$
  (`sum_sEps_eq_sum_sqrt_empDegree`, `sum_sEps_le_mul_sqrt`), so for every configuration $X$ there
  exists an index $i$ with $s_\epsilon^i / N \le N^{-1/2}$ (`exists_sEps_div_le_inv_sqrt`). Hence
  whenever $N > \delta^{-2}$ (in particular for all large $N$ under Assumption 4.1), no particle
  configuration satisfies $\forall i,\, s_\epsilon^i \ge \delta N$, and $\tau_\delta^N = 0$
  identically. Furthermore, even rescaling the threshold from $\delta N$ to $\delta\sqrt{N}$ does
  not confine particles or bound $\Phi^\infty$ and $K_\epsilon$ uniformly: a two-cluster
  configuration with $m$ particles at $0$ and $m$ particles at $R e_0$ satisfies
  $s_\epsilon^i \ge \sqrt{m} = \frac{1}{\sqrt{2}}\sqrt{N}$ for every $R \ge 1$, while both
  $|\Phi^\infty_k - \Phi^\infty_i|$ and $\|K_\epsilon(X^i, \rho^N)\|$ diverge as $R \to \infty$.
- **Formal counterexamples**:
  - `Papers.arxiv_2109_02761.not_forall_sEps_ge_delta_mul_N` and
    `Papers.arxiv_2109_02761.paperStoppingTime_eq_zero_of_gt_inv_sq` (`Section4Errata.lean`).
  - `Papers.arxiv_2109_02761.twoCluster_exact_and_rescaled_lower_bound` and
    `Papers.arxiv_2109_02761.twoCluster_rescaled_unbounded_phiInf_and_gain`
    (`Section4Errata.lean`).
- **Repair**: Following the paper's stated intent ("effectively restrict the results to compact
  domains", line 560), Section 4 (Lemmas 4.1–4.5 and Theorem 1.2) is formalized up to the
  compact-ball exit stopping time
  $\zeta_R^N := T \wedge \inf\{t \ge 0 : \exists i,\, \|X_t^i\| \ge R \vee \|\bar{X}_t^i\| \ge R\}$
  (`compactBallStopTime` in `CompactBallStopping.lean`), on which $g_\epsilon(X^i, X^j) \ge \alpha_R = e^{-R^2/\epsilon}$ yields uniform Dobrushin contraction $1 - \alpha_R^{3/2}$ for all
  $N \ge 1$. On the compact ball, a uniform ball-mass lower bound $c_0 \le \mu_s(\overline{B}(0, R))$
  and a bounded measurable fixed point $|\phi_s| \le M_\phi$ replace Assumptions 4.2–4.3, yielding
  genuine $O(N^{-1})$ propagation of chaos (`theorem_propagation_of_chaos`), witnessed with
  positive stopping time $\zeta_R^N = 1 > 0$ on canonical Wiener space in
  `exists_propagation_of_chaos_wiener_witness`.

---

### 5. Scaling of `|T_{ik} - T̄_{ik}|` in Lemma 4.1 (Eq. (4.5))

- **Source location**: `Pathiraja_DMFPF_ARXIV_FINAL.tex:612-619` (Section 4.1, Lemma 4.1,
  Eq. (4.5)).
- **Compiled claim**: For $t < \zeta_\delta^N$ and all $i, k$,
  $$|T_{ik} - \bar{T}_{ik}| \lesssim d\epsilon \left(\frac{1}{\delta^3 N^{3/2}}\|X^i - \bar{X}^i\| + \frac{1}{\delta^2 N^{3/2}}\|X^k - \bar{X}^k\| + \frac{1}{\delta^4 N^2}\sum_l \|X^l - \bar{X}^l\|\right)$$
  with an implied constant independent of $\epsilon, d, N, \delta$.
- **Discrepancy**: Inheriting the erroneous $K_g = 2 d \epsilon e^{-1}$ factor from Eq. (A.1)
  causes the right-hand side to scale as $\epsilon$ rather than $\epsilon^{-1/2}$. At the
  non-vacuous regime $N = 2, \delta = 1/2, d = 1$ (where both $X = (0, 0)$ and
  $\bar{X} = (0, \sqrt{\epsilon})$ satisfy $s_\epsilon^i / N \ge 1/2$), $|T_{00} - \bar{T}_{00}|$
  stays bounded below by a positive constant independent of $\epsilon$ as $\epsilon \to 0^+$,
  whereas the stated RHS shrinks as $O(\epsilon^{3/2}) \to 0$.
- **Formal counterexample**:
  - `Papers.arxiv_2109_02761.counterexample_lem_lipT` (`Section4Errata.lean`): for every constant
    $C \in \mathbb{R}$, there exists $\epsilon > 0$ and configurations $X, \bar{X}$ with $N = 2$,
    $\delta = 1/2$, $s_\epsilon^i \ge \delta N$, $\bar{s}_\epsilon^i \ge \delta N$ violating
    Eq. (4.5).
- **Repair**: Proved with the exact $\epsilon^{-1/2}$ scaling (`gaussLipConst ε`) on
  `closedBall 0 R` in `EmpiricalGainStability.lean` (`abs_markovMat_sub_le_on_ball`,
  `sum_abs_markovMat_sub_sq_le_on_ball`, `sum_norm_markovMat_smul_sub_sq_le_on_ball`).

---

### 6. Series divergence in Appendix D proof of Lemma 4.3

- **Source location**: `Pathiraja_DMFPF_ARXIV_FINAL.tex:1045-1075` (Appendix D, proof of Lemma 4.3).
- **Compiled claim**: Appendix D claims by induction that for all $n \ge 1$,
  $$\sum_{m=1}^N |[T^n]_{km} - [\bar{T}^n]_{km}| \le \left(\frac{1}{\delta^{3/2}\sqrt{N}} - 1\right)^{n-1} \mathcal{T}_k$$
  and sums this geometrically over $n \ge 1$ to bound $\sum_{n=1}^\infty U_k^n$.
- **Discrepancy**: Since $T$ and $\bar{T}$ are ergodic Markov matrices with stationary
  distributions $\pi$ and $\bar{\pi}$, as $n \to \infty$ the $k$-th rows $[T^n]_{k\cdot}$ and
  $[\bar{T}^n]_{k\cdot}$ converge to $\pi$ and $\bar{\pi}$ respectively. Whenever $\pi \ne \bar{\pi}$,
  $\sum_m |[T^n]_{km} - [\bar{T}^n]_{km}| \to \sum_m |\pi_m - \bar{\pi}_m| > 0$, so the terms do
  not tend to $0$ and the infinite series diverges.
- **Formal counterexample**:
  - `Papers.arxiv_2109_02761.counterexample_appendixD_markovMat_pow_diff_not_tendsto_zero`
    (`Section4Errata.lean`): explicit 3-particle configurations $X, \bar{X}$ in $\mathbb{R}^1$ at
    $\epsilon = 1$ with $\pi \ne \bar{\pi}$, proving that
    `n ↦ ∑ m, |(markovMat 1 X ^ n) 0 m - (markovMat 1 Xbar ^ n) 0 m|` does not tend to `0` and is
    not summable.
- **Repair**: In `EmpiricalGainStability.lean`, the double difference
  $r_k - r_i - (\bar{r}_k - \bar{r}_i)$ is analyzed via the exact centered matrix-power telescope
  `matrix_pow_sub_telescope` (`T^n - T̄^n = ∑_{j<n} T^j (T - T̄) T̄^{n-1-j}`), where the stationary
  components cancel between row $k$ and row $i$, yielding a genuinely summable geometric series
  under Dobrushin contraction on `closedBall 0 R` (`abs_rInf_double_diff_le_on_ball`,
  `sum_sq_rInf_double_diff_le_on_ball`).
