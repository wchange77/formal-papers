# Shifted Compression Framework: Generalizations and Improvements (`arXiv:2206.10452v1`)

Lean 4 formalization of *Shifted Compression Framework: Generalizations and Improvements* by Egor Shulgin and Peter Richtárik (`arXiv:2206.10452v1`, 2022), constructed inside `namespace Papers.arxiv_2206_10452` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled preprint *Shifted Compression Framework: Generalizations and Improvements* by Egor Shulgin and Peter Richtárik (`arXiv:2206.10452v1`, `arxiv.tex`), together with formal counterexamples in `Papers/arxiv_2206_10452/Counterexamples.lean` and sound amended statements proved in the main modules.

### 1. Contractive-Class Typographical Slips in Theorems 2 and 3

- **Location**: `arxiv.tex:373` (Theorem 2) and `arxiv.tex:437` (Theorem 3).
- **Issue**: Both theorem statements write $\mathcal{C}_i \in \mathbb{U}(\delta_i)$ whereas the framework definition (`arxiv.tex:165-171`), Table 2 (`arxiv.tex:315`), the proof of Theorem 2 (`arxiv.tex:877`), and Lemma 4 (`arxiv.tex:951`) use contractive compression operators $\mathcal{C}_i \in \mathbb{B}(\delta_i)$ (where $\delta_i \in (0, 1]$, or $\delta_i = 0$ for $\mathcal{C}_i \equiv 0$).
- **Resolution**: Formalized using `Optimization.IsContractiveCompressor (C i) (νC i) (δ i)` in `dcgdStarShift_convergence` (`FixedAndOptimalShift.lean`) and `dianaWeighted_convergence` / `dianaUnweighted_convergence` (`DianaShift.lean`).

### 2. Theorem 3 Weighted Lyapunov Potential vs. Unweighted Step-Size and Rate

- **Location**: `arxiv.tex:443-455` (Theorem 3).
- **Issue**: Theorem 3 combines the weighted Lyapunov function $V^k = \|x^k - x^\star\|^2 + M\gamma^2 \frac{1}{n}\sum_{i=1}^n \omega_i \|h_i^k - \nabla f_i(x^\star)\|^2$ and constraint $M > \frac{2}{n\alpha}$ with the unweighted step-size bound $\gamma \le \big(\frac{2}{n}\max_i(\omega_i L_i) + (1 + \alpha M) L_{\max}\big)^{-1}$ and rate $\max\{1 - \gamma\mu, 1 - \alpha + \frac{2\omega}{nM}\}$. This mixed combination fails in two regimes:
  1. When $\omega_i = \omega > 1$ (e.g., $n = 1$, $\omega = 3$, $\alpha = 1/4$, $M = 40$, $\gamma = 1/17$, $f_1(x) = \frac{1}{2}x^2$, $x^0 = 1$, $h^0 = 0$), $\gamma$ satisfies the printed bound ($1/17 \le 1/17$) and $M > 2/(n\alpha)$, yet $V^0 = 1$ and $\mathbb{E}[V^1] = 1 > \frac{16}{17} V^0$.
  2. When $\omega < 1$ (e.g., $n = 4$, $\omega = 1/10$, $\alpha = 4/5$, $M = 3/4$, $\gamma = 3/5$, $f_i(x) = \frac{1}{2}x^2$, $x^0 = 0$, $h_i^0 = 1$), $\gamma$ satisfies the printed bound, yet $\mathbb{E}[V^1] / V^0 = \frac{164}{375} > \frac{2}{5} = \max\{1 - \gamma\mu, 1 - \alpha + \frac{2\omega}{nM}\}$.
- **Counterexample and formalization**:
  - Disproved in `counterexample_thm3_printed_gamma_fails` and `counterexample_thm3_printed_rate_fails` (`Counterexamples.lean`).
  - Sound weighted form proved in `dianaWeighted_convergence` (`DianaShift.lean`), with $\gamma \le (\frac{2}{n}\max_i(\omega_i L_i) + L_{\max} + \alpha M \max_i(L_i\omega_i))^{-1}$ and rate $\max\{1 - \gamma\mu, 1 - \alpha + \frac{2}{nM}\}$.
  - Sound unweighted form proved in `dianaUnweighted_convergence` and `dianaUnweighted_convergence_homogeneous` (`DianaShift.lean`), using $V_{\mathrm{unw}}^k = \|x^k - x^\star\|^2 + M\gamma^2 \frac{1}{n}\sum_{i=1}^n \|h_i^k - \nabla f_i(x^\star)\|^2$ and $M > \frac{2\max_i\omega_i}{n\alpha}$.
- **Minor cross-reference slip**: `arxiv.tex:849` cites Theorem 3 at the end of the proof of Theorem 1.

### 3. Omitted Constants in `Rand-DIANA` Complexity Calculation

- **Location**: `arxiv.tex:493-497`.
- **Issue**: Under the stated substitutions $p_i \equiv p = (\omega + 1)^{-1}$, $M = \frac{4\omega}{np}$, and $\gamma = ((1 + \frac{2\omega}{n})L_{\max} + M p L_{\max})^{-1}$, the expression $\max\{(\gamma\mu)^{-1}, (p - \frac{2\omega}{nM})^{-1}\}$ equals $\max\{\frac{L_{\max}}{\mu}(1 + \frac{6\omega}{n}), 2(\omega + 1)\}$, rather than $\max\{\frac{L_{\max}}{\mu}(1 + \frac{\omega}{n}), \omega + 1\}$ printed in `arxiv.tex:496`. For instance, when $n = 1$, $\omega = 1$, $L_{\max} = 2$, and $\mu = 1$, the LHS evaluates to $14$ while the printed RHS evaluates to $4$.
- **Counterexample & Exact Identity**: Disproved in `counterexample_randDiana_complexity_printed_neq` (`Counterexamples.lean`) and established with the exact constants `6` and `2` in `randDiana_complexity_eq` (`RandDiana.lean`).

### 4. Missing Step-Size Lower Bound $\mu^{-1} \le \gamma$ in Theorem 5 (`GDCI`)

- **Location**: `arxiv.tex:552-567` (Theorem 5) and `arxiv.tex:1153-1160`.
- **Issue**: In the one-step bound `arxiv.tex:1153`, the coefficient of $\|x^k - x^\star\|^2$ is $1 - \eta\gamma\mu + \frac{2\omega\eta^2}{n}(1 - \gamma\mu) = 1 - \eta + \eta(1 - \gamma\mu)(1 + \frac{2\omega\eta}{n})$. Reducing this coefficient to $1 - \eta$ requires $1 - \gamma\mu \le 0$, i.e., $\mu^{-1} \le \gamma$ (which is non-vacuous alongside the printed upper bound on $\gamma$ whenever $\eta \le [L/\mu + \frac{2\omega}{n}(L_{\max}/\mu - 1)]^{-1}$). Without $\mu^{-1} \le \gamma$, the bound in `arxiv.tex:563-565` fails already for $n = 1$, $f_1(x) = \frac{1}{2}x^2$ ($L = L_{\max} = \mu = 1$), $Q_1 = \mathrm{id}$ ($\omega = 0$), $\eta = 1$, $\gamma = 1/2$, $x^0 = 1$, $k = 1$, where the printed inequality gives $\|x^1 - 0\|^2 \le 0$ whereas $\|x^1 - 0\|^2 = 1/4 > 0$.
- **Counterexample and formalization**:
  - Disproved in `counterexample_thm5_gdci_unamended_fails` (`Counterexamples.lean`).
  - General coefficient recursion proved in `gdci_general_convergence`, amended Theorem 5 with $\mu^{-1} \le \gamma$ proved in `gdci_convergence`, and feasibility of $\gamma = \mu^{-1}$ proved in `gdci_tight_gamma_exists` (`CompressedIterates.lean`).

### 5. Theorem 6 (`VR-GDCI`) Statement Discrepancies

- **Location**: `arxiv.tex:1221-1236` (Theorem 6) and `arxiv.tex:1338`.
- **Issues**:
  1. **Extraneous $\|x^0 - x^\star\|^2$ RHS factor (`arxiv.tex:1234`, `1338`)**: Even at $k = 0$, the printed inequality $\mathbb{E}[\Psi^k] \le (1 - \min\{\alpha/2, \eta\})^k \|x^0 - x^\star\|^2 \Psi^0$ fails whenever $0 < \|x^0 - x^\star\| < 1$ and $\Psi^0 > 0$ (e.g., $x^0 = 1/2$, $h_1^0 = 1$ gives $\Psi^0 > \frac{1}{4}\Psi^0$).
  2. **Omitted local convexity and $L_i$-smoothness of $f_i$ (`arxiv.tex:1226-1231`)**: The proof step `arxiv.tex:1293-1299` applies local $L_i$-smoothness and local convexity ($f_i$ convex rather than merely average $f$ strongly convex, via $\mu_i$-like Bregman terms or nonnegative local Bregman divergences on the average). Without local convexity of each $f_i$, the bound fails even when $f$ is $1$-smooth and $1$-strongly convex and every $f_i$ is $4$-smooth (witness: $n = 2$, $f_0(x) = -x^2$, $f_1(x) = 2x^2$, Rademacher compressors, $\alpha = 1/2$, $\eta = 1/10$, $\gamma = 1$, $x^0 = 1$, $h^0 = 0$, giving $\mathbb{E}[\Psi^1] = \frac{207}{200} > \frac{9}{10}$).
  3. **Omitted lower step-size bound $\mu^{-1} \le \gamma$ (`arxiv.tex:1228-1230`)**: Just as in Theorem 5, replacing $1 - \mu\eta\gamma + \frac{6\omega\eta^2}{n}(1 - \gamma\mu)$ by $1 - \eta$ at `arxiv.tex:1317-1322` requires $\mu^{-1} \le \gamma$. When $\gamma < \mu^{-1}$ (e.g., $n = 1$, $f_1(x) = \frac{1}{2}x^2$, $Q_1 = \mathrm{id}$, $\alpha = 1$, $\eta = 1$, $\gamma = 1/4$, $x^0 = 1$, $h^0 = 0$), $\mathbb{E}[\Psi^1] = 9/16 > 1/2 = (1 - \min\{\alpha/2, \eta\})\Psi^0$.
  4. **Index/notation slips in Algorithm 2 / proof text (`arxiv.tex:1208`, `1215`)**: `arxiv.tex:1208` and `arxiv.tex:1215` write $\delta^k$ for $\delta^{k+1}$; Algorithm 2 (`arxiv.tex:1195-1198`) and `vrGdciStep` use the step-$k$ message $\delta^{k+1}$ consistently.
- **Counterexample and formalization**:
  - Disproved respectively in `counterexample_thm6_vrgdci_rhs_at_zero_fails`, `counterexample_thm6_vrgdci_missing_local_convexity_fails`, and `counterexample_thm6_vrgdci_missing_gamma_lo_fails` (`Counterexamples.lean`).
  - Amended Theorem 6 proved in `vrGdci_convergence` together with $\gamma = \mu^{-1}$ feasibility in `vrGdci_tight_gamma_exists` (`CompressedIterates.lean`).

## Source & Attribution

- **Title**: *Shifted Compression Framework: Generalizations and Improvements*
- **Author(s)**: Egor Shulgin, Peter Richtárik
- **Copyright**: Copyright © 2022 Egor Shulgin, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10452 (`arXiv:2206.10452v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2206_10452` (`Papers/arxiv_2206_10452.lean`) | Umbrella re-export of all paper modules |
| `Papers.arxiv_2206_10452.Defs` | Standard, shifted, scaled, iterate, induced, and Bernoulli compressors; smoothness/convexity assumptions; Bregman and Appendix A basic inequalities |
| `Papers.arxiv_2206_10452.MetaAlgorithm` | Distributed finite-sum differential calculus, `DCGD-SHIFT` meta-algorithm (Algorithm 1), local gradient maps, Gorbunov–Hanzely–Richtárik Theorem 4.1 coupled step, and `iidTraj` trajectory lifting |
| `Papers.arxiv_2206_10452.FixedAndOptimalShift` | `DCGD` with fixed shifts (Theorem 1) and `DCGD-STAR` with optimal shifts (Theorem 2) |
| `Papers.arxiv_2206_10452.DianaShift` | Generalized DIANA shift updates, Lemma 4, and Theorem 3 in both weighted and unweighted forms |
| `Papers.arxiv_2206_10452.RandDiana` | `Rand-DIANA` reference updates, Lemma 5, Theorem 4, and exact iteration complexity identity |
| `Papers.arxiv_2206_10452.CompressedIterates` | `GDCI` (Theorem 5 repaired) and `VR-GDCI` (Algorithm 2 and Theorem 6 repaired) |
| `Papers.arxiv_2206_10452.Counterexamples` | Joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` and compiling counterexamples for `## Formalization Notes` |

## Theorem & Result Mapping

| Compiled Paper Item (`arxiv.tex` in `arXiv:2206.10452v1`) | Lean 4 Declaration (`Papers.arxiv_2206_10452`) | Module |
| --- | --- | --- |
| Definition 1 (General contractive compressor) & `Top-K` | `Optimization.IsContractiveCompressor`, `isDetContractiveCompressor_topK` | `PaperLib`, `Defs` |
| Definition 2 (Unbiased compressor) & `Rand-K` | `Optimization.IsUnbiasedCompressor`, `Optimization.isUnbiasedCompressor_randK` | `PaperLib` |
| Definition 3 (Shifted compressor) | `IsShiftedCompressor`, `isShiftedCompressor_zero_iff` | `Defs` |
| Lemma 1 (Shifting a shifted compressor) | `shiftOperator`, `IsShiftedCompressor.shift`, `exists_unbiased_eq_shiftOperator_iff` | `Defs` |
| Table 2 Bernoulli compressor ($\mathcal{B}_p$) | `Optimization.bernoulliSparsifier`, `isContractiveCompressor_bernoulliCompressor` | `PaperLib`, `Defs` |
| Assumptions 1 & 2 (Strong convexity, $L$-smoothness) | `StrongConvexOn`, `IsLSmooth`, `isStronglyConvex_iff_tangent_le` | `Defs` |
| Appendix A Basic Facts (Eqs. (15)–(19)) | `bregman_strongConvex_ineq`, `bregman_smooth_ineq`, `norm_add_sq_le_two_mul`, `two_mul_inner_eq_norm_sq`, `integral_norm_sub_sq_eq_variance_add` | `Defs` |
| Lemma 2 (Scaled compressor, Eq. (20)) & iterate compressor | `scaledCompressor`, `isUnbiasedCompressor_scaledCompressor`, `iterateShiftedCompressor`, `isShiftedCompressor_iterateShiftedCompressor` | `Defs` |
| Definition 4 (Induced compressor, Eq. (21)) & Lemma 3 (Eq. (22)) | `inducedCompressor`, `isUnbiasedCompressor_inducedCompressor` | `Defs` |
| Algorithm 1 (`DCGD-SHIFT`) & gradient estimator (Eq. (23)) | `dcgdShiftEstimator`, `dcgdShiftStep`, `iidTraj` | `MetaAlgorithm` |
| Theorem 1 (`DCGD` with fixed `SHIFT`, Eqs. (6)–(7)) | `dcgdFixedTraj`, `dcgdFixedShift_convergence`, `dcgdFixedShift_interpolation` | `FixedAndOptimalShift` |
| Theorem 2 (`DCGD-STAR`, Eqs. (8)–(9)) | `dcgdStarShift`, `dcgdStarStep`, `dcgdStarTraj`, `dcgdStarShift_convergence`, `dcgdStarShift_zero_compressor` | `FixedAndOptimalShift` |
| Generalized `DIANA` shift update (Eqs. (10)–(11)) | `dianaTrackObj`, `dianaMasterShiftAvg`, `dianaShiftUpdate`, `dianaMasterShift_eq`, `dianaShiftUpdate_zero_compressor` | `DianaShift` |
| Lemma 4 (`DIANA` $\sigma^k$ recursion) | `lemma_diana_sigma` | `DianaShift` |
| Theorem 3 (Generalized `DIANA`) | `dianaWeighted_convergence`, `dianaUnweighted_convergence`, `dianaUnweighted_convergence_homogeneous` | `DianaShift` |
| `Rand-DIANA` shift update (Eq. (12)) | `randDianaRefUpdate`, `randDianaStep`, `randDianaTraj` | `RandDiana` |
| Lemma 5 (`Rand-DIANA` $\sigma^k$ recursion) | `lemma_randDiana_sigma` | `RandDiana` |
| Theorem 4 (`Rand-DIANA`) & iteration complexity | `randDiana_convergence`, `randDiana_complexity_eq` | `RandDiana` |
| Distributed `GDCI` update (Eq. (13)) | `gdciStep`, `gdciTraj` | `CompressedIterates` |
| Theorem 5 (`GDCI`, Eq. (14)) | `gdci_general_convergence`, `gdci_convergence`, `gdci_tight_gamma_exists` | `CompressedIterates` |
| Algorithm 2 (`VR-GDCI`) | `vrGdciStep`, `vrGdciTraj` | `CompressedIterates` |
| Theorem 6 (`VR-GDCI`) | `vrGdci_convergence`, `vrGdci_tight_gamma_exists` | `CompressedIterates` |

## Scope & Verification Notes

- All mathematical definitions, lemmas, propositions, algorithms, and theorems from the compiled text (`arxiv.tex` + `commands.tex` in `arXiv:2206.10452v1`, including Appendix A and Appendix B through Theorem 6) are formalized and proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The external coupled-Lyapunov lemma cited from Gorbunov, Hanzely & Richtárik (AISTATS 2020, Theorem 4.1) is also directly proved (`gorbunov_unified_sgd_one_step`).
- Several printed inequalities and statements in `arXiv:2206.10452v1` require mathematical repairs to hold as stated (notably the weighted vs. unweighted Theorem 3 parameter/rate pairing, numerical factors `6` and `2` in the `Rand-DIANA` iteration complexity, the missing lower step-size bound $\mu^{-1} \le \gamma$ in Theorem 5 and Theorem 6, and the missing local convexity/smoothness assumptions and extraneous $\|x^0 - x^\star\|^2$ RHS factor in Theorem 6). See `## Formalization Notes` for details, exact `arXiv:2206.10452v1` references, and links to compiling counterexamples and amended theorems in `Counterexamples.lean`, `DianaShift.lean`, `RandDiana.lean`, and `CompressedIterates.lean`.
- Empirical numerical simulation plots in Section 4 (Figures 1–2) and Appendix C report benchmark figures rather than mathematical theorems and are outside the formalization scope.
