# Lean 4 Formalization of `arXiv:2610.00738` (Q-MINO)

Formalization in Lean 4 of Don Li, *Q-MINO: A Minimal-Norm Method for Quantization-Aware Training* (`arXiv:2610.00738`, source file `ARXIVqmino.tex`).

## Source & Attribution

- **Title**: *Q-MINO: A Minimal-Norm Method for Quantization-Aware Training*
- **Author(s)**: Don Li
- **Copyright**: Copyright © 2026 Don Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.00738 (`arXiv:2610.00738`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

All declarations in `Papers.arxiv_2610_00738` compile with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external megatheorem axioms.

- **Sound & formalized faithfully**:
  - Section 2 / Algorithm 1 (temporal bundle maintenance, EMA gradient filtering, quantized state drift, quadratic subproblem, warm-started Frank–Wolfe with fallback `e_M`, proximal update), Section 3.1 assumptions (both the Appendix A STE reading `HasBoundedSteMismatch` and literal Section 3.1 EMA reading `HasBoundedEmaMismatch`), and Definition 1 (KL property `HasKLPropertyAt`).
  - **Lemma 3 (Inner Loop Feasibility)** (`ARXIVqmino.tex:248-250`), together with convexity and compactness of `alignmentDomain`, LMO existence, Frank–Wolfe feasibility invariance, the exact-minimizer norm bound (`ARXIVqmino.tex:442`), and a non-degenerate 2D Euclidean standing-hypothesis non-vacuity witness (`qMino_standing_hypotheses_inhabited`).
- **Irreparably false key results (refuted under standard Lean axioms)**:
  - **Lemma 2**, **Lemma 4**, and **Theorem 5 (Part 2)** are disproved under all standing, KL, stepsize, and trajectory hypotheses. See `## Refuted Key Results` and `## Formalization Notes` below.

## Refuted Key Results

- **Lemma 2 (Subgradient Tracking & Quantized Drift Bound)** (`ARXIVqmino.tex:240-246`, Appendix A `ARXIVqmino.tex:369-407`, `arXiv:2610.00738`): disproved under the Appendix A STE reading by `Papers.arxiv_2610_00738.lemma2_ste_reading_disproof` (for every $k \ge 3$ and every $C \in \mathbb{R}$) and under the literal Section 3.1 EMA reading by `Papers.arxiv_2610_00738.lemma2_ema_reading_disproof` (for every $k \in \mathbb{N}$ and every $C \in \mathbb{R}$).
- **Lemma 4 (Sufficient Decrease / Descent Lemma)** (`ARXIVqmino.tex:252-257`, Appendix A `ARXIVqmino.tex:427-523`, `arXiv:2610.00738`): disproved at $k = 1$ under the Appendix A STE reading by `Papers.arxiv_2610_00738.lemma4_ste_reading_disproof` and under the literal Section 3.1 EMA reading (both $\mu$-a.e. and in expectation) by `Papers.arxiv_2610_00738.lemma4_ema_reading_disproof`.
- **Theorem 5 (Asymptotic Convergence and Neighborhood Attainment under KL Property)** (`ARXIVqmino.tex:259-271`, Appendix A `ARXIVqmino.tex:526-652`, `arXiv:2610.00738`): Part 2 is disproved by `Papers.arxiv_2610_00738.theorem5_part2_disproof` even when all Section 2, Section 3.1 (both `HasBoundedSteMismatch` and `HasBoundedEmaMismatch` simultaneously), global KL, stepsize ($\eta_k \le \rho/(2L)$, antitone, $\sum \eta_k = \infty$, $\sum \eta_k^2 < \infty$), and Part 1 ($\sum_{k=0}^\infty \mathbb{E}[\|x_{k+1} - x_k\|^2] < \infty$) conditions hold.
  - Downstream dependent omitted (depends on refuted Lemma 2 and Lemma 4): Theorem 5 Part 1 (`ARXIVqmino.tex:259-265`, whose proof at `ARXIVqmino.tex:526-568` relies directly on refuted Lemma 4 and an unproved EMA variance contraction, while Part 2 is disproved by `Papers.arxiv_2610_00738.theorem5_part2_disproof`). Section 4 (`ARXIVqmino.tex:274-335`) and Section 5 (`ARXIVqmino.tex:336-356`) consist of numerical experiments, hyperparameters, and discussion without formal mathematical claims.

## Formalization Notes

All counterexamples and disproofs below compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) while satisfying every standing and local hypothesis.

### 1. Surrogate Gradient Assumption Ambiguity (§3.1 vs. Appendix A)

- **Source location**: `ARXIVqmino.tex:204-211` (§3.1) vs. `ARXIVqmino.tex:371-373` (Appendix A).
- **Description**: Section 3.1 states the bounded quantization mismatch ($\|e_k(x_k)\| \le \delta$) and bounded conditional variance ($\le \sigma^2$, also writing $\mathbb{E}[\bar{g}_k(x_k)]$ in place of $\mathbb{E}[\bar{g}_k(x_k) \mid x_k]$ inside eq. (210)) directly for the EMA-filtered gradient $\bar{g}_k(x_k)$. Appendix A (`ARXIVqmino.tex:371-373`) instead applies the decomposition $\hat{g}_k(x_k) = \nabla f(x_k) + e_k(x_k) + \xi_k$ ($\|e_k(x_k)\| \le \delta$, $\mathbb{E}[\xi_k \mid x_k] = 0$, $\mathbb{E}[\|\xi_k\|^2 \mid x_k] \le \sigma^2$) to the raw STE gradient $\hat{g}_k$.
- **Formalization**: Both readings are formalized explicitly (`Papers.arxiv_2610_00738.HasBoundedSteMismatch` and `Papers.arxiv_2610_00738.HasBoundedEmaMismatch` in `Papers/arxiv_2610_00738/Defs.lean`), and Lemma 2, Lemma 4, and Theorem 5 Part 2 are refuted under both.

### 2. Lemma 2 (Subgradient Tracking & Quantized Drift Bound) — Refuted

- **Source location**: `ARXIVqmino.tex:240-246` (Lemma 2) and `ARXIVqmino.tex:369-407` (Appendix A proof).
- **Description**: Lemma 2 claims that for $\beta \in (0, 1)$,
  $$\mathbb{E}\left[\|\bar{g}_k - \nabla f(x_k)\|^2\right] \le (1-\beta)\sigma^2 + 2\delta^2 + \mathcal{O}\left(L^2 \sum_{j \in \mathcal{B}_k} \|x_k - x_j\|^2\right),$$
  and the Appendix A proof asserts the same bound conditionally on $x_k$. Several steps in Appendix A do not hold in general:
  1. Line `383-385` claims that cross-terms $\mathbb{E}[\langle A_k, C_k\rangle]$ and $\mathbb{E}[\langle B_k, C_k\rangle]$ vanish because $\mathbb{E}[\xi_i \mid x_i] = 0$; however, $A_k$ depends on past iterates $x_i$ ($i < k$) and $x_k$, which depend on past noises $\xi_j$ ($j < i$), inducing nonzero feedback correlation between $A_k$ and $C_k$.
  2. Line `379` sets $(1-\beta)\sum_{i=0}^k \beta^{k-i} = 1$ via a heuristic $k \to \infty$ steady-state approximation, dropping the initial transient term $\beta^{k+1}\nabla f(x_k)$.
  3. Line `401` bounds the tail $i < k - m$ by $4D^2 \beta^{m+1} = \mathcal{O}(\beta^m)$, which is not absorbed into $\mathcal{O}(L^2 \sum_{j \in \mathcal{B}_k} \|x_k - x_j\|^2)$ when $m = 1$ (where $\mathcal{B}_k = \{k\}$ so the bundle sum is identically $0$) or at stationary trajectories.
  4. Under the literal Section 3.1 reading (`HasBoundedEmaMismatch`), the bound on $\bar{g}_k$ shrinks the variance budget to $(1-\beta)\sigma^2$ even when $\bar{g}_k$ has variance $\sigma^2 > (1-\beta)\sigma^2$.
- **Lean disproofs**:
  - `Papers.arxiv_2610_00738.lemma2_ste_reading_disproof` (`Papers/arxiv_2610_00738/Lemma2Disproofs.lean`): under `HasBoundedSteMismatch` ($H = \mathbb{R}$, $f(x) = \|x\|^2/2$, $r = 0$, $m = 1$, $T_{\mathrm{FW}} = 1$, $\rho = 1$, $\beta = 4/5$, $\eta_k = 1/2$, $\delta = 0$, $\sigma = 1$, uniform bound $\|x_k(\omega)\| \le 22$), both the unconditional expectation and the conditional expectation given $x_k$ strictly exceed $(1-\beta)\sigma^2 + 2\delta^2 + C L^2 \sum_{j \in \mathcal{B}_k} \|x_k - x_j\|^2$ for every $k \ge 3$ and every $C \in \mathbb{R}$.
  - `Papers.arxiv_2610_00738.lemma2_ema_reading_disproof` (`Papers/arxiv_2610_00738/Lemma2Disproofs.lean`): under `HasBoundedEmaMismatch` ($H = \mathbb{R}$, $r = \iota_{\{0\}}$, $x_k = 0$, $m = 1$, $\beta = 1/2$, $\delta = 0$, $\sigma = 1$), both conditional and unconditional tracking errors equal $1 > 1/2$ for every $k \ge 0$ and every $C \in \mathbb{R}$.

### 3. Lemma 3 Proof Formula Typography (`ARXIVqmino.tex:413`)

- **Source location**: `ARXIVqmino.tex:127, 170, 249` vs. `ARXIVqmino.tex:413`.
- **Description**: In §2.2 (`:127`), Algorithm 1 (`:170`), and the statement of Lemma 3 (`:249`), the alignment domain $\mathcal{D}_k$ is defined by the linear inequality $\alpha^\top G_k^\top \bar{g}_k \ge \rho \|\bar{g}_k\|^2$ (equivalently $\alpha^\top H_k e_M \ge \rho \|\bar{g}_k\|^2$). Line `413` in the Appendix A proof writes $\alpha^\top H_k \alpha \ge \rho \|\bar{g}_k\|^2$ by typo, while lines `417-423` immediately evaluate $e_M^\top H_k e_M = (H_k)_{MM} = \|\bar{g}_k\|^2 \ge \rho \|\bar{g}_k\|^2$.
- **Formalization**: `Papers.arxiv_2610_00738.alignmentDomain` uses the convex linear constraint of `:127, :170, :249`, and `Papers.arxiv_2610_00738.nonempty_alignmentDomain` proves Lemma 3 cleanly (with `gram_fallbackWeight_eq` also verifying $e_M^\top H_k e_M = \|\bar{g}_k\|^2$).

### 4. Lemma 4 (Sufficient Decrease / Descent Lemma) — Refuted

- **Source location**: `ARXIVqmino.tex:252-257` (Lemma 4) and `ARXIVqmino.tex:427-523` (Appendix A proof).
- **Description**: Lemma 4 claims that for $\eta_k \le \rho/(2L)$,
  $$\mathbb{E}[\Phi(x_{k+1}) \mid x_k] \le \Phi(x_k) - \frac{\eta_k}{4}\mathbb{E}[\|\Delta_k\|^2 \mid x_k] + \eta_k \|\bar{g}_k - d_k\|^2 + \eta_k(1-\beta)\sigma^2 + 2\eta_k\delta^2 + \mathcal{O}\left(\eta_k L^2 \sum_{i \in \mathcal{B}_k} \|x_k - x_i\|^2\right).$$
  Lines `474` and `519` invoke Lemma 2 conditionally on $x_k$, assuming that conditioning on $x_k$ averages out past noise in $\bar{g}_k$ and forces its conditional mean squared error below $(1-\beta)\sigma^2 + 2\delta^2 + \mathcal{O}(\dots)$. (In addition, line `517` writes $-\frac{\eta_k \rho}{4}$ for $-\eta_k(1 - \frac{L\eta_k}{2} - \frac{1}{2})$ before reverting to $-\frac{\eta_k}{4}$ at `:255, :521`.)
- **Lean disproofs**:
  - `Papers.arxiv_2610_00738.lemma4_ste_reading_disproof` (`Papers/arxiv_2610_00738/Lemma4Disproofs.lean`): under `HasBoundedSteMismatch` ($H = \mathbb{R}$, $f(x) = \|x\|^2/2$, $r = 0$, $m = 1$, $\beta = 9/10$, $\eta_k = 1/(2(k+1))$, $\delta = 0$, $\sigma = 1$, skewed Bernoulli coin at $k = 0$ with $p = 1/362$, uniformly bounded iterates), at $k = 1$ on the positive-probability event $\{\text{true}\}$ (where $x_1$ distinguishes the two outcomes), $\Phi(x_2(\text{true})) = 81/800 > -71/400$ for every $C \in \mathbb{R}$.
  - `Papers.arxiv_2610_00738.lemma4_ema_reading_disproof` (`Papers/arxiv_2610_00738/Lemma4Disproofs.lean`): under `HasBoundedEmaMismatch` (fair Bernoulli coin, $\beta = 9/10$, $\delta = 0$, $\sigma = 1$, $\|x_k\| \le 1$), the $k = 1$ descent inequality fails both $\mu$-almost surely and in unconditional expectation ($1/32 > -3/80$) for every $C \in \mathbb{R}$.

### 5. Theorem 5 (Asymptotic Convergence and Neighborhood Attainment under KL Property) — Part 2 Refuted

- **Source location**: `ARXIVqmino.tex:259-271` (Theorem 5) and `ARXIVqmino.tex:526-652` (Appendix A proof).
- **Description**: Theorem 5 Part 2 claims that under $\sum \eta_k = \infty$, $\sum \eta_k^2 < \infty$, the Section 3.1 assumptions, and the KL property, Q-MINO iterates converge in expectation to a compact neighborhood $\mathcal{U}_\delta$ of stationary points ($\lim_{k \to \infty} \mathbb{E}[\operatorname{dist}(x_k, \mathcal{U}_\delta)] = 0$). Several claims in Appendix A are false in general:
  1. Line `636` asserts that properness, lower semicontinuity, and lower boundedness of $\Phi$ ensure that sub-level sets and the neighborhood $\mathcal{U}_\delta = \{x \in \operatorname{dom}\Phi \mid \operatorname{dist}(0, \partial\Phi(x)) \le C_\delta \delta\}$ are compact; this fails for smooth lower-bounded KL functions such as $f(x) = 1/(4(1 + \|x\|^2))$.
  2. Line `530` sets $\mu_k = 2\eta_k/\beta$ (undefined at $\beta = 0$ despite allowing $\beta \in [0, 1)$ at `:534`), invokes refuted Lemma 4 (`:530`), asserts $\mathbb{E}[\mathcal{V}_{k+1} \mid \mathcal{F}_k] \le (1-\beta)\mathcal{V}_k + C_1 \eta_k^2$ without proof (`:534`), and invokes Robbins–Siegmund (`:644`) claiming the error term in `:540` is summable ($\eta_k^2 \delta^2 + C_2 \eta_k^3$) whereas `:540` actually has $+\eta_k \delta^2$ with $\sum \eta_k = \infty$.
  3. Line `648-650` infers $\lim_{k \to \infty} \mathbb{E}[\operatorname{dist}(x_k, \mathcal{U}_\delta)] = 0$ from $\sum \mathbb{E}[\|x_{k+1} - x_k\|^2] < \infty$ and $\liminf_{k \to \infty} \mathbb{E}[\operatorname{dist}(0, \partial\Phi(x_k))^2] \le C_\delta^2 \delta^2$; when $x_k$ diverges slowly along a flat tail where $\|\nabla f(x_k)\| \to 0$, both properties hold while $x_k$ moves arbitrarily far from any compact set.
  4. The proof of Part 1 (`:526-568`) is downstream of refuted Lemma 4 (`:530`) and the unproved variance bound (`:534`), and also uses $\eta_{k+1} \le \eta_k$, $\eta_k \le \eta_0$, and $\eta_k \le \rho/(2L)$ without assuming them in Theorem 5 (`:260`), so no positive Lean proof of Theorem 5 Part 1 is asserted.
- **Lean disproof**: `Papers.arxiv_2610_00738.theorem5_part2_disproof` (`Papers/arxiv_2610_00738/Theorem5Disproof.lean`) instantiates $H = \mathbb{R}$, $f(x) = 1/(4(1+\|x\|^2))$ ($L = 1$, $r = 0$, $\Phi^* = 0$, satisfying `IsSubdiffKLFun` globally and `HasKLPropertyAt` at $0$), $\Omega = \mathrm{PUnit}$, $\mu = \delta_{()}$, $m = 1$, $T_{\mathrm{FW}} = 1$, $\rho = 1$, $\beta = 1/2$, $\delta = 1$, $\sigma = 1$, and $\eta_k = 1/(2(k+1))$, satisfying **both** `HasBoundedSteMismatch` and `HasBoundedEmaMismatch` simultaneously as well as Part 1 ($\sum_{k=0}^\infty \mathbb{E}[\|x_{k+1} - x_k\|^2] < \infty$), while:
  - for every nonempty compact set $K$, $\mathbb{E}[\operatorname{dist}(x_k, K)] \to +\infty$;
  - for every $C_\delta > 0$, $\mathcal{U}_\delta$ is non-compact, and for $C_\delta = 0$, $\mathcal{U}_0 = \{0\}$ has $\mathbb{E}[\operatorname{dist}(x_k, \mathcal{U}_0)] \to +\infty$.

### 6. Joint Non-Vacuity Witness

- `Papers.arxiv_2610_00738.qMino_standing_hypotheses_inhabited` (`Papers/arxiv_2610_00738/Feasibility.lean`) constructs a non-degenerate 2D Euclidean witness (`EuclideanSpace ℝ (Fin 2)` with `f(v) = r(v) = ‖v‖²/2`, floor quantizer `Q`, bundle capacity `m = 2`, `T_FW = 2`, and `x 0 ≠ x 1`) satisfying `IsQMinoTrajectory`, `IsCompositeModel`, `IsSubdiffKLFun`, `HasKLPropertyAt`, `HasBoundedSteMismatch`, and `HasBoundedEmaMismatch` simultaneously.

## Module Map

| File | Contents | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2610_00738.lean` | Root barrel re-exporting all modules | — |
| `Papers/arxiv_2610_00738/Defs.lean` | Q-MINO algorithm, §3.1 models, Def. 1 KL | `bundleLen`, `bundleIdx`, `bundleSet`, `emaGrad`, `bundleDirection`, `bundleGramMatrix`, `quantizedDrift`, `driftVec`, `innerObjective`, `alignmentDomain`, `fallbackWeight`, `warmStartWeight`, `IsInnerLMO`, `IsInnerFrankWolfeSeq`, `IsQMinoTrajectory`, `IsCompositeModel`, `HasBoundedSteMismatch`, `HasBoundedEmaMismatch`, `HasKLPropertyAt` |
| `Papers/arxiv_2610_00738/Feasibility.lean` | Lemma 3, FW well-posedness, 2D witness | `fallbackWeight_mem_alignmentDomain`, `nonempty_alignmentDomain`, `convex_alignmentDomain`, `isCompact_alignmentDomain`, `exists_innerLMO`, `innerFrankWolfeSeq_mem_alignmentDomain`, `qMinoTrajectory_alignment`, `norm_bundleDirection_le_of_innerObjective_le`, `qMino_standing_hypotheses_inhabited` |
| `Papers/arxiv_2610_00738/Lemma2Disproofs.lean` | Lemma 2 refutations (STE & EMA readings) | `lemma2_ste_reading_disproof`, `lemma2_ema_reading_disproof` |
| `Papers/arxiv_2610_00738/Lemma4Disproofs.lean` | Lemma 4 refutations (STE & EMA readings) | `lemma4_ste_reading_disproof`, `lemma4_ema_reading_disproof` |
| `Papers/arxiv_2610_00738/Theorem5Disproof.lean` | Theorem 5 Part 2 refutation | `theorem5_part2_disproof` |

## Upstream Canonical Carriers Reused

- `TauCeti.HasLipschitzGrad`, `TauCeti.hasLipschitzGrad_half_norm_sq` (`PaperLib.Optimization.FirstOrder.Smoothness`)
- `TauCeti.IsProper`, `TauCeti.erealCompositeObj`, `TauCeti.proximalMap`, `TauCeti.proxGradStep_def`, `TauCeti.proxGradStep_zero_regularizer` (`PaperLib.Optimization.FirstOrder.ProximalGradient`)
- `TauCeti.isProper_coe`, `TauCeti.isProper_ite`, `TauCeti.apply_proximalMap_ne_top` (`PaperLib.Analysis.Variational.MoreauDecomposition`)
- `TauCeti.frankWolfeStepSize`, `TauCeti.frankWolfeStepSize_mem_Icc` (`PaperLib.Optimization.FirstOrder.ConditionalGradient`)
- `VariationalAnalysis.HasLocalSubdiffKLAt`, `VariationalAnalysis.IsSubdiffKLFun`, `VariationalAnalysis.limitingSubdiff`, `TauCeti.lojasiewiczProfile`, `TauCeti.isDesingularizingOn_lojasiewiczProfile` (`PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent`)
- `MeasureTheory.condExp`, `ProbabilityTheory.bernoulliMeasure`, `MeasureTheory.Measure.infinitePi`, `ProbabilityTheory.iIndepFun_infinitePi` (`Mathlib.MeasureTheory.*`, `Mathlib.Probability.*`)
