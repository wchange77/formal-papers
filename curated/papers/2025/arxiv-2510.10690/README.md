# Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample Complexity Limits (`arXiv:2510.10690`)

Lean 4 formalization of the mathematical theory, algorithms, lower complexity bounds, in-expectation rates, and high-probability sample complexity guarantees from Abdurakhmon Sadiev, Peter Richtárik, and Ilyas Fatkhullin (`arXiv:2510.10690v1`).

## Source & Attribution

- **Title**: *Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample Complexity Limits*
- **Author(s)**: Abdurakhmon Sadiev, Peter Richtárik, Ilyas Fatkhullin
- **Copyright**: Copyright © 2025 Abdurakhmon Sadiev, Peter Richtárik, Ilyas Fatkhullin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10690v1 (`arXiv:2510.10690v1`); NeurIPS 2025 / arXiv math.OC (2025-10-12 source in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Boundaries

- **Formalized mathematical scope**: All compiled definitions, standing assumptions, algorithms, technical lemmas, lower bounds, and convergence/sample-complexity theorems and corollaries in Sections 2–5 and Appendices C–F of `main.tex` are formalized inside `namespace Papers.arxiv_2510_10690`, along with joint non-vacuity witnesses (`lower_bound_witness`, `nsgdHess_convergence_witness`, `clipNsgdHess_convergence_witness`).
- **Expository & empirical boundaries**: Informal introduction/related-work discussion (Section 1, Section 6 limitations, Appendices A–B) and synthetic Pareto-noise simulation plots (Figures 1–4 and Appendix G) are expository or empirical material rather than proved mathematical claims and are outside formal proof scope.

## Module Architecture

### Paper Modules (`Papers.arxiv_2510_10690`)

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2510_10690/Defs.lean) | Standing assumptions (Assumptions 1–4), smooth/oracle/zero-respecting classes, clipping (`InformationTheory.ballClip`), vector normalization, `NSGDHess`, and `Clip NSGDHess` |
| [TechnicalLemmas.lean](Papers/arxiv_2510_10690/TechnicalLemmas.lean) | Appendix C bridges for von Bahr–Esseen (Lemma 1), Cutkosky–Mehta projection (Lemma 2) + `Real.sign 0 = 0` counterexample, martingale Bernstein (Lemma 3), and clipped moments (Lemma 4) |
| [LowerBoundsSetup.lean](Papers/arxiv_2510_10690/LowerBoundsSetup.lean) | Probability-`ρ` zero-chain lemma (Lemma 5), Carmon zero-chain properties (Lemma 6), and Bernoulli stochastic high-order oracle (Lemma 7) |
| [LowerBounds.lean](Papers/arxiv_2510_10690/LowerBounds.lean) | Rescaled Carmon hard instance and minimax complexity lower bounds (Theorem 1, eq. (3)) + `lower_bound_witness` |
| [ExpectedConvergenceSetup.lean](Papers/arxiv_2510_10690/ExpectedConvergenceSetup.lean) | Normalized descent lemma (Lemma 8), segment FTC (eq. (7)), finite-horizon product probability space (`nsgdPathMeasure`), and `NSGDHess` error recursion (Lemma 9) |
| [ExpectedConvergence.lean](Papers/arxiv_2510_10690/ExpectedConvergence.lean) | `NSGDHess` in-expectation convergence rates (Theorem 4, Theorem 2), Appendix E initialization corollaries (Corollary 2), and `nsgdHess_convergence_witness` |
| [HighProbabilitySetup.lean](Papers/arxiv_2510_10690/HighProbabilitySetup.lean) | `Clip NSGDHess` descent lemma (Lemma 10), finite-horizon filtration/conditional expectation, Bernstein tail events, and gradient momentum concentration (Lemma 11) |
| [HighProbabilityHess.lean](Papers/arxiv_2510_10690/HighProbabilityHess.lean) | Clipped Hessian momentum concentration (Lemma 12) |
| [HighProbability.lean](Papers/arxiv_2510_10690/HighProbability.lean) | `Clip NSGDHess` parameter schedules, high-probability convergence (Theorem 5, Theorem 3), sample complexity (Corollary 1), and `clipNsgdHess_convergence_witness` |
| [../arxiv_2510_10690.lean](Papers/arxiv_2510_10690/) | Top-level public export module |

### Paper-Independent `PaperLib` Modules

- `PaperLib.Probability.Martingale.VectorVonBahr` — Hilbert-space / 2-smooth Banach vector von Bahr–Esseen $L^p$ inequality (`1 ≤ p ≤ 2`)
- `PaperLib.Probability.Martingale.CutkoskyNormBound` — Cutkosky–Mehta signed scalar projection norm bound, sharpness witness, and `Real.sign 0 = 0` counterexample
- `PaperLib.Probability.Moments.ClippedMomentBounds` — bias and second-moment bounds for ball-clipped heavy-tailed random vectors (`p ∈ (1, 2]`)
- `PaperLib.Optimization.HighOrder.ZeroChainBump` — Carmon smooth exponential bump $\Psi$ and Gaussian integral $\Phi$
- `PaperLib.Optimization.HighOrder.ZeroChain` — Arjevani–Carmon zero-respecting algorithm and probability-$\rho$ zero-chain framework
- `PaperLib.Optimization.HighOrder.CarmonZeroChain` — Carmon high-order zero-chain objective, derivative bounds, and Lipschitz constants

Canonical upstream carriers reused directly include `TauCeti.HasLipschitzGrad`, `TauCeti.hessianOperator`, `TauCeti.Probability.uniformMeasure`, `InformationTheory.ballClip`, `Optimization.HasLipschitzIteratedFDeriv`, `MeasureTheory.IsMartingaleDifference`, and `PaperLib.Probability.Concentration.MartingaleBernstein`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Assumptions 1–4 (`main.tex:372–392`) | `IsLowerBoundedBy`, `HasLipschitzGradObj`, `HasGradBoundedCentralMoment`, `HasHessBoundedCentralMoment` (`Defs.lean`) |
| Function, oracle, and zero-respecting classes (`main.tex:406–445`) | `InSmoothClass`, `StochasticHighOrderOracle`, `InOracleClass`, `HasZeroRespectingIterates` (`Defs.lean`) |
| Algorithm 1 `NSGDHess` (`main.tex:500–515`) | `normalizeVec`, `nsgdHessIterates`, `nsgdHessMomentum` (`Defs.lean`) |
| Clipping (eq. (5)) & Algorithm 2 `Clip NSGDHess` (`main.tex:558–577`) | `clipVec`, `clipNsgdHessIterates`, `clipNsgdHessMomentum` (`Defs.lean`) |
| Lemma 1 (`main.tex:1009–1019`) | `von_bahr_esseen_ineq`, `von_bahr_esseen_cond_ineq`, `von_bahr_esseen_weighted_ineq`, `von_bahr_esseen_indep_ineq` (`TechnicalLemmas.lean`) |
| Lemma 2 (`main.tex:1022–1037`) | `abs_cutkosky_weight_le`, `cutkosky_signed_sum_bound`, `cutkosky_signed_sum_bound_sharp`, `cutkosky_signed_sum_bound_two_mul`, `cutkosky_martingale_diff`, `not_cutkosky_norm_bound_with_real_sign_zero` (`TechnicalLemmas.lean`) |
| Lemma 3 (`main.tex:1039–1045`) | `martingale_bernstein_ineq`, `martingale_bernstein_ineq_condVar`, `martingale_bernstein_ineq_condExp` (`TechnicalLemmas.lean`) |
| Lemma 4 (`main.tex:1047–1053`) | `norm_clipVec_sub_expectation_le`, `norm_integral_clipVec_sub_le`, `integral_norm_clipVec_sub_sq_le`, `integral_norm_clipVec_sub_expectation_sq_le`, `clipped_moment_bounds` (`TechnicalLemmas.lean`) |
| Probability-`ρ` zero-chain & Lemma 5 (`main.tex:1095–1113`) | `IsOracleProbZeroChain`, `arjevani_zero_chain_prog_lt`, `arjevani_zero_chain_step_prog_lt` (`LowerBoundsSetup.lean`) |
| Lemma 6 (`main.tex:1115–1138`) | `carmon_func_subopt_le`, `carmon_func_lipschitz`, `carmon_func_lipschitz_le_exp`, `carmon_func_slice_norm_le`, `carmon_func_deriv_prog_le`, `carmon_func_grad_gt_one`, `carmon_func_grad_ge_one` (`LowerBoundsSetup.lean`) |
| Lemma 7 (`main.tex:1142–1176`) | `noisyZeroChainOracle`, `noisyZeroChainOracle_isProbZeroChain`, `noisyZeroChainOracle_unbiased`, `noisyZeroChainOracle_moment_bound` (`LowerBoundsSetup.lean`) |
| Theorem 1 (`main.tex:447–454, 1180–1225`) | `lower_bound_complexity` (`LowerBounds.lean`) |
| Second-order specialization, eq. (3) (`main.tex:457–462`) | `lower_bound_second_order` (`LowerBounds.lean`) |
| Lemma 8 (`main.tex:1236–1261`) | `nsgdHess_descent_lemma`, `nsgdHess_sum_norm_grad_le` (`ExpectedConvergenceSetup.lean`) |
| Segment FTC, eq. (7) (`main.tex:586–591`) | `gradient_sub_gradient_eq_integral_hessianOperator` (`ExpectedConvergenceSetup.lean`) |
| Lemma 9 (`main.tex:1264–1321`) | `nsgdHess_error_bound_and_integrable`, `nsgdHess_error_bound` (`ExpectedConvergenceSetup.lean`) |
| Theorem 4 (`main.tex:1324–1350`) | `nsgdHess_convergence_app` (`ExpectedConvergence.lean`) |
| Corollary 2 (`main.tex:1353–1414`) | `nsgdHess_init_full_grad`, `nsgdHess_init_zero`, `nsgdHess_init_minibatch` (`ExpectedConvergence.lean`) |
| Theorem 2 (`main.tex:529–537`) | `nsgdHess_convergence_rate` (`ExpectedConvergence.lean`) |
| Lemma 10 (`main.tex:1434–1483`) | `clipNsgdHess_descent_lemma` (`HighProbabilitySetup.lean`) |
| Lemma 11 (`main.tex:1523–1640`) | `clipNsgdGradEvent1_prob_ge`, `clipNsgdGradEvent2_prob_ge`, `clipNsgdGrad_sum_norm_le_on_events`, `hp_grad_momentum_concentration` (`HighProbabilitySetup.lean`) |
| Lemma 12 (`main.tex:1642–1766`) | `clipNsgdHessEvent1_prob_ge`, `clipNsgdHessEvent2_prob_ge`, `clipNsgdHess_sum_norm_le_on_events`, `hp_hess_momentum_concentration` (`HighProbabilityHess.lean`) |
| Theorem 5 (`main.tex:1771–1798`) | `clipNsgdHess_convergence_app` (`HighProbability.lean`) |
| Theorem 3 (`main.tex:598–626`) | `clipNsgdHess_convergence`, `clipNsgdHess_convergence_log_ratio` (`HighProbability.lean`) |
| Corollary 1 (`main.tex:629–635`) | `clipNsgdHess_sample_complexity` (`HighProbability.lean`) |

## Formalization & Notation Notes

- **Zero-vector conventions**: In Algorithms 1–2 (`main.tex:505, 511, 558`), `normalizeVec 0 = 0` and `clipVec R 0 = 0` (matching `InformationTheory.ballClip`) extend normalization and clipping continuously at `0`.
- **Moment exponent range (`main.tex:432`)**: While line `432` prints $p \in [1, 2)$ in the oracle class description by typographical slip, Theorem 1 (`main.tex:451, 1208`) divides by $p - 1$ and the rest of the paper (`main.tex:291, 309, 317, 381, 388, 933`) specifies $p \in (1, 2]$. `lower_bound_complexity` and `lower_bound_second_order` take `1 < p ∧ p ≤ 2`, while `noisyZeroChainOracle_moment_bound` holds for all `1 ≤ p ≤ 2`.
- **Minor proof typographical slips normalized**: Index and subscript slips in intermediate displays (`main.tex:1013` $i$ vs $j$, `1017` $i = j$ vs $j = 1$, `1026` $w_0 = 0$ vs $w_1 = 0$, `1041` $\mathbb{R}^d$ vs $\mathbb{R}$ and $i=1$, `1043` $\sigma_i^2$, `1306` extraneous $\alpha$ inside norm, `1398–1399` $j = 0..B_{\mathrm{init}}$, `1667–1668` missing $+1$ exponent, `1715` / `1734` / `1754` omitted subscript $h$ / $\gamma^p$, `1848` $\tau = 0$ vs $\tau \ge 1$, `1867` $E_T$ vs $E_{T-1}$, `1879` sign in $T^{-p/(2p-1)}$) are silently normalized in the proved Lean derivations. See [Formalization Notes](#formalization-notes) for the statement discrepancy with an explicit counterexample.

## Formalization Notes

This section records verified mathematical statement discrepancies identified while formalizing Abdurakhmon Sadiev, Peter Richtárik, and Ilyas Fatkhullin, *Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample Complexity Limits* (`arXiv:2510.10690v1`, 2025-10-12 source in `main.tex`). Minor typographical index slips and harmless notation conventions are handled quietly in the Lean derivations and summarized in the section above.

### 1. Unspecified `sign(0)` convention in Cutkosky–Mehta projection lemma

- **Source location**: Lemma 2 (Appendix C, `main.tex:1022-1037`, specifically line `1029`; adapted from Lemma 10 of Cutkosky and Mehta (2021), distinct from Lemma 10 of this paper).
- **Statement in compiled source**: Line `1029` defines the recursive scalar projection sequence by
  $$w_j = \mathrm{sign}\!\left(\sum_{i=1}^{j-1} w_i\right) \frac{\langle \sum_{i=1}^{j-1} X_i, X_j \rangle}{\lVert \sum_{i=1}^{j-1} X_i \rVert}$$
  whenever $\sum_{i=1}^{j-1} X_i \neq 0$, without specifying the value of $\mathrm{sign}(0)$, and asserts
  $$\left\lVert \sum_{j=1}^n X_j \right\rVert \le \left\lvert \sum_{j=1}^n w_j \right\rvert + \sqrt{\max_{j \in [n]} \lVert X_j \rVert^2 + \sum_{j=1}^n \lVert X_j \rVert^2}.$$
- **Discrepancy**: At $j = 1$ (and at $j = 2$ since $w_1 = 0$), the cumulative sum $\sum_{i=1}^{j-1} w_i$ vanishes. If $\mathrm{sign}$ denotes the standard real sign function with $\mathrm{sign}(0) = 0$ (`Real.sign` in Mathlib), then by induction $w_j = 0$ for every $j \ge 1$, so the stated inequality fails even for deterministic constant unit vectors $X_j = e_1 \in \mathbb{R}^2$ at $n = 3$, where the left-hand side is $3$ and the right-hand side is $0 + \sqrt{1 + 3} = 2$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2510_10690.not_cutkosky_norm_bound_with_real_sign_zero` in [TechnicalLemmas.lean](Papers/arxiv_2510_10690/TechnicalLemmas.lean) proves the negation of the universally quantified bound when $\mathrm{sign}$ is instantiated with `Real.sign`.
  - `ProbabilityTheory.exists_realSign_cutkoskyNormBound_fails` in `PaperLib/Probability/Martingale/CutkoskyNormBound.lean` constructs the explicit `EuclideanSpace ℝ (Fin 2)` counterexample at $n = 3$.
- **Proved resolution**: Defining $\mathrm{sign}$ with the binary convention $\mathrm{sign}(x) = +1$ for $x \ge 0$ and $\mathrm{sign}(x) = -1$ for $x < 0$ (formalized in `ProbabilityTheory.cutkoskySignedProjectionSeq`) makes the bound valid for all sequences in any real inner product space, proved in `Papers.arxiv_2510_10690.cutkosky_signed_sum_bound` (and in sharper form without the maximum term in `cutkosky_signed_sum_bound_sharp`).
