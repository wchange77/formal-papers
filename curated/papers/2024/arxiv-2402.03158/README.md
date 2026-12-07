# Optimal and Approximate Adaptive Stochastic Quantization (`arXiv:2402.03158v1`)

Lean 4 formalization of the mathematical definitions, algorithms, lemmas, theorems, and corollaries of **Ran Ben-Basat, Yaniv Ben-Itzhak, Michael Mitzenmacher, and Shay Vargaftik**, *Optimal and Approximate Adaptive Stochastic Quantization* (arXiv metadata title: *Optimal and Near-Optimal Adaptive Vector Quantization*, `arXiv:2402.03158v1`).

## Scope

Every mathematical definition, algorithm, lemma, theorem, and corollary in the compiled source (`neurips_2024.tex`, `arXiv:2402.03158v1`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproven hypotheses:

- Scalar Stochastic Quantization (`sqProb`, `sqMeasure`) via `ProbabilityTheory.bernoulliMeasure`, vector Adaptive Stochastic Quantization (`asqMeasure`, `asqMSE`) on `EuclideanSpace ℝ (Fin d)` via `MeasureTheory.Measure.pi`, unbiasedness, coordinatewise and sum variance decompositions, and subset optimality (`exists_subset_covering_le_mse`, `exists_optimal_subset`).
- Linear-space prefix-sum preprocessing (`prefSum`, `prefSqSum`), constant-time interval variance evaluation (`intervalCost_eq_prefix_formula`), exact prefix dynamic programming (`dpMSE`, `dpMSE_eq_prefix_sInf`, `dpMSE_eq_optMSE`), and baseline traceback reconstruction (`basicDPTrace_correct`, Appendix A Algorithm 3).
- Reusable combinatorial optimization foundations in `PaperLib/Optimization/Combinatorial/TotallyMonotone.lean` and `PaperLib/Optimization/Combinatorial/Smawk.lean`: quadrangle inequality, Monge and totally monotone matrices, functional SMAWK `REDUCE`/even-row recursion (Appendix B), correctness of leftmost row-minima (`smawkRowMinima_isLeftmostRowMin`), and explicit linear query bound (`smawkQueries_le`).
- Exact QUIVER (`QuiverDP.lean`): quadrangle inequality for `intervalCost` (Lemma 4.2, §4), total monotonicity of DP transition matrices, SMAWK-accelerated exact DP (`quiverDP_eq_optMSE`, Algorithm 1), traceback correctness (`quiverTrace_correct`), and $O(d s)$ transition query bound (`quiverQueries_le`).
- Accelerated QUIVER (`AcceleratedQuiver.lean`): two-step interval cost $C^2[k, j]$, continuous one-midpoint relaxation $Q(q)$ and piecewise differentiability away from `coordSet X`, closed-form $O(1)$ midpoint `twoMidIdx`, quadrangle inequality for $C^2$ (Lemma 5.1 / Appendix C), halved SMAWK query bound (`accQuiverQueries_le`, Algorithm 2), and the two-midpoint continuous analysis (Appendix D) exhibiting non-unique simultaneous sign-change pairs (`exists_distinct_twoMid_signChange`).
- Approximate QUIVER (`ApproximateQuiver.lean`): uniform grid discretization on unsorted inputs $X \in \mathbb{R}^d$ (§6, §8, Appendices E–F), $O(d)$ ceiling-bucket preprocessing, grid quadrangle inequality, $O(s m)$ SMAWK dynamic program (Algorithm 4), additive MSE bound with $2s - 2$ quantization values (`apxQuiver_mse_le`, Lemma 6.1), and normalized MSE corollary (`apxQuiver_vnmse_le`).
- Weighted QUIVER and Weighted Approximate QUIVER (`WeightedQuiver.lean`, `WeightedApproximate.lean`): generalization to nonnegative coordinate weights $W \in \mathbb{R}^d$ (§8 and Appendix K), weighted subset optimality, corrected three-moment prefix formula (`wIntervalCost_eq_prefix_formula`), quadrangle inequality and sharpness of $0 \le W_i$ (`exists_neg_weight_not_quadrangle`), weighted SMAWK algorithms, weighted unsorted approximation bound (`wApxQuiver_mse_le`), and unit-weight reductions.
- Formalization notes repairs and concrete intended-domain verification (`Errata.lean` and `## Formalization Notes`).

Empirical vNMSE/runtime evaluations on synthetic i.i.d. distributions (`LogNormal`, `Normal`, `Exponential`, `TruncNorm`, `Weibull`) and GPU sort/quantize overhead measurements in Section 7 and Appendices G–J are experimental evaluations outside the theorem scope of the formalization.

## Module Map

- `PaperLib/Optimization/Combinatorial/TotallyMonotone.lean` — quadrangle inequality, Monge matrices, total monotonicity, and DP transition matrices (`namespace Optimization`).
- `PaperLib/Optimization/Combinatorial/Smawk.lean` — functional SMAWK row-minima algorithm, correctness theorem, linear query complexity bound, and 1D quadrangle DP interface (`namespace Optimization`).
- `Papers/arxiv_2402_03158/Basic.lean` — scalar SQ and vector ASQ product measures, unbiasedness, MSE/variance identities, and subset optimality (`Q ⊆ coordSet X`).
- `Papers/arxiv_2402_03158/PrefixDP.lean` — prefix sums $\beta_j, \gamma_j$, constant-time $C[k, j]$ formula, exact DP equivalences (`dpMSE_eq_prefix_sInf`, `dpMSE_eq_optMSE`), sharp lower-index range (`dpMSE_eq_Icc_pred`), and baseline traceback (Algorithm 3).
- `Papers/arxiv_2402_03158/QuiverDP.lean` — interval-cost quadrangle inequality (Lemma 4.2, §4), bounded-domain SMAWK bridge (Appendix B), exact QUIVER algorithm (Algorithm 1), traceback correctness, and $24 d (s - 2)$ query bound.
- `Papers/arxiv_2402_03158/AcceleratedQuiver.lean` — two-step cost $C^2[k, j]$, continuous relaxation $Q(q)$, closed-form minimizer $b^*_{k, j}$, $C^2$ quadrangle inequality (Lemma 5.1 / Appendix C), Accelerated QUIVER (Algorithm 2), and two-midpoint analysis (Appendix D).
- `Papers/arxiv_2402_03158/ApproximateQuiver.lean` — uniform grid discretization on unsorted inputs, $O(d)$ bucket preprocessing, `ApxQUIVER` (Algorithm 4, Appendices E–F), and Lemma 6.1 MSE / vNMSE approximation bounds.
- `Papers/arxiv_2402_03158/WeightedQuiver.lean` — weighted ASQ, weighted subset optimality, moment arrays $\alpha_j, \beta_j, \gamma_j$, weighted QUIVER, unit-weight reductions, and nonnegativity sharpness.
- `Papers/arxiv_2402_03158/WeightedApproximate.lean` — weighted Approximate QUIVER on unsorted weighted inputs, ceiling-bucket moments, SMAWK DP, and weighted approximation guarantees.
- `Papers/arxiv_2402_03158/Errata.lean` — counterexamples for the three source discrepancies documented in `## Formalization Notes`, plus an end-to-end joint instantiation across the QUIVER algorithm family.
- `Papers/arxiv_2402_03158.lean` — top-level umbrella module re-exporting all formalization leaves.

## Formalization Notes

Source: `neurips_2024.tex` (`arXiv:2402.03158v1`, Ran Ben-Basat, Yaniv Ben-Itzhak, Michael Mitzenmacher, and Shay Vargaftik).

All counterexamples referenced below are proved on canonical `EuclideanSpace ℝ (Fin d)` carriers under the paper's standing hypotheses in `Papers/arxiv_2402_03158/Errata.lean`.

### 1. Lower-Index Bound in Dynamic Programming Recurrences and Traceback

- **Compiled source locations** (`arXiv:2402.03158v1`, `neurips_2024.tex`):
  - Section 2.3, line 405 (unweighted one-step recurrence for $\mathrm{DP}[i, j]$),
  - Appendix A, Algorithm 3, lines 1288 and 1294 (baseline DP loop and traceback range),
  - Section 5, line 886 (two-step recurrence for $\mathrm{DP}[i, j]$ using $C^2[k, j]$).
- **Note**:
  - In 1-based coordinate indexing $X = \langle x_1, \ldots, x_d \rangle$, line 405 and Algorithm 3 lines 1288 and 1294 write $\mathrm{DP}[i, j] = \min_{k \in \{i, \ldots, j\}} (\mathrm{DP}[i - 1, k] + C[k, j])$. Because $\mathrm{DP}[i - 1, k]$ places at most $i - 1$ quantization values on the prefix $X_k$ (including $x_1$ and $x_k$), $k = i - 1$ is a valid predecessor index (for instance, at $i = 3$, choosing $x_1, x_2, x_j$ corresponds to $k = 2 = i - 1$). Restricting to $k \ge i$ excludes $k = i - 1$ and can strictly overestimate the optimal MSE.
  - Analogously, Section 5 line 886 writes $\mathrm{DP}[i, j] = \min_{k \in \{i, \ldots, j\}} (\mathrm{DP}[i - 2, k] + C^2[k, j])$, whereas $\mathrm{DP}[i - 2, k]$ requires only $k \ge i - 2$ in 1-based indexing. (In Algorithm 2 `\label{alg:accconcdp}` line 794, the odd-$s$ base-case reconstruction also writes $\{0, \ldots, j\}$ and $C[0, b]$ in an otherwise 1-based pseudocode listing where $\mathrm{DP}[3, j] = C^2[1, j]$ at line 777; in 0-based indexing this aligns with `twoMidIdx X 0 j`.)
- **Formal repair and counterexamples**:
  - In 0-based indexing, `dpMSE`, `wDpMSE`, and `dpMSE_add_two_eq_inf'` minimize over `k ∈ [0, j]`, and `dpMSE_eq_Icc_pred` (`PrefixDP.lean`), `wDpMSE_eq_Icc_pred` (`WeightedQuiver.lean`), and `dpMSE_add_two_eq_Icc_pred` (`AcceleratedQuiver.lean`) establish equality with the sharp lower-bounded range `k ∈ [i - 1, j]` (corresponding to 1-based $k \in \{i - 1, \ldots, j\}$ for one-step transitions and $k \in \{m - 2, \ldots, j\}$ at level $m = i + 2$ for two-step transitions).
  - `dp_lower_bound_discrepancy` (`Errata.lean`) exhibits the strictly increasing vector $X = (0, 5, 6, 7) \in \mathbb{R}^4$ at $s = 3$, where `optMSE X 3 = 1` (attained at $\{0, 5, 7\}$, i.e., 1-based $k = 2$) while minimizing $\mathrm{DP}[2, k] + C[k, 4]$ over 1-based $k \in \{3, 4\}$ yields $5$.
  - `twoStep_dp_lower_bound_discrepancy` (`Errata.lean`) exhibits the strictly increasing vector $X = (0, 5, 6, 7, 8) \in \mathbb{R}^5$ at $s = 4$, where `optMSE X 4 = 1` while minimizing $\mathrm{DP}[2, k] + C^2[k, 5]$ over 1-based $k \in \{4, 5\}$ yields $16$.

### 2. Grid Bucketing and Base-Row Initialization in Approximate QUIVER

- **Compiled source locations** (`arXiv:2402.03158v1`, `neurips_2024.tex`):
  - Appendix E, lines 1402–1413 (bucket index $\ell_x$ and cumulative sums $\alpha_\ell, \beta_\ell, \gamma_\ell$),
  - Appendix E, Algorithm 4, lines 1425–1430 (base-row initialization $\mathrm{DP}[2, j] = C_m[1, j]$).
- **Note**:
  - On the $(m + 1)$-point uniform grid $S = \{s_0, s_1, \ldots, s_m\}$ with $s_0 = x_{\min}$, $s_m = x_{\max}$, and spacing $\delta = (x_{\max} - x_{\min})/m$, lines 1402–1413 define $\ell_x = \lfloor (x - x_1)/\delta \rfloor$ and accumulate buckets $1$ through $\ell$. Because $\lfloor (x - x_1)/\delta \rfloor \le \ell$ holds for all $x < s_{\ell + 1}$, entries strictly between $s_\ell$ and $s_{\ell + 1}$ are placed in bucket $\ell$ rather than bucket $\ell + 1$, while $x_1 = s_0$ has bucket index $0$ and is omitted when summing from $1$.
  - In Algorithm 4, line 1426 initializes $\mathrm{DP}[2, j] = C_m[1, j]$ instead of $C_m[0, j]$, leaving coordinates in $[s_0, s_1)$ uncovered by the left grid endpoint $s_0$.
- **Formal repair and counterexamples**:
  - `ApproximateQuiver.lean` (and `WeightedApproximate.lean` for weighted inputs) defines `apxBucketIdx` using the ceiling index $\lceil (x - x_{\min})/\delta \rceil$ accumulated over `0..ℓ` (`apxBucketIdx_le_iff`, `sum_apxBucketCount_eq_apxCount`, `sum_apxBucketSum_eq_apxSum`, `sum_apxBucketSqSum_eq_apxSqSum`) and initializes row $i = 2$ with `gridCost X m 0 j`, proving optimality over `gridSet X m` (`apxDP_eq_optGridMSE`) and Lemma 6.1 (`apxQuiver_mse_le`).
  - `apx_floor_bucketing_discrepancy` (`Errata.lean`) shows on strictly increasing $X = (0, 3/2, 2) \in \mathbb{R}^3$ with $m = 2$ that floor bucketing disagrees with `apxSum X 2 1` whether summed from $1$ or from $0$, and yields $-3/4 \ne 0 = \text{gridCost } X\ 2\ 0\ 1$ in the prefix-sum cost formula.
  - `apx_base_row_index_discrepancy` (`Errata.lean`) shows on strictly increasing $X = (0, 1/2, 2) \in \mathbb{R}^3$ with $m = 2$ and $s = 2$ that $C_m[1, 2] = 0 \ne 3/4 = \text{optGridMSE } X\ 2\ 2$.

### 3. Sign Typos in the Weighted Interval-Cost Prefix Formula

- **Compiled source location** (`arXiv:2402.03158v1`, `neurips_2024.tex`):
  - Appendix K, lines 1889–1892.
- **Note**:
  - Expanding $w_\ell (x_j - x_\ell)(x_\ell - x_k) = -x_j x_k w_\ell + (x_j + x_k) w_\ell x_\ell - w_\ell x_\ell^2$ over $x_\ell \in (x_k, x_j]$ gives
    $$C_w[k, j] = -x_j x_k (\alpha_j - \alpha_k) + (x_j + x_k)(\beta_j - \beta_k) - (\gamma_j - \gamma_k),$$
    whereas lines 1889–1892 write $+x_j x_k (\alpha_j - \alpha_k) + (x_j - x_k)(\beta_j - \beta_k) - (\gamma_j - \gamma_k)$.
- **Formal repair and counterexample**:
  - `wIntervalCost_eq_prefix_formula` (`WeightedQuiver.lean`) and `wGridCost_eq_prefix_formula` (`WeightedApproximate.lean`) prove the corrected prefix-difference expansion.
  - `weighted_prefix_sign_discrepancy` (`Errata.lean`) shows on strictly increasing $X = (1, 2, 3) \in \mathbb{R}^3$ with positive unit weights $W = (1, 1, 1)$ at $(k, j) = (0, 2)$ that `wIntervalCost X W 0 2 = 1`, whereas the literal expression from lines 1890–1892 evaluates to $3$.

## Source & Attribution

- **Title**: *Optimal and Near-Optimal Adaptive Vector Quantization* (compiled preprint title: *Optimal and Approximate Adaptive Stochastic Quantization*)
- **Author(s)**: Ran Ben-Basat, Yaniv Ben-Itzhak, Michael Mitzenmacher, Shay Vargaftik
- **Copyright**: Copyright © 2025 Ran Ben-Basat, Yaniv Ben-Itzhak, Michael Mitzenmacher, Shay Vargaftik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03158 (`arXiv:2402.03158v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
