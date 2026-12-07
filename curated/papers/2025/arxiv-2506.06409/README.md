# HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token Predictions (`arXiv:2506.06409v1`)

Lean 4 formalization of the mathematical definitions, claims, propositions, theorems, and remarks in Tsur, Long, Mayrink Verdun, Hsu, Chen, Permuter, Vithana, and Calmon, *"HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token Predictions"* (`arXiv:2506.06409v1`).

## Formalization Notes

All items below refer strictly to the compiled LaTeX source of **Dor Tsur, Carol Xuan Long, Claudio Mayrink Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, and Flavio P. Calmon**, *"HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token Predictions"*, **`arXiv:2506.06409v1`** (`{neurips_2025.tex,appendix.tex}`). Each discrepancy is accompanied by a compiling Lean counterexample on canonical carriers in `Papers/arxiv_2506_06409/ErrataCounterexamples.lean` and a proved sharp amended statement in `BinaryWater.lean`, `SimplexWater.lean`, or `HeavyWater.lean`.

---

### 1. Proposition 1 (`prop:simplified_HD`, `neurips_2025.tex:950-957`; Appendix B.1, `appendix.tex:280-322`)

- **Compiled source statement (`arXiv:2506.06409v1`)**: For $\lambda \in [1/2, 1)$, Proposition 1 asserts
  $$D_{\mathrm{gap}}(m, k, \lambda, \mathcal{F}_{\mathsf{bin}}) = \max_{f \in \mathcal{F}_{\mathsf{bin}}} \min_{i \neq j} \frac{(1 - \lambda)\, d_H(f_i, f_j)}{k}.$$
- **Note**: For a binary score $f \in \mathcal{F}_{\mathsf{bin}}$ and ordered distinct tokens $(i, j)$ with directed disagreement counts $m_+^{i,j} = |\{s : f(i, s) = 1, f(j, s) = 0\}|$ and $m_-^{i,j} = |\{s : f(i, s) = 0, f(j, s) = 1\}|$ (so $m_+^{i,j} + m_-^{i,j} = d_H(f_i, f_j)$), the exact two-token optimal-transport detection gap is
  $$\Psi_f(p^\lambda_{i,j}) = \min\!\left(\frac{(1-\lambda)m_+^{i,j} + \lambda m_-^{i,j}}{k},\; \lambda\left(1 - \frac{m_+^{i,j} - m_-^{i,j}}{k}\right),\; (1-\lambda)\left(1 + \frac{m_+^{i,j} - m_-^{i,j}}{k}\right)\right).$$
  The derivation in Appendix B.1 treats the fixed ratio $\beta = m_-^{i,j} / d_H(f_i, f_j)$ as an unconstrained adversary variable over $[0, 1]$ and omits the threshold constraint $m_-^{i,j} \le k(1 - \lambda)$. Consequently, the verbatim equality in Proposition 1 fails in both directions:
  1. For $(m, k, \lambda) = (2, 3, 1/2)$, $D_{\mathrm{gap}}(2, 3, 1/2, \mathcal{F}_{\mathsf{bin}}) = 1/3$, whereas the Hamming right-hand side equals $1/2 > 1/3$ (attained by $f_0 = (1, 1, 1), f_1 = (0, 0, 0)$).
  2. For $(m, k, \lambda) = (3, 3, 3/4)$, the $3 \times 3$ identity score achieves worst-case gap $1/4$, whereas by Plotkin's bound the Hamming right-hand side is at most $1/6 < 1/4$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_06409.prop1_counterexample_lt` (`ErrataCounterexamples.lean`)
  - `Papers.arxiv_2506_06409.thm1_and_prop1_counterexample_gt` (`ErrataCounterexamples.lean`)
- **Amended statements**:
  - `Papers.arxiv_2506_06409.detectionGapAt_spike_binary` and `worstCaseDetectionGap_binary_eq` (`BinaryWater.lean`): exact directed-count formula `binaryPairGap` for all $\lambda \in [0, 1]$.
  - `detectionGapAt_spike_binary_of_balanced` and `detectionGapAt_spike_binary_half_of_le` (`BinaryWater.lean`): exact simplification to $\min(d_H(f_i, f_j) / (2k), 1 - \lambda)$ for balanced pairs ($m_+^{i,j} = m_-^{i,j}$), and verbatim agreement with $(1 - \lambda) d_H(f_i, f_j) / k$ at $\lambda = 1/2$ whenever $2 m_+^{i,j} \le k$ and $2 m_-^{i,j} \le k$.

---

### 2. Theorem 1 (`thm:converse_upperbound_binary`, `neurips_2025.tex:976-981`; Appendix B.2, `appendix.tex:364-378`)

- **Compiled source statement (`arXiv:2506.06409v1`)**: For any $\lambda \in [1/2, 1)$,
  $$D_{\mathrm{gap}}(m, k, \lambda, \mathcal{F}_{\mathsf{bin}}) \le \frac{m(1 - \lambda)}{2(m - 1)}.$$
- **Note**: At $\lambda = 1/2$, the bound evaluates to $\frac{m}{4(m - 1)}$ and holds unconditionally. For $\lambda \in (1/2, 1)$, however, the factor $(1 - \lambda)$ in the verbatim bound can be strictly smaller than the true minimax binary detection gap because the proof inherits Proposition 1's factor $(1 - \lambda) d_H / k$ instead of $\min(d_H / (2k), 1 - \lambda)$. Specifically, for $(m, k, \lambda) = (3, 3, 3/4)$ with the $3 \times 3$ identity score `idScore3`, every distinct pair satisfies $m_+^{i,j} = m_-^{i,j} = 1$, yielding detection gap $1/4$, while $\frac{3(1 - 3/4)}{2(3 - 1)} = 3/16 < 1/4$.
- **Lean counterexample**: `Papers.arxiv_2506_06409.thm1_and_prop1_counterexample_gt` (`ErrataCounterexamples.lean`).
- **Amended statements**:
  - `Papers.arxiv_2506_06409.maxBinaryDetectionGap_le` (`BinaryWater.lean`): for all finite $|\iota| \ge 2$, nonempty finite $\kappa$, and $\lambda \in [1/2, 1]$,
    $$D_{\mathrm{gap}}(m, k, \lambda, \mathcal{F}_{\mathsf{bin}}) \le \min\!\left(\frac{m}{4(m - 1)},\; 1 - \lambda\right).$$
  - `Papers.arxiv_2506_06409.maxBinaryDetectionGap_half_le` (`BinaryWater.lean`): exact verbatim Theorem 1 at $\lambda = 1/2$.

---

### 3. Theorem 2 (`ach`, `neurips_2025.tex:1010-1020`; Appendix B.3, `appendix.tex:380-398`)

- **Compiled source statement (`arXiv:2506.06409v1`)**: For every $\lambda \in [1/2, 1)$, `SimplexWater` (using the binary Simplex code $f_{\mathsf{sim}} : [0 : m - 1] \times [1 : m - 1] \to \{0, 1\}$ of Definition 2, with $m = 2^r$ and $k = 2^r - 1$) attains the upper bound $\frac{m(1 - \lambda)}{2(m - 1)}$.
- **Note**: While the binary Simplex code achieves the Plotkin Hamming distance $d_H = 2^{r-1}$ between every pair of distinct codewords, the all-zeros codeword $x = 0$ produces unbalanced disagreement counts $(m_+^{0, y}, m_-^{0, y}) = (0, 2^{r-1})$ against every $y \neq 0$. Because $2^{r-1} > (2^r - 1)(1 - \lambda)$ for every $r \ge 1$ and $\lambda \in [1/2, 1)$, the boundary branch $E_3$ of `binaryPairGap` is active at $p^\lambda_{0, y}$, giving the exact worst-case gap
  $$D_{\mathrm{gap}}^{[f_{\mathsf{sim}}]}(2^r, 2^r - 1, \lambda) = (1 - \lambda)\frac{2^r - 2}{2(2^r - 1)} < (1 - \lambda)\frac{2^r}{2(2^r - 1)} \le \min\!\left(\frac{2^r}{4(2^r - 1)},\; 1 - \lambda\right).$$
  For example, at $r = 2$ ($m = 4, k = 3$) and $\lambda = 1/2$, raw `SimplexWater` attains $1/6$ rather than the optimal $1/3$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_06409.thm2_simplexWater_strictly_suboptimal` (`ErrataCounterexamples.lean`): strict suboptimality for every $r \ge 1$ and every $\lambda \in [1/2, 1)$.
  - `Papers.arxiv_2506_06409.thm2_simplexWater_r2_half` (`ErrataCounterexamples.lean`): explicit witness $1/6 < 1/3$ at $r = 2, \lambda = 1/2$.
- **Amended construction and theorem**:
  - `Papers.arxiv_2506_06409.worstCaseDetectionGap_simplexCodeScore` (`SimplexWater.lean`): exact gap $(1 - \lambda)\frac{2^r - 2}{2(2^r - 1)}$ of the raw Simplex code.
  - `Papers.arxiv_2506_06409.balancedSimplexScore`, `worstCaseDetectionGap_balancedSimplexScore`, `maxBinaryDetectionGap_balancedSimplex_eq`, and `maxBinaryDetectionGap_balancedSimplex_half` (`SimplexWater.lean`): concatenating the binary Simplex code with its bitwise complement yields a balanced code of length $k = 2(2^r - 1)$ with $m_+^{x,y} = m_-^{x,y} = 2^{r-1}$ for all $x \neq y$, which attains the sharp repaired upper bound $\min\!\left(\frac{2^r}{4(2^r - 1)}, 1 - \lambda\right)$ for every $r \ge 1$ and every $\lambda \in [1/2, 1]$ (including the verbatim Plotkin bound $\frac{2^r}{4(2^r - 1)}$ at $\lambda = 1/2$).

---

### 4. Appendix B.1.1 Edge Cases 1 and 2 (`edge_case`, `appendix.tex:328-358`)

- **Compiled source statement (`arXiv:2506.06409v1`)**: Appendix B.1.1 concludes that the detection gap collapses to $0$ both in Case 1 ($m_+^{i,j} > k \lambda$, `appendix.tex:328-343`) and in Case 2 ($m_+^{i,j} \le k \lambda$ with $m_+^{i,j} + m_-^{i,j} = k$, `appendix.tex:345-358`).
- **Note**: As in Item 1, replacing $m_-^{i,j} - m_+^{i,j}$ by $(2\beta - 1)d_{ij}$ and minimizing over $\beta \in [0, 1]$ treats a fixed score property as a free variable. In reality, for $(m, k, \lambda) = (2, 3, 1/2)$ with $f_0 = (1, 1, 0)$ and $f_1 = (0, 0, 1)$:
  1. For the ordered pair $(0, 1)$, $m_+^{0,1} = 2 > 3/2 = k \lambda$ (Case 1) and $m_-^{0,1} = 1$, yet $\Psi_f(p^{1/2}_{0,1}) = 1/3 \neq 0$.
  2. For the reversed ordered pair $(1, 0)$, $m_+^{1,0} = 1 \le 3/2 = k \lambda$ and $m_+^{1,0} + m_-^{1,0} = 3 = k$ (Case 2), yet $\Psi_f(p^{1/2}_{1,0}) = 1/3 \neq 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_06409.appendix_edge_case1_nonzero` (`ErrataCounterexamples.lean`)
  - `Papers.arxiv_2506_06409.appendix_edge_case2_nonzero` (`ErrataCounterexamples.lean`)
- **Formalized statement**: `Papers.arxiv_2506_06409.detectionGapAt_spike_binary` (`BinaryWater.lean`).

---

### 5. Survival-Function Ordering Sign in Appendix B.5 (`appendix.tex:893-905`)

- **Compiled source statement (`arXiv:2506.06409v1`)**: Appendix B.5 defines $F_2$ to be right-heavier-tailed than $F_1$ via
  $$1 - F_2(x) \le 1 - F_1(x) \quad \text{for all large } x,$$
  and states that this is equivalent to $Q_2(u) \ge Q_1(u)$ for $u$ near $1$.
- **Note**: The inequality sign in $1 - F_2(x) \le 1 - F_1(x)$ is reversed relative to right-tail dominance and quantile domination: $Q_2(u) \ge Q_1(u)$ corresponds to a *larger* survival probability $1 - F_2(x) \ge 1 - F_1(x)$ (equivalently $F_2(x) \le F_1(x)$). For instance, $F_1 = \delta_0$ and $F_2 = \delta_1$ satisfy $Q_1(u) \le Q_2(u)$ for all $u \in (0, 1)$ while $1 - F_2(1/2) = 1 > 0 = 1 - F_1(1/2)$; similarly, $F_1 = \delta_0$ and the geometric-tail law $F_2 = \sum_{n=0}^{\infty} 2^{-(n+1)} \delta_{n+1}$ satisfy $Q_1(u) \le Q_2(u)$ for all $u \in (0, 1)$ while $1 - F_2(x) > 0 = 1 - F_1(x)$ for every $x \ge 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_06409.appendix_tail_order_sign_counterexample` (`ErrataCounterexamples.lean`)
  - `Papers.arxiv_2506_06409.appendix_tail_order_sign_eventually_counterexample` (`ErrataCounterexamples.lean`)
- **Amended statements**:
  - `Papers.arxiv_2506_06409.tail_order_iff_quantile_order` (`ErrataCounterexamples.lean`): $(\forall x,\, 1 - F_1(x) \le 1 - F_2(x)) \iff (\forall u \in (0, 1),\, Q_1(u) \le Q_2(u))$.
  - `Papers.arxiv_2506_06409.quantileTailIntegral_mono_of_tail_le` and `quantileTailIntegral_mono_of_upper_tail` (`HeavyWater.lean`): monotonicity of $\int_{1-\lambda}^1 Q(u)\,du$ under the corrected right-tail ordering $1 - F_1(x) \le 1 - F_2(x)$.

## Source & Attribution

- **Title**: *HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token Predictions*
- **Author(s)**: Dor Tsur, Carol Xuan Long, Claudio Mayrink Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon
- **Copyright**: Copyright © 2025 Dor Tsur, Carol Xuan Long, Claudio Mayrink Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.06409 (`arXiv:2506.06409v1`); arXiv cs.CR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All Lean declarations reside inside `namespace Papers.arxiv_2506_06409` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. The formalization builds directly on canonical upstream carriers (`PMF`, `TauCeti.TransportMatrix`, `TauCeti.simplexCode`, `TauCeti.plotkin_mul_sub_one_le`, `TauCeti.TendstoGamma`, `TauCeti.Equicoercive`, `TauCeti.Probability.gumbelMeasure`, `Finset.logSumExp`, `MeasureTheory.Measure.quantile`, `ProbabilityTheory.kolmogorovSmirnovDist`, `ProbabilityTheory.dkwRadius`, `TauCeti.Probability.HasSubexponentialMGF`), including a self-contained proof of Massart's tight Dvoretzky–Kiefer–Wolfowitz inequality in `PaperLib.Statistics.Nonparametric.DvoretzkyKieferWolfowitz`.

### Scope Notes

1. **Statement discrepancies in `arXiv:2506.06409v1`**: Five discrepancies between verbatim compiled statements/steps in `arXiv:2506.06409v1` and their exact mathematical truth values (Proposition 1, Theorem 1 for $\lambda > 1/2$, Theorem 2 for raw `SimplexWater`, Appendix B.1.1 Cases 1 and 2, and the survival-tail inequality sign in Appendix B.5) are documented in `## Formalization Notes`, accompanied by compiling counterexamples in `ErrataCounterexamples.lean` and proved sharp amended versions in `BinaryWater.lean`, `SimplexWater.lean`, and `HeavyWater.lean`.
2. **Empirical sections**: Numerical LLM experiments, Sinkhorn algorithm implementation benchmarks, empirical tail-integral plots/tables, and empirical $q$-ary comparisons (Section 5 and Appendices A, C.1–C.2, C.4–C.5, D) are empirical rather than theorem-proving content and are not formalized.

## Module Layout

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2506_06409/Defs.lean` | Min-entropy $H_{\min}$, low-entropy set $\mathcal{P}_\lambda$, two-token spike distributions `spikeDist`, binary scores `boolScore`, tilting maps (`binaryTilt`, `heavyWaterTilt`), inner OT gap `detectionGapAt`, `worstCaseDetectionGap`, `maxBinaryDetectionGap` |
| `Papers/arxiv_2506_06409/SpikeReduction.lean` | Concavity of `detectionGapAt` and reduction of `worstCaseDetectionGap` to `spikeSet` (Claim 1, `concave`/`pspike`) |
| `Papers/arxiv_2506_06409/BinaryWater.lean` | Directed disagreement counts, exact `binaryPairGap` formula, amended Proposition 1, Plotkin converse, and amended Theorem 1 (matching Theorem 1 verbatim at $\lambda = 1/2$) |
| `Papers/arxiv_2506_06409/SimplexWater.lean` | Binary Simplex code (`simplexCodeScore`, `simplexScoreFin`) bridged to `TauCeti.simplexCode`, exact raw SimplexWater gap, balanced complement-doubled `balancedSimplexScore` attaining amended Theorem 2, $Q$-ary Simplex code (`qarySimplexScore`), and binary tilting expectation monotonicity |
| `Papers/arxiv_2506_06409/OptimalTransportDuality.lean` | Compact and finite Kantorovich duality, unconstrained `empiricalDualObj`, complementary slackness, convexity, 2-Lipschitzness, and Salinetti–Wets epi-convergence (`lemma:epi-convergence`) |
| `Papers/arxiv_2506_06409/DualConvergence.lean` | Normalized potential subspace `NormPot`, population dual objective `popDualObj`, equicoercivity, and almost-sure optimal-value and unique-minimizer convergence (`thm:minimizer_convergence`) |
| `Papers/arxiv_2506_06409/GumbelOT.lean` | Shifted Gumbel maximum law, unique Gibbs–Shannon dual minimizer `gumbelOptPot`, Gumbel-Max trick, and Theorem 3 (`thm:gumbel_as_ot`) |
| `Papers/arxiv_2506_06409/HeavyWater.lean` | Two-token optimal sequential coupling, Rockafellar–Uryasev finite and population CVaR duality, Theorem 4 (`thm:detection-lb-informal` / `thm:detection_gap_asymptotic`), and heavier-tail quantile monotonicity |
| `Papers/arxiv_2506_06409/HeavyWaterSubexponential.lean` | Deterministic KS/order-statistic bounds, exact sub-exponential Bernstein/Chernoff radii (`subexpMeanRadius`, `subexpTailRadius`), and symmetry/second-moment quantile bounds |
| `Papers/arxiv_2506_06409/HeavyWaterDKWAnalysis.lean` | Mean-value DKW radius shift estimates, shifted-index telescoping reduction, and boundary-regime inequalities |
| `Papers/arxiv_2506_06409/HeavyWaterNonAsymptotic.lean` | Unconditional finite-$k$ two-token and worst-case detection-gap lower bounds with Massart's tight DKW radius (Remark 1 / `thm:detection-lb`) |
| `Papers/arxiv_2506_06409/ErrataCounterexamples.lean` | Compiling counterexamples on canonical carriers for all five documented discrepancies in `arXiv:2506.06409v1` |
| `Papers/arxiv_2506_06409.lean` | Top-level entrypoint re-exporting all modules above |

## Source-to-Lean Correspondence (`arXiv:2506.06409v1`)

| Source item (`neurips_2025.tex` / `appendix.tex`) | Primary Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Low-entropy set $\mathcal{P}_\lambda$ & min-entropy (`neurips_2025.tex:656-663`, `appendix.tex:256`) | `minEntropyBits`, `IsLowEntropy`, `lowEntropySet`, `mem_lowEntropySet_iff_isKSource` | Formalized |
| Minimax OT detection gap (`neurips_2025.tex:695-715`, `eq:OT_problem`, `D_gap`) | `couplingGap`, `detectionGapAt`, `worstCaseDetectionGap`, `maxBinaryDetectionGap` | Formalized |
| Claim 1: spike reduction (`appendix.tex:199-277`, `concave`, `pspike`) | `detectionGapAt_mix_ge`, `worstCaseDetectionGap_eq_inf_spike`, `le_worstCaseDetectionGap_iff` | Formalized |
| Proposition 1: binary gap reformulation (`neurips_2025.tex:950-957`, `prop:simplified_HD`) | `detectionGapAt_spike_binary`, `worstCaseDetectionGap_binary_eq`, `detectionGapAt_spike_binary_of_balanced`, `prop1_counterexample_lt`, `thm1_and_prop1_counterexample_gt` | Repaired (see `## Formalization Notes`) |
| Appendix B.1.1 Cases 1 and 2 (`appendix.tex:328-358`, `edge_case`) | `detectionGapAt_spike_binary`, `appendix_edge_case1_nonzero`, `appendix_edge_case2_nonzero` | Repaired (see `## Formalization Notes`) |
| Theorem 1: binary upper bound (`neurips_2025.tex:976-981`, `thm:converse_upperbound_binary`) | `maxBinaryDetectionGap_le`, `maxBinaryDetectionGap_half_le`, `thm1_and_prop1_counterexample_gt` | Exact at $\lambda = 1/2$; repaired for $\lambda > 1/2$ (see `## Formalization Notes`) |
| Definition 2: Simplex code (`neurips_2025.tex:993-1004`, `simplex`) | `simplexCodeScore`, `simplexScoreFin`, `hammingDist_simplexCodeScore`, `hammingDist_simplexCodeScore_div_card` | Formalized |
| Theorem 2: SimplexWater optimality (`neurips_2025.tex:1010-1020`, `ach`) | `worstCaseDetectionGap_simplexCodeScore`, `balancedSimplexScore`, `worstCaseDetectionGap_balancedSimplexScore`, `maxBinaryDetectionGap_balancedSimplex_eq`, `thm2_simplexWater_strictly_suboptimal` | Repaired via balanced doubling (see `## Formalization Notes`) |
| Binary tilting (`neurips_2025.tex:1026-1028`, `eq:tilt_binary`) | `binaryTilt`, `normalizedBinaryTilt`, `binaryTilt_expectation_ge` | Formalized |
| $Q$-ary Simplex code (`appendix.tex:1464-1483`, `apdx:qary`) | `qarySimplexScore`, `qarySimplexScore_mem_simplexCode`, `hammingDist_qarySimplexScore` | Formalized |
| Kantorovich duality & Salinetti–Wets epi-convergence (`appendix.tex:447-530`, `lemma:epi-convergence`) | `kantorovich_duality_compact`, `exists_primal_dual_optimal`, `argmax_support_of_optimal_primal_dual`, `tendstoGamma_of_tendsto_of_isEquiLowerSemicontinuous` | Formalized |
| Dual minimizer convergence (`appendix.tex:534-615`, `thm:minimizer_convergence`) | `equicoercive_empiricalDualObj`, `tendsto_primalOTValue_ae`, `tendsto_minimizer_of_unique_ae` | Formalized |
| Theorem 3: Gumbel watermark as OT (`neurips_2025.tex:1249-1257`, `thm:gumbel_as_ot`) | `hasLaw_max_sub_gumbel`, `gumbel_unique_minimizer`, `gumbelMax_prob_eq_softmax`, `thm_gumbel_as_ot`, `gumbel_as_ot_coupling_tendsto_ae` | Formalized |
| Two-token optimal coupling lemma (`appendix.tex:739-789`) | `twoTokenOptCoupling`, `detectionGapAt_spike_eq_sorted_sum`, `detectionGapAt_spike_eq_iInf_cvar` | Formalized |
| Theorem 4: HeavyWater asymptotic detection gap (`neurips_2025.tex:1271-1277`, `thm:detection-lb-informal`, `thm:detection_gap_asymptotic`) | `iInf_cvar_eq_quantile_tail_integral`, `tendsto_twoToken_detectionGap_ae`, `tendsto_worstCaseDetectionGap_ae`, `tendsto_worstCaseDetectionGap_ae_of_iid` | Formalized |
| Heavier-tail monotonicity (`appendix.tex:893-914`) | `quantileTailIntegral_mono_of_tail_le`, `tail_order_iff_quantile_order`, `appendix_tail_order_sign_counterexample`, `appendix_tail_order_sign_eventually_counterexample` | Amended sign (see `## Formalization Notes`) |
| Remark 1: non-asymptotic finite-$k$ detection gap (`appendix.tex:919-953`, `thm:detection-lb`) | `detectionGapAt_spike_ge_quantile_sum_of_ks_bound`, `measureReal_mean_diff_ge_le`, `nonasymptotic_twoToken_detectionGap_bound`, `nonasymptotic_twoToken_detectionGap_bound_sharp`, `nonasymptotic_worstCaseDetectionGap_bound` | Formalized |
