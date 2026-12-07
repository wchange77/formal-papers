# Iterate Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problem (`arXiv:2110.03045`)

Lean 4 formalization of the mathematical results in Felix G. Jones and Gideon Simpson,
*Iterate Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problem* (`arXiv:2110.03045v1`),
formalized in `namespace Papers.arxiv_2110_03045` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex`
of Felix G. Jones and Gideon Simpson, *Iterate Averaging, the Kalman Filter, and 3DVAR for Linear
Inverse Problem*, `arXiv:2110.03045v1` (`CC BY 4.0`).

1. **Theorem 1.10 (`t:kalmaniter`, line 456 & proof line 728) — Variance comparison for the
   iterate-averaged scalar Kalman filter**:
   - **Note**: Theorem 1.10 states that for all $n \ge 1$,
     $\mathrm{Var}(\bar{m}_n) \ge \mathrm{Var}(m_n)$. In the proof (line 728), the Cesàro average of
     the observation noise $\bar{\eta}_k = \frac{1}{k} \sum_{j=1}^k \eta_j$ was expanded without the
     $1/k$ factor. Retaining the $1/k$ factor yields
     $$\mathrm{Var}(\bar{m}_n) = \frac{\gamma^2}{n^2} \sum_{j=1}^n
       \left(\sum_{k=j}^n \frac{A \Sigma}{\alpha + k A^2 \Sigma}\right)^2,$$
     which can be strictly smaller than $\mathrm{Var}(m_n) = n \gamma^2 \left(\frac{A \Sigma}{\alpha + n A^2 \Sigma}\right)^2$.
   - **Counterexample**: At $A = \Sigma = \alpha = \gamma = 1$, $m_0 = u^\dagger = 0$, and $n = 2$
     under centered Gaussian white noise (`gaussianWhiteNoiseMeasure 1`),
     $$\mathrm{Var}(\bar{m}_2) = \frac{1}{4}\left[\left(\frac{1}{2} + \frac{1}{3}\right)^2 + \left(\frac{1}{3}\right)^2\right]
       = \frac{29}{144} < \frac{2}{9} = 2\left(\frac{1}{3}\right)^2 = \mathrm{Var}(m_2).$$
     This is formalized and proved in
     `Papers.arxiv_2110_03045.not_forall_scalarKalman_iterateAvg_variance_ge`
     (`Papers/arxiv_2110_03045/ScalarAnalysis.lean`).
   - **Formalized statement**: Using $\frac{A \Sigma}{\alpha + k A^2 \Sigma} \ge \frac{A \Sigma}{\alpha + n A^2 \Sigma}$
     for $1 \le k \le n$ and $\sum_{j=1}^n (n - j + 1)^2 = \frac{n(n+1)(2n+1)}{6}$, the sharp
     non-asymptotic lower bound
     $$\mathrm{Var}(\bar{m}_n) \ge \frac{(n + 1)(2n + 1)}{6 n^2} \mathrm{Var}(m_n)
       \ge \frac{1}{3} \mathrm{Var}(m_n)$$
     holds for all $n \ge 1$ and all $A \in \mathbb{R}$, $\Sigma, \alpha, \gamma > 0$, as proved in
     `Papers.arxiv_2110_03045.scalarKalman_iterateAvg_variance_ge_mul`
     (`Papers/arxiv_2110_03045/ScalarAnalysis.lean`).

2. **Theorem 1.8 (`t:batchminimax1`, line 411 & proof line 983) — Subcritical regime
   $1 + 2p < t(1 + 2\varepsilon)$ for the batch spectral cutoff estimator**:
   - **Note**: Theorem 1.8 states that at $\alpha_\star(n) = n^{-\frac{2p}{1 + 2p + 2\beta}}$,
     the batch spectral cutoff estimator achieves the mean-square error rate
     $O(n^{-\frac{t(1 + 2\varepsilon) + 2\beta}{1 + 2p + 2\beta}})$ whenever
     $1 + 2p \ne t(1 + 2\varepsilon)$. In the proof (line 983), when $1 + 2p < t(1 + 2\varepsilon)$,
     the exponent $2p - t(1 + 2\varepsilon)$ in the truncated variance sum
     $\sum_{i=0}^{M-1} (i + 1)^{2p - t(1 + 2\varepsilon)}$ is strictly less than $-1$, so the sum is
     bounded by the convergent series $\sum_{i=0}^\infty (i + 1)^{2p - t(1 + 2\varepsilon)} = O(1)$
     rather than growing as $O(\alpha^{-\frac{1 + 2p - t(1 + 2\varepsilon)}{2p}})$. Consequently, the
     variance term scales as $O(n^{-1})$ while the bias term scales as
     $O(n^{-\frac{t(1 + 2\varepsilon) + 2\beta}{1 + 2p + 2\beta}}) = o(n^{-1})$, giving the sharp
     overall rate $O(n^{-1})$.
   - **Formalized statement**: The corrected three-regime upper bound—$O(n^{-\frac{t(1 + 2\varepsilon) + 2\beta}{1 + 2p + 2\beta}})$
     for $1 + 2p > t(1 + 2\varepsilon)$, $O(n^{-1}(1 + \log n))$ for $1 + 2p = t(1 + 2\varepsilon)$,
     and $O(n^{-1})$ for $1 + 2p < t(1 + 2\varepsilon)$—is proved in
     `Papers.arxiv_2110_03045.AssumptionTwoPrime.batchSpectralCutoff_mse_le`
     (`Papers/arxiv_2110_03045/MinimaxRates.lean`).

3. **Lemma 2.8 (`l:avgident2`, Equation (2.4), line 580 & proof line 597) — Power of $\Sigma$ in the bias identity**:
   - **Note**: In the printed statement of Equation (2.4), the rightmost factor is written as
     $\Sigma^{1/2} v_0$, whereas the proof (line 597) and Proposition 4.1 (line 772) establish and
     use $\Sigma^{-1/2} v_0$.
   - **Formalized statement**: `Papers.arxiv_2110_03045.threeDVarBiasTerm_eq_qFilter`
     (`Papers/arxiv_2110_03045/FilterAlgebra.lean`) and
     `Papers.arxiv_2110_03045.AssumptionOne.threeDVarBiasTerm_eq`
     (`Papers/arxiv_2110_03045/General3DVAR.lean`) formalize the exact identity with
     $\Sigma^{-1/2} v_0$.

## Source & Attribution

- **Title**: *Iterate Averaging, the Kalman Filter, and 3DVAR for Linear Inverse Problem*
- **Author(s)**: Felix G. Jones, Gideon Simpson
- **Copyright**: Copyright © 2021 Felix G. Jones, Gideon Simpson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.03045 (`arXiv:2110.03045`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All definitions, lemmas, propositions, theorems, and corollaries in Sections 1--4 of
`main.tex` (`arXiv:2110.03045v1`) are formalized in
`namespace Papers.arxiv_2110_03045` on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`HilbertBasis`, `ContinuousLinearMap`, `HilbertBasis.MemHilbertScale`,
`HilbertBasis.hilbertScaleNorm`, `HilbertBasis.diagonalCLM`, `IsCompactOperator`,
`ProbabilityTheory.IsWhiteNoise`, `MeasureTheory.Lp`). Two substantive discrepancies in the compiled
preprint—the missing $1/k$ factor in Theorem 1.10 (`t:kalmaniter`) and the
$1 + 2p < t(1 + 2\varepsilon)$ exponent in Theorem 1.8 (`t:batchminimax1`)—along with the minor
power typo in Lemma 2.8 (`l:avgident2`, Equation (2.4)) are documented with adjusted
formulations in `## Formalization Notes`.
Section 5 consists solely of numerical simulation plots and contains no mathematical theorems.

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 2, Lemmas 2.1--2.2 | `Papers/arxiv_2110_03045/SpectralCalculus.lean` | `rFilter`, `qFilter`, `rpow_mul_rFilter_le_of_le`, `rpow_mul_rFilter_le_of_gt`, `rpow_mul_qFilter_le_of_le_one`, `rpow_mul_qFilter_le_of_one_lt`, `rpow_mul_qFilter_le_rpow_sub_one`, `spectralCutoff` |
| Section 2, Lemmas 2.4, 2.5, 2.8, Corollary 2.6 | `Papers/arxiv_2110_03045/FilterAlgebra.lean` | `iterateAvg`, `kalmanCovOp`, `kalmanGainOp`, `kalmanMeanOp`, `kalmanCovOp_precision_eq`, `kalmanGainOp_eq_inv_mul_adjoint`, `kalmanMeanOp_eq`, `scalarKalmanCov_eq`, `scalarKalmanGain_eq`, `scalarKalmanMean_eq`, `iterateAvg_threeDVarSeq_eq`, `iterateAvg_threeDVarErrorSeq_eq`, `threeDVarBiasTerm_eq_qFilter`, `threeDVarVarTerm_eq_qFilter` |
| Sections 1 & 3, Theorems 1.5, 1.10, 3.1, Propositions 3.2--3.3 | `Papers/arxiv_2110_03045/ScalarAnalysis.lean` | `gaussianWhiteNoiseMeasure`, `isWhiteNoise_gaussianWhiteNoiseMeasure`, `scalarThreeDVar_mse_succ`, `scalarThreeDVar_mse_ge`, `scalarThreeDVar_bias_sq_le`, `scalarThreeDVar_var_mse_le`, `scalarThreeDVar_iterateAvg_mse_le`, `scalarKalman_iterateAvg_bias_ge`, `not_forall_scalarKalman_iterateAvg_variance_ge`, `scalarKalman_iterateAvg_variance_ge_mul` |
| Section 2, Operator Calculus & Cylindrical White Noise | `Papers/arxiv_2110_03045/OperatorCalculus.lean` | `rFilterOp`, `qFilterOp`, `rpowOp`, `opNorm_rpowOp_comp_qFilterOp_le`, `IsCylindricalWhiteNoise`, `cylindricalGaussianMeasure`, `isCylindricalWhiteNoise_cylindricalGaussianMeasure`, `whiteNoiseApply`, `integral_norm_sq_sum_whiteNoiseApply` |
| Section 2, Proposition 2.3 (Löwner--Heinz) | `Papers/arxiv_2110_03045/LownerHeinz.lean` | `tendsto_tsum_of_nonneg_dominated`, `lowner_heinz_diagonal_pos` |
| Section 2, Proposition 2.3 | `Papers/arxiv_2110_03045/HilbertScaleEquiv.lean` | `pos_of_hilbertScale_one_equiv`, `hilbertScale_equiv_of_one` |
| Section 4.1, Assumption 1, Lemma 2.8, Proposition 4.1 | `Papers/arxiv_2110_03045/General3DVAR.lean` | `AssumptionOne`, `AssumptionOne.threeDVarGain`, `AssumptionOne.threeDVarBiasTerm_eq`, `AssumptionOne.threeDVarVarTerm_eq`, `AssumptionOne.exists_auxBias_sol`, `AssumptionOne.general3DVar_bias_norm_sq_le` |
| Section 4.1, Proposition 4.2, Theorem 1.6 | `Papers/arxiv_2110_03045/General3DVARConvergence.lean` | `AssumptionOne.threeDVarVarTermCyl`, `AssumptionOne.iterateAvgThreeDVarErrorCyl`, `AssumptionOne.general3DVar_var_mse_le`, `AssumptionOne.general3DVar_mse_le` |
| Section 4.2, Assumption $2'$, Propositions 4.4--4.5, Theorem 1.7 | `Papers/arxiv_2110_03045/SimultaneousDiag.lean` | `AssumptionTwoPrime`, `AssumptionTwoPrime.diag3DVar_bias_norm_sq_le`, `AssumptionTwoPrime.diag3DVar_var_mse_le`, `AssumptionTwoPrime.diag3DVar_mse_le` |
| Section 4.3, Theorem 1.8, Corollary 1.9 | `Papers/arxiv_2110_03045/MinimaxRates.lean` | `AssumptionTwoPrime.batchSpectralCutoffEst`, `AssumptionTwoPrime.batchSpectralCutoffVarCyl`, `AssumptionTwoPrime.batchSpectralCutoffErrorCyl`, `AssumptionTwoPrime.batchSpectralCutoff_mse_le`, `AssumptionTwoPrime.minimaxDiag3DVar_regime1`, `AssumptionTwoPrime.minimaxDiag3DVar_regime2` |
| Root Barrel | `Papers/arxiv_2110_03045.lean` | Re-exports all 10 submodules |
