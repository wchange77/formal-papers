# Minimum Distortion Quantization with Specified Output Distribution (`arXiv:2606.10458v1`)

Lean 4 formalization of Aolin Xu, *Minimum Distortion Quantization with Specified Output
Distribution* (`arXiv:2606.10458v1`, `quantization.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on minor domain and hypothesis clarifications made when translating Aolin Xu,
*Minimum Distortion Quantization with Specified Output Distribution* (`arXiv:2606.10458v1`,
`quantization.tex`), into Lean 4.

1. **CDF and quantile inverse domain (`Section III.A`, `quantization.tex`, lines 182–185 and 235)**:
   The text describes $(F_W, Q_W)$ as a pair of bijections between $\mathbb{R}$ and $[0, 1]$. For
   an $\mathbb{R}$-valued continuous random variable $W$, $F_W$ maps $\mathbb{R}$ into $(0, 1)$
   when the support is unbounded (such as a Gaussian law on $\mathbb{R}$), and is constant outside
   $[a, b]$ when $W$ is supported on a bounded interval $[a, b]$ (such as the uniform law in
   Section IV.B, where $Q_W((0, 1)) = (a, b)$). In the formalization, $F_W$ is `ProbabilityTheory.cdf μ`
   and $Q_W$ is `MeasureTheory.Measure.quantile μ` on $(0, 1)$, satisfying $F_W(Q_W(u)) = u$ for
   all $u \in (0, 1)$ (`Measure.cdf_quantile_of_noAtoms`) and $Q_W(F_W(w)) = w$ $P_W$-a.e.
   (`Measure.quantile_cdf_ae`), which suffices for Lemma 1 and Theorem 1.

2. **Positivity of target probabilities in conditional-mean ordering (`Lemmas 2 and 4`, `quantization.tex`, lines 306–377 and 432–434)**:
   The definitions $m_i = p_i^{-1} \int_{\mathsf{S}_i} Q_W(u) \, \mathrm{d}u$ divide by $p_i$,
   implicitly assuming $p_i > 0$ for each output symbol $i \in \{1, \dots, k\}$. If some
   $p_{\sigma(i)} = 0$ with $m^*_{\sigma(i)}$ defaulted to $0$ while neighboring positive-mass
   intervals have negative conditional means, the ordering $m^*_{\sigma(1)} \le \dots \le m^*_{\sigma(k)}$
   need not hold. The formalization states Lemmas 2 and 4 and Theorem 1 with the explicit hypothesis
   `∀ i, 0 < (p i).toReal`.

3. **Equal conditional means in the weighted Karamata proof (`Lemma 3`, `quantization.tex`, line 410)**:
   The proof defines $c_i \triangleq (\varphi(m_i) - \varphi(m^*_i)) / (m_i - m^*_i)$, which is
   undefined when $m_i = m^*_i$. The formalization defines $c_i$ using the chord slope when
   $m_i \ne m^*_i$ and a monotone left subgradient of the convex function $\varphi$ when
   $m_i = m^*_i$, preserving $c_i \le c_{i+1}$ and $\varphi(m_i) - \varphi(m^*_i) = c_i (m_i - m^*_i)$
   for all indices.

## Source & Attribution

- **Title**: *Minimum Distortion Quantization with Specified Output Distribution*
- **Author(s)**: Aolin Xu
- **Copyright**: Copyright © 2026 Aolin Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.10458 (`arXiv:2606.10458v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Given a continuous real-valued random variable $W$ with law $P_W$, cumulative distribution function
$F_W$, quantile function $Q_W$, and finite second moment $\mathbb{E}[W^2] < \infty$, together with
a target discrete probability distribution $P_X = (p_1, \dots, p_k)$ on a $k$-point alphabet
`Fin k`, the paper minimizes $\mathrm{mmse}(W \mid f(W))$ over all measurable quantizers
$f : \mathbb{R} \to \mathrm{Fin}\, k$ satisfying $f(W) \sim P_X$.

This formalization covers all mathematical definitions, lemmas, the main optimality theorem, and
analytical examples/applications in Sections II–IV of `arXiv:2606.10458v1` under standard Lean
axioms:

- **Section II (`Defs.lean`, `ProblemConversion.lean`)**: MMSE definition (`mmse`, `lawMmse`),
  invariance of MMSE under bijections of the output alphabet (`mmse_comp_equiv`), and the
  orthogonal decomposition $\mathrm{mmse}(W \mid X) = \mathbb{E}[W^2] - \mathbb{E}[\mathbb{E}[W \mid X]^2]$
  (`mmse_eq_secondMoment_sub`, `lawMmse_eq_secondMoment_sub`).
- **Section III.A (`Defs.lean`, `ProblemConversion.lean`)**: Probability integral transform and
  inverse transform sampling reduction (`Lemma 1`) converting
  quantizer design into optimization of $\sum_i p_i m_i^2$ over admissible unit-interval
  partitions (`sSup_lawCondMeanSq_eq_sSup_partitionObjective`, `quantizerOfPartition_isMin_lawMmse`).
- **Section III.B (`Majorization.lean`)**: Contiguous interval majorization (`Lemma 2`, `contiguousPartition_prefixSum_le`, `contiguousPartition_totalSum_eq`),
  Fuchs's weighted Karamata inequality for arbitrary real weights and convex functions (`Lemma 3`, `weighted_karamata`, plus the unweighted specialization `unweighted_karamata`),
  and in-category optimality (`Lemma 4`,
  `contiguousPartition_isMax_in_category`).
- **Theorem 1 (`MainTheorem.lean`)**: Existence of an optimal permutation $\sigma^* \in S_k$ and
  global MMSE optimality of $f^*(w) = \sigma^*(F_{\sigma^{*-1}(X)}^{-1}(F_W(w)))$
  (`exists_optimal_perm_and_quantizer`, `exists_optimal_quantizer_rv`), together with a bridge to
  `MeasureTheory.Measure.quantile` (`discreteInvCdf_eq_quantile_of_strict_Ioo`) and an
  intended-domain instantiation on the standard Gaussian law with $k = 4$ and
  $P_X = (0.1, 0.2, 0.3, 0.4)$ (`exists_optimal_quantizer_standard_gaussian_fin4`).
- **Section IV.A–IV.D (`Examples.lean`)**:
  - *Section IV.A (Gaussian input)*: $Q_{\mathcal{N}(\mu, s^2)}(u) = \mu + s\Phi^{-1}(u)$
    (`gaussianReal_quantile_eq`) and $\int_a^b Q_{\mathcal{N}(\mu, s^2)}(u)\,\mathrm{d}u =
    \mu(b-a) + s(\varphi(\Phi^{-1}(a)) - \varphi(\Phi^{-1}(b)))$ (`setIntegral_gaussianReal_quantile`).
  - *Section IV.B (Uniform input)*: exact permutation-invariant MMSE
    $\frac{(b-a)^2}{12}\sum_{i=1}^k p_i^3 \ge \frac{(b-a)^2}{12k^2}$
    (`uniformMeasure_contiguousPartition_mmse_eq`, `uniformMeasure_mmse_ge_uniform`,
    `uniformMeasure_mmse_uniformFintype_eq`).
  - *Section IV.C (Uniform output)*: permutation invariance (`uniformFintype_partitionObjective_perm_invariant`),
    maximum output entropy $H(X) = \log k$ (`uniformFintype_shannonEntropyRVReal_eq_log`),
    mutual information identity $I(W; X) = H(X) - H(X \mid W) = H(X) = \log k$
    (`deterministic_quantizer_mutualInfoRV_eq_shannonEntropyRVReal`,
    `uniformFintype_quantizer_maximizes_mutualInfoRV`), and simultaneous MMSE minimization among all
    mutual-information-maximizing deterministic quantizers
    (`uniformFintype_optimalQuantizer_min_mmse_among_max_mutualInfoRV`).
  - *Section IV.D (Explicit control of output entropy)*: $H(f(W)) = H(p)$
    (`quantizer_shannonEntropyRVReal_eq_pmfShannonEntropyReal`).

Numerical threshold approximations in Section IV.A (`(-1.2816, -0.2533, 0.8416)` and MMSE
`0.1236`) and qualitative application discussions in Sections IV.E–V are not formalized.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_10458.lean` | Root re-export module |
| `Papers/arxiv_2606_10458/Defs.lean` | `mmse`, `lawMmse`, `condMean`, `IsAdmissiblePartition`, `contiguousPartition`, `discreteInvCdf`, `optimalQuantizer` |
| `Papers/arxiv_2606_10458/ProblemConversion.lean` | Orthogonal MSE decomposition (Eq. 4) and Lemma 1 (`lm:convert_f_S`) |
| `Papers/arxiv_2606_10458/Majorization.lean` | Lemma 2 (`lm:major`), Lemma 3 (`lm:wkata`), and Lemma 4 (`lm:in-catagory`) |
| `Papers/arxiv_2606_10458/MainTheorem.lean` | Theorem 1 (`th:main`), discrete quantile bridge, and Gaussian non-vacuity check |
| `Papers/arxiv_2606_10458/Examples.lean` | Section IV.A–IV.D analytical formulas, uniform bounds, and entropy/mutual-information results |
| `## Formalization Notes` | Formalization notes on minor hypothesis/domain clarifications in `arXiv:2606.10458v1` |
