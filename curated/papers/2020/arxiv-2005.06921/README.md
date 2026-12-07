# Performance Analysis of Streaming Codes over the Gilbert–Elliott Channel (`arXiv:2005.06921v1`)

Lean 4 formalization of every compiled definition, analytical expression, bound, and concrete guarantee in:

- Myna Vajha, Vinayak Ramkumar, Mayank Jhamtani, and P. Vijay Kumar, *On the Performance Analysis of Streaming Codes over the Gilbert-Elliott Channel*, `arXiv:2005.06921v1` (compiled TeX source: `GE_rev_v11_full.tex`, up to `\end{document}` at line 787).

## Source & Attribution

- **Title**: *On the Performance Analysis of Streaming Codes over the Gilbert-Elliott Channel*
- **Author(s)**: Myna Vajha, Vinayak Ramkumar, Mayank Jhamtani, P. Vijay Kumar
- **Copyright**: Copyright © 2020 Myna Vajha, Vinayak Ramkumar, Mayank Jhamtani, P. Vijay Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2005.06921 (`arXiv:2005.06921v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Discrepancy & repair**: Equation (14) (`GE_rev_v11_full.tex:690-692`) omits the first-erasure constraint $e_i = 1$ in $L_{B,i}$, making distinct blocks $L_{B,i_1}$ and $L_{B,i_2}$ non-disjoint (proved by `Papers.arxiv_2005_06921.not_disjoint_lBISet_example`). Restoring $e_i = 1$ (`lBISetRepaired`, `lHatSetRepaired`) restores mutual disjointness and yields a strictly tighter lower bound (`esc_improved_lower_bound_repaired`), while both the literal and repaired bounds are formally proved. See [Formalization Notes](#formalization-notes).
- **Empirical plots & prose conclusion**: Empirical simulation plots (`Fig. 5` / `Rand_Burst_c1.pdf` and `Fig. 6` / `Rate_streaming_MDS_c1.pdf`) and the prose-only open problem in Section 6 (`sec:concl`, extending the bounds to diagonal embedding while accounting for error propagation) carry no theorem obligations; the analytical parameter tuple `(a = 3, b = 6, τ = 10, n = 14)` from Fig. 5 and concrete `(1, 2, 2, 4)` threshold guarantees are formally instantiated in `ESCLowerBound.lean`.

## Module Architecture

| Module | Lines | Mathematical Content |
| :--- | ---: | :--- |
| `PaperLib.InformationTheory.ChannelCapacity.GilbertElliott` | 1,305 | Paper-independent 2-state Gilbert–Elliott erasure channel (`InformationTheory.GilbertElliottChannel`), step/transition matrices ($\Psi, \Gamma, \Psi_0, \Psi_1$), stationary vector $\Pi$, product-form cylinder probabilities, and `exampleGilbertElliottChannel` |
| `Papers.arxiv_2005_06921.Defs` | 552 | Window weight $w(e_i^j)$, window span $\mathrm{span}(e_i^j)$, admissible erasure patterns `aepSet` bridged to `InformationTheory.IsDCSWWindowPattern`, `blockErasureProb`, and `escBlockErasureProb` |
| `Papers.arxiv_2005_06921.Embedding` | 719 | Embedded scalar codes (`IsEmbeddedScalarCode` $\leftrightarrow$ `IsScalarStreamingRecoverable`), horizontal embedding (`horizontalEmbedBlock`, `horizontalEmbedStream`, BEP equality), and diagonal embedding PEP union bound (`\eqref{eq:aep_bound}`) |
| `Papers.arxiv_2005_06921.StateCounts` | 589 | State occupation counts, $g_B(n, r, \pi)$, $b_B(n, r, \pi)$, $g(n, k, \pi)$, $b(n, k, \pi)$, $P(n, k)$, recurrences, and stationary process-law identifications |
| `Papers.arxiv_2005_06921.ErasureCountFormula` | 380 | Closed-form binomial expansion (`\eqref{eq:gbnk}`) for $g(n, k, \pi)$, $b(n, k, \pi)$, and $P(n, k)$ |
| `Papers.arxiv_2005_06921.GeneratingFunctions` | 589 | Bivariate generating functions $G_B(L, Z)$, $B_B(L, Z)$, denominator inversion (`\eqref{eq:genfn}`), matrix extraction (`\eqref{eq:gbfromm}`), and binomial formula for $m(n, r)$ (`\eqref{eq:mnr}`) |
| `Papers.arxiv_2005_06921.WindowProbabilities` | 426 | $2 \times 2$ window-count matrix $Q(m, k)$ and partitioned window-weight probability factorization |
| `Papers.arxiv_2005_06921.BlockCodeBounds` | 983 | Random-erasure MDS code BEP (`\eqref{eq:prand}`), burst-erasure code BEP (`\eqref{eq:burstpart0}`–`\eqref{eq:pburst}`), Yee–Weldon $\Psi^i$ formula, random-or-burst BEP (`\eqref{eq:randburst}`, `\eqref{eq:paintb}`), boundary identities, and cyclic-code upper bound |
| `Papers.arxiv_2005_06921.ESCUpperBound` | 748 | Simple ESC bounds, tractable AEP subset $\hat{U}$ (`\eqref{eq:subsetburstrandom}`), pairwise disjointness, window-matrix expressions, and improved upper bound |
| `Papers.arxiv_2005_06921.ESCLowerBound` | 842 | Tractable AEP superset $\hat{L}$ (`\eqref{eq:supersetburstrandom}`), `L_{B,i}` non-disjointness counterexample and repaired $\hat{L}_{\mathrm{rep}}$, improved lower bound, 6-term BEP sandwich, `(a, b)` threshold guarantees for DE & HE, and concrete non-vacuity witnesses |
| `Papers.arxiv_2005_06921` | 35 | Root umbrella re-exporting all 9 paper modules |

## Source Correspondence

| Source Reference (`GE_rev_v11_full.tex`) | Primary Lean Declaration(s) |
| :--- | :--- |
| Sec. 1 (`Notation`, lines 195–196) | `windowWeight`, `patternWeight`, `windowSpan`, `patternSpan` (`Defs`) |
| Sec. 2.1 (`GE Channel`, Fig. 1 `fig:GE`, lines 200–210) | `InformationTheory.GilbertElliottChannel` (`PaperLib/.../GilbertElliott`) |
| Sec. 2.2 (`Streaming Code Construction`, lines 212–221) | `IsEmbeddedScalarCode`, `isAEP`, `aepSet`, `isAEP_iff_forall_isDCSWWindowPattern`, `isEmbeddedScalarCode_iff_forall_isAEP_blockDelayRecoverable`, `isEmbeddedScalarCode_iff_isScalarStreamingRecoverable` (`Defs`, `Embedding`) |
| Sec. 2.3 (`BEP` & `HE`, Fig. 2 `fig:de`/`fig:he`, lines 228–249) | `blockErasureProb`, `escBlockErasureProb`, `horizontalEmbedBlock`, `horizontalEmbedStream`, `bep_horizontalEmbedBlock_le_escBlockErasureProb`, `bep_horizontalEmbedBlock_eq_escBlockErasureProb` (`Defs`, `Embedding`) |
| Sec. 2.3 (`DE PEP`, `\eqref{eq:aep_bound}`, Fig. 3 `fig:de_pep`, lines 250–274) | `dePacketRecoveryFailureEvent`, `diagonalEmbed_recover_of_notMem_dePacketRecoveryFailureEvent`, `diagonalEmbed_pep_le_mul_escBlockErasureProb`, `diagonalEmbed_actualPEP_le_mul_escBlockErasureProb` (`Embedding`) |
| Sec. 3.1 (`\eqref{eq:gbnk}`, lines 285–306) | `goodBadCountProb`, `badBadCountProb`, `goodErasureCountProb`, `badErasureCountProb`, `erasureCountProb`, `goodErasureCountProb_eq_sum`, `badErasureCountProb_eq_sum`, `erasureCountProb_eq_sum` (`StateCounts`, `ErasureCountFormula`) |
| Sec. 3.1 (`\eqref{eq:genfn}`, `\eqref{eq:gbfromm}`, `\eqref{eq:mnr}`, Fig. 4 `fig:genfunc`, lines 312–363) | `goodBadGenFun`, `badBadGenFun`, `goodBadGenFun_badBadGenFun_eq`, `mCoeff`, `goodBadCountProb_eq_mCoeff`, `badBadCountProb_eq_mCoeff`, `mCoeff_eq_sum` (`GeneratingFunctions`) |
| Sec. 3.2 (, lines 366–439) | `windowErasureCountMat`, `prob_forall_windowWeight_eq_prod`, `prob_forall_windowWeight_mem_eq_prod`, `prob_singleton_from_window_lemma` (`WindowProbabilities`) |
| Sec. 4.1 (`\eqref{eq:prand}`, lines 464–469) | `randErasureSet`, `randBlockErasureProb`, `randBlockErasureProb_eq_sum`, `bep_mdsCode_eq_randBlockErasureProb` (`BlockCodeBounds`) |
| Sec. 4.2 (`\eqref{eq:burstpart0}`–`\eqref{eq:pburst}`, , lines 470–500) | `burstErasureSet`, `burstBlockErasureProb`, `burstStartProb_eq_stepMatrix_pow`, `burstStartProb_eq_windowMat`, `burstBlockErasureProb_eq`, `bep_le_burstBlockErasureProb_of_burstCorrecting`, `transMatrix_pow_eq_yeeWeldon` (`BlockCodeBounds`) |
| Sec. 4.3 (`\eqref{eq:randburst}`, `\eqref{eq:paintb}`, lines 501–534) | `randOrBurstSet`, `randBurstBlockErasureProb`, `randBurstBlockErasureProb_eq`, `randInterBurstStartProb_eq_windowMat`, `measureReal_rand_inter_burst_eq`, `randBurstBlockErasureProb_one_left`, `randBurstBlockErasureProb_self`, `bep_cyclicCode_le_randBurstBlockErasureProb` (`BlockCodeBounds`) |
| Sec. 5 (, lines 585–607) | `randOrBurstSet_subset_aepSet`, `aepSet_subset_preimage_randOrBurstSet`, `simple_esc_bounds` (`ESCUpperBound`) |
| Sec. 5 (`\eqref{eq:subsetburstrandom}`, , lines 609–659, 739) | `uBISet`, `uBSet`, `uAISet`, `uASet`, `uHatSet`, `escUpperBoundProb`, `disjoint_uBISet_of_ne`, `disjoint_uAISet_of_ne`, `disjoint_uASet_uBSet`, `escUpperBoundProb_eq_sum`, `measureReal_uBISet_eq_windowMat`, `measureReal_uAISet_eq_sum_windowMat`, `esc_improved_upper_bound` (`ESCUpperBound`) |
| Sec. 5 (`\eqref{eq:supersetburstrandom}`, , lines 684–739) | `l0Set`, `lAISet`, `lBISet`, `lBISetRepaired`, `lHatSet`, `lHatSetRepaired`, `not_disjoint_lBISet_example`, `strict_subset_lHatSetRepaired_lHatSet_example`, `escLowerBoundRepairedProb_eq_sum`, `measureReal_l0Set_eq`, `esc_improved_lower_bound`, `esc_improved_lower_bound_repaired`, `esc_bep_sandwich` (`ESCLowerBound`) |
| Sec. 5 (Parameter selection, lines 748–759, Fig. 5) | `esc_rate_bep_guarantee_of_upperBound_le`, `esc_he_bep_guarantee_of_upperBound_le`, `example_esc_fig5_witness`, `example_esc_oneTwoTwo_joint_witness` (`ESCLowerBound`) |

## Verification

```bash
lake build PaperLib.InformationTheory.ChannelCapacity.GilbertElliott
lake exe runLinter --no-build PaperLib.InformationTheory.ChannelCapacity.GilbertElliott
lake exe module-system 'Papers.arxiv_2005_06921' PaperLib.InformationTheory.ChannelCapacity.GilbertElliott
lake exe axioms --module 'Papers.arxiv_2005_06921'
lake exe axioms --module PaperLib.InformationTheory.ChannelCapacity.GilbertElliott
```

## Formalization Notes

This document records statement discrepancies discovered during the formalization of:

- Myna Vajha, Vinayak Ramkumar, Mayank Jhamtani, and P. Vijay Kumar, *On the Performance Analysis of Streaming Codes over the Gilbert-Elliott Channel*, `arXiv:2005.06921v1` (compiled source: `GE_rev_v11_full.tex`, up to `\end{document}` at line 787).

### 1. Non-disjointness of literal $L_{B,i}$ in Equation (14) (`GE_rev_v11_full.tex:690-692`)

### Statement discrepancy

In Section 5 (`\eqref{eq:supersetburstrandom}`, `GE_rev_v11_full.tex:690-692`), the superset $\hat{L} \triangleq L_0 \cup L_A \cup L_B$ defines (in 1-indexed notation with $b_m = \min\{b, \tau + 2 - i\}$):

$$L_{B, i} = \{ e_1^n \mid w(e_i^{i + b_m - 1}) > a,\; w(e_1^{i-1}) = w(e_{i+b_m}^{\tau+1}) = w(e_{i+b}^{\min\{i+\tau, n\}}) = 0 \},$$

for $1 \le i \le \tau + 1 - a$, and immediately asserts:

> "It can be verified that $L_0$, $L_A$, $L_B$ are mutually disjoint, any two sets $L_{B,i_1}$, $L_{B, i_2}$ are disjoint given that either $i_1 \ne i_2$ and any two sets $L_{A,i_1}$, $L_{A, i_2}$ are disjoint given that $i_1 \ne i_2$."

Unlike $L_{A, i}$ (which explicitly requires $e_i = 1$) and $U_{B, i, b'}$ (which explicitly requires $e_i = e_{i+b'-1} = 1$), the literal definition of $L_{B, i}$ (`Papers.arxiv_2005_06921.lBISet`) omits the requirement $e_i = 1$. As a result, distinct blocks $L_{B, i_1}$ and $L_{B, i_2}$ ($i_1 \ne i_2$) can overlap, even for valid non-degenerate `(a, b, \tau, n)` parameters satisfying $1 \le a < b \le \tau$ and $n = \tau + 1 + (b - a)$.

### Formal counterexample (under standard Lean axioms)

For $(a, b, \tau, n) = (1, 3, 4, 7)$, the binary erasure pattern $e = (0, 1, 1, 0, 0, 0, 0)$ satisfies the membership conditions of both $L_{B, 1}$ (0-indexed $i_0 = 0$) and $L_{B, 2}$ (0-indexed $i_0 = 1$):

- `Papers.arxiv_2005_06921.not_disjoint_lBISet_example` (`Papers/arxiv_2005_06921/ESCLowerBound.lean`): proves `¬ Disjoint (lBISet 7 1 3 4 0) (lBISet 7 1 3 4 1)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `![0, 1, 1, 0, 0, 0, 0]`.

### Repair and impact on Lemma 5.3

Adding the intended first-erasure condition $e_i = 1$ to $L_{B, i}$ yields the repaired block `Papers.arxiv_2005_06921.lBISetRepaired`, repaired union `Papers.arxiv_2005_06921.lBSetRepaired`, and repaired superset `Papers.arxiv_2005_06921.lHatSetRepaired`:

1. **Mutual disjointness restored**: `disjoint_lBISetRepaired_of_ne`, `disjoint_lAISet_of_ne`, `disjoint_l0Set_lASet`, `disjoint_l0Set_lBSetRepaired`, and `disjoint_lASet_lBSetRepaired` establish full pairwise disjointness across every component of $\hat{L}_{\mathrm{rep}}$, yielding the additive probability decomposition `escLowerBoundRepairedProb_eq_sum`.
2. **Tightened lower bound**: `strict_subset_lHatSetRepaired_lHatSet_example` shows that `![0, 1, 1, 0, 0, 1, 0]` belongs to $\hat{L} \setminus \hat{L}_{\mathrm{rep}}$ (and is not admissible in `aepSet 7 1 3 4`), so $\hat{L}_{\mathrm{rep}} \subsetneq \hat{L}$.
3. **Both bounds proved**: Both the literal Lemma 5.3 inequality (`esc_improved_lower_bound`) and the tightened repaired chain (`esc_improved_lower_bound_repaired` and `esc_bep_sandwich`, showing $P_{\mathrm{rand,burst}}(\tau + 1, a, b) \le P_{\mathrm{ESC}, \hat{L}}(n, a, b, \tau) \le P_{\mathrm{ESC}, \hat{L}_{\mathrm{rep}}}(n, a, b, \tau) \le P_{\mathrm{ESC}}(n, a, b, \tau)$) hold for all $\tau + 1 \le n \le \tau + b$.
