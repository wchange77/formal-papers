# Generalized Simple Regenerating Codes (`arXiv:2309.01963v1`)

## Formalization Notes

The notes below record mathematical statements or proof steps in Zhengyi Jiang, Hao Shi, Zhongyi Huang, Bo Bai, Gong Zhang, and Hanxu Hou, *"Generalized Simple Regenerating Codes: Trading Sub-packetization and Fault Tolerance"* (`arXiv:2309.01963v1`, `GSRC.tex`), that do not hold as stated under the paper's standing assumptions, together with machine-checked counterexamples and adjusted formulations.

---

### 1. Section 2.1, Eq. (2) (`\label{eq:mds2}`, line 241): MDS Property of the `(m + a, m)` Diagonal-Parity Code for `a ≥ 3`

- **Compiled location**: `GSRC.tex`, Section 2.1, line 241 (immediately after Eq. (2)):
  > *"Without loss of generality, suppose that the $m+a$ symbols in Eq. (2) are a codeword of $(m+a,m,1)$ MDS codes and we can retrieve all the symbols from any $m$ out of the $m+a$ symbols."*
- **Issue**: Under the paper's standing assumptions (`q > n ≥ m + a` and `α` a primitive element of `𝔽_q`, line 225), the systematic `(m + a, m)` linear code `eq2Code α m a` defined by Eq. (2) is always MDS for `a = 1` (`isMDS_eq2Code_one`) and for `a = 2` (`isMDS_eq2Code_two`), **but is not automatically MDS when `a ≥ 3`**, even when Theorem 11's high-rate condition `k + r > (r + a) * max(m, a - 1)` holds. In particular, Theorem 11 (`\label{th11}`, line 400) requires the MDS property of Eq. (2) (assumed in line 241) as an explicit hypothesis when `a ≥ 3`.
- **Machine-checked counterexamples** (`Papers/arxiv_2309_01963/GeneralFaultTolerance.lean`):
  1. `erratum_eq2_not_mds_zmod11`: over `𝔽_{11} = ZMod 11` with primitive element `α = 2` (`11 > 10 = n ≥ m + a` for `n = 10, k = 9, m = 6, a = 4`), `2^(2 * 5) = 2^10 = 1` in `ZMod 11`, so the `2 × 2` submatrix of `eq2ParityMatrix (2 : ZMod 11) 6 4` on parity rows `{0, 2}` and data columns `{0, 5}` is singular, yielding a nonzero codeword of Hamming weight `4 < 4 + 1 = 5`: `¬ IsMDS (eq2Code (2 : ZMod 11) 6 4)`.
  2. `erratum_eq2_not_mds_zmod29`: over `𝔽_{29} = ZMod 29` with primitive element `α = 19` (`29 > 21 = n ≥ m + a` for `n = 21, k = 20, m = 4, a = 4`), the high-rate condition `k + r = 21 > 20 = (1 + 4) * max(4, 3)` holds, yet `eq2Code (19 : ZMod 29) 4 4` contains the nonzero weight-`4` codeword `![3, 22, 0, 4, 0, 17, 0, 0]`, so `¬ IsMDS (eq2Code (19 : ZMod 29) 4 4)`.
- **Formalization**: Explicitly include `IsMDS (eq2Code α m a)` (which holds unconditionally for `a = 1, 2` and for suitable choices of `(q, α)` when `a ≥ 3`) in `theorem11`.

---

### 2. Appendix 1 (`\label{app.1}`, line 815): Omitted Alternating Cofactor Signs in `det(Q_j)`

- **Compiled location**: `GSRC.tex`, Appendix 1, line 815:
  > `$$\det(Q_j) = \dots = \sum_{u=1}^{r+1}\Big(\alpha^{(j-1)\langle l_u + \hat{t}_1 - \hat{t}_2\rangle} \prod_{\forall 1 \le s < v \le r+1,\, s \ne t,\, v \ne t} (\alpha^{l_s} - \alpha^{l_v})\Big).$$`
- **Issue**: Aside from the index typo `t` for `u` in the product bounds, the Laplace expansion along the last row of the `(r + 1) × (r + 1)` Vandermonde-extended matrix omits the alternating cofactor sign `(-1)^(r + 1 + u)` (1-based; `(-1)^(r + u)` 0-based), as well as the global sign `(-1)^(r + 1)` from moving row `r + 1` in `Q_j` to row `2r + 1` (`det_caseIQj_eq_neg_det_stacked`). While this sign omission does not affect the non-vanishing criterion `det(Q_j) ≠ 0` (line 817), the stated algebraic identity in line 815 is false whenever `r ≥ 1`.
- **Machine-checked counterexample & repair** (`Papers/arxiv_2309_01963/MultiSymbolRepair.lean`):
  - `l815_unsigned_sum_ne_det_counterexample`: over `ZMod 5` with primitive element `α = 2`, `n = 4, r = 2, l = ![0, 1, 2], l' = ![3, 0, 1]`, and `j = 1`, the true determinant is `0` while the unsigned sum in line 815 evaluates to `4 ≠ 0`.
  - `det_caseI_vandermonde_eq` proves the exact cofactor expansion with `(-1)^(r + u)` signs, and `isCorrectableErasure_caseI_iff_exists_det_ne_zero` proves the Case I recoverability equivalence `∃ j : Fin r, (caseIQj ... j).det ≠ 0`.

---

### 3. Appendix 2 (`\label{app.2}`, line 831): Surviving Parity Symbol Count in the `m ≤ a` Converse Argument

- **Compiled location**: `GSRC.tex`, Appendix 2, line 831:
  > *"However, the number of surviving coded symbols which are linear combinations of some of the erased $(a+1)m - \frac{m(m+1)}{2}$ data symbols is $\sum_{i=a+1}^{a+m}(2a - i) = am - \frac{m(m+1)}{2}$, which is strictly less than the number of the remaining erased data symbols."*
- **Issue**: When `m ≤ a`, the surviving nodes `i ≥ a + 1` that have parity symbols involving the erased data symbols `{x_{u, t} : 0 ≤ u ≤ a, 0 ≤ t ≤ m - 1}` actually extend up to `i = 2a - 1` (since `p_{i, s}` involves `x_{i - t - 1 - s, t}` with `t + 1 + s ≤ m + a - 1 ≤ 2a - 1`), so the count of such surviving parity symbols is `∑_{i=a+1}^{2a-1} (2a - i) = a(a - 1)/2`, not `am - m(m + 1)/2`. For `m = 1` and `a = 4` (with `k > 4`), there are `6` such surviving parity symbols (`p_{5,1}, p_{5,2}, p_{6,2}, p_{5,3}, p_{6,3}, p_{7,3}`) for only `4` remaining erased data symbols (`6 > 4`).
- **Machine-checked counterexample & repair** (`Papers/arxiv_2309_01963/GeneralFaultTolerance.lean`):
  - `erratum_app2_converse_count_lt_false`: proves `∑ i ∈ Finset.Icc (a + 1) (2 * a - 1), (2 * a - i) = 6 > 4 = (a + 1) * m - m * (m + 1) / 2` for `m = 1, a = 4`.
  - `first_add_last_erasure_not_correctable`: proves the converse conclusion directly for all `1 ≤ m`, `1 ≤ a`, `a < k < n`, `m + a ≤ n` by exhibiting the nonzero codeword with `x_{0, 0} = 1` and all other data symbols `0`, which vanishes identically on all surviving nodes `{a + 1, ..., k - 1}`.

## Source & Attribution

- **Title**: *Generalized Simple Regenerating Codes: Trading Sub-packetization and Fault Tolerance*
- **Author(s)**: Zhengyi Jiang, Hao Shi, Zhongyi Huang, Bo Bai, Gong Zhang, Hanxu Hou
- **Copyright**: Copyright © 2023 Zhengyi Jiang, Hao Shi, Zhongyi Huang, Bo Bai, Gong Zhang, Hanxu Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.01963 (`arXiv:2309.01963v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of every mathematical definition, construction, theorem, proposition, corollary, and proof in `GSRC.tex` (`arXiv:2309.01963v1`), built on canonical array-code, linear-code, MDS, Reed–Solomon, puncturing, and locally repairable code carriers from `Mathlib`, `TauCeti`, and `PaperLib` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2309_01963` and are re-exported by [`Papers/arxiv_2309_01963.lean`](Papers/arxiv_2309_01963/).

## Module Map

| Module | Source Section (`GSRC.tex`) | Main Formalized Results |
|:--- |:--- |:--- |
| [`Construction.lean`](Papers/arxiv_2309_01963/Construction.lean) | Section 2.1 | Cyclic node shifts (`gsrcShiftFwd`, `gsrcShiftBack`), row parity symbols Eq. (1) (`gsrcParitySymbol`), `(n, k, m, a)`-GSRC array code (`gsrcArrayCode`) and symbol-level linear code (`gsrcLinearCode`), Eq. (2) diagonal-parity code (`eq2Code`) with unconditional MDS proofs for `a = 1` (`isMDS_eq2Code_one`) and `a = 2` (`isMDS_eq2Code_two`), Vandermonde column code (`vandermondeColCode`, `isMDS_vandermondeColCode`), generalized GSRC (`generalGsrcArrayCode`), node erasure recoverability (`IsCorrectableNodeErasure`, `HasNodeFaultTolerance`), and dimension `k * m` (`finrank_gsrcArrayCode`). |
| [`MultiSymbolRepair.lean`](Papers/arxiv_2309_01963/MultiSymbolRepair.lean) | Section 2.3 & Appendix 1 | Coded groups Eq. (3) (`codedGroup`), `(2r + 1)`-symbol erasure tolerance (`theorem1`), characterization of `2r + 2` erasures (`theorem2_not_caseI`, `caseI_parityCol_not_correctable`), Case I determinant criterion (`isCorrectableErasure_caseI_iff_exists_det_ne_zero`, `det_caseI_vandermonde_eq`), and recovery probability lower bound Eq. (4) (`corollary3_recovery_prob_rat`, `corollary3_recovery_prob`). |
| [`MultiNodeRepair.lean`](Papers/arxiv_2309_01963/MultiNodeRepair.lean) | Section 2.4 (`\label{sec:2.4}`, `a = 1`) | Circular interval values Eq. (5) (`gsrcIntervalValues`, `sum_gsrcIntervalValues`), multi-node erasure repair (`theorem4`), `(r + 1)`-node fault tolerance when `k + r > (r + 1) m` (`corollary5`, `theorem6`), and `(r + 2)`-node recovery probability lower bound (`corollary7`, `corollary7_real`). |
| [`RepairBandwidth.lean`](Papers/arxiv_2309_01963/RepairBandwidth.lean) | Section 2.5 | Single-node linear exact repair (`HasLinearRepair`, `theorem10_hasLinearRepair`), helper locality `min (2m + a - 1) (n - 1)` (`card_gsrcRepairHelpers`), total download `m * (m + a)` (`sum_gsrcRepairBeta`), average repair bandwidth ratio `(m + a) / k` (`theorem10_avg_bandwidth_ratio`, `theorem10`), and the `(18, 16, 4, 2)` concrete repair witness. |
| [`GeneralFaultTolerance.lean`](Papers/arxiv_2309_01963/GeneralFaultTolerance.lean) | Section 2.4 (`a ≥ 1`), Appendix 2, & Section 1.1 | Single-coordinate puncturing preserves MDS (`isMDS_punctureAt`), inductive high-rate fault tolerance `r + a` (`generalGsrcArrayCode_correctable_of_high_rate`, `theorem11`), Appendix 2 `(r + a + 1)`-node unrecoverability (`first_add_last_erasure_not_correctable`), Section 1.1 `(18, 16, 4, 2)` and `(18, 16, 2, 1)` examples, and formalization notes counterexamples. |
| [`Comparisons.lean`](Papers/arxiv_2309_01963/Comparisons.lean) | Section 3 | Performance metrics (`gsrcStorageOverhead`, `optimalLRCStorageOverhead`, `locallyMSRAvgRepairBandwidthRatio`), Section 3.1/3.1.5 table identities, comparison with optimal LRCs (`theorem12_metrics`, `theorem12`), comparison with locally MSR PMDS codes (`theorem13`), and Table 3 parameter witnesses. |

## Scope & Discrepancy Notes

- **Scope**: Formalizes all mathematical constructions, theorems, corollaries, and concrete examples in `arXiv:2309.01963v1`. Non-theorem empirical simulation plots (Figures 4–6) are outside the mathematical theorem inventory.
- **Discrepancies in source preprint**: Three minor mathematical inaccuracies in `arXiv:2309.01963v1` were identified during formalization and are documented with machine-checked counterexamples and adjusted formulations in `## Formalization Notes`.
