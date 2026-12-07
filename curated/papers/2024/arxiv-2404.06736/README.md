# Formalization of *New Partial Orders of Polar Codes for BMSC* (`arXiv:2404.06736v1`)

Formalization in Lean 4 of Liuquan Yao, Zhichao Liu, Yuan Li, Huazi Zhang, Jun Wang, Guiying Yan,
and Zhiming Ma, *"New Partial Orders of Polar Codes for BMSC"* (`arXiv:2404.06736v1`), proved
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s
and zero extra axioms.

## Source & Attribution

- **Title**: *New Partial Orders of Polar Codes for BMSC*
- **Author(s)**: Liuquan Yao, Zhichao Liu, Yuan Li, Huazi Zhang, Jun Wang, Guiying Yan, Zhiming Ma
- **Copyright**: Copyright © 2024 Liuquan Yao, Zhichao Liu, Yuan Li, Huazi Zhang, Jun Wang, Guiying Yan, Zhiming Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06736 (`arXiv:2404.06736v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Completeness

All mathematical definitions, remarks, lemmas, propositions, theorems, corollaries, proofs, and
concrete Section 3.2 examples in `paper-PO-ieee-letters.tex`
(`arXiv:2404.06736v1`) are formalized under standard Lean axioms inside `namespace Papers.arxiv_2404_06736`:

- **Verified paper results**: Sections 1–3 (including Table 1, Propositions 2.1–2.4,
  Definitions 2.1–2.3 and 3.1, Lemma 3.1, Propositions 3.1–3.8, Theorems 3.1–3.6, Corollary 3.5,
  Section 3.2 Examples 1–6) and Appendices A–E (including Lemma E.1).
- **Statement discrepancies resolved**: Two numerical/formula claims in Section 3.2 (Example 6(c)
  and Example 6(d)) are refuted by formal counterexamples and paired with sharp repairs/context in
  [Formalization Notes](#formalization-notes).
- **Non-theorem empirical sections**: Section 4 (`Simulation`, Figures 1–3 on empirical BEC/BMSC
  pair counts for $P_b$ and SC decoding BLER curves) and Section 5 (`Conclusion`) present numerical
  simulations and research outlook rather than mathematical theorem statements; note that the
  length-10 check in Section 4 tests only the subset $P_b$ from Theorem 3.3 (`thm_PO_Z_from_cancel_1`),
  consistent with the counterexample in Example 6(d) obtained from Proposition 3.4 (`prop_d_1`).

## Module Map

### Paper Modules (`Papers/arxiv-2404.06736/`)

- `Papers/arxiv-2404.06736.lean` — Root module re-exporting the complete formalization.
- `Papers/arxiv-2404.06736/Defs.lean` — Path inversion `bitInv`, BEC capacity polynomial
  `becCapacityPoly`, $\beta$-expansion weights (`polarBetaWeight`, `PolarBetaLE`), Section 2
  degradation and BEC partial orders (`prop_quantities_under_degradation`,
  `prop_known_po_in_bmsc_1`–`3`, `remark_polarBecLE_three`,
  `remark_not_polarChannelLE_incomp_examples`, `prop_bec_equivalence`, `polarBecLE_consequences`,
  `prop_bec_res_asymmetric`, `prop_bec_res_block_power`), Section 3 relations
  (`PolarZChannelLE`, `PolarPChannelLE`, `PolarZLE`, `PolarPLE`, `PolarDegradedLE`,
  `twiceErrorProb`), single-step inequalities (`prop_bound_functions`,
  `eq_errorProb_polarUp`, `eq_errorProb_polarDown_bounds`, `eq_bhatt_and_errorProb`), and Lemma 3.1
  (`polarBhattacharyyaLowerIter` and iteration/composition laws).
- `Papers/arxiv-2404.06736/ZOrder.lean` — General Bhattacharyya bounds
  (`polarBecPoly_sq_le_bhattacharyyaCoeff_sq`, `prop_general_bounds_for_Z`), homogeneous block
  bounds (`prop_bms_from_bec`, `prop_bms_from_bec_iter_bounds`), Theorem 3.1 (`thm_0r1s_lt_1p0q`),
  Theorem 3.3 (`thm_PO_Z_from_cancel_1`), Propositions 3.4–3.5 (`prop_d_1`, `prop_r_lt_z1a`), and
  Appendix D equivalences (`appendix_D_tfae`).
- `Papers/arxiv-2404.06736/BecCheck.lean` — Computable unnormalized `List ℤ` Bernstein checker
  (`bernBecLeCheck`, `polarBecLE_of_bernBecLeCheck`) and monotone `ℕ` interval bisection prover
  (`becBisectCheck`, `polarBecPoly_le_of_becBisectCheck`), yielding the degree-2048 length-11 BEC
  inequality `polarBecLE_example_6d_aux`.
- `Papers/arxiv-2404.06736/POrderAndRules.lean` — Bit-error partial order bounds and theorems:
  `eq_twiceErrorProb_block_bounds`, Theorem 3.2 (`thm_0p1s_in_Pe`), Theorem 3.4
  (`thm_P1_bounds`, `thm_P1`), Propositions 3.6–3.8 (`prop_bounds_for_T_one_step`,
  `prop_general_bounds_for_Pe`, `prop_bounds_for_T`), Theorem 3.5 (`thm_theorem_of_Pe`),
  Theorem 3.6 (`thm_rule_r1`, `thm_rule_r2`, `thm_rule_rule2`, `thm_rule_rule3`, `thm_rule`),
  Lemma E.1 (`lemma_BECBSC`, `lemma_BECBSC_base_chain`), and Corollary 3.5 (`cor_Co3_5_part1`,
  `cor_Co3_5_part2`, `cor_Co3_5`).
- `Papers/arxiv-2404.06736/Examples.lean` — Section 3.2 Examples 1–6 (`example_1a`–`example_6b`,
  `polarZLE_1100_1011`, `example_6c_refuted`, `example_6c_repaired`, `example_6d_positive_zle`,
  `example_6d_refuted`).

### Reusable Upstream Library Modules (`PaperLib/`)

- `PaperLib/InformationTheory/ChannelCapacity/Degradation.lean` — `ChannelDegraded`,
  `ChannelEquiv`, `IsBMSC`, `binarySymmetricCapacity`, `binaryErrorProb`, `becChannel`, and data
  processing under degradation (`channelMutualInfo_le_of_channelDegraded`,
  `bhattacharyyaCoeff_le_of_channelDegraded`, `binaryErrorProb_le_of_channelDegraded`,
  `becChannel_tfae`).
- `PaperLib/InformationTheory/Coding/PolarCode/PartialOrder.lean` — Arıkan/Schürch/Honda
  combinatorial partial order `PolarChannelLE` (`polarSuffixWeight`).
- `PaperLib/InformationTheory/Coding/PolarCode/ChannelPolarization.lean` — Recursive Arıkan
  channel polarization `polarUpChannel`, `polarDownChannel`, `polarChannel`, `PolarOutput`,
  BMSC preservation, degradation monotonicity/swap/middle-insertion laws, `polarBhattacharyyaLower`,
  and single-step $Z$/$P_e$ inequalities.
- `PaperLib/InformationTheory/Coding/PolarCode/BecPartialOrder.lean` — BEC Bhattacharyya step
  `polarBecStep`, polynomial `polarBecPoly`, partial order `PolarBecLE`, bit-inversion duality, and
  canonical structural degradation inequalities.
- `PaperLib/InformationTheory/Coding/PolarCode/BecStructuralOrder.lean` — Structural BEC
  inequalities (`polarBecLE_zero_one_rep_zero_one_zero`, `polarBecLE_one_rep_zero_rep_iff`,
  `polarBecLE_of_count_le`).

## Statement Mapping (`paper-PO-ieee-letters.tex`, `arXiv:2404.06736v1`)

| Source item (`paper-PO-ieee-letters.tex`) | Lean declaration(s) in `Papers.arxiv_2404_06736` |
| :--- | :--- |
| Sec. 1 bit inversion $\bar{\alpha}$, $Z_{0^q 1^p}$, $Z_{1^p 0^q}$, Eq. (201) | `bitInv`, `polarBecPoly_replicate_false_true`, `polarBecPoly_replicate_true_false` |
| Sec. 1 Remark Eq. (206) $Z_\alpha(x) = I_{\bar{\alpha}}(x)$ | `becCapacityPoly`, `polarBecPoly_eq_becCapacityPoly_bitInv` |
| Sec. 2.1 Def. $W \preceq Q$ (L216), Prop. 2.1 (L225) | `ChannelDegraded`, `prop_quantities_under_degradation` |
| Sec. 2.1 Prop. 2.2(1)–(3) (L232) | `prop_known_po_in_bmsc_1`, `prop_known_po_in_bmsc_2`, `prop_known_po_in_bmsc_3` |
| Sec. 2.1 Remarks $n = 3$ and $n \ge 4$ incomparability (L260, L263) | `remark_polarBecLE_three`, `remark_not_polarChannelLE_incomp_examples` |
| Sec. 2.1 Def. $\beta$-expansion $\preceq_\beta$ (L269) | `polarBetaWeight`, `PolarBetaLE` |
| Sec. 2.2 BEC Prop. (L287), Def. $\preceq_{\mathrm{BEC}}$ (L297), Eqs. (305)–(309) | `prop_bec_equivalence`, `PolarBecLE`, `polarBecLE_consequences` |
| Sec. 2.2 Prop. 2.4 (L312) | `prop_bec_res_asymmetric`, `prop_bec_res_block_power` |
| Sec. 3 Def. 3.1 $\preceq_Z, \preceq_P$ (L351), Eqs. (358)–(363) | `PolarZChannelLE`, `PolarPChannelLE`, `PolarZLE`, `PolarPLE`, `polarBecLE_of_polarZLE`, `polarBecLE_of_polarPLE` |
| Sec. 3 $L_0(x)$ (L376), Prop. 3.1 (L380) | `polarBhattacharyyaLower`, `prop_bound_functions` |
| Sec. 3 Eqs. (418), (421), (425) | `eq_errorProb_polarUp`, `eq_errorProb_polarDown_bounds`, `eq_bhatt_and_errorProb` |
| Sec. 3.1 Lemma 3.1 (L438, Eq. (1041)) | `polarBhattacharyyaLowerIter`, `polarBhattacharyyaLowerIter_iterate`, `polarBhattacharyyaLowerIter_comp`, `polarBhattacharyyaLowerIter_eq_sqrt_polarBecPoly` |
| Sec. 3.1 Prop. 3.2 (L488) & App. A | `prop_bms_from_bec`, `prop_bms_from_bec_iter_bounds` |
| Sec. 3.1 Thm. 3.1 (L500) & $01 \preceq_Z 10$ (L508) | `thm_0r1s_lt_1p0q`, `remark_polarZLE_zero_one` |
| Sec. 3.1 Eqs. (511)–(514) & Thm. 3.2 (L517) | `eq_twiceErrorProb_block_bounds`, `thm_0p1s_in_Pe` |
| Sec. 3.1 Prop. 3.3 (L539) | `polarBecPoly_sq_le_bhattacharyyaCoeff_sq`, `prop_general_bounds_for_Z` |
| Sec. 3.1 Thm. 3.3 (L549) | `thm_PO_Z_from_cancel_1` |
| Sec. 3.1 Prop. 3.4 (L574), Prop. 3.5 (L581) & App. D | `prop_d_1`, `prop_r_lt_z1a`, `prop_d1_imp_prop_r_z1a`, `prop_r_z1a_imp_thm_PO_Z`, `appendix_D_tfae` |
| Sec. 3.1 Def. $T(W) = 2P_e(W)$ (L590), Thm. 3.4 (L592) | `twiceErrorProb`, `polarPLE_iff_twiceErrorProb`, `thm_P1_bounds`, `thm_P1` |
| Sec. 3.1 Prop. 3.6–3.8 (L606, L618, L627) | `prop_bounds_for_T_one_step`, `prop_general_bounds_for_Pe`, `prop_bounds_for_T` |
| Sec. 3.1 Thm. 3.5 (L640) | `thm_theorem_of_Pe` |
| Sec. 3.1 Thm. 3.6 (L649) | `thm_rule_r1`, `thm_rule_r2`, `thm_rule_rule2`, `thm_rule_rule3`, `thm_rule` |
| App. E Lemma E.1 (L1261) & Eq. (1302) | `lemma_BECBSC`, `lemma_BECBSC_base_chain` |
| Sec. 3.1 Cor. 3.5 (L677) | `cor_Co3_5_part1`, `cor_Co3_5_part2`, `cor_Co3_5` |
| Sec. 3.2 Examples 1–5 (L741–826) | `example_1a`–`example_5d` |
| Sec. 3.2 Example 6(a)–(b) (L831–837) | `example_6a`, `polarZLE_1100_1011`, `example_6b` |
| Sec. 3.2 Example 6(c) (L839) | `example_6c_refuted` (counterexample), `example_6c_repaired` (sharp threshold) |
| Sec. 3.2 Example 6(d) (L843) | `example_6d_positive_zle`, `example_6d_refuted` (counterexample) |

## Formalization Notes

All formalizations, counterexamples, and repaired statements below are checked in Lean 4
exclusively **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) against
`paper-PO-ieee-letters.tex` (`arXiv:2404.06736v1`).

### 1. Sign Typo in Section 3.2, Example 6(c)

- **Source location**: `paper-PO-ieee-letters.tex:839` (`arXiv:2404.06736v1`, Section 3.2, Example 6(c)).
- **Statement in source**: From $1010 \preceq_Z 0111$, the paper writes the $\beta$-expansion
  threshold as
  $$0 < \beta \le -\frac{1}{3} +
    \sqrt[3]{\frac{29}{54} + \sqrt{\left(\frac{29}{54}\right)^2 - \frac{1}{729}}} +
    \sqrt[3]{\frac{29}{54} - \sqrt{\left(\frac{29}{54}\right)^2 - \frac{1}{729}}}.$$
- **Mathematical discrepancy**: For $\alpha = 1010$ and $\gamma = 0111$, the inequality
  $B_\beta(\alpha) \le B_\beta(\gamma)$ simplifies to $\beta^3 - \beta^2 - 1 \le 0$. Substituting
  $\beta = t + \frac{1}{3}$ yields the depressed cubic $t^3 - \frac{1}{3} t - \frac{29}{27} = 0$,
  whose Cardano root is $t_0 \approx 1.13224$, so the positive root is
  $$\beta_0 = +\frac{1}{3} + t_0 \approx 1.46557,$$
  whereas the printed expression with $-\frac{1}{3}$ evaluates to approximately $0.79890 < 1$.
- **Lean formalization (`Papers/arxiv-2404.06736/Examples.lean`)**:
  - `Papers.arxiv_2404_06736.example_6c_refuted`: refutes the printed $-\frac{1}{3}$ bound using
    the valid witness $\beta = 1$ (since $0 < 1$ and $B_1(1010) = 2 \le 3 = B_1(0111)$, yet
    $1 > -\frac{1}{3} + t_0$).
  - `Papers.arxiv_2404_06736.example_6c_repaired`: establishes the sharp equivalence for all
    $\beta > 0$: $1010 \preceq_\beta 0111 \iff \beta \le \frac{1}{3} + t_0$.

### 2. Length-10 Counterexample to Example 6(d)

- **Source location**: `paper-PO-ieee-letters.tex:843` (`arXiv:2404.06736v1`, Section 3.2, Example 6(d)).
- **Statement in source**: "We find that $\beta \in [1, 2^{0.30}]$ meet all the POs $\preceq_Z$
  when $n \le 10$."
- **Mathematical discrepancy**: Consider the length-$10$ paths $\alpha = 0101111100$ and
  $\gamma = 1110000111$. Since $1\alpha = 10101111100 \preceq_{\mathrm{BEC}} 11100001111 = \gamma 1$
  (`Papers.arxiv_2404_06736.polarBecLE_example_6d_aux` in `BecCheck.lean`), Proposition 3.4
  (`prop_d_1`) gives $\alpha \preceq_Z \gamma$ universally across all BMSCs. However,
  $$B_\beta(\alpha) - B_\beta(\gamma) = -\beta^9 - \beta^7 + \beta^6 + \beta^5 + \beta^4 + \beta^3 - \beta - 1$$
  vanishes at $\beta = 1$ with positive derivative $+1$ at $\beta = 1$, so $B_\beta(\alpha) > B_\beta(\gamma)$
  for $\beta$ immediately above $1$ (in particular at $\beta = \frac{51}{50} = 1.02 \in [1, 2^{3/10}]$).
- **Context from Section 4**: In Section 4 (`paper-PO-ieee-letters.tex:854-861`), the numerical
  check over $n = 10$ examines the subset $P_b$ of $\preceq_Z$ pairs generated by Theorem 3.3
  (`thm_PO_Z_from_cancel_1`, whose left paths end in `1`). Because $\alpha = 0101111100$ ends in
  `0`, the pair $(\alpha, \gamma)$ comes from Proposition 3.4 (`prop_d_1`) rather than Theorem 3.3
  directly, which accounts for its omission from $P_b$.
- **Lean formalization (`Papers/arxiv-2404.06736/Examples.lean`)**:
  - `Papers.arxiv_2404_06736.example_6d_positive_zle`: proves $\alpha \preceq_Z \gamma$ for
    $\alpha = 0101111100$ and $\gamma = 1110000111$ via `prop_d_1` and `polarBecLE_example_6d_aux`.
  - `Papers.arxiv_2404_06736.example_6d_refuted`: refutes the universal length-$10$ claim over
    $\beta \in [1, 2^{3/10}]$ using $\alpha = 0101111100$, $\gamma = 1110000111$, and $\beta = \frac{51}{50}$.
