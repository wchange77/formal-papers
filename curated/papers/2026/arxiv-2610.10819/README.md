# Analysis and Detection of Stagnation in Floating-Point Summation

Lean 4 formalization of the mathematical definitions, theorems, and propositions in
Mantas Mikaitis and William Woolfenden, *Analysis and Detection of Stagnation in Floating-Point
Summation* (`arXiv:2610.10819`, `main.tex`).

## Source & Attribution

- **Title**: *Analysis and Detection of Stagnation in Floating-Point Summation*
- **Author(s)**: Mantas Mikaitis, William Woolfenden
- **Copyright**: Copyright © 2026 Mantas Mikaitis, William Woolfenden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.10819v1 (`arXiv:2610.10819v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, theorems, propositions, counterexamples, and repairs in this formalization are
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s on top of canonical IEEE-754 floating-point carriers (`FloatingPoint.BinaryFormat`,
`FloatingPoint.IsBinaryFloat`, `FloatingPoint.IsFiniteBinaryFloat`, `FloatingPoint.rnBinade`,
`FloatingPoint.binadeUlp`).

- **Mathematical scope**: Covers all formal definitions and theoretical results in
  `main.tex`: Introduction definitions (`def:tot-stagn`, `def:ulp`, partial/near-total stagnation,
  average stagnation level, half-ULP total absorption), negative-sign symmetry, Theorem 1
  (`thm:stagn0`), Theorem 2 (`thm:stagn1`), Theorem 3 (`thm:decsum-lb`), Proposition 4
  (`prp:decsum-nostag`, including counterexamples and repaired bounds), and consecutive same-sign
  stagnation (`sssec:consecutive`).
- **Out of mathematical scope**: Literature review (Section 2), MATLAB/Julia tool implementation
  details (`StagnationDetection.jl`, Sections 3.4–3.5), empirical numerical/benchmark figures and
  tables (Sections 4.1–4.4), combination-of-addends discussion (Section 4.5.2), and Section 5.
- **Errata**: Statement discrepancies in `main.tex:156`, `main.tex:177`, `main.tex:360`, and
  Proposition 4 (`prp:decsum-nostag`, `main.tex:379-388`) are documented with verified
  counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv-2610.10819.lean`](Papers/arxiv_2610_10819/): Umbrella module exporting the full
  formalization under `Papers.arxiv_2610_10819`.
- [`Defs.lean`](Papers/arxiv_2610_10819/Defs.lean): Finite IEEE-754 exponent/ULP/rounding (`formatExponent`, `formatUlp`,
  `formatRound`), preserved significand bits (`binadePreservedBits`, `formatPreservedBits`),
  recursive summation (`recursiveSumSeq`, `recursiveSum`), stagnation predicates and measures
  (`IsPartialAbsorptionStep`, `IsTotalAbsorptionStep`, `IsNearTotalAbsorptionStep`,
  `HasPartialStagnation`, `HasTotalStagnation`, `HasTotalStagnationOfLength`,
  `HasNearTotalStagnation`, `avgStagnationLevel`, `sameSignAbsorbSign`, `longestRunAux`,
  `longestSameSignStagnation`, `longestSameSignStagnation_def`), half-ULP total
  absorption (`totalAbsorption_of_lt_half_ulp`, `totalAbsorption_binade_of_lt_half_ulp`),
  disjointness and opposite-sign counterexamples, and non-vacuity/non-tautology witnesses.
- [`StagnationExamples.lean`](Papers/arxiv_2610_10819/StagnationExamples.lean): Negative-addend symmetry
  (`hasTotalStagnationOfLength_neg_*`), Theorem 1 (`thm_stagn0_binade_full`, `thm_stagn0_binade`,
  `thm_stagn0_format`, `thm_stagn0_binade_pos`, `thm_stagn0_format_pos`, `thm_stagn0_binary16`,
  `thm_stagn0_binary32`, `thm_stagn0_binary64`), Theorem 2 (`thm_stagn1_binade`,
  `thm_stagn1_format`, `thm_stagn1_binary32`, `thm_stagn1_binary64`), and consecutive same-sign
  stagnation bounds and witnesses (`longestSameSignStagnation_le_totalStagnationCount`,
  `longestSameSignStagnation_sameSign_pos_witness`,
  `longestSameSignStagnation_mixedSign_left_reset_witness`,
  `longestSameSignStagnation_mixedSign_same_absorbed_witness`).
- [`DecreasingBounds.lean`](Papers/arxiv_2610_10819/DecreasingBounds.lean): Theorem 3 (`thm_decsum_lb_binade`,
  `thm_decsum_lb_format`, `thm_decsum_lb_binary16`, `thm_decsum_lb_binary32`,
  `thm_decsum_lb_neg_binade`, `thm_decsum_lb_neg_format`), intermediate bound `decUpper`,
  non-vacuity and sharpness witnesses, and `main.tex:360` counterexamples
  (`exists_not_rnBinade_mul_add_eq_binade`, `exists_not_formatRound_mul_add_eq_format`,
  `exists_not_formatRound_mul_add_eq_binary32`).
- [`PropositionFourErratum.lean`](Papers/arxiv_2610_10819/PropositionFourErratum.lean): Proposition 4 discrepancy proofs
  (`prp_decsum_nostag_index_bug_*`, `exists_ulp_mul_gt_mul_ulp`, `prp_decsum_nostag_disproof_*`)
  and sharp/linear repairs (`prp_decsum_nostag_repaired_*`, `prp_decsum_nostag_linear_*`,
  `repaired_format_no_overflow`, `prp_decsum_nostag_repaired_nonvacuous*`).

## Formalization Notes

This file documents mathematical statement discrepancies observed while formalizing
Mantas Mikaitis and William Woolfenden, *Analysis and Detection of Stagnation in Floating-Point
Summation* (`arXiv:2610.10819`, `main.tex`). All counterexamples
and repairs below are verified in Lean 4 under standard Lean axioms.

### 1. Proposition 4 (`prp:decsum-nostag`, `main.tex:379-388`)

The compiled proposition states that for a decreasing sequence $x_1 > x_2 > \dots > x_n > 0$ in
$\mathbb{F}$ with recursive sums $\widehat{s_1} = x_1$, $\widehat{s_{k+1}} = \mathrm{fl}(\widehat{s_k} +
x_{k+1})$ ($k = 2, \dots, n - 1$), total stagnation cannot occur if $x_{k+1} > k\,\mathrm{ulp}(x_1)/2$
for $k = 2, \dots, n - 1$. There are two distinct statement discrepancies:

1. **Omitted $k = 1$ index (`main.tex:380-381`)**: Restricting the lower bound to
   $k = 2, \dots, n - 1$ leaves $x_2$ (the second term in 1-based indexing) unconstrained beyond
   $0 < x_2 < x_1$. For $n = 2$ with $x = (1, 2^{-p-2})$, every stated condition on
   $k \in \{2, \dots, n - 1\}$ holds vacuously, yet total stagnation occurs at the first addition
   $\widehat{s_1} + x_2$:
   - `Papers.arxiv_2610_10819.prp_decsum_nostag_index_bug_binade`
     (`PropositionFourErratum.lean`)
   - `Papers.arxiv_2610_10819.prp_decsum_nostag_index_bug_binary32`
     (`PropositionFourErratum.lean`)

2. **Failure of $\mathrm{ulp}(k x_1) \le k\,\mathrm{ulp}(x_1)$ and four-term counterexample (`main.tex:381, 386`)**:
   Even when the hypothesis is strengthened to cover all $k = 1, \dots, n - 1$ (so
   $x_{k+1} > k\,\mathrm{ulp}(x_1)/2$ for every step), the proof's inequality $\mathrm{ulp}(k x_1) \le k\,\mathrm{ulp}(x_1)$
   does not hold in general. At $k = 3$ and $x_1 = 2 - \varepsilon_{\mathrm{mach}}$ in any
   precision $p \ge 2$, $\mathrm{ulp}(3 x_1) = 4\,\mathrm{ulp}(x_1) > 3\,\mathrm{ulp}(x_1)$:
   - `Papers.arxiv_2610_10819.exists_ulp_mul_gt_mul_ulp` (`PropositionFourErratum.lean`)

   Consequently, total stagnation can still occur without overflow. For any precision $p \ge 4$
   (and specifically IEEE-754 `binary16`, `binary32`, and `binary64`) with $u = 2^{1-p}$, the
   4-term strictly decreasing sequence $x = (2 - u, 2 - 2u, 2 - 3u, \frac{7}{4}u)$ satisfies
   $x_{k+1} > k\,\mathrm{ulp}(x_1)/2$ for all $k \in \{1, 2, 3\}$, yet ties-to-even rounding produces
   $\widehat{s_2} = 4 - 4u$, $\widehat{s_3} \in [4, 6 - 5u]$ with $\mathrm{ulp}(\widehat{s_3}) = 4u$, and
   $\mathrm{fl}(\widehat{s_3} + x_4) = \widehat{s_3}$:
   - `Papers.arxiv_2610_10819.prp_decsum_nostag_disproof_binade` (`PropositionFourErratum.lean`)
   - `Papers.arxiv_2610_10819.prp_decsum_nostag_disproof_format` (`PropositionFourErratum.lean`)
   - `Papers.arxiv_2610_10819.prp_decsum_nostag_disproof_binary16` /
     `_binary32` / `_binary64` (`PropositionFourErratum.lean`)

- **Repaired statements**: Requiring $x_2 > \mathrm{ulp}(x_1)/2$ and
  $x_{k+1} > 2^{\lceil \log_2 k \rceil - 1} \mathrm{ulp}(x_1)$ for $k = 2, \dots, n - 1$ (in 0-based
  Lean indices `k ≥ 2`, `2 ^ (Nat.clog 2 k - 1) * formatUlp fmt (x 0) < x k`) — or the stronger
  linear bound $x_{k+1} > k\,\mathrm{ulp}(x_1)$ — together with the no-overflow bound
  $2 n \cdot 2^{e_0} \le N_{\max}$ guarantees no overflow and no total stagnation:
  - `Papers.arxiv_2610_10819.prp_decsum_nostag_repaired_binade` / `_format`
  - `Papers.arxiv_2610_10819.prp_decsum_nostag_linear_binade` / `_format`
  - `Papers.arxiv_2610_10819.prp_decsum_nostag_repaired_nonvacuous` (non-vacuity witness)

### 2. Half-ULP Total Absorption Condition (`main.tex:177`)

`main.tex:177` states that for $|x| > |y|$ in round-to-nearest, total absorption occurs whenever
$|y| < |\mathrm{ulp}(x)| / 2$. When $x$ is an exact power of two and $x, y$ have opposite signs, $x + y$
drops into the adjacent lower binade whose ULP spacing is $\mathrm{ulp}(x) / 2$, so absorption can fail.
For example, in precision $p = 3$ with $x = 1$ and $y = -3/32$, $|y| < |x|$ and
$|y| < \mathrm{ulp}(x)/2 = 1/8$, yet $\mathrm{fl}(x + y) = 7/8 \neq x$:

- `Papers.arxiv_2610_10819.exists_not_totalAbsorption_neg_power_of_two` (`Defs.lean`)

When $x$ and $y$ have the same sign (e.g. $x > 0$ and $0 < y < \mathrm{ulp}(x) / 2$), total absorption
always holds (`Papers.arxiv_2610_10819.totalAbsorption_of_lt_half_ulp`,
`Papers.arxiv_2610_10819.totalAbsorption_binade_of_lt_half_ulp`). In finite IEEE-754 formats
using clamped subnormal exponents (`formatExponent`), the preserved-bit count
`formatPreservedBits` can remain positive when $y$ is subnormal even though `binadePreservedBits`
vanishes and rounding absorbs $y$ (`Papers.arxiv_2610_10819.exists_formatPreservedBits_pos_of_lt_half_ulp`).

### 3. Stagnation Class Inclusions (`main.tex:156`)

`main.tex:156` states in prose that the conditions for near-total stagnation include those of total
stagnation and the conditions for partial stagnation include both near-total and total stagnation.
Under the formal definitions (`main.tex:141-152`), partial stagnation requires $0 < u_i \le t$, total
stagnation requires $u_i = 0$ with $\mathrm{fl}(\widehat{s_{i-1}} + x_i) \in \{\widehat{s_{i-1}}, x_i\}$,
and near-total stagnation requires $u_i = 0$ with
$\mathrm{fl}(\widehat{s_{i-1}} + x_i) \notin \{\widehat{s_{i-1}}, x_i\}$, making the three step conditions
pairwise disjoint (`Papers.arxiv_2610_10819.absorption_step_pairwise_disjoint` in `Defs.lean`).

### 4. Intermediate Identity in Theorem 3 Proof (`main.tex:360`)

In the proof of Theorem 3 (`thm:decsum-lb`, `main.tex:360`), the step
$\mathrm{fl}(k x_1 + x_1) = (k + 1) x_1$ for $k \le 2^{p-1}$ does not generally hold when $(k + 1) x_1$ is
not representable in $\mathbb{F}$ (for example, $k = 2$ and $x_1 = 1 + 2^{-(p-1)}$ for any
precision $p \ge 2$):

- `Papers.arxiv_2610_10819.exists_not_rnBinade_mul_add_eq_binade` (`DecreasingBounds.lean`)
- `Papers.arxiv_2610_10819.exists_not_formatRound_mul_add_eq_format` (`DecreasingBounds.lean`)
- `Papers.arxiv_2610_10819.exists_not_formatRound_mul_add_eq_binary32` (`DecreasingBounds.lean`)

The theorem statement (`thm:decsum-lb`) itself holds as stated and is proved directly via
the sharp partial-sum upper bound `decUpper p j * 2 ^ e₀ < 2 ^ (e₀ + p)` in
`Papers.arxiv_2610_10819.thm_decsum_lb_binade` and
`Papers.arxiv_2610_10819.thm_decsum_lb_format` (`DecreasingBounds.lean`).
