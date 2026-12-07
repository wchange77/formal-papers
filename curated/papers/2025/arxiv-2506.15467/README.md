# Towards Weight Distribution-Aware Polar Codes (`arXiv:2506.15467v1`)

Lean 4 formalization of the mathematical definitions, propositions, lemmas, enumeration formulas,
and constructive code-design algorithms in Mohammad Rowshan and Vlad-Florin Drăgoi,
*"Towards Weight Distribution-Aware Polar Codes"* (`arXiv:2506.15467v1`, ISIT 2025).

## Source & Attribution

- **Title**: *Towards Weight Distribution-Aware Polar Codes*
- **Author(s)**: Mohammad Rowshan, Vlad-Florin Dragoi
- **Copyright**: Copyright © 2025 Mohammad Rowshan, Vlad-Florin Dragoi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.15467 (`arXiv:2506.15467v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source formalized**: Active LaTeX content of `CodeDesign-ISIT2025.tex` (`arXiv:2506.15467v1`)
  up to `\end{document}`, excluding commented draft passages (`%`-commented sections and appendices)
  and simulation BLER curves (`Fig. 3`, `Fig. 4`, and the empirical simulation counts in `Table I`
  whose channel-specific 5G-NR/PAC simulation parameters are external to the mathematical text).
- **Discrepancies and repairs**: Statement discrepancies uncovered during formalization (ordered vs.
  unordered pairs in Eq. (2), the unstratified strict inequality in Lemma 2 and swapped labels in
  the subsequent example, the trailing empty iteration of Algorithm 1, and the prefix/reliability
  mismatch in Algorithm 2) are documented with compiling Lean counterexamples and repaired theorems
  in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Compiled TeX Lines | Summary of Formalized Content |
| :--- | :--- | :--- | :--- |
| `Papers.arxiv_2506_15467.MonomialCodes` | Sec. 2, 2.1, 2.2 (part), 2.3 | 378–477, 495–563 | Polar kernel $G_2^{\otimes m}$, generator matrices of decreasing monomial codes, degree subsets $\mathcal{I}_j$, Remark 1, Eq. (1), Remark 2, union-Bhattacharyya bound Eq. (4), SC BLER formula Eq. (5) |
| `Papers.arxiv_2506_15467.Weight15Subspaces` | Sec. 2.2, Eq. (2) | 478–484 | Collision degree $\alpha_{p, q}$, `Sym2` and colex-ordered pair sums, translation-stabilizer and affine-span duals, trailing pivot invariance, binary Möbius coefficients, `LTA(m, 2)` orbit disjointness |
| `Papers.arxiv_2506_15467.Weight15BaseCase` | Sec. 2.2, Eq. (2) | 478–484 | Base case $m = 4, r = 2$: skew-symmetric matrix, Pfaffian invariant, and exact classification of weight-$6$ codewords in $\mathcal{R}_2(2, 4)$ into three `LTA(4, 2)` orbits (`256 + 128 + 64 = 448`) |
| `Papers.arxiv_2506_15467.Weight15Enumeration` | Sec. 2.2, Eq. (2) | 478–484 | Dual-flag parametrization `DualFlag`, orbit size formula `natCard_ltaOrbit_pair`, closed-form weight-$1.5\,w_{\min}$ enumeration (`weightDistribution_three_halves_monomialCode`, `two_mul_weightDistribution_threeHalves_monomialCode`), zero-weight boundary regimes, and $m = 4$ RM/non-RM checks (`448`, `64`) |
| `Papers.arxiv_2506_15467.PolarizationWeight` | Sec. 3 | 622–757 | Polarization weight $\mathrm{PW}(i)$ ($\beta = 2^{1/4}$), weight slices $\mathcal{S}_t$, extremal maxima/minima (Example 1), overlap gap $\Delta^{(t)}$ (Eq. (7)) and monotonicity, Fig. 1 closest weight-$(t-1)$ channels, bitwise complementation symmetry (Eq. (8)) |
| `Papers.arxiv_2506_15467.WeightContribution` | Sec. 4 | 770–1098 | Preorder $\le_{w_{\min}}$, strata $\mathcal{Z}_s$, levels $S_d$ and Fig. 2, freedom bounds (Lemma 1), Young diagrams (Example 2), complement reflection Eq. (11), repaired Lemma 2 and counterexamples, variable substitutions (Lemma 3), Algorithm 1 (`genZ`) |
| `Papers.arxiv_2506_15467.CodeDesign` | Sec. 5 | 1102–1297 | RM-polar prefix sets and greedy $|W_{w_{\min}}|$-minimality, flattened levels `flatenZs`, Algorithm 2 (`enhanced5G`) in literal and prose-repaired forms, general swap theorems, $m = 4, K = 7$ witnesses, and $m = 6, K = 23$ literal vs. prose counterexample |

All modules above are re-exported by the root module `Papers/arxiv_2506_15467.lean` (`Papers.arxiv_2506_15467`) and build on canonical carriers from `TauCeti.InformationTheory.Coding`, `PaperLib.InformationTheory.Coding.ReedMuller`, and `PaperLib.InformationTheory.Coding.DecreasingMonomial`.

## Formalization Notes

This section records mathematical discrepancies identified during the Lean 4 formalization of
Mohammad Rowshan and Vlad-Florin Drăgoi, *"Towards Weight Distribution-Aware Polar Codes"*,
`arXiv:2506.15467v1` (compiled source `CodeDesign-ISIT2025.tex`). All referenced counterexamples
and repaired theorems are verified under standard Lean axioms inside `Papers.arxiv_2506_15467`.

### 1. Section 2.2, Eq. (2) (lines 478–484): Ordered vs. unordered monomial pairs

- **Compiled source (`arXiv:2506.15467v1`, `CodeDesign-ISIT2025.tex` lines 478–484)**:
  Eq. (2) writes
  $$|W_{1.5\,w_{\min}}| = \sum_{\substack{f, g \in \mathcal{I}_r \\ h = \gcd(f, g) \in \mathcal{I}_{r-2}}} \frac{2^{r + 2 + |\lambda_h| + |\lambda_f(f/h)| + |\lambda_g(g/h)|}}{2^{\alpha_{f/h,\,g/h}}}.$$
- **Discrepancy**: Summing over all ordered pairs $(f, g) \in \mathcal{I}_r \times \mathcal{I}_r$ with
  $\gcd(f, g) \in \mathcal{I}_{r-2}$ counts every unordered pair $\{f, g\}$ twice (for both $(f, g)$ and
  $(g, f)$, since $\deg(f) = \deg(g) = r$ and $\deg(\gcd(f, g)) = r - 2$ force $f \neq g$, while
  $\alpha_{p, q} = \alpha_{q, p}$ and the numerator is symmetric in $f, g$). In addition, weight-$1.5\,w_{\min}$
  codewords exist only in the regime $2 \le r$ and $r + 2 \le m$.
- **Lean verification and repair (`Papers/arxiv_2506_15467/Weight15Enumeration.lean`)**:
  - `weightDistribution_three_halves_monomialCode` proves the exact equality
    $|W_{1.5\,w_{\min}}(\mathcal{I})| = \sum_{\{f, g\}} 2^{\mathrm{exp}(f, g)}$ over unordered pairs
    `threeHalvesSymPairs I r` (equivalently `threeHalvesOrderedPairs I r` ordered by colex index).
  - `two_mul_weightDistribution_threeHalves_monomialCode` proves that the literal ordered-pair sum over
    $(f, g) \in \mathcal{I}_r \times \mathcal{I}_r$ equals $2\,|W_{1.5\,w_{\min}}(\mathcal{I})|$.
  - Concrete counterexample/check on $\mathcal{R}_2(2, 4)$ ($m = 4, r = 2$):
    `weightDistribution_three_halves_reedMullerCode_two_four` shows $|W_6(\mathcal{R}_2(2, 4))| = 448 = 256 + 128 + 64$,
    whereas the unordered-vs-ordered identity gives $896 = 2 \cdot 448$ for the ordered sum (and similarly
    $64$ vs. $128$ on `subcodeFourSet` in `weightDistribution_three_halves_subcode_four`).
  - `weightDistribution_three_halves_eq_zero_of_lt_two` and
    `weightDistribution_three_halves_eq_zero_of_lt_add_two` handle $r < 2$ and $m < r + 2$.

### 2. Section 4, Lemma 2 (lines 1010–1016) and line 1026: Unstratified monotonicity and swapped example labels

- **Compiled source (`arXiv:2506.15467v1`, `CodeDesign-ISIT2025.tex` lines 1010–1016 and line 1026)**:
  Lemma 2 states: *"Let $f, g \in \mathcal{M}_m$ and $f \preceq g$. Then,
  $|\lambda_f| < |\lambda_g|$."* Immediately after Lemma 2 (line 1026), the text asserts:
  *"Regarding the converse implication, $|\lambda_f| < |\lambda_g|$ does not necessarily imply $f \preceq g$.
  Take for example $g = x_9 x_2 x_1 x_0$ and $f = x_5 x_4 x_3 x_1$. We have $|\lambda_f| = 7, |\lambda_g| = 6$,
  however $f, g$ are not comparable w.r.t. to $\preceq$."*
- **Discrepancies**:
  1. Strict inequality $|\lambda_f| < |\lambda_g|$ fails reflexively when $f = g$.
  2. Across distinct monomials of different degrees, $f \preceq g$ does not even imply weak inequality
     $|\lambda_f| \le |\lambda_g|$: taking $m = 2$, $f = x_1$ (`{1}`) and $g = x_0 x_1$ (`{0, 1}`) gives
     $f \neq g$, $\deg(f) < \deg(g)$, and $f \mid g$ (so $f \preceq g$), yet $|\lambda_f| = 1 > 0 = |\lambda_g|$;
     similarly $f' = \mathbf{1}$ (`∅`) and $g' = x_0$ (`{0}`) give $f' \neq g'$, $f' \preceq g'$, and
     $|\lambda_{f'}| = 0 = |\lambda_{g'}|$.
  3. On line 1026, the variable names $f$ and $g$ are swapped relative to the stated condition
     $|\lambda_f| < |\lambda_g|$: $|\lambda_{x_9 x_2 x_1 x_0}| = 6 < 7 = |\lambda_{x_5 x_4 x_3 x_1}|$.
- **Lean verification and repair (`Papers/arxiv_2506_15467/WeightContribution.lean`)**:
  - Counterexamples: `counterexample_lem2_refl`, `counterexample_lem2_unequal_degree_gt`,
    `counterexample_lem2_unequal_degree_eq`, and `not_lem2_even_strict_degree`.
  - Repaired statements (restricting to equal degree $\deg(f) = \deg(g)$):
    `monomialFreedom_le_of_monomialRelLE_of_card_eq` ($|\lambda_f| \le |\lambda_g|$),
    `monomialFreedom_lt_of_monomialRelLE_of_card_eq_ne` ($|\lambda_f| < |\lambda_g|$ for $f \neq g$),
    and `monomialFreedom_le_of_subset_above` (an unequal-degree sufficient condition).
  - Converse counterexample with corrected roles: `converseCounterexample_spec` on
    `converseCounterexampleLow = {0, 1, 2, 9}` ($|\lambda| = 6$) and
    `converseCounterexampleHigh = {1, 3, 4, 5}` ($|\lambda| = 7$).

### 3. Section 4, Algorithm 1 (lines 1078–1094) and line 904

- **Compiled source (`arXiv:2506.15467v1`, `CodeDesign-ISIT2025.tex` lines 1078–1094 and line 904)**:
  Algorithm 1 (`genZ`) initializes `Z[s]` with level $d = 0$ on lines 1078–1080 and then loops
  `for d <- 0 to s * (m - s)` (lines 1081–1094), appending the swap-generated successors of `Z[s][-1]`
  at every iteration. On line 904, the prose writes `$|\lambda_f|\in\{0,s\times (m-s)\}$`.
- **Discrepancy**: Because level $d = 0$ is already present before the loop begins, the $s(m - s) + 1$
  loop iterations append levels $1, \dots, s(m - s)$ followed by one trailing empty list `[]` after
  the top level $d = s(m - s)$ (`s * (m - s) + 2` entries total). On line 904, `{0, s \times (m - s)}`
  is interval notation $[0, s(m - s)]$, as stated in Lemma 1 (line 909).
- **Lean verification (`Papers/arxiv_2506_15467/WeightContribution.lean`)**:
  - `mem_genZStratum_iff` and `biUnion_genZStratum` prove completeness of `genZAllLevels` on
    $0 \le d \le s(m - s)$, while `nextContributionLevel_top_eq_empty`,
    `genZAlgorithmLevels_eq_append_empty`, and `genZAlgorithmLevels_six_two_cards`
    (`[1, 1, 2, 2, 3, 2, 2, 1, 1, 0]`) confirm the single trailing empty level.

### 4. Section 5, Algorithm 2 (lines 1281–1282) vs. prose (line 1206)

- **Compiled source (`arXiv:2506.15467v1`, `CodeDesign-ISIT2025.tex` lines 1206 and 1275–1294)**:
  Section 5 prose (line 1206) describes Algorithm 2 (`enhanced5G`) as replacing *"$\pi$ elements with
  degree $r$ and maximum $|\lambda_f|$ and minimum reliability with elements with degree $r - 1$ and
  minimum $|\lambda_f|$ and minimum reliability."* In the pseudocode (Algorithm 2),
  line 7 (source line 1281) reads $\pi \gets \min(\left(\min(\mathcal{Q}_{w_{\min}}, \overline{\mathcal{Q}}_{2w_{\min}}),\pi_{\max}\right)$,
  and line 8 (source line 1282) updates $\mathcal{I} \gets \left(\mathcal{Q}_K\backslash\mathcal{Q}_{w_{\min}}[1:\pi]\right)\cup\overline{\mathcal{Q}}_{2w_{\min}}[1:\pi]$.
- **Discrepancy**: Under `FlatenZs` (lines 1289–1294, line 1291 `Sorted Z_s[d] in DESC Rel. order`),
  levels $d = 0, 1, \dots, s(m - s)$ are concatenated in ascending order of $|\lambda_f|$ and sorted in
  **descending** reliability order within each level:
  1. For $\mathcal{Q}_{w_{\min}}$, taking the **prefix** $\mathcal{Q}_{w_{\min}}[1:\pi]$ on algorithm
     line 8 removes the degree-$r$ sub-channels with **minimum** $|\lambda_f|$ and **maximum**
     reliability—the opposite of Section 5 prose (line 1206), which removes the **suffix** of
     $\mathcal{Q}_{w_{\min}}$ (maximum $|\lambda_f|$ and minimum reliability).
  2. For $\overline{\mathcal{Q}}_{2w_{\min}}$, `FlatenZs` orders each $|\lambda_f|$-level in
     **descending** reliability order, so its prefix $\overline{\mathcal{Q}}_{2w_{\min}}[1:\pi]$ selects
     elements with minimum $|\lambda_f|$ and **maximum** reliability—also conflicting with line 1206
     prose, which specifies *"minimum $|\lambda_f|$ and **minimum** reliability"* (implemented via
     `flatenZsAscRel` in `enhanced5GProse`).
  In addition, algorithm line 7 (source line 1281) omits cardinality bars around $\mathcal{Q}_{w_{\min}}$
  and $\overline{\mathcal{Q}}_{2w_{\min}}$ and contains an unmatched opening parenthesis.
- **Lean counterexample and repair (`Papers/arxiv_2506_15467/CodeDesign.lean`)**:
  - `alg2_literal_vs_prose_discrepancy_six_23` compares `enhanced5GLiteral` against `enhanced5GProse`
    at $m = 6, K = 23, r = 3, \pi_{\max} = 1$ using the canonical polarization weight metric
    $\mathrm{PW}(i) = \sum_{j=0}^{5} i_j 2^{j/4}$ (`polarizationWeight 6 pwBeta`, where `15` is the
    unique excluded degree-$2$ channel in $\mathcal{S}_{16} \setminus \mathcal{Q}_{23}$):
    - `enhanced5GLiteral` removes sub-channel $56$ ($x_0 x_1 x_2$, $|\lambda| = 0$, highest PW)
      while retaining sub-channel $52$ ($x_0 x_1 x_3$, $|\lambda| = 1$), breaking
      `IsDecreasingMonomialSet`, lowering total polarization weight, and yielding Eq. (1) sum
      $16$.
    - `enhanced5GProse` removes sub-channel $52$ while keeping $56$, preserving
      `IsDecreasingMonomialSet` and achieving $|W_8(C(\mathcal{I}_{\mathrm{prose}}))| = 8 < 16$.
  - `flatenZs_eq_flatenZsAlg` verifies that the trailing empty level inherited from Algorithm 1 in
    `FlatenZs` leaves the flattened list unchanged.

### 5. Additional minor notation notes

- **Section 2.3 (lines 558–560)**: $E_i$ denotes both the disjoint first-error
  event in $E = \bigcup_{i \in \mathcal{I}} E_i$ and the conditional bit-error event in
  $\prod_{i \in \mathcal{I}} (1 - P(E_i))$; `MonomialCodes.lean` separates `scFirstError` and
  `condBitErrorProb` so the telescoping identity `measureReal_scBlockError_eq_scBLERFormula` holds
  cleanly.
- **Section 3, Example 1 (line 642)**: The underbrace counts on the maximal-PW
  bit pattern read $(t - 1)$ `1`'s and $(m - t + 1)$ `0`'s instead of $t$ and $m - t$, while the
  explicit binary string $11110000_2$ and sum $\beta^4 + \beta^5 + \beta^6 + \beta^7$ for $m = 8,
  t = 4$ are exact (`exampleMaxPWIndex_eight_four`).
