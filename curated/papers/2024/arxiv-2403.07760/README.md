# Simplified Tight Bounds for Monotone Minimal Perfect Hashing (`arXiv:2403.07760`)

Lean 4 (`v4.36.0`) formalization of Dmitry Kosolobov's *Simplified Tight Bounds for Monotone Minimal Perfect Hashing* (`arXiv:2403.07760`, CPM 2024). All results in the paper—both the deterministic and randomized tight lower bounds $\Omega(n \min\{\log\log\log \frac{u}{n}, \log n\})$ for $u \ge (1 + \varepsilon)n$, the near-$n$ entropy bounds for $n < u < (1 + \varepsilon)n$, the Belazzougui–Boldi–Pagh–Vigna (BBPV) compacted blind-trie upper bound, and Kosolobov's bucketed $O(n \log\log\log \frac{u}{n})$ extension—are proved unconditionally under standard Lean axioms with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Simplified Tight Bounds for Monotone Minimal Perfect Hashing*
- **Author(s)**: Dmitry Kosolobov
- **Copyright**: \Copyright{Dmitry Kosolobov}
- **Source**: https://arxiv.org/abs/2403.07760 (`arXiv:2403.07760`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2403_07760` and are re-exported by `Papers/arxiv_2403_07760.lean`. Upstream definitions and lemmas from `Mathlib`, `Cslib` (`Cslib.BitString`, `Cslib.Probability.PMF.uniformOfFintype`), and `CslibFrontier` (`Real.logb_two_pow`) are reused directly.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2403_07760/Defs.lean` | Core carriers (`IncSeq`, `Coloring`, `DeterministicMMPHF`, `Encodes`, `IsAllEncoding`, `RandomizedMMPHF`, `maxExpectedSpace`, `iterLog3`), equivalence with size-$n$ subsets, coloring-family conversions, and the Section 3 example. |
| `Papers/arxiv_2403_07760/Colorings.lean` | Section 3 coloring-family lower bound (`card_ge_of_encoding_prob_le`), Section 4 uniform-sequence entropy lower bounds, deterministic $\log_2 \log_2 u$ lower bound, and Remark 1 randomized reduction with its bitstring-count witness. |
| `Papers/arxiv_2403_07760/Reduction.lean` | Section 4 block-product reduction from arbitrary $u \ge (1 + \varepsilon)n$ to the large-universe distribution at $u = 2^{2^{n^3}}$ (`reduction_to_large_universe`) plus the small-$n$ ($2 \le n < 64$) uniform-distribution base case. |
| `Papers/arxiv_2403_07760/HierarchicalProcess.lean` | Section 5.1 rigid hierarchical block/level decomposition (`hierBranch`, `hierLevels`, `uSub`, `blockElems`, `LevelChoices`, `StepSpace`, `sampleSeq`, `hierarchicalPMF`). |
| `Papers/arxiv_2403_07760/DensePartition.lean` | Section 5.2 dense/sparse/almost-sparse partition (`Dbar`, `Sbar`), abnormal levels (`card_abnormalLevels_lt`), abnormal subblocks (`card_abnormalSubblocks_le`), and Remark 2 (`dense_of_normal_of_mem_Dbar`). |
| `Papers/arxiv_2403_07760/AbnormalProb.lean` | Section 5.2 dependent-product chain rule (`card_pi_filter_le_prod`) and abnormal-final-block probability bound (`prob_abnormalFinal_le`). |
| `Papers/arxiv_2403_07760/LargeUniverse.lean` | Section 5.2 sparse-stage count (`card_sparseStages_ge`, with the odd-$n$ witness `odd_n_sparse_stages_counterexample`), `largeUniverse_hierarchical_prob_le`, `exists_largeUniverse_distribution`, `deterministic_mmphf_lower_bound`, and `randomized_mmphf_lower_bound`. |
| `Papers/arxiv_2403_07760/UpperBounds.lean` | Section 2 bit-array and $\binom{u}{n}$ MMPHFs (`bitArrayMMPHF`, `chooseMMPHF`, `chooseMMPHF_space_near_n`), probabilistic-method static-function and indexed Bloom-filter families, and $O(n \log n)$ deterministic/randomized MMPHFs. |
| `Papers/arxiv_2403_07760/BlindTrie.lean` | MSB-first binary prefixes (`bitAt`, `prefixOf`, `lcp`), compacted blind trie (`BlindTrie`, `buildTrie`), canonical encoding, blind traversal (`blindPath`, `blindLeaf`), and interval-partition binary search (`intervalBinSearchAux`). |
| `Papers/arxiv_2403_07760/BBPV.lean` | Unconditional proof of the BBPV $O(n \log\log\log u + \log\log u)$ deterministic MMPHF upper bound (`exists_bbpv_mmphf`). |
| `Papers/arxiv_2403_07760/BucketedUpperBound.lean` | Section 2 unary `select1` arrays (`unaryBlocks`, `concatSegments`), Kosolobov's bucketed MMPHF (`exists_kosolobov_bucketed_mmphf`), unified tight upper bounds (`deterministic_mmphf_upper_bound`, `deterministic_mmphf_upper_bound_sharp_regime`, `randomized_mmphf_upper_bound`), and non-vacuity witnesses (`deterministic_mmphf_nonvacuous`, `randomized_mmphf_nonvacuous`). |

## Source Correspondence

| Paper Reference (`main.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2403_07760.*`) |
| :--- | :--- |
| Section 2 (`main.tex:106`): bit-array $u$-bit MMPHF | `bitArrayMMPHF` |
| Section 2 (`main.tex:106`): $O(n \log n)$ MMPHF | `exists_deterministic_nlogn_mmphf`, `exists_randomized_nlogn_mmphf` |
| Section 2 (`main.tex:106`): BBPV $O(n \log\log\log u)$ MMPHF | `exists_bbpv_mmphf` |
| Section 2 (`main.tex:108`): Kosolobov's bucketed $O(n \log\log\log \frac{u}{n})$ MMPHF with arrays $B$ and $N$ | `select1`, `unaryBlocks`, `concatSegments`, `exists_kosolobov_bucketed_mmphf`, `deterministic_mmphf_upper_bound`, `deterministic_mmphf_upper_bound_sharp_regime`, `randomized_mmphf_upper_bound` |
| Section 2 (`main.tex:112`): near-$n$ tight upper and lower bounds for $u = (1 + \alpha)n$ | `chooseMMPHF`, `chooseMMPHF_space_near_n`, `deterministic_space_lower_bound_near_n` |
| Section 3 (`main.tex:122–137`): deterministic MMPHF, colorings, all-encoding families | `DeterministicMMPHF`, `Encodes`, `IsAllEncoding`, `DeterministicMMPHF.toColoringFamily`, `DeterministicMMPHF.ofAllEncodingFamily` |
| Section 3 Example (`main.tex:128–135`): $u = 17$, $n = 5$ coloring encoding three sequences | `exampleColoring`, `exampleSeq1`, `exampleSeq2`, `exampleSeq3`, `exampleColoring_encodes` |
| Section 4 (`main.tex:143–146`): coloring-probability lower bound and uniform-sequence entropy bound | `card_ge_of_encoding_prob_le`, `deterministic_space_ge_logb_of_encoding_prob_le`, `uniform_encoding_prob_le`, `deterministic_space_lower_bound_entropy`, `deterministic_space_lower_bound_linear` |
| Section 4 (`main.tex:152–159`): reduction from arbitrary $u \ge (1 + \varepsilon)n$ to $u = 2^{2^{n^3}}$ | `blockProduct_encoding_prob_le`, `uniform_largeUniverse_small_n_prob_le`, `reduction_to_large_universe` |
| Section 4 Remark 1 (`main.tex:162–168`): Yao-style reduction for randomized MMPHFs | `RandomizedMMPHF`, `maxExpectedSpace`, `randomized_space_lower_bound_of_encoding_prob_le` |
| Section 5.1 (`main.tex:181–202`): rigid hierarchical block/level process on $[0..u)$ | `uSub_le_tower`, `blockElems`, `levelOf`, `blockIdxOf`, `sampleSeq`, `hierarchicalPMF` |
| Section 5.2 (`main.tex:226–246`): dense/almost-sparse partition $(\bar{S}_k, \bar{D}_k)$ and abnormal levels/blocks | `IsDense`, `IsAlmostSparse`, `denseRem`, `qRatio`, `IsAbnormalLevel`, `card_abnormalLevels_lt`, `Dbar`, `Sbar`, `Sbar_isAlmostSparse`, `nextBlock_subset_denseRem_of_mem_Dbar`, `IsAbnormalFinal` |
| Section 5.2 Remark 2 (`main.tex:248–250`): hitting $\bar{D}$ guarantees density of a normal final block | `dense_of_normal_of_mem_Dbar` |
| Section 5.2 (`main.tex:252–271`, Eqs. (1)–(2)): abnormal-final-block probability bound | `card_abnormalSubblocks_le`, `prob_abnormalFinal_le` |
| Section 5.2 (`main.tex:273–284`): sparse-stage count and encoding probability at $u = 2^{2^{n^3}}$ | `card_sparseStages_ge`, `prob_sparseHits_le`, `largeUniverse_hierarchical_prob_le`, `exists_largeUniverse_distribution` |
| Main Theorem (Sections 1–5 & Remark 1): tight lower bounds for deterministic and randomized MMPHFs | `deterministic_mmphf_lower_bound`, `randomized_mmphf_lower_bound`, `deterministic_mmphf_nonvacuous`, `randomized_mmphf_nonvacuous` |

## Formalization Notes

Three minor technical points in the compiled source (`arXiv:2403.07760`) required slight quantitative refinements during formalization; in each case, the sharp repaired statement is proved unconditionally and all main theorems of the paper remain completely intact.

1. **Odd $n$ sparse-stage threshold in Section 5.2 (`main.tex:274`, `arXiv:2403.07760`)**:
   In the analysis of a normal final block $[b_n..b'_n)$, the text states that a correctly encoded sequence must satisfy $x_i \in \bar{S}^i$ for at least $\frac{n}{2}$ stages $i \in [1..n)$, arguing that otherwise $[b_n..b'_n)$ would be dense for at least $\frac{n}{2}$ colors from $[1..n)$ and have no room left for color $n$. When $n = 2m + 1$ is odd, however, having $m = \frac{n-1}{2}$ dense colors in $[1..n)$, each occupying a $\frac{2}{n}$ fraction of $[b_n..b'_n)$, leaves a $1 - \frac{2m}{n} = \frac{1}{n} > 0$ fraction available for color $n$. Consequently, an encoded sequence with a normal final block can have exactly $\lfloor n / 2 \rfloor = \frac{n-1}{2} < \frac{n}{2}$ sparse stages. This is verified concretely at $n = 113$ by `Papers.arxiv_2403_07760.odd_n_sparse_stages_counterexample` (56 sparse stages $< 113 / 2$, with a periodic coloring encoding the sampled sequence and a normal final block). The sharp lower bound $\lfloor n / 2 \rfloor \le |\mathrm{sparseStages}|$ is proved for all $n \ge 2$ in `Papers.arxiv_2403_07760.card_sparseStages_ge` and yields the exact same asymptotic probability bound $n^{-\Omega(n)}$ in `largeUniverse_hierarchical_prob_le` and both main lower bounds.

2. **Variable-length bitstring count in Remark 1 (`main.tex:167`, `arXiv:2403.07760`)**:
   Remark 1 defines $M$ as the set of memory contents $d^{r^*}(x) \in \{0,1\}^*$ of length at most $2d$ and writes $\frac{1}{2} \log |M| \le d$. Since the number of binary strings of length at most $\lfloor 2d \rfloor$ is $2^{\lfloor 2d \rfloor + 1} - 1$ rather than $2^{\lfloor 2d \rfloor}$, the inequality $\frac{1}{2} \log_2 |M| \le d$ can fail by up to $\frac{1}{2}$ (witnessed at $d = 1$ by `Papers.arxiv_2403_07760.remark1_bitstrings_le_count_counterexample`, where $|M| = 7$ and $\frac{1}{2}\log_2 7 > 1$). Using the exact bound $|M| \le 2^{\lfloor 2d \rfloor + 1} - 1 < 2^{2d + 1}$ gives $\frac{1}{2} \log_2 C - 1 \le d$ (`Papers.arxiv_2403_07760.randomized_space_lower_bound_of_encoding_prob_le`), preserving the $d = \Omega(\log C)$ conclusion and `randomized_mmphf_lower_bound`.

3. **Deterministic versus randomized $\log\log u$ dependence in Section 2 (`main.tex:106, 108`, `arXiv:2403.07760`)**:
   Section 2 states the $O(n \log n)$ and $O(n \log\log\log u)$ MMPHF space upper bounds without recording an upper bound on $u$ in the deterministic model. As proved in `Papers.arxiv_2403_07760.deterministic_space_lower_bound_loglog_u`, any deterministic $S$-bit MMPHF on $[0..u)$ with $2 \le n \le u$ must satisfy $\log_2 \log_2 u - \log_2 \log_2 n \le S$ (since a family of $2^S$ colorings with $n$ colors can distinguish at most $n^{2^S}$ elements of $[0..u)$ by their color-profile vectors). Hence deterministic MMPHFs necessarily carry an additive $\Omega(\log\log u)$ term once $u$ exceeds $2^{2^{O(n \log n)}}$, whereas randomized MMPHFs with a free random tape (Remark 1) eliminate it completely via random hashing. Both forms are formalized: `deterministic_mmphf_upper_bound` (for all $2 \le n < u$ with $+ O(\log\log u)$), `deterministic_mmphf_upper_bound_sharp_regime` (removing $+ O(\log\log u)$ on $u \le 2^{2^{n \lceil \log_2 n \rceil}}$), and `randomized_mmphf_upper_bound` (achieving $O(n \min\{\log\log\log \frac{u}{n}, \log n\})$ expected bits for all $2 \le n < u$ with no upper bound on $u$).
