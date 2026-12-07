# Optimal-Hash Exact String Matching Algorithms (`arXiv:2303.05799`)

Lean 4 formalization of Thierry Lecroq, *Optimal-Hash Exact String Matching Algorithms*
(`arXiv:2303.05799`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Optimal-Hash Exact String Matching Algorithms*
- **Author(s)**: Thierry Lecroq
- **Copyright**: Copyright © 2023 Thierry Lecroq (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.05799 (`arXiv:2303.05799`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, properties, algorithms, and exactness
theorems from Sections 1, 2, and 3.1 of `main.tex` (`arXiv:2303.05799`):

- The HASH-`q` shift function, executable `Array ℕ` shift table, post-match shift `sh`, and
  exactness/termination of the window-scanning search (`main.tex:65-141`).
- The suffix-array and Longest Common Prefix (LCP) array characterization of repeat-free
  `q`-grams, the SA+LCP lower bound on minimal unique-hash `q`-gram length, and the terminating
  increment search `findOptimalQ` (`main.tex:108-114`, `main.tex:142-149`).
- Explicit injective perfect hash functions for `q = 1` (table size `σ`, `256` on bytes),
  `q = 2` (table size `σ * σ`, `65536` on bytes), and general base-`σ` `q`-grams (size `σ ^ q`),
  together with the candidate check reduction theorem saving `q` character comparisons per
  candidate window (`main.tex:151-164`).
- The six algorithms `HASH3`, `HASH5`, `HASH8`, `OHASH1`, `OHASH2`, and `OHASH3`, proving that
  `OHASH1`, `OHASH2`, and `OHASH3` are total and exact for every nonempty pattern of any length
  `m ≥ 1` (`main.tex:106-114`, `main.tex:178-192`).

Sections 3.2–3.3 (Tables 1–9 and Figures 1–9) report empirical C runtime timings on the SMART
benchmark suite and are not mathematical theorems; accordingly, they are outside the scope of
formal proof.

## Modules and Main Results

| Module | Source Reference (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2303_05799.Defs` | §1–§2 (`main.tex:65-141`) | `qGram`, `HasDistinctQGrams`, `HasDistinctQGramHashes`, `shiftValue`, `conservativeShiftValue`, `buildShiftTable`, `getElem_buildShiftTable`, `shiftValue_eq_zero_iff`, `shiftValue_safe`, `postMatchShift`, `postMatchShift_safe`, `postMatchShift_eq_max_of_hasDistinctQGramHashes` |
| `Papers.arxiv_2303_05799.OptimalQ` | §2 (`main.tex:108-111`, `142-149`) | `maxLcp`, `maxLcp_eq_kasai_foldl`, `qLowerBound`, `hasDistinctQGrams_iff_maxLcp_lt`, `qLowerBound_le_of_hasDistinctQGramHashes`, `findOptimalQ`, `findOptimalQ_spec`, `findOptimalQ_eq_qLowerBound_of_injOn` |
| `Papers.arxiv_2303_05799.Search` | §2, §3.1 (`main.tex:125-164`, `178-192`) | `hashSearch`, `mem_hashSearch_iff`, `hashSearch_eq_kmpMatches`, `perfectHash1`, `perfectHash2`, `perfectHashBase`, `bytePerfectHash1`, `bytePerfectHash2`, `isMatchAt_iff_prefix_eq_of_shiftValue_eq_zero`, `perfectHashSearch`, `mem_perfectHashSearch_iff`, `perfectHash_candidate_slice_size`, `hash3`, `hash5`, `hash8`, `ohash1`, `ohash2`, `ohash3`, `ohash1_eq_kmpMatches`, `ohash2_eq_kmpMatches`, `ohash3_eq_kmpMatches` |
| `Papers.arxiv_2303_05799.FormalizationNotes` | §2 (`main.tex:130-133`, `139-140`, `160`) | `literalShiftFormula`, `literalShiftFormula_rightmost_eq`, `counterexample_literalShiftFormula_ne_zero`, `counterexample_conservativeDefault_zero_at_q_eq_m`, `literalPostMatchIdx_hits_rightmost`, `length_rightSlice_off_by_one`, `postMatchIdx_empty_of_hasDistinctQGramHashes`, `counterexample_literalPerfectHashZero`, `witness_ohash_q1`, `witness_ohash_q2`, `witness_ohash_mid`, `witness_ohash_hash8_fallback`, `witness_ohash_short_pattern` |

## Upstream Libraries Reused

- `CslibFrontier.Algorithms.Lean.KMP.Search`: `Cslib.Algorithms.Lean.KMP.IsMatchAt`,
  `Cslib.Algorithms.Lean.KMP.kmpMatches`, `Cslib.Algorithms.Lean.KMP.mem_kmpMatches_iff`,
  `Cslib.Algorithms.Lean.KMP.pairwise_lt_kmpMatches`.
- `CslibFrontier.Algorithms.Lean.SuffixArray.Basic`:
  `Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray`,
  `Cslib.Algorithms.Lean.SuffixArray.suffixArray`,
  `Cslib.Algorithms.Lean.SuffixArray.isSuffixArray_suffixArray`,
  `Cslib.Algorithms.Lean.SuffixArray.lcpArray`.
- `CslibFrontier.Algorithms.Lean.SuffixArray.Kasai`:
  `Cslib.Algorithms.Lean.SuffixArray.kasai`,
  `Cslib.Algorithms.Lean.SuffixArray.kasai_eq_lcpArray`.
- `CslibFrontier.Foundations.Data.List.CommonPrefix` and
  `CslibFrontier.Foundations.Data.List.FoldMax`: `List.lcpLen` and `List.foldl` maximum lemmas.

## Formalization Notes

Three literal formula/index discrepancies appear in the prose display equations of Section 2 of
`arXiv:2303.05799` (`main.tex`). Each is a minor indexing slip between start-indexed and
end-indexed `q`-grams (or a typographical omission) and admits a sharp repair under which all
algorithms and downstream properties hold unconditionally. Compiling counterexample witnesses for
each note are proved in `Papers.arxiv_2303_05799.FormalizationNotes` under standard Lean axioms.

1. **HASH-`q` shift formula offset and boundary default (`main.tex:130-133`, `arXiv:2303.05799`)**:
   The display equation writes `shift[c] = m - 1 - i` with
   `i = max { 0 ≤ j ≤ m - q + 1 | h(x[j .. j + q - 1]) = c }` and default `m - q`.
   - For valid `q`-gram start indices `0 ≤ j ≤ m - q` (at `j = m - q + 1`, the slice
     `x[j .. j + q - 1]` extends to index `m`, outside `x[0 .. m - 1]`), the expression
     `m - 1 - i` evaluates to `q - 1` at the rightmost `q`-gram `i = m - q` and is strictly
     positive whenever `q ≥ 2`, so the candidate-check condition `shift[h(u)] = 0` (`main.tex:138`)
     never triggers (`Papers.arxiv_2303_05799.literalShiftFormula_rightmost_eq`,
     `Papers.arxiv_2303_05799.literalShiftFormula_pos_of_two_le_q`,
     `Papers.arxiv_2303_05799.counterexample_literalShiftFormula_ne_zero`). The intended formula
     under start indexing is `m - q - i` (which coincides with `m - 1 - k` for right-endpoint index
     `k = i + q - 1`).
   - At the boundary `q = m` (which occurs whenever `findOptimalQ = m`, e.g., `x = #[1, 1]`), the
     default value `m - q` equals `0`, causing non-occurring `q`-gram hashes to receive shift `0`
     (`Papers.arxiv_2303_05799.counterexample_conservativeDefault_zero_at_q_eq_m`), violating
     both positive shift progress and the perfect-hashing implication
     `shift[h(u)] = 0 → u = x[m - q .. m - 1]`. Replacing the default with the maximal safe shift
     `m - q + 1` restores `shiftValue x q h c = 0 ↔ c = h (qGram x (m - q) q)` for all
     `1 ≤ q ≤ m`, while the conservative default `m - q` (`conservativeShiftValue`) is proved safe
     whenever `q < m` (`Papers.arxiv_2303_05799.conservativeShiftValue_safe`).

2. **Post-match shift `sh` range, slice length, and empty-set fallback (`main.tex:139-140`, `arXiv:2303.05799`)**:
   The text defines `sh = m - 1 - i` with
   `i = max { 0 ≤ j ≤ m - q | h(x[j .. j + q - 1]) = h(x[m - q + 1 .. m - 1]) }`.
   - The slice `x[m - q + 1 .. m - 1]` has length `q - 1` rather than `q`
     (`Papers.arxiv_2303_05799.length_rightSlice_off_by_one`), whereas `main.tex:162` writes
     the intended `q`-gram `x[m - q .. m - 1]`.
   - Maximizing over the inclusive range `0 ≤ j ≤ m - q` always hits `i = m - q` itself
     (`Papers.arxiv_2303_05799.literalPostMatchIdx_hits_rightmost`), yielding a zero shift under
     the repaired offset `m - q - i`. Restricting to strictly preceding positions `0 ≤ j < m - q`
     leaves the set empty whenever all `q`-grams of `x` have distinct hashes (the OHASH invariant),
     requiring the explicit positive fallback `m - q + 1`
     (`Papers.arxiv_2303_05799.postMatchIdx_empty_of_hasDistinctQGramHashes`,
     `Papers.arxiv_2303_05799.postMatchShift_pos`, `Papers.arxiv_2303_05799.postMatchShift_safe`).

3. **Perfect-hashing candidate condition (`main.tex:160`, `arXiv:2303.05799`)**:
   Line 160 writes `if h(y[j .. j + q - 1]) = 0` rather than `if shift[h(y[j .. j + q - 1])] = 0`.
   For an injective hash function such as `perfectHash1` on `Fin 256`, `h(y[j .. j]) = 0` merely
   indicates the `0`-th alphabet symbol and does not imply `y[j .. j] = x[m - 1 .. m - 1]`
   (`Papers.arxiv_2303_05799.counterexample_literalPerfectHashZero`). Under the intended trigger
   `shiftValue x q h (h (qGram y j q)) = 0`, injectivity of `h` implies
   `qGram y j q = qGram x (m - q) q` (`Papers.arxiv_2303_05799.qGram_eq_of_shiftValue_eq_zero_of_injOn`)
   and reduces exact match verification to the `(m - q)`-character prefix check
   (`Papers.arxiv_2303_05799.isMatchAt_iff_prefix_eq_of_shiftValue_eq_zero`).
