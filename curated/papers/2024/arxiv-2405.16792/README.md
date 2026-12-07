# Formalization of *Laurel: Unblocking Automated Verification with Large Language Models* (`arXiv:2405.16792`)

## Source & Attribution

- **Title**: *Laurel: Unblocking Automated Verification with Large Language Models*
- **Author(s)**: Eric Mugnier, Emmanuel Anaya Gonzalez, Ranjit Jhala, Nadia Polikarpova, Yuanyuan Zhou
- **Copyright**: Copyright © 2024 Eric Mugnier, Emmanuel Anaya Gonzalez, Ranjit Jhala, Nadia Polikarpova, Yuanyuan Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16792 (`arXiv:2405.16792`; published in *Proc. ACM Program. Lang.* 9, OOPSLA1, Article 134, 2025, DOI `10.1145/3720499`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

*Laurel* is a systems and empirical program-verification paper introducing an LLM-based assertion-synthesis tool for Dafny together with the `DafnyGym` benchmark. This package formalizes the paper's mathematical and algorithmic components in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on upstream `Mathlib`, `Cslib`, and `CslibFrontier` carriers:

- **Section 4 — Sequence similarity (`Algorithm 1`, `SeqSim`, `main.tex:948-989`)**: Dynamic-programming implementation on top of `Cslib.Algorithms.Lean.EditDistance.GridDP`, exact equivalence with the literal 1-indexed prefix 2D table of Algorithm 1, optimal matching characterization over upstream Wagner–Fischer traces (`Cslib.Algorithms.Lean.EditDistance.EditScript`), range `[0, 1]`, symmetry, monotonicity, functoriality, score-`1` and score-`0` characterizations, and exact bridges to upstream `lcsLength`, `editDist Costs.indel`, and `editDist Costs.unit`.
- **Section 4 — Hierarchical proof similarity & example selection (`TokenSim`, `LineSim`, `ProofSim`, `main.tex:890-1088`)**: Token alphabet partitioning identifiers from non-identifier tokens, two-level hierarchical instantiation of `SeqSim`, exact invariance under arbitrary identifier renaming, score-`1` characterization up to identifier substitution, verification of the Figure 5a worked example (`LineSim(a₁, a₂) = 22 / 35`), and finite-bank demonstration example maximization.
- **Section 3 — Acyclic CFG assertion placeholder localization (`main.tex:782-889`)**: Acyclic Boogie intermediate-representation CFGs built on `Mathlib`'s `Digraph` and `Cslib`'s `Relation.Acyclic`, violations with optional faulty-branch annotations, candidate placeholder sets, partial-order and refinement properties, and the concrete 7-node `LemmaUnionSize` CFG running example (Figures 3–4).
- **Sections 1, 2, 3, 5 — Complete illustrative Dafny lemmas and assertion hints (`main.tex:369-378, 614-616, 793-805, 886, 1187-1200`)**: Faithful Lean 4 proofs of `LemmaCardinalityOfSet`, the string-decomposition assertion Eq. (1), `LemmaUnionSize`, and `SeqAddInequality`, using the exact assertion hints presented in the paper.

**Out of formal scope:** Empirical benchmark curation (`DafnyGym`, Section 5), GPT-4o experimental evaluations (RQ1–RQ3, Section 6, Appendix A), qualitative failure analysis, threats to validity, and truncated Dafny code snippets whose helper functions are not defined in the paper (`ParseDigitsAndDot` with undefined `ParseDecStr`, `SoundArith`, `LemmaFlattenConcat`, and Appendix B prompt transcripts).

## Modules

- `Papers/arxiv_2405_16792.lean` — Top-level umbrella importing all four submodules.
- `Papers/arxiv_2405_16792/SeqSim.lean` — Algorithm 1 (`SeqSim`), prefix-table equivalence, optimal Wagner–Fischer alignment characterization, algebraic/range properties, and upstream `EditDistance`/`LCS` bridges.
- `Papers/arxiv_2405_16792/ProofSim.lean` — `Token`, `tokenSim`, `lineSim`, `proofSim`, identifier-renaming invariance, Figure 5a verification (`22 / 35`), and `DemoExample` selection.
- `Papers/arxiv_2405_16792/Localization.lean` — `BoogieCFG`, `Violation`, `candidateLocations`, structural theorems, and the 7-node `LemmaUnionSize` CFG example.
- `Papers/arxiv_2405_16792/DafnyExamples.lean` — `lemmaCardinalityOfSet`, `parseDigitsAndDot_assertion`, `lemmaUnionSize`, and `seqAddInequality` with their assertion hints.

## Source Correspondence

| Paper reference (`main.tex`) | Lean declaration (`Papers.arxiv_2405_16792`) |
| :--- | :--- |
| §1, `LemmaCardinalityOfSet` (`L369–378`) | `lemmaCardinalityOfSet_assertion`, `lemmaCardinalityOfSet` |
| §2, Eq. (1) `\label{eq:helper}` (`L614–616`) | `parseDigitsAndDot_assertion` |
| §3, `LemmaUnionSize` & assertion (`L793–805, 886`) | `lemmaUnionSize_assertion`, `lemmaUnionSize` |
| §3, Acyclic Boogie CFG & placeholder localization (`L836–875`) | `BoogieCFG`, `Violation`, `candidateLocations`, `candidateLocations_subset_ancestors`, `candidateLocations_nonempty`, `candidateLocations_faultyBranch_subset` |
| §3, Fig. 3–4 running example (`L842–888`) | `unionSizeCFG`, `unionSize_candidates_without_faultyBranch`, `unionSize_candidates_with_faultyBranch`, `localization_nonvacuity` |
| §4, Algorithm 1 `SeqSim` (`L948–967`) | `seqSimDP`, `seqSimScore`, `seqSimPrefixDP`, `seqSim`, `seqSimPrefixDP_eq_seqSimScore` |
| §4, Optimal matching & `[0, 1]` properties (`L969–975`) | `isGreatest_seqSimScore_editScript`, `seqSim_mem_Icc`, `seqSim_comm`, `seqSim_self`, `seqSim_eq_one_iff`, `seqSim_eq_one_iff_forall₂`, `seqSim_eq_zero_iff` |
| §4, Relation to edit distance (`L977–988`) | `seqSimScore_kronecker_eq_lcsLength`, `seqSim_kronecker_eq_editDist_indel`, `one_sub_editDist_unit_div_le_seqSim`, `seqSim_kronecker_eq_one_sub_editDist_unit_of_sublist`, `seqSim_eq_one_sub_matchingDist`, `seqSim_kronecker_ne_one_sub_editDist_counterexample` |
| §4, `TokenSim`, `LineSim`, `ProofSim` & renaming invariance (`L919, 990–1003`) | `Token`, `tokenSim`, `lineSim`, `proofSim`, `lineSim_rename`, `proofSim_rename`, `lineSim_eq_one_iff`, `proofSim_eq_one_iff`, `proofSim_nonvacuity` |
| §4, Fig. 5a worked example (`L1005–1017, 1067–1075`) | `fig5aLine1`, `fig5aLine2`, `fig5a_lineSim` |
| §4, Example selection (`L894–909`) | `DemoExample`, `exampleSim`, `exampleSim_rename`, `exists_max_exampleSim` |
| §5, `SeqAddInequality` (`L1187–1200`) | `seqAddInequality_same_prefix_assertion`, `seqAddInequality_diff_index_assertion`, `seqAddInequality` |

## Formalization Notes

1. **Element-similarity domain signature (`main.tex:979`, `arXiv:2405.16792`)**: The text writes $\sigma \colon \Sigma \to [0, 1]$, whereas Algorithm 1 (`main.tex:960`) evaluates $\sigma(s_1[i], s_2[j])$ and the Kronecker specialization (`main.tex:982`) writes $\sigma(a, b)$. The formalization uses the intended binary signature `σ : α → α → ℝ`.
2. **Empty-sequence normalization boundary (`main.tex:964, 970`, `arXiv:2405.16792`)**: When both inputs are empty ($s_1 = s_2 = \varepsilon$), $\max(|s_1|, |s_2|) = 0$, so the ratio $\mathrm{dp}[n][m] / \max\{n, m\}$ in Algorithm 1 becomes $0/0$ (evaluating to `0` under Lean's totalized real division; see `Papers.arxiv_2405_16792.lineSim_nil_nil_and_proofSim_empty_line`). Accordingly, the score-`1` and score-`0` characterizations (`seqSim_self`, `seqSim_eq_one_iff`, `seqSim_eq_one_iff_forall₂`, `seqSim_eq_zero_iff`, `lineSim_self`, `lineSim_eq_one_iff`, `proofSim_self`, `proofSim_eq_one_iff`) include explicit nonemptiness hypotheses (`s₁ ≠ [] ∨ s₂ ≠ []`, and nonempty constituent lines for `proofSim`).
3. **Relationship between Algorithm 1 (`SeqSim`) and normalized edit distance (`main.tex:981-988`, `arXiv:2405.16792`)**: The explanatory discussion in Section 4 writes $\mathcal{S}_\sigma(s_1, s_2) = 1 - d / \max(|s_1|, |s_2|)$ and notes that standard string edit distance corresponds to $\sigma(a, b) = 1$ if $a = b$ and $0$ otherwise. Under this Kronecker specialization, Algorithm 1's DP table computes the longest common subsequence length (`seqSimScore_kronecker_eq_lcsLength`), yielding three precise relationships:
   - Exact equality with `1 - d / max(|s₁|, |s₂|)` holds for the complementary matching distance `matchingDist σ s₁ s₂ := max(|s₁|, |s₂|) - seqSimScore σ s₁ s₂` (`seqSim_eq_one_sub_matchingDist`), and in terms of insertion–deletion edit distance (`Cslib.Algorithms.Lean.EditDistance.editDist Costs.indel`) the exact identity is `seqSim kroneckerSim s₁ s₂ = (|s₁| + |s₂| - editDist Costs.indel s₁ s₂) / (2 * max(|s₁|, |s₂|))` (`seqSim_kronecker_eq_editDist_indel`).
   - Against standard unit-cost Levenshtein edit distance (`editDist Costs.unit`), the inequality `1 - editDist Costs.unit s₁ s₂ / max(|s₁|, |s₂|) ≤ seqSim kroneckerSim s₁ s₂` holds for all nonempty pairs (`one_sub_editDist_unit_div_le_seqSim`), with equality whenever one sequence is a subsequence of the other (`seqSim_kronecker_eq_one_sub_editDist_unit_of_sublist`).
   - Strict inequality can occur when substitutions and transpositions interact: on `s₁ = [false, true]` and `s₂ = [true, false]`, `seqSim kroneckerSim s₁ s₂ = 1 / 2`, whereas `1 - editDist Costs.unit s₁ s₂ / 2 = 0` and `1 - editDist Costs.indel s₁ s₂ / 2 = 0` (`Papers.arxiv_2405_16792.seqSim_kronecker_ne_one_sub_editDist_counterexample`).
4. **Figure 5a tokenization convention (`main.tex:1010, 1013, 1074-1075`, `arXiv:2405.16792`)**: The reported similarity `22 / 35` for the two assertion lines in Figure 5a corresponds to tokenizing the slice operator `..` as two `.` tokens, yielding lengths `26` and `35` with an optimal matching of `22` tokens (`Papers.arxiv_2405_16792.fig5a_lineSim`).
