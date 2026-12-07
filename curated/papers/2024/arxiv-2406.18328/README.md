# PDFA Distillation via String Probability Queries (`arXiv:2406.18328`)

Lean 4 formalization of the mathematical definitions, observation-tree algorithms, and convergence
theorems of Robert Baumgartner and Sicco Verwer, *PDFA Distillation via String Probability
Queries* (`arXiv:2406.18328`).

## Source & Attribution

- **Title**: *PDFA Distillation via String Probability Queries*
- **Author(s)**: Robert Baumgartner, Sicco Verwer
- **Copyright**: Copyright © 2024 Robert Baumgartner, Sicco Verwer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18328 (`arXiv:2406.18328`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all theoretical definitions, algorithms (Algorithms 1–7), the Figure 1
three-state PDFA example, the Section 3.2–3.3 consistency, mergeability, complete-basis, and
counterexample-parsing results, and the Appendix A.4 convergence results (Lemmas 1–3,
Equations (2)–(3), and Theorem 1) strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s. The empirical TAYSIR benchmark experiments
(Section 4, Tables 1–2) are outside the scope of formal proof.

All declarations live in `namespace Papers.arxiv_2406_18328` and build directly on
`Cslib.Automata.DA` (from `Cslib`) and `Mathlib` (`PMF`, `Finset`, `Filter.Tendsto`, `HasSum`,
`Summable`).

## Module Structure

- `Papers/arxiv_2406_18328.lean`: Root re-export module for `Papers.arxiv_2406_18328`.
- `Papers/arxiv_2406_18328/Defs.lean`: Section 2 definitions (`PDFA` extending `Cslib.Automata.DA`,
  `PDFA.pathProb`, `PDFA.stringProb`, `PDFA.IsProper`, `PDFA.IsEverywhereProper`,
  `PDFA.IsProper.toPMF`, `IsStringDist`, `prefixProb`, `PartialDA`,
  `PartialDA.IsObservationTree`, `PrefixTree`, and Algorithm 1 `PrefixTree.extendFringe` /
  `PrefixTree.fullTree`).
- `Papers/arxiv_2406_18328/ObservationTree.lean`: Section 3.1 Algorithms 2–5 (`initNode`,
  `initNodeLookahead`, `initNodeLiteral`, `updatePath`, `updatePathStrictAncestors`,
  `normalizeNode`, `dfsPathProb`, `dfsStopEst`, `dfsTransEst`, `dfsStringProb`, and explicit
  stack-machine `dfsStackStep`/`dfsStackRun`) and Appendix A.4 proofs (`lemma1_dfs_stringProb_eq`,
  `lemma2_root_stopEst_eq`, `lemma2_root_transEst_tendsto`, `lemma2_root_weight_sum_tendsto`,
  `lemma3_weight_tendsto`, `eq2_cylinder_chain_rule`, `eq3_sum_prefixProb_div`,
  `theorem1_pathProb_tendsto`, `theorem1_stopEst_tendsto`, `theorem1_transEst_tendsto`,
  `theorem1_pdfa`, and `theorem1_lookahead_pdfa`).
- `Papers/arxiv_2406_18328/Hypothesis.lean`: Section 3.2–3.3 hypothesis construction
  (`consistencyDist` Equation (1), `Consistent`, `Mergeable`, `blueFringe`, `IsCompleteBasis`,
  `IsCompleteBasis.toPDFA`, Algorithm 6 `chooseMergeOp` and `all_blue_mergeable_complete_basis`,
  `IsEquivalent`, `IsCounterexample`, `counterexample_hits_undefined`, `processCounterexample`,
  and Algorithm 7 `mainLoopStep` / `mainLoop_trees_exhausting`).
- `Papers/arxiv_2406_18328/Examples.lean`: Figure 1 three-state PDFA (`fig1PDFA`), unconditional
  joint-hypothesis non-vacuity witness (`nonvacuity_main_theorems`), and compiling counterexamples
  supporting the formalization notes below.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2, PDFA (`main.tex:82-86`) | `PDFA`, `PDFA.pathProb`, `PDFA.stringProb`, `PDFA.statePMF`, `PDFA.IsProper.toPMF` |
| Section 2, Observation tree & unique `X_{τ(q)}` (`main.tex:84`) | `PartialDA`, `PartialDA.IsObservationTree`, `PartialDA.IsObservationTree.unique_shortest_string`, `PrefixTree.toPartialDA_isObservationTree` |
| Figure 1, 3-state PDFA (`main.tex:89-119`) | `fig1PDFA`, `fig1PDFA_isEverywhereProper`, `fig1PDFA_pathProb_pos`, `fig1PDFA_sample_probs` |
| Algorithm 1, Extend fringe (`main.tex:146-166`) | `PrefixTree.extendFringeWith`, `PrefixTree.extendFringe`, `PrefixTree.fullTree`, `PrefixTree.iterate_extendFringe_root` |
| Algorithm 2 & Algorithm 3 (`main.tex:174-211`) | `NodeAttrs`, `updatePath`, `updatePathStrictAncestors`, `initNode`, `initNodeLookahead`, `initNodeLiteral`, `initNodes_repaired_weight`, `initNodes_lookahead_weight`, `initNodes_literal_weight` |
| Algorithm 4 & Algorithm 5 (`main.tex:213-257`) | `normalizeNode`, `dfsPathProb`, `dfsStopEst`, `dfsTransEst`, `dfsStringProb`, `dfsStackStep`, `dfsStackStep_preserves_invariant` |
| Equation (1), Consistency & Mergeability (`main.tex:265-273`) | `consistencyDist`, `consistencyDist_eq_pathProb`, `consistencyDist_self_eq_zero`, `Consistent`, `Mergeable`, `IsCompleteBasis`, `IsCompleteBasis.toPDFA` |
| Algorithm 6, Merge layer (`main.tex:275-307`) | `MergeOp`, `chooseMergeOp`, `chooseMergeOp_spec`, `all_blue_mergeable_complete_basis` |
| Section 3.3, Equivalence & Counterexample parsing (`main.tex:309-316`) | `IsEquivalent`, `IsCounterexample`, `counterexample_hits_undefined`, `processCounterexample`, `processCounterexample_strict_ssubset` |
| Algorithm 7, Main routine (`main.tex:317-347`) | `MainOutcome`, `mainLoopStep`, `mainLoop_trees_exhausting` |
| Lemma 1 (`main.tex:431-434`) | `lemma1_dfs_stringProb_eq`, `lemma1_dfs_stringProb_eq_of_isStringDist`, `lemma1_dfs_stringProb_eq_of_pdfa` |
| Lemma 2 (`main.tex:442-449`) | `lemma2_root_stopEst_eq`, `lemma2_root_transEst_tendsto`, `lemma2_root_weight_sum_tendsto` |
| Lemma 3 (`main.tex:453-456`) | `lemma3_weight_tendsto` |
| Equations (2)–(3) & Theorem 1 (`main.tex:464-484`) | `eq2_cylinder_chain_rule`, `eq3_sum_prefixProb_div`, `theorem1_pathProb_tendsto`, `theorem1_stopEst_tendsto`, `theorem1_transEst_tendsto`, `theorem1_pdfa`, `theorem1_lookahead_pdfa` |

## Formalization Notes

The following clarifications and repairs were verified under standard Lean axioms against the
source `main.tex` (`arXiv:2406.18328v1`), with Notes 1–4 each backed by a public compiling
counterexample theorem in `Papers/arxiv_2406_18328/Examples.lean`:

1. **Double counting in literal Algorithm 2 + Algorithm 3 (`main.tex:185, 201-208`) and sharp
   repairs for Lemmas 1–3 and Theorem 1 (`main.tex:431-467`).**
   In the literal pseudocode of Algorithm 2 (`main.tex:185`), `InitializeNode(q)` sets
   `m(q, a) ← P(x_q^A a)`, and subsequently when child `q' = τ(q, a)` is initialized, Algorithm 3
   (`UpdatePath`, `main.tex:201-208`) loops through all symbols `0 ≤ i < |x_{q'}^A|` and adds
   `P(x_q^A a)` to `m(q, a)` a second time (`initNodes_literal_weight` proves the exact identity
   `m_lit(q, a) = repairedWeight(q, a) + P(x_q^A a)`).
   - *Counterexample to Lemma 1:* `Papers.arxiv_2406_18328.literal_alg23_refutes_lemma1` constructs
     a 5-state proper PDFA (`cexLemma1PDFA`, with `P(aa) = 1/2`, `P(aaa) = 1/6`, `P(b) = 1/3`) on
     which literal Algorithms 2–5 on `fullTree 3` yield `π_lit(q_{aa}) = 1`, zeroing the outgoing
     transition and giving `π_lit(aaa) = 0 ≠ 1/6 = P(aaa)`.
   - *Counterexample to Lemmas 2–3 and Theorem 1:*
     `Papers.arxiv_2406_18328.literal_alg23_refutes_lemma2_lemma3_theorem1` constructs a 3-state
     everywhere-proper PDFA (`cexLiteralLimitPDFA`, with `P(a) = 1/2`, `P(bb) = 1/2`) on which for
     every depth `d ≥ 2`, literal Algorithms 2–5 yield `m_lit(q₀, a) = 1 ≠ 1/2`,
     `π_lit(q₀, a) = 2/3 ≠ 1/2`, and an exploding stopping estimate `π_lit(q_{bb}) = 3/2 > 1` that
     does not converge to `1`.
   - *Sharp repairs:* Either (a) **Repair 1** (`initNode`, yielding `repairedWeight`): initializing
     `m(q, a) ← 0` in Algorithm 2, or (b) **Lookahead Repair 2** (`initNodeLookahead`, yielding
     `lookaheadWeight`): keeping `m(q, a) ← P(x_q^A a)` while restricting Algorithm 3 to strict
     non-parent ancestors `0 ≤ i < |x_q^A| - 1`, removes the double count. Under Repair 1
     (`repairedWeight`), Lemma 1 (`lemma1_dfs_stringProb_eq`), Lemma 2
     (`lemma2_root_transEst_tendsto`), Lemma 3 (`lemma3_weight_tendsto`), Theorem 1
     (`theorem1_pdfa`), and the stopping-estimate bound `0 ≤ π(q) ≤ 1` (`dfsStopEst_le_one`) are
     all proved in Lean for every finite prefix tree and every exact sub-probability teacher `P`.
     For Lookahead Repair 2 (`lookaheadWeight`), only asymptotic convergence
     (`theorem1_lookahead_pdfa`) is proved in Lean: while Lemma 1 and `0 ≤ π(q) ≤ 1` hold for
     Repair 2 on full prefix trees, both fail on non-full prefix trees (for example, on
     `T = {[], [0], [0, 0], [0, 0, 0]}` with `P([1]) = 1/2`, `P([0, 1]) = 1/4`, `P([0, 0]) = 1/6`,
     `P([0, 0, 0]) = 1/12`, lookahead weights on non-tree siblings `[1]` and `[0, 1]` yield
     `π([0, 0]) = 1` and `π([0, 0, 0]) = 0 ≠ 1/12`, refuting Lemma 1; shifting to
     `P([0, 0]) = 1/5`, `P([0, 0, 0]) = 1/20` additionally yields `π([0, 0]) = 6/5 > 1`).

2. **Positive prefix-probability condition in Theorem 1 (`main.tex:466`).**
   Because `ExtendFringe` creates nodes for every `a ∈ Σ`, a proper PDFA may contain transitions
   with `π(q, a) = 0`, producing observation-tree nodes `x` with `P(x Σ*) = 0` whose true target
   parameters cannot be identified from string probability queries alone.
   - *Counterexample:* `Papers.arxiv_2406_18328.theorem1_requires_pos_pathProb` constructs a
     2-state everywhere-proper PDFA (`cexZeroBranchPDFA`) where child `[0]` has `pathProb [0] = 0`
     and true stopping probability `1`, yet `dfsStopEst` stays `0` for all depths `d`.
   - *Sharp repair:* Adding `0 < prefixProb P x` (equivalently `0 < A.pathProb x` on an
     everywhere-proper PDFA) suffices for `theorem1_stopEst_tendsto`, `theorem1_transEst_tendsto`,
     and `theorem1_pdfa`, while path probabilities converge unconditionally for all `x ∈ Σ*`
     (`theorem1_pathProb_tendsto`).

3. **Properness of the target PDFA (`main.tex:86, 444, 466`).**
   The local state-sum constraint `∑ a, π(q, a) + π(q) = 1` (`main.tex:86`) permits improper PDFAs
   whose probability mass escapes to infinite strings (`∑' x, π(x) < 1`).
   - *Counterexample:* `Papers.arxiv_2406_18328.lemma2_requires_proper_pdfa` exhibits the 1-state
     improper PDFA (`cexImproperPDFA`, `π(q₀) = 0, π(q₀, a) = 1`), where `P(x) = 0` for all finite
     strings `x` and `dfsTransEst` stays `0` instead of converging to `1`.
   - *Sharp repair:* Assuming `IsStringDist P` (`HasSum P 1`) for Lemmas 2–3 and
     `PDFA.IsEverywhereProper` for `theorem1_pdfa` (guaranteed whenever stopping probabilities have
     a positive lower bound, `PDFA.isEverywhereProper_of_stopProb_pos_lower_bound`) yields exact
     convergence. Note that `PDFA.IsProper` together with `0 < A.pathProb x` already suffices for
     convergence at `x`, whereas `theorem1_pdfa` assumes the stronger `PDFA.IsEverywhereProper`
     hypothesis uniformly across states.

4. **Minimum-score guard in literal Algorithm 6 (`main.tex:284, 287`).**
   In Algorithm 6 (`main.tex:284-290`), `s_min` is initialized to `0` and updated only when
   `score(q, q') < s_min` (with `score(q, q') = d(q', q) ≥ 0` from Equation (1)), which cannot be
   satisfied.
   - *Counterexample:* `Papers.arxiv_2406_18328.literal_alg6_rejects_zero_error_merge` shows that
     even the zero-error self-merge `d([], []) = 0` on `fig1PDFA` is rejected by
     `literalAlg6Admits`.
   - *Sharp repair:* `chooseMergeOp` implements the prose specification (`main.tex:273`) of
     choosing a mergeable red node minimizing `consistencyDist` (`chooseMergeOp_spec`).

5. **Display typo in Equation (2) (`main.tex:474-476`).**
   In the proof of Theorem 1, Equation (2) writes `P(a | q₁) = P(a | y Σ*) · P(y Σ*)`, whereas the
   right-hand side is the cylinder probability `P(y a Σ*)` rather than the conditional probability
   `P(a | q₁)` (matching its subsequent use in Equation (3)). The formalization proves the
   corrected cylinder chain rule in `eq2_cylinder_chain_rule`
   (`Papers/arxiv_2406_18328/ObservationTree.lean`).
