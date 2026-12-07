# Generalized Weight Structure of Polar Codes: Selected Template Polynomials (`arXiv:2601.10362v1`)

## Source & Attribution

- **Title**: *Generalized Weight Structure of Polar Codes: Selected Template Polynomials*
- **Author(s)**: Mohammad Rowshan, Vlad-Florin Dragoi
- **Copyright**: Copyright © 2026 Mohammad Rowshan, Vlad-Florin Dragoi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10362 (`arXiv:2601.10362v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of `arXiv:2601.10362v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All sound mathematical definitions, lemmas, propositions, corollaries, examples, and proofs in the compiled source (`ISIT26_Characterization_Framework_short2.tex`) are formalized inside `namespace Papers.arxiv_2601_10362` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`InformationTheory.monomialEval`, `InformationTheory.monomialCode`, `InformationTheory.IsDecreasingMonomialSet`, `InformationTheory.lowerTriangularAffineSubgroup`, `InformationTheory.monomialFreedom`, `TauCeti.reedMullerCode`, and `Set.hammingMinDist`).

Two compiled enumeration claims (Proposition 2 in full generality and Proposition 3 at $\ell = 0$) are formally refuted under standard Lean axioms with standing-hypothesis non-vacuity witnesses, and sharp repaired theorems (`blockSeparatedKTuples` for $r \ge 2$ in Proposition 2, and all $\ell \ge 1$ seeds for $r \ge 2$ in Proposition 3) are proved in full; Lemma 4 is repaired by restoring the proof-required hypothesis $j \in \mathrm{ind}(f)$ and paired with an exact $j \notin \mathrm{ind}(f)$ formula and counterexample. See `## Refuted Key Results` and `## Formalization Notes` below.

## Refuted Key Results

- **Proposition 2 (Section V-B, Eq. (13), Appendix H, `arXiv:2601.10362v1`)** — formally refuted under all standing and local hypotheses in `Papers.arxiv_2601_10362.prop_two_ordered_overcount_disproof` (ordered-tuple $k!$ overcount) and `Papers.arxiv_2601_10362.prop_two_interlaced_stabilizer_disproof` (interlaced-support stabilizer collision even for unordered $k$-sets), with standing-hypothesis non-vacuity witness `Papers.arxiv_2601_10362.disjointKSumEnum_nonvacuity` and sharp block-separated enumeration `Papers.arxiv_2601_10362.card_biUnion_tupleLocalLtaOrbit_blockSeparated` ($r \ge 2$). No compiled downstream claims in `ISIT26_Characterization_Framework_short2.tex` depend on Proposition 2.
- **Proposition 3 at $\ell = 0$ (Section V-B, Eq. (14), Appendix I, `arXiv:2601.10362v1`)** — the $\ell = 0$ orbit-size, orbit-disjointness, and overall Eq. (14) summation claims are formally refuted under all standing and local hypotheses in `Papers.arxiv_2601_10362.nestedRankLDegDrop_ell_zero_orbit_counterexample` and `Papers.arxiv_2601_10362.prop_three_ell_zero_enum_disproof`, with standing-hypothesis non-vacuity witness `Papers.arxiv_2601_10362.nestedRankLDegDrop_nonvacuity`, exact $\ell = 0$ orbit formula `Papers.arxiv_2601_10362.card_ltaOrbit_nestedSeedPoly_empty`, and full general proof of Proposition 3 for all $r \ge 2$ and $\ell \ge 1$ in `Papers.arxiv_2601_10362.card_ltaOrbit_nestedSeedPoly_of_nonempty`, `Papers.arxiv_2601_10362.disjoint_ltaOrbit_nestedSeedPoly_of_nonempty`, `Papers.arxiv_2601_10362.card_nestedRankLDegDropCodewords`, and `Papers.arxiv_2601_10362.card_nestedRankLDegDropCodewords_all_nonempty`. No compiled downstream claims in `ISIT26_Characterization_Framework_short2.tex` depend on $\ell = 0$ Proposition 3.

## Formalization Notes

During formalization of `ISIT26_Characterization_Framework_short2.tex` (`arXiv:2601.10362v1`), the following three statement discrepancies were identified and verified with compiling counterexamples under standard Lean axioms.

### 1. Missing Support Hypothesis $j \in \mathrm{ind}(f)$ in Lemma 4

- **Location**: Section IV, Lemma 4 (Equation (11)), and proofs in Appendices D and E (`arXiv:2601.10362v1`).
- **Note**: Lemma 4 considers $P(X) = f(X) + (X_j + 1) g(X)$ under the hypothesis $\mathrm{ind}(g) \cap (\mathrm{ind}(f) \cup \{j\}) = \varnothing$ and states $\mathrm{wt}(\mathrm{ev}(P)) = d(1 + 2^{r - s - 1})$, omitting the condition $j \in \mathrm{ind}(f)$. In the proofs in Appendices D and E, the disjointness of $\mathrm{supp}(f)$ and $\mathrm{supp}((X_j + 1) g)$ relies on $f(X) = 1$ forcing $X_j = 1$, which holds if and only if $j \in \mathrm{ind}(f)$. When $j \notin \mathrm{ind}(f)$, the two supports intersect on a subcube of size $2^{m - (r + s + 1)}$, so inclusion-exclusion gives
  $$\mathrm{wt}\bigl(\mathrm{ev}(P)\bigr) = 2^{m - r} + 2^{m - s - 1} - 2^{m - r - s}.$$
- **Counterexample and formalization**: For $m = 4$, $f = X_0 X_1$ ($r = 2$), $g = X_2$ ($s = 1$), and $j = 3 \notin \mathrm{ind}(f)$, all stated hypotheses hold while $\mathrm{wt}(\mathrm{ev}(P)) = 6 \neq 8 = 2^{4 - 2}(1 + 2^{2 - 1 - 1})$. Formalized in `Papers/arxiv_2601_10362/WeightTemplates.lean` via `hammingNorm_complFlipEval_rat_of_mem` (repaired statement with `j ∈ f`), `hammingNorm_complFlipEval_of_notMem` (exact formula for `j ∉ f`), `complFlipEval_notMem_counterexample`, and downstream Corollary 1 Case 2 (`hammingNorm_nested_complFlipEval_deg_sub_one`).

### 2. Ordered-Tuple $k!$ Overcount and Interlaced-Support Collisions in Proposition 2

- **Location**: Section V-B, Proposition 2 (Equation (13)), and Appendix H (`arXiv:2601.10362v1`).
- **Note**:
  1. $\mathcal{F}_{k,r}(\mathcal{I})$ is defined as the set of **ordered** $k$-tuples $F = (f_1, \dots, f_k)$ of pairwise disjoint degree-$r$ monomials in $\mathcal{I}$. Permuting the $k$ coordinates of $F$ yields the exact same set of polynomial sums $\sum_{i=1}^k (A_i, b_i) \cdot f_i$, overcounting each unordered $k$-set by $k!$.
  2. Appendix H asserts that for every pairwise-disjoint tuple $F$, the product local stabilizer $\mathrm{Stab}_{\mathcal{A}_{\mathrm{low}}}(F)$ is trivial because monomials in $(A_i, b_i) \cdot f_i$ have supports contained in $\mathrm{ind}(f_i)$. However, lower-triangular entries $b_{a, u}$ ($u < a$, $u \notin \mathrm{ind}(f_i)$) can introduce variables $u \in \mathrm{ind}(f_j)$ from other components; when supports interlace, cross-terms can cancel in $\mathbb{F}_2$ (and for $r = 1$, constant translation shifts $(x_{a_1} + 1) + (x_{a_2} + 1) = x_{a_1} + x_{a_2}$ also collide). Triviality of the product stabilizer and orbit disjointness hold unconditionally when $r \ge 2$ and the blocks are separated ($\max \mathrm{ind}(f_i) < \min \mathrm{ind}(f_{i+1})$).
- **Counterexamples and formalization** (`Papers/arxiv_2601_10362/Enumeration.lean`):
  1. Ordered overcount: `disjointKSumEnum_ordered_overcount_counterexample` and `prop_two_ordered_overcount_disproof` on $\mathcal{I}_{\mathrm{RM}}(2, 4)$.
  2. Interlaced stabilizer collision: `disjointKSumEnum_interlaced_stabilizer_counterexample` and `prop_two_interlaced_stabilizer_disproof` on $\mathcal{I}_{\mathrm{RM}}(2, 4)$ with $f_1 = X_0 X_2$, $f_2 = X_1 X_3$.
  3. Non-vacuity and sharp repaired enumeration: `disjointKSumEnum_nonvacuity`, `tupleLocalLtaEval_injective_of_blockOrdered`, `card_tupleLocalLtaOrbit_of_blockOrdered`, `disjoint_tupleLocalLtaOrbit_of_blockOrdered`, and `card_biUnion_tupleLocalLtaOrbit_blockSeparated` on `blockSeparatedKTuples` for all $r \ge 2$.

### 3. Global LTA Orbit Size and Seed Disjointness at $\ell = 0$ in Proposition 3

- **Location**: Section V-B, Proposition 3 (Equation (14)), and Appendix I (`arXiv:2601.10362v1`).
- **Note**:
  1. For $\ell = 0$ ($S = \varnothing$), a seed $(h; \varnothing; x_j)$ defines the single monomial $P = h X_j$ of degree $r - 1$, whose exact global $\mathrm{LTA}(m, 2)$-orbit size is $2^{(r - 1) + \lvert\lambda_{h X_j}\rvert}$ rather than $2^{E(h; \varnothing; x_j)}$ (both under the $f_1 \cdots f_\ell = 1$ convention and under the head-constrained $\lvert\lambda_h(x_j)\rvert$ convention on $(\{1\}; \varnothing; x_0)$), and distinct factorizations of the same degree-$(r - 1)$ monomial yield identical orbits rather than pairwise disjoint orbits, causing Eq. (14) to overcount on $\mathcal{I}_{\mathrm{RM}}(3, 3)$.
  2. For all $r \ge 2$ and $\ell \ge 1$ (`seed.S.Nonempty`), hyperplane and head-stabilizer rigidity (`nestedSeedPoly_affine_hyperplane`, `head_eq_and_mem_headStabilizer_of_aglFuncRep_nestedSeedPoly`) reduce the problem to `SymplecticLTA` quadratic+linear seeds on the $m - (r - 2)$ complement coordinates, proving the exact orbit size $2^{E(h; S; x_j)}$, pairwise orbit disjointness, and Eq. (14) in full generality.
- **Counterexamples and formalization** (`Papers/arxiv_2601_10362/NestedEnumeration.lean`):
  - $\ell = 0$ disproofs: `card_ltaOrbit_nestedSeedPoly_empty`, `nestedRankLDegDrop_ell_zero_orbit_counterexample`, and `prop_three_ell_zero_enum_disproof`.
  - General $\ell \ge 1$ theorems ($r \ge 2$): `card_ltaOrbit_nestedSeedPoly_of_nonempty`, `disjoint_ltaOrbit_nestedSeedPoly_of_nonempty`, `card_nestedRankLDegDropCodewords`, and `card_nestedRankLDegDropCodewords_all_nonempty`, plus non-vacuity `nestedRankLDegDrop_nonvacuity` and explicit $\ell = 1, 2$ checks `card_ltaOrbit_nestedSeedPoly_sample` and `card_ltaOrbit_nestedSeedPoly_ell_two_lowerBound`.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2601_10362.lean` | Umbrella | Public root export of all formalization modules |
| `Papers/arxiv_2601_10362/MonomialCode.lean` | Section II | Boolean ring $\mathbb{R}_m$, evaluation isomorphism $\mathrm{ev}$, canonical `PaperLib` monomial codes $\mathcal{C}(\mathcal{I})$, `Set.hammingMinDist` $= 2^{m - r^+(\mathcal{C})}$, decreasing order $\preceq$, $\mathrm{LTA}(m, 2)$, partition weights $\lvert\lambda_f\rvert, \lvert\lambda_f(g)\rvert$, and single-monomial orbit size $2^{\deg(f) + \lvert\lambda_f\rvert}$ |
| `Papers/arxiv_2601_10362/GeneralWeight.lean` | Appendix A, Section III, Section IV | Parity inclusion-exclusion (Lemma 7), general factored-polynomial weight formula (Proposition 1), dyadic decomposition (Lemma 1), disjoint $k$-sum weights (Lemma 2), dyadic interval regimes (Remark 1), and Example 1 |
| `Papers/arxiv_2601_10362/WeightTemplates.lean` | Section IV, Appendices D–G | Rank-$\ell$ degree-drop weight (Lemma 3), complementary-flip weight with hypothesis repair and counterexample (Lemma 4), shared $3$-term cubic kernels $P_B, P_C$ (Lemma 5), variable-disjoint nesting (Lemma 6), and nesting of $2d$ kernels (Corollary 1) |
| `Papers/arxiv_2601_10362/Enumeration.lean` | Section V-A & V-B, Appendix H | Head-stabilizer orbit counting, disjoint $k$-sum counterexamples and refutations, and block-separated local LTA enumeration for $r \ge 2$ (Proposition 2) |
| `Papers/arxiv_2601_10362/SymplecticLTA.lean` | Section V-B (Proposition 3), Appendix I | Alternating bilinear form invariance, orbit disjointness, and exact $\mathrm{LTA}(N, 2)$-orbit cardinality $2^{E}$ for quadratic+linear seeds |
| `Papers/arxiv_2601_10362/NestedEnumeration.lean` | Section V-B, Appendix I | Nested rank-$\ell$ degree-drop seeds, weight $2 d_{\min}$ across $\mathrm{LTA}(m, 2)$-orbits, full proof of Proposition 3 for $r \ge 2, \ell \ge 1$, and $\ell = 0$ counterexamples and refutation |
