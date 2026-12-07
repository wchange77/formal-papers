# Formalization of arXiv:2409.07062 — *Identifiability of Polynomial Models from First Principles and via a Gröbner Basis Approach*

## Formalization Notes

All definitions, theorem statements, proofs, and worked examples in `arXiv:2409.07062v1` were verified during formalization without mathematical discrepancies.

## Source & Attribution

- **Title**: *Identifiability of Polynomial Models from First Principles and via a Gröbner Basis Approach*
- **Authors**: J. D. Godolphin and James D. E. Grant
- **Copyright**: Copyright © 2024 J. D. Godolphin and James D. E. Grant (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [arXiv:2409.07062v1](https://arxiv.org/abs/2409.07062v1) (submitted 2024-09-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), the source work and this adapted formalization are provided "as-is" without warranties or representations of any kind.
- **Adaptation & Modification Notice**: This Lean 4 formalization (`Papers/arxiv_2409_07062/Umbrella.lean`, `Papers/arxiv_2409_07062/*.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the source paper into Lean 4 (`v4.36.0`, `module` system). No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Reusable Foundations

- **Umbrella module**: `Papers.arxiv_2409_07062.Umbrella` ([`Papers/arxiv_2409_07062/Umbrella.lean`](Papers/arxiv_2409_07062/Umbrella.lean))
- **Total Lean size**: `3,172` LOC across `Papers/arxiv_2409_07062/*.lean`
- **Reused foundations**:
  - `Mathlib`: finitely supported multi-indices (`Fin r →₀ ℕ`), total degree (`Finsupp.degree`), coordinatewise intervals (`Finset.Iic`), multivariate polynomials (`MvPolynomial (Fin r) ℝ`), vanishing ideals (`MvPolynomial.vanishingIdeal`), real matrices and rank (`Matrix`, `Matrix.rank`), Vandermonde determinants (`Matrix.vandermonde`, `Matrix.det_vandermonde`), and monomial orderings (`MonomialOrder`, `MonomialOrder.lex`, `MonomialOrder.degLex`).
  - `TauCeti`: graded reverse lexicographic monomial ordering (`TauCeti.MonomialOrder.degRevLex` from `TauCeti.Data.Finsupp.MonomialOrder.DegRevLex`) and Gröbner basis / standard monomial quotient basis theory (`MonomialOrder.IsGroebnerBasis`, `MonomialOrder.standardMonomials`, `MonomialOrder.IsGroebnerBasis.basisQuotient`, `MonomialOrder.IsGroebnerBasis.mem_standardMonomials_iff` from `TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm`).
- **Axiom & Completeness Status**: Every formalized theorem in the source paper (Sections 2–5 and Examples 2.1, 4.6, 4.10, and 4.12) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and no conjectured hypotheses.

## Module Inventory

| Module | Scope |
|:--- |:--- |
| [`Papers/arxiv_2409_07062/Umbrella.lean`](Papers/arxiv_2409_07062/Umbrella.lean) | Top-level umbrella re-exporting `Defs`, `HierarchicalExistence`, `SubsetConditions`, `GroebnerApproach`, and `Examples` |
| [`Papers/arxiv_2409_07062/Defs.lean`](Papers/arxiv_2409_07062/Defs.lean) | Experimental designs `Design n r`, level counts `n_j`, monomial vectors `x^α`, model matrices `W_{𝒟ℳ}`, `HI` and `HIS` models, statistical fan, and Theorem 2.9 |
| [`Papers/arxiv_2409_07062/HierarchicalExistence.lean`](Papers/arxiv_2409_07062/HierarchicalExistence.lean) | Injectivity of generic column combinations, Vandermonde monomial basis (Proposition 3.1), degree reduction (Corollary 3.2), degree-by-degree greedy algorithm, and existence of `HIS` models (Theorem 3.4) |
| [`Papers/arxiv_2409_07062/SubsetConditions.lean`](Papers/arxiv_2409_07062/SubsetConditions.lean) | Restricted sub-designs `𝒟_U`, sharp `n_U` size bound (Lemma 4.1), single-indeterminate `HI` models (Corollary 4.3), proper-subset `HIS` sufficiency (Corollary 4.4), subset product necessary condition (Theorem 4.7), marginal degree bound (Corollary 4.8), inclusion threshold `G(α)` (Theorem 4.11), and equal-level bound `m^{r-1} + 1` (Corollary 4.13) |
| [`Papers/arxiv_2409_07062/GroebnerApproach.lean`](Papers/arxiv_2409_07062/GroebnerApproach.lean) | Monomial ordering comparisons (`lex`, `grlex`, `grevlex` via `TauCeti.MonomialOrder.degRevLex`, Definition 5.1), vanishing ideal `I_𝒟` via `MvPolynomial.vanishingIdeal`, quotient isomorphism `ℝ[x_1, ..., x_r] / I_𝒟 ≃ₗ[ℝ] ℝ^n`, standard monomial `HIS` theorem, algebraic fan inclusion, design `𝒟3` (Example 5.2), and proof that `{1, x_1, x_2, x_3, x_4, x_1 x_2, x_3 x_4}` is a `HIS` leaf outside the algebraic fan (Theorem 5.3) |
| [`Papers/arxiv_2409_07062/Examples.lean`](Papers/arxiv_2409_07062/Examples.lean) | Worked examples: `5 × 3` design `𝒟1`, Models I–III, sub-designs, and `HIS` leaves (Example 2.1); `4 × 3` 8-run guaranteed terms (Example 4.10); Table 2 `G(α)` values, `n ≥ 25` guarantee, and `m = 4` comparison (Example 4.12); and `9 × 4` Jones–Nachtsheim definitive screening design `𝒟2` with Class 1–3 `HIS` models (Example 4.6) |

Total Lean codebase: **3,172 LOC** across `Papers/arxiv_2409_07062/*.lean`.

## Source-to-Lean Correspondence

| Source Location | Paper Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Sec. 2 (Definitions 2.2, 2.5, 2.6, 2.8) | Design `𝒟`, design matrix `X_𝒟`, model matrix `W_{𝒟ℳ}`, identifiable/saturated/hierarchical (`HI`/`HIS`) models, statistical fan | [`Papers/arxiv_2409_07062/Defs.lean`](Papers/arxiv_2409_07062/Defs.lean): `Design`, `Design.levelCount`, `Design.monomialVec`, `Design.modelMatrix`, `Design.IsIdentifiable`, `Design.IsSaturated`, `IsHierarchical`, `Design.IsHI`, `Design.IsHIS`, `Design.statisticalFan` |
| Sec. 2, Theorem 2.9 | Necessary condition $\prod_{j=1}^r (\alpha_j + 1) \le n$ for inclusion in an `HI` model | [`Papers/arxiv_2409_07062/Defs.lean`](Papers/arxiv_2409_07062/Defs.lean): `Design.prod_succ_le_of_mem_isHI` |
| Sec. 3, Proposition 3.1 | Existence of monomials of degrees $0, 1, \dots, n - 1$ forming a basis of $\mathbb{R}^n$ | [`Papers/arxiv_2409_07062/HierarchicalExistence.lean`](Papers/arxiv_2409_07062/HierarchicalExistence.lean): `Design.exists_linearCombination_injective`, `Design.exists_monomial_basis` |
| Sec. 3, Corollary 3.2 | Every monomial vector of total degree $\ge n$ lies in the span of monomials of degree $< n$ | [`Papers/arxiv_2409_07062/HierarchicalExistence.lean`](Papers/arxiv_2409_07062/HierarchicalExistence.lean): `Design.monomialVec_mem_span_degree_lt` |
| Sec. 3, Theorem 3.4 | Existence of a hierarchical identifiable saturated (`HIS`) model for every design | [`Papers/arxiv_2409_07062/HierarchicalExistence.lean`](Papers/arxiv_2409_07062/HierarchicalExistence.lean): `Design.greedyStep`, `Design.exists_isHIS` |
| Sec. 4, Lemma 4.1 | Reduced sub-design `𝒟_U` and sharp upper bound $n_U$ on `HI` models in `U` | [`Papers/arxiv_2409_07062/SubsetConditions.lean`](Papers/arxiv_2409_07062/SubsetConditions.lean): `Design.subDesignCount`, `Design.restrict`, `Design.exists_isHI_subDesign`, `Design.card_le_subDesignCount_of_isIdentifiable` |
| Sec. 4, Corollary 4.3 | Single-indeterminate `HI` model $\{1, x_j, \dots, x_j^{n_j - 1}\}$ | [`Papers/arxiv_2409_07062/SubsetConditions.lean`](Papers/arxiv_2409_07062/SubsetConditions.lean): `Design.singleIndeterminateModel`, `Design.isHI_singleIndeterminate`, `Design.eq_singleIndeterminateModel_of_isHI` |
| Sec. 4, Corollary 4.4 | Existence of a `HIS` model supported on `U` whenever $n_U = n$ | [`Papers/arxiv_2409_07062/SubsetConditions.lean`](Papers/arxiv_2409_07062/SubsetConditions.lean): `Design.exists_isHIS_of_subDesignCount_eq` |
| Sec. 4, Theorem 4.7 | Subset product necessary condition $\prod_{i \in U} (\alpha_i + 1) \le n_U$ | [`Papers/arxiv_2409_07062/SubsetConditions.lean`](Papers/arxiv_2409_07062/SubsetConditions.lean): `Design.prod_succ_le_subDesignCount_of_mem_isHI` |
| Sec. 4, Corollary 4.8 | Marginal degree bound $\alpha_j \le n_j - 1$ for every monomial in an `HI` model | [`Papers/arxiv_2409_07062/SubsetConditions.lean`](Papers/arxiv_2409_07062/SubsetConditions.lean): `Design.coord_le_levelCount_sub_one_of_mem_isHI`, `Design.coord_lt_levelCount_of_mem_isHI` |
| Sec. 4, Theorem 4.11 (Eq. (4.4)) | Sufficient threshold $n \ge G(\alpha) = \prod n_i - \prod (n_i - \alpha_i) + 1$ for membership in every `HIS` leaf | [`Papers/arxiv_2409_07062/SubsetConditions.lean`](Papers/arxiv_2409_07062/SubsetConditions.lean): `Design.inclusionThreshold`, `Design.mem_of_inclusionThreshold_le_of_isHIS` |
| Sec. 4, Corollary 4.13 | Equal-level main-effect threshold $G(x_i) = m^{r-1} + 1$ | [`Papers/arxiv_2409_07062/SubsetConditions.lean`](Papers/arxiv_2409_07062/SubsetConditions.lean): `Design.inclusionThreshold_single_eq`, `Design.single_mem_of_pow_sub_one_add_one_le_of_isHIS` |
| Sec. 5.2, Definition 5.1 | Monomial orderings `lex`, `grlex`, `grevlex` (`TauCeti.MonomialOrder.degRevLex`) and chain examples | [`Papers/arxiv_2409_07062/GroebnerApproach.lean`](Papers/arxiv_2409_07062/GroebnerApproach.lean): `lex_chain_example`, `grlex_chain_example`, `grevlex_chain_example` |
| Sec. 5.1 & 5.3 (Eq. (5.2)) | Vanishing ideal $I_{\mathcal{D}}$, quotient dimension $n$, standard monomial `HIS` model, and algebraic fan $\subseteq$ statistical fan | [`Papers/arxiv_2409_07062/GroebnerApproach.lean`](Papers/arxiv_2409_07062/GroebnerApproach.lean): `Design.vanishingIdeal`, `Design.vanishingIdeal_eq_ker`, `Design.quotientVanishingIdealEquiv`, `Design.finrank_quotient_vanishingIdeal`, `Design.standardMonomialsFinset_isHIS`, `Design.algebraicFan`, `Design.algebraicFan_subset_statisticalFan` |
| Sec. 5.3, Example 5.2 & Theorem 5.3 (Eq. (5.5)) | Design `𝒟3` and `HIS` model $\{1, x_1, x_2, x_3, x_4, x_1 x_2, x_3 x_4\}$ not arising from any monomial ordering | [`Papers/arxiv_2409_07062/GroebnerApproach.lean`](Papers/arxiv_2409_07062/GroebnerApproach.lean): `designD3`, `modelD3NonGroebner`, `modelD3NonGroebner_isHIS`, `modelD3NonGroebner_not_mem_algebraicFan` |
| Examples 2.1, 4.6, 4.10, 4.12 & Table 2 | Concrete designs `𝒟1`, `𝒟2`, Models I–III and `HIS` leaves, 8-run fan guarantee, Table 2 `G(α)` values, and `𝒟2` Classes 1–3 | [`Papers/arxiv_2409_07062/Examples.lean`](Papers/arxiv_2409_07062/Examples.lean): `designD1`, `modelD1I_isHI`, `modelD1II_not_isIdentifiable`, `modelD1II_erase_x2x3_isHIS`, `modelD1II_erase_x3sq_isHIS`, `modelD1III_not_isHierarchical`, `modelD1III_isIdentifiable`, `modelD1III_x1sqx3_not_in_any_isHI`, `modelD1_13_isHIS`, `modelD1_23_isHIS`, `designD1_subDesignCount_U1`, `example2_guaranteed_five_terms`, `example3_table1_values`, `example3_m4_thresholds`, `example3_n25_twelve_terms`, `designD2`, `designD2_levelCount`, `modelD2Class1_isHIS`, `modelD2Class2_isHIS`, `modelD2Class3_isHIS` |
