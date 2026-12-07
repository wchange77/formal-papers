module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janet D. Godolphin, James D. E. Grant,
   "Identifiability of Polynomial Models from First Principles and via a Gr\"obner Basis
   Approach", arXiv:2409.07062, https://arxiv.org/abs/2409.07062. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07062.Defs
public import Papers.arxiv_2409_07062.HierarchicalExistence
public import Papers.arxiv_2409_07062.SubsetConditions
public import Papers.arxiv_2409_07062.GroebnerApproach
public import Papers.arxiv_2409_07062.Examples

/-!
# Identifiability of Polynomial Models from First Principles and via a Gröbner Basis Approach

Top-level umbrella module re-exporting the formalization of Janet D. Godolphin and James D. E.
Grant, *"Identifiability of Polynomial Models from First Principles and via a Gröbner Basis
Approach"* (`arXiv:2409.07062`). All theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Main declarations

* **Designs, monomials, and hierarchical identifiable models**
  (`Papers.arxiv_2409_07062.Defs`):
  `Design`, `Design.levelSet`, `Design.levelCount`, `Design.monomialVec`, `Design.modelMatrix`,
  `Design.IsIdentifiable`, `Design.isIdentifiable_iff_linearIndependent`,
  `Design.card_le_of_isIdentifiable`, `Design.isIdentifiable_subset`, `Design.IsSaturated`,
  `IsConstituent`, `constituents`, `card_constituents`, `IsHierarchical`,
  `zero_mem_of_isHierarchical`, `constituents_subset_of_isHierarchical`, `Design.IsHI`,
  `Design.IsHIS`, `Design.statisticalFan`, `Design.prod_succ_le_of_mem_isHI` (Theorem 2.5).
* **Existence of hierarchical identifiable saturated (`HIS`) models**
  (`Papers.arxiv_2409_07062.HierarchicalExistence`):
  `Design.exists_linearCombination_injective`, `Design.exists_monomial_basis` (Proposition 3.1),
  `Design.monomialVec_mem_span_degree_lt` (Corollary 3.2), `Design.greedyStep`,
  `monomialsOfDegree`, `hierarchicalCandidates`, `Design.exists_isHIS` (Theorem 3.3).
* **Subset conditions and leaf inclusion thresholds**
  (`Papers.arxiv_2409_07062.SubsetConditions`):
  `Design.subDesignRowSet`, `Design.subDesignCount`, `Design.restrict`,
  `Design.exists_isHI_subDesign`, `Design.card_le_subDesignCount_of_isIdentifiable` (Lemma 4.1),
  `Design.singleIndeterminateModel`, `Design.eq_singleIndeterminateModel_of_isHI`,
  `Design.isHI_singleIndeterminate` (Corollary 4.2),
  `Design.exists_isHIS_of_subDesignCount_eq` (Corollary 4.3),
  `Design.prod_succ_le_subDesignCount_of_mem_isHI` (Theorem 4.4),
  `Design.coord_le_levelCount_sub_one_of_mem_isHI` (Corollary 4.5), `Design.inclusionThreshold`,
  `Design.mem_of_inclusionThreshold_le_of_isHIS` (Theorem 4.6),
  `Design.inclusionThreshold_single_eq`,
  `Design.single_mem_of_pow_sub_one_add_one_le_of_isHIS` (Corollary 4.7).
* **Gröbner basis approach, algebraic fan, and non-Gröbner `HIS` leaf**
  (`Papers.arxiv_2409_07062.GroebnerApproach`):
  `lex_chain_example`, `grlex_chain_example`, `grevlex_chain_example`, `Design.vanishingIdeal`,
  `Design.vanishingIdeal_eq_ker`, `Design.quotientVanishingIdealEquiv`,
  `Design.finrank_quotient_vanishingIdeal`, `Design.standardMonomialsFinset`,
  `Design.standardMonomialsFinset_isHIS`, `Design.algebraicFan`,
  `Design.algebraicFan_subset_statisticalFan`, `designD3`, `modelD3NonGroebner`,
  `modelD3NonGroebner_isHIS`, `modelD3NonGroebner_not_mem_algebraicFan` (Theorem at line 800).
* **Worked examples and numerical tables** (`Papers.arxiv_2409_07062.Examples`):
  `designD1`, `modelD1I_isHI`, `modelD1II_not_isIdentifiable`, `modelD1II_erase_x2x3_isHIS`,
  `modelD1II_erase_x3sq_isHIS`, `modelD1III_not_isHierarchical`, `modelD1III_isIdentifiable`,
  `modelD1III_x1sqx3_not_in_any_isHI`, `modelD1_13_isHIS`, `modelD1_23_isHIS`,
  `designD1_subDesignCount_U1`, `example2_guaranteed_five_terms`, `example3_table1_values`,
  `example3_m4_thresholds`, `example3_n25_twelve_terms`, `designD2`, `designD2_levelCount`,
  `modelD2Class1_isHIS`, `modelD2Class2_isHIS`, `modelD2Class3_isHIS`.

## Source correspondence

* `main.tex`:
  - Section 2 (`\label{sp}`, lines 108–270): `Defs.lean` (`Design.prod_succ_le_of_mem_isHI`).
  - Section 3 (`\label{HIS}`, lines 272–378): `HierarchicalExistence.lean`
    (`Design.exists_monomial_basis`, `Design.monomialVec_mem_span_degree_lt`,
    `Design.exists_isHIS`).
  - Section 4 (`\label{s3}`, lines 380–632): `SubsetConditions.lean`
    (`Design.exists_isHI_subDesign`, `Design.card_le_subDesignCount_of_isIdentifiable`,
    `Design.isHI_singleIndeterminate`, `Design.exists_isHIS_of_subDesignCount_eq`,
    `Design.prod_succ_le_subDesignCount_of_mem_isHI`,
    `Design.coord_le_levelCount_sub_one_of_mem_isHI`,
    `Design.mem_of_inclusionThreshold_le_of_isHIS`,
    `Design.single_mem_of_pow_sub_one_add_one_le_of_isHIS`).
  - Section 5 (`\label{sgb}`, lines 634–895): `GroebnerApproach.lean`
    (`lex_chain_example`, `grlex_chain_example`, `grevlex_chain_example`,
    `Design.standardMonomialsFinset_isHIS`, `Design.algebraicFan_subset_statisticalFan`,
    `modelD3NonGroebner_isHIS`, `modelD3NonGroebner_not_mem_algebraicFan`).
  - Examples 1–4 (`\label{example:1}`–`\label{example:4}`, Table 1 `\label{tab1}`):
    `Examples.lean`.

## Formalization Notes

None. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_07062

end Papers.arxiv_2409_07062
