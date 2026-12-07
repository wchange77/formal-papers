# Hardware/Software Co-Assurance using the Rust Programming Language and ACL2 (`arXiv:2205.11709v1`)

## Source & Attribution

- **Title**: *Hardware/Software Co-Assurance using the Rust Programming Language and ACL2*
- **Author**: David Hardin
- **Copyright**: Copyright © 2022 David Hardin (retained by the author under the CC BY 4.0 license)
- **Source**: [https://arxiv.org/abs/2205.11709](https://arxiv.org/abs/2205.11709) (`arXiv:2205.11709v1`), published in *EPTCS* 359, 2022, pp. 202–216, DOI: [10.4204/EPTCS.359.16](https://doi.org/10.4204/EPTCS.359.16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is licensed under CC BY 4.0 and provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2205_11709/` and `Papers/arxiv_2205_11709.lean`, together with this `README.md`, are an AI-generated Lean 4 formalization adapted from the source paper above. No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview

The paper introduces Restricted Algorithmic Rust (RAR) and a prototype RAR-to-RAC-to-ACL2
co-assurance toolchain, and presents as its formal verification case study (Section 5, together
with the fixed-memory specialization requirement noted in Section 2.3) an array-backed set data
structure `Arrayset` that stores both its used list and its free list inside a single `anext`
array terminated by sentinel value `ARR_SZ`.

Every mathematical definition, invariant, algorithm, worked example, and correctness theorem in
the paper is formalized in full:

- **Section 2.3 & Section 5 (`Arrayset` representation, operations, invariants, and theorems)**:
  capacity-parameterized `Arrayset n` with `defaultArrSz = 256`; `aset_init`, `aset_add`,
  `aset_del`, `aset_is_element`, `aset_element_prev_from`; `arraysetp`,
  `free-head-used-head-relation`, `no-dups`, `good-statep`; `aset_add-works--thm`, `aset_del`
  functional correctness, full invariant preservation, simulation refinement to capacity-bounded
  `Finset ℤ`, exact verification of the Figure 4 → Figure 5 worked example at capacity `5`, and
  non-vacuity/sharpness witnesses at capacities `256` and `2`.
  - *Capacity parameterization (`0 < n`)*: The paper fixes `ARR_SZ = 256` (and uses `n = 5` in
    Figures 4–5). In the capacity-parameterized formalization `Arrayset n`, establishing
    `FreeHeadUsedHeadRel` (`freeHead ≠ usedHead`) on `init n` uses `0 < n` (since for `n = 0`,
    `freeHead = 0 = n = usedHead`).
  - *Auxiliary predicates specified in prose*: Section 5.1–5.3 refers to `arraysetp`, `no-dups`,
    `aset_len`, `aset_len_free`, `aset_is_element`, `aset_element_prev_from`, and `aset_init`
    without reproducing their full ACL2 bodies, describing their semantics in prose; the
    formalization defines them directly from the paper's prose specification.
- **Sections 1–4 and 6–8**: Systems architecture narrative, toolchain descriptions (`Plexi`, RAC,
  Rust/RAR, Catapult, Vivado HLS), empirical scalability comparisons with Gryphon and Bakar Kiasan,
  conclusions, and acknowledgments (prose/systems discussion containing no additional mathematical
  definitions or theorems).

## Module Structure

All definitions and theorems live in `namespace Papers.arxiv_2205_11709.Arrayset` and are
re-exported by [`Papers/arxiv_2205_11709.lean`](Papers/arxiv_2205_11709/).

| Module | Paper section / labels | Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2205_11709/Defs.lean) | Sec. 2.3, Sec. 5.1–5.3 (, Figs. `\ref{aset-add}`, `\ref{aset-del}`, `\ref{aset-add-acl2}`, ) | `defaultArrSz`, `Arrayset`, `chain`, `chainTerminates`, `usedIndices`, `freeIndices`, `toFinset`, `len`, `lenFree`, `isElement`, `isElementNat`, `elementPrevFrom`, `init`, `add`, `del`, `Op`, `applyOps`, `specOps`, `FreeHeadUsedHeadRel`, `IsWellFormed`, `NoDups`, `NoDupsAll`, `GoodState`, `GoodStateAll` |
| [`ChainLemmas.lean`](Papers/arxiv_2205_11709/ChainLemmas.lean) | Sec. 5.1, 5.3 | Chain traversal, termination, head-separation, and partition lemmas for `Arrayset` |
| [`AddCorrectness.lean`](Papers/arxiv_2205_11709/AddCorrectness.lean) | Sec. 5.1, 5.3 (, `aset_add-works--thm`) | `init_isWellFormed`, `init_goodStateAll`, `add_isElementNat_eq_one`, `add_isElement_eq_true`, `add_toFinset_of_len_lt`, `add_eq_self_of_len_eq`, `add_eq_self_of_mem`, `add_goodStateAll`, `add_goodState_self`, `add_len_and_lenFree_of_not_mem` |
| [`DelCorrectness.lean`](Papers/arxiv_2205_11709/DelCorrectness.lean) | Sec. 5.1, 5.3 (, `aset_del` correctness) | `elementPrevFrom_eq_n_of_not_mem_tail`, `elementPrevFrom_spec_of_mem_tail`, `del_eq_self_of_not_mem`, `del_isWellFormed_and_len_sum`, `del_toFinset`, `del_isElementNat_eq_zero`, `del_isElement_eq_false`, `del_isElement_eq_true_iff`, `del_goodStateAll`, `del_goodState_self`, `del_len_and_lenFree_of_mem` |
| [`RefinementAndExamples.lean`](Papers/arxiv_2205_11709/RefinementAndExamples.lean) | Sec. 2.3, Sec. 5.1 (Figs. `\ref{arrayset-pic}`, `\ref{arrayset-del-pic}`), Sec. 5.3 | `toFinset_card_eq_len`, `applyOps_goodStateAll`, `applyOps_toFinset`, `fig4Example` / `fig4Example_del22_fields` / `fig4Example_del22_spec`, `defaultArrSz_nonvacuity_witness`, `add_works_sharpness_full` |

## Formalization Notes

None. All definitions, invariants, and theorems formalized from Section 5 of
`hardin-rar.tex` (`arXiv:2205.11709v1`) hold as stated.
