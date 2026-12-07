# Formalization of *HermesBDD: A Multi-Core and Multi-Platform Binary Decision Diagram Package*

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, canonical BDD data structures,
sequential and multi-core `ITE` algorithms, concurrent hash-table protocol, memory allocation
models, and $n$-Queens BDD formulation from Capogrosso et al., *HermesBDD: A Multi-Core and
Multi-Platform Binary Decision Diagram Package* (`arXiv:2305.00039`).

## Source & Attribution

- **Title**: *HermesBDD: A Multi-Core and Multi-Platform Binary Decision Diagram Package*
- **Author(s)**: Luigi Capogrosso, Luca Geretti, Marco Cristani, Franco Fummi, Tiziano Villa
- **Copyright**: Copyright © 2023 the author(s) (source preprint footer cites IEEE 2023 conference copyright; arXiv submission licensed under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.00039 (`arXiv:2305.00039`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

All declarations live inside `namespace Papers.arxiv_2305_00039`, are re-exported by
`Papers/arxiv_2305_00039.lean`, contain zero `sorry`/`admit`/`native_decide`, and depend solely
on standard Lean axioms.

The formalization builds directly on canonical upstream libraries rather than duplicating shared
foundations:

- **`Cslib`**: `Cslib.BitString` and `Cslib.BooleanFunction` (`Cslib.Foundations.Data.BitString`)
  for Boolean functions on `n` variables, and `Cslib.LTS` (`Cslib.Foundations.Semantics.LTS.Basic`)
  with `LTS.TrInv`/`LTS.MTrInv` for the concurrent spinlock unique hash table.
- **`CslibFrontier`**: `Cslib.BranchingPrograms.BranchingProgram` and
  `Cslib.BranchingPrograms.BranchingProgramGraph`
  (`CslibFrontier.Computability.BranchingProgram.Basic`), bridged canonically from our `BDD`
  carrier via `BDD.toBranchingProgram` and `BDD.eval_toBranchingProgram`.
- **`Mathlib`**: `Equiv`, `Equiv.Perm`, `Fintype.card`, `finProdFinEquiv`, and finite orderings.

Section 4 of `arXiv:2305.00039` (`main.tex:200-279`) additionally reports empirical wall-clock
timing and memory measurements executed on a 32-core AMD Ryzen Threadripper 1950X CPU (Tables 1–3
and Figure 1 comparing HermesBDD against CUDD, Sylvan, and BuDDy); those empirical hardware
benchmarks are non-mathematical experimental measurements outside formal proof scope, while the
underlying $n$-Queens BDD encoding, row-by-row accumulation, satisfying-assignment counting, and
static/dynamic memory allocation models are completely formalized and verified.

## Module Overview & Fidelity Map

| Paper Reference (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2305_00039.*`) |
|---|---|---|
| Appendix B.1, Eqs. (1)–(2) (`main.tex:314-330`) | `Defs.lean` | `cofactor`, `shannon_decomposition`, `DependsOn`, `cofactor_eq_self_of_not_dependsOn` |
| Appendix B.4, Eqs. (3)–(4), Table 4 (`main.tex:360-407`) | `Defs.lean` | `iteOp`, `iteOp_rec`, `table4_row0`–`table4_row15`, `table4_row14_nand_literal_counterexample`, `table4_row14_nand_repaired`, `exists_iteNormalForm_of_binaryOp` |
| Appendix B.2, ROBDDs & Bryant canonicity (`main.tex:333-347`) | `ROBDD.lean` | `BDD`, `BDD.toBranchingProgram`, `BDD.eval_toBranchingProgram`, `BDD.IsROBDD`, `BDD.evalOrdered_eq_true_iff_exists_followsPath`, `robdd_canonical_iso`, `robdd_canonical_iso_by`, `exists_canonical_robdd`, `xor2ROBDD_isROBDD`, `xor2ROBDD_eval` |
| Appendix B.3, Complemented edges & Minato canonicity (`main.tex:349-356`) | `ComplementedBDD.lean` | `CEEdge`, `CEBDD`, `CEBDD.IsMinatoCanonical`, `CEBDD.IsCEROBDD`, `CEBDD.evalEdge_complement`, `minato_canonical_iso`, `minato_negation_shares_dag`, `xor2CEBDD_spec` |
| Section 3.1, Algorithm 2 `update_utable()` (`main.tex:150-168`) | `UniqueTable.lean` | `UniqueTable`, `UniqueTable.Inv`, `UniqueTable.toCEBDD`, `UniqueTable.evalTableRef_injective`, `UniqueTable.lookupOrCreate`, `UniqueTable.alg2_literal_minato_counterexample`, `UniqueTable.alg2_literal_semantics_counterexample`, `UniqueTable.updateUtable`, `UniqueTable.updateUtable_inv`, `UniqueTable.updateUtable_eval` |
| Appendix B.4, Algorithm 4 `ite()` & Section 3.1, Algorithm 1 `p_ite()` (`main.tex:132-148, 413-439`) | `ITEAlgorithms.lean` | `terminalCase?`, `IteState`, `seqIte`, `seqIte_inv`, `seqIte_eval`, `seqIte_cache_hit`, `bddVar`/`bddAnd`/`bddOr`/`bddXor`, `ParTask`, `ParStep`, `ParSteps`, `parSteps_sound`, `parIte_eval_eq_seqIte`, `parIte_ref_eq_seqIte_of_common_extension`, `exists_parSteps_leftFirst`, `exists_parSteps_rightFirst`, `parIte_xor_witness` |
| Section 3.2, Algorithm 3 `lookup_or_create()` & Section 3.3 Memory Management (`main.tex:170-199`) | `ConcurrentTable.lean` | `HashConfig`, `ConcTableState`, `concurrentHashLTS`, `ConcTableInv`, `concurrentHashLTS_mtrInv`, `spinlock_mutual_exclusion`, `concurrent_table_unique_keys`, `concurrent_table_monotone_entries`, `concurrent_table_consistent_results`, `spinlock_release_in_two_steps`, `rehashBuckets_mem_iff`, `StaticAllocator.allocN_isSome_iff`, `StaticAllocator.allocN_eq_some`, `DynamicAllocator.dynamic_cumulative_memory_lt_twice`, `DynamicAllocator.dynamic_amortized_copy_bound`, `DynamicAllocator.dynamic_capacity_le_max`, `concurrentHashLTS_two_thread_witness` |
| Section 4 & Appendix C, $n$-Queens BDD formulation (`main.tex:205, 452-456`) | `NQueens.lean` | `satCount`, `two_mul_satCount`, `bddSatCount`, `bddSatCount_eq_satCount`, `IsNQueensBoard`, `IsNQueensPerm`, `nQueensBoardEquivPerm`, `buildNQueensBDD`, `buildNQueensBDD_eval`, `bddSatCount_nQueens_eq_perm_card`, `nQueens_count_1`–`nQueens_count_5`, `queens4Board_accepted` |

## Formalization Notes

During formal verification against the compiled LaTeX source `main.tex` (`arXiv:2305.00039`),
two minor typographical slips in the source tables/pseudocode were identified, formally disproved
on standard Lean axioms, and repaired so that all downstream canonicity and correctness theorems
hold cleanly:

1. **Table 4, Row 14 — NAND `ITE` entry (`main.tex:391`, `arXiv:2305.00039`)**: Row 14 of Table 4
   lists the NAND operator $f \barwedge g$ with `ITE` form $\mathrm{ITE}(f, g', 0)$ (repeating
   Row 2's entry for $f \nRightarrow g$). Evaluating at $f = 0, g = 0$ yields
   $0 \barwedge 0 = 1 \neq 0 = \mathrm{ITE}(0, 1, 0)$. We prove this counterexample in
   `Papers.arxiv_2305_00039.table4_row14_nand_literal_counterexample` and formalize the exact
   repaired identity $f \barwedge g = \mathrm{ITE}(f, g', 1)$ in
   `Papers.arxiv_2305_00039.table4_row14_nand_repaired`. (In Row 8, `main.tex:385`, NOR is
   typeset with the symbol `f \mp g`, while its `ITE` expression $\mathrm{ITE}(f, 0, g')$ is
   exact and proved in `Papers.arxiv_2305_00039.table4_row8`.)

2. **Algorithm 2 `update_utable()` — child complementation when `is_complemented(e)` holds
   (`main.tex:156-159`, `arXiv:2305.00039`)**: In Algorithm 2 (`alg:make`), the `if is_complemented(e)`
   branch constructs `v <- node(x, t, e)` without complementing the children `t` and `e` before
   calling `lookup_or_create(v)` and returning `complement(u)`. Leaving `e` uncomplemented in `v`
   both violates Minato's second canonicity rule (no complemented `0`-edge, `main.tex:355`) and
   inverts the computed Boolean function. We formalize literal Algorithm 2 as
   `Papers.arxiv_2305_00039.UniqueTable.updateUtableLiteral`, prove both counterexamples in
   `Papers.arxiv_2305_00039.UniqueTable.alg2_literal_minato_counterexample` and
   `Papers.arxiv_2305_00039.UniqueTable.alg2_literal_semantics_counterexample` (on
   `x = 0, t = 0, e = 1`), and formalize the standard Minato repair — constructing `node(x, complement(t), complement(e))`
   before complementing the returned edge — in
   `Papers.arxiv_2305_00039.UniqueTable.updateUtable`, with full invariant and semantic proofs
   in `UniqueTable.updateUtable_inv` and `UniqueTable.updateUtable_eval`.
