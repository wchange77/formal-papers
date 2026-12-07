# Formalization of `arXiv:2212.02425`

## Source & Attribution

- **Title**: *Leroy and Blazy were right: their memory model soundness proof is automatable (Extended Version)*
- **Author(s)**: Pedro Barroso, Mário Pereira, António Ravara
- **Copyright**: Copyright © 2022 Pedro Barroso, Mário Pereira, António Ravara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02425 (`arXiv:2212.02425`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the Leroy--Blazy C-like memory model soundness development studied in Barroso, Pereira, and Ravara (`arXiv:2212.02425`), reproducing the seven-module structure summarized in Section 2, Section 3, Section 4 (Tables 2--3), Section 5, and Appendices A--C of `main.tex` in Lean 4 under standard Lean axioms:

- **Abstract and refined specifications** (`Defs.lean`): memory data types (`MemTypeSpec`), values (`ValSpec`), partial operations (`alloc`, `free`, `load`, `store`), block validity (`m ⊨ b`), block bounds (`B(m, b)`), valid access (`ValidPointer`, `m ⊨ τ @ b, ofs`), good/not-so-good variable axioms (S5--S8), validity axioms (S9--S13), bounds axioms (S14--S17), valid-access characterization (S18), freshness (`m # b`, P30--P34), and allocation determinism (P35).
- **Derived abstract and refined facts** (`GenMemFacts.lean`, `RefGenMemFacts.lean`): derived valid-pointer properties (D19--D22), three-way load-after-store classification and characterization (`load_store_classification`, `load_store_characterization`), and list-operation properties (`freeList_not_validBlock`, `freeList_freshBlock`, `allocList_*`).
- **Concrete executable memory model** (`ConcreteMem.lean`): byte-content routines `setCont`, `checkCont`, `storeContents`, `loadContents`, concrete state `ConcreteMem` (`nextblock`, `bounds`, `freed`, `contents`), functorial parameterization over `enoughFreeMemory` (Section 5 `Make`), and proofs that `concreteRefinedMemoryModel` satisfies every axiom S5--S18 and P30--P35.
- **Memory transformations for compiler passes** (`RelMem.lean`, `MemExtends.lean`, `MemLessdef.lean`, `MemInject.lean`): generic memory embeddings (`store_mapped_emb`, `freeList_left_emb`, `embedding_no_overlap_freeList`), memory extensions (spilling), stored-value refinement (`store_lessdef` and the constructive `concrete_store_lessdef` witness), and memory injections with pointer-bearing C values (`CVal`, `ValInject`, `allocList_left_inject`, `allocList_alloc_inject`).
- **Non-vacuity and intended-domain witnesses** (`ConcreteInstance.lean`): concrete 8-type C scalar/pointer system (`CMemType`) and end-to-end execution witnesses for bounded/unbounded concrete execution, stack-frame enlargement (`MemExtends`), value refinement (`MemLessdef`), and `Clight`-to-`Cminor` stack-frame merging (`MemInject`).

## Module Map

| Module | Paper correspondence (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2212_02425/Defs.lean` | §2.2 (`L199-258`), §5 (`L604-616`) | `MemTypeSpec`, `ValSpec`, `AbstractMemoryModel`, `RefinedMemoryModel`, `MemEmb`, `AllocSpec` |
| `Papers/arxiv_2212_02425/GenMemFacts.lean` | `Gen_Mem_Facts` (Table 2, `L520`; D19--D22, `L250-251`; App. A, `L689-692`) | `validPointer_alloc_inv`, `store_valid_pointer_inv`, `validPointer_free_inv`, `load_store_characterization` |
| `Papers/arxiv_2212_02425/RefGenMemFacts.lean` | `Ref_Gen_Mem_Facts` (Table 2, `L520`; Table 1 #5, #7, `L475, 477`) | `freeList_not_validBlock`, `freeList_freshBlock`, `allocList_nodup`, `allocList_determinism` |
| `Papers/arxiv_2212_02425/ConcreteMem.lean` | `Concrete_Mem` (Table 2, `L520`; §3, `L379-458`; Table 1 #1--#3, `L471-473`) | `checkCont_charact`, `setCont_outside`, `setCont_inside`, `concreteRefinedMemoryModel` |
| `Papers/arxiv_2212_02425/RelMem.lean` | `Rel_Mem` (Table 2, `L520`; §3, `L421-429`; Table 1 #4, #6; App. A) | `validPointer_emb`, `store_mapped_emb`, `freeList_left_emb`, `embedding_no_overlap_freeList` |
| `Papers/arxiv_2212_02425/MemExtends.lean` | `Mem_Extends` (Table 2, `L520`; §2.3, `L329`) | `MemExtends`, `store_extends`, `store_outside_extends`, `alloc_extends`, `free_extends` |
| `Papers/arxiv_2212_02425/MemLessdef.lean` | `Mem_Lessdef` (Table 2, `L520`; §3, `L435-458`) | `valLessdef`, `MemLessdef`, `store_lessdef`, `concrete_store_lessdef`, `alloc_lessdef` |
| `Papers/arxiv_2212_02425/MemInject.lean` | `Mem_Inject` (Table 2, `L520`; Table 1 #8--#9, `L478-479`) | `MemInject`, `allocList_left_inject`, `allocList_alloc_inject`, `CVal`, `ValInject` |
| `Papers/arxiv_2212_02425/ConcreteInstance.lean` | §2.2, §3, §5 concrete model witnesses | `cMemTypeSpec`, `cUnboundedMemModel`, `cBoundedMemModel`, `nonvacuity_*` |
| `Papers/arxiv_2212_02425.lean` | Package umbrella | Re-exports all modules in `namespace Papers.arxiv_2212_02425` |

## Formalization Notes

- **Scope relative to the paper text**: `main.tex` summarizes Leroy and Blazy's memory model axiomatization in prose (§2.2--§2.3), gives explicit Why3 code for `set_cont`, `set_cont_outside`, `store_mapped_emb`, `store_lessdef` (with its constructive `mem_'mk` witness), and the `Make` functor for `enough_free_memory` (§3, §5, Appendix A), and lists the seven development modules and nine interactive lemmas in Tables 1--3 and B1--C1. Empirical Why3/Coq prover timing and transformation-count benchmarks (§4, Appendices B--C) and OCaml extraction tooling (§5) are tooling evaluations rather than mathematical theorems; the formalization covers the complete underlying memory-model specification, concrete implementation, all four compiler-pass relations, and every listed mathematical lemma.
- **Concrete block identifiers**: In Why3 (`main.tex:386-429`), block identifiers and loop counts are typed as `int` accompanied by non-negativity preconditions (`requires { n >= 0 }`). In Lean 4, `ConcreteMem` indexes concrete blocks by `ℕ` and recursion widths in `setCont`/`checkCont` by `ℕ`, while retaining byte offsets, block bounds, shifts, sizes, and alignments as `ℤ`. This eliminates negative-block side conditions and makes all concrete axioms S5--S18 and P30--P35 hold unconditionally on every `ConcreteMem`.
- **Alignment condition in generic embeddings**: In `MemEmb.emb_align`, alignment divisibility `T.alignof τ ∣ d` is scoped to valid accesses `O.ValidPointer τ m₁ b₁ ofs` rather than universally over all `τ`, matching realistic C stack-frame layout where a small block (e.g., a 1-byte `int8` local variable at an odd stack offset) need only satisfy alignment for types that fit within its bounds.
