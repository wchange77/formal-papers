# Optimal-Time Contextual Pattern Matching in Compressed Space

Lean 4 formalization of Gonzalo Navarro and Francisco Olivares, *"Optimal-Time Contextual Pattern Matching in Compressed Space"* (`arXiv:2606.31030`, 2026).

## Source & Attribution

- **Title**: *Optimal-Time Contextual Pattern Matching in Compressed Space*
- **Author(s)**: Gonzalo Navarro, Francisco Olivares
- **Copyright**: Copyright © 2026 Gonzalo Navarro, Francisco Olivares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31030 (`arXiv:2606.31030`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All 39 Lean 4 modules in `Papers.arxiv_2606_31030` compile with zero `sorry`s and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope and Machine Model

Every data structure and algorithm in `arXiv:2606.31030` is formalized constructively on the standard Word-RAM machine (`Cslib.WordRAM` from `Cslib` / `CslibFrontier`, with word width `w ≥ 4`, flat RAM `ℕ → ℕ`, and exact instruction counts `ExecWithin`) without storing the uncompressed text `T`:

- **Two-level FKS deterministic static hashing** (`HashTable.lean`, `HashTableProg.lean`) in `≤ 54n + 10` words and `O(1)` lookup time (`≤ 52` instructions), proved unconditionally via a deterministic counting/Pigeonhole construction.
- **Distance-sensitive predecessor** (`DistPred.lean`, `DistPredMem.lean`, `DistPredProg.lean`) in linear space and `O(1 + log log(Δ + 2))` worst-case time via an explicit `y`-fast / van Emde Boas–style exponential-search Word-RAM structure on FKS tables.
- **Constant-time level ancestor** (`LevelAncestorLadder.lean`, `LevelAncestor.lean`, `LevelAncestorProg.lean`) in linear space via the Bender–Farach-Colton ladder + micro-tree universal lookup table decomposition.
- **Linear-space distance-sensitive weighted ancestor (Theorem 3)** (`RootedTree.lean`, `TreeDecomp.lean`, `HeavyPathWA.lean`, `HeavyPathWAProg.lean`, `TinyWA.lean`, `WeightedAncestor.lean`, `WeightedAncestorProg.lean`) via two-level centroid/heavy-path pruning, rank-predecessor + `DistPred` on paths, and universal lookup tables on tiny subtrees of size `O(log log n)`.
- **`O(e_T)`-space CDAWG binary SLP & `O(m)` blind search/verification** (`Strings.lean`, `SCDAWG.lean`, `CDAWGPartition.lean`, `CDAWGGrammar.lean`, `CDAWGSearch.lean`, `CDAWGGrammarMem.lean`, `CDAWGGrammarProg.lean`, `CDAWGBlindProg.lean`, `CDAWGSearchProg.lean`).
- **Optimal `O(m + occ)`-time listing in `O(ē_T)` space (Algorithm 1 & Theorem 1)** (`ContextualFrontier.lean`, `SCDAWGMem.lean`, `ContextualLeftDfs.lean`, `ContextualRightDfs.lean`, `ContextualListing.lean`).
- **Worst-case `O(1 + log log(λ + 2))`-delay enumeration in `O(ē_T)` static + `O(λ + 1)` working space (Algorithm 2 & Theorem 2)** (`EnumeratorTree.lean`, `EnumeratorMem.lean`, `EnumeratorState.lean`, `EnumeratorLeftEnter.lean`, `EnumeratorEnterProg.lean`, `EnumeratorStepProg.lean`, `EnumeratorNextProg.lean`, `EnumeratorExample2.lean`, `ContextualEnumerator.lean`).

## Formalized Results

| Source Reference (`main.tex`) | Description | Lean 4 Declaration |
|---|---|---|
| Definition 1 (`main.tex:127-133`) | Contextual Pattern Matching (`occ`, `λ`-context window, solution predicate) | `Papers.arxiv_2606_31030.Strings.SolvesContextualPM`, `Papers.arxiv_2606_31030.Strings.occ` |
| Preliminaries & Example 1 (`main.tex:145-427`) | SCDAWG, edge count `ē_T`, running example `"alabaralalabarda$"` (`occ = 7` for `P = "a"`, `λ = 2`) | `Papers.arxiv_2606_31030.Strings.eBar`, `Papers.arxiv_2606_31030.Strings.example1_alabaralalabarda` |
| Section 3.2 (`main.tex:387-411`) | `O(e_T)`-space CDAWG binary grammar, `O(1)` level ancestor, `O(m)` blind search & grammar verification without storing `T` | `Papers.arxiv_2606_31030.CDAWGGrammar.searchAndVerifyCode_spec` |
| Algorithm 1 & Theorem 1 (`thm:cpm`, `main.tex:433-475`) | Optimal `O(m + occ)` listing in `O(ē_T)` static compressed space (`span ≤ 227 · ē_T + 105`, time `≤ 400700m + 576·occ + 300`) | `Papers.arxiv_2606_31030.Contextual.contextual_pattern_matching_optimal` |
| Theorem 1 joint witness | Unconditional Word-RAM witness on `"alabaralalabarda$"`, `P = "a"`, `λ = 2`, `w = 24` (`occ = 7`) | `Papers.arxiv_2606_31030.Contextual.contextual_pattern_matching_witness` |
| Figure 3 & Example 2 (`main.tex:482-558`) | Enumerator tree `𝒯`, weights `3, 4, 5, 6`, weighted-ancestor jump `u* = sink`, all 5 right-contexts & `occ = 7` | `Papers.arxiv_2606_31030.Enumerator.example2_alabaralalabarda` |
| Algorithm 2 & Theorem 2 (`thm:enumerate`, `main.tex:477-566`) | `O(ē_T)`-space enumerator (`span ≤ 3491 · ē_T + 201`), `O(m)` preprocessing (`≤ 400700m + 260`), `O(1 + log log(λ + 2))` delay (`≤ 26000600 + 320·(⌊log₂(⌊log₂(λ+2)⌋+2)⌋+1)`), `O(λ + 1)` state space (`10λ + 32` words) | `Papers.arxiv_2606_31030.Enumerator.contextual_pattern_matching_enumerator` |
| Theorem 2 joint witness | Unconditional Word-RAM witness on `"alabaralalabarda$"`, `P = "a"`, `λ = 2`, `w = 24` (`7` yields + termination) | `Papers.arxiv_2606_31030.Enumerator.contextual_enumerator_witness` |
| Section 5 & Theorem 3 (`thm:weighted`, `main.tex:568-587`) | Linear-space `O(n)` distance-sensitive weighted ancestor queries (`span ≤ 1630n + 40`, time `≤ 13000100 + 160·(⌊log₂(⌊log₂((w(u)-t)⁺+2)⌋+2)⌋+1)`) for integer-weighted trees | `Papers.arxiv_2606_31030.WeightedAncestor.weighted_ancestor_theorem` |
| Theorem 3 joint witness | Unconditional 12-node weighted-tree Word-RAM witness (`w = 16`) | `Papers.arxiv_2606_31030.WeightedAncestor.weighted_ancestor_witness` |

## Module Map

- **Root export**: `Papers/arxiv_2606_31030.lean`
- **Word-RAM primitives & Theorem 3**:
  - `HashTable.lean`, `HashTableProg.lean`
  - `DistPred.lean`, `DistPredMem.lean`, `DistPredProg.lean`
  - `RootedTree.lean`, `TreeDecomp.lean`, `HeavyPathWA.lean`, `HeavyPathWAProg.lean`
  - `TinyWA.lean`, `WeightedAncestor.lean`, `WeightedAncestorProg.lean`
  - `LevelAncestorLadder.lean`, `LevelAncestor.lean`, `LevelAncestorProg.lean`
- **Strings, SCDAWG & Section 3.2 CDAWG search**:
  - `Strings.lean`, `SCDAWG.lean`
  - `CDAWGPartition.lean`, `CDAWGGrammar.lean`, `CDAWGSearch.lean`
  - `CDAWGGrammarMem.lean`, `CDAWGGrammarProg.lean`, `CDAWGBlindProg.lean`, `CDAWGSearchProg.lean`
- **Algorithm 1 & Theorem 1 (Optimal-Time Listing)**:
  - `ContextualFrontier.lean`, `SCDAWGMem.lean`, `ContextualLeftDfs.lean`, `ContextualRightDfs.lean`, `ContextualListing.lean`
- **Algorithm 2, Example 2 & Theorem 2 (Worst-Case-Delay Enumerator)**:
  - `EnumeratorTree.lean`, `EnumeratorMem.lean`, `EnumeratorState.lean`, `EnumeratorExample2.lean`
  - `EnumeratorLeftEnter.lean`, `EnumeratorEnterProg.lean`, `EnumeratorStepProg.lean`, `EnumeratorNextProg.lean`, `ContextualEnumerator.lean`
