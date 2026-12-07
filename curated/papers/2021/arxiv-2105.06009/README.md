# Verification of the Incremental Merkle Tree Algorithm with Dafny (`arXiv:2105.06009`)

Lean 4 (`v4.36.0`) formalization of Franck Cassez, *Verification of the Incremental Merkle Tree
Algorithm with Dafny* (`arXiv:2105.06009`). All definitions, algorithms, total-correctness
proofs, memory-safety proofs, linear time/space bounds, Section 5 algorithmic optimisations, and
Figure 1 worked examples are proved unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_2105_06009`.

## Source & Attribution

- **Title**: *Verification of the Incremental Merkle Tree Algorithm with Dafny*
- **Author(s)**: Franck Cassez
- **Copyright**: Copyright © 2021 Franck Cassez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.06009 (`arXiv:2105.06009`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2105_06009.lean`: public umbrella re-exporting all submodules.
- `Papers/arxiv_2105_06009/Trees.lean`: non-empty binary trees (`Tree`), completeness
  (`Tree.IsComplete`), synthesized-attribute decoration (`Tree.IsDecoratedWith`), leaf indexing
  (`Tree.IsLeavesIndexedFrom`), right-padding (`padRight`), `buildMerkle`, `zeroHash` /
  `zeroHashes`, MSB-first binary path encodings and successor paths (`natToBitList`,
  `bitListToNat`, `nextPath`), and sibling/right-zero structural lemmas.
- `Papers/arxiv_2105_06009/RecursiveAlgorithms.lean`: recursive path-based `computeRootUp`
  (Listing A.1) and `insertValue` (Listing A.2), their total-correctness theorems (Listings A.3
  and A.4), and their index-based equivalents `computeRootUpWithIndex` (Listing A.5) and
  `insertValueWithIndex`.
- `Papers/arxiv_2105_06009/DepositContract.lean`: Deposit Smart Contract (DSC) state
  (`DepositState`), class invariant (`DepositState.Valid`), `initZeroHashes`, `initDepositState`,
  imperative `getDepositRoot` (Listing A.6) and `deposit` (Listing A.7), iterated deposit
  correctness (`depositSeq_getDepositRoot_eq_buildMerkle`), Section 5 optimisations including
  the guarded Solidity `deposit` equivalence (`depositSolidity_eq_some_deposit`,
  `depositSolidityPlusOne_eq_some_deposit`, Listing A.8), and Figure 1 worked examples and
  joint-hypothesis non-vacuity witnesses.

### Upstream Reuse

Fixed-width MSB-first binary encodings, binary decoding, and binary path increment reuse
`CslibFrontier.Foundations.Data.BitString.List.Binary` (`Cslib.BitString.binaryWord`,
`Cslib.BitString.binaryValue`) and `CslibFrontier.Foundations.Data.BitString.Counter`
(`Cslib.BitString.increment`, `Cslib.BitString.lsbValue`).

## Source-to-Lean Correspondence

| Source (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2105_06009` |
| :--- | :--- |
| §2 (`L318–423`): Complete binary trees, Merkle trees, $2^h$ leaves, $2^{h+1}-1$ nodes, $\overline{L}$, `buildMerkle` | `Tree`, `Tree.IsComplete`, `Tree.IsDecoratedWith`, `Tree.IsComplete.length_leaves`, `Tree.IsComplete.numNodes_eq`, `padRight`, `buildMerkle`, `buildMerkle_isComplete`, `buildMerkle_isDecoratedWith`, `buildMerkle_leaves` |
| §3 (`L540–553`, `L609–624`): Paths, siblings, $\mathbf{zero}^l$, boxed right-sibling zero-hash lemma | `Tree.nodeAt?`, `Tree.siblingAt?`, `HasSiblingsOnPath`, `zeroHash`, `zeroHashes`, `right_sibling_eq_zeroHash`, `rootVal_eq_zeroHash_of_all_zero` |
| §3 (`L664–678`): Successor path decomposition $w.0.1^k \mapsto w.1.0^k$ | `natToBitList`, `bitListToNat`, `nextPath`, `nextPath_decomposition`, `nextPath_natToBitList` |
| §3 Listing A.1 (`L595–606`), §4 Listing A.3 (`L787–806`): `computeRootUp`, linear steps, `computeRootUpIsCorrectForTree` | `computeRootUp`, `computeRootUpSteps_eq_length`, `computeRootUp_isCorrect_for_tree`, `computeRootUp_buildMerkle_eq_rootVal` |
| §3 Listing A.2 (`L694–707`), §4 Listing A.4 (`L829–857`): `insertValue`, `insertValuetIsCorrectInATree` | `insertValue`, `length_insertValue`, `insertValue_right_irrelevant`, `insertValue_isCorrect_in_tree`, `insertValue_isCorrect_in_indexed_tree` |
| §4 Listing A.5 (`L874–909`): `computeRootUpWithIndex`, `insertValueWithIndex`, equivalences | `computeRootUpWithIndex`, `computeRootUpWithIndex_eq_computeRootUp`, `insertValueWithIndex`, `insertValueWithIndex_eq_insertValue` |
| §4 (`L1013`), §5 (`L1073–1074`): `init_zero_hashes`, `constructor`, Optimisation 1 (arbitrary initial `branch`) | `initZeroHashes`, `initZeroHashes_eq_zeroHashes`, `initDepositState`, `initDepositState_valid` |
| §4 Listing A.6 (`L913–942`): `get_deposit_root()`, loop invariant, linear steps, correctness | `getDepositRootLoop`, `getDepositRoot`, `getDepositRootSteps_eq`, `getDepositRootLoop_eq_computeRootUpWithIndex`, `getDepositRoot_eq_buildMerkle_rootVal` |
| §4 Listing A.7 (`L957–993`): `deposit(v)`, memory safety, loop invariant, tightness, correctness | `depositLoop`, `deposit`, `depositLoop_inBounds_and_eq_insertValueWithIndex`, `depositLoop_full_reaches_height`, `deposit_valid`, `depositSeq_getDepositRoot_eq_buildMerkle` |
| §5 Listing A.8 (`L1078–1105`): Optimisation 2 (Solidity guarded `deposit`, `C1` always holds, `assert(false)` unreachable) | `depositSolidityLoop`, `depositSolidity`, `depositSolidityPlusOneLoop`, `depositSolidityPlusOne`, `depositSolidityLoop_eq_some_depositLoop`, `depositSolidity_eq_some_deposit`, `depositSolidityPlusOne_eq_some_deposit` |
| Figure 1 (`L460–538`, `L576–579`, `L632–634`, `L710–714`): Concrete height-3 tree and witnesses | `exampleHash`, `exampleList`, `exampleFigureTree`, `example_buildMerkle_eq_figureTree`, `example_buildMerkle_rootVal`, `example_computeRootUp_pi1`, `example_computeRootUp_pi2`, `example_insertValue_pi1`, `example_depositSeq_arbitrary_branch`, `example_dsc_joint_nonvacuous`, `example_indexed_tree_nonvacuous` |

## Formalization Notes

- **Generic node type and uninterpreted hash**: Following Section 2 (`main.tex:336`, footnote 7),
  all tree, recursive, and DSC algorithms and proofs are parameterized over an arbitrary
  universe-polymorphic node type `α : Type u`, default value `zero : α`, and binary combining
  function `hash : α → α → α`. The concrete integer instantiation `hash(x, y) = x - y - 1`,
  `zero = 0`, and `L₂ = [3, 6, 2, -2, 4]` from Section 2 and Figure 1 is verified explicitly in
  `DepositContract.lean`.
- **Bottom-up vs. top-down sibling indexing in Listings A.6 and A.7**: As noted in Section 4
  (`main.tex:735–740`), the simplified Dafny listings omit the reversal between the DSC's
  bottom-up arrays `branch` and `zero_hashes` (where index `0` is leaf level `0`, matching
  Figure 1 and the executable loop bodies) and the top-down sequences consumed by
  `computeRootUpWithIndex` and `insertValueWithIndex` (where index `0` is level `h - 1`).
  In Lean, `AreSiblingsAtIndex` and the loop invariants `getDepositRootLoop_eq_computeRootUpWithIndex`
  and `depositLoop_inBounds_and_eq_insertValueWithIndex` make this reversal (`branch.reverse`,
  `zeroHashes.reverse`) explicit while proving the exact bottom-up executable loops of
  Listings A.6 and A.7.
- **Listing A.4 (`insertValue_isCorrect_in_tree` and `insertValue_isCorrect_in_indexed_tree`)**:
  Both the general path-addressed version on `Tree α` (taking `p = natToBitList k r.height`) and
  the explicit leaf-indexed version on `Tree (α × ℕ)` matching `hasLeavesIndexedFrom(r, 0)` and
  `nodeAt(p, r) == leavesIn(r)[k]` are proved. In both theorems, the precondition
  `k < r.leaves.length - 1` strictly implies `1 ≤ r.height = p.length`, so the redundant
  `1 ≤ |p|` guard from Listing A.4 is not required as a separate hypothesis.
- **Section 5 Optimisation 2 (Listing A.8)**: Both the `size = count` loop formulation
  (`depositSolidity`, matching Listing A.7's exit condition `size % 2 == 0`) and the Ethereum 2.0
  Solidity `size' = count + 1` convention (`depositSolidityPlusOne`, exit condition
  `size' % 2 == 1`) are formalized with an explicit `Option` return (`none` modeling
  `assert(false)`) and proved equal to `some (deposit ...)` whenever `s.count < 2 ^ treeHeight - 1`.
