# Complexity of Model Checking Second-Order Hyperproperties on Finite Structures

Lean 4 (`v4.36.0`) formalization of **Bernd Finkbeiner, Hadar Frenkel, and Tim Rohde**,
*Complexity of Model Checking Second-Order Hyperproperties on Finite Structures*
(`arXiv:2601.12361`).

All definitions, observations, lemmas, corollaries, examples, and theorems from Sections 2–7 of
`main.tex` are formalized and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib` and
`CslibFrontier`'s multi-tape Turing machine complexity classes (`L`, `P`, `PSPACE`, `PH`, `EXP`,
`EXPSPACE`), alternating games, and uniform Boolean circuit tableaux.

## Source & Attribution

- **Title**: *Complexity of Model Checking Second-Order Hyperproperties on Finite Structures*
- **Author(s)**: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde
- **Copyright**: Copyright © 2026 Bernd Finkbeiner, Hadar Frenkel, Tim Rohde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.12361 (`arXiv:2601.12361`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results Mapping

All Lean declarations reside in `namespace Papers.arxiv_2601_12361` and are re-exported by
`Papers/arxiv_2601_12361.lean`.

| Paper Reference (`main.tex`) | Statement Summary | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Section 2 (`main.tex:195-334`) | Acyclic & tree-shaped Kripke structures, Hyper²LTL, `Σ_k`/`Π_k`, Fixpoint Hyper²LTL_fp, unique least fixpoint | `KripkeStructure`, `KripkeStructure.IsAcyclic`, `KripkeStructure.IsTreeShaped`, `QFFormula`, `Formula`, `Formula.IsSigmaK`, `Formula.IsPiK`, `FpFormula`, `fixpointSol_eq_singleton`, `fixpointIter_eq_lfp` | `Defs.lean`, `Semantics.lean` |
| Example `ex:fp` (`main.tex:340-348`) | Multi-step least-fixpoint common-knowledge example | `exFpFormula`, `exFpKripke`, `exFpKripke_fixpointLfp`, `fixpointLfp_exFpLiteral_eq_empty`, `exFpKripkeFail_separates_literal` | `CombinedComplexity.lean` |
| Observation `proofs:treeremark` (`main.tex:375-378`) | A tree-shaped Kripke structure with `n` states has at most `n` traces, each leaf yielding a unique trace | `tree_card_traces_le`, `tree_leaf_unique_path`, `tree_traces_eq_extract` | `Traces.lean` |
| Lemma `lemma:noquantifiershyperltl` (`main.tex:380-383`) | Quantifier-free HyperLTL evaluates in `P` on tree-shaped Kripke structures | `evalQF_on_tree_mem_P`, `evalQF_on_tree_combined_mem_P` | `QFEval.lean` |
| Corollary `lemma:noquantifiers` (`main.tex:385-388`) | Quantifier-free Hyper²LTL evaluates in `P` on tree-shaped Kripke structures under fixed trace and trace-set assignments | `evalQF_on_tree_with_sets_mem_P` | `QFEval.lean` |
| Corollary `cor:noquantifiers` (`main.tex:393-396`) | Quantifier-free Hyper²LTL evaluates in `P` on finite sets of traces | `evalQF_on_finTraces_mem_P` | `QFEval.lean` |
| Lemma `proofs:fppcomplete:inp` (`main.tex:398-400`) | `MC[Fixpoint, Tree]` is in `P` (data complexity) | `mcFixpointTree_mem_P` | `FixpointEval.lean` |
| Def. Horn-SAT (`main.tex:437-441`) | 3-literal Horn satisfiability and its log-space `P`-completeness | `HornFormula3`, `HornSAT3`, `hornSAT3_logSpaceComplete` | `HornSAT.lean` |
| Theorem `proofs:fppcomplete:complete` (`main.tex:443-445`) | `MC[Fixpoint, Tree]` is `P`-complete (under logarithmic-space reductions) | `mcFixpointTree_logSpaceHard`, `mcFixpointTree_logSpaceComplete`, `mcFixpointTree_polyTimeComplete` | `FixpointTreeLogSpace.lean` |
| Observation `proofs:dagremark` (`main.tex:520-523`) | An acyclic Kripke structure with `n` states has at most `2^n` traces | `acyclic_card_traces_le`, `acyclic_traces_eq_extract` | `Traces.lean` |
| Lemma `proofs:fpexpcomplete:inexp` (`main.tex:525-527`) | `MC[Fixpoint, Acyclic]` is in `EXP` (data complexity) | `mcFixpointAcyclic_mem_EXP` | `AcyclicUpper.lean` |
| Theorem `proofs:fpexpcomplete:complete` (`main.tex:534-536`) | `MC[Fixpoint, Acyclic]` is `EXP`-complete | `mcFixpointAcyclic_expHard`, `mcFixpointAcyclic_expComplete` | `FixpointAcyclic.lean` |
| Lemma `proofs:hierarchycomplete:lowerboundgen` (`main.tex:599-601`) | Evaluating `Σ_k` / `Π_k` Hyper²LTL over finite trace sets lies in `Σ^p_{k+1}` / `Π^p_{k+1}` | `finModelSat_sigmaK_mem_SigmaP`, `finModelSat_piK_mem_PiP` | `HierarchyTreeUpper.lean` |
| Observation `proofs:hatvarphi` (`main.tex:608-611`) | Duality `φ ↦ φ.dual` flips satisfaction, exchanges `Σ_k` and `Π_k`, preserves alternations, and is poly-time | `Formula.satisfies_dual_iff`, `Formula.soAlternations_dual`, `Formula.outermostSO_dual`, `Formula.isSigmaK_dual_iff`, `Formula.isPiK_dual_iff`, `computableInPolyTime_dual` | `Semantics.lean` |
| Corollary `proofs:hierarchycomplete:lowerbound` (`main.tex:659-661`) | `MC[Σ_k-Hyper²LTL, Tree] ∈ Σ^p_{k+1}` and `MC[Π_k-Hyper²LTL, Tree] ∈ Π^p_{k+1}` | `mcHyper2Tree_sigmaK_mem_SigmaP`, `mcHyper2Tree_piK_mem_PiP` | `HierarchyTreeUpper.lean` |
| Corollary `proofs:hierarchycomplete:pspace` (`main.tex:666-668`) | `MC[Hyper²LTL, Tree]` is in `PSPACE` (data complexity) | `mcHyper2Tree_mem_PSPACE` | `HierarchyTreeUpper.lean` |
| Theorem `proofs:hierarchycomplete:complete` (`main.tex:591-594`) | `MC[Σ_k-Hyper²LTL, Tree]` is `Σ^p_{k+1}`-complete and `MC[Π_k-Hyper²LTL, Tree]` is `Π^p_{k+1}`-complete | `mcHyper2Tree_sigmaPComplete`, `mcHyper2Tree_piPComplete` | `HierarchyTree.lean` |
| Corollary `proofs:exphierarchy:lowerbound` (`main.tex:793-795`) | `MC[Σ_k-Hyper²LTL, Acyclic] ∈ Σ^{EXP}_{k+1}` and `MC[Π_k-Hyper²LTL, Acyclic] ∈ Π^{EXP}_{k+1}` | `mcHyper2Acyclic_sigmaK_mem_SigmaEXP`, `mcHyper2Acyclic_piK_mem_PiEXP` | `ExpHierarchyUpper.lean` |
| Corollary `proofs:exphierarchy:expspace` (`main.tex:801-803`) | `MC[Hyper²LTL, Acyclic]` is in `EXPSPACE` (data complexity) | `mcHyper2Acyclic_mem_EXPH`, `mcHyper2Acyclic_mem_EXPSPACE` | `ExpHierarchyUpper.lean` |
| Theorem `proofs:exphierarchy:complete` (`main.tex:805-808`) | `MC[Σ_k-Hyper²LTL, Acyclic]` is `Σ^{EXP}_{k+1}`-complete and `MC[Π_k-Hyper²LTL, Acyclic]` is `Π^{EXP}_{k+1}`-complete | `mcHyper2Acyclic_sigmaEXPHard`, `mcHyper2Acyclic_sigmaEXPComplete`, `mcHyper2Acyclic_piEXPHard`, `mcHyper2Acyclic_piEXPComplete` | `ExpHierarchyAcyclic.lean` |
| Lemma `proofs1:trees:inpspace` (`main.tex:849-851`) | `MC[Hyper²LTL, Tree]` is in `PSPACE` in the combined size of `(K, φ)` | `mcHyper2TreeCombined_mem_PSPACE` | `CombinedHyper2Upper.lean` |
| Theorem `proofs:pspacecomplete:fpfp` (`main.tex:865-867`) | `MC[Fixpoint, Tree]` is `PSPACE`-complete in the combined input `(K, φ)` | `mcFixpointTreeCombined_mem_PSPACE`, `mcFixpointTreeCombined_pspaceHard`, `mcFixpointTreeCombined_pspaceComplete` | `CombinedFpUpper.lean`, `CombinedComplexity.lean` |
| Theorem `proofs:pspacecomplete:full` (`main.tex:869-871`) | `MC[Hyper²LTL, Tree]` is `PSPACE`-complete in the combined input `(K, φ)` | `mcHyper2TreeCombined_pspaceHard`, `mcHyper2TreeCombined_pspaceComplete` | `CombinedComplexity.lean` |

## Formalization Notes

1. **Consistency guard in the Horn-SAT reduction (`main.tex:490-491`, `arXiv:2601.12361`)**:
   In Section 3.1, the final consistency check of the fixed Fixpoint Hyper²LTL_fp formula is written
   as `∀ π ∈ A. ∀ π' ∈ A. ¬□(pos_π ↔ neg_{1,π'})` (`Papers.arxiv_2601_12361.phiHornRaw`).
   Because the positive-assignment branches have `neg₁` identically false and the
   negative-assignment branches have `pos` identically false, any pair `(π, π')` with `π` a
   negative-assignment branch and `π'` a positive-assignment branch satisfies `□(pos_π ↔ neg_{1,π'})`
   trivially (both propositions are false at every step). Consequently, the unguarded formula fails
   even on the satisfiable empty Horn formula `⟨0, []⟩`, as formally witnessed by
   `Papers.arxiv_2601_12361.hornToTree_empty_not_models_phiHornRaw` (alongside
   `Papers.arxiv_2601_12361.emptyHorn_mem_hornSAT3` and
   `Papers.arxiv_2601_12361.hornToTree_isTreeShaped`). Adding the non-emptiness guard `◇ pos_π`
   (`Papers.arxiv_2601_12361.phiHorn`) ensures that only pairs sharing a genuine positive
   encoding of a variable identifier are compared, restoring the exact equivalence
   `Papers.arxiv_2601_12361.hornToTree_models_phiHorn_iff` and yielding the full log-space
   `P`-completeness proof (`Papers.arxiv_2601_12361.mcFixpointTree_logSpaceComplete`).

2. **Base-case scoping in Example `ex:fp` (`main.tex:342`, `arXiv:2601.12361`)**:
   The displayed formula of Example `ex:fp` (`main.tex:342`) writes a single fixpoint rule
   `∀ π ∈ X. ∀ π' ∈ 𝔊. (□ a_{π'} ∨ □(a_π ↔ a_{π'}) ∨ □(b_π ↔ b_{π'})) → π' ▷ X`
   (`Papers.arxiv_2601_12361.exFpFormulaLiteral`). Because the quantifier `∀ π ∈ X` scopes over
   the base disjunct `□ a_{π'}`, the empty set `X = ∅` vacuously satisfies the rule and is always
   the unique least fixpoint (`Papers.arxiv_2601_12361.fixpointLfp_exFpLiteral_eq_empty`).
   Separating the base clause `∀ π' ∈ 𝔊. □ a_{π'} → π' ▷ X` from the propagation rule
   (`Papers.arxiv_2601_12361.exFpFormula`) yields the least-fixpoint behavior described in the
   accompanying prose (`main.tex:343-345`), demonstrated across three iterations on `exFpKripke`
   (`Papers.arxiv_2601_12361.exFpKripke_fixpointLfp`) and separated from the literal formula on
   `exFpKripkeFail` (`Papers.arxiv_2601_12361.exFpKripkeFail_separates_literal`).

3. **Tree-shaped edge case & strict prenex normal form (`main.tex:212`, `main.tex:746-768`)**:
   - In the definition of tree-shaped Kripke structures (`main.tex:212`), clause (2) ("no `s` with
     `(s, s₀) ∈ δ`") is formalized with `s ≠ s₀` (`KripkeStructure.IsTreeShaped`, matching clause
     (1)'s `s ≠ s'`) so that 1-state trees with a single self-loop `(s₀, s₀)` are permitted while
     all trees with at least two states still satisfy `∀ s, (s, s₀) ∉ δ`
     (`Papers.arxiv_2601_12361.KripkeStructure.IsTreeShaped.no_incoming_init`).
   - In Sections 5 and 6, the paper places quantifier-free syntactic sugar (`∃`, `∀` under Boolean
     connectives) in the body and remarks (`main.tex:291-294`) that quantifiers can be pulled into
     strict prenex Hyper²LTL syntax. Our formalization constructs strict prenex `Formula` values
     directly (`phiSigmaTree`, `phiPiTree`, `phiSigmaAcyclic`, `phiPiAcyclic`), using sentinel
     traces and `wrapNonemptyFrom` (`StarTree.lean`) to keep second-order trace-set instantiations
     nonempty without adding extra second-order alternations.

## Module Architecture

- `Defs.lean`, `Semantics.lean`: Core syntax, semantics, alternation hierarchy, duality, fixpoint
  semantics, decision problems, and binary encodings (`encKripke`, `encQFFormula`, `encFormula`,
  `encFpFormula`).
- `StructureCheck.lean`, `Traces.lean`, `QFEval.lean`: Polynomial-time well-formedness, acyclicity,
  and tree-shape deciders; exact trace bounds and extraction; quantifier-free DP evaluator.
- `FixpointEval.lean`, `LogSpaceWriter.lean`, `HornSAT.lean`, `FixpointTree.lean`,
  `FixpointTreeLogSpace.lean`: Section 3 (`P`-completeness of `MC[Fixpoint, Tree]` under log-space
  reductions).
- `AcyclicUpper.lean`, `LayeredDAG.lean`, `SuccinctDAG.lean`, `SuccinctDAGPolyTime.lean`,
  `SuccinctDAGProps.lean`, `FixpointAcyclicEM.lean`, `FixpointAcyclic.lean`: Section 4
  (`EXP`-completeness of `MC[Fixpoint, Acyclic]`).
- `HierarchyTreeUpper.lean`, `StarTree.lean`, `HierarchyTreeEnc.lean`, `HierarchyTree.lean`:
  Section 5 (`Σ^p_{k+1}` / `Π^p_{k+1}`-completeness and `PSPACE` containment on trees).
- `ExpHierarchyUpper.lean`, `ExpHierarchyEnc.lean`, `ExpHierarchyEval.lean`,
  `ExpHierarchyAcyclic.lean`: Section 6 (`Σ^{EXP}_{k+1}` / `Π^{EXP}_{k+1}`-completeness and
  `EXPSPACE` containment on acyclic structures).
- `CombinedHyper2Upper.lean`, `CombinedFpRules.lean`, `CombinedFpUpper.lean`,
  `CombinedComplexity.lean`: Section 7 (`PSPACE`-completeness in combined input size on trees),
  non-vacuity witnesses, and Example `ex:fp`.

## Upstream Libraries Reused

- **`CslibFrontier` (`Cslib.Complexity`, `Cslib.Circuits.Boolean`, `Cslib.Logic.PL`,
  `Turing.MultiTapeTM`)**:
  - Complexity classes and completeness frameworks: `L`, `P`, `PSPACE`, `SigmaP`, `PiP`, `PH`,
    `EXP`, `EXPSPACE`, `LogSpaceHard`, `LogSpaceComplete`, `PolyTimeReducible`, `PSPACEHard`,
    `PSPACEComplete`, `PH_subset_PSPACE`.
  - Alternating games and Savitch's theorem: `Alternation`, `IsGameVerifier`,
    `mem_PSPACE_iff_exists_isGameVerifier`, `alternation_append_iff`, `TQBFCNF`,
    `TQBFCNF_pspaceComplete`.
  - Uniform Boolean circuit tableaux and succinct encodings: `Tableau`, `Tableau.Decoder`,
    `Tableau.Succinct`, `CircuitValue`, `CNF`, `QBF`, `QBF.rounds`.
  - Multi-tape Turing machine polynomial-time & log-space combinators and canonical binary
    encodings (`encNat`, `encUnary`, `encBool`, `encBits`, `encPair`, `encList`, `encOption`).
- **`Mathlib`**: `Set`, `Finset`, `Polynomial`, `Relation.TransGen`, `List`, `Nat.Bitwise`, and
  tactic automation.
