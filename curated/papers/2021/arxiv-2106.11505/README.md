# Reasoning about Emergence of Collective Memory (`arXiv:2106.11505`)

Lean 4 (`v4.36.0`) formalization of R. Ramanujam, *"Reasoning about Emergence of Collective Memory"* (`arXiv:2106.11505`, TARK 2021, DOI `10.4204/EPTCS.335.26`).

All definitions, examples, decidability theorems, population-protocol characterizations, refutation theorems, non-vacuity witnesses, sharp repairs, and complexity reductions are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems. As documented in `## Refuted Key Results` and `## Formalization Notes`, the literal converse direction of Theorem 2 (Part 2) (`main.tex:585–588`) is refuted under the paper's signal-based transition rules (`StateChange Γ Q`) and monochromatic signal stability, paired with a compiling non-vacuity witness and a sharp repair (`StateBasedMemorySystem`) matching the paper's parenthetical remarks (`main.tex:600–602`).

## Source & Attribution

- **Title**: *Reasoning about Emergence of Collective Memory*
- **Author(s)**: R. Ramanujam
- **Copyright**: Copyright © 2021 R. Ramanujam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.11505v1 (`arXiv:2106.11505v1`); DOI: https://doi.org/10.4204/EPTCS.335.26
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 2, Part 2 — literal converse (`main.tex:585–588`, `arXiv:2106.11505`)**: refuted by `Papers.arxiv_2106_11505.theorem2_part2_literal_converse_false` (via `Papers.arxiv_2106_11505.uniformMemorySystem_computesPredicate_add_closed`, `Papers.arxiv_2106_11505.not_exists_uniformMemorySystem_geTwo`, `Papers.arxiv_2106_11505.not_exists_uniformMemorySystem_even`, and `Papers.arxiv_2106_11505.computableByPopulationProtocol_geTwo`), with standing-hypothesis non-vacuity witness `Papers.arxiv_2106_11505.exists_uniformMemorySystem_computes_nonempty` and sharp repair `Papers.arxiv_2106_11505.computableByStateBasedMemorySystem_iff_computableByPopulationProtocol` / `Papers.arxiv_2106_11505.computableByStateBasedMemorySystem_iff_isSemilinearSet`. Downstream results not formalized (depend on refuted Theorem 2, Part 2 literal converse): none (no subsequent theorem in `main.tex` depends on the refuted literal converse; the forward inclusion `Papers.arxiv_2106_11505.uniformMemorySystem_computesPredicate_imp_computableByPopulationProtocol` and `Papers.arxiv_2106_11505.uniformMemorySystem_computesPredicate_imp_isSemilinearSet` are proved in full).

## Main Results

| Source label (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2106_11505` | Module | Summary |
| :--- | :--- | :--- | :--- |
| §2 Def. 1–2 (`main.tex:373–449`) | `SignalDist`, `MemorySystem`, `MemorySystem.Step`, `MemorySystem.configLTS`, `MaximalHistory` | `Defs` | Signal distributions, neighbourhood-triggered memory systems, `Cslib.LTS` dynamics, maximal histories |
| §2.2 Def. 3 (`main.tex:455–483`) | `EventuallyStableFor`, `InCollectiveMemory`, `IsSpanning`, `IsNeighbourhoodFair`, `SupportsCollectiveMemory`, `SupportsCollectiveMemoryNbdFair` | `Defs` | Collective memory stability and spanning / neighbourhood-fairness emergence definitions |
| §2.3 Examples (`main.tex:487–514`) | `majoritySystem_even_split_not_supports`, `majoritySystem_predatory_bad_dominates` | `MajorityExample` | Even-split failure on 4 agents; predatory dominance of initial minority signal `bad` on 5 agents |
| §2.4 Subclasses (`main.tex:521–540`) | `IsPairwise`, `IsSizeDependent`, `IsHierarchical`, `UniformMemorySystem`, `PopulationProtocol` | `Defs` | Pairwise, size-dependent, hierarchical subclasses, anonymous uniform memory systems, and population protocols |
| §2.5 Theorem 1 (`main.tex:574–577`) | `computableByPopulationProtocol_iff_isSemilinearSet`, `computableByPopulationProtocol_iff_presburgerDefinable` | `SemilinearExtraction`, `PopulationProtocols`, `ConeExtraction` | Full Angluin–Aspnes–Eisenstat characterization: population-protocol computable ↔ semilinear ↔ Presburger-definable (`FirstOrder.Language.presburger`) |
| §2.5 Theorem 2, Part 1 (`main.tex:583–585`) | `supportsCollectiveMemory_iff_bscc`, `decidableSupportsCollectiveMemory`, `supportsCollectiveMemoryNbdFair_iff_fairSCC`, `decidableSupportsCollectiveMemoryNbdFair` | `EmergenceDecidability` | Exact BSCC and fair-SCC characterizations and constructive `Decidable` instances for emergence of collective memory |
| §2.5 Theorem 2, Part 2 (`main.tex:585–603`) | `uniformMemorySystem_computesPredicate_imp_isSemilinearSet`, `uniformMemorySystem_computesPredicate_imp_computableByPopulationProtocol`, `theorem2_part2_literal_converse_false`, `exists_uniformMemorySystem_computes_nonempty`, `computableByStateBasedMemorySystem_iff_isSemilinearSet` | `MemorySystemPower` | Forward inclusion (`⊆`), additivity obstruction refuting the literal converse, non-vacuity witness, and sharp repair via `StateBasedMemorySystem` |
| §2.5 Def. 4 (`main.tex:607–639`) | `parikhImage`, `weightedParikhImage`, `alphaProj`, `presburgerFilter`, `ParikhAutomaton`, `ParikhAutomaton.language` | `Defs` | Parikh images, alphabetic projection, Presburger filtering, and Parikh automata (using `Cslib.Automata.NA.FinAcc`) |
| §3 Logic & §3.1 Examples (`main.tex:660–773`) | `Term`, `CmpOp`, `Formula`, `Sat`, `ModelSatisfies`, `sat_collectiveMemory_iff_inCollectiveMemory`, `sat_collectiveAmnesia`, `sat_exampleExactDist`, `sat_exampleAlternating`, `sat_examplePrevThreshold` | `Logic` | Counting linear-time temporal logic with past, free-variable coincidence, collective memory / amnesia equivalences, and Section 3.1 examples |
| §3.2 Theorem 3 (`main.tex:793–796`) | `not_modelSatisfies_iff_hasTableauRun`, `decidableModelSatisfies`, `card_tableauState_of_qf_sentence`, `cnfUnsat_iff_modelSatisfies`, `cnfFormula_size_le`, `card_cnfNode_le` | `ModelChecking`, `ModelCheckingComplexity` | Hintikka/Büchi tableau decision procedure (`Decidable (ModelSatisfies M val φ)`), quantifier-free state-space bound, and polynomial-time CNF-UNSAT reduction |

## Formalization Notes

1. **Theorem 2, Part 2 literal converse (`main.tex:585–603`, `arXiv:2106.11505`)**:
   Under the paper's definition of a memory system (`main.tex:405–439`), each transition rule specifies a signal-based update map $\sigma : \Gamma \to Q \times Q$ (so at most one state pair $(q, q')$ is moved for each signal $\gamma \in \Gamma$) and computational acceptance is defined by eventual monochromatic stabilization of emitted signals (`main.tex:550–559`). We prove (`Papers.arxiv_2106_11505.uniformMemorySystem_computesPredicate_imp_isSemilinearSet`) that every predicate stably computed by such a `UniformMemorySystem` is semilinear and hence computable by a population protocol. However, the literal converse stated in `main.tex:585–588` does not hold under these constraints: by the Additivity Obstruction Theorem (`Papers.arxiv_2106_11505.uniformMemorySystem_signalStable_add` and `Papers.arxiv_2106_11505.uniformMemorySystem_computesPredicate_add_closed`), every monochromatic $\gamma$-stable configuration above the maximum rule size is characterized purely by its support belonging to the $\gamma$-safe state set, which forces both the accepting set $P$ and the rejecting set $P^c$ (above $\max(3, \text{maxRuleSize})$) to be closed under vector addition. Consequently, neither $\{x : \text{Fin } 2 \to \mathbb{N} \mid 2 \le x_0\}$ nor $\{x : \text{Fin } 2 \to \mathbb{N} \mid \text{Even}(x_0)\}$ is stably computable by any `UniformMemorySystem` (`Papers.arxiv_2106_11505.not_exists_uniformMemorySystem_geTwo`, `Papers.arxiv_2106_11505.not_exists_uniformMemorySystem_even`, and `Papers.arxiv_2106_11505.theorem2_part2_literal_converse_false`), even though both are population-protocol computable (`Papers.arxiv_2106_11505.computableByPopulationProtocol_geTwo`, `Papers.arxiv_2106_11505.computableByPopulationProtocol_even`) and `UniformMemorySystem.ComputesPredicate` is non-vacuous (`Papers.arxiv_2106_11505.exists_uniformMemorySystem_computes_nonempty`). As anticipated by the paper's own parenthetical remark on the output function and transition details (`main.tex:600–602`), allowing finite-neighbourhood state-based rules together with an external output map $Q \to \text{Bool}$ (`Papers.arxiv_2106_11505.StateBasedMemorySystem`) restores the exact equivalence with population protocols and semilinear sets (`Papers.arxiv_2106_11505.computableByStateBasedMemorySystem_iff_computableByPopulationProtocol`, `Papers.arxiv_2106_11505.computableByStateBasedMemorySystem_iff_isSemilinearSet`).

2. **Theorem 3 model-checking complexity (`main.tex:793–796`, `arXiv:2106.11505`)**:
   We formalize full decidability of the model checking problem (`Papers.arxiv_2106_11505.decidableModelSatisfies`) via a Hintikka/Büchi tableau product automaton (`Papers.arxiv_2106_11505.not_modelSatisfies_iff_hasTableauRun`) and prove the explicit singly exponential tableau state-space bound on quantifier-free sentences (`Papers.arxiv_2106_11505.card_tableauState_of_qf_sentence`). Regarding the paper's complexity statement ("linear in $M$ and singly exponential in $\varphi$"), we also formalize a polynomial-time reduction from propositional CNF-UNSAT (`Papers.arxiv_2106_11505.cnfUnsat_iff_modelSatisfies`, `Papers.arxiv_2106_11505.cnfFormula_size_le`, `Papers.arxiv_2106_11505.card_cnfNode_le`): every CNF formula $\psi$ with $s$ variables and $m$ clauses reduces to a 3-agent, 3-signal memory system `cnfMemorySystem ψ` with $|Q| \le 3(2sm + s + 3m + 5)$ (hence polynomial configuration-graph size $|G_M| = |Q|^3$) and a sentence `cnfFormula (codeWidth m)` of size $O(\log m)$ (so $2^{O(|\varphi|)}$ is also polynomial in $m$). Consequently, an algorithm running in time polynomial in $|M|$ (or $|G_M|$) and singly exponential in $|\varphi|$ for general quantified sentences would imply $\mathrm{coNP} \subseteq \mathrm{P}$, while quantifier-free sentences do enjoy the singly exponential tableau bound in $|\varphi|$ and linear dependence on $|G_M|$.

## Upstream Reuse

- **Mathlib**: `FirstOrder.Language.presburger`, `FirstOrder.Language.presburger.definable_iff_isSemilinearSet`, `IsSemilinearSet`, `IsLinearSet`, `IsProperLinearSet`, `geometric_hahn_banach_open`, `Convex.closure_interior_eq_closure_of_nonempty_interior`, `WellQuasiOrderedLE` / `Set.IsPWO.exists_monotone_subseq`, `Relation.ReflTransGen`, `Matrix.adjugate`.
- **CSLib**: `Cslib.LTS`, `Cslib.LTS.OmegaExecution`, `Cslib.Automata.NA.FinAcc`.

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2106_11505
lake exe axioms --module Papers.arxiv_2106_11505
lake exe runLinter --no-build
```
