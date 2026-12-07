# Schlegel Diagram and Optimizable Immediate Snapshot Protocol

Lean 4 (`v4.36.0`) formalization of Susumu Nishimura, *"Schlegel Diagram and Optimizable
Immediate Snapshot Protocol"* (`arXiv:1711.07135`).

All formalized definitions, theorems, lemmas, protocol soundness proofs, specialization
equivalences, counterexamples, and 3-process joint witnesses compile with zero `sorry`s
unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Schlegel Diagram and Optimizable Immediate Snapshot Protocol*
- **Author(s)**: Susumu Nishimura
- **Copyright**: Copyright © 2017 Susumu Nishimura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1711.07135 (`arXiv:1711.07135`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on Mathlib, Cslib, and `CslibFrontier`:

- `Cslib.Distributed.SetAgreement.PreAbstractSimplicialComplex`, `IsPure`, `simplex`, `skeleton`,
  `StepView`, `IISView`, `InitView`
- `CslibFrontier.Distributed.SetAgreement.IsImmediateSnapshot`, `IsSchedule`, `simplexSnapshot`,
  `isImmediateSnapshot_of_isSchedule`
- Mathlib `Finset`, `Fintype`, `List`, and order/combinatorics API

In `Simplicial.lean`, we prove bidirectional bridges (`isImmediateSnapshotOn_of_mem_chromaticSubdiv`,
`simplex_of_isSchedule_mem_chromaticSubdiv`, and `iterChVertexInitEquiv`) connecting Nishimura's
standard and iterated chromatic subdivisions directly to `CslibFrontier`'s immediate-snapshot model.

## Module Structure & Source Mapping

All declarations live in `namespace Papers.arxiv_1711_07135` and are exported via
`Papers/arxiv_1711_07135.lean`:

| Module | Contents & Source Mapping (`main.tex`) |
| :--- | :--- |
| `Simplicial.lean` | §2.2–§2.3 (`main.tex:777-995`): chromatic simplices/complexes, standard chromatic subdivision `Ch C` (`chromaticSubdiv`), iterated chromatic subdivision `Ch^k C` (`iterChromaticSubdiv`), parent maps (`chromaticParent`, `iterChromaticParent`), colored tasks (`ColoredTask`), decision maps (`IsDecisionMap`), and equivalence with `CslibFrontier`'s immediate-snapshot schedules. |
| `Schlegel.lean` | §3.1 (`main.tex:996-1115`): Schlegel diagram `Sch_d σ` (`schlegelSimplex`), one-step and iterated Schlegel subdivisions `Sch^C_k D` / `Sch^C_{h,j} D` (`schlegelStep`, `schlegelIter`), **Theorem 3.1** (`\label{th:ChByIteratedSchlegel}`, `chromaticSubdiv_eq_schlegelIter`), 2-simplex step example (`example_twoSimplex_schlegel_steps`), and formalization-note counterexamples (`linearOrder_without_immediacy_notMem_schlegel`, `schlegelStep_unconstrained_leaves_simplex`). |
| `ReadWrite.lean` | §2.1 & §3.2 (`main.tex:731-776, 812-835, 1116-1176`): atomic SWMR register trace semantics (`RWEvent`, `RWState`, `rwRun`), Algorithm 1 (`wscanResult`), Algorithm 2 oblivious scan (`woscanResult`, `woscanOutputs`), behavioral equivalence (`wscan_equiv_woscan`), and **Lemma 3.2** (`\label{lem:WOScanSchlegel}`, `lem_WOScanSchlegel`, `woscan_mem_schlegelSimplex_le`). |
| `ISPrime.lean` | §3.2 (`main.tex:1119-1286`): multi-round oblivious-scan immediate snapshot protocol `IS'` (`ISPrimeExec`, `is_equiv_isPrime`), **Lemma 3.3** (`\label{lem:roundSchlegel}`, `roundSchlegel_dim`, `roundSchlegel_decids`, `roundSchlegel_simplex`), wait-free termination (`isPrime_waitFree_roundZero`), **Theorem 3.4** (`\label{th:ISprotocol}`, `th_ISprotocol`, `isPrimeOutputs_isImmediateSnapshot`), and constructive trace extensions (`ISPrimeExec.exists_soloStep`, `ISPrimeExec.exists_finishFrom`). |
| `Descendants.lean` | §4.1 (`main.tex:1492-1575, 1646-1711`): iterated parent maps `π_{K,k}` (`iterChromaticParentTo`), simplicial Schlegel parent maps (`schlegelParent`, `image_schlegelParent_mem`), descendant sets `π⁻¹(v)` (`descendants`), monotonicity (`descendants_mono_round`, `descendants_step_subset`, `descendants_last_round_zero`), and extreme optimization cases (`parentMap_earlyDecision_zero_ops`, `id_no_earlyDecision_pos`, `id_earlyDecision_round_zero`). |
| `IteratedProtocol.lean` | §4.1 (`main.tex:1297-1374, 1576-1683`): generic iterated immediate snapshot protocol `IIS` (Algorithm 3, `IISExec`), **Theorem 4.1** (`\label{th:IIS}`, `th_IIS`), ACT sufficiency (`iis_solves_coloredTask`), and the optimized generic protocol with descendant early-decision guards (Algorithm 4, `OptIISExec`, `optIIS_sound`, `optIIS_solves_coloredTask`). |
| `Renaming.lean` | §4.1 (`main.tex:1375-1677`): 3-process 5-name renaming task (`renamingTask`), decision map `δ` (`renamingDecision`, `renamingDecision_isDecisionMap`), process-2 descendant trace examples (`renaming_proc2_desc_0_2`, `renaming_proc2_desc_0_1`, `renaming_proc2_desc_1_2`, `renaming_proc2_trace_value`), and exact specialized guards (`specializedRenamingGuard`, `specializedRenamingGuard_iff_descendants`, `specializedRenaming_solves_task`). |
| `RenamingWitnesses.lean` | Formalization-note counterexamples to the literal off-by-one guards in Algorithm 5 (`literalAlgo5_collision_round1`, `literalAlgo5_collision_iter2`, `literalAlgo5_post_increment_k_mismatch`) and concrete 3-process joint non-vacuity witnesses (`witness_ISPrime_3proc`, `witness_IIS_renaming_3proc`, `witness_OptIIS_renaming_3proc`). |

## Formalization Notes

All references below are to the staged source file `main.tex` of
`arXiv:1711.07135`.

1. **Immediacy condition in the standard chromatic subdivision (`main.tex:964-968`)**:
   In Section 2.3, the prose definition of `Ch σ` lists the linear-order condition on process
   views (`τ_i ⊆ τ_j` or `τ_j ⊆ τ_i`) and self-inclusion (`i ∈ τ_i`), while leaving the
   standard immediacy condition (`i ∈ τ_j ⇒ τ_i ⊆ τ_j`, Herlihy–Shavit 1999; Kozlov 2012)
   implicit. Without immediacy, a linearly ordered chromatic set such as
   `{(0, {0, 1}), (1, {0, 1, 2})}` satisfies the prose conditions yet does not belong to the
   iterated Schlegel subdivision `Sch^{cl Δ²}_{2, 2}(cl Δ²)`, which would falsify Theorem 3.1
   (`Schlegel.lean`: `linearOrder_without_immediacy_notMem_schlegel`). Including the standard
   immediacy condition in `chromaticSubdiv` restores Theorem 3.1 (`chromaticSubdiv_eq_schlegelIter`)
   unconditionally.

2. **Vertex-disjointness side condition in the Schlegel subdivision step (`main.tex:1089-1094`)**:
   In Section 3.1, the definition of `Sch^C_k D` replaces each `k`-face `σ ∈ C ∩ D` by `Sch_k σ`
   joined with every `τ ∈ D` satisfying `σ ∪ τ ∈ D` and `σ ∩ τ = ∅`. The text leaves implicit
   that `τ` must contain no vertices of the base complex `C` (i.e., `τ ∩ V(C) = ∅`, matching
   how Nishimura applies the definition in the proof of Lemma 3.3 at `main.tex:1250-1255`, where
   `τ` consists solely of already-decided subdivided vertices). Without `τ ∩ V(C) = ∅`,
   taking `σ = {0, 1}` and `τ = {2}` leaves the top simplex `{0, 1, 2}` intact inside
   `Sch^{cl Δ²}_2 (cl Δ²)` (`Schlegel.lean`: `schlegelStep_unconstrained_leaves_simplex`),
   breaking both `C ∩ Sch^C_{k+1, d} C = skel^k C` and Theorem 3.1. Enforcing
   `∀ x ∈ τ, Sum.inl x ∉ C` in `schlegelStep` yields `inf_schlegelIter_eq_skeleton` and
   Theorem 3.1 unconditionally.

3. **Index range in Lemma 3.3 (`main.tex:1203-1228`)**:
   Lemma 3.3 states the round parameter range as `n + 1 ≥ d ≥ 0`, while parts (ii) and (iii)
   refer to `τ_{d+1}` (which is indexed over rounds `0 ≤ d ≤ n`, and Nishimura's inductive proof
   begins at `d = n`). Accordingly, part (i) (`roundSchlegel_dim`) is proved for the full range
   `0 ≤ d ≤ n + 1`, while parts (ii) and (iii) (`roundSchlegel_decids`, `roundSchlegel_simplex`)
   are proved for `0 ≤ d ≤ n`.

4. **Off-by-one guard indices in Algorithm 5 (`algo:IISrenam`, `main.tex:1592-1643`)**:
   The specialized 3-process 5-name renaming code in Algorithm 5 contains two index offsets relative
   to the exact specialization of Algorithm 4 (`algo:IISgenopt`):
   - Several early-decision branches test `d = 1` instead of `d = 0` (`main.tex:1599, 1600, 1612,
     1618, 1630, 1635`). At `d = 1`, two processes can still reach `IIS(k, 1)` concurrently after
     failing `WOScan(k, 2)`. Under the literal `d = 1` guards, processes `0` and `1` both return
     name `0` in iteration 1 (`RenamingWitnesses.lean`: `literalAlgo5_collision_round1`), and
     processes `1` and `2` both return name `3` in iteration 2 (`RenamingWitnesses.lean`:
     `literalAlgo5_collision_iter2`).
   - After `v_i ← u; IIS(k + 1, n)` increments `k`, level-1 vertices arrive at `k_paper = 2`
     (0-based `k = 1`) and level-2 vertices arrive at `k_paper = 3` (0-based `k = 2`), whereas
     lines `1613, 1614, 1616, 1631, 1633` test pre-increment values `k = 1` and `k = 2`
     (`RenamingWitnesses.lean`: `literalAlgo5_post_increment_k_mismatch`).
   In `Renaming.lean`, `specializedRenamingGuard` gives the exact corrected guards, proved
   iff-equivalent to Algorithm 4's descendant guard (`specializedRenamingGuard_iff_descendants`)
   and sound for `renamingTask` (`specializedRenaming_solves_task`).

5. **Background citation of the Asynchronous Computability Theorem (`main.tex:978-989`)**:
   Section 2.3 quotes the Herlihy–Shavit Asynchronous Computability Theorem (`Theorem 5.29` and
   `Corollary 5.31` of Herlihy–Shavit 1999) as background motivation. Its sufficiency direction
   (existence of a decision map on `Ch^K I` implies solvability by `IIS`) is proved unconditionally
   in `IteratedProtocol.lean` (`iis_solves_coloredTask`). The necessity direction is not used in
   any proof in Sections 3–4 and is not axiomatized.
