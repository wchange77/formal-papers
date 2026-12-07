# On Strong Observational Refinement and Forward Simulation (`arXiv:2107.14509v1`)

## Source & Attribution

- **Title**: *On Strong Observational Refinement and Forward Simulation*
- **Author(s)**: John Derrick, Simon Doherty, Brijesh Dongol, Gerhard Schellhorn, Heike Wehrheim
- **Copyright**: © 2021 John Derrick, Simon Doherty, Brijesh Dongol, Gerhard Schellhorn, and Heike Wehrheim
- **Source**: https://arxiv.org/abs/2107.14509v1 (`arXiv:2107.14509v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, theorems, and the motivating counterexample from
*On Strong Observational Refinement and Forward Simulation* (`arXiv:2107.14509v1`, full version of
DISC 2021) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization builds directly on `Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.Deterministic`,
`Cslib.LTS.OmegaExecution`, and `Cslib.ωSequence`. Every declaration lives in
`namespace Papers.arxiv_2107_14509`.

## Module Structure

- `Papers/arxiv_2107_14509.lean`: Root export module.
- `Papers/arxiv_2107_14509/Trace.lean`: Finite and infinite traces (`Trace`), prefix order
  (`Trace.IsPrefix`), proper prefixes (`Trace.ProperPrefix`), and projection (`Trace.filterMap`).
- `Papers/arxiv_2107_14509/Defs.lean`: Pointed LTSs (`PointedLTS` extending `Cslib.LTS`),
  determinism, synchronized product `P × O` (`syncProd`), schedulers (`Scheduler`, `IsConsistent`,
  `schedTraces`, `IsAdmitted`, `IsDeterministicScheduler`), strong observational refinement
  (`StrongObsRefines`), `Γ`-forward simulation (`IsForwardSimulation`), and progressive
  `Γ`-forward simulation (`IsProgressiveForwardSimulation`).
- `Papers/arxiv_2107_14509/TraceMap.lean`: Appendix A trace mapping construction (`stepMap`,
  `runFin`, `mapFin`, `mapFinStage`, `mapInf`, `mapTrace`), unboundedness under progressiveness,
  and Lemmas 1–4.
- `Papers/arxiv_2107_14509/ProgressiveSimulation.lean`: Appendix A scheduler construction
  (`schedAtWitness`, `constructedScheduler`), Theorem 2 (well-definedness of `S₂`), Lemma 5,
  Theorem 3 (characterization of `T(P × O₂, S₂)`), determinism and admissibility of `S₂`,
  Theorem 4 (projected trace-set equalities), and Theorem 1 (progressive forward simulation
  implies strong observational refinement).
- `Papers/arxiv_2107_14509/FetchAndAddExample.lean`: Section 2–3 two-thread LL/SC fetch-and-add
  counterexample proving that `(C ∪ R)`-forward simulation does not imply strong observational
  refinement, plus a non-degenerate progressive forward simulation witness with genuine stuttering.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2107_14509.*`) |
| :--- | :--- |
| Definition (Strong observational refinement, Section 3) | `StrongObsRefines` |
| Definition (`Γ`-forward simulation, Section 3) | `IsForwardSimulation` |
| Sections 2–3 motivating counterexample | `faa_isForwardSimulation`, `faa_not_strongObsRefines`, `exists_forwardSimulation_not_strongObsRefines` |
| Definition (Progressive forward simulation, Section 4) | `IsProgressiveForwardSimulation` |
| Section 4 remark on fetch-and-add progressiveness | `faa_not_exists_progressiveForwardSimulation` |
| Theorem 1 (Progressive `(C ∪ R)`-forward simulation implies `O₁ ≤_S O₂`) | `strongObsRefines_of_progressiveForwardSimulation` |
| Appendix A trace mapping `m`, `f_n`, `f` | `stepMap`, `mapFin`, `mapFinStage`, `mapInf`, `mapTrace` |
| Lemma 1 (`f(σ₁) \| Γ_P = σ₁ \| Γ_P`) | `lemma1_fin`, `lemma1_inf`, `lemma1` |
| Lemma 2 (Prefix comparability on common `Γ_P`-projection) | `lemma2` |
| Lemma 3 (Unique commuting-diagram index for prefixes of `f(τ₁)`) | `lemma3` |
| Lemma 4 (Common prefix of `f(τ₁)` and `f(τ₁')` lifts to common domain prefix) | `lemma4` |
| Appendix A definition of `S₂` | `schedAtWitness`, `constructedScheduler` |
| Theorem 2 (`S₂` is well-defined) | `constructedScheduler_wellDefined` |
| Lemma 5 (Inductive step characterizing `σ₂ · a₂ ∈ T(P × O₂, S₂)`) | `lemma5` |
| Theorem 3 (`T(P × O₂, S₂) = { σ₂ : σ₂ ⊑ f(τ₁), τ₁ ∈ T(P × O₁, S₁) }`) | `theorem1_fin`, `theorem1_inf`, `theorem1` |
| Theorem 4 (`T(P × O₁, S₁) \| Γ_P = T(P × O₂, S₂) \| Γ_P` and `\| Σ_P`) | `projExt_schedTraces_eq`, `projProg_schedTraces_eq`, `constructedScheduler_isDeterministic`, `constructedScheduler_isAdmitted` |
| Non-degenerate joint non-vacuity witness | `faaBounded_isProgressiveForwardSimulation`, `faaBounded_strongObsRefines`, `faaBounded_joint_nonvacuity` |

## Modeling Choices

- **Alphabets and product `P × O`**: Program actions `Γ_P = Σ_P ∪ C ∪ R` are represented as
  `ProgAct ActP C R := ActP ⊕ (C ⊕ R)`, object actions `Σ_O ∪ C ∪ R` as
  `ObjAct ActO C R := ActO ⊕ (C ⊕ R)`, and product actions as `ProdAct ActP ActO C R` with
  disjoint constructors `.prog`, `.obj`, and `.cr`. This enforces alphabet disjointness
  structurally and allows `StrongObsRefines` to quantify over arbitrary client program state and
  alphabet types across universe levels.
- **Progressiveness order**: `IsProgressiveForwardSimulation` requires `WellFounded lt` on `Q₁`,
  which is strictly weaker as a hypothesis (hence stronger in Theorem 1 and stronger in
  impossibility results) than requiring a well-founded strict partial order, since transitivity is
  not needed and the transitive closure of any well-founded relation is a well-founded strict
  partial order.
- **Idle actions**: As in Appendix A (Figure 2), `syncProd` is the standard synchronized LTS
  product over `C ∪ R`, and termination `idle` is modeled as an explicit program action in `Σ_P`
  when modeling terminating client programs (as in `faaClientProg`).

## Formalization Notes

- **Theorem numbering alignment**: The Lean declarations `theorem1`, `theorem1_fin`, and
  `theorem1_inf` retain the source LaTeX identifier `theorem1`, which compiles as **Theorem 3**
  in the published preprint (Theorem 1 is `strongObsRefines_of_progressiveForwardSimulation`,
  Theorem 2 is `constructedScheduler_wellDefined`, and Theorem 4 is `projExt_schedTraces_eq` /
  `projProg_schedTraces_eq`).
- **Minor notation clarification in Lemma 5**: In the statement of Lemma 5 in `main.tex`, the
  symbol `⊆` appears where the trace prefix relation `⊑` is intended; `lemma5` uses
  `Trace.IsPrefix` (`⊑`) throughout, matching the proof in the paper.
