# Formalization of *A remark on diagnosability verification* (`arXiv:2606.07701v1`)

Lean 4 formalization of Kuize Zhang's note *A remark on diagnosability verification* (`arXiv:2606.07701v1`), proving all mathematical claims, counterexamples, multi-agent state-space lower bounds, and $\mathrm{PSPACE}$-hardness results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A remark on diagnosability verification*
- **Author(s)**: Kuize Zhang
- **Copyright**: Copyright © 2026 Kuize Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.07701 (`arXiv:2606.07701v1`); arXiv cs.FL (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved placeholders:

1. **Failure of Verifier-Based Diagnosability Without Deadlock- and Divergence-Freeness** (`Papers/arxiv_2606_07701/VerifierCounterexamples.lean`, `Papers/arxiv_2606_07701/MainResults.lean`):
   - Formalizes the Moreira–Jesus–Basilio verifier parallel composition `G_N || G_F` (`verifierParallelComp`), Condition `(C)` (`satisfiesConditionC`), and the soundness theorem showing that Condition `(C)` rules out diagnosability only when divergence-freeness holds (`not_isDiagnosable_of_satisfiesConditionC_of_isDivergenceFree`).
   - Constructs the three-state labeled finite-state automaton `fig1LFSA` (Figure 1), proves that it is `{f}`-diagnosable (`fig1LFSA_isDiagnosable`) and single-agent co-diagnosable (`fig1LFSA_isCoDiagnosable_one`) while failing deadlock-freeness and divergence-freeness, computes the exact reachable state sets and transitions of `G_N`, `G_F`, and `G_N || G_F` (Figures 2-1, 2-2, and 3), and proves that `G_N || G_F` satisfies Condition `(C)` (`fig1_refutes_quoteA`, `remark1_verifier_fails_without_deadlock_and_divergence_freeness`).
2. **Failure of Dead-State Self-Loop Completions and Qiu–Kumar Co-Diagnosability** (`Papers/arxiv_2606_07701/VerifierCounterexamples.lean`, `Papers/arxiv_2606_07701/MainResults.lean`):
   - Proves that adding an unobservable event self-loop `u` at the dead state `x₁` produces a deadlock-free automaton `fig1WithUnobsLoop` that is no longer `{f}`-diagnosable (`fig1_refutes_quoteB`, `remark2_unobservable_event_self_loop_alters_diagnosability`).
   - Proves that adding a silent `ε`-self-loop at `x₁` (`fig1WithEpsLoop`, Figures 4 and 5) preserves `{f}`-diagnosability while `G_N || G_F'` still satisfies Condition `(C)` (`fig1WithEpsLoop_satisfiesConditionC`, `remark2_silent_eps_self_loop_preserves_diagnosability_but_verifier_still_fails`).
   - Proves that Qiu–Kumar co-diagnosability (`IsQiuKumarCoDiagnosable`) is strictly stronger than Moreira–Jesus–Basilio co-diagnosability (`exists_isCoDiagnosable_not_isQiuKumarCoDiagnosable`) and is invariant under adding unobservable non-fault self-loops at dead states (`isQiuKumarCoDiagnosable_addDeadStateLoops_iff`, `remark2_qiu_kumar_comparison`).
3. **Multi-Agent Verifier Exponential State-Space Blowup** (`Papers/arxiv_2606_07701/MultiAgentVerifier.lean`, `Papers/arxiv_2606_07701/MainResults.lean`):
   - Formalizes the `m`-agent verifier parallel composition `G_{N,1} || ... || G_{N,m} || G_F` (`multiAgentVerifier`), proves its equivalence to `verifierParallelComp` when `m = 1` (`verifierReachable_iff_multiAgentVerifierReachable_one`), and establishes an exponential `≥ 2 ^ m` reachable state lower bound on deterministic, deadlock-free, and divergence-free two-state automata (`expBlowupLFSA_reachable_verifier_card_ge`, `expBlowupDivFreeLFSA_reachable_verifier_card_ge`, `remark3_multiAgent_verifier_exponential_lower_bound`).
4. **$\mathrm{PSPACE}$-Hardness of Decentralized Co-Diagnosability** (`Papers/arxiv_2606_07701/MainResults.lean`):
   - Connects the paper's claims to the universal $\mathrm{PSPACE}$-hardness of co-diagnosability verification (`isUniversalPSPACEHard_deadlockDivergenceFreeCoDiagnosableLanguage`, `isUniversalPSPACEHard_coDiagnosableLanguage`, `remark3_coDiagnosability_isUniversalPSPACEHard`), showing that no polynomial-time verification algorithm exists for either general or deadlock- and divergence-free LFSAs unless `P = PSPACE` (`not_inP_deadlockDivergenceFreeCoDiagnosableLanguage_of_not_pEqPSPACE`, `not_inP_coDiagnosableLanguage_of_not_pEqPSPACE`, `remark3_no_polytime_coDiagnosability_unless_PEqPSPACE`).

## Module Map

- `Papers/arxiv_2606_07701.lean`: Top-level umbrella re-exporting all formalization modules.
- `Papers/arxiv_2606_07701/VerifierCounterexamples.lean`: Single-agent verifier construction, three-state counterexample LFSA (Figures 1–5), dead-state self-loop modifications, and comparison with Qiu–Kumar co-diagnosability.
- `Papers/arxiv_2606_07701/MultiAgentVerifier.lean`: Multi-agent parallel composition verifier `G_{N,1} || ... || G_{N,m} || G_F`, `m = 1` equivalence, and `≥ 2 ^ m` reachable state lower bounds.
- `Papers/arxiv_2606_07701/MainResults.lean`: Universal $\mathrm{PSPACE}$-hardness and conditional intractability (`P ≠ PSPACE`) of co-diagnosability verification together with unified theorem summaries for all three remarks in `arXiv:2606.07701v1`.
- Supporting `PaperLib` library modules:
  - `PaperLib.Computability.Automata.Diagnosability.Basic`: Labeled finite-state automata (`LFSA`, `EpsLFSA`), observation projections, centralized/decentralized/Qiu–Kumar co-diagnosability, dead-state self-loop completion, and finite `Fin`-indexed co-diagnosability decision problems.
  - `PaperLib.Computability.Automata.Diagnosability.Encoding`: Finite complete DFA families (`FinDFAFamily`), intersection emptiness, and canonical injective polynomial-time binary encodings.
  - `PaperLib.Computability.Automata.Diagnosability.Reduction`: Polynomial-time deterministic reduction from complete DFA intersection emptiness to deadlock-free and divergence-free co-diagnosability.
  - `PaperLib.Computability.Automata.Diagnosability.HistoryEncoding`: Space-bounded finite-stack Turing machine computation history tokens and DFA family construction.
  - `PaperLib.Computability.Automata.Diagnosability.HistoryCorrectness`: Equivalence between acceptance of an input by a space-bounded finite-stack Turing machine and non-emptiness of the intersection of its history DFA family.
  - `PaperLib.Computability.Automata.Diagnosability.HistoryPolyTime`: Polynomial-time computability of the computation-history DFA family encoding.
  - `PaperLib.Computability.Automata.Diagnosability.PSPACEHardness`: Universal $\mathrm{PSPACE}$-hardness of decentralized co-diagnosability via space-bounded Turing machine computation histories.
  - `PaperLib.Computability.Complexity.PSPACEHardness.Defs`, `Encoding`, `Universality`: Universal $\mathrm{P} = \mathrm{PSPACE}$ collapse, same-carrier and universal $\mathrm{PSPACE}$-hardness, configuration-counting step bounds, and universal binary hardness lifting.
  - `PaperLib.Computability.Complexity.CookLevin.SpaceSimulation`: Space-bounded micro-step simulation soundness for uniform finite-stack Turing machines.
