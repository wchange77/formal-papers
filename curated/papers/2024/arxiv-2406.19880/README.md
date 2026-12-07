# Parameterized Verification of Round-based Distributed Algorithms via Extended Threshold Automata

Lean 4 (`v4.36.0`, `module` system) formalization of Tom Baumeister, Paul Eichler, Swen Jacobs, Mouhammad Sakr, and Marcus Völp, *"Parameterized Verification of Round-based Distributed Algorithms via Extended Threshold Automata"* (`arXiv:2406.19880`).

## Source & Attribution

- **Title**: *Parameterized Verification of Round-based Distributed Algorithms via Extended Threshold Automata*
- **Author(s)**: Tom Baumeister, Paul Eichler, Swen Jacobs, Mouhammad Sakr, Marcus Völp
- **Copyright**: Copyright © 2024 Tom Baumeister, Paul Eichler, Swen Jacobs, Mouhammad Sakr, Marcus Völp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.19880 (`arXiv:2406.19880`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the extended threshold automaton framework (threshold automata with shared-variable decrements and resets), its concrete counter-system semantics `CS(A)` (modeled as a `Cslib.LTS`), parametric interval abstraction `ACS(Ā)`, the `(0, 1)`-counter abstraction `ZCS(Ā)`, concretization and spuriousness checking (`Concretize`, `Cover`, `Reach`), well-structured transition system (WSTS) theory built on `Mathlib.Order.WellQuasiOrder`, Algorithm 1 (`CheckCoverability` / `ComputePredBasis`), Algorithm 2 (`CheckReachability` / `ComputePred` / PRA), Appendix C coverability checking in `ZCS(Ā)`, and the Simple Voting worked examples (Figure 1, Examples 1–4).

All definitions and theorems live inside `namespace Papers.arxiv_2406_19880` and are exported via `Papers/arxiv_2406_19880.lean`.

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2406_19880.*`) | Notes |
|---|---|---|
| Def. 1 (`def:TA`, L449) & Def. 2 (`def:countersystem`, L519) | `ThresholdAutomaton`, `Config`, `counterSystem`, `CSPath` | Faithful on `Cslib.LTS` |
| Def. 3 (`def:abstractTA`, L570) & Def. 4 (`def:abstractCS`, L599) | `ThresholdDomain`, `AbsThresholdAutomaton`, `absCounterSystem`, `ACSPath` | Faithful |
| Defs. 5–7 (`def:gen-coverability`, `def:coverability`, `def:reachability`, L660–674) | `GenCoverSpec`, `CoverSpec`, `ReachSpec`, `CSCoversSpec`, `CSSatisfiesCover`, `CSSatisfiesReach` | Faithful |
| Concretization soundness (Sec. 4, L680–706) | `ConcretizeWitness`, `concretize_sound`, `counterSystem_mtr_replicate` | Repaired `preLastShared` (Note 2) |
| Lemma 1 (`lem:gen-cov-pathequiv`, L707) | `lem_gen_cov_pathequiv`, `lem_cov_pathequiv` | Sharp `UnitSeparated` + `UnitUpdates` (Note 1) |
| Lemma 2 (`lem:reach-cov-pathequiv`, L716) | `lem_reach_cov_pathequiv` | Sharp `UnitSeparated` + `UnitUpdates` (Note 1) |
| WSTS theory (Sec. 5.1, L731–764) | `IsBasis`, `minBasis`, `Compatible`, `StronglyCompatible`, `IsWSTS`, `HasEffectivePredBasis`, `wqo_ascending_upperSet_stabilizes`, `wqo_minBasis_finite`, `wqo_minBasis_isBasis` | Faithful on `Mathlib.Order.WellQuasiOrder` |
| Lemma 3 (`lem:abcsWSTS`, L771) | `lem_abcs_wsts`, `absCounterSystem_stronglyCompatible` | Faithful (Dickson's lemma) |
| Lemma 4 (`lem:predbasis`, L782) & `BasisTrans` (L786) | `basisTrans`, `cPredBasis`, `cPredBasis_isBasis`, `minBasis_subset_cPredBasis`, `lem_predbasis` | Repaired `BasisTrans` domain (Note 3) |
| Corollary 1 (`cor:compStatesPred`, L799) | `cor_compStatesPred` | Faithful under repaired `basisTrans` (Note 3) |
| Algorithm 1 (`alg:ParamCC`, L814) & fixed-point termination | `computePredBasisStep`, `paramCCIter`, `paramCC_backward_terminates`, `paramCCErrGraph`, `ErrGraphPath` | Order-independent redirection (Note 4) |
| Corollary 2 (Soundness, L896) | `cor_paramCC_sound` | Faithful |
| Lemma 5 (`lem:ConstructCE`, Completeness, L902) | `lem_constructCE`, `paramCC_sound_and_complete` | Faithful |
| Theorem 1 (`th:ParamCC-Term`, L912) & remarks (L917–920) | `paramCC_monotone_cycle_const_g`, `paramCC_acyclic_errGraph_path_length_le`, `th_paramCC_term_repaired` | Sharp bounded-depth termination under `IsMonotone` + `ControlFlowAcyclic` (Notes 5–6) |
| Def. 8 (`ZCS`, L936) & `ZCS ↔ CS` precision (L967) | `ZConfig`, `zCounterSystem`, `ZCSPath`, `zcs_nonspurious_reach_iff_cs`, `zcs_nonspurious_cover_iff_cs` | Unconditional precision |
| Lemma 6 (`lem:zcsacs`, L969) | `acs_path_to_zcs`, `NonSelfDisabling`, `lem_zcsacs_reach`, `lem_zcsacs_cover` | Sharp `NonSelfDisabling` repair for `⇒` (Note 4) |
| Algorithm 2 (`alg:ParamMC` / PRA, App. B, L1265) | `trPred`, `computePredStep`, `paramMCIter`, `paramMC_backward_terminates`, `praErrGraph`, `PRAErrGraphPath`, `praErrGraph_path_iff_zcsPath` | Faithful |
| Corollary 3 (PRA Soundness & Completeness, L1300) | `cor_paramMC_sound_complete` | Faithful |
| Theorem 2 (`th:ParamMC-Term`, L1306) & remarks (L1310) | `paramMC_monotone_cycle_const_g`, `paramMC_acyclic_errGraph_path_length_le`, `th_paramMC_term_repaired` | Sharp bounded-depth termination under `IsMonotone` + `ControlFlowAcyclic` (Notes 5–6) |
| Appendix C (`apx:zcscover`, L1312) | `zcs_wsts`, `isUpperSet_coverSpecZ`, `cor_paramMC_cover_sound_complete`, `th_paramMC_cover_term_repaired` | Faithful |
| Figure 1 & Examples 1–4 (`ex:TA`, `ex:path`, L478–644) | `simpleVotingTA`, `simpleVotingDomain`, `simpleVoting_example2_path`, `simpleVoting_example4_path`, `simpleVoting_joint_witness` | Worked examples & joint non-vacuity witness |

## Formalization Notes

During formalization of `arXiv:2406.19880`, six subtle discrepancies between the literal preprint statements and exact soundness/completeness were identified, witnessed by compiling counterexample theorems in `ExamplesAndNotes.lean` under standard Lean axioms, and sharply repaired:

1. **Consecutive-threshold separation and unit updates in Lemmas 1–2 (`main.tex:467,565,616-623`)**:
   Definition 4 (`def:abstractCS`) defines interval updates `∔` for unit increments/decrements `uv ∈ {-1, 0, 1}`, and Section 3.1 assumes only strict ordering `d₀ < d₁ < ... < d_k` for rational-coefficient thresholds. With rational thresholds that are not unit-separated—for example `0 < 1 < n/3 < n/2` at `n = 4`, where `I₂ = [4/3, 2)` contains no natural number—a concrete increment `g = 1 ↦ 2` jumps directly from `I₁` to `I₃`, whereas every `ACS(Ā)` path reaching `I₃` must pass through `I₂` and is therefore spurious (witnessed by `Papers.arxiv_2406_19880.counterexample_unseparated_rational_thresholds`). Adding `ThresholdDomain.UnitSeparated` (`dᵢ(p) + 1 ≤ d_{i+1}(p)`, automatic for integer-valued thresholds) together with `ThresholdAutomaton.UnitUpdates` makes `lem_gen_cov_pathequiv`, `lem_cov_pathequiv`, `lem_reach_cov_pathequiv`, `zcs_nonspurious_reach_iff_cs`, and `zcs_nonspurious_cover_iff_cs` exact.

2. **Pre-final-step guard with resets in `Concretize` (`main.tex:694`)**:
   Evaluating the pre-final-firing guard of a multi-step block `rᵢ^{cᵢ}` (`cᵢ > 1`) via the literal difference `σ_{i+1}.g - rᵢ.uv` is unsound when a variable `x ∈ rᵢ.resets` also has `rᵢ.uv[x] = -1`: after resetting `x` to `0`, `0 - (-1) = 1` satisfies `x ≥ 1` even though `rᵢ` cannot fire a second time from `x = 0` (witnessed by `Papers.arxiv_2406_19880.counterexample_literal_concretize_reset_sub`). The repaired `preLastShared` evaluates to `0` on `x ∈ r.resets` and `gNext x - r.update x` otherwise, matching the literal formula whenever reset variables have `r.update x = 0` and making `concretize_sound` unconditional.

3. **`BasisTrans` domain specification (`main.tex:790`)**:
   Line 790 restricts elements `((k, ḡ), r̄, (k', ḡ'))` of `BasisTrans(E')` to `∈ T̄`, which conflicts with the second disjunct `((k, ḡ) →_{r̄} (k' + u_j, ḡ')) ∧ k'[j] = 0` (since a real `ACS` transition always satisfies `k'[j] ≥ 1`) and breaks Corollary 1 (`cor:compStatesPred`) whenever `k'₁[j] = 0 < k'₂[j]` (witnessed by `Papers.arxiv_2406_19880.counterexample_literal_basisTrans_mem_absTrans`). Defining `basisTrans` as a subset of `AbsConfig × AbsRule × AbsConfig` (matching the proof of Lemma 4 in Appendix A) makes both `lem_predbasis` and `cor_compStatesPred` hold exactly.

4. **Order-independent transition redirection in Algorithm 1 (`main.tex:842-849`) and self-disabling rules in Lemma 6 (`main.tex:969-973`)**:
   - In `ComputePredBasis` (`alg:ParamCC`), line 842 checks `∃ j ≤ i, σ̄_s ∈ E_j` (meaning previously accepted sets `(⋃_{j < i} E_j) ∪ finalE_i`), line 846 requires `σ̄_b ≠ σ̄`, and line 847 only redirects original `BasisTrans(E_{i-1})` transitions of a removed `σ̄_b`. Our order-independent `computePredBasisStep` selects the minimal uncovered predecessors `finalE_i` first and redirects every `(σ̄, r̄, σ̄') ∈ basisTrans(E_{i-1})` to every `σ̄_s ∈ visited ∪ finalE_i` with `σ̄_s ≲ σ̄`, establishing `cor_paramCC_sound` and `lem_constructCE` cleanly.
   - The literal `⇒` direction of Lemma 6 (`lem:zcsacs`) fails for self-disabling rules: a 3-location, 1-variable, monotone, control-flow acyclic abstract TA whose rule `r₀ : l₀ → l₁` is guarded by `x̄ = I₀` (`x < 1`) with `x++` can reach `{l₁, l₂}` in `ZCS(Ā)` while `k(l₁) + k(l₂) ≤ 1` is invariant in `ACS(Ā)`, refuting literal Lemma 6 for both reachability and coverability (witnessed by `Papers.arxiv_2406_19880.counterexample_lem_zcsacs_i0_guard`). Adding the sharp predicate `NonSelfDisabling` yields `lem_zcsacs_reach` and `lem_zcsacs_cover` (generalizing the paper's proof to arbitrary initial location sets `ℐ`). Importantly, the non-spurious equivalence `ZCS(Ā) ↔ CS(A)` (`zcs_nonspurious_reach_iff_cs`, `zcs_nonspurious_cover_iff_cs`, and Corollary 3 `cor_paramMC_sound_complete`) holds unconditionally without `NonSelfDisabling`.

5. **Unbounded BFS non-termination on safe monotone TAs in Theorems 1 & 2 (`main.tex:912-914,1306-1308`)**:
   Monotonicity (`∀ r̄, r̄.uv ≥ 0 ∧ r̄.τ = ∅`) alone does not prevent cycles in `errGraph` or `praErrGraph`, so unbounded BFS unfolding does not terminate on safe monotone systems:
   - For Algorithm 1, even a 2-location, 1-rule, monotone, control-flow acyclic safe TA (`N = 1`, `ERR = {(0, 2)}`) produces a self-loop in `paramCCErrGraph`, yielding infinitely many spurious error paths (witnessed by `Papers.arxiv_2406_19880.counterexample_paramCC_monotone_cycle`).
   - For Algorithm 2 (PRA), a 4-location monotone safe TA with a 2-cycle `l₁ ↔ l₂` yields infinitely many spurious `PRAErrGraphPath`s (witnessed by `Papers.arxiv_2406_19880.counterexample_paramMC_monotone_cycle`).

6. **Multi-traversal cycle unfolding on cyclic monotone TAs without upper guards (`main.tex:1198`)**:
   The proof sketch of Theorem 1 states that in the absence of decrements, resets, and upper guards it suffices to check a cycle-free/single-traversal path `π̄^e` without unfolding cycles. However, a 5-location monotone cyclic TA with zero upper guards (`RC = (n ≥ 1)`, `N(n) = n`, threshold `10n`, and increment cycle `l₁ ↔ l₂`) is unsafe for every `n ≥ 1`, yet every abstract path traversing the cycle at most 3 times forces `x ≤ 8n < 10n` and is therefore spurious (witnessed by `Papers.arxiv_2406_19880.counterexample_monotone_cycle_unfolding_needed`).
   - **Sharp repair**: Under `A.IsMonotone` and `A.ControlFlowAcyclic` (matching the acyclic benchmark fragment noted in the paper at line 1206 and Table 1), `monotone_acyclic_compress` proves that every concrete run compresses into at most `monotoneAcyclicBound A d = (|Γ| (d + 1) + 1) |ℛ| + |Γ| (d + 1)` blocks. Consequently, bounded-depth exploration of `praErrGraph` up to `monotoneAcyclicBound A d` (`th_paramMC_term_repaired`, `th_paramMC_cover_term_repaired`) and of `paramCCErrGraph` up to `monotoneAcyclicBound A d * |V(paramCCErrGraph)|` (`th_paramCC_term_repaired`) is a terminating, sound, and complete decision procedure. We also prove the paper's constant-`ḡ` cycle property (`paramCC_monotone_cycle_const_g`, `paramMC_monotone_cycle_const_g`) and acyclic-graph termination bounds (`paramCC_acyclic_errGraph_path_length_le`, `paramMC_acyclic_errGraph_path_length_le`).

## Module Structure

- [Papers/arxiv_2406_19880.lean](Papers/arxiv_2406_19880/): Package umbrella exporting all modules.
- [Defs.lean](Papers/arxiv_2406_19880/Defs.lean): Extended threshold automata, `CS(A)` (`Cslib.LTS`), `ThresholdDomain`, `ACS(Ā)`, `ZCS(Ā)`, and specifications.
- [Concretization.lean](Papers/arxiv_2406_19880/Concretization.lean): `Concretize`, `Cover`, `Reach`, `concretize_sound`, Lemmas 1–2, unconditional `ZCS ↔ CS`, and repaired Lemma 6.
- [WSTS.lean](Papers/arxiv_2406_19880/WSTS.lean): General WSTS theory on `Mathlib.Order.WellQuasiOrder`, Dickson's lemma (`lem:abcsWSTS`), effective `pred`-basis (`lem:predbasis`), Corollary 1 (`cor:compStatesPred`), and Appendix C `(ZCS, ≲^z)` WSTS.
- [MonotoneAcyclic.lean](Papers/arxiv_2406_19880/MonotoneAcyclic.lean): Monotonicity of interval updates and bounded topological compression (`monotone_acyclic_compress`).
- [CoverabilityAlgorithm.lean](Papers/arxiv_2406_19880/CoverabilityAlgorithm.lean): Algorithm 1 (`alg:ParamCC`), backward termination, Corollary 2, Lemma 5 (`lem:ConstructCE`), and repaired Theorem 1 (`th:ParamCC-Term`).
- [ReachabilityAlgorithm.lean](Papers/arxiv_2406_19880/ReachabilityAlgorithm.lean): Algorithm 2 (`alg:ParamMC` / PRA), Corollary 3, Appendix C coverability reduction, and repaired Theorem 2 (`th:ParamMC-Term`).
- [ExamplesAndNotes.lean](Papers/arxiv_2406_19880/ExamplesAndNotes.lean): Simple Voting worked examples (Figure 1, Examples 1–4), joint non-vacuity witness, and compiling counterexamples for all six Formalization Notes.
