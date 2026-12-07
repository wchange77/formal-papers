# Formalization of `arXiv:2302.05245`

Lean 4 formalization of *Count-min sketch with variable number of hash functions: an experimental study* by Éric Fusy and Gregory Kucherov (`arXiv:2302.05245`).

## Source & Attribution

- **Title**: *Count-min sketch with variable number of hash functions: an experimental study*
- **Author(s)**: Éric Fusy, Gregory Kucherov
- **Copyright**: Copyright © 2023 Éric Fusy, Gregory Kucherov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.05245 (`arXiv:2302.05245`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, deterministic Count-Min identities, hypergraph peelability definitions and thresholds, and both formal probabilistic theorems of `arXiv:2302.05245` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem 1** (, `main.tex:190-192`): subcritical `o(1)` relative error w.h.p. for `k`-uniform conservative Count-Min (`k ≥ 2`) when `0 < λ < λ_k` as `n → ∞` and `N / n → ∞`.
- **Theorem 2** (, `main.tex:219-229`): subcritical `o(1)` relative error w.h.p. for mixed-cardinality conservative Count-Min `k = (k₁, k₂; α)` (`k₁, k₂ ≥ 2`, `α ∈ [0, 1]`) when `0 < λ < c_{(k₁, k₂; α)}` as `n → ∞` and `N / n → ∞`.

Rather than postulating external random-hypergraph peeling theorems as axioms, both theorems are proved end-to-end under standard Lean axioms via:
1. deterministic multi-round peeling overestimate bounds (Fusy–Kucherov CIAC 2023 Lemma 5) combined with a finite-space Kolmogorov maximal inequality (`PeelingError.lean`),
2. exact fixed-point convergence of the two-type Poisson peeling survival recursion below `peelabilityThreshold k₁ k₂ α` (`PeelabilityThreshold.lean`),
3. deterministic acyclic-peeling tree survival (`TreeSurvival.lean`), `O(1 / |V|)` local cycle/path collision bounds and Markov ball bounds (`LocalStructure.lean`), and
4. a multi-vertex finite inclusion–exclusion and multinomial-to-Poisson induction proving convergence of local tree-survival probabilities to `(q_r)^s` (`LocalPeelingStep.lean`, `LocalPeeling.lean`, `EdgePeelability.lean`).

**Empirical sections scope:** Sections 3.1.2–3.3 and Section 4 of `arXiv:2302.05245` present numerical simulation plots and qualitative observations (supercritical saturation curves, step-distribution plots, and Zipf waterfall plots) that have no formal theorems or proofs in the paper; those empirical plots are outside the scope of formal proof, while all mathematical definitions and identities stated in those sections (counter growth rate, `k = 1` basic/conservative coincidence, step-distribution probabilities `p_h, p_c`, and combined hot error `errhot_{H,I}`) are formalized.

## Upstream Declarations Reused

- `PaperLib.Combinatorics.Hypergraph.MultiHypergraph`: `MultiHypergraph`, `kCore`, `stripStep`, `IsStripSeq`, `IsCompleteStripSeq`, `HasMinDegree`, `IsUniform`, `IsSubhypergraph`, `induce`.
- `CslibFrontier.DataStructure.CountMin.Basic`: `Cslib.DataStructure.CountMin.frequency` (bridged via `count_eq_cslib_frequency`).
- `CslibFrontier.Foundations.Data.Finset.Expect`: `Fintype.expect_expect_update` (used in the finite-space Kolmogorov maximal inequality).
- `Mathlib`: finite sets, `Finset.dens`, real exponentials and logarithms, `Nat.floor`, `Tendsto`, and uniform expectation.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2302_05245.lean](Papers/arxiv_2302_05245/) | Root re-export of all package modules |
| [Defs.lean](Papers/arxiv_2302_05245/Defs.lean) | Basic & conservative Count-Min sketches, error metrics, step distribution, hash hypergraphs, `IsPeelable`, `peelIter`, `edgeBall` |
| [PeelingError.lean](Papers/arxiv_2302_05245/PeelingError.lean) | Degree-1 exactness, CIAC 2023 Lemma 5 overestimate bound, Kolmogorov maximal inequality, fixed-hypergraph tail bound |
| [PeelabilityThreshold.lean](Papers/arxiv_2302_05245/PeelabilityThreshold.lean) | `peelabilityThreshold`, `uniformPeelabilityThreshold`, `λ₂ = 1 / 2`, `peelingSeq → 0`, quantitative multinomial-to-Poisson limits |
| [TreeSurvival.lean](Papers/arxiv_2302_05245/TreeSurvival.lean) | `VertTreeSurv`, `HasVertexPath`, `HasWitnessCycle`, deterministic acyclic-peeling theorem |
| [LocalStructure.lean](Papers/arxiv_2302_05245/LocalStructure.lean) | Uniform probability `eventProb` API, Markov ball bound, `O(1 / |V|)` witness-cycle and vertex-path collision bounds |
| [LocalPeelingStep.lean](Papers/arxiv_2302_05245/LocalPeelingStep.lean) | Finite inclusion–exclusion, two-type CNF formula, clean-hit multinomial enumeration, fiber bijection `mixedFiberEquiv` |
| [LocalPeeling.lean](Papers/arxiv_2302_05245/LocalPeeling.lean) | Multi-vertex local peeling convergence `tendsto_eventProb_forall_vertTreeSurv` |
| [EdgePeelability.lean](Papers/arxiv_2302_05245/EdgePeelability.lean) | Subcritical edge peelability and local ball bound `exists_peel_round_and_ball_bound` |
| [MainTheorems.lean](Papers/arxiv_2302_05245/MainTheorems.lean) | Theorem 1 (`theorem_CIAC_subcritical`), Theorem 2 (`theorem_peel_mixed`, `theorem_peel_mixed_general`), and concrete witnesses |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2302_05245`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| §2.1 Basic & conservative Count-Min sketches (`main.tex:134-138`) | `basicCounters`, `basicEstimate`, `conservativeCounters`, `conservativeEstimate` |
| §2.1 Overestimation property (`main.tex:113`) | `count_le_conservativeEstimate`, `count_le_basicEstimate` |
| §2.1 Conservative ≤ basic dominance (`main.tex:138-139`) | `conservativeCounters_le_basicCounters`, `conservativeEstimate_le_basicEstimate`, `witness_conservative_strictly_better_than_basic` |
| §2.1 Relative error & combined error identity (`main.tex:142-143`) | `relativeError`, `combinedError`, `combinedError_eq_sum_overestimate` |
| §2.1, §2.3 Load factor & hash hypergraphs (`main.tex:145, 173-179`) | `loadFactor`, `hashHypergraph`, `uniformHashHypergraph`, `MixedHashMap`, `MixedHashMap.toMultiHypergraph` |
| §2.4 Hypergraph peelability (`main.tex:183`) | `IsPeelable`, `isPeelable_iff_exists_stripSeq_all`, `witness_path_isPeelable`, `witness_triangle_not_isPeelable` |
| §2.4 Peelability thresholds `λ_k`, `λ₂ = 1 / 2` (`main.tex:184-186`) | `uniformPeelabilityThreshold`, `uniformPeelabilityThreshold_pos`, `uniformPeelabilityThreshold_two` |
| §2.4 **Theorem 1** (, `main.tex:190-192`) | `theorem_CIAC_subcritical`, `witness_CIAC_subcritical_nonvacuous` |
| §2.5 Mixed hypergraph threshold `c_{(k₁, k₂; α)}` (`main.tex:201, 222`) | `peelabilityThreshold`, `inv_max_le_peelabilityThreshold`, `peelabilityThreshold_pos` |
| §3.1.1 **Theorem 2** (, `main.tex:219-229`) | `theorem_peel_mixed`, `theorem_peel_mixed_general`, `witness_peel_mixed_nonvacuous` |
| §3.1.1 Deterministic peeling overestimate bound (`main.tex:225-226`) | `overestimate_le_of_notMem_peelIter`, `dens_badError_le_of_notMem_peelIter` |
| §3.1.2 Counter growth rate & `k = 1` coincidence (`main.tex:253-271`) | `incrementCount`, `one_le_incrementCount`, `incrementCount_le_card_inc`, `incrementCount_eq_one_of_card_eq_one`, `conservativeCounters_eq_basicCounters_of_isUniform_one` |
| §3.2 Step distribution & combined hot error (`main.tex:318-324`) | `stepHotProb`, `stepColdProb`, `stepHotProb_add_stepColdProb`, `stepHotProb_div_stepColdProb`, `combinedHotError`, `combinedHotError_eq_sum_overestimate` |
