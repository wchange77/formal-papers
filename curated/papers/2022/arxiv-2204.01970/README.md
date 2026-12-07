# Streaming Algorithms for Multitasking Scheduling with Shared Processing (`arXiv:2204.01970`)

Lean 4 formalization of all definitions, lemmas, theorems, and corollaries in Bin Fu, Yumei Huo,
and Hairong Zhao, *"Streaming Algorithms for Multitasking Scheduling with Shared Processing"*
(`arXiv:2204.01970`, version `v1`).

## Source & Attribution

- **Title**: *Streaming Algorithms for Multitasking Scheduling with Shared Processing*
- **Author(s)**: Bin Fu, Yumei Huo, Hairong Zhao
- **Copyright**: Copyright © 2022 Bin Fu, Yumei Huo, Hairong Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.01970 (`arXiv:2204.01970v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0) applies to the Lean 4 formalization code, while the adapted paper content remains licensed under CC BY 4.0.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2204_01970/Model.lean` | Sharing-ratio profiles (`MachineProfile`), parallel machine configs (`MachineConfig`), valid schedules (`ValidSchedule`), `optMakespan`, and `TimeM`-instrumented prefix-capacity tables with binary search |
| `Papers/arxiv_2204_01970/Core.lean` | Algorithm 1 parameters (`gammaZero`, `nZero`, `qZero`, `groupIndex`, `findLargestIdx`, `approxFormula`), geometric makespan grid binary search, and Step 2 DFS over large jobs |
| `Papers/arxiv_2204_01970/SmallSched.lean` | `O(1)`-per-job streaming small-job scheduler (`SmallSchedState`, `smallSchedStepT`) with space and makespan bounds |
| `Papers/arxiv_2204_01970/Algorithm1.lean` | Full offline linear-time `(1 + ε)`-approximation scheme (`alg1AssignT`, `alg1Schedule`, Lemma 1, Lemma 2, Theorem 3) |
| `Papers/arxiv_2204_01970/BucketStream.lean` | Shared Pass-1 bucket streaming engine (`BucketData`, `BucketStreamState`, `bucketStreamStepT`, `bucketPostProcessT`) and prefix space/correctness invariants |
| `Papers/arxiv_2204_01970/StreamingKnownMax.lean` | One-pass and two-pass streaming algorithms with exact or estimated `p_max` (Theorems 4–5 and Corollary 6) |
| `Papers/arxiv_2204_01970/BTreeStream.lean` | Dynamic 2-3-4 B-tree streaming engine on `Cslib.DataStructure.BTree ℤ BucketData` with comparison-plus-height `TimeM` cost accounting, amortized and worst-case per-job time bounds, and post-processing equivalence |
| `Papers/arxiv_2204_01970/StreamingUnknownMax.lean` | Literal `q₀ = 0` counterexample (`alg3Literal_fails_approx`), repaired one-pass and two-pass streaming algorithms without `p_max` (Theorems 7–8), and joint non-vacuity witness (`theorem_nonvacuity_witness`) |
| `Papers/arxiv_2204_01970.lean` | Public root umbrella exporting all submodules |

## Formalized Results

All declarations live in `namespace Papers.arxiv_2204_01970` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Source Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Lemma 1 (Section 2.1, `main.tex:236-238`, Algorithm 1 approximation ratio) | `lemma_approx_scheme_error_ratio` | Proved (`ε > 0`) |
| Lemma 2 (Section 2.1, `main.tex:289-296`, Algorithm 1 running time) | `lemma_approx_scheme_time`, `t1Bound_linear_in_intervals` | Proved |
| Theorem 3 (Section 2.1, `main.tex:340-344`, offline linear-time PTAS) | `theorem_approx_scheme_linear` | Proved |
| Theorem 4 (Section 2.2, `main.tex:403-413`, one-pass streaming with exact `p_max`) | `theorem_streaming_alg_pmax` | Proved |
| Theorem 5 (Section 2.2, `main.tex:439-451`, two-pass streaming with exact `p_max`) | `theorem_two_pass_streaming_pmax` | Proved |
| Corollary 6 (Section 2.3, `main.tex:460-463`, one-pass and two-pass streaming with estimated `p_max`) | `corollary_streaming_alg_pmax_estimate`, `corollary_streaming_alg_pmax_estimate_const_alpha` | Proved |
| Algorithm 3 `q₀ = 0` note (Section 2.4, `main.tex:477, 507`) | `alg3Literal_fails_approx` | Counterexample proved |
| Theorem 7 (Section 2.4, `main.tex:557-572`, one-pass streaming with unknown `p_max`) | `theorem_streaming_alg_unknown_pmax` | Proved (with dynamic `q₀` init) |
| Theorem 8 (Section 2.4, `main.tex:585-598`, two-pass streaming with unknown `p_max`) | `theorem_two_pass_streaming_unknown_pmax` | Proved (with dynamic `q₀` init) |
| Joint non-vacuity witness | `theorem_nonvacuity_witness` | Proved (`m = 3, m₁ = 2, n = 4`) |

## Upstream Libraries Reused

- **`Mathlib`**: real logarithms (`Real.logb`, `Real.log`), `Finset`, `List`, `Array`, and linear/nonlinear arithmetic.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` for monadic step-count time complexity.
- **`CslibFrontier`**:
  - `CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines` (`load`, `prefixLoad`, `makespan`) linked to `assignmentMakespan` via `assignmentMakespan_eq_identical`.
  - `CslibFrontier.Computability.Streaming.{Basic, MultiPass}` (`Cslib.Streaming.Algorithm`, `Cslib.Streaming.MultiPass`) for all one-pass and two-pass streaming algorithms.
  - `CslibFrontier.DataStructure.BTree.*` (`Cslib.DataStructure.BTree`, `IsWF`, `height_le_log`, `lookupQ`, `insertQ`, `minQ`, `eraseMinQ`, and comparison-count bounds) for Algorithm 3's dynamic balanced search tree.

## Formalization Notes

1. **Dynamic initialization of `q₀` in Algorithm 3 (`main.tex:477, 507`, `arXiv:2204.01970`)**:
   In Section 2.4 (`main.tex:477` and Step 1(a), `main.tex:507`), Algorithm 3 is written with fixed
   initial threshold `q₀ = 0` and only updates `q₀` when an arriving job satisfies
   `p_j > 2^(q₀ + γ₀ + 1)`. When all jobs satisfy `p_j ≤ 1` (so `p_max ≤ 2^0`), `q₀` never shifts
   downward, every job is routed to `H_{-1}`, the B-tree remains empty, `k_L = -1`, and Step 3 adds
   `⌈(m - 1)/m₁⌉ · (1/e₀) · 2^0 ≥ 1/e₀` regardless of how small `C*_max` is.
   `Papers.arxiv_2204_01970.alg3Literal_fails_approx` formally witnesses this on a valid
   2-machine, 1-job instance (`m = 2`, `m₁ = 1`, `e₀ = 1/2`, `ε = 1/2`, `p₀ = 1`) where
   `C*_max = 1`, `(1 + ε) C*_max = 3/2`, and literal Algorithm 3 outputs at least `2 > 3/2`.
   The sharp repair initializes `q₀ : Option ℤ := none` and sets `q₀ := some (⌈log₂ p₁⌉ - γ₀ - 1)`
   on the first arriving job `p₁`; all subsequent threshold shifts remain unchanged, preserving the
   intended invariant `q₀ = ⌈log₂ p_max⌉ - γ₀ - 1` for every positive job stream regardless of
   scale. Theorems 7 and 8 (`theorem_streaming_alg_unknown_pmax`,
   `theorem_two_pass_streaming_unknown_pmax`) are proved in full for this repaired algorithm.

2. **Explicit non-asymptotic bounds and logarithmic boundary guards**:
   To obtain exact non-asymptotic inequalities valid for all `m ≥ 1`, `1 ≤ m₁ ≤ m`, `e₀ ∈ (0, 1]`,
   `ε ∈ (0, 1)`, and `k_i ≥ 0` (including machines with `k_i = 0` finite breakpoints or `m = 1`):
   - `t1Bound` uses `log₂(k_i + 2) + 6` and `log₂(2m / (ε e₀ m₁))`, avoiding `log(0)` and `log(1) = 0`.
   - `corollary_streaming_alg_pmax_estimate` gives the explicit `α`-dependent space bound
     `O(ñ + (m² / (ε e₀ m₁))(log₂(2m / (ε e₀)) + log₂(2α)))`, and
     `corollary_streaming_alg_pmax_estimate_const_alpha` specializes this to
     `O(ñ + (m² / (ε e₀ m₁)) log₂(2m / (ε e₀)))` for any fixed constant `α ≥ 1`.
   - For Algorithm 3's B-tree eviction loop (`main.tex:533-538`), both the exact potential-method
     amortized bound `n · (18 · ⌊log₂(γ₀ + 3)⌋ + 30)` (matching `O(log log(m / (ε e₀)))` amortized
     time per job) and the per-job worst-case bound `(γ₀ + 3) · (6 · ⌊log₂(γ₀ + 3)⌋ + 9) + 3`
     (which is `O(1)` for fixed `m, m₁, e₀, ε`) are proved explicitly.
