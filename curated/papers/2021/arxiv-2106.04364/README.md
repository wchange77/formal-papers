# countBF: A General-purpose High Accuracy and Space Efficient Counting Bloom Filter (`arXiv:2106.04364`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Sabuzima Nayak and Ripon Patgiri, *"countBF: A General-purpose High Accuracy and Space Efficient Counting Bloom Filter"* (`arXiv:2106.04364`).

## Source & Attribution

- **Title**: *countBF: A General-purpose High Accuracy and Space Efficient Counting Bloom Filter*
- **Author(s)**: Sabuzima Nayak, Ripon Patgiri
- **Copyright**: Copyright © 2021 Sabuzima Nayak, Ripon Patgiri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04364 (`arXiv:2106.04364`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all algorithmic specifications, bit-packing invariants, correctness guarantees, probabilistic and analytic derivations, frequency-count semantics, and operation-cost bounds in `main.tex` (`arXiv:2106.04364`), connecting directly to upstream `Mathlib` and `CslibFrontier` interfaces (`Cslib.DataStructure.ApproximateMembership.spec`, `Cslib.DataStructure.CountMin`, `Cslib.DataStructure.StateTransitionSpec`, `Cslib.DataStructure.Module`, `Cslib.DataStructure.Bound`, and `Cslib.Probability.PMF.uniformOfFintype`).

Empirical C/GCC runtime benchmarks, experimental FPP/accuracy bar charts (Section 3, `main.tex:188-958`), and the qualitative comparison table (Table 1, `main.tex:1010-1031`) are experimental evaluations rather than mathematical theorems and are therefore outside the scope of formal proof; the deterministic bit-wastage calculations of Section 3 (`main.tex:236, 961-969, 999`) are verified formally.

## Modules & Formalized Results

### 1. Bit-Packed Architecture & Algorithms 1–6 (`Papers/arxiv_2106_04364/Defs.lean`)

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Cell/counter layout (`main.tex:65, 74`) | `CountBFLayout`, `CountBF`, `countersPerCell`, `wastedBitsPerCell` | 2D prime-dimensioned array $\mathbb{B}_{x,y}$ of $\beta$-bit words packing $\eta = \lfloor \beta/\alpha \rfloor$ counters of $\alpha$ bits each. |
| Extract & reset masks (`main.tex:68, 71`) | `extractMask`, `resetMask`, `getCounter`, `writeCounter`, `getCounter_lt`, `getCounter_writeCounter_same`, `getCounter_writeCounter_ne`, `getLsbD_writeCounter_unused` | Exact bit-level refinement and non-interference across packed slots and unused high bits. |
| 64-bit mask & wastage examples (`main.tex:68, 71, 236, 999`) | `extractMask_64_7_2`, `resetMask_64_7_2`, `extractMask_64_8_1`, `resetMask_64_8_1`, `countersPerCell_64_table`, `wastedBitsPerCell_64_table` | Verifies `0x00000000001FC000`, `0xFFFFFFFFFFE03FFF`, `0x000000000000FF00`, `0xFFFFFFFFFFFF00FF`, counter counts `(21, 16, 12, 10, 9, 8)`, and bit wastage `(1, 0, 4, 4, 1, 0)`. |
| Algorithm 2 `Increment` (`main.tex:92-111`) | `incrementCell`, `CountBF.increment`, `CountBF.readCounter_increment`, `incrementCell_overflow_iff_bitVec` | Single-counter saturating increment with overflow guard `c + 1 = 2^α`. |
| Algorithm 1 `Insertion` (`main.tex:78-89`) | `CountBF.insert`, `CountBF.readCounter_insert`, `CountBF.insert_eq_foldl_increment` | Sequential $k$-hash insertion; handles within-key hash collisions cleanly via `hashHits`. |
| Algorithm 4 `Test` (`main.tex:130-146`) | `CountBF.test`, `CountBF.test_eq_true_iff` | Tests `1 ≤ readCounter (addr h)`. |
| Algorithm 3 `Lookup` (`main.tex:116-128`) | `CountBF.lookup`, `CountBF.lookup_eq_true_iff`, `CountBF.lookup_eq_foldl_test` | Conjunction of `test` across all $k$ hash functions (initialized with `flag = true`). |
| Repaired Algorithm 6 `Decrement` & Algorithm 5 `Delete` (`main.tex:151-184`) | `decrementCell`, `CountBF.decrement`, `CountBF.delete`, `CountBF.readCounter_decrement`, `CountBF.readCounter_delete`, `CountBF.delete_insert_cancel` | Underflow-safe decrement checking `c < 1` before subtraction; exact round-trip inverse of `insert` in the no-overflow regime. |
| Equation `(1)` Frequency count (`main.tex:1035-1037`) | `CountBF.frequencyCount`, `CountBF.lookup_eq_true_iff_one_le_frequencyCount` | $\mathrm{Count}(\mathcal{K}) = \min_{i=1..k} \mathcal{C}_i$ and equivalence `lookup = true ↔ 1 ≤ frequencyCount`. |

### 2. Probabilistic FPP, Memory & Prime-Dimension CRT Analysis (`Papers/arxiv_2106_04364/Analysis.lean`)

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Prime dimensions `X = PN_{i+3}, Y = PN_{i-3}` (`main.tex:1003`) | `primeDimX`, `primeDimY`, `prime_primeDimX`, `prime_primeDimY`, `primeDimY_lt_primeDimX`, `coprime_primeDimX_primeDimY`, `layoutOfPrimeIndex` | Primality, strict separation `Y < X`, and coprimality of selected dimensions. |
| Memory bit/MB formulas (`main.tex:74, 999, 1003`) | `usableBits`, `totalWastedBits`, `usableBits_add_totalWastedBits`, `totalMB`, `totalMB_eq` | Exact bit partition and megabyte formula `X * Y * β / (8 * 1024 * 1024)`. |
| Prime modulus addressing (`main.tex:65, 1005`) | `addr2D_bijective`, `addr3D_bijective_iff`, `addr3D_bijective_of_eta_lt` | CRT bijection on `Fin (x * y) ≃ Fin x × Fin y`, and exact `↔` characterization of 3D bijectivity (`Coprime x η ∧ Coprime y η`). |
| Single-bit unset probability & exp bound (`main.tex:1003`) | `prob_bit_unset_eq`, `one_sub_inv_pow_le_exp`, `prob_bit_set_ge` | Exact uniform probability `(1 - 1 / m)^(k * n) ≤ exp(-(k * n) / m)`. |
| Optimal $k = \frac{m}{n}\ln 2$ & memory $m = -\frac{n \ln \varepsilon}{(\ln 2)^2}$ (`main.tex:1003`) | `bloomFPP`, `optimalHashCount`, `bloomMemoryRequirement`, `bloomFPP_optimal`, `log_bloomFPP_optimal`, `bloomFPP_optimal_le`, `bloomFPP_optimal_eq_iff` | Global minimization of `(1 - exp(-k * n / m))^k` at `k* = (m / n) * log 2` and exact equivalence with `m = -(n * log ε) / (log 2)^2`. |

### 3. Semantic Correctness, CMS & $O(k)$ Bounds (`Papers/arxiv_2106_04364/Correctness.lean`)

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Insert-only zero false negatives (`main.tex:78-149`) | `insertAll`, `lookup_insert_self`, `lookup_insertAll_of_mem` | Unconditional zero false negatives for inserted keys, even under counter overflow. |
| Dynamic deletion & zero false negatives (`main.tex:151-187`) | `runFilter`, `execTranscript`, `readCounter_runFilter_eq_activeLoad`, `transcriptMatches_execTranscript`, `noFalseNegatives_execTranscript` | Exact active-set counter invariant and `Cslib.DataStructure.ApproximateMembership.NoFalseNegatives` when `n * k ≤ L.counterCap`. |
| Dynamic approximate-membership contract | `randomCountBF`, `randomCountBF_satisfies_spec` | Full satisfaction of `Cslib.DataStructure.ApproximateMembership.spec U n (((k * n) / (x * y * η))^k)` under independent uniform hashes and CRT coprimality. |
| Section 4.2 Frequency count / CMS (`main.tex:1033-1038`) | `countMin_frequency_le_frequencyCount`, `frequencyCount_eq_countMin_frequency_of_isolated` | No-underestimation guarantee against `Cslib.DataStructure.CountMin.frequency` and exact recovery when an isolated hash counter exists. |
| Section 5 $O(k)$ time complexity (`main.tex:1052`) | `singleCounterSpec`, `countBFSpec`, `countBFModule`, `countBFMethods_history_length`, `countBFModule_bound`, `countBFModule_client_cost_le` | Compositional `Cslib.DataStructure.Module` and `Bound` proving every `insert`, `lookup`, and `delete` makes exactly `k` single-counter calls (cost `≤ k * c₀`, total `≤ T * (k * c₀)`). |

## Formalization Notes

All notes below target compiled statements in `main.tex` (`arXiv:2106.04364`) and are accompanied by compiling counterexample and non-vacuity theorems under standard Lean axioms in `Papers/arxiv_2106_04364/Notes.lean`:

1. **Decrement guard placement in Algorithm 6 (`main.tex:165-184`, lines 173–177)**:
   Algorithm 6 computes $\mathcal{C}_l = \mathcal{C}_l - 1$ before checking `if` $\mathcal{C}_l < 1$ `then No deletion; return`.
   - Under mathematical integer arithmetic (`decrementCellLiteralInt`), decrementing a counter of value `1` yields `0 < 1`, causing an early return that leaves the counter at `1`; consequently, a singly-inserted item is never removed and subsequent `Lookup` calls still return `true`. This is verified in `Papers.arxiv_2106_04364.deleteLiteralInt_after_single_insert` and concretely on a 64-bit / 8-bit filter in `Papers.arxiv_2106_04364.counterexample_algo6_literalInt`.
   - Under unsigned $\beta$-bit integer arithmetic (`decrementCellLiteralUnsigned`, matching `unsigned long int` in `main.tex:65, 74`), decrementing a `0` counter wraps `0 - 1` to $2^\beta - 1 \ge 1$, bypassing the `< 1` guard and corrupting higher-indexed counters in the same cell when shifted and OR-ed back. This is verified for 64-bit cells with 8-bit counters in `Papers.arxiv_2106_04364.counterexample_algo6_literalUnsigned_wrap` (slot `1` is corrupted from `0` to `255`).
   - **Clarified repair**: Testing `c < 1` (equivalently `c = 0`) *before* subtracting `1` (implemented in `decrementCell` / `CountBF.decrement`) prevents both underflow wrap-around and premature exit on unit counters, yielding exact delete-insert cancellation (`CountBF.delete_insert_cancel`) and dynamic zero false negatives (`noFalseNegatives_execTranscript`).

2. **Prose right-shift expression vs. Algorithms 2, 4, and 6 (`main.tex:68`)**:
   The prose description on `main.tex:68` writes $\mathcal{C}_l = (\mathcal{C}_l \gg (\eta * l))$, whereas Algorithms 2 (`main.tex:99`), 4 (`main.tex:137`), and 6 (`main.tex:172`) consistently use $\alpha * l$. When $\alpha \neq \eta$—for example, the paper's 64-bit / 7-bit configuration ($\alpha = 7$, $\eta = 9$) at slot $l = 2$—shifting by $\eta \cdot l = 18$ rather than $\alpha \cdot l = 14$ drops the lower four bits of the counter. This discrepancy is verified in `Papers.arxiv_2106_04364.counterexample_prose_shift_7bit`, and the formalization uses the algorithmic shift $\alpha * l$.

3. **Explicit `flag` initialization and `MAX` threshold in Algorithms 2 and 3 (`main.tex:101, 119-124`)**:
   Algorithm 3 (`main.tex:120-124`) AND-s all `Test()` results into `flag` without displaying the initial assignment `flag ← true` (explicitly described in `main.tex:148`), which is made explicit in `CountBF.lookup`. In Algorithm 2 (`main.tex:101`), taking the overflow threshold `MAX = 2^α` (checked in natural-number arithmetic, proven equivalent to `BitVec` addition for `α < β` in `incrementCell_overflow_iff_bitVec`) supports all counter widths `1 ≤ α ≤ β` including 1-bit counters (`main.tex:65`).

4. **No-overflow condition for false-negative-free deletion (`main.tex:186`)**:
   While insert-only `countBF` has zero false negatives unconditionally (`lookup_insertAll_of_mem`), combining counter saturation with deletions can introduce a false negative if a shared counter saturates before colliding keys are deleted. This sharpness bound is verified in `Papers.arxiv_2106_04364.counterexample_overflow_delete_false_negative` (2-bit counters saturated at `3` by 4 colliding keys, followed by 3 deletions). Under the no-overflow condition `n * k ≤ 2^α - 1`, dynamic `countBF` is strictly false-negative-free (`noFalseNegatives_execTranscript`).

5. **Coprimality of prime dimensions with $\eta$ for full 3D counter reachability (`main.tex:65, 1005`)**:
   Distinct primes `x ≠ y` always guarantee full 2D cell coverage (`addr2D_bijective`), while full 3D counter coverage `(h % x, h % y, h % η)` holds if and only if `Nat.Coprime x η ∧ Nat.Coprime y η` (`addr3D_bijective_iff`, automatically satisfied whenever `η < x, y`). When a prime dimension divides `η` (e.g., `x = 3`, `y = 5`, `α = 7`, `β = 64`, `η = 9`), counter `(0, 0, 1)` is unreachable by any hash value (`counterexample_noncoprime_dim_eta_unreachable`).

6. **Intended-domain joint-hypothesis non-vacuity**:
   `Papers.arxiv_2106_04364.nonvacuity_countBF_spec` and `Papers.arxiv_2106_04364.nonvacuity_bloomFPP_and_cms` unconditionally inhabit all standing hypotheses of the main theorems on non-degenerate 64-bit / 8-bit filters (`x = 11`, `y = 13`, `η = 8`, `1144` counters, `k = 3`).
