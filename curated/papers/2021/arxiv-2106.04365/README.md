# RobustBF: A High Accuracy and Memory Efficient 2D Bloom Filter

Lean 4 (`v4.36.0`) formalization of the mathematical data-structure specification, bitwise
operations, test-case definitions, prime-dimension Chinese Remainder analysis, Algorithm 1
(`selectPrime`), and probabilistic/analytic false-positive and memory derivations from Sabuzima
Nayak and Ripon Patgiri, *RobustBF: A High Accuracy and Memory Efficient 2D Bloom Filter*
(`arXiv:2106.04365`).

All formalized results live under `namespace Papers.arxiv_2106_04365` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry` and zero custom axioms. Section 3's hardware benchmarking plots and empirical
measurements of modified MurmurHash variants `H1`–`H9` and competitor filters (`main.tex:199-747`)
are empirical system evaluations outside mathematical formalization.

## Source & Attribution

- **Title**: *RobustBF: A High Accuracy and Memory Efficient 2D Bloom Filter*
- **Author(s)**: Sabuzima Nayak, Ripon Patgiri
- **Copyright**: Copyright © 2021 Sabuzima Nayak, Ripon Patgiri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04365 (`arXiv:2106.04365`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Scope |
| :--- | :--- |
| `Papers.arxiv_2106_04365.Defs` | `BitVec w` cell operations for Equations (1)–(3) (`main.tex:145-160`), `TwoDBloomFilter`, multi-hash operations, and `Cslib.DataStructure.ApproximateMembership.Op` execution |
| `Papers.arxiv_2106_04365.FilterOps` | Algebraic laws (idempotence, commutativity, monotonicity), insert-only zero false negatives (`NoFalseNegatives`), Section 3.1 test cases (`def6`–`def9`), accuracy/FPP identities (`main.tex:374, 556, 579`), and XOR-deletion false-negative counterexample |
| `Papers.arxiv_2106_04365.PrimeDimensions` | Chinese Remainder Theorem bijectivity and uniformity of `(h % X, h % Y, h % β)`, strict FPP increase under non-coprime dimensions (`main.tex:783`), Algorithm 1 (`selectPrime`, `main.tex:785-799`), Bertrand-postulate memory envelope around `m / 2`, and boundary witnesses |
| `Papers.arxiv_2106_04365.Analysis` | Exact finite-space probabilities (Equation (7), `main.tex:754-766`), Jensen lower bound and strict inequality witness, `Cslib.DataStructure.ApproximateMembership.spec` contracts, exponential bound/limit and Equation (8) disproof/repair (`main.tex:768-770`), unique optimality of `k = (m / n) * log 2`, Equations (10)–(11) (`main.tex:771-780`), and intended-domain joint-hypothesis witness |
| `Papers.arxiv_2106_04365` | Umbrella re-export module |

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2106_04365` |
| :--- | :--- |
| Section 2.2, 2D Bloom Filter & address map (`main.tex:137-149`) | `TwoDBloomFilter`, `TwoDBloomFilter.hashAddress`, `bitMask` |
| Equation (1) (`eq1`, `main.tex:146-148`) — insertion | `cellInsert`, `cellInsert_getLsbD`, `TwoDBloomFilter.insertHash`, `TwoDBloomFilter.bitAt_insertHash`, `TwoDBloomFilter.insertKey`, `TwoDBloomFilter.lookupKey_insertKey_self` |
| Equation (2) (`eq2`, `main.tex:152-154`) — XOR deletion | `cellDelete`, `cellDelete_getLsbD`, `cellDelete_eq_and_not_bitMask`, `TwoDBloomFilter.deleteHash`, `TwoDBloomFilter.bitAt_deleteHash`, `TwoDBloomFilter.deleteKey`, `TwoDBloomFilter.lookupKey_deleteKey_self` |
| Equation (3) (`eq3`, `main.tex:157-160`) — lookup | `cellLookupBit`, `cellLookupBit_eq`, `cellLookup`, `cellLookup_eq_getLsbD`, `TwoDBloomFilter.lookupHashBit`, `TwoDBloomFilter.lookupHash`, `TwoDBloomFilter.lookupKey` |
| Section 3.1, Definition 1 (`def6`, `main.tex:183-185`) — Same Set | `IsSameSet`, `falsePositives_eq_zero_of_isSameSet`, `queryFPP_eq_zero_of_isSameSet`, `queryAccuracy_insertList_eq_one_of_isSameSet` |
| Section 3.1, Definition 2 (`def7`, `main.tex:187-189`) — Mixed Set | `IsMixedSet`, `isMixedSet_not_same_and_not_disjoint` |
| Section 3.1, Definition 3 (`def8`, `main.tex:191-193`) — Disjoint Set | `IsDisjointSet`, `falseNegatives_eq_zero_of_isDisjointSet` |
| Section 3.1, Definition 4 (`def9`, `main.tex:195-197`) — Random Set | `RandomQueryDist` |
| Section 3.3, Accuracy `A = 1 - FPP` & zero FN (`main.tex:374`) | `TwoDBloomFilter.insertList_empty_zero_false_negatives`, `TwoDBloomFilter.noFalseNegatives_execOps_of_insertQueryOnly`, `queryAccuracy_eq_one_sub_queryFPP`, `queryAccuracy_insertList_eq_one_sub_fpp` |
| Section 4, Single-bit miss & Equation (7) (`eq7`, `main.tex:754-766`) | `prob_bit_unset_single`, `prob_bit_unset_after_probes`, `prob_bit_set_after_probes` |
| Section 4, Equation (8) (`eq8`, `main.tex:768-770`) — FPP & exponential approximation | `bloomFPP`, `bloomFPP_eq_avg_pow`, `bloomFPP_one`, `indepFPP_le_bloomFPP`, `bloomFPP_le_min_pow`, `twoDBloomFilter_falsePositive_prob_eq`, `twoDBloomFilter_satisfies_spec_one`, `twoDBloomFilter_satisfies_spec`, `approxFPP_le_indepFPP`, `tendsto_indepFPP_eq8_repaired` |
| Section 4, Optimal hash count `k = (m / n) ln 2` (`main.tex:771`) | `optimalHashCount`, `optimalHashCount_minimizes_approxFPP` |
| Section 4, Equation (10) (`eq10`, `main.tex:772-774`) | `eq10_approxFPP_at_optimal` |
| Section 4, Equation (11) (`eq11`, `main.tex:776-778`) & half-memory scaling (`main.tex:780, 799`) | `optimalMemoryBits`, `eq11_log_iff`, `eq11_memory_iff`, `optimalMemoryBits_pos`, `optimalHashCount_half_memory` |
| Section 4.1, Prime dimensions & FPP increase (`main.tex:783`) | `hashAddressMod`, `hashAddressEquiv`, `hashAddressMod_bijective_iff`, `hashAddressMod_bijective_of_primes`, `card_image_hashAddressMod`, `map_hashAddressMod_uniform`, `fpp_increases_of_not_coprime` |
| Section 4.1, Algorithm 1 (`algo1`, `main.tex:785-799`) — `selectPrime`, `X = P_{i+3}`, `Y = P_{i-3}`, bits `X * Y * β` | `selectPrimeList`, `selectPrimeList_eq_some_iff`, `selectPrimeNth`, `selectPrimeList_nth_prefix`, `robustBFDimX`, `robustBFDimY`, `robustBFBits`, `robustBFDim_straddle`, `robustBFBits_bounds_of_bertrand` |

## Upstream Libraries Reused

- **`Cslib` & `CslibFrontier`**:
  - `CslibFrontier.DataStructure.ApproximateMembership.Spec` (`Op`, `Result`, `Label`, `activeSetBefore`, `ValidOpSeq`, `NoFalseNegatives`, `FalsePositiveAt`, `spec`, `card_activeSetBefore_le`)
  - `CslibFrontier.DataStructure.ObliviousSequence` (`TranscriptMatches`, `transcriptMatches_nil_right`, `transcriptMatches_cons`)
  - `Cslib.Probability.PMF` & `CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype`, `uniformOfFintype_bind_bijective`, `uniformOfFintype_pi_map_comp_embedding`, `toOuterMeasure_uniformOfFintype_toReal`)
  - `CslibFrontier.Probability.PMF.Event` (`toOuterMeasure_ne_top`, `toOuterMeasure_le_one`, `toOuterMeasure_eq_tsum_mul_indicator`, `toOuterMeasure_toReal_add_compl`)
- **`Mathlib`**:
  - `BitVec` bitwise operations, `Mathlib.NumberTheory.Bertrand` (`Nat.exists_prime_lt_and_le_two_mul`), `Mathlib.Data.Nat.Prime.Nth` (`Nat.nth Nat.Prime`), `Mathlib.Data.Nat.ModEq`, `Mathlib.Analysis.Convex.Jensen` (`ConvexOn.map_sum_le`), `Mathlib.Analysis.Convex.Deriv` (`StrictAntiOn.strictConcaveOn_of_deriv`), and `Mathlib.Analysis.Calculus.Deriv.MeanValue` (`strictMonoOn_of_deriv_pos`).

## Formalization Notes

The following mathematical discrepancies and boundary clarifications were identified against
`main.tex` (`arXiv:2106.04365`), each paired with a compiling
witness theorem under standard Lean axioms and its sharp repair:

1. **Missing outer exponent `k` in Equation (8) (`main.tex:768-770`, `arXiv:2106.04365`) and
   exact vs. independence FPP**:
   - The compiled equation prints
     `\varepsilon = (1 - (1 - 1/m)^{nk}) \approx (1 - e^{-kn/m})^k`, omitting the outer exponent
     `k` on the left-hand expression. For every `m ≥ 2`, `n ≥ 1`, `k ≥ 2`, the literal left-hand
     expression strictly exceeds the right-hand side (`eq8_literal_lhs_gt_rhs`), and even in the
     `m → ∞` limit at load ratio `ρ > 0` the literal left-hand limit `1 - exp(-(k * ρ))` strictly
     exceeds `(1 - exp(-(k * ρ)))^k` (`eq8_literal_limit_ne_rhs`). Restoring the outer exponent
     `k` recovers the convergent limit `(1 - (1 - 1/m)^(n m * k))^k → (1 - exp(-(k * ρ)))^k`
     (`tendsto_indepFPP_eq8_repaired`).
   - Even with the outer exponent restored, for a shared `m`-bit filter with `k ≥ 2`, the exact
     false-positive probability `bloomFPP m n k` is always bounded below by
     `(1 - (1 - 1/m)^(n*k))^k` (`indepFPP_le_bloomFPP`) via Jensen's inequality and can be
     strictly larger: at `m = 2, n = 1, k = 2`, `bloomFPP 2 1 2 = 5 / 8 > 9 / 16`
     (`bloomFPP_two_one_two_gt`, matching Bose et al., 2008). For `k = 1`, exact equality holds
     (`bloomFPP_one`, `twoDBloomFilter_satisfies_spec_one`).

2. **XOR deletion (Equation (2), `main.tex:151-154`) and zero false negatives
   (`main.tex:374`, `arXiv:2106.04365`)**:
   - Section 2.2 defines single-bit XOR deletion (`cellDelete`), while Section 3.3 states
     `A = 1 - FPP` "since there are no false negatives." Because each cell stores a single bit
     rather than a counter, deleting a key whose hash collides modulo `X * Y * β` with another
     inserted key clears their shared bit and creates a false negative. This is witnessed on prime
     dimensions `X = 7, Y = 11, β = 61 ≤ 64` in
     `TwoDBloomFilter.exists_false_negative_after_delete`. Restricting to insert/query workloads
     (matching Section 3's test cases) guarantees pathwise `NoFalseNegatives`
     (`TwoDBloomFilter.noFalseNegatives_execOps_of_insertQueryOnly`) and `A = 1 - FPP`
     (`queryAccuracy_insertList_eq_one_sub_fpp`).

3. **Algorithm 1 (`selectPrime`, `main.tex:785-799`) boundary conditions and three-way coprimality
   (`main.tex:149, 783`, `arXiv:2106.04365`)**:
   - Setting `Y = P_{i-3}` requires `i ≥ 3` in 0-based indexing (equivalently `i ≥ 4` in the
     paper's 1-based pseudocode), which fails for `t < 5`: at `t = 4`, `selectPrimeNth 4 = 2`
     (`selectPrimeNth_four_eq_two`). Adding `5 ≤ t` guarantees `3 ≤ selectPrimeNth t`
     (`three_le_selectPrimeNth_of_five_le`), distinct coprime primes `Y < t < X`
     (`robustBFDim_straddle`), and the Bertrand-postulate memory envelope
     `m / 16 < X * Y * β < 8 * m` (`robustBFBits_bounds_of_bertrand`).
   - Full bijective addressability of all `X * Y * β` bits via `(h % X, h % Y, h % β)` requires
     pairwise coprimality of all three parameters `(X, Y, β)` (`hashAddressMod_bijective_iff`),
     not merely distinct primes `X ≠ Y`. At `t = 44`, Algorithm 1 selects `i = 14` (`P_14 = 47`),
     yielding distinct primes `X = P_17 = 61 = β` and `Y = P_11 = 37`, where only `2,257` of the
     `137,677` bit positions are reachable (`robustBFDimX_collides_with_61`).

4. **Test-case label swap in Section 3.1 (`def7`–`def9`, `main.tex:182-197`, `arXiv:2106.04365`)**:
   - Line 182 lists Definitions `def6`, `def7`, `def8`, `def9` as Same Set, Mixed Set, Disjoint
     Set, and Random Set respectively, whereas the bodies of `def8` and `def9` (`main.tex:191-197`)
     swap the prose names "Random Set" and "disjoint set", and `def7` (`main.tex:188`) repeats
     `Q^1` where `Q^2` is meant. In this formalization, `IsDisjointSet` (`def8`), `IsMixedSet`
     (`def7`), and `RandomQueryDist` (`def9`) follow the mathematical conditions and the order at
     `main.tex:182`.
