# Hyperdimensional Hashing: A Robust and Efficient Dynamic Hash Table (`arXiv:2205.07850`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, and structural
theorems from Mike Heddes, Igor Nunes, Tony Givargis, Alexandru Nicolau, and Alex Veidenbaum,
*Hyperdimensional Hashing: A Robust and Efficient Dynamic Hash Table* (`arXiv:2205.07850`,
DAC '22, `main.tex`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Hyperdimensional Hashing: A Robust and Efficient Dynamic Hash Table*
- **Author(s)**: Mike Heddes, Igor Nunes, Tony Givargis, Alexandru Nicolau, Alex Veidenbaum
- **Copyright**: Copyright © 2022 Mike Heddes, Igor Nunes, Tony Givargis, Alexandru Nicolau, Alex Veidenbaum (`\copyrightyear{2022}`, rights retained)
- **Source**: https://arxiv.org/abs/2205.07850 (`arXiv:2205.07850`; DAC '22, DOI: `10.1145/3489517.3530553`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algorithmic constructions, and structural
properties presented in Sections 1–5 of `main.tex` (`arXiv:2205.07850`),
proved under standard Lean axioms:

1. **Hypervector geometry and similarity metrics** (Section 2.3, Section 3): binary hypervectors
   over `ZMod 2`, bipolar embeddings into `EuclideanSpace ℝ (Fin d)`, cosine similarity via
   `InnerProductGeometry.angle`, exact affine equivalence `cosSim = 1 - 2 * hammingDist / d`,
   order-equivalence across cosine similarity and linear/reciprocal inverse Hamming similarities,
   and Lipschitz stability under bit-flip errors.
2. **Circular-hypervectors and Algorithm 1** (Section 4, Footnote 1):
   explicit FIFO queue state-machine semantics for Algorithm 1 (with compiling witnesses for the
   off-by-one loop bounds and Footnote 1 endpoint index noted below), repaired Algorithm 1 queue
   correctness, exact cyclic-arc XOR decomposition, deterministic disjoint-block circle isometry
   for both even (`2h`) and odd (`n`) cardinalities, elimination of the level-hypervector boundary
   discontinuity, and exact closed-form expected cosine similarity `(1 - 2k/d) ^ cycDist` and
   expected Hamming distance `(d / 2) * (1 - (1 - 2k/d) ^ cycDist)` under independent uniform
   weight-`k` random bit flips.
3. **Dynamic hashing algorithms** (Sections 1, 2.1–2.2, 3, Eqs. (1)–(2), Figure 1):
   modular hashing resizing disruption (`n / (n + 1)` fraction remapped on `n → n + 1`),
   consistent hashing minimal remapping / rotation-direction sensitivity / 1-bit MSB flip
   fragility, rendezvous (HRW) hashing minimal remapping / `Ω(|S|)` evaluation lower bound /
   permutation uniformity, and HD hashing reduction to rendezvous structure, dynamic join/leave
   minimal remapping, similarity metric invariance, nearest-node-on-the-circle equivalence, and
   rotation-direction invariance.
4. **Bit-flip robustness and Pearson's $\chi^2$ uniformity** (Section 5.3):
   zero-mismatch noise-tolerance theorems under both per-vector (`2 * (bS + bR) < Δ`) and total
   server burst (`B < Δ`) bit-flip budgets, specialization to even and odd circular-hypervector
   codebooks, complete theory of Pearson's $\chi^2$ statistic (nonnegativity, exact uniformity
   characterization `χ² = 0`, second-moment identity, sharp upper bound `|R| * (|S| - 1)` with
   equality characterization, and invariance under zero-mismatch noise), plus unconditional
   non-degenerate witnesses matching Figures 1–2 and Footnote 1.

Empirical hardware benchmarks (Nvidia TITAN Xp GPU wall-clock measurements in Section 5.1–5.2,
Figure 4), FPGA single-cycle hardware implementation claims (Section 2.3, Section 3, Section 6),
and simulated emulator mismatch/uniformity plots (Section 5.3, Figures 5–6) are experimental
measurements rather than mathematical theorems and are not formalized.

## Module Overview

All public declarations live inside `namespace Papers.arxiv_2205_07850` and are re-exported by
`Papers/arxiv_2205_07850.lean`.

| Module | Source reference (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Secs. 2–5 (`:327-486`) | `Hypervector`, `bipolarEmbed`, `bipolarCosSim`, `invHammingSim`, `recipHammingSim`, `cycDist`, `cwDist`, `IsConsistentAssignment`, `IsRendezvousAssignment`, `hdEncode`, `IsHDAssignment`, `IsNoisyHDAssignment`, `levelHypervectors`, `circularHypervectors`, `oddCircularHypervectors`, `Alg1QueueState`, `alg1RunLiteral`, `alg1RunRepaired`, `HasDisjointEqualSupports`, `weightKSphere`, `serverLoad`, `pearsonChiSquared` |
| `HypervectorGeometry.lean` | Sec. 2.3, Sec. 3 (`:344-377`) | `norm_bipolarEmbed`, `inner_bipolarEmbed`, `bipolarCosSim_eq_hammingDist`, `bipolarCosSim_le_iff_hammingDist_ge`, `invHammingSim_le_iff_hammingDist_ge`, `recipHammingSim_le_iff_hammingDist_ge`, `abs_hammingDist_sub_le`, `abs_bipolarCosSim_sub_le` |
| `CircularHypervectors.lean` | Sec. 4, Alg. 1, Fn. 1 (`:390-439`) | `literal_alg1_queue_underflow`, `literal_alg1_premature_closure`, `alg1RunRepaired_eq_some`, `circularHypervectors_wraparound`, `circularHypervectors_add_eq_symmDiff_sum`, `circularHypervectors_hammingDist_eq`, `circularHypervectors_bipolarCosSim_eq`, `circularHypervectors_wraparound_hammingDist`, `oddCircularHypervectors_hammingDist_eq`, `footnote1_literal_breaks_symmetry`, `levelHypervectors_boundary_discontinuity`, `expected_circularHypervectors_bipolarCosSim`, `expected_circularHypervectors_hammingDist`, `expected_circularHypervectors_strictAnti_of_lt_half` |
| `HashingAlgorithms.lean` | Secs. 1–3, Eqs. (1)–(2) (`:307-382`) | `modularHash_remapped_count_period`, `modularHash_remapped_fraction`, `consistent_join_minimal_remapping`, `consistent_leave_minimal_remapping`, `consistent_direction_sensitive`, `consistent_one_bit_msb_all_mismatch`, `rendezvous_join_minimal_remapping`, `rendezvous_linear_query_lower_bound`, `rendezvous_permutation_uniformity`, `hdHash_join_minimal_remapping`, `hdHash_leave_minimal_remapping`, `isHDAssignment_bipolarCosSim_iff_invHammingSim`, `isHDAssignment_circular_iff_nearest_node`, `isHDAssignment_oddCircular_iff_nearest_node`, `isHDAssignment_circular_rotation_direction_invariant` |
| `RobustnessUniformity.lean` | Sec. 5.3, Figs. 1–2 (`:361-399, 476-486`) | `hdHash_zero_mismatch_of_per_vector_bit_flips`, `hdHash_zero_mismatch_of_total_server_bit_flips`, `hdHash_circular_zero_mismatch`, `hdHash_oddCircular_zero_mismatch`, `pearsonChiSquared_nonneg`, `pearsonChiSquared_eq_zero_iff`, `pearsonChiSquared_eq_second_moment`, `pearsonChiSquared_le_max`, `pearsonChiSquared_eq_max_iff`, `hdHash_zero_mismatch_preserves_chiSquared`, `witness_figure1_figure2_hd_hashing`, `witness_odd_circular_codebook`, `witness_random_flip_expectation` |

## Formalization Notes

Three minor indexing/parameter discrepancies in the pseudocode of Section 4 (`arXiv:2205.07850`,
`main.tex`) were identified and formalized with compiling witnesses
and sharp repairs under standard Lean axioms:

1. **Algorithm 1 (`\label{alg:create_periodic}`, `main.tex:419-432`) loop-bound off-by-one queue
   underflow and premature closure**:
   For even `n = 2h` (`h ≥ 1`), the literal forward loop `for i ∈ {2, ..., n/2}` performs `h - 1`
   `Enqueue` operations into the FIFO queue `Q`, whereas the literal backward loop
   `for i ∈ {n/2 + 1, ..., n}` performs `h` `Dequeue` operations. Consequently:
   - After `h - 1` backward steps (at `i = 2h - 1`), the queue `Q` is already empty and
     `c_{2h - 1} = c_1`, closing the cycle prematurely at period `2h - 2`
     (`Papers.arxiv_2205_07850.literal_alg1_premature_closure`).
   - On the final iteration `i = 2h`, `Dequeue(Q)` underflows an empty queue
     (`Papers.arxiv_2205_07850.literal_alg1_queue_underflow`).
   - **Repair**: Shifting the split point by one (`h` forward enqueues for `i ∈ {2, ..., h + 1}`
     and `h - 1` backward FIFO dequeues for `i ∈ {h + 2, ..., 2h}`) eliminates queue underflow,
     leaves the closing transformation vector `t_{h-1}` in `Q` with `c_{2h} ⊕ t_{h-1} = c_1`, and
     produces the exact `2h`-element circular-hypervector sequence
     (`Papers.arxiv_2205_07850.alg1RunRepaired_eq_some`,
     `Papers.arxiv_2205_07850.circularHypervectors_wraparound`).

2. **Footnote 1 (`main.tex:439`) odd-cardinality endpoint index**:
   To generate `n` circular-hypervectors of odd cardinality from a `2n`-element set, Footnote 1
   writes `{c_1, c_3, c_5, ..., c_{2n}}`, where `2n` is even rather than the `n`-th odd index
   `2n - 1`. On `n = 3` (`2n = 6`), substituting `c_6` for `c_5` gives adjacent Hamming distances
   `w` and `3w` instead of uniform spacing `2w`
   (`Papers.arxiv_2205_07850.footnote1_literal_breaks_symmetry`). Keeping the `n` odd-indexed
   elements `{c_1, c_3, ..., c_{2n - 1}}` (0-based indices `2i` for `i : Fin n`,
   `oddCircularHypervectors`) yields an exact circle isometry with distance `2w * cycDist a b`
   (`Papers.arxiv_2205_07850.oddCircularHypervectors_hammingDist_eq`).

3. **Implicit flip-count parameter `m` in Algorithm 1 (`main.tex:423`)**:
   Line 423 flips `d / m` random bits of `t`, inheriting `m` from the level-hypervector discussion
   (`main.tex:390`) without listing `m` among Algorithm 1's inputs `(n, d)` (`main.tex:413`).
   The formalization makes the per-step flip weight explicit (`w` for disjoint block supports and
   `k` for independent uniform weight-`k` random draws in `weightKSphere d k`), covering both
   antipodal-orthogonal (`d = 2hw`) and antipodal-opposite (`d = hw`) instantiations.
