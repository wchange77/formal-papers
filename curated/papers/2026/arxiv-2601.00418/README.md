# Formalization of `arXiv:2601.00418` (CPPDD)

Lean 4 formalization of the Consensus-Based Privacy-Preserving Data Distribution (CPPDD) protocol
from Prajwal Panth and Sahaj Raj Malla, *"Secure, Verifiable, and Scalable Multi-Client Data
Sharing via Consensus-Based Privacy-Preserving Data Distribution"* (`arXiv:2601.00418v1`).

## Source & Attribution

- **Title**: *Secure, Verifiable, and Scalable Multi-Client Data Sharing via Consensus-Based Privacy-Preserving Data Distribution*
- **Author(s)**: Prajwal Panth, Sahaj Raj Malla
- **Copyright**: Copyright © 2026 Prajwal Panth, Sahaj Raj Malla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00418v1 (`arXiv:2601.00418v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

All definitions and theorems live in `namespace Papers.arxiv_2601_00418` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

- **Protocol definitions & Algorithms 1–2** (`Defs.lean`): full algebraic model over `𝔽_p = ZMod p`
  (`Fact p.Prime`), operation codes `{+, -, ×, ÷}`, invertibility predicates, per-client affine
  obfuscation `O_i = λ_i · D_i + r_i`, Algorithm 1 consensus locking and step checksums `σ_S`,
  Algorithm 2 forward decryption and final ratios `σ_D`, retry-bound validation (`τ`), sequential
  execution with atomic abort, and the Section 5 overflow condition.
- **Theorem 1 (Correctness)** (`Correctness.lean`): proved under the sharp clarified hypotheses
  of invertible consensus keys (`ConsensusKeysInvertible`) and non-vanishing aggregate coordinates
  (`∀ d, ∑_i O_{i,d} ≠ 0`), paired with compiling counterexamples showing both hypotheses are
  necessary over `𝔽_p`, honest sequential execution, and a non-degenerate witness exercising all
  four operation codes.
- **Theorem 2 (CDIF Integrity and Fairness)** (`CDIF.lean`): the literal claim of Theorem 2 is
  formally refuted under all standing hypotheses (see `## Refuted Key Results` and
  `## Formalization Notes` below). Alongside the refutations and a standing-hypothesis non-vacuity
  witness, `CDIF.lean` proves the sound algebraic propagation step, atomic abort propagation, and
  repaired detection guarantees (including exact `1 - 2^(-κ)` random-oracle detection when hashing
  the full state vector or in the scalar `D = 1` case).
- **Theorem 3 (IND-CPA Semantic Security)** (`IndCPA.lean`): proved in both information-theoretic
  form for freshly sampled uniform affine keys (exact advantage `0` against all randomized
  two-stage adversaries, plus Shannon perfect secrecy via
  `Cslib.Crypto.Protocols.PerfectSecrecy` and uniformity of `L^(0)` and `L_C`) and exact 1-query
  PRF-reduction form for arbitrary finite keyed function families `F` via `Cslib.Crypto.PRF` and
  `Cslib.Crypto.Game.Indistinguishable`, together with a 3-query distinguisher clarifying Section
  5.1's affine-PRF remark.
- **Section 5.5 Complexity Analysis** (`Complexity.lean`): exact operation, storage, and bit
  communication counts and `Asymptotics.IsBigO` bounds (`O(N · D)`, `O(D)`, `O(N · D · log p)`),
  plus the exact quadratic count `N(N + 1)/2 · D` for Algorithm 2's from-`L_C` loop.
- **Out of scope**: Sections 6–8 (empirical MNIST benchmarks, comparison tables, application case
  studies, and future work) contain no formal theorems.

## Refuted Key Results

- **Theorem 2 (CDIF Integrity and Fairness, `main.tex:388-407`, `arXiv:2601.00418v1`)** — disproved under all standing hypotheses by `Papers.arxiv_2601_00418.cdif_refutation_zero_sum_evasion` (zero-sum vector evasion for any `D ≥ 2` and any hash `H`, yielding `0%` detection at `C_{j+1}`), `Papers.arxiv_2601_00418.cdif_refutation_full_chain_evasion` (full-chain silent corruption by `f = 1` corrupted client releasing `L₀ + e ≠ L₀` without abort), `Papers.arxiv_2601_00418.cdif_refutation_random_oracle_prob_zero` (detection probability `0 < 1 - 2^(-κ)` even under a uniform random `κ`-bit hash for `D ≥ 2`), `Papers.arxiv_2601_00418.cdif_refutation_last_client` (last client `C_{N-1}` learns `L₀` and withholds with no subsequent honest client, even for `D = 1`), and `Papers.arxiv_2601_00418.cdif_refutation_colluding_cancellation` (`f = 2` colluding clients cancel deviations so execution succeeds, falsifying the literal biconditional even for `D = 1` and injective `H`), paired with standing-hypothesis non-vacuity witness `Papers.arxiv_2601_00418.cdif_standing_hypotheses_nonvacuity` (see `## Formalization Notes`, Note 2).

Downstream results not formalized (depend on refuted Theorem 2): None — no subsequent theorem in `main.tex` depends on Theorem 2.

## Formalization Notes

1. **Theorem 1 (`main.tex:159, 218, 275, 344-382`, `arXiv:2601.00418v1`) — Clarified key
   invertibility and non-vanishing aggregate hypotheses**:
   - Sections 3.3 and 4.1.2 (`main.tex:159, 218`) specify consensus keys `K_c ⊂ 𝔽_p^D` uniformly at
     random while allowing `θ_i ∈ {+, -, ×, ÷}`. When `θ_i ∈ {×, ÷}` and some coordinate satisfies
     `k_{c,i,d} = 0`, multiplication by `0` collapses `𝔽_p` to `{0}` and has no inverse on `𝔽_p`,
     so Items 1 and 3 fail (`Papers.arxiv_2601_00418.correctness_fails_zero_mul_key`). Adding the
     sharp hypothesis `ConsensusKeysInvertible θ kc` (`(θ i = .mul ∨ θ i = .div) → kc i d ≠ 0`)
     restores Items 1 and 3 verbatim (`correctness_aggregate_recovery`,
     `correctness_step_checksums`).
   - Item 4 (`main.tex:275, 351`) defines `σ_{D,d} = (∑_i O_{i,d}) / L^(N)_d` and claims
     `σ_{D,d} = 1` and `∑_d σ_{D,d} = D`. Over `𝔽_p`, even when all payloads are nonzero and the
     overflow bound `p > max_i |D_i| + N · max_i |r_i|` holds, the obfuscated sum `∑_i O_{i,d}` can
     vanish modulo `p` so `L^(N)_d = 0` is not a unit in `𝔽_p`
     (`Papers.arxiv_2601_00418.dataChecksum_fails_zero_aggregate`). Adding the non-vanishing
     hypothesis `∀ d, initialAggregate (obfuscateAll keys data) d ≠ 0` gives `∀ d, σ_{D,d} = 1` and
     `∑_d σ_{D,d} = (D : ZMod p)` (`correctness_data_checksums`), whose canonical representative
     equals `D` when `D < p` (`correctness_data_checksums_val`).

2. **Theorem 2 (`main.tex:388-407`, `arXiv:2601.00418v1`) — Structural limitations of scalar-sum
   step checksums, last-mover corruption, and colluding cancellation**:
   - In Sections 3.3, 4.1.4, 5.1, and Algorithms 1–2 (`main.tex:163, 234-236, 253, 296, 331`), the
     step checksum hashes only the scalar coordinate sum `σ_{S,j} = H(∑_{d=1}^D L^(j)_d) ∈ {0,1}^κ`.
     For any vector dimension `D ≥ 2`, the coordinate-sum map `𝔽_p^D → 𝔽_p` has a `(D - 1)`-
     dimensional kernel; a single corrupted client `C_j` can shift its broadcast by a
     key-compensated zero-sum vector (`compensatedPerturb`), producing `L'_{j+1} ≠ L*_{j+1}` with
     identical coordinate sum and therefore identical `σ_{S,j+1}` for *every* hash function `H`
     (even injective or uniformly random; `cdif_refutation_zero_sum_evasion`,
     `cdif_refutation_full_chain_evasion`, `cdif_refutation_random_oracle_prob_zero`).
   - Even when `D = 1`, two additional gaps arise: (a) if the last client `C_{N-1}` is corrupted,
     there is no subsequent client `C_N` to detect withholding after `C_{N-1}` learns `L₀`
     (`cdif_refutation_last_client`, noted qualitatively as a future-work limitation in
     `main.tex:691`), and (b) when `f ≥ 2` and `N ≥ 3`, two corrupted clients can deviate and
     cancel each other's deviation so the protocol still succeeds
     (`cdif_refutation_colluding_cancellation`), falsifying the literal biconditional. Joint
     inhabitation of all standing hypotheses together with silent full-chain corruption is
     witnessed unconditionally by
     `Papers.arxiv_2601_00418.cdif_standing_hypotheses_nonvacuity`.
   - Repaired positive guarantees: the algebraic propagation step `L' ≠ L*_j → L'_{j+1} ≠ L*_{j+1}`
     holds for all invertible layers (`step_deviation_propagates`), atomic abort propagation holds
     (`cdif_atomic_abort_propagation`), and if the protocol hashes the full state vector
     `H_vec : 𝔽_p^D → BitVec κ` (which coincides with `σ_S` when `D = 1`), any undetected deviation
     at honest `C_{j+1}` (`j + 1 < N`) yields an explicit hash collision
     (`cdif_repaired_collision_of_undetected`) and is detected with exact probability `1 - 2^(-κ)`
     under a uniformly random `κ`-bit hash
     (`cdif_repaired_full_vector_random_oracle_detection`, `cdif_scalar_random_oracle_detection`).

3. **Section 5.1 PRF Preliminary (`main.tex:327`, `arXiv:2601.00418v1`) — Single-query vs.
   multi-query PRF behavior of affine masking**:
   - Section 5.1 (`main.tex:327`) states that `F_{(λ, r)}(x) = λ · x + r` is a secure PRF family.
     With 3 queries (`0, 1, 2`), an explicit distinguisher achieves exact advantage
     `1 - p^(-D) ≥ 2/3` for every prime `p ≥ 3` and `D ≥ 1`
     (`Papers.arxiv_2601_00418.affine_not_multiquery_prf_three_queries`).
   - However, Theorem 3's single-session IND-CPA game queries the honest client's fresh key pair
     `(λ_k, r_k)` only once, on which affine masking is information-theoretically uniform and
     perfectly secret (`obfuscate_dist_eq_uniform`, `affineObfEncScheme_perfectlySecret`,
     `affine_one_query_indcpa_prf_advantage_zero`, `theorem_indcpa_affine`), and the proof's PRF
     reduction transfers verbatim to any general secure PRF family `F`
     (`theorem_indcpa_prf_reduction`, `theorem_indcpa_of_secure_prf`).

4. **Algorithm 2 vs. Section 5.5 Complexity (`main.tex:291-295, 440`, `arXiv:2601.00418v1`)**:
   - Under the sequential relay model of Section 4.2.1 and Section 5.5 (`main.tex:270, 440`), each
     client applies one consensus layer to the relayed state `L^(i-1)`, yielding `O(D)` per client
     and `O(N · D)` total field operations (`clientRelayFieldOps_isBigO`,
     `totalRelayFieldOps_isBigO`). By contrast, the literal loop in Algorithm 2 (`main.tex:291-295`),
     where client `i` restarts from `L_C` and re-applies `j = 1, ..., i`, performs
     `N(N + 1)/2 · D` total decryption operations (`algorithm2FromLCDecryptOps_eq`).

## Module Structure & Source Correspondence

| Source item (`main.tex`) | Lean module | Main declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| §3–4, Eq. (1), Algorithms 1–2 (`L126-338`) | `Defs.lean` | `OpCode`, `applyOp`, `applyInvOp`, `ObfKey`, `obfuscate`, `deobfuscate`, `encryptState`, `decryptState`, `coordStepChecksums`, `dataChecksum`, `runProtocol`, `OverflowCondition` | Faithful |
| Theorem 1 (`L344-382`) | `Correctness.lean` | `theorem_correctness`, `correctness_aggregate_recovery`, `correctness_deobfuscation`, `correctness_step_checksums`, `correctness_data_checksums`, `honest_protocol_succeeds`, `correctness_fails_zero_mul_key`, `dataChecksum_fails_zero_aggregate`, `correctness_nonvacuity` | Clarified & proved |
| Theorem 2 (`L388-407`) | `CDIF.lean` | `cdif_refutation_zero_sum_evasion`, `cdif_refutation_full_chain_evasion`, `cdif_refutation_random_oracle_prob_zero`, `cdif_refutation_last_client`, `cdif_refutation_colluding_cancellation`, `cdif_standing_hypotheses_nonvacuity`, `step_deviation_propagates`, `cdif_atomic_abort_propagation`, `cdif_repaired_collision_of_undetected`, `cdif_repaired_full_vector_random_oracle_detection`, `cdif_scalar_random_oracle_detection` | Refuted + repaired positive theorems |
| Theorem 3 (`L409-436`) & §5.1 (`L327`) | `IndCPA.lean` | `obfuscate_dist_eq_uniform`, `affineObfEncScheme_perfectlySecret`, `initialAggregate_dist_eq_uniform`, `consensusLocked_dist_eq_uniform`, `theorem_indcpa_affine`, `theorem_indcpa_affine_asymptotic`, `theorem_indcpa_prf_reduction`, `theorem_indcpa_of_secure_prf`, `affine_not_multiquery_prf_three_queries`, `indcpa_nonvacuity` | Faithful / Generalizes (+ §5.1 note) |
| §5.5 Complexity Analysis (`L438-444`) | `Complexity.lean` | `coordinatorFieldOps_isBigO`, `clientRelayFieldOps_isBigO`, `totalRelayFieldOps_isBigO`, `clientStorageFieldElements_isBigO`, `communicationBits_isBigO`, `algorithm2FromLCDecryptOps_eq` | Faithful |

## Upstream Declarations Reused

- **`Mathlib`**: `ZMod`, `Field (ZMod p)`, `Equiv.Perm`, `Asymptotics.IsBigO`, `Real.log`,
  `Nat.log`, `PMF`.
- **`Cslib`**: `Cslib.Crypto.Negligible`, `Cslib.Crypto.negligible_zero`,
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `EncScheme.PerfectlySecret`,
  `EncScheme.CiphertextIndist`, `Cslib.Probability.PMF.uniformOfFintype`,
  `PMF.uniformOfFintype_map_equiv`, `PMF.uniformOfFintype_prod`.
- **`CslibFrontier`**: `Cslib.Crypto.Game`, `Game.succProbability`, `Game.guessingAdvantage`,
  `Game.Indistinguishable`, `Game.uniform_bool_bind_map_beq_const`, `Cslib.Crypto.PRF.Adversary`,
  `PRF.realExperiment`, `PRF.idealExperiment`, `PRF.advantage`,
  `PRF.eval_idealExperiment_eq_runWith_memoize`, `Cslib.ProbComp`, `Cslib.ProbOracleComp`,
  `Cslib.memoize`.
