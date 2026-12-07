# Replay-Attack Resistant Message Authentication Scheme (TMAC and Unique Message Identifiers)

Lean 4 (`v4.36.0`) formalization of the constructions, stateful replay-prevention protocol,
game-based cryptographic security reductions, and birthday-attack feasibility analysis of
Boudhayan Gupta, *A replay-attack resistant message authentication scheme using time-based keying
hash functions and unique message identifiers* (`arXiv:1602.02148v1`).

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *A replay-attack resistant message authentication scheme using time-based keying hash functions and unique message identifiers*
- **Author(s)**: Boudhayan Gupta
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1602.02148v1 (`arXiv:1602.02148v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence

All declarations live inside `namespace Papers.arxiv_1602_02148` and are exported via
`Papers/arxiv_1602_02148.lean`.

| Source reference (`main.tex`) | Module | Formalized declarations |
| :--- | :--- | :--- |
| §1, §3.1 (`main.tex:37, 59-74`, Eq. `equ_hmac_a`) | `Defs.lean` | `ipadByte`, `opadByte`, `xorPadBlock`, `hmacKeyBlock`, `hmacBlock`, `hmac`, `hmac_eq_hmacBlock_of_length`, `hmac_append_zeros`, `verifyTag`, `verifyTagAt`, `plain_mac_replay_succeeds` |
| §3.2 (`main.tex:75-95`, Eqs. 2–3, `equ_totp_a`) | `Defs.lean` | `timeCounter`, `windowEnd`, `remainingValidity`, `timeCounter_eq_iff`, `remainingValidity_pos`, `remainingValidity_le`, `realTimeCounter`, `realRemainingValidity`, `realRemainingValidity_pos`, `realRemainingValidity_le`, `totpOfCounter`, `totp` |
| §4, §6.3 (`main.tex:98-112, 189-208`, Eqs. 4–7) | `Defs.lean` | `tmacOfCounter`, `tmac`, `tmacOfCounter_eq_nested_hmac`, `tmac_eq_nested_hmac`, `tmac_valid_within_window`, `unixEpoch`, `defaultTimeStep`, `totpSHA256`, `tmacSHA256`, `tmacSHA256Unix30`, `tmacSHA256_append_zeros`, `tmacSHA256Unix30_eq_of_same_window` |
| §5.2 (`main.tex:121-136`) | `ReplayProtocol.lean` | `SignedPacket`, `intermediateMac`, `schemeTag`, `signPacket`, `RecipientState`, `RecipientState.syncWindow`, `receive`, `receiveTrace`, `receive_signPacket_eq_true`, `receive_reuse_id_after_increment`, `rate_limit_same_window`, `rate_limit_from_init` |
| §5.1, §5.3 (`main.tex:118-120, 137-143`) | `ReplayProtocol.lean` | `replay_rejected_same_window`, `replay_rejected_after_trace_same_window`, `cross_window_replay_rejected_of_tag_ne`, `id_swap_replay_gives_fresh_tmac_forgery` |
| §5.4 (`main.tex:144-154`) | `ReplayProtocol.lean` | `receive_invalid_preserves_state`, `receiveTrace_invalid_preserves_state`, `receive_legitimate_after_invalid_injections`, `receive_interleaving_unique_accept`, `naiveReceive`, `naiveReceive_dos_attack`, `replay_protocol_nonvacuity_witness` |
| §5.3, §6.3 (`main.tex:138-142, 182-211`) | `Security.lean` | `tmacSingleKey`, `kdfDistinguisher`, `isQueryBounded_kdfDistinguisher`, `eval_idealExperiment_kdfDistinguisher`, `tmac_prf_advantage_le`, `tmacMultiWindowExperiment`, `multiWindowKdfDistinguisher`, `tmac_multiWindow_prf_advantage_le`, `macForgeExperiment`, `macStrongForgeExperiment`, `mac_eufCma_bound`, `tmac_eufCma_bound`, `tmac_sufCma_bound`, `crossWindowReplayExperiment`, `tmac_cross_window_replay_prob_le`, `security_nonvacuity_witness` |
| §6.2, §6.4 (`main.tex:176, 215-241`, Eqs. 8–11) | `BirthdayAnalysis.lean` | `pigeonhole_collision_exists`, `pigeonhole_collision_list`, `birthdayCollisionProb`, `birthdayCollisionProbFactorial`, `birthdayCollisionProbBits`, `birthdayCollisionProbRate`, `birthdayCollisionProb_eq_factorial`, `birthdayCollisionProb_eq_iid_not_injective`, `birthdayCollisionProbBits_eq_iid_not_injective`, `birthdayCollisionProbRate_eq` |
| §6.4 (`main.tex:245-278`, Eqs. `equ_hash_appx`, `equ_hash_time`) | `BirthdayAnalysis.lean` | `birthdayApproxPair`, `birthdayApproxSq`, `birthdayApproxPair_le_birthdayCollisionProb`, `birthdayCollisionProb_le_exp_double`, `birthdayCollisionProb_le_union_bound`, `birthdayApproxSq_sub_birthdayApproxPair_le`, `birthdayTrialsApprox`, `birthdayApproxSq_birthdayTrialsApprox`, `le_birthdayApproxSq_iff`, `le_birthdayCollisionProb_of_trials_ge`, `birthdayTrialsApprox_half`, `sqrt_two_mul_log_two_bounds`, `birthdayAttackTime`, `birthdayAttackTimeExact`, `mul_birthdayAttackTimeExact`, `birthdayAttackTime_lt_exact` |
| §6.5 (`main.tex:281-310`) | `BirthdayAnalysis.lean` | `sha1Bits`, `antMinerS5PlusHashrate`, `sha1_antminer_attack_time_seconds`, `sha1_antminer_attack_time_exact_seconds`, `sha1_antminer_attack_time_years`, `single_window_collision_prob_le`, `single_window_collision_prob_lt_half`, `sha1_antminer_30s_window_collision_lt` |

## Upstream Reuse

The formalization directly builds on canonical carriers and theorems from `CslibFrontier` and
`Mathlib`:

- **Primitives & byte encoding**: `Cslib.Crypto.Byte`, `Cslib.Crypto.FixedBytes`,
  `Cslib.Crypto.natToFixedBytesBE`, `Cslib.Crypto.HMAC.hmacSHA256`,
  `Cslib.Crypto.HMAC.hmacSHA256_append_zeros`.
- **PRF & forgery games**: `Cslib.Crypto.PRF.Adversary`, `Cslib.Crypto.PRF.realExperiment`,
  `Cslib.Crypto.PRF.idealExperiment`, `Cslib.Crypto.PRF.advantage`,
  `Cslib.Crypto.PRF.MultiKeyAdversary`, `Cslib.Crypto.PRF.multiKeyRealExperiment`,
  `Cslib.Crypto.PRF.multiKeyIdealExperiment`, `Cslib.Crypto.PRF.multiKeyAdvantage_le_sum`,
  `Cslib.Crypto.forgeExperiment`, `Cslib.Crypto.freshMessage`, `Cslib.Crypto.freshPair`,
  `Cslib.Crypto.forgeExperiment_freshPair_eq_freshMessage_of_unique`.
- **Collision & birthday bounds**: `Cslib.Crypto.collidingPairList?`,
  `Cslib.Crypto.isSome_collidingPairList?_of_two_pow_lt`,
  `Cslib.Probability.PMF.iid_uniformOfFintype_injective`,
  `Cslib.Probability.PMF.iid_not_injective_le_of_mass_le`, `Nat.descFactorial_div_pow_le_exp`,
  `Nat.exp_le_descFactorial_div_pow`, `Real.log_two_gt_d9`, `Real.log_two_lt_d9`.

## Modeling & Scope Notes

- **Discrete and continuous time-counter validity (`main.tex:83, 94`)**: The source defines the
  time counter by integer division `(t - T₀) / T_s` and observes that TOTP/TMAC validity is at
  least `0` and at most `T_s` time units. Both the discrete natural-number model (`timeCounter`,
  `remainingValidity`, assuming `0 < T_s` and `T₀ ≤ t`) and the continuous real-time model
  (`realTimeCounter`, `realRemainingValidity`, assuming `0 < T_s`) are formalized, showing that
  the remaining validity lies in `(0, T_s]` and that the derived key and TMAC remain constant on
  each half-open window `[T₀ + k T_s, T₀ + (k + 1) T_s)`.
- **Domain of the factorial birthday formula (`main.tex:227, 234, 240`)**: The factorial formula
  `1 - m! / ((m - k)! m^k)` applies for `k ≤ m`; in `BirthdayAnalysis.lean`,
  `birthdayCollisionProb m k := 1 - (m.descFactorial k : ℝ) / (m : ℝ) ^ k` agrees with the
  factorial form for `k ≤ m` (`birthdayCollisionProb_eq_factorial`) and equals `1` in the
  pigeonhole regime `k > m` (`birthdayCollisionProb_eq_one_of_lt`).
- **Cross-window replay validation (`main.tex:140`)**: The prose observes that once the time
  counter increments and the recipient flushes its identifier list, recomputing TMAC under the new
  counter yields a different tag so a replayed packet fails validation. On a finite tag space,
  distinct counters can in principle collide with negligible probability; we therefore formalize
  both the deterministic rejection theorem whenever the recomputed tag differs
  (`cross_window_replay_rejected_of_tag_ne`) and a concrete two-window PRF reduction
  (`tmac_cross_window_replay_prob_le`) bounding the cross-window tag-collision probability by
  `Adv^{PRF}_{F_in} + ∑_{j < 2} Adv^{PRF}_{F_out} + 1 / |Tag|`.
- **Year-length convention in Section 6.5 (`main.tex:300-302`)**: With `c = 160` and
  `d = 7722 × 10^9` hashes/s, the rounded attack time `T_{160}(d) = 1.1774 · 2^80 / (7722 × 10^9)`
  lies in `(184.329 × 10^9, 184.33 × 10^9)` seconds (`sha1_antminer_attack_time_seconds`). Using
  mean Gregorian (`365.2425 × 86400` s) and tropical (`365.2422 × 86400` s) years reproduces the
  reported `5841.16` years (`sha1_antminer_attack_time_years`).
- **Scope**: Background prose motivation and external literature citations to concrete hash
  standards (Sections 1, 2, 7, and cited CRYPTO/RFC security results) are non-theorem context;
  the paper's security claims in Sections 5.3 and 6.3 are formalized as exact concrete reductions
  parameterized by the underlying PRF/MAC primitives.
