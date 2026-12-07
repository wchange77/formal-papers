# Fast TetraBFT: Optimizing Latency Where It Matters

Lean 4 (`v4.36.0`) formalization of *"Fast TetraBFT: Optimizing Latency Where It Matters"* by Antonio J. Fernández-Pinto, Manuel Bravo, Gregory Chockler, and Alexey Gotsman (`arXiv:2606.03754`).

Every protocol definition, safety property, latency bound, equivalence theorem, and liveness theorem in the paper is proved unconditionally under standard Lean axioms, with zero `sorry`s, zero custom axioms, and concrete non-degenerate witnesses inhabiting all main hypotheses.

## Source & Attribution

- **Title**: *Fast TetraBFT: Optimizing Latency Where It Matters*
- **Author(s)**: Antonio J. Fernández-Pinto, Manuel Bravo, Gregory Chockler, Alexey Gotsman
- **Copyright**: Copyright © 2026 Antonio J. Fernández-Pinto, Manuel Bravo, Gregory Chockler, Alexey Gotsman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03754 (`arXiv:2606.03754`); arXiv:2606.03754
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Reused Upstream Declarations

This formalization builds directly on `Mathlib` and `CslibFrontier` (`Cslib.Distributed`):

- `Cslib.Distributed.AsyncByzantine.Envelope` (`CslibFrontier.Computability.Distributed.AsyncByzantine.Basic`) — authenticated network message envelopes `(src, dest, body)`.
- `Cslib.Distributed.ByzantineQuorum.thresholdQuorums` and `Cslib.Distributed.ByzantineQuorum.isThresholdDisseminationQuorumSystem_thresholdQuorums_sub` (`CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems`) — threshold quorum systems of size `n - f` under `n ≥ 3f + 1`.
- `Cslib.Distributed.rotatingCoordinator` and `Cslib.Distributed.exists_rotatingCoordinator_eq` (`CslibFrontier.Computability.Distributed.RoundRobin`) — round-robin leader schedule used to instantiate the non-degenerate execution witnesses.

## Formalized Results

All public declarations live under `namespace Papers.arxiv_2606_03754` and are re-exported by `Papers/arxiv_2606_03754.lean`.

| Paper claim (`main.tex`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Threshold quorum dissemination (`n ≥ 3f + 1`, §2 L222–245) | `thresholdQuorums_isDissemination`, `quorum_inter_correct`, `quorum_inter_f_add_one` | `TetraDefs.lean` |
| Bounded-memory unlock storage (§4.1 L421–436) | `TwoLatestVote2`, `TwoLatestVote2.hasValNe_insert_of_ne`, `TwoLatestVote2.hasValNe_insert_of_hasValNe`, `fast_unlockVote2_wellFormed`, `fast_unlockVote2_hasValNe_mono` | `TetraDefs.lean`, `View0Safety.lean` |
| Original TetraBFT Validity (§3 L249–398) | `tetra_validity` | `TetraBFTSafety.lean` |
| Original TetraBFT Agreement (§3 L249–398) | `tetra_agreement` | `TetraBFTSafety.lean` |
| Original TetraBFT Liveness (§3 L249–398) | `tetra_liveness` | `TetraBFTLiveness.lean` |
| Fast TetraBFT Validity (§2 L244, §5 L491) | `fast_validity` | `View0Safety.lean` |
| Good-case `3δ` decision latency (§1 L177–185, §4 L404–412) | `fast_good_case_latency` | `Liveness.lean` |
| Lemma 1 (`lem:locks-agree`, L495–507): locks agree | `locks_agree` | `View0Safety.lean` |
| Lemma 2 (`lem:view0-agree`, L509–519): view-0 decisions agree | `view0_agree` | `View0Safety.lean` |
| Lemma 3 (`lem:no-unlock`, L526–552): `f + 1` locks prevent unlocking | `no_unlock_of_locked_by_f_add_one` | `View0Safety.lean` |
| Lemma 4 (`lem:agree-tetra-wrapper`, L554–570): agreement between view 0 and higher views | `agree_view0_and_higher_view` | `View0Safety.lean` |
| Lemma 5 (`lem:equiv`, L648–666): equivalence with original TetraBFT (asynchronous & partially synchronous) | `equiv_tetra_async`, `equiv_tetra_partial_sync` | `Equiv.lean` |
| Lemma 6 (Appendix A, L669–674): agreement across higher views | `agree_higher_views` | `Equiv.lean` |
| Fast TetraBFT Agreement (§2 L245, §5 L572) | `fast_agreement` | `Equiv.lean` |
| Lemma 7 (`prop:live_tetra`, L677–683): liveness when eventually unlocked | `liveness_of_eventually_unlocked` | `Equiv.lean` |
| Theorem 1 (`thm:liveness`, L576–637): Fast TetraBFT Liveness | `fast_liveness` | `Liveness.lean` |

## Non-Degenerate Witnesses

`Witness.lean` constructs concrete, non-degenerate `n = 4`, `f = 1`, `F = {3}`, `V = Bool` partially synchronous timed executions (`gst = 0`, `δ = 1`, `Δ = 2`) with non-constant inputs and round-robin leader rotation (`Cslib.Distributed.rotatingCoordinator`):

- `exists_nontrivial_fast_good_case_exec`: correct initial leader `0 ∉ F`, `initVal 0 = true ≠ false = initVal 1`; all three correct processes lock `true`, decide `true` in view `0` at `t = 3 = 3δ`, and also decide `true` in view `1`.
- `exists_nontrivial_fast_unlocked_exec`: Byzantine initial leader `3 ∈ F`, `initVal 0 = false ≠ true = initVal 1`; all correct processes remain unlocked (`lock = none`) and decide `true` in view `1`.
- `exists_nontrivial_tetra_exec`: partially synchronous original TetraBFT execution derived via `equiv_tetra_partial_sync` in which all correct processes decide `true` in view `1`.

## Module Structure

- `Papers/arxiv_2606_03754.lean` — root export module re-exporting all submodules.
- `Papers/arxiv_2606_03754/TetraDefs.lean` — quorum helpers, §4.1 bounded-memory `TwoLatestVote2`, Figures 1–2 original TetraBFT state, predicates, transitions, and asynchronous/partially synchronous execution structures.
- `Papers/arxiv_2606_03754/Defs.lean` — Figures 1–3 Fast TetraBFT view-0 and wrapper state, predicates, transitions, and asynchronous/partially synchronous execution structures.
- `Papers/arxiv_2606_03754/TetraBFTSafety.lean` — validity and agreement proofs for original TetraBFT.
- `Papers/arxiv_2606_03754/TetraBFTLiveness.lean` — liveness proof for original TetraBFT under partial synchrony and synchronized views.
- `Papers/arxiv_2606_03754/View0Safety.lean` — Fast TetraBFT validity, bounded-memory unlock invariants, and Lemmas 1–4.
- `Papers/arxiv_2606_03754/EquivCore.lean`, `EquivSteps.lean`, `Equiv.lean` — block-flattened trace translation lifting Fast TetraBFT executions to original TetraBFT executions (Lemma 5), Lemma 6, full Agreement, and Lemma 7.
- `Papers/arxiv_2606_03754/Liveness.lean` — good-case `3δ` latency bound and Theorem 1 (full Fast TetraBFT liveness).
- `Papers/arxiv_2606_03754/WitnessBase.lean`, `WitnessCore.lean`, `WitnessBuilder.lean`, `Witness.lean` — periodic view-block specification, execution builder, and concrete `n = 4, f = 1` non-degenerate witnesses.

## Modeling Notes

- **Operational timed traces**: Protocols from Figures 1–3 are modeled as discrete timed event traces (`states`, `events`, `times : ℕ → ℝ`) with authenticated Byzantine channels (`auth_view0`, `auth_tetra`), prompt local transitions, and partial synchrony (`gst`, `δ`, `Δ`, `view_sync`).
- **Bounded-memory unlock tracking (§4.1)**: Each process stores at most two `vote2` entries per sender with distinct values and highest views (`TwoLatestVote2`), matching Section 4.1 (`main.tex:421–436`). `fast_unlockVote2_hasValNe_mono` proves that once any `vote2` with value distinct from a lock `l` is recorded from a sender, the two-entry buffer permanently retains an entry with value distinct from `l`.
- **View-1 safety in Theorem 1**: In the informal proof of Theorem 1 (`main.tex:635`), the closing sentence refers to `safe_val_leader(l)` where follower voting invokes `safe_val_follower(l)`; the theorem itself holds faithfully and is proved directly via `fastSafeValFollower` in `fast_liveness`.
