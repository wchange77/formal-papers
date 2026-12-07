# Fault-tolerant Consensus in Anonymous Dynamic Network (`arXiv:2405.03017`)

Lean 4 formalization of Qinzi Zhang and Lewis Tseng, *Fault-tolerant Consensus in Anonymous Dynamic Network* (`arXiv:2405.03017`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fault-tolerant Consensus in Anonymous Dynamic Network*
- **Author(s)**: Qinzi Zhang, Lewis Tseng
- **Copyright**: Copyright © 2024 Qinzi Zhang, Lewis Tseng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.03017 (`arXiv:2405.03017`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

All sound definitions, algorithms, lemmas, claims, remarks, theorems, and corollaries of `arXiv:2405.03017` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2405_03017`:

- **Section 2 (Model & Definitions 1–3, Example)** and **Section 4–5 Multiset Definitions (Definitions 4–11)** are formalized in `Papers/arxiv_2405_03017/Model.lean`, `DAC.lean`, and `DBAC.lean`, reusing the trimmed-midpoint operator and list-sorting API from `CslibFrontier.Computability.Distributed.ApproxAgreement.TrimmedMidpoint`.
- **Three repairable source discrepancies** (termination of DAC/DBAC under literal Definition 1, round-atomic quorum exit in Algorithm 2's port loop for Lemma 5, and the initial pivot `w_{2f+1}^p` in Lemma 6 for `n ≥ 5f + 3`) are accompanied by compiling counterexamples under the literal statements together with sharp repaired proofs that recover Theorems 3, 4, and 7 (see [Formalization Notes](#formalization-notes)).
- **One key impossibility claim — Theorem 10, Part 2** (`main.tex:946-948, 1013`, asserting impossibility of Byzantine approximate consensus for `n ≤ 5f` under `(T', n - 1)`-dynaDegree) — **does not hold in the paper's model** and is formally refuted by an explicit strictly anonymous deterministic broadcast protocol solving Byzantine `ε`-approximate consensus for all `n ≥ 3f + 1` (see [Refuted Key Results](#refuted-key-results)).

## Refuted Key Results

- **Theorem 10, Part 2** (`main.tex:946-948, 1013`, `arXiv:2405.03017`; also summarized in Abstract `main.tex:97` and Introduction `main.tex:170`): claims that for `n ≤ 5f` (typeset as `$n \ge 5f$` at `main.tex:947`), deterministic Byzantine `ε`-approximate consensus is impossible in the anonymous dynamic network under `(T', n - 1)`-dynaDegree for some finite `T' ≥ 1`. Formally refuted under standard Lean axioms by the general solvability theorem `Papers.arxiv_2405_03017.byz_approx_solvable_of_gt_three_f` (via the strictly anonymous deterministic broadcast protocol `Papers.arxiv_2405_03017.anonApproxProtocol`, with message size independent of `n`, solving `SolvesByzApproxConsensus` under literal `(T, n - 1)`-dynaDegree for every `n ≥ 3f + 1`, `ε > 0`, static port numbering `P`, and unknown finite `T ≥ 1`), the explicit disproofs `Papers.arxiv_2405_03017.theorem10_part2_refutation_n4_f1` (`n = 4 < 5f`, `f = 1`) and `Papers.arxiv_2405_03017.theorem10_part2_refutation_n5_f1` (`n = 5 = 5f`, `f = 1`), and the joint non-vacuity witness `Papers.arxiv_2405_03017.byz_refutation_nonvacuity_witness`.

Downstream results not formalized (depend on refuted Theorem 10, Part 2): None.

## Modules & Formalized Results

Note on LaTeX numbering in `main.tex`: the environments `theorem`, `lemma`, and `claim` share one counter (`\newtheorem{lemma}[theorem]{Lemma}`, `\newtheorem{claim}[theorem]{Claim}`), while `definition`, `corollary`, `remark`, and `algorithm` have independent counters. All labels below follow the compiled numbering of `main.tex`.

| Source Item (`main.tex`) | Module | Lean Declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Definition 1 (`def:ddegree`, `L236-245`) | `Model.lean` | `DynamicGraph`, `SatisfiesDynaDegree`, `SatisfiesDynaDegreeStrict`, `SatisfiesFaultFreeDynaDegree` | Formalized |
| Example / Figure 1 (`L248-249`) | `Model.lean` | `exampleGraph`, `exampleGraph_satisfies_dynaDegree_2_1`, `exampleGraph_not_satisfies_dynaDegree_1_1` | Formalized |
| Definition 2 (Exact consensus, `L273-282`) | `Model.lean` | `SolvesBinaryExactConsensus` | Formalized |
| Definition 3 (Approx. consensus, `L285-298`) | `Model.lean` | `SolvesCrashApproxConsensus`, `SolvesCrashApproxConsensusFF`, `SolvesByzApproxConsensus`, `SolvesByzApproxConsensusFF` | Formalized |
| Definitions 4 & 7 (`L440-442`, `L460-469`) | `Model.lean` | `mInterval`, `mMin`, `mMax`, `mRange`, `HasConvergenceRate`, `mRange_le_pow_mul_of_hasConvergenceRate`, `mSort` | Formalized |
| Algorithm 1 (`alg:DAC`, `L332-398`) | `DAC.lean` | `DACMsg`, `DACState`, `dacPend`, `dacUpdate`, `dacProtocol`, `dacSync` | Formalized |
| Definitions 5–6 (`def:ACR-Vp`, `def:ACR-vp-skip`, `L444-453`) | `DAC.lean` | `dacPhaseNodes`, `not_mem_dacPhaseNodes_of_crash_before`, `dacEntryStep`, `dacPhaseVal`, `dacPhaseMultiset` | Formalized |
| DAC Termination (`L434`) | `DAC.lean` | `dac_termination`, `dac_phase_progress`, `dac_termination_counterexample_literal_dynaDegree` | Repaired (Note 1) |
| DAC Validity (`L428-432`) | `DAC.lean` | `dac_validity` | Formalized |
| Claim 2 (`claim:AC-trim`, `L564-575`) | `DAC.lean` | `dac_phase_advance_mem_Icc` | Formalized |
| Lemma 1 (`eq:SmallAC-lem`, `L478-485`) | `DAC.lean` | `dac_phase_subset_Icc` | Formalized |
| Remark 1 (`L582-591`) | `DAC.lean` | `dac_convergence_rate_half` | Formalized |
| Theorem 3 (`thm:DAC-converge`, `L595-602`) | `DAC.lean` | `dac_eps_agreement`, `dac_solvesCrashApproxConsensusFF`, `dac_nonvacuity_witness` | Repaired (Note 1) |
| Algorithm 2 (`alg:BACR`, `L490-562`) | `DBAC.lean` | `DBACMsg`, `DBACState`, `dbacQuorum`, `dbacPend`, `dbacUpdate`, `dbacProtocol`, `dbacSync`, `dbac_low_high_midpoint_eq_midTrim` | Formalized |
| Theorem 4 (`thm:smallbac-termination`, `L626-633`) | `DBAC.lean`, `DBACCounterexamples.lean` | `dbac_termination`, `dbac_phase_progress`, `dbac_termination_counterexample_literal_dynaDegree` | Repaired (Note 1) |
| Definitions 8–10 (`def:k_t`, `L645-662`) | `DBAC.lean` | `dbacEntryRound`, `dbacPhaseVal`, `dbacNodesAt`, `dbacCount`, `dbacMultisetAt`, `dbacPhaseMultiset` | Formalized |
| Remark 2 (`rmk:bac`, `L665-681`) | `DBAC.lean` | `dbac_remark_properties` | Formalized |
| Lemma 5 (`lem:BACR-weak-validity`, `L688-724`) | `DBAC.lean`, `DBACCounterexamples.lean` | `dbac_weak_validity`, `dbac_validity`, `dbac_lemma5_counterexample_non_atomic_loop` | Repaired (Note 1) |
| Definition 11 & Lemma 6 (`lem:BACR-agreement`, `L742-772`) | `DBAC.lean`, `DBACCounterexamples.lean` | `dbacSeqA`, `dbacSeqB`, `dbac_agreement_bounds`, `dbac_lemma6_counterexample_literal_pivot` | Repaired (Note 2) |
| Theorem 7 (`L861-880`) | `DBAC.lean` | `dbac_convergence_rate`, `dbac_eps_agreement`, `dbac_solvesByzApproxConsensusFF`, `dbac_nonvacuity_witness` | Repaired (Notes 1–2) |
| Theorem 8 (`L890-892`, Gafni–Losa 2023) | `Impossibility.lean` | `AtMostOneDrop`, `atMostOneDrop_iff_dynaDegree`, `gafni_losa_exact_consensus_impossibility` | Formalized |
| Corollary 1 (`L896-898`) | `Impossibility.lean` | `exact_consensus_impossibility_dynaDegree` | Formalized |
| Theorem 9 (`L905-936`) | `Impossibility.lean` | `crash_approx_impossibility_degree`, `crash_approx_impossibility_nodes`, `crash_approx_impossibility_nodes_ff` | Formalized |
| Theorem 10, Part 1 (`L951-1011`) | `Impossibility.lean` | `byz_approx_impossibility_degree` | Formalized |
| Classic `n ≥ 3f + 1` bound (footnote `L951`) | `Impossibility.lean` | `byz_approx_impossibility_three_f` | Formalized |
| Theorem 10, Part 2 (`L946-948, 1013`) | `ByzantineRefutation.lean` | `anonApproxProtocol`, `byz_approx_solvable_of_gt_three_f`, `theorem10_part2_refutation_n4_f1`, `theorem10_part2_refutation_n5_f1`, `byz_refutation_nonvacuity_witness` | Refuted (Note 3) |

### Upstream Declarations Reused

From `CslibFrontier.Computability.Distributed.ApproxAgreement.TrimmedMidpoint` (`namespace Cslib.Distributed.ApproxAgreement`):

- `sortLE` (insertion sort used to define `mSort`)
- `trimmed`, `midTrim`, `multisetMidTrim`, `midTrim_eq_endpoints`, `multisetMidTrim_map_mem_Icc` (used directly in Algorithm 2 `dbacUpdate`, proven equivalent to `(low + high) / 2` in `dbac_low_high_midpoint_eq_midTrim`, and linked to order statistics of `mSort` in `multisetMidTrim_eq_mSort_endpoints`).

## Formalization Notes

1. **Fault-free incoming neighbors in Definition 1 (`def:ddegree`, `main.tex:236-245`, `arXiv:2405.03017`) and pseudocode details of Algorithms 1–2**:
   - The remark following Definition 1 (`main.tex:245`) states that the `D` incoming neighbors guaranteed by `(T, D)`-dynaDegree need not be fault-free. Under that literal reading, both DAC termination (`main.tex:434`) and DBAC Theorem 4 (`thm:smallbac-termination`, `main.tex:626-633`) can stall:
     - For DAC (`n = 3, f = 1, T = 1`, `D = ⌊3/2⌋ = 1`), if the single crashed node `2` crashes immediately while each alive node's sole incoming link comes from `2`, literal `(1, 1)`-dynaDegree holds yet neither alive node ever receives a phase-0 message from the other, so DAC stays in phase `0` forever (`Papers.arxiv_2405_03017.dac_termination_counterexample_literal_dynaDegree`).
     - For DBAC (`n = 6, f = 1, T = 1`, `D = ⌊(6 + 3)/2⌋ = 4`), if each fault-free node's 4 incoming links come from the Byzantine node `5` and 3 of the 4 other fault-free nodes, literal `(1, 4)`-dynaDegree holds; if the Byzantine node sends phase `0` forever, all fault-free nodes reach phase `1` in round `1` and then stall at phase `1` forever because each fault-free node only sees `4 < 5 = ⌊(6 + 3)/2⌋ + 1` phase-1 messages (`Papers.arxiv_2405_03017.dbac_termination_counterexample_literal_dynaDegree`).
   - Notably, the proof of Theorem 4 at `main.tex:632` itself invokes `⌊(n + 3f)/2⌋` *fault-free* incoming neighbors per `T` rounds. Formalizing this condition as `SatisfiesFaultFreeDynaDegree` (requiring at least `D` distinct *fault-free* incoming neighbors per `T`-round window, matching `main.tex:632`) yields complete proofs of termination and full consensus correctness for both algorithms (`Papers.arxiv_2405_03017.dac_solvesCrashApproxConsensusFF` and `Papers.arxiv_2405_03017.dbac_solvesByzApproxConsensusFF`). Note also that the `n ≥ 2f + 1` crash-impossibility proof (Theorem 9, Part 2) holds under both literal and fault-free dynaDegree (`crash_approx_impossibility_nodes` and `crash_approx_impossibility_nodes_ff`).
   - Crash-freeze semantics (`Model.lean` `SyncProtocol.crashState`, `DAC.lean` `dacAt` / `dacPhaseNodes`): once a faulty node crashes at round `tc` (`¬ C.aliveAt t u` for `t ≥ tc`), both `crashState` and `dacAt` freeze its local state (in addition to halting transmissions after round `tc`), ensuring nodes that crash before reaching phase `p` cannot advance post-crash and are excluded from `V^{(p)}` (`dacPhaseNodes p`, matching Definition 5 `def:ACR-Vp` at `main.tex:444-448`, proved in `not_mem_dacPhaseNodes_of_crash_before`).
   - Four minor pseudocode slips in Algorithms 1–2 are resolved cleanly in the Lean formalization:
     - **Termination guard (`main.tex:374, 530`)**: `p_i = p_end` is formalized as `pEnd ≤ phase` in `dacReset`/`dbacReset` so nodes jumping or advancing to/past `pEnd` always record an irrevocable output.
     - **Self-inclusion in DBAC (`main.tex:505, 539`)**: `R_{i,low}, R_{i,high} ← {}` omits the node's own state `v_i` (contrary to `R_i[i] ← 1` at `main.tex:503, 538` and the prose at `main.tex:614`).
     - **`Store` capacity bound (`main.tex:544, 552`)**: `|R_{i,low}| ≤ f + 1` and `|R_{i,high}| ≤ f + 1` should be `< f + 1` so each multiset retains `f + 1` extreme values (`main.tex:614`), verified in `dbac_low_high_midpoint_eq_midTrim`.
     - **Round-atomic quorum exit in Algorithm 2 (`main.tex:515-527`)**: lines `515`–`525` carry labels `line:BACR-atomic1`–`line:BACR-atomic2` (cited in Theorem 4 at `main.tex:632`), and Lemma 5 (`main.tex:707, 713`) assumes at most one phase advance per round, yet the pseudocode omits an explicit exit from the per-round `For` loop upon reaching quorum. Executing the port loop literally without breaking on quorum lets a node advance two phases in round `1` and falsifies Lemma 5's step inclusion `interval(V_{t+1}^{(p+1)}) ⊆ interval(V_t^{(p)})` (`eq:claim-bac-validity`, `main.tex:707`) at `n = 6, f = 1` under fault-free `(2, 4)`-dynaDegree (`Papers.arxiv_2405_03017.dbac_lemma5_counterexample_non_atomic_loop`). `dbacStepAcc` implements the intended round-atomic loop exit on quorum.

2. **Initial pivot `w_{2f+1}^p` in Definition 11 and Lemma 6 (`lem:BACR-agreement`, `main.tex:742-772`, `arXiv:2405.03017`)**:
   - Definition 11 sets `a_0^p = A_0^p = w_{2f+1}^p`, and Lemma 6 asserts `v_k^{p+1} ∈ [a_k^p, A_k^p]` for all `n ≥ 5f + 1`. When `n ≥ 5f + 3`, however, the first node to advance to phase `p + 1` can discard the smallest `f` values and receive values strictly above `w_{2f+1}^p`: at `n = 8, f = 1` (under fault-free `(2, 5)`-dynaDegree) with fault-free initial values `(0, 0, 0, 1, 1, 1, 1)`, the literal pivot is `w_3^0 = 0`, giving `A_1^0 = (0 + 1)/2 = 1/2`, whereas the first fault-free nodes advancing to phase `1` compute trimmed midpoint `1 > 1/2` (`Papers.arxiv_2405_03017.dbac_lemma6_counterexample_literal_pivot`).
   - The proof of Lemma 6 (`main.tex:820-858`) relies on `|V_1| + |V_2|` and `|V_2| + |V_3|` both being sufficiently large relative to the quorum size `⌊(n + 3f)/2⌋ + 1`. Choosing the median-aligned initial pivot `w_{⌊(n - f)/2⌋ + 1}^p` (0-based index `(n - f) / 2`, which coincides with `w_{2f+1}^p` when `n = 5f + 1`) makes both base-case and inductive inequalities hold uniformly for all `n ≥ 5f + 1` (`Papers.arxiv_2405_03017.dbac_agreement_bounds`), preserving the closed form `A_h^p - a_h^p = (1 - 2^{-h}) · range(V^{(p)})` and recovering Theorem 7 (`1 - 2^{-n}` convergence rate) verbatim.

3. **Theorem 10, Part 2 (`main.tex:946-948, 1013`, `arXiv:2405.03017`) — `n ≤ 5f` under `(T', n - 1)`-dynaDegree**:
   - The second part of Theorem 10 (typeset as `$n \ge 5f$` at `main.tex:947`, intended as `$n > 5f$` per Abstract `main.tex:97`, Introduction `main.tex:170`, and `main.tex:1013`) asserts that there exists a finite `T'` such that deterministic Byzantine approximate consensus is impossible with `n ≤ 5f` and `(T', n - 1)`-dynaDegree, omitting the proof for lack of space and claiming it follows analogously to the crash-fault delayed-partition argument of Theorem 9, Part 2 (`main.tex:918-936`, `1013`).
   - In the paper's synchronous anonymous dynamic network with static authenticated local ports (`main.tex:182-202`) and `(T, n - 1)`-dynaDegree, every pair of fault-free nodes communicates at least once in every `T`-round window. Even without knowing `T`, nodes can run reliable-broadcast-style confirmation stages (a value becomes supported upon `f + 1` distinct-port receipts and confirmed upon `n - f` distinct-port receipts, with `n - f > f` whenever `n ≥ 3f + 1`) to guarantee that any two fault-free nodes' accepted multisets of size `≥ n - f` overlap in at least one honest value and contain only values supported by at least one honest node. Combining `M = max(1, ⌈2/ε⌉)` parallel grid-threshold instances with `s = M` sequential midpoint-averaging stages yields a deterministic, strictly anonymous broadcast protocol (`Papers.arxiv_2405_03017.anonApproxProtocol`, with message size depending only on `ε`, independent of `n` and `T`) that solves Byzantine `ε`-approximate consensus for all `n ≥ 3f + 1` (`Papers.arxiv_2405_03017.byz_approx_solvable_of_gt_three_f`). In particular, both `n = 4, f = 1` and `n = 5, f = 1` are solvable for every finite `T' ≥ 1` (`theorem10_part2_refutation_n4_f1`, `theorem10_part2_refutation_n5_f1`), showing that the true node-count threshold under `(T, n - 1)`-dynaDegree is `n ≥ 3f + 1` (matching `byz_approx_impossibility_three_f`).
