# Optimality of Simultaneous Consensus with Limited Information Exchange (`arXiv:2511.22380`)

Lean 4 (`v4.36.0`) formalization of Kaya Alpturer, Ron van der Meyden, Sushmita Ruj, and Godfrey
Wong, *Optimality of Simultaneous Consensus with Limited Information Exchange (Extended Abstract)*
(`arXiv:2511.22380`, TARK 2025, DOI `https://doi.org/10.4204/EPTCS.437.17`).

## Source & Attribution

- **Title**: *Optimality of Simultaneous Consensus with Limited Information Exchange (Extended Abstract)*
- **Author(s)**: Kaya Alpturer, Ron van der Meyden, Sushmita Ruj, Godfrey Wong
- **Copyright**: Copyright © 2025 Kaya Alpturer, Ron van der Meyden, Sushmita Ruj, Godfrey Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.22380 (`arXiv:2511.22380`); DOI: https://doi.org/10.4204/EPTCS.437.17
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All modules live under `Papers/arxiv_2511_22380/` (import concrete leaf modules directly):

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Framework.lean` | Section 2 | Synchronous `Crash_t` adversaries, information exchanges, interpreted systems, epistemic logic (`K_i`, `E_N`, `C_N`, `D_N`), clean rounds, SBA, optimal/optimum preorders |
| `Optimality.lean` | Section 3 | Full-information exchange `fipExchange`, Moses–Tuttle & Dwork–Moses lemmas, `StoresAtLeastAsMuch` preorder, knowledge-based program `P^OPT` optimality |
| `FloodSet.lean` | Section 4 | FloodSet exchange `floodExchange`, Lynch's Lemmas 6.1–6.2, common-knowledge characterization, optimality of `P^{flood+}` |
| `Counting.lean` | Section 5 | Counting FloodSet (`countExchange`) & perfect-recall variant (`countPRExchange`), information ordering, common-knowledge & optimality theorems |
| `VectorizedBase.lean` | Section 6 | Vectorized FloodSet (`vecExchange`), missing-entry count `beta`, chain bounds, uniformity, and relay-adversary machinery |
| `Vectorized.lean` | Section 6 | Vectorized FloodSet common-knowledge characterization, boundary counterexamples at `m = 0`, non-optimality of fixed-round Raynal protocol, optimality of `vecOptDecision` |
| `SendWaste.lean` | Section 7 | SendWaste exchange (`sendWasteExchange`), local/group waste estimates (`sendWasteEst`, `maxWasteEst`), common-knowledge & optimality theorems |
| `DworkMoses.lean` | Section 7 | Distributed-knowledge `#KF(r, k)`, waste `W(r)`, Dwork–Moses protocol (`dmDecision`), 1-round comparison theorem (`m' ≤ m ≤ m' + 1`), sharpness witness, and joint non-vacuity witness |

## Paper-to-Lean Mapping

All declarations live in `namespace Papers.arxiv_2511_22380`.

| Paper Item (`main.tex`) | Lean Declaration | Module |
| :--- | :--- | :--- |
| Section 2: `Crash_t`, `E`, `P`, `I_{P,E,Crash_t}`, `K_i`, `E_N`, `C_N`, `D_N`, SBA, `≤_E`, optimal/optimum (L333–642) | `Adversary`, `Exchange`, `DecisionProtocol`, `RunId`, `runState`, `Formula.Satisfies`, `CommonKnowledge`, `DistributedKnowledge`, `IsSBA`, `ProtLe`, `IsOptimalSBA`, `IsOptimumSBA` | `Framework.lean` |
| Section 3: Lemma `lem:MT88-lem4` (L654–662) | `mt88_lem4` | `Optimality.lean` |
| Section 3: Lemma `lem:FIP decision time` (L676–683) | `fip_decision_time` | `Optimality.lean` |
| Section 3: Lemma `lem:MT88 FIP best` (L693–707) | `mt88_fip_best` | `Optimality.lean` |
| Section 3: Lemma `lem:reachable info` (L725–743) | `reachable_info` | `Optimality.lean` |
| Section 3: Proposition `thm:less info no CK` (L745–757) | `less_info_no_ck` | `Optimality.lean` |
| Section 3: Program 1 `P^OPT_i` (L777–784) | `kbpOptAction`, `ImplementsKbpOpt` | `Optimality.lean` |
| Section 3: Theorem on `P^OPT` implementations satisfying SBA (L819–824) | `isSBA_of_implementsKbpOpt` | `Optimality.lean` |
| Section 3: Theorem `thm:optimal-sba` (L839–845) | `isOptimumSBA_of_implementsKbpOpt` | `Optimality.lean` |
| Section 4: Program 2 `P^flood_i` (L909–915) | `floodExchange`, `floodDecision` | `FloodSet.lean` |
| Section 4: Definition of Clean Round (L923–927) | `Adversary.CleanRound` | `Framework.lean` |
| Section 4: Lemma `lem:lynch1` (L931–935) | `lynch_lem1` | `FloodSet.lean` |
| Section 4: Lemma `lem:lynch2` (L936–940) | `lynch_lem2_stable`, `lynch_lem2` | `FloodSet.lean` |
| Section 4: Program 3 `P^{flood+}_i` (L958–964) | `floodPlusDecision` | `FloodSet.lean` |
| Section 4: FloodSet common-knowledge & optimality theorem (L967–975) | `flood_ck_iff`, `floodPlus_implementsKbpOpt`, `floodPlus_isOptimumSBA` | `FloodSet.lean` |
| Section 5: Programs 4 & 5 (`P^{count}`, `P^{count(pr)}`, L1034–1050) | `countExchange`, `countDecision`, `countPRExchange`, `countPRDecision` | `Counting.lean` |
| Section 5: Lemma `lem:floodset info order` (L1052–1060) | `floodset_info_order` | `Counting.lean` |
| Section 5: Counting FloodSet common-knowledge & optimality theorem (L1064–1074, L1088–1092) | `count_ck_iff`, `count_implementsKbpOpt`, `count_isOptimumSBA` | `Counting.lean` |
| Section 5: Counting FloodSet (perfect recall) common-knowledge & optimality theorem (L1075–1092) | `countPR_ck_iff`, `countPR_implementsKbpOpt`, `countPR_isOptimumSBA` | `Counting.lean` |
| Section 6: Program 6 (Vectorized FloodSet, L1144–1171) & optimal decision rule (L1174–1176) | `vecExchange`, `beta`, `vecDecision`, `vecOptDecision` | `VectorizedBase.lean`, `Vectorized.lean` |
| Section 6: Vectorized FloodSet common-knowledge theorem (L1180–1188) | `vec_ck_iff_of_pos` (`m ≥ 1`), `vec_ck_iff` (all `m ≥ 0`) | `Vectorized.lean` |
| Section 6: Non-optimality of Raynal's protocol & optimality of early-stopping variant (L1191–1196) | `vecDecision_not_isOptimalSBA`, `vecOpt_implementsKbpOpt`, `vecOpt_isOptimumSBA` | `Vectorized.lean` |
| Section 7: `#KF(r, k)`, `\diff(r, k)`, `\W(r)` & Dwork–Moses protocol (L1201–1221) | `knownFailedSet`, `numKnownFailed`, `numKnownFailed_eq_distributedKnowledge`, `diff`, `waste`, `dmDecision`, `dmDecision_decides_iff`, `dmDecision_isSBA` | `DworkMoses.lean` |
| Section 7: Program 7 `P^send_i` (L1280–1286) & SendWaste common-knowledge/optimality theorem (L1288–1302, L1325–1328) | `sendWasteExchange`, `sendWasteDecision`, `sendWasteEst`, `maxWasteEst`, `sendWaste_ck_iff`, `sendWaste_implementsKbpOpt`, `sendWaste_isOptimumSBA` | `SendWaste.lean` |
| Section 7: SendWaste vs. Dwork–Moses comparison theorem (`m' ≤ m ≤ m' + 1`, L1313–1320) | `FirstDecisionRound`, `sendWaste_vs_dworkMoses`, `sendWaste_vs_dworkMoses_sharp` | `DworkMoses.lean` |
| Joint non-vacuity witness (`n = 4, t = 2`, non-constant inputs & crashes) | `nonvacuity_witness_n4_t2` | `DworkMoses.lean` |

## Formalization Notes

Two minor boundary conditions in `main.tex` (`arXiv:2511.22380`) were
refined and verified with explicit counterexamples under standard Lean axioms:

1. **Section 6 Theorem (`main.tex:1180–1188`, `arXiv:2511.22380`, `m = 0` boundary):**
   The literal inequality $m > \min\{t+1, n-1\} - \max\{1, \beta_i(r, m)\}$ requires $m \ge 1$
   (with the degenerate single-agent case $n = 1$ also deciding at $m = 0$):
   - Over $\mathbb{Z}$, at $n = 3, t = 0, m = 0$ we have $\beta_i(r, 0) = 2$, so
     $0 > \min\{1, 2\} - \max\{1, 2\} = -1$ holds even though neither $C_{\mathcal{N}}(\exists 0)$
     nor $C_{\mathcal{N}}(\exists 1)$ holds (formalized in
     `Papers.arxiv_2511_22380.vec_ck_literal_int_counterexample`).
   - Over truncated $\mathbb{N}$ subtraction, at $n = 1, t = 0, m = 0$ common knowledge holds
     immediately while $0 > 0 - 1 = 0$ is false (formalized in
     `Papers.arxiv_2511_22380.vec_ck_literal_nat_counterexample`).
   - For all $m \ge 1$, the paper's stated inequality holds verbatim
     (`Papers.arxiv_2511_22380.vec_ck_iff_of_pos`), and for all $m \ge 0$ the exact condition is
     `n = 1 ∨ (1 ≤ m ∧ min (t + 1) (n - 1) < m + max 1 (beta r.adv m i))`
     (`Papers.arxiv_2511_22380.vec_ck_iff`), yielding an optimum SBA protocol
     `Papers.arxiv_2511_22380.vecOptDecision` (`vecOpt_isOptimumSBA`).

2. **Section 4 standing bound (`main.tex:897`, `arXiv:2511.22380`, `t ≤ n` vs. `t < n`):**
   Section 2 establishes the standing bound $t < n$ (`main.tex:343, 446`), ensuring
   $\mathcal{N}(r, m) \neq \emptyset$ at every point. Section 4 (`main.tex:897`) briefly writes
   $t \le n$; when $t = n$ (for example $n = t = 3, m = 1$ with all three agents crashing in
   round 1), $\mathcal{N}(r, 1) = \emptyset$ makes the universal quantification over
   $i \in \mathcal{N}(r, 1)$ and $C_{\mathcal{N}}$ vacuously true while $1 < \min\{4, 2\} = 2$
   (witnessed by `Papers.arxiv_2511_22380.flood_ck_vacuous_at_t_eq_n`). Under the paper's standing
   assumption $t < n$, `flood_ck_iff` and `floodPlus_isOptimumSBA` hold unconditionally as stated.
