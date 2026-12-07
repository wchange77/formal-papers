# Real Time Proportional Throughput Maximization: How much advance notice should you give your scheduler?

Lean 4 (`v4.36.0`) formalization of Nadim A. Mottu, *"Real Time Proportional Throughput Maximization: How much advance notice should you give your scheduler?"* (`arXiv:2511.16023v1`).

All formalized theorems and disproofs in `Papers.arxiv_2511_16023` are verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and zero megatheorem axioms.

- **Faithfully formalized**: the real-time scheduling model and `t`-advance-notice definition (Section 1, Definition 1.1), the general upper bound on achievable competitive ratios (Theorem 2.2 and Corollary 2.3), and the impossibility theorems beyond proportional weights (Definitions 3.1–3.3, linear `C`-benevolence, Theorem 3.1 in both uniform and power-family forms, and Theorem 3.2).
- **Refuted key results**: the competitive-ratio claim for Algorithm 1 (`A_Off`, Section 2.1), its charging partition Rule 1 and charging inequality, and Corollary 2.4 (optimality of `A_Off`) are disproved unconditionally under standard Lean axioms across every optimal offline oracle and every `t ∈ (0, 1]`. Moreover, a genuine causal online algorithm (`thresh2Alg`) is proved to achieve a strictly positive competitive ratio `1 / (3 + 2 * max 2 (1 / t))` for all `t > 0`, showing that `A_Off` is strictly suboptimal.
- **Omitted downstream claims**: the pure existential upper bound of Theorem 2.1 (`main.tex:123-125`) and Corollaries 2.1–2.2 (`main.tex:280-286`), which depend on the refuted Algorithm 1 analysis, are not formalized.

## Source & Attribution

- **Title**: *Real Time Proportional Throughput Maximization: How much advance notice should you give your scheduler?*
- **Author(s)**: Nadim A. Mottu
- **Copyright**: Copyright © 2025 Nadim A. Mottu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.16023v1 (`arXiv:2511.16023v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

The following compiled results in `main.tex` (`arXiv:2511.16023v1`) are disproved under all standing and local hypotheses of the paper (with non-vacuity witnesses `Papers.arxiv_2511_16023.nonvacuity_algorithmAOff` and `Papers.arxiv_2511_16023.nonvacuity_thresh2Alg`):

1. **Theorem 2.1 for Algorithm 1 (`A_Off`) (`main.tex:123-155`, `arXiv:2511.16023v1`)** — refuted by `Papers.arxiv_2511_16023.theorem_2_1_algorithmAOff_refutation`, `Papers.arxiv_2511_16023.algorithmAOff_not_competitive`, and `Papers.arxiv_2511_16023.algorithmAOff_counterexample`: for every `OfflineOptimalOracle` `off` and every `t ∈ (0, 1]`, `algorithmAOff off` achieves no positive asymptotic competitive ratio `c > 0` (in particular, not `t / (2 * t + 1)`).
2. **Section 2.1 Charging Partition Rule 1 and Charging Inequality (`main.tex:170, 189-224`, `arXiv:2511.16023v1`)** — refuted by `Papers.arxiv_2511_16023.charging_rule1_refutation` and `Papers.arxiv_2511_16023.charging_bound_refutation`: on the same counterexample family, an optimal schedule contains a job disjoint from every job executed by `A_Off` that `A_Off` never starts (violating Rule 1), and `(2 + 1 / t) * algValue (algorithmAOff off) Js < optValue Js` (violating the charging bound).
3. **Corollary 2.4 (`main.tex:322-324`, `arXiv:2511.16023v1`)** — refuted by `Papers.arxiv_2511_16023.corollary_2_4_strictly_suboptimal`: for every `OfflineOptimalOracle` `off` and every `t ∈ (0, 1]`, the causal online algorithm `Papers.arxiv_2511_16023.thresh2Alg` achieves competitive ratio `1 / (3 + 2 * max 2 (1 / t)) > 0` (`Papers.arxiv_2511_16023.thresh2Alg_competitive`), whereas `algorithmAOff off` does not achieve any positive competitive ratio.

Downstream results not formalized (depend on refuted Theorem 2.1 / Algorithm 1 analysis): the pure existential upper bound of Theorem 2.1 (`main.tex:123-125`, existence of a `t / (2 * t + 1)`-competitive online algorithm for all `t ≥ 0`), Corollary 2.1 (`main.tex:280-282`, `1 / 3`-competitiveness at `t = 1`), and Corollary 2.2 (`main.tex:284-286`, asymptotic convergence of the competitive ratio to `1 / 2` as `t → ∞`).

## Module Overview & Source Correspondence

| Source item (`main.tex`) | Lean module | Lean declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Model, schedules, `Opt`, causal online algorithms, competitive ratio (`main.tex:48-70`) | `Defs.lean` | `Job`, `IsValidSchedule`, `scheduleValue`, `optValue`, `OnlineAlgorithm`, `algValue`, `AchievesCompetitiveRatio` | Formalized |
| Definition 1.1: `t`-advance-notice (`main.tex:72-74`) | `Defs.lean` | `HasAdvanceNotice`, `AllAdvanceNotice` | Formalized |
| Algorithm 1 (`A_Off`, `main.tex:130-155`) | `AlgorithmAOff.lean` | `OfflineOptimalOracle`, `cutoffJob`, `aOffRun`, `aOffRun_valid`, `aOffRun_causal`, `algorithmAOff` | Formalized |
| Theorem 2.1 (Algorithm 1 `A_Off`, `main.tex:123-155`) | `AlgorithmAOffRefutation.lean` | `algorithmAOff_counterexample`, `algorithmAOff_not_competitive`, `theorem_2_1_algorithmAOff_refutation` | Refuted |
| Section 2.1 Charging Rule 1 & Bound (`main.tex:170, 224`) | `AlgorithmAOffRefutation.lean` | `charging_rule1_refutation`, `charging_bound_refutation` | Refuted |
| Theorem 2.1 (existential) & Corollaries 2.1–2.2 (`main.tex:123-125, 280-286`) | — | *(omitted; depend on refuted Algorithm 1 analysis)* | Omitted (downstream of refuted) |
| Theorem 2.2 (`main.tex:290-292`) | `LowerBound.lean` | `theorem_2_2_instance`, `theorem_2_2` | Formalized |
| Corollary 2.3 (`main.tex:318-320`) | `LowerBound.lean` | `corollary_2_3` | Formalized |
| Corollary 2.4 (`main.tex:322-324`) | `Thresh2Alg.lean`, `Thresh2Positive.lean` | `thresh2Alg`, `thresh2Alg_ratio_bound`, `thresh2Alg_competitive`, `corollary_2_4_strictly_suboptimal` | Refuted |
| Definitions 3.1–3.3 & linear `C`-benevolence (`main.tex:333-354`) | `Defs.lean`, `BeyondProportionality.lean` | `WeightedJob`, `IsFRelated`, `IsCBenevolent`, `IsUnweighted`, `linear_isCBenevolent` | Formalized |
| Theorem 3.1 (`main.tex:356-370`) | `BeyondProportionality.lean` | `theorem_3_1`, `theorem_3_1_power` | Formalized |
| Theorem 3.2 (`main.tex:381-391`) | `BeyondProportionality.lean` | `theorem_3_2_instance`, `theorem_3_2` | Formalized |

## Formalization Notes

### 1. Algorithm 1 (`A_Off`), Charging Analysis, and Corollary 2.4 (`main.tex:123-224, 322-324`)

- **Pseudocode reading**: Algorithm 1 (`main.tex:130-155`) contains two minor typographical slips in its pseudocode listing: while line 141 already reads `t + p(J) > d(J)` in the infeasibility deletion guard, line 144 prints `s(J*) + p(J*) ≥ t` rather than `≤ t` in the completion check (`Current running job is done`), and line 147 omits explicitly inserting the newly announced job `J` into the active set `J`. Following the prose description immediately preceding Algorithm 1 (`main.tex:127-129`), `AlgorithmAOff.lean` formalizes the intended semantics: at each announcement event `τ`, all currently planned jobs with start time `≤ τ` are committed, the release cutoff is set to `L = max(busyUntil, τ)`, all announced unstarted feasible jobs are passed to `Off` with release time `max(r_J, L)`, and the resulting offline optimal schedule becomes the new plan.
- **Root cause of the Section 2.1 counterexample**: Recomputing `S ← Off(J')` at every announcement can repeatedly discard an unstarted planned job before its start time arrives. For any `t ∈ (0, 1]`, choosing `M > 2 / t`, `K = 1 + N * M`, `ε = 1 / (100 * K)`, and tight jobs `p_k = 1 + k * ε`, `r_k = 2 + (19 / 20) * t * k`, `d_k = r_k + p_k`, `a_k = r_k - t * p_k` yields an exact `t`-advance-notice chain in which `a_{k+1} < r_k` while `r_{k-1} < a_{k+1}`. Consequently, at every announcement `a_{k+1}`, the active set consists exclusively of jobs `k` and `k + 1`, which conflict and have `p_k < p_{k+1}`. Every optimal offline oracle therefore uniquely replaces job `k` with job `k + 1` before job `k` starts. In the end `A_Off` executes only job `K - 1` (throughput `≤ 101 / 100`), whereas jobs `0, M, 2M, ..., (N - 1)M` are pairwise disjoint (throughput `≥ N`). This is formalized in `Papers.arxiv_2511_16023.algorithmAOff_counterexample`, `Papers.arxiv_2511_16023.algorithmAOff_not_competitive`, `Papers.arxiv_2511_16023.theorem_2_1_algorithmAOff_refutation`, `Papers.arxiv_2511_16023.charging_rule1_refutation` (refuting Charging Rule 1 at `main.tex:170`, which assumed every unconflicted optimal job must be scheduled by `A_Off`), and `Papers.arxiv_2511_16023.charging_bound_refutation` (refuting the charging inequality at `main.tex:224`).
- **Positive online benchmark (`thresh2Alg`)**: To show that Corollary 2.4 (`main.tex:322-324`) fails not only via the `t / (2 * t + 1)` threshold but also as a literal optimality claim among causal online algorithms, `Thresh2Alg.lean` and `Thresh2Positive.lean` construct an explicit causal online algorithm `Papers.arxiv_2511_16023.thresh2Alg` that greedily starts the longest ready job unless a known future job of length `> 2 * p_J` would miss its deadline if delayed by `J`. An interval-covering argument using Lebesgue measure proves `optValue Js ≤ (3 + 2 * max 2 (1 / t)) * algValue thresh2Alg Js` for all `t > 0` (`Papers.arxiv_2511_16023.thresh2Alg_ratio_bound`), yielding a strictly positive competitive ratio for every `t > 0` (`Papers.arxiv_2511_16023.thresh2Alg_competitive`) and proving `A_Off` strictly suboptimal (`Papers.arxiv_2511_16023.corollary_2_4_strictly_suboptimal`). Joint non-vacuity of the scheduling model, optimal offline oracle, `algorithmAOff`, and `thresh2Alg` is witnessed unconditionally by `Papers.arxiv_2511_16023.nonvacuity_algorithmAOff` and `Papers.arxiv_2511_16023.nonvacuity_thresh2Alg`.

### 2. Minor Proof Notes in Theorems 2.2 and 3.1

- **Theorem 2.2 (`main.tex:290-316`)**: The theorem statement itself holds verbatim for all `t ≥ 0` (`theorem_2_2`, `corollary_2_3`). In the informal proof, line 294 prints the inequality direction reversed (`Opt * t/(2t+1) + ε ≤ Alg`), and line 302 places the second job with `r_2 - a_2` slightly below `t p_2`; `theorem_2_2_instance` uses an exact `t`-advance-notice two-job adversary (scaled by `B = max 1 M` so `Opt → ∞`) for both `t = 0` and `t > 0`.
- **Theorem 3.1 (`main.tex:356-370`)**: Both the uniform asymptotic impossibility using a single strictly increasing convex `C`-benevolent function `f(x) = exp x - 1` (`theorem_3_1`) and the paper's power-family formulation `f(x) = x ^ (log N / log β)` (`theorem_3_1_power`) hold verbatim for `0 < t < 1` (bypassing a minor typographical expression for `p_2` on line 368).
