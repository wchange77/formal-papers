# Minimizing the Age of Incorrect Information for Real-time Tracking of Markov Remote Sources

Lean 4 formalization of **Saad Kriouile and Mohamad Assaad**, *"Minimizing the Age of Incorrect Information for Real-time Tracking of Markov Remote Sources"* (`arXiv:2102.03245v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture hypotheses.

## Formalization Notes

The notes below record four mathematical statement and formula discrepancies encountered when formalizing `age_belief.tex` (`arXiv:2102.03245v1`), together with their repaired Lean 4 statements and concrete counterexamples satisfying all standing assumptions of the paper (`2 ≤ N`, `0 < r ≤ p`, `p + (N - 1) r = 1`, `0 < ρ ≤ 1`, `0 ≤ W`).

---

### 1. Prefactor in the One-Step Increment of $b^j$ (`arXiv:2102.03245v1`, Appendix C, Lemma 3, Eq. (43), line 1065)

- **Compiled source statement**: In the proof of Lemma 3 (`age_belief.tex`, lines 1058–1066), the closed form of $b^j$ (Eq. (42)) is followed by the step difference (Eq. (43))
  $$b^{j+1} - b^j = N r \bigl[(1 - r)^{j+1} - (p - r)^{j+1}\bigr].$$
- **Note**: In the closed form of $b^j$ (lines 1059–1061, proved exact in `maoiiCost_eq_paper_closed`), the denominator $1 + r - p = N r$ cancels against the numerator increment rather than multiplying it. Dividing by $1 + r - p = N r$ gives the exact identity
  $$b^{j+1} - b^j = (1 - r)^{j+1} - (p - r)^{j+1}.$$
  Because $N r > 0$ under the standing assumptions, the sign is unchanged and Lemma 3 ($b^j$ strictly increasing in $j$) holds as stated.
- **Lean counterexample and amended statement**:
  - Counterexample (`N = 3, p = 3/5, r = 1/5, j = 1`, where $b^2 - b^1 = 12/25 \ne 36/125 = N r [(1 - r)^2 - (p - r)^2]$): `Papers.arxiv_2102_03245.counterexample_maoiiCost_step_factor` in `Papers/arxiv_2102_03245/Errata.lean`.
  - Amended identity and monotonicity theorem: `Papers.arxiv_2102_03245.maoiiCost_succ_sub` and `Papers.arxiv_2102_03245.strictMono_maoiiCost` in `Papers/arxiv_2102_03245/Defs.lean`.

---

### 2. Geometric-Tail Denominator in the Average MAoII Cost $\overline{b^n}$ (`arXiv:2102.03245v1`, Section IV-C, Proposition 3, Eq. (28), lines 738–742)

- **Compiled source statement**: Proposition 3 (`age_belief.tex`, Eq. (28), lines 738–744) states that under threshold policy $n$,
  $$\overline{b^n} = \frac{\rho}{n\rho + 1 - \rho}\left[\frac{n(N - 1)}{N r} - \frac{(1 - N r)^{n+2}}{(N r)^2} + \frac{(1 - r)^{n+2}}{r^2} + \frac{(1 - \rho)(1 - N r)^{n+2}}{N r (1 - (1 - \rho)(1 - r))} - \frac{(1 - \rho)(1 - r)^{n+2}}{r (1 - (1 - \rho)(1 - r))} + C\right].$$
- **Note**: In the active region $j \ge n$, the stationary distribution has geometric ratio $1 - \rho$, while $b^j = \bigl((N - 1) - N(1 - r)^{j+1} + (1 - N r)^{j+1}\bigr)/(N r)$ contains two distinct geometric bases $1 - r$ and $p - r = 1 - N r$. Summing $\sum_{k=0}^\infty (1 - \rho)^k (1 - N r)^{n+1+k}$ produces the denominator $1 - (1 - \rho)(1 - N r)$ rather than $1 - (1 - \rho)(1 - r)$ in the fourth bracketed term. The printed expression (`maoiiAvgCostPaper`) agrees with the true stationary and causal long-run average cost (`maoiiAvgCost`) if and only if $\rho = 1$ or $N r = 1$ (`maoiiAvgCost_eq_paper_iff`).
- **Lean counterexample and amended statement**:
  - Counterexample (`N = 3, p = 3/5, r = 1/5, ρ = 1/2, n = 1`, where $\overline{b^1} - \overline{b^1}_{\mathrm{paper}} = -1/90 \ne 0$): `Papers.arxiv_2102_03245.counterexample_maoiiAvgCost_paper` in `Papers/arxiv_2102_03245/Errata.lean`.
  - Amended formula and exact stationary/causal evaluations: `Papers.arxiv_2102_03245.maoiiAvgCost`, `Papers.arxiv_2102_03245.thresholdSteadyAvgCost_maoiiCost`, `Papers.arxiv_2102_03245.singleCausalLongRunAvg_maoiiCost_thresholdPolicy`, and `Papers.arxiv_2102_03245.maoiiAvgCost_sub_paper` in `Papers/arxiv_2102_03245/MAoIIAverage.lean`.

---

### 3. Closed-Form MAoII Whittle Index $W_i(b_i^n)$ and Step Increment (`arXiv:2102.03245v1`, Section IV-C, Theorem 2, Eq. (32), lines 791–796, and Appendix E, lines 1162–1166, 1176–1178)

- **Compiled source statement**: Theorem 2 (`age_belief.tex`, Eq. (32), lines 791–796) and Appendix E (Eq. (53), lines 1162–1166) compute $W_i(b_i^n) = (\overline{b_i^{n+1}} - \overline{b_i^n})/(\overline{d_i^n} - \overline{d_i^{n+1}})$ from the printed formula for $\overline{b_i^n}$, obtaining the factor
  $$\frac{1 - (1 - \rho_i)(1 + (N_i - 1) r_i)}{N_i r_i (1 - (1 - \rho_i)(1 - r_i))}$$
  multiplying $(1 - N_i r_i)^{n+2}\bigl(n \rho_i + 1 + \frac{\rho_i(1 - N_i r_i)}{N_i r_i}\bigr)$, and the corresponding step difference in Appendix E (Eq. (54), lines 1176–1178).
- **Note**: Substituting the true steady-state cost `maoiiAvgCost` into $(\overline{b_i^{n+1}} - \overline{b_i^n})/(\overline{d_i^n} - \overline{d_i^{n+1}})$ replaces that factor with
  $$\frac{\rho_i}{N_i r_i (1 - (1 - \rho_i)(1 - N_i r_i))}$$
  and yields the exact step increment
  $$W_i(b_i^{n+1}) - W_i(b_i^n) = \rho_i (n \rho_i + 1)\left[\frac{(1 - r_i)^{n+2}}{1 - (1 - \rho_i)(1 - r_i)} - \frac{(1 - N_i r_i)^{n+2}}{1 - (1 - \rho_i)(1 - N_i r_i)}\right] > 0.$$
  In particular, strict monotonicity of the Whittle index in $n$ (Appendix E, Lemma 5, line 1170) and indexability (Proposition 5, line 775) hold rigorously for the repaired expression.
- **Lean counterexample and amended statement**:
  - Counterexamples (`N = 3, p = 3/5, r = 1/5, ρ = 1/2, n = 1`): `Papers.arxiv_2102_03245.counterexample_maoiiWhittleExpr_paper` and `Papers.arxiv_2102_03245.counterexample_maoiiWhittleExpr_step_paper` in `Papers/arxiv_2102_03245/Errata.lean`.
  - Repaired closed form, step difference, monotonicity, and Whittle-index equality: `Papers.arxiv_2102_03245.maoiiWhittleExpr`, `Papers.arxiv_2102_03245.thresholdIntersection_maoiiCost`, `Papers.arxiv_2102_03245.maoiiWhittleExpr_succ_sub`, and `Papers.arxiv_2102_03245.strictMono_maoiiWhittleExpr` in `Papers/arxiv_2102_03245/MAoIIAverage.lean`, together with `Papers.arxiv_2102_03245.whittleIndex_maoiiCost` in `Papers/arxiv_2102_03245/ThresholdMAoII.lean`.

---

### 4. High-Subsidy Always-Passive Regime in Theorem 1 (`arXiv:2102.03245v1`, Section IV-B, Theorem 1, lines 686–688, and Appendix C, lines 1136–1140)

- **Compiled source statement**: Theorem 1 (`age_belief.tex`, lines 686–688) states without upper-bounding the transmission penalty $W \ge 0$ that the optimal policy of the single-user MAoII subproblem is an increasing threshold policy (`thresholdPolicy n` for some finite $n \in \mathbb{N}^*$). Appendix C (lines 1136–1140) deduces this from the decrease of $\Delta V(b^j) = \rho\bigl[W/\rho + V(b^1) - V(b^{j+1})\bigr]$ in $j$, assuming $\Delta V(b^j)$ eventually becomes negative.
- **Note**: Unlike AoI ($a^j = j \to \infty$), the MAoII penalty is uniformly bounded by $b^\infty = (N - 1)/(N r)$ (`maoiiCost_lt_limit`). Consequently, the intersection subsidies $W(b^n)$ converge strictly from below to the finite ceiling
  $$W_\infty = \rho\left(\frac{(1 - r)^2}{r^2} - \frac{(1 - N r)^2}{(N r)^2}\right) > 0.$$
  For $W < W_\infty$, an optimal increasing threshold policy `thresholdPolicy n` ($n \in \mathbb{N}^*$) exists as claimed. For $W \ge W_\infty$, however, the bounded differential cost-to-go $V(b^j) = -\bigl((1 - r)^{j+1}/r^2 - (1 - N r)^{j+1}/(N r)^2\bigr)$ satisfies $\Delta V(b^j) > 0$ for *every* $j \in \mathbb{N}^*$, so the always-passive policy `fun _ ↦ false` solves the average-cost Bellman equation with optimal average cost $b^\infty$ and strictly outperforms `thresholdPolicy n` for every finite $n \in \mathbb{N}^*$. Note that this high-subsidy regime confirms $D^b(W) = \mathbb{N}^*$ for all $W \ge W_\infty$, which is essential for every state $b^n$ to possess a finite Whittle index $W(b^n) < W_\infty$.
- **Lean counterexample and amended statement**:
  - Counterexamples (`N = 2, p = 3/4, r = 1/4, ρ = 1/2, W = 5`, where $W_\infty = 4 \le 5$ and `fun _ ↦ false` achieves causal average cost $2$ while strictly beating every increasing threshold policy): `Papers.arxiv_2102_03245.counterexample_thresholdPolicy_above_whittleLimit` and `Papers.arxiv_2102_03245.counterexample_increasingThresholdPolicy_above_whittleLimit` in `Papers/arxiv_2102_03245/Errata.lean`.
  - Repaired dichotomy: `Papers.arxiv_2102_03245.exists_optimal_increasingThreshold_maoii` ($W < W_\infty$) and `Papers.arxiv_2102_03245.isCanonicalPolicy_passive_maoii` / `Papers.arxiv_2102_03245.passive_strictly_beats_threshold_of_whittleLimit_le` ($W \ge W_\infty$) in `Papers/arxiv_2102_03245/ThresholdMAoII.lean`.

## Source & Attribution

- **Title**: *Minimizing the Age of Incorrect Information for Real-time Tracking of Markov Remote Sources*
- **Author(s)**: Saad Kriouile, Mohamad Assaad
- **Copyright**: Copyright © 2021 Saad Kriouile, Mohamad Assaad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03245 (`arXiv:2102.03245v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled mathematical definitions, lemmas, propositions, theorems, and scheduling constructions in `age_belief.tex` (`arXiv:2102.03245v1`) are formalized inside `namespace Papers.arxiv_2102_03245` under standard Lean axioms:

- **Canonical carriers**:
  - `TauCeti.Probability.Process.MarkovChain` (`markovChainLaw`), `TauCeti.Probability.MarkovChain.Filtered.Basic` (`IsMarkovChain`), and `TauCeti.Probability.Kernel.Invariance` (`Kernel.Invariant`, `invariant_ofPMF_toMeasure_iff`) for path-space Markov chains, filtered conditional expectations, and stationary probability distributions.
  - `PaperLib.Probability.Control.MarkovExpectation` (`IsMarkovExpectationOp`, `policyTransitionOp`, `netReward`) and `PaperLib.Probability.Control.AverageOptimality` (`SatisfiesACOE`, `SatisfiesPolicyPoisson`, `IsCanonicalPolicy`) for undiscounted average-cost Bellman equations, policy Poisson equations, and canonical policy optimality.
  - `Mathlib.Probability.ProbabilityMassFunction.Constructions` (`PMF`) and `EReal` `limsup` Cesàro averages for finite-horizon and infinite-horizon causal scheduling policies.
- **Statement notes and formula repairs** (documented with concrete intended-domain counterexamples in `## Formalization Notes` and `Papers/arxiv_2102_03245/Errata.lean`):
  1. In Appendix C (Lemma 3, Eq. (43)), the step difference $b^{j+1} - b^j$ is $(1 - r)^{j+1} - (p - r)^{j+1}$ (without the extra prefactor $N r$), which remains strictly positive for $2 \le N$, $0 < r \le p$, and $p + (N - 1) r = 1$ (`maoiiCost_succ_sub`, `strictMono_maoiiCost`).
  2. In Section IV-C (Proposition 3, Eq. (28), and Theorem 2, Eq. (32)) and Appendix E (Eqs. (53)–(54)), summing $(1 - \rho)^{j-n}(1 - N r)^{j+1}$ yields the denominator $1 - (1 - \rho)(1 - N r)$ (`maoiiTailDenomNR`) rather than $1 - (1 - \rho)(1 - r)$ (`maoiiTailDenomR`). Both the repaired steady-state cost `maoiiAvgCost` and the repaired Whittle index `maoiiWhittleExpr` are proved exact and strictly increasing (`thresholdSteadyAvgCost_maoiiCost`, `whittleIndex_maoiiCost`, `strictMono_maoiiWhittleExpr`).
  3. Because $\lim_{j \to \infty} b^j = (N - 1)/(N r)$ is finite, the MAoII Whittle indices increase strictly to the finite ceiling $W_\infty = \rho((1 - r)^2 / r^2 - (1 - N r)^2 / (N r)^2)$ (`maoiiWhittleLimit`). An increasing threshold policy `thresholdPolicy n` ($n \in \mathbb{N}^*$) is optimal for all $W < W_\infty$ (`exists_optimal_increasingThreshold_maoii`), whereas for $W \ge W_\infty$ the always-passive policy `fun _ ↦ false` is canonically optimal and strictly outperforms every finite threshold $n \in \mathbb{N}^*$ (`isCanonicalPolicy_passive_maoii`, `passive_strictly_beats_threshold_of_whittleLimit_le`).
  4. Section V numerical simulation plots (Figures 2–3) are empirical Monte Carlo comparisons; the underlying empirical AoII Markov transition kernel (Section V, Equations (33)–(35)) and the Scenario 1 heterogeneous network parameters are formalized directly in `WhittlePolicy.lean` and `Errata.lean`.

## Section-to-Module Mapping

| Paper Section (`age_belief.tex`, `arXiv:2102.03245v1`) | Lean 4 Module | Main Formalized Results |
|:--- |:--- |:--- |
| Sec. II-A (Eq. (1)), II-C, IV-B (Def. 1) & App. C (Lemma 3, Eqs. (42)–(43)) | `Papers/arxiv_2102_03245/Defs.lean` | `sourcePMF`, `sourceKernel`, `channelPMF`, `beliefSeq`, `aoiCost`, `maoiiCost`, `maoiiCost_eq_paper_closed`, `maoiiCost_succ_sub`, `strictMono_maoiiCost`, `slotKernel`, `slotExpectationOp`, `thresholdPolicy`, `IsThresholdPolicy`, `IsIncreasingThresholdPolicy`, `thresholdKernel` |
| Sec. II-B (Remark 1), II-C & App. A–B (Lemmas 1–2, Eqs. (5)–(10)) | `Papers/arxiv_2102_03245/BeliefProcess.lean` | `sourceChainLaw`, `isMarkovChain_sourceChainLaw`, `condExp_eq_const_of_isMarkovChain`, `prob_eq_of_isMarkovChain`, `prob_estimateProcess_eq_beliefProcess`, `incorrectAgeRV`, `sourceChainLaw_incorrectAgeRV_zero`, `sourceChainLaw_incorrectAgeRV_mid`, `sourceChainLaw_incorrectAgeRV_top`, `integral_incorrectAgeRV_eq_maoiiCost` |
| Sec. III, IV-A & IV-B (Eqs. (11)–(16)) | `Papers/arxiv_2102_03245/CausalMDP.lean` | `SingleCausalPolicy`, `MultiCausalPolicy`, `IsInstantResourceFeasible`, `IsRelaxedResourceFeasible`, `singleCausalLongRunAvg`, `multiCausalLongRunCost`, `multiCausalLagrangian`, `multiCausalLagrangian_le_multiCausalLongRunCost`, `le_multiCausalLongRunCost_of_satisfiesACOE_bdd`, `le_multiCausalLongRunCost_of_satisfiesACOE_linear` |
| Sec. IV-C & App. D (Prop. 2, Eq. (26), Prop. 4, Eq. (29)) | `Papers/arxiv_2102_03245/StationaryThreshold.lean` | `thresholdStationaryWeight`, `thresholdStationaryPMF`, `invariant_thresholdStationaryPMF`, `unique_invariant_thresholdStationaryPMF`, `thresholdActiveAvg`, `tsum_thresholdStationaryWeight_boolInd`, `strictAnti_thresholdActiveAvg` |
| Sec. IV-B (Eq. (17)), IV-C (Eqs. (23)–(25), Defs. 2–3, Eq. (30)) & App. C, E (Lemma 4) | `Papers/arxiv_2102_03245/ThresholdOptimality.lean` | `valueIter`, `monotone_valueIter`, `strictMono_valueIter_succ`, `thresholdSteadyAvgCost`, `thresholdIntersection`, `thresholdGain`, `thresholdRelVal`, `isCanonicalPolicy_thresholdPolicy_one`, `isCanonicalPolicy_thresholdPolicy_succ`, `IsIndexable`, `whittleIndex` |
| Sec. IV-B (Prop. 1, Eq. (20)) & Sec. IV-C (Prop. 3 Eq. (27), Prop. 5, Thm. 2 Eq. (31) AoI) | `Papers/arxiv_2102_03245/ThresholdAoI.lean` | `aoiAvgCost`, `aoiAvgCost_eq_paper`, `thresholdSteadyAvgCost_aoiCost`, `aoiWhittleExpr`, `exists_optimal_increasingThreshold_aoi`, `isIndexable_aoiCost`, `whittleIndex_aoiCost` |
| Sec. IV-C (Prop. 3 Eq. (28), Thm. 2 Eq. (32) MAoII) & App. E (Lemma 5, Eqs. (52)–(57)) | `Papers/arxiv_2102_03245/MAoIIAverage.lean` | `maoiiAvgCost`, `thresholdSteadyAvgCost_maoiiCost`, `maoiiAvgCost_sub_paper`, `maoiiWhittleExpr`, `thresholdIntersection_maoiiCost`, `maoiiWhittleExpr_succ_sub`, `strictMono_maoiiWhittleExpr`, `maoiiWhittleLimit`, `tendsto_maoiiWhittleExpr` |
| Sec. IV-B & App. C (Thm. 1, Eq. (22)) & Sec. IV-C (Prop. 5, Thm. 2 Eq. (32) MAoII) | `Papers/arxiv_2102_03245/ThresholdMAoII.lean` | `exists_optimal_increasingThreshold_maoii`, `maoiiPassiveRelVal`, `isCanonicalPolicy_passive_maoii`, `passive_strictly_beats_threshold_of_whittleLimit_le`, `mem_passiveOptimalSetBdd_maoiiCost_iff`, `isIndexable_maoiiCost`, `whittleIndex_maoiiCost` |
| Sec. IV-C (Alg. 1) & Sec. V (Eqs. (33)–(35)) | `Papers/arxiv_2102_03245/WhittlePolicy.lean` | `selectTopWhittle`, `IsTopMSelection`, `whittleSchedulingPolicy`, `isInstantResourceFeasible_whittleSchedulingPolicy`, `multiCausalLongRunActive_whittleSchedulingPolicy`, `empiricalAoIIPMF`, `empiricalAoIIKernel` |
| Statement discrepancies & Sec. V Scenario 1 non-vacuity | `Papers/arxiv_2102_03245/Errata.lean` | `counterexample_maoiiCost_step_factor`, `counterexample_maoiiAvgCost_paper`, `counterexample_maoiiWhittleExpr_paper`, `counterexample_maoiiWhittleExpr_step_paper`, `counterexample_thresholdPolicy_above_whittleLimit`, `counterexample_increasingThresholdPolicy_above_whittleLimit`, `intended_domain_scenario1_witness` |
