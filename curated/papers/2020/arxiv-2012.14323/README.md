# Formalization of `arXiv:2012.14323v1`: Freshness-Optimal Caching for Information Updating Systems with Limited Cache Storage Capacity

## Formalization Notes

The notes below record mathematical statement discrepancies identified in compiled `arXiv:2012.14323v1` (`Freshness-2020-12-25.tex`), the amended formulations proved in Lean 4, and the corresponding machine-checked counterexamples in [`Counterexamples.lean`](Papers/arxiv_2012_14323/Counterexamples.lean).

### 1. One-Shot Water-Filling Formula Without Active-Set Pruning vs. Relay Budget (Section III.C eq. (11) & Appendix A eqs. (14)–(16))

- **Compiled source statement**: Theorem 1 eq. (11) (`Freshness-2020-12-25.tex`, lines 205–215) and Appendix A (`Freshness-2020-12-25.tex`, lines 547–563) express the optimal relay update rate in one-shot form as
  $$\lambda^*_{r_k, f_j} = \max\left\{\frac{\beta}{\alpha}\sqrt{\frac{\lambda_{u_i, f_j}\cdot\lambda_{r_0, f_j}}{\lambda_{u_i, f_j} + \lambda_{r_0, f_j}}} - \lambda_{r_0, f_j},\; 0\right\},$$
  with $\alpha = \sum_{j=1}^{T_k} \sqrt{\frac{\lambda_{u_i, f_j}\cdot\lambda_{r_0, f_j}}{\lambda_{u_i, f_j} + \lambda_{r_0, f_j}}}$ and $\beta = G_k + \sum_{j=1}^{T_k} \lambda_{r_0, f_j}$ summed over all $T_k$ files cached on relay $r_k$.
- **Note**: While Appendix A eq. (16) ($\lambda_{r_k, f_j} = \max\{\frac{1}{\sqrt{\delta}}\sqrt{\mu_j \lambda_{r_0, f_j}} - \lambda_{r_0, f_j}, 0\}$ for the true KKT multiplier $\delta > 0$, proved in `eq_max_of_isWaterFillingKKT`) holds unconditionally, solving $\sum_{j=1}^{T_k} \lambda^*_{r_k, f_j} = G_k$ for $\frac{1}{\sqrt{\delta}}$ without removing inactive files ($\lambda^*_{r_k, f_j} = 0$) from $(\alpha, \beta)$ strictly inflates the total allocated rate above $G_k$ whenever at least one file has $\frac{\beta}{\alpha}\sqrt{\mu_j \lambda_{r_0, f_j}} - \lambda_{r_0, f_j} < 0$.
- **Repair & Counterexample**: Iterative active-set pruning (Algorithm 1 / RUPA) is formalized in [`RupaAlgorithm.lean`](Papers/arxiv_2012_14323/RupaAlgorithm.lean) (`rupa`, `rupa_isWaterFillingKKT`, `rupa_isBudgetFeasible`, `rupa_isGlobalMax`), and [`Relaxation.lean`](Papers/arxiv_2012_14323/Relaxation.lean) proves that `unweightedRupaRates` reduces to eq. (11) when every cached file satisfies the strict interior positivity condition (`unweightedRupaRates_eq_closed_form`). In [`Counterexamples.lean`](Papers/arxiv_2012_14323/Counterexamples.lean), `erratum1_closed_form_exceeds_budget` exhibits a two-file instance (`err1Net`: $G_0 = 2$, $\lambda_u = \lambda_{r_0} = (2, 18)$) where eq. (11) yields $(7/2, 0)$ with sum $7/2 > 2$, whereas `unweightedRupaRates` satisfies the budget constraint $\le 2$.

### 2. Request-Probability Weighting in the Continuous Relaxation Upper Bound (Section III.C Theorem 1, eqs. (10)–(12), Algorithm 1 & Appendix A)

- **Compiled source statement**: Subproblem (10) (`Freshness-2020-12-25.tex`, lines 192–198) and Algorithm 1 (`Freshness-2020-12-25.tex`, lines 255–269) maximize $\sum_{j=1}^{T_k} \mu_j \frac{\lambda_{r_k, f_j}}{\lambda_{r_k, f_j} + \lambda_{r_0, f_j}}$ with $\mu_j = \frac{\lambda_{u_i, f_j}}{\lambda_{u_i, f_j} + \lambda_{r_0, f_j}}$, omitting the per-file request probability factor $p_{r_k, u_i} p_{u_i, f_j}$ (in Appendix A lines 569–577, $p_{r_k, u_i}$ is factored outside $\sum_{i=1}^M$ and $p_{u_i, f_j}$ is omitted from the per-relay maximization), and Theorem 1 states that substituting the resulting rates upper-bounds the AFOCUP objective (8).
- **Note**: When $p_{r_k, u_i} p_{u_i, f_j}$ varies across files cached on relay $r_k$, maximizing the unweighted sum of pair freshnesses need not maximize the probability-weighted AFOCUP objective on relay $r_k$, so `unweightedRupaRates` can fall strictly below feasible integer AFOCUP allocations.
- **Repair & Counterexample**: [`Relaxation.lean`](Papers/arxiv_2012_14323/Relaxation.lean) proves the general upper bound (`theorem1_weighted_upper_bound_of_assign`, `theorem1_weighted_upper_bound`, `optAFOCUP_le_optRelaxedAFOCUP`) using probability-weighted RUPA (`weightedRupaRates`, with weights $c_{k, f} = p_{r_k, u_f} p_{u_f, f} \mu_f$), and proves that `weightedRupaRates` coincides with `unweightedRupaRates` (and with eq. (11) in the interior regime) whenever $p_{r_k, u_g} p_{u_g, g}$ is constant across `relayFileSet N a k` (`weightedRupaRates_eq_unweightedRupaRates_of_uniform_prob`, `theorem1_uniform_prob_interior_closed_form`). In [`Counterexamples.lean`](Papers/arxiv_2012_14323/Counterexamples.lean), `erratum2_unweighted_rupa_violates_upper_bound` shows on `err2Net` ($p = (1/10, 9/10)$, $G_0 = 2$, $\lambda_u = \lambda_{r_0} = (2, 2)$) that `unweightedRupaRates` achieves $1/6$ while the feasible integer allocation $(0, 2)$ achieves $9/40 > 1/6$.

### 3. Dependence of Relaxed Freshness Coefficients on the Cache Placement `x` (Section III.C Theorem 1, eq. (12) & Section V)

- **Compiled source statement**: Theorem 1 (`Freshness-2020-12-25.tex`, lines 216–225) and Section V (`Freshness-2020-12-25.tex`, line 488) describe eq. (12) as a 0-1 integer linear programming model with objective $\frac{1}{M}\sum_{i=1}^M \sum_{f_j \in \mathcal{F}_{u_i}} p_{u_i, f_j} \sum_{k=1}^K p_{r_k, u_i} F^*_{r_k, u_i, f_j} x_{r_k, u_i, f_j}$.
- **Note**: For each relay $r_k$, the water-filling quantities $(\alpha, \beta)$ and optimal rate $\lambda^*_{r_k, f_j}$ depend on the subset of files co-cached at $r_k$, so $F^*_{r_k, u_i, f_j}$ is a function of the placement $x$ rather than a placement-independent linear coefficient.
- **Repair & Counterexample**: [`Relaxation.lean`](Papers/arxiv_2012_14323/Relaxation.lean) and [`GreedySearch.lean`](Papers/arxiv_2012_14323/GreedySearch.lean) parameterize `weightedRupaRates N a` and `unweightedRupaRates N a` explicitly by the placement `a : ιF → ιR` (alongside the constant-coefficient linear bound `afocupObj_le_linear_relaxation` obtained by $\lambda_{r_k, f_j} \le G_k$). In [`Counterexamples.lean`](Papers/arxiv_2012_14323/Counterexamples.lean), `erratum3_freshness_coefficient_depends_on_scheme` proves on `err3Net` ($K = 2, N = 2$) that the optimal freshness contribution of file `0` at relay `0` is $1/12$ when file `1` is co-cached at relay `0` versus $1/8$ when file `1` is cached at relay `1`.

### 4. Weak Compositions and Normalization in the Permutation-and-Composition Search (Section III.C `CS` & Algorithm 2)

- **Compiled source statement**: Section III.C (`Freshness-2020-12-25.tex`, lines 328–331) writes the composition set as $CS = \{(c_1, \dots, c_K) : \sum_{i=1}^K c_i = N, c_i \in \mathbb{Z}^+\}$ with strictly positive parts $c_i \ge 1$ and without writing $c_i \le C_i$ inside the set comprehension, and line 297 of Algorithm 2 omits the $1/M$ factor present in eqs. (1), (8), and (12).
- **Note**: Restricting to $c_k \ge 1$ excludes placements that leave a low-preference relay empty ($c_k = 0$), even when all network parameters and relay preferences are strictly positive; omitting $c_k \le C_k$ allows capacity-infeasible slices; and omitting $1/M$ scales the reported objective by $M$.
- **Repair & Counterexample**: [`GreedySearch.lean`](Papers/arxiv_2012_14323/GreedySearch.lean) defines `IsFeasibleComposition` via $0 \le c_k \le C_k$ and $\sum_{k=1}^K c_k = N$, bridges positive compositions to Mathlib's `Composition n`, proves exact surjectivity onto all capacity-feasible assignments (`exists_perm_comp_eq_assign`), and retains $1/M$ in `afocupObj`. In [`Counterexamples.lean`](Papers/arxiv_2012_14323/Counterexamples.lean), `erratum4_strict_positive_composition_excludes_optimal` proves on `err4Net` (with strictly positive relay preferences $p_{r_0, u_0} = 9/10$ and $p_{r_1, u_0} = 1/10$) that every strictly positive composition ($c = (1, 1)$) achieves at most $1/8$, whereas the feasible weak composition $c = (2, 0)$ achieves $3/20 > 1/8$.

## Source & Attribution

- **Title**: *Freshness-Optimal Caching for Information Updating Systems with Limited Cache Storage Capacity*
- **Author(s)**: Haibin Xie, Minquan Cheng, Yongbing Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2012.14323 (`arXiv:2012.14323v1`); arXiv cs.IT (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical model, freshness derivations, water-filling optimality theory, continuous relaxation bounds, combinatorial search decomposition, and comparative statics of **arXiv:2012.14323v1** (`Freshness-2020-12-25.tex`).

- **Statement discrepancies**: Four mathematical statement discrepancies in Section III.C and Appendix A (active-set pruning in the water-filling closed form, request-probability weighting in Theorem 1, co-caching nonlinearity in eq. (12), and zero-allowing capacity-bounded weak compositions in Algorithm 2) are repaired and paired with machine-checked counterexamples; see `## Formalization Notes`.
- **Numerical illustrations**: The $N = 10, K = 3, M = 4$ benchmark network and placement from Tables I and II are formalized as a concrete intended-domain witness in [`Counterexamples.lean`](Papers/arxiv_2012_14323/Counterexamples.lean), and the user/server update-rate monotonicity properties illustrated in Tables III–IV and Figs. 5–6 are proved generally for arbitrary networks. Empirical iteration-trace plots and the four-dataset popularity-variance illustration in Section IV (Figs. 3–4) are numerical simulation summaries rather than theorem statements.

## Module Structure

- [`Papers/arxiv_2012_14323.lean`](Papers/arxiv_2012_14323/): Root entry module re-exporting all formalization modules.
- [`Papers/arxiv_2012_14323/Defs.lean`](Papers/arxiv_2012_14323/Defs.lean):
  - `CacheNetwork`, `CacheNetwork.userFiles`, `CacheNetwork.userFileCount`, `CacheNetwork.userFileProb`: heterogeneous cache updating network with `ProbabilityTheory.IsProbDist` popularity and relay preference distributions.
  - `pairFreshness`, `freshnessCTMCGenerator`, `freshnessStationary_balance`, `meanStaleDuration_fixed_point`, `pairFreshness_eq_renewal_ratio`: pair freshness formula $F_{r_k, u_i, f_j} = \frac{\lambda_{u_i, f_j}}{\lambda_{u_i, f_j} + \lambda_{r_0, f_j}} \frac{\lambda_{r_k, f_j}}{\lambda_{r_k, f_j} + \lambda_{r_0, f_j}}$ (eq. (7)) verified via both stationary CTMC balance and the renewal-reward cycle ratio $\mathbb{E}[T]/\mathbb{E}[I]$.
  - `strictConcaveOn_pairFreshness_relay`, `strictMonoOn_pairFreshness_relay`, `mono_pairFreshness_user`, `anti_pairFreshness_server`, `isoFreshnessRate`, `isoFreshnessRate_strictAnti_user`, `isoFreshnessRate_strictMono_server`: strict concavity, rate monotonicity, and iso-freshness comparative statics (Fig. 2).
- [`Papers/arxiv_2012_14323/Schemes.lean`](Papers/arxiv_2012_14323/Schemes.lean):
  - `CacheNetwork.IsBinaryScheme`, `CacheNetwork.IsCapacityFeasible`, `CacheNetwork.schemeOfAssign`, `CacheNetwork.isBinaryScheme_schemeOfAssign_iff`, `CacheNetwork.exists_assign_eq_of_isBinaryScheme`: binary cache updating schemes and their bijection with capacity-feasible file-to-relay assignments.
  - `CacheNetwork.IsBudgetFeasibleRates`, `CacheNetwork.IsAFOCUPFeasible`, `CacheNetwork.afocupObj`, `afocupObj_mono_userRate`, `afocupObj_anti_serverRate`: integer AFOCUP formulation (eqs. (1)–(9)) and objective monotonicity.
  - `zipfFileProb`, `zipfFileProb_eq_finiteZipfMeasure_real`, `isProbDist_zipfFileProb`: finite Zipf popularity bridged to `TauCeti.Probability.finiteZipfNormalizer` and `TauCeti.Probability.finiteZipfMeasure`.
- [`Papers/arxiv_2012_14323/WaterFilling.lean`](Papers/arxiv_2012_14323/WaterFilling.lean):
  - `allocObjective`, `IsBudgetFeasible`, `allocProgram`, `IsWaterFillingKKT`, `isKKTPoint_allocProgram_of_isWaterFillingKKT`: separable hyperbolic allocation subproblem (eq. (10)) and KKT conditions bridged to `Optimization.NonlinearProgram.IsKKTPoint`.
  - `allocObjective_le_of_isWaterFillingKKT`, `eq_of_isWaterFillingKKT_of_pos`, `eq_max_of_isWaterFillingKKT`: global optimality, uniqueness, and exact coordinatewise water-filling threshold formula (Appendix A eqs. (13)–(16)).
- [`Papers/arxiv_2012_14323/RupaAlgorithm.lean`](Papers/arxiv_2012_14323/RupaAlgorithm.lean):
  - `rupaSortedList`, `rupaLoop`, `rupa`, `rupa_isWaterFillingKKT`, `rupa_isBudgetFeasible`, `rupa_isGlobalMax`, `rupa_sum_eq_of_exists_pos`: Algorithm 1 (RUPA) active-set water-filling algorithm, KKT satisfaction, global optimality, and budget saturation.
  - `rupa_const_mul_eq`, `rupa_closed_form_of_interior`: positive scalar weight invariance and exact reduction to the one-shot closed form in the strict interior regime.
- [`Papers/arxiv_2012_14323/Relaxation.lean`](Papers/arxiv_2012_14323/Relaxation.lean):
  - `weightedRupaRates`, `unweightedRupaRates`, `theorem1_weighted_upper_bound`, `optAFOCUP_le_optRelaxedAFOCUP`: per-relay RUPA rate policies and amended Theorem 1 global upper bounds.
  - `weightedRupaRates_eq_unweightedRupaRates_of_uniform_prob`, `unweightedRupaRates_eq_closed_form`, `theorem1_uniform_prob_interior_closed_form`: exact coincidence with eq. (11) under uniform per-relay request probabilities and interior positivity.
  - `afocupObj_le_linear_relaxation`, `optAFOCUP_mono_userRate`, `optAFOCUP_anti_serverRate`, `weightedRupaObj_mono_userRate`, `weightedRupaObj_anti_serverRate`: constant-coefficient linear bound and optimal-value comparative statics.
- [`Papers/arxiv_2012_14323/GreedySearch.lean`](Papers/arxiv_2012_14323/GreedySearch.lean):
  - `IsFeasibleComposition`, `isFeasibleComposition_of_composition`, `exists_composition_of_pos_isFeasibleComposition`, `exists_isFeasibleComposition_iff`: capacity-bounded weak compositions, bridge to `Composition`, and capacity feasibility criterion $n \le \sum_k C_k$.
  - `sliceAssign`, `exists_perm_comp_eq_assign`, `greedySearchValue`, `le_greedySearchValue`, `exists_maximizer_greedySearchValue`, `afocupObj_le_greedySearchValue_weighted`: Algorithm 2 decomposition over `Equiv.Perm (Fin n)` and weak compositions, attainment, and global optimality.
- [`Papers/arxiv_2012_14323/Counterexamples.lean`](Papers/arxiv_2012_14323/Counterexamples.lean):
  - `tableINetwork`, `tableIAssign`, `tableIIntRates`, `tableI_joint_satisfiability`: concrete 10-file, 3-relay, 4-user benchmark witness from Tables I and II.
  - `erratum1_closed_form_exceeds_budget`, `erratum2_unweighted_rupa_violates_upper_bound`, `erratum3_freshness_coefficient_depends_on_scheme`, `erratum4_strict_positive_composition_excludes_optimal`: counterexamples for `## Formalization Notes`.
