# Lean 4 Formalization of *How catastrophic can catastrophic forgetting be in linear regression?*

Lean 4 formalization of *How catastrophic can catastrophic forgetting be in linear regression?* by
Itay Evron, Edward Moroshko, Rachel Ward, Nati Srebro, and Daniel Soudry (`arXiv:2205.09588v1`,
COLT 2022), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; zero
external megatheorems). Every compiled definition, lemma, proposition, theorem, corollary, and remark
from `arXiv:2205.09588v1` is proved inside `namespace Papers.arxiv_2205_09588`, with three source
statement discrepancies documented and repaired (alongside standard-Lean-axiom counterexamples) in
`## Formalization Notes`.

## Formalization Notes

The notes below record discrepancies encountered while formalizing *How catastrophic can
catastrophic forgetting be in linear regression?* by Itay Evron, Edward Moroshko, Rachel Ward,
Nati Srebro, and Daniel Soudry (`arXiv:2205.09588v1`). All counterexamples and amended statements
below are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Vector vs. Operator-Norm Supremum in Eq. (`eq:forgetting-projection`)

- **Source location**: `03_forgetting.tex:195–217`, Eq. (`eq:forgetting-projection`).
- **Note**: The paper writes
  $$\sup_{\mathcal{S} \in \mathcal{S}_T} F_{\tau, \mathcal{S}}(k) = \sup_{P_1,\dots,P_T} \frac{1}{k} \sum_{t=1}^k \|(I - P_{\tau(t)}) P_{\tau(k)} \cdots P_{\tau(1)}\|^2,$$
  moving the supremum over unit vectors $\mathbf{w}^\star$ inside the sum over iterations $t = 1, \dots, k$.
  While the left-hand side is bounded above by the right-hand side (`Papers.arxiv_2205_09588.worstCaseForgetting_le_opNorm_sum`),
  strict inequality can occur when distinct terms in the sum attain their operator norms at different unit vectors.
- **Counterexample**: `Papers.arxiv_2205_09588.worstCaseForgetting_identity_three_lt_opNorm_sup`
  (combining `Papers.arxiv_2205_09588.worstCaseForgetting_identity_three_le` and
  `Papers.arxiv_2205_09588.opNorm_sup_identity_three_ge`) proves for ambient dimension `d = 4`,
  `T = 3` tasks, `k = 3` steps, and `τ = identityOrdering` that
  $$\sup_{\mathcal{S} \in \mathcal{S}_3} F_{\tau,\mathcal{S}}(3) \le \frac{7}{32} = \frac{42}{192} < \frac{43}{192} \le \sup_{P_1, P_2, P_3} \frac{1}{3} \sum_{t=1}^3 \|(I - P_t) P_3 P_2 P_1\|^2.$$
- **Formalized statement**: `Papers.arxiv_2205_09588.worstCaseForgetting_eq_vector_sup`
  establishes the exact identity with the supremum over unit vectors `‖w‖ ≤ 1` outside the average:
  `worstCaseForgetting d τ k = sSup {r | ∃ P w, ‖w‖ ≤ 1 ∧ r = k⁻¹ ∑ t, ‖(I - P (τ t)) (P_{τ(k)}⋯P_{τ(1)} w)‖²}`.

### 2. Negative Eigenvalues in Symmetric Cyclic Products (`lem:dimension_independent`, Part 10e)

- **Source location**: `93a_general_UB.tex:76–80, 1271–1293`,
  Lemma `lem:dimension_independent`, item `lem:T_over_n_norm` ("Moreover, when $\mathbf{M}$ is *symmetric*, we have $\|\mathbf{M}^{n-1} - \mathbf{M}^n\| \le \frac{1}{e(n-1)}$").
- **Note**: The proof argues that for a symmetric cyclic projection product $M = P_T \cdots P_1$,
  its eigenvalues $\lambda_i \in [-1, 1]$ satisfy $\max_i (\lambda_i^{n-1}(1 - \lambda_i)) \le \frac{1}{e(n-1)}$.
  Because $\lambda_i$ can be negative (even when $M$ is a symmetric product of orthogonal projections),
  $|\lambda_i^{n-1}(1 - \lambda_i)| = |\lambda_i|^{n-1}(1 + |\lambda_i|)$ is not bounded by $\frac{1}{e(n-1)}$;
  for instance, $\lambda = -3/4$ at $n = 2$ gives $|-3/4 \cdot 7/4| = 21/16 > e^{-1}$.
- **Counterexample**: `Papers.arxiv_2205_09588.exists_counterexample_symmetric_cyclic_diff_norm`
  constructs `T = 7` one-dimensional orthogonal projections in `d = 2` whose cyclic product `M` is
  self-adjoint with an eigenvalue `-27/64`, giving `‖M^1 - M^2‖ = 2457 / 4096 > e⁻¹`.
- **Amended formulations and downstream proof**:
  - `Papers.arxiv_2205_09588.norm_pow_sub_succ_le_inv_e_of_posSemidef` proves
    `‖M^{n-1} - M^n‖ ≤ (e (n - 1))⁻¹` under the additional hypothesis that `M` is positive semidefinite.
  - `Papers.arxiv_2205_09588.norm_sq_pow_sub_succ_le_inv_e_of_isSelfAdjoint` and
    `Papers.arxiv_2205_09588.norm_pow_apply_sq_sub_succ_le_inv_e_of_isSelfAdjoint` apply the positive
    semidefinite spectral bound to `M²`, yielding `‖M^{2(n-1)} - M^{2n}‖ ≤ (e (n - 1))⁻¹` and
    `‖M^n u‖² - ‖M^{n+1} u‖² ≤ (e n)⁻¹` for every self-adjoint contraction `M` and `‖u‖ ≤ 1`.
  - Using the quadratic-form bound directly, `Papers.arxiv_2205_09588.forgetting_cyclic_le_of_isSelfAdjoint`
    and `Papers.arxiv_2205_09588.symmetricCyclicWorstCase_isTheta` preserve the full downstream
    `O(T² / (e k))` upper bound and `Θ(T² / k)` worst-case rate of Theorem `thm:worst_case_T3`.

### 3. Rank Constraint Boundary Cases in `thm:worst_case_T3`

- **Source location**: `05_alternating.tex:337–365` and
  `93_sec5.tex:220–248`, Theorem `thm:worst_case_T3`.
- **Note**: The displayed inequality writes
  $$\frac{T^2}{24ek} \le \sup_{\substack{\mathcal{S} \in \mathcal{S}_{T \ge 3}: \\ \forall m:\, \mathrm{rank}(X_m) \le r_{\max}}} F_{\tau, \mathcal{S}}(k) \le \min\left\{\frac{T^2}{\sqrt{k}}, \frac{T^2(d - r_{\max})}{2k}\right\}$$
  without restricting `r_max` to `1 ≤ r_max < d` or matching `max_m rank(X_m) = r_max`.
  - At `r_max = d`, the second term in the `min` vanishes so the right-hand side is `0`, while
    rank-`1` collections satisfying `rank(X_m) ≤ d` still achieve forgetting at least `T² / (24 e k) > 0`.
  - At `r_max = 0`, every task matrix is zero so the supremum is `0 < T² / (24 e k)`.
- **Counterexamples**:
  - `Papers.arxiv_2205_09588.exists_counterexample_worst_case_T3_rank_eq_dim` proves that at
    `r_max = d` (for every `d ≥ 2`, `T ≥ 3`, `n ≥ T`, `k = n T`), the printed RHS is `0` while the
    constrained supremum is at least `T² / (24 e k) > 0`.
  - `Papers.arxiv_2205_09588.exists_counterexample_worst_case_T3_rank_zero` (using
    `Papers.arxiv_2205_09588.sSup_forgetting_cyclic_rank_zero_eq_zero`) proves that at `r_max = 0`
    the constrained supremum equals `0 < T² / (24 e k)`.
- **Amended formulations**:
  - `Papers.arxiv_2205_09588.thm_worst_case_T3_repaired` proves both inequalities under the exact
    constraint `maxRank S = r_max` for `1 ≤ r_max < d` (and `d ≥ 2`, `T ≥ 3`, `n ≥ T`).
  - `Papers.arxiv_2205_09588.worstCaseForgetting_cyclic_bounds` states the unconstrained bounds
    `T² / (24 e (n T)) ≤ worstCaseForgetting d (cyclicOrdering T _) (n * T) ≤ T² / √(n T)` for `d ≥ 2`.

### 4. Minor Index Notation in Appendix Recall of `thm:worst_case_T3`

- **Source location**: `93_sec5.tex:274` vs.
  `05_alternating.tex:368`.
- **Note**: In `05_alternating.tex:368`, the back-and-forth symmetry example matches tasks `m` and
  `T - m + 1` (for 1-indexed `m ∈ {1, ..., T}`), whereas the recalled theorem in `93_sec5.tex:274`
  prints `T - m`. The formalization uses the 0-indexed palindrome `Fin.rev m` (`T - 1 - m`) matching
  `05_alternating.tex:368` in `Papers.arxiv_2205_09588.backAndForthAngle` and
  `Papers.arxiv_2205_09588.backAndForthSup`.

## Source & Attribution

- **Title**: *How catastrophic can catastrophic forgetting be in linear regression?*
- **Author(s)**: Itay Evron, Edward Moroshko, Rachel Ward, Nati Srebro, Daniel Soudry
- **Copyright**: Copyright © 2022 Itay Evron, Edward Moroshko, Rachel Ward, Nati Srebro, Daniel Soudry (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09588 (`arXiv:2205.09588v1`); 35th Annual Conference on Learning Theory (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Parameter space `EuclideanSpace ℝ (Fin d)`, design matrices in
  `Matrix (Fin n) (Fin d) ℝ` under the spectral operator norm (`Matrix.Norms.L2Operator`),
  Moore–Penrose pseudoinverse `ContinuousLinearMap.moorePenrose`, orthogonal projections
  `Submodule.starProjection`, principal cosines `Submodule.principalCosines`, Friedrichs dual cosine
  `Submodule.friedrichsDualCosine`, and i.i.d. uniform task orderings via `Measure.infinitePi`.
- **Source statement discrepancies (repaired)**: Three source discrepancies—Eq. (`eq:forgetting-projection`),
  part 10e of `lem:dimension_independent` on symmetric non-PSD cyclic operators, and the rank-boundary
  conditions `r_max ∈ {0, d}` in `thm:worst_case_T3`—are formalized with explicit counterexamples and
  sharp amended theorems; see `## Formalization Notes` for full details.

## Module Map

| Module | Contents | Source Sections / Labels |
|:--- |:--- |:--- |
| `Papers/arxiv_2205_09588.lean` | Top-level module re-exporting all 11 submodules | `01_main.tex` |
| `Papers/arxiv_2205_09588/Defs.lean` | Setting, `RegressionTask`, `taskCollectionSet`, `fitStep`, `iterate`, `forgetting`, `worstCaseForgetting`, `minNormSolution`, `expectedForgetting`, averaged iterates | `02_setting.tex`, `05b_other_orderings.tex`, `90_supplement.tex` |
| `Papers/arxiv_2205_09588/ForgettingDynamics.lean` | Projective error recurrence, total contraction, SVD projection corollary, `lem:square_ineq`, `lem:forgetting_lower_bound`, rank-1 SGD step, repaired vector-supremum Eq. (`eq:forgetting-projection`) | `03_forgetting.tex`, `02_setting.tex`, `90_supplement.tex`, `90c_forgetting.tex` |
| `Papers/arxiv_2205_09588/ProjectionProperties.lean` | Spectral-norm properties (`prop:norms` 1–6), orthogonal projection properties (`prop:projections` 1–7), `d = 4, T = 3, k = 3` counterexample to printed Eq. (`eq:forgetting-projection`) | `90_supplement.tex`, `03_forgetting.tex` |
| `Papers/arxiv_2205_09588/PrincipalAngles.lean` | Task principal cosines, Björck–Golub variational characterization, `clm:same_angles`, `lem:principal_form`, Friedrichs cosine, Kayalar–Weinert identity | `90b_principal.tex`, `05_alternating.tex` |
| `Papers/arxiv_2205_09588/MaximalForgetting.lean` | Arbitrary-ordering adversarial construction, `thm:worst_case` (`1 - sup F = O(1/√k)`), `d ≤ 1` sharpness | `04b_maximal_forgetting.tex`, `92_sec4.tex` |
| `Papers/arxiv_2205_09588/CyclicUpperBounds.lean` | Telescoping identities (`clm:identity_trick`, `cor:vec_property`), `lem:dimension_independent` (10a–10e) + `d = 2, T = 7` counterexample & PSD/squared repairs, `lem:rank_dependent_bound` | `93a_general_UB.tex` |
| `Papers/arxiv_2205_09588/TwoTasksNoForgetting.lean` | Zero-forgetting `TFAE` (`thm:noforgetting`), 4 sufficient conditions, Doan et al. bound & 4D witness, `thm:2_tasks_distance` | `04_non_alternating.tex`, `92_sec4.tex`, `05_alternating.tex` |
| `Papers/arxiv_2205_09588/TwoTasks.lean` | Two-task cyclic residual bound (`lem:2_tasks_forgetting`), exact worst-case formula & `O(k⁻³)` rate (`thm:2_tasks_worst_forgetting`), `IsNotCatastrophicForgetting` | `05_alternating.tex`, `93_sec5.tex` |
| `Papers/arxiv_2205_09588/CyclicManyTasks.lean` | Cyclic bounds `min{T²/√k, T²(d - r_max)/(2k)}`, self-adjoint `O(T²/(ek))` bound, back-and-forth lower bound `T²/(24ek)`, `thm:worst_case_T3` repair + `r_max ∈ {0, d}` counterexamples, `Θ(T²/k)` rate | `05_alternating.tex`, `93a_general_UB.tex`, `93_sec5.tex` |
| `Papers/arxiv_2205_09588/RandomTraceBounds.lean` | Average rank `avgRank`, trace projection inequalities, finite-prefix pushforward bridge for `uniformTaskOrderingMeasure`, random product trace bound | `05b_other_orderings.tex`, `94_sec6.tex` |
| `Papers/arxiv_2205_09588/RandomAndAverage.lean` | `thm:expected_forgetting` (`9(d - r̄)/k`), rank-1 SGD remark, cyclic & random average-iterate bounds (`rmrk:average_iterate` / Appendix E), joint non-vacuity witness (`d = 2, T = 3`) | `05b_other_orderings.tex`, `94_sec6.tex`, `95_average_iterate.tex` |

## Key Theorems Summary

- **Update & Forgetting Dynamics**: `Papers.arxiv_2205_09588.fitStep_isUniqueMinDist`,
  `Papers.arxiv_2205_09588.iterate_sub_eq_neg_iterNullProj`,
  `Papers.arxiv_2205_09588.forgetting_eq_sum_opMap_iterNullProj`,
  `Papers.arxiv_2205_09588.worstCaseForgetting_eq_vector_sup` (repaired Eq. (`eq:forgetting-projection`)),
  and `Papers.arxiv_2205_09588.worstCaseForgetting_identity_three_lt_opNorm_sup` (Note 1 counterexample).
- **Arbitrary Orderings**: `Papers.arxiv_2205_09588.noForgetting_two_tasks_tfae` (`thm:noforgetting`),
  `Papers.arxiv_2205_09588.forgetting_identity_two_le_doan` / `exists_doan_loose_witness`,
  `Papers.arxiv_2205_09588.one_sub_worstCaseForgetting_identity_isBigO`, and
  `Papers.arxiv_2205_09588.tendsto_worstCaseForgetting_identity_one` (`thm:worst_case`).
- **Cyclic Orderings (`T = 2` and `T ≥ 3`)**: `Papers.arxiv_2205_09588.norm_iterate_cyclic_two_sub_le`
  (`thm:2_tasks_distance`), `Papers.arxiv_2205_09588.forgetting_cyclic_two_le` (`lem:2_tasks_forgetting`),
  `Papers.arxiv_2205_09588.worstCaseForgetting_cyclic_two_eq` / `worstCaseForgetting_cyclic_two_asymptotics`
  (`thm:2_tasks_worst_forgetting`), `Papers.arxiv_2205_09588.exists_counterexample_symmetric_cyclic_diff_norm`
  (Note 2 counterexample) with spectral repairs `norm_pow_sub_succ_le_inv_e_of_posSemidef` /
  `norm_pow_apply_sq_sub_succ_le_inv_e_of_isSelfAdjoint`,
  `Papers.arxiv_2205_09588.thm_worst_case_T3_repaired`,
  `Papers.arxiv_2205_09588.exists_counterexample_worst_case_T3_rank_eq_dim` / `_rank_zero` (Note 3
  counterexamples), and `Papers.arxiv_2205_09588.symmetricCyclicWorstCase_isTheta` (`Θ(T²/k)`).
- **Random Orderings & Average Iterates**: `Papers.arxiv_2205_09588.expectedForgetting_le`,
  `Papers.arxiv_2205_09588.sSup_expectedForgetting_le` (`thm:expected_forgetting`),
  `Papers.arxiv_2205_09588.expectedForgetting_le_of_numSamples_eq_one`,
  `Papers.arxiv_2205_09588.collectionLoss_cycleAverageIterate_le`,
  `Papers.arxiv_2205_09588.expected_collectionLoss_averageIterate_le`, and
  `Papers.arxiv_2205_09588.exists_admissibleCollection_nontrivial_average`.
