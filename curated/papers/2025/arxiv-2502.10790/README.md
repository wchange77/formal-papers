# *Which Features are Best for Successor Features?* (`arXiv:2502.10790v1`)

Lean 4 formalization of Yann Ollivier, *Which Features are Best for Successor Features?* (`arXiv:2502.10790v1`).

## Formalization Notes

The following discrepancies in `whylowfreq.tex` (`arXiv:2502.10790v1`) were identified during formalization and repaired in the corresponding Lean 4 statements. Compiling counterexamples showing that the literal source formulas do not hold under all standing assumptions are formalized in [`ErrataCounterexamples.lean`](Papers/arxiv_2502_10790/ErrataCounterexamples.lean).

### 1. Non-recursive Bellman equation typo in Regularized Successor Features (Definition 4)

- **Source location**: `whylowfreq.tex` (`arXiv:2502.10790v1`), Definition 4 (line 595):
  > "... namely, $\psi$ solves the vector-valued Bellman equation $\psi = \phi + \gamma P_{\pi_0} \phi$."
- **Note**: The discounted Neumann series $\psi(s_0, a_0) = \mathbb{E}[\sum_{t \ge 0} \gamma^t \phi(s_t, a_t) \mid s_0, a_0, \pi_0]$ on line 590–592 solves the fixed-point Bellman equation $\psi = \phi + \gamma P_{\pi_0} \psi$ (with $\psi$, rather than $\phi$, on the right-hand side).
- **Counterexample**: [`successorFeatureMap_lazyP_ne_nonrecursive_bellman`](Papers/arxiv_2502_10790/ErrataCounterexamples.lean#L226-L238) constructs a lazy two-state, two-action ergodic MDP `(lazyP, unifPi)` with stationary distribution `unifRho`, discount $\gamma = 1/2$, and $L^2(\rho)$-orthonormal state feature `stateFeature`, and proves $\psi \neq \phi + \frac{1}{2} P_{\pi_0} \phi$.
- **Formalized statement**: [`successorFeatureMap_bellman_eq`](Papers/arxiv_2502_10790/SuccessorFeatures.lean#L123-L131) proves $\psi = \phi + \gamma P_{\pi_0} \psi$ (`laplacian P γ π₀ * ψ = Φ`).

### 2. Omitted factor of $1/2$ in the expected regularized return expansion (Theorem 8)

- **Source location**: `whylowfreq.tex` (`arXiv:2502.10790v1`), Theorem 8 (lines 905–908 and 913–920):
  - Gaussian and goal-reaching models (line 906):
    $$\mathbb{E}_r[G^{\hat\pi}_r] = \mathbb{E}_r[G^{\pi_0}_r] + \frac{1}{T(1-\gamma)} \mathrm{Tr}(\phi^\top \mathcal{A}_{\pi_0} \phi) + O(1/T^2),$$
  - Scattered reward model (lines 914–919):
    $$\mathbb{E}_r[G^{\hat\pi}_r] = \mathbb{E}_r[G^{\pi_0}_r] + \frac{1}{T(1-\gamma)}\Big(\kappa(\mu^2+\sigma^2)\mathrm{Tr}(\phi^\top \mathcal{A}_{\pi_0} \phi) - (\kappa\mu)^2 \phi_{\mathrm{cst}}^\top \mathcal{A}_{\pi_0} \phi_{\mathrm{cst}}\Big) + O(1/T^2).$$
- **Note**: Theorem 2 (line 483) and the proof of Theorem 8 (line 1412, lines 1419–1421) carry the leading prefactor $\frac{1}{2T(1-\gamma)}$:
  $$G^{\hat\pi}_r = G^{\pi_0}_r + \frac{1}{2T(1-\gamma)}\left(\norm{Q^{\pi_0}_r}_A^2 - \norm{\hat Q - Q^{\pi_0}_r}_A^2\right) + O(1/T^2).$$
  The factor of $1/2$ was omitted when transcribing the leading coefficient from line 1412 into lines 906 and 915 of Theorem 8. (Note that Corollary 9 is unaffected because the positive constant scaling factor $1/2$ does not alter maximization of the trace.)
- **Counterexamples**: On the uniform two-state, two-action ergodic MDP `(unifP, unifPi, unifRho)` at $\gamma = 1/2$ with $L^2(\rho)$-orthonormal action feature `actionFeature`, the three theorems
  - [`not_isBigO_gaussianReward_omittedHalfFactor`](Papers/arxiv_2502_10790/ErrataCounterexamples.lean#L733-L766),
  - [`not_isBigO_goalReward_omittedHalfFactor`](Papers/arxiv_2502_10790/ErrataCounterexamples.lean#L770-L798), and
  - [`not_isBigO_scatteredReward_dirac_omittedHalfFactor`](Papers/arxiv_2502_10790/ErrataCounterexamples.lean#L803-L856)
  prove that the residual against the $\frac{1}{T(1-\gamma)}$ coefficient (without $1/2$) is not $O(1/T^2)$ as $T \to \infty$ for any of the three reward models.
- **Amended statements**: [`gaussianReward_expected_regularizedReturn_rsfPolicy_isBigO`](Papers/arxiv_2502_10790/FeatureReturnOptimality.lean#L628-L647), [`goalReward_expected_regularizedReturn_rsfPolicy_isBigO`](Papers/arxiv_2502_10790/FeatureReturnOptimality.lean#L684-L703), and [`scatteredReward_expected_regularizedReturn_rsfPolicy_isBigO`](Papers/arxiv_2502_10790/FeatureReturnOptimality.lean#L776-L801) (along with their general linearly independent versions) prove the $O(1/T^2)$ expansion with the exact prefactor $\frac{1}{2T(1-\gamma)}$.

### 3. Implicit finite third-moment assumption for scattered rewards (Theorem 8)

- **Source location**: `whylowfreq.tex` (`arXiv:2502.10790v1`), Section 3 (lines 728–730) and Theorem 8 (lines 910–920):
  > "... We also fix some arbitrary distribution $p_w$ over $\mathbb{R}$ with some mean $\mu$ and variance $\sigma^2 \ge 0$, e.g., a Gaussian."
- **Note**: For a fixed reward $r$, Theorem 2 gives a remainder bound of order $C(\norm{Q}_A, \norm{r}) / T^2$ whose coefficient scales cubically in $\norm{r}$ (`abs_regularizedReturn_boltzmannPolicy_sub_le`), since the Taylor remainder in softmax KL and value perturbation involves cubic terms in $r / T$. Consequently, taking the expectation $\mathbb{E}_r[\cdot]$ while preserving an $O(1/T^2)$ remainder error requires finite third moment $\mathbb{E}_{p_w}[|w|^3] < \infty$ on the scattered weight distribution $p_w$, whereas finite mean and finite variance ($\mathbb{E}_{p_w}[w^2] < \infty$) alone are insufficient even with the repaired coefficient $\frac{1}{2T(1-\gamma)}$.
- **Counterexample**: [`heavyWeightMeasure`](Papers/arxiv_2502_10790/ErrataCounterexamples.lean#L864-L866) defines the discrete probability law on $\{3^m : m \in \mathbb{N}\}$ with weights $\frac{15}{16}\cdot 16^{-m}$, proved to have finite second moment ([`integrable_sq_heavyWeightMeasure`](Papers/arxiv_2502_10790/ErrataCounterexamples.lean#L890-L906)) and infinite absolute third moment ([`not_integrable_abs_cube_heavyWeightMeasure`](Papers/arxiv_2502_10790/ErrataCounterexamples.lean#L909-L931)). On `(unifP, unifPi, unifRho)` at $\gamma = 1/2$ with intensity $\kappa = 1$ and feature `actionFeature`, [`not_isBigO_scatteredReward_heavyWeight`](Papers/arxiv_2502_10790/ErrataCounterexamples.lean#L945-L1177) proves that the expected return minus the $\frac{1}{2T(1-\gamma)}$ leading term fails to be $O(1/T^2)$ as $T \to \infty$.
- **Amended statements**: [`scatteredReward_expected_regularizedReturn_rsfPolicy_isBigO_of_linearIndependent`](Papers/arxiv_2502_10790/FeatureReturnOptimality.lean#L733-L769), [`scatteredReward_expected_regularizedReturn_rsfPolicy_isBigO`](Papers/arxiv_2502_10790/FeatureReturnOptimality.lean#L776-L801), and [`scatteredReward_optimalKernelFeatures_maximizes_expected_return_gain`](Papers/arxiv_2502_10790/FeatureReturnOptimality.lean#L986-L1071) include the explicit hypothesis `Integrable (fun w : ℝ ↦ |w| ^ 3) pw`.

## Source & Attribution

- **Title**: *Which Features are Best for Successor Features?*
- **Author(s)**: Yann Ollivier
- **Copyright**: Copyright © 2025 Yann Ollivier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10790 (`arXiv:2502.10790v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in the compiled preprint (`whylowfreq.tex`) are formalized in Lean 4 inside `namespace Papers.arxiv_2502_10790`, and **every declaration is proved entirely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three minor source discrepancies identified during formalization (a non-recursive Bellman equation typo in Definition 4, an omitted factor of $1/2$ in Theorem 8 across all three reward models, and an implicit finite third-moment hypothesis for the scattered-reward asymptotic remainder in Theorem 8) are documented with explicit compiling counterexamples in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2502_10790/ErrataCounterexamples.lean); the corresponding theorems formalize the mathematically amended statements.

## Module Overview

- [`Papers/arxiv_2502_10790.lean`](Papers/arxiv_2502_10790/): Umbrella module exporting all ten submodules.
- [`MdpNotation.lean`](Papers/arxiv_2502_10790/MdpNotation.lean): Finite MDPs on canonical `ProbabilityTheory.IsMDPTransitionKernel` and `ProbabilityTheory.IsStochasticMatrix`, state-action transitions $P_\pi = P \pi$, discounted Laplacians $\Delta = I - \gamma P_{\pi_0}$, $Q$/$V$/$A$-functions, stationary distribution $\rho$, and state marginal $\rho_S$.
- [`L2RhoAndLaplacian.lean`](Papers/arxiv_2502_10790/L2RhoAndLaplacian.lean): Diagonal density matrices $\mathrm{diag}(\rho)$, $L^2(\rho)$ inner product and adjoints $M^\ast = \mathrm{diag}(\rho)^{-1} M^\top \mathrm{diag}(\rho)$, advantage seminorm $\norm{\cdot}_A$, zero-mean subspace $L^2_0(\rho)$, and $\gamma = 1$ Laplacian inverse via `IsUnichain.deviationMatrix`.
- [`AdvantageKernel.lean`](Papers/arxiv_2502_10790/AdvantageKernel.lean): Advantage kernel $\mathcal{A}_\pi$ (`advantageKernel`), nullspace on constant rewards (`advantageKernel_mulVec_one`), $L^2(\rho)$-orthonormal frames and orthogonal projectors $\Pi$, and Ky Fan spectral optimality (`trace_orthonormal_quad_le_sum_kernelEigenvalues`).
- [`BoltzmannTaylor.lean`](Papers/arxiv_2502_10790/BoltzmannTaylor.lean): Boltzmann policy $\mathrm{Bolt}_{\pi_0}(f)$, KL penalty on `InformationTheory.discreteKLDiv`, regularized reward/return $G^\pi_r$ (`regularizedReturn`), Gibbs variational principle, and non-asymptotic softmax Taylor bounds (`expected_klPenalty_boltzmannPolicy_isBigO`).
- [`BoltzmannReturn.lean`](Papers/arxiv_2502_10790/BoltzmannReturn.lean): Asymptotic $O(1/T^2)$ expansion of $G^{\mathrm{Bolt}_{\pi_0}(\hat Q)}_r$ (`regularizedReturn_boltzmannPolicy_isBigO`), tilted soft Bellman contraction, existence of exact regularized-optimal policies, and $O(1/T^2)$ optimality of $\mathrm{Bolt}_{\pi_0}(Q^{\pi_0}_r)$ over all stochastic policies (`regularizedOptGap_boltzmannPolicy_qValue_isBigO`).
- [`RewardModels.lean`](Papers/arxiv_2502_10790/RewardModels.lean): Random Gaussian white-noise measure (`gaussianRewardMeasure`), goal-reaching Dirac measure (`goalRewardMeasure`), and compound-Poisson scattered reward measure (`scatteredRewardMeasure`), with second-moment matrices (`gaussianReward_secondMoment`, `goalReward_secondMoment`, `scatteredReward_secondMoment`) and square/cube norm integrability.
- [`SuccessorFeatures.lean`](Papers/arxiv_2502_10790/SuccessorFeatures.lean): Regularized successor features (`successorFeatureMap`, `rsfWeight`, `rsfQHat`, `rsfPolicy`), change-of-basis invariance, $O(1/T^2)$ span optimality (`regularizedOptGap_rsfPolicy_isBigO_of_mem_span`), and feature-independence of expected $L^2(\rho)$ Bellman gaps (`gaussianReward_expected_bellmanGap_rsfQHat`, `goalReward_expected_bellmanGap_rsfQHat`, and universal successor feature variants `*_usfQHat`).
- [`DeterministicOptimal.lean`](Papers/arxiv_2502_10790/DeterministicOptimal.lean): Deterministic MDP characterizations (`IsDeterministicMDP`), advantage-norm / Laplacian identities (`advNormSq_eq_sub_stateActionTransition_of_isDeterministicMDP`, `advNormSq_eq_laplacian_of_isDeterministicMDP`), Dirichlet form decomposition, explicit optimal-feature spectral theorems for $\gamma = 1$ (`trace_le_trace_optimalKernelFeatures_symLaplacianOneInv`), $\gamma = 0$ (`trace_advantageKernel_zero_eq_sum_one_sub_smallest`), and $0 < \gamma < 1$ (`trace_advantageKernel_le_trace_optimalKernelFeatures_detGenOperator`), plus reversibility equivalence and a non-reversible deterministic 3-state counterexample (`symLaplacianOneInv_nonrev_not_commute`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2502_10790/ErrataCounterexamples.lean): Explicit two-state, two-action ergodic MDP counterexamples verifying all three statement discrepancies documented in `## Formalization Notes`.
- [`FeatureReturnOptimality.lean`](Papers/arxiv_2502_10790/FeatureReturnOptimality.lean): Expected regularized return asymptotics across all three reward models (`*_expected_regularizedReturn_rsfPolicy_isBigO*`), optimal feature characterizations (`*_optimalKernelFeatures_maximizes_expected_return_gain`, `rayleigh_optimalKernelFeatures_advantageKernel`, `rayleigh_kth_optimalKernelFeatures_advantageKernel`), and joint non-vacuity witness (`joint_nonvacuity_witness_uniform_and_nonrev`).

## Compiled Statement Map

| Source statement (`whylowfreq.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Definition 1 (`L406-428`) | `regularizedReward`, `regularizedReturn`, `IsRegularizedOptimal` | `BoltzmannTaylor.lean` |
| Theorem 2 (`L474-487`) | `abs_regularizedReturn_boltzmannPolicy_sub_le`, `regularizedReturn_boltzmannPolicy_isBigO` | `BoltzmannReturn.lean` |
| Corollary 3 (`L495-499`) | `forall_stochastic_regularizedReturn_le_boltzmann_qValue`, `regularizedOptGap_boltzmannPolicy_qValue_isBigO` | `BoltzmannReturn.lean` |
| Definition 4 (`L581-614`) | `successorFeatureMap`, `successorFeatureMap_bellman_eq`, `rsfWeight`, `rsfQHat`, `rsfPolicy` | `SuccessorFeatures.lean` |
| Proposition 5 (span optimality, `L619-622`) | `regularizedOptGap_rsfPolicy_isBigO_of_mem_span` | `SuccessorFeatures.lean` |
| Proposition 6 (and USF, `L777-808, 1784-1830`) | `gaussianReward_expected_bellmanGap_rsfQHat`, `goalReward_expected_bellmanGap_rsfQHat`, `gaussianReward_expected_bellmanGap_usfQHat`, `goalReward_expected_bellmanGap_usfQHat` | `SuccessorFeatures.lean` |
| Definition 7 (`L842-859`) | `advantageKernel`, `isSymm_advantageKernel`, `posSemidef_advantageKernel` | `AdvantageKernel.lean` |
| Theorem 8 (`L887-927`) | `gaussianReward_expected_regularizedReturn_rsfPolicy_isBigO*`, `goalReward_expected_regularizedReturn_rsfPolicy_isBigO*`, `scatteredReward_expected_regularizedReturn_rsfPolicy_isBigO*` | `FeatureReturnOptimality.lean` |
| Corollary 9 (`L936-952`) | `*_optimalKernelFeatures_maximizes_expected_return_gain`, `rayleigh_optimalKernelFeatures_advantageKernel`, `rayleigh_kth_optimalKernelFeatures_advantageKernel`, `scattered_objective_le_sum_kernelEigenvalues` | `FeatureReturnOptimality.lean`, `AdvantageKernel.lean` |
| Theorem 10 (`L965-981`) | `advantageKernelOne_quadratic_eq_symLaplacianOneInv`, `trace_le_trace_optimalKernelFeatures_symLaplacianOneInv`, `symLaplacianOneInv_nonrev_not_commute` | `DeterministicOptimal.lean` |
| Proposition 11 (`L1020-1037`) | `advantageKernel_zero_quadratic_eq_of_isDeterministicMDP`, `trace_advantageKernel_zero_eq_sum_one_sub_smallest` | `DeterministicOptimal.lean` |
| Theorem 12 (`L1055-1074`) | `detGenOperator`, `advantageKernel_quadratic_eq_detGenOperator`, `trace_advantageKernel_le_trace_optimalKernelFeatures_detGenOperator` | `DeterministicOptimal.lean` |
| Lemma 13 (`L1125-1148`) | `expected_klPenalty_boltzmannPolicy_isBigO` | `BoltzmannTaylor.lean` |
| Proposition 14 (`L1277-1295`) | `gaussianReward_secondMoment`, `goalReward_secondMoment`, `scatteredReward_secondMoment` | `RewardModels.lean` |
| Lemma 15 (`L1380-1384`) | `advantageKernel_mulVec_one`, `advantageKernelOne_mulVec_one` | `AdvantageKernel.lean` |
| Proposition 16 (`L1588-1604`) | `advNormSq_eq_sub_stateActionTransition_of_isDeterministicMDP`, `advNormSq_eq_laplacian_of_isDeterministicMDP` | `DeterministicOptimal.lean` |
