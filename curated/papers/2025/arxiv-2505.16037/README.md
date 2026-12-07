# Causal LLM Routing: End-to-End Regret Minimization from Observational Data

Lean 4 formalization of the mathematical definitions, assumptions, propositions, corollaries, and
proofs of `arXiv:2505.16037v1`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and proof-step discrepancies identified in the compiled LaTeX
source `neurips_2024.tex` (`arXiv:2505.16037v1`), together with the
corresponding counterexample theorems and amended statements proved under standard Lean axioms in
`namespace Papers.arxiv_2505_16037`.

### 1. Proposition 2 — Softmax Surrogate Concentration (`neurips_2024.tex`, lines 298–310 and 814–874)

- **Compiled source statement and proof steps**: Proposition 2 (Section 2.2.1, lines 298–310;
  restated in Appendix A, lines 814–827) states that for a neural network
  $f : \mathcal{X} \to \mathbb{R}^{|\mathcal{T}|}$ with temperature $\tau > 0$ and
  $t_i^* := \arg\max_{t \in \mathcal{T}} \hat{Y}_{x_i}(t)$, optimizing the empirical
  softmax-weighted surrogate regret via gradient descent drives
  $\mathrm{softmax}(f(x_i))_t \to 1$ for $t = t_i^*$ and $0$ otherwise. In Appendix A (lines
  829–874), the proof differentiates directly with respect to unconstrained per-query logits
  $f(x_i) \in \mathbb{R}^{|\mathcal{T}|}$ (writing the $\tau = 1$ Jacobian formula in line 847
  without the $\tau^{-1}$ temperature factor), asserts strict per-step utility increase in line
  852, and concludes in lines 858–866 that convergence
  $\langle \hat{Y}_{x_i}, \mathrm{softmax}(f(x_i)) \rangle \to \hat{Y}_{x_i}(t_i^*)$ implies
  concentration onto a single $t_i^*$.
- **Discrepancies and compiling counterexamples** (`SoftmaxRegret.lean`):
  1. *Non-unique optimal treatments*: When two distinct treatments tie for maximum utility, the
     surrogate regret can vanish without probability mass concentrating on any single treatment.
     Theorem `errata_prop2_tied_optimal_not_concentrating` exhibits an instance on $n = 2$ distinct
     queries in `EuclideanSpace ℝ (Fin 1)` and $\mathcal{T} = \mathrm{Fin}\,3$ with $[0, 1]$-valued
     utilities $\hat{Y}_x = (1, 1, 0)$ (two tied optimal treatments $0, 1$ and one strictly
     suboptimal treatment $2$), $\tau = 1$, $\eta = 1$, and initial logits $0$, where initial
     `softmaxSurrogateRegret` is strictly positive, gradient descent (`empiricalSoftmaxGradIter`)
     strictly increases expected utility at every step $k$ and drives `softmaxSurrogateRegret` to
     $0$, yet the softmax weights converge to $(1/2, 1/2, 0)$ and never approach $1$ on any single
     treatment.
  2. *Restricted shared network parameterizations across multiple queries*: On $n = 3$ distinct
     queries $x_0 = -1, x_1 = 0, x_2 = 1$ in `EuclideanSpace ℝ (Fin 1)` with $[0, 1]$-valued
     utilities having uniquely optimal treatments $(0, 1, 0)$, theorem
     `errata_prop2_affine_network_not_concentrating` proves that no sequence of affine networks
     `EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] (Fin 2 → ℝ)` (under gradient descent or any other training
     rule) can simultaneously send $\mathrm{softmax}_\tau(f_k(x_i))_{t_i^*} \to 1$ for all three
     queries.
- **Amended statements** (`SoftmaxRegret.lean`):
  - `hasDerivAt_tempSoftmax_update` proves the exact coordinate Jacobian formula including the
    $\tau^{-1}$ temperature factor.
  - For unconstrained tabular logit policies (`softmaxGradIter` and `empiricalSoftmaxGradIter`)
    with any $\tau > 0$ and any step size $\eta > 0$, `simplexUtility_lt_softmaxGradStep` proves
    strict one-step ascent whenever the current softmax utility is strictly below `optimalUtility`,
    `tendsto_softmaxSurrogateRegret_empiricalSoftmaxGradIter` proves global convergence of the
    empirical surrogate regret to $0$ and concentration of total mass onto the optimal treatment
    set (`tendsto_sum_optimal_tempSoftmax_softmaxGradIter`) without requiring uniqueness, and
    `proposition_2_softmax_concentration` (together with
    `eventually_optimalTreatment_empiricalSoftmaxGradIter`) proves pointwise one-hot concentration
    and eventual zero `empiricalRegret` when each `tStar i` satisfies `IsUniqueOptimalTreatment`.

### 2. Proposition 3 Proof — Interval Count Bound (`neurips_2024.tex`, lines 475–482 and 876–886)

- **Compiled source statement**: Proposition 3 (lines 475–482 and 876–882) states that for affine
  utilities $\hat{Y}_x^\lambda(t) = a_x(t) - \lambda c_x(t)$, the nonnegative cost parameter space
  $\mathbb{R}_{\ge 0}$ can be partitioned into intervals over which $t^*(\lambda)$ remains fixed.
  In the Appendix A proof (line 885), the text states that because each pair of lines intersects at
  most once, the number of intervals over which a single treatment is optimal is bounded by
  $|\mathcal{T}| - 1$.
- **Discrepancy and compiling counterexample** (`HeterogeneousCost.lean`): While at most
  $|\mathcal{T}| - 1$ switching breakpoints occur along the upper envelope, those breakpoints
  partition $\mathbb{R}_{\ge 0}$ into at most $|\mathcal{T}|$ intervals rather than
  $|\mathcal{T}| - 1$. Theorem `errata_prop3_interval_count_gt_card_sub_one` constructs a smooth
  nonnegative query-dependent two-treatment instance on $\mathcal{X} =$ `EuclideanSpace ℝ (Fin 1)`
  and $\mathcal{T} = \mathrm{Fin}\,2$ ($a_x = (2 + x_0^2, 1 + x_0^2) \ge 0$, $c_x = (2, 0) \ge 0$)
  in which at every query $x$, treatment $0$ is uniquely optimal at $\lambda = 0$ and treatment $1$
  is uniquely optimal at $\lambda = 1$, forcing $2 > |\mathcal{T}| - 1 = 1$ nonempty optimal
  intervals for `optimalPolicyInterval` and for any optimal treatment selector on
  $\mathbb{R}_{\ge 0}$.
- **Amended statements** (`HeterogeneousCost.lean`): Theorems `convex_optimalPolicyInterval`,
  `ordConnected_optimalPolicyInterval`, `iUnion_optimalPolicyInterval`,
  `pairwiseDisjoint_optimalPolicyInterval`, and `card_nonempty_optimalPolicyInterval_le` establish
  that the tie-broken optimal policy fibers partition $\mathbb{R}_{\ge 0}$ into at most
  $|\mathcal{T}|$ pairwise disjoint convex intervals.

### 3. Proposition 5 — Expressivity of Additive Joint Architecture (`neurips_2024.tex`, lines 520–527 and 927–940)

- **Compiled source statement**: Proposition 5 (lines 520–527; Appendix A, lines 927–940) states
  that for $\lambda \in [\lambda_j, \lambda_{j+1}]$ and $\hat{Y}_x^\lambda(t) = a_x(t) - \lambda
  c_x(t)$, the optimal treatment $t^*(\lambda) = \arg\max_t \hat{Y}_x^\lambda(t)$ can be
  represented via softmax over
  $f(x, \lambda) = \mathrm{Linear}([f_{\lambda_j}(x), f_{\lambda_{j+1}}(x)] + g(\lambda))$,
  "where $g(\lambda)$ is any differentiable embedding of $\lambda$, and $f_{\lambda_j},
  f_{\lambda_{j+1}}$ are accurate predictors trained at endpoints $\lambda_j$ and $\lambda_{j+1}$."
- **Discrepancies and compiling counterexamples** (`HeterogeneousCost.lean`):
  1. *Additive separability under heterogeneous query-dependent costs*: For any fixed affine layer
     $L$, `additiveJointRouter` decomposes as $L_{\mathrm{lin}}(f_{\lambda_j}(x),
     f_{\lambda_{j+1}}(x)) + L(g(\lambda))$ (`additiveJointRouter_eq_add`), which is additively
     separable in $x$ and $\lambda$. Theorem `errata_prop5_general_cost_impossibility` shows on
     $\mathcal{X} =$ `EuclideanSpace ℝ (Fin 1)`, $\mathcal{T} = \mathrm{Fin}\,2$, and $[\lambda_j,
     \lambda_{j+1}] = [0, 2]$ with smooth nonnegative accuracy and cost functions
     $a_x = ((x_0 - 1)^2 + 1, x_0^2 + 1)$ and $c_x = (2(x_0 - 1)^2, 2 x_0^2)$ at distinct queries
     $x^{(0)} = 0 \ne x^{(1)} = 1$ that no temperature $\tau > 0$, affine map $L$, endpoint
     predictors $f_{\lambda_j}, f_{\lambda_{j+1}}$, and map $g$ can match `optimalTreatment` (or
     `IsOptimalTreatment`) across `EuclideanSpace ℝ (Fin 1)` $\times [0, 2]$.
  2. *Universal quantification over $g(\lambda)$*: Theorem
     `errata_prop5_arbitrary_g_zero_impossibility` verifies on $\mathcal{X} =$
     `EuclideanSpace ℝ (Fin 1)` and $\mathcal{T} = \mathrm{Fin}\,2$ that $g \equiv 0$ is
     differentiable yet makes `additiveJointRouter` independent of $\lambda$, so it cannot
     represent a switching optimal treatment across $[0, 2]$ even at a single query $x_0 = 0$.
- **Amended statements** (`HeterogeneousCost.lean`):
  - `exists_additiveJointRouter_of_separable_cost` proves that whenever execution costs decompose
    as $c_x(t) = c_0(t) + c_1(x)$ (in particular, model-dependent pricing plus a query-level
    baseline), there exist a symmetric affine map $L$ and a differentiable embedding $g$ such that
    `tempSoftmax τ` of `additiveJointRouter` identically matches `tempSoftmax τ` of
    `costAwareUtility a c lam` (and hence `IsOptimalTreatment` and `optimalTreatment`) for all
    $x$, $\lambda$, and $\tau > 0$.
  - `exists_additiveJointRouter_fixed_query` proves exact score and softmax-policy expressivity of
    `additiveJointRouter` at any fixed query $x_0$ for arbitrary costs $c$.
  - `twoModelInterpolator_tempSoftmax_optimal_iff` proves universal multi-query expressivity for
    arbitrary query-dependent costs via the $\lambda$-modulated linear interpolation of
    Proposition 4.

### 4. Proposition 1 & Section 2.3 — Positivity and Integrability Guards (`neurips_2024.tex`, lines 249–256 and 376–393)

- **Cross-entropy positivity and measurability guards** (`ClassificationBound.lean`): Because
  Mathlib totalizes `Real.log 0 = 0` and division by zero (`· / 0 = 0`), the real-valued
  statements `stochasticEmpiricalRegret_le_crossEntropy_bound`,
  `populationStochasticRegret_le_crossEntropy_bound`, and `discreteKLDiv_single_eq_oneHotCrossEntropy`
  include the positivity hypothesis `0 < (f (x i)).weights (tStar i)` (respectively
  `0 < q.weights tStar`), and `populationStochasticRegret_le_crossEntropy_bound` requires
  `AEStronglyMeasurable` of the regret integrand so Bochner integrability follows without invoking
  the non-integrable default value. The companion theorem
  `ofReal_stochasticEmpiricalRegret_le_pmfCrossEntropy_bound` establishes Proposition 1
  unconditionally in `ℝ≥0∞` via `InformationTheory.pmfCrossEntropy` (which evaluates to `∞`
  whenever `(f (x i)).weights (tStar i) = 0`), and `softmaxSurrogateRegret_le_crossEntropy_bound`
  needs no positivity guard because `tempSoftmax` is everywhere strictly positive.
- **Estimated-propensity lower bound for Bochner integrability** (`CausalEstimation.lean`):
  In `integrable_doublyRobustEstimator`, `condExp_doublyRobustEstimator_sub_ae_eq`,
  `condExp_doublyRobustEstimator_ae_eq_of_propensity_or_outcome`, and their corollaries, the
  uniform lower bound `0 < δ ≤ pHat x t` on the estimated propensity model `pHat` guards division
  by zero and ensures Bochner integrability of `doublyRobustEstimator` whenever `Ypot` and `rHat`
  are integrable.

## Source & Attribution

- **Title**: *Causal LLM Routing: End-to-End Regret Minimization from Observational Data*
- **Author(s)**: Asterios Tsiourvas, Wei Sun, Georgia Perakis
- **Copyright**: Copyright © 2025 Asterios Tsiourvas, Wei Sun, Georgia Perakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.16037 (`arXiv:2505.16037v1`); arXiv cs.AI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2505_16037` and depend solely on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or
unproved conjecture hypotheses.

- **Formalized mathematical content** (`neurips_2024.tex`, Sections 2–3 and Appendix A):
  - **Section 2.1–2.2 (`Defs.lean`, `ClassificationBound.lean`)**: cost-aware utility
    $y_x(t) = a_x(t) - \lambda c_x(t)$, optimal treatment selection, population and empirical
    decision-making regret (Equations 1–2), $\ell_1$-Lipschitz extension of utilities over the
    probability simplex `Convexity.StdSimplex ℝ T` with validity of
    $L = \max_{t \in \mathcal{T}} |\hat{Y}_x(t)|$ (Definition 1), and Proposition 1 bounding
    stochastic empirical regret by cross-entropy via Pinsker's inequality (both in `ℝ` under
    positive predicted optimal probability and unconditionally in `ℝ≥0∞` via
    `InformationTheory.pmfCrossEntropy`, plus specialization to `tempSoftmax`).
  - **Section 2.2.1 (`SoftmaxRegret.lean`)**: temperature-scaled softmax surrogate regret
    (Equations 5–7), exact coordinate Jacobian and utility-inner-product gradient, strict per-step
    utility ascent and global convergence of gradient descent to `optimalUtility` for arbitrary
    temperature $\tau > 0$ and step size $\eta > 0$, concentration onto uniquely optimal treatments
    and eventual exact greedy policy recovery (Proposition 2), together with counterexamples under
    tied optimal utilities or restricted affine networks.
  - **Section 2.3 (`CausalEstimation.lean`)**: potential outcomes, multi-unit no-interference and
    cross-sample independence under independent sampling (Assumption 1), conditional ignorability
    via `ProbabilityTheory.CondIndepFun` (Assumption 2), conditional propensities and positive
    support / strong overlap (Assumption 3), the doubly robust counterfactual utility estimator
    (Equation 9), exact multiplicative conditional bias decomposition, double robustness under
    either propensity or outcome regression correctness, and estimator-agnostic policy-value and
    `populationRegret` identification (Remark 1).
  - **Section 3 (`HeterogeneousCost.lean`)**: interval endpoint training objective (Equation 10),
    grid-based deployment router, additive two-model joint router architecture (Equation 11),
    convexity and order-connected interval partition of optimal treatments across
    $\lambda \in \mathbb{R}_{\ge 0}$ (Proposition 3), affine closure of cost-aware utility across
    adjacent cost sensitivities (Proposition 4), exact two-model reconstruction and uniform error
    stability (Corollary 1), and expressivity counterexamples and sharp positive characterizations
    (Proposition 5).
  - **Pipeline integration (`EndToEndRouting.lean`)**: end-to-end zero-regret deployment and
    counterfactual value identification theorems combining `CausalEstimation`,
    `ClassificationBound`, `SoftmaxRegret`, and `HeterogeneousCost`, together with a concrete
    three-model joint non-vacuity verification.
- **Empirical sections outside theorem scope**: Section 4 and Appendices B–D report empirical
  evaluations on the RouterBench and SPROUT benchmarks, neural-network and XGBoost training
  configurations, ablation tables, and accuracy–cost trade-off plots rather than mathematical
  theorems.

Statement discrepancies encountered during formalization, along with their compiling counterexample
theorems and sharp amended statements, are documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2505_16037/Defs.lean` | Cost-aware utility, regret, simplex $\ell_1$-Lipschitz utilities (Definition 1), temperature softmax |
| `Papers/arxiv_2505_16037/ClassificationBound.lean` | Point-mass optimal policies, simplex/`PMF`/KL/CE bridge, Proposition 1 cross-entropy bound |
| `Papers/arxiv_2505_16037/SoftmaxRegret.lean` | Softmax Jacobian, gradient ascent/descent dynamics, Proposition 2 convergence and counterexamples |
| `Papers/arxiv_2505_16037/CausalEstimation.lean` | Assumptions 1–3, doubly robust estimator (Eq. 9), double robustness, Remark 1 regret identification |
| `Papers/arxiv_2505_16037/HeterogeneousCost.lean` | Joint router setup, Propositions 3–5, Corollary 1, counterexamples, and grid deployment |
| `Papers/arxiv_2505_16037/EndToEndRouting.lean` | End-to-end causal routing pipeline integration and joint three-model verification |
