# Maximal Information Leakage based Privacy Preserving Data Disclosure Mechanisms (`arXiv:1904.01147v1`)

Lean 4 formalization of the mathematical results of Tianrui Xiao and Ashish Khisti,
*Maximal Information Leakage based Privacy Preserving Data Disclosure Mechanisms*
(`arXiv:1904.01147v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms or open-conjecture hypotheses.

## Formalization Notes

The notes below record algebraic and sign discrepancies observed in the compiled LaTeX source of
Tianrui Xiao and Ashish Khisti, *Maximal Information Leakage based Privacy Preserving Data
Disclosure Mechanisms* (`arXiv:1904.01147v1`), together with the amended formulations and
machine-checked counterexamples in `namespace Papers.arxiv_1904_01147`.

---

### 1. Regime 2 Optimal Shift Weights and Optimal Segment Endpoints

- **Source location (`arXiv:1904.01147v1`)**:
  - `Sections/ClassicDetectionv1.1.tex:100-101` and
    `Sections/Extras.tex:42-43` (Appendix 1, Section A).
  - `Sections/Extras.tex:47-48` (Appendix 1, Section A).
- **Source statement**:
  When the distortion budget satisfies $D > \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$, the paper
  writes the specific solution
  $$\beta_0^* = (\mu_1 - \mu_0)(1 - \tilde{p}), \qquad \beta_1^* = (\mu_1 - \mu_0)\tilde{p},$$
  equating these at the boundary $D = \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$ to
  $\sqrt{\frac{\tilde{p}}{1 - \tilde{p}} D}$ and $\sqrt{\frac{1 - \tilde{p}}{\tilde{p}} D}$, and
  writes the optimal line-segment endpoints along $\beta_0 + \beta_1 = \mu_1 - \mu_0$ as
  $$\beta_0^* = \tilde{p}(\mu_1 - \mu_0) \pm \sqrt{D + \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2},
    \qquad \beta_1^* = \mu_1 - \mu_0 - \beta_0.$$
- **Note**:
  1. Substituting $D = \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$ into
     $\sqrt{\frac{\tilde{p}}{1 - \tilde{p}} D}$ yields $\tilde{p}(\mu_1 - \mu_0)$ rather than
     $(1 - \tilde{p})(\mu_1 - \mu_0)$ (and $(1 - \tilde{p})(\mu_1 - \mu_0)$ for $\beta_1^*$). For
     asymmetric priors $\tilde{p} \neq 1/2$, the swapped pair has distortion
     $((1 - \tilde{p})^3 + \tilde{p}^3)(\mu_1 - \mu_0)^2 > \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$,
     which exceeds $D$ for budgets just above the Regime 2 threshold.
  2. Along the line $\beta_1 = (\mu_1 - \mu_0) - \beta_0$, completing the square gives
     $(1 - \tilde{p})\beta_0^2 + \tilde{p}\beta_1^2 =
     (\beta_0 - \tilde{p}(\mu_1 - \mu_0))^2 + \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$, so the
     quadratic intersection discriminant is $D - \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$ (with a
     minus sign), and feasibility $\beta_0, \beta_1 \ge 0$ additionally clips $\beta_0$ to
     $[0, \mu_1 - \mu_0]$.
- **Amended formulation and counterexamples (`AffineOptimization.lean`)**:
  - Amended in `optMidpoint₀`, `optMidpoint₁`, `segLow`, `segHigh`,
    `intersectionPlus_distortion`, `intersectionMinus_distortion`, and `regime2_optimal`.
  - Disproved on `feasibleShifts` by `erratum_eq_affine_solution_2_counterexample`
    ($\tilde{p} = 1/4$, $\mu_0 = 0$, $\mu_1 = 1$, $D = 1/4$),
    `erratum_extras_boundary_identity_ne`, and `erratum_extras_segment_endpoint_counterexample`
    ($\tilde{p} = 1/2$, $\mu_0 = 0$, $\mu_1 = 2$, $D = 3$).

---

### 2. Sign Convention in the Closed-Form MAP Accuracy Expression and Derivative Factor

- **Source location (`arXiv:1904.01147v1`)**:
  - `Sections/ClassicDetectionv1.1.tex:120-122` (, Theorem
    `thm:MAPacc affine`).
  - `Sections/Extras.tex:67-69` and `Sections/Extras.tex:96` (Appendix 1, Section B).
- **Source statement**:
  Theorem `thm:MAPacc affine` displays
  $$Pr^*(\hat{C} = C) = \tilde{p}\,Q\!\left(\frac{\sigma}{\mu_0' - \mu_1'}\log\frac{1 - \tilde{p}}{\tilde{p}}
    - \frac{\mu_0' - \mu_1'}{2\sigma}\right) +
    (1 - \tilde{p})\,Q\!\left(-\frac{\sigma}{\mu_0' - \mu_1'}\log\frac{1 - \tilde{p}}{\tilde{p}}
    - \frac{\mu_0' - \mu_1'}{2\sigma}\right).$$
  In Appendix 1 Section B, lines 67–69 write the opposite signs inside $Q(\cdot)$, and line 96
  evaluates the bracket in $\partial Pr(\hat{C} = C)/\partial d$ as
  $\sqrt{\tilde{p}(1 - \tilde{p})}(-1/2)$.
- **Note**:
  For $\mu_0' < \mu_1'$, $-(\mu_0' - \mu_1')/(2\sigma) = d/2 > 0$, so the display formula in
  `eq: MAP accuracy expression` equals $1 - Pr(\hat{C} = C) = Pr(\hat{C} \neq C)$ (the Bayes error
  probability, strictly below $1/2$ for symmetric priors with $\mu_0' < \mu_1'$), whereas Appendix
  1 Section B lines 67–69 give the true accuracy
  $\tilde{p}\,Q(\frac{1}{d}\log\frac{1 - \tilde{p}}{\tilde{p}} - \frac{d}{2}) +
  (1 - \tilde{p})\,Q(-\frac{1}{d}\log\frac{1 - \tilde{p}}{\tilde{p}} - \frac{d}{2})$ for $d > 0$
  (and $\max(\tilde{p}, 1 - \tilde{p})$ by continuous extension at $d = 0$, where $\mu_0' - \mu_1'$
  in the denominator vanishes). In `Sections/Extras.tex:94-96`, the two $-1/2$ terms sum to $-1$
  rather than $-1/2$ (and $\log^2(\frac{1-\tilde{p}}{\tilde{p}})$ is typeset as
  $\log(2\frac{1-\tilde{p}}{\tilde{p}})$), yielding
  $\frac{\partial}{\partial d} Pr(\hat{C} = C) = \frac{\sqrt{\tilde{p}(1 - \tilde{p})}}{\sqrt{2\pi}}
  \exp\!\left(-\frac{d^2}{8} - \frac{(\log((1 - \tilde{p})/\tilde{p}))^2}{2d^2}\right) > 0$,
  which preserves strict monotonicity in $d$.
- **Amended formulation and counterexamples (`MapAccuracy.lean`)**:
  - Amended in `mapAccuracyOfGap`, `classifierAccuracy_mapClassifier_eq_means`,
    `bayesOptAccuracy_eq_mapAccuracyOfGap`, `mapAccuracyGapDeriv`, `hasDerivAt_mapAccuracyOfGap`,
    and `strictMonoOn_mapAccuracyOfGap`.
  - Disproved by `paperMapAccuracyExpr_eq_one_sub_mapAccuracyOfGap`,
    `paperMapAccuracyExpr_eq_error_prob`, `paperMapAccuracyExpr_lt_half_lt_true_accuracy`
    ($\tilde{p} = 1/2$, $\mu_0' = -1$, $\mu_1' = 1$, $\sigma = 1$), and
    `paperMapAccuracyExpr_eq_means_singularity` ($\tilde{p} = 3/4$, $\mu_0' = \mu_1' = 0$,
    $\sigma = 1$).

---

### 3. Omitted $1/\alpha$ Exponent on $(1 - \tilde{p})$ in the Sibson Approximation Formula

- **Source location (`arXiv:1904.01147v1`)**:
  - `Sections/MaximalInfoLeakage.tex:65-66` (proof of Theorem `thm:SibMI affine`) and
    `Sections/Extras.tex:105-106` (Appendix 1, Section C).
- **Source statement**:
  After writing $(1 - \tilde{p})^{1/\alpha} Q((z_0 - \mu_1')/\sigma)$ in lines 61–64, line 66 (and
  Appendix 1 Section C line 106) drops the $1/\alpha$ exponent on the second term:
  $$\tilde{p}^{1/\alpha} Q\!\left(\frac{1}{d\alpha}\log\frac{1 - \tilde{p}}{\tilde{p}}
    - \frac{d}{2}\right) + (1 - \tilde{p}) Q\!\left(-\frac{1}{d\alpha}
    \log\frac{1 - \tilde{p}}{\tilde{p}} - \frac{d}{2}\right).$$
- **Note**:
  Appendix 1 Section C lines 116–128 immediately restore $(1 - \tilde{p})^{1/\alpha}$ when
  differentiating with respect to $d$ (where the same $-1/2 + (-1/2) = -1$ sum and
  $(\log((1 - \tilde{p})/\tilde{p}))^2$ exponent notation from Section B appear). Without the
  $1/\alpha$ exponent on $(1 - \tilde{p})$, the expression is strictly smaller than the true
  piecewise-maximum integral for $\alpha > 1$ and fails to be increasing in $d > 0$.
- **Amended formulation and counterexamples (`MaximalLeakageSibson.lean`)**:
  - Amended in `sibsonApproxOfGap`, `sibsonApproxPartition_eq_sibsonApproxOfGap`,
    `hasDerivAt_sibsonApproxOfGap`, and `strictMonoOn_sibsonApproxOfGap`.
  - Disproved by `paperSibsonDroppedExpExpr_lt_sibsonApproxOfGap` and
    `erratum_sibson_dropped_exponent_counterexample` ($\tilde{p} = 9/10$, $\alpha = 2$,
    $d_1 = 1/10 < d_2 = 1$, where the un-exponentiated expression strictly decreases).

---

### 4. Mean-Ordering Constraint $\mu_0' \le \mu_1'$ in the Noisy Affine Reduction

- **Source location (`arXiv:1904.01147v1`)**:
  - `Sections/MaximalInfoLeakage.tex:110-116` (Section 4.F.2 theorem statement).
- **Source statement**:
  The noisy affine theorem states that minimizing $I_\alpha(C; Z)$ subject to
  $(1 - \tilde{p})\beta_0^2 + \tilde{p}\beta_1^2 + \gamma^2 \le D$ and $\beta_0, \beta_1, \gamma \ge 0$
  is equivalent to minimizing $\frac{(\mu_1 - \beta_1) - (\mu_0 + \beta_0)}{\sqrt{\sigma^2 + \gamma^2}}$
  under only those constraints, without listing $\mu_0 + \beta_0 \le \mu_1 - \beta_1$
  (`eq:6`).
- **Note**:
  When $D$ is large enough to allow $\mu_0 + \beta_0 > \mu_1 - \beta_1$, the linear ratio
  $\frac{(\mu_1 - \beta_1) - (\mu_0 + \beta_0)}{\sqrt{\sigma^2 + \gamma^2}}$ becomes strictly
  negative as the shifted means cross past one another, whereas $I_\alpha(C; Z) \ge 0$ depends on
  $|\mu_1' - \mu_0'|/\sqrt{\sigma^2 + \gamma^2}$ and achieves its global minimum $0$ at
  $\mu_0' = \mu_1'$. Imposing the standing ordering constraint $\mu_0 + \beta_0 \le \mu_1 - \beta_1$
  from Section 4.B (`eq:6`) makes the piecewise-maximum Sibson reduction exact.
- **Amended formulation and counterexamples (`NoisyAffineHessian.lean`)**:
  - Repaired on `noisyFeasibleShifts` for both the Sibson approximation and exact
    `InformationTheory.sibsonMutualInfo` on `noisyChannelKernel` in
    `noisySibsonApprox_le_iff_noisyGapObj_le`, `noisySibsonApprox_isMinOn_iff`,
    `sibsonMutualInfo_noisyChannelKernel_mono_of_noisyGapObj_le`,
    `isMinOn_sibsonMutualInfo_noisyChannelKernel_of_isMinOn_noisyGapObj`, and
    `isMinOn_sibsonMutualInfo_top_noisyChannelKernel_iff`.
  - Disproved on unconstrained `noisyDistortionSet` for all finite $\alpha > 1$ as well as
    $\alpha = \infty$ by `noisy_omitted_mean_ordering_counterexample` ($\tilde{p} = 1/2$,
    $\mu_0 = 0$, $\mu_1 = 1$, $\sigma = 1$, $D = 100$: $(2, 0, 0)$ yields objective $-1 < 0$ but
    strictly positive leakage $I_\alpha(C; Z) > 0$ for every $\alpha > 1$ and
    $I_\infty(C; Z) = \log(2 Q(-1/2)) > 0$, whereas $(1, 0, 0)$ achieves $I_\alpha(C; Z) = 0$ and
    $I_\infty(C; Z) = 0$).

---

### 5. Prior Weights in Expected $L^2$ Reconstruction Distortion

- **Source location (`arXiv:1904.01147v1`)**:
  - `Sections/DataDrivenv1.1.tex:22-30` and
    `Sections/DataDrivenv1.1.tex:165-170`.
- **Source statement**:
  For $P(C = 0) = \tilde{p}$, $P(C = 1) = 1 - \tilde{p}$ (`eq:2`), and
  $Z = X + (1 - C)\beta_0 - C\beta_1$ (`eq: affine transform`), Section 5 equates expected squared
  reconstruction error $\mathbb{E}[\|X - Z\|_2^2]$ to $(1 - \tilde{p})\beta_0^2 + \tilde{p}\beta_1^2$
  (and $(1 - \tilde{p})\beta_0^2 + \tilde{p}\beta_1^2 + \gamma^2$ with additive noise $\gamma N$).
- **Note**:
  When $C = 0$ (probability $\tilde{p}$), $Z - X = \beta_0$; when $C = 1$ (probability
  $1 - \tilde{p}$), $Z - X = -\beta_1$. Hence
  $\mathbb{E}[(Z - X)^2] = \tilde{p}\beta_0^2 + (1 - \tilde{p})\beta_1^2$ (plus $\gamma^2$ in the
  noisy case). Note that the inverse-prior-weighted distortion set $\mathcal{D}$ in Section 4.C
  (`eq:affine D definition`) intentionally uses weights $(1 - \tilde{p})$ and $\tilde{p}$ as its
  definition, and agrees with $\mathbb{E}[(Z - X)^2]$ when $\tilde{p} = 1/2$ (as in the paper's
  synthetic experiments).
- **Amended formulation and counterexample (`DataDrivenIdentities.lean`)**:
  - True expectations proved in `expectedSqDistortion_affineTransform` and
    `expectedSqDistortion_noisyAffineTransform`.
  - Disproved for $\tilde{p} \neq 1/2$ by `erratum_expectedSqDistortion_weight_swap_counterexample`
    ($\tilde{p} = 1/4$, $\mu_0 = -3$, $\mu_1 = 3$, $\sigma = 1$, $\beta_0 = 1$, $\beta_1 = 0$,
    $\gamma = 0$, where $\mathbb{E}[(Z - X)^2] = 1/4 \neq 3/4$).

---

### 6. Minor Note on MAP Guessing Accuracy in the Section 2 Binary Example

- **Source location (`arXiv:1904.01147v1`)**: `Sections/Intro.tex:50`.
- **Note**: For $C$ uniform on $\{0, \dots, 2^{2k} - 1\}$ and $Z_1 = C$ when $C$ is even and $Z_1 = 1$
  otherwise, `Intro.tex:50` summarizes the MAP adversary's accuracy as $1/2$. Conditioning on
  $Z_1 = 1$, the posterior is uniform over the $2^{2k - 1}$ odd inputs, so predicting any odd label
  (such as $\hat{C}(1) = 1$) contributes an additional $2^{-2k}$ probability of a correct guess,
  giving exact optimal MAP accuracy $\frac{1}{2} + \frac{1}{2^{2k}}$
  (`iSup_deterministicGuessAccuracy_leakageZ₁` and `intro_map_accuracy_Z₁_strictly_gt_half` in
  `DataDrivenIdentities.lean`).

## Source & Attribution

- **Title**: *Maximal Information Leakage based Privacy Preserving Data Disclosure Mechanisms*
- **Author(s)**: Tianrui Xiao, Ashish Khisti
- **Copyright**: Copyright © 2019 Tianrui Xiao, Ashish Khisti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1904.01147 (`arXiv:1904.01147v1`); arXiv cs.IT (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, propositions, theorems, corollaries,
appendix proofs, illustrative analytical examples, and variational / Bayes-rule identities in
`arXiv:1904.01147v1` under standard Lean axioms:

- **Section 2 (`Sections/Intro.tex:17-56`)**: Sibson mutual information, maximal information
  leakage ($I_\infty$), and the $2k$-bit uniform binary example (`k ≥ 2`) comparing Shannon mutual
  information, maximal information leakage, and optimal MAP guessing accuracy across the two
  deterministic disclosures $Z_1$ and $Z_2$.
- **Sections 4.A–4.C & Appendix 1 Section A (`Sections/ClassicDetectionv1.1.tex:5-106`,
  `Sections/Extras.tex:2-50`)**: Bernoulli-Gaussian channel setup, data-dependent affine
  perturbation $Z = X + (1 - C)\beta_0 - C\beta_1$, quadratic distortion constraint, KKT /
  Cauchy-Schwarz derivation, Regime 1 unique active-budget optimizer
  $(\beta_0^*, \beta_1^*) = (\sqrt{\frac{\tilde{p}}{1-\tilde{p}} D},
  \sqrt{\frac{1-\tilde{p}}{\tilde{p}} D})$ when $D \le \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$,
  and Regime 2 interior midpoint $(\tilde{p}(\mu_1 - \mu_0), (1 - \tilde{p})(\mu_1 - \mu_0))$ and
  full optimal line segment when $D > \tilde{p}(1 - \tilde{p})(\mu_1 - \mu_0)^2$.
- **Section 4.D & Appendix 1 Section B (`Sections/ClassicDetectionv1.1.tex:108-131`,
  `Sections/Extras.tex:52-101`, )**: Bayes optimality of the MAP
  threshold decision rule over all measurable classifiers $f : \mathbb{R} \to \mathrm{Fin}\,2$,
  exact closed-form accuracy in terms of `ProbabilityTheory.gaussianQ`, exact derivative and strict
  monotonicity with respect to $d = (\mu_1' - \mu_0')/\sigma \ge 0$, and equivalence with the
  Section 4.C affine shift optimization problem.
- **Section 4.E (`Sections/ClassicDetectionv1.1.tex:133-167`, )**: Exact
  evaluation $I_\infty(C; Z) = \log(2 Q((\mu_0' - \mu_1')/(2\sigma)))$ for the binary Gaussian
  channel with $\mu_0' \le \mu_1'$, strict monotonicity in $d$, and equivalence of maximal
  information leakage minimization with Section 4.C.
- **Section 4.F.1 & Appendix 1 Section C (`Sections/MaximalInfoLeakage.tex:1-90`,
  `Sections/Extras.tex:102-131`, ,
  )**: Exact order-$\alpha$
  Sibson mutual information $I_\alpha(C; Z)$, closed-form evaluation and quantitative two-sided
  error bound (`≤ log 2 / (α - 1)`) for the piecewise-maximum Sibson approximation, exact
  derivative and strict monotonicity in $d$, data-processing monotonicity of exact $I_\alpha(C; Z)$
  via contracting Gaussian Markov kernels, asymptotic convergence as $\alpha \to \infty$, and the
  joint corollary identifying optimal affine shifts across MAP accuracy, maximal information
  leakage, Sibson approximation, and exact Sibson mutual information.
- **Section 4.F.2 (`Sections/MaximalInfoLeakage.tex:92-143`)**: Class-independent Gaussian noise
  extension $Z = X + (1 - C)\beta_0 - C\beta_1 + \gamma N$, cross-variance data-processing
  monotonicity of exact `InformationTheory.sibsonMutualInfo` and Sibson approximation reduction to
  minimizing $f(\beta, \gamma) = (\mu_1 - \mu_0 - \beta)/\sqrt{\sigma^2 + \gamma^2}$ under
  $\mu_0' \le \mu_1'$, exact first and second Fréchet derivatives, Hessian matrix and determinant
  $-\gamma^2 / (\sigma^2 + \gamma^2)^3 \le 0$, indefiniteness for $\gamma \neq 0$, and topological
  non-convexity.
- **Section 5 (`Sections/DataDrivenv1.1.tex:21-30, 106-135`)**: Exact expected $L^2$ reconstruction
  distortion $\mathbb{E}[(Z - X)^2]$ for deterministic and noisy affine perturbations, and exact
  finite-alphabet Bayes-rule posterior reformulations of Sibson mutual information and Shannon
  mutual information motivating the adversarial empirical estimators.

**Out-of-scope empirical material**: Neural-network mini-batch Adam training (`Algorithm 1` in
`Sections/DataDrivenv1.1.tex:177-199`) and experimental evaluations on synthetic samples, MNIST,
and FERG (`Sections/Experiments.tex`, `Sections/Supplementary.tex`) are empirical machine-learning
experiments rather than mathematical theorems; the synthetic Gaussian parameter regime
($\tilde{p} = 1/2$, $\mu_0 = -3$, $\mu_1 = 3$, $\sigma = 1$) is formalized as a concrete
non-vacuity witness across the modules.

Statement discrepancies identified during formalization (together with concrete counterexamples)
are documented in `## Formalization Notes`.

## Module Structure & Theorem Map

All paper declarations reside in `namespace Papers.arxiv_1904_01147` and are re-exported by
`Papers/arxiv_1904_01147.lean`. General paper-independent results on Sibson mutual information
(data processing inequality, finite-input dominated $I_\infty$ closed form, and continuous-output
Sibson–Pythagorean identity) live in `PaperLib/InformationTheory/Renyi/SibsonLeakage.lean`.

| Module | Source Reference (`arXiv:1904.01147v1`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `BinaryGaussianSetup.lean` | `Sections/ClassicDetectionv1.1.tex:5-28, 81-89`, `Sections/MaximalInfoLeakage.tex:92-109` | `binaryClassPMF`, `binaryClassMeasure`, `gaussianBinaryKernel`, `gaussianBinaryPDF`, `affineTransform`, `affineTransform_pushforward`, `noisyAffineTransform_law`, `distortionSet`, `feasibleShifts`, `noisyDistortionSet`, `normGap`, `binaryGaussian_synthetic_witness` |
| `AffineOptimization.lean` | `Sections/ClassicDetectionv1.1.tex:81-106`, `Sections/Extras.tex:2-50` | `affineObj`, `optShift₀`, `optShift₁`, `add_le_optShift_sum_of_mem_distortionSet`, `regime1_optimal`, `optMidpoint₀`, `optMidpoint₁`, `segLow`, `segHigh`, `regime2_optimal`, `isMinOn_comp_normGap_iff_isMaxOn_affineObj`, `erratum_eq_affine_solution_2_counterexample`, `erratum_extras_segment_endpoint_counterexample` |
| `MapAccuracy.lean` | `Sections/ClassicDetectionv1.1.tex:108-131` (`thm:MAPacc affine`), `Sections/Extras.tex:52-101` | `classifierAccuracy`, `mapThreshold`, `mapClassifier`, `le_mapThreshold_iff_likelihood_le`, `classifierAccuracy_le_mapClassifier`, `bayesOptAccuracy`, `mapAccuracyOfGap`, `bayesOptAccuracy_eq_mapAccuracyOfGap`, `hasDerivAt_mapAccuracyOfGap`, `strictMonoOn_mapAccuracyOfGap`, `bayesOptAccuracy_regime1`, `bayesOptAccuracy_regime2`, `paperMapAccuracyExpr_eq_error_prob` |
| `MaximalLeakageSibson.lean` | `Sections/ClassicDetectionv1.1.tex:133-167` (`thm:MaxIL affine`), `Sections/MaximalInfoLeakage.tex:1-90` (`thm:SibMI affine`, `cor: corollary connecting...`), `Sections/Extras.tex:102-131` | `sibsonMutualInfo_top_gaussianBinaryKernel`, `strictMonoOn_maxLeakageOfGap`, `isMinOn_sibsonMutualInfo_top_iff_isMaxOn_affineObj`, `sibsonMutualInfo_ofReal_gaussianBinaryKernel`, `sibsonApprox`, `sibsonApproxOfGap`, `sibsonApprox_two_sided_bound`, `hasDerivAt_sibsonApproxOfGap`, `strictMonoOn_sibsonApproxOfGap`, `sibsonMutualInfo_gaussianBinaryKernel_mono_of_normGap_le`, `sibsonMutualInfo_exact_regime1`, `sibsonMutualInfo_exact_regime2`, `tendsto_sibsonApprox_atTop`, `tendsto_sibsonMutualInfo_atTop`, `cor_affine_objectives_equivalence`, `erratum_sibson_dropped_exponent_counterexample` |
| `NoisyAffineHessian.lean` | `Sections/MaximalInfoLeakage.tex:92-143` | `noisyGapObj`, `noisySibsonThreshold`, `noisySibsonThreshold_ratio_eq`, `noisyFeasibleShifts`, `noisySibsonApprox`, `noisySibsonApprox_two_sided_bound`, `noisySibsonApprox_isMinOn_iff`, `sibsonMutualInfo_noisyChannelKernel_mono_of_noisyGapObj_le`, `isMinOn_sibsonMutualInfo_noisyChannelKernel_of_isMinOn_noisyGapObj`, `isMinOn_sibsonMutualInfo_top_noisyChannelKernel_iff`, `noisy_omitted_mean_ordering_counterexample`, `hasFDerivAt_noisyGapObj`, `noisyHessian`, `hasFDerivAt_noisyGapGrad`, `det_noisyHessian`, `det_noisyHessian_nonpos`, `noisyHessian_indefinite`, `not_convexOn_noisyGapObj_of_isOpen`, `not_convexOn_noisyGapObj_feasibleInterior` |
| `DataDrivenIdentities.lean` | `Sections/Intro.tex:36-56`, `Sections/DataDrivenv1.1.tex:21-30, 106-135` | `leakageMapZ₁`, `leakageMapZ₂`, `sibsonMutualInfo_top_leakageZ₁`, `sibsonMutualInfo_top_leakageZ₂`, `sibsonMutualInfo_top_leakageZ₂_lt_leakageZ₁`, `channelMutualInfo_leakageZ₁`, `channelMutualInfo_leakageZ₂`, `iSup_deterministicGuessAccuracy_leakageZ₁`, `iSup_deterministicGuessAccuracy_leakageZ₂`, `expectedSqDistortion_affineTransform`, `expectedSqDistortion_noisyAffineTransform`, `erratum_expectedSqDistortion_weight_swap_counterexample`, `sibsonMutualInfo_ofReal_eq_bayes`, `channelMutualInfo_eq_ofReal_integral_bayesPosterior` |
