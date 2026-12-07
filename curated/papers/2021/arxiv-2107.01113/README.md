# Measuring Information Leakage in Non-Stochastic Brute-Force Guessing

Lean 4 formalization of non-stochastic brute-force guessing leakage, maximal guessing leakage,
non-stochastic $\varepsilon$-identifiability, one-shot maximin information bounds, and the
majority-vote privacy analysis from Ni Ding and Farhad Farokhi (*arXiv:2107.01113v1*).

## Source & Attribution

- **Title**: *Measuring Information Leakage in Non-stochastic Brute-Force Guessing*
- **Author(s)**: Ni Ding, Farhad Farokhi
- **Copyright**: Copyright © 2021 Ni Ding, Farhad Farokhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.01113 (`arXiv:2107.01113v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2107.01113v1` (`paper.tex`).
- **Included sections**:
  - **Section II**: Uncertain variables, marginal/joint/conditional ranges, event-conditioned range
    unions, unrelatedness, uncertain Markov chains, Hartley entropy, conditional Hartley entropy,
    and $0$-mutual information nonnegativity.
  - **Section III**: Non-stochastic brute-force guessing leakage $\mathcal{L}_b(U \to Y)$ and
    $\mathcal{L}(U \to Y)$, data processing inequality, nonnegativity and zero characterization,
    maximal guessing leakage $\mathcal{L}_{\star, b}(X \to Y)$ and $\mathcal{L}_\star(X \to Y)$,
    closed-form cardinality formula and worst-case collapsed attribute, axiomatic properties
    (a)–(d), repaired superadditivity and characterization of equality for (e) with an explicit
    counterexample to exact additivity, Remark 1 asymmetry, and Example 1 / Figure 1 majority-vote
    leakage formulas, bounds, and strict monotonicity in the number of voters.
  - **Section IV**: Non-stochastic $\varepsilon$-identifiability, pointwise and multiplicative
    characterizations, the Equation (8) exponential identity
    $e^{\mathcal{L}_\star(X \to Y)} + |\llbracket X \rrbracket| e^{-\mathcal{L}(X \to Y)} = |\llbracket X \rrbracket| + 1$
    (and base-$b$ analogue), Corollary 5 upper bound, and convergence to $0$ as $\varepsilon \to 0^+$.
  - **Section V-A**: Proposition 6 one-shot guessing characterization and upper bound
    $I_{\star, b}(X; Y) \le \mathcal{L}_{\star, b}(X \to Y)$, Example 2 maximin information
    $I_{\star, 2}(X; Y) = 1$ for the majority-vote channel, and Remark 2 single-letter zero-error
    capacity bounds under $\varepsilon$-identifiability.
  - **Section V-B**: Issa–Wagner–Kamath closed-form evaluation of stochastic maximal leakage
    $\widetilde{\mathcal{L}}_{\star, b}(P_{XY})$ and $\widetilde{\mathcal{L}}_\star(P_{XY})$,
    exact bridge $I_\infty(\mu_X, \kappa_{Y \mid X}) = \widetilde{\mathcal{L}}_\star(P_{XY})$ to
    Sibson mutual information at order $\alpha = \infty$, fixed-input stochastic transition kernel
    suprema $\sup_W \widetilde{\mathcal{L}}_\star(P_X \otimes W) =
    \min\{\log |\mathrm{supp}(P_X)|, \log |\mathbb{Y}|\}$, worst-case full-input-support channel
    supremum, and the Equation (10) channel suprema comparison
    $\sup_{P_{XY}} \widetilde{\mathcal{L}}_\star(X \to Y) =
    \sup_W \widetilde{\mathcal{L}}_\star(P_X \otimes W) = \sup_K I_\star(X_K; Y_K) \le
    \sup_K \mathcal{L}_\star(X_K \to Y_K)$ with exact equality characterization.
  - **Section VI (Equation (11) & Tradeoffs)**: Uniform midpoint quantizer definition, worst-case
    $\ell_1$ distortion bound $|y - \hat{c}_\delta(y)| \le \delta / 2$, non-stochastic and
    stochastic leakage monotonicity across integer step-size multiples, strict privacy-utility
    separation witness, and pointwise/step-size comparison counterexamples.
  - **Appendices A–D**: Axiomatic properties summary and DPI counterexample (Appendix A), proof of
    Proposition 3 (Appendix B), worst-case attribute proof of Proposition 4 (Appendix C), and the
    inversion formula
    $\mathcal{L}_b(X \to Y) = \log_b\bigl(|\llbracket X \rrbracket| / (|\llbracket X \rrbracket| + 1 - b^{\mathcal{L}_{\star, b}(X \to Y)})\bigr)$
    (for $b > 1$ and $b = e$) with equivalence of monotonicity (Appendix D).
- **Out of scope**: Section VI and Appendix D empirical evaluations on the UCI Hungarian heart
  disease dataset (`Figs. 2–4`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Declarations | Module |
| --- | --- | --- |
| Sec. II (Uncertain variables & $I_{0, b}$) | `condRangeEvent_eq_biUnion`, `card_marginalFinset_comp_le`, `zeroMutualInfoBase_nonneg` | `Papers/arxiv_2107_01113/LeakageAndVoting.lean` |
| Sec. III, Defs. 1–2, Props. 1–2 | `guessingLeakageBase_comp_dataProcessing`, `guessingLeakage_comp_dataProcessing`, `guessingLeakageBase_eq_zero_iff` | `Papers/arxiv_2107_01113/LeakageAndVoting.lean` |
| Sec. III, Props. 3(a)–(d) & 4, Apps. B–C | `guessingLeakageBase_le_maximal_of_factors`, `worstCaseAttribute_attains_maximalBase`, `maximalGuessingLeakage_properties` | `Papers/arxiv_2107_01113/LeakageAndVoting.lean` |
| Sec. III, Prop. 3(e) counterexample | `prop3e_counterexample` | `Papers/arxiv_2107_01113/LeakageAndVoting.lean` |
| Sec. III, Remark 1 (Asymmetry) | `maximalGuessingLeakageBase_asymmetry_of_jointRange`, `maximalGuessingLeakage_asymmetry_of_jointRange` | `Papers/arxiv_2107_01113/LeakageAndVoting.lean` |
| Sec. III, Example 1 & Fig. 1 (Majority vote) | `majorityVoteThreshold`, `guessingLeakageBase_singleVote_eq`, `guessingLeakageBase_majorityVote_all_eq`, `guessingLeakageBase_majorityVote_all_odd`, `guessingLeakageBase_majorityVote_all_even_bounds`, `majorityVoteWorstCaseAttr`, `maximalGuessingLeakageBase_majorityVote_eq`, `maximalGuessingLeakageBase_majorityVote_strictMono` | `Papers/arxiv_2107_01113/LeakageAndVoting.lean` |
| Sec. IV, Def. 3, Eq. (8), Cor. 5 | `isNonstochasticIdentifiableBase_pointwise`, `rpow_maximalLeakageBase_add_card_mul_rpow_neg`, `exp_maximalLeakage_add_card_mul_exp_neg`, `maximalLeakageBase_le_of_identifiable`, `maximalLeakage_le_of_identifiable`, `tendsto_identifiabilityBound_zero` | `Papers/arxiv_2107_01113/LeakageAndVoting.lean` |
| App. D & Fig. 4 (Inversion formula) | `inversion_denom_pos`, `guessingLeakageBase_eq_logb_inversion`, `guessingLeakage_eq_log_inversion`, `maximalLeakageBase_eq_logb_inversion`, `guessingLeakageBase_mono_in_maximal` | `Papers/arxiv_2107_01113/LeakageAndVoting.lean` |
| Sec. V-A, Prop. 6 & Ex. 2 (Maximin info) | `maximinInfoBase_bounds_oneShot`, `maximinInfo_bounds_oneShot`, `overlapPartition_majorityVote`, `maximinInfoBase_majorityVote_eq_one`, `maximinInfoBase_majorityVote_lt_maximal_of_ge_two` | `Papers/arxiv_2107_01113/OneShotAndCapacity.lean` |
| Sec. V-A, Remark 2 (Zero-error capacity) | `zeroErrorCapacity_le_sup_maximalLeakageBase`, `zeroErrorCapacity_le_sup_maximalLeakage`, `zeroErrorCapacity_identifiable_bound` | `Papers/arxiv_2107_01113/OneShotAndCapacity.lean` |
| Sec. V-B, Eq. (10) (Stochastic bridge) | `stochasticMaximalLeakageBase_eval`, `stochasticMaximalLeakage_eval`, `stochasticMaximalLeakage_eq_sibson_top`, `sup_stochasticMaximalLeakageBase_kernel`, `sup_stochasticMaximalLeakage_kernel`, `sup_stochasticMaximalLeakageBase_kernel_fullSupport`, `sup_stochasticMaximalLeakage_kernel_fullSupport`, `sup_stochasticMaximalLeakage_fullSupport`, `channel_suprema_comparison_eq9` | `Papers/arxiv_2107_01113/OneShotAndCapacity.lean` |
| Sec. VI, Eq. (11) & App. A | `quantizer_distortion_bound`, `quantizer_nonstochastic_tradeoff`, `quantizer_stochastic_tradeoff`, `exists_quantizer_strict_privacy_utility_witness`, `sec6_pointwise_stochastic_le_maximin_counterexample`, `quantizer_step_size_nonmonotone_counterexample`, `axiomatic_properties_summary`, `appA_dpi_equality_counterexample` | `Papers/arxiv_2107_01113/OneShotAndCapacity.lean` |
| Top-level namespace | Contains `LeakageAndVoting` and `OneShotAndCapacity` | `Papers.arxiv_2107_01113` |

## Formalization Notes

The notes below record seven discrepancies identified between the compiled source text in
`paper.tex` (`arXiv:2107.01113v1`) and the verified mathematical statements in this formalization,
together with formalized Lean counterexamples and repaired statements.

### 1. Section III, Proposition 3(e) and Appendix B (`arXiv:2107.01113v1`)

- **Source location**: Section III, Proposition 3(e) (`paper.tex`, lines 274–275) and Appendix B
  (`paper.tex`, line 706).
- **Source statement**: Proposition 3(e) states that if $(X_i, Y_i)$ ($i = 1, \dots, n$) are
  unrelated across distinct indices $i \ne i'$, then
  $$\mathcal{L}_\star((X_1, \dots, X_n) \to (Y_1, \dots, Y_n)) = \sum_{i=1}^n \mathcal{L}(X_i \to Y_i).$$
  Appendix B argues for this equality by taking the supremum over product attributes
  $(U_i)_{i=1}^n$ satisfying $U_i - X_i - Y_i$.
- **Discrepancy**: Taking the supremum over product attributes $(U_i)_{i=1}^n$ does not exhaust all
  joint attributes $g(X_1, \dots, X_n)$ factoring through the tuple $(X_1, \dots, X_n)$ (in
  addition, the right-hand side of Proposition 3(e) writes $\mathcal{L}(X_i \to Y_i)$ rather than
  $\mathcal{L}_\star(X_i \to Y_i)$). Even with $\mathcal{L}_\star(X_i \to Y_i)$ on the right-hand
  side, equality does not hold in general; only superadditivity holds, and strict inequality can
  occur.
- **Lean counterexample**: `Papers.arxiv_2107_01113.prop3e_counterexample` in
  `Papers/arxiv_2107_01113/LeakageAndVoting.lean` constructs two unrelated pairs $(X_0, Y_0)$ and
  $(X_1, Y_1)$ on $\Omega = \mathrm{Fin}\, 4 \times \mathrm{Fin}\, 4$ taking values in
  $\mathrm{Fin}\, 3 \times \mathrm{Bool}$ (with $|\llbracket X_i \rrbracket| = 3$ and
  $\min_{y \in \{0, 1\}} |\llbracket X_i \mid Y_i(\omega) = y \rrbracket| = 2$ for each $i$)
  such that:
  - $\mathcal{L}_\star((X_0, X_1) \to (Y_0, Y_1)) = \log(3 \cdot 3 - 2 \cdot 2 + 1) = \log 6$,
  - $\sum_{i=0}^1 \mathcal{L}(X_i \to Y_i) = 2 \log(3 / 2) = \log(9 / 4)$, and
  - $\sum_{i=0}^1 \mathcal{L}_\star(X_i \to Y_i) = 2 \log(3 - 2 + 1) = \log 4 < \log 6$.
- **Repaired statements**:
  - **General superadditivity**:
    $\sum_{i} \mathcal{L}_\star(X_i \to Y_i) \le \mathcal{L}_\star((X_i)_i \to (Y_i)_i)$ for
    unrelated families (`InformationTheory.sum_maximalGuessingLeakage_le_pi` and
    `InformationTheory.maximalGuessingLeakage_pi_of_familyUnrelated`).
  - **Characterization of equality**: `InformationTheory.sum_maximalGuessingLeakage_eq_pi_iff`
    characterizes when superadditivity holds with equality.
  - **Exact additivity on product attributes**: When restricted to product attributes
    $U(\omega) = (g_i(X_i(\omega)))_i$, exact additivity
    $\mathcal{L}((g_i \circ X_i)_i \to (Y_i)_i) = \sum_i \mathcal{L}(g_i \circ X_i \to Y_i)$ holds
    (`InformationTheory.guessingLeakage_pi_product_eq_sum`).

### 2. Section III, Example 1: Individual-Vote Conditional Range for $n = 1$ (`arXiv:2107.01113v1`)

- **Source location**: Section III, Example 1 (`paper.tex`, lines 313–319).
- **Source statement**: In the piecewise display for $\llbracket U \mid Y(\omega) = 1 \rrbracket$
  when $U = X_i$ is an individual voter's binary vote, the $n = 1$ branch is printed as $\{0\}$.
- **Discrepancy**: For $n = 1$ voter, the majority-vote threshold function satisfies
  $Y(x) = \mathfrak{q}(x) = x_0$. Hence conditioning on $Y(\omega) = 1$ forces $X_0(\omega) = 1$, so
  $\llbracket X_i \mid Y(\omega) = 1 \rrbracket = \{1\}$ rather than $\{0\}$.
- **Repaired statement**: `Papers.arxiv_2107_01113.majorityVote_singleVote_condFinset_one_of_eq_one`
  proves $\llbracket X_i \mid Y(\omega) = 1 \rrbracket = \{1\}$ for $n = 1$. Because
  $|\{1\}| = |\{0\}| = 1$, the minimum conditional cardinality and the resulting leakage
  $\mathcal{L}_2(X_i \to Y) = 1$ (`guessingLeakageBase_singleVote_eq_one_of_eq_one`) are unchanged.

### 3. Section III, Example 1: Parity Comparison for All Votes $U = X$ (`arXiv:2107.01113v1`)

- **Source location**: Section III, Example 1 (`paper.tex`, lines 353–358).
- **Source statement**: For $U = X = (X_1, \dots, X_n)$, the prose states that
  $|\llbracket X \mid Y(\omega) = 0 \rrbracket| - |\llbracket X \mid Y(\omega) = 1 \rrbracket| < 0$
  if $n$ is odd and $= 0$ if $n$ is even.
- **Discrepancy**: The odd and even cases are swapped. For odd $n = 2m + 1 \ge 1$,
  $$|\llbracket X \mid Y(\omega) = 0 \rrbracket| = \sum_{k=0}^{m} \binom{2m+1}{k} = 2^{2m} = \sum_{k=m+1}^{2m+1} \binom{2m+1}{k} = |\llbracket X \mid Y(\omega) = 1 \rrbracket|,$$
  so the difference is $0$. For even $n = 2m + 2 \ge 2$,
  $$|\llbracket X \mid Y(\omega) = 1 \rrbracket| - |\llbracket X \mid Y(\omega) = 0 \rrbracket| = \binom{n}{n / 2} > 0,$$
  so $|\llbracket X \mid Y(\omega) = 0 \rrbracket| - |\llbracket X \mid Y(\omega) = 1 \rrbracket| = -\binom{n}{n / 2} < 0$.
- **Repaired statements**:
  - `Papers.arxiv_2107_01113.card_majorityVote_condFinset_zero_eq_one_of_odd` proves
    $|\llbracket X \mid Y(\omega) = 0 \rrbracket| = |\llbracket X \mid Y(\omega) = 1 \rrbracket| = 2^{n-1}$
    for odd $n \ge 1$.
  - `Papers.arxiv_2107_01113.card_majorityVote_condFinset_one_eq_zero_add_central_of_even` and
    `Papers.arxiv_2107_01113.card_majorityVote_condFinset_zero_lt_one_of_even` prove
    $|\llbracket X \mid Y(\omega) = 0 \rrbracket| < |\llbracket X \mid Y(\omega) = 1 \rrbracket|$
    for even $n \ge 2$.
  - `Papers.arxiv_2107_01113.card_majorityVote_condFinset_zero_le_one` establishes
    $|\llbracket X \mid Y(\omega) = 0 \rrbracket| \le |\llbracket X \mid Y(\omega) = 1 \rrbracket|$
    for all $n \ge 1$, confirming that the minimum over $y \in \{0, 1\}$ is still achieved at
    $y = 0$ for every $n \ge 1$.

### 4. Section V-B, Equation (10) and Channel Suprema Displays (`arXiv:2107.01113v1`)

- **Source location**: Section V-B (`paper.tex`, lines 590–605 and Equation (10)).
- **Source statement**: Lines 591–592 write
  $$\sup_{p(y \mid x)} \widetilde{\mathcal{L}}_\star(X \to Y)
  = \min\{H_0(X), H_0(Y)\} = \min\{|\llbracket X \rrbracket|, |\llbracket Y \rrbracket|\}.$$
  Lines 596 and 605 state $\sup_{\llbracket Y \mid X \rrbracket} \mathcal{L}_\star(X \to Y) = H_0(X)$
  and state that equality in
  $\sup_{\llbracket Y \mid X \rrbracket} I_\star(X; Y) \le
  \sup_{\llbracket Y \mid X \rrbracket} \mathcal{L}_\star(X \to Y)$
  holds when $\llbracket X \rrbracket \le \llbracket Y \rrbracket$.
- **Discrepancy**:
  1. Line 592 omits the logarithm in $\min\{|\llbracket X \rrbracket|, |\llbracket Y \rrbracket|\}$
     (for a fixed input distribution $P_X$ and output alphabet $\mathbb{Y}$, the supremum over
     transition kernels $W : \mathbb{X} \to \mathcal{P}(\mathbb{Y})$ is
     $\min\{\log |\mathrm{supp}(P_X)|, \log |\mathbb{Y}|\}$, which equals
     $\min\{\log |\mathbb{X}|, \log |\mathbb{Y}|\}$ when $\mathrm{supp}(P_X) = \mathbb{X}$).
  2. Line 596 states $\sup_{\llbracket Y \mid X \rrbracket} \mathcal{L}_\star(X \to Y) = H_0(X)$
     without excluding the trivial output alphabet $|\mathbb{Y}| = 1$. When $|\mathbb{Y}| = 1$ and
     $|\mathbb{X}| \ge 2$, every nonempty non-stochastic channel
     $K : \mathbb{X} \to \mathcal{P}_{\mathrm{fin}}(\mathbb{Y})$ is constant, so $X$ and $Y$ are
     unrelated and $\sup_{\llbracket Y \mid X \rrbracket} \mathcal{L}_\star(X \to Y) = 0 <
     \log |\mathbb{X}| = H_0(X)$.
  3. Line 605 omits cardinality bars in $\llbracket X \rrbracket \le \llbracket Y \rrbracket$ and
     the boundary case $|\mathbb{Y}| = 1$: equality
     $\sup_{\llbracket Y \mid X \rrbracket} I_\star(X; Y) =
     \sup_{\llbracket Y \mid X \rrbracket} \mathcal{L}_\star(X \to Y)$ holds if and only if
     $|\mathbb{X}| \le |\mathbb{Y}|$ or $|\mathbb{Y}| = 1$.
- **Lean counterexample and repaired statements**:
  - The second conjunct of `Papers.arxiv_2107_01113.sec6_pointwise_stochastic_le_maximin_counterexample`
    in `Papers/arxiv_2107_01113/OneShotAndCapacity.lean` proves that for $\mathbb{X} = \mathrm{Bool}$
    ($|\mathbb{X}| = 2$) and $\mathbb{Y} = \mathrm{Unit}$ ($|\mathbb{Y}| = 1$), every nonempty
    channel $K : \mathrm{Bool} \to \mathrm{Finset}\,\mathrm{Unit}$ satisfies
    $\mathcal{L}_\star(X_K \to Y_K) = 0 < \log 2$.
  - `Papers.arxiv_2107_01113.sup_stochasticMaximalLeakage_kernel`,
    `Papers.arxiv_2107_01113.sup_stochasticMaximalLeakage_kernel_fullSupport`, and
    `Papers.arxiv_2107_01113.channel_suprema_comparison_eq9` establish the fixed-input kernel
    supremum $\min\{\log |\mathrm{supp}(P_X)|, \log |\mathbb{Y}|\}$, the full-support kernel
    supremum $\min\{\log |\mathbb{X}|, \log |\mathbb{Y}|\}$, and the exact equality condition
    $|\mathbb{X}| \le |\mathbb{Y}| \lor |\mathbb{Y}| = 1$.

### 5. Section VI, Pointwise Comparison Between Stochastic Maximal Leakage and Maximin Information (`arXiv:2107.01113v1`)

- **Source location**: Section VI (`paper.tex`, line 638).
- **Source statement**: Line 638 states that, as seen from Equation (10),
  $\widetilde{\mathcal{L}}_\star(X \to \hat{Y})$ is pointwise upper bounded by $I_\star(X; \hat{Y})$.
- **Discrepancy**: Equation (10) compares channel suprema rather than pointwise values on a fixed
  channel. Because $I_\star(X; \hat{Y})$ depends only on the support of $(X, \hat{Y})$ whereas
  $\widetilde{\mathcal{L}}_\star(X \to \hat{Y})$ depends on transition probabilities, a full-support
  joint distribution can have $I_\star(X; \hat{Y}) = 0$ while
  $\widetilde{\mathcal{L}}_\star(X \to \hat{Y}) > 0$.
- **Lean counterexample**: The first conjunct of
  `Papers.arxiv_2107_01113.sec6_pointwise_stochastic_le_maximin_counterexample` in
  `Papers/arxiv_2107_01113/OneShotAndCapacity.lean` constructs a full-support binary symmetric
  distribution $P_{XY}$ on $\mathrm{Bool} \times \mathrm{Bool}$ (with diagonal probability $3 / 8$
  and off-diagonal probability $1 / 8$) and observable $\mathrm{val}(\mathrm{false}) = 0$,
  $\mathrm{val}(\mathrm{true}) = 1$ quantized at $\delta = 1$, for which
  $$I_\star(X; \hat{Y}_1) = 0 < \log(3 / 2) = \widetilde{\mathcal{L}}_\star(X \to \hat{Y}_1).$$

### 6. Section VI, Quantizer Step-Size and Maximum-Distortion Monotonicity (`arXiv:2107.01113v1`)

- **Source location**: Section VI (`paper.tex`, lines 629–634) and Figure 3
  (`figures/MaxLProbvsMaxD.tex`, lines 45–48).
- **Source statement**: Lines 629–634 state that the maximum distortion
  $\max_{y \in \llbracket Y \rrbracket} |y - \hat{c}_\delta(y)|$ grows with the step size $\delta$
  and that $\mathcal{L}(X \to \hat{Y})$ and $I_\star(X; \hat{Y})$ decrease as the maximum
  distortion (or step size $\delta$) increases.
- **Discrepancy**: For arbitrary real step sizes $0 < \delta_1 < \delta_2$, shifting quantization
  bin boundaries can simultaneously increase the worst-case distortion
  $\max_{y \in \llbracket Y \rrbracket} |y - \hat{c}_\delta(y)|$ and separate values that fell
  into a common bin under $\delta_1$, strictly increasing $\mathcal{L}_\star(X \to \hat{Y}_\delta)$,
  $I_\star(X; \hat{Y}_\delta)$, and $\widetilde{\mathcal{L}}_\star(X \to \hat{Y}_\delta)$ (the
  experimental table in `figures/MaxLProbvsMaxD.tex`, lines 45–48, similarly exhibits increases from
  $1.40247$ to $1.41005$ and from $1.17161$ to $1.19308$ as maximum distortion increases from $19$ to
  $20$ and from $22$ to $23$). Monotonicity holds unconditionally along positive integer step-size
  multiples $\delta' = m\delta$ ($m \in \mathbb{N}_{\ge 1}$), where
  $\hat{c}_{m\delta} \circ \hat{c}_\delta = \hat{c}_{m\delta}$.
- **Lean counterexample and repaired statements**:
  - `Papers.arxiv_2107_01113.quantizer_step_size_nonmonotone_counterexample` in
    `Papers/arxiv_2107_01113/OneShotAndCapacity.lean` constructs $\Omega = \mathrm{Bool}$ with
    $X = \mathrm{id}$, $Y(\mathrm{false}) = 4 / 5$, $Y(\mathrm{true}) = 6 / 5$, and uniform diagonal
    distribution $P$ on $\mathrm{Bool} \times \mathrm{Bool}$, where increasing $\delta$ from
    $\delta_1 = 7 / 10$ to $\delta_2 = 1$ strictly increases the maximum distortion from $1 / 4$ to
    $3 / 10$ while strictly increasing $\mathcal{L}_\star(X \to \hat{Y}_\delta)$,
    $I_\star(X; \hat{Y}_\delta)$, and $\widetilde{\mathcal{L}}_\star(X \to \hat{Y}_\delta)$ from
    $0$ to $\log 2$.
  - `Papers.arxiv_2107_01113.quantizer_nonstochastic_tradeoff` and
    `Papers.arxiv_2107_01113.quantizer_stochastic_tradeoff` establish coarse-to-fine monotonicity
    for all positive integer multiples $\delta' = m\delta$.

### 7. Appendix A, Data Processing Inequality Misprint (`arXiv:2107.01113v1`)

- **Source location**: Appendix A, item R3(a) (`paper.tex`, line 680).
- **Source statement**: Item R3(a) states that for any Markov chain $X - Y - Z$,
  $$\mathcal{L}(X \to Y) = \min\{\mathcal{L}(X \to Z), \mathcal{L}(Y \to Z)\}.$$
- **Discrepancy**: For a Markov chain $X - Y - Z$, data processing bounds the outer leakage
  $\mathcal{L}(X \to Z)$ above by $\min\{\mathcal{L}(X \to Y), \mathcal{L}(Y \to Z)\}$; equality
  with $\mathcal{L}(X \to Y)$ does not hold in general.
- **Lean counterexample and repaired statements**:
  - `Papers.arxiv_2107_01113.appA_dpi_equality_counterexample` in
    `Papers/arxiv_2107_01113/OneShotAndCapacity.lean` exhibits $\Omega = \mathrm{Bool}$ with
    $X = Y = \mathrm{id}$ and constant $Z : \mathrm{Bool} \to \mathrm{Unit}$, which satisfies
    `UncertainMarkov X Y Z` while
    $\mathcal{L}(X \to Y) = \log 2 \ne 0 = \min\{\mathcal{L}(X \to Z), \mathcal{L}(Y \to Z)\}$.
  - `Papers.arxiv_2107_01113.guessingLeakageBase_comp_dataProcessing`,
    `Papers.arxiv_2107_01113.guessingLeakage_comp_dataProcessing`, and
    `Papers.arxiv_2107_01113.axiomatic_properties_summary` prove the data processing inequality
    $\mathcal{L}(U \to Z) \le \mathcal{L}(U \to Y)$ along $U - X - Y - Z$.
