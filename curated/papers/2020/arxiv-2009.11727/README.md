# Formalization of `arXiv:2009.11727v2`

Lean 4 formalization of *Evolution of Coordination in Pairwise and Multi-player Interactions via
Prior Commitments* by Ogbo Ndidi Bianca, Aiman Elgarig, and The Anh Han (`arXiv:2009.11727v2`,
compiled source `Commitment_in_coordination_games.tex`).

## Scope

This formalization covers all analytical game definitions, evolutionary dynamics models,
risk-dominance criteria, parameter thresholds, comparative statics, finite-population fixation and
rare-mutation Markov chain ergodicity results, and exact analytical benchmark threshold evaluations
from `Commitment_in_coordination_games.tex` (Sections 3, 4.1.1, 4.2.1, 4.2.2, and the analytical
thresholds quoted in Appendix Figure 9). Sections 4.1.2, 4.3, and the Appendix figures (Figures
1–10) report numerical plots and contour simulations of the finite-population stationary
distributions; the underlying transition matrices, uniqueness of their stationary distributions,
and all quoted analytical thresholds (`79/120`, `7/12`, `1/2`, `144/137`, `180/137`, `12`, `235/4`)
are formally proved under standard Lean axioms. Two clarified regime hypotheses and two local,
repairable typographical discrepancies in the compiled source are documented with concrete
counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Evolution of Coordination in Pairwise and Multi-player Interactions via Prior Commitments*
- **Author(s)**: Ogbo Ndidi Bianca, Aiman Elgarig, The Anh Han
- **Copyright**: Copyright © 2020 Ogbo Ndidi Bianca, Aiman Elgarig, The Anh Han (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.11727 (`arXiv:2009.11727v2`); arXiv cs.MA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

### Paper Modules (`namespace Papers.arxiv_2009_11727`)

- `Papers/arxiv_2009_11727/Defs.lean`: Two-player TD payoff matrix (Eq. (1)) and Nash equilibrium
  classification, eight-strategy pairwise commitment payoff matrix (Eq. (2)), fair-agreement
  characterization, $N$-player TD benefit fractions and payoffs (Eqs. (3)–(5)), $N = 2$ recovery,
  optimality of the target split $k = \mu$, and the six-strategy space `MultiStrategy`.
- `Papers/arxiv_2009_11727/PairwiseAnalysis.lean`: Proposer competition (`HP` vs. `LP`), exact
  six-strategy risk-dominance equivalences (Eq. (11)), parameter bounds on $\theta_1, \theta_2,
  \delta$ (Eq. (12)), fair-agreement reduction (Eq. (13)), competitiveness threshold
  `pairwiseAlphaThreshold` (Eq. (14)) and comparative statics in $\epsilon$, $\delta$, and
  $b_H$, finite-$Z$ Fermi fixation and rare-mutation Markov chain ergodicity, index-swap
  discrepancy witnesses, benchmark evaluations, and joint non-vacuity witness
  `pairwise_viability_nonvacuous`.
- `Papers/arxiv_2009_11727/MultiplayerAnalysis.lean`: Harmonic numbers, repaired multi-player
  group payoffs `multiCommitPayoff` (compiled Table 2, referred to as Table 1 in prose) and
  discrepancy counterexamples, exact risk-dominance thresholds against `HC`, `LC`, `HN`, and `LN`
  (Eqs. (15)–(18)) and combined minimum threshold, equivalence of `HP` and `LP`, structural results
  at $\mu = N$ and in $\alpha$, finite-$Z$ hypergeometric fixation and rare-mutation Markov chain
  ergodicity, finite-$Z$ threshold shift, five-player Appendix benchmark values, and joint
  non-vacuity witness `multiplayer_viability_nonvacuous`.

### Reusable Library Modules (`PaperLib`)

- `PaperLib/Optimization/GameTheory/FixationProbability.lean`: Fermi imitation rule, finite-$Z$
  birth-death transition rates, general and Fermi fixation probabilities, exact exponential
  reversal ratio, and ergodicity (stochasticity, irreducibility, unichain property, unique
  stationary distribution) of the rare-mutation limit Markov chain.
- `PaperLib/Optimization/GameTheory/RiskDominance.lean`: Finite-population pairwise and
  hypergeometric $N$-player average payoffs, Chu-Vandermonde binomial summation identity,
  pairwise and multi-player risk dominance (`IsRiskDominant`, `IsStrictRiskDominant`,
  `IsMultiplayerRiskDominant`, `IsStrictMultiplayerRiskDominant`), and finite-population /
  large-$Z$ Fermi fixation dominance theorems.

## Paper-to-Lean Correspondence

| Compiled source (`Commitment_in_coordination_games.tex`) | Lean declaration(s) |
| --- | --- |
| §3.1.1, Eq. (1) (L241–252): 2×2 TD payoff matrix, $a < b$, $d < c$ | `TechChoice`, `tdEntryA`–`tdEntryD`, `tdPayoff`, `tdEntryA_lt_tdEntryB`, `tdEntryD_lt_tdEntryC`, `isNashEquilibrium_tdGame_*` |
| §3.1.2, Eq. (2) (L295–309): 8-strategy commitment payoff matrix & averages | `PairwiseStrategy`, `pairwiseCommitPayoff`, `pairwiseCommitPayoff_hp_hp_eq_avg`, `pairwiseCommitPayoff_hp_lp_eq_avg`, `pairwiseCommitPayoff_lp_hp_eq_avg` |
| §3.1.2 (L311–313): Fair agreement characterization & payoff equalization | `IsFairAgreement`, `isFairAgreement_iff_equal_honoured_payoffs`, `IsFairAgreement.payoff_eq_fair`, `IsFairAgreement.payoff_hp_lp_eq_lp_hp` |
| §3.2.1, Eqs. (3)–(5) (L318–348): $N$-player TD payoffs $\Pi_H(k), \Pi_L(k)$, $N=2$ recovery, optimal group payoff $A$ | `multiFractionH`, `multiFractionL`, `multiPayoffH`, `multiPayoffL`, `optimalGroupPayoff`, `multiPayoffH_two_one_*`, `multiPayoffL_two_one_*`, `groupAvgPayoff_eq_optimalGroupPayoff_at_mu`, `groupAvgPayoff_le_optimalGroupPayoff` |
| §3.3, Eqs. (6)–(10) (L363–413): Fermi rule, pairwise/hypergeometric payoffs, fixation probability, rare-mutation Markov chain, large-$Z$ risk dominance | `GameTheory.fermiImitationProb`, `GameTheory.birthDeathTransitionPos`, `GameTheory.birthDeathTransitionNeg`, `GameTheory.fixationProb`, `GameTheory.fermiFixationProb`, `GameTheory.rareMutationMatrix`, `GameTheory.existsUnique_stationary_rareMutationMatrix`, `GameTheory.pairwiseAvgPayoff`, `GameTheory.multiplayerAvgFocalPayoff`, `GameTheory.multiplayerAvgOppPayoff`, `GameTheory.exists_fermiFixationProb_lt_of_isStrictRiskDominant`, `GameTheory.exists_fermiFixationProb_lt_of_isStrictMultiplayerRiskDominant` |
| §4.1.1 (L457): Pairwise `HP` vs. `LP` risk dominance | `isStrictRiskDominant_hp_lp_iff`, `isRiskDominant_lp_hp_iff`, `IsFairAgreement.isRiskDominant_hp_lp`, `IsFairAgreement.isRiskDominant_lp_hp` |
| §4.1.1, Eq. (11) (L461–468): 6-strategy pairwise viability conditions | `isStrictRiskDominant_hp_*_iff`, `isStrictRiskDominant_lp_*_iff`, `isStrictRiskDominant_hp_all_nonProposers_iff`, `isStrictRiskDominant_lp_all_nonProposers_iff` |
| §4.1.1, Eq. (12) (L471–477): Bounds on $\theta_1$, $\theta_2$, $\delta$ | `isStrictRiskDominant_hp_hc_lc_iff_theta1`, `isStrictRiskDominant_lp_hc_lc_iff_theta2`, `isStrictRiskDominant_hp_hf_lf_iff_delta`, `isStrictRiskDominant_lp_hf_lf_iff_delta` |
| §4.1.1, Eq. (13) (L497–509): Fair-agreement reduction & $b+c > 2\max\{a,d\}$ | `add_sub_two_max_lt_three_mul_sub`, `IsFairAgreement.isStrictRiskDominant_hp_all_nonProposers_iff`, `IsFairAgreement.isStrictRiskDominant_lp_all_nonProposers_iff`, `two_mul_max_lt_add_of_fair_viability` |
| §4.1.1, Eq. (14) (L511–530): $\alpha$-threshold, comparative statics & numerical examples (`0.658, 0.583, 0.5`) | `pairwiseAlphaThreshold`, `pairwiseFairBounds_iff_alpha_lt_threshold`, `IsFairAgreement.isStrictRiskDominant_hp_all_nonProposers_iff_alpha_lt`, `pairwiseAlphaThreshold_strictAnti_eps`, `pairwiseAlphaThreshold_mono_delta`, `pairwiseAlphaThreshold_strictAnti_bH_of_equal_cost`, `pairwiseAlphaThreshold_fig1_eps01`, `pairwiseAlphaThreshold_fig1_eps1`, `pairwiseAlphaThreshold_fig1_eps2` |
| §4.1.2 / §3.3 (L405, L563): Pairwise finite-$Z$ fixation & rare-mutation Markov chain | `pairwiseFixationProb`, `pairwiseTransitionMatrix`, `existsUnique_stationary_pairwiseTransitionMatrix`, `exists_largeZ_fixation_dominance_hp`, `exists_largeZ_fixation_dominance_lp`, `erratum_rareMutationMatrix_index_swap` |
| §4.2.1, Table 2 (referred to as Table 1 in prose, L640–688): Multi-player commitment group payoffs | `MultiStrategy`, `multiCommitPayoff`, `multiCommitPayoff_hp_eq_lp`, `erratum_table1_rows_7_9_13_counterexample`, `erratum_table1_rows_8_14_counterexample`, `multiPayoffL_zero_lt_multiPayoffL_N` |
| §4.2.2, Eqs. (15)–(18) (L691–814): Multi-player risk-dominance thresholds against `HC`, `LC`, `HN`, `LN` and combined minimum | `harmonicReal`, `multiEpsThresholdHC`, `multiEpsThresholdLC`, `multiEpsThresholdHN`, `multiEpsThresholdLN`, `multiEpsThresholdMin`, `isMultiplayerRiskDominant_hp_*_iff`, `isStrictMultiplayerRiskDominant_hp_*_iff`, `isMultiplayerRiskDominant_lp_iff_hp`, `isMultiplayerRiskDominant_hp_all_nonProposers_iff`, `not_isMultiplayerRiskDominant_hp_hc_of_mu_eq_N` |
| §4.3 & Appendix Fig. 9 (L860, L944–949): Multi-player finite-$Z$ fixation, Markov chain, finite-$Z$ threshold shift & benchmark values (`1.05, 1.31, 12.0, 58.75`) | `multiFixationProb`, `multiTransitionMatrix`, `existsUnique_stationary_multiTransitionMatrix`, `exists_largeZ_fixation_dominance_multi_hp`, `finiteZ_thresholdHC_lt_limit`, `multiEpsThresholdHC_fig9`, `multiEpsThresholdLC_fig9`, `multiEpsThresholdHN_fig9`, `multiEpsThresholdLN_fig9` |
| Non-vacuity witnesses | `pairwise_viability_nonvacuous`, `multiplayer_viability_nonvacuous` |

## Formalization Notes

This section records two clarified regime hypotheses and two local, repairable typographical
discrepancies identified in `Commitment_in_coordination_games.tex` (`arXiv:2009.11727v2`, Ogbo
Ndidi Bianca, Aiman Elgarig, and The Anh Han, *Evolution of Coordination in Pairwise and
Multi-player Interactions via Prior Commitments*). All downstream analytical results in the
manuscript hold under the clarified hypotheses and repaired definitions and are proved under
standard Lean axioms.

---

### 1. Target Split Optimality ($k = \mu$) in the Multi-Player TD Game (`Commitment_in_coordination_games.tex:345-348`, `arXiv:2009.11727v2`)

- **Compiled statement**: Section 3.2.1 (`Commitment_in_coordination_games.tex:345-348`) states
  that the optimal average group payoff in an $N$-player group is achieved when exactly $\mu$
  players adopt $H$ and $N - \mu$ adopt $L$, giving
  $$A := \frac{\mu(b_H - c_H) + (N - \mu)(b_L - c_L)}{N}.$$
- **Clarified hypothesis**: Without bounds relating the technology benefits and costs, the split
  $k = \mu$ need not maximize the group average payoff
  $\overline{\Pi}(k) := \frac{1}{N}(k \Pi_H(k) + (N - k)\Pi_L(k))$. Algebraically,
  $$N(A - \overline{\Pi}(k)) = \begin{cases}
    (1 - \alpha)(N - \mu)b_L + (\mu - k)(b_H - c_H + c_L), & k < \mu, \\
    (1 - \alpha)\mu b_H + (k - \mu)(b_L - c_L + c_H), & k > \mu.
  \end{cases}$$
  If $b_L - c_L + c_H < 0$, optimality at $k = \mu$ can fail even while all explicitly stated
  standing assumptions ($0 < b_L \le b_H$, $0 < \alpha < 1$, and $b_L - c_L < b_H - c_H$) hold.
  For instance, at $N = 5$, $\mu = 2$, $b_H = 6$, $b_L = 2$, $c_H = 1$, $c_L = 10$, and
  $\alpha = 1/2$, we have $A = -14/5$, whereas at $k = 3$ we obtain $\Pi_H(3) = 1$,
  $\Pi_L(3) = -8$, and $\overline{\Pi}(3) = (3 \cdot 1 + 2 \cdot (-8))/5 = -13/5 > -14/5 = A$.
- **Formalization**: `Papers.arxiv_2009_11727.groupAvgPayoff_le_optimalGroupPayoff`
  (`Papers/arxiv_2009_11727/Defs.lean`) explicitly includes the sufficient hypotheses
  `0 ≤ bL`, `bL ≤ bH`, `α < 1`, `0 ≤ bH - cH + cL`, and `0 ≤ bL - cL + cH`. These conditions
  hold automatically whenever both technologies are profitable with nonnegative costs
  ($0 \le c_H \le b_H$ and $0 \le c_L \le b_L$), or whenever $c_H = c_L$ and $0 \le b_L \le b_H$.

---

### 2. Rare-Mutation Transition Matrix Index Order (`Commitment_in_coordination_games.tex:405`, `arXiv:2009.11727v2`)

- **Compiled statement**: In Section 3.3 (`Commitment_in_coordination_games.tex:399-405`),
  $\rho_{j,i}$ is defined as the fixation probability of a single mutant of strategy $i$ in a
  resident population of $Z - 1$ individuals using strategy $j$ (the transition $j \to i$).
  Line 405 then defines the row-stochastic Markov chain transition matrix
  $M = (T_{ij})_{i,j=1}^q$ by
  $$T_{ij} = \frac{\rho_{j,i}}{q - 1} \quad (j \neq i), \qquad T_{ii} = 1 - \sum_{j \neq i} T_{ij},$$
  and identifies the stationary distribution with the normalized eigenvector of $M^\top$ for
  eigenvalue $1$ (equivalently, the left eigenvector $\pi M = \pi$).
- **Discrepancy**: For a row-stochastic matrix $M$ whose left eigenvector $\pi M = \pi$ gives the
  stationary distribution, $T_{ij}$ ($j \neq i$) represents the transition probability from resident
  state $i$ to monomorphic state $j$, which is $\rho_{i,j}/(q - 1)$ (fixation of a $j$-mutant in a
  resident $i$-population). Writing $\rho_{j,i}/(q - 1)$ transposes the off-diagonal fixation rates
  and reverses the stationary probability ordering between strategies.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2009_11727.erratum_rareMutationMatrix_index_swap`
    (`Papers/arxiv_2009_11727/PairwiseAnalysis.lean`): for any two-strategy fixation probabilities
    satisfying $0 < \rho_{0,1} < \rho_{1,0} \le 1$ (so strategy $0$ invades $1$ more readily than
    $1$ invades $0$), the repaired chain gives unique stationary weights $\pi(1) < \pi(0)$, whereas
    the index-swapped chain gives unique stationary weights $\pi'(0) < \pi'(1)$.
  - `Papers.arxiv_2009_11727.erratum_rareMutationMatrix_index_swap_fermi`
    (`Papers/arxiv_2009_11727/PairwiseAnalysis.lean`): concrete Fermi instantiation at $Z = 2$,
    $\beta = 1$, and constant payoffs $1$ vs. $0$.
- **Repair**: `GameTheory.rareMutationMatrix`
  (`PaperLib/Optimization/GameTheory/FixationProbability.lean`),
  `Papers.arxiv_2009_11727.pairwiseTransitionMatrix`, and
  `Papers.arxiv_2009_11727.multiTransitionMatrix` set the $(i, j)$ off-diagonal entry ($i \neq j$)
  to $\rho_{i,j}/(q - 1)$, where $\rho_{i,j}$ is the fixation probability of a single $j$-mutant in
  a resident $i$-population.

---

### 3. Comparative Statics of the Pairwise $\alpha$-Threshold in $b_H$ (`Commitment_in_coordination_games.tex:528`, `arXiv:2009.11727v2`)

- **Compiled statement**: Section 4.1.1 (`Commitment_in_coordination_games.tex:528`) observes that,
  for fixed commitment parameters $\epsilon, \delta$ and similar technology costs ($c_H = c_L$),
  a larger benefit ratio $b_H / b_L$ yields a smaller upper threshold $\alpha^*$ in Eq. (14).
- **Clarified hypothesis**: Setting $\gamma := \max\{\epsilon, 3\epsilon - 4\delta\}$, when
  $c_H = c_L$, $0 < b_L \le b_H$, and $\gamma \le b_H + b_L$, the minimum in Eq. (14) attains its
  first branch (`Papers.arxiv_2009_11727.pairwiseAlphaThreshold_eq_of_equal_cost`):
  $$\alpha^*(b_H) = \frac{1}{2} + \frac{b_L - \gamma}{2 b_H}.$$
  Consequently, $\alpha^*(b_H)$ is strictly decreasing in $b_H$ if and only if $\gamma < b_L$.
  When $b_L < \gamma \le b_H + b_L$, the numerator $b_L - \gamma$ is negative and increasing $b_H$
  strictly *increases* $\alpha^*(b_H)$ while keeping $\alpha^*(b_H) \in (0, 1)$. For example, at
  $b_L = 2$, $c_H = c_L = 1$, $\epsilon = 3$, and $\delta = 6$ (so $\gamma = 3 > 2 = b_L$),
  raising $b_H$ from $4$ to $6$ increases $\alpha^*$ from $3/8$ to $5/12$ (both strictly in
  $(0, 1)$). At the boundary $\gamma = b_L$, $\alpha^* = 1/2$ is independent of $b_H$.
- **Formalization**: `Papers.arxiv_2009_11727.pairwiseAlphaThreshold_strictAnti_bH_of_equal_cost`
  (`Papers/arxiv_2009_11727/PairwiseAnalysis.lean`) makes both the equal-cost hypothesis
  `cH = cL` and the exact regime condition `max ε (3 * ε - 4 * δ) < bL` explicit.

---

### 4. Argument of $\Pi_L(\cdot)$ in Table 2 (Referred to as Table 1 in Prose) (`Commitment_in_coordination_games.tex:640-688`, `arXiv:2009.11727v2`)

- **Compiled statement**: Section 3.2.1 (`Commitment_in_coordination_games.tex:317-340`,
  Eqs. (3)–(5)) defines $\Pi_H(k)$ and $\Pi_L(k)$ as the payoffs of $H$- and $L$-adopters in an
  $N$-player group containing $k$ players adopting $H$ and $N - k$ players adopting $L$. In the
  compiled manuscript, the model-parameters table (Section 3.3, lines 418–448) compiles as
  Table 1, so the multi-player payoff table (Section 4.2.1,
  `Commitment_in_coordination_games.tex:640-688`) compiles as **Table 2**, although the prose in
  Sections 3.2.2 (line 352) and 4.3 (line 860) refers to it as "Table 1". In Table 2, where $k$
  denotes the number of focal players ($i$) and $N - k$ the number of opponents ($j$):
  - Data row 7 (`line 667`, focal `LN` vs. `HP, HN, HC`), row 9 (`line 671`, focal `LN` vs. `LP`),
    and row 13 (`line 681`, focal `LC` vs. `HN, HC`) print $\Pi_L(k)$.
  - Data row 8 (`line 669`, focal `LN` vs. `LN, LC`) and row 14 (`line 683`, focal `LC` vs.
    `LN, LC`) print $\Pi_L(N)$.
- **Discrepancy**: In rows 7, 9, and 13, the $k$ focal players adopt $L$ while the $N - k$
  opponents adopt $H$, so the number of $H$-adopters is $N - k$, giving payoff $\Pi_L(N - k)$
  rather than $\Pi_L(k)$. In rows 8 and 14, all $N$ players adopt $L$ ($0$ $H$-adopters), giving
  payoff $\Pi_L(0)$ rather than $\Pi_L(N)$. Consistent with this, the manuscript's own analytical
  derivations in Eq. (16) (line 728) use $\Pi_L(0)$, and Eq. (18) (lines 791–798) sums $\Pi_L(k)$
  over the number $k \in \{0, \dots, N-1\}$ of `HP` players (i.e., $H$-adopters).
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2009_11727.erratum_table1_rows_7_9_13_counterexample`
    (`Papers/arxiv_2009_11727/MultiplayerAnalysis.lean`): for the paper's benchmark parameters
    $N = 5$, $\mu = 2$, $b_L = 2$, $c_L = 1$, $\alpha = 1/2$, and $k = 4$,
    $\Pi_L(5 - 4) = -1/4 < 1 = \Pi_L(4)$.
  - `Papers.arxiv_2009_11727.erratum_table1_rows_8_14_counterexample`
    (`Papers/arxiv_2009_11727/MultiplayerAnalysis.lean`): for the same parameters,
    $\Pi_L(0) = -2/5 < 1 = \Pi_L(5)$.
  - `Papers.arxiv_2009_11727.multiPayoffL_zero_lt_multiPayoffL_N`
    (`Papers/arxiv_2009_11727/MultiplayerAnalysis.lean`): whenever $1 \le \mu < N$, $b_L > 0$, and
    $\alpha < 1$, we have $\Pi_L(0) < \Pi_L(N)$.
- **Repair**: `Papers.arxiv_2009_11727.multiCommitPayoff` evaluates `multiPayoffL` at the actual
  number of $H$-adopters ($N - k$ in rows 7, 9, and 13; $0$ in rows 8 and 14), preserving all four
  analytical risk-dominance thresholds (Eqs. (15)–(18)) and the five-player Appendix benchmark
  values (`144/137`, `180/137`, `12`, and `235/4`).
