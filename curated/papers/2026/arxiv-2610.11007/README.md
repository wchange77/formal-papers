# Formalization of `arXiv:2610.11007v1`

## Formalization Notes

All statements below concern the compiled LaTeX source of Zexuan Liu, Yuning Yang, and Tiancheng Zhao, *"Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored Feedback"* (`arXiv:2610.11007v1`).

### 1. Rounded singleton net values in Proposition 3 (`prop:blind`)

- **Location**: `main.tex`, Appendix C.3, proof of `prop:blind` (lines 1410 and 1430).
- **Statement in source**: For the two-item shared-dilution instance with $c_1 = c_2 = 1$, $\kappa = 0.001$, $p_1 = p_2 = 0.5$, $\theta_1 = a_1 = 1$, $\theta_2 = a_2 = 8$, $g(x) = 1/(1 + x)$, $r_1 = 1$, and $r_2 = \pm 0.05$, the text writes
  $$R(\{2\}) = \pm 0.05 \cdot 0.5 \cdot \frac{8}{9} - 0.001$$
  as $0.021$ (for $r_2 = 0.05$) and $-0.023$ (for $r_2 = -0.05$).
- **Issue**: Truncated decimal evaluations; the exact rational values are $191/9000 \approx 0.02122$ and $-209/9000 \approx -0.02322$. All order comparisons used in the proof ($R(\{1\}) = 249/1000 > R(\{2\})$ and $R(\{2\}) < 0 = R(\emptyset)$) still hold strictly.
- **Verification & formalization**: `blindDeletionModel_helpful_and_harmful_values` in [Deletion.lean](Papers/arxiv_2610_11007/Deletion.lean) establishes the exact rational net values (`191 / 9000`, `-209 / 9000`, `249 / 1000`), verifies `≠ 21 / 1000` and `≠ -23 / 1000`, and proves all strict comparisons.

### 2. Boundary cases in Theorem C.5 (`thm:ident`, parts (b) and (e))

- **Location**: `main.tex`, Appendix C.2, `thm:ident` (lines 1312–1341) and its proof.
- **Part (b) — singleton designs ($|S_t| \le 1$)**:
  - **Issue**: Part (b) states without qualification on $g$ that under a singleton design neither $a_i$ nor $\theta_i$ is identified. While $a_i$ is indeed never identified (`exists_load_ne_of_singleton_design`) and $\theta_i$ is not identified when $g$ may vary (`exists_intrinsic_and_curve_ne_of_singleton_design`) or when $g$ is known and nonconstant on $(0, \infty)$ (`exists_intrinsic_ne_of_singleton_design_nonconst`, `exists_intrinsic_ne_of_singleton_design`), the constant dilution curve $g(x) \equiv 1$ satisfies all defining properties of a shared-dilution curve ($g(0) = 1$, $g > 0$, $g \le 1$, antitone on $[0, \infty)$). Under fixed known $g \equiv 1$, playing $\{i\}$ with $p_i > 0$ observes $\theta_i g(a_i) = \theta_i$ and uniquely identifies $\theta_i$.
  - **Verification & formalization**: `constantCurveSharedDilutionModel`, `constantCurveChannel`, and `constantCurveChannel_intrinsic_identified` in [Observation.lean](Papers/arxiv_2610_11007/Observation.lean) witness the $g \equiv 1$ boundary case where $\theta_1 = 1/2$ is uniquely identified; the exact domain-qualified non-identification theorems are `exists_intrinsic_ne_of_singleton_design_nonconst` (fixed nonconstant $g$) and `exists_intrinsic_and_curve_ne_of_singleton_design` (varying $g$).
- **Part (e) — never-played instructions ($i \notin S_t$ for all $t$)**:
  - **Issue**: Part (e) states without boundary qualification that if $i$ is never loaded then only $\delta_i p_i$ is identified and neither $\delta_i$ nor $p_i$ is separately identified. That holds on the interior $0 < \delta_i p_i < 1$ (`exists_gapRate_and_relevanceProb_ne_of_never_played`), but fails at the boundary $\delta_i p_i = 1$ (since $\delta_i \in (0, 1]$ and $p_i \in [0, 1]$ force $\delta_i = 1$ and $p_i = 1$) and for $p_i$ at $\delta_i p_i = 0$ (since $\delta_i > 0$ forces $p_i = 0$, while leaving $\delta_i$ unidentified).
  - **Verification & formalization**: `gapRate_and_relevanceProb_eq_one_of_never_played`, `relevanceProb_eq_zero_of_never_played`, `exists_gapRate_ne_of_relevanceProb_eq_zero_never_played`, and `neverPlayOneDesign_boundary_counterexamples` (`unitSightingChannel`, `zeroRelevanceChannel`) in [Observation.lean](Papers/arxiv_2610_11007/Observation.lean).

### 3. Degenerate $\Delta_{\max} = 0$ learning-term inequality in Corollary C.13 (`cor:tuned`)

- **Location**: `main.tex`, Appendix C.5, `cor:tuned` (lines 1784–1814).
- **Statement in source**: The corollary displays both a bound on $\Lambda_T(n_0) = \Delta_{\max} J n_0 + 2 n_B T \varepsilon_{\mathrm{SD}}(n_0)$ by $(19/10)(J \Delta_{\max})^{1/3}(C_1 T)^{2/3} + J \Delta_{\max}(n_{\min} + 1) + \Delta_{\max}$ and the resulting upper bound on $\mathrm{Reg}_T$.
- **Issue**: When $\Delta_{\max} = 0$, every term on the displayed right-hand side for $\Lambda_T(n_0)$ evaluates to $0$, whereas $\Lambda_T(n_0) = 2 n_B T \varepsilon_{\mathrm{SD}}(n_0) = C_1 T n_0^{-1/2} > 0$ for all $N, T, n_B \ge 1$.
- **Verification & formalization**: `cor_tuned_deltaMax_zero_counterexample` in [Regret/Tuned.lean](Papers/arxiv_2610_11007/Regret/Tuned.lean) constructs a concrete instance ($N = 1$, $m = 2$, $L = 1$, $T = 1$, $B = 1$, $\kappa = 1/4$, $\theta_1 = 1/2$, $a_1 = 1$, $p_1 = 1$, $g(x) = 1/(1 + x)$) with $\Delta_{\max} = 0$ where the displayed bound on $\Lambda_T(n_0)$ fails strictly ($0 < \Lambda_T(n_0)$). For the amended statements: `etc_lambdaTerm_tuned_le` establishes the displayed $\Lambda_T(n_0)$ bound under $\Delta_{\max} > 0$, `etc_lambdaTerm_tuned_of_bound_le` establishes it when tuning with any upper bound $\bar\Delta \ge \Delta_{\max}$ satisfying $\bar\Delta > 0$, and `etc_regret_tuned` establishes the overall $\mathrm{Reg}_T$ inequality unconditionally for all $\Delta_{\max} \ge 0$ (since $\mathrm{Reg}_T \le 0$ when $\Delta_{\max} = 0$).

### 4. Upper bound $\bar\Delta = n_B + \kappa B$ in the tuning remark after `cor:tuned`

- **Location**: `main.tex`, Appendix C.5, remark immediately following `cor:tuned` (lines 1816–1820).
- **Statement in source**: The remark suggests setting $\bar\Delta = n_B + \kappa B$, writing that $R(S^\star) \le n_B$ and $R(S) \ge -\kappa B$ imply $\Delta_{\max} \le n_B + \kappa B$.
- **Issue**: Under Assumption C.2 (`ass:mag`), conditional gains lie in $[-1, 1]$, so expected item values $w_i \in [-1, 1]$ may be negative. When $w_i < 0$, $R(S) = \sum_{i \in S} w_i q_i(S) - \kappa C(S)$ can be as small as $-|S| - \kappa B \ge -N - \kappa B$ rather than $-\kappa B$, allowing $\Delta_{\max} > n_B + \kappa B$.
- **Verification & formalization**: `signedRemark_deltaMax_counterexample` in [Regret/Tuned.lean](Papers/arxiv_2610_11007/Regret/Tuned.lean) exhibits an instance under all standing assumptions ($N = 4$, $m = 2$, $B = 2$, $c_i = 1$, $\kappa = 1/100$, $\lambda = 1$, $a_i = \theta_i = 1$, $g(x) = 1/(1 + x/10)$, $w_1 = w_2 = 1$, $w_3 = w_4 = -1$) where $R(\{1, 2\}) = 5/3 - 1/50$ and $R(\{3, 4\}) = -5/3 - 1/50$, giving $n_B + \kappa B \le 2.02 < 10/3 \le \Delta_{\max}$. For the amended bounds: `maxSessionLoss_le_maxCard_add_pool` proves the unconditional bound $\Delta_{\max} \le n_B + N + \kappa B$ under $|w_i| \le 1$, and `maxSessionLoss_le_card_add_cost` proves the sharper bound $\Delta_{\max} \le n_B + \kappa B$ when $w_i \ge 0$ on $[N]$.

## Source & Attribution

- **Title**: *Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored Feedback*
- **Author(s)**: Zexuan Liu, Yuning Yang, Tiancheng Zhao
- **Copyright**: Copyright © 2026 Zexuan Liu, Yuning Yang, Tiancheng Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.11007 (`arXiv:2610.11007v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all mathematical definitions, assumptions, constructions, lemmas, propositions, theorems, corollaries, and proofs in `arXiv:2610.11007v1` (`main.tex` and `experiments.tex`) inside `namespace Papers.arxiv_2610_11007`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no new domain axioms.

- **Non-theorem empirical sections**: Section 5 (`experiments.tex`, `sec:experiments`) and Appendix D (`main.tex`, `app:experiments`) report empirical LLM evaluation plots (`fig:smain*`, `fig:scal`, `fig:l3`) and synthetic simulation parameters on Claude Haiku 4.5 and Claude Sonnet 5.5 rather than mathematical theorems; the structural model and regret theorem hypotheses matching the synthetic simulation regimes are witnessed explicitly by `benchmarkModel`, `benchmarkMNLModel`, `etc_benchmark_witness`, and `lowerBound_benchmark_witness`.
- **Formalization notes**: Four mathematical discrepancies in `arXiv:2610.11007v1` (rounded singleton values in `prop:blind`, missing $g \equiv 1$ and $\delta_i p_i \in \{0, 1\}$ boundary exclusions in `thm:ident`, the $\Delta_{\max} = 0$ learning-term bound in `cor:tuned`, and the $\bar\Delta = n_B + \kappa B$ remark for signed $w_i$) are documented with counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [Papers/arxiv-2610.11007.lean](Papers/arxiv_2610_11007/) | — | Root module importing all 19 concrete formalization files |
| [Model.lean](Papers/arxiv_2610_11007/Model.lean) | Sec. 2 (`ass:mono`, `ass:bounded`, `ass:capacity`) | Pool `[N]`, net/gross/solo values, `AssortmentModel`, `HasMonotoneDilution`, `SharedDilutionModel`, compliance mass, attention capacity, `benchmarkModel` |
| [StructureBounds.lean](Papers/arxiv_2610_11007/StructureBounds.lean) | Sec. 3, App. A.1 (`prop:size`, `prop:sizefull`, `cor:accretion`, `prop:nodilution`) | Attention-capacity and shared-dilution file size bounds, accretion suboptimality, no-dilution accretion optimality |
| [Structure.lean](Papers/arxiv_2610_11007/Structure.lean) | App. A.2 (`prop:inside`, `prop:sizegeneral`, `lem:mono`, `prop:load`) | Accretion closure containment, bounded-average-compliance size bounds, average compliance monotonicity, asymptotic load bounds |
| [Sharpness.lean](Papers/arxiv_2610_11007/Sharpness.lean) | App. A.3 (`lem:single`, `prop:sharp`) | Deletion stability, single-deletion identity, sharpened capacity size bound, `signedGainCounterexample` |
| [CapInsurance.lean](Papers/arxiv_2610_11007/CapInsurance.lean) | App. A.3 (`lem:envelope`, `cor:insure`) | Uncapped value envelope bound $R^\star_\kappa - R^\star_\mu \le a_g \ln(\mu/\kappa)$ and token-budget cap insurance |
| [MNL.lean](Papers/arxiv_2610_11007/MNL.lean) | App. B (`ass:mnl`) | Multinomial logit specialization (`MNLModel`), closed-form deletion identities, `benchmarkMNLModel` |
| [Admission/Process.lean](Papers/arxiv_2610_11007/Admission/Process.lean) | Sec. 4.3, App. C.4 (`ass:sight`, `lem:binom`) | Binomial tails, i.i.d. Bernoulli sighting process, sliding windows, stopping time $\tau_k$, false inclusion and expected delay |
| [Admission/Bounds.lean](Papers/arxiv_2610_11007/Admission/Bounds.lean) | App. C.4 (`lem:fi`, `lem:delay`) | False-inclusion upper bounds and exact $k \in \{1, 2\}$ delay formulas |
| [Admission.lean](Papers/arxiv_2610_11007/Admission.lean) | Sec. 4.3, App. C.4 (`thm:threshold`) | Unique optimality of $k = 2$ sliding-window sightings (`admission_two_optimal`) and non-vacuity witness |
| [Observation/Channel.lean](Papers/arxiv_2610_11007/Observation/Channel.lean) | Sec. 4.1, App. C.1 (`ass:obs`, `ass:feedback`, `ass:mag`, `ass:tied`) | Censored transcript channel (`FeedbackChannel`), latent draws, product observation laws `obsLaw` and `magObsLaw` |
| [Policy.lean](Papers/arxiv_2610_11007/Policy.lean) | Sec. 4.2, 4.4, App. C.3, C.5 | Finite-horizon randomized adaptive policies, trajectory measures `trajMeasure`, stopping invariance, epochs, edit caps, `policyRegret` |
| [Observation.lean](Papers/arxiv_2610_11007/Observation.lean) | Sec. 4.1, App. C.2 (`thm:ident`) | Identification and non-identification theorems (parts (a)–(e)), compliance-test power bound, boundary counterexamples |
| [Deletion.lean](Papers/arxiv_2610_11007/Deletion.lean) | Sec. 4.2, App. C.3 (`prop:blind`, `prop:magnitude`) | Value-blindness of compliance deletion, two-item instance, Hoeffding compliance rates, minimax necessity of magnitude feedback |
| [Regret/Algorithm.lean](Papers/arxiv_2610_11007/Regret/Algorithm.lean) | Sec. 4.4, App. C.1, C.5 (`alg:etc`) | Tied-loads calculus, inverse-$G$ Lipschitz bounds, ETC-$m$ schedule, move schedule, budget feasibility, per-epoch edit caps |
| [Regret/ExploreMeasure.lean](Papers/arxiv_2610_11007/Regret/ExploreMeasure.lean) | App. C.5 | Exploration transcript extractors, empirical counts, good exploration event $\mathcal{G}_0$, latent pushforward identities |
| [Regret/BatchBounds.lean](Papers/arxiv_2610_11007/Regret/BatchBounds.lean) | App. C.5 (`lem:batch`, `lem:plugin`) | Chernoff/Hoeffding concentration for $\mathcal{G}_0$, batch/item error bounds, plug-in stability |
| [Regret/Lower.lean](Papers/arxiv_2610_11007/Regret/Lower.lean) | Sec. 4.4, App. C.5, D.3 (`thm:lower`) | Shared-dilution instance family, kernel indistinguishability, minimax edit-cap regret lower bound |
| [Regret/Upper.lean](Papers/arxiv_2610_11007/Regret/Upper.lean) | Sec. 4.4, App. C.5 (`alg:etc`, `thm:etcfull`) | Complete adaptive `etcPolicy` and finite-horizon regret upper bound (`etc_regret_full`) |
| [Regret/Tuned.lean](Papers/arxiv_2610_11007/Regret/Tuned.lean) | Sec. 4.4, App. C.5 (`cor:tuned`, `thm:etc`) | Tuned exploration schedule, edit-cap rate bound, $\Delta_{\max}$ bounds, formalization notes counterexamples, `etc_benchmark_witness` |
